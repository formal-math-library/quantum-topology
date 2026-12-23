import Canon.DerivedGeometry.DG.Homology
import Canon.Lemmas.DerivedGeometry.DGModule.Resolution

/-!
# Quasi-isomorphisms of dg modules over one algebra

A map of dg modules over the same algebra is a quasi-isomorphism when every cycle of the target
is homologous to the image of a cycle and a cycle with a boundary as image is a boundary.  They
contain the acyclic surjections and satisfy two out of three.

## Main definitions and results

* `DerivedGeometry.DGModule.quasiIsomorphisms A`: the class of quasi-isomorphisms;
* `DerivedGeometry.DGModule.IsAcyclicSurjection.quasiIsomorphisms`.
-/

universe u v

open CategoryTheory

namespace DerivedGeometry.DGModule

variable {k : Type v} [CommRing k] {A : DGAlgCat.{u} k} {M N P : DGModule A}

theorem map_mem_cycles (f : M ⟶ N) {n : ℤ} {x : M.carrier} (hx : x ∈ M.cycles n) :
    f.toLinearMap x ∈ N.cycles n :=
  ⟨f.map_mem hx.1, (f.map_d x).symm.trans ((congrArg f.toLinearMap hx.2).trans (map_zero _))⟩

theorem map_mem_boundaries (f : M ⟶ N) {n : ℤ} {x : M.carrier} (hx : x ∈ M.boundaries n) :
    f.toLinearMap x ∈ N.boundaries n := by
  obtain ⟨y, hy, rfl⟩ := hx
  exact ⟨f.toLinearMap y, f.map_mem hy, (f.map_d y).symm⟩

variable (A) in
/-- The quasi-isomorphisms of dg modules over `A`. -/
def quasiIsomorphisms : MorphismProperty (DGModule A) := fun M N f =>
  ∀ n : ℤ, (∀ y ∈ N.cycles n, ∃ x ∈ M.cycles n, f.toLinearMap x - y ∈ N.boundaries n) ∧
    ∀ x ∈ M.cycles n, f.toLinearMap x ∈ N.boundaries n → x ∈ M.boundaries n

instance : (quasiIsomorphisms A).HasTwoOutOfThreeProperty where
  comp_mem {M N P} f g hf hg n := by
    refine ⟨fun z hz => ?_, fun x hx hb => (hf n).2 x hx ((hg n).2 _ (map_mem_cycles f hx) hb)⟩
    obtain ⟨y, hy, hyz⟩ := (hg n).1 z hz
    obtain ⟨x, hx, hxy⟩ := (hf n).1 y hy
    refine ⟨x, hx, ?_⟩
    have h := add_mem (map_mem_boundaries g hxy) hyz
    rwa [map_sub, sub_add_sub_cancel] at h
  of_postcomp {M N P} f g hg hfg n := by
    refine ⟨fun y hy => ?_, fun x hx hb => (hfg n).2 x hx (map_mem_boundaries g hb)⟩
    obtain ⟨x, hx, h⟩ := (hfg n).1 (g.toLinearMap y) (map_mem_cycles g hy)
    refine ⟨x, hx, (hg n).2 _ (sub_mem (map_mem_cycles f hx) hy) ?_⟩
    rw [map_sub]
    exact h
  of_precomp {M N P} f g hf hfg n := by
    refine ⟨fun z hz => ?_, fun y hy hb => ?_⟩
    · obtain ⟨x, hx, h⟩ := (hfg n).1 z hz
      exact ⟨f.toLinearMap x, map_mem_cycles f hx, h⟩
    · obtain ⟨x, hx, hxy⟩ := (hf n).1 y hy
      have hgx : g.toLinearMap (f.toLinearMap x) ∈ P.boundaries n := by
        have h := add_mem (map_mem_boundaries g hxy) hb
        rwa [map_sub, sub_add_cancel] at h
      have h := sub_mem (map_mem_boundaries f ((hfg n).2 x hx hgx)) hxy
      rwa [sub_sub_cancel] at h

/-- An isomorphism is a quasi-isomorphism. -/
theorem quasiIsomorphisms_of_bijective {f : M ⟶ N} (hf : Function.Bijective f.toLinearMap)
    (hdeg : ∀ n, ∀ y ∈ N.deg n, ∃ x ∈ M.deg n, f.toLinearMap x = y) :
    quasiIsomorphisms A f := by
  intro n
  refine ⟨fun y hy => ?_, fun x hx hb => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := hdeg n y hy.1
    refine ⟨x, ⟨hx, hf.1 ?_⟩, by rw [sub_self]; exact zero_mem _⟩
    rw [map_zero]
    exact (f.map_d x).trans hy.2
  · obtain ⟨w, hw, hwx⟩ := hb
    obtain ⟨v, hv, rfl⟩ := hdeg _ w hw
    exact ⟨v, hv, hf.1 ((f.map_d v).trans hwx)⟩

/-- An acyclic surjection is a quasi-isomorphism. -/
theorem IsAcyclicSurjection.quasiIsomorphisms {f : M ⟶ N} (hf : IsAcyclicSurjection f) :
    quasiIsomorphisms A f := by
  obtain ⟨hsurj, hker⟩ := hf
  intro n
  refine ⟨fun y hy => ?_, fun x hx hb => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := hsurj n y hy.1
    obtain ⟨w, hw, hfw, hdw⟩ := hker (n - 1) (M.d x) (M.d_mem hx)
      ((f.map_d x).trans hy.2) (M.d_d x)
    refine ⟨x - w, AddSubgroup.mem_inf.2 ⟨sub_mem hx (by simpa using hw), ?_⟩, ?_⟩
    · show M.d (x - w) = 0
      rw [map_sub, hdw, sub_self]
    · rw [map_sub, hfw, sub_zero, sub_self]
      exact zero_mem _
  · obtain ⟨w, hw, hwx⟩ := hb
    obtain ⟨v, hv, rfl⟩ := hsurj _ w hw
    have hMdv : M.d v ∈ M.deg n := by simpa using M.d_mem hv
    obtain ⟨v', hv', hfv', hdv'⟩ := hker n (x - M.d v)
      (sub_mem (H := M.deg n) hx.1 hMdv)
      (by rw [map_sub, f.map_d, hwx, sub_self])
      (by rw [map_sub, M.d_d, show M.d x = 0 from hx.2, sub_zero])
    exact ⟨v + v', add_mem hv hv', by rw [map_add, hdv', add_sub_cancel]⟩

end DerivedGeometry.DGModule
