/-
Local quasi-isomorphisms as quasi-isomorphisms of complexes of germs.
-/
import Canon.Lemmas.DeligneWeight.Algebra.FilteredComplex
import Canon.Lemmas.DeligneWeight.Comparison.LocalMap

/-!
# Germs

The germs at a point of the elements of a complex with local conditions form a complex with a weight
filtration.  A map is a local quasi-isomorphism if and only if it induces isomorphisms of the
cohomology of the germs at each point.  So composites of local quasi-isomorphisms are local
quasi-isomorphisms.

## Main definitions

* `FurtherNotions.DeligneWeight.LocalComplex.germComplex F x`: the complex of the germs at `x`.

## Main results

* `FurtherNotions.DeligneWeight.LocalComplex.Hom.isLocalQuasiIso_iff`
* `FurtherNotions.DeligneWeight.LocalComplex.Hom.IsLocalQuasiIso.comp`
-/

open Topology

namespace FurtherNotions.DeligneWeight

universe u v v' v''

namespace FilteredComplex.Hom

variable {K : FilteredComplex.{v}} {L : FilteredComplex.{v'}} {M : FilteredComplex.{v''}}
  {f : Hom K L} {g : Hom L M} {h : Hom K M} {l m : ℤ}

/-- A map is bijective on cohomology if and only if its cone is exact. -/
theorem bijectiveBetween_iff : f.BijectiveBetween l m ↔ ∀ n x y, x ∈ K.cocycles (n + 1) m l →
    y ∈ L.weight n m → f x + L.d y ∈ L.weight (n + 1) l → ∃ x' ∈ K.weight n m,
      ∃ y' ∈ L.weight (n - 1) m, x + K.d x' ∈ K.weight (n + 1) l ∧
        y - (f x' + L.d y') ∈ L.weight n l := by
  refine ⟨fun h n x y hx hy hxy => ?_, fun h => ⟨fun n x hx hfx => ?_, fun n y hy => ?_⟩⟩
  · obtain ⟨x₀, hx₀, h₀⟩ := mem_coboundaries.1 <| h.mem_coboundaries _ x hx <|
      mem_coboundaries.2 ⟨-y, by simpa using neg_mem hy, by simpa using hxy⟩
    rw [add_sub_cancel_right] at hx₀
    obtain ⟨x₁, hx₁, h₁⟩ := h.exists_lift n (y + f x₀) <|
      mem_cocycles.2 ⟨add_mem hy (f.map_mem hx₀), by
        have := sub_mem hxy (f.map_mem h₀)
        rwa [map_sub, f.map_d, add_sub_sub_cancel, ← map_add] at this⟩
    obtain ⟨y', hy', h₂⟩ := mem_coboundaries.1 h₁
    refine ⟨x₁ - x₀, sub_mem hx₁.1 hx₀, y', hy', ?_, ?_⟩
    · convert add_mem h₀ hx₁.2 using 1
      rw [map_sub]
      abel
    · convert h₂ using 1
      rw [map_sub]
      abel
  · obtain ⟨y, hy, hxy⟩ := mem_coboundaries.1 hfx
    obtain ⟨x', hx', -, -, h₁, -⟩ := h (n - 1) x (-y) (by simpa using hx) (neg_mem hy)
      (by simpa [← sub_eq_add_neg] using hxy)
    exact mem_coboundaries.2 ⟨-x', neg_mem hx', by simpa using h₁⟩
  · obtain ⟨x', hx', y', hy', h₁, h₂⟩ := h n 0 y (zero_mem _) hy.1 (by simpa using hy.2)
    exact ⟨x', ⟨hx', by simpa using h₁⟩, mem_coboundaries.2 ⟨y', hy', by rwa [sub_sub]⟩⟩

namespace BijectiveBetween

/-- The composite of two maps that are bijective on cohomology is bijective on cohomology. -/
theorem comp (hf : f.BijectiveBetween l m) (hg : g.BijectiveBetween l m)
    (e : ∀ x, h x = g (f x)) : h.BijectiveBetween l m where
  mem_coboundaries n x hx hhx := hf.mem_coboundaries n x hx <|
    hg.mem_coboundaries n _ (f.map_mem_cocycles hx) (e x ▸ hhx)
  exists_lift n z hz := by
    obtain ⟨y, hy, hzy⟩ := hg.exists_lift n z hz
    obtain ⟨x, hx, hyx⟩ := hf.exists_lift n y hy
    exact ⟨x, hx, by simpa [e] using add_mem hzy (g.map_mem_coboundaries hyx)⟩

/-- If `g` and `g ∘ f` are bijective on cohomology, so is `f`. -/
theorem of_comp_left (hg : g.BijectiveBetween l m) (hh : h.BijectiveBetween l m)
    (e : ∀ x, h x = g (f x)) : f.BijectiveBetween l m where
  mem_coboundaries n x hx hfx :=
    hh.mem_coboundaries n x hx (e x ▸ g.map_mem_coboundaries hfx)
  exists_lift n y hy := by
    obtain ⟨x, hx, hyx⟩ := hh.exists_lift n (g y) (g.map_mem_cocycles hy)
    exact ⟨x, hx, hg.mem_coboundaries n _ (sub_mem hy (f.map_mem_cocycles hx)) (by
      rwa [map_sub, ← e])⟩

end BijectiveBetween

end FilteredComplex.Hom

namespace LocalComplex

variable {X : Type u} [TopologicalSpace X]

/-- The **complex of the germs** at the point `x`: the conditions have to hold over a neighbourhood
of `x`. -/
abbrev germComplex (F : LocalComplex.{u, v} X) (x : X) : FilteredComplex where
  carrier := F.A
  d := F.d
  weight n m :=
    { carrier := {a | ∃ N ∈ 𝓝 x, a ∈ F.P N n m}
      zero_mem' := ⟨Set.univ, Filter.univ_mem, zero_mem _⟩
      add_mem' := fun ⟨N, hN, ha⟩ ⟨N', hN', hb⟩ => ⟨N ∩ N', Filter.inter_mem hN hN',
        add_mem (F.anti Set.inter_subset_left ha) (F.anti Set.inter_subset_right hb)⟩
      neg_mem' := fun ⟨N, hN, ha⟩ => ⟨N, hN, neg_mem ha⟩ }
  d_d := F.d_d
  monotone_weight _ _ _ h := fun _ ⟨N, hN, ha⟩ => ⟨N, hN, F.mono h ha⟩
  d_mem := fun ⟨N, hN, ha⟩ => ⟨N, hN, F.d_mem ha⟩

namespace Hom

variable {F : LocalComplex.{u, v} X} {G : LocalComplex.{u, v'} X} {H : LocalComplex.{u, v''} X}
  {m : ℤ}

/-- The map of the germs at the point `x`. -/
def germHom (φ : F.Hom G) (x : X) : FilteredComplex.Hom (F.germComplex x) (G.germComplex x) where
  toFun := φ.f
  map_d' := φ.f_d
  map_mem' := fun ⟨N, hN, ha⟩ => ⟨N, hN, φ.f_mem ha⟩

/-- A map is a local quasi-isomorphism if and only if it is bijective on the cohomology of the germs
at each point. -/
theorem isLocalQuasiIso_iff {φ : F.Hom G} :
    φ.IsLocalQuasiIso m ↔ ∀ x, (φ.germHom x).BijectiveBetween (m - 1) m := by
  simp only [FilteredComplex.Hom.bijectiveBetween_iff]
  refine forall_congr' fun x => ⟨fun h n a b ⟨⟨N₁, hN₁, ha⟩, N₂, hN₂, hda⟩ ⟨N₃, hN₃, hb⟩
    ⟨N₄, hN₄, hab⟩ => ?_, fun h N hN n c hc hdc => ?_⟩
  · obtain ⟨N, hN, c, ⟨hc, hc'⟩, hac, hbc⟩ := h (N₁ ∩ N₂ ∩ (N₃ ∩ N₄))
      (Filter.inter_mem (Filter.inter_mem hN₁ hN₂) (Filter.inter_mem hN₃ hN₄)) n (a, b)
      ⟨F.anti (fun _ h => h.1.1) ha, G.anti (fun _ h => h.2.1) hb⟩
      ⟨AddSubgroup.neg_mem _ (F.anti (fun _ h => h.1.2) hda), G.anti (fun _ h => h.2.2) hab⟩
    rw [sub_add_cancel] at hc
    exact ⟨c.1, ⟨N, hN, hc⟩, c.2, ⟨N, hN, hc'⟩, ⟨N, hN, sub_neg_eq_add a (F.d c.1) ▸ hac⟩, N, hN,
      hbc⟩
  · obtain ⟨a, ⟨N₁, hN₁, ha⟩, b, ⟨N₂, hN₂, hb⟩, ⟨N₃, hN₃, h₁⟩, N₄, hN₄, h₂⟩ :=
      h n c.1 c.2 ⟨⟨N, hN, hc.1⟩, N, hN, neg_mem_iff.1 hdc.1⟩ ⟨N, hN, hc.2⟩ ⟨N, hN, hdc.2⟩
    refine ⟨N₁ ∩ N₂ ∩ (N₃ ∩ N₄), Filter.inter_mem (Filter.inter_mem hN₁ hN₂)
      (Filter.inter_mem hN₃ hN₄), (a, b), ⟨?_, G.anti (fun _ h => h.1.2) hb⟩, ?_,
      G.anti (fun _ h => h.2.2) h₂⟩
    · rw [sub_add_cancel]
      exact F.anti (fun _ h => h.1.1) ha
    · change c.1 - -F.d a ∈ F.P _ _ _
      rw [sub_neg_eq_add]
      exact F.anti (fun _ h => h.2.1) h₁

namespace IsLocalQuasiIso

variable {φ : F.Hom G} {ψ : G.Hom H} {χ : F.Hom H}

/-- The composite of two local quasi-isomorphisms is one. -/
theorem comp (hφ : φ.IsLocalQuasiIso m) (hψ : ψ.IsLocalQuasiIso m)
    (e : ∀ a, χ.f a = ψ.f (φ.f a)) : χ.IsLocalQuasiIso m :=
  isLocalQuasiIso_iff.2 fun x =>
    (isLocalQuasiIso_iff.1 hφ x).comp (isLocalQuasiIso_iff.1 hψ x) e

/-- An isomorphism is a local quasi-isomorphism. -/
theorem of_inverse {ψ : G.Hom F} (h : ∀ a, ψ.f (φ.f a) = a) (h' : ∀ b, φ.f (ψ.f b) = b) :
    φ.IsLocalQuasiIso m :=
  isLocalQuasiIso_iff.2 fun x =>
    { mem_coboundaries n a ha hφa := h a ▸ (ψ.germHom x).map_mem_coboundaries hφa
      exists_lift n b hb := ⟨ψ.f b, (ψ.germHom x).map_mem_cocycles hb, by
        rw [show φ.germHom x (ψ.f b) = b from h' b, sub_self]
        exact zero_mem _⟩ }

end IsLocalQuasiIso

end Hom

end LocalComplex

end FurtherNotions.DeligneWeight
