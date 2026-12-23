/-
Quasi-isomorphisms between modules of power series.
-/
import Canon.Lemmas.ComplementaryLemmas.KoszulLine.Series

/-!
# Quasi-isomorphisms between modules of power series

## Main statements

* `ComplementaryLemmas.KoszulLine.quasiIsomorphisms_seriesFunctor_map`: power series over a
  quasi-isomorphism are quasi-isomorphic, by solving for one coefficient after the other.
-/

universe u

open CategoryTheory DerivedGeometry

noncomputable section

namespace ComplementaryLemmas.KoszulLine

variable {k : Type u} [Field k]

attribute [local instance] scalarModule

section Cone

variable {A : DGAlgCat.{u} k} {M N : DGModule A} {φ : M ⟶ N}

/-- The cone of a quasi-isomorphism is acyclic. -/
theorem exists_primitive_of_quasiIsomorphisms (hφ : DGModule.quasiIsomorphisms A φ) {n : ℤ}
    {a : M.carrier} (ha : a ∈ M.deg n) (hda : M.d a = 0) {b : N.carrier} (hb : b ∈ N.deg (n + 1))
    (hdb : N.d b = φ.toLinearMap a) :
    ∃ g ∈ M.deg (n + 1), ∃ g' ∈ N.deg (n + 1 + 1),
      M.d g = a ∧ φ.toLinearMap g - b = N.d g' := by
  obtain ⟨w, hw, hwa⟩ := (hφ n).2 a ⟨ha, hda⟩ ⟨b, hb, hdb⟩
  obtain ⟨z, ⟨hz, hdz⟩, g', hg', hgz⟩ := (hφ (n + 1)).1 (φ.toLinearMap w - b)
    ⟨(N.deg _).sub_mem (φ.map_mem hw) hb, by
      show N.d _ = 0
      rw [map_sub, ← φ.map_d, hwa, hdb, sub_self]⟩
  refine ⟨w - z, (M.deg _).sub_mem hw hz, -g', (N.deg _).neg_mem hg', ?_, ?_⟩
  · rw [map_sub, hwa, show M.d z = 0 from hdz, sub_zero]
  · rw [map_neg, hgz, map_sub]
    abel

/-- A map with acyclic cone is a quasi-isomorphism. -/
theorem quasiIsomorphisms_of_exists_primitive (h : ∀ (n : ℤ), ∀ a ∈ M.deg n, M.d a = 0 →
    ∀ b ∈ N.deg (n + 1), N.d b = φ.toLinearMap a → ∃ g ∈ M.deg (n + 1), ∃ g' ∈ N.deg (n + 1 + 1),
      M.d g = a ∧ φ.toLinearMap g - b = N.d g') : DGModule.quasiIsomorphisms A φ := by
  refine fun n => ⟨fun b hb => ?_, fun a ha ⟨b, hb, hba⟩ => ?_⟩
  · obtain ⟨g, hg, g', hg', hdg, hgb⟩ := h (n - 1) 0 (zero_mem _) (map_zero _) b
      (by rw [sub_add_cancel]; exact hb.1) ((show N.d b = 0 from hb.2).trans (map_zero _).symm)
    rw [sub_add_cancel] at hg hg'
    exact ⟨g, ⟨hg, hdg⟩, g', hg', hgb.symm⟩
  · obtain ⟨g, hg, -, -, hdg, -⟩ := h n a ha.1 ha.2 b hb hba
    exact ⟨g, hg, hdg⟩

end Cone

variable {N N' : DGModule (exteriorAlgebra k)} {φ : N ⟶ N'}

/-- Power series over a quasi-isomorphism are quasi-isomorphic. -/
theorem quasiIsomorphisms_seriesFunctor_map (hφ : DGModule.quasiIsomorphisms _ φ) :
    DGModule.quasiIsomorphisms _ ((seriesFunctor k False).map φ) := by
  refine quasiIsomorphisms_of_exists_primitive fun n F hF hDF F' hF' hDF' => ?_
  have hDF (i : ℕ) : N.d (F.1 i) = y k • shiftMap k N.carrier F.1 i :=
    sub_eq_zero.1 (congrFun (congrArg Subtype.val hDF) i)
  have hDF' (i : ℕ) : N'.d (F'.1 i) - y k • shiftMap k N'.carrier F'.1 i =
      φ.toLinearMap (F.1 i) := congrFun (congrArg Subtype.val hDF') i
  let P (i : ℕ) := {g : N.carrier × N'.carrier // (g.1 ∈ N.deg (n - 1 + 2 * i) ∧
    g.2 ∈ N'.deg (n + 2 * i)) ∧ y k • N.d g.1 = y k • shiftMap k N.carrier F.1 i ∧
      y k • (φ.toLinearMap g.1 - shiftMap k N'.carrier F'.1 i) = y k • N'.d g.2}
  have step (i : ℕ) (g : P i) : ∃ h : P (i + 1), N.d h.1.1 = F.1 i + y k • g.1.1 ∧
      φ.toLinearMap h.1.1 - (F'.1 i - y k • g.1.2) = N'.d h.1.2 := by
    obtain ⟨⟨u, u'⟩, ⟨hu, hu'⟩, h₁, h₂⟩ := g
    obtain ⟨v, hv, v', hv', hdv, hdv'⟩ := exists_primitive_of_quasiIsomorphisms hφ
      (n := n + 2 * i) (a := F.1 i + y k • u) (b := F'.1 i - y k • u')
      (add_mem (hF.1 i) (by
        have := N.smul_mem y_mem hu
        rwa [show 1 + (n - 1 + 2 * (i : ℤ)) = n + 2 * i by ring] at this))
      (by rw [map_add, hDF, d_y_smul, h₁, add_neg_cancel])
      (sub_mem (by
        have := hF'.1 i
        rwa [show n + 1 + 2 * (i : ℤ) = n + 2 * i + 1 by ring] at this) (by
        have := N'.smul_mem y_mem hu'
        rwa [add_comm] at this))
      (by
        rw [map_sub, d_y_smul, sub_neg_eq_add, ← h₂, smul_sub, map_add, map_smul, ← hDF']
        abel)
    refine ⟨⟨(v, v'), ⟨?_, ?_⟩, ?_, ?_⟩, hdv, hdv'⟩
    · rw [show n - 1 + 2 * ((i + 1 : ℕ) : ℤ) = n + 2 * i + 1 by push_cast; ring]
      exact hv
    · rw [show n + 2 * ((i + 1 : ℕ) : ℤ) = n + 2 * i + 1 + 1 by push_cast; ring]
      exact hv'
    · change y k • N.d v = y k • F.1 i
      rw [hdv, smul_add, y_smul_y_smul, add_zero]
    · change y k • (φ.toLinearMap v - F'.1 i) = y k • N'.d v'
      rw [← hdv', smul_sub, smul_sub, smul_sub, y_smul_y_smul, sub_zero]
  choose next h₁ h₂ using step
  let s : ∀ i, P i := fun i => Nat.rec ⟨0, ⟨zero_mem _, zero_mem _⟩, by
    change y k • N.d 0 = y k • (0 : N.carrier)
    rw [map_zero], by
    change y k • (φ.toLinearMap 0 - (0 : N'.carrier)) = y k • N'.d 0
    rw [map_zero, map_zero, sub_zero]⟩ next i
  let G (i : ℕ) := (s (i + 1)).1.1
  let G' (i : ℕ) := (s (i + 1)).1.2
  have hG : G ∈ seriesDegree N False (n + 1) := ⟨fun i => by
    have h : G i ∈ N.deg _ := (s (i + 1)).2.1.1
    rwa [show n - 1 + 2 * ((i + 1 : ℕ) : ℤ) = n + 1 + 2 * i by push_cast; ring] at h, False.elim⟩
  have hG' : G' ∈ seriesDegree N' False (n + 1 + 1) := ⟨fun i => by
    have h : G' i ∈ N'.deg _ := (s (i + 1)).2.1.2
    rwa [show n + 2 * ((i + 1 : ℕ) : ℤ) = n + 1 + 1 + 2 * i by push_cast; ring] at h, False.elim⟩
  have hs (i : ℕ) : shiftMap k N.carrier G i = (s i).1.1 := by cases i <;> rfl
  have hs' (i : ℕ) : shiftMap k N'.carrier G' i = (s i).1.2 := by cases i <;> rfl
  refine ⟨⟨G, mem_seriesCarrier hG⟩, hG, ⟨G', mem_seriesCarrier hG'⟩, hG',
    Subtype.ext (funext fun i => ?_), Subtype.ext (funext fun i => ?_)⟩
  · change N.d (G i) - y k • shiftMap k N.carrier G i = F.1 i
    rw [hs]
    exact sub_eq_of_eq_add (h₁ i (s i))
  · change φ.toLinearMap (G i) - F'.1 i = N'.d (G' i) - y k • shiftMap k N'.carrier G' i
    rw [hs', ← h₂ i (s i)]
    change _ = φ.toLinearMap (G i) - _ - _
    abel

end ComplementaryLemmas.KoszulLine
