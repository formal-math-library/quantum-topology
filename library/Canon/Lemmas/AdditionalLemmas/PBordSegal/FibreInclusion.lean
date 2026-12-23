import Canon.Lemmas.HigherCat.WeakEquivalence
import Canon.Lemmas.SSet.LoopSpacesDiscrete

/-!
# Transport along the simplices of a base

A simplicial set `T` over a simplex has a transport if its simplices can be carried to any place of
the simplex, such that the transport to the place where a simplex already is, is joined to the
identity by a homotopy over the simplex.  Then the fibre of `T` over every vertex includes into `T`
by a weak homotopy equivalence.

## Main results

* `AdditionalLemmas.PBordSegal.isWeakEquivalence_of_transport`
-/

universe u

open CategoryTheory Simplicial Limits MonoidalCategory CartesianMonoidalCategory

namespace AdditionalLemmas.PBordSegal

open HigherCat

variable {n : ℕ} {F T X A B : SSet.{u}}

/-- A map on a cylinder is a homotopy between its ends. -/
theorem mk_ι₀_comp_eq (H : X ⊗ Δ[1] ⟶ A) :
    HomotopyClass.mk (SSet.ι₀ ≫ H) = HomotopyClass.mk (SSet.ι₁ ≫ H) :=
  HomotopyClass.mk_eq_of_homotopy
    { h := H
      h₀ := rfl
      h₁ := rfl
      rel := by
        ext m ⟨⟨_, hx⟩, _⟩
        exact hx.elim }

/-- Homotopic maps stay homotopic when they are paired with a fixed map. -/
theorem mk_lift_congr {a b : X ⟶ A} (h : HomotopyClass.mk a = HomotopyClass.mk b) (c : X ⟶ B) :
    HomotopyClass.mk (lift a c) = HomotopyClass.mk (lift b c) := by
  rw [HomotopyClass.mk_eq_mk_iff] at h
  induction h with
  | rel a b h =>
    obtain ⟨H⟩ := h
    have h := mk_ι₀_comp_eq (lift H.h (fst _ _ ≫ c))
    rw [comp_lift, comp_lift, H.h₀, H.h₁, SSet.ι₀_fst_assoc, SSet.ι₁_fst_assoc] at h
    exact h
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The identity of a simplex is homotopic to the constant map at each vertex. -/
theorem mk_id_eq_mk_const (v : Δ[0] ⟶ (Δ[n] : SSet.{u})) (g : Δ[n] ⟶ Δ[0]) :
    HomotopyClass.mk (𝟙 (Δ[n] : SSet.{u})) = HomotopyClass.mk (g ≫ v) := by
  have h : HomotopyClass.mk (𝟙 (Δ[n] : SSet.{u})) =
      HomotopyClass.mk (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) :=
    (HomotopyClass.mk_eq_of_homotopy (SSet.firstVertexHomotopy (𝟙 Δ[n]))).symm
  have h' := HomotopyClass.mk_comp_congr_right (g ≫ v) h
  rw [Category.comp_id, SSet.comp_const] at h'
  exact h.trans h'.symm

/-- **The criterion.**  Let `τ` carry the simplices of `T` to all places of the simplex below, and
let the transport of each simplex to its own place be homotopic, over the simplex below, to the
identity.  Then the fibres over the vertices include into `T` by weak homotopy equivalences. -/
theorem isWeakEquivalence_of_transport {p : T ⟶ Δ[n]} (τ : Δ[n] ⊗ T ⟶ T) (hτ : τ ≫ p = fst _ _)
    (H : T ⊗ Δ[1] ⟶ T) (hH : H ≫ p = fst _ _ ≫ p) (h₀ : SSet.ι₀ ≫ H = 𝟙 T)
    (h₁ : SSet.ι₁ ≫ H = lift p (𝟙 T) ≫ τ) {v : Δ[0] ⟶ Δ[n]} {k : F ⟶ T} {r : F ⟶ Δ[0]}
    (sq : IsPullback k r p v) : IsWeakEquivalence k := by
  let c : (Δ[n] : SSet.{u}) ⟶ Δ[0] := SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)
  have hc : ∀ {Z : SSet.{u}} (a b : Z ⟶ Δ[0]), a = b := fun a b =>
    SSet.stdSimplex.isTerminalObj₀.hom_ext a b
  let g : T ⟶ F := sq.lift (lift (p ≫ c ≫ v) (𝟙 T) ≫ τ) (p ≫ c) (by
    rw [Category.assoc, hτ, lift_fst, Category.assoc])
  have hg : g ≫ k = lift (p ≫ c ≫ v) (𝟙 T) ≫ τ := sq.lift_fst _ _ _
  refine isWeakEquivalence_of_homotopyInverse k g ?_ ?_
  · -- the homotopy over the simplex restricts to the fibre
    let H' : F ⊗ Δ[1] ⟶ F := sq.lift ((k ▷ Δ[1]) ≫ H) (fst _ _ ≫ r) (by
      rw [Category.assoc, hH, whiskerRight_fst_assoc, sq.w, Category.assoc])
    have hH' : H' ≫ k = (k ▷ Δ[1]) ≫ H := sq.lift_fst _ _ _
    have e₀ : SSet.ι₀ ≫ H' = 𝟙 F := sq.hom_ext (by
      rw [Category.assoc, hH', SSet.ι₀_comp_assoc, h₀, Category.comp_id, Category.id_comp])
      (hc _ _)
    have e₁ : SSet.ι₁ ≫ H' = k ≫ g := sq.hom_ext (by
      rw [Category.assoc, hH', SSet.ι₁_comp_assoc, h₁, Category.assoc, hg, ← Category.assoc,
        ← Category.assoc, comp_lift, comp_lift, ← Category.assoc k p, sq.w, Category.assoc,
        ← Category.assoc v c, hc (v ≫ c) (𝟙 _), Category.id_comp]) (hc _ _)
    rw [← e₀, ← e₁]
    exact (mk_ι₀_comp_eq H').symm
  · have h := HomotopyClass.mk_comp_congr_left (mk_lift_congr
      (HomotopyClass.mk_comp_congr_right p (mk_id_eq_mk_const v c)) (𝟙 T)) τ
    rw [Category.comp_id, ← hg, ← h₁, ← mk_ι₀_comp_eq, h₀] at h
    exact h.symm

end AdditionalLemmas.PBordSegal
