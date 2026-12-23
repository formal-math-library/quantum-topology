/-
The pairing along a seam and restriction to a frame of the residual fields of one piece.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Average
import Canon.Lemmas.FieldTheoryResults.BVBFV.GivenFields.Frames
import Canon.Lemmas.FieldTheoryResults.BVBFV.SeamPairing.Linear
import Canon.Lemmas.FieldTheoryResults.BVBFV.SeamPairing.OuterVariables

/-!
# Pairing along a seam and restriction to a frame

The residual fields of one of two pieces are embedded into larger ones, and further ones lie on
lines.  The pairing along the seam of the restriction of a functional to these is the restriction of
the pairing.

## Main results

* `BVBFV.isFieldIntegral_comap`: **the pairing commutes with restriction to a frame.**

This file contains lemmas and auxiliary definitions only.
-/

open Set
open scoped Manifold ContDiff
open FieldTheoryResults.BVBFV QuantisationTheory.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {M₁ M₂ M : PolarisedManifold n} {G : BoundaryGluing M₂ M₁ M}

/-- **The integral is linear**, for sums over lists. -/
theorem IsFieldIntegral.list_sum_left {ι : Type} {J : Type*} [Fintype ι]
    {v₂ : FieldSeries M₂ ι false} {v₁ : FieldSeries M₁ ι true} {d : ℤ} (l : List J)
    (x : J → LaurentPolynomial ℂ) {v : J → FieldSeries M₂ ι false} {d' : J → ℤ} {w : J → StateRing}
    (h : ∀ j ∈ l, x j ≠ 0 → IsFieldIntegral G (v j) v₁ (d' j) (w j) ∧ Even (d' j - d))
    (h₁ : HasKernelsRight G v₁)
    (hf : ∀ k i p β, (∀ r, ∀ z ∉ range G.seam₁, (β r).1 z = 0) →
      v₂ k i p β = (l.map fun j => PowerSeries.C (x j) * v j k i p β).sum) :
    IsFieldIntegral G v₂ v₁ d (l.map fun j => PowerSeries.C (x j) * w j).sum := by
  classical
  have hsum : ∀ f : J → StateRing, (l.map fun j => PowerSeries.C (x j) * f j).sum =
      ∑ t ∈ Finset.univ.filter fun t : Fin l.length => x l[t] ≠ 0,
        PowerSeries.C (x l[t]) * f l[t] := fun f => by
    rw [← Fin.sum_univ_fun_getElem]
    refine Eq.symm (Finset.sum_filter_of_ne ?_)
    intro t _ ht h0
    exact ht (by rw [h0, map_zero, zero_mul])
  rw [hsum]
  refine IsFieldIntegral.sum_left (v := fun t : Fin l.length => v l[t])
    (d' := fun t : Fin l.length => d' l[t]) _ _ (fun t ht => ?_) (fun t ht => ?_) h₁
    fun k i p β hβ => (hf k i p β hβ).trans (hsum _)
  exacts [(h _ (List.getElem_mem _) (Finset.mem_filter.1 ht).2).1,
    (h _ (List.getElem_mem _) (Finset.mem_filter.1 ht).2).2]

section Extension

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {aPart : Set N} {ι ρ ρ₀ τ : Type} [Fintype ι] [Fintype ρ] [Fintype ρ₀]
  {deg : ρ → ℕ} (κ : ρ₀ ⊕ τ ≃ ρ) {g : (compositeSpace n N ι ρ aPart deg).Point → StateRing}
  (hg : ∀ i, g ⟨i, 0⟩ = 0)

include hg

/-- The images of an extended vector are those of the vector. -/
theorem sum_extendVector_inl (v : Bool × ι × ρ₀ → ℝ) (d : ℤ) (t : ℝ) :
    ∑ y ∈ Finset.univ.filter (fun y => coordinateDegree deg y = d),
        g ⟨Sum.inl y, (extendVector κ v y * t : ℝ)⟩ =
      ∑ y ∈ Finset.univ.filter (fun y => coordinateDegree (fun r => deg (κ (Sum.inl r))) y = d),
        g ⟨Sum.inl (splitCoordinates κ ι (Sum.inl y)), (v y * t : ℝ)⟩ := by
  refine (Finset.sum_of_injOn (fun y => splitCoordinates κ ι (Sum.inl y)) ?_ ?_ ?_ ?_).symm
  · exact fun y _ z _ h => Sum.inl_injective ((splitCoordinates κ ι).injective h)
  · exact fun y h => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 h).2⟩
  · intro y h h'
    obtain ⟨y | y, rfl⟩ := (splitCoordinates κ ι).surjective y
    · exact absurd ⟨y, Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 h).2⟩, rfl⟩ h'
    · rw [extendVector_inr, zero_mul]
      exact hg _
  · intro y _
    rw [extendVector_inl]

omit [Fintype ρ₀] in
/-- The image of a spectator is itself. -/
theorem sum_extendMatrix_inr {ρ' ρ₀' : Type} {κ : ρ₀ ⊕ τ ≃ ρ} {κ' : ρ₀' ⊕ τ ≃ ρ'}
    {A : Bool × ι × ρ₀' → Bool × ι × ρ₀ → ℝ} (s : Bool × ι × τ) (t : ℝ) :
    ∑ y ∈ Finset.univ.filter (fun y => coordinateDegree deg y =
        coordinateDegree deg (splitCoordinates κ ι (Sum.inr s))),
        g ⟨Sum.inl y, (extendMatrix κ κ' A (splitCoordinates κ' ι (Sum.inr s)) y * t : ℝ)⟩ =
      g ⟨Sum.inl (splitCoordinates κ ι (Sum.inr s)), t⟩ := by
  classical
  rw [extendMatrix_inr]
  refine Eq.trans (Finset.sum_eq_single (splitCoordinates κ ι (Sum.inr s)) (fun y _ hy => ?_)
    fun h => (h (by simp)).elim) ?_
  · rw [Pi.single_eq_of_ne hy, zero_mul]
    exact hg _
  · rw [Pi.single_eq_same, one_mul]

end Extension

section Frame

variable {ι ρ₁ ρ₂ ρ : Type} [Fintype ι] [Fintype ρ₁] [Fintype ρ₂] {deg₁ : ρ₁ → ℕ} {deg₂ : ρ₂ → ℕ}
  {deg : ρ → ℕ} {m : ℕ} {de : Fin m → ℤ}

variable (G de) in
/-- A variable of the first piece, or a line, on the glued manifold. -/
def leftLine : ((compositeSpace n M₂.N ι ρ M₂.aPart deg).prod (lineSpace de)).Point →
    ((compositeSpace n M.N ι (ρ ⊕ ρ₁) M.aPart (Sum.elim deg deg₁)).prod (lineSpace de)).Point
  | ⟨Sum.inl i, v⟩ => parameter de _ (leftOuter G ⟨i, v⟩)
  | ⟨Sum.inr r, t⟩ => ⟨Sum.inr r, t⟩

variable (G de) in
/-- A variable of the second piece on the glued manifold. -/
def rightLine (x : (compositeSpace n M₁.N ι ρ₁ M₁.aPart deg₁).Point) :
    ((compositeSpace n M.N ι (ρ ⊕ ρ₁) M.aPart (Sum.elim deg deg₁)).prod (lineSpace de)).Point :=
  parameter de _ (rightOuter G x)

variable (M deg₁ deg₂ deg de) in
/-- The map of variables for a frame of the first piece, with the residual fields of the second one
as spectators. -/
abbrev pairFibreMap (e : Fin m → Bool × ι × ρ₂ → ℝ) (A : Bool × ι × ρ → Bool × ι × ρ₂ → ℝ) :
    GradedMap ((compositeSpace n M.N ι (ρ ⊕ ρ₁) M.aPart (Sum.elim deg deg₁)).prod (lineSpace de))
      (compositeSpace n M.N ι (ρ₂ ⊕ ρ₁) M.aPart (Sum.elim deg₂ deg₁)) 0 :=
  FieldTheoryResults.BVBFV.fibreMap n M.aPart (Sum.elim deg₂ deg₁) (Sum.elim deg deg₁) de
    (fun r => extendVector (Equiv.refl (ρ₂ ⊕ ρ₁)) (e r))
    (extendMatrix (Equiv.refl (ρ₂ ⊕ ρ₁)) (Equiv.refl (ρ ⊕ ρ₁)) A)

variable {e : Fin m → Bool × ι × ρ₂ → ℝ} {A : Bool × ι × ρ → Bool × ι × ρ₂ → ℝ}
  {F : List (compositeSpace n M.N ι (ρ₂ ⊕ ρ₁) M.aPart (Sum.elim deg₂ deg₁)).Point → StateRing}

/-- Sums over two lists are exchanged. -/
theorem list_sum_comm {α β R : Type*} [AddCommMonoid R] (l : List α) (l' : List β) (f : α → β → R) :
    (l.map fun a => (l'.map fun b => f a b).sum).sum =
      (l'.map fun b => (l.map fun a => f a b).sum).sum := by
  simpa using Multiset.sum_map_sum_map (l : Multiset α) (l' : Multiset β) (f := f)

/-- A formal functional vanishes on lists with a zero entry. -/
theorem eq_zero_of_zero {W : GradedSpace} {f : List W.Point → StateRing}
    (hf : f ∈ formalFunctionals W StateRing) (i : W.Index) (l : List W.Point) :
    f (⟨i, 0⟩ :: l) = 0 := by
  have h := hf.2.1 [] l i 0 0
  rwa [zero_smul, zero_smul] at h

omit [Fintype ι] in
/-- The images of a vector in residual coordinates. -/
theorem sum_residual_apply {P : PolarisedManifold n} {σ : Type} {dσ : σ → ℕ}
    (s : Finset (Bool × ι × σ)) (c : Bool × ι × σ → ℝ) (t : ℝ)
    (f : (compositeSpace n P.N ι σ P.aPart dσ).Point → StateRing) :
    (((s.toList.map fun y => (⟨Sum.inl y, c y • LinearMap.id (R := ℝ) (M := ℝ)⟩ :
        Σ j, ℝ →ₗ[ℝ] (compositeSpace n P.N ι σ P.aPart dσ).space j)).map fun a =>
          (⟨a.1, a.2 t⟩ : (compositeSpace n P.N ι σ P.aPart dσ).Point)).map f).sum =
      ∑ y ∈ s, f ⟨Sum.inl y, (c y * t : ℝ)⟩ := by
  rw [List.map_map, List.map_map]
  exact Finset.sum_map_toList _ _

/-- The images of a variable of the first piece, or of a line, in a formal functional. -/
theorem sum_apply_leftLine (hF : F ∈ formalFunctionals _ StateRing)
    (x : ((compositeSpace n M₂.N ι ρ M₂.aPart deg).prod (lineSpace de)).Point)
    (post : List (compositeSpace n M.N ι (ρ₂ ⊕ ρ₁) M.aPart (Sum.elim deg₂ deg₁)).Point) :
    (((pairFibreMap M deg₁ deg₂ deg de e A).apply (leftLine G de x)).map fun y =>
        F (y :: post)).sum =
      (((FieldTheoryResults.BVBFV.fibreMap n M₂.aPart deg₂ deg de e A).apply x).map fun y =>
        F (leftOuter G y :: post)).sum := by
  obtain ⟨(⟨b, i, r⟩ | ⟨b, I, q⟩) | r, t⟩ := x
  · refine (sum_residual_apply (P := M) _ _ t _).trans (Eq.trans ?_
      (sum_residual_apply (P := M₂) _ _ t _).symm)
    exact (congrArg (fun v : Bool × ι × (ρ₂ ⊕ ρ₁) → ℝ =>
      ∑ y ∈ Finset.univ.filter (fun y => coordinateDegree (Sum.elim deg₂ deg₁) y =
        coordinateDegree deg (b, i, r)), F (⟨Sum.inl y, (v y * (show ℝ from t) : ℝ)⟩ :: post))
      (extendMatrix_inl (b, i, r))).trans (sum_extendVector_inl (Equiv.refl _)
        (g := fun y => F (y :: post)) (fun i => eq_zero_of_zero hF i post) _ _ t)
  · rfl
  · refine (sum_residual_apply (P := M) _ _ t _).trans (Eq.trans ?_
      (sum_residual_apply (P := M₂) _ _ t _).symm)
    exact sum_extendVector_inl (Equiv.refl _) (g := fun y => F (y :: post))
      (fun i => eq_zero_of_zero hF i post) (e r) _ t

/-- The images of a variable of the second piece in a formal functional. -/
theorem sum_apply_rightLine (hF : F ∈ formalFunctionals _ StateRing)
    (x : (compositeSpace n M₁.N ι ρ₁ M₁.aPart deg₁).Point)
    (post : List (compositeSpace n M.N ι (ρ₂ ⊕ ρ₁) M.aPart (Sum.elim deg₂ deg₁)).Point) :
    (((pairFibreMap M deg₁ deg₂ deg de e A).apply (rightLine G de x)).map fun y =>
        F (y :: post)).sum = F (rightOuter G x :: post) := by
  obtain ⟨⟨b, i, r⟩ | ⟨b, I, q⟩, t⟩ := x
  · exact (sum_residual_apply (P := M) _ _ t _).trans (sum_extendMatrix_inr (κ := Equiv.refl _)
      (κ' := Equiv.refl _) (g := fun y => F (y :: post)) (fun i => eq_zero_of_zero hF i post)
      (b, i, r) t)
  · exact add_zero _

/-- **The restriction of a functional of the glued manifold**, on variables and lines of the first
piece followed by variables of the second. -/
theorem comap_leftLine_append (hF : F ∈ formalFunctionals _ StateRing)
    (l : List ((compositeSpace n M₂.N ι ρ M₂.aPart deg).prod (lineSpace de)).Point)
    (c : List (compositeSpace n M₁.N ι ρ₁ M₁.aPart deg₁).Point) :
    comap (pairFibreMap M deg₁ deg₂ deg de e A) F
        (l.map (leftLine G de) ++ c.map (rightLine G de)) =
      (((FieldTheoryResults.BVBFV.fibreMap n M₂.aPart deg₂ deg de e A).choices l).map fun k =>
        F (k.map (leftOuter G) ++ c.map (rightOuter G))).sum := by
  induction l generalizing F with
  | nil =>
    simp only [List.map_nil, List.nil_append, GradedMap.choices, List.map_cons, List.sum_cons,
      List.sum_nil, add_zero]
    induction c generalizing F with
    | nil => simp
    | cons x c ih =>
      rw [List.map_cons, comap_cons, List.map_cons]
      refine (congrArg List.sum (List.map_congr_left fun y _ => ih (insertion_mem hF y))).trans ?_
      exact sum_apply_rightLine hF x (c.map (rightOuter G))
  | cons x l ih =>
    rw [List.map_cons, List.cons_append, comap_cons]
    refine (congrArg List.sum (List.map_congr_left fun y _ => ih (insertion_mem hF y))).trans ?_
    rw [list_sum_comm]
    refine (congrArg List.sum (List.map_congr_left fun k _ =>
      sum_apply_leftLine hF x (k.map (leftOuter G) ++ c.map (rightOuter G)))).trans ?_
    rw [list_sum_comm]
    simp only [GradedMap.choices, List.flatMap_def, List.map_flatten, List.map_map,
      List.sum_flatten, Function.comp_def, List.map_cons, List.cons_append]

omit [Fintype ρ₁] in
/-- Fields are restricted to themselves. -/
theorem comap_sideVariables_append
    (f : List (compositeSpace n M₂.N ι ρ₂ M₂.aPart deg₂).Point → StateRing) (inA : Bool) {k : ℕ}
    (i : Fin k → ι) {p : Fin k → Fin (n + 1)}
    (β : ∀ r, sideForms n M₂.N (bif inA then M₂.aPart else M₂.aPartᶜ) (p r))
    (l : List ((compositeSpace n M₂.N ι ρ M₂.aPart deg).prod (lineSpace de)).Point) :
    comap (FieldTheoryResults.BVBFV.fibreMap n M₂.aPart deg₂ deg de e A) f
        ((sideVariables deg inA i β).map (parameter de _) ++ l) =
      (((FieldTheoryResults.BVBFV.fibreMap n M₂.aPart deg₂ deg de e A).choices l).map fun k =>
        f (sideVariables deg₂ inA i β ++ k)).sum := by
  have h : ∀ (b : List (Σ c : Bool × {I : List ι // I ≠ []} × ℕ,
      sideForms n M₂.N (bif c.1 then M₂.aPart else M₂.aPartᶜ) c.2.2))
      (f : List (compositeSpace n M₂.N ι ρ₂ M₂.aPart deg₂).Point → StateRing),
      comap (FieldTheoryResults.BVBFV.fibreMap n M₂.aPart deg₂ deg de e A) f
          (b.map (fun x => ⟨Sum.inl (Sum.inr x.1), x.2⟩) ++ l) =
        (((FieldTheoryResults.BVBFV.fibreMap n M₂.aPart deg₂ deg de e A).choices l).map fun k =>
          f (b.map (fun x => ⟨Sum.inr x.1, x.2⟩) ++ k)).sum := by
    intro b
    induction b with
    | nil => exact fun f => rfl
    | cons x b ih =>
      intro f
      rw [List.map_cons, List.cons_append, comap_cons]
      exact (add_zero _).trans (ih (insertion ⟨Sum.inr x.1, x.2⟩ f))
  have h' := h (List.ofFn fun r => ⟨(inA, ⟨[i r], List.cons_ne_nil _ _⟩, p r), β r⟩) f
  simp only [List.map_ofFn, Function.comp_def] at h'
  rw [sideVariables, List.map_ofFn]
  exact h'

variable (G) in
/-- The variable is no field on the seam. -/
def IsOffSeamLine : ((compositeSpace n M₂.N ι ρ M₂.aPart deg).prod (lineSpace de)).Point → Prop
  | ⟨Sum.inl i, v⟩ => IsOffSeam (deg := deg) G.seam₁ ⟨i, v⟩
  | ⟨Sum.inr _, _⟩ => True

omit [Fintype ρ₁] in
/-- Restriction to a frame keeps the variables off the seam. -/
theorem isOffSeam_of_mem_choices
    {l : List ((compositeSpace n M₂.N ι ρ M₂.aPart deg).prod (lineSpace de)).Point}
    (hl : ∀ x ∈ l, IsOffSeamLine G x) {k : List (compositeSpace n M₂.N ι ρ₂ M₂.aPart deg₂).Point}
    (hk : k ∈ (FieldTheoryResults.BVBFV.fibreMap n M₂.aPart deg₂ deg de e A).choices l) :
    ∀ y ∈ k, IsOffSeam G.seam₁ y := by
  induction l generalizing k with
  | nil =>
    obtain rfl : k = [] := by simpa [GradedMap.choices] using hk
    simp
  | cons x l ih =>
    obtain ⟨y, hy, hk⟩ := List.mem_flatMap.1 hk
    obtain ⟨k', hk', rfl⟩ := List.mem_map.1 hk
    refine List.forall_mem_cons.2 ⟨?_, ih (fun z hz => hl z (List.mem_cons_of_mem _ hz)) hk'⟩
    have hx := hl x List.mem_cons_self
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hy
    obtain ⟨(i | a) | r, v⟩ := x
    · obtain ⟨z, -, rfl⟩ := List.mem_map.1 hc
      trivial
    · obtain rfl := List.mem_singleton.1 hc
      exact hx
    · obtain ⟨z, -, rfl⟩ := List.mem_map.1 hc
      trivial

/-- **The pairing along the seam commutes with restriction to a frame** of the residual fields of
the first piece. -/
theorem isFieldIntegral_comap
    {Ψ₂ : List (compositeSpace n M₂.N ι ρ₂ M₂.aPart deg₂).Point → StateRing}
    {Ψ₁ : List (compositeSpace n M₁.N ι ρ₁ M₁.aPart deg₁).Point → StateRing}
    (hF : IsSeriesSeamPairing G Ψ₂ Ψ₁ F)
    {l : List ((compositeSpace n M₂.N ι ρ M₂.aPart deg).prod (lineSpace de)).Point}
    {c : List (compositeSpace n M₁.N ι ρ₁ M₁.aPart deg₁).Point}
    (hl : ∀ x ∈ l, IsOffSeamLine G x) (hc : ∀ x ∈ c, IsOffSeam G.seam₂ x) :
    IsFieldIntegral G (fun _ i _ β => comap (FieldTheoryResults.BVBFV.fibreMap n M₂.aPart deg₂ deg de e A) Ψ₂
        ((sideVariables deg false i β).map (parameter de _) ++ l)) (fieldSeries true Ψ₁ c)
      (GradedSpace.listDegree _ l)
      (comap (pairFibreMap M deg₁ deg₂ deg de e A) F
        (l.map (leftLine G de) ++ c.map (rightLine G de))) := by
  obtain ⟨hF, hF'⟩ := isSeriesSeamPairing_iff_outer.1 hF
  rw [comap_leftLine_append hF]
  have h := IsFieldIntegral.list_sum_left (G := G) (v₁ := fieldSeries true Ψ₁ c)
    (d := GradedSpace.listDegree _ l) (v₂ := fun _ i _ β =>
      comap (FieldTheoryResults.BVBFV.fibreMap n M₂.aPart deg₂ deg de e A) Ψ₂
        ((sideVariables deg false i β).map (parameter de _) ++ l))
    ((FieldTheoryResults.BVBFV.fibreMap n M₂.aPart deg₂ deg de e A).choices l) (fun _ => 1)
    (v := fun k => fieldSeries false Ψ₂ k) (d' := GradedSpace.listDegree _)
    (w := fun k => F (k.map (leftOuter G) ++ c.map (rightOuter G)))
    (fun k hk _ => ⟨isSeamIntegral_iff.1 (hF' k c (isOffSeam_of_mem_choices hl hk) hc), by
      rw [listDegree_of_mem_choices _ hk, sub_self]
      exact Even.zero⟩)
    (isSeamIntegral_iff.1 (hF' [] c (by simp) hc)).hasKernelsRight
    fun k i p β _ => by
      rw [comap_sideVariables_append]
      simp only [map_one, one_mul]
      rfl
  simpa only [map_one, one_mul] using h

end Frame

end BVBFV
