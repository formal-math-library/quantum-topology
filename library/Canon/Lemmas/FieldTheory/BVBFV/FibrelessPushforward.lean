/-
Fibre integrals over residual fields when nothing is integrated out.
-/
import Canon.FieldTheory.BVBFV.ResidualPushforward
import Canon.Lemmas.FieldTheory.BVBFV.Closure
import Canon.Lemmas.FieldTheory.BVBFV.Identification
import Canon.Lemmas.FieldTheory.BVBFV.Product
import Canon.Lemmas.FieldTheory.BVBFV.ResidualPairing

/-!
# Fibre integrals without fibre

When the residual fields of a glued manifold correspond one to one to those of the pieces, the
Lagrangian of the fibre BV integral is zero and the integral reads a functional in other
coordinates.

## Main results

* `BVBFV.isResidualPushforward_iff_of_identificationMatrix`: this integral.
* `BVBFV.classPairing_identification`: when the second piece has no residual fields, a compatible
  identification keeps the pairing of classes.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff
open Module

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

/-- A functional is carried along a graded map that moves every variable to one other, by the map of
lists. -/
theorem comap_eq_map {W' W : GradedSpace.{0}} {R : Type} [CommRing R] [Algebra ℝ R]
    (L : GradedMap W' W 0) (p : W'.Point → W.Point)
    (hL : ∀ (x : W'.Point) (h : W.Point → R), (∀ i, h ⟨i, 0⟩ = 0) →
      ((L.apply x).map h).sum = h (p x))
    {f : List W.Point → R} (hf : ∀ pre i post, f (pre ++ ⟨i, 0⟩ :: post) = 0) (l : List W'.Point) :
    comap L f l = f (l.map p) := by
  induction l generalizing f with
  | nil => exact comap_nil L f
  | cons x l ih =>
    rw [comap_cons]
    refine Eq.trans (congrArg List.sum (List.map_congr_left fun y _ =>
      ih (f := insertion y f) fun pre i post => hf (y :: pre) i post)) ?_
    exact hL x (fun y => f (y :: l.map p)) fun i => hf [] i _

section Coordinates

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P)
  {gf₁ : GaugeFixing P₁} {gf₂ : GaugeFixing P₂} {gf : GaugeFixing P}
  (c₁ : ResidualBases gf₁) (c₂ : ResidualBases gf₂) (c : ResidualBases gf) {ι : Type}

/-- A variable of the glued manifold as one of the pieces, when every residual coordinate is one of
theirs. -/
def relabelled (e : c.gaugeData.Res → c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) :
    (c.gaugeData.variables ι).Point → (gluedVariables c₁ c₂ G ι).Point
  | ⟨Sum.inl (k, i, r), v⟩ => ⟨Sum.inl (k, i, e r), v⟩
  | ⟨Sum.inr a, α⟩ => ⟨Sum.inr a, α⟩

variable {c₁ c₂ c}

/-- A residual vector that pairs to zero with every coordinate vector is zero. -/
theorem eq_zero_of_coordinatePairing {ρ : Type} [Fintype ι] [Fintype ρ] [DecidableEq (Bool × ι × ρ)]
    (deg : ρ → ℕ) {v : Bool × ι × ρ → ℝ}
    (h : ∀ y, coordinatePairing n deg v (Pi.single y 1) = 0) : v = 0 := by
  classical
  funext ⟨b, i, r⟩
  have h' := h (!b, i, r)
  rw [coordinatePairing, Finset.sum_eq_single i, Finset.sum_eq_single r] at h'
  · have hs := mul_eq_zero.1 h'
    refine hs.elim (fun hk => ?_) (fun hv => ?_)
    · exact absurd hk fun hk => by
        simpa [hk] using koszulSign_mul_self (R := ℝ) 1 (1 + (n : ℤ) * (1 - (deg r : ℤ)))
    · cases b <;> simpa using hv
  · intro r' _ hr
    simp [hr]
  · simp
  · intro i' _ hi
    refine Finset.sum_eq_zero fun r' _ => ?_
    simp [hi]
  · simp

variable [Fintype ι]

open Classical in
/-- Without lines the reduction by a one to one identification relabels the variables. -/
theorem comap_reductionMap_of_single
    {e : c.gaugeData.Res → c₁.gaugeData.Res ⊕ c₂.gaugeData.Res}
    (hdeg : ∀ r, Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg (e r) = c.gaugeData.deg r)
    {M : Bool × ι × c.gaugeData.Res → Bool × ι × (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → ℝ}
    (hM : ∀ k i r, M (k, i, r) = Pi.single (k, i, e r) 1)
    {F : List (gluedVariables c₁ c₂ G ι).Point → StateRing}
    (hF : F ∈ formalFunctionals (gluedVariables c₁ c₂ G ι) StateRing) (de : Fin 0 → ℤ)
    (e' : Fin 0 → Bool × ι × (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → ℝ)
    (l : List (c.gaugeData.variables ι).Point) :
    comap (reductionMap G c₁ c₂ c ι de e' M) F (l.map fun x => ⟨Sum.inl x.1, x.2⟩) =
      F (l.map (relabelled G c₁ c₂ c e)) := by
  let p : ((c.gaugeData.variables ι).prod (lineSpace de)).Point → (gluedVariables c₁ c₂ G ι).Point
    | ⟨Sum.inl x, v⟩ => relabelled G c₁ c₂ c e ⟨x, v⟩
    | ⟨Sum.inr r, _⟩ => r.elim0
  have h0 : ∀ pre i post, F (pre ++ ⟨i, 0⟩ :: post) = 0 := fun pre i post => by
    simpa using hF.2.1 pre post i 0 0
  rw [comap_eq_map _ p ?_ h0, List.map_map]
  · rfl
  rintro ⟨(⟨k, i, r⟩ | a) | r, v⟩ h hh
  · have hd : coordinateDegree (Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg) (k, i, e r) =
        coordinateDegree c.gaugeData.deg (k, i, r) := by
      simp only [coordinateDegree, hdeg]
    show (List.map h (List.map _ (List.map _ _))).sum = _
    rw [List.map_map, List.map_map, Finset.sum_map_toList, Finset.sum_eq_single (k, i, e r)]
    · simp [hM]
      rfl
    · intro y _ hy
      simp [hM, Pi.single_eq_of_ne hy]
      exact hh _
    · simp [hd]
  · exact (List.sum_singleton).trans rfl
  · exact r.elim0

open Classical in
/-- **A fibre integral without fibre:** when every compatible identification sends the residual
coordinates of the glued manifold one to one onto those of the pieces, nothing is integrated out
and the functional is only read in the coordinates of the glued manifold. -/
theorem isResidualPushforward_iff_of_identificationMatrix
    {e : c.gaugeData.Res → c₁.gaugeData.Res ⊕ c₂.gaugeData.Res} (he : Function.Surjective e)
    (hdeg : ∀ r, Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg (e r) = c.gaugeData.deg r)
    (hM : ∀ {b₁ b₂ b Φ}, IsResidualPairing P₁ b₁ → IsResidualPairing P₂ b₂ →
      IsResidualPairing P b → IsCompatibleIdentification G b₁ b₂ b Φ → ∀ k i r,
        identificationMatrix c₁ c₂ c ι Φ (k, i, r) = Pi.single (k, i, e r) 1)
    {F : List (gluedVariables c₁ c₂ G ι).Point → StateRing}
    (hF : F ∈ formalFunctionals (gluedVariables c₁ c₂ G ι) StateRing)
    {Ψ₀ : List (c.gaugeData.variables ι).Point → StateRing} :
    IsResidualPushforward G c₁ c₂ c F Ψ₀ ↔ ∀ l, Ψ₀ l = F (l.map (relabelled G c₁ c₂ c e)) := by
  have hexp : ∀ (de : Fin 0 → ℤ) q (W : GradedSpace.{0}), exp (seriesQuadratic de q W) = one := by
    intro de q W
    rw [show seriesQuadratic de q W = 0 from funext fun l => ?_]
    · refine (eq_exp (fun b => funext fun k => by simp [twist]) (by simp [one]) fun x l => ?_).symm
      rw [show insertion x (0 : List (W.prod (lineSpace de)).Point → StateRing) = 0 from rfl,
        zero_mul']
      simp [one]
    · rcases l with _ | ⟨⟨i | r, x⟩, _ | ⟨⟨j | s, y⟩, _ | ⟨z, l⟩⟩⟩ <;>
        first | rfl | exact r.elim0
  have hav : ∀ (de : Fin 0 → ℤ) q (W : GradedSpace.{0})
      (g : List (W.prod (lineSpace de)).Point → StateRing) (Ψ : List W.Point → StateRing),
      IsSeriesExpectation de q W g Ψ ↔ ∀ l, Ψ l = g (l.map fun x => ⟨Sum.inl x.1, x.2⟩) := by
    intro de q W g Ψ
    have h0 : ∀ j ≠ 0, (seriesContraction de q W)^[j] g = 0 := by
      intro j hj
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
      rw [Function.iterate_succ_apply']
      funext l
      simp [seriesContraction]
    refine ⟨fun h l => PowerSeries.ext fun K => ?_, fun h l K => ⟨?_, ?_⟩⟩
    · rw [(h l K).2, finsum_eq_single _ 0 fun j hj => by rw [h0 j hj]; simp]
      simp [hbarMonomial]
    · exact (Set.finite_singleton 0).subset fun j hj => by
        by_contra h'
        exact hj (by rw [h0 j h']; simp)
    · rw [h, finsum_eq_single _ 0 fun j hj => by rw [h0 j hj]; simp]
      simp [hbarMonomial]
  constructor
  · rintro ⟨b₁, b₂, b, Φ, hb₁, hb₂, hb, hΦ, m, de, e', f', q, g, -, ho, hd, -, -, -, -, -, hFg, hg⟩
    have hm := hM hb₁ hb₂ hb hΦ
    obtain rfl : m = 0 := by
      by_contra hne
      have h0 : e' ⟨0, Nat.pos_of_ne_zero hne⟩ = 0 := eq_zero_of_coordinatePairing (n := n) _
        fun ⟨k, i, y⟩ => by
          obtain ⟨x, rfl⟩ := he y
          rw [← hm k i x]
          exact (ho _ _).1
      have h1 := (hd ⟨0, Nat.pos_of_ne_zero hne⟩ ⟨0, Nat.pos_of_ne_zero hne⟩).2
      rw [if_pos rfl, h0] at h1
      simp [coordinatePairing] at h1
    rw [hexp, one_mul'] at hFg
    intro l
    rw [(hav de q _ g Ψ₀).1 hg l, ← hFg, comap_reductionMap_of_single G hdeg hm hF]
  · intro h
    obtain ⟨Φ, hΦ⟩ := G.exists_compatibleIdentification (isResidualPairing_residualPairing P₁)
      (isResidualPairing_residualPairing P₂) (isResidualPairing_residualPairing P)
    have hm := hM (isResidualPairing_residualPairing P₁) (isResidualPairing_residualPairing P₂)
      (isResidualPairing_residualPairing P) hΦ
    refine ⟨_, _, _, Φ, isResidualPairing_residualPairing P₁, isResidualPairing_residualPairing P₂,
      isResidualPairing_residualPairing P, hΦ, 0, Fin.elim0, Fin.elim0, Fin.elim0, 0,
      comap (reductionMap G c₁ c₂ c ι Fin.elim0 Fin.elim0 _) F, fun r => r.elim0, fun r => r.elim0,
      fun r => r.elim0, ?_, fun r => r.elim0, by simp, comap_mem _ hF, fun r => r.elim0,
      by rw [hexp, one_mul'], (hav _ _ _ _ _).2 fun l => ?_⟩
    · rw [eq_top_iff, ← (Pi.basisFun ℝ _).span_eq, Submodule.span_le]
      rintro _ ⟨⟨k, i, y⟩, rfl⟩
      obtain ⟨x, rfl⟩ := he y
      rw [Pi.basisFun_apply, ← hm k i x]
      exact Submodule.subset_span (Or.inl (Or.inl ⟨_, rfl⟩))
    · rw [h, comap_reductionMap_of_single G hdeg hm hF]

end Coordinates

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} {G : BoundaryGluing P₁ P₂ P}
  {b₁ : ∀ g h, ResidualFields P₁ g →ₗ[ℝ] ResidualFields P₁ h →ₗ[ℝ] ℝ}
  {b₂ : ∀ g h, ResidualFields P₂ g →ₗ[ℝ] ResidualFields P₂ h →ₗ[ℝ] ℝ}
  {b : ∀ g h, ResidualFields P g →ₗ[ℝ] ResidualFields P h →ₗ[ℝ] ℝ}
  {Φ : ∀ g, ResidualFields P g →ₗ[ℝ] PairResidual P₁ P₂ g}

/-- When the second piece has no residual fields, a compatible identification keeps the pairing of
the classes on the first. -/
theorem classPairing_identification (h₂ : ∀ g (v : ResidualFields P₂ g), v = 0)
    (hb₁ : IsResidualPairing P₁ b₁) (hb : IsResidualPairing P b)
    (hΦ : IsCompatibleIdentification G b₁ b₂ b Φ) {p q : ℕ} (x : P.cohomologyA p)
    (y : P.cohomologyB q) :
    classPairing P₁ p q (componentB P₁ q (Φ _ (residualB P q y)).1)
      (componentA P₁ p (Φ _ (residualA P p x)).1) = classPairing P p q y x := by
  have hB : (Φ _ (residualB P q y)).1 =
      residualB P₁ q (componentB P₁ q (Φ _ (residualB P q y)).1) := by
    refine Prod.ext (hΦ.2.2.1 _ _ rfl).1 (funext fun k => ?_)
    obtain rfl : k = ⟨q, by ring⟩ := Subsingleton.elim _ _
    exact (componentB_residualB P₁ q _).symm
  have hA : (Φ _ (residualA P p x)).1 =
      residualA P₁ p (componentA P₁ p (Φ _ (residualA P p x)).1) := by
    refine Prod.ext (funext fun k => ?_) (hΦ.2.1 _ _ rfl).1
    obtain rfl : k = ⟨p, by ring⟩ := Subsingleton.elim _ _
    exact (componentA_residualA P₁ p _).symm
  have h := hΦ.1 _ _ (residualB P q y) (residualA P p x)
  simp only [pairForm, LinearMap.add_apply, LinearMap.compl₁₂_apply, LinearMap.fst_apply,
    LinearMap.snd_apply] at h
  rw [h₂ _ (Φ _ (residualB P q y)).2, map_zero, LinearMap.zero_apply, add_zero, hA, hB,
    hb₁.apply_classes, hb.apply_classes] at h
  exact mul_left_cancel₀ (pow_ne_zero _ (by norm_num)) h

end BVBFV

end
