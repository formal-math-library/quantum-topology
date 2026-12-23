/-
The copy of the vacuum in the annulus.
-/
import Canon.Lemmas.ConformalNet.Dual.AnnulusCorner
import Canon.Lemmas.ConformalNet.Dual.AnnulusData
import Canon.Lemmas.ConformalNet.Dual.BoundaryBlocks
import Canon.Lemmas.VonNeumann.AdjunctionTensorIsometry
import Canon.Lemmas.VonNeumann.MinimalFamily

/-!
# The copy of the vacuum in the annulus

Let a representation of the algebra of the two inner arcs on the standard space of the inner arc
be intertwined by the counit, with image all that commutes with the blocks of a finite net. Minimal
projections of it, one over each block, have as their corner of the annulus the standard space of
the outer arc. So this is a copy of the vacuum circle, on which the outer arc of the first circle
acts as the upper half and that of the second as the lower half.

## Main results

* `ConformalNet.Net.IsEvaluation.exists_annulusMinimal`: the minimal projections.
* `ConformalNet.Net.IsEvaluation.exists_annulusVacuum`: the copy.
-/

open VonNeumannAlgebra HilbertTensor
open scoped InnerProductSpace

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instHomCoe instElementsCoe instElementsRepCoe

open BiInterval (standard isUpper_leftPart isUpper_rightPart)

namespace Net.IsEvaluation

variable {A T : Net} {τ : TensorProduct A A.reverse T} {r : BicolouredNet T trivial}
  {s : BicolouredNet trivial T} (hr : IsEvaluation τ r) (hs : IsCoevaluation τ.swap s)
  (hA : A.IsConformal) {C : CircleRep A}
  {S₁ : StandardForm (A.alg innerArc).alg} {S₂ : StandardForm (A.alg outerArc).alg}
  (W₁ : S₁.space ≃ₗᵢ[ℂ] C.space)
  (hW₁ : ∀ u v, W₁ (S₁.rep u v) =
    C.act innerArc separated_innerArc_outerArc.left_length u (W₁ v))
  {n : ℕ} (P : Fin n → CentralFamily A)
  (ho : ∀ i j, i ≠ j → ∀ I, (P i).proj I * (P j).proj I = 0)

include hW₁ in
/-- What is in the image of such a representation commutes with the blocks. -/
theorem rep_proj_comp_of_full {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {M : VonNeumannAlgebra H}
    (π : M.toStarSubalgebra →⋆ₐ[ℂ] (S₁.space →L[ℂ] S₁.space))
    (hfull : ∀ b, (∃ m, π m = b) ↔
      ∀ i, Commute (W₁.symm.conjStarAlgEquiv (C.projAct (P i))) b)
    (i : Fin n) (m : M.toStarSubalgebra) :
    S₁.rep ((P i).proj innerArc) ∘L π m = π m ∘L S₁.rep ((P i).proj innerArc) := by
  rw [← CircleRep.conj_projAct W₁ hW₁]
  exact ((hfull (π m)).1 ⟨m, rfl⟩ i).eq

include hW₁ ho in
/-- **Minimal projections over the blocks.** A representation on the standard space of the inner
arc with image what commutes with the blocks has minimal elements, one over each block. -/
theorem exists_annulusMinimal {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {M : VonNeumannAlgebra H} (hne : ∀ i, C.projAct (P i) ≠ 0)
    (π : M.toStarSubalgebra →⋆ₐ[ℂ] (S₁.space →L[ℂ] S₁.space)) (hπ : IsNormalMap fun m => π m)
    (hfull : ∀ b, (∃ m, π m = b) ↔
      ∀ i, Commute (W₁.symm.conjStarAlgEquiv (C.projAct (P i))) b) :
    ∃ (e : Fin n → M.toStarSubalgebra) (v : Fin n → S₁.space),
      (∀ i, ‖v i‖ = 1) ∧ (∀ i, S₁.rep ((P i).proj innerArc) (v i) = v i) ∧
      (∀ i w, π (e i) w = ⟪v i, w⟫_ℂ • v i) ∧
      (∀ i w, S₁.rep ((P i).proj innerArc) w = w → ∃ m, π m (v i) = w) ∧
      (∀ i m, ∃ c : ℂ, e i * m * e i = c • e i) ∧ (∀ i, star (e i) = e i) ∧
      (∀ i, e i * e i = e i) ∧ ∀ i j, i ≠ j → e i * e j = 0 := by
  choose v hv hzv using fun i => CircleRep.exists_unit_fixed W₁ hW₁ (hne i)
  obtain ⟨e, he⟩ := IsNormalMap.exists_minimal_family π hπ
    (fun i => S₁.rep ((P i).proj innerArc))
    (fun i => ((P i).isStarProjection innerArc).map S₁.rep)
    (fun i j hij => by rw [← _root_.map_mul, ho i j hij innerArc, _root_.map_zero])
    (fun T hT => (hfull T).2 fun i => by rw [CircleRep.conj_projAct W₁ hW₁]; exact hT i) v hv hzv
  exact ⟨e, v, hv, hzv, he⟩

variable {SL : StandardForm (spatialTensor (A.alg innerArc).alg (A.alg outerArc).alg)}
  {Tn : StandardForm (T.alg gluingInterval).alg}
  {Y : Bimodule (T.alg gluingInterval).alg
    (spatialTensor (A.alg innerArc).alg (A.alg outerArc).alg)}
  (a : Bimodule.Adjunction SL Tn (IsCoevaluation.annulusBimodule hs hA C) Y)
  (W : Y.space ≃ₗᵢ[ℂ] C.space)
  (hW : ∀ n v, W (Y.left n v) = (hr.vacuumSector hA C).secondBimodule.left n (W v))
  (hW' : ∀ x v, W ((Y.right (rightFactor _ x)).unop v) =
    C.act outerArc separated_innerArc_outerArc.right_length
      (A.map outerArcReflect x) (W v))
  (hWi : ∀ x v, W ((Y.right (leftFactor _ x)).unop v) =
    C.act innerArc separated_innerArc_outerArc.left_length
      (A.map innerArcReflect x) (W v))
  (hker : ∀ c, (Y.right c).unop = 0 → (IsCoevaluation.annulusBimodule hs hA C).left c = 0)
  (W₂ : S₂.space ≃ₗᵢ[ℂ] C.space)
  (hW₂ : ∀ x v, W₂ (S₂.rep x v) =
    C.act upperHalf upperHalf_length (A.map (Interval.affine outerArc upperHalf) x) (W₂ v))
  (hW₂' : ∀ x v, W₂ ((S₂.right x).unop v) = C.act lowerHalf lowerHalf_length
    (A.map (toLowerHalf.comp (Interval.affine outerArc upperHalf)) x) (W₂ v))
  (k : SL.space ≃ₗᵢ[ℂ] HilbertTensor S₁.space S₂.space)
  (hkl : ∀ u v, k (SL.rep (leftFactor _ u) v) = leftAmp (S₁.rep u) (k v))
  (hkl' : ∀ y v, k (SL.rep (rightFactor _ y) v) = rightAmp (S₂.rep y) (k v))
  (hkr : ∀ u v, k ((SL.right (leftFactor _ u)).unop v) = leftAmp (S₁.right u).unop (k v))
  (hkr' : ∀ y v, k ((SL.right (rightFactor _ y)).unop v) = rightAmp (S₂.right y).unop (k v))
  {M : VonNeumannAlgebra a.fusion.toBimodule.space} {Gc : BicolouredNet trivial trivial}
  {θ' : ∀ I, (Gc.alg I).Elements →ₗ[ℂ] M.toStarSubalgebra} (φG : BicolouredNet.Fusion s r Gc)
  (hfirst : ∀ x, (annulusGluing hr hs hA a W hW hW').ActsOnFirst
    ((hs.vacuumSector hA C).upper _ isUpper_leftPart x) (θ' _ (φG.left standard x)).1)
  (hsecond : ∀ y, (annulusGluing hr hs hA a W hW hW').ActsOnSecond
    ((hr.vacuumSector hA C).upper _ isUpper_rightPart y) (θ' _ (φG.right standard y)).1)
  (hgen : M.IsGeneratedBy (Set.range (fun x => (θ' _ (φG.left standard x)).1) ∪
    Set.range fun y => (θ' _ (φG.right standard y)).1))

include hW₂ hW₂' in
/-- An isometry of the standard space of the outer arc that intertwines both its actions is a copy
of the vacuum circle in the annulus. -/
theorem exists_vacuum_of_outer (J : S₂.space →ₗᵢ[ℂ] a.fusion.toBimodule.space)
    (hJl : ∀ y u, J (S₂.rep y u) = a.fusion.toBimodule.left (rightFactor _ y) (J u))
    (hJr : ∀ y u, J ((S₂.right y).unop u) =
      (a.fusion.toBimodule.right (rightFactor _ y)).unop (J u)) :
    ∃ Jc : C.space →ₗᵢ[ℂ] (annulusGluing hr hs hA a W hW hW').space,
      Set.range Jc = Set.range J ∧
      (∀ g : Interval.Emb outerArc upperHalf, (∀ t, (g t : ℝ) = 3 * ((t : ℝ) - 2)) →
        ∀ y S, (annulusGluing hr hs hA a W hW hW').ActsOnFirst
            (C.act outerArc separated_innerArc_outerArc.right_length y) S →
          ∀ w, S (Jc w) = Jc (C.act upperHalf upperHalf_length (A.map g y) w)) ∧
      ∀ g : Interval.Emb outerArc lowerHalf, (∀ t, (g t : ℝ) = 3 * (t : ℝ) - 4) →
        ∀ y S, (annulusGluing hr hs hA a W hW hW').ActsOnSecond
            (C.act outerArc separated_innerArc_outerArc.right_length y) S →
          ∀ w, S (Jc w) = Jc (C.act lowerHalf lowerHalf_length (A.map g y) w) := by
  let Jc : C.space →ₗᵢ[ℂ] (annulusGluing hr hs hA a W hW hW').space :=
    J.comp W₂.symm.toLinearIsometry
  refine ⟨Jc, Set.ext fun w => ⟨fun ⟨u, hu⟩ => ⟨W₂.symm u, hu⟩,
    fun ⟨u, hu⟩ => ⟨W₂ u, (congrArg J (W₂.symm_apply_apply u)).trans hu⟩⟩,
    fun g hg y S hS w => ?_, fun g hg y S hS w => ?_⟩
  · have hS' : S = a.fusion.toBimodule.left (rightFactor _ y) := by
      refine (annulusGluing hr hs hA a W hW hW').product.ext_tmul fun ξ η => ?_
      let ξ' : Tn.boundedVectors (IsCoevaluation.annulusBimodule hs hA C) :=
        Tn.boundedVectorsComp _ (ConnesFusion.left_comp_right
          (IsCoevaluation.annulusBimodule hs hA C) (rightFactor _ y)) ⟨ξ.1, ξ.2⟩
      refine (hS ξ ⟨ξ'.1, ξ'.2⟩ η ?_).trans
        (annulusGluing_actsOnFirst hr hs hA a W hW hW' _ ξ ⟨ξ'.1, ξ'.2⟩ η rfl).symm
      exact congrArg (fun g : C.space →L[ℂ] C.space => g ∘L ξ.1)
        (IsCoevaluation.annulusBimodule_left_rightFactor hs hA C y)
    rw [hS']
    refine (hJl y (W₂.symm w)).symm.trans (congrArg J
      (W₂.injective ?_))
    rw [hW₂, W₂.apply_symm_apply]
    refine Eq.trans ?_ (W₂.apply_symm_apply _).symm
    refine congrArg (fun x => C.act upperHalf upperHalf_length x w) (A.map_congr (fun t => ?_) y)
    rw [hg, Interval.coe_affine_apply]
    norm_num [outerArc, upperHalf]
    ring
  · have hy : A.map outerArcReflect (A.map outerArcReflect y) = y := by
      rw [← A.map_comp]
      exact (A.map_congr (g := Interval.Emb.id outerArc)
        (fun t => show (4 : ℝ) - (4 - (t : ℝ)) = t by ring) y).trans (A.map_id _ y)
    have hS' : S = (a.fusion.toBimodule.right (rightFactor _ (A.map outerArcReflect y))).unop :=
      (annulusGluing hr hs hA a W hW hW').actsOnSecond_unique hS
        (annulusGluing_actsOnSecond hr hs hA a W hW hW' _ fun v => by rw [hW', hy])
    rw [hS']
    refine (hJr _ (W₂.symm w)).symm.trans (congrArg J
      (W₂.injective ?_))
    rw [hW₂', W₂.apply_symm_apply, ← A.map_comp]
    refine Eq.trans ?_ (W₂.apply_symm_apply _).symm
    refine congrArg (fun x => C.act lowerHalf lowerHalf_length x w) (A.map_congr (fun t => ?_) y)
    rw [hg]
    show (2 : ℝ) - (upperHalf.lo + (upperHalf.hi - upperHalf.lo) / (outerArc.hi - outerArc.lo) *
      (4 - (t : ℝ) - outerArc.lo)) = _
    norm_num [outerArc, upperHalf]
    ring


set_option linter.unusedSectionVars false in -- the linter needs minutes on this statement
include hW₁ ho hWi hker hW₂ hW₂' hkl hkl' hkr hkr' hfirst hsecond hgen in
/-- **The copy of the vacuum.** The sum of minimal projections over the blocks cuts out of the
annulus a copy of the vacuum circle, the outer arc of the first circle acting as its upper and that
of the second as its lower half. -/
theorem exists_annulusVacuum (hC : C.IsVacuum) (hirr : ∀ i, (P i).summand.IsIrreducible)
    (hone : ∀ I, ∑ i, (P i).proj I = 1)
    (π : M.toStarSubalgebra →⋆ₐ[ℂ] (S₁.space →L[ℂ] S₁.space))
    (hv : ∀ (m : M.toStarSubalgebra) t,
      m.1 (ContinuousLinearMap.adjoint a.counit.toCLM (k.symm t)) =
        ContinuousLinearMap.adjoint a.counit.toCLM (k.symm (leftAmp (π m) t)))
    (hπl : ∀ u, ∃ x, π (θ' _ (φG.left standard x)) = S₁.rep u ∧
      (θ' _ (φG.left standard x)).1 = a.fusion.toBimodule.left (leftFactor _ u))
    (hπr : ∀ u, ∃ y, π (θ' _ (φG.right standard y)) = (S₁.right u).unop ∧
      (θ' _ (φG.right standard y)).1 = (a.fusion.toBimodule.right (leftFactor _ u)).unop)
    (hfull : ∀ b, (∃ m, π m = b) ↔
      ∀ i, Commute (W₁.symm.conjStarAlgEquiv (C.projAct (P i))) b)
    (e : Fin n → M.toStarSubalgebra) (v : Fin n → S₁.space) (hv₁ : ∀ i, ‖v i‖ = 1)
    (hvfix : ∀ i, S₁.rep ((P i).proj innerArc) (v i) = v i)
    (hrank : ∀ i w, π (e i) w = ⟪v i, w⟫_ℂ • v i)
    (horb : ∀ i w, S₁.rep ((P i).proj innerArc) w = w → ∃ m, π m (v i) = w)
    (hmin : ∀ i m, ∃ c : ℂ, e i * m * e i = c • e i) (hstar : ∀ i, star (e i) = e i)
    (hidem : ∀ i, e i * e i = e i) (horth : ∀ i j, i ≠ j → e i * e j = 0) :
    ∃ Jc : C.space →ₗᵢ[ℂ] (annulusGluing hr hs hA a W hW hW').space,
      (∀ w, (∑ i, e i : M.toStarSubalgebra).1 w = w ↔ w ∈ Set.range Jc) ∧
      (∀ g : Interval.Emb outerArc upperHalf, (∀ t, (g t : ℝ) = 3 * ((t : ℝ) - 2)) →
        ∀ y S, (annulusGluing hr hs hA a W hW hW').ActsOnFirst
            (C.act outerArc separated_innerArc_outerArc.right_length y) S →
          ∀ w, S (Jc w) = Jc (C.act upperHalf upperHalf_length (A.map g y) w)) ∧
      ∀ g : Interval.Emb outerArc lowerHalf, (∀ t, (g t : ℝ) = 3 * (t : ℝ) - 4) →
        ∀ y S, (annulusGluing hr hs hA a W hW hW').ActsOnSecond
            (C.act outerArc separated_innerArc_outerArc.right_length y) S →
          ∀ w, S (Jc w) = Jc (C.act lowerHalf lowerHalf_length (A.map g y) w) := by
  have hzπ := rep_proj_comp_of_full W₁ hW₁ P π hfull
  obtain ⟨J, hJ, hJl, hJr⟩ := a.exists_cornerIsometry k hkl hkl' hkr hkr'
    (fun q hq hq' => (IsCoevaluation.exists_left_eq_of_commute hs hA hC q hq hq').elim
      fun x hx => ⟨_, hx⟩)
    π hv (fun u => (hπl u).elim fun x h => ⟨_, h⟩) (fun u => (hπr u).elim fun y h => ⟨_, h⟩)
    (fun y m => annulus_commute_outer hr hs hA a W hW hW' hWi φG hfirst hsecond hgen y m)
    (fun i => (P i).proj innerArc) (fun i => (P i).proj outerArc) hzπ
    (fun i => ((P i).isStarProjection innerArc).isIdempotentElem) (hone outerArc)
    (fun i j hij => ho i j hij outerArc)
    (fun i => ((P i).isStarProjection outerArc).isIdempotentElem)
    (fun i => IsCoevaluation.annulusBimodule_left_proj hs hA C (P i))
    (fun i c hc h0 => IsCoevaluation.mul_eq_zero_of_left_eq_zero hs hA hC (hirr i) hc (hker c h0))
    e v hv₁ hvfix hrank horb hmin hstar hidem horth
  exact (exists_vacuum_of_outer hr hs hA a W hW hW' W₂ hW₂ hW₂' J hJl hJr).elim fun Jc h =>
    ⟨Jc, fun w => (hJ w).trans (Set.ext_iff.1 h.1 w).symm, h.2⟩

end Net.IsEvaluation

end ConformalNet
