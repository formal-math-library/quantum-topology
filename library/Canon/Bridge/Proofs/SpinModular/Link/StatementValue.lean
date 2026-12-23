import Canon.Bridge.Proofs.SpinModular.Grading
import Canon.Bridge.Proofs.SpinModular.Link.ClosureValue
import Canon.Bridge.Proofs.TensorCat.RibbonFusion
import Canon.Lemmas.ReshetikhinTuraev.NormalisedEvaluation

/-!
# Graded evaluations as values of links in space

An evaluation of a framed link of the three-sphere with components coloured by the parts of the
Kirby colour of degrees `d` is the weighted value, in the degrees `-d`, of an isotopic framed link
in space with the same linking matrix.

## Main results

* `Canon.SpinModular.exists_weightedValue_of_isGradedEvaluation`
* `Canon.SpinModular.normalisedEvaluation_eq_gradedValue`
-/

noncomputable section

open CategoryTheory MonoidalCategory Limits Function
open scoped Manifold ContDiff

namespace Canon.SpinModular

universe w v u g

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [IsFusionCategory k C]
  [∀ s : SimpleClass C, HasScalarEnd_o k s.rep] [Fintype (SimpleClass C)]
  {G : Type g} [CommGroup G]

/-- The degrees of the classes of the other part of the library, written additively. -/
def additiveDegree (deg : TensorCat.SimpleClass C → G) (s : SimpleClass C) : Additive G :=
  Additive.ofMul (deg (TensorCat.otherSimpleClassEquiv s))

variable {deg : TensorCat.SimpleClass C → G} {m : ℕ}
  {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {d : Fin m → G} {F : k}

omit [∀ s : SimpleClass C, HasScalarEnd_o k s.rep] in
/-- **A graded evaluation is the weighted value of an isotopic link in space, the degrees
negated.** -/
theorem exists_weightedValue_of_isGradedEvaluation (hdeg : IsDegree k (additiveDegree deg))
    (h : ReshetikhinTuraev.IsGradedEvaluation k (TensorCat.otherTwist C) deg L d F) :
    ∃ (L₀ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m)
      (v : Fin m → ℝ → EuclideanSpace ℝ (Fin 3))
      (hv : ∀ c, IsFraming (L₀.toPeriodOne.curve c) (v c)),
      L.toLink.IsotopicB L₀.toSphere ∧
        (∀ c, (⟨L₀.toPeriodOne, v, hv⟩ : SpatialFramedLink).framingNumber c = L.framing c) ∧
        L.toLink.linkingMatrix L.framing =
          (⟨L₀.toPeriodOne, v, hv⟩ : SpatialFramedLink).linkingMatrix ∧
        F = RibbonValue.weightedValue k ⟨L₀.toPeriodOne, v, hv⟩ (fun s : SimpleClass C => s.rep)
          fun i => degreeWeight k (additiveDegree deg) (-Additive.ofMul (d i)) := by
  classical
  obtain ⟨n, w, e, d', hcl, hd', _, _, hF⟩ := h
  obtain ⟨L₀, v, hv, g, hiso, hlab, heg, hfr⟩ := hcl.exists_isLabelledClosure
  set F₀ : SpatialFramedLink := ⟨L₀.toPeriodOne, v, hv⟩ with hF₀
  have hmat : L.toLink.linkingMatrix L.framing = F₀.linkingMatrix := by
    refine Eq.trans ?_ ((Knot.Link.linkingMatrix_toSphere_ofPeriodOne F₀ (Equiv.refl (Fin m))).trans
      (Matrix.submatrix_id_id _))
    ext i j
    rcases eq_or_ne i j with rfl | hij
    · simp only [Knot.Link.linkingMatrix, Matrix.of_apply]
      simp only [if_true]
      exact (hfr i).symm
    · simp only [Knot.Link.linkingMatrix, Matrix.of_apply, if_neg hij]
      exact (hiso.sphereLinkingNumber_eq i j).trans (congrArg
        (fun K => Knot.Link.sphereLinkingNumber (Knot.Link.toSphere K) i j)
        (Knot.Link.ofPeriodOne_toPeriodOne L₀).symm)
  refine ⟨L₀, v, hv, hiso, hfr, hmat, hF.trans ?_⟩
  rcases n with _ | n
  · -- no strands: no components
    have hm : IsEmpty (ReshetikhinTuraev.Component w) :=
      ⟨fun x => Quotient.inductionOn x fun p => p.elim0⟩
    obtain ⟨D, hD⟩ := F₀.exists_isNumberedDiagram
    have hm0 : IsEmpty (Fin m) := e.isEmpty
    have hm1 : IsEmpty (Fin F₀.numComponents) := hm0
    have h1 := ReshetikhinTuraev.kirbySum_eq_colouringSum (k := k) (TensorCat.otherTwist C)
      (fun _ => rfl) (fun a : TensorCat.SimpleClass C => a.out) TensorCat.otherSimpleClassEquiv.symm
      (fun _ => ⟨Iso.refl _⟩) w hlab.isFramedClosure D hD.isComponentLabelled hD.representsFramed
    rw [RibbonValue.weightedValue_eq_sum_eval F₀ hD]
    refine (Eq.trans ?_ h1).trans ?_
    · rw [ReshetikhinTuraev.braidClosureValue.gradedKirbySum,
        ReshetikhinTuraev.braidClosureValue.kirbySum]
      exact Finset.sum_congr rfl fun col _ => if_pos fun c => hm.elim c
    · rw [colouringSum]
      refine Finset.sum_congr (Finset.ext fun _ => by simp) fun f _ => ?_
      simp only [Finset.univ_eq_empty, Finset.prod_empty]
      rfl
  · have hbij : Bijective e := hcl.bijective
    set Φ : ReshetikhinTuraev.Component w ≃ Fin m := (Equiv.ofBijective e hbij).symm with hΦ
    have hΦg : ∀ p, Φ (ReshetikhinTuraev.Component.mk w p) = g p := fun p => by
      rw [← heg p]
      exact (Equiv.ofBijective e hbij).symm_apply_apply (g p)
    have hsum := sum_colouredTrace_eq_weightedValue (k := k) (θ := TensorCat.otherTwist C)
      (V := fun a : TensorCat.SimpleClass C => a.out) (fun _ => rfl)
      TensorCat.otherSimpleClassEquiv.symm (fun _ => ⟨Iso.refl _⟩) (F := F₀) (g := g) hlab Φ hΦg
      fun c => degreeWeight k (additiveDegree deg) (Additive.ofMul (d' c))
    refine Eq.trans ?_ (hsum.trans (congrArg _ (funext fun i => funext fun s => ?_)))
    · rw [ReshetikhinTuraev.braidClosureValue.gradedKirbySum]
      refine Finset.sum_congr rfl fun col _ => ?_
      by_cases hc : ∀ c, deg (col c) = d' c
      · rw [if_pos hc]
        refine congrArg (· * _) (Finset.prod_congr rfl fun c _ => ?_)
        rw [degreeWeight, if_pos (show additiveDegree deg _ = _ from congrArg Additive.ofMul
          ((congrArg deg (Equiv.apply_symm_apply _ _)).trans (hc c)))]
        exact (TensorCat.qdim_eq_ribbonScalarDim k
          (TensorCat.isRibbon_otherTwist C) (col c).out).symm
      · obtain ⟨c, hc⟩ := not_forall.1 hc
        rw [if_neg (fun h => hc (h c)), Finset.prod_eq_zero (Finset.mem_univ c), zero_mul]
        rw [degreeWeight, if_neg]
        exact fun h => hc ((congrArg deg (Equiv.apply_symm_apply _ _)).symm.trans
          (Additive.ofMul.injective h))
    · have hd : d' (Φ.symm i) = d i := hd' i
      simp only [degreeWeight, hdeg.deg_dualClass, qdim_dualClass, neg_eq_iff_eq_neg]
      exact if_congr (Iff.of_eq (congrArg (fun a => additiveDegree deg s = -Additive.ofMul a) hd))
        rfl rfl

omit [IsAlgClosed k] [CommGroup G] in
/-- The normalised evaluation is the graded value of the link in space. -/
theorem normalisedEvaluation_eq_gradedValue {D : k} (hD : D ≠ 0)
    (hp : TensorCat.gaussSum k (TensorCat.otherTwist C) (-1) = gaussSumInv k C)
    (hpm : TensorCat.gaussSum k (TensorCat.otherTwist C) 1 *
      TensorCat.gaussSum k (TensorCat.otherTwist C) (-1) = D ^ 2)
    {L₀ : SpatialFramedLink} (e : Fin m ≃ Fin L₀.numComponents)
    (hmat : L.toLink.linkingMatrix L.framing = L₀.linkingMatrix.submatrix e e)
    (x : Fin L₀.numComponents → G) :
    ReshetikhinTuraev.normalisedEvaluation k (TensorCat.otherTwist C) D L
        (RibbonValue.weightedValue k L₀ (fun s : SimpleClass C => s.rep)
          fun i => degreeWeight k (additiveDegree deg) (Additive.ofMul (x i))) =
      gradedValue k D (additiveDegree deg) L₀ (fun i => Additive.ofMul (x i)) := by
  have hsig : ((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).signature =
      (L₀.sigmaPos : ℤ) - L₀.sigmaNeg := by
    obtain ⟨hp, hn⟩ := Matrix.posInertia_eq_sigPos_toQuadraticForm
      (L₀.linkingMatrix.map (Int.cast : ℤ → ℝ)) (L₀.isSymm_linkingMatrix.map _)
    rw [Matrix.signature, hmat, ← Matrix.submatrix_map, Matrix.posInertia_submatrix_equiv,
      Matrix.negInertia_submatrix_equiv]
    exact congrArg₂ (fun a b : ℕ => (a : ℤ) - b) hp hn
  have hm : m = L₀.numComponents := Fin.equiv_iff_eq.1 ⟨e⟩
  rw [ReshetikhinTuraev.normalisedEvaluation_eq_gaussSum_zpow _ L D _ hD hpm, gradedValue, hsig, hp, div_zpow, ← zpow_natCast,
    show -((L₀.sigmaPos : ℤ) - L₀.sigmaNeg) - (m : ℤ) - 1 =
      -((L₀.numComponents + 1 : ℕ) : ℤ) - ((L₀.sigmaPos : ℤ) - L₀.sigmaNeg) by
      rw [hm]; push_cast; ring, zpow_sub₀ hD, zpow_neg]
  ring

/-- The two Gauss sums of a modular category multiply to the square of a root of its dimension. -/
theorem gaussSum_mul_gaussSum_eq_sq {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C]
    [BraidedCategory C] [RibbonCategory C] [IsModularCategory ℂ C]
    [∀ s : SimpleClass C, HasScalarEnd_o ℂ s.rep] [Fintype (SimpleClass C)] {D : ℂ}
    (hmod : TensorCat.IsModular ℂ (TensorCat.otherTwist C)) (hD : D ^ 2 = sphericalDim ℂ C) :
    TensorCat.gaussSum ℂ (TensorCat.otherTwist C) 1 *
      TensorCat.gaussSum ℂ (TensorCat.otherTwist C) (-1) = D ^ 2 := by
  have hS := IsModularCategory.isUnit_sMatrix (k := ℂ) (C := C)
  have hp := TensorCat.otherGaussSum_eq ℂ (TensorCat.isRibbon_otherTwist C) hmod.1
  have hn := TensorCat.otherGaussSumInv_eq ℂ (TensorCat.isRibbon_otherTwist C) hmod.1
  rw [TensorCat.toOtherRibbonCategory_otherTwist] at hp hn
  rw [← hp, ← hn, hD]
  convert gaussSum_mul_gaussSumInv (k := ℂ) (C := C) (by convert hS)

end Canon.SpinModular

end
