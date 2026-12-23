/-
The tangent data of a smooth family of p₁-structures on a collar.
-/
import Canon.Bordism.HirzebruchDefect
import Canon.Lemmas.Bordism.P1.ComplexData
import Canon.Lemmas.Bordism.P1.Smoothing
import Canon.Lemmas.Manifold.HalfLine

/-!
# The data of p₁-structures on a collar

Let `β` be a smooth family of p₁-structures on a three-manifold `M`, one for every time.  The
outward normal and `β` trivialise the complexified tangent bundle of `[0, ∞) × M`, and the real part
of the trivialisation gives tangent data on `[0, ∞) × M`, whose Pontryagin form is zero.

## Main definitions

* `Manifold.P1Lift.IsSmoothFamily`: smooth families of p₁-structures.
* `Manifold.collarP1`: the trivialisation.
* `Manifold.collarData`: the tangent data.

## Main results

* `Manifold.form_collarData`: their form is zero.
-/

open scoped Manifold ContDiff Topology
open Filter Set Function Module

noncomputable section

namespace Manifold

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- A family of linear maps of the tangent spaces which is smooth on the tangent bundle is smooth at
every point. -/
theorem isSmoothCoframeAt_of_contMDiff {Φ : M → E →L[ℝ] P}
    (h : ContMDiff I.tangent 𝓘(ℝ, P) ∞ fun q : TangentBundle I M => Φ q.proj q.2) (x : M) :
    IsSmoothCoframeAt I Φ x := by
  have hv : ∀ v : E, ContMDiffAt I 𝓘(ℝ, P) ∞
      (fun y => (Φ y).comp (tangentCoordChange I x y y) v) x := fun v => by
    let s : (y : M) → TangentSpace I y := fun y => show E from tangentCoordChange I x y y v
    have hs : ContMDiffAt I I.tangent ∞ (fun y => (⟨y, s y⟩ : TangentBundle I M)) x := by
      refine (Bundle.contMDiffAt_section x).2
        ((contMDiffAt_const (c := v)).congr_of_eventuallyEq ?_)
      filter_upwards [extChartAt_source_mem_nhds (I := I) x] with y hy
      exact (tangentCoordChange_comp ⟨⟨hy, mem_extChartAt_source y⟩, hy⟩).trans
        (tangentCoordChange_self hy)
    exact (h _).comp x hs
  let b := finBasis ℝ E
  refine (ContMDiffAt.sum (t := Finset.univ) fun j _ => (ContinuousLinearMap.smulRightL ℝ E P
    (b.coord j).toContinuousLinearMap).contMDiff.contMDiffAt.comp x
      (hv (b j))).congr_of_eventuallyEq
    (Eventually.of_forall fun y => ContinuousLinearMap.ext fun v => ?_)
  conv_lhs => rw [← b.sum_repr v, map_sum]
  simp

open P1Lift.Smoothing in
/-- **A p₁-structure is injective on the complexified tangent spaces.** -/
theorem P1Lift.eq_zero_of_add_I_smul_eq_zero {o : Orientation I M} {k : ℕ}
    (α : P1Lift o k) {x : M} {w w' : (Fin k → ℝ) × TangentSpace I x}
    (h : α.toFun x w + Complex.I • α.toFun x w' = 0) : w = 0 ∧ w' = 0 := by
  obtain ⟨r, hr, -, hdet⟩ := α.det_sign x (finBasis ℝ E)
  obtain ⟨b, hb⟩ := exists_basis_stabilizedFrame (I := I) α.add_finrank (x := x) (finBasis ℝ E)
  rw [← hb] at hdet
  set N : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j => α.toFun x (b j) i
  have hN : ∀ w, α.toFun x w = N.mulVec fun j => (b.repr w j : ℂ) := fun w => by
    conv_lhs => rw [← b.sum_repr w, map_sum]
    ext i
    simp [N, Matrix.mulVec, dotProduct, mul_comm]
  have h1 : N.mulVec (fun j => (b.repr w j : ℂ) + Complex.I * b.repr w' j) = 0 := by
    rw [← h, hN, hN, ← Matrix.mulVec_smul, ← Matrix.mulVec_add]
    rfl
  have h2 := Matrix.eq_zero_of_mulVec_eq_zero (by rw [hdet]; exact_mod_cast hr) h1
  have h3 : ∀ j, b.repr w j = 0 ∧ b.repr w' j = 0 := fun j => by
    have h4 := Complex.ext_iff.1 (congrFun h2 j)
    simpa using h4
  exact ⟨b.repr.map_eq_zero_iff.1 (Finsupp.ext fun j => (h3 j).1),
    b.repr.map_eq_zero_iff.1 (Finsupp.ext fun j => (h3 j).2)⟩

end General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {o : Orientation I M}

/-- A family of p₁-structures is smooth when it is smooth in the parameter and on the tangent
bundle. -/
def P1Lift.IsSmoothFamily (β : ℝ → P1Lift o 0) : Prop :=
  ContMDiff (𝓘(ℝ, ℝ).prod I.tangent) 𝓘(ℝ, Fin 3 → ℂ) ∞
    fun q : ℝ × TangentBundle I M => (β q.1).toFun q.2.proj (0, q.2.2)

/-- A constant family is smooth when the structure is smooth on the tangent bundle. -/
theorem P1Lift.isSmoothFamily_const_iff {α : P1Lift o 0} :
    (P1Lift.IsSmoothFamily fun _ : ℝ => α) ↔ ContMDiff I.tangent 𝓘(ℝ, Fin 3 → ℂ) ∞
      fun q : TangentBundle I M => α.toFun q.proj (0, q.2) :=
  ⟨fun h => ContMDiff.comp (g := fun q : ℝ × TangentBundle I M => α.toFun q.2.proj (0, q.2.2)) h
    (contMDiff_const (c := (0 : ℝ)) |>.prodMk contMDiff_id),
    fun h => ContMDiff.comp h contMDiff_snd⟩

/-- The pull-back of a smooth family is smooth. -/
theorem P1Lift.IsSmoothFamily.of_eq {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']
    {o' : Orientation I' M'} {β : ℝ → P1Lift o 0} {β' : ℝ → P1Lift o' 0}
    (hβ' : P1Lift.IsSmoothFamily β') {f : M → M'} (hf : ContMDiff I I' ∞ f)
    (h : ∀ (t : ℝ) (x : M) (v : TangentSpace I x),
      (β t).toFun x (0, v) = (β' t).toFun (f x) (0, mfderiv I I' f x v)) :
    P1Lift.IsSmoothFamily β := by
  have h1 : ContMDiff (𝓘(ℝ, ℝ).prod I.tangent) (𝓘(ℝ, ℝ).prod I'.tangent) ∞
      (Prod.map id (tangentMap I I' f) : ℝ × TangentBundle I M → ℝ × TangentBundle I' M') :=
    contMDiff_id.prodMap (hf.contMDiff_tangentMap (by simp))
  exact (ContMDiff.comp hβ' h1).congr fun q => h q.1 q.2.proj q.2.2

/-- The model space of a collar of a manifold modelled on `E`. -/
abbrev CollarModel (E : Type*) : Type _ := EuclideanSpace ℝ (Fin 1) × E

/-- Multiplication by `i` on `ℂ⁴`. -/
def mulI : (Fin 4 → ℂ) →L[ℝ] (Fin 4 → ℂ) := Complex.I • ContinuousLinearMap.id ℝ (Fin 4 → ℂ)

/-- The square of the multiplication by `i`. -/
theorem mulI_mul_mulI : mulI * mulI = -1 := by
  ext v i
  simp [mulI, ← mul_assoc]

/-- The trivialisation of the complexified tangent bundle of `[0, ∞) × M` by the outward normal and
a family of p₁-structures. -/
def collarP1 (β : ℝ → P1Lift o 0) (p : EuclideanHalfSpace 1 × M) :
    CollarModel E →L[ℝ] (Fin 4 → ℂ) :=
  LinearMap.toContinuousLinearMap (LinearMap.vecCons
    (-((Complex.ofRealCLM.comp (EuclideanSpace.proj (0 : Fin 1))).comp
      (ContinuousLinearMap.fst ℝ _ _)).toLinearMap)
    ((show (Fin 0 → ℝ) × E →ₗ[ℝ] (Fin 3 → ℂ) from
      (β (p.1.1 0)).toFun p.2) ∘ₗ LinearMap.inr ℝ _ _ ∘ₗ LinearMap.snd ℝ _ _))

/-- The value of the trivialisation. -/
theorem collarP1_apply (β : ℝ → P1Lift o 0) (p : EuclideanHalfSpace 1 × M)
    (u : CollarModel E) : collarP1 β p u = Fin.cons (-(u.1 0 : ℂ))
      ((β (p.1.1 0)).toFun p.2 (0, (show TangentSpace I p.2 from u.2))) := rfl

/-- The trivialisation is smooth for a smooth family. -/
theorem isSmoothCoframeAt_collarP1 {β : ℝ → P1Lift o 0} (hβ : P1Lift.IsSmoothFamily β)
    (p : EuclideanHalfSpace 1 × M) : IsSmoothCoframeAt ((𝓡∂ 1).prod I) (collarP1 β) p := by
  refine isSmoothCoframeAt_of_contMDiff (contMDiff_pi_space.2 fun i => ?_) p
  have hf : ContMDiff ((𝓡∂ 1).prod I).tangent (𝓡∂ 1).tangent ∞
      (tangentMap ((𝓡∂ 1).prod I) (𝓡∂ 1) (Prod.fst : EuclideanHalfSpace 1 × M → _)) :=
    (contMDiff_fst (n := ∞)).contMDiff_tangentMap (by simp)
  have hs : ContMDiff ((𝓡∂ 1).prod I).tangent I.tangent ∞
      (tangentMap ((𝓡∂ 1).prod I) I (Prod.snd : EuclideanHalfSpace 1 × M → _)) :=
    (contMDiff_snd (n := ∞)).contMDiff_tangentMap (by simp)
  have hf1 : ∀ q : TangentBundle ((𝓡∂ 1).prod I) (EuclideanHalfSpace 1 × M),
      tangentMap ((𝓡∂ 1).prod I) (𝓡∂ 1) (Prod.fst : EuclideanHalfSpace 1 × M → _) q =
        ⟨q.proj.1, (show CollarModel E from q.2).1⟩ := fun q => by
    unfold tangentMap
    erw [mfderiv_fst]
    rfl
  have hs1 : ∀ q : TangentBundle ((𝓡∂ 1).prod I) (EuclideanHalfSpace 1 × M),
      tangentMap ((𝓡∂ 1).prod I) I (Prod.snd : EuclideanHalfSpace 1 × M → _) q =
        ⟨q.proj.2, (show CollarModel E from q.2).2⟩ := fun q => by
    unfold tangentMap
    erw [mfderiv_snd]
    rfl
  refine Fin.cases ?_ (fun j => ?_) i
  · have h := (contMDiff_snd_tangentBundle_modelSpace (EuclideanHalfSpace 1) (𝓡∂ 1)
      (n := ∞)).comp hf
    have h' := (-(Complex.ofRealCLM.comp (EuclideanSpace.proj (0 : Fin 1)))).contMDiff.comp h
    refine h'.congr fun q => ?_
    show -((((show CollarModel E from q.2).1 0 : ℝ)) : ℂ) =
      -(((show EuclideanSpace ℝ (Fin 1) from
        (tangentMap ((𝓡∂ 1).prod I) (𝓡∂ 1) Prod.fst q).2) 0 : ℝ) : ℂ)
    rw [hf1]
  · have ht : ContMDiff ((𝓡∂ 1).prod I).tangent 𝓘(ℝ, ℝ) ∞
        fun q : TangentBundle ((𝓡∂ 1).prod I) (EuclideanHalfSpace 1 × M) =>
          halfLineCoord q.proj.1 :=
      contMDiff_halfLineCoord.comp (contMDiff_fst.comp (Bundle.contMDiff_proj _))
    refine (contMDiff_pi_space.1 (ContMDiff.comp hβ (ht.prodMk hs)) j).congr fun q => ?_
    simp only [Function.comp_apply, hs1]
    rfl

/-- The trivialisation is an isomorphism from the complexified tangent spaces. -/
theorem isInvertible_complexExtension_collarP1 (β : ℝ → P1Lift o 0)
    (p : EuclideanHalfSpace 1 × M) :
    (complexExtension mulI (collarP1 β p)).IsInvertible := by
  have hinj : Injective (complexExtension mulI (collarP1 β p)) := by
    refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
    have h : ∀ i, collarP1 β p w.1 i + Complex.I * collarP1 β p w.2 i = 0 := fun i => congrFun hw i
    have h0 := Complex.ext_iff.1 (h 0)
    have h1 := P1Lift.eq_zero_of_add_I_smul_eq_zero (β (p.1.1 0))
      (w := (0, (show TangentSpace I p.2 from w.1.2)))
      (w' := (0, (show TangentSpace I p.2 from w.2.2))) (funext fun j => h j.succ)
    have h2 : w.1.1 0 = 0 ∧ w.2.1 0 = 0 := by
      simpa [collarP1_apply] using h0
    refine Prod.ext (Prod.ext ?_ (Prod.ext_iff.1 h1.1).2) (Prod.ext ?_ (Prod.ext_iff.1 h1.2).2)
    · ext i
      rw [Subsingleton.elim i 0]
      exact h2.1
    · ext i
      rw [Subsingleton.elim i 0]
      exact h2.2
  have hd : finrank ℝ (CollarModel E × CollarModel E) = finrank ℝ (Fin 4 → ℂ) := by
    have h3 : finrank ℝ E = 3 := (zero_add _).symm.trans (β 0).add_finrank
    simp [finrank_prod, finrank_pi_fintype ℝ, Complex.finrank_real_complex, h3]
  exact ⟨(LinearEquiv.ofInjectiveOfFinrankEq (complexExtension mulI (collarP1 β p)).toLinearMap hinj
    hd).toContinuousLinearEquiv, rfl⟩

/-- **The tangent data of a smooth family of p₁-structures** on `[0, ∞) × M`. -/
def collarData {β : ℝ → P1Lift o 0} (hβ : P1Lift.IsSmoothFamily β) :
    TangentData ((𝓡∂ 1).prod I) (EuclideanHalfSpace 1 × M) (Fin 4 → ℂ) :=
  TangentData.ofComplex (isSmoothCoframeAt_collarP1 hβ) (isInvertible_complexExtension_collarP1 β)

/-- Their Pontryagin form is zero. -/
theorem form_collarData {β : ℝ → P1Lift o 0} (hβ : P1Lift.IsSmoothFamily β)
    (p : EuclideanHalfSpace 1 × M) : (collarData hβ).form p = 0 :=
  FurtherNotions.P1.form_eq_zero_of_isComplexAt mulI_mul_mulI
    (.of_forall (TangentData.isComplexAt_ofComplex mulI_mul_mulI _ _))

/-- The data at a point depend on the structure at its time alone. -/
theorem agreeAt_collarData {β γ : ℝ → P1Lift o 0} (hβ : P1Lift.IsSmoothFamily β)
    (hγ : P1Lift.IsSmoothFamily γ) {p : EuclideanHalfSpace 1 × M}
    (h : β (p.1.1 0) = γ (p.1.1 0)) : (collarData hβ).AgreeAt (collarData hγ) p := by
  have h1 : collarP1 β p = collarP1 γ p := by
    rw [collarP1, collarP1, h]
  refine ⟨h1, ?_⟩
  show (ContinuousLinearMap.fst ℝ _ _).comp (complexExtension mulI (collarP1 β p)).inverse =
    (ContinuousLinearMap.fst ℝ _ _).comp (complexExtension mulI (collarP1 γ p)).inverse
  rw [h1]

end Manifold

end
