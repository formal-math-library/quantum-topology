/-
Complex frames of an almost complex pair from spinors.
-/
import Canon.Lemmas.ComparisonTheorems.QuadraticLinking.Characteristic.SignCochain
import Canon.Lemmas.ComparisonTheorems.QuadraticLinking.Characteristic.SpinorAt
import Canon.Lemmas.NegativeDefiniteFilling.LoopSurgery.Structures

/-!
# Complex frames from spinors

Near every point off the punctures an almost complex pair has continuous spinors in a frame of a
spin structure up to signs, and the coordinates by a spinor give a complex frame.  The factors
between the spinors are square roots of the determinants of the changes of these frames, and they
compose up to the signs of the spin structure.

## Main results

* `ComparisonTheorems.QuadraticLinking.continuousAt_solution`: solutions of linear equations on tangent
  spaces are continuous.
* `ComparisonTheorems.QuadraticLinking.exists_isSpinorAt`: continuous spinors.
* `ComparisonTheorems.QuadraticLinking.exists_rootedFrames`: the frames and the roots.
-/

open Bundle Matrix Module Set Filter PoleDegree FloerAnalysis
open scoped Manifold ContDiff Matrix Topology ComplexOrder

noncomputable section

namespace ComparisonTheorems.QuadraticLinking

open Manifold.SpincStructureFour.Existence

/-- **The solution of a continuous system of linear equations on the tangent spaces is
continuous.** -/
theorem continuousAt_solution {E F H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X]
    [IsManifold I 1 X] (hdim : finrank ℝ E = finrank ℝ F) {A : ∀ x : X, TangentSpace I x →ₗ[ℝ] F}
    {x₀ : X}
    (hA : ∀ v : TangentSpace I x₀, ContinuousAt (fun p : TangentBundle I X => A p.1 p.2) ⟨x₀, v⟩)
    (hinj : ∀ᶠ x in 𝓝 x₀, Function.Injective (A x)) {w : F} {s : ∀ x : X, TangentSpace I x}
    (hs : ∀ᶠ x in 𝓝 x₀, A x (s x) = w) :
    ContinuousAt (fun x => (⟨x, s x⟩ : TangentBundle I X)) x₀ := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  set e := trivializationAt E (TangentSpace I) x₀
  have hx₀ : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  let B : X → E →L[ℝ] F := fun x =>
    LinearMap.toContinuousLinearMap ((A x).comp (e.symmL ℝ x).toLinearMap)
  have hBv : ∀ x ∈ e.baseSet, ∀ v, B x v = A x (e.symm x v) := fun x hx v =>
    congrArg (A x) (e.symmL_apply hx v)
  have hB : ContinuousAt B x₀ := continuousAt_clm_apply.2 fun v => by
    have h1 : ContinuousAt (fun x => (⟨x, e.symm x v⟩ : TangentBundle I X)) x₀ :=
      ((e.continuousOn_symm _ (mk_mem_prod hx₀ (mem_univ v))).continuousAt
        ((e.open_baseSet.prod isOpen_univ).mem_nhds (mk_mem_prod hx₀ (mem_univ v)))).comp
        (f := fun x => (x, v)) (by fun_prop)
    refine (ContinuousAt.comp (f := fun x => (⟨x, e.symm x v⟩ : TangentBundle I X)) (hA _)
      h1).congr ?_
    filter_upwards [e.open_baseSet.mem_nhds hx₀] with x hx using (hBv x hx v).symm
  have hequiv : ∀ x ∈ e.baseSet, Function.Injective (A x) → ∃ T : E ≃L[ℝ] F, B x = T := by
    intro x hx hi
    have hi' : Function.Injective ((A x).comp (e.symmL ℝ x).toLinearMap) := by
      refine hi.comp fun u v h => ?_
      have := congrArg (e.continuousLinearMapAt ℝ x) h
      simpa [hx] using this
    exact ⟨(LinearEquiv.ofInjectiveOfFinrankEq _ hi' hdim).toContinuousLinearEquiv, rfl⟩
  rw [FiberBundle.continuousAt_totalSpace]
  refine ⟨continuousAt_id, ?_⟩
  have hev : (fun x => (e (⟨x, s x⟩ : TangentBundle I X)).2) =ᶠ[𝓝 x₀] fun x => (B x).inverse w := by
    filter_upwards [hinj, hs, e.open_baseSet.mem_nhds hx₀] with x hi hx hb
    obtain ⟨T, hT⟩ := hequiv x hb hi
    rw [hT, ContinuousLinearMap.inverse_equiv]
    refine (T.symm_apply_eq.2 ?_).symm
    have h : B x (e (⟨x, s x⟩ : TangentBundle I X)).2 = w :=
      (hBv x hb _).trans ((congrArg (A x) (e.symm_apply_apply_mk hb (s x))).trans hx)
    rw [← h, hT]
    rfl
  refine ContinuousAt.congr ?_ hev.symm
  obtain ⟨T, hT⟩ := hequiv x₀ hx₀ hinj.self_of_nhds
  have hinv : ContinuousAt (ContinuousLinearMap.inverse : (E →L[ℝ] F) → F →L[ℝ] E) (B x₀) := by
    rw [hT]
    exact (contDiffAt_map_inverse (n := 0) T).continuousAt
  exact (ContinuousAt.comp (g := ContinuousLinearMap.inverse) hinv hB).clm_apply continuousAt_const

section Matrix

variable {Z : Type*} [TopologicalSpace Z] {z : Z} {A : Z → Matrix (Fin 2) (Fin 2) ℂ}
  {f f' : Z → Fin 2 → ℂ}

/-- Products of continuous vectors are continuous. -/
theorem continuousAt_dotProduct (hf : ContinuousAt f z) (hf' : ContinuousAt f' z) :
    ContinuousAt (fun z => f z ⬝ᵥ f' z) z :=
  ContinuousAt.comp (f := fun z => (f z, f' z))
    (continuous_fst.dotProduct continuous_snd).continuousAt (hf.prodMk hf')

/-- Images of continuous vectors under continuous matrices are continuous. -/
theorem continuousAt_mulVec (hA : ContinuousAt A z) (hf : ContinuousAt f z) :
    ContinuousAt (fun z => A z *ᵥ f z) z :=
  ContinuousAt.comp (f := fun z => (A z, f z))
    (continuous_fst.matrix_mulVec continuous_snd).continuousAt (hA.prodMk hf)

end Matrix

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] {oX : Manifold.Orientation (𝓡∂ 4) X} {S : AlmostComplexPair oX}
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : M => TangentSpace (𝓡 4) x)}
  {o : Manifold.Orientation (𝓡 4) M} {κ : Type} {L : FrameLifts g o κ}
  {φ : X ≃ₘ^∞⟮𝓡∂ 4, 𝓡 4⟯ M} {i : κ}

/-- The matrices of Clifford multiplication by a continuous family of vectors are continuous. -/
theorem continuousAt_clifford {Z : Type*} [TopologicalSpace Z] {f : Z → TangentBundle (𝓡 4) M}
    {z : Z} (hf : ContinuousAt f z) (hz : (f z).proj ∈ L.baseSet i) :
    ContinuousAt (fun z => L.clifford i (f z).proj (f z).2) z := by
  refine continuousAt_pi.2 fun a => continuousAt_pi.2 fun b => ?_
  exact ContinuousAt.comp (f := f) (((L.contMDiffOn_clifford i a b).continuousOn _ hz).continuousAt
    (((L.isOpen_baseSet i).preimage (FiberBundle.continuous_proj _ _)).mem_nhds hz)) hf

omit [T2Space X] in
/-- Vectors with continuous images under the differential of a diffeomorphism are continuous. -/
theorem continuousAt_diffEquiv_symm {e : ∀ y : M, TangentSpace (𝓡 4) y} {x : X}
    (he : ContinuousAt (fun y => (⟨y, e y⟩ : TangentBundle (𝓡 4) M)) (φ x)) :
    ContinuousAt (fun x => (⟨x, (diffEquiv φ x).symm (e (φ x))⟩ : TangentBundle (𝓡∂ 4) X)) x := by
  have h1 : ∀ x, (⟨x, (diffEquiv φ x).symm (e (φ x))⟩ : TangentBundle (𝓡∂ 4) X) =
      tangentMap (𝓡 4) (𝓡∂ 4) φ.symm ⟨φ x, e (φ x)⟩ := fun x => by
    have h2 : tangentMap (𝓡∂ 4) (𝓡 4) φ ⟨x, (diffEquiv φ x).symm (e (φ x))⟩ = ⟨φ x, e (φ x)⟩ :=
      congrArg (TotalSpace.mk (φ x)) ((diffEquiv φ x).apply_symm_apply _)
    have h3 := congrFun (tangentMap_comp (I := 𝓡∂ 4) (I' := 𝓡 4) (I'' := 𝓡∂ 4) (g := φ.symm)
      (f := φ) (φ.symm.mdifferentiable (by simp)) (φ.mdifferentiable (by simp)))
      ⟨x, (diffEquiv φ x).symm (e (φ x))⟩
    rw [← h2]
    refine Eq.trans ?_ h3
    rw [show (φ.symm ∘ φ : X → X) = id from funext φ.symm_apply_apply, tangentMap_id]
    rfl
  simp only [h1]
  exact ((φ.symm.contMDiff.continuous_tangentMap (by simp)).continuousAt).comp
    (ContinuousAt.comp (f := φ) he φ.continuous.continuousAt)

/-- The projection to the spinors is continuous. -/
theorem continuous_project (s : ℂ × ℂ) : Continuous fun v : ℝ × ℂ => project v s := by
  have := continuous_len
  unfold project
  fun_prop

/-- Some pair is not projected to zero. -/
theorem exists_project_ne_zero {v : ℝ × ℂ} (hv : v ≠ 0) : ∃ s, project v s ≠ 0 := by
  by_contra h
  push Not at h
  have e1 := congrArg Prod.fst (h (1, 0))
  have e2 := congrArg Prod.snd (h (0, 1))
  simp only [project, mul_one, mul_zero, add_zero, zero_add, Prod.fst_zero, Prod.snd_zero,
    Complex.ofReal_eq_zero] at e1 e2
  linarith [len_pos hv]

/-- **Continuous spinors exist near every point off the punctures.** -/
theorem exists_isSpinorAt (hφ : oX.Preserves o φ) {x₀ : X} (hx₀ : x₀ ∉ S.punctures)
    (hi : φ x₀ ∈ L.baseSet i) :
    ∃ (U : Set X) (ψ : X → Fin 2 → ℂ), IsOpen U ∧ x₀ ∈ U ∧
      U ⊆ (S.punctures : Set X)ᶜ ∩ φ ⁻¹' L.baseSet i ∧
        ∀ x ∈ U, ContinuousAt ψ x ∧ IsSpinorAt S L φ i x (ψ x) := by
  obtain ⟨V, e, hVo, hV, he⟩ := exists_isPositiveFrame g o (φ x₀)
  let A : X → Matrix (Fin 2) (Fin 2) ℂ := fun x =>
    cliffordForm (L.clifford i (φ x)) (carriedJ S φ x) fun l => e l (φ x)
  set U₀ : Set X := (S.punctures : Set X)ᶜ ∩ φ ⁻¹' (L.baseSet i ∩ V) with hU₀
  have hU₀o : IsOpen U₀ := S.punctures.finite_toSet.isClosed.isOpen_compl.inter
    (((L.isOpen_baseSet i).inter hVo).preimage φ.continuous)
  have hA : ∀ x ∈ U₀, ContinuousAt A x := fun x hx => by
    refine tendsto_finsetSum _ fun l _ => ?_
    have h1 : ContinuousAt (fun y => (⟨y, e l y⟩ : TangentBundle (𝓡 4) M)) (φ x) :=
      ((he.smooth l).continuousOn _ hx.2.2).continuousAt (hVo.mem_nhds hx.2.2)
    have h2 : ContinuousAt (fun x => (⟨x, S.J x ((diffEquiv φ x).symm (e l (φ x)))⟩ :
        TangentBundle (𝓡∂ 4) X)) x :=
      ContinuousAt.comp (f := fun x => (⟨x, (diffEquiv φ x).symm (e l (φ x))⟩ :
        TangentBundle (𝓡∂ 4) X)) (S.continuousAt_J_bundle hx.1) (continuousAt_diffEquiv_symm h1)
    have h3 := ((φ.contMDiff.continuous_tangentMap (by simp)).continuousAt).comp h2
    have h4 := continuousAt_clifford (L := L) (i := i)
      (h1.comp (f := φ) φ.continuous.continuousAt) hx.2.1
    have h5 := continuousAt_clifford (L := L) (i := i) h3 hx.2.1
    exact ((continuous_id.matrix_conjTranspose.continuousAt.comp h4).mul h5)
  have hbasis : ∀ x ∈ U₀, pole (A x) ≠ 0 ∧ ∀ b : Basis (Fin 4) ℝ (TangentSpace (𝓡 4) (φ x)),
      (∀ k l, g.inner (φ x) (b k) (b l) = if k = l then 1 else 0) →
        cliffordForm (L.clifford i (φ x)) (carriedJ S φ x) b = A x := fun x hx => by
    obtain ⟨b, hb, -⟩ := he.positive _ hx.2.2
    have hbo : ∀ k l, g.inner (φ x) (b k) (b l) = if k = l then 1 else 0 := fun k l => by
      rw [hb, hb]; exact he.ortho _ hx.2.2 k l
    have hbA : cliffordForm (L.clifford i (φ x)) (carriedJ S φ x) b = A x :=
      congrArg (cliffordForm _ _) (funext hb)
    exact ⟨hbA ▸ (isCliffordMap_clifford L hx.2.1).pole_ne_zero
      (isPositiveComplex_carriedJ S hφ hx.1) hbo,
      fun b' hb' => (cliffordForm_eq hb' hbo).trans hbA⟩
  obtain ⟨s, hs⟩ := exists_project_ne_zero (hbasis x₀ ⟨hx₀, hi, hV⟩).1
  have hpole : Continuous pole := by
    unfold pole
    fun_prop
  have hp : ∀ x ∈ U₀, ContinuousAt (fun x => project (pole (A x)) s) x := fun x hx =>
    ((continuous_project s).comp hpole).continuousAt.comp (hA x hx)
  refine ⟨U₀ ∩ (fun x => project (pole (A x)) s) ⁻¹' {0}ᶜ,
    fun x => ![(project (pole (A x)) s).1, (project (pole (A x)) s).2],
    (continuousOn_of_forall_continuousAt hp).isOpen_inter_preimage hU₀o isOpen_compl_singleton,
    ⟨⟨hx₀, hi, hV⟩, hs⟩, fun x hx => ⟨hx.1.1, hx.1.2.1⟩, fun x hx => ⟨?_, ?_, fun b hb => ?_⟩⟩
  · refine continuousAt_pi.2 fun k => ?_
    fin_cases k
    exacts [(hp x hx.1).fst, (hp x hx.1).snd]
  · exact fun h0 => hx.2 (Prod.ext (congrFun h0 0) (congrFun h0 1))
  · rw [(hbasis x hx.1).2 b hb]
    exact isSpinor_project _ s

/-- **The coordinates by a continuous spinor have a continuous frame.** -/
theorem exists_spinorFrame (hφ : oX.Preserves o φ) {x₀ : X} (hx₀ : x₀ ∉ S.punctures)
    (hi : φ x₀ ∈ L.baseSet i) :
    ∃ (U : Set X) (ψ : X → Fin 2 → ℂ) (v : Fin 2 → ∀ x : X, TangentSpace (𝓡∂ 4) x), IsOpen U ∧
      x₀ ∈ U ∧ U ⊆ (S.punctures : Set X)ᶜ ∩ φ ⁻¹' L.baseSet i ∧
        (∀ x ∈ U, ContinuousAt ψ x ∧ IsSpinorAt S L φ i x (ψ x)) ∧
          ∀ k, ∀ x ∈ U, ContinuousAt (fun x => (⟨x, v k x⟩ : TangentBundle (𝓡∂ 4) X)) x ∧
            spinorMap S L φ i x (ψ x) (v k x) = Pi.single k 1 := by
  obtain ⟨U, ψ, hUo, hxU, hU, hψ⟩ := exists_isSpinorAt (S := S) (L := L) hφ hx₀ hi
  have hdim : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ (Fin 2 → ℂ) := by
    rw [finrank_euclideanSpace_fin, Module.finrank_pi_fintype]
    simp
  have hinj : ∀ x ∈ U, Function.Injective (spinorMap S L φ i x (ψ x)) := fun x hx =>
    (hψ x hx).2.injective_spinorMap hφ (hU hx).1 (hU hx).2
  have hsurj : ∀ x ∈ U, ∀ w, ∃ v, spinorMap S L φ i x (ψ x) v = w := fun x hx =>
    (LinearEquiv.ofInjectiveOfFinrankEq _ (hinj x hx) hdim).surjective
  classical
  let v : Fin 2 → ∀ x : X, TangentSpace (𝓡∂ 4) x := fun k x =>
    if h : ∃ v, spinorMap S L φ i x (ψ x) v = Pi.single k 1 then h.choose else 0
  have hv : ∀ k, ∀ x ∈ U, spinorMap S L φ i x (ψ x) (v k x) = Pi.single k 1 := fun k x hx => by
    simp only [v, dif_pos (hsurj x hx (Pi.single k 1))]
    exact (hsurj x hx (Pi.single k 1)).choose_spec
  refine ⟨U, ψ, v, hUo, hxU, hU, hψ, fun k x hx => ⟨continuousAt_solution hdim (fun u => ?_)
    (eventually_of_mem (hUo.mem_nhds hx) hinj) (eventually_of_mem (hUo.mem_nhds hx) (hv k)),
    hv k x hx⟩⟩
  have h0 : ContinuousAt (fun p : TangentBundle (𝓡∂ 4) X => ψ p.1) ⟨x, u⟩ :=
    ContinuousAt.comp (f := TotalSpace.proj) (hψ x hx).1
      (FiberBundle.continuous_proj (EuclideanSpace ℝ (Fin 4)) (TangentSpace (𝓡∂ 4))).continuousAt
  have hφt : Continuous (tangentMap (𝓡∂ 4) (𝓡 4) φ) := φ.contMDiff.continuous_tangentMap (by simp)
  have h1 := continuousAt_clifford (L := L) (i := i) (z := (⟨x, u⟩ : TangentBundle (𝓡∂ 4) X))
    hφt.continuousAt (hU hx).2
  have h2 := continuousAt_clifford (L := L) (i := i) (ContinuousAt.comp hφt.continuousAt
    (S.continuousAt_J_bundle (p := ⟨x, u⟩) (hU hx).1)) (hU hx).2
  exact (continuousAt_mulVec h1 h0).sub ((continuousAt_mulVec h2 h0).const_smul Complex.I)

/-- The frame of two vector fields. -/
def fieldFrame (S : AlmostComplexPair oX) {U : Set X} (hU : U ⊆ (S.punctures : Set X)ᶜ)
    {v : Fin 2 → ∀ x : X, TangentSpace (𝓡∂ 4) x}
    (hv : ∀ k, ∀ x ∈ U, ContinuousAt (fun x => (⟨x, v k x⟩ : TangentBundle (𝓡∂ 4) X)) x) :
    C(U, S.Pairs) where
  toFun x := ⟨⟨x, (v 0 x, v 1 x)⟩, hU x.2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ((FiberBundle.Prod.isInducing_diag _ _ _ _).continuous_iff.2
      (Continuous.prodMk ?_ ?_)) _
    · exact (continuousOn_of_forall_continuousAt (hv 0)).comp_continuous continuous_subtype_val
        fun x => x.2
    · exact (continuousOn_of_forall_continuousAt (hv 1)).comp_continuous continuous_subtype_val
        fun x => x.2

/-- **Frames with roots from lifts of the changes of frames.** -/
theorem exists_rootedFrames (hφ : oX.Preserves o φ) (L : FrameLifts g o κ) {c : κ → X}
    (hc : ∀ i, c i ∉ S.punctures ∧ φ (c i) ∈ L.baseSet i) :
    ∃ F : RootedFrames S κ,
      (∀ i, IsOpen (F.dom i) ∧ c i ∈ F.dom i ∧ F.dom i ⊆ φ ⁻¹' L.baseSet i) ∧
        ∀ i j k, F.sign i j k = L.sign i j k := by
  choose U ψ v hUo hcU hU hψ hv using fun i =>
    exists_spinorFrame (S := S) (L := L) hφ (hc i).1 (hc i).2
  let p : κ → X → ℂ := fun i x => star (ψ i x) ⬝ᵥ ψ i x
  let q : κ → κ → X → ℂ := fun i j x => star (ψ i x) ⬝ᵥ (L.plus i j (φ x) *ᵥ ψ j x)
  have hmem : ∀ {i j x}, x ∈ U i → x ∈ U j → φ x ∈ L.baseSet i ∩ L.baseSet j := fun hi hj =>
    ⟨(hU _ hi).2, (hU _ hj).2⟩
  -- the factor between two spinors
  have hfac : ∀ i j x, x ∈ U i → x ∈ U j → ∃ a : ℂ, a ≠ 0 ∧
      L.plus i j (φ x) *ᵥ ψ j x = a • ψ i x ∧ q i j x ≠ 0 ∧ p i x / q i j x = a⁻¹ := by
    intro i j x hi hj
    obtain ⟨a, ha, h⟩ := (hψ i x hi).2.exists_smul_eq ((hψ j x hj).2.plus (hmem hi hj)) hφ
      (hU i hi).1 (hU i hi).2
    have hp : p i x ≠ 0 := dotProduct_star_self_eq_zero.not.2 (hψ i x hi).2.ne_zero
    have hq : q i j x = a * p i x := by
      simp only [q, p, h, dotProduct_smul, smul_eq_mul]
    exact ⟨a, ha, h, by rw [hq]; exact mul_ne_zero ha hp, by rw [hq]; field_simp⟩
  refine ⟨⟨U, fun i => fieldFrame S (fun x hx => (hU i hx).1) fun k x hx => (hv i k x hx).1,
    fun i x => rfl, fun i j x => p i x / q i j x, fun i j => ?_, fun i j x hi hj => ?_, L.sign,
    fun i j k x hx => ?_⟩, fun i => ⟨hUo i, hcU i, fun x hx => (hU i hx).2⟩, fun i j k => rfl⟩
  · refine continuousOn_of_forall_continuousAt fun x hx => ?_
    have hstar : ContinuousAt (fun x => star (ψ i x)) x :=
      continuous_star.continuousAt.comp (hψ i x hx.1).1
    have hplus : ContinuousAt (fun x => L.plus i j (φ x)) x := continuousAt_pi.2 fun a =>
      continuousAt_pi.2 fun b => ContinuousAt.comp (f := φ)
        (((L.contMDiffOn_plus i j a b).continuousOn _ (hmem hx.1 hx.2)).continuousAt
          (((L.isOpen_baseSet i).inter (L.isOpen_baseSet j)).mem_nhds (hmem hx.1 hx.2)))
        φ.continuous.continuousAt
    have hp : ContinuousAt (p i) x := continuousAt_dotProduct hstar (hψ i x hx.1).1
    have hq : ContinuousAt (q i j) x :=
      continuousAt_dotProduct hstar (continuousAt_mulVec hplus (hψ j x hx.2).1)
    obtain ⟨-, -, -, hq0, -⟩ := hfac i j x hx.1 hx.2
    exact hp.div hq hq0
  · obtain ⟨a, ha, h, -, hr⟩ := hfac i j x hi hj
    have h1 := (hψ i x hi).2.isRootedChange hφ (hU i hi).1 (hmem hi hj) ha h
      (v := fun k => v i k x) (w := fun k => v j k x) (fun k => (hv i k x hi).2)
      fun k => (hv j k x hj).2
    rw [← hr] at h1
    exact h1
  · obtain ⟨a, ha, h₁, -, hr₁⟩ := hfac i j x hx.1.1 hx.1.2
    obtain ⟨b, hb, h₂, -, hr₂⟩ := hfac j k x hx.1.2 hx.2
    obtain ⟨d, hd, h₃, -, hr₃⟩ := hfac i k x hx.1.1 hx.2
    have h := congrArg (· *ᵥ ψ k x) (L.plus_mul i j k (φ x)
      ⟨hmem hx.1.1 hx.1.2, (hU k hx.2).2⟩)
    simp only [← Matrix.mulVec_mulVec, h₂, Matrix.mulVec_smul, h₁, Matrix.smul_mulVec, h₃,
      smul_smul] at h
    have h' : b * a = (-1) ^ (L.sign i j k).val * d :=
      smul_left_injective ℂ (hψ i x hx.1.1).2.ne_zero h
    simp only [hr₁, hr₂, hr₃]
    rw [← _root_.mul_inv_rev, h', mul_inv]
    rcases neg_one_pow_eq_or ℂ (L.sign i j k).val with h0 | h0 <;> simp [h0]

end ComparisonTheorems.QuadraticLinking

end
