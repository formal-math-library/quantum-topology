/-
Two arcs in the tensor square of the vacuum circle.
-/
import Canon.Lemmas.ConformalNet.Dual.CircleBuild
import Canon.Lemmas.ConformalNet.Dual.CircleCyclic
import Canon.Lemmas.ConformalNet.Dual.CounitImages
import Canon.Lemmas.ConformalNet.Dual.FourArcs
import Canon.Lemmas.ConformalNet.Dual.FoldedVacuumCoevaluation
import Canon.Lemmas.ConformalNet.Dual.StandardArc
import Canon.Lemmas.VonNeumann.AdjunctionExpectation
import Canon.Lemmas.VonNeumann.AdjunctionPullback
import Canon.Lemmas.VonNeumann.SpatialTensor.Separable

/-!
# Two arcs in the tensor square of the vacuum circle

For a finite net two separated arcs of a vacuum circle generate an algebra in standard form, so
the circle is a corner of its square, one arc on each factor. The square is also the standard
space of the gluing interval of the folded net, with its right action on the gluing arcs of the
coevaluation and its left action near each end on the arc that continues one of them. So the
vacuum sector of the coevaluation lies in the standard space as a right module, and the
continuations of its gluing arcs act there as elements of the gluing interval.

## Main results

* `ConformalNet.Net.CircleRep.IsVacuum.exists_isometry_tensor`: the corner.
* `ConformalNet.Net.IsCoevaluation.exists_crossingIsometry`: the embedding of the vacuum sector.
-/

open Set VonNeumannAlgebra TomitaTakesaki
open scoped ContDiff InnerProductSpace

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instHomCoe instElementsCoe instElementsRepCoe

namespace Net

variable {A T : Net} {C : CircleRep A}

/-- **Two separated arcs are a corner of the square of the circle.** -/
theorem CircleRep.IsVacuum.exists_isometry_tensor (hC : C.IsVacuum) (hA : A.IsConformal)
    (hf : A.IsFinite) {P Q : Interval} (h : P.Separated Q) :
    ∃ v : C.space →L[ℂ] HilbertTensor C.space C.space,
      ContinuousLinearMap.adjoint v ∘L v = 1 ∧
      (∀ x, v ∘L C.act P h.left_length x = leftAmp (C.act P h.left_length x) ∘L v) ∧
      ∀ y, v ∘L C.act Q h.right_length y = rightAmp (C.act Q h.right_length y) ∘L v := by
  have hQ := h.right_length
  have hP := h.left_length
  have := hA.separable P
  have := hA.separable Q
  -- each arc is in standard form on the circle
  obtain ⟨S₁, W₁, hW₁, -⟩ := hC.exists_standardForm hA hP
    (K := ⟨P.hi, P.lo + 4, by linarith⟩)
    (show P.lo + 4 - P.hi < 4 by linarith [P.lt]) rfl rfl
  obtain ⟨S₂, W₂, hW₂, -⟩ := hC.exists_standardForm hA hQ
    (K := ⟨Q.hi, Q.lo + 4, by linarith⟩)
    (show Q.lo + 4 - Q.hi < 4 by linarith [Q.lt]) rfl rfl
  obtain ⟨S, U, hl, hr, -, -, -⟩ := S₁.exists_tensor S₂
  -- the two arcs generate an algebra with a cyclic separating vector
  let π := C.pairRep hA h (M := A.alg P) (N := A.alg Q) (NormalStarAlgHom.id (A.alg P).alg)
    (NormalStarAlgHom.id (A.alg Q).alg)
  have hπ : IsNormalMap fun z => π z := C.pairRep_normal hA h _ _
  have hmem : ∀ z, z ∈ C.twoArcs P Q hP hQ ↔ z ∈ IsNormalMap.range π hπ := fun z => by
    have key := C.mem_twoArcs_iff_exists_pairRep hA h (R := tensorAlg (A.alg P) (A.alg Q))
      (NormalStarAlgHom.id (A.alg P).alg) (NormalStarAlgHom.id (A.alg Q).alg)
      (NormalStarAlgHom.id (tensorAlg (A.alg P) (A.alg Q)).alg) Function.surjective_id
      Function.surjective_id Function.bijective_id z
    exact key.trans IsNormalMap.mem_range.symm
  have hle : C.twoArcs P Q hP hQ = IsNormalMap.range π hπ := SetLike.ext hmem
  obtain ⟨Ω, hΩ⟩ : ∃ Ω, IsCyclicSeparating (IsNormalMap.range π hπ) Ω := by
    rw [← hle]
    obtain ⟨Ω, h₁, h₂⟩ := hC.exists_cyclic hA hf (J := P) (K := ⟨P.hi, Q.lo, h.1⟩) hP
      (show Q.lo - P.hi < 4 by linarith [P.lt, Q.lt, h.2])
    refine ⟨Ω, h₁.mono (image_mono fun z hz => subset_generated _ (Or.inl hz)),
      h₂.mono (image_mono fun z hz => ?_)⟩
    have hle' := C.twoArcs_le_commutant (a := P.lo) (b := P.hi) (c := Q.lo) (d := Q.hi) P.lt h.1
      Q.lt h.2 hP (by linarith [P.lt, Q.lt, h.2]) hQ (by linarith [P.lt, Q.lt, h.1])
    exact mem_commutant_iff.2 fun g hg => ((mem_commutant_iff.1 (hle' hg)) z
      (subset_generated _ (Or.inl hz))).symm
  -- so it is a corner of the standard space of the tensor product
  obtain ⟨-, v', -, hv', -, hvl', -⟩ := S.exists_isometry_of_surjective hΩ.standardForm
    (IsNormalMap.toRange π hπ) (IsNormalMap.toRange_surjective π hπ)
  let v : C.space →L[ℂ] S.space := v'
  have hv : ContinuousLinearMap.adjoint v ∘L v = 1 := hv'
  have hvl : ∀ z a, v (π z a) = S.rep z (v a) := hvl'
  let w : S.space →L[ℂ] HilbertTensor C.space C.space :=
    HilbertTensor.map (W₁ : S₁.space →L[ℂ] C.space) (W₂ : S₂.space →L[ℂ] C.space) ∘L
      (U : S.space →L[ℂ] HilbertTensor S₁.space S₂.space)
  have hWW : ∀ {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
      (W : X ≃ₗᵢ[ℂ] C.space),
      ContinuousLinearMap.adjoint (W : X →L[ℂ] C.space) ∘L (W : X →L[ℂ] C.space) = 1 :=
    fun W => ContinuousLinearMap.ext fun a => ext_inner_left ℂ fun b => by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
      exact W.inner_map_map b a
  have hw : ∀ a b, ⟪w a, w b⟫_ℂ = ⟪a, b⟫_ℂ := fun a b => by
    rw [← ContinuousLinearMap.adjoint_inner_right]
    show ⟪a, ContinuousLinearMap.adjoint w (w b)⟫_ℂ = _
    simp only [w, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_apply,
      HilbertTensor.adjoint_map]
    rw [← ContinuousLinearMap.comp_apply (HilbertTensor.map _ _) (HilbertTensor.map _ _),
      ← HilbertTensor.map_comp, hWW, hWW, HilbertTensor.map_one, one_apply_eq_self,
      ContinuousLinearMap.adjoint_inner_right]
    exact U.inner_map_map a b
  refine ⟨w ∘L v, ContinuousLinearMap.ext fun a => ext_inner_left ℂ fun b => ?_, fun x => ?_,
    fun y => ?_⟩
  · rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
    show ⟪w (v b), w (v a)⟫_ℂ = ⟪b, a⟫_ℂ
    rw [hw, ← ContinuousLinearMap.adjoint_inner_right v]
    exact congrArg (⟪b, ·⟫_ℂ) (DFunLike.congr_fun hv a)
  · refine ContinuousLinearMap.ext fun a => ?_
    have h₀ : π (leftFactor _ x) = C.act P hP x := C.pairRep_left hA h _ _ x
    show HilbertTensor.map (W₁ : S₁.space →L[ℂ] C.space) (W₂ : S₂.space →L[ℂ] C.space)
        (U (v (C.act P hP x a))) = leftAmp (C.act P hP x) (w (v a))
    rw [← h₀]
    refine (congrArg (fun z => HilbertTensor.map (W₁ : S₁.space →L[ℂ] C.space)
      (W₂ : S₂.space →L[ℂ] C.space) (U z)) (hvl (leftFactor _ x) a)).trans ?_
    rw [hl, h₀]
    exact DFunLike.congr_fun (map_comp_leftAmp (p := (W₁ : S₁.space →L[ℂ] C.space)) (q := (W₂ : S₂.space →L[ℂ] C.space))
      (s := S₁.rep x) (a := C.act P hP x)
      (ContinuousLinearMap.ext fun z => hW₁ x z)) (U (v a))
  · refine ContinuousLinearMap.ext fun a => ?_
    have h₀ : π (rightFactor _ y) = C.act Q hQ y := C.pairRep_right hA h _ _ y
    show HilbertTensor.map (W₁ : S₁.space →L[ℂ] C.space) (W₂ : S₂.space →L[ℂ] C.space)
        (U (v (C.act Q hQ y a))) = rightAmp (C.act Q hQ y) (w (v a))
    rw [← h₀]
    refine (congrArg (fun z => HilbertTensor.map (W₁ : S₁.space →L[ℂ] C.space)
      (W₂ : S₂.space →L[ℂ] C.space) (U z)) (hvl (rightFactor _ y) a)).trans ?_
    rw [hr, h₀]
    exact DFunLike.congr_fun (map_comp_rightAmp (p := (W₁ : S₁.space →L[ℂ] C.space)) (q := (W₂ : S₂.space →L[ℂ] C.space))
      (s := S₂.rep y) (a := C.act Q hQ y)
      (ContinuousLinearMap.ext fun z => hW₂ y z)) (U (v a))

/-- The gluing interval of the folded net in standard form on the square of the circle. -/
theorem CircleRep.IsVacuum.exists_foldedStandard (hC : C.IsVacuum) (hA : A.IsConformal)
    (τ : TensorProduct A A.reverse T) :
    ∃ (S : StandardForm (T.alg gluingInterval).alg)
      (W : S.space ≃ₗᵢ[ℂ] HilbertTensor C.space C.space),
      (∀ {J : Interval} (hJ : J.hi - J.lo < 4) (f : Interval.Emb gluingInterval J),
        (∀ t, (f t : ℝ) = 1 - t) → ∀ a v, W ((S.right (τ.first gluingInterval a)).unop v) =
          leftAmp (C.act J hJ (A.map f a)) (W v)) ∧
      (∀ {J : Interval} (hJ : J.hi - J.lo < 4) (f : Interval.Emb gluingInterval.reverse J),
        (∀ t, (f t : ℝ) = 3 - t) → ∀ a v, W ((S.right (τ.second gluingInterval a)).unop v) =
          rightAmp (C.act J hJ (A.map f a)) (W v)) ∧
      (∀ {K J : Interval} (hJ : J.hi - J.lo < 4) (g : Interval.Emb K gluingInterval)
        (f : Interval.Emb K J), K.hi ≤ -1 / 3 → (∀ t, (g t : ℝ) = t) →
          (∀ t, (f t : ℝ) = t + 7 / 3) → ∀ a v,
            W (S.rep (τ.first gluingInterval (A.map g a)) v) =
              leftAmp (C.act J hJ (A.map f a)) (W v)) ∧
      ∀ {K J : Interval} (hJ : J.hi - J.lo < 4) (g : Interval.Emb K gluingInterval.reverse)
        (f : Interval.Emb K J), 1 / 3 ≤ K.lo → (∀ t, (g t : ℝ) = t) →
          (∀ t, (f t : ℝ) = t + 5 / 3) → ∀ a v,
            W (S.rep (τ.second gluingInterval (A.map g a)) v) =
              rightAmp (C.act J hJ (A.map f a)) (W v) := by
  -- the coordinates of the two copies
  obtain ⟨σ, hσ, ε, hε, hσe⟩ := IsCircleDiffeo.exists_affine_extension (p := -2 / 3) (q := 2 / 3)
    (P := -1) (a := 3 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hσv : ∀ t, -2 / 3 ≤ t → t ≤ 2 / 3 → σ t = 3 / 2 * t := fun t h₁ h₂ => by
    rw [hσe t (by linarith) (by linarith)]; ring
  obtain ⟨Φ₁, hΦ₁, ε₁, hε₁, h₁e⟩ := IsCircleDiffeo.exists_affine_extension (p := 1) (q := 7 / 2)
    (P := 1 / 3) (a := 2 / 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨Φ₂, hΦ₂, ε₂, hε₂, h₂e⟩ := IsCircleDiffeo.exists_affine_extension (p := 1 / 2) (q := 3)
    (P := 2) (a := 2 / 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  set g₀ := gluingInterval with hg₀
  have hg : g₀.lo = -2 / 3 ∧ g₀.hi = 2 / 3 := ⟨rfl, rfl⟩
  have hg' : g₀.reverse.lo = -(2 / 3) ∧ g₀.reverse.hi = -(-2 / 3) := ⟨rfl, rfl⟩
  obtain ⟨S₁, U₁, hl₁, hr₁⟩ := hC.exists_standardForm_along hA hΦ₁ hσ (g := g₀)
    (by rw [hg.1, hσv _ le_rfl (by norm_num)]; norm_num)
    (by rw [hg.2, hσv _ (by norm_num) le_rfl]; norm_num)
  obtain ⟨S₂, U₂, hl₂, hr₂⟩ := hC.exists_standardForm_along hA hΦ₂ hσ (g := g₀.reverse)
    (by rw [hg'.1, hσv _ (by norm_num) (by norm_num)]; norm_num)
    (by rw [hg'.2, hσv _ (by norm_num) (by norm_num)]; norm_num)
  have := hA.separable g₀
  have := hA.separable g₀.reverse
  obtain ⟨P, U, hPl, hPr, hPl', hPr', -⟩ := S₁.exists_tensor S₂
  let W' : HilbertTensor S₁.space S₂.space →L[ℂ] HilbertTensor C.space C.space :=
    HilbertTensor.map (U₁ : S₁.space →L[ℂ] C.space) (U₂ : S₂.space →L[ℂ] C.space)
  let W'' : HilbertTensor C.space C.space →L[ℂ] HilbertTensor S₁.space S₂.space :=
    HilbertTensor.map (U₁.symm : C.space →L[ℂ] S₁.space) (U₂.symm : C.space →L[ℂ] S₂.space)
  have hW₁ : ∀ z, W'' (W' z) = z := fun z => by
    show (W'' ∘L W') z = (1 : HilbertTensor S₁.space S₂.space →L[ℂ] _) z
    refine DFunLike.congr_fun (HilbertTensor.ext fun a b => ?_) z
    show W'' (W' (tensorVector a b)) = _
    rw [HilbertTensor.map_tensorVector, HilbertTensor.map_tensorVector, one_apply_eq_self]
    exact congrArg₂ tensorVector (U₁.symm_apply_apply a) (U₂.symm_apply_apply b)
  have hW₂ : ∀ z, W' (W'' z) = z := fun z => by
    show (W' ∘L W'') z = (1 : HilbertTensor C.space C.space →L[ℂ] _) z
    refine DFunLike.congr_fun (HilbertTensor.ext fun a b => ?_) z
    show W' (W'' (tensorVector a b)) = _
    rw [HilbertTensor.map_tensorVector, HilbertTensor.map_tensorVector, one_apply_eq_self]
    exact congrArg₂ tensorVector (U₁.apply_symm_apply a) (U₂.apply_symm_apply b)
  have hW : ∀ z, ‖W' z‖ = ‖z‖ := fun z => by
    refine (W'.norm_map_iff_adjoint_comp_self).2 (HilbertTensor.ext fun a b => ?_) z
    rw [ContinuousLinearMap.comp_apply, HilbertTensor.adjoint_map, HilbertTensor.map_tensorVector,
      HilbertTensor.map_tensorVector, one_apply_eq_self]
    refine congrArg₂ tensorVector (ext_inner_left ℂ fun c => ?_) (ext_inner_left ℂ fun c => ?_)
    · rw [ContinuousLinearMap.adjoint_inner_right]
      exact U₁.inner_map_map c a
    · rw [ContinuousLinearMap.adjoint_inner_right]
      exact U₂.inner_map_map c b
  let Wₑ : HilbertTensor S₁.space S₂.space ≃ₗᵢ[ℂ] HilbertTensor C.space C.space :=
    { toLinearEquiv := LinearEquiv.ofLinearMap W'.toLinearMap W''.toLinearMap
        (LinearMap.ext hW₂) (LinearMap.ext hW₁)
      norm_map' := hW }
  -- an operator of one factor, carried to the circle
  have hamp₁ : ∀ {a : S₁.space →L[ℂ] S₁.space} {b : C.space →L[ℂ] C.space},
      (∀ v, U₁ (a v) = b (U₁ v)) → ∀ z, W' (leftAmp a z) = leftAmp b (W' z) :=
    fun {a b} h z => DFunLike.congr_fun (map_comp_leftAmp
      (p := (U₁ : S₁.space →L[ℂ] C.space)) (q := (U₂ : S₂.space →L[ℂ] C.space)) (s := a) (a := b)
      (ContinuousLinearMap.ext h)) z
  have hamp₂ : ∀ {a : S₂.space →L[ℂ] S₂.space} {b : C.space →L[ℂ] C.space},
      (∀ v, U₂ (a v) = b (U₂ v)) → ∀ z, W' (rightAmp a z) = rightAmp b (W' z) :=
    fun {a b} h z => DFunLike.congr_fun (map_comp_rightAmp
      (p := (U₁ : S₁.space →L[ℂ] C.space)) (q := (U₂ : S₂.space →L[ℂ] C.space)) (s := a) (a := b)
      (ContinuousLinearMap.ext h)) z
  have hfst : ∀ a, τ.iso g₀ (τ.first g₀ a) = leftFactor _ a := τ.iso_first g₀
  have hsnd : ∀ a, τ.iso g₀ (τ.second g₀ a) = rightFactor _ a := τ.iso_second g₀
  refine ⟨P.pullback (τ.iso g₀) (τ.bijective g₀), U.trans Wₑ, fun {J} hJ f hf a v => ?_,
    fun {J} hJ f hf a v => ?_, fun {K J} hJ g f hK hgv hf a v => ?_,
    fun {K J} hJ g f hK hgv hf a v => ?_⟩
  · show W' (U ((P.right (τ.iso g₀ (τ.first g₀ a))).unop v)) =
      leftAmp (C.act J hJ (A.map f a)) (W' (U v))
    refine (congrArg W' ((congrArg (fun z => U ((P.right z).unop v)) (hfst a)).trans
      (hPl' a v))).trans ?_
    refine hamp₁ (fun w => hr₁ hJ f 0 (fun t => ?_) a w) _
    obtain ⟨t₁, t₂⟩ : g₀.lo ≤ (t : ℝ) ∧ (t : ℝ) ≤ g₀.hi := t.2
    rw [hf, hσv _ (by linarith) (by linarith), h₁e _ (by linarith) (by linarith)]
    push_cast; ring
  · show W' (U ((P.right (τ.iso g₀ (τ.second g₀ a))).unop v)) =
      rightAmp (C.act J hJ (A.map f a)) (W' (U v))
    refine (congrArg W' ((congrArg (fun z => U ((P.right z).unop v)) (hsnd a)).trans
      (hPr' a v))).trans ?_
    refine hamp₂ (fun w => hr₂ hJ f 0 (fun t => ?_) a w) _
    obtain ⟨t₁, t₂⟩ : g₀.reverse.lo ≤ (t : ℝ) ∧ (t : ℝ) ≤ g₀.reverse.hi := t.2
    rw [hf, hσv _ (by linarith) (by linarith), h₂e _ (by linarith) (by linarith)]
    push_cast; ring
  · show W' (U (P.rep (τ.iso g₀ (τ.first g₀ (A.map g a))) v)) =
      leftAmp (C.act J hJ (A.map f a)) (W' (U v))
    refine (congrArg W' ((congrArg (fun z => U (P.rep z v)) (hfst _)).trans
      (hPl _ v))).trans ?_
    refine hamp₁ (fun w => ?_) _
    have hσm := hσ.strictMono
    have hΦm := hΦ₁.strictMono
    let L : Interval := ⟨Φ₁ (σ g₀.lo) + 4, Φ₁ (σ g₀.hi) + 4,
      by linarith [hΦm (hσm g₀.lt)]⟩
    have hL : L.hi - L.lo < 4 := by
      have h := hΦm (hσm (show g₀.hi < g₀.lo + 4 by linarith))
      rw [hσ.map_add_four, hΦ₁.map_add_four] at h
      show Φ₁ (σ g₀.hi) + 4 - (Φ₁ (σ g₀.lo) + 4) < 4
      linarith
    let e : Interval.Emb g₀ L := Interval.Emb.ofFun (fun t => Φ₁ (σ t) + 4)
      ((hΦ₁.contDiff.comp hσ.contDiff).add contDiff_const)
      (fun t _ => by
        show deriv (fun x => (Φ₁ ∘ σ) x + 4) t ≠ 0
        rw [(((hΦ₁.hasDerivAt _).comp t (hσ.hasDerivAt t)).add_const (4 : ℝ)).deriv]
        exact (mul_pos (hΦ₁.deriv_pos _) (hσ.deriv_pos t)).ne')
      fun t ht => ⟨add_le_add_left (hΦm.monotone (hσm.monotone ht.1)) _,
        add_le_add_left (hΦm.monotone (hσm.monotone ht.2)) _⟩
    rw [hl₁ hL e 1 (fun t => by show Φ₁ (σ t) + 4 = _; push_cast; ring) _ w, ← A.map_comp]
    refine congrArg (fun z : C.space →L[ℂ] C.space => z (U₁ w))
      (C.act_map_eq hJ hL f (e.comp g) (fun t => ?_) a)
    obtain ⟨t₁, t₂⟩ : K.lo ≤ (t : ℝ) ∧ (t : ℝ) ≤ K.hi := t.2
    have t₀ := (g t).2.1
    rw [hgv] at t₀
    show Φ₁ (σ (g t : ℝ)) + 4 = f t
    rw [hgv, hf, hσv _ (by linarith) (by linarith)]
    have h := hΦ₁.map_add_four (3 / 2 * (t : ℝ))
    rw [h₁e _ (by linarith) (by linarith)] at h
    linarith
  · show W' (U (P.rep (τ.iso g₀ (τ.second g₀ (A.map g a))) v)) =
      rightAmp (C.act J hJ (A.map f a)) (W' (U v))
    refine (congrArg W' ((congrArg (fun z => U (P.rep z v)) (hsnd _)).trans
      (hPr _ v))).trans ?_
    refine hamp₂ (fun w => ?_) _
    have hσm := hσ.strictMono
    have hΦm := hΦ₂.strictMono
    let L : Interval := ⟨Φ₂ (σ g₀.reverse.lo), Φ₂ (σ g₀.reverse.hi), hΦm (hσm g₀.reverse.lt)⟩
    have hL : L.hi - L.lo < 4 := by
      have h := hΦm (hσm (show g₀.reverse.hi < g₀.reverse.lo + 4 by linarith))
      rw [hσ.map_add_four, hΦ₂.map_add_four] at h
      show Φ₂ (σ g₀.reverse.hi) - Φ₂ (σ g₀.reverse.lo) < 4
      linarith
    let e : Interval.Emb g₀.reverse L := Interval.Emb.ofFun (fun t => Φ₂ (σ t))
      (hΦ₂.contDiff.comp hσ.contDiff)
      (fun t _ => ((hΦ₂.comp hσ).deriv_pos t).ne')
      fun t ht => ⟨hΦm.monotone (hσm.monotone ht.1), hΦm.monotone (hσm.monotone ht.2)⟩
    rw [hl₂ hL e 0 (fun t => by show Φ₂ (σ t) = _; push_cast; ring) _ w, ← A.map_comp]
    refine congrArg (fun z : C.space →L[ℂ] C.space => z (U₂ w))
      (C.act_map_eq hJ hL f (e.comp g) (fun t => ?_) a)
    obtain ⟨t₁, t₂⟩ : K.lo ≤ (t : ℝ) ∧ (t : ℝ) ≤ K.hi := t.2
    have t₀ := (g t).2.2
    rw [hgv] at t₀
    show Φ₂ (σ (g t : ℝ)) = f t
    rw [hgv, hf, hσv _ (by linarith) (by linarith), h₂e _ (by linarith) (by linarith)]
    ring

/-- **The vacuum sector of the coevaluation inside the standard space.** For separated arcs `P`
and `Q` that contain the two gluing arcs an isometry keeps the right action of the gluing
interval, and the arcs that continue the gluing arcs inside `P` and `Q` act through it as the
elements at the ends of the gluing interval. -/
theorem IsCoevaluation.exists_crossingIsometry {τ : TensorProduct A A.reverse T}
    {s : BicolouredNet trivial T} (hs : IsCoevaluation τ.swap s) (hC : C.IsVacuum)
        (hA : A.IsConformal)
    (hf : A.IsFinite) (R : StandardForm (T.alg gluingInterval).alg) {P Q : Interval}
    (h : P.Separated Q) (hP₁ : P.lo ≤ 1 / 3) (hP₂ : 5 / 3 ≤ P.hi) (hQ₁ : Q.lo ≤ 7 / 3)
    (hQ₂ : 11 / 3 ≤ Q.hi) :
    ∃ v : C.space →L[ℂ] R.space, ContinuousLinearMap.adjoint v ∘L v = 1 ∧
      (∀ y, v ∘L ((hs.vacuumSector hA C).firstBimodule.right y).unop =
        (R.right y).unop ∘L v) ∧
      (∀ {K J : Interval} (hJ : J.hi - J.lo < 4) (g : Interval.Emb K gluingInterval)
        (f : Interval.Emb K J), K.hi ≤ -1 / 3 → (∀ t, (g t : ℝ) = t) →
          (∀ t, (f t : ℝ) = t + 7 / 3) → P.lo ≤ J.lo → J.hi ≤ P.hi → ∀ a,
            v ∘L C.act J hJ (A.map f a) =
              R.rep (τ.first gluingInterval (A.map g a)) ∘L v) ∧
      ∀ {K J : Interval} (hJ : J.hi - J.lo < 4) (g : Interval.Emb K gluingInterval.reverse)
        (f : Interval.Emb K J), 1 / 3 ≤ K.lo → (∀ t, (g t : ℝ) = t) →
          (∀ t, (f t : ℝ) = t + 5 / 3) → Q.lo ≤ J.lo → J.hi ≤ Q.hi → ∀ a,
            v ∘L C.act J hJ (A.map f a) =
              R.rep (τ.second gluingInterval (A.map g a)) ∘L v := by
  have hP := h.left_length
  have hQ := h.right_length
  obtain ⟨v, hv, hvP, hvQ⟩ := hC.exists_isometry_tensor hA hf h
  obtain ⟨S, W, hS₁, hS₂, hS₁', hS₂'⟩ := hC.exists_foldedStandard hA τ
  obtain ⟨U, hU, -, hUr, -⟩ := S.exists_unitary R
  let u : C.space →L[ℂ] R.space :=
    (U : S.space →L[ℂ] R.space) ∘L (W.symm : HilbertTensor C.space C.space →L[ℂ] S.space) ∘L v
  have hu : ∀ x, u x = U (W.symm (v x)) := fun _ => rfl
  -- an operator seen on the square
  have tr : ∀ {a : C.space →L[ℂ] C.space} {b : S.space →L[ℂ] S.space}
      {c : HilbertTensor C.space C.space →L[ℂ] HilbertTensor C.space C.space}
      {e : R.space →L[ℂ] R.space}, v ∘L a = c ∘L v → (∀ x, W (b x) = c (W x)) →
        (∀ x, U (b x) = e (U x)) → u ∘L a = e ∘L u := by
    intro a b c e h₁ h₂ h₃
    refine ContinuousLinearMap.ext fun x => ?_
    show U (W.symm (v (a x))) = e (U (W.symm (v x)))
    rw [← h₃]
    refine congrArg U (W.injective ?_)
    rw [W.apply_symm_apply, h₂, W.apply_symm_apply]
    exact DFunLike.congr_fun h₁ x
  -- arcs inside `P` and inside `Q`
  have inP : ∀ {J : Interval} (hJ : J.hi - J.lo < 4), P.lo ≤ J.lo → J.hi ≤ P.hi → ∀ z,
      v ∘L C.act J hJ z = leftAmp (C.act J hJ z) ∘L v := fun {J} hJ h₁ h₂ z => by
    rw [← C.act_incl hJ hP (Interval.Emb.incl h₁ h₂) (fun _ => rfl) z]
    exact hvP _
  have inQ : ∀ {J : Interval} (hJ : J.hi - J.lo < 4), Q.lo ≤ J.lo → J.hi ≤ Q.hi → ∀ z,
      v ∘L C.act J hJ z = rightAmp (C.act J hJ z) ∘L v := fun {J} hJ h₁ h₂ z => by
    rw [← C.act_incl hJ hQ (Interval.Emb.incl h₁ h₂) (fun _ => rfl) z]
    exact hvQ _
  refine ⟨u, ContinuousLinearMap.ext fun x => ext_inner_left ℂ fun y => ?_, ?_,
    fun {K J} hJ g f hK hg hfv h₁ h₂ a => tr (inP hJ h₁ h₂ _)
      (hS₁' hJ g f hK hg hfv a) (fun x => hU _ x),
    fun {K J} hJ g f hK hg hfv h₁ h₂ a => tr (inQ hJ h₁ h₂ _)
      (hS₂' hJ g f hK hg hfv a) (fun x => hU _ x)⟩
  · rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right, hu, hu,
      U.inner_map_map, W.symm.inner_map_map, ← ContinuousLinearMap.adjoint_inner_right v]
    exact congrArg (⟪y, ·⟫_ℂ) (DFunLike.congr_fun hv x)
  -- the right actions, as representations of the black gluing interval
  set J := gluingBlack
  have hJv : J.lo = 1 / 3 ∧ J.hi = 5 / 3 := ⟨rfl, rfl⟩
  have hg₀ : gluingInterval.lo = -2 / 3 ∧ gluingInterval.hi = 2 / 3 := ⟨rfl, rfl⟩
  let back : Interval.Emb J gluingInterval := Interval.Emb.reflect 1
    (by linarith [hJv.2, hg₀.1]) (by linarith [hJv.1, hg₀.2])
  have hback : ¬ back.IsPreserving := Interval.Emb.not_isPreserving_reflect _ _ _
  let πR : (T.alg J).Elements →⋆ₐ[ℂ] (R.space →L[ℂ] R.space) :=
    { toFun := fun z => (R.right (T.map back z)).unop
      map_one' := by rw [T.map_one, _root_.map_one, MulOpposite.unop_one]
      map_mul' := fun x y => by
        rw [T.map_mul_rev back hback, _root_.map_mul, MulOpposite.unop_mul]
      map_zero' := by rw [_root_.map_zero, _root_.map_zero, MulOpposite.unop_zero]
      map_add' := fun x y => by rw [_root_.map_add, _root_.map_add, MulOpposite.unop_add]
      commutes' := fun c => by
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, _root_.map_smul,
          T.map_one, _root_.map_smul, _root_.map_one, MulOpposite.unop_smul, MulOpposite.unop_one]
      map_star' := fun x => by rw [T.map_star, StarHomClass.map_star, MulOpposite.unop_star] }
  have hπR : IsNormalMap fun z => πR z :=
    isNormalMap_comp (φ := fun z => T.map back z) (π := fun z => (R.right z).unop)
      (T.map_normal back) R.right_normal
  let πH := IsCoevaluation.blackAct τ.swap hA C J isBlack_gluingBlack
  have hπH : IsNormalMap fun z => πH z := C.tensorAct_normal hA _ _ _ _
  obtain ⟨σ, hσ₁, hσ₂⟩ := τ.exists_symm J
  have hl : ∀ a, σ (leftFactor _ a) = τ.first J a := fun a =>
    (τ.bijective J).1 ((hσ₁ _).trans (τ.iso_first J a).symm)
  have hr : ∀ a, σ (rightFactor _ a) = τ.second J a := fun a =>
    (τ.bijective J).1 ((hσ₁ _).trans (τ.iso_second J a).symm)
  have first : ∀ a, u ∘L πH (τ.first J a) = πR (τ.first J a) ∘L u := by
    intro a
    let f : Interval.Emb gluingInterval P := Interval.Emb.reflect 1
      (by linarith [hg₀.2]) (by linarith [hg₀.1])
    have e₁ : πH (τ.first J a) = C.act P hP (A.map f (A.map back a)) := by
      show IsCoevaluation.blackAct τ.swap hA C J isBlack_gluingBlack (τ.first J a) = _
      rw [← τ.swap_second]
      refine (C.tensorAct_second hA τ.swap _ _ _ a).trans ?_
      rw [← A.map_comp]
      exact (C.act_incl _ hP _ (fun t => sub_sub_cancel (1 : ℝ) (t : ℝ)) a).symm
    have e₂ : πR (τ.first J a) = (R.right (τ.first gluingInterval (A.map back a))).unop := by
      show (R.right (T.map back (τ.first J a))).unop = _
      rw [τ.map_first]
    rw [e₁, e₂]
    exact tr (hvP _) (hS₁ hP f (fun _ => rfl) _) (fun x => hUr _ x)
  have second : ∀ a : (A.reverse.alg J).Elements,
      u ∘L πH (τ.second J a) = πR (τ.second J a) ∘L u := by
    intro a
    let f : Interval.Emb gluingInterval.reverse Q := Interval.Emb.reflect 3
      (show Q.lo ≤ 3 - -gluingInterval.lo by linarith [hg₀.1])
      (show 3 - -gluingInterval.hi ≤ Q.hi by linarith [hg₀.2])
    let a' : (A.alg J.reverse).Elements := a
    have e₁ : πH (τ.second J a) = C.act Q hQ (A.map f (A.map back.reverse a')) := by
      show IsCoevaluation.blackAct τ.swap hA C J isBlack_gluingBlack (τ.second J a) = _
      rw [← τ.swap_first]
      refine (C.tensorAct_first hA τ.swap _ _ _ a).trans ?_
      rw [← A.map_comp]
      refine (congrArg (C.act _ _) (A.map_id _ a').symm).trans
        (C.act_map_eq_add_four _ hQ (Interval.Emb.id J.reverse) _ (fun t => ?_) a').symm
      show 3 - -(1 - -(t : ℝ)) = (t : ℝ) + 4
      ring
    have e₂ : πR (τ.second J a) =
        (R.right (τ.second gluingInterval (A.map back.reverse a'))).unop := by
      show (R.right (T.map back (τ.second J a))).unop = _
      rw [τ.map_second]
      rfl
    rw [e₁, e₂]
    exact tr (hvQ _) (hS₂ hQ f (fun _ => rfl) _) (fun x => hUr _ x)
  intro y
  have key := IsNormalMap.comp_eq_comp_of_generators
    (G := tensorGenerators (A.alg J).alg (A.reverse.alg J).alg) le_rfl
    (πH.comp σ.toStarAlgHom) (πR.comp σ.toStarAlgHom) (hπH.comp σ) (hπR.comp σ) u (by
      rintro _ (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
      · refine ⟨leftFactor _ ⟨x, hx⟩, rfl, ?_, ?_⟩
        · show u ∘L πH (σ _) = πR (σ _) ∘L u
          rw [hl]; exact first _
        · show u ∘L πH (σ (star (leftFactor _ _))) = πR (σ (star (leftFactor _ _))) ∘L u
          rw [StarHomClass.map_star σ.toStarAlgHom, hl, ← StarHomClass.map_star (τ.first J).toStarAlgHom]
          exact first _
      · refine ⟨rightFactor _ ⟨x, hx⟩, rfl, ?_, ?_⟩
        · show u ∘L πH (σ _) = πR (σ _) ∘L u
          rw [hr]; exact second _
        · show u ∘L πH (σ (star (rightFactor _ _))) = πR (σ (star (rightFactor _ _))) ∘L u
          rw [StarHomClass.map_star σ.toStarAlgHom, hr, ← StarHomClass.map_star (τ.second J).toStarAlgHom]
          exact second _) (τ.iso J (T.map toGluingBlack y))
  have key' : u ∘L πH (σ (τ.iso J (T.map toGluingBlack y))) =
      πR (σ (τ.iso J (T.map toGluingBlack y))) ∘L u := key
  rw [hσ₂] at key'
  refine key'.trans ?_
  show (R.right (T.map back (T.map toGluingBlack y))).unop ∘L u = _
  rw [← T.map_comp, T.map_congr (g := Interval.Emb.id gluingInterval)
    (fun t => sub_sub_cancel (1 : ℝ) (t : ℝ)) y, T.map_id]

end Net

end ConformalNet
