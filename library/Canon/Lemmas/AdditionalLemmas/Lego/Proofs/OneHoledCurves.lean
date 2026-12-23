/-
Curves of the torus with one hole in the class of the seam.
-/
import Canon.Lemmas.BordismPresentation.Markings.OneHoledTorus.Turns
import Canon.Lemmas.BordismPresentation.Markings.Proofs.Completion
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.TorusComplex
import Canon.Lemmas.AdditionalLemmas.Lego.StandardSeams
import Canon.Lemmas.FundamentalGroup.FreeLoopBased

/-!
# Curves in the class of the seam

The product of three twists of the torus with one hole carries the curve of the standard marking to
a curve in the class of the seam.  Every simple closed curve in this class arises in this way, with
any of its points as the image of the marked one.

## Main results

* `AdditionalLemmas.Lego.exists_eq_zpow_mul_zpow`: elements of the braid group on three strands with an
  upper triangular matrix.
* `AdditionalLemmas.Lego.isEssentialCurve_of_turns`: curves which turn along the first circle.
* `AdditionalLemmas.Lego.exists_image_curve_eq`: the curves in the class of the seam.
-/

open scoped Manifold ContDiff unitInterval
open Set Metric Surface Surface.Planar Topology
open BordismPresentation BordismPresentation.Markings BordismPresentation.OneHoledTorus
open BordismPresentation.GenusZero
open Path.Homotopic.Quotient (trans_assoc trans_symm_trans symm_symm_eq)

noncomputable section

namespace AdditionalLemmas.Lego

section Algebra

variable {G : Type*} [Group G] {a b g : G} {ρ : G →* Matrix (Fin 2) (Fin 2) ℤ}

/-- The powers of an elementary matrix. -/
theorem matrix_zpow (ha : ρ a = !![1, 1; 0, 1]) (n : ℤ) : ρ (a ^ n) = !![1, n; 0, 1] := by
  let U : Multiplicative ℤ →* Matrix (Fin 2) (Fin 2) ℤ :=
    { toFun := fun n => !![1, n.toAdd; 0, 1]
      map_one' := by simp [Matrix.one_fin_two]
      map_mul' := fun m n => by simp [add_comm] }
  have : ρ.comp (zpowersHom G a) = U := MonoidHom.ext_mint (by simp [U, ha])
  exact DFunLike.congr_fun this (.ofAdd n)

/-- In the group of `exists_zpow_of_matrix_eq_one` the elements with an upper triangular matrix are
products of powers of `(a b a)²` and `a`. -/
theorem exists_eq_zpow_mul_zpow (h : a * b * a = b * a * b) (hg : g ∈ Subgroup.closure {a, b})
    (ha : ρ a = !![1, 1; 0, 1]) (hb : ρ b = !![1, 0; -1, 1]) (h0 : ρ g 1 0 = 0) :
    ∃ m n : ℤ, g = ((a * b * a) ^ 2) ^ m * a ^ n := by
  have hdet : (ρ g).det = 1 := by
    have : Subgroup.closure {a, b} ≤ (Matrix.detMonoidHom.comp ρ).ker := by
      rw [Subgroup.closure_le]
      rintro x (rfl | rfl)
      · simp [MonoidHom.mem_ker, ha]
      · simp [MonoidHom.mem_ker, hb]
    exact this hg
  have hs : ρ (a * b * a) = !![0, 1; -1, 0] := by simp [ha, hb]
  have hM : ρ g = !![ρ g 0 0, ρ g 0 1; 0, ρ g 1 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h0]
  rw [Matrix.det_fin_two, h0, mul_zero, sub_zero] at hdet
  -- up to a sign a power of `a` gives the matrix
  obtain ⟨j, n, hjn⟩ : ∃ (j : ℕ) (n : ℤ), ρ (((a * b * a) ^ 2) ^ j * g * a ^ n) = 1 := by
    generalize ρ g 0 0 = p, ρ g 0 1 = q, ρ g 1 1 = r at hM hdet
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' hdet with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨0, -q, by rw [map_mul, map_mul, hM, matrix_zpow ha]; simp [Matrix.one_fin_two]⟩
    · exact ⟨1, q, by
        rw [map_mul, map_mul, hM, matrix_zpow ha, pow_one, map_pow, hs]
        simp [Matrix.one_fin_two, sq]⟩
  have hc : a ∈ Subgroup.closure {a, b} := Subgroup.subset_closure (.inl rfl)
  have hc' : b ∈ Subgroup.closure {a, b} := Subgroup.subset_closure (.inr rfl)
  obtain ⟨k, hk⟩ := exists_zpow_of_matrix_eq_one h (mul_mem (mul_mem (pow_mem (pow_mem
    (mul_mem (mul_mem hc hc') hc) 2) j) hg) (zpow_mem hc n)) ha hb hjn
  refine ⟨2 * k - j, -n, ?_⟩
  rw [mul_assoc, ← eq_inv_mul_iff_mul_eq, ← eq_mul_inv_iff_mul_eq] at hk
  rw [hk]
  group

end Algebra

variable {a b k : homeoGroup eSurface.orientation (∅ : Set Body)} {C : Set Body}

/-- The turns along the first circle as a homomorphism. -/
theorem exists_turnsHom : ∃ T : FundamentalGroup Body (chart outerPoint) →* Multiplicative ℤ,
    T curveClass = 1 ∧ T seamClass = .ofAdd 1 ∧
      ∀ g γ, FundamentalGroup.RepresentsLoop g γ → T g = .ofAdd (turns γ) := by
  obtain ⟨D, hD⟩ := exists_torusHom
  have h (g γ) (hg : FundamentalGroup.RepresentsLoop g γ) : AddMonoidHom.toMultiplicative
      (Pi.evalAddMonoidHom (fun _ : Fin 2 => ℤ) 0) (D g) = .ofAdd (turns γ) := by
    rw [hD g γ hg]
    rfl
  refine ⟨(AddMonoidHom.toMultiplicative (Pi.evalAddMonoidHom (fun _ : Fin 2 => ℤ) 0)).comp D,
    (h _ _ representsLoop_curveClass).trans ?_, (h _ _ representsLoop_seamClass).trans ?_, h⟩
  · rw [turns_eq, torusClass_curveLoop]
    rfl
  · rw [turns_eq, torusClass_seamLoop]
    rfl

/-- **Mapping classes which keep the curve in homology** are products of powers of `(a b a)²` and
`a`, where `a` and `b` are the twists about the curve and the seam. -/
theorem exists_loopAction_eq_zpow (ha : IsLeftDehnTwist eSurface.orientation curve (HomeoMod.mk a))
    (hb : IsLeftDehnTwist eSurface.orientation seam (HomeoMod.mk b))
    {T : FundamentalGroup Body (chart outerPoint) →* Multiplicative ℤ} (hc : T curveClass = 1)
    (hs : T seamClass = .ofAdd 1) (hk : T (loopAction k curveClass) = 1) :
    ∃ m n : ℤ, loopAction k = loopAction (((a * b * a) ^ 2) ^ m * a ^ n) := by
  obtain ⟨e, h0, h1⟩ := exists_mulEquiv_freeGroup
  obtain ⟨a1, a2⟩ := loopAction_curve ha
  obtain ⟨b1, b2⟩ := loopAction_seam hb
  have hT : T.comp e.toMonoidHom = exponents 1 := FreeGroup.ext_hom _ _ fun i => by
    fin_cases i <;> simp [exponents, h0, h1, hc, hs]
  obtain ⟨w, hw⟩ := exists_word ha hb (Λ := loopAction) (fun _ _ => Iff.rfl) k
  have hbraid : loopAction a * loopAction b * loopAction a =
      loopAction b * loopAction a * loopAction b := by
    simp only [← map_mul]
    refine loopAction_ext ?_ ?_ <;>
      simp only [map_mul, MulAut.mul_apply, map_inv, a1, a2, b1, b2] <;> group
  have hcl : loopAction k ∈ Subgroup.closure {loopAction a, loopAction b} := by
    have h1 : loopAction a ∈ Subgroup.closure {loopAction a, loopAction b} :=
      Subgroup.subset_closure (.inl rfl)
    have h2 : loopAction b ∈ Subgroup.closure {loopAction a, loopAction b} :=
      Subgroup.subset_closure (.inr rfl)
    rw [← hw]
    refine FreeGroup.range_lift_le (s := Subgroup.closure {loopAction a, loopAction b}) ?_ ⟨w, rfl⟩
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact h1
    · show loopAction (a * b * a)⁻¹ ∈ _
      rw [map_inv, map_mul, map_mul]
      exact inv_mem (mul_mem (mul_mem h1 h2) h1)
  let ρ := exponentMatrix.comp (MulAut.congr e.symm).toMonoidHom
  have hρ (f : MulAut (FundamentalGroup Body (chart outerPoint))) (i j : Fin 2) :
      ρ f i j = (exponents i (e.symm (f (e (.of j))))).toAdd := rfl
  have h0' : e.symm curveClass = .of 0 := e.symm_apply_eq.2 h0.symm
  have h1' : e.symm seamClass = .of 1 := e.symm_apply_eq.2 h1.symm
  have ha0 : e.symm (loopAction a (e (.of 0))) = .of 0 := by rw [h0, a1, h0']
  have ha1 : e.symm (loopAction a (e (.of 1))) = .of 1 * .of 0 := by rw [h1, a2, map_mul, h0', h1']
  have hb0 : e.symm (loopAction b (e (.of 0))) = .of 0 * (.of 1)⁻¹ := by
    rw [h0, b2, map_mul, map_inv, h0', h1']
  have hb1 : e.symm (loopAction b (e (.of 1))) = .of 1 := by rw [h1, b1, h1']
  have hρa : ρ (loopAction a) = !![1, 1; 0, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hρ, exponents, ha0, ha1]
  have hρb : ρ (loopAction b) = !![1, 0; -1, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hρ, exponents, hb0, hb1]
  obtain ⟨m, n, hmn⟩ := exists_eq_zpow_mul_zpow hbraid hcl hρa hρb (by
    rw [hρ, h0, ← hT]
    simp [hk])
  exact ⟨m, n, by simpa only [map_mul, map_pow, map_zpow] using hmn⟩

/-! ### Essential curves -/

/-- Loops off the curve do not turn along the first circle. -/
theorem turns_eq_zero_of_notMem {γ : C(Circle, Body)} (h : ∀ z, γ z ∉ curve) : turns γ = 0 := by
  obtain ⟨L, hL⟩ := Circle.exists_lift_of_forall_ne (firstCoord.comp γ) negOne fun z e =>
    h z (congrArg (fun u : Circle => (u : ℂ)) e)
  rw [turns, show firstCoord.comp γ = ⟨fun z => Circle.exp (L z), by fun_prop⟩ from
    ContinuousMap.ext fun z => (hL z).symm]
  exact Circle.degree_exp_comp L

/-- **Curves which turn along the first circle** are essential in the interior. -/
theorem isEssentialCurve_of_turns (hC : IsSimpleClosedCurve C) (hCi : C ⊆ (𝓡∂ 2).interior Body)
    {δ : C(Circle, Body)} (hδ : ∀ z, δ z ∈ C) (h : turns δ ≠ 0) :
    IsEssentialCurve (Subtype.val ⁻¹' C : Set ↥((𝓡∂ 2).interior Body)) := by
  set U := (𝓡∂ 2).interior Body
  have hv : Continuous (Subtype.val : ↥U → Body) := continuous_subtype_val
  let δ' : C(Circle, ↥U) := ⟨fun z => ⟨δ z, hCi (hδ z)⟩, by fun_prop⟩
  refine ⟨?_, fun hd => ?_, fun ⟨f, hf, hfC⟩ => ?_⟩
  · obtain ⟨γ, hγ, hγC⟩ := hC
    refine ⟨_, hγ.codRestrict _ fun z => hCi (hγC ▸ mem_range_self z), ?_⟩
    ext x
    simp only [mem_range, mem_preimage, ← hγC]
    exact ⟨fun ⟨z, hz⟩ => ⟨z, congrArg Subtype.val hz⟩, fun ⟨z, hz⟩ => ⟨z, Subtype.ext hz⟩⟩
  · obtain ⟨γ, hγ, hγC, x, hx⟩ := hd.isContractibleCurve
    have hm (z : Circle) : δ' z ∈ range γ := hγC.symm.subset (hδ z)
    let u : C(Circle, Circle) := ⟨fun z => hγ.toHomeomorph.symm ⟨δ' z, hm z⟩, by fun_prop⟩
    have hu : γ.comp u = δ' := ContinuousMap.ext fun z =>
      congrArg Subtype.val (hγ.toHomeomorph.apply_symm_apply ⟨δ' z, hm z⟩)
    refine h ((turns_eq_of_homotopic (γ' := .const _ x.1) ?_).trans ?_)
    · have := (ContinuousMap.Homotopic.refl ⟨_, hv⟩).comp (hx.comp (.refl u))
      rw [hu] at this
      exact this
    · exact Circle.degree_const (firstCoord x)
  · have hm (z : Circle) : ∃ w : ↥(closedBall (0 : ℂ) 1 \ {0}), ‖(w : ℂ)‖ = 1 ∧ f w = δ' z :=
      hfC.symm.subset (hδ z)
    let u : C(Circle, ↥(closedBall (0 : ℂ) 1 \ {0})) :=
      ⟨fun z => hf.isEmbedding.toHomeomorph.symm ⟨δ' z, (hm z).imp fun _ h => h.2⟩, by fun_prop⟩
    have hu (z : Circle) : f (u z) = δ' z :=
      congrArg Subtype.val (hf.isEmbedding.toHomeomorph.apply_symm_apply _)
    have hu1 (z : Circle) : ‖(u z : ℂ)‖ = 1 := by
      obtain ⟨w, hw, e⟩ := hm z
      rwa [hf.injective ((hu z).trans e.symm)]
    -- small circles miss the curve
    have hK : IsCompact (Subtype.val '' (f ⁻¹' (Subtype.val ⁻¹' curve)) : Set ℂ) :=
      (hf.isCompact_preimage ((IsInducing.subtypeVal.isCompact_preimage_iff (by
        rw [Subtype.range_coe]
        exact curve_subset_interior marking (mem_singleton curve))).2
          isSimpleClosedCurve_curve.isCompact)).image continuous_subtype_val
    obtain ⟨ε, hε, hεK⟩ := Metric.isOpen_iff.1 hK.isClosed.isOpen_compl 0 (by
      rintro ⟨w, -, hw⟩
      exact w.2.2 hw)
    obtain ⟨r, hr, hr'⟩ : ∃ r ∈ Ioo (0 : ℝ) 1, r < ε :=
      ⟨min ε 1 / 2, ⟨by positivity, by linarith [min_le_right ε 1]⟩, by linarith [min_le_left ε 1]⟩
    have hs (s : I) : 1 - s * (1 - r) ∈ Icc r 1 := by
      constructor <;> nlinarith [s.2.1, s.2.2, hr.1, hr.2]
    have hn (s : I) (z : Circle) : ‖((1 - s * (1 - r) : ℝ) * u z : ℂ)‖ = 1 - s * (1 - r) := by
      rw [norm_mul, hu1, mul_one, Complex.norm_real, Real.norm_of_nonneg (hr.1.le.trans (hs s).1)]
    have hmem (s : I) (z : Circle) :
        ((1 - s * (1 - r) : ℝ) * u z : ℂ) ∈ closedBall (0 : ℂ) 1 \ {0} := by
      refine ⟨mem_closedBall_zero_iff.2 ((hn s z).trans_le (hs s).2), fun h0 => ?_⟩
      have := hn s z
      rw [mem_singleton_iff.1 h0, norm_zero] at this
      linarith [(hs s).1, hr.1]
    let F : C(I × Circle, Body) := ⟨fun q => f ⟨_, hmem q.1 q.2⟩, by
      have := hf.continuous
      fun_prop⟩
    refine h ((turns_eq_of_homotopic (γ' := F.comp ⟨fun z => (1, z), by fun_prop⟩)
      ⟨⟨F, fun z => ?_, fun z => rfl⟩⟩).trans (turns_eq_zero_of_notMem fun z hz => ?_))
    · exact congrArg Subtype.val ((congrArg f (Subtype.ext (by simp))).trans (hu z))
    · refine hεK (mem_ball_zero_iff.2 ((hn 1 z).trans_lt ?_)) ⟨_, hz, rfl⟩
      simpa using hr'

/-! ### The curves in the class of the seam -/

/-- A homeomorphism keeps the curve and its point if the image of the standard marking has them. -/
theorem image_curve_of_curves_eq (hc : (imageMarking (X := eSurface) k marking).curves = {curve})
    (hp : (imageMarking (X := eSurface) k marking).points = {basePoint}) :
    (k : Body ≃ₜ Body) '' curve = curve ∧ (k : Body ≃ₜ Body) basePoint = basePoint :=
  ⟨singleton_injective ((image_singleton (f := fun c => (k : Body ≃ₜ Body) '' c)).symm.trans hc),
    singleton_injective (image_singleton.symm.trans hp)⟩

/-- The products of powers of `(a b a)²` and `a` keep the curve and its point, up to isotopy. -/
theorem exists_fix_curve (ha : IsLeftDehnTwist eSurface.orientation curve (HomeoMod.mk a))
    (hb : IsLeftDehnTwist eSurface.orientation seam (HomeoMod.mk b)) (m n : ℤ) :
    ∃ t : homeoGroup eSurface.orientation (∅ : Set Body), (t : Body ≃ₜ Body) '' curve = curve ∧
      (t : Body ≃ₜ Body) basePoint = basePoint ∧
        loopAction t = loopAction (((a * b * a) ^ 2) ^ m * a ^ n) := by
  let K : Subgroup (homeoGroup eSurface.orientation (∅ : Set Body)) :=
    { carrier := {t | (t : Body ≃ₜ Body) '' curve = curve ∧
        (t : Body ≃ₜ Body) basePoint = basePoint}
      one_mem' := ⟨image_id _, rfl⟩
      mul_mem' := fun {s t} hs ht => ⟨by
        show ((s : Body ≃ₜ Body) ∘ (t : Body ≃ₜ Body)) '' curve = curve
        rw [image_comp, ht.1, hs.1], by
        show (s : Body ≃ₜ Body) ((t : Body ≃ₜ Body) basePoint) = basePoint
        rw [ht.2, hs.2]⟩
      inv_mem' := fun {t} ht => ⟨by
        show (t : Body ≃ₜ Body).symm '' curve = curve
        conv_lhs => rw [← ht.1]
        exact (t : Body ≃ₜ Body).toEquiv.symm_image_image curve,
        (Homeomorph.symm_apply_eq _).2 ht.2.symm⟩ }
  -- the half twists about a side of the curve and about the boundary
  obtain ⟨k₁, ⟨-, -, hc₁, hp₁, -⟩, e₁⟩ := exists_sideBraiding (g := 1) ha hb
  rw [one_mul, imageMarking_one] at hc₁ hp₁
  obtain ⟨k₂, hk₂, s₂, c₂⟩ := exists_outerTwist isStandardChart_chart
    (isStandardChart_chartSeamMarking (ArbitrarySeams.isPieceChart_comp_halfTwist
      isStandardChart_chart.1)) rfl rfl (chart_holes (-1) (by simp [pantsHoles]))
      (chart_holes 1 (by simp [pantsHoles]))
  have h₁ : k₁ ∈ K := image_curve_of_curves_eq hc₁ hp₁
  have h₂ : k₂ ∈ K := image_curve_of_curves_eq (hk₂ ▸ rfl) (hk₂ ▸ rfl)
  have e₂ : loopAction (k₁ * k₂) = loopAction a := by
    obtain ⟨a1, a2⟩ := loopAction_curve ha
    obtain ⟨s1, s2⟩ := loopAction_sq ha hb
    refine loopAction_ext ?_ ?_
    · rw [map_mul, MulAut.mul_apply, c₂, a1, e₁]
      simp only [map_mul, map_inv, s1, s2]
      group
    · rw [map_mul, MulAut.mul_apply, s₂, a2, e₁]
      simp only [map_mul, map_inv, s1, s2]
      group
  obtain ⟨hc, hp⟩ := mul_mem (zpow_mem h₁ m) (zpow_mem (mul_mem h₁ h₂) n)
  exact ⟨_, hc, hp, by rw [map_mul, map_mul, map_zpow, map_zpow, map_zpow, map_zpow, e₁, e₂]⟩

/-- **The curves in the class of the seam.**  Every simple closed curve in the interior with a loop
in the class of the seam is the image of the curve under the product of three twists, up to isotopy,
with any of its points as the image of the marked one. -/
theorem exists_image_curve_eq (ha : IsLeftDehnTwist eSurface.orientation curve (HomeoMod.mk a))
    (hb : IsLeftDehnTwist eSurface.orientation seam (HomeoMod.mk b)) (hC : IsSimpleClosedCurve C)
    (hCi : C ⊆ (𝓡∂ 2).interior Body) {x p : Body} (γ : Path x x) (hγ : ∀ t, γ t ∈ C)
    (P : Path.Homotopic.Quotient x (chart outerPoint))
    (hP : P.symm.trans ((Path.Homotopic.Quotient.mk γ).trans P) = seamClass) (hp : p ∈ C) :
    ∃ s : homeoGroup eSurface.orientation (∅ : Set Body), HomeoMod.mk s = HomeoMod.mk (a * b * a) ∧
      (s : Body ≃ₜ Body) '' curve = C ∧ (s : Body ≃ₜ Body) basePoint = p := by
  obtain ⟨T, hTc, hTs, hT⟩ := exists_turnsHom
  -- the loop as a map of the circle
  obtain ⟨δ, hδ⟩ := FundamentalGroup.exists_circleMap γ
  have hδC (z : Circle) : δ z ∈ C := by
    obtain ⟨t, rfl⟩ := FundamentalGroup.exists_unitInterval_exp_eq z
    exact hδ t ▸ hγ t
  have hr : FundamentalGroup.RepresentsLoop seamClass δ := by
    obtain rfl : δ 1 = x := by simpa using hδ 0
    refine representsLoop_of_trans P.symm ?_
    rw [symm_symm_eq, ← hP]
    simp only [trans_assoc, trans_symm_trans, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.trans_refl]
    exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => (hδ t).symm))
  have hess := isEssentialCurve_of_turns hC hCi hδC fun e => one_ne_zero (α := ℤ)
    (Multiplicative.ofAdd.injective (hTs.symm.trans ((hT _ _ hr).trans (congrArg _ e))))
  -- the curve occurs in a marking
  have hint := isConnected_interior eSurface isOfType_body
  obtain ⟨N, -, hN⟩ := exists_agreeOutside_carrying isOfType_body (isAdapted_interior hint marking)
    (finite_singleton C) (fun c hc => hc ▸ hCi) (pairwise_singleton C _) (fun c hc => hc ▸ hess)
    (fun c hc d hd h => (h (hc.trans hd.symm)).elim) (fun _ => p) (fun c hc => hc ▸ hp)
  obtain ⟨hNC, hNp⟩ := hN C rfl
  obtain ⟨h, hh⟩ := exists_eq_imageMarking (isStandard_standardise N)
  have hhC : (h : Body ≃ₜ Body) '' curve = C := by
    rw [← standardise_curves, hh] at hNC
    obtain ⟨_, rfl, e⟩ := hNC
    exact e
  have hhp : (h : Body ≃ₜ Body) basePoint = p := by
    rw [← standardise_points, hh] at hNp
    obtain ⟨_, rfl, e⟩ := hNp
    exact e
  have hk : T (loopAction (h⁻¹ * (a * b * a)) curveClass) = 1 := by
    have h1 : loopAction (a * b * a) curveClass = seamClass⁻¹ := by
      obtain ⟨a1, a2⟩ := loopAction_curve ha
      obtain ⟨-, b2⟩ := loopAction_seam hb
      simp only [map_mul, MulAut.mul_apply, map_inv, a1, a2, b2]
      group
    have h2 : T (loopAction h⁻¹ seamClass) = _ := hT _ _ (hr.map_of_eq
      (((h⁻¹ : homeoGroup eSurface.orientation (∅ : Set Body)) : Body ≃ₜ Body) : C(Body, Body))
        apply_outer)
    have h3 : firstCoord.comp ((((h⁻¹ : homeoGroup eSurface.orientation (∅ : Set Body)) :
        Body ≃ₜ Body) : C(Body, Body)).comp δ) = .const Circle negOne :=
      ContinuousMap.ext fun z => Subtype.ext (by
        obtain ⟨y, hy, e⟩ := hhC.symm.subset (hδC z)
        exact (((Homeomorph.symm_apply_eq _).2 e.symm : (h : Body ≃ₜ Body).symm (δ z) = y) ▸ hy :))
    rw [map_mul, MulAut.mul_apply, h1, map_inv, map_inv, h2, turns, h3, Circle.degree_const]
    rfl
  obtain ⟨m, n, hmn⟩ := exists_loopAction_eq_zpow ha hb hTc hTs hk
  obtain ⟨t, htc, htp, ht⟩ := exists_fix_curve ha hb m n
  refine ⟨h * t, mk_eq_mk_iff_loopAction.2 ?_, ?_, ?_⟩
  · rw [map_mul, ht, ← hmn, ← map_mul, mul_inv_cancel_left]
  · show ((h : Body ≃ₜ Body) ∘ (t : Body ≃ₜ Body)) '' curve = C
    rw [image_comp, htc, hhC]
  · show (h : Body ≃ₜ Body) ((t : Body ≃ₜ Body) basePoint) = p
    rw [htp, hhp]

end AdditionalLemmas.Lego
