/-
The nearest point projection onto a closed smooth submanifold of a finite-dimensional space.
-/
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas

/-!
# Nearest points of a smooth submanifold

Let `B` be a positive definite symmetric bilinear form on a finite-dimensional space `F` and let
the closed set `S` be covered by smooth parametrisations with injective derivative.  Near `S`
there is a single point of `S` nearest for `B`, and it depends smoothly on the point: a nearest
point solves the equation of orthogonality to the tangent space, and the implicit function
theorem gives a single solution near each point of `S`.

## Main definitions

* `IsImmersedPatch S V φ`: a smooth parametrisation of an open part of `S`.
* `nearestPoint B S y`: a point of `S` nearest to `y`.
* `nearestDomain B S`: the points near which the nearest point is unique and smooth.

## Main results

* `subset_nearestDomain`: a closed set with patches at all points lies in the domain.
* `fderiv_nearestPoint`: on `S` the derivative of the nearest point is the orthogonal projection
  onto the tangent space.
-/

open Filter Set
open scoped ContDiff Topology

noncomputable section

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The map `φ` on the open set `V` is a smooth parametrisation, of injective derivative, of an
open part of `S`, and it is open onto its image. -/
structure IsImmersedPatch (S : Set F) (V : Set G) (φ : G → F) : Prop where
  /-- The parameters form an open set. -/
  isOpen : IsOpen V
  /-- The parametrisation is smooth. -/
  contDiffOn : ContDiffOn ℝ ∞ φ V
  /-- The derivative is injective. -/
  injective_fderiv : ∀ q ∈ V, Function.Injective (fderiv ℝ φ q)
  /-- Open sets of parameters give open parts of `S`. -/
  exists_image_eq : ∀ V' ⊆ V, IsOpen V' → ∃ U : Set F, IsOpen U ∧ φ '' V' = S ∩ U

open Classical in
/-- A point of `S` nearest to `y` for the form `B`, and `y` itself if there is none. -/
def nearestPoint (B : F →L[ℝ] F →L[ℝ] ℝ) (S : Set F) (y : F) : F :=
  if h : ∃ x ∈ S, ∀ x' ∈ S, B (y - x) (y - x) ≤ B (y - x') (y - x') then h.choose else y

/-- The points with a neighbourhood on which the nearest point is unique and smooth. -/
def nearestDomain (B : F →L[ℝ] F →L[ℝ] ℝ) (S : Set F) : Set F :=
  {y | ∃ W : Set F, IsOpen W ∧ y ∈ W ∧ ContDiffOn ℝ ∞ (nearestPoint B S) W ∧
    ∀ z ∈ W, nearestPoint B S z ∈ S ∧ ∀ x ∈ S, x ≠ nearestPoint B S z →
      B (z - nearestPoint B S z) (z - nearestPoint B S z) < B (z - x) (z - x)}

variable {B : F →L[ℝ] F →L[ℝ] ℝ} {S : Set F}

/-- The domain of the nearest point is open. -/
theorem isOpen_nearestDomain : IsOpen (nearestDomain B S) :=
  isOpen_iff_forall_mem_open.2 fun _ ⟨W, hW, hy, h⟩ =>
    ⟨W, fun _ hz => ⟨W, hW, hz, h⟩, hW, hy⟩

/-- The nearest point is smooth on its domain. -/
theorem contDiffOn_nearestPoint :
    ContDiffOn ℝ ∞ (nearestPoint B S) (nearestDomain B S) := fun _ ⟨_, hW, hy, hs, _⟩ =>
  (hs.contDiffAt (hW.mem_nhds hy)).contDiffWithinAt

/-- On its domain the nearest point lies in the set. -/
theorem nearestPoint_mem {y : F} (hy : y ∈ nearestDomain B S) : nearestPoint B S y ∈ S := by
  obtain ⟨W, -, hy, -, h⟩ := hy
  exact (h y hy).1

/-- On its domain the nearest point is strictly nearer than the other points of the set. -/
theorem nearestPoint_lt {y : F} (hy : y ∈ nearestDomain B S) {x : F} (hx : x ∈ S)
    (hne : x ≠ nearestPoint B S y) :
    B (y - nearestPoint B S y) (y - nearestPoint B S y) < B (y - x) (y - x) := by
  obtain ⟨W, -, hy, -, h⟩ := hy
  exact (h y hy).2 x hx hne

/-- A strictly nearest point is the nearest point. -/
theorem nearestPoint_eq_of_forall_lt {y p : F} (hp : p ∈ S)
    (h : ∀ x ∈ S, x ≠ p → B (y - p) (y - p) < B (y - x) (y - x)) : nearestPoint B S y = p := by
  classical
  have he : ∃ x ∈ S, ∀ x' ∈ S, B (y - x) (y - x) ≤ B (y - x') (y - x') :=
    ⟨p, hp, fun x' hx' => by
      rcases eq_or_ne x' p with rfl | hne
      exacts [le_rfl, (h x' hx' hne).le]⟩
  rw [nearestPoint, dif_pos he]
  by_contra hne
  exact absurd (he.choose_spec.2 p hp) (not_le.2 (h _ he.choose_spec.1 hne))

/-- A positive definite form on a finite-dimensional space bounds the square of the norm. -/
theorem exists_pos_mul_sq_norm_le [FiniteDimensional ℝ F] (hB : ∀ v ≠ 0, 0 < B v v) :
    ∃ c > 0, ∀ v, c * ‖v‖ ^ 2 ≤ B v v := by
  have hK : IsCompact (Metric.sphere (0 : F) 1) := isCompact_sphere 0 1
  obtain ⟨c, hc, hle⟩ := hK.exists_forall_le' (f := fun v => B v v) (a := 0)
    (by fun_prop) fun v hv => hB v (by
      rintro rfl
      simp at hv)
  refine ⟨c, hc, fun v => ?_⟩
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hn : 0 < ‖v‖ := norm_pos_iff.2 hv
  have h := hle (‖v‖⁻¹ • v) (by simp [norm_smul, hn.ne'])
  simp only [map_smul, smul_apply, smul_eq_mul] at h
  calc c * ‖v‖ ^ 2 ≤ ‖v‖⁻¹ * (‖v‖⁻¹ * B v v) * ‖v‖ ^ 2 :=
        mul_le_mul_of_nonneg_right h (by positivity)
    _ = B v v := by field_simp

/-- In a closed non-empty set there is a nearest point. -/
theorem exists_forall_le_sub [FiniteDimensional ℝ F] (hB : ∀ v ≠ 0, 0 < B v v) (hS : IsClosed S)
    (hne : S.Nonempty) (y : F) :
    ∃ x ∈ S, ∀ x' ∈ S, B (y - x) (y - x) ≤ B (y - x') (y - x') := by
  obtain ⟨c, hc, hle⟩ := exists_pos_mul_sq_norm_le hB
  obtain ⟨x₀, hx₀⟩ := hne
  set R : ℝ := √(B (y - x₀) (y - x₀) / c) with hR
  have hK : IsCompact (S ∩ Metric.closedBall y R) := (isCompact_closedBall y R).inter_left hS
  have hin : ∀ x ∈ S, B (y - x) (y - x) ≤ B (y - x₀) (y - x₀) →
      x ∈ S ∩ Metric.closedBall y R := by
    intro x hx h
    refine ⟨hx, ?_⟩
    rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev, hR]
    refine Real.le_sqrt_of_sq_le ?_
    rw [le_div_iff₀ hc]
    linarith [hle (y - x)]
  obtain ⟨x, hx, hmin⟩ := hK.exists_isMinOn ⟨x₀, hin x₀ hx₀ le_rfl⟩
    (f := fun x => B (y - x) (y - x)) (by fun_prop)
  refine ⟨x, hx.1, fun x' hx' => ?_⟩
  rcases le_total (B (y - x') (y - x')) (B (y - x₀) (y - x₀)) with h | h
  · exact hmin (hin x' hx' h)
  · exact (hmin (hin x₀ hx₀ le_rfl)).trans h

variable [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]

/-- The equation of orthogonality to the tangent space: `(y, q) ↦ (h ↦ B (Dφ_q h) (y - φ q))`. -/
def normalEquation (B : F →L[ℝ] F →L[ℝ] ℝ) (φ : G → F) (z : F × G) : G →L[ℝ] ℝ :=
  (B.flip (z.1 - φ z.2)).comp (fderiv ℝ φ z.2)

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ G] in
/-- A nearest point inside a patch solves the equation of orthogonality. -/
theorem normalEquation_eq_zero (hsymm : ∀ v w, B v w = B w v) {V : Set G} {φ : G → F}
    (hφ : IsImmersedPatch S V φ) {y : F} {q : G} (hq : q ∈ V)
    (hmin : ∀ x ∈ S, B (y - φ q) (y - φ q) ≤ B (y - x) (y - x)) :
    normalEquation B φ (y, q) = 0 := by
  have hφd : HasFDerivAt φ (fderiv ℝ φ q) q :=
    ((hφ.contDiffOn.contDiffAt (hφ.isOpen.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt
  have hd : HasFDerivAt (fun r => y - φ r) (-fderiv ℝ φ q) q := hφd.const_sub y
  have hd2 := B.hasFDerivAt_of_bilinear hd hd
  have hloc : IsLocalMin (fun r => B (y - φ r) (y - φ r)) q := by
    obtain ⟨U, -, hU⟩ := hφ.exists_image_eq V subset_rfl hφ.isOpen
    filter_upwards [hφ.isOpen.mem_nhds hq] with r hr
    exact hmin _ (hU ▸ mem_image_of_mem φ hr : φ r ∈ S ∩ U).1
  have h0 := hloc.hasFDerivAt_eq_zero hd2
  ext h
  have h1 := congrArg (fun L : G →L[ℝ] ℝ => L h) h0
  simp only [add_apply, ContinuousLinearMap.precompR_apply,
    ContinuousLinearMap.precompL_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.comp_apply, neg_apply, zero_apply, map_neg] at h1
  show B (fderiv ℝ φ q h) (y - φ q) = 0
  rw [hsymm (y - φ q)] at h1
  linarith

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ G] in
/-- The equation of orthogonality is smooth over a patch. -/
theorem contDiffOn_normalEquation {V : Set G} {φ : G → F} (hφ : IsImmersedPatch S V φ) :
    ContDiffOn ℝ ∞ (normalEquation B φ) (univ ×ˢ V) := by
  have h1 : ContDiffOn ℝ ∞ (fun z : F × G => φ z.2) (univ ×ˢ V) :=
    hφ.contDiffOn.comp contDiffOn_snd fun z hz => hz.2
  have h2 : ContDiffOn ℝ ∞ (fun z : F × G => fderiv ℝ φ z.2) (univ ×ˢ V) :=
    (hφ.contDiffOn.fderiv_of_isOpen hφ.isOpen (m := ∞) (by simp)).comp contDiffOn_snd
      fun z hz => hz.2
  exact (B.flip.contDiff.comp_contDiffOn (contDiffOn_fst.sub h1)).clm_comp h2

/-- Near a point of a patch the equation of orthogonality has one solution, depending smoothly
on the point of the space, and its derivative at the point of `S` is orthogonal. -/
theorem exists_orthogonal_section (hB : ∀ v ≠ 0, 0 < B v v) {V : Set G} {φ : G → F}
    (hφ : IsImmersedPatch S V φ) {q₀ : G} (hq₀ : q₀ ∈ V) :
    ∃ (W : Set F) (V' : Set G) (r : F → G), IsOpen W ∧ φ q₀ ∈ W ∧ IsOpen V' ∧ q₀ ∈ V' ∧
      V' ⊆ V ∧ ContDiffOn ℝ ∞ r W ∧ r (φ q₀) = q₀ ∧ (∀ y ∈ W, r y ∈ V) ∧
      (∀ y ∈ W, ∀ q ∈ V', normalEquation B φ (y, q) = 0 → q = r y) ∧
      ∀ v h, B (fderiv ℝ φ q₀ h) (v - fderiv ℝ φ q₀ (fderiv ℝ r (φ q₀) v)) = 0 := by
  set p := φ q₀ with hp
  set Φ := normalEquation B φ
  have hVo : IsOpen ((univ : Set F) ×ˢ V) := isOpen_univ.prod hφ.isOpen
  have hΦ : ContDiffOn ℝ ∞ Φ (univ ×ˢ V) := contDiffOn_normalEquation hφ
  have hpq : (p, q₀) ∈ (univ : Set F) ×ˢ V := ⟨mem_univ _, hq₀⟩
  -- the derivative of the equation at the point
  set A : G →L[ℝ] F := fderiv ℝ φ q₀
  have hA : HasFDerivAt φ A q₀ :=
    ((hφ.contDiffOn.contDiffAt (hφ.isOpen.mem_nhds hq₀)).differentiableAt (by simp)).hasFDerivAt
  have h1 : HasFDerivAt (fun z : F × G => z.1 - φ z.2)
      ((ContinuousLinearMap.fst ℝ F G) - A.comp (ContinuousLinearMap.snd ℝ F G)) (p, q₀) :=
    hasFDerivAt_fst.sub (hA.comp (p, q₀) hasFDerivAt_snd)
  have h2 : HasFDerivAt (fun z : F × G => B.flip (z.1 - φ z.2))
      (B.flip.comp ((ContinuousLinearMap.fst ℝ F G) - A.comp (ContinuousLinearMap.snd ℝ F G)))
      (p, q₀) := B.flip.hasFDerivAt.comp (p, q₀) h1
  have h3 : DifferentiableAt ℝ (fun z : F × G => fderiv ℝ φ z.2) (p, q₀) :=
    (((hφ.contDiffOn.fderiv_of_isOpen hφ.isOpen (m := ∞) (by simp)).contDiffAt
      (hφ.isOpen.mem_nhds hq₀)).differentiableAt (by simp)).comp (p, q₀) differentiableAt_snd
  have hΦd := h2.clm_comp h3.hasFDerivAt
  -- its form on a pair
  have hval : ∀ v w h, fderiv ℝ Φ (p, q₀) (v, w) h = B (A h) (v - A w) := by
    intro v w h
    rw [show fderiv ℝ Φ (p, q₀) = _ from hΦd.fderiv]
    simp [A, hp]
  -- the derivative of `(y, q) ↦ (y, Φ (y, q))` is invertible
  set Ψ : F × G → F × (G →L[ℝ] ℝ) := fun z => (z.1, Φ z)
  set T₀ : F × G →L[ℝ] F × (G →L[ℝ] ℝ) :=
    (ContinuousLinearMap.fst ℝ F G).prod (fderiv ℝ Φ (p, q₀))
  have hinj : Function.Injective T₀ := by
    refine (injective_iff_map_eq_zero _).2 fun ⟨v, w⟩ hvw => ?_
    have hv : v = 0 := congrArg Prod.fst hvw
    have hw : fderiv ℝ Φ (p, q₀) (v, w) w = 0 := by
      rw [show fderiv ℝ Φ (p, q₀) (v, w) = 0 from congrArg Prod.snd hvw]
      rfl
    rw [hval, hv, zero_sub, map_neg, neg_eq_zero] at hw
    have hAw : A w = 0 := by_contra fun h => (hB _ h).ne' hw
    have hw0 : w = 0 := hφ.injective_fderiv q₀ hq₀ (hAw.trans (map_zero _).symm)
    simp [hv, hw0]
  have hfr : Module.finrank ℝ (F × G) = Module.finrank ℝ (F × (G →L[ℝ] ℝ)) := by
    rw [Module.finrank_prod, Module.finrank_prod,
      ← (LinearMap.toContinuousLinearMap : (G →ₗ[ℝ] ℝ) ≃ₗ[ℝ] G →L[ℝ] ℝ).finrank_eq,
      Subspace.dual_finrank_eq]
  let T : (F × G) ≃L[ℝ] F × (G →L[ℝ] ℝ) :=
    (LinearMap.linearEquivOfInjective T₀.toLinearMap hinj hfr).toContinuousLinearEquiv
  have hTd : HasFDerivAt Ψ (T : F × G →L[ℝ] F × (G →L[ℝ] ℝ)) (p, q₀) := by
    have hT : (T : F × G →L[ℝ] F × (G →L[ℝ] ℝ)) = T₀ := by
      ext z <;> rfl
    rw [hT]
    exact hasFDerivAt_fst.prodMk hΦd.differentiableAt.hasFDerivAt
  have hΨ : ContDiffOn ℝ ∞ Ψ (univ ×ˢ V) := contDiffOn_fst.prodMk hΦ
  have hΨat := hΨ.contDiffAt (hVo.mem_nhds hpq)
  set e₀ := hΨat.toOpenPartialHomeomorph Ψ hTd (by simp)
  have he₀ : ∀ z, e₀ z = Ψ z := fun z =>
    congrFun (hΨat.toOpenPartialHomeomorph_coe hTd (by simp)) z
  -- restrict to where the derivative stays invertible
  set O : Set (F × G) := (univ ×ˢ V) ∩ fderiv ℝ Ψ ⁻¹' range
    (ContinuousLinearEquiv.toContinuousLinearMap :
      ((F × G) ≃L[ℝ] F × (G →L[ℝ] ℝ)) → F × G →L[ℝ] F × (G →L[ℝ] ℝ))
  have hO : IsOpen O := (hΨ.continuousOn_fderiv_of_isOpen hVo (by simp)).isOpen_inter_preimage
    hVo ContinuousLinearEquiv.isOpen
  set e := e₀.restrOpen O hO
  have hes : e.source = e₀.source ∩ O := e₀.restrOpen_source O hO
  have hmem : (p, q₀) ∈ e.source := by
    rw [hes]
    exact ⟨hΨat.mem_toOpenPartialHomeomorph_source hTd (by simp), hpq, T, hTd.fderiv.symm⟩
  have hΦ0 : Φ (p, q₀) = 0 := by
    ext h
    simp [Φ, normalEquation, hp]
  have hec : ∀ z, e z = Ψ z := he₀
  have hsymm : ∀ a ∈ e.target, ContDiffAt ℝ ∞ e.symm a := fun a ha => by
    have h1 : e.symm a ∈ e₀.source ∩ O := hes ▸ e.map_target ha
    obtain ⟨-, hV, A', hA'⟩ := h1
    have h4 : ContDiffAt ℝ ∞ Ψ (e.symm a) := hΨ.contDiffAt (hVo.mem_nhds hV)
    have h5 : HasFDerivAt e (A' : F × G →L[ℝ] F × (G →L[ℝ] ℝ)) (e.symm a) := by
      rw [hA']
      exact (h4.differentiableAt (by simp)).hasFDerivAt.congr_of_eventuallyEq
        (Eventually.of_forall hec)
    exact e.contDiffAt_symm ha h5 (h4.congr_of_eventuallyEq (Eventually.of_forall hec))
  -- a product neighbourhood inside the source
  obtain ⟨W₀, V', hW₀, hpW₀, hV', hqV', hWV⟩ : ∃ (W₀ : Set F) (V' : Set G), IsOpen W₀ ∧ p ∈ W₀ ∧
      IsOpen V' ∧ q₀ ∈ V' ∧ W₀ ×ˢ V' ⊆ e.source := by
    obtain ⟨W₀, V', h1, h2, h3, h4, h5⟩ :=
      isOpen_prod_iff.1 e.open_source p q₀ hmem
    exact ⟨W₀, V', h1, h3, h2, h4, h5⟩
  set W : Set F := W₀ ∩ (fun y => (y, (0 : G →L[ℝ] ℝ))) ⁻¹' e.target
  have hW : IsOpen W := hW₀.inter (e.open_target.preimage (by fun_prop))
  have hep : e (p, q₀) = (p, 0) := by
    rw [hec]
    exact Prod.ext rfl hΦ0
  have hpW : p ∈ W := ⟨hpW₀, by
    show (p, (0 : G →L[ℝ] ℝ)) ∈ e.target
    rw [← hep]
    exact e.map_source hmem⟩
  set r : F → G := fun y => (e.symm (y, 0)).2
  have hr : ContDiffOn ℝ ∞ r W := fun y hy =>
    ((hsymm _ hy.2).snd.comp y (contDiff_prodMk_left (0 : G →L[ℝ] ℝ)).contDiffAt).contDiffWithinAt
  have hrp : r p = q₀ := by
    show (e.symm (p, 0)).2 = q₀
    rw [← hep, e.left_inv hmem]
  have hrz : ∀ y ∈ W, r y ∈ V ∧ Φ (y, r y) = 0 := by
    intro y hy
    have h1 : e.symm (y, 0) ∈ e₀.source ∩ O := hes ▸ e.map_target hy.2
    have h2 := e.right_inv hy.2
    rw [hec] at h2
    have hfst : (e.symm (y, 0)).1 = y := congrArg Prod.fst h2
    have h3 : (y, r y) = e.symm (y, 0) := Prod.ext hfst.symm rfl
    refine ⟨h1.2.1.2, ?_⟩
    rw [h3]
    exact congrArg Prod.snd h2
  have hV'V : V' ⊆ V := fun q hq => by
    have h0 : (p, q) ∈ e.source := hWV (show (p, q) ∈ W₀ ×ˢ V' from ⟨hpW₀, hq⟩)
    have h1 : (p, q) ∈ e₀.source ∩ O := hes ▸ h0
    exact h1.2.1.2
  refine ⟨W, V', r, hW, hpW, hV', hqV', hV'V, hr, hrp, fun y hy => (hrz y hy).1,
    fun y hy q hq hq0 => ?_, fun v h => ?_⟩
  · have h1 := e.left_inv (hWV (show (y, q) ∈ W₀ ×ˢ V' from ⟨hy.1, hq⟩))
    rw [hec] at h1
    change e.symm (y, Φ (y, q)) = (y, q) at h1
    rw [show Φ (y, q) = 0 from hq0] at h1
    exact (congrArg Prod.snd h1).symm
  · -- differentiate the equation along the solution
    have hrd := ((hr.contDiffAt (hW.mem_nhds hpW)).differentiableAt (by simp)).hasFDerivAt
    have hΦd' : HasFDerivAt Φ (fderiv ℝ Φ (p, q₀)) (p, r p) := by
      rw [hrp]
      exact hΦd.differentiableAt.hasFDerivAt
    have hcomp := hΦd'.comp p ((hasFDerivAt_id p).prodMk hrd)
    have hz : HasFDerivAt (fun y => Φ (y, r y)) (0 : F →L[ℝ] G →L[ℝ] ℝ) p :=
      (hasFDerivAt_const (0 : G →L[ℝ] ℝ) p).congr_of_eventuallyEq
        (eventually_of_mem (hW.mem_nhds hpW) fun y hy => (hrz y hy).2)
    have h0 := congrArg (fun L : F →L[ℝ] G →L[ℝ] ℝ => L v h) (hcomp.unique hz)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, zero_apply] at h0
    rwa [hval] at h0

/-- Near a point of a patch the nearest point is the image of the smooth solution of the equation
of orthogonality, and it is unique. -/
theorem exists_nearestPoint_eq (hsymm : ∀ v w, B v w = B w v) (hB : ∀ v ≠ 0, 0 < B v v)
    (hS : IsClosed S) {V : Set G} {φ : G → F} (hφ : IsImmersedPatch S V φ) {q₀ : G}
    (hq₀ : q₀ ∈ V) :
    ∃ (W : Set F) (r : F → G), IsOpen W ∧ φ q₀ ∈ W ∧ W ⊆ nearestDomain B S ∧
      ContDiffOn ℝ ∞ r W ∧ r (φ q₀) = q₀ ∧ (∀ y ∈ W, r y ∈ V ∧ nearestPoint B S y = φ (r y) ∧
        normalEquation B φ (y, r y) = 0) ∧
      ∀ v h, B (fderiv ℝ φ q₀ h) (v - fderiv ℝ φ q₀ (fderiv ℝ r (φ q₀) v)) = 0 := by
  obtain ⟨W₁, V', r, hW₁, hpW₁, hV', hqV', hV'V, hr, hrp, hrV, huniq, horth⟩ :=
    exists_orthogonal_section hB hφ hq₀
  set p := φ q₀
  obtain ⟨U, hU, hUeq⟩ := hφ.exists_image_eq V' hV'V hV'
  have hpS : p ∈ S ∩ U := hUeq ▸ mem_image_of_mem φ hqV'
  obtain ⟨c, hc, hle⟩ := exists_pos_mul_sq_norm_le hB
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU p hpS.2
  set C : ℝ := ‖B‖ + c
  have hC : 0 < C := by positivity
  -- a nearest point of a point near `p` is near `p`
  set δ : ℝ := ε / (1 + √(C / c)) with hδdef
  have hδ : 0 < δ := by positivity
  set W := W₁ ∩ Metric.ball p δ
  have key : ∀ y ∈ W, ∀ x ∈ S, (∀ x' ∈ S, B (y - x) (y - x) ≤ B (y - x') (y - x')) →
      x = φ (r y) ∧ normalEquation B φ (y, r y) = 0 := by
    intro y hy x hx hmin
    have h1 : c * ‖y - x‖ ^ 2 ≤ C * ‖y - p‖ ^ 2 :=
      calc c * ‖y - x‖ ^ 2 ≤ B (y - x) (y - x) := hle _
        _ ≤ B (y - p) (y - p) := hmin p hpS.1
        _ ≤ ‖B‖ * ‖y - p‖ * ‖y - p‖ := (le_abs_self _).trans (B.le_opNorm₂ _ _)
        _ ≤ C * ‖y - p‖ ^ 2 := by nlinarith [norm_nonneg (y - p)]
    have h2 : ‖y - x‖ ≤ √(C / c) * ‖y - p‖ := by
      rw [← Real.sqrt_sq (norm_nonneg (y - p)), ← Real.sqrt_mul (by positivity)]
      refine Real.le_sqrt_of_sq_le ?_
      rw [div_mul_eq_mul_div, le_div_iff₀ hc, mul_comm]
      exact h1
    have h3 : ‖y - p‖ < δ := by
      simpa [dist_eq_norm] using hy.2
    have hxU : x ∈ U := hεU <| by
      rw [Metric.mem_ball, dist_eq_norm]
      calc ‖x - p‖ ≤ ‖x - y‖ + ‖y - p‖ := norm_sub_le_norm_sub_add_norm_sub x y p
        _ ≤ (1 + √(C / c)) * ‖y - p‖ := by rw [norm_sub_rev x y]; nlinarith
        _ < (1 + √(C / c)) * δ := mul_lt_mul_of_pos_left h3 (by positivity)
        _ = ε := by rw [hδdef]; field_simp
    obtain ⟨q, hq, rfl⟩ : x ∈ φ '' V' := hUeq ▸ ⟨hx, hxU⟩
    have hq0 := normalEquation_eq_zero hsymm hφ (hV'V hq) hmin
    obtain rfl := huniq y hy.1 q hq hq0
    exact ⟨rfl, hq0⟩
  have hne : S.Nonempty := ⟨p, hpS.1⟩
  have hstrict : ∀ y ∈ W, φ (r y) ∈ S ∧ normalEquation B φ (y, r y) = 0 ∧
      ∀ x ∈ S, x ≠ φ (r y) → B (y - φ (r y)) (y - φ (r y)) < B (y - x) (y - x) := by
    intro y hy
    obtain ⟨x₀, hx₀, hmin⟩ := exists_forall_le_sub hB hS hne y
    obtain ⟨rfl, h0⟩ := key y hy x₀ hx₀ hmin
    refine ⟨hx₀, h0, fun x hx hne => lt_of_le_of_ne (hmin x hx) fun he => hne ?_⟩
    exact (key y hy x hx fun x' hx' => he ▸ hmin x' hx').1
  have heq : ∀ y ∈ W, nearestPoint B S y = φ (r y) := fun y hy =>
    nearestPoint_eq_of_forall_lt (hstrict y hy).1 (hstrict y hy).2.2
  have hW : IsOpen W := hW₁.inter Metric.isOpen_ball
  refine ⟨W, r, hW, ⟨hpW₁, Metric.mem_ball_self hδ⟩, fun y hy => ⟨W, hW, hy, ?_, fun z hz => ?_⟩,
    hr.mono inter_subset_left, hrp, fun y hy => ⟨hrV y hy.1, heq y hy, (hstrict y hy).2.1⟩, horth⟩
  · exact (hφ.contDiffOn.comp (hr.mono inter_subset_left) fun z hz => hrV z hz.1).congr heq
  · rw [heq z hz]
    exact ⟨(hstrict z hz).1, (hstrict z hz).2.2⟩

/-- A closed set with patches at all its points lies in the domain of the nearest point. -/
theorem subset_nearestDomain (hsymm : ∀ v w, B v w = B w v) (hB : ∀ v ≠ 0, 0 < B v v)
    (hS : IsClosed S) (hp : ∀ p ∈ S, ∃ (V : Set G) (φ : G → F),
      IsImmersedPatch S V φ ∧ p ∈ φ '' V) : S ⊆ nearestDomain B S := by
  intro p hpS
  obtain ⟨V, φ, hφ, q, hq, rfl⟩ := hp p hpS
  obtain ⟨W, r, -, hmem, hsub, -⟩ := exists_nearestPoint_eq hsymm hB hS hφ hq
  exact hsub hmem

omit [FiniteDimensional ℝ F] in
/-- A point of the set is its own nearest point. -/
theorem nearestPoint_self (hB : ∀ v ≠ 0, 0 < B v v) {p : F} (hp : p ∈ S) :
    nearestPoint B S p = p :=
  nearestPoint_eq_of_forall_lt hp fun x _ hx => by
    simp only [sub_self, map_zero]
    exact hB _ (sub_ne_zero.2 (Ne.symm hx))

/-- At a point of a patch the derivative of the nearest point is the orthogonal projection onto
the tangent space. -/
theorem fderiv_nearestPoint (hsymm : ∀ v w, B v w = B w v) (hB : ∀ v ≠ 0, 0 < B v v)
    (hS : IsClosed S) {V : Set G} {φ : G → F} (hφ : IsImmersedPatch S V φ) {q : G} (hq : q ∈ V)
    (v : F) :
    (fderiv ℝ (nearestPoint B S) (φ q) v ∈ range (fderiv ℝ φ q)) ∧
      ∀ h, B (fderiv ℝ φ q h) (v - fderiv ℝ (nearestPoint B S) (φ q) v) = 0 := by
  obtain ⟨W, r, hW, hmem, -, hr, hrp, hWr, horth⟩ := exists_nearestPoint_eq hsymm hB hS hφ hq
  have hrd := ((hr.contDiffAt (hW.mem_nhds hmem)).differentiableAt (by simp)).hasFDerivAt
  have hφd : HasFDerivAt φ (fderiv ℝ φ q) (r (φ q)) := by
    rw [hrp]
    exact ((hφ.contDiffOn.contDiffAt (hφ.isOpen.mem_nhds hq)).differentiableAt
      (by simp)).hasFDerivAt
  have hd : fderiv ℝ (nearestPoint B S) (φ q) =
      (fderiv ℝ φ q).comp (fderiv ℝ r (φ q)) :=
    ((hφd.comp (φ q) hrd).congr_of_eventuallyEq
      (eventually_of_mem (hW.mem_nhds hmem) fun y hy => (hWr y hy).2.1)).fderiv
  rw [hd]
  exact ⟨mem_range_self _, fun h => horth v h⟩

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ G] in
/-- On its domain the vector to the nearest point is orthogonal to every patch there. -/
theorem normal_sub_nearestPoint (hsymm : ∀ v w, B v w = B w v) {V : Set G} {φ : G → F}
    (hφ : IsImmersedPatch S V φ) {y : F} (hy : y ∈ nearestDomain B S) {q : G} (hq : q ∈ V)
    (hyq : nearestPoint B S y = φ q) (h : G) :
    B (fderiv ℝ φ q h) (y - nearestPoint B S y) = 0 := by
  have h0 := normalEquation_eq_zero hsymm hφ (y := y) hq fun x hx => by
    rw [← hyq]
    rcases eq_or_ne x (nearestPoint B S y) with rfl | hne
    exacts [le_rfl, (nearestPoint_lt hy hx hne).le]
  rw [hyq]
  exact congrArg (fun L : G →L[ℝ] ℝ => L h) h0
