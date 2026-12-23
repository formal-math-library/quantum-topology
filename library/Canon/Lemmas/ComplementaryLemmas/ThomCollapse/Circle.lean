import Canon.Lemmas.ComplementaryLemmas.ThomCollapse.AdjointThom
import Canon.Lemmas.ComplementaryLemmas.ThomCollapse.BallCollapse
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The collapse of Pontryagin and Thom for the circle

The circle group acts on itself by translation, with one orbit, and the unit circle in the plane is
an embedding of this orbit.  Its tube of radius one is the disc of radius two without its centre.
The adjoint bundle over the orbit is the imaginary line; over the points of the circle, seen as
orbits of the trivial group, it is zero.  So the collapse is a map from the suspension of the
compactified line to that of the circle with a base point added.

## Main results

* `ComplementaryLemmas.leftTranslation`: a group of unitary elements acts on itself.
* `ComplementaryLemmas.CircleCollapse.mem_lieAlgebra_top`: the Lie algebra of the circle group.
* `ComplementaryLemmas.exists_circleCollapse`: the collapse for the unit circle exists.
-/

universe t

open CategoryTheory Unitary Set Topology OnePoint
open scoped unitInterval InnerProductSpace
open PointedTopCat (iteratedSuspension)
open FurtherProofs.ReflectionComparison (cubeSuspend exists_cubeSuspend_eq)
open ComplementaryLemmas.ThomCollapse

noncomputable section

namespace ComplementaryLemmas

/-- A group of unitary elements as a space on which it acts by left multiplication. -/
def leftTranslation {A : Type t} [NormedRing A] [StarRing A] (G : Subgroup (unitary A)) :
    Action TopCat.{t} G where
  V := TopCat.of G
  ρ :=
    { toFun g := TopCat.ofHom ⟨fun x => g * x, ((continuous_const.mul
        continuous_subtype_val : Continuous fun x : G => (g : unitary A) * x).subtype_mk _)⟩
      map_one' := TopCat.ext fun x => one_mul (x : G)
      map_mul' g h := TopCat.ext fun x => mul_assoc g h (x : G) }

namespace CircleCollapse

/-- The underlying complex number of an element of the circle group. -/
def val (x : (⊤ : Subgroup (unitary ℂ))) : ℂ := ((x : unitary ℂ) : ℂ)

theorem isEmbedding_val : IsEmbedding val :=
  IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal

theorem norm_val (x : (⊤ : Subgroup (unitary ℂ))) : ‖val x‖ = 1 :=
  CStarRing.norm_coe_unitary (x : unitary ℂ)

theorem range_val : range val = Metric.sphere 0 1 := by
  ext z
  rw [mem_sphere_zero_iff_norm]
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨x, rfl⟩
    exact norm_val x
  · have hz : z ∈ unitary ℂ := by
      rw [Unitary.mem_iff, mul_comm z, and_self]
      change (starRingEnd ℂ) z * z = 1
      rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, h]
      simp
    exact ⟨⟨⟨z, hz⟩, Subgroup.mem_top _⟩, rfl⟩

instance compactSpace_top : CompactSpace (⊤ : Subgroup (unitary ℂ)) := by
  rw [← isCompact_univ_iff, isEmbedding_val.isCompact_iff, image_univ, range_val]
  exact isCompact_sphere 0 1

/-- The direction of a complex number, which is `1` for the number zero. -/
def dir (z : ℂ) : (⊤ : Subgroup (unitary ℂ)) :=
  Function.invFun val (z / ‖z‖)

theorem val_dir {z : ℂ} (hz : z ≠ 0) : val (dir z) = z / ‖z‖ :=
  Function.invFun_eq (range_val.symm.subset (by
    rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real, norm_norm,
      div_self (norm_ne_zero_iff.2 hz)]))

theorem continuousOn_dir : ContinuousOn dir {0}ᶜ := by
  rw [isEmbedding_val.isInducing.continuousOn_iff]
  have h : ContinuousOn (fun z : ℂ => z / ‖z‖) {0}ᶜ :=
    continuousOn_id.div (by fun_prop) fun z hz => by simpa using hz
  exact h.congr fun z hz => val_dir hz

/-- Polar coordinates on the punctured disc of radius two: the normal vector of length `s` at the
point `x` of the unit circle. -/
def polar (p : (⊤ : Subgroup (unitary ℂ)) × ℝ) : ℂ :=
  (1 + OpenPartialHomeomorph.univUnitBall p.2 : ℝ) * val p.1

theorem univUnitBall_mem (s : ℝ) :
    |(OpenPartialHomeomorph.univUnitBall s : ℝ)| < 1 := by
  have h := (OpenPartialHomeomorph.univUnitBall (E := ℝ)).map_source (mem_univ s)
  exact mem_ball_zero_iff.1 h

theorem norm_polar (p : (⊤ : Subgroup (unitary ℂ)) × ℝ) :
    ‖polar p‖ = 1 + OpenPartialHomeomorph.univUnitBall p.2 := by
  rw [polar, norm_mul, norm_val, mul_one, Complex.norm_real, Real.norm_of_nonneg]
  linarith [(abs_lt.1 (univUnitBall_mem p.2)).1]

theorem continuous_polar : Continuous polar := by
  have h : Continuous fun s : ℝ => (OpenPartialHomeomorph.univUnitBall s : ℝ) :=
    ((OpenPartialHomeomorph.univUnitBall (E := ℝ)).isOpenEmbedding rfl).continuous
  exact (Complex.continuous_ofReal.comp
    (continuous_const.add (h.comp continuous_snd))).mul (isEmbedding_val.continuous.comp
      continuous_fst)

theorem polar_ne_zero (p : (⊤ : Subgroup (unitary ℂ)) × ℝ) : polar p ≠ 0 := by
  rw [← norm_pos_iff, norm_polar]
  linarith [(abs_lt.1 (univUnitBall_mem p.2)).1]

/-- The polar coordinates of a complex number. -/
def ofPolar (z : ℂ) : (⊤ : Subgroup (unitary ℂ)) × ℝ :=
  (dir z, OpenPartialHomeomorph.univUnitBall.symm (‖z‖ - 1))

theorem ofPolar_polar (p : (⊤ : Subgroup (unitary ℂ)) × ℝ) : ofPolar (polar p) = p := by
  refine Prod.ext (isEmbedding_val.injective ?_) ?_
  · have h : ((1 + OpenPartialHomeomorph.univUnitBall p.2 : ℝ) : ℂ) ≠ 0 := fun h =>
      polar_ne_zero p (by rw [polar, h, zero_mul])
    change val (dir (polar p)) = _
    rw [val_dir (polar_ne_zero p), norm_polar, polar, mul_div_cancel_left₀ _ h]
  · change OpenPartialHomeomorph.univUnitBall.symm (‖polar p‖ - 1) = p.2
    rw [norm_polar, add_sub_cancel_left]
    exact OpenPartialHomeomorph.univUnitBall.left_inv (mem_univ _)

theorem polar_ofPolar {z : ℂ} (h0 : z ≠ 0) (h2 : ‖z‖ < 2) : polar (ofPolar z) = z := by
  have h0' : 0 < ‖z‖ := norm_pos_iff.2 h0
  have h : ‖z‖ - 1 ∈ (OpenPartialHomeomorph.univUnitBall (E := ℝ)).target :=
    mem_ball_zero_iff.2 (abs_lt.2 ⟨by linarith, by linarith⟩)
  change ((1 + OpenPartialHomeomorph.univUnitBall
    (OpenPartialHomeomorph.univUnitBall.symm (‖z‖ - 1)) : ℝ) : ℂ) * val (dir z) = z
  rw [OpenPartialHomeomorph.univUnitBall.right_inv h, val_dir h0, add_sub_cancel,
    mul_div_cancel₀ _ (by exact_mod_cast h0'.ne')]

theorem isOpenMap_polar : IsOpenMap polar := by
  intro V hV
  have hD : IsOpen {z : ℂ | z ≠ 0 ∧ ‖z‖ < 2} :=
    isOpen_compl_singleton.inter (isOpen_lt continuous_norm continuous_const)
  have hc : ContinuousOn ofPolar {z : ℂ | z ≠ 0 ∧ ‖z‖ < 2} := by
    refine (continuousOn_dir.mono fun z hz => hz.1).prodMk
      (OpenPartialHomeomorph.univUnitBall.continuousOn_symm.comp (by fun_prop) fun z hz => ?_)
    have h0 := norm_pos_iff.2 hz.1
    exact mem_ball_zero_iff.2 (abs_lt.2 ⟨by linarith, by linarith [hz.2]⟩)
  convert hc.isOpen_inter_preimage hD hV using 1
  ext z
  constructor
  · rintro ⟨p, hp, rfl⟩
    refine ⟨⟨polar_ne_zero p, ?_⟩, ?_⟩
    · rw [norm_polar]
      linarith [(abs_lt.1 (univUnitBall_mem p.2)).2]
    · rwa [mem_preimage, ofPolar_polar]
  · rintro ⟨⟨h0, h2⟩, h⟩
    exact ⟨ofPolar z, h, polar_ofPolar h0 h2⟩

/-- The Lie algebra of the circle group is the imaginary line. -/
theorem mem_lieAlgebra_top {X : ℂ} :
    X ∈ lieAlgebra (⊤ : Subgroup (unitary ℂ)) ↔ X.re = 0 := by
  constructor
  · rintro ⟨γ, h0, hγ⟩
    have h1 := HasDerivAt.norm_sq hγ
    have h2 : (fun t => ‖((γ t : unitary ℂ) : ℂ)‖ ^ 2) = fun _ => 1 := funext fun t => by
      rw [CStarRing.norm_coe_unitary, one_pow]
    rw [h2, h0] at h1
    have h3 := h1.unique (hasDerivAt_const (0 : ℝ) (1 : ℝ))
    simpa [Complex.inner] using h3
  · intro hX
    have hn : ∀ t : ℝ, ‖Complex.exp (t * X)‖ = 1 := fun t => by
      rw [Complex.norm_exp, Complex.re_ofReal_mul, hX, mul_zero, Real.exp_zero]
    have hv : ∀ t : ℝ, val (dir (Complex.exp (t * X))) = Complex.exp (t * X) := fun t => by
      rw [val_dir (Complex.exp_ne_zero _), hn t, Complex.ofReal_one, div_one]
    refine ⟨fun t => dir (Complex.exp (t * X)), isEmbedding_val.injective ?_, ?_⟩
    · rw [hv]
      simp [val]
    · change HasDerivAt (fun t : ℝ => val (dir (Complex.exp (t * X)))) X 0
      rw [funext hv]
      have h : HasDerivAt (fun t : ℝ => (t : ℂ) * X) X 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const X
      simpa using h.cexp

/-- The Lie algebra of the trivial group is zero. -/
theorem eq_zero_of_mem_lieAlgebra_bot {X : ℂ}
    (h : X ∈ lieAlgebra (⊥ : Subgroup (unitary ℂ))) : X = 0 := by
  obtain ⟨γ, -, hγ⟩ := h
  have h1 : (fun t => ((γ t : unitary ℂ) : ℂ)) = fun _ => 1 := funext fun t => by
    rw [Subgroup.mem_bot.1 (γ t).2]
    rfl
  rw [h1] at hγ
  exact hγ.unique (hasDerivAt_const _ _)

theorem adjointRep_top (g : (⊤ : Subgroup (unitary ℂ)))
    (X : lieAlgebra (⊤ : Subgroup (unitary ℂ))) : adjointRep ⊤ g X = X := by
  refine Subtype.ext ?_
  change ((g : unitary ℂ) : ℂ) * ((X : ℂ) * star ((g : unitary ℂ) : ℂ)) = X
  rw [mul_left_comm, Unitary.mul_star_self_of_mem (g : unitary ℂ).2, mul_one]

/-- The coordinate on the Thom space of the adjoint bundle over the point. -/
def coord : (adjointThom ⊤ (leftTranslation (⊤ : Subgroup (unitary ℂ)))).right →
    OnePoint (lieAlgebra (⊤ : Subgroup (unitary ℂ))) :=
  Quot.lift (Sum.elim Prod.snd fun _ => ∞) (by
    rintro _ _ (⟨g, x, X⟩ | x)
    · exact congrArg OnePoint.some (adjointRep_top g X).symm
    · rfl)

theorem continuous_coord : Continuous coord :=
  continuous_quot_lift _ (continuous_snd.sumElim continuous_const)

theorem adjointThomMk_eq (x y : (leftTranslation (⊤ : Subgroup (unitary ℂ))).V)
    (X : lieAlgebra (⊤ : Subgroup (unitary ℂ))) : adjointThomMk ⊤ x X = adjointThomMk ⊤ y X :=
  adjointThomMk_eq_iff.2 ⟨(show (⊤ : Subgroup (unitary ℂ)) from y) *
    (show (⊤ : Subgroup (unitary ℂ)) from x)⁻¹,
    inv_mul_cancel_right (show (⊤ : Subgroup (unitary ℂ)) from y) _, adjointRep_top _ X⟩

theorem injective_coord : Function.Injective coord := by
  intro p q h
  rcases adjointThom_eq_pt_or p with rfl | ⟨x, X, rfl⟩ <;>
    rcases adjointThom_eq_pt_or q with rfl | ⟨y, Y, rfl⟩
  · rfl
  · exact (OnePoint.infty_ne_coe Y h).elim
  · exact (OnePoint.coe_ne_infty X h).elim
  · have hXY : X = Y := OnePoint.coe_injective h
    rw [hXY]
    exact adjointThomMk_eq x y Y

instance t2Space_adjointThom :
    T2Space (adjointThom ⊤ (leftTranslation (⊤ : Subgroup (unitary ℂ)))).right :=
  .of_injective_continuous injective_coord continuous_coord

theorem isOpenMap_adjointThomMk (x : (leftTranslation (⊤ : Subgroup (unitary ℂ))).V) :
    IsOpenMap fun X : lieAlgebra (⊤ : Subgroup (unitary ℂ)) => adjointThomMk ⊤ x X := by
  intro V hV
  convert (OnePoint.isOpen_image_coe.2 hV).preimage continuous_coord using 1
  ext q
  constructor
  · rintro ⟨X, hX, rfl⟩
    exact ⟨X, hX, rfl⟩
  · rintro ⟨X, hX, h⟩
    exact ⟨X, hX, injective_coord h⟩

/-- The plane as a Euclidean space. -/
def plane : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr

/-- The circle group acting on itself, as a space with an action of the trivial group. -/
abbrev circleSpace : Action TopCat.{0} (⊥ : Subgroup (unitary ℂ)) :=
  (Action.res TopCat.{0} (Subgroup.inclusion (bot_le : (⊥ : Subgroup (unitary ℂ)) ≤ ⊤))).obj
    (leftTranslation ⊤)

theorem norm_le_norm_add {X : ℂ} (hX : X.re = 0) (s : ℝ) (x : (⊤ : Subgroup (unitary ℂ))) :
    |s| ≤ ‖plane ((X + s) * val x)‖ ∧ ‖X‖ ≤ ‖plane ((X + s) * val x)‖ := by
  rw [plane.norm_map, norm_mul, norm_val, mul_one]
  constructor
  · have h := Complex.abs_re_le_norm (X + s)
    rwa [Complex.add_re, hX, zero_add, Complex.ofReal_re] at h
  · have h := Complex.abs_im_le_norm (X + s)
    rw [Complex.add_im, Complex.ofReal_im, add_zero] at h
    have h' : X = X.im * Complex.I := Complex.ext (by simp [hX]) (by simp)
    have h'' : ‖X‖ = |X.im| := by
      conv_lhs => rw [h', norm_mul, Complex.norm_I, mul_one, Complex.norm_real]
      rfl
    rwa [h'']

/-- A point of the circle with a normal vector and a tangent vector. -/
abbrev Tube : Type :=
  ((⊤ : Subgroup (unitary ℂ)) × ℝ) × lieAlgebra (⊤ : Subgroup (unitary ℂ))

/-- **The collapse map.**  It exists, as the normal vectors and the tangent vectors of the circle
together tend to infinity exactly if their sum does. -/
theorem exists_map : ∃ m : (iteratedSuspension 2).obj (adjointThom ⊤ (leftTranslation ⊤)) ⟶
      (iteratedSuspension 2).obj (adjointThom ⊥ circleSpace),
    (∀ (x : (⊤ : Subgroup (unitary ℂ))) (X : lieAlgebra (⊤ : Subgroup (unitary ℂ))) (s : ℝ),
      m.right.hom (suspPoint (adjointThomMk ⊤ (P := leftTranslation ⊤) x X)
        (plane (polar (x, s)))) =
          suspPoint (adjointThomMk ⊥ (P := circleSpace) x 0)
            (plane (((X : ℂ) + s) * val x))) ∧
    ∀ (x : (⊤ : Subgroup (unitary ℂ))) (X : lieAlgebra (⊤ : Subgroup (unitary ℂ))) (z : ℂ),
      (∀ p, polar p ≠ z) →
        m.right.hom (suspPoint (adjointThomMk ⊤ (P := leftTranslation ⊤) x X) (plane z)) =
          PointedTopCat.pt _ := by
  let line : lieAlgebra (⊤ : Subgroup (unitary ℂ)) → (adjointThom ⊤ (leftTranslation ⊤)).right :=
    fun X => adjointThomMk ⊤ (P := leftTranslation ⊤) (1 : (⊤ : Subgroup (unitary ℂ))) X
  let ρ : (⊤ : Subgroup (unitary ℂ)) → (adjointThom ⊥ circleSpace).right :=
    fun x => adjointThomMk ⊥ (P := circleSpace) x 0
  let Ψ : Tube → (Fin 2 → I) × (adjointThom ⊤ (leftTranslation ⊤)).right := fun w =>
    (toCube (plane (polar w.1)), line w.2)
  let F : Tube → ((iteratedSuspension 2).obj (adjointThom ⊥ circleSpace)).right := fun w =>
    cubeSuspend _ 2 (toCube (plane (((w.2 : ℂ) + w.1.2) * val w.1.1)), ρ w.1.1)
  have hρ : Continuous ρ := by
    have h : Continuous fun x : circleSpace.V =>
        ((x, ((0 : lieAlgebra (⊥ : Subgroup (unitary ℂ))) : OnePoint _)) :
          circleSpace.V × OnePoint (lieAlgebra (⊥ : Subgroup (unitary ℂ)))) := by fun_prop
    exact continuous_quot_mk.comp (continuous_inl.comp h)
  have hline : Continuous line := by
    have h : Continuous fun X : lieAlgebra (⊤ : Subgroup (unitary ℂ)) =>
        (((1 : (⊤ : Subgroup (unitary ℂ))), (X : OnePoint _)) :
          (leftTranslation (⊤ : Subgroup (unitary ℂ))).V ×
            OnePoint (lieAlgebra (⊤ : Subgroup (unitary ℂ)))) :=
      continuous_const.prodMk OnePoint.continuous_coe
    exact continuous_quot_mk.comp (continuous_inl.comp h)
  have hval : Continuous val := isEmbedding_val.continuous
  have hF : Continuous F := by
    have h : Continuous fun w : Tube => ((w.2 : ℂ) + w.1.2) * val w.1.1 := by fun_prop
    have h' : Continuous fun w : Tube => w.1.1 := continuous_fst.comp continuous_fst
    exact (cubeSuspend _ 2).continuous.comp ((continuous_toCube.comp
      (plane.continuous.comp h)).prodMk (hρ.comp h'))
  have hΨ : Continuous Ψ := (continuous_toCube.comp (plane.continuous.comp
    (continuous_polar.comp continuous_fst))).prodMk (hline.comp continuous_snd)
  have hΨo : IsOpenMap Ψ := ((isOpenEmbedding_toCube.isOpenMap.comp
    plane.toHomeomorph.isOpenMap).comp isOpenMap_polar).prodMap (isOpenMap_adjointThomMk _)
  have hΨi : Function.Injective Ψ := by
    rintro ⟨p, X⟩ ⟨p', X'⟩ h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    have h3 : polar p = polar p' := plane.injective (injective_toCube h1)
    refine Prod.ext ?_ (OnePoint.coe_injective (congrArg coord h2))
    rw [← ofPolar_polar p, h3, ofPolar_polar]
  let M : (Fin 2 → I) × (adjointThom ⊤ (leftTranslation ⊤)).right →
    ((iteratedSuspension 2).obj (adjointThom ⊥ circleSpace)).right :=
      Function.extend Ψ F fun _ => PointedTopCat.pt _
  have hMΨ : ∀ w, M (Ψ w) = F w := hΨi.extend_apply _ _
  have hM0 : ∀ p ∉ range Ψ, M p = PointedTopCat.pt _ := fun p hp =>
    Function.extend_apply' _ _ _ fun ⟨a, ha⟩ => hp ⟨a, ha⟩
  have hM : Continuous M := by
    refine continuous_of_infinity hρ (U := range Ψ) ?_ hM0 fun R => ?_
    · rintro _ ⟨w, rfl⟩
      have h : Filter.Tendsto (M ∘ Ψ) (𝓝 w) (𝓝 (M (Ψ w))) := by
        rw [hMΨ w, show M ∘ Ψ = F from funext hMΨ]
        exact hF.continuousAt
      exact (Filter.tendsto_map'_iff.2 h).mono_left (hΨo.nhds_le w)
    · refine ⟨Ψ '' ((univ ×ˢ Metric.closedBall 0 R) ×ˢ Metric.closedBall 0 R),
        image_subset_range _ _, (((isCompact_univ.prod (isCompact_closedBall 0 R)).prod
          (isCompact_closedBall 0 R)).image hΨ).isClosed, ?_⟩
      rintro _ ⟨w, rfl⟩ hw
      refine ⟨_, w.1.1, ?_, hMΨ w⟩
      by_contra hR
      obtain ⟨h1, h2⟩ := norm_le_norm_add (mem_lieAlgebra_top.1 w.2.2) w.1.2 w.1.1
      exact hw ⟨w, ⟨⟨mem_univ _, mem_closedBall_zero_iff.2 (h1.trans (not_lt.1 hR))⟩,
        mem_closedBall_zero_iff.2 (h2.trans (not_lt.1 hR))⟩, rfl⟩
  obtain ⟨m, hm⟩ := exists_cubeSuspend_eq 2 ⟨M, hM⟩ fun s q h => hM0 _ <| by
    rintro ⟨w, hw⟩
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hw
    rcases h with h | h
    · exact toCube_notMem_boundary _ ((show toCube _ = s from h1) ▸ h)
    · exact adjointThomMk_ne_pt _ w.2 ((show line w.2 = q from h2).trans h)
  have hpoint : ∀ (x : (⊤ : Subgroup (unitary ℂ))) X z, m.right.hom (suspPoint
      (adjointThomMk ⊤ (P := leftTranslation ⊤) x X) (plane z)) = M (toCube (plane z), line X) :=
    fun x X z => (hm _ _).trans (congrArg (fun q => M (toCube (plane z), q))
      (adjointThomMk_eq x (1 : (⊤ : Subgroup (unitary ℂ))) X))
  refine ⟨m, fun x X s => (hpoint x X _).trans (hMΨ ((x, s), X)), fun x X z hz =>
    (hpoint x X z).trans (hM0 _ ?_)⟩
  rintro ⟨w, hw⟩
  exact hz w.1 (plane.injective (injective_toCube (Prod.ext_iff.1 hw).1))

/-- The normal vector of length `s` in the coordinates of the tube. -/
theorem univBall_plane (x : (⊤ : Subgroup (unitary ℂ))) (s : ℝ) :
    OpenPartialHomeomorph.univBall (plane (val x)) 1 (plane (s * val x)) =
      plane (polar (x, s)) := by
  have h : ‖(s : ℂ) * val x‖ = ‖s‖ := by rw [norm_mul, norm_val, mul_one, Complex.norm_real]
  rw [univBall_apply _ one_pos, one_smul, OpenPartialHomeomorph.univUnitBall_apply, polar,
    OpenPartialHomeomorph.univUnitBall_apply, plane.norm_map, h, ← map_smul, ← map_add]
  congr 1
  simp only [Complex.real_smul, smul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul,
    Complex.ofReal_one]
  ring

/-- The normal vectors of the circle are the multiples of the radius. -/
theorem inner_eq_zero_iff (x : (⊤ : Subgroup (unitary ℂ))) (y : EuclideanSpace ℝ (Fin 2)) :
    (∀ Y : lieAlgebra (⊤ : Subgroup (unitary ℂ)), ⟪plane (Y * val x), y⟫_ℝ = 0) ↔
      ∃ s : ℝ, y = plane (s * val x) := by
  have hx : (starRingEnd ℂ) (val x) * val x = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, norm_val]
    simp
  constructor
  · intro h
    obtain ⟨w, rfl⟩ := plane.surjective y
    have h1 := h ⟨Complex.I, mem_lieAlgebra_top.2 Complex.I_re⟩
    rw [plane.inner_map_map, Complex.inner] at h1
    have h2 : ((starRingEnd ℂ) (val x) * w).im = 0 := by
      rw [← h1]
      simp only [Complex.mul_im, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.I_re,
        Complex.I_im]
      ring
    refine ⟨((starRingEnd ℂ) (val x) * w).re, congrArg plane ?_⟩
    have h3 : ((((starRingEnd ℂ) (val x) * w).re : ℝ) : ℂ) = (starRingEnd ℂ) (val x) * w :=
      Complex.ext rfl (by rw [h2, Complex.ofReal_im])
    rw [h3, mul_right_comm, hx, one_mul]
  · rintro ⟨s, rfl⟩ Y
    have hY := mem_lieAlgebra_top.1 Y.2
    rw [plane.inner_map_map, Complex.inner, map_mul, mul_mul_mul_comm, mul_comm (val x), hx,
      mul_one, Complex.re_ofReal_mul, Complex.conj_re, hY, mul_zero]

end CircleCollapse

open CircleCollapse

/-- **The collapse for the circle.**  The circle group acts on itself, and the circle is embedded in
the plane as the unit circle; its tube of radius one is the disc of radius two without its centre.
The collapse of Pontryagin and Thom exists for this embedding. -/
theorem exists_circleCollapse : ∃ c : AdjointCollapse (bot_le : (⊥ : Subgroup (unitary ℂ)) ≤ ⊤)
    (leftTranslation ⊤) 2, c.radius = 1 ∧ ∀ x : (⊤ : Subgroup (unitary ℂ)),
      c.emb x = WithLp.toLp 2 ![((x : unitary ℂ) : ℂ).re, ((x : unitary ℂ) : ℂ).im] := by
  obtain ⟨m, hm, hm'⟩ := exists_map
  refine ⟨
    { emb := ⟨fun x => plane (val x), plane.continuous.comp isEmbedding_val.continuous⟩
      emb_smul k x := ?_
      deriv x := plane.toLinearEquiv.toLinearMap ∘ₗ LinearMap.mulRight ℝ (val x) ∘ₗ
        (lieAlgebra (⊤ : Subgroup (unitary ℂ))).subtype
      hasDerivAt x γ X h0 hγ := ?_
      retract := 0
      retract_of_mem X h := Subtype.ext (eq_zero_of_mem_lieAlgebra_bot h).symm
      retract_adjointRep k X := (map_zero (adjointRep ⊥ k)).symm
      radius := 1
      radius_pos := one_pos
      map := m
      map_tube x X y hy := ?_
      map_outside x X z hz := ?_ }, rfl, fun x => ?_⟩
  · obtain rfl : k = 1 := Subsingleton.elim _ _
    rw [map_one, map_one]
    rfl
  · exact (plane.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (hγ.mul_const (val x)) :)
  · obtain ⟨s, rfl⟩ := (inner_eq_zero_iff x y).1 hy
    refine (congrArg (fun z => m.right.hom (suspPoint (adjointThomMk ⊤ x X) z))
      (univBall_plane x s)).trans ((hm x X s).trans ?_)
    rw [add_mul, map_add]
    rfl
  · obtain ⟨w, rfl⟩ := plane.surjective z
    refine hm' x X w fun p hp => ?_
    have hx : ((leftTranslation (⊤ : Subgroup (unitary ℂ))).ρ
        (p.1 * (show (⊤ : Subgroup (unitary ℂ)) from x)⁻¹)).hom x = p.1 :=
      inv_mul_cancel_right p.1 _
    refine hz (p.1 * (show (⊤ : Subgroup (unitary ℂ)) from x)⁻¹) (plane (p.2 * val p.1)) ?_ ?_
    · rw [hx]
      exact (inner_eq_zero_iff p.1 _).2 ⟨p.2, rfl⟩
    · rw [hx]
      exact (univBall_plane p.1 p.2).trans (congrArg plane hp)
  · exact congrArg (WithLp.toLp 2) (Complex.orthonormalBasisOneI_repr_apply _)

end ComplementaryLemmas
