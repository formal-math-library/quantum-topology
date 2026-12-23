/-
Carrying the nearer disc of a pair once round a puncture.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Puncture.Axial

/-!
# Rotations of separated pairs of discs

A pair of discs beside a puncture is separated when both lie in the coordinates of the embedded
disc and each point of the second is nearer to the puncture than each of the first.  The second
disc can then be carried round the puncture without turning it.  The loops so obtained at two
separated pairs are conjugate by every isotopy through axial pairs between them.

## Main definitions

* `FactorizationHomology.Bridge.Puncture.IsSeparated`: separated pairs.
* `FactorizationHomology.Bridge.Puncture.turn`: the second disc carried by an angle round the
  puncture.
* `FactorizationHomology.Bridge.Puncture.turnLoop`: carried once round anticlockwise.

## Main results

* `FactorizationHomology.Bridge.Puncture.turnLoop_conj`.
-/

open Set Metric Topology CategoryTheory
open Canon (SurfaceOrientation DiscEmbeddings DiscConfiguration PlaneDisc planeDiscCentre
  discToPlane IsPlaneOrientationPreservingAt)
open scoped unitInterval

noncomputable section

namespace FactorizationHomology.Bridge.Puncture

universe u

variable {S : Type u} [TopologicalSpace S] [T2Space S] {o : SurfaceOrientation S}
  (d : DiscEmbeddings o 1)

/-- Both discs lie in the coordinates, the second nearer to the puncture than the first. -/
def IsSeparated (e : DiscEmbeddings (punctured d) 2) : Prop :=
  ∀ z w, (e.1 (0, z) : S) ∈ d.coord.source ∧ (e.1 (1, w) : S) ∈ d.coord.source ∧
    ‖d.coord (e.1 (1, w))‖ < ‖d.coord (e.1 (0, z))‖

theorem IsSeparated.mem_source {e : DiscEmbeddings (punctured d) 2} (he : IsSeparated d e)
    (i : Fin 2) (z : PlaneDisc) : (e.1 (i, z) : S) ∈ d.coord.source :=
  i.cases (he z z).1 fun j => by obtain rfl := Fin.eq_zero j; exact (he z z).2.1

theorem IsSeparated.shrink {e : DiscEmbeddings (punctured d) 2} (he : IsSeparated d e) {ρ : ℝ}
    (hρ : ρ ∈ Ioc (0 : ℝ) 1) : IsSeparated d ((DiscConfiguration.shrink 2 ρ hρ).precomp e) :=
  fun z w => by
    simp only [DiscConfiguration.precomp_apply]
    exact he _ _

/-- A disc of a family read in the coordinates. -/
def coordDisc {r : ℕ} (e : DiscEmbeddings (punctured d) r) (i : Fin r) : ℂ → ℂ :=
  discToPlane fun w => d.coord (e.1 (i, w))

theorem coordDisc_coe {r : ℕ} (e : DiscEmbeddings (punctured d) r) (i : Fin r) (z : PlaneDisc) :
    coordDisc d e i z = d.coord (e.1 (i, z)) :=
  Canon.discToPlane_coe _ z

section

variable {d} {e : DiscEmbeddings (punctured d) 2} (he : IsSeparated d e) (i : Fin 2)
include he

theorem continuousOn_coordDisc : ContinuousOn (coordDisc d e i) (ball (0 : ℂ) 1) := by
  refine continuousOn_iff_continuous_domRestrict.2 ((d.coord.continuousOn.comp_continuous
    (continuous_subtype_val.comp (e.1.continuous.comp (Continuous.prodMk_right i)))
    (he.mem_source d i)).congr fun z => (coordDisc_coe d e i z).symm)

theorem isPlaneOrientationPreservingAt_coordDisc {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    IsPlaneOrientationPreservingAt (coordDisc d e i) z := by
  let h : ℂ → S := fun v =>
    ((discToPlane (fun w => e.1 (i, w)) v : ({d.centrePoint}ᶜ : Set S)) : S)
  have hh : o.IsPositiveAt h z := SurfaceOrientation.isPositiveAt_coe (e.2.2 i z hz)
  have hv : h z = (e.1 (i, ⟨z, hz⟩) : S) := by simp only [h, discToPlane, dif_pos hz]
  have hs : h z ∈ d.coord.source := hv ▸ he.mem_source d i _
  refine (SurfaceOrientation.isPlaneOrientationPreservingAt_chart_comp
    (d.isPositiveAt_coord_symm (d.coord_mem_ball hs)) hh hs).congr
      ((isOpen_ball.eventually_mem hz).mono fun v hv => ?_)
  simp only [h, coordDisc, Function.comp_apply, discToPlane, dif_pos hv]

end

/-- The coordinates of the pair with the second disc carried by a factor of absolute value one. -/
def turnMap (e : DiscEmbeddings (punctured d) 2) (ζ : Circle) (i : Fin 2) : ℂ → ℂ :=
  Fin.cases (coordDisc d e 0) (fun _ z => (ζ : ℂ) * coordDisc d e 1 ((ζ⁻¹ : Circle) * z)) i

/-- Multiplication by a factor of absolute value one, on the disc. -/
def turnDisc (ζ : Circle) (z : PlaneDisc) : PlaneDisc :=
  ⟨(ζ : ℂ) * z, mem_ball_zero_iff.2 (by rw [norm_mul, Circle.norm_coe, one_mul]
                                        exact mem_ball_zero_iff.1 z.2)⟩

theorem turnMap_zero (e : DiscEmbeddings (punctured d) 2) (ζ : Circle) (z : PlaneDisc) :
    turnMap d e ζ 0 z = d.coord (e.1 (0, z)) :=
  coordDisc_coe d e 0 z

theorem turnMap_one (e : DiscEmbeddings (punctured d) 2) (ζ : Circle) (z : PlaneDisc) :
    turnMap d e ζ 1 z = (ζ : ℂ) * d.coord (e.1 (1, turnDisc ζ⁻¹ z)) :=
  congrArg ((ζ : ℂ) * ·) (coordDisc_coe d e 1 (turnDisc ζ⁻¹ z))

section

variable {d} {e : DiscEmbeddings (punctured d) 2} (he : IsSeparated d e) (ζ : Circle)
include he

theorem turnMap_mem (i : Fin 2) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    turnMap d e ζ i z ∈ ball (0 : ℂ) 1 ∧ turnMap d e ζ i z ≠ 0 := by
  lift z to PlaneDisc using hz
  have key : ∀ j v, d.coord (e.1 (j, v)) ∈ ball (0 : ℂ) 1 ∧ d.coord (e.1 (j, v)) ≠ 0 := fun j v =>
    ⟨d.coord_mem_ball (he.mem_source d j v), d.coord_ne_zero (he.mem_source d j v) (e.1 (j, v)).2⟩
  induction i using Fin.cases with
  | zero => rw [turnMap_zero]; exact key 0 z
  | succ j =>
    obtain rfl := Fin.eq_zero j
    rw [show Fin.succ (0 : Fin 1) = (1 : Fin 2) from rfl, turnMap_one, mem_ball_zero_iff, norm_mul,
      Circle.norm_coe, one_mul]
    exact ⟨mem_ball_zero_iff.1 (key 1 _).1, mul_ne_zero ζ.coe_ne_zero (key 1 _).2⟩

theorem turnMap_injective (i j : Fin 2) {z w : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    (hw : w ∈ ball (0 : ℂ) 1) (h : turnMap d e ζ i z = turnMap d e ζ j w) : i = j ∧ z = w := by
  lift z to PlaneDisc using hz
  lift w to PlaneDisc using hw
  have inj : ∀ {k : Fin 2} {v v' : PlaneDisc}, d.coord (e.1 (k, v)) = d.coord (e.1 (k, v')) →
      v = v' := fun {k v v'} hk => congrArg Prod.snd (e.2.1.injective
    (Subtype.ext (d.coord.injOn (he.mem_source d k v) (he.mem_source d k v') hk)))
  have cross : ∀ v v' : PlaneDisc, turnMap d e ζ 0 v ≠ turnMap d e ζ 1 v' := fun v v' hvv => by
    rw [turnMap_zero, turnMap_one] at hvv
    refine (he v (turnDisc ζ⁻¹ v')).2.2.ne' ?_
    rw [hvv, norm_mul, Circle.norm_coe, one_mul]
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  all_goals obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
  · rw [turnMap_zero, turnMap_zero] at h
    exact ⟨rfl, congrArg Subtype.val (inj h)⟩
  · exact absurd h (cross z w)
  · exact absurd h.symm (cross w z)
  · rw [turnMap_one, turnMap_one] at h
    have := congrArg Subtype.val (inj (mul_left_cancel₀ ζ.coe_ne_zero h))
    exact ⟨rfl, mul_left_cancel₀ (ζ⁻¹ : Circle).coe_ne_zero this⟩

theorem continuousOn_turnMap (i : Fin 2) :
    ContinuousOn (turnMap d e ζ i) (ball (0 : ℂ) 1) := by
  refine i.cases (continuousOn_coordDisc he 0) fun _ => continuousOn_const.mul
    ((continuousOn_coordDisc he 1).comp (continuous_const.mul continuous_id).continuousOn
      fun z hz => (turnDisc ζ⁻¹ ⟨z, hz⟩).2)

theorem isPlaneOrientationPreservingAt_turnMap (i : Fin 2) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    IsPlaneOrientationPreservingAt (turnMap d e ζ i) z := by
  induction i using Fin.cases with
  | zero => exact isPlaneOrientationPreservingAt_coordDisc he 0 hz
  | succ j =>
    have aff : ∀ (c : Circle) (p : ℂ), IsPlaneOrientationPreservingAt (fun v => (c : ℂ) * v) p :=
      fun c p => (Canon.isPlaneOrientationPreservingAt_affine c.coe_ne_zero 0 p).congr
        (Filter.Eventually.of_forall fun v => add_zero _)
    have hm : ((ζ⁻¹ : Circle) : ℂ) * z ∈ ball (0 : ℂ) 1 := (turnDisc ζ⁻¹ ⟨z, hz⟩).2
    have hm' : ball (0 : ℂ) 1 ∈ 𝓝 (((ζ⁻¹ : Circle) : ℂ) * z) := isOpen_ball.mem_nhds hm
    have hg : IsPlaneOrientationPreservingAt
        (coordDisc d e 1 ∘ fun v => ((ζ⁻¹ : Circle) : ℂ) * v) z :=
      ((SurfaceOrientation.isPositiveAt_plane ((continuousOn_coordDisc he 1).continuousAt hm')
        (isPlaneOrientationPreservingAt_coordDisc he 1 hm)).comp (aff _ z)
          (by fun_prop) hm' (continuousOn_coordDisc he 1)
          fun v hv v' hv' h => by
            have h' : d.coord (e.1 (1, ⟨v, hv⟩)) = d.coord (e.1 (1, ⟨v', hv'⟩)) := by
              rw [← coordDisc_coe d e 1, ← coordDisc_coe d e 1]
              exact h
            exact congrArg (fun q : Fin 2 × PlaneDisc => (q.2 : ℂ)) (e.2.1.injective
              (Subtype.ext
                (d.coord.injOn (he.mem_source d 1 _) (he.mem_source d 1 _) h')))).preserves
    exact ((SurfaceOrientation.isPositiveAt_plane (continuous_const.mul continuous_id).continuousAt
      (aff ζ _)).comp hg
        (((continuousOn_coordDisc he 1).continuousAt hm').comp_of_eq (by fun_prop) rfl)
        Filter.univ_mem (continuous_const.mul continuous_id).continuousOn
        (mul_right_injective₀ ζ.coe_ne_zero).injOn).preserves

end

/-- The second disc of a separated pair carried round the puncture, not turned. -/
def turn (e : DiscEmbeddings (punctured d) 2) (he : IsSeparated d e) (ζ : Circle) :
    DiscEmbeddings (punctured d) 2 :=
  d.planeDiscs (turnMap d e ζ) (continuousOn_turnMap he ζ) (fun i _ hz => turnMap_mem he ζ i hz)
    (fun i j _ hz _ hw h => turnMap_injective he ζ i j hz hw h)
    fun i _ hz => isPlaneOrientationPreservingAt_turnMap he ζ i hz

theorem turn_apply (e : DiscEmbeddings (punctured d) 2) (he : IsSeparated d e) (ζ : Circle)
    (i : Fin 2) (z : PlaneDisc) :
    ((turn d e he ζ).1 (i, z) : S) = d.coord.symm (turnMap d e ζ i z) :=
  rfl

theorem turn_one (e : DiscEmbeddings (punctured d) 2) (he : IsSeparated d e) :
    turn d e he 1 = e :=
  DiscEmbeddings.ext fun i z => Subtype.ext (by
    have hz : turnMap d e 1 i z = d.coord (e.1 (i, z)) := by
      obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · exact turnMap_zero d e 1 z
      · rw [turnMap_one, inv_one, Circle.coe_one, one_mul]
        simp [turnDisc]
    rw [turn_apply, hz]
    exact d.coord.left_inv (he.mem_source d i z))

theorem continuous_turn {X : Type*} [TopologicalSpace X] {f : X → DiscEmbeddings (punctured d) 2}
    (hf : Continuous f) (he : ∀ x, IsSeparated d (f x)) {ζ : X → Circle} (hζ : Continuous ζ) :
    Continuous fun x => turn d (f x) (he x) (ζ x) := by
  have hev : ∀ (j : Fin 2) (u : X × PlaneDisc → PlaneDisc), Continuous u →
      Continuous fun q : X × PlaneDisc => d.coord ((f q.1).1 (j, u q) : S) := fun j u hu =>
    d.coord.continuousOn.comp_continuous (continuous_subtype_val.comp
      (Canon.DiscEmbeddings.continuous_eval_disc (hf.comp continuous_fst)
        (continuous_const.prodMk hu))) fun q => (he q.1).mem_source d j _
  have hmap : ∀ i, Continuous fun q : X × PlaneDisc => turnMap d (f q.1) (ζ q.1) i q.2 := ?_
  · exact Canon.DiscEmbeddings.continuous_of_discs fun i => continuous_induced_rng.2
      ((d.continuousOn_coord_symm.comp_continuous (hmap i)
        fun q => (turnMap_mem (he q.1) (ζ q.1) i q.2.2).1).congr
          fun q => (turn_apply d (f q.1) (he q.1) (ζ q.1) i q.2).symm)
  intro i
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · exact (hev 0 _ continuous_snd).congr fun q => (turnMap_zero d (f q.1) (ζ q.1) q.2).symm
  · refine (((continuous_subtype_val.comp (hζ.comp continuous_fst)).mul
      (hev 1 (fun q => turnDisc (ζ q.1)⁻¹ q.2) ?_))).congr
        fun q => (turnMap_one d (f q.1) (ζ q.1) q.2).symm
    exact Continuous.subtype_mk ((continuous_subtype_val.comp (hζ.comp continuous_fst).inv).mul
      (continuous_subtype_val.comp continuous_snd)) _

/-- The factor reached at a time of the anticlockwise loop. -/
def loopFactor (t : I) : Circle :=
  Circle.exp (2 * Real.pi * (t : ℝ))

theorem continuous_loopFactor : Continuous loopFactor := by
  unfold loopFactor
  fun_prop

/-- The loop carrying the second disc once anticlockwise round the puncture. -/
def turnLoop (e : DiscEmbeddings (punctured d) 2) (he : IsSeparated d e) : Path e e where
  toFun t := turn d e he (loopFactor t)
  continuous_toFun := continuous_turn d continuous_const (fun _ => he) continuous_loopFactor
  source' := by simp [loopFactor, turn_one]
  target' := by simp [loopFactor, turn_one]

/-- Turn loops along an isotopy through separated pairs. -/
theorem turnLoop_square {a b : DiscEmbeddings (punctured d) 2} (p : Path a b)
    (hp : ∀ t, IsSeparated d (p t)) :
    ((turnLoop d a (by simpa using hp 0)).trans p).Homotopic
      (p.trans (turnLoop d b (by simpa using hp 1))) := by
  refine homotopic_square
    ⟨fun q : I × I => turn d (p q.1) (hp q.1) (loopFactor q.2),
      continuous_turn d (p.continuous.comp continuous_fst) (fun _ => hp _)
        (continuous_loopFactor.comp continuous_snd)⟩ _ _ _ _
    (fun s => ?_) (fun t => ?_) (fun t => ?_) fun s => ?_
  · simp [turnLoop]
  · simp [loopFactor, turn_one]
  · simp [loopFactor, turn_one]
  · simp [turnLoop]

/-- The centres of an axial pair are apart from strictly different distances. -/
theorem IsAxial.norm_centres_lt {e : DiscEmbeddings (punctured d) 2} (he : IsAxial d e) :
    (e.centres 0 : S) ∈ d.coord.source ∧ (e.centres 1 : S) ∈ d.coord.source ∧
      ‖d.coord (e.centres 1)‖ < ‖d.coord (e.centres 0)‖ := by
  obtain ⟨hs, hi, hr⟩ := (he.1 0 planeDiscCentre (by simp [planeDiscCentre])
    (by simp [planeDiscCentre])).1
  obtain ⟨hs', hi', hr'⟩ := (he.1 1 planeDiscCentre (by simp [planeDiscCentre])
    (by simp [planeDiscCentre])).1
  refine ⟨hs, hs', ?_⟩
  have hne : (d.coord (e.centres 0)).re ≠ (d.coord (e.centres 1)).re := fun h =>
    absurd (e.injective_centres (Subtype.ext (d.coord.injOn hs hs'
      (Complex.ext h (hi.trans hi'.symm))))) (by decide)
  change ‖d.coord (e.1 (1, planeDiscCentre))‖ < ‖d.coord (e.1 (0, planeDiscCentre))‖
  rw [← Complex.abs_re_eq_norm.2 hi', ← Complex.abs_re_eq_norm.2 hi, abs_of_neg hr,
    abs_of_neg hr']
  exact neg_lt_neg (he.2.lt_of_ne hne)

/-- An isotopy through axial pairs, shrunk enough, passes through separated pairs. -/
theorem exists_shrink_isSeparated {a b : DiscEmbeddings (punctured d) 2} (p : Path a b)
    (hp : ∀ t, IsAxial d (p t)) :
    ∃ (ε : ℝ) (hε : ε ∈ Ioc (0 : ℝ) 1),
      ∀ t, IsSeparated d ((DiscConfiguration.shrink 2 ε hε).precomp (p t)) := by
  let f₀ : I × PlaneDisc × PlaneDisc → S := fun q => ((p q.1).1 (0, q.2.1) : S)
  let f₁ : I × PlaneDisc × PlaneDisc → S := fun q => ((p q.1).1 (1, q.2.2) : S)
  have hf₀ : Continuous f₀ := continuous_subtype_val.comp
    (Canon.DiscEmbeddings.continuous_eval_disc (p.continuous.comp continuous_fst)
      (continuous_const.prodMk (continuous_fst.comp continuous_snd)))
  have hf₁ : Continuous f₁ := continuous_subtype_val.comp
    (Canon.DiscEmbeddings.continuous_eval_disc (p.continuous.comp continuous_fst)
      (continuous_const.prodMk (continuous_snd.comp continuous_snd)))
  let T := (f₀ ⁻¹' d.coord.source ∩ f₁ ⁻¹' d.coord.source) ∩
    (fun q => ‖d.coord (f₀ q)‖ - ‖d.coord (f₁ q)‖) ⁻¹' Ioi 0
  have hT : IsOpen T := ContinuousOn.isOpen_inter_preimage
    ((d.coord.continuousOn.comp hf₀.continuousOn fun q hq => hq.1).norm.sub
      (d.coord.continuousOn.comp hf₁.continuousOn fun q hq => hq.2).norm)
    ((d.coord.open_source.preimage hf₀).inter (d.coord.open_source.preimage hf₁)) isOpen_Ioi
  have h0 : (univ : Set I) ×ˢ ({(planeDiscCentre, planeDiscCentre)} : Set (PlaneDisc × PlaneDisc))
      ⊆ T := by
    rintro ⟨t, q⟩ ⟨-, rfl⟩
    obtain ⟨h, h', h''⟩ := (hp t).norm_centres_lt d
    exact ⟨⟨h, h'⟩, sub_pos.2 h''⟩
  obtain ⟨U', V, -, hV, hU, hV', hsub⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton hT h0
  obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.1 hV _ (singleton_subset_iff.1 hV')
  refine ⟨min η 1, ⟨lt_min hη one_pos, min_le_right _ _⟩, fun t z w => ?_⟩
  simp only [DiscConfiguration.precomp_apply]
  have small : ∀ j (v : PlaneDisc), dist
      ((DiscConfiguration.shrink 2 (min η 1) ⟨lt_min hη one_pos, min_le_right _ _⟩).toFun (j, v)).2
      planeDiscCentre < η := fun j v => by
    rw [Subtype.dist_eq, planeDiscCentre, dist_zero_right]
    simp only [DiscConfiguration.shrink, DiscConfiguration.toFun, Pi.zero_apply, zero_add,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg (lt_min hη one_pos).le]
    exact (mul_lt_of_lt_one_right (lt_min hη one_pos) (mem_ball_zero_iff.1 v.2)).trans_le
      (min_le_left _ _)
  have hmem : ((t, ((DiscConfiguration.shrink 2 (min η 1) _).toFun (0, z)).2,
      ((DiscConfiguration.shrink 2 (min η 1) _).toFun (1, w)).2) : I × PlaneDisc × PlaneDisc) ∈ T :=
    hsub (mk_mem_prod (hU (mem_univ t)) (hball (by
      rw [Metric.mem_ball, Prod.dist_eq]
      exact max_lt (small 0 z) (small 1 w))))
  obtain ⟨⟨h, h'⟩, h''⟩ := hmem
  exact ⟨h, h', sub_pos.1 h''⟩

/-- The loops at the ends of an isotopy through axial pairs are conjugate by it. -/
theorem turnLoop_conj {e e' : DiscEmbeddings (punctured d) 2} (he : IsSeparated d e)
    (he' : IsSeparated d e') (p : Path e e') (hp : ∀ t, IsAxial d (p t)) :
    ((turnLoop d e he).trans p).Homotopic (p.trans (turnLoop d e' he')) := by
  obtain ⟨ε, hε, hsep⟩ := exists_shrink_isSeparated d p hp
  set c := (DiscConfiguration.shrink 2 ε hε).precomp (o := punctured d)
  have hstage : ∀ {a} (_ : IsSeparated d a) t, IsSeparated d (shrinkPath d a hε t) :=
    fun ha t => ha.shrink d _
  have h₁ := turnLoop_square d (shrinkPath d e hε) (hstage he)
  have h₂ := turnLoop_square d (p.map c.continuous) hsep
  have h₃ := turnLoop_square d (shrinkPath d e' hε) (hstage he')
  have h₄ := shrinkPath_square d p hε
  refine homotopic_of_trans_right (s := shrinkPath d e' hε) ?_
  rw [← Path.Homotopic.Quotient.eq] at h₁ h₂ h₃ h₄ ⊢
  simp only [Path.Homotopic.Quotient.mk_trans] at h₁ h₂ h₃ h₄ ⊢
  rw [Path.Homotopic.Quotient.trans_assoc, ← h₄, ← Path.Homotopic.Quotient.trans_assoc, h₁,
    Path.Homotopic.Quotient.trans_assoc, h₂, ← Path.Homotopic.Quotient.trans_assoc, h₄,
    Path.Homotopic.Quotient.trans_assoc, ← h₃, Path.Homotopic.Quotient.trans_assoc]

end FactorizationHomology.Bridge.Puncture

end
