import Canon.CobordismGeneral.Generation.Proofs.Classes.Labelled
import Canon.CobordismGeneral.Generation.Proofs.Models.Framing
import Canon.CobordismGeneral.Generation.Proofs.Models.ProfileMap
import Canon.CobordismGeneral.Values.Proofs.CapBoundary.PatchFields
import Canon.CobordismLow.DimensionTwo.Proofs.Generation.MemberClasses

/-!
# Models with positions moved to their coordinates

A profile model places a point `u` at its mark `(0, arctan u)`.  When the points over the box are
bounded, the positions may be moved linearly to `(u, 0)` with the times kept: at each stage the
points stay distinct and immersed, since a coordinate of the mixed position determines one
coordinate of `u` from the next.  Moving the weight with the parameter gives a map of diagrams into
the framed bordisms, which is the map of the model with labels forgotten where the weight is one.

## Main definitions

* `CobordismGeneral.Values.lastZero`, `blendPosition`: the positions.
* `CobordismGeneral.Values.positionFamily`: the framed families.
* `CobordismGeneral.Values.positionMap`: the map of diagrams.

## Main results

* `CobordismGeneral.Values.reindex_positionFamily`: faces.
* `CobordismGeneral.Values.insertParam_positionMap_one`: at weight one, the model without labels.
* `CobordismGeneral.Values.inclLinear_lastZero`: padding changes no point of the ambient space.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Function Canon Canon.Bordism HigherCat
open CobordismLow (Patches MovingGrid)
open CobordismLow.Opens (fieldBord value basePoint fieldBord_map_apply)
open CobordismGeneral (forgetLabels)
open CobordismGeneral.Generation (Rows Forms Coord profileTimes profileDeriv IsProfileModel colour
  faceGrid profileMap standardFrame)
open scoped ContDiff unitInterval

noncomputable section

namespace CobordismGeneral.Values

/-- A vector vanishes when each coordinate vanishes with the next. -/
theorem eq_zero_of_next {m : ℕ} {v : Fin (m + 1) → ℝ}
    (h : ∀ r, (Fin.snoc v 0 : Fin (m + 2) → ℝ) r.succ = 0 → v r = 0) : v = 0 := by
  funext r
  induction r using Fin.reverseInduction with
  | last => exact h _ (by rw [Fin.succ_last, Fin.snoc_last])
  | cast r ih => exact h _ (by rw [Fin.succ_castSucc, Fin.snoc_castSucc, ih, Pi.zero_apply])

/-- Adding a last coordinate zero. -/
def lastZero (m : ℕ) : (Fin m → ℝ) →L[ℝ] (Fin (m + 1) → ℝ) :=
  ContinuousLinearMap.pi (Fin.snoc (α := fun _ ↦ (Fin m → ℝ) →L[ℝ] ℝ)
    (fun i ↦ ContinuousLinearMap.proj i) 0)

/-- The padded vector. -/
@[simp]
theorem lastZero_apply {m : ℕ} (v : Fin m → ℝ) : lastZero m v = Fin.snoc v 0 := by
  funext i
  induction i using Fin.lastCases <;> simp [lastZero]

/-- A padded vector determines it. -/
theorem injective_lastZero (m : ℕ) : Injective (lastZero m) := fun v w h ↦ by
  rw [lastZero_apply, lastZero_apply] at h
  funext i
  simpa using congrFun h i.castSucc

/-- Padding changes no point of the ambient space. -/
theorem inclLinear_lastZero {n N : ℕ} (a : Fin N → ℝ) (t : Fin n → ℝ) :
    inclLinear n (N + 1) (lastZero N a, t) = inclLinear n N (a, t) := by
  refine Prod.ext (funext fun i ↦ ?_) (by simp [inclLinear])
  rcases lt_trichotomy i N with h | rfl | h
  · simp [inclLinear, h, h.le,
      show (⟨i, Nat.lt_succ_of_lt h⟩ : Fin (N + 1)) = Fin.castSucc ⟨i, h⟩ from rfl,
      -Fin.castSucc_mk]
  · simp [inclLinear, show (⟨i, Nat.lt_succ_self i⟩ : Fin (i + 1)) = Fin.last i from rfl]
  · simp [inclLinear, h.not_gt, h.not_ge]

variable {d : ℕ}

/-- The positions at a weight. -/
def blendPosition (w : ℝ) (u : Fin (d + 1) → ℝ) : Fin (d + 1 + 1) → ℝ :=
  w • Patches.markPoint 0 u + (1 - w) • lastZero (d + 1) u

/-- At weight one, the marks. -/
@[simp]
theorem blendPosition_one (u : Fin (d + 1) → ℝ) :
    blendPosition 1 u = Patches.markPoint 0 u := by
  simp [blendPosition]

/-- At weight zero, the coordinates. -/
@[simp]
theorem blendPosition_zero (u : Fin (d + 1) → ℝ) :
    blendPosition 0 u = lastZero (d + 1) u := by
  simp [blendPosition]

/-- A coordinate of the position. -/
theorem blendPosition_succ (w : ℝ) (u : Fin (d + 1) → ℝ) (r : Fin (d + 1)) :
    blendPosition w u r.succ = w * Real.arctan (u r) + (1 - w) * lastZero (d + 1) u r.succ := by
  simp [blendPosition, Patches.markPoint]

/-- The positions tell the points apart. -/
theorem injective_blendPosition (w : ℝ) : Injective (blendPosition (d := d) w) := fun v v' e ↦ by
  rcases eq_or_ne w 0 with rfl | hw
  · rw [blendPosition_zero, blendPosition_zero] at e
    exact injective_lastZero _ e
  · refine sub_eq_zero.1 (eq_zero_of_next fun r hr ↦ ?_)
    have h := congrFun e r.succ
    rw [← lastZero_apply, map_sub, Pi.sub_apply, sub_eq_zero] at hr
    rw [blendPosition_succ, blendPosition_succ, hr, add_left_inj, mul_right_inj' hw,
      Real.arctan_strictMono.injective.eq_iff] at h
    exact sub_eq_zero.2 h

/-- The positions are smooth in the weight and the point. -/
theorem contDiff_blendPosition :
    ContDiff ℝ ∞ fun z : (Fin (d + 1) → ℝ) × ℝ ↦ blendPosition z.2 z.1 :=
  (contDiff_snd.smul ((Patches.contDiff_markPoint 0).comp contDiff_fst)).add
    ((contDiff_const.sub contDiff_snd).smul ((lastZero (d + 1)).contDiff.comp contDiff_fst))

/-- The positions are immersed. -/
theorem injective_fderiv_blendPosition (w : ℝ) (u : Fin (d + 1) → ℝ) :
    Injective (fderiv ℝ (blendPosition w) u) := by
  have hd : HasFDerivAt (blendPosition w) (fderiv ℝ (blendPosition (d := d) w) u) u :=
    ((contDiff_blendPosition.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp)
      u).hasFDerivAt
  rcases eq_or_ne w 0 with rfl | hw
  · rw [show blendPosition (d := d) 0 = lastZero (d + 1) from funext blendPosition_zero,
      ContinuousLinearMap.fderiv]
    exact injective_lastZero _
  refine (injective_iff_map_eq_zero _).2 fun v hv ↦ eq_zero_of_next fun r hr ↦ ?_
  have hproj := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1 + 1) ↦ ℝ)
    r.succ).hasFDerivAt.comp u hd
  have harc := ((Real.hasDerivAt_arctan (u r)).comp_hasFDerivAt u
    (hasFDerivAt_apply (𝕜 := ℝ) r u)).const_mul w
  have hpad := (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1 + 1) ↦ ℝ)
    r.succ).comp (lastZero (d + 1))).hasFDerivAt (x := u)).const_mul (1 - w)
  have e := congrArg (fun L : (Fin (d + 1) → ℝ) →L[ℝ] ℝ ↦ L v)
    ((hproj.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦
      (blendPosition_succ w x r).symm)).unique (harc.add hpad))
  simp [hv, hr] at e
  exact e.resolve_left hw |>.resolve_left (by positivity)

variable {m : ℕ} {P : Type} [TopologicalSpace P] {L : Rows P d} {μ : (Fin d → ℝ) × P → ℝ}
  {B : Forms P d} {F : (Fin (d + 1) → ℝ) × P → Fin (d + 1) → Fin (d + 1) → ℝ}
  {k : Fin (d + 1) → ℕ} {D : MovingGrid P k} {o : Option (Fin m)}

variable (L μ B D o) in
/-- The points of a model at the moved positions. -/
abbrev positionPatches (w : C(P, I)) : Patches P (d + 1) m where
  num := o.toList.length
  coords := d + 1 + 1
  label := o.toList.get
  dom _ := {q | profileTimes L μ B q ∈ D.span q.2}
  param _ q := (blendPosition (w q.2 : ℝ) q.1, profileTimes L μ B q)
  frame _ _ i := Pi.single i 1

section Family

variable (h : IsProfileModel D L μ B F o) {R : ℝ}
  (hR : ∀ q, profileTimes L μ B q ∈ D.span q.2 → ‖q.1‖ ≤ R) (w : C(P, I))

/-- The derivative of a point along the fibre. -/
theorem hasFDerivAt_positionParam (hμ : IsSmoothAlongFibres μ univ)
    (q : (Fin (d + 1) → ℝ) × P) :
    HasFDerivAt (fun v ↦ (blendPosition (w q.2 : ℝ) v, profileTimes L μ B (v, q.2)))
      ((fderiv ℝ (blendPosition (w q.2 : ℝ)) q.1).prod (profileDeriv L μ B q)) q.1 :=
  (((contDiff_blendPosition.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp)
    q.1).hasFDerivAt).prodMk ((ContinuousLinearMap.snd ℝ (Fin (d + 1 + 1) → ℝ)
      (Fin (d + 1) → ℝ)).hasFDerivAt.comp q.1 (Generation.hasFDerivAt_profileParam hμ q))

/-- The moved points are smooth along the fibres. -/
theorem isSmoothAlongFibres_positionParam (hμ : IsSmoothAlongFibres μ univ) :
    IsSmoothAlongFibres
      (fun q ↦ (blendPosition (w q.2 : ℝ) q.1, profileTimes L μ B q)) univ :=
  ((IsSmoothAlongFibres.of_contDiff_param (contDiff_blendPosition (d := d))
    (continuous_subtype_val.comp w.continuous) univ).prodMk
      ((Generation.isSmoothAlongFibres_profileTimes (L := L) (B := B) hμ).comp_contDiff
        (g := Prod.snd) contDiff_snd isOpen_univ))

include h hR in
/-- **A model with moved positions is placed.** -/
theorem isPlaced_position [T2Space P] : (positionPatches L μ B D o w).IsPlaced D where
  isOpen _ := h.isOpen_dom
  smooth _ := (isSmoothAlongFibres_positionParam w h.smooth).mono (subset_univ _)
  continuousOn_frame _ := continuousOn_const
  inj {_ i i' _ _} _ _ e :=
    ⟨(CobordismLow.Sites.subsingleton_toList o).elim i i',
      injective_blendPosition _ (congrArg Prod.fst e :)⟩
  injective_deriv {i q} _ := by
    intro v v' e
    rw [show (positionPatches L μ B D o w).deriv i q = _ from
      (hasFDerivAt_positionParam w h.smooth q).fderiv] at e
    exact injective_fderiv_blendPosition _ q.1 (congrArg Prod.fst e :)
  frame_indep _ := by
    convert (Pi.basisFun ℝ (Fin (d + 1))).linearIndependent using 1
    ext i
    simp
  mem_span hq := hq
  proper i K hK hKbox := by
    obtain ⟨R', hR'⟩ := h.exists_norm_le hK
    refine ((isCompact_closedBall (0 : Fin (d + 1) → ℝ) R').prod
      (hK.image continuous_snd)).of_isClosed_subset ?_
      fun q hq ↦ ⟨mem_closedBall_zero_iff.2 (hR' q hq.2), ⟨_, hq.2, rfl⟩⟩
    rw [show {q | q ∈ (positionPatches L μ B D o w).dom i ∧
        ((positionPatches L μ B D o w).time i q, q.2) ∈ K} =
        (fun q ↦ (profileTimes L μ B q, q.2)) ⁻¹' K from
      Set.ext fun q ↦ ⟨fun hq ↦ hq.2, fun hq ↦ ⟨hKbox _ hq, hq⟩⟩]
    exact hK.isClosed.preimage (h.continuous_profileTimes.prodMk continuous_snd)
  bounded i := by
    refine (((isCompact_closedBall (0 : Fin (d + 1) → ℝ) R).prod
      (isCompact_Icc (a := (0 : ℝ)) (b := 1))).image
        (contDiff_blendPosition (d := d)).continuous).isBounded.subset ?_
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨(q.1, (w q.2 : ℝ)), ⟨mem_closedBall_zero_iff.2 (hR q hq), (w q.2).2⟩, rfl⟩
  regular {i q} hq r c hc v := by
    have hsome : o.isSome := by
      cases o
      · exact i.elim0
      · rfl
    obtain ⟨e, he⟩ := h.regular hsome q hq r c hc v
    refine ⟨e, fun r' hr' ↦ ?_⟩
    rw [show (positionPatches L μ B D o w).deriv i q = _ from
      (hasFDerivAt_positionParam w h.smooth q).fderiv]
    exact he r' hr'

variable {a : SimplexCategory} (g : C(Canon.TopologicalSimplex a.len, P)) [T2Space P]

/-- **The framed families of a model with moved positions**, framed by the coordinates. -/
def positionFamily : StructuredFamily (fieldStructure (frameType (d + 1) (d + 1))) m k a :=
  patchField (isPlaced_position h hR w)
    (v := fun i q l ↦ inclLinear (d + 1) (d + 1 + 1)
      ((positionPatches L μ B D o w).deriv i q (Pi.single l 1)))
    (fun i ↦ continuousOn_pi.2 fun _ ↦
      (inclLinear (d + 1) (d + 1 + 1)).continuous.comp_continuousOn
        ((((isPlaced_position h hR w).smooth i).fibreDeriv
          ((isPlaced_position h hR w).isOpen i)).continuousOn.clm_apply continuousOn_const))
    (fun i q hq ↦ by
      refine ⟨((isPlaced_position h hR w).frame_indep hq).map'
          ((inclLinear (d + 1) (d + 1 + 1)).toLinearMap.comp
            ((positionPatches L μ B D o w).deriv i q).toLinearMap)
          (LinearMap.ker_eq_bot.2 ((LeftInverse.injective projLinear_inclLinear).comp
            ((isPlaced_position h hR w).injective_deriv hq))),
        fun l ↦ Submodule.mem_map_of_mem ⟨Pi.single l 1, rfl⟩⟩) g

/-- **A model with moved positions, reindexed in colours and vertices**, is the model there. -/
theorem reindex_positionFamily {k' : Fin (d + 1) → ℕ} {m' : ℕ} {o' : Option (Fin m')}
    (φ : Fin m → Option (Fin m')) (θ : ∀ r, Fin (k' r + 1) →o Fin (k r + 1))
    (ho : o' = o.bind φ) (h' : IsProfileModel (D.reindex θ) L μ B F o')
    (hR' : ∀ q, profileTimes L μ B q ∈ (D.reindex θ).span q.2 → ‖q.1‖ ≤ R) :
    (positionFamily h hR w g).reindex φ θ (𝟙 a) = positionFamily h' hR' w g := by
  subst ho
  have hid : ∀ p : Point (d + 1) a.len, (p.1, Canon.TopologicalSimplex.map (𝟙 a) p.2) = p :=
    fun p ↦ Prod.ext rfl (by simp [Canon.TopologicalSimplex.map_id])
  have hI : (D.reindex θ).grid g = (D.grid g).reindex θ (𝟙 a) := funext fun r ↦ by
    refine IntervalFamily.ext (funext fun j ↦ funext fun s ↦ ?_) (funext fun j ↦ funext fun s ↦ ?_)
    all_goals simp [IntervalGrid.reindex, IntervalFamily.reindex, MovingGrid.reindex,
      Canon.TopologicalSimplex.map_id]
  refine StructuredFamily.eq_of_value_eq
    (BordismFamily.ext hI.symm (funext fun β ↦ Set.ext fun p ↦ ?_)) fun p hp hp' ↦ ?_
  · change (timeParam p ∈ ((D.grid g).reindex θ (𝟙 a)).box ∧ ∃ β', φ β' = some β ∧
      (p.1, Canon.TopologicalSimplex.map (𝟙 a) p.2) ∈
        (positionPatches L μ B D o w).piece g fun i ↦ o.toList.get i = β') ↔
      p ∈ (positionPatches L μ B (D.reindex θ) (o.bind φ) w).piece g
        fun i ↦ (o.bind φ).toList.get i = β
    refine Iff.trans ?_
      ((positionPatches L μ B (D.reindex θ) (o.bind φ) w).mem_piece_iff g _ p).symm
    rw [← hI, hid]
    constructor
    · rintro ⟨hbox, β', hβ, hp⟩
      obtain ⟨i, u, hi, hu, he⟩ := ((positionPatches L μ B D o w).mem_piece_iff g _ p).1 hp
      have hsome : o.bind φ = some β := by
        rw [(CobordismLow.Sites.exists_get_toList_iff o β').1 ⟨i, hi⟩]
        exact hβ
      obtain ⟨i', hi'⟩ := (CobordismLow.Sites.exists_get_toList_iff _ β).2 hsome
      refine ⟨i', u, hi', ?_, he⟩
      have := ((D.reindex θ).mem_box_grid g).1 hbox
      rw [timeParam, ← he] at this
      exact this
    · rintro ⟨i', u, hi', hu, he⟩
      obtain ⟨β', hβ', hβ⟩ := Option.bind_eq_some_iff.1
        ((CobordismLow.Sites.exists_get_toList_iff _ β).1 ⟨i', hi'⟩)
      obtain ⟨i, hi⟩ := (CobordismLow.Sites.exists_get_toList_iff o β').2 hβ'
      refine ⟨((D.reindex θ).mem_box_grid g).2 ?_, β', hβ,
        ((positionPatches L μ B D o w).mem_piece_iff g _ p).2
          ⟨i, u, hi, D.span_reindex_subset θ _ hu, he⟩⟩
      rw [timeParam, ← he]
      exact hu
  · obtain ⟨i', u, hu, he⟩ := ((isPlaced_position h' hR' w).mem_total_family_iff g p).1 hp'
    have hsome : (o.bind φ).isSome := by
      cases hb : o.bind φ
      · rw [hb] at i'
        exact i'.elim0
      · rfl
    obtain ⟨β', hβ'⟩ : ∃ β', o = some β' := Option.isSome_iff_exists.1 (by
      cases o
      · simp at hsome
      · rfl)
    obtain ⟨i, -⟩ := (CobordismLow.Sites.exists_get_toList_iff o β').2 hβ'
    refine Eq.trans ?_ (value_patchField _ _ _ g ⟨p, hp'⟩ hu he).symm
    refine (value_patchField _ _ _ g
      (basePoint (positionFamily h hR w g) φ θ (𝟙 a) ⟨p, hp⟩) (i := i) (u := u) ?_ ?_).trans ?_
    · change (u, g (Canon.TopologicalSimplex.map (𝟙 a) p.2)) ∈ (positionPatches L μ B D o w).dom i
      rw [show Canon.TopologicalSimplex.map (𝟙 a) p.2 = p.2 from congrArg Prod.snd (hid p)]
      exact D.span_reindex_subset θ _ hu
    · change (positionPatches L μ B D o w).point i
        (u, g (Canon.TopologicalSimplex.map (𝟙 a) p.2)) = p.1
      rw [show Canon.TopologicalSimplex.map (𝟙 a) p.2 = p.2 from congrArg Prod.snd (hid p)]
      exact he
    · change (fun l ↦ inclLinear (d + 1) (d + 1 + 1) ((positionPatches L μ B D o w).deriv i
        (u, g (Canon.TopologicalSimplex.map (𝟙 a) p.2)) (Pi.single l 1))) = _
      rw [show Canon.TopologicalSimplex.map (𝟙 a) p.2 = p.2 from congrArg Prod.snd (hid p)]
      rfl

end Family

/-! ### The map of diagrams -/

section Map

variable [T2Space P] (w : C(P, I)) {k : Fin (d + 1) → SimplexCategory}
  {D : MovingGrid P fun r ↦ (k r).len}
  {X : CobordismLow.Local.Diagram (d + 1)}
  (ρ : X ⟶ CobordismLow.Local.corep (CobordismLow.Local.Index.mk 1 k))
  (hρ : ∀ {c : CobordismLow.Local.Index (d + 1)} {l : SimplexCategoryᵒᵖ} (x : (X.obj c).obj l),
    IsProfileModel
      (faceGrid (k := k) D ((ρ.app c).app l x : CobordismLow.Local.Index.mk 1 k ⟶ c)) L μ B
      (standardFrame d P)
      (colour (k := k) ((ρ.app c).app l x : CobordismLow.Local.Index.mk 1 k ⟶ c)))
  {R : ℝ} (hR : ∀ q, profileTimes L μ B q ∈ D.span q.2 → ‖q.1‖ ≤ R)
  {S : SSet.{0}} (Rd : CobordismLow.DimensionOne.SimplexReading S P)

include hR in
omit [T2Space P] in
/-- Points over the box of a face are bounded. -/
theorem norm_le_of_face {c : CobordismLow.Local.Index (d + 1)}
    (z : CobordismLow.Local.Index.mk 1 k ⟶ c) (q : (Fin (d + 1) → ℝ) × P)
    (hq : profileTimes L μ B q ∈ (faceGrid D z).span q.2) : ‖q.1‖ ≤ R :=
  hR q (D.span_reindex_subset _ q.2 hq)

/-- Equal maps give equal families. -/
theorem positionFamily_eq_of_eq {c : CobordismLow.Local.Index (d + 1)}
    {z z' : CobordismLow.Local.Index.mk 1 k ⟶ c}
    (h : IsProfileModel (faceGrid D z) L μ B (standardFrame d P) (colour z))
    (h' : IsProfileModel (faceGrid D z') L μ B (standardFrame d P) (colour z')) (e : z = z')
    {a : SimplexCategory} (g : C(Canon.TopologicalSimplex a.len, P)) :
    positionFamily h (norm_le_of_face hR z) w g =
      positionFamily h' (norm_le_of_face hR z') w g := by
  subst e
  rfl

/-- **The map of diagrams of a model with moved positions.** -/
def positionMap : X ⋙ tensorRight S ⟶ fieldBord (frameType (d + 1) (d + 1)) where
  app c :=
    { app := fun l ↦ ↾fun y ↦
        (positionFamily (hρ y.1) (norm_le_of_face hR _) w (Rd.read y.2) (a := l.unop) :)
      naturality := fun l l' f ↦ by
        ext y
        refine Eq.trans ?_ (patchField_comp_map _ _ _ (Rd.read y.2) f.unop)
        refine (positionFamily_eq_of_eq w hR (hρ ((X.obj c).map f y.1)) (hρ y.1) ?_ _).trans ?_
        · exact NatTrans.naturality_apply (ρ.app c) f y.1
        · exact congrArg (fun g ↦ positionFamily (hρ y.1) (norm_le_of_face hR _) w g)
            (Rd.read_map f y.2) }
  naturality c c' g := by
    ext l y
    refine Eq.trans ?_ (fieldBord_map_apply g _).symm
    have e : ((ρ.app c').app l ((X.map g).app l y.1) : CobordismLow.Local.Index.mk 1 k ⟶ c') =
        ((ρ.app c).app l y.1 : CobordismLow.Local.Index.mk 1 k ⟶ c) ≫ g :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (ρ.naturality g) l) y.1
    refine (positionFamily_eq_of_eq w hR (hρ ((X.map g).app l y.1))
      (e ▸ hρ ((X.map g).app l y.1)) e _).trans ?_
    exact (reindex_positionFamily (hρ y.1) (norm_le_of_face hR _) w _ _ _
      (Generation.colour_comp _ g) _
      fun q hq ↦ norm_le_of_face hR _ q (MovingGrid.span_reindex_subset _ _ q.2 hq)).symm

/-- **At a parameter of weight one it is the map of the model without labels.** -/
theorem insertParam_positionMap_one {s : S _⦋0⦌} {p₀ : P}
    (hs : Rd.read s = ContinuousMap.const _ p₀) (hw : (w p₀ : ℝ) = 1)
    (tagc : C((Fin (d + 1) → ℝ) × P, Fin (d + 1) → Coord (d + 1))) :
    CobordismLow.Local.insertParam X s ≫ positionMap w ρ hρ hR Rd =
      CobordismLow.Local.insertParam X s ≫ profileMap tagc ρ hρ Rd ≫ forgetLabels (d + 1) := by
  refine NatTrans.ext (funext fun c ↦ SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun y ↦ ?_)
  set g := Rd.read (S.map (SimplexCategory.const l.unop ⦋0⦌ 0).op s)
  have hg : ∀ x, g x = p₀ := fun x ↦ by
    simp only [g, Rd.read_map, hs]
    rfl
  set z := ((ρ.app c).app l y : CobordismLow.Local.Index.mk 1 k ⟶ c)
  set A := Generation.profilePatches L μ B (faceGrid D z) (standardFrame d P) (colour z)
  have hfun : ∀ (v : Fin (d + 1) → ℝ) (x : Canon.TopologicalSimplex l.unop.len),
      (blendPosition (w (g x) : ℝ) v, profileTimes L μ B (v, g x)) =
        (Patches.markPoint 0 v, profileTimes L μ B (v, g x)) := fun v x ↦ by
    rw [hg, hw, blendPosition_one]
  refine StructuredFamily.eq_of_value_eq
    (BordismFamily.ext (Eq.trans (b := (faceGrid D z).grid g) rfl rfl)
      (funext fun β ↦ Set.ext fun p ↦ ?_)) fun p hp hp' ↦ ?_
  · change p ∈ (positionPatches L μ B (faceGrid D z) (colour z) w).piece g
        (fun i ↦ (colour z).toList.get i = β) ↔
      p ∈ A.piece g (fun i ↦ (colour z).toList.get i = β)
    refine ((positionPatches L μ B (faceGrid D z) (colour z) w).mem_piece_iff g _ p).trans
      (Iff.trans ?_ (A.mem_piece_iff g _ p).symm)
    refine exists_congr fun i ↦ exists_congr fun u ↦ and_congr_right fun _ ↦
      and_congr_right fun _ ↦ ?_
    change inclLinear _ _ (blendPosition _ u, _) = _ ↔ inclLinear _ _ (Patches.markPoint 0 u, _) = _
    rw [hfun]
  · obtain ⟨i, u, hu, he⟩ :=
      ((isPlaced_position (hρ y) (norm_le_of_face hR z) w).mem_total_family_iff g p).1 hp
    have he' : A.point i (u, g p.2) = p.1 := by
      refine Eq.trans ?_ he
      change inclLinear _ _ (Patches.markPoint 0 u, _) = inclLinear _ _ (blendPosition _ u, _)
      rw [hfun]
    change value (positionFamily (hρ y) (norm_le_of_face hR z) w g) ⟨p, hp⟩ =
      (value ((hρ y).family tagc.continuous.continuousOn g) ⟨p, hp'⟩).1
    refine (value_patchField _ _ _ g ⟨p, hp⟩ hu he).trans (Eq.trans ?_
      (congrArg Prod.fst (CobordismGeneral.Sites.value_labelled (hρ y).isPlaced
        (tag := fun _ ↦ tagc) (fun _ ↦ tagc.continuous.continuousOn) g ⟨p, hp'⟩ (i := i)
        (u := u) hu he')).symm)
    funext j
    change inclLinear (d + 1) (d + 1 + 1)
        ((positionPatches L μ B (faceGrid D z) (colour z) w).deriv i (u, g p.2) (Pi.single j 1)) =
      inclLinear (d + 1) (d + 1 + 1) (A.deriv i (u, g p.2) (Pi.single j 1))
    have e : fibreDeriv ((positionPatches L μ B (faceGrid D z) (colour z) w).param i) (u, g p.2) =
        fibreDeriv (A.param i) (u, g p.2) :=
      congrArg (fun f : (Fin (d + 1) → ℝ) → (Fin (d + 1 + 1) → ℝ) × (Fin (d + 1) → ℝ) ↦
        fderiv ℝ f u) (funext fun v ↦ hfun v p.2)
    exact congrArg (fun L : _ →L[ℝ] _ ↦ inclLinear (d + 1) (d + 1 + 1) (L (Pi.single j 1))) e

end Map

end CobordismGeneral.Values
