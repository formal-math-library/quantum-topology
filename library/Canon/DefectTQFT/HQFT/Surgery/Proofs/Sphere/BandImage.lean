/-
The band filling of a presentation inside that of a refined one.
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Sphere.BandExtension
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Phi.Refinement.UnitImage
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Related.Regroup.Retrack

/-!
# The band filling inside that of a refinement

Along an extension of a drawing with bands the band filling of a presentation, with tracks of
the same classes, is an image in the band filling of the new presentation with the map moved.
The coupons outside the image are units.

## Main results

* `ShortProofs.SurgeryHQFT.exists_bandImage`: the image.
-/

open Set CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT Braid FieldTheoryResults.CutExterior
open FieldTheoryResults.SurgeryHQFT
open DefectTQFT.SurgeryHQFT (mapDegree)
open scoped Manifold ContDiff unitInterval

universe w w' v' v u

noncomputable section

namespace ShortProofs.SurgeryHQFT

section Rows

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] (S : BraidedGCrossed k G C) {ι ι' : Type}

omit [Preadditive C] [MonoidalCategory C] in
/-- A morphism between equal objects in two decompositions. -/
theorem eqToHom_sandwich {A₁ A₂ A₃ A' B₁ B₂ B₃ B' : C} (f : A₃ ⟶ B₃) (a : A₁ = A₂) (a' : A₂ = A₃)
    (b' : B₃ = B₂) (b : B₂ = B₁) (c : A₁ = A') (d : A' = A₃) (d' : B₃ = B') (c' : B' = B₁) :
    eqToHom a ≫ (eqToHom a' ≫ f ≫ eqToHom b') ≫ eqToHom b =
      eqToHom c ≫ (eqToHom d ≫ f ≫ eqToHom d') ≫ eqToHom c' := by
  subst a a' b b' c d'
  simp

/-- The identity of rows of units, renamed and recoloured alike, is that of the new rows. -/
theorem eq_rowUnitIso_of_map {V : ι' → C} {V' : ι → C} (j : ι → ι')
    (hV : ∀ a, V (j a) = V' a) {r s : List (G × ι)} {r' s' : List (G × ι')}
    (hr : r' = r.map (Prod.map id j)) (hs : s' = s.map (Prod.map id j))
    (hu : ∀ a ∈ r', V a.2 = 𝟙_ C) (hu' : ∀ a ∈ s', V a.2 = 𝟙_ C)
    (h : ∀ a ∈ r, V' a.2 = 𝟙_ C) (h' : ∀ a ∈ s, V' a.2 = 𝟙_ C)
    {f : rowObj S V r' ⟶ rowObj S V s'} {p : rowObj S V r' = rowObj S V' r}
    {q : rowObj S V' s = rowObj S V s'}
    (hf : f = eqToHom p ≫ ((rowUnitIso S V' r h).hom ≫ (rowUnitIso S V' s h').inv) ≫ eqToHom q) :
    f = (rowUnitIso S V r' hu).hom ≫ (rowUnitIso S V s' hu').inv := by
  obtain rfl : V' = fun a => V (j a) := funext fun a => (hV a).symm
  subst hr hs hf
  rw [rowUnitIso_map_hom S V j r hu h, rowUnitIso_map_inv S V j s hu' h']
  simp

end Rows

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G} {P : Filling S φ}

section Classes

variable (Q : SurgeryPresentation P)
  (τ : ∀ c : Fin Q.components,
    Path x (bandMap Q ((bandGraph Q).couponBase (Fin.natAdd P.graph.coupons c))))
  (γ : ∀ z, Path x z)

/-- The class of the track of the coupon of a band. -/
theorem pathClass_couponTrack_band (c : Fin Q.components) :
    pathClass φ γ (bandCouponTrack Q τ (Fin.natAdd P.graph.coupons c)) = pathClass φ γ (τ c) :=
  pathClass_eq_of_apply_eq φ γ _ _ fun t => by simp [bandCouponTrack]

/-- The class of the track of a band. -/
theorem pathClass_arcTrack_band_track (c : Fin Q.components) :
    pathClass φ γ (bandArcTrack Q τ (bandArc Q (.inr c))) = pathClass φ γ (τ c) *
      (mapDegree φ γ (bandMap Q)).deg
        (inCurve (Γ := bandGraph Q) _ (bandArc Q (.inr c)).2) := by
  rw [pathClass_bandArcTrack]
  exact pathClass_trans φ γ _ _

end Classes

namespace BandExtension

variable {Q : SurgeryPresentation P} {ρ : Refinement P} (E : BandExtension Q ρ)

/-- The coupon over a coupon. -/
abbrev index : Fin (bandGraph Q).coupons → Fin (bandGraph E.pres).coupons :=
  bandIndex Q ρ E.pres E.component

theorem index_left (c : Fin P.graph.coupons) :
    E.index (Fin.castAdd Q.components c) = Fin.castAdd E.pres.components (ρ.image.index c) :=
  Fin.addCases_left _

theorem index_right (c : Fin Q.components) :
    E.index (Fin.natAdd P.graph.coupons c) = Fin.natAdd ρ.graph.coupons (E.component c) :=
  Fin.addCases_right _

theorem index_injective : Function.Injective E.index := by
  intro c c' h
  induction c using Fin.addCases <;> induction c' using Fin.addCases <;>
    simp only [index_left, index_right, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd] at h
  · rename_i a b
    rw [ρ.image.index_injective (Fin.ext h)]
  · rename_i a b
    have := (ρ.image.index a).isLt
    omega
  · rename_i a b
    have := (ρ.image.index b).isLt
    omega
  · rename_i a b
    rw [E.component.injective (Fin.ext (Nat.add_left_cancel h))]

theorem size_index (c : Fin (bandGraph Q).coupons) :
    (bandGraph Q).size c = (bandGraph E.pres).size (E.index c) := by
  show bandSize Q c = bandSize E.pres (E.index c)
  induction c using Fin.addCases with
  | left c => simp [index_left, bandSize, ρ.image.size_eq c]
  | right c => simp [index_right, bandSize]

/-- The arc over an arc, in its two forms. -/
theorem arc_index (b : P.graph.Arc ⊕ Fin Q.components) :
    (⟨E.index (bandArc Q b).1, Fin.cast (E.size_index _) (bandArc Q b).2⟩ :
      (bandGraph E.pres).Arc) = bandArc E.pres (bandArcIndex Q ρ E.pres E.component b) := by
  rcases b with a | c
  · refine Sigma.ext (E.index_left a.1) ?_
    refine (Fin.heq_ext_iff ?_).2 ?_
    · exact congrArg (bandSize E.pres) (E.index_left a.1)
    · rfl
  · refine Sigma.ext (E.index_right c) ?_
    refine (Fin.heq_ext_iff ?_).2 ?_
    · exact congrArg (bandSize E.pres) (E.index_right c)
    · rfl

theorem movedMap_couponBase (c : Fin (bandGraph Q).coupons) :
    E.movedMap ((bandGraph E.pres).couponBase (E.index c)) =
      bandMap Q ((bandGraph Q).couponBase c) := by
  have hq : ((1 / 2 : ℝ), (1 / 2 : ℝ), (1 : ℝ)) ∈ box :=
    ⟨by norm_num, by norm_num, by norm_num⟩
  have e : ((bandGraph E.pres).couponBase (E.index c)).1 =
      E.move ((bandGraph Q).couponBase c).1 := E.coupon_move c _ hq
  rw [← E.movedMap_move _ ((bandGraph Q).couponBase c).2
    (e ▸ ((bandGraph E.pres).couponBase (E.index c)).2)]
  exact congrArg E.movedMap (Subtype.ext e)

theorem movedMap_arcBase (b : P.graph.Arc ⊕ Fin Q.components) :
    E.movedMap ((bandGraph E.pres).arcBase
        (bandArc E.pres (bandArcIndex Q ρ E.pres E.component b))) =
      bandMap Q ((bandGraph Q).arcBase (bandArc Q b)) := by
  have hq : ((1 / 2 : ℝ), (1 : ℝ), (1 : ℝ)) ∈ box := ⟨by norm_num, by norm_num, by norm_num⟩
  have e : ((bandGraph E.pres).arcBase
      (bandArc E.pres (bandArcIndex Q ρ E.pres E.component b))).1 =
      E.move ((bandGraph Q).arcBase (bandArc Q b)).1 := E.arc_move b _ hq
  rw [← E.movedMap_move _ ((bandGraph Q).arcBase (bandArc Q b)).2
    (e ▸ ((bandGraph E.pres).arcBase _).2)]
  exact congrArg E.movedMap (Subtype.ext e)

/-- The degree of a curve over a curve of the given drawing. -/
theorem deg_move (γ : ∀ z, Path x z) {a b : ↥(bandGraph E.pres).supportᶜ} (q : Path a b)
    {a' b' : ↥(bandGraph Q).supportᶜ} (q' : Path a' b') (h : ∀ t, (q t).1 = E.move (q' t).1) :
    (mapDegree φ γ (bandMap E.pres)).deg q = pathClass φ γ (E.homotopy.evalAt a) *
      (mapDegree φ γ (bandMap Q)).deg q' * (pathClass φ γ (E.homotopy.evalAt b))⁻¹ := by
  have hq : (mapDegree φ γ E.movedMap).deg q = (mapDegree φ γ (bandMap Q)).deg q' :=
    pathClass_eq_of_apply_eq φ γ (q.map E.movedMap.continuous)
      (q'.map (bandMap Q).continuous) fun t => by
        show E.movedMap (q t) = bandMap Q (q' t)
        rw [← E.movedMap_move (q' t).1 (q' t).2 (h t ▸ (q t).2)]
        exact congrArg E.movedMap (Subtype.ext (h t))
  rw [← hq, deg_moved γ E.homotopy]
  group

variable (τ : ∀ c : Fin Q.components,
  Path x (bandMap Q ((bandGraph Q).couponBase (Fin.natAdd P.graph.coupons c))))

/-- The tracks of the new bands: those of the given ones run back along the homotopy. -/
def track (c : Fin E.pres.components) :
    Path x (bandMap E.pres ((bandGraph E.pres).couponBase (Fin.natAdd ρ.graph.coupons c))) :=
  ((τ (E.component.symm c)).cast rfl (by
    rw [← E.movedMap_couponBase, E.index_right, Equiv.apply_symm_apply])).trans
      (E.homotopy.evalAt _).symm

variable (γ : ∀ z, Path x z)

theorem pathClass_track (c : Fin Q.components) :
    pathClass φ γ (E.track τ (E.component c)) = pathClass φ γ (τ c) *
      (pathClass φ γ (E.homotopy.evalAt
        ((bandGraph E.pres).couponBase (Fin.natAdd ρ.graph.coupons (E.component c)))))⁻¹ := by
  rw [track, pathClass_trans, pathClass_symm]
  have key : ∀ c', c' = c → pathClass φ γ (τ c') = pathClass φ γ (τ c) := by
    rintro c' rfl; rfl
  rw [← key _ (E.component.symm_apply_apply c)]
  exact congrArg (· * _) (pathClass_eq_of_apply_eq φ γ _ _ fun _ => rfl)

theorem inCurve_move (c : Fin Q.components) (t : I) :
    (inCurve (Γ := bandGraph E.pres) _ (bandArc E.pres (.inr (E.component c))).2 t).1 =
      E.move (inCurve (Γ := bandGraph Q) _ (bandArc Q (.inr c)).2 t).1 := by
  have hport : portPlace ((bandGraph E.pres).size (bandArc E.pres (.inr (E.component c))).1)
      (bandArc E.pres (.inr (E.component c))).2 (1 / 2) =
      portPlace ((bandGraph Q).size (bandArc Q (.inr c)).1) (bandArc Q (.inr c)).2 (1 / 2) := by
    show portPlace (bandSize E.pres (Fin.natAdd _ (E.component c))) 0 _ =
      portPlace (bandSize Q (Fin.natAdd _ c)) 0 _
    simp [bandSize]
  have hm := (bandGraph Q).portPlace_mem (bandArc Q (.inr c))
  show (bandGraph E.pres).coupon (Fin.natAdd ρ.graph.coupons (E.component c)) _ =
    E.move ((bandGraph Q).coupon (Fin.natAdd P.graph.coupons c) _)
  rw [hport, ← E.index_right]
  exact E.coupon_move _ _ ⟨⟨by nlinarith [t.2.1, t.2.2, hm.1],
    by nlinarith [t.2.1, t.2.2, hm.2]⟩, ⟨by linarith [t.2.2], by linarith [t.2.1]⟩,
    by norm_num, by norm_num⟩

variable (hγ : γ x = Path.refl x)

include hγ in
/-- **The new bands have the degrees of the given ones.** -/
theorem trackDegree_track (c : Fin Q.components) :
    trackDegree φ (bandMap E.pres) (bandArcTrack E.pres (E.track τ))
        (bandArc E.pres (.inr (E.component c))) =
      trackDegree φ (bandMap Q) (bandArcTrack Q τ) (bandArc Q (.inr c)) := by
  have harm : ∀ t : I,
      (armCurve (Γ := bandGraph E.pres) (bandArc E.pres (.inr (E.component c))) t).1 =
      E.move (armCurve (Γ := bandGraph Q) (bandArc Q (.inr c)) t).1 := fun t =>
    E.arc_move (.inr c) (1 / 2, 1 - (t : ℝ) / 2, 1) ⟨⟨by norm_num, by norm_num⟩,
      ⟨by linarith [t.2.2], by linarith [t.2.1]⟩, by norm_num, by norm_num⟩
  have hmer : ∀ t : I,
      (meridianCurve (Γ := bandGraph E.pres) (bandArc E.pres (.inr (E.component c))) t).1 =
      E.move (meridianCurve (Γ := bandGraph Q) (bandArc Q (.inr c)) t).1 := fun t =>
    E.arc_move (.inr c) (meridianLoop t) (meridianLoop_mem_box _)
  rw [trackDegree_eq (bandMap E.pres) _ γ hγ, trackDegree_eq (bandMap Q) _ γ hγ,
    pathClass_arcTrack_band_track, pathClass_arcTrack_band_track, pathClass_track,
    E.deg_move γ _ _ (E.inCurve_move c), E.deg_move γ _ _ harm, E.deg_move γ _ _ hmer,
    show ((bandGraph E.pres).couponBase (Fin.natAdd ρ.graph.coupons (E.component c))) =
      (bandGraph E.pres).couponBase (bandArc E.pres (.inr (E.component c))).1 from rfl]
  group

/-- The classes of the tracks of arcs are kept by the moved tracks. -/
theorem pathClass_arcTrack_move (b : P.graph.Arc ⊕ Fin Q.components) :
    pathClass φ γ (bandArcTrack E.pres (E.track τ)
        (bandArc E.pres (bandArcIndex Q ρ E.pres E.component b))) *
      pathClass φ γ (E.homotopy.evalAt ((bandGraph E.pres).arcBase
        (bandArc E.pres (bandArcIndex Q ρ E.pres E.component b)))) =
      pathClass φ γ (bandArcTrack Q τ (bandArc Q b)) := by
  rcases b with a | c
  · show pathClass φ γ (bandArcTrack E.pres (E.track τ)
        (bandArc E.pres (.inl (ρ.boxInclusion.arcIndex a)))) * pathClass φ γ
        (E.homotopy.evalAt ((bandGraph E.pres).arcBase
          (bandArc E.pres (.inl (ρ.boxInclusion.arcIndex a))))) = _
    rw [E.homotopy_arc, pathClass_arcTrack_old, pathClass_arcTrack_old,
      show pathClass φ γ (ρ.colouring.arcTrack (ρ.boxInclusion.arcIndex a)) =
        pathClass φ γ (P.colouring.arcTrack a) from
        pathClass_eq_of_apply_eq φ γ _ _ (ρ.image.arcTrack_eq a)]
    group
  · show pathClass φ γ (bandArcTrack E.pres (E.track τ)
        (bandArc E.pres (.inr (E.component c)))) * pathClass φ γ
        (E.homotopy.evalAt ((bandGraph E.pres).arcBase
          (bandArc E.pres (.inr (E.component c))))) = _
    rw [pathClass_arcTrack_band_track, pathClass_arcTrack_band_track, pathClass_track,
      E.deg_move γ _ _ (E.inCurve_move c),
      show ((bandGraph E.pres).couponBase (Fin.natAdd ρ.graph.coupons (E.component c))) =
        (bandGraph E.pres).couponBase (bandArc E.pres (.inr (E.component c))).1 from rfl]
    group

/-- The classes of the tracks of coupons are kept by the moved tracks. -/
theorem pathClass_couponTrack_move (c : Fin (bandGraph Q).coupons) :
    pathClass φ γ (bandCouponTrack E.pres (E.track τ) (E.index c)) *
      pathClass φ γ (E.homotopy.evalAt ((bandGraph E.pres).couponBase (E.index c))) =
      pathClass φ γ (bandCouponTrack Q τ c) := by
  have key : ∀ c', c' = E.index c →
      pathClass φ γ (bandCouponTrack E.pres (E.track τ) c') *
        pathClass φ γ (E.homotopy.evalAt ((bandGraph E.pres).couponBase c')) =
        pathClass φ γ (bandCouponTrack Q τ c) := by
    induction c using Fin.addCases with
    | left c =>
      intro c' h
      obtain rfl := h.trans (E.index_left c)
      rw [E.homotopy_coupon, pathClass_couponTrack_old, pathClass_couponTrack_old,
        show pathClass φ γ (ρ.colouring.couponTrack (ρ.image.index c)) =
          pathClass φ γ (P.colouring.couponTrack c) from
          pathClass_eq_of_apply_eq φ γ _ _ (ρ.image.couponTrack_eq c)]
      group
    | right c =>
      intro c' h
      obtain rfl := h.trans (E.index_right c)
      rw [pathClass_couponTrack_band, pathClass_couponTrack_band, pathClass_track,
        inv_mul_cancel_right]
  exact key _ rfl

include hγ in
/-- **The morphisms over those of the given band filling.** -/
theorem bandHom_index {B : Fin Q.components → C} {B' : Fin E.pres.components → C}
    (hBB' : ∀ c, B' (E.component c) = B c) (c : Fin (bandGraph Q).coupons) :
    ∃ h h', bandHom E.pres (E.track τ) γ hγ B' (E.index c) =
      eqToHom h ≫ bandHom Q τ γ hγ B c ≫ eqToHom h' := by
  have key : ∀ c', c' = E.index c → ∃ h h', bandHom E.pres (E.track τ) γ hγ B' c' =
      eqToHom h ≫ bandHom Q τ γ hγ B c ≫ eqToHom h' := by
    induction c using Fin.addCases with
    | left c =>
      intro c' h
      obtain rfl := h.trans (E.index_left c)
      obtain ⟨h₀, h₀', e⟩ := ρ.image.hom_eq c
      refine ⟨((congrArg (rowObj S _) (bandInputs_old E.pres (E.track τ) γ hγ _)).trans
          (rowObj_old E.pres B' _)).trans (h₀.trans
            ((congrArg (rowObj S _) (bandInputs_old Q τ γ hγ c)).trans (rowObj_old Q B _)).symm),
        ((congrArg (rowObj S _) (bandOutputs_old Q τ γ hγ c)).trans (rowObj_old Q B _)).trans
          (h₀'.trans ((congrArg (rowObj S _) (bandOutputs_old E.pres (E.track τ) γ hγ _)).trans
            (rowObj_old E.pres B' _)).symm), ?_⟩
      rw [bandHom_old, bandHom_old, e]
      exact eqToHom_sandwich _ _ _ _ _ _ _ _ _
    | right c =>
      intro c' h
      obtain rfl := h.trans (E.index_right c)
      have hrow : rowObj S (bandColour E.pres B')
          [((1 : G), bandArc E.pres (.inr (E.component c)))] =
          rowObj S (bandColour Q B) [((1 : G), bandArc Q (.inr c))] := by
        simp [rowObj, bandColour_bandArc, hBB']
      refine ⟨(congrArg (rowObj S _) (bandInputs_band E.pres (E.track τ) γ hγ _)).trans
          (hrow.trans (congrArg (rowObj S _) (bandInputs_band Q τ γ hγ c)).symm),
        (congrArg (rowObj S _) (bandOutputs_band Q τ γ hγ c)).trans
          (hrow.symm.trans
            (congrArg (rowObj S _) (bandOutputs_band E.pres (E.track τ) γ hγ _)).symm), ?_⟩
      rw [bandHom_band, bandHom_band]
      simp
  exact key _ rfl

variable [PathConnectedSpace X] {B : Fin Q.components → C}
  (hB : ∀ c, S.grading.component
    (trackDegree φ (bandMap Q) (bandArcTrack Q τ) (bandArc Q (.inr c))) (B c))
  {B' : Fin E.pres.components → C}
  (hB' : ∀ c, S.grading.component (trackDegree φ (bandMap E.pres)
    (bandArcTrack E.pres (E.track τ)) (bandArc E.pres (.inr c))) (B' c))

include hγ in
/-- The band filling of the new presentation with the map moved. -/
abbrev movedBandFilling : Filling S φ :=
  movedFilling (bandFilling E.pres (E.track τ) γ hγ B' hB') (g := E.movedMap)
    (fun p => p.elim) E.homotopy

/-- The tracks of the arcs pulled back. -/
def pulledArcTrack (a : (bandGraph Q).Arc) : Path x (bandMap Q ((bandGraph Q).arcBase a)) :=
  ((bandArcTrack E.pres (E.track τ)
      ⟨E.index a.1, Fin.cast (E.size_index _) a.2⟩).trans (E.homotopy.evalAt _)).cast rfl (by
    obtain ⟨b, rfl⟩ := exists_bandArc Q a
    rw [E.arc_index, E.movedMap_arcBase])

/-- The tracks of the coupons pulled back. -/
def pulledCouponTrack (c : Fin (bandGraph Q).coupons) :
    Path x (bandMap Q ((bandGraph Q).couponBase c)) :=
  ((bandCouponTrack E.pres (E.track τ) (E.index c)).trans (E.homotopy.evalAt _)).cast rfl
    (E.movedMap_couponBase c).symm

omit [PathConnectedSpace X] in
theorem pathClass_pulledArcTrack (γ' : ∀ z, Path x z) (a : (bandGraph Q).Arc) :
    pathClass φ γ' (E.pulledArcTrack τ a) = pathClass φ γ' (bandArcTrack Q τ a) := by
  obtain ⟨b, rfl⟩ := exists_bandArc Q a
  rw [← E.pathClass_arcTrack_move τ γ' b, ← E.arc_index b, ← pathClass_trans]
  exact pathClass_eq_of_apply_eq φ γ' _ _ fun _ => rfl

omit [PathConnectedSpace X] in
theorem pathClass_pulledCouponTrack (γ' : ∀ z, Path x z) (c : Fin (bandGraph Q).coupons) :
    pathClass φ γ' (E.pulledCouponTrack τ c) = pathClass φ γ' (bandCouponTrack Q τ c) := by
  rw [← E.pathClass_couponTrack_move τ γ' c, ← pathClass_trans]
  exact pathClass_eq_of_apply_eq φ γ' _ _ fun _ => rfl

/-- The band filling of the given presentation with the tracks pulled back. -/
abbrev pulledBandFilling : Filling S φ :=
  retrackedFilling (bandFilling Q τ γ hγ B hB) (E.pulledArcTrack τ) (E.pulledCouponTrack τ)
    (E.pathClass_pulledArcTrack τ) (E.pathClass_pulledCouponTrack τ)

variable (hBB' : ∀ c, B' (E.component c) = B c)

/-- **The band filling is an image in the moved one.** -/
def graphImage : (E.pulledBandFilling τ γ hγ hB).GraphImage (E.movedBandFilling τ γ hγ hB')
    E.move where
  index := E.index
  index_injective := E.index_injective
  size_eq := E.size_index
  perm_eq a := by
    obtain ⟨b, rfl⟩ := exists_bandArc Q a
    show (bandLayout E.pres).next ⟨E.index _, _⟩ =
      ⟨E.index ((bandLayout Q).next (bandArc Q b)).1, Fin.cast _ ((bandLayout Q).next _).2⟩
    rw [E.arc_index, bandLayout_next, bandLayout_next]
    refine Eq.trans ?_ (E.arc_index _).symm
    rcases b with a | c
    · exact congrArg (fun a => bandArc E.pres (.inl a)) (ρ.image.perm_eq a)
    · rfl
  coupon_eq c q hq := E.coupon_move c q hq
  arc_eq a q hq := by
    obtain ⟨b, rfl⟩ := exists_bandArc Q a
    rw [E.arc_index]
    exact E.arc_move b q hq
  map_eq w h h' := E.movedMap_move w h h'
  arcTrack_eq _ _ := rfl
  couponTrack_eq _ _ := rfl
  colour_eq a := by
    obtain ⟨b, rfl⟩ := exists_bandArc Q a
    show bandColour E.pres B' ⟨E.index _, _⟩ = bandColour Q B _
    rw [E.arc_index, bandColour_bandArc, bandColour_bandArc]
    rcases b with a | c
    · exact ρ.image.colour_eq a
    · exact hBB' c
  hom_eq c := E.bandHom_index τ γ hγ hBB' c

omit [PathConnectedSpace X] in
/-- A coupon outside the image is an old coupon outside that of the refinement. -/
theorem exists_castAdd_of_notMem {d : Fin (bandGraph E.pres).coupons} (hd : d ∉ range E.index) :
    ∃ d', d = Fin.castAdd E.pres.components d' ∧ d' ∉ range ρ.image.index := by
  induction d using Fin.addCases with
  | left d' =>
    refine ⟨d', rfl, ?_⟩
    rintro ⟨c, rfl⟩
    exact hd ⟨_, E.index_left c⟩
  | right c =>
    exact (hd ⟨Fin.natAdd P.graph.coupons (E.component.symm c),
      (E.index_right _).trans (by rw [Equiv.apply_symm_apply])⟩).elim

include hγ in
/-- **The arcs outside the image have the degree one.** -/
theorem degree_eq_one (a : (bandGraph E.pres).Arc) (ha : a.1 ∉ range E.index) :
    (E.movedBandFilling τ γ hγ hB').colouring.degree a = 1 := by
  obtain ⟨b, rfl⟩ := exists_bandArc E.pres a
  obtain ⟨d, hd, hd'⟩ := E.exists_castAdd_of_notMem ha
  rcases b with ⟨c, i⟩ | c
  · obtain rfl : c = d := Fin.castAdd_injective _ _ hd
    exact (trackDegree_old E.pres (E.track τ) γ hγ ⟨c, i⟩).trans
      (ρ.degree_eq_one ⟨c, i⟩ hd')
  · have h := congrArg Fin.val hd
    simp only [bandArc, Fin.val_castAdd, Fin.val_natAdd] at h
    omega

include hγ in
/-- **The coupons outside the image are units.** -/
theorem isUnitCoupon (d : Fin (bandGraph E.pres).coupons) (hd : d ∉ range E.index) :
    IsUnitCoupon S (E.movedBandFilling τ γ hγ hB') d := by
  obtain ⟨d, rfl, hd'⟩ := E.exists_castAdd_of_notMem hd
  clear hd
  obtain ⟨h, h', e⟩ := ρ.hom_eq_unit d hd'
  have hV : ∀ a : ρ.graph.Arc,
      bandColour E.pres B' (bandArc E.pres (.inl a)) = ρ.colouring.colour a := fun a =>
    bandColour_bandArc E.pres B' (.inl a)
  have hmap : ∀ {r : List (G × ρ.graph.Arc)} {r' : List (G × (bandGraph E.pres).Arc)},
      r' = r.map (Prod.map id fun a => bandArc E.pres (.inl a)) →
      (∀ a ∈ r, ρ.colouring.colour a.2 = 𝟙_ C) →
      ∀ a ∈ r', bandColour E.pres B' a.2 = 𝟙_ C := fun hr hu a ha => by
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 (hr ▸ ha)
    exact (hV b.2).trans (hu b hb)
  exact ⟨hmap (bandInputs_old E.pres (E.track τ) γ hγ d) h,
    hmap (bandOutputs_old E.pres (E.track τ) γ hγ d) h',
    eq_rowUnitIso_of_map S _ hV (bandInputs_old E.pres (E.track τ) γ hγ d)
      (bandOutputs_old E.pres (E.track τ) γ hγ d) _ _ h h'
      ((bandHom_old E.pres (E.track τ) γ hγ B' d).trans (by rw [e]; rfl))⟩

end BandExtension

/-- **The band filling of a presentation inside that of a refinement.**  A refinement of a
presented closed filling has a presentation with a link of the same signature and tracks of its
bands of the same degrees, such that the band filling of the given presentation, with tracks of
the same classes, is an image of units in that of the new one with the map moved. -/
theorem exists_bandImage [PathConnectedSpace X] (Q : SurgeryPresentation P) (ρ : Refinement P)
    (h : IsEmpty P.surface.M) (hpos : 0 < ρ.graph.coupons + Q.components)
    (γ : ∀ z, Path x z) (hγ : γ x = Path.refl x)
    (τ : ∀ c : Fin Q.components,
      Path x (bandMap Q ((bandGraph Q).couponBase (Fin.natAdd P.graph.coupons c)))) :
    ∃ (Qu : SurgeryPresentation ρ.toFilling) (e : Fin Q.components ≃ Fin Qu.components)
      (τu : ∀ c : Fin Qu.components,
        Path x (bandMap Qu ((bandGraph Qu).couponBase (Fin.natAdd ρ.graph.coupons c))))
      (Ξ : sphereBare.W ≃ₘ⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ sphereBare.W)
      (g : C(↥(bandGraph Qu).supportᶜ, X)) (H : (bandMap Qu).Homotopy g),
      sphereBare.orientation.toOrientation.Preserves sphereBare.orientation.toOrientation Ξ ∧
      linkSignature Qu = linkSignature Q ∧
      (∀ c, trackDegree φ (bandMap Qu) (bandArcTrack Qu τu) (bandArc Qu (.inr (e c))) =
        trackDegree φ (bandMap Q) (bandArcTrack Q τ) (bandArc Q (.inr c))) ∧
      ∀ B hB Bu hBu, (∀ c, Bu (e c) = B c) → ∃ A T hA hT,
        ∃ im : (retrackedFilling (bandFilling Q τ γ hγ B hB) A T hA hT).GraphImage
          (movedFilling (bandFilling Qu τu γ hγ Bu hBu) (g := g) (fun p => p.elim) H) Ξ,
        (∀ a : (bandGraph Qu).Arc, a.1 ∉ range im.index →
          (movedFilling (bandFilling Qu τu γ hγ Bu hBu) (g := g)
            (fun p => p.elim) H).colouring.degree a = 1) ∧
        ∀ d ∉ range im.index, IsUnitCoupon S
          (movedFilling (bandFilling Qu τu γ hγ Bu hBu) (g := g) (fun p => p.elim) H) d := by
  obtain ⟨E⟩ := nonempty_bandExtension Q ρ h hpos
  exact ⟨E.pres, E.component, E.track τ, E.move, E.movedMap, E.homotopy, E.move_preserves,
    E.linkSignature_eq, E.trackDegree_track τ γ hγ, fun B hB Bu hBu hBB' =>
      ⟨_, _, _, _, E.graphImage τ γ hγ hB hBu hBB', E.degree_eq_one τ γ hγ hBu,
        E.isUnitCoupon τ γ hγ hBu⟩⟩

end ShortProofs.SurgeryHQFT

end
