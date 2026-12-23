/-
Charts of the double branched covering at the branch plane.
-/
import Canon.Lemmas.CassonGordon.SliceCover.BranchedCompletion
import Canon.Lemmas.CassonGordon.SliceCover.HomologyLoop
import Canon.Lemmas.CassonGordon.SliceCover.PlaneComplement
import Canon.Lemmas.CassonGordon.SliceCover.SquareModel

/-!
# Charts at the branch plane

Let `p` be a connected covering with two sheets of the complement of a flat plane `Z` in an
acyclic space.  Over a small punctured tube its total space is connected, the tube carrying the
first homology; since the punctured tube has infinite cyclic first homology the covering is the
squaring model there, so the completion of `p` is near each point of `Z` an open subset of
`(ℝ × ℝ) × ℂ` with projection `(b, w) ↦ e (b, w²)`.

## Main result

* `CassonGordon.exists_branchChart`
-/

open Set Metric TopManifold Topology SingularHomology CategoryTheory AlgebraicTopology

namespace CassonGordon

variable {X : Type} [TopologicalSpace X] [LocallyPathConnectedSpace X] {f : ℝ × ℝ → X}
  (hf : IsClosedEmbedding f) (hflat : ∀ q, HasFlatChartAt 4 2 (range f) (f q))
  (hX : IsAcyclic (ModuleCat.of ℤ ℤ) (univ : Set X))
  {E : Type} [TopologicalSpace E] [PathConnectedSpace E] {p : E → ↥(range f)ᶜ}
  (hp : IsCoveringMap p) (h2 : ∀ x, Nat.card (p ⁻¹' {x}) = 2)

include hf hflat hX hp h2 in
/-- Over a punctured tube the covering is the squaring model. -/
theorem exists_homeomorph_squareModel
    {e : OpenPartialHomeomorph ((ℝ × ℝ) × EuclideanSpace ℝ (Fin 2)) X}
    (he : ∀ p ∈ e.source, (e p ∈ range f ↔ p.2 = 0) ∧ (p.2 = 0 → e p = f p.1))
    {q : ℝ × ℝ} {r : ℝ} (hr : 0 < r)
    (hsub : ball q r ×ˢ ball (0 : EuclideanSpace ℝ (Fin 2)) r ⊆ e.source) :
    ∃ φ : ↥(ball q r) × ↥(planeSq ⁻¹' (ball (0 : EuclideanSpace ℝ (Fin 2)) r \ {0})) ≃ₜ
        ↥(p ⁻¹' (Subtype.val ⁻¹' (e '' (ball q r ×ˢ ball 0 r)))),
      ∀ a, ((p (φ a)) : X) = e (a.1, planeSq a.2) := by
  set B := e '' (ball q r ×ˢ ball 0 r) with hB
  set S : Set ↥(range f)ᶜ := Subtype.val ⁻¹' B with hS
  let j : ↥(B \ range f) ≃ₜ ↥S :=
    { toFun := fun x => ⟨⟨x.1, x.2.2⟩, x.2.1⟩
      invFun := fun x => ⟨x.1.1, x.2, x.1.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  have : ContractibleSpace ↥(ball q r) :=
    (convex_ball q r).contractibleSpace ⟨q, mem_ball_self hr⟩
  obtain ⟨hpcW, ⟨ew⟩, -⟩ := FoxMilnor.punctured_product_homology ↥(ball q r) hr
  let θ := (puncturedTubeHomeomorph he hsub).trans j
  have : PathConnectedSpace ↥S := θ.surjective.pathConnectedSpace θ.continuous
  have : PathConnectedSpace ↥(B \ range f) :=
    (puncturedTubeHomeomorph he hsub).surjective.pathConnectedSpace
      (puncturedTubeHomeomorph he hsub).continuous
  have : PathConnectedSpace ↥(range f)ᶜ :=
    isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_compl_range_plane hf hflat hX)
  have hSo : IsOpen S :=
    (e.isOpen_image_of_subset_source (isOpen_ball.prod isOpen_ball) hsub).preimage
      continuous_subtype_val
  have : LocallyPathConnectedSpace ↥(range f)ᶜ :=
    hf.isClosed_range.isOpen_compl.locallyPathConnectedSpace
  have : LocallyPathConnectedSpace ↥S := hSo.locallyPathConnectedSpace
  -- the preimage of the punctured tube is connected
  let g : C(↥(B \ range f), ↥(range f)ᶜ) :=
    ⟨fun x => ⟨x.1, x.2.2⟩, continuous_subtype_val.subtype_mk _⟩
  have hg : range g = S := by
    ext x
    exact ⟨fun ⟨y, hy⟩ => hy ▸ y.2.1, fun hx => ⟨⟨x.1, hx, x.2⟩, rfl⟩⟩
  have hpre : IsPathConnected (p ⁻¹' S) := hg ▸ isPathConnected_preimage_range hp h2 g
    (bijective_incl_puncturedTube (ModuleCat.of ℤ ℤ) hf hflat hX he hr hsub 1).2
  have : PathConnectedSpace ↥(p ⁻¹' S) := isPathConnected_iff_pathConnectedSpace.1 hpre
  have := pathConnectedSpace_preimage_planeSq hr
  -- two connected coverings with two sheets of a space with infinite cyclic first homology
  obtain ⟨x⟩ := (inferInstance : Nonempty ↥S)
  have hH : ∀ χ χ' : FundamentalGroup ↥S x →* Multiplicative (ZMod 2), χ ≠ 1 → χ' ≠ 1 → χ = χ' :=
    fun _ _ => monoidHom_zmod_two_eq_of_addEquiv_int x
      ((singularHomologyLinearEquivOfHomeomorph (ModuleCat.of ℤ ℤ) 1 θ).symm.toAddEquiv.trans ew)
  have hcard₁ : Nat.card ((θ ∘ squareModel ↥(ball q r) r) ⁻¹' {x}) = 2 := by
    refine Eq.trans ?_ (natCard_preimage_squareModel ↥(ball q r) r (θ.symm x))
    refine Nat.card_congr (Equiv.subtypeEquivRight fun a => ?_)
    exact ⟨fun h => (θ.symm_apply_apply _).symm.trans (congrArg θ.symm h),
      fun h => (congrArg θ h).trans (θ.apply_symm_apply x)⟩
  have hcard₂ : Nat.card (S.restrictPreimage p ⁻¹' {x}) = 2 := by
    rw [← h2 x.1]
    exact Nat.card_congr ⟨fun a => ⟨a.1.1, congrArg Subtype.val a.2⟩,
      fun a => ⟨⟨a.1, by rw [mem_preimage, show p a.1 = x.1 from a.2]; exact x.2⟩, Subtype.ext a.2⟩,
      fun _ => rfl, fun _ => rfl⟩
  obtain ⟨φ, hφ⟩ := ((isCoveringMap_squareModel ↥(ball q r) r).homeomorph_comp θ)
    |>.exists_homeomorph_of_card_fiber_eq_two (hp.restrictPreimage S) hcard₁ hcard₂ hH
  exact ⟨φ, fun a => congrArg (fun y : ↥S => (y.1 : X)) (hφ a)⟩

/-- The part of the chart domain off the axis, in the chart domain. -/
def offAxis {q : ℝ × ℝ} {r : ℝ}
    (a : ↥(ball q r) × ↥(planeSq ⁻¹' (ball (0 : EuclideanSpace ℝ (Fin 2)) r \ {0}))) :
    ↥(ball q r ×ˢ (planeSq ⁻¹' ball (0 : EuclideanSpace ℝ (Fin 2)) r)) :=
  ⟨(a.1.1, a.2.1), a.1.2, a.2.2.1⟩

/-- A point of the chart domain is on the axis or off it. -/
theorem eq_zero_or_exists_offAxis {q : ℝ × ℝ} {r : ℝ}
    (y : ↥(ball q r ×ˢ (planeSq ⁻¹' ball (0 : EuclideanSpace ℝ (Fin 2)) r))) :
    y.1.2 = 0 ∨ ∃ a, offAxis a = y :=
  (em (y.1.2 = 0)).imp id fun h =>
    ⟨(⟨y.1.1, y.2.1⟩, ⟨y.1.2, y.2.2, fun h0 => h ((planeSq_eq_zero_iff _).1 h0)⟩), rfl⟩

theorem offAxis_ne_zero {q : ℝ × ℝ} {r : ℝ}
    (a : ↥(ball q r) × ↥(planeSq ⁻¹' (ball (0 : EuclideanSpace ℝ (Fin 2)) r \ {0}))) :
    (offAxis a).1.2 ≠ 0 :=
  fun h => a.2.2.2 ((planeSq_eq_zero_iff _).2 h)

theorem isOpenEmbedding_offAxis (q : ℝ × ℝ) (r : ℝ) :
    IsOpenEmbedding (offAxis (q := q) (r := r)) := by
  refine .of_comp _ (IsOpen.isOpenEmbedding_subtypeVal
    (isOpen_ball.prod (isOpen_ball.preimage continuous_planeSq))) ?_
  exact (isOpen_ball.isOpenEmbedding_subtypeVal).prodMap
    (((isOpen_ball.sdiff isClosed_singleton).preimage
      continuous_planeSq).isOpenEmbedding_subtypeVal)

include hf hflat hX hp h2 in
/-- The map of the chart domain into the completion. -/
theorem exists_branchChartMap {q : ℝ × ℝ} {r : ℝ} (hr : 0 < r)
    {e : OpenPartialHomeomorph ((ℝ × ℝ) × EuclideanSpace ℝ (Fin 2)) X}
    (he : ∀ p ∈ e.source, (e p ∈ range f ↔ p.2 = 0) ∧ (p.2 = 0 → e p = f p.1))
    (hsub : ball q r ×ˢ ball (0 : EuclideanSpace ℝ (Fin 2)) r ⊆ e.source) :
    ∃ (g : ↥(ball q r ×ˢ (planeSq ⁻¹' ball (0 : EuclideanSpace ℝ (Fin 2)) r)) → Completion p)
      (φ' : ↥(ball q r) × ↥(planeSq ⁻¹' (ball (0 : EuclideanSpace ℝ (Fin 2)) r \ {0})) → E),
      IsOpenEmbedding φ' ∧ (∀ a, g (offAxis a) = Completion.ofCover (φ' a)) ∧
      (∀ y, y.1.2 = 0 → g y = Completion.ofBranch ⟨f y.1.1, mem_range_self _⟩) ∧
      (∀ a, (p (φ' a) : X) = e (a.1, planeSq a.2)) ∧
      ∀ b : E, (p b : X) ∈ e '' (ball q r ×ˢ ball 0 r) → ∃ a, φ' a = b := by
  classical
  obtain ⟨φ, hφ⟩ := exists_homeomorph_squareModel hf hflat hX hp h2 he hr hsub
  let φ' : ↥(ball q r) × ↥(planeSq ⁻¹' (ball (0 : EuclideanSpace ℝ (Fin 2)) r \ {0})) → E :=
    fun a => (φ a).1
  refine ⟨fun y => if h : y.1.2 = 0 then Completion.ofBranch ⟨f y.1.1, mem_range_self _⟩
    else Completion.ofCover (φ' (⟨y.1.1, y.2.1⟩,
      ⟨y.1.2, y.2.2, fun h0 => h ((planeSq_eq_zero_iff _).1 h0)⟩)), φ', ?_, fun a => ?_,
    fun y h => dif_pos h, hφ, fun b hb => ?_⟩
  · exact ((((e.isOpen_image_of_subset_source (isOpen_ball.prod isOpen_ball) hsub).preimage
      continuous_subtype_val).preimage hp.continuous).isOpenEmbedding_subtypeVal).comp
        φ.isOpenEmbedding
  · exact dif_neg (offAxis_ne_zero a)
  · obtain ⟨a, ha⟩ := φ.surjective ⟨b, hb⟩
    exact ⟨a, congrArg Subtype.val ha⟩

include hf hflat hX hp h2 in
/-- **Charts at the branch plane.**  Every point of the plane has in the completion of the
covering a neighbourhood with coordinates `(b, w)` in which the projection is `(b, w) ↦ e (b, w²)`,
`e` a tube of the plane; and it is the whole preimage of the tube. -/
theorem exists_branchChart (q : ℝ × ℝ) :
    ∃ (e : OpenPartialHomeomorph ((ℝ × ℝ) × EuclideanSpace ℝ (Fin 2)) X) (r : ℝ)
      (g : ↥(ball q r ×ˢ (planeSq ⁻¹' ball (0 : EuclideanSpace ℝ (Fin 2)) r)) → Completion p),
      0 < r ∧ ball q r ×ˢ ball (0 : EuclideanSpace ℝ (Fin 2)) r ⊆ e.source ∧
      (∀ p ∈ e.source, (e p ∈ range f ↔ p.2 = 0) ∧ (p.2 = 0 → e p = f p.1)) ∧
      IsOpenEmbedding g ∧ (∀ y, Completion.proj (g y) = e (y.1.1, planeSq y.1.2)) ∧
      range g = Completion.proj ⁻¹' (e '' (ball q r ×ˢ ball 0 r)) := by
  obtain ⟨e, r, hr, hsub, he⟩ := exists_tube_square hf hflat q
  obtain ⟨g, φ', hφ'e, hgι, hbranch, hφ, hφsurj⟩ :=
    exists_branchChartMap hf hflat hX hp h2 (q := q) hr he hsub
  set ι := offAxis (q := q) (r := r)
  have hιe : IsOpenEmbedding ι := isOpenEmbedding_offAxis q r
  have hcase := eq_zero_or_exists_offAxis (q := q) (r := r)
  have hproj : ∀ y, Completion.proj (g y) = e (y.1.1, planeSq y.1.2) := by
    intro y
    rcases hcase y with h | ⟨a, rfl⟩
    · rw [hbranch y h, Completion.proj_ofBranch, h, (planeSq_eq_zero_iff 0).2 rfl]
      exact ((he (y.1.1, 0) (hsub ⟨y.2.1, mem_ball_self hr⟩)).2 rfl).symm
    · rw [hgι]
      exact hφ a
  have hon' : ∀ y, Completion.proj (g y) ∈ range f → y.1.2 = 0 := fun y hy => by
    rw [hproj] at hy
    exact (planeSq_eq_zero_iff _).1 ((he (y.1.1, planeSq y.1.2) (hsub ⟨y.2.1, y.2.2⟩)).1.1 hy)
  -- every point over a small product comes from the chart
  have hsurj : ∀ u : Completion p, ∀ z ∈ ball q r, ∀ v ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) r,
      e (z, v) = Completion.proj u → ∃ y, g y = u ∧ y.1.1 = z ∧ planeSq y.1.2 = v := by
    intro u z hz v hv huv
    by_cases hv0 : v = 0
    · subst hv0
      rw [(he (z, 0) (hsub ⟨hz, hv⟩)).2 rfl] at huv
      have hY : (z, (0 : ℂ)) ∈ ball q r ×ˢ (planeSq ⁻¹' ball (0 : EuclideanSpace ℝ (Fin 2)) r) :=
        ⟨hz, by rw [mem_preimage, (planeSq_eq_zero_iff 0).2 rfl]; exact hv⟩
      refine ⟨⟨(z, 0), hY⟩, ?_, rfl, (planeSq_eq_zero_iff 0).2 rfl⟩
      rw [hbranch _ rfl, Completion.eq_ofBranch_of_proj_mem (u := u) (huv ▸ mem_range_self z)]
      exact congrArg Completion.ofBranch (Subtype.ext huv)
    · have hu : Completion.proj u ∉ range f := fun h =>
        hv0 ((he (z, v) (hsub ⟨hz, hv⟩)).1.1 (huv ▸ h))
      obtain ⟨b, rfl⟩ := Completion.exists_ofCover_of_proj_notMem hu
      obtain ⟨a, hab⟩ := hφsurj b ⟨(z, v), ⟨hz, hv⟩, huv⟩
      have h2 : ((a.1 : ℝ × ℝ), planeSq a.2) = (z, v) := by
        have ha' : ((a.1 : ℝ × ℝ), planeSq a.2) ∈
            ball q r ×ˢ ball (0 : EuclideanSpace ℝ (Fin 2)) r :=
          ⟨a.1.2, a.2.2.1⟩
        have hzv : (z, v) ∈ ball q r ×ˢ ball (0 : EuclideanSpace ℝ (Fin 2)) r := ⟨hz, hv⟩
        refine e.injOn (hsub ha') (hsub hzv) ?_
        rw [← hφ a, hab, huv]
        rfl
      exact ⟨ι a, by rw [hgι, hab], congrArg Prod.fst h2, congrArg Prod.snd h2⟩
  have hinj : Function.Injective g := by
    intro y y' h
    rcases hcase y with h0 | ⟨a, rfl⟩
    · rcases hcase y' with h0' | ⟨a', rfl⟩
      · rw [hbranch y h0, hbranch y' h0'] at h
        exact Subtype.ext (Prod.ext (hf.injective (congrArg Subtype.val (Sum.inr.inj h)))
          (h0.trans h0'.symm))
      · rw [hbranch y h0, hgι] at h
        exact absurd h Sum.inr_ne_inl
    · rcases hcase y' with h0' | ⟨a', rfl⟩
      · rw [hgι, hbranch y' h0'] at h
        exact absurd h Sum.inl_ne_inr
      · rw [hgι, hgι] at h
        rw [hφ'e.injective (Completion.ofCover_injective h)]
  have hgpre : ∀ W : Set E, g ⁻¹' (Completion.ofCover '' W) = ι '' (φ' ⁻¹' W) := by
    intro W
    ext y
    constructor
    · rintro ⟨b, hb, hby⟩
      rcases hcase y with h0 | ⟨a, rfl⟩
      · rw [hbranch y h0] at hby
        exact absurd hby Sum.inl_ne_inr
      · rw [hgι] at hby
        exact ⟨a, show φ' a ∈ W from Completion.ofCover_injective hby ▸ hb, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨φ' a, ha, (hgι a).symm⟩
  refine ⟨e, r, g, hr, hsub, he, ?_, hproj, ?_⟩
  · refine Completion.isOpenEmbedding_of_cover hinj ?_ (fun W hW => ?_) (fun O hO => ?_)
      fun y hy O hO hyO => ?_
    · refine Continuous.congr ?_ fun y => (hproj y).symm
      exact e.continuousOn.comp_continuous ((continuous_fst.comp continuous_subtype_val).prodMk
        (continuous_planeSq.comp (continuous_snd.comp continuous_subtype_val)))
        fun y => hsub (show (y.1.1, planeSq y.1.2) ∈ ball q r ×ˢ ball 0 r from ⟨y.2.1, y.2.2⟩)
    · rw [hgpre]
      exact hιe.isOpenMap _ (hW.preimage hφ'e.continuous)
    · have h : g '' O ∩ range Completion.ofCover =
          Completion.ofCover '' (φ' '' (ι ⁻¹' O)) := by
        ext u
        constructor
        · rintro ⟨⟨y, hy, rfl⟩, b, hb⟩
          rcases hcase y with h0 | ⟨a, rfl⟩
          · rw [hbranch y h0] at hb
            exact absurd hb Sum.inl_ne_inr
          · exact ⟨φ' a, ⟨a, hy, rfl⟩, (hgι a).symm⟩
        · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
          exact ⟨⟨ι a, ha, hgι a⟩, φ' a, rfl⟩
      rw [h]
      exact Completion.isOpen_image_ofCover (hφ'e.isOpenMap _ (hO.preimage hιe.continuous))
    · have h0 : y.1.2 = 0 := hon' y hy
      obtain ⟨O', hO', rfl⟩ := isOpen_induced_iff.1 hO
      obtain ⟨ε, hε, hεO⟩ := Metric.isOpen_iff.1 hO' _ hyO
      set δ := min r (ε ^ 2) with hδ
      have hδ0 : 0 < δ := lt_min hr (by positivity)
      set T := (ball q r ∩ ball y.1.1 ε) ×ˢ ball (0 : EuclideanSpace ℝ (Fin 2)) δ with hT
      have hTs : T ⊆ e.source :=
        (prod_mono inter_subset_left (ball_subset_ball (min_le_left _ _))).trans hsub
      refine ⟨e '' T, (e.isOpen_image_of_subset_source
        ((isOpen_ball.inter isOpen_ball).prod isOpen_ball) hTs).mem_nhds ?_, ?_⟩
      · exact ⟨(y.1.1, planeSq y.1.2), ⟨⟨y.2.1, mem_ball_self hε⟩, by
          rw [h0, (planeSq_eq_zero_iff 0).2 rfl]; exact mem_ball_self hδ0⟩, (hproj y).symm⟩
      · rintro u ⟨⟨z, v⟩, ⟨⟨hz, hzε⟩, hv⟩, huv⟩
        obtain ⟨y', hy', hy'z, hy'v⟩ :=
          hsurj u z hz v (ball_subset_ball (min_le_left _ _) hv) huv
        refine ⟨y', hεO ?_, hy'⟩
        rw [mem_ball, Prod.dist_eq, max_lt_iff]
        refine ⟨hy'z.symm ▸ hzε, ?_⟩
        rw [h0, dist_zero_right]
        have h3 : ‖y'.1.2‖ ^ 2 < ε ^ 2 := by
          rw [← norm_planeSq, hy'v]
          exact (mem_ball_zero_iff.1 hv).trans_le (min_le_right _ _)
        exact lt_of_pow_lt_pow_left₀ 2 hε.le h3
  · refine subset_antisymm ?_ fun u hu => ?_
    · rintro _ ⟨y, rfl⟩
      exact ⟨(y.1.1, planeSq y.1.2), ⟨y.2.1, y.2.2⟩, (hproj y).symm⟩
    · obtain ⟨⟨z, v⟩, ⟨hz, hv⟩, huv⟩ := hu
      obtain ⟨y, hy, -⟩ := hsurj u z hz v hv huv
      exact ⟨y, hy⟩

end CassonGordon
