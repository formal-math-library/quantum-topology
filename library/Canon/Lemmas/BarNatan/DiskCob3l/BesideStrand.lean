/-
Cobordisms between closed curves, beside a strand.
-/
import Canon.Lemmas.BarNatan.ArcPicture.HoleBesideStrand
import Canon.Lemmas.BarNatan.DiskCob3.AddDisc
import Canon.Lemmas.BarNatan.DiskCob3.PlugInterchange
import Canon.Lemmas.BarNatan.DiskCob3.RadialStretch
import Canon.Lemmas.BarNatan.DiskCob3l.PlacedForget
import Canon.Lemmas.BarNatan.DiskCob3l.Splits

/-!
# Cobordisms beside a strand

A combination of cobordisms between smoothings without boundary points can be put beside a strand.
If one of the two smoothings is not empty, nothing is lost: the strand can be closed to a circle,
which splits off the smoothing and dies.

## Main results

* `BarNatan.DiskCob3l.eq_zero_of_plug_eq_zero`: a combination that is zero beside a strand is zero.
* `BarNatan.DiskCob3l.injective_forget_zero_map`: so forgetting the embedding is faithful for closed
  curves if it is faithful for two boundary points, unless both ends are empty.
-/

open Set Metric Topology CategoryTheory

noncomputable section

namespace BarNatan

namespace DiskCob3

open EmbeddedCob3 (curtain)

variable {B B₀ : Set ℂ} {g : ℂ ≃ₜ ℂ} {R R' E : Set ℂ} {S₀ T₀ : DiskCob3 B₀}
  {S S' T T' : DiskCob3 B}

/-- A plugged cobordism commutes with the death of a circle. -/
theorem plug_comp_death (hS : Plugs g R S₀ S) (hT : Plugs g R T₀ T) (hS' : Plugs g R' S₀ S')
    (hT' : Plugs g R' T₀ T') (h : AddsDisc S S' E) (h' : AddsDisc T T' E)
    (hE : Disjoint (g '' closedBall 0 1) E) (f : S₀ ⟶ T₀) :
    plug hS' hT' f ≫ h'.death = h.death ≫ plug hS hT f :=
  plug_comp_homMk hS' hT' hS hT h.isClosed hE h.isCobordism_death h'.isCobordism_death
    h.isVerticalOff_death h'.isVerticalOff_death (fun _ hz _ => or_congr_left
      (iff_of_false (fun h1 => disjoint_right.1 h.disjoint hz h1.1)
        fun h1 => disjoint_right.1 h'.disjoint hz h1.1)) f

/-- A plugged cobordism commutes with the birth of a circle. -/
theorem plug_comp_birth (hS : Plugs g R S₀ S) (hT : Plugs g R T₀ T) (hS' : Plugs g R' S₀ S')
    (hT' : Plugs g R' T₀ T') (h : AddsDisc S S' E) (h' : AddsDisc T T' E)
    (hE : Disjoint (g '' closedBall 0 1) E) (f : S₀ ⟶ T₀) :
    plug hS hT f ≫ h'.birth = h.birth ≫ plug hS' hT' f :=
  plug_comp_homMk hS hT hS' hT' h.isClosed hE h.isCobordism_birth h'.isCobordism_birth
    h.isVerticalOff_birth h'.isVerticalOff_birth (fun _ hz _ => or_congr_left
      (iff_of_false (fun h1 => disjoint_right.1 h.disjoint hz h1.1)
        fun h1 => disjoint_right.1 h'.disjoint hz h1.1)) f

/-- A smoothing without boundary points does not come near the boundary of the disc. -/
theorem exists_curve_subset_closedBall (S : DiskCob3 ∅) : ∃ r < 1, S.curve ⊆ closedBall 0 r := by
  obtain ⟨r, hr, h⟩ := exists_radial S
  refine ⟨r, hr, fun z hz => mem_closedBall_zero_iff.2 (not_lt.1 fun h1 => ?_)⟩
  obtain ⟨b, hb, -⟩ := (h z h1 (mem_closedBall_zero_iff.1 (S.subset_closedBall hz))).1 hz
  exact hb

/-- A cobordism without boundary points does not come near the wall. -/
theorem IsCobordism.exists_subset_closedBall {S T : DiskCob3 ∅} {C : Set (ℂ × ℝ)}
    (hC : IsCobordism S T C) : ∃ r < 1, ∀ p ∈ C, p.1 ∈ closedBall 0 r := by
  obtain ⟨r, hr, h⟩ := hC.exists_radial
  refine ⟨r, hr, fun p hp => mem_closedBall_zero_iff.2 (not_lt.1 fun h1 => ?_)⟩
  obtain ⟨h2, h3, h4⟩ := EmbeddedCob3.mem_solidCylinder.1 (hC.subset_solidCylinder hp)
  obtain ⟨b, hb, -⟩ := (h p.1 p.2 h1 h2 h3 h4).1 hp
  exact hb

end DiskCob3

namespace DiskCob3l

open DiskCob3

variable {B : Set ℂ}

/-- An identity between additive maps holds for all morphisms if it holds for cobordisms. -/
theorem addMonoidHom_ext {S T : DiskCob3 B} {M : Type*} [AddCommGroup M]
    {φ ψ : ((proj B).obj S ⟶ (proj B).obj T) →+ M}
    (h : ∀ f : S ⟶ T, φ ((proj B).map f) = ψ ((proj B).map f)) : φ = ψ := by
  refine AddMonoidHom.ext fun x => ?_
  have hx : x ∈ φ.eqLocus ψ := (AddSubgroup.closure_le _).2
    (by rintro _ ⟨C, hC, rfl⟩; exact h (DiskCob3.homMk C hC)) (mem_closure_homMk x)
  exact hx

section Shrink

variable {g : ℂ ≃ₜ ℂ} {S₀ T₀ S T : DiskCob3 ∅}

/-- Making a cobordism smaller is composing it with isomorphisms. -/
theorem exists_forall_plug_eq (hS : Plugs g ∅ S₀ S) (hT : Plugs g ∅ T₀ T)
    (x : (proj ∅).obj S₀ ⟶ (proj ∅).obj T₀) : ∃ r < 1, ∀ k : ℂ ≃ₜ ℂ, EqOn k g (closedBall 0 r) →
      ∀ (hS' : Carries k S₀ S) (hT' : Carries k T₀ T), plug hS hT x =
        (proj ∅).map (traceIso hS').inv ≫ x ≫ (proj ∅).map (traceIso hT').hom := by
  have hx := mem_closure_homMk x
  induction hx using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨C, hC, rfl⟩ := hx
    obtain ⟨r, hr, h⟩ := hC.exists_subset_closedBall
    refine ⟨r, hr, fun k hk hS' hT' => ?_⟩
    have h1 : plugSurface g ∅ C = k.prodCongr (Homeomorph.refl ℝ) '' C := by
      rw [plugSurface_eq, empty_prod, union_empty]
      exact image_congr fun p hp => Prod.ext (hk (h p hp)).symm rfl
    have h2 : DiskCob3.plug hS hT (DiskCob3.homMk C hC) = move hS' hT' (DiskCob3.homMk C hC) := by
      rw [plug_homMk, hS'.isInner.isTrack_prod.move_homMk]
      simp only [h1]
    exact (plug_map hS hT _).trans ((congrArg (proj ∅).map (h2.trans (move_eq hS' hT' _))).trans
      (by rw [Functor.map_comp, Functor.map_comp]; rfl))
  | zero => exact ⟨0, one_pos, fun k _ _ _ => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨r, hr, h⟩ := hx
    obtain ⟨r', hr', h'⟩ := hy
    refine ⟨max r r', max_lt hr hr', fun k hk hS' hT' => ?_⟩
    rw [map_add, h k (hk.mono (closedBall_subset_closedBall (le_max_left r r'))) hS' hT',
      h' k (hk.mono (closedBall_subset_closedBall (le_max_right r r'))) hS' hT',
      Preadditive.add_comp, Preadditive.comp_add]
  | neg x _ hx =>
    obtain ⟨r, hr, h⟩ := hx
    refine ⟨r, hr, fun k hk hS' hT' => ?_⟩
    rw [map_neg, h k hk hS' hT', Preadditive.neg_comp, Preadditive.comp_neg]

end Shrink

/-- The homeomorphism that takes the disc to the hole beside the strand. -/
abbrev holeMap : ℂ ≃ₜ ℂ := holeBesideStrand.coordHomeomorph 0

/-- The homeomorphism that makes the disc smaller and moves the hole to its middle. -/
def recentre : ℂ ≃ₜ ℂ :=
  (Homeomorph.addRight (-2⁻¹)).trans (Homeomorph.mulLeft₀ (2⁻¹ : ℂ) (by norm_num))

theorem recentre_apply (z : ℂ) : recentre z = 2⁻¹ * (z - 2⁻¹) := by
  rw [sub_eq_add_neg]
  rfl

theorem recentre_holeMap (w : ℂ) : holeMap.trans recentre w = 8⁻¹ * w := by
  rw [Homeomorph.trans_apply, recentre_apply, show holeMap w = 1 / 2 + w / 4 from
    coord_rightHoledDisc 0 w]
  ring

/-- Up to any radius less than one, the disc is made smaller by a homeomorphism that fixes the
points near the circle. -/
theorem exists_isInner_eqOn {r : ℝ} (hr : r < 1) :
    ∃ k, IsInner k ∧ EqOn k (holeMap.trans recentre) (closedBall 0 r) := by
  have h := (isTrack_stretchTrack hr).isInner_right
  have h1 : ∀ w : ℂ, ‖w‖ ≤ r → stretch hr w = 2⁻¹ * w := fun w hw => by
    rw [stretch_apply, stretchFactor_of_le hr (by norm_num) hw]
    norm_num
  have h2 : ∀ w : ℂ, ‖w‖ ≤ r → ‖2⁻¹ * w‖ ≤ r := fun w hw => by
    rw [norm_mul]
    norm_num
    linarith [norm_nonneg w]
  refine ⟨_, (h.trans h).trans h, fun w hw => ?_⟩
  have hw' := mem_closedBall_zero_iff.1 hw
  rw [recentre_holeMap]
  change stretch hr (stretch hr (stretch hr w)) = _
  rw [h1 w hw', h1 _ (h2 w hw'), h1 _ (h2 _ (h2 w hw'))]
  ring

/-- Making combinations of cobordisms smaller is injective. -/
theorem eq_zero_of_plug_empty_eq_zero {S₀ T₀ S T : DiskCob3 ∅}
    (hS : Plugs (holeMap.trans recentre) ∅ S₀ S) (hT : Plugs (holeMap.trans recentre) ∅ T₀ T)
    {x : (proj ∅).obj S₀ ⟶ (proj ∅).obj T₀} (hx : plug hS hT x = 0) : x = 0 := by
  obtain ⟨r, hr, h⟩ := exists_forall_plug_eq hS hT x
  obtain ⟨r₁, hr₁, h₁⟩ := exists_curve_subset_closedBall S₀
  obtain ⟨r₂, hr₂, h₂⟩ := exists_curve_subset_closedBall T₀
  obtain ⟨k, hk, hk'⟩ := exists_isInner_eqOn (max_lt hr (max_lt hr₁ hr₂))
  have key : ∀ {S₀ S : DiskCob3 ∅}, Plugs (holeMap.trans recentre) ∅ S₀ S →
      S₀.curve ⊆ closedBall 0 (max r (max r₁ r₂)) → Carries k S₀ S := fun hS h =>
    ⟨hk, by rw [hS.curve_eq, empty_union, (hk'.mono h).image_eq]⟩
  have hS' := key hS (h₁.trans (closedBall_subset_closedBall
    ((le_max_left r₁ r₂).trans (le_max_right _ _))))
  have hT' := key hT (h₂.trans (closedBall_subset_closedBall
    ((le_max_right r₁ r₂).trans (le_max_right _ _))))
  rw [h k (hk'.mono (closedBall_subset_closedBall (le_max_left _ _))) hS' hT'] at hx
  have h1 := congrArg (fun y => (proj ∅).map (traceIso hS').hom ≫ y ≫
    (proj ∅).map (traceIso hT').inv) hx
  simpa [← Functor.map_comp_assoc, ← Functor.map_comp] using h1

/-- The half disc on the left of the hole. -/
def halfDisc : Set ℂ := closedBall (-4⁻¹) 2⁻¹ ∩ {z | z.re ≤ -4⁻¹}

theorem convex_halfDisc : Convex ℝ halfDisc :=
  (convex_closedBall _ _).inter (convex_halfSpace_re_le _)

theorem isClosed_halfDisc : IsClosed halfDisc :=
  isClosed_closedBall.inter (isClosed_le Complex.continuous_re continuous_const)

theorem interior_halfDisc : interior halfDisc = ball (-4⁻¹) 2⁻¹ ∩ {z | z.re < -4⁻¹} := by
  rw [halfDisc, interior_inter, interior_closedBall _ (by norm_num),
    Complex.interior_setOfPred_re_le]

theorem exists_image_closedBall_eq_halfDisc : ∃ f : ℂ ≃ₜ ℂ, f '' closedBall 0 1 = halfDisc := by
  obtain ⟨f, -, hf, -⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    convex_halfDisc ⟨-2⁻¹, by
      rw [interior_halfDisc]
      refine ⟨mem_ball_iff_norm.2 ?_, ?_⟩ <;> norm_num⟩
    (isBounded_closedBall.subset inter_subset_left)
  refine ⟨f.symm, ?_⟩
  rw [← hf, isClosed_halfDisc.closure_eq, f.image_symm, f.injective.preimage_image]

/-- The half disc is bounded by the vertical diameter, made smaller, and by a half circle. -/
theorem frontier_halfDisc : frontier halfDisc =
    sphere (-4⁻¹) 2⁻¹ ∩ {z | z.re ≤ -4⁻¹} ∪ recentre '' ⋃₀ holeBesideStrand.arcs := by
  ext z
  obtain ⟨w, rfl⟩ := recentre.surjective z
  have h1 : (recentre w).re = 2⁻¹ * w.re - 4⁻¹ := by
    rw [recentre_apply]
    simp
    ring
  have h2 : ‖recentre w - -4⁻¹‖ = 2⁻¹ * ‖w‖ := by
    rw [recentre_apply, show 2⁻¹ * (w - 2⁻¹) - -4⁻¹ = 2⁻¹ * w by ring, norm_mul]
    norm_num
  rw [frontier, isClosed_halfDisc.closure_eq, interior_halfDisc, halfDisc, mem_union,
    recentre.injective.mem_set_image, sUnion_holeBesideStrand, mem_sdiff, mem_inter_iff,
    mem_inter_iff, mem_inter_iff,
    mem_closedBall_iff_norm, mem_ball_iff_norm, mem_sphere_iff_norm, h2, mem_ofPred_eq,
    mem_ofPred_eq, h1]
  change _ ↔ _ ∨ w.re = 0 ∧ ‖w‖ ≤ 1
  grind

/-- A smoothing without boundary points can be made smaller. -/
theorem exists_plugs_empty (S₀ : DiskCob3 ∅) :
    ∃ S : DiskCob3 ∅, Plugs (holeMap.trans recentre) ∅ S₀ S := by
  let E : DiskCob3 ∅ := ⟨∅, isSmoothing_of_radial finite_empty (empty_subset _) isClosed_empty
    (empty_subset _) ⟨0, one_pos, fun z _ _ => by simp [rays]⟩ fun z hz => hz.elim⟩
  have hE : Plugs (holeMap.trans recentre) ∅ E E := by
    refine ⟨?_, empty_disjoint _, (empty_union _).symm ▸ (image_empty _).symm⟩
    rintro _ ⟨w, hw, rfl⟩
    rw [recentre_holeMap, mem_ball_zero_iff, norm_mul]
    have := mem_closedBall_zero_iff.1 hw
    norm_num
    linarith
  exact hE.exists_plugs S₀

/-- Plugging twice. -/
theorem plug_plug {B₀ B₁ : Set ℂ} {g g' : ℂ ≃ₜ ℂ} {R R' : Set ℂ} {S₀ T₀ : DiskCob3 B₀}
    {S₁ T₁ : DiskCob3 B₁} {S T : DiskCob3 B} (hS : Plugs g R S₀ S₁) (hT : Plugs g R T₀ T₁)
    (hS' : Plugs g' R' S₁ S) (hT' : Plugs g' R' T₁ T) (x : (proj B₀).obj S₀ ⟶ (proj B₀).obj T₀) :
    plug hS' hT' (plug hS hT x) = plug (hS.trans hS') (hT.trans hT') x :=
  DFunLike.congr_fun (addMonoidHom_ext (φ := (plug hS' hT').comp (plug hS hT)) fun f =>
    (congrArg _ (plug_map hS hT f)).trans ((plug_map hS' hT' _).trans
      ((congrArg _ (DiskCob3.plug_plug hS' hT' hS hT f)).trans (plug_map _ _ f).symm))) x

/-- An identity between plugged cobordisms and two others holds for all plugged combinations of
cobordisms. -/
theorem plug_comp_map {B₀ : Set ℂ} {g : ℂ ≃ₜ ℂ} {R R' : Set ℂ} {S₀ T₀ : DiskCob3 B₀}
    {S T S' T' : DiskCob3 B} {hS : Plugs g R S₀ S} {hT : Plugs g R T₀ T} {hS' : Plugs g R' S₀ S'}
    {hT' : Plugs g R' T₀ T'} {u : T ⟶ T'} {v : S ⟶ S'}
    (h : ∀ f, DiskCob3.plug hS hT f ≫ u = v ≫ DiskCob3.plug hS' hT' f)
    (x : (proj B₀).obj S₀ ⟶ (proj B₀).obj T₀) :
    plug hS hT x ≫ (proj B).map u = (proj B).map v ≫ plug hS' hT' x :=
  DFunLike.congr_fun (addMonoidHom_ext
    (φ := (Preadditive.rightComp _ ((proj B).map u)).comp (plug hS hT))
    (ψ := (Preadditive.leftComp _ ((proj B).map v)).comp (plug hS' hT')) fun f => by
      change plug hS hT ((proj B₀).map f) ≫ (proj B).map u =
        (proj B).map v ≫ plug hS' hT' ((proj B₀).map f)
      rw [plug_map, plug_map, ← Functor.map_comp, ← Functor.map_comp, h]) x

/-- **Cobordisms beside a strand**: a combination of cobordisms between two smoothings without
boundary points, one of which is not empty, is zero if it is zero beside a strand. -/
theorem eq_zero_of_plug_eq_zero {B₀ : Set ℂ} (hB₀ : B₀ = ∅) {S₀ T₀ : DiskCob3 B₀} {S T : DiskCob3 B}
    (hS : Plugs holeMap (⋃₀ holeBesideStrand.arcs) S₀ S)
    (hT : Plugs holeMap (⋃₀ holeBesideStrand.arcs) T₀ T)
    (hne : S₀.curve.Nonempty ∨ T₀.curve.Nonempty) {x : (proj B₀).obj S₀ ⟶ (proj B₀).obj T₀}
    (hx : plug hS hT x = 0) : x = 0 := by
  subst hB₀
  obtain ⟨f, hf⟩ := exists_image_closedBall_eq_halfDisc
  have hball : halfDisc ⊆ ball 0 1 := fun z hz => by
    have h1 := mem_closedBall_iff_norm.1 hz.1
    have h2 := norm_sub_norm_le z (-4⁻¹)
    rw [mem_ball_zero_iff]
    norm_num at h1 h2
    linarith
  have hdisj : Disjoint (holeMap.trans recentre '' closedBall 0 1) halfDisc := by
    refine disjoint_left.2 ?_
    rintro _ ⟨w, hw, rfl⟩ ⟨-, h⟩
    have h1 : (8⁻¹ * w).re ≤ -4⁻¹ := recentre_holeMap w ▸ h
    have h2 := (abs_le.1 ((Complex.abs_re_le_norm w).trans (mem_closedBall_zero_iff.1 hw))).1
    norm_num at h1
    linarith
  -- the smoothings without and with the circle
  have key : ∀ {S₀ : DiskCob3 ∅} {S : DiskCob3 B},
      Plugs holeMap (⋃₀ holeBesideStrand.arcs) S₀ S →
      ∃ S₁ S₂ : DiskCob3 ∅, Plugs (holeMap.trans recentre) ∅ S₀ S₁ ∧
        AddsDisc S₁ S₂ halfDisc ∧
          Plugs recentre (sphere (-4⁻¹) 2⁻¹ ∩ {z | z.re ≤ -4⁻¹}) S S₂ := by
    intro S₀ S hS
    obtain ⟨S₁, h₁⟩ := exists_plugs_empty S₀
    obtain ⟨S₂, h₂⟩ := exists_addsDisc S₁ f (hf ▸ hball) (hf ▸ by
      rw [h₁.curve_eq, empty_union]
      exact hdisj.mono_left (image_mono S₀.subset_closedBall))
    rw [hf] at h₂
    refine ⟨S₁, S₂, h₁, h₂, ?_, disjoint_left.2 ?_, ?_⟩
    · rintro _ ⟨w, hw, rfl⟩
      have h3 := norm_sub_le w 2⁻¹
      have h4 := mem_closedBall_zero_iff.1 hw
      rw [recentre_apply, mem_ball_zero_iff, norm_mul]
      norm_num at h3 ⊢
      linarith
    · rintro _ ⟨h3, -⟩ ⟨w, hw, rfl⟩
      have h4 := mem_ball_zero_iff.1 hw
      rw [mem_sphere_iff_norm, recentre_apply, show 2⁻¹ * (w - 2⁻¹) - -4⁻¹ = 2⁻¹ * w by ring,
        norm_mul] at h3
      norm_num at h3
      linarith
    · rw [h₂.curve_eq, h₁.curve_eq, hS.curve_eq, frontier_halfDisc, empty_union, image_union,
        image_trans, union_comm, union_assoc]
  obtain ⟨S₁, S₂, hS₁, hS₂, hS'⟩ := key hS
  obtain ⟨T₁, T₂, hT₁, hT₂, hT'⟩ := key hT
  have h0 : plug (hS.trans hS') (hT.trans hT') x = 0 := by
    rw [← plug_plug hS hT hS' hT', hx, map_zero]
  have hne' : ∀ {S₀ S₁ : DiskCob3 ∅}, Plugs (holeMap.trans recentre) ∅ S₀ S₁ →
      S₀.curve.Nonempty → S₁.curve.Nonempty := fun h h' => by
    rw [h.curve_eq, empty_union]
    exact h'.image _
  refine eq_zero_of_plug_empty_eq_zero hS₁ hT₁ ?_
  rcases hne with hne | hne
  · obtain ⟨-, s, -, hs, -⟩ := hS₂.exists_splitting (hne' hS₁ hne)
    have h1 : plug (hS.trans hS') (hT.trans hT') x ≫ (proj ∅).map hT₂.death =
        (proj ∅).map hS₂.death ≫ plug hS₁ hT₁ x :=
      plug_comp_map (plug_comp_death hS₁ hT₁ _ _ hS₂ hT₂ hdisj) x
    rw [← Category.id_comp (plug hS₁ hT₁ x), ← hs, Category.assoc, ← h1, h0, Limits.zero_comp,
      Limits.comp_zero]
  · obtain ⟨m, -, hm, -⟩ := hT₂.exists_splitting (hne' hT₁ hne)
    have h1 : plug hS₁ hT₁ x ≫ (proj ∅).map hT₂.birth =
        (proj ∅).map hS₂.birth ≫ plug (hS.trans hS') (hT.trans hT') x :=
      plug_comp_map (plug_comp_birth hS₁ hT₁ _ _ hS₂ hT₂ hdisj) x
    rw [← Category.comp_id (plug hS₁ hT₁ x), ← hm, ← Category.assoc, h1, h0, Limits.comp_zero,
      Limits.zero_comp]

/-- A smoothing that is placed into the hole of a picture is plugged into its arcs. -/
theorem plugs_place {m k : ℕ} {P : ArcPicture (Fin 1) (fun _ => m) k} (hP : P.IsCollared)
    (S : DiskCob3 (circlePoints m)) :
    Plugs (P.coordHomeomorph 0) (⋃₀ P.arcs) S (ArcPicture.place hP fun _ => S) where
  image_subset := by
    rintro _ ⟨w, hw, rfl⟩
    exact P.closedBall_subset 0 ((P.coord_mem_closedBall 0).2 (mem_closedBall_zero_iff.1 hw))
  disjoint := disjoint_right.2 <| by
    rintro _ ⟨w, hw, rfl⟩ h
    exact (P.sUnion_arcs_subset h).2 (mem_iUnion.2 ⟨0, ArcPicture.coord_mem_ball.2
      (mem_ball_zero_iff.1 hw)⟩)
  curve_eq := congrArg (⋃₀ P.arcs ∪ ·)
    (iUnion_eq_const (s := P.coord 0 '' S.curve) fun i => by rw [Subsingleton.elim i 0])

/-- **Closed curves**: if nothing is lost when the embedding of cobordisms with two boundary points
is forgotten, then nothing is lost for cobordisms without boundary points, unless both ends are
empty. -/
theorem injective_forget_zero_map
    (h : ∀ S T : DiskCob3 (circlePoints 2), Function.Injective
      ((forget 2).map : ((proj _).obj S ⟶ (proj _).obj T) → _))
    {S T : DiskCob3 (circlePoints 0)} (hne : S.curve.Nonempty ∨ T.curve.Nonempty) :
    Function.Injective ((forget 0).map : ((proj _).obj S ⟶ (proj _).obj T) → _) := by
  refine (injective_iff_map_eq_zero (forget 0).mapAddHom).2 fun x hx => ?_
  have hS := plugs_place isCollared_holeBesideStrand S
  have hT := plugs_place isCollared_holeBesideStrand T
  exact eq_zero_of_plug_eq_zero (range_eq_empty _) hS hT hne (h _ _
    ((forget_map_plug_eq_zero isCollared_holeBesideStrand hS hT hx).trans
      (Functor.map_zero _ _ _).symm))

end DiskCob3l

end BarNatan
