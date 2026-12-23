/-
Gluing fillings through a state of the common end.
-/
import Canon.DefectTQFT.RTDefect.Proofs.Topology.GluedSurface
import Canon.DefectTQFT.RTDefect.Proofs.Topology.MotionGlue
import Canon.DefectTQFT.RTDefect.Proofs.Value.States

/-!
# Gluing fillings

Fillings of two bordisms through one state of the common end give a filling of the glued
bordism: the motions glue, and the sheets glue along their circles on the common end without
any change of the bands.

## Main results

* `FieldTheoryResults.RTDefect.exists_lift_sheet`: a connected piece of the surface of a model lies in one
  sheet.
* `FieldTheoryResults.RTDefect.exists_wallFilling_glue`: the glued filling.
-/

open Set Function Filter Topology CategoryTheory MonoidalCategory BordismB
open DefectTQFT DefectTQFT.RTDefect
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace FieldTheoryResults.RTDefect

/-- A connected space mapped into a space covered disjointly and openly by pieces is mapped into
one piece. -/
theorem exists_lift_sheet {ι L Y : Type*} [TopologicalSpace L] [TopologicalSpace Y]
    [ConnectedSpace Y] {U : ι → Type*} [∀ i, TopologicalSpace (U i)] (incl : ∀ i, U i → L)
    (ho : ∀ i, IsOpenEmbedding (incl i)) (hb : Bijective fun p : Σ i, U i => incl p.1 p.2)
    {f : Y → L} (hf : Continuous f) :
    ∃ i, ∃ φ : Y → U i, Continuous φ ∧ ∀ y, incl i (φ y) = f y := by
  let e := Equiv.ofBijective _ hb
  let num : L → ι := fun x => (e.symm x).1
  have hn : ∀ i, num ⁻¹' {i} = range (incl i) := fun i => by
    ext x
    refine ⟨fun (h : (e.symm x).1 = i) => ?_, ?_⟩
    · subst h
      exact ⟨(e.symm x).2, e.apply_symm_apply x⟩
    · rintro ⟨y, rfl⟩
      exact congrArg Sigma.fst (e.symm_apply_apply ⟨i, y⟩)
  have hl : IsLocallyConstant num :=
    (IsLocallyConstant.iff_isOpen_fiber).2 fun i => hn i ▸ (ho i).isOpen_range
  obtain ⟨y₀⟩ := (inferInstance : Nonempty Y)
  have hmem : ∀ y, f y ∈ range (incl (num (f y₀))) := fun y => hn (num (f y₀)) ▸
    IsLocallyConstant.apply_eq_of_isPreconnected (hl.comp_continuous hf) isPreconnected_univ
      (mem_univ y) (mem_univ y₀)
  choose φ hφ using hmem
  refine ⟨_, φ, (ho _).isInducing.continuous_iff.2 ?_, hφ⟩
  rwa [show incl (num (f y₀)) ∘ φ = f from funext hφ]

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {S S' S'' : BordismB.ExtendedSurface}

omit [Preadditive C] [MonoidalPreadditive C] in
/-- A front side read through a map which carries the walls, along a curve. -/
theorem tendsto_front_of_isCarried {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    {j : Y → Z} {W : WallPattern θ Y} {W'' : WallPattern θ Z} (h : W.IsCarried j W'')
    {γ : ℝ → Y} (hγ : Continuous γ) (h0 : γ 0 ∈ W.support)
    (hfront : (∀ᶠ r in 𝓝[>] (0 : ℝ), γ r ∈ W.front) ∧ ∀ᶠ r in 𝓝[<] (0 : ℝ), γ r ∉ W.front) :
    (∀ᶠ r in 𝓝[>] (0 : ℝ), j (γ r) ∈ W''.front) ∧
      ∀ᶠ r in 𝓝[<] (0 : ℝ), j (γ r) ∉ W''.front := by
  have he := (hγ.tendsto 0).eventually (h.mem_front_iff _ h0)
  exact ⟨(hfront.1.and (he.filter_mono nhdsWithin_le_nhds)).mono fun r hr => hr.2.2 hr.1,
    (hfront.2.and (he.filter_mono nhdsWithin_le_nhds)).mono fun r hr hj => hr.1 (hr.2.1 hj)⟩

variable {V : BordismB S.surface S'.surface} {V' : BordismB S'.surface S''.surface}
  {X : BordismB S.surface S''.surface} {W : WallPattern θ V.carrier}
  {W' : WallPattern θ V'.carrier} {W'' : WallPattern θ X.carrier} {j₁ : V.carrier → X.carrier}
  {j₂ : V'.carrier → X.carrier} {Wᵢ : WallPattern θ S.surface.carrier}
  {Wₘ : WallPattern θ S'.surface.carrier} {Wₒ : WallPattern θ S''.surface.carrier}
  {a : CircleMarks Wᵢ} {b : CircleMarks Wₘ} {c : CircleMarks Wₒ}

/-- **Fillings through one state of the common end glue.**  Every sheet of the parts lies in one
sheet of the glued model, with its band and colour, smoothly off the circles of the common end;
the sheets of the parts cover the glued ones. -/
theorem exists_wallFilling_glue (hX : BordismB.IsGluing V V' X j₁ j₂)
    (h₁ : W.IsCarried j₁ W'') (h₂ : W'.IsCarried j₂ W'')
    (F : WallFilling k W a b) (F' : WallFilling k W' b c) :
    ∃ (G : WallFilling k W'' a c) (σ₁ : Fin F.model.count → Fin G.model.count)
      (φ₁ : ∀ i, (F.model.sheet i).carrier → (G.model.sheet (σ₁ i)).carrier)
      (σ₂ : Fin F'.model.count → Fin G.model.count)
      (φ₂ : ∀ i, (F'.model.sheet i).carrier → (G.model.sheet (σ₂ i)).carrier),
      ((∀ s v, G.motion.toHomeomorph s (j₁ v) = j₁ (F.motion.toHomeomorph s v)) ∧
        ∀ s v, G.motion.toHomeomorph s (j₂ v) = j₂ (F'.motion.toHomeomorph s v)) ∧
      ((∀ i, G.model.algebra (σ₁ i) = F.model.algebra i) ∧
        ∀ i, G.model.algebra (σ₂ i) = F'.model.algebra i) ∧
      ((∀ i, Continuous (φ₁ i)) ∧ ∀ i, Continuous (φ₂ i)) ∧
      ((∀ i x r, G.model.band (σ₁ i) (φ₁ i x, r) = j₁ (F.model.band i (x, r))) ∧
        ∀ i x r, G.model.band (σ₂ i) (φ₂ i x, r) = j₂ (F'.model.band i (x, r))) ∧
      ((∀ i x, (∀ l z, sigmaRim F.model (.inr l) (Manifold.halfLineMk 0, z) ≠ ⟨i, x⟩) →
          IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ (φ₁ i) x) ∧
        ∀ i x, (∀ l z, sigmaRim F'.model (.inl l) (Manifold.halfLineMk 0, z) ≠ ⟨i, x⟩) →
          IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ (φ₂ i) x) ∧
      ((∀ l q, sigmaRim G.model (.inl l) q =
          ⟨σ₁ (F.model.owner (.inl l)), φ₁ _ (F.model.rim (.inl l) q)⟩) ∧
        ∀ l q, sigmaRim G.model (.inr l) q =
          ⟨σ₂ (F'.model.owner (.inr l)), φ₂ _ (F'.model.rim (.inr l) q)⟩) ∧
      ∀ i y, (∃ i' x, (⟨σ₁ i', φ₁ i' x⟩ : Σ i, (G.model.sheet i).carrier) = ⟨i, y⟩) ∨
        ∃ i' x, (⟨σ₂ i', φ₂ i' x⟩ : Σ i, (G.model.sheet i).carrier) = ⟨i, y⟩ := by
  classical
  -- the surfaces of the parts
  let _ := sigmaChartedSpace (H := EuclideanHalfSpace 2) fun i => (F.model.sheet i).carrier
  have : IsManifold (𝓡∂ 2) ∞ (Σ i, (F.model.sheet i).carrier) :=
    isManifold_sigmaChartedSpace (fun i => (F.model.sheet i).carrier) (𝓡∂ 2)
  let _ := sigmaChartedSpace (H := EuclideanHalfSpace 2) fun i => (F'.model.sheet i).carrier
  have : IsManifold (𝓡∂ 2) ∞ (Σ i, (F'.model.sheet i).carrier) :=
    isManifold_sigmaChartedSpace (fun i => (F'.model.sheet i).carrier) (𝓡∂ 2)
  obtain ⟨L, _, _, _, _, _, cL, rim, col, f, g, hL, ⟨hf, -, hg, -, hu⟩, ⟨hcf, hcg⟩,
    ⟨hcolf, hcolg⟩, ⟨hfd, hgd⟩, hrf, hrg⟩ :=
    exists_gluedSurface hX (isBandSurface_sigma F.model) (isBandSurface_sigma F'.model)
  obtain ⟨M, incl, hincl, hbij, hband, halg, hrim⟩ :=
    exists_wallModel_of_band k X cL hL.isLocalDiffeomorph hL.injective rim
      hL.isLocalDiffeomorph_rim hL.injective_rim hL.boundary_eq hL.exists_product col
      hL.isLocallyConstant fun l => hL.colour_rim l _
  have ho : ∀ i, IsOpenEmbedding (incl i) := fun i =>
    .of_continuous_injective_isOpenMap (hincl i).contMDiff.continuous
      (fun x y h => eq_of_heq (Sigma.mk.inj (hbij.injective (a₁ := ⟨i, x⟩) (a₂ := ⟨i, y⟩) h)).2)
      (hincl i).isOpenMap
  have hlift₁ : ∀ i, ∃ i', ∃ φ : (F.model.sheet i).carrier → (M.sheet i').carrier,
      Continuous φ ∧ ∀ x, incl i' (φ x) = f ⟨i, x⟩ := fun i => by
    have := F.model.connectedSpace i
    exact exists_lift_sheet incl ho hbij (hf.comp continuous_sigmaMk)
  have hlift₂ : ∀ i, ∃ i', ∃ φ : (F'.model.sheet i).carrier → (M.sheet i').carrier,
      Continuous φ ∧ ∀ x, incl i' (φ x) = g ⟨i, x⟩ := fun i => by
    have := F'.model.connectedSpace i
    exact exists_lift_sheet incl ho hbij (hg.comp continuous_sigmaMk)
  choose σ₁ φ₁ hφ₁ hσ₁ using hlift₁
  choose σ₂ φ₂ hφ₂ hσ₂ using hlift₂
  have hb₁ : ∀ i x r, M.band (σ₁ i) (φ₁ i x, r) = j₁ (F.model.band i (x, r)) := fun i x r => by
    rw [hband, hσ₁, hcf]
    rfl
  have hb₂ : ∀ i x r, M.band (σ₂ i) (φ₂ i x, r) = j₂ (F'.model.band i (x, r)) := fun i x r => by
    rw [hband, hσ₂, hcg]
    rfl
  have hcov : ∀ i y, (∃ i' x, (⟨σ₁ i', φ₁ i' x⟩ : Σ i, (M.sheet i).carrier) = ⟨i, y⟩) ∨
      ∃ i' x, (⟨σ₂ i', φ₂ i' x⟩ : Σ i, (M.sheet i).carrier) = ⟨i, y⟩ := fun i y => by
    rcases (Set.ext_iff.1 hu (incl i y)).2 trivial with ⟨⟨i', x⟩, h⟩ | ⟨⟨i', x⟩, h⟩
    · exact .inl ⟨i', x, hbij.injective ((hσ₁ i' x).trans h)⟩
    · exact .inr ⟨i', x, hbij.injective ((hσ₂ i' x).trans h)⟩
  -- the motion
  have hiff : ∀ s v v', j₁ (F.motion.toHomeomorph s v) = j₂ (F'.motion.toHomeomorph s v') ↔
      j₁ v = j₂ v' := fun s v v' => by
    rw [hX.eq_iff, hX.eq_iff]
    constructor
    · rintro ⟨y, hy, hy'⟩
      obtain ⟨y₀, rfl⟩ := (b.motion.toHomeomorph s).surjective y
      exact ⟨y₀, (F.motion.toHomeomorph s).injective (hy.trans (F.motion_outEnd s y₀).symm),
        (F'.motion.toHomeomorph s).injective (hy'.trans (F'.motion_inEnd s y₀).symm)⟩
    · rintro ⟨y, rfl, rfl⟩
      exact ⟨_, F.motion_outEnd s y, F'.motion_inEnd s y⟩
  obtain ⟨m, hm₁, hm₂⟩ := exists_motion_glue hX.continuous_left hX.continuous_right
    hX.injective_left hX.injective_right hX.range_union F.motion F'.motion hiff
  have hs₁ : ∀ v, m.last.symm (j₁ v) = j₁ (F.motion.last.symm v) := fun v => by
    rw [Homeomorph.symm_apply_eq]
    refine (congrArg j₁ (F.motion.last.apply_symm_apply v).symm).trans ?_
    exact (hm₁ 1 _).symm
  have hs₂ : ∀ v, m.last.symm (j₂ v) = j₂ (F'.motion.last.symm v) := fun v => by
    rw [Homeomorph.symm_apply_eq]
    refine (congrArg j₂ (F'.motion.last.apply_symm_apply v).symm).trans ?_
    exact (hm₂ 1 _).symm
  have hmid₁ : ∀ i x, F.motion.last.symm (F.model.band i (x, 0)) ∈ W.support := fun i x => by
    have hx : F.model.band i (x, 0) ∈ F.motion.last '' W.support :=
      F.image_support ▸ mem_iUnion.2 ⟨i, x, rfl⟩
    obtain ⟨y, hy, he⟩ := hx
    rwa [← he, Homeomorph.symm_apply_apply]
  have hmid₂ : ∀ i x, F'.motion.last.symm (F'.model.band i (x, 0)) ∈ W'.support := fun i x => by
    have hx : F'.model.band i (x, 0) ∈ F'.motion.last '' W'.support :=
      F'.image_support ▸ mem_iUnion.2 ⟨i, x, rfl⟩
    obtain ⟨y, hy, he⟩ := hx
    rwa [← he, Homeomorph.symm_apply_apply]
  let G : WallFilling k W'' a c :=
    { motion := m
      motion_inEnd := fun s x => by
        obtain ⟨ε, hε, hin⟩ := hX.exists_inCollar
        have h0 : ∀ x, j₁ (V.inEnd x) = X.inEnd x := fun x =>
          hin (Manifold.halfLineMk 0, x) ((Manifold.halfLineCoord_mk_of_nonneg le_rfl).trans_lt hε)
        rw [← h0, ← h0, hm₁, F.motion_inEnd]
      motion_outEnd := fun s x => by
        obtain ⟨ε, hε, hout⟩ := hX.exists_outCollar
        have h0 : ∀ x, j₂ (V'.outEnd x) = X.outEnd x := fun x =>
          hout (Manifold.halfLineMk 0, x)
            ((Manifold.halfLineCoord_mk_of_nonneg le_rfl).trans_lt hε)
        rw [← h0, ← h0, hm₂, F'.motion_outEnd]
      model := M
      image_support := by
        ext x
        simp only [mem_image, mem_iUnion, mem_range]
        constructor
        · rintro ⟨w, hw, rfl⟩
          rcases (Set.ext_iff.1 hX.range_union w).2 trivial with ⟨v, rfl⟩ | ⟨v, rfl⟩
          · have hv : F.motion.last v ∈ F.motion.last '' W.support :=
              mem_image_of_mem _ ((h₁.mem_support_iff v).1 hw)
            rw [F.image_support] at hv
            obtain ⟨i, x, hx⟩ := mem_iUnion.1 hv
            exact ⟨σ₁ i, φ₁ i x, (hb₁ i x 0).trans ((congrArg j₁ hx).trans (hm₁ 1 v).symm)⟩
          · have hv : F'.motion.last v ∈ F'.motion.last '' W'.support :=
              mem_image_of_mem _ ((h₂.mem_support_iff v).1 hw)
            rw [F'.image_support] at hv
            obtain ⟨i, x, hx⟩ := mem_iUnion.1 hv
            exact ⟨σ₂ i, φ₂ i x, (hb₂ i x 0).trans ((congrArg j₂ hx).trans (hm₂ 1 v).symm)⟩
        · rintro ⟨i, y, rfl⟩
          refine ⟨m.last.symm (M.band i (y, 0)), ?_, Homeomorph.apply_symm_apply _ _⟩
          rcases hcov i y with ⟨i', x, h⟩ | ⟨i', x, h⟩ <;> cases h
          · rw [hb₁, hs₁, h₁.mem_support_iff]
            exact hmid₁ i' x
          · rw [hb₂, hs₂, h₂.mem_support_iff]
            exact hmid₂ i' x
      front := fun i y => by
        rcases hcov i y with ⟨i', x, h⟩ | ⟨i', x, h⟩ <;> cases h
        · simp only [hb₁, hs₁]
          exact tendsto_front_of_isCarried h₁ (F.motion.last.symm.continuous.comp
            ((isOpenEmbedding_band F.model i').continuous.comp (Continuous.prodMk_right x)))
            (hmid₁ i' x) (F.front i' x)
        · simp only [hb₂, hs₂]
          exact tendsto_front_of_isCarried h₂ (F'.motion.last.symm.continuous.comp
            ((isOpenEmbedding_band F'.model i').continuous.comp (Continuous.prodMk_right x)))
            (hmid₂ i' x) (F'.front i' x)
      colour_eq := fun i y h => by
        rcases hcov i y with ⟨i', x, h'⟩ | ⟨i', x, h'⟩ <;> cases h'
        · have he : (⟨_, h⟩ : W''.support) = ⟨j₁ (F.motion.last.symm (F.model.band i' (x, 0))),
              (h₁.mem_support_iff _).2 (hmid₁ i' x)⟩ := Subtype.ext
                ((congrArg m.last.symm (hb₁ i' x 0)).trans (hs₁ _))
          rw [he, h₁.colour_eq ⟨_, hmid₁ i' x⟩, F.colour_eq i' x (hmid₁ i' x),
            halg _ (φ₁ i' x), hσ₁]
          exact (congrFun hcolf ⟨i', x⟩).symm
        · have he : (⟨_, h⟩ : W''.support) = ⟨j₂ (F'.motion.last.symm (F'.model.band i' (x, 0))),
              (h₂.mem_support_iff _).2 (hmid₂ i' x)⟩ := Subtype.ext
                ((congrArg m.last.symm (hb₂ i' x 0)).trans (hs₂ _))
          rw [he, h₂.colour_eq ⟨_, hmid₂ i' x⟩, F'.colour_eq i' x (hmid₂ i' x),
            halg _ (φ₂ i' x), hσ₂]
          exact (congrFun hcolg ⟨i', x⟩).symm }
  refine ⟨G, σ₁, φ₁, σ₂, φ₂, ⟨hm₁, hm₂⟩, ⟨fun i => ?_, fun i => ?_⟩, ⟨hφ₁, hφ₂⟩, ⟨hb₁, hb₂⟩,
    ⟨fun i x hx => ?_, fun i x hx => ?_⟩, ⟨fun l q => ?_, fun l q => ?_⟩, hcov⟩
  · obtain ⟨x⟩ := (F.model.connectedSpace i).toNonempty
    exact (halg _ (φ₁ i x)).trans (hσ₁ i x ▸ congrFun hcolf ⟨i, x⟩)
  · obtain ⟨x⟩ := (F'.model.connectedSpace i).toNonempty
    exact (halg _ (φ₂ i x)).trans (hσ₂ i x ▸ congrFun hcolg ⟨i, x⟩)
  · refine IsLocalDiffeomorphAt.of_comp_left (q := incl (σ₁ i)) (hφ₁ i).continuousAt
      (hincl _ _) ?_
    rw [show incl (σ₁ i) ∘ φ₁ i = f ∘ Sigma.mk i from funext (hσ₁ i)]
    exact (isLocalDiffeomorph_sigmaMk (fun i => (F.model.sheet i).carrier) (𝓡∂ 2) i x).comp
      (𝓡∂ 2) L (hfd _ fun l z h => hx l z h.symm)
  · refine IsLocalDiffeomorphAt.of_comp_left (q := incl (σ₂ i)) (hφ₂ i).continuousAt
      (hincl _ _) ?_
    rw [show incl (σ₂ i) ∘ φ₂ i = g ∘ Sigma.mk i from funext (hσ₂ i)]
    exact (isLocalDiffeomorph_sigmaMk (fun i => (F'.model.sheet i).carrier) (𝓡∂ 2) i x).comp
      (𝓡∂ 2) L (hgd _ fun l z h => hx l z h.symm)
  · exact hbij.injective ((hrim (.inl l) q).trans ((hrf l q).trans (hσ₁ _ _).symm))
  · exact hbij.injective ((hrim (.inr l) q).trans ((hrg l q).trans (hσ₂ _ _).symm))

end FieldTheoryResults.RTDefect

end
