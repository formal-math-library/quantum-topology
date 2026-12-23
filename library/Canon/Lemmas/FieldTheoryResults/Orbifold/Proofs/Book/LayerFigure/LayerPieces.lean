/-
The figure of the moved collar split at the part under the roofs.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Regular.Map
import Canon.DGGPR.Proofs.Local.ColumnMaps
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LayerFigure.LayerData
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.PartRegular.Targets
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionLens.PushFigure

/-!
# The pieces outside a part of a system

Let a homeomorphism fix the points of some tetrahedra of a system and let a second one agree with
it elsewhere.  The figure of the system moved by the second is its part inside those points and,
outside them, the pieces of the other tetrahedra and the crossings between two of these, carried
by the first.  For the straight collar of the double these points are the part under the roofs.

## Main results

* `FieldTheoryResults.Orbifold.innerFigure_map_part`: the split figure.
* `FieldTheoryResults.Orbifold.innerFigure_doubleCollar`: the same for the straight collar of the double.
* `FieldTheoryResults.Orbifold.figureWithin_layers`: its part outside in the colours of a datum.
-/

open Set Filter Function Topology CategoryTheory MonoidalCategory RibbonGraphB DGGPR DefectTQFT
open scoped Manifold ContDiff

noncomputable section

universe w v u

namespace FieldTheoryResults.Orbifold

variable {C : Type u} [Category.{v} C]

section Within

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (2 + 1)) X]

/-- An image with its values outside a set has nothing inside it. -/
theorem figureWithin_image_of_notMem {φ : ℝ × ℝ × ℝ → X} {F : Figure C} {U : Set X}
    (h₁ : ∀ z ∈ F.1, φ z.1 ∉ U) (h₂ : ∀ w ∈ F.2, ∀ q, φ (w.1 q) ∉ U) :
    figureWithin (Figure.image (𝓡∂ (2 + 1)) φ F) U = ⊥ := by
  refine Prod.ext (eq_empty_iff_forall_notMem.2 ?_) (eq_empty_iff_forall_notMem.2 ?_)
  · rintro _ ⟨⟨z, hz, rfl⟩, hU⟩
    exact h₁ z hz hU
  · rintro w ⟨⟨w₀, hw₀, -, ρ, hρ, -⟩, hU⟩
    have q : unitSquare := ⟨(0, 0), ⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩
    have h := hU (mem_range_self q)
    rw [hρ q] at h
    exact h₂ w₀ hw₀ (ρ q) h

end Within

variable [MonoidalCategory C] {P Q : BordismB.ClosedOrientedManifold 2} {V : BordismB P Q}

omit [MonoidalCategory C] in
/-- The split of a figure whose images lie on either side of a set. -/
theorem eq_sup_figureWithin {κ : Type*} {F : κ → BordismFigure C V.carrier} {U : Set V.carrier}
    (h : ∀ i, figureWithin (F i) U = F i ∨ figureWithin (F i) Uᶜ = F i) :
    (⨆ i, F i) = figureWithin (⨆ i, F i) U ⊔ figureWithin (⨆ i, F i) Uᶜ := by
  refine le_antisymm (iSup_le fun i => ?_) (sup_le ⟨sep_subset _ _, sep_subset _ _⟩
    ⟨sep_subset _ _, sep_subset _ _⟩)
  rcases h i with e | e
  · refine le_sup_of_le_left ?_
    rw [figureWithin_iSup, ← e]
    exact le_iSup (fun j => figureWithin (F j) U) i
  · refine le_sup_of_le_right ?_
    rw [figureWithin_iSup, ← e]
    exact le_iSup (fun j => figureWithin (F j) Uᶜ) i

variable {T : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)}

omit [MonoidalCategory C] in
/-- The points of a piece are points of the open tetrahedron. -/
theorem pieceFigure_mem_openTetrahedron {pos : Bool} {obj : Fin 4 → C} {f : Arrow C} :
    (∀ z ∈ (DualModel.pieceFigure pos obj f).1, z.1 ∈ DualModel.openTetrahedron) ∧
      ∀ w ∈ (DualModel.pieceFigure pos obj f).2, ∀ q, w.1 q ∈ DualModel.openTetrahedron := by
  refine ⟨?_, ?_⟩
  · rintro z ⟨j, t, ht, _, _, _, _, _, rfl⟩
    exact DualModel.leg_mem_openTetrahedron j ht
  · rintro w rfl ⟨⟨x, y⟩, hx, hy⟩
    refine DualModel.square_mem_openTetrahedron ⟨hx, ?_⟩
    dsimp only
    split
    · exact hy
    · exact ⟨by linarith [hy.2], by linarith [hy.1]⟩

/-- **The figure outside a part.**  If `k` fixes the points of the tetrahedra of `core` and `e`
agrees with `k` off them, the figure of the system moved by `e` is its part in those points
together with the pieces and crossings of the other tetrahedra carried by `k`, which are all of
its part outside. -/
theorem innerFigure_map_part (core : Set (Fin T.card)) {e k : V.carrier ≃ₜ V.carrier}
    {he : e '' (𝓡∂ (2 + 1)).boundary V.carrier = (𝓡∂ (2 + 1)).boundary V.carrier}
    (heq : ∀ y ∉ cellPart T core, e y = k y) (hk : ∀ y ∈ cellPart T core, k y = y)
    (d : (T.map e he).DualData C) :
    d.innerFigure = figureWithin d.innerFigure (cellPart T core) ⊔
        figureWithin d.innerFigure (cellPart T core)ᶜ ∧
      figureWithin d.innerFigure (cellPart T core)ᶜ =
        (⨆ (t : Fin T.card) (_ : t ∉ core), Figure.image (𝓡∂ (2 + 1)) (k ∘ T.chart t)
            (DualModel.pieceFigure (T.positive t) (fun j => d.obj (t, j))
              (Arrow.mk (d.coupon t)))) ⊔
          ⨆ (a : Fin T.card × Fin 4) (b : Fin T.card × Fin 4)
            (_ : (T.mate a = some b ∧ T.outgoing a = true) ∧ a.1 ∉ core ∧ b.1 ∉ core),
              Figure.image (𝓡∂ (2 + 1)) (k ∘ T.sew a b) (DualModel.crossFigure (d.obj a)) := by
  set R := cellPart T core
  have hRo : IsOpen Rᶜ := (isClosed_cellPart T core).isOpen_compl
  have hkout : ∀ {y}, y ∉ R → k y ∉ R := fun {y} hy h => hy (by
    rwa [← k.injective (hk _ h)])
  have hein : ∀ {y}, y ∈ R → e y ∈ R := fun {y} hy => by
    by_contra h
    have hz : k.symm (e y) ∉ R := fun hz => h (by
      have := hk _ hz
      rw [k.apply_symm_apply] at this
      rwa [this])
    exact hz (by rwa [e.injective ((heq _ hz).trans (k.apply_symm_apply _))])
  -- the centre of a common face is in the part only at one of its tetrahedra
  have hsew0 : ∀ a b, T.sew a b 0 = T.faceMap a 0 := fun a b => by
    rw [T.sew_of_le a b (w := (0 : ℝ × ℝ × ℝ)) le_rfl]
    simp [show ((0, 0, 0) : ℝ × ℝ × ℝ) = 0 from rfl]
  -- the pieces
  have hpieceIn : ∀ t ∈ core, ∀ p, (T.map e he).chart t p ∈ R := fun t ht p => by
    rw [T.chart_map]
    exact hein (chart_mem_cellPart T ht p)
  have hpieceOut : ∀ t ∉ core, ∀ p ∈ DualModel.openTetrahedron,
      (T.map e he).chart t p ∉ R ∧ (T.map e he).chart t =ᶠ[𝓝 p] k ∘ T.chart t :=
    fun t ht p hp => by
      have hp' : ∀ q ∈ DualModel.openTetrahedron, T.chart t q ∉ R := fun q hq h =>
        ht (mem_of_chart_mem_cellPart T hq h)
      refine ⟨by rw [T.chart_map, heq _ (hp' p hp)]; exact hkout (hp' p hp), ?_⟩
      filter_upwards [DualModel.isOpen_openTetrahedron.mem_nhds hp] with q hq
      rw [T.chart_map, heq _ (hp' q hq)]
      rfl
  -- the crossings
  have hcrossIn : ∀ a b, T.mate a = some b → a.1 ∈ core ∨ b.1 ∈ core →
      (T.map e he).sew a b 0 ∈ R := fun a b hab h => by
    rw [T.sew_map]
    refine hein ?_
    rw [hsew0]
    rcases h with h | h
    · exact chart_mem_cellPart T h _
    · rw [TetraSystem.faceMap_mate hab (Metric.mem_ball_self (by norm_num)) rfl]
      exact chart_mem_cellPart T h _
  have hcrossOut : ∀ a b, T.mate a = some b → a.1 ∉ core → b.1 ∉ core →
      (T.map e he).sew a b 0 ∉ R ∧ (T.map e he).sew a b =ᶠ[𝓝 0] k ∘ T.sew a b :=
    fun a b hab ha hb => by
      have h0 : T.sew a b 0 ∉ R := fun h => by
        rw [hsew0] at h
        rcases mem_of_faceMap_mem_cellPart T h with h | ⟨c, hc, hcs⟩
        · exact ha h
        · obtain rfl : b = c := Option.some.inj (hab.symm.trans hc)
          exact hb hcs
      refine ⟨by rw [T.sew_map, heq _ h0]; exact hkout h0, ?_⟩
      filter_upwards [((TetraSystem.continuousOn_sew hab).continuousAt
        (Metric.ball_mem_nhds 0 (by norm_num))).preimage_mem_nhds (hRo.mem_nhds h0)] with w hw
      rw [T.sew_map, heq _ hw]
      rfl
  let A : Fin T.card → BordismFigure C V.carrier := fun t => Figure.image (𝓡∂ (2 + 1))
    ((T.map e he).chart t) (DualModel.pieceFigure (T.positive t) (fun j => d.obj (t, j))
      (Arrow.mk (d.coupon t)))
  let B : {ab : (Fin T.card × Fin 4) × (Fin T.card × Fin 4) //
      T.mate ab.1 = some ab.2 ∧ T.outgoing ab.1 = true} → BordismFigure C V.carrier := fun ab =>
    Figure.image (𝓡∂ (2 + 1)) ((T.map e he).sew ab.1.1 ab.1.2)
      (DualModel.crossFigure (d.obj ab.1.1))
  have hd : d.innerFigure = ⨆ i, Sum.elim A B i := by
    rw [iSup_sum]
    refine congrArg ((⨆ t, A t) ⊔ ·) (le_antisymm ?_ ?_)
    · exact iSup₂_le fun a b => iSup_le fun h => le_iSup_of_le ⟨(a, b), h⟩ le_rfl
    · exact iSup_le fun ab => le_iSup₂_of_le ab.1.1 ab.1.2 (le_iSup_of_le ab.2 le_rfl)
  have hA : ∀ t, (t ∈ core → figureWithin (A t) R = A t ∧ figureWithin (A t) Rᶜ = ⊥) ∧
      (t ∉ core → figureWithin (A t) Rᶜ = A t ∧ A t = Figure.image (𝓡∂ (2 + 1)) (k ∘ T.chart t)
        (DualModel.pieceFigure (T.positive t) (fun j => d.obj (t, j))
          (Arrow.mk (d.coupon t)))) := fun t =>
    ⟨fun ht => ⟨figureWithin_image_of_mem (fun z _ => hpieceIn t ht _)
        fun w _ q => hpieceIn t ht _,
      figureWithin_image_of_notMem (fun z _ h => h (hpieceIn t ht _))
        fun w _ q h => h (hpieceIn t ht _)⟩,
    fun ht => ⟨figureWithin_image_of_mem
        (fun z hz => (hpieceOut t ht _ (pieceFigure_mem_openTetrahedron.1 z hz)).1)
        fun w hw q => (hpieceOut t ht _ (pieceFigure_mem_openTetrahedron.2 w hw q)).1,
      DGGPR.Spanning.figureImage_congr
        (fun z hz => (hpieceOut t ht _ (pieceFigure_mem_openTetrahedron.1 z hz)).2)
        fun w hw q =>
          (hpieceOut t ht _ (pieceFigure_mem_openTetrahedron.2 w hw q)).2.self_of_nhds⟩⟩
  have hB : ∀ ab, (ab.1.1.1 ∈ core ∨ ab.1.2.1 ∈ core →
        figureWithin (B ab) R = B ab ∧ figureWithin (B ab) Rᶜ = ⊥) ∧
      (ab.1.1.1 ∉ core → ab.1.2.1 ∉ core → figureWithin (B ab) Rᶜ = B ab ∧
        B ab = Figure.image (𝓡∂ (2 + 1)) (k ∘ T.sew ab.1.1 ab.1.2)
          (DualModel.crossFigure (d.obj ab.1.1))) := fun ab =>
    ⟨fun h => ⟨figureWithin_image_of_mem
        (fun z hz => by
          obtain ⟨_, -, _, -, _, rfl⟩ := hz
          exact hcrossIn _ _ ab.2.1 h)
        fun w hw => absurd hw (notMem_empty w),
      figureWithin_image_of_notMem
        (fun z hz => by
          obtain ⟨_, -, _, -, _, rfl⟩ := hz
          exact fun h' => h' (hcrossIn _ _ ab.2.1 h))
        fun w hw => absurd hw (notMem_empty w)⟩,
    fun ha hb => ⟨figureWithin_image_of_mem
        (fun z hz => by
          obtain ⟨_, -, _, -, _, rfl⟩ := hz
          exact (hcrossOut _ _ ab.2.1 ha hb).1)
        fun w hw => absurd hw (notMem_empty w),
      DGGPR.Spanning.figureImage_congr
        (fun z hz => by
          obtain ⟨_, -, _, -, _, rfl⟩ := hz
          exact (hcrossOut _ _ ab.2.1 ha hb).2)
        fun w hw => absurd hw (notMem_empty w)⟩⟩
  refine ⟨?_, ?_⟩
  · conv_lhs => rw [hd]
    rw [hd]
    refine eq_sup_figureWithin fun i => ?_
    rcases i with t | ab
    · by_cases ht : t ∈ core
      exacts [Or.inl ((hA t).1 ht).1, Or.inr ((hA t).2 ht).1]
    · by_cases h : ab.1.1.1 ∈ core ∨ ab.1.2.1 ∈ core
      · exact Or.inl ((hB ab).1 h).1
      · push Not at h
        exact Or.inr ((hB ab).2 h.1 h.2).1
  rw [hd, figureWithin_iSup]
  refine le_antisymm (iSup_le ?_) (sup_le (iSup₂_le fun t ht => ?_)
    (iSup₂_le fun a b => iSup_le fun h => ?_))
  · rintro (t | ab)
    · by_cases ht : t ∈ core
      · simp only [Sum.elim_inl, ((hA t).1 ht).2, bot_le]
      · refine le_sup_of_le_left (le_iSup₂_of_le t ht ?_)
        simp only [Sum.elim_inl, ((hA t).2 ht).1]
        exact ((hA t).2 ht).2.le
    · by_cases h : ab.1.1.1 ∈ core ∨ ab.1.2.1 ∈ core
      · simp only [Sum.elim_inr, ((hB ab).1 h).2, bot_le]
      · push Not at h
        refine le_sup_of_le_right (le_iSup₂_of_le ab.1.1 ab.1.2
          (le_iSup_of_le ⟨ab.2, h.1, h.2⟩ ?_))
        simp only [Sum.elim_inr, ((hB ab).2 h.1 h.2).1]
        exact ((hB ab).2 h.1 h.2).2.le
  · refine le_iSup_of_le (Sum.inl t) ?_
    simp only [Sum.elim_inl, ((hA t).2 ht).1]
    exact ((hA t).2 ht).2.ge
  · refine le_iSup_of_le (Sum.inr ⟨(a, b), h.1⟩) ?_
    simp only [Sum.elim_inr, ((hB ⟨(a, b), h.1⟩).2 h.2.1 h.2.2).1]
    exact ((hB ⟨(a, b), h.1⟩).2 h.2.1 h.2.2).2.ge

variable {g : ℕ} {δ : RegionIndex g → C(stdSimplex ℝ (Fin 3), ℝ × ℝ)} {h₀ : 1 + g ≤ g + 2}
  {K : ℝ × ℝ × ℝ → ℂ} (hδ : IsRegionPattern g δ) (hK : IsRegionChart h₀ δ K)

/-- The tetrahedra of the flags fill the part under the roofs of the double. -/
theorem cellPart_isCollarCore :
    cellPart (doubleCollar hδ hK) {t | IsCollarCore hδ hK t} =
      range ((doublePattern hδ hK).shrink (doublePole g δ true) ∘
        (doublePattern hδ hK).shrink (doublePole g δ false)) := by
  rw [SurfacePattern.range_shrink_comp, cellPart]
  refine Subset.antisymm (iUnion₂_subset ?_) (iUnion_subset fun b => ?_)
  · rintro t ⟨b, rfl⟩
    exact fun q hq => mem_iUnion.2 ⟨b, hq⟩
  · exact subset_biUnion_of_mem (u := fun t => range ((doubleCollar hδ hK).cell t)) ⟨b, rfl⟩

/-- **The figure of the moved collar of the double**: its part under the roofs and, outside, the
pieces and crossings of the straight tetrahedra carried by `k`. -/
theorem innerFigure_doubleCollar
    {e k : (BordismB.cylinder (atomSurface g).surface).carrier ≃ₜ
      (BordismB.cylinder (atomSurface g).surface).carrier}
    {he : e '' (𝓡∂ (2 + 1)).boundary (BordismB.cylinder (atomSurface g).surface).carrier =
      (𝓡∂ (2 + 1)).boundary (BordismB.cylinder (atomSurface g).surface).carrier}
    (heq : ∀ z ∉ range ((doublePattern hδ hK).shrink (doublePole g δ true) ∘
      (doublePattern hδ hK).shrink (doublePole g δ false)), e z = k z)
    (hk : ∀ z ∈ range ((doublePattern hδ hK).shrink (doublePole g δ true) ∘
      (doublePattern hδ hK).shrink (doublePole g δ false)), k z = z)
    (d : ((doubleCollar hδ hK).map e he).DualData C) :
    let R := range ((doublePattern hδ hK).shrink (doublePole g δ true) ∘
      (doublePattern hδ hK).shrink (doublePole g δ false))
    d.innerFigure = figureWithin d.innerFigure R ⊔ figureWithin d.innerFigure Rᶜ ∧
      figureWithin d.innerFigure Rᶜ =
        (⨆ (t) (_ : ¬ IsCollarCore hδ hK t), Figure.image (𝓡∂ (2 + 1))
            (k ∘ (doubleCollar hδ hK).chart t) (DualModel.pieceFigure
              ((doubleCollar hδ hK).positive t) (fun j => d.obj (t, j))
                (Arrow.mk (d.coupon t)))) ⊔
          ⨆ (a) (b) (_ : ((doubleCollar hδ hK).mate a = some b ∧
              (doubleCollar hδ hK).outgoing a = true) ∧
              ¬ IsCollarCore hδ hK a.1 ∧ ¬ IsCollarCore hδ hK b.1),
            Figure.image (𝓡∂ (2 + 1)) (k ∘ (doubleCollar hδ hK).sew a b)
              (DualModel.crossFigure (d.obj a)) := by
  intro R
  have hR : cellPart (doubleCollar hδ hK) {t | IsCollarCore hδ hK t} = R :=
    cellPart_isCollarCore hδ hK
  have h := innerFigure_map_part {t | IsCollarCore hδ hK t} (e := e) (k := k) (he := he)
    (hR ▸ heq) (hR ▸ hk) d
  rw [hR] at h
  exact h

/-- **The layers in the colours of a datum**: outside the part under the roofs the figure of the
moved collar consists of the carried pieces of the tetrahedra over the triangles on the two sheets,
with the coupons of the crossings of a layer, and the carried crossings between them. -/
theorem figureWithin_layers [BraidedCategory C] [RightRigidCategory C] {F : Type w} [Field F]
    [Preadditive C] [Linear F C] [MonoidalPreadditive C] [MonoidalLinear F C] {θ : 𝟭 C ≅ 𝟭 C}
    (D : SpecialOrbifoldDatum F θ)
    {e k : (BordismB.cylinder (atomSurface g).surface).carrier ≃ₜ
      (BordismB.cylinder (atomSurface g).surface).carrier}
    {he : e '' (𝓡∂ (2 + 1)).boundary (BordismB.cylinder (atomSurface g).surface).carrier =
      (𝓡∂ (2 + 1)).boundary (BordismB.cylinder (atomSurface g).surface).carrier}
    (heq : ∀ z ∉ range ((doublePattern hδ hK).shrink (doublePole g δ true) ∘
      (doublePattern hδ hK).shrink (doublePole g δ false)), e z = k z)
    (hk : ∀ z ∈ range ((doublePattern hδ hK).shrink (doublePole g δ true) ∘
      (doublePattern hδ hK).shrink (doublePole g δ false)), k z = z)
    {v : Fin (doubleCollar hδ hK).card → Fin 4 → Fin 4 → ℕ}
    (hv : ∀ x c, v (layerTetrahedron hδ hK x c) = layerExponent x c) :
    figureWithin (datumData D ((doubleCollar hδ hK).map e he) v).innerFigure
        (range ((doublePattern hδ hK).shrink (doublePole g δ true) ∘
          (doublePattern hδ hK).shrink (doublePole g δ false)))ᶜ =
      (⨆ (x : RegionIndex g) (c : Bool), Figure.image (𝓡∂ (2 + 1))
          (k ∘ (doubleCollar hδ hK).chart (layerTetrahedron hδ hK x c))
          (DualModel.pieceFigure (layerPositive x c) (fun _ => D.T)
            (Arrow.mk (datumCoupon D (layerPositive x c) (layerExponent x c))))) ⊔
        ⨆ (a) (b) (_ : ((doubleCollar hδ hK).mate a = some b ∧
            (doubleCollar hδ hK).outgoing a = true) ∧
            ¬ IsCollarCore hδ hK a.1 ∧ ¬ IsCollarCore hδ hK b.1),
          Figure.image (𝓡∂ (2 + 1)) (k ∘ (doubleCollar hδ hK).sew a b)
            (DualModel.crossFigure D.T) := by
  refine ((innerFigure_doubleCollar hδ hK heq hk
    (datumData D ((doubleCollar hδ hK).map e he) v)).2).trans (congrArg (· ⊔ _) ?_)
  refine le_antisymm (iSup₂_le fun t ht => ?_) (iSup₂_le fun x c => ?_)
  · obtain ⟨x, c, rfl⟩ := exists_layerTetrahedron_eq hδ hK t ht
    refine le_iSup₂_of_le x c (le_of_eq ?_)
    rw [coupon_layerTetrahedron hδ hK D e he v (hv x c), positive_layerTetrahedron]
    rfl
  · refine le_iSup₂_of_le (layerTetrahedron hδ hK x c) (layerTetrahedron_notCore hδ hK x c)
      (le_of_eq ?_)
    rw [coupon_layerTetrahedron hδ hK D e he v (hv x c), positive_layerTetrahedron]
    rfl

end FieldTheoryResults.Orbifold
