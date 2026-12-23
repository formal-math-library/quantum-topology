/-
The bordism of a wall model cut along the pushed slabs of all sheets.
-/
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.CollarPiece
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.LineGraph
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.PictureUnion

/-!
# Cutting along the pushed slabs

The bordism is cut into a collar of the incoming end with the pushed slabs of all sheets, and the
rest.  A figure made of networks on the sheets which is straight at the ends is the straight
lines in the rest, and in each slab a filling of a double.

## Main definitions

* `FieldTheoryResults.RTDefect.IsSplit`: a figure is split into graphs of the two pieces.

## Main results

* `FieldTheoryResults.RTDefect.exists_pictureSplit`.
-/

open Set Function Filter Topology Manifold CategoryTheory MonoidalCategory BordismB DGGPR
  DefectTQFT DefectTQFT.RTDefect DefectTQFT.FRS
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace FieldTheoryResults.RTDefect

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {S S' : BordismB.ExtendedSurface}
  {P : CircleModel θ S} {P' : CircleModel θ S'} {V : BordismB S.surface S'.surface}
  {M : WallModel k P P' V}

/-- The figure `Φ` is split along the middle of two pieces into the figures of graphs in them and
meets the middle in the marked points. -/
structure IsSplit {R L R' : DecoratedSurface C} (Φ : BordismFigure C V.carrier)
    {E : BordismB R.surface L.surface} {Cc : BordismB L.surface R'.surface}
    (T : CobordismGraph (S := R) (S' := L) E) (T₂ : CobordismGraph (S := L) (S' := R') Cc)
    (J : E.carrier → V.carrier) (j₂ : Cc.carrier → V.carrier) : Prop where
  fst_left : (T.figure.map J).1 = {z ∈ Φ.1 | z.1 ∉ range j₂}
  fst_right : (T₂.figure.map j₂).1 = {z ∈ Φ.1 | z.1 ∉ range J}
  snd_eq : Φ.2 = (T.figure.map J).2 ∪ (T₂.figure.map j₂).2
  seam : Sigma.fst '' Φ.1 ∩ (range J ∩ range j₂) = (J ∘ E.outEnd) '' (MarkedPoint.pt '' L.marks)

/-- The sheets of pictures are straight to every smaller depth. -/
theorem IsStraightAtEnds.endLine_mem {G : BordismFigure C V.carrier} {c₀ : ℝ}
    (hG : IsStraightAtEnds M G c₀)
    (b : Fin P.count ⊕ Fin P'.count) {v : ℝ} (hv : v ∈ Ioo 0 c₀) :
    endLine P P' V b v ∈ Sigma.fst '' G.1 := by
  have h : (⟨endLine P P' V b v, ((1 : ℝ) • curveVel (𝓡∂ (2 + 1)) (endLine P P' V b) v,
      (1 : ℝ) • endFrame P P' V b v + (0 : ℝ) • curveVel (𝓡∂ (2 + 1)) (endLine P P' V b) v,
      (M.algebra (M.owner b)).obj)⟩ : Σ x : V.carrier, TangentSpace (𝓡∂ (2 + 1)) x ×
        TangentSpace (𝓡∂ (2 + 1)) x × C) ∈ curveFigure (𝓡∂ (2 + 1)) (endLine P P' V b)
          (endFrame P P' V b) (M.algebra (M.owner b)).obj (Ioo 0 c₀) :=
    ⟨v, hv, 1, one_pos, 1, one_pos, 0, rfl⟩
  exact ⟨_, (hG.figure_eq.symm.subset (mem_iUnion.2 ⟨b, h⟩)).1, rfl⟩

/-- **The cut.**  Two figures made of networks and straight at the ends are split by one cut,
whose seams lie on the lines over the marks between two depths, with one graph of lines in the
rest.  A field theory which gives one vector to the fillings carried by the networks of each, in
the doubles of the first, gives the two graphs in the first piece one map. -/
theorem exists_pictureSplit {G G' : BordismFigure C V.carrier}
    {D D' : ∀ a, Double (M.sheet a)} {N N' : ∀ a, Network (M.sheet a)}
    (hP : IsPictureBy M G D N) (hP' : IsPictureBy M G' D' N') {c₀ : ℝ}
    (hG : IsStraightAtEnds M G c₀) (hG' : IsStraightAtEnds M G' c₀) :
    ∃ (L : DecoratedSurface C) (E : BordismB S.surface L.surface)
      (Cc : BordismB L.surface S'.surface) (J : E.carrier → V.carrier)
      (j₂ : Cc.carrier → V.carrier) (T T' : CobordismGraph (S := P.marked true) (S' := L) E)
      (T₂ : CobordismGraph (S := L) (S' := P'.marked false) Cc) (m : ℝ),
      0 < m ∧ BordismB.IsGluing E Cc V J j₂ ∧ IsSplit G T T₂ J j₂ ∧ IsSplit G' T' T₂ J j₂ ∧
      (∀ x ∈ (J ∘ E.outEnd) '' (MarkedPoint.pt '' L.marks),
        ∃ b, ∃ v ∈ Ico m c₀, x = endLine P P' V b v) ∧
      ∀ {d : k} (Z : RTTheory k θ d),
        (∀ a, ∀ B B' : DecoratedCobordism DecoratedSurface.empty (D a).surface,
          FRS.IsCarried (D a) (N a) B → FRS.IsCarried (D a) (N' a) B' →
            fillingVector Z.map Z.unit B = fillingVector Z.map Z.unit B') →
        Z.map (⟨E, T, 0⟩ : DecoratedCobordism (P.marked true) L) =
          Z.map (⟨E, T', 0⟩ : DecoratedCobordism (P.marked true) L) := by
  classical
  set c : ℝ := c₀ / 2 with hc_def
  have hc : 0 < c := half_pos hG.pos
  have hcc : c < c₀ := half_lt_self hG.pos
  -- one small depth for all sheets
  choose ε₀ hε₀ hε₀le hspec using fun a => exists_rimShift_spec hc
    (isLocalDiffeomorph_sheetRim M a) (injective_sheetRim M a) (boundary_subset_sheetRim M a)
  obtain ⟨ε, hε, hεle, hεc⟩ : ∃ ε > (0 : ℝ), (∀ a, ε ≤ ε₀ a) ∧ ε < c / 2 := by
    have hfin : Set.Finite (range fun a => ε₀ a) := finite_range _
    obtain ⟨e, he, hle⟩ : ∃ e > (0 : ℝ), ∀ a, e ≤ ε₀ a := by
      rcases isEmpty_or_nonempty (Fin M.count) with h | h
      · exact ⟨1, one_pos, fun a => isEmptyElim a⟩
      · obtain ⟨a, ha⟩ := Finite.exists_min ε₀
        exact ⟨ε₀ a, hε₀ a, ha⟩
    exact ⟨min e (c / 4), lt_min he (by positivity), fun a => (min_le_left _ _).trans (hle a),
      (min_le_right _ _).trans_lt (by linarith)⟩
  have hεc₀ : ε < c₀ := by linarith
  -- the slabs
  have hpiece := fun a => by
    obtain ⟨hder, hKi, hKb, hKint, hKo, -, -⟩ := hspec a ε ⟨hε, hεle a⟩
    exact exists_sheetPiece M a (D a) hG hc hcc hε hεc hder hKi hKb hKint hKo
  choose W j β δ ρ₀ hρ₀ hreg hint hband havoid hmarks hcover hgraph using hpiece
  set ρ : Fin P.count ⊕ Fin P'.count → ℝ := fun b => ρ₀ (M.owner b)
  -- the depth of the collar piece
  obtain ⟨e₁, he₁, hfar⟩ := exists_forall_halfLineCoord_lt_mem
    ((isClosed_iUnion_of_finite fun a => (hreg a).isCompact_range.isClosed).isOpen_compl.preimage
      V.isLocalDiffeomorph_inCollar.contMDiff.continuous) (fun y => by
      rintro hy
      obtain ⟨a, ha⟩ := mem_iUnion.1 hy
      refine (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1 (hint a ha) ?_
      show V.inCollar (halfLineMk 0, y) ∈ (𝓡∂ (2 + 1)).boundary V.carrier
      rw [V.boundary_eq]
      exact Or.inl ⟨_, halfLineCoord_mk_of_nonneg le_rfl, rfl⟩)
  set η : ℝ := min e₁ ε / 2
  have hη : 0 < η := half_pos (lt_min he₁ hε)
  have hηε : η < ε := (half_lt_self (lt_min he₁ hε)).trans_le (min_le_right _ _)
  have hηe : η < e₁ := (half_lt_self (lt_min he₁ hε)).trans_le (min_le_left _ _)
  have hηc : η < c₀ := hηε.trans hεc₀
  set low : Set V.carrier := V.inCollar '' {q | halfLineCoord q.1 ≤ η}
  have hlow : ∀ a, Disjoint low (range (j a)) := fun a => disjoint_left.2 fun x hx hx' => by
    obtain ⟨q, hq, rfl⟩ := hx
    exact hfar q (LE.le.trans_lt hq hηe) (mem_iUnion.2 ⟨a, hx'⟩)
  -- the parts over a finite set of sheets
  let QK : Finset (Fin M.count) → Set (CutEnd P P') := fun K =>
    range Sum.inr ∪ Sum.inl '' {b | M.owner b ∈ K}
  let cpK : (∀ a, Double (M.sheet a)) → (∀ a, Network (M.sheet a)) → Finset (Fin M.count) →
      Set ((RibbonGraphB.unitSquare → V.carrier) × Arrow C) := fun E F K =>
    ⋃ a ∈ K, (placedFigure (M.band a) (E a).height (F a)).2
  have hunion : ∀ K : Finset (Fin M.count), ∃ (L : DecoratedSurface C)
      (E : BordismB S.surface L.surface) (J : E.carrier → V.carrier)
      (βL : ℝ × L.surface.carrier → V.carrier) (δL : ℝ)
      (T T' : CobordismGraph (S := P.marked true) (S' := L) E),
      IsEmbeddedRegion V E J βL δL ∧
      (∃ e : ℝ, 0 < e ∧ ∀ p : EuclideanHalfSpace 1 × S.surface.carrier, p.1.1 0 < e →
        J (E.inCollar p) = V.inCollar p) ∧
      range J = low ∪ ⋃ a ∈ K, range (j a) ∧ IsPiece M L βL δL η ε ρ (QK K) ∧
      IsPicturePart G (cpK D N K) T J βL ∧ IsPicturePart G' (cpK D' N' K) T' J βL ∧
      ∀ {d : k} (Z : RTTheory k θ d),
        (∀ a, ∀ B B' : DecoratedCobordism DecoratedSurface.empty (D a).surface,
          FRS.IsCarried (D a) (N a) B → FRS.IsCarried (D a) (N' a) B' →
            fillingVector Z.map Z.unit B = fillingVector Z.map Z.unit B') →
        Z.map (⟨E, T, 0⟩ : DecoratedCobordism (P.marked true) L) =
          Z.map (⟨E, T', 0⟩ : DecoratedCobordism (P.marked true) L) := by
    intro K
    induction K using Finset.induction_on with
    | empty =>
      obtain ⟨E, J, δ₀, T, hr, hgerm, hrange, hT2, hT1⟩ := exists_collarPiece P P' V hη
      set β₀ : ℝ × S.surface.carrier → V.carrier :=
        fun p => V.inCollar (halfLineMk (η + p.1), p.2)
      have hpart : ∀ (H : BordismFigure C V.carrier),
          IsStraightAtEnds M H c₀ → IsPicturePart H ∅ T J β₀ := fun H hH => by
        have hzone : ∀ {x : V.carrier}, x ∈ low → x ∈ endZone V (Iio c₀) := by
          rintro x ⟨q, hq, rfl⟩
          exact Or.inl ⟨q, LE.le.trans_lt hq hηc, rfl⟩
        refine ⟨hT1.trans (Set.ext fun z => ⟨fun hz => ?_, fun ⟨hz, hzl, hzm⟩ => ?_⟩), hT2,
          fun x ⟨⟨z, hz, hzx⟩, ⟨s, y⟩, (hs : s = 0), hxy⟩ => ?_⟩
        · obtain ⟨i, hi⟩ := mem_iUnion.1 hz
          obtain ⟨v, hv, hzv⟩ := fst_mem_of_mem_curveFigure hi
          have hi' : z ∈ {z ∈ H.1 | z.1 ∈ endZone V (Iio c₀)} := by
            rw [hH.figure_eq]
            refine mem_iUnion.2 ⟨.inl i, ?_⟩
            rw [show (M.algebra (M.owner (.inl i))).obj = (P.algebra i).obj from
              congrArg WallAlgebra.obj (M.algebra_owner (.inl i))]
            obtain ⟨w, hw, hz⟩ := hi
            exact ⟨w, ⟨hw.1, hw.2.trans hηc⟩, hz⟩
          refine ⟨hi'.1, hrange.symm.subset ⟨_, ?_, hzv.symm⟩, ?_⟩
          · show halfLineCoord (halfLineMk v) ≤ η
            rw [halfLineCoord_mk_of_nonneg hv.1.le]
            exact hv.2.le
          · rintro ⟨⟨s, y⟩, (hs : s = 0), hsy⟩
            have h := congrArg halfLineCoord (congrArg Prod.fst
              (V.injective_inCollar (hsy.trans hzv)))
            rw [hs, add_zero, halfLineCoord_mk_of_nonneg hη.le,
              halfLineCoord_mk_of_nonneg hv.1.le] at h
            exact hv.2.ne h.symm
        · obtain ⟨q, hq, hqz⟩ := hrange.subset hzl
          obtain ⟨b, hb⟩ := mem_iUnion.1
            (hH.figure_eq.subset ⟨hz, hzone ⟨q, hq, hqz⟩⟩)
          obtain ⟨v, hv, hzv⟩ := fst_mem_of_mem_curveFigure hb
          rcases b with i | i
          · obtain rfl := V.injective_inCollar (hqz.trans hzv)
            have hv' : v ≤ η := by
              rw [← halfLineCoord_mk_of_nonneg hv.1.le]
              exact hq
            have hne : v ≠ η := fun h => hzm ⟨(0, P.annulus i (1, 0)), rfl, by
              rw [hzv, h]
              exact congrArg (fun u => V.inCollar (halfLineMk u, P.annulus i (1, 0)))
                (add_zero η)⟩
            refine mem_iUnion.2 ⟨i, ?_⟩
            rw [show (P.algebra i).obj = (M.algebra (M.owner (.inl i))).obj from
              (congrArg WallAlgebra.obj (M.algebra_owner (.inl i))).symm]
            obtain ⟨w, hw, hzw⟩ := hb
            have hwv : w = v := by
              obtain ⟨_, _, _, _, _, he⟩ := hzw
              have h := congrArg (halfLineCoord ∘ Prod.fst) (V.injective_inCollar
                ((congrArg Sigma.fst he).symm.trans hzv))
              simpa [halfLineCoord_mk_of_nonneg hw.1.le, halfLineCoord_mk_of_nonneg hv.1.le] using h
            exact ⟨w, ⟨hw.1, hwv ▸ hv'.lt_of_ne hne⟩, hzw⟩
          · exact absurd (hqz.trans hzv) (V.inCollar_ne_outCollar _ _)
        · subst hzx hs
          obtain ⟨b, hb⟩ := mem_iUnion.1 (hH.figure_eq.subset ⟨hz, hxy ▸ Or.inl
            ⟨_, show halfLineCoord (halfLineMk (η + 0)) < c₀ by
              rw [add_zero, halfLineCoord_mk_of_nonneg hη.le]; exact hηc, rfl⟩⟩)
          obtain ⟨v, hv, hzv⟩ := fst_mem_of_mem_curveFigure hb
          rcases b with i | i
          · have hy := congrArg Prod.snd (V.injective_inCollar (hxy.trans hzv))
            exact ⟨y, ⟨P.mark true i, mem_range_self i, hy.symm⟩, hxy⟩
          · exact absurd (hxy.trans hzv) (V.inCollar_ne_outCollar _ _)
      refine ⟨P.marked true, E, J, β₀, δ₀, T, T, hr, hgerm, ?_, ⟨?_, ?_⟩, ?_, ?_, fun _ _ => rfl⟩
      · simp [hrange, low]
      · rintro q (⟨i, rfl⟩ | ⟨b, hb, rfl⟩)
        · exact ⟨P.mark true i, mem_range_self i, isLineEnd_inCollar i, rfl,
            (congrArg WallAlgebra.obj (M.algebra_owner (.inl i))).symm⟩
        · simp at hb
      · rintro _ ⟨i, rfl⟩
        exact ⟨.inr i, Or.inl ⟨i, rfl⟩, congrArg
          (fun u => V.inCollar (halfLineMk u, P.annulus i (1, 0))) (add_zero η)⟩
      · simpa [cpK] using hpart G hG
      · simpa [cpK] using hpart G' hG'
    | @insert a K ha ih =>
      obtain ⟨L, E, J, βL, δL, T, T', hr, hgerm, hrange, hpc, hT, hT', hZ⟩ := ih
      have hd : Disjoint (range J) (range (j a)) := by
        rw [hrange]
        refine disjoint_union_left.2 ⟨hlow a, disjoint_iUnion₂_left.2 fun a' ha' =>
          disjoint_left.2 fun x hx hx' => ?_⟩
        obtain ⟨p, rfl⟩ := hband a' hx
        obtain ⟨q, hq⟩ := hband a hx'
        obtain rfl : a' = a :=
          congrArg Sigma.fst (M.injective_band (a₁ := ⟨a', p⟩) (a₂ := ⟨a, q⟩) hq.symm)
        exact ha ha'
      obtain ⟨hseam, U, hU, hU1, hU2⟩ := hgraph a G D N hP hG
      obtain ⟨hseam', U', hU', hU1', hU2'⟩ := hgraph a G' D' N' hP' hG'
      obtain ⟨L₁, E₁, J₁, β₁, δ₁, T₁, T₁', hr₁, hgerm₁, hrange₁, hpc₁, hT₁, hT₁', hZ₁⟩ :=
        exists_union hr (hreg a) hgerm hd hpc ((hmarks a η).congr_speed (ρ' := ρ) fun b hb => by
          obtain ⟨b', hb', h⟩ := hb
          cases h
          show ρ₀ a = ρ₀ (M.owner b)
          rw [show M.owner b = a from hb']) hT hT' ⟨hU1, hU2, hseam⟩ ⟨hU1', hU2', hseam'⟩
      refine ⟨L₁, E₁, J₁, β₁, δ₁, T₁, T₁', hr₁, hgerm₁, ?_, ?_, ?_, ?_, fun Z hvec =>
        hZ₁ Z (hZ Z hvec) ((cancel_epi Z.unit.hom).1
          (ModuleCat.hom_ext (LinearMap.ext_ring (hvec a _ _ hU hU'))))⟩
      · rw [hrange₁, hrange, union_assoc, union_comm (⋃ a ∈ K, range (j a)),
          Finset.set_biUnion_insert]
      · convert hpc₁ using 1
        ext q
        simp only [QK, mem_union, mem_image, mem_range, Finset.mem_insert, mem_ofPred_eq]
        constructor
        · rintro (h | ⟨b, hb | hb, rfl⟩)
          exacts [Or.inl (Or.inl h), Or.inr ⟨b, hb, rfl⟩, Or.inl (Or.inr ⟨b, hb, rfl⟩)]
        · rintro ((h | ⟨b, hb, rfl⟩) | ⟨b, hb, rfl⟩)
          exacts [Or.inl h, Or.inr ⟨b, Or.inr hb, rfl⟩, Or.inr ⟨b, Or.inl hb, rfl⟩]
      · rwa [show cpK D N (insert a K) = cpK D N K ∪ (placedFigure (M.band a) (D a).height (N a)).2
          from (Finset.set_biUnion_insert a K _).trans (union_comm _ _)]
      · rwa [show cpK D' N' (insert a K) = cpK D' N' K ∪
          (placedFigure (M.band a) (D' a).height (N' a)).2
          from (Finset.set_biUnion_insert a K _).trans (union_comm _ _)]
  obtain ⟨L, E, J, βL, δL, T, T', hr, hgerm, hrange, hpc, hT, hT', hZ⟩ := hunion Finset.univ
  -- the rest
  obtain ⟨Cc, j₂, hgl, -, hrange₂, hin₂⟩ := hr.exists_complement hgerm
  have hQ : ∀ q, q ∈ QK Finset.univ := by
    rintro (b | i)
    exacts [Or.inr ⟨b, (Finset.mem_univ (M.owner b) :), rfl⟩, Or.inl ⟨i, rfl⟩]
  have hend : ∀ q, endLine P P' V (endCircle P P' q) (endDepth P P' η ε q) ∈
      βL '' {p | p.1 = 0} := fun q => by
    obtain ⟨p, -, hl, -, -⟩ := hpc.exists_mark q (hQ q)
    refine ⟨(0, p.pt), rfl, (hl.line 0 ⟨le_rfl, hr.delta_pos.le⟩).trans ?_⟩
    rw [mul_zero, add_zero]
  have hinj : ∀ b b', ∀ v, 0 ≤ v → v < c₀ → ∀ v', 0 ≤ v' → v' < c₀ →
      endLine P P' V b v = endLine P P' V b' v' → b = b' ∧ v = v' :=
    fun b b' v hv hvc v' hv' hvc' h => by
      obtain ⟨hb, hu, -, -⟩ := eq_of_endCollar_eq hG
        (by rwa [halfLineCoord_mk_of_nonneg hv]) (by rwa [halfLineCoord_mk_of_nonneg hv']) h
      refine ⟨hb, ?_⟩
      rw [← halfLineCoord_mk_of_nonneg hv, hu, halfLineCoord_mk_of_nonneg hv']
  have hfree : ∀ b v, v ∈ Ico 0 ε → (∀ i, b = Sum.inl i → η < v) →
      endLine P P' V b v ∉ range J := fun b v hv hlo hmem => by
    rcases hrange.subset hmem with ⟨q, hq, hqe⟩ | hm
    · rcases b with i | i
      · have h := congrArg (halfLineCoord ∘ Prod.fst) (V.injective_inCollar hqe)
        simp only [Function.comp_apply, halfLineCoord_mk_of_nonneg hv.1] at h
        exact not_le.2 (hlo i rfl) (h ▸ hq)
      · exact V.inCollar_ne_outCollar _ _ hqe
    · obtain ⟨a, -, ha⟩ := mem_iUnion₂.1 hm
      exact havoid a b v hv ha
  have hrange₂' : ∀ {x}, x ∈ range j₂ ↔ x ∉ range J ∨ x ∈ βL '' {p | p.1 = 0} := fun {x} => by
    rw [hrange₂]
    rfl
  obtain ⟨T₂, hT2c, hT2⟩ := exists_lineGraph hgl hr.delta_pos hin₂ hη hηε
    (fun b => (M.algebra (M.owner b)).obj)
    (fun i => congrArg WallAlgebra.obj (M.algebra_owner (.inr i))) (ρ := ρ)
    (fun b => hρ₀ _) (fun i => hpc.exists_mark (.inr i) (hQ _))
    (fun b => hpc.exists_mark (.inl b) (hQ _))
    (fun p hp => by
      obtain ⟨q, -, h⟩ := hpc.mark_cover p hp
      rcases q with b | i
      exacts [Or.inr ⟨b, h⟩, Or.inl ⟨i, h⟩])
    (fun b s hs => by
      refine hrange₂'.2 ?_
      rcases b with i | i <;> simp only [segStart, segStop, Sum.elim_inl, Sum.elim_inr]
      · rcases hs.1.eq_or_lt with rfl | h0
        · rw [zero_mul, add_zero]
          exact Or.inr (hend (.inr i))
        rcases hs.2.eq_or_lt with rfl | h1
        · rw [one_mul, add_sub_cancel]
          exact Or.inr (hend (.inl (.inl i)))
        · exact Or.inl (hfree _ _ ⟨by nlinarith, by nlinarith⟩ fun _ _ => by nlinarith)
      · rcases hs.1.eq_or_lt with rfl | h0
        · rw [zero_mul, add_zero]
          exact Or.inr (hend (.inl (.inr i)))
        · exact Or.inl (hfree _ _ ⟨by nlinarith [hs.2], by nlinarith⟩ fun _ h => by simp at h))
    (fun b s hs => by
      rcases b with i | i <;> simp only [segStart, segStop, Sum.elim_inl, Sum.elim_inr]
      · exact hfree _ _ ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩ fun _ _ => by nlinarith [hs.1]
      · exact hfree _ _ ⟨by nlinarith [hs.2], by nlinarith [hs.1]⟩ fun _ h => by simp at h)
    (fun b b' v hv v' hv' h =>
      hinj b b' v hv.1 (hv.2.trans_lt hεc₀) v' hv'.1 (hv'.2.trans_lt hεc₀) h)
  have key : ∀ (H : BordismFigure C V.carrier)
      (E' : ∀ a, Double (M.sheet a)) (F : ∀ a, Network (M.sheet a))
      (T₁ : CobordismGraph (S := P.marked true) (S' := L) E),
      IsPictureBy M H E' F → IsStraightAtEnds M H c₀ →
      IsPicturePart H (cpK E' F Finset.univ) T₁ J βL → IsSplit H T₁ T₂ J j₂ := by
    intro H E' F T₁ hH hs hT₁
    have hmid := hr.middle_subset
    refine ⟨hT₁.fst_eq.trans (Set.ext fun z => and_congr_right fun _ => ?_), ?_, ?_, ?_⟩
    · rw [hrange₂']
      simp only [not_or, not_not]
    · refine hT2.trans (Set.ext fun z => ⟨?_, fun ⟨hz, hzJ⟩ => ?_⟩)
      · intro hz
        have hsub : ∀ (b : Fin P.count ⊕ Fin P'.count) {lo : ℝ}, 0 ≤ lo →
            (∀ v ∈ Ioo lo ε, endLine P P' V b v ∉ range J) →
            z ∈ curveFigure (𝓡∂ (2 + 1)) (endLine P P' V b) (endFrame P P' V b)
              (M.algebra (M.owner b)).obj (Ioo lo ε) → z ∈ H.1 ∧ z.1 ∉ range J := by
          intro b lo hlo hout hb
          obtain ⟨w, hw, hzw⟩ := hb
          refine ⟨(hs.figure_eq.symm.subset (mem_iUnion.2
            ⟨b, ⟨w, ⟨hlo.trans_lt hw.1, hw.2.trans hεc₀⟩, hzw⟩⟩)).1, ?_⟩
          obtain ⟨_, _, _, _, _, rfl⟩ := hzw
          exact hout w hw
        rcases hz with hz | hz <;> obtain ⟨i, hi⟩ := mem_iUnion.1 hz
        · exact hsub (.inl i) hη.le (fun v hv => hfree _ v ⟨hη.le.trans hv.1.le, hv.2⟩
            fun _ _ => hv.1) hi
        · exact hsub (.inr i) le_rfl (fun v hv => hfree _ v ⟨hv.1.le, hv.2⟩
            fun _ h => by simp at h) hi
      · have hin : ∀ a, ∀ x ∈ (𝓡∂ 2).interior (M.sheet a).carrier, x ∉ rimLow M a ε →
            M.band a (x, 0) ∈ range J := fun a x hx hx' =>
          hrange.symm.subset (Or.inr (mem_iUnion₂.2 ⟨a, Finset.mem_univ a, hcover a x hx hx'⟩))
        by_cases hzone : z.1 ∈ endZone V (Iio c₀)
        · obtain ⟨b, hb⟩ := mem_iUnion.1 (hs.figure_eq.subset ⟨hz, hzone⟩)
          obtain ⟨v, hv, hzv⟩ := fst_mem_of_mem_curveFigure hb
          have hvε : v < ε := by
            by_contra hge
            apply hzJ
            rw [hzv]
            rcases (not_lt.1 hge).eq_or_lt with rfl | hlt
            · exact hmid (hend (.inl b))
            · have hu : halfLineCoord (halfLineMk v) < c₀ := by
                rw [halfLineCoord_mk_of_nonneg hv.1.le]; exact hv.2
              have hbe : M.band (M.owner b) (M.rim b (halfLineMk v, 1), 0) =
                  endLine P P' V b v := hs.band_eq b _ hu 1 0
              rw [← hbe]
              obtain ⟨-, hxi⟩ := hH.mem_interior_of_band (a := M.owner b)
                (p := (M.rim b (halfLineMk v, 1), 0)) (hbe ▸ hs.endLine_mem b hv)
              refine hin _ _ hxi fun h => ?_
              have := (sheetRim_mem_rimLow_iff (b := ⟨b, rfl⟩) (q := (halfLineMk v, 1))).1 h
              rw [halfLineCoord_mk_of_nonneg hv.1.le] at this
              linarith
          obtain ⟨w, hw, hzw⟩ := hb
          have hwv : w = v := by
            refine (hinj b b w hw.1.le hw.2 v hv.1.le hv.2 ?_).2
            obtain ⟨_, _, _, _, _, rfl⟩ := hzw
            exact hzv
          rcases b with i | i
          · refine Or.inl (mem_iUnion.2 ⟨i, w, ⟨not_le.1 fun hle => hzJ ?_, hwv ▸ hvε⟩, hzw⟩)
            rw [hzv, ← hwv]
            exact hrange.symm.subset (Or.inl ⟨(halfLineMk w, P.annulus i (1, 0)),
              (halfLineCoord_mk_of_nonneg hw.1.le).le.trans hle, rfl⟩)
          · exact Or.inr (mem_iUnion.2 ⟨i, w, ⟨hw.1, hwv ▸ hvε⟩, hzw⟩)
        · have hz' := hz
          rw [hH.figure_eq, Prod.fst_iSup] at hz'
          obtain ⟨a, hza⟩ := mem_iUnion.1 hz'
          obtain ⟨p, -, rfl⟩ := hza
          obtain ⟨ht, hxi⟩ := hH.mem_interior_of_band (a := a) (p := p.1) ⟨_, hz, rfl⟩
          refine absurd ?_ hzJ
          show M.band a (p.1.1, p.1.2) ∈ range J
          rw [ht]
          exact hin a _ hxi fun h => hzone (band_mem_endZone hs (rimLow_subset hεc₀ h) _)
    · rw [hT₁.snd_eq, hT2c, union_empty, hH.figure_eq, Prod.snd_iSup]
      simp [cpK]
    · have hout : ∀ y, (J ∘ E.outEnd) y = βL (0, y) := fun y => hr.apply_outEnd y
      refine subset_antisymm ?_ ?_
      · rintro x ⟨hx, hxJ, hx₂⟩
        obtain ⟨y, hy, e⟩ := hT₁.seam ⟨hx, ((hrange₂').1 hx₂).resolve_left (fun h => h hxJ)⟩
        exact ⟨y, hy, (hout y).trans e⟩
      · rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
        obtain ⟨q, -, hq⟩ := hpc.mark_cover p hp
        have hm : βL (0, p.pt) ∈ βL '' {p | p.1 = 0} := ⟨_, rfl, rfl⟩
        refine mem_of_eq_of_mem (hout p.pt) ⟨hq ▸ hs.endLine_mem _ ?_, hmid hm,
          hrange₂'.2 (Or.inr hm)⟩
        rcases q with b | i
        exacts [⟨hε, hεc₀⟩, ⟨hη, hηc⟩]
  refine ⟨L, E, Cc, J, j₂, T, T', T₂, min η ε, lt_min hη hε, hgl, key G D N T hP hG hT,
    key G' D' N' T' hP' hG' hT', fun x hx => ?_, hZ⟩
  obtain ⟨_, ⟨p, hp, rfl⟩, rfl⟩ := hx
  obtain ⟨q, -, hq⟩ := hpc.mark_cover p hp
  refine ⟨endCircle P P' q, endDepth P P' η ε q, ?_, (hr.apply_outEnd p.pt).trans hq⟩
  rcases q with b | i
  exacts [⟨min_le_right _ _, hεc₀⟩, ⟨min_le_left _ _, hηc⟩]

end FieldTheoryResults.RTDefect

end
