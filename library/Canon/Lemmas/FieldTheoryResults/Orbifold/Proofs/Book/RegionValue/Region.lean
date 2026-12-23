/-
Graphs of a filling read in a slab at the seam of a book.
-/
import Canon.DefectTQFT.Proofs.RT.MappingCylinder.Reframe
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Cut.RowStrands
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionValue.ExactReading
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionValue.SeamInverse

/-!
# Graphs of a filling in a slab at the seam

An embedding of straight points of a slab at the seam into a filling, which reaches the marked
points vertically at strands of the row on the two sides of the slab, shows every graph of the
filling, up to a diffeomorphism of the filling, as a diagram in the box between the places of
these strands, and as a figure of straight points of the slab.

## Main definitions

* `FieldTheoryResults.Orbifold.rowPoints`: the places of some strands of the row.
* `FieldTheoryResults.Orbifold.ReachesRow`: vertical arrival at a strand.

## Main results

* `FieldTheoryResults.Orbifold.eq_of_reachesRow`: one point reaches a strand on a side.
* `FieldTheoryResults.Orbifold.exists_regionDiagram`: the diagram and the figure.
-/

open Set Filter Function Topology RibbonGraphB Manifold CategoryTheory MonoidalCategory DGGPR
open scoped Manifold ContDiff Topology
open DefectTQFT.SurgeryHQFT.OpenBook DefectTQFT.SurgeryHQFT.OpenBook.Model
open DefectTQFT.SurgeryHQFT.OpenBook.Cell (BookShears BookChoices BookScene straightPoint)
open DefectTQFT.SurgeryHQFT.OpenBook.Coordinates (seamPlace openHexagon)
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (rowTable PageStrand)
open SkeinStructure.GraphBasis (innerFigure)

universe v u

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {Cat : Type u} [Category.{v} Cat] [MonoidalCategory Cat] [RightRigidCategory Cat] {n : ℕ}

/-- The places of the strands in `R` of the row, with their colours and directions. -/
def rowPoints (colS : PageStrand n → Cat) (R : Set (Fin (4 * (n + 1)))) : Boundary Cat where
  pts := Coordinates.seamEnd colS '' (Sum.inl '' R)
  finite := Set.toFinite _
  mem_openSquare := by rintro _ ⟨x, -, rfl⟩; exact Coordinates.seamPlace_mem x
  framing_ne_zero := by rintro _ ⟨x, -, rfl⟩; simp [Coordinates.seamEnd]
  position_injective := fun a ha b hb h =>
    (Coordinates.seamBoundary colS).position_injective a (image_subset_range _ _ ha) b
      (image_subset_range _ _ hb) h

omit [Category.{v} Cat] [MonoidalCategory Cat] [RightRigidCategory Cat] in
/-- The places are centred. -/
theorem rowPoints_isCentred (colS : PageStrand n → Cat) (R : Set (Fin (4 * (n + 1)))) :
    (rowPoints colS R).IsCentred := fun a ha =>
  Coordinates.seamBoundary_isCentred colS a (image_subset_range _ _ ha)

variable {w : List (Fin (n - 1) × Bool)} {s : BookShears w} {slack : ℝ}
  {C : BookChoices s slack} {S : DecoratedSurface Cat}
  {N : BordismB (DecoratedSurface.empty : DecoratedSurface Cat).surface S.surface}

/-- Near the end of the slab on the side `top` the map `κ` of straight points is the collar over
a chart at the marked point `p`, the time being affine, the straight point going to that of the
strand `r` and the vector of the point being read, up to a positive factor, as the framing
there; colour and direction are those of the strand. -/
def ReachesRow (E : BookScene C) (t₂ : ℝ) (colS : PageStrand n → Cat)
    (κ : ℝ × ℝ × ℝ → N.carrier) (O : Set (ℝ × ℝ × ℝ)) (top : Bool) (r : Fin (4 * (n + 1)))
    (p : MarkedPoint Cat S.surface) : Prop :=
  colS (.inl r) = p.colour ∧ (!(rowTable n r).2) = (p.positive == top) ∧
    ∃ (ζ : S.surface.carrier → ℝ × ℝ) (P : Set S.surface.carrier) (γ δ y : ℝ),
      IsOpen P ∧ p.pt ∈ P ∧ 0 < γ ∧ 0 < δ ∧ 0 < y ∧ ContMDiffOn (𝓡 2) 𝓘(ℝ, ℝ × ℝ) ∞ ζ P ∧
      seamRead E ⟨(ζ p.pt).1, (ζ p.pt).2⟩ = seamPlace n (.inl r) ∧
      mfderiv (𝓡 2) 𝓘(ℝ, ℝ × ℝ) (fun x => seamRead E ⟨(ζ x).1, (ζ x).2⟩) p.pt p.vec = (y, 0) ∧
      ∀ x ∈ P, ∀ u ∈ Ioo (0 : ℝ) δ,
        (((ζ x).1, (ζ x).2, if top then t₂ + γ * u else E.margin - γ * u) : ℝ × ℝ × ℝ) ∈ O ∧
        κ ((ζ x).1, (ζ x).2, if top then t₂ + γ * u else E.margin - γ * u) =
          N.outCollar (halfLineMk u, x)

/-- The places of the strands are distinct. -/
theorem seamPlace_injective (n : ℕ) : Function.Injective (seamPlace n) := fun x y h =>
  Stages.injective_slant_restPath n (le_antisymm
    (not_lt.1 fun h' => (Coordinates.seamPlace_lt_iff.2 h').ne' (congrArg Prod.snd h))
    (not_lt.1 fun h' => (Coordinates.seamPlace_lt_iff.2 h').ne (congrArg Prod.snd h)))

omit [Category.{v} Cat] [MonoidalCategory Cat] [RightRigidCategory Cat] in
/-- Two points that reach one strand on one side are equal. -/
theorem eq_of_reachesRow {E : BookScene C} {t₂ : ℝ} {colS : PageStrand n → Cat}
    {κ : ℝ × ℝ × ℝ → N.carrier} {O : Set (ℝ × ℝ × ℝ)} {top : Bool} {r : Fin (4 * (n + 1))}
    {p q : MarkedPoint Cat S.surface} (hp : ReachesRow E t₂ colS κ O top r p)
    (hq : ReachesRow E t₂ colS κ O top r q) : p.pt = q.pt := by
  obtain ⟨-, -, ζ, P, γ, δ, y, -, hpP, hγ, hδ, -, -, hz, -, hk⟩ := hp
  obtain ⟨-, -, ζ', P', γ', δ', y', -, hqP, hγ', hδ', -, -, hz', -, hk'⟩ := hq
  obtain ⟨v, hv0, hv⟩ := exists_between (lt_min (mul_pos hγ hδ) (mul_pos hγ' hδ'))
  have h := (hk p.pt hpP (v / γ) ⟨div_pos hv0 hγ,
    (div_lt_iff₀' hγ).2 (hv.trans_le (min_le_left _ _))⟩).2
  have h' := (hk' q.pt hqP (v / γ') ⟨div_pos hv0 hγ',
    (div_lt_iff₀' hγ').2 (hv.trans_le (min_le_right _ _))⟩).2
  have e : (⟨(ζ p.pt).1, (ζ p.pt).2⟩ : ℂ) = ⟨(ζ' q.pt).1, (ζ' q.pt).2⟩ :=
    seamRead_injective E (hz.trans hz'.symm)
  rw [mul_div_cancel₀ _ hγ.ne', show (ζ p.pt).1 = (ζ' q.pt).1 from congrArg Complex.re e,
    show (ζ p.pt).2 = (ζ' q.pt).2 from congrArg Complex.im e] at h
  rw [mul_div_cancel₀ _ hγ'.ne', h] at h'
  exact congrArg Prod.snd (N.injective_outCollar h')

/-- **The diagram of a graph in a slab**, and the figure of straight points that shows it.  A graph
whose coupons are shown by squares that descend in time is not moved. -/
theorem exists_regionDiagram (E : BookScene C) {t₂ : ℝ} (ht : t₂ < E.margin)
    (colS : PageStrand n → Cat) (R : Set (Fin (4 * (n + 1)))) {O : Set (ℝ × ℝ × ℝ)}
    (hO : IsOpen O) (hOmem : ∀ p ∈ O, straightPoint p ∈ openHexagon n ∧ p.2.2 ∈ Ioo t₂ E.margin)
    {κ : ℝ × ℝ × ℝ → N.carrier} (hκ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ κ O)
    (hκi : InjOn κ O)
    (hκo : ∀ p ∈ O,
      (-Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
        N.orientation κ p)
    (hcov : (𝓡∂ (2 + 1)).interior N.carrier ⊆ κ '' O)
    (e : ↥S.marks → Bool × Fin (4 * (n + 1))) (heR : ∀ i, (e i).2 ∈ R)
    (hcover : ∀ top, ∀ r ∈ R, ∃ i, e i = (top, r))
    (hreach : ∀ i, ReachesRow E t₂ colS κ O (e i).1 (e i).2 i.1)
    (T : CobordismGraph (S := DecoratedSurface.empty) (S' := S) N) :
    ∃ (T' : CobordismGraph (S := DecoratedSurface.empty) (S' := S) N)
      (Ed : Diagram (rowPoints colS R) (rowPoints colS R)) (F₀ : Figure Cat),
      (∀ m, (⟨N, T, m⟩ : DecoratedCobordism DecoratedSurface.empty S).IsDiffeomorphic
        ⟨N, T', m⟩) ∧
      Ed.support ∩ openCube ⊆ seamBox E t₂ '' O ∧
      F₀.map (seamBox E t₂) = Ed.figure ∧
      (∀ p, (∃ z ∈ F₀.1, z.1 = p) ∨ (∃ q ∈ F₀.2, ∃ x, q.1 x = p) →
        p ∈ O ∨ ∃ r ∈ R, straightPoint p = Cell.centroid (Stages.slots n) (rowTable n r) ∧
          p.2.2 ∈ ({t₂, E.margin} : Set ℝ)) ∧
      T'.figure = Figure.image (𝓡∂ (2 + 1)) κ
        (({z ∈ F₀.1 | z.1.2.2 ∈ Ioo t₂ E.margin}, F₀.2) : Figure Cat) ∧
      ((∀ w ∈ T.figure.2, ∃ f : ℝ × ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ∞ f ∧
        (∀ q ∈ unitSquare, f q ∈ O ∧ Function.Injective (fderiv ℝ f q) ∧
          (fderiv ℝ f q (0, 1)).2.2 < 0) ∧
        IsSameCoupon (fun q => κ (f q)) w.1) → T' = T) := by
  classical
  obtain ⟨hRo, Sv, hSv, hleft, hdet⟩ := exists_seamCoordinates E ht
  set Ψ := seamBox E t₂
  have hL : 0 < E.margin - t₂ := sub_pos.2 ht
  have hΨi : Function.Injective Ψ := seamBox_injective E ht
  have hΨd : ∀ p, DifferentiableAt ℝ Ψ p := differentiable_seamBox E t₂
  -- the image of the slab
  set U := Ψ '' O
  have hU : IsOpen U := by
    rw [show U = range Ψ ∩ Sv ⁻¹' O from ?_]
    · exact hSv.continuousOn.isOpen_inter_preimage hRo hO
    · ext y
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨mem_range_self p, by rw [mem_preimage, hleft]; exact hp⟩
      · rintro ⟨⟨p, rfl⟩, hp⟩
        rw [mem_preimage, hleft] at hp
        exact ⟨p, hp, rfl⟩
  have hUR : U ⊆ range Ψ := image_subset_range _ _
  have hUc : U ⊆ openCube := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨hh, h₁, h₂⟩ := hOmem p hp
    exact ⟨seamRead_mem_openSquare E hh, div_pos (by linarith) hL,
      (div_lt_one hL).2 (by linarith)⟩
  set β := κ ∘ Sv
  have hSU : MapsTo Sv U O := by
    rintro _ ⟨p, hp, rfl⟩
    rwa [hleft]
  have hβ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ β U :=
    hκ.comp (hSv.mono hUR).contMDiffOn hSU
  have hβi : InjOn β U := by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ e'
    simp only [β, Function.comp_apply, hleft] at e'
    rw [hκi hp hq e']
  have hSd : ∀ y ∈ range Ψ, DifferentiableAt ℝ Sv y := fun y hy =>
    (hSv.contDiffAt (hRo.mem_nhds hy)).differentiableAt (by simp)
  have hβo : ∀ p ∈ U, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      N.orientation β p := fun p hp =>
    (hκo _ (hSU hp)).comp
      (Manifold.Orientation.preservesAt_neg_of_det_mfderiv_neg rfl rfl
        (D := fderiv ℝ Sv p) mfderiv_eq_fderiv (by
          have := hdet p (hUR hp)
          show ContinuousLinearMap.det (fderiv ℝ Sv p) < 0
          rwa [clm_det_eq_det3]))
      ((hκ.contMDiffAt (hO.mem_nhds (hSU hp))).mdifferentiableAt (by simp))
      (hSd p (hUR hp)).mdifferentiableAt
  -- the ends, with the framings that the marked points give
  choose ζ P γ δ y hP hpP hγ hδ hy hζ hζp hζv hζk using fun i => (hreach i).2.2
  have hinj : Function.Injective e := fun i j h =>
    Subtype.ext (S.injOn_pt i.2 j.2 (eq_of_reachesRow (h ▸ hreach i) (hreach j)))
  -- the factor of the framing at a place of a face
  let μ : Bool → ℝ × ℝ → ℝ := fun top q =>
    if h : ∃ i, (e i).1 = top ∧ seamPlace n (.inl (e i).2) = q then y h.choose else 1
  have hμ : ∀ top q, 0 < μ top q := fun top q => by
    by_cases h : ∃ i, (e i).1 = top ∧ seamPlace n (.inl (e i).2) = q
    · simp only [μ, dif_pos h]
      exact hy _
    · simp only [μ, dif_neg h]
      exact one_pos
  set B := rowPoints colS R
  have hμe : ∀ i, μ (e i).1 (seamPlace n (.inl (e i).2)) = y i := fun i => by
    have h : ∃ j, (e j).1 = (e i).1 ∧
        seamPlace n (.inl (e j).2) = seamPlace n (.inl (e i).2) := ⟨i, rfl, rfl⟩
    have hpos := B.position_injective _
      (mem_image_of_mem _ (mem_image_of_mem Sum.inl (heR h.choose))) _
      (mem_image_of_mem _ (mem_image_of_mem Sum.inl (heR i))) h.choose_spec.2
    have hr : (e h.choose).2 = (e i).2 := Sum.inl_injective
      (seamPlace_injective n (congrArg Prod.fst hpos))
    simp only [μ, dif_pos h, hinj (Prod.ext h.choose_spec.1 hr)]
  let b : ↥S.marks → (ℝ × ℝ) × (ℝ × ℝ) × Cat × Bool := fun i =>
    ((seamPlace n (.inl (e i).2)), (y i, 0), colS (.inl (e i).2), !(rowTable n (e i).2).2)
  have hbmem : ∀ i, b i ∈ (if (e i).1 then B.reframe (μ true) (hμ true)
      else B.reframe (μ false) (hμ false)).pts := fun i => by
    have hb : ((seamPlace n (.inl (e i).2)), ((1 : ℝ), (0 : ℝ)), colS (.inl (e i).2),
        !(rowTable n (e i).2).2) ∈ B.pts :=
      mem_image_of_mem _ (mem_image_of_mem Sum.inl (heR i))
    have hbi : b i = (seamPlace n (.inl (e i).2),
        μ (e i).1 (seamPlace n (.inl (e i).2)) • ((1 : ℝ), (0 : ℝ)), colS (.inl (e i).2),
        !(rowTable n (e i).2).2) := by
      simp [b, hμe]
    rw [hbi]
    cases (e i).1 <;> exact ⟨_, hb, rfl⟩
  have hreachM : ∀ i, ReachesMark β U (e i).1 (b i) i.1 := fun i => by
    refine ⟨(hreach i).1, (hreach i).2.1, fun x => seamRead E ⟨(ζ i x).1, (ζ i x).2⟩, P i,
      γ i / (E.margin - t₂), δ i, hP i, hpP i, div_pos (hγ i) hL, hδ i,
      (contDiff_seamRead_pair E).contMDiff.comp_contMDiffOn (hζ i), hζp i, hζv i,
      fun x hx u hu => ?_⟩
    obtain ⟨hm, hk⟩ := hζk i x hx u hu
    have key : (((seamRead E ⟨(ζ i x).1, (ζ i x).2⟩).1, (seamRead E ⟨(ζ i x).1, (ζ i x).2⟩).2,
        RibbonGraphB.level (e i).1 - outward (e i).1 * (γ i / (E.margin - t₂) * u)) : ℝ × ℝ × ℝ) =
        Ψ ((ζ i x).1, (ζ i x).2, if (e i).1 then t₂ + γ i * u else E.margin - γ i * u) := by
      refine Prod.ext rfl (Prod.ext rfl ?_)
      show _ = (E.margin - _) / (E.margin - t₂)
      cases (e i).1 <;> simp only [RibbonGraphB.level, outward, if_true, if_false,
        Bool.false_eq_true] <;> field_simp <;> ring
    rw [key]
    exact ⟨mem_image_of_mem _ hm, by show κ (Sv (Ψ _)) = _; rw [hleft]; exact hk⟩
  have hcov' : ∀ top, ∀ a ∈ (if top then B.reframe (μ true) (hμ true)
      else B.reframe (μ false) (hμ false)).pts, ∃ i, ((e i).1, b i) = (top, a) := fun top a ha => by
    have : a ∈ (fun c => (c.1, μ top c.1 • c.2.1, c.2.2)) '' B.pts := by cases top <;> exact ha
    obtain ⟨_, ⟨_, ⟨r, hr, rfl⟩, rfl⟩, rfl⟩ := this
    obtain ⟨i, hi⟩ := hcover top r hr
    obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ hi
    exact ⟨i, by simp [b, Coordinates.seamEnd, hμe]⟩
  have hT : ∀ h, ∀ x ∈ T.diagram.support ∩ openCube, T.chart h x ∈ β '' U := fun h x hx => by
    have hint := (isLocalDiffeomorphAt_chart T.isOpen_nhd (T.contMDiffOn_chart h)
      (T.preservesAt_chart h) (T.support_subset_nhd hx)).2
    obtain ⟨p, hp, e'⟩ := hcov hint
    exact ⟨Ψ p, mem_image_of_mem _ hp, by show κ (Sv (Ψ p)) = _; rw [hleft]; exact e'⟩
  obtain ⟨T', E₁, hdiff, hsupp, hfig, hexact⟩ :
      ∃ (T' : CobordismGraph (S := DecoratedSurface.empty) (S' := S) N)
        (E₁ : Diagram (B.reframe (μ false) (hμ false)) (B.reframe (μ true) (hμ true))),
        (∀ m, (⟨N, T, m⟩ : DecoratedCobordism DecoratedSurface.empty S).IsDiffeomorphic
          ⟨N, T', m⟩) ∧ E₁.support ∩ openCube ⊆ U ∧
        T'.figure = Figure.image (𝓡∂ (2 + 1)) β (innerFigure E₁.figure) ∧
        ((∀ w ∈ T.figure.2, ∃ f : ℝ × ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ∞ f ∧
          (∀ q ∈ unitSquare, f q ∈ O ∧ Function.Injective (fderiv ℝ f q) ∧
            (fderiv ℝ f q (0, 1)).2.2 < 0) ∧
          IsSameCoupon (fun q => κ (f q)) w.1) → T' = T) := by
    by_cases hup : ∀ w ∈ T.figure.2, ∃ f : ℝ × ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ∞ f ∧
        (∀ q ∈ unitSquare, f q ∈ O ∧ Function.Injective (fderiv ℝ f q) ∧
          (fderiv ℝ f q (0, 1)).2.2 < 0) ∧ IsSameCoupon (fun q => κ (f q)) w.1
    · obtain ⟨E₁, h₁, h₂⟩ := exists_diagram_of_upright hU hUc hβ hβi hβo
        (fun i => ((e i).1, b i)) hbmem hreachM hcov' T hT fun w hw => by
          obtain ⟨f, hf, hfq, hs⟩ := hup w hw
          refine ⟨Ψ ∘ f, (contDiff_seamBox E t₂).comp hf, fun q hq => ?_,
            by simpa only [β, Function.comp_apply, hleft] using hs⟩
          obtain ⟨hfO, hfi, hf2⟩ := hfq q hq
          have hfd := hf.differentiable (by simp) q
          refine ⟨mem_image_of_mem _ hfO, ?_, ?_⟩
          · rw [fderiv_comp q (hΨd _) hfd, ContinuousLinearMap.coe_comp]
            refine Function.Injective.comp ?_ hfi
            refine Function.LeftInverse.injective (g := fderiv ℝ Sv (Ψ (f q))) fun v => ?_
            have hid := fderiv_comp (f q) (hSd _ (mem_range_self _)) (hΨd (f q))
            rw [show Sv ∘ Ψ = id from funext hleft, fderiv_id] at hid
            exact (DFunLike.congr_fun hid v).symm
          · have h₃ : HasFDerivAt (fun q => (Ψ (f q)).2.2) ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
                ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp (fderiv ℝ (Ψ ∘ f) q))) q :=
              hasFDerivAt_snd.comp q
                (hasFDerivAt_snd.comp q ((hΨd _).comp q hfd).hasFDerivAt)
            have h₄ : HasFDerivAt (fun q => (Ψ (f q)).2.2)
                ((E.margin - t₂)⁻¹ • -((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
                  ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp (fderiv ℝ f q)))) q :=
              (((hasFDerivAt_snd.comp q (hasFDerivAt_snd.comp q hfd.hasFDerivAt)).const_sub
                E.margin).const_smul (E.margin - t₂)⁻¹).congr_of_eventuallyEq
                (.of_forall fun p => by
                  show (E.margin - (f p).2.2) / (E.margin - t₂) = _
                  simp [div_eq_inv_mul])
            have h₅ := DFunLike.congr_fun (h₃.unique h₄) (0, 1)
            simp only [ContinuousLinearMap.comp_apply] at h₅
            refine lt_of_lt_of_eq ?_ h₅.symm
            simpa using mul_neg_of_pos_of_neg (inv_pos.2 hL) hf2
      exact ⟨T, E₁, fun m => ⟨Diffeomorph.refl _ _ _, CGP.isBordismEquiv_refl _,
        BordismFigure.map_id_eq _, rfl⟩, h₁, h₂, fun _ => rfl⟩
    · obtain ⟨T', E₁, h₁, h₂, h₃⟩ := exists_diagram_of_filling hU hUc hβ hβi hβo
        (fun i => ((e i).1, b i)) hbmem hreachM hcov' T hT
      exact ⟨T', E₁, h₁, h₂, h₃, fun h => absurd h hup⟩
  -- the framings at the ends made those of the row
  set ν : Bool → ℝ × ℝ → ℝ := fun top q => (μ top q)⁻¹
  have hν : ∀ top q, 0 < ν top q := fun top q => inv_pos.2 (hμ top q)
  have hback : ∀ top, ((B.reframe (μ top) (hμ top)).reframe (ν top) (hν top)) = B := fun top => by
    have hp : ((B.reframe (μ top) (hμ top)).reframe (ν top) (hν top)).pts = B.pts := by
      show (fun c => _) '' ((fun c => _) '' B.pts) = B.pts
      rw [image_image]
      refine (image_congr fun a _ => ?_).trans (image_id' _)
      simp [ν, smul_smul, inv_mul_cancel₀ (hμ top a.1).ne']
    rcases B with ⟨pts, _, _, _, _⟩
    simp only [Boundary.reframe] at hp ⊢
    congr
  obtain ⟨Ed, hEd⟩ : ∃ Ed : Diagram B B, Ed.figure = E₁.figure := by
    have := E₁.figure_reframe ν hν
    generalize E₁.reframe ν hν = X at this
    revert X
    rw [hback, hback]
    exact fun X h => ⟨X, h⟩
  have hsupp' : Ed.support ∩ openCube ⊆ U := by
    have : Ed.support = E₁.support := Set.ext fun p => by
      rw [Diagram.mem_support_iff_figure, Diagram.mem_support_iff_figure, hEd]
    rwa [this]
  -- the points of the diagram
  have hpts : ∀ x ∈ Ed.support, x ∈ U ∨ ∃ r ∈ R, ∃ top : Bool,
      x = Ψ ((Cell.centroid (Stages.slots n) (rowTable n r)).re,
        (Cell.centroid (Stages.slots n) (rowTable n r)).im,
        if top then t₂ else E.margin) := fun x hx => by
    rcases DGGPR.mem_openCube_or_face Ed hx with hc | ⟨top, a, ha, rfl⟩
    · exact Or.inl (hsupp' ⟨hx, hc⟩)
    · have ha' : a ∈ B.pts := by simpa using ha
      obtain ⟨_, ⟨r, hr, rfl⟩, rfl⟩ := ha'
      refine Or.inr ⟨r, hr, top, Eq.symm (Prod.ext ?_ (Prod.ext ?_ ?_))⟩
      · show (seamRead E (Cell.centroid (Stages.slots n) (rowTable n r))).1 = _
        rw [(seamRead_eventuallyEq E r).self_of_nhds]
        simp [Coordinates.seamEnd, seamPlace]
      · show (seamRead E (Cell.centroid (Stages.slots n) (rowTable n r))).2 = _
        rw [(seamRead_eventuallyEq E r).self_of_nhds]
        simp [Coordinates.seamEnd, Coordinates.slant]
      · show (E.margin - _) / (E.margin - t₂) = _
        cases top <;> simp [RibbonGraphB.level, div_self hL.ne']
  have hsR : Ed.support ⊆ range Ψ := fun x hx => by
    rcases hpts x hx with h | ⟨r, -, top, rfl⟩
    exacts [hUR h, mem_range_self _]
  -- read back
  obtain ⟨c, hc, -, hc1, Q, hQ, hQN, hc0⟩ :=
    Manifold.exists_contDiff_eq_one_near Ed.isCompact_support hRo hsR
  set Sg : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun x => c x • Sv x
  have hSg : Differentiable ℝ Sg := fun x => by
    by_cases hx : x ∈ Q
    · exact (hc.differentiable (by simp) x).smul (hSd x (hQN hx))
    · refine (differentiableAt_const (0 : ℝ × ℝ × ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [hQ.isClosed.isOpen_compl.mem_nhds hx] with z hz
      simp [Sg, hc0 z hz]
  have hev : ∀ x ∈ Ed.support, Sg =ᶠ[𝓝 x] Sv := fun x hx => by
    filter_upwards [eventually_nhdsSet_iff_forall.1 hc1 x hx] with z hz
    simp [Sg, hz]
  have hΨS : ∀ x ∈ Ed.support, Ψ ∘ Sg =ᶠ[𝓝 x] id := fun x hx => by
    filter_upwards [hev x hx, hRo.mem_nhds (hsR hx)] with z hz hzR
    obtain ⟨p, rfl⟩ := hzR
    simp [hz, hleft]
  set F₀ := Ed.figure.map Sg
  have hF₀ : F₀.map Ψ = Ed.figure := by
    rw [Figure.map_map hSg hΨd]
    refine (Figure.map_congr (fun z hz => hΨS _ (Ed.fst_mem_support_of_mem_figure hz))
      fun q hq x => (hΨS _ (Ed.apply_mem_support_of_mem_figure hq x)).self_of_nhds).trans ?_
    exact Figure.map_id _
  refine ⟨T', Ed, F₀, hdiff, hsupp', hF₀, fun p hp => ?_, ?_, hexact⟩
  · obtain ⟨x, hx, rfl⟩ : ∃ x ∈ Ed.support, Sv x = p := by
      rcases hp with ⟨_, ⟨z, hz, rfl⟩, rfl⟩ | ⟨_, ⟨q, hq, rfl⟩, x, rfl⟩
      · exact ⟨_, Ed.fst_mem_support_of_mem_figure hz,
          (hev _ (Ed.fst_mem_support_of_mem_figure hz)).self_of_nhds.symm⟩
      · exact ⟨_, Ed.apply_mem_support_of_mem_figure hq x,
          (hev _ (Ed.apply_mem_support_of_mem_figure hq x)).self_of_nhds.symm⟩
    rcases hpts x hx with ⟨q, hq, rfl⟩ | ⟨r, hr, top, rfl⟩
    · exact Or.inl (by rw [hleft]; exact hq)
    · refine Or.inr ⟨r, hr, by rw [hleft]; rfl, ?_⟩
      rw [hleft]
      cases top <;> simp
  · rw [hfig, ← hEd]
    have hinner : innerFigure Ed.figure =
        Figure.map Ψ (({z ∈ F₀.1 | z.1.2.2 ∈ Ioo t₂ E.margin}, F₀.2) : Figure Cat) := by
      refine Prod.ext ?_ (congrArg Prod.snd hF₀).symm
      show {z ∈ Ed.figure.1 | z.1 ∈ openCube} = _
      rw [← hF₀]
      simp only [Figure.map]
      ext z
      constructor
      · rintro ⟨⟨z, hz, rfl⟩, -, hc₂⟩
        refine ⟨z, ⟨hz, ?_⟩, rfl⟩
        obtain ⟨h₁, h₂⟩ := hc₂
        rw [show (Ψ z.1).2.2 = (E.margin - z.1.2.2) / (E.margin - t₂) from rfl] at h₁ h₂
        rw [lt_div_iff₀ hL] at h₁
        rw [div_lt_one hL] at h₂
        exact ⟨by linarith, by linarith⟩
      · rintro ⟨z, ⟨hz, hzt⟩, rfl⟩
        refine ⟨⟨z, hz, rfl⟩, ?_⟩
        have hmem : (Ψ z.1) ∈ Ed.support :=
          Ed.fst_mem_support_of_mem_figure (z := (Ψ z.1, fderiv ℝ Ψ z.1 z.2.1,
            fderiv ℝ Ψ z.1 z.2.2.1, z.2.2.2)) ((congrArg Prod.fst hF₀).subset ⟨z, hz, rfl⟩)
        rcases DGGPR.mem_openCube_or_face Ed hmem with hc | ⟨top, a, -, e'⟩
        · exact hc
        · exfalso
          have := congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) e'
          simp only [Ψ, seamBox] at this
          cases top <;> simp [RibbonGraphB.level, div_eq_iff hL.ne', sub_eq_zero] at this <;>
            linarith [hzt.1, hzt.2]
    rw [hinner]
    have hmemU : ∀ z ∈ ({z ∈ F₀.1 | z.1.2.2 ∈ Ioo t₂ E.margin} : Set _), Ψ z.1 ∈ U := by
      rintro _ ⟨⟨z, hz, rfl⟩, hzt⟩
      have hx := Ed.fst_mem_support_of_mem_figure hz
      dsimp only at hzt ⊢
      rw [(hev _ hx).self_of_nhds] at hzt ⊢
      rcases hpts _ hx with h | ⟨r, -, top, e'⟩
      · obtain ⟨p, hp, e''⟩ := h
        rw [← e'', hleft]
        exact mem_image_of_mem _ hp
      · exfalso
        rw [e', hleft] at hzt
        cases top <;> simp at hzt
    rw [SkeinStructure.GraphBasis.image_map β _ (fun z _ => hΨd _) fun z hz =>
      (hβ.contMDiffAt (hU.mem_nhds (hmemU z hz))).mdifferentiableAt (by simp)]
    rw [show β ∘ Ψ = κ from funext fun p => congrArg κ (hleft p)]

end FieldTheoryResults.Orbifold

end
