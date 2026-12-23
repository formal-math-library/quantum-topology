/-
Bands in the interior of a 3-manifold.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Position.Straight.BandsExistence
import Canon.Lemmas.TopManifold.Double
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.DiscRetreat
import Canon.Other.Proofs.Lemmas.Manifold.Surface.PlanarRegion

/-!
# Bands in the interior

The part of a family of bands in the interior of a pared manifold is a surface without boundary
with a bicollar, no component of it is compact, and its loops that die in the interior die in it.
The interior is irreducible with the manifold.

## Main results

* `SkeinStructure.Guts.isIrreducible_compl_boundary`
* `SkeinStructure.Guts.IsBandFamily.exists_interior_collar`
* `SkeinStructure.Guts.IsBandFamily.not_isCompact_connectedComponentIn`
* `SkeinStructure.Guts.IsBandFamily.discsRetreat`
-/

open Set Metric Function Topology
open Canon (HasPlaneCharts)
open scoped unitInterval

noncomputable section

namespace SkeinStructure.Guts

variable {X : Type} [TopologicalSpace X] {P : Set X}

/-- The boundary of a manifold is closed, so the interior is open. -/
theorem isOpen_compl_boundary (hM : TopManifold.IsTopologicalManifold 3 X) :
    IsOpen (TopManifold.boundary 3 X)ᶜ :=
  (TopManifold.isClosed_boundary_of_forall_exists_chart hM.exists_halfSpace_chart).isOpen_compl

/-- The interior of an irreducible manifold is irreducible. -/
theorem isIrreducible_compl_boundary (hM : TopManifold.IsTopologicalManifold 3 X)
    (hX : Manifold3.IsIrreducible X) :
    Manifold3.IsIrreducible ↥(TopManifold.boundary 3 X)ᶜ := by
  intro c hc
  have hN := isOpen_compl_boundary hM
  obtain ⟨f, hf, hfo, hfS⟩ := hX (Subtype.val ∘ c) (hN.isOpenEmbedding_subtypeVal.comp hc)
  set B : Set (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ < 1}
  have hin : ∀ x, f x ∈ (TopManifold.boundary 3 X)ᶜ := fun x => by
    rcases (mem_closedBall_zero_iff.1 x.2).lt_or_eq with h | h
    · have hB : IsOpen B := isOpen_lt (continuous_norm.comp continuous_subtype_val) continuous_const
      let j : B → EuclideanSpace ℝ (Fin 3) := fun z => z
      have hj : IsOpenEmbedding j := ⟨IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal, by
        rw [show range j = ball 0 1 from ?_]
        · exact isOpen_ball
        ext z
        exact ⟨fun ⟨w, hw⟩ => hw ▸ mem_ball_zero_iff.2 w.2, fun hz =>
          ⟨⟨⟨z, ball_subset_closedBall hz⟩, mem_ball_zero_iff.1 hz⟩, rfl⟩⟩⟩
      have hg : IsOpenEmbedding fun z : B => f z := ⟨hf.comp IsEmbedding.subtypeVal, by
        rwa [show range (fun z : B => f z) = f '' B from (image_eq_range f B).symm]⟩
      have : Nonempty B := ⟨⟨x, h⟩⟩
      show f ((⟨x, h⟩ : B) : closedBall _ _) ∉ TopManifold.boundary 3 X
      rw [TopManifold.mem_boundary_iff_of_isOpenEmbedding hg]
      exact TopManifold.notMem_boundary_of_mem_source (hj.toOpenPartialHomeomorph j) trivial
    · obtain ⟨z, hz⟩ := hfS.subset ⟨x, h, rfl⟩
      exact hz ▸ (c (z, 0)).2
  refine ⟨fun x => ⟨f x, hin x⟩, hf.codRestrict _ hin, ?_, ?_⟩
  · convert hfo.preimage continuous_subtype_val using 1
    ext ⟨y, hy⟩
    exact ⟨fun ⟨w, hw, e⟩ => ⟨w, hw, congrArg Subtype.val e⟩,
      fun ⟨w, hw, e⟩ => ⟨w, hw, Subtype.ext e⟩⟩
  · refine Subtype.val_injective.image_injective ?_
    rw [image_image]
    exact hfS.trans (by rw [← range_comp]; rfl)

variable {k l : ℕ} {a : Fin k → C(Circle × I, X)} {q : Fin l → C(I × I, X)}

/-- The middle of collar coordinates meets the boundary over the frontier of the base. -/
theorem IsBandChart.mem_boundary_iff {T : Set X} {base : Set ℂ} {c : ↥base × ℝ → X}
    (hsub : P ⊆ TopManifold.boundary 3 X) (hc : IsBandChart P T base c) (y : base) :
    c (y, 0) ∈ TopManifold.boundary 3 X ↔ (y : ℂ) ∉ interior base := by
  refine ⟨fun h => (mem_frontier_of_mem_boundary hc.isOpenEmbedding h).2, fun h => ?_⟩
  by_cases hy : c (y, 0) ∈ P ∩ parabolic P
  · exact hsub hy.1
  rcases hc.chart y hy with h' | ⟨ψ, hs, h0, -, -, hiff⟩
  · exact absurd h' h
  · exact mem_boundary_of_chart hc.isOpenEmbedding hs h0 hiff 0

/-- A plane parametrisation of an open part of the middle of collar coordinates meets the
boundary outside the interior of its domain. -/
theorem IsBandChart.notMem_boundary_iff {T : Set X} {base : Set ℂ} {c : ↥base × ℝ → X}
    (hsub : P ⊆ TopManifold.boundary 3 X) (hc : IsBandChart P T base c) {K : Set ℂ} {g : K → X}
    (hg : IsEmbedding g) (hgT : range g ⊆ T) (hgo : IsOpen (Subtype.val ⁻¹' range g : Set T))
    (w : K) : g w ∉ TopManifold.boundary 3 X ↔ (w : ℂ) ∈ interior K := by
  classical
  set c₀ : base → X := fun y => c (y, 0) with hc₀
  have hc₀e : IsEmbedding c₀ := hc.isOpenEmbedding.isEmbedding.comp (isEmbedding_prodMkLeft 0)
  have hr : range c₀ = T := hc.range_zero
  obtain ⟨e, he⟩ : ∃ e : K → base, ∀ w, c₀ (e w) = g w :=
    ⟨fun w => (hr.ge (hgT (mem_range_self w))).choose,
      fun w => (hr.ge (hgT (mem_range_self w))).choose_spec⟩
  have hee : IsEmbedding e := .of_comp
    (hc₀e.isInducing.continuous_iff.2 (by rw [show c₀ ∘ e = g from funext he]; exact hg.continuous))
    hc₀e.continuous (by rw [show c₀ ∘ e = g from funext he]; exact hg)
  have heo : IsOpen (range e) := by
    convert hgo.preimage (hc₀e.continuous.subtype_mk fun y => hr.le (mem_range_self y)) using 1
    ext y
    exact ⟨fun ⟨w, hw⟩ => ⟨w, by rw [← he, hw]⟩, fun ⟨w, hw⟩ => ⟨w, hc₀e.injective
      ((he w).trans hw)⟩⟩
  rw [← he w, hc.mem_boundary_iff hsub, not_not]
  constructor <;> intro h
  · obtain ⟨O, hO, hOe⟩ := isOpen_induced_iff.1 heo
    set U := interior base ∩ O
    have hU : IsOpen U := isOpen_interior.inter hO
    have hUe : ∀ y ∈ U, ∃ w : K, (e w : ℂ) = y := fun y hy => by
      obtain ⟨w, hw⟩ := hOe.subset (show (⟨y, interior_subset hy.1⟩ : base) ∈ _ from hy.2)
      exact ⟨w, congrArg Subtype.val hw⟩
    let f : ℂ → ℂ := fun y => if hy : y ∈ U then ((hUe y hy).choose : ℂ) else 0
    have hfU : ∀ y (hy : y ∈ U), ∃ w : K, f y = w ∧ (e w : ℂ) = y := fun y hy =>
      ⟨(hUe y hy).choose, dif_pos hy, (hUe y hy).choose_spec⟩
    have hfc : ContinuousOn f U := by
      rw [continuousOn_iff_continuous_domRestrict]
      have : U.domRestrict f = fun y : U => ((hUe y y.2).choose : ℂ) :=
        funext fun y => dif_pos y.2
      rw [this]
      refine continuous_subtype_val.comp (hee.isInducing.continuous_iff.2
        (IsInducing.subtypeVal.continuous_iff.2 ?_))
      rw [show (Subtype.val ∘ e ∘ fun y : U => (hUe y y.2).choose) = Subtype.val from
        funext fun y => (hUe y y.2).choose_spec]
      exact continuous_subtype_val
    have hfi : InjOn f U := fun y hy y' hy' h => by
      obtain ⟨w, hw, hw'⟩ := hfU y hy
      obtain ⟨v, hv, hv'⟩ := hfU y' hy'
      rw [← hw', ← hv', Subtype.ext (hw.symm.trans (h.trans hv))]
    have hopen := Canon.isOpen_image_of_planeCharts Canon.hasPlaneCharts_plane
      Canon.hasPlaneCharts_plane hU hfc hfi
    refine interior_maximal ?_ hopen ⟨e w, ⟨h, hOe.superset (mem_range_self w)⟩, ?_⟩
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨v, hv, -⟩ := hfU y hy
      exact hv ▸ v.2
    · obtain ⟨v, hv, hv'⟩ := hfU _ ⟨h, hOe.superset (mem_range_self w)⟩
      rw [hv, hee.injective (Subtype.ext hv')]
  · let f : ℂ → ℂ := fun z => if hz : z ∈ K then (e ⟨z, hz⟩ : ℂ) else 0
    have hf : ∀ v : K, f v = e v := fun v => dif_pos v.2
    have hfc : ContinuousOn f K := by
      rw [continuousOn_iff_continuous_domRestrict]
      rw [show K.domRestrict f = fun v : K => (e v : ℂ) from funext hf]
      exact continuous_subtype_val.comp hee.continuous
    have hfi : InjOn f K := fun y hy z hz h => congrArg Subtype.val (hee.injective
      (Subtype.ext ((hf ⟨y, hy⟩).symm.trans (h.trans (hf ⟨z, hz⟩)))))
    refine interior_maximal ?_ (Canon.isOpen_image_of_planeCharts Canon.hasPlaneCharts_plane
      Canon.hasPlaneCharts_plane isOpen_interior (hfc.mono interior_subset)
      (hfi.mono interior_subset)) ⟨w, h, hf w⟩
    rintro _ ⟨y, hy, rfl⟩
    exact (hf ⟨y, interior_subset hy⟩) ▸ (e _).2

/-- Each band is open in the union of the bands. -/
theorem IsBandFamily.isOpen_band [T2Space X] (H : IsBandFamily P a q) (s : Fin k ⊕ Fin l) :
    IsOpen (Subtype.val ⁻¹' Sum.elim (fun i => range (a i)) (fun j => range (q j)) s :
      Set (bandUnion a q)) := by
  set T : Fin k ⊕ Fin l → Set X := Sum.elim (fun i => range (a i)) (fun j => range (q j))
  have hc : ∀ i, IsClosed (T i) := by
    rintro (i | j)
    exacts [(isCompact_range (a i).continuous).isClosed, (isCompact_range (q j).continuous).isClosed]
  have hrest : IsClosed (⋃ i : {i // i ≠ s}, T i) := isClosed_iUnion_of_finite fun i => hc i
  convert hrest.isOpen_compl.preimage (continuous_subtype_val (p := (· ∈ bandUnion a q))) using 1
  ext ⟨x, hx⟩
  simp only [mem_preimage, mem_compl_iff, mem_iUnion, not_exists]
  refine ⟨fun h i hi => disjoint_left.1 (H.disjoint i.2) hi h, fun h => ?_⟩
  have : ∃ i, x ∈ T i := by
    rcases hx with hx | hx <;> obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    exacts [⟨.inl i, hi⟩, ⟨.inr i, hi⟩]
  obtain ⟨i, hi⟩ := this
  by_cases h' : i = s
  · exact h' ▸ hi
  · exact absurd hi (h ⟨i, h'⟩)

/-- The interior points of an annulus of a family are over the open annulus. -/
theorem IsBandFamily.annulus_notMem_boundary_iff [T2Space X]
    (hsub : P ⊆ TopManifold.boundary 3 X) (H : IsBandFamily P a q) (i : Fin k) (p : Circle × I) :
    a i p ∉ TopManifold.boundary 3 X ↔ (0 : ℝ) < p.2 ∧ (p.2 : ℝ) < 1 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hP : ¬ (p.2 = 0 ∨ p.2 = 1) := fun h' => h (hsub (((H.annulus i).2.2 p).2 h'))
    rw [not_or] at hP
    exact ⟨p.2.2.1.lt_of_ne fun e => hP.1 (Subtype.ext e.symm),
      p.2.2.2.lt_of_ne fun e => hP.2 (Subtype.ext e)⟩
  obtain ⟨base, c, hc⟩ := H.exists_isBandChart
  have hn : ‖(roundPieceHomeomorph p : ℂ)‖ = 1 + (p.2 : ℝ) := by
    show ‖((1 + (p.2 : ℝ) : ℝ) : ℂ) * (p.1 : ℂ)‖ = _
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by linarith [p.2.2.1] : (0 : ℝ) ≤ 1 + p.2)]
  have hw : (roundPieceHomeomorph p : ℂ) ∈ interior roundPiece :=
    interior_maximal (s := roundPiece) (t := {w : ℂ | 1 < ‖w‖ ∧ ‖w‖ < 2})
      (fun w hw => ⟨hw.1.le, hw.2.le⟩)
      ((isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const))
      (show 1 < ‖(roundPieceHomeomorph p : ℂ)‖ ∧ ‖(roundPieceHomeomorph p : ℂ)‖ < 2 by
        rw [hn]; constructor <;> linarith [h.1, h.2])
  have := (hc.notMem_boundary_iff hsub (g := a i ∘ roundPieceHomeomorph.symm)
    ((H.annulus i).1.comp roundPieceHomeomorph.symm.isEmbedding)
    (by rw [roundPieceHomeomorph.symm.surjective.range_comp]
        exact fun x hx => .inl (mem_iUnion.2 ⟨i, hx⟩))
    (by rw [roundPieceHomeomorph.symm.surjective.range_comp]; exact H.isOpen_band (.inl i))
    (roundPieceHomeomorph p)).2 hw
  simpa using this

/-- The interior points of a square of a family are over the open square. -/
theorem IsBandFamily.square_notMem_boundary_iff [T2Space X]
    (hsub : P ⊆ TopManifold.boundary 3 X) (H : IsBandFamily P a q) (j : Fin l) (p : I × I) :
    q j p ∉ TopManifold.boundary 3 X ↔
      ((0 : ℝ) < p.1 ∧ (p.1 : ℝ) < 1) ∧ (0 : ℝ) < p.2 ∧ (p.2 : ℝ) < 1 := by
  obtain ⟨base, c, hc⟩ := H.exists_isBandChart
  have key := hc.notMem_boundary_iff hsub (g := q j ∘ squarePieceHomeomorph.symm)
    ((H.square j).1.comp squarePieceHomeomorph.symm.isEmbedding)
    (by rw [squarePieceHomeomorph.symm.surjective.range_comp]
        exact fun x hx => .inr (mem_iUnion.2 ⟨j, hx⟩))
    (by rw [squarePieceHomeomorph.symm.surjective.range_comp]; exact H.isOpen_band (.inr j))
    (squarePieceHomeomorph p)
  simp only [comp_apply, Homeomorph.symm_apply_apply] at key
  have hint : interior squarePiece = {z : ℂ | |z.re| < 1 ∧ |z.im| < 1} := by
    have : squarePiece = Icc (-1 : ℝ) 1 ×ℂ Icc (-1 : ℝ) 1 := by
      ext z; simp only [squarePiece, Complex.mem_reProdIm, abs_le, mem_Icc, mem_ofPred_eq]
    rw [this, Complex.interior_reProdIm, interior_Icc]
    ext z
    simp only [Complex.mem_reProdIm, abs_lt, mem_Ioo, mem_ofPred_eq]
  have e1 : (squarePieceHomeomorph p : ℂ).re = 2 * (p.1 : ℝ) - 1 := by simp [squarePieceHomeomorph]
  have e2 : (squarePieceHomeomorph p : ℂ).im = 2 * (p.2 : ℝ) - 1 := by simp [squarePieceHomeomorph]
  rw [key, hint, mem_ofPred_eq, e1, e2, abs_lt, abs_lt]
  constructor <;> rintro ⟨⟨h1, h2⟩, h3, h4⟩ <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- The part of a family in the interior has a bicollar. -/
theorem IsBandFamily.exists_interior_collar [T2Space X] (hM : TopManifold.IsTopologicalManifold 3 X)
    (hsub : P ⊆ TopManifold.boundary 3 X) (H : IsBandFamily P a q) :
    HasPlaneCharts (Subtype.val ⁻¹' bandUnion a q : Set ↥(TopManifold.boundary 3 X)ᶜ) ∧
    ∃ c : (Subtype.val ⁻¹' bandUnion a q : Set ↥(TopManifold.boundary 3 X)ᶜ) × ℝ →
        ↥(TopManifold.boundary 3 X)ᶜ,
      IsOpenEmbedding c ∧ (∀ y, c (y, 0) = y) ∧
        ∀ y s, ((c (y, s) : ↥(TopManifold.boundary 3 X)ᶜ) : X) ∈ bandUnion a q ↔ s = 0 := by
  set N : Set X := (TopManifold.boundary 3 X)ᶜ
  obtain ⟨base, c, hc⟩ := H.exists_isBandChart
  set T : Set ↥N := Subtype.val ⁻¹' bandUnion a q
  let ι : interior base → base := inclusion interior_subset
  have hι : IsOpenEmbedding ι := by
    refine ⟨IsEmbedding.inclusion interior_subset, ?_⟩
    rw [range_inclusion]
    exact isOpen_interior.preimage continuous_subtype_val
  have hoff : ∀ (y : interior base) (v : ℝ), c (ι y, v) ∈ N := fun y v h =>
    (mem_frontier_of_mem_boundary hc.isOpenEmbedding h).2 y.2
  let j : interior base → T := fun y =>
    ⟨⟨c (ι y, 0), hoff y 0⟩, hc.range_zero.le (mem_range_self (ι y))⟩
  have hje : IsEmbedding j := ((hc.isOpenEmbedding.isEmbedding.comp
    ((isEmbedding_prodMkLeft 0).comp hι.isEmbedding)).codRestrict N fun y => hoff y 0).codRestrict T
      fun y => hc.range_zero.le (mem_range_self (ι y))
  have hjs : Surjective j := fun ⟨⟨x, hxN⟩, hxT⟩ => by
    obtain ⟨y, hy⟩ := hc.range_zero.ge (show x ∈ bandUnion a q from hxT)
    refine ⟨⟨y, ?_⟩, Subtype.ext (Subtype.ext hy)⟩
    exact not_not.1 fun h => hxN (hy ▸ (hc.mem_boundary_iff hsub y).2 h)
  let h : interior base ≃ₜ T := hje.toHomeomorphOfSurjective hjs
  refine ⟨fun x => ?_, fun p => ⟨c (ι (h.symm p.1), p.2), hoff _ _⟩, ?_, fun y => ?_, fun y s => ?_⟩
  · have : Nonempty (interior base) := ⟨h.symm x⟩
    refine ⟨h.symm.toOpenPartialHomeomorph.trans
      ((isOpen_interior (s := base)).isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _), ?_⟩
    simp
  · refine .of_comp _ (isOpen_compl_boundary hM).isOpenEmbedding_subtypeVal ?_
    exact hc.isOpenEmbedding.comp ((hι.comp h.symm.isOpenEmbedding).prodMap IsOpenEmbedding.id)
  · exact congrArg Subtype.val (h.apply_symm_apply y)
  · refine ⟨fun hs => ?_, fun hs => ?_⟩
    · obtain ⟨y', hy'⟩ := hc.range_zero.ge hs
      exact (congrArg Prod.snd (hc.isOpenEmbedding.injective hy')).symm
    · subst hs
      exact hc.range_zero.le (mem_range_self _)

/-- No component of the part of a family in the interior is compact. -/
theorem IsBandFamily.not_isCompact_connectedComponentIn [T2Space X]
    (hsub : P ⊆ TopManifold.boundary 3 X) (H : IsBandFamily P a q)
    {x : ↥(TopManifold.boundary 3 X)ᶜ} (hx : (x : X) ∈ bandUnion a q) :
    ¬ IsCompact (connectedComponentIn (Subtype.val ⁻¹' bandUnion a q) x) := by
  intro hK
  obtain ⟨base, c, hc⟩ := H.exists_isBandChart
  set T : Set ↥(TopManifold.boundary 3 X)ᶜ := Subtype.val ⁻¹' bandUnion a q
  set C := connectedComponentIn T x
  obtain ⟨y, hy⟩ := hc.range_zero.ge hx
  have hyi : (y : ℂ) ∈ interior base :=
    not_not.1 fun h => x.2 (hy ▸ (hc.mem_boundary_iff hsub y).2 h)
  set V := connectedComponentIn (interior base) (y : ℂ)
  have hV : IsOpen V := isOpen_interior.connectedComponentIn
  have hVb : V ⊆ interior base := connectedComponentIn_subset _ _
  let F : interior base → ↥(TopManifold.boundary 3 X)ᶜ := fun z =>
    ⟨c (⟨z, interior_subset z.2⟩, 0), fun h =>
      (hc.mem_boundary_iff hsub _).1 h z.2⟩
  have hFc : Continuous F := by
    refine Continuous.subtype_mk (hc.isOpenEmbedding.continuous.comp ?_) _
    exact (continuous_subtype_val.subtype_mk _).prodMk continuous_const
  have hpre : IsPreconnected (Subtype.val ⁻¹' V : Set (interior base)) := by
    rw [← IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
      inter_eq_right.2 hVb]
    exact isPreconnected_connectedComponentIn
  have hsubC : F '' (Subtype.val ⁻¹' V) ⊆ C :=
    (hpre.image F hFc.continuousOn).subset_connectedComponentIn
      ⟨⟨y, hyi⟩, mem_connectedComponentIn hyi, Subtype.ext hy⟩
      (by rintro _ ⟨z, -, rfl⟩; exact hc.range_zero.le (mem_range_self _))
  -- the closure of the open piece stays off the boundary
  set Y : Set base := (fun z : base => c (z, 0)) ⁻¹' (Subtype.val '' C)
  have hYc : IsClosed Y := (hK.image continuous_subtype_val).isClosed.preimage
    (hc.isOpenEmbedding.continuous.comp (continuous_id.prodMk continuous_const))
  have hb : ∀ z : base, (z : ℂ) ∈ closure V → z ∈ Y := fun z hz => by
    have hsub' : Subtype.val ⁻¹' V ⊆ Y := fun w (hw : (w : ℂ) ∈ V) =>
      ⟨F ⟨w, hVb hw⟩, hsubC ⟨_, hw, rfl⟩, rfl⟩
    refine closure_minimal hsub' hYc ?_
    rw [closure_subtype]
    rwa [Subtype.image_preimage_coe, inter_eq_right.2 (hVb.trans interior_subset)]
  have hcl : closure V ⊆ interior base := fun z hz => by
    obtain ⟨w, -, hw⟩ := hb ⟨z, closure_minimal (hVb.trans interior_subset)
      hc.isCompact.isClosed hz⟩ hz
    by_contra hzi
    exact w.2 (hw.symm ▸ (hc.mem_boundary_iff hsub _).2 hzi)
  have hVc : IsClosed V := closure_subset_iff_isClosed.1 <|
    isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
      (subset_closure (mem_connectedComponentIn hyi)) hcl
  have huniv : V = univ := IsClopen.eq_univ ⟨hVc, hV⟩ ⟨_, mem_connectedComponentIn hyi⟩
  exact noncompact_univ ℂ (hc.isCompact.of_isClosed_subset isClosed_univ
    (huniv ▸ hVb.trans interior_subset))

/-- A loop of the interior in one band that dies in the manifold bounds a disc in the interior
part of the band, if it does in the band. -/
theorem exists_interior_disc {B : Type*} [TopologicalSpace B] [T2Space X] {b : B → X}
    (hb : IsEmbedding b) {r : ℝ → B → B} (hr : ∀ δ, Continuous (r δ))
    (hrin : ∀ δ, 0 < δ → δ ≤ 1 / 2 → ∀ p, b (r δ p) ∉ TopManifold.boundary 3 X)
    (hrfix : ∀ K : Set B, IsCompact K → (∀ p ∈ K, b p ∉ TopManifold.boundary 3 X) →
      ∃ δ > 0, δ ≤ 1 / 2 ∧ ∀ p ∈ K, r δ p = p)
    {f : ℂ → ↥(TopManifold.boundary 3 X)ᶜ} (hf : ContinuousOn f (closedBall 0 1))
    (hfb : ∀ z ∈ sphere (0 : ℂ) 1, (f z : X) ∈ range b)
    (hnull : ∀ γ : C(Circle, range b), (∀ z, (γ z : X) = f z) → γ.Nullhomotopic) :
    ∃ f' : ℂ → ↥(TopManifold.boundary 3 X)ᶜ, ContinuousOn f' (closedBall 0 1) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, (f' z : X) ∈ range b) ∧ (sphere 0 1).EqOn f' f := by
  classical
  have hm : ∀ z : Circle, (z : ℂ) ∈ sphere (0 : ℂ) 1 := fun z =>
    mem_sphere_zero_iff_norm.2 (Circle.norm_coe z)
  let γ : C(Circle, range b) := ⟨fun z => ⟨f z, hfb z (hm z)⟩,
    (continuous_subtype_val.comp (hf.comp_continuous continuous_subtype_val
      fun z => sphere_subset_closedBall (hm z))).subtype_mk _⟩
  obtain ⟨F, hF, hFb, hFe⟩ :=
    Canon.Chartwise.exists_disc_of_nullhomotopic γ (hnull γ fun z => rfl)
  let G : closedBall (0 : ℂ) 1 → B := fun z => hb.toHomeomorph.symm ⟨F z, hFb z.2⟩
  have hG : Continuous G := hb.toHomeomorph.symm.continuous.comp
    ((hF.comp_continuous continuous_subtype_val fun z => z.2).subtype_mk _)
  have hGb : ∀ z, b (G z) = F z := fun z =>
    congrArg Subtype.val (hb.toHomeomorph.apply_symm_apply _)
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  have hrim : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → b (G z) = f z := fun z hz => by
    rw [hGb]
    exact hFe ⟨z, mem_sphere_zero_iff_norm.2 hz⟩
  obtain ⟨δ, hδ, hδ2, hfix⟩ := hrfix (G '' {z | ‖(z : ℂ)‖ = 1})
    ((isClosed_eq (continuous_norm.comp continuous_subtype_val) continuous_const).isCompact.image hG)
    (by rintro _ ⟨z, hz, rfl⟩; rw [hrim z hz]; exact (f z).2)
  refine ⟨fun z => if hz : z ∈ closedBall (0 : ℂ) 1
      then ⟨b (r δ (G ⟨z, hz⟩)), hrin δ hδ hδ2 _⟩ else f z,
    ?_, fun z hz => ?_, fun z hz => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    refine ((hb.continuous.comp ((hr δ).comp hG)).subtype_mk fun z => hrin δ hδ hδ2 _).congr
      fun z => ?_
    rw [Set.domRestrict_apply]
    dsimp only [comp_apply]
    rw [dif_pos z.2]
  · dsimp only
    rw [dif_pos hz]
    exact mem_range_self _
  · have hz' := mem_sphere_zero_iff_norm.1 hz
    dsimp only
    rw [dif_pos (sphere_subset_closedBall hz)]
    refine Subtype.ext ?_
    dsimp only
    rw [hfix _ ⟨⟨z, sphere_subset_closedBall hz⟩, hz', rfl⟩]
    exact hrim _ hz'

/-- Clamping the interval away from its ends. -/
private def squeeze (δ : ℝ) (t : I) : I :=
  projIcc 0 1 zero_le_one (max δ (min (1 - δ) t))

private theorem continuous_squeeze (δ : ℝ) : Continuous (squeeze δ) :=
  continuous_projIcc.comp (continuous_const.max (continuous_const.min continuous_subtype_val))

private theorem squeeze_mem {δ : ℝ} (h : 0 < δ) (h2 : δ ≤ 1 / 2) (t : I) :
    (0 : ℝ) < squeeze δ t ∧ (squeeze δ t : ℝ) < 1 := by
  have hle : max δ (min (1 - δ) t) ≤ 1 - δ := max_le (by linarith) (min_le_left _ _)
  rw [squeeze, projIcc_of_mem _ ⟨h.le.trans (le_max_left _ _), hle.trans (by linarith)⟩]
  exact ⟨h.trans_le (le_max_left _ _), hle.trans_lt (by linarith)⟩

private theorem squeeze_of_mem {δ : ℝ} {t : I} (h : δ ≤ t) (h' : (t : ℝ) ≤ 1 - δ) :
    squeeze δ t = t := by
  rw [squeeze, min_eq_right h', max_eq_right h, projIcc_val]

private theorem exists_margin {B : Type*} [TopologicalSpace B] {K : Set B} (hK : IsCompact K)
    {g : B → I} (hg : Continuous g) (h : ∀ p ∈ K, (0 : ℝ) < g p ∧ (g p : ℝ) < 1) :
    ∃ δ > 0, δ ≤ (1 : ℝ) / 2 ∧ ∀ p ∈ K, δ ≤ g p ∧ (g p : ℝ) ≤ 1 - δ := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1 / 2, by norm_num, le_rfl, by simp⟩
  have hc : Continuous fun p => min (g p : ℝ) (1 - g p) :=
    (continuous_subtype_val.comp hg).min (continuous_const.sub (continuous_subtype_val.comp hg))
  obtain ⟨p₀, hp₀, hmin⟩ := hK.exists_isMinOn hne hc.continuousOn
  refine ⟨min (g p₀ : ℝ) (1 - g p₀), lt_min (h p₀ hp₀).1 (sub_pos.2 (h p₀ hp₀).2), ?_,
    fun p hp => ?_⟩
  · linarith [min_le_left (g p₀ : ℝ) (1 - g p₀), min_le_right (g p₀ : ℝ) (1 - g p₀)]
  · have := hmin hp
    exact ⟨this.trans (min_le_left _ _), le_sub_comm.1 (this.trans (min_le_right _ _))⟩

/-- Discs of the interior retreat to the part of a family there. -/
theorem IsBandFamily.discsRetreat [T2Space X] (hsub : P ⊆ TopManifold.boundary 3 X)
    (H : IsBandFamily P a q) :
    Canon.Chartwise.DiscsRetreat univ
      (Subtype.val ⁻¹' bandUnion a q : Set ↥(TopManifold.boundary 3 X)ᶜ) := by
  intro f hf _ hfT
  set B : Fin k ⊕ Fin l → Set X := Sum.elim (fun i => range (a i)) (fun j => range (q j))
  have hm : ∀ z : Circle, (z : ℂ) ∈ sphere (0 : ℂ) 1 := fun z =>
    mem_sphere_zero_iff_norm.2 (Circle.norm_coe z)
  have hcl : ∀ s, IsClopen ((fun z : Circle => (f z : X)) ⁻¹' B s) := fun s => by
    have hc : Continuous fun z : Circle => (f z : X) := continuous_subtype_val.comp
      (hf.comp_continuous continuous_subtype_val fun z => sphere_subset_closedBall (hm z))
    refine ⟨?_, (H.isOpen_band s).preimage (hc.subtype_mk fun z => hfT (hm z))⟩
    rcases s with i | j
    exacts [(isCompact_range (a i).continuous).isClosed.preimage hc,
      (isCompact_range (q j).continuous).isClosed.preimage hc]
  have hone : ∃ s, (f (1 : Circle) : X) ∈ B s := by
    rcases (hfT (hm 1) : (f (1 : Circle) : X) ∈ bandUnion a q) with h | h <;>
      obtain ⟨i, hi⟩ := mem_iUnion.1 h
    exacts [⟨.inl i, hi⟩, ⟨.inr i, hi⟩]
  obtain ⟨s, hs⟩ := hone
  have hall : ∀ z ∈ sphere (0 : ℂ) 1, (f z : X) ∈ B s := fun z hz => by
    have : ((fun z : Circle => (f z : X)) ⁻¹' B s) = univ := (hcl s).eq_univ ⟨1, hs⟩
    exact this.ge (mem_univ (⟨z, hz⟩ : Circle))
  rcases s with i | j
  · obtain ⟨hae, ⟨-, -, -, -, hinj, -⟩, -⟩ := H.annulus i
    obtain ⟨f', h1, h2, h3⟩ := exists_interior_disc (b := a i)
      hae (r := fun δ p => (p.1, squeeze δ p.2))
      (fun δ => continuous_fst.prodMk ((continuous_squeeze δ).comp continuous_snd))
      (fun δ hδ hδ2 p => (H.annulus_notMem_boundary_iff hsub i _).2 (squeeze_mem hδ hδ2 _))
      (fun K hK hKb => by
        obtain ⟨δ, hδ, hδ2, h⟩ := exists_margin hK continuous_snd fun p hp =>
          (H.annulus_notMem_boundary_iff hsub i p).1 (hKb p hp)
        exact ⟨δ, hδ, hδ2, fun p hp => Prod.ext rfl (squeeze_of_mem (h p hp).1 (h p hp).2)⟩)
      hf hall fun γ hγ => by
        refine Canon.nullhomotopic_of_injective (⟨Subtype.val, continuous_subtype_val⟩ : C(_, X))
          γ (hinj _) ?_
        have hmap : MapsTo (fun z => (f z : X)) (closedBall 0 1) (univ : Set X) := mapsTo_univ _ _
        let γu : C(Circle, (univ : Set X)) := ⟨fun z => ⟨γ z, trivial⟩, by fun_prop⟩
        have hn := Canon.Chartwise.nullhomotopic_of_disc (continuous_subtype_val.comp_continuousOn hf)
          hmap γu fun z => hγ z
        exact hn.comp_right (⟨Subtype.val, continuous_subtype_val⟩ : C((univ : Set X), X))
    exact ⟨f', h1, fun z hz => .inl (mem_iUnion.2 ⟨i, h2 z hz⟩), h3⟩
  · obtain ⟨hqe, -, -⟩ := H.square j
    obtain ⟨f', h1, h2, h3⟩ := exists_interior_disc (b := q j)
      hqe (r := fun δ p => (squeeze δ p.1, squeeze δ p.2))
      (fun δ => ((continuous_squeeze δ).comp continuous_fst).prodMk
        ((continuous_squeeze δ).comp continuous_snd))
      (fun δ hδ hδ2 p => (H.square_notMem_boundary_iff hsub j _).2
        ⟨squeeze_mem hδ hδ2 _, squeeze_mem hδ hδ2 _⟩)
      (fun K hK hKb => by
        obtain ⟨δ, hδ, hδ2, h⟩ := exists_margin hK continuous_fst fun p hp =>
          ((H.square_notMem_boundary_iff hsub j p).1 (hKb p hp)).1
        obtain ⟨δ', hδ', -, h'⟩ := exists_margin hK continuous_snd fun p hp =>
          ((H.square_notMem_boundary_iff hsub j p).1 (hKb p hp)).2
        refine ⟨min δ δ', lt_min hδ hδ', (min_le_left _ _).trans hδ2, fun p hp => Prod.ext ?_ ?_⟩
        · exact squeeze_of_mem ((min_le_left _ _).trans (h p hp).1)
            ((h p hp).2.trans (sub_le_sub_left (min_le_left _ _) 1))
        · exact squeeze_of_mem ((min_le_right _ _).trans (h' p hp).1)
            ((h' p hp).2.trans (sub_le_sub_left (min_le_right _ _) 1)))
      hf hall fun γ _ => by
        have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
        have : ContractibleSpace (range (q j)) := hqe.toHomeomorph.symm.contractibleSpace
        exact (id_nullhomotopic _).comp_left γ
    exact ⟨f', h1, fun z hz => .inr (mem_iUnion.2 ⟨j, h2 z hz⟩), h3⟩

end SkeinStructure.Guts

end
