/-
The unitors of the componentwise-signature bordism bicategory are good.
-/
import Canon.Lemmas.Bordism.Collar
import Canon.Lemmas.Bordism.ProductChart
import Canon.Lemmas.Bordism.ProductLines
import Canon.Lemmas.BordismPresentation.Signature.Model.LineHomotopy
import Canon.Lemmas.BordismPresentation.Signature.Model.StructureGood

/-!
# The unitors are good

The bounding 3-manifold of `𝟙 ≫ f` collapses onto that of `f`, which includes in it.  On the
surfaces the collapse and the inclusion differ from the diffeomorphism of the unitor and its
inverse only along the lines of the incoming collar, so both are corrected to extensions of these.
Likewise for `f ≫ 𝟙`.

## Main results

* `isGoodCell_leftUnitor`, `isGoodCell_rightUnitor`: with the inverses.
-/

open CategoryTheory Bicategory
open scoped Manifold ContDiff
open Set Function Topology Manifold BordismB BordismB.CSig Bordism

noncomputable section

namespace BordismPresentation.Signature

open Unoriented.BordismB.TwoBordism (halfLineMk_zero_lt)

/-- A path of a line, which begins at its beginning and ends on it, is in the line at the middle
when it is in it elsewhere: it does not come back over a point. -/
theorem exists_eq_of_path {M S : Type} [TopologicalSpace M] [TopologicalSpace S] [T2Space S]
    {κ : EuclideanHalfSpace 1 × M → S} (hκ : IsOpenEmbedding κ) {p : Icc (0 : ℝ) 1 → S}
    (hp : Continuous p) (hpi : Injective p) {x : M} (h0 : p 0 = κ (halfLineMk 0, x))
    (h : ∀ u : Icc (0 : ℝ) 1, (u : ℝ) ≠ 1 / 2 → ∃ t, p u = κ (t, x)) (u : Icc (0 : ℝ) 1) :
    ∃ t, p u = κ (t, x) := by
  by_cases hu : (u : ℝ) = 1 / 2
  swap
  · exact h u hu
  obtain ⟨T, hT⟩ := h 1 (by norm_num)
  let K : Set S := (fun s : ℝ => κ (halfLineMk s, x)) '' Icc 0 (halfLineCoord T)
  have hK : IsClosed K := (isCompact_Icc.image (hκ.continuous.comp
    (continuous_halfLineMk.prodMk continuous_const))).isClosed
  let e := hκ.isEmbedding.toHomeomorph
  have key : ∀ w : Icc (0 : ℝ) 1, (w : ℝ) < 1 / 2 → p w ∈ K := by
    intro w hw
    let q : Icc 0 (w : ℝ) → EuclideanHalfSpace 1 × M := fun v =>
      e.symm ⟨p ⟨v, v.2.1, v.2.2.trans w.2.2⟩, by
        obtain ⟨t, ht⟩ := h ⟨v, v.2.1, v.2.2.trans w.2.2⟩ (v.2.2.trans_lt hw).ne
        exact ⟨_, ht.symm⟩⟩
    have hq : Continuous q := e.symm.continuous.comp
      ((hp.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _)
    have hκq : ∀ v, κ (q v) = p ⟨v, v.2.1, v.2.2.trans w.2.2⟩ := fun v =>
      congrArg Subtype.val (e.apply_symm_apply _)
    obtain ⟨t, ht⟩ := h w hw.ne
    refine ⟨halfLineCoord t, ⟨halfLineCoord_nonneg t, ?_⟩, ?_⟩
    · by_contra hlt
      have q0 : q ⟨0, le_rfl, w.2.1⟩ = (halfLineMk 0, x) := hκ.injective ((hκq _).trans h0)
      have qw : q ⟨w, w.2.1, le_rfl⟩ = (t, x) := hκ.injective ((hκq _).trans ht)
      obtain ⟨v, hv⟩ : halfLineCoord T ∈ range fun v => halfLineCoord (q v).1 := by
        have : PreconnectedSpace (Icc 0 (w : ℝ)) :=
          Subtype.preconnectedSpace isPreconnected_Icc
        refine mem_range_of_exists_le_of_exists_ge
          (continuous_halfLineCoord.comp (continuous_fst.comp hq))
          ⟨⟨0, le_rfl, w.2.1⟩, ?_⟩ ⟨⟨w, w.2.1, le_rfl⟩, ?_⟩
        · show halfLineCoord (q _).1 ≤ halfLineCoord T
          rw [q0]
          simp [halfLineCoord_nonneg]
        · show halfLineCoord T ≤ halfLineCoord (q _).1
          rw [qw]
          exact (not_le.1 hlt).le
      obtain ⟨t', ht'⟩ := h ⟨v, v.2.1, v.2.2.trans w.2.2⟩ (v.2.2.trans_lt hw).ne
      have e' : q v = (t', x) := hκ.injective ((hκq v).trans ht')
      have : (⟨v, v.2.1, v.2.2.trans w.2.2⟩ : Icc (0 : ℝ) 1) = 1 := hpi (by
        rw [ht', hT, halfLine_ext (p := t') (q := T) (by simpa [e'] using hv)])
      exact absurd (congrArg Subtype.val this) (v.2.2.trans_lt (hw.trans (by norm_num))).ne
    · exact (congrArg (fun s => κ (s, x)) (halfLineMk_coord t)).trans ht.symm
  have hmem : u ∈ closure {w : Icc (0 : ℝ) 1 | (w : ℝ) < 1 / 2} := by
    have hsub : Ico (0 : ℝ) (1 / 2) ⊆
        Subtype.val '' {w : Icc (0 : ℝ) 1 | (w : ℝ) < 1 / 2} := fun w hw =>
      ⟨⟨w, hw.1, hw.2.le.trans (by norm_num)⟩, hw.2, rfl⟩
    refine closure_subtype.2 (closure_mono hsub ?_)
    rw [hu, closure_Ico (by norm_num)]
    norm_num
  have hlim : p u ∈ K := hK.closure_subset (map_mem_closure hp hmem key)
  obtain ⟨s, -, hs⟩ := hlim
  exact ⟨halfLineMk s, hs.symm⟩

/-- The part of a collar up to a height is closed, and contains a neighbourhood of the end. -/
theorem isClosed_collar_le {M S : Type} [TopologicalSpace M] [CompactSpace M] [TopologicalSpace S]
    [T2Space S] {κ : EuclideanHalfSpace 1 × M → S} (hκ : IsOpenEmbedding κ) (ε : ℝ) :
    IsClosed (κ '' {q | halfLineCoord q.1 ≤ ε}) ∧
      ∀ p, p ∈ closure (κ '' {q | halfLineCoord q.1 ≤ ε})ᶜ →
        p ∉ κ '' {q | halfLineCoord q.1 < ε} := by
  constructor
  · have e : {q : EuclideanHalfSpace 1 × M | halfLineCoord q.1 ≤ ε} =
        (halfLineMk '' Icc 0 ε) ×ˢ univ := by
      ext ⟨t, x⟩
      refine ⟨fun h => ⟨⟨halfLineCoord t, ⟨halfLineCoord_nonneg t, h⟩,
        halfLineMk_coord t⟩, trivial⟩, ?_⟩
      rintro ⟨⟨s, hs, rfl⟩, -⟩
      show halfLineCoord (halfLineMk s) ≤ ε
      rw [halfLineCoord_mk_of_nonneg hs.1]
      exact hs.2
    rw [e]
    exact (((isCompact_Icc.image continuous_halfLineMk).prod isCompact_univ).image
      hκ.continuous).isClosed
  · intro p hp hp'
    obtain ⟨r, hr, hr'⟩ := mem_closure_iff.1 hp _
      (hκ.isOpenMap _ (isOpen_lt (continuous_halfLineCoord.comp continuous_fst) continuous_const))
      hp'
    obtain ⟨q, hq, rfl⟩ := hr
    exact hr' ⟨q, le_of_lt (α := ℝ) hq, rfl⟩

/-- A segment of the cylinder lands in a line when its two collar lines do. -/
theorem exists_eq_of_segment {M N : ClosedOrientedManifold 1} {S : BordismB M N}
    {c : (Icc (0 : ℝ) 1 × M.carrier) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡 1), 𝓡∂ (1 + 1)⟯ S.carrier}
    {φ : M.carrier → N.carrier} (hc : IsProduct S φ c) {T : Type} {Θ : S.carrier → T}
    {κ : EuclideanHalfSpace 1 × M.carrier → T} {x : M.carrier}
    (hin : ∀ t, ∃ t', Θ (S.inCollar (t, x)) = κ (t', x))
    (hout : ∀ t, ∃ t', Θ (S.outCollar (t, φ x)) = κ (t', x)) (u : Icc (0 : ℝ) 1)
    (hu : (u : ℝ) ≠ 1 / 2) : ∃ t, Θ (c (u, x)) = κ (t, x) := by
  rcases lt_or_gt_of_ne hu with h | h
  · obtain ⟨t, ht⟩ := hc.apply_of_lt h x
    rw [ht]
    exact hin t
  · obtain ⟨t, -, ht⟩ := hc.apply_of_gt h x
    rw [ht]
    exact hout t

/-- A comparison of surfaces keeps the incoming end. -/
theorem apply_inEnd {A B : Obj} {f g : CSig.Hom A B} (P : CollarDiffeo f.bordism g.bordism)
    (x : A.manifold.carrier) : P (f.bordism.inEnd x) = g.bordism.inEnd x := by
  obtain ⟨ε, hε, h⟩ := P.inCollar
  exact h _ (halfLineMk_zero_lt hε x)

/-- A comparison of surfaces keeps the outgoing end. -/
theorem apply_outEnd {A B : Obj} {f g : CSig.Hom A B} (P : CollarDiffeo f.bordism g.bordism)
    (y : B.manifold.carrier) : P (f.bordism.outEnd y) = g.bordism.outEnd y := by
  obtain ⟨ε, hε, h⟩ := P.outCollar
  exact h _ (halfLineMk_zero_lt hε y)

variable {B : ComponentwiseSignatureBordismBicategory}

/-- **The left unitors are good**, with their inverses. -/
theorem isGoodCell_leftUnitor {a b : B.toSymMonBicat.carrier} (f : a ⟶ b) :
    IsGoodCell (λ_ f).hom ∧ IsGoodCell (λ_ f).inv := by
  obtain ⟨Θ, hΘ, ⟨ε, hε, hoff⟩, hlines⟩ := B.cells.leftUnitor f
  obtain ⟨P, hP, -⟩ := hΘ.exists_eq_ofDiffeo
  refine isGoodCell_of_extends (λ_ f) hΘ ?_
  set K := B.bicategoryCells
  obtain ⟨φ, c, e, hc, -, e0, e1, eS⟩ := K.hom_id a
  obtain ⟨c', hc'⟩ := B.cells.hom_id a
  obtain ⟨hφ, -⟩ := hc.unique hc'
  have hf := K.isGluing (𝟙 a) f
  obtain ⟨hG, ⟨⟨k₁c, k₂c⟩, -, ⟨-, meet⟩, -⟩, hI, hS, hS', hO⟩ := K.isGluing (𝟙 a) f
  have hbf := (B.hom f).continuous_incl
  have hcol := (B.hom f).bordism.isOpenEmbedding_inCollar
  obtain ⟨hCc, hCn⟩ := isClosed_collar_le hcol ε
  have hsub : (B.hom f).bordism.inCollar '' {q | halfLineCoord q.1 < ε} ⊆
      (B.hom f).bordism.inCollar '' {q | halfLineCoord q.1 ≤ ε} :=
    image_mono fun p (hp : halfLineCoord p.1 < ε) => hp.le
  -- the cylinder lands in the collar lines
  have hcyl : ∀ u x, ∃ t,
      P (B.cells.inl (𝟙 a) f (c (u, x))) = (B.hom f).bordism.inCollar (t, x) := fun u x => by
    refine exists_eq_of_path hcol
      (p := fun v => P (B.cells.inl (𝟙 a) f (c (v, x))))
      (P.toDiffeomorph.continuous.comp
        (hG.1.1.comp (c.continuous.comp (continuous_id.prodMk continuous_const))))
      (fun v w h => congrArg Prod.fst
        (c.injective (hG.2.1.1 (P.toDiffeomorph.injective h)))) ?_ (fun v hv => ?_) u
    · rw [← hc.2.1 (halfLineMk 0) x 0 (by
        show (0 : ℝ) = halfLineCoord _ / (1 + 2 * halfLineCoord _)
        simp), ← B.cells.inCollar_comp]
      exact apply_inEnd P x
    · exact exists_eq_of_segment (Θ := fun w => P (B.cells.inl (𝟙 a) f w)) hc
        (fun t => by rw [hP]; exact (hlines t x).1)
        (fun t => by rw [hP, hφ]; exact (hlines t x).2.1) v hv
  constructor
  · -- the collapse
    obtain ⟨π, hπ, π₁, π₂⟩ := exists_boundingMap_of_isGluing hf
      (u := fun w => (B.hom f).boundaryIncl ((B.hom f).inclIn (e.symm w).2)) (v := id)
      (hbf.2.comp (hbf.1.2.1.comp (continuous_snd.comp e.symm.continuous))) continuous_id
      fun p => congrArg (fun w => (B.hom f).boundaryIncl ((B.hom f).inclIn w.2))
        ((congrArg e.symm (e1 p)).symm.trans (e.symm_apply_apply _))
    have πS : ∀ u x, π ((B.hom (𝟙 a ≫ f)).boundaryIncl ((B.hom (𝟙 a ≫ f)).inclBordism
        (B.cells.inl (𝟙 a) f (c (u, x))))) =
        (B.hom f).boundaryIncl ((B.hom f).inclBordism ((B.hom f).bordism.inEnd x)) := fun u x => by
      rw [hS, π₁, ← eS, e.symm_apply_apply, Hom.inclIn_outEnd]
    have hval : ∀ q, ∃ q', π ((B.hom (𝟙 a ≫ f)).boundaryIncl
        ((B.hom (𝟙 a ≫ f)).inclBordism q)) =
        (B.hom f).boundaryIncl ((B.hom f).inclBordism q') := fun q => by
      rcases hG.range_union.ge (mem_univ q) with ⟨w, rfl⟩ | ⟨w, rfl⟩
      · obtain ⟨⟨u, x⟩, rfl⟩ := c.surjective w
        exact ⟨_, πS u x⟩
      · exact ⟨w, by rw [hS', π₂]; rfl⟩
    choose σ hσ using hval
    have hinj := (isClosedEmbedding_boundaryIncl_inclBordism (B.hom f)).injective
    have σl : ∀ u x, σ (B.cells.inl (𝟙 a) f (c (u, x))) = (B.hom f).bordism.inEnd x :=
      fun u x => hinj ((hσ _).symm.trans (πS u x))
    have σr : ∀ w, σ (B.cells.inr (𝟙 a) f w) = w := fun w =>
      hinj ((hσ _).symm.trans (by rw [hS', π₂]; rfl))
    let C : Set (B.hom (𝟙 a ≫ f)).bordism.carrier := range (B.cells.inl (𝟙 a) f) ∪
      B.cells.inr (𝟙 a) f '' ((B.hom f).bordism.inCollar '' {q | halfLineCoord q.1 ≤ ε})
    have hon : ∀ q ∈ C, ∃ z d d', σ q = (B.hom f).bordism.inCollar (d, z) ∧
        P q = (B.hom f).bordism.inCollar (d', z) := by
      rintro q (⟨w, rfl⟩ | ⟨-, ⟨⟨t, x⟩, -, rfl⟩, rfl⟩)
      · obtain ⟨⟨u, x⟩, rfl⟩ := c.surjective w
        obtain ⟨t, ht⟩ := hcyl u x
        exact ⟨x, _, t, σl u x, ht⟩
      · obtain ⟨t', ht'⟩ := (hlines t x).2.2
        exact ⟨x, t, t', σr _, (hP _).trans ht'⟩
    obtain ⟨Φ, hΦ, Φ₁, Φ₂, Φ₃⟩ := exists_boundingMap_of_lines (f := B.hom (𝟙 a ≫ f))
      (g := B.hom f) hπ hσ (ψ := P) P.toDiffeomorph.continuous (apply_inEnd P) (apply_outEnd P)
      continuous_halfLineCoord continuous_halfLineMk halfLineMk_coord hcol.isEmbedding
      (C := C) ((isCompact_range hG.1.1).isClosed.union
        ((hCc.isCompact.image hG.1.2).isClosed))
      (fun q hq => by
        rcases hG.range_union.ge (mem_univ q) with ⟨w, rfl⟩ | ⟨w, rfl⟩
        · exact absurd (Or.inl ⟨w, rfl⟩) hq
        · rw [σr, hP, hoff w fun h => hq (Or.inr ⟨w, hsub h,
            rfl⟩)])
      hon
      (HasEndMove.of_fixed hσ hon (B.hom f).continuous_incl.1.2.1
        (fun p => by rw [hI, π₁, ← e0, e.symm_apply_apply]) (Hom.inclIn_outEnd _))
      (HasEndMove.of_fixed hσ hon (B.hom f).continuous_incl.1.2.2
        (fun p => by rw [hO, π₂]; rfl) (Hom.inclOut_outEnd _))
    exact ⟨Φ, hΦ, Φ₁, fun p => by rw [← hP]; exact Φ₂ p, Φ₃⟩
  · -- the inclusion
    let κ : EuclideanHalfSpace 1 × _ → (B.hom (𝟙 a ≫ f)).bordism.carrier :=
      P.toDiffeomorph.symm ∘ (B.hom f).bordism.inCollar
    have hκ : IsEmbedding κ :=
      P.toDiffeomorph.symm.toHomeomorph.isEmbedding.comp hcol.isEmbedding
    have back : ∀ q w, P q = w → q = P.toDiffeomorph.symm w := fun q w h =>
      (P.toDiffeomorph.symm_apply_apply q).symm.trans (congrArg P.toDiffeomorph.symm h)
    have hrline : ∀ t x, ∃ t', B.cells.inr (𝟙 a) f ((B.hom f).bordism.inCollar (t, x)) =
        κ (t', x) := fun t x => by
      obtain ⟨t', ht'⟩ := (hlines t x).2.2
      exact ⟨t', back _ _ ((hP _).trans ht')⟩
    have h0 : ∀ x, (B.hom f).bordism.inEnd x ∈
        (B.hom f).bordism.inCollar '' {q | halfLineCoord q.1 < ε} := fun x =>
      ⟨_, halfLineMk_zero_lt hε x, rfl⟩
    obtain ⟨Φ, hΦ, Φ₁, Φ₂, Φ₃⟩ := exists_boundingMap_of_lines (f := B.hom f)
      (g := B.hom (𝟙 a ≫ f)) k₂c (σ := B.cells.inr (𝟙 a) f) (fun q => (hS' q).symm)
      (ψ := P.symm) P.symm.toDiffeomorph.continuous (apply_inEnd P.symm) (apply_outEnd P.symm)
      continuous_halfLineCoord continuous_halfLineMk halfLineMk_coord hκ hCc
      (fun q hq => back _ _ ((hP _).trans
        (hoff q fun h => hq (hsub h))))
      (by
        rintro q ⟨⟨t, x⟩, -, rfl⟩
        obtain ⟨t', ht'⟩ := hrline t x
        exact ⟨x, t', t, ht', rfl⟩)
      ⟨fun q => K.boundInl (𝟙 a) f (e (unitInterval.symm q.1, q.2)),
        fun q => B.cells.inl (𝟙 a) f (c (unitInterval.symm q.1, q.2)),
        k₁c.comp (e.continuous.comp
          ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd)),
        fun p => by
          show K.boundInl (𝟙 a) f (e (unitInterval.symm 0, p)) = _
          rw [unitInterval.symm_zero, e1]
          exact (meet _ _).2 ⟨p, rfl, rfl⟩,
        fun p => by
          show K.boundInl (𝟙 a) f (e (unitInterval.symm 1, p)) = _
          rw [unitInterval.symm_one, e0, hI],
        fun s x => by
          show K.boundInl (𝟙 a) f (e (unitInterval.symm s, _)) = _
          rw [eS, hS],
        fun s x hx => absurd (h0 x) (hCn _ hx),
        fun s x _ => by
          obtain ⟨t, ht⟩ := hcyl (unitInterval.symm s) x
          obtain ⟨t', ht'⟩ := hrline (halfLineMk 0) x
          exact ⟨x, t', t, ht', back _ _ ht⟩⟩
      (HasEndMove.of_fixed (ψ := P.symm) (fun q => (hS' q).symm) (by
          rintro q ⟨⟨t, x⟩, -, rfl⟩
          obtain ⟨t', ht'⟩ := hrline t x
          exact ⟨x, t', t, ht', rfl⟩)
        (B.hom (𝟙 a ≫ f)).continuous_incl.1.2.2 (fun p => (hO p).symm) (Hom.inclOut_outEnd _))
    refine ⟨Φ, hΦ, Φ₁, fun p => (Φ₂ _).trans ?_, Φ₃⟩
    rw [← hP]
    exact congrArg (fun q => (B.hom (𝟙 a ≫ f)).boundaryIncl ((B.hom (𝟙 a ≫ f)).inclBordism q))
      (P.toDiffeomorph.symm_apply_apply p)

/-- **The right unitors are good**, with their inverses. -/
theorem isGoodCell_rightUnitor {a b : B.toSymMonBicat.carrier} (f : a ⟶ b) :
    IsGoodCell (ρ_ f).hom ∧ IsGoodCell (ρ_ f).inv := by
  obtain ⟨Θ, hΘ, ⟨ε, hε, hoff⟩, hlines⟩ := B.cells.rightUnitor f
  obtain ⟨P, hP, -⟩ := hΘ.exists_eq_ofDiffeo
  refine isGoodCell_of_extends (ρ_ f) hΘ ?_
  set K := B.bicategoryCells
  obtain ⟨φ, c, e, hc, -, e0, e1, eS⟩ := K.hom_id b
  obtain ⟨c', hc'⟩ := B.cells.hom_id b
  obtain ⟨hφ, -⟩ := hc.unique hc'
  have hf := K.isGluing f (𝟙 b)
  obtain ⟨hG, ⟨⟨k₁c, k₂c⟩, -, ⟨-, meet⟩, -⟩, hI, hS, hS', hO⟩ := K.isGluing f (𝟙 b)
  have hbf := (B.hom f).continuous_incl
  have hcol := (B.hom f).bordism.isOpenEmbedding_outCollar
  obtain ⟨hCc, hCn⟩ := isClosed_collar_le hcol ε
  have hsub : (B.hom f).bordism.outCollar '' {q | halfLineCoord q.1 < ε} ⊆
      (B.hom f).bordism.outCollar '' {q | halfLineCoord q.1 ≤ ε} :=
    image_mono fun p (hp : halfLineCoord p.1 < ε) => hp.le
  -- the cylinder lands in the collar lines
  have hcyl : ∀ u y, ∃ t,
      P (B.cells.inr f (𝟙 b) (c (u, y))) = (B.hom f).bordism.outCollar (t, y) := fun u y => by
    have h := exists_eq_of_path hcol (x := y)
      (p := fun v => P (B.cells.inr f (𝟙 b) (c (unitInterval.symm v, y))))
      (P.toDiffeomorph.continuous.comp
        (hG.1.2.comp (c.continuous.comp (unitInterval.continuous_symm.prodMk continuous_const))))
      (fun v w h => unitInterval.symm_bijective.1 (congrArg Prod.fst
        (c.injective (hG.2.1.2 (P.toDiffeomorph.injective h))))) (by
        show P (B.cells.inr f (𝟙 b) (c (unitInterval.symm 0, y))) = _
        rw [unitInterval.symm_zero, ← hc.2.2 (halfLineMk 0) y 1 (by
          show (1 : ℝ) = 1 - halfLineCoord _ / (1 + 2 * halfLineCoord _)
          simp), hφ, id_eq, ← B.cells.outCollar_comp]
        exact apply_outEnd P y)
      (fun v hv => exists_eq_of_segment (Θ := fun w => P (B.cells.inr f (𝟙 b) w)) hc
        (fun t => by rw [hP]; exact (hlines t y).2.1)
        (fun t => by rw [hP, hφ]; exact (hlines t y).2.2) (unitInterval.symm v) (fun h => hv (by
          rw [unitInterval.coe_symm_eq] at h
          linarith))) (unitInterval.symm u)
    simpa only [unitInterval.symm_symm] using h
  constructor
  · -- the collapse
    obtain ⟨π, hπ, π₁, π₂⟩ := exists_boundingMap_of_isGluing hf (u := id)
      (v := fun w => (B.hom f).boundaryIncl ((B.hom f).inclOut (e.symm w).2)) continuous_id
      (hbf.2.comp (hbf.1.2.2.comp (continuous_snd.comp e.symm.continuous)))
      fun p => congrArg (fun w : Icc (0 : ℝ) 1 × (B.obj b).bounding.carrier =>
          (B.hom f).boundaryIncl ((B.hom f).inclOut w.2))
        ((e.symm_apply_apply (0, p)).symm.trans (congrArg e.symm (e0 p)))
    have πS : ∀ u y, π ((B.hom (f ≫ 𝟙 b)).boundaryIncl ((B.hom (f ≫ 𝟙 b)).inclBordism
        (B.cells.inr f (𝟙 b) (c (u, y))))) =
        (B.hom f).boundaryIncl ((B.hom f).inclBordism ((B.hom f).bordism.outEnd y)) := fun u y => by
      rw [hS', π₂, ← eS, e.symm_apply_apply]
      exact congrArg (B.hom f).boundaryIncl ((B.hom f).inclOut_outEnd y)
    have hval : ∀ q, ∃ q', π ((B.hom (f ≫ 𝟙 b)).boundaryIncl
        ((B.hom (f ≫ 𝟙 b)).inclBordism q)) =
        (B.hom f).boundaryIncl ((B.hom f).inclBordism q') := fun q => by
      rcases hG.range_union.ge (mem_univ q) with ⟨w, rfl⟩ | ⟨w, rfl⟩
      · exact ⟨w, by rw [hS, π₁]; rfl⟩
      · obtain ⟨⟨u, y⟩, rfl⟩ := c.surjective w
        exact ⟨_, πS u y⟩
    choose σ hσ using hval
    have hinj := (isClosedEmbedding_boundaryIncl_inclBordism (B.hom f)).injective
    have σr : ∀ u y, σ (B.cells.inr f (𝟙 b) (c (u, y))) = (B.hom f).bordism.outEnd y :=
      fun u y => hinj ((hσ _).symm.trans (πS u y))
    have σl : ∀ w, σ (B.cells.inl f (𝟙 b) w) = w := fun w =>
      hinj ((hσ _).symm.trans (by rw [hS, π₁]; rfl))
    let C : Set (B.hom (f ≫ 𝟙 b)).bordism.carrier := range (B.cells.inr f (𝟙 b)) ∪
      B.cells.inl f (𝟙 b) '' ((B.hom f).bordism.outCollar '' {q | halfLineCoord q.1 ≤ ε})
    have hon : ∀ q ∈ C, ∃ z d d', σ q = (B.hom f).bordism.outCollar (d, z) ∧
        P q = (B.hom f).bordism.outCollar (d', z) := by
      rintro q (⟨w, rfl⟩ | ⟨-, ⟨⟨t, y⟩, -, rfl⟩, rfl⟩)
      · obtain ⟨⟨u, y⟩, rfl⟩ := c.surjective w
        obtain ⟨t, ht⟩ := hcyl u y
        exact ⟨y, _, t, σr u y, ht⟩
      · obtain ⟨t', ht'⟩ := (hlines t y).1
        exact ⟨y, t, t', σl _, (hP _).trans ht'⟩
    obtain ⟨Φ, hΦ, Φ₁, Φ₂, Φ₃⟩ := exists_boundingMap_of_lines (f := B.hom (f ≫ 𝟙 b))
      (g := B.hom f) hπ hσ (ψ := P) P.toDiffeomorph.continuous (apply_inEnd P) (apply_outEnd P)
      continuous_halfLineCoord continuous_halfLineMk halfLineMk_coord hcol.isEmbedding
      (C := C) ((isCompact_range hG.1.2).isClosed.union
        ((hCc.isCompact.image hG.1.1).isClosed))
      (fun q hq => by
        rcases hG.range_union.ge (mem_univ q) with ⟨w, rfl⟩ | ⟨w, rfl⟩
        · rw [σl, hP, hoff w fun h => hq (Or.inr ⟨w, hsub h, rfl⟩)]
        · exact absurd (Or.inl ⟨w, rfl⟩) hq)
      hon
      (HasEndMove.of_fixed hσ hon (B.hom f).continuous_incl.1.2.1
        (fun p => by rw [hI, π₁]; rfl) (Hom.inclIn_outEnd _))
      (HasEndMove.of_fixed hσ hon (B.hom f).continuous_incl.1.2.2
        (fun p => ((congrArg π (hO p)).trans (π₂ _)).trans
          (congrArg (fun w => (B.hom f).boundaryIncl ((B.hom f).inclOut w.2))
            ((congrArg e.symm (e1 p)).symm.trans (e.symm_apply_apply (1, p)))))
        (Hom.inclOut_outEnd _))
    exact ⟨Φ, hΦ, Φ₁, fun p => by rw [← hP]; exact Φ₂ p, Φ₃⟩
  · -- the inclusion
    let κ : EuclideanHalfSpace 1 × _ → (B.hom (f ≫ 𝟙 b)).bordism.carrier :=
      P.toDiffeomorph.symm ∘ (B.hom f).bordism.outCollar
    have hκ : IsEmbedding κ :=
      P.toDiffeomorph.symm.toHomeomorph.isEmbedding.comp hcol.isEmbedding
    have back : ∀ q w, P q = w → q = P.toDiffeomorph.symm w := fun q w h =>
      (P.toDiffeomorph.symm_apply_apply q).symm.trans (congrArg P.toDiffeomorph.symm h)
    have hlline : ∀ t y, ∃ t', B.cells.inl f (𝟙 b) ((B.hom f).bordism.outCollar (t, y)) =
        κ (t', y) := fun t y => by
      obtain ⟨t', ht'⟩ := (hlines t y).1
      exact ⟨t', back _ _ ((hP _).trans ht')⟩
    have h0 : ∀ y, (B.hom f).bordism.outEnd y ∈
        (B.hom f).bordism.outCollar '' {q | halfLineCoord q.1 < ε} := fun y =>
      ⟨_, halfLineMk_zero_lt hε y, rfl⟩
    obtain ⟨Φ, hΦ, Φ₁, Φ₂, Φ₃⟩ := exists_boundingMap_of_lines (f := B.hom f)
      (g := B.hom (f ≫ 𝟙 b)) k₁c (σ := B.cells.inl f (𝟙 b)) (fun q => (hS q).symm)
      (ψ := P.symm) P.symm.toDiffeomorph.continuous (apply_inEnd P.symm) (apply_outEnd P.symm)
      continuous_halfLineCoord continuous_halfLineMk halfLineMk_coord hκ hCc
      (fun q hq => back _ _ ((hP _).trans (hoff q fun h => hq (hsub h))))
      (by
        rintro q ⟨⟨t, y⟩, -, rfl⟩
        obtain ⟨t', ht'⟩ := hlline t y
        exact ⟨y, t', t, ht', rfl⟩)
      (HasEndMove.of_fixed (ψ := P.symm) (fun q => (hS q).symm) (by
          rintro q ⟨⟨t, y⟩, -, rfl⟩
          obtain ⟨t', ht'⟩ := hlline t y
          exact ⟨y, t', t, ht', rfl⟩)
        (B.hom (f ≫ 𝟙 b)).continuous_incl.1.2.1 (fun p => (hI p).symm) (Hom.inclIn_outEnd _))
      ⟨fun q => K.boundInr f (𝟙 b) (e q),
        fun q => B.cells.inr f (𝟙 b) (c q),
        k₂c.comp e.continuous,
        fun p => (congrArg (K.boundInr f (𝟙 b)) (e0 p)).trans
          ((meet _ _).2 ⟨p, rfl, rfl⟩).symm,
        fun p => (congrArg (K.boundInr f (𝟙 b)) (e1 p)).trans (hO p).symm,
        fun s y => (congrArg (K.boundInr f (𝟙 b)) (eS s y)).trans (hS' _).symm,
        fun s y hy => absurd (h0 y) (hCn _ hy),
        fun s y _ => by
          obtain ⟨t, ht⟩ := hcyl s y
          obtain ⟨t', ht'⟩ := hlline (halfLineMk 0) y
          exact ⟨y, t', t, ht', back _ _ ht⟩⟩
    refine ⟨Φ, hΦ, Φ₁, fun p => (Φ₂ _).trans ?_, Φ₃⟩
    rw [← hP]
    exact congrArg (fun q => (B.hom (f ≫ 𝟙 b)).boundaryIncl ((B.hom (f ≫ 𝟙 b)).inclBordism q))
      (P.toDiffeomorph.symm_apply_apply p)

end BordismPresentation.Signature

end
