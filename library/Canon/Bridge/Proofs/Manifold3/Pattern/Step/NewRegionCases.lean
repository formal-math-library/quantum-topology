/-
The regions of the children over a pushed pattern.
-/
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.ChildNewCells
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.ChildRegions
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.NewChangeCell
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.NewChildInner
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.NewJoinCell
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.NewRegionSurface

/-!
# The regions of the children

A region of a child that stays over the surface is that of a cell of points, of the triangle at
the zone of an edge or of that at a change between adjacent parents.  These cells are told apart
by the labels in them, each has one such region, and they are all cells with a new face whose kept
faces are adjacent.  So each region of a child is that of a cell or a non-compact cusp and each
cell has one region.

## Main results

* `Manifold3.Pattern.Cut.Triangulation.Pushed.region_cases`: **cells and non-compact cusps**.
* `Manifold3.Pattern.Cut.Triangulation.Pushed.cell_region`: **one region for each cell**.

This file contains auxiliary lemmas only.
-/

noncomputable section

open Set Topology TopManifold FinePattern
open AbstractSimplicialComplex (closedFace)
open scoped Pointwise

namespace Manifold3.Pattern

attribute [local instance] Region.decEq Region.decEqColour Region.finite
  Cut.Triangulation.Pushed.decEq

variable {X X' W : Type} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace W]
  {m : Marking X} {m' : Marking X'} {p : W → X} {G F : Type} [Group G] [DecidableEq G]
  [MulAction G F] {D : SimpleGraph F} {c : Cut m m'} {st : Stage m p G D}

/-- What a triangle of a child is seen as. -/
theorem CutRegion.image_base_triangle {G F V L : Type} [Group G] [MulAction G F]
    {D : SimpleGraph F} [MulAction G V] [MulAction G L] {σ : Skeleton G D V} {S : CutRegion σ L}
    {v : V} {a b d : S.FaceAt v} {A B C : (F ⊕ L) ⊕ S.region.Face} (ha : S.base a.1 = A)
    (hb : S.base b.1 = B) (hd : S.base d.1 = C) :
    S.base '' (Subtype.val '' ({a, b, d} : Set (S.FaceAt v))) = {A, B, C} := by
  simp only [image_insert_eq, image_singleton, ha, hb, hd]

namespace Cut.Triangulation.Pushed

variable {τ : c.Triangulation st.placeMarks} {S : LiftedSurface c.C st.deck τ.K τ.e} {Pos : Type}
  {b : Pos → τ.Vertex} {next : Equiv.Perm Pos} {hb : IsBoundary (smallFaces τ.K) b next}
  {hp : Canon.IsUniversalCover p} (P : Pushed τ S hb hp) [T2Space W] [Fintype Pos]
  (hrim : {x : τ.K.stdRealization | ∃ y, (x : τ.Vertex → ℝ) ∈ closedFace {b y, b (next y)}} =
    complexPart τ.R)
  (hrv : ∀ a, τ.K.vertex a ∈ complexPart τ.R → ∃ y, b y = a)
  (hbd : IsClosed (boundary 3 X)) [T2Space X] [LocallyPathConnectedSpace W]
  [LocallyCompactSpace W] [CompactSpace X] [ConnectedSpace X] [CompactSpace X']
  [PathConnectedSpace X] [LocallyPathConnectedSpace X] (w₀ : W)
  (hX : IsTopologicalManifold 3 X)
  (positive : (liftedRegion τ S hb).Vert → (liftedRegion τ S hb).Vert →
    (liftedRegion τ S hb).Vert → Prop)
  (hpos : FinePattern.IsOrientation (liftedRegion τ S hb).faces positive)
  (hpos_act : ∀ g {u v w}, positive u v w → positive ((liftedRegion τ S hb).act g u)
    ((liftedRegion τ S hb).act g v) ((liftedRegion τ S hb).act g w))
  (ideal : Set (Sym2 (liftedRegion τ S hb).Face)) (hsparse : IsSparse ideal)
  (hideal : ∀ g : G, ∀ e ∈ ideal, e.map ((liftedRegion τ S hb).faceHom g) ∈ ideal)

/-- **The cell of a region of a child that stays over the surface**, of one of three kinds. -/
theorem surface_region_cell {v : Canon.Piece (p w₀) c.C.surfaceᶜ} :
    letI := vertexAction c.C hp w₀ st.deck
    letI := lineAction c st.deck
    let R := τ.cutRegion S hb hrim hrv hp hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    let place := P.newPlace hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    let link := P.newLink hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    let A := (fun u : c.LiftedPiece hp w₀ v => u.1.1.1) ⁻¹' boundary 3 X' \ web (R.graphAt v)
      (fun a => {y : c.LiftedPiece hp w₀ v | y.1.1.2 ∈ st.childPlace place a.1})
      (fun a b => {y : c.LiftedPiece hp w₀ v | y.1.1.2 ∈ st.childLink link a.1 b.1}) univ
    let f := c.keptAt st hp w₀ R (fun _ _ => Iff.rfl) v
    let lab := τ.rimLabel S hb hrim hrv hp hbd hX
    let lbl := τ.fineLabel S hb hrim hrv hp hbd hX
    let fb := (liftedRegion τ S hb).faceBoundary
    ∀ y ∈ A, (∀ u ∈ connectedComponentIn A y, p u.1.1.2 ∈ c.C.surface) →
      ∃ s, IsCell (R.graphAt v) s ∧ IsCellRegion (R.graphAt v)
          (fun a => {y : c.LiftedPiece hp w₀ v | y.1.1.2 ∈ st.childPlace place a.1})
          (fun a b => {y : c.LiftedPiece hp w₀ v | y.1.1.2 ∈ st.childLink link a.1 b.1}) s
          (connectedComponentIn A y) ∧
        (∃ n ∈ s, n ∉ range f) ∧ (∀ a b, f a ∈ s → f b ∈ s → a ≠ b → D.Adj a.1 b.1) ∧
        ((y.1.1.2 ∈ (P.base.shrink P.collar).support ∧ ∀ a ∈ s, ∃ q, R.base a.1 = .inr q) ∨
          (∃ x, ∃ d : ℤ, P.height (τ.fineNext S hb x) + d = P.rise x ∧
            connectedComponentIn A y = {u | u.1.1.2 ∈ P.chart (P.foot (coarse x)) ''
              quad (P.rungEnds lab (lbl x) x 0)
                (P.rungEnds lab (lbl x) (τ.fineNext S hb x) d)} ∧
            R.base '' (Subtype.val '' s) =
              {.inl (lbl x), .inr (fb x), .inr (fb (τ.fineNext S hb x))}) ∨
          ∃ z, lbl z ≠ lbl (τ.fineNext S hb z) ∧
            connectedComponentIn A y = {u | u.1.1.2 ∈ P.chart (P.changeFoot z) '' quad
              (P.rungEnds lab (lbl z) (τ.fineNext S hb z) 0)
              (P.rungEnds lab (lbl (τ.fineNext S hb z)) (τ.fineNext S hb z) 0)} ∧
            R.base '' (Subtype.val '' s) =
              {.inl (lbl z), .inl (lbl (τ.fineNext S hb z)), .inr (fb (τ.fineNext S hb z))}) := by
  let := vertexAction c.C hp w₀ st.deck
  let := lineAction c st.deck
  intro R place link A f lab lbl fb y hy hS
  have notKept : ∀ {n : R.FaceAt v} {q}, R.base n.1 = .inr q → n ∉ range f := by
    rintro n q h ⟨a, rfl⟩
    exact Sum.inl_ne_inr h
  have comp : ∀ {U : Set W}, {u : c.LiftedPiece hp w₀ v | u.1.1.2 ∈ U} ∈
      regions (fun y : c.LiftedPiece hp w₀ v => y.1.1.1) (R.graphAt v)
        (fun a => {y | y.1.1.2 ∈ st.childPlace place a.1})
        (fun a b => {y | y.1.1.2 ∈ st.childLink link a.1 b.1}) →
      y.1.1.2 ∈ U → connectedComponentIn A y = {u | u.1.1.2 ∈ U} := by
    rintro U ⟨y₀, -, e⟩ hyU
    rw [← e]
    exact (connectedComponentIn_eq (e.symm.subset hyU)).symm
  rcases P.surface_region_cases hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
      y hy hS with hshrink | ⟨x, d, hd, he, hU, hxv⟩ | ⟨z, u, u', hu, hu', huu, hadj, hU, hzv⟩
  · obtain ⟨s, hs, hsC, -, hall⟩ := P.child_inner_region hrim hrv hbd w₀ hX positive hpos hpos_act
      ideal hsparse hideal y hy hshrink
    obtain ⟨n, hn⟩ : s.Nonempty := by
      rcases hs with ⟨a, _, _, -, -, -, rfl⟩ | ⟨a, _, _, _, -, rfl⟩ <;> exact ⟨a, mem_insert a _⟩
    obtain ⟨q, hq⟩ := hall n hn
    exact ⟨s, hs, hsC, ⟨n, hn, notKept hq⟩,
      fun a _ ha _ _ => let ⟨q, hq⟩ := hall _ ha; absurd hq Sum.inl_ne_inr,
      .inl ⟨hshrink, hall⟩⟩
  · obtain ⟨a, n, n', ha, hn, hn', han, hnn, hna, -, hreg, hcell⟩ := P.exists_joinCell hrim hrv hbd
      w₀ hX positive hpos hpos_act ideal hsparse hideal (v := v) hd he hxv
    have hC := comp hreg hU
    refine ⟨{a, n, n'}, .inl ⟨a, n, n', han, hnn, hna, rfl⟩, hC.symm ▸ hcell,
      ⟨n, by simp, notKept hn⟩, fun i j hi hj hij => ?_, .inr (.inl ⟨x, d, he, hC, ?_⟩)⟩
    · have key : ∀ {i}, f i ∈ ({a, n, n'} : Set (R.FaceAt v)) → f i = a := fun {i} h => by
        rcases h with h | h | h
        exacts [h, absurd (mem_range_self i) (h.symm ▸ notKept hn),
          absurd (mem_range_self i) (h.symm ▸ notKept hn')]
      exact absurd (f.injective ((key hi).trans (key hj).symm)) hij
    · exact CutRegion.image_base_triangle ha hn hn'
  · have hne : lbl z ≠ lbl (τ.fineNext S hb z) := fun e =>
      huu (Sum.inl_injective (hu.symm.trans (e.trans hu')))
    obtain ⟨a, a', n, ha, ha', hn, haa, han, hna, -, hreg, hcell⟩ := P.exists_changeCell hrim hrv
      hbd w₀ hX positive hpos hpos_act ideal hsparse hideal (v := v) hne hu hu' hadj hzv
    have hC := comp hreg hU
    refine ⟨{a, a', n}, .inl ⟨a, a', n, haa, han, hna, rfl⟩, hC.symm ▸ hcell,
      ⟨n, by simp, notKept hn⟩, fun i j hi hj hij => ?_, .inr (.inr ⟨z, hne, hC, ?_⟩)⟩
    · have key : ∀ {i}, f i ∈ ({a, a', n} : Set (R.FaceAt v)) → f i = a ∨ f i = a' := fun {i} h => by
        rcases h with h | h | h
        exacts [.inl h, .inr h, absurd (mem_range_self i) (h.symm ▸ notKept hn)]
      refine f.map_adj_iff.1 ?_
      rcases key hi with e | e <;> rcases key hj with e' | e' <;> rw [e, e']
      exacts [absurd (f.injective (e.trans e'.symm)) hij, haa, haa.symm,
        absurd (f.injective (e.trans e'.symm)) hij]
    · exact CutRegion.image_base_triangle ha ha' hn

/-- **A cell has one region over the surface at most.** -/
theorem surface_region_unique {v : Canon.Piece (p w₀) c.C.surfaceᶜ} :
    letI := vertexAction c.C hp w₀ st.deck
    letI := lineAction c st.deck
    let R := τ.cutRegion S hb hrim hrv hp hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    let place := P.newPlace hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    let link := P.newLink hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    let Pl := fun a : R.FaceAt v => {y : c.LiftedPiece hp w₀ v | y.1.1.2 ∈ st.childPlace place a.1}
    let Lk := fun a b : R.FaceAt v =>
      {y : c.LiftedPiece hp w₀ v | y.1.1.2 ∈ st.childLink link a.1 b.1}
    ∀ s, IsCell (R.graphAt v) s →
      ∀ C ∈ regions (fun u : c.LiftedPiece hp w₀ v => u.1.1.1) (R.graphAt v) Pl Lk,
      ∀ C' ∈ regions (fun u : c.LiftedPiece hp w₀ v => u.1.1.1) (R.graphAt v) Pl Lk,
      (∀ u ∈ C, p u.1.1.2 ∈ c.C.surface) → (∀ u ∈ C', p u.1.1.2 ∈ c.C.surface) →
      IsCellRegion (R.graphAt v) Pl Lk s C → IsCellRegion (R.graphAt v) Pl Lk s C' → C = C' := by
  let := vertexAction c.C hp w₀ st.deck
  let := lineAction c st.deck
  intro R place link Pl Lk s hs
  have hmem := c.mem_of_mem_web_child st hp w₀ R v
    (P.disjoint_newPlace hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal)
    (P.disjoint_newLink_place hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal)
  rintro _ ⟨y, hy, rfl⟩ _ ⟨y', hy', rfl⟩ hS hS' h h'
  obtain ⟨t, -, ht, -, -, hkind⟩ :=
    P.surface_region_cell hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal y hy hS
  obtain ⟨t', -, ht', -, -, hkind'⟩ :=
    P.surface_region_cell hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal y' hy' hS'
  have same : ∀ {y t}, IsCellRegion (R.graphAt v) Pl Lk t (connectedComponentIn
        ((fun u : c.LiftedPiece hp w₀ v => u.1.1.1) ⁻¹' boundary 3 X' \
          web (R.graphAt v) Pl Lk univ) y) →
      IsCellRegion (R.graphAt v) Pl Lk s (connectedComponentIn
        ((fun u : c.LiftedPiece hp w₀ v => u.1.1.1) ⁻¹' boundary 3 X' \
          web (R.graphAt v) Pl Lk univ) y) → t = s := fun h₁ h₂ => Subset.antisymm
    (fun u hu => let ⟨z, hz, hzu⟩ := h₁.meets_place u hu
      c.child_mem_of_mem_closure hp w₀ hmem h₂ hzu hz)
    (fun u hu => let ⟨z, hz, hzu⟩ := h₂.meets_place u hu
      c.child_mem_of_mem_closure hp w₀ hmem h₁ hzu hz)
  obtain rfl := same ht h
  obtain rfl := same ht' h'
  rcases hkind with ⟨hz, hall⟩ | ⟨x, d, he, hC, him⟩ | ⟨z, hne, hC, him⟩ <;>
    rcases hkind' with ⟨hz', hall'⟩ | ⟨x', d', he', hC', him'⟩ | ⟨z', hne', hC', him'⟩
  · exact P.child_inner_unique hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal _
      hs y hy y' hy' hz hz' h h'
  · obtain ⟨_, ⟨a, ha, rfl⟩, e⟩ := him'.symm.subset (mem_insert _ _)
    obtain ⟨q, hq⟩ := hall a ha
    exact absurd (e.symm.trans hq) Sum.inl_ne_inr
  · obtain ⟨_, ⟨a, ha, rfl⟩, e⟩ := him'.symm.subset (mem_insert _ _)
    obtain ⟨q, hq⟩ := hall a ha
    exact absurd (e.symm.trans hq) Sum.inl_ne_inr
  · obtain ⟨_, ⟨a, ha, rfl⟩, e⟩ := him.symm.subset (mem_insert _ _)
    obtain ⟨q, hq⟩ := hall' a ha
    exact absurd (e.symm.trans hq) Sum.inl_ne_inr
  · obtain rfl : x = x' := CutRegion.junction_injective (S := R) (him.symm.trans him')
    obtain rfl : d = d' := by exact_mod_cast add_left_cancel (he.trans he'.symm)
    exact hC.trans hC'.symm
  · exact absurd (him.symm.trans him') (CutRegion.junction_ne_corner (S := R) hne')
  · obtain ⟨_, ⟨a, ha, rfl⟩, e⟩ := him.symm.subset (mem_insert _ _)
    obtain ⟨q, hq⟩ := hall' a ha
    exact absurd (e.symm.trans hq) Sum.inl_ne_inr
  · exact absurd (him'.symm.trans him) (CutRegion.junction_ne_corner (S := R) hne)
  · obtain rfl : z = z' := CutRegion.corner_injective (S := R) (him.symm.trans him')
    exact hC.trans hC'.symm

/-- **Each cell with a new face whose kept faces are adjacent has a region.** -/
theorem exists_surface_region {v : Canon.Piece (p w₀) c.C.surfaceᶜ} :
    letI := vertexAction c.C hp w₀ st.deck
    letI := lineAction c st.deck
    let R := τ.cutRegion S hb hrim hrv hp hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    let place := P.newPlace hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    let link := P.newLink hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    let f := c.keptAt st hp w₀ R (fun _ _ => Iff.rfl) v
    R.IsCellular → ∀ s, IsCell (R.graphAt v) s → (∃ n ∈ s, n ∉ range f) →
      (∀ a b, f a ∈ s → f b ∈ s → a ≠ b → D.Adj a.1 b.1) →
      ∃ C ∈ regions (fun u : c.LiftedPiece hp w₀ v => u.1.1.1) (R.graphAt v)
          (fun a => {y | y.1.1.2 ∈ st.childPlace place a.1})
          (fun a b => {y | y.1.1.2 ∈ st.childLink link a.1 b.1}),
        IsCellRegion (R.graphAt v)
          (fun a => {y : c.LiftedPiece hp w₀ v | y.1.1.2 ∈ st.childPlace place a.1})
          (fun a b => {y | y.1.1.2 ∈ st.childLink link a.1 b.1}) s C := by
  let := vertexAction c.C hp w₀ st.deck
  let := lineAction c st.deck
  intro R place link f hR s hs hnew hadj
  have keptOf : ∀ (a : R.FaceAt v) k, a.1 = Sum.inl k →
      ∃ i, f i = a ∧ i.1 = k.1.2 := fun a k h => by
    have hk : k.1.1 = v := by
      have := a.2
      rw [h] at this
      exact this
    refine ⟨⟨k.1.2, hk ▸ k.2⟩, Subtype.ext ?_, rfl⟩
    rw [h]
    exact congrArg Sum.inl (Subtype.ext (Prod.ext hk.symm rfl))
  have hright : ∃ a ∈ s, a.1.isRight := by
    obtain ⟨n, hn, hnr⟩ := hnew
    refine ⟨n, hn, ?_⟩
    rcases h : n.1 with k | n'
    · obtain ⟨i, hi, -⟩ := keptOf n k h
      exact absurd ⟨i, hi⟩ hnr
    · rfl
  have hinj : Function.Injective fun t : Set (R.FaceAt v) => R.base '' (Subtype.val '' t) := by
    intro t t' e
    simp only [← image_comp] at e
    exact image_injective.2 (fun a a' e => CutRegion.faceAt_ext e) e
  have point : ∀ {q}, Sum.inr q ∈ R.base '' (Subtype.val '' s) →
      P.drawing.point q ∈ c.C.region hp w₀ v := fun ⟨_, ⟨a, _, rfl⟩, e⟩ =>
    P.point_mem_region hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal a e
  -- two kept faces of the cell are adjacent
  have kept_adj : ∀ {u u' : F}, Sum.inl (Sum.inl u) ∈ R.base '' (Subtype.val '' s) →
      Sum.inl (Sum.inl u') ∈ R.base '' (Subtype.val '' s) → u ≠ u' → D.Adj u u' := by
    rintro u u' ⟨_, ⟨a, ha, rfl⟩, ea⟩ ⟨_, ⟨a', ha', rfl⟩, ea'⟩ huu
    obtain ⟨k, hk, rfl⟩ := R.exists_kept_of_base ea
    obtain ⟨k', hk', rfl⟩ := R.exists_kept_of_base ea'
    obtain ⟨i, hi, hik⟩ := keptOf a k hk
    obtain ⟨j, hj, hjk⟩ := keptOf a' k' hk'
    rw [← hik, ← hjk] at huu ⊢
    exact hadj i j (hi.symm ▸ ha) (hj.symm ▸ ha') fun hij => huu (congrArg Subtype.val hij)
  rcases hR.cell_new_cases hs hright with
    hall | ⟨x, him⟩ | ⟨z, hne, u, u', hu, hu', huu, him⟩ | ⟨z, hne, u, u', hu, hu', huu, him⟩
  · obtain ⟨y, hy, -, h⟩ := P.exists_child_inner hrim hrv hbd w₀ hX positive hpos hpos_act ideal
      hsparse hideal s hs hall
    exact ⟨_, mem_image_of_mem _ hy, h⟩
  · obtain ⟨d, hd, he, -⟩ := P.exists_joinZone hrim hrv hbd hX x
    obtain ⟨a, n, n', ha, hn, hn', -, -, -, -, hreg, hcell⟩ := P.exists_joinCell hrim hrv hbd
      w₀ hX positive hpos hpos_act ideal hsparse hideal (v := v) hd he
      (point (him.symm.subset (mem_insert_of_mem _ (mem_insert _ _))))
    obtain rfl : s = {a, n, n'} := hinj (him.trans (CutRegion.image_base_triangle ha hn hn').symm)
    exact ⟨_, hreg, hcell⟩
  · obtain ⟨a, a', n, ha, ha', hn, -, -, -, -, hreg, hcell⟩ := P.exists_changeCell hrim hrv
      hbd w₀ hX positive hpos hpos_act ideal hsparse hideal (v := v) hne hu hu' huu
      (point (him.symm.subset (mem_insert_of_mem _ (mem_insert_of_mem _ (mem_singleton _)))))
    obtain rfl : s = {a, a', n} := hinj (him.trans (CutRegion.image_base_triangle ha ha' hn).symm)
    exact ⟨_, hreg, hcell⟩
  · rw [hu, hu'] at him hne
    exact absurd (kept_adj (him (mem_insert _ _)) (him (mem_insert_of_mem _ (mem_insert _ _)))
      fun e => hne (congrArg Sum.inl e)) huu

/-- **A region of a child is that of a cell or a non-compact lifted cusp component.** -/
theorem region_cases :
    letI := vertexAction c.C hp w₀ st.deck
    letI := lineAction c st.deck
    let S' := τ.cutRegion S hb hrim hrv hp hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    let place := P.newPlace hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    let link := P.newLink hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    ∀ v, ∀ R ∈ regions (fun y : c.LiftedPiece hp w₀ v => y.1.1.1)
        (S'.graphAt v)
        (fun a : S'.FaceAt v => {y | y.1.1.2 ∈ st.childPlace place a.1})
        (fun a b => {y | y.1.1.2 ∈ st.childLink link a.1 b.1}),
      (∃ s, IsCell (S'.graphAt v) s ∧
        IsCellRegion (S'.graphAt v)
          (fun a : S'.FaceAt v => {y | y.1.1.2 ∈ st.childPlace place a.1})
          (fun a b => {y | y.1.1.2 ∈ st.childLink link a.1 b.1}) s R) ∨
        ∃ y ∈ (fun y : c.LiftedPiece hp w₀ v => y.1.1.1) ⁻¹' m'.cusp,
          ¬ IsCompact (connectedComponentIn
            ((fun y : c.LiftedPiece hp w₀ v => y.1.1.1) ⁻¹' m'.cusp) y) ∧
          R = connectedComponentIn ((fun y : c.LiftedPiece hp w₀ v => y.1.1.1) ⁻¹' m'.cusp) y \
            web (S'.graphAt v)
              (fun a : S'.FaceAt v => {y | y.1.1.2 ∈ st.childPlace place a.1})
              (fun a b => {y | y.1.1.2 ∈ st.childLink link a.1 b.1}) univ := by
  let := vertexAction c.C hp w₀ st.deck
  let := lineAction c st.deck
  have := c.locallyConnectedSpace_sides
  intro R place link v
  refine c.child_region_cases st hp w₀ (c.keptAt st hp w₀ R (fun _ _ => Iff.rfl) v) hX
    (fun _ => rfl) (fun _ _ _ => rfl)
    (P.child_web_off hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal)
    (fun u hu => c.newSides_subset_web st hp w₀ R v
      (P.exists_side hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal) hX hu)
    (P.crossFace hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal v)
    (P.exists_crossingBand hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal v)
    (P.mem_of_crossFace_eq hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal v)
    (P.not_adj_crossFace hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal v)
    fun y hy hS => ?_
  obtain ⟨s, h₁, h₂, h₃, h₄, -⟩ :=
    P.surface_region_cell hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal y hy hS
  exact ⟨s, h₁, h₂, h₃, h₄⟩

/-- **Each cell of a child has one region.** -/
theorem cell_region :
    letI := vertexAction c.C hp w₀ st.deck
    letI := lineAction c st.deck
    let S' := τ.cutRegion S hb hrim hrv hp hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    let place := P.newPlace hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    let link := P.newLink hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    S'.IsCellular → ∀ v, ∀ s : Set (S'.FaceAt v), IsCell (S'.graphAt v) s →
      ∃! R, R ∈ regions (fun y : c.LiftedPiece hp w₀ v => y.1.1.1)
          (S'.graphAt v)
          (fun a => {y | y.1.1.2 ∈ st.childPlace place a.1})
          (fun a b => {y | y.1.1.2 ∈ st.childLink link a.1 b.1}) ∧
        IsCellRegion (S'.graphAt v)
          (fun a : S'.FaceAt v => {y | y.1.1.2 ∈ st.childPlace place a.1})
          (fun a b => {y | y.1.1.2 ∈ st.childLink link a.1 b.1}) s R := by
  let := vertexAction c.C hp w₀ st.deck
  let := lineAction c st.deck
  have := c.locallyConnectedSpace_sides
  intro R place link hR v s hs
  refine c.child_cell_region st hp w₀ (c.keptAt st hp w₀ R (fun _ _ => Iff.rfl) v)
    (c.mem_of_mem_web_child st hp w₀ R v
      (P.disjoint_newPlace hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal)
      (P.disjoint_newLink_place hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal))
    hX (fun _ => rfl) (fun _ _ _ => rfl)
    (P.child_web_off hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal)
    (fun u hu => c.newSides_subset_web st hp w₀ R v
      (P.exists_side hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal) hX hu)
    (fun _ _ h => c.exists_link_point st hp w₀ R (fun _ _ => Iff.rfl) v
      (P.exists_side hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal)
      (P.link_comm hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal)
      (P.newLink_arc hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal)
      (P.newLink_subset hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal)
      (P.disjoint_newLink_place hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal)
      hX h)
    (P.crossFace hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal v)
    (P.exists_crossingBand hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal v)
    (P.mem_of_crossFace_eq hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal v)
    (P.not_adj_crossFace hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal v)
    (fun y hy hS => ?_)
    (P.surface_region_unique hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal)
    (P.exists_surface_region hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal hR)
    (P.exists_crossing hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal v)
    (fun a a' n hne hnD hn ha ha' => ?_) hs
  · obtain ⟨s, h₁, h₂, h₃, h₄, -⟩ :=
      P.surface_region_cell hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal y hy hS
    exact ⟨s, h₁, h₂, h₃, h₄⟩
  -- two kept faces that are not adjacent have two common neighbours
  obtain ⟨k | n', hn'⟩ := n
  · exact absurd ⟨⟨k.1.2, (show k.1.1 = v from hn') ▸ k.2⟩, Subtype.ext (congrArg Sum.inl
      (Subtype.ext (Prod.ext (show k.1.1 = v from hn').symm rfl)))⟩ hn
  rw [← hR.crossed n' _ _ (fun e => hne (Subtype.ext (congrArg (fun k => k.1.2) e))) ha ha' hnD,
    ← Subtype.val_injective.encard_image]
  congr 1
  ext w
  refine ⟨fun ⟨d, hd, e⟩ => e ▸ hd, fun hw => ⟨⟨w, ?_⟩, hw, rfl⟩⟩
  exact ((R.childAdj_iff_model.1 hw.1).1.symm.trans (Subtype.prop (c.keptAt st hp w₀ R
    (fun _ _ => Iff.rfl) v a)) :)

end Cut.Triangulation.Pushed

end Manifold3.Pattern

end
