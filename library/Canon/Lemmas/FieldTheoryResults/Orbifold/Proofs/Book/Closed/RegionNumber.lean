/-
The closed value of a book with fillings in its lenses.
-/
import Canon.Lemmas.DGGPR.LawsHold.GluingCongr
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Closed.AnomalyValue
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Cut.SeamBook
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionLens.LensFilling
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionLens.SeamJoinFigure
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionLens.SlabFigure
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionValue.Region
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.System

/-!
# The number of a book with regions

A closed manifold carries, off the insides of the lenses of a book, the dual graph of the book
coloured by a special orbifold datum and, in every lens, a graph of a filling.  Up to a
diffeomorphism this is the straight picture of the book with, in a slab at the seam, the figures
that read the graphs of the fillings and the strands outside the regions.  So its closed value is
the surgery sum of the traces of the operator of the book followed by the diagrams in the slab.

## Main results

* `FieldTheoryResults.Orbifold.exists_regionNumber`: the number.
* `FieldTheoryResults.Orbifold.componentEquiv_unique`: the identification of its circles is unique.
-/

open Set Function Filter Topology RibbonGraphB DGGPR CategoryTheory MonoidalCategory Manifold
open TensorCat
open Autonomous (listObj)
open DefectTQFT DefectTQFT.SurgeryHQFT DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.SurgeryHQFT.OpenBook.Model
open DefectTQFT.SurgeryHQFT.OpenBook.Stages
  (bookSchedule bookLayering bookFlips bookWord rowTable slots PageStrand)
open DefectTQFT.SurgeryHQFT.OpenBook.Cell (BookShears BookChoices BookScene straightPoint
  straightDomain centroid bookChart)
open DefectTQFT.BookPicture (signedIso)
open TangleB.RibbonCat (signedObj)
open ReshetikhinTuraev (Component anomalyFactor surgeryFactor)
open Canon.HandlebodyProfile (edge)
open scoped Manifold ContDiff

universe w' v' v u

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {Y : Type v'} [TopologicalSpace Y] {y₀ : Y} {G : Type w'} [Group G]
  {φ : FundamentalGroup.Concat Y y₀ ≃* G}
  {k : Type v} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {D₀ : k}
  {M : BordismB (DecoratedSurface.empty : DecoratedSurface C).surface
    (DecoratedSurface.empty : DecoratedSurface C).surface}
  {n : ℕ} {w : List (Fin (n - 1) × Bool)} {t : Fin n → G} {d : Component w → G}
  {γ : C(M.carrier, Y)}

omit [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [IsAlgClosed k] [MonoidalCategory C] [RigidCategory C] in
/-- An identification of the surgered circles of a presentation with the components of the
closure that matches their bases is unique. -/
theorem componentEquiv_unique {W : BordismB (BordismB.ClosedOrientedManifold.empty 2)
      (BordismB.ClosedOrientedManifold.empty 2)} {δ : C(W.carrier, Y)}
    (P : Presentation φ w t d W.orientation δ) {ec ec' : Fin P.m ≃ Component w}
    (h : ∀ i, (Braid.strandPerm w).SameCycle (P.base (ec.symm (Component.mk w i))) i)
    (h' : ∀ i, (Braid.strandPerm w).SameCycle (P.base (ec'.symm (Component.mk w i))) i) :
    ec = ec' := by
  have key : ∀ {e : Fin P.m ≃ Component w},
      (∀ i, (Braid.strandPerm w).SameCycle (P.base (e.symm (Component.mk w i))) i) →
      ∀ j, e j = Component.mk w (P.base j) := fun {e} he j => by
    obtain ⟨i, hi⟩ := Quotient.exists_rep (e j)
    have := he i
    rw [show Component.mk w i = e j from hi, e.symm_apply_apply] at this
    rw [(Component.mk_eq_mk_iff w _ _).2 this]
    exact hi.symm
  exact Equiv.ext fun j => (key h j).trans (key h' j).symm

omit [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [IsAlgClosed k] in
/-- The graph of a cobordism is drawn inside it. -/
theorem figure_mem_interior {S S' : DecoratedSurface C} {W : BordismB S.surface S'.surface}
    (T : CobordismGraph (S := S) (S' := S') W) :
    (∀ z ∈ T.figure.1, z.1 ∈ (𝓡∂ (2 + 1)).interior W.carrier) ∧
      ∀ q ∈ T.figure.2, ∀ x, q.1 x ∈ (𝓡∂ (2 + 1)).interior W.carrier := by
  have key : ∀ x ∈ Sigma.fst '' T.figure.1 ∪ ⋃ w ∈ T.figure.2, range w.1,
      x ∈ (𝓡∂ (2 + 1)).interior W.carrier := fun x hx => by
    rw [← ModelWithCorners.compl_boundary, mem_compl_iff, W.boundary_eq, mem_union, not_or]
    exact notMem_ends_of_mem_figure T hx
  exact ⟨fun z hz => key _ (Or.inl ⟨z, hz, rfl⟩),
    fun q hq x => key _ (Or.inr (mem_iUnion₂.2 ⟨q, hq, x, rfl⟩))⟩

omit [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [IsAlgClosed k] in
/-- A figure of a slab that is shown inside a diagram of the seam meets the ends of the slab, if
only over the middles of the row, only in the strands of the row; its coupons lie strictly
inside. -/
theorem ends_of_seamDiagram {s : BookShears w} {slack : ℝ} {Ch : BookChoices s slack}
    (E : BookScene Ch) {t₂ : ℝ} (ht : t₂ < E.margin) {colS : PageStrand n → C} {X : C}
    (hX : ∀ i, colS (.inl i) = X) {F : Figure C}
    (Ed : Diagram (Coordinates.seamBoundary colS) (Coordinates.seamBoundary colS))
    (hF : F.map (seamBox E t₂) ≤ Ed.figure)
    (hC : ∀ z ∈ F.1, z.1.2.2 ∈ ({t₂, E.margin} : Set ℝ) →
      ∃ i, straightPoint z.1 = centroid (slots n) (rowTable n i)) :
    (∀ z ∈ F.1, z.1.2.2 ∈ ({t₂, E.margin} : Set ℝ) →
      z ∈ (rowStrands {t₂, E.margin} fun _ : Fin (4 * (n + 1)) => X).1) ∧
      ∀ q ∈ F.2, ∀ x, (q.1 x).2.2 ∈ Ioo t₂ E.margin := by
  have hL : 0 < E.margin - t₂ := sub_pos.2 ht
  obtain ⟨δ, hδ, -, hlo, -, hhi, -, hheight⟩ := Ed.exists_collar
  refine ⟨fun z hz hzt => ?_, fun q hq x => ?_⟩
  · set Ψ := seamBox E t₂ with hΨ
    have hz' : (Ψ z.1, fderiv ℝ Ψ z.1 z.2.1, fderiv ℝ Ψ z.1 z.2.2.1, z.2.2.2) ∈
        Ed.figure.1 := hF.1 ⟨z, hz, rfl⟩
    have hrow : (Ψ z.1, fderiv ℝ Ψ z.1 z.2.1, fderiv ℝ Ψ z.1 z.2.2.1, z.2.2.2) ∈
        ((rowStrands (Icc t₂ E.margin) fun i => colS (.inl i)).map Ψ ⊔ slotLines colS).1 := by
      rw [hΨ, map_seamBox_rowStrands_sup E ht]
      rcases hzt with h | h
      · refine hhi _ hz' ?_
        show 1 - δ ≤ (E.margin - z.1.2.2) / (E.margin - t₂)
        rw [h, div_self hL.ne']
        linarith
      · refine hlo _ hz' ?_
        show (E.margin - z.1.2.2) / (E.margin - t₂) ≤ δ
        rw [h, sub_self, zero_div]
        exact hδ.le
    clear hz'
    rcases hrow with ⟨z', hz'', e'⟩ | hslot
    swap
    · simp only [slotLines, Prod.fst_iSup, mem_iUnion, iSup_eq_iUnion] at hslot
      obtain ⟨l, _, -, _, -, _, -, _, e'⟩ := hslot
      obtain ⟨i, hi⟩ := hC z hz hzt
      have h₁ := congrArg (fun p => ((p.1.1, p.1.2.1) : ℝ × ℝ)) e'
      have h₂ : seamRead E (straightPoint z.1) = Coordinates.seamPlace n (.inr l) := h₁
      rw [hi, (seamRead_eventuallyEq E i).self_of_nhds] at h₂
      refine absurd (seamPlace_injective n (a₁ := .inl i) (a₂ := .inr l) ?_) (by simp)
      simpa [Coordinates.seamPlace, Coordinates.slant] using h₂
    have hinj : ∀ p, Function.Injective (fderiv ℝ Ψ p) := fun p =>
      DefectTQFT.TetraSystem.injective_of_det3_ne_zero _ (det3_seamBox_neg E ht p).ne
    obtain ⟨p, v, v', X'⟩ := z
    obtain ⟨p', v₁, v₁', X₁⟩ := z'
    simp only [Prod.mk.injEq] at e'
    obtain ⟨h₁, h₂, h₃, rfl⟩ := e'
    obtain rfl := seamBox_injective E ht h₁
    obtain rfl := hinj _ h₂
    obtain rfl := hinj _ h₃
    simp only [rowStrands, Cell.lane, Prod.fst_iSup, mem_iUnion, iSup_eq_iUnion] at hz'' ⊢
    obtain ⟨i, s', -, a', ha', b', hb', c', e''⟩ := hz''
    simp only [Prod.mk.injEq] at e''
    obtain ⟨rfl, rfl, rfl, rfl⟩ := e''
    exact ⟨i, s', hzt, a', ha', b', hb', c', by rw [hX]⟩
  · have h := hheight (seamBox E t₂ ∘ q.1, q.2) (hF.2 ⟨q, hq, rfl⟩) x
    simp only [Function.comp_apply, seamBox] at h
    obtain ⟨h₁, h₂⟩ := h
    rw [lt_div_iff₀ hL] at h₁
    rw [div_lt_iff₀ hL] at h₂
    exact ⟨by nlinarith, by nlinarith⟩

omit [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [IsAlgClosed k] [MonoidalCategory C] [RigidCategory C] in
/-- The inverse of a filling read in a slab through a lens is differentiable on the open image of
the rounded handlebody. -/
theorem mdifferentiableAt_lensInverse {g a : ℕ} {h : a + g ≤ n}
    {δ : RegionIndex g → C(stdSimplex ℝ (Fin 3), ℝ × ℝ)} {K : ℝ × ℝ × ℝ → ℂ}
    (hK : IsRegionChart h δ K) {t₂ m : ℝ} (ht : t₂ < m)
    {A B : BordismB.ClosedOrientedManifold 2} {N : BordismB A B} {j : N.carrier → ℝ × ℝ × ℝ}
    {inv : ℝ × ℝ × ℝ → N.carrier}
    (hj : ∀ x ∈ (𝓡∂ (2 + 1)).interior N.carrier,
      IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ j x ∧ j x ∈ openRounded g ∧
        inv (lensPlace K t₂ m (j x)) = x)
    (hinv : ∀ p ∈ lensPlace K t₂ m '' openRounded g,
      inv p ∈ (𝓡∂ (2 + 1)).interior N.carrier ∧ lensPlace K t₂ m (j (inv p)) = p) :
    IsOpen (lensPlace K t₂ m '' openRounded g) ∧ ∀ p ∈ lensPlace K t₂ m '' openRounded g,
      MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) inv p := by
  set Ω := (𝓡∂ (2 + 1)).interior N.carrier
  set L := lensPlace K t₂ m
  have hbij : ∀ p ∈ openRounded g, Bijective (fderiv ℝ L p) := fun p hp =>
    have hi := DefectTQFT.TetraSystem.injective_of_det3_ne_zero _ (hK.det_lensPlace_neg ht hp).ne
    ⟨hi, LinearMap.surjective_of_injective (f := (fderiv ℝ L p).toLinearMap) hi⟩
  obtain ⟨hO, hLinv⟩ := Manifold.contDiffOn_invFunOn_of_bijective_fderiv (isOpen_openRounded g)
    (hK.contDiffOn_lensPlace t₂ m) (hK.injOn_lensPlace ht) hbij
  refine ⟨hO, fun p hp => ?_⟩
  have hne : Nonempty N.carrier := ⟨inv p⟩
  have hji : InjOn j Ω := fun x hx x' hx' e => by rw [← (hj x hx).2.2, e, (hj x' hx').2.2]
  set Lv := invFunOn L (openRounded g)
  have hLv : ∀ p ∈ L '' openRounded g, Lv p = j (inv p) := fun p hp => by
    obtain ⟨hx, e⟩ := hinv p hp
    conv_lhs => rw [← e]
    exact (hK.injOn_lensPlace ht).leftInvOn_invFunOn (hj _ hx).2.1
  have hev : inv =ᶠ[𝓝 p] invFunOn j Ω ∘ Lv := eventually_of_mem (hO.mem_nhds hp) fun p hp => by
    show inv p = invFunOn j Ω (Lv p)
    rw [hLv p hp]
    exact (hji.leftInvOn_invFunOn (hinv p hp).1).symm
  refine MDifferentiableAt.congr_of_eventuallyEq ?_ hev
  have h₁ := (Manifold.isLocalDiffeomorphAt_invFunOn ((𝓡∂ (2 + 1)).isOpen_interior (n := ∞)
    (by simp)) hji (hinv p hp).1 (hj _ (hinv p hp).1).1).mdifferentiableAt (by simp)
  rw [← hLv p hp] at h₁
  exact h₁.comp p ((hLinv.contDiffAt (hO.mem_nhds hp)).differentiableAt (by simp)).mdifferentiableAt

/-- **The number of a book with regions**: for the screen of the book, lenses with a graph of a
filling in each and diagrams of the slab that read these graphs, the closed value of the manifold
is the anomaly factor times the surgery sum of the traces of the operator of the book followed
by the diagrams at the seam. -/
theorem exists_regionNumber (hθ : IsModular k θ) (hD₀ : D₀ ^ 2 = premodularDim k θ)
    [Fintype (TensorCat.SimpleClass C)] (D : SpecialOrbifoldDatum k θ) (Z : RTTheory k θ D₀)
    (P : Presentation φ w t d M.orientation γ) [ConnectedSpace M.carrier]
    (hB : (𝓡∂ (2 + 1)).boundary M.carrier = ∅) (u : Fin (bookFlips w).length → Fin 4 → Fin 4 → ℕ)
    {Zs : Set ℂ} (hZs : IsCompact Zs) (hZd : Zs ⊆ straightDomain (slots n)) :
    ∃ (s : BookShears w) (slack : ℝ) (Ch : BookChoices s slack),
    ∀ (Cs : Fin (bookLayering w).flips → Set (page n)) (hts : ℕ → page n → ℝ)
      (hh : IsHeights (fun j => (bookLayering w).quad j '' innerSquare) Cs hts)
      (e : M.carrier ≃ₜ M.carrier)
      (he : e '' (𝓡∂ (2 + 1)).boundary M.carrier = (𝓡∂ (2 + 1)).boundary M.carrier)
      (τ : Fin (bookFlips w).length × Fin 4 → ℝ × ℝ × ℝ → ℝ)
      (rad : Fin (bookFlips w).length × Fin 4 → ℝ),
      ((bookLayering w).withHeights hh).IsTimed P.isBookMap_bookMap Ch.straighten e τ rad →
      (∀ x, rad x < Ch.depth x.1) →
    let Dd : ((P.system hh hB).map e he).DualData C := datumData D _ u
    ∃ (ec : Fin P.m ≃ Component w) (E : BookScene Ch) (t₂ : ℝ),
      (∀ i, (Braid.strandPerm w).SameCycle (P.base (ec.symm (Component.mk w i))) i) ∧
      t₂ ∈ Ioo (0 : ℝ) E.margin ∧
    ∀ {ι : Type} [Finite ι] {g a : ι → ℕ}
      {δ : ∀ i, RegionIndex (g i) → C(stdSimplex ℝ (Fin 3), ℝ × ℝ)} {hL : IsRegionLayout w g a}
      {K : ι → ℝ × ℝ × ℝ → ℂ} {b κ : ℝ} {ρ : C(page n, ℝ)}
      {Φ : ∀ i, C(closedRounded (g i), M.carrier)} (_ : IsLensFamily P hL δ K b κ ρ Φ) {c : ℝ}
      (_ : ((bookFlips w).length : ℝ) * c + MoveBall.rate ≤ 1 / 2) (_ : κ * √edge < c)
      {S : ι → DecoratedSurface C} (N : ∀ i, DecoratedCobordism DecoratedSurface.empty (S i))
      (j : ∀ i, (N i).toBordismB.carrier → ℝ × ℝ × ℝ)
      (inv : ∀ i, ℝ × ℝ × ℝ → (N i).toBordismB.carrier)
      (T' : ∀ i, CobordismGraph (S := DecoratedSurface.empty) (S' := S i) (N i).toBordismB)
      (F : ι → Figure C),
      (∀ i, ∀ x ∈ (𝓡∂ (2 + 1)).interior (N i).toBordismB.carrier,
        IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (j i) x ∧
        (N i).toBordismB.orientation.PreservesAt
          (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) (j i) x ∧
        j i x ∈ openRounded (g i) ∧ inv i (lensPlace (K i) t₂ E.margin (j i x)) = x) →
      (∀ i, ∀ p ∈ lensPlace (K i) t₂ E.margin '' openRounded (g i),
        inv i p ∈ (𝓡∂ (2 + 1)).interior (N i).toBordismB.carrier ∧
          lensPlace (K i) t₂ E.margin (j i (inv i p)) = p) →
      (∀ i, (N i).IsDiffeomorphic ⟨(N i).toBordismB, T' i, (N i).weight⟩) →
      (∀ i, (T' i).figure =
        Figure.image (𝓡∂ (2 + 1)) (inv i) (slabInterior t₂ E.margin (F i))) →
      (∀ i p, (∃ z ∈ (F i).1, z.1 = p) ∨ (∃ q ∈ (F i).2, ∃ x, q.1 x = p) →
        straightPoint p ∈ Zs ∧ (p ∈ lensPlace (K i) t₂ E.margin '' openRounded (g i) ∨
          ∃ x : RegionIndex (g i),
            straightPoint p = centroid (slots n) (rowTable n (regionTri (hL.le i) x)) ∧
              p.2.2 ∈ ({t₂, E.margin} : Set ℝ))) →
      ∀ (T₀ : CobordismGraph (S := (DecoratedSurface.empty : DecoratedSurface C))
          (S' := DecoratedSurface.empty) M) (m : ℤ),
      T₀.figure = figureWithin Dd.innerFigure (⋃ i, Φ i '' {y | y.1 ∈ openRounded (g i)})ᶜ ⊔
        ⨆ i, (N i).graph.figure.map (lensRead P κ (K i) ∘ j i) →
      ∀ Ed : (col : Fin P.m → TensorCat.SimpleClass C) → Diagram
          (Coordinates.seamBoundary (P.seamColour hh hB he Dd fun a => (col (ec.symm a)).out))
          (Coordinates.seamBoundary (P.seamColour hh hB he Dd fun a => (col (ec.symm a)).out)),
        (∀ col, (Ed col).figure =
          (spareStrands hL (Icc t₂ E.margin) (fun _ => D.T) ⊔ ⨆ i, F i).map (seamBox E t₂) ⊔
            slotLines (P.seamColour hh hB he Dd fun a => (col (ec.symm a)).out)) →
      ∃ hw : ∀ col : Fin P.m → TensorCat.SimpleClass C,
          (Coordinates.seamBoundary
              (P.seamColour hh hB he Dd fun a => (col (ec.symm a)).out)).colWord.map signedObj =
            (rowWord D.T fun i => (col (ec.symm (Component.mk w i))).out).map signedObj,
        closedValue Z.map Z.unit (⟨M, T₀, m⟩ :
            DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
              DecoratedSurface.empty) =
          anomalyFactor k θ D₀ m * (surgeryFactor k θ D₀
              (ReshetikhinTuraev.braidClosureValue.signature w) P.m *
            ∑ col : Fin P.m → TensorCat.SimpleClass C, (∏ j, ribbonScalarDim k θ (col j).out) *
              endScalar k (ribbonTrace θ
                (bookOp θ D.T (fun i => (col (ec.symm (Component.mk w i))).out)
                    (fun i => congrArg (fun a => (col (ec.symm a)).out)
                      (Component.mk_strandPerm w i))
                    (fun l => datumCoupon D ((bookFlips w)[l.1].positive) (u l)) ≫
                  (Boundary.evalObjIso _ ≪≫ signedIso signedObj (hw col)).inv ≫
                    (Ed col).presentedVal hθ.1.2 (Coordinates.seamBoundary_isCentred _)
                      (Coordinates.seamBoundary_isCentred _) ≫
                    (Boundary.evalObjIso _ ≪≫ signedIso signedObj (hw col)).hom))) := by
  classical
  have hc : range (fun i => centroid (slots n) (rowTable n i)) ⊆ straightDomain (slots n) := by
    rintro _ ⟨i, rfl⟩
    exact Cell.centroid_mem_straightDomain (Stages.isStage_rowTable n) i
  obtain ⟨s, slack, Ch, H⟩ := exists_isGraphInvariant_seamBook hθ hD₀ P hB D.T
    (fun l => datumCoupon D ((bookFlips w)[l.1].positive) (u l))
    (hZs.union (finite_range fun i => centroid (slots n) (rowTable n i)).isCompact)
    (union_subset hZd hc)
  refine ⟨s, slack, Ch, fun Cs hts hh e he τ rad hT hrad => ?_⟩
  intro Dd
  obtain ⟨ec, E, t₂, hec, ht₂, H⟩ := H Cs hts hh e he
  refine ⟨ec, E, t₂, hec, ht₂, ?_⟩
  intro ι _ g a δ hL K b κ ρ Φ hΦ c hcF hκc S N j inv T' F hj hinv hψ hT' hF T₀ m hT₀ Ed hEdf
  have hL₀ : 0 < E.margin - t₂ := sub_pos.2 ht₂.2
  have := hθ.1.1
  set col₀ : Fin P.m → TensorCat.SimpleClass C := fun _ => TensorCat.SimpleClass.unit k C
  have hends := fun i => ends_of_seamDiagram E ht₂.2 (X := D.T) (fun _ => rfl)
    (F := F i) (Ed col₀)
    (by
      rw [hEdf col₀]
      have h : F i ≤ spareStrands hL (Icc t₂ E.margin) (fun _ => D.T) ⊔ ⨆ i, F i :=
        (le_iSup F i).trans le_sup_right
      exact (show (F i).map (seamBox E t₂) ≤ (spareStrands hL (Icc t₂ E.margin) (fun _ => D.T) ⊔
          ⨆ i, F i).map (seamBox E t₂) from ⟨image_mono h.1, image_mono h.2⟩).trans le_sup_left)
    fun z hz hzt => by
      rcases (hF i z.1 (Or.inl ⟨z, hz, rfl⟩)).2 with ⟨y, hy, e'⟩ | ⟨x, h, -⟩
      · have h' := ((hΦ.isChart i).lensPlace_mem ht₂.2 hy).2
        rw [e'] at h'
        rcases hzt with h | h
        exacts [absurd h h'.1.ne', absurd h h'.2.ne]
      · exact ⟨_, h⟩
  -- the points of the figures of the slab
  have htime : ∀ i, ∀ p ∈ lensPlace (K i) t₂ E.margin '' openRounded (g i),
      p.2.2 ∈ Ioo t₂ E.margin := by
    rintro i _ ⟨y, hy, rfl⟩
    exact ((hΦ.isChart i).lensPlace_mem ht₂.2 hy).2
  have hin₁ : ∀ i, ∀ z ∈ (slabInterior t₂ E.margin (F i)).1,
      z.1 ∈ lensPlace (K i) t₂ E.margin '' openRounded (g i) := fun i z hz => by
    rcases (hF i z.1 (Or.inl ⟨z, hz.1, rfl⟩)).2 with h | ⟨x, -, h⟩
    · exact h
    · rcases h with h | h
      exacts [absurd h hz.2.1.ne', absurd h hz.2.2.ne]
  have hin₂ : ∀ i, ∀ q ∈ (F i).2, ∀ x,
      q.1 x ∈ lensPlace (K i) t₂ E.margin '' openRounded (g i) := fun i q hq x => by
    rcases (hF i _ (Or.inr ⟨q, hq, x, rfl⟩)).2 with h | ⟨_, -, h⟩
    · exact h
    · rcases h with h | h
      exacts [absurd h ((hends i).2 q hq x).1.ne', absurd h ((hends i).2 q hq x).2.ne]
  set Z' := Zs ∪ range fun i => centroid (slots n) (rowTable n i)
  have hbounds : ∀ i p, (∃ z ∈ (F i).1, z.1 = p) ∨ (∃ q ∈ (F i).2, ∃ x, q.1 x = p) →
      p.2.2 ∈ Icc t₂ E.margin ∧ straightPoint p ∈ Z' := fun i p hp => by
    obtain ⟨h₁, h₂⟩ := hF i p hp
    refine ⟨?_, Or.inl h₁⟩
    rcases h₂ with h | ⟨x, -, h | h⟩
    · exact Ioo_subset_Icc_self (htime i p h)
    · rw [show p.2.2 = t₂ from h]
      exact left_mem_Icc.2 ht₂.2.le
    · rw [show p.2.2 = E.margin from h]
      exact right_mem_Icc.2 ht₂.2.le
  -- the identifications of the fillings as one diffeomorphism
  choose ψ hψb hψf hψw using hψ
  set q : ∀ i, (N i).toBordismB.carrier → M.carrier := fun i => lensRead P κ (K i) ∘ j i
  have hq : ∀ i, ∀ x ∈ (𝓡∂ (2 + 1)).interior (N i).toBordismB.carrier,
      IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ (q i) x ∧
        (N i).toBordismB.orientation.PreservesAt M.orientation (q i) x := fun i x hx => by
    obtain ⟨h₁, h₂⟩ := (hΦ.lensRead_properties i).1 _ (hj i x hx).2.2.1
    exact ⟨(hj i x hx).1.comp (𝓡∂ (2 + 1)) M.carrier h₁, h₂.comp (hj i x hx).2.1
      (h₁.mdifferentiableAt (by simp)) ((hj i x hx).1.mdifferentiableAt (by simp))⟩
  have himage : ∀ i, q i '' (𝓡∂ (2 + 1)).interior (N i).toBordismB.carrier =
      Φ i '' {y | y.1 ∈ openRounded (g i)} := fun i => by
    rw [image_comp, ← (hΦ.lensRead_properties i).2.2]
    refine congrArg _ (Subset.antisymm (by rintro _ ⟨x, hx, rfl⟩; exact (hj i x hx).2.2.1)
      fun y hy => ⟨inv i (lensPlace (K i) t₂ E.margin y), (hinv i _ ⟨y, hy, rfl⟩).1, ?_⟩)
    exact (hΦ.isChart i).injOn_lensPlace ht₂.2 (hj i _ (hinv i _ ⟨y, hy, rfl⟩).1).2.2.1 hy
      (hinv i _ ⟨y, hy, rfl⟩).2
  obtain ⟨Θ₁, hΘ₁, hΘq, hΘid⟩ := exists_diffeomorph_fillings M (q := q) hq
    (fun i x hx x' hx' e' => by
      have := (hΦ.lensRead_properties i).2.1 (hj i x hx).2.2.1 (hj i x' hx').2.2.1 e'
      rw [← (hj i x hx).2.2.2, this, (hj i x' hx').2.2.2])
    (fun i i' hne => by
      show Disjoint _ _
      rw [himage, himage, disjoint_left]
      rintro _ ⟨y, hy, rfl⟩ ⟨y', -, e'⟩
      exact hne (hΦ.eq_of_apply_eq hy e'.symm))
    hψb
  -- the diffeomorphism of the slab
  have hZc : IsCompact Z' := hZs.union (finite_range _).isCompact
  obtain ⟨Θ₂, hΘ₂, hfig₂⟩ := hΦ.exists_diffeomorph_lensSlab hcF hκc hB E ht₂ hT hrad Dd F
    (K' := fun _ => (fun y : ℂ × ℝ => Cell.toSpace y.1 y.2) '' (Z' ×ˢ Icc t₂ E.margin))
    (fun i => ⟨(hZc.prod isCompact_Icc).image (by unfold Cell.toSpace; fun_prop),
      ⟨fun z hz => ⟨(straightPoint z.1, z.1.2.2),
          ⟨(hbounds i z.1 (Or.inl ⟨z, hz, rfl⟩)).2, (hbounds i z.1 (Or.inl ⟨z, hz, rfl⟩)).1⟩,
          rfl⟩,
        fun q hq x => ⟨(straightPoint (q.1 x), (q.1 x).2.2),
          ⟨(hbounds i _ (Or.inr ⟨q, hq, x, rfl⟩)).2, (hbounds i _ (Or.inr ⟨q, hq, x, rfl⟩)).1⟩,
          rfl⟩⟩,
      by
        rintro _ ⟨⟨z, t⟩, ⟨hz, ht⟩, rfl⟩
        exact ⟨(union_subset hZd hc) hz, ht⟩⟩)
    fun i z hz => by
      obtain ⟨h₁, -⟩ := hbounds i z.1 (Or.inl ⟨z, hz, rfl⟩)
      rcases h₁.1.eq_or_lt with h | h
      · exact Or.inr ((hends i).1 z hz (Or.inl h.symm))
      rcases h₁.2.eq_or_lt with h' | h'
      · exact Or.inr ((hends i).1 z hz (Or.inr h'))
      · exact Or.inl ⟨h, h'⟩
  set U := ⋃ i, Φ i '' {y | y.1 ∈ openRounded (g i)}
  set F₀ := spareStrands hL (Icc t₂ E.margin) (fun _ => D.T) ⊔ ⨆ i, F i
  set chart := bookChart P.quot (bookWord w) (bookSchedule w).time
  have hd : ∀ (f : M.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ M.carrier) x,
      MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) f x := fun f x =>
    f.contMDiff.mdifferentiableAt (by simp)
  have hmap : T₀.figure.map Θ₁ = figureWithin Dd.innerFigure Uᶜ ⊔
      ⨆ i, Figure.image (𝓡∂ (2 + 1)) (chart ∘ lensTimed κ t₂ E.margin)
        (slabInterior t₂ E.margin (F i)) := by
    rw [hT₀, BordismFigure.map_sup, bordismFigure_map_iSup]
    refine congrArg₂ (· ⊔ ·) ?_ (iSup_congr fun i => ?_)
    · refine (BordismFigure.map_congr (g := id) (fun z hz => hΘid z.1 ?_) fun w hw x => ?_).trans
        (BordismFigure.map_id_eq _)
      · rw [iUnion_congr himage]
        exact hz.2
      · refine (hΘid (w.1 x) ?_).self_of_nhds
        rw [iUnion_congr himage]
        exact hw.2 (mem_range_self x)
    obtain ⟨hN₁, hN₂⟩ := figure_mem_interior (N i).graph
    have hqd : ∀ x ∈ (𝓡∂ (2 + 1)).interior (N i).toBordismB.carrier,
        MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) (q i) x :=
      fun x hx => (hq i x hx).1.mdifferentiableAt (by simp)
    rw [BordismFigure.map_map_of_mem _ _ _ (fun z hz => hqd _ (hN₁ z hz)) fun z _ => hd Θ₁ _,
      BordismFigure.map_congr (g := q i ∘ ψ i) (fun z hz => ?_) fun w hw x =>
        hΘq i _ (hN₂ w hw x),
      ← BordismFigure.map_map_of_mem _ _ _
        (fun z _ => (ψ i).contMDiff.mdifferentiableAt (by simp)) fun z hz => hqd _
          ((mem_interior_iff_of_diffeomorph _ _).2 (hN₁ z hz)),
      hψf i, hT' i]
    · have hinvd : ∀ p ∈ lensPlace (K i) t₂ E.margin '' openRounded (g i),
          q i (inv i p) = chart (lensTimed κ t₂ E.margin p) := fun p hp => by
        obtain ⟨-, h⟩ := hinv i p hp
        conv_rhs => rw [← h]
        show chart _ = chart _
        refine congrArg chart (Prod.ext rfl (Prod.ext rfl ?_))
        show -(κ * (j i (inv i p)).2.2) = κ * √edge *
          (2 * (slabTime t₂ E.margin (j i (inv i p)).2.2 - t₂) / (E.margin - t₂) - 1)
        have hs : √edge ≠ 0 := (Real.sqrt_pos.2 Canon.HandlebodyProfile.edge_pos).ne'
        simp only [slabTime]
        field_simp
        ring
      obtain ⟨hO, hinvm⟩ := mdifferentiableAt_lensInverse (hΦ.isChart i) ht₂.2
        (fun x hx => ⟨(hj i x hx).1, (hj i x hx).2.2⟩) (hinv i)
      refine Eq.trans ?_ (DGGPR.Spanning.figureImage_congr (φ := q i ∘ inv i)
        (fun z hz => eventually_of_mem (hO.mem_nhds (hin₁ i z hz)) hinvd)
        fun w hw x => hinvd _ (hin₂ i w hw x))
      exact (Figure.image_comp (I := 𝓡∂ (2 + 1)) (I' := 𝓡∂ (2 + 1)) (inv i) (q i) _
        (fun z hz => hinvm _ (hin₁ i z hz))
        fun z hz => hqd _ (hinv i _ (hin₁ i z hz)).1).symm
    · filter_upwards [((𝓡∂ (2 + 1)).isOpen_interior (n := ∞) (by simp)).mem_nhds (hN₁ z hz)]
        with x hx using hΘq i x hx
  have hfig : (T₀.figure.map Θ₁).map Θ₂ = Figure.image (𝓡∂ (2 + 1)) chart
      (cutSlab t₂ E.margin (Cell.straightFigure (centres (bookWord w) ∘ (bookSchedule w).time)
        (rowTable n) (bookFlips w) Ch.straighten (fun m l => Dd.obj (m, l))
        (fun m => Arrow.mk (Dd.coupon m))
        (((bookLayering w).withHeights hh).colour fun x => Dd.obj x)) ⊔ F₀) := by
    rw [hmap]
    exact hfig₂
  -- the closed graph
  obtain ⟨Tc, hTc, -, -⟩ := SkeinStructure.IsGraphTQFT.closed_weightless Z.isGraphTQFT
    (⟨M, T₀, m⟩ : DecoratedCobordism DecoratedSurface.empty DecoratedSurface.empty) ‹_›
  have hTm : (Tc.mapDiffeomorph (Θ₁.trans Θ₂) (hΘ₁.diffeomorph_trans hΘ₂)).figure =
      T₀.figure.map (Θ₁.trans Θ₂) := by
    show BordismFigure.map (Θ₁.trans Θ₂) Tc.figure = _
    rw [hTc]
  obtain ⟨hw, hz⟩ := H F₀ (fun p hp => by
      simp only [F₀, spareStrands, Prod.fst_sup, Prod.snd_sup, Prod.fst_iSup, Prod.snd_iSup,
        Set.sup_eq_union, mem_union, mem_iUnion, iSup_eq_iUnion] at hp
      rcases hp with ⟨z, hz | ⟨i, hz⟩, rfl⟩ | ⟨z, hz | ⟨i, hz⟩, x, rfl⟩
      · obtain ⟨⟨l, hl⟩, s', hs', _, -, _, -, c', rfl⟩ := hz
        exact ⟨hs', Or.inr ⟨l, Complex.ext rfl rfl⟩⟩
      · exact hbounds i _ (Or.inl ⟨z, hz, rfl⟩)
      · obtain ⟨⟨l, hl⟩, hz⟩ := hz
        exact absurd hz (by simp [Cell.lane, curveFigureOn])
      · exact hbounds i _ (Or.inr ⟨z, hz, x, rfl⟩))
    (Tc.mapDiffeomorph _ (hΘ₁.diffeomorph_trans hΘ₂))
    (by
      rw [hTm, Diffeomorph.coe_trans,
        ← BordismFigure.map_map_of_mem _ _ _ (fun z _ => hd Θ₁ _) fun z _ => hd Θ₂ _]
      exact hfig)
    Ed hEdf
  exact ⟨hw, closedValue_eq_anomalyFactor_mul Z
    (⟨M, T₀, m⟩ : DecoratedCobordism DecoratedSurface.empty DecoratedSurface.empty) ‹_›
    (Θ₁.trans Θ₂) (hΘ₁.diffeomorph_trans hΘ₂) hTm hz⟩

end FieldTheoryResults.Orbifold

end
