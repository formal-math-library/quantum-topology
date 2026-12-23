/-
Networks of spliced layouts drawn from a drawing of the old layout.
-/
import Canon.DefectTQFT.Proofs.FRS.Existence.Redrawing

/-!
# Networks of spliced layouts

A layout with field charts inside the part along which it is spliced, a family which draws it,
and field charts and drawn families at the new places give a network of the prescription on the
other sheet.  At the old places its ribbons are the images of the old family, so two splices of
one layout give networks which agree away from the new places.

## Main definitions

* `DefectTQFT.FRS.SheetPatch.extendChart`: charts at the carried insertions and given ones at the
  others.
* `DefectTQFT.FRS.Layout.Splice.NewDrawing`: charts and families at the new places.
* `DefectTQFT.FRS.Layout.Splice.splicedNetwork`: the network.

## Main results

* `DefectTQFT.FRS.Layout.Splice.isFRS_splicedNetwork`: it is one of the prescription, fitted to
  the manifolds adapted to the carried collar.
* `DefectTQFT.FRS.Layout.Splice.exists_newDrawing`: columns and twists give new drawings.
-/

open CategoryTheory MonoidalCategory MonObj Set Filter RibbonGraphB DGGPR
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [FrobeniusObj A] {X Y : WorldSheet k A}

namespace SheetPatch

variable (P : SheetPatch X Y)

/-- Charts at the bulk insertions of the second sheet: those of the first carried along, `Φ₁` at
the others. -/
def extendChart (Φ : X.Bulk → ℝ × ℝ → X.carrier) (Φ₁ : Y.Bulk → ℝ × ℝ → Y.carrier) :
    Y.Bulk → ℝ × ℝ → Y.carrier :=
  Function.extend P.bulk (fun p => P.toPart ∘ Φ p) Φ₁

theorem extendChart_bulk (Φ : X.Bulk → ℝ × ℝ → X.carrier) (Φ₁ : Y.Bulk → ℝ × ℝ → Y.carrier)
    (p : X.Bulk) : P.extendChart Φ Φ₁ (P.bulk p) = P.toPart ∘ Φ p :=
  P.bulk_injective.extend_apply _ _ p

theorem extendChart_of_notMem {Φ : X.Bulk → ℝ × ℝ → X.carrier} {Φ₁ : Y.Bulk → ℝ × ℝ → Y.carrier}
    {b : Y.Bulk} (hb : b ∉ range P.bulk) : P.extendChart Φ Φ₁ b = Φ₁ b :=
  Function.extend_apply' _ _ _ fun ⟨p, hp⟩ => hb ⟨p, hp⟩

end SheetPatch

variable [RightRigidCategory C]

omit [RightRigidCategory C] in
/-- A drawing depends on the charts only at the insertions with fields in the part. -/
theorem LocalPart.IsDrawn.congr_chart {n : ℕ} {pt : Fin n → X.carrier}
    {vec : Fin n → EuclideanSpace ℝ (Fin 2)} {out : Fin n → Bool} {col : Fin n → C}
    {L : LocalPart X n pt vec out col} {D : Double X} {Φ Φ' : X.Bulk → ℝ × ℝ → X.carrier}
    {O O' : X.Bulk → Set (ℝ × ℝ)} {f : L.Inner → ℝ → X.carrier × ℝ}
    {ν : L.Inner → ℝ → EuclideanSpace ℝ (Fin 2) × ℝ} (h : L.IsDrawn D Φ O f ν)
    (he : ∀ p d, L.kind d = .bulkField p → Φ' p = Φ p ∧ O' p = O p) :
    L.IsDrawn D Φ' O' f ν where
  field p d hd q hq := by
    rw [(he p d hd).1]
    exact h.field p d hd q hq
  column p above r hr := by
    obtain ⟨d, hd, -⟩ := id hr
    rw [(he p d hd).1, (he p d hd).2]
    exact h.column p above r hr
  planar := h.planar
  straight := h.straight
  twist := h.twist

namespace Layout.Splice

variable {c : BoundaryCollar X.carrier} {L : Layout c} {P : SheetPatch X Y}
  {c' : BoundaryCollar Y.carrier} (S : Splice L P c')

/-- Field charts at the insertions which are not carried, apart and off the part, and families
which draw the new pieces. -/
structure NewDrawing (D' : Double Y) where
  /-- The charts. -/
  chart : Y.Bulk → ℝ × ℝ → Y.carrier
  /-- Their domains. -/
  domain : Y.Bulk → Set (ℝ × ℝ)
  isFieldChart : ∀ b ∉ range P.bulk, IsFieldChart b (chart b) (domain b)
  apart : ∀ b ∉ range P.bulk, ∀ b' ∉ range P.bulk, b ≠ b' →
    Disjoint (chart b '' domain b) (chart b' '' domain b')
  outside : ∀ b ∉ range P.bulk, Disjoint (chart b '' domain b) P.toPart.target
  /-- The curves. -/
  curve : ∀ n, (S.piece n).part.Inner → ℝ → Y.carrier × ℝ
  /-- The framings. -/
  framing : ∀ n, (S.piece n).part.Inner → ℝ → EuclideanSpace ℝ (Fin 2) × ℝ
  drawn : ∀ n, (S.piece n).part.IsDrawn D' chart domain (curve n) (framing n)

omit [RightRigidCategory C] in
include S in
/-- A field of a new piece is not carried. -/
theorem notMem_range_bulk {n : S.NewSite} {b : Y.Bulk} {d}
    (h : (S.piece n).part.kind d = .bulkField b) : b ∉ range P.bulk := fun hb =>
  (S.bulk_iff b).1 hb n ((S.piece n).bulk_at b d (Or.inl h))

omit [RightRigidCategory C] in
/-- Columns and twists at the new pieces give new drawings. -/
theorem exists_newDrawing {D' : Double Y} {Φ₁ : Y.Bulk → ℝ × ℝ → Y.carrier}
    {O₁ : Y.Bulk → Set (ℝ × ℝ)} (hΦ : ∀ b ∉ range P.bulk, IsFieldChart b (Φ₁ b) (O₁ b))
    (hap : ∀ b ∉ range P.bulk, ∀ b' ∉ range P.bulk, b ≠ b' →
      Disjoint (Φ₁ b '' O₁ b) (Φ₁ b' '' O₁ b'))
    (hout : ∀ b ∉ range P.bulk, Disjoint (Φ₁ b '' O₁ b) P.toPart.target)
    (hcols : ∀ n, ∀ b ∈ S.marks n, (S.piece n).part.HasColumns D' b (Φ₁ b) (O₁ b))
    (htw : ∀ n, (S.piece n).part.HasTwists) :
    ∃ N : S.NewDrawing D', N.chart = Φ₁ ∧ N.domain = O₁ := by
  choose f ν h using fun n => (S.piece n).part.exists_isDrawn
    (fun b d hd => hcols n b ((S.piece n).bulk_at b d (Or.inl hd))) (htw n)
  exact ⟨⟨Φ₁, O₁, hΦ, hap, hout, f, ν, h⟩, rfl, rfl⟩

variable {D : Double X} {D' : Double Y} {Φ : X.Bulk → ℝ × ℝ → X.carrier}
  {O : X.Bulk → Set (ℝ × ℝ)} {f : ∀ i, (L.piece i).part.Inner → ℝ → X.carrier × ℝ}
  {ν : ∀ i, (L.piece i).part.Inner → ℝ → EuclideanSpace ℝ (Fin 2) × ℝ}
  (hP : P.Matches D D')
  (hΦd : ∀ p p', p ≠ p' → Disjoint (Φ p '' O p) (Φ p' '' O p'))
  (hΦ : ∀ p, IsFieldChart p (Φ p) (O p)) (hO : ∀ p, MapsTo (Φ p) (O p) P.toPart.source)
  (h : ∀ i ∉ S.dropped, (L.piece i).part.IsDrawn D Φ O (f i) (ν i)) (T : S.NewDrawing D')

omit [RightRigidCategory C] in
include hΦd hO in
/-- The charts at all insertions of the second sheet are apart. -/
theorem disjoint_extendChart (b b' : Y.Bulk) (hne : b ≠ b') :
    Disjoint (P.extendChart Φ T.chart b '' Function.extend P.bulk O T.domain b)
      (P.extendChart Φ T.chart b' '' Function.extend P.bulk O T.domain b') := by
  have himg : ∀ p, P.extendChart Φ T.chart (P.bulk p) ''
      Function.extend P.bulk O T.domain (P.bulk p) = P.toPart '' (Φ p '' O p) := fun p => by
    rw [P.extendChart_bulk, P.bulk_injective.extend_apply, image_comp]
  have hnew : ∀ {b}, b ∉ range P.bulk → P.extendChart Φ T.chart b ''
      Function.extend P.bulk O T.domain b = T.chart b '' T.domain b := fun {b} hb => by
    rw [P.extendChart_of_notMem hb, Function.extend_apply' _ _ _ fun ⟨p, hp⟩ => hb ⟨p, hp⟩]
  have htgt : ∀ p, P.toPart '' (Φ p '' O p) ⊆ P.toPart.target := fun p => by
    rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    exact P.toPart.map_source (hO p hq)
  by_cases hb : b ∈ range P.bulk <;> by_cases hb' : b' ∈ range P.bulk
  · obtain ⟨p, rfl⟩ := hb
    obtain ⟨p', rfl⟩ := hb'
    rw [himg, himg]
    refine disjoint_left.2 ?_
    rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩ ⟨_, ⟨q', hq', rfl⟩, e⟩
    exact disjoint_left.1 (hΦd p p' fun h => hne (congrArg _ h)) (mem_image_of_mem _ hq)
      ⟨q', hq', P.toPart.injOn (hO p' hq') (hO p hq) e⟩
  · obtain ⟨p, rfl⟩ := hb
    rw [himg, hnew hb']
    exact ((T.outside b' hb').mono_right (htgt p)).symm
  · obtain ⟨p', rfl⟩ := hb'
    rw [himg, hnew hb]
    exact (T.outside b hb).mono_right (htgt p')
  · rw [hnew hb, hnew hb']
    exact T.apart b hb b' hb' hne

include hP hΦ hO h in
/-- The old family and the new ones draw the spliced layout. -/
theorem isDrawn_extend (i : S.layout.Site) :
    (S.layout.piece i).part.IsDrawn D' (P.extendChart Φ T.chart)
      (Function.extend P.bulk O T.domain) (S.siteCurve f T.curve i)
      (S.siteFraming f ν T.framing i) :=
  S.isDrawn_site hP (fun p => ⟨hΦ p, hO p, P.extendChart_bulk Φ T.chart p,
      P.bulk_injective.extend_apply O T.domain p⟩) h
    (fun n => (T.drawn n).congr_chart fun _ _ hd =>
      ⟨P.extendChart_of_notMem (S.notMem_range_bulk hd),
        Function.extend_apply' _ _ _ fun ⟨p, hp⟩ => S.notMem_range_bulk hd ⟨p, hp⟩⟩) i

/-- **The network of a spliced layout** drawn by the old family and the new ones. -/
def splicedNetwork : Network Y :=
  S.layout.drawnNetwork (S.disjoint_extendChart hΦd hO T) (S.isDrawn_extend hP hΦ hO h T)

/-- At the old places the ribbons are the images of the old family. -/
theorem splicedNetwork_strand_old (i : {i // i ∉ S.dropped}) (ρ : (L.piece i.1).part.Inner) :
    (S.splicedNetwork hP hΦd hΦ hO h T).strand (S.layout.ribbon (.inl ⟨.inl i, ρ⟩)) =
      fun s => (P.toPart (f i.1 ρ s).1, (f i.1 ρ s).2) :=
  S.layout.drawnNetwork_strand_inl _ _ (.inl i) ρ

/-- Their framings are the images of the old ones. -/
theorem splicedNetwork_framing_old (i : {i // i ∉ S.dropped})
    (ρ : (L.piece i.1).part.Inner) :
    (S.splicedNetwork hP hΦd hΦ hO h T).framing (S.layout.ribbon (.inl ⟨.inl i, ρ⟩)) =
      fun s => (P.deriv (f i.1 ρ s).1 (ν i.1 ρ s).1, (ν i.1 ρ s).2) :=
  S.layout.drawnNetwork_framing_inl _ _ (.inl i) ρ

/-- **It is a network of the prescription in the carried collar, and fitted to the connecting
manifolds adapted to it.** -/
theorem isFRS_splicedNetwork :
    (S.splicedNetwork hP hΦd hΦ hO h T).IsFRS D' ∧
    ∀ (W : BordismB (DecoratedSurface.empty (C := C)).surface D'.surface.surface) e ρ δ,
      IsAdaptedTo D' W e c' ρ δ →
        IsFitted D' W e (S.splicedNetwork hP hΦd hΦ hO h T) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := S.layout.isFRS_drawnNetwork (S.disjoint_extendChart hΦd hO T)
    (S.isDrawn_extend hP hΦ hO h T) fun b => by
      by_cases hb : b ∈ range P.bulk
      · obtain ⟨p, rfl⟩ := hb
        rw [P.extendChart_bulk, P.bulk_injective.extend_apply]
        exact (hΦ p).carry P (hO p)
      · rw [P.extendChart_of_notMem hb,
          Function.extend_apply' _ _ _ fun ⟨p, hp⟩ => hb ⟨p, hp⟩]
        exact T.isFieldChart b hb
  exact ⟨h1, fun W e ρ δ hW => isFitted_of_isAdaptedTo hW h1 h2 h3 h4 h5⟩

end Layout.Splice

end DefectTQFT.FRS

end
