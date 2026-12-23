/-
Surfaces made of pieces with collars glued along circles of their boundaries.
-/
import Canon.DefectTQFT.RTDefect.Proofs.Topology.GluedCollar
import Canon.Lemmas.FieldTheoryResults.RTDefect.TransportedFace

/-!
# Unions of pieces along circles

A surface is covered by pieces with collars, which meet in circles of their boundaries, two at
each circle.  The collars over the other circles make up a collar of the surface, those over a
common circle an annulus around it.  A closed set which holds the lines at depth `1`, which
follows given sets beyond them and is connected across every such annulus has discs as faces when
the given sets have.

## Main definitions

* `FieldTheoryResults.RTDefect.PieceUnion`: the pieces.
* `FieldTheoryResults.RTDefect.PieceUnion.strip`, `FieldTheoryResults.RTDefect.PieceUnion.annulusMap`: the annuli.

## Main results

* `FieldTheoryResults.RTDefect.PieceUnion.exists_isCollar`: the collar.
* `FieldTheoryResults.RTDefect.PieceUnion.hasDiscFaces`: the faces.
-/

open Set Function Filter Topology DefectTQFT.FRS
open scoped Manifold ContDiff

noncomputable section

namespace FieldTheoryResults.RTDefect

/-- Pieces with collars which cover a surface and meet in circles of their boundaries. -/
structure PieceUnion (Y : Type) [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace 2) Y]
    {ι Λ : Type} (P : ι → Type) [∀ i, TopologicalSpace (P i)]
    [∀ i, ChartedSpace (EuclideanHalfSpace 2) (P i)] where
  /-- The depths. -/
  depth : ∀ i, P i → ℝ
  /-- The projections. -/
  proj : ∀ i, P i → P i
  /-- They form collars. -/
  isCollar : ∀ i, IsCollar (depth i) (proj i)
  /-- The maps into the surface. -/
  map : ∀ i, P i → Y
  /-- They are continuous. -/
  continuous_map : ∀ i, Continuous (map i)
  /-- The piece on each side of a common circle. -/
  own : Λ → Bool → ι
  /-- The common circle in it. -/
  rim : ∀ l s, Circle → P (own l s)
  /-- The circles are continuous. -/
  continuous_rim : ∀ l s, Continuous (rim l s)
  /-- Different points of the circles are different. -/
  injective_rim : Injective fun p : (Λ × Bool) × Circle =>
    (⟨own p.1.1 p.1.2, rim p.1.1 p.1.2 p.2⟩ : Σ i, P i)
  /-- Each is a whole circle of the boundary. -/
  range_rim : ∀ l s, range (rim l s) =
    connectedComponentIn ((𝓡∂ 2).boundary (P (own l s))) (rim l s 1)
  /-- The boundary off the common circles. -/
  kept : ∀ i, Set (P i)
  /-- It is closed. -/
  isClosed_kept : ∀ i, IsClosed (kept i)
  /-- It is the boundary off the common circles. -/
  mem_kept_iff : ∀ i x, x ∈ kept i ↔ x ∈ (𝓡∂ 2).boundary (P i) ∧
    ∀ l s z, (⟨own l s, rim l s z⟩ : Σ i, P i) ≠ ⟨i, x⟩
  /-- Off the common circles the maps are regular. -/
  isLocalDiffeomorphAt : ∀ i x, (∀ l s z, (⟨own l s, rim l s z⟩ : Σ i, P i) ≠ ⟨i, x⟩) →
    IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ (map i) x
  /-- The two sides of a circle agree. -/
  seam : ∀ l z, map _ (rim l false z) = map _ (rim l true z)
  /-- The circles are inside. -/
  seam_interior : ∀ l s z, map _ (rim l s z) ∈ (𝓡∂ 2).interior Y
  /-- Nothing else is identified. -/
  eq_cases : ∀ p q : Σ i, P i, map p.1 p.2 = map q.1 q.2 → p = q ∨
    ∃ l s z, p = ⟨own l s, rim l s z⟩ ∧ q = ⟨own l (!s), rim l (!s) z⟩
  /-- The pieces cover. -/
  cover : ∀ y, ∃ i x, map i x = y

namespace PieceUnion

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace 2) Y]
  {ι Λ : Type} {P : ι → Type} [∀ i, TopologicalSpace (P i)]
  [∀ i, ChartedSpace (EuclideanHalfSpace 2) (P i)] (U : PieceUnion (Λ := Λ) Y P)

/-- The collar over a common circle on one side. -/
def strip (l : Λ) (s : Bool) : Set (P (U.own l s)) :=
  collarOver (U.depth _) (U.proj _) (range (U.rim l s))

/-- A common circle is on the boundary. -/
theorem rim_mem_boundary (l : Λ) (s : Bool) (z : Circle) :
    U.rim l s z ∈ (𝓡∂ 2).boundary (P (U.own l s)) :=
  connectedComponentIn_subset _ _ ((U.range_rim l s).subset (mem_range_self z))

/-- A point of the collar is over a kept part or over one common circle. -/
theorem collar_cases (i : ι) {x : P i} (hx : U.depth i x ≤ 1) :
    x ∈ collarOver (U.depth i) (U.proj i) (U.kept i) ∨
      ∃ l s, ∃ x' ∈ U.strip l s, (⟨U.own l s, x'⟩ : Σ i, P i) = ⟨i, x⟩ := by
  by_cases h : ∀ l s z, (⟨U.own l s, U.rim l s z⟩ : Σ i, P i) ≠ ⟨i, U.proj i x⟩
  · exact Or.inl ⟨hx, (U.mem_kept_iff i _).2 ⟨((U.isCollar i).2.2.2.2.mapsTo hx).1, h⟩⟩
  · push Not at h
    obtain ⟨l, s, z, e⟩ := h
    obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 e
    exact Or.inr ⟨l, s, x, ⟨hx, z, eq_of_heq e⟩, rfl⟩

/-- A point over a kept part is over no common circle. -/
theorem notMem_strip {l : Λ} {s : Bool} {x : P (U.own l s)}
    (hx : x ∈ collarOver (U.depth _) (U.proj _) (U.kept (U.own l s))) : x ∉ U.strip l s :=
  fun ⟨_, z, e⟩ => ((U.mem_kept_iff _ _).1 hx.2).2 l s z (Sigma.ext rfl (heq_of_eq e))

/-- The common circles are the zeroes of the depth in their strips. -/
theorem rim_mem_strip (l : Λ) (s : Bool) (z : Circle) : U.rim l s z ∈ U.strip l s := by
  refine ⟨le_of_eq_of_le (((U.isCollar _).1.eq_zero_iff _).2 (U.rim_mem_boundary l s z))
    zero_le_one, z, ((U.isCollar _).2.2.1 _ (U.rim_mem_boundary l s z)).symm⟩

/-- A point over two common circles shows that they are one. -/
theorem strip_unique {l l' : Λ} {s s' : Bool} {x : P (U.own l s)} {x' : P (U.own l' s')}
    (hx : x ∈ U.strip l s) (hx' : x' ∈ U.strip l' s')
    (he : (⟨U.own l s, x⟩ : Σ i, P i) = ⟨U.own l' s', x'⟩) : l = l' ∧ s = s' := by
  obtain ⟨-, z, hz⟩ := hx
  obtain ⟨-, z', hz'⟩ := hx'
  have e : (⟨U.own l s, U.rim l s z⟩ : Σ i, P i) = ⟨U.own l' s', U.rim l' s' z'⟩ := by
    rw [hz, hz']
    exact congrArg (fun p : Σ i, P i => (⟨p.1, U.proj p.1 p.2⟩ : Σ i, P i)) he
  obtain ⟨e1, -⟩ := Prod.mk.inj (U.injective_rim (a₁ := ((l, s), z)) (a₂ := ((l', s'), z')) e)
  exact Prod.mk.inj e1

/-- A point which stays off the common circles is identified with no other. -/
theorem eq_of_map_eq {p q : Σ i, P i} (h : U.map p.1 p.2 = U.map q.1 q.2)
    (hp : ∀ l s z, (⟨U.own l s, U.rim l s z⟩ : Σ i, P i) ≠ p) : p = q :=
  (U.eq_cases p q h).resolve_right fun ⟨l, s, z, e, _⟩ => hp l s z e.symm

/-- A point of positive depth is on no common circle. -/
theorem ne_rim_of_depth {i : ι} {x : P i} (hx : U.depth i x ≠ 0) (l : Λ) (s : Bool) (z : Circle) :
    (⟨U.own l s, U.rim l s z⟩ : Σ i, P i) ≠ ⟨i, x⟩ := fun e => by
  obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 e
  exact hx (eq_of_heq e ▸ ((U.isCollar _).1.eq_zero_iff _).2 (U.rim_mem_boundary l s z))

/-- A point over a kept part is on no common circle. -/
theorem ne_rim_of_kept {i : ι} {x : P i}
    (hx : x ∈ collarOver (U.depth i) (U.proj i) (U.kept i)) (l : Λ) (s : Bool) (z : Circle) :
    (⟨U.own l s, U.rim l s z⟩ : Σ i, P i) ≠ ⟨i, x⟩ := fun e => by
  obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 e
  exact U.notMem_strip hx (eq_of_heq e ▸ U.rim_mem_strip l s z)

section

variable [T2Space Y] [CompactSpace Y] [∀ i, T2Space (P i)] [∀ i, CompactSpace (P i)]
  [Finite ι] [Finite Λ]

omit [T2Space Y] [CompactSpace Y] [Finite ι] [Finite Λ] in
/-- A strip is compact. -/
theorem isCompact_strip (l : Λ) (s : Bool) : IsCompact (U.strip l s) :=
  (isClosed_collarOver (U.isCollar _)
    (isCompact_range (U.continuous_rim l s)).isClosed).isCompact

variable [IsManifold (𝓡∂ 2) ∞ Y]

/-- **The collar of the union**: its zone comes from the collars over the kept parts. -/
theorem exists_isCollar :
    ∃ (D : Y → ℝ) (Pr : Y → Y), IsCollar D Pr ∧
      (∀ y, D y ≤ 1 ↔
        ∃ i, ∃ x ∈ collarOver (U.depth i) (U.proj i) (U.kept i), U.map i x = y) ∧
      ∀ i, ∀ x ∈ collarOver (U.depth i) (U.proj i) (U.kept i),
        D (U.map i x) = U.depth i x ∧ Pr (U.map i x) = U.map i (U.proj i x) := by
  refine exists_isCollar_glued U.depth U.proj U.isCollar U.map
    (fun i => ⋂ l, ⋂ s, {x | ∀ x' ∈ U.strip l s, (⟨U.own l s, x'⟩ : Σ i, P i) ≠ ⟨i, x⟩})
    (fun i => isOpen_iInter_of_finite fun l => isOpen_iInter_of_finite fun s => ?_)
    (fun i x hx => U.isLocalDiffeomorphAt i x fun l s z e => ?_) (fun p hp q _ e => ?_)
    U.kept U.isClosed_kept (fun i x hx => ((U.mem_kept_iff i x).1 hx).1)
    (fun i x => ⟨fun hx => ⟨?_, hx.1⟩, fun ⟨hx, hle⟩ => ?_⟩) fun y hy => ?_
  · have h : IsClosed ((fun x' => (⟨U.own l s, x'⟩ : Σ i, P i)) '' U.strip l s) :=
      ((U.isCompact_strip l s).image continuous_sigmaMk).isClosed
    convert h.isOpen_compl.preimage (continuous_sigmaMk (i := i)) using 1
    ext x
    exact ⟨fun hx ⟨x', hx', e⟩ => hx x' hx' e, fun hx x' hx' e => hx ⟨x', hx', e⟩⟩
  · exact mem_iInter₂.1 hx l s _ (U.rim_mem_strip l s z) e
  · exact U.eq_of_map_eq e fun l s z e' =>
      mem_iInter₂.1 hp l s _ (U.rim_mem_strip l s z) e'
  · refine mem_iInter₂.2 fun l s x' hx' e => ?_
    obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 e
    exact U.notMem_strip hx (eq_of_heq e ▸ hx')
  · exact (U.collar_cases i hle).resolve_right fun ⟨l, s, x', hx', e⟩ =>
      mem_iInter₂.1 hx l s x' hx' e
  · obtain ⟨i, x, rfl⟩ := U.cover y
    by_cases h : ∀ l s z, (⟨U.own l s, U.rim l s z⟩ : Σ i, P i) ≠ ⟨i, x⟩
    · exact mem_iUnion.2 ⟨i, mem_image_of_mem _ ((U.mem_kept_iff i x).2
        ⟨(U.isLocalDiffeomorphAt i x h).isBoundaryPoint_iff (by simp) |>.2 hy, h⟩)⟩
    · push Not at h
      obtain ⟨l, s, z, e⟩ := h
      obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 e
      exact (disjoint_left.1 (𝓡∂ 2).disjoint_interior_boundary
        (U.seam_interior l s z) (eq_of_heq e ▸ hy)).elim

/-- The point over a point of a common circle at a depth. -/
def lift (l : Λ) (s : Bool) (q : ℝ × Circle) : P (U.own l s) :=
  haveI : Nonempty (P (U.own l s)) := ⟨U.rim l s 1⟩
  Function.invFunOn (fun x => (U.proj _ x, U.depth _ x)) {x | U.depth _ x ≤ 1}
    (U.rim l s q.2, q.1)

omit [T2Space Y] [CompactSpace Y] [IsManifold (𝓡∂ 2) ∞ Y] [∀ i, T2Space (P i)]
  [∀ i, CompactSpace (P i)] [Finite ι] [Finite Λ] in
/-- A lift has its depth and lies over its point. -/
theorem lift_spec (l : Λ) (s : Bool) {q : ℝ × Circle} (hq : q.1 ∈ Icc (0 : ℝ) 1) :
    U.lift l s q ∈ U.strip l s ∧ U.depth _ (U.lift l s q) = q.1 ∧
      U.proj _ (U.lift l s q) = U.rim l s q.2 := by
  have : Nonempty (P (U.own l s)) := ⟨U.rim l s 1⟩
  have hmem := (U.isCollar (U.own l s)).2.2.2.2.surjOn
    (show (U.rim l s q.2, q.1) ∈ _ from ⟨U.rim_mem_boundary l s q.2, hq⟩)
  obtain ⟨h1, h2⟩ := Prod.mk.inj (Function.invFunOn_eq
    (f := fun x => (U.proj (U.own l s) x, U.depth (U.own l s) x)) hmem)
  exact ⟨⟨Function.invFunOn_mem hmem, q.2, h1.symm⟩, h2, h1⟩

omit [T2Space Y] [CompactSpace Y] [IsManifold (𝓡∂ 2) ∞ Y] [∀ i, T2Space (P i)]
  [∀ i, CompactSpace (P i)] [Finite ι] [Finite Λ] in
/-- Every point of a strip is a lift. -/
theorem exists_lift_eq {l : Λ} {s : Bool} {x : P (U.own l s)} (hx : x ∈ U.strip l s) :
    ∃ q, q.1 = U.depth _ x ∧ q.1 ∈ Icc (0 : ℝ) 1 ∧ U.lift l s q = x := by
  obtain ⟨hle, z, hz⟩ := hx
  have hq : U.depth _ x ∈ Icc (0 : ℝ) 1 := ⟨(U.isCollar _).1.nonneg x, hle⟩
  obtain ⟨h1, h2, h3⟩ := U.lift_spec l s (q := (U.depth _ x, z)) hq
  exact ⟨(U.depth _ x, z), rfl, hq, (U.isCollar _).2.2.2.2.injOn h1.1 hle
    (Prod.ext (h3.trans hz) h2)⟩

omit [T2Space Y] [CompactSpace Y] [IsManifold (𝓡∂ 2) ∞ Y] [Finite ι] [Finite Λ] in
/-- Lifts depend continuously on their points. -/
theorem continuousOn_lift (l : Λ) (s : Bool) :
    ContinuousOn (U.lift l s) (Icc (0 : ℝ) 1 ×ˢ univ) := by
  set B := Icc (0 : ℝ) 1 ×ˢ (univ : Set Circle)
  have hB : IsCompact B := isCompact_Icc.prod isCompact_univ
  have hz : ∀ z z', U.rim l s z = U.rim l s z' → z = z' := fun z z' e => congrArg Prod.snd
    (U.injective_rim (a₁ := ((l, s), z)) (a₂ := ((l, s), z')) (Sigma.ext rfl (heq_of_eq e)))
  refine continuousOn_iff_isClosed.2 fun F hF => ⟨(fun q => (U.rim l s q.2, q.1)) ⁻¹'
    ((fun x => (U.proj _ x, U.depth _ x)) '' (F ∩ U.strip l s)), ?_, ?_⟩
  · refine IsClosed.preimage (((U.continuous_rim l s).comp continuous_snd).prodMk continuous_fst)
      (((U.isCompact_strip l s).inter_left hF).image_of_continuousOn ?_).isClosed
    exact fun x hx => (((U.isCollar _).2.1 x hx.2.1).continuousAt.prodMk
      (U.isCollar _).1.contMDiff.continuous.continuousAt).continuousWithinAt
  · ext q
    constructor
    · rintro ⟨hq, hqB⟩
      obtain ⟨h1, h2, h3⟩ := U.lift_spec l s hqB.1
      exact ⟨⟨U.lift l s q, ⟨hq, h1⟩, Prod.ext h3 h2⟩, hqB⟩
    · rintro ⟨⟨x, ⟨hxF, hx⟩, e⟩, hqB⟩
      obtain ⟨e1, e2⟩ := Prod.mk.inj e
      obtain ⟨q', h1, hq', rfl⟩ := U.exists_lift_eq hx
      obtain ⟨-, h2, h3⟩ := U.lift_spec l s hq'
      obtain rfl : q' = q := Prod.ext (h2.symm.trans e2) (hz _ _ (h3.symm.trans e1))
      exact ⟨hxF, hqB⟩

/-- The annulus around a common circle: the strips of its two sides. -/
def annulusMap (l : Λ) (q : ℝ × Circle) : Y :=
  if q.1 ≤ 0 then U.map _ (U.lift l false (-q.1, q.2)) else U.map _ (U.lift l true q)

omit [T2Space Y] [CompactSpace Y] [IsManifold (𝓡∂ 2) ∞ Y] [∀ i, T2Space (P i)]
  [∀ i, CompactSpace (P i)] [Finite ι] [Finite Λ] in
/-- The two sides agree on the circle. -/
theorem map_lift_zero (l : Λ) (z : Circle) :
    U.map _ (U.lift l false (0, z)) = U.map _ (U.lift l true (0, z)) := by
  have h : ∀ s, U.lift l s (0, z) = U.rim l s z := fun s => by
    obtain ⟨h1, h2, h3⟩ := U.lift_spec l s (q := (0, z)) (left_mem_Icc.2 zero_le_one)
    exact (U.isCollar _).2.2.2.2.injOn h1.1 (U.rim_mem_strip l s z).1 (Prod.ext
      (h3.trans ((U.isCollar _).2.2.1 _ (U.rim_mem_boundary l s z)).symm)
      (h2.trans (((U.isCollar _).1.eq_zero_iff _).2 (U.rim_mem_boundary l s z)).symm))
  rw [h, h, U.seam]

omit [T2Space Y] [CompactSpace Y] [IsManifold (𝓡∂ 2) ∞ Y] [∀ i, T2Space (P i)]
  [∀ i, CompactSpace (P i)] [Finite ι] [Finite Λ] in
/-- Above the circle the annulus is the strip of the second side. -/
theorem annulusMap_of_nonneg (l : Λ) {q : ℝ × Circle} (h : 0 ≤ q.1) :
    U.annulusMap l q = U.map _ (U.lift l true q) := by
  obtain ⟨t, z⟩ := q
  rcases h.eq_or_lt with h | h
  · obtain rfl : t = 0 := h.symm
    simpa [annulusMap] using U.map_lift_zero l z
  · simp [annulusMap, not_le.2 h]

omit [T2Space Y] [CompactSpace Y] [IsManifold (𝓡∂ 2) ∞ Y] [∀ i, T2Space (P i)]
  [∀ i, CompactSpace (P i)] [Finite ι] [Finite Λ] in
/-- The annulus consists of the images of the strips. -/
theorem image_annulusMap (l : Λ) :
    U.annulusMap l '' (Icc (-1 : ℝ) 1 ×ˢ univ) = ⋃ s, U.map _ '' U.strip l s := by
  ext y
  constructor
  · rintro ⟨⟨t, z⟩, ⟨⟨h0, h1⟩, -⟩, rfl⟩
    rcases le_total t 0 with h | h
    · refine mem_iUnion.2 ⟨false, _, (U.lift_spec l false (q := (-t, z))
        ⟨neg_nonneg.2 h, by linarith⟩).1, ?_⟩
      simp [annulusMap, h]
    · exact mem_iUnion.2
        ⟨true, _, (U.lift_spec l true (q := (t, z)) ⟨h, h1⟩).1, (U.annulusMap_of_nonneg l h).symm⟩
  · intro hy
    obtain ⟨s, x, hx, rfl⟩ := mem_iUnion.1 hy
    obtain ⟨⟨t, z⟩, -, ⟨h0, h1⟩, rfl⟩ := U.exists_lift_eq hx
    cases s
    · exact ⟨(-t, z), ⟨⟨neg_le_neg h1, by linarith⟩, trivial⟩, by simp [annulusMap, h0]⟩
    · exact ⟨(t, z), ⟨⟨by linarith, h1⟩, trivial⟩, U.annulusMap_of_nonneg l h0⟩

omit [T2Space Y] [CompactSpace Y] [IsManifold (𝓡∂ 2) ∞ Y] [Finite ι] [Finite Λ] in
/-- The annulus is continuous. -/
theorem continuousOn_annulusMap (l : Λ) :
    ContinuousOn (U.annulusMap l) (Icc (-1 : ℝ) 1 ×ˢ univ) := by
  refine ContinuousOn.congr ?_ fun q hq => (rfl : U.annulusMap l q = _)
  refine ContinuousOn.if (fun q hq => ?_) ?_ ?_
  · obtain ⟨-, hf⟩ := hq
    have h0 : q.1 = 0 := frontier_le_subset_eq continuous_fst continuous_const hf
    obtain ⟨t, z⟩ := q
    obtain rfl : t = 0 := h0
    simpa using U.map_lift_zero l z
  · refine (U.continuous_map _).comp_continuousOn ((U.continuousOn_lift l false).comp
      (continuous_fst.neg.prodMk continuous_snd).continuousOn fun q hq => ⟨?_, trivial⟩)
    have h := closure_minimal (fun p hp => hp) (isClosed_le continuous_fst continuous_const) hq.2
    exact ⟨neg_nonneg.2 h, neg_le.1 hq.1.1.1⟩
  · refine (U.continuous_map _).comp_continuousOn ((U.continuousOn_lift l true).mono
      fun q hq => ⟨⟨?_, hq.1.1.2⟩, trivial⟩)
    exact closure_minimal (fun (p : ℝ × Circle) hp => le_of_lt (not_le.1 hp))
      (isClosed_le continuous_const continuous_fst) hq.2

omit [T2Space Y] [CompactSpace Y] [IsManifold (𝓡∂ 2) ∞ Y] [∀ i, T2Space (P i)]
  [∀ i, CompactSpace (P i)] [Finite ι] [Finite Λ] in
/-- The annulus is embedded. -/
theorem injOn_annulusMap (l : Λ) : InjOn (U.annulusMap l) (Icc (-1 : ℝ) 1 ×ˢ univ) := by
  have key : ∀ s s' (q q' : ℝ × Circle), q.1 ∈ Icc (0 : ℝ) 1 → q'.1 ∈ Icc (0 : ℝ) 1 →
      U.map _ (U.lift l s q) = U.map _ (U.lift l s' q') →
      (s = s' ∨ q.1 = 0) ∧ q = q' := by
    intro s s' q q' hq hq' h
    obtain ⟨h1, h2, h3⟩ := U.lift_spec l s hq
    obtain ⟨h1', h2', h3'⟩ := U.lift_spec l s' hq'
    rcases U.eq_cases ⟨_, U.lift l s q⟩ ⟨_, U.lift l s' q'⟩ h with e | ⟨m, r, z, e, e'⟩
    · obtain ⟨-, rfl⟩ := U.strip_unique h1 h1' e
      have e' := eq_of_heq (Sigma.mk.inj_iff.1 e).2
      have h4 := U.injective_rim (a₁ := ((l, s), q.2)) (a₂ := ((l, s), q'.2))
        (Sigma.ext rfl (heq_of_eq (h3.symm.trans ((congrArg _ e').trans h3'))))
      exact ⟨Or.inl rfl, Prod.ext (h2.symm.trans ((congrArg _ e').trans h2'))
        (congrArg (fun p : (Λ × Bool) × Circle => p.2) h4)⟩
    · have hz := congrArg (fun p : Σ i, P i => U.depth p.1 p.2) e
      have hz' := congrArg (fun p : Σ i, P i => U.depth p.1 p.2) e'
      simp only [h2, h2', ((U.isCollar _).1.eq_zero_iff _).2 (U.rim_mem_boundary _ _ _)] at hz hz'
      have hp := congrArg (fun p : Σ i, P i => (⟨p.1, U.proj p.1 p.2⟩ : Σ i, P i)) e
      have hp' := congrArg (fun p : Σ i, P i => (⟨p.1, U.proj p.1 p.2⟩ : Σ i, P i)) e'
      simp only [h3, h3', (U.isCollar _).2.2.1 _ (U.rim_mem_boundary _ _ _)] at hp hp'
      have e1 := U.injective_rim (a₁ := ((l, s), q.2)) (a₂ := ((m, r), z)) hp
      have e2 := U.injective_rim (a₁ := ((l, s'), q'.2)) (a₂ := ((m, !r), z)) hp'
      exact ⟨Or.inr hz, Prod.ext (hz.trans hz'.symm)
        ((congrArg Prod.snd e1).trans (congrArg Prod.snd e2).symm)⟩
  rintro ⟨t, z⟩ ⟨⟨h0, h1⟩, -⟩ ⟨t', z'⟩ ⟨⟨h0', h1'⟩, -⟩ h
  rcases le_total t 0 with ht | ht <;> rcases le_total t' 0 with ht' | ht'
  · simp only [annulusMap, if_pos ht, if_pos ht'] at h
    obtain ⟨-, e⟩ := key false false (-t, z) (-t', z') ⟨neg_nonneg.2 ht, by linarith⟩
      ⟨neg_nonneg.2 ht', by linarith⟩ h
    simpa using e
  · rw [U.annulusMap_of_nonneg l (show (0 : ℝ) ≤ (t', z').1 from ht')] at h
    simp only [annulusMap, if_pos ht] at h
    obtain ⟨hs, e⟩ := key false true (-t, z) (t', z') ⟨neg_nonneg.2 ht, by linarith⟩ ⟨ht', h1'⟩ h
    simp only [Bool.false_eq_true, false_or, neg_eq_zero] at hs
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    exact Prod.ext (show t = t' by linarith) e2
  · rw [U.annulusMap_of_nonneg l (show (0 : ℝ) ≤ (t, z).1 from ht)] at h
    simp only [annulusMap, if_pos ht'] at h
    obtain ⟨hs, e⟩ := key true false (t, z) (-t', z') ⟨ht, h1⟩ ⟨neg_nonneg.2 ht', by linarith⟩ h
    simp only [Bool.true_eq_false, false_or] at hs
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    exact Prod.ext (show t = t' by linarith) e2
  · rw [U.annulusMap_of_nonneg l (show (0 : ℝ) ≤ (t, z).1 from ht),
      U.annulusMap_of_nonneg l (show (0 : ℝ) ≤ (t', z').1 from ht')] at h
    exact (key true true (t, z) (t', z') ⟨ht, h1⟩ ⟨ht', h1'⟩ h).2

omit [CompactSpace Y] [IsManifold (𝓡∂ 2) ∞ Y] in
/-- **The open annulus is open.** -/
theorem isOpen_annulus (l : Λ) :
    IsOpen (U.annulusMap l '' (Ioo (-1 : ℝ) 1 ×ˢ univ)) := by
  let other : Set (Σ i, P i) := ⋃ m ∈ {m : Λ | m ≠ l}, ⋃ r,
    (fun x' => (⟨U.own m r, x'⟩ : Σ i, P i)) '' U.strip m r
  let outer : ∀ i, Set (P i) := fun i => {x | 1 ≤ U.depth i x} ∪
    collarOver (U.depth i) (U.proj i) (U.kept i) ∪ Sigma.mk i ⁻¹' other
  have hcl : ∀ i, IsClosed (outer i) := fun i =>
    ((isClosed_le continuous_const (U.isCollar i).1.contMDiff.continuous).union
      (isClosed_collarOver (U.isCollar i) (U.isClosed_kept i))).union
      ((((Set.toFinite _).isCompact_biUnion fun m _ => isCompact_iUnion fun r =>
        (U.isCompact_strip m r).image continuous_sigmaMk).isClosed).preimage continuous_sigmaMk)
  have hout : ∀ (s : Bool) (x' : P (U.own l s)), x' ∈ U.strip l s → U.depth _ x' < 1 →
      x' ∉ outer (U.own l s) := fun s x' hx' hd h => by
    rcases h with (h | h) | h
    · exact not_le.2 hd h
    · exact U.notMem_strip h hx'
    · obtain ⟨m, hm, h⟩ := mem_iUnion₂.1 h
      obtain ⟨r, x'', hx'', e⟩ := mem_iUnion.1 h
      exact hm (U.strip_unique hx'' hx' e).1
  rw [show U.annulusMap l '' (Ioo (-1 : ℝ) 1 ×ˢ univ) = (⋃ i, U.map i '' outer i)ᶜ from ?_]
  · exact (isClosed_iUnion_of_finite fun i =>
      ((hcl i).isCompact.image (U.continuous_map i)).isClosed).isOpen_compl
  ext y
  constructor
  · rintro ⟨⟨t, z⟩, ⟨⟨h0, h1⟩, -⟩, rfl⟩ hy
    obtain ⟨i, x, hx, e⟩ := mem_iUnion.1 hy
    obtain ⟨s, q, hq, hq1, hqe⟩ : ∃ (s : Bool) (q : ℝ × Circle), q.1 ∈ Icc (0 : ℝ) 1 ∧
        q.1 < 1 ∧ U.annulusMap l (t, z) = U.map _ (U.lift l s q) := by
      rcases le_total t 0 with h | h
      · exact ⟨false, (-t, z), ⟨neg_nonneg.2 h, by linarith⟩, by linarith,
          by simp [annulusMap, h]⟩
      · exact ⟨true, (t, z), ⟨h, h1.le⟩, h1, U.annulusMap_of_nonneg l h⟩
    obtain ⟨g1, g2, g3⟩ := U.lift_spec l s hq
    rcases U.eq_cases ⟨_, U.lift l s q⟩ ⟨i, x⟩ (hqe.symm.trans e.symm) with
      e' | ⟨m, r, w, e', e''⟩
    · obtain ⟨rfl, e'⟩ := Sigma.mk.inj_iff.1 e'
      exact hout s _ g1 (g2.trans_lt hq1) (eq_of_heq e' ▸ hx)
    · obtain ⟨rfl, rfl⟩ := U.strip_unique g1 (U.rim_mem_strip m r w) e'
      obtain ⟨rfl, e''⟩ := Sigma.mk.inj_iff.1 e''
      refine hout (!s) _ (U.rim_mem_strip l (!s) w) ?_ (eq_of_heq e'' ▸ hx)
      rw [((U.isCollar _).1.eq_zero_iff _).2 (U.rim_mem_boundary l (!s) w)]
      exact one_pos
  · intro hy
    obtain ⟨i, x, rfl⟩ := U.cover y
    have hx : x ∉ outer i := fun h => hy (mem_iUnion.2 ⟨i, mem_image_of_mem _ h⟩)
    simp only [outer, mem_union, not_or] at hx
    have hd : U.depth i x < 1 := not_le.1 hx.1.1
    obtain ⟨m, s, x', hx', e⟩ := (U.collar_cases i hd.le).resolve_left hx.1.2
    obtain rfl : m = l := by
      by_contra hm
      exact hx.2 (mem_iUnion₂.2 ⟨m, hm, mem_iUnion.2 ⟨s, x', hx', e⟩⟩)
    obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 e
    obtain rfl := eq_of_heq e
    obtain ⟨⟨t, z⟩, h1, ⟨h2, -⟩, h3⟩ := U.exists_lift_eq hx'
    rw [← h3]
    have ht : t < 1 := h1.trans_lt hd
    cases s
    · exact ⟨(-t, z), ⟨⟨neg_lt_neg ht, by linarith⟩, trivial⟩, by simp [annulusMap, h2]⟩
    · exact ⟨(t, z), ⟨⟨by linarith, ht⟩, trivial⟩, U.annulusMap_of_nonneg m h2⟩

omit [T2Space Y] [CompactSpace Y] [IsManifold (𝓡∂ 2) ∞ Y] [∀ i, T2Space (P i)]
  [∀ i, CompactSpace (P i)] [Finite ι] [Finite Λ] in
/-- Off the common circles the images of open sets are open. -/
theorem isOpen_image (i : ι) {O : Set (P i)} (hO : IsOpen O)
    (h : ∀ x ∈ O, ∀ l s z, (⟨U.own l s, U.rim l s z⟩ : Σ i, P i) ≠ ⟨i, x⟩) :
    IsOpen (U.map i '' O) := isOpen_iff_mem_nhds.2 <| by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨Φ, hxΦ, hΦ⟩ := U.isLocalDiffeomorphAt i x (h x hx)
  refine mem_of_superset ((Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source
    (hO.inter Φ.open_source) inter_subset_right).mem_nhds ⟨x, ⟨hx, hxΦ⟩, (hΦ hxΦ).symm⟩) ?_
  rintro _ ⟨z, ⟨hzO, hzs⟩, rfl⟩
  exact ⟨z, hzO, hΦ hzs⟩

omit [CompactSpace Y] [IsManifold (𝓡∂ 2) ∞ Y] in
/-- **The faces of a union.**  The set holds the lines, follows the given sets beyond them and is
connected across every annulus; then its faces are discs when theirs are. -/
theorem hasDiscFaces {D : Y → ℝ}
    (hD : ∀ i, ∀ x ∈ collarOver (U.depth i) (U.proj i) (U.kept i), D (U.map i x) = U.depth i x)
    {T : Set Y} (hT : IsClosed T) {S : ∀ i, Set (P i)} (hS : ∀ i, IsClosed (S i))
    (hfaces : ∀ i, HasDiscFaces (U.depth i) (S i))
    (hline : ∀ i x, U.depth i x = 1 → x ∈ S i)
    (hTS : ∀ i x, 1 ≤ U.depth i x → (U.map i x ∈ T ↔ x ∈ S i))
    (hconn : ∀ l, IsPreconnected (T ∩ ⋃ s, U.map _ '' U.strip l s)) : HasDiscFaces D T := by
  intro y hy hyD
  obtain ⟨i, x, rfl⟩ := U.cover y
  rcases le_or_gt (U.depth i x) 1 with hd | hd
  · obtain ⟨l, s, x', hx', e⟩ := (U.collar_cases i hd).resolve_left fun h => by
      rw [hD i x h] at hyD
      exact not_lt.2 hd hyD
    obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 e
    obtain rfl := eq_of_heq e
    have hd' : U.depth _ x' < 1 :=
      hd.lt_of_ne fun h => hy ((hTS _ x' h.ge).2 (hline _ x' h))
    obtain ⟨⟨t, z⟩, h1, ⟨h2, -⟩, h3⟩ := U.exists_lift_eq hx'
    have ht : t < 1 := h1.trans_lt hd'
    obtain ⟨q, hq, hqe⟩ : ∃ q ∈ Ioo (-1 : ℝ) 1 ×ˢ (univ : Set Circle),
        U.annulusMap l q = U.map _ x' := by
      rw [← h3]
      cases s
      · exact ⟨(-t, z), ⟨⟨neg_lt_neg ht, by linarith⟩, trivial⟩, by simp [annulusMap, h2]⟩
      · exact ⟨(t, z), ⟨⟨by linarith, ht⟩, trivial⟩, U.annulusMap_of_nonneg l h2⟩
    rw [← hqe] at hy ⊢
    refine nonempty_homeomorph_bandFace (by norm_num) hT (U.continuousOn_annulusMap l)
      (U.injOn_annulusMap l) (U.isOpen_annulus l) (fun u w hu => ?_) ?_ hq hy
    · have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
      rcases hu with rfl | rfl
      · rw [show U.annulusMap l (-1, w) = U.map _ (U.lift l false (1, w)) by simp [annulusMap]]
        obtain ⟨-, g2, -⟩ := U.lift_spec l false (q := (1, w)) h1
        exact (hTS _ _ g2.ge).2 (hline _ _ g2)
      · rw [U.annulusMap_of_nonneg l (show (0 : ℝ) ≤ ((1 : ℝ), w).1 from zero_le_one)]
        obtain ⟨-, g2, -⟩ := U.lift_spec l true (q := (1, w)) h1
        exact (hTS _ _ g2.ge).2 (hline _ _ g2)
    · rw [U.image_annulusMap l]
      exact hconn l
  · have hxS : x ∉ S i := fun h => hy ((hTS i x hd.le).2 h)
    set K := connectedComponentIn (S i)ᶜ x
    set O := {x | 1 < U.depth i x}
    have hcont := (U.isCollar i).1.contMDiff.continuous
    have hKO : K ⊆ O := fun z hz => by
      by_contra hz'
      obtain ⟨w, hw, hw1⟩ := isPreconnected_connectedComponentIn.intermediate_value hz
        (mem_connectedComponentIn hxS) hcont.continuousOn ⟨not_lt.1 hz', hd.le⟩
      exact connectedComponentIn_subset _ _ hw (hline i w hw1)
    have hne : ∀ z ∈ O, ∀ l s w, (⟨U.own l s, U.rim l s w⟩ : Σ i, P i) ≠ ⟨i, z⟩ :=
      fun z hz => U.ne_rim_of_depth (zero_lt_one.trans hz).ne'
    have hcl : closure K ⊆ {z | 1 ≤ U.depth i z} :=
      closure_minimal (fun z hz => le_of_lt (show 1 < U.depth i z from hKO hz)) (isClosed_le continuous_const hcont)
    have : LocallyConnectedSpace (P i) :=
      ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) (P i)
    obtain ⟨h1⟩ := nonempty_homeomorph_face_image (φ := U.map i) (T := T) (hS i) hxS hKO
      (fun z hz z' hz' e => eq_of_heq (Sigma.mk.inj_iff.1
        (U.eq_of_map_eq (p := ⟨i, z⟩) (q := ⟨i, z'⟩) e (hne z hz))).2)
      (fun V hV hVo => U.isOpen_image i hVo fun z hz => hne z (hV hz))
      isClosed_closure.isCompact (U.continuous_map i).continuousOn
      (fun z hz h => connectedComponentIn_subset _ _ hz ((hTS i z (hKO hz).le).1 h))
      (fun z hz h => (hTS i z (hcl hz)).2 h)
    obtain ⟨h2⟩ := hfaces i x hxS hd
    exact ⟨h1.trans h2⟩

end

end PieceUnion

end FieldTheoryResults.RTDefect

end
