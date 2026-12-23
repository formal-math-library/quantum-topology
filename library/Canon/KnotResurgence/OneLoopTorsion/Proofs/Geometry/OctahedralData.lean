/-
The gluings of an octahedral splitting in the standard ordering of each tetrahedron.
-/
import Canon.KnotResurgence.OneLoopTorsion.Proofs.Geometry.EdgeCycles
import Canon.KnotResurgence.OneLoopTorsion.Proofs.Geometry.OctahedralStrands

/-!
# Octahedral splittings, tetrahedron by tetrahedron

Each tetrahedron of a splitting has its vertices ordered as two ends of the diagonal and two
neighbours on the equator.  The tetrahedra of one octahedron follow each other round the diagonal
with one orientation, and crossing a side takes a pair of strands to the same pair in the same or
in the other layer, or to the pair that the link glues to it.

## Main results

* `SpineCalculus.exists_octahedralData`: a splitting gives such orderings.
* `SpineCalculus.OctahedralData.key_crossing`: the strands of an edge across a side.
* `SpineCalculus.OctahedralData.connected`: the tetrahedra of a splitting are connected.
-/

noncomputable section

open Finset TuraevViro FundamentalShadowLink

namespace SpineCalculus

open GluedTetrahedra

/-- The edge joining the images of the ends of an edge under a permutation of the vertices. -/
def permEdge (π : Equiv.Perm (Fin 4)) (q : TetEdge) : TetEdge :=
  ⟨q.1.map π.toEmbedding, by rw [card_map]; exact q.2⟩

/-- The edge moved by a composite. -/
theorem permEdge_mul (π τ : Equiv.Perm (Fin 4)) (q : TetEdge) :
    permEdge (π * τ) q = permEdge π (permEdge τ q) :=
  Subtype.ext (by simp only [permEdge, map_map]; rfl)

/-- The identity moves no edge. -/
theorem permEdge_one (q : TetEdge) : permEdge 1 q = q :=
  Subtype.ext (by simp only [permEdge]; exact map_refl)

/-- The inverse moves an edge back. -/
theorem permEdge_inv_permEdge (π : Equiv.Perm (Fin 4)) (q : TetEdge) :
    permEdge π⁻¹ (permEdge π q) = q := by
  rw [← permEdge_mul, inv_mul_cancel, permEdge_one]

/-- A vertex is on the moved edge exactly when it comes from the edge. -/
theorem mem_permEdge (π : Equiv.Perm (Fin 4)) (q : TetEdge) (m : Fin 4) :
    π m ∈ (permEdge π q).1 ↔ m ∈ q.1 :=
  mem_map' _

variable {g : ℕ} (D : FundamentalShadowLink g) {M : Type*} [TopologicalSpace M]
  (T : GluedTetrahedra M)

/-- The strand at the vertex `a` of a tetrahedron whose vertices are ordered by `π`. -/
def placedStrand (diag : Fin g × Bool → Fin 3) (x : (Fin g × Bool) × Fin 4)
    (π : Equiv.Perm (Fin 4)) (a : Fin 4) : Fin 6 :=
  row (diag x.1) x.2 (π.symm a)

/-- An ordering of each tetrahedron of an octahedral splitting by its strands. -/
structure OctahedralData (z : T.Tet → ℂ) where
  oriented : T.IsOrientedIdeal
  /-- The octahedron and the place round its diagonal. -/
  octa : T.Tet ≃ (Fin g × Bool) × Fin 4
  /-- The diagonals. -/
  diag : Fin g × Bool → Fin 3
  /-- The orderings. -/
  place : T.Tet → Equiv.Perm (Fin 4)
  shape : ∀ t, z t = rightAngleShape (leadingEdge (place t)).parameterIndex
  inner : ∀ t m, m ≠ 0 → m ≠ 1 →
    (octa (T.neighbourSide t (place t m)).1).1 = (octa t).1 ∧ ∀ b, b ≠ place t m →
      placedStrand diag (octa (T.neighbourSide t (place t m)).1)
        (place (T.neighbourSide t (place t m)).1) (T.gluingPerm t (place t m) b) =
      placedStrand diag (octa t) (place t) b
  corner : ∀ t m i, m = 0 ∨ m = 1 →
    (univ.erase m).image (row (diag (octa t).1) (octa t).2) = strandsAt i →
    (octa (T.neighbourSide t (place t m)).1).1 =
        ((D.partner ((octa t).1.1, i)).1, D.layerAcross ((octa t).1.1, i) (octa t).1.2) ∧
      ∀ b, b ≠ place t m → ∀ c, c ≠ i →
        placedStrand diag (octa t) (place t) b = strandBetween i c →
        placedStrand diag (octa (T.neighbourSide t (place t m)).1)
            (place (T.neighbourSide t (place t m)).1) (T.gluingPerm t (place t m) b) =
          strandBetween (D.partner ((octa t).1.1, i)).2 (D.gluing ((octa t).1.1, i) c)
  hexagon : ∀ t m, m = 0 ∨ m = 1 →
    (∀ i, (univ.erase m).image (row (diag (octa t).1) (octa t).2) ≠ strandsAt i) →
    (octa (T.neighbourSide t (place t m)).1).1 = ((octa t).1.1, !(octa t).1.2) ∧
      ∀ b, b ≠ place t m →
        placedStrand diag (octa (T.neighbourSide t (place t m)).1)
          (place (T.neighbourSide t (place t m)).1) (T.gluingPerm t (place t m) b) =
        placedStrand diag (octa t) (place t) b

/-- A splitting orders the vertices of each of its tetrahedra. -/
theorem exists_octahedralData {z : T.Tet → ℂ} (h : D.IsOctahedralSplitting T z) :
    Nonempty (OctahedralData D T z) := by
  classical
  obtain ⟨ho, octa, d, vert, h⟩ := h
  have hrow : ∀ t, ∀ m, ∃ a, vert t a = row (d (octa t).1) (octa t).2 m := by
    intro t m
    obtain ⟨-, himg, -⟩ := h t
    have : row (d (octa t).1) (octa t).2 m ∈ univ.image (vert t) := by
      rw [himg]
      fin_cases m <;> simp [row, diagonalEnd]
    obtain ⟨a, -, ha⟩ := mem_image.1 this
    exact ⟨a, ha⟩
  choose P hP using hrow
  have hPi : ∀ t, Function.Injective (P t) := fun t m m' e =>
    row_injective _ _ (by rw [← hP, ← hP, e])
  let place : T.Tet → Equiv.Perm (Fin 4) := fun t =>
    Equiv.ofBijective (P t) (Finite.injective_iff_bijective.1 (hPi t))
  have hv : ∀ t a, vert t a = placedStrand d (octa t) (place t) a := fun t a => by
    obtain ⟨m, rfl⟩ := (place t).surjective a
    rw [placedStrand, Equiv.symm_apply_apply]
    exact hP t m
  have hm : ∀ t m, vert t (place t m) = row (d (octa t).1) (octa t).2 m := hP
  have hside : ∀ t m, (univ.erase (place t m)).image (vert t) =
      (univ.erase m).image (row (d (octa t).1) (octa t).2) := fun t m => by
    rw [show univ.erase (place t m) = (univ.erase m).image (place t) by
      rw [image_erase (place t).injective, image_univ_equiv], image_image]
    exact image_congr fun x _ => hm t x
  have hends : ∀ t m, (m = 0 ∨ m = 1) ↔ (vert t (place t m) = diagonalEnd (d (octa t).1) ∨
      vert t (place t m) = diagonalEnd (d (octa t).1) + 3) := fun t m => by
    rw [hm, show diagonalEnd (d (octa t).1) = row (d (octa t).1) (octa t).2 0 from rfl,
      (row_injective _ _).eq_iff,
      show row (d (octa t).1) (octa t).2 0 + 3 = row (d (octa t).1) (octa t).2 1 from rfl,
      (row_injective _ _).eq_iff]
  refine ⟨⟨ho, octa, d, place, fun t => ?_, fun t m h0 h1 => ?_, fun t m i hm' hs => ?_,
    fun t m hm' hs => ?_⟩⟩
  · obtain ⟨-, -, hz, -⟩ := h t
    exact hz (place t 0) (place t 1) ((place t).injective.ne (by decide)) (hm t 0) (hm t 1)
  · obtain ⟨-, -, -, hg⟩ := h t
    have hn : ¬(m = 0 ∨ m = 1) := by tauto
    rw [hends, not_or] at hn
    obtain ⟨e, e'⟩ := (hg (place t m)).1 hn.1 hn.2
    exact ⟨e, fun b hb => by rw [← hv, ← hv]; exact e' b hb⟩
  · obtain ⟨-, -, -, hg⟩ := h t
    obtain ⟨e, e'⟩ := ((hg (place t m)).2 ((hends t m).1 hm')).1 i ((hside t m).trans hs)
    exact ⟨e, fun b hb c hc hbc => by
      rw [← hv] at hbc ⊢
      exact e' b hb c hc hbc⟩
  · obtain ⟨-, -, -, hg⟩ := h t
    obtain ⟨e, e'⟩ := ((hg (place t m)).2 ((hends t m).1 hm')).2 fun i => by
      rw [hside t m]
      exact hs i
    exact ⟨e, fun b hb => by rw [← hv, ← hv]; exact e' b hb⟩

variable {D T}

/-- The pair of strands glued to a pair through the end `e`. -/
def transferPair (D : FundamentalShadowLink g) (e : Fin g × Fin 4) (S : Finset (Fin 6)) :
    Finset (Fin 6) :=
  ((univ.erase e.2).filter fun c => strandBetween e.2 c ∈ S).image
    fun c => strandBetween (D.partner e).2 (D.gluing e c)

/-- A corner pair goes to a corner pair at the other end of the edge of the graph. -/
theorem isCornerPair_transferPair (D : FundamentalShadowLink g) (e : Fin g × Fin 4)
    {S : Finset (Fin 6)} (hS : IsCornerPair e.2 S) :
    IsCornerPair (D.partner e).2 (transferPair D e S) := by
  have hne : ∀ c, c ≠ e.2 → D.gluing e c ≠ (D.partner e).2 := fun c hc h =>
    hc ((D.gluing e).injective (h.trans (D.gluing_apply e).symm))
  refine ⟨?_, fun x hx => ?_⟩
  · rw [transferPair, card_image_of_injOn, ← hS.1, ← card_image_of_injOn (f := strandBetween e.2)]
    · refine congrArg card (Finset.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩)
      · obtain ⟨c, hc, rfl⟩ := mem_image.1 hx
        exact (mem_filter.1 hc).2
      · obtain ⟨c, hc, rfl⟩ := mem_image.1 (hS.2 hx)
        exact mem_image_of_mem _ (mem_filter.2 ⟨hc, hx⟩)
    · intro c hc c' hc' h
      exact strandBetween_injective _ _ _ (mem_erase.1 (mem_filter.1 hc).1).1
        (mem_erase.1 (mem_filter.1 hc').1).1 h
    · intro c hc c' hc' h
      exact (D.gluing e).injective (strandBetween_injective _ _ _
        (hne _ (mem_erase.1 (mem_filter.1 hc).1).1) (hne _ (mem_erase.1 (mem_filter.1 hc').1).1) h)
  · obtain ⟨c, hc, rfl⟩ := mem_image.1 hx
    exact mem_image_of_mem _ (mem_erase.2 ⟨hne _ (mem_erase.1 (mem_filter.1 hc).1).1, mem_univ _⟩)

/-- Transferring back returns the pair. -/
theorem transferPair_transferPair (D : FundamentalShadowLink g) (e : Fin g × Fin 4)
    {S : Finset (Fin 6)} (hS : IsCornerPair e.2 S) :
    transferPair D (D.partner e) (transferPair D e S) = S := by
  have hne : ∀ c, c ≠ e.2 → D.gluing e c ≠ (D.partner e).2 := fun c hc h =>
    hc ((D.gluing e).injective (h.trans (D.gluing_apply e).symm))
  have hback : ∀ c, strandBetween (D.partner (D.partner e)).2
      (D.gluing (D.partner e) (D.gluing e c)) = strandBetween e.2 c := fun c => by
    rw [D.partner_partner, D.gluing_partner, Equiv.Perm.coe_inv, Equiv.symm_apply_apply]
  refine Finset.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩
  · obtain ⟨c', hc', rfl⟩ := mem_image.1 hx
    obtain ⟨hc'1, hc'2⟩ := mem_filter.1 hc'
    obtain ⟨c, hc, he⟩ := mem_image.1 hc'2
    obtain ⟨hc1, hc2⟩ := mem_filter.1 hc
    have := strandBetween_injective _ _ _ (hne _ (mem_erase.1 hc1).1) (mem_erase.1 hc'1).1 he
    rw [← this, hback]
    exact hc2
  · obtain ⟨c, hc, rfl⟩ := mem_image.1 (hS.2 hx)
    rw [← hback c]
    exact mem_image_of_mem _ (mem_filter.2 ⟨mem_erase.2 ⟨hne _ (mem_erase.1 hc).1, mem_univ _⟩,
      mem_image_of_mem _ (mem_filter.2 ⟨hc, hx⟩)⟩)

namespace OctahedralData

variable {z : T.Tet → ℂ} (O : OctahedralData D T z)

/-- The strand at a vertex. -/
def strand (t : T.Tet) (a : Fin 4) : Fin 6 :=
  placedStrand O.diag (O.octa t) (O.place t) a

/-- The strands at the vertices of a tetrahedron differ. -/
theorem strand_injective (t : T.Tet) : Function.Injective (O.strand t) :=
  (row_injective _ _).comp (O.place t).symm.injective

/-- The strand at a place. -/
theorem strand_place (t : T.Tet) (m : Fin 4) :
    O.strand t (O.place t m) = row (O.diag (O.octa t).1) (O.octa t).2 m := by
  simp [strand, placedStrand]

/-- The octahedron and the strands of an edge of a tetrahedron. -/
def key (x : T.Tet × TetEdge) : (Fin g × Bool) × Finset (Fin 6) :=
  ((O.octa x.1).1, x.2.1.image (O.strand x.1))

/-- The strands of an edge given by places. -/
theorem key_permEdge (t : T.Tet) (q : TetEdge) :
    O.key (t, permEdge (O.place t) q) =
      ((O.octa t).1, q.1.image (row (O.diag (O.octa t).1) (O.octa t).2)) := by
  refine Prod.ext rfl ?_
  simp only [key, permEdge, map_eq_image, image_image]
  exact image_congr fun m _ => O.strand_place t m

/-- The next tetrahedron round the diagonal. -/
def succ (t : T.Tet) : T.Tet :=
  O.octa.symm ((O.octa t).1, (O.octa t).2 + 1)

/-- The place of the next tetrahedron. -/
theorem octa_succ (t : T.Tet) : O.octa (O.succ t) = ((O.octa t).1, (O.octa t).2 + 1) :=
  O.octa.apply_symm_apply _

/-- Across the side opposite the third place is the next tetrahedron, its order turned by one. -/
theorem neighbourSide_place_two (t : T.Tet) :
    (T.neighbourSide t (O.place t 2)).1 = O.succ t ∧
      O.place (O.succ t) =
        T.gluingPerm t (O.place t 2) * O.place t * Equiv.swap 2 3 := by
  set t' := (T.neighbourSide t (O.place t 2)).1 with ht'
  set τ := T.gluingPerm t (O.place t 2) with hτ
  obtain ⟨ho, hs⟩ := O.inner t 2 (by decide) (by decide)
  have hmap : ∀ m, m ≠ 2 → row (O.diag (O.octa t).1) (O.octa t').2
      ((O.place t').symm (τ (O.place t m))) = row (O.diag (O.octa t).1) (O.octa t).2 m := by
    intro m hm
    have := hs (O.place t m) ((O.place t).injective.ne hm)
    simp only [placedStrand, Equiv.symm_apply_apply, ← ht', ← hτ] at this
    rwa [ho] at this
  have hk : (O.octa t').2 = (O.octa t).2 + 1 := by
    refine (eq_or_eq_succ_of_mem _ _ _ _ (hmap 3 (by decide))).resolve_left fun hk => ?_
    have e : t' = t := O.octa.injective (Prod.ext ho hk)
    have h1 : ∀ m, m ≠ 2 → τ (O.place t m) = O.place t m := fun m hm => by
      have := row_injective _ _ ((congrArg (fun k => row (O.diag (O.octa t).1) k
        ((O.place t').symm (τ (O.place t m)))) hk.symm).trans (hmap m hm))
      rw [e, Equiv.symm_apply_eq] at this
      exact this
    have hone : τ = 1 := Equiv.ext fun a => by
      obtain ⟨m, rfl⟩ := (O.place t).surjective a
      by_cases hm : m = 2
      · subst hm
        obtain ⟨m', hm'⟩ := (O.place t).surjective (τ (O.place t 2))
        by_cases h2 : m' = 2
        · rw [← hm', h2]; rfl
        · rw [← h1 m' h2] at hm'
          exact absurd ((O.place t).injective (τ.injective hm')) h2
      · exact h1 m hm
    have := O.oriented.sign_gluingPerm t (O.place t 2)
    rw [← hτ, hone, Equiv.Perm.sign_one] at this
    exact absurd this (by decide)
  have e : t' = O.succ t := O.octa.injective
    ((show O.octa t' = ((O.octa t).1, (O.octa t).2 + 1) from Prod.ext ho hk).trans
        (O.octa_succ t).symm)
  refine ⟨e, ?_⟩
  rw [← e]
  obtain ⟨e0, e1, e2⟩ := row_succ (O.diag (O.octa t).1) (O.octa t).2
  rw [hk] at hmap
  have p : ∀ m m', m ≠ 2 → row (O.diag (O.octa t).1) ((O.octa t).2 + 1) m' =
      row (O.diag (O.octa t).1) (O.octa t).2 m → τ (O.place t m) = O.place t' m' := fun m m'
          hm h' =>
    (Equiv.symm_apply_eq _).1 (row_injective _ _ ((hmap m hm).trans h'.symm))
  have hq : ∀ r : Equiv.Perm (Fin 4), r 0 = 0 → r 1 = 1 → r 2 = 3 → r = Equiv.swap 2 3 := by
    decide +kernel
  have := hq ((τ * O.place t)⁻¹ * O.place t') ?_ ?_ ?_
  · rw [← this, mul_inv_cancel_left]
  all_goals rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq, Equiv.Perm.mul_apply]
  · exact (p 0 0 (by decide) e0).symm
  · exact (p 1 1 (by decide) e1).symm
  · exact (p 3 2 (by decide) e2).symm

/-- The tetrahedra of one octahedron have one orientation. -/
theorem sign_place (t : T.Tet) :
    Equiv.Perm.sign (O.place t) =
      Equiv.Perm.sign (O.place (O.octa.symm ((O.octa t).1, 0))) := by
  have hstep : ∀ o k, Equiv.Perm.sign (O.place (O.octa.symm (o, k + 1))) =
      Equiv.Perm.sign (O.place (O.octa.symm (o, k))) := fun o k => by
    have e := (O.neighbourSide_place_two (O.octa.symm (o, k))).2
    rw [succ, Equiv.apply_symm_apply] at e
    rw [e, Equiv.Perm.sign_mul, Equiv.Perm.sign_mul, O.oriented.sign_gluingPerm,
      Equiv.Perm.sign_swap (by decide), neg_one_mul, mul_neg, mul_one, neg_neg]
  obtain ⟨⟨o, k⟩, rfl⟩ := O.octa.symm.surjective t
  rw [Equiv.apply_symm_apply]
  fin_cases k
  · rfl
  · exact hstep o 0
  · exact (hstep o 1).trans (hstep o 0)
  · exact ((hstep o 2).trans (hstep o 1)).trans (hstep o 0)

/-- The edge across a side. -/
theorem edge_crossing (t : T.Tet) {a : Fin 4} {s : TetEdge} (ha : a ∉ s.1) :
    T.edge (T.neighbourSide t a).1 (permEdge (T.gluingPerm t a) s) = T.edge t s := by
  obtain ⟨s, hs⟩ := s
  obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.1 hs
  simp only [mem_insert, mem_singleton, not_or] at ha
  refine Eq.trans (congrArg _ (Subtype.ext ?_))
    (edge_gluingPerm T hxy (Ne.symm ha.1) (Ne.symm ha.2))
  simp [permEdge]

/-- The strands across a side are those of the images of the vertices. -/
theorem key_snd_neighbour (t : T.Tet) (a : Fin 4) (s : TetEdge) :
    (O.key ((T.neighbourSide t a).1, permEdge (T.gluingPerm t a) s)).2 =
      s.1.image fun b => O.strand (T.neighbourSide t a).1 (T.gluingPerm t a b) := by
  simp only [key, permEdge, map_eq_image, image_image]
  rfl

/-- The strands of an edge on a side are strands of that side. -/
theorem key_snd_subset (t : T.Tet) {m : Fin 4} {s : TetEdge} (ha : O.place t m ∉ s.1) :
    (O.key (t, s)).2 ⊆ (univ.erase m).image (row (O.diag (O.octa t).1) (O.octa t).2) := by
  intro x hx
  obtain ⟨b, hb, rfl⟩ := mem_image.1 hx
  refine mem_image.2 ⟨(O.place t).symm b, mem_erase.2 ⟨fun e => ha ?_, mem_univ _⟩, rfl⟩
  rwa [← (Equiv.symm_apply_eq _).1 e]

/-- Across a side through the diagonal the strands stay. -/
theorem key_inner (t : T.Tet) {m : Fin 4} (h0 : m ≠ 0) (h1 : m ≠ 1) {s : TetEdge}
    (ha : O.place t m ∉ s.1) :
    O.key ((T.neighbourSide t (O.place t m)).1, permEdge (T.gluingPerm t (O.place t m)) s) =
      O.key (t, s) := by
  obtain ⟨eo, es⟩ := O.inner t m h0 h1
  exact Prod.ext eo ((O.key_snd_neighbour t _ s).trans
    (image_congr fun b hb => es b fun e => ha (e ▸ hb)))

/-- Across a hexagon the strands go to the other layer. -/
theorem key_hexagon (t : T.Tet) {m : Fin 4} (hm : m = 0 ∨ m = 1)
    (hs : ∀ i, (univ.erase m).image (row (O.diag (O.octa t).1) (O.octa t).2) ≠ strandsAt i)
    {s : TetEdge} (ha : O.place t m ∉ s.1) :
    O.key ((T.neighbourSide t (O.place t m)).1, permEdge (T.gluingPerm t (O.place t m)) s) =
      (((O.octa t).1.1, !(O.octa t).1.2), (O.key (t, s)).2) := by
  obtain ⟨eo, es⟩ := O.hexagon t m hm hs
  exact Prod.ext eo ((O.key_snd_neighbour t _ s).trans
    (image_congr fun b hb => es b fun e => ha (e ▸ hb)))

/-- Across a truncation triangle the strands go to those glued to them. -/
theorem key_corner (t : T.Tet) {m i : Fin 4} (hm : m = 0 ∨ m = 1)
    (hi : (univ.erase m).image (row (O.diag (O.octa t).1) (O.octa t).2) = strandsAt i)
    {s : TetEdge} (ha : O.place t m ∉ s.1) :
    O.key ((T.neighbourSide t (O.place t m)).1, permEdge (T.gluingPerm t (O.place t m)) s) =
      (((D.partner ((O.octa t).1.1, i)).1, D.layerAcross ((O.octa t).1.1, i) (O.octa t).1.2),
        transferPair D ((O.octa t).1.1, i) (O.key (t, s)).2) := by
  obtain ⟨eo, es⟩ := O.corner t m i hm hi
  have hne : ∀ b ∈ s.1, b ≠ O.place t m := fun b hb e => ha (e ▸ hb)
  refine Prod.ext eo ((O.key_snd_neighbour t _ s).trans
    (Finset.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩))
  · obtain ⟨b, hb, rfl⟩ := mem_image.1 hx
    obtain ⟨c, hc, hbc⟩ := mem_image.1 (hi ▸ O.key_snd_subset t ha (mem_image_of_mem _ hb))
    refine mem_image.2 ⟨c, mem_filter.2 ⟨hc, ?_⟩,
      (es b (hne b hb) c (mem_erase.1 hc).1 hbc.symm).symm⟩
    exact hbc.symm ▸ mem_image_of_mem _ hb
  · obtain ⟨c, hc, rfl⟩ := mem_image.1 hx
    obtain ⟨hc, hcS⟩ := mem_filter.1 hc
    obtain ⟨b, hb, hbc⟩ := mem_image.1 hcS
    exact mem_image.2 ⟨b, hb, es b (hne b hb) c (mem_erase.1 hc).1 hbc⟩

/-- The pair of an edge on a truncation triangle or hexagon meets at a corner. -/
theorem exists_corner_key (t : T.Tet) {m : Fin 4} (hm : m = 0 ∨ m = 1) {s : TetEdge}
    (ha : O.place t m ∉ s.1) : ∃ i, IsCornerPair i (O.key (t, s)).2 := by
  refine exists_corner _ ((card_image_of_injective _ (O.strand_injective t)).trans s.2) ?_
  have hq : s = permEdge (O.place t) (permEdge (O.place t)⁻¹ s) := by
    rw [← permEdge_mul, mul_inv_cancel, permEdge_one]
  rw [hq, key_permEdge]
  refine (eq_diagonal_or _ _ _).resolve_left (diagonal_notMem _ _ _ m hm fun hm' => ha ?_)
  rw [hq]
  exact (mem_permEdge _ _ _).2 hm'

/-- The strands of an edge across a side: the same, those of the other layer on a hexagon, or the
glued ones on a truncation triangle. -/
theorem key_crossing (t : T.Tet) {a : Fin 4} {s : TetEdge} (ha : a ∉ s.1) :
    (∃ i, IsCornerPair i (O.key (t, s)).2 ∧
      O.key ((T.neighbourSide t a).1, permEdge (T.gluingPerm t a) s) =
        (((D.partner ((O.octa t).1.1, i)).1, D.layerAcross ((O.octa t).1.1, i) (O.octa t).1.2),
          transferPair D ((O.octa t).1.1, i) (O.key (t, s)).2)) ∨
    (∃ i, IsCornerPair i (O.key (t, s)).2 ∧
      O.key ((T.neighbourSide t a).1, permEdge (T.gluingPerm t a) s) =
        (((O.octa t).1.1, !(O.octa t).1.2), (O.key (t, s)).2)) ∨
    O.key ((T.neighbourSide t a).1, permEdge (T.gluingPerm t a) s) = O.key (t, s) := by
  obtain ⟨m, rfl⟩ := (O.place t).surjective a
  by_cases hm : m = 0 ∨ m = 1
  · by_cases hc : ∃ i, (univ.erase m).image (row (O.diag (O.octa t).1) (O.octa t).2) = strandsAt i
    · obtain ⟨i, hi⟩ := hc
      refine Or.inl ⟨i, ⟨(card_image_of_injective _ (O.strand_injective t)).trans s.2, ?_⟩,
        O.key_corner t hm hi ha⟩
      exact hi ▸ O.key_snd_subset t ha
    · push Not at hc
      obtain ⟨i, hi⟩ := O.exists_corner_key t hm ha
      exact Or.inr (Or.inl ⟨i, hi, O.key_hexagon t hm hc ha⟩)
  · simp only [not_or] at hm
    exact Or.inr (Or.inr (O.key_inner t hm.1 hm.2 ha))

/-- The tetrahedra of a splitting are connected across their sides. -/
theorem connected (O : OctahedralData D T z) (t t' : T.Tet) :
    Relation.EqvGen (fun t t' => ∃ a, (T.neighbourSide t a).1 = t') t t' := by
  set R := Relation.EqvGen (fun t t' : T.Tet => ∃ a, (T.neighbourSide t a).1 = t')
  have hR : Equivalence R := Relation.EqvGen.is_equivalence _
  have hsucc : ∀ o k, R (O.octa.symm (o, k)) (O.octa.symm (o, k + 1)) := fun o k =>
    .rel _ _ ⟨_, (O.neighbourSide_place_two _).1.trans (by rw [succ, Equiv.apply_symm_apply])⟩
  have hzero : ∀ t, R (O.octa.symm ((O.octa t).1, 0)) t := fun t => by
    obtain ⟨⟨o, k⟩, rfl⟩ := O.octa.symm.surjective t
    rw [Equiv.apply_symm_apply]
    fin_cases k
    exacts [hR.refl _, hsucc o 0, hR.trans (hsucc o 0) (hsucc o 1),
      hR.trans (hR.trans (hsucc o 0) (hsucc o 1)) (hsucc o 2)]
  have hcross : ∀ t a, R (O.octa.symm ((O.octa t).1, 0))
      (O.octa.symm ((O.octa (T.neighbourSide t a).1).1, 0)) := fun t a =>
    hR.trans (hzero t) (hR.trans (.rel _ _ ⟨a, rfl⟩) (hR.symm (hzero _)))
  have hflip : ∀ o : Fin g × Bool, R (O.octa.symm (o, 0)) (O.octa.symm ((o.1, !o.2), 0)) :=
      fun o => by
    obtain ⟨m, hm, hs⟩ := exists_faces.2 (O.diag o) 0
    have e := O.hexagon (O.octa.symm (o, 0)) m hm (by rwa [Equiv.apply_symm_apply])
    have := hcross (O.octa.symm (o, 0)) (O.place (O.octa.symm (o, 0)) m)
    rwa [e.1, Equiv.apply_symm_apply] at this
  have hlayer : ∀ v l l', R (O.octa.symm ((v, l), 0)) (O.octa.symm ((v, l'), 0)) := fun v l l' => by
    cases l <;> cases l'
    exacts [hR.refl _, hflip (v, false), hflip (v, true), hR.refl _]
  have hpart : ∀ v i, R (O.octa.symm ((v, false), 0))
      (O.octa.symm (((D.partner (v, i)).1, false), 0)) := fun v i => by
    obtain ⟨k, m, hm, hs⟩ := exists_faces.1 (O.diag (v, false)) i
    have e := O.corner (O.octa.symm ((v, false), k)) m i hm (by rwa [Equiv.apply_symm_apply])
    have := hcross (O.octa.symm ((v, false), k)) (O.place (O.octa.symm ((v, false), k)) m)
    rw [e.1, Equiv.apply_symm_apply] at this
    exact hR.trans this (hlayer _ _ _)
  have hblock : ∀ v w, R (O.octa.symm ((v, false), 0)) (O.octa.symm ((w, false), 0)) := fun
      v w => by
    induction D.connected v w with
    | refl => exact hR.refl _
    | tail _ h ih =>
      obtain ⟨i, rfl⟩ := h
      exact hR.trans ih (hpart _ i)
  exact hR.trans (hR.symm (hzero t)) (hR.trans (hlayer _ _ false)
    (hR.trans (hblock _ (O.octa t').1.1) (hR.trans (hlayer _ _ (O.octa t').1.2) (hzero t'))))

end OctahedralData

end SpineCalculus

end
