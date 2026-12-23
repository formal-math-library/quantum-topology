/-
Tests for the upper polyhedron of a link diagram and the number of its complex product discs.
-/
import Canon.Braid.ClosureDiagram
import Canon.Diagram.Montesinos
import Canon.Diagram.Reduced
import Canon.Diagram.UpperPolyhedron
import Canon.Diagram.Witnesses.Standard
import Canon.Lemmas.FurtherTheory.TwistReduced
import Canon.Lemmas.FurtherTheory.UpperPolyhedron.AdequateSphere
import Canon.Lemmas.FurtherTheory.UpperPolyhedron.BigonCount
import Canon.Lemmas.FurtherTheory.UpperPolyhedron.Spanning

/-!
# Tests for the upper polyhedron

First comes the shape of the polyhedron.  Then its product discs are counted: two shaded faces that
meet at `n` ideal vertices need `n - 1` disjoint discs, and white bigons give the simple ones.  The
upper polyhedron of a prime alternating diagram is the diagram itself, and it has no complex disc
when the diagram is twist reduced.  Other diagrams need non-prime arcs, or one or two complex discs.
-/

namespace FurtherTheory

namespace UpperPolyhedronTest

open CombinatorialMapB Diagram Equiv Equiv.Perm

local instance {D : Type*} [Fintype D] [DecidableEq D] (f : Perm D) :
    DecidableEq (Quotient (SameCycle.setoid f)) :=
  @Quotient.decidableEq _ _ (inferInstanceAs (DecidableRel f.SameCycle))

section Polyhedron

variable (P : PD)

/-- White and shaded faces alternate round every ideal vertex. -/
theorem isLeft_face_rot (x : UnderEnd P × Bool) :
    ((upperPolyhedron P).face ((upperPolyhedron P).rot x)).isLeft =
      !((upperPolyhedron P).face x).isLeft := by
  obtain ⟨e, _ | _⟩ := x <;> rfl

/-- An ideal edge lies between a white face and a shaded one. -/
theorem isLeft_face_flip (x : UnderEnd P × Bool) :
    ((upperPolyhedron P).face ((upperPolyhedron P).flip x)).isLeft =
      !((upperPolyhedron P).face x).isLeft := by
  obtain ⟨e, _ | _⟩ := x <;> rfl

/-- Four ideal edges end at every ideal vertex. -/
theorem minimalPeriod_rot (x : UnderEnd P × Bool) :
    Function.minimalPeriod (upperPolyhedron P).rot x = 4 := by
  set M := mapOfWalk (whiteFaceWalk P) _ (alongStrand_alongStrand P) (alongStrand_ne P)
  show Function.minimalPeriod (medialRot M) x = 2 ^ (1 + 1)
  refine Function.minimalPeriod_eq_prime_pow (fun h => ?_) ?_ <;> obtain ⟨e, _ | _⟩ := x
  · have h' : M.flip (M.rot (M.rot⁻¹ e)) = e := congrArg Prod.fst h
    rw [show M.rot (M.rot⁻¹ e) = e from M.rot.apply_symm_apply e] at h'
    exact M.flip_ne e h'
  · have h' : M.rot⁻¹ (M.flip (M.rot e)) = e := congrArg Prod.fst h
    exact M.flip_ne _ (inv_eq_iff_eq.1 h')
  all_goals simp [Function.IsPeriodicPt, Function.IsFixedPt, medialRot, M.flip_flip]

/-- The boundary of the polyhedron is a sphere, or several spheres. -/
theorem isGenusZero : IsGenusZero (upperPolyhedron P).rot (upperPolyhedron P).flip :=
  isGenusZero_upperPolyhedron P

/-- The ideal vertices are the strands of the link: the ideal edges of two undercrossing ends start
at one ideal vertex exactly when the ends belong to one strand. -/
theorem vert_eq_vert_iff (e f : UnderEnd P) :
    (upperPolyhedron P).vert (e, false) = (upperPolyhedron P).vert (f, false) ↔
      f = e ∨ f = alongStrand P e :=
  Quotient.eq.trans (sameCycle_iff_of_involutive (alongStrand_alongStrand P) e f)

/-- There are twice as many undercrossing ends as crossings. -/
theorem card_underEnd : Nat.card (UnderEnd P) = 2 * P.numCrossings :=
  FurtherTheory.card_underEnd

/-- There are as many ideal vertices as crossings. -/
theorem ncard_range_vert : (Set.range (upperPolyhedron P).vert).ncard = P.numCrossings := by
  have h := two_mul_numOrbits_involution _ (alongStrand_alongStrand P) (alongStrand_ne P)
  rw [numOrbits_singleton, ← Nat.card_eq_fintype_card, card_underEnd] at h
  rw [Set.range_eq_univ.2 (upperPolyhedron P).vert_surjective, Set.ncard_univ]
  exact Nat.eq_of_mul_eq_mul_left two_pos h

variable {P}

/-- The white faces are found by cutting the regions along non-prime arcs, whatever arcs are
taken. -/
theorem next_white {w : Perm (UnderEnd P)} (hw : IsWhiteFaceWalk P w) (e : UnderEnd P) :
    ((upperPolyhedron P).rot⁻¹ * (upperPolyhedron P).flip) (e, true) = (w⁻¹ e, true) := by
  obtain rfl := hw.eq
  have h : (alongStrand P * whiteFaceWalk P)⁻¹ * alongStrand P = (whiteFaceWalk P)⁻¹ := by
    rw [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
  exact congrArg (fun w : Perm (UnderEnd P) => (w e, true)) h

/-- The white faces have as many ideal edges as the walk round them has steps. -/
theorem ncard_whiteFace {w : Perm (UnderEnd P)} (hw : IsWhiteFaceWalk P w) {n : ℕ}
    (h : ∀ e, (Finset.univ.filter fun e' => w.SameCycle e' e).card = n) (F) :
    {x | (upperPolyhedron P).face x = .inl F}.ncard = n := by
  obtain rfl := hw.eq
  induction F using Quotient.ind with
  | _ e =>
  rw [← h e, ← Set.ncard_coe_finset]
  refine .trans (congrArg Set.ncard (Set.ext fun x => ?_))
    (Set.ncard_image_of_injective _ (Prod.mk_left_injective true))
  obtain ⟨e', _ | _⟩ := x
  · exact ⟨fun h => (Sum.inr_ne_inl h).elim, by simp⟩
  · exact .trans (b := (whiteFaceWalk P).SameCycle e' e)
      (Sum.inl_injective.eq_iff.trans Quotient.eq) (by simp)

/-- A shaded face has as many ideal edges as the walk round it has steps. -/
theorem exists_ncard_shadedFace {w : Perm (UnderEnd P)} (hw : IsWhiteFaceWalk P w)
    (e : UnderEnd P) : ∃ F, {x | (upperPolyhedron P).face x = .inr F}.ncard =
      (Finset.univ.filter fun e' => (alongStrand P * w).SameCycle e' e).card := by
  obtain rfl := hw.eq
  refine ⟨Quotient.mk _ e, ?_⟩
  rw [← Set.ncard_coe_finset]
  refine .trans (congrArg Set.ncard (Set.ext fun x => ?_))
    (Set.ncard_image_of_injective _ (Prod.mk_left_injective false))
  obtain ⟨e', _ | _⟩ := x
  · exact .trans (b := (alongStrand P * whiteFaceWalk P).SameCycle e' e)
      (Sum.inr_injective.eq_iff.trans Quotient.eq) (by simp)
  · exact ⟨fun h => (Sum.inl_ne_inr h).elim, by simp⟩

/-- In the sum of three trefoils a region of the diagram with six undercrossing ends is cut along a
non-prime arc. -/
theorem isWhiteFaceWalk_threeTrefoils : IsWhiteFaceWalk (Braid.closureDiagram (n := 4)
    [(0, false), (0, false), (0, false), (1, false), (1, false), (1, false), (2, false), (2, false),
      (2, false)]) (regionWalk _ * swap ⟨((0 : Fin 9), 1), rfl⟩ ⟨((8 : Fin 9), 3), rfl⟩) := by
  refine ⟨.single ⟨_, _, by decide, by decide +kernel, by decide +kernel, rfl⟩, ?_⟩
  rintro w' ⟨e, f, hne, hef, hc, -⟩
  revert e f
  decide +kernel

/-- **So all white faces of its upper polyhedron are triangles.** -/
theorem ncard_whiteFace_threeTrefoils (F) : {x | (upperPolyhedron (Braid.closureDiagram (n := 4)
    [(0, false), (0, false), (0, false), (1, false), (1, false), (1, false), (2, false), (2, false),
      (2, false)])).face x = .inl F}.ncard = 3 :=
  ncard_whiteFace isWhiteFaceWalk_threeTrefoils (by decide +kernel) F

/-- The non-prime arc joins two shaded triangles to a shaded hexagon. -/
theorem exists_ncard_shadedFace_threeTrefoils : ∃ F, {x | (upperPolyhedron (Braid.closureDiagram
    (n := 4) [(0, false), (0, false), (0, false), (1, false), (1, false), (1, false), (2, false),
      (2, false), (2, false)])).face x = .inr F}.ncard = 6 := by
  obtain ⟨F, hF⟩ := exists_ncard_shadedFace isWhiteFaceWalk_threeTrefoils ⟨((0 : Fin 9), 1), rfl⟩
  exact ⟨F, hF.trans (by decide +kernel)⟩

end Polyhedron

section Discs

open IdealPolyhedron MapSurface

variable {P : PD} {e : Drawing (upperPolyhedron P)}

/-- The ideal vertices on a disc. -/
def verticesOn (D : ProductDisc e) : Set (Quotient (SameCycle.setoid (alongStrand P))) :=
  {v | ∃ x, (upperPolyhedron P).vert x = v ∧ draw e (corner (upperPolyhedron P) x) ∈ D.1}

/-- The shaded faces at an ideal vertex. -/
def facesAt (v : Quotient (SameCycle.setoid (alongStrand P))) :
    Set (Quotient (SameCycle.setoid (alongStrand P * whiteFaceWalk P))) :=
  {F | ∃ x, (upperPolyhedron P).vert x = v ∧ (upperPolyhedron P).face x = .inr F}

theorem verticesOn_eq_iff {D : ProductDisc e} {u v} :
    verticesOn D = {u, v} ↔ Joins D.curve s(u, v) := by
  have h (w) : w ∈ verticesOn D ↔ vertex (upperPolyhedron P) w ∈ D.curve := by
    constructor
    · rintro ⟨x, rfl, h⟩
      rwa [vertex_vert]
    · intro h
      obtain ⟨x, rfl⟩ := (upperPolyhedron P).vert_surjective w
      exact ⟨x, rfl, by rwa [vertex_vert] at h⟩
  exact Set.ext_iff.trans (forall_congr' fun w => (iff_congr (h w) Sym2.mem_iff.symm))

/-- Every disc passes through two ideal vertices. -/
theorem exists_verticesOn_eq (D : ProductDisc e) : ∃ u v, u ≠ v ∧ verticesOn D = {u, v} := by
  obtain ⟨u, v, huv, h⟩ := D.isProductCurve.exists_ne_joins
  exact ⟨u, v, huv, verticesOn_eq_iff.2 h⟩

variable (P) in
/-- The map of which the upper polyhedron is the medial map. -/
noncomputable abbrev shadedMap := mapOfWalk (whiteFaceWalk P) (alongStrand P)
  (alongStrand_alongStrand P) (alongStrand_ne P)

theorem mem_facesAt_iff (d : UnderEnd P) {F} : F ∈ facesAt (P := P) ((shadedMap P).edge d) ↔
    F = (shadedMap P).vert d ∨ F = (shadedMap P).vert ((shadedMap P).flip d) := by
  refine exists_corner_iff.trans ⟨?_, ?_⟩
  · rintro ⟨x, hx, rfl⟩
    exact (((shadedMap P).edge_eq_iff _ _).1 hx.symm).imp (congrArg _) (congrArg _)
  · rintro (rfl | rfl)
    exacts [⟨d, rfl, rfl⟩, ⟨_, edge_flip d, rfl⟩]

variable (P) in
theorem isGenusZero_shadedMap : IsGenusZero (shadedMap P).rot (shadedMap P).flip :=
  isGenusZero_mapOfWalk _ _
    (isGenusZero_of_reflTransGen P (existsUnique_isWhiteFaceWalk P).choose_spec.1.1)

variable (hne : ∀ d, (upperPolyhedron P).face (d, false) ≠
  (upperPolyhedron P).face (alongStrand P d, false))
include hne

theorem vert_ne (d : UnderEnd P) :
    (shadedMap P).vert d ≠ (shadedMap P).vert ((shadedMap P).flip d) :=
  fun h => hne d (congrArg Sum.inr h)

theorem adj_iff {u v} : (discGraph (shadedMap P)).Adj u v ↔ u ≠ v ∧ facesAt u = facesAt v := by
  refine and_congr_right fun huv => ⟨?_, fun h => ?_⟩
  · rintro ⟨d, d', rfl, rfl, h, h', -⟩
    ext F
    rw [mem_facesAt_iff, mem_facesAt_iff, h, h']
  · obtain ⟨d, rfl⟩ := (shadedMap P).edge_surjective u
    obtain ⟨d', rfl⟩ := (shadedMap P).edge_surjective v
    have hd := vert_ne hne d
    have h₁ := (mem_facesAt_iff d').1 (h ▸ (mem_facesAt_iff d).2 (Or.inl rfl))
    have h₂ := (mem_facesAt_iff d').1 (h ▸ (mem_facesAt_iff d).2 (Or.inr rfl))
    rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
    · exact (hd (h₁.trans h₂.symm)).elim
    · exact ⟨d, d', rfl, rfl, h₁, h₂, hd⟩
    · exact ⟨d, _, rfl, edge_flip d', h₁, by rw [h₂, (shadedMap P).flip_flip], hd⟩
    · exact (hd (h₁.trans h₂.symm)).elim

/-- **Product discs** pass through two ideal vertices at which the same two shaded faces meet, and
there is a disc through any two such vertices. -/
theorem exists_productDisc_iff (e : Drawing (upperPolyhedron P)) {u v} :
    (∃ D : ProductDisc e, verticesOn D = {u, v}) ↔ u ≠ v ∧ facesAt u = facesAt v := by
  simp only [verticesOn_eq_iff, ← adj_iff hne]
  exact ⟨fun ⟨_, h⟩ => adj_of_joins (vert_ne hne) h, exists_joins_of_adj (vert_ne hne) e⟩

/-- **Discs are isotopic** exactly when they pass through the same ideal vertices. -/
theorem isIsotopicInto_iff (D D' : ProductDisc e) :
    Manifold3.IsIsotopicInto (draw e '' shadedPart (upperPolyhedron P)) D.1 D'.1 ↔
      verticesOn D = verticesOn D' := by
  obtain ⟨u, v, -, h⟩ := exists_verticesOn_eq D'
  rw [h, verticesOn_eq_iff]
  rw [verticesOn_eq_iff] at h
  exact ⟨fun h' => joins_of_isIsotopicInto D.isProductCurve D'.isProductCurve h' h,
    fun h' => isIsotopicInto_of_joins (vert_ne hne) D.2.1 D'.2.1 D.isProductCurve D'.isProductCurve
      h' h⟩

/-- **A parabolic compression** replaces a disc through the ideal vertices `u` and `v` by discs
through a third one at which the same two shaded faces meet. -/
theorem exists_compresses_iff (e : Drawing (upperPolyhedron P)) {u v w} :
    (∃ D D₁ D₂ : ProductDisc e, Compresses D D₁ D₂ ∧ verticesOn D = {u, v} ∧
      verticesOn D₁ = {u, w} ∧ verticesOn D₂ = {w, v}) ↔
        (u ≠ v ∧ u ≠ w ∧ w ≠ v) ∧ facesAt u = facesAt v ∧ facesAt u = facesAt w := by
  have h := @adj_iff P hne
  constructor
  · rintro ⟨D, D₁, D₂, -, h₀, h₁, h₂⟩
    have h₀ := h.1 (adj_of_joins (vert_ne hne) (verticesOn_eq_iff.1 h₀))
    have h₁ := h.1 (adj_of_joins (vert_ne hne) (verticesOn_eq_iff.1 h₁))
    have h₂ := h.1 (adj_of_joins (vert_ne hne) (verticesOn_eq_iff.1 h₂))
    exact ⟨⟨h₀.1, h₁.1, h₂.1⟩, h₀.2, h₁.2⟩
  · rintro ⟨⟨h₀, h₁, h₂⟩, h₀', h₁'⟩
    simp only [verticesOn_eq_iff]
    exact exists_compresses (vert_ne hne) e (h.2 ⟨h₀, h₀'⟩) (h.2 ⟨h₁, h₁'⟩)
      (h.2 ⟨h₂, h₁'.symm.trans h₀'⟩)

/-- **A disc is simple** exactly when its ideal vertices are the corners of a white bigon. -/
theorem isSimple_iff (D : ProductDisc e) : IsSimple D ↔
    ∃ W, {x | (upperPolyhedron P).face x = .inl W}.ncard = 2 ∧
      verticesOn D = (upperPolyhedron P).vert '' {x | (upperPolyhedron P).face x = .inl W} := by
  set φ := (shadedMap P).rot⁻¹ * (shadedMap P).flip
  have hrot (d) : (shadedMap P).edge ((shadedMap P).rot (φ d)) = (shadedMap P).edge d :=
    (congrArg _ ((shadedMap P).rot.apply_symm_apply _)).trans (edge_flip d)
  have hvert {d} (hd : φ (φ d) = d) : (upperPolyhedron P).vert ''
      {x | (upperPolyhedron P).face x = .inl ((shadedMap P).face d)} =
        {(shadedMap P).edge d, (shadedMap P).edge (φ d)} := by
    have hrot' : (shadedMap P).edge ((shadedMap P).rot d) = (shadedMap P).edge (φ d) := by
      have := hrot (φ d)
      rwa [hd] at this
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨x, _ | _⟩, hx, rfl⟩
      · exact (Sum.inr_ne_inl hx).elim
      · rcases eq_or_eq_of_face_eq hd (Sum.inl_injective hx) with rfl | rfl
        · exact Or.inr hrot'
        · exact Or.inl (hrot _)
    · rintro _ (rfl | rfl)
      · exact ⟨(φ d, true), congrArg Sum.inl (((shadedMap P).face_eq_iff _ _).2
          (sameCycle_apply_left.2 .rfl)), hrot d⟩
      · exact ⟨(d, true), rfl, hrot'⟩
  obtain ⟨u, v, huv, h⟩ := exists_verticesOn_eq D
  have h' := verticesOn_eq_iff.1 h
  refine (IdealPolyhedron.isSimple_iff (vert_ne hne) h').trans ⟨?_, ?_⟩
  · rintro ⟨-, d, rfl, rfl, hd⟩
    exact ⟨_, ncard_face_eq_two_iff.2 ⟨d, rfl, fun h => huv (congrArg _ h).symm, hd⟩,
      h.trans (hvert hd).symm⟩
  · rintro ⟨W, hW, hD⟩
    obtain ⟨d, rfl, -, hd⟩ := ncard_face_eq_two_iff.1 hW
    have hs := h'.unique (verticesOn_eq_iff.1 (hD.trans (hvert hd)))
    have hadj := adj_of_joins (vert_ne hne) h'
    rcases Sym2.eq_iff.1 hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [⟨hadj, d, rfl, rfl, hd⟩, SimpleGraph.Adj.symm ⟨hadj.symm, d, rfl, rfl, hd⟩]

/-- **The number does not depend on the drawing.** -/
theorem numComplexDiscs_eq_complexDiscNumber (e : Drawing (upperPolyhedron P)) :
    numComplexDiscs e = complexDiscNumber P := by
  have h := FurtherTheory.numComplexDiscs_eq (existsUnique_isWhiteFaceWalk P).choose_spec.1
    fun d h => vert_ne hne d (Quotient.sound h)
  have : Nonempty (Drawing (upperPolyhedron P)) := ⟨e⟩
  rw [complexDiscNumber, iInf_congr h, ciInf_const, h]

/-- **The simple discs and `‖E_c‖` complex ones**, up to isotopy, are disjoint and span, and none of
these complex discs compresses to the other discs. -/
theorem exists_spans_union (e : Drawing (upperPolyhedron P)) : ∃ Es Ec : Set (ProductDisc e),
    (Es ∪ Ec).Finite ∧ (∀ D ∈ Es, IsSimple D) ∧ (∀ D : ProductDisc e, IsSimple D → ∃ D' ∈ Es,
      Manifold3.IsIsotopicInto (draw e '' shadedPart (upperPolyhedron P)) D.1 D'.1) ∧
    (∀ D ∈ Ec, IsComplex D) ∧ (Es ∪ Ec).Pairwise AreDisjoint ∧ Spans (Es ∪ Ec) ∧
      (∀ D ∈ Ec, ¬CompressesInto ((Es ∪ Ec) \ {D}) D) ∧ Ec.ncard = complexDiscNumber P := by
  rw [← numComplexDiscs_eq_complexDiscNumber hne e]
  exact IdealPolyhedron.exists_spans_union (vert_ne hne) (isGenusZero_shadedMap P) e

/-- **All such families have `‖E_c‖` complex discs**, as the source claims. -/
theorem ncard_eq_complexDiscNumber {Es Ec : Set (ProductDisc e)} (hfin : (Es ∪ Ec).Finite)
    (hs : ∀ D ∈ Es, IsSimple D) (hs' : ∀ D : ProductDisc e, IsSimple D → ∃ D' ∈ Es,
      Manifold3.IsIsotopicInto (draw e '' shadedPart (upperPolyhedron P)) D.1 D'.1)
    (hc : ∀ D ∈ Ec, IsComplex D) (hE : (Es ∪ Ec).Pairwise AreDisjoint) (hspan : Spans (Es ∪ Ec))
    (hmin : ∀ D ∈ Ec, ¬CompressesInto ((Es ∪ Ec) \ {D}) D) : Ec.ncard = complexDiscNumber P := by
  rw [← numComplexDiscs_eq_complexDiscNumber hne e]
  exact ncard_eq_numComplexDiscs (vert_ne hne) (isGenusZero_shadedMap P) hfin hs hs' hc hE hspan
    hmin

/-- **Two shaded faces that meet at `n + 1` ideal vertices need exactly `n` disjoint discs.** -/
theorem isLeast_ncard (e : Drawing (upperPolyhedron P)) {F F'} (hF : F ≠ F') {n : ℕ}
    (hn : {v | ∀ G ∈ s(F, F'), G ∈ facesAt v}.ncard = n + 1) :
    IsLeast {k | ∃ E : Set (ProductDisc e), E.Finite ∧ E.Pairwise AreDisjoint ∧ Spans E ∧
      {D ∈ E | ∀ G ∈ s(F, F'), (draw e ⁻¹' D.1 ∩
        openFace (upperPolyhedron P) (.inr G)).Nonempty}.ncard = k} n :=
  IdealPolyhedron.isLeast_ncard (vert_ne hne) (isGenusZero_shadedMap P) e hF hn

/-- **Disjoint discs span** exactly when all product discs compress to them. -/
theorem spans_iff {E : Set (ProductDisc e)} (hf : E.Finite) (hE : E.Pairwise AreDisjoint) :
    Spans E ↔ ∀ D, CompressesInto E D :=
  spans_iff_forall_compressesInto (vert_ne hne) hf hE

/-- **No complex disc is needed exactly when there is none.** -/
theorem complexDiscNumber_eq_zero_iff (e : Drawing (upperPolyhedron P)) :
    complexDiscNumber P = 0 ↔ ∀ D : ProductDisc e, ¬IsComplex D := by
  rw [← numComplexDiscs_eq_complexDiscNumber hne e]
  exact numComplexDiscs_eq_zero_iff (vert_ne hne) (isGenusZero_shadedMap P) e

end Discs

section Adequate

open IdealPolyhedron

variable {P : PD}

/-- **Two different shaded faces meet at every ideal vertex** if the diagram is `A`-adequate. -/
theorem face_ne_of_isAAdequate (hA : P.IsAAdequate) (d : UnderEnd P) :
    (upperPolyhedron P).face (d, false) ≠ (upperPolyhedron P).face (alongStrand P d, false) :=
  fun h => not_sameCycle_alongStrand hA (existsUnique_isWhiteFaceWalk P).choose_spec.1 d
    (Quotient.exact (Sum.inr_injective h))

/-- **For the diagrams of the source no value is a default.**  The upper polyhedron of a connected
`A`-adequate diagram with a crossing can be drawn on the ball.  In every drawing finitely many
disjoint discs span, and `‖E_c‖` is the least number of complex ones. -/
theorem isLeast_complexDiscNumber (hc : P.IsConnected) (hA : P.IsAAdequate)
    (h₀ : P.numCrossings ≠ 0) : Nonempty (Drawing (upperPolyhedron P)) ∧
      ∀ e : Drawing (upperPolyhedron P), IsLeast {n | ∃ E : Set (ProductDisc e), E.Finite ∧
        E.Pairwise AreDisjoint ∧ Spans E ∧ {D ∈ E | IsComplex D}.ncard = n}
          (complexDiscNumber P) := by
  have hw := (existsUnique_isWhiteFaceWalk P).choose_spec.1
  have : Nonempty (UnderEnd P) := (Nat.card_pos_iff.1 (by rw [card_underEnd]; omega)).1
  refine ⟨nonempty_drawing hw (sup_alongStrand_eq_top hc hA hw), fun e => ?_⟩
  rw [← numComplexDiscs_eq_complexDiscNumber (face_ne_of_isAAdequate hA) e]
  obtain ⟨Es, Ec, hfin, -, -, -, hE, hs, -⟩ := exists_spans_union (face_ne_of_isAAdequate hA) e
  exact ⟨Nat.sInf_mem ⟨_, _, hfin, hE, hs, rfl⟩, fun n hn => Nat.sInf_le hn⟩

end Adequate

section Counting

variable {P : PD} {w : Perm (UnderEnd P)}

/-- All ideal edges of the upper polyhedron can be reached from one of them in `n` steps. -/
abbrev IsConnectedIn (w : Perm (UnderEnd P)) (n : ℕ) : Prop :=
  ∃ a, ∀ d, d ∈ (fun s : Finset (UnderEnd P) => s ∪ s.image w ∪ s.image (alongStrand P))^[n] {a}

theorem sup_eq_top {n : ℕ} (h : IsConnectedIn w n) :
    SameCycle.setoid w ⊔ SameCycle.setoid (alongStrand P) = ⊤ := by
  obtain ⟨a, h⟩ := h
  set r := SameCycle.setoid w ⊔ SameCycle.setoid (alongStrand P)
  have key (n : ℕ) : ∀ d ∈ (fun s : Finset (UnderEnd P) =>
      s ∪ s.image w ∪ s.image (alongStrand P))^[n] {a}, r a d := by
    induction n with
    | zero => exact fun d hd => Finset.mem_singleton.1 hd ▸ r.refl' a
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      intro d hd
      rcases Finset.mem_union.1 hd with hd | hd
      · rcases Finset.mem_union.1 hd with hd | hd
        · exact ih d hd
        · obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hd
          exact r.trans' (ih e he) ((le_sup_left : SameCycle.setoid w ≤ r)
            (sameCycle_apply_right.2 .rfl))
      · obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hd
        exact r.trans' (ih e he) ((le_sup_right : SameCycle.setoid (alongStrand P) ≤ r)
          (sameCycle_apply_right.2 .rfl))
  exact top_unique fun d e _ => r.trans' (r.symm' (key n d (h d))) (key n e (h e))

/-- Then the upper polyhedron can be drawn on the ball. -/
theorem exists_drawing (hw : IsWhiteFaceWalk P w) {n : ℕ} (h : IsConnectedIn w n) :
    Nonempty (IdealPolyhedron.Drawing (upperPolyhedron P)) :=
  have : Nonempty (UnderEnd P) := let ⟨a, _⟩ := h; ⟨a⟩
  nonempty_drawing hw (sup_eq_top h)

/-- The next end after a white bigon, if there is one: the end of the strand at the other corner of
the bigon. -/
def pastBigon (w : Perm (UnderEnd P)) (e : UnderEnd P) : UnderEnd P :=
  if w (w e) = e then alongStrand P (w e) else e

/-- **The complex discs counted.**  Shaded faces that meet at `n` ideal vertices need `n - 1` discs,
and the simple ones are as many as the white bigons, if no chain of white bigons closes up. -/
theorem complexDiscNumber_add (hw : IsWhiteFaceWalk P w) {m : ℕ} (hc : IsConnectedIn w m)
    (hne : ∀ e, ¬(alongStrand P * w).SameCycle e (alongStrand P e)) (n : ℕ)
    (hend : ∀ e, ∃ k : Fin n, w (w ((pastBigon w)^[k] e)) ≠ (pastBigon w)^[k] e) {b : ℕ}
    (hb : (Finset.univ.filter fun e => w e ≠ e ∧ w (w e) = e).card = 2 * b) :
    complexDiscNumber P + b + (Finset.univ.image fun e =>
      s(Quotient.mk (SameCycle.setoid (alongStrand P * w)) e,
        Quotient.mk _ (alongStrand P e))).card = P.numCrossings := by
  set r := SameCycle.setoid (alongStrand P) ⊔ SameCycle.setoid (bigonSwap w) with hr
  have hpast (k : ℕ) (e : UnderEnd P) : r e ((pastBigon w)^[k] e) := by
    induction k generalizing e with
    | zero => exact r.refl' e
    | succ k ih =>
      refine r.trans' ?_ (ih _)
      rw [pastBigon]
      split_ifs with h
      · exact r.trans' ((le_sup_right : SameCycle.setoid (bigonSwap w) ≤ r)
          ⟨1, by rw [zpow_one, bigonSwap_of_eq h]⟩)
          ((le_sup_left : SameCycle.setoid (alongStrand P) ≤ r) ⟨1, rfl⟩)
      · exact r.refl' e
  have key := numComplexEdges_add_of_chains (w := w) (alongStrand_alongStrand P) (alongStrand_ne P)
    hne fun e => by
      obtain ⟨k, hk⟩ := hend e
      exact ⟨_, hpast k e, bigonSwap_of_ne hk⟩
  have h₁ := two_mul_numOrbits_involution _ (alongStrand_alongStrand P) (alongStrand_ne P)
  rw [numOrbits_singleton, ← Nat.card_eq_fintype_card, card_underEnd] at h₁
  have h₂ := two_mul_card_cycles_involution (bigonSwap_bigonSwap (w := w))
  have h₃ : Nat.card {e // bigonSwap w e = e} + 2 * b = 2 * P.numCrossings := by
    classical
    rw [← card_underEnd, ← hb, Nat.card_eq_fintype_card, Fintype.card_subtype,
      Nat.card_eq_fintype_card, ← Finset.card_univ,
      ← Finset.card_filter_add_card_filter_not (s := Finset.univ) fun e => bigonSwap w e = e]
    congr 2
    ext e
    by_cases h : w (w e) = e
    · simp [bigonSwap_of_eq h, h]
    · simp [bigonSwap_of_ne h, h]
  rw [card_underEnd] at h₂
  rw [complexDiscNumber_eq hw hne (sup_eq_top hc), ← Set.ncard_coe_finset, Finset.coe_image,
    Finset.coe_univ, Set.image_univ]
  omega

end Counting

section Alternating

variable {P : PD}

/-- A prime alternating diagram has no non-prime arc: the white faces are regions. -/
theorem isWhiteFaceWalk_of_isAlternating (ha : P.IsAlternating) (hp : P.IsPrime) :
    IsWhiteFaceWalk P (regionWalk P) := by
  refine ⟨.refl, fun w' ⟨e, f, hne, hface, hcircle, _⟩ => hne ?_⟩
  refine Subtype.ext (hp.2 e f ((sameCycle_firstReturn _ _ _).1 hface)
    (ha.sameCycle_of_dartCircle_eq (k := true) ?_ ?_ ?_)).symm
  · rw [ha, e.2, Bool.not_false]
  · rw [ha, f.2, Bool.not_false]
  · rw [Bool.not_true, P.dartCircle_edge, P.dartCircle_edge, hcircle]

/-- The walk round a region of an alternating diagram meets only undercrossing ends, or none. -/
theorem regionWalk_of_isAlternating (ha : P.IsAlternating) (e : UnderEnd P) :
    (regionWalk P e : P.Dart) = P.nextCorner e :=
  congrArg Subtype.val (firstReturn_eq (f := P.nextCorner) (x := e)
    (y := ⟨P.nextCorner e, by
      rw [P.nextCorner_apply, P.isOver_rot_eq_not, ha, e.2, Bool.not_not]⟩) (j := 0) rfl (by simp))

/-- A strand of an alternating diagram passes above one crossing. -/
theorem alongStrand_of_isAlternating (ha : P.IsAlternating) (e : UnderEnd P) :
    (alongStrand P e : P.Dart) = P.edge (P.opp (P.edge e)) := by
  have hopp : P.opp (throughCrossing P e) = e := opp_opp P e.1
  refine congrArg Subtype.val (firstReturn_eq (f := P.edgePerm * P.oppPerm)
    (x := throughCrossing P e) (y := ⟨P.edge (P.opp (P.edge e)), by
      rw [ha, isOver_opp, ha, e.2]; rfl⟩) (j := 1) ?_ fun i hi => ?_)
  · show P.edge (P.opp (P.edge (P.opp (throughCrossing P e)))) = _
    rw [hopp]
  · obtain rfl : i = 0 := by omega
    show ¬P.isOver (P.edge (P.opp (throughCrossing P e))) = false
    rw [hopp, ha, e.2]
    decide

/-- Turning twice leads to the opposite end. -/
theorem rot_rot (d : P.Dart) : P.rot (P.rot d) = P.opp d :=
  Prod.ext rfl ((by decide : ∀ i : ZMod 4, i + 1 + 1 = i + 2) d.2)

/-- **The upper polyhedron of a prime alternating diagram is the diagram**: its graph is the
projection of the link, and an ideal edge has its white face on the left of the end that passes
above. -/
theorem exists_bijective_of_isAlternating (ha : P.IsAlternating) (hp : P.IsPrime) :
    ∃ φ : UnderEnd P × Bool → P.Dart, Function.Bijective φ ∧
      (∀ x, φ ((upperPolyhedron P).rot x) = P.rot (φ x)) ∧
      (∀ x, φ ((upperPolyhedron P).flip x) = P.edge (φ x)) ∧
      ∀ x, ((upperPolyhedron P).face x).isLeft = P.isOver (φ x) := by
  have hw : whiteFaceWalk P = regionWalk P := (isWhiteFaceWalk_of_isAlternating ha hp).eq
  have hback (e : UnderEnd P) : regionWalk P ((regionWalk P)⁻¹ e) = e :=
    (regionWalk P).apply_symm_apply e
  let φ : UnderEnd P × Bool → P.Dart := fun x =>
    bif x.2 then P.edge (regionWalk P x.1) else regionWalk P x.1
  refine ⟨φ, ⟨?_, fun d => ?_⟩, ?_, ?_, ?_⟩
  · rintro ⟨e, b⟩ ⟨f, c⟩ h
    have hb : b = c := by
      have := congrArg P.isOver h
      cases b <;> cases c <;> simp [φ, ha _, (regionWalk P _).2] at this ⊢
    subst hb
    have : (regionWalk P e : P.Dart) = regionWalk P f := by
      cases b
      · exact h
      · have := congrArg P.edge h
        simpa [φ, P.edge_edge] using this
    exact congrArg (·, b) ((regionWalk P).injective (Subtype.ext this))
  · by_cases hd : P.isOver d
    · refine ⟨((regionWalk P)⁻¹ ⟨P.edge d, by rw [ha, hd]; rfl⟩, true), ?_⟩
      show P.edge (regionWalk P ((regionWalk P)⁻¹ _)) = d
      rw [hback, P.edge_edge]
    · exact ⟨((regionWalk P)⁻¹ ⟨d, by simpa using hd⟩, false), congrArg Subtype.val (hback _)⟩
  · rintro ⟨e, _ | _⟩
    · have h : regionWalk P ((alongStrand P * whiteFaceWalk P)⁻¹ e) = alongStrand P e := by
        rw [hw, mul_inv_rev]
        exact (hback _).trans (inv_eq_iff_eq.2 (alongStrand_alongStrand P e).symm)
      show P.edge (regionWalk P ((alongStrand P * whiteFaceWalk P)⁻¹ e)) = P.rot (regionWalk P e)
      rw [h, alongStrand_of_isAlternating ha, regionWalk_of_isAlternating ha, P.edge_edge,
        P.nextCorner_apply, rot_rot]
    · show (regionWalk P (alongStrand P (alongStrand P (whiteFaceWalk P e))) : P.Dart) =
        P.rot (P.edge (regionWalk P e))
      rw [alongStrand_alongStrand, hw, regionWalk_of_isAlternating ha, P.nextCorner_apply]
  · rintro ⟨e, _ | _⟩
    exacts [rfl, (P.edge_edge _).symm]
  · rintro ⟨e, _ | _⟩
    · exact (regionWalk P e).2.symm
    · show true = P.isOver (P.edge (regionWalk P e))
      rw [ha, (regionWalk P e).2]
      rfl

/-- The two ends of the upper or of the lower strand at a crossing. -/
theorem eq_or_eq_opp {d d' : P.Dart} (h : d'.1 = d.1) (h' : P.isOver d' = P.isOver d) :
    d' = d ∨ d' = P.opp d := by
  obtain ⟨c, i⟩ := d
  obtain ⟨c', k⟩ := d'
  obtain rfl : c' = c := h
  rw [P.isOver_eq, P.isOver_eq] at h'
  have key : ∀ (b : Bool) (i k : ZMod 4), (decide (k = 1 ∨ k = 3) == b) =
      (decide (i = 1 ∨ i = 3) == b) → k = i ∨ k = i + 2 := by decide
  exact (key _ i k h').imp (congrArg _) (congrArg _)

/-- **Simple discs suffice** for a reduced prime alternating diagram that is twist reduced. -/
theorem complexDiscNumber_of_isAlternating (ha : P.IsAlternating) (hp : P.IsPrime)
    (hr : P.IsReduced) (ht : IsTwistReduced P) : complexDiscNumber P = 0 := by
  set n := P.nextCorner with hn
  have hstep (d : P.Dart) : n.SameCycle d (n d) := sameCycle_apply_right.2 .rfl
  -- the shaded face on which an end lies
  have hshaded {e e' : UnderEnd P} (h : (alongStrand P * regionWalk P).SameCycle e e') :
      n.SameCycle (P.opp (P.edge e)) (P.opp (P.edge e')) := by
    refine SameCycle.rel_of_forall_rel_apply
      ((SameCycle.setoid n).comap fun e : UnderEnd P => P.opp (P.edge e)).iseqv (fun e => ?_) h
    refine SameCycle.symm ?_
    show n.SameCycle (P.opp (P.edge (alongStrand P (regionWalk P e)))) _
    rw [alongStrand_of_isAlternating ha, regionWalk_of_isAlternating ha, P.edge_edge, opp_opp]
    have := hstep (P.edge (P.nextCorner e))
    rwa [hn, P.nextCorner_edge, P.nextCorner_apply, rot_rot, ← P.nextCorner_apply] at this
  refine complexDiscNumber_eq_zero_of_bigons (isWhiteFaceWalk_of_isAlternating ha hp)
    (fun e h => ?_) fun e e' h₁ h₂ => ?_
  · -- two opposite corners at a crossing would lie in one region
    have h := hshaded h
    rw [alongStrand_of_isAlternating ha, P.edge_edge, opp_opp] at h
    exact hr _ ⟨_, _, (by decide : ∀ i : ZMod 4, i + 2 ≠ i) _, h⟩
  replace h₁ := hshaded h₁
  replace h₂ := hshaded h₂
  rw [alongStrand_of_isAlternating ha, alongStrand_of_isAlternating ha, P.edge_edge, P.edge_edge,
    opp_opp, opp_opp] at h₂
  set R : UnderEnd P → UnderEnd P → Prop := fun x y => y = alongStrand P x ∨
    (regionWalk P x = y ∧ regionWalk P y = x) with hR
  have hstrand (g : UnderEnd P) : R g (alongStrand P g) := Or.inl rfl
  have hrot₃ (d : P.Dart) : P.rot (P.opp (P.rot d)) = d :=
    Prod.ext rfl ((by decide : ∀ i : ZMod 4, i + 1 + 2 + 1 = i) d.2)
  -- when one of the shaded faces is a bigon, all regions are
  have hbigon (g g' : UnderEnd P) (h : n (n (P.edge g)) = P.edge g)
      (h₁ : n.SameCycle (P.edge g) (P.edge g'))
      (h₂ : n.SameCycle (P.opp (P.edge g)) (P.opp (P.edge g'))) : Relation.EqvGen R g g' := by
    obtain ⟨k, hk⟩ := h₁
    rcases zpow_apply_eq_of_apply_apply_eq_self h k with hk' | hk'
    · have := congrArg P.edge (hk'.symm.trans hk)
      rw [P.edge_edge, P.edge_edge] at this
      exact Subtype.ext this ▸ .refl _
    · have hg' : P.edge g' = P.rot g := by
        rw [← hk, hk', hn, P.nextCorner_edge]
      have hw : n (P.edge (P.opp (P.edge g'))) = g := by
        rw [hn, P.nextCorner_edge, hg', hrot₃]
      have key : P.edge (P.opp (P.edge g')) = n g := by
        refine hp.2 _ _ ?_ ?_
        · have := (hstep (P.edge (P.opp (P.edge g')))).trans (hstep _)
          rw [hw] at this
          exact this.symm
        · rw [P.edge_edge]
          refine (hstep _).trans ?_
          rw [hn, P.nextCorner_edge, P.nextCorner_apply, rot_rot]
          exact h₂
      have hg : regionWalk P g = alongStrand P g' := Subtype.ext (by
        rw [regionWalk_of_isAlternating ha, alongStrand_of_isAlternating ha, key])
      refine .trans _ (alongStrand P g') _ (.rel _ _ (Or.inr ⟨hg, Subtype.ext ?_⟩))
        (.symm _ _ (.rel _ _ (hstrand g')))
      rw [regionWalk_of_isAlternating ha, alongStrand_of_isAlternating ha]
      exact hw
  have hopp (g : UnderEnd P) : P.edge (alongStrand P g) = P.opp (P.edge g) := by
    rw [alongStrand_of_isAlternating ha, P.edge_edge]
  by_cases hb : n (n (P.edge e)) = P.edge e
  · exact hbigon e e' hb h₂ h₁
  by_cases hb' : n (n (P.opp (P.edge e))) = P.opp (P.edge e)
  · refine .trans _ _ _ (.rel _ _ (hstrand e)) (.trans _ _ _ (hbigon (alongStrand P e)
      (alongStrand P e') ?_ ?_ ?_) (.symm _ _ (.rel _ _ (hstrand e'))))
    · rwa [hopp]
    · rwa [hopp, hopp]
    · rwa [hopp, hopp, opp_opp, opp_opp]
  -- the other crossings of the twist region
  let B (g : UnderEnd P) : Prop := n (n (P.edge g)) = P.edge g ∨
    n (n (P.opp (P.edge g))) = P.opp (P.edge g)
  suffices key : ∀ c c', P.SameTwistRegion c c' → ∀ g g' : UnderEnd P, (P.edge g).1 = c →
      (P.edge g').1 = c' → (B g ↔ B g') ∧ (¬B g → Relation.EqvGen R g g') from
    (key _ _ ((ht _ _).1 ⟨(P.edge e).2, (P.edge e').2, h₂, h₁⟩) e e' rfl rfl).2 (not_or.2 ⟨hb, hb'⟩)
  have hover (g : UnderEnd P) : P.isOver (P.edge g) = true := by rw [ha, g.2]; rfl
  have hone (g g' : UnderEnd P) (h : (P.edge g').1 = (P.edge g).1) :
      (B g ↔ B g') ∧ Relation.EqvGen R g g' := by
    obtain h | h := eq_or_eq_opp h ((hover _).trans (hover _).symm)
    · obtain rfl : g' = g := Subtype.ext (by rw [← P.edge_edge g', h, P.edge_edge])
      exact ⟨Iff.rfl, .refl _⟩
    · obtain rfl : g' = alongStrand P g := Subtype.ext
        (by rw [← P.edge_edge g', h, alongStrand_of_isAlternating ha])
      simp only [B, hopp, opp_opp]
      exact ⟨or_comm, .rel _ _ (hstrand g)⟩
  have hface {d d' : P.Dart} (h : n.SameCycle d d') : n (n d) = d ↔ n (n d') = d' := by
    suffices ∀ {d d' : P.Dart}, n.SameCycle d d' → n (n d) = d → n (n d') = d' from
      ⟨this h, this h.symm⟩
    rintro d _ ⟨k, rfl⟩ h
    obtain h' | h' := zpow_apply_eq_of_apply_apply_eq_self h k <;> rw [h', h]
  intro c c' h
  induction h with
  | rel c c' h =>
    obtain ⟨d, rfl, rfl, hd⟩ := h
    intro g g' hg hg'
    by_cases ho : P.isOver d = true
    · have hbig {g : UnderEnd P} {d : P.Dart} (hg : (P.edge g).1 = d.1) (ho : P.isOver d = true)
          (hd : n (n d) = d) : B g := by
        obtain rfl | rfl := eq_or_eq_opp hg.symm (ho.trans (hover g).symm)
        exacts [Or.inl hd, Or.inr hd]
      have h' : P.isOver (n d) = true := by
        rw [hn, P.nextCorner_apply, P.isOver_rot_eq_not, ha, ho]
        rfl
      exact ⟨iff_of_true (hbig hg ho hd) (hbig hg' h' (congrArg n hd)),
        fun h => (h (hbig hg ho hd)).elim⟩
    · let u : UnderEnd P := ⟨d, by simpa using ho⟩
      obtain ⟨v, hv⟩ : ∃ v : UnderEnd P, v = regionWalk P u := ⟨_, rfl⟩
      have hv' : (v : P.Dart) = n d := hv ▸ regionWalk_of_isAlternating ha u
      have hu : regionWalk P v = u := Subtype.ext
        ((regionWalk_of_isAlternating ha v).trans (hv' ▸ hd))
      have h₁ := hone g v ((congrArg (fun x => (P.edge x).1) hv').trans
        ((congrArg Prod.fst hd).trans hg.symm))
      have h₂ := hone u g' hg'
      have hside {u v : UnderEnd P} (h : (v : P.Dart) = n u) :
          n.SameCycle (P.edge v) (P.opp (P.edge u)) := by
        refine (hstep _).trans ?_
        rw [hn, P.nextCorner_edge, h, P.nextCorner_apply, rot_rot]
      have h₃ : B v ↔ B u := (or_congr (hface (hside hv'))
        (hface (hside (hv' ▸ hd.symm : (u : P.Dart) = n v))).symm).trans or_comm
      exact ⟨h₁.1.trans (h₃.trans h₂.1), fun _ => .trans _ _ _ h₁.2
        (.trans _ _ _ (.rel _ _ (Or.inr ⟨hu, hv.symm⟩)) h₂.2)⟩
  | refl c =>
    exact fun g g' hg hg' => ⟨(hone g g' (hg'.trans hg.symm)).1,
      fun _ => (hone g g' (hg'.trans hg.symm)).2⟩
  | symm c c' _ ih =>
    exact fun g g' hg hg' => ⟨(ih g' g hg' hg).1.symm, fun h =>
      .symm _ _ ((ih g' g hg' hg).2 fun h' => h ((ih g' g hg' hg).1.1 h'))⟩
  | trans c c' c'' _ _ ih ih' =>
    intro g g' hg hg'
    obtain ⟨u, hu⟩ : ∃ u : UnderEnd P, (P.edge u).1 = c' := by
      by_cases h : P.isOver (c', 0) = true
      · exact ⟨⟨P.edge (c', 0), by rw [ha, h]; rfl⟩, congrArg Prod.fst (P.edge_edge _)⟩
      · exact ⟨⟨P.edge (P.rot (c', 0)), by rw [ha, P.isOver_rot_eq_not]; simpa using h⟩,
          congrArg Prod.fst (P.edge_edge _)⟩
    exact ⟨(ih g u hg hu).1.trans (ih' u g' hu hg').1, fun h => .trans _ _ _ ((ih g u hg hu).2 h)
      ((ih' u g' hu hg').2 fun h' => h ((ih g u hg hu).1.2 h'))⟩

end Alternating

section Examples

open IdealPolyhedron MapSurface

variable {P : PD} {w : Perm (UnderEnd P)}

theorem vert_shadedMap_ne (hw : IsWhiteFaceWalk P w)
    (hne : ∀ d, ¬(alongStrand P * w).SameCycle d (alongStrand P d)) (d : UnderEnd P) :
    (shadedMap P).vert d ≠ (shadedMap P).vert ((shadedMap P).flip d) := by
  obtain rfl := hw.eq
  exact fun h => hne d (Quotient.exact h)

/-- The same shaded faces meet at the strands of `d` and `d'`. -/
abbrev AreJoined (w : Perm (UnderEnd P)) (d d' : UnderEnd P) : Prop :=
  ¬(alongStrand P).SameCycle d d' ∧ (alongStrand P * w).SameCycle d d' ∧
    (alongStrand P * w).SameCycle (alongStrand P d) (alongStrand P d')

theorem AreJoined.adj (hw : IsWhiteFaceWalk P w)
    (hne : ∀ d, ¬(alongStrand P * w).SameCycle d (alongStrand P d)) {d d' : UnderEnd P}
    (h : AreJoined w d d') :
    (discGraph (shadedMap P)).Adj ((shadedMap P).edge d) ((shadedMap P).edge d') := by
  have := vert_shadedMap_ne hw hne d
  obtain rfl := hw.eq
  exact ⟨fun h' => h.1 (Quotient.exact h'), d, d', rfl, rfl, Quotient.sound h.2.1,
    Quotient.sound h.2.2, this⟩

/-- There is no product disc when the two shaded faces at an ideal vertex meet nowhere else. -/
theorem isEmpty_productDisc (hw : IsWhiteFaceWalk P w)
    (h : ∀ d d', (alongStrand P * w).SameCycle d d' →
      (alongStrand P * w).SameCycle (alongStrand P d) (alongStrand P d') → d = d')
    (e : Drawing (upperPolyhedron P)) : IsEmpty (ProductDisc e) := by
  refine ⟨fun D => ?_⟩
  have hne := vert_shadedMap_ne hw fun d hd => alongStrand_ne P d
    (h _ _ hd (by rw [alongStrand_alongStrand, sameCycle_comm]; exact hd)).symm
  obtain rfl := hw.eq
  obtain ⟨u, v, huv, hD⟩ := D.isProductCurve.exists_ne_joins
  obtain ⟨-, d, d', rfl, rfl, h₁, h₂, -⟩ := adj_of_joins hne hD
  exact huv (congrArg _ (h d d' (Quotient.exact h₁) (Quotient.exact h₂)))

/-- The upper polyhedron of the Borromean rings is an octahedron, which has no product disc. -/
theorem isEmpty_productDisc_borromean : ∃ e : Drawing (upperPolyhedron (Braid.closureDiagram
    (n := 3) [(0, true), (1, false), (0, true), (1, false), (0, true), (1, false)])),
      IsEmpty (ProductDisc e) := by
  suffices ∀ P, IsWhiteFaceWalk P (regionWalk P) → IsConnectedIn (regionWalk P) 6 →
      (∀ d d', (alongStrand P * regionWalk P).SameCycle d d' →
        (alongStrand P * regionWalk P).SameCycle (alongStrand P d) (alongStrand P d') → d = d') →
      ∃ e : Drawing (upperPolyhedron P), IsEmpty (ProductDisc e) from
    this _ (isWhiteFaceWalk_regionWalk (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  intro P hw hc h
  obtain ⟨e⟩ := exists_drawing hw hc
  exact ⟨e, isEmpty_productDisc hw h e⟩

/-- On the trefoil, a disc through two of the three ideal vertices compresses at the third one. -/
theorem exists_compresses : ∃ (e : Drawing (upperPolyhedron (Braid.closureDiagram (n := 2)
    [(0, true), (0, true), (0, true)]))) (D D₁ D₂ : ProductDisc e), Compresses D D₁ D₂ := by
  suffices ∀ P, IsWhiteFaceWalk P (regionWalk P) → IsConnectedIn (regionWalk P) 6 →
      (∀ d, ¬(alongStrand P * regionWalk P).SameCycle d (alongStrand P d)) →
      (∃ a b c, AreJoined (regionWalk P) a b ∧ AreJoined (regionWalk P) a c ∧
        AreJoined (regionWalk P) c b) →
      ∃ (e : Drawing (upperPolyhedron P)) (D D₁ D₂ : ProductDisc e), Compresses D D₁ D₂ from
    this _ (isWhiteFaceWalk_regionWalk (by decide +kernel)) (by decide +kernel) (by decide +kernel)
      ⟨⟨((0 : Fin 3), 0), rfl⟩, ⟨((1 : Fin 3), 0), rfl⟩, ⟨((2 : Fin 3), 0), rfl⟩,
        by decide +kernel, by decide +kernel, by decide +kernel⟩
  rintro P hw hc hne ⟨a, b, c, hab, hac, hcb⟩
  obtain ⟨e⟩ := exists_drawing hw hc
  obtain ⟨D, D₁, D₂, h, -⟩ := IdealPolyhedron.exists_compresses (vert_shadedMap_ne hw hne) e
    (hab.adj hw hne) (hac.adj hw hne) (hcb.adj hw hne)
  exact ⟨e, D, D₁, D₂, h⟩

/-- The walk round the white faces. -/
theorem next_shadedMap (d : UnderEnd P) :
    ((shadedMap P).rot⁻¹ * (shadedMap P).flip) d = (whiteFaceWalk P)⁻¹ d := by
  show ((alongStrand P * whiteFaceWalk P)⁻¹ * alongStrand P) d = _
  rw [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]

/-- The disc over the white bigon at `d`. -/
theorem exists_isSimple_of_bigon (hw : IsWhiteFaceWalk P w)
    (hne : ∀ d, ¬(alongStrand P * w).SameCycle d (alongStrand P d))
    (e : Drawing (upperPolyhedron P)) {d : UnderEnd P} (hd : w (w d) = d)
    (hd' : ¬(alongStrand P).SameCycle d (w d)) : ∃ D : ProductDisc e, IsSimple D := by
  have hstep (d) : (alongStrand P * w).SameCycle d (alongStrand P (w d)) :=
    sameCycle_apply_right.2 .rfl
  have h : AreJoined w d (alongStrand P (w d)) := by
    refine ⟨fun h => hd' (sameCycle_apply_right.1 h), hstep d, ?_⟩
    have := (hstep (w d)).symm
    rwa [hd, ← alongStrand_alongStrand P (w d)] at this
  have h := h.adj hw hne
  have hne' := vert_shadedMap_ne hw hne
  obtain rfl := hw.eq
  obtain ⟨D, hD⟩ := exists_joins_of_adj hne' e h
  have hinv : (whiteFaceWalk P)⁻¹ d = whiteFaceWalk P d := inv_eq_iff_eq.2 hd.symm
  refine ⟨D, (IdealPolyhedron.isSimple_iff hne' hD).2 ⟨h, d, rfl, ?_, ?_⟩⟩
  · rw [next_shadedMap, hinv]
    exact (edge_flip (Q := shadedMap P) _).symm
  · rw [next_shadedMap, next_shadedMap, hinv, inv_eq_iff_eq]

/-- On the Hopf link, the disc through the two ideal vertices is simple. -/
theorem exists_isSimple : ∃ (e : Drawing (upperPolyhedron (Braid.closureDiagram (n := 2)
    [(0, true), (0, true)]))) (D : ProductDisc e), IsSimple D := by
  suffices ∀ P, IsWhiteFaceWalk P (regionWalk P) → IsConnectedIn (regionWalk P) 4 →
      (∀ d, ¬(alongStrand P * regionWalk P).SameCycle d (alongStrand P d)) →
      (∃ d, regionWalk P (regionWalk P d) = d ∧ ¬(alongStrand P).SameCycle d (regionWalk P d)) →
      ∃ (e : Drawing (upperPolyhedron P)) (D : ProductDisc e), IsSimple D from
    this _ (isWhiteFaceWalk_regionWalk (by decide +kernel)) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
  rintro P hw hc hne ⟨d, hd, hd'⟩
  obtain ⟨e⟩ := exists_drawing hw hc
  exact ⟨e, exists_isSimple_of_bigon hw hne e hd hd'⟩

/-- Disjoint discs with one ideal vertex in common meet there only. -/
theorem ncard_inter_eq_one {e : Drawing (upperPolyhedron P)} {D D' : ProductDisc e} {u v v'}
    (h : AreDisjoint D D') (hD : Joins D.curve s(u, v)) (hD' : Joins D'.curve s(u, v'))
    (hv : v ≠ v') : (D.1 ∩ D'.1).ncard = 1 := by
  refine Set.ncard_eq_one.2 ⟨draw e (vertex _ u), Set.Subset.antisymm (fun x hx => ?_) ?_⟩
  · obtain ⟨d, hd⟩ := h hx
    change draw e _ = x at hd
    rw [← vertex_vert] at hd
    subst hd
    rcases Sym2.mem_iff.1 ((hD _).1 hx.1) with h | h <;>
      rcases Sym2.mem_iff.1 ((hD' _).1 hx.2) with h' | h'
    exacts [h ▸ rfl, h ▸ rfl, h' ▸ rfl, (hv (h.symm.trans h')).elim]
  · rintro _ rfl
    exact ⟨(hD u).2 (Sym2.mem_mk_left _ _), (hD' u).2 (Sym2.mem_mk_left _ _)⟩

/-- Disjoint discs may have an ideal vertex in common. -/
theorem exists_areDisjoint : ∃ (e : Drawing (upperPolyhedron (Braid.closureDiagram (n := 2)
    [(0, true), (0, true), (0, true)]))) (D D' : ProductDisc e),
      AreDisjoint D D' ∧ (D.1 ∩ D'.1).ncard = 1 := by
  suffices ∀ P, IsWhiteFaceWalk P (regionWalk P) → IsConnectedIn (regionWalk P) 6 →
      (∀ d, ¬(alongStrand P * regionWalk P).SameCycle d (alongStrand P d)) →
      (∀ d, ((alongStrand P * regionWalk P) ^ 3) d = d) →
      (∃ a b c, AreJoined (regionWalk P) a b ∧ AreJoined (regionWalk P) a c ∧
        AreJoined (regionWalk P) c b) →
      ∃ (e : Drawing (upperPolyhedron P)) (D D' : ProductDisc e),
        AreDisjoint D D' ∧ (D.1 ∩ D'.1).ncard = 1 from
    this _ (isWhiteFaceWalk_regionWalk (by decide +kernel)) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) ⟨⟨((0 : Fin 3), 0), rfl⟩, ⟨((1 : Fin 3), 0), rfl⟩,
        ⟨((2 : Fin 3), 0), rfl⟩, by decide +kernel, by decide +kernel, by decide +kernel⟩
  rintro P hw hc hne h₃ ⟨a, b, c, hab, hac, hcb⟩
  obtain ⟨e⟩ := exists_drawing hw hc
  have hab := hab.adj hw hne
  have hac := hac.adj hw hne
  have hcb := hcb.adj hw hne
  have hne' := vert_shadedMap_ne hw hne
  obtain ⟨D, hD, hDD⟩ := exists_pairwise_areDisjoint hne' e le_rfl fun d i j k hi hij hjk hk => by
    have : Function.minimalPeriod (shadedMap P).rot d ≤ 3 :=
      Function.IsPeriodicPt.minimalPeriod_le three_pos (by
        rw [← hw.eq] at h₃
        exact (congrFun (Perm.iterate_eq_pow _ 3) d).trans (h₃ d))
    omega
  have hDD := @hDD ⟨s((shadedMap P).edge a, (shadedMap P).edge b), hab⟩
    ⟨s((shadedMap P).edge a, (shadedMap P).edge c), hac⟩
    fun h => hcb.ne (Sym2.congr_right.1 (congrArg Subtype.val h)).symm
  exact ⟨e, _, _, hDD, ncard_inter_eq_one hDD (hD _) (hD _) hcb.ne'⟩

/-- A product disc is not simple if no white bigon has corners at its two ideal vertices. -/
theorem exists_not_isSimple (hw : IsWhiteFaceWalk P w)
    (hne : ∀ d, ¬(alongStrand P * w).SameCycle d (alongStrand P d))
    (e : Drawing (upperPolyhedron P)) {a b : UnderEnd P} (h : AreJoined w a b)
    (h' : ∀ d, w (w d) = d →
      (alongStrand P).SameCycle d a → ¬(alongStrand P).SameCycle (w d) b) :
    ∃ D : ProductDisc e, ¬IsSimple D := by
  have hab := h.adj hw hne
  have hne' := vert_shadedMap_ne hw hne
  obtain ⟨D, hD⟩ := exists_joins_of_adj hne' e hab
  obtain rfl := hw.eq
  refine ⟨D, fun hs => ?_⟩
  obtain ⟨-, d, hd, hd', hdd⟩ := (IdealPolyhedron.isSimple_iff hne' hD).1 hs
  rw [next_shadedMap] at hd'
  rw [next_shadedMap, next_shadedMap, inv_eq_iff_eq] at hdd
  rw [hdd] at hd'
  exact h' d (inv_eq_iff_eq.1 hdd).symm (Quotient.exact hd) (Quotient.exact hd')

/-- **No complex disc is needed when all white faces are bigons**: the upper polyhedron is a
prism. -/
theorem complexDiscNumber_of_bigons (hw : IsWhiteFaceWalk P w)
    (hne : ∀ e, ¬(alongStrand P * w).SameCycle e (alongStrand P e)) (h : ∀ e, w (w e) = e) :
    complexDiscNumber P = 0 := by
  refine complexDiscNumber_eq_zero_of_bigons hw hne fun d e hde _ => ?_
  refine SameCycle.rel_of_forall_rel_apply (Relation.EqvGen.setoid _).iseqv (fun e => ?_) hde
  exact .trans _ _ _ (.rel _ _ (Or.inr ⟨rfl, h e⟩)) (.rel _ _ (Or.inl rfl))

/-- **When there are only two shaded faces, all white faces are bigons**, and no complex disc is
needed. -/
theorem complexDiscNumber_of_two_shadedFaces (hw : IsWhiteFaceWalk P w)
    (hne : ∀ e, ¬(alongStrand P * w).SameCycle e (alongStrand P e))
    (h : Nat.card (Quotient (SameCycle.setoid (alongStrand P * w))) = 2) :
    (∀ e, w (w e) = e) ∧ complexDiscNumber P = 0 := by
  suffices h : ∀ e, w (w e) = e from ⟨h, complexDiscNumber_of_bigons hw hne h⟩
  have hg := (isGenusZero_iff _ _).1 (isGenusZero_of_reflTransGen P hw.1)
  have hf := two_mul_card_cycles_involution (alongStrand_alongStrand P)
  have : IsEmpty {e // alongStrand P e = e} := ⟨fun e => alongStrand_ne P e.1 e.2⟩
  rw [Nat.card_of_isEmpty (α := {e // alongStrand P e = e})] at hf
  have hcomm : Nat.card (Quotient (SameCycle.setoid (w * alongStrand P))) = 2 := by
    rw [← h, ← numOrbits_singleton, ← numOrbits_singleton, numOrbits_mul_comm]
  have : Nonempty (UnderEnd P) := by
    by_contra hempty
    rw [not_nonempty_iff] at hempty
    rw [Nat.card_of_isEmpty] at h
    omega
  have : 0 < Nat.card (Quotient (SameCycle.setoid w ⊔ SameCycle.setoid (alongStrand P))) :=
    Nat.card_pos_iff.2 ⟨⟨Quotient.mk _ (Classical.arbitrary _)⟩, inferInstance⟩
  refine apply_apply_of_card_le (fun e he => hne e ?_) (by omega)
  have : (alongStrand P * w) e = alongStrand P e := congrArg (alongStrand P) he
  exact this ▸ sameCycle_apply_right.2 .rfl

/-- On the torus link `T(2, 4)` no disc is complex, and the discs through opposite ideal vertices
are semi-simple. -/
theorem exists_isSemisimple : ∃ e : Drawing (upperPolyhedron (Braid.closureDiagram (n := 2)
    [(0, true), (0, true), (0, true), (0, true)])),
      (∀ D : ProductDisc e, ¬IsComplex D) ∧ ∃ D : ProductDisc e, IsSemisimple D := by
  suffices ∀ P, IsWhiteFaceWalk P (regionWalk P) → IsConnectedIn (regionWalk P) 8 →
      (∀ d, ¬(alongStrand P * regionWalk P).SameCycle d (alongStrand P d)) →
      (∀ d, regionWalk P (regionWalk P d) = d) → (∃ a b, AreJoined (regionWalk P) a b ∧
        ∀ d, (alongStrand P).SameCycle d a → ¬(alongStrand P).SameCycle (regionWalk P d) b) →
      ∃ e : Drawing (upperPolyhedron P),
        (∀ D : ProductDisc e, ¬IsComplex D) ∧ ∃ D : ProductDisc e, IsSemisimple D from
    this _ (isWhiteFaceWalk_regionWalk (by decide +kernel)) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) ⟨⟨((0 : Fin 4), 0), rfl⟩, ⟨((2 : Fin 4), 0), rfl⟩, by decide +kernel,
        by decide +kernel⟩
  rintro P hw hc hne h₂ ⟨a, b, hab, h⟩
  obtain ⟨e⟩ := exists_drawing hw hc
  have h' := (complexDiscNumber_eq_zero_iff (fun d h' => vert_shadedMap_ne hw hne d
    (Sum.inr_injective h')) e).1 (complexDiscNumber_of_bigons hw hne h₂)
  obtain ⟨D, hD⟩ := exists_not_isSimple hw hne e hab fun d _ => h d
  exact ⟨e, h', D, by_contra fun hs => h' D ⟨hD, hs⟩⟩

/-- **Two discs are needed for the trefoil**, but no complex one. -/
theorem isLeast_ncard_trefoil : complexDiscNumber (Braid.closureDiagram (n := 2)
    [(0, true), (0, true), (0, true)]) = 0 ∧ Nonempty (Drawing (upperPolyhedron
      (Braid.closureDiagram (n := 2) [(0, true), (0, true), (0, true)]))) ∧
    ∀ e : Drawing (upperPolyhedron (Braid.closureDiagram (n := 2) [(0, true), (0, true),
      (0, true)])), IsLeast {k | ∃ E : Set (ProductDisc e), E.Finite ∧ E.Pairwise AreDisjoint ∧
        Spans E ∧ E.ncard = k} 2 := by
  suffices ∀ P, IsWhiteFaceWalk P (regionWalk P) → IsConnectedIn (regionWalk P) 6 →
      (∀ d, ¬(alongStrand P * regionWalk P).SameCycle d (alongStrand P d)) →
      (∀ d, regionWalk P (regionWalk P d) = d) →
      (∃ a, ∀ d, ∀ b ∈ [a, alongStrand P a], (alongStrand P * regionWalk P).SameCycle d b ∨
        (alongStrand P * regionWalk P).SameCycle (alongStrand P d) b) → P.numCrossings = 3 →
      complexDiscNumber P = 0 ∧ Nonempty (Drawing (upperPolyhedron P)) ∧
        ∀ e : Drawing (upperPolyhedron P), IsLeast {k | ∃ E : Set (ProductDisc e), E.Finite ∧
          E.Pairwise AreDisjoint ∧ Spans E ∧ E.ncard = k} 2 from
    this _ (isWhiteFaceWalk_regionWalk (by decide +kernel)) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) rfl
  rintro P hw hc hne h₂ ⟨a, ha⟩ h₃
  refine ⟨complexDiscNumber_of_bigons hw hne h₂, exists_drawing hw hc, fun e => ?_⟩
  have hne' := vert_shadedMap_ne hw hne
  -- all ideal vertices are on both shaded faces
  have hV (v) : v ∈ commonVertices (upperPolyhedron P) ((shadedMap P).vert a)
      ((shadedMap P).vert ((shadedMap P).flip a)) := by
    obtain ⟨d, rfl⟩ := (shadedMap P).edge_surjective v
    intro G hG
    rw [← hw.eq] at ha
    obtain ⟨b, hb, rfl⟩ : ∃ b ∈ [a, alongStrand P a], (shadedMap P).vert b = G := by
      rcases Sym2.mem_iff.1 hG with rfl | rfl
      exacts [⟨a, by simp, rfl⟩, ⟨alongStrand P a, by simp, rfl⟩]
    exact (mem_facesAt_iff d).2 ((ha d b hb).imp (fun h => (Quotient.sound h).symm)
      fun h => (Quotient.sound h).symm)
  have key := IdealPolyhedron.isLeast_ncard hne' (isGenusZero_shadedMap P) e (hne' a) (n := 2)
    ((congrArg Set.ncard ((Set.eq_univ_of_forall hV).trans
      (Set.range_eq_univ.2 (upperPolyhedron P).vert_surjective).symm)).trans
        ((ncard_range_vert P).trans h₃))
  have hE (E : Set (ProductDisc e)) : {D ∈ E | ∀ G ∈ s((shadedMap P).vert a,
      (shadedMap P).vert ((shadedMap P).flip a)),
        (D.curve ∩ openFace (upperPolyhedron P) (.inr G)).Nonempty} = E :=
    Set.sep_eq_self_iff_mem_true.2 fun D _ => by
      obtain ⟨u, v, -, hD⟩ := D.isProductCurve.exists_ne_joins
      exact (forall_inter_openFace_nonempty_iff hne' hD).2 ⟨u, Sym2.mem_mk_left _ _, hV u⟩
  exact (congrArg (IsLeast · 2) (Set.ext fun k => exists_congr fun E => and_congr_right'
    (and_congr_right' (and_congr_right' (Eq.congr_left (congrArg Set.ncard (hE E))))))).mp key

/-- The standard diagrams of the two trefoils and of the figure-eight knot need no complex disc. -/
theorem complexDiscNumber_standard : complexDiscNumber Example.trefoilLeft = 0 ∧
    complexDiscNumber Example.trefoilRight = 0 ∧ complexDiscNumber Example.figureEight = 0 := by
  have h {P : PD} (ha : P.IsAlternating) (hp : P.IsPrime) (hr : P.IsReduced)
      (h : ∀ c c', IsTwistEquivalent P c c' → c = c' ∨ P.BoundBigon c c') :
      complexDiscNumber P = 0 := complexDiscNumber_of_isAlternating ha hp hr
    (isTwistReduced_iff.2 fun c c' hc => (h c c' hc).elim (fun h => h ▸ .refl _) (.rel _ _))
  exact ⟨h (by decide) (by decide) (by decide +kernel) (by decide +kernel),
    h (by decide) (by decide) (by decide +kernel) (by decide +kernel),
    h (by decide) (by decide) (by decide +kernel) (by decide +kernel)⟩

/-- The number is found from the white faces by counting bigons and pairs of shaded faces. -/
theorem complexDiscNumber_eq_of_card (hw : IsWhiteFaceWalk P w) (m : ℕ) (hc : IsConnectedIn w m)
    (hne : ∀ e, ¬(alongStrand P * w).SameCycle e (alongStrand P e)) (n : ℕ)
    (hend : ∀ e, ∃ k : Fin n, w (w ((pastBigon w)^[k] e)) ≠ (pastBigon w)^[k] e) (b : ℕ)
    (hb : (Finset.univ.filter fun e => w e ≠ e ∧ w (w e) = e).card = 2 * b) {k : ℕ}
    (hk : k + b + (Finset.univ.image fun e =>
      s(Quotient.mk (SameCycle.setoid (alongStrand P * w)) e,
        Quotient.mk _ (alongStrand P e))).card = P.numCrossings) : complexDiscNumber P = k :=
  Nat.add_right_cancel (Nat.add_right_cancel
    ((complexDiscNumber_add hw hc hne n hend hb).trans hk.symm))

/-- A Montesinos diagram with three positive tangles that is not alternating needs none. -/
theorem complexDiscNumber_montesinos : complexDiscNumber (pretzel [2, 2, 2, -2]) = 0 :=
  complexDiscNumber_eq_of_card (isWhiteFaceWalk_regionWalk (by decide +kernel)) 8
    (by decide +kernel) (by decide +kernel) 3 (by decide +kernel) 5 (by decide +kernel)
    (by decide +kernel)

/-- **The sum of two trefoils needs one complex disc**, along the sphere that parts them. -/
theorem complexDiscNumber_granny : complexDiscNumber (Braid.closureDiagram (n := 3)
    [(0, false), (0, false), (0, false), (1, false), (1, false), (1, false)]) = 1 :=
  complexDiscNumber_eq_of_card (isWhiteFaceWalk_regionWalk (by decide +kernel)) 8
    (by decide +kernel) (by decide +kernel) 1 (by decide +kernel) 0 (by decide +kernel)
    (by decide +kernel)

/-- The mirror image needs none: all its white faces are bigons. -/
theorem complexDiscNumber_grannyMirror : complexDiscNumber (Braid.closureDiagram (n := 3)
    [(0, true), (0, true), (0, true), (1, true), (1, true), (1, true)]) = 0 :=
  complexDiscNumber_of_bigons (isWhiteFaceWalk_regionWalk (by decide +kernel)) (by decide +kernel)
    (by decide +kernel)

/-- In the sum of a figure-eight knot and a trefoil, two shaded faces meet at three ideal vertices,
and one of the two discs is simple. -/
theorem complexDiscNumber_figureEightTrefoil : complexDiscNumber (Braid.closureDiagram (n := 4)
    [(0, true), (1, false), (0, true), (1, false), (2, false), (2, false), (2, false)]) = 1 :=
  complexDiscNumber_eq_of_card (isWhiteFaceWalk_regionWalk (by decide +kernel)) 8
    (by decide +kernel) (by decide +kernel) 2 (by decide +kernel) 1 (by decide +kernel)
    (by decide +kernel)

/-- The sum of three trefoils needs two complex discs. -/
theorem complexDiscNumber_threeTrefoils : complexDiscNumber (Braid.closureDiagram (n := 4)
    [(0, false), (0, false), (0, false), (1, false), (1, false), (1, false), (2, false), (2, false),
      (2, false)]) = 2 :=
  complexDiscNumber_eq_of_card isWhiteFaceWalk_threeTrefoils 8 (by decide +kernel)
    (by decide +kernel) 1 (by decide +kernel) 0 (by decide +kernel) (by decide +kernel)

/-- A prime alternating diagram that is not twist reduced may need a complex disc. -/
theorem complexDiscNumber_notTwistReduced : ∃ P : PD, P.IsAlternating ∧ P.IsPrime ∧
    ¬IsTwistReduced P ∧ complexDiscNumber P = 1 := by
  let P := Braid.closureDiagram (n := 4) [(1, false), (0, true), (2, true), (1, false), (0, true),
    (2, true)]
  have ha : P.IsAlternating := by decide +kernel
  have hp : P.IsPrime := by decide +kernel
  have h : complexDiscNumber P = 1 :=
    complexDiscNumber_eq_of_card (isWhiteFaceWalk_regionWalk (by decide +kernel)) 8
      (by decide +kernel) (by decide +kernel) 1 (by decide +kernel) 0 (by decide +kernel)
      (by decide +kernel)
  exact ⟨P, ha, hp, fun ht => one_ne_zero (h.symm.trans
    (complexDiscNumber_of_isAlternating ha hp (by decide +kernel) ht)), h⟩

/-- A prime diagram that is not alternating may need a complex disc besides the simple one. -/
theorem complexDiscNumber_notAlternating : ∃ P : PD, P.IsAAdequate ∧ P.IsPrime ∧
    ¬P.IsAlternating ∧ complexDiscNumber P = 1 :=
  ⟨Braid.closureDiagram (n := 3) [(0, true), (1, false), (1, false), (0, false), (0, false),
      (0, false), (1, false)], by decide +kernel, by decide +kernel, by decide +kernel,
    complexDiscNumber_eq_of_card (isWhiteFaceWalk_regionWalk (by decide +kernel)) 8
      (by decide +kernel) (by decide +kernel) 2 (by decide +kernel) 1 (by decide +kernel)
      (by decide +kernel)⟩

/-- In the sum of a figure-eight knot and a trefoil there are complex discs. -/
theorem exists_isComplex : ∃ (e : Drawing (upperPolyhedron (Braid.closureDiagram (n := 4)
    [(0, true), (1, false), (0, true), (1, false), (2, false), (2, false), (2, false)])))
      (D : ProductDisc e), IsComplex D := by
  suffices ∀ P, IsWhiteFaceWalk P (regionWalk P) → IsConnectedIn (regionWalk P) 8 →
      (∀ d, ¬(alongStrand P * regionWalk P).SameCycle d (alongStrand P d)) →
      complexDiscNumber P = 1 → ∃ (e : Drawing (upperPolyhedron P)) (D : ProductDisc e),
        IsComplex D from
    this _ (isWhiteFaceWalk_regionWalk (by decide +kernel)) (by decide +kernel) (by decide +kernel)
      complexDiscNumber_figureEightTrefoil
  intro P hw hc hne h
  obtain ⟨e⟩ := exists_drawing hw hc
  have := mt (complexDiscNumber_eq_zero_iff (fun d h' => vert_shadedMap_ne hw hne d
    (Sum.inr_injective h')) e).2 (h ▸ one_ne_zero)
  push Not at this
  exact ⟨e, this⟩

end Examples

end UpperPolyhedronTest

end FurtherTheory
