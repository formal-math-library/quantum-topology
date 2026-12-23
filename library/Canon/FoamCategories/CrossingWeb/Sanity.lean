import Canon.FoamCategories.CrossingWeb
import Canon.FoamCategories.MarkedWeb.Sanity
import Canon.Lemmas.FoamCategories.ColouredKR.CrossingDifferential
import Canon.Lemmas.FoamCategories.ColouredKR.ThinCrossing
import Canon.Lemmas.FoamCategories.ColouredKR.UnionPolynomial
import Canon.Lemmas.FoamCategories.CrossingLine.Independence
import Mathlib.Data.List.Cycle

/-!
# Tests of the webs of a coloured crossing

The number and the shifts of the webs, their potential at the four ends, the size of their
factorizations, the orientation and degrees of their segments, differentials of coloured and
negative crossings, their uniqueness and their values on the rings modulo the rows, the planar
embedding of the webs, and a crossing at which one of the two webs is contractible.
-/

namespace FoamCat

namespace CrossingWebSanity

/-- A crossing of colours `2` and `3` has three webs, one of colours `3` and `1` two. -/
theorem card_crossingState :
    Fintype.card (CrossingState 2 3) = 3 ∧ Fintype.card (CrossingState 3 1) = 2 ∧
      Fintype.card (CrossingState 1 1) = 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- A crossing of colours `2` and `3` has the web without upper rung, the only one shifted
down by `2`. -/
theorem exists_shift_crossingWeb_two_three :
    ∃ t : CrossingState 2 3, (crossingWeb 2 3 t).shift = -2 :=
  ⟨⟨1, by decide⟩, by decide⟩

/-- The wide edge resolution of a crossing of two thin strands is shifted down by `1`, the
oriented one is not shifted, as for Khovanov and Rozansky. -/
theorem shift_crossingWeb_one_one :
    (crossingWeb 1 1 ⟨1, by decide⟩).shift = -1 ∧ (crossingWeb 1 1 ⟨0, by decide⟩).shift = 0 := by
  constructor <;> decide

/-- The shifts of the three webs of a crossing of colours `2` and `3`, where the lower rung is
`1`, `2` or `3`. -/
theorem shift_crossingWeb_two_three :
    (crossingWeb 2 3 ⟨1, by decide⟩).shift = -2 ∧ (crossingWeb 2 3 ⟨2, by decide⟩).shift = -5 ∧
      (crossingWeb 2 3 ⟨3, by decide⟩).shift = -6 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- The colours of the middle of the two sides and of the rungs of a web of a crossing of
colours `2` and `3`. -/
theorem colours_crossingWeb_two_three :
    (crossingWeb 2 3 ⟨2, by decide⟩).colInner = ![2, 4, 1, 1] := by
  funext i
  fin_cases i <;> rfl

/-- The differential of a web of a crossing has one row for each variable entering a vertex. -/
theorem numRows_crossingWeb :
    (crossingWeb 2 3 ⟨2, by decide⟩).numRows = 13 := by
  decide

/-- The potentials of the vertices of every web of a crossing add up to that of its four ends:
the power sums of the two upper ends minus those of the two lower ones, as the differential of a
complex over the ring of the ends needs. -/
theorem sum_vertexPotential_crossingWeb (N a b : ℕ) (t : CrossingState a b) :
    ∑ v, MarkedWeb.Sanity.vertexPotential (crossingWeb a b t) ℚ N v =
      (crossingWeb a b t).segmentPower ℚ N (Sum.inl 2) +
          (crossingWeb a b t).segmentPower ℚ N (Sum.inl 3) -
        (crossingWeb a b t).segmentPower ℚ N (Sum.inl 0) -
          (crossingWeb a b t).segmentPower ℚ N (Sum.inl 1) := by
  classical
  have h : ∀ v, MarkedWeb.Sanity.vertexPotential (crossingWeb a b t) ℚ N v =
      (((crossingWeb a b t).outs v).map ((crossingWeb a b t).segmentPower ℚ N)).sum -
        (((crossingWeb a b t).ins v).map ((crossingWeb a b t).segmentPower ℚ N)).sum := fun v => by
    refine congrArg₂ (· - ·) (MarkedWeb.aeval_powerSum_unionPoly _ N ?_ rfl)
      (MarkedWeb.aeval_powerSum_unionPoly _ N ?_ (MarkedWeb.sum_ins_eq_size _ v))
    · exact (List.nodup_flatten.1 (crossingWeb a b t).outs_nodup).1 _
        (List.mem_ofFn.2 ⟨v, rfl⟩)
    · exact (List.nodup_flatten.1 (crossingWeb a b t).ins_nodup).1 _ (List.mem_ofFn.2 ⟨v, rfl⟩)
  rw [Finset.sum_congr rfl fun v _ => h v]
  refine (Fin.sum_univ_four (M := MvPolynomial (crossingWeb a b t).Var ℚ) _).trans ?_
  generalize (crossingWeb a b t).segmentPower ℚ N = f₀
  let f : Fin 4 ⊕ Fin 4 → MvPolynomial (crossingWeb a b t).Var ℚ := f₀
  change [f (Sum.inr 1)].sum - [f (Sum.inl 0), f (Sum.inr 0)].sum +
      ([f (Sum.inr 0), f (Sum.inr 2)].sum - [f (Sum.inl 1)].sum) +
      ([f (Sum.inl 2), f (Sum.inr 3)].sum - [f (Sum.inr 1)].sum) +
      ([f (Sum.inl 3)].sum - [f (Sum.inr 3), f (Sum.inr 2)].sum) =
    f (Sum.inl 2) + f (Sum.inl 3) - f (Sum.inl 0) - f (Sum.inl 1)
  simp only [List.sum_cons, List.sum_nil]
  ring

/-- Both strands are directed upwards: of the four ends the two at the top leave the web and the
two at the bottom enter it. -/
theorem orientation_crossingWeb :
    (List.ofFn (crossingWeb 2 3 ⟨2, by decide⟩).outs).flatten.filterMap Sum.getLeft? = [2, 3] ∧
      (List.ofFn (crossingWeb 2 3 ⟨2, by decide⟩).ins).flatten.filterMap Sum.getLeft? = [0, 1] := by
  constructor <;> decide

/-- The middle of the left side, of colour `4`, carries `e₁, …, e₄` of its alphabet, of the degrees
`2`, `4`, `6`, `8`. -/
theorem varDegree_crossingWeb :
    (List.finRange ((crossingWeb 2 3 ⟨2, by decide⟩).colour (Sum.inr (1 : Fin 4)))).map
      (fun i => MarkedWeb.varDegree
        (⟨Sum.inr (1 : Fin 4), i⟩ : (crossingWeb 2 3 ⟨2, by decide⟩).Var)) = [2, 4, 6, 8] := by
  decide

/-- A negative crossing of two thin strands for `sl_2` and a crossing of the colours `2`, `3` for
`sl_5` have differentials, and none of their steps between webs within `sl_n` is zero. -/
theorem exists_differential_negative_coloured :
    (∃ χ : ∀ t t' : CrossingState 1 1,
        (crossingWeb 1 1 t).Space ℚ →ₗ[ℚ] (crossingWeb 1 1 t').Space ℚ,
      IsCrossingDifferential ℚ 2 1 1 false χ ∧ χ ⟨0, by decide⟩ ⟨1, by decide⟩ ≠ 0) ∧
      ∀ positive, ∃ χ : ∀ t t' : CrossingState 2 3,
          (crossingWeb 2 3 t).Space ℚ →ₗ[ℚ] (crossingWeb 2 3 t').Space ℚ,
        IsCrossingDifferential ℚ 5 2 3 positive χ ∧
        ∀ t t', CrossingStep positive t t' → 2 + t.1.1 ≤ 5 → 2 + t'.1.1 ≤ 5 → χ t t' ≠ 0 := by
  refine ⟨?_, fun positive => ?_⟩
  · obtain ⟨χ, h⟩ := exists_isCrossingDifferential ℚ 2 1 1 false
    refine ⟨χ, h, fun e => (h.1 ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)).2 (by decide)
      (by decide) ?_⟩
    rw [e]
    exact MarkedWeb.Sanity.isNullHomotopic_zero _ ℚ _ _ _
  · obtain ⟨χ, h⟩ := exists_isCrossingDifferential ℚ 5 2 3 positive
    refine ⟨χ, h, fun t t' hs h₁ h₂ e => (h.1 t t' hs).2 h₁ h₂ ?_⟩
    rw [e]
    exact MarkedWeb.Sanity.isNullHomotopic_zero _ ℚ _ _ _

/-- A positive crossing steps down, a negative one up, by one. -/
theorem crossingStep_values :
    CrossingStep true (⟨1, by decide⟩ : CrossingState 1 1) ⟨0, by decide⟩ ∧
      ¬ CrossingStep true (⟨0, by decide⟩ : CrossingState 1 1) ⟨1, by decide⟩ ∧
      CrossingStep false (⟨0, by decide⟩ : CrossingState 1 1) ⟨1, by decide⟩ ∧
      ¬ CrossingStep false (⟨1, by decide⟩ : CrossingState 1 1) ⟨1, by decide⟩ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

/-- For `sl_1` the web with a wide edge is contractible, so the zero family is a crossing
differential at a crossing of two thin strands. -/
theorem isCrossingDifferential_zero_one (positive : Bool) :
    IsCrossingDifferential ℚ 1 1 1 positive (fun _ _ => 0) := by
  refine ⟨fun t t' h => ⟨⟨fun p x => by simp, fun _ _ x _ =>
    ((crossingWeb 1 1 t').piece ℚ 1 _ _).zero_mem, by simp⟩, fun h₁ h₂ => ?_⟩,
    fun t t' t'' _ _ => ?_⟩
  · exfalso
    cases positive <;> simp [CrossingStep] at h <;> omega
  · simpa using MarkedWeb.Sanity.isNullHomotopic_zero (crossingWeb 1 1 t) ℚ (crossingWeb 1 1 t'')
      1 2

/-- For `sl_2` the zero family is not a crossing differential at a crossing of two thin
strands. -/
theorem not_isCrossingDifferential_zero :
    ¬ IsCrossingDifferential ℚ 2 1 1 true (fun _ _ => 0) := fun h =>
  (h.1 ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide)).2 (by decide) (by decide)
    (MarkedWeb.Sanity.isNullHomotopic_zero (crossingWeb 1 1 ⟨1, by decide⟩) ℚ
      (crossingWeb 1 1 ⟨0, by decide⟩) 2 1)

/-- A non-zero multiple of a crossing differential is one. -/
theorem isCrossingDifferential_smul {k : Type} [Field k] [CharZero k] {N a b : ℕ} {positive : Bool}
    {χ : ∀ t t' : CrossingState a b,
      (crossingWeb a b t).Space k →ₗ[k] (crossingWeb a b t').Space k}
    (h : IsCrossingDifferential k N a b positive χ) {c : k} (hc : c ≠ 0) :
    IsCrossingDifferential k N a b positive (fun t t' => c • χ t t') := by
  have null : ∀ {t t' : CrossingState a b} (e : k)
      {f : (crossingWeb a b t).Space k →ₗ[k] (crossingWeb a b t').Space k} {j : ℤ},
      MarkedWeb.IsNullHomotopic N f j → MarkedWeb.IsNullHomotopic N (e • f) j := by
    rintro t t' e f j ⟨g, hl, hg, rfl⟩
    refine ⟨e • g, fun p x => by
      rw [LinearMap.smul_apply, hl p x, LinearMap.smul_apply, smul_comm], fun ε' j' x hx =>
      Submodule.smul_mem _ _ (hg ε' j' x hx), ?_⟩
    ext x
    simp [smul_add]
  refine ⟨fun t t' hs => ?_, fun t t' t'' hs hs' => ?_⟩
  · obtain ⟨⟨hl, hg, hd⟩, hn⟩ := h.1 t t' hs
    refine ⟨⟨fun p x => by
      rw [LinearMap.smul_apply, hl p x, LinearMap.smul_apply, smul_comm], fun ε' j' x hx =>
      Submodule.smul_mem _ _ (hg ε' j' x hx), ?_⟩, fun h₁ h₂ hnull => hn h₁ h₂ ?_⟩
    · rw [LinearMap.smul_comp, hd, LinearMap.comp_smul]
    · simpa [smul_smul, inv_mul_cancel₀ hc] using null c⁻¹ hnull
  · have e : (c • χ t' t'') ∘ₗ (c • χ t t') = (c * c) • (χ t' t'' ∘ₗ χ t t') := by
      ext x
      simp [smul_smul]
    rw [e]
    exact null _ (h.2 t t' t'' hs hs')

/-- For `sl_2` a positive crossing of two thin strands has a differential: the map from the wide
edge to the two parallel strands, written down on the Koszul generators.  So have its non-zero
multiples. -/
theorem exists_isCrossingDifferential_two (c : ℚ) (hc : c ≠ 0) :
    IsCrossingDifferential ℚ 2 1 1 true (ThinCrossing.differential ℚ) ∧
      IsCrossingDifferential ℚ 2 1 1 true (fun t t' => c • ThinCrossing.differential ℚ t t') :=
  ⟨ThinCrossing.isCrossingDifferential ℚ,
    isCrossingDifferential_smul (ThinCrossing.isCrossingDifferential ℚ) hc⟩

/-- A family is a crossing differential exactly if on the steps it is that of a complex of the
crossing. -/
theorem isCrossingDifferential_iff_crossingMaps {k : Type} [Field k] [CharZero k] {N a b : ℕ}
    {positive : Bool} (χ : ∀ t t' : CrossingState a b,
      (crossingWeb a b t).Space k →ₗ[k] (crossingWeb a b t').Space k) :
    IsCrossingDifferential k N a b positive χ ↔
      ∃ C : CrossingMaps k N a b positive, ∀ t t', CrossingStep positive t t' →
        C.map t t' = χ t t' := by
  constructor
  · intro h
    exact ⟨⟨fun t t' => if CrossingStep positive t t' then χ t t' else 0,
      fun t t' hs => by rw [if_pos hs]; exact (h.1 t t' hs).1, fun t t' hs => if_neg hs,
      fun t t' hs => by rw [if_pos hs]; exact (h.1 t t' hs).2,
      fun t t' t'' hs hs' => by rw [if_pos hs, if_pos hs']; exact h.2 t t' t'' hs hs'⟩,
      fun t t' hs => if_pos hs⟩
  · rintro ⟨C, h⟩
    refine ⟨fun t t' hs => ?_, fun t t' t'' hs hs' => ?_⟩
    · rw [← h t t' hs]
      exact ⟨C.isMorphism t t' hs, C.not_isNullHomotopic t t' hs⟩
    · rw [← h t t' hs, ← h t' t'' hs']
      exact C.isNullHomotopic_comp t t' t'' hs hs'

/-- Every crossing has a complex, for both signs and all colours; that of a positive crossing of
two thin strands for `sl_2` may be taken with the map from the wide edge to the parallel strands
written down on the Koszul generators. -/
theorem exists_crossingMaps :
    (∃ C : CrossingMaps ℚ 2 1 1 true,
      C.map ⟨1, by decide⟩ ⟨0, by decide⟩ =
        ThinCrossing.differential ℚ ⟨1, by decide⟩ ⟨0, by decide⟩) ∧
      ∀ (k : Type) [Field k] [CharZero k] (N a b : ℕ) (positive : Bool),
        Nonempty (CrossingMaps k N a b positive) := by
  refine ⟨?_, fun k _ _ N a b positive => ?_⟩
  · obtain ⟨C, h⟩ := (isCrossingDifferential_iff_crossingMaps _).1
      (ThinCrossing.isCrossingDifferential ℚ)
    exact ⟨C, h _ _ (by decide)⟩
  · obtain ⟨χ, hχ⟩ := exists_isCrossingDifferential k N a b positive
    obtain ⟨C, -⟩ := (isCrossingDifferential_iff_crossingMaps χ).1 hχ
    exact ⟨C⟩

/-- The differential is not free: for `sl_N`, `N` at least `2`, the zero map is no step of a
complex of a crossing of two thin strands. -/
theorem crossingMaps_ne_zero {N : ℕ} (hN : 2 ≤ N) (C : CrossingMaps ℚ N 1 1 true) :
    C.map ⟨1, by decide⟩ ⟨0, by decide⟩ ≠ 0 := fun h => by
  refine C.not_isNullHomotopic ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide) (show 1 + 1 ≤ N by omega)
    (show 1 + 0 ≤ N by omega) ?_
  rw [h]
  exact MarkedWeb.Sanity.isNullHomotopic_zero _ ℚ _ _ _

/-- All complexes of a crossing are one: at each step two of them differ by a non-zero scalar up to
homotopy. -/
theorem crossingMaps_unique {k : Type} [Field k] [CharZero k] {N a b : ℕ} {positive : Bool}
    (C C' : CrossingMaps k N a b positive) {t t' : CrossingState a b}
    (hs : CrossingStep positive t t') :
    ∃ c : kˣ, MarkedWeb.IsNullHomotopic N (C.map t t' - (c : k) • C'.map t t') 1 :=
  exists_unit_sub_smul_isNullHomotopic_of_isMorphism hs (C.isMorphism t t' hs)
    (C'.isMorphism t t' hs) (C.not_isNullHomotopic t t' hs) (C'.not_isNullHomotopic t t' hs)

/-- A complex of a positive crossing has no map upwards and none from a web to itself, and that of
a negative crossing none downwards. -/
theorem crossingMaps_other_components {N : ℕ} (C : CrossingMaps ℚ N 1 1 true)
    (C' : CrossingMaps ℚ N 1 1 false) :
    C.map ⟨0, by decide⟩ ⟨1, by decide⟩ = 0 ∧ C.map ⟨1, by decide⟩ ⟨1, by decide⟩ = 0 ∧
      C'.map ⟨1, by decide⟩ ⟨0, by decide⟩ = 0 :=
  ⟨C.map_eq_zero _ _ (by decide), C.map_eq_zero _ _ (by decide), C'.map_eq_zero _ _ (by decide)⟩

/-- The steps of a complex are linear over the ring of the four corners: the map that takes the
constant coefficient of `e_∅` is no step. -/
theorem crossingMaps_ne_constant (C : CrossingMaps ℚ 2 1 1 true) :
    C.map ⟨1, by decide⟩ ⟨0, by decide⟩ ≠
      LinearMap.smulRight ((MvPolynomial.lcoeff ℚ 0).comp (Finsupp.lapply ∅))
        (Finsupp.single ∅ 1) := fun h => by
  let t : CrossingState 1 1 := ⟨1, by decide⟩
  let p : MvPolynomial (crossingWeb 1 1 t).BoundaryVar ℚ :=
    MvPolynomial.X ⟨0, ⟨0, by decide⟩⟩
  have e := congrArg (fun x => x ∅)
    ((C.isMorphism t ⟨0, by decide⟩ (by decide)).1 p (Finsupp.single ∅ 1))
  rw [h] at e
  simp [p, MarkedWeb.boundaryInclusion] at e
  exact MvPolynomial.X_ne_zero _ e.symm

/-- The conditions determine the maps: two differentials of a crossing differ at each step by a
non-zero scalar up to homotopy. -/
theorem isCrossingDifferential_unique {k : Type} [Field k] [CharZero k] {N a b : ℕ}
    {positive : Bool} {χ χ' : ∀ t t' : CrossingState a b,
      (crossingWeb a b t).Space k →ₗ[k] (crossingWeb a b t').Space k}
    (h : IsCrossingDifferential k N a b positive χ)
    (h' : IsCrossingDifferential k N a b positive χ') {t t' : CrossingState a b}
    (hs : CrossingStep positive t t') :
    ∃ c : kˣ, MarkedWeb.IsNullHomotopic N (χ t t' - (c : k) • χ' t t') 1 :=
  exists_unit_sub_smul_isNullHomotopic_of_isMorphism hs (h.1 t t' hs).1 (h'.1 t t' hs).1
    (h.1 t t' hs).2 (h'.1 t t' hs).2

/-- The map is a specific one: a step of a differential is, up to homotopy and a non-zero scalar,
the morphism that is at the empty set of rows the map of rings of the step, which for a positive
crossing moves one variable from the lower rung to the right middle. -/
theorem exists_stepMap_homotopic {k : Type} [Field k] [CharZero k] {N a b : ℕ} {positive : Bool}
    {χ : ∀ t t' : CrossingState a b,
      (crossingWeb a b t).Space k →ₗ[k] (crossingWeb a b t').Space k}
    (h : IsCrossingDifferential k N a b positive χ) {t t' : CrossingState a b}
    (hs : CrossingStep positive t t') :
    ∃ (f : (crossingWeb a b t).Space k →ₗ[k] (crossingWeb a b t').Space k) (c : kˣ),
      (∀ x, f x ∅ = if positive then downMap k t t' (x ∅) else upMap k t t' (x ∅)) ∧
        MarkedWeb.IsMorphism N f 1 ∧
        MarkedWeb.IsNullHomotopic N (χ t t' - (c : k) • f) 1 := by
  obtain ⟨f, hf⟩ := exists_stepMorphism (K := k) N hs
  obtain ⟨c, hc⟩ := exists_unit_sub_smul_isNullHomotopic_of_isMorphism hs (h.1 t t' hs).1 hf.1
    (h.1 t t' hs).2 (fun hN hN' => not_isNullHomotopic_stepMorphism hs hN hN' hf)
  refine ⟨f, c, fun x => ?_, hf.1, hc⟩
  rw [hf.2.2 x, stepMap]
  split_ifs <;> rfl

/-- An end of a segment: the segment, numbered with the four ends first, and whether it is where the
segment starts. -/
abbrev Dart : Type :=
  Fin 8 × Bool

/-- The number of a segment. -/
def segmentIndex (s : Fin 4 ⊕ Fin 4) : Fin 8 :=
  finSumFinEquiv s

/-- The darts around the vertices of a web with four inner segments, anticlockwise: the segments
that enter, from left to right, and those that leave, from right to left; and around the point at
infinity, to which the four ends run, bottom left, top left, top right, bottom right. -/
def rotation (outs ins : Fin 4 → List (Fin 4 ⊕ Fin 4)) : List (List Dart) :=
  List.ofFn (fun v => (ins v).map (fun s => (segmentIndex s, false)) ++
      (outs v).reverse.map (fun s => (segmentIndex s, true))) ++
    [[(0, true), (2, false), (3, false), (1, true)]]

/-- The next dart of a face: across the segment and on around the vertex there. -/
def faceNext (r : List (List Dart)) (d : Dart) : Dart :=
  match r.find? (fun l : List Dart => l.contains (d.1, !d.2)) with
  | some l => if h : (d.1, !d.2) ∈ l then l.next (d.1, !d.2) h else d
  | none => d

/-- The number of faces of a rotation system. -/
def numFaces (r : List (List Dart)) : ℕ :=
  (Finset.univ.image fun d => (Finset.range 16).image fun i => (faceNext r)^[i] d).card

/-- The orders at the vertices embed the web in a disc with the ends bottom left, top left, top
right, bottom right around it: with the point at infinity there are `5` vertices, `8` edges and
`5` faces, so the Euler characteristic is `2`. -/
theorem planar_crossingWeb :
    numFaces (rotation (crossingWeb 2 3 ⟨2, by decide⟩).outs
      (crossingWeb 2 3 ⟨2, by decide⟩).ins) = 5 := by
  decide +kernel

/-- The maps of a crossing differential are morphisms: the family that takes the constant
coefficient of `e_∅`, which is not linear over the ring of the ends, is none for `sl_2`. -/
theorem not_isCrossingDifferential_constant :
    ¬ IsCrossingDifferential ℚ 2 1 1 true (fun _ _ =>
      LinearMap.smulRight ((MvPolynomial.lcoeff ℚ 0).comp (Finsupp.lapply ∅))
        (Finsupp.single ∅ 1)) := fun h => by
  let t : CrossingState 1 1 := ⟨1, by decide⟩
  let p : MvPolynomial (crossingWeb 1 1 t).BoundaryVar ℚ :=
    MvPolynomial.X ⟨0, ⟨0, by decide⟩⟩
  have e := congrArg (fun x => x ∅)
    ((h.1 t ⟨0, by decide⟩ (by decide)).1.1 p (Finsupp.single ∅ 1))
  simp [p, MarkedWeb.boundaryInclusion] at e
  exact MvPolynomial.X_ne_zero _ e.symm

end CrossingWebSanity

end FoamCat
