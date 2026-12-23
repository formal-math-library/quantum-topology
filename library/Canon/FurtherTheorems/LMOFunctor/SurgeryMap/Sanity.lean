import Canon.FiniteTypeFoundations.FiniteType.Filtration.Sanity
import Canon.FiniteTypeFoundations.JacobiCategory.Strutless.Sanity
import Canon.Lemmas.FiniteTypeFoundations.Realisation.Exists
import Canon.Lemmas.FurtherTheorems.LMOFunctor.DegreeZero
import Canon.Lemmas.FurtherTheorems.LMOFunctor.EmptyRealisation
import Canon.FurtherTheorems.LMOFunctor.ClasperBracket.Sanity
import Canon.FurtherTheorems.LMOFunctor.SurgeryMap
import Canon.Lemmas.Supplements.LMOFunctor.ReversedCores
import Canon.Lemmas.Supplements.LMOFunctor.TopMeridians
import Canon.Lemmas.Supplements.LMOFunctor.Tripod

/-!
# Tests for the surgery map

The class of a diagram:

* The empty diagram has the class of every member, and no other class.
* A diagram whose realisation `C` in `M` is connected has the class of `M - M_C`.
* A diagram without struts has at most one class.

The surgery map:

* A class of cobordisms has at most one surgery map.  A graded linear map that sends every diagram
  to the class of the bracket of one realisation in one member is equal to it.
* It sends a diagram whose realisation `C` in `M` is connected to the class of `M - M_C`, and the
  unit, which is the empty diagram, to the class of every member.
* In degree zero it is an isomorphism.
* Neither the zero map nor the negative of a surgery map is one.

In positive degrees:

* If the cores of all annuli run against the curves of the colours, the bracket has the class of the
  diagram with a sign for each trivalent vertex.
* In the identity cobordism annuli along the meridians of the top surface count as legs with the
  colours of the bottom handles.
* If two leaves of a Y-graph exchange their curves, its bracket changes its sign in degree one, and
  if two leaves follow the same curve, it is zero there.
-/

noncomputable section

namespace FurtherTheorems.LMOFunctor.SurgeryMapSanity

open Clasper FiniteTypeFoundations DiagramSpace Jacobi JacobiSeries JacobiStrutlessSanity

variable {g f : ℕ} {M₀ : LagrangianClass g f}

/-! ### The class of a diagram -/

/-- Value: the empty diagram has the class of every member `c`, and no other class. -/
theorem isBracketClass_empty_iff (c : yGraphClass M₀) {D : Diagram (Fin 0) (Fin 0)}
    {col : Fin 0 → Fin g ⊕ Fin f} {q : YGraded M₀ 0} : IsBracketClass M₀ D col q ↔
      q = Submodule.Quotient.mk ⟨Finsupp.single c 1, Submodule.mem_top⟩ := by
  constructor
  · intro h
    obtain ⟨M, hM⟩ := Quot.exists_rep c.1.1
    obtain ⟨P, C, hC⟩ := exists_isTopologicalRealisation M D col fun l => l.elim0
    obtain ⟨x, hx, rfl⟩ := h c M hM P C hC
    exact congrArg _ (Subtype.ext ((isClasperBracket_iff_eq_single hM hC).1 hx))
  · rintro rfl d M hM P C hC
    exact ⟨⟨Finsupp.single d 1, Submodule.mem_top⟩, (isClasperBracket_iff_eq_single hM hC).2 rfl,
      (Submodule.Quotient.eq _).2 (FurtherTheory.SurgeryBracket.single_sub_single_mem c d)⟩

/-- Value: a diagram with a connected realisation `C` in the member `M` has the class of `M - M_C`,
for the result `M_C` of surgery along `C`. -/
theorem eq_sub_of_isBracketClass {i l : ℕ} {D : Diagram (Fin i) (Fin l)}
    {col : Fin l → Fin g ⊕ Fin f} {q : YGraded M₀ i} (h : IsBracketClass M₀ D col q)
    {c : yGraphClass M₀} {M : Cobordism g f} (hM : Quot.mk _ M = c.1.1) {P : M.InteriorPiece}
    {C : GraphClasper P.space.orientation (∅ : Set P.space.carrier)}
    (hC : IsTopologicalRealisation D col P C) (hc : IsConnected C.carrier) :
    ∃ (U : Set P.space.carrier) (κ : Fin C.numEdges × Bool → ℝ × ℂ → P.space.carrier)
      (N : Cobordism g f) (d : yGraphClass M₀) (x : yFiltration M₀ i), C.IsSurgeryTube U κ ∧
        M.IsSurgeryAlong P κ N ∧ Quot.mk _ N = d.1.1 ∧
        x.1 = Finsupp.single c 1 - Finsupp.single d 1 ∧ q = Submodule.Quotient.mk x := by
  obtain ⟨x, hx, e⟩ := h c M hM P C hC
  obtain ⟨U, κ, N, d, hκ, hN, hd, hx⟩ :=
    (ClasperBracketSanity.isClasperBracket_iff_of_isConnected c hM hc hx.1).1 hx
  exact ⟨U, κ, N, d, x, hκ, hN, hd, hx, e⟩

/-- A diagram without struts has at most one class. -/
theorem eq_of_isBracketClass {i l : ℕ} {D : Diagram (Fin i) (Fin l)} {col : Fin l → Fin g ⊕ Fin f}
    {q q' : YGraded M₀ i} (hD : D.LegsOnVertices) (h : IsBracketClass M₀ D col q)
    (h' : IsBracketClass M₀ D col q') : q = q' := by
  obtain ⟨M, hM⟩ := Quot.exists_rep M₀.1
  let c : yGraphClass M₀ := ⟨M₀, YSurgerySanity.mem_yGraphClass_self _⟩
  obtain ⟨P, C, hC⟩ := exists_isTopologicalRealisation M D col hD
  obtain ⟨x, hx, rfl⟩ := h c M hM P C hC
  obtain ⟨y, hy, rfl⟩ := h' c M hM P C hC
  exact congrArg _ (Subtype.ext (ClasperBracketSanity.eq_of_isClasperBracket hx hy))

/-! ### The surgery map -/

variable {S T : ∀ i : ℕ, strutlessPart ℚ (Fin g ⊕ Fin f) i →ₗ[ℚ] YGraded M₀ i}

/-- The diagrams with `i` trivalent vertices and all legs on them span the part of internal degree
`i`. -/
theorem strutlessPart_le_span (C : Type) (i : ℕ) : strutlessPart ℚ C i ≤ Submodule.span ℚ
    {x | ∃ (l : ℕ) (D : Diagram (Fin i) (Fin l)) (col : Fin l → C),
      D.LegsOnVertices ∧ x = ofDiagram ℚ D col} := by
  classical
  intro x hx
  set W := Submodule.span ℚ {x | ∃ (l : ℕ) (D : Diagram (Fin i) (Fin l)) (col : Fin l → C),
      D.LegsOnVertices ∧ x = ofDiagram ℚ D col}
  have key : ∀ d, ∃ y : degreePart ℚ C d, GradedCompletion.ofHomogeneous _ d y ∈ W ∧
      (y : DiagramSpace ℚ C) = GradedCompletion.component _ d x := by
    obtain ⟨a, rfl⟩ := hx
    intro d
    simp only [yPart, iDegreePart, LinearMap.comp_apply, GradedCompletion.component_mapL]
    refine degreePart_induction (P := fun z => keep ℚ (isSubstantial_stable Set.univ)
      (keep ℚ (vertexCount_stable i) z) ∈ (W.comap (GradedCompletion.ofHomogeneous
        (degreePart ℚ C) d)).map (degreePart ℚ C d).subtype) (GradedCompletion.component_mem d a)
      ?_ (fun n L _ _ G col hn => ?_) (fun u v hu hv => ?_) (fun r u hu => ?_)
    · rw [map_zero, map_zero]
      exact zero_mem _
    · by_cases h1 : Nat.card (Fin n) = i
      · rw [keep_of, if_pos h1, keep_of]
        split_ifs with h2
        · obtain rfl : n = i := by simpa using h1
          refine ⟨⟨of ℚ G col, of_mem_degreePart G col (by simpa)⟩, Submodule.subset_span
            ⟨Fintype.card L, G.map (Equiv.sumCongr (Equiv.prodCongr (Equiv.refl _) (Equiv.refl _))
              (Fintype.equivFin L)), col ∘ (Fintype.equivFin L).symm, ?_, ?_⟩, rfl⟩
          · intro l
            obtain ⟨p, hp⟩ := (isSubstantial_univ_iff G col).mp h2
              ((Fintype.equivFin L).symm l)
            exact ⟨p, congrArg (Equiv.sumCongr _ _) hp⟩
          · rw [ofDiagram_map]
            refine GradedCompletion.ext fun e => ?_
            rw [component_ofDiagram _ _ (d := d) (by simpa using hn.symm),
              GradedCompletion.component_ofHomogeneous, Function.comp_assoc,
              Equiv.symm_comp_self, Function.comp_id]
        · exact zero_mem _
      · rw [keep_of, if_neg h1, map_zero]
        exact zero_mem _
    · simp only [map_add]
      exact add_mem hu hv
    · simp only [map_smul]
      exact Submodule.smul_mem _ r hu
  choose a ha hxa using key
  have : x = ∑ d ∈ Finset.range (2 * i + 1), GradedCompletion.ofHomogeneous _ d (a d) := by
    refine GradedCompletion.ext fun e => ?_
    simp only [map_sum, GradedCompletion.component_ofHomogeneous, hxa, Finset.sum_ite_eq,
      Finset.mem_range]
    split_ifs with h
    · rfl
    · exact component_eq_zero_of_lt hx (by omega)
  rw [this]
  exact sum_mem fun d _ => ha d

/-- A graded linear map which sends every diagram to the class of the bracket of one realisation in
one member `M` is equal to the surgery map. -/
theorem eq_of_realisations (hS : IsSurgeryMap M₀ S) {c : yGraphClass M₀} {M : Cobordism g f}
    (hM : Quot.mk _ M = c.1.1)
    (hT : ∀ (i l : ℕ) (D : Diagram (Fin i) (Fin l)) (col : Fin l → Fin g ⊕ Fin f)
      (a : strutlessPart ℚ (Fin g ⊕ Fin f) i), D.LegsOnVertices → a.1 = ofDiagram ℚ D col →
      ∃ (P : M.InteriorPiece) (C : GraphClasper P.space.orientation (∅ : Set P.space.carrier))
        (x : yFiltration M₀ i), IsTopologicalRealisation D col P C ∧ IsClasperBracket M₀ P C x.1 ∧
          T i a = Submodule.Quotient.mk x) : T = S := by
  funext i
  have h : strutlessPart ℚ (Fin g ⊕ Fin f) i ≤
      (LinearMap.eqLocus (T i) (S i)).map (Submodule.subtype _) := by
    refine (strutlessPart_le_span _ i).trans (Submodule.span_le.2 ?_)
    rintro _ ⟨l, D, col, hD, rfl⟩
    have hm := ofDiagram_mem_strutlessPart (k := ℚ) col hD
    rw [Fintype.card_fin] at hm
    refine ⟨⟨_, hm⟩, ?_, rfl⟩
    obtain ⟨P, C, x, hC, hx, e⟩ := hT i l D col ⟨_, hm⟩ hD rfl
    obtain ⟨y, hy, e'⟩ := hS i l D col ⟨_, hm⟩ rfl c M hM P C hC
    obtain rfl : x = y := Subtype.ext (ClasperBracketSanity.eq_of_isClasperBracket hx hy)
    exact e.trans e'.symm
  refine LinearMap.ext fun a => ?_
  obtain ⟨b, hb, e⟩ := h a.2
  obtain rfl : b = a := Subtype.ext e
  exact hb

/-- **Uniqueness**: a class has at most one surgery map. -/
theorem eq_of_isSurgeryMap (hS : IsSurgeryMap M₀ S) (hT : IsSurgeryMap M₀ T) : T = S := by
  obtain ⟨M, hM⟩ := Quot.exists_rep M₀.1
  let c : yGraphClass M₀ := ⟨M₀, YSurgerySanity.mem_yGraphClass_self _⟩
  refine eq_of_realisations hS (c := c) hM fun i l D col a hD ha => ?_
  obtain ⟨P, C, hC⟩ := exists_isTopologicalRealisation M D col hD
  obtain ⟨x, hx, e⟩ := hT i l D col a ha c M hM P C hC
  exact ⟨P, C, x, hC, hx, e⟩

/-- Value: the unit, which is the empty diagram, goes to the class of every member. -/
theorem apply_one (hS : IsSurgeryMap M₀ S) {a : strutlessPart ℚ (Fin g ⊕ Fin f) 0}
    (ha : a.1 = 1) (c : yGraphClass M₀) :
    S 0 a = Submodule.Quotient.mk ⟨Finsupp.single c 1, Submodule.mem_top⟩ :=
  (isBracketClass_empty_iff c).1 (hS 0 0 _ _ a (ha.trans (ofDiagram_nil Fin.elim0).symm))

/-- Value: the empty diagram has the class of every member `c` and no other class, and so a surgery
map sends the unit there. -/
theorem isBracketClass_iff_and_apply_one (c : yGraphClass M₀) :
    (∀ (D : Diagram (Fin 0) (Fin 0)) (col : Fin 0 → Fin g ⊕ Fin f) (q : YGraded M₀ 0),
      IsBracketClass M₀ D col q ↔
        q = Submodule.Quotient.mk ⟨Finsupp.single c 1, Submodule.mem_top⟩) ∧
    ∀ S : ∀ i : ℕ, strutlessPart ℚ (Fin g ⊕ Fin f) i →ₗ[ℚ] YGraded M₀ i, IsSurgeryMap M₀ S →
      ∀ a : strutlessPart ℚ (Fin g ⊕ Fin f) 0, a.1 = 1 →
        S 0 a = Submodule.Quotient.mk ⟨Finsupp.single c 1, Submodule.mem_top⟩ :=
  ⟨fun _ _ _ => isBracketClass_empty_iff c, fun _ hS _ ha => apply_one hS ha c⟩

/-- Degree zero: a surgery map is there an isomorphism from the multiples of the empty diagram to
the classes of the combinations of members. -/
theorem bijective_apply_zero (hS : IsSurgeryMap M₀ S) : Function.Bijective (S 0) := by
  obtain ⟨e, he⟩ := exists_linearEquiv_yGraded_zero M₀
  let c : yGraphClass M₀ := ⟨M₀, YSurgerySanity.mem_yGraphClass_self _⟩
  suffices h : S 0 = e from h ▸ e.bijective
  refine LinearMap.ext fun a => ?_
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 (strutlessPart_zero_eq_span.le a.2)
  have h1 := strutlessPart_zero_eq_span (g := g) (f := f).ge (Submodule.mem_span_singleton_self _)
  obtain rfl : a = r • ⟨1, h1⟩ := Subtype.ext hr.symm
  rw [map_smul, map_smul, apply_one hS rfl c]
  exact congrArg _ (he _ rfl c).symm

/-- Value: a diagram with a connected realisation `C` in the member `M` goes to the class of
`M - M_C`, for the result `M_C` of surgery along `C`. -/
theorem apply_of_isConnected (hS : IsSurgeryMap M₀ S) {i l : ℕ} {D : Diagram (Fin i) (Fin l)}
    {col : Fin l → Fin g ⊕ Fin f} {a : strutlessPart ℚ (Fin g ⊕ Fin f) i}
    (ha : a.1 = ofDiagram ℚ D col) {c : yGraphClass M₀} {M : Cobordism g f}
    (hM : Quot.mk _ M = c.1.1) {P : M.InteriorPiece}
    {C : GraphClasper P.space.orientation (∅ : Set P.space.carrier)}
    (hC : IsTopologicalRealisation D col P C) (hc : IsConnected C.carrier) :
    ∃ (U : Set P.space.carrier) (κ : Fin C.numEdges × Bool → ℝ × ℂ → P.space.carrier)
      (N : Cobordism g f) (d : yGraphClass M₀) (x : yFiltration M₀ i), C.IsSurgeryTube U κ ∧
        M.IsSurgeryAlong P κ N ∧ Quot.mk _ N = d.1.1 ∧
        x.1 = Finsupp.single c 1 - Finsupp.single d 1 ∧ S i a = Submodule.Quotient.mk x :=
  eq_sub_of_isBracketClass (hS i l D col a ha) hM hC hc

/-- Non-example: the negative of a surgery map. -/
theorem not_isSurgeryMap_neg (hS : IsSurgeryMap M₀ S) : ¬ IsSurgeryMap M₀ fun i => -S i :=
  fun h => by
    have h1 := ofDiagram_mem_strutlessPart (k := ℚ) (G := Diagram.nil (Fin 0) (Fin 0))
      (Fin.elim0 : Fin 0 → Fin g ⊕ Fin f) fun l => l.elim0
    rw [ofDiagram_nil, Fintype.card_fin] at h1
    let c : yGraphClass M₀ := ⟨M₀, YSurgerySanity.mem_yGraphClass_self _⟩
    have e := apply_one h (a := ⟨1, h1⟩) rfl c
    rw [LinearMap.neg_apply, apply_one hS rfl c, neg_eq_iff_add_eq_zero, ← two_smul ℚ,
      smul_eq_zero, FiltrationSanity.mk_eq_zero_iff] at e
    exact e.elim two_ne_zero (FiltrationSanity.single_notMem c 0)

/-- Non-example: the zero map. -/
theorem not_isSurgeryMap_zero : ¬ IsSurgeryMap M₀ fun _ => 0 := fun h =>
  not_isSurgeryMap_neg h (by simpa using h)

end FurtherTheorems.LMOFunctor.SurgeryMapSanity

namespace Supplements.SurgeryMapTest

open Clasper FiniteTypeFoundations Jacobi JacobiSeries JacobiStrutlessSanity
  FurtherTheorems.LMOFunctor

variable {g f i l : ℕ} {M₀ : LagrangianClass g f}
  {S : ∀ i : ℕ, strutlessPart ℚ (Fin g ⊕ Fin f) i →ₗ[ℚ] YGraded M₀ i}

/-- **Struts**: a diagram in which an edge joins two legs has no topological realisation, so nothing
is asked of its class. -/
theorem isBracketClass_of_not_legsOnVertices {D : Diagram (Fin i) (Fin l)} (hD : ¬ D.LegsOnVertices)
    (col : Fin l → Fin g ⊕ Fin f) (q : YGraded M₀ i) : IsBracketClass M₀ D col q :=
  fun _ _ _ _ _ ⟨_, _, _, hC⟩ => absurd hC.1 hD

/-! ### Positive degrees -/

/-- **The sense of the cores**: every member `M` has a graph clasper of the shape of the diagram `D`
whose cores all run against the curves of the colours, and its bracket has the class of `D` with a
sign for each of the `i` trivalent vertices. -/
theorem exists_reversed (hS : IsSurgeryMap M₀ S) {D : Diagram (Fin i) (Fin l)}
    (hD : D.LegsOnVertices) {col : Fin l → Fin g ⊕ Fin f}
    {a : strutlessPart ℚ (Fin g ⊕ Fin f) i} (ha : a.1 = ofDiagram ℚ D col) {c : yGraphClass M₀}
    {M : Cobordism g f} (hM : Quot.mk _ M = c.1.1) :
    ∃ (P : M.InteriorPiece) (C : GraphClasper P.space.orientation (∅ : Set P.space.carrier))
      (x : yFiltration M₀ i),
      FurtherTheory.IsThickening D (fun l t => colourCurve (col l) (-t)) P C ∧
        IsClasperBracket M₀ P C x.1 ∧ Submodule.Quotient.mk x = (-1 : ℚ) ^ i • S i a := by
  obtain ⟨P, C, hC⟩ := exists_isThickening_reversed M col hD
  obtain ⟨x, hx, h⟩ := exists_isClasperBracket_of_reversed hS ha hM hC
  exact ⟨P, C, x, hC, hx, h⟩

/-- **The kinds of the leaves**: in the identity cobordism the annuli along the meridians `α_k` of
the top surface count as legs with the colours `k⁻` of the bottom handles. -/
theorem exists_topMeridian {M₀ : LagrangianClass g g}
    {S : ∀ i : ℕ, strutlessPart ℚ (Fin g ⊕ Fin g) i →ₗ[ℚ] YGraded M₀ i} (hS : IsSurgeryMap M₀ S)
    {D : Diagram (Fin i) (Fin l)} (hD : D.LegsOnVertices) (k : Fin l → Fin g)
    {a : strutlessPart ℚ (Fin g ⊕ Fin g) i} (ha : a.1 = ofDiagram ℚ D fun l => .inr (k l))
    {c : yGraphClass M₀} (hM : Quot.mk _ (Cobordism.identity g) = c.1.1) :
    ∃ (P : (Cobordism.identity g).InteriorPiece)
      (C : GraphClasper P.space.orientation (∅ : Set P.space.carrier)) (x : yFiltration M₀ i),
      FurtherTheory.IsThickening D
        (fun l t => modelTop g g ⟨meridianPoint (k l) t, meridianPoint_mem (k l) t⟩) P C ∧
        IsClasperBracket M₀ P C x.1 ∧ S i a = Submodule.Quotient.mk x := by
  obtain ⟨P, C, hC, hC'⟩ := exists_isTopologicalRealisation_topMeridian hD k
  obtain ⟨x, hx, h⟩ := hS i l D _ a ha c _ hM P C hC
  exact ⟨P, C, x, hC', hx, h⟩

section YGraphs

variable {col : Fin 3 → Fin g ⊕ Fin f} {c c' : yGraphClass M₀} {M M' : Cobordism g f}
  {P : M.InteriorPiece} {P' : M'.InteriorPiece}
  {C : GraphClasper P.space.orientation (∅ : Set P.space.carrier)}
  {C' : GraphClasper P'.space.orientation (∅ : Set P'.space.carrier)} {x x' : yGraphClass M₀ →₀ ℚ}

/-- The value at a coloured tripod is the class of the bracket of a Y-graph that realises it. -/
theorem exists_apply_tripod (hS : IsSurgeryMap M₀ S) (hM : Quot.mk _ M = c.1.1)
    (hC : IsTopologicalRealisation Diagram.tripod col P C) (hx : IsClasperBracket M₀ P C x) :
    ∃ (a : strutlessPart ℚ (Fin g ⊕ Fin f) 1) (y : yFiltration M₀ 1),
      a.1 = ofDiagram ℚ Diagram.tripod col ∧ y.1 = x ∧ S 1 a = Submodule.Quotient.mk y := by
  have hD : Diagram.tripod.LegsOnVertices := let ⟨_, _, _, hD, _⟩ := hC; hD
  have hm := ofDiagram_mem_strutlessPart (k := ℚ) (G := Diagram.tripod) col hD
  obtain ⟨y, hy, e⟩ := hS 1 3 Diagram.tripod col ⟨_, hm⟩ rfl c M hM P C hC
  exact ⟨_, y, rfl, ClasperBracketSanity.eq_of_isClasperBracket hy hx, e⟩

/-- **Exchanged colours**: if two leaves of a Y-graph exchange their curves, the bracket changes its
sign in degree one. -/
theorem add_mem_of_swap (hS : IsSurgeryMap M₀ S) {i j : Fin 3} (hij : i ≠ j)
    (hM : Quot.mk _ M = c.1.1) (hM' : Quot.mk _ M' = c'.1.1)
    (hC : IsTopologicalRealisation Diagram.tripod col P C)
    (hC' : IsTopologicalRealisation Diagram.tripod (col ∘ Equiv.swap i j) P' C')
    (hx : IsClasperBracket M₀ P C x) (hx' : IsClasperBracket M₀ P' C' x') :
    x + x' ∈ yFiltration M₀ 2 := by
  obtain ⟨a, y, ha, rfl, e⟩ := exists_apply_tripod hS hM hC hx
  obtain ⟨a', y', ha', rfl, e'⟩ := exists_apply_tripod hS hM' hC' hx'
  have h : a + a' = 0 := Subtype.ext (by
    rw [Submodule.coe_add, ha, ha', LMOFunctor.ofDiagram_tripod_comp, Equiv.Perm.sign_swap hij]
    simp)
  have h0 : S 1 a + S 1 a' = 0 := by rw [← map_add, h, map_zero]
  exact (FiltrationSanity.mk_eq_zero_iff (y + y')).1 ((congrArg₂ (· + ·) e e').symm.trans h0)

/-- **Equal colours**: the bracket of a Y-graph two of whose leaves follow the same curve is zero in
degree one. -/
theorem mem_of_not_injective (hS : IsSurgeryMap M₀ S) (hcol : ¬ Function.Injective col)
    (hM : Quot.mk _ M = c.1.1) (hC : IsTopologicalRealisation Diagram.tripod col P C)
    (hx : IsClasperBracket M₀ P C x) : x ∈ yFiltration M₀ 2 := by
  obtain ⟨a, y, ha, rfl, e⟩ := exists_apply_tripod hS hM hC hx
  obtain rfl : a = 0 := Subtype.ext (ha.trans (LMOFunctor.ofDiagram_tripod_eq_zero_iff.2 hcol))
  exact (FiltrationSanity.mk_eq_zero_iff y).1 (e.symm.trans (map_zero _))

end YGraphs

end Supplements.SurgeryMapTest

end
