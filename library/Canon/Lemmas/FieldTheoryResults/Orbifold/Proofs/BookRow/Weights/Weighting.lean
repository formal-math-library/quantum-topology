/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.Weights.BookLegs
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.GluedWeights
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.OwnerWeights
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Assembly.BindingClasses
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Layering.LowerClasses
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Comparison.BookTransfer

/-!
# A weighting of the system of a book

Every class of edges off the binding is the new diagonal of one flip and the old diagonal of one
flip, so one unit at each diagonal of each flip is the weight two there.  A class on the binding
is met by an edge of the row at rest; two units there are a weight at a triangle of this row,
which the book absorbs.  So the book of this weighting is the book of the weighted flips, followed
by the weights of the binding at the triangles of the row.

## Main definitions

* `FieldTheoryResults.Orbifold.pageFlips`: the weighted coupons of the flips.
* `FieldTheoryResults.Orbifold.bindingExponent`: the weights of chosen edges of the row on the binding.
* `FieldTheoryResults.Orbifold.bindingWeight`: the endomorphisms of the triangles with these weights.

## Main results

* `FieldTheoryResults.Orbifold.exists_bookWeighting`: the weighting and its operator.
-/

open Set Function CategoryTheory MonoidalCategory
open DefectTQFT DefectTQFT.TetraSystem DefectTQFT.SurgeryHQFT DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.SurgeryHQFT.OpenBook.Stages
open scoped Manifold ContDiff

universe w' v' w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

/-- One unit at the old and one at the new diagonal of a flip. -/
def pageExponent (ρ : Equiv.Perm (Fin 4)) : Fin 4 → Fin 4 → ℕ :=
  edgeExponent (min (ρ 1) (ρ 3)) (max (ρ 1) (ρ 3)) 1 +
    edgeExponent (min (ρ 0) (ρ 2)) (max (ρ 0) (ρ 2)) 1

/-- The corner opposite the edge of the region `a`, and the region of a corner. -/
def legCorner : Fin 3 → Fin 3 :=
  ![1, 0, 2]

/-- Corners and regions correspond both ways. -/
theorem legCorner_legCorner : ∀ a, legCorner (legCorner a) = a := by
  decide

/-- The ends of the side opposite the corner of a region. -/
theorem legCorner_succAbove : ∀ a, (legCorner a).succAbove 0 = ![0, 1, 0] a ∧
    (legCorner a).succAbove 1 = ![2, 2, 1] a := by
  decide

/-- The exponents `x` at the regions of one face. -/
def faceExponent (i : Fin 4) (x : Fin 3 → ℕ) : Fin 4 → Fin 4 → ℕ :=
  faceEdgeExponent i 0 (x 0) + faceEdgeExponent i 1 (x 1) + faceEdgeExponent i 2 (x 2)

/-! ### The coupons -/

section Coupons

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} (D : SpecialOrbifoldDatum k θ)

/-- Commuting endomorphisms on one leg are their product there. -/
theorem insertOnLeg_insertOnLeg (ε : ℤˣ) (f : Fin 4) {g g' : End D.T} (h : Commute g g')
    (x : D.T ⊗ D.T ⟶ D.T ⊗ D.T) :
    insertOnLeg D ε f g (insertOnLeg D ε f g' x) = insertOnLeg D ε f (g * g' : End D.T) x := by
  have h₁ : (g' ≫ g : D.T ⟶ D.T) = (g * g' : End D.T) := rfl
  have h₂ : (g ≫ g' : D.T ⟶ D.T) = (g * g' : End D.T) := h.symm
  simp only [insertOnLeg]
  split_ifs
  · rw [Category.assoc, ← comp_whiskerRight, h₁]
  · rw [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, h₁]
  · rw [← Category.assoc, ← comp_whiskerRight, h₂]
  · rw [← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, h₂]

/-- **The exponents at a face are the weights of a line on its leg.** -/
theorem datumCoupon_add_face (p : Bool) (i : Fin 4) (x : Fin 3 → ℕ)
    (m : Fin 4 → Fin 4 → ℕ) :
    datumCoupon D p (m + faceExponent i x) = insertOnLeg D (if p then -1 else 1) i.rev
      (lineWeight D x : End D.T) (datumCoupon D p m) := by
  have hc : ∀ a b, Commute (regionWeight D a ^ x a) (regionWeight D b ^ x b) := fun a b =>
    (regionWeight_commute D a b).pow_pow _ _
  rw [faceExponent, ← add_assoc, ← add_assoc, datumCoupon_add_faceEdge, datumCoupon_add_faceEdge,
    datumCoupon_add_faceEdge, insertOnLeg_insertOnLeg D _ _ (hc 2 1),
    insertOnLeg_insertOnLeg D _ _ ((hc 2 0).mul_left (hc 1 0))]
  refine congrArg (fun g : End D.T => insertOnLeg D _ _ g _) ?_
  rw [lineWeight, ((hc 2 1).eq), mul_assoc, (hc 2 0).eq, ← mul_assoc, (hc 1 0).eq]

/-- **A coupon that absorbs endomorphisms** has them on the legs of the two lower faces. -/
theorem absorbCoupon_eq_insertOnLeg (ρ : Equiv.Perm (Fin 4)) (P : Bool) (h : Bool → End D.T)
    (t : D.T ⊗ D.T ⟶ D.T ⊗ D.T) :
    absorbCoupon ρ P h t = insertOnLeg D (if P then -1 else 1) (lowerFace ρ true).rev (h true)
      (insertOnLeg D (if P then -1 else 1) (lowerFace ρ false).rev (h false) t) := by
  have hne : legTop (if P then -1 else 1) (lowerFace ρ false).rev ≠
        legTop (if P then -1 else 1) (lowerFace ρ true).rev ∨
      legPos (lowerFace ρ false).rev ≠ legPos (lowerFace ρ true).rev := by
    have key : ∀ (P : Bool) (i j : Fin 4), i ≠ j →
        legTop (if P then -1 else 1) i.rev ≠ legTop (if P then -1 else 1) j.rev ∨
          legPos i.rev ≠ legPos j.rev := by decide
    exact key P _ _ fun e => Bool.false_ne_true (lowerFace_injective ρ e)
  simp only [absorbCoupon, legValue, lineLeg]
  rcases Bool.eq_false_or_eq_true (legTop (if P then -1 else 1) (lowerFace ρ false).rev)
    with a | a <;>
  rcases Bool.eq_false_or_eq_true (legTop (if P then -1 else 1) (lowerFace ρ true).rev)
    with b | b <;>
  rcases (show legPos (lowerFace ρ false).rev = 0 ∨ legPos (lowerFace ρ false).rev = 1 by omega)
    with c | c <;>
  rcases (show legPos (lowerFace ρ true).rev = 0 ∨ legPos (lowerFace ρ true).rev = 1 by omega)
    with d | d <;>
  first
    | (simp [a, b, c, d] at hne; done)
    | simp [a, b, c, d, insertOnLeg, MonoidalCategory.tensorHom_def,
        whisker_exchange, whisker_exchange_assoc]

variable {n : ℕ} (w : List (Fin (n - 1) × Bool))

/-- **The weighted coupons of the flips**: `ψ` once at each diagonal. -/
def pageFlips (j : Fin (bookFlips w).length) : D.T ⊗ D.T ⟶ D.T ⊗ D.T :=
  datumCoupon D (bookFlips w)[j].positive (pageExponent (bookFlips w)[j].order)

/-- The exponents at a triangle that is still kept. -/
def keptExponent (x : Fin (4 * (n + 1)) → Fin 3 → ℕ)
    (L : List (Flip (Model.Vertex n) (4 * (n + 1)))) (m : ℕ) (i : Fin (4 * (n + 1))) :
    Fin 3 → ℕ :=
  if IsKept L m i then x i else 0

/-- The exponents `x` at the triangles of the row at the faces of the flips that take them
first, with those of the diagonals. -/
def bookExponent (x : Fin (4 * (n + 1)) → Fin 3 → ℕ) (j : Fin (bookFlips w).length) :
    Fin 4 → Fin 4 → ℕ :=
  pageExponent (bookFlips w)[j].order +
    faceExponent (lowerFace (bookFlips w)[j].order false)
      (keptExponent x (bookFlips w) j ((bookFlips w)[j].pair false)) +
    faceExponent (lowerFace (bookFlips w)[j].order true)
      (keptExponent x (bookFlips w) j ((bookFlips w)[j].pair true))

/-- **These exponents are absorbed weights of the lines.** -/
theorem datumCoupon_bookExponent (x : Fin (4 * (n + 1)) → Fin 3 → ℕ)
    (j : Fin (bookFlips w).length) :
    datumCoupon D (bookFlips w)[j].positive (bookExponent w x j) =
      bookAbsorb (fun i => lineWeight D (x i)) (pageFlips D w) j := by
  have hv : ∀ i, lineWeight D (keptExponent x (bookFlips w) j i) =
      keptValue (α := End D.T) (fun i => lineWeight D (x i)) (bookFlips w) j i := fun i => by
    simp only [keptExponent, keptValue]
    split_ifs
    · rfl
    · exact lineWeight_zero D
  rw [bookExponent, datumCoupon_add_face, datumCoupon_add_face, hv, hv, bookAbsorb,
    absorbCoupon_eq_insertOnLeg]
  rfl

end Coupons

/-! ### The shares of the classes -/

section Shares

variable {W : Type} [TopologicalSpace W] {B : Set W}

/-- The share of a sum of exponents. -/
theorem centreShareAt_add (T : TetraSystem W B) (e e' : Fin 4 → Fin 4 → ℕ) (t : Fin T.card)
    (p : W) : centreShareAt T (e + e') t p = centreShareAt T e t p + centreShareAt T e' t p := by
  simp only [centreShareAt, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  split_ifs <;> rfl

/-- The share of exponents and of those at two faces, over all tetrahedra. -/
theorem centreShare_add_add (T : TetraSystem W B) (E : Fin T.card → Fin 4 → Fin 4 → ℕ)
    (F : Fin T.card → Bool → Fin 4 → Fin 4 → ℕ) (p : W) :
    centreShare T (fun t => E t + F t false + F t true) p =
      (∑ t, centreShareAt T (E t) t p) + ∑ t, ∑ c, centreShareAt T (F t c) t p := by
  rw [centreShare, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [centreShareAt_add, centreShareAt_add, Fintype.sum_bool]
  omega

open Classical in
/-- The share of the exponent at one edge. -/
theorem centreShareAt_edgeExponent (T : TetraSystem W B) {a b : Fin 4} (hab : a < b) (q : ℕ)
    (t : Fin T.card) (p : W) :
    centreShareAt T (edgeExponent a b q) t p = if T.edgeCentre t a b = p then q else 0 := by
  rw [centreShareAt, Finset.sum_eq_single (a, b)]
  · simp [edgeExponent, hab]
  · intro c _ hc
    have : ¬(c.1 = a ∧ c.2 = b) := fun h => hc (Prod.ext h.1 h.2)
    simp [edgeExponent, this]
  · simp

open Classical in
/-- The share of the exponents at the regions of a face. -/
theorem centreShareAt_faceExponent (T : TetraSystem W B) (t : Fin T.card) (i : Fin 4)
    (x : Fin 3 → ℕ) (p : W) :
    centreShareAt T (faceExponent i x) t p =
      ∑ a, if T.sideCentre (t, i) (legCorner a) = p then x a else 0 := by
  have h : ∀ a, centreShareAt T (faceEdgeExponent i a (x a)) t p =
      if T.sideCentre (t, i) (legCorner a) = p then x a else 0 := fun a => by
    rw [faceEdgeExponent_eq, ← (legCorner_succAbove a).1, ← (legCorner_succAbove a).2,
      centreShareAt_edgeExponent T
        (Fin.strictMono_succAbove i (Fin.strictMono_succAbove _ Fin.zero_lt_one))]
    rfl
  rw [faceExponent, centreShareAt_add, centreShareAt_add, h, h, h, Fin.sum_univ_three]

variable {W' : Type} [TopologicalSpace W'] {B' : Set W'}

/-- Shares move with a homeomorphism. -/
theorem centreShare_map (T : TetraSystem W B) (e : W ≃ₜ W') (he : e '' B = B')
    (u : Fin T.card → Fin 4 → Fin 4 → ℕ) (p : W) :
    centreShare (T.map e he) u (e p) = centreShare T u p := by
  classical
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun c _ => ?_
  exact if_congr (and_congr_right fun _ => e.injective.eq_iff) rfl rfl

end Shares

/-! ### The book -/

section Book

variable {n : ℕ} {Y : Type v'} [TopologicalSpace Y] {y₀ : Y} {G : Type w'} [Group G]
  {φ : FundamentalGroup.Concat Y y₀ ≃* G} {M : Type} [TopologicalSpace M] [T2Space M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold J ∞ M]
  {w : List (Fin (n - 1) × Bool)} {t₀ : Fin n → G}
  {d : ReshetikhinTuraev.Component w → G} {o : Manifold.Orientation J M} {g₀ : C(M, Y)}
  (P : Presentation φ w t₀ d o g₀) {Cs : Fin (bookLayering w).flips → Set (page n)}
  {h : ℕ → page n → ℝ}
  (hh : IsHeights (fun j => (bookLayering w).quad j '' innerSquare) Cs h) {B : Set M} (hB : B = ∅)

variable (w) in
open Classical in
/-- **Two units at each chosen edge**: the exponents at the regions of the triangles of the row
at rest for one edge `r z` on the binding in each class `z`. -/
def bindingExponent (r : Fin 6 ⊕ (ReshetikhinTuraev.Component w × Bool) → Fin 6 ⊕ (Fin n × Bool))
    (i : Fin (4 * (n + 1))) (a : Fin 3) : ℕ :=
  ∑ z, if number n (boundEdge n (r z)).1 = i ∧ legCorner (boundEdge n (r z)).2 = a then 2 else 0

/-- Distinct flips that take one triangle first are one flip and take it at one place. -/
theorem pair_inj_of_isKept {j j' : Fin (bookFlips w).length} {c c' : Bool}
    (hj : IsKept (bookFlips w) j ((bookFlips w)[j].pair c))
    (hj' : IsKept (bookFlips w) j' ((bookFlips w)[j'].pair c'))
    (e : (bookFlips w)[j].pair c = (bookFlips w)[j'].pair c') : j = j' ∧ c = c' := by
  have lt : ∀ {a b : Fin (bookFlips w).length} {ca cb : Bool}, a < b →
      IsKept (bookFlips w) b ((bookFlips w)[b].pair cb) →
      (bookFlips w)[a].pair ca ≠ (bookFlips w)[b].pair cb := fun {a b ca cb} hab hk =>
    hk _ (List.mem_take_iff_getElem.2 ⟨a, by omega, rfl⟩) ca
  rcases lt_trichotomy j j' with hlt | heq | hlt
  · exact absurd e (lt hlt hj')
  · subst heq
    refine ⟨rfl, ?_⟩
    have hp := (bookLayering w).pair_ne j
    cases c <;> cases c'
    exacts [rfl, absurd e hp, absurd e.symm hp, rfl]
  · exact absurd e.symm (lt hlt hj)

/-- Every triangle is taken first by a flip. -/
theorem exists_isKept_pair (i : Fin (4 * (n + 1))) :
    ∃ (j : Fin (bookFlips w).length) (c : Bool),
      IsKept (bookFlips w) j i ∧ (bookFlips w)[j].pair c = i := by
  classical
  have hex : ∃ m, ∃ hm : m < (bookFlips w).length, ∃ c, (bookFlips w)[m].pair c = i := by
    obtain ⟨f, hf, c, hc⟩ := exists_pair w i
    obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hf
    exact ⟨m, hm, c, hc⟩
  obtain ⟨hm, c, hc⟩ := Nat.find_spec hex
  refine ⟨⟨_, hm⟩, c, fun f hf c' e => ?_, hc⟩
  obtain ⟨m', hm', rfl⟩ := List.mem_take_iff_getElem.1 hf
  exact Nat.find_min hex (lt_of_lt_of_le hm' (min_le_left _ _)) ⟨_, c', e⟩

/-- A sum over the first takings of the triangles is one over the triangles. -/
theorem sum_firstTaken (G : Fin (4 * (n + 1)) → ℕ) :
    (∑ j : Fin (bookFlips w).length, ∑ c : Bool,
      if IsKept (bookFlips w) j ((bookFlips w)[j].pair c) then G ((bookFlips w)[j].pair c) else 0) =
      ∑ i, G i := by
  rw [← Fintype.sum_prod_type', ← Finset.sum_filter]
  refine Finset.sum_bij (fun jc _ => (bookFlips w)[jc.1].pair jc.2) (fun _ _ => Finset.mem_univ _)
    (fun a ha b hb e => ?_) (fun i _ => ?_) fun _ _ => rfl
  · obtain ⟨h₁, h₂⟩ :=
      pair_inj_of_isKept (Finset.mem_filter.1 ha).2 (Finset.mem_filter.1 hb).2 e
    exact Prod.ext h₁ h₂
  · obtain ⟨j, c, hk, hc⟩ := exists_isKept_pair (w := w) i
    subst hc
    exact ⟨(j, c), Finset.mem_filter.2 ⟨Finset.mem_univ _, hk⟩, rfl⟩

include hh hB in
/-- A triangle's first face has the sides of the row. -/
theorem sideCentre_first {j : Fin (bookFlips w).length} {c : Bool} {i : Fin (4 * (n + 1))}
    (hk : IsKept (bookFlips w) j i) (hc : (bookFlips w)[j].pair c = i) (m : Fin 3) :
    (P.system hh hB).sideCentre (j, lowerFace (bookFlips w)[j].order c) m =
      P.rowMap i (edgeMiddle (m.succAbove 0) (m.succAbove 1)) := by
  set L := (bookLayering w).withHeights hh
  have hf := P.isBookMap_bookMap
  have ha : L.AtFace 0 i (j, lowerFace (L.order j) c) :=
    Or.inl (Or.inl ⟨c, rfl, hc, Nat.zero_le _, fun l _ hl b =>
      hk _ (List.mem_take_iff_getElem.2 ⟨l, by exact lt_min hl l.isLt, rfl⟩) b⟩)
  refine (congrFun (L.sideCentre_atFace hf (Nat.zero_le _) ha) m).trans ?_
  show P.bookMap (L.tri 0 i _, L.stageHeight 0 _) = _
  refine Eq.trans (congrArg (fun s => P.bookMap (L.tri 0 i _, s)) (Subtype.ext ?_))
    (P.bookMap_zero _)
  exact (L.stageHeight_coe (Nat.zero_le _) _).trans (L.height_zero _)

include hh hB in
open Classical in
/-- **The share of the weights of the binding.** -/
theorem share_binding
    (r : Fin 6 ⊕ (ReshetikhinTuraev.Component w × Bool) → Fin 6 ⊕ (Fin n × Bool)) (p : M) :
    (∑ j : Fin (bookFlips w).length, ∑ c : Bool,
      centreShareAt (P.system hh hB) (faceExponent (lowerFace (bookFlips w)[j].order c)
        (keptExponent (bindingExponent w r) (bookFlips w) j
          ((bookFlips w)[j].pair c))) j p) =
      ∑ z, if P.bindingCentre (r z) = p then 2 else 0 := by
  let G : Fin (4 * (n + 1)) → ℕ := fun i => ∑ a,
    if P.rowMap i (edgeMiddle ((legCorner a).succAbove 0) ((legCorner a).succAbove 1)) = p
    then bindingExponent w r i a else 0
  have hterm : ∀ (j : Fin (bookFlips w).length) (c : Bool),
      centreShareAt (P.system hh hB) (faceExponent (lowerFace (bookFlips w)[j].order c)
        (keptExponent (bindingExponent w r) (bookFlips w) j
          ((bookFlips w)[j].pair c))) j p =
        if IsKept (bookFlips w) j ((bookFlips w)[j].pair c) then G ((bookFlips w)[j].pair c)
        else 0 := fun j c => by
    refine (centreShareAt_faceExponent _ _ _ _ _).trans ?_
    simp only [keptExponent]
    split_ifs with hk
    · exact Finset.sum_congr rfl fun a _ => by rw [sideCentre_first P hh hB hk rfl]
    · simp
  simp only [hterm]
  rw [sum_firstTaken G]
  have hG : ∀ i, G i = ∑ z, ∑ a, if number n (boundEdge n (r z)).1 = i ∧
      legCorner (boundEdge n (r z)).2 = a ∧ P.bindingCentre (r z) = p then 2 else 0 := fun i => by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hb : ∀ z, number n (boundEdge n (r z)).1 = i ∧ legCorner (boundEdge n (r z)).2 = a →
        P.rowMap i (edgeMiddle ((legCorner a).succAbove 0) ((legCorner a).succAbove 1)) =
          P.bindingCentre (r z) := by
      rintro z ⟨rfl, rfl⟩
      rw [legCorner_legCorner]
      rfl
    rw [bindingExponent]
    split_ifs with hp
    · refine Finset.sum_congr rfl fun z _ => ?_
      exact if_congr ⟨fun h => ⟨h.1, h.2, (hb z h).symm.trans hp⟩, fun h => ⟨h.1, h.2.1⟩⟩ rfl rfl
    · refine (Finset.sum_eq_zero fun z _ => if_neg fun h => hp ?_).symm
      exact (hb z ⟨h.1, h.2.1⟩).trans h.2.2
  simp only [hG]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp [ite_and]

include hh hB in
open Classical in
/-- **The share of the diagonals**: two off the binding and none on it. -/
theorem share_diagonals {p : M} (hp : p ∈ (P.system hh hB).edgeCentres) :
    (∑ j : Fin (bookFlips w).length,
      centreShareAt (P.system hh hB) (pageExponent (bookFlips w)[j].order) j p) =
      if ∃ y, P.bindingCentre y = p then 0 else 2 := by
  set L := (bookLayering w).withHeights hh
  have hf := P.isBookMap_bookMap
  have hterm : ∀ j : Fin L.flips,
      centreShareAt (P.system hh hB) (pageExponent (L.order j)) j p =
        (if L.lowerDiagCentre hf j = p then 1 else 0) +
          if L.diagCentre hf j = p then 1 else 0 := fun j => by
    have hmid : ∀ a b : Fin 4, (P.system hh hB).edgeCentre j (min a b) (max a b) =
        L.cellMap hf j (edgeMiddle a b) := fun a b => by
      rcases le_total a b with h | h
      · rw [min_eq_left h, max_eq_right h]; rfl
      · rw [min_eq_right h, max_eq_left h]
        exact congrArg (L.cellMap hf j) (edgeMiddle_comm _ _)
    refine (centreShareAt_add _ _ _ _ _).trans (congrArg₂ (· + ·) ?_ ?_)
    · refine (centreShareAt_edgeExponent _ (min_lt_max.2 ((L.order j).injective.ne (by decide)))
        _ _ _).trans (if_congr ?_ rfl rfl)
      exact Eq.congr_left (hmid _ _)
    · refine (centreShareAt_edgeExponent _ (min_lt_max.2 ((L.order j).injective.ne (by decide)))
        _ _ _).trans (if_congr ?_ rfl rfl)
      exact Eq.congr_left (hmid _ _)
  refine (Finset.sum_congr rfl fun j _ => hterm j).trans (Finset.sum_add_distrib.trans ?_)
  by_cases hy : ∃ y, P.bindingCentre y = p
  · rw [if_pos hy]
    obtain ⟨y, rfl⟩ := hy
    have hmem : P.bindingCentre y ∈ P.bookMap '' ((innerPage n)ᶜ ×ˢ univ) :=
      ⟨(boundMiddle w y, 0), ⟨boundMiddle_notMem w y, mem_univ _⟩, P.bookMap_zero _⟩
    refine congrArg₂ (· + ·) (Finset.sum_eq_zero fun j _ => if_neg fun e => ?_)
      (Finset.sum_eq_zero fun j _ => if_neg fun e => ?_)
    · exact L.lowerDiagCentre_notMem hf j (by rw [e]; exact hmem)
    · exact L.diagCentre_notMem hf j (by rw [e]; exact hmem)
  · rw [if_neg hy]
    obtain ⟨t, a, b, hab, rfl⟩ := (P.system hh hB).mem_edgeCentres.1 hp
    have hoff : (P.system hh hB).edgeCentre t a b ∉ P.bookMap '' ((innerPage n)ᶜ ×ˢ univ) :=
      fun hm => hy (P.exists_bindingCentre_eq hh hB hab hm)
    have hgl : (L.system hf).IsGlued := P.isGlued_system hh hB
    obtain ⟨j₁, hj₁⟩ := L.exists_diagCentre_eq hf hgl hab hoff
    have hlow : ∀ j, min (L.order j 1) (L.order j 3) < max (L.order j 1) (L.order j 3) := fun j =>
      min_lt_max.2 ((L.order j).injective.ne (by decide))
    have hlc : ∀ j : Fin L.flips, (L.system hf).edgeCentre j (min (L.order j 1) (L.order j 3))
        (max (L.order j 1) (L.order j 3)) = L.lowerDiagCentre hf j := fun j => by
      rcases le_total (L.order j 1) (L.order j 3) with h | h
      · rw [min_eq_left h, max_eq_right h]; rfl
      · rw [min_eq_right h, max_eq_left h]
        exact congrArg (L.cellMap hf j) (edgeMiddle_comm _ _)
    choose σ hσ using fun j : Fin L.flips => L.exists_diagCentre_eq hf hgl (hlow j)
      ((hlc j).symm ▸ L.lowerDiagCentre_notMem hf j)
    have hσi : Function.Injective σ := fun j j' e => L.lowerDiagCentre_injective hf
      ((hlc j).symm.trans ((hσ j).symm.trans ((congrArg (L.diagCentre hf) e).trans
        ((hσ j').trans (hlc j')))))
    obtain ⟨j₂, hj₂⟩ := (Finite.injective_iff_bijective.1 hσi).2 j₁
    have hj₂' : L.lowerDiagCentre hf j₂ = (P.system hh hB).edgeCentre t a b :=
      (hlc j₂).symm.trans ((hσ j₂).symm.trans ((congrArg (L.diagCentre hf) hj₂).trans hj₁))
    have one : ∀ {F : Fin L.flips → M} (_ : Function.Injective F) {i : Fin L.flips} {q : M}
        (_ : F i = q), (∑ j, if F j = q then 1 else 0) = 1 := by
      intro F hF i q hi
      rw [Finset.sum_eq_single i (fun j _ hne => if_neg fun e => hne (hF (e.trans hi.symm)))
        (by simp), if_pos hi]
    exact (congrArg₂ (· + ·) (one (L.lowerDiagCentre_injective hf) hj₂')
      (one (L.diagCentre_injective hf) hj₁)).trans rfl

include hh hB in
/-- **The exponents of the book are a weighting of its system.** -/
theorem isCentreWeighting_bookExponent
    {r : Fin 6 ⊕ (ReshetikhinTuraev.Component w × Bool) → Fin 6 ⊕ (Fin n × Bool)}
    (hr : ∀ z, boundClass w (r z) = z) {B' : Set M} (hB' : B' = ∅) (e : M ≃ₜ M)
    (he : e '' B = B') :
    IsCentreWeighting ((P.system hh hB).map e he) (bookExponent w (bindingExponent w r)) := by
  classical
  intro x hx
  obtain ⟨p, rfl⟩ := e.surjective x
  have hp : p ∈ (P.system hh hB).edgeCentres := by
    obtain ⟨t, a, b, hab, h'⟩ := ((P.system hh hB).map e he).mem_edgeCentres.1 hx
    exact (P.system hh hB).mem_edgeCentres.2 ⟨t, a, b, hab, e.injective h'⟩
  refine (centreShare_map (P.system hh hB) e he _ p).trans ?_
  rw [pointWeight, if_neg (by simp [hB'])]
  refine (centreShare_add_add (P.system hh hB)
    (fun j : Fin (bookFlips w).length => pageExponent (bookFlips w)[j].order)
    (fun (j : Fin (bookFlips w).length) c => faceExponent (lowerFace (bookFlips w)[j].order c)
      (keptExponent (bindingExponent w r) (bookFlips w) j
        ((bookFlips w)[j].pair c))) p).trans ?_
  refine (congrArg₂ (· + ·) (share_diagonals P hh hB hp) (share_binding P hh hB r p)).trans ?_
  split_ifs with hy
  · obtain ⟨y, rfl⟩ := hy
    simp only [P.bindingCentre_eq_iff, hr, zero_add]
    simp
  · rw [Finset.sum_eq_zero fun z _ => if_neg fun h => hy ⟨_, h⟩, add_zero]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} (D : SpecialOrbifoldDatum k θ)

variable (w) in
/-- **The weights of the binding at the triangles of the row at rest.** -/
def bindingWeight (r : Fin 6 ⊕ (ReshetikhinTuraev.Component w × Bool) → Fin 6 ⊕ (Fin n × Bool))
    (i : Fin (4 * (n + 1))) : End D.T :=
  lineWeight D (bindingExponent w r i)

include hh hB in
/-- **A weighting of the system of a book**: its operator is that of the flips with `ψ` at their
two diagonals, followed by the weights of the binding on the row at rest. -/
theorem exists_bookWeighting (hn : 2 ≤ n)
    {r : Fin 6 ⊕ (ReshetikhinTuraev.Component w × Bool) → Fin 6 ⊕ (Fin n × Bool)}
    (hr : ∀ z, boundClass w (r z) = z) {B' : Set M} (hB' : B' = ∅) (e : M ≃ₜ M)
    (he : e '' B = B') :
    ∃ u : Fin ((P.system hh hB).map e he).card → Fin 4 → Fin 4 → ℕ,
      IsCentreWeighting ((P.system hh hB).map e he) u ∧
        ∀ (sl : Fin n → C) (hsl : ∀ j, sl (Braid.strandPerm w j) = sl j),
          bookOp θ D.T sl hsl (fun j : Fin (bookFlips w).length =>
              datumCoupon D (((P.system hh hB).map e he).positive j) (u j)) =
            bookOp θ D.T sl hsl (pageFlips D w) ≫ rowLines (bindingWeight w D r) sl := by
  refine ⟨bookExponent w (bindingExponent w r), isCentreWeighting_bookExponent P hh hB hr hB' e he,
    fun sl hsl => ?_⟩
  rw [bookOp_rowLines θ hn]
  exact congrArg (bookOp θ D.T sl hsl) (funext fun j => datumCoupon_bookExponent D w _ j)

end Book

end FieldTheoryResults.Orbifold

end
