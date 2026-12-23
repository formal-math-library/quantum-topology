import Canon.Jacobi.Symmetrization
import Canon.Jacobi.SymmetrizationAt.Sanity
import Canon.Lemmas.Jacobi.StrandChords
import Canon.Lemmas.Jacobi.SymmetrizationInjective
import Canon.Lemmas.Jacobi.TwoChordsStrand
import Canon.Lemmas.Jacobi.VertexFree
import Canon.Lemmas.Jacobi.Wheeling.Closing
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Tests for the symmetrization map along a list of colours

The value of the map on a diagram, and the sum over all reorderings as a multiple of it; the
empty list (the identity), one colour (the symmetrization map at that colour, the map of the
sources) and the recursion that makes the map the composite of the symmetrization maps at the
colours of the list; closing the strand of one colour, which gives the symmetrization map onto a
circle; independence of the order of the colours; diagrams that are sent to themselves (at most
one leg of every colour of the list); the total coefficient of the diagrams without trivalent
vertices, which pins down the normalisation; compatibility with the degree; surjectivity and,
when no colour carries link relations, injectivity (the Poincaré–Birkhoff–Witt theorem for
diagrams); and examples: a strut from a colour to a strand that is there from the start becomes
a chord; for every list of colours, the strut between two sites and the strut at one site become
chords and the tripod with legs at three sites is sent to itself; for the two colours of the open
diagrams with two colours, two struts between the colours are sent to the half sum of the two
ways of placing two chords between two strands, which is not the product of the two chords; for
one colour and no other component, the map from the open diagrams to the diagrams on one strand
sends two struts to the mean of the three chord diagrams with two chords, is a bijection and is
not multiplicative for the disjoint union and the stacking product.
-/

noncomputable section

namespace Jacobi

namespace SymmetrizationSanity

open TangleSpace TangleDiagram

section general

variable {k : Type*} [Field k] [CharZero k] {S : Type} [DecidableEq S] {l : List S}
  {κ κ' : S → SiteKind} (hl : l.Nodup)
  (h : ∀ s ∈ l, κ s = SiteKind.asterisk ∧ κ' s = SiteKind.interval)
  (hκ : ∀ t, t ∉ l → κ' t = κ t)

/-- The value on a diagram: the sum of its reorderings along the list, the diagrams with the legs
of every colour of the list listed in all possible orders, multiplied by the inverses of the
factorials of the numbers of legs of these colours. -/
theorem symmetrization_of (D : TangleDiagram S) :
    symmetrization k l κ κ' hl h hκ (of k κ D) =
      (l.map fun s => ((D.numLegs s).factorial : k)⁻¹).prod •
        ((D.reorderings l).map fun E => of k κ' E).sum :=
  lift_of _ _ _ _ _ _ D

/-- The value on a diagram, in the form of the lemma files. -/
theorem symmetrization_of_eq_reorderingSum (D : TangleDiagram S) :
    symmetrization k l κ κ' hl h hκ (of k κ D) =
      reorderingSum κ' l (fun n => (n.factorial : k)⁻¹) D :=
  lift_of _ _ _ _ _ _ D

omit [DecidableEq S] in
/-- The normalisation of the map times the number of reorderings is `1`. -/
theorem reorderingScalar_factorial_inv (l : List S) (D : TangleDiagram S) :
    reorderingScalar l (fun n => (n.factorial : k)⁻¹) D = 1 := by
  unfold reorderingScalar
  induction l with
  | nil => simp
  | cons s l ih =>
    rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, mul_mul_mul_comm, ih,
      mul_one]
    exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

/-- The sum of the classes of all reorderings of a diagram is its symmetrization multiplied by
the number of the reorderings, the product of the factorials of the numbers of legs of the
colours of the list: the map takes the average and not the sum. -/
theorem sum_reorderings_eq_smul_symmetrization (D : TangleDiagram S) :
    ((D.reorderings l).map fun E => of k κ' E).sum =
      (l.map fun s => ((D.numLegs s).factorial : k)).prod •
        symmetrization k l κ κ' hl h hκ (of k κ D) := by
  have h1 := reorderingScalar_factorial_inv (k := k) l D
  unfold reorderingScalar at h1
  rw [symmetrization_of, smul_smul, mul_comm, h1, one_smul]

/-- For the empty list the map is the identity: nothing is moved, and every site keeps its
kind. -/
theorem symmetrization_nil (hκ : ∀ t, t ∉ ([] : List S) → κ' t = κ t) (D : TangleDiagram S) :
    symmetrization k [] κ κ' List.nodup_nil (fun _ hs => absurd hs List.not_mem_nil) hκ
      (of k κ D) = of k κ' D := by
  rw [symmetrization_of, reorderings_nil, List.map_nil, List.prod_nil, one_smul,
    List.map_singleton, List.sum_singleton]

/-- For a list with one colour the map is the symmetrization map at that colour, the map of the
sources: the legs of one colour are placed on an oriented interval, and the other components of
the skeleton and the other colours are kept. -/
theorem symmetrization_singleton (s : S) (κ κ' : S → SiteKind)
    (hs : κ s = SiteKind.asterisk ∧ κ' s = SiteKind.interval) (hκ : ∀ t, t ≠ s → κ' t = κ t) :
    symmetrization k [s] κ κ' (List.nodup_singleton s)
        (fun _ ht => (List.mem_singleton.mp ht) ▸ hs)
        (fun t ht => hκ t fun e => ht (e ▸ List.mem_singleton_self s)) =
      symmetrizationAt k s κ κ' (Or.inl hs) hκ := by
  refine hom_ext fun D => ?_
  rw [symmetrization_of, SymmetrizationAtSanity.symmetrizationAt_of, reorderings_cons,
    reorderings_nil, List.flatMap_singleton, List.map_map, List.map_singleton,
    List.prod_singleton]
  rfl

/-- Placing the legs of a colour on a strand and then closing the strand to a circle is placing
them on the circle: the symmetrization map along a list with one colour, followed by the map that
closes the strand of that colour, is the symmetrization map at the colour onto a circle. -/
theorem closeIntervalAt_symmetrization_singleton {s : S} {κ κ₁ κ' : S → SiteKind}
    (hs : κ s = SiteKind.asterisk) (hs₁ : κ₁ s = SiteKind.interval)
    (hs' : κ' s = SiteKind.circle) (hκ₁ : ∀ t, t ≠ s → κ₁ t = κ t)
    (hκ'₁ : ∀ t, t ≠ s → κ' t = κ₁ t) (hκ : ∀ t, t ≠ s → κ' t = κ t) (x : TangleSpace k κ) :
    closeIntervalAt k s κ₁ κ' hs₁ hs' hκ'₁
        (symmetrization k [s] κ κ₁ (List.nodup_singleton s)
          (fun _ ht => (List.mem_singleton.mp ht) ▸ ⟨hs, hs₁⟩)
          (fun t ht => hκ₁ t fun e => ht (e ▸ List.mem_singleton_self s)) x) =
      symmetrizationAt k s κ κ' (Or.inr ⟨Or.inl hs, hs'⟩) hκ x := by
  rw [symmetrization_singleton s κ κ₁ ⟨hs, hs₁⟩ hκ₁]
  exact closeIntervalAt_symmetrizationAt hs hs₁ hs' hκ₁ hκ'₁ hκ x

/-- The map is the composite of the symmetrization maps at the colours of the list, in the form
of the lemma files: the maps at the colours are applied one after the other, the last colour of
the list first. -/
theorem symmetrization_eq_comp :
    symmetrization k l κ κ' hl h hκ =
      (castKinds k (strandKinds_eq h hκ)).comp
        (symmetrizationOver k κ l (fun s hs => (h s hs).1) hl) := by
  refine hom_ext fun D => ?_
  rw [symmetrization_of_eq_reorderingSum, reorderingSum_eq hl h hκ,
    reorderingScalar_factorial_inv, one_smul]
  rfl

/-- The recursion: the map along the list `s :: l` is the map along `l`, into the space with the
kinds `κ₁` in which the colours of `l` have become strands and `s` is still a free colour,
followed by the symmetrization map at the colour `s`. -/
theorem symmetrization_cons (s : S) (l : List S) (κ κ₁ κ' : S → SiteKind)
    (hl : (s :: l).Nodup)
    (h : ∀ t ∈ s :: l, κ t = SiteKind.asterisk ∧ κ' t = SiteKind.interval)
    (hκ : ∀ t, t ∉ s :: l → κ' t = κ t)
    (h₁ : ∀ t ∈ l, κ t = SiteKind.asterisk ∧ κ₁ t = SiteKind.interval)
    (hκ₁ : ∀ t, t ∉ l → κ₁ t = κ t)
    (hs : κ₁ s = SiteKind.asterisk ∧ κ' s = SiteKind.interval)
    (hs' : ∀ t, t ≠ s → κ' t = κ₁ t) :
    symmetrization k (s :: l) κ κ' hl h hκ =
      (symmetrizationAt k s κ₁ κ' (Or.inl hs) hs').comp
        (symmetrization k l κ κ₁ (List.nodup_cons.mp hl).2 h₁ hκ₁) := by
  refine hom_ext fun D => ?_
  rw [LinearMap.comp_apply, symmetrization_of, symmetrization_of, map_smul, map_list_sum,
    List.map_map, reorderings_cons, list_sum_map_flatMap, List.map_cons, List.prod_cons,
    mul_comm, mul_smul]
  congr 1
  rw [List.smul_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun E hE => ?_
  rw [Function.comp, Function.comp, SymmetrizationAtSanity.symmetrizationAt_of,
    numLegs_of_mem_reorderings hE, List.map_map]
  rfl

/-- The map depends on the colours of the list only, not on their order. -/
theorem symmetrization_perm {l' : List S} (hp : l.Perm l') :
    symmetrization k l' κ κ' (hp.nodup_iff.mp hl) (fun s hs => h s (hp.mem_iff.mpr hs))
        (fun t ht => hκ t fun hm => ht (hp.mem_iff.mp hm)) =
      symmetrization k l κ κ' hl h hκ := by
  refine hom_ext fun D => ?_
  rw [symmetrization_of, symmetrization_of, ((D.reorderings_perm hp).map _).sum_eq,
    (hp.map _).prod_eq]

/-- When all reorderings of a diagram have the same class, this class is the value. -/
theorem symmetrization_of_eq_of_forall (D : TangleDiagram S) (x : TangleSpace k κ')
    (hx : ∀ E ∈ D.reorderings l, of k κ' E = x) :
    symmetrization k l κ κ' hl h hκ (of k κ D) = x := by
  rw [symmetrization_of_eq_reorderingSum, reorderingSum_eq_smul _ D x hx,
    reorderingScalar_factorial_inv, one_smul]

/-- A diagram with at most one leg of every colour of the list is sent to itself, these legs
placed on the strands. -/
theorem symmetrization_of_numLegs_le_one (D : TangleDiagram S) (h1 : ∀ s ∈ l, D.numLegs s ≤ 1) :
    symmetrization k l κ κ' hl h hκ (of k κ D) = of k κ' D := by
  refine symmetrization_of_eq_of_forall hl h hκ D _ fun E hE => ?_
  rw [reorderings_of_numLegs_le_one D _ h1, List.mem_singleton] at hE
  rw [hE]

/-- The functional that is `1` on the diagrams without trivalent vertices and with `n` legs and
`0` on the other diagrams takes the same value on a class of diagrams and on its symmetrization:
the total coefficient of the chord diagrams in the symmetrization of a diagram without trivalent
vertices is `1`, an average being taken and not a sum. -/
theorem vertexFree_comp_symmetrization (n : ℕ) :
    (vertexFree k κ' n).comp (symmetrization k l κ κ' hl h hκ) = vertexFree k κ n := by
  refine hom_ext fun D => ?_
  rw [LinearMap.comp_apply, symmetrization_of_eq_reorderingSum, vertexFree_reorderingSum _ κ,
    reorderingScalar_factorial_inv, one_mul]

/-- The symmetrization of a diagram without trivalent vertices is not zero. -/
theorem symmetrization_of_ne_zero (D : TangleDiagram S) (hD : Fintype.card D.V = 0) :
    symmetrization k l κ κ' hl h hκ (of k κ D) ≠ 0 := by
  intro h0
  have h1 := LinearMap.congr_fun (vertexFree_comp_symmetrization (k := k) hl h hκ
    (Fintype.card D.L)) (of k κ D)
  rw [LinearMap.comp_apply, h0, map_zero, vertexFree_of, if_pos ⟨hD, rfl⟩] at h1
  exact zero_ne_one h1

/-- The symmetrization map keeps the degree: the image of the part of degree `n` lies in the
part of degree `n`. -/
theorem map_degreePart_symmetrization_le (n : ℕ) :
    (degreePart k κ n).map (symmetrization k l κ κ' hl h hκ) ≤ degreePart k κ' n := by
  rw [Submodule.map_le_iff_le_comap]
  refine Submodule.span_le.mpr ?_
  rintro x ⟨D, hD, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, symmetrization_of_eq_reorderingSum, ← hD]
  exact reorderingSum_mem_degreePart _ D

/-- The composite of the symmetrization maps at the colours of a list is surjective. -/
theorem symmetrizationOver_surjective (κ : S → SiteKind) :
    ∀ (l : List S) (h : ∀ s ∈ l, κ s = SiteKind.asterisk) (hl : l.Nodup),
      Function.Surjective (symmetrizationOver k κ l h hl)
  | [], _, _ => Function.surjective_id
  | _ :: l, h, hl => by
    unfold symmetrizationOver
    rw [LinearMap.coe_comp]
    exact Function.Surjective.comp (SymmetrizationAtSanity.symmetrizationAt_surjective _ _)
      (symmetrizationOver_surjective κ l (fun t ht => h t (List.mem_cons_of_mem _ ht))
        (List.nodup_cons.mp hl).2)

/-- The symmetrization map is surjective: every diagram with strands at the colours of the list
is a combination of symmetrizations. -/
theorem symmetrization_surjective :
    Function.Surjective (symmetrization k l κ κ' hl h hκ) := by
  rw [symmetrization_eq_comp]
  exact (castKinds_surjective k _).comp (symmetrizationOver_surjective _ _ _ _)

/-- The symmetrization map is injective when no colour carries link relations: the
Poincaré–Birkhoff–Witt theorem for diagrams. The left inverse sends a diagram on strands to the
diagram with free legs plus a correction by diagrams with fewer legs, found by induction on the
number of legs (`Jacobi.TangleSpace.pbwSection`). -/
theorem symmetrization_injective (hno : ∀ t, κ t ≠ SiteKind.circledAsterisk) :
    Function.Injective (symmetrization k l κ κ' hl h hκ) := by
  rw [symmetrization_eq_comp]
  exact (castKinds_injective k _).comp (symmetrizationOver_injective _ hno _ _ _)

/-- The symmetrization map is a bijection when no colour carries link relations: the space of
diagrams with free legs of the colours of the list is identified with the space of diagrams
with a strand for each of these colours. -/
theorem symmetrization_bijective (hno : ∀ t, κ t ≠ SiteKind.circledAsterisk) :
    Function.Bijective (symmetrization k l κ κ' hl h hκ) :=
  ⟨symmetrization_injective hl h hκ hno, symmetrization_surjective hl h hκ⟩

end general

section examples

open SmallDiagram

variable {k : Type*} [Field k] [CharZero k]

/-- A strut from the colour `0` to a strand that is there from the start, the site `1`, is sent
to the chord between the two strands when the legs of the colour `0` are placed on a strand: the
other component of the skeleton is kept. -/
theorem symmetrization_strandChord_of_strand :
    symmetrization k [(0 : Fin 2)]
        (fun s => if s = 0 then SiteKind.asterisk else SiteKind.interval)
        (fun _ => SiteKind.interval) (List.nodup_singleton 0)
        (fun s hs => by rw [List.mem_singleton.mp hs]; exact ⟨rfl, rfl⟩)
        (fun t ht => (if_neg fun e : t = 0 => ht (List.mem_singleton.mpr e)).symm)
        (of k _ (strandChord (0 : Fin 2) 1)) = of k _ (strandChord (0 : Fin 2) 1) := by
  refine symmetrization_of_numLegs_le_one _ _ _ _ fun s _ => ?_
  revert s
  decide

section anyList

variable {S : Type} [DecidableEq S] {l : List S} {κ κ' : S → SiteKind} (hl : l.Nodup)
  (h : ∀ s ∈ l, κ s = SiteKind.asterisk ∧ κ' s = SiteKind.interval)
  (hκ : ∀ t, t ∉ l → κ' t = κ t)

/-- The strut between two different sites `a` and `b` is sent to the chord between `a` and `b`,
whichever of the two sites are colours of the list: it has at most one leg at every site. -/
theorem symmetrization_strandChord {a b : S} (hab : a ≠ b) :
    symmetrization k l κ κ' hl h hκ (of k κ (strandChord a b)) = of k κ' (strandChord a b) := by
  refine symmetrization_of_numLegs_le_one _ _ _ _ fun s _ => ?_
  show ((if s = a then [(0 : Fin 2)] else []) ++ (if s = b then [1] else [])).length ≤ 1
  by_cases h1 : s = a
  · rw [if_pos h1, if_neg fun h2 => hab (h1.symm.trans h2)]
    exact le_rfl
  · rw [if_neg h1]
    split_ifs <;> simp

/-- The tripod with its legs at three different sites is sent to the tripod with its feet at
these sites. -/
theorem symmetrization_strandTripod {a b c : S} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    symmetrization k l κ κ' hl h hκ (of k κ (strandTripod a b c)) =
      of k κ' (strandTripod a b c) := by
  refine symmetrization_of_numLegs_le_one _ _ _ _ fun s _ => ?_
  show ((if s = a then [(0 : Fin 3)] else []) ++ ((if s = b then [1] else []) ++
    (if s = c then [2] else []))).length ≤ 1
  by_cases h1 : s = a
  · rw [if_pos h1, if_neg fun h2 => hab (h1.symm.trans h2),
      if_neg fun h2 => hac (h1.symm.trans h2)]
    exact le_rfl
  · by_cases h2 : s = b
    · rw [if_neg h1, if_pos h2, if_neg fun h3 => hbc (h2.symm.trans h3)]
      exact le_rfl
    · rw [if_neg h1, if_neg h2]
      split_ifs <;> simp

/-- The legs of the strut with both legs at the site `a`. -/
theorem strandChord_self_legs (a : S) :
    (strandChord a a).legs a = [(0 : Fin 2), 1] := by
  show ((if a = a then [(0 : Fin 2)] else []) ++ (if a = a then [1] else [])) = _
  rw [if_pos rfl, if_pos rfl]
  rfl

/-- Exchanging the two legs of the strut with both legs at the site `a` gives the same diagram,
whatever the kinds of the sites. -/
theorem iso_setLegs_strandChord_self (κ' : S → SiteKind) (a : S) :
    Iso κ' (strandChord a a) ((strandChord a a).setLegs a ([1, 0] : List (Fin 2))) := by
  refine ⟨Equiv.refl _, (Equiv.swap 0 1 : Equiv.Perm (Fin 2)), ?_,
    fun s => SiteKind.SameLegs.of_eq _ ?_⟩
  · refine Diagram.ext fun x => ?_
    rcases x with ⟨v, i⟩ | l
    · exact v.elim
    · fin_cases l <;> rfl
  · by_cases hs : s = a
    · subst hs
      have hp : List.Perm (α := (strandChord s s).L) ([1, 0] : List (Fin 2))
          ((strandChord s s).legs s) := by
        rw [strandChord_self_legs]
        exact List.Perm.swap _ _ _
      refine (setLegs_legs_self (strandChord s s) hp).trans ?_
      exact ((congrArg (List.map (Equiv.swap (0 : Fin 2) 1)) (strandChord_self_legs s)).trans
        (by decide)).symm
    · refine (setLegs_legs_of_ne (strandChord a a) _ hs).trans ?_
      show ((if s = a then [(0 : Fin 2)] else []) ++ (if s = a then [1] else [])) =
        ((if s = a then [(0 : Fin 2)] else []) ++ (if s = a then [1] else [])).map
          (Equiv.swap (0 : Fin 2) 1)
      rw [if_neg hs, if_neg hs]
      rfl

/-- The strut with both legs at the site `a` is sent to the chord with both feet at `a`: when
`a` is a colour of the list, the two orders of the legs give the same diagram. -/
theorem symmetrization_strandChord_self (a : S) :
    symmetrization k l κ κ' hl h hκ (of k κ (strandChord a a)) = of k κ' (strandChord a a) := by
  have h1 : ∀ s ∈ l, s ≠ a → (strandChord a a).numLegs s ≤ 1 := by
    intro s _ hs
    show ((if s = a then [(0 : Fin 2)] else []) ++ (if s = a then [1] else [])).length ≤ 1
    rw [if_neg hs, if_neg hs]
    exact Nat.zero_le _
  by_cases ha : a ∈ l
  · refine symmetrization_of_eq_of_forall _ _ _ _ _ fun E hE => ?_
    rw [reorderings_eq_pair (strandChord a a) a _ hl ha h1 (strandChord_self_legs a),
      List.mem_cons, List.mem_singleton] at hE
    rcases hE with rfl | rfl
    · rfl
    · exact of_iso (iso_setLegs_strandChord_self κ' a)
  · exact symmetrization_of_numLegs_le_one _ _ _ _ fun s hs => h1 s hs fun e => ha (e ▸ hs)

end anyList

/-- Two struts between the colours `0` and `1`; on two strands, two chords between the strands,
one after the other. -/
def twoChords : TangleDiagram (Fin 2) :=
  (strandChord (0 : Fin 2) 1).stack (strandChord 0 1)

/-- Two chords between two strands that cross: the feet of the two chords follow each other in
one order on the strand `0` and in the other order on the strand `1`. -/
def crossedChords : TangleDiagram (Fin 2) :=
  twoChords.setLegs 1 [Sum.inr (1 : Fin 2), Sum.inl (1 : Fin 2)]

/-- The feet of the two chords on the strand `0`. -/
theorem twoChords_legs_zero :
    twoChords.legs 0 = [Sum.inl (0 : Fin 2), Sum.inr (0 : Fin 2)] :=
  rfl

/-- The feet of the two chords on the strand `1`. -/
theorem twoChords_legs_one :
    twoChords.legs 1 = [Sum.inl (1 : Fin 2), Sum.inr (1 : Fin 2)] :=
  rfl

/-- Exchanging the feet of two chords between two strands on the strand `0` gives the crossed
chords. -/
theorem iso_setLegs_twoChords :
    Iso (fun _ : Fin 2 => SiteKind.interval) crossedChords
      (twoChords.setLegs 0 [Sum.inr (0 : Fin 2), Sum.inl (0 : Fin 2)]) := by
  refine ⟨Equiv.sumComm Empty Empty, Equiv.sumComm (Fin 2) (Fin 2), ?_, fun s => ?_⟩
  · refine Diagram.ext fun x => ?_
    rcases x with ⟨v | v, i⟩ | l
    · exact v.elim
    · exact v.elim
    · rcases l with l | l <;> fin_cases l <;> rfl
  · fin_cases s <;> exact SiteKind.SameLegs.of_eq _ (by decide)

/-- Exchanging the feet of the crossed chords on the strand `0` gives back the two chords one
after the other. -/
theorem iso_setLegs_crossedChords :
    Iso (fun _ : Fin 2 => SiteKind.interval) twoChords
      (crossedChords.setLegs 0 [Sum.inr (0 : Fin 2), Sum.inl (0 : Fin 2)]) := by
  refine ⟨Equiv.sumComm Empty Empty, Equiv.sumComm (Fin 2) (Fin 2), ?_, fun s => ?_⟩
  · refine Diagram.ext fun x => ?_
    rcases x with ⟨v | v, i⟩ | l
    · exact v.elim
    · exact v.elim
    · rcases l with l | l <;> fin_cases l <;> rfl
  · fin_cases s <;> exact SiteKind.SameLegs.of_eq _ (by decide)

/-- Two struts between two colours are sent to the half sum of the two ways of placing two chords
between two strands: of the four orderings of the legs, two give the chords one after the other
and two give the crossed chords. -/
theorem symmetrization_twoChords :
    symmetrization ℚ (List.finRange 2) (fun _ : Fin 2 => SiteKind.asterisk)
        (fun _ : Fin 2 => SiteKind.interval) (List.nodup_finRange 2) (fun _ _ => ⟨rfl, rfl⟩)
        (fun t ht => absurd (List.mem_finRange t) ht) (of ℚ _ twoChords) =
      (1 / 2 : ℚ) • of ℚ _ twoChords + (1 / 2 : ℚ) • of ℚ _ crossedChords := by
  have h1 : of ℚ (fun _ : Fin 2 => SiteKind.interval)
      (twoChords.setLegs 0 [Sum.inr (0 : Fin 2), Sum.inl (0 : Fin 2)]) = of ℚ _ crossedChords :=
    of_iso iso_setLegs_twoChords
  have h2 : of ℚ (fun _ : Fin 2 => SiteKind.interval)
      (crossedChords.setLegs 0 [Sum.inr (0 : Fin 2), Sum.inl (0 : Fin 2)]) = of ℚ _ twoChords :=
    of_iso iso_setLegs_crossedChords
  have h3 : ((List.finRange 2).map fun s => ((twoChords.numLegs s).factorial : ℚ)⁻¹).prod =
      1 / 4 := by
    show (((2 : ℕ).factorial : ℚ)⁻¹ * (((2 : ℕ).factorial : ℚ)⁻¹ * 1)) = 1 / 4
    norm_num [Nat.factorial]
  have h4 : ((twoChords.reorderings (List.finRange 2)).map fun E =>
      of ℚ (fun _ : Fin 2 => SiteKind.interval) E).sum =
      of ℚ _ twoChords + (of ℚ _ crossedChords + (of ℚ _ crossedChords + of ℚ _ twoChords)) := by
    rw [reorderings_two twoChords twoChords_legs_zero twoChords_legs_one]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    exact congrArg₂ (fun a c => of ℚ (fun _ : Fin 2 => SiteKind.interval) twoChords +
      (a + (of ℚ (fun _ : Fin 2 => SiteKind.interval) crossedChords + c))) h1 h2
  rw [symmetrization_of, h3, h4]
  module

/-- The integral state sum of the weight system of the cross product on two chords between two
strands, one after the other, for the matrix entries `(0, 1)` on both strands. -/
theorem so3Sum_twoChords :
    (twoChords.so3Sum fun s => so3Entry ℤ (![0, 0] s) (![1, 1] s)) = 1 := by
  rw [TangleDiagram.so3Sum_eq_sum_comp _ _ stackChordEdge stackChordEdge_surjective
    stackChordEdge_eq_iff]
  simp only [Diagram.sum_fin_succ_fun, Diagram.sum_fin_zero_fun]
  decide

/-- The integral state sum of the weight system of the cross product on two crossed chords
between two strands, for the matrix entries `(0, 1)` on both strands. -/
theorem so3Sum_crossedChords :
    (crossedChords.so3Sum fun s => so3Entry ℤ (![0, 0] s) (![1, 1] s)) = 0 := by
  rw [TangleDiagram.so3Sum_eq_sum_comp _ _ stackChordEdge stackChordEdge_surjective
    stackChordEdge_eq_iff]
  simp only [Diagram.sum_fin_succ_fun, Diagram.sum_fin_zero_fun]
  decide

/-- On two strands, two chords one after the other and two crossed chords have different classes:
the weight system of the cross product separates them. -/
theorem of_twoChords_ne_of_crossedChords :
    of ℚ (fun _ : Fin 2 => SiteKind.interval) twoChords ≠ of ℚ _ crossedChords := by
  intro h
  have h1 := congrArg (so3Strands ℚ ![0, 0] ![1, 1]) h
  rw [so3Strands_of_intCast, so3Strands_of_intCast, so3Sum_twoChords, so3Sum_crossedChords] at h1
  norm_num at h1

/-- The symmetrization of two struts between two colours is not the product of the two chords
that are the symmetrizations of the struts: the symmetrization map does not carry the disjoint
union of open diagrams to the product of diagrams on strands. -/
theorem symmetrization_twoChords_ne :
    symmetrization ℚ (List.finRange 2) (fun _ : Fin 2 => SiteKind.asterisk)
        (fun _ : Fin 2 => SiteKind.interval) (List.nodup_finRange 2) (fun _ _ => ⟨rfl, rfl⟩)
        (fun t ht => absurd (List.mem_finRange t) ht) (of ℚ _ twoChords) ≠
      of ℚ _ twoChords := by
  rw [symmetrization_twoChords]
  intro h
  refine of_twoChords_ne_of_crossedChords ?_
  linear_combination (norm := module) (-2 : ℚ) • h

/-- Two struts of one colour, one after the other, are the diagram of two struts whose legs are
met in the order `0, 1, 2, 3`, whatever the kind of the site. -/
theorem iso_stack_strandChord_self (κ : Unit → SiteKind) :
    Iso κ ((strandChord () ()).stack (strandChord () ())) SymmetrizationAtSanity.twoStruts := by
  refine ⟨Equiv.sumEmpty Empty Empty, finSumFinEquiv, ?_, fun s => SiteKind.SameLegs.of_eq _ ?_⟩
  · refine Diagram.ext fun x => ?_
    rcases x with ⟨v, i⟩ | l
    · exact v.elim
    · fin_cases l <;> rfl
  · rfl

/-- For one colour and no other component, two struts are sent to the mean of the three chord
diagrams with two chords on a strand: side by side, nested and crossing. Averaging over only
some of the orderings, for example the cyclic ones, would miss the crossing chords or weight
the three diagrams unequally. -/
theorem symmetrization_parallelChords :
    symmetrization ℚ [()] (fun _ : Unit => SiteKind.asterisk) (fun _ => SiteKind.interval)
        (List.nodup_singleton ()) (fun _ _ => ⟨rfl, rfl⟩)
        (fun t ht => absurd (List.mem_singleton.mpr (Subsingleton.elim t ())) ht)
        (of ℚ _ SmallDiagram.parallelChords) =
      (1 / 3 : ℚ) • (of ℚ _ SmallDiagram.parallelChords + of ℚ _ SmallDiagram.nestedChords +
        of ℚ _ SmallDiagram.crossedChords) := by
  rw [symmetrization_singleton () _ _ ⟨rfl, rfl⟩ (fun t ht => absurd (Subsingleton.elim t ()) ht),
    SymmetrizationAtSanity.symmetrizationAt_of, ← SymmetrizationAtSanity.orderingSum_factorial_inv,
    orderingSum_parallelChords_of_interval rfl]
  simp only [← Nat.cast_smul_eq_nsmul ℚ, smul_add, smul_smul]
  norm_num [Nat.factorial]

/-- With one colour and no other component the symmetrization map goes from the open diagrams,
whose product is the disjoint union, to the diagrams on one strand, whose product is the
stacking product. It is not multiplicative: the symmetrization of the disjoint union of two
struts is not the product of the symmetrizations of the two struts. After closing the strand the
first is two thirds of the two chords side by side plus one third of the two crossing chords,
and the second is the two chords side by side. -/
theorem symmetrization_stack_ne :
    symmetrization ℚ [()] (fun _ : Unit => SiteKind.asterisk) (fun _ => SiteKind.interval)
        (List.nodup_singleton ()) (fun _ _ => ⟨rfl, rfl⟩)
        (fun t ht => absurd (List.mem_singleton.mpr (Subsingleton.elim t ())) ht)
        (stack ℚ (fun _ : Unit => SiteKind.asterisk) (fun _ => Or.inr rfl)
          (of ℚ _ (strandChord () ())) (of ℚ _ (strandChord () ()))) ≠
      stack ℚ (fun _ : Unit => SiteKind.interval) (fun _ => Or.inl rfl)
        (symmetrization ℚ [()] (fun _ : Unit => SiteKind.asterisk) (fun _ => SiteKind.interval)
          (List.nodup_singleton ()) (fun _ _ => ⟨rfl, rfl⟩)
          (fun t ht => absurd (List.mem_singleton.mpr (Subsingleton.elim t ())) ht)
          (of ℚ _ (strandChord () ())))
        (symmetrization ℚ [()] (fun _ : Unit => SiteKind.asterisk) (fun _ => SiteKind.interval)
          (List.nodup_singleton ()) (fun _ _ => ⟨rfl, rfl⟩)
          (fun t ht => absurd (List.mem_singleton.mpr (Subsingleton.elim t ())) ht)
          (of ℚ _ (strandChord () ()))) := by
  intro heq
  have hc := congrArg (closeIntervalAt ℚ () (fun _ : Unit => SiteKind.interval)
    (fun _ => SiteKind.circle) rfl rfl (fun t ht => absurd (Subsingleton.elim t ()) ht)) heq
  rw [symmetrization_strandChord_self, stack_of_of, stack_of_of, closeIntervalAt_of,
    ← of_iso (iso_stack_strandChord_self fun _ => SiteKind.asterisk),
    ← of_iso (iso_stack_strandChord_self fun _ => SiteKind.circle),
    symmetrization_singleton () _ _ ⟨rfl, rfl⟩ (fun t ht => absurd (Subsingleton.elim t ()) ht),
    closeIntervalAt_symmetrizationAt rfl rfl rfl (fun t ht => absurd (Subsingleton.elim t ()) ht)
      (fun t ht => absurd (Subsingleton.elim t ()) ht)
      (fun t ht => absurd (Subsingleton.elim t ()) ht),
    SymmetrizationAtSanity.symmetrizationAt_twoStruts] at hc
  refine SymmetrizationAtSanity.of_twoStruts_sub_of_crossedStruts_ne_zero ?_
  linear_combination (norm := module) (-3 : ℚ) • hc

/-- With one colour and no other component the symmetrization map is a bijection from the open
diagrams onto the diagrams on one strand. -/
theorem symmetrization_unit_bijective :
    Function.Bijective
      (symmetrization ℚ [()] (fun _ : Unit => SiteKind.asterisk) (fun _ => SiteKind.interval)
        (List.nodup_singleton ()) (fun _ _ => ⟨rfl, rfl⟩)
        (fun t ht => absurd (List.mem_singleton.mpr (Subsingleton.elim t ())) ht)) :=
  symmetrization_bijective _ _ _ fun _ h => SiteKind.noConfusion h

end examples

end SymmetrizationSanity

end Jacobi

end
