/-
Tests of enhanced knot contact homology.
-/
import Canon.KnotContact.ConormalDGA
import Canon.KnotContact.Enhanced
import Canon.KnotContact.CylindricalStructure.Sanity
import Canon.KnotContact.LinkChord.Sanity
import Canon.KnotContact.LinkDisc.Sanity
import Canon.KnotContact.LinkWord.Sanity
import Canon.Lemmas.ContactCurves.ArcClass.Meridian
import Canon.Lemmas.ContactCurves.EnhancedKCH.TrivialStripArcs
import Canon.Lemmas.ContactCurves.EnhancedRegularity.BranchedDisc
import Canon.Lemmas.Supplements.KnotContact.EllipseStandard
import Canon.Lemmas.KnotContact.MixedStripWord
import Canon.Lemmas.KnotContact.StripMap
import Canon.Lemmas.FurtherNotions.KnotContact.EnhancedTriple
import Canon.Lemmas.FurtherNotions.KnotContact.ReversedSigns
import Canon.Lemmas.FurtherNotions.KnotContact.TrefoilPair
import Canon.Lemmas.FurtherNotions.KnotContact.TrefoilTriple
import Canon.Lemmas.FurtherNotions.KnotContact.UnknotProducts
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.EnhancedData
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.Invariant
import Canon.Lemmas.FurtherProofs.KnotContact.Point.MeridianProduct
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.LinearAlgebra.FreeModule.Basic

/-!
# Tests of enhanced knot contact homology

* All generic data give one triple with one product, and there are generic data near every knot.
  Other data fail to be generic, each for another reason.
* For all data of an unknot the ring is `ℤ[l^±1, m^±1]` modulo `(1 + l) (1 + m)`, each module has
  one generator, and the product of the generators is `1 + m`.  The ring of a trefoil does not
  commute.
* The product on chains has degree `-1`.  Near every knot it is a sum of two classes of the torus
  for some chords, and it changes its sign with a capping operator.
* Data on isotopic knots have isomorphic triples, and those of a trefoil and an unknot have not.
-/

noncomputable section

namespace KnotContact.EnhancedSanity

open scoped RealInnerProductSpace ContDiff Topology
open StructureModels (standard)
open CylindricalStructureSanity (isCylindrical_standard)
open Supplements.LinkSymmetry (not_isRegularLinkStructure_ellipse)
open LinkChordSanity
open MulOpposite (op)
open EnhancedKCHData (mu RingKK ModKp ModPK)

variable {K K' : SpaceKnot} {p : Space} {J : Phase → Phase →L[ℝ] Phase}

/-! ### Data that are not generic -/

/-- The point may not be on the knot. -/
theorem not_isRegular_onKnot (J : Phase → Phase →L[ℝ] Phase) :
    ¬ IsRegularLinkStructure ellipse !₂[2, 0, 0] J :=
  fun h => not_nondegenerate_onKnot h.nondegenerate

/-- The point may not lie over a centre of curvature at a foot of a normal through it. -/
theorem not_isRegular_centre (J : Phase → Phase →L[ℝ] Phase) :
    ¬ IsRegularLinkStructure ellipse !₂[3 / 2, 0, 1] J :=
  fun h => not_nondegenerate_centre h.nondegenerate

/-- Nor may it lie on a line that meets the knot at right angles twice. -/
theorem not_isRegular_axis (J : Phase → Phase →L[ℝ] Phase) :
    ¬ IsRegularLinkStructure ellipse 0 J :=
  fun h => not_nondegenerate_ellipse_zero.1 h.nondegenerate

/-- The zero endomorphism is no admissible structure. -/
theorem not_isRegular_zero (K : SpaceKnot) (p : Space) :
    ¬ IsRegularLinkStructure K p fun _ => (0 : Phase →L[ℝ] Phase) :=
  fun h => CylindricalStructureSanity.not_isCylindrical_zero h.cylindrical

/-- Nor is a field that vanishes over a ball and is standard outside. -/
theorem not_isRegular_cutOff (K : SpaceKnot) (p : Space) :
    ¬ IsRegularLinkStructure K p
      fun x => if ‖x.1‖ < 10 then (0 : Phase →L[ℝ] Phase) else standard x := fun h => by
  have e := congrArg Prod.fst (h.cylindrical.apply_apply (0, EuclideanSpace.single 0 1)
    (by simp) (EuclideanSpace.single 0 1, 0))
  have := congrArg (fun v : Space => v 0) e
  simp at this

/-- The standard structure is standard at infinity. -/
theorem isStandardAtInfinity_standard : IsStandardAtInfinity standard :=
  ⟨0, fun x _ _ v => StructureModels.standard_apply x v⟩

/-- It is the condition asked of generic data of one conormal torus that are not lifted from the
cotangent bundle of the sphere. -/
theorem isStandardAtInfinity_iff_isStandardFar (J : Phase → Phase →L[ℝ] Phase) :
    IsStandardAtInfinity J ↔ IsStandardFar J Set.univ :=
  exists_congr fun _ => ⟨fun h x _ => h x, fun h x => h x trivial⟩

/-- The zero field is not standard at infinity. -/
theorem not_isStandardAtInfinity_zero :
    ¬ IsStandardAtInfinity fun _ => (0 : Phase →L[ℝ] Phase) := by
  rintro ⟨R, h⟩
  have e := h (EuclideanSpace.single 0 (|R| + 1), EuclideanSpace.single 0 1) (by simp)
    (by simpa [abs_of_pos (by positivity : (0 : ℝ) < |R| + 1)] using
      (le_abs_self R).trans (by linarith)) (0, EuclideanSpace.single 0 1)
  have := congrArg (fun v : Phase => v.1 0) e
  simp at this

/-- Far away the structure of generic data is the standard one. -/
theorem exists_eq_standard (h : IsRegularLinkStructure K p J) :
    ∃ R, ∀ x : Phase, x.2 ≠ 0 → R ≤ ‖x.1‖ → ∀ v, J x v = standard x v :=
  have ⟨R, hR⟩ := h.standard_at_infinity
  ⟨R, fun x hx hxR v => (hR x hx hxR v).trans (StructureModels.standard_apply x v).symm⟩

/-! ### Data that meet every clause but that on the discs -/

/-- With the point over the centre of the ellipse and the standard structure all clauses on the point,
the chords and the structure hold together. -/
theorem clauses_ellipse_standard :
    (∀ s, ellipse 0 s ≠ !₂[0, 0, 1]) ∧ HasNondegenerateLinkChords ellipse !₂[0, 0, 1] ∧
      IsCylindrical standard ∧ IsStandardAtInfinity standard :=
  ⟨ellipse_off, nondegenerate_ellipse_point, isCylindrical_standard, isStandardAtInfinity_standard⟩

/-- These clauses do not make data generic: for the symmetric structure some disc is not regular. -/
theorem exists_clauses_not_isRegular :
    ∃ (K : SpaceKnot) (p : Space) (J : Phase → Phase →L[ℝ] Phase), (∀ s, K 0 s ≠ p) ∧
      HasNondegenerateLinkChords K p ∧ IsCylindrical J ∧ IsStandardAtInfinity J ∧
        ¬ IsRegularLinkStructure K p J :=
  have ⟨h1, h2, h3, h4⟩ := clauses_ellipse_standard
  ⟨_, _, _, h1, h2, h3, h4, not_isRegularLinkStructure_ellipse⟩

open ContactCurves.EnhancedRegularity in
/-- Where a line meets the link in three points a disc along it need not be regular: the long axis of
the ellipse, with the centre as point, for a structure that is standard far away. -/
theorem exists_not_isRegular_axis : HasMorseLinkChords ellipse 0 ∧
    ∃ J, IsCylindrical J ∧ IsStandardAtInfinity J ∧
      ∃ D : LinkDisc ellipse 0 J, D.IsDifferentialShape ∧ ¬ D.IsRegular :=
  ⟨hasMorseLinkChords_centre, cutStructure, isCylindrical_cutStructure,
    ⟨4, fun x _ hR v => by rw [cutStructure_eq_standard hR, StructureModels.standard_apply]⟩,
    exists_not_isRegular_of_differentialShape⟩

/-- A chord of the torus as a chord of the link. -/
def ofReeb (p : Space) (c : ReebChord K) : LinkChord K p :=
  ⟨c.start, c.length, c.length_pos, Or.inl c.start_mem, Or.inl c.finish_mem⟩

/-- The cylinder over a chord of the torus, as a disc on the link. -/
def trivialDisc (p : Space) (hJ : IsCylindrical J) (c : ReebChord K) : LinkDisc K p J where
  arity := 1
  puncture := fun _ => 0
  puncture_strictMono := Subsingleton.strictMono (α := Fin 1) _
  isPositive _ := false
  toFun := stripMap c 0
  top := ofReeb p c
  chord _ := ofReeb p c
  shape := .inl fun _ => rfl
  contDiffOn z hz :=
    (contDiffAt_stripMap c 0 hz.1 (by simpa using hz.2 0)).contDiffWithinAt
  fibre_ne_zero z _ := stripMap_snd_ne_zero c 0 z
  holomorphic z hz := fderivWithin_stripMap hJ c 0 hz.1 (by simpa using hz.2 0)
  boundary s hs := Or.inl (stripMap_mem_cone c 0 (hs 0))
  asymptotic_top := ⟨1, one_pos, fun n =>
    ⟨1, one_pos, 0, 0, fun w hw _ => by
      rw [iteratedFDerivWithin_congr (f := fun _ : ℂ => (0 : Phase))
        (fun v hv => by
          simp [stripMap_exp c 0 hv.1 hv.2, LinkChord.cylinder, flowCylinder, ofReeb]) hw n]
      simp⟩⟩
  cylindrical := hJ
  asymptotic i := ⟨1, one_pos, fun n =>
    ⟨1, one_pos, 0, 0, fun w hw _ => by
      rw [iteratedFDerivWithin_congr (f := fun _ : ℂ => (0 : Phase))
        (fun v hv => by
          simp [stripMap_exp c 0 hv.1 hv.2, LinkChord.cylinder, flowCylinder, ofReeb]) hw n]
      simp⟩⟩

/-- For generic data the cylinders over pure chords are regular. -/
theorem isRegular_trivialDisc (h : IsRegularLinkStructure K p J) (c : ReebChord K) :
    (trivialDisc p h.cylindrical c).IsRegular :=
  h.regular _ (Or.inl fun _ => rfl)

/-! ### The discs that are counted -/

/-- A disc counted by `∂ c` lowers the degree by one. -/
theorem degree_of_isDifferentialDisc {c : LinkChord K p} {D : LinkDisc K p J}
    (h : IsDifferentialDisc c D) : (c.degree : ℤ) = (∑ i, ((D.chord i).degree : ℤ)) + 1 := by
  have e := h.2.2
  rw [LinkDisc.dimension, h.2.1] at e
  simp only [h.1 _, Bool.false_eq_true, if_false, Finset.sum_neg_distrib] at e
  omega

/-- A disc counted by the product of `a` and `c` has `c` at its last finite puncture, which is
positive. -/
theorem last_of_isProductDisc {a c : LinkChord K p} {D : LinkDisc K p J}
    (h : IsProductDisc a c D) : D.top = a ∧ a.IsToKnot ∧ c.IsFromKnot ∧
      ∀ i : Fin D.arity, (i : ℕ) + 1 = D.arity → D.isPositive i = true ∧ D.chord i = c := by
  obtain ⟨⟨hto, h0, hpos, hfrom, -⟩, hta, hlast, -⟩ := h
  have hc := hlast ⟨D.arity - 1, by omega⟩ (by dsimp only; omega)
  refine ⟨hta, hta ▸ hto, hc ▸ hfrom, fun i hi => ⟨?_, hlast i hi⟩⟩
  rwa [show i = ⟨D.arity - 1, by omega⟩ from Fin.ext (by dsimp only; omega)]

/-- The chords between the two positive ones of a disc are pure by themselves. -/
theorem isProductDisc_iff {a c : LinkChord K p} {D : LinkDisc K p J} :
    IsProductDisc a c D ↔ (D.IsProductShape ∧ D.top = a ∧
      ∀ i : Fin D.arity, (i : ℕ) + 1 = D.arity → D.chord i = c) ∧ D.dimension = 1 :=
  ⟨fun h => ⟨⟨h.1, h.2.1, h.2.2.1⟩, h.2.2.2.2⟩, fun ⟨⟨h, h₁, h₂⟩, h₃⟩ => ⟨h, h₁, h₂, fun i hi => by
    obtain hn | ⟨-, j, hj, -, -, hp⟩ := D.shape
    · exact absurd h.2.choose_spec.1 (by simp [hn])
    · exact (hp i fun e => by omega).2, h₃⟩⟩

/-- A strip between the chords of a point and a vertex of the ellipse is counted by their product,
with the empty word for the half turns as capping paths. -/
theorem mixedStrip_isProductDisc :
    IsProductDisc toVertex fromVertex mixedStrip ∧
      HasProductWord vertexNormal vertexCoord mixedStrip 1 :=
  ⟨⟨isProductShape_mixedStrip.1, rfl, fun _ _ => rfl,
      fun i hi => absurd hi (Nat.not_lt.2 (by change (1 : ℕ) ≤ (i : ℕ) + 1; omega)),
      isProductShape_mixedStrip.2⟩,
    0, rfl, fun _ => 1, Fin.elim0, hasKnotWord_mixedStrip, by simp [alternatingWord]⟩

/-- A disc that the product counts has pure chords of total degree one less than the two mixed
chords. -/
theorem sum_degree_of_isProductDisc {a c : LinkChord K p} {D : LinkDisc K p J}
    (h : IsProductDisc a c D) {m : ℕ} (hm : m + 1 = D.arity) :
    (∑ i : Fin m, ((D.chord ⟨i, by omega⟩).degree : ℤ)) = a.degree + c.degree - 1 := by
  classical
  obtain ⟨⟨-, h0, hpos, -, hneg⟩, hta, hlast, -, hdim⟩ := h
  rw [LinkDisc.dimension, ← (finCongr hm).sum_comp, Fin.sum_univ_castSucc] at hdim
  have e1 : ∀ i : Fin m, D.isPositive (finCongr hm i.castSucc) = false := fun i =>
    hneg _ (by simp; omega)
  have e2 : D.isPositive (finCongr hm (Fin.last m)) = true := by
    convert hpos using 2
    ext
    simp
    omega
  have e3 : D.chord (finCongr hm (Fin.last m)) = c := hlast _ (by simp [hm])
  simp only [e1, e2, e3, hta, Bool.false_eq_true, if_false, if_true, Finset.sum_neg_distrib] at hdim
  have e4 : ∀ i : Fin m, D.chord ⟨i, by omega⟩ = D.chord (finCongr hm i.castSucc) := fun i => rfl
  simp only [e4]
  omega

/-- Between chords of lowest degree the product counts only discs whose other chords have degree
`0`. -/
theorem degree_eq_zero_of_isProductDisc {a c : LinkChord K p} {D : LinkDisc K p J}
    (h : IsProductDisc a c D) (ha : a.degree = 0) (hc : c.degree = 1) (i : Fin D.arity)
    (hi : (i : ℕ) + 1 < D.arity) : (D.chord i).degree = 0 := by
  have h1 := sum_degree_of_isProductDisc h (m := D.arity - 1) (by omega)
  rw [ha, hc, Nat.cast_zero, Nat.cast_one, zero_add, sub_self] at h1
  exact_mod_cast (Finset.sum_eq_zero_iff_of_nonneg fun k _ => Int.natCast_nonneg _).1 h1
    ⟨i, by omega⟩ (Finset.mem_univ _)

/-- The discs that the product counts have one word each. -/
theorem hasProductWord_unique {N : ℝ → Space} {coord : LinkChord K p → Bool → ℝ × ℝ}
    {D : LinkDisc K p J} {w w' : ChordWord (AnyPureChord K p)} (h : HasProductWord N coord D w)
    (h' : HasProductWord N coord D w') : w = w' := by
  obtain ⟨m, hm, β, b, ⟨hle, hb, hβ⟩, rfl⟩ := h
  obtain ⟨m', hm', β', b', ⟨hle', hb', hβ'⟩, rfl⟩ := h'
  obtain rfl : m = m' := by omega
  rw [show β = β' from funext fun i => LinkWordSanity.hasArcClass_unique (hβ i) (hβ' i),
    show b = b' from funext fun i => Subtype.ext ((hb i).2.symm.trans (hb' i).2)]

/-- A word remembers the classes of the arcs: with capping paths that make `k` turns along the knot
the strip between the mixed chords has the word of `l ^ (-k)`, which is not the empty word for
`k ≠ 0`. -/
theorem hasProductWord_turns (k : ℤ) (hk : k ≠ 0) :
    HasProductWord vertexNormal (fun c b => vertexPoint k (c.endAt b)) mixedStrip
        (Monoid.Coprod.inl (Multiplicative.ofAdd ((-k, 0) : ℤ × ℤ))) ∧
      ¬ HasProductWord vertexNormal (fun c b => vertexPoint k (c.endAt b)) mixedStrip 1 :=
  have hw : HasProductWord vertexNormal (fun c b => vertexPoint k (c.endAt b)) mixedStrip
      (Monoid.Coprod.inl (Multiplicative.ofAdd ((-k, 0) : ℤ × ℤ))) :=
    ⟨0, rfl, fun _ => Multiplicative.ofAdd (-k, 0), Fin.elim0,
      ⟨Nat.zero_le _, fun i => i.elim0, fun i =>
        hasArcClass_mixedStrip k ⟨0 + i, Nat.lt_succ_of_le (by omega)⟩ (by simp)⟩,
      by simp [alternatingWord]⟩
  ⟨hw, fun h => by
    have := congrArg Monoid.Coprod.fst (hasProductWord_unique hw h)
    simp [hk] at this⟩

/-- Turns about the knot are powers of the meridian, the second exponent: with capping paths that
make `k` of them the same strip has the word of `m ^ (-k)`. -/
theorem hasProductWord_meridian (k : ℤ) :
    HasProductWord vertexNormal
      (fun c b => ContactCurves.ArcClass.meridianPoint k (c.endAt b)) mixedStrip
      (Monoid.Coprod.inl (Multiplicative.ofAdd ((0, -k) : ℤ × ℤ))) :=
  ⟨0, rfl, fun _ => Multiplicative.ofAdd (0, -k), Fin.elim0,
    ⟨Nat.zero_le _, fun i => i.elim0, fun i => by
      obtain rfl := Fin.fin_one_eq_zero i
      exact ContactCurves.ArcClass.hasArcClass_meridian k⟩,
    by simp [alternatingWord]⟩

/-- Arcs are read on the torus: the strip over a chord to the knot has its chord after the empty
word, the one over a chord to the point before it, and the one over a pure chord has it as its one
letter. -/
theorem hasWord_trivialStrip {N : ℝ → Space} {coord : LinkChord K p → Bool → ℝ × ℝ}
    (hJ : IsCylindrical J) (hN : IsSeifertNormal K N) (hc : IsEndCoordinates K N p coord) :
    (∀ a : ToKnotChord K p 0,
        HasToKnotWord N coord (LinkDiscSanity.trivialStrip hJ a.1 one_pos) (a, 1)) ∧
      (∀ c : FromKnotChord K p 1,
        HasFromKnotWord N coord (LinkDiscSanity.trivialStrip hJ c.1 one_pos) (c, 1)) ∧
      ∀ b : PureChord K p 0, HasPureWord N coord (LinkDiscSanity.trivialStrip hJ b.1 one_pos)
        (Monoid.Coprod.inr (FreeMonoid.of b)) := by
  refine ⟨fun a => ⟨0, rfl, fun _ => 1, Fin.elim0, ⟨Nat.zero_le _, fun i => i.elim0, fun i => ?_⟩,
      by simp [alternatingWord], rfl⟩,
    fun c => ⟨0, rfl, fun _ => 1, Fin.elim0, ⟨le_refl 1, fun i => i.elim0, fun i => ?_⟩,
      by simp [alternatingWord], rfl⟩,
    fun b => ⟨fun _ => 1, fun _ => b, ⟨le_refl 1, fun i => ⟨rfl, rfl⟩, fun i => ?_⟩,
      by simp [alternatingWord, LinkDiscSanity.trivialStrip]⟩⟩
  · obtain rfl := Fin.fin_one_eq_zero i
    exact ContactCurves.EnhancedKCH.hasArcClass_trivialStrip hJ a.1 one_pos hN hc ⟨0, by omega⟩
      a.2.1.2
  · obtain rfl := Fin.fin_one_eq_zero i
    exact ContactCurves.EnhancedKCH.hasArcClass_trivialStrip hJ c.1 one_pos hN hc ⟨1, by omega⟩
      c.2.1.1
  · match i with
    | ⟨0, _⟩ =>
      exact ContactCurves.EnhancedKCH.hasArcClass_trivialStrip hJ b.1 one_pos hN hc
        ⟨0, by omega⟩ b.2.1.2
    | ⟨1, _⟩ =>
      exact ContactCurves.EnhancedKCH.hasArcClass_trivialStrip hJ b.1 one_pos hN hc
        ⟨1, by omega⟩ b.2.1.1

/-- Only the operators at positive punctures enter among the cocapping ones. -/
theorem hasSign_congr {E : LinkDisc K p J} {cap cocap cocap' : LinkChord K p → EndOperator} {σ : ℤˣ}
    (h : ∀ i, E.isPositive i = true → cocap' (E.chord i) = cocap (E.chord i))
    (hE : E.HasSign cap cocap σ) : E.HasSign cap cocap' σ := by
  have h1 : E.insertedAt cap cocap' = E.insertedAt cap cocap := funext fun i => by
    cases hi : E.isPositive i
    · rw [LinkDisc.insertedAt, LinkDisc.insertedAt, hi, cond_false, cond_false]
    · rw [LinkDisc.insertedAt, LinkDisc.insertedAt, hi, cond_true, cond_true, h i hi]
  rw [LinkDisc.hasSign_iff] at hE ⊢
  rw [h1]
  exact ⟨⟨hE.1.1, fun i => ⟨(hE.1.2 i).1, fun hi => h i hi ▸ (hE.1.2 i).2 hi⟩⟩, hE.2⟩

/-- Signs enter the count: operators that reverse the sign of every counted disc negate it. -/
theorem isSignedCount_neg {cap cap' cocap cocap' : LinkChord K p → EndOperator}
    {P : LinkDisc K p J → Prop} {V : Type} {W : LinkDisc K p J → V → Prop} {M : Type}
    [AddCommGroup M] {single : V → M} {x : M}
    (hs : ∀ D, P D → ∀ σ, D.HasSign cap cocap σ → D.HasSign cap' cocap' (-σ))
    (h : IsSignedCount cap cocap P W single x) : IsSignedCount cap' cocap' P W single (-x) := by
  obtain ⟨n, D, σ, w, hD, hinj, hex, rfl⟩ := h
  exact ⟨n, D, fun i => -σ i, w, fun i => ⟨(hD i).1, hs _ (hD i).1 _ (hD i).2.1, (hD i).2.2⟩, hinj,
    fun E hE => (hex E hE).imp fun i hi => ⟨hi.1, hs E hE _ hi.2.1, hi.2.2⟩, by simp⟩

/-- For regular data every disc that is counted, by a differential or by the product, is
regular. -/
theorem isRegular_of_counted (h : IsRegularLinkStructure K p J) {a c : LinkChord K p}
    (D : LinkDisc K p J) (hD : IsDifferentialDisc a D ∨ IsProductDisc a c D) : D.IsRegular :=
  h.regular D (hD.imp (fun h => h.1) fun h => h.1)

/-! ### The data -/

/-- The choices from which a triple is computed. -/
def choices (D : EnhancedKCHData K) : LinkChoices K :=
  ⟨D.point, D.acs, D.isRegular, D.normal, D.coord, D.isEndCoordinates, D.cap, D.isCapping, D.cocap,
    D.isCocapping⟩

/-- **All choices give one triple with one product**: the maps and the product are no further
choices beside the generic data, the capping paths and the operators, and they exist for all. -/
theorem existsUnique_of_choices (C : LinkChoices K) : ∃! D : EnhancedKCHData K, choices D = C :=
  ⟨C.enhanced, rfl, fun D h => by
    obtain ⟨C', rfl⟩ := D.exists_enhanced_eq
    exact congrArg LinkChoices.enhanced h⟩

/-- So all generic structures have a triple with its product. -/
theorem exists_of_isRegular (h : IsRegularLinkStructure K p J) :
    ∃ D : EnhancedKCHData K, p = D.point ∧ J = D.acs :=
  h.exists_enhancedKCHData

/-- Every knot has generic data after an isotopy. -/
theorem exists_data (K : SpaceKnot) :
    ∃ K' : SpaceKnot, K'.IsotopicB K ∧ Nonempty (EnhancedKCHData K') := by
  obtain ⟨K', C, -, -, -, -, -, h, -⟩ := exists_isSignedCount_meridian K
  exact ⟨K', h, ⟨C.enhanced⟩⟩

/-- So there are generic structures near every knot. -/
theorem exists_isRegularLinkStructure (K : SpaceKnot) :
    ∃ (K' : SpaceKnot) (p : Space) (J : Phase → Phase →L[ℝ] Phase), K'.IsotopicB K ∧
      IsRegularLinkStructure K' p J :=
  have ⟨K', h, ⟨D⟩⟩ := exists_data K
  ⟨K', D.point, D.acs, h, D.isRegular⟩

/-- **The product of chains descends to the triple**, for all data. -/
theorem exists_product (D : EnhancedKCHData K) : ∃ μ : ModKp D →+ ModPK D →+ RingKK D,
    D.product = some μ ∧ ∀ x y, μ (leftClass _ _ x) (rightClass _ _ y) =
      toCokernelRing D.dA (toDegreeZero (mu D (fromLowest x) (fromLowest y))) := by
  obtain ⟨C, rfl⟩ := D.exists_enhanced_eq
  exact ⟨_, rfl, (C.enhanced.product_eq_some_iff _).1 rfl⟩

/-- **The product is a map of bimodules** `R_Kp ⊗ R_pK → R_KK`. -/
theorem product_smul (D : EnhancedKCHData K) {μ : ModKp D →+ ModPK D →+ RingKK D}
    (hμ : μ ∈ D.product) (r s : RingKK D) (u : ModKp D) (v : ModPK D) :
    μ (r • u) (op s • v) = r * μ u v * s := by
  have h := (D.product_eq_some_iff μ).1 hμ
  obtain ⟨C, rfl⟩ := D.exists_enhanced_eq
  obtain ⟨x, rfl⟩ := leftClass_surjective _ _ u
  obtain ⟨y, rfl⟩ := rightClass_surjective _ _ v
  obtain ⟨r, rfl⟩ := toCokernelRing_surjective _ r
  obtain ⟨s, rfl⟩ := toCokernelRing_surjective _ s
  refine (congrArg₂ (fun u v => μ u v) (leftClass_smul r x).symm
    (rightClass_smul s y).symm).trans ((h _ _).trans ?_)
  refine ((LinkChoices.lowestProduct_smul_left C.hasFiniteCounts _ _ _).trans (congrArg _
    (LinkChoices.lowestProduct_smul_right C.hasFiniteCounts _ _ _))).trans ?_
  rw [← mul_assoc]
  exact congrArg (fun z => _ * z * _) (h x y).symm

/-- The map of `ℤ[l^±1, m^±1]` to the ring is determined by the classes of the torus. -/
theorem torus_unique (D : EnhancedKCHData K)
    {f : MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ)) →+* RingKK D}
    (h : ∀ γ, f (MonoidAlgebra.of ℤ _ γ) = torusClass D.dA γ) : f = D.torus :=
  MonoidAlgebra.ringHom_ext' (RingHom.ext_int _ _)
    (MonoidHom.ext fun γ => (h γ).trans (D.torus_of γ).symm)

/-- For all data the discs with one positive puncture are regular. -/
theorem isRegular_disc (D : EnhancedKCHData K) (E : LinkDisc K D.point D.acs)
    (h : E.IsDifferentialShape) : E.IsRegular :=
  D.isRegular.regular E (Or.inl h)

/-- The point of the data is off the knot, and the structure is cylindrical. -/
theorem point_notMem (D : EnhancedKCHData K) : (∀ s, K 0 s ≠ D.point) ∧ IsCylindrical D.acs :=
  ⟨D.isRegular.notMem, D.isRegular.cylindrical⟩

/-- **Far away the structure of the data is the standard one**, and there are data. -/
theorem acs_standard_far : (∃ K : SpaceKnot, Nonempty (EnhancedKCHData K)) ∧
    ∀ (K : SpaceKnot) (D : EnhancedKCHData K), IsCylindrical D.acs ∧
      ∃ R, ∀ x : Phase, x.2 ≠ 0 → R ≤ ‖x.1‖ → ∀ v, D.acs x v = standard x v :=
  ⟨(exists_data Knot.unknot).imp fun _ h => h.2,
    fun _ D => ⟨D.isRegular.cylindrical, exists_eq_standard D.isRegular⟩⟩

/-- The two operators of a mixed chord of the product have four equations together. -/
theorem cap_add_cocap_data (D : EnhancedKCHData K) (c : FromKnotChord K D.point 1) :
    (D.cap c.1).index = 3 ∧ (D.cocap ⟨c.1, c.2.1⟩).index = 1 := by
  have h1 := (D.isCapping c.1).1
  have h2 := (D.isCocapping ⟨c.1, c.2.1⟩).1.2.1
  simp only [LinkChord.capIndex, LinkChord.cocapIndex, c.2.2] at h1 h2
  exact ⟨h1, h2⟩

/-- The mixed chords of the data have degree `0` or `1` to the knot and `1` or `2` from it, so that
every word of lowest degree is a cycle. -/
theorem degree_range_data (D : EnhancedKCHData K) :
    (∀ a : AnyToKnotChord K D.point, a.1.degree ≤ 1) ∧
      ∀ c : AnyFromKnotChord K D.point, 1 ≤ c.1.degree ∧ c.1.degree ≤ 2 :=
  ⟨fun a => (degree_range D.isRegular.notMem a.1).2.1 a.2,
    fun c => (degree_range D.isRegular.notMem c.1).2.2 c.2⟩

/-! ### The ring and the modules -/

/-- The longitude. -/
def lon : Multiplicative (ℤ × ℤ) := Multiplicative.ofAdd (1, 0)

/-- The meridian. -/
def mer : Multiplicative (ℤ × ℤ) := Multiplicative.ofAdd (0, 1)

/-- A ring map that kills the values of the differential factors uniquely through the ring. -/
theorem existsUnique_lift (D : EnhancedKCHData K) {S : Type} [Ring S]
    (φ : ChordAlgebra (PureChord K D.point 0) →+* S) (h : ∀ c, φ (D.dA c) = 0) :
    ∃! ψ : RingKK D →+* S, ψ.comp (toCokernelRing D.dA) = φ := by
  refine ⟨RingQuot.lift ⟨φ, fun x y ⟨c, hx, hy⟩ => by rw [hx, hy, h, map_zero]⟩,
    RingHom.ext fun x => RingQuot.lift_mkRingHom_apply φ _ x, fun ψ hψ => RingHom.ext fun x => ?_⟩
  obtain ⟨x, rfl⟩ := toCokernelRing_surjective D.dA x
  exact (RingHom.congr_fun hψ x).trans (RingQuot.lift_mkRingHom_apply φ _ x).symm

/-- **The ring of an unknot** is `ℤ[l^±1, m^±1]` modulo `(1 + l) (1 + m)`, with the map that this
gives: for all data, and some unknot has data. -/
theorem ringKK_unknot :
    (∀ (K : SpaceKnot) (D : EnhancedKCHData K), K.IsotopicB Knot.unknot →
      ∃ f : MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ)) ⧸ Ideal.span
          {(1 + MonoidAlgebra.of ℤ _ lon) * (1 + MonoidAlgebra.of ℤ _ mer)} ≃+* RingKK D,
        ∀ t, f (Ideal.Quotient.mk _ t) = D.torus t) ∧
    ∃ K : SpaceKnot, K.IsotopicB Knot.unknot ∧ Nonempty (EnhancedKCHData K) := by
  refine ⟨fun K D hK => ?_, exists_data Knot.unknot⟩
  obtain ⟨C, rfl⟩ := D.exists_enhanced_eq
  obtain ⟨f, hf⟩ := LinkChoices.exists_ringEquiv_unknot C.hasFiniteCounts hK
  exact ⟨f, RingHom.congr_fun (torus_unique C.enhanced
    (f := (RingEquiv.toRingHom f).comp (Ideal.Quotient.mk _)) hf)⟩

/-- **The ring of a trefoil is not commutative.** -/
theorem ringKK_leftTrefoil (D : EnhancedKCHData K) (hK : K.IsotopicB Knot.leftTrefoil) :
    ∃ r s : RingKK D, r * s ≠ s * r := by
  obtain ⟨C, rfl⟩ := D.exists_enhanced_eq
  exact LinkChoices.exists_mul_ne_mul_leftTrefoil C.hasFiniteCounts hK

/-- **The modules and the product of an unknot**, for all data: each module has one generator, with
annihilator the multiples of `1 + l`, and the product of the two generators is `1 + m`. -/
theorem modules_unknot (D : EnhancedKCHData K) (hK : K.IsotopicB Knot.unknot) :
    ∃ (x : ModKp D) (y : ModPK D), (∀ v, ∃ r : RingKK D, v = r • x) ∧
      (∀ v, ∃ r : RingKK D, v = op r • y) ∧
      (∀ r : RingKK D, r • x = 0 ↔ ∃ s, r = s * (1 + torusClass _ lon)) ∧
      (∀ r : RingKK D, op r • y = 0 ↔ ∃ s, r = s * (1 + torusClass _ lon)) ∧
      ∃ μ ∈ D.product, μ x y = 1 + torusClass _ mer := by
  obtain ⟨C, rfl⟩ := D.exists_enhanced_eq
  obtain ⟨x, y, hx, hy, hx0, hy0, h⟩ := LinkChoices.exists_generators_unknot C.hasFiniteCounts hK
  exact ⟨leftClass _ _ x, rightClass _ _ y, hx, hy, hx0, hy0, _, rfl,
    ((C.enhanced.product_eq_some_iff _).1 rfl x y).trans h⟩

/-- The ring of an unknot has the characters with `(1 + l) (1 + m) = 0`. -/
theorem exists_ringHom_unknot (D : EnhancedKCHData K) (hK : K.IsotopicB Knot.unknot) {u v : ℤˣ}
    (h : (1 + u : ℤ) * (1 + v) = 0) :
    ∃ ψ : RingKK D →+* ℤ, ψ (torusClass _ lon) = u ∧ ψ (torusClass _ mer) = v := by
  obtain ⟨C, rfl⟩ := D.exists_enhanced_eq
  obtain ⟨φ, hφ, h1⟩ := LinkChoices.exists_ringHom_unknot h hK C.hasFiniteCounts
  obtain ⟨ψ, hψ, -⟩ := existsUnique_lift C.enhanced φ hφ
  have h2 (γ) : ψ (torusClass C.enhanced.dA γ) = φ (wordElement (Monoid.Coprod.inl γ)) :=
    RingHom.congr_fun hψ _
  exact ⟨ψ, (h2 _).trans ((h1 _).trans (by simp [lon])),
    (h2 _).trans ((h1 _).trans (by simp [mer]))⟩

/-- In the ring of an unknot the meridian is not `-1`, so that the product there is not zero. -/
theorem one_add_mer_ne_zero (D : EnhancedKCHData K) (hK : K.IsotopicB Knot.unknot) :
    (1 + torusClass D.dA mer : RingKK D) ≠ 0 := fun h => by
  obtain ⟨ψ, -, hψ⟩ := exists_ringHom_unknot D hK (u := -1) (v := 1) (by simp)
  simpa [hψ] using congrArg ψ h

/-- The ring of an unknot commutes. -/
theorem mul_comm_unknot (D : EnhancedKCHData K) (hK : K.IsotopicB Knot.unknot) (r s : RingKK D) :
    r * s = s * r := by
  obtain ⟨f, -⟩ := ringKK_unknot.1 K D hK
  exact f.symm.injective ((map_mul f.symm r s).trans
    ((mul_comm _ _).trans (map_mul f.symm s r).symm))

/-- A module over a commutative ring is not free if it has one generator, not zero, that a nonzero
element kills. -/
theorem not_free {S M : Type} [Ring S] [AddCommGroup M] [Module S M] {u : S} (hu : u ≠ 0)
    (hS : ∀ r : S, u * r = r * u) {x : M} (hx : ∀ v, ∃ r : S, v = r • x) (hx0 : x ≠ 0)
    (hux : u • x = 0) : ¬ Module.Free S M := fun h => by
  have : Nontrivial M := ⟨x, 0, hx0⟩
  let b := Module.Free.chooseBasis S M
  obtain ⟨i⟩ := b.index_nonempty
  obtain ⟨r, hr⟩ := hx (b i)
  have h1 : u • b i = 0 := by rw [hr, smul_smul, hS, ← smul_smul, hux, smul_zero]
  have h2 := congrArg (fun v => b.repr v i) h1
  simp at h2
  exact hu h2

/-- **The modules need not be free**: those of an unknot are not. -/
theorem exists_not_free : ∃ (K : SpaceKnot) (D : EnhancedKCHData K), K.IsotopicB Knot.unknot ∧
    ¬ Module.Free (RingKK D) (ModKp D) ∧ ¬ Module.Free (RingKK D)ᵐᵒᵖ (ModPK D) := by
  obtain ⟨K, hK, ⟨D⟩⟩ := exists_data Knot.unknot
  obtain ⟨x, y, hx, hy, hx0, hy0, -⟩ := modules_unknot D hK
  obtain ⟨ψ, hψ, -⟩ := exists_ringHom_unknot D hK (u := 1) (v := -1) (by simp)
  obtain ⟨χ, hχ, -⟩ := exists_ringHom_unknot D hK (u := -1) (v := 1) (by simp)
  have hu : 1 + torusClass D.dA lon ≠ 0 := fun h => by simpa [hψ] using congrArg ψ h
  have h1 : ¬ ∃ s, (1 : RingKK D) = s * (1 + torusClass _ lon) := fun ⟨s, hs⟩ => by
    simpa [hχ] using congrArg χ hs
  have hc := mul_comm_unknot D hK
  exact ⟨K, D, hK, not_free hu (hc _) hx (fun h => h1 ((hx0 1).1 (by rw [h, smul_zero])))
    ((hx0 _).2 ⟨1, (one_mul _).symm⟩), not_free (MulOpposite.op_ne_zero_iff _ |>.2 hu)
    (fun r => MulOpposite.unop_injective (hc _ _)) (fun v => (hy v).imp' op fun _ => id)
    (fun h => h1 ((hy0 1).1 (by rw [h, smul_zero]))) ((hy0 _).2 ⟨1, (one_mul _).symm⟩)⟩

/-- **The product of an unknot is not zero**: for all data, and some unknot has data. -/
theorem product_unknot :
    (∀ (K : SpaceKnot) (D : EnhancedKCHData K), K.IsotopicB Knot.unknot →
      ∃ μ ∈ D.product, ∃ u v, μ u v ≠ 0) ∧
    ∃ K : SpaceKnot, K.IsotopicB Knot.unknot ∧ Nonempty (EnhancedKCHData K) :=
  ⟨fun _ D hK => have ⟨x, y, _, _, _, _, μ, hμ, h⟩ := modules_unknot D hK
    ⟨μ, hμ, x, y, fun h0 => one_add_mer_ne_zero D hK (h.symm.trans h0)⟩, exists_data Knot.unknot⟩

/-- The map of `ℤ[l^±1, m^±1]` takes the longitude to its own class, not to that of the reversed
one, which differs. -/
theorem exists_torus_lon : ∃ (K : SpaceKnot) (D : EnhancedKCHData K),
    D.torus (MonoidAlgebra.of ℤ _ lon) = torusClass D.dA lon ∧
      torusClass D.dA lon ≠ torusClass D.dA lon⁻¹ := by
  obtain ⟨K, hK, ⟨D⟩⟩ := exists_data Knot.unknot
  obtain ⟨f, hf⟩ := ringKK_unknot.1 K D hK
  refine ⟨K, D, D.torus_of _, fun h => ?_⟩
  rw [← D.torus_of, ← D.torus_of, ← hf, ← hf, f.injective.eq_iff, Ideal.Quotient.eq,
    Ideal.mem_span_singleton] at h
  let χ : Multiplicative (ℤ × ℤ) →* ℚ := (Units.coeHom ℚ).comp
    ((zpowersHom ℚˣ (.mk0 2 two_ne_zero)).comp (AddMonoidHom.toMultiplicative (.fst ℤ ℤ)) *
      (zpowersHom ℚˣ (-1)).comp (AddMonoidHom.toMultiplicative (.snd ℤ ℤ)))
  have h1 := map_dvd (MonoidAlgebra.lift ℤ ℚ _ χ) h
  simp [χ, lon, mer] at h1
  norm_num at h1

/-! ### The product on chains -/

/-- In all degrees the product of two chords with coefficients keeps the order. -/
theorem mu_single (D : EnhancedKCHData K) (a : AnyToKnotChord K D.point)
    (b : AnyFromKnotChord K D.point) (r s : ChordAlgebra (AnyPureChord K D.point)) :
    mu D (Finsupp.single a r) (Finsupp.single b s) = r * D.chordProduct a b * s := by
  simp [mu, extendProduct, Finsupp.sum_single_index]

/-- The product of two chords is the count of discs. -/
theorem mu_single_one (D : EnhancedKCHData K) (a : AnyToKnotChord K D.point)
    (b : AnyFromKnotChord K D.point) :
    mu D (Finsupp.single a 1) (Finsupp.single b 1) = D.chordProduct a b := by
  rw [mu_single, one_mul, mul_one]

/-- **The product has degree `-1`**: that of two chords is a combination of words of degree one less
than the two together, the classes of the torus having degree zero. -/
theorem mu_degree (D : EnhancedKCHData K) (a : AnyToKnotChord K D.point)
    (b : AnyFromKnotChord K D.point) : mu D (Finsupp.single a 1) (Finsupp.single b 1) ∈
      Submodule.span ℤ {x | ∃ (m : ℕ) (β : Fin (m + 1) → Multiplicative (ℤ × ℤ))
        (e : Fin m → AnyPureChord K D.point),
        ∑ i, ((e i).1.degree : ℤ) = a.1.degree + b.1.degree - 1 ∧
          x = wordElement (alternatingWord β e)} := by
  obtain ⟨n, E, σ, w, hE, -, -, hx⟩ := (D.isCount_chordProduct a b _).2 rfl
  rw [mu_single, one_mul, mul_one, hx]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  obtain ⟨hP, -, m, hm, β, e, ⟨_, he, -⟩, hw⟩ := hE i
  refine ⟨m, β, e, ?_, congrArg _ hw⟩
  rw [← sum_degree_of_isProductDisc hP hm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← (he k).2]
  simp only [zero_add]

/-- The part of degree `0` gives back what came from degree `0`. -/
theorem toDegreeZero_fromDegreeZero (x : ChordAlgebra (PureChord K p 0)) :
    toDegreeZero (fromDegreeZero x) = x := by
  suffices h : toDegreeZero.comp fromDegreeZero = RingHom.id (ChordAlgebra (PureChord K p 0)) from
    RingHom.congr_fun h x
  refine MonoidAlgebra.ringHom_ext (fun r => RingHom.congr_fun (RingHom.ext_int
    ((toDegreeZero.comp fromDegreeZero).comp MonoidAlgebra.singleOneRingHom)
    MonoidAlgebra.singleOneRingHom) r) (fun w => ?_)
  induction w using Monoid.Coprod.induction_on with
  | inl γ => simp [toDegreeZero, fromDegreeZero]
  | inr b =>
    induction b using FreeMonoid.inductionOn with
    | one => simp [← MonoidAlgebra.one_def]
    | of c => simp [toDegreeZero, fromDegreeZero, c.2.2, wordElement]
    | mul u v hu hv =>
      rw [map_mul, ← MonoidAlgebra.of_apply, map_mul, map_mul, MonoidAlgebra.of_apply,
        MonoidAlgebra.of_apply, hu, hv, map_mul]
  | mul u v hu hv =>
    rw [← MonoidAlgebra.of_apply, map_mul, map_mul, MonoidAlgebra.of_apply,
      MonoidAlgebra.of_apply, hu, hv, map_mul]

/-- Between chords of lowest degree the product lies in the algebra of degree `0`, so that its
reading there loses nothing. -/
theorem chordProduct_lowest (D : EnhancedKCHData K)
    (a : ToKnotChord K D.point 0) (c : FromKnotChord K D.point 1) :
    D.chordProduct ⟨a.1, a.2.1⟩ ⟨c.1, c.2.1⟩ =
      fromDegreeZero (toDegreeZero (D.chordProduct ⟨a.1, a.2.1⟩ ⟨c.1, c.2.1⟩)) := by
  obtain ⟨n, E, σ, w, hE, -, -, hx⟩ :=
    (D.isCount_chordProduct ⟨a.1, a.2.1⟩ ⟨c.1, c.2.1⟩ _).2 rfl
  rw [hx, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨hP, -, m, hm, β, b, ⟨hle, hb, -⟩, hw⟩ := hE i
  have h0 : ∀ k : Fin m, (b k).1.degree = 0 := fun k => by
    rw [← (hb k).2]
    exact degree_eq_zero_of_isProductDisc hP a.2.2 c.2.2 _ (by simp only []; omega)
  have he : fromDegreeZero (wordElement (alternatingWord β fun k : Fin m =>
      (⟨(b k).1, (b k).2, h0 k⟩ : PureChord K D.point 0))) =
        wordElement (alternatingWord β b) := by
    simp [fromDegreeZero, wordElement, alternatingWord, map_list_prod, List.map_ofFn,
      Function.comp_def]
  rw [map_zsmul, map_zsmul, hw, ← he, toDegreeZero_fromDegreeZero]

/-- Every knot has a chord: one between two points as far apart as possible. -/
theorem exists_isPure (K : SpaceKnot) (p : Space) : ∃ c : LinkChord K p, c.IsPure := by
  have hcont : Continuous (K 0) := (K.contDiff 0).continuous
  have hdiff (s : ℝ) : HasDerivAt (K 0) (deriv (K 0) s) s :=
    ((K.contDiff 0).differentiable (by simp) s).hasDerivAt
  obtain ⟨⟨_, _⟩, ⟨⟨s, rfl⟩, t, rfl⟩, hmax⟩ :=
    (((K.periodic 0).compact_of_continuous Real.two_pi_pos.ne' hcont).prod
      ((K.periodic 0).compact_of_continuous Real.two_pi_pos.ne' hcont)).exists_isMaxOn
      ⟨(K 0 0, K 0 0), ⟨0, rfl⟩, 0, rfl⟩
      (f := fun q : Space × Space => ⟪q.1 - q.2, q.1 - q.2⟫) (by fun_prop)
  have hle (s' t' : ℝ) : ⟪K 0 s' - K 0 t', K 0 s' - K 0 t'⟫ ≤ ⟪K 0 s - K 0 t, K 0 s - K 0 t⟫ :=
    hmax (show ((K 0 s', K 0 t') : Space × Space) ∈ _ from ⟨⟨s', rfl⟩, t', rfl⟩)
  have hs : ⟪K 0 s - K 0 t, deriv (K 0) s⟫ = 0 := by
    have h := ((hdiff s).sub_const (K 0 t)).inner ℝ ((hdiff s).sub_const (K 0 t))
    have h1 := IsLocalMax.hasDerivAt_eq_zero (Filter.Eventually.of_forall fun s' => hle s' t) h
    rw [real_inner_comm] at h1
    linarith [real_inner_comm (deriv (K 0) s) (K 0 s - K 0 t)]
  have ht : ⟪K 0 s - K 0 t, deriv (K 0) t⟫ = 0 := by
    have h := ((hdiff t).const_sub (K 0 s)).inner ℝ ((hdiff t).const_sub (K 0 s))
    have h1 := IsLocalMax.hasDerivAt_eq_zero (Filter.Eventually.of_forall fun t' => hle s t') h
    simp only [inner_neg_left, inner_neg_right] at h1
    linarith [real_inner_comm (deriv (K 0) t) (K 0 s - K 0 t)]
  have hst : K 0 s ≠ K 0 t := fun h => by
    have h1 := hle 0 Real.pi
    rw [h, sub_self, inner_zero_left, real_inner_self_nonpos, sub_eq_zero] at h1
    obtain ⟨-, k, hk⟩ := K.injective h1
    have h2 : ((-1 : ℤ) : ℝ) = (2 * k : ℤ) := mul_right_cancel₀ Real.pi_pos.ne' (by
      push_cast
      linarith)
    have := Int.cast_injective h2
    omega
  obtain ⟨c, -⟩ := exists_reebChord hst (Prod.ext hs (neg_eq_zero.2 ht))
  exact ⟨c.toLinkChord p, c.isPure_toLinkChord⟩

/-- **A value of the product.**  Near every knot there are data for which the product of two chords
is, up to signs, the sum of two classes of the torus that differ by a meridian. -/
theorem exists_mu (K : SpaceKnot) :
    ∃ (K' : SpaceKnot) (D : EnhancedKCHData K') (a : AnyToKnotChord K' D.point)
      (b : AnyFromKnotChord K' D.point) (σ τ : ℤˣ) (γ : Multiplicative (ℤ × ℤ)),
        K'.IsotopicB K ∧ (a.1.degree = 0 ∧ b.1.degree = 1) ∧
        Nonempty (AnyPureChord K' D.point) ∧
        ∀ r s, mu D (Finsupp.single a r) (Finsupp.single b s) =
          r * ((σ : ℤ) • wordElement (Monoid.Coprod.inl γ) +
            (τ : ℤ) • wordElement (Monoid.Coprod.inl (γ * mer))) * s := by
  obtain ⟨K', C, a, b, σ, τ, γ, h, h1⟩ := exists_isSignedCount_meridian K
  obtain ⟨c, hc⟩ := exists_isPure K' C.point
  refine ⟨K', C.enhanced, ⟨a.1, a.2.1⟩, ⟨b.1, b.2.1⟩, σ, τ, γ, h, ⟨a.2.2, b.2.2⟩,
    ⟨c, hc⟩, fun r s => ?_⟩
  rw [mu_single, ← (C.enhanced.isCount_chordProduct ⟨a.1, a.2.1⟩ ⟨b.1, b.2.1⟩ _).1 h1]
  rfl

/-- The coefficient of one of two classes that differ by a meridian. -/
theorem coeff_value {A : Type} (σ τ : ℤˣ) (γ : Multiplicative (ℤ × ℤ)) :
    MonoidAlgebra.coeff ((σ : ℤ) • wordElement (Monoid.Coprod.inl γ) +
      (τ : ℤ) • wordElement (Monoid.Coprod.inl (γ * mer)) : ChordAlgebra A)
        (Monoid.Coprod.inl γ) = σ := by
  have h : (Monoid.Coprod.inl γ * Monoid.Coprod.inl mer : ChordWord A) ≠ Monoid.Coprod.inl γ :=
    fun h => by
      rw [← map_mul] at h
      simpa [mer] using Monoid.Coprod.inl_injective h
  simp [wordElement, MonoidAlgebra.coeff_single, h]

/-- The chord to the point from the farthest point of the knot has degree `2`. -/
theorem exists_degree_two (D : EnhancedKCHData K) :
    ∃ b : AnyFromKnotChord K D.point, b.1.degree = 2 := by
  let f (s : ℝ) : ℝ := ‖K 0 s - D.point‖ ^ 2 / 2
  have hK (s : ℝ) : HasDerivAt (K 0) (deriv (K 0) s) s :=
    ((K.contDiff 0).differentiable (by simp) s).hasDerivAt
  have hf (s : ℝ) : deriv f s = ⟪K 0 s - D.point, deriv (K 0) s⟫ :=
    (((hK s).sub_const _).norm_sq.div_const 2).deriv.trans (by ring)
  obtain ⟨_, ⟨s, rfl⟩, hmax⟩ := ((K.periodic 0).compact_of_continuous Real.two_pi_pos.ne'
    (K.contDiff 0).continuous).exists_isMaxOn ⟨K 0 0, 0, rfl⟩
    (f := fun x => ‖x - D.point‖ ^ 2 / 2) (by fun_prop)
  have hle (t : ℝ) : f t ≤ f s := hmax ⟨t, rfl⟩
  have h0 : deriv f s = 0 := IsLocalMax.deriv_eq_zero (.of_forall hle)
  obtain ⟨-, c, hc, hcs, -⟩ := exists_mixed D.isRegular.notMem ((hf s).symm.trans h0)
  obtain ⟨-, -, h2, -⟩ := kinds D.isRegular.notMem c
  have h3 := D.isRegular.nondegenerate.mixed s ((hf s).symm.trans h0)
  refine ⟨⟨c, hc⟩, ?_⟩
  rw [LinkChord.degree, dif_neg fun g => h2 ⟨g, hc⟩, if_pos hc, hcs,
    if_pos (lt_of_le_of_ne (not_lt.1 fun h4 => ?_) h3)]
  rw [footHessian_eq_deriv] at h3 h4
  have h5 := isLocalMin_of_deriv_deriv_pos h4 h0
    ((((hK s).continuousAt.sub continuousAt_const).norm.pow 2).div_const 2)
  have h6 : f =ᶠ[𝓝 s] fun _ => f s := h5.mono fun t ht => le_antisymm (hle t) ht
  exact h3 (h6.deriv.deriv_eq.trans (by simp))

/-- **The product depends on both chords.** -/
theorem exists_mu_ne (K : SpaceKnot) : ∃ (K' : SpaceKnot) (D : EnhancedKCHData K')
    (a : AnyToKnotChord K' D.point) (b b' : AnyFromKnotChord K' D.point),
    K'.IsotopicB K ∧ mu D (Finsupp.single a 1) (Finsupp.single b 1) ≠
      mu D (Finsupp.single a 1) (Finsupp.single b' 1) := by
  obtain ⟨K', D, a, b, σ, τ, γ, hK, ⟨ha, -⟩, -, h⟩ := exists_mu K
  obtain ⟨b', hb⟩ := exists_degree_two D
  refine ⟨K', D, a, b, b', hK, fun h1 => ?_⟩
  have h2 : MonoidAlgebra.coeff (mu D (Finsupp.single a 1) (Finsupp.single b' 1))
      (Monoid.Coprod.inl γ) = 0 := by
    refine Submodule.span_induction ?_ (by simp) (fun x y _ _ hx hy => by simp [hx, hy])
      (fun n x _ hx => by simp [hx, -zsmul_eq_mul]) (mu_degree D a b')
    rintro _ ⟨m, β, e, he, rfl⟩
    have h3 : alternatingWord β e ≠ Monoid.Coprod.inl γ := fun h3 => by
      have h4 := toAdd_wordDegree_alternatingWord (fun c => (c.1.degree : ℤ)) β e
      rw [h3, he, ha, hb] at h4
      simp [wordDegree] at h4
    simp [wordElement, MonoidAlgebra.coeff_single, h3]
  rw [← h1, h, one_mul, mul_one, coeff_value] at h2
  exact σ.ne_zero h2

/-- **The product depends on the signs**: with another capping operator at a chord to the knot the
product with it is the negative, and some are not zero. -/
theorem exists_mu_neg (K : SpaceKnot) :
    ∃ (K' : SpaceKnot) (D D' : EnhancedKCHData K') (a : AnyToKnotChord K' D.point)
      (b : AnyFromKnotChord K' D.point) (a' : AnyToKnotChord K' D'.point)
      (b' : AnyFromKnotChord K' D'.point) (γ : Multiplicative (ℤ × ℤ)), K'.IsotopicB K ∧
        (D'.point = D.point ∧ D'.acs = D.acs) ∧
        (a'.1.start = a.1.start ∧ a'.1.length = a.1.length) ∧
        (b'.1.start = b.1.start ∧ b'.1.length = b.1.length) ∧
        MonoidAlgebra.coeff (mu D' (Finsupp.single a' 1) (Finsupp.single b' 1))
            (Monoid.Coprod.inl γ) =
          -MonoidAlgebra.coeff (mu D (Finsupp.single a 1) (Finsupp.single b 1))
            (Monoid.Coprod.inl γ) ∧
        MonoidAlgebra.coeff (mu D (Finsupp.single a 1) (Finsupp.single b 1))
          (Monoid.Coprod.inl γ) ≠ 0 := by
  classical
  obtain ⟨K', C, a, b, σ, τ, γ, hK, h1⟩ := exists_isSignedCount_meridian K
  have hi : 0 < (C.cap a.1).index := by
    rw [(C.isCapping a.1).1]
    exact Nat.succ_pos _
  have hne {c : LinkChord K' C.point} (hc : c.IsPure ∨ c.IsFromKnot) : c ≠ a.1 := by
    rintro rfl
    obtain ⟨s, hs, -⟩ := hc.elim (fun h => h.1) fun h => h.1
    exact C.isRegular.notMem s (hs.trans a.2.1.1.1)
  let cap := Function.update C.cap a.1 ((C.cap a.1).negForm ⟨0, hi⟩)
  have hcap {c : LinkChord K' C.point} (hc : c.IsPure ∨ c.IsFromKnot) : cap c = C.cap c :=
    Function.update_of_ne (hne hc) _ _
  have h : ∀ c, IsCapping C.acs c (cap c) := fun c => by
    rcases eq_or_ne c a.1 with hc | hc
    · rw [hc, show cap a.1 = (C.cap a.1).negForm ⟨0, hi⟩ from Function.update_self ..]
      exact (C.isCapping a.1).negForm _
    · rw [show cap c = C.cap c from Function.update_of_ne hc _ _]
      exact C.isCapping c
  have h' : ∀ c, IsCocapping C.acs c.1 (C.cocap c) ∧
      AreCoherent C.acs c.1 (cap c.1) (C.cocap c) := fun c => by
    rw [hcap (Or.inr c.2)]
    exact C.isCocapping c
  let C' : LinkChoices K' := { C with cap := cap, isCapping := h, isCocapping := h' }
  let a₀ : AnyToKnotChord K' C.point := ⟨a.1, a.2.1⟩
  let b₀ : AnyFromKnotChord K' C.point := ⟨b.1, b.2.1⟩
  have h2 : C'.enhanced.chordProduct a₀ b₀ = -C.enhanced.chordProduct a₀ b₀ := by
    refine ((C'.enhanced.isCount_chordProduct a₀ b₀ _).1 (isSignedCount_neg
      (fun E hE ρ hρ => ?_) ((C.enhanced.isCount_chordProduct a₀ b₀ _).2 rfl))).symm
    obtain ⟨⟨-, h0, hpos, hfrom, hneg⟩, htop, hlast, hpure, -⟩ := hE
    have hc (j : Fin E.arity) : (E.chord j).IsPure ∨ (E.chord j).IsFromKnot := by
      rcases Nat.lt_or_ge ((j : ℕ) + 1) E.arity with hj | hj
      · exact Or.inl (hpure j hj)
      · exact Or.inr (hlast j (by omega) ▸ b.2.1)
    refine hasSign_congr (fun j hj => ?_) (hρ.negForm (cap' := cap) (i := ⟨0, htop ▸ hi⟩) ?_
      fun j => hcap (hc j))
    · by_cases hj' : (E.chord j).IsFromKnot
      · have e (cap : LinkChord K' C.point → EndOperator) :
            insertedCocap cap C.cocap (E.chord j) = C.cocap ⟨_, hj'⟩ := dif_pos hj'
        exact (e _).trans (e _).symm
      · have e (cap : LinkChord K' C.point → EndOperator) :
            insertedCocap cap C.cocap (E.chord j) = cap (E.chord j) := dif_neg hj'
        exact (e _).trans ((hcap (hc j)).trans (e _).symm)
    · have key : ∀ c (_ : c = a.1) (h : 0 < (C.cap c).index),
          cap c = (C.cap c).negForm ⟨0, h⟩ := by
        rintro _ rfl h
        exact Function.update_self ..
      exact key _ htop _
  have h3 : MonoidAlgebra.coeff (C.enhanced.chordProduct a₀ b₀) (Monoid.Coprod.inl γ) = σ := by
    rw [← (C.enhanced.isCount_chordProduct a₀ b₀ _).1 h1]
    exact coeff_value σ τ γ
  have h4 := mu_single_one C.enhanced a₀ b₀
  have h5 := (mu_single_one C'.enhanced a₀ b₀).trans h2
  refine ⟨K', C.enhanced, C'.enhanced, a₀, b₀, a₀, b₀, γ, hK, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩,
    ?_, ?_⟩
  · rw [h5, h4, MonoidAlgebra.coeff_neg]
    rfl
  · rw [h4, h3]
    exact σ.ne_zero

/-! ### Isomorphic triples -/

/-- **The triple is an invariant**: all data on isotopic knots give isomorphic triples. -/
theorem isomorphicFixingTorus_of_isotopicB (h : K.IsotopicB K') (D : EnhancedKCHData K)
    (D' : EnhancedKCHData K') : D.IsomorphicFixingTorus D' :=
  .of_isotopicB h D D'

/-- To have isomorphic triples is an equivalence relation. -/
theorem isomorphicFixingTorus_equivalence :
    Equivalence fun x y : (K : SpaceKnot) × EnhancedKCHData K => x.2.IsomorphicFixingTorus y.2 where
  refl x := isomorphicFixingTorus_of_isotopicB (.refl x.1) x.2 x.2
  symm := fun ⟨μ, hμ, μ', hμ', f, g, h, hg, hh, ht, hp⟩ => ⟨μ', hμ', μ, hμ, f.symm, g.symm, h.symm,
    fun r x => g.injective (by simp [hg]), fun r y => h.injective (by simp [hh]),
    fun t => f.injective (by simp [ht]), fun x y => f.injective (by simp [hp])⟩
  trans := fun ⟨μ, hμ, _, h₁, f, g, h, hg, hh, ht, hp⟩ ⟨_, h₂, ν, hν, f', g', h', hg', hh', ht', hp'⟩ =>
    ⟨μ, hμ, ν, hν, f.trans f', g.trans g', h.trans h', fun r x => by simp [hg, hg'],
      fun r y => by simp [hh, hh'], fun t => by simp [ht, ht'],
      fun x y => by simp [hp, Option.mem_unique h₁ h₂, hp']⟩

/-- **Isomorphisms of triples are linear.**  The classes of the torus that fix the left module of
the one triple fix that of the other, and likewise for the right modules. -/
theorem smul_eq_self_iff_of_areIsomorphic {R R' M M' N N' : Type} [Ring R] [Ring R']
    [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R' M'] [AddCommGroup N] [Module Rᵐᵒᵖ N]
    [AddCommGroup N'] [Module R'ᵐᵒᵖ N'] {torus : MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ)) →+* R}
    {product : M →+ N →+ R} {torus' : MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ)) →+* R'}
    {product' : M' →+ N' →+ R'} (h : AreIsomorphicTriples torus product torus' product')
    (t : MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) :
    ((∀ x : M, torus t • x = x) ↔ ∀ x : M', torus' t • x = x) ∧
      ((∀ y : N, op (torus t) • y = y) ↔ ∀ y : N', op (torus' t) • y = y) := by
  obtain ⟨f, g, k, hg, hk, hf, -⟩ := h
  constructor
  · rw [g.surjective.forall]
    simp only [← hf, ← hg, g.injective.eq_iff]
  · rw [k.surjective.forall]
    simp only [← hf, ← hk, k.injective.eq_iff]

/-- The exchange of longitude and meridian. -/
def swapTorus : MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ)) →+*
    MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ)) :=
  MonoidAlgebra.mapDomainRingHom ℤ (AddMonoidHom.toMultiplicative
    ((AddMonoidHom.snd ℤ ℤ).prod (AddMonoidHom.fst ℤ ℤ)))

/-- **Isomorphisms keep the classes of the torus and the product.**  The triple of an unknot is
isomorphic to itself, but not to the one with longitude and meridian exchanged, nor to the one with
product zero. -/
theorem exists_not_areIsomorphic : ∃ (K : SpaceKnot) (D : EnhancedKCHData K)
    (μ : ModKp D →+ ModPK D →+ RingKK D), μ ∈ D.product ∧ D.IsomorphicFixingTorus D ∧
      ¬ AreIsomorphicTriples D.torus μ (D.torus.comp swapTorus) μ ∧
      ¬ AreIsomorphicTriples D.torus μ D.torus (0 : ModKp D →+ ModPK D →+ RingKK D) := by
  obtain ⟨K, hK, ⟨D⟩⟩ := exists_data Knot.unknot
  obtain ⟨x, y, hx, -, hx0, -, μ, hD, hxy⟩ := modules_unknot D hK
  refine ⟨K, D, μ, hD, isomorphicFixingTorus_of_isotopicB (.refl K) D D,
    fun ⟨f, g, k, hg, _, hf, _⟩ => ?_, fun ⟨f, g, k, _, _, _, hμ⟩ => ?_⟩
  · have hl : f (1 + torusClass D.dA lon) = 1 + torusClass D.dA mer := by
      rw [map_add, map_one, ← D.torus_of, hf, ← D.torus_of]
      simp [swapTorus, lon, mer]
    obtain ⟨r, hr⟩ := hx (g.symm x)
    have h1 := congrArg g ((hx0 _).2 ⟨1, (one_mul (1 + torusClass D.dA lon)).symm⟩)
    rw [hg, hl, map_zero] at h1
    have h2 : x = f r • g x := by rw [← hg, ← hr, g.apply_symm_apply]
    obtain ⟨s, hs⟩ := (hx0 (1 + torusClass D.dA mer)).1 (by
      rw [h2, smul_smul, mul_comm_unknot D hK, ← smul_smul, h1, smul_zero])
    obtain ⟨ψ, h1, h2⟩ := exists_ringHom_unknot D hK (u := -1) (v := 1) (by simp)
    simpa [h1, h2] using congrArg ψ hs
  · have h := hμ x y
    rw [hxy] at h
    exact one_add_mer_ne_zero D hK (f.injective (h.trans (map_zero f).symm))

/-- **Example.** The triples of the two trefoils have isomorphic rings, modules and products, but
not by maps that fix the classes of the torus. -/
theorem exists_equiv_not_isomorphicFixingTorus :
    ∃ (K K' : SpaceKnot) (D : EnhancedKCHData K) (D' : EnhancedKCHData K')
      (f : RingKK D ≃+* RingKK D') (g : ModKp D ≃+ ModKp D') (h : ModPK D ≃+ ModPK D'),
      (∀ r x, g (r • x) = f r • g x) ∧ (∀ r y, h (op r • y) = op (f r) • h y) ∧
      (∃ μ ∈ D.product, ∃ μ' ∈ D'.product, ∀ x y, f (μ x y) = μ' (g x) (h y)) ∧
      ¬ D.IsomorphicFixingTorus D' := by
  obtain ⟨K, K', C, C', hC, hC', f, g, h, hg, hh, hp, hn⟩ :=
    LinkChoices.exists_equiv_not_isomorphicFixingTorus
  obtain ⟨μ, hμ, hxy⟩ := exists_product C.enhanced
  obtain ⟨μ', hμ', hxy'⟩ := exists_product C'.enhanced
  refine ⟨K, K', C.enhanced, C'.enhanced, f, g, h, hg, hh, ⟨μ, hμ, μ', hμ', fun x y => ?_⟩,
    fun h => hn ((C.isomorphicFixingTorus_enhanced_iff C').1 h)⟩
  obtain ⟨x, rfl⟩ := leftClass_surjective _ _ x
  obtain ⟨y, rfl⟩ := rightClass_surjective _ _ y
  obtain ⟨x', hx⟩ := leftClass_surjective _ _ (g (leftClass _ _ x))
  obtain ⟨y', hy⟩ := rightClass_surjective _ _ (h (rightClass _ _ y))
  exact (congrArg f (hxy x y)).trans ((hp x y x' y' hx.symm hy.symm).trans
    ((hxy' x' y').symm.trans (congrArg₂ (fun u v => μ' u v) hx hy)))

/-- **The triples of a trefoil and of an unknot are not isomorphic.** -/
theorem not_isomorphicFixingTorus_leftTrefoil (hK : K.IsotopicB Knot.leftTrefoil)
    (hK' : K'.IsotopicB Knot.unknot) (D : EnhancedKCHData K) (D' : EnhancedKCHData K') :
    ¬ D.IsomorphicFixingTorus D' := fun ⟨_, _, _, _, f, _⟩ => by
  obtain ⟨r, s, hrs⟩ := ringKK_leftTrefoil D hK
  exact hrs (f.injective (by rw [map_mul, map_mul, mul_comm_unknot D' hK']))

end KnotContact.EnhancedSanity

end
