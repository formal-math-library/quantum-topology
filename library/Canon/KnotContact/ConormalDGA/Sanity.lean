/-
Tests of the Legendrian algebra of a conormal torus.
-/
import Canon.KnotContact.Conormal.Sanity
import Canon.KnotContact.ConormalDGA
import Canon.KnotContact.ConormalDGA.Links.Witnesses.KnotDifferential
import Canon.KnotContact.DiscOrientation.Sanity
import Canon.KnotContact.DiscWeight.Sanity
import Canon.KnotContact.PuncturedDisc.Sanity
import Canon.Lemmas.Checks.KnotContact.EllipseDifferential
import Canon.Lemmas.Checks.KnotContact.UnknotDifferential
import Canon.Lemmas.ColoredJones.BraidPresentation
import Canon.Lemmas.ContactCurves.ConormalDGA.AxisValues
import Canon.Lemmas.ContactCurves.ConormalDGA.Rescale
import Canon.Lemmas.KnotContact.AxisChord
import Canon.Lemmas.KnotContact.BoundaryOrder.Invariance
import Canon.Lemmas.KnotContact.LiftedModels
import Canon.Lemmas.KnotContact.PuncturedDisc.CollinearDisc
import Canon.Lemmas.KnotContact.RegularStructure
import Canon.Lemmas.KnotContact.StandardStructure
import Canon.Lemmas.FurtherTheorems.ConormalAugmentation.ClosedBraid
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.Algebra.CharP.Two
import Canon.Lemmas.FurtherProofs.KnotContact.Lifted.SameDiscs

/-!
# Tests of conormal algebras

Data on the round circle are not generic, nor is a structure that is not standard far away.  The
structure that the Levi-Civita connection gives on the cotangent bundle of the sphere lifts to one
that satisfies the conditions at infinity, though no lifted structure is standard far away in `ℝ³`.

Every disc of index one represents one rigid disc, and discs count once up to automorphisms and
translations.  The disc over the chord between three collinear points has the word that begins with
the half where the chord begins.  The differential of a chord of degree zero vanishes and every term
of the differential lowers the degree by one without raising the action.

For given choices the differential is unique.  Other equations of capping operators, other dual
fields and other endpoint paths conjugate it by units on the generators, and modulo two and without
weights it does not depend on the choices.

The algebra is that of a link with one component.  It is finitely generated and the differential
squares to zero.  Generic data have a differential, and every knot has such data after an isotopy.
Isotopic knots have the same algebra up to stable tame isomorphism, and for a closed braid it is
Ng's.  The ellipse has a differential.  It is linear on the long axes and scalar on the short ones,
and these scalars generate the ideal of `U + λ + μ + λ μ` for all data.  On a thin unknot all values
are given.
-/

noncomputable section

namespace KnotContact.ConormalDGASanity

open scoped RealInnerProductSpace
open StructureModels (standard squeezed e0 e1)

variable {K : SpaceKnot} {J : Phase → Phase →L[ℝ] Phase}

/-! ### Generic data -/

theorem inner_e0_e1 : ⟪e0, e1⟫ = 0 := by simp [EuclideanSpace.inner_single_left]

/-- No data on the round circle are generic. -/
theorem not_isRegularStructure_circle (J : Phase → Phase →L[ℝ] Phase) :
    ¬ IsRegularStructure Knot.unknot J := fun h =>
  ConormalSanity.not_nondegenerate_unknot h.transverse.1

/-- The zero field is generic for no knot. -/
theorem not_isRegularStructure_zero (K : SpaceKnot) : ¬ IsRegularStructure K fun _ => 0 := fun h =>
  CylindricalStructureSanity.not_isCylindrical_zero h.cylindrical

/-- The standard structure is standard far away in `ℝ³`, so it is generic for a knot exactly if the
chords are nondegenerate and every disc is regular. -/
theorem isRegularStructure_standard_iff :
    IsRegularStructure K standard ↔ IsTransverse K standard :=
  ⟨fun h => h.transverse, fun h => ⟨h, CylindricalStructureSanity.isCylindrical_standard,
    .inl ⟨0, fun x _ _ _ v => StructureModels.standard_apply x v⟩⟩⟩

/-- A structure squeezed across the covectors everywhere is not standard far away, not even at the
covectors of the sphere. -/
theorem not_isStandardFar_squeezed : ¬ IsStandardFar (squeezed 2) {x | ⟪x.1, x.2⟫ = 0} := by
  rintro ⟨R, hR⟩
  have := hR (max R 0 • e1, e0)
    (by simp [real_inner_smul_left, real_inner_comm e0 e1, inner_e0_e1]) (by simp)
    (by simpa [norm_smul] using (le_max_left R 0).trans (le_abs_self _)) (e1, 0)
  have e := congrArg (fun v : Phase => v.2 1) this
  simp [StructureModels.squeezed_apply, StructureModels.standard_apply,
    StructureModels.along_apply, StructureModels.dir] at e

/-- A structure that is standard far away is so at the covectors of the sphere. -/
theorem isStandardFar_of_isRegularStructure (h : IsRegularStructure K J) :
    IsStandardFar J {x | ⟪x.1, x.2⟫ = 0} :=
  h.standard.elim (fun ⟨R, hR⟩ => ⟨R, fun x _ => hR x trivial⟩) And.right

/-- So the squeezed one is generic for no knot. -/
theorem not_isRegularStructure_squeezed (K : SpaceKnot) :
    ¬ IsRegularStructure K (squeezed 2) := fun h =>
  not_isStandardFar_squeezed (isStandardFar_of_isRegularStructure h)

/-- On the round circle not every disc is regular: the cylinders over the diameters are not. -/
theorem not_allDiscsRegular_unknot : ¬ AllDiscsRegular Knot.unknot standard :=
  DiscOrientationSanity.not_forall_isRegular

/-- A field that is standard far away and zero near the origin is generic for no knot. -/
theorem not_isRegularStructure_cut (K : SpaceKnot) :
    ¬ IsRegularStructure K fun x => if 1 ≤ ‖x.1‖ then standard x else 0 := fun h => by
  have e := h.cylindrical.apply_apply (0, e0) (by simp) (e0, 0)
  have h01 : ¬ (1 : ℝ) ≤ ‖(0 : Space)‖ := by simp
  simp only [if_neg h01, zero_apply] at e
  simpa [StructureModels.e0] using congrArg (fun v : Phase => v.1 0) e

/-- On the round circle the standard structure is not generic, as some disc is not regular. -/
theorem not_isRegularStructure_discs :
    ¬ AllDiscsRegular Knot.unknot standard ∧ ¬ IsRegularStructure Knot.unknot standard :=
  ⟨not_allDiscsRegular_unknot, fun h => not_allDiscsRegular_unknot h.transverse.2⟩

/-- Every disc of generic data is regular. -/
theorem isRegular_of_isRegularStructure (h : IsRegularStructure K J) (D : ConeDisc K J) :
    D.IsRegular :=
  h.transverse.2 D

/-- A generic structure turns the horizontal vectors at a long covector of the sphere down. -/
theorem apply_horizontal_of_isRegularStructure (h : IsRegularStructure K J) :
    ∃ R : ℝ, ∀ q p v : Space, p ≠ 0 → ⟪q, p⟫ = 0 → R ≤ ‖q‖ → J (q, p) (v, 0) = (0, -(‖p‖ • v)) := by
  obtain ⟨R, hR⟩ := isStandardFar_of_isRegularStructure h
  exact ⟨R, fun q p v hp h0 hq => by simpa using hR (q, p) h0 hp hq (v, 0)⟩

/-! ### Structures lifted from the cotangent bundle of the sphere -/

/-- **The structure of `T*S²` given by the Levi-Civita connection lifts:** the lift is cylindrical,
invariant under the Reeb flow and standard at the covectors of the sphere. -/
theorem isLifted_liftedStructure : IsCylindrical (liftedStructure 1) ∧
    IsLifted (liftedStructure 1) ∧ IsStandardFar (liftedStructure 1) {x | ⟪x.1, x.2⟫ = 0} :=
  ⟨isCylindrical_liftedStructure one_pos, fun τ _ hx _ hv =>
    liftedStructure_reebFlow one_pos τ hx hv, 0, fun _ hx h0 _ => liftedStructure_one_apply h0 hx⟩

/-- So it is generic for a knot exactly if the chords are nondegenerate and every disc is
regular. -/
theorem isRegularStructure_liftedStructure_iff :
    IsRegularStructure K (liftedStructure 1) ↔ IsTransverse K (liftedStructure 1) :=
  ⟨fun h => h.transverse, fun h => ⟨h, isLifted_liftedStructure.1, .inr isLifted_liftedStructure.2⟩⟩

/-- **No lifted structure is standard far away in `ℝ³`:** the Reeb flow shears the horizontal
vectors. -/
theorem not_isStandardFar_of_isLifted (h : IsLifted J) : ¬ IsStandardFar J Set.univ := by
  rintro ⟨R, hR⟩
  have hJ (r : ℝ) (hr : max R 0 ≤ r) : J (r • e0, e0) (e1, 0) = (0, -e1) := by
    have h0 : R ≤ ‖r • e0‖ := by
      simpa [norm_smul] using (le_max_left R 0).trans (hr.trans (le_abs_self r))
    simpa using hR (r • e0, e0) trivial (by simp) h0 (e1, 0)
  have e := h 1 (max R 0 • e0, e0) (by simp) (e1, 0) (by simp [contactSpace, inner_e0_e1])
  have hf : reebFlow 1 (max R 0 • e0, e0) = ((max R 0 + 1) • e0, e0) := by
    simp [reebFlow, add_smul]
  have hf' : reebFlow 1 (e1, 0) = (e1, 0) := by simp [reebFlow]
  rw [hf, hf', hJ _ le_rfl, hJ _ (by simp)] at e
  simpa [reebFlow] using congrArg (fun v : Phase => v.1 1) e

/-- A lifted structure is known on all contact planes by its values at the covectors of the
sphere. -/
theorem eq_of_isLifted {J' : Phase → Phase →L[ℝ] Phase} (h : IsLifted J) (h' : IsLifted J')
    (e : ∀ x : Phase, ‖x.2‖ = 1 → ⟪x.1, x.2⟫ = 0 → ∀ v ∈ contactSpace x, J x v = J' x v)
    {x : Phase} (hx : ‖x.2‖ = 1) {v : Phase} (hv : v ∈ contactSpace x) : J x v = J' x v := by
  set τ := ⟪x.1, x.2⟫
  have hflow (y : Phase) : reebFlow τ (reebFlow (-τ) y) = y := by simp [reebFlow]
  have h0 : ⟪(reebFlow (-τ) x).1, (reebFlow (-τ) x).2⟫ = 0 := by
    simp [reebFlow, inner_sub_left, ← sub_eq_add_neg, real_inner_smul_left, hx, τ]
  have hv' : reebFlow (-τ) v ∈ contactSpace (reebFlow (-τ) x) :=
    ⟨by simp [reebFlow, inner_add_right, real_inner_smul_right, hv.1, hv.2], hv.2⟩
  have a := h τ (reebFlow (-τ) x) hx _ hv'
  have a' := h' τ (reebFlow (-τ) x) hx _ hv'
  rw [hflow, hflow] at a a'
  rw [a, a', e (reebFlow (-τ) x) hx h0 _ hv']

/-- A lifted structure that is not standard at the long covectors of the sphere is generic for no
knot. -/
theorem not_isRegularStructure_liftedStructure_two (K : SpaceKnot) :
    ¬ IsRegularStructure K (liftedStructure 2) := fun h => by
  obtain ⟨R, hR⟩ := isStandardFar_of_isRegularStructure h
  let x : Phase := (max R 0 • e1, e0)
  have hx : ⟪x.1, x.2⟫ = 0 := by
    simp [x, real_inner_smul_left, real_inner_comm e0 e1, inner_e0_e1]
  have hv : ((e1, 0) : Phase) ∈ contactSpace x := by simp [contactSpace, x, inner_e0_e1]
  have := hR x hx (by simp [x])
    (by simpa [x, norm_smul] using (le_max_left R 0).trans (le_abs_self _)) (e1, 0)
  rw [liftedStructure_contact (by simp [x]) hx hv] at this
  have e := congrArg (fun v : Phase => v.2 1) this
  simp [x] at e

/-- A cylindrical structure that is standard at the covectors of the sphere, but is neither lifted
from there nor standard far away in `ℝ³`, is generic for no knot. -/
theorem not_isRegularStructure_planarStructure (K : SpaceKnot) :
    ¬ IsRegularStructure K (planarStructure 0 fun x => 1 + level x ^ 2) := fun h => by
  have hl (r : ℝ) : level (r • e0, e0) = r := by
    simp [level, direction, real_inner_smul_left]
  have hc (r : ℝ) (v w : ℝ) : ((v • e1, w • e1) : Phase) ∈ contactSpace (r • e0, e0) := by
    simp [contactSpace, real_inner_smul_right, inner_e0_e1]
  have hJ (r v w : ℝ) := planarStructure_contact (a := 0) (b := fun x => 1 + level x ^ 2)
    (x := (r • e0, e0)) (by simp) (hc r v w)
  simp only [hl] at hJ
  obtain ⟨R, hR⟩ | ⟨h, -⟩ := h.standard
  · have h0 : R ≤ ‖max R 1 • e0‖ := by
      simpa [norm_smul] using (le_max_left R 1).trans (le_abs_self _)
    have e := hR (max R 1 • e0, e0) trivial (by simp) h0 ((0 : ℝ) • e1, (1 : ℝ) • e1)
    rw [hJ] at e
    have : max R 1 = 0 := by simpa using congrArg (fun v : Phase => v.1 1) e
    linarith [le_max_right R 1]
  · have e := h 1 ((0 : ℝ) • e0, e0) (by simp) _ (hc 0 1 0)
    have hf : reebFlow 1 ((0 : ℝ) • e0, e0) = ((1 : ℝ) • e0, e0) := by simp [reebFlow]
    have hf' : reebFlow 1 ((1 : ℝ) • e1, (0 : ℝ) • e1) = ((1 : ℝ) • e1, (0 : ℝ) • e1) := by
      simp [reebFlow]
    rw [hf, hf', hJ, hJ] at e
    simpa [reebFlow] using congrArg (fun v : Phase => v.1 1) e

end KnotContact.ConormalDGASanity

namespace Supplements.ConormalDGASanity

open KnotContact RigidDiscs
open KnotContact.DiscWeightSanity (nonempty_cappingPath)

/-! ### Rigid discs -/

variable {K : SpaceKnot} {J : Phase → Phase →L[ℝ] Phase} {N : ℝ → Space}
  {hN : IsSeifertNormal K N} {b : unitConormal K} {path : ∀ c : ReebChord K, CappingPath b c}
  {c : ReebChord K} {D E : ConeDisc K J}

/-- **Every disc of index one represents exactly one rigid disc.** -/
theorem existsUnique_rigidDisc (hN : IsSeifertNormal K N)
    (path : ∀ c : ReebChord K, CappingPath b c) (hc : D.positive = c) (hD : D.IsRigid) :
    ∃! x : RigidDisc J hN path c, D ∈ discs x.point :=
  (exists_rigidDisc hN path ⟨hc, hD⟩).imp fun _ hx => ⟨hx, fun _ hy => rigidDisc_eq hy hx⟩

/-- Two discs represent the same rigid disc exactly if they are the same up to an automorphism of
the half plane and a translation in the symplectisation, so that none counts twice. -/
theorem rigidDisc_eq_iff {x y : RigidDisc J hN path c} (hD : D ∈ discs x.point)
    (hE : E ∈ discs y.point) : x = y ↔ D.IsSame E :=
  ⟨fun h => (mem_discs_iff hD).1 (h ▸ hE), fun h => rigidDisc_eq ((mem_discs_iff hD).2 h) hE⟩

/-- The cylinder over a chord is not counted. -/
theorem trivialCylinder_notMem (hJ : IsCylindrical J) (x : RigidDisc J hN path c)
    (c' : ReebChord K) : PuncturedDiscSanity.trivialCylinder hJ c' 0 ∉ discs x.point := fun h =>
  PuncturedDiscSanity.not_isRigid_trivialCylinder hJ c' (x.2.2.2 _ h)

/-- Other endpoint paths give the same rigid discs. -/
theorem exists_equiv (hN : IsSeifertNormal K N) (path path' : ∀ c : ReebChord K, CappingPath b c)
    (c : ReebChord K) : ∃ e : RigidDisc J hN path c ≃ RigidDisc J hN path' c,
      ∀ x, discs (e x).point = discs x.point := by
  have key (path path' : ∀ c : ReebChord K, CappingPath b c) (x : RigidDisc J hN path c) :
      ∃ y : RigidDisc J hN path' c, discs y.point = discs x.point := by
    obtain ⟨D, hD⟩ := nonempty_discs x.point
    obtain ⟨y, hy⟩ := exists_rigidDisc hN path' (exists_of_mem_discs hD).1
    exact ⟨y, Set.ext fun E => (mem_discs_iff hy).trans (mem_discs_iff hD).symm⟩
  have inj {path : ∀ c : ReebChord K, CappingPath b c} {x y : RigidDisc J hN path c}
      (h : discs x.point = discs y.point) : x = y := by
    obtain ⟨D, hD⟩ := nonempty_discs x.point
    exact rigidDisc_eq hD (h ▸ hD)
  choose f hf using key
  exact ⟨⟨f path path', f path' path, fun x => inj ((hf _ _ _).trans (hf _ _ _)),
    fun x => inj ((hf _ _ _).trans (hf _ _ _))⟩, hf path path'⟩

/-- The word of a disc has the negative chords in the order in which the real line meets them from
`+∞` on. -/
theorem negative_eq {x : RigidDisc J hN path c} (hD : D ∈ discs x.point) :
    x.negative = (List.ofFn D.negative).reverse :=
  (exists_of_mem_discs hD).2.1

/-- The word keeps the order of the chords. -/
theorem chordProduct_pair {a b : ReebChord K} (hab : a ≠ b) :
    chordProduct [a, b] = FreeAlgebra.ι Coefficient a * FreeAlgebra.ι Coefficient b ∧
      chordProduct [a, b] ≠ FreeAlgebra.ι Coefficient b * FreeAlgebra.ι Coefficient a := by
  have h : chordProduct [a, b] = FreeAlgebra.ι Coefficient a * FreeAlgebra.ι Coefficient b := by
    simp [chordProduct]
  refine ⟨h, fun e => ?_⟩
  have e' := congrArg (FreeAlgebra.lift Coefficient
    fun z => MonoidAlgebra.single (FreeMonoid.of z) (1 : Coefficient)) (h.symm.trans e)
  simp only [map_mul, FreeAlgebra.lift_ι_apply, MonoidAlgebra.single_mul_single, mul_one] at e'
  have e'' := MonoidAlgebra.single_left_injective (one_ne_zero (α := Coefficient)) e'
  exact hab (List.cons.inj (congrArg FreeMonoid.toList e'')).1

/-- A disc without negative punctures has the word `1`. -/
theorem chordProduct_eq_one {x : RigidDisc J hN path c} (hD : D ∈ discs x.point)
    (h : D.arity = 0) : chordProduct x.negative = 1 := by
  have : IsEmpty (Fin D.arity) := by rw [h]; infer_instance
  rw [negative_eq hD, List.ofFn_eq_nil_iff.2 h]
  rfl

/-- The chord between three collinear points of the knot begins with one of its halves and ends with
the other. -/
theorem collinear_ends : nearChord.start = wholeChord.start ∧ nearChord.finish = farChord.start ∧
    farChord.finish = wholeChord.finish := by
  refine ⟨rfl, ?_, ?_⟩ <;> refine Prod.ext ?_ rfl <;> ext i <;> fin_cases i <;>
    norm_num [ReebChord.finish, reebFlow, nearChord, farChord, wholeChord]

/-- **The order of a word:** the disc over the chord between three collinear points has its halves
at its negative punctures, and its word is the half where the chord begins times the half where it
ends. -/
theorem exists_word_collinearDisc : ∃ (J : Phase → Phase →L[ℝ] Phase) (hJ : IsCylindrical J)
    (N : ℝ → Space) (hN : IsSeifertNormal collinearKnot N) (b : unitConormal collinearKnot)
    (path : ∀ c : ReebChord collinearKnot, CappingPath b c) (x : RigidDisc J hN path wholeChord),
    collinearDisc hJ ∈ discs x.point ∧
      chordProduct x.negative =
        FreeAlgebra.ι Coefficient nearChord * FreeAlgebra.ι Coefficient farChord := by
  obtain ⟨N, hN⟩ := exists_isSeifertNormal collinearKnot
  let b : unitConormal collinearKnot := ⟨wholeChord.start, wholeChord.start_mem⟩
  obtain ⟨x, hx, -⟩ := existsUnique_rigidDisc hN
    (fun c => (nonempty_cappingPath b c).some)
    (D := collinearDisc StructureModels.isCylindrical_standard) (c := wholeChord) rfl
    (isRigid_collinearDisc _)
  refine ⟨_, _, N, hN, b, _, x, hx, ?_⟩
  rw [negative_eq hx]
  show chordProduct (List.ofFn ![farChord, nearChord]).reverse = _
  simp [chordProduct]

/-! ### Monomials -/

/-- The monomials multiply with their signs and exponents. -/
theorem signedMonomial_mul (σ τ : ℤˣ) (m n : Fin 3 → ℤ) :
    signedMonomial σ m * signedMonomial τ n = signedMonomial (σ * τ) (m + n) := by
  rw [signedMonomial, signedMonomial, signedMonomial, AddMonoidAlgebra.single_mul_single,
    Units.val_mul]
  congr 1
  ext i
  simp

/-- The exponents are those of `λ`, `μ` and `U`, in this order. -/
theorem signedMonomial_single (i : Fin 3) : signedMonomial 1 (Pi.single i 1) =
    AddMonoidAlgebra.single (Finsupp.single i 1) 1 := by
  rw [signedMonomial, Units.val_one]
  congr 1
  ext j
  simp [Finsupp.single_apply]

/-- The sign is that of the monomial. -/
theorem signedMonomial_neg_one : signedMonomial (-1) 0 = -1 := by
  rw [signedMonomial, Units.val_neg, Units.val_one, AddMonoidAlgebra.single_neg,
    AddMonoidAlgebra.one_def]
  congr 2
  ext i
  simp

/-- The map of the algebra that multiplies each generator `a` by `u a`. -/
def rescaleWords (u : ReebChord K → Coefficient) :
    FreeAlgebra Coefficient (ReebChord K) →ₐ[Coefficient] FreeAlgebra Coefficient (ReebChord K) :=
  FreeAlgebra.lift Coefficient fun a => u a • FreeAlgebra.ι Coefficient a

/-- Conjugation by monomials with the exponents `e` changes the weight of a disc by those of its
chords, which count positively at the positive puncture and negatively at the negative ones. -/
theorem rescaleWords_chordProduct (e : ReebChord K → Fin 3 → ℤ) (σ : ℤˣ) (m : Fin 3 → ℤ)
    (c : ReebChord K) (q : List (ReebChord K)) : signedMonomial 1 (e c) •
        rescaleWords (fun a => signedMonomial 1 (-e a)) (signedMonomial σ m • chordProduct q) =
      signedMonomial σ (m + e c - (q.map e).sum) • chordProduct q := by
  have key : rescaleWords (fun a => signedMonomial 1 (-e a)) (chordProduct q) =
      signedMonomial 1 (-(q.map e).sum) • chordProduct q := by
    induction q with
    | nil =>
      have h : signedMonomial 1 0 = 1 := by
        rw [signedMonomial, AddMonoidAlgebra.one_def]
        congr 1
        ext i
        simp
      simp [chordProduct, h]
    | cons a q ih =>
      rw [chordProduct] at ih ⊢
      simp only [List.map_cons, List.prod_cons, List.sum_cons, map_mul, ih]
      rw [rescaleWords, FreeAlgebra.lift_ι_apply, smul_mul_smul_comm, signedMonomial_mul, one_mul,
        neg_add]
  rw [map_smul, key, smul_smul, smul_smul, signedMonomial_mul, signedMonomial_mul, one_mul, mul_one,
    add_comm (e c), sub_eq_add_neg]

end Supplements.ConormalDGASanity

namespace KnotContact.ConormalDGASanity

open scoped RealInnerProductSpace
open Supplements Supplements.ConormalDGASanity

variable {K : SpaceKnot} {J : Phase → Phase →L[ℝ] Phase}

/-! ### The differential -/

variable {c : ReebChord K} {d d' : ReebChord K → FreeAlgebra Coefficient (ReebChord K)}

/-- The differential does not raise the action: the chords of each of its words are, in total, no
longer than the chord, and their degrees add up to one less. -/
theorem apply_mem_span_shorter (h : IsConormalDifferential K J d) (c : ReebChord K) :
    d c ∈ Submodule.span Coefficient
      {w | ∃ l : List (ReebChord K), (l.map ReebChord.degree).sum + 1 = c.degree ∧
        (l.map ReebChord.length).sum ≤ c.length ∧
        w = (l.map (FreeAlgebra.ι Coefficient)).prod} :=
  ContactCurves.ConormalDGA.apply_mem_span_short_words h c

/-- The differential of a chord of degree zero vanishes. -/
theorem apply_eq_zero_of_degree_eq_zero (h : IsConormalDifferential K J d) (hc : c.degree = 0) :
    d c = 0 := by
  rw [← Submodule.mem_bot Coefficient, ← Submodule.span_empty]
  refine Submodule.span_mono (fun w hw => ?_) (apply_mem_span_shorter h c)
  obtain ⟨l, hl, -⟩ := hw
  omega

/-- The constant one is not the differential on a knot with a waist. -/
theorem not_isConormalDifferential_one (J : Phase → Phase →L[ℝ] Phase) :
    ¬ IsConormalDifferential waistKnot J fun _ => 1 := fun h =>
  one_ne_zero (apply_eq_zero_of_degree_eq_zero h degree_waistChord)

/-- A differential is counted with generic data only: none is one for the zero field. -/
theorem not_isConormalDifferential_zero_field (K : SpaceKnot)
    (d : ReebChord K → FreeAlgebra Coefficient (ReebChord K)) :
    ¬ IsConormalDifferential K (fun _ => 0) d := fun h =>
  not_isRegularStructure_zero K h.1

/-- A chord with a non-zero differential has a rigid disc positive at it. -/
theorem exists_isRigid_of_apply_ne_zero (h : IsConormalDifferential K J d) (hc : d c ≠ 0) :
    ∃ D : ConeDisc K J, D.positive = c ∧ D.IsRigid := by
  obtain ⟨-, N, hN, cap, b, path, w, hw, hd⟩ := h
  obtain ⟨_, σ, m, -, e⟩ := hd c
  obtain ⟨x, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (e ▸ hc)
  obtain ⟨D, hD⟩ := nonempty_discs x.point
  exact ⟨D, (exists_of_mem_discs hD).1⟩

/-- **The algebra of a link gives that of a knot back**: the differentials of the knot `K` are those
of the link with the one component `K`, on the same chords. -/
theorem isConormalDifferential_iff_links
    (d : ReebChord K → FreeAlgebra Coefficient (ReebChord K)) :
    IsConormalDifferential K J d ↔ Links.IsConormalDifferential (n := 1) K J fun c =>
      Links.toLink (d ((Links.chordEquiv K).symm c)) :=
  Links.isConormalDifferential_iff d

/-- **An odd number of rigid discs gives a nonzero differential.** -/
theorem ne_zero_of_odd (h : IsConormalDifferential K J d) {n : ℕ} (hn : Odd n)
    (E : Fin n → ConeDisc K J) (hE : ∀ i, (E i).positive = c ∧ (E i).IsRigid)
    (hinj : ∀ i j, (E i).IsSame (E j) → i = j)
    (hall : ∀ F : ConeDisc K J, F.positive = c → F.IsRigid → ∃ i, (E i).IsSame F) :
    d c ≠ 0 :=
  ContactCurves.ConormalDGA.ne_zero_of_odd h hn E hE hinj hall

/-! ### Given choices -/

variable {N : ℝ → Space} {hN : IsSeifertNormal K N} {b : unitConormal K}
  {path path' : ∀ c : ReebChord K, CappingPath b c} {w w' : Space → Space}
  {hw : IsDualField K w} {hw' : IsDualField K w'}
  {cap cap' : ∀ c : ReebChord K, CappingOperator J c}

/-- The values `d` on the chords are the counts for the normal field, the capping operators, the
endpoint paths and the dual field given. -/
def IsCountFor (hN : IsSeifertNormal K N) (cap : ∀ c : ReebChord K, CappingOperator J c)
    (path : ∀ c : ReebChord K, CappingPath b c) (hw : IsDualField K w)
    (d : ReebChord K → FreeAlgebra Coefficient (ReebChord K)) : Prop :=
  ∀ c, ∃ (_ : Fintype (RigidDisc J hN path c)) (σ : RigidDisc J hN path c → ℤˣ)
    (m : RigidDisc J hN path c → Fin 3 → ℤ),
    (∀ x : RigidDisc J hN path c,
      (∀ D ∈ discs x.point, D.HasSign cap (σ x)) ∧ x.point.HasWeight hw (m x)) ∧
    d c = ∑ x, signedMonomial (σ x) (m x) • chordProduct x.negative

/-- Other capping operators change at most the signs of the terms. -/
theorem map_eq_of_other_caps {B : Type*} [AddCommMonoid B]
    (φ : FreeAlgebra Coefficient (ReebChord K) →+ B)
    (hφ : ∀ (σ : ℤˣ) (m : Fin 3 → ℤ) (x : FreeAlgebra Coefficient (ReebChord K)),
      φ (signedMonomial σ m • x) = φ (signedMonomial 1 m • x))
    (h : IsCountFor hN cap path hw d) (h' : IsCountFor hN cap' path hw d') (c : ReebChord K) :
    φ (d c) = φ (d' c) := by
  obtain ⟨i, σ, m, hv, e⟩ := h c
  obtain ⟨i', σ', m', hv', e'⟩ := h' c
  obtain rfl : i = i' := Subsingleton.elim i i'
  rw [e, e', map_sum, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [hφ, hφ (σ' x), DiscWeightSanity.hasWeight_unique (hv x).2 (hv' x).2]

/-- **For given choices the differential is unique**: a disc has one sign and one weight. -/
theorem eq_of_same_choices (h : IsCountFor hN cap path hw d) (h' : IsCountFor hN cap path hw d') :
    d = d' := by
  funext c
  obtain ⟨i, σ, m, hv, e⟩ := h c
  obtain ⟨i', σ', m', hv', e'⟩ := h' c
  obtain rfl : i = i' := Subsingleton.elim i i'
  rw [e, e']
  refine Finset.sum_congr rfl fun x _ => ?_
  obtain ⟨D, hD⟩ := nonempty_discs x.point
  rw [DiscWeightSanity.hasWeight_unique (hv x).2 (hv' x).2,
    DiscOrientationSanity.hasSign_unique D ((hv x).1 D hD) ((hv' x).1 D hD)]

/-! ### Other choices

A change of the choices multiplies each generator by a unit monomial, and the differential becomes
its conjugate. -/

/-- **Other equations of capping operators:** negating the generators `a` with `t a = -1` gives
again a differential, in which the sign of each word is multiplied by `t` of its letters and of
the chord. -/
theorem isConormalDifferential_negate (h : IsConormalDifferential K J d) (t : ReebChord K → ℤˣ) :
    IsConormalDifferential K J fun c =>
      signedMonomial (t c) 0 • rescaleWords (fun a => signedMonomial (t a) 0) (d c) :=
  ContactCurves.ConormalDGA.isConormalDifferential_negate h t

/-- **Other dual fields** multiply each generator by a power of `U`. -/
theorem exists_eq_of_other_field (h : IsCountFor hN cap path hw d)
    (h' : IsCountFor hN cap path hw' d') : ∃ k : ReebChord K → ℤ, d' = fun c =>
      signedMonomial 1 ![0, 0, k c] •
        rescaleWords (fun a => signedMonomial 1 (-![0, 0, k a])) (d c) := by
  obtain ⟨k, hk⟩ := DiscWeightSanity.hasWeight_change_field hw hw' hN path
  refine ⟨k, funext fun c => ?_⟩
  obtain ⟨i, σ, m, hv, e⟩ := h c
  obtain ⟨i', σ', m', hv', e'⟩ := h' c
  obtain rfl : i = i' := Subsingleton.elim i i'
  rw [e, e', map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  obtain ⟨D, hD⟩ := nonempty_discs x.point
  rw [rescaleWords_chordProduct (fun c => ![0, 0, k c]), hk x.point (hv x).2 (hv' x).2,
    DiscOrientationSanity.hasSign_unique D ((hv' x).1 D hD) ((hv x).1 D hD)]
  congr 2
  ext l
  fin_cases l <;> simp [RigidDisc.negative, Pi.list_sum_apply, Function.comp_def, add_sub_assoc,
    Matrix.vecHead, Matrix.vecTail]

/-- **Other endpoint paths:** paths that turn `m` times more from the start and `n` times more from
the finish of a chord, in the two coordinates, multiply that generator by
`λ ^ (m 0 - n 0) μ ^ (m 1 - n 1)`. -/
theorem isCountFor_turns (h : IsCountFor hN cap path hw d) {s f : ReebChord K → Fin 2 → ℝ}
    (hs : ∀ c, ChangesBy N (path c).start (s c)) (hf : ∀ c, ChangesBy N (path c).finish (f c))
    (m n : ReebChord K → Fin 2 → ℤ)
    (hs' : ∀ c, ChangesBy N (path' c).start fun l => s c l + 2 * Real.pi * m c l)
    (hf' : ∀ c, ChangesBy N (path' c).finish fun l => f c l + 2 * Real.pi * n c l) :
    IsCountFor hN cap path' hw fun c => signedMonomial 1 ![n c 0 - m c 0, n c 1 - m c 1, 0] •
      rescaleWords (fun a => signedMonomial 1 (-![n a 0 - m a 0, n a 1 - m a 1, 0])) (d c) :=
  fun c => by
  let u (c) : Fin 3 → ℤ := ![n c 0 - m c 0, n c 1 - m c 1, 0]
  obtain ⟨i, σ, v, hv, e⟩ := h c
  obtain ⟨g, hg⟩ := exists_equiv (J := J) hN path path' c
  have key (x : RigidDisc J hN path c) (y : RigidDisc J hN path' c)
      (hxy : discs y.point = discs x.point) : y.negative = x.negative ∧
        y.point.HasWeight hw (v x + u c - (x.negative.map u).sum) := by
    obtain ⟨D, hD⟩ := nonempty_discs x.point
    have hD' : D ∈ discs y.point := hxy ▸ hD
    have hq := (negative_eq hD').trans (negative_eq hD).symm
    refine ⟨hq, ?_⟩
    have hx := (hv x).2
    generalize v x = v at hx ⊢
    obtain ⟨q, A, x, _⟩ := x
    obtain ⟨q', A', y, _⟩ := y
    obtain rfl : q' = q := hq
    convert DiscWeightSanity.hasWeight_change_path m n (fun c => ⟨s c, hs c, hs' c⟩)
      (fun c => ⟨f c, hf c, hf' c⟩) hD hD' hx rfl using 1
    ext l
    fin_cases l <;> simp [u, RigidDisc.negative, Pi.list_sum_apply, Function.comp_def,
      Matrix.vecHead, Matrix.vecTail, add_sub_assoc]
  have hy (y) : discs y.point = discs (g.symm y).point := by rw [← hg, g.apply_symm_apply]
  let _ : Fintype (RigidDisc J hN path' c) := .ofEquiv _ g
  refine ⟨‹_›, fun y => σ (g.symm y), _, fun y => ⟨fun D hD => (hv (g.symm y)).1 D (hy y ▸ hD),
    (key _ y (hy y)).2⟩, ?_⟩
  beta_reduce
  rw [e, map_sum, Finset.smul_sum]
  refine Fintype.sum_equiv g _ _ fun x => ?_
  rw [rescaleWords_chordProduct u, (key x _ (hg x)).1, g.symm_apply_apply]

/-- The words with coefficients modulo two. -/
abbrev ModTwoWords (K : SpaceKnot) : Type := FreeAlgebra (ZMod 2) (ReebChord K)

/-- The coefficients modulo two with `λ`, `μ` and `U` set equal to `1`. -/
def coefficientModTwo : Coefficient →+* ZMod 2 :=
  AddMonoidAlgebra.liftNCRingHom (Int.castRingHom (ZMod 2))
    (1 : Multiplicative (Fin 3 →₀ ℤ) →* ZMod 2) fun _ _ => Commute.all _ _

/-- Through that map the words modulo two are an algebra over the coefficients. -/
instance (K : SpaceKnot) : Algebra Coefficient (ModTwoWords K) :=
  ((algebraMap (ZMod 2) (ModTwoWords K)).comp coefficientModTwo).toAlgebra'
    fun c x => Algebra.commutes (coefficientModTwo c) x

/-- The map of the algebra that forgets signs and weights. -/
def forgetWeights (K : SpaceKnot) :
    FreeAlgebra Coefficient (ReebChord K) →ₐ[Coefficient] ModTwoWords K :=
  FreeAlgebra.lift Coefficient (FreeAlgebra.ι (ZMod 2))

/-- It keeps each generator. -/
theorem forgetWeights_ι (c : ReebChord K) :
    forgetWeights K (FreeAlgebra.ι Coefficient c) = FreeAlgebra.ι (ZMod 2) c :=
  FreeAlgebra.lift_ι_apply _ c

/-- Modulo two and without weights the differential does not depend on the choices: it counts the
rigid discs by their words. -/
theorem forgetWeights_eq_of_isConormalDifferential (h : IsConormalDifferential K J d)
    (h' : IsConormalDifferential K J d') (c : ReebChord K) :
    forgetWeights K (d c) = forgetWeights K (d' c) := by
  have h2 : (2 : ModTwoWords K) = 0 := by
    rw [← map_ofNat (algebraMap (ZMod 2) (ModTwoWords K)) 2, show (2 : ZMod 2) = 0 by decide,
      map_zero]
  refine ContactCurves.ConormalDGA.map_apply_eq (forgetWeights K).toRingHom h2 (fun v => ?_)
    h h' c
  change forgetWeights K (algebraMap Coefficient _ _) = 1
  rw [AlgHom.commutes]
  change algebraMap (ZMod 2) (ModTwoWords K) (coefficientModTwo _) = 1
  simp [coefficientModTwo]

/-- On the ellipse the differential of a short axis is a scalar, as no chord has degree zero. -/
theorem apply_short_of_isConormalDifferential
    {d : ReebChord ellipse → FreeAlgebra Coefficient (ReebChord ellipse)}
    (h : IsConormalDifferential ellipse J d) {c : ReebChord ellipse} (hc : c.degree = 1) :
    d c ∈ Set.range (algebraMap Coefficient (FreeAlgebra Coefficient (ReebChord ellipse))) :=
  ContactCurves.ConormalDGA.apply_short_mem h hc

/-- On the ellipse the differential of a long axis is linear in the short axes. -/
theorem apply_long_of_isConormalDifferential
    {d : ReebChord ellipse → FreeAlgebra Coefficient (ReebChord ellipse)}
    (h : IsConormalDifferential ellipse J d) {c : ReebChord ellipse} (hc : c.degree = 2) :
    d c ∈ Submodule.span Coefficient
      ((FreeAlgebra.ι Coefficient) '' {b : ReebChord ellipse | b.degree = 1}) :=
  ContactCurves.ConormalDGA.apply_long_mem h hc

/-! ### Differentials of knots -/

/-- Extended by the signed Leibniz rule the differential squares to zero. -/
theorem signedDer_signedDer (h : IsConormalDifferential K J d)
    (p : FreeAlgebra Coefficient (ReebChord K)) :
    NgDGA.signedDer ReebChord.degree d (NgDGA.signedDer ReebChord.degree d p) = 0 :=
  (isSemifree_conormalDifferential h).signedDer_signedDer p

/-- **The algebra is finitely generated:** generic data have finitely many chords. -/
theorem finite_reebChord (h : IsRegularStructure K J) : Finite (ReebChord K) :=
  h.transverse.1.hasMorseChords.finite_reebChord

/-- **Generic data have a differential.** -/
theorem exists_isConormalDifferential_of_isRegularStructure (h : IsRegularStructure K J) :
    ∃ d, IsConormalDifferential K J d :=
  h.exists_isConormalDifferential

/-- **Every knot has a differential** after an isotopy. -/
theorem exists_isConormalDifferential (K : SpaceKnot) :
    ∃ (K' : SpaceKnot) (J : Phase → Phase →L[ℝ] Phase)
      (d : ReebChord K' → FreeAlgebra Coefficient (ReebChord K')),
      K'.IsotopicB K ∧ IsConormalDifferential K' J d := by
  obtain ⟨n, w, hw⟩ := ColoredJones.exists_isClosure_mk K
  obtain ⟨K', J, d, h, hd, -⟩ := FurtherTheorems.ConormalAugmentation.exists_conormal hw
  exact ⟨K', J, d, h, hd⟩

/-- **Isotopic knots have the same algebra** up to stable tame isomorphism, for all data. -/
theorem isStableTameIsomorphic_of_isotopicB {K' : SpaceKnot} {J' : Phase → Phase →L[ℝ] Phase}
    {d' : ReebChord K' → FreeAlgebra Coefficient (ReebChord K')} (hK : K.IsotopicB K')
    (h : IsConormalDifferential K J d) (h' : IsConormalDifferential K' J' d') :
    IsStableTameIsomorphic ReebChord.degree d ReebChord.degree d' :=
  Supplements.isStableTameIsomorphic_of_isotopicB hK h h'

/-- The variables `λ`, `μ` and `U` of the coefficients, as units. -/
def variableUnit (i : Fin 3) : Coefficientˣ :=
  Units.map (AddMonoidAlgebra.of ℤ (Fin 3 →₀ ℤ))
    (toUnits (Multiplicative.ofAdd (Finsupp.single i 1)))

/-- **Ng's formula:** for all data the algebra of the closure of a braid word is the framed knot DGA
of the word read backwards, at `-λ`, `-μ` and `U`. -/
theorem isStableTameIsomorphic_of_isClosure {n : ℕ} {w : List (Fin (n - 1) × Bool)}
    (h : IsConormalDifferential K J d)
    (hw : Braid.IsClosure (Braid.BraidGroup.mk n (FreeGroup.mk w)) K) :
    IsStableTameIsomorphic ReebChord.degree d Generator.degree
      (differentialGen n (-variableUnit 0) (-variableUnit 1) (variableUnit 2) 1 w.reverse) :=
  FurtherTheorems.ConormalAugmentation.isStableTameIsomorphic_of_isClosure (.refl K) h hw

/-- **The ellipse has a differential**, and it is an unknot. -/
theorem exists_isConormalDifferential_ellipse :
    ellipse.IsotopicB Knot.unknot ∧ ∃ (J : Phase → Phase →L[ℝ] Phase)
      (d : ReebChord ellipse → FreeAlgebra Coefficient (ReebChord ellipse)),
      IsConormalDifferential ellipse J d :=
  ⟨Checks.ConormalDGA.ellipse_isotopicB_unknot,
    Checks.ConormalDGA.exists_isConormalDifferential_ellipse⟩

/-- The monomial with the exponents `v` of `λ`, `μ` and `U`. -/
def monomial (v : Fin 3 → ℤ) : Coefficient :=
  AddMonoidAlgebra.single (Finsupp.equivFunOnFinite.symm v) 1

/-- The element `U + λ + μ + λ μ`. -/
def unknotScalar : Coefficient :=
  monomial ![0, 0, 1] + monomial ![1, 0, 0] + monomial ![0, 1, 0] + monomial ![1, 1, 0]

/-- **The short axes of the ellipse:** for all data their differentials are scalars that generate
the ideal of `U + λ + μ + λ μ`. -/
theorem span_short_ellipse {d : ReebChord ellipse → FreeAlgebra Coefficient (ReebChord ellipse)}
    (h : IsConormalDifferential ellipse J d) :
    Ideal.span {r : Coefficient | ∃ c : ReebChord ellipse, c.length = 2 ∧ d c = algebraMap _ _ r} =
      Ideal.span {unknotScalar} := by
  have h1 (c : ReebChord ellipse) : c.length = 2 ↔ c.degree = 1 := by
    rcases ContactCurves.ConormalDGA.ellipse_chord c with h | h <;> simp [h.1, h.2]
  have h0 (c : ReebChord ellipse) : c.degree ≠ 0 := by
    rcases ContactCurves.ConormalDGA.ellipse_chord c with h | h <;> simp [h.2]
  simp only [h1]
  exact Checks.ConormalDGA.span_scalars_unknot h Checks.ConormalDGA.ellipse_isotopicB_unknot h0

/-- **The differential of an unknot:** some unknot has chords of the degrees one and two only; the
differential of each chord of degree one is a monomial times `U + λ + μ + λ μ`, and that of each
chord of degree two is the difference of two chords of degree one, with monomials in front. -/
theorem exists_differential_unknot :
    ∃ (K : SpaceKnot) (J : Phase → Phase →L[ℝ] Phase)
      (d : ReebChord K → FreeAlgebra Coefficient (ReebChord K)), K.IsotopicB Knot.unknot ∧
      IsConormalDifferential K J d ∧ (∃ c : ReebChord K, c.degree = 2) ∧ ∀ c : ReebChord K,
        (c.degree = 1 ∧ ∃ v, d c = algebraMap _ _ (monomial v * unknotScalar)) ∨
        (c.degree = 2 ∧ ∃ (a b : ReebChord K) (v w : Fin 3 → ℤ), a ≠ b ∧ a.degree = 1 ∧
          b.degree = 1 ∧ d c = monomial v • FreeAlgebra.ι Coefficient a -
            monomial w • FreeAlgebra.ι Coefficient b) :=
  Checks.ConormalDGA.exists_unknotDifferential

/-! ### The generators on the ellipse -/

/-- A differential on the ellipse is given on four generators, the axes in their two directions:
short ones of degree one and long ones of degree two. -/
theorem generators_ellipse :
    Nat.card (ReebChord ellipse) = 4 ∧
      ∀ c : ReebChord ellipse, c.length = 2 ∧ c.degree = 1 ∨ c.length = 4 ∧ c.degree = 2 := by
  refine ⟨?_, ContactCurves.ConormalDGA.ellipse_chord⟩
  let ends : Set Space := {!₂[2, 0, 0], !₂[-2, 0, 0], !₂[0, 1, 0], !₂[0, -1, 0]}
  have hmem : ∀ c : ReebChord ellipse, c.start.1 ∈ ends ∧ c.finish.1 = -c.start.1 := fun c => by
    obtain ⟨s, t, hs, ht, h1, h2, h3⟩ := ellipse_chord_ends c
    rw [← hs, ← ht, ellipse_apply, ellipse_apply, h1, h2]
    refine ⟨?_, by ext i; fin_cases i <;> simp⟩
    have h := Real.sin_sq_add_cos_sq s
    rcases mul_eq_zero.1 h3 with e | e <;> rw [e] at h <;> norm_num at h <;>
      rcases h with h | h <;> simp [ends, e, h]
  have hinj : Function.Injective fun c : ReebChord ellipse => (⟨c.start.1, (hmem c).1⟩ : ends) := by
    intro c c' e
    have e1 : c.start.1 = c'.start.1 := congrArg Subtype.val e
    have key : ∀ z : ReebChord ellipse,
        z.length • z.start.2 = (-2 : ℝ) • z.start.1 ∧ ‖z.start.2‖ = 1 := fun z => by
      obtain ⟨-, -, hn, -⟩ := z.start_mem
      have h := (hmem z).2
      rw [ReebChord.finish, reebFlow] at h
      refine ⟨?_, hn⟩
      have : z.length • z.start.2 = -z.start.1 - z.start.1 := eq_sub_of_add_eq' h
      rw [this]
      module
    have hl : c.length = c'.length := by
      have a := congrArg norm (key c).1
      have b := congrArg norm (key c').1
      rw [norm_smul, (key c).2, mul_one, Real.norm_of_nonneg c.length_pos.le] at a
      rw [norm_smul, (key c').2, mul_one, Real.norm_of_nonneg c'.length_pos.le, ← e1] at b
      exact a.trans b.symm
    refine ReebChord.ext (Prod.ext e1 (smul_right_injective Space c.length_pos.ne' ?_)) hl
    show c.length • c.start.2 = c.length • c'.start.2
    rw [(key c).1, hl, (key c').1, e1]
  have hsurj : Function.Surjective fun c : ReebChord ellipse =>
      (⟨c.start.1, (hmem c).1⟩ : ends) := by
    rintro ⟨p, hp⟩
    simp only [ends, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    suffices ∃ c : ReebChord ellipse, c.start.1 = p by
      obtain ⟨c, rfl⟩ := this
      exact ⟨c, rfl⟩
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨longAxis, by rw [longAxis_start]⟩
    · refine ⟨⟨(!₂[-2, 0, 0], !₂[1, 0, 0]), 4, by norm_num, ⟨Real.pi, ?_, ?_, ?_⟩,
        ⟨0, ?_, ?_, ?_⟩⟩, rfl⟩
      all_goals first
        | exact norm_vec_eq_one (by ring)
        | (ext i; fin_cases i <;> simp [reebFlow, ellipse_apply] <;> norm_num)
        | (simp only [reebFlow]; rw [deriv_ellipse, inner_vec]; simp)
    · refine ⟨⟨(!₂[0, 1, 0], !₂[0, -1, 0]), 2, by norm_num, ⟨Real.pi / 2, ?_, ?_, ?_⟩,
        ⟨-(Real.pi / 2), ?_, ?_, ?_⟩⟩, rfl⟩
      all_goals first
        | exact norm_vec_eq_one (by ring)
        | (ext i; fin_cases i <;> simp [reebFlow, ellipse_apply] <;> norm_num)
        | (simp only [reebFlow]; rw [deriv_ellipse, inner_vec]; simp)
    · refine ⟨⟨(!₂[0, -1, 0], !₂[0, 1, 0]), 2, by norm_num, ⟨-(Real.pi / 2), ?_, ?_, ?_⟩,
        ⟨Real.pi / 2, ?_, ?_, ?_⟩⟩, rfl⟩
      all_goals first
        | exact norm_vec_eq_one (by ring)
        | (ext i; fin_cases i <;> simp [reebFlow, ellipse_apply] <;> norm_num)
        | (simp only [reebFlow]; rw [deriv_ellipse, inner_vec]; simp)
  rw [Nat.card_eq_of_bijective _ ⟨hinj, hsurj⟩, Nat.card_coe_set_eq]
  have ne : ∀ u v : Space, u 0 ≠ v 0 ∨ u 1 ≠ v 1 → u ≠ v := fun u v h e => by simp [e] at h
  rw [Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_pair]
  · exact ne _ _ (Or.inr (by norm_num))
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨ne _ _ (Or.inl (by norm_num)), ne _ _ (Or.inl (by norm_num))⟩
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨ne _ _ (Or.inl (by norm_num)), ne _ _ (Or.inl (by norm_num)),
      ne _ _ (Or.inl (by norm_num))⟩

end KnotContact.ConormalDGASanity

end
