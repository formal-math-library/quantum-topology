import Canon.FoamCategories.Webster.DerivedCategory
import Canon.Lemmas.ClassicalLanglands.AcyclicComplexes
import Canon.Lemmas.FoamCategories.Webster.GradingShiftTriangles
import Mathlib.Algebra.Homology.HomotopyCategory.HomologicalFunctor
import Mathlib.CategoryTheory.Functor.Derived.PointwiseLeftDerived
import Canon.Lemmas.KLR.OneBlackStrand
import Canon.Lemmas.KLR.TensorProductModuleExamples
import Canon.Lemmas.KLR.UpperDerivedCategory
import Canon.Lemmas.KhovanovStudies.WebsterBlocks.Support
import Canon.Lemmas.KhovanovStudies.WebsterBlocks.TwoFundamental
import Canon.Lemmas.KhovanovStudies.WebsterCatCUp
import Canon.Lemmas.KhovanovStudies.WebsterDerived.TrivialTensor
import Canon.Lemmas.FurtherNotions.MathlibLinks.WebsterTriangle
import Canon.Lemmas.ShortProofs.Webster.ProjectiveValue
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.QuantumInvariant.WeightForm

/-!
# Tests for the categories `𝒱^λ`

* The objects of `𝒱^λ` are the families, one for each block, of complexes of `C↑`, and a family of
  quasi-isomorphisms becomes an isomorphism. A module in one homological degree gives an object.
* The ground field repeated in the degrees `(i, -c i)` for all `i ≤ 0` lies in `C↑` exactly for
  `c ≥ D`: for `sl₂` and `D = 2`, its determinant, degrees above `-2i` are needed.
* For the empty sequence the blocks with black strands are trivial, so only graded vector spaces
  remain, and the ground field is not the zero object.
* The cohomology of a module `M` in homological degree `p` is `e(s) M_j` in degree `(p, j)` and
  zero elsewhere. For the ground field it has dimension one at `(p, 0)` and `X(a)[t]` moves it
  to `(p - t, -a)`. The idempotent of a violated triple cuts everything.
* The triangle of a cone is exact, both pairs of consecutive maps of an exact triangle compose
  to zero in cohomology, which is exact in the middle, also after an exact graded functor, and an
  identity followed by an identity is no exact triangle. The identity is exact and graded,
  composites of such functors are, so is the shift of the grading, and a constant functor at the
  ground field is not. For the empty sequence the exchange of the internal degrees `0` and `1` is
  not graded.
* The left derived functor of the shift of the grading by `a` moves the ground field from internal
  degree `0` to `a`.
* For `D = 1` the complexes of a block are those of Definition 4.8, and the objects that are zero in
  all other blocks form the derived category of the block. `𝒱^λ` is the direct sum of its blocks
  exactly when finitely many algebras are not zero.
* Blocks outside a set where the algebras vanish may be left out of `𝒱^λ`: for `sl₂` and one red
  strand `ω` two blocks are left, for two red strands `ω` three, with algebras of dimensions `1`,
  `5` and `9`.
* Quasi-isomorphisms are inverted: an object without cohomology is zero, and so is the third object
  of an exact triangle that starts with an isomorphism.
* The condition `C↑` is seen in `𝒱^λ`: the cohomology of an object vanishes for `i ≥ N` and for
  `D i + j ≤ M`, and one object has cohomology at all `(i, -D i)`, `i ≤ 0`. This object has all
  shifts `k(-c n)[n]` of the ground field, `n ≥ 0`, as retracts for `c = D`, and for `c < D` only an
  object `U` isomorphic to `U(1)` has all its shifts `U(-c n)[n]` as retracts of one object.
* A left derived functor is the termwise functor on complexes of projectives. For `M ↦ M ⊗ k` over
  `k[y]/(y²)`, which is not exact, it is not the termwise functor: at `k` it has the groups
  `Tor_p(k, k)` in the bidegrees `(-p, 2 d_i p)` for all `p ≥ 0`, and nothing in positive
  homological degree.
-/

namespace FoamCat.WebsterDerivedSanity

universe u v w

open CategoryTheory Limits KLR KLR.CupCap QuantumGroup GradedModuleCatB Webster
open TensorProductAlgebra (regularZero)

variable {I : Type u} (C : CartanDatum I) {k : Type v} [Field k]
  (Q : I → I → MvPolynomial (Fin 2) k) (D : ℕ) [Fact (IsParameterPolynomials C Q)]
  {l : ℕ} {ls : Fin l → I → ℕ} {ν : Multiset I}

/-! ### Objects -/

/-- A module in homological degree `p` and zero elsewhere is a complex of `C↑`. -/
theorem scaledComplexes_single (M : Mod C Q D ls ν) (p : ℤ) :
    scaledComplexes C Q D ls ν (CochainComplex.zeroDiff fun i : ℤ =>
      if i = p then M else fdZero k _) := by
  have : Module.Finite k (RestrictScalars k (TensorProductAlgebra Q ls ν) M.obj) := M.property
  obtain ⟨S, hS⟩ := exists_degree_bound M.obj
  obtain ⟨r, hrS⟩ : ∃ r : ℤ, ∀ n ∈ S, r ≤ n := S.bddBelow
  refine ⟨D * p + r - 1, p + 1, fun i j h => ?_⟩
  show (if i = p then M else fdZero k _).obj.deg j = ⊥
  by_cases hi : i = p
  · subst hi
    rw [if_pos rfl]
    refine (AddSubgroup.eq_bot_iff_forall _).2 fun x hx => ?_
    rw [← hS x]
    refine Finset.sum_eq_zero fun n hn => GradedModule.component_of_mem_ne M.obj.isInternal hx ?_
    have := hrS n hn
    omega
  · rw [if_neg hi]
    rfl

/-- The complex with `M` in homological degree `p`. -/
noncomputable def single (M : Mod C Q D ls ν) (p : ℤ) : Cplx C Q D ls ν :=
  ⟨_, scaledComplexes_single C Q D M p⟩

/-- The objects of `𝒱^λ` are the families of complexes of `C↑`, one for each multiset of black
labels. -/
theorem bijective_Q_obj :
    Function.Bijective fun K : ∀ ν, Cplx C Q D ls ν =>
      (fun ν => (scaledQuasiIso C Q D ls ν).Q.obj (K ν) : Cat C Q D ls) :=
  Function.Bijective.piMap fun ν =>
    (Localization.Construction.objEquiv (scaledQuasiIso C Q D ls ν)).bijective

/-- In `𝒱^λ` a family of quasi-isomorphisms becomes an isomorphism. -/
theorem nonempty_iso_of_quasiIso (K L : ∀ ν, Cplx C Q D ls ν) (f : ∀ ν, K ν ⟶ L ν)
    (hf : ∀ ν, scaledQuasiIso C Q D ls ν (f ν)) :
    Nonempty ((fun ν => (scaledQuasiIso C Q D ls ν).Q.obj (K ν) : Cat C Q D ls) ≅
      fun ν => (scaledQuasiIso C Q D ls ν).Q.obj (L ν)) :=
  ⟨Pi.isoMk fun ν => Localization.Construction.wIso (f ν) (hf ν)⟩

/-- A block whose algebra is zero is trivial: the localisation of complexes without nonzero
terms has all objects isomorphic. -/
theorem nonempty_iso_of_subsingleton [Subsingleton (TensorProductAlgebra Q ls ν)]
    (X Y : ScaledDerivedCategory C Q D ls ν) : Nonempty (X ≅ Y) := by
  obtain ⟨K, rfl⟩ := (Localization.Construction.objEquiv (scaledQuasiIso C Q D ls ν)).surjective X
  obtain ⟨L, rfl⟩ := (Localization.Construction.objEquiv (scaledQuasiIso C Q D ls ν)).surjective Y
  have hz : ∀ M : Mod C Q D ls ν, IsZero ((TensorProductAlgebra.FMod.forget (form C D)
      (symmetrizer C D) Q ls ν).obj M) := fun M =>
    ModuleCat.isZero_iff_subsingleton.2 (Module.subsingleton (TensorProductAlgebra Q ls ν) M.obj)
  refine ⟨Localization.Construction.wIso (ObjectProperty.homMk 0) ⟨fun n => ?_⟩⟩
  rw [quasiIsoAt_iff_exactAt']
  · exact ShortComplex.exact_of_isZero_X₂ _ (hz _)
  · exact ShortComplex.exact_of_isZero_X₂ _ (hz _)

/-- Example. For the empty sequence every block with a black strand is trivial, so two objects
with isomorphic components in the block without black strands are isomorphic: `𝒱^∅` is the
derived category of graded vector spaces. -/
theorem nonempty_iso_of_empty (X Y : Cat C Q D (Fin.elim0 : Fin 0 → I → ℕ))
    (e : X 0 ≅ Y 0) : Nonempty (X ≅ Y) := by
  refine ⟨Pi.isoMk fun ν => (?_ : Nonempty (X ν ≅ Y ν)).some⟩
  rcases eq_or_ne ν 0 with rfl | hν
  · exact ⟨e⟩
  · have := TensorProductAlgebra.subsingleton_of_no_red Q (Fin.elim0 : Fin 0 → I → ℕ) hν
    exact nonempty_iso_of_subsingleton C Q D (X ν) (Y ν)

/-- The family with the ground field in homological degree `p` of the block without black strands
and zero in the other blocks. -/
noncomputable def unitFamily [DecidableEq I] (p : ℤ) (ν : Multiset I) : Cplx C Q D ls ν :=
  if h : ν = 0 then h ▸ single C Q D (regularZero (form C D) (symmetrizer C D) Q ls) p
  else single C Q D (fdZero k _) p

/-- The complex with the ground field in homological degree `i` and internal degree `-c i` for
every `i ≤ 0`. -/
noncomputable def tower (c : ℤ) : CochainComplex (Mod C Q D ls (0 : Multiset I)) ℤ :=
  CochainComplex.zeroDiff fun i : ℤ =>
    if i ≤ 0 then fdShift (regularZero (form C D) (symmetrizer C D) Q ls) (-(c * i)) else fdZero k _

/-- Example. The complex of the ground field in the degrees `(i, -c i)`, `i ≤ 0`, which is
unbounded in one direction, lies in `C↑` exactly for `c ≥ D`. -/
theorem scaledComplexes_tower_iff (c : ℤ) :
    scaledComplexes C Q D ls 0 (tower C Q D (ls := ls) c) ↔ (D : ℤ) ≤ c := by
  refine ⟨?_, fun hc => ⟨-1, 1, fun i j h => ?_⟩⟩
  · rintro ⟨M, N, h⟩
    by_contra hc
    push Not at hc
    let i := min (min 0 (N - 1)) M
    have hi : i ≤ 0 := (min_le_left _ _).trans (min_le_left _ _)
    have hM : i ≤ M := min_le_right _ _
    have h1 : ((D : ℤ) - c) * i ≤ i := by nlinarith
    have h2 := h i (-(c * i)) (Or.inr (by linarith))
    change (if i ≤ 0 then fdShift (regularZero (form C D) (symmetrizer C D) Q ls) (-(c * i))
      else fdZero k _).obj.deg (-(c * i)) = ⊥ at h2
    rw [if_pos hi, fdShift_obj_deg_eq_bot_iff, sub_self] at h2
    exact TensorProductAlgebra.regularZero_deg_zero_ne_bot (form C D) (symmetrizer C D) Q ls h2
  · show (if i ≤ 0 then fdShift (regularZero (form C D) (symmetrizer C D) Q ls) (-(c * i))
      else fdZero k _).obj.deg j = ⊥
    by_cases hi : i ≤ 0
    · rw [if_pos hi, fdShift_obj_deg_eq_bot_iff]
      refine TensorProductAlgebra.regularZero_deg_of_ne (form C D) (symmetrizer C D) Q ls ?_
      intro hj
      rcases h with h | h
      · omega
      · nlinarith
    · rw [if_neg hi]
      rfl

/-- Example. For `sl₂` the determinant is `D = 2`: the ground field in the degrees `(i, -2i)`,
`i ≤ 0`, gives an object of `C↑`, that in the degrees `(i, -i)` none. -/
theorem scaledComplexes_tower_sl2 {k : Type} [Field k]
    (Q : Fin 1 → Fin 1 → MvPolynomial (Fin 2) k)
    [Fact (IsParameterPolynomials (CartanDatum.typeA 1) Q)] (ls : Fin l → Fin 1 → ℕ) :
    (CartanDatum.typeA 1).index = 2 ∧
      scaledComplexes (CartanDatum.typeA 1) Q 2 ls 0
        (tower (CartanDatum.typeA 1) Q 2 (ls := ls) 2) ∧
      ¬ scaledComplexes (CartanDatum.typeA 1) Q 2 ls 0
        (tower (CartanDatum.typeA 1) Q 2 (ls := ls) 1) :=
  ⟨by decide, (scaledComplexes_tower_iff _ Q 2 2).2 (by norm_num),
    fun h => absurd ((scaledComplexes_tower_iff _ Q 2 1).1 h) (by norm_num)⟩

/-! ### Cohomology -/

/-- The cohomology of a module in homological degree `p` is `e(s) M_j` at `(p, j)`. -/
theorem nonempty_cohomology_single (M : Mod C Q D ls ν) (s : StendhalTriple ls ν) (p j : ℤ) :
    Nonempty ((cohomology C Q D ls s p j).obj ((scaledQuasiIso C Q D ls ν).Q.obj
      (single C Q D M p)) ≅ (piece C Q D ls s j).obj M) :=
  ⟨(ShortComplex.HomologyData.ofZeros
    ((((piece C Q D ls s j).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (single C Q D M p).obj).sc p) ((piece C Q D ls s j).map_zero _ _)
      ((piece C Q D ls s j).map_zero _ _)).left.homologyIso ≪≫
    (piece C Q D ls s j).mapIso (eqToIso (if_pos rfl))⟩

/-- The cohomology of a module in homological degree `p` vanishes exactly away from `(p, j)` with
a nonzero element `x = e(s) x` of degree `j`. -/
theorem isZero_cohomology_single_iff (M : Mod C Q D ls ν) (s : StendhalTriple ls ν) (p i j : ℤ) :
    IsZero ((cohomology C Q D ls s i j).obj ((scaledQuasiIso C Q D ls ν).Q.obj
      (single C Q D M p))) ↔
      ¬ (i = p ∧ ∃ x ∈ M.obj.deg j, TensorProductAlgebra.idem Q ls s • x = x ∧ x ≠ 0) := by
  have h0 : ∀ N : Mod C Q D ls ν, IsZero ((piece C Q D ls s j).obj N) ↔
      ∀ x ∈ N.obj.deg j, TensorProductAlgebra.idem Q ls s • x = x → x = 0 := fun N => by
    rw [ModuleCat.isZero_iff_subsingleton]
    constructor
    · intro h x hx hs
      exact congrArg Subtype.val (h.elim (⟨x, hx, hs⟩ : pieceSubspace C Q D ls s j N)
        (0 : pieceSubspace C Q D ls s j N))
    · intro h
      exact ⟨fun x y => Subtype.ext ((h x.1 x.2.1 x.2.2).trans (h y.1 y.2.1 y.2.2).symm)⟩
  refine (HomologicalComplex.exactAt_iff_isZero_homology _ i).symm.trans
    ((CochainComplex.exactAt_map_zeroDiff_iff (piece C Q D ls s j) _ i).trans ?_)
  by_cases hi : i = p
  · rw [if_pos hi, h0]
    simp [hi]
  · rw [if_neg hi, h0]
    exact ⟨fun _ h => hi h.1, fun _ x _ _ => (PUnit.ext x 0 : x = 0)⟩

/-- Example. The cohomology of the ground field in homological degree `p` is nonzero exactly at
`(p, 0)`. -/
theorem isZero_cohomology_unit_iff (s : StendhalTriple ls (0 : Multiset I)) (p i j : ℤ) :
    IsZero ((cohomology C Q D ls s i j).obj ((scaledQuasiIso C Q D ls 0).Q.obj
      (single C Q D (regularZero (form C D) (symmetrizer C D) Q ls) p))) ↔ i ≠ p ∨ j ≠ 0 := by
  rw [isZero_cohomology_single_iff, not_and_or]
  refine or_congr_right ?_
  have hs : TensorProductAlgebra.idem Q ls s = 1 := by
    have := StendhalTriple.subsingleton_zero (lam := ls)
    rw [← TensorProductAlgebra.sum_idem Q ls, Fintype.sum_subsingleton _ s]
  constructor
  · intro h hj
    subst hj
    exact TensorProductAlgebra.regularZero_deg_zero_ne_bot (form C D) (symmetrizer C D) Q ls
      ((AddSubgroup.eq_bot_iff_forall _).2 fun x hx => by_contra fun hx0 =>
        h ⟨x, hx, by rw [hs, one_smul], hx0⟩)
  · rintro hj ⟨x, hx, -, hx0⟩
    exact hx0 ((AddSubgroup.eq_bot_iff_forall _).1
      (TensorProductAlgebra.regularZero_deg_of_ne _ _ Q ls hj) x hx)

/-- The cohomology of the ground field at `(p, 0)` has dimension one. -/
theorem finrank_cohomology_unit (s : StendhalTriple ls (0 : Multiset I)) (p : ℤ) :
    Module.finrank k ((cohomology C Q D ls s p 0).obj ((scaledQuasiIso C Q D ls 0).Q.obj
      (single C Q D (regularZero (form C D) (symmetrizer C D) Q ls) p))) = 1 := by
  obtain ⟨e⟩ := nonempty_cohomology_single C Q D
    (regularZero (form C D) (symmetrizer C D) Q ls) s p 0
  rw [e.toLinearEquiv.finrank_eq]
  have := StendhalTriple.subsingleton_zero (lam := ls)
  have hs : TensorProductAlgebra.idem Q ls s = 1 := by
    rw [← TensorProductAlgebra.sum_idem Q ls, Fintype.sum_subsingleton _ s]
  let one : pieceSubspace C Q D ls s 0 (regularZero (form C D) (symmetrizer C D) Q ls) :=
    ⟨(1 : TensorProductAlgebra Q ls (0 : Multiset I)),
      TensorProductAlgebra.one_mem_grading Q ls (form C D) (symmetrizer C D),
      (mul_one (TensorProductAlgebra.idem Q ls s)).trans hs⟩
  refine finrank_eq_one one ?_ ?_
  · intro h
    have := (TensorProductAlgebra.algebraMap_zero_bijective Q ls).1.nontrivial
    exact one_ne_zero (α := TensorProductAlgebra Q ls (0 : Multiset I)) (congrArg Subtype.val h)
  · intro x
    obtain ⟨r, hr⟩ := (TensorProductAlgebra.algebraMap_zero_bijective Q ls).2
      (x.1 : TensorProductAlgebra Q ls (0 : Multiset I))
    refine ⟨r, Subtype.ext ?_⟩
    exact (mul_one _).trans hr

/-- The idempotent of a violated triple cuts all cohomology. -/
theorem isZero_cohomology_of_isViolated {s : StendhalTriple ls ν} (hs : s.IsViolated) (i j : ℤ)
    (K : Cplx C Q D ls ν) :
    IsZero ((cohomology C Q D ls s i j).obj ((scaledQuasiIso C Q D ls ν).Q.obj K)) := by
  refine (HomologicalComplex.exactAt_iff_isZero_homology _ i).1
    (ShortComplex.exact_of_isZero_X₂ _ (ModuleCat.isZero_iff_subsingleton.2 ⟨fun x y => ?_⟩))
  refine Subtype.ext ?_
  have hz : ∀ z : (K.obj.X i).obj, TensorProductAlgebra.idem Q ls s • z = 0 := fun z => by
    rw [TensorProductAlgebra.idem_eq_zero_of_isViolated Q ls hs, zero_smul]
  exact x.2.2.symm.trans ((hz _).trans ((hz _).symm.trans y.2.2))

/-- A block with a nonzero algebra has a triple whose idempotent is not zero. -/
theorem exists_idem_ne_zero [Nontrivial (TensorProductAlgebra Q ls ν)] :
    ∃ s, TensorProductAlgebra.idem Q ls s ≠ (0 : TensorProductAlgebra Q ls ν) := by
  by_contra h
  push Not at h
  exact one_ne_zero ((TensorProductAlgebra.sum_idem Q ls).symm.trans
    (Finset.sum_eq_zero fun s _ => h s))

/-- Example. With one red strand of weight `n ≥ 1` and one black strand the cohomology of the
block sees the idempotent: it is nonzero at the triple with the red strand on the left and zero at
the violated one. -/
theorem cohomology_one_strand (lam : Fin 1 → I → ℕ) (i : I) (hn : 1 ≤ lam 0 i) :
    ∃ (M : Mod C Q D lam ({i} : Multiset I)) (s t : StendhalTriple lam ({i} : Multiset I)),
      ¬ IsZero ((cohomology C Q D lam s 0 0).obj ((scaledQuasiIso C Q D lam _).Q.obj
          (single C Q D M 0))) ∧
        IsZero ((cohomology C Q D lam t 0 0).obj ((scaledQuasiIso C Q D lam _).Q.obj
          (single C Q D M 0))) := by
  let M : Mod C Q D lam ({i} : Multiset I) :=
    ⟨regular _, isFiniteDimensional_regular_iff_finite.2
      (Module.Finite.of_basis (TensorProductAlgebra.dotBasis Q lam i))⟩
  let v : StendhalTriple lam ({i} : Multiset I) := StendhalTriple.onePos lam i 0
  have hv : v.IsViolated := (StendhalTriple.onePos_isViolated_iff (Nat.zero_le 1)).2 rfl
  have : Nontrivial (TensorProductAlgebra Q lam ({i} : Multiset I)) := by
    refine Module.nontrivial_of_finrank_pos (R := k) ?_
    rw [Module.finrank_eq_card_basis (TensorProductAlgebra.dotBasis Q lam i), Fintype.card_fin]
    omega
  obtain ⟨s, hs⟩ := exists_idem_ne_zero Q (ls := lam) (ν := {i})
  refine ⟨M, s, v, ?_, isZero_cohomology_of_isViolated C Q D hv 0 0 _⟩
  rw [isZero_cohomology_single_iff, not_not]
  exact ⟨rfl, TensorProductAlgebra.idem Q lam s, (Submodule.mem_map_of_mem
    (f := (TensorProductAlgebra.mk Q lam).toLinearMap)
    (StendhalAlgebra.idem_mem_grading Q lam (form C D) (symmetrizer C D) s)),
    TensorProductAlgebra.idem_mul_idem Q lam s, hs⟩

/-- Non-example. Not all objects of `𝒱^∅` are isomorphic: the ground field and the zero module
differ, so that the block without black strands is not trivial. -/
theorem not_forall_nonempty_iso_empty :
    ¬ ∀ X Y : Cat C Q D (Fin.elim0 : Fin 0 → I → ℕ), Nonempty (X ≅ Y) := by
  classical
  intro h
  let X : Cat C Q D (Fin.elim0 : Fin 0 → I → ℕ) := fun ν =>
    (scaledQuasiIso C Q D _ ν).Q.obj (unitFamily C Q D 0 ν)
  let Y : Cat C Q D (Fin.elim0 : Fin 0 → I → ℕ) := fun ν =>
    (scaledQuasiIso C Q D _ ν).Q.obj (single C Q D (fdZero k _) 0)
  obtain ⟨e⟩ := h X Y
  obtain ⟨s⟩ : Nonempty (StendhalTriple (Fin.elim0 : Fin 0 → I → ℕ) (0 : Multiset I)) := by
    by_contra hne
    have := (TensorProductAlgebra.algebraMap_zero_bijective Q
      (Fin.elim0 : Fin 0 → I → ℕ)).1.nontrivial
    exact one_ne_zero (α := TensorProductAlgebra Q (Fin.elim0 : Fin 0 → I → ℕ) (0 : Multiset I))
      ((TensorProductAlgebra.sum_idem Q _).symm.trans
        (Finset.sum_eq_zero fun s _ => absurd ⟨s⟩ hne))
  have h1 := ((cohomology C Q D _ s 0 0).mapIso ((Pi.eval _ (0 : Multiset I)).mapIso e)).isZero_iff
  simp only [Pi.eval_obj, X, Y, unitFamily, dite_true] at h1
  rw [isZero_cohomology_unit_iff, isZero_cohomology_single_iff] at h1
  refine absurd (h1.2 ?_) (by simp)
  rintro ⟨-, x, -, -, hx⟩
  exact hx (PUnit.ext x 0)

/-! ### Shifts -/

/-- `X(a)[t]` of a module in homological degree `p` is the module with its degrees lowered by `a`
in homological degree `p - t`. -/
theorem nonempty_shift_single (M : Mod C Q D ls ν) (p a t : ℤ) :
    Nonempty ((shift C Q D ls ν a t).obj ((scaledQuasiIso C Q D ls ν).Q.obj (single C Q D M p)) ≅
      (scaledQuasiIso C Q D ls ν).Q.obj (single C Q D (fdShift M (-a)) (p - t))) := by
  refine ⟨(scaledQuasiIso C Q D ls ν).Q.mapIso (ObjectProperty.isoMk _
    (HomologicalComplex.Hom.isoOfComponents (fun i => eqToIso ?_) fun i j _ => ?_))⟩
  · show (gradingShift C Q D ls ν (-a)).obj (if i + t = p then M else fdZero k _) =
      if i = p - t then fdShift M (-a) else fdZero k _
    by_cases h : i + t = p
    · rw [if_pos h, if_pos (by omega)]
      rfl
    · rw [if_neg h, if_neg (by omega)]
      rfl
  · show _ ≫ (0 : _ ⟶ _) = (gradingShift C Q D ls ν (-a)).map (t.negOnePow • (0 : _ ⟶ _)) ≫ _
    exact comp_zero.trans (zero_comp.symm.trans (congrArg (· ≫ _)
      ((congrArg _ (smul_zero t.negOnePow)).trans ((gradingShift C Q D ls ν (-a)).map_zero _ _)).symm))

/-- `(a)[t]` moves the cohomology of the ground field from `(p, 0)` to `(p - t, -a)`. -/
theorem isZero_cohomology_shift_iff (s : StendhalTriple ls (0 : Multiset I)) (p a t i j : ℤ) :
    IsZero ((cohomology C Q D ls s i j).obj ((shift C Q D ls 0 a t).obj
      ((scaledQuasiIso C Q D ls 0).Q.obj
        (single C Q D (regularZero (form C D) (symmetrizer C D) Q ls) p)))) ↔
      i ≠ p - t ∨ j ≠ -a := by
  obtain ⟨e⟩ := nonempty_shift_single C Q D (regularZero (form C D) (symmetrizer C D) Q ls) p a t
  rw [((cohomology C Q D ls s i j).mapIso e).isZero_iff, isZero_cohomology_single_iff,
    ← not_and_or, not_iff_not]
  refine and_congr_right fun _ => ?_
  have h : (∃ x ∈ (regularZero (form C D) (symmetrizer C D) Q ls).obj.deg (j - -a),
      TensorProductAlgebra.idem Q ls s • x = x ∧ x ≠ 0) ↔ j - -a = 0 := by
    have h1 := (isZero_cohomology_single_iff C Q D _ s p p (j - -a)).symm.trans
      (isZero_cohomology_unit_iff C Q D s p p (j - -a))
    refine not_iff_not.1 ?_
    simpa [-not_exists, -not_and] using h1
  exact h.trans (by omega)

/-! ### Exact triangles and exact graded functors -/

/-- The triangle of a family of morphisms of complexes and their cones is exact. -/
theorem isExactTriangle_cone (K L : ∀ ν, Cplx C Q D ls ν) (f : ∀ ν, K ν ⟶ L ν) :
    IsExactTriangle C Q D
      (X := fun ν => (scaledQuasiIso C Q D ls ν).Q.obj (K ν))
      (fun ν => (scaledQuasiIso C Q D ls ν).Q.map (f ν))
      (fun ν => (scaledQuasiIso C Q D ls ν).Q.map (coneInr C Q D (f ν)))
      (fun ν => (scaledQuasiIso C Q D ls ν).Q.map (coneToShift C Q D (f ν))) :=
  ⟨K, L, f, Iso.refl _, Iso.refl _, Iso.refl _, fun ν =>
    ⟨(Category.comp_id _).trans (Category.id_comp _).symm,
      (Category.comp_id _).trans (Category.id_comp _).symm, by
      refine ((congrArg (_ ≫ ·) ((shift C Q D ls ν 0 1).map_id _)).trans ?_)
      exact (Category.comp_id _).trans (Category.id_comp _).symm⟩⟩

/-- The two pairs of consecutive maps of an exact triangle compose to zero in cohomology. -/
theorem map_comp_eq_zero {X Y Z : Cat C Q D ls} {u : X ⟶ Y} {v : Y ⟶ Z}
    {w : Z ⟶ (shiftAll C Q D ls 0 1).obj X} (h : IsExactTriangle C Q D u v w) (ν : Multiset I)
    (s : StendhalTriple ls ν) (i j : ℤ) :
    (cohomology C Q D ls s i j).map (u ν ≫ v ν) = 0 := by
  obtain ⟨K, L, f, eX, eY, eZ, h⟩ := h
  obtain ⟨hu, hv, -⟩ := h ν
  let F := cohomology C Q D ls s i j
  let W := scaledQuasiIso C Q D ls ν
  have hz : F.map (W.Q.map (f ν ≫ coneInr C Q D (f ν))) = 0 := by
    let H : Homotopy ((f ν).hom ≫ CochainComplex.mappingCone.inr (f ν).hom) 0 :=
      (CochainComplex.HomComplex.Cochain.equivHomotopy _ _).symm
        ⟨CochainComplex.mappingCone.inl _, by simp [CochainComplex.mappingCone.δ_inl]⟩
    refine (((piece C Q D ls s j).mapHomotopy H).homologyMap_eq i).trans ?_
    rw [CategoryTheory.Functor.map_zero, HomologicalComplex.homologyMap_zero]
    rfl
  have : IsIso (eZ.hom ν) := ⟨eZ.inv ν, congrFun eZ.hom_inv_id ν, congrFun eZ.inv_hom_id ν⟩
  rw [← cancel_mono (F.map (eZ.hom ν)), ← F.map_comp, Category.assoc, hv, ← Category.assoc, hu,
    Category.assoc, ← W.Q.map_comp, F.map_comp, hz, comp_zero, zero_comp]

/-- The last two maps of an exact triangle compose to zero in cohomology. -/
theorem map_comp_third_eq_zero {X Y Z : Cat C Q D ls} {u : X ⟶ Y} {v : Y ⟶ Z}
    {w : Z ⟶ (shiftAll C Q D ls 0 1).obj X} (h : IsExactTriangle C Q D u v w) (ν : Multiset I)
    (s : StendhalTriple ls ν) (i j : ℤ) :
    (cohomology C Q D ls s i j).map (v ν ≫ w ν) = 0 := by
  obtain ⟨K, L, f, eX, eY, eZ, h⟩ := h
  obtain ⟨-, hv, hw⟩ := h ν
  let F := cohomology C Q D ls s i j
  let W := scaledQuasiIso C Q D ls ν
  have hz : coneInr C Q D (f ν) ≫ coneToShift C Q D (f ν) = 0 := ObjectProperty.hom_ext _ (by
    show CochainComplex.mappingCone.inr (f ν).hom ≫ _ ≫ _ = 0
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (CochainComplex.mappingCone.inr_triangleδ (f ν).hom)).trans zero_comp))
  have h0 : F.map (W.Q.map (coneInr C Q D (f ν) ≫ coneToShift C Q D (f ν))) = 0 := by
    rw [hz]
    refine (congrArg (fun g => HomologicalComplex.homologyMap g i)
      (Functor.map_zero ((piece C Q D ls s j).mapHomologicalComplex (ComplexShape.up ℤ)) _ _)).trans ?_
    exact HomologicalComplex.homologyMap_zero _ _ _
  have : IsIso (eX.hom ν) := ⟨eX.inv ν, congrFun eX.hom_inv_id ν, congrFun eX.inv_hom_id ν⟩
  let G := shift C Q D ls ν 0 1
  have key : ∀ (v' : Y ν ⟶ Z ν) (w' : Z ν ⟶ G.obj (X ν)) (eY' : Y ν ⟶ W.Q.obj (L ν))
      (eZ' : Z ν ⟶ W.Q.obj (cone C Q D (f ν))),
      v' ≫ eZ' = eY' ≫ W.Q.map (coneInr C Q D (f ν)) →
      w' ≫ G.map (eX.hom ν) = eZ' ≫ W.Q.map (coneToShift C Q D (f ν)) →
      F.map (v' ≫ w') = 0 := fun v' w' eY' eZ' hv' hw' => by
    rw [← cancel_mono (F.map (G.map (eX.hom ν))), zero_comp, ← F.map_comp]
    refine (congrArg F.map ((Category.assoc v' w' _).trans ((congrArg (v' ≫ ·) hw').trans
      ((Category.assoc v' eZ' _).symm.trans ((congrArg (· ≫ _) hv').trans
        ((Category.assoc eY' _ _).trans (congrArg (eY' ≫ ·) (W.Q.map_comp _ _).symm))))))).trans ?_
    exact (F.map_comp _ _).trans ((congrArg (F.map eY' ≫ ·) h0).trans comp_zero)
  exact key (v ν) (w ν) (eY.hom ν) (eZ.hom ν) hv hw

/-- Non-example. On the ground field two identity maps do not begin an exact triangle. -/
theorem not_isExactTriangle_id [DecidableEq I] :
    ∀ w, ¬ IsExactTriangle C Q D
      (𝟙 (fun ν => (scaledQuasiIso C Q D ls ν).Q.obj (unitFamily C Q D 0 ν) : Cat C Q D ls))
      (𝟙 _) w := by
  intro w h
  obtain ⟨s⟩ : Nonempty (StendhalTriple ls (0 : Multiset I)) := by
    by_contra hne
    have := (TensorProductAlgebra.algebraMap_zero_bijective Q ls).1.nontrivial
    exact one_ne_zero (α := TensorProductAlgebra Q ls (0 : Multiset I))
      ((TensorProductAlgebra.sum_idem Q ls).symm.trans
        (Finset.sum_eq_zero fun s _ => absurd ⟨s⟩ hne))
  have h1 := map_comp_eq_zero C Q D h 0 s 0 0
  have h2 : ¬ IsZero ((cohomology C Q D ls s 0 0).obj
      ((scaledQuasiIso C Q D ls 0).Q.obj (unitFamily C Q D 0 0))) := by
    simp only [unitFamily, dite_true]
    rw [isZero_cohomology_unit_iff]
    simp
  refine h2 ((IsZero.iff_id_eq_zero _).2 ?_)
  rw [← h1]
  exact ((cohomology C Q D ls s 0 0).map_id _).symm.trans
    (congrArg _ (Category.comp_id _).symm)

/-- The identity functor is exact and graded. -/
theorem isExactGraded_id : IsExactGraded C Q D (𝟭 (Cat C Q D ls)) := by
  refine ⟨⟨Iso.refl _, fun X Y Z u v w h => ?_⟩, fun a => ⟨Iso.refl _⟩⟩
  rwa [show (𝟭 (Cat C Q D ls)).map w ≫ (Iso.refl _ :
    shiftAll C Q D ls 0 1 ⋙ 𝟭 _ ≅ 𝟭 _ ⋙ shiftAll C Q D ls 0 1).hom.app X = w from
      Category.comp_id _]

/-- The composite of exact graded functors is exact and graded. -/
theorem isExactGraded_comp {l' l'' : ℕ} {ls' : Fin l' → I → ℕ} {ls'' : Fin l'' → I → ℕ}
    {Φ : Cat C Q D ls ⥤ Cat C Q D ls'} {Ψ : Cat C Q D ls' ⥤ Cat C Q D ls''}
    (hΦ : IsExactGraded C Q D Φ) (hΨ : IsExactGraded C Q D Ψ) :
    IsExactGraded C Q D (Φ ⋙ Ψ) := by
  obtain ⟨⟨e, he⟩, hg⟩ := hΦ
  obtain ⟨⟨e', he'⟩, hg'⟩ := hΨ
  refine ⟨⟨(Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e Ψ ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft Φ e' ≪≫ (Functor.associator _ _ _).symm,
      fun X Y Z u v w h => ?_⟩, fun a => ⟨(Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (hg a).some Ψ ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft Φ (hg' a).some ≪≫ (Functor.associator _ _ _).symm⟩⟩
  simpa using he' _ _ _ _ _ _ (he _ _ _ _ _ _ h)

/-- Non-example. The constant functor at the ground field is not exact and graded. -/
theorem not_isExactGraded_const [DecidableEq I] :
    ¬ IsExactGraded C Q D ((Functor.const (Cat C Q D ls)).obj
      (fun ν => (scaledQuasiIso C Q D ls ν).Q.obj (unitFamily C Q D 0 ν) : Cat C Q D ls)) := by
  rintro ⟨⟨e, -⟩, -⟩
  let X : Cat C Q D ls := fun ν => (scaledQuasiIso C Q D ls ν).Q.obj (unitFamily C Q D 0 ν)
  obtain ⟨s⟩ : Nonempty (StendhalTriple ls (0 : Multiset I)) := by
    by_contra hne
    have := (TensorProductAlgebra.algebraMap_zero_bijective Q ls).1.nontrivial
    exact one_ne_zero (α := TensorProductAlgebra Q ls (0 : Multiset I))
      ((TensorProductAlgebra.sum_idem Q ls).symm.trans
        (Finset.sum_eq_zero fun s _ => absurd ⟨s⟩ hne))
  let F := cohomology C Q D ls s 0 0
  have h1 : IsZero (F.obj (X 0)) ↔ IsZero (F.obj ((shift C Q D ls 0 0 1).obj (X 0))) :=
    (F.mapIso ((Pi.eval _ (0 : Multiset I)).mapIso (e.app X))).isZero_iff
  simp only [X, unitFamily, dite_true, F] at h1
  rw [isZero_cohomology_unit_iff, isZero_cohomology_shift_iff] at h1
  simp at h1

/-- For the empty sequence the functor of modules that exchanges the degrees `0` and `1`. The
algebras lie in degree `0`, so the degrees are a module structure in each order. -/
noncomputable def exchange (ν : Multiset I) :
    Mod C Q D (Fin.elim0 : Fin 0 → I → ℕ) ν ⥤ Mod C Q D (Fin.elim0 : Fin 0 → I → ℕ) ν where
  obj M := ⟨{ carrier := M.obj
              deg := fun n => M.obj.deg (Equiv.swap 0 1 n)
              isInternal := GradedModule.isInternal_comp_equiv _ M.obj.isInternal
              smul_mem := fun {i j a m} ha hm => by
                rcases eq_or_ne i 0 with rfl | hi
                · simpa using M.obj.smul_mem ha hm
                · have h0 : a = 0 := by
                    rcases eq_or_ne ν 0 with rfl | hν
                    · exact TensorProductAlgebra.eq_zero_of_mem_grading_zero _ _ Q _ hi ha
                    · have := TensorProductAlgebra.subsingleton_of_no_red Q
                        (Fin.elim0 : Fin 0 → I → ℕ) hν
                      exact Subsingleton.elim _ _
                  rw [h0, zero_smul]
                  exact zero_mem _ }, M.property⟩
  map f := ObjectProperty.homMk ⟨f.hom.1, fun n => f.hom.2 (Equiv.swap 0 1 n)⟩

instance exchange_additive (ν : Multiset I) : (exchange C Q D ν).Additive where
  map_add := rfl

theorem isDegreeBounded_exchange (ν : Multiset I) : IsDegreeBounded C Q D (exchange C Q D ν) :=
  ⟨1, fun _ j h => h _ (by rw [Equiv.swap_apply_def]; split_ifs <;> omega)⟩

/-- The exchange of the internal degrees `0` and `1` on a block of `𝒱^∅`. -/
noncomputable def exchangeBlock (ν : Multiset I) :
    ScaledDerivedCategory C Q D (Fin.elim0 : Fin 0 → I → ℕ) ν ⥤
      ScaledDerivedCategory C Q D (Fin.elim0 : Fin 0 → I → ℕ) ν :=
  Localization.Construction.lift
    (termwise (exchange C Q D ν) (isDegreeBounded_exchange C Q D ν) ⋙ (scaledQuasiIso C Q D _ ν).Q)
    fun _ _ f hf => Localization.inverts (scaledQuasiIso C Q D _ ν).Q _ _
      (show scaledQuasiIso C Q D _ ν ((termwise _ (isDegreeBounded_exchange C Q D ν)).map f) from hf)

/-- On a module in homological degree `p` it is the exchange of the degrees of the module. -/
theorem nonempty_exchangeBlock_single {ν : Multiset I}
    (M : Mod C Q D (Fin.elim0 : Fin 0 → I → ℕ) ν) (p : ℤ) :
    Nonempty ((exchangeBlock C Q D ν).obj ((scaledQuasiIso C Q D _ ν).Q.obj (single C Q D M p)) ≅
      (scaledQuasiIso C Q D _ ν).Q.obj (single C Q D ((exchange C Q D ν).obj M) p)) :=
  ⟨(scaledQuasiIso C Q D _ ν).Q.mapIso (ObjectProperty.isoMk _
    (HomologicalComplex.Hom.isoOfComponents (fun i => eqToIso (by
      show (exchange C Q D ν).obj (if i = p then M else fdZero k _) =
        if i = p then (exchange C Q D ν).obj M else fdZero k _
      split_ifs <;> rfl)) fun i j _ => by
        show _ ≫ (0 : _ ⟶ _) = (exchange C Q D ν).map (0 : _ ⟶ _) ≫ _
        exact comp_zero.trans (zero_comp.symm.trans
          (congrArg (· ≫ _) ((exchange C Q D ν).map_zero _ _).symm))))⟩

/-- Non-example. The exchange of the internal degrees `0` and `1` on `𝒱^∅` keeps the underlying
complexes, but it does not commute with the shifts of the grading: it is not graded. -/
theorem not_isExactGraded_exchange :
    ¬ IsExactGraded C Q D (Functor.pi fun ν => exchangeBlock C Q D ν) := by
  classical
  rintro ⟨-, h⟩
  obtain ⟨e⟩ := h (-2)
  let R := regularZero (form C D) (symmetrizer C D) Q (Fin.elim0 : Fin 0 → I → ℕ)
  let s : StendhalTriple (Fin.elim0 : Fin 0 → I → ℕ) (0 : Multiset I) :=
    ⟨⟨fun a => absurd a.isLt (by simp), rfl⟩, ⟨fun _ => 0, fun _ _ _ => le_rfl⟩⟩
  have e0 : (exchangeBlock C Q D 0).obj ((shift C Q D _ 0 (-2) 0).obj
      ((scaledQuasiIso C Q D _ 0).Q.obj (unitFamily C Q D 0 0))) ≅
      (shift C Q D _ 0 (-2) 0).obj ((exchangeBlock C Q D 0).obj
        ((scaledQuasiIso C Q D _ 0).Q.obj (unitFamily C Q D 0 0))) :=
    (Pi.eval _ (0 : Multiset I)).mapIso (e.app fun ν =>
      (scaledQuasiIso C Q D _ ν).Q.obj (unitFamily C Q D 0 ν))
  rw [show unitFamily C Q D 0 0 = single C Q D R 0 from dif_pos rfl] at e0
  obtain ⟨e1⟩ := nonempty_shift_single C Q D R 0 (-2) 0
  obtain ⟨e2⟩ := nonempty_exchangeBlock_single C Q D (fdShift R (- -2)) (0 - 0)
  obtain ⟨e3⟩ := nonempty_exchangeBlock_single C Q D R 0
  obtain ⟨e4⟩ := nonempty_shift_single C Q D ((exchange C Q D 0).obj R) 0 (-2) 0
  have h1 := ((cohomology C Q D _ s 0 2).mapIso (e2.symm ≪≫ (exchangeBlock C Q D 0).mapIso e1.symm ≪≫
    e0 ≪≫ (shift C Q D _ 0 (-2) 0).mapIso e3 ≪≫ e4)).isZero_iff
  rw [isZero_cohomology_single_iff, isZero_cohomology_single_iff, not_iff_not] at h1
  obtain ⟨-, hR⟩ := not_not.1 (mt (isZero_cohomology_single_iff C Q D R s 0 0 0).2 fun h =>
    by simpa using (isZero_cohomology_unit_iff C Q D s 0 0 0).1 h)
  obtain ⟨-, x, hx, hs⟩ := h1.1 ⟨rfl, hR⟩
  exact (isZero_cohomology_single_iff C Q D R s 0 0 1).1
    ((isZero_cohomology_unit_iff C Q D s 0 0 1).2 (by simp)) ⟨rfl, x, hx, hs⟩

/-- In a mapping cone of complexes of vector spaces a class killed by the inclusion of the target
comes from the source. -/
theorem exists_homologyMap_eq {K L : CochainComplex (ModuleCat.{max u v} k) ℤ} (φ : K ⟶ L) (i : ℤ)
    (x : L.homology i)
    (hx : HomologicalComplex.homologyMap (CochainComplex.mappingCone.inr φ) i x = 0) :
    ∃ y, HomologicalComplex.homologyMap φ i y = x := by
  let e := HomotopyCategory.homologyFunctorFactors (ModuleCat.{max u v} k) (ComplexShape.up ℤ) i
  have hS : (ShortComplex.mk (HomologicalComplex.homologyMap φ i)
      (HomologicalComplex.homologyMap (CochainComplex.mappingCone.inr φ) i) (by
        rw [← HomologicalComplex.homologyMap_comp]
        exact (((CochainComplex.HomComplex.Cochain.equivHomotopy _ _).symm
          ⟨CochainComplex.mappingCone.inl φ, by
            simp [CochainComplex.mappingCone.δ_inl]⟩ :
          Homotopy (φ ≫ CochainComplex.mappingCone.inr φ) 0).homologyMap_eq i).trans
            (HomologicalComplex.homologyMap_zero _ _ _))).Exact :=
    (ShortComplex.exact_iff_of_iso
      (ShortComplex.isoMk (e.app _) (e.app _) (e.app _) (e.hom.naturality φ).symm
        (e.hom.naturality (CochainComplex.mappingCone.inr φ)).symm)).1
      ((HomotopyCategory.homologyFunctor _ _ i).map_distinguished_exact _
        (HomotopyCategory.mappingCone_triangleh_distinguished φ))
  exact (ShortComplex.moduleCat_exact_iff _).1 hS x hx

/-- In the triangle of a cone, a class killed by the second map comes from the first. -/
theorem exists_map_Q_eq {ν : Multiset I} (s : StendhalTriple ls ν) (i j : ℤ) {K L : Cplx C Q D ls ν}
    (f : K ⟶ L)
    (x : (cohomology C Q D ls s i j).obj ((scaledQuasiIso C Q D ls ν).Q.obj L))
    (hx : (cohomology C Q D ls s i j).map ((scaledQuasiIso C Q D ls ν).Q.map (coneInr C Q D f)) x =
      0) :
    ∃ y, (cohomology C Q D ls s i j).map ((scaledQuasiIso C Q D ls ν).Q.map f) y = x := by
  let P := piece C Q D ls s j
  refine exists_homologyMap_eq
    ((P.mapHomologicalComplex (ComplexShape.up ℤ)).map f.hom) i x ?_
  have h := congrArg (HomologicalComplex.homologyMap
    (CochainComplex.mappingCone.mapHomologicalComplexIso f.hom P).hom i) hx
  rw [← CochainComplex.mappingCone.map_inr f.hom P, HomologicalComplex.homologyMap_comp]
  exact h.trans (map_zero _)

/-- The cohomology of an exact triangle is exact in the middle. -/
theorem ker_le_range_of_isExactTriangle {X Y Z : Cat C Q D ls} {u : X ⟶ Y} {v : Y ⟶ Z}
    {w : Z ⟶ (shiftAll C Q D ls 0 1).obj X} (h : IsExactTriangle C Q D u v w) (ν : Multiset I)
    (s : StendhalTriple ls ν) (i j : ℤ) :
    LinearMap.ker ((cohomology C Q D ls s i j).map (v ν)).hom ≤
      LinearMap.range ((cohomology C Q D ls s i j).map (u ν)).hom := by
  obtain ⟨K, L, f, eX, eY, eZ, h⟩ := h
  obtain ⟨hu, hv, -⟩ := h ν
  let F := cohomology C Q D ls s i j
  let W := scaledQuasiIso C Q D ls ν
  intro x hx
  rw [LinearMap.mem_ker] at hx
  have h1 : F.map (v ν ≫ eZ.hom ν) x = 0 := by
    rw [F.map_comp]
    exact (congrArg (F.map (eZ.hom ν)).hom hx).trans (map_zero _)
  rw [hv, F.map_comp] at h1
  obtain ⟨y, hy⟩ := exists_map_Q_eq C Q D s i j (f ν) (F.map (eY.hom ν) x) h1
  refine ⟨F.map (eX.inv ν) y, ?_⟩
  have h4 : eX.inv ν ≫ u ν ≫ eY.hom ν = W.Q.map (f ν) := by
    rw [hu, ← Category.assoc]
    exact (congrArg (· ≫ _) (congrFun eX.inv_hom_id ν)).trans (Category.id_comp _)
  have : IsIso (eY.hom ν) := ⟨eY.inv ν, congrFun eY.hom_inv_id ν, congrFun eY.inv_hom_id ν⟩
  have hinj : Function.Injective (F.map (eY.hom ν)) :=
    ((ConcreteCategory.isIso_iff_bijective (F.map (eY.hom ν))).1 inferInstance).1
  refine hinj ?_
  have h5 := congrArg (fun g => F.map g y) h4
  simp only [F.map_comp, ConcreteCategory.comp_apply] at h5
  exact h5.trans hy

/-- An exact graded functor sends an exact triangle to one whose cohomology is exact in the
middle. -/
theorem ker_le_range_map_of_isExactGraded {l' : ℕ} {ls' : Fin l' → I → ℕ}
    {Φ : Cat C Q D ls ⥤ Cat C Q D ls'} (hΦ : IsExactGraded C Q D Φ) {X Y Z : Cat C Q D ls}
    {u : X ⟶ Y} {v : Y ⟶ Z} {w : Z ⟶ (shiftAll C Q D ls 0 1).obj X}
    (h : IsExactTriangle C Q D u v w) (ν : Multiset I) (s : StendhalTriple ls' ν) (i j : ℤ) :
    LinearMap.ker ((cohomology C Q D ls' s i j).map (Φ.map v ν)).hom ≤
      LinearMap.range ((cohomology C Q D ls' s i j).map (Φ.map u ν)).hom := by
  obtain ⟨⟨e, he⟩, -⟩ := hΦ
  exact ker_le_range_of_isExactTriangle C Q D (he X Y Z u v w h) ν s i j

/-! ### Left derived functors -/

/-- A left derived functor is unique up to isomorphism. -/
theorem nonempty_iso_of_isLeftDerived {l' : ℕ} {ls' : Fin l' → I → ℕ} {ν' : Multiset I}
    (F : Mod C Q D ls ν ⥤ Mod C Q D ls' ν') [F.Additive] (hF : IsDegreeBounded C Q D F)
    {Φ Φ' : ScaledDerivedCategory C Q D ls ν ⥤ ScaledDerivedCategory C Q D ls' ν'}
    (h : IsLeftDerived F hF Φ) (h' : IsLeftDerived F hF Φ') : Nonempty (Φ ≅ Φ') := by
  obtain ⟨α, hα⟩ := h
  obtain ⟨α', hα'⟩ := h'
  exact ⟨Functor.leftDerivedUnique (LF := Φ) (LF' := Φ') (α := α) (α'₂ := α') (W := scaledQuasiIso C Q D ls ν)⟩

/-- The identity is the left derived functor of the identity, and every left derived functor of the
identity is isomorphic to it. -/
theorem isLeftDerived_id (hF : IsDegreeBounded C Q D (𝟭 (Mod C Q D ls ν))) :
    IsLeftDerived (𝟭 (Mod C Q D ls ν)) hF (𝟭 _) := by
  let τ : (scaledQuasiIso C Q D ls ν).Q ⋙ 𝟭 _ ≅
      termwise (𝟭 (Mod C Q D ls ν)) hF ⋙ (scaledQuasiIso C Q D ls ν).Q :=
    NatIso.ofComponents (fun K => (scaledQuasiIso C Q D ls ν).Q.mapIso
      (ObjectProperty.isoMk _ (HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _)
        fun _ _ _ => (Category.id_comp _).trans (Category.comp_id _).symm))) fun {K L} g => by
      show (scaledQuasiIso C Q D ls ν).Q.map g ≫ _ = _ ≫ (scaledQuasiIso C Q D ls ν).Q.map _
      rw [Functor.mapIso_hom, Functor.mapIso_hom, ← Functor.map_comp, ← Functor.map_comp]
      congr 1
  exact ⟨τ.hom, Functor.isLeftDerivedFunctor_of_inverts _ _ τ⟩

/-- Property. The universal property points towards the functor: a natural map `η : 𝟭 ⟶ F` on
complexes lifts uniquely to a natural map into the left derived functor, through which it
factors. -/
theorem existsUnique_lift_of_isLeftDerived (F : Mod C Q D ls ν ⥤ Mod C Q D ls ν) [F.Additive]
    (hF : IsDegreeBounded C Q D F)
    {Φ : ScaledDerivedCategory C Q D ls ν ⥤ ScaledDerivedCategory C Q D ls ν}
    (h : IsLeftDerived F hF Φ) (η : 𝟭 (Cplx C Q D ls ν) ⟶ termwise F hF) :
    ∃ α : (scaledQuasiIso C Q D ls ν).Q ⋙ Φ ⟶ termwise F hF ⋙ (scaledQuasiIso C Q D ls ν).Q,
      ∃! θ : 𝟭 (ScaledDerivedCategory C Q D ls ν) ⟶ Φ, ∀ K : Cplx C Q D ls ν,
        θ.app ((scaledQuasiIso C Q D ls ν).Q.obj K) ≫ α.app K =
          (scaledQuasiIso C Q D ls ν).Q.map (η.app K) := by
  obtain ⟨α, hα⟩ := h
  let W := scaledQuasiIso C Q D ls ν
  let β : W.Q ⋙ 𝟭 _ ⟶ termwise F hF ⋙ W.Q :=
    { app := fun K => W.Q.map (η.app K)
      naturality := fun K L f => by
        show W.Q.map f ≫ W.Q.map (η.app L) = W.Q.map (η.app K) ≫ W.Q.map ((termwise F hF).map f)
        rw [← W.Q.map_comp, ← W.Q.map_comp]
        exact congrArg W.Q.map (η.naturality f) }
  refine ⟨α, Φ.leftDerivedLift α W (𝟭 _) β, fun K => ?_, fun θ hθ => ?_⟩
  · exact Functor.leftDerived_fac_app Φ α W (𝟭 _) β K
  · refine Functor.leftDerived_ext (LF := Φ) (α := α) (W := W) _ _ _ ?_
    ext K
    exact (hθ K).trans (Functor.leftDerived_fac_app Φ α W (𝟭 _) β K).symm

/-- Example. The shift of the grading by `a` is exact and graded, and its left derived functor
moves the ground field from the internal degree `0` to `a`: it is not the identity. -/
theorem isExactGraded_gradingShift (a : ℤ) :
    IsExactGraded C Q D (gradingShiftAll C Q D ls a) ∧
      IsLeftDerived (gradingShift C Q D ls ν a) (isDegreeBounded_gradingShift C Q D ls ν a)
        (derivedGradingShift C Q D ls ν a) ∧
      ∀ (Φ : ScaledDerivedCategory C Q D ls (0 : Multiset I) ⥤
            ScaledDerivedCategory C Q D ls (0 : Multiset I)),
        IsLeftDerived (gradingShift C Q D ls 0 a) (isDegreeBounded_gradingShift C Q D ls 0 a) Φ →
        ∀ (s : StendhalTriple ls (0 : Multiset I)) (p i j : ℤ),
          IsZero ((cohomology C Q D ls s i j).obj (Φ.obj ((scaledQuasiIso C Q D ls 0).Q.obj
            (single C Q D (regularZero (form C D) (symmetrizer C D) Q ls) p)))) ↔
              i ≠ p ∨ j ≠ a := by
  refine ⟨isExactGraded_gradingShiftAll C Q D ls a,
    isLeftDerived_derivedGradingShift C Q D ls ν a, fun Φ hΦ s p i j => ?_⟩
  obtain ⟨e⟩ := nonempty_iso_of_isLeftDerived C Q D _ _ hΦ
    (isLeftDerived_derivedGradingShift C Q D ls 0 a)
  let M := regularZero (form C D) (symmetrizer C D) Q ls
  let e' : (derivedGradingShift C Q D ls 0 a).obj
      ((scaledQuasiIso C Q D ls 0).Q.obj (single C Q D M p)) ≅
      (scaledQuasiIso C Q D ls 0).Q.obj (single C Q D (fdShift M a) p) :=
    (scaledQuasiIso C Q D ls 0).Q.mapIso (ObjectProperty.isoMk _
      (HomologicalComplex.Hom.isoOfComponents (fun i => eqToIso (by
        show (gradingShift C Q D ls 0 a).obj (if i = p then M else fdZero k _) =
          if i = p then fdShift M a else fdZero k _
        by_cases h : i = p
        · rw [if_pos h, if_pos h]
          rfl
        · rw [if_neg h, if_neg h]
          rfl)) fun i j _ => by
        show _ ≫ (0 : _ ⟶ _) = (gradingShift C Q D ls 0 a).map (0 : _ ⟶ _) ≫ _
        exact comp_zero.trans (zero_comp.symm.trans
          (congrArg (· ≫ _) ((gradingShift C Q D ls 0 a).map_zero _ _).symm))))
  rw [((cohomology C Q D ls s i j).mapIso (e.app _ ≪≫ e')).isZero_iff,
    isZero_cohomology_single_iff, ← not_and_or, not_iff_not]
  refine and_congr_right fun _ => ?_
  have h : (∃ x ∈ M.obj.deg (j - a),
      TensorProductAlgebra.idem Q ls s • x = x ∧ x ≠ 0) ↔ j - a = 0 := by
    have h1 := (isZero_cohomology_single_iff C Q D _ s p p (j - a)).symm.trans
      (isZero_cohomology_unit_iff C Q D s p p (j - a))
    refine not_iff_not.1 ?_
    simpa [-not_exists, -not_and] using h1
  exact h.trans (by omega)

/-- Non-example. On the block without black strands the shift `[1]` is not a left derived functor
of the identity. -/
theorem not_isLeftDerived_id_shift
    (hF : IsDegreeBounded C Q D (𝟭 (Mod C Q D ls (0 : Multiset I)))) :
    ¬ IsLeftDerived (𝟭 (Mod C Q D ls (0 : Multiset I))) hF (shift C Q D ls 0 0 1) := by
  intro h
  obtain ⟨e⟩ := nonempty_iso_of_isLeftDerived C Q D _ hF (isLeftDerived_id C Q D hF) h
  obtain ⟨s⟩ : Nonempty (StendhalTriple ls (0 : Multiset I)) :=
    ⟨⟨⟨fun a => absurd a.isLt (by simp), rfl⟩,
      ⟨fun _ => 0, fun _ _ _ => le_rfl⟩⟩⟩
  have h1 := ((cohomology C Q D ls s 0 0).mapIso (e.app ((scaledQuasiIso C Q D ls 0).Q.obj
    (single C Q D (regularZero (form C D) (symmetrizer C D) Q ls) 0)))).isZero_iff
  simp only [Functor.id_obj] at h1
  rw [isZero_cohomology_unit_iff, isZero_cohomology_shift_iff] at h1
  simp at h1

/-! ### The blocks of `𝒱^λ` -/

section Blocks

/-- Property. For `D = 1` the degrees are those of the source, and the complexes of a block and
their quasi-isomorphisms are those of Definition 4.8, so `𝒱^λ` is the family of its `𝒱^λ_α`. -/
theorem scaledComplexes_one (ls : Fin l → I → ℕ) (ν : Multiset I) :
    form C 1 = C.pairing ∧
      scaledComplexes C Q 1 ls ν =
        TensorProductAlgebra.upperComplexes (form C 1) (symmetrizer C 1) Q ls ν := by
  refine ⟨funext fun i => funext fun j => by simp [form], funext fun K => propext ?_⟩
  simp [scaledComplexes, TensorProductAlgebra.upperComplexes]

/-- Property. Where the algebras vanish outside a set `t` of blocks, `𝒱^λ` is the product over
`t`: for a finite `t`, as in finite type, also their sum. -/
theorem isEquivalence_restrict_of_subsingleton (t : Set (Multiset I))
    (ht : ∀ ν ∉ t, Subsingleton (TensorProductAlgebra Q ls ν)) :
    (KhovanovStudies.WebsterBlocks.restrict C Q D ls t).IsEquivalence :=
  KhovanovStudies.WebsterBlocks.isEquivalence_restrict ht

/-- The objects of `𝒱^λ` that are zero in all blocks but one. -/
def concentrated (ls : Fin l → I → ℕ) (ν : Multiset I) : ObjectProperty (Cat C Q D ls) :=
  fun X => ∀ μ ≠ ν, IsZero (X μ)

/-- Property. The category of one weight is found again in `𝒱^λ`: the objects that are zero in all
other blocks form the derived category of its block. -/
theorem isEquivalence_eval_concentrated (ls : Fin l → I → ℕ) (ν : Multiset I) :
    ((concentrated C Q D ls ν).ι ⋙
      Pi.eval (fun ν => ScaledDerivedCategory C Q D ls ν) ν).IsEquivalence where
  faithful := ⟨fun {X Y f g} h => ObjectProperty.hom_ext _ (funext fun μ => by
    rcases eq_or_ne μ ν with rfl | hμ
    · exact h
    · exact (X.property μ hμ).eq_of_src _ _)⟩
  full := ⟨fun {X Y} f => by
    classical
    let g : X.obj ⟶ Y.obj := Function.update (fun μ => (toZero C Q D ls μ).app (X.obj μ) ≫
      (ofZero C Q D ls μ).app (Y.obj μ)) ν f
    have h : g ν = f := Function.update_self _ _ _
    exact ⟨ObjectProperty.homMk g, h⟩⟩
  essSurj := ⟨fun Y => by
    classical
    exact ⟨⟨Function.update (zeroObj C Q D ls) ν Y, fun μ hμ => by
      rw [Function.update_of_ne hμ]
      exact isZero_zeroObj C Q D ls μ⟩, ⟨eqToIso (Function.update_self _ _ _)⟩⟩⟩

/-- Property. `𝒱^λ` is the direct sum of its blocks, that is, all its objects have finitely many
nonzero components, exactly when finitely many blocks have a nonzero algebra, as in finite type. -/
theorem forall_finite_support_iff :
    (∀ X : Cat C Q D ls, {ν | ¬ IsZero (X ν)}.Finite) ↔
      {ν : Multiset I | Nontrivial (TensorProductAlgebra Q ls ν)}.Finite := by
  refine ⟨fun h => ?_, fun h X => h.subset fun ν hν => by_contra fun hT => hν ?_⟩
  · let M (ν : Multiset I) : Mod C Q D ls ν := ⟨regular _, isFiniteDimensional_regular_iff_finite.2
      (TensorProductAlgebra.finite_of_parameters (Fact.out : IsParameterPolynomials C Q) _ _)⟩
    refine (h fun ν => (scaledQuasiIso C Q D ls ν).Q.obj (single C Q D (M ν) 0)).subset
      fun ν (hν : Nontrivial _) h0 => ?_
    obtain ⟨s, hs⟩ := exists_idem_ne_zero Q (ls := ls) (ν := ν)
    have h1 := (isZero_cohomology_single_iff C Q D (fdZero k _ : Mod C Q D ls ν) s 0 0 0).2
      fun ⟨_, x, _, _, hx⟩ => hx (PUnit.ext x 0)
    refine (isZero_cohomology_single_iff C Q D (M ν) s 0 0 0).1 (h1.of_iso
      ((cohomology C Q D ls s 0 0).mapIso (h0.iso (isZero_of_subsingleton C Q D ls ν _
        fun i => ?_)))) ⟨rfl, TensorProductAlgebra.idem Q ls s, (Submodule.mem_map_of_mem
      (f := (TensorProductAlgebra.mk Q ls).toLinearMap)
      (StendhalAlgebra.idem_mem_grading Q ls (form C D) (symmetrizer C D) s)),
      TensorProductAlgebra.idem_mul_idem Q ls s, hs⟩
    show Subsingleton (if i = 0 then (fdZero k _ : Mod C Q D ls ν) else fdZero k _).obj
    rw [ite_self]
    exact ⟨fun _ _ => PUnit.ext _ _⟩
  · have := not_nontrivial_iff_subsingleton.1 hT
    exact KhovanovStudies.WebsterBlocks.isZero_of_subsingleton_algebra C Q D ls (X ν)

/-- Example. For `sl₂` and one red strand `ω` two blocks are not zero, those of the weights `ω`
and `-ω`, and `𝒱^ω` is the product of these two. -/
theorem cat_fundamental {k : Type} [Field k] (Q : Fin 1 → Fin 1 → MvPolynomial (Fin 2) k)
    [Fact (IsParameterPolynomials (CartanDatum.typeA 1) Q)] :
    {ν : Multiset (Fin 1) |
        Nontrivial (TensorProductAlgebra Q (fun _ _ => 1 : Fin 1 → Fin 1 → ℕ) ν)} =
          {0, {0}} ∧
      (KhovanovStudies.WebsterBlocks.restrict (CartanDatum.typeA 1) Q 2
        (fun _ _ => 1 : Fin 1 → Fin 1 → ℕ) {0, {0}}).IsEquivalence :=
  ⟨KhovanovStudies.WebsterBlocks.setOf_nontrivial_fundamental 0 _ rfl,
    KhovanovStudies.WebsterBlocks.isEquivalence_restrict_fundamental 2 0 _ rfl⟩

/-- Example. For `sl₂` and two red strands `ω` three blocks are not zero, those of the weights
`2ω`, `0` and `-2ω`, with algebras of dimensions `1`, `5` and `9`, and `𝒱^{(ω,ω)}` is the product of
these three. -/
theorem blocks_two_red_strands {k : Type} [Field k] (Q : Fin 1 → Fin 1 → MvPolynomial (Fin 2) k)
    [Fact (IsParameterPolynomials (CartanDatum.typeA 1) Q)] :
    let lam : Fin 2 → Fin 1 → ℕ := fun _ _ => 1
    Module.finrank k (TensorProductAlgebra Q lam (0 : Multiset (Fin 1))) = 1 ∧
      Module.finrank k (TensorProductAlgebra Q lam ({0} : Multiset (Fin 1))) = 5 ∧
      Module.finrank k (TensorProductAlgebra Q lam ({0, 0} : Multiset (Fin 1))) = 9 ∧
      {ν : Multiset (Fin 1) | Nontrivial (TensorProductAlgebra Q lam ν)} = {0, {0}, {0, 0}} ∧
      (KhovanovStudies.WebsterBlocks.restrict (CartanDatum.typeA 1) Q 2 lam
        {0, {0}, {0, 0}}).IsEquivalence := by
  intro lam
  obtain ⟨h0, h1, h2⟩ :=
    KhovanovStudies.WebsterBlocks.finrank_two_fundamental Q 0 (lam := lam) fun _ _ => rfl
  exact ⟨h0, h1, h2,
    KhovanovStudies.WebsterBlocks.setOf_nontrivial_two_fundamental Q 0 (lam := lam) fun _ _ => rfl,
    KhovanovStudies.WebsterBlocks.isEquivalence_restrict_two_fundamental Q 0 (lam := lam)
      (fun _ _ => rfl) (CartanDatum.typeA 1) 2⟩

end Blocks

/-! ### Quasi-isomorphisms are inverted -/

section Inverted

/-- A complex all of whose pieces `(e(s) -)_j` are exact is exact: they add up to it. -/
theorem exactAt_forget_of_isZero_cohomology (L : Cplx C Q D ls ν)
    (h : ∀ (s : StendhalTriple ls ν) (i j : ℤ),
      IsZero ((cohomology C Q D ls s i j).obj ((scaledQuasiIso C Q D ls ν).Q.obj L))) (i : ℤ) :
    (((TensorProductAlgebra.FMod.forget (form C D) (symmetrizer C D) Q ls
      ν).mapHomologicalComplex (ComplexShape.up ℤ)).obj L.obj).ExactAt i := by
  rw [HomologicalComplex.exactAt_iff' _ (i - 1) i (i + 1) (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff]
  intro x hx
  have : Module.Finite k (RestrictScalars k (TensorProductAlgebra Q ls ν) (L.obj.X i).obj) :=
    (L.obj.X i).property
  obtain ⟨S, hS⟩ := exists_degree_bound (L.obj.X i).obj
  have hp : ∀ (s : StendhalTriple ls ν) (j : ℤ),
      ∃ y : pieceSubspace C Q D ls s j (L.obj.X (i - 1)), (L.obj.d (i - 1) i).hom.1 (ofVector y.1) =
        TensorProductAlgebra.idem Q ls s •
          GradedModule.component (L.obj.X i).obj.isInternal j (ofVector x) := fun s j => by
    have hex : (((piece C Q D ls s j).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        L.obj).ExactAt i := (HomologicalComplex.exactAt_iff_isZero_homology _ i).2 (h s i j)
    rw [HomologicalComplex.exactAt_iff' _ (i - 1) i (i + 1) (by simp) (by simp),
      ShortComplex.moduleCat_exact_iff] at hex
    refine (hex (((pieceπ C Q D ls s j).app (L.obj.X i)).hom x) (Subtype.ext ?_)).imp
      fun y hy => congrArg Subtype.val hy
    show (L.obj.d i (i + 1)).hom.1 (TensorProductAlgebra.idem Q ls s •
      GradedModule.component (L.obj.X i).obj.isInternal j (ofVector x)) = 0
    rw [map_smul, GradedModuleCatB.map_component]
    show TensorProductAlgebra.idem Q ls s • GradedModule.component _ j _ = _
    rw [show (L.obj.d i (i + 1)).hom.1 (ofVector x) = 0 from hx, map_zero, smul_zero]
  choose y hy using hp
  suffices key : (L.obj.d (i - 1) i).hom.1 (∑ j ∈ S, ∑ s, ofVector (y s j).1) = ofVector x from
    ⟨_, key⟩
  rw [map_sum]
  refine (Finset.sum_congr rfl fun j _ => ?_).trans (hS x)
  rw [map_sum]
  refine (Finset.sum_congr rfl fun s _ => hy s j).trans ?_
  show ∑ s : StendhalTriple ls ν, TensorProductAlgebra.idem Q ls s •
    GradedModule.component (L.obj.X i).obj.isInternal j (ofVector x) = _
  rw [← Finset.sum_smul, TensorProductAlgebra.sum_idem, one_smul]

/-- Property. Quasi-isomorphisms are inverted, so the cohomology detects zero: an object of `𝒱^λ`
without cohomology in a block is zero there. -/
theorem isZero_of_isZero_cohomology (X : Cat C Q D ls) (ν : Multiset I)
    (h : ∀ (s : StendhalTriple ls ν) (i j : ℤ), IsZero ((cohomology C Q D ls s i j).obj (X ν))) :
    IsZero (X ν) := by
  obtain ⟨K, hK⟩ := (Localization.Construction.objEquiv (scaledQuasiIso C Q D ls ν)).surjective
    (X ν)
  rw [← hK] at h ⊢
  refine (isZero_zeroCplx C Q D ls ν).of_iso (Localization.Construction.wIso
    (0 : K ⟶ zeroCplx C Q D ls ν) ⟨fun n => ?_⟩)
  rw [quasiIsoAt_iff_exactAt']
  · exact exactAt_forget_of_isZero_cohomology C Q D K h n
  · exact ShortComplex.exact_of_isZero_X₂ _
      (ModuleCat.isZero_iff_subsingleton.2 (subsingleton_zeroCplx C Q D ls ν n))

/-- The cone of a morphism of complexes that is invertible in the derived category has no
cohomology. -/
theorem isZero_cohomology_cone {K L : Cplx C Q D ls ν} (f : K ⟶ L)
    (hf : IsIso ((scaledQuasiIso C Q D ls ν).Q.map f)) (s : StendhalTriple ls ν) (i j : ℤ) :
    IsZero ((cohomology C Q D ls s i j).obj
      ((scaledQuasiIso C Q D ls ν).Q.obj (cone C Q D f))) := by
  let P := (piece C Q D ls s j).mapHomologicalComplex (ComplexShape.up ℤ)
  have hP : QuasiIso (P.map f.hom) := ⟨fun n => (quasiIsoAt_iff_isIso_homologyMap _ n).2
    (inferInstance : IsIso ((cohomology C Q D ls s n j).map
      ((scaledQuasiIso C Q D ls ν).Q.map f)))⟩
  have h := (HomologicalComplex.exactAt_iff_isZero_homology _ i).1
    ((CochainComplex.quasiIso_iff_acyclic_mappingCone _).1 hP i)
  exact h.of_iso ((HomologicalComplex.homologyFunctor _ _ i).mapIso
    (CochainComplex.mappingCone.mapHomologicalComplexIso f.hom (piece C Q D ls s j)))

/-- Property. The third object of an exact triangle that starts with an isomorphism is zero. -/
theorem isZero_of_isExactTriangle {X Y Z : Cat C Q D ls} {u : X ⟶ Y} {v : Y ⟶ Z}
    {w : Z ⟶ (shiftAll C Q D ls 0 1).obj X} (h : IsExactTriangle C Q D u v w) (hu : IsIso u) :
    IsZero Z := by
  obtain ⟨K, L, f, eX, eY, eZ, h⟩ := h
  have hZ : ∀ ν, IsZero (Z ν) := fun ν => by
    have h0 : IsIso (u ν) :=
      ⟨inv u ν, congrFun (IsIso.hom_inv_id u) ν, congrFun (IsIso.inv_hom_id u) ν⟩
    have h1 : IsIso (eX.hom ν) := ⟨eX.inv ν, congrFun eX.hom_inv_id ν, congrFun eX.inv_hom_id ν⟩
    have h2 : IsIso (eY.hom ν) := ⟨eY.inv ν, congrFun eY.hom_inv_id ν, congrFun eY.inv_hom_id ν⟩
    have h3 : IsIso (eX.hom ν ≫ (scaledQuasiIso C Q D ls ν).Q.map (f ν)) := by
      rw [← (h ν).1]
      exact IsIso.comp_isIso
    refine isZero_of_isZero_cohomology C Q D Z ν fun s i j => ?_
    exact (isZero_cohomology_cone C Q D (f ν) (IsIso.of_isIso_comp_left (eX.hom ν) _) s i j).of_iso
      ((cohomology C Q D ls s i j).mapIso ((Pi.eval _ ν).mapIso eZ))
  exact ⟨fun Y => ⟨⟨⟨fun ν => (hZ ν).to_ (Y ν)⟩, fun _ => funext fun ν => (hZ ν).eq_of_src _ _⟩⟩,
    fun Y => ⟨⟨⟨fun ν => (hZ ν).from_ (Y ν)⟩, fun _ => funext fun ν => (hZ ν).eq_of_tgt _ _⟩⟩⟩

end Inverted

/-! ### The condition `C↑` -/

section Upper

/-- Property. In every block of an object of `𝒱^λ` the cohomology vanishes for `i ≥ N` and for
`D i + j ≤ M`, for some integers `M` and `N`. -/
theorem exists_bound_cohomology (X : Cat C Q D ls) (ν : Multiset I) :
    ∃ M N : ℤ, ∀ (s : StendhalTriple ls ν) (i j : ℤ), N ≤ i ∨ D * i + j ≤ M →
      IsZero ((cohomology C Q D ls s i j).obj (X ν)) :=
  KhovanovStudies.WebsterCatCUp.exists_cohomology_bound C Q D (X ν)

/-- Property. The complexes need not be bounded below: some object of `𝒱^λ` has cohomology at
`(i, -D i)` for every `i ≤ 0`. -/
theorem exists_unbounded_cohomology (s : StendhalTriple ls (0 : Multiset I)) :
    ∃ X : Cat C Q D ls, ∀ i ≤ (0 : ℤ),
      ¬ IsZero ((cohomology C Q D ls s i (-(D * i))).obj (X 0)) := by
  classical
  obtain ⟨Y, hY⟩ := KhovanovStudies.WebsterCatCUp.exists_cohomology_unbounded C Q D s
  refine ⟨Function.update
    (fun ν => (scaledQuasiIso C Q D ls ν).Q.obj (single C Q D (fdZero k _) 0)) 0 Y, ?_⟩
  rwa [Function.update_self]

/-- A term of a complex of `C↑` with zero differentials, placed alone in its degree, is a retract
of that complex. -/
theorem nonempty_retract_zeroDiff (X : ℤ → Mod C Q D ls ν)
    (hX : scaledComplexes C Q D ls ν (CochainComplex.zeroDiff X)) (p : ℤ) :
    Nonempty (Retract (single C Q D (X p) p)
      (⟨CochainComplex.zeroDiff X, hX⟩ : Cplx C Q D ls ν)) := by
  refine ⟨⟨ObjectProperty.homMk ⟨fun m => if h : m = p then
      eqToHom (show (if m = p then X p else fdZero k _) = X m by subst h; exact if_pos rfl)
      else 0, fun m m' _ => comp_zero.trans zero_comp.symm⟩,
    ObjectProperty.homMk ⟨fun m => if h : m = p then
      eqToHom (show X m = (if m = p then X p else fdZero k _) by subst h; exact (if_pos rfl).symm)
      else 0, fun m m' _ => comp_zero.trans zero_comp.symm⟩, ?_⟩⟩
  refine ObjectProperty.hom_ext _ (HomologicalComplex.hom_ext _ _ fun m => ?_)
  show dite _ _ _ ≫ dite _ _ _ = 𝟙 (if m = p then X p else fdZero k _)
  by_cases h : m = p
  · exact ((congrArg₂ (· ≫ ·) (dif_pos h) (dif_pos h)).trans (eqToHom_trans _ _)).trans
      (eqToHom_refl _ _)
  · have : Subsingleton (if m = p then X p else fdZero k _).obj.carrier := by
      rw [if_neg h]
      exact ⟨fun _ _ => PUnit.ext _ _⟩
    exact ObjectProperty.hom_ext _ (Subtype.ext (LinearMap.ext fun _ => Subsingleton.elim _ _))

/-- Example. One object of `𝒱^λ` has all the shifts `U(-D n)[n]`, `n ≥ 0`, of an object `U` as
retracts, and `U` is not isomorphic to `U(1)`: the ground field repeated at `(-n, D n)`. A bounded
complex has no such retracts. -/
theorem exists_retract_all_shifts :
    ∃ X U : Cat C Q D ls, ¬ Nonempty (U ≅ (shiftAll C Q D ls 1 0).obj U) ∧
      ∀ n : ℕ, Nonempty (Retract ((shiftAll C Q D ls (-(D * n : ℤ)) n).obj U) X) := by
  classical
  let G := regularZero (form C D) (symmetrizer C D) Q ls
  let T : ∀ ν : Multiset I, Cplx C Q D ls ν := fun ν =>
    if h : ν = 0 then h ▸ ⟨tower C Q D (ls := ls) D, (scaledComplexes_tower_iff C Q D D).2 le_rfl⟩
    else single C Q D (fdZero k _) 0
  refine ⟨fun ν => (scaledQuasiIso C Q D ls ν).Q.obj (T ν),
    fun ν => (scaledQuasiIso C Q D ls ν).Q.obj (unitFamily C Q D 0 ν), ?_, fun n => ?_⟩
  · rintro ⟨e⟩
    obtain ⟨s⟩ : Nonempty (StendhalTriple ls (0 : Multiset I)) :=
      ⟨⟨⟨fun a => absurd a.isLt (by simp), rfl⟩, ⟨fun _ => 0, fun _ _ _ => le_rfl⟩⟩⟩
    have e0 : (scaledQuasiIso C Q D ls 0).Q.obj (single C Q D G 0) ≅
        (shift C Q D ls 0 1 0).obj ((scaledQuasiIso C Q D ls 0).Q.obj (single C Q D G 0)) := by
      have h : unitFamily C Q D (ls := ls) 0 0 = single C Q D G 0 := dif_pos rfl
      rw [← h]
      exact (Pi.eval _ (0 : Multiset I)).mapIso e
    have h1 := ((cohomology C Q D ls s 0 0).mapIso e0).isZero_iff
    rw [isZero_cohomology_unit_iff, isZero_cohomology_shift_iff] at h1
    simp at h1
  · suffices h : ∀ ν : Multiset I, Nonempty (Retract ((shift C Q D ls ν (-(D * n : ℤ)) n).obj
        ((scaledQuasiIso C Q D ls ν).Q.obj (unitFamily C Q D 0 ν)))
        ((scaledQuasiIso C Q D ls ν).Q.obj (T ν))) from
      ⟨⟨fun ν => (h ν).some.i, fun ν => (h ν).some.r, funext fun ν => (h ν).some.retract⟩⟩
    intro ν
    rcases eq_or_ne ν 0 with rfl | hν
    · simp only [T, unitFamily, dif_pos]
      obtain ⟨e⟩ := nonempty_shift_single C Q D G 0 (-(D * n : ℤ)) n
      have hG : fdShift G (- -(D * n : ℤ)) =
          if (0 - n : ℤ) ≤ 0 then fdShift G (-(D * (0 - n : ℤ))) else fdZero k _ := by
        rw [if_pos (by omega), show - -(D * n : ℤ) = -(D * (0 - n : ℤ)) by ring]
      rw [hG] at e
      obtain ⟨r⟩ := nonempty_retract_zeroDiff C Q D
        (fun i : ℤ => if i ≤ 0 then fdShift G (-(D * i : ℤ)) else fdZero k _)
        ((scaledComplexes_tower_iff C Q D (ls := ls) D).2 le_rfl) (0 - n)
      exact ⟨(Retract.ofIso e).trans (r.map (scaledQuasiIso C Q D ls 0).Q)⟩
    · simp only [T, unitFamily, dif_neg hν]
      have hid : ∀ p : ℤ, 𝟙 (single C Q D (fdZero k _) p : Cplx C Q D ls ν) = 0 := fun p => by
        refine ObjectProperty.hom_ext _ (HomologicalComplex.hom_ext _ _ fun m => ?_)
        have : Subsingleton
            ((single C Q D (fdZero k _) p : Cplx C Q D ls ν).obj.X m).obj.carrier := by
          show Subsingleton (if m = p then fdZero k _ else fdZero k _).obj.carrier
          rw [ite_self]
          exact ⟨fun _ _ => PUnit.ext _ _⟩
        exact ObjectProperty.hom_ext _ (Subtype.ext (LinearMap.ext fun _ => Subsingleton.elim _ _))
      obtain ⟨e⟩ := nonempty_shift_single C Q D (fdZero k
        (TensorProductAlgebra.grading (form C D) (symmetrizer C D) Q ls ν)) 0 (-(D * n : ℤ)) n
      have hz : fdShift
          (fdZero k (TensorProductAlgebra.grading (form C D) (symmetrizer C D) Q ls ν))
          (- -(D * n : ℤ)) = fdZero k _ := rfl
      rw [hz] at e
      let z : (single C Q D (fdZero k _) (0 - n) : Cplx C Q D ls ν) ≅
          single C Q D (fdZero k _) 0 :=
        ⟨0, 0, comp_zero.trans (hid _).symm, comp_zero.trans (hid _).symm⟩
      exact ⟨Retract.ofIso (e ≪≫ (scaledQuasiIso C Q D ls ν).Q.mapIso z)⟩

/-- A shift `(a)[t]` moves the piece `(i, j)` of the cohomology to `(i - t, j - a)`. -/
theorem nonempty_cohomology_shift (s : StendhalTriple ls ν) (a t m i j : ℤ) (h : t + m = i)
    (L : Cplx C Q D ls ν) :
    Nonempty ((cohomology C Q D ls s m j).obj ((shift C Q D ls ν a t).obj
        ((scaledQuasiIso C Q D ls ν).Q.obj L)) ≅
      (cohomology C Q D ls s i (j - -a)).obj ((scaledQuasiIso C Q D ls ν).Q.obj L)) :=
  ⟨(HomologicalComplex.homologyFunctor _ (ComplexShape.up ℤ) m).mapIso
      ((((piece C Q D ls s (j - -a)).mapHomologicalComplex
        (ComplexShape.up ℤ)).commShiftIso t).app L.obj) ≪≫
    ((HomologicalComplex.homologyFunctor (ModuleCat.{max u v} k) (ComplexShape.up ℤ) 0).shiftIso
      t m i h).app (((piece C Q D ls s (j - -a)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj L.obj)⟩

/-- Property. For `c < D` an object whose shifts `U(-c n)[n]`, `n ≥ 0`, are all retracts of one
object is isomorphic to its shift `U(1)`: it is zero, as a complex of `C↑` vanishes at
`(i - n, j + c n)` for large `n`. For `c = D` this fails. -/
theorem nonempty_iso_of_retract_all_shifts {c : ℤ} (hc : c < D) (X U : Cat C Q D ls)
    (h : ∀ n : ℕ, Nonempty (Retract ((shiftAll C Q D ls (-(c * n)) n).obj U) X)) :
    Nonempty (U ≅ (shiftAll C Q D ls 1 0).obj U) := by
  refine ⟨Pi.isoMk fun ν => (?_ : Nonempty _).some⟩
  let W := scaledQuasiIso C Q D ls ν
  obtain ⟨L, hL⟩ := (Localization.Construction.objEquiv W).surjective (U ν)
  obtain ⟨M, N, hb⟩ := KhovanovStudies.WebsterCatCUp.exists_cohomology_bound C Q D (X ν)
  have hz : ∀ (s : StendhalTriple ls ν) (i j : ℤ),
      IsZero ((cohomology C Q D ls s i j).obj (W.Q.obj L)) := fun s i j => by
    obtain ⟨n, hn⟩ : ∃ n : ℕ, D * i + j - M ≤ n := ⟨_, Int.self_le_toNat _⟩
    obtain ⟨r⟩ := h n
    have r' : Retract ((shift C Q D ls ν (-(c * n)) n).obj (W.Q.obj L)) (X ν) := by
      rw [show W.Q.obj L = U ν from hL]
      exact r.map (Pi.eval _ ν)
    have hX : IsZero ((cohomology C Q D ls s (i - n) (j + c * n)).obj (X ν)) :=
      hb s _ _ (Or.inr (by nlinarith))
    obtain ⟨e⟩ := nonempty_cohomology_shift C Q D s (-(c * n)) n (i - n) i (j + c * n)
      (by omega) L
    rw [neg_neg, add_sub_cancel_right] at e
    refine IsZero.of_iso ?_ e.symm
    rw [IsZero.iff_id_eq_zero]
    have r'' := r'.map (cohomology C Q D ls s (i - n) (j + c * n))
    exact r''.retract.symm.trans ((congrArg (r''.i ≫ ·) (hX.eq_of_src r''.r 0)).trans comp_zero)
  show Nonempty (U ν ≅ (shift C Q D ls ν 1 0).obj (U ν))
  rw [← hL]
  refine ⟨Localization.Construction.wIso (ObjectProperty.homMk 0) ⟨fun n => ?_⟩⟩
  rw [quasiIsoAt_iff_exactAt']
  · exact exactAt_forget_of_isZero_cohomology C Q D L hz n
  · refine exactAt_forget_of_isZero_cohomology C Q D ((shiftComplex C Q D ls ν 1 0).obj L)
      (fun s m j => ?_) n
    obtain ⟨e⟩ := nonempty_cohomology_shift C Q D s 1 0 m m j (zero_add m) L
    exact (hz s m (j - -1)).of_iso e

end Upper

open Pretriangulated in
/-- Without the gradings each block of an exact triangle is a distinguished triangle in Mathlib's
derived category of modules over the algebra of the block. -/
theorem distinguished_of_isExactTriangle
    [HasDerivedCategory.{w} (ModuleCat.{max u v} (TensorProductAlgebra Q ls ν))]
    {X Y Z : Cat C Q D ls} {f : X ⟶ Y} {g : Y ⟶ Z} {h : Z ⟶ (shiftAll C Q D ls 0 1).obj X}
    (H : IsExactTriangle C Q D f g h) :
    Triangle.mk ((FurtherNotions.blockToDerived C Q D ls ν).map (f ν))
      ((FurtherNotions.blockToDerived C Q D ls ν).map (g ν))
      ((FurtherNotions.blockToDerived C Q D ls ν).map (h ν) ≫
        (FurtherNotions.blockToDerivedShift C Q D ls ν).hom.app (X ν)) ∈
      distTriang (DerivedCategory (ModuleCat.{max u v} (TensorProductAlgebra Q ls ν))) :=
  FurtherNotions.distinguished_of_isExactTriangle ν H

/-- Value. On a complex of projectives a left derived functor is the termwise functor, where the
block has resolutions in `C↑`. -/
theorem nonempty_iso_termwise_of_isProjectiveCplx {l' : ℕ} {ls' : Fin l' → I → ℕ} {ν' : Multiset I}
    (hres : FloerLinks.Webster.HasUpperResolutions C Q D ls ν)
    (F : Mod C Q D ls ν ⥤ Mod C Q D ls' ν') [F.Additive] (hF : IsDegreeBounded C Q D F)
    {Φ : ScaledDerivedCategory C Q D ls ν ⥤ ScaledDerivedCategory C Q D ls' ν'}
    (h : IsLeftDerived F hF Φ) {R : Cplx C Q D ls ν}
    (hR : FloerLinks.Webster.IsProjectiveCplx R) :
    Nonempty (Φ.obj ((scaledQuasiIso C Q D ls ν).Q.obj R) ≅
      (scaledQuasiIso C Q D ls' ν').Q.obj ((termwise F hF).obj R)) :=
  ShortProofs.Webster.nonempty_iso_of_isLeftDerived hres h hR

/-! ### A functor that is not exact -/

section Tor

open KhovanovStudies.WebsterDerived
open TensorProductAlgebra (trivialOne)

variable {I : Type u} (C : CartanDatum I) {k : Type u} [Field k]
  (Q : I → I → MvPolynomial (Fin 2) k) (D : ℕ) [NeZero D] [Fact (IsParameterPolynomials C Q)]
  (lam : Fin 1 → I → ℕ) (i : I) (hlam : lam 0 i = 2)

/-- Value. Over `k[y]/(y²)` every left derived functor of `M ↦ M ⊗ k` has at `k` the groups
`Tor_p(k, k)`: they are not zero in the bidegree `(-p, 2 d_i p)` for each `p ≥ 0` and there is
nothing in positive homological degree. Applied term by term the functor gives degree `0` only,
and a right derived functor would live in degrees `≥ 0`. -/
theorem cohomology_leftDerived_trivialTensor
    {Φ : ScaledDerivedCategory C Q D lam ({i} : Multiset I) ⥤
      ScaledDerivedCategory C Q D lam ({i} : Multiset I)}
    (hΦ : IsLeftDerived (tensorWith (trivialBimodule C Q D lam i hlam))
      (isDegreeBounded_tensorWith C Q D _) Φ) :
    let M := (scaledQuasiIso C Q D lam _).Q.obj
      (single C Q D (trivialOne (form C D) (symmetrizer C D) Q lam i hlam) 0)
    (∀ p : ℕ, ¬ IsZero ((cohomology C Q D lam (StendhalTriple.oneRight lam i) (-(p : ℤ))
        (2 * symmetrizer C D i * p)).obj (Φ.obj M))) ∧
      (∀ (n : ℤ), 0 < n → ∀ s j, IsZero ((cohomology C Q D lam s n j).obj (Φ.obj M))) ∧
      ∀ (n : ℤ), n ≠ 0 → ∀ s j, IsZero ((cohomology C Q D lam s n j).obj
        ((scaledQuasiIso C Q D lam _).Q.obj ((termwiseTensor C Q D lam i hlam).obj
          (single C Q D (trivialOne (form C D) (symmetrizer C D) Q lam i hlam) 0)))) := by
  intro M
  have hK : IsDerivedTensor (trivialBimodule C Q D lam i hlam) Φ := ⟨inferInstance, hΦ⟩
  let h := scaledComplexes_single C Q D (trivialOne (form C D) (symmetrizer C D) Q lam i hlam) 0
  refine ⟨fun p => ?_, fun n hn s j => ?_,
    fun n hn s j => isZero_cohomology_termwiseTensor C Q D lam i hlam h hn s j⟩
  · have hp := not_isZero_cohomology_derivedTensor C Q D lam i hlam hK h
      (show -(p : ℤ) ≤ 0 by omega)
    rwa [show -(dotDegree C D i * -(p : ℤ)) = 2 * symmetrizer C D i * p by
      rw [dotDegree]; ring] at hp
  · obtain ⟨e⟩ := nonempty_iso_of_isProjectiveCplx (hasUpperResolutions_dual C Q D lam i hlam) hK
      (isProjectiveCplx_periodic C Q D lam i hlam)
    let q := Localization.Construction.wIso _ (scaledQuasiIso_augmentation C Q D lam i hlam h)
    refine IsZero.of_iso ?_ ((cohomology C Q D lam s n j).mapIso ((Φ.mapIso q).symm ≪≫ e))
    rw [isZero_cohomology_iff_of_d_eq_zero C D Q _ (termwiseTensor_periodic_d C Q D lam i hlam)]
    refine (piece C Q D lam s j).map_isZero ((tensorWith _).map_isZero ?_)
    rw [IsZero.iff_id_eq_zero]
    exact ObjectProperty.hom_ext _ (GradedModuleCatB.hom_ext_apply fun x =>
      @Subsingleton.elim _ (periodicTerm_subsingleton C Q D lam i hn) _ _)

include hlam in
/-- Example. Over `k[y]/(y²)` some additive functor has a left derived functor, and composed with
the localisation this is not the termwise functor. -/
theorem exists_isLeftDerived_ne_termwise :
    ∃ (F : Mod C Q D lam ({i} : Multiset I) ⥤ Mod C Q D lam ({i} : Multiset I)) (_ : F.Additive)
      (hF : IsDegreeBounded C Q D F)
      (Φ : ScaledDerivedCategory C Q D lam ({i} : Multiset I) ⥤
        ScaledDerivedCategory C Q D lam ({i} : Multiset I)),
      IsLeftDerived F hF Φ ∧ IsEmpty ((scaledQuasiIso C Q D lam ({i} : Multiset I)).Q ⋙ Φ ≅
        termwise F hF ⋙ (scaledQuasiIso C Q D lam ({i} : Multiset I)).Q) := by
  obtain ⟨Φ, hfin, hΦ⟩ := exists_isDerivedTensor_trivial C Q D lam i hlam
  refine ⟨_, inferInstance, _, Φ, hΦ, ⟨fun τ => ?_⟩⟩
  obtain ⟨h₁, -, h₃⟩ := cohomology_leftDerived_trivialTensor C Q D lam i hlam hΦ
  refine h₁ 1 (IsZero.of_iso (h₃ (-((1 : ℕ) : ℤ)) (by norm_num)
    (StendhalTriple.oneRight lam i) (2 * symmetrizer C D i * ((1 : ℕ) : ℤ))) ?_)
  exact (cohomology C Q D lam _ _ _).mapIso
    (τ.app (single C Q D (trivialOne (form C D) (symmetrizer C D) Q lam i hlam) 0))

end Tor

end FoamCat.WebsterDerivedSanity
