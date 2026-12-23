import Canon.KLR.IndecomposableProjective
import Canon.KLR.GrothendieckRing.Sanity
import Canon.KTheory.GradedK0.Sanity
import Canon.Lemmas.KLR.IndecomposableProjective
import Canon.Lemmas.KLR.K0.Adjoint
import Canon.Lemmas.KLR.Positivity.OrientedParameters

/-!
# Tests for the Grothendieck algebra and the indecomposable projective modules of `R(ν)`

* `KLRAlgebra.grothendieckAlgebra`: the identity map is an isomorphism of algebras with the
  ring `⨁ ν, K₀(R(ν))` of the ring structure `K0.gring`; the product of two summands is
  `[Ind]`, and `[P_i{a}] [P_j{b}] = [P_{ij}{a + b}]` for sequences `i`, `j`; the unit is
  `[R(0)]`, the scalar `r` acts on each summand by `r` and the structure map sends `r` to
  `r [R(0)]`; the empty product of divided powers is the unit; the algebra is not zero and `q`
  does not act as the identity; for a graph, `[P_i] [P_i] = (q + q⁻¹) [P_{i^(2)}]`, the classes
  `[P_i]`, `[P_j]` of two different vertices commute when the vertices are not joined by an
  edge and do not commute when they are, and `[Res] [P_i] = [P_i] ⊗ 1 + 1 ⊗ [P_i]`; the order
  of the product: `[P_s{a}] [P_t{b}] = [P_{st}{a + b}]` for the named classes of the modules of
  two sequences, the sequence of the left factor first, so `[P_i] [P_j] = [P_{ij}]` for two
  vertices of a graph, which is not `[P_{ji}]` when they are joined by an edge; for every graph
  the pairing `( , )` exists, with `(1, 1) = 1`, `([P_i], [P_i]) = 1 / (1 - q ^ 2)` and
  `([P_i], [P_j]) = 0`, and the restriction maps of which `[Res]` is the sum exist on the
  summands of `[P_i]` and of `[P_i] [P_i]`; for every symmetric form with `i · i = 2` and every
  matrix `Q` with `Q i j ≠ 0`, `Q j i (u, v) = Q i j (v, u)` off the diagonal, in particular for
  every graph, `[Res]` makes the algebra a twisted bialgebra, the pairing is symmetric and
  adjoint to the product, and the bar involution is a ring involution.
* `KLRAlgebra.IndecomposableProjective`: over `R(i) = k[x]`, with `x` of degree `i · i`, every
  shift `R(i){s}` is an example; the zero module, `R(i) ⊕ R(i)` and the nilHecke ring `R(2i)`
  are finitely generated projective and not indecomposable; in a decomposition of the module
  of an example one factor is zero; a graded module is the module of an indecomposable
  projective exactly when it is finitely generated projective, not zero, and not a product of
  two nonzero graded modules, and `R(ν)` is one exactly when it is not zero and has no
  idempotents of degree `0` other than `0` and `1`; over a field the indecomposable
  projectives over `R(0) = k` are the shifts of `k`.
* `KLRAlgebra.IndecomposableProjective.k0`: the class lies in the summand of `ν`; isomorphic
  modules have the same class; the class of `P{s}` is `q ^ s [P]`; the class of `R(0)` is `1`,
  the class of `R(i)` is `[P_i]` and the class of `R(i){s}` is `q ^ s [R(i)]`, and different
  shifts have different classes; over a field the class of an indecomposable projective over
  `R(0)` is `q ^ s` for exactly one `s`; for a graph, `([P_i], [P_i]) = 1 / (1 - q ^ 2)` and
  `([P_i], [P_j]) = 0` for the classes of the modules `P_i`, `P_j` of two different vertices.
* `KLRAlgebra.IndecomposableProjective.IsSelfDualShift`: it is self-duality of the shifted
  module, and for the shift `0` of the module; `P{s}` is self-dual exactly when the dual of `P`
  is `P{2s}`; the shifts of `P{a}` are the shifts of `P` moved by `a`; `R(0)` is self-dual
  without shift and only so, and `R(i){s}{t}` is self-dual exactly when `s + t = 0`, so
  exactly one shift of `R(i){s}` is self-dual; the class of a self-dual shift is fixed by the
  bar involution; over a field every indecomposable projective over `R(0)` has exactly one
  self-dual shift, the one with class `1`.
-/

namespace KLRAlgebra.IndecomposableProjectiveSanity

universe u v

open scoped DirectSum

open LaurentPolynomial

section Algebra

variable {I : Type u} {k : Type v} [CommRing k] (c : I → I → ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsHomogeneous c Q)] [DecidableEq I]

/-- Link. The Grothendieck algebra is the ring `⨁ ν, K₀(R(ν))` with the ring structure
`K0.gring` and the action of `ℤ[q, q⁻¹]` on the summands: the identity map is an isomorphism
of algebras over `ℤ[q, q⁻¹]`. -/
noncomputable def toDirectSum : grothendieckAlgebra c Q ≃ₐ[ℤ[T;T⁻¹]] ⨁ ν, K₀ c Q ν :=
  AlgEquiv.refl

/-- Link. The isomorphism with `⨁ ν, K₀(R(ν))` sends a class in the summand of `ν` to the same
class. -/
theorem toDirectSum_of {ν : Multiset I} (x : K₀ c Q ν) :
    toDirectSum c Q (DirectSum.of (K₀ c Q) ν x) = DirectSum.of (K₀ c Q) ν x :=
  rfl

/-- The inclusion of the summand `K₀(R(ν))` into the Grothendieck algebra. Products and scalar
multiples of its values are those of the algebra. -/
noncomputable def summand (ν : Multiset I) (x : K₀ c Q ν) : grothendieckAlgebra c Q :=
  DirectSum.of (K₀ c Q) ν x

/-- Value. The product of the classes `x ∈ K₀(R(ν))` and `y ∈ K₀(R(ν'))` in the Grothendieck
algebra is the class `[Ind] (x ⊗ y)` in `K₀(R(ν + ν'))`. -/
theorem of_mul_of {ν ν' : Multiset I} (x : K₀ c Q ν) (y : K₀ c Q ν') :
    summand c Q ν x * summand c Q ν' y = summand c Q (ν + ν') (K0.ind c Q ν ν' x y) :=
  GrothendieckRingSanity.of_mul_of c Q x y

open KTheory.GradedK0 IdemModule in
/-- Value. `[P_i{a}] [P_j{b}] = [P_{ij}{a + b}]` in the Grothendieck algebra, for sequences `i`
and `j`, where `P_i = R(ν) 1_i`: the product puts the sequence of the left factor first. -/
theorem idem_mul_idem {ν ν' : Multiset I} (s : Seq ν) (s' : Seq ν') (a b : ℤ) :
    summand c Q ν
          (ofMatrix (fun _ : Unit => a) (Matrix.of fun _ _ : Unit => idem Q s)
            (single_mul_single (KLRAlgebra.idem_mul_idem Q s))
            (IsHomog.single (idem_mem_grading c Q ν s) a)) *
        summand c Q ν'
          (ofMatrix (fun _ : Unit => b) (Matrix.of fun _ _ : Unit => idem Q s')
            (single_mul_single (KLRAlgebra.idem_mul_idem Q s'))
            (IsHomog.single (idem_mem_grading c Q ν' s') b)) =
      summand c Q (ν + ν')
        (ofMatrix (fun _ : Unit => a + b) (Matrix.of fun _ _ : Unit => idem Q (s.append s'))
          (single_mul_single (KLRAlgebra.idem_mul_idem Q (s.append s')))
          (IsHomog.single (idem_mem_grading c Q (ν + ν') (s.append s')) (a + b))) :=
  GrothendieckRingSanity.idem_mul_idem c Q s s' a b

/-- Value. The unit of the Grothendieck algebra is the class of `R(0)`. -/
theorem one_eq : (1 : grothendieckAlgebra c Q) = DirectSum.of (K₀ c Q) 0 (K0.one c Q) :=
  rfl

/-- Value. The structure map sends `r ∈ ℤ[q, q⁻¹]` to `r [R(0)]`. -/
theorem algebraMap_eq (r : ℤ[T;T⁻¹]) :
    algebraMap ℤ[T;T⁻¹] (grothendieckAlgebra c Q) r = DirectSum.of (K₀ c Q) 0 (r • K0.one c Q) :=
  rfl

/-- Value. A scalar `r ∈ ℤ[q, q⁻¹]` acts on the summand `K₀(R(ν))` by its action on
`K₀(R(ν))`, in which `q` shifts the grading of a module up by one. -/
theorem smul_of (r : ℤ[T;T⁻¹]) {ν : Multiset I} (x : K₀ c Q ν) :
    r • summand c Q ν x = summand c Q ν (r • x) :=
  ((DirectSum.lof ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) ν).map_smul r x).symm

/-- Value. The empty product of divided powers is the unit. -/
theorem divClass_nil [Fact (∀ i j, c i j = c j i)] [Fact (∀ i, c i i = 2)] :
    (K0.divClass c Q ([] : List (I × ℕ)) : grothendieckAlgebra c Q) = 1 :=
  GrothendieckRingSanity.divClass_nil c Q

/-- Example. The Grothendieck algebra is not the zero ring. -/
theorem one_ne_zero [Nontrivial k] : (1 : grothendieckAlgebra c Q) ≠ 0 :=
  GrothendieckRingSanity.one_ne_zero c Q

/-- Non-example. The scalar `q` does not act as the identity on the Grothendieck algebra. -/
theorem T_smul_one_ne_one [Nontrivial k] :
    (T 1 : ℤ[T;T⁻¹]) • (1 : grothendieckAlgebra c Q) ≠ 1 := by
  rw [Algebra.smul_def, mul_one]
  exact GrothendieckRingSanity.algebraMap_T_ne_one c Q

end Algebra

section Modules

open CategoryTheory CategoryTheory.Limits GradedModuleCatB KTheory

variable {I : Type u} {k : Type v} [CommRing k] (c : I → I → ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsHomogeneous c Q)]

/-- Example. For a vertex `i` and an integer `s`, the shift `R(i){s}` of the algebra
`R(i) = k[x]` over a domain `k`, a free graded module of rank one with generator in degree
`s`, is an indecomposable finitely generated graded projective module. -/
noncomputable def shiftedRegular [IsDomain k] (i : I) (s : ℤ) : IndecomposableProjective c Q where
  ν := {i}
  module := (regular (grading c Q ({i} : Multiset I))).shift s
  isFGProjective := (isFGProjective_shift_iff s _).2 isFGProjective_regular
  indecomposable := indecomposable_regular_singleton_shift c Q i s

/-- Property. The module of an indecomposable projective is not zero. -/
theorem not_isZero_module (P : IndecomposableProjective c Q) : ¬ IsZero P.module :=
  P.indecomposable.1

/-- Property. In every decomposition of the module of an indecomposable projective as a
product of two graded modules, one of the factors is zero. -/
theorem isZero_or_isZero_of_iso (P : IndecomposableProjective c Q)
    {Y Z : GradedModuleCatB (grading c Q P.ν)} (e : P.module ≅ Y.prod Z) :
    IsZero Y ∨ IsZero Z :=
  P.indecomposable.2 Y Z (e ≪≫ (biprodIsoProd Y Z).symm)

/-- Non-example. The zero module over `R(ν)` is finitely generated projective and not
indecomposable. -/
theorem isFGProjective_and_not_indecomposable_zero (ν : Multiset I) :
    isFGProjective (grading c Q ν) (zeroObj (grading c Q ν)) ∧
      ¬ Indecomposable (zeroObj (grading c Q ν)) :=
  ⟨isFGProjective_zeroObj, not_indecomposable_zeroObj⟩

/-- Non-example. Over a nonzero ring `k`, the module `R(i) ⊕ R(i)` is finitely generated
projective and not indecomposable. -/
theorem isFGProjective_and_not_indecomposable_prod [Nontrivial k] (i : I) :
    isFGProjective (grading c Q ({i} : Multiset I))
        ((regular (grading c Q ({i} : Multiset I))).prod (regular (grading c Q {i}))) ∧
      ¬ Indecomposable
        ((regular (grading c Q ({i} : Multiset I))).prod (regular (grading c Q {i}))) :=
  haveI := nontrivial_singleton Q i
  ⟨isFGProjective_prod isFGProjective_regular isFGProjective_regular,
    not_indecomposable_prod not_isZero_regular not_isZero_regular⟩

/-- Value. The class of `R(i){s}` is `q ^ s [R(i)]`, in the summand of `i`. -/
theorem k0_shiftedRegular [DecidableEq I] [IsDomain k] (i : I) (s : ℤ) :
    (shiftedRegular c Q i s).k0 = DirectSum.of (K₀ c Q) {i}
      ((T s : ℤ[T;T⁻¹]) • GradedK0.of (regular (grading c Q ({i} : Multiset I)))
        isFGProjective_regular) :=
  congrArg (DirectSum.of (K₀ c Q) {i})
    (GradedK0.Sanity.T_smul_of_eq_of_shift s isFGProjective_regular
      ((isFGProjective_shift_iff s _).2 isFGProjective_regular)).symm

/-- Value. The classes of `R(i){s}` and `R(i){t}` in `K₀(R)` are equal only for `s = t`. -/
theorem k0_shiftedRegular_eq_iff [DecidableEq I] [IsDomain k] (i : I) (s t : ℤ) :
    (shiftedRegular c Q i s).k0 = (shiftedRegular c Q i t).k0 ↔ s = t := by
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  rw [k0_shiftedRegular, k0_shiftedRegular] at h
  exact (GradedK0.Sanity.T_smul_of_regular_eq_iff
    (Polynomial.constantCoeff.comp (toPolynomial Q i).toRingHom)
    (fun m a hm ha => coeff_zero_toPolynomial_of_mem_grading c Q i hm ha) s t).1
    (DirectSum.of_injective (β := K₀ c Q) ({i} : Multiset I) h)

variable [Fact (∀ i j, c i j = c j i)]

/-- Value. The shift by `0` of an indecomposable projective is self-dual exactly when the
module itself is self-dual. -/
theorem isSelfDualShift_zero_iff (P : IndecomposableProjective c Q) :
    P.IsSelfDualShift 0 ↔ IsSelfDual c Q P.ν P.module :=
  ⟨fun h => IsSelfDual.of_iso c Q P.ν h (shiftZeroIso P.module),
    fun h => IsSelfDual.of_iso c Q P.ν h (shiftZeroIso P.module).symm⟩

/-- Value. Over `R(i) = k[x]` with `i · i ≥ 0`, the shift `R(i){s}{t}` is self-dual exactly
when `s + t = 0`. -/
theorem shiftedRegular_isSelfDualShift_iff [IsDomain k] (i : I) (hi : 0 ≤ c i i) (s t : ℤ) :
    (shiftedRegular c Q i s).IsSelfDualShift t ↔ s + t = 0 := by
  rw [← isSelfDual_regular_shift_iff c Q i hi (s + t)]
  exact ⟨fun h => IsSelfDual.of_iso c Q {i} h
      (shiftAddIso (regular (grading c Q ({i} : Multiset I))) s t).symm,
    fun h => IsSelfDual.of_iso c Q {i} h
      (shiftAddIso (regular (grading c Q ({i} : Multiset I))) s t)⟩

/-- Value. Exactly one grading shift of `R(i){s}` is self-dual, the shift by `-s`. -/
theorem existsUnique_isSelfDualShift_shiftedRegular [IsDomain k] (i : I) (hi : 0 ≤ c i i)
    (s : ℤ) : ∃! t : ℤ, (shiftedRegular c Q i s).IsSelfDualShift t :=
  ⟨-s, (shiftedRegular_isSelfDualShift_iff c Q i hi s (-s)).2 (add_neg_cancel s), fun t ht =>
    eq_neg_of_add_eq_zero_right ((shiftedRegular_isSelfDualShift_iff c Q i hi s t).1 ht)⟩

/-- Non-example. The module `R(i){1}` is an indecomposable projective that is not
self-dual. -/
theorem not_isSelfDualShift_shiftedRegular_one [IsDomain k] (i : I) (hi : 0 ≤ c i i) :
    ¬ (shiftedRegular c Q i 1).IsSelfDualShift 0 := fun h =>
  absurd ((shiftedRegular_isSelfDualShift_iff c Q i hi 1 0).1 h) (by norm_num)

/-- Property. The bar involution of `K₀(R)` fixes the class of an indecomposable projective
that is self-dual. -/
theorem bar_k0_of_isSelfDualShift_zero [DecidableEq I] (P : IndecomposableProjective c Q)
    (h : P.IsSelfDualShift 0) : K0.bar c Q P.k0 = P.k0 :=
  IsSelfDual.bar_of c Q P.ν ((isSelfDualShift_zero_iff c Q P).1 h) P.isFGProjective

end Modules

section Structure

open CategoryTheory GradedModuleCatB

variable {I : Type u} {k : Type v} [CommRing k] (c : I → I → ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsHomogeneous c Q)]

/-- Unfolding. The module of an indecomposable projective over `R(ν)` is finitely generated and
projective as a module over the ring `R(ν)`. -/
theorem finite_projective (P : IndecomposableProjective c Q) :
    Module.Finite (KLRAlgebra Q P.ν) P.module ∧ Module.Projective (KLRAlgebra Q P.ν) P.module :=
  P.isFGProjective

/-- Characterisation. A graded module `M` over `R(ν)` is, up to isomorphism, the module of an
indecomposable projective exactly when it is finitely generated and projective over `R(ν)`, it
is not zero, and in every decomposition of `M` as a product of two graded modules one factor is
zero. -/
theorem exists_iff (ν : Multiset I) (M : GradedModuleCatB (grading c Q ν)) :
    (∃ P : IndecomposableProjective c Q, ∃ h : P.ν = ν, Nonempty (P.module ≅ h ▸ M)) ↔
      Module.Finite (KLRAlgebra Q ν) M ∧ Module.Projective (KLRAlgebra Q ν) M ∧
        (∃ x : M, x ≠ 0) ∧ ∀ Y Z : GradedModuleCatB (grading c Q ν), Nonempty (M ≅ Y.prod Z) →
          (∀ y : Y, y = 0) ∨ ∀ z : Z, z = 0 := by
  constructor
  · rintro ⟨⟨ν', M', hM', hind'⟩, h, ⟨e⟩⟩
    dsimp only at h
    subst h
    have hM := isFGProjective_of_iso e hM'
    have hind := (indecomposable_iff_prod M).1 (hind'.of_iso e)
    refine ⟨hM.1, hM.2, ?_, fun Y Z hYZ => (hind.2 Y Z hYZ).imp
      (isZero_iff_forall_eq_zero _).1 (isZero_iff_forall_eq_zero _).1⟩
    by_contra h
    exact hind.1 ((isZero_iff_forall_eq_zero _).2 fun x => by_contra fun hx => h ⟨x, hx⟩)
  · rintro ⟨h1, h2, ⟨x, hx⟩, h3⟩
    have hind : Indecomposable M := (indecomposable_iff_prod M).2
      ⟨fun hz => hx ((isZero_iff_forall_eq_zero _).1 hz x), fun Y Z hYZ => (h3 Y Z hYZ).imp
        (isZero_iff_forall_eq_zero _).2 (isZero_iff_forall_eq_zero _).2⟩
    exact ⟨⟨ν, M, ⟨h1, h2⟩, hind⟩, rfl, ⟨Iso.refl M⟩⟩

/-- Characterisation. The algebra `R(ν)` is, up to isomorphism, the module of an indecomposable
projective exactly when it is not zero and its idempotents of degree `0` are `0` and `1`. -/
theorem exists_regular_iff (ν : Multiset I) :
    (∃ P : IndecomposableProjective c Q, ∃ h : P.ν = ν,
      Nonempty (P.module ≅ h ▸ regular (grading c Q ν))) ↔
      (1 : KLRAlgebra Q ν) ≠ 0 ∧ ∀ e ∈ grading c Q ν 0, e * e = e → e = 0 ∨ e = 1 := by
  rw [← indecomposable_regular_iff]
  constructor
  · rintro ⟨⟨ν', M', hM', hind'⟩, h, ⟨e⟩⟩
    dsimp only at h
    subst h
    exact hind'.of_iso e
  · intro hind
    exact ⟨⟨ν, regular (grading c Q ν), isFGProjective_regular, hind⟩, rfl,
      ⟨Iso.refl (regular (grading c Q ν))⟩⟩

/-- Non-example. Over a nonzero ring the algebra `R(2i)`, the nilHecke ring of two strands, is
not the module of an indecomposable projective: it is the direct sum of `R(2i) e_{i,2}` and
`R(2i) (1 - e_{i,2})`. -/
theorem not_iso_regular_two [Nontrivial k] (i : I) (P : IndecomposableProjective c Q)
    (h : P.ν = 2 • ({i} : Multiset I)) :
    IsEmpty (P.module ≅ h ▸ regular (grading c Q (2 • ({i} : Multiset I)))) := by
  obtain ⟨ν, M, hM, hind⟩ := P
  dsimp only at h
  subst h
  exact ⟨fun e => not_indecomposable_regular_two c Q i (hind.of_iso e)⟩

end Structure

section Example

open GradedModuleCatB

variable {I : Type u}

/-- Example. For a simple graph `G`, a field `k` and a vertex `i`: the algebra `R(i) = k[x]`,
as a graded module over itself. It is the module `P_i`. -/
noncomputable def vertexModule (G : SimpleGraph I) (k : Type v) [Field k] (i : I) :
    IndecomposableProjective (graphForm G) (graphDatum (k := k) G) :=
  ⟨{i}, regular _, isFGProjective_regular, indecomposable_regular_singleton _ _ i⟩

-- inhabitant: IndecomposableProjective vertexModule

/-- Value. The class of the example is the class `[P_i]` of the sequence of the single vertex
`i`. -/
theorem vertexModule_k0 [DecidableEq I] (G : SimpleGraph I) (k : Type v) [Field k] (i : I) :
    (vertexModule G k i).k0 = K0.divClass (graphForm G) (graphDatum (k := k) G) [(i, 1)] :=
  (K0.divClass_single_eq_of_regular _ _ i).symm

/-- Value. The example is self-dual without shift, and no other shift of it is self-dual. -/
theorem vertexModule_isSelfDualShift_iff (G : SimpleGraph I) (k : Type v) [Field k] (i : I)
    (s : ℤ) : (vertexModule G k i).IsSelfDualShift s ↔ s = 0 :=
  isSelfDual_regular_shift_iff _ _ i (by simp [graphForm]) s

/-- Value. In the Grothendieck algebra of a graph the class of `P_i = R(i)` has the square
`(q + q⁻¹) [P_{i^(2)}]`: the relation `θ_i θ_i = (q + q⁻¹) θ_i^(2)` of the divided power. -/
theorem vertexModule_k0_mul_self [DecidableEq I] (G : SimpleGraph I) (k : Type v) [Field k]
    (i : I) :
    (vertexModule G k i).k0 * (vertexModule G k i).k0 =
      (T 1 + T (-1) : ℤ[T;T⁻¹]) • K0.divClass (graphForm G) (graphDatum (k := k) G) [(i, 2)] := by
  rw [vertexModule_k0]
  exact GrothendieckRingSanity.divClass_single_mul_self _ _ i

/-- Value. For two different vertices `i`, `j` of a graph that are not joined by an edge, the
classes of `P_i` and `P_j` commute in the Grothendieck algebra. -/
theorem vertexModule_k0_mul_comm [DecidableEq I] (G : SimpleGraph I) (k : Type v) [Field k]
    {i j : I} (hij : i ≠ j) (hadj : ¬ G.Adj i j) :
    (vertexModule G k i).k0 * (vertexModule G k j).k0 =
      (vertexModule G k j).k0 * (vertexModule G k i).k0 := by
  rw [vertexModule_k0, vertexModule_k0]
  exact GrothendieckRingSanity.divClass_single_mul_comm_graph G hij hadj

/-- Non-example. For two vertices `i`, `j` of a graph that are joined by an edge, the classes of
`P_i` and `P_j` do not commute: the Grothendieck algebra is not commutative. -/
theorem vertexModule_k0_mul_ne [DecidableEq I] (G : SimpleGraph I) (k : Type v) [Field k]
    {i j : I} (hadj : G.Adj i j) :
    (vertexModule G k i).k0 * (vertexModule G k j).k0 ≠
      (vertexModule G k j).k0 * (vertexModule G k i).k0 := by
  rw [vertexModule_k0, vertexModule_k0]
  exact GrothendieckRingSanity.divClass_single_mul_ne_graph G hadj

open scoped TensorProduct in
/-- Value. `[Res] [P_i] = [P_i] ⊗ 1 + 1 ⊗ [P_i]` for the class of the example, for every
comultiplication `[Res]` on the Grothendieck algebra of the graph. -/
theorem vertexModule_k0_comul [DecidableEq I] (G : SimpleGraph I) (k : Type v) [Field k]
    {Δ : (⨁ ν, K₀ (graphForm G) (graphDatum (k := k) G) ν) →ₗ[ℤ[T;T⁻¹]]
      (⨁ ν, K₀ (graphForm G) (graphDatum (k := k) G) ν) ⊗[ℤ[T;T⁻¹]]
        (⨁ ν, K₀ (graphForm G) (graphDatum (k := k) G) ν)}
    (h : K0.IsComul (graphForm G) (graphDatum (k := k) G) Δ) (i : I) :
    Δ (vertexModule G k i).k0 = (vertexModule G k i).k0 ⊗ₜ[ℤ[T;T⁻¹]] 1 +
      1 ⊗ₜ[ℤ[T;T⁻¹]] (vertexModule G k i).k0 := by
  rw [vertexModule_k0]
  exact GrothendieckRingSanity.IsComul.map_divClass_single _ _ h i

/-- Value. `([P_i], [P_i]) = 1 / (1 - q ^ 2)` for the class of the example, for every graded
dimension pairing on the Grothendieck algebra of the graph: the coefficient of `q ^ N` is `1`
when `N ≥ 0` is even and `0` otherwise. -/
theorem vertexModule_k0_pairing_self [DecidableEq I] (G : SimpleGraph I) (k : Type v) [Field k]
    {B : (⨁ ν, K₀ (graphForm G) (graphDatum (k := k) G) ν) →+
      (⨁ ν, K₀ (graphForm G) (graphDatum (k := k) G) ν) →+ LaurentSeries ℤ}
    (hB : K0.IsGdimPairing (graphForm G) (graphDatum (k := k) G) B) (i : I) (N : ℤ) :
    (B (vertexModule G k i).k0 (vertexModule G k i).k0).coeff N =
      if 2 ∣ N ∧ 0 ≤ N then 1 else 0 := by
  rw [vertexModule_k0]
  exact GrothendieckRingSanity.IsGdimPairing.coeff_apply_divClass_single _ _ hB i N

/-- Value. `([P_i], [P_j]) = 0` for the classes of the examples at two different vertices, for
every graded dimension pairing on the Grothendieck algebra of the graph. -/
theorem vertexModule_k0_pairing_of_ne [DecidableEq I] (G : SimpleGraph I) (k : Type v) [Field k]
    {B : (⨁ ν, K₀ (graphForm G) (graphDatum (k := k) G) ν) →+
      (⨁ ν, K₀ (graphForm G) (graphDatum (k := k) G) ν) →+ LaurentSeries ℤ}
    (hB : K0.IsGdimPairing (graphForm G) (graphDatum (k := k) G) B) {i j : I} (hij : i ≠ j) :
    B (vertexModule G k i).k0 (vertexModule G k j).k0 = 0 := by
  rw [vertexModule_k0, vertexModule_k0]
  exact GrothendieckRingSanity.IsGdimPairing.apply_divClass_single_of_ne _ _ hB hij

end Example

section Class

open CategoryTheory GradedModuleCatB KTheory

variable {I : Type u} {k : Type v} [CommRing k] (c : I → I → ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsHomogeneous c Q)] [DecidableEq I]

/-- Value. The component in `K₀(R(ν))` of the class of an indecomposable projective over
`R(ν)` is the class of its module in the Grothendieck group of `R(ν)`. -/
theorem component_k0_self (P : IndecomposableProjective c Q) :
    DirectSum.component ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) P.ν P.k0 =
      GradedK0.of P.module P.isFGProjective :=
  DirectSum.of_eq_same _ _

/-- Value. The class of an indecomposable projective over `R(ν)` lies in the summand
`K₀(R(ν))`: its components in the other summands are zero. -/
theorem component_k0_of_ne (P : IndecomposableProjective c Q) (μ : Multiset I) (h : μ ≠ P.ν) :
    DirectSum.component ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) μ P.k0 = 0 :=
  DirectSum.of_eq_of_ne _ _ _ h

/-- Property. Isomorphic modules have the same class. -/
theorem k0_eq_of_iso (ν : Multiset I) (M N : GradedModuleCatB (grading c Q ν))
    (hM : isFGProjective (grading c Q ν) M) (hN : isFGProjective (grading c Q ν) N)
    (iM : Indecomposable M) (iN : Indecomposable N) (e : M ≅ N) :
    (⟨ν, M, hM, iM⟩ : IndecomposableProjective c Q).k0 =
      (⟨ν, N, hN, iN⟩ : IndecomposableProjective c Q).k0 :=
  congrArg (DirectSum.of (K₀ c Q) ν) (GradedK0.of_eq_of_iso e hM hN)

/-- Value. The class of the shift `P{s}` is `q ^ s [P]`. -/
theorem k0_shift (P : IndecomposableProjective c Q) (s : ℤ) :
    (⟨P.ν, P.module.shift s, (isFGProjective_shift_iff s _).2 P.isFGProjective,
      indecomposable_shift P.indecomposable s⟩ : IndecomposableProjective c Q).k0 =
      (T s : ℤ[T;T⁻¹]) • P.k0 :=
  (congrArg (DirectSum.of (K₀ c Q) P.ν) (GradedK0.T_smul_of_eq s P.isFGProjective).symm).trans
    (smul_of c Q (T s) _).symm

/-- Value. Over a domain, the class of `R(0) = k` is the unit of `K₀(R)`. -/
theorem k0_regular_zero [IsDomain k] :
    (⟨0, regular (grading c Q 0), isFGProjective_regular, indecomposable_regular_zero c Q⟩ :
      IndecomposableProjective c Q).k0 = 1 :=
  congrArg (DirectSum.of (K₀ c Q) 0) (K0.one_eq_of_regular c Q).symm

/-- Value. Over a domain, the class of `R(i) = k[x]` is the class `[P_i]` of the sequence of
the single vertex `i`. -/
theorem k0_regular_singleton [IsDomain k] [Fact (∀ i j, c i j = c j i)] [Fact (∀ i, c i i = 2)]
    (i : I) :
    (⟨{i}, regular (grading c Q {i}), isFGProjective_regular,
      indecomposable_regular_singleton c Q i⟩ : IndecomposableProjective c Q).k0 =
      K0.divClass c Q [(i, 1)] :=
  (K0.divClass_single_eq_of_regular c Q i).symm

end Class

section SelfDual

open CategoryTheory GradedModuleCatB KTheory

variable {I : Type u} {k : Type v} [CommRing k] (c : I → I → ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsHomogeneous c Q)]
  [Fact (∀ i j, c i j = c j i)]

/-- Unfolding. The shift by `s` of an indecomposable projective `P` is self-dual when the
module `P{s}`, whose component of degree `n` is the component of degree `n - s` of `P`, is
self-dual. -/
theorem isSelfDualShift_iff (P : IndecomposableProjective c Q) (s : ℤ) :
    P.IsSelfDualShift s ↔ IsSelfDual c Q P.ν (P.module.shift s) :=
  Iff.rfl

/-- Characterisation. The shift `P{s}` is self-dual exactly when the dual of `P` is `P{2s}`. -/
theorem isSelfDualShift_iff_dual (P : IndecomposableProjective c Q) (s : ℤ) :
    P.IsSelfDualShift s ↔ Nonempty (P.module.shift (2 * s) ≅ projectiveDual c Q P.ν P.module) :=
  (isSelfDualShift_iff c Q P s).trans (isSelfDual_shift_iff c Q P.ν P.module s)

/-- Property. The shift by `s` of `P{a}` is self-dual exactly when the shift by `a + s` of `P`
is. -/
theorem isSelfDualShift_shift (P : IndecomposableProjective c Q) (a s : ℤ) :
    (⟨P.ν, P.module.shift a, (isFGProjective_shift_iff a _).2 P.isFGProjective,
      indecomposable_shift P.indecomposable a⟩ :
        IndecomposableProjective c Q).IsSelfDualShift s ↔ P.IsSelfDualShift (a + s) :=
  (isSelfDualShift_iff c Q _ s).trans
    (Iff.trans ⟨fun h => h.of_iso c Q P.ν (shiftAddIso P.module a s).symm,
      fun h => h.of_iso c Q P.ν (shiftAddIso P.module a s)⟩
      (isSelfDualShift_iff c Q P (a + s)).symm)

/-- Value. Over a domain, `R(0) = k` is self-dual without shift, and no other shift of it is
self-dual. -/
theorem isSelfDualShift_regular_zero_iff [IsDomain k] (s : ℤ) :
    (⟨0, regular (grading c Q 0), isFGProjective_regular, indecomposable_regular_zero c Q⟩ :
      IndecomposableProjective c Q).IsSelfDualShift s ↔ s = 0 :=
  (isSelfDualShift_iff c Q _ s).trans (isSelfDual_regular_zero_shift_iff c Q s)

/-- Property. If the shift `P{s}` is self-dual, its class `q ^ s [P]` is fixed by the bar
involution of `K₀(R)`. -/
theorem bar_smul_k0 [DecidableEq I] (P : IndecomposableProjective c Q) (s : ℤ)
    (h : P.IsSelfDualShift s) :
    K0.bar c Q ((T s : ℤ[T;T⁻¹]) • P.k0) = (T s : ℤ[T;T⁻¹]) • P.k0 := by
  have h1 : (T s : ℤ[T;T⁻¹]) • P.k0 = DirectSum.of (K₀ c Q) P.ν
      (GradedK0.of (P.module.shift s) P.isFGProjective) :=
    (smul_of c Q (T s) _).trans (congrArg (DirectSum.of (K₀ c Q) P.ν)
      (GradedK0.T_smul_of_eq s P.isFGProjective))
  rw [h1]
  exact IsSelfDual.bar_of c Q P.ν ((isSelfDualShift_iff c Q P s).1 h) _

end SelfDual

section Field

open CategoryTheory GradedModuleCatB KTheory

variable {I : Type u} {k : Type v} [Field k] (c : I → I → ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsHomogeneous c Q)]

/-- Value. Over a field, the indecomposable projectives over `R(0) = k` are the shifts of `k`:
the module of each of them is isomorphic to `R(0){s}` for exactly one `s`. -/
theorem existsUnique_iso_shift_of_zero (P : IndecomposableProjective c Q) (h : P.ν = 0) :
    ∃! s : ℤ, Nonempty (P.module ≅ h ▸ (regular (grading c Q (0 : Multiset I))).shift s) := by
  obtain ⟨ν, M, hM, hind⟩ := P
  dsimp only at h
  subst h
  obtain ⟨s, ⟨e⟩⟩ := exists_iso_shift_regular_zero c Q hM hind
  exact ⟨s, ⟨e⟩, fun t ⟨f⟩ => eq_of_regular_shift_iso
    (fun _ hn _ hx => eq_zero_of_mem_grading_zero_of_ne c Q hn.ne hx) (one_ne_zero_zero Q)
    (f.symm ≪≫ e)⟩

/-- The class of a graded module over `R(0)` isomorphic to `R(0){s}` is `q ^ s`. -/
private theorem k0_eq_of_iso_shift [DecidableEq I]
    {M : GradedModuleCatB (grading c Q (0 : Multiset I))}
    (hM : isFGProjective (grading c Q 0) M) (hind : Indecomposable M) {s : ℤ}
    (e : M ≅ (regular (grading c Q (0 : Multiset I))).shift s) :
    (⟨0, M, hM, hind⟩ : IndecomposableProjective c Q).k0 =
      DirectSum.of (K₀ c Q) 0 ((T s : ℤ[T;T⁻¹]) • K0.one c Q) := by
  refine congrArg (DirectSum.of (K₀ c Q) 0) ?_
  rw [K0.one_eq_of_regular]
  exact GradedK0.of_eq_T_smul_of_iso_shift hM isFGProjective_regular e

/-- Value. Over a field, the class of an indecomposable projective over `R(0) = k` is `q ^ s`
for exactly one `s`. -/
theorem existsUnique_k0_eq_of_zero [DecidableEq I] (P : IndecomposableProjective c Q)
    (h : P.ν = 0) : ∃! s : ℤ, P.k0 = (T s : ℤ[T;T⁻¹]) • (1 : grothendieckAlgebra c Q) := by
  obtain ⟨ν, M, hM, hind⟩ := P
  dsimp only at h
  subst h
  obtain ⟨s, ⟨e⟩⟩ := exists_iso_shift_regular_zero c Q hM hind
  have h1 := k0_eq_of_iso_shift c Q hM hind e
  refine ⟨s, h1.trans (smul_of c Q (T s) (K0.one c Q)).symm, fun t ht => ?_⟩
  have h2 := (h1.symm.trans ht).trans (smul_of c Q (T t) (K0.one c Q))
  exact (K0.T_smul_one_injective c Q (DirectSum.of_injective (β := K₀ c Q) 0 h2)).symm

variable [Fact (∀ i j, c i j = c j i)]

/-- Value. Over a field, the shift `P{s}` of an indecomposable projective `P` over `R(0) = k`
is self-dual exactly when the class of `P` is `q ^ (-s)`, that is when `P{s}` has the class
`1`. -/
theorem isSelfDualShift_iff_of_zero [DecidableEq I] (P : IndecomposableProjective c Q)
    (h : P.ν = 0) (s : ℤ) :
    P.IsSelfDualShift s ↔ P.k0 = (T (-s) : ℤ[T;T⁻¹]) • (1 : grothendieckAlgebra c Q) := by
  obtain ⟨ν, M, hM, hind⟩ := P
  dsimp only at h
  subst h
  obtain ⟨t, ⟨e⟩⟩ := exists_iso_shift_regular_zero c Q hM hind
  have h1 := k0_eq_of_iso_shift c Q hM hind e
  obtain ⟨e1⟩ := nonempty_shift_iso s e
  have h2 : (⟨0, M, hM, hind⟩ : IndecomposableProjective c Q).IsSelfDualShift s ↔ t + s = 0 :=
    (isSelfDualShift_iff c Q _ s).trans
      ⟨fun hs => (isSelfDual_regular_zero_shift_iff c Q (t + s)).1
          (hs.of_iso c Q 0 (e1 ≪≫ (shiftAddIso (regular (grading c Q 0)) t s).symm)),
        fun hts => ((isSelfDual_regular_zero_shift_iff c Q (t + s)).2 hts).of_iso c Q 0
          (shiftAddIso (regular (grading c Q 0)) t s ≪≫ e1.symm)⟩
  rw [h2]
  constructor
  · intro hts
    rw [show -s = t by omega]
    exact h1.trans (smul_of c Q (T t) (K0.one c Q)).symm
  · intro ht
    have h3 := (h1.symm.trans ht).trans (smul_of c Q (T (-s)) (K0.one c Q))
    have := K0.T_smul_one_injective c Q (DirectSum.of_injective (β := K₀ c Q) 0 h3)
    omega

/-- Value. Over a field, every indecomposable projective over `R(0) = k` has exactly one
self-dual shift. -/
theorem existsUnique_isSelfDualShift_of_zero [DecidableEq I] (P : IndecomposableProjective c Q)
    (h : P.ν = 0) : ∃! s : ℤ, P.IsSelfDualShift s := by
  obtain ⟨t, ht, huniq⟩ := existsUnique_k0_eq_of_zero c Q P h
  refine ⟨-t, (isSelfDualShift_iff_of_zero c Q P h (-t)).2 (by rw [neg_neg]; exact ht),
    fun s hs => ?_⟩
  have := huniq (-s) ((isSelfDualShift_iff_of_zero c Q P h s).1 hs)
  omega

/-- Value. Over a field, a self-dual indecomposable projective over `R(0) = k` has the class
`1`. -/
theorem k0_eq_one_of_zero [DecidableEq I] (P : IndecomposableProjective c Q) (h : P.ν = 0)
    (h0 : P.IsSelfDualShift 0) : P.k0 = 1 := by
  have h1 := (isSelfDualShift_iff_of_zero c Q P h 0).1 h0
  rw [neg_zero, T_zero, one_smul] at h1
  exact h1

end Field

section Ordered

open KTheory.GradedK0 IdemModule GradedModuleCatB

variable {I : Type u} {k : Type v} [CommRing k] (c : I → I → ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsHomogeneous c Q)] [DecidableEq I]

/-- The class `[P_s{a}]` in the Grothendieck algebra of the projective module `P_s = R(ν) 1_s`
of a sequence `s` of content `ν`, with the grading shifted by `a`: the module is cut out by the
matrix of size one whose entry is the idempotent `1_s`, of degree `0`. -/
noncomputable def seqClass {ν : Multiset I} (s : Seq ν) (a : ℤ) : grothendieckAlgebra c Q :=
  DirectSum.of (K₀ c Q) ν
    (ofMatrix (fun _ : Unit => a) (Matrix.of fun _ _ : Unit => idem Q s)
      (single_mul_single (KLRAlgebra.idem_mul_idem Q s))
      (IsHomog.single (idem_mem_grading c Q ν s) a))

/-- Value. `[P_s{a}] [P_t{b}] = [P_{st}{a + b}]`: the product of the classes of the modules of
two sequences is the class of the module of their concatenation, the sequence of the left
factor first. -/
theorem seqClass_mul_seqClass {ν ν' : Multiset I} (s : Seq ν) (t : Seq ν') (a b : ℤ) :
    seqClass c Q s a * seqClass c Q t b = seqClass c Q (s.append t) (a + b) :=
  idem_mul_idem c Q s t a b

end Ordered

section OrderedExample

open KTheory.GradedK0 IdemModule GradedModuleCatB

variable {I : Type u}

/-- Link. The class of the example `P_i = R(i)` is the class of the module of the sequence
`(i)`, the only sequence of content `i`. -/
theorem vertexModule_k0_eq_seqClass [DecidableEq I] (G : SimpleGraph I) (k : Type v) [Field k]
    (i : I) (s : Seq ({i} : Multiset I)) :
    (vertexModule G k i).k0 = seqClass (graphForm G) (graphDatum (k := k) G) s 0 := by
  rw [vertexModule_k0, GrothendieckRingSanity.divClass_single]
  refine (GrothendieckRingSanity.of_ofMatrix_one_congr _ _
    (GrothendieckRingSanity.divContent_single i) 0).trans ?_
  exact congrArg _ (ofMatrix_congr rfl
    (by rw [idem_eq_one_of_forall_eq _ (forall_eq_singleton i) s]) _ _ _ _)

/-- Value. `[P_i] [P_j] = [P_{ij}]` for two vertices `i`, `j` of a graph: the product of the
classes of `R(i)` and `R(j)` is the class of the module `R(i + j) 1_{ij}` of the sequence
`(i, j)`, in this order. -/
theorem vertexModule_k0_mul_eq_seqClass [DecidableEq I] (G : SimpleGraph I) (k : Type v)
    [Field k] (i j : I) (s : Seq ({i} : Multiset I)) (t : Seq ({j} : Multiset I)) :
    (vertexModule G k i).k0 * (vertexModule G k j).k0 =
      seqClass (graphForm G) (graphDatum (k := k) G) (s.append t) 0 := by
  rw [vertexModule_k0_eq_seqClass G k i s, vertexModule_k0_eq_seqClass G k j t,
    seqClass_mul_seqClass, add_zero]

/-- Non-example. For two vertices `i`, `j` of a graph joined by an edge, the product
`[P_i] [P_j]` is not the class `[P_{ji}]` of the module of the sequence `(j, i)`: the product
of the Grothendieck algebra is not the opposite one. -/
theorem vertexModule_k0_mul_ne_seqClass_swap [DecidableEq I] (G : SimpleGraph I) (k : Type v)
    [Field k] {i j : I} (hadj : G.Adj i j) (s : Seq ({i} : Multiset I))
    (t : Seq ({j} : Multiset I)) :
    (vertexModule G k i).k0 * (vertexModule G k j).k0 ≠
      seqClass (graphForm G) (graphDatum (k := k) G) (t.append s) 0 := by
  rw [← vertexModule_k0_mul_eq_seqClass G k j i t s]
  exact vertexModule_k0_mul_ne G k hadj

end OrderedExample

section Constructed

open scoped TensorProduct

variable {I : Type u}

/-- Example. For every graph `G` and every field `k` the pairing `( , )` on the Grothendieck
algebra exists: there is a graded dimension pairing, and it has `(1, 1) = 1`,
`([P_i], [P_i]) = 1 / (1 - q ^ 2)` for the class of `P_i = R(i)` at every vertex `i`, and
`([P_i], [P_j]) = 0` at two different vertices. -/
theorem exists_isGdimPairing_vertexModule [DecidableEq I] (G : SimpleGraph I) (k : Type v)
    [Field k] :
    ∃ B : (⨁ ν, K₀ (graphForm G) (graphDatum (k := k) G) ν) →+
        (⨁ ν, K₀ (graphForm G) (graphDatum (k := k) G) ν) →+ LaurentSeries ℤ,
      K0.IsGdimPairing (graphForm G) (graphDatum (k := k) G) B ∧ B 1 1 = 1 ∧
      ∀ i j : I,
        (∀ N : ℤ, (B (vertexModule G k i).k0 (vertexModule G k i).k0).coeff N =
          if 2 ∣ N ∧ 0 ≤ N then 1 else 0) ∧
        (i ≠ j → B (vertexModule G k i).k0 (vertexModule G k j).k0 = 0) := by
  obtain ⟨B, hB, h1, h⟩ := GrothendieckRingSanity.exists_isGdimPairing_graph (k := k) G
  refine ⟨B, hB, h1, fun i j => ?_⟩
  rw [vertexModule_k0, vertexModule_k0]
  exact h i j

/-- Example. For every graph `G`, every field `k` and every vertex `i`, the comultiplication
`[Res]` is constructed on the summands of `[P_i]` and of `[P_i] [P_i]`: for every decomposition
`ν' + ν''` of `i` or of `2i` there is a map `K₀(R(ν' + ν'')) → K₀(R(ν')) ⊗ K₀(R(ν''))` induced
by the restriction functor, and the part in `K₀(R(ν')) ⊗ K₀(R(ν''))` of every comultiplication
is this map. -/
theorem exists_isRestriction_vertexModule [DecidableEq I] (G : SimpleGraph I) (k : Type v)
    [Field k] (i : I) {ν' ν'' : Multiset I}
    (h : ν' + ν'' = (vertexModule G k i).ν ∨
      ν' + ν'' = (vertexModule G k i).ν + (vertexModule G k i).ν) :
    ∃ res, IsRestriction (graphForm G) (graphDatum (k := k) G) ν' ν'' res ∧
      ∀ Δ, K0.IsComul (graphForm G) (graphDatum (k := k) G) Δ →
        ∀ x : K₀ (graphForm G) (graphDatum (k := k) G) (ν' + ν''),
          TensorProduct.map
            (DirectSum.component ℤ[T;T⁻¹] (Multiset I)
              (K₀ (graphForm G) (graphDatum (k := k) G)) ν')
            (DirectSum.component ℤ[T;T⁻¹] (Multiset I)
              (K₀ (graphForm G) (graphDatum (k := k) G)) ν'')
            (Δ (DirectSum.of (K₀ (graphForm G) (graphDatum (k := k) G)) (ν' + ν'') x)) =
          res x := by
  rcases h with h | h
  · exact GrothendieckRingSanity.exists_isRestriction_of_card_le_one _ _
      (by rw [h]; exact (Multiset.card_singleton i).le)
  · exact GrothendieckRingSanity.exists_isRestriction_of_add_eq_pair_self _ _
      (by rw [(instFactGraphFormDiag G).out i]; exact two_pos) h

end Constructed

section Bialgebra

open scoped TensorProduct RatFunc

variable {I : Type u} [DecidableEq I] (G : SimpleGraph I) (k : Type v) [Field k]

/-- Property. The quantum Serre relation in the Grothendieck algebra of a graph, for two
vertices joined by an edge: `[P_i] [P_j] [P_i] = [P_{i^(2)}] [P_j] + [P_j] [P_{i^(2)}]`. -/
theorem serre_vertexModule {i j : I} (hadj : G.Adj i j) :
    (vertexModule G k i).k0 * (vertexModule G k j).k0 * (vertexModule G k i).k0 =
      (id (K0.divClass (graphForm G) (graphDatum (k := k) G) [(i, 2)]) :
          grothendieckAlgebra (graphForm G) (graphDatum (k := k) G)) * (vertexModule G k j).k0 +
        (vertexModule G k j).k0 * (id (K0.divClass (graphForm G) (graphDatum (k := k) G) [(i, 2)]) :
          grothendieckAlgebra (graphForm G) (graphDatum (k := k) G)) := by
  rw [vertexModule_k0, vertexModule_k0]
  exact GrothendieckRingSanity.divClass_single_mul_single_mul_single_graph G hadj

end Bialgebra

section BialgebraLaws

open scoped TensorProduct

variable {I : Type u} [DecidableEq I] {k : Type v} [Field k] (c : I → I → ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsHomogeneous c Q)]
  [Fact (∀ i j, c i j = c j i)] [Fact (∀ i, c i i = 2)]

/-- Property. Propositions 3.1 and 3.2 for every symmetric form with `i · i = 2` and every
matrix `Q` with `Q i j ≠ 0` and `Q j i (u, v) = Q i j (v, u)` for `i ≠ j`: the comultiplication
`[Res]` exists and makes the Grothendieck algebra a twisted bialgebra, so it is coassociative, has
a counit that is a homomorphism for the product and takes a product to the twisted product of
the values on the factors. -/
theorem exists_comul_isTwistedBialgebra
    (hQ : ∀ i j, i ≠ j → Q i j ≠ 0 ∧ Q j i = MvPolynomial.rename (Equiv.swap 0 1) (Q i j)) :
    ∃ Δ, K0.IsComul c Q Δ ∧
      (∀ x : grothendieckAlgebra c Q,
        TensorProduct.assoc ℤ[T;T⁻¹] _ _ _ (Δ.rTensor _ (Δ x)) = Δ.lTensor _ (Δ x)) ∧
      (∃ ε : grothendieckAlgebra c Q → ℤ[T;T⁻¹],
        ε 1 = 1 ∧ ∀ x y, ε (x * y) = ε x * ε y) ∧
      ∃ _ : GradedAlgebra fun ν : I →₀ ℕ => LinearMap.range (DirectSum.lof ℤ[T;T⁻¹]
          (Multiset I) (K₀ c Q) (Finsupp.toMultiset ν)),
        (∀ x y : grothendieckAlgebra c Q,
          Δ (id (x * y) : grothendieckAlgebra c Q) =
            TwistedBialgebra.mul (isUnit_T 1).unit
              (Finsupp.liftAddHom fun i : I => multiplesHom ((I →₀ ℕ) →+ ℤ)
                (Finsupp.liftAddHom fun j : I => multiplesHom ℤ (c i j)))
              (fun ν : I →₀ ℕ => LinearMap.range (DirectSum.lof ℤ[T;T⁻¹]
                (Multiset I) (K₀ c Q) (Finsupp.toMultiset ν)))
              (Δ x) (Δ y)) ∧
        IsTwistedBialgebra (isUnit_T 1).unit
          (Finsupp.liftAddHom fun i : I => multiplesHom ((I →₀ ℕ) →+ ℤ)
            (Finsupp.liftAddHom fun j : I => multiplesHom ℤ (c i j)))
          (fun ν : I →₀ ℕ => LinearMap.range (DirectSum.lof ℤ[T;T⁻¹]
            (Multiset I) (K₀ c Q) (Finsupp.toMultiset ν))) Δ := by
  have hpos : ∀ i, 0 < c i i := fun i => by
    rw [(Fact.out : ∀ i, c i i = 2) i]
    exact two_pos
  obtain ⟨Δ, hΔ⟩ := K0.exists_isComul_of_symm c Q Fact.out hpos hQ
  obtain ⟨ε, -⟩ := GrothendieckRingSanity.IsComul.exists_counit c Q hΔ
  let := K0.gradedAlgebra c Q
  have hassoc := K0.IsComul.coassoc_of_symm c Q hQ hΔ
  have hmul := K0.IsComul.map_mul_of_symm c Q hQ hΔ
  exact ⟨Δ, hΔ, fun x => LinearMap.congr_fun hassoc x, ⟨ε, map_one ε, map_mul ε⟩, inferInstance,
    hmul, GrothendieckRingSanity.IsComul.isTwistedBialgebra c Q _ hΔ hassoc hmul⟩

/-- Property. Proposition 3.3 for every such `c` and `Q`: the pairing exists, `(1, 1) = 1`, it is
symmetric, and it is adjoint to the product of the Grothendieck algebra through `[Res]`,
`(x, y y') = ([Res] x, y ⊗ y')`. -/
theorem exists_pairing_mul
    (hQ : ∀ i j, i ≠ j → Q i j ≠ 0 ∧ Q j i = MvPolynomial.rename (Equiv.swap 0 1) (Q i j)) :
    ∃ B, K0.IsGdimPairing c Q B ∧ B 1 1 = 1 ∧ (∀ x y, B x y = B y x) ∧
      ∀ {Δ : (⨁ ν, K₀ c Q ν) →ₗ[ℤ[T;T⁻¹]] (⨁ ν, K₀ c Q ν) ⊗[ℤ[T;T⁻¹]] (⨁ ν, K₀ c Q ν)},
        K0.IsComul c Q Δ → ∀ (x y y' : grothendieckAlgebra c Q)
          (l : List ((⨁ ν, K₀ c Q ν) × ⨁ ν, K₀ c Q ν)),
          Δ x = (l.map fun p => p.1 ⊗ₜ[ℤ[T;T⁻¹]] p.2).sum →
          B x (id (y * y') : grothendieckAlgebra c Q) =
            (l.map fun p => B y p.1 * B y' p.2).sum := by
  obtain ⟨B, hB⟩ := GrothendieckRingSanity.exists_isGdimPairing_of_pos c Q fun i => by
    rw [(Fact.out : ∀ i, c i i = 2) i]
    exact two_pos
  exact ⟨B, hB, GrothendieckRingSanity.IsGdimPairing.apply_one_one c Q hB,
    GrothendieckRingSanity.IsGdimPairing.symm c Q hB,
    fun hΔ => K0.IsGdimPairing.apply_mul_of_symm c Q hQ hΔ hB⟩

omit [Fact (∀ i, c i i = 2)] in
/-- Property. The bar involution is a semilinear ring involution of the Grothendieck algebra for
every such `c` and `Q`, taking `q` to `q⁻¹`. -/
theorem bar_ringInvolution (x y : grothendieckAlgebra c Q) (a : ℤ) :
    K0.bar c Q (id (x * y) : grothendieckAlgebra c Q) = K0.bar c Q x * K0.bar c Q y ∧
      K0.bar c Q (K0.bar c Q x) = x ∧ K0.bar c Q (1 : ⨁ ν, K₀ c Q ν) = 1 ∧
      K0.bar c Q (id ((T a : ℤ[T;T⁻¹]) • x) : grothendieckAlgebra c Q) =
        (T (-a) : ℤ[T;T⁻¹]) • K0.bar c Q x :=
  ⟨GrothendieckRingSanity.bar_mul c Q x y, GrothendieckRingSanity.bar_bar c Q x,
    GrothendieckRingSanity.bar_one c Q, GrothendieckRingSanity.bar_T_smul c Q a x⟩

/-- Example. The case of Khovanov and Lauda: the matrix of a graph over a field satisfies the
hypotheses, so the Grothendieck algebra of every graph is a twisted bialgebra with a pairing
adjoint to the product. -/
theorem exists_comul_pairing_graph (G : SimpleGraph I) :
    (∃ Δ, K0.IsComul (graphForm G) (graphDatum (k := k) G) Δ) ∧
      ∃ B, K0.IsGdimPairing (graphForm G) (graphDatum (k := k) G) B :=
  ⟨(exists_comul_isTwistedBialgebra _ _ (graphDatum_ne_zero_and_symm G)).imp fun _ h => h.1,
    (exists_pairing_mul _ _ (graphDatum_ne_zero_and_symm G)).imp fun _ h => h.1⟩

/-- Example. The hypotheses hold beyond graphs: for the matrix of any quiver, with multiple arrows
allowed, and the symmetric form `i · i = 2`, `i · j = -(d_ij + d_ji)`, the Grothendieck algebra has
`[Res]` and the pairing. -/
theorem exists_comul_pairing_quiver (Γ : Quiver.{u} I)
    [Fact (IsHomogeneous c (orientedDatum (k := k) Γ))] :
    (∃ Δ, K0.IsComul c (orientedDatum (k := k) Γ) Δ) ∧
      ∃ B, K0.IsGdimPairing c (orientedDatum (k := k) Γ) B := by
  have hQ : ∀ i j, i ≠ j → orientedDatum (k := k) Γ i j ≠ 0 ∧ orientedDatum (k := k) Γ j i =
      MvPolynomial.rename (Equiv.swap 0 1) (orientedDatum (k := k) Γ i j) := fun i j hij => by
    refine ⟨fun h => ?_, orientedDatum_swap Γ i j⟩
    have h1 := coeff_single_orientedDatum (k := k) Γ hij
    rw [h, MvPolynomial.coeff_zero] at h1
    exact pow_ne_zero _ (neg_ne_zero.2 (_root_.one_ne_zero (α := k))) h1.symm
  exact ⟨(exists_comul_isTwistedBialgebra c _ hQ).imp fun _ h => h.1,
    (exists_pairing_mul c _ hQ).imp fun _ h => h.1⟩

end BialgebraLaws

end KLRAlgebra.IndecomposableProjectiveSanity
