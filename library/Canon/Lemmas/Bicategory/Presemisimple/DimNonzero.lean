/-
The dimension of a finite presemisimple 2-category with a planar pivotal structure is not zero.
-/
import Canon.Lemmas.Bicategory.Biadjunction.Pivotal
import Canon.Lemmas.Bicategory.Presemisimple.HomDimUniform
import Canon.Lemmas.SquaredNorm.Positivity

/-!
# The dimension of a planar pivotal finite presemisimple 2-category

For a simple object `X` the two loops of the simple 1-endomorphisms of `X`, taken with the
biadjoint pairs of a planar pivotal structure, are characters of the fusion rules, and the rules
of the adjoint are transposed.  So the squared norm of a simple 1-endomorphism is an eigenvalue of
an integer Gram matrix: in characteristic zero it is positive in every embedding.  Hence the
dimension `∑ 1 / dim End x` over the components is not zero (Douglas and Reutter, Proposition
1.2.29).

## Main results

* `CategoryTheory.Bicategory.IsFinitePresemisimple.exists_monic_aeval_loops`
* `CategoryTheory.Bicategory.IsFinitePresemisimple.dim_ne_zero`
-/

universe w' w v u u₁

namespace CategoryTheory.Bicategory.IsFinitePresemisimple

open Limits

variable {C : Type u} [Bicategory.{w, v} C] [∀ a b : C, Preadditive (a ⟶ b)]

/-- The representatives of the classes of simple 1-morphisms meet every class. -/
theorem exists_iso_out {A B : C} (g : A ⟶ B) [Simple g] :
    ∃ x : SimpleHom A B, Nonempty (g ≅ x.1.out) := by
  let q := _root_.Quotient.mk (isIsomorphicSetoid (A ⟶ B)) g
  have h : Nonempty (q.out ≅ g) := _root_.Quotient.mk_out (s := isIsomorphicSetoid (A ⟶ B)) g
  obtain ⟨e⟩ := h
  exact ⟨⟨q, Simple.of_iso e⟩, ⟨e.symm⟩⟩

variable {k : Type w'} [Field k] [∀ a b : C, Linear k (a ⟶ b)] [LocallyLinear k C]
  [hC : IsFinitePresemisimple k C] [IsAlgClosed k] {A B : C}

include hC in
/-- In characteristic zero the multiplicity spaces in the two directions have one dimension. -/
theorem finrank_hom_comm [CharZero k] (u s : A ⟶ B) [Simple s] :
    Module.finrank k (u ⟶ s) = Module.finrank k (s ⟶ u) := by
  classical
  have := isPresemisimple_hom (k := k) A B
  obtain ⟨x, ⟨e⟩⟩ := exists_iso_out s
  obtain ⟨D⟩ := SimpleDecomposition.nonempty (s := fun x : SimpleHom A B => x.1.out)
    (fun g hg => exists_iso_out g) u
  have := x.2
  have := (hC.isFiniteSemisimple A B).2.1 u x.1.out
  have := (hC.isFiniteSemisimple A B).2.1 x.1.out u
  have hinj : ∀ i l : SimpleHom A B, Nonempty (i.1.out ≅ l.1.out) → i = l :=
    fun i l h => Subtype.ext (Quotient.out_equiv_out.1 h)
  have hsc : ∀ (i : SimpleHom A B) (φ : i.1.out ⟶ i.1.out), ∃ c : k, φ = c • 𝟙 i.1.out :=
    fun i φ => have := i.2; exists_eq_smul_id i.1.out φ
  have key : Module.finrank k (u ⟶ x.1.out) = Module.finrank k (x.1.out ⟶ u) := by
    refine Nat.cast_injective (R := k) (smul_left_injective k (id_nonzero x.1.out) ?_)
    change (_ : k) • 𝟙 x.1.out = _ • 𝟙 x.1.out
    rw [← LinearMap.trace_one k (u ⟶ x.1.out), ← LinearMap.trace_one k (x.1.out ⟶ u),
      D.trace_smul_eq_sum_hom_to (fun i => i.2) hinj hsc (fun i => 1) x,
      D.trace_smul_eq_sum_hom_from (fun i => i.2) hinj hsc (fun i => 1) x]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp
  rw [(Linear.homCongr k (Iso.refl u) e).finrank_eq, key,
    (Linear.homCongr k e (Iso.refl u)).finrank_eq]

variable [CharZero k] (P : PlanarPivotal C)

omit [CharZero k] in
include hC in
/-- The loop on the source of a compatible pair is the sum of the multiplicities of the simple
1-morphisms times their loops. -/
theorem endScalar_sourceLoop_eq_sum_finrank [Fintype (SimpleHom A B)] (hA : IsSimple A)
    {u : A ⟶ B} {u' : B ⟶ A} {β : Biadjunction u u'} (hβ : β.IsPivotal P) :
    endScalar k β.sourceLoop = ∑ x : SimpleHom A B,
      (Module.finrank k (u ⟶ x.1.out) : k) *
        endScalar k (P.biadjunction x.1.out).sourceLoop := by
  rw [endScalar_sourceLoop_eq_sum (fun x : SimpleHom A B => x.2)
    (fun i l h => Subtype.ext (Quotient.out_equiv_out.1 h))
    (fun g hg => exists_iso_out g) (fun x => P.biadjunction x.1.out) hA β]
  refine Finset.sum_congr rfl fun x _ => congrArg (· * _) ?_
  have := (hC.isFiniteSemisimple A B).2.1 u x.1.out
  rw [← LinearMap.trace_one k (u ⟶ x.1.out)]
  exact congrArg _ (LinearMap.ext fun φ => hβ.rotate_eq (P.isPivotal_biadjunction _) φ)

include hC in
/-- **The squared norm of a simple 1-endomorphism of a simple object is totally nonnegative.** -/
theorem exists_monic_aeval_loops (hA : IsSimple A) (x : SimpleHom A A) :
    ∃ p : Polynomial ℤ, p.Monic ∧
      Polynomial.aeval (endScalar k (P.biadjunction x.1.out).sourceLoop *
        endScalar k (P.biadjunction x.1.out).targetLoop) p = 0 ∧
      ∀ z : ℂ, Polynomial.aeval z p = 0 → ∃ r : ℝ, 0 ≤ r ∧ z = r := by
  classical
  have := (hC.isFiniteSemisimple A A).finite_simpleClasses
  have := Fintype.ofFinite (SimpleHom A A)
  let β := fun y : SimpleHom A A => P.biadjunction y.1.out
  have hβ : ∀ y, (β y).IsPivotal P := fun y => P.isPivotal_biadjunction _
  let N : Matrix (SimpleHom A A) (SimpleHom A A) ℤ :=
    fun j l => (Module.finrank k (x.1.out ≫ j.1.out ⟶ l.1.out) : ℤ)
  refine ⟨(N.transpose * N).charpoly, Matrix.charpoly_monic _, ?_,
    fun z hz => SquaredNorm.exists_nonneg_of_aeval_charpoly_eq_zero N z hz⟩
  rw [mul_comm]
  refine SquaredNorm.aeval_mul_charpoly_eq_zero N
    (fun j => endScalar k (β j).sourceLoop) (fun h => ?_) _ _ (fun j => ?_) fun l => ?_
  · have := x.2
    exact endScalar_sourceLoop_ne_zero (k := k) hA (β x) (congrFun h x)
  · have := endScalar_sourceLoop_eq_sum_finrank (k := k) P hA ((hβ x).comp (hβ j))
    rw [endScalar_sourceLoop_comp (k := k) hA (β x) (β j)] at this
    simp only [N, Int.cast_natCast]
    rw [mul_comm (endScalar k (β x).sourceLoop)]
    exact this.symm
  · have := endScalar_sourceLoop_eq_sum_finrank (k := k) P hA ((hβ x).symm.comp (hβ l))
    rw [endScalar_sourceLoop_comp (k := k) hA (β x).symm (β l),
      Biadjunction.sourceLoop_symm] at this
    simp only [N, Int.cast_natCast]
    rw [mul_comm (endScalar k (β x).targetLoop)]
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) this.symm
    have := j.2
    rw [finrank_hom_comm (k := k) (P.dual x.1.out ≫ l.1.out) j.1.out,
      ← (Adjunction.homEquivLinear k (β x).leftAdj j.1.out l.1.out).finrank_eq]

include hC P in
/-- **The dimension of a finite presemisimple 2-category with a planar pivotal structure is not
zero**, over an algebraically closed field of characteristic zero, if it has a simple object. -/
theorem dim_ne_zero (hne : ∃ X : C, IsSimple X) : Bicategory.dim C k ≠ 0 := by
  classical
  have : Finite (SimpleComponents C) := by
    have := hC.finite_equivalenceClasses
    have := hC.presemisimple.isLocallySemisimple
    let f : (Quot fun X Y : {X : C // IsSimple X} =>
        Nonempty (Bicategory.Equivalence X.1 Y.1)) → SimpleComponents C :=
      Quot.lift (fun X => Quot.mk _ X) fun X Y h => by
        obtain ⟨e⟩ := h
        refine Quot.sound ⟨e.hom, fun hz => X.2.1 ?_⟩
        refine (IsLocallyAdditive.isZeroObject_iff_isZero_id X.1).2 ?_
        exact (IsLocallyAdditive.isZero_comp_of_isZero_left hz e.inv).of_iso e.unit
    exact Finite.of_surjective f fun c => Quot.inductionOn c fun X => ⟨Quot.mk _ X, rfl⟩
  have := Fintype.ofFinite (SimpleComponents C)
  obtain ⟨X₀, hX₀⟩ := hne
  have : Nonempty (SimpleComponents C) := ⟨Quot.mk _ ⟨X₀, hX₀⟩⟩
  choose rep hrep using fun c : SimpleComponents C => Quot.exists_rep c
  have hfin : ∀ c, Finite (SimpleHom (rep c).1 (rep c).1) := fun c =>
    (hC.isFiniteSemisimple _ _).finite_simpleClasses
  let _ := fun c => Fintype.ofFinite (SimpleHom (rep c).1 (rep c).1)
  have : ∀ c, Nonempty (SimpleHom (rep c).1 (rep c).1) := fun c =>
    have := hC.presemisimple.simple_id_of_isSimple (rep c).2
    let ⟨x, _⟩ := exists_iso_out (𝟙 (rep c).1)
    ⟨x⟩
  have hdim : ∀ c, componentDim k c = ∑ x : SimpleHom (rep c).1 (rep c).1,
      endScalar k (P.biadjunction x.1.out).sourceLoop *
        endScalar k (P.biadjunction x.1.out).targetLoop := fun c => by
    conv_lhs => rw [← hrep c]
    rw [componentDim_mk, homDim_eq_sum_loops fun x => P.biadjunction x.1.out]
  rw [Bicategory.dim, finsum_eq_sum_of_fintype, Finset.sum_congr rfl fun c _ => by rw [hdim c]]
  refine SquaredNorm.sum_inv_sum_ne_zero_of_nonneg_roots _ (fun c x => ?_)
    fun c x => exists_monic_aeval_loops P (rep c).2 x
  have := x.2
  have := simple_of_biadjunction (k := k) (P.biadjunction x.1.out)
  exact mul_ne_zero (endScalar_sourceLoop_ne_zero (rep c).2 _)
    (endScalar_sourceLoop_ne_zero (rep c).2 (P.biadjunction x.1.out).symm)

end CategoryTheory.Bicategory.IsFinitePresemisimple
