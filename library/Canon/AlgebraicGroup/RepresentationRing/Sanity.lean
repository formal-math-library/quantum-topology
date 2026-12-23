/-
Tests of the representation ring of an affine algebraic group.
-/
import Canon.AlgebraicGroup.RepresentationRing
import Canon.Lemmas.Comodule.Simple
import Canon.Lemmas.Grothendieck.ClassIso
import Canon.Lemmas.Hecke.Seminormal.AdmissibleField
import Canon.Lemmas.KazhdanWenzl.IsTensor
import Canon.Lemmas.KazhdanWenzl.WordPieriLR
import Canon.Lemmas.KazhdanWenzl.WordSemisimple
import Canon.QuantumGroup.OqSL.Sanity
import Canon.QuantumGroup.OqSL.VectorComodule.Sanity

/-!
# Tests of the representation ring

* The operations: the class of a direct sum is the sum of the classes (`mk_prod`), the class of a
  tensor product is the product (`mk_tensor`), the trivial representation has the class `1`
  (`mk_unit`), the zero representation the class `0` (`mk_zero`); isomorphic representations
  have the same class, and more generally the class of an extension is the sum of the classes of
  its ends (`mk_shortExact`).
* The ring is commutative (`mul_comm`), every element is a difference of two classes
  (`exists_eq_mk_sub_mk`), and the classes of the irreducible representations span it
  (`span_simple`).
* The dimension is a ring homomorphism to `ℤ` (`dim`, the value of the character at the
  identity); so the ring is not zero and the class of a representation that is not zero is not
  zero.
* The source's setting: if the representations are completely reducible, over an algebraically
  closed field, then two representations with the same class are isomorphic
  (`mk_eq_mk_iff`), so that the ring is the group of differences of isomorphism classes under
  the direct sum.
* The trivial group: the dimension is an isomorphism of its representation ring with `ℤ`
  (`dim_bijective_self`).
* The group `SL_n`, with the coordinate ring `O_1(SL_n)`: the vector representation has
  dimension `n` and its class is not the integer `n` when `n ≥ 2` (`mk_vector_ne_natCast`),
  representations are determined by their classes (`SLn.mk_eq_mk_iff`), and the classes of the
  representations of the Young diagrams multiply by the Littlewood–Richardson rule
  (`SLn.mk_young_mul`).
-/

namespace AlgebraicGroup.RepresentationRing

universe u v

open CategoryTheory MonoidalCategory TensorProduct

section General

variable {E : Type u} [Field E] {O : Type v} [CommRing O] [HopfAlgebra E O]

/-- Isomorphic representations have the same class. -/
theorem mk_eq_of_iso {M N : FDComod E O} (e : M ≅ N) : mk M = mk N :=
  TensorCat.GrothendieckRing.mk_eq_of_iso e

/-- The class of a direct sum is the sum of the classes. -/
theorem mk_prod (M N : FDComod E O) : mk (FDComod.prod M N) = mk M + mk N :=
  FDComod.mk_prod M N

/-- The class of a tensor product is the product of the classes. -/
theorem mk_tensor (M N : FDComod E O) : mk (M ⊗ N) = mk M * mk N :=
  TensorCat.GrothendieckRing.mk_tensor M N

/-- The class of the trivial representation on the ground field is the identity. -/
theorem mk_unit : mk (𝟙_ (FDComod E O)) = 1 :=
  TensorCat.GrothendieckRing.mk_unit

/-- The class of the zero representation is zero. -/
theorem mk_zero : mk (FDComod.zero E O) = 0 :=
  FDComod.mk_zero

/-- The class of the middle term of a short exact sequence of representations is the sum of the
classes of its ends, whether the sequence splits or not. -/
theorem mk_shortExact {S : ShortComplex (FDComod E O)} (hS : S.ShortExact) :
    mk S.X₂ = mk S.X₁ + mk S.X₃ :=
  TensorCat.GrothendieckRing.mk_shortExact hS

/-- The representation ring is commutative. -/
theorem mul_comm (x y : RepresentationRing E O) : x * y = y * x :=
  FDComod.grothendieckRing_mul_comm (fun a b => _root_.mul_comm a b) x y

/-- Every element of the representation ring is the difference of the classes of two
representations. -/
theorem exists_eq_mk_sub_mk (x : RepresentationRing E O) :
    ∃ M N : FDComod E O, x = mk M - mk N := by
  induction x using TensorCat.GrothendieckRing.induction_on with
  | h_mk M => exact ⟨M, FDComod.zero E O, by rw [mk_zero, sub_zero]; rfl⟩
  | h_add x y hx hy =>
    obtain ⟨M, N, rfl⟩ := hx
    obtain ⟨M', N', rfl⟩ := hy
    exact ⟨FDComod.prod M M', FDComod.prod N N', by rw [mk_prod, mk_prod]; abel⟩
  | h_neg x hx =>
    obtain ⟨M, N, rfl⟩ := hx
    exact ⟨N, M, by abel⟩

/-- The classes of the irreducible representations span the representation ring. -/
theorem span_simple :
    Submodule.span ℤ {x : RepresentationRing E O | ∃ M : FDComod E O, Simple M ∧ x = mk M} = ⊤ :=
  FDComod.span_simpleClasses

/-- The dimension, the value of the character at the identity, as a ring homomorphism from the
representation ring to the integers. -/
noncomputable def dim : RepresentationRing E O →+* ℤ :=
  FDComod.finrankHom

/-- The dimension of the class of a representation is the dimension of its space. -/
theorem dim_mk (M : FDComod E O) : dim (mk M) = Module.finrank E M :=
  FDComod.finrankHom_mk M

/-- The representation ring is not the zero ring. -/
theorem one_ne_zero : (1 : RepresentationRing E O) ≠ 0 := fun h => by
  have h1 := congrArg dim h
  rw [map_one, map_zero] at h1
  exact _root_.one_ne_zero h1

/-- The class of a representation on a space that is not zero is not zero. -/
theorem mk_ne_zero (M : FDComod E O) (h : Module.finrank E M ≠ 0) : mk M ≠ 0 :=
  FDComod.mk_ne_zero M h

/-- The class of a representation of dimension at least two is not invertible. -/
theorem not_isUnit_mk (M : FDComod E O) (h : 2 ≤ Module.finrank E M) : ¬ IsUnit (mk M) :=
  fun hu => by
    have h1 := (hu.map dim)
    rw [dim_mk, Int.isUnit_iff] at h1
    omega

/-- The source's setting: when the representations are completely reducible, over an
algebraically closed field, two representations have the same class exactly when they are
isomorphic. -/
theorem mk_eq_mk_iff [IsAlgClosed E] [TensorCat.IsMultitensor E (FDComod E O)]
    [TensorCat.IsSemisimple (FDComod E O)] {M N : FDComod E O} :
    mk M = mk N ↔ Nonempty (M ≅ N) :=
  ⟨fun h => TensorCat.GrothendieckRing.nonempty_iso_of_mk_eq E h, fun ⟨e⟩ => mk_eq_of_iso e⟩

end General

/-! ### The trivial group -/

section Trivial

variable {E : Type u} [Field E]

/-- A representation of the trivial group, whose coordinate ring is the ground field, is a
vector space with the coaction `v ↦ v ⊗ 1`. -/
theorem coact_self (M : FDComod E E) : M.coact = (TensorProduct.mk E M E).flip 1 := by
  have h := M.counit
  have hε : (Coalgebra.counit (R := E) (A := E)) = LinearMap.id := rfl
  rwa [hε, LinearMap.lTensor_id, LinearMap.id_comp] at h

/-- The representation ring of the trivial group is the ring of integers: the dimension is an
isomorphism. -/
theorem dim_bijective_self : Function.Bijective (dim : RepresentationRing E E → ℤ) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun z => ⟨z, map_intCast _ z⟩⟩
  obtain ⟨M, N, rfl⟩ := exists_eq_mk_sub_mk x
  rw [map_sub, dim_mk, dim_mk, sub_eq_zero, Nat.cast_inj] at hx
  rw [sub_eq_zero]
  refine mk_eq_of_iso (FDComod.isoOfLinearEquiv (LinearEquiv.ofFinrankEq M N hx) ?_)
  rw [coact_self, coact_self]
  ext v
  simp

end Trivial

/-! ### The group `SL_n` -/

section SLn

open QuantumGroup QuantumGroup.OqSL HeckeAlgebraB HeckeAlgebraB.ContentRep YoungDiagram
  KazhdanWenzl

variable {E : Type u} [Field E] {n : ℕ}

/-- The coordinate ring of `SL_n`, the algebra `O_q(SL_n)` at `q = 1`, as a commutative ring. -/
noncomputable local instance instCommRingSLn : CommRing (OqSL E 1 n).1 :=
  { (inferInstance : Ring (OqSL E 1 n).1) with mul_comm := OqSL.Sanity.mul_comm_of_one }

/-- The vector representation of `SL_n` has dimension `n`. -/
theorem dim_mk_vector : dim (mk (vectorComodule (1 : Eˣ) n)) = n := by
  rw [dim_mk, VectorComoduleSanity.finrank_vectorComodule]

variable [CharZero E]

/-- The representations of `SL_n` in characteristic zero are completely reducible. -/
theorem SLn.isSemisimple : TensorCat.IsSemisimple (FDComod E (OqSL E 1 n).1) :=
  OqSL.isSemisimple_fdComod 1 n (admissible_sq_of_sq_eq_one 1 (one_pow 2))

/-- Two representations of `SL_n` over an algebraically closed field of characteristic zero have
the same class exactly when they are isomorphic. -/
theorem SLn.mk_eq_mk_iff [IsAlgClosed E] {M N : FDComod E (OqSL E 1 n).1} :
    mk M = mk N ↔ Nonempty (M ≅ N) := by
  have : TensorCat.IsTensor E (FDComod E (OqSL E 1 n).1) := OqSL.isTensor 1 n
  have : TensorCat.IsSemisimple (FDComod E (OqSL E 1 n).1) := SLn.isSemisimple
  exact RepresentationRing.mk_eq_mk_iff

/-- The class of the vector representation of `SL_n`, for `n ≥ 2`, is not the integer `n`: the
class records more than the dimension. -/
theorem mk_vector_ne_natCast (hn : 2 ≤ n) :
    mk (vectorComodule (1 : Eˣ) n) ≠ (n : RepresentationRing E (OqSL E 1 n).1) := by
  have : NeZero n := ⟨by omega⟩
  have : TensorCat.IsTensor E (FDComod E (OqSL E 1 n).1) := OqSL.isTensor 1 n
  have : TensorCat.IsSemisimple (FDComod E (OqSL E 1 n).1) := SLn.isSemisimple
  have hV : Simple (vectorComodule (1 : Eˣ) n) := VectorComoduleSanity.simple_one n
  obtain ⟨m₀, hm₀⟩ := TensorCat.GrothendieckRing.exists_addMonoidHom_finrank_hom E
    (vectorComodule (1 : Eˣ) n)
  let m : RepresentationRing E (OqSL E 1 n).1 →+ ℤ := m₀
  have hm : ∀ Y : FDComod E (OqSL E 1 n).1,
      m (mk Y) = (Module.finrank E (vectorComodule (1 : Eˣ) n ⟶ Y) : ℤ) := hm₀
  intro h
  have h1 := congrArg m h
  -- no nonzero map from the vector representation to the trivial one
  have h0 : ∀ f : vectorComodule (1 : Eˣ) n ⟶ 𝟙_ (FDComod E (OqSL E 1 n).1), f = 0 := by
    intro f
    by_contra hf
    have := isIso_of_hom_simple hf
    have h2 := FDComod.finrank_eq_of_iso (asIso f)
    rw [VectorComoduleSanity.finrank_vectorComodule, FDComod.finrank_tensorUnit] at h2
    omega
  have h3 : Module.finrank E (vectorComodule (1 : Eˣ) n ⟶ 𝟙_ (FDComod E (OqSL E 1 n).1)) = 0 := by
    have : Subsingleton (vectorComodule (1 : Eˣ) n ⟶ 𝟙_ (FDComod E (OqSL E 1 n).1)) :=
      ⟨fun f g => (h0 f).trans (h0 g).symm⟩
    exact Module.finrank_zero_of_subsingleton
  have h4 : m (n : RepresentationRing E (OqSL E 1 n).1) = 0 := by
    have h5 : (n : RepresentationRing E (OqSL E 1 n).1) =
        n • mk (𝟙_ (FDComod E (OqSL E 1 n).1)) := by
      rw [mk_unit, nsmul_eq_mul, mul_one]
    rw [h5, map_nsmul, hm, h3, Nat.cast_zero, smul_zero]
  have h6 : m (mk (vectorComodule (1 : Eˣ) n)) ≠ 0 := by
    rw [hm]
    have hfin : Module.Finite E (vectorComodule (1 : Eˣ) n ⟶ vectorComodule (1 : Eˣ) n) :=
      TensorCat.IsLocallyFinite.finite_hom _ _
    have hpos : 0 < Module.finrank E (vectorComodule (1 : Eˣ) n ⟶ vectorComodule (1 : Eˣ) n) :=
      Module.finrank_pos_iff_exists_ne_zero.2 ⟨𝟙 _, id_nonzero _⟩
    exact_mod_cast hpos.ne'
  exact h6 (h1.trans h4)

/-- **The Littlewood–Richardson rule** in the representation ring of `SL_n`: the product of the
classes of the representations of two Young diagrams `l` and `μ` with at most `n` rows, the
images of the diagonal matrix units of the Hecke algebra on the tensor powers of the vector
representation, is the sum of the classes of the representations of the diagrams `ν` with at
most `n` rows, with the Littlewood–Richardson numbers as multiplicities. -/
theorem SLn.mk_young_mul {a b : ℕ} (l : YDn n a) (μ : YDn n b) :
    mk ((wordPieri (1 : Eˣ) n (admissible_sq_of_sq_eq_one 1 (one_pow 2))).T a l) *
        mk ((wordPieri (1 : Eˣ) n (admissible_sq_of_sq_eq_one 1 (one_pow 2))).T b μ) =
      ∑ ν : YDn n (a + b), lrNumber l.1 μ.1 ν.1 •
        mk ((wordPieri (1 : Eˣ) n (admissible_sq_of_sq_eq_one 1 (one_pow 2))).T (a + b) ν) := by
  rw [← mk_tensor]
  exact mk_wordPieri_tensor 1 (admissible_sq_of_sq_eq_one 1 (one_pow 2)) l μ

end SLn

end AlgebraicGroup.RepresentationRing
