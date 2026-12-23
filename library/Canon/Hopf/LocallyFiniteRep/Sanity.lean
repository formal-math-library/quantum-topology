import Canon.Hopf.LocallyFiniteRep
import Canon.Hopf.FDRep.Tensor
import Canon.Lemmas.Hopf.SweedlerRep
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Tests for the category of locally finite representations

The objects are the left modules each of whose vectors lies in a finite-dimensional submodule;
equivalently, each vector generates a finite-dimensional submodule.  Finite-dimensional
representations are objects, and they are exactly the objects whose space is
finite-dimensional; over a finite-dimensional algebra every representation is an object.  Over
the ground field every vector space is an object, so that objects of infinite dimension exist,
and so is the polynomial ring on which the variable acts as the derivative.  The polynomial
ring acting on itself by multiplication is not locally finite.  The morphisms are the linear
maps which commute with the action.

For a bialgebra the action on a tensor product goes through the coproduct, first leg on the
first factor, and the unit object is the ground field with the action through the counit.  The
examples are representations of Sweedler's four-dimensional Hopf algebra, whose coproduct is
not cocommutative: there the order of the two legs is visible, and the flip of the two factors
is not a morphism.
-/

namespace Hopf

namespace LocFinRep

namespace Sanity

universe u v

open CategoryTheory TensorProduct

section LocallyFinite

variable {k : Type*} {A : Type*} [Field k] [Ring A] [Algebra k A] {V : Type*} [AddCommGroup V]
  [Module k V] {W : Type*} [AddCommGroup W] [Module k W]

/-- Property. A representation is locally finite if and only if every vector generates a
finite-dimensional subrepresentation: the span of the vectors `a • v`, with `a` in the algebra,
is finite-dimensional. -/
theorem isLocallyFiniteRep_iff_finite_span (ρ : A →ₐ[k] Module.End k V) :
    IsLocallyFiniteRep ρ ↔
      ∀ v : V, Module.Finite k (Submodule.span k (Set.range fun a : A => ρ a v)) := by
  constructor
  · intro h v
    obtain ⟨U, hv, hU, hUs⟩ := h v
    have hle : Submodule.span k (Set.range fun a : A => ρ a v) ≤ U :=
      Submodule.span_le.2 (by rintro _ ⟨a, rfl⟩; exact hUs a v hv)
    exact Submodule.finiteDimensional_of_le hle
  · intro h v
    refine ⟨Submodule.span k (Set.range fun a : A => ρ a v),
      Submodule.subset_span ⟨1, by simp⟩, h v, fun a u hu => ?_⟩
    induction hu using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨b, rfl⟩ := hx
      exact Submodule.subset_span ⟨a * b, by simp [map_mul]⟩
    | zero => simp
    | add x y _ _ hx hy =>
      rw [map_add]
      exact add_mem hx hy
    | smul c x _ hx =>
      rw [map_smul]
      exact Submodule.smul_mem _ c hx

/-- Property. Over a finite-dimensional algebra every representation is locally finite: a
vector `v` lies in the image of the algebra under `a ↦ a • v`. -/
theorem isLocallyFiniteRep_of_finite_algebra [Module.Finite k A] (ρ : A →ₐ[k] Module.End k V) :
    IsLocallyFiniteRep ρ := by
  intro v
  refine ⟨LinearMap.range ((LinearMap.applyₗ v).comp ρ.toLinearMap), ⟨1, by simp⟩,
    Module.Finite.range _, fun a u hu => ?_⟩
  obtain ⟨b, rfl⟩ := hu
  exact ⟨a * b, by simp [map_mul]⟩

/-- Property. A subrepresentation of a locally finite representation is locally finite: the
source of an injective homomorphism into a locally finite representation is one. -/
theorem isLocallyFiniteRep_of_injective {ρ : A →ₐ[k] Module.End k V}
    {σ : A →ₐ[k] Module.End k W} (hσ : IsLocallyFiniteRep σ) {f : V →ₗ[k] W}
    (hf : IsRepHom ρ σ f) (hi : Function.Injective f) : IsLocallyFiniteRep ρ := by
  intro v
  obtain ⟨U, hv, hU, hUs⟩ := hσ (f v)
  refine ⟨U.comap f, hv, ?_, fun a u hu => ?_⟩
  · exact Module.Finite.of_injective (f.restrict fun x hx => hx) fun x y hxy =>
      Subtype.ext (hi (congrArg Subtype.val hxy))
  · change f (ρ a u) ∈ U
    rw [hf.apply a u]
    exact hUs a (f u) hu

/-- Property. A representation which is isomorphic to a locally finite one is locally
finite. -/
theorem isLocallyFiniteRep_congr {ρ : A →ₐ[k] Module.End k V} {σ : A →ₐ[k] Module.End k W}
    (e : V ≃ₗ[k] W) (he : IsRepHom ρ σ e.toLinearMap) :
    IsLocallyFiniteRep ρ ↔ IsLocallyFiniteRep σ :=
  ⟨fun h => h.of_surjective he e.surjective, fun h => h.of_surjective he.symm e.symm.surjective⟩

end LocallyFinite

section Module

variable {k : Type u} {A : Type v} [Field k] [Ring A] [Algebra k A]

/-- Widening test. The objects are the locally finite left `A`-modules of the source: every
object carries an `A`-module structure, compatible with that of `k`, whose scalar
multiplication is the action, and in it every vector lies in an `A`-submodule of finite
dimension over `k`. -/
theorem exists_module_smul_eq (M : Obj k A) :
    ∃ (_ : Module A M.V) (_ : IsScalarTower k A M.V),
      (∀ (a : A) (v : M.V), a • v = M.ρ a v) ∧
        ∀ v : M.V, ∃ N : Submodule A M.V, v ∈ N ∧ Module.Finite k N := by
  let _ : Module A M.V := Module.compHom M.V M.ρ.toRingHom
  have hst : IsScalarTower k A M.V := ⟨fun c a v => by
    change M.ρ (c • a) v = c • M.ρ a v
    rw [map_smul, LinearMap.smul_apply]⟩
  refine ⟨inferInstance, hst, fun a v => rfl, fun v => ?_⟩
  obtain ⟨U, hv, hU, hUs⟩ := M.locallyFinite v
  exact ⟨{ U with smul_mem' := fun a u hu => hUs a u hu }, hv, hU⟩

/-- Widening test, converse. A left `A`-module with compatible scalars in which every vector
lies in an `A`-submodule of finite dimension over `k` is the space of an object whose action is
the scalar multiplication. -/
theorem exists_of_module (V : Type u) [AddCommGroup V] [Module k V] [Module A V]
    [IsScalarTower k A V] (h : ∀ v : V, ∃ N : Submodule A V, v ∈ N ∧ Module.Finite k N) :
    ∃ M : Obj k A, ∃ e : M.V ≃ₗ[k] V, ∀ (a : A) (v : M.V), e (M.ρ a v) = a • e v := by
  have : SMulCommClass A k V := IsScalarTower.to_smulCommClass'
  refine ⟨⟨V, Algebra.lsmul k k V, fun v => ?_⟩, LinearEquiv.refl k V, fun a v => rfl⟩
  obtain ⟨N, hv, hN⟩ := h v
  exact ⟨N.restrictScalars k, hv, hN, fun a u hu => N.smul_mem a hu⟩

/-- Property. A morphism commutes with the action, elementwise. -/
theorem hom_apply_ρ {M N : Obj k A} (f : category.Hom M N) (a : A) (v : M.V) :
    f.1 (M.ρ a v) = N.ρ a (f.1 v) :=
  f.2.apply a v

/-- Property. The morphisms from `M` to `N` are exactly the linear maps which commute with the
action of every element: all the `A`-linear maps. -/
theorem exists_hom_iff {M N : Obj k A} (f : M.V →ₗ[k] N.V) :
    (∃ F : category.Hom M N, F.1 = f) ↔ ∀ (a : A) (v : M.V), f (M.ρ a v) = N.ρ a (f v) := by
  constructor
  · rintro ⟨F, rfl⟩ a v
    exact F.2.apply a v
  · intro h
    exact ⟨⟨f, fun a => LinearMap.ext fun v => h a v⟩, rfl⟩

/-- Property. Composition of morphisms is composition of maps, in the order of the arrows. -/
theorem comp_val_apply {M N P : Obj k A} (f : M ⟶ N) (g : N ⟶ P) (v : M.V) :
    (category.comp f g).1 v = g.1 (f.1 v) := rfl

/-- Property. The linear structure on morphisms is that of linear maps. -/
theorem smul_add_val {M N : Obj k A} (c : k) (f g : M ⟶ N) :
    (c • f + g).1 = c • f.1 + g.1 := rfl

/-- Property. An isomorphism of the category is a bijective morphism. -/
theorem isIso_iff_bijective {M N : Obj k A} (f : M ⟶ N) :
    IsIso f ↔ Function.Bijective f.1 := by
  constructor
  · intro h
    have h1 : (inv f).1 ∘ₗ f.1 = LinearMap.id := congrArg Subtype.val (IsIso.hom_inv_id f)
    have h2 : f.1 ∘ₗ (inv f).1 = LinearMap.id := congrArg Subtype.val (IsIso.inv_hom_id f)
    exact ⟨Function.LeftInverse.injective (LinearMap.congr_fun h1),
      Function.RightInverse.surjective (LinearMap.congr_fun h2)⟩
  · intro h
    have hf : (isoOfLinearEquiv (LinearEquiv.ofBijective f.1 h) f.2).hom = f := hom_ext rfl
    rw [← hf]
    infer_instance

end Module

section FiniteDimensional

variable {k : Type u} {A : Type v} [Field k] [Ring A] [Algebra k A]

/-- A finite-dimensional representation as an object of the category of locally finite
representations. -/
abbrev ofFDRep (M : FDRep k A) : Obj k A where
  V := M.V
  ρ := M.ρ
  locallyFinite := IsLocallyFiniteRep.of_finite M.ρ

variable (k A) in
/-- The inclusion of the category of finite-dimensional representations. -/
def ofFDRepFunctor : FDRep k A ⥤ Obj k A where
  obj := ofFDRep
  map f := ⟨f.1, f.2⟩

/-- Link. Between two finite-dimensional representations the two categories have the same
morphisms: the inclusion functor is bijective on morphisms. -/
theorem ofFDRepFunctor_map_bijective (M N : FDRep k A) :
    Function.Bijective ((ofFDRepFunctor k A).map : (M ⟶ N) → _) :=
  ⟨fun _ _ h => FDRep.hom_ext (congrArg Subtype.val h), fun f => ⟨⟨f.1, f.2⟩, rfl⟩⟩

/-- Link. The objects which are isomorphic to a finite-dimensional representation are exactly
those whose space is finite-dimensional. -/
theorem exists_iso_ofFDRep_iff (M : Obj k A) :
    (∃ N : FDRep k A, Nonempty ((ofFDRepFunctor k A).obj N ≅ M)) ↔ Module.Finite k M.V := by
  constructor
  · rintro ⟨N, ⟨e⟩⟩
    have : Module.Finite k ((ofFDRepFunctor k A).obj N).V := N.finite
    exact Module.Finite.equiv
      (LinearEquiv.ofBijective e.hom.1 ((isIso_iff_bijective e.hom).1 inferInstance))
  · intro h
    exact ⟨⟨M.V, M.ρ⟩, ⟨Iso.refl _⟩⟩

end FiniteDimensional

section GroundField

variable {k : Type u} [Field k]

/-- Example. Over the ground field itself every representation is the scalar multiplication of
its space. -/
theorem groundField_ρ_apply (M : Obj k k) (c : k) (v : M.V) : M.ρ c v = c • v := by
  have h : M.ρ c = c • (1 : Module.End k M.V) := by
    rw [← map_one M.ρ, ← map_smul, smul_eq_mul, mul_one]
  rw [h]
  rfl

/-- Example. Over the ground field every vector space is the space of an object: each vector
spans an invariant line. -/
theorem groundField_exists (V : Type u) [AddCommGroup V] [Module k V] :
    ∃ M : Obj k k, Nonempty (M.V ≃ₗ[k] V) := by
  obtain ⟨M, e, -⟩ := exists_of_module (k := k) (A := k) V fun v =>
    ⟨Submodule.span k {v}, Submodule.mem_span_singleton_self v, inferInstance⟩
  exact ⟨M, ⟨e⟩⟩

/-- Example. Over the ground field every linear map between the spaces of two objects is a
morphism: the category is that of all vector spaces. -/
theorem groundField_exists_hom (M N : Obj k k) (f : M.V →ₗ[k] N.V) :
    ∃ F : category.Hom M N, F.1 = f :=
  (exists_hom_iff f).2 fun c v => by
    rw [groundField_ρ_apply, groundField_ρ_apply, map_smul]

/-- Example. The polynomial ring, which is not finite-dimensional, is the space of an object:
the objects are not all finite-dimensional. -/
theorem exists_polynomial : ∃ M : Obj k k, Nonempty (M.V ≃ₗ[k] Polynomial k) :=
  groundField_exists (Polynomial k)

end GroundField

section Polynomial

variable {k : Type u} [Field k]

/-- Non-example. The polynomial ring acting on itself by multiplication is not locally finite:
the submodule which the constant polynomial `1` generates is the whole ring, which is not
finite-dimensional. -/
theorem not_isLocallyFiniteRep_lmul_polynomial :
    ¬ IsLocallyFiniteRep (Algebra.lmul k (Polynomial k)) := by
  intro h
  obtain ⟨U, h1, hU, hUs⟩ := h 1
  have htop : U = ⊤ := Submodule.eq_top_iff'.2 fun p => by simpa using hUs p 1 h1
  exact Polynomial.not_finite (Module.Finite.equiv (LinearEquiv.ofTop U htop))

/-- Non-example. No object of the category is isomorphic to the polynomial ring acting on
itself by multiplication. -/
theorem not_exists_regular_polynomial :
    ¬ ∃ M : Obj k (Polynomial k), ∃ e : M.V ≃ₗ[k] Polynomial k,
      IsRepHom M.ρ (Algebra.lmul k (Polynomial k)) e.toLinearMap := by
  rintro ⟨M, e, he⟩
  exact not_isLocallyFiniteRep_lmul_polynomial (M.locallyFinite.of_surjective he e.surjective)

/-- Property. A module over the polynomial ring, on which the variable acts as the
endomorphism `N`, is locally finite if and only if every vector lies in a finite-dimensional
subspace which `N` preserves. -/
theorem isLocallyFiniteRep_aeval_iff {V : Type*} [AddCommGroup V] [Module k V]
    (N : Module.End k V) :
    IsLocallyFiniteRep (Polynomial.aeval N) ↔
      ∀ v : V, ∃ U : Submodule k V, v ∈ U ∧ Module.Finite k U ∧ ∀ u ∈ U, N u ∈ U := by
  constructor
  · intro h v
    obtain ⟨U, hv, hU, hUs⟩ := h v
    exact ⟨U, hv, hU, fun u hu => by simpa using hUs Polynomial.X u hu⟩
  · intro h v
    obtain ⟨U, hv, hU, hUs⟩ := h v
    exact ⟨U, hv, hU, fun p u hu =>
      Polynomial.aeval_apply_smul_mem_of_le_comap hu p N fun x hx => hUs x hx⟩

/-- Example. The polynomial ring on which the variable acts as the derivative is locally
finite: a polynomial lies in the finite-dimensional space of the polynomials of degree at most
its own, which the derivative preserves. -/
theorem isLocallyFiniteRep_aeval_derivative :
    IsLocallyFiniteRep
      (Polynomial.aeval (Polynomial.derivative : Module.End k (Polynomial k))) := by
  refine (isLocallyFiniteRep_aeval_iff _).2 fun p =>
    ⟨Polynomial.degreeLT k (p.natDegree + 1), ?_, ?_, fun u hu => ?_⟩
  · rw [Polynomial.mem_degreeLT]
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree (by exact_mod_cast Nat.lt_succ_self _)
  · exact Module.Finite.equiv (Polynomial.degreeLTEquiv k _).symm
  · rw [Polynomial.mem_degreeLT] at hu ⊢
    exact lt_of_le_of_lt Polynomial.degree_derivative_le hu

variable (k) in
/-- The polynomial ring as a module over itself on which the variable acts as the
derivative. -/
noncomputable abbrev derivativeRep : Obj k (Polynomial k) where
  V := Polynomial k
  ρ := Polynomial.aeval (Polynomial.derivative : Module.End k (Polynomial k))
  locallyFinite := isLocallyFiniteRep_aeval_derivative

/-- Example. On the object `derivativeRep` the variable acts as the derivative. -/
theorem derivativeRep_ρ_X (p : Polynomial k) :
    (derivativeRep k).ρ Polynomial.X p = Polynomial.derivative p := by
  change Polynomial.aeval (Polynomial.derivative : Module.End k (Polynomial k)) Polynomial.X p
    = _
  rw [Polynomial.aeval_X]

/-- Example. The object `derivativeRep` is not finite-dimensional. -/
theorem derivativeRep_not_finite : ¬ Module.Finite k (derivativeRep k).V :=
  Polynomial.not_finite

variable (k) in
/-- The one-dimensional representation of the polynomial ring on which the variable acts as
the scalar `c`. -/
noncomputable abbrev evalRep (c : k) : Obj k (Polynomial k) where
  V := k
  ρ := (Algebra.lmul k k).comp (Polynomial.aeval c)
  locallyFinite := IsLocallyFiniteRep.of_finite _

/-- Non-example. There is no morphism other than zero between the one-dimensional
representations of the polynomial ring at two different scalars. -/
theorem evalRep_hom_eq_zero {c d : k} (h : c ≠ d) (f : evalRep k c ⟶ evalRep k d) : f = 0 := by
  apply hom_ext
  have h1 : f.1 (Polynomial.aeval c (Polynomial.X : Polynomial k) * 1) =
      Polynomial.aeval d (Polynomial.X : Polynomial k) * f.1 1 := f.2.apply Polynomial.X 1
  rw [Polynomial.aeval_X, Polynomial.aeval_X, mul_one] at h1
  have h2 : f.1 c = c * f.1 1 := by
    rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  have h3 : f.1 1 = 0 := by
    have h4 : (c - d) * f.1 1 = 0 := by rw [sub_mul, ← h2, h1, sub_self]
    exact (mul_eq_zero.1 h4).resolve_left (sub_ne_zero.2 h)
  exact LinearMap.ext_ring h3

/-- Non-example. The identity of the ground field is not a morphism between the
one-dimensional representations of the polynomial ring at two different scalars: a linear map
which does not commute with the action is not a morphism. -/
theorem evalRep_id_not_hom {c d : k} (h : c ≠ d) :
    ¬ ∃ F : evalRep k c ⟶ evalRep k d, F.1 = LinearMap.id := by
  rintro ⟨F, hF⟩
  have h0 : F.1 (1 : k) = 0 := by
    rw [evalRep_hom_eq_zero h F]
    rfl
  rw [hF] at h0
  exact one_ne_zero h0

end Polynomial

section Bialgebra

variable {k : Type u} {A : Type v} [Field k] [Ring A] [Bialgebra k A]

/-- Value. An element acts on a tensor product through its coproduct, the first leg on the
first factor: if `Δ a = ∑ xᵢ ⊗ yᵢ`, then `a • (m ⊗ n) = ∑ xᵢ • m ⊗ yᵢ • n`. -/
theorem tensorObj_ρ_tmul {ι : Type*} (s : Finset ι) (x y : ι → A) {a : A}
    (ha : Coalgebra.comul (R := k) a = ∑ i ∈ s, x i ⊗ₜ[k] y i) (M N : Obj k A) (m : M.V)
    (n : N.V) :
    (monoidalCategory.tensorObj M N).ρ a (m ⊗ₜ[k] n) =
      ∑ i ∈ s, M.ρ (x i) m ⊗ₜ[k] N.ρ (y i) n := by
  change tensorRep M.ρ N.ρ a (m ⊗ₜ[k] n) = _
  rw [tensorRep_apply, ha, map_sum, map_sum, LinearMap.sum_apply]
  rfl

/-- Value. A group-like element acts on a tensor product diagonally. -/
theorem tensorObj_ρ_of_isGroupLikeElem {g : A} (hg : IsGroupLikeElem k g) (M N : Obj k A)
    (m : M.V) (n : N.V) :
    (monoidalCategory.tensorObj M N).ρ g (m ⊗ₜ[k] n) = M.ρ g m ⊗ₜ[k] N.ρ g n := by
  change tensorRep M.ρ N.ρ g (m ⊗ₜ[k] n) = _
  rw [tensorRep_of_isGroupLikeElem M.ρ N.ρ hg]
  rfl

/-- Value. The unit object is the ground field, on which an element acts as multiplication by
its counit. -/
theorem tensorUnit_ρ_apply (a : A) (c : k) :
    (monoidalCategory.tensorUnit : Obj k A).ρ a c = Coalgebra.counit (R := k) a * c :=
  rfl

/-- Value. The tensor product of two morphisms acts factor by factor. -/
theorem tensorHom_val_tmul {M N M' N' : Obj k A} (f : M ⟶ M') (g : N ⟶ N') (m : M.V)
    (n : N.V) : (monoidalCategory.tensorHom f g).1 (m ⊗ₜ[k] n) = f.1 m ⊗ₜ[k] g.1 n :=
  rfl

/-- Value. Whiskering a morphism on the left applies it to the second factor. -/
theorem whiskerLeft_val_tmul (M : Obj k A) {N N' : Obj k A} (g : N ⟶ N') (m : M.V)
    (n : N.V) : (monoidalCategory.whiskerLeft M g).1 (m ⊗ₜ[k] n) = m ⊗ₜ[k] g.1 n :=
  rfl

/-- Value. Whiskering a morphism on the right applies it to the first factor. -/
theorem whiskerRight_val_tmul {M M' : Obj k A} (f : M ⟶ M') (N : Obj k A) (m : M.V)
    (n : N.V) : (monoidalCategory.whiskerRight f N).1 (m ⊗ₜ[k] n) = f.1 m ⊗ₜ[k] n :=
  rfl

/-- Value. The associativity isomorphism moves the brackets. -/
theorem associator_hom_val_tmul (M N P : Obj k A) (m : M.V) (n : N.V) (p : P.V) :
    (monoidalCategory.associator M N P).hom.1 ((m ⊗ₜ[k] n) ⊗ₜ[k] p) = m ⊗ₜ[k] (n ⊗ₜ[k] p) :=
  rfl

/-- Value. The left unit isomorphism multiplies by the scalar. -/
theorem leftUnitor_hom_val_tmul (M : Obj k A) (c : k) (m : M.V) :
    (monoidalCategory.leftUnitor M).hom.1 (c ⊗ₜ[k] m) = c • m :=
  rfl

/-- Value. The right unit isomorphism multiplies by the scalar. -/
theorem rightUnitor_hom_val_tmul (M : Obj k A) (m : M.V) (c : k) :
    (monoidalCategory.rightUnitor M).hom.1 (m ⊗ₜ[k] c) = c • m :=
  rfl

/-- Property. The tensor product of morphisms is linear in its first argument: the monoidal
structure is compatible with the linear structure on morphisms. -/
theorem tensorHom_smul_add {M N M' N' : Obj k A} (c : k) (f f' : M ⟶ M') (g : N ⟶ N') :
    monoidalCategory.tensorHom (c • f + f') g =
      c • monoidalCategory.tensorHom f g + monoidalCategory.tensorHom f' g :=
  hom_ext (TensorProduct.ext' fun m n => by
    change (c • f.1 m + f'.1 m) ⊗ₜ[k] g.1 n = c • (f.1 m ⊗ₜ[k] g.1 n) + f'.1 m ⊗ₜ[k] g.1 n
    rw [TensorProduct.add_tmul, TensorProduct.smul_tmul'])

/-- Link. The tensor product of two finite-dimensional representations, formed among the
locally finite ones, is their tensor product as finite-dimensional representations. -/
theorem tensorObj_ofFDRep (M N : FDRep k A) :
    monoidalCategory.tensorObj (ofFDRep M) (ofFDRep N) =
      ofFDRep (FDRep.monoidalCategory.tensorObj M N) :=
  rfl

/-- Link. The unit object is the unit object of the finite-dimensional representations. -/
theorem tensorUnit_eq_ofFDRep :
    (monoidalCategory.tensorUnit : Obj k A) =
      ofFDRep (FDRep.monoidalCategory.tensorUnit : FDRep k A) :=
  rfl

end Bialgebra

section Sweedler

variable (k : Type u) [Field k]

/-- The two-dimensional representation of Sweedler's Hopf algebra: `g` acts by `diag(1, -1)` and
`x` sends the second basis vector to the first and kills the first. -/
abbrev plane : Obj k (Sweedler k) where
  V := Fin 2 → k
  ρ := Sweedler.rep
  locallyFinite := IsLocallyFiniteRep.of_finite _

/-- The sign character of Sweedler's Hopf algebra as a one-dimensional representation: `g` acts
by `-1` and `x` by `0`. -/
abbrev sign : Obj k (Sweedler k) where
  V := k
  ρ := (Algebra.lmul k k).comp Sweedler.signChar
  locallyFinite := IsLocallyFiniteRep.of_finite _

variable {k}

/-- Example. In the plane `x` sends the second basis vector to the first. -/
theorem plane_ρ_x_single : (plane k).ρ Sweedler.x (Pi.single 1 1) = Pi.single 0 1 := by
  change Sweedler.rep Sweedler.x (Pi.single 1 1) = Pi.single 0 1
  rw [Sweedler.rep_apply, Sweedler.repMatrix_x]
  funext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Example. On the sign character `g` acts by `-1` and `x` by `0`. -/
theorem sign_ρ_apply (c : k) :
    (sign k).ρ Sweedler.g c = -c ∧ (sign k).ρ Sweedler.x c = 0 := by
  constructor
  · change Sweedler.signChar (Sweedler.g : Sweedler k) * c = -c
    simp
  · change Sweedler.signChar (Sweedler.x : Sweedler k) * c = 0
    simp

/-- Value. In Sweedler's algebra `Δ x = x ⊗ g + 1 ⊗ x`, so on the tensor product of the plane
with the sign character `x` acts as minus its action on the plane: the second leg `g` of the
first summand acts on the sign character. With the legs exchanged the sign would be plus. -/
theorem sweedler_x_tmul_sign (v : Fin 2 → k) (c : k) :
    (monoidalCategory.tensorObj (plane k) (sign k)).ρ Sweedler.x (v ⊗ₜ[k] c) =
      -((plane k).ρ Sweedler.x v ⊗ₜ[k] c) := by
  have h := tensorObj_ρ_tmul (k := k) (Finset.univ : Finset (Fin 2))
    ![Sweedler.x, (1 : Sweedler k)] ![Sweedler.g, Sweedler.x] (a := Sweedler.x)
    (by simp [Fin.sum_univ_two]) (plane k) (sign k) v c
  rw [h, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [(sign_ρ_apply c).1, (sign_ρ_apply c).2, TensorProduct.tmul_zero, add_zero,
    TensorProduct.tmul_neg]

/-- Value. On the tensor product of the sign character with the plane `x` acts through the
second factor alone. -/
theorem sweedler_x_sign_tmul (c : k) (v : Fin 2 → k) :
    (monoidalCategory.tensorObj (sign k) (plane k)).ρ Sweedler.x (c ⊗ₜ[k] v) =
      c ⊗ₜ[k] (plane k).ρ Sweedler.x v := by
  have h := tensorObj_ρ_tmul (k := k) (Finset.univ : Finset (Fin 2))
    ![Sweedler.x, (1 : Sweedler k)] ![Sweedler.g, Sweedler.x] (a := Sweedler.x)
    (by simp [Fin.sum_univ_two]) (sign k) (plane k) c v
  rw [h, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [(sign_ρ_apply c).2, TensorProduct.zero_tmul, zero_add, map_one]
  rfl

/-- Non-example. When `2 ≠ 0` in `k`, the flip of the two factors is not a morphism from the
tensor product of the plane with the sign character to the tensor product in the other order:
the tensor product of representations of a bialgebra that is not cocommutative is not
symmetric through the flip. -/
theorem sweedler_flip_not_hom (h2 : (2 : k) ≠ 0) :
    ¬ ∃ F : monoidalCategory.tensorObj (plane k) (sign k) ⟶
        monoidalCategory.tensorObj (sign k) (plane k),
      F.1 = (TensorProduct.comm k (Fin 2 → k) k).toLinearMap := by
  rintro ⟨F, hF⟩
  have h := F.2.apply Sweedler.x ((Pi.single 1 1 : Fin 2 → k) ⊗ₜ[k] (1 : k))
  rw [hF, sweedler_x_tmul_sign, map_neg] at h
  change -((1 : k) ⊗ₜ[k] (plane k).ρ Sweedler.x (Pi.single 1 1)) =
    (monoidalCategory.tensorObj (sign k) (plane k)).ρ Sweedler.x
      ((1 : k) ⊗ₜ[k] (Pi.single 1 1 : Fin 2 → k)) at h
  rw [sweedler_x_sign_tmul, plane_ρ_x_single] at h
  have h' := congrArg (fun t => TensorProduct.lid k (Fin 2 → k) t 0) h
  simp only [map_neg, TensorProduct.lid_tmul, one_smul, Pi.neg_apply, Pi.single_eq_same] at h'
  exact h2 (by linear_combination (-1 : k) * h')

end Sweedler

section Forget

variable {k : Type u} {A : Type v} [Field k] [Ring A] [Bialgebra k A]

variable (k A) in
/-- The forgetful functor from the locally finite representations of a bialgebra to vector
spaces: the underlying space of an object and the underlying linear map of a morphism. -/
def forget : Obj k A ⥤ ModuleCat.{u} k where
  obj M := ModuleCat.of k M.V
  map f := ModuleCat.ofHom f.1

/-- Property. The forgetful functor to vector spaces is faithful. -/
theorem forget_faithful : (forget k A).Faithful :=
  ⟨fun {_ _} _ _ h => hom_ext (congrArg ModuleCat.Hom.hom h)⟩

/-- Property. The forgetful functor to vector spaces is monoidal with identity maps as its
structure isomorphisms: the tensor product, the unit, the associator and the unitors of
representations are those of the underlying vector spaces. -/
@[instance_reducible]
noncomputable def forgetMonoidal :
    @Functor.Monoidal _ _ (monoidalCategory (k := k) (A := A)) _ _ _ (forget k A) :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := fun _ _ =>
        ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl)
      μIso_hom_natural_right := fun _ _ =>
        ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl)
      associativity := fun _ _ _ =>
        ModuleCat.hom_ext (TensorProduct.ext_threefold fun _ _ _ => rfl)
      left_unitality := fun _ =>
        ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl)
      right_unitality := fun _ =>
        ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl) }

/-- Value. The structure map of the forgetful functor at two representations `M` and `N` is
the identity of `M ⊗ N`: it sends `m ⊗ n` to `m ⊗ n`. -/
theorem forgetMonoidal_μ_tmul (M N : Obj k A) (m : M.V) (n : N.V) :
    (@Functor.LaxMonoidal.μ _ _ _ _ _ _ (forget k A) forgetMonoidal.toLaxMonoidal M N).hom
      (m ⊗ₜ[k] n) = m ⊗ₜ[k] n :=
  rfl

end Forget

end Sanity

end LocFinRep

end Hopf
