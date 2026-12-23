import Canon.Hopf.FDRep
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.RepresentationTheory.FDRep
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Tests for the category of finite-dimensional representations of an algebra

Models: the regular representation of a finite-dimensional algebra (morphisms out of it are
the elements of the target), the standard representation of a matrix algebra on column vectors
(every non-zero vector generates it, and its only endomorphisms are the scalars, so it tells
equivariant maps from linear maps), and the representations of the ground field, which are the
finite-dimensional vector spaces with all linear maps. The forgetful functor to vector spaces is
faithful, and it is not full over a matrix algebra, where the endomorphisms of the standard
representation form a space of dimension one. A polynomial ring is not the space of
any object. The objects are the left modules that are finite-dimensional over the field; over
a finite-dimensional algebra these are the finitely generated left modules. A Jordan block, as
a module over the polynomial ring, has exactly one non-trivial submodule. Over a monoid algebra
the objects and morphisms are Mathlib's representations of the monoid and their intertwining
maps, and the category is equivalent to Mathlib's category `FDRep k G`.
-/

namespace Hopf

namespace FDRep

namespace Sanity

universe u v w

open CategoryTheory

section Module

variable {k A : Type u} [Field k] [Ring A] [Algebra k A]

/-- Widening test. The objects are the left `A`-modules that are finite-dimensional over `k`:
every object carries an `A`-module structure compatible with that of `k` whose scalar
multiplication is the action. -/
theorem exists_module_smul_eq (M : FDRep k A) :
    ∃ (_ : Module A M.V), IsScalarTower k A M.V ∧ ∀ (a : A) (v : M.V), a • v = M.ρ a v := by
  let _ : Module A M.V := Module.compHom M.V M.ρ.toRingHom
  refine ⟨inferInstance, ⟨fun c a v => ?_⟩, fun a v => rfl⟩
  change M.ρ (c • a) v = c • M.ρ a v
  rw [map_smul, LinearMap.smul_apply]

/-- Widening test, converse. A left `A`-module that is finite-dimensional over `k`, with
compatible scalars, is the space of an object whose action is the scalar multiplication. -/
theorem exists_of_module (V : Type u) [AddCommGroup V] [Module k V] [Module.Finite k V]
    [Module A V] [IsScalarTower k A V] :
    ∃ M : FDRep k A, ∃ e : M.V ≃ₗ[k] V, ∀ (a : A) (v : M.V), e (M.ρ a v) = a • e v := by
  have : SMulCommClass A k V := IsScalarTower.to_smulCommClass'
  exact ⟨⟨V, Algebra.lsmul k k V⟩, LinearEquiv.refl k V, fun a v => rfl⟩

/-- Widening test, the modules of the source. The space of every object is a finitely
generated left `A`-module for the action. -/
theorem exists_finite_module_smul_eq (M : FDRep k A) :
    ∃ (_ : Module A M.V), IsScalarTower k A M.V ∧ Module.Finite A M.V ∧
      ∀ (a : A) (v : M.V), a • v = M.ρ a v := by
  obtain ⟨inst, h, hsmul⟩ := exists_module_smul_eq M
  exact ⟨inst, h, Module.Finite.of_restrictScalars_finite k A M.V, hsmul⟩

/-- Widening test, the modules of the source, converse. Over a finite-dimensional algebra a
finitely generated left module, with compatible scalars, is finite-dimensional over the field,
and so it is the space of an object whose action is the scalar multiplication. -/
theorem exists_of_finite_module [Module.Finite k A] (V : Type u) [AddCommGroup V] [Module k V]
    [Module A V] [IsScalarTower k A V] [Module.Finite A V] :
    ∃ M : FDRep k A, ∃ e : M.V ≃ₗ[k] V, ∀ (a : A) (v : M.V), e (M.ρ a v) = a • e v := by
  have : Module.Finite k V := Module.Finite.trans A V
  exact exists_of_module V

/-- Property. The space of every object is finite-dimensional. -/
theorem finite_V (M : FDRep k A) : Module.Finite k M.V := inferInstance

/-- Property. A morphism commutes with the action, elementwise. -/
theorem hom_apply_ρ {M N : FDRep k A} (f : category.Hom M N) (a : A) (v : M.V) :
    f.1 (M.ρ a v) = N.ρ a (f.1 v) :=
  f.2.apply a v

/-- Property. The morphisms from `M` to `N` are exactly the linear maps that commute with the
action of every element. -/
theorem exists_hom_iff {M N : FDRep k A} (f : M.V →ₗ[k] N.V) :
    (∃ F : category.Hom M N, F.1 = f) ↔ ∀ (a : A) (v : M.V), f (M.ρ a v) = N.ρ a (f v) := by
  constructor
  · rintro ⟨F, rfl⟩ a v
    exact F.2.apply a v
  · intro h
    exact ⟨⟨f, fun a => LinearMap.ext fun v => h a v⟩, rfl⟩

/-- Property. Composition of morphisms is composition of maps, in the order of the arrows. -/
theorem comp_val_apply {M N P : FDRep k A} (f : M ⟶ N) (g : N ⟶ P) (v : M.V) :
    (category.comp f g).1 v = g.1 (f.1 v) := rfl

/-- Property. The linear structure on morphisms is that of linear maps. -/
theorem smul_add_val {M N : FDRep k A} (c : k) (f g : M ⟶ N) :
    (c • f + g).1 = c • f.1 + g.1 := rfl

/-- Property. An isomorphism of representations is a bijective morphism. -/
theorem isIso_iff_bijective {M N : FDRep k A} (f : M ⟶ N) :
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

/-- Property. Isomorphic representations have the same dimension. -/
theorem finrank_eq_of_iso {M N : FDRep k A} (e : M ≅ N) :
    Module.finrank k M.V = Module.finrank k N.V :=
  LinearEquiv.finrank_eq
    (LinearEquiv.ofBijective e.hom.1 ((isIso_iff_bijective e.hom).1 inferInstance))

end Module

section Universe

/-- Widening test, any universe. The space of an object lies in the universe of the field, and
nothing is lost: a left `A`-module in any universe that is finite-dimensional over `k`, with
compatible scalars, is isomorphic to the space of an object by a linear bijection that commutes
with the actions. -/
theorem exists_of_module_universe {k : Type u} {A : Type v} [Field k] [Ring A] [Algebra k A]
    (V : Type w) [AddCommGroup V] [Module k V] [Module.Finite k V] [Module A V]
    [IsScalarTower k A V] :
    ∃ M : FDRep k A, ∃ e : M.V ≃ₗ[k] V, ∀ (a : A) (v : M.V), e (M.ρ a v) = a • e v := by
  have : SMulCommClass A k V := IsScalarTower.to_smulCommClass'
  let e : V ≃ₗ[k] (Fin (Module.finrank k V) → k) := (Module.finBasis k V).equivFun
  refine ⟨⟨Fin (Module.finrank k V) → k,
    ((e.conjAlgEquiv k).toAlgHom).comp (Algebra.lsmul k k V)⟩, e.symm, fun a v => ?_⟩
  change e.symm (e (a • e.symm v)) = a • e.symm v
  rw [LinearEquiv.symm_apply_apply]

end Universe

section Regular

variable (k A : Type u) [Field k] [Ring A] [Algebra k A] [Module.Finite k A]

/-- The regular representation of a finite-dimensional algebra: the algebra itself, acting by
multiplication on the left. -/
abbrev regular : FDRep k A where
  V := A
  ρ := Algebra.lmul k A

variable {k A}

/-- Example. In the regular representation `a` sends `b` to `a * b`. -/
theorem regular_ρ_apply (a b : A) : (regular k A).ρ a b = a * b := rfl

/-- Property. Morphisms out of the regular representation are the vectors of the target: a
morphism is determined by its value at `1`, and every vector is such a value. -/
theorem regular_hom_bijective (M : FDRep k A) :
    Function.Bijective fun f : category.Hom (regular k A) M => f.1 (1 : A) := by
  constructor
  · intro f g h
    refine hom_ext (LinearMap.ext fun a => ?_)
    have hf := f.2.apply a (1 : A)
    have hg := g.2.apply a (1 : A)
    rw [regular_ρ_apply, mul_one] at hf hg
    rw [hf, hg]
    exact congrArg (M.ρ a) h
  · intro v
    refine ⟨⟨LinearMap.applyₗ v ∘ₗ M.ρ.toLinearMap, fun a => LinearMap.ext fun b => ?_⟩, ?_⟩
    · change M.ρ (a * b) v = M.ρ a (M.ρ b v)
      rw [map_mul, Module.End.mul_apply]
    · change M.ρ 1 v = v
      rw [map_one, Module.End.one_apply]

/-- Value. The regular representation has the dimension of the algebra. -/
theorem finrank_regular : Module.finrank k (regular k A).V = Module.finrank k A := rfl

end Regular

section Standard

variable (k : Type u) [Field k] (n : ℕ)

/-- The standard representation of the algebra of `n × n` matrices on column vectors. -/
abbrev std : FDRep k (Matrix (Fin n) (Fin n) k) where
  V := Fin n → k
  ρ := (Matrix.toLinAlgEquiv' : Matrix (Fin n) (Fin n) k ≃ₐ[k] _).toAlgHom

variable {k n}

/-- Example. In the standard representation a matrix acts on a column vector by
multiplication. -/
theorem std_ρ_apply (m : Matrix (Fin n) (Fin n) k) (v : Fin n → k) :
    (std k n).ρ m v = m.mulVec v := rfl

/-- Value. The endomorphisms of the standard representation of a matrix algebra are the
scalars. -/
theorem std_end_eq_smul (f : category.Hom (std k n) (std k n)) :
    ∃ c : k, f.1 = c • LinearMap.id := by
  have hc : LinearMap.toMatrix' f.1 ∈ Set.range (Matrix.scalar (Fin n)) := by
    rw [Matrix.mem_range_scalar_iff_commute_single']
    intro i j
    have h := f.2 (Matrix.single i j (1 : k))
    have h' : Matrix.toLin' (LinearMap.toMatrix' f.1 * Matrix.single i j 1) =
        Matrix.toLin' (Matrix.single i j 1 * LinearMap.toMatrix' f.1) := by
      rw [Matrix.toLin'_mul, Matrix.toLin'_mul, Matrix.toLin'_toMatrix']
      exact h
    exact (Matrix.toLin'.injective h').symm
  obtain ⟨c, hc⟩ := hc
  refine ⟨c, ?_⟩
  have h2 : f.1 = Matrix.toLin' (Matrix.scalar (Fin n) c) := by
    rw [hc, Matrix.toLin'_toMatrix']
  rw [h2]
  refine LinearMap.ext fun v => ?_
  rw [Matrix.toLin'_apply, Matrix.scalar_apply]
  funext x
  rw [Matrix.mulVec_diagonal]
  rfl

/-- Example. The standard representation of a matrix algebra is a simple module: every
non-zero vector generates the whole space, each vector being its image under a matrix. -/
theorem std_exists_ρ_apply_eq {v : Fin n → k} (hv : v ≠ 0) (w : Fin n → k) :
    ∃ m : Matrix (Fin n) (Fin n) k, (std k n).ρ m v = w := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
  refine ⟨Matrix.of fun a b => if b = i then w a * (v i)⁻¹ else 0, ?_⟩
  rw [std_ρ_apply]
  funext a
  have hi' : v i ≠ 0 := hi
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [mul_assoc, inv_mul_cancel₀ hi', mul_one]

/-- Non-example. The linear map that exchanges the two coordinates of the plane is not an
endomorphism of the standard representation of the `2 × 2` matrices. -/
theorem std_swap_not_hom :
    ¬ ∃ F : category.Hom (std k 2) (std k 2),
      F.1 = LinearMap.funLeft k k (Equiv.swap (0 : Fin 2) 1) := by
  rintro ⟨F, hF⟩
  obtain ⟨c, hc⟩ := std_end_eq_smul F
  rw [hF] at hc
  have h0 := congrFun (LinearMap.congr_fun hc (Pi.single (0 : Fin 2) (1 : k))) 0
  have h1 := congrFun (LinearMap.congr_fun hc (Pi.single (0 : Fin 2) (1 : k))) 1
  simp [LinearMap.funLeft_apply] at h0 h1

end Standard

section Forget

variable (k : Type u) (A : Type v) [Field k] [Ring A] [Algebra k A]

/-- The forgetful functor from the representations of `A` to the finite-dimensional vector
spaces over the field: it keeps the space of a representation and the linear map of a
morphism. -/
def forget : @Functor (FDRep k A) category (FGModuleCat.{u} k) _ where
  obj M := FGModuleCat.of k M.V
  map f := FGModuleCat.ofHom f.1

variable {k A}

/-- Example. The forgetful functor sends a morphism to its linear map. -/
theorem forget_map_hom {M N : FDRep k A} (f : category.Hom M N) :
    ((forget k A).map f).hom.hom = f.1 := rfl

variable (k A)

/-- Property. The forgetful functor to vector spaces is faithful: a morphism of representations
is determined by its linear map. -/
theorem forget_faithful : (forget k A).Faithful where
  map_injective {M N} f g h := hom_ext (by
    have h2 := congrArg (fun t => t.hom.hom) h
    exact h2)

/-- Non-example. Over the `2 × 2` matrices the forgetful functor is not full: the linear map that
exchanges the two coordinates of the plane is not the linear map of an endomorphism of the
standard representation. -/
theorem forget_not_full : ¬ (forget k (Matrix (Fin 2) (Fin 2) k)).Full := by
  intro hfull
  obtain ⟨F, hF⟩ := (forget k (Matrix (Fin 2) (Fin 2) k)).map_surjective
    (X := std k 2) (Y := std k 2)
    (FGModuleCat.ofHom (LinearMap.funLeft k k (Equiv.swap (0 : Fin 2) 1)))
  exact std_swap_not_hom ⟨F, congrArg (fun t => t.hom.hom) hF⟩

/-- Value. The endomorphisms of the standard representation of the matrix algebra of size
`n + 1` form a space of dimension one. -/
theorem finrank_end_std (n : ℕ) :
    Module.finrank k (category.Hom (std k (n + 1)) (std k (n + 1))) = 1 := by
  have hsurj : ∀ f : category.Hom (std k (n + 1)) (std k (n + 1)),
      ∃ c : k, c • (𝟙 (std k (n + 1)) : std k (n + 1) ⟶ std k (n + 1)) = f := fun f => by
    obtain ⟨c, hc⟩ := std_end_eq_smul f
    exact ⟨c, hom_ext (by rw [smul_val, id_val, hc])⟩
  have hne : (𝟙 (std k (n + 1)) : std k (n + 1) ⟶ std k (n + 1)) ≠ 0 := fun h => by
    have h1 := congrFun (LinearMap.congr_fun (congrArg Subtype.val h)
      (Pi.single (0 : Fin (n + 1)) (1 : k))) 0
    rw [id_val, zero_val, LinearMap.id_apply, LinearMap.zero_apply, Pi.single_eq_same,
      Pi.zero_apply] at h1
    exact one_ne_zero h1
  exact finrank_eq_one (𝟙 (std k (n + 1)) : std k (n + 1) ⟶ std k (n + 1)) hne
    fun f => hsurj f

end Forget

section Jordan

variable (k : Type u) [Field k]

/-- The plane on which the polynomial ring acts through a Jordan block: the variable acts by
the matrix with rows `(a, 1)` and `(0, a)`. -/
noncomputable abbrev jordan (a : k) : FDRep k (Polynomial k) where
  V := Fin 2 → k
  ρ := Polynomial.aeval (Matrix.toLin' !![a, 1; 0, a])

variable {k}

/-- Example. On the Jordan block the variable sends `(x, y)` to `(a x + y, a y)`. -/
theorem jordan_ρ_X (a : k) (v : Fin 2 → k) :
    (jordan k a).ρ Polynomial.X v = ![a * v 0 + v 1, a * v 1] := by
  change Polynomial.aeval (Matrix.toLin' !![a, 1; 0, a]) Polynomial.X v = _
  rw [Polynomial.aeval_X, Matrix.toLin'_apply]
  funext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Example (an indecomposable module that is not semisimple). The subspaces of the Jordan
block that are stable under the action are zero, the line of the first basis vector and the
whole plane: the line is the only non-trivial submodule and has no complement. -/
theorem jordan_stable_iff (a : k) (W : Submodule k (Fin 2 → k)) :
    (∀ (p : Polynomial k), ∀ v ∈ W, (jordan k a).ρ p v ∈ W) ↔
      W = ⊥ ∨ W = Submodule.span k {![1, 0]} ∨ W = ⊤ := by
  have hvec : ∀ v : Fin 2 → k, v = v 0 • ![1, 0] + v 1 • ![0, 1] := fun v => by
    funext i
    fin_cases i <;> simp
  constructor
  · intro h
    by_cases hW : ∃ v ∈ W, v 1 ≠ 0
    · obtain ⟨v, hv, hv1⟩ := hW
      refine Or.inr (Or.inr ((Submodule.eq_top_iff').2 fun u => ?_))
      have h1 : ![v 1, 0] ∈ W := by
        have h2 := W.sub_mem (h Polynomial.X v hv) (W.smul_mem a hv)
        rw [jordan_ρ_X] at h2
        convert h2 using 1
        funext i
        fin_cases i <;> simp
      have he0 : ![1, 0] ∈ W := by
        have h2 := W.smul_mem (v 1)⁻¹ h1
        convert h2 using 1
        funext i
        fin_cases i <;> simp [hv1]
      have he1 : ![0, 1] ∈ W := by
        have h2 := W.smul_mem (v 1)⁻¹ (W.sub_mem hv (W.smul_mem (v 0) he0))
        have h3 : (v 1)⁻¹ • (v - v 0 • ![1, 0]) = ![0, 1] := by
          funext i
          fin_cases i
          · change (v 1)⁻¹ * (v 0 - v 0 * 1) = 0
            rw [mul_one, sub_self, mul_zero]
          · change (v 1)⁻¹ * (v 1 - v 0 * 0) = 1
            rw [mul_zero, sub_zero, inv_mul_cancel₀ hv1]
        rwa [h3] at h2
      rw [hvec u]
      exact W.add_mem (W.smul_mem _ he0) (W.smul_mem _ he1)
    · have hW' : ∀ v ∈ W, v 1 = 0 := fun v hv => by
        by_contra h1
        exact hW ⟨v, hv, h1⟩
      by_cases hbot : W = ⊥
      · exact Or.inl hbot
      · refine Or.inr (Or.inl (le_antisymm (fun v hv => ?_) ?_))
        · rw [hvec v, hW' v hv, zero_smul, add_zero]
          exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
        · obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff W).1 hbot
          have hv00 : v 0 ≠ 0 := fun h0 => hv0 (by
            rw [hvec v, hW' v hv, h0, zero_smul, zero_smul, add_zero])
          rw [Submodule.span_singleton_le_iff_mem]
          have h2 := W.smul_mem (v 0)⁻¹ hv
          convert h2 using 1
          funext i
          fin_cases i <;> simp [hv00, hW' v hv]
  · rintro (rfl | rfl | rfl)
    · intro p v hv
      rw [(Submodule.mem_bot k).1 hv, map_zero]
      exact Submodule.zero_mem _
    · intro p v hv
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv
      have he : Matrix.toLin' !![a, 1; 0, a] ![1, 0] = a • ![1, 0] := by
        rw [Matrix.toLin'_apply]
        funext i
        fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      change Polynomial.aeval (Matrix.toLin' !![a, 1; 0, a]) p (c • ![1, 0]) ∈ _
      rw [map_smul, Module.End.aeval_apply_of_mem_apply_eq_smul he]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
    · exact fun _ _ _ => Submodule.mem_top

end Jordan

section GroundField

variable {k : Type u} [Field k]

/-- Example. Over the ground field itself the objects are the finite-dimensional vector spaces:
each of them carries exactly one representation, by scalar multiplication. -/
theorem groundField_ρ_apply (M : FDRep k k) (c : k) (v : M.V) : M.ρ c v = c • v := by
  have h : M.ρ c = c • (1 : Module.End k M.V) := by
    rw [← map_one M.ρ, ← map_smul, smul_eq_mul, mul_one]
  rw [h]
  rfl

/-- Example. Over the ground field every linear map between the spaces of two objects is a
morphism: the category is that of finite-dimensional vector spaces. -/
theorem groundField_exists_hom (M N : FDRep k k) (f : M.V →ₗ[k] N.V) :
    ∃ F : category.Hom M N, F.1 = f :=
  (exists_hom_iff f).2 fun c v => by
    rw [groundField_ρ_apply, groundField_ρ_apply, map_smul]

/-- Non-example. The polynomial ring, which is not finite-dimensional, is not the space of any
object. -/
theorem not_exists_polynomial : ¬ ∃ M : FDRep k k, Nonempty (M.V ≃ₗ[k] Polynomial k) := by
  rintro ⟨M, ⟨e⟩⟩
  have h : Module.Finite k (Polynomial k) := Module.Finite.equiv e
  exact Polynomial.not_finite h

end GroundField

section Monoid

variable {k G : Type u} [Field k] [Monoid G]

/-- Link with Mathlib. Over the monoid algebra `k[G]` the objects are the finite-dimensional
representations of `G` in Mathlib's sense: the action of every object is the linear extension
`Representation.asAlgebraHom` of exactly one `Representation k G V`. -/
theorem existsUnique_representation (M : FDRep k (MonoidAlgebra k G)) :
    ∃! ρ : Representation k G M.V, M.ρ = ρ.asAlgebraHom :=
  ⟨(MonoidAlgebra.lift k (Module.End k M.V) G).symm M.ρ,
    ((MonoidAlgebra.lift k (Module.End k M.V) G).apply_symm_apply M.ρ).symm, fun ρ hρ => by
      rw [hρ]
      exact ((MonoidAlgebra.lift k (Module.End k M.V) G).symm_apply_apply ρ).symm⟩

/-- Link with Mathlib. Between the objects that two representations `ρ` and `σ` of a monoid `G`
define over `k[G]`, the morphisms are the linear maps `f` with `f ∘ ρ g = σ g ∘ f` for all
`g`: the intertwining maps of Mathlib. -/
theorem exists_hom_asAlgebraHom_iff {V W : Type u} [AddCommGroup V] [Module k V]
    [Module.Finite k V] [AddCommGroup W] [Module k W] [Module.Finite k W]
    (ρ : Representation k G V) (σ : Representation k G W) (f : V →ₗ[k] W) :
    (∃ F : category.Hom (⟨V, ρ.asAlgebraHom⟩ : FDRep k (MonoidAlgebra k G))
        ⟨W, σ.asAlgebraHom⟩, F.1 = f) ↔ Representation.IsIntertwiningMap ρ σ f := by
  rw [← isRepHom_asAlgebraHom_iff_isIntertwiningMap]
  exact ⟨fun ⟨F, hF⟩ => hF ▸ F.2, fun h => ⟨⟨f, h⟩, rfl⟩⟩

end Monoid

section MathlibCategory

variable {k : Type u} {G : Type v} [Field k] [Monoid G]

/-- The object over the monoid algebra that an object of Mathlib's category `FDRep k G` of
finite-dimensional representations of a monoid defines: the same space, with the linear
extension of the action. -/
noncomputable abbrev ofMathlib (X : _root_.FDRep k G) : FDRep k (MonoidAlgebra k G) where
  V := X
  ρ := Representation.asAlgebraHom X.ρ

/-- The linear map under a morphism of Mathlib's category `FDRep k G` commutes with the actions
of the monoid algebra. -/
theorem ofMathlib_isRepHom {X Y : _root_.FDRep k G} (f : X ⟶ Y) :
    IsRepHom (ofMathlib X).ρ (ofMathlib Y).ρ f.hom.hom.hom :=
  (isRepHom_asAlgebraHom_iff _ _ _).2 fun g => congrArg (fun t => t.hom.hom) (f.comm g)

/-- The functor from Mathlib's category `FDRep k G` to the finite-dimensional representations
of the monoid algebra: the same spaces and the same linear maps. -/
noncomputable def ofMathlibFunctor : _root_.FDRep k G ⥤ FDRep k (MonoidAlgebra k G) where
  obj := ofMathlib
  map f := ⟨f.hom.hom.hom, ofMathlib_isRepHom f⟩

/-- Link with Mathlib. The morphisms between two objects of Mathlib's category `FDRep k G` are,
through their linear maps, exactly the morphisms between the objects that they define over the
monoid algebra. -/
theorem ofMathlib_hom_bijective (X Y : _root_.FDRep k G) :
    Function.Bijective fun f : X ⟶ Y =>
      (⟨f.hom.hom.hom, ofMathlib_isRepHom f⟩ : category.Hom (ofMathlib X) (ofMathlib Y)) := by
  refine ⟨fun f g h => ?_, fun f => ?_⟩
  · exact Action.Hom.ext (FGModuleCat.hom_ext (congrArg Subtype.val h))
  · have hf := (isRepHom_asAlgebraHom_iff _ _ _).1 f.2
    exact ⟨⟨FGModuleCat.ofHom f.1, fun g => FGModuleCat.hom_ext (hf g)⟩, rfl⟩

/-- Link with Mathlib. Every finite-dimensional representation of the monoid algebra is
isomorphic to the object that some object of Mathlib's category `FDRep k G` defines. -/
theorem exists_iso_ofMathlib (M : FDRep k (MonoidAlgebra k G)) :
    ∃ X : _root_.FDRep k G, Nonempty (ofMathlib X ≅ M) := by
  have h : (ofMathlib (_root_.FDRep.of
      ((MonoidAlgebra.lift k (Module.End k M.V) G).symm M.ρ))).ρ = M.ρ :=
    (MonoidAlgebra.lift k (Module.End k M.V) G).apply_symm_apply M.ρ
  refine ⟨_root_.FDRep.of ((MonoidAlgebra.lift k (Module.End k M.V) G).symm M.ρ),
    ⟨isoOfLinearEquiv (LinearEquiv.refl k M.V) fun a => ?_⟩⟩
  change LinearMap.id ∘ₗ (ofMathlib (_root_.FDRep.of
      ((MonoidAlgebra.lift k (Module.End k M.V) G).symm M.ρ))).ρ a = M.ρ a ∘ₗ LinearMap.id
  rw [h, LinearMap.id_comp, LinearMap.comp_id]

/-- Link with Mathlib. For a monoid `G`, Mathlib's category `FDRep k G` of finite-dimensional
representations of `G` is equivalent to the category of finite-dimensional representations of
the monoid algebra `k[G]`, by the functor that keeps the spaces and the linear maps. -/
theorem ofMathlibFunctor_isEquivalence :
    (ofMathlibFunctor : _root_.FDRep k G ⥤ FDRep k (MonoidAlgebra k G)).IsEquivalence :=
  have : (ofMathlibFunctor : _root_.FDRep k G ⥤ FDRep k (MonoidAlgebra k G)).Faithful :=
    ⟨fun {X Y} f g h => (ofMathlib_hom_bijective X Y).1 h⟩
  have : (ofMathlibFunctor : _root_.FDRep k G ⥤ FDRep k (MonoidAlgebra k G)).Full :=
    ⟨fun {X Y} f => (ofMathlib_hom_bijective X Y).2 f⟩
  have : (ofMathlibFunctor : _root_.FDRep k G ⥤ FDRep k (MonoidAlgebra k G)).EssSurj :=
    ⟨fun M => (exists_iso_ofMathlib M).imp fun _ h => h⟩
  {}

end MathlibCategory

end Sanity

end FDRep

end Hopf
