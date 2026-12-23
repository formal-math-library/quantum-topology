import Canon.Hopf.Adjoint
import Canon.Lemmas.Hopf.AdLocallyFinite
import Canon.Lemmas.Hopf.Adjoint
import Canon.Lemmas.Hopf.AdjointCoinvariants
import Canon.Lemmas.Hopf.QuantumTrace
import Canon.Lemmas.Hopf.Sweedler
import Canon.Lemmas.Hopf.SweedlerIntegral
import Mathlib.GroupTheory.Perm.Basic

/-!
# Tests for the adjoint action

Writing `x ▷ y` for `Hopf.adjoint R x y`:

* general properties: it is an action of the algebra on itself, group-like elements act by
  conjugation, an element with `Δ x = x ⊗ g + 1 ⊗ x` acts by `x ▷ y = (x y - y x) g⁻¹`, the
  invariant elements are the central ones, multiplication is recovered from it, and the action
  `A ⊗ A → A` is itself a homomorphism of modules;
* invariant functionals, `Hopf.IsAdInvariant`: the counit is one, so is the trace of
  `g y` in a representation when the square of the antipode is conjugation by the group-like
  `g`, and they do not see conjugation by a group-like element; they are the functionals taking
  the same value on `x y` and `y S²(x)`, the traces when the antipode is an involution, all
  functionals when the algebra is commutative, and closed under linear combinations;
* coinvariants: the elements `x ▷ y - ε x • y` span a submodule stable under the action, which is
  also the span of the elements `x y - y S²(x)`;
* group algebras: group elements act by conjugation, and the invariant functionals are the
  class functions;
* Sweedler's four-dimensional Hopf algebra, where `Δ x = x ⊗ g + 1 ⊗ x` is not cocommutative and
  the antipode is not an involution, so that the values `x ▷ g = 2 x` and `(g x) ▷ g = -2 x`
  depend on every convention in the definition; there the coordinate along `g` is an invariant
  functional, no functional that is non-zero on `x` is, the invariant functionals are exactly
  those that vanish on `x` and `g x`, so that the left integral is none, and the elements
  `a ▷ b - ε a • b` span the plane of `x` and `g x`.
-/

namespace Hopf.AdjointSanity

open HopfAlgebra
open scoped TensorProduct

section General

variable {R A : Type*} [CommSemiring R] [Semiring A] [HopfAlgebra R A]

/-- The unit acts trivially. -/
theorem adjoint_one (y : A) : adjoint R (1 : A) y = y :=
  adjoint_one_left y

/-- The adjoint action is an action: a product acts as the composite. -/
theorem adjoint_mul (x x' y : A) : adjoint R (x * x') y = adjoint R x (adjoint R x' y) :=
  adjoint_mul_left x x' y

/-- Every element acts on the unit through the counit. -/
theorem adjoint_unit (x : A) : adjoint R x (1 : A) = algebraMap R A (Coalgebra.counit x) :=
  adjoint_one_right x

/-- A group-like element acts by conjugation, its inverse being its antipode. -/
theorem adjoint_groupLike {g : A} (hg : IsGroupLikeElem R g) (y : A) :
    adjoint R g y = g * y * antipode R g :=
  adjoint_of_isGroupLikeElem hg y

/-- The invariant elements of the adjoint action are the central elements. -/
theorem adjoint_invariant_iff_central (y : A) :
    (∀ x : A, adjoint R x y = Coalgebra.counit (R := R) x • y) ↔ ∀ x : A, x * y = y * x :=
  adjoint_eq_counit_smul_iff_central y

/-- Multiplication is recovered from the adjoint action: `∑ (x₁ ▷ y) * x₂ = x * y`. -/
theorem mul_adjoint_comul (x y : A) :
    LinearMap.mul' R A (TensorProduct.map ((adjoint R).flip y) LinearMap.id (Coalgebra.comul x)) =
      x * y :=
  mul_map_adjoint_comul x y

/-- The counit of an adjoint translate: `ε (x ▷ y) = ε x * ε y`. -/
theorem counit_adjoint (x y : A) :
    Coalgebra.counit (R := R) (adjoint R x y) =
      Coalgebra.counit (R := R) x * Coalgebra.counit (R := R) y :=
  isAdInvariant_counit x y

/-- Example. The counit is an invariant functional. -/
theorem isAdInvariant_counit_example :
    IsAdInvariant R (Coalgebra.counit (R := R) (A := A)) :=
  isAdInvariant_counit

/-- Example of the sources' kind, the quantum trace. When the square of the antipode is
conjugation by a group-like element `g`, the functional `y ↦ Tr_V (g y)` of a representation on
a finite free module is invariant. -/
theorem isAdInvariant_trace_mul {V : Type*} [AddCommMonoid V] [Module R V]
    [Module.Free R V] [Module.Finite R V] {g : A} (hg : IsGroupLikeElem R g)
    (hS : ∀ a : A, antipode R (antipode R a) = g * a * antipode R g)
    (ρ : A →ₐ[R] Module.End R V) :
    IsAdInvariant R (LinearMap.trace R V ∘ₗ ρ.toLinearMap ∘ₗ LinearMap.mulLeft R g) :=
  fun x y => (IsPivotalElem.mk hg hS).isAdInvariant_quantumCharacter ρ x y

/-- An invariant functional does not see conjugation by a group-like element. -/
theorem apply_conj_of_invariant {f : A →ₗ[R] R} (hf : IsAdInvariant R f) {g : A}
    (hg : IsGroupLikeElem R g) (y : A) : f (g * y * antipode R g) = f y :=
  IsAdInvariant.apply_conj hf hg y

/-- The invariant functionals form a submodule of the dual. -/
theorem isAdInvariant_add_smul {f f' : A →ₗ[R] R} (hf : IsAdInvariant R f)
    (hf' : IsAdInvariant R f') (c : R) :
    IsAdInvariant R (f + c • f') ∧ IsAdInvariant R (0 : A →ₗ[R] R) :=
  ⟨hf.add (hf'.smul c), fun x y => by simp⟩

/-- The adjoint action `A ⊗ A → A` is a homomorphism of modules, the algebra acting on itself
by the adjoint action and on `A ⊗ A` through the coproduct:
`∑ (z₁ ▷ x) ▷ (z₂ ▷ y) = z ▷ (x ▷ y)`. -/
theorem adjoint_adjoint_comul (z x y : A) :
    TensorProduct.lift (adjoint R)
        (TensorProduct.map ((adjoint R).flip x) ((adjoint R).flip y) (Coalgebra.comul z)) =
      adjoint R z (adjoint R x y) :=
  lift_adjoint_map_adjoint_comul z x y

/-- A functional is invariant exactly when it takes the same value on `x * y` and on
`y * S (S x)`. -/
theorem invariant_iff_mul_antipode_antipode (f : A →ₗ[R] R) :
    IsAdInvariant R f ↔ ∀ x y : A, f (x * y) = f (y * antipode R (antipode R x)) :=
  map_adjoint_eq_counit_smul_iff f

/-- For an involutive antipode the invariant functionals are exactly the traces, the functionals
with `f (x * y) = f (y * x)`. -/
theorem isAdInvariant_iff_trace_of_involutive (hS : ∀ a : A, antipode R (antipode R a) = a)
    (f : A →ₗ[R] R) : IsAdInvariant R f ↔ ∀ x y : A, f (x * y) = f (y * x) := by
  simp only [invariant_iff_mul_antipode_antipode, hS]

end General

section Ring

variable {R A : Type*} [CommRing R] [Ring A] [HopfAlgebra R A]

/-- An element with `Δ x = x ⊗ g + 1 ⊗ x`, for a group-like `g`, acts by the commutator followed by
multiplication by the inverse of `g`: `x ▷ y = (x y - y x) g⁻¹`. -/
theorem adjoint_skewPrimitive {g x : A} (hg : IsGroupLikeElem R g)
    (hx : Coalgebra.comul (R := R) x = x ⊗ₜ[R] g + 1 ⊗ₜ[R] x) (y : A) :
    adjoint R x y = (x * y - y * x) * antipode R g :=
  adjoint_of_skewPrimitive hg hx y

/-- The span of the elements `x ▷ y - ε x • y`, the kernel of the projection to the coinvariants
of the adjoint action, is the span of the elements `x * y - y * S (S x)`. -/
theorem span_adjoint_sub_eq_span_mul_sub :
    Submodule.span R
        (Set.range fun p : A × A => adjoint R p.1 p.2 - Coalgebra.counit (R := R) p.1 • p.2) =
      Submodule.span R
        (Set.range fun p : A × A => p.1 * p.2 - p.2 * antipode R (antipode R p.1)) :=
  span_adjoint_sub_eq

/-- The span of the elements `x ▷ y - ε x • y` is stable under the adjoint action. -/
theorem adjoint_mem_span (z : A) {w : A}
    (hw : w ∈ Submodule.span R
      (Set.range fun p : A × A => adjoint R p.1 p.2 - Coalgebra.counit (R := R) p.1 • p.2)) :
    adjoint R z w ∈ Submodule.span R
      (Set.range fun p : A × A => adjoint R p.1 p.2 - Coalgebra.counit (R := R) p.1 • p.2) :=
  adjoint_mem_span_adjoint_sub z hw

end Ring

/-- The adjoint action that acts on the transmuted dual is the same. -/
theorem adjoint_eq_adjointAction {k A : Type*} [Field k] [Ring A] [HopfAlgebra k A] (x y : A) :
    adjoint k x y = HopfAlgebra.adjointAction (k := k) x y :=
  (adjointAction_eq_hopfAdjoint x y).symm

section GroupAlgebra

variable {R G : Type*} [CommSemiring R] [Group G]

/-- In a group algebra a group element acts on a group element by conjugation. -/
theorem adjoint_group (g h : G) :
    adjoint R (MonoidAlgebra.of R G g) (MonoidAlgebra.of R G h) =
      MonoidAlgebra.of R G (g * h * g⁻¹) :=
  adjoint_of_of g h

/-- The invariant functionals on a group algebra are the class functions. -/
theorem invariant_group_iff (f : MonoidAlgebra R G →ₗ[R] R) :
    IsAdInvariant R f ↔
      ∀ g h : G, f (MonoidAlgebra.of R G (g * h * g⁻¹)) = f (MonoidAlgebra.of R G h) :=
  isAdInvariant_monoidAlgebra_iff f

/-- Example. On the group algebra of a commutative group every functional is invariant. -/
theorem isAdInvariant_commGroup {G' : Type*} [CommGroup G'] (f : MonoidAlgebra R G' →ₗ[R] R) :
    IsAdInvariant R f :=
  isAdInvariant_of_commutative f

/-- Non-example. On the group algebra of the symmetric group on three letters a functional that
is `1` on one transposition and `0` on a conjugate one is not invariant. -/
theorem not_isAdInvariant_perm [Nontrivial R]
    (f : MonoidAlgebra R (Equiv.Perm (Fin 3)) →ₗ[R] R)
    (h₁ : f (MonoidAlgebra.of R _ (Equiv.swap (0 : Fin 3) 1)) = 1)
    (h₂ : f (MonoidAlgebra.of R _ (Equiv.swap (0 : Fin 3) 2)) = 0) : ¬ IsAdInvariant R f := by
  intro h
  have h3 := (invariant_group_iff f).1 h (Equiv.swap (1 : Fin 3) 2) (Equiv.swap (0 : Fin 3) 1)
  rw [show Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1 * (Equiv.swap (1 : Fin 3) 2)⁻¹ =
    Equiv.swap 0 2 by decide, h₁, h₂] at h3
  exact zero_ne_one h3

end GroupAlgebra

section Sweedler

open Sweedler

/-- The adjoint action of the generator `x` of Sweedler's algebra on any element, read off from
the coproduct `Δ x = x ⊗ g + 1 ⊗ x` and the antipode `S g = g`, `S x = g x`. -/
theorem sweedler_adjoint_x (y : Sweedler ℚ) :
    adjoint ℚ (x : Sweedler ℚ) y = x * y * g + y * (g * x) := by
  rw [adjoint_apply, comul_x, map_add, adjointAux_tmul, adjointAux_tmul, antipode_g, antipode_x,
    one_mul, g_mul_x]

/-- In Sweedler's algebra, `x ▷ g = 2 x`. -/
theorem sweedler_x_g : adjoint ℚ (x : Sweedler ℚ) g = (2 : ℚ) • x := by
  rw [sweedler_adjoint_x]
  ext <;> norm_num

/-- The algebra `Sweedler ℚ` of these tests is Sweedler's Hopf algebra: it has rank four and
elements `g`, `x` with `g² = 1`, `x² = 0`, `x g = -g x`, `Δ g = g ⊗ g`, `Δ x = x ⊗ g + 1 ⊗ x`,
`S g = g` and `S x = g x`; and there `x ▷ g = 2 x`, which is not `0`. -/
theorem sweedler_presentation_and_x_g :
    (Module.finrank ℚ (Sweedler ℚ) = 4 ∧ g * g = (1 : Sweedler ℚ) ∧ x * x = (0 : Sweedler ℚ) ∧
      x * g = -(g * x : Sweedler ℚ) ∧
      Coalgebra.comul (R := ℚ) (g : Sweedler ℚ) = g ⊗ₜ[ℚ] g ∧
      Coalgebra.comul (R := ℚ) (x : Sweedler ℚ) = x ⊗ₜ[ℚ] g + 1 ⊗ₜ[ℚ] x ∧
      antipode ℚ (g : Sweedler ℚ) = g ∧ antipode ℚ (x : Sweedler ℚ) = g * x) ∧
    adjoint ℚ (x : Sweedler ℚ) g = (2 : ℚ) • x ∧ (2 : ℚ) • (x : Sweedler ℚ) ≠ 0 := by
  refine ⟨⟨?_, g_mul_g, x_mul_x, by simp, comul_g, comul_x, antipode_g, by simp⟩, sweedler_x_g,
    fun h => ?_⟩
  · rw [Module.finrank_eq_card_basis Sweedler.basis, Fintype.card_fin]
  · have h1 := congrArg Sweedler.coeffX h
    norm_num at h1

/-- In Sweedler's algebra, `(g x) ▷ g = -2 x`. -/
theorem sweedler_gx_g : adjoint ℚ (g * x : Sweedler ℚ) g = (-2 : ℚ) • x := by
  rw [g_mul_x, adjoint_apply, comul_gx, map_add, adjointAux_tmul, adjointAux_tmul, antipode_gx,
    HopfAlgebra.antipode_one]
  ext <;> norm_num

/-- In Sweedler's algebra, `g ▷ x = -x`. -/
theorem sweedler_g_x : adjoint ℚ (g : Sweedler ℚ) x = -x := by
  rw [adjoint_of_isGroupLikeElem isGroupLikeElem_g, antipode_g]
  ext <;> norm_num

/-- Sweedler's algebra has an invariant functional that is not a multiple of the counit: the
coordinate along `g` in the basis `1`, `g`, `x`, `g x`. -/
theorem sweedler_exists_invariant :
    ∃ f : Sweedler ℚ →ₗ[ℚ] ℚ, f 1 = 0 ∧ f g = 1 ∧ f x = 0 ∧ f (g * x) = 0 ∧
      IsAdInvariant ℚ f := by
  refine ⟨coeffGLin, by simp, by simp, by simp, by simp, fun a b => ?_⟩
  have h : coeffGLin ∘ₗ adjoint ℚ a =
      Coalgebra.counit (R := ℚ) a • (coeffGLin : Sweedler ℚ →ₗ[ℚ] ℚ) := by
    revert a
    have key : (LinearMap.llcomp ℚ (Sweedler ℚ) (Sweedler ℚ) ℚ coeffGLin) ∘ₗ adjoint ℚ =
        (LinearMap.toSpanSingleton ℚ (Sweedler ℚ →ₗ[ℚ] ℚ) coeffGLin) ∘ₗ Coalgebra.counit := by
      ext <;> simp [adjoint_apply, Algebra.TensorProduct.one_def]
    intro a
    exact LinearMap.congr_fun key a
  have := LinearMap.congr_fun h b
  simpa using this

/-- A functional on Sweedler's algebra that does not vanish on `x` is not invariant, since
`x ▷ g = 2 x` while `ε x = 0`. -/
theorem sweedler_not_invariant (f : Sweedler ℚ →ₗ[ℚ] ℚ) (hf : f x ≠ 0) :
    ¬ IsAdInvariant ℚ f := by
  intro h
  have h1 := h x g
  rw [sweedler_x_g, map_smul, smul_eq_mul] at h1
  have h2 : Coalgebra.counit (R := ℚ) (x : Sweedler ℚ) = 0 := by
    change counitLin (x : Sweedler ℚ) = 0
    simp
  rw [h2, zero_mul] at h1
  exact hf (by linarith)

/-- In Sweedler's algebra the invariant functionals are exactly those that vanish on `x` and on
`g x`; they need not be multiples of the counit. -/
theorem sweedler_invariant_iff (f : Sweedler ℚ →ₗ[ℚ] ℚ) :
    IsAdInvariant ℚ f ↔ f x = 0 ∧ f (g * x) = 0 := by
  constructor
  · refine fun h => ⟨by_contra fun hne => sweedler_not_invariant f hne h, ?_⟩
    have h1 := IsAdInvariant.apply_conj h (isGroupLikeElem_g (R := ℚ)) (g * x)
    have h2 : g * (g * x) * antipode ℚ (g : Sweedler ℚ) = -(g * x : Sweedler ℚ) := by
      rw [antipode_g]
      ext <;> norm_num
    rw [h2, map_neg] at h1
    linarith
  · rintro ⟨hx, hgx⟩
    obtain ⟨e, he1, heg, hex, hegx, he⟩ := sweedler_exists_invariant
    have hf : f = f 1 • Coalgebra.counit (R := ℚ) + (f g - f 1) • e := by
      rw [g_mul_x] at hgx hegx
      ext <;> simp [hx, hgx, he1, heg, hex, hegx]
    rw [hf]
    exact (isAdInvariant_counit.smul _).add (he.smul _)

/-- Non-example. The coordinate along `x`, the left integral on Sweedler's algebra, is not
invariant under the adjoint action. -/
theorem sweedler_leftIntegral_not_invariant :
    (∀ a : Sweedler ℚ,
      TensorProduct.rid ℚ _ (coeffXLin.lTensor _ (Coalgebra.comul a)) =
        coeffXLin a • (1 : Sweedler ℚ)) ∧
      ¬ IsAdInvariant ℚ (coeffXLin : Sweedler ℚ →ₗ[ℚ] ℚ) :=
  ⟨rid_lTensor_coeffXLin_comul, sweedler_not_invariant _ (by simp)⟩

/-- In Sweedler's algebra the elements `a ▷ b - ε a • b` span the plane of `x` and `g x`, so the
coinvariants of the adjoint action have rank two. -/
theorem sweedler_span_adjoint_sub :
    Submodule.span ℚ (Set.range fun p : Sweedler ℚ × Sweedler ℚ =>
        adjoint ℚ p.1 p.2 - Coalgebra.counit (R := ℚ) p.1 • p.2) =
      Submodule.span ℚ {x, g * x} := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨⟨a, b⟩, rfl⟩
    obtain ⟨f, hf1, hfg, hfx, hfgx, hf⟩ := sweedler_exists_invariant
    rw [g_mul_x] at hfgx
    have hf' : f = coeffGLin := by
      ext <;> simp [hf1, hfg, hfx, hfgx]
    subst hf'
    have hG : (adjoint ℚ a b - Coalgebra.counit (R := ℚ) a • b).coeffG = 0 := by
      have := hf a b
      simp only [coeffGLin_apply] at this
      simp [this]
    have hε : Coalgebra.counit (R := ℚ) (adjoint ℚ a b - Coalgebra.counit (R := ℚ) a • b) = 0 := by
      rw [map_sub, map_smul, counit_adjoint, smul_eq_mul, sub_self]
    have h1 : (adjoint ℚ a b - Coalgebra.counit (R := ℚ) a • b).coeffOne = 0 := by
      have : Coalgebra.counit (R := ℚ) (adjoint ℚ a b - Coalgebra.counit (R := ℚ) a • b) =
          (adjoint ℚ a b - Coalgebra.counit (R := ℚ) a • b).coeffOne +
            (adjoint ℚ a b - Coalgebra.counit (R := ℚ) a • b).coeffG := rfl
      rw [hε, hG, add_zero] at this
      exact this.symm
    simp only [SetLike.mem_coe]
    rw [eq_sum (adjoint ℚ a b - Coalgebra.counit (R := ℚ) a • b), h1, hG, zero_smul, zero_smul,
      zero_add, zero_add, ← g_mul_x]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  · rw [Submodule.span_le]
    rintro w (rfl | rfl)
    · have h : (x : Sweedler ℚ) = (1 / 2 : ℚ) •
          (adjoint ℚ (x : Sweedler ℚ) g - Coalgebra.counit (R := ℚ) (x : Sweedler ℚ) • g) := by
        rw [sweedler_x_g]
        ext <;> simp
      simp only [SetLike.mem_coe]
      rw [h]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(x, g), rfl⟩)
    · have h : (g * x : Sweedler ℚ) = (-1 / 2 : ℚ) •
          (adjoint ℚ (g : Sweedler ℚ) (g * x) -
            Coalgebra.counit (R := ℚ) (g : Sweedler ℚ) • (g * x)) := by
        rw [adjoint_of_isGroupLikeElem isGroupLikeElem_g, antipode_g]
        ext <;> norm_num
      simp only [SetLike.mem_coe]
      rw [h]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(g, g * x), rfl⟩)

end Sweedler

end Hopf.AdjointSanity
