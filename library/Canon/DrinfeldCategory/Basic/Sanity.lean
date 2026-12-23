import Canon.DrinfeldCategory.Basic
import Canon.DrinfeldCategory.Tensor
import Canon.Hadic.Basic.Sanity
import Canon.Hadic.Module
import Canon.Lemmas.DrinfeldCategory.EnvelopingAction
import Canon.Lemmas.Hadic.FormalSeries
import Mathlib.Algebra.Lie.Classical
import Mathlib.Algebra.Lie.Matrix
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# Tests for topologically free modules of a Lie algebra

An object is the module `V[[ℏ]]` of formal series `∑ vₙ ℏⁿ`, read as the sequences of their
coefficients, with an action of the Lie algebra.  The tests first read it through the
series `ρ` of endomorphisms: the action on series, the examples `M[[ℏ]]` of a Lie module
`M`, an action that depends on `ℏ`, the morphisms as the maps of series that commute with `ℏ`
and with the action, and the use of freeness.

The section on formal series shows that an object is determined by `V` and `ρ` and computes
the action of `U(g)[[ℏ]]` that it carries: the variable acts as the multiplication by `ℏ`, a
constant series of the enveloping algebra by the extension of `ρ`, and every series by the
resulting formula; the law on power series of scalars is needed for this.  It then compares with modules over the power
series ring of `k`: the module `V[[ℏ]]` of an object is topologically free, and every
topologically free module with an action of the Lie algebra, or of the ring `U(g)[[ℏ]]`, by
linear endomorphisms is isomorphic to the module of an object; the morphisms are the linear
maps that commute with the action.  The last section links the objects with the topologically
free modules over the algebra `U(g)[[ℏ]]` given by a series of endomorphisms: the two kinds of
objects correspond bijectively, and they have the same morphisms.
-/

namespace TopologicallyFreeLieModule

universe u

open CategoryTheory Finset

attribute [local instance] LieRing.ofAssociativeRing

section Action

variable {k : Type u} [CommRing k] {g : Type u} [LieRing g] [LieAlgebra k g]

/-- The action is a Lie algebra action by series: a bracket acts as the commutator. -/
theorem ρ_lie (X : TopologicallyFreeLieModule k g) (x y : g) :
    X.ρ ⁅x, y⁆ = X.ρ x * X.ρ y - X.ρ y * X.ρ x := by
  rw [LieHom.map_lie, Ring.lie_def]

/-- The constant terms of the action make `V` a module of the Lie algebra. -/
theorem coeff_zero_ρ_lie (X : TopologicallyFreeLieModule k g) (x y : g) :
    PowerSeries.coeff 0 (X.ρ ⁅x, y⁆) =
      PowerSeries.coeff 0 (X.ρ x) ∘ₗ PowerSeries.coeff 0 (X.ρ y) -
        PowerSeries.coeff 0 (X.ρ y) ∘ₗ PowerSeries.coeff 0 (X.ρ x) := by
  rw [ρ_lie, map_sub, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  simp [Module.End.mul_eq_comp]

/-- The endomorphism of `V[[ℏ]]`, the formal series `∑ vₙ ℏⁿ` being the sequence of its
coefficients, by which `x` acts. -/
noncomputable def action (X : TopologicallyFreeLieModule k g) (x : g) (v : ℕ → X.V) : ℕ → X.V :=
  FormalHom.applySeries (FormalHom.ofSeries (X.ρ x)) v

theorem action_apply (X : TopologicallyFreeLieModule k g) (x : g) (v : ℕ → X.V) (n : ℕ) :
    X.action x v n = ∑ p ∈ antidiagonal n, PowerSeries.coeff p.1 (X.ρ x) (v p.2) :=
  rfl

/-- The action on `V[[ℏ]]` satisfies the law of a module of a Lie algebra. -/
theorem action_lie (X : TopologicallyFreeLieModule k g) (x y : g) (v : ℕ → X.V) :
    X.action ⁅x, y⁆ v = X.action x (X.action y v) - X.action y (X.action x v) := by
  unfold action
  rw [ρ_lie, FormalHom.ofSeries_sub, FormalHom.sub_applySeries, FormalHom.ofSeries_mul,
    FormalHom.ofSeries_mul, FormalHom.applySeries_comp, FormalHom.applySeries_comp]

theorem action_add_left (X : TopologicallyFreeLieModule k g) (x y : g) (v : ℕ → X.V) :
    X.action (x + y) v = X.action x v + X.action y v := by
  unfold action
  rw [map_add, FormalHom.ofSeries_add, FormalHom.add_applySeries]

theorem action_smul_left (X : TopologicallyFreeLieModule k g) (c : k) (x : g) (v : ℕ → X.V) :
    X.action (c • x) v = c • X.action x v := by
  unfold action
  rw [map_smul, FormalHom.ofSeries_smul, FormalHom.smul_applySeries]

theorem action_add (X : TopologicallyFreeLieModule k g) (x : g) (v w : ℕ → X.V) :
    X.action x (v + w) = X.action x v + X.action x w :=
  FormalHom.applySeries_add _ v w

/-- The action commutes with multiplication by `ℏ`. -/
theorem action_shift (X : TopologicallyFreeLieModule k g) (x : g) (v : ℕ → X.V) :
    X.action x (FormalHom.shift v) = FormalHom.shift (X.action x v) :=
  FormalHom.applySeries_shift _ v

/-- The action commutes with multiplication by every power series of scalars. -/
theorem action_scalar (X : TopologicallyFreeLieModule k g) (x : g) (c : PowerSeries k)
    (v : ℕ → X.V) :
    X.action x (FormalHom.applySeries (FormalHom.scalar X.V c) v) =
      FormalHom.applySeries (FormalHom.scalar X.V c) (X.action x v) :=
  FormalHom.applySeries_scalar _ c v

end Action

section RankOne

variable {k : Type u} [CommRing k] {g : Type u} [LieRing g] [LieAlgebra k g]

/-- Endomorphisms of a module of rank one commute. -/
theorem end_mul_comm_of_linearEquiv {V : Type u} [AddCommGroup V] [Module k V] (e : V ≃ₗ[k] k)
    (a b : Module.End k V) : a * b = b * a := by
  have key : ∀ c : Module.End k V, c = e (c (e.symm 1)) • LinearMap.id := by
    intro c
    ext v
    have hv : v = e v • e.symm 1 := by
      rw [← map_smul, smul_eq_mul, mul_one, LinearEquiv.symm_apply_apply]
    have hc : c (e.symm 1) = e (c (e.symm 1)) • e.symm 1 := by
      rw [← map_smul, smul_eq_mul, mul_one, LinearEquiv.symm_apply_apply]
    rw [LinearMap.smul_apply, LinearMap.id_apply]
    conv_lhs => rw [hv, map_smul, hc, smul_smul, mul_comm, ← smul_smul, ← hv]
  rw [key a, key b]
  ext v
  simp [smul_smul, mul_comm]

/-- Power series of endomorphisms of a module of rank one commute. -/
theorem series_mul_comm_of_linearEquiv {V : Type u} [AddCommGroup V] [Module k V]
    (e : V ≃ₗ[k] k) (a b : PowerSeries (Module.End k V)) : a * b = b * a := by
  refine PowerSeries.ext fun n => ?_
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul, ← Finset.Nat.sum_antidiagonal_swap]
  exact Finset.sum_congr rfl fun p _ => end_mul_comm_of_linearEquiv e _ _

/-- On a topologically free module of rank one every bracket acts by zero. -/
theorem ρ_lie_eq_zero_of_rank_one (X : TopologicallyFreeLieModule k g) (e : X.V ≃ₗ[k] k)
    (x y : g) : X.ρ ⁅x, y⁆ = 0 := by
  rw [ρ_lie, series_mul_comm_of_linearEquiv e, sub_self]

/-- A topologically free module of rank one of a perfect Lie algebra has the zero action. -/
theorem ρ_eq_zero_of_rank_one (X : TopologicallyFreeLieModule k g) (e : X.V ≃ₗ[k] k)
    (hg : ∀ z : g, z ∈ Submodule.span k (Set.range fun p : g × g => ⁅p.1, p.2⁆)) (x : g) :
    X.ρ x = 0 := by
  have h : Submodule.span k (Set.range fun p : g × g => ⁅p.1, p.2⁆) ≤
      LinearMap.ker (X.ρ : g →ₗ[k] PowerSeries (Module.End k X.V)) := by
    rw [Submodule.span_le]
    rintro _ ⟨p, rfl⟩
    exact ρ_lie_eq_zero_of_rank_one X e p.1 p.2
  exact h (hg x)

/-- Between topologically free modules of rank one of a perfect Lie algebra, every series of
linear maps is equivariant. -/
theorem isEquivariant_of_rank_one (X Y : TopologicallyFreeLieModule k g) (eX : X.V ≃ₗ[k] k)
    (eY : Y.V ≃ₗ[k] k)
    (hg : ∀ z : g, z ∈ Submodule.span k (Set.range fun p : g × g => ⁅p.1, p.2⁆))
    (f : ℕ → (X.V →ₗ[k] Y.V)) : IsEquivariant X Y f := fun x => by
  rw [ρ_eq_zero_of_rank_one X eX hg, ρ_eq_zero_of_rank_one Y eY hg, FormalHom.ofSeries_zero,
    FormalHom.ofSeries_zero, FormalHom.comp_zero, FormalHom.zero_comp]

/-- The Lie algebra of two by two rational matrices of trace zero is perfect. -/
theorem sl_two_mem_span_lie (z : LieAlgebra.SpecialLinear.sl (Fin 2) ℚ) :
    z ∈ Submodule.span ℚ (Set.range fun p :
      LieAlgebra.SpecialLinear.sl (Fin 2) ℚ × LieAlgebra.SpecialLinear.sl (Fin 2) ℚ =>
        ⁅p.1, p.2⁆) := by
  let E : LieAlgebra.SpecialLinear.sl (Fin 2) ℚ :=
    LieAlgebra.SpecialLinear.single (0 : Fin 2) 1 (by decide) (1 : ℚ)
  let F : LieAlgebra.SpecialLinear.sl (Fin 2) ℚ :=
    LieAlgebra.SpecialLinear.single (1 : Fin 2) 0 (by decide) (1 : ℚ)
  let H : LieAlgebra.SpecialLinear.sl (Fin 2) ℚ :=
    LieAlgebra.SpecialLinear.singleSubSingle (0 : Fin 2) 1 (1 : ℚ)
  have htr : z.1 1 1 = - z.1 0 0 := by
    have h := z.2
    have h1 : Matrix.trace z.1 = 0 := h
    rw [Matrix.trace, Fin.sum_univ_two] at h1
    simp only [Matrix.diag_apply] at h1
    linarith
  have hz : z = (z.1 0 1 / 2) • ⁅H, E⁆ + (-(z.1 1 0) / 2) • ⁅H, F⁆ + z.1 0 0 • ⁅E, F⁆ := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [E, F, H, Ring.lie_def, Matrix.mul_apply, Matrix.single, htr]
    all_goals ring
  rw [hz]
  refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(H, E), rfl⟩)
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(H, F), rfl⟩)
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(E, F), rfl⟩)

/-- Between topologically free modules of rank one of the Lie algebra of two by two rational
matrices of trace zero, every series of linear maps is a morphism: these modules have the zero
action. -/
theorem isEquivariant_sl_two_of_rank_one
    (X Y : TopologicallyFreeLieModule ℚ (LieAlgebra.SpecialLinear.sl (Fin 2) ℚ))
    (eX : X.V ≃ₗ[ℚ] ℚ) (eY : Y.V ≃ₗ[ℚ] ℚ) (f : ℕ → (X.V →ₗ[ℚ] Y.V)) : IsEquivariant X Y f :=
  isEquivariant_of_rank_one X Y eX eY sl_two_mem_span_lie f

end RankOne

section Examples

variable (k : Type u) [CommRing k] (g : Type u) [LieRing g] [LieAlgebra k g]

/-- The algebra map from an algebra `A` to its power series sending `a` to the series with
constant term `a` and no other term. -/
noncomputable def constSeries (A : Type u) [Ring A] [Algebra k A] : A →ₐ[k] PowerSeries A :=
  { (PowerSeries.C : A →+* PowerSeries A) with
    commutes' := fun c => (PowerSeries.algebraMap_apply (R := k) (A := A) (r := c)).symm }

/-- The topologically free module `M[[ℏ]]` made from a module `M` of the Lie algebra `g` that is
free over `k`: an element of `g` acts on each coefficient. -/
noncomputable def ofLieModule (M : Type u) [AddCommGroup M] [Module k M] [Module.Free k M]
    [LieRingModule g M] [LieModule k g M] : TopologicallyFreeLieModule k g :=
  ofFormalAction M ((constSeries k (Module.End k M)).toLieHom.comp (LieModule.toEnd k g M))

variable (M : Type u) [AddCommGroup M] [Module k M] [Module.Free k M] [LieRingModule g M]
  [LieModule k g M]

theorem ofLieModule_ρ (x : g) :
    (ofLieModule k g M).ρ x = PowerSeries.C (LieModule.toEnd k g M x) :=
  ρ_ofFormalAction_apply M _ x

theorem ofSeries_ofLieModule_ρ (x : g) :
    FormalHom.ofSeries ((ofLieModule k g M).ρ x) = FormalHom.const (LieModule.toEnd k g M x) := by
  funext n
  rw [ofLieModule_ρ]
  change PowerSeries.coeff n (PowerSeries.C (LieModule.toEnd k g M x)) = _
  rw [PowerSeries.coeff_C]
  rfl

/-- On `M[[ℏ]]` an element of `g` acts coefficient by coefficient. -/
theorem ofLieModule_action (x : g) (v : ℕ → M) (n : ℕ) :
    (ofLieModule k g M).action x v n = ⁅x, v n⁆ := by
  have h : (ofLieModule k g M).action x v =
      FormalHom.applySeries (FormalHom.const (LieModule.toEnd k g M x)) v :=
    congrArg (fun a : ℕ → (M →ₗ[k] M) => FormalHom.applySeries a v)
      (ofSeries_ofLieModule_ρ k g M x)
  rw [h, FormalHom.applySeries_const]
  rfl

/-- The objects include the modules `M[[ℏ]]` of the modules `M` of the Lie algebra that are free
over `k`: some object has as constant terms a copy of `M`, on whose constant series every `x` acts
by the action of `x` on `M`, in every degree. -/
theorem exists_toEnd_single_eq_lie :
    ∃ (X : TopologicallyFreeLieModule k g) (e : X.V ≃+ M), ∀ (x : g) (u : X.V) (n : ℕ),
      e ((X.toEnd x (FormalHom.Series.mk (Pi.single 0 u))).coeff n) =
        if n = 0 then ⁅x, e u⁆ else 0 := by
  refine ⟨ofLieModule k g M, AddEquiv.refl M, fun x u n => ?_⟩
  change ((ofLieModule k g M).toEnd x (FormalHom.Series.mk (Pi.single 0 u))).coeff n = _
  refine (FormalHom.Series.coeff_endEquiv_symm_apply
    ((ofLieModule k g M).toEnd x) n u).symm.trans ?_
  refine (congrArg (fun a : PowerSeries (Module.End k M) => PowerSeries.coeff n a u)
    (ofLieModule_ρ k g M x)).trans ?_
  rw [PowerSeries.coeff_C]
  split_ifs <;> rfl

/-- The topologically free module `V[[ℏ]]` on which `g` acts by zero. -/
noncomputable def trivial (V : Type u) [AddCommGroup V] [Module k V] [Module.Free k V] :
    TopologicallyFreeLieModule k g :=
  ofFormalAction V 0

theorem trivial_ρ (V : Type u) [AddCommGroup V] [Module k V] [Module.Free k V] (x : g) :
    (trivial k g V).ρ x = 0 :=
  ρ_ofFormalAction_apply V 0 x

theorem trivial_action (V : Type u) [AddCommGroup V] [Module k V] [Module.Free k V] (x : g)
    (v : ℕ → V) : (trivial k g V).action x v = 0 := by
  have h : (trivial k g V).action x v =
      FormalHom.applySeries (FormalHom.ofSeries (0 : PowerSeries (Module.End k V))) v :=
    congrArg (fun a : PowerSeries (Module.End k V) =>
      FormalHom.applySeries (FormalHom.ofSeries a) v) (trivial_ρ k g V x)
  rw [h, FormalHom.ofSeries_zero]
  exact FormalHom.zero_applySeries v

/-- The module `k[[ℏ]]` on which `x` in the abelian Lie algebra `k` acts as multiplication by
the scalar `x`. -/
noncomputable def scalarModule : TopologicallyFreeLieModule k k :=
  ofFormalAction k (Algebra.ofId k (PowerSeries (Module.End k k))).toLieHom

theorem scalarModule_ρ (x : k) :
    (scalarModule k).ρ x = algebraMap k (PowerSeries (Module.End k k)) x :=
  ρ_ofFormalAction_apply k _ x

theorem ofSeries_scalarModule_ρ (x : k) :
    FormalHom.ofSeries ((scalarModule k).ρ x) =
      FormalHom.const (x • (LinearMap.id : k →ₗ[k] k)) := by
  funext n
  rw [scalarModule_ρ]
  change PowerSeries.coeff n (algebraMap k (PowerSeries (Module.End k k)) x) = _
  rw [PowerSeries.algebraMap_apply, PowerSeries.coeff_C, Algebra.algebraMap_eq_smul_one]
  rfl

theorem scalarModule_action (x : k) (v : ℕ → k) : (scalarModule k).action x v = x • v := by
  have h : (scalarModule k).action x v =
      FormalHom.applySeries (FormalHom.const (x • (LinearMap.id : k →ₗ[k] k))) v :=
    congrArg (fun a : ℕ → (k →ₗ[k] k) => FormalHom.applySeries a v)
      (ofSeries_scalarModule_ρ k x)
  rw [h, FormalHom.applySeries_const]
  rfl

/-- The Lie algebra homomorphism from the abelian Lie algebra `k` to the power series of
endomorphisms of `k` that sends `x` to `ℏ x`. -/
noncomputable def hbarLieHom : k →ₗ⁅k⁆ PowerSeries (Module.End k k) :=
  { toLinearMap := LinearMap.toSpanSingleton k (PowerSeries (Module.End k k)) PowerSeries.X
    map_lie' := fun {x y} => by
      change ⁅x, y⁆ • (PowerSeries.X : PowerSeries (Module.End k k)) =
        ⁅x • (PowerSeries.X : PowerSeries (Module.End k k)), y • PowerSeries.X⁆
      rw [Ring.lie_def, Ring.lie_def, mul_comm x y, sub_self, zero_smul, smul_mul_smul_comm,
        smul_mul_smul_comm, mul_comm x y, sub_self] }

/-- The module `k[[ℏ]]` on which `x` in the abelian Lie algebra `k` acts as multiplication by
`ℏ x`: its action is not constant in `ℏ`. -/
noncomputable def hbarModule : TopologicallyFreeLieModule k k :=
  ofFormalAction k (hbarLieHom k)

theorem hbarModule_ρ (x : k) :
    (hbarModule k).ρ x = x • (PowerSeries.X : PowerSeries (Module.End k k)) :=
  ρ_ofFormalAction_apply k (hbarLieHom k) x

theorem ofSeries_hbarModule_ρ (x : k) :
    FormalHom.ofSeries ((hbarModule k).ρ x) =
      x • FormalHom.scalar k (PowerSeries.X : PowerSeries k) := by
  funext n
  rw [hbarModule_ρ]
  change PowerSeries.coeff n (x • (PowerSeries.X : PowerSeries (Module.End k k))) =
    x • (PowerSeries.coeff n (PowerSeries.X : PowerSeries k) • (LinearMap.id : k →ₗ[k] k))
  rw [PowerSeries.coeff_smul, PowerSeries.coeff_X, PowerSeries.coeff_X]
  split_ifs
  · rw [one_smul]
    rfl
  · rw [zero_smul]

/-- On `hbarModule k` the element `x` acts as multiplication by `ℏ x`. -/
theorem hbarModule_action (x : k) (v : ℕ → k) :
    (hbarModule k).action x v = FormalHom.shift (x • v) := by
  have h : (hbarModule k).action x v = FormalHom.applySeries
      (x • FormalHom.scalar k (PowerSeries.X : PowerSeries k)) v :=
    congrArg (fun a : ℕ → (k →ₗ[k] k) => FormalHom.applySeries a v)
      (ofSeries_hbarModule_ρ k x)
  rw [h, FormalHom.smul_applySeries, FormalHom.applySeries_scalar_X]
  funext n
  rcases n with _ | n <;> simp

/-- The constant terms of the action on `hbarModule k` vanish, as for the zero action. -/
theorem coeff_zero_hbarModule_ρ (x : k) : PowerSeries.coeff 0 ((hbarModule k).ρ x) = 0 := by
  refine (congrArg (PowerSeries.coeff 0) (hbarModule_ρ k x)).trans ?_
  change PowerSeries.coeff 0 (x • (PowerSeries.X : PowerSeries (Module.End k k))) = 0
  rw [PowerSeries.coeff_smul, PowerSeries.coeff_zero_X, smul_zero]

end Examples

section Morphisms

variable {k : Type u} [CommRing k] {g : Type u} [LieRing g] [LieAlgebra k g]

/-- The identity morphism is the series with constant term the identity map. -/
theorem id_val (X : TopologicallyFreeLieModule k g) :
    (𝟙 X : X ⟶ X).1 = FormalHom.const LinearMap.id :=
  rfl

/-- Composition of morphisms is the Cauchy product of series of linear maps. -/
theorem comp_val {X Y Z : TopologicallyFreeLieModule k g} (f : X ⟶ Y) (f' : Y ⟶ Z) (n : ℕ) :
    (f ≫ f').1 n = ∑ p ∈ antidiagonal n, f'.1 p.1 ∘ₗ f.1 p.2 :=
  rfl

/-- A series of linear maps is equivariant exactly when the map of formal series that it
gives intertwines the actions of every element of `g`. -/
theorem isEquivariant_iff_action (X Y : TopologicallyFreeLieModule k g)
    (f : ℕ → (X.V →ₗ[k] Y.V)) :
    IsEquivariant X Y f ↔ ∀ (x : g) (v : ℕ → X.V),
      FormalHom.applySeries f (X.action x v) = Y.action x (FormalHom.applySeries f v) := by
  constructor
  · intro h x v
    unfold action
    rw [← FormalHom.applySeries_comp, h x, FormalHom.applySeries_comp]
  · intro h x
    apply FormalHom.applySeries_injective
    funext v
    rw [FormalHom.applySeries_comp, FormalHom.applySeries_comp]
    exact h x v

/-- The map from `V[[ℏ]]` to `W[[ℏ]]` given by a morphism. -/
def seriesMap {X Y : TopologicallyFreeLieModule k g} (f : X ⟶ Y) (v : ℕ → X.V) : ℕ → Y.V :=
  FormalHom.applySeries f.1 v

theorem seriesMap_id (X : TopologicallyFreeLieModule k g) (v : ℕ → X.V) : seriesMap (𝟙 X) v = v :=
  FormalHom.applySeries_const_id v

theorem seriesMap_comp {X Y Z : TopologicallyFreeLieModule k g} (f : X ⟶ Y) (f' : Y ⟶ Z)
    (v : ℕ → X.V) : seriesMap (f ≫ f') v = seriesMap f' (seriesMap f v) :=
  FormalHom.applySeries_comp f'.1 f.1 v

/-- The map of a morphism intertwines the actions of `g`. -/
theorem seriesMap_action {X Y : TopologicallyFreeLieModule k g} (f : X ⟶ Y) (x : g) (v : ℕ → X.V) :
    seriesMap f (X.action x v) = Y.action x (seriesMap f v) :=
  (isEquivariant_iff_action X Y f.1).1 f.2 x v

theorem seriesMap_add {X Y : TopologicallyFreeLieModule k g} (f : X ⟶ Y) (v w : ℕ → X.V) :
    seriesMap f (v + w) = seriesMap f v + seriesMap f w :=
  FormalHom.applySeries_add f.1 v w

theorem seriesMap_smul {X Y : TopologicallyFreeLieModule k g} (f : X ⟶ Y) (c : k) (v : ℕ → X.V) :
    seriesMap f (c • v) = c • seriesMap f v :=
  FormalHom.applySeries_smul f.1 c v

/-- The map of a morphism commutes with multiplication by `ℏ`. -/
theorem seriesMap_shift {X Y : TopologicallyFreeLieModule k g} (f : X ⟶ Y) (v : ℕ → X.V) :
    seriesMap f (FormalHom.shift v) = FormalHom.shift (seriesMap f v) :=
  FormalHom.applySeries_shift f.1 v

/-- The map of a morphism commutes with multiplication by power series of scalars. -/
theorem seriesMap_scalar {X Y : TopologicallyFreeLieModule k g} (f : X ⟶ Y) (c : PowerSeries k)
    (v : ℕ → X.V) :
    seriesMap f (FormalHom.applySeries (FormalHom.scalar X.V c) v) =
      FormalHom.applySeries (FormalHom.scalar Y.V c) (seriesMap f v) :=
  FormalHom.applySeries_scalar f.1 c v

/-- A morphism is determined by its map of formal series. -/
theorem seriesMap_injective {X Y : TopologicallyFreeLieModule k g} :
    Function.Injective (seriesMap : (X ⟶ Y) → (ℕ → X.V) → ℕ → Y.V) := fun _ _ h =>
  Subtype.ext (FormalHom.applySeries_injective h)

/-- The morphisms from `X` to `Y` are exactly the maps from `V[[ℏ]]` to `W[[ℏ]]` that are
additive, homogeneous over `k`, commute with multiplication by `ℏ`, and intertwine the actions
of `g`. -/
theorem existsUnique_seriesMap_eq {X Y : TopologicallyFreeLieModule k g} (F : (ℕ → X.V) → (ℕ → Y.V))
    (hadd : ∀ v w, F (v + w) = F v + F w) (hsmul : ∀ (c : k) (v : ℕ → X.V), F (c • v) = c • F v)
    (hshift : ∀ v, F (FormalHom.shift v) = FormalHom.shift (F v))
    (hact : ∀ (x : g) (v : ℕ → X.V), F (X.action x v) = Y.action x (F v)) :
    ∃! f : X ⟶ Y, seriesMap f = F := by
  obtain ⟨a, ha, -⟩ := FormalHom.existsUnique_applySeries F hadd hsmul hshift
  have hF : FormalHom.applySeries a = F := funext fun v => (ha v).symm
  have heq : IsEquivariant X Y a := by
    rw [isEquivariant_iff_action]
    intro x v
    rw [hF]
    exact hact x v
  exact ⟨⟨a, heq⟩, hF, fun f' hf' => seriesMap_injective (hf'.trans hF.symm)⟩

/-- A morphism is an isomorphism exactly when its constant term is bijective. -/
theorem isIso_iff_bijective {X Y : TopologicallyFreeLieModule k g} (f : X ⟶ Y) :
    IsIso f ↔ Function.Bijective (f.1 0) := by
  constructor
  · rintro ⟨f', h₁, h₂⟩
    exact FormalHom.bijective_of_inverse (congrArg Subtype.val h₁) (congrArg Subtype.val h₂)
  · intro h
    obtain ⟨a, h₁, h₂⟩ := FormalHom.exists_inverse_of_bijective f.1 h
    exact ⟨⟨a, fun x => FormalHom.comp_eq_comp_of_inverse (f.2 x) h₁ h₂⟩, Subtype.ext h₁,
      Subtype.ext h₂⟩

end Morphisms

section LieModules

variable (k : Type u) [CommRing k] (g : Type u) [LieRing g] [LieAlgebra k g]
variable (M : Type u) [AddCommGroup M] [Module k M] [Module.Free k M] [LieRingModule g M]
  [LieModule k g M]
variable (N : Type u) [AddCommGroup N] [Module k N] [Module.Free k N] [LieRingModule g N]
  [LieModule k g N]

/-- The morphisms from `M[[ℏ]]` to `N[[ℏ]]` are the series of homomorphisms of modules of `g`
from `M` to `N`. -/
theorem isEquivariant_ofLieModule_iff (f : ℕ → (M →ₗ[k] N)) :
    IsEquivariant (ofLieModule k g M) (ofLieModule k g N) f ↔
      ∀ (n : ℕ) (x : g) (m : M), f n ⁅x, m⁆ = ⁅x, f n m⁆ := by
  have h : IsEquivariant (ofLieModule k g M) (ofLieModule k g N) f ↔
      ∀ x : g, FormalHom.comp f (FormalHom.const (LieModule.toEnd k g M x)) =
        FormalHom.comp (FormalHom.const (LieModule.toEnd k g N x)) f := by
    refine forall_congr' fun x => ?_
    rw [ofSeries_ofLieModule_ρ, ofSeries_ofLieModule_ρ]
    rfl
  rw [h]
  constructor
  · intro h n x m
    have h1 := congrFun (h x) n
    rw [FormalHom.comp_const, FormalHom.const_comp] at h1
    exact LinearMap.congr_fun h1 m
  · intro h x
    rw [FormalHom.comp_const, FormalHom.const_comp]
    funext n
    ext m
    exact h n x m

variable {k g M N}

/-- A homomorphism of modules of `g` gives a morphism, constant in `ℏ`, of the topologically
free modules. -/
noncomputable def ofLieModuleHom (φ : M →ₗ⁅k,g⁆ N) : ofLieModule k g M ⟶ ofLieModule k g N :=
  ⟨FormalHom.const φ.toLinearMap, (isEquivariant_ofLieModule_iff k g M N _).2 fun n x m => by
    rcases n with _ | n
    · exact φ.map_lie x m
    · exact (lie_zero x).symm⟩

theorem seriesMap_ofLieModuleHom (φ : M →ₗ⁅k,g⁆ N) (v : ℕ → M) (n : ℕ) :
    seriesMap (ofLieModuleHom φ) v n = φ (v n) :=
  congrFun (FormalHom.applySeries_const φ.toLinearMap v) n

theorem ofLieModuleHom_id : ofLieModuleHom (LieModuleHom.id : M →ₗ⁅k,g⁆ M) = 𝟙 _ :=
  rfl

theorem ofLieModuleHom_comp {P : Type u} [AddCommGroup P] [Module k P] [Module.Free k P]
    [LieRingModule g P] [LieModule k g P] (φ : M →ₗ⁅k,g⁆ N) (ψ : N →ₗ⁅k,g⁆ P) :
    ofLieModuleHom (ψ.comp φ) = ofLieModuleHom φ ≫ ofLieModuleHom ψ :=
  Subtype.ext (FormalHom.const_comp_const ψ.toLinearMap φ.toLinearMap).symm

end LieModules

section Standard

/-- The module `(ℚ²)[[ℏ]]` of the Lie algebra of two by two rational matrices of trace zero,
which act on each coefficient by multiplication of a matrix with a vector. -/
noncomputable def standard : TopologicallyFreeLieModule ℚ (LieAlgebra.SpecialLinear.sl (Fin 2) ℚ) :=
  ofLieModule ℚ (LieAlgebra.SpecialLinear.sl (Fin 2) ℚ) (Fin 2 → ℚ)

theorem standard_action (x : LieAlgebra.SpecialLinear.sl (Fin 2) ℚ) (v : ℕ → Fin 2 → ℚ) (n : ℕ) :
    standard.action x v n = (x : Matrix (Fin 2) (Fin 2) ℚ).mulVec (v n) :=
  ofLieModule_action ℚ (LieAlgebra.SpecialLinear.sl (Fin 2) ℚ) (Fin 2 → ℚ) x v n

/-- The endomorphisms of the standard module are the series of scalars. -/
theorem standard_end_eq_smul (f : standard ⟶ standard) (n : ℕ) :
    ∃ c : ℚ, f.1 n = c • (LinearMap.id : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ)) := by
  let a : ℕ → ((Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ)) := f.1
  have ha : IsEquivariant (ofLieModule ℚ (LieAlgebra.SpecialLinear.sl (Fin 2) ℚ) (Fin 2 → ℚ))
      (ofLieModule ℚ (LieAlgebra.SpecialLinear.sl (Fin 2) ℚ) (Fin 2 → ℚ)) a := f.2
  have h := (isEquivariant_ofLieModule_iff ℚ (LieAlgebra.SpecialLinear.sl (Fin 2) ℚ)
    (Fin 2 → ℚ) (Fin 2 → ℚ) a).1 ha n
  let A : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) := a n
  let E : LieAlgebra.SpecialLinear.sl (Fin 2) ℚ :=
    LieAlgebra.SpecialLinear.single (0 : Fin 2) 1 (by decide) (1 : ℚ)
  let F : LieAlgebra.SpecialLinear.sl (Fin 2) ℚ :=
    LieAlgebra.SpecialLinear.single (1 : Fin 2) 0 (by decide) (1 : ℚ)
  have hE : ∀ v : Fin 2 → ℚ, A ((E : Matrix (Fin 2) (Fin 2) ℚ).mulVec v) =
      (E : Matrix (Fin 2) (Fin 2) ℚ).mulVec (A v) := fun v => h E v
  have hF : ∀ v : Fin 2 → ℚ, A ((F : Matrix (Fin 2) (Fin 2) ℚ).mulVec v) =
      (F : Matrix (Fin 2) (Fin 2) ℚ).mulVec (A v) := fun v => h F v
  have e1 : (E : Matrix (Fin 2) (Fin 2) ℚ).mulVec ![0, 1] = ![1, 0] := by
    ext i
    fin_cases i <;> simp [E, Matrix.mulVec, dotProduct, Matrix.single]
  have e2 : (F : Matrix (Fin 2) (Fin 2) ℚ).mulVec ![1, 0] = ![0, 1] := by
    ext i
    fin_cases i <;> simp [F, Matrix.mulVec, dotProduct, Matrix.single]
  have a1 := hE ![0, 1]
  have a2 := hF ![1, 0]
  rw [e1] at a1
  rw [e2] at a2
  have b1 : A ![1, 0] 1 = 0 := by
    rw [a1]
    simp [E, Matrix.mulVec, dotProduct, Matrix.single]
  have b2 : A ![0, 1] 0 = 0 := by
    rw [a2]
    simp [F, Matrix.mulVec, dotProduct, Matrix.single]
  have b3 : A ![0, 1] 1 = A ![1, 0] 0 := by
    rw [a2]
    simp [F, Matrix.mulVec, dotProduct, Matrix.single]
  refine ⟨A ![1, 0] 0, ?_⟩
  change A = _
  apply LinearMap.ext
  intro v
  have hv : v = v 0 • ![1, 0] + v 1 • ![0, 1] := by
    ext j
    fin_cases j <;> simp
  rw [hv, map_add, map_smul, map_smul]
  ext i
  fin_cases i <;> simp [b1, b2, b3, mul_comm]

/-- The standard module is not isomorphic to `(ℚ²)[[ℏ]]` with the zero action. -/
theorem isEmpty_standard_iso_trivial :
    IsEmpty (standard ≅ trivial ℚ (LieAlgebra.SpecialLinear.sl (Fin 2) ℚ) (Fin 2 → ℚ)) := by
  refine ⟨fun e => ?_⟩
  have hbij : Function.Bijective (e.hom.1 0) := (isIso_iff_bijective e.hom).1 inferInstance
  let E : LieAlgebra.SpecialLinear.sl (Fin 2) ℚ :=
    LieAlgebra.SpecialLinear.single (0 : Fin 2) 1 (by decide) (1 : ℚ)
  let w : ℕ → Fin 2 → ℚ := Pi.single 0 ![0, 1]
  have h : seriesMap e.hom (standard.action E w) 0 = 0 :=
    (congrFun (seriesMap_action e.hom E w) 0).trans
      (congrFun (trivial_action ℚ (LieAlgebra.SpecialLinear.sl (Fin 2) ℚ) (Fin 2 → ℚ) E _) 0)
  have h2 : seriesMap e.hom (standard.action E w) 0 = e.hom.1 0 (standard.action E w 0) :=
    FormalHom.applySeries_zero _ _
  have hw : w 0 = ![0, 1] := by
    simp [w]
  have h5 : standard.action E w 0 = (E : Matrix (Fin 2) (Fin 2) ℚ).mulVec ![0, 1] :=
    (standard_action E w 0).trans (by rw [hw])
  have h1 : e.hom.1 0 ((E : Matrix (Fin 2) (Fin 2) ℚ).mulVec ![0, 1]) = 0 := by
    rw [← h5, ← h2]
    exact h
  have h3 : (E : Matrix (Fin 2) (Fin 2) ℚ).mulVec ![0, 1] = 0 :=
    hbij.1 (h1.trans (map_zero _).symm)
  have h4 := congrFun h3 0
  simp [E, Matrix.mulVec, dotProduct, Matrix.single] at h4

end Standard

section NonExamples

variable (k : Type u) [CommRing k]

/-- The identity series is not a morphism from `k[[ℏ]]` with the action by multiplication to
`k[[ℏ]]` with the zero action. -/
theorem not_isEquivariant_scalarModule_trivial [Nontrivial k] :
    ¬ IsEquivariant (scalarModule k) (trivial k k k) (FormalHom.const LinearMap.id) := by
  intro h
  have h1 := (isEquivariant_iff_action _ _ _).1 h (1 : k) (Pi.single 0 (1 : k) : ℕ → k)
  have h2 : FormalHom.applySeries (FormalHom.const (LinearMap.id : k →ₗ[k] k))
      ((1 : k) • (Pi.single 0 (1 : k) : ℕ → k)) = (0 : ℕ → k) := by
    rw [← scalarModule_action k 1 (Pi.single 0 (1 : k) : ℕ → k)]
    exact h1.trans (trivial_action k k k 1 _)
  rw [FormalHom.applySeries_const_id, one_smul] at h2
  have h3 := congrFun h2 0
  simp at h3

/-- Every morphism from `hbarModule k` to a module with the zero action vanishes. -/
theorem hom_hbarModule_trivial_eq_zero (V : Type u) [AddCommGroup V] [Module k V]
    [Module.Free k V] (f : hbarModule k ⟶ trivial k k V) : f.1 = 0 := by
  have key : ∀ w : ℕ → k, FormalHom.shift (seriesMap f w) = 0 := fun w =>
    calc FormalHom.shift (seriesMap f w) = seriesMap f (FormalHom.shift w) :=
          (seriesMap_shift f w).symm
      _ = seriesMap f ((hbarModule k).action 1 w) := by
          rw [hbarModule_action k 1 w, one_smul]
          rfl
      _ = (trivial k k V).action (1 : k) (seriesMap f w) := seriesMap_action f 1 w
      _ = 0 := trivial_action k k V 1 _
  apply FormalHom.applySeries_injective
  funext w n
  have h : seriesMap f w n = 0 := congrFun (key w) (n + 1)
  exact h.trans (congrFun (FormalHom.zero_applySeries w) n).symm

/-- The module `hbarModule k`, whose action vanishes modulo `ℏ`, is not isomorphic to `k[[ℏ]]`
with the zero action: the action of a topologically free module is not determined by its
constant terms. -/
theorem isEmpty_hbarModule_iso_trivial [Nontrivial k] :
    IsEmpty (hbarModule k ≅ trivial k k k) := by
  refine ⟨fun e => ?_⟩
  have h0 : e.hom.1 = 0 := hom_hbarModule_trivial_eq_zero k k e.hom
  have h1 : FormalHom.comp e.inv.1 e.hom.1 = FormalHom.const LinearMap.id :=
    congrArg Subtype.val e.hom_inv_id
  rw [h0, FormalHom.comp_zero] at h1
  have h2 : (0 : k →ₗ[k] k) (1 : k) = (LinearMap.id : k →ₗ[k] k) 1 :=
    LinearMap.congr_fun (congrFun h1 0) (1 : k)
  exact zero_ne_one h2

end NonExamples

section Free

variable {k : Type u} [CommRing k] {g : Type u} [LieRing g] [LieAlgebra k g]

/-- The module of constant terms has a basis. -/
theorem nonempty_basis (X : TopologicallyFreeLieModule k g) :
    ∃ ι : Type u, Nonempty (Module.Basis ι k X.V) :=
  ⟨_, ⟨Module.Free.chooseBasis k X.V⟩⟩

/-- Over a domain the module of constant terms has no torsion. -/
theorem smul_eq_zero_iff [IsDomain k] (X : TopologicallyFreeLieModule k g) (c : k) (v : X.V) :
    c • v = 0 ↔ c = 0 ∨ v = 0 :=
  smul_eq_zero

/-- Over a domain, `V[[ℏ]]` has no torsion over the ring of power series of scalars. -/
theorem series_smul_eq_zero_iff [IsDomain k] (X : TopologicallyFreeLieModule k g)
    (c : PowerSeries k) (v : ℕ → X.V) :
    FormalHom.applySeries (FormalHom.scalar X.V c) v = 0 ↔ c = 0 ∨ v = 0 :=
  FormalHom.applySeries_scalar_eq_zero_iff c v

/-- The group of order two is not the module of constant terms of a topologically free module
over the integers. -/
theorem not_exists_addEquiv_zmod_two (g : Type) [LieRing g] [LieAlgebra ℤ g] :
    ¬ ∃ X : TopologicallyFreeLieModule ℤ g, Nonempty (X.V ≃+ ZMod 2) := by
  rintro ⟨X, ⟨e⟩⟩
  have h : e.symm 1 + e.symm 1 = 0 := by
    rw [← _root_.map_add, show (1 : ZMod 2) + 1 = 0 from by decide, map_zero]
  rcases (smul_eq_zero_iff X (2 : ℤ) (e.symm 1)).1
    ((@two_smul ℤ X.V _ _ X.instModule (e.symm 1)).trans h) with h' | h'
  · exact two_ne_zero h'
  · exact one_ne_zero ((AddEquiv.map_eq_zero_iff e.symm).1 h')

/-- Over a field every vector space with an action by series is the module of coefficients of
a topologically free module with that action: no hypothesis of freeness is needed. -/
theorem ρ_ofFormalAction_of_field (K : Type u) [Field K] (g : Type u) [LieRing g] [LieAlgebra K g]
    (V : Type u) [AddCommGroup V] [Module K V] (r : g →ₗ⁅K⁆ PowerSeries (Module.End K V)) :
    (ofFormalAction V r).ρ = r :=
  ρ_ofFormalAction V r

end Free

section FormalSeries

variable {k : Type u} [CommRing k] {g : Type u} [LieRing g] [LieAlgebra k g]

/-- The endomorphism of the module `V[[ℏ]]` over the power series ring by which `x` acts. -/
noncomputable def actionEnd (X : TopologicallyFreeLieModule k g) (x : g) :
    Module.End (PowerSeries k) (FormalHom.Series X.V) :=
  FormalHom.Series.endEquiv (X.ρ x)

theorem coeff_actionEnd (X : TopologicallyFreeLieModule k g) (x : g)
    (v : FormalHom.Series X.V) : (X.actionEnd x v).coeff = X.action x v.coeff :=
  rfl

/-- The endomorphisms by which the Lie algebra acts on `V[[ℏ]]` satisfy the law of a module of
a Lie algebra. -/
theorem actionEnd_lie (X : TopologicallyFreeLieModule k g) (x y : g) :
    X.actionEnd ⁅x, y⁆ = X.actionEnd x * X.actionEnd y - X.actionEnd y * X.actionEnd x := by
  unfold actionEnd
  rw [ρ_lie, map_sub, map_mul, map_mul]

theorem actionEnd_add (X : TopologicallyFreeLieModule k g) (x y : g) :
    X.actionEnd (x + y) = X.actionEnd x + X.actionEnd y := by
  unfold actionEnd
  rw [map_add, map_add]

theorem actionEnd_smul (X : TopologicallyFreeLieModule k g) (c : k) (x : g) :
    X.actionEnd (c • x) = (PowerSeries.C c : PowerSeries k) • X.actionEnd x := by
  unfold actionEnd
  rw [map_smul, FormalHom.Series.endEquiv_smul]

/-- The constant series of an element `x` of the Lie algebra acts on `V[[ℏ]]` by the
endomorphism of the series `ρ x`. -/
theorem actionHom_C_ι (X : TopologicallyFreeLieModule k g) (x : g) :
    X.actionHom (PowerSeries.C (UniversalEnvelopingAlgebra.ι k x)) = X.actionEnd x :=
  (X.actionHom_C_ι_eq_toEnd x).trans
    (RingEquiv.apply_symm_apply FormalHom.Series.endEquiv _).symm

/-- The endomorphism by which `x` acts is the one that the object gives it. -/
theorem actionEnd_eq_toEnd (X : TopologicallyFreeLieModule k g) (x : g) :
    X.actionEnd x = X.toEnd x :=
  RingEquiv.apply_symm_apply FormalHom.Series.endEquiv _

/-- The coefficient of `ℏⁿ` of the series `ρ x` sends a vector `v` of `V` to the coefficient of
`ℏⁿ` of the image of the constant series `v` under the action of the constant series `x`. -/
theorem coeff_ρ_apply (X : TopologicallyFreeLieModule k g) (x : g) (n : ℕ) (v : X.V) :
    PowerSeries.coeff n (X.ρ x) v =
      (X.actionHom (PowerSeries.C (UniversalEnvelopingAlgebra.ι k x))
        (FormalHom.Series.mk (Pi.single 0 v))).coeff n := by
  rw [X.actionHom_C_ι_eq_toEnd]
  exact FormalHom.Series.coeff_endEquiv_symm_apply _ n v

/-- The variable of the power series over the enveloping algebra acts as the multiplication by
`ℏ`. -/
theorem actionHom_X (X : TopologicallyFreeLieModule k g) :
    X.actionHom PowerSeries.X =
      algebraMap (PowerSeries k) (Module.End (PowerSeries k) (FormalHom.Series X.V))
        PowerSeries.X := by
  have h := X.actionHom_map PowerSeries.X
  rwa [PowerSeries.map_X] at h

theorem coeff_actionHom_X (X : TopologicallyFreeLieModule k g) (v : FormalHom.Series X.V) :
    (X.actionHom PowerSeries.X v).coeff = FormalHom.shift v.coeff := by
  rw [actionHom_X, Module.algebraMap_end_apply, FormalHom.Series.coeff_X_smul]

/-- The law on the power series of scalars does not follow from the same law for the scalars
alone: a ring homomorphism from the series over the enveloping algebra of the Lie algebra of
rational numbers to the endomorphisms of `ℚ[[ℏ]]` can send the constant series of every
rational number to the multiplication by this number, and yet send the variable to zero and
not to the multiplication by `ℏ`. -/
theorem exists_ringHom_map_X_ne :
    ∃ Φ : PowerSeries (UniversalEnvelopingAlgebra ℚ ℚ) →+*
        Module.End (PowerSeries ℚ) (FormalHom.Series ℚ),
      (∀ c : ℚ, Φ (PowerSeries.C (algebraMap ℚ (UniversalEnvelopingAlgebra ℚ ℚ) c)) =
        algebraMap (PowerSeries ℚ) (Module.End (PowerSeries ℚ) (FormalHom.Series ℚ))
          (PowerSeries.C c)) ∧
      Φ PowerSeries.X ≠
        algebraMap (PowerSeries ℚ) (Module.End (PowerSeries ℚ) (FormalHom.Series ℚ))
          PowerSeries.X := by
  let ε : UniversalEnvelopingAlgebra ℚ ℚ →ₐ[ℚ] ℚ :=
    UniversalEnvelopingAlgebra.lift ℚ (0 : ℚ →ₗ⁅ℚ⁆ ℚ)
  refine ⟨(algebraMap (PowerSeries ℚ) (Module.End (PowerSeries ℚ) (FormalHom.Series ℚ))).comp
    ((PowerSeries.C : ℚ →+* PowerSeries ℚ).comp (ε.toRingHom.comp PowerSeries.constantCoeff)),
    fun c => ?_, fun h => ?_⟩
  · change algebraMap (PowerSeries ℚ) (Module.End (PowerSeries ℚ) (FormalHom.Series ℚ))
      (PowerSeries.C (ε (PowerSeries.constantCoeff
        (PowerSeries.C (algebraMap ℚ (UniversalEnvelopingAlgebra ℚ ℚ) c))))) = _
    rw [PowerSeries.constantCoeff_C, AlgHom.commutes]
    rfl
  · change algebraMap (PowerSeries ℚ) (Module.End (PowerSeries ℚ) (FormalHom.Series ℚ))
      (PowerSeries.C (ε (PowerSeries.constantCoeff
        (PowerSeries.X : PowerSeries (UniversalEnvelopingAlgebra ℚ ℚ))))) = _ at h
    rw [PowerSeries.constantCoeff_X, map_zero, map_zero, map_zero] at h
    have h3 := congrArg (fun T : Module.End (PowerSeries ℚ) (FormalHom.Series ℚ) =>
      (T (FormalHom.Series.mk (Pi.single 0 (1 : ℚ)))).coeff 1) h
    change (0 : ℚ) = (((PowerSeries.X : PowerSeries ℚ) •
      (FormalHom.Series.mk (Pi.single 0 (1 : ℚ)) : FormalHom.Series ℚ)).coeff) 1 at h3
    rw [FormalHom.Series.coeff_X_smul] at h3
    exact zero_ne_one h3

/-- The series `ℏ x`, for `x` in the Lie algebra, acts by the action of `x` followed by the
multiplication by `ℏ`. -/
theorem actionHom_X_mul_C_ι (X : TopologicallyFreeLieModule k g) (x : g)
    (v : FormalHom.Series X.V) :
    X.actionHom (PowerSeries.X * PowerSeries.C (UniversalEnvelopingAlgebra.ι k x)) v =
      (PowerSeries.X : PowerSeries k) • X.actionEnd x v := by
  rw [map_mul, actionHom_X, actionHom_C_ι, Module.End.mul_apply, Module.algebraMap_end_apply]

/-- The constant series of a product `x y` in the enveloping algebra acts by the action of `y`
followed by the action of `x`. -/
theorem actionHom_C_ι_mul_ι (X : TopologicallyFreeLieModule k g) (x y : g)
    (v : FormalHom.Series X.V) :
    X.actionHom (PowerSeries.C
      (UniversalEnvelopingAlgebra.ι k x * UniversalEnvelopingAlgebra.ι k y)) v =
      X.actionEnd x (X.actionEnd y v) := by
  rw [map_mul, map_mul, actionHom_C_ι, actionHom_C_ι, Module.End.mul_apply]

/-- The action of every series is determined by the action of the Lie algebra: a series
`∑ uₙ ℏⁿ` over the enveloping algebra acts on `V[[ℏ]]` by the endomorphism of the series
`∑ ℏⁿ ρ(uₙ)`, where `ρ` is extended to the enveloping algebra. -/
theorem actionHom_eq (X : TopologicallyFreeLieModule k g)
    (p : PowerSeries (UniversalEnvelopingAlgebra k g)) :
    X.actionHom p = FormalHom.Series.endEquiv
      (PowerSeries.extend (UniversalEnvelopingAlgebra.lift k X.ρ).toRingHom p) := by
  have h := FormalHom.Series.ringHom_ext_of_C X.actionHom
    ((FormalHom.Series.endEquiv (k := k) (V := X.V)).toRingHom.comp
      (PowerSeries.extend (UniversalEnvelopingAlgebra.lift k X.ρ).toRingHom))
    X.actionHom_X
    (by
      change FormalHom.Series.endEquiv (PowerSeries.extend _ PowerSeries.X) = _
      rw [PowerSeries.extend_X, ← FormalHom.Series.endEquiv_map_algebraMap, PowerSeries.map_X])
    (fun u => by
      change _ = FormalHom.Series.endEquiv (PowerSeries.extend _ (PowerSeries.C u))
      rw [PowerSeries.extend_C]
      exact X.actionHom_C u)
  exact RingHom.congr_fun h p

/-- The coefficients of the image of a constant series `v` under the action of a series
`∑ uₙ ℏⁿ` over the enveloping algebra: the coefficient of `ℏᴺ` is the sum over `i + j = N` of
the images of `v` under the coefficient of `ℏʲ` of the action of `uᵢ`. -/
theorem coeff_actionHom_single (X : TopologicallyFreeLieModule k g)
    (p : PowerSeries (UniversalEnvelopingAlgebra k g)) (v : X.V) (N : ℕ) :
    (X.actionHom p (FormalHom.Series.mk (Pi.single 0 v))).coeff N =
      ∑ q ∈ antidiagonal N, PowerSeries.coeff q.2
        (UniversalEnvelopingAlgebra.lift k X.ρ (PowerSeries.coeff q.1 p)) v := by
  rw [actionHom_eq, FormalHom.Series.endEquiv_apply, FormalHom.Series.coeff_ofHom,
    FormalHom.Series.coeff_mk, FormalHom.applySeries_single, FormalHom.ofSeries_apply,
    PowerSeries.coeff_extend, LinearMap.sum_apply]
  rfl

/-- A topologically free module is determined by its module of coefficients and the action of
the Lie algebra: it is the module with that action. -/
theorem ofFormalAction_ρ (X : TopologicallyFreeLieModule k g) : ofFormalAction X.V X.ρ = X := by
  have key : ∀ (f : g →+ Module.End (PowerSeries k) (FormalHom.Series X.V)) hf hf',
      f = X.toEnd →
        (TopologicallyFreeLieModule.mk X.V f hf hf' : TopologicallyFreeLieModule k g) = X := by
    rintro f hf hf' rfl
    rfl
  exact key _ _ _ (AddMonoidHom.ext fun x =>
    RingEquiv.apply_symm_apply FormalHom.Series.endEquiv (X.toEnd x))

/-- On the module with a given action `ρ` of the Lie algebra, a series `∑ uₙ ℏⁿ` over the
enveloping algebra acts by the endomorphism of the series `∑ ℏⁿ ρ(uₙ)`. -/
theorem actionHom_ofFormalAction (V : Type u) [AddCommGroup V] [Module k V] [Module.Free k V]
    (ρ : g →ₗ⁅k⁆ PowerSeries (Module.End k V))
    (p : PowerSeries (UniversalEnvelopingAlgebra k g)) :
    (ofFormalAction V ρ).actionHom p = FormalHom.Series.endEquiv
      (PowerSeries.extend (UniversalEnvelopingAlgebra.lift k ρ).toRingHom p) :=
  ((ofFormalAction V ρ).actionHom_eq p).trans
    (congrArg (fun r : g →ₗ⁅k⁆ PowerSeries (Module.End k V) =>
      FormalHom.Series.endEquiv (PowerSeries.extend
        (UniversalEnvelopingAlgebra.lift k r).toRingHom p)) (ρ_ofFormalAction V ρ))

/-- The trivial module: on `V[[ℏ]]` with the zero action of the Lie algebra, a series
`∑ uₙ ℏⁿ` over the enveloping algebra acts as the multiplication by the series `∑ ε(uₙ) ℏⁿ` of
scalars, where `ε` is the counit of the enveloping algebra, the algebra homomorphism to `k`
that vanishes on the Lie algebra. -/
theorem trivial_actionHom (V : Type u) [AddCommGroup V] [Module k V] [Module.Free k V]
    (p : PowerSeries (UniversalEnvelopingAlgebra k g)) (v : FormalHom.Series V) :
    (trivial k g V).actionHom p v =
      PowerSeries.map (UniversalEnvelopingAlgebra.lift k (0 : g →ₗ⁅k⁆ k)).toRingHom p • v := by
  have hθ : (UniversalEnvelopingAlgebra.lift k
      (0 : g →ₗ⁅k⁆ PowerSeries (Module.End k V))).toRingHom =
      (PowerSeries.C : Module.End k V →+* PowerSeries (Module.End k V)).comp
        ((algebraMap k (Module.End k V)).comp
          (UniversalEnvelopingAlgebra.lift k (0 : g →ₗ⁅k⁆ k)).toRingHom) := by
    have h : UniversalEnvelopingAlgebra.lift k (0 : g →ₗ⁅k⁆ PowerSeries (Module.End k V)) =
        (Algebra.ofId k (PowerSeries (Module.End k V))).comp
          (UniversalEnvelopingAlgebra.lift k (0 : g →ₗ⁅k⁆ k)) := by
      refine UniversalEnvelopingAlgebra.hom_ext (R := k) (L := g) (LieHom.ext fun x => ?_)
      change UniversalEnvelopingAlgebra.lift k (0 : g →ₗ⁅k⁆ PowerSeries (Module.End k V))
          (UniversalEnvelopingAlgebra.ι k x) =
        algebraMap k (PowerSeries (Module.End k V))
          (UniversalEnvelopingAlgebra.lift k (0 : g →ₗ⁅k⁆ k) (UniversalEnvelopingAlgebra.ι k x))
      rw [UniversalEnvelopingAlgebra.lift_ι_apply, UniversalEnvelopingAlgebra.lift_ι_apply,
        LieHom.zero_apply, LieHom.zero_apply, map_zero]
    refine RingHom.ext fun u => ?_
    change UniversalEnvelopingAlgebra.lift k (0 : g →ₗ⁅k⁆ PowerSeries (Module.End k V)) u = _
    rw [h]
    exact PowerSeries.algebraMap_apply (R := k) (A := Module.End k V)
  have hext : PowerSeries.extend (UniversalEnvelopingAlgebra.lift k
      (0 : g →ₗ⁅k⁆ PowerSeries (Module.End k V))).toRingHom p =
      PowerSeries.map (algebraMap k (Module.End k V))
        (PowerSeries.map (UniversalEnvelopingAlgebra.lift k (0 : g →ₗ⁅k⁆ k)).toRingHom p) := by
    rw [hθ]
    ext1 n
    rw [PowerSeries.coeff_extend, Finset.sum_eq_single (n, 0)]
    · simp [PowerSeries.coeff_map]
    · rintro ⟨a, b⟩ hab hne
      have hb : b ≠ 0 := by
        rintro rfl
        simp only [mem_antidiagonal, add_zero] at hab
        exact hne (by rw [hab])
      simp [PowerSeries.coeff_C, hb]
    · intro h
      simp at h
  have h1 : (trivial k g V).actionHom p = FormalHom.Series.endEquiv (PowerSeries.extend
      (UniversalEnvelopingAlgebra.lift k
        (0 : g →ₗ⁅k⁆ PowerSeries (Module.End k V))).toRingHom p) :=
    actionHom_ofFormalAction V 0 p
  have h2 : FormalHom.Series.endEquiv (PowerSeries.extend (UniversalEnvelopingAlgebra.lift k
      (0 : g →ₗ⁅k⁆ PowerSeries (Module.End k V))).toRingHom p) v =
      PowerSeries.map (UniversalEnvelopingAlgebra.lift k (0 : g →ₗ⁅k⁆ k)).toRingHom p • v := by
    rw [hext, FormalHom.Series.endEquiv_map_algebraMap, Module.algebraMap_end_apply]
  exact (LinearMap.congr_fun h1 v).trans h2

/-- The tensor product: for two modules `V[[ℏ]]` and `W[[ℏ]]` there is a module whose module
of coefficients is `V ⊗ W`, on which the Lie algebra acts through the comultiplication of the
enveloping algebra: on `u ⊗ w`, every coefficient of the action of `x` is the sum of the
coefficient of the action on `u` and of the action on `w`. -/
theorem exists_linearEquiv_tensorProduct (X Y : TopologicallyFreeLieModule k g) :
    ∃ (Z : TopologicallyFreeLieModule k g) (e : Z.V ≃ₗ[k] TensorProduct k X.V Y.V),
      ∀ (x : g) (n : ℕ) (u : X.V) (w : Y.V),
        e (PowerSeries.coeff n (Z.ρ x) (e.symm (TensorProduct.tmul k u w))) =
          TensorProduct.tmul k (PowerSeries.coeff n (X.ρ x) u) w +
            TensorProduct.tmul k u (PowerSeries.coeff n (Y.ρ x) w) := by
  refine ⟨tensorObj X Y, LinearEquiv.refl k (TensorProduct k X.V Y.V), fun x n u w => ?_⟩
  have h := congrArg (fun a : PowerSeries (Module.End k (TensorProduct k X.V Y.V)) =>
    PowerSeries.coeff n a (TensorProduct.tmul k u w)) (tensorObj_ρ_apply X Y x)
  refine h.trans ?_
  simp [FormalHom.coeff_mapAlgHom_rTensor, FormalHom.coeff_mapAlgHom_lTensor]

/-- A basis of `V` is a topological basis of the module `V[[ℏ]]` over the power series ring:
every formal series of vectors is in exactly one way a convergent sum of multiples of the
constant series of the basis vectors, with a `0`-convergent family of coefficients. -/
theorem isTopologicalBasis_series {ι : Type*} (X : TopologicallyFreeLieModule k g)
    (b : Module.Basis ι k X.V) :
    Hadic.IsTopologicalBasis k fun i =>
      (FormalHom.Series.mk (Pi.single 0 (b i)) : FormalHom.Series X.V) := by
  classical
  have h := (Hadic.isTopologicalBasis_delta k ι).map_equiv k
    (FormalHom.Series.equivZeroConvergent b).symm
  have e : (fun i => (FormalHom.Series.equivZeroConvergent b).symm (Hadic.delta k ι i)) =
      fun i => (FormalHom.Series.mk (Pi.single 0 (b i)) : FormalHom.Series X.V) := by
    funext i
    rw [LinearEquiv.symm_apply_eq]
    exact Subtype.ext (FormalHom.Series.coord_single b i).symm
  rwa [e] at h

/-- The module `V[[ℏ]]` of every object is topologically free over the power series ring. -/
theorem isTopologicallyFree_series (X : TopologicallyFreeLieModule k g) :
    Hadic.IsTopologicallyFree k (FormalHom.Series X.V) :=
  Hadic.isTopologicallyFree_of_isTopologicalBasis k
    (X.isTopologicalBasis_series (Module.Free.chooseBasis k X.V))

/-- A module over the power series ring that is isomorphic to the module `V[[ℏ]]` of an object
is topologically free. -/
theorem isTopologicallyFree_of_linearEquiv_series (X : TopologicallyFreeLieModule k g)
    {M : Type*} [AddCommGroup M] [Module (PowerSeries k) M]
    (e : FormalHom.Series X.V ≃ₗ[PowerSeries k] M) : Hadic.IsTopologicallyFree k M := by
  obtain ⟨s, hs⟩ := X.isTopologicallyFree_series
  exact Hadic.isTopologicallyFree_of_isTopologicalBasis k (hs.map_equiv k e)

/-- The module `V[[ℏ]]` of an object is separated and complete for the `ℏ`-adic topology and
multiplication by `ℏ` is injective on it. -/
theorem isAdicComplete_series_and_torsionFree (X : TopologicallyFreeLieModule k g) :
    IsAdicComplete (Ideal.span {(PowerSeries.X : PowerSeries k)}) (FormalHom.Series X.V) ∧
      ∀ v : FormalHom.Series X.V, (PowerSeries.X : PowerSeries k) • v = 0 → v = 0 :=
  X.isTopologicallyFree_series.isAdicComplete_and_torsionFree k

/-- The quotient of the power series ring by the ideal of `ℏ`, a module on which `ℏ` acts by
zero, is not isomorphic to the module `V[[ℏ]]` of any object. -/
theorem isEmpty_linearEquiv_series_quotient [Nontrivial k] (X : TopologicallyFreeLieModule k g) :
    IsEmpty (FormalHom.Series X.V ≃ₗ[PowerSeries k]
      (PowerSeries k ⧸ Ideal.span {(PowerSeries.X : PowerSeries k)})) :=
  ⟨fun e => Hadic.not_isTopologicallyFree_quotient k
    (X.isTopologicallyFree_of_linearEquiv_series e)⟩

/-- The free module of countable rank over the power series ring, which is not complete, is not
isomorphic to the module `V[[ℏ]]` of any object. -/
theorem isEmpty_linearEquiv_series_finsupp [Nontrivial k] (X : TopologicallyFreeLieModule k g) :
    IsEmpty (FormalHom.Series X.V ≃ₗ[PowerSeries k] (ℕ →₀ PowerSeries k)) :=
  ⟨fun e => Hadic.not_isTopologicallyFree_finsupp k
    (X.isTopologicallyFree_of_linearEquiv_series e)⟩

/-- Every topologically free module over the power series ring on which the Lie algebra acts
by linear endomorphisms is isomorphic, with its action, to the module `V[[ℏ]]` of an object. -/
theorem exists_linearEquiv_series {M : Type u} [AddCommGroup M] [Module (PowerSeries k) M]
    (hM : Hadic.IsTopologicallyFree k M) (φ : g → Module.End (PowerSeries k) M)
    (hadd : ∀ x y : g, φ (x + y) = φ x + φ y)
    (hsmul : ∀ (c : k) (x : g), φ (c • x) = (PowerSeries.C c : PowerSeries k) • φ x)
    (hlie : ∀ x y : g, φ ⁅x, y⁆ = φ x * φ y - φ y * φ x) :
    ∃ (X : TopologicallyFreeLieModule k g) (e : FormalHom.Series X.V ≃ₗ[PowerSeries k] M),
      ∀ (x : g) (v : FormalHom.Series X.V), e (X.actionEnd x v) = φ x (e v) := by
  obtain ⟨s, ⟨f⟩⟩ := (Hadic.isTopologicallyFree_iff_exists_linearEquiv k).1 hM
  let b : Module.Basis s k (s →₀ k) := Finsupp.basisSingleOne
  let e₀ : FormalHom.Series (s →₀ k) ≃ₗ[PowerSeries k] M :=
    (FormalHom.Series.equivZeroConvergent b).trans f
  let Ψ : Module.End (PowerSeries k) M ≃+* PowerSeries (Module.End k (s →₀ k)) :=
    e₀.symm.conjRingEquiv.trans FormalHom.Series.endEquiv.symm
  have hΨ : ∀ (c : k) (T : Module.End (PowerSeries k) M),
      Ψ ((PowerSeries.C c : PowerSeries k) • T) = c • Ψ T := by
    intro c T
    apply FormalHom.Series.endEquiv.injective
    rw [FormalHom.Series.endEquiv_smul]
    change FormalHom.Series.endEquiv (FormalHom.Series.endEquiv.symm
        (e₀.symm.conjRingEquiv ((PowerSeries.C c : PowerSeries k) • T))) =
      (PowerSeries.C c : PowerSeries k) • FormalHom.Series.endEquiv
        (FormalHom.Series.endEquiv.symm (e₀.symm.conjRingEquiv T))
    rw [RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
    ext v
    simp
  let ρ₀ : g →ₗ⁅k⁆ PowerSeries (Module.End k (s →₀ k)) :=
    { toFun := fun x => Ψ (φ x)
      map_add' := fun x y => by rw [hadd, map_add]
      map_smul' := fun c x => by rw [hsmul, hΨ]; rfl
      map_lie' := fun {x y} => by rw [hlie, map_sub, map_mul, map_mul, Ring.lie_def] }
  refine ⟨ofFormalAction (s →₀ k) ρ₀, e₀, fun x v => ?_⟩
  have h : (ofFormalAction (s →₀ k) ρ₀).actionEnd x = e₀.symm.conjRingEquiv (φ x) :=
    (congrArg (fun a : PowerSeries (Module.End k (s →₀ k)) => FormalHom.Series.endEquiv a)
      (ρ_ofFormalAction_apply (s →₀ k) ρ₀ x)).trans
        (RingEquiv.apply_symm_apply FormalHom.Series.endEquiv (e₀.symm.conjRingEquiv (φ x)))
  exact (congrArg (fun T : Module.End (PowerSeries k) (FormalHom.Series (s →₀ k)) =>
    e₀ (T v)) h).trans (e₀.apply_symm_apply (φ x (e₀ v)))

/-- Every topologically free module over the power series ring on which the ring `U(g)[[ℏ]]`
acts by linear endomorphisms, power series of scalars acting as scalars, is isomorphic, with
its action, to the module `V[[ℏ]]` of an object. -/
theorem exists_linearEquiv_series_of_ringHom {M : Type u} [AddCommGroup M]
    [Module (PowerSeries k) M] (hM : Hadic.IsTopologicallyFree k M)
    (Φ : PowerSeries (UniversalEnvelopingAlgebra k g) →+* Module.End (PowerSeries k) M)
    (hΦ : ∀ c : PowerSeries k,
      Φ (PowerSeries.map (algebraMap k (UniversalEnvelopingAlgebra k g)) c) =
        algebraMap (PowerSeries k) (Module.End (PowerSeries k) M) c) :
    ∃ (X : TopologicallyFreeLieModule k g) (e : FormalHom.Series X.V ≃ₗ[PowerSeries k] M),
      ∀ (a : PowerSeries (UniversalEnvelopingAlgebra k g)) (v : FormalHom.Series X.V),
        e (X.actionHom a v) = Φ a (e v) := by
  obtain ⟨s, ⟨f⟩⟩ := (Hadic.isTopologicallyFree_iff_exists_linearEquiv k).1 hM
  let b : Module.Basis s k (s →₀ k) := Finsupp.basisSingleOne
  let e₀ : FormalHom.Series (s →₀ k) ≃ₗ[PowerSeries k] M :=
    (FormalHom.Series.equivZeroConvergent b).trans f
  have hA : ∀ c : PowerSeries k, e₀.symm.conjRingEquiv.toRingHom.comp Φ
      (PowerSeries.map (algebraMap k (UniversalEnvelopingAlgebra k g)) c) =
        algebraMap (PowerSeries k)
          (Module.End (PowerSeries k) (FormalHom.Series (s →₀ k))) c := fun c => by
    change e₀.symm.conjRingEquiv (Φ (PowerSeries.map _ c)) = _
    rw [hΦ]
    ext v
    simp
  refine ⟨ofActionHom (s →₀ k) _ hA, e₀, fun a v => ?_⟩
  refine (congrArg e₀ (LinearMap.congr_fun (RingHom.congr_fun
    (actionHom_ofActionHom (s →₀ k) _ hA) a) v)).trans ?_
  exact e₀.apply_symm_apply (Φ a (e₀ v))

/-- The linear map of modules over the power series ring from `V[[ℏ]]` to `W[[ℏ]]` given by a
morphism. -/
noncomputable def homLinearMap {X Y : TopologicallyFreeLieModule k g} (f : X ⟶ Y) :
    FormalHom.Series X.V →ₗ[PowerSeries k] FormalHom.Series Y.V :=
  FormalHom.Series.ofHom f.1

theorem coeff_homLinearMap {X Y : TopologicallyFreeLieModule k g} (f : X ⟶ Y)
    (v : FormalHom.Series X.V) : (homLinearMap f v).coeff = seriesMap f v.coeff :=
  rfl

theorem homLinearMap_id (X : TopologicallyFreeLieModule k g) :
    homLinearMap (𝟙 X) = LinearMap.id :=
  FormalHom.Series.ofHom_const_id

theorem homLinearMap_comp {X Y Z : TopologicallyFreeLieModule k g} (f : X ⟶ Y) (f' : Y ⟶ Z) :
    homLinearMap (f ≫ f') = homLinearMap f' ∘ₗ homLinearMap f :=
  FormalHom.Series.ofHom_comp f'.1 f.1

theorem homLinearMap_injective {X Y : TopologicallyFreeLieModule k g} :
    Function.Injective (homLinearMap : (X ⟶ Y) → _) :=
  fun _ _ h => Subtype.ext (FormalHom.Series.ofHom_injective h)

/-- The linear map of a morphism commutes with the action of the Lie algebra. -/
theorem homLinearMap_comp_actionEnd {X Y : TopologicallyFreeLieModule k g} (f : X ⟶ Y) (x : g) :
    homLinearMap f ∘ₗ X.actionEnd x = Y.actionEnd x ∘ₗ homLinearMap f := by
  unfold homLinearMap actionEnd
  rw [FormalHom.Series.endEquiv_apply, FormalHom.Series.endEquiv_apply,
    ← FormalHom.Series.ofHom_comp, ← FormalHom.Series.ofHom_comp, f.2 x]

/-- The morphisms from `V[[ℏ]]` to `W[[ℏ]]` are exactly the linear maps of modules over the power
series ring that commute with the action of the Lie algebra. -/
theorem existsUnique_homLinearMap_eq {X Y : TopologicallyFreeLieModule k g}
    (F : FormalHom.Series X.V →ₗ[PowerSeries k] FormalHom.Series Y.V)
    (hF : ∀ x : g, F ∘ₗ X.actionEnd x = Y.actionEnd x ∘ₗ F) :
    ∃! f : X ⟶ Y, homLinearMap f = F := by
  obtain ⟨a, rfl⟩ := FormalHom.Series.ofHom_surjective F
  refine ⟨⟨a, fun x => FormalHom.Series.ofHom_injective ?_⟩, rfl, fun f' hf' =>
    homLinearMap_injective hf'⟩
  rw [FormalHom.Series.ofHom_comp, FormalHom.Series.ofHom_comp]
  exact hF x

/-- A morphism is an isomorphism exactly when its linear map from `V[[ℏ]]` to `W[[ℏ]]` is
bijective. -/
theorem isIso_iff_bijective_homLinearMap {X Y : TopologicallyFreeLieModule k g} (f : X ⟶ Y) :
    IsIso f ↔ Function.Bijective (homLinearMap f) := by
  constructor
  · intro hf
    have h₁ : homLinearMap (inv f) ∘ₗ homLinearMap f = LinearMap.id := by
      rw [← homLinearMap_comp, IsIso.hom_inv_id, homLinearMap_id]
    have h₂ : homLinearMap f ∘ₗ homLinearMap (inv f) = LinearMap.id := by
      rw [← homLinearMap_comp, IsIso.inv_hom_id, homLinearMap_id]
    exact ⟨fun v w hvw => by
        have h := congrArg (homLinearMap (inv f)) hvw
        rwa [← LinearMap.comp_apply, ← LinearMap.comp_apply, h₁] at h,
      fun w => ⟨homLinearMap (inv f) w, by rw [← LinearMap.comp_apply, h₂]; rfl⟩⟩
  · intro hf
    let E : FormalHom.Series X.V ≃ₗ[PowerSeries k] FormalHom.Series Y.V :=
      LinearEquiv.ofBijective (homLinearMap f) hf
    have hE : E.toLinearMap = homLinearMap f := rfl
    obtain ⟨f', hf', -⟩ := existsUnique_homLinearMap_eq (X := Y) (Y := X) E.symm.toLinearMap
      (fun x => by
        have h := homLinearMap_comp_actionEnd f x
        rw [← hE] at h
        calc E.symm.toLinearMap ∘ₗ Y.actionEnd x
            = E.symm.toLinearMap ∘ₗ (Y.actionEnd x ∘ₗ E.toLinearMap) ∘ₗ E.symm.toLinearMap := by
              rw [LinearMap.comp_assoc, LinearEquiv.comp_symm, LinearMap.comp_id]
          _ = E.symm.toLinearMap ∘ₗ (E.toLinearMap ∘ₗ X.actionEnd x) ∘ₗ E.symm.toLinearMap := by
              rw [h]
          _ = X.actionEnd x ∘ₗ E.symm.toLinearMap := by
              rw [← LinearMap.comp_assoc, ← LinearMap.comp_assoc, LinearEquiv.symm_comp,
                LinearMap.id_comp])
    refine ⟨f', homLinearMap_injective ?_, homLinearMap_injective ?_⟩
    · rw [homLinearMap_comp, hf', ← hE, LinearEquiv.symm_comp, homLinearMap_id]
    · rw [homLinearMap_comp, hf', ← hE, LinearEquiv.comp_symm, homLinearMap_id]

/-- Two objects are isomorphic exactly when their modules over the power series ring are
isomorphic by a linear equivalence that commutes with the action of the Lie algebra. -/
theorem nonempty_iso_iff_exists_linearEquiv (X Y : TopologicallyFreeLieModule k g) :
    Nonempty (X ≅ Y) ↔
      ∃ e : FormalHom.Series X.V ≃ₗ[PowerSeries k] FormalHom.Series Y.V,
        ∀ (x : g) (v : FormalHom.Series X.V), e (X.actionEnd x v) = Y.actionEnd x (e v) := by
  constructor
  · rintro ⟨i⟩
    have hb := (isIso_iff_bijective_homLinearMap i.hom).1 inferInstance
    exact ⟨LinearEquiv.ofBijective (homLinearMap i.hom) hb, fun x v =>
      LinearMap.congr_fun (homLinearMap_comp_actionEnd i.hom x) v⟩
  · rintro ⟨e, he⟩
    obtain ⟨f, hf, -⟩ := existsUnique_homLinearMap_eq e.toLinearMap
      (fun x => LinearMap.ext fun v => he x v)
    have hiso : IsIso f := (isIso_iff_bijective_homLinearMap f).2 (by
      rw [hf]
      exact e.bijective)
    exact ⟨asIso f⟩

end FormalSeries

section HadicLink

variable {k : Type u} [CommRing k] {g : Type u} [LieRing g] [LieAlgebra k g]

/-- The module over the algebra `U(g)[[h]]` of a topologically free module of `g`: the same
module of coefficients, the endomorphism of `V[[ℏ]]` by which a series acts being read as a
power series of endomorphisms of `V`. -/
noncomputable def toHadic (X : TopologicallyFreeLieModule k g) :
    Hadic.TopologicallyFreeModule k (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g)) where
  V := X.V
  ρ :=
    { toRingHom :=
        ((Hadic.FormalSeries.toPowerSeries (S := Module.End k X.V)).symm.toRingHom.comp
          (FormalHom.Series.endEquiv (k := k) (V := X.V)).symm.toRingHom).comp
            (X.actionHom.comp (Hadic.FormalSeries.toPowerSeries
              (S := UniversalEnvelopingAlgebra k g)).toRingHom)
      commutes' := fun c => Hadic.FormalSeries.toPowerSeries.injective (by
        change FormalHom.Series.endEquiv.symm (X.actionHom
          (PowerSeries.map (algebraMap k (UniversalEnvelopingAlgebra k g)) c)) =
            PowerSeries.map (algebraMap k (Module.End k X.V)) c
        rw [X.actionHom_map, RingEquiv.symm_apply_eq,
          FormalHom.Series.endEquiv_map_algebraMap]) }

/-- In the module over `U(g)[[h]]`, a series acts by the power series of endomorphisms of `V`
of its action on `V[[ℏ]]`. -/
theorem endEquiv_toHadic_ρ (X : TopologicallyFreeLieModule k g)
    (a : Hadic.FormalSeries (UniversalEnvelopingAlgebra k g)) :
    FormalHom.Series.endEquiv (Hadic.FormalSeries.toPowerSeries ((toHadic X).ρ a)) =
      X.actionHom (Hadic.FormalSeries.toPowerSeries a) :=
  RingEquiv.apply_symm_apply FormalHom.Series.endEquiv _

/-- In the module over `U(g)[[h]]`, the constant series of an element `x` of `g` acts by the
action of `x`. -/
theorem toHadic_ρ_ι (X : TopologicallyFreeLieModule k g) (x : g) :
    Hadic.FormalSeries.toPowerSeries ((toHadic X).ρ (Hadic.FormalSeries.toPowerSeries.symm
      (PowerSeries.C (UniversalEnvelopingAlgebra.ι k x)))) = X.ρ x :=
  congrArg FormalHom.Series.endEquiv.symm (X.actionHom_C_ι_eq_toEnd x)

/-- In the module over `U(g)[[h]]`, a series `∑ uₙ hⁿ` of elements of the enveloping algebra
acts by the sum of the series `hⁿ` times the action of `uₙ`. -/
theorem toPowerSeries_toHadic_ρ (X : TopologicallyFreeLieModule k g)
    (a : Hadic.FormalSeries (UniversalEnvelopingAlgebra k g)) :
    Hadic.FormalSeries.toPowerSeries ((toHadic X).ρ a) =
      PowerSeries.extend (UniversalEnvelopingAlgebra.lift k X.ρ).toRingHom
        (Hadic.FormalSeries.toPowerSeries a) := by
  change FormalHom.Series.endEquiv.symm (X.actionHom (Hadic.FormalSeries.toPowerSeries a)) = _
  rw [actionHom_eq, RingEquiv.symm_apply_apply]

/-- The topologically free module of `g` of a module over the algebra `U(g)[[h]]`: the same
module of coefficients, a series acting on `V[[ℏ]]` by the endomorphism of its power series of
endomorphisms of `V`. -/
noncomputable def ofHadic
    (Y : Hadic.TopologicallyFreeModule k (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))) :
    TopologicallyFreeLieModule k g :=
  ofActionHom Y.V
    (((FormalHom.Series.endEquiv (k := k) (V := Y.V)).toRingHom.comp
      (Hadic.FormalSeries.toPowerSeries (S := Module.End k Y.V)).toRingHom).comp
        (Y.ρ.toRingHom.comp (Hadic.FormalSeries.toPowerSeries
          (S := UniversalEnvelopingAlgebra k g)).symm.toRingHom)) fun c => by
    have h1 : (Hadic.FormalSeries.toPowerSeries (S := UniversalEnvelopingAlgebra k g)).symm
        (PowerSeries.map (algebraMap k (UniversalEnvelopingAlgebra k g)) c) =
        algebraMap (PowerSeries k) (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g)) c :=
      rfl
    change FormalHom.Series.endEquiv (Hadic.FormalSeries.toPowerSeries
      (Y.ρ ((Hadic.FormalSeries.toPowerSeries (S := UniversalEnvelopingAlgebra k g)).symm
        (PowerSeries.map (algebraMap k (UniversalEnvelopingAlgebra k g)) c)))) = _
    rw [h1, AlgHom.commutes, Hadic.FormalSeries.algebraMap_apply,
      FormalHom.Series.endEquiv_map_algebraMap]

/-- A topologically free module of `g` is recovered from its module over `U(g)[[h]]`. -/
theorem ofHadic_toHadic (X : TopologicallyFreeLieModule k g) : ofHadic (toHadic X) = X := by
  have key : ∀ (f : g →+ Module.End (PowerSeries k) (FormalHom.Series X.V)) hf hf',
      f = X.toEnd →
        (TopologicallyFreeLieModule.mk X.V f hf hf' : TopologicallyFreeLieModule k g) = X := by
    rintro f hf hf' rfl
    rfl
  exact key _ _ _ (AddMonoidHom.ext fun x =>
    (RingEquiv.apply_symm_apply FormalHom.Series.endEquiv _).trans (X.actionHom_C_ι_eq_toEnd x))

/-- A module over the algebra `U(g)[[h]]` is recovered from its topologically free module of
`g`. -/
theorem toHadic_ofHadic
    (Y : Hadic.TopologicallyFreeModule k (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))) :
    toHadic (ofHadic Y) = Y := by
  obtain @⟨V, _, _, _, ρ⟩ := Y
  change Hadic.TopologicallyFreeModule.mk V _ = Hadic.TopologicallyFreeModule.mk V ρ
  congr 1
  apply AlgHom.ext
  intro a
  apply Hadic.FormalSeries.toPowerSeries.injective
  unfold ofHadic
  exact (congrArg FormalHom.Series.endEquiv.symm (RingHom.congr_fun
    (actionHom_ofActionHom V _ _) (Hadic.FormalSeries.toPowerSeries a))).trans
      (RingEquiv.symm_apply_apply FormalHom.Series.endEquiv _)

/-- The two notions have the same morphisms: a series of linear maps is equivariant for `g`
exactly when it intertwines the actions of every element of `U(g)[[h]]`. -/
theorem isEquivariant_iff_intertwines (X Y : TopologicallyFreeLieModule k g)
    (f : ℕ → (X.V →ₗ[k] Y.V)) :
    IsEquivariant X Y f ↔ ∀ a : Hadic.FormalSeries (UniversalEnvelopingAlgebra k g),
      Hadic.Intertwines f ((toHadic X).ρ a) ((toHadic Y).ρ a) := by
  constructor
  · intro h a
    exact ((congrArg (fun s : PowerSeries (Module.End k X.V) =>
      FormalHom.comp f (FormalHom.ofSeries s)) (toPowerSeries_toHadic_ρ X a)).trans
        (FormalHom.comp_ofSeries_extend (FormalHom.comp_ofSeries_lift X.ρ Y.ρ f h) _)).trans
          (congrArg (fun s : PowerSeries (Module.End k Y.V) =>
            FormalHom.comp (FormalHom.ofSeries s) f) (toPowerSeries_toHadic_ρ Y a)).symm
  · intro h x
    have h1 := h ((Hadic.FormalSeries.toPowerSeries
      (S := UniversalEnvelopingAlgebra k g)).symm
        (PowerSeries.C (UniversalEnvelopingAlgebra.ι k x)))
    exact ((congrArg (fun a : PowerSeries (Module.End k X.V) =>
      FormalHom.comp f (FormalHom.ofSeries a)) (toHadic_ρ_ι X x)).symm.trans h1).trans
        (congrArg (fun b : PowerSeries (Module.End k Y.V) =>
          FormalHom.comp (FormalHom.ofSeries b) f) (toHadic_ρ_ι Y x))

end HadicLink

end TopologicallyFreeLieModule
