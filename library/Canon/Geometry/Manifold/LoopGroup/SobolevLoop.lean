/-
Loops of a Sobolev class in a compact Lie group.
-/
import Canon.Geometry.Manifold.LieGroup.WessZuminoForm
import Canon.Lemmas.Geometry.Manifold.LoopGroup.Group
import Canon.Lemmas.Analysis.SobolevCircle.Valued
import Mathlib.CategoryTheory.ConcreteCategory.Bundled
import Mathlib.Geometry.Manifold.Algebra.Monoid

/-!
# Sobolev loops in a compact Lie group

For a compact Lie group `G` and a real `s > 1/2` the loops `ℝ / ℤ → G` of class `H^s` form a
group under pointwise multiplication (a Banach Lie group, see `LoopGroup.BanachLie`).  It acts on
the connections of class `H^(s-1)` on the circle.

## Main definitions

* `LieGroup.SobolevLoop`: the loops of class `H^s`, a group.
* `LieGroup.SobolevLoop.comp`: composition with a smooth function on the group.
* `LieGroup.SobolevLoop.evalHom`: evaluation at a point.
* `LieGroup.SobolevLoop.basedSubgroup`: the based loops.
* `LieGroup.LoopAlgebra`: the functions with values in the Lie algebra, a real Lie algebra with the
  pointwise bracket `LoopAlgebra.bracket`.
* `LieGroup.LoopConnection`: the connections with values in the Lie algebra.
* `LieGroup.LoopAlgebra.coeff`, `LieGroup.LoopConnection.coeff`: their Fourier coefficients.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace LieGroup

/-- The **loops of class `H^s`** in the Lie group `G`: the continuous maps `ℝ / ℤ → G` whose
composites with all smooth real functions on `G` have square-summable Fourier coefficients for
the weight `(1 + n^2)^s`.

See more: amm-lie-group-valued p.16
Convention: the circle is `ℝ / ℤ`. The definition makes sense for every real `s`; the group and its manifold structure need `s > 1/2`. -/
def SobolevLoop (E G : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
    [ChartedSpace E G] (s : ℝ) : Type :=
  {γ : C(AddCircle (1 : ℝ), G) // ∀ f : G → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f →
    SobolevCircle.energy s (fun x => ((f (γ x) : ℝ) : ℂ)) ≠ ⊤}

namespace LoopAlgebra

variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (s : ℝ)
  (G : Type) [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]

/-- The **bracket of the loop algebra** of a Lie group `G` with model space `E`: the pointwise
bracket of the Lie algebra `T₁ G` on functions of class `H^s`, `s > 1/2`. -/
def bracket [hs : Fact (1 / 2 < s)] :
    SobolevCircle.Vec E s →L[ℝ] SobolevCircle.Vec E s →L[ℝ] SobolevCircle.Vec E s :=
  SobolevCircle.Vec.bilin (LieGroup.lieBracketCLM 𝓘(ℝ, E) G) hs.out
    (abs_of_pos (one_half_pos.trans hs.out)).le

variable {E s} in
/-- The bracket of the loop algebra is the Lie bracket of the values at each point. -/
theorem vals_bracket [hs : Fact (1 / 2 < s)] (ξ η : SobolevCircle.Vec E s)
    (x : AddCircle (1 : ℝ)) :
    SobolevCircle.Vec.vals hs.out (bracket E s G ξ η) x =
      LieGroup.lieBracketCLM 𝓘(ℝ, E) G (SobolevCircle.Vec.vals hs.out ξ x)
        (SobolevCircle.Vec.vals hs.out η x) :=
  SobolevCircle.Vec.vals_bilin _ hs.out _ hs.out ξ η x

/-- The functions of class `H^s`, `s > 1/2`, with values in the Lie algebra of `G` form a Lie ring
under the pointwise bracket. -/
abbrev lieRing [hs : Fact (1 / 2 < s)] : LieRing (SobolevCircle.Vec E s) where
  bracket ξ η := bracket E s G ξ η
  add_lie ξ η ζ := by simp
  lie_add ξ η ζ := by simp
  lie_self ξ := by
    have : CompleteSpace E := FiniteDimensional.complete ℝ E
    have : LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) G :=
      LieGroup.of_le (n := ∞) (by rw [minSmoothness_of_isRCLikeNormedField]; norm_cast)
    refine SobolevCircle.Vec.ext_vals (T := (1 : ℝ)) hs.out fun x => ?_
    rw [vals_bracket, map_zero]
    exact lie_self (L := GroupLieAlgebra 𝓘(ℝ, E) G) _
  leibniz_lie ξ η ζ := by
    have : CompleteSpace E := FiniteDimensional.complete ℝ E
    have : LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) G :=
      LieGroup.of_le (n := ∞) (by rw [minSmoothness_of_isRCLikeNormedField]; norm_cast)
    refine SobolevCircle.Vec.ext_vals (T := (1 : ℝ)) hs.out fun x => ?_
    simp only [map_add, ContinuousMap.add_apply, vals_bracket]
    exact leibniz_lie (L₁ := GroupLieAlgebra 𝓘(ℝ, E) G) (L₂ := GroupLieAlgebra 𝓘(ℝ, E) G)
      (M := GroupLieAlgebra 𝓘(ℝ, E) G) _ _ _

/-- They form a real Lie algebra. -/
abbrev lieAlgebra [Fact (1 / 2 < s)] : @LieAlgebra ℝ (SobolevCircle.Vec E s) _ (lieRing E s G) :=
  letI := lieRing E s G
  { lie_smul := fun c ξ η => map_smul (bracket E s G ξ) c η }

end LoopAlgebra

/-- The **loop algebra** `L𝔤 = Ω^0(S^1, 𝔤)`, the Lie algebra of the loop group: the maps of class
`H^s`, `s > 1/2`, from the circle `ℝ / ℤ` to the Lie algebra `𝔤 = T₁ G` of a Lie group `G`, with the
pointwise bracket.  As a vector space `𝔤` is the model space `E` of `G`.  So the maps depend on `E`
alone, and `(LoopAlgebra E s).str G` is their structure of a real Lie algebra for the group `G`.  A
map is given by the Fourier coefficients `c` of its coordinates in a basis of `E`, with
`∑ (1 + n^2)^s ‖c n‖^2` finite; these are exactly the loops of that class in the group `E`.  Through
`SobolevLoop.velocity` the loop algebra is the Lie algebra of the loop group, and its model space.

See more: amm-lie-group-valued p.16
Convention: one bracket for each Lie group `G` with model space `E` (page: `E = T₁ G = 𝔤`, `G` compact), by left invariant fields; maps depend on `E` alone; by a basis's coordinates, linear maps act linearly on coefficients; loop spaces' Lie algebra: tangent space at `1`; `s ≤ 1/2`: distributions, no bracket. -/
abbrev LoopAlgebra (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (s : ℝ) : CategoryTheory.Bundled fun X : Type =>
    ∀ (G : Type) [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
      [Fact (1 / 2 < s)], (_ : LieRing X) × LieAlgebra ℝ X where
  α := SobolevCircle.Vec E s
  str G := ⟨LoopAlgebra.lieRing E s G, LoopAlgebra.lieAlgebra E s G⟩

/-- The **connections on the trivial bundle over the circle** of class `H^(s-1)`: the one-forms
`A dt` with values in the Lie algebra, given by the Fourier coefficients of their coordinates,
square summable for the weight `(1 + n^2)^(s-1)`.

See more: amm-lie-group-valued p.16
Convention: a one-form is identified with its coefficient of `dt`; for `s ≤ 3/2` this may be a distribution; `E` is finite-dimensional. -/
abbrev LoopConnection (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (s : ℝ) : Type :=
  SobolevCircle.Vec E (s - 1)

/-- The values of an element of the loop algebra are those of the function. -/
@[simp] theorem LoopAlgebra.coe_vals {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {s : ℝ} (hs : 1 / 2 < s) (ξ : LoopAlgebra E s) :
    DFunLike.coe (F := LoopAlgebra E s →L[ℝ] C(AddCircle (1 : ℝ), E)) (α := LoopAlgebra E s)
      (SobolevCircle.Vec.vals hs) ξ = SobolevCircle.Vec.vals hs ξ :=
  rfl

/-- The Fourier coefficients of a coordinate of an element of the loop algebra. -/
def LoopAlgebra.coeff {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {s : ℝ} (ξ : LoopAlgebra E s) (i : Fin (Module.finrank ℝ E)) (n : ℤ) : ℂ :=
  SobolevCircle.Space.coeff (ξ i) n

/-- The Fourier coefficients of a coordinate of a connection, that is of the coefficient of
`dt`. -/
def LoopConnection.coeff {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {s : ℝ} (A : LoopConnection E s) (i : Fin (Module.finrank ℝ E))
    (n : ℤ) : ℂ :=
  SobolevCircle.Space.coeff (A i) n

namespace SobolevLoop

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G : Type} [TopologicalSpace G] [ChartedSpace E G] {s : ℝ}

instance : FunLike (SobolevLoop E G s) (AddCircle (1 : ℝ)) G where
  coe γ := γ.1
  coe_injective _ _ h := Subtype.ext (DFunLike.coe_injective h)

/-- Loops with the same values are equal. -/
@[ext] theorem ext {γ δ : SobolevLoop E G s} (h : ∀ x, γ x = δ x) : γ = δ :=
  DFunLike.ext _ _ h

/-- The composite of a loop with a smooth function on the group with values in a vector space,
as a function of class `H^s`: each coordinate is given by the Fourier coefficients of that
coordinate of the composite.

See more: standard textbooks -/
def comp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (γ : SobolevLoop E G s) (f : G → V) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ f) :
    SobolevCircle.Vec V s := fun i =>
  SobolevCircle.Space.ofFun
    ⟨fun x => SobolevCircle.Vec.coordEquiv V (f (γ x)) i,
      ((continuous_apply i).comp (SobolevCircle.Vec.coordEquiv V).continuous).comp
        (hf.continuous.comp γ.1.continuous)⟩
    (γ.2 (fun g => SobolevCircle.Vec.coordEquiv V (f g) i)
      (contMDiff_pi_space.1
        ((SobolevCircle.Vec.coordEquiv V).contDiff.contMDiff.comp hf) i))

/-- The values of a composite. -/
@[simp] theorem vals_comp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (hs : 1 / 2 < s) (γ : SobolevLoop E G s) (f : G → V)
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ f) (x : AddCircle (1 : ℝ)) :
    SobolevCircle.Vec.vals hs (γ.comp f hf) x = f (γ x) :=
  (SobolevCircle.Vec.coordEquiv V).injective (funext fun i => by
    rw [SobolevCircle.Vec.coord_vals, comp, SobolevCircle.Space.toFun_ofFun]
    rfl)

variable [FiniteDimensional ℝ E] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G] [CompactSpace G] [T2Space G]
  [hs : Fact (1 / 2 < s)]

/-- The constant loop is of class `H^s`. -/
theorem energy_const_ne_top (g : G) : ∀ f : G → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f →
    SobolevCircle.energy s
      (fun x => ((f (ContinuousMap.const (AddCircle (1 : ℝ)) g x) : ℝ) : ℂ)) ≠ ⊤ := fun f hf => by
  obtain ⟨c⟩ := nonempty_ambientCoordinates 𝓘(ℝ, E) G
  exact (c.energy_ne_top_iff_exists_toLoop_eq (1 : ℝ) hs.out _).2 ⟨c.constLoop (1 : ℝ) hs.out g,
    ContinuousMap.ext fun x => c.toLoop_constLoop (1 : ℝ) hs.out g x⟩ f hf

/-- A pointwise product and a pointwise inverse of loops of class `H^s` are of that class. -/
theorem energy_mul_inv_ne_top [IsTopologicalGroup G] (γ δ : SobolevLoop E G s) :
    (∀ f : G → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f →
      SobolevCircle.energy s (fun x => ((f ((γ.1 * δ.1) x) : ℝ) : ℂ)) ≠ ⊤) ∧
    ∀ f : G → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f →
      SobolevCircle.energy s (fun x => ((f (γ.1⁻¹ x) : ℝ) : ℂ)) ≠ ⊤ := by
  obtain ⟨c⟩ := nonempty_ambientCoordinates 𝓘(ℝ, E) G
  obtain ⟨u, hu⟩ := (c.energy_ne_top_iff_exists_toLoop_eq (1 : ℝ) hs.out γ.1).1 γ.2
  obtain ⟨v, hv⟩ := (c.energy_ne_top_iff_exists_toLoop_eq (1 : ℝ) hs.out δ.1).1 δ.2
  refine ⟨fun f hf => (c.energy_ne_top_iff_exists_toLoop_eq (1 : ℝ) hs.out _).2
    ⟨c.mulLoop (1 : ℝ) hs.out u v, ContinuousMap.ext fun x => ?_⟩ f hf,
    fun f hf => (c.energy_ne_top_iff_exists_toLoop_eq (1 : ℝ) hs.out _).2
    ⟨c.invLoop (1 : ℝ) hs.out u, ContinuousMap.ext fun x => ?_⟩ f hf⟩
  · rw [c.toLoop_mulLoop, hu, hv, ContinuousMap.mul_apply]
  · rw [c.toLoop_invLoop, hu, ContinuousMap.inv_apply]

/-- The product, the unit and the inverse are those of the values. -/
instance : Group (SobolevLoop E G s) :=
  letI : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  { mul := fun γ δ => ⟨γ.1 * δ.1, (energy_mul_inv_ne_top γ δ).1⟩
    one := ⟨ContinuousMap.const _ 1, energy_const_ne_top 1⟩
    inv := fun γ => ⟨γ.1⁻¹, (energy_mul_inv_ne_top γ γ).2⟩
    mul_assoc := fun _ _ _ => Subtype.ext (mul_assoc _ _ _)
    one_mul := fun _ => Subtype.ext (one_mul _)
    mul_one := fun _ => Subtype.ext (mul_one _)
    inv_mul_cancel := fun _ => Subtype.ext (inv_mul_cancel _) }

/-- Multiplication is pointwise. -/
@[simp] theorem mul_apply (γ δ : SobolevLoop E G s) (x : AddCircle (1 : ℝ)) :
    (γ * δ) x = γ x * δ x :=
  rfl

/-- The unit is the constant loop at the unit. -/
@[simp] theorem one_apply (x : AddCircle (1 : ℝ)) : (1 : SobolevLoop E G s) x = 1 :=
  rfl

/-- The **evaluation** of loops at a point of the circle, a homomorphism to the group.

See more: amm-lie-group-valued p.17 -/
def evalHom (x : AddCircle (1 : ℝ)) : SobolevLoop E G s →* G where
  toFun γ := γ x
  map_one' := one_apply x
  map_mul' γ δ := mul_apply γ δ x

/-- Evaluation evaluates. -/
@[simp] theorem evalHom_apply (x : AddCircle (1 : ℝ)) (γ : SobolevLoop E G s) :
    evalHom x γ = γ x :=
  rfl

/-- Inversion is pointwise. -/
@[simp] theorem inv_apply (γ : SobolevLoop E G s) (x : AddCircle (1 : ℝ)) :
    γ⁻¹ x = (γ x)⁻¹ :=
  map_inv (evalHom x) γ

variable (E G s) in
/-- The **based loop group** `ΩG`: the loops with value `1` at `0`, the kernel of evaluation.

See more: amm-lie-group-valued p.17
Convention: loops are based at `0` of `ℝ / ℤ`. -/
def basedSubgroup : Subgroup (SobolevLoop E G s) :=
  (evalHom (0 : AddCircle (1 : ℝ))).ker

end SobolevLoop

end LieGroup
