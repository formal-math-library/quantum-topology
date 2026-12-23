/-
Tests for unitary (2+1)-dimensional topological quantum field theories.
-/
import Canon.Bordism.UnitaryTQFT3
import Canon.Bordism.PartitionFunction
import Canon.Lemmas.Bordism.ColouringTQFT3
import Canon.Lemmas.Bordism.UnitaryTQFT3.BordismMaps
import Canon.Lemmas.Bordism.UnitaryTQFT3.RegionNorm
import Canon.Lemmas.Bordism.MappingCylinderIsotopy
import Canon.Bordism.SphereTimesCircle
import Canon.Lemmas.Bordism.ThickenedCircle
import Canon.Lemmas.FurtherTheory.BordismMapMonoidal
import Canon.Lemmas.FurtherTheory.UnitaryTQFT3.ClosedValue
import Canon.Lemmas.FurtherTheory.UnitaryTQFT3.ConnectedSum
import Canon.Lemmas.FurtherTheory.UnitaryTQFT3.GaugeExample
import Canon.Lemmas.FurtherTheory.UnitaryTQFT3.RoundTrip
import Canon.Manifold.Orientation.Sphere
import Canon.Manifold3.ConnectedSum
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Tests for `BordismB.UnitaryTQFT3` and its `closedValue`

* Property: the vectors give a symmetric monoidal projective functor: a linear map for every
  cobordism between surfaces, up to phases composing, identity on cylinders, multiplicative on
  disjoint unions, exchanging factors and adjoint on reversed cobordisms, with the vector as the
  image of `1` out of the empty surface and the number of a closed manifold as that of `1`.
* Property: conversely every symmetric monoidal functor to Hilbert spaces that sends the reversed
  bordism to the adjoint gives a theory with exact laws, whose maps are the values of the functor
  and whose numbers are its partition functions.
* Example: the theory of Dijkgraaf and Witten of a finite group has a line on the 2-sphere and
  the number `1 / |G|` on the 3-sphere.
* Example: the colouring theory with `n` colours.  Its space of the 2-sphere has dimension `n`,
  the number of the 3-sphere is `n`, and the number of every closed manifold is the partition
  function of the colouring theory.
* Properties: the doubled cylinder over `Σ` has a number of modulus `dim H Σ`; reversal of the
  orientation keeps norms; the number of a manifold cut into two parts is at most the product of
  the norms of their vectors, and equal to it for a double.
* Properties of the number of a closed manifold: its modulus is unchanged by reversing the
  orientation and is multiplicative on disjoint unions.
* Properties of the number, exact in a strict theory and up to a phase in every one: it is that
  of every bordism diffeomorphic to the manifold, it is `1` for the empty manifold, the inner
  product of the halves of a cut, conjugated by reversal, multiplicative, `dim H Σ` for `Σ × S¹`
  and the trace of `U f` for the mapping torus of `f`; with a line at the 2-sphere
  `Z(M # N) Z(S³) = Z(M) Z(N)` up to a phase.
* Property: other representatives up to phases of the vectors of a theory give a theory again.
* Property: on closed surfaces the maps of diffeomorphisms depend only on isotopy classes and
  are a projective unitary action of the mapping classes, induced by the mapping cylinders.
* Non-examples: no theory has only vectors of norm `0`, and none has only vectors of norm `1`
  unless all its spaces are lines.
-/

namespace BordismB.UnitaryTQFT3Sanity

noncomputable section

open CategoryTheory MonoidalCategory ClosedOrientedManifold Colouring ColouringSurface
open ColouringTQFT3
open scoped Manifold ContDiff TensorProduct ComplexConjugate

/-! ### The laws -/

variable (T : UnitaryTQFT3)

/-- The empty 3-manifold has a number of modulus `1`. -/
theorem norm_vec_empty : ‖T.unit (T.vec (Hom.id (empty 2)))‖ = 1 :=
  (EqUpToPhase.norm_eq T.vec_empty).trans norm_one

/-- **Non-example.**  No theory gives every 3-manifold the vector `0`. -/
theorem exists_vec_ne_zero : ∃ (M : ClosedOrientedManifold 2) (s : Hom (empty 2) M), T.vec s ≠ 0 :=
  ⟨empty 2, Hom.id (empty 2), fun h => by simpa [h] using norm_vec_empty T⟩

/-- Reversing the orientation keeps the norm. -/
theorem norm_vec_opposite {M : ClosedOrientedManifold 2} (s : Hom (empty 2) M) :
    ‖T.vec s.opposite‖ = ‖T.vec s‖ :=
  (EqUpToPhase.norm_eq (T.vec_opposite s)).trans ((T.conj M).norm_map _)

/-- The number of a double is the square of the norm of the vector of the half. -/
theorem norm_double {M : ClosedOrientedManifold 2} (s : Hom (empty 2) M) :
    ‖T.unit (T.vec (s.comp s.reverse))‖ = ‖T.vec s‖ ^ 2 := by
  rw [EqUpToPhase.norm_eq (T.vec_glue s s), inner_self_eq_norm_sq_to_K, norm_pow]
  simp

/-- The number of a manifold cut into two parts is bounded by the norms of the two vectors. -/
theorem norm_cut_le {M : ClosedOrientedManifold 2} (s₁ s₂ : Hom (empty 2) M) :
    ‖T.unit (T.vec (s₁.comp s₂.reverse))‖ ≤ ‖T.vec s₁‖ * ‖T.vec s₂‖ := by
  rw [EqUpToPhase.norm_eq (T.vec_glue s₁ s₂), mul_comm]
  exact norm_inner_le_norm _ _

/-- The antiunitary map of the orientation reversal conjugates inner products. -/
theorem inner_conj_conj {M : ClosedOrientedManifold 2} (x y : T.H M) :
    inner ℂ (T.conj M x) (T.conj M y) = inner ℂ y x := by
  have hre : ∀ u v : T.H M, (inner ℂ (T.conj M u) (T.conj M v)).re = (inner ℂ u v).re := by
    intro u v
    have h := norm_add_sq (𝕜 := ℂ) (T.conj M u) (T.conj M v)
    rw [← map_add, (T.conj M).norm_map, (T.conj M).norm_map, (T.conj M).norm_map,
      norm_add_sq (𝕜 := ℂ) u v] at h
    simpa using h.symm
  refine Complex.ext ((hre x y).trans (inner_re_symm (𝕜 := ℂ) x y)) ?_
  have h := hre x (Complex.I • y)
  rw [map_smulₛₗ, inner_smul_right, inner_smul_right] at h
  simp at h
  rw [h, ← inner_conj_symm x y, Complex.conj_im]
  simp

/-- **Property.**  The space of the surface with the opposite orientation is the dual space: the
Hermitian form and the conjugation give a pairing that identifies it with the linear forms on
`H Σ`. -/
theorem exists_dual_pairing (M : ClosedOrientedManifold 2) :
    ∃ e : T.H M.reverse ≃ₗ[ℂ] Module.Dual ℂ (T.H M),
      ∀ x y : T.H M, e (T.conj M x) y = inner ℂ x y := by
  let f : T.H M.reverse →ₗ[ℂ] Module.Dual ℂ (T.H M) :=
    (innerₛₗ ℂ).comp (T.conj M).symm.toLinearEquiv.toLinearMap
  have hf : ∀ x y, f (T.conj M x) y = inner ℂ x y := fun x y => by
    change inner ℂ ((T.conj M).symm (T.conj M x)) y = _
    rw [LinearIsometryEquiv.symm_apply_apply]
  have hinj : Function.Injective f := fun u v h => by
    obtain ⟨x, rfl⟩ := (T.conj M).surjective u
    obtain ⟨x', rfl⟩ := (T.conj M).surjective v
    exact congrArg _ (ext_inner_right ℂ fun y => by rw [← hf, ← hf, h])
  have hr₀ : Module.finrank ℂ (T.H M.reverse) = Module.finrank ℂ (T.H M) :=
    T.closedGluing.finrank_H_reverse M
  have hr : Module.finrank ℂ (T.H M.reverse) = Module.finrank ℂ (Module.Dual ℂ (T.H M)) :=
    hr₀.trans Subspace.dual_finrank_eq.symm
  exact ⟨f.linearEquivOfInjective hinj hr, hf⟩

/-- **Property.**  The vectors are a symmetric monoidal projective functor on all cobordisms: a
linear map for every class of cobordisms, with matrix elements the inner products with the vector
of the cobordism bent to `∅ → Σ₁ ⊔ Σ̄₀`.  Each up to one phase, these maps compose as cobordisms
do, the cylinder has the identity, a disjoint union the tensor product, the exchange of two
surfaces the exchange of factors, regrouping and an empty part the canonical maps, the reversed
cobordism the adjoint, the cobordism of a
diffeomorphism its unitary map, and a cobordism out of the empty surface carries `1` to its
vector. -/
theorem exists_projective_functor (T : UnitaryTQFT3) :
    ∃ Z : ∀ {M N : ClosedOrientedManifold 2}, Hom M N → (T.H M →ₗ[ℂ] T.H N),
      (∀ {M N : ClosedOrientedManifold 2} (W : BordismB M N) (x : T.H M) (y : T.H N),
        inner ℂ y (Z (Hom.mk W) x) =
          inner ℂ (T.tensor N M.reverse (y ⊗ₜ[ℂ] T.conj M x)) (T.vec (Hom.mk W.bendIn))) ∧
      (∀ {M N P : ClosedOrientedManifold 2} (f : Hom M N) (g : Hom N P),
        EqUpToPhase (fun x => Z (f.comp g) x) (fun x => Z g (Z f x))) ∧
      (∀ M : ClosedOrientedManifold 2, EqUpToPhase (fun x => Z (Hom.id M) x) (fun x => x)) ∧
      (∀ {M N M' N' : ClosedOrientedManifold 2} (f : M ⟶ N) (g : M' ⟶ N'),
        EqUpToPhase (fun p : T.H M × T.H M' => Z (f ⊗ₘ g) (T.tensor M M' (p.1 ⊗ₜ[ℂ] p.2)))
          (fun p : T.H M × T.H M' => T.tensor N N' (Z f p.1 ⊗ₜ[ℂ] Z g p.2))) ∧
      (∀ M N : ClosedOrientedManifold 2,
        EqUpToPhase
          (fun p : T.H M × T.H N => Z (β_ M N).hom (T.tensor M N (p.1 ⊗ₜ[ℂ] p.2)))
          (fun p : T.H M × T.H N => T.tensor N M (p.2 ⊗ₜ[ℂ] p.1))) ∧
      (∀ A B C : ClosedOrientedManifold 2,
        EqUpToPhase
          (fun p : T.H A × T.H B × T.H C => Z (α_ A B C).hom
            (T.tensor (A.sum B) C (T.tensor A B (p.1 ⊗ₜ[ℂ] p.2.1) ⊗ₜ[ℂ] p.2.2)))
          (fun p : T.H A × T.H B × T.H C =>
            T.tensor A (B.sum C) (p.1 ⊗ₜ[ℂ] T.tensor B C (p.2.1 ⊗ₜ[ℂ] p.2.2)))) ∧
      (∀ A : ClosedOrientedManifold 2,
        EqUpToPhase
          (fun p : T.H A × T.H (empty 2) => Z (ρ_ A).hom (T.tensor A (empty 2) (p.1 ⊗ₜ[ℂ] p.2)))
          (fun p : T.H A × T.H (empty 2) => T.unit p.2 • p.1)) ∧
      (∀ {M N : ClosedOrientedManifold 2} (f : Hom M N),
        EqUpToPhase (fun y : T.H N => Z f.reverse y)
          (fun y : T.H N => LinearMap.adjoint (Z f) y)) ∧
      (∀ {M N : ClosedOrientedManifold 2} (f : SurfaceDiffeo M N)
        (hf : M.orientation.Preserves N.orientation f),
        EqUpToPhase (fun x => Z (Hom.ofDiffeo f hf) x) (fun x => T.U f hf x)) ∧
      ∀ {M : ClosedOrientedManifold 2} (s : Hom (empty 2) M),
        EqUpToPhase (Z s (T.unit.symm 1)) (T.vec s) :=
  ⟨fun {_ _} s => T.bordismMap s, fun {_ _} W x y => T.inner_bordismMap W x y,
    fun {_ _ _} f g => T.bordismMap_comp f g, T.bordismMap_id,
    fun {_ _ _ _} f g => FurtherTheory.bordismMap_tensorHom T f g,
    FurtherTheory.bordismMap_braiding T, FurtherTheory.bordismMap_associator T,
    FurtherTheory.bordismMap_rightUnitor T,
    fun {_ _} f => FurtherTheory.bordismMap_reverse T f,
    fun {_ _} f hf => T.bordismMap_ofDiffeo f hf, fun {_} s => T.bordismMap_unit s⟩

/-- **Property.**  The number of a closed manifold is, up to a phase, the number by which the
functor multiplies when the manifold is read as a cobordism from the empty surface to itself. -/
theorem closedValue_eq_bordismMap (T : UnitaryTQFT3) (M : ClosedOrientedManifold 3) :
    EqUpToPhase
      (T.unit (T.bordismMap (Hom.mk (BordismB.ofClosed (M := empty 2) (N := empty 2)
        (Manifold.OverHalfSpace 3 M.carrier)
        (Manifold.OverHalfSpace.orientation 3 M.orientation))) (T.unit.symm 1)))
      (T.closedValue M) := by
  obtain ⟨c, hc, h⟩ := T.bordismMap_unit (Hom.mk (BordismB.ofClosed (M := empty 2) (N := empty 2)
    (Manifold.OverHalfSpace 3 M.carrier) (Manifold.OverHalfSpace.orientation 3 M.orientation)))
  exact ⟨c, hc, by rw [h, map_smul]; rfl⟩

/-- **Property.**  Isotopic diffeomorphisms of surfaces act by the same unitary up to a phase. -/
theorem U_eq_of_isotopic (T : UnitaryTQFT3) {M N : ClosedOrientedManifold 2}
    {f g : OrientedDiffeo M N} (h : f.Isotopic g) :
    EqUpToPhase (fun x => T.U f.1 f.2 x) (fun x => T.U g.1 g.2 x) := by
  have hf := T.bordismMap_ofDiffeo f.1 f.2
  rw [h.ofDiffeo_eq] at hf
  obtain ⟨a, ha, hfa⟩ := hf
  obtain ⟨b, hb, hgb⟩ := T.bordismMap_ofDiffeo g.1 g.2
  have ha0 : a ≠ 0 := fun e => by simp [e] at ha
  refine ⟨a⁻¹ * b, by simp [ha, hb], funext fun x => ?_⟩
  have hx := (congrFun hfa x).symm.trans (congrFun hgb x)
  simp only [Pi.smul_apply] at hx ⊢
  rw [mul_smul, ← hx, inv_smul_smul₀ ha0]

/-- **Property.**  A theory acts projectively and unitarily on the mapping classes of each closed
surface, by the maps of the mapping cylinders: the action depends only on the isotopy class, is
the map of the mapping cylinder, composes up to a phase, and the identity is a phase. -/
theorem exists_mappingClass_action (T : UnitaryTQFT3) (M : ClosedOrientedManifold 2) :
    ∃ ρ : OrientedDiffeo M M → (T.H M ≃ₗᵢ[ℂ] T.H M),
      (∀ f g, f.Isotopic g → EqUpToPhase (fun x => ρ f x) (fun x => ρ g x)) ∧
      (∀ f, EqUpToPhase (fun x => T.bordismMap (Hom.ofDiffeo f.1 f.2) x) (fun x => ρ f x)) ∧
      (∀ f g : OrientedDiffeo M M,
        EqUpToPhase (fun x => ρ ⟨f.1.trans g.1, preserves_trans f.2 g.2⟩ x)
          (fun x => ρ g (ρ f x))) ∧
      EqUpToPhase (fun x => ρ ⟨Diffeomorph.refl (𝓡 2) M.carrier ∞, preserves_refl M⟩ x)
        (fun x => x) := by
  refine ⟨fun f => T.U f.1 f.2, fun f g h => U_eq_of_isotopic T h,
    fun f => T.bordismMap_ofDiffeo f.1 f.2, fun f g => T.U_trans f.1 f.2 g.1 g.2, ?_⟩
  obtain ⟨c, hc, h⟩ := T.exists_U_refl M
  exact ⟨c, hc, funext h⟩

/-- **Property.**  Every unitary theory in the functorial sense, a symmetric monoidal functor
from bordisms to Hilbert spaces for which reversal is the adjoint, is a theory in vector form
with exact laws: the spaces are isometric to those of the functor, the maps that the vectors give
to cobordisms are the values of the functor, and the numbers of closed manifolds are its
partition functions. -/
theorem exists_of_isHilbertUnitary (Z : TQFT 2 (ModuleCat.{0} ℂ))
    (h : ∀ S : ClosedOrientedManifold 2, Z.obj S →ₗ⋆[ℂ] Z.obj S →ₗ[ℂ] ℂ)
    (hZ : Z.IsHilbertUnitary h) :
    ∃ (T : UnitaryTQFT3) (e : ∀ S : ClosedOrientedManifold 2, T.H S ≃ₗ[ℂ] Z.obj S),
      T.IsStrict ∧
      (∀ S x y, inner ℂ x y = h S (e S x) (e S y)) ∧
      (∀ {M N : ClosedOrientedManifold 2} (W : M ⟶ N) (x : T.H M),
        e N (T.bordismMap W x) = (Z.map W).hom (e M x)) ∧
      ∀ M : ClosedOrientedManifold 3, T.closedValue M = Z.partitionFunction
        (BordismB.ofClosed (M := empty 2) (N := empty 2) (Manifold.OverHalfSpace 3 M.carrier)
          (Manifold.OverHalfSpace.orientation 3 M.orientation)) :=
  ⟨FurtherTheory.FunctorForm.ofFunctor hZ, fun S => LinearEquiv.refl ℂ (Z.obj S),
    FurtherTheory.FunctorForm.isStrict_ofFunctor hZ, fun _ _ _ => rfl,
    fun W x => FurtherTheory.FunctorForm.bordismMap_ofFunctor hZ W x,
    FurtherTheory.FunctorForm.closedValue_ofFunctor hZ⟩

/-- The tensor identification as a unitary map. -/
def tensorIso (M N : ClosedOrientedManifold 2) : T.H M ⊗[ℂ] T.H N ≃ₗᵢ[ℂ] T.H (M.sum N) :=
  (T.tensor M N).isometryOfInner fun a b => by
    induction a using TensorProduct.induction_on with
    | zero => simp
    | tmul x y =>
      induction b using TensorProduct.induction_on with
      | zero => simp
      | tmul x' y' => rw [T.inner_tensor, TensorProduct.inner_tmul]
      | add u v hu hv => rw [map_add, inner_add_right, inner_add_right, hu, hv]
    | add u v hu hv => rw [map_add, inner_add_left, inner_add_left, hu, hv]

/-- **Property.**  The cylinder over a surface doubles to a closed manifold whose number has
modulus the dimension of the space of the surface. -/
theorem norm_doubled_cylinder (T : UnitaryTQFT3) (M : ClosedOrientedManifold 2) :
    ‖T.unit (T.vec ((Hom.mk (cylinder M).bendIn).comp (Hom.mk (cylinder M).bendIn).reverse))‖ =
      Module.finrank ℂ (T.H M) := by
  classical
  set G := T
  rw [norm_double G]
  obtain ⟨c, hc, hcyl⟩ := T.vec_cylinder M
  let b := stdOrthonormalBasis ℂ (G.H M)
  have hon : Orthonormal ℂ fun i => G.conj M (b i) := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [inner_conj_conj G, orthonormal_iff_ite.1 b.orthonormal]
    exact if_congr eq_comm rfl rfl
  have hsp : ⊤ ≤ Submodule.span ℂ (Set.range fun i => G.conj M (b i)) := by
    intro y _
    obtain ⟨x, rfl⟩ := (G.conj M).surjective y
    rw [← b.sum_repr x, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_smulₛₗ]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let b' := OrthonormalBasis.mk hon hsp
  let B := (b.tensorProduct b').map (tensorIso G M M.reverse)
  have hB : ∀ p, B p = G.tensor M M.reverse (b p.1 ⊗ₜ[ℂ] G.conj M (b p.2)) := fun p => by
    rw [OrthonormalBasis.map_apply, OrthonormalBasis.tensorProduct_apply,
      OrthonormalBasis.coe_mk]
    rfl
  set v := G.vec (Hom.mk (cylinder M).bendIn)
  rw [← B.sum_sq_norm_inner_right v, Fintype.sum_prod_type]
  have hv : ∀ i j, ‖inner ℂ (B (i, j)) v‖ ^ 2 = if i = j then (1 : ℝ) else 0 := fun i j => by
    have h1 : inner ℂ (B (i, j)) v = c • inner ℂ (b i) (b j) := by
      rw [hB]
      exact congrFun hcyl (b i, b j)
    rw [h1, norm_smul, hc, one_mul, orthonormal_iff_ite.1 b.orthonormal]
    split_ifs <;> simp
  simp [hv]

/-- **Property.**  Gluing the disjoint unions `a ⊔ c` and `b ⊔ c̄` along the boundary of `c` gives
a vector of norm `‖a‖ ‖b‖ ‖c‖²`, the norm for the disjoint union of `a`, `b` and the double of
`c`. -/
theorem norm_glueAlong_sum (T : UnitaryTQFT3) {M₁ M₂ M₃ : ClosedOrientedManifold 2}
    (a : Hom (empty 2) M₁) (b : Hom (empty 2) M₂) (c : Hom (empty 2) M₃) :
    ‖T.vec (Hom.glueAlong
      (CategoryStruct.comp (λ_ (𝟙_ (ClosedOrientedManifold 2))).inv
        ((a : 𝟙_ (ClosedOrientedManifold 2) ⟶ M₁) ⊗ₘ (c : 𝟙_ (ClosedOrientedManifold 2) ⟶ M₃)))
      (CategoryStruct.comp (λ_ (𝟙_ (ClosedOrientedManifold 2))).inv
        ((b : 𝟙_ (ClosedOrientedManifold 2) ⟶ M₂) ⊗ₘ
          (c.opposite : 𝟙_ (ClosedOrientedManifold 2) ⟶ M₃.reverse))))‖ =
      ‖T.vec a‖ * ‖T.vec b‖ * ‖T.vec c‖ ^ 2 := by
  obtain ⟨k₁, hk₁, h₁⟩ := T.vec_sum a c
  obtain ⟨k₂, hk₂, h₂⟩ := T.vec_sum b c.opposite
  obtain ⟨k₃, hk₃, h₃⟩ := T.vec_opposite c
  rw [EqUpToPhase.norm_eq (T.vec_glueAlong _ _), h₁, h₂, h₃]
  simp only [map_smul, LinearEquiv.symm_apply_apply, TensorProduct.tmul_smul,
    ← TensorProduct.smul_tmul', smul_smul, tensorContract, LinearMap.comp_apply,
    LinearEquiv.coe_coe, TensorProduct.tensorTensorTensorComm_tmul, TensorProduct.map_tmul,
    TensorProduct.lift.tmul, LinearMap.id_apply, TensorProduct.rid_tmul, norm_smul, norm_mul,
    hk₁, hk₂, hk₃, one_mul, mul_one]
  rw [show T.tensor M₁ M₂ (T.vec a ⊗ₜ[ℂ] T.vec b) = tensorIso T M₁ M₂ (T.vec a ⊗ₜ[ℂ] T.vec b) from
    rfl, LinearIsometryEquiv.norm_map, TensorProduct.norm_tmul]
  change ‖inner ℂ (T.conj M₃ (T.vec c)) (T.conj M₃ (T.vec c))‖ * _ = _
  rw [inner_self_eq_norm_sq_to_K, norm_pow, LinearIsometryEquiv.norm_map]
  simp
  ring

/-! ### Change of representatives -/

/-- A relation up to phases is unchanged when the two sides are multiplied by numbers of modulus
one. -/
theorem eqUpToPhase_smul {V : Type*} [AddCommMonoid V] [Module ℂ V] {x y : V}
    (h : EqUpToPhase x y) {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    EqUpToPhase (a • x) (b • y) := by
  obtain ⟨c, hc, rfl⟩ := h
  have hb0 : b ≠ 0 := fun e => by simp [e] at hb
  refine ⟨a * c * b⁻¹, by simp [ha, hb, hc], ?_⟩
  rw [smul_smul, smul_smul, mul_assoc (a * c), inv_mul_cancel₀ hb0, mul_one]

/-- Other representatives of the same states: the vectors of a theory multiplied by numbers of
modulus one. -/
def rephase (T : UnitaryTQFT3)
    (φ : ∀ M : ClosedOrientedManifold 2, Hom (empty 2) M → ℂ) (hφ : ∀ M s, ‖φ M s‖ = 1) :
    UnitaryTQFT3 :=
    { T with
      vec := fun {M} s => φ M s • T.vec s
      U_vec := fun f hf S₁ S₂ ψ hψ h => by
        rw [map_smul]
        exact eqUpToPhase_smul (T.U_vec f hf S₁ S₂ ψ hψ h) (hφ _ _) (hφ _ _)
      vec_empty := by
        rw [map_smul, ← one_smul ℂ (1 : ℂ)]
        exact eqUpToPhase_smul T.vec_empty (hφ _ _) norm_one
      vec_sum := fun s t => by
        rw [TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', smul_smul, map_smul]
        exact eqUpToPhase_smul (T.vec_sum s t) (hφ _ _) (by simp [hφ])
      vec_opposite := fun s => by
        rw [map_smulₛₗ]
        exact eqUpToPhase_smul (T.vec_opposite s) (hφ _ _) (by simp [hφ])
      vec_glue := fun s₁ s₂ => by
        rw [map_smul, inner_smul_left, inner_smul_right, ← mul_assoc, ← smul_eq_mul (a := _ * _)]
        exact eqUpToPhase_smul (T.vec_glue s₁ s₂) (hφ _ _) (by simp [hφ])
      vec_cylinder := fun M => by
        obtain ⟨c, hc, h⟩ := T.vec_cylinder M
        refine ⟨φ _ (Hom.mk (cylinder M).bendIn) * c, by simp [hφ, hc], funext fun p => ?_⟩
        simp only [inner_smul_right, Pi.smul_apply, smul_eq_mul]
        rw [show inner ℂ (T.tensor M M.reverse (p.1 ⊗ₜ[ℂ] T.conj M p.2))
          (T.vec (Hom.mk (cylinder M).bendIn)) = c • inner ℂ p.1 p.2 from congrFun h p,
          smul_eq_mul, mul_assoc]
      vec_glueAlong := fun {M₁ M₂ M₃} s₁ s₂ => by
        simp only [map_smul, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', smul_smul]
        exact eqUpToPhase_smul (T.vec_glueAlong s₁ s₂) (hφ _ _) (by simp [hφ]) }

/-- **Property.**  Other representatives of the same states: multiplying the vectors of a theory
by arbitrary numbers of modulus one gives a theory again, with the same moduli of the numbers of
closed manifolds. -/
theorem exists_rephase (T : UnitaryTQFT3)
    (φ : ∀ M : ClosedOrientedManifold 2, Hom (empty 2) M → ℂ) (hφ : ∀ M s, ‖φ M s‖ = 1) :
    ∃ T' : UnitaryTQFT3,
      (∀ M : ClosedOrientedManifold 3, ‖T'.closedValue M‖ = ‖T.closedValue M‖) ∧
      ∀ M : ClosedOrientedManifold 3, T'.closedValue M = φ (empty 2)
        (Hom.mk (BordismB.ofClosed (M := empty 2) (N := empty 2)
          (Manifold.OverHalfSpace 3 M.carrier)
          (Manifold.OverHalfSpace.orientation 3 M.orientation))) * T.closedValue M := by
  let G : UnitaryTQFT3 := rephase T φ hφ
  refine ⟨G, fun M => ?_, fun M => ?_⟩
  · change ‖T.unit (φ _ _ • T.vec _)‖ = _
    rw [map_smul, norm_smul, hφ, one_mul]
    rfl
  · change T.unit (φ _ _ • T.vec _) = _
    rw [map_smul]
    rfl

open Set ClosedGluingTheory in
/-- **Property.**  An orientation-preserving diffeomorphism keeps the modulus of the number of a
closed manifold. -/
theorem norm_closedValue_diffeomorph (T : UnitaryTQFT3) (M N : ClosedOrientedManifold 3)
    (ψ : M.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N.carrier) (hψ : M.orientation.Preserves N.orientation ψ) :
    ‖T.closedValue N‖ = ‖T.closedValue M‖ := by
  refine HasRegionNorm.unique (hasRegionNorm_univ (Z := T.closedGluing) N) ?_
  have h := (hasRegionNorm_univ (Z := T.closedGluing) M).map (N := N) (φ := ψ)
    (fun x _ => ψ.isLocalDiffeomorph x) (Or.inl fun x _ => hψ x) ψ.injective.injOn
  rwa [image_univ, EquivLike.range_eq_univ] at h

open Set ClosedGluingTheory in
/-- **Property.**  Reversing the orientation of a closed manifold keeps the modulus of its
number. -/
theorem norm_closedValue_reverse (T : UnitaryTQFT3) (M : ClosedOrientedManifold 3) :
    ‖T.closedValue M.reverse‖ = ‖T.closedValue M‖ := by
  refine HasRegionNorm.unique (hasRegionNorm_univ (Z := T.closedGluing) M.reverse) ?_
  have h := (hasRegionNorm_univ (Z := T.closedGluing) M).map (N := M.reverse) (φ := id)
    (fun x _ => (Diffeomorph.refl (𝓡 3) M.carrier ∞).isLocalDiffeomorph x)
    (Or.inr fun x _ => by
      change M.orientation.PreservesAt (-(-M.orientation)) id x
      rw [Manifold.Orientation.neg_neg]
      exact Manifold.Orientation.preservesAt_id _ x) (injOn_id _)
  exact (image_id univ : id '' (univ : Set M.carrier) = univ) ▸ h

open Set ClosedGluingTheory in
/-- **Property.**  The modulus of the number of a disjoint union is the product of the moduli. -/
theorem norm_closedValue_sum (T : UnitaryTQFT3) (M N : ClosedOrientedManifold 3) :
    ‖T.closedValue (M.sum N)‖ = ‖T.closedValue M‖ * ‖T.closedValue N‖ := by
  refine HasRegionNorm.unique (hasRegionNorm_univ (Z := T.closedGluing) (M.sum N)) ?_
  have hl := (hasRegionNorm_univ (Z := T.closedGluing) M).map (N := M.sum N) (φ := Sum.inl)
    (fun x _ => isLocalDiffeomorphAt_inl x)
    (Or.inl fun x _ => Manifold.Orientation.preserves_inl M.orientation N.orientation x)
    Sum.inl_injective.injOn
  have hr := (hasRegionNorm_univ (Z := T.closedGluing) N).map (N := M.sum N) (φ := Sum.inr)
    (fun x _ => isLocalDiffeomorphAt_inr x)
    (Or.inl fun x _ => Manifold.Orientation.preserves_inr M.orientation N.orientation x)
    Sum.inr_injective.injOn
  have h := hl.union hr disjoint_image_inl_image_inr
  have hu : (Sum.inl '' univ ∪ Sum.inr '' univ : Set (M.carrier ⊕ N.carrier)) = univ := by
    rw [image_univ, image_univ, range_inl_union_range_inr]
  exact hu ▸ h

/-! ### The number of a closed manifold -/

/-- **Property.**  The number of `M` is the number of every bordism between empty surfaces that an
orientation-preserving diffeomorphism identifies with `M`. -/
theorem closedValue_eq_of_diffeomorph (T : UnitaryTQFT3) (M : ClosedOrientedManifold 3)
    (W : BordismB (empty 2) (empty 2))
    (ψ : M.carrier ≃ₘ^∞⟮𝓡 3, 𝓡∂ (2 + 1)⟯ W.carrier)
    (hψ : M.orientation.Preserves W.orientation ψ) :
    T.closedValue M = T.unit (T.vec (Hom.mk W)) :=
  FurtherTheory.closedValue_eq_of_diffeomorph T M W ψ hψ

/-- **Property.**  Manifolds with an orientation-preserving diffeomorphism have one number. -/
theorem closedValue_congr (T : UnitaryTQFT3) (M N : ClosedOrientedManifold 3)
    (ψ : M.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N.carrier) (hψ : M.orientation.Preserves N.orientation ψ) :
    T.closedValue M = T.closedValue N :=
  FurtherTheory.closedValue_congr T M N ψ hψ

/-- **Value.**  The empty manifold has a number of modulus `1`, and `1` in a strict theory. -/
theorem closedValue_empty (T : UnitaryTQFT3) :
    ‖T.closedValue (empty 3)‖ = 1 ∧ (T.IsStrict → T.closedValue (empty 3) = 1) := by
  rw [FurtherTheory.closedValue_empty]
  exact ⟨norm_vec_empty T, fun h => h.vec_empty_eq⟩

/-- **Property.**  The number of a manifold cut into two along a surface is the inner product of
the vectors of the two halves. -/
theorem closedValue_cut (T : UnitaryTQFT3) (M : ClosedOrientedManifold 3)
    {L : ClosedOrientedManifold 2} {W₁ W₂ : BordismB (empty 2) L}
    {j₁ : W₁.carrier → M.toBordism.carrier} {j₂ : W₂.carrier → M.toBordism.carrier}
    (hg : IsGluing W₁ W₂.reverse M.toBordism j₁ j₂) :
    EqUpToPhase (T.closedValue M) (inner ℂ (T.vec (Hom.mk W₂)) (T.vec (Hom.mk W₁))) ∧
      (T.IsStrict →
        T.closedValue M = inner ℂ (T.vec (Hom.mk W₂)) (T.vec (Hom.mk W₁))) :=
  FurtherTheory.closedValue_eq_inner_of_isGluing T M hg

/-- **Property.**  The opposite orientation conjugates the number. -/
theorem closedValue_reverse (T : UnitaryTQFT3) (M : ClosedOrientedManifold 3) :
    EqUpToPhase (T.closedValue M.reverse) (conj (T.closedValue M)) ∧
      (T.IsStrict → T.closedValue M.reverse = conj (T.closedValue M)) :=
  FurtherTheory.closedValue_reverse T M

/-- **Property.**  The number of a disjoint union is the product of the numbers, and that of a
manifold beside its mirror image is `|Z(M)|²`. -/
theorem closedValue_sum (T : UnitaryTQFT3) (M N : ClosedOrientedManifold 3) :
    EqUpToPhase (T.closedValue (M.sum N)) (T.closedValue M * T.closedValue N) ∧
      (T.IsStrict → T.closedValue (M.sum N) = T.closedValue M * T.closedValue N ∧
        T.closedValue (M.sum M.reverse) = ((‖T.closedValue M‖ ^ 2 : ℝ) : ℂ)) := by
  refine ⟨(FurtherTheory.closedValue_sum T M N).1, fun h =>
    ⟨(FurtherTheory.closedValue_sum T M N).2 h, ?_⟩⟩
  rw [(FurtherTheory.closedValue_sum T M M.reverse).2 h,
    (FurtherTheory.closedValue_reverse T M).2 h, Complex.mul_conj']
  norm_cast

/-- **Value.**  The number of `Σ × S¹` is the dimension of the space of `Σ`. -/
theorem closedValue_prod_circle (T : UnitaryTQFT3) (L : ClosedOrientedManifold 2)
    (P : ClosedOrientedManifold 3)
    (ψ : P.carrier ≃ₘ^∞⟮𝓡 3, (𝓡 2).prod (𝓡 1)⟯ L.carrier × Circle)
    (hψ : P.orientation.Preserves (L.orientation.prod Surface.circleOrientation) ψ) :
    EqUpToPhase (T.closedValue P) (Module.finrank ℂ (T.H L) : ℂ) ∧
      (T.IsStrict → T.closedValue P = Module.finrank ℂ (T.H L)) :=
  FurtherTheory.closedValue_prod_circle T L P ψ hψ

/-- **Property.**  The number of the mapping torus of `f`, the cylinder with its ends glued
through `f`, is the trace of `U f`. -/
theorem closedValue_mappingTorus (T : UnitaryTQFT3) (L : ClosedOrientedManifold 2)
    (f : SurfaceDiffeo L L) (hf : L.orientation.Preserves L.orientation f)
    (M : ClosedOrientedManifold 3) (W : BordismB (empty 2) (empty 2))
    (hW : Hom.mk W = (Hom.mk ((cylinder L).bendIn.relabelOut
        (sumCongr (M' := L.reverse) (N' := L.reverse) f
          (Diffeomorph.refl (𝓡 2) L.reverse.carrier ∞))
        (preserves_sumCongr hf (preserves_refl L.reverse)))).comp
      (Hom.mk (cylinder L).bendIn).reverse)
    (ψ : M.carrier ≃ₘ^∞⟮𝓡 3, 𝓡∂ (2 + 1)⟯ W.carrier)
    (hψ : M.orientation.Preserves W.orientation ψ) :
    EqUpToPhase (T.closedValue M)
      (LinearMap.trace ℂ (T.H L) (T.U f hf).toLinearEquiv.toLinearMap) :=
  FurtherTheory.closedValue_mappingTorus T L f hf M W hW ψ hψ

/-! ### The colouring theory -/

variable (n : ℕ)

/-- The 2-sphere, as a closed oriented surface. -/
theorem fact_finrank_three : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- `ℝ⁴` has dimension `3 + 1`. -/
theorem fact_finrank_four : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

attribute [local instance] fact_finrank_three fact_finrank_four

/-- The 2-sphere. -/
def sphereTwo : ClosedOrientedManifold 2 where
  carrier := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  orientation := Manifold.sphereOrientation 2

/-- The 2-sphere is connected. -/
theorem connectedSpace_sphereTwo : ConnectedSpace sphereTwo.carrier :=
  isConnected_iff_connectedSpace.1 (isConnected_sphere (by simp [← Module.finrank_eq_rank]) _
    zero_le_one)

/-- The 3-sphere. -/
def sphereThree : ClosedOrientedManifold 3 where
  carrier := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
  orientation := Manifold.sphereOrientation 3

/-- The 3-sphere is connected. -/
theorem connectedSpace_sphereThree : ConnectedSpace sphereThree.carrier :=
  isConnected_iff_connectedSpace.1 (isConnected_sphere (by simp [← Module.finrank_eq_rank]) _
    zero_le_one)

/-- **Value.**  With `n` colours the space of the 2-sphere has dimension `n`. -/
theorem finrank_colouring_sphereTwo :
    Module.finrank ℂ ((UnitaryTQFT3.colouring n).H sphereTwo) = n := by
  have := connectedSpace_sphereTwo
  refine (finrank_euclideanSpace (𝕜 := ℂ)
    (ι := LocallyConstant sphereTwo.carrier (Fin n))).trans ?_
  rw [← Fintype.card_congr (constEquivOfConnected (Fin n) sphereTwo), Fintype.card_fin]

/-- The number of a closed 3-manifold in the colouring theory is its partition function. -/
theorem closedValue_colouring (M : ClosedOrientedManifold 3) :
    (UnitaryTQFT3.colouring n).closedValue M =
      (colouringTQFT ℂ (Fin n) 2).partitionFunction
        (BordismB.ofClosed (M := empty 2) (N := empty 2) (Manifold.OverHalfSpace 3 M.carrier)
          (Manifold.OverHalfSpace.orientation 3 M.orientation)) := by
  set W := BordismB.ofClosed (M := empty 2) (N := empty 2) (Manifold.OverHalfSpace 3 M.carrier)
    (Manifold.OverHalfSpace.orientation 3 M.orientation)
  set f := ((colouringTQFT ℂ (Fin n) 2).map (Hom.mk W : empty 2 ⟶ empty 2)).hom
    (unitMap ℂ (Fin n) 2 1)
  have hid : ((εIso ℂ (Fin n) 2).inv ≫ (εIso ℂ (Fin n) 2).hom).hom f = f :=
    congrArg (fun φ => φ.hom f) (εIso ℂ (Fin n) 2).inv_hom_id
  change f (emptyColouring 2 (Fin n)) = 
    (Functor.OplaxMonoidal.η (colouringTQFT ℂ (Fin n) 2).toFunctor).hom f
  rw [η_colouringTQFT]
  exact (congrFun hid (emptyColouring 2 (Fin n))).symm

/-- The number of a connected closed 3-manifold in the colouring theory is the number of
colours. -/
theorem closedValue_colouring_of_connected (M : ClosedOrientedManifold 3)
    [ConnectedSpace M.carrier] : (UnitaryTQFT3.colouring n).closedValue M = n := by
  have : ConnectedSpace (BordismB.ofClosed (M := empty 2) (N := empty 2)
      (Manifold.OverHalfSpace 3 M.carrier)
      (Manifold.OverHalfSpace.orientation 3 M.orientation)).carrier :=
    inferInstanceAs (ConnectedSpace M.carrier)
  refine (colourMap_apply_of_isEmpty _ _ _).trans ?_
  simp

/-- **Value.**  The 3-sphere has the number `n`. -/
theorem closedValue_colouring_sphere :
    (UnitaryTQFT3.colouring n).closedValue sphereThree = n :=
  haveI := connectedSpace_sphereThree
  closedValue_colouring_of_connected n sphereThree

/-- **Example.**  Theories without anomaly are among the projective ones: in the colouring theory
the empty manifold has the number `1`, vectors are multiplicative, the reversal conjugates and
cutting gives the inner product, all exactly. -/
theorem colouring_exact :
    (UnitaryTQFT3.colouring n).unit ((UnitaryTQFT3.colouring n).vec (Hom.id (empty 2))) = 1 ∧
    (∀ {M N : ClosedOrientedManifold 2} (s : Hom (empty 2) M) (t : Hom (empty 2) N),
      (UnitaryTQFT3.colouring n).vec (CategoryStruct.comp (λ_ (𝟙_ (ClosedOrientedManifold 2))).inv
        ((s : 𝟙_ (ClosedOrientedManifold 2) ⟶ M) ⊗ₘ (t : 𝟙_ (ClosedOrientedManifold 2) ⟶ N))) =
        (UnitaryTQFT3.colouring n).tensor M N
          ((UnitaryTQFT3.colouring n).vec s ⊗ₜ[ℂ] (UnitaryTQFT3.colouring n).vec t)) ∧
    (∀ {M : ClosedOrientedManifold 2} (s : Hom (empty 2) M),
      (UnitaryTQFT3.colouring n).vec s.opposite =
        (UnitaryTQFT3.colouring n).conj M ((UnitaryTQFT3.colouring n).vec s)) ∧
    ∀ {M : ClosedOrientedManifold 2} (s₁ s₂ : Hom (empty 2) M),
      (UnitaryTQFT3.colouring n).unit ((UnitaryTQFT3.colouring n).vec (s₁.comp s₂.reverse)) =
        inner ℂ ((UnitaryTQFT3.colouring n).vec s₂) ((UnitaryTQFT3.colouring n).vec s₁) :=
  ⟨unitIso_vector_id, fun s t => vector_sum s t, fun s => vector_opposite s,
    fun s₁ s₂ => unitIso_vector_comp_reverse s₁ s₂⟩

/-- **Example.**  For every `n` there is a theory with a space of dimension `n` for the 2-sphere
and the number `n` for the 3-sphere. -/
theorem exists_unitaryTQFT3 :
    ∃ T : UnitaryTQFT3, Module.finrank ℂ (T.H sphereTwo) = n ∧ T.closedValue sphereThree = n :=
  ⟨UnitaryTQFT3.colouring n, finrank_colouring_sphereTwo n, closedValue_colouring_sphere n⟩

/-- **Value.**  Every natural number is the number of a non-empty closed 3-manifold in some
theory. -/
theorem exists_closedValue_eq :
    ∃ (T : UnitaryTQFT3) (M : ClosedOrientedManifold 3), Nonempty M.carrier ∧
      T.closedValue M = n :=
  ⟨UnitaryTQFT3.colouring n, sphereThree,
    (connectedSpace_sphereThree.toNonempty), closedValue_colouring_sphere n⟩

/-- **Example.**  The theory of Dijkgraaf and Witten of a finite group and a 3-cocycle has exact
laws, a line on the 2-sphere, and the number `1 / |G|` on the 3-sphere. -/
theorem exists_dijkgraafWitten {G : Type} [Group G] [Finite G] (α : G → G → G → Circle)
    (hα : groupCohomology.IsMulCocycle₃B α) :
    ∃ T : UnitaryTQFT3, T.IsStrict ∧ Module.finrank ℂ (T.H sphereTwo) = 1 ∧
      T.closedValue sphereThree = (Nat.card G : ℂ)⁻¹ :=
  FurtherTheory.FunctorForm.exists_gaugeTheory α hα

/-- **Value.**  The group of order two gives a theory with a line on the 2-sphere and the number
`1 / 2` on the 3-sphere, strictly between `0` and `1`. -/
theorem exists_closedValue_sphere_eq_half :
    ∃ T : UnitaryTQFT3, T.IsStrict ∧ Module.finrank ℂ (T.H sphereTwo) = 1 ∧
      T.closedValue sphereThree = ((1 / 2 : ℝ) : ℂ) := by
  obtain ⟨T, hT, h2, h3⟩ := exists_dijkgraafWitten (G := ℤˣ) (fun _ _ _ => 1)
    groupCohomology.isMulCocycle₃_one
  refine ⟨T, hT, h2, h3.trans ?_⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_units_int]
  norm_num

/-- **Value.**  `S² × S¹` has the number `n` with `n` colours, and `1` in the theory of Dijkgraaf
and Witten of a finite group, where `S³` has `1 / |G|`. -/
theorem exists_closedValue_sphereTimesCircle :
    ∃ P : ClosedOrientedManifold 3, P.IsSphereTimesCircle ∧
      ‖(UnitaryTQFT3.colouring n).closedValue P‖ = n ∧
      ∃ T : UnitaryTQFT3, T.IsStrict ∧ T.closedValue P = 1 ∧
        T.closedValue sphereThree = ((1 / 2 : ℝ) : ℂ) := by
  let P : ClosedOrientedManifold 3 := SphereCircle.manifold
  let ψ := SphereCircle.prod
  have hψ := SphereCircle.preserves_prod
  obtain ⟨T, hT, h2, h3⟩ := exists_closedValue_sphere_eq_half
  refine ⟨P, ⟨ψ, hψ⟩, ?_, T, hT, ?_, h3⟩
  · rw [(closedValue_prod_circle _ sphereTwo P ψ hψ).1.norm_eq, finrank_colouring_sphereTwo]
    simp
  · rw [(closedValue_prod_circle T sphereTwo P ψ hψ).2 hT, h2]
    simp

/-- **Property.**  With a line at the 2-sphere the number of a connected sum is, up to a phase,
`Z(M) Z(N) / Z(S³)`. -/
theorem closedValue_connectedSum (T : UnitaryTQFT3)
    (h : Module.finrank ℂ (T.H sphereTwo) = 1) (M N P : ClosedOrientedManifold 3)
    (hP : Manifold3.IsConnectedSum M.orientation N.orientation P.orientation) :
    EqUpToPhase (T.closedValue P * T.closedValue sphereThree)
      (T.closedValue M * T.closedValue N) := by
  have hn : ‖T.closedValue P * T.closedValue sphereThree‖ =
      ‖T.closedValue M * T.closedValue N‖ := by
    rw [norm_mul, norm_mul]
    exact FurtherTheory.norm_closedValue_connectedSum (Z := T.closedGluing) h hP
  rcases eq_or_ne (T.closedValue M * T.closedValue N) 0 with h0 | h0
  · rw [h0, norm_zero, norm_eq_zero] at hn
    exact ⟨1, norm_one, by rw [hn, h0, smul_zero]⟩
  · exact ⟨_ / _, by rw [norm_div, hn, div_self (norm_ne_zero_iff.2 h0)],
      (div_mul_cancel₀ _ h0).symm⟩

/-- **Non-example.**  No theory with a space of dimension other than one has vectors of norm one
only, as the vectors of one colour are. -/
theorem finrank_eq_one_of_norm_vec_one (T : UnitaryTQFT3)
    (h : ∀ (M : ClosedOrientedManifold 2) (s : Hom (empty 2) M), ‖T.vec s‖ = 1)
    (M : ClosedOrientedManifold 2) : Module.finrank ℂ (T.H M) = 1 := by
  have hc := norm_doubled_cylinder T M
  rw [norm_double T, h, one_pow] at hc
  exact_mod_cast hc.symm

end

end BordismB.UnitaryTQFT3Sanity
