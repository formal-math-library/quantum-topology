/-
The cospan of a group functor on a two-chart covering, and its layers.
-/
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.Tower
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Quotient.Pi
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Group functors on a two-chart covering

For algebra maps `a₀ : R₀ → R` and `a₁ : R₁ → R`, a group functor `G` and an automorphism `τ` of
`A ↦ G(R ⊗ A)` give the cospan `G(R₀ ⊗ A) → G(R ⊗ A) ← G(R₁ ⊗ A)`. A central extension of `G` by
`𝔾ₐⁿ` on which `τ` multiplies the `i`-th coordinate by `t i` gives an extension of cospans, and
the layer is the sum of the maps `(x, y) ↦ a₀ x - t i * a₁ y`.
-/

noncomputable section

universe u

open CategoryTheory TensorProduct

namespace BunUnipotent

variable {k : Type u} [Field k] {A B : CommAlgCat.{u} k} {R R' : CommAlgCat.{u} k} {n : ℕ}

/-- The functor `A ↦ R ⊗ A` on algebras. -/
abbrev chartFunctor (R : CommAlgCat.{u} k) : CommAlgCat.{u} k ⥤ CommAlgCat.{u} k where
  obj A := CommAlgCat.of k (R ⊗[k] A)
  map f := CommAlgCat.ofHom (Algebra.TensorProduct.map (AlgHom.id k R) f.hom)
  map_id A := CommAlgCat.hom_ext (Algebra.TensorProduct.map_id ..)
  map_comp f g := CommAlgCat.hom_ext <| by
    refine Algebra.TensorProduct.ext' fun r a ↦ ?_
    simp

/-- Restriction from a chart to a smaller one. -/
def chartMap (a : R ⟶ R') : chartFunctor R ⟶ chartFunctor R' where
  app A := CommAlgCat.ofHom (Algebra.TensorProduct.map a.hom (AlgHom.id k A))
  naturality A B f := CommAlgCat.hom_ext <| by
    refine Algebra.TensorProduct.ext' fun r x ↦ ?_
    simp

/-- The coordinates over `R ⊗ A` of an element of `A ⊗ Rⁿ`. -/
def chartCoord (A R : CommAlgCat.{u} k) (n : ℕ) :
    A ⊗[k] (Fin n → R) ≃ₗ[k] (Fin n → R ⊗[k] A) :=
  (TensorProduct.piRight k k A (fun _ : Fin n ↦ (R : Type u))).trans
    (LinearEquiv.piCongrRight fun _ ↦ TensorProduct.comm k A R)

/-- The coordinates of a pure tensor. -/
@[simp] theorem chartCoord_tmul (a : A) (x : Fin n → R) (i : Fin n) :
    chartCoord A R n (a ⊗ₜ x) i = x i ⊗ₜ a := by
  simp [chartCoord]

/-- Coordinates are natural in the algebra. -/
theorem chartCoord_tensorMap (f : A ⟶ B) (x : A ⊗[k] (Fin n → R)) (i : Fin n) :
    chartCoord B R n (tensorMap (Fin n → R) f x) i =
      (chartFunctor R).map f (chartCoord A R n x i) := by
  induction x using TensorProduct.induction_on with
  | zero => simp [chartFunctor]
  | tmul a v => simp [tensorMap, chartFunctor]
  | add x y hx hy => simp [map_add, hx, hy]

/-- The linear map `x ↦ (fun i ↦ t i * a (x i))`. -/
def chartLinear (a : R ⟶ R') (t : Fin n → R') : (Fin n → R) →ₗ[k] (Fin n → R') :=
  LinearMap.pi fun i ↦ LinearMap.mulLeft k (t i) ∘ₗ a.hom.toLinearMap ∘ₗ LinearMap.proj i

/-- The value of `chartLinear`. -/
@[simp] theorem chartLinear_apply (a : R ⟶ R') (t : Fin n → R') (x : Fin n → R) (i : Fin n) :
    chartLinear a t x i = t i * a (x i) := rfl

/-- Coordinates turn `chartLinear` into restriction and multiplication. -/
theorem chartCoord_chartLinear (a : R ⟶ R') (t : Fin n → R') (x : A ⊗[k] (Fin n → R))
    (i : Fin n) : chartCoord A R' n ((chartLinear a t).lTensor A x) i =
      (t i ⊗ₜ[k] (1 : A)) * (chartMap a).app A (chartCoord A R n x i) := by
  induction x using TensorProduct.induction_on with
  | zero => simp [chartMap]
  | tmul b v => simp [chartMap, chartFunctor]
  | add x y hx hy => simp [map_add, mul_add, hx, hy]

/-- The combination with respect to the standard basis of `kⁿ` is injective. -/
theorem combine_single_injective (A : CommAlgCat.{u} k) :
    Function.Injective (fun y : Fin n → A ↦ combine (fun i ↦ (Pi.single i 1 : Fin n → k)) y) := by
  intro y y' h
  funext i
  have h' := congrArg (coord (LinearMap.proj (R := k) (φ := fun _ : Fin n ↦ k) i)) h
  simpa [combine, map_sum, Pi.single_apply, ite_smul] using h'

/-- Every element of `A ⊗ kⁿ` is a combination of the standard basis. -/
theorem combine_single_surjective (A : CommAlgCat.{u} k) :
    Function.Surjective (fun y : Fin n → A ↦ combine (fun i ↦ (Pi.single i 1 : Fin n → k)) y) := by
  intro x
  refine ⟨fun i ↦ coord (LinearMap.proj (R := k) (φ := fun _ : Fin n ↦ k) i) x, ?_⟩
  induction x using TensorProduct.induction_on with
  | zero => simp [combine]
  | tmul a v =>
    simp only [combine, coord_tmul, LinearMap.proj_apply]
    simp only [smul_tmul, ← tmul_sum]
    congr 1
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  | add x y hx hy => simp [combine, map_add, add_tmul, Finset.sum_add_distrib] at *; rw [hx, hy]

namespace VectorExtension

variable {N N' : GroupFunctor k} (e : VectorExtension N N' (Fin n → k))

/-- The inclusion of the kernel in coordinates. -/
def inclCoord (y : Fin n → A) : N.obj A :=
  e.incl A (combine (fun i ↦ (Pi.single i 1 : Fin n → k)) y)

/-- The inclusion in coordinates is natural. -/
theorem map_inclCoord (f : A ⟶ B) (y : Fin n → A) :
    N.map f (e.inclCoord y) = e.inclCoord (fun i ↦ f (y i)) := by
  rw [inclCoord, inclCoord, e.map_incl, tensorMap_combine]

/-- The extension induced on the values over a chart. -/
def chart (R : CommAlgCat.{u} k) :
    VectorExtension (chartFunctor R ⋙ N) (chartFunctor R ⋙ N') (Fin n → R) where
  proj := Functor.whiskerLeft (chartFunctor R) e.proj
  incl A x := e.inclCoord (chartCoord A R n x)
  incl_add A x y := by
    rw [map_add]
    change e.incl _ _ = e.incl _ _ * e.incl _ _
    rw [← e.incl_add]
    simp [combine, add_tmul, Finset.sum_add_distrib]
  incl_injective A := (e.incl_injective _).comp
    ((combine_single_injective _).comp (chartCoord A R n).injective)
  map_incl {A B} f x := by
    change N.map _ (e.inclCoord _) = _
    rw [e.map_inclCoord]
    congr 1
    funext i
    exact (chartCoord_tensorMap f x i).symm
  proj_surjective A := e.proj_surjective _
  proj_eq_one_iff A g := by
    refine (e.proj_eq_one_iff _ g).trans ⟨?_, fun ⟨x, hx⟩ ↦ ⟨_, hx⟩⟩
    rintro ⟨z, rfl⟩
    obtain ⟨y, rfl⟩ := combine_single_surjective _ z
    obtain ⟨x, rfl⟩ := (chartCoord A R n).surjective y
    exact ⟨x, rfl⟩
  commute A x g := e.commute _ _ g

end VectorExtension

variable {R₀ R₁ : CommAlgCat.{u} k}

/-- The cospan `G(R₀ ⊗ A) → G(R ⊗ A) ← G(R₁ ⊗ A)`, twisted on the right. -/
def chartCospan (G : GroupFunctor k) (a₀ : R₀ ⟶ R) (a₁ : R₁ ⟶ R)
    (τ : chartFunctor R ⋙ G ⟶ chartFunctor R ⋙ G) : Cospan k where
  L := chartFunctor R₀ ⋙ G
  R := chartFunctor R₁ ⋙ G
  M := chartFunctor R ⋙ G
  left := Functor.whiskerRight (chartMap a₀) G
  right := Functor.whiskerRight (chartMap a₁) G ≫ τ

/-- An extension by `𝔾ₐⁿ` scaled by `t` under the twist gives an extension of chart cospans. -/
def chartExtension {N N' : GroupFunctor k} (e : VectorExtension N N' (Fin n → k)) (a₀ : R₀ ⟶ R)
    (a₁ : R₁ ⟶ R) (τ : chartFunctor R ⋙ N ⟶ chartFunctor R ⋙ N)
    (τ' : chartFunctor R ⋙ N' ⟶ chartFunctor R ⋙ N')
    (hτ : ∀ A g, e.proj.app _ (τ.app A g) = τ'.app A (e.proj.app _ g)) (t : Fin n → R)
    (ht : ∀ (A : CommAlgCat.{u} k) (y : Fin n → R ⊗[k] A), τ.app A (e.inclCoord (A := (chartFunctor R).obj A) y) =
      e.inclCoord (A := (chartFunctor R).obj A) fun i ↦ (t i ⊗ₜ[k] (1 : A)) * y i) :
    (chartCospan N a₀ a₁ τ).Extension (chartCospan N' a₀ a₁ τ')
      (Fin n → R₀) (Fin n → R₁) (Fin n → R) where
  extL := e.chart R₀
  extR := e.chart R₁
  extM := e.chart R
  leftLinear := chartLinear a₀ (fun _ ↦ 1)
  rightLinear := chartLinear a₁ t
  left_proj A x := app_map e.proj _ x
  right_proj A x := by
    refine (hτ A _).trans ?_
    exact congrArg (τ'.app A) (app_map e.proj _ x)
  left_incl A x := by
    change N.map _ (e.inclCoord _) = e.inclCoord _
    rw [e.map_inclCoord]
    congr 1
    funext i
    rw [chartCoord_chartLinear]
    simp [chartFunctor, ← Algebra.TensorProduct.one_def]
  right_incl A x := by
    change τ.app A (N.map _ (e.inclCoord _)) = e.inclCoord _
    rw [e.map_inclCoord, ht]
    congr 1
    funext i
    rw [chartCoord_chartLinear]

/-- The difference map of a single line: `(x, y) ↦ a₀ x - t * a₁ y`. -/
def lineDifference (a₀ : R₀ ⟶ R) (a₁ : R₁ ⟶ R) (t : R) : (R₀ × R₁) →ₗ[k] R :=
  a₀.hom.toLinearMap.coprod (-(LinearMap.mulLeft k t ∘ₗ a₁.hom.toLinearMap))

/-- Finite-dimensional kernels and cokernels of the lines give those of the layer, with the sums
of the dimensions. -/
theorem finrank_layer (a₀ : R₀ ⟶ R) (a₁ : R₁ ⟶ R) (t : Fin n → R)
    [∀ i, FiniteDimensional k (LinearMap.ker (lineDifference a₀ a₁ (t i)))]
    [∀ i, FiniteDimensional k (R ⧸ LinearMap.range (lineDifference a₀ a₁ (t i)))] :
    let D : ((Fin n → R₀) × (Fin n → R₁)) →ₗ[k] (Fin n → R) :=
      (chartLinear a₀ (fun _ ↦ 1)).coprod (-chartLinear a₁ t)
    ∃ (_ : FiniteDimensional k (LinearMap.ker D))
      (_ : FiniteDimensional k ((Fin n → R) ⧸ LinearMap.range D)),
      Module.finrank k (LinearMap.ker D) =
        ∑ i, Module.finrank k (LinearMap.ker (lineDifference a₀ a₁ (t i))) ∧
      Module.finrank k ((Fin n → R) ⧸ LinearMap.range D) =
        ∑ i, Module.finrank k (R ⧸ LinearMap.range (lineDifference a₀ a₁ (t i))) := by
  intro D
  have hD (x : Fin n → R₀) (y : Fin n → R₁) (i : Fin n) :
      D (x, y) i = lineDifference a₀ a₁ (t i) (x i, y i) := by
    simp [D, lineDifference]
  let eK : LinearMap.ker D ≃ₗ[k] ∀ i, LinearMap.ker (lineDifference a₀ a₁ (t i)) :=
    { toFun := fun p i ↦ ⟨(p.1.1 i, p.1.2 i), by
        rw [LinearMap.mem_ker, ← hD]; exact congrFun (LinearMap.mem_ker.mp p.2) i⟩
      invFun := fun q ↦ ⟨(fun i ↦ (q i).1.1, fun i ↦ (q i).1.2), LinearMap.mem_ker.mpr <| by
        funext i; rw [hD]; exact LinearMap.mem_ker.mp (q i).2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hR : LinearMap.range D =
      Submodule.pi Set.univ fun i ↦ LinearMap.range (lineDifference a₀ a₁ (t i)) := by
    ext v
    simp only [Submodule.mem_pi, Set.mem_univ, true_implies, LinearMap.mem_range]
    constructor
    · rintro ⟨⟨x, y⟩, rfl⟩ i
      exact ⟨_, (hD x y i).symm⟩
    · intro h
      choose p hp using h
      exact ⟨(fun i ↦ (p i).1, fun i ↦ (p i).2), funext fun i ↦ by rw [hD]; exact hp i⟩
  let eQ : ((Fin n → R) ⧸ LinearMap.range D) ≃ₗ[k]
      ∀ i, R ⧸ LinearMap.range (lineDifference a₀ a₁ (t i)) :=
    (Submodule.quotEquivOfEq _ _ hR).trans (Submodule.quotientPi _)
  refine ⟨Module.Finite.equiv eK.symm, Module.Finite.equiv eQ.symm, ?_, ?_⟩
  · rw [eK.finrank_eq, Module.finrank_pi_fintype]
  · rw [eQ.finrank_eq, Module.finrank_pi_fintype]

/-- Presentations climb one layer of the unipotent group on a two-chart covering. -/
theorem presented_chartCospan {N N' : GroupFunctor k} (e : VectorExtension N N' (Fin n → k))
    (a₀ : R₀ ⟶ R) (a₁ : R₁ ⟶ R) (τ : chartFunctor R ⋙ N ⟶ chartFunctor R ⋙ N)
    (τ' : chartFunctor R ⋙ N' ⟶ chartFunctor R ⋙ N')
    (hτ : ∀ A g, e.proj.app _ (τ.app A g) = τ'.app A (e.proj.app _ g)) (t : Fin n → R)
    (ht : ∀ (A : CommAlgCat.{u} k) (y : Fin n → R ⊗[k] A), τ.app A (e.inclCoord (A := (chartFunctor R).obj A) y) =
      e.inclCoord (A := (chartFunctor R).obj A) fun i ↦ (t i ⊗ₜ[k] (1 : A)) * y i)
    [∀ i, FiniteDimensional k (LinearMap.ker (lineDifference a₀ a₁ (t i)))]
    [∀ i, FiniteDimensional k (R ⧸ LinearMap.range (lineDifference a₀ a₁ (t i)))] {δ : ℤ}
    (H : (chartCospan N' a₀ a₁ τ').Presented δ) :
    (chartCospan N a₀ a₁ τ).Presented (δ + ∑ i,
      ((Module.finrank k (R ⧸ LinearMap.range (lineDifference a₀ a₁ (t i))) : ℤ) -
        Module.finrank k (LinearMap.ker (lineDifference a₀ a₁ (t i))))) := by
  obtain ⟨hk, hq, ek, eq⟩ := finrank_layer a₀ a₁ t
  let E := chartExtension e a₀ a₁ τ τ' hτ t ht
  have : FiniteDimensional k (LinearMap.ker E.difference) := hk
  have : FiniteDimensional k ((Fin n → R) ⧸ LinearMap.range E.difference) := hq
  convert E.presented H using 1
  change _ = δ + ((Module.finrank k ((Fin n → R) ⧸ LinearMap.range
    ((chartLinear a₀ (fun _ ↦ 1)).coprod (-chartLinear a₁ t))) : ℤ) -
      Module.finrank k (LinearMap.ker ((chartLinear a₀ (fun _ ↦ 1)).coprod (-chartLinear a₁ t))))
  rw [ek, eq]
  push_cast
  rw [Finset.sum_sub_distrib]

end BunUnipotent
