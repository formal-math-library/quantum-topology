/-
The Euclidean spaces of the colouring theory, and this theory as a unitary topological quantum
field theory in two dimensions.
-/
import Canon.Bordism.UnitarySurfaceTheory
import Canon.Lemmas.Bordism.ColouringBend
import Canon.Lemmas.Bordism.ColouringConst
import Canon.Lemmas.Bordism.MonoidalApply
import Canon.Lemmas.Bordism.TwoDim
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The colouring theory as a unitary theory in two dimensions

For `n` colours, the space of a closed oriented one-manifold `Σ` is the Euclidean space on the
colourings of `Σ`, the locally constant maps from `Σ` to the colours, and the partition function
of a surface `S` with boundary `Σ` counts the colourings of `S` with a given restriction to `Σ`.
This is a unitary topological quantum field theory in the sense of Durhuus and Jonsson
(`BordismB.UnitarySurfaceTheory`): the space of the circle has dimension `n`, with an orthonormal
basis indexed by the colours, and the partition function of the disc is the sum of the basis.

The vectors, the forms, the conjugations and their laws (namespace `BordismB.ColouringSurface`)
are those of manifolds of any dimension.

## Main definitions

* `BordismB.UnitarySurfaceTheory.colouring n`: the colouring theory with `n` colours.
* `BordismB.UnitarySurfaceTheory.colouringBasis n`: the orthonormal basis of the space of the
  circle indexed by the colours.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

open scoped TensorProduct ComplexConjugate

noncomputable section

namespace BordismB

open ClosedOrientedManifold Colouring

namespace ColouringSurface

/-- The colourings of a closed oriented manifold with `n` colours form a finite type. -/
instance fintypeLocallyConstant {n m : ℕ} (M : ClosedOrientedManifold m) :
    Fintype (LocallyConstant M.carrier (Fin n)) :=
  Fintype.ofFinite _

section Glue

variable {n m : ℕ}

/-! ### Gluing -/

/-- The morphism that glues along `M₃`, on tensors: the colouring theory contracts the two
factors of `M₃` and of `M̄₃` by summing the products of the values. -/
theorem map_glue_μ_apply {M₁ M₂ M₃ : ClosedOrientedManifold m}
    (a : (colouringTQFT ℂ (Fin n) m).obj M₁) (c : (colouringTQFT ℂ (Fin n) m).obj M₃)
    (b : (colouringTQFT ℂ (Fin n) m).obj M₂) (d : (colouringTQFT ℂ (Fin n) m).obj M₃.reverse) :
    ((colouringTQFT ℂ (Fin n) m).map ((α_ M₁ M₃ (M₂ ⊗ M₃.reverse)).hom ≫
        M₁ ◁ ((β_ M₃ (M₂ ⊗ M₃.reverse)).hom ≫ (α_ M₂ M₃.reverse M₃).hom ≫
          M₂ ◁ (Hom.mk (cylinder M₃).bendOut :
            M₃.reverse ⊗ M₃ ⟶ 𝟙_ (ClosedOrientedManifold m)) ≫ (ρ_ M₂).hom))).hom
      ((μ (colouringTQFT ℂ (Fin n) m).toFunctor (M₁ ⊗ M₃) (M₂ ⊗ M₃.reverse)).hom
        ((μ (colouringTQFT ℂ (Fin n) m).toFunctor M₁ M₃).hom (a ⊗ₜ[ℂ] c) ⊗ₜ[ℂ]
          (μ (colouringTQFT ℂ (Fin n) m).toFunctor M₂ M₃.reverse).hom (b ⊗ₜ[ℂ] d))) =
      (∑ c₃ : LocallyConstant M₃.carrier (Fin n), c c₃ * d c₃) •
        (μ (colouringTQFT ℂ (Fin n) m).toFunctor M₁ M₂).hom (a ⊗ₜ[ℂ] b) := by
  have hb : ((colouringTQFT ℂ (Fin n) m).map (Hom.mk (cylinder M₃).bendOut :
        M₃.reverse ⊗ M₃ ⟶ 𝟙_ (ClosedOrientedManifold m))).hom
      ((μ (colouringTQFT ℂ (Fin n) m).toFunctor M₃.reverse M₃).hom (d ⊗ₜ[ℂ] c)) =
      (ε (colouringTQFT ℂ (Fin n) m).toFunctor).hom
        (∑ c₃ : LocallyConstant M₃.carrier (Fin n), c c₃ * d c₃) := by
    funext ψ
    exact (colourMap_bendOut_cylinder_tensorMap M₃ d c ψ).trans
      (Finset.sum_congr rfl fun _ _ => mul_comm _ _)
  simp only [Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [TQFT.map_associator_μ_apply, TQFT.map_whiskerLeft_μ_apply]
  simp only [Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [TQFT.map_braiding_μ_apply, TQFT.map_associator_μ_apply, TQFT.map_whiskerLeft_μ_apply, hb,
    TQFT.map_rightUnitor_μ_apply, TensorProduct.tmul_smul, map_smul]

end Glue

open scoped Manifold ContDiff

/-- The sum of the products of the coordinates, a bilinear form on a Euclidean space. -/
def dotForm (ι : Type*) [Fintype ι] : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ (fun x y => ∑ i, x i * y i)
    (fun x x' y => by simp only [PiLp.add_apply, add_mul, Finset.sum_add_distrib])
    (fun r x y => by simp only [PiLp.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum])
    (fun x y y' => by simp only [PiLp.add_apply, mul_add, Finset.sum_add_distrib])
    (fun r x y => by
      simp only [PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ => by ring)

/-- The form is the sum of the products of the coordinates. -/
theorem dotForm_apply {ι : Type*} [Fintype ι] (x y : EuclideanSpace ℂ ι) :
    dotForm ι x y = ∑ i, x i * y i :=
  rfl

/-- The form is non-degenerate in its first argument. -/
theorem dotForm_left_injective {ι : Type*} [Fintype ι] (x : EuclideanSpace ℂ ι)
    (h : ∀ y, dotForm ι x y = 0) : x = 0 := by
  classical
  ext c
  have hc := h (EuclideanSpace.single c (1 : ℂ))
  rw [dotForm_apply, Finset.sum_eq_single c] at hc
  · simpa using hc
  · intro b _ hb
    simp [hb]
  · intro hc'
    exact absurd (Finset.mem_univ c) hc'

/-- The form is symmetric. -/
theorem dotForm_comm {ι : Type*} [Fintype ι] (x y : EuclideanSpace ℂ ι) :
    dotForm ι x y = dotForm ι y x :=
  Finset.sum_congr rfl fun c _ => mul_comm (x c) (y c)

/-- The form is non-degenerate in its second argument. -/
theorem dotForm_right_injective {ι : Type*} [Fintype ι] (y : EuclideanSpace ℂ ι)
    (h : ∀ x, dotForm ι x y = 0) : y = 0 :=
  dotForm_left_injective y fun x => (dotForm_comm y x).trans (h x)

/-- The form is preserved by a change of the index set. -/
theorem dotForm_piLpCongrLeft {ι ι' : Type*} [Fintype ι] [Fintype ι'] (e : ι ≃ ι')
    (x y : EuclideanSpace ℂ ι) :
    dotForm ι' (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e x)
      (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e y) = dotForm ι x y :=
  Fintype.sum_equiv e.symm _ _ fun _ => rfl

/-- The form of a vector and a conjugated vector is their inner product. -/
theorem dotForm_conj {ι : Type*} [Fintype ι] (x y : EuclideanSpace ℂ ι) :
    dotForm ι x (WithLp.toLp 2 fun c => conj (y c)) = inner ℂ y x := by
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun c _ => by rw [RCLike.inner_apply]

variable {n m : ℕ}

variable {M N : ClosedOrientedManifold m}

/-- The vector of the colouring theory with `n` colours on a class of surfaces with boundary
`M`: its coordinate at a colouring of `M` is the number of colourings of the surface that
restrict to it. -/
def vector (n : ℕ) (s : Hom (empty m) M) : EuclideanSpace ℂ (LocallyConstant M.carrier (Fin n)) :=
  WithLp.toLp 2 (((colouringTQFT ℂ (Fin n) m).map
    (s : 𝟙_ (ClosedOrientedManifold m) ⟶ M)).hom (unitMap ℂ (Fin n) m 1))

/-- The vector of the class of a surface `S` is the image of the scalar `1` under the colouring
map of `S`. -/
theorem vector_mk (S : BordismB (empty m) M) (c : LocallyConstant M.carrier (Fin n)) :
    vector n (Hom.mk S) c = colourMap ℂ (Fin n) S (unitMap ℂ (Fin n) m 1) c :=
  rfl

/-- The isometry of the Euclidean spaces on the colourings given by a diffeomorphism `f`: a
vector `x` goes to the vector with coordinate `x (c ∘ f)` at `c`. -/
def reindex (n : ℕ) (f : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier) :
    EuclideanSpace ℂ (LocallyConstant M.carrier (Fin n)) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (LocallyConstant N.carrier (Fin n)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (LocallyConstant.congrLeft f.toHomeomorph)

/-- The coordinate at `c` of the image of `x` under the isometry of `f` is `x (c ∘ f)`. -/
theorem reindex_apply (f : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier)
    (x : EuclideanSpace ℂ (LocallyConstant M.carrier (Fin n)))
    (c : LocallyConstant N.carrier (Fin n)) :
    reindex n f x c = x (c.comap ⟨f, f.continuous⟩) :=
  rfl

/-- The colouring of the empty manifold. -/
def emptyColouring (m : ℕ) (κ : Type*) : LocallyConstant (empty m).carrier κ :=
  (exists_forall_eq_empty m κ).choose

/-- The empty manifold has no other colouring. -/
theorem eq_emptyColouring {m : ℕ} {κ : Type*} (c : LocallyConstant (empty m).carrier κ) :
    c = emptyColouring m κ :=
  (exists_forall_eq_empty m κ).choose_spec c

/-- The Euclidean space on the one colouring of the empty manifold is the complex line. -/
def unitIso (n : ℕ) : EuclideanSpace ℂ (LocallyConstant (empty m).carrier (Fin n)) ≃ₗᵢ[ℂ] ℂ where
  toFun x := x (emptyColouring m (Fin n))
  invFun r := WithLp.toLp 2 fun _ => r
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := by
    ext c
    rw [eq_emptyColouring c]
  right_inv _ := rfl
  norm_map' x := by
    change ‖x (emptyColouring m (Fin n))‖ = ‖x‖
    rw [EuclideanSpace.norm_eq, Finset.sum_eq_single (emptyColouring m (Fin n))
      (fun c _ hc => absurd (eq_emptyColouring c) hc)
      (fun h => absurd (Finset.mem_univ _) h), Real.sqrt_sq (norm_nonneg _)]

/-- The form of the colouring theory: the sum over the colourings of the products of the
coordinates. -/
def form (n : ℕ) (M : ClosedOrientedManifold m) :
    EuclideanSpace ℂ (LocallyConstant M.carrier (Fin n)) →ₗ[ℂ]
      EuclideanSpace ℂ (LocallyConstant M.reverse.carrier (Fin n)) →ₗ[ℂ] ℂ :=
  dotForm (LocallyConstant M.carrier (Fin n))

/-- The form of the colouring theory is the sum of the products of the coordinates. -/
theorem form_apply (M : ClosedOrientedManifold m)
    (x : EuclideanSpace ℂ (LocallyConstant M.carrier (Fin n)))
    (y : EuclideanSpace ℂ (LocallyConstant M.reverse.carrier (Fin n))) :
    form n M x y = ∑ c : LocallyConstant M.carrier (Fin n), x c * y c :=
  rfl

/-- The conjugation of the colouring theory: the complex conjugate of every coordinate. -/
def conjVector (n : ℕ) (M : ClosedOrientedManifold m)
    (x : EuclideanSpace ℂ (LocallyConstant M.carrier (Fin n))) :
    EuclideanSpace ℂ (LocallyConstant M.reverse.carrier (Fin n)) :=
  WithLp.toLp 2 fun c => conj (x c)

/-- The Euclidean space on the colourings of a disjoint union is the tensor product of the
Euclidean spaces on the colourings of the parts: `x ⊗ y` has coordinate `x (c|M) * y (c|N)` at
the colouring `c`. -/
def tensorEquiv (n : ℕ) (M N : ClosedOrientedManifold m) :
    EuclideanSpace ℂ (LocallyConstant M.carrier (Fin n)) ⊗[ℂ]
        EuclideanSpace ℂ (LocallyConstant N.carrier (Fin n)) ≃ₗ[ℂ]
      EuclideanSpace ℂ (LocallyConstant (M.sum N).carrier (Fin n)) :=
  (TensorProduct.congr (WithLp.linearEquiv 2 ℂ _) (WithLp.linearEquiv 2 ℂ _)).trans
    ((LinearEquiv.ofBijective (tensorMap ℂ (Fin n) M N) tensorMap_bijective).trans
      (WithLp.linearEquiv 2 ℂ _).symm)

/-- The coordinate of `x ⊗ y` at a colouring `c` of `M ⊔ N` is `x (c|M) * y (c|N)`. -/
theorem tensorEquiv_tmul (M N : ClosedOrientedManifold m)
    (x : EuclideanSpace ℂ (LocallyConstant M.carrier (Fin n)))
    (y : EuclideanSpace ℂ (LocallyConstant N.carrier (Fin n)))
    (c : LocallyConstant (M.sum N).carrier (Fin n)) :
    tensorEquiv n M N (x ⊗ₜ[ℂ] y) c =
      x (sumEquiv (Fin n) M N c).1 * y (sumEquiv (Fin n) M N c).2 :=
  rfl

/-! ### The laws of the form, the conjugation and the reindexing -/

/-- The isometry of a composite of diffeomorphisms is the composite of their isometries. -/
theorem reindex_trans {P : ClosedOrientedManifold m} (f : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier)
    (g : N.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ P.carrier)
    (x : EuclideanSpace ℂ (LocallyConstant M.carrier (Fin n))) :
    reindex n (f.trans g) x = reindex n g (reindex n f x) :=
  rfl

/-- The form of the colouring theory is non-degenerate in its first argument. -/
theorem form_left_injective (M : ClosedOrientedManifold m)
    (x : EuclideanSpace ℂ (LocallyConstant M.carrier (Fin n)))
    (h : ∀ y, form n M x y = 0) : x = 0 :=
  dotForm_left_injective x h

/-- The form of the colouring theory is non-degenerate in its second argument. -/
theorem form_right_injective (M : ClosedOrientedManifold m)
    (y : EuclideanSpace ℂ (LocallyConstant M.reverse.carrier (Fin n)))
    (h : ∀ x, form n M x y = 0) : y = 0 :=
  dotForm_right_injective (ι := LocallyConstant M.carrier (Fin n)) y h

/-- The form of the colouring theory is symmetric: the form of `M` at `(x, y)` is the form of `M̄`
at `(y, x)`. -/
theorem form_symm (M : ClosedOrientedManifold m)
    (x : EuclideanSpace ℂ (LocallyConstant M.carrier (Fin n)))
    (y : EuclideanSpace ℂ (LocallyConstant M.reverse.carrier (Fin n))) :
    form n M x y = form n M.reverse y
      (reindex n (M := M) (N := M.reverse.reverse) (Diffeomorph.refl (𝓡 m) M.carrier ∞) x) :=
  dotForm_comm (ι := LocallyConstant M.carrier (Fin n)) x y

/-- The form of the colouring theory is preserved by the isometries of diffeomorphisms. -/
theorem form_reindex (f : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier)
    (x : EuclideanSpace ℂ (LocallyConstant M.carrier (Fin n)))
    (y : EuclideanSpace ℂ (LocallyConstant M.reverse.carrier (Fin n))) :
    form n N (reindex n f x) (reindex n (M := M.reverse) (N := N.reverse) f y) = form n M x y :=
  dotForm_piLpCongrLeft (ι := LocallyConstant M.carrier (Fin n))
    (LocallyConstant.congrLeft f.toHomeomorph) x y

/-- The form of `x` with the conjugate of `y` is the inner product of `y` and `x`. -/
theorem form_conjVector (M : ClosedOrientedManifold m)
    (x y : EuclideanSpace ℂ (LocallyConstant M.carrier (Fin n))) :
    form n M x (conjVector n M y) = inner ℂ y x :=
  dotForm_conj x y

/-- Conjugating twice gives the vector back. -/
theorem conjVector_conjVector (M : ClosedOrientedManifold m)
    (x : EuclideanSpace ℂ (LocallyConstant M.carrier (Fin n))) :
    conjVector n M.reverse (conjVector n M x) =
      reindex n (M := M) (N := M.reverse.reverse) (Diffeomorph.refl (𝓡 m) M.carrier ∞) x := by
  ext c
  exact Complex.conj_conj (x c)

/-! ### The laws of the tensor product -/

/-- The inner product of two tensors is the product of the inner products of their factors. -/
theorem inner_tensorEquiv (M N : ClosedOrientedManifold m)
    (x x' : EuclideanSpace ℂ (LocallyConstant M.carrier (Fin n)))
    (y y' : EuclideanSpace ℂ (LocallyConstant N.carrier (Fin n))) :
    inner ℂ (tensorEquiv n M N (x ⊗ₜ[ℂ] y)) (tensorEquiv n M N (x' ⊗ₜ[ℂ] y')) =
      inner ℂ x x' * inner ℂ y y' := by
  rw [PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply, Finset.sum_mul_sum,
    ← Finset.sum_product', Finset.univ_product_univ]
  refine Fintype.sum_equiv (sumEquiv (Fin n) M N) _ _ fun C => ?_
  rw [tensorEquiv_tmul, tensorEquiv_tmul, RCLike.inner_apply, RCLike.inner_apply,
    RCLike.inner_apply, map_mul]
  ring

/-- The form of a disjoint union, on tensors, is the product of the forms of the parts. -/
theorem form_tensorEquiv (M N : ClosedOrientedManifold m)
    (x : EuclideanSpace ℂ (LocallyConstant M.carrier (Fin n)))
    (y : EuclideanSpace ℂ (LocallyConstant N.carrier (Fin n)))
    (x' : EuclideanSpace ℂ (LocallyConstant M.reverse.carrier (Fin n)))
    (y' : EuclideanSpace ℂ (LocallyConstant N.reverse.carrier (Fin n))) :
    form n (M.sum N) (tensorEquiv n M N (x ⊗ₜ[ℂ] y))
      (reindex n (M := M.reverse.sum N.reverse) (N := (M.sum N).reverse)
        (Diffeomorph.refl (𝓡 m) (M.carrier ⊕ N.carrier) ∞)
        (tensorEquiv n M.reverse N.reverse (x' ⊗ₜ[ℂ] y'))) = form n M x x' * form n N y y' := by
  have h : (form n M x x' * form n N y y' : ℂ) =
      ∑ p : LocallyConstant M.carrier (Fin n) × LocallyConstant N.carrier (Fin n),
        x p.1 * x' p.1 * (y p.2 * y' p.2) := by
    rw [form_apply, form_apply, Finset.sum_mul_sum, ← Finset.sum_product',
      Finset.univ_product_univ]
  rw [h]
  refine Fintype.sum_equiv (sumEquiv (Fin n) M N) _ _ fun C => ?_
  exact mul_mul_mul_comm _ _ _ _

/-- The isometry of a disjoint union of diffeomorphisms is the tensor product of their
isometries. -/
theorem reindex_sumCongr {M' N' : ClosedOrientedManifold m}
    (f : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier) (g : M'.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N'.carrier)
    (x : EuclideanSpace ℂ (LocallyConstant M.carrier (Fin n)))
    (y : EuclideanSpace ℂ (LocallyConstant M'.carrier (Fin n))) :
    reindex n (sumCongr f g) (tensorEquiv n M M' (x ⊗ₜ[ℂ] y)) =
      tensorEquiv n N N' (reindex n f x ⊗ₜ[ℂ] reindex n g y) :=
  rfl

/-- The isometry of the exchange of two summands exchanges the factors of a tensor. -/
theorem reindex_sumComm (M N : ClosedOrientedManifold m)
    (x : EuclideanSpace ℂ (LocallyConstant M.carrier (Fin n)))
    (y : EuclideanSpace ℂ (LocallyConstant N.carrier (Fin n))) :
    reindex n (sumComm M N) (tensorEquiv n M N (x ⊗ₜ[ℂ] y)) = tensorEquiv n N M (y ⊗ₜ[ℂ] x) := by
  ext C
  exact mul_comm _ _

/-- The isometry of the associativity diffeomorphism regroups a threefold tensor. -/
theorem reindex_sumAssoc (M N P : ClosedOrientedManifold m)
    (x : EuclideanSpace ℂ (LocallyConstant M.carrier (Fin n)))
    (y : EuclideanSpace ℂ (LocallyConstant N.carrier (Fin n)))
    (z : EuclideanSpace ℂ (LocallyConstant P.carrier (Fin n))) :
    reindex n (sumAssoc M N P)
        (tensorEquiv n (M.sum N) P (tensorEquiv n M N (x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] z)) =
      tensorEquiv n M (N.sum P) (x ⊗ₜ[ℂ] tensorEquiv n N P (y ⊗ₜ[ℂ] z)) := by
  ext C
  exact mul_assoc _ _ _

/-- The isometry of the diffeomorphism `M ⊔ ∅ ≃ M` multiplies a vector of `M` by the number of
the empty manifold. -/
theorem reindex_sumEmpty (M : ClosedOrientedManifold m)
    (x : EuclideanSpace ℂ (LocallyConstant M.carrier (Fin n)))
    (c : EuclideanSpace ℂ (LocallyConstant (empty m).carrier (Fin n))) :
    reindex n (sumEmpty M) (tensorEquiv n M (empty m) (x ⊗ₜ[ℂ] c)) = unitIso n c • x := by
  ext C
  exact (mul_comm _ _).trans (congrArg (· * x C) (congrArg c (eq_emptyColouring _)))

/-! ### The laws of the partition function -/

/-- The number of colourings of a surface with a given restriction to the boundary is real. -/
theorem conj_colourMap_unitMap (S : BordismB (empty m) M)
    (c : LocallyConstant M.carrier (Fin n)) :
    conj (colourMap ℂ (Fin n) S (unitMap ℂ (Fin n) m 1) c) =
      colourMap ℂ (Fin n) S (unitMap ℂ (Fin n) m 1) c := by
  classical
  let _ := Fintype.ofFinite (LocallyConstant S.carrier (Fin n))
  rw [colourMap, LinearMap.spanMap_apply, map_sum]
  refine Finset.sum_congr rfl fun C _ => ?_
  rw [apply_ite conj, unitMap_apply, map_one, map_zero]

/-- The vector of a class of surfaces with the opposite orientation is the conjugate of the
vector of the class: the number of colourings does not see the orientation, and is real. -/
theorem vector_opposite (s : Hom (empty m) M) :
    vector n s.opposite = conjVector n M (vector n s) := by
  obtain ⟨S, rfl⟩ := Hom.exists_rep s
  ext c
  exact (conj_colourMap_unitMap S c).symm

/-- A diffeomorphism `ψ` of surfaces that restricts to `f` on the boundaries carries the
colourings of one surface to those of the other, so the isometry of `f` carries the vector of
the first surface to that of the second. -/
theorem reindex_vector_mk (f : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier)
    (S₁ : BordismB (empty m) M) (S₂ : BordismB (empty m) N)
    (ψ : S₁.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ S₂.carrier)
    (h : ∀ x : M.carrier, ψ (S₁.outCollar (Manifold.halfLineMk 0, x)) =
      S₂.outCollar (Manifold.halfLineMk 0, f x)) :
    reindex n f (vector n (Hom.mk S₁)) = vector n (Hom.mk S₂) := by
  classical
  ext c
  let I₁ : Fintype (LocallyConstant S₁.carrier (Fin n)) := Fintype.ofFinite _
  let I₂ : Fintype (LocallyConstant S₂.carrier (Fin n)) := Fintype.ofFinite _
  change colourMap ℂ (Fin n) S₁ (unitMap ℂ (Fin n) m 1) (c.comap ⟨f, f.continuous⟩) =
    colourMap ℂ (Fin n) S₂ (unitMap ℂ (Fin n) m 1) c
  rw [colourMap, colourMap, LinearMap.spanMap_apply, LinearMap.spanMap_apply]
  have hψ : ∀ x : M.carrier, ψ.symm (S₂.outCollar (Manifold.halfLineMk 0, f x)) =
      S₁.outCollar (Manifold.halfLineMk 0, x) := fun x => by
    rw [← h x]
    exact ψ.symm_apply_apply _
  refine Fintype.sum_equiv (LocallyConstant.congrLeft ψ.toHomeomorph) _ _ fun C => ?_
  refine if_congr ⟨fun hC => ?_, fun hC => ?_⟩ rfl rfl
  · refine LocallyConstant.ext fun y => ?_
    have h1 := LocallyConstant.congr_fun hC (f.symm y)
    have h2 := congrArg C (hψ (f.symm y))
    rw [f.apply_symm_apply] at h2
    refine h2.trans (h1.trans ?_)
    exact congrArg c (f.apply_symm_apply y)
  · refine LocallyConstant.ext fun x => ?_
    have h1 := LocallyConstant.congr_fun hC (f x)
    exact (congrArg C (hψ x)).symm.trans h1

open Classical in
/-- The basis vector of a colouring `c` of `M`: its coordinate is `1` at `c` and `0` at the other
colourings. -/
def basisVector (n : ℕ) (M : ClosedOrientedManifold m) (c : LocallyConstant M.carrier (Fin n)) :
    EuclideanSpace ℂ (LocallyConstant M.carrier (Fin n)) :=
  WithLp.toLp 2 fun c' => if c' = c then 1 else 0

/-- The coordinate of the basis vector of `c` at `c` is `1`. -/
theorem basisVector_apply_self (M : ClosedOrientedManifold m)
    (c : LocallyConstant M.carrier (Fin n)) : basisVector n M c c = 1 :=
  if_pos rfl

/-- The coordinate of the basis vector of `c` at another colouring is `0`. -/
theorem basisVector_apply_of_ne (M : ClosedOrientedManifold m)
    {c c' : LocallyConstant M.carrier (Fin n)} (h : c' ≠ c) : basisVector n M c c' = 0 :=
  if_neg h

/-- A vector is the combination of the basis vectors with its coordinates. -/
theorem sum_smul_basisVector (M : ClosedOrientedManifold m)
    (x : EuclideanSpace ℂ (LocallyConstant M.carrier (Fin n))) :
    ∑ c : LocallyConstant M.carrier (Fin n), x c • basisVector n M c = x := by
  ext c₀
  rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single c₀]
  · exact (congrArg (x c₀ * ·) (basisVector_apply_self M c₀)).trans (mul_one _)
  · intro b _ hb
    exact (congrArg (x b * ·) (basisVector_apply_of_ne M (Ne.symm hb))).trans (mul_zero _)
  · intro h'
    exact absurd (Finset.mem_univ c₀) h'

/-- The form of a vector `x` with the basis vector of `c` is the coordinate of `x` at `c`. -/
theorem form_basisVector (M : ClosedOrientedManifold m)
    (x : EuclideanSpace ℂ (LocallyConstant M.carrier (Fin n)))
    (c : LocallyConstant M.carrier (Fin n)) : form n M x (basisVector n M.reverse c) = x c := by
  rw [form_apply, Finset.sum_eq_single c]
  · exact (congrArg (x c * ·) (basisVector_apply_self M.reverse c)).trans (mul_one _)
  · intro b _ hb
    exact (congrArg (x b * ·) (basisVector_apply_of_ne M.reverse hb)).trans (mul_zero _)
  · intro h'
    exact absurd (Finset.mem_univ c) h'

/-- The vector of the class of a connected surface with boundary `M` is the sum, over the
colours, of the basis vectors of the constant colourings of `M`: a connected surface has only
constant colourings. -/
theorem vector_mk_of_connectedSpace (S : BordismB (empty m) M) [ConnectedSpace S.carrier] :
    vector n (Hom.mk S) = ∑ a : Fin n, basisVector n M (LocallyConstant.const M.carrier a) := by
  classical
  ext c
  rw [vector_mk, colourMap_eq_spanMap_const, LinearMap.spanMap_apply, WithLp.ofLp_sum,
    Finset.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : LocallyConstant.const M.carrier a = c
  · rw [if_pos h, ← h]
    exact (basisVector_apply_self M _).symm
  · rw [if_neg h]
    exact (basisVector_apply_of_ne M (Ne.symm h)).symm

/-- The vector of the cylinder over `M`, with boundary `M ⊔ M̄`, is the sum over the colourings
`c` of `M` of `e_c ⊗ e_c`, where `e_c` is the basis vector of `c`. -/
theorem vector_bendIn_cylinder (M : ClosedOrientedManifold m) :
    vector n (Hom.mk (cylinder M).bendIn) = tensorEquiv n M M.reverse
      (∑ c : LocallyConstant M.carrier (Fin n),
        basisVector n M c ⊗ₜ[ℂ] basisVector n M.reverse c) := by
  classical
  ext Ψ
  rw [vector_mk, colourMap_bendIn_cylinder_unitMap M (1 : ℂ) Ψ, map_sum, WithLp.ofLp_sum,
    Finset.sum_apply]
  have h : ∀ c : LocallyConstant M.carrier (Fin n),
      (tensorEquiv n M M.reverse (basisVector n M c ⊗ₜ[ℂ] basisVector n M.reverse c)) Ψ =
        if (sumEquiv (Fin n) M M.reverse Ψ).1 = c ∧ (sumEquiv (Fin n) M M.reverse Ψ).2 = c
          then 1 else 0 := fun c => by
    refine (tensorEquiv_tmul _ _ _ _ Ψ).trans ?_
    by_cases h1 : (sumEquiv (Fin n) M M.reverse Ψ).1 = c
    · by_cases h2 : (sumEquiv (Fin n) M M.reverse Ψ).2 = c
      · rw [if_pos ⟨h1, h2⟩, h1]
        exact (congrArg₂ (· * ·) (basisVector_apply_self M c)
          ((congrArg (basisVector n M.reverse c) h2).trans
            (basisVector_apply_self M.reverse c))).trans (mul_one 1)
      · rw [if_neg fun h => h2 h.2, basisVector_apply_of_ne M.reverse h2, mul_zero]
    · rw [if_neg fun h => h1 h.1, basisVector_apply_of_ne M h1, zero_mul]
  rw [Finset.sum_congr rfl fun c _ => h c]
  by_cases hΨ : (sumEquiv (Fin n) M M.reverse Ψ).1 = (sumEquiv (Fin n) M M.reverse Ψ).2
  · rw [if_pos hΨ, Finset.sum_eq_single (sumEquiv (Fin n) M M.reverse Ψ).1]
    · rw [if_pos ⟨rfl, hΨ.symm⟩]
    · intro c _ hc
      rw [if_neg fun h => hc h.1.symm]
    · intro h'
      exact absurd (Finset.mem_univ _) h'
  · rw [if_neg hΨ]
    exact (Finset.sum_eq_zero fun c _ => if_neg fun h => hΨ (h.1.trans h.2.symm)).symm

/-- Contracting the second factor of the vector of the cylinder over `M` with `x`, through the
form, gives `x` back: the cylinder is the identity. -/
theorem lift_form_vector_bendIn (M : ClosedOrientedManifold m)
    (x : EuclideanSpace ℂ (LocallyConstant M.carrier (Fin n))) :
    TensorProduct.lift ((LinearMap.lsmul ℂ
        (EuclideanSpace ℂ (LocallyConstant M.carrier (Fin n)))).flip.compl₂ (form n M x))
      ((tensorEquiv n M M.reverse).symm (vector n (Hom.mk (cylinder M).bendIn))) = x := by
  rw [vector_bendIn_cylinder, LinearEquiv.symm_apply_apply, map_sum]
  refine Eq.trans (Finset.sum_congr rfl fun c _ => ?_) (sum_smul_basisVector M x)
  rw [TensorProduct.lift.tmul]
  exact congrArg (· • basisVector n M c) (form_basisVector M x c)

/-- The contraction of a fourfold tensor product, on pure tensors. -/
theorem tensorContract_tmul_tmul {A B C D : Type*} [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B] [AddCommGroup C] [Module ℂ C] [AddCommGroup D] [Module ℂ D]
    (b : C →ₗ[ℂ] D →ₗ[ℂ] ℂ) (x : A) (z : C) (y : B) (w : D) :
    tensorContract b ((x ⊗ₜ[ℂ] z) ⊗ₜ[ℂ] (y ⊗ₜ[ℂ] w)) = b z w • (x ⊗ₜ[ℂ] y) := by
  simp [tensorContract]

/-- Gluing along `M₃`, on tensors of vectors: the colouring theory contracts with the form. -/
theorem map_glue_tensorEquiv {M₁ M₂ M₃ : ClosedOrientedManifold m}
    (u₁ : EuclideanSpace ℂ (LocallyConstant M₁.carrier (Fin n)) ⊗[ℂ]
      EuclideanSpace ℂ (LocallyConstant M₃.carrier (Fin n)))
    (u₂ : EuclideanSpace ℂ (LocallyConstant M₂.carrier (Fin n)) ⊗[ℂ]
      EuclideanSpace ℂ (LocallyConstant M₃.reverse.carrier (Fin n))) :
    ((colouringTQFT ℂ (Fin n) m).map (CategoryStruct.comp (α_ M₁ M₃ (M₂ ⊗ M₃.reverse)).hom
        (M₁ ◁ (CategoryStruct.comp (β_ M₃ (M₂ ⊗ M₃.reverse)).hom <|
          CategoryStruct.comp (α_ M₂ M₃.reverse M₃).hom <|
          CategoryStruct.comp (M₂ ◁ (Hom.mk (cylinder M₃).bendOut :
            M₃.reverse ⊗ M₃ ⟶ 𝟙_ (ClosedOrientedManifold m))) (ρ_ M₂).hom)))).hom
      ((μ (colouringTQFT ℂ (Fin n) m).toFunctor (M₁ ⊗ M₃) (M₂ ⊗ M₃.reverse)).hom
        (WithLp.ofLp (tensorEquiv n M₁ M₃ u₁) ⊗ₜ[ℂ]
          WithLp.ofLp (tensorEquiv n M₂ M₃.reverse u₂))) =
      WithLp.ofLp (tensorEquiv n M₁ M₂ (tensorContract (form n M₃) (u₁ ⊗ₜ[ℂ] u₂))) := by
  have key : ((colouringTQFT ℂ (Fin n) m).map (CategoryStruct.comp
        (α_ M₁ M₃ (M₂ ⊗ M₃.reverse)).hom
        (M₁ ◁ (CategoryStruct.comp (β_ M₃ (M₂ ⊗ M₃.reverse)).hom <|
          CategoryStruct.comp (α_ M₂ M₃.reverse M₃).hom <|
          CategoryStruct.comp (M₂ ◁ (Hom.mk (cylinder M₃).bendOut :
            M₃.reverse ⊗ M₃ ⟶ 𝟙_ (ClosedOrientedManifold m))) (ρ_ M₂).hom)))).hom ∘ₗ
      (μ (colouringTQFT ℂ (Fin n) m).toFunctor (M₁ ⊗ M₃) (M₂ ⊗ M₃.reverse)).hom ∘ₗ
        TensorProduct.map
          ((WithLp.linearEquiv 2 ℂ _).toLinearMap ∘ₗ (tensorEquiv n M₁ M₃).toLinearMap)
          ((WithLp.linearEquiv 2 ℂ _).toLinearMap ∘ₗ
            (tensorEquiv n M₂ M₃.reverse).toLinearMap) =
      (WithLp.linearEquiv 2 ℂ _).toLinearMap ∘ₗ (tensorEquiv n M₁ M₂).toLinearMap ∘ₗ
        tensorContract (form n M₃) := by
    refine TensorProduct.ext_fourfold' fun a c b d => ?_
    refine (map_glue_μ_apply (WithLp.ofLp a) (WithLp.ofLp c) (WithLp.ofLp b)
      (WithLp.ofLp d)).trans ?_
    refine Eq.symm ?_
    change WithLp.ofLp (tensorEquiv n M₁ M₂
      (tensorContract (form n M₃) ((a ⊗ₜ[ℂ] c) ⊗ₜ[ℂ] (b ⊗ₜ[ℂ] d)))) = _
    rw [tensorContract_tmul_tmul, map_smul]
    rfl
  exact LinearMap.congr_fun key (u₁ ⊗ₜ[ℂ] u₂)

/-- The vector of a gluing of two classes of surfaces along `M₃` is the contraction of the tensor
of their vectors with the form of `M₃`. -/
theorem vector_glueAlong {M₁ M₂ M₃ : ClosedOrientedManifold m}
    (s₁ : Hom (empty m) (M₁.sum M₃)) (s₂ : Hom (empty m) (M₂.sum M₃.reverse)) :
    vector n (s₁.glueAlong s₂) = tensorEquiv n M₁ M₂ (tensorContract (form n M₃)
      ((tensorEquiv n M₁ M₃).symm (vector n s₁) ⊗ₜ[ℂ]
        (tensorEquiv n M₂ M₃.reverse).symm (vector n s₂))) := by
  have h := map_glue_tensorEquiv ((tensorEquiv n M₁ M₃).symm (vector n s₁))
    ((tensorEquiv n M₂ M₃.reverse).symm (vector n s₂))
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at h
  refine (WithLp.ofLp_injective 2) (Eq.trans ?_ h)
  change ((colouringTQFT ℂ (Fin n) m).map (Hom.glueAlong s₁ s₂)).hom
    ((ε (colouringTQFT ℂ (Fin n) m).toFunctor).hom (1 : ℂ)) = _
  unfold Hom.glueAlong
  rw [Functor.map_comp, Functor.map_comp, ModuleCat.hom_comp, ModuleCat.hom_comp,
    LinearMap.comp_apply, LinearMap.comp_apply, TQFT.map_leftUnitor_inv_ε_apply,
    TQFT.map_tensorHom_μ_apply]
  rfl

end ColouringSurface

namespace UnitarySurfaceTheory

open ColouringSurface

/-- The colouring theory with `n` colours, a unitary topological quantum field theory in two
dimensions: the space of `Σ` is the Euclidean space on the colourings of `Σ`, the partition
function of a surface counts its colourings with a given restriction to the boundary, a
diffeomorphism acts by carrying colourings over, the form is the sum of the products of the
coordinates, and `*` is the complex conjugation of the coordinates. -/
def colouring (n : ℕ) : UnitarySurfaceTheory where
  H M := EuclideanSpace ℂ (LocallyConstant M.carrier (Fin n))
  unit := unitIso n
  Z s := vector n s
  U f _ := reindex n f
  pairing M := form n M
  star M := conjVector n M
  tensor M N := tensorEquiv n M N
  U_trans f _ g _ x := reindex_trans f g x
  U_Z f _ S₁ S₂ ψ _ h := reindex_vector_mk f S₁ S₂ ψ h
  pairing_left_injective M x h := form_left_injective M x h
  pairing_right_injective M y h := form_right_injective M y h
  pairing_symm M x y := form_symm M x y
  pairing_U f _ x y := form_reindex f x y
  pairing_star M x y := form_conjVector M x y
  star_star M x := conjVector_conjVector M x
  Z_opposite s := vector_opposite s
  inner_tensor M N x x' y y' := inner_tensorEquiv M N x x' y y'
  pairing_tensor M N x y x' y' := form_tensorEquiv M N x y x' y'
  U_sumCongr f _ g _ x y := reindex_sumCongr f g x y
  U_sumComm M N x y := reindex_sumComm M N x y
  U_sumAssoc M N P x y z := reindex_sumAssoc M N P x y z
  U_sumEmpty M x c := reindex_sumEmpty M x c
  Z_glueAlong s₁ s₂ := vector_glueAlong s₁ s₂
  Z_cylinder M x := lift_form_vector_bendIn M x

/-- The space of the circle in the colouring theory with `n` colours has dimension `n`. -/
theorem finrank_colouring_circle (n : ℕ) : Module.finrank ℂ ((colouring n).H circle) = n := by
  have hc : ConnectedSpace circle.carrier := connectedSpace_circle
  refine (finrank_euclideanSpace (𝕜 := ℂ)
    (ι := LocallyConstant circle.carrier (Fin n))).trans ?_
  rw [← Fintype.card_congr (constEquivOfConnected (Fin n) circle), Fintype.card_fin]

/-- The orthonormal basis of the space of the circle in the colouring theory with `n` colours,
indexed by the colours: the vector of the colour `i` has coordinate `1` at the constant colouring
of colour `i` and `0` at the other colourings. -/
def colouringBasis (n : ℕ) : OrthonormalBasis (Fin n) ℂ ((colouring n).H circle) :=
  haveI : ConnectedSpace circle.carrier := connectedSpace_circle
  (EuclideanSpace.basisFun (LocallyConstant circle.carrier (Fin n)) ℂ).reindex
    (constEquivOfConnected (Fin n) circle).symm

/-- The vector of the colour `i` is the basis vector of the constant colouring of colour `i`. -/
theorem colouringBasis_apply (n : ℕ) (i : Fin n) :
    colouringBasis n i = basisVector n circle (LocallyConstant.const circle.carrier i) := by
  classical
  have hc : ConnectedSpace circle.carrier := connectedSpace_circle
  change ((EuclideanSpace.basisFun (LocallyConstant circle.carrier (Fin n)) ℂ).reindex
    (constEquivOfConnected (Fin n) circle).symm) i = _
  rw [OrthonormalBasis.reindex_apply, EuclideanSpace.basisFun_apply]
  refine WithLp.ofLp_injective 2 (funext fun c => ?_)
  change (Pi.single (M := fun _ : LocallyConstant circle.carrier (Fin n) => ℂ)
    (LocallyConstant.const circle.carrier i) 1) c = if c = _ then 1 else 0
  rw [Pi.single_apply]

/-- In the colouring theory the partition function of the disc is the sum of the basis of the
colours. -/
theorem colouring_Z_disc (n : ℕ) : (colouring n).Z (Hom.mk disc) = ∑ i, colouringBasis n i := by
  have hd : ConnectedSpace disc.carrier := connectedSpace_disc
  exact (vector_mk_of_connectedSpace disc).trans
    (Finset.sum_congr rfl fun i _ => (colouringBasis_apply n i).symm)

/-- In the colouring theory with `n` colours the space of the circle has an orthonormal basis
indexed by the colours, and the partition function of the disc is the sum of the basis. -/
theorem exists_orthonormalBasis_colouring_Z_disc (n : ℕ) :
    ∃ b : OrthonormalBasis (Fin n) ℂ ((colouring n).H circle),
      (colouring n).Z (Hom.mk disc) = ∑ i, b i :=
  ⟨colouringBasis n, colouring_Z_disc n⟩

end UnitarySurfaceTheory

end BordismB
