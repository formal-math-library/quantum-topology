import Canon.AlgebraicTopology.OrthogonalSpace.GlobalModel
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.Compactness.CompactlyGeneratedSpace
import Mathlib.Topology.Instances.Matrix

universe u

open CategoryTheory Limits Matrix

namespace CoordLinearIsometryCat

/-- `φ ⊕ ψ : ℝⁿ ⊕ ℝᵐ → ℝⁿ' ⊕ ℝᵐ'`, the block-diagonal matrix `diag(A, B)` on `ℝⁿ⁺ᵐ`.
See more: Schwede, Global homotopy theory, §1.3, unnumbered, pp. 54–55, prose.
Catalogue: ht-def-bimorphism-bilinear-morphism-of-orthogonal-spaces. -/
def sumMap {n n' m m' : CoordLinearIsometryCat} (A : n ⟶ n') (B : m ⟶ m') :
    (⟨n.dim + m.dim⟩ : CoordLinearIsometryCat) ⟶ ⟨n'.dim + m'.dim⟩ :=
  ⟨(fromBlocks A.1 0 0 B.1).submatrix finSumFinEquiv.symm finSumFinEquiv.symm, by
    simp only [transpose_submatrix, fromBlocks_transpose, transpose_zero, submatrix_mul_equiv,
      fromBlocks_multiply, A.2, Matrix.mul_zero, add_zero, Matrix.zero_mul, B.2, zero_add,
      fromBlocks_one, submatrix_one_equiv]⟩

/-- The summand embedding `i₁ : ℝⁿ → ℝⁿ ⊕ ℝᵐ`, `v ↦ (v, 0)`.
See more: Schwede, Global homotopy theory, §1.3, unnumbered, equation (1.3.1), p. 56.
Catalogue: ht-con-comparison-morphism-from-the-box-product-to-the-cartesian-pr. -/
def inl (n m : CoordLinearIsometryCat) : n ⟶ ⟨n.dim + m.dim⟩ :=
  ⟨(fromRows 1 0).submatrix finSumFinEquiv.symm id, by
    simp only [transpose_submatrix, transpose_fromRows, transpose_one, transpose_zero,
      submatrix_mul_equiv, fromCols_mul_fromRows, mul_one, Matrix.mul_zero, add_zero,
      submatrix_id_id]⟩

/-- The summand embedding `i₂ : ℝᵐ → ℝⁿ ⊕ ℝᵐ`, `w ↦ (0, w)`.
See more: Schwede, Global homotopy theory, §1.3, unnumbered, equation (1.3.1), p. 56.
Catalogue: ht-con-comparison-morphism-from-the-box-product-to-the-cartesian-pr. -/
def inr (n m : CoordLinearIsometryCat) : m ⟶ ⟨n.dim + m.dim⟩ :=
  ⟨(fromRows 0 1).submatrix finSumFinEquiv.symm id, by
    simp only [transpose_submatrix, transpose_fromRows, transpose_zero, transpose_one,
      submatrix_mul_equiv, fromCols_mul_fromRows, Matrix.mul_zero, mul_one, zero_add,
      submatrix_id_id]⟩

/-- The coordinate permutation `ℝⁿ → ℝᵏ`, `v ↦ v ∘ e`, of a bijection `e : Fin k ≃ Fin n`: the
symmetry `ℝⁿ ⊕ ℝᵐ ≅ ℝᵐ ⊕ ℝⁿ` and the associativity of `⊕` are of this form.
See more: Schwede, Global homotopy theory, §1.3, unnumbered, p. 55, prose.
Catalogue: ht-con-symmetric-monoidal-structure-from-day-convolution. -/
def ofEquiv {n k : ℕ} (e : Fin k ≃ Fin n) : (⟨n⟩ : CoordLinearIsometryCat) ⟶ ⟨k⟩ :=
  ⟨(1 : Matrix (Fin n) (Fin n) ℝ).submatrix e id, by
    simp only [transpose_submatrix, transpose_one, submatrix_mul_equiv, mul_one, submatrix_id_id]⟩

/-- The diagonal `V ↦ V ⊕ V`, `φ ↦ φ ⊕ φ`, an endofunctor of `ℒ`.
See more: Schwede, Global homotopy theory, §1.3, unnumbered, within the proof of Theorem 1.3.2, p. 56.
Catalogue: ht-not-double-shift-sh-z-of-an-orthogonal-space. -/
def diagSum : CoordLinearIsometryCat ⥤ CoordLinearIsometryCat where
  obj n := ⟨n.dim + n.dim⟩
  map A := sumMap A A
  map_id n := Subtype.ext (show (fromBlocks (1 : Matrix (Fin n.dim) (Fin n.dim) ℝ) 0 0 1).submatrix
    _ _ = 1 by simp only [fromBlocks_one, submatrix_one_equiv])
  map_comp A B := Subtype.ext <| (congrArg (submatrix · _ _)
    (by simp only [fromBlocks_multiply, Matrix.mul_zero, add_zero, Matrix.zero_mul, zero_add] :
      fromBlocks (B.1 * A.1) 0 0 (B.1 * A.1) =
        fromBlocks B.1 0 0 B.1 * fromBlocks A.1 0 0 A.1)).trans
      (submatrix_mul_equiv _ _ _ _ _).symm

/-- `L_C(ℂᵏ, ℂⁿ)`: the complex Stiefel manifold of `ℂ`-linear isometric embeddings, the
`n × k` complex matrices `A` with `Aᴴ A = 1`, topologised as a subspace of matrices.
See more: Schwede, Global homotopy theory, Construction 1.3.10 (preliminary notation), pp. 61–62.
Catalogue: ht-not-complexification-of-a-real-inner-product-space. -/
def ComplexLinearIsometries (k n : ℕ) : Type := {A : Matrix (Fin n) (Fin k) ℂ // Aᴴ * A = 1}

/-- The subspace topology of `L_C(ℂᵏ, ℂⁿ)`.
See more: Schwede, Global homotopy theory, Construction 1.3.10 (preliminary notation), pp. 61–62.
Catalogue: ht-not-complexification-of-a-real-inner-product-space. -/
instance (k n : ℕ) : TopologicalSpace (ComplexLinearIsometries k n) :=
  inferInstanceAs (TopologicalSpace {A : Matrix (Fin n) (Fin k) ℂ // Aᴴ * A = 1})

/-- The complexification `φ_C = ℂ ⊗ φ : ℂⁿ → ℂᵐ` of `φ : ℝⁿ → ℝᵐ` (`(ℝⁿ)_C = ℂⁿ`, hermitian
product extending `⟨-,-⟩`): the same matrix with complex entries, a `ℂ`-linear isometry.
See more: Schwede, Global homotopy theory, Construction 1.3.10 (preliminary notation), pp. 61–62.
Catalogue: ht-not-complexification-of-a-real-inner-product-space. -/
def complexify {n m : CoordLinearIsometryCat} (B : n ⟶ m) : ComplexLinearIsometries n.dim m.dim :=
  ⟨B.1.map Complex.ofRealHom, by
    have h : (B.1.map Complex.ofRealHom)ᴴ = B.1ᵀ.map Complex.ofRealHom := by
      ext i j; simp only [conjTranspose_apply, map_apply, Complex.ofRealHom_eq_coe, RCLike.star_def,
        Complex.conj_ofReal, transpose_apply]
    rw [h, ← Matrix.map_mul, B.2, Matrix.map_one _ (map_zero _) (map_one _)]⟩

/-- The realification `ℂᵏ ≅ ℝ²ᵏ`, `v ↦ (Re v, Im v)` (real parts in the first `k` coordinates):
`uW` for `W = ℂᵏ` in coordinates, with `⟨w, w'⟩ = Re (w, w')` the standard inner product.
See more: Schwede, Global homotopy theory, Construction 1.3.10 (preliminary notation), pp. 61–62.
Catalogue: ht-not-complexification-of-a-real-inner-product-space. -/
def realifyEquiv (k : ℕ) : (Fin k → ℂ) ≃ₗ[ℝ] (Fin (k + k) → ℝ) where
  toFun v := Fin.append (fun j => (v j).re) (fun j => (v j).im)
  invFun w j := ⟨w (Fin.castAdd k j), w (Fin.natAdd k j)⟩
  map_add' v w := funext fun i => Fin.addCases
    (fun j => by simp only [Fin.append_left, Pi.add_apply, Complex.add_re])
    (fun j => by simp only [Fin.append_right, Pi.add_apply, Complex.add_im]) i
  map_smul' c v := funext fun i => Fin.addCases
    (fun j => by simp only [Fin.append_left, Pi.smul_apply, Complex.smul_re, smul_eq_mul,
      RingHom.id_apply])
    (fun j => by simp only [Fin.append_right, Pi.smul_apply, Complex.smul_im, smul_eq_mul,
      RingHom.id_apply]) i
  left_inv v := funext fun j => by simp only [Fin.append_left, Fin.append_right]
  right_inv w := funext fun i => Fin.addCases (fun j => by simp only [Fin.append_left])
    (fun j => by simp only [Fin.append_right]) i

/-- The real `2m × 2n` form `[[Re M, -Im M], [Im M, Re M]]` of a complex `m × n` matrix `M`: the
matrix of `M : uℂⁿ → uℂᵐ` in the coordinates of `realifyEquiv`.
See more: Schwede, Global homotopy theory, Construction 1.3.10 (preliminary notation), pp. 61–62.
Catalogue: ht-not-complexification-of-a-real-inner-product-space. -/
def realifyMatrix {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) : Matrix (Fin (m + m)) (Fin (n + n)) ℝ :=
  (fromBlocks (M.map Complex.re) (-M.map Complex.im) (M.map Complex.im)
    (M.map Complex.re)).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

/-- `U(k) →* O(2k)`, `A ↦ realifyMatrix A`: a unitary `A` of `W = ℂᵏ` is an orthogonal
transformation of `uW = ℝ²ᵏ`, realising `U(W) ⊆ O(uW)` in coordinates.
See more: Schwede, Global homotopy theory, Construction 1.3.10 (preliminary notation), pp. 61–62.
Catalogue: ht-not-complexification-of-a-real-inner-product-space. -/
def realUnitary (k : ℕ) : unitaryGroup (Fin k) ℂ →* orthogonalGroup (Fin (k + k)) ℝ :=
  have hmul (M N : Matrix (Fin k) (Fin k) ℂ) :
      realifyMatrix (M * N) = realifyMatrix M * realifyMatrix N := by
    have hre : (M * N).map Complex.re =
        M.map Complex.re * N.map Complex.re - M.map Complex.im * N.map Complex.im := by
      ext i j
      simp only [map_apply, mul_apply, Complex.re_sum, Complex.mul_re, Finset.sum_sub_distrib,
        Matrix.sub_apply]
    have him : (M * N).map Complex.im =
        M.map Complex.re * N.map Complex.im + M.map Complex.im * N.map Complex.re := by
      ext i j
      simp only [map_apply, mul_apply, Complex.im_sum, Complex.mul_im, Finset.sum_add_distrib,
        Matrix.add_apply]
    rw [realifyMatrix, realifyMatrix, realifyMatrix, submatrix_mul_equiv, fromBlocks_multiply, hre,
      him]
    congr 1
    simp only [sub_eq_add_neg, add_comm, neg_add_rev, neg_mul, mul_neg]
  have hstar (M : Matrix (Fin k) (Fin k) ℂ) : realifyMatrix Mᴴ = (realifyMatrix M)ᵀ := by
    rw [realifyMatrix, realifyMatrix, transpose_submatrix, fromBlocks_transpose]
    congr 1
    refine fromBlocks_inj.2 ⟨?_, ?_, ?_, ?_⟩ <;> ext i j <;>
      simp only [map_apply, conjTranspose_apply, RCLike.star_def, Complex.conj_re, Complex.conj_im,
        transpose_apply, Matrix.neg_apply, neg_neg]
  have hone : realifyMatrix (1 : Matrix (Fin k) (Fin k) ℂ) = 1 := by
    have h1 : (1 : Matrix (Fin k) (Fin k) ℂ).map Complex.re = 1 :=
      Matrix.map_one _ Complex.zero_re Complex.one_re
    have h0 : (1 : Matrix (Fin k) (Fin k) ℂ).map Complex.im = 0 := by
      ext i j
      by_cases h : i = j <;>
        simp only [h, map_apply, one_apply, ↓reduceIte, Complex.one_im, Complex.zero_im,
          Matrix.zero_apply]
    rw [realifyMatrix, h1, h0, neg_zero, fromBlocks_one, submatrix_one_equiv]
  { toFun A := ⟨realifyMatrix A.1, (mem_orthogonalGroup_iff' _ _).2 (by
      rw [← hstar, ← hmul, ← star_eq_conjTranspose, mem_unitaryGroup_iff'.1 A.2, hone])⟩
    map_one' := Subtype.ext hone
    map_mul' A B := Subtype.ext (hmul A.1 B.1) }

end CoordLinearIsometryCat

namespace OrthogonalSpace

open CoordLinearIsometryCat

/-- `spc(X, Y)`: the morphisms `X → Y`, topologised through the injection into `∏ₙ map(X(ℝⁿ),
Y(ℝⁿ))` (compact-open), the subspace topology then made compactly generated (Kelleyfied).
See more: Schwede, Global homotopy theory, Construction 2.1.6, prose.
Catalogue: ht-con-mapping-space-spc-x-y-between-orthogonal-spaces. -/
def mappingSpace (X Y : OrthogonalSpace.{u}) : TopCat.{u} :=
  @TopCat.of (X ⟶ Y) (@TopologicalSpace.compactlyGenerated.{u} (X ⟶ Y)
    (TopologicalSpace.induced (fun (f : X ⟶ Y) (n : ℕ) => (f.hom.app ⟨n⟩).hom) inferInstance))

/-- A bimorphism `b : (X, Y) → Z`: continuous `b_{V,W} : X(V) × Y(W) → Z(V ⊕ W)` with
`b_{V',W'} ∘ (X(φ) × Y(ψ)) = Z(φ ⊕ ψ) ∘ b_{V,W}` for all linear isometric embeddings `φ, ψ`.
See more: Schwede, Global homotopy theory, §1.3, unnumbered, pp. 54–55, prose.
Catalogue: ht-def-bimorphism-bilinear-morphism-of-orthogonal-spaces. -/
@[ext]
structure Bimorphism (X Y Z : OrthogonalSpace.{u}) where
  /-- The component `b_{V,W}`. -/
  app (n m : CoordLinearIsometryCat) : C(X.obj.obj n × Y.obj.obj m, Z.obj.obj ⟨n.dim + m.dim⟩)
  naturality {n n' m m' : CoordLinearIsometryCat} (A : n ⟶ n') (B : m ⟶ m') (x : X.obj.obj n)
    (y : Y.obj.obj m) : app n' m' ((X.obj.map A).hom x, (Y.obj.map B).hom y) =
      (Z.obj.map (sumMap A B)).hom (app n m (x, y))

/-- The bimorphism `f b = {f(V ⊕ W) ∘ b_{V,W}}` for `f : Z → Z'`.
See more: Schwede, Global homotopy theory, §1.3, unnumbered, p. 55, prose.
Catalogue: ht-def-box-product-day-convolution-product-of-orthogonal-spaces. -/
def Bimorphism.postcomp {X Y Z Z' : OrthogonalSpace.{u}} (b : Bimorphism X Y Z) (f : Z ⟶ Z') :
    Bimorphism X Y Z' where
  app n m := (f.hom.app _).hom.comp (b.app n m)
  naturality A B x y := by
    simp only [ContinuousMap.comp_apply, b.naturality]
    exact congrArg (fun h => TopCat.Hom.hom h (b.app _ _ (x, y))) (f.hom.naturality (sumMap A B))

/-- The bimorphism `b ∘ (f × g) : (X, Y) → Z` for `f : X → X'`, `g : Y → Y'`.
See more: Schwede, Global homotopy theory, §1.3, unnumbered, p. 55, prose.
Catalogue: ht-def-box-product-day-convolution-product-of-orthogonal-spaces. -/
def Bimorphism.precomp {X X' Y Y' Z : OrthogonalSpace.{u}} (b : Bimorphism X' Y' Z) (f : X ⟶ X')
    (g : Y ⟶ Y') : Bimorphism X Y Z where
  app n m := ⟨fun p => b.app n m ((f.hom.app n).hom p.1, (g.hom.app m).hom p.2),
    (b.app n m).continuous.comp (((f.hom.app n).hom.continuous.comp continuous_fst).prodMk
      ((g.hom.app m).hom.continuous.comp continuous_snd))⟩
  naturality {n n' m m'} A B x y := by
    have hf := congrArg (fun h => TopCat.Hom.hom h x) (f.hom.naturality A)
    have hg := congrArg (fun h => TopCat.Hom.hom h y) (g.hom.naturality B)
    simp only [TopCat.hom_comp, ContinuousMap.comp_apply] at hf hg
    change b.app n' m' ((f.hom.app n').hom ((X.obj.map A).hom x),
      (g.hom.app m').hom ((Y.obj.map B).hom y)) = _
    rw [hf, hg]
    exact b.naturality A B _ _

/-- A bimorphism `i : (X, Y) → P` is universal: `f ↦ f i` is a bijection `spc(P, Z) → Bimor`.
See more: Schwede, Global homotopy theory, §1.3, unnumbered, p. 55, prose.
Catalogue: ht-def-box-product-day-convolution-product-of-orthogonal-spaces. -/
def Bimorphism.IsUniversal {X Y P : OrthogonalSpace.{u}} (i : Bimorphism X Y P) : Prop :=
  ∀ Z : OrthogonalSpace.{u}, Function.Bijective fun f : P ⟶ Z => i.postcomp f

/-- A box product `(X ⊠ Y, i)`: an orthogonal space with a universal bimorphism `(X, Y) → X ⊠ Y`.
Over the compactly generated spaces `KTop` the box product with its unit, symmetry and associativity
isomorphisms is `EnrichedCopresheaf.BoxProduct` with `EnrichedCopresheaf.BoxProduct.Coherence`.
Convention: `X(V) × Y(W)` is the product of topological spaces, for which `⊠` is not associative.
See more: Schwede, Global homotopy theory, §1.3, unnumbered, p. 55, prose.
Catalogue: ht-def-box-product-day-convolution-product-of-orthogonal-spaces. -/
structure BoxProduct (X Y : OrthogonalSpace.{u}) where
  /-- The orthogonal space `X ⊠ Y`. -/
  obj : OrthogonalSpace.{u}
  /-- The universal bimorphism `i : (X, Y) → X ⊠ Y`. -/
  bimorphism : Bimorphism X Y obj
  isUniversal : bimorphism.IsUniversal

/-- `f ⊠ g : X ⊠ Y → X' ⊠ Y'`, the unique morphism with `(f ⊠ g) i = i' (f × g)`.
See more: Schwede, Global homotopy theory, §1.3, unnumbered, p. 55, prose.
Catalogue: ht-def-box-product-day-convolution-product-of-orthogonal-spaces. -/
noncomputable def BoxProduct.map {X X' Y Y' : OrthogonalSpace.{u}} (P : BoxProduct X Y)
    (P' : BoxProduct X' Y') (f : X ⟶ X') (g : Y ⟶ Y') : P.obj ⟶ P'.obj :=
  ((P.isUniversal P'.obj).2 (P'.bimorphism.precomp f g)).choose

/-- The terminal orthogonal space `1`, constant at a point: the unit of `⊠`.
See more: Schwede, Global homotopy theory, §1.3, unnumbered, p. 55, prose.
Catalogue: ht-con-symmetric-monoidal-structure-from-day-convolution. -/
def point : OrthogonalSpace.{u} :=
  ⟨(Functor.const _).obj (TopCat.of PUnit), fun _ _ => continuous_of_const fun _ _ => rfl⟩

/-- The cartesian product `(X × Y)(V) = X(V) × Y(V)`, `(X × Y)(φ) = X(φ) × Y(φ)`.
See more: Schwede, Global homotopy theory, §1.3, unnumbered, equation (1.3.1), p. 56.
Catalogue: ht-con-comparison-morphism-from-the-box-product-to-the-cartesian-pr. -/
def prod (X Y : OrthogonalSpace.{u}) : OrthogonalSpace.{u} :=
  ⟨{ obj n := TopCat.of (X.obj.obj n × Y.obj.obj n)
     map A := TopCat.ofHom ⟨Prod.map (X.obj.map A).hom (Y.obj.map A).hom,
       (X.obj.map A).hom.continuous.prodMap (Y.obj.map A).hom.continuous⟩
     map_id n := TopCat.ext fun p => Prod.ext
       (congrArg (fun h => TopCat.Hom.hom h p.1) (X.obj.map_id n))
       (congrArg (fun h => TopCat.Hom.hom h p.2) (Y.obj.map_id n))
     map_comp A B := TopCat.ext fun p => Prod.ext
       (congrArg (fun h => TopCat.Hom.hom h p.1) (X.obj.map_comp A B))
       (congrArg (fun h => TopCat.Hom.hom h p.2) (Y.obj.map_comp A B)) },
    fun n k => ((X.2 n k).comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
      ((Y.2 n k).comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))⟩

/-- The bimorphism `X(i₁) × Y(i₂) : X(V) × Y(W) → (X × Y)(V ⊕ W)`.
See more: Schwede, Global homotopy theory, §1.3, unnumbered, equation (1.3.1), p. 56.
Catalogue: ht-con-comparison-morphism-from-the-box-product-to-the-cartesian-pr. -/
def prodBimorphism (X Y : OrthogonalSpace.{u}) : Bimorphism X Y (prod X Y) where
  app n m := ⟨Prod.map (X.obj.map (inl n m)).hom (Y.obj.map (inr n m)).hom,
    (X.obj.map (inl n m)).hom.continuous.prodMap (Y.obj.map (inr n m)).hom.continuous⟩
  naturality {n n' m m'} A B x y := by
    have h₁ : A ≫ inl n' m' = inl n m ≫ sumMap A B := Subtype.ext <| by
      show (fromRows (1 : Matrix (Fin n'.dim) _ ℝ) 0).submatrix finSumFinEquiv.symm id * A.1 =
        (fromBlocks A.1 0 0 B.1).submatrix finSumFinEquiv.symm finSumFinEquiv.symm *
          (fromRows (1 : Matrix (Fin n.dim) _ ℝ) 0).submatrix finSumFinEquiv.symm id
      rw [submatrix_mul_equiv, ← Matrix.submatrix_id_id A.1, ← submatrix_mul _ _ _ _ _
        Function.bijective_id]
      simp only [fromRows_mul, Matrix.one_mul, Matrix.zero_mul, submatrix_id_id,
        fromBlocks_mul_fromRows, Matrix.mul_one, Matrix.mul_zero, add_zero]
    have h₂ : B ≫ inr n' m' = inr n m ≫ sumMap A B := Subtype.ext <| by
      show (fromRows 0 (1 : Matrix (Fin m'.dim) _ ℝ)).submatrix finSumFinEquiv.symm id * B.1 =
        (fromBlocks A.1 0 0 B.1).submatrix finSumFinEquiv.symm finSumFinEquiv.symm *
          (fromRows 0 (1 : Matrix (Fin m.dim) _ ℝ)).submatrix finSumFinEquiv.symm id
      rw [submatrix_mul_equiv, ← Matrix.submatrix_id_id B.1, ← submatrix_mul _ _ _ _ _
        Function.bijective_id]
      simp only [fromRows_mul, Matrix.zero_mul, Matrix.one_mul, submatrix_id_id,
        fromBlocks_mul_fromRows, Matrix.mul_zero, Matrix.mul_one, add_zero, zero_add]
    refine Prod.ext ?_ ?_
    · exact (congrArg (fun h => TopCat.Hom.hom h x) ((X.obj.map_comp _ _).symm.trans
        ((congrArg X.obj.map h₁).trans (X.obj.map_comp _ _))) :)
    · exact (congrArg (fun h => TopCat.Hom.hom h y) ((Y.obj.map_comp _ _).symm.trans
        ((congrArg Y.obj.map h₂).trans (Y.obj.map_comp _ _))) :)

/-- `f × g : X × Y → X' × Y'`, levelwise `f(V) × g(V)`: the action of `prod` on morphisms.
See more: Schwede, Global homotopy theory, §1.3, unnumbered, equation (1.3.1), p. 56.
Catalogue: ht-con-comparison-morphism-from-the-box-product-to-the-cartesian-pr. -/
def prodMap {X X' Y Y' : OrthogonalSpace.{u}} (f : X ⟶ X') (g : Y ⟶ Y') :
    prod X Y ⟶ prod X' Y' :=
  ⟨{ app n := TopCat.ofHom ⟨Prod.map (f.hom.app n).hom (g.hom.app n).hom,
       (f.hom.app n).hom.continuous.prodMap (g.hom.app n).hom.continuous⟩
     naturality _ _ A := TopCat.ext fun p => Prod.ext
       (congrArg (fun h => TopCat.Hom.hom h p.1) (f.hom.naturality A))
       (congrArg (fun h => TopCat.Hom.hom h p.2) (g.hom.naturality A)) }⟩

/-- `ρ_{X,Y} : X ⊠ Y → X × Y`, the morphism representing the bimorphism `X(i₁) × Y(i₂)`.
See more: Schwede, Global homotopy theory, §1.3, unnumbered, equation (1.3.1), p. 56.
Catalogue: ht-con-comparison-morphism-from-the-box-product-to-the-cartesian-pr. -/
noncomputable def BoxProduct.toProd {X Y : OrthogonalSpace.{u}} (P : BoxProduct X Y) :
    P.obj ⟶ prod X Y :=
  ((P.isUniversal (prod X Y)).2 (prodBimorphism X Y)).choose

/-- The pushout product `f □ g : A ⊠ Y ∪_{A ⊠ X} B ⊠ X → B ⊠ Y` of `f : A → B`, `g : X → Y`.
See more: Schwede, Global homotopy theory, p. 71, unnumbered (before Proposition 1.4.12).
Catalogue: ht-not-pushout-product. -/
noncomputable def pushoutProduct [HasPushouts OrthogonalSpace.{u}]
    (P : ∀ X Y : OrthogonalSpace.{u}, BoxProduct X Y) {A B X Y : OrthogonalSpace.{u}} (f : A ⟶ B)
    (g : X ⟶ Y) :
    pushout ((P A X).map (P B X) f (𝟙 X)) ((P A X).map (P A Y) (𝟙 A) g) ⟶ (P B Y).obj :=
  pushout.desc ((P B X).map (P B Y) (𝟙 B) g) ((P A Y).map (P B Y) f (𝟙 Y)) <|
    ((P A X).isUniversal _).1 <| by
      have s : ∀ {X₁ X₂ Y₁ Y₂ : OrthogonalSpace.{u}} (Q : BoxProduct X₁ Y₁)
          (Q' : BoxProduct X₂ Y₂) (f' : X₁ ⟶ X₂) (g' : Y₁ ⟶ Y₂) (n m : CoordLinearIsometryCat)
          (z : X₁.obj.obj n × Y₁.obj.obj m), ((Q.map Q' f' g').hom.app _).hom
            (Q.bimorphism.app n m z) =
              Q'.bimorphism.app n m ((f'.hom.app n).hom z.1, (g'.hom.app m).hom z.2) :=
        fun Q Q' f' g' n m z => congrArg (fun b : Bimorphism _ _ _ => b.app n m z)
          ((Q.isUniversal Q'.obj).2 (Q'.bimorphism.precomp f' g')).choose_spec
      dsimp only
      ext n m z
      change (((P B X).map (P B Y) (𝟙 B) g).hom.app _).hom ((((P A X).map (P B X) f (𝟙 X)).hom.app
        _).hom ((P A X).bimorphism.app n m z)) = (((P A Y).map (P B Y) f (𝟙 Y)).hom.app _).hom
          ((((P A X).map (P A Y) (𝟙 A) g).hom.app _).hom ((P A X).bimorphism.app n m z))
      rw [s, s, s, s]
      rfl

/-- The double shift `sh Z = Z ∘ (V ↦ V ⊕ V)`: `(sh Z)(V) = Z(V ⊕ V)`, `(sh Z)(φ) = Z(φ ⊕ φ)`.
See more: Schwede, Global homotopy theory, §1.3, unnumbered, within the proof of Theorem 1.3.2, p. 56.
Catalogue: ht-not-double-shift-sh-z-of-an-orthogonal-space. -/
def doubleShift : OrthogonalSpace.{u} ⥤ OrthogonalSpace.{u} :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ (Functor.whiskeringLeft _ _ _).obj diagSum)
    fun Z n k => by
      have hd : Continuous fun A : n ⟶ k => diagSum.map A :=
        Continuous.subtype_mk (((continuous_subtype_val : Continuous fun A : n ⟶ k => A.1
          ).matrix_fromBlocks continuous_const continuous_const continuous_subtype_val
            ).matrix_submatrix _ _) fun A => (diagSum.map A).2
      exact (Z.2 (diagSum.obj n) (diagSum.obj k)).comp ((hd.comp continuous_fst).prodMk
        continuous_snd)

section Complex

variable {G K : Type} [Group G] [Group K] {k l : ℕ}

/-- `L_C(W, ℂⁿ)` for `W = ℂᵏ` with the unitary `G`-action `τ` on `W`: `g · φ = φ ∘ τ(g)⁻¹`.
See more: Schwede, Global homotopy theory, Construction 1.3.10.
Catalogue: ht-con-complex-semifree-orthogonal-space-l-g-w-c-and-comparison-mor. -/
def ComplexStiefel (_τ : G →* unitaryGroup (Fin k) ℂ) (n : ℕ) : Type := ComplexLinearIsometries k n

/-- The subspace topology of `L_C(W, ℂⁿ)`.
See more: Schwede, Global homotopy theory, Construction 1.3.10.
Catalogue: ht-con-complex-semifree-orthogonal-space-l-g-w-c-and-comparison-mor. -/
instance (τ : G →* unitaryGroup (Fin k) ℂ) (n : ℕ) : TopologicalSpace (ComplexStiefel τ n) :=
  inferInstanceAs (TopologicalSpace (ComplexLinearIsometries k n))

/-- The action `g · φ = φ τ(g)⋆` of `G` on `L_C(W, ℂⁿ)`.
See more: Schwede, Global homotopy theory, Construction 1.3.10.
Catalogue: ht-con-complex-semifree-orthogonal-space-l-g-w-c-and-comparison-mor. -/
instance (τ : G →* unitaryGroup (Fin k) ℂ) (n : ℕ) : MulAction G (ComplexStiefel τ n) where
  smul g A := ⟨A.1 * star (τ g).1, by
    have hU : (τ g).1 * ((τ g).1)ᴴ = 1 := Matrix.mem_unitaryGroup_iff.1 (τ g).2
    rw [star_eq_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc A.1ᴴ, A.2, Matrix.one_mul, hU]⟩
  one_smul A := Subtype.ext (show A.1 * star (τ 1).1 = A.1 by
    simp only [map_one, OneMemClass.coe_one, star_one, Matrix.mul_one])
  mul_smul g h A := Subtype.ext
    (show A.1 * star (τ (g * h)).1 = A.1 * star (τ h).1 * star (τ g).1 by
      simp only [map_mul, Submonoid.coe_mul, star_mul, Matrix.mul_assoc])

/-- Each `φ ↦ g · φ` is continuous.
See more: Schwede, Global homotopy theory, Construction 1.3.10.
Catalogue: ht-con-complex-semifree-orthogonal-space-l-g-w-c-and-comparison-mor. -/
instance (τ : G →* unitaryGroup (Fin k) ℂ) (n : ℕ) : ContinuousConstSMul G (ComplexStiefel τ n) :=
  ⟨fun _ => (continuous_subtype_val.matrix_mul continuous_const).subtype_mk _⟩

/-- `φ ↦ B_C ∘ φ : L_C(W, ℂⁿ) → L_C(W, ℂᵐ)` for `B : ℝⁿ → ℝᵐ`.
See more: Schwede, Global homotopy theory, Construction 1.3.10.
Catalogue: ht-con-complex-semifree-orthogonal-space-l-g-w-c-and-comparison-mor. -/
def ComplexStiefel.postcomp (τ : G →* unitaryGroup (Fin k) ℂ) {n m : CoordLinearIsometryCat}
    (B : n ⟶ m) (A : ComplexStiefel τ n.dim) : ComplexStiefel τ m.dim :=
  ⟨(complexify B).1 * A.1, by rw [conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc (complexify B).1ᴴ, (complexify B).2, Matrix.one_mul, A.2]⟩

/-- The orbit space `L_C(W, ℂⁿ)/G`.
See more: Schwede, Global homotopy theory, Construction 1.3.10.
Catalogue: ht-con-complex-semifree-orthogonal-space-l-g-w-c-and-comparison-mor. -/
abbrev ComplexStiefel.Orbits (τ : G →* unitaryGroup (Fin k) ℂ) (n : ℕ) : Type :=
  _root_.Quotient (MulAction.orbitRel G (ComplexStiefel τ n))

/-- `φG ↦ (B_C φ)G : L_C(W, ℂⁿ)/G → L_C(W, ℂᵐ)/G`.
See more: Schwede, Global homotopy theory, Construction 1.3.10.
Catalogue: ht-con-complex-semifree-orthogonal-space-l-g-w-c-and-comparison-mor. -/
def ComplexStiefel.orbitMap (τ : G →* unitaryGroup (Fin k) ℂ) {n m : CoordLinearIsometryCat}
    (B : n ⟶ m) : C(ComplexStiefel.Orbits τ n.dim, ComplexStiefel.Orbits τ m.dim) :=
  ⟨_root_.Quotient.lift
    (fun A => _root_.Quotient.mk (MulAction.orbitRel G _) (ComplexStiefel.postcomp τ B A))
    (fun _ _ ⟨g, hg⟩ => _root_.Quotient.sound
      ⟨g, by subst hg; exact Subtype.ext (Matrix.mul_assoc _ _ _)⟩),
    ((MulAction.isOpenQuotientMap_quotientMk (Γ := G) (T := ComplexStiefel τ m.dim)).continuous.comp
      ((continuous_const.matrix_mul
      continuous_subtype_val).subtype_mk _)).quotient_lift _⟩

/-- `L^{G,W}_C`: the orthogonal space `V ↦ L_C(W, V_C)/G`, `B ↦ (φG ↦ (B_C φ)G)`.
See more: Schwede, Global homotopy theory, Construction 1.3.10.
Catalogue: ht-con-complex-semifree-orthogonal-space-l-g-w-c-and-comparison-mor. -/
def complexSemifree (τ : G →* unitaryGroup (Fin k) ℂ) : OrthogonalSpace.{0} :=
  ⟨{ obj n := TopCat.of (ComplexStiefel.Orbits τ n.dim)
     map B := TopCat.ofHom (ComplexStiefel.orbitMap τ B)
     map_id n := TopCat.ext fun q => _root_.Quotient.inductionOn q fun A =>
       congrArg (_root_.Quotient.mk (MulAction.orbitRel G _))
         (a₁ := ComplexStiefel.postcomp τ (𝟙 n) A) (a₂ := A)
         (Subtype.ext (show (1 : Matrix (Fin n.dim) (Fin n.dim) ℝ).map Complex.ofRealHom * A.1 =
           A.1 by
         rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul]))
     map_comp B C := TopCat.ext fun q => _root_.Quotient.inductionOn q fun A =>
       congrArg (_root_.Quotient.mk (MulAction.orbitRel G _))
         (a₁ := ComplexStiefel.postcomp τ (B ≫ C) A)
         (a₂ := ComplexStiefel.postcomp τ C (ComplexStiefel.postcomp τ B A))
         (Subtype.ext (show (C.1 * B.1).map Complex.ofRealHom * A.1 =
         C.1.map Complex.ofRealHom * (B.1.map Complex.ofRealHom * A.1) by
           rw [Matrix.map_mul, Matrix.mul_assoc])) },
    fun n m => (IsOpenQuotientMap.id.prodMap (MulAction.isOpenQuotientMap_quotientMk (Γ := G)
      (T := ComplexStiefel τ n.dim))).continuous_comp_iff.1
      ((MulAction.isOpenQuotientMap_quotientMk (Γ := G)
        (T := ComplexStiefel τ m.dim)).continuous.comp
        ((((continuous_subtype_val.comp continuous_fst).matrix_map
          Complex.continuous_ofReal).matrix_mul
          (continuous_subtype_val.comp continuous_snd)).subtype_mk
          _) : Continuous fun p : (n ⟶ m) × ComplexStiefel τ n.dim =>
            _root_.Quotient.mk (MulAction.orbitRel G _) (ComplexStiefel.postcomp τ p.1 p.2))⟩

/-- `τ ⊕ υ : G × K → U(W ⊕ U)`, the block-diagonal unitary representation.
See more: Schwede, Global homotopy theory, §1.3, unnumbered, p. 63 (morphism ζ_{G,K;W,U}).
Catalogue: ht-con-multiplicativity-morphism-for-complex-semifree-orthogonal-sp. -/
def blockRep (τ : G →* unitaryGroup (Fin k) ℂ) (υ : K →* unitaryGroup (Fin l) ℂ) :
    G × K →* unitaryGroup (Fin (k + l)) ℂ where
  toFun p := ⟨(fromBlocks (τ p.1).1 0 0 (υ p.2).1).submatrix finSumFinEquiv.symm
      finSumFinEquiv.symm, Matrix.mem_unitaryGroup_iff'.2 (by
    have hτ : ((τ p.1).1)ᴴ * (τ p.1).1 = 1 := Matrix.mem_unitaryGroup_iff'.1 (τ p.1).2
    have hυ : ((υ p.2).1)ᴴ * (υ p.2).1 = 1 := Matrix.mem_unitaryGroup_iff'.1 (υ p.2).2
    simp only [star_eq_conjTranspose, conjTranspose_submatrix, fromBlocks_conjTranspose,
      conjTranspose_zero, submatrix_mul_equiv, fromBlocks_multiply, hτ, Matrix.mul_zero, add_zero,
      Matrix.zero_mul, hυ, zero_add, fromBlocks_one, submatrix_one_equiv])⟩
  map_one' := Subtype.ext (show (fromBlocks (τ 1).1 0 0 (υ 1).1).submatrix _ _ = 1 by
    simp only [map_one, OneMemClass.coe_one, fromBlocks_one, submatrix_one_equiv])
  map_mul' p q := Subtype.ext (show (fromBlocks (τ (p * q).1).1 0 0 (υ (p * q).2).1).submatrix _ _ =
      (fromBlocks (τ p.1).1 0 0 (υ p.2).1).submatrix _ _ *
        (fromBlocks (τ q.1).1 0 0 (υ q.2).1).submatrix _ _ by
    rw [submatrix_mul_equiv, fromBlocks_multiply]; simp only [Prod.fst_mul, map_mul,
      Submonoid.coe_mul, Prod.snd_mul, Matrix.mul_zero, add_zero, Matrix.zero_mul, zero_add])

/-- `(φ, ψ) ↦ φ ⊕ ψ : L_C(W, ℂⁿ) × L_C(U, ℂᵐ) → L_C(W ⊕ U, ℂⁿ⁺ᵐ)`.
See more: Schwede, Global homotopy theory, §1.3, unnumbered, p. 63 (morphism ζ_{G,K;W,U}).
Catalogue: ht-con-multiplicativity-morphism-for-complex-semifree-orthogonal-sp. -/
def ComplexStiefel.sum (τ : G →* unitaryGroup (Fin k) ℂ) (υ : K →* unitaryGroup (Fin l) ℂ)
    {n m : ℕ} (A : ComplexStiefel τ n) (B : ComplexStiefel υ m) :
    ComplexStiefel (blockRep τ υ) (n + m) :=
  ⟨(fromBlocks A.1 0 0 B.1).submatrix finSumFinEquiv.symm finSumFinEquiv.symm, by
    simp only [conjTranspose_submatrix, fromBlocks_conjTranspose, conjTranspose_zero,
      submatrix_mul_equiv, fromBlocks_multiply, A.2, Matrix.mul_zero, add_zero, Matrix.zero_mul,
      B.2, zero_add, fromBlocks_one, submatrix_one_equiv]⟩

/-- `(φG, ψK) ↦ (φ ⊕ ψ)(G × K) : L_C(W, ℂⁿ)/G × L_C(U, ℂᵐ)/K → L_C(W ⊕ U, ℂⁿ⁺ᵐ)/(G × K)`.
See more: Schwede, Global homotopy theory, §1.3, unnumbered, p. 63 (morphism ζ_{G,K;W,U}).
Catalogue: ht-con-multiplicativity-morphism-for-complex-semifree-orthogonal-sp. -/
def ComplexStiefel.sumOrbits (τ : G →* unitaryGroup (Fin k) ℂ) (υ : K →* unitaryGroup (Fin l) ℂ)
    (n m : ℕ) : C(ComplexStiefel.Orbits τ n × ComplexStiefel.Orbits υ m,
      ComplexStiefel.Orbits (blockRep τ υ) (n + m)) :=
  ⟨fun p => _root_.Quotient.map₂ (sa := MulAction.orbitRel G (ComplexStiefel τ n))
    (sb := MulAction.orbitRel K (ComplexStiefel υ m)) (sc := MulAction.orbitRel (G × K) _)
    (ComplexStiefel.sum τ υ)
    (fun _ A' ⟨g, hg⟩ _ B' ⟨h, hh⟩ => ⟨(g, h), by
      subst hg hh
      exact Subtype.ext (show (fromBlocks A'.1 0 0 B'.1).submatrix finSumFinEquiv.symm
          finSumFinEquiv.symm * star ((fromBlocks (τ g).1 0 0 (υ h).1).submatrix
            finSumFinEquiv.symm finSumFinEquiv.symm) = (fromBlocks (A'.1 * star (τ g).1) 0 0
              (B'.1 * star (υ h).1)).submatrix finSumFinEquiv.symm finSumFinEquiv.symm by
        rw [star_eq_conjTranspose, conjTranspose_submatrix, submatrix_mul_equiv,
          fromBlocks_conjTranspose, fromBlocks_multiply]
        simp only [conjTranspose_zero, Matrix.mul_zero, add_zero, Matrix.zero_mul, zero_add,
          star_eq_conjTranspose])⟩) p.1 p.2,
    ((MulAction.isOpenQuotientMap_quotientMk (Γ := G) (T := ComplexStiefel τ n)).prodMap
      (MulAction.isOpenQuotientMap_quotientMk (Γ := K) (T := ComplexStiefel υ m)))
        |>.continuous_comp_iff.1
        ((MulAction.isOpenQuotientMap_quotientMk (Γ := G × K)
          (T := ComplexStiefel (blockRep τ υ) (n + m))).continuous.comp
            ((((continuous_subtype_val.comp continuous_fst).matrix_fromBlocks continuous_const
              continuous_const (continuous_subtype_val.comp continuous_snd)).matrix_submatrix _
                _).subtype_mk _))⟩

/-- The bimorphism `(φG, ψK) ↦ (φ ⊕ ψ)(G × K) : (L^{G,W}_C, L^{K,U}_C) → L^{G×K,W⊕U}_C`.
See more: Schwede, Global homotopy theory, §1.3, unnumbered, p. 63 (morphism ζ_{G,K;W,U}).
Catalogue: ht-con-multiplicativity-morphism-for-complex-semifree-orthogonal-sp. -/
def zetaBimorphism (τ : G →* unitaryGroup (Fin k) ℂ) (υ : K →* unitaryGroup (Fin l) ℂ) :
    Bimorphism (complexSemifree τ) (complexSemifree υ) (complexSemifree (blockRep τ υ)) where
  app n m := ComplexStiefel.sumOrbits τ υ n.dim m.dim
  naturality {n n' m m'} A B x y := _root_.Quotient.inductionOn₂ x y fun a b =>
    congrArg (_root_.Quotient.mk (MulAction.orbitRel (G × K) _))
      (a₁ := ComplexStiefel.sum τ υ (ComplexStiefel.postcomp τ A a) (ComplexStiefel.postcomp υ B b))
      (a₂ := ComplexStiefel.postcomp (blockRep τ υ) (sumMap A B) (ComplexStiefel.sum τ υ a b))
      (Subtype.ext (show (fromBlocks (A.1.map Complex.ofRealHom * a.1) 0 0
        (B.1.map Complex.ofRealHom * b.1)).submatrix finSumFinEquiv.symm finSumFinEquiv.symm =
          ((fromBlocks A.1 0 0 B.1).submatrix finSumFinEquiv.symm finSumFinEquiv.symm).map
            Complex.ofRealHom * (fromBlocks a.1 0 0 b.1).submatrix finSumFinEquiv.symm
              finSumFinEquiv.symm by
        rw [← submatrix_map, submatrix_mul_equiv, fromBlocks_map, fromBlocks_multiply]
        simp only [Complex.ofRealHom_eq_coe, Complex.ofReal_zero, Matrix.map_zero, Matrix.mul_zero,
          add_zero, Matrix.zero_mul, zero_add]))

/-- `ζ_{G,K;W,U} : L^{G,W}_C ⊠ L^{K,U}_C → L^{G×K,W⊕U}_C`, representing `zetaBimorphism`.
See more: Schwede, Global homotopy theory, §1.3, unnumbered, p. 63 (morphism ζ_{G,K;W,U}).
Catalogue: ht-con-multiplicativity-morphism-for-complex-semifree-orthogonal-sp. -/
noncomputable def zeta (τ : G →* unitaryGroup (Fin k) ℂ) (υ : K →* unitaryGroup (Fin l) ℂ)
    (P : BoxProduct (complexSemifree τ) (complexSemifree υ)) :
    P.obj ⟶ complexSemifree (blockRep τ υ) :=
  ((P.isUniversal _).2 (zetaBimorphism τ υ)).choose

/-- `j_W : W → (uW)_C`, `w ↦ (1/√2)(w, −iw)` for `W = ℂᵏ`, `uW = ℝ²ᵏ` (coordinates of
`realifyEquiv`): a `ℂ`-linear isometric embedding with `σ(A)_C j_W = j_W A` for `σ = realUnitary`.
See more: Schwede, Global homotopy theory, Construction 1.3.10.
Catalogue: ht-con-complex-semifree-orthogonal-space-l-g-w-c-and-comparison-mor. -/
noncomputable def realificationEmbedding (k : ℕ) : ComplexLinearIsometries k (k + k) :=
  ⟨(fromRows ((((√2)⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin k) (Fin k) ℂ))
    ((-(Complex.I * ((√2)⁻¹ : ℝ))) • (1 : Matrix (Fin k) (Fin k) ℂ))).submatrix
      finSumFinEquiv.symm id, by
    rw [conjTranspose_submatrix, submatrix_mul_equiv, submatrix_id_id,
      conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows]
    simp only [conjTranspose_smul, conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, smul_smul, ← add_smul]
    convert one_smul ℂ (1 : Matrix (Fin k) (Fin k) ℂ) using 2
    apply Complex.ext
    · simp only [Complex.ofReal_inv, star_inv₀, RCLike.star_def, Complex.conj_ofReal, star_neg,
        star_mul', Complex.conj_I, neg_mul, neg_neg, Complex.add_re, Complex.mul_re,
        Complex.inv_re, Complex.ofReal_re, Complex.normSq_ofReal, Nat.ofNat_nonneg,
        Real.mul_self_sqrt, Complex.inv_im, Complex.ofReal_im, neg_zero, zero_div, mul_zero,
        sub_zero, Complex.neg_re, Complex.I_re, zero_mul, Complex.I_im, sub_self, Complex.mul_im,
        one_mul, zero_add, zero_sub, Complex.one_re]
      nlinarith [Real.mul_self_sqrt (zero_le_two : (0 : ℝ) ≤ 2)]
    · simp only [Complex.ofReal_inv, star_inv₀, RCLike.star_def, Complex.conj_ofReal, star_neg,
        star_mul', Complex.conj_I, neg_mul, neg_neg, Complex.add_im, Complex.mul_im,
        Complex.inv_re, Complex.ofReal_re, Complex.normSq_ofReal, Nat.ofNat_nonneg,
        Real.mul_self_sqrt, Complex.inv_im, Complex.ofReal_im, neg_zero, zero_div, mul_zero,
        zero_mul, add_zero, Complex.neg_im, Complex.mul_re, Complex.I_re, Complex.I_im, sub_self,
        one_mul, zero_add, Complex.one_im]⟩

/-- The comparison morphism `f_{G,W} : L_{G,uW} → L^{G,W}_C`, `φG ↦ (φ_C j_W)G`: for `L_{G,uW}`
corepresenting `X ↦ X(uW)^G` (`G` acting on `uW = ℝ²ᵏ` through `σ = realUnitary ∘ τ`, assumed
continuous), the morphism corepresenting the `G`-fixed class `[j_W] ∈ L_C(W, (uW)_C)/G`.
See more: Schwede, Global homotopy theory, Construction 1.3.10.
Catalogue: ht-con-complex-semifree-orthogonal-space-l-g-w-c-and-comparison-mor. -/
noncomputable def complexComparison [TopologicalSpace G] (τ : G →* unitaryGroup (Fin k) ℂ)
    (hσ : Continuous ((realUnitary k).comp τ)) {L : OrthogonalSpace.{0}}
    (e : (evalRep ((realUnitary k).comp τ) hσ ⋙ GSpaceCat.fixedPoints Set.univ ⋙
      forget TopCat).CorepresentableBy L) : L ⟶ complexSemifree τ :=
  (Functor.CorepresentableBy.homEquiv e).symm
    ⟨_root_.Quotient.mk _ (realificationEmbedding k), fun g _ => by
      have hU (U : Matrix (Fin k) (Fin k) ℂ) : (realifyMatrix U).map Complex.ofRealHom *
          (realificationEmbedding k).1 = (realificationEmbedding k).1 * U := by
        have hre : U = (U.map Complex.re).map Complex.ofRealHom +
            Complex.I • (U.map Complex.im).map Complex.ofRealHom := by
          ext i j
          simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
            Complex.ofRealHom_eq_coe]
          rw [mul_comm]; exact (Complex.re_add_im (U i j)).symm
        have hR (M : Matrix (Fin k ⊕ Fin k) (Fin k) ℂ) : M.submatrix finSumFinEquiv.symm id * U =
            (M * U).submatrix finSumFinEquiv.symm id :=
          submatrix_mul M U _ id id Function.bijective_id
        show ((fromBlocks _ _ _ _).submatrix _ _).map _ * (fromRows _ _).submatrix _ _ =
          (fromRows _ _).submatrix _ _ * U
        rw [← submatrix_map, submatrix_mul_equiv, hR, fromBlocks_map, fromBlocks_mul_fromRows,
          fromRows_mul]
        congr 2
        · conv_rhs => rw [hre]
          simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul,
            Matrix.mul_add, Matrix.map_neg _ (map_neg Complex.ofRealHom)]
          match_scalars <;> ring_nf
        · conv_rhs => rw [hre]
          simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul,
            Matrix.mul_add]
          match_scalars <;> first | ring1 | (ring_nf; simp only [Complex.I_sq]; ring1)
      change _root_.Quotient.mk _ (ComplexStiefel.postcomp τ _ (realificationEmbedding k)) = _
      refine _root_.Quotient.sound ⟨g⁻¹, Subtype.ext ?_⟩
      change (realificationEmbedding k).1 * star (τ g⁻¹).1 =
        (realifyMatrix (τ g).1).map Complex.ofRealHom * (realificationEmbedding k).1
      rw [hU, map_inv]
      congr 1
      simp only [UnitaryGroup.inv_val, star_star]⟩

end Complex

end OrthogonalSpace
