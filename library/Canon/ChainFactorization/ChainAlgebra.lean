/-
The differential graded algebra of singular chains on a topological monoid.
-/
import Canon.Lemmas.ChainFactorization.EilenbergZilber.ShuffleMap
import Canon.Lemmas.ChainFactorization.ShuffleComposition
import Canon.Lemmas.ChainFactorization.ComplexMultiplication
import Mathlib.Topology.Algebra.Monoid
import Mathlib.CategoryTheory.Monoidal.Mon

/-!
# Singular chains on a topological monoid

For a topological monoid `G` the singular chains `C_*(G)` form a differential graded algebra: a
monoid object in chain complexes.  Its product is the cross product of Eilenberg and Zilber, given
by shuffles, followed by the multiplication of `G`; its unit is the point at `1`.

## Main definitions

* `ChainFactorization.chainAlgebra R G`: the differential graded algebra `C_*(G; R)`.

## Main results

* `ChainFactorization.shuffleProduct_apply`: on two simplices the product is the signed sum, over
  shuffles, of the pointwise products of their degenerations.
* `ChainFactorization.shuffleProduct_assoc`: associativity.
* `ChainFactorization.shuffleProduct_one_mul`, `ChainFactorization.shuffleProduct_mul_one`: units.
-/

open CategoryTheory Limits MonoidalCategory Simplicial Opposite
open ChainFactorization.EilenbergZilber
open scoped TensorProduct

universe u

noncomputable section

namespace ChainFactorization

variable (R : Type u) [CommRing R] {G : Type u} [TopologicalSpace G] [Monoid G] [ContinuousMul G]

/-- The multiplication of a topological monoid, as a map of spaces. -/
def monoidMulHom (G : Type u) [TopologicalSpace G] [Monoid G] [ContinuousMul G] :
    TopCat.of (TopCat.of G × TopCat.of G) ⟶ TopCat.of G :=
  TopCat.ofHom ⟨fun x => x.1 * x.2, continuous_mul⟩

/-- The shuffle cross product followed by the multiplication. -/
def shuffleProduct (G : Type u) [TopologicalSpace G] [Monoid G] [ContinuousMul G] :
    (TopCat.singularChainComplex R).obj (TopCat.of G) ⊗
        (TopCat.singularChainComplex R).obj (TopCat.of G) ⟶
      (TopCat.singularChainComplex R).obj (TopCat.of G) :=
  shuffleMap R (TopCat.of G) (TopCat.of G) ≫
    (TopCat.singularChainComplex R).map (monoidMulHom G)

/-- The constant simplex at `1`. -/
def oneSimplex (G : Type u) [TopologicalSpace G] [Monoid G] (n : ℕ) :
    (TopCat.toSSet.obj (TopCat.of G)) _⦋n⦌ :=
  (TopCat.toSSetObjEquiv _ _).symm (ContinuousMap.const _ (1 : G))

/-- The pointwise product of two singular simplices. -/
def simplexMul {n : ℕ} (σ τ : (TopCat.toSSet.obj (TopCat.of G)) _⦋n⦌) :
    (TopCat.toSSet.obj (TopCat.of G)) _⦋n⦌ :=
  (TopCat.toSSet.map (monoidMulHom G)).app _ (TopCat.prodSimplex σ τ)

omit [CommRing R] in
/-- Pointwise products commute with precomposition. -/
theorem simplexMul_map {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌)
    (a b : (TopCat.toSSet.obj (TopCat.of G)) _⦋n⦌) :
    (TopCat.toSSet.obj (TopCat.of G)).map θ.op (simplexMul a b) =
      simplexMul ((TopCat.toSSet.obj (TopCat.of G)).map θ.op a)
        ((TopCat.toSSet.obj (TopCat.of G)).map θ.op b) := rfl

omit [CommRing R] in
/-- Pointwise products are associative. -/
theorem simplexMul_assoc {n : ℕ} (a b c : (TopCat.toSSet.obj (TopCat.of G)) _⦋n⦌) :
    simplexMul (simplexMul a b) c = simplexMul a (simplexMul b c) := by
  apply (TopCat.toSSetObjEquiv _ _).injective
  ext x
  exact mul_assoc _ _ _

omit [CommRing R] in
/-- The constant simplex at `1` is a left unit of the pointwise product. -/
theorem oneSimplex_simplexMul {n : ℕ} (a : (TopCat.toSSet.obj (TopCat.of G)) _⦋n⦌) :
    simplexMul (oneSimplex G n) a = a := by
  apply (TopCat.toSSetObjEquiv _ _).injective
  ext x
  exact one_mul _

omit [CommRing R] in
/-- The constant simplex at `1` is a right unit of the pointwise product. -/
theorem simplexMul_oneSimplex {n : ℕ} (a : (TopCat.toSSet.obj (TopCat.of G)) _⦋n⦌) :
    simplexMul a (oneSimplex G n) = a := by
  apply (TopCat.toSSetObjEquiv _ _).injective
  ext x
  exact mul_one _

/-- The summand of one shuffle: the product of the two degenerated simplices. -/
def productTerm {n p q : ℕ} (a : (TopCat.toSSet.obj (TopCat.of G)) _⦋p⦌)
    (b : (TopCat.toSSet.obj (TopCat.of G)) _⦋q⦌) (S : Finset ℕ) :
    ((TopCat.singularChainComplex R).obj (TopCat.of G)).X n :=
  TopCat.simplexChain R (simplexMul
    ((TopCat.toSSet.obj (TopCat.of G)).map (gop n p (EZ.lv S) (EZ.lv_mono S)).op a)
    ((TopCat.toSSet.obj (TopCat.of G)).map (gop n q (fun x => x - EZ.lv S x) (EZ.bmono S)).op b))

/-- The product of two simplices is the signed sum over shuffles of their pointwise products. -/
theorem shuffleProduct_apply {n p q : ℕ} (h : p + q = n)
    (a : (TopCat.toSSet.obj (TopCat.of G)) _⦋p⦌) (b : (TopCat.toSSet.obj (TopCat.of G)) _⦋q⦌) :
    degreeMul (shuffleProduct R G) h (TopCat.simplexChain R a) (TopCat.simplexChain R b) =
      ∑ S ∈ (Finset.range n).powersetCard p, EZ.sgn p S • productTerm R a b S := by
  have key : T R n a b ≫ (shuffleMap R (TopCat.of G) (TopCat.of G)).f n ≫
      ((TopCat.singularChainComplex R).map (monoidMulHom G)).f n =
        ∑ S ∈ (Finset.range n).powersetCard p, EZ.sgn p S •
          (TopCat.toSSet.obj (TopCat.of G)).ιChainComplex (R := ModuleCat.of R R) (simplexMul
            ((TopCat.toSSet.obj (TopCat.of G)).map (gop n p (EZ.lv S) (EZ.lv_mono S)).op a)
            ((TopCat.toSSet.obj (TopCat.of G)).map
              (gop n q (fun x => x - EZ.lv S x) (EZ.bmono S)).op b)) := by
    change T R n a b ≫ ezX R (fun _ σ τ => TopCat.prodSimplex σ τ) n ≫ _ = _
    refine (Category.assoc _ _ _).symm.trans ?_
    erw [T_ezX h]
    rw [ezF]
    erw [Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun S _ => ?_
    erw [Preadditive.zsmul_comp]
    rw [Fmk_eq _ _ (EZ.lv_mono S) (EZ.bmono S)]
    erw [SSet.ι_chainComplexMap_f]
    rfl
  have e := congr(ModuleCat.Hom.hom $key 1)
  simp only [ModuleCat.hom_sum, ModuleCat.hom_zsmul, LinearMap.sum_apply,
    LinearMap.smul_apply] at e
  refine Eq.trans ?_ e
  unfold T
  erw [HomologicalComplex.ιMapBifunctorOrZero_eq _ _ _ _ _ _ _
    (show ComplexShape.π (.down ℕ) (.down ℕ) (.down ℕ) (p, q) = n from h)]
  rfl

/-- Chains on a space are determined on the simplices. -/
theorem singularChain_ext {X : TopCat.{u}} {n : ℕ} {M : Type u} [AddCommGroup M] [Module R M]
    {f g : ((TopCat.singularChainComplex R).obj X).X n →ₗ[R] M}
    (h : ∀ σ, f (TopCat.simplexChain R σ) = g (TopCat.simplexChain R σ)) : f = g := by
  have : ModuleCat.ofHom f = ModuleCat.ofHom g :=
    Sigma.hom_ext _ _ fun σ => ModuleCat.hom_ext (LinearMap.ext_ring (h σ))
  exact congr_arg ModuleCat.Hom.hom this

/-- The product as a bilinear map on homogeneous chains. -/
def degreeMulₗ {X : ChainComplex (ModuleCat.{u} R) ℕ} (μ : X ⊗ X ⟶ X) {p q n : ℕ}
    (h : p + q = n) : X.X p →ₗ[R] X.X q →ₗ[R] X.X n :=
  (TensorProduct.mk R (X.X p) (X.X q)).compr₂
    ((μ.f n).hom ∘ₗ (HomologicalComplex.ιTensorObj X X p q n h).hom)

open Classical in
/-- The triple product of three degenerated simplices along three functions. -/
def tripleTerm {n p q r : ℕ} (a : (TopCat.toSSet.obj (TopCat.of G)) _⦋p⦌)
    (b : (TopCat.toSSet.obj (TopCat.of G)) _⦋q⦌) (c : (TopCat.toSSet.obj (TopCat.of G)) _⦋r⦌)
    (f g k : ℕ → ℕ) : ((TopCat.singularChainComplex R).obj (TopCat.of G)).X n :=
  if h : Monotone (fun x => f (min x n)) ∧ Monotone (fun x => g (min x n)) ∧
      Monotone (fun x => k (min x n)) then
    TopCat.simplexChain R (simplexMul (simplexMul
      ((TopCat.toSSet.obj (TopCat.of G)).map (gop n p _ h.1).op a)
      ((TopCat.toSSet.obj (TopCat.of G)).map (gop n q _ h.2.1).op b))
      ((TopCat.toSSet.obj (TopCat.of G)).map (gop n r _ h.2.2).op c))
  else 0

/-- The triple product sees the functions on `[0, n]` only. -/
theorem tripleTerm_congr {n p q r : ℕ} (a : (TopCat.toSSet.obj (TopCat.of G)) _⦋p⦌)
    (b : (TopCat.toSSet.obj (TopCat.of G)) _⦋q⦌) (c : (TopCat.toSSet.obj (TopCat.of G)) _⦋r⦌)
    (f f' g g' k k' : ℕ → ℕ) (hf : ∀ x ≤ n, f x = f' x) (hg : ∀ x ≤ n, g x = g' x)
    (hk : ∀ x ≤ n, k x = k' x) :
    tripleTerm R (n := n) a b c f g k = tripleTerm R a b c f' g' k' := by
  have e1 : (fun x => f (min x n)) = fun x => f' (min x n) :=
    funext fun x => hf _ (min_le_right _ _)
  have e2 : (fun x => g (min x n)) = fun x => g' (min x n) :=
    funext fun x => hg _ (min_le_right _ _)
  have e3 : (fun x => k (min x n)) = fun x => k' (min x n) :=
    funext fun x => hk _ (min_le_right _ _)
  unfold tripleTerm
  by_cases h : Monotone (fun x => f (min x n)) ∧ Monotone (fun x => g (min x n)) ∧
      Monotone (fun x => k (min x n))
  · rw [dif_pos h, dif_pos (e1 ▸ e2 ▸ e3 ▸ h)]
    simp only [e1, e2, e3]
  · rw [dif_neg h, dif_neg (e1 ▸ e2 ▸ e3 ▸ h)]

/-- The triple product along monotone functions. -/
theorem tripleTerm_eq {n p q r : ℕ} (a : (TopCat.toSSet.obj (TopCat.of G)) _⦋p⦌)
    (b : (TopCat.toSSet.obj (TopCat.of G)) _⦋q⦌) (c : (TopCat.toSSet.obj (TopCat.of G)) _⦋r⦌)
    {f f' g g' k k' : ℕ → ℕ} (hf : Monotone f) (hg : Monotone g) (hk : Monotone k)
    (hf' : Monotone f') (hg' : Monotone g') (hk' : Monotone k')
    (ef : ∀ x ≤ n, min (f x) p = min (f' x) p) (eg : ∀ x ≤ n, min (g x) q = min (g' x) q)
    (ek : ∀ x ≤ n, min (k x) r = min (k' x) r) :
    TopCat.simplexChain R (simplexMul (simplexMul
      ((TopCat.toSSet.obj (TopCat.of G)).map (gop n p f hf).op a)
      ((TopCat.toSSet.obj (TopCat.of G)).map (gop n q g hg).op b))
      ((TopCat.toSSet.obj (TopCat.of G)).map (gop n r k hk).op c)) =
      tripleTerm R a b c f' g' k' := by
  have hc : ∀ {u : ℕ → ℕ}, Monotone u → Monotone fun x => u (min x n) :=
    fun hu => hu.comp fun _ _ h => min_le_min_right n h
  rw [tripleTerm, dif_pos ⟨hc hf', hc hg', hc hk'⟩,
    gop_ext hf (hc hf') (fun x hx => by rw [min_eq_left hx]; exact ef x hx),
    gop_ext hg (hc hg') (fun x hx => by rw [min_eq_left hx]; exact eg x hx),
    gop_ext hk (hc hk') (fun x hx => by rw [min_eq_left hx]; exact ek x hx)]

/-- The product is associative on simplices. -/
theorem shuffleProduct_assoc_apply {p q r n : ℕ} (h : p + q + r = n) (h' : p + (q + r) = n)
    (a : (TopCat.toSSet.obj (TopCat.of G)) _⦋p⦌) (b : (TopCat.toSSet.obj (TopCat.of G)) _⦋q⦌)
    (c : (TopCat.toSSet.obj (TopCat.of G)) _⦋r⦌) :
    degreeMul (shuffleProduct R G) h
        (degreeMul (shuffleProduct R G) rfl (TopCat.simplexChain R a) (TopCat.simplexChain R b))
        (TopCat.simplexChain R c) =
      degreeMul (shuffleProduct R G) h' (TopCat.simplexChain R a)
        (degreeMul (shuffleProduct R G) rfl (TopCat.simplexChain R b)
          (TopCat.simplexChain R c)) := by
  rw [shuffleProduct_apply R (rfl : p + q = p + q) a b,
    shuffleProduct_apply R (rfl : q + r = q + r) b c]
  change degreeMulₗ R (shuffleProduct R G) h (∑ S ∈ _, _) (TopCat.simplexChain R c) =
    degreeMulₗ R (shuffleProduct R G) h' (TopCat.simplexChain R a) (∑ S ∈ _, _)
  simp only [map_sum, map_zsmul, LinearMap.sum_apply, LinearMap.smul_apply]
  have eL : ∀ T, degreeMulₗ R (shuffleProduct R G) h (productTerm R a b T)
      (TopCat.simplexChain R c) =
      ∑ S ∈ (Finset.range n).powersetCard (p + q),
        EZ.sgn (p + q) S • productTerm R _ c S := fun T => shuffleProduct_apply R h _ c
  have eR : ∀ U, degreeMulₗ R (shuffleProduct R G) h' (TopCat.simplexChain R a)
      (productTerm R b c U) =
      ∑ A ∈ (Finset.range n).powersetCard p,
        EZ.sgn p A • productTerm R a _ A := fun U => shuffleProduct_apply R h' a _
  simp only [eL, eR, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm, Finset.sum_comm (t := (Finset.range n).powersetCard p)]
  have key := Shuffle.sum_pairs_eq (p := p) (q := q) h (tripleTerm R (n := n) a b c)
    (tripleTerm_congr R a b c)
  refine Eq.trans ?_ (key.trans ?_)
  · refine Finset.sum_congr rfl fun S hS => Finset.sum_congr rfl fun T hT => ?_
    congr 1
    · exact mul_comm _ _
    have hS' := Finset.mem_powersetCard.1 hS
    have hT' := Finset.mem_powersetCard.1 hT
    rw [productTerm, simplexMul_map, map_map_gop, map_map_gop]
    refine tripleTerm_eq R a b c _ _ _ ((EZ.lv_mono T).comp (EZ.lv_mono S))
      ((EZ.bmono T).comp (EZ.lv_mono S)) (EZ.bmono S) (fun x _ => ?_) (fun x _ => ?_)
      fun _ _ => rfl
    all_goals
      have := EZ.lv_le_card S x
      rw [min_eq_left (a := EZ.lv S x) (by omega)]
  · refine Finset.sum_congr rfl fun A hA => Finset.sum_congr rfl fun U hU => ?_
    congr 1
    · exact mul_comm _ _
    have hA' := Finset.mem_powersetCard.1 hA
    rw [productTerm, simplexMul_map, map_map_gop, map_map_gop, ← simplexMul_assoc]
    refine (tripleTerm_eq R a b c _ _ _ (EZ.lv_mono A)
      ((EZ.lv_mono U).comp (EZ.bmono A)) ((EZ.bmono U).comp (EZ.bmono A))
      (fun _ _ => rfl) (fun x hx => ?_) fun x hx => ?_).symm
    all_goals
      have h2 : x - EZ.lv A x ≤ q + r := by
        have := EZ.lv_le_add A hx
        rw [EZ.lv_of_subset hA'.1 le_rfl, hA'.2] at this
        omega
      simp only [Function.comp_apply]
      rw [min_eq_left (a := x - EZ.lv A x) h2]

/-- The product is associative. -/
theorem shuffleProduct_assoc :
    (shuffleProduct R G ▷ _) ≫ shuffleProduct R G =
      (α_ _ _ _).hom ≫ (_ ◁ shuffleProduct R G) ≫ shuffleProduct R G := by
  refine mul_assoc_of_apply (shuffleProduct R G) fun {p q r n} h h' x y z => ?_
  revert x y z
  suffices H : ∀ a b c, degreeMul (shuffleProduct R G) h
      (degreeMul (shuffleProduct R G) rfl (TopCat.simplexChain R (X := TopCat.of G) (n := p) a)
        (TopCat.simplexChain R (n := q) b)) (TopCat.simplexChain R (n := r) c) = _ by
    intro x y z
    let L : _ →ₗ[R] _ →ₗ[R] _ →ₗ[R] _ :=
      (degreeMulₗ R (shuffleProduct R G) rfl).compr₂ (degreeMulₗ R (shuffleProduct R G) h)
    let R' : _ →ₗ[R] _ →ₗ[R] _ →ₗ[R] _ :=
      (LinearMap.llcomp R _ _ _).flip (degreeMulₗ R (shuffleProduct R G) (rfl : q + r = q + r))
        ∘ₗ (LinearMap.llcomp R _ _ _) ∘ₗ degreeMulₗ R (shuffleProduct R G) h'
    have e : L = R' := singularChain_ext R fun a => singularChain_ext R fun b =>
      singularChain_ext R fun c => H a b c
    exact congr($e x y z)
  exact fun a b c => shuffleProduct_assoc_apply R h h' a b c

/-- The chain of the point at `1`. -/
def oneChain (G : Type u) [TopologicalSpace G] [Monoid G] :
    ((TopCat.singularChainComplex R).obj (TopCat.of G)).X 0 :=
  TopCat.simplexChain R (oneSimplex G 0)

/-- The point at `1` is a left unit on chains. -/
theorem shuffleProduct_one_mul :
    unitHom (oneChain R G) ▷ _ ≫ shuffleProduct R G = (λ_ _).hom := by
  refine one_mul_of_apply (shuffleProduct R G) _ fun {n} h x => ?_
  suffices e : degreeMulₗ R (shuffleProduct R G) h (oneChain R G) = LinearMap.id from congr($e x)
  refine singularChain_ext R fun τ => ?_
  refine (shuffleProduct_apply R h (oneSimplex G 0) τ).trans ?_
  rw [Finset.powersetCard_zero, Finset.sum_singleton]
  simp only [EZ.sgn, Finset.sum_empty, Finset.range_zero, add_zero, pow_zero, one_smul,
    LinearMap.id_apply, productTerm]
  congr 1
  rw [gop_ext (EZ.bmono ∅) monotone_id (fun x _ => by simp [EZ.lv]), show
    gop n n id monotone_id = 𝟙 _ from gop_id n]
  simp only [op_id, Functor.map_id_apply]
  exact oneSimplex_simplexMul τ

/-- The point at `1` is a right unit on chains. -/
theorem shuffleProduct_mul_one :
    _ ◁ unitHom (oneChain R G) ≫ shuffleProduct R G = (ρ_ _).hom := by
  refine mul_one_of_apply (shuffleProduct R G) _ fun {n} h x => ?_
  suffices e : (degreeMulₗ R (shuffleProduct R G) h).flip (oneChain R G) = LinearMap.id from
    congr($e x)
  refine singularChain_ext R fun τ => ?_
  refine (shuffleProduct_apply R h τ (oneSimplex G 0)).trans ?_
  rw [show (Finset.range n).powersetCard n = {Finset.range n} by
      simpa using Finset.powersetCard_self (Finset.range n), Finset.sum_singleton]
  have hs : EZ.sgn n (Finset.range n) = 1 := by
    rw [EZ.sgn, ← two_mul, pow_mul]; simp
  simp only [hs, one_smul, LinearMap.id_apply, productTerm]
  congr 1
  rw [gop_ext (EZ.lv_mono _) monotone_id (fun x hx => by
      have := EZ.lv_compl (∅ : Finset ℕ) (n := n) x hx
      simp [EZ.lv] at this ⊢
      omega), show gop n n id monotone_id = 𝟙 _ from gop_id n]
  simp only [op_id, Functor.map_id_apply]
  exact simplexMul_oneSimplex τ

/-- The **differential graded algebra of singular chains** on a topological monoid `G`: the
singular chains of `G` over `R`, multiplied by the map that the multiplication of `G` induces on
the cross product of two chains (the Pontryagin product), with the point at `1` as unit.  For `G`
the group `Homeo(X) = Homeo(X → X)` of homeomorphisms fixing the boundary, or its opposite monoid,
this is `C_*(Homeo(X))` with a composition product; chains on `Homeo(X → Y)` for different
manifolds are not treated.

See more: morrison-walker-blob-complex p.40
Convention: stated for every topological monoid `G`; shuffle cross product. `G = (Homeo_∂ X)ᵐᵒᵖ` gives the source's `μ` (first chain acts first); `G = Homeo_∂ X` lets `h` act first in `g * h`, as a left action needs: `μ` with its factors exchanged, with Koszul sign; `Homeo(X → Y)` is not treated. -/
def chainAlgebra (R : Type u) [CommRing R] (G : Type u) [TopologicalSpace G] [Monoid G]
    [ContinuousMul G] : Mon (ChainComplex (ModuleCat.{u} R) ℕ) :=
  @Mon.mk _ _ _ ((TopCat.singularChainComplex R).obj (TopCat.of G))
    { one := unitHom (oneChain R G)
      mul := shuffleProduct R G
      one_mul := shuffleProduct_one_mul R
      mul_one := shuffleProduct_mul_one R
      mul_assoc := shuffleProduct_assoc R }

end ChainFactorization
