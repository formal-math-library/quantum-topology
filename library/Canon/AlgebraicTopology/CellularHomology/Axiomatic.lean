import Canon.AlgebraicTopology.CellularHomology.Basic
import Canon.AlgebraicTopology.HomologyTheory.Reduced
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.AlgebraicTopology.EilenbergSteenrod
import Mathlib.AlgebraicTopology.SingularHomology.Basic

open CategoryTheory Limits Opposite Topology TopPair
open scoped TensorProduct

universe u

noncomputable section

/-- The inclusion `s ↪ t` of subspaces `s ⊆ t` of a space, as a morphism of `TopCat`.
See more: May, A Concise Course in Algebraic Topology, §15.2, unnumbered, prose.
Catalogue: ht-con-chain-complex-c-x-derived-from-an-ordinary-homology-theory. -/
def TopCat.subsetInclusion {X : Type u} [TopologicalSpace X] {s t : Set X} (h : s ≤ t) :
    TopCat.of s ⟶ TopCat.of t :=
  TopCat.ofHom ⟨Set.inclusion h, continuous_inclusion h⟩

/-- The pair `(Fₙ, Fₙ₋₁)` of a filtration `F` of a space by subspaces, indexed by `ℤ`.
See more: May, A Concise Course in Algebraic Topology, §15.2, unnumbered, prose.
Catalogue: ht-con-chain-complex-c-x-derived-from-an-ordinary-homology-theory. -/
abbrev TopPair.ofFiltration {X : Type u} [TopologicalSpace X] (F : ℤ →o Set X)
    (n : ℤ) : TopPair.{u} where
  left := TopCat.of (F (n - 1))
  right := TopCat.of (F n)
  hom := TopCat.subsetInclusion (F.monotone (by omega : n - 1 ≤ n))
  prop := Topology.IsEmbedding.inclusion (F.monotone (by omega : n - 1 ≤ n))

/-- The map of pairs `(Gₙ, Gₙ₋₁) → (Fₙ, Fₙ₋₁)` of filtrations with `Gₙ ⊆ Fₙ` for all `n`.
See more: May, A Concise Course in Algebraic Topology, §19.5, unnumbered, prose.
Catalogue: ht-def-reduced-cellular-cochains. -/
def TopPair.ofFiltrationMap {X : Type u} [TopologicalSpace X] {F G : ℤ →o Set X}
    (h : ∀ n, G n ≤ F n) (n : ℤ) : ofFiltration G n ⟶ ofFiltration F n :=
  TopPair.ofHom (TopCat.subsetInclusion (h n)) (TopCat.subsetInclusion (h (n - 1))) (by ext; rfl)

namespace Topology.CWComplex

variable {X : Type u} [TopologicalSpace X] [T2Space X]

/-- The skeletal filtration `n ↦ Xⁿ` of a CW complex `K`, indexed by `ℤ`: `Xⁿ` is the union of the
closed cells of dimension `≤ n` (Mathlib's `skeletonLT K (n + 1)`), and `Xⁿ = ∅` for `n < 0`.
See more: May, A Concise Course in Algebraic Topology, §15.2, unnumbered, prose.
Catalogue: ht-con-chain-complex-c-x-derived-from-an-ordinary-homology-theory. -/
def skeletalFiltration (K : Set X) [CWComplex K] : ℤ →o Set X where
  toFun n := (RelCWComplex.skeletonLT K ((n + 1).toNat : ℕ∞) : Set X)
  monotone' _ _ h := RelCWComplex.skeletonLT_mono (by norm_cast; omega)

/-- The filtration `n ↦ A ∩ Xⁿ` of `A ⊆ X`; for a subcomplex `A` these are the skeleta of `A`.
See more: May, A Concise Course in Algebraic Topology, §19.5, unnumbered, prose.
Catalogue: ht-def-reduced-cellular-cochains. -/
def subspaceFiltration (K : Set X) [CWComplex K] (A : Set X) : ℤ →o Set X where
  toFun n := A ∩ skeletalFiltration K n
  monotone' _ _ h := Set.inter_subset_inter_right A ((skeletalFiltration K).monotone h)

end Topology.CWComplex

namespace TopPair.HomologyPretheory

variable {C : Type*} [Category C] [HasZeroMorphisms C]
  (HP : HomologyPretheory.{u} C (ComplexShape.down ℤ))
  {X : Type u} [TopologicalSpace X] [T2Space X] (K : Set X) [CWComplex K]

/-- The chain complex `C_*(X)` of a CW complex from a homology pretheory `H`:
`C_n(X) = H_n(Xⁿ, Xⁿ⁻¹)`, and `d : C_{n+1} → C_n` the composite
`H_{n+1}(Xⁿ⁺¹, Xⁿ) →∂ H_n(Xⁿ) → H_n(Xⁿ, Xⁿ⁻¹)`. Mathlib's pretheory has no exactness axiom: `hd`
(`Hᵢ(Xⁱ) → Hᵢ(Xⁱ, Xⁱ⁻¹) →∂` vanishes, true in any theory) gives `d ∘ d = 0`. No dimension axiom.
See more: May, A Concise Course in Algebraic Topology, §15.2, unnumbered, prose.
Catalogue: ht-con-chain-complex-c-x-derived-from-an-ordinary-homology-theory. -/
def cellularChainComplex
    (hd : ∀ i k : ℤ, (HP.Hₚ i).map (TopPair.j (ofFiltration (CWComplex.skeletalFiltration K) i)) ≫
      (HP.δ i k).app (ofFiltration (CWComplex.skeletalFiltration K) i) = 0) :
    ChainComplex C ℤ :=
  ChainComplex.of (fun n => (HP.Hₚ n).obj (ofFiltration (CWComplex.skeletalFiltration K) n))
    (fun n => (HP.δ (n + 1) n ≫ Functor.whiskerLeft proj₂ (HP.iso n).hom).app
        (ofFiltration (CWComplex.skeletalFiltration K) (n + 1)) ≫
      (HP.Hₚ n).map (incl.map (TopCat.subsetInclusion
        ((CWComplex.skeletalFiltration K).monotone (by omega : n + 1 - 1 ≤ n))) ≫
          TopPair.j (ofFiltration (CWComplex.skeletalFiltration K) n)))
    fun n => by
      have key : ∀ {W Y₁ Y₂ Z V : C} (a : W ⟶ Y₁) (b : Y₁ ⟶ Y₂) (c : Y₂ ⟶ Z) (e : Z ⟶ V),
          b ≫ c = 0 → (a ≫ b) ≫ c ≫ e = 0 := fun a b c e h => by
        rw [Category.assoc, reassoc_of% h, zero_comp, comp_zero]
      exact key _ _ _ _ (by rw [Functor.map_comp, NatTrans.comp_app, Category.assoc,
        reassoc_of% (hd (n + 1) n), zero_comp, comp_zero])

end TopPair.HomologyPretheory

namespace CohomologyTheory

variable (T : CohomologyTheory.{u}) {X : Type u} [TopologicalSpace X]

/-- The cochain complex of a filtration `F`: `Cⁿ = Aⁿ(Fₙ, Fₙ₋₁)`, `d` the composite
`Aⁿ(Fₙ, Fₙ₋₁) → Aⁿ(Fₙ) →δ Aⁿ⁺¹(Fₙ₊₁, Fₙ)` with no sign; `d ∘ d = 0` by exactness of `(Fₙ₊₁, Fₙ)`.
See more: May, A Concise Course in Algebraic Topology, §19.5, unnumbered, prose.
Catalogue: ht-def-cellular-cochain-complex-2. -/
def filtrationCochainComplex (F : ℤ →o Set X) : CochainComplex AddCommGrpCat.{u} ℤ :=
  CochainComplex.of (fun n => (T.A n).obj (op (ofFiltration F n)))
    (fun n => (T.A n).map (incl.map (TopCat.subsetInclusion
        (F.monotone (by omega : n + 1 - 1 ≤ n))) ≫ TopPair.j (ofFiltration F n)).op ≫
      (T.δ n).app (op (ofFiltration F (n + 1))))
    fun n => by
      have key : ∀ {W Y₁ Y₂ Z V : AddCommGrpCat.{u}} (a : W ⟶ Y₁) (b : Y₁ ⟶ Y₂) (c : Y₂ ⟶ Z)
          (e : Z ⟶ V), b ≫ c = 0 → (a ≫ b) ≫ c ≫ e = 0 := fun a b c e h => by
        rw [Category.assoc, reassoc_of% h, zero_comp, comp_zero]
      have h : (T.δ n).app (op (ofFiltration F (n + 1))) ≫
          (T.A (n + 1)).map (TopPair.j (ofFiltration F (n + 1))).op = 0 := by
        ext x; simpa using (T.exact_right n _).apply_apply_eq_zero x
      have h2 : (T.δ n).app (op (ofFiltration F (n + 1))) ≫ (T.A (n + 1)).map (incl.map
          (TopCat.subsetInclusion (F.monotone (by omega : n + 1 + 1 - 1 ≤ n + 1))) ≫
            TopPair.j (ofFiltration F (n + 1))).op = 0 := by
        rw [op_comp, Functor.map_comp, ← Category.assoc, h, zero_comp]
      exact key _ _ _ _ h2

/-- The cochains `Cⁿ(X) = Aⁿ(Xⁿ, Xⁿ⁻¹)` of a CW complex `K` from a cohomology theory `A` (with the
coefficients of `A`), with `d : Cⁿ → Cⁿ⁺¹` the composite `Aⁿ(Xⁿ, Xⁿ⁻¹) → Aⁿ(Xⁿ) →δ Aⁿ⁺¹(Xⁿ⁺¹, Xⁿ)`.
See more: May, A Concise Course in Algebraic Topology, §19.5, unnumbered, prose.
Catalogue: ht-def-cellular-cochain-complex-2. -/
abbrev cellularCochainComplex [T2Space X] (K : Set X) [CWComplex K] :
    CochainComplex AddCommGrpCat.{u} ℤ :=
  T.filtrationCochainComplex (CWComplex.skeletalFiltration K)

/-- The cochain map `C^*(F) → C^*(G)` induced by the maps of pairs `(Gₙ, Gₙ₋₁) → (Fₙ, Fₙ₋₁)`.
See more: May, A Concise Course in Algebraic Topology, §19.5, unnumbered, prose.
Catalogue: ht-def-reduced-cellular-cochains. -/
def filtrationCochainMap {F G : ℤ →o Set X} (h : ∀ n, G n ≤ F n) :
    T.filtrationCochainComplex F ⟶ T.filtrationCochainComplex G :=
  CochainComplex.ofHom (fun n => (T.A n).map (ofFiltrationMap h n).op) fun n => by
    have key : ∀ {a b c d e f : AddCommGrpCat.{u}} (fm : a ⟶ b) (MG : b ⟶ c) (δG : c ⟶ e)
        (MF : a ⟶ d) (N : d ⟶ c) (δF : d ⟶ f) (fm' : f ⟶ e), fm ≫ MG = MF ≫ N →
        N ≫ δG = δF ≫ fm' → fm ≫ MG ≫ δG = (MF ≫ δF) ≫ fm' := fun _ _ _ _ _ _ _ hE hN => by
      rw [← Category.assoc, hE, Category.assoc, hN, Category.assoc]
    simp only [filtrationCochainComplex, CochainComplex.of, CochainComplex.of_d]
    refine key _ _ _ _ _ _ _ ?_ ((T.δ n).naturality (ofFiltrationMap h (n + 1)).op)
    rw [← Functor.map_comp, ← op_comp,
      show (incl.map (TopCat.subsetInclusion (G.monotone (by omega : n + 1 - 1 ≤ n))) ≫
          TopPair.j (ofFiltration G n)) ≫ ofFiltrationMap h n =
        incl.map (proj₂.map (ofFiltrationMap h (n + 1))) ≫
          incl.map (TopCat.subsetInclusion (F.monotone (by omega : n + 1 - 1 ≤ n))) ≫
            TopPair.j (ofFiltration F n) from
        MorphismProperty.Arrow.Hom.ext (TopCat.isInitialPEmpty.hom_ext _ _) (by ext; rfl)]
    exact (congrArg (T.A n).map op_comp).trans ((T.A n).map_comp _ _)

variable [T2Space X] (K : Set X) [CWComplex K]

/-- The restriction `C^*(X) → C^*(A)` along the maps of pairs `(A ∩ Xⁿ, A ∩ Xⁿ⁻¹) → (Xⁿ, Xⁿ⁻¹)`.
See more: May, A Concise Course in Algebraic Topology, §19.5, unnumbered, prose.
Catalogue: ht-def-reduced-cellular-cochains. -/
def restrictionCochainMap (A : Set X) :
    T.cellularCochainComplex K ⟶ T.filtrationCochainComplex (CWComplex.subspaceFiltration K A) :=
  T.filtrationCochainMap fun _ => Set.inter_subset_right

/-- The relative cochains `C^*(X, A) = ker(C^*(X) → C^*(A))` of a CW pair (`A` a subcomplex).
See more: May, A Concise Course in Algebraic Topology, §19.5, unnumbered, prose.
Catalogue: ht-def-reduced-cellular-cochains. -/
def relativeCellularCochains (A : RelCWComplex.Subcomplex K) : CochainComplex AddCommGrpCat.{u} ℤ :=
  kernel (T.restrictionCochainMap K A)

/-- The reduced cochains `C̃^*(X) = ker(C^*(X) → C^*(∗))` of a CW complex based at a vertex `x₀`.
See more: May, A Concise Course in Algebraic Topology, §19.5, unnumbered, prose.
Catalogue: ht-def-reduced-cellular-cochains. -/
def reducedCellularCochains (x₀ : CWComplex.skeletalFiltration K 0) :
    CochainComplex AddCommGrpCat.{u} ℤ :=
  kernel (T.restrictionCochainMap K {x₀.1})

end CohomologyTheory

/-- `{A, B}` is an *excisive couple* when `S_*(A) + S_*(B) ⊆ S_*(A ∪ B)`, the image of
`S_*(A) ⊕ S_*(B)` in Mathlib's integral singular chains, is a quasi-isomorphism (equivalently).
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Definition 3.22.
See more: Friedl, Algebraic Topology I–VI (lecture notes), §74.4, Definition (3)–(4); Sossinsky,
Topology-2.
Catalogue: ht-def-excisive-couple. -/
def TopCat.IsExcisiveCouple {X : Type u} [TopologicalSpace X] (A B : Set X) : Prop :=
  let S := (AlgebraicTopology.singularChainComplexFunctor AddCommGrpCat.{u}).obj
    (AddCommGrpCat.of (ULift.{u} ℤ))
  QuasiIso (image.ι (biprod.desc
    (S.map (TopCat.subsetInclusion (s := A) (t := A ∪ B) Set.subset_union_left))
    (S.map (TopCat.subsetInclusion (s := B) (t := A ∪ B) Set.subset_union_right))))

/-- The cellular cup product `(α ∪ β)(z) = Σ α(xᵢ)·β(yᵢ)`, `Σ xᵢ ⊗ yᵢ` the `(p, q)`-component of
`D z`, `α ∈ Hom(C_p, R)`, `β ∈ Hom(C_q, R)`; `C` is the cellular chain complex and `D` the chain map
of a cellular approximation of the diagonal followed by `C(X × X) ≅ C(X) ⊗ C(X)`. No sign.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, p. 68.
See more: Rognes, Lecture Notes on Algebraic Topology II (2012), §4.1, after Theorem 4.1.5; Lück, A
Basic Introduction to Surgery Theory; May, A Concise Course in Algebraic Topology.
Catalogue: ht-def-cup-product-on-cellular-cohomology. -/
def ChainComplex.cellularCup {R : Type u} [CommRing R] (C : ChainComplex (ModuleCat.{u} R) ℤ)
    (D : C ⟶ HomologicalComplex.tensorObj C C) {p q n : ℤ} (h : p + q = n) :
    (C.X p →ₗ[R] R) →ₗ[R] (C.X q →ₗ[R] R) →ₗ[R] C.X n →ₗ[R] R :=
  (TensorProduct.mapBilinear (RingHom.id R) (C.X p) (C.X q) R R).compr₂
    (LinearMap.lcomp R R ((C.tensorObjProj C p q n h).hom ∘ₗ (D.f n).hom) ∘ₗ
      LinearMap.llcomp R (C.X p ⊗[R] C.X q) (R ⊗[R] R) R (LinearMap.mul' R R))
