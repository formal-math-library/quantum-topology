import Canon.Lemmas.ComplementaryLemmas.EilenbergZilber.Comparison
import Canon.Lemmas.ComplementaryLemmas.EilenbergZilber.Contraction
import Canon.Lemmas.StatementNotions.ChainPairing.Contractible

/-!
# Chains of products as functors

The chains on a product of simplicial sets and the tensor product of the chains are complexes of
functors of the two factors.  Both are free on products of simplices and exact there.

## Main definitions and results

* `ComplementaryLemmas.EilenbergZilber.functorComplex`: a functor to complexes as a complex of functors.
* `ComplementaryLemmas.EilenbergZilber.IsFreeOnModels`: the lifting property of functors that are free on
  products of simplices.
-/

open CategoryTheory Limits Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open StatementNotions.ChainPairing ChainFactorization FieldTheoryResults.BlobAction

universe u

noncomputable section

namespace ComplementaryLemmas.EilenbergZilber

/-- A functor to chain complexes as a chain complex of functors. -/
def functorComplex {T V : Type*} [Category T] [Category V] [Preadditive V]
    (K : T ⥤ ChainComplex V ℕ) : ChainComplex (T ⥤ V) ℕ where
  X n := K ⋙ HomologicalComplex.eval V _ n
  d i j :=
    { app := fun t => (K.obj t).d i j
      naturality := fun _ _ f => (K.map f).comm i j }
  shape i j h := by
    ext t
    exact (K.obj t).shape i j h
  d_comp_d' i j k _ _ := by
    ext t
    exact (K.obj t).d_comp_d i j k

variable (R : Type u) [CommRing R]

/-- The chains on a simplicial set. -/
abbrev chains : SSet.{u} ⥤ ChainComplex (ModuleCat.{u} R) ℕ :=
  (SSet.chainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)

/-- The chains on the product of two simplicial sets. -/
def prodChains : SSet.{u} × SSet.{u} ⥤ ChainComplex (ModuleCat.{u} R) ℕ :=
  MonoidalCategory.tensor SSet.{u} ⋙ chains R

/-- The tensor product of the chains on two simplicial sets. -/
def tensorChains : SSet.{u} × SSet.{u} ⥤ ChainComplex (ModuleCat.{u} R) ℕ :=
  (chains R).prod (chains R) ⋙ MonoidalCategory.tensor _

variable {R}

/-- A functor of two simplicial sets with values in modules. -/
abbrev BiFunctor (R : Type u) [CommRing R] := SSet.{u} × SSet.{u} ⥤ ModuleCat.{u} R

/-- Two successive natural maps are exact on products of simplices. -/
def IsExactOnModels {A B D : BiFunctor R} (a : A ⟶ B) (b : B ⟶ D) : Prop :=
  ∀ (p q : ℕ) (y : B.obj (Δ[p], Δ[q])), b.app _ y = 0 → ∃ x, a.app _ x = y

/-- Natural maps out of a functor lift along maps that are exact on products of simplices. -/
def IsFreeOnModels (F : BiFunctor R) : Prop :=
  ∀ ⦃A B D : BiFunctor R⦄ (a : A ⟶ B) (b : B ⟶ D), IsExactOnModels a b →
    ∀ f : F ⟶ B, f ≫ b = 0 → ∃ g : F ⟶ A, g ≫ a = f

/-- The maps from a product of simplices that a pair of simplices represents. -/
def classify {K L : SSet.{u}} {p q : ℕ} (s : K _⦋p⦌) (t : L _⦋q⦌) :
    ((Δ[p], Δ[q]) : SSet.{u} × SSet.{u}) ⟶ (K, L) :=
  Prod.mkHom (SSet.yonedaEquiv.symm s) (SSet.yonedaEquiv.symm t)

/-- Representing maps are natural. -/
theorem classify_comp {K L K' L' : SSet.{u}} {p q : ℕ} (s : K _⦋p⦌) (t : L _⦋q⦌)
    (φ : ((K, L) : SSet.{u} × SSet.{u}) ⟶ (K', L')) :
    classify s t ≫ φ = classify (φ.1.app _ s) (φ.2.app _ t) :=
  Prod.ext (SSet.yonedaEquiv_symm_comp _ _) (SSet.yonedaEquiv_symm_comp _ _)

/-- The natural map out of the chains on products of an element of a module of models. -/
def prodDesc {A : BiFunctor R} {n : ℕ} (x : A.obj (Δ[n], Δ[n])) :
    prodChains R ⋙ HomologicalComplex.eval _ _ n ⟶ A where
  app T := ModuleCat.ofHom (chainLift R fun s : (T.1 ⊗ T.2) _⦋n⦌ => A.map (classify s.1 s.2) x)
  naturality T T' φ := by
    refine ModuleCat.hom_ext (chain_ext R fun s => ?_)
    refine (congrArg (chainLift R _) (chainComplexMap_simplexChain R (φ.1 ⊗ₘ φ.2) s)).trans ?_
    refine (chainLift_simplexChain R _ _).trans (Eq.trans ?_
      (congrArg (A.map φ).hom (chainLift_simplexChain R _ s)).symm)
    refine (congrArg (fun ψ => (A.map ψ).hom x) (classify_comp s.1 s.2 φ)).symm.trans ?_
    rw [A.map_comp]
    rfl

/-- The pair of the identities of a simplex. -/
def diagonalSimplex (n : ℕ) : (Δ[n] ⊗ Δ[n] : SSet.{u}) _⦋n⦌ :=
  (SSet.stdSimplex.objEquiv.symm (𝟙 _), SSet.stdSimplex.objEquiv.symm (𝟙 _))

/-- The chains on products are free on the products of a simplex with itself. -/
theorem isFreeOnModels_prodChains (n : ℕ) :
    IsFreeOnModels (prodChains R ⋙ HomologicalComplex.eval _ _ n) := by
  intro A B D a b hab f hf
  obtain ⟨x, hx⟩ := hab n n (f.app _ (simplexChain R (diagonalSimplex n)))
    (congr(ModuleCat.Hom.hom (NatTrans.app $hf (Δ[n], Δ[n])) (simplexChain R (diagonalSimplex n))))
  refine ⟨prodDesc x, ?_⟩
  ext T : 2
  refine ModuleCat.hom_ext (chain_ext R fun s => ?_)
  refine (congrArg (a.app T).hom (chainLift_simplexChain R _ s)).trans ?_
  refine (NatTrans.naturality_apply a (classify s.1 s.2) x).trans ?_
  refine (congrArg (B.map (classify s.1 s.2)) hx).trans ?_
  refine (NatTrans.naturality_apply f (classify s.1 s.2) _).symm.trans (congrArg (f.app T) ?_)
  refine (chainComplexMap_simplexChain R _ _).trans (congrArg (simplexChain R) ?_)
  exact Prod.ext (SSet.yonedaEquiv.apply_symm_apply s.1) (SSet.yonedaEquiv.apply_symm_apply s.2)

/-! ### Tensor products of chains -/

/-- The tensor product of two simplices, as a chain. -/
def tensorSimplex {K L : SSet.{u}} {p q n : ℕ} (h : p + q = n) (s : K _⦋p⦌) (t : L _⦋q⦌) :
    (tensorChains R ⋙ HomologicalComplex.eval _ _ n).obj (K, L) :=
  (HomologicalComplex.ιTensorObj ((chains R).obj K) ((chains R).obj L) p q n h).hom
    (simplexChain R s ⊗ₜ simplexChain R t)

/-- Linear maps out of the tensor product of chains are determined on pairs of simplices. -/
theorem tensorChains_ext {K L : SSet.{u}} {n : ℕ} {M : ModuleCat.{u} R}
    {f g : (tensorChains R ⋙ HomologicalComplex.eval _ _ n).obj (K, L) ⟶ M}
    (H : ∀ (p q : ℕ) (h : p + q = n) (s : K _⦋p⦌) (t : L _⦋q⦌),
      f (tensorSimplex h s t) = g (tensorSimplex h s t)) : f = g := by
  refine HomologicalComplex.mapBifunctor.hom_ext fun p q h => ?_
  refine ModuleCat.hom_ext (TensorProduct.ext (chain_ext R fun s => chain_ext R fun t => ?_))
  exact H p q h s t

/-- The image of the tensor product of two simplices. -/
theorem tensorChains_map_tensorSimplex {K L K' L' : SSet.{u}} {p q n : ℕ} (h : p + q = n)
    (s : K _⦋p⦌) (t : L _⦋q⦌) (φ : ((K, L) : SSet.{u} × SSet.{u}) ⟶ (K', L')) :
    (tensorChains R ⋙ HomologicalComplex.eval _ _ n).map φ (tensorSimplex h s t) =
      tensorSimplex h (φ.1.app _ s) (φ.2.app _ t) := by
  have e := pairing_tensorHom ((chains R).map φ.1) ((chains R).map φ.2) (𝟙 _) h
    (simplexChain R s) (simplexChain R t)
  rw [Category.comp_id] at e
  refine e.trans ?_
  exact congrArg₂ (fun a b => (HomologicalComplex.ιTensorObj ((chains R).obj K')
    ((chains R).obj L') p q n h).hom (a ⊗ₜ b)) (chainComplexMap_simplexChain R φ.1 s)
      (chainComplexMap_simplexChain R φ.2 t)

/-- The map out of the tensor product of chains of elements of the modules of models. -/
def tensorDescApp {A : BiFunctor R} {n : ℕ} (x : ∀ p q, p + q = n → A.obj (Δ[p], Δ[q]))
    (T : SSet.{u} × SSet.{u}) :
    (tensorChains R ⋙ HomologicalComplex.eval _ _ n).obj T ⟶ A.obj T :=
  HomologicalComplex.mapBifunctorDesc fun p q (h : p + q = n) =>
    ModuleCat.ofHom (TensorProduct.lift (chainLift R fun s : T.1 _⦋p⦌ =>
      chainLift R fun t : T.2 _⦋q⦌ => (A.map (classify s t)).hom (x p q h)))

/-- The value on a pair of simplices. -/
theorem tensorDescApp_tensorSimplex {A : BiFunctor R} {n : ℕ}
    (x : ∀ p q, p + q = n → A.obj (Δ[p], Δ[q])) (T : SSet.{u} × SSet.{u}) {p q : ℕ}
    (h : p + q = n) (s : T.1 _⦋p⦌) (t : T.2 _⦋q⦌) :
    tensorDescApp x T (tensorSimplex h s t) = A.map (classify s t) (x p q h) := by
  have e := congr(ModuleCat.Hom.hom $(HomologicalComplex.ι_mapBifunctorDesc
    (K₁ := (chains R).obj T.1) (K₂ := (chains R).obj T.2) (F := curriedTensor (ModuleCat.{u} R))
    (c := ComplexShape.down ℕ) (A := A.obj T) (fun p q (h : p + q = n) =>
      ModuleCat.ofHom (TensorProduct.lift (chainLift R fun s : T.1 _⦋p⦌ =>
        chainLift R fun t : T.2 _⦋q⦌ => (A.map (classify s t)).hom (x p q h)))) _ _ h)
          (simplexChain R s ⊗ₜ simplexChain R t))
  refine e.trans ((TensorProduct.lift.tmul _ _).trans ?_)
  rw [chainLift_simplexChain, chainLift_simplexChain]

/-- The natural map out of the tensor product of chains of elements of the modules of models. -/
def tensorDesc {A : BiFunctor R} {n : ℕ} (x : ∀ p q, p + q = n → A.obj (Δ[p], Δ[q])) :
    tensorChains R ⋙ HomologicalComplex.eval _ _ n ⟶ A where
  app := tensorDescApp x
  naturality T T' φ := by
    refine tensorChains_ext fun p q h s t => ?_
    refine (congrArg (tensorDescApp x T') (tensorChains_map_tensorSimplex h s t φ)).trans ?_
    refine (tensorDescApp_tensorSimplex x T' h _ _).trans (Eq.trans ?_
      (congrArg (A.map φ) (tensorDescApp_tensorSimplex x T h s t)).symm)
    refine (congrArg (fun ψ => (A.map ψ).hom (x p q h)) (classify_comp s t φ)).symm.trans ?_
    rw [A.map_comp]
    rfl

/-- The tensor product of chains is free on products of simplices. -/
theorem isFreeOnModels_tensorChains (n : ℕ) :
    IsFreeOnModels (tensorChains R ⋙ HomologicalComplex.eval _ _ n) := by
  intro A B D a b hab f hf
  choose x hx using fun (p q : ℕ) (h : p + q = n) => hab p q
    (f.app (Δ[p], Δ[q]) (tensorSimplex h (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋p⦌))
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋q⦌))))
    (congr(ModuleCat.Hom.hom (NatTrans.app $hf (Δ[p], Δ[q])) (tensorSimplex h
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋p⦌)) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋q⦌)))))
  refine ⟨tensorDesc x, ?_⟩
  ext T : 2
  refine tensorChains_ext fun p q h s t => ?_
  refine (congrArg (a.app T).hom (tensorDescApp_tensorSimplex x T h s t)).trans ?_
  refine (NatTrans.naturality_apply a (classify s t) (x p q h)).trans ?_
  refine (congrArg (B.map (classify s t)) (hx p q h)).trans ?_
  refine (NatTrans.naturality_apply f (classify s t) _).symm.trans (congrArg (f.app T) ?_)
  refine (tensorChains_map_tensorSimplex h _ _ (classify s t)).trans ?_
  exact congrArg₂ (tensorSimplex h) (SSet.yonedaEquiv.apply_symm_apply s)
    (SSet.yonedaEquiv.apply_symm_apply t)

end ComplementaryLemmas.EilenbergZilber
