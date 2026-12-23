import Canon.DerivedGeometry.AmpleSheaf
import Canon.Lemmas.DerivedGeometry.FamilyTupleLocalization
import Canon.Lemmas.DerivedGeometry.SchemeLineBundles.SheafFunctor

/-!
# The sheaves of tuples of complexes and their tensor products

A functor from tuples of K-flat complexes on a scheme to quasi-coherent sheaves on its stack takes
universal multilinear maps to tensor products.

## Main definitions and results

* `DerivedGeometry.tupleSheaf`, `DerivedGeometry.tupleSheafEdge`: objects and edges of sheaves;
* `DerivedGeometry.IsSheafFunctor.isTensorOf`: tensor products.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  InfinityCat InfinityCat.RelativeLocalization SSet

noncomputable section

namespace DerivedGeometry

open Scheme (KFlatTuple)

section Fibre

variable {k : Type u} [CommRing k] {P : ObjectProperty (Over (Spec (CommRingCat.of k)))}
  {X : P.FullSubcategory} {m n : ℕ}

/-- A tuple of complexes on a scheme, as an object over the scheme. -/
abbrev overScheme (K : Fin n → (Scheme.isKFlatQuasicoherent X.obj.left).FullSubcategory) :
    FamilyFibre (KFlatTuple.proj.{u} (P := P)) X :=
  ⟨⟨X, n, K⟩, rfl⟩

variable {K : Fin n → (Scheme.isKFlatQuasicoherent X.obj.left).FullSubcategory}
  {L : Fin m → (Scheme.isKFlatQuasicoherent X.obj.left).FullSubcategory}

/-- A map of tuples over the identity of the scheme. -/
def overSchemeHom (f : (⟨X, n, K⟩ : KFlatTuple P) ⟶ ⟨X, m, L⟩) (hf : f.base = 𝟙 X.obj) :
    overScheme K ⟶ overScheme L :=
  ⟨f, isHomLift_fst_of_eq f rfl rfl (congrArg (fun g : X.obj ⟶ X.obj =>
    (ObjectProperty.homMk g : X ⟶ X).op) hf)⟩

end Fibre

variable {k : Type u} [Field k] [CharZero k]
  {c : CocartesianLifts (KFlatTuple.proj (P := qcsSchemes k))} {X : (qcsSchemes k).FullSubcategory}
  {Z : Prestack k} {s : nerve ((Scheme.schemePoints (CommRingCat.of k)).obj X.obj).Elements ⟶
    (Prestack.dgPoints Z : SSet.{u + 1})}
  (Λ : kFlatFibre X ⟶ (Prestack.QCohTensor Z : SSet.{u + 1}))

/-- The functor of sheaves on the category of tuples on the scheme. -/
abbrev tupleSheaves : nerve (FamilyFibre (KFlatTuple.proj.{u} (P := qcsSchemes k)) X) ⟶
    (Prestack.QCohTensor Z : SSet.{u + 1}) :=
  (nerveFamilyFibreIso _ X).hom ≫ Λ

variable {m n : ℕ}

/-- The sheaves of a tuple of complexes. -/
abbrev tupleSheaf (K : Fin n → (Scheme.isKFlatQuasicoherent X.obj.left).FullSubcategory) :
    (Prestack.QCohTensor Z : SSet.{u + 1}) _⦋0⦌ :=
  (tupleSheaves Λ).app _ (nerveEquiv.symm (overScheme K))

variable {K : Fin n → (Scheme.isKFlatQuasicoherent X.obj.left).FullSubcategory}
  {L : Fin m → (Scheme.isKFlatQuasicoherent X.obj.left).FullSubcategory}

/-- The edge of sheaves of a map of tuples. -/
abbrev tupleSheafEdge (f : (⟨X, n, K⟩ : KFlatTuple (qcsSchemes k)) ⟶ ⟨X, m, L⟩)
    (hf : f.base = 𝟙 X.obj) : SSet.Edge (tupleSheaf Λ K) (tupleSheaf Λ L) :=
  (nerve.edgeMk (overSchemeHom f hf)).map (tupleSheaves Λ)

variable {Λ} (h : IsSheafFunctor c X s Λ)

include h

/-- The edge of a map of tuples lies over its map of positions. -/
theorem IsSheafFunctor.proj_tupleSheafEdge (f : (⟨X, n, K⟩ : KFlatTuple (qcsSchemes k)) ⟶ ⟨X, m, L⟩)
    (hf : f.base = 𝟙 X.obj) :
    (Prestack.qcohProj Z).app _ (tupleSheafEdge Λ f hf).edge =
      (nerve.edgeMk (show FinPtd.of.{u + 1} n ⟶ FinPtd.of m from f.index)).edge := by
  have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app h.comp_proj (op ⦋1⦌))
    ((nerveFamilyFibreIso _ X).hom.app _ (nerve.edgeMk (overSchemeHom f hf)).edge)
  refine h₁.trans ?_
  exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The edge of a universal map of tuples is coCartesian. -/
theorem IsSheafFunctor.isCoCartesianEdge_tupleSheafEdge
    (f : (⟨X, n, K⟩ : KFlatTuple (qcsSchemes k)) ⟶ ⟨X, m, L⟩) (hf : f.base = 𝟙 X.obj)
    (hu : ∀ j, (f.map j).IsUniversal) :
    IsCoCartesianEdge (Prestack.qcohProj Z) (tupleSheafEdge Λ f hf).edge := by
  exact h.isCoCartesianEdge ((nerveFamilyFibreIso _ X).hom.app _
    (nerve.edgeMk (overSchemeHom f hf)).edge) (KFlatTuple.isStronglyCocartesian_of_isUniversal f hu)

/-- **A universal multilinear map gives a tensor product of sheaves.** -/
theorem IsSheafFunctor.isTensorOf {T : (Scheme.isKFlatQuasicoherent X.obj.left).FullSubcategory}
    (f : (⟨X, n, K⟩ : KFlatTuple (qcsSchemes k)) ⟶ ⟨X, 1, fun _ => T⟩) (hf : f.base = 𝟙 X.obj)
    (hi : f.index = FinPtd.fold.{u + 1} n) (hu : ∀ j, (f.map j).IsUniversal) :
    InfinityCat.IsTensorOf (Prestack.qcohProj Z) (fun i => tupleSheaf Λ fun _ : Fin 1 => K i)
      (tupleSheaf Λ fun _ : Fin 1 => T) := by
  refine ⟨tupleSheaf Λ K, fun i => ⟨tupleSheafEdge Λ (KFlatTuple.slot K i) rfl,
    h.isCoCartesianEdge_tupleSheafEdge _ rfl fun j => ?_, h.proj_tupleSheafEdge _ rfl⟩,
    tupleSheafEdge Λ f hf, h.isCoCartesianEdge_tupleSheafEdge f hf hu, ?_⟩
  · let := KFlatTuple.uniqueRhoFiber.{u} i j
    exact Scheme.ComplexMultilinearMap.isUniversal_ofUnique
      fun a : {a : Fin n // FinPtd.rho.{u + 1} n i a = some j} => (K a.1).obj
  · rw [h.proj_tupleSheafEdge f hf, hi]
    rfl

end DerivedGeometry
