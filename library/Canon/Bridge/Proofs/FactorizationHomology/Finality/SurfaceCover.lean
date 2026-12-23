import Canon.Bridge.Proofs.FactorizationHomology.Finality.SliceCover
import Canon.Bridge.Proofs.FactorizationHomology.Finality.SurfaceSlices
import Canon.Lemmas.InfinityCat.CoherentQuasicategory

/-!
# The diagonal property of the disks over a surface from a cover

If a monotone family of open subsets of a surface models its spaces of embeddings of disjoint
unions of planes, and their products, by the embeddings landing in the members, and the disks
over each member have the diagonal property, so have the disks over the surface.

## Main definitions

* `FactorizationHomology.Surface.homTop`, `FactorizationHomology.Surface.diskProj`

## Main results

* `FactorizationHomology.Surface.isDiagonalEquivalence_diskProj_of_opens`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite TopologicalSpace HomotopicalAlgebra
open CartesianMonoidalCategory (fst snd)
open SSet.coneSlice (Arrow point factorPart homSpace upPart toPart)
open InfinityCat.OperadicNerve (Objects)
open SSet.modelCategoryQuillen

universe u

noncomputable section

namespace SSet

variable {K K' : SSet.{u}} (e : K' ≅ K) (A : K.Subcomplex)

/-- A part is its preimage under an isomorphism. -/
def preimageSubcomplexIso : (A.preimage e.hom : SSet.{u}) ≅ (A : SSet.{u}) where
  hom := A.fromPreimage e.hom
  inv := Subcomplex.lift (A.ι ≫ e.inv) (by
    rintro m - ⟨z, rfl⟩
    show e.hom.app m (e.inv.app m z.1) ∈ A.obj m
    rw [show e.hom.app m (e.inv.app m z.1) = z.1 from
      ConcreteCategory.congr_hom (NatTrans.congr_app e.inv_hom_id m) _]
    exact z.2)
  hom_inv_id := SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun z ↦ Subtype.ext
    (ConcreteCategory.congr_hom (NatTrans.congr_app e.hom_inv_id m) z.1)
  inv_hom_id := SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun z ↦ Subtype.ext
    (ConcreteCategory.congr_hom (NatTrans.congr_app e.inv_hom_id m) z.1)

end SSet

namespace FactorizationHomology.Surface

variable {s : Bool}

/-- The space of embeddings, in the universe of the nerve of surfaces. -/
abbrev homTop (D M : Surface.{u} s) : TopCat.{u + 1} :=
  TopCat.of (ULift.{u + 1} (D ⟶ M))

/-- The embeddings landing in a set, in the universe of the nerve of surfaces. -/
abbrev rangeUp (D : Surface.{u} s) {M : Surface.{u} s} (U : Set M) : Set (homTop D M) :=
  {e | Set.range (Hom.toContinuousMap e.down) ⊆ U}

/-- The disks over a surface, projected to the disks. -/
abbrev diskProj (M : Surface.{u} s) :=
  toPart (SSet.overVertex.fullSlice (nerveVertex M) IsDiskVertex) le_rfl

/-- The surface at a vertex. -/
abbrev surfaceAt (z : (SimplicialNerve (Cat.{u} s)) _⦋0⦌) : Surface.{u} s :=
  point (C := Cat.{u} s) z

/-- The space of maps to a surface as the singular simplicial set of the embeddings. -/
def homSpaceIso (z : (SimplicialNerve (Cat.{u} s)) _⦋0⦌) (M : Surface.{u} s) :
    homSpace z (nerveVertex M) ≅ TopCat.toSSet.obj (homTop (surfaceAt z) M) where
  hom :=
    { app := fun L ↦ ↾fun σ ↦ (TopCat.toSSetObjEquiv (homTop (surfaceAt z) M) L).symm
        ⟨fun t ↦ ULift.up (Objects.simplexMap σ.down t),
          continuous_uliftUp.comp (Objects.simplexMap σ.down).continuous⟩
      naturality := fun _ _ _ ↦ rfl }
  inv :=
    { app := fun L ↦ ↾fun τ ↦ ULift.up ((TopCat.toSSetObjEquiv
        (TopCat.of (point (C := Cat.{u} s) z ⟶ toCat M)) L).symm
          ⟨fun t ↦ (TopCat.toSSetObjEquiv (homTop (surfaceAt z) M) L τ t).down,
            continuous_uliftDown.comp (TopCat.toSSetObjEquiv _ L τ).continuous⟩)
      naturality := fun _ _ _ ↦ rfl }
  hom_inv_id := rfl
  inv_hom_id := rfl

theorem preimage_homSpaceIso (z : (SimplicialNerve (Cat.{u} s)) _⦋0⦌) {M : Surface.{u} s}
    (V : Opens M) :
    (TopCat.singPart (homTop (surfaceAt z) M) (rangeUp (surfaceAt z) (V : Set M))).preimage
        (homSpaceIso z M).hom =
      upPart.{u + 1} (factorPart (embeddingArrow (M.ofRestrict V)) (point z)) := by
  rw [← rangePart_eq_factorPart (M.ofRestrict V) (U := (V : Set M)) ?_]
  · rfl
  · ext x
    exact ⟨fun ⟨v, hv⟩ ↦ hv ▸ (toContinuousMap_ofRestrict M V v).symm ▸ v.2,
      fun hx ↦ ⟨⟨x, hx⟩, toContinuousMap_ofRestrict M V ⟨x, hx⟩⟩⟩

theorem kanComplex_homSpace (z : (SimplicialNerve (Cat.{u} s)) _⦋0⦌) (M : Surface.{u} s) :
    SSet.KanComplex (homSpace z (nerveVertex M)) :=
  isFibrant_of_fibration (homSpaceIso z M).hom

theorem kanComplex_upPart (z : (SimplicialNerve (Cat.{u} s)) _⦋0⦌) {M : Surface.{u} s}
    (V : Opens M) :
    SSet.KanComplex (upPart.{u + 1} (factorPart (embeddingArrow (M.ofRestrict V)) (point z)) :
      SSet.{u + 1}) := by
  rw [← preimage_homSpaceIso z V]
  let A := TopCat.singPart (homTop (surfaceAt z) M) (rangeUp (surfaceAt z) (V : Set M))
  rw [SSet.KanComplex, isFibrant_iff, fibration_iff]
  exact ((fibrations SSet.{u + 1}).arrow_mk_iso_iff (CategoryTheory.Arrow.isoMk
    (SSet.preimageSubcomplexIso (homSpaceIso z M) A).symm (Iso.refl _)
      (Limits.terminal.hom_ext _ _))).1 (mem_fibrations (Limits.terminal.from (A : SSet.{u + 1})))

/-- The disks over a surface have the diagonal property if those over the members of a monotone
family of opens have it, and the embeddings landing in the members model all embeddings of
disjoint unions of planes and all pairs of them. -/
theorem isDiagonalEquivalence_diskProj_of_opens {M : Surface.{u} s} {T : SSet.{u + 1}}
    (V : T _⦋0⦌ → Opens M) (hmono : ∀ e : T _⦋1⦌, V (T.δ 1 e) ≤ V (T.δ 0 e))
    (hD : ∀ t, SSet.IsDiagonalEquivalence (diskProj (M.restrict (V t))))
    (h₁ : ∀ D : Surface.{u} s, D.IsDiskUnion false → Canon.IsWeakEquivalence
      ((SSet.mappingSimplex fun t ↦ TopCat.singPart (homTop D M) (rangeUp D (V t : Set M))).ι ≫
        snd T (TopCat.toSSet.obj (homTop D M))))
    (h₂ : ∀ D D' : Surface.{u} s, D.IsDiskUnion false → D'.IsDiskUnion false →
      Canon.IsWeakEquivalence ((SSet.mappingSimplex (SSet.pairFamily
        (fun t ↦ TopCat.singPart (homTop D M) (rangeUp D (V t : Set M)))
        fun t ↦ TopCat.singPart (homTop D' M) (rangeUp D' (V t : Set M)))).ι ≫
          snd T (TopCat.toSSet.obj (homTop D M) ⊗ TopCat.toSSet.obj (homTop D' M)))) :
    SSet.IsDiagonalEquivalence (diskProj M) := by
  have hr : ∀ W : Opens M, Set.range (Hom.toContinuousMap (M.ofRestrict W)) = (W : Set M) :=
    fun W ↦ Set.ext fun x ↦
      ⟨fun ⟨v, hv⟩ ↦ hv ▸ (toContinuousMap_ofRestrict M W v).symm ▸ v.2,
        fun hx ↦ ⟨⟨x, hx⟩, toContinuousMap_ofRestrict M W ⟨x, hx⟩⟩⟩
  refine SSet.coneSlice.isDiagonalEquivalence_of_arrows
    (fun t ↦ embeddingArrow (M.ofRestrict (V t))) (fun e A ↦ ?_)
    (fun t ↦ nerveVertex (M.restrict (V t))) (fun _ ↦ rfl) hD
    (fun z ↦ kanComplex_homSpace z M) (fun t z ↦ kanComplex_upPart z (V t))
    (fun z hz ↦ ?_) fun z z' hz hz' ↦ ?_
  · exact ((congrFun (rangePart_eq_factorPart (M.ofRestrict (V (T.δ 1 e))) (hr _)) A).ge.trans
      (rangePart_mono (hmono e) A)).trans
        (congrFun (rangePart_eq_factorPart (M.ofRestrict (V (T.δ 0 e))) (hr _)) A).le
  · have he := funext fun t ↦ preimage_homSpaceIso z (V t)
    exact (congrArg (fun F : T _⦋0⦌ → (homSpace z (nerveVertex M)).Subcomplex ↦
      Canon.IsWeakEquivalence ((SSet.mappingSimplex F).ι ≫ snd T _)) he).mp
        ((SSet.mappingSimplex.isWeakEquivalence_snd_preimage_iff _ (homSpaceIso z M)).2
          (h₁ _ hz))
  · have he := funext fun t ↦ preimage_homSpaceIso z (V t)
    have he' := funext fun t ↦ preimage_homSpaceIso z' (V t)
    exact (congrArg₂ (fun (F : T _⦋0⦌ → (homSpace z (nerveVertex M)).Subcomplex)
        (F' : T _⦋0⦌ → (homSpace z' (nerveVertex M)).Subcomplex) ↦
      Canon.IsWeakEquivalence ((SSet.mappingSimplex (SSet.pairFamily F F')).ι ≫ snd T _))
      he he').mp
        ((SSet.mappingSimplex.isWeakEquivalence_snd_preimage_iff
          (SSet.pairFamily (fun t ↦ TopCat.singPart (homTop (surfaceAt z) M)
              (rangeUp (surfaceAt z) (V t : Set M)))
            fun t ↦ TopCat.singPart (homTop (surfaceAt z') M)
              (rangeUp (surfaceAt z') (V t : Set M)))
          (MonoidalCategory.tensorIso (homSpaceIso z M) (homSpaceIso z' M))).2 (h₂ _ _ hz hz'))

end FactorizationHomology.Surface
