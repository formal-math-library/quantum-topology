/-
The open disks in a manifold are cofinal in the disks over it.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Finality.LandingGraph
import Canon.HomologyTheories.Proofs.Descent.OrderSlice
import Canon.HomologyTheories.Proofs.Monoidal.DiscPoset
import Canon.HomologyTheories.Proofs.Sifted.DiscCover
import Canon.HomologyTheories.Proofs.Sifted.ManifoldCover

/-!
# The open disks in a manifold are cofinal in the disks over it

The inclusions of the open disks of a finitary manifold are arrows to it in the coherent nerve,
and the embeddings landing in open disks model every space of embeddings of a disjoint union of
Euclidean spaces.  So the diagram of the open disks, continued by the manifold, is cofinal in the
part of the slice over the manifold on the disks.

## Main definitions and results

* `HomologyTheories.discsObjs`: the open disks continued by the manifold, in the simplicial
  category of finitary manifolds.
* `HomologyTheories.discsSlice`: their chains as simplices of the slice of disks.
* `HomologyTheories.isCofinal_discsSlice`

See more: Lurie, *Higher algebra*, Theorem 5.5.2.13.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite TopologicalSpace FactorizationHomology
open CartesianMonoidalCategory (fst snd)
open SSet.coneSlice (point arrowsMap factorPart upPart homSpace)
open SSet.overVertex (fullSlice)

universe u

noncomputable section

namespace HomologyTheories

variable {n : ℕ} (M : Mfld.{u} n)

/-- The open disks continued by the manifold in the simplicial category of finitary manifolds. -/
def discsObjs : WithTop (DiscOpens M) ⥤ MfldCat.Objs.{u} n where
  obj a := MfldCat.toObjs ((MfldCat.ofMfld n).obj ((discsFunctor M).obj a))
  map g := (MfldCat.ofMfld n).map ((discsFunctor M).map g)
  map_id a := ((MfldCat.ofMfld n).congr_map ((discsFunctor M).map_id a)).trans
    ((MfldCat.ofMfld n).map_id _)
  map_comp g h := ((MfldCat.ofMfld n).congr_map ((discsFunctor M).map_comp g h)).trans
    ((MfldCat.ofMfld n).map_comp _ _)

/-- The open disks among the elements of the ordered set of open disks and the manifold. -/
abbrev discsInclusion : DiscOpens M ⥤ WithTop (DiscOpens M) :=
  (WithTop.coe_mono (α := DiscOpens M)).functor

/-- An open disk is below the greatest element. -/
theorem discsInclusion_le_top (V : DiscOpens M) : (discsInclusion M).obj V ≤ ⊤ :=
  le_top

/-- Composition with the inclusion of an open disk is injective on simplices of embeddings. -/
theorem injective_sComp_discsObjs (V : DiscOpens M) (A : MfldCat.Objs.{u} n)
    (L : SimplexCategoryᵒᵖ) : Function.Injective
      fun φ : (SimplicialCategory.sHom A ((discsObjs M).obj ((discsInclusion M).obj V))).obj L ↦
        CoherentNerve.sComp φ (CoherentNerve.constSimplex
          ((discsObjs M).map (homOfLE (discsInclusion_le_top M V))) L) :=
  (MfldCat.embeddingArrow ((discsObjs M).map
    (homOfLE (discsInclusion_le_top M V)))).injective A L

/-- The image of the arrow of an open disk is the open disk. -/
theorem range_discsObjs_map_top (V : DiscOpens M) :
    Set.range ((discsObjs M).map (homOfLE (discsInclusion_le_top M V))).1 =
      (V.down.1 : Set M) := by
  have h := discsFunctor_map_top M (V : WithTop (DiscOpens M))
  exact (congrArg (fun g : discMfld V ⟶ M => Set.range g.1) h).trans (range_discHom V)

/-- The vertices of the open disks are vertices of disks. -/
theorem isNerveDiskVertex_discsObjs (V : DiscOpens M) (z)
    (hz : point z = (discsObjs M).obj ((discsInclusion M).obj V)) :
    MfldCat.IsNerveDiskVertex z :=
  (congrArg (fun N : MfldCat.Objs.{u} n => MfldCat.IsDiskUnion (N : MfldCat.{u} n)) hz).mpr
    (exists_homeomorph_discMfld V)

/-- The chains of open disks continued by the manifold, in the slice of disks over it. -/
def discsSlice : nerve (DiscOpens M) ⟶
    (fullSlice (objectVertex ((discsObjs M).obj ⊤)) MfldCat.IsNerveDiskVertex : SSet.{u + 1}) :=
  arrowsMap (isGrowing_orderArrow (discsObjs M) ⊤ (discsInclusion M) (discsInclusion_le_top M)
      (injective_sComp_discsObjs M))
    fun t z h ↦ isNerveDiskVertex_discsObjs M (t.obj 0) z h

/-- In the slice, the chains of open disks are the diagram continued by the manifold. -/
theorem discsSlice_ι :
    discsSlice M ≫ (fullSlice _ MfldCat.IsNerveDiskVertex).ι =
      orderSlim (discsObjs M) ⊤ (discsInclusion M) (discsInclusion_le_top M) :=
  arrowsMap_orderArrow (discsObjs M) ⊤ (discsInclusion M) (discsInclusion_le_top M)
    (injective_sComp_discsObjs M) (isNerveDiskVertex_discsObjs M)

/-- **The open disks of a manifold are cofinal in the disks over it.** -/
theorem isCofinal_discsSlice : SSet.IsCofinal (discsSlice M) := by
  refine SSet.coneSlice.isCofinal_arrowsMap_of_cover _ _
    (factorPart_orderArrow_mono (discsObjs M) ⊤ (discsInclusion M) (discsInclusion_le_top M)
      (injective_sComp_discsObjs M))
    (fun t ↦ objectVertex ((discsObjs M).obj ((discsInclusion M).obj (t.obj 0))))
    (fun _ ↦ rfl) (fun z ↦ MfldCat.kanComplex_homSpace z ((MfldCat.ofMfld n).obj M))
    (fun t z ↦ MfldCat.kanComplex_upPart z
      ((discsObjs M).map (homOfLE (discsInclusion_le_top M (t.obj 0))))) fun z hz ↦ ?_
  let D := MfldCat.manifoldAt z
  refine MfldCat.isWeakEquivalence_snd_upPart _
    (fun t : (CategoryTheory.nerve (DiscOpens M)) _⦋0⦌ ↦
      (discsObjs M).map (homOfLE (discsInclusion_le_top M (t.obj 0)))) z ?_
  have hr : (fun t : (CategoryTheory.nerve (DiscOpens M)) _⦋0⦌ ↦
      TopCat.singPart (embTop D M) (rangeUp D ((t.obj 0).down.1 : Set M))) = _ :=
    funext fun t ↦ congrArg (fun U : Set M ↦ TopCat.singPart (embTop D M) (rangeUp D U))
      (range_discsObjs_map_top M (t.obj 0)).symm
  refine (congrArg (fun F ↦ Canon.IsWeakEquivalence ((SSet.mappingSimplex F).ι ≫
    snd (CategoryTheory.nerve (DiscOpens M)) (TopCat.toSSet.obj (embTop D M)))) hr).mp ?_
  obtain ⟨m, ⟨e⟩⟩ := hz
  have : T2Space M := M.2.1
  exact (isWeakEquivalence_snd_rangeUp_diskUnions (W := fun V : DiscOpens M ↦ V.down.1)
        (fun _ _ ↦ Iff.rfl) (exists_chart_of_isFinitaryManifold M.2) e {⊤}
        (fun V ↦ V.down.2) (fun _ ↦ ⟨⊤, rfl, le_top⟩)
        (fun V hV _ ↦ ⟨⟨⟨V, hV⟩⟩, rfl⟩) fun P _ ↦ ⟨⊤, rfl, Set.subset_univ P⟩)

end HomologyTheories

end
