/-
The disks over a singular manifold are sifted.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Conical.DiskSpaces
import Canon.Bridge.Proofs.FactorizationHomology.Conical.EmbeddingModels
import Canon.Bridge.Proofs.FactorizationHomology.Conical.PairCover
import Canon.Bridge.Proofs.FactorizationHomology.Finality.DiskSifted
import Canon.Lemmas.InfinityCat.CoherentQuasicategory

/-!
# The disks over a singular manifold are sifted

In the coherent nerve of singular manifolds the disks over a disk have the diagonal property,
since every embedding into it factors through its identity.  The disks of a singular manifold
model the embeddings into it of a disk and the pairs of embeddings of two disks, so the disks over
it have the diagonal property too, and as the empty disk embeds in it they are sifted, if the
spaces of embeddings are Kan complexes.

## Main definitions

* `Topology.SnglrInfty.IsDiskSpace`: a finite disjoint union of basics.

## Main results

* `Topology.SnglrInfty.isDiagonalEquivalence_diskSpaces`.
* `Topology.SnglrInfty.isSifted_diskSpaces`.

See more: Ayala, Francis, Tanaka, *Factorization homology of stratified spaces*, section 2.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Topology TopologicalSpace
open CartesianMonoidalCategory (fst snd)
open FactorizationHomology FactorizationHomology.Conical
open SSet.coneSlice (Arrow point factorPart upPart homSpace toPart)
open SSet.overVertex (fullSlice)
open HomologyTheories (objectVertex orderArrow)

noncomputable section

namespace Topology

/-- A singular manifold that finitely many basics cover by open embeddings with disjoint
images. -/
def SnglrInfty.IsDiskSpace (X : SnglrInfty) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (U : ι → Snglr) (f : ∀ i, U i ⟶ Snglr.of X.space),
    (∀ i, (U i).toSpace.IsBasic) ∧
      Pairwise (fun i j => Disjoint (range (f i).1) (range (f j).1)) ∧
        ⋃ i, range (f i).1 = univ

/-- A disk space shrinks around finitely many centres. -/
theorem SnglrInfty.IsDiskSpace.exists_isShrinking {X : SnglrInfty} (hX : X.IsDiskSpace) :
    ∃ C s, IsShrinking X.space C s := by
  obtain ⟨ι, _, U, f, hU, hdisj, hcov⟩ := hX
  exact exists_isShrinking_of_basics (D := X.space) (U := fun i => (U i).toSpace)
    (fun i => (f i).2) hU hdisj hcov

namespace Model

variable {M : SnglrInfty}

/-- The product of two enlarged subcomplexes as the enlarged pairs. -/
def upPairIso {K K' : SSet.{0}} (A : K.Subcomplex) (A' : K'.Subcomplex) :
    (SSet.uliftFunctor.{1, 0}.obj (A : SSet.{0})) ⊗ (SSet.uliftFunctor.{1, 0}.obj (A' : SSet.{0})) ≅
      SSet.uliftFunctor.{1, 0}.obj
        ((A.preimage (fst K K') ⊓ A'.preimage (snd K K') : (K ⊗ K').Subcomplex) : SSet.{0}) where
  hom :=
    { app := fun _ => ↾fun z => ULift.up ⟨(z.1.down.1, z.2.down.1), z.1.down.2, z.2.down.2⟩
      naturality := fun _ _ _ => rfl }
  inv :=
    { app := fun _ => ↾fun w => (ULift.up ⟨w.down.1.1, w.down.2.1⟩,
        ULift.up ⟨w.down.1.2, w.down.2.2⟩)
      naturality := fun _ _ _ => rfl }
  hom_inv_id := rfl
  inv_hom_id := rfl

variable [∀ X Y : ConicallySmoothStratifiedSpace, SSet.KanComplex (embeddingSpace X Y)]

/-- The disks inside the members model the pairs of embeddings with images in that of a model. -/
theorem models_pairIn_imageIn_diskOpens {D D' : ConicallySmoothStratifiedSpace}
    {C : Set D.carrier} {s : ℝ × D.carrier → D.carrier} (hs : IsShrinking D C s)
    {C' : Set D'.carrier} {s' : ℝ × D'.carrier → D'.carrier} (hs' : IsShrinking D' C' s')
    (a : Model M) (𝒰 : Set (Opens M.space.carrier)) (hle : ∀ U ∈ 𝒰, U ≤ a.image)
    (hcov : ∀ P : Set M.space.carrier, P.Finite → P ⊆ a.image → ∃ U ∈ 𝒰, P ⊆ (U : Set _)) :
    Models (pairIn (imageIn D) (imageIn D'))
      {d | d ∈ M.space.diskOpens ∧ ∃ U ∈ 𝒰, d ≤ U}
      (pairIn (imageIn D) (imageIn D') a.image) := by
  have hKan : ∀ (A : ConicallySmoothStratifiedSpace) (V : Opens M.space.carrier),
      SSet.KanComplex (imageIn A V : SSet.{0}) := fun A V =>
    image_ofOpens V ▸ (ofOpens V).kanComplex_imageIn A
  have := hKan D a.image
  have := hKan D' a.image
  refine models_pairIn_imageIn hs hs' (fun V _ => hKan D V) (fun V _ => hKan D' V) ?_
    fun V ⟨_, U, hU, hV⟩ => hV.trans (hle U hU)
  exact (isModelledByCovers_pairIn_centresIn hs.finite hs'.finite).models_disks_cover
    (isDiskClass_diskOpens M.space) (F := fun r => M.space.rankPart r) M.space.rankPart_zero
    (exists_isDiskStep M.space) (fun _ => M.space.exists_le_rankPart)
    (fun _ => M.space.exists_finite_subset_rankPart) 𝒰 hle hcov

/-- **The disks in a cover model the pairs of embeddings into a model**, from two spaces shrinking
around finitely many centres. -/
theorem isWeakEquivalence_snd_pairFamily_diskModels (a : Model M)
    (𝒰 : Set (Opens M.space.carrier)) (hle : ∀ U ∈ 𝒰, U ≤ a.image)
    (hcov : ∀ P : Set M.space.carrier, P.Finite → P ⊆ a.image → ∃ U ∈ 𝒰, P ⊆ (U : Set _))
    (z z' : (SimplicialNerve SnglrInfty) _⦋0⦌) {C : Set (point z).space.carrier}
    {s : ℝ × (point z).space.carrier → (point z).space.carrier}
    (hs : IsShrinking (point z).space C s) {C' : Set (point z').space.carrier}
    {s' : ℝ × (point z').space.carrier → (point z').space.carrier}
    (hs' : IsShrinking (point z').space C' s') :
    Canon.IsWeakEquivalence ((SSet.mappingSimplex (SSet.pairFamily
        (fun t => upPart.{1} (factorPart (orderArrow (diagram M) a (SSet.partIncl (diskModels 𝒰))
          (fun c : diskModels 𝒰 => diskModels_le hle c.1 c.2)
          (fun c => sComp_lift_injective (diskModels_le hle c.1 c.2)) t) (point z)))
        fun t => upPart.{1} (factorPart (orderArrow (diagram M) a (SSet.partIncl (diskModels 𝒰))
          (fun c : diskModels 𝒰 => diskModels_le hle c.1 c.2)
          (fun c => sComp_lift_injective (diskModels_le hle c.1 c.2)) t) (point z')))).ι ≫
      snd (CategoryTheory.nerve (diskModels 𝒰))
        (homSpace z (objectVertex ((diagram M).obj a)) ⊗
          homSpace z' (objectVertex ((diagram M).obj a)))) := by
  let L := pairIn (imageIn (point z).space (M := M.space)) (imageIn (point z').space) a.image
  obtain ⟨_, hw⟩ := models_pairIn_imageIn_diskOpens hs hs' a 𝒰 hle hcov
  have h₁ := SSet.mappingSimplex.isWeakEquivalence_snd_ulift.{1} _
    (SSet.mappingSimplex.isWeakEquivalence_snd_of_toUnion hw)
  have h₂ := SSet.mappingSimplex.isWeakEquivalence_snd_of_iso (diskModelsIso 𝒰)
    (F' := fun t => SSet.Subcomplex.uliftPart.{1}
      ((pairIn (imageIn (point z).space) (imageIn (point z').space) (t.obj 0).1.image).preimage
        L.ι)) (fun _ => rfl) h₁
  let e : homSpace z (objectVertex ((diagram M).obj a)) ⊗
      homSpace z' (objectVertex ((diagram M).obj a)) ≅
      SSet.uliftFunctor.{1, 0}.obj (L : SSet.{0}) :=
    MonoidalCategory.tensorIso
      (SSet.uliftFunctor.{1, 0}.mapIso (asIso (a.postMap (point z).space) :))
      (SSet.uliftFunctor.{1, 0}.mapIso (asIso (a.postMap (point z').space) :)) ≪≫
      upPairIso _ _
  have h₃ := (SSet.mappingSimplex.isWeakEquivalence_snd_preimage_iff _ e).2 h₂
  have he : ∀ t : (CategoryTheory.nerve (diskModels 𝒰)) _⦋0⦌,
      (SSet.Subcomplex.uliftPart.{1}
        ((pairIn (imageIn (point z).space) (imageIn (point z').space) (t.obj 0).1.image).preimage
          L.ι)).preimage e.hom =
      SSet.pairFamily
        (fun t => upPart.{1} (factorPart (orderArrow (diagram M) a (SSet.partIncl (diskModels 𝒰))
          (fun c : diskModels 𝒰 => diskModels_le hle c.1 c.2)
          (fun c => sComp_lift_injective (diskModels_le hle c.1 c.2)) t) (point z)))
        (fun t => upPart.{1} (factorPart (orderArrow (diagram M) a (SSet.partIncl (diskModels 𝒰))
          (fun c : diskModels 𝒰 => diskModels_le hle c.1 c.2)
          (fun c => sComp_lift_injective (diskModels_le hle c.1 c.2)) t) (point z'))) t := fun t =>
    Subfunctor.ext (funext fun n => Set.ext fun σ =>
      ⟨fun hσ => ⟨(mem_factorPart_iff (diskModels_le hle _ (t.obj 0).2) σ.1.down).2 hσ.1,
          (mem_factorPart_iff (diskModels_le hle _ (t.obj 0).2) σ.2.down).2 hσ.2⟩,
        fun hσ => ⟨(mem_factorPart_iff (diskModels_le hle _ (t.obj 0).2) σ.1.down).1 hσ.1,
          (mem_factorPart_iff (diskModels_le hle _ (t.obj 0).2) σ.2.down).1 hσ.2⟩⟩)
  rw [funext he] at h₃
  exact h₃

end Model

namespace SnglrInfty

variable [∀ X Y : ConicallySmoothStratifiedSpace, SSet.KanComplex (embeddingSpace X Y)]

/-- The mapping objects of singular manifolds are Kan complexes if the spaces of embeddings
are. -/
instance kanComplex_sHom (X Y : SnglrInfty) :
    SSet.KanComplex (SimplicialCategory.sHom X Y) :=
  inferInstanceAs (SSet.KanComplex (embeddingSpace X.space Y.space))

/-- The disks over a disk space have the diagonal property. -/
theorem IsDiskSpace.isDiagonalEquivalence {X : SnglrInfty} (hX : X.IsDiskSpace) :
    SSet.IsDiagonalEquivalence
      (toPart (fullSlice (objectVertex X) fun z => IsDiskSpace (point z)) le_rfl) :=
  SSet.coneSlice.isDiagonalEquivalence_toPart_fullSlice_of_factor
    (SSet.coneSlice.Arrow.refl (point (objectVertex X)))
    (fun _ hz => (congrArg IsDiskSpace hz).mpr hX)
    fun _ L f => ⟨f, (congrArg (CoherentNerve.sComp f) (CoherentNerve.constSimplex_id _ L)).trans
      (CoherentNerve.sComp_id f)⟩

variable (M : SnglrInfty)

/-- The disks over a singular manifold have the diagonal property. -/
theorem isDiagonalEquivalence_diskSpaces :
    SSet.IsDiagonalEquivalence
      (toPart (fullSlice (objectVertex M) fun z => IsDiskSpace (point z)) le_rfl) := by
  let 𝒰 : Set (Opens M.space.carrier) := {⊤}
  have hle : ∀ U ∈ 𝒰, U ≤ (Model.self M).image := fun U _ => Model.image_self.ge.trans' le_top
  have hcov : ∀ P : Set M.space.carrier, P.Finite → P ⊆ (Model.self M).image →
      ∃ U ∈ 𝒰, P ⊆ (U : Set _) := fun P _ _ => ⟨⊤, rfl, subset_univ P⟩
  refine SSet.coneSlice.isDiagonalEquivalence_of_arrows
    (y := objectVertex ((Model.diagram M).obj (Model.self M)))
    (Q := fun z => IsDiskSpace (point z))
    (fun t => orderArrow (Model.diagram M) (Model.self M)
      (SSet.partIncl (Model.diskModels 𝒰))
      (fun c : Model.diskModels 𝒰 => Model.diskModels_le hle c.1 c.2)
      (fun c => Model.sComp_lift_injective (Model.diskModels_le hle c.1 c.2)) t)
    (fun e A => HomologyTheories.factorPart_orderArrow_mono _ _ _ _ _ e A)
    (fun t => objectVertex (t.obj 0).1.src) (fun _ => rfl) (fun t => ?_)
    (fun z => SSet.kanComplex_uliftFunctor.{1} _)
    (fun t z => SSet.coneSlice.kanComplex_upPart_factorPart _ _) (fun z hz => ?_)
    fun z z' hz hz' => ?_
  · obtain ⟨d, hd, e⟩ := (t.obj 0).2
    exact (e ▸ Model.exists_basics_ofOpens hd.1 : (t.obj 0).1.src.IsDiskSpace).isDiagonalEquivalence
  · obtain ⟨C, s, hs⟩ := hz.exists_isShrinking
    exact Model.isWeakEquivalence_snd_diskModels _ 𝒰 hle hcov z hs
  · obtain ⟨C, s, hs⟩ := hz.exists_isShrinking
    obtain ⟨C', s', hs'⟩ := hz'.exists_isShrinking
    exact Model.isWeakEquivalence_snd_pairFamily_diskModels _ 𝒰 hle hcov z z' hs hs'

/-- **The disks over a singular manifold are sifted**, in the slice over it of the coherent nerve
of singular manifolds. -/
theorem isSifted_diskSpaces :
    SSet.IsSifted_o
      (fullSlice (objectVertex M) fun z => IsDiskSpace (point z) : SSet.{1}) := by
  have := SSet.quasicategory_fullSubcomplex (X := SimplicialNerve SnglrInfty)
    fun z => IsDiskSpace (point z)
  refine (isDiagonalEquivalence_diskSpaces M).isSifted_of_rightFibration
    SSet.coneSlice.isRightFibration_toPart_fullSlice ?_
  let G : Arrow (point (objectVertex M)) :=
    { obj := (Model.ofOpens (M := M) ⊥).src
      hom := Model.lift (Model.le_self _)
      injective := Model.sComp_lift_injective (Model.le_self _) }
  exact SSet.coneSlice.nonempty_fullSlice_of_arrow G fun z hz => (congrArg IsDiskSpace hz).mpr
    (Model.exists_basics_ofOpens (isDiskClass_diskOpens M.space).bot_mem)

end SnglrInfty

end Topology

end
