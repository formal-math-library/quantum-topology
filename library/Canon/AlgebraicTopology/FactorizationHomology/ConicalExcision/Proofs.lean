/-
Factorization homology of stratified spaces: existence, excision, characterisation.
-/
import Canon.AlgebraicTopology.FactorizationHomology.ConicalExcision.Proofs.LeftKanExtension
import Canon.AlgebraicTopology.FactorizationHomology.ConicalExcision.Proofs.SiftedExtension
import Canon.AlgebraicTopology.FactorizationHomology.ConicalExcision.Statements
import Canon.Bridge.Proofs.FactorizationHomology.Conical.CollarExcision
import Canon.Bridge.Proofs.FactorizationHomology.Conical.SmallDisks.SiftedDisks
import Canon.Bridge.Proofs.FactorizationHomology.Conical.Theories.Assembly
import Canon.Bridge.Proofs.FactorizationHomology.Conical.Theories.Continuity
import Canon.Bridge.Proofs.FactorizationHomology.Conical.Theories.Uniqueness
import Canon.Bridge.Proofs.StratifiedFactorization.PushforwardCylinder
import Canon.Lemmas.Topology.Conical.IsotopyExtension.Assembly.EmbeddingSpace

/-!
# Factorization homology of stratified spaces: proofs

By isotopy extension the spaces of embeddings of singular manifolds are Kan complexes, and maps to
one index have lifts with cofinal cylinders of disks, so disk algebras extend to symmetric monoidal
left Kan extensions.  The disks over a `B`-manifold are sifted, so these are ⊗-excisive.  They are
continuous too, and an excisive continuous functor is the extension of its restriction, as disks
detect invertibility: disk algebras and homology theories are adjointly equivalent.

See more: Ayala–Francis–Tanaka, *Factorization homology of stratified spaces*, §2.

## Main results

* `BManifold.exists_symmetricMonoidal_leftKanExtension_proved`
* `BManifold.exists_excisive_factorizationHomology_proved`
* `BManifold.adjointEquivalence_algDisk_homologyTheory_proved`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial SSet Topology InfinityCat

noncomputable section

namespace BManifold

variable (B : CategoryOfBasics) {V : SSet.{1}} (q : V ⟶ NFin.{1}) [IsSymmetricMonoidal q]

open MonoidalClosed in
/-- **Stratified factorization homology is a symmetric monoidal left Kan extension.**

Route: the symmetric monoidal structures are `BManifold.isSymmetricMonoidal_mfldTensor` and
`BManifold.isSymmetricMonoidal_diskProj`, and the inclusion is
`BManifold.isSymMonFunctor_diskι`.  The colimits exist because the disks over a manifold have a
small final part (`BManifold.isSmallContractibleShape_memberDiskSlice`).  The symmetric monoidal
left Kan extension is `InfinityCat.DiskKanExtension.exists_symMon_leftKanExtension`: the disks over
a family are the product of those over its members (`BManifold.splitsInto_diskFamilies`), the
tensor product keeps these colimits, and disjoint unions push disks forward cofinally
(`BManifold.exists_lift_hasCofinalCylinder`).  Restriction to disks is compared by
`InfinityCat.exists_invertible_edge_funTensor`.  Departures: the primer only defines the colimit,
so the proof follows Ayala–Francis–Tanaka, Theorem 2.15 with the criterion of Lemma 2.16; that the
disks over a manifold are sifted (Corollary 2.28 there) is not needed, since `V` has all small
colimits and a weakly contractible shape is enough; that morphism spaces are Kan complexes, there
implicit, is proved by isotopy extension (`Topology.kanComplex_embeddingSpace`). -/
theorem exists_symmetricMonoidal_leftKanExtension_proved (κ : Cardinal.{0})
    (hV : SymmetricMonoidalInfinityCategory.IsTensorPresentable κ ⟨V, q, inferInstance⟩) :
    IsSymmetricMonoidal (mfldTensor.proj B ⊤) ∧
      IsSymmetricMonoidal (Disk.inclusion B ⊤).left.hom ∧
      IsSymMonFunctor (Disk.inclusion B ⊤).left.hom (mfldTensor.proj B ⊤)
        (Disk.inclusion B ⊤).hom.left ∧
      ∀ A : (AlgDisk B q ⊤).obj _⦋0⦌,
        (∀ M, ∃ x, IsDiskColimit M q (AlgDisk.toHom q A) x) ∧
        ∃ F : mfldTensor B ⊤ ⟶ V,
          IsSymMonFunctor (mfldTensor.proj B ⊤) q F ∧
          IsLeftKanExtendedFromDisks B q F ∧
          (∀ M, ∃ x : (underlying q : SSet.{1}) _⦋0⦌,
            x.1 = F.app _ M.1 ∧ IsDiskColimit M q (AlgDisk.toHom q A) x) ∧
          RestrictsTo q F A :=
  exists_symmetricMonoidal_leftKanExtension_of_cylinders B ⊤ q
    (exists_lift_hasCofinalCylinder B ⊤) κ hV

open MonoidalClosed in
/-- **⊗-excision for factorization homology of `B`-manifolds** (Ayala, Francis, Tanaka,
Corollary 2.40, the excision half).

Route: the published proof applies its pushforward theorem (Theorem 2.25) to a collar-gluing over
the closed interval, and proves that theorem by configuration spaces (Lemma 2.21) and hypercovers.
Here the pushforward theorem is not used: the values on the preimages of disc-like subsets with
both end points are compared with the disks below them by descent along covers
(`BManifold.isColimitCylinder_diskModels`, `BManifold.isColimitCocone_of_isByEmbeddings`), the
spaces of embeddings of a disk being modelled by its centres
(`Topology.Model.isWeakEquivalence_snd_diskModels`), and the colimit is read as the bar
construction through gaps (`FactorizationHomology.Bridge.exists_bar_of_isColimitCocone`).  The
symmetric monoidal left Kan extension (Theorem 2.15) is
`BManifold.exists_leftKanExtension_of_isSiftedComplete`, on the siftedness of disks over a
manifold (Corollary 2.28, `BManifold.isSmallSiftedShape_disksOver`) and cofinal cylinders
(`BManifold.exists_lift_hasCofinalCylinder`).  That the singular manifolds form an ∞-category,
which the source takes for granted, is isotopy extension
(`Topology.isotopyExtensionIn_univ`). -/
theorem exists_excisive_factorizationHomology_proved (hV : IsSiftedComplete q) :
    IsSymmetricMonoidal (mfldTensor.proj B ⊤) ∧
    ∀ A : (AlgDisk B q ⊤).obj _⦋0⦌,
      ∃ F : mfldTensor B ⊤ ⟶ V,
        IsLeftKanExtendedFromDisks B q F ∧
        (∀ M, ∃ x : (underlying q : SSet.{1}) _⦋0⦌,
          x.1 = F.app _ M.1 ∧ IsDiskColimit M q (AlgDisk.toHom q A) x) ∧
        RestrictsTo q F A ∧
        IsExcisive B q F := by
  refine ⟨isSymmetricMonoidal_mfldTensor B ⊤, fun A => ?_⟩
  have : Quasicategory (fibre snglrTensorNerve.proj (NFin.pt.{1} 1) : SSet.{1}) := by
    have : InnerFibration snglrTensorNerve.proj :=
      innerFibration_of_quasicategory_nerve (D := FinPtd.{1}) _
    exact quasicategory_fibre _ _
  obtain ⟨-, F, hF, hlan, hval, hres⟩ := exists_leftKanExtension_of_isSiftedComplete B ⊤ q
    (exists_lift_hasCofinalCylinder B ⊤) isSmallSiftedShape_disksOver hV A
  exact ⟨F, hlan, hval, hres, isExcisive_of_leftKanExtended hF hlan⟩

open CartesianMonoidalCategory in
/-- **Factorization homology is characterised by ⊗-excision.**

Route: this is Theorem 2.43 of Ayala–Francis–Tanaka, whose proof cites three results. Theorem 2.15,
factorization homology exists and restricts to the algebra: all algebras extend at once to symmetric
monoidal left Kan extensions from disks (`BManifold.exists_family_extension`, over the lifts with
cofinal cylinders of `BManifold.exists_lift_hasCofinalCylinder`). Corollary 2.40, these are homology
theories: they are ⊗-excisive (`BManifold.isExcisive_of_leftKanExtended`) and continuous
(`BManifold.isContinuous_of_leftKanExtended`). Corollary 2.36, manifolds are glued from basics
(`Topology.ConicallySmoothStratifiedSpace.IsGluedFromBasics.of_isOpen`): restriction to disks
detects equivalences between homology theories (`BManifold.isEquivalenceEdge_track_of_disks`). So
the canonical map from the extension of the restriction of a homology theory is invertible
(`BManifold.areNaturallyEquivalentOver_evalHomologyTheory`), and the adjoint equivalence follows
(`BManifold.adjointEquivalence_algDisk_homologyTheory_of_extension`).
Departures: Corollary 2.36 is shown for manifolds that need not be finitary, by induction over
collar-gluings and sequential unions along the ranks of the links, not by resolving singularities;
the adjunction is built from the extension with a parameter. -/
theorem adjointEquivalence_algDisk_homologyTheory_proved (κ : Cardinal.{0})
    (hV : SymmetricMonoidalInfinityCategory.IsTensorPresentable κ ⟨V, q, inferInstance⟩) :
    IsSymmetricMonoidal (mfldTensor.proj B) ∧
    ∃ (int : AlgDisk B q ⟶ HomologyTheory B q) (res : HomologyTheory B q ⟶ AlgDisk B q)
      (adj : InfinityCat.Adjunction int res),
      (∀ (A : (AlgDisk B q).obj _⦋0⦌) (F : mfldTensor B ⟶ V),
        F = HomologyTheory.toHom q (int.hom.app _ A) →
        IsLeftKanExtendedFromDisks B q F ∧
          ∀ M, ∃ x : (underlying q : SSet.{1}) _⦋0⦌, x.1 = F.app _ M.1 ∧
            IsDiskColimit M q (AlgDisk.toHom q A) x) ∧
      IsDiskRestriction q res ∧ adj.IsAdjointEquivalence := by
  let P : ∀ (X : Type) [TopologicalSpace X], Prop := @SecondCountableTopology
  have : IsManifoldProperty P := inferInstanceAs (IsManifoldProperty @SecondCountableTopology)
  have : Quasicategory (AlgDisk B q P).obj := (AlgDisk B q P).property
  have hcyl := exists_lift_hasCofinalCylinder B P
  obtain ⟨G, hG, hev, hLKE⟩ := exists_family_extension hV hcyl (evalAlgDisk B P q)
    (evalAlgDisk_comp_proj B P q) fun A =>
      lift_const_evalAlgDisk B P q A ▸ (vertex_mem_fullSubcomplex_iff _).1 A.2.2
  have hexc : ∀ {F : mfldTensor B P ⟶ V}, IsSymMonFunctor (mfldTensor.proj B P) q F →
      IsLeftKanExtendedFromDisks B q F → IsExcisive B q F :=
    fun h h' => isExcisive_of_leftKanExtended h h'
  have hcont : ∀ {F : mfldTensor B P ⟶ V}, IsSymMonFunctor (mfldTensor.proj B P) q F →
      IsLeftKanExtendedFromDisks B q F → IsContinuous B q F :=
    fun _ h' => isContinuous_of_leftKanExtended h'
  have hA := fun A => (⟨hexc (hLKE A).1 (hLKE A).2, hcont (hLKE A).1 (hLKE A).2, (hLKE A).2⟩ :
    IsExcisive B q (lift (𝟙 _) (SSet.const A) ≫ G) ∧
      IsContinuous B q (lift (𝟙 _) (SSet.const A) ≫ G) ∧
      IsLeftKanExtendedFromDisks B q (lift (𝟙 _) (SSet.const A) ≫ G))
  exact adjointEquivalence_algDisk_homologyTheory_of_extension B P q G hG hev hA
    fun res hres => areNaturallyEquivalentOver_evalHomologyTheory id hV hcyl hexc hcont hG
      (fun A => ⟨(hA A).1, (hA A).2.1⟩) hev res hres

end BManifold

end
