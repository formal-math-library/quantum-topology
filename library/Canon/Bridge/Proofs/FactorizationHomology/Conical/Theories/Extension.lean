/-
Extensions of families of disk algebras to manifolds with a structure on their basics.
-/
import Canon.AlgebraicTopology.FactorizationHomology.ConicalExcision
import Canon.AlgebraicTopology.FactorizationHomology.ConicalExcision.Proofs.LeftKanExtension
import Canon.Bridge.Proofs.InfinityCat.DiskKanExtension.Parametrised
import Canon.Bridge.Proofs.InfinityCat.LeftKanExtensionInvariant
import Canon.InfinityCat.TensorPresentable
import Canon.Lemmas.InfinityCat.OperadicNerveMonoidal
import Canon.Lemmas.StratifiedFactorization.DiskUnion
import Canon.Lemmas.StratifiedFactorization.MfldSymmetricMonoidal

/-!
# Extensions of families of disk algebras to `B`-manifolds

Let `V` be ⊗-presentable.  A family, with any parameter, of `Disk(B)`-algebras in `V` extends to
a family of symmetric monoidal functors on `B`-manifolds which are left Kan extensions from the
disks and so compute factorization homology, given cofinal cylinders at the maps to `⟨1⟩` for the
symmetric monoidality.

See more: Ayala–Francis–Tanaka, *Factorization homology of stratified spaces*, §2.

## Main results

* `BManifold.splitsInto_smallContractibleShapes`
* `BManifold.isLeftKanExtendedFromDisks_iff`
* `BManifold.exists_family_extension`
-/

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Topology
  InfinityCat InfinityCat.Rectification InfinityCat.DiskKanExtension
open HomologyTheories (atVertex prodVertices fullSubcomplexProdIso atVertex_fst_comp)

noncomputable section

namespace BManifold

variable {B : CategoryOfBasics} {P : ∀ (X : Type) [TopologicalSpace X], Prop}
  {V : SSet.{1}} {q : V ⟶ NFin.{1}} [hq : IsSymmetricMonoidal q]

omit hq in
/-- Left Kan extensions from disks are those at every object over `⟨1⟩` from the families of
disks. -/
theorem isLeftKanExtendedFromDisks_iff {F : mfldTensor B P ⟶ V} :
    IsLeftKanExtendedFromDisks B q F ↔ F ≫ q = mfldTensor.proj B P ∧ ∀ M,
      IsLeftKanExtendedAt q (mfldTensor.proj B P)
        ((mfldTensor B P).fullSubcomplex_o fun v => v ∈ diskFamilies B P) F M := by
  rw [fullSubcomplex_mem_diskFamilies]
  rfl

/-- A map naturally equivalent over finite pointed sets to a left Kan extension from disks is
one. -/
theorem isLeftKanExtendedFromDisks_of_areNaturallyEquivalentOver {F G : mfldTensor B P ⟶ V}
    (hF : IsLeftKanExtendedFromDisks B q F) (e : AreNaturallyEquivalentOver q F G) :
    IsLeftKanExtendedFromDisks B q G := by
  obtain ⟨H, h₀, h₁, hH, -⟩ := e.exists_invertibleTransformation
  refine ⟨?_, fun M => IsLeftKanExtendedAt.of_areNaturallyEquivalentOver hF.1 e (hF.2 M :
    IsLeftKanExtendedAt q (mfldTensor.proj B P) (Disk B P) F M)⟩
  rw [← h₁, Category.assoc, hH, ι₁_fst_assoc, hF.1]

variable [IsManifoldProperty P] [Quasicategory snglrNerve]
  [∀ X Y : SnglrFam, KanComplex (SimplicialCategory.sHom X Y)]

/-- The disks over the identity in the slice over a single manifold are a small weakly
contractible shape. -/
theorem isSmallContractibleShape_idPart (y : (mfldTensor B P) _⦋0⦌)
    (hy : (mfldTensor.proj B P).app _ y = NFin.pt 1) :
    IsSmallContractibleShape
      (idPart (mfldTensor.proj B P) (fun v => v ∈ diskFamilies B P) y : SSet.{1}) := by
  have : Quasicategory snglrTensorNerve :=
    inferInstanceAs (Quasicategory (SimplicialNerve SnglrFam))
  have : InnerFibration (show snglrTensorNerve ⟶ nerve FinPtd.{1} from snglrTensorNerve.proj) :=
    innerFibration_of_quasicategory_nerve (D := FinPtd.{1}) _
  have : Quasicategory (fibre snglrTensorNerve.proj (NFin.pt.{1} 1) : SSet.{1}) :=
    quasicategory_fibre (show snglrTensorNerve ⟶ nerve FinPtd.{1} from snglrTensorNerve.proj) _
  let y₀ : (underlying (mfldTensor.proj B P) : SSet.{1}) _⦋0⦌ :=
    ⟨y, (vertex_mem_fibre_iff _ _ _).2 hy⟩
  have key : ∀ {D : (mfldTensor B P).Subcomplex}, D = Disk B P → IsSmallContractibleShape
      ((D.preimage (underlying (mfldTensor.proj B P)).ι).preimage (SSet.overVertex.forget y₀) :
        SSet.{1}) := by
    rintro _ rfl
    exact isSmallContractibleShape_memberDiskSlice (forgetOn_isRightFibration B P) y₀
  exact IsSmallContractibleShape.of_iso
    (fibreSlicePartIso (mfldTensor.proj B P) (fun v => v ∈ diskFamilies B P) y₀ hy)
    (key (fullSubcomplex_mem_diskFamilies B P))

/-- The disks over a family of `B`-manifolds split into small weakly contractible shapes. -/
theorem splitsInto_smallContractibleShapes (x : (mfldTensor B P) _⦋0⦌) :
    SplitsInto (mfldTensor.proj B P) (fun v => v ∈ diskFamilies B P) IsSmallContractibleShape x :=
  have := (forgetOn_isRightFibration B P).innerFibration
  splitsInto_diskFamilies _ isSmallContractibleShape_idPart x

omit [IsManifoldProperty P] [Quasicategory snglrNerve]
  [∀ X Y : SnglrFam, KanComplex (SimplicialCategory.sHom X Y)] in
/-- Restricted to the families of disks, coCartesian edges of manifolds are coCartesian edges of
disks. -/
theorem isCoCartesianEdge_disk (e : (Disk B P : SSet.{1}) _⦋1⦌)
    (he : IsCoCartesianEdge (mfldTensor.proj B P) e.1) : IsCoCartesianEdge (Disk.proj B P) e :=
  isCoCartesianEdge_fullSubcomplex_ι_comp (mfldTensor.proj B P) (diskFamilies B P) e he

/-- A family of disk algebras in a ⊗-presentable infinity-category extends to a family of
symmetric monoidal left Kan extensions from disks. -/
theorem exists_family_extension {C : SSet.{1}} [Quasicategory C] {κ : Cardinal.{0}}
    (hV : SymmetricMonoidalInfinityCategory.IsTensorPresentable κ ⟨V, q, inferInstance⟩)
    (hcyl : ∀ (x : (mfldTensor B P) _⦋0⦌) (f : NFin.{1} _⦋1⦌),
      NFin.δ 1 f = (mfldTensor.proj B P).app _ x → NFin.δ 0 f = NFin.pt 1 →
      ∃ e : (mfldTensor B P) _⦋1⦌, (mfldTensor B P).δ 1 e = x ∧ (mfldTensor.proj B P).app _ e = f ∧
        IsCoCartesianEdge (mfldTensor.proj B P) e ∧
        HasCofinalCylinder (mfldTensor.proj B P) (fun v => v ∈ diskFamilies B P) e)
    (E : (Disk B P : SSet.{1}) ⊗ C ⟶ V) (hE : E ≫ q = fst _ _ ≫ Disk.proj B P)
    (hEs : ∀ c : C _⦋0⦌, IsSymMonFunctor (Disk.proj B P) q (atVertex c ≫ E)) :
    ∃ G : mfldTensor B P ⊗ C ⟶ V, G ≫ q = fst _ _ ≫ mfldTensor.proj B P ∧
      (Disk B P).ι ▷ C ≫ G = E ∧
      ∀ c : C _⦋0⦌, IsSymMonFunctor (mfldTensor.proj B P) q (atVertex c ≫ G) ∧
        IsLeftKanExtendedFromDisks B q (atVertex c ≫ G) := by
  have hπ := isCoCartesianFibration_mfldTensor B P
  have hin : InnerFibration q := hq.isCoCartesianFibration.1
  have : InnerFibration (show V ⟶ nerve FinPtd.{1} from q) := hin
  have : Quasicategory V := quasicategory_of_innerFibration (show V ⟶ nerve FinPtd.{1} from q)
  let Q : (mfldTensor B P) _⦋0⦌ → Prop := fun v => v ∈ diskFamilies B P
  let W := (mfldTensor B P).fullSubcomplex_o Q
  let W' := (mfldTensor B P ⊗ C).fullSubcomplex_o (prodVertices Q C)
  obtain ⟨e, he⟩ : ∃ e : (W : SSet.{1}) ≅ (Disk B P : SSet.{1}), e.hom ≫ (Disk B P).ι = W.ι := by
    have key : ∀ {S T : (mfldTensor B P).Subcomplex}, S = T →
        ∃ e : (S : SSet.{1}) ≅ (T : SSet.{1}), e.hom ≫ T.ι = S.ι := by
      rintro S _ rfl
      exact ⟨Iso.refl _, Category.id_comp _⟩
    exact key (fullSubcomplex_mem_diskFamilies B P)
  let j : (W' : SSet.{1}) ⟶ (Disk B P : SSet.{1}) ⊗ C := (fullSubcomplexProdIso Q).hom ≫ e.hom ▷ C
  have hj : j ≫ (Disk B P).ι ▷ C = W'.ι := by
    rw [Category.assoc, ← MonoidalCategory.comp_whiskerRight, he,
      ← HomologyTheories.fullSubcomplexProdIso_inv_ι, Iso.hom_inv_id_assoc]
  have hg₀ : (j ≫ E) ≫ q = W'.ι ≫ fst _ C ≫ mfldTensor.proj B P :=
    (Category.assoc _ _ _).trans ((congrArg (j ≫ ·) (hE.trans
      (whiskerRight_fst_assoc _ _ _).symm)).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hj)))
  have hpart : ∀ c : C _⦋0⦌, partAt Q c ≫ j = e.hom ≫ atVertex c := fun c => by
    rw [partAt, Category.assoc, Iso.inv_hom_id_assoc, lift_whiskerRight, Category.id_comp,
      comp_lift, Category.comp_id, SSet.comp_const]
  have hA : ∀ (c : C _⦋0⦌) (a : (W : SSet.{1}) _⦋1⦌),
      IsCoCartesianEdge (mfldTensor.proj B P) a.1 →
        IsCoCartesianEdge q ((partAt Q c ≫ j ≫ E).app _ a) := fun c a ha => by
    rw [← Category.assoc, hpart, Category.assoc]
    refine (hEs c).2 _ (isCoCartesianEdge_disk _ ?_)
    exact (congrArg (IsCoCartesianEdge _)
      (congrArg (fun k : (W : SSet.{1}) ⟶ mfldTensor B P => k.app _ a) he)).mpr ha
  obtain ⟨l, hl, Φ, g, -, hΦc, hgq, hg, hres⟩ := exists_parametrised_extension hq hπ
    (exists_coCartesian_lift_diskFamilies B P) (isGoodShapes_isSmallContractibleShape hq hV.2.2.2)
    (fun hK => exists_isColimitCylinder_underlying hq hV.2.2.1.1 hK)
    (fun x _ => splitsInto_smallContractibleShapes x) (j ≫ E) hg₀ hA
  obtain ⟨G, hG, hGE⟩ := hres.exists_extension
  let k := e.inv ▷ C ≫ (fullSubcomplexProdIso Q).inv
  have hk : k ≫ j = 𝟙 ((Disk B P : SSet.{1}) ⊗ C) := by
    simp only [k, j, Category.assoc, Iso.inv_hom_id_assoc]
    rw [← MonoidalCategory.comp_whiskerRight, Iso.inv_hom_id, MonoidalCategory.id_whiskerRight]
  have hGq : G ≫ q = fst _ C ≫ mfldTensor.proj B P := by
    obtain ⟨-, H, -, h₁, hH, -⟩ := id hG
    exact (congrArg (· ≫ q) h₁).symm.trans ((Category.assoc _ _ _).trans
      ((congrArg (ι₁ ≫ ·) hH).trans ((ι₁_fst_assoc _ _).trans hgq)))
  refine ⟨G, hGq, ?_, fun c => ⟨?_, ?_⟩⟩
  · rw [← Category.id_comp ((Disk B P).ι ▷ C), ← hk, Category.assoc k j, hj, Category.assoc, hGE,
      ← Category.assoc, hk, Category.id_comp]
  · refine HomologyTheories.isSymMonFunctor_of_areNaturallyEquivalentOver hin
      (isSymMonFunctor_atVertex_of_extension hΦc hg hq hπ hgq c (fun a ha => ?_) hcyl)
      (hG.precomp_of_quasicategory (atVertex c))
    exact AreNaturallyEquivalentOver.isCoCartesianEdge hin
      (AreNaturallyEquivalentOver.precomp_of_quasicategory hres.symm_of_nerve (partAt Q c))
      (hA c a ha)
  · refine isLeftKanExtendedFromDisks_of_areNaturallyEquivalentOver
      (isLeftKanExtendedFromDisks_iff.2 ⟨?_, fun M => isLeftKanExtendedAt_atVertex_of_extension
        hΦc hg hπ (exists_coCartesian_lift_diskFamilies B P) c M⟩)
      (hG.precomp_of_quasicategory (atVertex c))
    rw [Category.assoc, hgq, atVertex_fst_comp]

end BManifold

end
