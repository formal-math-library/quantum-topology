/-
Homology theories for manifolds with a structure on their basics are determined by the disks.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Conical.Theories.Detection
import Canon.Bridge.Proofs.FactorizationHomology.Conical.Theories.Evaluation
import Canon.Bridge.Proofs.FactorizationHomology.Conical.Theories.Extension
import Canon.Bridge.Proofs.InfinityCat.DiskKanExtension.Uniqueness

/-!
# Homology theories are determined by their restriction to disks

Suppose that symmetric monoidal left Kan extensions from disks are excisive and continuous.  As
the disks detect invertibility between excisive continuous functors, such a functor then receives
an equivalence from the extension of its restriction to disks, so it is a left Kan extension from
disks, and two families of such functors with equivalent restrictions to disks are equivalent.  In
particular a family extending all algebras gives back every homology theory from its restriction.

See more: Ayala–Francis–Tanaka, *Factorization homology of stratified spaces*, §2.

## Main results

* `BManifold.isLeftKanExtendedFromDisks_of_isExcisive`
* `BManifold.areNaturallyEquivalentOver_of_restrict_disks`
* `BManifold.areNaturallyEquivalentOver_evalHomologyTheory`
-/

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Topology
  InfinityCat InfinityCat.Rectification InfinityCat.DiskKanExtension
open HomologyTheories (atVertex prodVertices)

noncomputable section

namespace BManifold

variable {B : CategoryOfBasics} {P : ∀ (X : Type) [TopologicalSpace X], Prop}
  {V : SSet.{1}} {q : V ⟶ NFin.{1}} [hq : IsSymmetricMonoidal q]
  [IsManifoldProperty P] [Quasicategory snglrNerve]
  [∀ X Y : SnglrFam, KanComplex (SimplicialCategory.sHom X Y)]
  {κ : Cardinal.{0}}
  (hP : ∀ {X : Type} [TopologicalSpace X], P X → SecondCountableTopology X)
  (hV : SymmetricMonoidalInfinityCategory.IsTensorPresentable κ ⟨V, q, inferInstance⟩)
  (hcyl : ∀ (x : (mfldTensor B P) _⦋0⦌) (f : NFin.{1} _⦋1⦌),
    NFin.δ 1 f = (mfldTensor.proj B P).app _ x → NFin.δ 0 f = NFin.pt 1 →
    ∃ e : (mfldTensor B P) _⦋1⦌, (mfldTensor B P).δ 1 e = x ∧ (mfldTensor.proj B P).app _ e = f ∧
      IsCoCartesianEdge (mfldTensor.proj B P) e ∧
      HasCofinalCylinder (mfldTensor.proj B P) (fun v => v ∈ diskFamilies B P) e)
  (hexc : ∀ {F : mfldTensor B P ⟶ V}, IsSymMonFunctor (mfldTensor.proj B P) q F →
    IsLeftKanExtendedFromDisks B q F → IsExcisive B q F)
  (hcont : ∀ {F : mfldTensor B P ⟶ V}, IsSymMonFunctor (mfldTensor.proj B P) q F →
    IsLeftKanExtendedFromDisks B q F → IsContinuous B q F)

include hP hV hcyl hexc hcont

/-- An excisive continuous functor is a left Kan extension from disks: it is equivalent to the
extension of its restriction to them. -/
theorem isLeftKanExtendedFromDisks_of_isExcisive {F : mfldTensor B P ⟶ V}
    (hF : IsExcisive B q F) (hF' : IsContinuous B q F) :
    IsLeftKanExtendedFromDisks B q F := by
  have : InnerFibration q := hq.isCoCartesianFibration.1
  have : Quasicategory NFin.{1} := inferInstanceAs (Quasicategory (nerve FinPtd.{1}))
  have : Quasicategory V := quasicategory_of_innerFibration q
  obtain ⟨F₀, hs, hk, h, h₀, h₁, hh, hi⟩ := exists_symMon_transformation
    (isCoCartesianFibration_mfldTensor B P) (exists_coCartesian_lift_diskFamilies B P)
    (isGoodShapes_isSmallContractibleShape hq hV.2.2.2)
    (fun hK => exists_isColimitCylinder_underlying hq hV.2.2.1.1 hK)
    (fun x _ => splitsInto_smallContractibleShapes x) hcyl hF.1.1 (fun e he => hF.1.2 e.1 he)
  have hlke : IsLeftKanExtendedFromDisks B q F₀ :=
    isLeftKanExtendedFromDisks_iff.2 ⟨hs.1, hk⟩
  refine isLeftKanExtendedFromDisks_of_areNaturallyEquivalentOver hlke
    (areNaturallyEquivalentOver_of_transformation (q := q) h h₀ h₁ (by rw [hh, ← hs.1])
      ((isInvertibleTransformation_iff_edges h).2 fun v => ?_))
  exact isEquivalenceEdge_track_of_disks hP (hexc hs hlke) hF (hcont hs hlke) hF' h₀ h₁ hh
    (fun x hx => hi x ((InfinityCat.vertex_mem_fullSubcomplex_iff x).1 hx)) v

/-- Two families of excisive continuous functors are equivalent as soon as they are on disks. -/
theorem areNaturallyEquivalentOver_of_restrict_disks {C : SSet.{1}} [Quasicategory C]
    {G₁ G₂ : mfldTensor B P ⊗ C ⟶ V} (hG₁ : G₁ ≫ q = fst _ C ≫ mfldTensor.proj B P)
    (hG₂ : G₂ ≫ q = fst _ C ≫ mfldTensor.proj B P)
    (h₁ : ∀ c : C _⦋0⦌, IsExcisive B q (atVertex c ≫ G₁) ∧ IsContinuous B q (atVertex c ≫ G₁))
    (h₂ : ∀ c : C _⦋0⦌, IsExcisive B q (atVertex c ≫ G₂) ∧ IsContinuous B q (atVertex c ≫ G₂))
    (α : AreNaturallyEquivalentOver q ((Disk B P).ι ▷ C ≫ G₁) ((Disk B P).ι ▷ C ≫ G₂)) :
    AreNaturallyEquivalentOver q G₁ G₂ := by
  have : InnerFibration q := hq.isCoCartesianFibration.1
  have : Quasicategory NFin.{1} := inferInstanceAs (Quasicategory (nerve FinPtd.{1}))
  have : Quasicategory V := quasicategory_of_innerFibration q
  let Q : (mfldTensor B P) _⦋0⦌ → Prop := fun v => v ∈ diskFamilies B P
  let W' := (mfldTensor B P ⊗ C).fullSubcomplex_o (prodVertices Q C)
  let k : (W' : SSet.{1}) ⟶ (Disk B P : SSet.{1}) ⊗ C :=
    lift (Subfunctor.lift (W'.ι ≫ fst _ C) (by
      rintro m - ⟨σ, rfl⟩
      exact (fullSubcomplex_mem_diskFamilies B P).le _ σ.2)) (W'.ι ≫ snd _ C)
  have hk : k ≫ (Disk B P).ι ▷ C = W'.ι := rfl
  have hα := α.precomp_of_quasicategory k
  rw [← Category.assoc, hk, ← Category.assoc k, hk] at hα
  have hlke : ∀ {F : mfldTensor B P ⟶ V}, IsExcisive B q F → IsContinuous B q F → ∀ M,
      IsLeftKanExtendedAt q (mfldTensor.proj B P) ((mfldTensor B P).fullSubcomplex_o Q) F M :=
    fun h h' => (isLeftKanExtendedFromDisks_iff.1
      (isLeftKanExtendedFromDisks_of_isExcisive hP hV hcyl hexc hcont h h')).2
  exact areNaturallyEquivalentOver_of_restrict (isCoCartesianFibration_mfldTensor B P)
    (exists_coCartesian_lift_diskFamilies B P) (isGoodShapes_isSmallContractibleShape hq hV.2.2.2)
    (fun hK => exists_isColimitCylinder_underlying hq hV.2.2.1.1 hK)
    (fun x _ => splitsInto_smallContractibleShapes x) hcyl hG₁ hG₂
    (fun c => (h₁ c).1.1) (fun c => (h₂ c).1.1)
    (fun c => hlke (h₁ c).1 (h₁ c).2) (fun c => hlke (h₂ c).1 (h₂ c).2) hα

/-- A family extending all disk algebras by excisive continuous functors gives back every
homology theory from its restriction to disks. -/
theorem areNaturallyEquivalentOver_evalHomologyTheory
    {G : mfldTensor B P ⊗ (AlgDisk B q P).obj ⟶ V} (hG : G ≫ q = fst _ _ ≫ mfldTensor.proj B P)
    (hex : ∀ A : (AlgDisk B q P).obj _⦋0⦌,
      IsExcisive B q (atVertex A ≫ G) ∧ IsContinuous B q (atVertex A ≫ G))
    (hev : (Disk B P).ι ▷ (AlgDisk B q P).obj ≫ G = evalAlgDisk B P q)
    (res : HomologyTheory B q P ⟶ AlgDisk B q P) (hres : IsDiskRestriction q res) :
    AreNaturallyEquivalentOver q (mfldTensor B P ◁ res.hom ≫ G) (evalHomologyTheory B P q) := by
  have : InnerFibration q := hq.isCoCartesianFibration.1
  have : Quasicategory NFin.{1} := inferInstanceAs (Quasicategory (nerve FinPtd.{1}))
  have : Quasicategory V := quasicategory_of_innerFibration q
  have : Quasicategory (HomologyTheory B q P).obj := (HomologyTheory B q P).property
  refine areNaturallyEquivalentOver_of_restrict_disks hP hV hcyl hexc hcont
    (by rw [Category.assoc, hG, whiskerLeft_fst_assoc]) (evalHomologyTheory_comp_proj B P q)
    (fun F => ?_) (fun F => ?_) ?_
  · rw [lift_whiskerLeft_assoc, const_comp]
    exact hex _
  · rw [lift_const_evalHomologyTheory]
    exact (InfinityCat.vertex_mem_fullSubcomplex_iff _).1 F.2
  · rw [whiskerRight_comp_whiskerLeft_comp hres hev]
    exact AreNaturallyEquivalentOver.refl_of_quasicategory q _

end BManifold

end
