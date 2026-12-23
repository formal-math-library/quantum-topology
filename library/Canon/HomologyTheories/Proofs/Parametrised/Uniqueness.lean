/-
Uniqueness of families of left Kan extensions with a parameter.
-/
import Canon.Bridge.Proofs.InfinityCat.Directions.Gluing
import Canon.HomologyTheories.Proofs.KanExtension.Invariance
import Canon.HomologyTheories.Proofs.KanExtension.SectionColimit
import Canon.HomologyTheories.Proofs.Model.Members
import Canon.HomologyTheories.Proofs.Parametrised.Extension
import Canon.HomologyTheories.Proofs.Parametrised.Members
import Canon.HomologyTheories.Proofs.Parametrised.Restriction

/-!
# Uniqueness of parametrised extensions

An extension to `X ⊗ C`, with colimit cocones, of a map on the part of some vertices of `X` is
equivalent over finite pointed sets to every map with an equivalent part, as soon as at every
parameter both are symmetric monoidal and the latter has colimit cocones at the members of the
families.  For manifolds and disks this says that families of symmetric monoidal left Kan
extensions from disks are determined, up to equivalence, by their restriction to disks.

## Main results

* `HomologyTheories.areNaturallyEquivalentOver_extension`
* `HomologyTheories.areNaturallyEquivalentOver_of_restrict_disks`

See more: Lurie, *Higher topos theory*, Proposition 4.3.2.15.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat InfinityCat.Rectification FactorizationHomology
open FactorizationHomology.Bridge (HasSectionColimit exists_transformation_of_extension)
open Canon (SegalGamma)
open Canon.RelativeExtension (PartialSection under vertexObj vertexValue sliceCocone slice)

noncomputable section

namespace HomologyTheories

section General

variable {X C V : SSet.{u}} {q : V ⟶ NFin.{u}} [hq : IsSymmetricMonoidal q]
  [Quasicategory X] [Quasicategory C] {π : X ⟶ NFin.{u}} {P T : X _⦋0⦌ → Prop}

/-- An extension with a parameter is equivalent to every map equivalent to it on the part, as
soon as both restrict at every parameter to symmetric monoidal functors and the latter has
colimit cocones there at the members of families. -/
theorem areNaturallyEquivalentOver_extension
    (hT : ∀ x, ∃ m, π.app _ x = NFin.pt m ∧ ∀ i : Fin m, ∃ r : X _⦋1⦌,
      X.δ 1 r = x ∧ π.app _ r = (NFin.rho m i).edge ∧ IsCoCartesianEdge π r ∧ T (X.δ 0 r))
    {l : ((X ⊗ C).fullSubcomplex_o (prodVertices P C) : SSet.{u}) ⟶ elements q}
    (hl : l ≫ elementsBase q =
      ((X ⊗ C).fullSubcomplex_o (prodVertices P C)).ι ≫ fst X C ≫ π)
    (Φ : PartialSection ((fst X C ≫ π) ≫ toSegalNerve) (FinPtd.ofSegal.{u} ⋙ straighten q)
      fun {_} _ => True)
    (hΦ : ∀ (d : SegalGamma) {m : SimplexCategoryᵒᵖ}
      (y : (Canon.RelativeExtension.over ((fst X C ≫ π) ≫ toSegalNerve) d : SSet.{u}).obj m)
      (h : under y ∈ ((X ⊗ C).fullSubcomplex_o (prodVertices P C)).obj m),
        Φ.val d y trivial = (liftPartialSection (fst X C ≫ π) l hl).val d y h)
    (hΦc : ∀ v, ¬ prodVertices P C v → ∀ (d : SegalGamma)
      (h : vertexObj ((fst X C ≫ π) ≫ toSegalNerve) v ⟶ d),
      SSet.IsColimitCylinder (sliceCocone _ (P := prodVertices P C) Φ v h) (vertexValue _ Φ v h))
    {g : X ⊗ C ⟶ elements q}
    (hg : AreNaturallyEquivalentOver (relativeNerveBase (straighten q))
      (g ≫ elementsToRelativeNerve q) (mapOfSection Φ))
    (hgc : ∀ c, IsSymMonFunctor π q (atVertex c ≫ g ≫ elementsToTotal q))
    {G : X ⊗ C ⟶ V} (hG : G ≫ q = fst X C ≫ π)
    (hGc : ∀ c, IsSymMonFunctor π q (atVertex c ≫ G))
    (hGx : ∀ c (b : X ⟶ elements q)
      (hb : (b ≫ elementsToRelativeNerve q) ≫ relativeNerveBase (straighten q) = π),
      AreNaturallyEquivalentOver q (b ≫ elementsToTotal q) (atVertex c ≫ G) →
        ∀ x, T x → ¬ P x → HasSectionColimit P b hb x)
    (α : AreNaturallyEquivalentOver q
      (((X ⊗ C).fullSubcomplex_o (prodVertices P C)).ι ≫ G) (l ≫ elementsToTotal q)) :
    AreNaturallyEquivalentOver q (g ≫ elementsToTotal q) G := by
  have : Quasicategory (X ⊗ C) := quasicategory_tensor
  have : InnerFibration (show V ⟶ nerve FinPtd.{u} from q) := hq.isCoCartesianFibration.1
  have : Quasicategory V := quasicategory_of_innerFibration (show V ⟶ nerve FinPtd.{u} from q)
  have := quasicategory_elements (I := FinPtd.{u}) hq.isCoCartesianFibration
  obtain ⟨h, h₀, h₁, hb, b, hbb, hbG, hi⟩ :=
    exists_transformation_of_extension hq hl Φ hΦ hΦc hg hG α
  refine areNaturallyEquivalentOver_of_transformation h h₀ h₁ ?_
    (isInvertibleTransformation_of_members hT h₀ h₁ hb hgc hGc fun x c hx => hi _ fun hP => ?_)
  · rw [hb, ← h₀, Category.assoc, hb, ι₀_fst_assoc]
  have hbc : ((atVertex c ≫ b) ≫ elementsToRelativeNerve q) ≫
      relativeNerveBase (straighten q) = π := by
    rw [Category.assoc, Category.assoc, ← Category.assoc b, hbb]
    exact atVertex_fst_comp c
  rw [← lift_id_const_app_vertex x c]
  refine (hasSectionColimit_atVertex_iff b hbb c hbc x).1 (hGx c _ hbc ?_ x hx hP)
  rw [Category.assoc]
  exact hbG.precomp_of_quasicategory _

end General

section Manifolds

variable {n : ℕ} {C V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}}

/-- The functor of a section with colimit cocones at all vertices is symmetric monoidal at a
parameter as soon as, on the disks, it is equivalent to a family that is symmetric monoidal
there. -/
theorem isSymMonFunctor_atVertex_of_restrict [hq : IsSymmetricMonoidal q]
    (hsymmon : ∀ (b : MfldOp.{u} n ⟶ elements q)
      (hb : (b ≫ elementsToRelativeNerve q) ≫ relativeNerveBase (straighten q) = MfldOp.proj n),
      (∀ x, HasSectionColimit (IsDiskVertex n) b hb x) →
      IsSymMonFunctor ((DiskOp.{u} n).ι ≫ MfldOp.proj n) q
        ((DiskOp.{u} n).ι ≫ b ≫ elementsToTotal q) →
      IsSymMonFunctor (MfldOp.proj.{u} n) q (b ≫ elementsToTotal q))
    (g : MfldOp.{u} n ⊗ C ⟶ elements q)
    (hg : (g ≫ elementsToRelativeNerve q) ≫ relativeNerveBase (straighten q) =
      fst _ C ≫ MfldOp.proj n)
    (hcol : ∀ z, HasSectionColimit (prodVertices (IsDiskVertex n) C) g hg z)
    {G : MfldOp.{u} n ⊗ C ⟶ V} (c : C _⦋0⦌)
    (hG : IsSymMonFunctor (MfldOp.proj.{u} n) q (atVertex c ≫ G))
    (e : AreNaturallyEquivalentOver q
      (((MfldOp.{u} n ⊗ C).fullSubcomplex_o (prodVertices (IsDiskVertex n) C)).ι ≫
        g ≫ elementsToTotal q)
      (((MfldOp.{u} n ⊗ C).fullSubcomplex_o (prodVertices (IsDiskVertex n) C)).ι ≫ G)) :
    IsSymMonFunctor (MfldOp.proj.{u} n) q (atVertex c ≫ g ≫ elementsToTotal q) := by
  have hin : InnerFibration q := hq.isCoCartesianFibration.1
  have : InnerFibration (show V ⟶ nerve FinPtd.{u + 1} from q) := hin
  have : Quasicategory V :=
    quasicategory_of_innerFibration (show V ⟶ nerve FinPtd.{u + 1} from q)
  let j : (DiskOp.{u} n : SSet.{u + 1}) ⟶
      ((MfldOp.{u} n ⊗ C).fullSubcomplex_o (prodVertices (IsDiskVertex n) C) : SSet.{u + 1}) :=
    Subfunctor.lift ((DiskOp.{u} n).ι ≫ atVertex c) (by
      rintro m - ⟨σ, rfl⟩
      exact (fullSubcomplex_isDiskVertex.{u} n).ge _ σ.2)
  have hj : j ≫ ((MfldOp.{u} n ⊗ C).fullSubcomplex_o (prodVertices (IsDiskVertex n) C)).ι =
      (DiskOp.{u} n).ι ≫ atVertex c := rfl
  have hb : ((atVertex c ≫ g) ≫ elementsToRelativeNerve q) ≫
      relativeNerveBase (straighten q) = MfldOp.proj n := by
    rw [Category.assoc, Category.assoc, ← Category.assoc g, hg]
    exact atVertex_fst_comp c
  have e' := e.precomp_of_quasicategory j
  rw [← Category.assoc, hj, ← Category.assoc j, hj] at e'
  simp only [Category.assoc] at e'
  have hd : IsSymMonFunctor ((DiskOp.{u} n).ι ≫ MfldOp.proj n) q
      ((DiskOp.{u} n).ι ≫ atVertex c ≫ G) :=
    ⟨(Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hG.1), fun a ha =>
      hG.2 _ (isCoCartesianEdge_proj_of_isCoCartesianEdge_diskOp a ha)⟩
  rw [← Category.assoc]
  refine hsymmon _ hb
    (fun x => (hasSectionColimit_atVertex_iff g hg c hb x).2 (hcol _)) ?_
  rw [Category.assoc]
  exact isSymMonFunctor_of_areNaturallyEquivalentOver hin hd e'.symm_of_nerve

/-- A map into the simplices with slice sections that is equivalent to a left Kan extension from
disks has a section with a colimit cocone at every manifold. -/
theorem hasSectionColimit_pt_of_leftKanExtendedFromDisks [hq : IsSymmetricMonoidal q]
    {F : MfldOp.{u} n ⟶ V} (hF : LeftKanExtendedFromDisks n q F) (b : MfldOp.{u} n ⟶ elements q)
    (hb : (b ≫ elementsToRelativeNerve q) ≫ relativeNerveBase (straighten q) = MfldOp.proj n)
    (e : AreNaturallyEquivalentOver q (b ≫ elementsToTotal q) F) (M : Mfld.{u} n) :
    HasSectionColimit (IsDiskVertex n) b hb (MfldOp.pt M) := by
  have : InnerFibration (show V ⟶ nerve FinPtd.{u + 1} from q) := hq.isCoCartesianFibration.1
  have : Quasicategory V :=
    quasicategory_of_innerFibration (show V ⟶ nerve FinPtd.{u + 1} from q)
  exact (leftKanExtendedFromDisks_iff_hasSectionColimit b hb).1
    (leftKanExtendedFromDisks_of_areNaturallyEquivalentOver hF e.symm_of_nerve) M

/-- Every family of manifolds has, over each projection to one point, a coCartesian edge to a
single manifold. -/
theorem exists_isCoCartesianEdge_pt (x : (MfldOp.{u} n) _⦋0⦌) :
    ∃ m, (MfldOp.proj n).app _ x = NFin.pt m ∧
      ∀ i : Fin m, ∃ r : (MfldOp.{u} n) _⦋1⦌, (MfldOp.{u} n).δ 1 r = x ∧
        (MfldOp.proj n).app _ r = (NFin.rho m i).edge ∧ IsCoCartesianEdge (MfldOp.proj n) r ∧
          ∃ M, (MfldOp.{u} n).δ 0 r = MfldOp.pt M :=
  ⟨_, MfldOp.proj_app_vertex x, fun i => by
    obtain ⟨r, h₁, h₂, h₃, h₄⟩ := exists_isCoCartesianEdge_member x i
    exact ⟨r, h₁, h₂, h₃, _, h₄⟩⟩

/-- Two families, with a parameter, of symmetric monoidal left Kan extensions from disks that are
equivalent over finite pointed sets on the disks are equivalent over finite pointed sets. -/
theorem areNaturallyEquivalentOver_of_restrict_disks [hq : IsSymmetricMonoidal q]
    [Quasicategory C]
    (hV : ∀ K : SSet.{u + 1}, (∀ m, Small.{u} (K.obj m)) → InfinityCat.IsSifted K →
      IsCompatibleWithColimitsOfShape K (𝟙 _) q)
    (hsmall : ∀ x : (MfldOp.{u} n) _⦋0⦌, ¬ IsDiskVertex n x →
      ∃ (K : SSet.{u + 1}) (i : K ⟶ (slice (IsDiskVertex n) x : SSet.{u + 1})),
        (∀ m, Small.{u} (K.obj m)) ∧ InfinityCat.IsSifted K ∧ SSet.IsSifted_o K ∧
          SSet.rightAnodyne i)
    (hsymmon : ∀ (b : MfldOp.{u} n ⟶ elements q)
      (hb : (b ≫ elementsToRelativeNerve q) ≫ relativeNerveBase (straighten q) = MfldOp.proj n),
      (∀ x, HasSectionColimit (IsDiskVertex n) b hb x) →
      IsSymMonFunctor ((DiskOp.{u} n).ι ≫ MfldOp.proj n) q
        ((DiskOp.{u} n).ι ≫ b ≫ elementsToTotal q) →
      IsSymMonFunctor (MfldOp.proj.{u} n) q (b ≫ elementsToTotal q))
    {G₁ G₂ : MfldOp.{u} n ⊗ C ⟶ V} (hG₁ : G₁ ≫ q = fst _ C ≫ MfldOp.proj n)
    (hG₂ : G₂ ≫ q = fst _ C ≫ MfldOp.proj n)
    (h₁s : ∀ c, IsSymMonFunctor (MfldOp.proj.{u} n) q (atVertex c ≫ G₁))
    (h₂s : ∀ c, IsSymMonFunctor (MfldOp.proj.{u} n) q (atVertex c ≫ G₂))
    (h₁k : ∀ c, LeftKanExtendedFromDisks n q (atVertex c ≫ G₁))
    (h₂k : ∀ c, LeftKanExtendedFromDisks n q (atVertex c ≫ G₂))
    (α : AreNaturallyEquivalentOver q ((DiskOp.{u} n).ι ▷ C ≫ G₁)
      ((DiskOp.{u} n).ι ▷ C ≫ G₂)) :
    AreNaturallyEquivalentOver q G₁ G₂ := by
  have hin : InnerFibration q := hq.isCoCartesianFibration.1
  have : InnerFibration (show V ⟶ nerve FinPtd.{u + 1} from q) := hin
  have : Quasicategory V :=
    quasicategory_of_innerFibration (show V ⟶ nerve FinPtd.{u + 1} from q)
  have : Quasicategory (MfldOp.{u} n) :=
    have := (MfldOp.isCoCartesianFibration_proj.{u} n).1
    have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
    quasicategory_of_innerFibration (MfldOp.proj.{u} n)
  let P := IsDiskVertex.{u} n
  let W := (MfldOp.{u} n ⊗ C).fullSubcomplex_o (prodVertices P C)
  obtain ⟨l, hl, Φ, g, hgb, hΦ, hΦc, hgΦ, -, hcol, hgG, hlG⟩ :=
    exists_parametrised_extension (P := P) hq hV hsmall (W.ι ≫ G₁)
      (by rw [Category.assoc, hG₁])
  -- the inclusion of the part in the disks times the parameters
  let k : (W : SSet.{u + 1}) ⟶ (DiskOp.{u} n : SSet.{u + 1}) ⊗ C :=
    lift (Subfunctor.lift (W.ι ≫ fst _ C) (by
      rintro m - ⟨σ, rfl⟩
      exact (fullSubcomplex_isDiskVertex.{u} n).le _ σ.2)) (W.ι ≫ snd _ C)
  have hk : k ≫ (DiskOp.{u} n).ι ▷ C = W.ι := rfl
  have hgs : ∀ c, IsSymMonFunctor (MfldOp.proj.{u} n) q
      (atVertex c ≫ g ≫ elementsToTotal q) := fun c =>
    isSymMonFunctor_atVertex_of_restrict hsymmon g hgb hcol c (h₁s c) hgG
  have hx : ∀ (F : MfldOp.{u} n ⟶ V), LeftKanExtendedFromDisks n q F →
      ∀ (b : MfldOp.{u} n ⟶ elements q)
        (hb : (b ≫ elementsToRelativeNerve q) ≫ relativeNerveBase (straighten q) = MfldOp.proj n),
        AreNaturallyEquivalentOver q (b ≫ elementsToTotal q) F →
          ∀ x, (∃ M, x = MfldOp.pt M) → ¬ P x → HasSectionColimit P b hb x := by
    rintro F hF b hb e _ ⟨M, rfl⟩ -
    exact hasSectionColimit_pt_of_leftKanExtendedFromDisks hF b hb e M
  have hα := α.precomp_of_quasicategory k
  rw [← Category.assoc, hk, ← Category.assoc k, hk] at hα
  exact (AreNaturallyEquivalentOver.symm_of_nerve
    (areNaturallyEquivalentOver_extension exists_isCoCartesianEdge_pt hl Φ hΦ hΦc hgΦ hgs hG₁ h₁s
      (fun c => hx _ (h₁k c)) hlG.symm_of_nerve)).trans_of_nerve
    (areNaturallyEquivalentOver_extension exists_isCoCartesianEdge_pt hl Φ hΦ hΦc hgΦ hgs hG₂ h₂s
      (fun c => hx _ (h₂k c)) (hlG.trans_of_nerve hα).symm_of_nerve)

end Manifolds

end HomologyTheories

end
