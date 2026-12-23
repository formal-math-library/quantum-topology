/-
Extensions from disks to finitary manifolds are symmetric monoidal.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Agree.SliceTerminal
import Canon.HomologyTheories.Proofs.Model.CoCartesian
import Canon.HomologyTheories.Proofs.Monoidal.Colimits
import Canon.HomologyTheories.Proofs.Monoidal.DiscChains
import Canon.HomologyTheories.Proofs.Monoidal.DiscsCofinal
import Canon.HomologyTheories.Proofs.Monoidal.SliceIso
import Canon.HomologyTheories.Proofs.Small.SiftedRetract

/-!
# Extensions from disks are symmetric monoidal

A map on finite families of finitary manifolds over pointed finite sets whose section has colimit
cocones on the disks over every family, and which is symmetric monoidal on disks, is a symmetric
monoidal functor: the open disks of the target of a push index cofinal families of disks over both
of its ends, and their pushes form a transformation.  The proof passes to the operadic nerve of
the manifolds.

See more: Lurie, *Higher algebra*, the proof of Theorem 5.5.2.5.

## Main results

* `HomologyTheories.isSymMonFunctor_of_hasSectionColimit`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Opposite InfinityCat InfinityCat.OperadicNerve
open InfinityCat.Rectification FactorizationHomology
open Canon (SegalGamma)
open Canon.RelativeExtension (sliceCocone vertexValue vertexObj slice)
open FactorizationHomology.Bridge (HasSectionColimit)

namespace HomologyTheories

noncomputable section

variable {n : ℕ} {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}}

/-- An extension from disks with colimit cocones over all families is a symmetric monoidal
functor. -/
theorem isSymMonFunctor_of_hasSectionColimit (hq : IsSymmetricMonoidal q)
    (hV : ∀ K : SSet.{u + 1}, (∀ m, Small.{u} (K.obj m)) → InfinityCat.IsSifted K →
      IsCompatibleWithColimitsOfShape K (𝟙 _) q)
    (hsmall : ∀ x, ¬ IsDiskVertex n x →
      ∃ (K : SSet.{u + 1}) (i : K ⟶ (slice (IsDiskVertex n) x : SSet.{u + 1})),
        (∀ m, Small.{u} (K.obj m)) ∧ SSet.IsSifted_o K ∧ SSet.rightAnodyne i)
    (b : MfldOp.{u} n ⟶ elements q)
    (hb : (b ≫ elementsToRelativeNerve q) ≫ relativeNerveBase (straighten q) = MfldOp.proj n)
    (hcol : ∀ x, ¬ IsDiskVertex n x → HasSectionColimit (IsDiskVertex n) b hb x)
    (hdisks : IsSymMonFunctor ((DiskOp.{u} n).ι ≫ MfldOp.proj n) q
      ((DiskOp.{u} n).ι ≫ b ≫ elementsToTotal q)) :
    IsSymMonFunctor (MfldOp.proj.{u} n) q (b ≫ elementsToTotal q) := by
  let e := operadicIso.{u} n
  let j := e.inv
  let π' := proj (MfldCat.forget.{u} n) MfldCat.continuous_comp
  have hj : j ≫ MfldOp.proj n = π' := operadicIso_inv_comp_proj n
  have hjb : ((j ≫ b) ≫ elementsToRelativeNerve q) ≫ relativeNerveBase (straighten q) = π' :=
    ((Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans
      (congrArg (j ≫ ·) ((Category.assoc _ _ _).symm.trans hb)))).trans hj
  have hjP : ∀ v, IsDiskFamilyVertex n v → IsDiskVertex n (j.app _ v) :=
    fun v => (isDiskVertex_operadicIso_inv v).2
  have hcol' : ∀ (x : (OperadicNerve (MfldCat.forget.{u} n) MfldCat.continuous_comp) _⦋0⦌)
      (c : SegalGamma) (h : vertexObj (π' ≫ toSegalNerve) x ⟶ c),
      SSet.IsColimitCylinder (sliceCocone _ (P := IsDiskFamilyVertex n)
        (sectionOfMap _ hjb) x h)
        (vertexValue _ (sectionOfMap _ hjb) x h) := fun x c h => by
    have : SSet.Quasicategory ((FinPtd.ofSegal.{u + 1} ⋙ straighten q).obj c) :=
      quasicategory_straightenObj hq.isCoCartesianFibration _
    by_cases hx : IsDiskFamilyVertex n x
    · exact Canon.RelativeExtension.isColimitCylinder_sliceCocone_of_prop _ hx h
    · have := isIso_sliceRestrict j hjP (fun v => (isDiskVertex_operadicIso_inv v).1) x
      have hx' : ¬ IsDiskVertex n (j.app _ x) := fun h => hx ((isDiskVertex_operadicIso_inv x).1 h)
      have hc : HasSectionColimit (IsDiskFamilyVertex n) (j ≫ b) hjb x :=
        (hasSectionColimit_comp_iff j hjP hq b hb hjb x (SSet.rightAnodyne.of_isIso _)).2
          (hcol _ hx')
      obtain ⟨K, i, hKs, hK, hi⟩ := hsmall _ hx'
      exact isColimitCylinder_sliceCocone hq _ x (i ≫ inv (sliceRestrict j hjP x))
        ((SSet.rightAnodyne.{u + 1}).comp_mem _ _ hi (SSet.rightAnodyne.of_isIso _)) hK
        (hV K hKs (isSifted_of_isSifted_o hK)) hc h
  have hT := isSymMonFunctor_of_pushDiagrams hq
    (let ⟨S₀, _, h, hu⟩ := MfldCat.exists_empty.{u} n; ⟨S₀, h, hu⟩)
    MfldCat.exists_sum
    (j ≫ b) hjb hcol' (fun A B f hA hB hf => ?_) fun X l α Y inc hY => ?_
  · exact isSymMonFunctor_of_operadicIso hT
  · exact isCoCartesianEdge_app_operadic_edge hdisks f hA hB hf
  · obtain ⟨η, hη, hcc⟩ := exists_pushDiscsTransformation X α Y inc hY
    exact ⟨_, inferInstance, _, _, η, congrArg edge hη, fun t => hcc _,
      isCofinalDiagram_discsFamilyDiagram X (fun i => isCofinal_discsChainsMap _) _
        (isCofinal_sourceDiscs X α Y inc hY),
      isCofinalDiagram_discsFamilyDiagram _ (fun j => isCofinal_discsChainsMap _) _
        (isCofinal_targetDiscs X α Y)⟩

end

end HomologyTheories
