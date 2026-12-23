/-
Multiplicative fully faithful families of endomorphisms of a module category, factored.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.ScalarAction.ClassProducts
import Canon.HigherFusion.GappedBoundary.Proofs.CentreAssembly.TargetLoops
import Canon.HigherFusion.GappedBoundary.Proofs.DoubleLoops.RegularEnd
import Canon.HigherFusion.GappedBoundary.Proofs.ScalarAction.CompositeClasses
import Canon.Lemmas.HigherFusion.GappedBoundary.EndImage

/-!
# Images among the endomorphisms of a label factor through regular modules

A fully faithful functor from endomorphisms exhibited by a fusion category to those of the
1-morphism of a semisimple module category, multiplicative on classes, has the same image as the
whiskerings of the endomorphisms of a regular module along a factorisation through it.

* `HigherFusion.exists_regularWhiskerFactor`: the factorisation.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory HigherCat HigherCat.NUpleSimplicialSpace
open TensorCat HigherFusion.ArrowModule
open BraidedDualizability.Reading
open FusionFieldTheory
open FusionFieldTheory.Dualizable

noncomputable section

namespace HigherFusion

/-- **The image factors through a regular module.** -/
theorem exists_regularWhiskerFactor {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (P : TCPresentation ℂ A) {Ξ : FinTensorCat.{0, 0, 1} ℂ} [IsSemisimple Ξ.carrier]
    {N : FinBimodCat ℂ (FinTensorCat.vect ℂ) Ξ} [IsSemisimple N.carrier]
    {X : NUpleSimplicialSpace.{0} 3} (hX : IsCompleteNFoldSegal X) {u x : X.Obj}
    {f : (X.homSpace u x).Obj} {Φ : FinTensorCat.{0, 0, 1} ℂ} (hΦ : IsFusionCat Φ)
    (EC : EndComparisons (X.homSpace u x) f Φ.carrier)
    (G : hoCat ((X.homSpace u x).homSpace f f) ⥤
      hoCat (twoHom (A.obj (1 : ℕ)) (P.one N) (P.one N))) [G.Full] [G.Faithful]
    (hmul : ∀ t t', hoCat.homMk (G.obj ((compFunctor (isCompleteNFoldSegal_homSpace hX u x)
      f f f).obj (t, t'))).as = hoCat.homMk (G.obj t).as ≫ hoCat.homMk (G.obj t').as)
    (hone : hoCat.homMk (G.obj (hoCat.mk ((X.homSpace u x).idHom f))).as = 𝟙 _) :
    ∃ (Ψ : FinTensorCat.{0, 0, 1} ℂ) (M : FinBimodCat ℂ Ψ Ξ)
      (G' : Ψ.carrier ⥤ hoCat (twoHom (A.obj (1 : ℕ)) (P.one N) (P.one N))),
      IsFusionCat Ψ ∧ IsSemisimple M.carrier ∧ G'.Full ∧ G'.Faithful ∧
        (∀ t, ∃ s, Nonempty (G'.obj s ≅ G.obj t)) ∧
        (∀ s, ∃ t, Nonempty (G'.obj s ≅ G.obj t)) ∧
          HasWhiskerFactor (n := 0) P.complete G' (P.one (vectRegular Ψ)) (P.one M) := by
  let Q := threeFunctor P N N
  have : Q.IsEquivalence := isEquivalence_threeFunctor P N N
  have hQ := isCompleteNFoldSegal_oneHom P (FinTensorCat.vect ℂ) Ξ
  have : LocallySmall.{0} (N ⟶ N) := locallySmall_of_faithful Q
  have := EC.isEquivalence
  let R := EC.realize.asEquivalence
  let g := G ⋙ Q.inv
  have hg : ∀ t, hoCat.homMk (G.obj t).as = hoCat.homMk (P.two (g.obj t)) := fun t =>
    hoCat.homMk_eq_of_isEquivalentObj (isEquivalentObj_of_hoCat_iso
      (isCompleteNFoldSegal_homSpace hQ (P.one N) (P.one N))
      (Q.asEquivalence.counitIso.app (G.obj t)).symm)
  have key : ∀ {F F' : N ⟶ N}, hoCat.homMk (P.two F) = hoCat.homMk (P.two F') →
      Nonempty (F ≅ F') := fun h =>
    (hoCat.nonempty_iso_of_isEquivalentObj ((isEquivalentObj_iff_of_isCompleteNFoldSegal
      (isCompleteNFoldSegal_homSpace hQ (P.one N) (P.one N)) _ _).2
      (π₀_mk_eq_of_homMk_eq hQ h))).map fun i => Q.preimageIso i
  obtain ⟨j₁⟩ := key ((hg _).symm.trans (hone.trans
    ((hoCat.homMk_idHom _).symm.trans (hoCat.homMk_eq_of_isEquivalentObj (P.two_id N)).symm)))
  let F : Φ.carrier ⥤ (EndMonoidal N)ᴹᵒᵖ := (R.inverse ⋙ g) ⋙ mopFunctor _
  have : (mopFunctor (EndMonoidal N)).IsEquivalence :=
    (MonoidalOpposite.mopEquiv _).isEquivalence_functor
  have : F.Full := (inferInstance : ((R.inverse ⋙ g) ⋙ mopFunctor (EndMonoidal N)).Full)
  have : F.Faithful := (inferInstance : ((R.inverse ⋙ g) ⋙ mopFunctor (EndMonoidal N)).Faithful)
  have : IsMultifusion ℂ Φ.carrier := hΦ.1
  obtain ⟨Ψ, ι, _, hΨ, _, _, hι, him⟩ := exists_monoidal_image N F
    ⟨(g.mapIso (EC.realize.preimageIso (R.counitIso.app (𝟙_ Φ.carrier) ≪≫
      (realizeIdIso (n := 0) EC).symm)) ≪≫ j₁).mop⟩
    fun a b => (nonempty_realize_compFunctor (isCompleteNFoldSegal_homSpace hX u x) EC
        (R.inverse.obj b) (R.inverse.obj a)).elim fun m =>
      (key ((hg _).symm.trans ((hmul _ _).trans ((congrArg₂ (· ≫ ·) (hg _) (hg _)).trans
        (homMk_two_comp P _ _))))).map fun j =>
          (g.mapIso (EC.realize.preimageIso (R.counitIso.app (a ⊗ b) ≪≫
            MonoidalCategory.tensorIso (R.counitIso.app a).symm (R.counitIso.app b).symm ≪≫
              m.symm)) ≪≫ j).mop
  let G' : Ψ.carrier ⥤ hoCat (twoHom (A.obj (1 : ℕ)) (P.one N) (P.one N)) :=
    (ι ⋙ unmopFunctor _) ⋙ Q
  have : (unmopFunctor (EndMonoidal N)).IsEquivalence :=
    (MonoidalOpposite.unmopEquiv _).isEquivalence_functor
  have hG : ∀ {s : Ψ.carrier} {t}, (ι.obj s ≅ F.obj (EC.realize.obj t)) →
      Nonempty (G'.obj s ≅ G.obj t) := fun {s t} i =>
    ⟨Q.mapIso (i.unmop ≪≫ g.mapIso
        (EC.realize.preimageIso (R.counitIso.app (EC.realize.obj t)))) ≪≫
      Q.asEquivalence.counitIso.app (G.obj t)⟩
  refine ⟨Ψ, RegularFactor.bimodule ι hι, G', hΨ hΦ.2, ‹IsSemisimple N.carrier›,
    (inferInstance : ((ι ⋙ unmopFunctor _) ⋙ Q).Full),
    (inferInstance : ((ι ⋙ unmopFunctor _) ⋙ Q).Faithful), fun t => ?_, fun s => ?_, ?_⟩
  · obtain ⟨s, ⟨i⟩⟩ := (him.symm ▸ F.obj_mem_essImage _ : ι.essImage (F.obj (EC.realize.obj t)))
    exact ⟨s, hG i⟩
  · obtain ⟨a, ⟨i⟩⟩ := (him ▸ ι.obj_mem_essImage s : F.essImage (ι.obj s))
    exact ⟨R.inverse.obj a, hG (i.symm ≪≫ F.mapIso (R.counitIso.app a).symm)⟩
  · obtain ⟨c, hc⟩ := RegularFactor.exists_composite_regular ι hι
    let J := (endCoord (regularUnit Ψ)).inv
    refine hasWhiskerFactor_induced P c J G' fun s => ?_
    obtain ⟨H, hH⟩ := exists_isInduced c c (J.obj s) (𝟙 _)
    obtain ⟨j⟩ := hc _ H hH
    let i : (J.obj s).toFunctor.obj (𝟙_ Ψ.carrier) ≅ s :=
      (endCoordIso (regularUnit Ψ) (J.obj s)).symm ≪≫
        MonoidalCategory.leftUnitor (C := Ψ.carrier) ((endCoord (regularUnit Ψ)).obj (J.obj s)) ≪≫
          (endCoord (regularUnit Ψ)).asEquivalence.counitIso.app s
    exact ⟨H, hH, ⟨(Q.mapIso (j ≪≫ (ι.mapIso i).unmop)).symm⟩⟩

end HigherFusion

end
