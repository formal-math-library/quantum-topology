import Canon.Bridge.Proofs.HigherCat.Completion.UnderlyingMonoid
import Canon.HigherCat.DwyerKan.Witnesses.LevelwiseEquivalence
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Cells.Labelling
import Canon.TensorCat.TC.Presentation.Proofs.Strings.CompletedModel

/-!
# Labelled models of completions

The completions of the fold Segal spaces underlying a diagram of uple Segal spaces with a labelling
by the anchored strings of finite tensor categories have injectively fibrant models with a
labelling.

## Main definitions and results

* `ComparisonTheorems.TCPresentation.HasLabelledModel`
* `ComparisonTheorems.TCPresentation.IsLabelling.hasLabelledModel`
-/

universe w v

noncomputable section

open CategoryTheory Simplicial Opposite Canon Canon.MultiSimplicialSpace Canon.GammaSpace
open HigherCat (underlyingSegal NUpleSimplicialSpace IsSymmetricMonoidalComplete)
open HigherCat.Bridge
open BraidedDualizability.BrTensModel.Small (UTrans UHom)

namespace ComparisonTheorems.TCPresentation

/-- An injectively fibrant diagram whose functor on Segal's category is symmetric monoidal complete
is a symmetric monoidal complete fold Segal space. -/
theorem isSymmetricMonoidalCompleteNFoldSegalSpace_of_ofGammaSpace {n : ℕ} {Z : GammaSpace.{w} n}
    (hZ : IsInjectivelyFibrant Z) (h : IsSymmetricMonoidalComplete (ofGammaSpace Z)) :
    Z.IsSymmetricMonoidalCompleteNFoldSegalSpace := by
  have kA : ∀ m K, SSet.KanComplex (((ofGammaSpace Z).obj m).obj K) := fun m K ↦ hZ.kanComplex_obj _
  refine ⟨(CobordismLurie.Completion.isSymmetricMonoidal_toGammaSpace h.1 kA).of_levelwise
    (F := (toGammaSpaceOfGammaSpace Z).hom) (fun p ↦ IsWeakEquivalence.of_isIso _)
      hZ.kanComplex_obj, fun m ↦ canon_isCompleteNFoldSegalSpace (h.2 m)⟩

/-- A functor on Segal's category joined by a zigzag of levelwise weak equivalences to a symmetric
monoidal complete one is so. -/
theorem isSymmetricMonoidalComplete_of_eqvGen {n : ℕ}
    {X Y : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{w} n}
    (h : Relation.EqvGen (fun X Y : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{w} n ↦
      ∃ f : X ⟶ Y, ∀ m K, HigherCat.IsWeakEquivalence ((f.app m).app K)) X Y)
    (hX : IsSymmetricMonoidalComplete X) (kY : ∀ m K, SSet.KanComplex ((Y.obj m).obj K)) :
    IsSymmetricMonoidalComplete Y := by
  obtain ⟨E, a, b, hE, ha, hb⟩ := exists_gammaSpan_of_eqvGen h (fun m K ↦ (hX.2 m).2.1 K.unop) kY
  exact BraidedDualizability.BrTensModel.Small.isSymmetricMonoidalComplete_target b kY hb
    (BraidedDualizability.Transport.isSymmetricMonoidalComplete_of_levelwise a hE ha hX)

/-- A functor on Segal's category with Kan levels has a levelwise weak equivalence to an injectively
fibrant diagram. -/
theorem exists_fibrantDiagram {n : ℕ} (T : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{w} n)
    (kT : ∀ m K, SSet.KanComplex ((T.obj m).obj K)) :
    ∃ (X : GammaSpace.{w} n) (η : toGammaSpace T ⟶ X), IsInjectivelyFibrant X ∧
      IsLevelwiseWeakEquivalence η ∧ ∃ t : T ⟶ ofGammaSpace X,
        ∀ m K, HigherCat.IsWeakEquivalence ((t.app m).app K) := by
  obtain ⟨X, η, -, hX, hη⟩ := InjectiveReplacement.exists_replacement (Y := toGammaSpace T)
    fun p ↦ kT _ p.2
  refine ⟨X, η, hX, hη, CobordismLurie.Completion.toDiagramAndBack T ≫
    Functor.whiskerLeft toCanonGamma (Functor.curry.map η), fun m K ↦ ?_⟩
  exact (HigherCat.isWeakEquivalence_of_isIso ((toGammaSpaceLevel T m).inv.app K)).comp
    ((isWeakEquivalence_iff _).1 (hη (SegalGamma.mk m, K)))

/-- The completion of the fold Segal spaces underlying a functor has an injectively fibrant model
that is a completion of those underlying any weakly equivalent functor. -/
theorem exists_fibrantCompletion {n : ℕ} [NeZero n]
    {T C X : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{w} n}
    (hT : ∀ m, HigherCat.IsNUpleSegal (T.obj m)) (j : T ⋙ underlyingSegal n ⟶ C)
    (hj : ∀ m, HigherCat.IsCompletion (j.app m)) (hC : IsSymmetricMonoidalComplete C) (t : T ⟶ X)
    (kT : ∀ m K, SSet.KanComplex ((T.obj m).obj K)) (kX : ∀ m K, SSet.KanComplex ((X.obj m).obj K))
    (ht : ∀ m K, HigherCat.IsWeakEquivalence ((t.app m).app K)) :
    ∃ (Z : GammaSpace.{w} n) (i : X ⋙ underlyingSegal n ⟶ ofGammaSpace Z),
      (∀ m, HigherCat.IsCompletion (i.app m)) ∧ IsInjectivelyFibrant Z ∧
        Z.IsSymmetricMonoidalCompleteNFoldSegalSpace ∧
          Relation.EqvGen (fun X Y : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{w} n ↦
            ∃ f : X ⟶ Y, ∀ m K, HigherCat.IsWeakEquivalence ((f.app m).app K)) C
              (ofGammaSpace Z) := by
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.succ_pred (NeZero.ne n)).symm⟩
  obtain ⟨B, i, hi, -⟩ := exists_completion_underlyingSegal X fun m ↦
    (HigherCat.isNUpleSegal_iff_of_levelwise (t.app m) (kT m) (kX m) (ht m)).1 (hT m)
  have hCB := eqvGen_of_isCompletion (.rel _ _ ⟨Functor.whiskerRight t (underlyingSegal (n + 1)),
      fun m ↦ HigherCat.isWeakEquivalence_underlyingSegal_map_app (n + 1) _ _ (t.app m) (kT m)
        (kX m) (ht m)⟩)
    (fun m ↦ HigherCat.kanComplex_underlyingSegal_obj (n + 1) _ (kT m))
    (fun m ↦ HigherCat.kanComplex_underlyingSegal_obj (n + 1) _ (kX m)) j i hj hi
  have hB : IsSymmetricMonoidalComplete B := isSymmetricMonoidalComplete_of_eqvGen hCB hC
    fun m K ↦ (hi m).2.1.2.1 K.unop
  obtain ⟨Z, r, hr, hZ, hsym⟩ := TensorCat.exists_fibrantModel hB
  have hB' := isSymmetricMonoidalComplete_ofGammaSpace hsym
  exact ⟨Z, i ≫ r, fun m ↦ ⟨(hi m).1, hB'.2 m, (hi m).2.2.comp_of_isNFoldSegal
      (HigherCat.isDwyerKanEquivalence_of_forall_isWeakEquivalence (r.app m)
        (fun K ↦ (hB.2 m).2.1 K.unop) (fun K ↦ (hB'.2 m).2.1 K.unop) (hr m)) (hB'.2 m).1⟩,
    hZ, hsym, .trans _ _ _ hCB (.rel _ _ ⟨r, hr⟩)⟩

variable {k : Type w} [Field k] {P : TensorMoritaDiagram.{w}} {d : TensorMoritaCellData k P}
  {T C : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{v} 3}
  {U : UTrans P.stringSpace.anchored (toGammaSpace T)}

variable (d C) in
/-- A functor on Segal's category has a labelled model when it is joined by a zigzag of levelwise
weak equivalences to an injectively fibrant symmetric monoidal complete fold Segal space with a
labelling. -/
def HasLabelledModel : Prop :=
  ∃ (Z : GammaSpace.{v} 3) (V : UTrans P.stringSpace.anchored Z),
    IsInjectivelyFibrant Z ∧ Z.IsSymmetricMonoidalCompleteNFoldSegalSpace ∧ IsLabelling d V ∧
      Relation.EqvGen (fun X Y : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{v} 3 ↦
        ∃ f : X ⟶ Y, ∀ m K, HigherCat.IsWeakEquivalence ((f.app m).app K)) C (ofGammaSpace Z)

/-- Completions of the fold Segal spaces underlying a labelled diagram have labelled models. -/
theorem IsLabelling.hasLabelledModel (hU : IsLabelling d U)
    (kT : ∀ m K, SSet.KanComplex ((T.obj m).obj K)) (hT : ∀ m, HigherCat.IsNUpleSegal (T.obj m))
    (j : T ⋙ underlyingSegal 3 ⟶ C) (hj : ∀ m, HigherCat.IsCompletion (j.app m))
    (hC : IsSymmetricMonoidalComplete C) : HasLabelledModel d C := by
  obtain ⟨X, η, hX, hη, t, ht⟩ := exists_fibrantDiagram T kT
  obtain ⟨Z, i, hi, hZ, hsym, hCZ⟩ := exists_fibrantCompletion hT j hj hC t kT
    (fun m K ↦ hX.kanComplex_obj _) ht
  have hU' := hU.comp_ofHom (fun p ↦ kT (fromCanonGamma.obj p.1) p.2) hX hη
  exact ⟨Z, _, hZ, hsym, hU'.completed hX hZ i hi, hCZ⟩

end ComparisonTheorems.TCPresentation
