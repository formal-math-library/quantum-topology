/-
Bicategories whose morphisms are bimodule functors over vector spaces.
-/
import Canon.CobordismLurie.HomotopyBicategory.Proofs.AdjunctionTransfer
import Canon.HigherFusion.GappedBoundary.Proofs.UnitDecomposition.UnitSplitting
import Canon.Lemmas.FusionFieldTheory.Dualizable.FunctorCategory.SimpleBasis
import Canon.Lemmas.FurtherProofs.CatC.Proofs.TwoVectTransfer
import Canon.Lemmas.TensorCat.ModuleAdjoint.AdjointChain
import Canon.Lemmas.TensorCat.TCSep.VectSeparable
import Canon.Lemmas.TensorCat.VecEndofunctor

/-!
# 2-vector spaces from bimodule categories over vector spaces

A bicategory consists of 2-vector spaces when its categories of morphisms are those of semisimple
bimodule categories over vector spaces, compatibly with composition.  Nothing is asked of the
associators.

## Main results

* `FurtherProofs.CatC.isSimpleBasis_line`: the line is the simple vector space.
* `FurtherProofs.CatC.hasFiniteCoproducts_vectHom`: bimodule functors have finite sums.
* `FurtherProofs.CatC.exists_isTwoVect_of_transfer`: the criterion.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory HigherFusion TensorCat Bicategory
open FusionFieldTheory FusionFieldTheory.Dualizable

universe w v

noncomputable section

namespace FurtherProofs.CatC

/-- The line is the simple vector space. -/
theorem isSimpleBasis_line : IsSimpleBasis fun _ : Unit => FGModuleCat.of ℂ ℂ where
  id_ne_zero _ h := one_ne_zero (α := ℂ) (congrArg (fun f => f.hom.hom (1 : ℂ)) h)
  exists_smul _ f := ⟨f.hom.hom (1 : ℂ), FGModuleCat.hom_ext (LinearMap.ext_ring (by
    change f.hom.hom (1 : ℂ) = f.hom.hom (1 : ℂ) • (1 : ℂ)
    simp))⟩
  eq_zero r r' h := absurd (Subsingleton.elim r r') h
  exists_sum V := by
    let β := Module.finBasis ℂ V
    refine ⟨Module.finrank ℂ V, fun _ => (), fun k => pointHom V (β k), fun k => coordHom β k,
      fun k => ?_, fun k l h => ?_, sum_coordHom_comp_pointHom β⟩
    · rw [pointHom_comp_coordHom]
      simp
    · rw [pointHom_comp_coordHom]
      simp [Finsupp.single_eq_of_ne h.symm]

/-- Between semisimple bimodule categories over vector spaces linear functors are bimodule
functors. -/
theorem exists_toFunctor_eq (M N : FinBimodCat ℂ (FinTensorCat.vect ℂ) (FinTensorCat.vect ℂ))
    [TensorCat.IsSemisimple M.carrier] (G : M.carrier ⥤ N.carrier) [G.Additive] [G.Linear ℂ] :
    ∃ F : M ⟶ N, F.toFunctor = G := by
  have := M.isFiniteAbelian
  have := N.isFiniteAbelian
  let : MonoidalLeftAction (FGModuleCat.{0} ℂ) M.carrier := M.leftAction
  let : MonoidalRightAction (FGModuleCat.{0} ℂ) M.carrier := M.rightAction
  let : BimoduleCategory (FGModuleCat.{0} ℂ) (FGModuleCat.{0} ℂ) M.carrier := M.bimodule
  let : MonoidalLeftAction (FGModuleCat.{0} ℂ) N.carrier := N.leftAction
  let : MonoidalRightAction (FGModuleCat.{0} ℂ) N.carrier := N.rightAction
  let : BimoduleCategory (FGModuleCat.{0} ℂ) (FGModuleCat.{0} ℂ) N.carrier := N.bimodule
  exact FiniteModules.exists_bimoduleFunctor_of_isRightExactLinear
    (M := M.carrier) (N := N.carrier) M.leftAction_bilinear N.leftAction_bilinear
    M.rightAction_bilinear N.rightAction_bilinear
    (⟨inferInstance, inferInstance,
      preservesFiniteColimits_of_isSemisimple_of_isLocallyFinite ℂ G⟩ : IsRightExactLinear ℂ G)

/-- Bimodule functors out of a semisimple bimodule category over vector spaces have finite sums. -/
theorem hasFiniteCoproducts_vectHom
    (M N : FinBimodCat ℂ (FinTensorCat.vect ℂ) (FinTensorCat.vect ℂ))
    [TensorCat.IsSemisimple M.carrier] : HasFiniteCoproducts (M ⟶ N) := by
  have := N.isFiniteAbelian.abelian
  have : HasFiniteBiproducts N.carrier := Abelian.hasFiniteBiproducts
  have : HasFiniteBiproducts (M.carrier ⥤ N.carrier) := HasFiniteBiproducts.of_hasFiniteProducts
  have : HasFiniteBiproducts (M ⟶ N) := ⟨fun n => ⟨fun F => by
    have h1 := fun k => (F k).isRightExactLinear.1
    have h2 := fun k => (F k).isRightExactLinear.2.1
    obtain ⟨P, π, ι, h3, h4⟩ : ∃ (P : M.carrier ⥤ N.carrier) (π : ∀ k, P ⟶ (F k).toFunctor)
        (ι : ∀ k, (F k).toFunctor ⟶ P), (∀ k l, ι k ≫ π l = if h : k = l then
          eqToHom (congrArg (fun k => (F k).toFunctor) h) else 0) ∧ ∑ k, π k ≫ ι k = 𝟙 P :=
      ⟨_, biproduct.π fun k => (F k).toFunctor, biproduct.ι fun k => (F k).toFunctor,
        fun k l => biproduct.ι_π _ k l, biproduct.total⟩
    have h5 : ∀ m, ∑ k, (π k).app m ≫ (ι k).app m = 𝟙 (P.obj m) := fun m => by
      simpa [NatTrans.app_sum] using congrArg (NatTrans.app · m) h4
    have h6 : ∀ {m m' : M.carrier} (f : m ⟶ m'),
        P.map f = ∑ k, (π k).app m ≫ (F k).toFunctor.map f ≫ (ι k).app m' := fun {m m'} f => by
      rw [← Category.id_comp (P.map f), ← h5, Preadditive.sum_comp]
      simp
    have : P.Additive := ⟨fun {m m' f g} => by
      rw [h6 (f + g), h6 f, h6 g, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by
        rw [Functor.map_add, Preadditive.add_comp, Preadditive.comp_add]⟩
    have : P.Linear ℂ := ⟨fun {m m'} f z => by
      rw [h6 (z • f), h6 f, Finset.smul_sum]
      exact Finset.sum_congr rfl fun k _ => by
        rw [Functor.map_smul, Linear.smul_comp, Linear.comp_smul]⟩
    obtain ⟨G, rfl⟩ := exists_toFunctor_eq M N P
    let b : Bicone F :=
      { pt := G
        π := fun k => ⟨π k, isBimoduleTransformation_vect (π k)⟩
        ι := fun k => ⟨ι k, isBimoduleTransformation_vect (ι k)⟩
        ι_π := fun k l => BimoduleFunctor.hom_ext ((h3 k l).trans (by
          by_cases h : k = l
          · subst h
            simp
            rfl
          · simp [h]
            rfl)) }
    exact ⟨b, isBilimitOfTotal b (BimoduleFunctor.hom_ext (NatTrans.ext (funext fun m =>
      (sum_val_app _ _ m).trans (h5 m))))⟩⟩⟩
  infer_instance

/-- The endomorphisms of the regular bimodule category are vector spaces. -/
theorem exists_fullyFaithful_of_eq {M : FinBimodCat ℂ (FinTensorCat.vect ℂ) (FinTensorCat.vect ℂ)}
    (h : M = FinBimodCat.regular (FinTensorCat.vect ℂ)) :
    ∃ F : (M ⟶ M) ⥤ FGModuleCat ℂ, F.Full ∧ F.Faithful ∧
      Nonempty (F.obj (𝟙 M) ≅ FGModuleCat.of ℂ ℂ) := by
  subst h
  have := isEquivalence_evalAt_unit (FinBimodCat.regular (FinTensorCat.vect ℂ))
  exact ⟨ArrowModule.evalAt (FinBimodCat.regular (FinTensorCat.vect ℂ))
    (M := FinBimodCat.regular (FinTensorCat.vect ℂ)) (𝟙_ (FinTensorCat.vect ℂ).carrier),
    this.full, this.faithful, ⟨Iso.refl _⟩⟩

/-- A transfer for some of the objects. -/
def transferComap {T : Type*} [Bicategory T] {B : Type*} [Bicategory B] {ι κ : Type} {q : ι → T}
    {p : ι → B} (Φ : HomTransfer q p) (g : κ → ι) :
    HomTransfer (fun i => q (g i)) fun i => p (g i) where
  equiv i j := Φ.equiv (g i) (g j)
  compIso f f' := Φ.compIso f f'
  idIso i := Φ.idIso (g i)
  compIso_natural_left φ f := Φ.compIso_natural_left φ f
  compIso_natural_right := fun {_ _ _} f {_ _} ψ => Φ.compIso_natural_right f ψ

/-- **2-vector spaces from bimodule categories.**  A bicategory whose categories of morphisms are
those of semisimple bimodule categories over vector spaces consists of 2-vector spaces. -/
theorem exists_isTwoVect_of_transfer {B : Type} [Bicategory.{w, v} B] {e : B}
    {M : B → FinBimodCat ℂ (FinTensorCat.vect ℂ) (FinTensorCat.vect ℂ)}
    (hM : ∀ b, TensorCat.IsSemisimple (M b).carrier)
    (he : M e = FinBimodCat.regular (FinTensorCat.vect ℂ))
    (Φ : HomTransfer M fun b : B => b) :
    ∃ (_ : Preadditive (e ⟶ e)) (_ : Linear ℂ (e ⟶ e)), IsTwoVect e := by
  obtain ⟨F, _, _, ⟨i⟩⟩ := exists_fullyFaithful_of_eq he
  obtain ⟨_, _, hs⟩ := exists_isSimpleBasis ((Φ.equiv e e).inverse ⋙ F)
    (fun _ : Unit => F.mapIso ((Φ.equiv e e).inverse.mapIso (Φ.idIso e) ≪≫
      ((Φ.equiv e e).unitIso.app (𝟙 (M e))).symm) ≪≫ i) isSimpleBasis_line
  have hadj : ∀ {a b : B} {f : M a ⟶ M b} {g : M b ⟶ M a}, Bicategory.Adjunction f g →
      Nonempty (Bicategory.Adjunction (Φ.obj f) (Φ.obj g)) := fun {a b f g} adj => by
    have hV := FinTensorCat.isSeparable_vect (k := ℂ)
    let Ψ := transferComap Φ (fun i : Bool => cond i b a)
    have : ∀ i j : Bool, HasKernels (M (cond i b a) ⟶ M (cond j b a)) := fun i j =>
      hasKernels_hom hV hV
    have : ∀ i j : Bool, SplitMonoCategory (M (cond i b a) ⟶ M (cond j b a)) := fun i j =>
      splitMonoCategory_hom hV hV
    exact Ψ.nonempty_adjunction
      (fun i j => (exists_simpleBasis_functorCategory hV hV).some) (i₀ := false) (j₀ := true)
      (fun y a => FinBimodCat.exists_leftAdjoint_of_isSemisimple _) adj
  refine ⟨_, _, hs, fun {a b} f => ?_, fun {a b} f => ?_, fun a b => ?_, fun a => ?_⟩
  · obtain ⟨r, ⟨adj⟩⟩ :=
      FinBimodCat.exists_rightAdjoint_of_isSemisimple ((Φ.equiv a b).inverse.obj f)
    exact .mk (CobordismLurie.HomotopyBicategory.nonempty_adjunction_congr
      ((Φ.equiv a b).counitIso.app f) (Iso.refl _) (hadj adj)).some
  · obtain ⟨r, ⟨adj⟩⟩ :=
      FinBimodCat.exists_leftAdjoint_of_isSemisimple ((Φ.equiv a b).inverse.obj f)
    exact .mk (CobordismLurie.HomotopyBicategory.nonempty_adjunction_congr (Iso.refl _)
      ((Φ.equiv a b).counitIso.app f) (hadj adj)).some
  · have := hM a
    have := hasFiniteCoproducts_vectHom (M a) (M b)
    exact ⟨fun n => Adjunction.hasColimitsOfShape_of_equivalence (Φ.equiv a b).inverse⟩
  · have h1 : (fun i : Bool => M (cond i a e)) =
        fun i : Bool => cond i (M a) (FinBimodCat.regular (FinTensorCat.vect ℂ)) :=
      funext fun i => by cases i <;> simp [he]
    obtain ⟨S⟩ := UnitSplitting.nonempty_of_transfer (a := e) (b := a) (hM a)
      (h1 ▸ transferComap Φ fun i : Bool => cond i a e)
    exact ⟨S.n, S.s, S.p, S.diag, fun s t h => ⟨(S.offDiag s t h).isInitial⟩, S.ι, ⟨S.isColimit⟩⟩

end FurtherProofs.CatC
