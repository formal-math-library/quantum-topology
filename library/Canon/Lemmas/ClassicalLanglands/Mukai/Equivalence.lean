import Canon.Lemmas.ClassicalLanglands.Mukai.Assembly
import Canon.Lemmas.ClassicalLanglands.Mukai.FlatProjections
import Canon.Lemmas.ClassicalLanglands.Mukai.IntegralBoundedCoherent
import Canon.Lemmas.ClassicalLanglands.Mukai.ModelLineBundle
import Canon.Lemmas.ClassicalLanglands.Mukai.ModelProjectionFormula
import Canon.Lemmas.ClassicalLanglands.Mukai.ModelShift
import Canon.Lemmas.ClassicalLanglands.Mukai.PoincareModelKernel

/-!
# The integral functors of the Poincaré bundle

Let `(B, P)` be dual to the `g`-dimensional abelian variety `A` over an algebraically closed field
of characteristic zero, and let a family give each quasi-compact separated scheme its derived
category of quasi-coherent sheaves.  The Poincaré bundle in degree zero is a kernel satisfying the
hypotheses of the inversion formula, so its integral functor is an equivalence, followed by the
reverse one it is inversion and the shift by `-g`, it preserves and detects bounded coherent
cohomology, and it takes convolution to tensor product.

## Main results

* `AlgebraicGeometry.exists_integralFunctors_poincare`.
-/

universe u

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory MonObj
  GrpObj InfinityCat

noncomputable section

namespace AlgebraicGeometry

open Scheme

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] quasicompactSeparatedGrpObj

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {A B : (quasicompactSeparated (Spec (CommRingCat.of k))).FullSubcategory}
  [GrpObj A.obj] [IsAbelianVariety A.obj] [GrpObj B.obj] [IsAbelianVariety B.obj]
  {E : SSet.{u + 1}}
  {L : nerve (KFlatTuple (quasicompactSeparated (Spec (CommRingCat.of k)))) ⟶ E}
  {q : E ⟶ operatorBase (quasicompactSeparated (Spec (CommRingCat.of k)))}

/-- **The integral functors of the Poincaré bundle.** -/
theorem exists_integralFunctors_poincare
    (h : IsDerivedQCohFamily (quasicompactSeparated (Spec (CommRingCat.of k))) L q)
    {P : RigidifiedLineBundle η[A.obj] B.obj} (hP : IsDualAbelianVariety A.obj B.obj P)
    (hT : P.IsTensorLaw) {g : ℕ} (hg : topologicalKrullDim A.obj.left = g) :
    ∃ (Φ : (familyValue q A : SSet.{u + 1}) ⟶ familyValue q B)
      (Ψ : (familyValue q B : SSet.{u + 1}) ⟶ familyValue q A),
      (∃ c, IsPlacedSheaf q L (X := A ⊗ B) P.bundle.1 0 c ∧
        IsFamilyIntegral q (fst A B) (snd A B) c Φ ∧
        IsFamilyIntegral q (snd A B) (fst A B) c Ψ) ∧
      InfinityCat.IsEquivalence Φ ∧
      (∃ N T, IsFamilyPullback q ι[A] N ∧ IsFamilyShift q L (-(g : ℤ)) T ∧
        InfinityCat.AreNaturallyEquivalentOver
          (SSet.stdSimplex.isTerminalObj₀.from (familyValue q A : SSet.{u + 1}))
          (Φ ≫ Ψ) (N ≫ T)) ∧
      (∀ x, HasBoundedCoherentModel q L x ↔
        HasBoundedCoherentModel q L (Φ.app _ x)) ∧
      ∃ (G : (familyValue q A : SSet.{u + 1}) ⊗ (familyValue q A : SSet.{u + 1}) ⟶
          familyValue q (A ⊗ A))
        (R : (familyValue q (A ⊗ A) : SSet.{u + 1}) ⟶ familyValue q A)
        (T : (familyValue q B : SSet.{u + 1}) ⊗ (familyValue q B : SSet.{u + 1}) ⟶
          familyValue q B),
        IsFamilyExternalTensor q (fst A A) (snd A A) G ∧ IsFamilyPushforward q μ[A] R ∧
          IsFamilyTensor q B T ∧
          InfinityCat.AreNaturallyEquivalentOver
            (SSet.stdSimplex.isTerminalObj₀.from (familyValue q B : SSet.{u + 1}))
            (G ≫ R ≫ Φ) ((Φ ⊗ₘ Φ) ≫ T) := by
  have : SSet.InnerFibration q := h.isCoCartesianFibration.1
  have : ∀ V : (quasicompactSeparated (Spec (CommRingCat.of k))).FullSubcategory,
      SSet.Quasicategory (familyValue q V : SSet.{u + 1}) := h.quasicategory_derivedQCoh
  have hsep := fun V : (quasicompactSeparated (Spec (CommRingCat.of k))).FullSubcategory =>
    (quasicompactSeparated_left V).1
  have hcpt := fun V : (quasicompactSeparated (Spec (CommRingCat.of k))).FullSubcategory =>
    (quasicompactSeparated_left V).2
  obtain ⟨T, hTpp, hTt⟩ := IsDerivedQCohFamily.exists_kernelFunctors h
  have hpull := fun {V V' : (quasicompactSeparated (Spec (CommRingCat.of k))).FullSubcategory}
    (f : V ⟶ V') => (hTpp f).1
  have hpush := fun {V V' : (quasicompactSeparated (Spec (CommRingCat.of k))).FullSubcategory}
    (f : V ⟶ V') => (hTpp f).2
  have hu (n : ℤ) : ∃ e, IsPlacedSheaf q L (X := 𝟙_ _) (SheafOfModules.unit _) n e :=
    ⟨_, h.isSheafInDegree_single (X := 𝟙_ _) (Modules.isInvertible_unit _) n⟩
  obtain ⟨e, he⟩ := hu g
  obtain ⟨e', he'⟩ := hu (-g)
  obtain ⟨K, hKP⟩ : ∃ K : (A ⊗ B).obj.left.Modules, K = P.bundle.1 := ⟨_, rfl⟩
  have hK : K.IsInvertible := hKP ▸ P.bundle.2
  obtain ⟨c, hc⟩ : ∃ c, IsPlacedSheaf q L (X := A ⊗ B) K 0 c :=
    ⟨_, h.isSheafInDegree_single hK 0⟩
  have hcP : IsPlacedSheaf q L (X := A ⊗ B) P.bundle.1 0 c := hKP ▸ hc
  have hee := (hTt (𝟙_ _)).1.exists_edge_unit h (add_neg_cancel (g : ℤ)) he he' (hTt (𝟙_ _)).2
  have hn : IsPlacedSheaf q L (SheafOfModules.unit A.obj.left.ringCatSheaf) (-(-(g : ℤ)))
      ((T.pull (toUnit A)).app _ e) := by
    rw [neg_neg]
    exact (hpull (toUnit A)).isSheafInDegree_unit h he
  have : IsLocallyNoetherian A.obj.left := LocallyOfFiniteType.isLocallyNoetherian A.obj.hom
  have : IsLocallyNoetherian B.obj.left := LocallyOfFiniteType.isLocallyNoetherian B.obj.hom
  have : IsLocallyNoetherian (A ⊗ B).obj.left :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.fst A.obj.hom B.obj.hom ≫ A.obj.hom)
  have : IsProper (fst A B).hom.left :=
    inferInstanceAs (IsProper (pullback.fst A.obj.hom B.obj.hom))
  have : IsProper (snd A B).hom.left :=
    inferInstanceAs (IsProper (pullback.snd A.obj.hom B.obj.hom))
  have : Flat (fst A B).hom.left := projectionsIn_flat.fst_mem A B
  have : Flat (snd A B).hom.left := projectionsIn_flat.snd_mem A B
  have : IsIso ι[A].hom.left :=
    inferInstanceAs (IsIso ((Over.forget _).map ι[A.obj]))
  obtain ⟨Φ, Ψ, -, hΦ, hΨ, heq, hshift, hbdd, hconv⟩ := exists_integralFunctors T
    (fun f => hpull f) (fun f => hpush f) (fun V => (hTt V).1) (X := A) (Y := B)
    projectionsIn_flat (flat_mul A.obj) (flat_mul B.obj) hee hee
    (exists_edge_pullback_whiskerRight_mul h hT hcP hP (hpull _) (hpull _) (hpull _) (hTt _).1)
    (exists_edge_pushforward_fst_poincare h hT hcP hP hg he (hpush _) (hpush _))
    (exists_edge_pullback_whiskerLeft_mul h hT hcP (hpull _) (hpull _) (hpull _) (hTt _).1)
    (exists_edge_pushforward_snd_poincare h hT hcP hP hg he (hpush _) (hpush _)) hn
    (fun x hx => (isIntegralFunctor_lift (hpull _) c ((hTt _).1) (hpush _)
      ).hasBoundedCoherentCohomology h hK hc hx)
    (fun x hx => (isIntegralFunctor_lift (hpull _) c ((hTt _).1) (hpush _)
      ).hasBoundedCoherentCohomology h hK hc hx)
    (fun x hx => (hpull ι[A]).hasBoundedCoherentCohomology h hx)
    (fun x hx => (isTensorWith_lift _ (hTt A).1).hasBoundedCoherentCohomology h
      (Modules.isInvertible_unit _) ((hpull (toUnit A)).isSheafInDegree_unit h he') hx)
  exact ⟨Φ, Ψ, ⟨c, hcP, hΦ, hΨ⟩, heq, hshift, hbdd, hconv⟩

end AlgebraicGeometry

end
