import Canon.DerivedGeometry.SheafModule
import Canon.DerivedGeometry.SheafModule.Basic.Sanity
import Canon.Lemmas.DerivedGeometry.DGModule.TensorOfComplexes
import Canon.Lemmas.DerivedGeometry.StructureSheaf
import Canon.Lemmas.DerivedGeometry.ZeroSheafPoint.NotZero
import Canon.Lemmas.InfinityCat.BilinearDomain.Segal
import Canon.Lemmas.InfinityCat.BilinearDomain.TwoVariables
import Canon.Lemmas.InfinityCat.ModuleExteriorProduct.Tensor
import Canon.Lemmas.InfinityCat.Operators.TensorIso
import Canon.Lemmas.InfinityCat.TensorProductValue
import Canon.Lemmas.FurtherNotions.SelfModule.LinearPairs
import Canon.Lemmas.FurtherNotions.SelfModule.PairActions

/-!
# Tests for pairs of sheaves

In a pair of sheaves a complex acts on either of the two.  The exterior product is bilinear; it
sends two complexes to the complex on the pairs of generators.  The bilinear functors of a complex
and a sheaf are the linear functors of their tensor product.  Forgetting one of the two sheaves is
not bilinear.

On a prestack without points a pair of sheaves is a family of complexes with two places marked.
-/

namespace DerivedGeometry.SheafModuleSanity

universe u

open CategoryTheory Simplicial InfinityCat Limits
open MonoidalCategory CartesianMonoidalCategory

attribute [local instance] quasicategory_dgAlgebra

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-! ### Pairs of sheaves -/

/-- The set with two marked points over which a pair lies. -/
noncomputable abbrev pairBase (X Y : Prestack k) :
    Prestack.sheafPairs X Y ⟶ NMarked.{u + 1} (Fin 2) :=
  bilinearDomain.toBase _ _ _ _

/-- The first sheaf of a pair, with the complexes. -/
noncomputable abbrev fstVar (X Y : Prestack k) : Prestack.sheafPairs X Y ⟶ Prestack.sheafModule X :=
  bilinearDomain.fstVar _ _ _ _

/-- The second sheaf of a pair, with the complexes. -/
noncomputable abbrev sndVar (X Y : Prestack k) : Prestack.sheafPairs X Y ⟶ Prestack.sheafModule Y :=
  bilinearDomain.sndVar _ _ _ _

/-- The same complexes act on the two sheaves of a pair. -/
theorem sheafPairs_complexes (X Y : Prestack k) :
    fstVar X Y ≫ complexes X = sndVar X Y ≫ complexes Y :=
  (bilinearDomain.sndVar_comp_algebra _ _ _ _).symm

/-- The pairs over `{1, …, n}`: `n` complexes, a sheaf on `X` and a sheaf on `Y`. -/
noncomputable abbrev pairs (X Y : Prestack k) (n : ℕ) : SSet.{u + 1} :=
  (fibre (pairBase X Y) (NMarked.pt n) : SSet.{u + 1})

/-- The sheaves on `X` in a pair: the pullbacks of the complexes and the first sheaf. -/
noncomputable abbrev fstSheaves (X Y : Prestack k) (n : ℕ) : pairs X Y n ⟶ tuples X (n + 1) :=
  FurtherNotions.fstFamily _ _ _ _ n

/-- The sheaves on `Y` in a pair: the pullbacks of the complexes and the second sheaf. -/
noncomputable abbrev sndSheaves (X Y : Prestack k) (n : ℕ) : pairs X Y n ⟶ tuples Y (n + 1) :=
  FurtherNotions.sndFamily _ _ _ _ n

/-- The pairs without complexes are `QCoh(X) × QCoh(Y)`. -/
theorem isEquivalence_pairs (X Y : Prestack k) :
    IsEquivalence (lift (fstSheaves X Y 0) (sndSheaves X Y 0) :
      pairs X Y 0 ⟶ (Prestack.QCoh X : SSet.{u + 1}) ⊗ (Prestack.QCoh Y : SSet.{u + 1})) :=
  have hq := isCoCartesianFamily_moduleFamilyProj k
  FurtherNotions.isEquivalence_lift_families (Prestack.isSymmetricMonoidal_qcohProj hq _)
    (Prestack.isSymmetricMonoidal_qcohProj hq X) (Prestack.isSymmetricMonoidal_qcohProj hq Y)
    (Prestack.isSymMonFunctor_pullback hq _) (Prestack.isSymMonFunctor_pullback hq _)

/-- **The pairs of sheaves** lie over the sets with two marked points and over the complexes: a pair
over `{1, …, n}` is a family of `n` complexes, a sheaf on `X` and a sheaf on `Y`. -/
theorem exists_families (X Y : Prestack k) :
    ∃ (s : Prestack.sheafPairs X Y ⟶ NMarked.{u + 1} (Fin 2))
      (r : Prestack.sheafPairs X Y ⟶ Prestack.QCohTensor (Prestack.point k))
      (h : r ≫ Prestack.qcohProj (Prestack.point k) = s ≫ NMarked.collapse),
      IsCoCartesianFibration s ∧ IsIsofibration (pullback.lift r s h) ∧
        ∀ n, ∃ F : (fibre s (NMarked.pt n) : SSet.{u + 1}) ⟶
            (Prestack.QCoh X : SSet.{u + 1}) ⊗ (Prestack.QCoh Y : SSet.{u + 1}),
          IsEquivalence (lift (fibreMapOver NMarked.collapse r h (NMarked.pt n)) F) := by
  have hX := isCommutativeModule X
  have hY := isCommutativeModule Y
  refine ⟨pairBase X Y, bilinearDomain.toAlgebra _ _ _ _, bilinearDomain.toAlgebra_comp hX.comp_eq,
    bilinearDomain.isCoCartesianFibration_toBase hX.comp_eq hX.isCoCartesianFibration
      (fun e he => hX.isCoCartesianEdge_map e he) hY,
    bilinearDomain.isIsofibration_toAlgebra hX hY, fun n => ?_⟩
  obtain ⟨F, hF⟩ := exists_isEquivalence_family X n
  obtain ⟨G, hG⟩ := exists_isEquivalence_family Y n
  have := (isEquivalence_sheaves X).2.1
  have := (isEquivalence_sheaves Y).2.1
  exact ⟨_, bilinearDomain.isEquivalence_fibre n hX.comp_eq hY hF hG⟩

/-- The functor `R` keeps the second of the two sheaves of a family. -/
abbrev IsSecond {Z : Prestack k} (R : tuples Z 2 ⟶ tuples Z 1) : Prop :=
  IsAssociatedFunctor (Prestack.qcohProj Z) (NFin.rho 2 1) R

/-- In the pairs over `s`, with sheaves `F` on `X` and sheaves `G` on `Y`, a complex sent to the
first marked point acts on the first sheaf: it takes `(F, G)` to `(V ⊗ F, G)`. -/
abbrev ActsOnFst {X Y : Prestack k} (s : Prestack.sheafPairs X Y ⟶ NMarked.{u + 1} (Fin 2))
    (F : ∀ n, (fibre s (NMarked.pt n) : SSet.{u + 1}) ⟶ tuples X (n + 1))
    (G : ∀ n, (fibre s (NMarked.pt n) : SSet.{u + 1}) ⟶ tuples Y (n + 1)) : Prop :=
  ∀ A T R, IsAssociatedFunctor s (FurtherNotions.actOn 0) A → IsTensor T → IsSecond R →
    AreNaturallyEquivalent (A ≫ F 0) (F 1 ≫ T) ∧ AreNaturallyEquivalent (A ≫ G 0) (G 1 ≫ R)

/-- A complex sent to the second marked point acts on the second sheaf: it takes `(F, G)` to
`(F, V ⊗ G)`. -/
abbrev ActsOnSnd {X Y : Prestack k} (s : Prestack.sheafPairs X Y ⟶ NMarked.{u + 1} (Fin 2))
    (F : ∀ n, (fibre s (NMarked.pt n) : SSet.{u + 1}) ⟶ tuples X (n + 1))
    (G : ∀ n, (fibre s (NMarked.pt n) : SSet.{u + 1}) ⟶ tuples Y (n + 1)) : Prop :=
  ∀ A R T, IsAssociatedFunctor s (FurtherNotions.actOn 1) A → IsSecond R → IsTensor T →
    AreNaturallyEquivalent (A ≫ F 0) (F 1 ≫ R) ∧ AreNaturallyEquivalent (A ≫ G 0) (G 1 ≫ T)

/-- A complex acts on the first sheaf of a pair. -/
theorem pairs_action_fst (X Y : Prestack k) :
    ActsOnFst (pairBase X Y) (fstSheaves X Y) (sndSheaves X Y) := fun _ _ _ hA hT hR =>
  have hq := isCoCartesianFamily_moduleFamilyProj k
  FurtherNotions.areNaturallyEquivalent_act_fst (Prestack.isSymmetricMonoidal_qcohProj hq _)
    (Prestack.isSymmetricMonoidal_qcohProj hq X) (Prestack.isSymmetricMonoidal_qcohProj hq Y)
    (Prestack.isSymMonFunctor_pullback hq _) (Prestack.isSymMonFunctor_pullback hq _) hA hT hR

/-- A complex acts on the second sheaf of a pair. -/
theorem pairs_action_snd (X Y : Prestack k) :
    ActsOnSnd (pairBase X Y) (fstSheaves X Y) (sndSheaves X Y) := fun _ _ _ hA hR hT =>
  have hq := isCoCartesianFamily_moduleFamilyProj k
  FurtherNotions.areNaturallyEquivalent_act_snd (Prestack.isSymmetricMonoidal_qcohProj hq _)
    (Prestack.isSymmetricMonoidal_qcohProj hq X) (Prestack.isSymmetricMonoidal_qcohProj hq Y)
    (Prestack.isSymMonFunctor_pullback hq _) (Prestack.isSymMonFunctor_pullback hq _) hA hR hT

/-- The pairs are a family over the sets with two marked points: `QCoh(X) × QCoh(Y)` over the
empty set, on which a complex acts in the one variable or in the other. -/
theorem exists_actions (X Y : Prestack k) :
    ∃ (s : Prestack.sheafPairs X Y ⟶ NMarked (Fin 2))
      (F : ∀ n, (fibre s (NMarked.pt n) : SSet.{u + 1}) ⟶ tuples X (n + 1))
      (G : ∀ n, (fibre s (NMarked.pt n) : SSet.{u + 1}) ⟶ tuples Y (n + 1)),
      IsCoCartesianFibration s ∧ IsEquivalence (lift (F 0) (G 0)) ∧ ActsOnFst s F G ∧
        ActsOnSnd s F G := by
  have hq := isCoCartesianFamily_moduleFamilyProj k
  have h := FurtherNotions.exists_pairActions (Prestack.isSymmetricMonoidal_qcohProj hq (.point k))
    (Prestack.isSymmetricMonoidal_qcohProj hq X) (Prestack.isSymmetricMonoidal_qcohProj hq Y)
    (Prestack.isSymMonFunctor_pullback hq (Prestack.toPoint X))
    (Prestack.isSymMonFunctor_pullback hq (Prestack.toPoint Y))
  with_reducible exact h

/-! ### Exterior products -/

/-- The functor `P` sends sheaves `F` on `X` and `G` on `Y` to `p^* F ⊗ q^* G`, with the linear
structure of a functor bilinear over complexes.  For the projections of a product this is the
exterior product of sheaves. -/
abbrev IsExterior {X Y Z : Prestack k} (p : Z ⟶ X) (q : Z ⟶ Y)
    (P : Prestack.sheafPairs X Y ⟶ Prestack.sheafModule Z) : Prop :=
  IsExternalTensorProduct (Prestack.qcohProj X) (Prestack.qcohProj Y) (Prestack.qcohProj Z)
    (Prestack.pullback (Prestack.toPoint X)) (Prestack.pullback (Prestack.toPoint Y))
    (Prestack.pullback (Prestack.toPoint Z)) (Prestack.pullback p) (Prestack.pullback q) P

/-- Maps `p : Z ⟶ X` and `q : Z ⟶ Y` have an exterior product, a functor on the pairs of sheaves on
`X` and `Y`. -/
theorem exists_exteriorProduct {X Y Z : Prestack k} (p : Z ⟶ X) (q : Z ⟶ Y) :
    ∃ P : Prestack.sheafPairs X Y ⟶ Prestack.sheafModule Z, IsExterior p q P :=
  have hq := isCoCartesianFamily_moduleFamilyProj k
  have h : ∀ {W : Prestack k} (f : Z ⟶ W), Prestack.pullback (Prestack.toPoint W) ≫
      Prestack.pullback f = Prestack.pullback (Prestack.toPoint Z) := fun f =>
    (Prestack.pullback_comp f _).symm.trans (congrArg Prestack.pullback
      (ObjectProperty.hom_ext _ (Over.OverMorphism.ext (Over.w f.hom))))
  exists_isExternalTensorProduct (Prestack.isSymmetricMonoidal_qcohProj hq _)
    (Prestack.isSymmetricMonoidal_qcohProj hq X) (Prestack.isSymmetricMonoidal_qcohProj hq Y)
    (Prestack.isSymmetricMonoidal_qcohProj hq Z) (Prestack.isSymMonFunctor_pullback hq _)
    (Prestack.isSymMonFunctor_pullback hq _) (Prestack.isSymMonFunctor_pullback hq p)
    (Prestack.isSymMonFunctor_pullback hq q) (h p) (h q)

/-- The sheaf on `Z` to which a functor that merges the two marked points sends a pair. -/
noncomputable abbrev value {X Y Z : Prestack k}
    {P : Prestack.sheafPairs X Y ⟶ Prestack.sheafModule Z}
    (h : P ≫ base Z = pairBase X Y ≫ NMarked.relabel NMarked.keepBoth) :
    pairs X Y 0 ⟶ Prestack.QCoh Z :=
  fibreMapOver (NMarked.relabel NMarked.keepBoth) P h (NMarked.pt 0) ≫ sheaves Z 0

/-- The exterior product sends sheaves `F` and `G` to `p^* F ⊗ q^* G`. -/
theorem exteriorProduct_eq_tensor {X Y Z : Prestack k} {p : Z ⟶ X} {q : Z ⟶ Y}
    {P : Prestack.sheafPairs X Y ⟶ Prestack.sheafModule Z} (hP : IsExterior p q P)
    {T : (Prestack.QCoh Z : SSet.{u + 1}) ⊗ (Prestack.QCoh Z : SSet.{u + 1}) ⟶ Prestack.QCoh Z}
    (hT : (FurtherNotions.sheafTensor Z).IsTensorProduct T) :
    AreNaturallyEquivalent (value hP.comp_toBase)
      (lift (fstSheaves X Y 0 ≫ Prestack.underlyingPullback p)
        (sndSheaves X Y 0 ≫ Prestack.underlyingPullback q) ≫ T) :=
  have hq := isCoCartesianFamily_moduleFamilyProj k
  hP.areNaturallyEquivalent_tensor (Prestack.isSymmetricMonoidal_qcohProj hq Z)
    (Prestack.isSymMonFunctor_pullback hq p) (Prestack.isSymMonFunctor_pullback hq q) hT

/-- The exterior product is linear over complexes in each variable. -/
theorem exteriorProduct_linear {X Y Z : Prestack k} {p : Z ⟶ X} {q : Z ⟶ Y}
    {P : Prestack.sheafPairs X Y ⟶ Prestack.sheafModule Z} (hP : IsExterior p q P)
    {e : (Prestack.sheafPairs X Y) _⦋1⦌} (he : IsCoCartesianEdge (pairBase X Y) e) :
    IsCoCartesianEdge (base Z) (P.app _ e) :=
  hP.2.2.1.2.2 e he

/-- The functor `P` of a pair is bilinear over complexes and preserves small colimits in each
variable. -/
abbrev IsBilinear {X Y Z : Prestack k} (P : Prestack.sheafPairs X Y ⟶ Prestack.sheafModule Z) :
    Prop :=
  modulePairs.IsBilinearFunctor.{u} (base X) (complexes X) (base Y) (complexes Y) (base Z)
    (complexes Z) P

/-- **The exterior product is bilinear** and preserves small colimits in each variable. -/
theorem isBilinear_exteriorProduct {X Y Z : Prestack k} {p : Z ⟶ X} {q : Z ⟶ Y}
    {P : Prestack.sheafPairs X Y ⟶ Prestack.sheafModule Z} (hP : IsExterior p q P) :
    IsBilinear P := by
  have hQ (W : Prestack k) : SSet.Quasicategory (family W 0) := (isEquivalence_sheaves W).1
  have hQ' (W : Prestack k) : SSet.Quasicategory (Prestack.QCoh W : SSet.{u + 1}) :=
    (isEquivalence_sheaves W).2.1
  have := (FurtherNotions.sheafTensor Z).isSymmetricMonoidal.isCoCartesianFibration.1
  obtain ⟨T, hT⟩ := FoundationalLemmas.exists_isTensorProduct (FurtherNotions.sheafTensor Z)
  obtain ⟨-, -, E, h₁, h₂⟩ := isEquivalence_sheaves Z
  have hE : IsEquivalence E := ⟨hQ' Z, hQ Z, _, h₂.symm, h₁.symm⟩
  have colimits {W : Prestack k} (f : Z ⟶ W) :
      SSet.PreservesSmallColimits.{u} (sheaves W 0 ≫ Prestack.underlyingPullback f) :=
    PresentableObj.preservesSmallColimits_comp (isEquivalence_sheaves W).preservesSmallColimits
      (FurtherTheory.SheafColimits.preservesSmallColimits_underlyingPullback f)
  refine modulePairs.isBilinearFunctor_iff.2 ⟨hP.comp_toAlgebra, hP.comp_toBase,
    fun e he => exteriorProduct_linear hP he, _,
    (FurtherNotions.preservesColimitsInEachVariable_sheafTensor hT).tensorHom_comp (colimits p)
      (colimits q) hE.preservesSmallColimits, ?_⟩
  let P₀ : pairs X Y 0 ⟶ family Z 0 :=
    fibreMapOver (NMarked.relabel NMarked.keepBoth) P hP.comp_toBase (NMarked.pt 0)
  have h : AreNaturallyEquivalent P₀ (P₀ ≫ sheaves Z 0 ≫ E) :=
    (congrArg (AreNaturallyEquivalent · _) (Category.comp_id P₀)).mp (h₁.comp_left P₀)
  let F : pairs X Y 0 ⟶ family X 0 := fibreMapOver (NMarked.relabel NMarked.keepFst) (fstVar X Y)
    (bilinearDomain.fstVar_comp _ _ _ _) (NMarked.pt 0)
  let G : pairs X Y 0 ⟶ family Y 0 := fibreMapOver (NMarked.relabel NMarked.keepSnd) (sndVar X Y)
    (bilinearDomain.sndVar_comp _ _ _ _) (NMarked.pt 0)
  exact h.trans ((congrArg (AreNaturallyEquivalent _) ((Category.assoc _ _ _).trans
    (lift_map_assoc F G _ _ _).symm)).mp ((exteriorProduct_eq_tensor hP hT).comp_right E))

/-- The sheaf `F` on the point is the complex `M`, up to equivalence. -/
def IsComplex (F : (Prestack.QCoh (Prestack.point k) : SSet.{u + 1}) _⦋0⦌)
    (M : SemifreeModule (groundSemifree k).1.obj) : Prop :=
  Nonempty (SSet.hoObj ((Prestack.underlyingEvaluation _ (ground k)).app _ F) ≅
    SSet.hoObj (moduleObject (groundSemifree k) M))

/-- The complex `T` lives on the pairs of generators of `M` and `N`, with added degrees and the
differential `d(x ⊗ y) = dx ⊗ y + (-1)^|x| x ⊗ dy`. -/
def IsTensorComplex (M N T : SemifreeModule (groundSemifree k).1.obj) : Prop :=
  ∃ e : M.basis × N.basis ≃ T.basis, ∀ i j, T.degree (e (i, j)) = M.degree i + N.degree j ∧
    T.differential (e (i, j)) = (M.differential i).mapDomain (fun i' => e (i', j)) +
      ((M.degree i).negOnePow : ℤ) • (N.differential j).mapDomain fun j' => e (i, j')

/-- **The pairs of complexes.**  On the point the exterior product of two complexes is the complex
on the pairs of generators. -/
theorem exteriorProduct_complexes
    {P : Prestack.sheafPairs (Prestack.point k) (Prestack.point k) ⟶ Prestack.sheafModule _}
    (hP : IsExterior (𝟙 _) (𝟙 _) P) {x : (pairs _ _ 0) _⦋0⦌}
    {M N : SemifreeModule (groundSemifree k).1.obj} (hM : IsComplex ((fstSheaves _ _ 0).app _ x) M)
    (hN : IsComplex ((sndSheaves _ _ 0).app _ x) N) :
    ∃ T, IsTensorComplex M N T ∧ IsComplex ((value hP.comp_toBase).app _ x) T := by
  have hq := isCoCartesianFamily_moduleFamilyProj k
  let Y := Prestack.point k
  let V := Prestack.underlyingEvaluation Y (ground k)
  let C := FurtherNotions.sheafTensor Y
  let D : SymmetricMonoidalInfinityCategory := ⟨_, vectProj k, isSymmetricMonoidal_modProj _⟩
  have := C.isSymmetricMonoidal.isCoCartesianFibration.1
  have := D.isSymmetricMonoidal.isCoCartesianFibration.1
  have : SSet.Quasicategory (underlying C.proj : SSet.{u + 1}) := quasicategory_fibre _ _
  have : SSet.Quasicategory (underlying D.proj : SSet.{u + 1}) := quasicategory_fibre _ _
  obtain ⟨H, hH⟩ := FoundationalLemmas.exists_isTensorProduct C
  obtain ⟨T, e, hT, he⟩ := exists_isTensorOf_complex M N
  refine ⟨T, ⟨e, he⟩, ?_⟩
  obtain ⟨i⟩ := nonempty_hoObj_iso_of_areNaturallyEquivalent (exteriorProduct_eq_tensor hP hH) x
  let F := (fstSheaves Y Y 0).app _ x
  let G := (sndSheaves Y Y 0).app _ x
  have hid (A : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌) :
      (Prestack.underlyingPullback (𝟙 Y)).app _ A = A :=
    Subtype.ext (congrArg (fun f => f.app _ A.1) (Prestack.pullback_id _))
  replace i : SSet.hoObj ((value hP.comp_toBase).app _ x) ≅ SSet.hoObj (H.app _ (F, G)) :=
    i ≪≫ eqToIso (congrArg SSet.hoObj (congrArg (H.app _) (Prod.ext (hid F) (hid G))))
  have map {X Y : SSet.{u + 1}} (E : X ⟶ Y) {c d : X _⦋0⦌} (e : SSet.hoObj c ≅ SSet.hoObj d) :
      Nonempty (SSet.hoObj (E.app _ c) ≅ SSet.hoObj (E.app _ d)) :=
    ⟨(SSet.hoFunctor.map E).toFunctor.mapIso e⟩
  have h : IsTensorOf D.proj ![(V.app _ F).1, (V.app _ G).1] (V.app _ (H.app _ (F, G))).1 := by
    refine (congrArg (fun a => IsTensorOf D.proj a _) (funext fun j => ?_)).mp
      ((hH.isTensorOf_app F G).map (Prestack.isSymMonFunctor_evaluation hq _ (ground k)))
    fin_cases j <;> rfl
  obtain ⟨a⟩ := (Operators.isTensorOf_pair_iff (C := D)).1 h
  obtain ⟨b⟩ := (Operators.isTensorOf_pair_iff (C := D)).1 hT
  obtain ⟨m⟩ := hM
  obtain ⟨n⟩ := hN
  let U := Operators.underlyingToColours D
  have := Operators.isEquivalence_underlyingToColours D
  obtain ⟨l⟩ := map V i
  exact ⟨l ≪≫ U.preimageIso (a ≪≫ tensorIso (U.mapIso m) (U.mapIso n) ≪≫ b.symm)⟩

/-- The functor `F` of pairs of sheaves to a module over complexes is linear in each variable. -/
abbrev IsLinearInEach (X Y : Prestack k) {E : SSet.{u + 1}} (s : E ⟶ NMarked.{u + 1} Unit)
    (r : E ⟶ Prestack.QCohTensor (Prestack.point k)) (F : Prestack.sheafPairs X Y ⟶ E) : Prop :=
  F ≫ s = pairBase X Y ≫ NMarked.relabel NMarked.keepBoth ∧
    F ≫ r = bilinearDomain.toAlgebra _ _ _ _ ∧
      ∀ e, IsCoCartesianEdge (pairBase X Y) e → IsCoCartesianEdge s (F.app _ e)

/-- The functor `G` of sheaves to a module over complexes is linear. -/
abbrev IsLinear (Y : Prestack k) {E : SSet.{u + 1}} (s : E ⟶ NMarked.{u + 1} Unit)
    (r : E ⟶ Prestack.QCohTensor (Prestack.point k)) (G : Prestack.sheafModule Y ⟶ E) : Prop :=
  G ≫ s = base Y ∧ G ≫ r = complexes Y ∧
    ∀ e, IsCoCartesianEdge (base Y) e → IsCoCartesianEdge s (G.app _ e)

/-- **The functors of a complex and a sheaf that are linear in each variable** are the linear
functors of the sheaf: they are composed of one of these with the exterior product `(V, F) ↦ V ⊗ F`,
and this one is given by the values at the unit. -/
theorem exists_values_at_unit {Y : Prestack k}
    {P : Prestack.sheafPairs (Prestack.point k) Y ⟶ Prestack.sheafModule Y}
    (hP : IsExterior (Prestack.toPoint Y) (𝟙 Y) P) :
    ∃ I : Prestack.sheafModule Y ⟶ Prestack.sheafPairs (Prestack.point k) Y,
      I ≫ sndVar _ _ = 𝟙 _ ∧ ∀ {E : SSet.{u + 1}} {s : E ⟶ NMarked.{u + 1} Unit}
        {r : E ⟶ Prestack.QCohTensor (Prestack.point k)}
        (hE : IsCommutativeModule (Prestack.qcohProj (Prestack.point k)) s r),
        (∀ F, IsLinearInEach _ _ s r F → IsLinear _ s r (I ≫ F) ∧
          AreNaturallyEquivalentOver hE.toAlgebraOver F (P ≫ I ≫ F)) ∧
        ∀ G, IsLinear _ s r G → IsLinearInEach _ _ s r (P ≫ G) ∧
          AreNaturallyEquivalentOver hE.toAlgebraOver (I ≫ P ≫ G) G := by
  have hq := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨I, hI, h⟩ := FurtherNotions.exists_unitSection_functorPairs pullback_toPoint_point
    (Prestack.pullback_id _) (Prestack.isSymmetricMonoidal_qcohProj hq _)
    (Prestack.isSymmetricMonoidal_qcohProj hq Y) (Prestack.isSymMonFunctor_pullback hq _) hP
  refine ⟨I, hI, fun hE => ⟨fun F ⟨hs, hr, hc⟩ => ?_, fun G ⟨hs, hr, hc⟩ => ⟨⟨?_, ?_, ?_⟩, ?_⟩⟩⟩
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := (h hE).1 F hs hr hc
    exact ⟨⟨h₁, h₂, h₃⟩, h₄⟩
  · rw [Category.assoc, hs, hP.comp_toBase]
  · rw [Category.assoc, hr, hP.comp_toAlgebra]
  · exact fun e he => hc _ (exteriorProduct_linear hP he)
  · exact (h hE).2 G hs hr

/-- Every map of sets with two marked points to the empty one is that of an edge of pairs. -/
theorem exists_edge_over (X Y : Prestack k) {m : ℕ}
    (φ : MarkedFin.of.{u + 1} (ι := Fin 2) m ⟶ MarkedFin.of 0) :
    ∃ e, (pairBase X Y).app _ e = (nerve.edgeMk φ).edge := by
  have hX := isCommutativeModule X
  obtain ⟨-, -, G, -, -⟩ := isEquivalence_pairs X Y
  have hs : IsCoCartesianFibration (pairBase X Y) :=
    bilinearDomain.isCoCartesianFibration_toBase hX.comp_eq hX.isCoCartesianFibration
      (fun e he => hX.isCoCartesianEdge_map e he) (isCommutativeModule Y)
  let p := G.app _ (Prestack.structureSheaf X, Prestack.structureSheaf Y)
  let ψ : MarkedFin.of.{u + 1} (ι := Fin 2) 0 ⟶ MarkedFin.of m := Fin.elim0
  obtain ⟨e₁, -, he₁, -⟩ := hs.2 p.1 (nerve.edgeMk ψ).edge
    ((nerve.edgeMk ψ).src_eq.trans ((vertex_mem_fibre_iff _ _ _).1 p.2).symm)
  obtain ⟨e₂, -, he₂, -⟩ := hs.2 ((Prestack.sheafPairs X Y).δ 0 e₁) (nerve.edgeMk φ).edge
    ((nerve.edgeMk φ).src_eq.trans ((NatTrans.naturality_apply (pairBase X Y) _ _).trans
      ((congrArg ((NMarked.{u + 1} (Fin 2)).δ 0) he₁).trans (nerve.edgeMk ψ).tgt_eq)).symm)
  exact ⟨e₂, he₂⟩

/-- **What is not bilinear**: the functor `(F, G) ↦ G` that forgets a sheaf. -/
theorem not_isBilinear_sndVar (X Y : Prestack k) : ¬ IsBilinear (sndVar X Y) := by
  rintro ⟨-, h, -⟩
  rw [bilinearDomain.sndVar_comp] at h
  let φ : MarkedFin.of.{u + 1} (ι := Fin 2) 1 ⟶ MarkedFin.of 0 := fun _ => .marked 0
  obtain ⟨e, he⟩ := exists_edge_over X Y φ
  have key := congrArg (fun f => f.app _ e) h
  simp only [NatTrans.comp_app_apply, he] at key
  have := congr_arg_heq (fun c : ComposableArrows (MarkedFin.{u + 1} Unit) 1 => c.map' 0 1) key
  exact absurd (show (none : MarkedPos Unit 0) = some (Sum.inl ()) from
    congrFun (eq_of_heq this) (0 : Fin 1)) (by simp)

/-- No functor that merges the two marked points and sends two complexes `(V, W)` to `W` is
bilinear: a bilinear one is zero at `(0, W)`. -/
theorem not_isBilinear_of_forgets [Nontrivial k]
    {P : Prestack.sheafPairs (Prestack.point k) (Prestack.point k) ⟶ Prestack.sheafModule _}
    (h : P ≫ base _ = pairBase _ _ ≫ NMarked.relabel NMarked.keepBoth)
    (hP : AreNaturallyEquivalent (value h) (sndSheaves _ _ 0)) : ¬ IsBilinear P := by
  intro hb
  obtain ⟨-, _, -, H, hH, hHP⟩ := modulePairs.isBilinearFunctor_iff.1 hb
  let Y := Prestack.point k
  have hE := isEquivalence_sheaves Y
  obtain ⟨-, -, E, hE₁, hE₂⟩ := id hE
  have := hE.1
  have := hE.2.1
  have hE' : IsEquivalence E := ⟨hE.2.1, hE.1, _, hE₂.symm, hE₁.symm⟩
  obtain ⟨-, -, G, -, hG⟩ := isEquivalence_pairs Y Y
  obtain ⟨z, hz⟩ := (FurtherNotions.isStableCategory_sheaves Y).exists_zero
  let O := Prestack.structureSheaf Y
  let p := G.app _ (z, O)
  -- the two variables of `p`
  obtain ⟨i₁⟩ := nonempty_hoObj_iso_of_areNaturallyEquivalent (hG.comp_right (fst _ _)) (z, O)
  obtain ⟨i₂⟩ := nonempty_hoObj_iso_of_areNaturallyEquivalent (hG.comp_right (snd _ _)) (z, O)
  obtain ⟨i₃⟩ := nonempty_hoObj_iso_of_areNaturallyEquivalent hP p
  have h₁ : SSet.IsZeroVertex (Prestack.QCoh Y : SSet.{u + 1}) ((fstSheaves Y Y 0).app _ p) :=
    isZeroVertex_of_iso i₁.symm hz
  let x : (family Y 0) _⦋0⦌ := (bilinearDomain.ends _ _ _ _ ≫ fst _ _).app _ p
  obtain ⟨j⟩ := nonempty_hoObj_iso_of_areNaturallyEquivalent hE₁ x
  have hx : SSet.IsZeroVertex (family Y 0) x := isZeroVertex_of_iso j.symm (hE'.isZeroVertex_app h₁)
  have h₂ := hE.isZeroVertex_app (hH.isZeroVertex_of_fst ⟨x, hx⟩ hHP hx.1)
  exact Prestack.ZeroOnPoint.not_isZeroVertex_structureSheaf
    (isZeroVertex_of_iso (i₃ ≪≫ i₂) h₂)

/-! ### Prestacks without points -/

/-- A pair of sheaves on a prestack without points is a family of complexes over a set with two
marked points, one family for the two. -/
theorem sheafPairs_iso_of_isEmpty (E : Prestack k) (hE : ∀ n, IsEmpty (E.points _⦋n⦌)) :
    Nonempty (Prestack.sheafPairs E E ≅
      pullback (Prestack.qcohProj (Prestack.point k)) (NMarked.collapse (ι := Fin 2))) := by
  let q := Prestack.qcohProj (Prestack.point k)
  have hN := isPullback_of_isEmpty E hE
  have hc : ∀ φ : Fin 2 → Option Unit,
      NMarked.relabel φ ≫ NMarked.collapse = NMarked.collapse.{u + 1} := fun φ =>
    congrArg nerveMap (MarkedFin.relabel_collapse φ)
  let over := fun φ : Fin 2 → Option Unit =>
    pullback.lift (hN.lift (pullback.fst q (NMarked.collapse (ι := Fin 2)))
        (pullback.snd _ _ ≫ NMarked.relabel φ)
        (by rw [Category.assoc, hc, pullback.condition]))
      (pullback.snd _ _) (hN.lift_snd _ _ _)
  have hf : ∀ φ, over φ ≫ pullback.fst _ _ ≫ functorModule.toAlgebra _ _ =
      pullback.fst q NMarked.collapse := fun φ =>
    (pullback.lift_fst_assoc _ _ _ _).trans (hN.lift_fst _ _ _)
  have hb : ∀ φ, over φ ≫ pullback.fst _ _ ≫ functorModule.toBase _ _ =
      pullback.snd q NMarked.collapse ≫ NMarked.relabel φ := fun φ =>
    (pullback.lift_fst_assoc _ _ _ _).trans (hN.lift_snd _ _ _)
  have hs : ∀ φ, over φ ≫ pullback.snd _ _ = pullback.snd q NMarked.collapse := fun φ =>
    pullback.lift_snd _ _ _
  refine ⟨⟨pullback.lift (bilinearDomain.toAlgebra _ _ _ _) (bilinearDomain.toBase _ _ _ _) ?_,
    pullback.lift (over NMarked.keepFst) (over NMarked.keepSnd) ?_, ?_, ?_⟩⟩
  · rw [bilinearDomain.toAlgebra, Category.assoc, hN.w, ← Category.assoc,
      bilinearDomain.fstVar_comp, Category.assoc, hc]
  · apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, overIndex_fst, hf]
    · simp only [Category.assoc, overIndex_snd, hs]
  · apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.id_comp]
      apply pullback.hom_ext
      · apply hN.hom_ext
        · rw [Category.assoc, Category.assoc, hf, pullback.lift_fst]
          rfl
        · rw [Category.assoc, Category.assoc, hb, pullback.lift_snd_assoc]
          exact (bilinearDomain.fstVar_comp _ _ _ _).symm
      · rw [Category.assoc, hs, pullback.lift_snd]
        rfl
    · rw [Category.assoc, pullback.lift_snd, Category.id_comp]
      apply pullback.hom_ext
      · apply hN.hom_ext
        · rw [Category.assoc, Category.assoc, hf, pullback.lift_fst]
          exact (bilinearDomain.sndVar_comp_algebra _ _ _ _).symm
        · rw [Category.assoc, Category.assoc, hb, pullback.lift_snd_assoc]
          exact (bilinearDomain.sndVar_comp _ _ _ _).symm
      · rw [Category.assoc, hs, pullback.lift_snd]
        exact bilinearDomain.toBase_eq _ _ _ _
  · apply pullback.hom_ext
    · refine ((Category.assoc _ _ _).trans ?_).trans (Category.id_comp _).symm
      refine (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_
      refine (congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans ?_
      exact (pullback.lift_fst_assoc _ _ _ _).trans (hf _)
    · refine ((Category.assoc _ _ _).trans ?_).trans (Category.id_comp _).symm
      refine (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans ?_
      exact (pullback.lift_fst_assoc _ _ _ _).trans (hs _)

end DerivedGeometry.SheafModuleSanity
