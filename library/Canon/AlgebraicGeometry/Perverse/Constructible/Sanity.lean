import Canon.AlgebraicGeometry.Perverse.Constructible
import Canon.Lemmas.ComplementaryLemmas.ConstructibleSheaf.ClosedPiece
import Canon.Lemmas.ComplementaryLemmas.ConstructibleSheaf.LocallyConstantKernel
import Canon.Lemmas.ComplementaryLemmas.ConstructibleSheaf.PointSheaf
import Canon.Lemmas.ComplementaryLemmas.HigherDirectImage.Open
import Canon.Lemmas.ComplementaryLemmas.HigherDirectImage.PuncturedPlane
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Instances.Irrational

/-!
# Tests for pairs of a stratification and local systems on its strata

Constructible sheaves for such a pair are local systems along the strata. If the higher direct images
of the chosen local systems are constructible, then a stratum in the closure of one with the constant
sheaf has a local system too. An example is the complex plane with the origin and its complement as
strata, and the constant sheaf on each of them.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace Set MicrolocalSheaf TopCat.Sheaf.Microlocal
open scoped ZeroObject

namespace ConstructibleSanity

section Finite

variable {R : Type u} [Ring R] {X : TopCat.{u}}

/-- An extension of sheaves with finitely generated stalks has finitely generated stalks. -/
theorem finite_stalk_of_shortExact {S : ShortComplex (X.Sheaf (ModuleCat.{u} R))}
    (hS : S.ShortExact) (x : X) (h₁ : Module.Finite R (S.X₁.presheaf.stalk x))
    (h₃ : Module.Finite R (S.X₃.presheaf.stalk x)) : Module.Finite R (S.X₂.presheaf.stalk x) := by
  let T := S.map (TopCat.Sheaf.forget (ModuleCat.{u} R) X ⋙
    TopCat.Presheaf.stalkFunctor (ModuleCat.{u} R) x)
  have h : T.ShortExact := hS.map_of_exact _
  have : Module.Finite R T.X₁ := h₁
  have : Module.Finite R T.X₃ := h₃
  exact Module.Finite.of_exact
    ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact T).1 h.exact)
    h.moduleCat_surjective_g

/-- An iterated extension of sheaves with finitely generated stalks has finitely generated
stalks. -/
theorem finite_stalk_of_isIteratedExtension {P : ObjectProperty (X.Sheaf (ModuleCat.{u} R))}
    (hP : ∀ G, P G → ∀ x : X, Module.Finite R (G.presheaf.stalk x))
    {G : X.Sheaf (ModuleCat.{u} R)} (hG : ObjectProperty.IsIteratedExtension P G) (x : X) :
    Module.Finite R (G.presheaf.stalk x) := by
  induction hG with
  | zero hA =>
    have := ModuleCat.subsingleton_of_isZero ((TopCat.Sheaf.forget (ModuleCat.{u} R) X ⋙
      TopCat.Presheaf.stalkFunctor (ModuleCat.{u} R) x).map_isZero hA)
    exact inferInstanceAs (Module.Finite R ((TopCat.Sheaf.forget (ModuleCat.{u} R) X ⋙
      TopCat.Presheaf.stalkFunctor (ModuleCat.{u} R) x).obj _))
  | extension S hS _ h₃ ih => exact finite_stalk_of_shortExact hS x ih (hP _ h₃ x)

/-- **A constructible sheaf is a local system along every stratum**: it is locally constant there,
with finitely generated stalks. -/
theorem isLocalSystemOn_of_isConstructible (D : TopCat.ConstructibilityPair R X)
    {F : X.Sheaf (ModuleCat.{u} R)} (hF : D.IsConstructible F) (i : D.ι) :
    F.IsLocalSystemOn (D.stratum i) := by
  refine ⟨(hF i).1, finite_stalk_of_isIteratedExtension (fun G ⟨l, ⟨e⟩⟩ x ↦ ?_) (hF i).2⟩
  let Γ := TopCat.Sheaf.forget (ModuleCat.{u} R) (TopCat.of (D.stratum i)) ⋙
    TopCat.Presheaf.stalkFunctor (ModuleCat.{u} R) x
  have : Module.Finite R (Γ.obj (D.sheaf i l)) := D.finite_stalk i l x
  exact Module.Finite.equiv (Γ.mapIso e.symm).toLinearEquiv

end Finite

section Strata

/-- **There are finitely many strata**: not all strata of an infinite space are points. -/
theorem exists_nontrivial_stratum {R : Type u} [Ring R] {X : TopCat.{u}} [Infinite X]
    (D : TopCat.ConstructibilityPair R X) : ∃ i, (D.stratum i).Nontrivial := by
  by_contra! h
  have := D.finite_ι
  exact infinite_univ (D.iUnion_eq ▸ finite_iUnion fun i ↦ (h i).finite)

/-- **Strata are locally closed**: the rational numbers are not a stratum of the real line. -/
theorem stratum_ne_range_ratCast (S : TopCat.Stratification (TopCat.of ℝ)) (i : S.ι) :
    S.stratum i ≠ range ((↑) : ℚ → ℝ) := fun h ↦ by
  have ho := (h ▸ S.isLocallyClosed i).isOpen_coborder
  rw [coborder, Rat.denseRange_cast.closure_range, ← compl_eq_univ_sdiff, compl_compl] at ho
  obtain ⟨x, hx, hx'⟩ := dense_irrational.inter_open_nonempty _ ho ⟨_, 0, rfl⟩
  exact hx' hx

end Strata

section Closure

/-- An iterated extension of members of an empty class is zero. -/
theorem isZero_of_isIteratedExtension {C : Type*} [Category C] [Abelian C] {P : ObjectProperty C}
    (hP : ∀ B, ¬ P B) {A : C} (h : P.IsIteratedExtension A) : IsZero A := by
  cases h with
  | zero hA => exact hA
  | extension S _ _ h₃ => exact (hP _ h₃).elim

/-- **A stratum in the closure of one that carries the constant sheaf carries a local system**: the
direct image of the constant sheaf is not zero there. -/
theorem nonempty_L_of_constantSheafObj {k : Type u} [Field k] {X : TopCat.{u}}
    (D : TopCat.ConstructibilityDatum k X) {i j : D.ι} (l : D.L i)
    (e : D.sheaf i l ≅ constantSheafObj k (TopCat.of (D.stratum i)) (ModuleCat.of k k)) {x : X}
    (hx : x ∈ D.stratum j) (hx' : x ∈ closure (D.stratum i)) : Nonempty (D.L j) := by
  by_contra h
  rw [not_nonempty_iff] at h
  let G := TopCat.Sheaf.pushforward (ModuleCat.{u} k) (TopCat.ofHom
    ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of (D.stratum i) ⟶ X)
  have : PreservesFiniteLimits G := inferInstance
  let F := constantSheafObj k (TopCat.of (D.stratum i)) (ModuleCat.of k k)
  have h₁ : IsZero (((G.rightDerived 0).obj (D.sheaf i l)).restrictSubset (D.stratum j)) :=
    isZero_of_isIteratedExtension (fun _ ⟨l, _⟩ ↦ h.elim l)
      (D.isConstructible_rightDerived i l 0 j).2
  have h₂ : IsZero ((moduleStalk k x).obj ((G.rightDerived 0).obj (D.sheaf i l))) :=
    ((moduleStalk k (⟨x, hx⟩ : D.stratum j)).map_isZero h₁).of_iso
      ((pullbackStalkIso (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ :
        TopCat.of (D.stratum j) ⟶ X) (⟨x, hx⟩ : D.stratum j)).symm.app _)
  have := ModuleCat.subsingleton_of_isZero (h₂.of_iso ((moduleStalk k
    x).mapIso (G.mapIso e.symm ≪≫ G.rightDerivedZeroIsoSelf.symm.app _)))
  obtain ⟨φ⟩ := TopCat.Sheaf.nonempty_frame_constantSheaf (TopCat.of (D.stratum i))
    (ModuleCat.of k k)
  obtain ⟨y, -, hy⟩ := mem_closure_iff.1 hx' univ isOpen_univ trivial
  obtain ⟨z, hz⟩ := TopCat.exists_ne_zero_constantSheaf_stalk (TopCat.of (D.stratum i))
    (ModuleCat.of k k) (⟨y, hy⟩ : D.stratum i)
  let a := (φ.equiv (⟨y, hy⟩ : D.stratum i) trivial).symm z
  have ha : a ≠ 0 := fun h ↦ hz ((LinearEquiv.map_eq_zero_iff _).1 h)
  let s : (G.obj F).presheaf.obj (op ⊤) := φ.sec a
  have hx₁ : x ∈ (⊤ : Opens X) := trivial
  obtain ⟨U, hU, iU, _, hs⟩ := (G.obj F).presheaf.germ_eq x hx₁ hx₁ s 0
    (Subsingleton.elim (α := (moduleStalk k x).obj (G.obj F)) _ _)
  obtain ⟨y, hyU, hy⟩ := mem_closure_iff.1 hx' U U.isOpen hU
  have h₃ : φ.equiv (⟨y, hy⟩ : D.stratum i) trivial a = 0 := by
    refine (F.presheaf.germ_res_apply (homOfLE (le_top : (Opens.map (TopCat.ofHom ⟨Subtype.val,
      continuous_subtype_val⟩ : TopCat.of (D.stratum i) ⟶ X)).obj U ≤ ⊤)) (⟨y, hy⟩ : D.stratum i)
        hyU (φ.sec a)).symm.trans ?_
    exact (congrArg (F.presheaf.germ _ (⟨y, hy⟩ : D.stratum i) hyU) (hs.trans (map_zero _))).trans
      (map_zero _)
  exact ha ((LinearEquiv.map_eq_zero_iff _).1 h₃)

end Closure

section Plane

/-- An object with the property is an iterated extension of such objects. -/
theorem isIteratedExtension_of_prop {C : Type*} [Category C] [Abelian C] {P : ObjectProperty C}
    {A : C} (h : P A) : P.IsIteratedExtension A :=
  .extension (ShortComplex.mk (0 : (0 : C) ⟶ A) (𝟙 A) zero_comp)
    (ShortComplex.Splitting.ofIsZeroOfIsIso _ (isZero_zero C) inferInstance).shortExact
    (.zero (isZero_zero C)) h

/-- The strata of the complex plane: the origin and its complement. -/
def planeStratum : Bool → Set ℂ
  | true => {0}
  | false => {0}ᶜ

instance (b : Bool) : ConnectedSpace (planeStratum b) := by
  cases b
  · exact isConnected_iff_connectedSpace.1
      (isConnected_compl_singleton_of_one_lt_rank (Complex.rank_real_complex ▸ by norm_num) (0 : ℂ))
  · exact isConnected_iff_connectedSpace.1 isConnected_singleton

instance (b : Bool) : LocallyConnectedSpace (planeStratum b) := by
  cases b
  · exact isOpen_compl_singleton.isOpenEmbedding_subtypeVal.locallyConnectedSpace
  · exact inferInstanceAs (LocallyConnectedSpace ({0} : Set ℂ))

variable (k : Type) [Field k]

/-- The complex plane with the origin and its complement as strata, and the constant sheaf on each
of them. -/
def planePair : TopCat.ConstructibilityPair k (TopCat.of ℂ) where
  ι := Bool
  stratum := planeStratum
  isLocallyClosed
    | true => isClosed_singleton.isLocallyClosed
    | false => isOpen_compl_singleton.isLocallyClosed
  pairwise_disjoint
    | true, false, _ => disjoint_compl_right
    | false, true, _ => disjoint_compl_left
    | true, true, h => (h rfl).elim
    | false, false, h => (h rfl).elim
  iUnion_eq := eq_univ_of_forall fun z ↦ mem_iUnion.2 <| by
    by_cases h : z = 0
    exacts [⟨true, h⟩, ⟨false, h⟩]
  locallyFinite := locallyFinite_of_finite _
  finite_ι := inferInstance
  closure_eq_iUnion
    | true => ⟨{true}, by simp [planeStratum]⟩
    | false => ⟨univ, by
      rw [planeStratum, closure_compl_singleton]
      refine (eq_univ_of_forall fun z ↦ ?_).symm
      by_cases h : z = 0
      exacts [mem_biUnion (mem_univ true) h, mem_biUnion (mem_univ false) h]⟩
  L _ := Unit
  finite_L _ := inferInstance
  sheaf b _ := constantSheafObj k (TopCat.of (planeStratum b)) (ModuleCat.of k k)
  isLocallyConstant _ _ := ComplementaryLemmas.isLocallyConstant_constantSheafObj _
  finite_stalk b _ x := Module.Finite.equiv (TopCat.constantSheafStalkIso
    (TopCat.of (planeStratum b)) (ModuleCat.of k k) x).symm.toLinearEquiv
  simple b _ := ComplementaryLemmas.simple_constantSheaf (X := TopCat.of (planeStratum b))

variable {k}

/-- On each stratum, zero and the constant sheaf of rank one are iterated extensions of the chosen
sheaves. -/
theorem isAdapted_planePair (b : Bool) {G : (TopCat.of (planeStratum b)).Sheaf (ModuleCat.{0} k)}
    (h : IsZero G ∨ Nonempty (G ≅ constantSheafObj k (TopCat.of (planeStratum b))
      (ModuleCat.of k k))) : (planePair k).IsAdapted b G := by
  obtain h | ⟨⟨e⟩⟩ := h
  · exact ⟨TopCat.Sheaf.isLocallyConstant_of_isZero h, .zero h⟩
  · exact ⟨(TopCat.Sheaf.locallyConstant _ k).prop_of_iso e.symm
      (ComplementaryLemmas.isLocallyConstant_constantSheafObj _), isIteratedExtension_of_prop ⟨(), ⟨e⟩⟩⟩

/-- An object isomorphic to an iterated extension is one. -/
theorem isIteratedExtension_of_iso {C : Type*} [Category C] [Abelian C] {P : ObjectProperty C}
    {A B : C} (e : A ≅ B) (h : P.IsIteratedExtension A) : P.IsIteratedExtension B := by
  cases h with
  | zero hA => exact .zero (hA.of_iso e.symm)
  | extension S hS h₁ h₃ =>
    let S' : ShortComplex C := .mk (S.f ≫ e.hom) (e.inv ≫ S.g) (by simp [S.zero])
    let i : S ≅ S' := ShortComplex.isoMk (Iso.refl _) e (Iso.refl _) (by simp [S']) (by simp [S'])
    exact .extension S' (ShortComplex.shortExact_of_iso i hS) h₁ h₃

/-- A sheaf isomorphic to a constructible one is constructible. -/
theorem isConstructible_of_iso {k : Type} [Field k] {X : TopCat.{0}}
    {D : TopCat.ConstructibilityPair k X} {F G : X.Sheaf (ModuleCat.{0} k)} (e : F ≅ G)
    (h : D.IsConstructible F) : D.IsConstructible G := fun i ↦ by
  let e' := (TopCat.Sheaf.pullback (ModuleCat.{0} k) (TopCat.ofHom
    ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of (D.stratum i) ⟶ X)).mapIso e
  exact ⟨(TopCat.Sheaf.locallyConstant _ k).prop_of_iso e' (h i).1,
    isIteratedExtension_of_iso e' (h i).2⟩

/-- The skyscraper sheaf at the origin is constructible. -/
theorem isConstructible_planePair_origin :
    (planePair k).IsConstructible
      (ComplementaryLemmas.closedConstant (X := TopCat.of ℂ) {0} (ModuleCat.of k k)) :=
  fun
    | false => isAdapted_planePair false (.inl (ComplementaryLemmas.isZero_restrictSubset_subspaceImage
        isClosed_singleton _ disjoint_compl_left))
    | true => isAdapted_planePair true (.inr ⟨ComplementaryLemmas.restrictSubspaceImageIso _
        (subset_refl _) ≪≫ (pullbackConstantIso k _).app _⟩)

/-- The stalks of a restriction to a subspace have finite dimension if those of the sheaf do. -/
theorem finite_stalk_restrictSubset {X : TopCat.{0}} {F : X.Sheaf (ModuleCat.{0} k)} {S : Set X}
    (x : S) (h : Module.Finite k (F.presheaf.stalk x.1)) :
    Module.Finite k ((F.restrictSubset S).presheaf.stalk x) :=
  Module.Finite.equiv (ComplementaryLemmas.stalkRestrictSubsetIso F x).symm.toLinearEquiv

/-- The inclusion of a stratum of the complex plane. -/
abbrev planeInclusion (b : Bool) : TopCat.of (planeStratum b) ⟶ TopCat.of ℂ :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

/-- The higher direct images of the constant sheaf at the origin are constructible: only the one in
degree zero is not zero. -/
theorem isConstructible_rightDerived_origin (n : ℕ) : (planePair k).IsConstructible
    (((TopCat.Sheaf.pushforward (ModuleCat.{0} k) (planeInclusion true)).rightDerived n).obj
      (constantSheafObj k (TopCat.of (planeStratum true)) (ModuleCat.of k k))) := by
  let G := TopCat.Sheaf.pushforward (ModuleCat.{0} k) (planeInclusion true)
  obtain _ | n := n
  · have : PreservesFiniteLimits G := inferInstance
    exact isConstructible_of_iso (G.rightDerivedZeroIsoSelf.app _).symm
      isConstructible_planePair_origin
  · have : PreservesFiniteColimits G := pushforward_preservesFiniteColimits
      isClosed_singleton.isClosedEmbedding_subtypeVal
    have h := ComplementaryLemmas.isZero_obj_rightDerived G (𝟭 _) n
      (constantSheafObj k (TopCat.of (planeStratum true)) (ModuleCat.of k k))
    exact fun b ↦ isAdapted_planePair b (.inl
      ((TopCat.Sheaf.pullback (ModuleCat.{0} k) (planeInclusion b)).map_isZero h))

/-- The higher direct images of the constant sheaf on the complement of the origin are constructible:
their stalks at the origin have finite dimension. -/
theorem isConstructible_rightDerived_compl (n : ℕ) : (planePair k).IsConstructible
    (((TopCat.Sheaf.pushforward (ModuleCat.{0} k) (planeInclusion false)).rightDerived n).obj
      (constantSheafObj k (TopCat.of (planeStratum false)) (ModuleCat.of k k))) := fun b ↦ by
  have hj : Topology.IsOpenEmbedding (planeInclusion false) :=
    isOpen_compl_singleton.isOpenEmbedding_subtypeVal
  obtain _ | _ := b
  · refine isAdapted_planePair false ?_
    obtain _ | n := n
    · have := isIso_openCounit (R := k) hj
      have : PreservesFiniteLimits
        (TopCat.Sheaf.pushforward (ModuleCat.{0} k) (planeInclusion false)) := inferInstance
      exact .inr ⟨(TopCat.Sheaf.pullback (ModuleCat.{0} k) _).mapIso
        ((TopCat.Sheaf.pushforward (ModuleCat.{0} k) _).rightDerivedZeroIsoSelf.app _) ≪≫
          (asIso (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} k)
            (planeInclusion false)).counit).app _⟩
    · exact .inl (ComplementaryLemmas.isZero_pullback_rightDerived hj n _)
  · have : Subsingleton (TopCat.of ((planePair k).stratum true)) :=
      inferInstanceAs (Subsingleton ({0} : Set ℂ))
    refine ⟨ComplementaryLemmas.isLocallyConstant_of_subsingleton _,
      ComplementaryLemmas.isIteratedExtension_of_finite_stalk (by exact ⟨(), ⟨Iso.refl _⟩⟩)
        (⟨0, rfl⟩ : ({0} : Set ℂ)) _ ?_⟩
    exact finite_stalk_restrictSubset (S := planeStratum true) ⟨0, rfl⟩
      (ComplementaryLemmas.finite_stalk_rightDerived_origin k n)

variable (k) in
/-- **The complex plane** with the origin and its complement as strata, and the constant sheaf on each
of them. -/
def planeDatum : TopCat.ConstructibilityDatum k (TopCat.of ℂ) where
  toConstructibilityPair := planePair k
  isConstructible_rightDerived
    | true, _, n => isConstructible_rightDerived_origin n
    | false, _, n => isConstructible_rightDerived_compl n

/-- The constant sheaf on the plane is constructible. -/
theorem isConstructible_planeDatum_constantSheafObj :
    (planeDatum k).IsConstructible (constantSheafObj k (TopCat.of ℂ) (ModuleCat.of k k)) :=
  fun b ↦ isAdapted_planePair b (.inr ⟨(pullbackConstantIso k _).app _⟩)

/-- The skyscraper sheaf at another point is not constructible. -/
theorem not_isConstructible_planeDatum_one : ¬ (planeDatum k).IsConstructible
    (ComplementaryLemmas.closedConstant (X := TopCat.of ℂ) {1} (ModuleCat.of k k)) := fun h ↦ by
  have h₁ := isOpen_compl_singleton.isOpenMap_subtype_val _
    (ComplementaryLemmas.isOpen_of_isLocallyConstant_closedConstant isClosed_singleton (h false).1)
  rw [Subtype.image_preimage_coe, inter_eq_right.2 (by simp)] at h₁
  exact not_isOpen_singleton (1 : ℂ) h₁

end Plane

end ConstructibleSanity

end
