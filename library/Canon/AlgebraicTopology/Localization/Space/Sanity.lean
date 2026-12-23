import Canon.AlgebraicTopology.Localization.Space
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

open CategoryTheory Limits AlgebraicTopology ContinuousMap
open scoped Topology

namespace TLocalSpaceSanity

/-- The map from the empty space to the point. -/
def emptyToPoint : TopCat.of PEmpty.{1} ⟶ TopCat.of PUnit.{1} :=
  TopCat.ofHom ⟨PEmpty.elim, continuous_of_discreteTopology⟩

/-- The inclusion of the point at `0 ∈ ℝ`. -/
def pointToReal : TopCat.of PUnit.{1} ⟶ TopCat.of ℝ :=
  TopCat.ofHom (ContinuousMap.const _ 0)

/-- The collapse `ℝ → ⋆`. -/
def realToPoint : TopCat.of ℝ ⟶ TopCat.of PUnit.{1} :=
  TopCat.ofHom (ContinuousMap.const _ PUnit.unit)

/-- The straight-line homotopy from `0` to `id` on `ℝ`. -/
def realHomotopy : TopCat.Homotopy (realToPoint ≫ pointToReal) (𝟙 (TopCat.of ℝ)) where
  toFun p := (p.1 : ℝ) * (p.2 : ℝ)
  continuous_toFun := (continuous_subtype_val.comp continuous_fst).mul continuous_snd
  map_zero_left x := by simp [realToPoint, pointToReal]
  map_one_left x := by simp

theorem finrank_sigmaConst (R : Type) [CommRing R] [Nontrivial R] (I : Type) [Fintype I] :
    Module.finrank R (∐ fun _ : I => ModuleCat.of R R : ModuleCat.{0} R) = Fintype.card I := by
  rw [((biproduct.isoCoproduct (fun _ : I => ModuleCat.of R R)).symm ≪≫
    ModuleCat.biproductIsoPi (fun _ : I => ModuleCat.of R R)).toLinearEquiv.finrank_eq]
  exact Module.finrank_fintype_fun_eq_card R

theorem finrank_H0 (R : Type) [CommRing R] [Nontrivial R] (X : Type) [TopologicalSpace X]
    [DiscreteTopology X] [Fintype X] :
    Module.finrank R (((singularHomologyFunctor (ModuleCat.{0} R) 0).obj
      (ModuleCat.of R R)).obj (TopCat.of X)) = Fintype.card X := by
  have : TotallyDisconnectedSpace (TopCat.of X) := inferInstanceAs (TotallyDisconnectedSpace X)
  rw [(singularHomologyFunctorZeroOfTotallyDisconnectedSpace (ModuleCat.{0} R) (ModuleCat.of R R)
    (TopCat.of X)).toLinearEquiv.finrank_eq]
  exact finrank_sigmaConst R X

theorem isZero_sigmaConst_empty (R : Type) [CommRing R] :
    IsZero (∐ fun _ : PEmpty.{1} => ModuleCat.of R R) :=
  (ModuleCat.isZero_of_subsingleton (ModuleCat.of R (PEmpty.{1} → R))).of_iso
    ((biproduct.isoCoproduct _).symm ≪≫ ModuleCat.biproductIsoPi _)

theorem isIso_of_zeroRing {A B : ModuleCat.{0} PUnit.{1}} (g : A ⟶ B) : IsIso g := by
  have := Module.subsingleton PUnit.{1} A
  have := Module.subsingleton PUnit.{1} B
  exact isIso_of_source_target_iso_zero g (ModuleCat.isZero_of_subsingleton A).isoZero
    (ModuleCat.isZero_of_subsingleton B).isoZero

theorem nontrivial_localization_primeTo (T : Set ℕ) :
    Nontrivial (Localization (Int.primeToSubmonoid T)) := by
  have := IsLocalization.isDomain_localization (M := Int.primeToSubmonoid T)
    fun x hx => mem_nonZeroDivisors_of_ne_zero (Int.mem_primeToSubmonoid.mp hx).1
  infer_instance

theorem basedHomotopic_real {Y : Type} [TopologicalSpace Y] (y₀ : Y) (h h' : C(Y, ℝ))
    (hh : h y₀ = 0) (hh' : h' y₀ = 0) : BasedHomotopic h h' y₀ (0 : ℝ) :=
  ⟨{ toFun := fun p => (1 - (p.1 : ℝ)) * h p.2 + (p.1 : ℝ) * h' p.2
     continuous_toFun := by fun_prop
     map_zero_left := fun y => by simp
     map_one_left := fun y => by simp
     prop' := fun t y hy => by
       rw [Set.mem_singleton_iff] at hy ⊢
       subst hy
       simp [hh, hh'] }⟩

theorem subsingleton_homotopyGroup_punit (j : ℕ) : Subsingleton (π_ j PUnit.{1} PUnit.unit) :=
  ⟨fun a b => Quotient.inductionOn₂ a b fun _p _q =>
    congrArg (Quotient.mk _) (Subtype.ext (Subsingleton.elim _ _))⟩

/-- Over the zero ring every map is an R-homology isomorphism. -/
theorem isHomologyIso_zeroRing {X Y : TopCat.{0}} (f : X ⟶ Y) :
    TopCat.IsHomologyIso PUnit.{1} f :=
  fun _ => isIso_of_zeroRing _

/-- The map `∅ → ⋆` is not an R-homology isomorphism for `R ≠ 0` (`H₀(∅) = 0`, `H₀(⋆) = R`). -/
theorem not_isHomologyIso_emptyToPoint (R : Type) [CommRing R] [Nontrivial R] :
    ¬ TopCat.IsHomologyIso R emptyToPoint := by
  intro h
  have := h 0
  have e := (asIso (((singularHomologyFunctor (ModuleCat.{0} R) 0).obj
    (ModuleCat.of R R)).map emptyToPoint)).toLinearEquiv.finrank_eq
  rw [finrank_H0 R PEmpty, finrank_H0 R PUnit] at e
  simp at e

/-- The inclusion `⋆ → ℝ` (a homotopy equivalence) is an R-homology isomorphism. -/
theorem isHomologyIso_pointToReal (R : Type) [CommRing R] :
    TopCat.IsHomologyIso R pointToReal := by
  intro n
  let F := (singularHomologyFunctor (ModuleCat.{0} R) n).obj (ModuleCat.of R R)
  have h1 : pointToReal ≫ realToPoint = 𝟙 _ := by ext x
  refine ⟨⟨F.map realToPoint, ?_, ?_⟩⟩
  · rw [← F.map_comp, h1, F.map_id]
  · rw [← F.map_comp, ← F.map_id]
    exact TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor realHomotopy _ n

/-- Over the zero ring every map is an R-cohomology isomorphism. -/
theorem isCohomologyIso_zeroRing {X Y : TopCat.{0}} (f : X ⟶ Y) :
    TopCat.IsCohomologyIso PUnit.{1} f :=
  fun _ _ => isIso_of_zeroRing _

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The map `∅ → ⋆` is not an R-cohomology isomorphism for `R ≠ 0`: `H⁰(⋆; R) = R`,
`H⁰(∅; R) = 0`. -/
theorem not_isCohomologyIso_emptyToPoint (R : Type) [CommRing R] [Nontrivial R] :
    ¬ TopCat.IsCohomologyIso R emptyToPoint := by
  intro h
  let C := (singularChainComplexFunctor (ModuleCat.{0} R)).obj (ModuleCat.of R R)
  let Y := (linearYoneda R (ModuleCat.{0} R)).obj (ModuleCat.of R R)
  let K : TopCat.{0} → HomologicalComplex (ModuleCat.{0} R) (ComplexShape.down ℕ).symm :=
    fun X => (Y.mapHomologicalComplex _).obj
      ((HomologicalComplex.opFunctor _ _).obj (Opposite.op (C.obj X)))
  have hZ : IsZero ((C.obj (TopCat.of PEmpty.{1})).X 0) :=
    (isZero_sigmaConst_empty R).of_iso ((HomologicalComplex.eval _ _ 0).mapIso
      (singularChainComplexFunctorIsoOfTotallyDisconnectedSpace (ModuleCat.{0} R)
        (ModuleCat.of R R) (TopCat.of PEmpty.{1})))
  have hKX : IsZero ((K (TopCat.of PEmpty.{1})).X 0) := by
    rw [ModuleCat.isZero_iff_subsingleton]
    exact ⟨fun a b => hZ.eq_of_src a b⟩
  have hA : IsZero ((K (TopCat.of PEmpty.{1})).homology 0) :=
    ShortComplex.isZero_homology_of_isZero_X₂ _ hKX
  have hB : IsZero ((K (TopCat.of PUnit.{1})).homology 0) :=
    hA.of_iso (@asIso _ _ _ _ _ (h (ModuleCat.of R R) 0))
  let e1 := singularChainComplexFunctorIsoOfTotallyDisconnectedSpace (ModuleCat.{0} R)
    (ModuleCat.of R R) (TopCat.of PUnit.{1})
  have hC : (C.obj (TopCat.of PUnit.{1})).d 1 0 = 0 := by
    have hc := e1.inv.comm 1 0
    have hAC : (ChainComplex.alternatingConst.obj
        (∐ fun _ : ↑(TopCat.of PUnit.{1}) => ModuleCat.of R R)).d 1 0 = 0 := by
      simp
    rw [hAC, Limits.zero_comp] at hc
    have hc' : (C.obj (TopCat.of PUnit.{1})).d 1 0 =
        e1.hom.f 1 ≫ e1.inv.f 1 ≫ (C.obj (TopCat.of PUnit.{1})).d 1 0 := by
      rw [← Category.assoc, ← HomologicalComplex.comp_f, e1.hom_inv_id, HomologicalComplex.id_f,
        Category.id_comp]
    rw [hc', hc, Limits.comp_zero]
  have hd : (K (TopCat.of PUnit.{1})).d 0 1 = 0 := by
    change Y.map ((C.obj (TopCat.of PUnit.{1})).d 1 0).op = 0
    rw [hC]
    simp
  let Kp := K (TopCat.of PUnit.{1})
  have eH : Kp.homology 0 ≅ Kp.X 0 :=
    (Kp.isoHomologyπ _ 0 rfl (Kp.shape _ _ fun hr => by simp at hr)).symm ≪≫
      Kp.iCyclesIso 0 1 ((ComplexShape.down ℕ).symm.next_eq' (by simp)) hd
  have hX : IsZero (Kp.X 0) := hB.of_iso eH.symm
  have hsub : Subsingleton ((C.obj (TopCat.of PUnit.{1})).X 0 ⟶ ModuleCat.of R R) :=
    ModuleCat.subsingleton_of_isZero hX
  let e10 := (HomologicalComplex.eval _ _ 0).mapIso e1
  have key := hsub.elim (e10.hom ≫ Sigma.desc fun _ => 𝟙 (ModuleCat.of R R))
    (e10.hom ≫ Sigma.desc fun _ => 0)
  have key2 := congrArg (fun φ => Sigma.ι (fun _ : ↑(TopCat.of PUnit.{1}) => ModuleCat.of R R)
    PUnit.unit ≫ e10.inv ≫ φ) key
  simp only [Iso.inv_hom_id_assoc, Sigma.ι_desc] at key2
  have := congrArg (fun φ : ModuleCat.of R R ⟶ ModuleCat.of R R => φ.hom (1 : R)) key2
  simp at this

/-- The inclusion `⋆ → ℝ` is a `ℤ_T`-equivalence for every `T` (weak equivalences are). -/
theorem isTLocalEquiv_pointToReal (T : Set ℕ) : TopCat.IsTLocalEquiv T pointToReal :=
  isHomologyIso_pointToReal _

/-- `∅ → ⋆` is a `ℤ_T`-equivalence for no `T`, including `T = ∅` (`ℤ_∅ = ℚ ≠ 0`). -/
theorem not_isTLocalEquiv_emptyToPoint (T : Set ℕ) : ¬ TopCat.IsTLocalEquiv T emptyToPoint := by
  have := nontrivial_localization_primeTo T
  exact not_isHomologyIso_emptyToPoint _

/-- The point is T-local for every `T`. -/
theorem isTLocalSpace_point (T : Set ℕ) : IsTLocalSpace T PUnit.unit.{1} := by
  intro X Y _ _ _ _ _ _ _ _ x₀ y₀ ξ _
  have hb : ∀ (f g : C(X, PUnit.{1})), BasedHomotopic f g x₀ PUnit.unit := fun f g =>
    (ContinuousMap.ext fun _ => rfl : f = g) ▸
      ContinuousMap.HomotopicWith.refl f fun _ _ => Set.mem_singleton_iff.mpr rfl
  refine ⟨fun g => ⟨⟨ContinuousMap.const Y PUnit.unit, rfl⟩, hb _ _⟩, fun h h' _ => ?_⟩
  have e : h.1 = h'.1 := ContinuousMap.ext fun _ => rfl
  rw [e]
  exact ContinuousMap.HomotopicWith.refl _ fun _ _ => Set.mem_singleton_iff.mpr rfl

/-- `ℝ` based at `0` (based contractible) is T-local for every `T`: every based map into it is
based null-homotopic. -/
theorem isTLocalSpace_real (T : Set ℕ) : IsTLocalSpace T (0 : ℝ) := by
  intro X Y _ _ _ _ _ _ _ _ x₀ y₀ ξ _
  refine ⟨fun g => ⟨⟨ContinuousMap.const Y 0, rfl⟩, ?_⟩, fun h h' _ => ?_⟩
  · exact basedHomotopic_real x₀ _ g.1 rfl g.2
  · exact basedHomotopic_real y₀ h.1 h'.1 h.2 h'.2

/-- The based inclusion `⋆ → ℝ`, `⋆ ↦ 0`. -/
def pointToRealBased : BasedMap PUnit.unit.{1} (0 : ℝ) := ⟨ContinuousMap.const _ 0, rfl⟩

/-- The based map `Bool → ℝ`, constant at `0`. -/
def boolToReal : BasedMap true (0 : ℝ) := ⟨ContinuousMap.const _ 0, rfl⟩

/-- `⋆ → ℝ` is a localization of the point at every `T`. -/
theorem isTLocalization_pointToReal (T : Set ℕ) : IsTLocalization T pointToRealBased :=
  ⟨isTLocalSpace_real T, isHomologyIso_pointToReal _⟩

/-- The constant map `Bool → ℝ` into a T-local space is not a localization at `T`: it is not a
`ℤ_T`-equivalence (`H₀(Bool; ℤ_T) = ℤ_T²`, `H₀(ℝ; ℤ_T) = ℤ_T`). -/
theorem not_isTLocalization_boolToReal (T : Set ℕ) : ¬ IsTLocalization T boolToReal := by
  intro h
  have := nontrivial_localization_primeTo T
  let R := ULift.{0} (Localization (Int.primeToSubmonoid T))
  let F := (singularHomologyFunctor (ModuleCat.{0} R) 0).obj (ModuleCat.of R R)
  have := h.2 0
  have := isHomologyIso_pointToReal R 0
  have e1 := (asIso (F.map (TopCat.ofHom boolToReal.1))).toLinearEquiv.finrank_eq
  have e2 := (asIso (F.map pointToReal)).toLinearEquiv.finrank_eq
  rw [← e2, finrank_H0 R Bool, finrank_H0 R PUnit] at e1
  simp at e1

/-- On the additive H-space `ℝ`, the third power map is multiplication by `3`. -/
theorem powMap_real_three (x : ℝ) : HSpace.powMap ℝ 3 x = 3 * x := by
  have h : HSpace.powMap ℝ 3 x = x + x + x := rfl
  rw [h]
  ring

/-- The `0`-th power map is constant at the unit `0` of `ℝ`, not the identity. -/
theorem powMap_real_zero (x : ℝ) : HSpace.powMap ℝ 0 x = 0 := rfl

/-- The identity of `X` is a principal `K(0, n + 1)`-fibration, with `K` a point. -/
noncomputable def principalFibrationId (n : ℕ) (X : Type) [TopologicalSpace X] :
    PrincipalFibration n (ContinuousMap.id X) where
  G := PUnit
  K := PUnit
  k₀ := PUnit.unit
  homotopyGroupEquiv :=
    haveI := subsingleton_homotopyGroup_punit (n + 1)
    { toFun := fun _ => 1
      invFun := fun _ => 1
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl }
  subsingleton_homotopyGroup := fun j _ => subsingleton_homotopyGroup_punit j
  k := ContinuousMap.const X PUnit.unit
  equiv :=
    { toFun := fun x => ⟨(x, ContinuousMap.const unitInterval PUnit.unit), rfl, rfl⟩
      invFun := fun p => p.1.1
      left_inv := fun _ => rfl
      right_inv := fun _ => Subtype.ext (Prod.ext rfl (Subsingleton.elim _ _))
      continuous_toFun := (continuous_id.prodMk continuous_const).subtype_mk _
      continuous_invFun := continuous_fst.comp continuous_subtype_val }
  fst_equiv := fun _ => rfl

/-- The identity of `X` refined by one (trivial) principal fibration. -/
noncomputable def principalRefinementId (n : ℕ) (X : Type) [TopologicalSpace X] :
    PrincipalRefinement n (ContinuousMap.id X) where
  length := 1
  stage := fun _ => X
  proj := fun _ => ContinuousMap.id X
  principal := fun _ _ => principalFibrationId n X
  lift := fun _ => ContinuousMap.id X
  equivTop := Homeomorph.refl X
  equivBot := Homeomorph.refl X
  lift_length := fun _ => rfl
  lift_zero := fun _ => rfl
  proj_lift := fun _ _ _ => rfl

/-- The degenerate witness at level `1` (the source's range, `K(G, 2)`): the identity of a
point is a principal `K(0, 2)`-fibration, with `G = 0` and `K` a point. -/
noncomputable def principalFibrationPt :
    PrincipalFibration 1 (ContinuousMap.id PUnit.{1}) :=
  principalFibrationId 1 PUnit

/-- The degenerate witness at level `1`: the identity of a point refined by one trivial
principal `K(0, 2)`-fibration. -/
noncomputable def principalRefinementPt :
    PrincipalRefinement 1 (ContinuousMap.id PUnit.{1}) :=
  principalRefinementId 1 PUnit

/-- A principal fibration is surjective: `K(G, n + 1)` is path connected. -/
theorem principalFibration_surjective {n : ℕ} {E B : Type} [TopologicalSpace E]
    [TopologicalSpace B] {q : C(E, B)} (P : PrincipalFibration n q) : Function.Surjective q := by
  let _ := P.topologicalSpace
  intro b
  have := P.subsingleton_homotopyGroup 0 (by omega)
  have hs : Subsingleton (ZerothHomotopy P.K) :=
    (HomotopyGroup.pi0EquivZerothHomotopy (x := P.k₀)).symm.subsingleton
  have hj : Joined P.k₀ (P.k b) :=
    Quotient.exact (hs.elim (Quotient.mk (pathSetoid P.K) P.k₀)
      (Quotient.mk (pathSetoid P.K) (P.k b)))
  refine ⟨P.equiv.symm ⟨(b, hj.somePath.toContinuousMap), hj.somePath.source,
    hj.somePath.target⟩, ?_⟩
  rw [← P.fst_equiv, Homeomorph.apply_symm_apply]

/-- A map with a principal refinement is surjective. -/
theorem principalRefinement_surjective {n : ℕ} {E B : Type} [TopologicalSpace E]
    [TopologicalSpace B] {f : C(E, B)} (R : PrincipalRefinement n f) : Function.Surjective f := by
  let _ := R.topologicalSpace
  have key : ∀ d i, i + d = R.length → Function.Surjective (R.lift i) := by
    intro d
    induction d with
    | zero =>
      intro i hi y
      have hi' : i = R.length := by omega
      subst hi'
      exact ⟨R.equivTop.symm y, by rw [R.lift_length, Homeomorph.apply_symm_apply]⟩
    | succ d ih =>
      intro i hi y
      obtain ⟨z, rfl⟩ := principalFibration_surjective (R.principal i (by omega)) y
      obtain ⟨x, rfl⟩ := ih (i + 1) (by omega) z
      exact ⟨x, (R.proj_lift i (by omega) x).symm⟩
  intro b
  obtain ⟨x, hx⟩ := key R.length 0 (Nat.zero_add _) (R.equivBot b)
  exact ⟨x, R.equivBot.injective ((R.lift_zero x).symm.trans hx)⟩

/-- `∅ → ⋆` has no principal refinement at any level. -/
theorem isEmpty_principalRefinement_emptyToPoint (n : ℕ) :
    IsEmpty (PrincipalRefinement n (⟨PEmpty.elim, continuous_of_discreteTopology⟩ :
      C(PEmpty.{1}, PUnit.{1}))) :=
  ⟨fun R => by
    obtain ⟨x, _⟩ := principalRefinement_surjective R PUnit.unit
    exact x.elim⟩

/-- The tower `⋯ → ∅ → ∅ → ⋆`: `X₀` a point, `X_{n+1}` empty. -/
abbrev emptyTower (n : ℕ) : Type := {_u : Unit // n = 0}

/-- The maps of `emptyTower`. -/
def emptyTowerMap (n : ℕ) : C(emptyTower (n + 1), emptyTower n) :=
  ⟨fun x => absurd x.2 (Nat.succ_ne_zero n), continuous_of_discreteTopology⟩

/-- The tower `⋯ → ∅ → ⋆` has no principal refinement (its first map is not surjective). -/
theorem isEmpty_towerPrincipalRefinement : IsEmpty (TowerPrincipalRefinement emptyTowerMap) :=
  ⟨fun R => by
    obtain ⟨x, _⟩ := principalRefinement_surjective (R 0) ⟨(), rfl⟩
    exact absurd x.2 (Nat.succ_ne_zero 0)⟩

end TLocalSpaceSanity
