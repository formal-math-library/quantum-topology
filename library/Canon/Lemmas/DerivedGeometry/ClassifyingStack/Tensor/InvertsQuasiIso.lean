import Canon.DerivedGeometry.Representation.DerivedCategory
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Tensor.StableVertical
import Canon.Lemmas.InfinityCat.LocalizationBridgeConverse
import Canon.Lemmas.InfinityCat.LocalizationDeformation
import Canon.Lemmas.InfinityCat.NerveClassClosure
import Canon.Lemmas.InfinityCat.RelativeLocalization.Comparison
import Canon.Lemmas.InfinityCat.RelativeLocalization.OverFinPtd
import Canon.Lemmas.InfinityCat.SegalConservative

/-!
# Symmetric monoidal functors that invert quasi-isomorphisms of complexes of comodules

The nerve of the operator category of complexes of comodules is coCartesian over pointed finite
sets, transports being tensor products.  A symmetric monoidal functor out of it that inverts the
quasi-isomorphisms of complexes inverts all quasi-isomorphisms of tuples, as invertibility in a
symmetric monoidal infinity-category is detected position by position.

## Main results

* `DerivedGeometry.ComoduleTuple.isCoCartesianFibration_proj`
* `DerivedGeometry.ComoduleTuple.invertsEdges_of_vertical`
* `DerivedGeometry.ComoduleTuple.invertsEdges_of_underlying`
* `DerivedGeometry.ComoduleTuple.isLocalizationAt_comoduleTupleQuasiIsos`
* `DerivedGeometry.ComoduleTuple.invertsEdges_of_isDerivedRepresentationCategory`
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat DerivedGeometry.Koszul
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace DerivedGeometry

namespace ModuleTuple

variable {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k} {m n : FinPtd.{u}}
  {M : Fin m.card → DGModule R.obj} {N : Fin n.card → DGModule R.obj}

/-- An isomorphism of tuples over one algebra is a quasi-isomorphism. -/
theorem isQuasiIso_of_inverse (f : (⟨R, m, M⟩ : ModuleTuple.{u} k) ⟶ ⟨R, n, N⟩)
    (f' : (⟨R, n, N⟩ : ModuleTuple.{u} k) ⟶ ⟨R, m, M⟩) (hA : f.algHom = 𝟙 R)
    (hA' : f'.algHom = 𝟙 R) (h₁ : f ≫ f' = 𝟙 _) (h₂ : f' ≫ f = 𝟙 _) : IsQuasiIso f := by
  obtain ⟨φ, α, maps⟩ := f
  obtain ⟨φ', α', maps'⟩ := f'
  obtain rfl : φ = 𝟙 R := hA
  obtain rfl : φ' = 𝟙 R := hA'
  have hα : α ≫ α' = 𝟙 m := congrArg ModuleTuple.Hom.indexHom h₁
  have hα' : α' ≫ α = 𝟙 n := congrArg ModuleTuple.Hom.indexHom h₂
  have : IsIso α := ⟨α', hα, hα'⟩
  have : IsIso α' := ⟨α, hα', hα⟩
  choose src hsrc using exists_fibre_eq_singleton α
  choose src' hsrc' using exists_fibre_eq_singleton α'
  choose g hg using fun j => MultilinearMap.exists_hom_eq (A := R.obj) (maps j) (hsrc j)
  choose g' hg' using fun a => MultilinearMap.exists_hom_eq (A := R.obj) (maps' a) (hsrc' a)
  let f : (⟨R, m, M⟩ : ModuleTuple.{u} k) ⟶ ⟨R, n, N⟩ := ⟨𝟙 R, α, maps⟩
  let f' : (⟨R, n, N⟩ : ModuleTuple.{u} k) ⟶ ⟨R, m, M⟩ := ⟨𝟙 R, α', maps'⟩
  have ef : f = unaryHom (X := ⟨R, m, M⟩) (Y := ⟨R, n, N⟩) (𝟙 R) α src hsrc
      (fun j => toRestrictId (g j)) :=
    ModuleTuple.Hom.ext rfl rfl hg
  have ef' : f' = unaryHom (X := ⟨R, n, N⟩) (Y := ⟨R, m, M⟩) (𝟙 R) α' src' hsrc'
      (fun a => toRestrictId (g' a)) :=
    ModuleTuple.Hom.ext rfl rfl hg'
  have : IsIso f.indexHom := inferInstanceAs (IsIso α)
  refine isQuasiIso_of_maps_eq f src hsrc g (fun j => ?_) hg
  have hj : fibre α' (src j) = {j} := by
    obtain ⟨b, hb⟩ := exists_fibre_eq_singleton α' (src j)
    have h₀ : α (src j) = some j := mem_fibre.1 ((hsrc j).symm ▸ Finset.mem_singleton_self _)
    have hc : (α (src j)).bind α' = some (src j) := congrFun hα (src j)
    rw [hb]
    refine congrArg _ (Finset.mem_singleton.1 (hb ▸ mem_fibre.2 ?_)).symm
    exact (congrArg (fun o => o.bind α') h₀).symm.trans hc
  obtain ⟨G, hG⟩ := MultilinearMap.exists_hom_eq (A := R.obj) (maps' (src j)) hj
  have hGg : ∀ x : ∀ a, (M a).Homog, G.toLinearMap ((g j).toLinearMap (x (src j)).val) =
      (x (src j)).val := fun x => by
    let w : ∀ b, (N b).Homog := fun b =>
      ⟨(x (src b)).degree, (g b).toLinearMap (x (src b)).val, (g b).map_mem (x (src b)).mem⟩
    have e := congrArg (fun K : (⟨R, m, M⟩ : ModuleTuple.{u} k) ⟶ ⟨R, m, M⟩ =>
      (K.maps (src j)).toFun x) h₁
    refine Eq.trans ?_ e
    have e' : ((f ≫ f').maps (src j)).toFun x =
        (g' (src j)).toLinearMap ((maps (src' (src j))).toFun x) :=
      (congrArg (fun K : (⟨R, n, N⟩ : ModuleTuple.{u} k) ⟶ ⟨R, m, M⟩ =>
        ((f ≫ K).maps (src j)).toFun x) ef').trans
        (comp_unaryHom_maps (X := ⟨R, n, N⟩) (Y := ⟨R, m, M⟩) _ _ src' hsrc' _ f (src j) x)
    refine ((hG w).symm.trans ((hg' (src j) w).trans ?_)).trans e'.symm
    exact congrArg (g' (src j)).toLinearMap (hg (src' (src j)) x).symm
  have hgG : ∀ w : ∀ b, (N b).Homog, (g j).toLinearMap (G.toLinearMap (w j).val) = (w j).val :=
    fun w => by
      have e := congrArg (fun K : (⟨R, n, N⟩ : ModuleTuple.{u} k) ⟶ ⟨R, n, N⟩ =>
        (K.maps j).toFun w) h₂
      refine Eq.trans ?_ e
      refine Eq.trans (congrArg (g j).toLinearMap (hG w).symm) ?_
      exact ((congrArg (fun K : (⟨R, m, M⟩ : ModuleTuple.{u} k) ⟶ ⟨R, n, N⟩ =>
        ((f' ≫ K).maps j).toFun w) ef).trans
        (comp_unaryHom_maps (X := ⟨R, m, M⟩) (Y := ⟨R, n, N⟩) _ _ src hsrc _ f' j w)).symm
  have hleft : ∀ u, G.toLinearMap ((g j).toLinearMap u) = u := fun u => by
    induction u using DGModule.induction_on with
    | h₀ => simp
    | hadd y z hy hz => rw [map_add, map_add, hy, hz]
    | hmem l y hy => simpa using hGg (DGModule.slot (fun a => (M a).zeroHomog) (src j) ⟨l, y, hy⟩)
  have hright : ∀ l y, y ∈ (N j).deg l → (g j).toLinearMap (G.toLinearMap y) = y :=
    fun l y hy => by
      simpa using hgG (DGModule.slot (fun b => (N b).zeroHomog) j ⟨l, y, hy⟩)
  refine DGModule.quasiIsomorphisms_of_bijective ⟨Function.LeftInverse.injective hleft, fun y => ?_⟩
    fun l y hy => ⟨_, G.map_mem hy, hright l y hy⟩
  refine ⟨G.toLinearMap y, ?_⟩
  induction y using DGModule.induction_on with
  | h₀ => simp
  | hadd y z hy hz => rw [map_add, map_add, hy, hz]
  | hmem l y hy => exact hright l y hy

end ModuleTuple

variable (k : Type u) [Field k]

/-- The quasi-isomorphisms of tuples of complexes of comodules. -/
abbrev comoduleTupleQuasiIsos (H : Type u) [CommRing H] [Bialgebra k H] :
    MorphismProperty (ComoduleTuple k H) :=
  fun _ _ f => ModuleTuple.IsQuasiIso f.1

namespace ComoduleTuple

variable (H : Type u) [CommRing H] [Bialgebra k H]

variable {k H}

/-- Strongly cocartesian maps of tuples give coCartesian edges. -/
theorem isCoCartesianEdge_proj_mk₁ {X Y : ComoduleTuple k H} {i : FinPtd.{u + 1}}
    (f : (toFinPtd k H).obj X ⟶ i) (φ : X ⟶ Y) [h : (toFinPtd k H).IsStronglyCocartesian f φ] :
    IsCoCartesianEdge (proj k H) (ComposableArrows.mk₁ φ) :=
  RelativeLocalization.isCoCartesianEdge_operatorProj (P := toFinPtd k H) φ h

variable (k H)

/-- The operator category of complexes of comodules is coCartesian over pointed finite sets. -/
theorem isCoCartesianFibration_proj : IsCoCartesianFibration (proj k H) := by
  refine ⟨innerFibration_of_quasicategory_nerve _, fun x f hf => ?_⟩
  obtain ⟨X, rfl⟩ := ComposableArrows.mk₀_surjective x
  obtain ⟨a, b, α, rfl⟩ := ComposableArrows.mk₁_surjective (C := FinPtd.{u + 1}) f
  obtain rfl : a = (toFinPtd k H).obj X := congrArg nerveEquiv hf
  have := isStronglyCocartesian_liftHom (X := X) α
  refine ⟨ComposableArrows.mk₁ (liftHom X α), ComposableArrows.ext₀ rfl, ?_,
    isCoCartesianEdge_proj_mk₁ α (liftHom X α)⟩
  exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

variable {k H} {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}} {h : nerve (ComoduleTuple k H) ⟶ V}

/-- An edge of the complexes given by a quasi-isomorphism of one complex is inverted. -/
theorem isInvertibleEdge_app_of_point
    (hinv : ∀ e ∈ quasiIsoEdges (k := k) (H := H),
      V.IsInvertibleEdge (h.app _ ((underlying (proj k H)).ι.app _ e)))
    {X Y : ComoduleTuple k H} (f : X ⟶ Y)
    [(toFinPtd k H).IsHomLift (𝟙 (FinPtd.of.{u + 1} 1)) f] (hq : ModuleTuple.IsQuasiIso f.1) :
    V.IsInvertibleEdge (h.app _ (ComposableArrows.mk₁ f)) := by
  have hX : (toFinPtd k H).obj X = FinPtd.of.{u + 1} 1 :=
    IsHomLift.domain_eq (toFinPtd k H) (𝟙 (FinPtd.of.{u + 1} 1)) f
  have hY : (toFinPtd k H).obj Y = FinPtd.of.{u + 1} 1 :=
    IsHomLift.codomain_eq (toFinPtd k H) (𝟙 (FinPtd.of.{u + 1} 1)) f
  have hmem : (proj k H).app (op ⦋1⦌) (ComposableArrows.mk₁ f) =
      (NFin.{u + 1}).σ 0 (NFin.pt 1) :=
    ComposableArrows.ext₁ hX hY (IsHomLift.fac' (toFinPtd k H) (𝟙 (FinPtd.of.{u + 1} 1)) f)
  exact hinv ⟨ComposableArrows.mk₁ f, mem_fibre_of_app_eq (SimplexCategory.σ 0) hmem⟩ hq

/-- A symmetric monoidal functor that inverts the quasi-isomorphisms of complexes inverts the
quasi-isomorphisms of tuples that fix the positions. -/
theorem isInvertibleEdge_app_of_vertical (hq : IsSymmetricMonoidal q)
    (hh : IsSymMonFunctor (proj k H) q h)
    (hinv : ∀ e ∈ quasiIsoEdges (k := k) (H := H),
      V.IsInvertibleEdge (h.app _ ((underlying (proj k H)).ι.app _ e)))
    {X Y : ComoduleTuple k H} (f : X ⟶ Y) (hf : verticalQuasiIso k H f) :
    V.IsInvertibleEdge (h.app _ (ComposableArrows.mk₁ f)) := by
  have hqi : InnerFibration q := hq.isCoCartesianFibration.1
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have : Quasicategory V := quasicategory_of_innerFibration q
  have : (toFinPtd k H).IsHomLift (𝟙 ((toFinPtd k H).obj X)) f := hf.1
  obtain ⟨c, M⟩ := X
  obtain ⟨N, rfl⟩ := exists_eq_of_obj_eq (c := c) (X := Y)
    (@IsHomLift.codomain_eq _ _ _ _ (toFinPtd k H) _ _ _ _ _ f hf.1)
  let X : ComoduleTuple k H := ⟨c, M⟩
  let Y : ComoduleTuple k H := ⟨c, N⟩
  let n := c.card
  let hsq : ∀ {A B : ComoduleTuple k H} (m : A ⟶ B),
      Edge (h.app _ (ComposableArrows.mk₀ A)) (h.app _ (ComposableArrows.mk₀ B)) :=
    fun m => (nerve.edgeMk m).map h
  have hcomp : ∀ {A B C : ComoduleTuple k H} (m : A ⟶ B) (m' : B ⟶ C),
      HomotopyCategory.homMk (hsq m).toTruncated ≫ HomotopyCategory.homMk (hsq m').toTruncated =
        HomotopyCategory.homMk (hsq (m ≫ m')).toTruncated := fun m m' =>
    HomotopyCategory.homMk_comp_homMk
      ((((nerve.nonempty_compStruct_iff m m' (m ≫ m')).2 rfl).some).map h).toTruncated
  have happ : ∀ {A B : ComoduleTuple k H} (m : A ⟶ B),
      q.app _ (hsq m).edge = ComposableArrows.mk₁ ((toFinPtd k H).map m) := fun m =>
    (congrArg (fun ψ : nerve (ComoduleTuple k H) ⟶ NFin.{u + 1} =>
      ψ.app (op ⦋1⦌) (ComposableArrows.mk₁ m)) hh.1).trans
      (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)
  obtain ⟨F, hF, hFe⟩ := hq.segal n
  refine (SSet.isInvertibleEdge_iff_isIso_homMk (hsq f)).2
    (isIso_homMk_of_pi_lift (D := FinPtd.{u + 1}) hqi hF hFe (hsq f)
      ((happ f).trans (ComposableArrows.ext₁ rfl rfl ?_)) fun i => ?_)
  · exact IsHomLift.fac' (toFinPtd k H) (𝟙 ((toFinPtd k H).obj X)) f
  -- transport along the projection to the `i`-th position
  let α : (toFinPtd k H).obj X ⟶ FinPtd.of.{u + 1} 1 := FinPtd.rho.{u + 1} n i
  have hφ := isStronglyCocartesian_liftHom (X := X) α
  have hψ := isStronglyCocartesian_liftHom (X := Y) α
  have hcomp' : (toFinPtd k H).IsHomLift α ((f : X ⟶ Y) ≫ liftHom Y α) := by
    have hfid : (toFinPtd k H).map (f : X ⟶ Y) = 𝟙 ((toFinPtd k H).obj X) :=
      (@IsHomLift.fac' _ _ _ _ (toFinPtd k H) _ _ _ _ _ f hf.1).trans
        ((Category.id_comp _).trans (Category.id_comp _))
    refine IsHomLift.of_fac' _ _ _ rfl rfl ?_
    exact (((toFinPtd k H).map_comp (f : X ⟶ Y) (liftHom Y α)).trans
      ((congrArg (· ≫ (toFinPtd k H).map (liftHom Y α)) hfid).trans (Category.id_comp _))).trans
        ((Category.id_comp _).trans (Category.comp_id _)).symm
  let w := Functor.IsStronglyCocartesian.map (toFinPtd k H) α (liftHom X α)
    (g := 𝟙 _) (Category.comp_id α).symm (f ≫ liftHom Y α)
  have hw : liftHom X α ≫ w = f ≫ liftHom Y α :=
    Functor.IsStronglyCocartesian.fac (toFinPtd k H) α (liftHom X α) (Category.comp_id α).symm _
  have hwl : (toFinPtd k H).IsHomLift (𝟙 (FinPtd.of.{u + 1} 1)) w :=
    Functor.IsStronglyCocartesian.map_isHomLift (toFinPtd k H) α (liftHom X α)
      (Category.comp_id α).symm (f ≫ liftHom Y α)
  have hwq : verticalQuasiIso k H w :=
    (isStableVertical_verticalQuasiIso k H).transport α (liftHom X α) (liftHom Y α) f w hφ hψ hwl hw hf
  refine ⟨_, _, hsq (liftHom X α), hsq (liftHom Y α), hsq w,
    hh.2 _ (isCoCartesianEdge_proj_mk₁ α (liftHom X α)),
    hh.2 _ (isCoCartesianEdge_proj_mk₁ (X := Y) α (liftHom Y α)),
    happ (liftHom X α), happ (liftHom Y α),
    (happ w).trans (ComposableArrows.ext₁ rfl rfl ?_), ?_, ?_⟩
  · exact IsHomLift.fac' (toFinPtd k H) (𝟙 (FinPtd.of.{u + 1} 1)) w
  · rw [hcomp, hcomp, hw]
  · exact (SSet.isInvertibleEdge_iff_isIso_homMk _).1
      (isInvertibleEdge_app_of_point hinv w hwq.2)

/-- A map out of the nerve of tuples that inverts the quasi-isomorphisms fixing the positions
inverts all quasi-isomorphisms of tuples. -/
theorem invertsEdges_of_vertical [Quasicategory V]
    (hv : ∀ {X Y : ComoduleTuple k H} (f : X ⟶ Y), verticalQuasiIso k H f →
      V.IsInvertibleEdge (h.app _ (ComposableArrows.mk₁ f))) :
    LocalizationExistence.InvertsEdges (nerveEdges (comoduleTupleQuasiIsos k H)) h := by
  intro e he
  obtain ⟨X, Y, f, rfl⟩ := ComposableArrows.mk₁_surjective (C := ComoduleTuple k H) e
  have hf : ModuleTuple.IsQuasiIso f.1 := he
  -- split off the bijection of positions
  let γ : (toFinPtd k H).obj X ⟶ (toFinPtd k H).obj Y := (toFinPtd k H).map f
  obtain ⟨γ', hγ₁, hγ₂⟩ := hf.1.out
  have hγ : IsIso γ := ⟨γ', hγ₁, hγ₂⟩
  let φ := liftHom X γ
  have hφ : (toFinPtd k H).IsStronglyCocartesian γ φ := isStronglyCocartesian_liftHom (X := X) γ
  have : IsIso φ := Functor.IsStronglyCocartesian.isIso_of_base_isIso (toFinPtd k H) γ φ
  have hfl : (toFinPtd k H).IsHomLift γ f := IsHomLift.map (toFinPtd k H) f
  let v := Functor.IsStronglyCocartesian.map (toFinPtd k H) γ φ
    (g := 𝟙 _) (Category.comp_id γ).symm f
  have hφv : φ ≫ v = f :=
    Functor.IsStronglyCocartesian.fac (toFinPtd k H) γ φ (Category.comp_id γ).symm f
  have hvl : (toFinPtd k H).IsHomLift (𝟙 ((toFinPtd k H).obj Y)) v :=
    Functor.IsStronglyCocartesian.map_isHomLift (toFinPtd k H) γ φ (Category.comp_id γ).symm f
  have hvq : ModuleTuple.IsQuasiIso v.1 := by
    rw [← IsIso.inv_hom_id_assoc φ v, hφv]
    exact ModuleTuple.IsQuasiIso.comp (R := groundAlgebra k)
      (ModuleTuple.isQuasiIso_of_inverse (R := groundAlgebra k) (inv φ).1 φ.1
        (groundAlgebra_hom_ext _ _) (groundAlgebra_hom_ext _ _)
        (congrArg Subtype.val (IsIso.inv_hom_id φ)) (congrArg Subtype.val (IsIso.hom_inv_id φ)))
      hf (groundAlgebra_hom_ext _ _) (groundAlgebra_hom_ext _ _)
  rw [← hφv]
  exact isInvertibleEdge_app_comp h
    (LocalizationExistence.isInvertibleEdge_app h (isInvertibleEdge_nerve_mk₁ φ))
    (hv v ⟨hvl, hvq⟩)

/-- **A symmetric monoidal functor that inverts the quasi-isomorphisms of complexes inverts all
quasi-isomorphisms of tuples.** -/
theorem invertsEdges_of_underlying (hq : IsSymmetricMonoidal q)
    (hh : IsSymMonFunctor (proj k H) q h)
    (hinv : ∀ e ∈ quasiIsoEdges (k := k) (H := H),
      V.IsInvertibleEdge (h.app _ ((underlying (proj k H)).ι.app _ e))) :
    LocalizationExistence.InvertsEdges (nerveEdges (comoduleTupleQuasiIsos k H)) h := by
  have hqi : InnerFibration q := hq.isCoCartesianFibration.1
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have : Quasicategory V := quasicategory_of_innerFibration q
  exact invertsEdges_of_vertical fun f hf => isInvertibleEdge_app_of_vertical hq hh hinv f hf

/-- A localisation of the tuples at the quasi-isomorphisms fixing the positions is one at all
quasi-isomorphisms of tuples. -/
theorem isLocalizationAt_comoduleTupleQuasiIsos [Quasicategory V]
    (hloc : IsLocalizationAt (nerveEdges (verticalQuasiIso k H)) h) :
    IsLocalizationAt (nerveEdges (comoduleTupleQuasiIsos k H)) h :=
  isLocalizationAt_of_generated hloc (fun _ he => he.2) fun _ _ _ hG =>
    invertsEdges_of_vertical fun f hf => hG (ComposableArrows.mk₁ f) hf

/-- A symmetric monoidal derived category of representations inverts all quasi-isomorphisms of
tuples. -/
theorem invertsEdges_of_isDerivedRepresentationCategory {L : SSet.{u + 1}}
    {p : L ⟶ NFin.{u + 1}} {l : nerve (ComoduleTuple k H) ⟶ L} (hp : IsSymmetricMonoidal p)
    (hl : IsSymMonFunctor (proj k H) p l) (hd : IsDerivedRepresentationCategory k H p l) :
    LocalizationExistence.InvertsEdges (nerveEdges (comoduleTupleQuasiIsos k H)) l := by
  obtain ⟨l₀, hl₀, hloc⟩ := hd
  have : Quasicategory (underlying p : SSet.{u + 1}) := hloc.1
  have : InnerFibration (proj k H) := (isCoCartesianFibration_proj k H).1
  refine invertsEdges_of_underlying hp hl fun e he => ?_
  rw [show l.app (op ⦋1⦌) ((underlying (proj k H)).ι.app _ e) =
      (underlying p).ι.app _ (l₀.app _ e) from
    (congrArg (fun ψ : (underlying (proj k H) : SSet.{u + 1}) ⟶ L => ψ.app _ e) hl₀).symm]
  exact LocalizationExistence.isInvertibleEdge_app _
    ((isLocalizationAt_mem_of_isLocalization hloc).1 e he)

end ComoduleTuple

end DerivedGeometry
