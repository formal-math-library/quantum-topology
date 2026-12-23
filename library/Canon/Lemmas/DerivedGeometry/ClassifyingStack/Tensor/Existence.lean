import Canon.DerivedGeometry.Representation.DerivedCategory
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.ComplexBridge.Nerve
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Tensor.OperatorCategory
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Tensor.StableVertical
import Canon.Lemmas.InfinityCat.LocalizationBridge
import Canon.Lemmas.InfinityCat.RelativeLocalization.OperatorSegal

/-!
# The symmetric monoidal derived category of comodules exists

The vertical quasi-isomorphisms of tuples of complexes of comodules are detected position by
position, so the localization of the operator category at them is a symmetric monoidal
infinity-category whose fibre over the point is the localization of complexes at
quasi-isomorphisms.

## Main results

* `DerivedGeometry.ComoduleTuple.verticalQuasiIso_of_componentHom`;
* `DerivedGeometry.exists_isDerivedRepresentationCategory`.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat DerivedGeometry.Koszul

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [Bialgebra k H]

namespace ComoduleTuple

open RelativeLocalization Operators

/-- The values of a map followed by one given position by position. -/
theorem comp_vectorMap_toFun {W : ComoduleTuple k H} {c : FinPtd.{u}}
    {M N : Fin c.card → ComoduleComplex k H} (g : ∀ j, (M j).toDGModule ⟶ (N j).toDGModule)
    (F : W.toModuleTuple ⟶ (⟨c, M⟩ : ComoduleTuple k H).toModuleTuple) (j : Fin c.card)
    (x : ∀ a, (W.obj a).toDGModule.Homog) :
    ((F ≫ vectorMap g).maps j).toFun x = (g j).toLinearMap ((F.maps j).toFun x) :=
  ModuleTuple.comp_unaryHom_maps (X := (⟨c, M⟩ : ComoduleTuple k H).toModuleTuple)
    (Y := (⟨c, N⟩ : ComoduleTuple k H).toModuleTuple) _ _ _ _ _ F j x

/-- The values of the projection to a member. -/
theorem projHom_toFun {n : ℕ} (M : Fin n → ComoduleComplex k H) (i : Fin n) (j : Fin 1)
    (x : ∀ a, ((tup M).obj a).toDGModule.Homog) :
    ((projHom M i).1.maps j).toFun x = (x i).val :=
  rfl

/-- A morphism over the point between single complexes commuting with the projections gives the
component. -/
theorem quasiIsomorphisms_component {n : ℕ} {M N : Fin n → ComoduleComplex k H}
    (g : ∀ j, (M j).toDGModule ⟶ (N j).toDGModule) (i : Fin n) (f : tup M ⟶ tup N)
    (hf : f.1 = vectorMap g) (φ : single (M i) ⟶ single (N i))
    (hφ : φ.1.indexHom = 𝟙 (FinPtd.of.{u} 1)) (h : projHom M i ≫ φ = f ≫ projHom N i)
    (hq : ModuleTuple.IsQuasiIso ((forget k H).map φ)) :
    DGModule.quasiIsomorphisms (groundAlgebra k).obj (g i) := by
  obtain ⟨e, he⟩ := exists_eq_vectorMap (c := FinPtd.of.{u} 1) (M := fun _ => M i)
    (N := fun _ => N i) φ hφ
  change ModuleTuple.IsQuasiIso φ.1 at hq
  rw [he] at hq
  have hq' := (ModuleTuple.isQuasiIso_unaryHom_id_iff e).1 hq (0 : Fin 1)
  suffices g i = e (0 : Fin 1) by rw [this]; exact hq'
  refine DGModule.hom_ext fun v => ?_
  induction v using DGModule.induction_on with
  | h₀ => simp
  | hadd a b ha hb => rw [map_add, ha, hb, map_add]
  | hmem m v hv =>
    let x : ∀ b, ((tup M).obj b).toDGModule.Homog :=
      DGModule.slot (fun b => (M b).toDGModule.zeroHomog) i ⟨m, v, hv⟩
    have h' := congrArg (fun F : tup M ⟶ single (N i) => (F.1.maps (0 : Fin 1)).toFun x) h
    have hx : x i = ⟨m, v, hv⟩ := Function.update_self _ _ _
    have hL : ((projHom M i ≫ φ).1.maps (0 : Fin 1)).toFun x =
        (e (0 : Fin 1)).toLinearMap (x i).val := by
      change (((projHom M i).1 ≫ φ.1).maps (0 : Fin 1)).toFun x = _
      rw [he]
      exact (comp_vectorMap_toFun (W := tup M) (c := FinPtd.of.{u} 1) (M := fun _ => M i)
        (N := fun _ => N i) e (projHom M i).1 (0 : Fin 1) x).trans
        (congrArg (e (0 : Fin 1)).toLinearMap (projHom_toFun M i 0 x))
    have hR : ((f ≫ projHom N i).1.maps (0 : Fin 1)).toFun x = (g i).toLinearMap (x i).val := by
      refine (comp_toFun f (projHom N i) (0 : Fin 1) (fun a ha b hb hab => ?_) x).trans ?_
      · obtain ⟨-, l, l', hl, hl', hlt⟩ := hab
        have key : ∀ c, c ∈ fibre (f.1.indexHom ≫ FinPtd.rho.{u} n i :
            FinPtd.of.{u} n ⟶ FinPtd.of 1) (0 : Fin 1) → c = i := fun c hc => by
          rw [hf] at hc
          change c ∈ fibre (𝟙 (FinPtd.of.{u} n) ≫ FinPtd.rho.{u} n i) (0 : Fin 1) at hc
          rw [Category.id_comp, fibre_rho, Finset.mem_singleton] at hc
          exact hc
        rw [key a ha] at hl
        rw [key b hb] at hl'
        exact (ne_of_lt hlt) (Option.some_injective _ (hl'.symm.trans hl))
      · refine (projHom_toFun N i 0 _).trans ?_
        rw [hf]
        exact ModuleTuple.unaryHom_maps (X := (tup M).toModuleTuple) (Y := (tup N).toModuleTuple)
          (𝟙 _) (𝟙 _) (fun j => j) (fun j => ModuleTuple.fibre_id j)
          (fun j => ModuleTuple.toRestrictId (g j)) i x
    have h'' := (hR.symm.trans h'.symm).trans hL
    rwa [hx] at h''

variable (hP : IsOperatorCategory (toFinPtd k H))

/-- A vertical morphism whose components are quasi-isomorphisms is one. -/
theorem verticalQuasiIso_of_componentHom {n : ℕ}
    {a b : (toFinPtd k H).Fiber (FinPtd.of n)} (f : a ⟶ b)
    (hf : ∀ i, verticalQuasiIso k H (componentHom hP f i).1) :
    verticalQuasiIso k H f.1 := by
  obtain ⟨a, ha⟩ := a
  obtain ⟨b, hb⟩ := b
  obtain ⟨M, rfl⟩ := exists_eq_of_obj_eq (c := FinPtd.of.{u} n) ha
  obtain ⟨N, rfl⟩ := exists_eq_of_obj_eq (c := FinPtd.of.{u} n) hb
  have hlift : (toFinPtd k H).IsHomLift (𝟙 (FinPtd.of.{u + 1} n)) f.1 := f.2
  have hid : f.1.1.indexHom = 𝟙 (FinPtd.of.{u} n) :=
    @indexHom_eq_id _ _ _ _ _ (FinPtd.of.{u} n) M N f.1 hlift
  obtain ⟨g, hg⟩ := exists_eq_vectorMap (c := FinPtd.of.{u} n) (M := M) (N := N) f.1 hid
  refine ⟨hlift, ?_⟩
  change ModuleTuple.IsQuasiIso f.1.1
  rw [hg]
  refine (ModuleTuple.isQuasiIso_unaryHom_id_iff g).2 fun i => ?_
  let A : (toFinPtd k H).Fiber (FinPtd.of n) := ⟨tup M, ha⟩
  let B : (toFinPtd k H).Fiber (FinPtd.of n) := ⟨tup N, hb⟩
  have := isStronglyCocartesian_projHom M i
  have := isStronglyCocartesian_projHom N i
  have := isOperatorTuple_memberHom hP A i
  have := isOperatorTuple_memberHom hP B i
  let eA : (member hP A i).1 ≅ single (M i) :=
    Functor.IsStronglyCocartesian.codomainIsoOfBaseIso (p := toFinPtd k H)
      (g := Iso.refl (FinPtd.of.{u + 1} 1)) (Category.comp_id (FinPtd.rho.{u + 1} n i)).symm
      (memberHom hP A i) (projHom M i)
  let eB : (member hP B i).1 ≅ single (N i) :=
    Functor.IsStronglyCocartesian.codomainIsoOfBaseIso (p := toFinPtd k H)
      (g := Iso.refl (FinPtd.of.{u + 1} 1)) (Category.comp_id (FinPtd.rho.{u + 1} n i)).symm
      (memberHom hP B i) (projHom N i)
  have hA : memberHom hP A i ≫ eA.hom = projHom M i :=
    Functor.IsStronglyCocartesian.fac (toFinPtd k H) (FinPtd.rho.{u + 1} n i) (memberHom hP A i)
      (g := 𝟙 _) (Category.comp_id _).symm (projHom M i)
  have hB : memberHom hP B i ≫ eB.hom = projHom N i :=
    Functor.IsStronglyCocartesian.fac (toFinPtd k H) (FinPtd.rho.{u + 1} n i) (memberHom hP B i)
      (g := 𝟙 _) (Category.comp_id _).symm (projHom N i)
  have : (toFinPtd k H).IsHomLift (𝟙 (FinPtd.of.{u + 1} 1)) eA.hom :=
    Functor.IsStronglyCocartesian.map_isHomLift (toFinPtd k H) (FinPtd.rho.{u + 1} n i)
      (memberHom hP A i) (g := 𝟙 _) (Category.comp_id _).symm (projHom M i)
  have : (toFinPtd k H).IsHomLift (𝟙 (FinPtd.of.{u + 1} 1)) eB.hom :=
    Functor.IsStronglyCocartesian.map_isHomLift (toFinPtd k H) (FinPtd.rho.{u + 1} n i)
      (memberHom hP B i) (g := 𝟙 _) (Category.comp_id _).symm (projHom N i)
  have := (componentHom hP (a := A) (b := B) f i).2
  let φ : single (M i) ⟶ single (N i) :=
    eA.inv ≫ (componentHom hP (a := A) (b := B) f i).1 ≫ eB.hom
  have hφl : (toFinPtd k H).IsHomLift (𝟙 (FinPtd.of.{u + 1} 1)) φ := inferInstance
  have hφ : φ.1.indexHom = 𝟙 (FinPtd.of.{u} 1) :=
    @indexHom_eq_id _ _ _ _ _ (FinPtd.of.{u} 1) (fun _ => M i) (fun _ => N i) φ hφl
  have hcomm : projHom M i ≫ φ = f.1 ≫ projHom N i := by
    rw [← hA, ← hB]
    simp only [φ, Category.assoc, Iso.hom_inv_id_assoc]
    rw [← Category.assoc, memberHom_componentHom, Category.assoc]
  have hW := verticalQuasiIso_comp (verticalQuasiIso_of_isIso eA.inv (by
      rw [show (toFinPtd k H).obj (single (M i)) = FinPtd.of 1 from rfl]
      infer_instance))
    (verticalQuasiIso_comp (hf i) (verticalQuasiIso_of_isIso eB.hom (by
      rw [show (toFinPtd k H).obj (member hP B i).1 = FinPtd.of 1 from (member hP B i).2]
      infer_instance)))
  exact quasiIsomorphisms_component g i f.1 hg φ hφ hcomm hW.2

end ComoduleTuple

open ComoduleTuple RelativeLocalization in
variable (k H) in
/-- **The derived category of comodules with its tensor product exists**: a symmetric monoidal
infinity-category receiving a symmetric monoidal functor from the complexes of comodules that
is the derived category on the fibre over the point and the localization at the vertical
quasi-isomorphisms. -/
theorem exists_isDerivedRepresentationCategory :
    ∃ (L : SSet.{u + 1}) (p : L ⟶ NFin.{u + 1}) (l : nerve (ComoduleTuple k H) ⟶ L),
      Quasicategory L ∧ IsSymmetricMonoidal p ∧ IsSymMonFunctor (proj k H) p l ∧
        IsDerivedRepresentationCategory k H p l ∧
          IsLocalizationAt (nerveEdges (verticalQuasiIso k H)) l := by
  obtain ⟨L, l, p, hL, hp, hlp, hloc, hfib⟩ := exists_isSymmetricMonoidal_localization
    (isOperatorCategory_toFinPtd k H) (isStableVertical_verticalQuasiIso k H)
    (verticalQuasiIso_of_componentHom (isOperatorCategory_toFinPtd k H))
  obtain ⟨l₁, hl₁, hloc₁⟩ := hfib 1
  refine ⟨L, p, l, hL, hp, hlp, ⟨(underlyingIso k H).inv ≫ l₁, ?_, ?_⟩, hloc⟩
  · rw [Category.assoc, hl₁]
    rw [Iso.inv_comp_eq, ← Category.assoc]
    exact congrArg (· ≫ l)
      (Subcomplex.lift_ι _ (range_nerveMap_fiberInclusion_le k H)).symm
  · have := hp.isCoCartesianFibration.1
    have : Quasicategory (underlying (proj k H) : SSet.{u + 1}) :=
      quasicategory_of_iso (underlyingIso k H)
    refine isLocalization_of_isLocalizationAt_mem
      (isLocalizationAt_iso_comp (underlyingIso k H).symm (fun x => ?_) hloc₁)
    have hx : (underlyingIso k H).hom.app _ ((underlyingIso k H).inv.app _ x) = x :=
      congrArg (fun φ : (underlying (proj k H) : SSet.{u + 1}) ⟶ underlying (proj k H) =>
        φ.app _ x) (underlyingIso k H).inv_hom_id
    conv_rhs => rw [← hx]
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    let e : ComposableArrows (Point k H) 1 := (underlyingIso k H).inv.app _ x
    change (toFinPtd k H).IsHomLift (𝟙 ((toFinPtd k H).obj (e.obj 0).1)) e.hom.1
    rw [show (toFinPtd k H).obj (e.obj 0).1 = FinPtd.of 1 from (e.obj 0).2]
    exact e.hom.2

end DerivedGeometry
