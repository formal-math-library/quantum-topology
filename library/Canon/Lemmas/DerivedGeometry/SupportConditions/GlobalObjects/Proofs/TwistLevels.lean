import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.LevelValues
import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.Proofs.TwistTransport
import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.Proofs.TwistUnit

/-!
# The points and forms of the values of sheaves of systems

Let a homotopy lead from models of a diagram of rings to the algebras of a family, and a second
one, invertible, from the values of a family to the pushed modules of systems.  Along a functor
from an index with small homs the values then carry the points and forms of the systems, in the
homotopy category of the family over that index, the points forming squares along its arrows.

## Main results

* `DerivedGeometry.exists_points_forms_levels`: the points and the forms.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat
open Limits (pullback HasBinaryBiproducts)
open SSet.Truncated (HomotopyCategory)
open InfinityCat.SegalFibration (mapHo mapHo_comp)
open InfinityCat.DerivedRectification (nerveMapOfSmallHom)
open InfinityCat.FreeSections (fibreι isFibreModel_fibreι)

noncomputable section

namespace DerivedGeometry

/-- In a fibre model invertible lifts of an identity come from isomorphisms. -/
theorem exists_iso_of_isFibreModel {𝒮 𝒳 A : Type*} [Category 𝒮] [Category 𝒳] [Category A]
    {π : 𝒳 ⥤ 𝒮} {R : 𝒮} {ι : A ⥤ 𝒳} (hι : π.IsFibreModel R ι) {x y : A}
    (f : ι.obj x ≅ ι.obj y) (hf : π.IsHomLift (𝟙 R) f.hom) :
    ∃ i : x ≅ y, ι.map i.hom = f.hom := by
  have : π.IsHomLift (𝟙 R) f.inv := IsHomLift.lift_id_inv π R f
  obtain ⟨a, ha⟩ := hι.exists_map_eq f.hom inferInstance
  obtain ⟨b, hb⟩ := hι.exists_map_eq f.inv inferInstance
  exact ⟨⟨a, b, hι.map_injective (by rw [ι.map_comp, ha, hb, f.hom_inv_id, ι.map_id]),
    hι.map_injective (by rw [ι.map_comp, ha, hb, f.inv_hom_id, ι.map_id])⟩, ha⟩

/-- An identification followed by a lift of an identity is one. -/
theorem isHomLift_eqToIso_trans {𝒮 𝒳 C : Type*} [Category 𝒮] [Category 𝒳] [Category C]
    (π : 𝒳 ⥤ 𝒮) {A A' A'' : C ⥤ 𝒳} (h : A = A') (ν : A' ≅ A'') (c : C) {R : 𝒮}
    (hν : π.IsHomLift (𝟙 R) (ν.hom.app c)) :
    π.IsHomLift (𝟙 R) ((eqToIso h ≪≫ ν).hom.app c) := by
  subst h
  simpa using hν

/-- An identification, a lift of an identity and the inverse of one give one. -/
theorem isHomLift_trans_symm {𝒮 𝒳 : Type*} [Category 𝒮] [Category 𝒳] (π : 𝒳 ⥤ 𝒮) {R : 𝒮}
    {a b c d : 𝒳} (h : a = b) (f : b ≅ c) (g : d ≅ c) (hf : π.IsHomLift (𝟙 R) f.hom)
    (hg : π.IsHomLift (𝟙 R) g.hom) :
    π.IsHomLift (𝟙 R) (eqToIso h ≪≫ f ≪≫ g.symm).hom := by
  subst h
  have := IsHomLift.lift_id_inv π R g
  simpa using (inferInstance : π.IsHomLift (𝟙 R) (f.hom ≫ g.inv))

/-- Cancelling the inverse. -/
theorem trans_symm_hom_comp {𝒳 : Type*} [Category 𝒳] {a b c d : 𝒳} (h : a = b) (f : b ≅ c)
    (g : d ≅ c) : (eqToIso h ≪≫ f ≪≫ g.symm).hom ≫ g.hom = eqToHom h ≫ f.hom := by
  simp

/-- Conjugated arrows form squares with natural maps. -/
theorem square_of_congr {𝒳 : Type*} [Category 𝒳] {a b a' b' c d : 𝒳} {m : a ⟶ b} {h : a = a'}
    {n : a' ⟶ b'} {h' : b' = b} (hm : m = eqToHom h ≫ n ≫ eqToHom h') {p : b' ⟶ d}
    {p' : a' ⟶ c} {q : c ⟶ d} (hn : n ≫ p = p' ≫ q) :
    m ≫ eqToHom h'.symm ≫ p = (eqToHom h ≫ p') ≫ q := by
  subst hm h h'
  simpa using hn

/-- A lift of an identity followed by a lift lifts the same arrow. -/
theorem isHomLift_id_comp {𝒮 𝒳 : Type*} [Category 𝒮] [Category 𝒳] (π : 𝒳 ⥤ 𝒮) {R S : 𝒮}
    {θ : R ⟶ S} {x y z : 𝒳} (f : x ⟶ y) (f' : y ⟶ z) (hf : π.IsHomLift (𝟙 R) f)
    (hf' : π.IsHomLift θ f') : π.IsHomLift θ (f ≫ f') := by
  simpa using (inferInstance : π.IsHomLift (𝟙 R ≫ θ) (f ≫ f'))

/-- A conjugate moves along a natural map. -/
theorem map_conj_comp {A 𝒳 : Type*} [Category A] [Category 𝒳] (K : A ⥤ 𝒳) {a x : A} (i : a ≅ x)
    {y : 𝒳} {v : K.obj x ⟶ y} (f : x ⟶ x) {q : y ⟶ y} (hn : K.map f ≫ v = v ≫ q) :
    K.map (i.hom ≫ f ≫ i.inv) ≫ K.map i.hom ≫ v = (K.map i.hom ≫ v) ≫ q := by
  simp [hn]

/-- An identification at the end keeps invertibility. -/
theorem isIso_comp_eqToHom_app {𝒳 C : Type*} [Category 𝒳] [Category C] {A A' A'' : C ⥤ 𝒳}
    (η : A ⟶ A') (h : A' = A'') (c : C) (hη : IsIso (η.app c)) :
    IsIso ((η ≫ eqToHom h).app c) := by
  subst h
  simpa using hη

/-- An identification at the end keeps lifts. -/
theorem isHomLift_comp_eqToHom_app {𝒮 𝒳 C : Type*} [Category 𝒮] [Category 𝒳] [Category C]
    (π : 𝒳 ⥤ 𝒮) {A A' A'' : C ⥤ 𝒳} (η : A ⟶ A') (h : A' = A'') (c : C) {R : 𝒮}
    (hη : π.IsHomLift (𝟙 R) (η.app c)) : π.IsHomLift (𝟙 R) ((η ≫ eqToHom h).app c) := by
  subst h
  simpa using hη

variable {k : Type u} [Field k] [CharZero k] {J : Type (u + 1)} [SmallCategory J]
  {r : J ⥤ CommAlgCat.{u} k} {F : J ⥤ SemifreeAlgebraMaps k}
  (π : F ⋙ inducedFunctor _ ⟶ r ⋙ degreeZeroAlgebras k)
  {H : nerve J ⊗ Δ[1] ⟶ DGAlgebra k}
  (h₀ : ι₀ ≫ H = CoherentNerve.nerveToCoherent (F ⋙ algebraConstantForms k))
  {g₁ : nerve J ⟶ DGAlgebra k} (h₁ : ι₁ ≫ H = g₁)
  {G : nerve (IndexedModule r) ⊗ Δ[1] ⟶ moduleFamily k}
  (hG : G ≫ moduleFamilyProj k =
    lift (nerveMap (IndexedModule.proj r) ▷ Δ[1] ≫ H) (SSet.const (NFin.pt.{u + 1} 1)))
  (hG₀ : ι₀ ≫ G = DGModulePair.sectionMap (IndexedModule.toPair π))
  (hGc : ∀ x : (nerve (IndexedModule r)) _⦋0⦌, IsCoCartesianEdge (moduleFamilyProj k)
    (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ G)))
  {ι : Type (u + 1)} [SmallCategory ι] {V : ι ⥤ BaseChangeSystem r}
  {Φ : nerve J ⊗ (nerve ι ⊗ Δ[1]) ⟶ moduleFamily k}
  (hΦ : Φ ≫ moduleFamilyProj k = fst _ _ ≫ lift g₁ (SSet.const (NFin.pt.{u + 1} 1)))
  (hΦ₁ : nerve J ◁ ι₁ ≫ Φ = (nerveProdIso J ι).inv ≫
    nerveMap (BaseChangeSystem.familySection V) ≫ ι₁ ≫ G)
  (hΦi : ∀ (j : (nerve J) _⦋0⦌) (a : (nerve ι) _⦋0⦌), IsInvertibleEdge
    (Edge.mk' (SSet.yonedaEquiv (lift (SSet.const j) (lift (SSet.const a) (𝟙 Δ[1])) ≫ Φ))))
  {B : Type (u + 1)} [Category.{0} B] (e : B ⥤ J)

omit [CharZero k] in
/-- The unit modules along the index, over the cylinder, as functors. -/
theorem nerveHoFunctor_levelUnitSection :
    nerveHoFunctor (levelUnitSection (nerveMapOfSmallHom.{u + 1, u + 1} e ≫ g₁)) ⋙
        mapHo (toCylinderEnd (endBase_cylinderBase e h₁)) =
      e ⋙ CategoryTheory.Prod.sectL J (ULift.up 1) ⋙
        cylinderFunctor (unitSection_comp_moduleFamilyProj H) := by
  rw [nerveHoFunctor_comp,
    levelUnitSection_toCylinderEnd h₁ e (unitSection_comp_moduleFamilyProj H),
    ← comp_nerveHoFunctor_smallHom, Functor.assoc]

include π h₀ hG₀ hGc hΦ₁ hΦi in
/-- **The points and the forms of the values**, with squares along the arrows of the index, the
scalars being those of the pushed rings. -/
theorem exists_points_forms_levels
    (e₁ : CategoryTheory.Prod.sectL J (ULift.up 1) ⋙
        cylinderFunctor (unitSection_comp_moduleFamilyProj H) ≅
      IndexedModule.ringSection r ⋙ CategoryTheory.Prod.sectL _ (ULift.up 1) ⋙ cylinderFunctor hG)
    (he₁ : ∀ j, (indexFunctor (cylinderProj H)).IsHomLift (𝟙 (j, ULift.up 1)) (e₁.hom.app j))
    [∀ b, Preadditive ((truncation 2).obj (InfinityCat.fibre
      (levelProj (nerveMapOfSmallHom.{u + 1, u + 1} e ≫ g₁)) (nerveEquiv.symm b) :
        SSet.{u + 1})).HomotopyCategory]
    [∀ b, HasBinaryBiproducts ((truncation 2).obj (InfinityCat.fibre
      (levelProj (nerveMapOfSmallHom.{u + 1, u + 1} e ≫ g₁)) (nerveEquiv.symm b) :
        SSet.{u + 1})).HomotopyCategory] :
    let g := nerveMapOfSmallHom.{u + 1, u + 1} e ≫ g₁
    let O := fun b : B => HomotopyCategory.mk (V := (truncation 2).obj
      (InfinityCat.fibre (levelProj g) (nerveEquiv.symm b) : SSet.{u + 1})) (unitFibre g b)
    let M := fun (a : ι) (b : B) => (nerveHoFunctor (valuesFibre e hΦ b)).obj a
    let mA := fun a : ι => nerveHoFunctor (valuesOver e hΦ a)
    ∃ (σ : ∀ b, r.obj (e.obj b) →+* End (O b))
      (u : ∀ a b, (V.obj a).obj (e.obj b) →+ (O b ⟶ M a b))
      (φ : ∀ a b, ((V.obj a).obj (e.obj b) →ₗ[r.obj (e.obj b)] r.obj (e.obj b)) →
        (M a b ⟶ O b)),
      (∀ {b b' : B} (θ : b ⟶ b') c,
        (fibreι (levelProj g) b).map (σ b c) ≫ (nerveHoFunctor (levelUnitSection g)).map θ =
          (nerveHoFunctor (levelUnitSection g)).map θ ≫
            (fibreι (levelProj g) b').map (σ b' ((r.map (e.map θ)).hom c))) ∧
      (∀ a b c m, u a b (c • m) = σ b c ≫ u a b m) ∧
      (∀ {a a' : ι} (h : a ⟶ a') b m, u a b m ≫ (nerveHoFunctor (valuesFibre e hΦ b)).map h =
        u a' b (((V.map h).app (e.obj b)).hom m)) ∧
      (∀ a {b b' : B} (θ : b ⟶ b') m, (fibreι (levelProj g) b).map (u a b m) ≫ (mA a).map θ =
        (nerveHoFunctor (levelUnitSection g)).map θ ≫
          (fibreι (levelProj g) b').map (u a b' ((V.obj a).map (e.map θ) m))) ∧
      (∀ a b f m, u a b m ≫ φ a b f = σ b (f m)) ∧
      (∀ {a a' : ι} (h : a ⟶ a') (b : B) {n : ℕ}
        (f : Fin n → ((V.obj a).obj (e.obj b) →ₗ[r.obj (e.obj b)] r.obj (e.obj b)))
        (s : Fin n → (V.obj a').obj (e.obj b)),
        (∀ m, ((V.map h).app (e.obj b)).hom m = ∑ l, f l m • s l) →
          (nerveHoFunctor (valuesFibre e hΦ b)).map h = ∑ l, φ a b (f l) ≫ u a' b (s l)) ∧
      ∀ b c, (mapHo (toCylinderEnd (endBase_cylinderBase e h₁))).map
          ((fibreι (levelProj g) b).map (σ b c)) ≫
            eqToHom (Functor.congr_obj (nerveHoFunctor_levelUnitSection h₁ e) b) ≫
              e₁.hom.app (e.obj b) =
        eqToHom (Functor.congr_obj (nerveHoFunctor_levelUnitSection h₁ e) b) ≫
          e₁.hom.app (e.obj b) ≫
            (CategoryTheory.Prod.sectL _ (ULift.up 1) ⋙ cylinderFunctor hG).map
              ((IndexedModule.ofModuleAt (e.obj b)).map (SupportConditions.pointHom
                (M := ModuleCat.of (r.obj (e.obj b)) (r.obj (e.obj b))) c)) := by
  intro g O M mA
  let : Algebra ℚ k := DivisionRing.toRatAlgebra
  have := quasicategory_dgAlgebra k
  have := quasicategory_cylinderFamily H
  let hg := endBase_cylinderBase e h₁
  let χ := toCylinderEnd hg
  have := quasicategory_levelFamily hg
  have hcart := (isCoCartesianFibration_cylinderProj H).of_isPullback (isPullback_toCylinderEnd hg)
  have := hcart.1
  let Γ := CategoryTheory.Prod.sectL _ (ULift.up (1 : Fin 2)) ⋙ cylinderFunctor hG
  let K := fun b => fibreι (levelProj g) b ⋙ mapHo χ
  have hst := isStableCategory_moduleCategory (k := k)
  have hstZ := fun b => isStableCategory_moduleOne hst ((cylinderBase H).app (op ⦋0⦌)
    (nerveEquiv.symm ((e.obj b, ULift.up 1) : J × ULift.{u + 1} (Fin 2))))
  -- the fibres at the end
  have hiso := fun b => isIso_endFibre hg b
  have hR : ∀ b, mapHo (inv (endFibre hg b)) ⋙ mapHo (endFibre hg b) = 𝟭 _ := fun b => by
    rw [← mapHo_comp, IsIso.inv_hom_id]
    exact HomotopyCategory.functor_ext (fun _ => rfl) fun _ _ _ =>
      ((Category.id_comp _).trans (Category.comp_id _)).symm
  have hK : ∀ b, (indexFunctor (cylinderProj H)).IsFibreModel (e.obj b, ULift.up 1) (K b) :=
    fun b => isFibreModel_toCylinderEnd hg b
  -- the additive functors
  have hT : ∀ b, ∃ (T : ModuleCat.{u} (r.obj (e.obj b)) ⥤ ((truncation 2).obj
      (InfinityCat.fibre (levelProj g) (nerveEquiv.symm b) : SSet.{u + 1})).HomotopyCategory)
      (ν : T ⋙ K b ≅ IndexedModule.ofModuleAt (e.obj b) ⋙ Γ), T.Additive ∧
        ∀ N, (indexFunctor (cylinderProj H)).IsHomLift
          (𝟙 ((e.obj b, ULift.up 1) : J × ULift.{u + 1} (Fin 2))) (ν.hom.app N) := fun b => by
    have := (hstZ b).quasicategory
    let : Preadditive ((truncation 2).obj (InfinityCat.fibre (moduleOneProj k)
        ((cylinderBase H).app (op ⦋0⦌) (nerveEquiv.symm (e.obj b, ULift.up 1))) :
          SSet.{u + 1})).HomotopyCategory := hoPreadditive (hstZ b)
    have : HasBinaryBiproducts ((truncation 2).obj (InfinityCat.fibre (moduleOneProj k)
        ((cylinderBase H).app (op ⦋0⦌) (nerveEquiv.symm (e.obj b, ULift.up 1))) :
          SSet.{u + 1})).HomotopyCategory :=
      let : Preadditive (SSet.hoFunctor.obj (InfinityCat.fibre (moduleOneProj k)
        ((cylinderBase H).app (op ⦋0⦌) (nerveEquiv.symm (e.obj b, ULift.up 1))) :
          SSet.{u + 1})) := hoPreadditive (hstZ b)
      hasBinaryBiproducts_hoFunctor (hstZ b)
    obtain ⟨T, ν, hTa, hν⟩ := exists_pushed_additive π h₀ hG hG₀ hGc (e.obj b)
    have := hTa
    have := additive_mapHo_of_isIso (inv (endFibre hg b))
    have heq : (T ⋙ mapHo (inv (endFibre hg b))) ⋙ K b =
        T ⋙ cylinderFibre H (e.obj b, ULift.up 1) := by
      rw [Functor.assoc, show K b = mapHo (endFibre hg b) ⋙ _ from (mapHo_endFibre_comp hg b).symm,
        ← Functor.assoc (mapHo _), hR b, Functor.id_comp]
    refine ⟨T ⋙ mapHo (inv (endFibre hg b)), eqToIso heq ≪≫ ν, inferInstance, fun N => ?_⟩
    have := hν N
    exact isHomLift_eqToIso_trans _ heq ν N this
  choose T ν hTa hν using hT
  -- the unit
  let ε := fun b => eqToIso (Functor.congr_obj (nerveHoFunctor_levelUnitSection h₁ e) b) ≪≫
    e₁.app (e.obj b) ≪≫ ((ν b).app (ModuleCat.of (r.obj (e.obj b)) (r.obj (e.obj b)))).symm
  have hεl : ∀ b, (indexFunctor (cylinderProj H)).IsHomLift
      (𝟙 ((e.obj b, ULift.up 1) : J × ULift.{u + 1} (Fin 2))) (ε b).hom := fun b =>
    isHomLift_trans_symm _ _ _ _ (he₁ (e.obj b)) (hν b _)
  choose eO heO using fun b =>
    exists_iso_of_isFibreModel (hK b) (x := O b)
      (y := (T b).obj (ModuleCat.of (r.obj (e.obj b)) (r.obj (e.obj b)))) (ε b) (hεl b)
  -- the values
  let P := nerveHoFunctor (valuesPath h₁ hΦ)
  have hE : CategoryTheory.Prod.sectL (J × ι) (ULift.up 1) ⋙ P =
      BaseChangeSystem.familySection V ⋙ Γ := by
    rw [comp_nerveHoFunctor, nerveMap_sectL_one_valuesPath h₁ hΦ V hG hΦ₁, ← comp_nerveHoFunctor,
      Functor.assoc]
  let t : CategoryTheory.Prod.sectL (J × ι) (ULift.up 0) ⋙ P ⟶
      BaseChangeSystem.familySection V ⋙ Γ :=
    Functor.whiskerRight (cylinderTrans (J × ι)) P ≫ eqToHom hE
  have hA : ∀ a, mA a ⋙ mapHo χ = (Functor.prod' e ((Functor.const B).obj a) ⋙
      CategoryTheory.Prod.sectL (J × ι) (ULift.up 0)) ⋙ P := fun a => by
    rw [nerveHoFunctor_comp, levelValues_over_toCylinderEnd h₁ e hΦ, comp_nerveHoFunctor_smallHom]
  have hB : ∀ b, nerveHoFunctor (valuesFibre e hΦ b) ⋙ K b =
      (CategoryTheory.Prod.sectR (e.obj b) ι ⋙
        CategoryTheory.Prod.sectL (J × ι) (ULift.up 0)) ⋙ P := fun b => by
    rw [← Functor.assoc, nerveHoFunctor_comp, nerveHoFunctor_comp,
      valuesFibre_toCylinderEnd h₁ e hΦ, comp_nerveHoFunctor]
  have ht : ∀ x, IsIso (t.app x) := fun x =>
    isIso_comp_eqToHom_app (Functor.whiskerRight (cylinderTrans (J × ι)) P) hE x
      (isIso_map_valuesPath h₁ hΦ hΦi x)
  have htl : ∀ x : J × ι, (indexFunctor (cylinderProj H)).IsHomLift
      (𝟙 ((x.1, ULift.up 1) : J × ULift.{u + 1} (Fin 2))) (t.app x) := fun x =>
    isHomLift_comp_eqToHom_app _ (Functor.whiskerRight (cylinderTrans (J × ι)) P) hE x
      (isHomLift_map_valuesPath h₁ hΦ x)
  let qZ := fun a b => eqToIso (Functor.congr_obj (hA a) b) ≪≫
    (have := ht (e.obj b, a); asIso (t.app (e.obj b, a))) ≪≫
      ((ν b).app ((V.obj a).obj (e.obj b))).symm
  have hqZl : ∀ a b, (indexFunctor (cylinderProj H)).IsHomLift
      (𝟙 ((e.obj b, ULift.up 1) : J × ULift.{u + 1} (Fin 2))) (qZ a b).hom := fun a b =>
    isHomLift_trans_symm _ _ _ _ (htl (e.obj b, a)) (hν b _)
  choose q hq using fun a b =>
    exists_iso_of_isFibreModel (hK b) (x := M a b)
      (y := (T b).obj ((V.obj a).obj (e.obj b))) (qZ a b) (hqZl a b)
  have hq' : ∀ a b, (K b).map (q a b).hom ≫ (ν b).hom.app _ =
      eqToHom (Functor.congr_obj (hA a) b) ≫ t.app (e.obj b, a) := fun a b => by
    rw [hq a b]
    exact trans_symm_hom_comp _ _ _
  have he' : ∀ b, (K b).map (eO b).hom ≫ (ν b).hom.app _ =
      eqToHom (Functor.congr_obj (nerveHoFunctor_levelUnitSection h₁ e) b) ≫ e₁.hom.app (e.obj b) :=
    fun b => by
      rw [heO b]
      exact trans_symm_hom_comp _ _ _
  have he : ∀ {i j : B} (θ : i ⟶ j),
      (mapHo χ).map ((nerveHoFunctor (levelUnitSection g)).map θ) ≫ (K j).map (eO j).hom ≫
          (ν j).hom.app _ =
        (K i).map (eO i).hom ≫ (ν i).hom.app _ ≫ Γ.map (IndexedModule.ringMap (e.map θ)) :=
    fun {i j} θ => by
      refine (congrArg (_ ≫ ·) (he' j)).trans (Eq.trans ?_
        ((congrArg (· ≫ _) (he' i)).symm.trans (Category.assoc _ _ _)))
      exact square_of_congr (Functor.congr_hom (nerveHoFunctor_levelUnitSection h₁ e) θ)
        (e₁.hom.naturality (e.map θ))
  have hσ := fun {b b' : B} (θ : b ⟶ b') (c : r.obj (e.obj b)) =>
    SupportConditions.map_unitScalar_comp (κ := K) ν eO
      (oA := fun {i j : B} (θ : i ⟶ j) =>
        (mapHo χ).map ((nerveHoFunctor (levelUnitSection g)).map θ))
      he θ c
  obtain ⟨u, φ, hu₁, hu₂, hu₃, hu₄, hu₅⟩ := SupportConditions.exists_points_forms (κ := K) ν eO
    (oA := fun {i j : B} (θ : i ⟶ j) => (mapHo χ).map ((nerveHoFunctor (levelUnitSection g)).map θ))
    he
    V (M := M) (fun a {i j} θ => (mapHo χ).map ((mA a).map θ))
    (fun {a a'} h b => (nerveHoFunctor (valuesFibre e hΦ b)).map h) q
    (fun a {i j} θ => by
      refine (congrArg (_ ≫ ·) (hq' a j)).trans (Eq.trans ?_
        ((congrArg (· ≫ _) (hq' a i)).symm.trans (Category.assoc _ _ _)))
      refine square_of_congr (Functor.congr_hom (hA a) θ)
        ((t.naturality ((e.map θ, 𝟙 a) : ((e.obj i, a) : J × ι) ⟶ (e.obj j, a))).trans
          (congrArg (t.app (e.obj i, a) ≫ ·) (congrArg Γ.map ?_)))
      exact IndexedModule.hom_ext (Category.comp_id _) fun m =>
        congrArg (fun ψ : V.obj a ⟶ V.obj a => (ψ.app (e.obj j)).hom
          ((V.obj a).map (e.map θ) m)) (V.map_id a))
    (fun {a a'} h b => by
      refine (hK b).map_injective ((cancel_mono ((ν b).hom.app _)).1 ?_)
      rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc]
      refine (congrArg (_ ≫ ·) (hq' a' b)).trans (Eq.trans ?_
        (congrArg ((K b).map (q a b).hom ≫ ·) ((ν b).hom.naturality _)).symm)
      refine Eq.trans ?_ ((congrArg (· ≫ _) (hq' a b)).symm.trans (Category.assoc _ _ _))
      refine square_of_congr (Functor.congr_hom (hB b) h)
        ((t.naturality ((𝟙 (e.obj b), h) : ((e.obj b, a) : J × ι) ⟶ (e.obj b, a'))).trans
          (congrArg (t.app (e.obj b, a) ≫ ·) (congrArg Γ.map ?_)))
      exact IndexedModule.hom_ext (Category.id_comp _) fun m =>
        congrArg ((V.map h).app (e.obj b)).hom ((V.obj a).map_id (e.obj b) m))
  have hlift : ∀ {b b' : B} (θ : b ⟶ b') (φ' : nerve B ⟶ levelFamily g),
      φ' ≫ levelProj g = 𝟙 _ →
        (indexFunctor (levelProj g)).IsHomLift θ ((nerveHoFunctor φ').map θ) :=
    fun {b b'} θ φ' h => isHomLift_homMk _ _ _ (ConcreteCategory.congr_hom
      (NatTrans.congr_app h (op ⦋1⦌)) (nerve.edgeMk θ).edge)
  have hU : ∀ {b b' : B} (θ : b ⟶ b'), IsCoCartesianEdge (levelProj g)
      ((nerve.edgeMk θ).map (levelUnitSection g)).edge := fun {b b'} θ => by
    refine (familyOver.isCoCartesianEdge_iff (isCoCartesianFibration_moduleFamilyProj k)).2 ?_
    exact ((ConcreteCategory.congr_hom (NatTrans.congr_app (levelUnitSection_toTotal g) (op ⦋1⦌))
      (nerve.edgeMk θ).edge) ▸ isCoCartesianEdge_unitSection _ :)
  refine ⟨SupportConditions.unitScalar eO, u, φ, fun {b b'} θ c => ?_, hu₁, hu₂,
    fun a {b b'} θ m => ?_, hu₄, hu₅, fun b c => ?_⟩
  · refine (square_of_map_toCylinderEnd hg θ ((nerve.edgeMk θ).map (levelUnitSection g)) (hU θ)
      (ConcreteCategory.congr_hom (NatTrans.congr_app (levelUnitSection_proj g) (op ⦋1⦌))
        (nerve.edgeMk θ).edge) (z := O b') (w := O b') rfl _
      (isHomLift_id_comp _ _ _ ((isFibreModel_fibreι (levelProj g) b).isHomLift
        (SupportConditions.unitScalar eO b c)) (hlift θ _ (levelUnitSection_proj g)))
      (SupportConditions.unitScalar eO b' ((r.map (e.map θ)).hom c)) ?_).trans
        (congrArg (_ ≫ ·) (Category.id_comp _))
    refine (Functor.map_comp _ _ _).trans ((hσ θ c).trans ?_)
    exact ((congrArg (fun x => (mapHo χ).map
      ((nerveHoFunctor (levelUnitSection g)).map θ ≫ x)) (Category.id_comp _)).trans
        (Functor.map_comp _ _ _)).symm
  · refine (square_of_map_toCylinderEnd hg θ ((nerve.edgeMk θ).map (levelUnitSection g)) (hU θ)
      (ConcreteCategory.congr_hom (NatTrans.congr_app (levelUnitSection_proj g) (op ⦋1⦌))
        (nerve.edgeMk θ).edge) (z := O b') (w := M a b') rfl _
      (isHomLift_id_comp _ _ _ ((isFibreModel_fibreι (levelProj g) b).isHomLift (u a b m))
        (hlift θ _ (valuesOver_proj e hΦ a)))
      (u a b' ((V.obj a).map (e.map θ) m)) ?_).trans (congrArg (_ ≫ ·) (Category.id_comp _))
    refine (Functor.map_comp _ _ _).trans ((hu₃ a θ m).trans ?_)
    exact ((congrArg (fun x => (mapHo χ).map
      ((nerveHoFunctor (levelUnitSection g)).map θ ≫ x)) (Category.id_comp _)).trans
        (Functor.map_comp _ _ _)).symm
  · exact (congrArg (_ ≫ ·) (he' b).symm).trans ((map_conj_comp (K b) (eO b) _
      ((ν b).hom.naturality _)).trans ((congrArg (· ≫ _) (he' b)).trans (Category.assoc _ _ _)))

end DerivedGeometry
