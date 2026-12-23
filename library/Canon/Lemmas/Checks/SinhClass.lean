/-
Categorical groups are classified by their Sinh classes.
-/
import Canon.Lemmas.CategoricalGroup.MonoidalOfTensorator
import Canon.Lemmas.CategoricalGroup.ObstructionClass
import Canon.TensorCat.GrCategory

/-!
# The complete invariant of a categorical group

A categorical group `C` has the group `π₀` of the isomorphism classes of its objects, the abelian
group `π₁` of the automorphisms of its unit, on which `π₀` acts, and the Sinh class in
`H³(π₀, π₁)`. This file proves that these determine `C`: two categorical groups are equivalent
exactly when isomorphisms of the two groups, compatible with the actions, carry the one class to the
other.

The categorical groups with given groups, action and cocycle are all equivalent to the
Gr-category of these data.

* `Checks.SinhClass.exists_equivalence_iff`: the theorem.
-/

noncomputable section

universe u

namespace Checks.SinhClass

open CategoryTheory MonoidalCategory IsCategoricalGroup groupCohomology TensorCat

attribute [local instance] commGroupAutUnit groupSkeleton

section Model

variable {G : Type*} [Group G] {A : Type*} [CommGroup A] {ρ : G →* MulAut A}
  {ω : mulCocyclesOf₃ ρ} {D : Type*} [Category D] [MonoidalCategory D]

/-- The functor from a Gr-category that sends `g` to `y g` and the elements of `A` to the
automorphisms by which their images under `θ` act. -/
def modelFunctor (y : G → D) (θ : A →* Aut (𝟙_ D)) : GrCategory ρ ω ⥤ D where
  obj X := y X.as
  map {X _} a := (unitAct (θ (GrCategory.scalar a)) (y X.as)).hom ≫
    eqToHom (congrArg (fun X : GrCategory ρ ω => y X.as) a.2)
  map_id X := by
    change (unitAct (θ 1) (y X.as)).hom ≫ 𝟙 _ = 𝟙 _
    rw [map_one, unitAct_one, Category.comp_id]
  map_comp := by
    rintro X _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    change (unitAct (θ (a * b)) (y X.as)).hom ≫ 𝟙 _ =
      ((unitAct (θ a) (y X.as)).hom ≫ 𝟙 _) ≫ (unitAct (θ b) (y X.as)).hom ≫ 𝟙 _
    simp only [Category.comp_id]
    rw [map_mul, unitAct_comp]

/-- On the endomorphisms of an object the functor is the action of the images under `θ`. -/
theorem modelFunctor_map (y : G → D) (θ : A →* Aut (𝟙_ D)) {X : GrCategory ρ ω} (a : X ⟶ X) :
    (modelFunctor y θ).map a = (unitAct (θ (GrCategory.scalar a)) (y X.as)).hom :=
  Category.comp_id _

variable [IsCategoricalGroup D]

/-- The functor is monoidal when `θ` respects the actions and carries the cocycle `ω` to the
discrepancies of a family of isomorphisms between products. -/
theorem exists_monoidal_modelFunctor {y : G → D} (ψ : ∀ g h, y g ⊗ y h ≅ y (g * h))
    (θ : A →* Aut (𝟙_ D)) (hρ : ∀ g a, θ (ρ g a) = conj (y g) (θ a))
    (hω : ∀ g h k, θ (ω.1 g h k) = discrepancy ψ g h k) :
    Nonempty (modelFunctor (ρ := ρ) (ω := ω) y θ).Monoidal := by
  refine (exists_coreMonoidal (modelFunctor (ρ := ρ) (ω := ω) y θ) (fun X Y => ψ X.as Y.as)
    ?_ ?_ ?_).elim fun Φ _ => ⟨Φ.toMonoidal⟩
  · intro X Y a Z
    obtain rfl : X = Y := a.2
    rw [modelFunctor_map, modelFunctor_map]
    change (unitAct (θ (GrCategory.scalar a)) (y X.as)).hom ▷ y Z.as ≫ (ψ X.as Z.as).hom =
      (ψ X.as Z.as).hom ≫ (unitAct (θ (GrCategory.scalar a)) (y (X.as * Z.as))).hom
    rw [unitAct_tensor, unitAct_naturality]
  · intro X Y Z a
    obtain rfl : X = Y := a.2
    rw [modelFunctor_map, modelFunctor_map]
    change y Z.as ◁ (unitAct (θ (GrCategory.scalar a)) (y X.as)).hom ≫ (ψ Z.as X.as).hom =
      (ψ Z.as X.as).hom ≫ (unitAct (θ (ρ Z.as (GrCategory.scalar a))) (y (Z.as * X.as))).hom
    rw [whiskerLeft_unitAct_eq, hρ, unitAct_naturality]
  · intro X Y Z
    have h := discrepancy_spec ψ (rfl : X.as * Y.as = _) (rfl : Y.as * Z.as = _)
      (rfl : X.as * Y.as * Z.as = _) (mul_assoc X.as Y.as Z.as).symm
    simp only [compTo_rfl, ← hω] at h
    have e : compTo ψ (mul_assoc X.as Y.as Z.as).symm ≫
        eqToHom (congrArg y (mul_assoc X.as Y.as Z.as)) = (ψ X.as (Y.as * Z.as)).hom := by
      simp [compTo]
    refine Eq.trans ?_
      ((congrArg (· ≫ eqToHom (congrArg y (mul_assoc X.as Y.as Z.as))) h).symm.trans ?_)
    · simp only [Category.assoc]
      rfl
    · simp only [Category.assoc, e]
      rfl

/-- The functor is an equivalence when `θ` is bijective and the objects `y g` represent every class
just once. -/
theorem isEquivalence_modelFunctor {y : G → D} {θ : A →* Aut (𝟙_ D)} (hθ : Function.Bijective θ)
    (hy : Function.Bijective fun g => toSkeleton (y g)) :
    (modelFunctor (ρ := ρ) (ω := ω) y θ).IsEquivalence where
  faithful := ⟨fun {X Y a b} h => by
    obtain rfl : X = Y := a.2
    rw [modelFunctor_map, modelFunctor_map] at h
    exact GrCategory.hom_ext (hθ.1 (unitAct_inj h))⟩
  full := ⟨fun {X Y} (u : y X.as ⟶ y Y.as) => by
    have : IsIso u := IsGroupoid.all_isIso u
    have e : toSkeleton (y X.as) = toSkeleton (y Y.as) := _root_.Quotient.sound ⟨asIso u⟩
    obtain rfl : X = Y := hy.1 e
    obtain ⟨b, hb⟩ := (unitAct_bijective (y X.as)).2 (asIso u)
    obtain ⟨a, rfl⟩ := hθ.2 b
    exact ⟨⟨a, rfl⟩, (modelFunctor_map y θ _).trans (congrArg Iso.hom hb)⟩⟩
  essSurj := ⟨fun d => by
    obtain ⟨g, hg⟩ := hy.2 (toSkeleton d)
    exact ⟨GrCategory.of g, Quotient.exact (s := isIsomorphicSetoid D) hg⟩⟩

end Model

section Class

variable {G : Type u} [Group G] {M N : Rep.{u} (ULift.{u} ℤ) G}

/-- A homomorphism of coefficients commutes with the differential. -/
theorem d_comp {n : ℕ} (θ : M ⟶ N) (c : (Fin n → G) → M) :
    inhomogeneousCochains.d N n (fun v => θ.hom (c v)) =
      fun v => θ.hom (inhomogeneousCochains.d M n c v) := by
  have h := ConcreteCategory.congr_hom ((cochainsMap (MonoidHom.id G) θ).comm n (n + 1)) c
  rw [inhomogeneousCochains.d_def, inhomogeneousCochains.d_def] at h
  exact h

/-- A homomorphism of coefficients sends the class of a cocycle to that of its values. -/
theorem functor_map_π {n : ℕ} (θ : M ⟶ N) (c : (Fin n → G) → M)
    (hc : inhomogeneousCochains.d M n c = 0)
    (hc' : inhomogeneousCochains.d N n (fun v => θ.hom (c v)) = 0) :
    (groupCohomology.functor (ULift.{u} ℤ) G n).map θ (π M n (cocyclesMk c hc)) =
      π N n (cocyclesMk (fun v => θ.hom (c v)) hc') := by
  change (π M n ≫ groupCohomology.map (MonoidHom.id G) θ n) _ = _
  rw [π_map]
  change π N n (cocyclesMap (MonoidHom.id G) θ n _) = _
  congr 1
  apply (ModuleCat.mono_iff_injective (iCocycles N n)).1 inferInstance
  change (cocyclesMap (MonoidHom.id G) θ n ≫ iCocycles N n) _ = iCocycles N n _
  rw [HomologicalComplex.cyclesMap_i, iCocycles_mk]
  change (cochainsMap (MonoidHom.id G) θ).f n (iCocycles M n _) = _
  rw [iCocycles_mk]
  rfl

end Class

section Classification

variable {C D : Type u} [Category.{u} C] [MonoidalCategory C] [IsCategoricalGroup C]
  [Category.{u} D] [MonoidalCategory D] [IsCategoricalGroup D]

/-- The family of isomorphisms between chosen representatives of the classes `f g`. -/
def imageFamily (f : Skeleton C →* Skeleton D) (g h : Skeleton C) :
    Quotient.out (f g) ⊗ Quotient.out (f h) ≅ Quotient.out (f (g * h)) :=
  skeletonTensorIso (f g) (f h) ≪≫ eqToIso (congrArg Quotient.out (map_mul f g h).symm)

/-- Categorical groups with isomorphic invariants are equivalent. -/
theorem exists_equivalence (f : Skeleton C ≃* Skeleton D)
    (θ : unitAutModule C ≅ Rep.res f.toMonoidHom (unitAutModule D))
    (h : obstructionClass f.toMonoidHom =
      (groupCohomology.functor (ULift.{u} ℤ) (Skeleton C) 3).map θ.hom (sinhClass C)) :
    ∃ F : MonoidalFunctor C D, F.toFunctor.IsEquivalence := by
  let φ := skeletonTensorIso (C := C)
  let ψ := imageFamily f.toMonoidHom
  let t : Aut (𝟙_ C) →* Aut (𝟙_ D) := MonoidHom.mk' (fun a => (θ.hom.hom (Additive.ofMul a)).toMul)
    fun a b => congrArg Additive.toMul (map_add θ.hom.hom (Additive.ofMul a) (Additive.ofMul b))
  have hφ : ∀ g : Skeleton C, toSkeleton (Quotient.out g) = g := fun g => Quotient.out_eq g
  have hψ : ∀ g, toSkeleton (Quotient.out (f g)) = f.toMonoidHom g := fun g => Quotient.out_eq _
  have hd : inhomogeneousCochains.d (Rep.res f.toMonoidHom (unitAutModule D)) 3
      (fun v => θ.hom.hom (discrepancyCochain φ v)) = 0 := by
    rw [d_comp, d_discrepancyCochain (fun g => Quotient.out_eq g) φ]
    exact funext fun v => map_zero θ.hom.hom
  have hs := functor_map_π θ.hom (discrepancyCochain φ)
    (d_discrepancyCochain (fun g => Quotient.out_eq g) φ) hd
  rw [obstructionClass_eq f.toMonoidHom ψ hψ] at h
  replace h := h.trans hs
  rw [π_cocyclesMk_eq] at h
  obtain ⟨b, hb⟩ := h
  let β : Skeleton C × Skeleton C → Aut (𝟙_ D) := fun p => Additive.toMul (b ![p.1, p.2])
  have hβ : ∀ g h k, discrepancy (change ψ fun p => (β p)⁻¹) g h k = t (discrepancy φ g h k) := by
    intro g h k
    have hb' : (fun p : Fin 2 → Skeleton C => Additive.ofMul (β (p 0, p 1))) = b :=
      funext fun p => congrArg b (funext fun i => by fin_cases i <;> rfl)
    have e := (res_d_two f.toMonoidHom β hψ ![g, h, k]).symm.trans
      ((congrArg (fun c => inhomogeneousCochains.d _ 2 c ![g, h, k]) hb').trans
        (congrFun hb ![g, h, k]))
    have e' : conj (Quotient.out (f.toMonoidHom g)) (β (h, k)) / β (g * h, k) * β (g, h * k) /
      β (g, h) = discrepancy ψ g h k / t (discrepancy φ g h k) := congrArg Additive.toMul e
    have e'' : ∀ a₁ a₂ a₃ a₄ : Aut (𝟙_ D), a₁⁻¹ / a₂⁻¹ * a₃⁻¹ / a₄⁻¹ = (a₁ / a₂ * a₃ / a₄)⁻¹ :=
      fun a₁ a₂ a₃ a₄ => by simp only [div_eq_mul_inv, mul_inv]
    rw [discrepancy_change, map_inv, e'', e', inv_div, mul_div_cancel]
  have hρ : ∀ (g : Skeleton C) (a : Aut (𝟙_ C)),
      t (conj (Quotient.out g) a) = conj (Quotient.out (f.toMonoidHom g)) (t a) := fun g a => by
    have h₁ : conj (Quotient.out g) = conjHom g :=
      (conjHom_toSkeleton (Quotient.out g)).symm.trans (congrArg conjHom (hφ g))
    have h₂ : conj (Quotient.out (f.toMonoidHom g)) = conjHom (f.toMonoidHom g) :=
      (conjHom_toSkeleton _).symm.trans (congrArg conjHom (hψ g))
    refine (congrArg (fun c : MulAut _ => t (c a)) h₁).trans (Eq.trans ?_
      (congrArg (fun c : MulAut _ => c (t a)) h₂).symm)
    exact congrArg Additive.toMul (Rep.hom_comm_apply θ.hom g (Additive.ofMul a))
  have ht : Function.Bijective t := Function.bijective_iff_has_inverse.2
    ⟨fun b => (θ.inv.hom (Additive.ofMul b)).toMul,
      fun a => congrArg (fun u => Additive.toMul (u.hom (Additive.ofMul a))) θ.hom_inv_id,
      fun b => congrArg (fun u => Additive.toMul (u.hom (Additive.ofMul b))) θ.inv_hom_id⟩
  let ω : mulCocyclesOf₃ (actionHom φ) := ⟨discrepancy φ, discrepancy_cocycle φ⟩
  obtain ⟨hC⟩ := exists_monoidal_modelFunctor (ω := ω) φ (MonoidHom.id _) (fun _ _ => rfl)
    fun _ _ _ => rfl
  obtain ⟨hD⟩ := exists_monoidal_modelFunctor (ω := ω) (change ψ fun p => (β p)⁻¹) t
    hρ fun g h k => (hβ g h k).symm
  let E := modelFunctor (ρ := actionHom φ) (ω := ω) (fun g => Quotient.out g)
    (MonoidHom.id (Aut (𝟙_ C)))
  have : E.IsEquivalence := isEquivalence_modelFunctor Function.bijective_id
    ((congrArg Function.Bijective (funext hφ)).mpr Function.bijective_id)
  let e := E.asEquivalence
  let _ : e.functor.Monoidal := hC
  let _ := e.inverseMonoidal
  let F := modelFunctor (ρ := actionHom φ) (ω := ω) (fun g => Quotient.out (f g)) t
  let _ : F.Monoidal := hD
  have : F.IsEquivalence := isEquivalence_modelFunctor ht
    ((congrArg Function.Bijective (funext hψ)).mpr f.bijective)
  exact ⟨⟨e.inverse ⋙ F, inferInstance⟩, inferInstanceAs (e.inverse ⋙ F).IsEquivalence⟩

section Functor

variable (F : C ⥤ D) [F.Monoidal]

open Functor.Monoidal

/-- The homomorphism of the automorphisms of the units given by a monoidal functor. -/
def unitHom : Aut (𝟙_ C) →* Aut (𝟙_ D) :=
  ((εIso F).symm.conjAut.toMonoidHom).comp (F.mapAut (𝟙_ C))

omit [IsCategoricalGroup C] [IsCategoricalGroup D] in
/-- Its value at `a` is the image of `a` between the unit constraints. -/
theorem unitHom_hom (a : Aut (𝟙_ C)) :
    (unitHom F a).hom = Functor.LaxMonoidal.ε F ≫ F.map a.hom ≫ Functor.OplaxMonoidal.η F :=
  (εIso F).symm.conjAut_hom (F.mapAut _ a)

omit [IsCategoricalGroup C] [IsCategoricalGroup D] in
/-- A monoidal functor respects the action of the automorphisms of the unit from the left. -/
theorem map_unitAct (a : Aut (𝟙_ C)) (X : C) :
    F.map (unitAct a X).hom = (unitAct (unitHom F a) (F.obj X)).hom := by
  rw [unitAct_hom, unitAct_hom, unitHom_hom, F.map_comp, F.map_comp, map_leftUnitor,
    map_leftUnitor_inv, map_whiskerRight]
  simp only [Category.assoc, μ_δ_assoc, comp_whiskerRight]

omit [IsCategoricalGroup C] [IsCategoricalGroup D] in
/-- A monoidal functor respects the action of the automorphisms of the unit from the right. -/
theorem map_unitActRight (a : Aut (𝟙_ C)) (X : C) :
    F.map (unitActRight X a).hom = (unitActRight (F.obj X) (unitHom F a)).hom := by
  rw [unitActRight_hom, unitActRight_hom, unitHom_hom, F.map_comp, F.map_comp, map_rightUnitor,
    map_rightUnitor_inv, map_whiskerLeft]
  simp only [Category.assoc, μ_δ_assoc, MonoidalCategory.whiskerLeft_comp]

/-- A monoidal functor turns conjugation by `X` into conjugation by its image. -/
theorem unitHom_conj (X : C) (a : Aut (𝟙_ C)) :
    unitHom F (conj X a) = conj (F.obj X) (unitHom F a) :=
  (conj_eq_iff.2 (Iso.ext (by rw [← map_unitAct, ← map_unitActRight, unitAct_conj]))).symm

/-- The homomorphism of the groups of classes given by a monoidal functor. -/
def classHom : Skeleton C →* Skeleton D where
  toFun := F.mapSkeleton.obj
  map_one' := (F.mapSkeleton_obj_toSkeleton (𝟙_ C)).trans (_root_.Quotient.sound ⟨(εIso F).symm⟩)
  map_mul' x y := _root_.Quotient.inductionOn₂ x y fun X Y => by
    change F.mapSkeleton.obj (toSkeleton X * toSkeleton Y) =
      F.mapSkeleton.obj (toSkeleton X) * F.mapSkeleton.obj (toSkeleton Y)
    rw [← Skeleton.toSkeleton_tensorObj, F.mapSkeleton_obj_toSkeleton,
      F.mapSkeleton_obj_toSkeleton, F.mapSkeleton_obj_toSkeleton, ← Skeleton.toSkeleton_tensorObj]
    exact _root_.Quotient.sound ⟨(μIso F X Y).symm⟩

variable {G : Type*} [Monoid G] {x : G → C} (φ : ∀ g h, x g ⊗ x h ≅ x (g * h))

/-- The image of a family of isomorphisms between products. -/
def mapFamily (g h : G) : F.obj (x g) ⊗ F.obj (x h) ≅ F.obj (x (g * h)) :=
  μIso F (x g) (x h) ≪≫ F.mapIso (φ g h)

omit [IsCategoricalGroup C] [IsCategoricalGroup D] in
/-- The image of a family with its targets named by equal elements. -/
theorem compTo_mapFamily {g h m : G} (p : g * h = m) :
    compTo (x := fun g => F.obj (x g)) (mapFamily F φ) p =
      Functor.LaxMonoidal.μ F (x g) (x h) ≫ F.map (compTo φ p) := by
  subst p
  simp [compTo, mapFamily]

/-- A monoidal functor carries discrepancies to discrepancies. -/
theorem discrepancy_mapFamily (g h k : G) :
    discrepancy (x := fun g => F.obj (x g)) (mapFamily F φ) g h k =
      unitHom F (discrepancy φ g h k) := by
  refine discrepancy_eq (x := fun g => F.obj (x g)) (mapFamily F φ) (rfl : g * h = _)
    (rfl : h * k = _) (rfl : g * h * k = _) (mul_assoc g h k).symm ?_
  have e := congrArg F.map (discrepancy_spec φ (rfl : g * h = _) (rfl : h * k = _)
    (rfl : g * h * k = _) (mul_assoc g h k).symm)
  simp only [Functor.map_comp, map_unitAct] at e
  simp only [compTo_mapFamily, MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  rw [Functor.LaxMonoidal.μ_natural_right_assoc, Functor.LaxMonoidal.μ_natural_left_assoc, ← e]
  exact (Functor.LaxMonoidal.associativity_assoc F _ _ _ _).symm

omit [IsCategoricalGroup C] [IsCategoricalGroup D] in
/-- An equivalence is bijective on the automorphisms of the units. -/
theorem bijective_unitHom [F.Full] [F.Faithful] : Function.Bijective (unitHom F) :=
  (εIso F).symm.conjAut.bijective.comp
    ⟨fun _ _ h => Iso.ext (F.map_injective (congrArg Iso.hom h)),
      fun b => ⟨F.preimageIso b, Iso.ext (F.map_preimage b.hom)⟩⟩

/-- A monoidal functor as a homomorphism of the coefficients. -/
def unitMap (f : Skeleton C →* Skeleton D)
    (hf : ∀ X, f (toSkeleton X) = toSkeleton (F.obj X)) :
    unitAutModule C ⟶ Rep.res f (unitAutModule D) :=
  Rep.ofHom
    { toFun a := Additive.ofMul (unitHom F a.toMul)
      map_add' a b := congrArg Additive.ofMul (map_mul (unitHom F) a.toMul b.toMul)
      map_smul' r a := congrArg Additive.ofMul (map_zpow (unitHom F) a.toMul r.down)
      isIntertwining' g := by
        obtain ⟨X, rfl⟩ : ∃ X, toSkeleton X = g := _root_.Quotient.exists_rep g
        refine LinearMap.ext fun a => congrArg Additive.ofMul ?_
        change unitHom F (conj X a.toMul) = conjHom (f (toSkeleton X)) (unitHom F a.toMul)
        rw [hf, conjHom_toSkeleton, unitHom_conj] }

end Functor

/-- Equivalent categorical groups have isomorphic invariants. -/
theorem exists_of_equivalence (F : C ⥤ D) [F.Monoidal] [F.IsEquivalence] :
    ∃ (f : Skeleton C ≃* Skeleton D)
      (θ : unitAutModule C ≅ Rep.res f.toMonoidHom (unitAutModule D)),
      obstructionClass f.toMonoidHom =
        (groupCohomology.functor (ULift.{u} ℤ) (Skeleton C) 3).map θ.hom (sinhClass C) := by
  let f : Skeleton C ≃* Skeleton D :=
    MulEquiv.ofBijective (classHom F) ⟨F.mapSkeleton_injective, F.mapSkeleton_surjective⟩
  have hf : ∀ X, f.toMonoidHom (toSkeleton X) = toSkeleton (F.obj X) :=
    F.mapSkeleton_obj_toSkeleton
  let t := unitMap F f.toMonoidHom hf
  have ht : IsIso t := (Rep.mkIso (Representation.IntertwiningMap.ofBijective t.hom
    (bijective_unitHom F))).isIso_hom
  have hφ : ∀ g : Skeleton C, toSkeleton (Quotient.out g) = g := fun g => Quotient.out_eq g
  have hy : ∀ g : Skeleton C, toSkeleton (F.obj (Quotient.out g)) = f.toMonoidHom g := fun g =>
    (hf _).symm.trans (congrArg f (hφ g))
  let φ := skeletonTensorIso (C := C)
  have e : (fun v => t.hom (discrepancyCochain φ v)) = familyCochain (c := f.toMonoidHom)
      (x := fun g : Skeleton C => F.obj (Quotient.out g)) (mapFamily F φ) :=
    funext fun v => congrArg Additive.ofMul (discrepancy_mapFamily F φ (v 0) (v 1) (v 2)).symm
  have hd := d_familyCochain f.toMonoidHom (mapFamily F φ) hy
  refine ⟨f, asIso t, (obstructionClass_eq f.toMonoidHom (mapFamily F φ) hy).trans ?_⟩
  refine Eq.trans ?_ (functor_map_π t (discrepancyCochain φ) (d_discrepancyCochain hφ φ)
    (e ▸ hd)).symm
  congr 2
  exact e.symm

/-- **The complete invariant of a categorical group** is the group of its classes, the group of the
automorphisms of its unit with the action of the classes, and the Sinh class: two categorical groups
`C` and `D` are monoidally equivalent if and only if there are an isomorphism `f` of the groups of
classes and an isomorphism `θ` of the automorphisms of the units over it such that the pullback
`f^*` of the class of `D` is the image `θ_*` of the class of `C`. -/
theorem exists_equivalence_iff :
    (∃ F : MonoidalFunctor C D, F.toFunctor.IsEquivalence) ↔
      ∃ (f : Skeleton C ≃* Skeleton D)
        (θ : unitAutModule C ≅ Rep.res f.toMonoidHom (unitAutModule D)),
        obstructionClass f.toMonoidHom =
          (groupCohomology.functor (ULift.{u} ℤ) (Skeleton C) 3).map θ.hom (sinhClass C) :=
  ⟨fun ⟨F, _⟩ => exists_of_equivalence F.toFunctor, fun ⟨f, θ, h⟩ => exists_equivalence f θ h⟩

end Classification

end Checks.SinhClass
