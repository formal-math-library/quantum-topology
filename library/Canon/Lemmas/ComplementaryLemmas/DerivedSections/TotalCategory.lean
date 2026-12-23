import Canon.CategoryTheory.Enriched.DifferentialGraded
import Canon.CategoryTheory.Linear.DGSymmetricMonoidal

/-!
# The total linear category of a differential graded category

A differential graded category with complexes of morphisms `Hom (X, Y)` has an underlying linear
category whose morphisms are the elements of the direct sums `⨁ₙ Hom (X, Y)ₙ`. It is graded and
carries a differential, so it is a `ChainDGCategory`.

## Main definitions

* `ComplementaryLemmas.TotalDG`: the objects of the total category.
* `ComplementaryLemmas.TotalDG.lof`: a morphism of one degree as a morphism of the total category.
-/

universe w v u u' u''

open CategoryTheory

namespace ComplementaryLemmas

/-- The objects of a category enriched in chain complexes, to carry its total linear category. -/
@[ext]
structure TotalDG (k : Type w) (C : Type u) where
  /-- The object of `C`. -/
  of : C

namespace TotalDG

variable {k : Type w} [CommRing k] {C : Type u} [EnrichedDGCategory.{v} k C]

/-- The morphisms of all degrees from `X` to `Y`, the direct sum of the terms of the complex of
morphisms. -/
abbrev Mor (k : Type w) [CommRing k] {C : Type u} [EnrichedDGCategory.{v} k C] (X Y : C) : Type v :=
  DirectSum ℤ fun n => ((EnrichedDGCategory.hom (k := k) X Y).X n : Type v)

/-- A morphism of degree `n` as a morphism of all degrees. -/
noncomputable abbrev lof (k : Type w) [CommRing k] {C : Type u} [EnrichedDGCategory.{v} k C]
    (X Y : C) (n : ℤ) : (EnrichedDGCategory.hom (k := k) X Y).X n →ₗ[k] Mor k X Y :=
  DirectSum.lof k ℤ (fun n => ((EnrichedDGCategory.hom (k := k) X Y).X n : Type v)) n

/-- Composition of morphisms of all degrees, in the order of the diagram. -/
noncomputable def comp (X Y Z : C) : Mor k X Y →ₗ[k] Mor k Y Z →ₗ[k] Mor k X Z :=
  DirectSum.toModule k ℤ _ fun q => LinearMap.flip (DirectSum.toModule k ℤ _ fun p =>
    (EnrichedDGCategory.comp (k := k) (X := X) (Y := Y) (Z := Z) p q (p + q) rfl).compr₂
      (lof k X Z (p + q)))

/-- The differential on morphisms of all degrees. -/
noncomputable def dif (X Y : C) : Mor k X Y →ₗ[k] Mor k X Y :=
  DirectSum.toModule k ℤ _ fun n =>
    lof k X Y (n - 1) ∘ₗ ((EnrichedDGCategory.hom (k := k) X Y).d n (n - 1)).hom

/-- Composition on morphisms of one degree. -/
theorem comp_lof {X Y Z : C} {p q n : ℤ} (h : p + q = n)
    (f : (EnrichedDGCategory.hom (k := k) X Y).X q)
    (g : (EnrichedDGCategory.hom (k := k) Y Z).X p) :
    comp X Y Z (lof k X Y q f) (lof k Y Z p g) =
      lof k X Z n (EnrichedDGCategory.comp p q n h g f) := by
  subst h
  rw [comp, DirectSum.toModule_lof, LinearMap.flip_apply, DirectSum.toModule_lof]
  rfl

/-- The differential on morphisms of one degree. -/
theorem dif_lof {X Y : C} {n m : ℤ} (h : m + 1 = n)
    (f : (EnrichedDGCategory.hom (k := k) X Y).X n) :
    dif X Y (lof k X Y n f) =
      lof k X Y m (((EnrichedDGCategory.hom (k := k) X Y).d n m).hom f) := by
  obtain rfl : m = n - 1 := by omega
  rw [dif, DirectSum.toModule_lof]
  rfl

noncomputable instance : Category.{v} (TotalDG k C) where
  Hom X Y := Mor k X.of Y.of
  id X := lof k X.of X.of 0 (EnrichedDGCategory.id (k := k) X.of)
  comp f g := comp _ _ _ f g
  id_comp {X Y} f := by
    have h : comp X.of X.of Y.of (lof k X.of X.of 0 (EnrichedDGCategory.id (k := k) X.of)) =
        LinearMap.id :=
      DirectSum.linearMap_ext _ fun p => LinearMap.ext fun g => by
        rw [LinearMap.comp_apply, comp_lof (add_zero p), EnrichedDGCategory.comp_id]
        rfl
    exact LinearMap.congr_fun h f
  comp_id {X Y} f := by
    have h : (comp X.of Y.of Y.of).flip (lof k Y.of Y.of 0 (EnrichedDGCategory.id (k := k) Y.of)) =
        LinearMap.id :=
      DirectSum.linearMap_ext _ fun p => LinearMap.ext fun g => by
        rw [LinearMap.comp_apply, LinearMap.flip_apply, comp_lof (zero_add p),
          EnrichedDGCategory.id_comp]
        rfl
    exact LinearMap.congr_fun h f
  assoc {W X Y Z} f g h := by
    induction f using DirectSum.induction_on with
    | zero => simp only [map_zero, LinearMap.zero_apply]
    | add f f' hf hf' => simp only [map_add, LinearMap.add_apply, hf, hf']
    | of r f =>
      induction g using DirectSum.induction_on with
      | zero => simp only [map_zero, LinearMap.zero_apply]
      | add g g' hg hg' => simp only [map_add, LinearMap.add_apply, hg, hg']
      | of q g =>
        induction h using DirectSum.induction_on with
        | zero => simp only [map_zero]
        | add h h' hh hh' => simp only [map_add, hh, hh']
        | of p h =>
          simp only [← DirectSum.lof_eq_of k]
          rw [comp_lof (n := q + r) rfl, comp_lof (n := p + (q + r)) rfl, comp_lof (n := p + q) rfl,
            comp_lof (n := p + (q + r)) (by omega)]
          exact congrArg _ (EnrichedDGCategory.assoc p q r _ _ _ _ _ _ _ h g f).symm

/-- The composition of the total category is `comp`. -/
theorem comp_def {X Y Z : TotalDG k C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    f ≫ g = comp X.of Y.of Z.of f g :=
  rfl

/-- The identities of the total category are those of `C`. -/
theorem id_def (X : TotalDG k C) :
    𝟙 X = lof k X.of X.of 0 (EnrichedDGCategory.id (k := k) X.of) :=
  rfl

noncomputable instance : Preadditive (TotalDG k C) where
  homGroup X Y := inferInstanceAs (AddCommGroup (Mor k X.of Y.of))
  add_comp X Y Z := (comp X.of Y.of Z.of).map_add₂
  comp_add X Y Z f := map_add (comp X.of Y.of Z.of f)

noncomputable instance : Linear k (TotalDG k C) where
  homModule X Y := inferInstanceAs (Module k (Mor k X.of Y.of))
  smul_comp X Y Z := (comp X.of Y.of Z.of).map_smul₂
  comp_smul X Y Z f := map_smul (comp X.of Y.of Z.of f)

/-- The morphisms of degree `n` of the total category. -/
noncomputable def homDeg (X Y : C) (n : ℤ) : Submodule k (Mor k X Y) :=
  LinearMap.range (lof k X Y n)

/-- A morphism of degree `n` of `C` has degree `n` in the total category. -/
theorem lof_mem (X Y : C) {n : ℤ} (f : (EnrichedDGCategory.hom (k := k) X Y).X n) :
    lof k X Y n f ∈ homDeg X Y n :=
  ⟨f, rfl⟩

/-- The morphisms of degree `n` of `C`, mapped onto those of the total category. -/
noncomputable def toHomDeg (X Y : C) (n : ℤ) :
    (EnrichedDGCategory.hom (k := k) X Y).X n →ₗ[k] homDeg (k := k) X Y n :=
  (lof k X Y n).codRestrict (homDeg X Y n) (lof_mem X Y)

/-- A morphism of the total category is the sum of its homogeneous components. -/
@[instance_reducible]
noncomputable def decomposition (X Y : C) : DirectSum.Decomposition (homDeg (k := k) X Y) :=
  DirectSum.Decomposition.ofLinearMap _
    (DirectSum.toModule k ℤ _ fun n =>
      DirectSum.lof k ℤ (fun n => homDeg (k := k) X Y n) n ∘ₗ toHomDeg X Y n)
    (DirectSum.linearMap_ext _ fun n => LinearMap.ext fun f => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, DirectSum.toModule_lof, LinearMap.comp_apply,
        DirectSum.coeLinearMap_lof]
      rfl)
    (DirectSum.linearMap_ext _ fun n => LinearMap.ext fun ⟨f, z, hz⟩ => by
      subst hz
      rw [LinearMap.comp_apply, LinearMap.comp_apply, DirectSum.coeLinearMap_lof,
        DirectSum.toModule_lof]
      rfl)

noncomputable instance : ChainDGCategory k (TotalDG k C) where
  homDeg X Y := homDeg X.of Y.of
  decomposition X Y := decomposition X.of Y.of
  d X Y := dif X.of Y.of
  d_mem := by
    rintro X Y n _ ⟨f, rfl⟩
    rw [dif_lof (sub_add_cancel n 1)]
    exact lof_mem _ _ _
  d_d {X Y} f := by
    have h : dif X.of Y.of ∘ₗ dif X.of Y.of = (0 : Mor k X.of Y.of →ₗ[k] Mor k X.of Y.of) :=
      DirectSum.linearMap_ext _ fun n => LinearMap.ext fun f => by
        rw [LinearMap.comp_apply, LinearMap.comp_apply, dif_lof (sub_add_cancel n 1),
          dif_lof (sub_add_cancel (n - 1) 1)]
        exact (congrArg (lof k X.of Y.of _) (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
          ((EnrichedDGCategory.hom (k := k) X.of Y.of).d_comp_d n (n - 1) (n - 1 - 1))) f)).trans
            (map_zero _)
    exact LinearMap.congr_fun h f
  id_mem X := lof_mem _ _ _
  comp_mem := by
    rintro X Y Z p q _ _ ⟨f, rfl⟩ ⟨g, rfl⟩
    rw [comp_def, comp_lof (add_comm q p)]
    exact lof_mem _ _ _
  d_comp := by
    rintro X Y Z q f _ ⟨g, rfl⟩
    induction f using DirectSum.induction_on with
    | zero => simp only [comp_def, map_zero, LinearMap.zero_apply, smul_zero, add_zero]
    | add f f' hf hf' =>
      simp only [comp_def] at hf hf' ⊢
      simp only [map_add, LinearMap.add_apply, smul_add, hf, hf']
      abel
    | of p f =>
      simp only [← DirectSum.lof_eq_of k, comp_def]
      rw [comp_lof (add_comm q p), dif_lof (sub_add_cancel (p + q) 1), dif_lof (sub_add_cancel q 1),
        dif_lof (sub_add_cancel p 1), comp_lof (n := p + q - 1) (by omega),
        comp_lof (n := p + q - 1) (by omega),
        EnrichedDGCategory.leibniz q p (p + q) (q - 1) (p - 1) (p + q - 1) (add_comm q p)
          (by omega) (by omega) (by omega), map_add, Units.smul_def, map_zsmul]
      rfl

variable {D : Type u'} [EnrichedDGCategory.{v} k D]

/-- A differential graded functor, on morphisms of all degrees. -/
noncomputable def mapMor (F : EnrichedDGFunctor k C D) (X Y : C) :
    Mor k X Y →ₗ[k] Mor k (F.obj X) (F.obj Y) :=
  DirectSum.lmap fun n => ((F.map X Y).f n).hom

/-- A differential graded functor, on morphisms of one degree. -/
theorem mapMor_lof (F : EnrichedDGFunctor k C D) (X Y : C) {n : ℤ}
    (f : (EnrichedDGCategory.hom (k := k) X Y).X n) :
    mapMor F X Y (lof k X Y n f) = lof k (F.obj X) (F.obj Y) n (((F.map X Y).f n).hom f) :=
  DirectSum.lmap_lof _ _ _

/-- The functor of total categories of a differential graded functor. -/
noncomputable def functor (F : EnrichedDGFunctor k C D) : TotalDG k C ⥤ TotalDG k D where
  obj X := ⟨F.obj X.of⟩
  map {X Y} f := mapMor F X.of Y.of f
  map_id X := (mapMor_lof F X.of X.of _).trans (congrArg _ (F.map_id X.of))
  map_comp {X Y Z} f g := by
    induction f using DirectSum.induction_on with
    | zero => simp only [comp_def, map_zero, LinearMap.zero_apply]
    | add f f' hf hf' =>
      simp only [comp_def] at hf hf' ⊢
      simp only [map_add, LinearMap.add_apply, hf, hf']
    | of q f =>
      induction g using DirectSum.induction_on with
      | zero => simp only [comp_def, map_zero]
      | add g g' hg hg' =>
        simp only [comp_def] at hg hg' ⊢
        simp only [map_add, hg, hg']
      | of p g =>
        simp only [← DirectSum.lof_eq_of k, comp_def]
        rw [comp_lof rfl, mapMor_lof, mapMor_lof, mapMor_lof, comp_lof rfl, F.map_comp]

instance (F : EnrichedDGFunctor k C D) : (functor F).Additive where
  map_add {X Y} := map_add (mapMor F X.of Y.of) _ _

instance (F : EnrichedDGFunctor k C D) : (functor F).Linear k where
  map_smul {X Y} f r := map_smul (mapMor F X.of Y.of) r f

/-- The functor of total categories preserves degrees. -/
theorem functor_map_mem (F : EnrichedDGFunctor k C D) {X Y : TotalDG k C} {n : ℤ} {f : X ⟶ Y}
    (hf : f ∈ ChainDGCategory.homDeg X Y n) :
    (functor F).map f ∈ ChainDGCategory.homDeg ((functor F).obj X) ((functor F).obj Y) n := by
  obtain ⟨f, rfl⟩ := hf
  exact ⟨_, (mapMor_lof F X.of Y.of f).symm⟩

/-- The functor of total categories commutes with the differentials. -/
theorem functor_map_d (F : EnrichedDGFunctor k C D) {X Y : TotalDG k C} (f : X ⟶ Y) :
    (functor F).map (ChainDGCategory.d X Y f) = ChainDGCategory.d _ _ ((functor F).map f) := by
  have h : mapMor F X.of Y.of ∘ₗ dif X.of Y.of = dif (F.obj X.of) (F.obj Y.of) ∘ₗ mapMor F _ _ :=
    DirectSum.linearMap_ext _ fun n => LinearMap.ext fun f => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
        dif_lof (sub_add_cancel n 1), mapMor_lof, mapMor_lof, dif_lof (sub_add_cancel n 1)]
      exact congrArg _ (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
        ((F.map X.of Y.of).comm n (n - 1))) f).symm
  exact LinearMap.congr_fun h f

/-- The functor of a composite acts as the composite of the functors. -/
theorem functor_comp_map {E : Type u''} [EnrichedDGCategory.{v} k E] (F : EnrichedDGFunctor k C D)
    (G : EnrichedDGFunctor k D E) {X Y : TotalDG k C} (f : X ⟶ Y) :
    (functor (F.comp G)).map f = (functor G).map ((functor F).map f) := by
  have h : mapMor (F.comp G) X.of Y.of = mapMor G _ _ ∘ₗ mapMor F X.of Y.of :=
    DirectSum.linearMap_ext _ fun n => LinearMap.ext fun f =>
      (mapMor_lof (F.comp G) _ _ f).trans ((congrArg (mapMor G _ _) (mapMor_lof F _ _ f)).trans
        (mapMor_lof G _ _ _)).symm
  exact LinearMap.congr_fun h f

/-- The functor of the identity acts as the identity. -/
theorem functor_id_map {X Y : TotalDG k C} (f : X ⟶ Y) :
    (functor (EnrichedDGFunctor.id (k := k) C)).map f = f := by
  have h : mapMor (EnrichedDGFunctor.id (k := k) C) X.of Y.of = LinearMap.id :=
    DirectSum.linearMap_ext _ fun n => LinearMap.ext fun f => mapMor_lof _ _ _ _
  exact LinearMap.congr_fun h f

/-- A family of morphisms of degree zero that is natural for the morphisms of each degree is
natural for all morphisms of the total category. -/
theorem map_comp_lof {F G : EnrichedDGFunctor k C D}
    (τ : ∀ X, (EnrichedDGCategory.hom (k := k) (F.obj X) (G.obj X)).X 0)
    (h : ∀ {X Y : C} (p : ℤ) (f : (EnrichedDGCategory.hom (k := k) X Y).X p),
      EnrichedDGCategory.comp 0 p p (zero_add p) (τ Y) (((F.map X Y).f p).hom f) =
        EnrichedDGCategory.comp p 0 p (add_zero p) (((G.map X Y).f p).hom f) (τ X))
    {X Y : TotalDG k C} (f : X ⟶ Y) :
    comp _ _ _ ((functor F).map f) (lof k (F.obj Y.of) (G.obj Y.of) 0 (τ Y.of)) =
      comp _ _ _ (lof k (F.obj X.of) (G.obj X.of) 0 (τ X.of)) ((functor G).map f) := by
  have h' : (comp _ _ _).flip (lof k (F.obj Y.of) (G.obj Y.of) 0 (τ Y.of)) ∘ₗ
      mapMor F X.of Y.of =
        comp _ _ _ (lof k (F.obj X.of) (G.obj X.of) 0 (τ X.of)) ∘ₗ mapMor G X.of Y.of :=
    DirectSum.linearMap_ext _ fun p => LinearMap.ext fun f => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
        LinearMap.flip_apply, mapMor_lof, mapMor_lof, comp_lof (zero_add p), comp_lof (add_zero p),
        h]
  exact LinearMap.congr_fun h' f

end TotalDG

end ComplementaryLemmas
