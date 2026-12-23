import Canon.CategoryTheory.Monoidal.Fusion.FreeModuleCategory
import Canon.CategoryTheory.Idempotents.KaroubiMonoidal
import Mathlib.CategoryTheory.Idempotents.FunctorExtension

noncomputable section

universe v₁ u₁ u

open CategoryTheory MonoidalCategory CategoryTheory.MonObj CategoryTheory.Idempotents

namespace Rep.FinDim

variable {k : Type u} [Field k] {G : Type u} [Group G] [Finite G]

instance isCommMonObj_funAlgebra : IsCommMonObj (FinDim.funAlgebra k G) where
  mul_comm := (Rep.finiteDimensional k G).fullyFaithfulι.map_injective (by
    have h : (β_ (Rep.funAlgebra k G) (Rep.funAlgebra k G)).hom ≫ μ[Rep.funAlgebra k G] =
        μ[Rep.funAlgebra k G] := by
      refine Rep.hom_ext (Representation.IntertwiningMap.ext (TensorProduct.ext' fun x y => ?_))
      change LinearMap.mul' k (G → k) (y ⊗ₜ x) = LinearMap.mul' k (G → k) (x ⊗ₜ y)
      simp only [LinearMap.mul'_apply]
      exact _root_.mul_comm y x
    simp only [Functor.map_comp, Functor.map_braiding, Functor.FullyFaithful.monObj_mul,
      Category.assoc, ObjectProperty.ι_obj, ObjectProperty.ι_δ, Category.id_comp]
    exact h)

end Rep.FinDim

namespace CategoryTheory

variable {k : Type u} [Field k] {G : Type u} [Group G] [Finite G]
  {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D]

namespace FreeModules

variable {𝔸 : CentralCommAlgebra D}

instance pureMonoidal : (pure 𝔸).Monoidal :=
  haveI C1 : ∀ U : D, U ◁ η[𝔸.obj.1] ≫ (𝔸.obj.2.β U).inv =
      (ρ_ U).hom ≫ (λ_ U).inv ≫ η[𝔸.obj.1] ▷ U := fun U => by
    rw [Iso.comp_inv_eq]; simp only [Category.assoc]; rw [𝔸.one_central]
    simp only [Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc]
  Functor.CoreMonoidal.toMonoidal
  { εIso := Iso.refl _
    μIso := fun _ _ => Iso.refl _
    μIso_hom_natural_left := fun f X' => by
      simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
      exact Hom.ext (by simp only [whiskerRight_hom]; monoidal)
    μIso_hom_natural_right := fun X' f => by
      simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
      refine Hom.ext ?_
      simp only [whiskerLeft_hom, MonoidalCategory.whiskerLeft_comp, Category.assoc]
      rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, C1]
      monoidal
    associativity := fun X Y Z => by
      simp only [Iso.refl_hom, MonoidalCategory.id_whiskerRight, MonoidalCategory.whiskerLeft_id,
        Category.id_comp, Category.comp_id]
      rfl
    left_unitality := fun X => by
      simp only [Iso.refl_hom, MonoidalCategory.id_whiskerRight, Category.id_comp]
      rfl
    right_unitality := fun X => by
      simp only [Iso.refl_hom, MonoidalCategory.whiskerLeft_id, Category.id_comp]
      rfl }

def mapAlgebra (φ : 𝔸.obj.1 ⟶ 𝔸.obj.1) [hφ : IsMonHom φ] : FreeModules 𝔸 ⥤ FreeModules 𝔸 where
  obj X := X
  map {_ Y} f := ⟨f.hom ≫ φ ▷ Y.obj⟩
  map_id X := Hom.ext (by
    simp only [id_hom, Category.assoc, ← comp_whiskerRight, IsMonHom.one_hom])
  map_comp {X Y Z} f g := Hom.ext (by
    simp only [comp_hom, Category.assoc, MonoidalCategory.whiskerLeft_comp]
    rw [← whisker_exchange_assoc, ← comp_whiskerRight, IsMonHom.mul_hom]
    simp only [MonoidalCategory.tensorHom_def, comp_whiskerRight, Category.assoc]
    monoidal)

end FreeModules

namespace CentralFunctor

variable (T : CentralFunctor (Rep.FinDim k G) D)

def commAlgebra (A : Rep.FinDim k G) [MonObj A] [IsCommMonObj A] : CentralCommAlgebra D where
  obj := T.toFunctor.obj A
  monObj := Functor.monObjObj (F := T.toFunctor ⋙ Center.forget D) A
  mul_central U := by
    have h := (Functor.LaxMonoidal.μ T.toFunctor A A ≫ T.toFunctor.map μ[A]).comm U
    change ((𝟙 _ ≫ (Functor.LaxMonoidal.μ T.toFunctor A A).f) ≫ (T.toFunctor.map μ[A]).f) ▷ U ≫
      _ = _ ≫ _ ≫ _ ≫ _ ≫ _ ≫ U ◁ ((𝟙 _ ≫ (Functor.LaxMonoidal.μ T.toFunctor A A).f) ≫
        (T.toFunctor.map μ[A]).f)
    rw [Category.id_comp]
    simpa only [Center.comp_f, Center.tensor_β, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
      whiskerRightIso_hom, Center.tensor_fst, Category.assoc] using h
  one_central U := by
    have h := (Functor.LaxMonoidal.ε T.toFunctor ≫ T.toFunctor.map η[A]).comm U
    change ((𝟙 _ ≫ (Functor.LaxMonoidal.ε T.toFunctor).f) ≫ (T.toFunctor.map η[A]).f) ▷ U ≫ _ =
      _ ≫ _ ≫ U ◁ ((𝟙 _ ≫ (Functor.LaxMonoidal.ε T.toFunctor).f) ≫ (T.toFunctor.map η[A]).f)
    simp only [Center.comp_f, Center.tensorUnit_β, Iso.trans_hom, Iso.symm_hom,
      Category.id_comp] at h ⊢
    exact h.trans (Category.assoc _ _ _)
  mul_comm := by
    let _ : BraidedCategory (Center D) := reverseBraiding (Center D)
    let _ : T.toFunctor.Braided := T.braided
    have hb : Functor.LaxMonoidal.μ T.toFunctor A A ≫ T.toFunctor.map (β_ A A).hom =
        (β_ (T.toFunctor.obj A) (T.toFunctor.obj A)).hom ≫ Functor.LaxMonoidal.μ T.toFunctor A A :=
      Functor.LaxBraided.braided A A
    have hβ : (β_ (T.toFunctor.obj A) (T.toFunctor.obj A)).hom.f =
        ((T.toFunctor.obj A).2.β (T.toFunctor.obj A).1).inv := by
      show inv ((T.toFunctor.obj A).2.β (T.toFunctor.obj A).1).hom = _
      simp only [IsIso.Iso.inv_hom]
    have hc : (β_ (T.toFunctor.obj A) (T.toFunctor.obj A)).hom ≫
        Functor.LaxMonoidal.μ T.toFunctor A A ≫ T.toFunctor.map μ[A] =
          Functor.LaxMonoidal.μ T.toFunctor A A ≫ T.toFunctor.map μ[A] := by
      rw [← reassoc_of% hb, ← T.toFunctor.map_comp, IsCommMonObj.mul_comm]
    have hf := congrArg Center.Hom.f hc
    rw [Center.comp_f, hβ] at hf
    change _ ≫ (𝟙 _ ≫ (Functor.LaxMonoidal.μ T.toFunctor A A).f) ≫ (T.toFunctor.map μ[A]).f =
      (𝟙 _ ≫ (Functor.LaxMonoidal.μ T.toFunctor A A).f) ≫ (T.toFunctor.map μ[A]).f
    simpa only [Center.comp_f, Category.id_comp] using hf

abbrev FiberCategory : Type _ := Karoubi (FreeModules (T.commAlgebra (Rep.FinDim.funAlgebra k G)))

abbrev fiberFree : D ⥤ T.FiberCategory := FreeModules.pure _ ⋙ toKaroubi _

def fiberTranslate (g : G) : Karoubi (FreeModules (T.commAlgebra (Rep.FinDim.funAlgebra k G))) ⥤
    Karoubi (FreeModules (T.commAlgebra (Rep.FinDim.funAlgebra k G))) :=
  (functorExtension₂ _ _).obj
    (FreeModules.mapAlgebra ((T.toFunctor ⋙ Center.forget D).map
      (Rep.FinDim.rightTranslation k G g)) (hφ := Functor.map.instIsMonHom ..))

instance fiberTranslateMonoidal (g : G) : (T.fiberTranslate g).Monoidal :=
  haveI key : ∀ {𝔸 : CentralCommAlgebra D} (φ : 𝔸.obj ⟶ 𝔸.obj) [hφ : IsMonHom φ.f],
      (∀ {X₁ Y₁ X₂ Y₂ : FreeModules 𝔸} (a : X₁ ⟶ Y₁) (b : X₂ ⟶ Y₂),
        (FreeModules.mapAlgebra φ.f).map (a ⊗ₘ b) =
          (FreeModules.mapAlgebra φ.f).map a ⊗ₘ (FreeModules.mapAlgebra φ.f).map b) ∧
      ∀ {X Y : D} (a : X ⟶ Y), (FreeModules.mapAlgebra φ.f).map ((FreeModules.pure 𝔸).map a) =
        (FreeModules.pure 𝔸).map a := fun {𝔸} φ _ => by
    have hc : ∀ U : D, U ◁ φ.f ≫ (𝔸.obj.2.β U).inv = (𝔸.obj.2.β U).inv ≫ φ.f ▷ U := fun U => by
      rw [Iso.comp_inv_eq, Category.assoc, φ.comm U, Iso.inv_hom_id_assoc]
    refine ⟨fun {_ Y₁ X₂ Y₂} a b => ?_, fun {_ Y} a => FreeModules.Hom.ext ?_⟩
    · simp only [FreeModules.tensorHom_eq, Functor.map_comp]
      congr 1
      · exact FreeModules.Hom.ext (by
          change (a.hom ▷ X₂.obj ≫ (α_ _ _ _).hom) ≫ φ.f ▷ (Y₁.obj ⊗ X₂.obj) =
            (a.hom ≫ φ.f ▷ Y₁.obj) ▷ X₂.obj ≫ (α_ _ _ _).hom
          monoidal)
      · exact FreeModules.Hom.ext (by
          change (Y₁.obj ◁ b.hom ≫ (α_ _ _ _).inv ≫ (𝔸.obj.2.β Y₁.obj).inv ▷ Y₂.obj ≫
            (α_ _ _ _).hom) ≫ φ.f ▷ (Y₁.obj ⊗ Y₂.obj) = Y₁.obj ◁ (b.hom ≫ φ.f ▷ Y₂.obj) ≫
              (α_ _ _ _).inv ≫ (𝔸.obj.2.β Y₁.obj).inv ▷ Y₂.obj ≫ (α_ _ _ _).hom
          simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
          rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, hc]
          monoidal)
    · change (a ≫ (λ_ Y).inv ≫ η[𝔸.obj.1] ▷ Y) ≫ φ.f ▷ Y = a ≫ (λ_ Y).inv ≫ η[𝔸.obj.1] ▷ Y
      rw [Category.assoc, Category.assoc, ← comp_whiskerRight, IsMonHom.one_hom]
  let F := FreeModules.mapAlgebra (𝔸 := T.commAlgebra (Rep.FinDim.funAlgebra k G))
    ((T.toFunctor ⋙ Center.forget D).map (Rep.FinDim.rightTranslation k G g))
    (hφ := Functor.map.instIsMonHom ..)
  let m : ∀ {X Y : FreeModules (T.commAlgebra (Rep.FinDim.funAlgebra k G))}, (X ⟶ Y) → (X ⟶ Y) :=
    fun f => F.map f
  have hk := key (𝔸 := T.commAlgebra (Rep.FinDim.funAlgebra k G))
    (T.toFunctor.map (Rep.FinDim.rightTranslation k G g))
    (hφ := Functor.map.instIsMonHom (F := T.toFunctor ⋙ Center.forget D) ..)
  have s1 : ∀ {X₁ Y₁ X₂ Y₂ : FreeModules _} (a : X₁ ⟶ Y₁) (b : X₂ ⟶ Y₂),
      m (a ⊗ₘ b) = m a ⊗ₘ m b := hk.1
  have hα : ∀ X Y Z : FreeModules _, m (α_ X Y Z).hom = (α_ X Y Z).hom :=
    fun X Y Z => hk.2 (α_ X.obj Y.obj Z.obj).hom
  have hl : ∀ X : FreeModules _, m (λ_ X).hom = (λ_ X).hom := fun X => hk.2 (λ_ X.obj).hom
  have hr : ∀ X : FreeModules _, m (ρ_ X).hom = (ρ_ X).hom := fun X => hk.2 (ρ_ X.obj).hom
  have mc : ∀ {X Y Z : FreeModules _} (a : X ⟶ Y) (b : Y ⟶ Z), m (a ≫ b) = m a ≫ m b :=
    fun a b => F.map_comp a b
  have mi : ∀ X : FreeModules _, m (𝟙 X) = 𝟙 X := fun X => F.map_id X
  have hp : ∀ P : Karoubi (FreeModules _), m P.p ≫ m P.p = m P.p :=
    fun P => by rw [← mc, P.idem]
  have hq : ∀ P Q : Karoubi (FreeModules _), m (P.p ⊗ₘ Q.p) ≫ m (P.p ⊗ₘ Q.p) = m (P.p ⊗ₘ Q.p) :=
    fun P Q => by rw [← mc, tensorHom_comp_tensorHom, P.idem, Q.idem]
  Functor.CoreMonoidal.toMonoidal
  { εIso :=
      { hom := ⟨𝟙 _, by
          change 𝟙 _ ≫ 𝟙 _ ≫ m (𝟙 (𝟙_ _)) = 𝟙 _
          rw [mi, Category.id_comp, Category.id_comp]⟩
        inv := ⟨𝟙 _, by
          change m (𝟙 (𝟙_ _)) ≫ 𝟙 _ ≫ 𝟙 _ = 𝟙 _
          rw [mi, Category.id_comp, Category.id_comp]⟩
        hom_inv_id := Karoubi.hom_ext _ _ (Category.id_comp _)
        inv_hom_id := Karoubi.hom_ext _ _ ((Category.id_comp _).trans (mi _).symm) }
    μIso := fun P Q =>
      { hom := ⟨m (P.p ⊗ₘ Q.p), by
          change (m P.p ⊗ₘ m Q.p) ≫ m (P.p ⊗ₘ Q.p) ≫ m (P.p ⊗ₘ Q.p) = m (P.p ⊗ₘ Q.p)
          rw [← s1, hq, hq]⟩
        inv := ⟨m (P.p ⊗ₘ Q.p), by
          change m (P.p ⊗ₘ Q.p) ≫ m (P.p ⊗ₘ Q.p) ≫ (m P.p ⊗ₘ m Q.p) = m (P.p ⊗ₘ Q.p)
          rw [← s1, hq, hq]⟩
        hom_inv_id := Karoubi.hom_ext _ _ (by
          change m (P.p ⊗ₘ Q.p) ≫ m (P.p ⊗ₘ Q.p) = m P.p ⊗ₘ m Q.p
          rw [hq, s1])
        inv_hom_id := Karoubi.hom_ext _ _ (hq P Q) }
    μIso_hom_natural_left := fun {P P'} f Q => Karoubi.hom_ext _ _ (by
      change (m f.f ⊗ₘ m Q.p) ≫ m (P'.p ⊗ₘ Q.p) = m (P.p ⊗ₘ Q.p) ≫ m (f.f ⊗ₘ Q.p)
      rw [← s1, ← mc, ← mc, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
        Karoubi.comp_p, Karoubi.p_comp, Q.idem])
    μIso_hom_natural_right := fun {P P'} Q f => Karoubi.hom_ext _ _ (by
      change (m Q.p ⊗ₘ m f.f) ≫ m (Q.p ⊗ₘ P'.p) = m (Q.p ⊗ₘ P.p) ≫ m (Q.p ⊗ₘ f.f)
      rw [← s1, ← mc, ← mc, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
        Karoubi.comp_p, Karoubi.p_comp, Q.idem])
    associativity := fun P Q R => Karoubi.hom_ext _ _ (by
      change (m (P.p ⊗ₘ Q.p) ⊗ₘ m R.p) ≫ m ((P.p ⊗ₘ Q.p) ⊗ₘ R.p) ≫
          m (((P.p ⊗ₘ Q.p) ⊗ₘ R.p) ≫ (α_ P.X Q.X R.X).hom) =
        (((m P.p ⊗ₘ m Q.p) ⊗ₘ m R.p) ≫ (α_ P.X Q.X R.X).hom) ≫
          (m P.p ⊗ₘ m (Q.p ⊗ₘ R.p)) ≫ m (P.p ⊗ₘ (Q.p ⊗ₘ R.p))
      simp only [mc, hα, s1, Category.assoc, associator_naturality, associator_naturality_assoc,
        tensorHom_comp_tensorHom, hp])
    left_unitality := fun P => Karoubi.hom_ext _ _ (by
      change (λ_ P.X).hom ≫ m P.p = (𝟙 (𝟙_ _) ⊗ₘ m P.p) ≫
        m (𝟙 (𝟙_ _) ⊗ₘ P.p) ≫ m ((λ_ P.X).hom ≫ P.p)
      rw [mc, hl, s1, mi, tensorHom_comp_tensorHom_assoc, Category.id_comp, hp, id_tensorHom,
        leftUnitor_naturality_assoc, hp])
    right_unitality := fun P => Karoubi.hom_ext _ _ (by
      change (ρ_ P.X).hom ≫ m P.p = (m P.p ⊗ₘ 𝟙 (𝟙_ _)) ≫
        m (P.p ⊗ₘ 𝟙 (𝟙_ _)) ≫ m ((ρ_ P.X).hom ≫ P.p)
      rw [mc, hr, s1, mi, tensorHom_comp_tensorHom_assoc, Category.id_comp, hp, tensorHom_id,
        rightUnitor_naturality_assoc, hp]) }

def fiberAction : CategoryAction G T.FiberCategory :=
  have hm : ∀ {𝔸 : CentralCommAlgebra D} (a b c : 𝔸.obj.1 ⟶ 𝔸.obj.1) [ha : IsMonHom a]
      [hb : IsMonHom b] [hc : IsMonHom c], (a ≫ b = c →
        FreeModules.mapAlgebra a ⋙ FreeModules.mapAlgebra b = FreeModules.mapAlgebra c) ∧
          (a = 𝟙 _ → FreeModules.mapAlgebra a = 𝟭 _) := fun a b c _ _ _ => by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · subst h
      refine Functor.ext (fun _ => rfl) fun _ Y f => ?_
      change _ = 𝟙 _ ≫ _ ≫ 𝟙 _
      refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
      exact FreeModules.Hom.ext (by
        change (f.hom ≫ a ▷ Y.obj) ≫ b ▷ Y.obj = f.hom ≫ (a ≫ b) ▷ Y.obj
        rw [Category.assoc, comp_whiskerRight])
    · subst h
      refine Functor.ext (fun _ => rfl) fun _ Y f => ?_
      change _ = 𝟙 _ ≫ _ ≫ 𝟙 _
      refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
      exact FreeModules.Hom.ext (by
        change f.hom ≫ 𝟙 _ ▷ Y.obj = f.hom
        rw [MonoidalCategory.id_whiskerRight, Category.comp_id])
  have hfe : ∀ F F' : FreeModules (T.commAlgebra (Rep.FinDim.funAlgebra k G)) ⥤
      FreeModules (T.commAlgebra (Rep.FinDim.funAlgebra k G)),
        (functorExtension₂ _ _).obj F ⋙ (functorExtension₂ _ _).obj F' =
          (functorExtension₂ _ _).obj (F ⋙ F') ∧
        (F = 𝟭 _ → (functorExtension₂ _ _).obj F = 𝟭 _) := fun _ _ =>
    ⟨rfl, by rintro rfl; rfl⟩
  have hc : ∀ g h : G, T.fiberTranslate h ⋙ T.fiberTranslate g = T.fiberTranslate (g * h) :=
    fun g h => (hfe _ _).1.trans <| congrArg (functorExtension₂ _ _).obj
      ((hm (𝔸 := T.commAlgebra (Rep.FinDim.funAlgebra k G))
        ((T.toFunctor ⋙ Center.forget D).map (Rep.FinDim.rightTranslation k G h))
        ((T.toFunctor ⋙ Center.forget D).map (Rep.FinDim.rightTranslation k G g))
        ((T.toFunctor ⋙ Center.forget D).map (Rep.FinDim.rightTranslation k G (g * h)))
        (ha := Functor.map.instIsMonHom ..) (hb := Functor.map.instIsMonHom ..)
        (hc := Functor.map.instIsMonHom ..)).1
        (((T.toFunctor ⋙ Center.forget D).map_comp _ _).symm.trans
          (congrArg _ ((Rep.FinDim.rightTranslationHom k G).map_mul g h).symm)))
  have h1 : T.fiberTranslate 1 = 𝟭 _ :=
    (hfe _ (𝟭 _)).2
      ((hm (𝔸 := T.commAlgebra (Rep.FinDim.funAlgebra k G))
        ((T.toFunctor ⋙ Center.forget D).map (Rep.FinDim.rightTranslation k G 1))
        ((T.toFunctor ⋙ Center.forget D).map (Rep.FinDim.rightTranslation k G 1))
        ((T.toFunctor ⋙ Center.forget D).map (Rep.FinDim.rightTranslation k G 1))
        (ha := Functor.map.instIsMonHom ..) (hb := Functor.map.instIsMonHom ..)
        (hc := Functor.map.instIsMonHom ..)).2
        ((congrArg _ (Rep.FinDim.rightTranslationHom k G).map_one).trans
          ((T.toFunctor ⋙ Center.forget D).map_id _)))
  have he : ∀ g : G, (T.fiberTranslate g).IsEquivalence := fun g =>
    inferInstanceAs (Equivalence.mk (T.fiberTranslate g) (T.fiberTranslate g⁻¹)
      (eqToIso (by rw [hc, inv_mul_cancel, h1]))
      (eqToIso (by rw [hc, mul_inv_cancel, h1]))).functor.IsEquivalence
  have hA : ∀ (F F' : T.FiberCategory ⥤ T.FiberCategory) (hF hF'), F = F' →
      (⟨⟨MonoidalOpposite.mop F, hF⟩⟩ : Autoequivalences T.FiberCategory) =
        ⟨⟨MonoidalOpposite.mop F', hF'⟩⟩ := by
    rintro _ _ _ _ rfl; rfl
  let aut : G → Autoequivalences T.FiberCategory := fun g =>
    ⟨⟨MonoidalOpposite.mop (T.fiberTranslate g), he g⟩⟩
  have hmap : ∀ (a : G → Autoequivalences T.FiberCategory) {X Y : Discrete G} (f : X ⟶ Y),
      (Discrete.functor a).map f =
        eqToHom (congrArg (Discrete.functor a).obj (Discrete.ext (Discrete.eq_of_hom f))) := by
    rintro _ _ _ ⟨⟨_⟩⟩; rfl
  have hα : ∀ X Y Z : Autoequivalences T.FiberCategory, (α_ X Y Z).hom = eqToHom rfl :=
    fun _ _ _ => rfl
  have hl : ∀ X : Autoequivalences T.FiberCategory, (λ_ X).hom = eqToHom rfl := fun _ => rfl
  have hr : ∀ X : Autoequivalences T.FiberCategory, (ρ_ X).hom = eqToHom rfl := fun _ => rfl
  have L1 : ∀ {A B Z C E : Autoequivalences T.FiberCategory} (p : A = B) (q : B ⊗ Z = E)
      (r : A ⊗ Z = C) (s : C = E), eqToHom p ▷ Z ≫ eqToHom q = eqToHom r ≫ eqToHom s := by
    intros; simp only [eqToHom_whiskerRight, eqToHom_trans]
  have L2 : ∀ {A B Z C E : Autoequivalences T.FiberCategory} (p : A = B) (q : Z ⊗ B = E)
      (r : Z ⊗ A = C) (s : C = E), Z ◁ eqToHom p ≫ eqToHom q = eqToHom r ≫ eqToHom s := by
    intros; simp only [whiskerLeft_eqToHom, eqToHom_trans]
  have L3 : ∀ {A B Z C E W V V' : Autoequivalences T.FiberCategory} (p : A = B) (q : B ⊗ Z = C)
      (r : C = E) (s : A ⊗ Z = W ⊗ V) (t : V = V') (u : W ⊗ V' = E),
        eqToHom p ▷ Z ≫ eqToHom q ≫ eqToHom r = eqToHom s ≫ W ◁ eqToHom t ≫ eqToHom u := by
    intros; simp only [eqToHom_whiskerRight, whiskerLeft_eqToHom, eqToHom_trans]
  have L4 : ∀ {A B Z C E : Autoequivalences T.FiberCategory} (s : A ⊗ Z = E) (p : A = B)
      (q : B ⊗ Z = C) (r : C = E), eqToHom s = eqToHom p ▷ Z ≫ eqToHom q ≫ eqToHom r := by
    intros; simp only [eqToHom_whiskerRight, eqToHom_trans]
  have L5 : ∀ {A B Z C E : Autoequivalences T.FiberCategory} (s : Z ⊗ A = E) (p : A = B)
      (q : Z ⊗ B = C) (r : C = E), eqToHom s = Z ◁ eqToHom p ≫ eqToHom q ≫ eqToHom r := by
    intros; simp only [whiskerLeft_eqToHom, eqToHom_trans]
  { functor := Discrete.functor aut
    monoidal := Functor.CoreMonoidal.toMonoidal
      { εIso :=
          have e : 𝟙_ _ = (Discrete.functor aut).obj (𝟙_ (Discrete G)) := hA _ _ _ _ h1.symm
          { hom := eqToHom e
            inv := eqToHom e.symm
            hom_inv_id := by rw [eqToHom_trans, eqToHom_refl]
            inv_hom_id := by rw [eqToHom_trans, eqToHom_refl] }
        μIso := fun g h =>
          have e : (Discrete.functor aut).obj g ⊗ (Discrete.functor aut).obj h =
              (Discrete.functor aut).obj (g ⊗ h) := hA _ _ _ _ (hc g.as h.as)
          { hom := eqToHom e
            inv := eqToHom e.symm
            hom_inv_id := by rw [eqToHom_trans, eqToHom_refl]
            inv_hom_id := by rw [eqToHom_trans, eqToHom_refl] }
        μIso_hom_natural_left := fun {X Y} _ X' => by
          rw [hmap, hmap]
          exact L1 _ (hA _ _ _ _ (hc Y.as X'.as)) (hA _ _ _ _ (hc X.as X'.as)) _
        μIso_hom_natural_right := fun {X Y} X' _ => by
          rw [hmap, hmap]
          exact L2 _ (hA _ _ _ _ (hc X'.as Y.as)) (hA _ _ _ _ (hc X'.as X.as)) _
        associativity := fun X Y Z => by
          rw [hmap, hα]
          exact L3 (W := (Discrete.functor aut).obj X)
            (V := (Discrete.functor aut).obj Y ⊗ (Discrete.functor aut).obj Z)
            (hA _ _ _ _ (hc X.as Y.as)) (hA _ _ _ _ (hc (X.as * Y.as) Z.as)) _ rfl
            (hA _ _ _ _ (hc Y.as Z.as)) (hA _ _ _ _ (hc X.as (Y.as * Z.as)))
        left_unitality := fun X => by
          rw [hmap, hl]
          exact L4 rfl (hA _ _ _ _ h1.symm) (hA _ _ _ _ (hc 1 X.as)) _
        right_unitality := fun X => by
          rw [hmap, hr]
          exact L5 rfl (hA _ _ _ _ h1.symm) (hA _ _ _ _ (hc X.as 1)) _ } }

end CentralFunctor

end CategoryTheory
