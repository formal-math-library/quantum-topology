import Canon.Lemmas.CategoryTheory.FiberedCategory.Fibres

/-!
# Maps from a pseudofunctor to the fibres of a category

Let `F` be a pseudofunctor with values in categories and let `p` be a category fibred in groupoids
over the same base. A functor over the base from the total category of `F` to that of `p` gives a
map from `F` to the pseudofunctor of the fibres of `p`.

## Main definitions

* `CategoryTheory.Functor.Fiber.toFibres`: the map.
-/

open CategoryTheory Functor Opposite Bicategory

noncomputable section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory

namespace Pseudofunctor.CoGrothendieck

variable {𝒮 : Type u₁} [Category.{v₁} 𝒮] {R S T : 𝒮} {F : LocallyDiscrete 𝒮ᵒᵖ ⥤ᵖ Cat.{v₂, u₂}}

theorem ι_map_comp_homMk {a b : F.obj ⟨op R⟩} {c : F.obj ⟨op S⟩} (m : a ⟶ b) (f : R ⟶ S)
    (n : b ⟶ (F.map f.op.toLoc).toFunctor.obj c) : (ι F R).map m ≫ homMk f n = homMk f (m ≫ n) := by
  have h {a : F.obj ⟨op R⟩} (n : a ⟶ (F.map f.op.toLoc).toFunctor.obj c) :
      (ι F R).map n ≫ cartesianLift c f = homMk f n :=
    ι_map_comp_cartesianLift (homMk f n)
  rw [← h, ← h, Functor.map_comp]
  exact (Category.assoc _ _ _).symm

/-- The cartesian lifts of a morphism are natural. -/
theorem ι_map_map_comp_cartesianLift (f : R ⟶ S) {a b : F.obj ⟨op S⟩} (m : a ⟶ b) :
    (ι F R).map ((F.map f.op.toLoc).toFunctor.map m) ≫ cartesianLift b f =
      cartesianLift a f ≫ (ι F S).map m := by
  have h : (m ≫ (F.mapId ⟨op S⟩).inv.toNatTrans.app b) ≫ (F.mapId ⟨op S⟩).hom.toNatTrans.app b =
      m := by
    rw [Category.assoc, Cat.Hom.inv_hom_id_toNatTrans_app]
    exact Category.comp_id m
  refine (ι_map_comp_homMk _ f (𝟙 _)).trans (Eq.trans (congrArg (homMk f) ?_)
    (homMk_comp_homMk f (𝟙 S) f (Category.comp_id f) _ _).symm)
  refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
  exact (congrArg (F.map f.op.toLoc).toFunctor.map h).symm.trans ((Functor.map_comp _ _ _).trans
    (congrArg (_ ≫ ·) (F.mapComp'_id_comp_inv_app f.op.toLoc b).symm))

/-- The cartesian lift of an identity. -/
theorem ι_map_mapId (a : F.obj ⟨op S⟩) :
    (ι F S).map ((F.mapId ⟨op S⟩).hom.toNatTrans.app a) = cartesianLift a (𝟙 S) :=
  congrArg (homMk (𝟙 S)) (Cat.Hom.hom_inv_id_toNatTrans_app ..)

/-- The cartesian lift of a composite. -/
theorem ι_map_mapComp_comp (f : R ⟶ S) (g : S ⟶ T) (a : F.obj ⟨op T⟩) :
    ((ι F R).map ((F.mapComp g.op.toLoc f.op.toLoc).hom.toNatTrans.app a) ≫
      cartesianLift ((F.map g.op.toLoc).toFunctor.obj a) f) ≫ cartesianLift a g =
        cartesianLift a (f ≫ g) := by
  have h : (F.mapComp g.op.toLoc f.op.toLoc).hom.toNatTrans.app a ≫ 𝟙 _ ≫
      (F.map f.op.toLoc).toFunctor.map (𝟙 _) ≫
        (F.mapComp g.op.toLoc f.op.toLoc).inv.toNatTrans.app a = 𝟙 _ := by
    simp
  exact (Category.assoc _ _ _).trans
    ((ι_map_comp_homMk _ (f ≫ g) _).trans (congrArg (homMk (f ≫ g)) h))

end Pseudofunctor.CoGrothendieck

namespace Functor.Fiber

open Pseudofunctor.CoGrothendieck

variable {𝒮 : Type u₁} {𝒳 : Type u₂} [Category.{v₁} 𝒮] [Category.{v₂} 𝒳] {p : 𝒳 ⥤ 𝒮} {R S T : 𝒮}
  {F : LocallyDiscrete 𝒮ᵒᵖ ⥤ᵖ Cat.{v₂, u₂}} {Ψ : ∫ᶜ F ⥤ 𝒳}
  (hΨ : Ψ ⋙ p = Pseudofunctor.CoGrothendieck.forget F)

variable (S) in
/-- The functor on the fibres over `S`. -/
def ofTotal : F.obj ⟨op S⟩ ⥤ Fiber p S :=
  inducedFunctor (F := ι F S ⋙ Ψ) (by rw [Functor.assoc, hΨ, comp_const])

include hΨ in
theorem isHomLift_map {a b : ∫ᶜ F} (m : a ⟶ b) : p.IsHomLift m.base (Ψ.map m) :=
  IsHomLift.of_fac' p _ _ (congr_obj hΨ a) (congr_obj hΨ b) (congr_hom hΨ m)

instance [Ψ.Faithful] : (ofTotal S hΨ).Faithful where
  map_injective {_ _} m n h := by
    have h' : Ψ.map ((ι F S).map m) = Ψ.map ((ι F S).map n) := congrArg fiberInclusion.map h
    exact (inducedFunctor (comp_const F S)).map_injective (hom_ext (Ψ.map_injective h'))

instance [Ψ.Full] : (ofTotal S hΨ).Full where
  map_surjective {a b} n := by
    obtain ⟨m, hm⟩ := Ψ.map_surjective (X := (ι F S).obj a) (Y := (ι F S).obj b)
      (fiberInclusion.map n)
    have h₁ : p.IsHomLift m.base (Ψ.map m) := isHomLift_map hΨ m
    have h₂ : p.IsHomLift (𝟙 S) (Ψ.map m) := hm.symm ▸ n.2
    have h₃ : m.base = 𝟙 S := (IsHomLift.fac p m.base (Ψ.map m)).trans
      (IsHomLift.fac p (𝟙 S) (Ψ.map m)).symm
    have h : (Pseudofunctor.CoGrothendieck.forget F).IsHomLift (𝟙 S) m := h₃ ▸ .map m
    obtain ⟨m', hm'⟩ := (inducedFunctor (comp_const F S)).map_surjective (X := a) (Y := b) ⟨m, h⟩
    exact ⟨m', hom_ext ((congrArg Ψ.map (congrArg Subtype.val hm')).trans hm)⟩

section

variable [p.IsFibered]

/-- The functors on the fibres commute with inverse images. -/
def ofTotalHom (f : R ⟶ S) (a : F.obj ⟨op S⟩) :
    (ofTotal R hΨ).obj ((F.map f.op.toLoc).toFunctor.obj a) ⟶
      (pullback f).obj ((ofTotal S hΨ).obj a) :=
  lift f (Ψ.map (cartesianLift a f)) (isHomLift_map hΨ (cartesianLift a f))

@[reassoc]
theorem ofTotalHom_comp (f : R ⟶ S) (a : F.obj ⟨op S⟩) :
    fiberInclusion.map (ofTotalHom hΨ f a) ≫ pullbackHom f ((ofTotal S hΨ).obj a) =
      Ψ.map (cartesianLift a f) :=
  lift_comp _ (isHomLift_map hΨ (cartesianLift a f))

theorem map_ofTotal_comp {a : F.obj ⟨op R⟩} {b : F.obj ⟨op S⟩} {f : R ⟶ S}
    (m : a ⟶ (F.map f.op.toLoc).toFunctor.obj b) :
    fiberInclusion.map ((ofTotal R hΨ).map m ≫ ofTotalHom hΨ f b) ≫
      pullbackHom f ((ofTotal S hΨ).obj b) = Ψ.map ((ι F R).map m ≫ cartesianLift b f) := by
  rw [Functor.map_comp, Category.assoc, ofTotalHom_comp]
  exact (Ψ.map_comp _ _).symm

theorem ofTotalHom_naturality (f : R ⟶ S) {a b : F.obj ⟨op S⟩} (m : a ⟶ b) :
    (ofTotal R hΨ).map ((F.map f.op.toLoc).toFunctor.map m) ≫ ofTotalHom hΨ f b =
      ofTotalHom hΨ f a ≫ (pullback f).map ((ofTotal S hΨ).map m) := by
  refine pullback_hom_ext ((map_ofTotal_comp hΨ _).trans ?_)
  rw [Functor.map_comp, Category.assoc, pullback_map_comp, ofTotalHom_comp_assoc,
    ι_map_map_comp_cartesianLift]
  exact Ψ.map_comp _ _

theorem ofTotalHom_id (a : F.obj ⟨op S⟩) :
    ofTotalHom hΨ (𝟙 S) a ≫ (pullbackObjId ((ofTotal S hΨ).obj a)).hom =
      (ofTotal S hΨ).map ((F.mapId ⟨op S⟩).hom.toNatTrans.app a) := by
  refine hom_ext ?_
  rw [Functor.map_comp, map_pullbackObjId_hom, ofTotalHom_comp]
  exact congrArg Ψ.map (ι_map_mapId a).symm

theorem ofTotalHom_comp_comp (f : R ⟶ S) (g : S ⟶ T) (a : F.obj ⟨op T⟩) :
    ofTotalHom hΨ (f ≫ g) a ≫ (pullbackObjComp f g ((ofTotal T hΨ).obj a)).hom =
      ((ofTotal R hΨ).map ((F.mapComp g.op.toLoc f.op.toLoc).hom.toNatTrans.app a) ≫
        ofTotalHom hΨ f ((F.map g.op.toLoc).toFunctor.obj a)) ≫
          (pullback f).map (ofTotalHom hΨ g a) := by
  have h₁ : fiberInclusion.map (ofTotalHom hΨ (f ≫ g) a ≫ (pullbackObjComp f g _).hom) ≫
      pullbackHom f _ ≫ pullbackHom g _ = Ψ.map (cartesianLift a (f ≫ g)) := by
    rw [Functor.map_comp, Category.assoc, pullbackObjComp_hom_comp, ofTotalHom_comp]
  let m := (ofTotal R hΨ).map ((F.mapComp g.op.toLoc f.op.toLoc).hom.toNatTrans.app a) ≫
    ofTotalHom hΨ f ((F.map g.op.toLoc).toFunctor.obj a)
  have h₂ : fiberInclusion.map (m ≫ (pullback f).map (ofTotalHom hΨ g a)) ≫
      pullbackHom f _ ≫ pullbackHom g _ =
        (fiberInclusion.map m ≫ pullbackHom f _) ≫ Ψ.map (cartesianLift a g) := by
    rw [Functor.map_comp, Category.assoc, pullback_map_comp_assoc, ofTotalHom_comp]
    exact (Category.assoc _ _ _).symm
  refine pullback_hom_ext₂ (h₁.trans ((congrArg Ψ.map (ι_map_mapComp_comp f g a)).symm.trans
    (Eq.trans ?_ h₂.symm)))
  rw [map_ofTotal_comp]
  exact Ψ.map_comp _ _

end

variable [p.IsFiberedInGroupoids]

/-- The functors on the fibres commute with inverse images. -/
def ofTotalIso (f : R ⟶ S) :
    (F.map f.op.toLoc).toFunctor ⋙ ofTotal R hΨ ≅ ofTotal S hΨ ⋙ pullback f :=
  NatIso.ofComponents (fun a ↦ asIso (ofTotalHom hΨ f a)) (ofTotalHom_naturality hΨ f)

theorem comp_eq_comp_id_comp {C : Type*} [Category* C] {w x y z : C} (l : w ⟶ x) (m : x ⟶ y)
    (n : y ⟶ z) : (l ≫ m) ≫ n = l ≫ 𝟙 _ ≫ m ≫ 𝟙 _ ≫ n ≫ 𝟙 _ := by
  simp

/-- The map from a pseudofunctor to the fibres of a category fibred in groupoids that is given by a
functor from its total category. -/
def toFibres : Pseudofunctor.StrongTrans F (fibres p) where
  app T := (ofTotal T.as.unop hΨ).toCatHom
  naturality f := Cat.Hom.isoMk (ofTotalIso hΨ f.as.unop)
  naturality_naturality {_ _} f g η := by
    obtain rfl : f = g := LocallyDiscrete.eq_of_hom η
    obtain rfl : η = 𝟙 f := Subsingleton.elim _ _
    rw [PrelaxFunctor.map₂_id, PrelaxFunctor.map₂_id]
    exact (congrArg (· ≫ _) (Bicategory.id_whiskerRight _ _)).trans ((Category.id_comp _).trans
      ((Category.comp_id _).symm.trans (congrArg (_ ≫ ·) (Bicategory.whiskerLeft_id _ _).symm)))
  naturality_id _ := by
    ext a
    exact (ofTotalHom_id hΨ a).trans ((congrArg (_ ≫ ·) (Category.comp_id _)).trans
      (Category.comp_id _)).symm
  naturality_comp f g := by
    ext a
    exact (ofTotalHom_comp_comp hΨ g.as.unop f.as.unop a).trans (comp_eq_comp_id_comp _ _ _)

end Functor.Fiber

end CategoryTheory
