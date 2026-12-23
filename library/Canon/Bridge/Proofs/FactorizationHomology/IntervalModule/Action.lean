/-
The right action on the value at a surface that attachments along a collar give.
-/
import Canon.Bridge.Proofs.FactorizationHomology.IntervalModule.CellComponents
import Canon.PrTensor.ModuleCells

/-!
# The action along a collar

* `actAssoc`, `actUnit`: the structure isomorphisms, the components of `assocCell` and of the
  inverse of `unitCell`.
* `intervalAction`: the right action of `A` on the value `M` at the surface whose functor of two
  variables is the value at the attaching morphism of the collar.
-/

universe w

open CategoryTheory MonoidalCategory InfinityCat OperadicNerve unitInterval

noncomputable section

namespace FactorizationHomology.Bridge

open PrTensor PrTensor.PrOp.Fam

/-- A functor of two variables at a pair of morphisms, the first an identity. -/
theorem bifunctorMap_of_fst_eq_id {B C D : Type*} [Category B] [Category C] [Category D]
    (F : B ⥤ C ⥤ D) {x : B} {y z : C} {f₀ : x ⟶ x} {f₁ g : y ⟶ z} (h₀ : f₀ = 𝟙 x)
    (h₁ : f₁ = g) : (F.map f₀).app y ≫ (F.obj x).map f₁ = (F.obj x).map g := by
  subst h₀ h₁
  simp

/-- A functor of two variables at a pair of morphisms, the second an identity. -/
theorem bifunctorMap_of_snd_eq_id {B C D : Type*} [Category B] [Category C] [Category D]
    (F : B ⥤ C ⥤ D) {x x' : B} {y : C} {f₀ g : x ⟶ x'} {f₁ : y ⟶ y} (h₀ : f₀ = g)
    (h₁ : f₁ = 𝟙 y) : (F.map f₀).app y ≫ (F.obj x').map f₁ = (F.map g).app y := by
  subst h₀ h₁
  simp

/-- An equation of three and two morphisms from one with identities in between. -/
theorem comp_of_padded {C : Type*} [Category C] {a b₁ b₂ b₃ d : C} {x₁ x₁' : a ⟶ b₁}
    {x₂ x₂' : b₁ ⟶ b₂} {x₃ x₃' : b₂ ⟶ d} {y₁ y₁' : a ⟶ b₃} {y₂ y₂' : b₃ ⟶ d} (h₁ : x₁ = x₁')
    (h₂ : x₂ = x₂') (h₃ : x₃ = x₃') (k₁ : y₁ = y₁') (k₂ : y₂ = y₂')
    (key : x₁ ≫ 𝟙 b₁ ≫ x₂ ≫ 𝟙 b₂ ≫ x₃ = 𝟙 a ≫ y₁ ≫ 𝟙 b₃ ≫ y₂ ≫ 𝟙 d) :
    x₁' ≫ x₂' ≫ x₃' = y₁' ≫ y₂' := by
  subst h₁ h₂ h₃ k₁ k₂
  simpa using key

/-- An equation of morphisms from the one with the inverses. -/
theorem hom_eq_of_inv_comp {C : Type*} [Category C] {X Y Z : C} (l : X ≅ Y) (r : Z ≅ Y)
    (a : X ⟶ Z) (key : l.inv ≫ a = r.inv) : l.hom = a ≫ r.hom := by
  have h : a = l.hom ≫ r.inv := by rw [← key, Iso.hom_inv_id_assoc]
  rw [h, Category.assoc, Iso.inv_hom_id, Category.comp_id]

namespace FamPseudo

variable {k : Type w} [CommRing k] {P : Surface.{w + 1} false → Prop}
  {V : FamPseudo k (Surface.forget.{w + 1} false) (Surface.continuous_comp.{w + 1} false) P}
  {A M : Pr.{w, w, w+1} k} [MonoidalCategory A.carrier] (Γ : V.PlaneMul A) (ι : V.InertIso)
  {S : Surface.{w + 1} false} (hM : V.HasValue S M) {c : Surface.plane.{w + 1} false ⟶ S}
  (hc : Surface.IsProperAtEnd c)

/-- The associator of the attachment. -/
def actAssoc (m : M.carrier) (a b : A.carrier) :
    ((actFunctor Γ hM hc).obj m).obj (a ⊗ b) ≅
      ((actFunctor Γ hM hc).obj (((actFunctor Γ hM hc).obj m).obj a)).obj b :=
  (Hom.multiIso (D := M) (f := (mulThenAttach Γ ι hM hc).read)
    (g := (attachTwice Γ ι hM hc).read) (assocCell Γ ι hM hc)).app (point₃ m a b)

/-- The unitor of the attachment. -/
def actUnit (m : M.carrier) : ((actFunctor Γ hM hc).obj m).obj (𝟙_ A.carrier) ≅ m :=
  ((Hom.multiIso (D := M) (f := (𝟙 (Frame.one hM) : Frame.one hM ⟶ Frame.one hM).read)
    (g := (attachUnit Γ ι hM ≫ attach Γ hM hc).read) (unitCell Γ ι hM hc)).app (point₁ m)).symm

theorem actAssoc_naturality {m m' : M.carrier} {a a' b b' : A.carrier} (f : m ⟶ m') (g : a ⟶ a')
    (h : b ⟶ b') :
    (((actFunctor Γ hM hc).map f).app (a ⊗ b) ≫
        ((actFunctor Γ hM hc).obj m').map (g ▷ b ≫ a' ◁ h)) ≫
        (actAssoc Γ ι hM hc m' a' b').hom =
      (actAssoc Γ ι hM hc m a b).hom ≫
        ((actFunctor Γ hM hc).map (((actFunctor Γ hM hc).map f).app a ≫
          ((actFunctor Γ hM hc).obj m').map g)).app b ≫
            ((actFunctor Γ hM hc).obj _).map h :=
  (Hom.multiIso (D := M) (f := (mulThenAttach Γ ι hM hc).read)
    (g := (attachTwice Γ ι hM hc).read) (assocCell Γ ι hM hc)).hom.naturality
    (X := point₃ m a b) (Y := point₃ m' a' b')
    fun i => match i with
      | ⟨0, _⟩ => f
      | ⟨1, _⟩ => g
      | ⟨2, _⟩ => h

theorem actUnit_naturality {m m' : M.carrier} (f : m ⟶ m') :
    (actUnit Γ ι hM hc m).hom ≫ f =
      ((actFunctor Γ hM hc).map f).app (𝟙_ A.carrier) ≫ (actUnit Γ ι hM hc m').hom := by
  have key : f ≫ (actUnit Γ ι hM hc m').inv = (actUnit Γ ι hM hc m).inv ≫
      ((actFunctor Γ hM hc).map f).app (𝟙_ A.carrier) ≫
        ((actFunctor Γ hM hc).obj m').map (𝟙 (𝟙_ A.carrier)) :=
    (Hom.multiIso (D := M) (f := (𝟙 (Frame.one hM) : Frame.one hM ⟶ Frame.one hM).read)
      (g := (attachUnit Γ ι hM ≫ attach Γ hM hc).read) (unitCell Γ ι hM hc)).hom.naturality
      (X := point₁ m) (Y := point₁ m') fun _ => f
  rw [CategoryTheory.Functor.map_id, Category.comp_id] at key
  rw [← Iso.eq_inv_comp, ← Category.assoc, ← Iso.comp_inv_eq]
  exact key

theorem assocCell_at {F : V.Frame} (u : F ⟶ threeMembers Γ hM) (x : F.cats.total) {m : M.carrier}
    {a b : A.carrier} (h : (Hom.functor u.read).obj x = point₃ m a b) :
    cellApp (whiskerLeft u.read (assocCell Γ ι hM hc)) x (0 : Fin 1) =
      eqToHom (congrArg
          (fun z => (Hom.functor (mulThenAttach Γ ι hM hc).read).obj z (0 : Fin 1)) h) ≫
        (actAssoc Γ ι hM hc m a b).hom ≫
          eqToHom (congrArg
            (fun z => (Hom.functor (attachTwice Γ ι hM hc).read).obj z (0 : Fin 1)) h).symm := by
  rw [cellApp_whiskerLeft]
  exact Reading.cellApp_point (assocCell Γ ι hM hc) h (0 : Fin 1)

theorem attach_whiskerRight_app {F : V.Frame} {f g : F.cats ⟶ (twoMembers Γ hM).cats} (e : f ⟶ g)
    (x : F.cats.total) :
    cellApp (whiskerRight e (attach Γ hM hc).read) x (0 : Fin 1) =
      ((actFunctor Γ hM hc).map (cellApp e x (0 : Fin 2))).app
          ((Hom.functor f).obj x (1 : Fin 2)) ≫
        ((actFunctor Γ hM hc).obj ((Hom.functor g).obj x (0 : Fin 2))).map
          (cellApp e x (1 : Fin 2)) :=
  congrFun (cellApp_whiskerRight e (attach Γ hM hc).read x) (0 : Fin 1)

theorem actAssoc_pentagon (hΓ : Γ.IsAlgebra ι) (m : M.carrier) (a b b' : A.carrier) :
    ((actFunctor Γ hM hc).obj m).map (α_ a b b').hom ≫
        (actAssoc Γ ι hM hc m a (b ⊗ b')).hom ≫
          (actAssoc Γ ι hM hc (((actFunctor Γ hM hc).obj m).obj a) b b').hom =
      (actAssoc Γ ι hM hc m (a ⊗ b) b').hom ≫
        ((actFunctor Γ hM hc).map (actAssoc Γ ι hM hc m a b).hom).app b' :=
  comp_of_padded
    ((attach_whiskerRight_app Γ hM hc (mulBesideCell Γ ι hM) (point₄ m a b b')).trans
      (bifunctorMap_of_fst_eq_id (actFunctor Γ hM hc) (mulBesideCell_zero Γ ι hM m a b b')
        (mulBesideCell_one Γ ι hM m a b b' hΓ)))
    ((assocCell_at Γ ι hM hc (splitSecond Γ ι hM) (point₄ m a b b')
      (funext fun i => by fin_cases i <;> rfl)).trans
        ((Category.id_comp _).trans (Category.comp_id _)))
    ((assocCell_at Γ ι hM hc (attachFirst Γ ι hM hc) (point₄ m a b b')
      (funext fun i => by fin_cases i <;> rfl)).trans
        ((Category.id_comp _).trans (Category.comp_id _)))
    ((assocCell_at Γ ι hM hc (splitFirst Γ ι hM) (point₄ m a b b')
      (funext fun i => by fin_cases i <;> rfl)).trans
        ((Category.id_comp _).trans (Category.comp_id _)))
    ((attach_whiskerRight_app Γ hM hc (attachBesideCell Γ ι hM hc) (point₄ m a b b')).trans
      (bifunctorMap_of_snd_eq_id (actFunctor Γ hM hc) (attachBesideCell_zero Γ ι hM hc m a b b')
        (attachBesideCell_one Γ ι hM hc m a b b')))
    (congrFun (pentagon_app Γ ι hM hc (point₄ m a b b')) (0 : Fin 1))

theorem actAssoc_leftUnitor (hΓ : Γ.IsAlgebra ι) (m : M.carrier) (a : A.carrier) :
    ((actFunctor Γ hM hc).obj m).map (λ_ a).hom =
      (actAssoc Γ ι hM hc m (𝟙_ A.carrier) a).hom ≫
        ((actFunctor Γ hM hc).map (actUnit Γ ι hM hc m).hom).app a :=
  hom_eq_of_inv_comp (((actFunctor Γ hM hc).obj m).mapIso (λ_ a))
    (((actFunctor Γ hM hc).mapIso (actUnit Γ ι hM hc m)).app a) _ <| by
    refine Eq.trans ?_ ((congrFun (leftTriangle_app Γ ι hM hc (point₂ m a)) (0 : Fin 1)).trans
      ((Category.comp_id _).trans ((attach_whiskerRight_app Γ hM hc (squeezeCell Γ ι hM hc)
        (point₂ m a)).trans (bifunctorMap_of_snd_eq_id (actFunctor Γ hM hc)
          (squeezeCell_zero Γ ι hM hc m a) (squeezeCell_one Γ ι hM hc m a)))))
    exact congrArg₂ (· ≫ ·)
      ((attach_whiskerRight_app Γ hM hc (halfFirstCell Γ ι hM) (point₂ m a)).trans
        (bifunctorMap_of_fst_eq_id (actFunctor Γ hM hc) (halfFirstCell_zero Γ ι hM m a)
          (halfFirstCell_one Γ ι hM m a hΓ))).symm
      (((assocCell_at Γ ι hM hc (unitFirst Γ ι hM) (point₂ m a)
        (funext fun i => by fin_cases i <;> rfl)).trans
          ((Category.id_comp _).trans (Category.comp_id _))).symm.trans
            (Category.id_comp _).symm)

theorem actAssoc_rightUnitor (hΓ : Γ.IsAlgebra ι) (m : M.carrier) (a : A.carrier) :
    ((actFunctor Γ hM hc).obj m).map (ρ_ a).hom =
      (actAssoc Γ ι hM hc m a (𝟙_ A.carrier)).hom ≫
        (actUnit Γ ι hM hc (((actFunctor Γ hM hc).obj m).obj a)).hom :=
  hom_eq_of_inv_comp (((actFunctor Γ hM hc).obj m).mapIso (ρ_ a))
    (actUnit Γ ι hM hc (((actFunctor Γ hM hc).obj m).obj a)) _ <| by
    refine Eq.trans ?_ ((congrFun (rightTriangle_app Γ ι hM hc (point₂ m a)) (0 : Fin 1)).trans
      (((Category.id_comp _).trans (Category.comp_id _)).trans
        (((congrFun (cellApp_whiskerLeft (attach Γ hM hc).read (unitCell Γ ι hM hc) (point₂ m a))
          (0 : Fin 1)).trans (Reading.cellApp_point (unitCell Γ ι hM hc)
            (y := point₁ (((actFunctor Γ hM hc).obj m).obj a))
            (funext fun i => by fin_cases i; rfl) (0 : Fin 1))).trans
              ((Category.id_comp _).trans (Category.comp_id _)))))
    exact congrArg₂ (· ≫ ·)
      ((attach_whiskerRight_app Γ hM hc (halfSecondCell Γ ι hM) (point₂ m a)).trans
        (bifunctorMap_of_fst_eq_id (actFunctor Γ hM hc) (halfSecondCell_zero Γ ι hM m a)
          (halfSecondCell_one Γ ι hM m a hΓ))).symm
      (((assocCell_at Γ ι hM hc (unitSecond Γ ι hM) (point₂ m a)
        (funext fun i => by fin_cases i <;> rfl)).trans
          ((Category.id_comp _).trans (Category.comp_id _))).symm.trans
            (Category.id_comp _).symm)

/-- The right action of `A` on the value at a surface given by attaching along a collar. -/
@[instance_reducible]
def intervalAction (hΓ : Γ.IsAlgebra ι) : MonoidalRightAction A.carrier M.carrier where
  actionObj m a := ((actFunctor Γ hM hc).obj m).obj a
  actionHomRight m _ _ f := ((actFunctor Γ hM hc).obj m).map f
  actionHomLeft f a := ((actFunctor Γ hM hc).map f).app a
  actionAssocIso := actAssoc Γ ι hM hc
  actionUnitIso := actUnit Γ ι hM hc
  actionHom_def _ _ := rfl
  actionHomRight_id a m := ((actFunctor Γ hM hc).obj m).map_id a
  id_actionHomLeft a m := by simp
  actionHom_comp f₁ f₂ g₁ g₂ := by simp
  actionAssocIso_hom_naturality f g h :=
    (congrArg (fun z => (((actFunctor Γ hM hc).map f).app _ ≫
      ((actFunctor Γ hM hc).obj _).map z) ≫ _) (MonoidalCategory.tensorHom_def g h)).trans
        (actAssoc_naturality Γ ι hM hc f g h)
  actionUnitIso_hom_naturality f := actUnit_naturality Γ ι hM hc f
  actionHomRight_whiskerRight {a a'} g b m := by
    rw [← Category.assoc, Iso.eq_comp_inv]
    have key := actAssoc_naturality Γ ι hM hc (𝟙 m) g (𝟙 b)
    simpa using key
  whiskerRight_actionHomLeft a {b b'} g m := by
    rw [← Category.assoc, Iso.eq_comp_inv]
    have key := actAssoc_naturality Γ ι hM hc (𝟙 m) (𝟙 a) g
    simpa using key
  actionHom_associator a b b' m := actAssoc_pentagon Γ ι hM hc hΓ m a b b'
  actionHom_leftUnitor a m := actAssoc_leftUnitor Γ ι hM hc hΓ m a
  actionHom_rightUnitor a m := actAssoc_rightUnitor Γ ι hM hc hΓ m a

end FamPseudo

end FactorizationHomology.Bridge

end
