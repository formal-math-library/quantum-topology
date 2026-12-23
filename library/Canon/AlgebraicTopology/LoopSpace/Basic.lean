import Canon.Topology.Homotopy.Basic
import Canon.CategoryTheory.Monad.Algebra
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Monad.Adjunction
import Mathlib.Topology.Category.TopCat.Limits.Basic
import Mathlib.Topology.Path
import Mathlib.Data.ENat.Basic

universe u

open CategoryTheory Limits unitInterval

namespace PointedTopCat

def loop : PointedTopCat.{u} ⥤ PointedTopCat.{u} where
  obj X := of (Path X.pt X.pt) (.refl _)
  map {X Y} f :=
    have hf : f.right.hom X.pt = Y.pt := ConcreteCategory.congr_hom (Under.w f) PUnit.unit
    Under.homMk (TopCat.ofHom
      { toFun γ := (γ.map f.right.hom.continuous).cast hf.symm hf.symm
        continuous_toFun := Path.continuous_uncurry_iff.1
          (f.right.hom.continuous.comp continuous_eval) })
      (by ext ⟨⟩; exact Path.ext (funext fun _ ↦ hf))

def SuspensionCollapsed {X : Type u} (x₀ : X) (p : X × I) : Prop :=
  p.1 = x₀ ∨ p.2 = 0 ∨ p.2 = 1

def suspension : PointedTopCat.{u} ⥤ PointedTopCat.{u} where
  obj X := of (Quot fun p q : X.right × I ↦ SuspensionCollapsed X.pt p ∧ SuspensionCollapsed X.pt q)
    (Quot.mk _ (X.pt, 0))
  map {X Y} f :=
    have hf : f.right.hom X.pt = Y.pt := ConcreteCategory.congr_hom (Under.w f) PUnit.unit
    have h : ∀ p, SuspensionCollapsed X.pt p → SuspensionCollapsed Y.pt (f.right.hom p.1, p.2) :=
      fun p hp ↦ hp.imp (fun (e : p.1 = X.pt) ↦ show f.right.hom p.1 = Y.pt by rw [e, hf]) id
    Under.homMk (TopCat.ofHom ⟨Quot.map (Prod.map f.right.hom id) fun _ _ hpq ↦
        ⟨h _ hpq.1, h _ hpq.2⟩,
      continuous_quot_map _ (f.right.hom.continuous.prodMap continuous_id)⟩)
      (by ext ⟨⟩; exact Quot.sound ⟨.inr (.inl rfl), .inr (.inl rfl)⟩)
  map_id _ := by ext q; induction q using Quot.ind; rfl
  map_comp _ _ := by ext q; induction q using Quot.ind; rfl

def suspensionLoopAdjunction : suspension.{u} ⊣ loop.{u} := Adjunction.mkOfHomEquiv
  { homEquiv X Y :=
      { toFun g :=
          have hg : g.right.hom (Quot.mk _ (X.pt, 0)) = Y.pt :=
            ConcreteCategory.congr_hom (Under.w g) PUnit.unit
          have h : ∀ x s, SuspensionCollapsed X.pt (x, s) → g.right.hom (Quot.mk _ (x, s)) = Y.pt :=
            fun _ _ hc ↦ (congrArg g.right.hom (Quot.sound ⟨hc, .inr (.inl rfl)⟩)).trans hg
          Under.homMk (TopCat.ofHom
            { toFun x := ⟨⟨fun s ↦ g.right.hom (Quot.mk _ (x, s)), g.right.hom.continuous.comp
                  (continuous_quot_mk.comp (continuous_const.prodMk continuous_id))⟩,
                h _ _ (.inr (.inl rfl)), h _ _ (.inr (.inr rfl))⟩
              continuous_toFun := Path.continuous_uncurry_iff.1
                (g.right.hom.continuous.comp continuous_quot_mk) })
            (by ext ⟨⟩; exact Path.ext (funext fun _ ↦ h _ _ (.inl rfl)))
        invFun g :=
          let γ : X.right → Path Y.pt Y.pt := g.right.hom
          have hg : γ X.pt = .refl Y.pt := ConcreteCategory.congr_hom (Under.w g) PUnit.unit
          have h : ∀ p, SuspensionCollapsed X.pt p → γ p.1 p.2 = Y.pt := by
            rintro ⟨x, s⟩ (rfl | rfl | rfl)
            exacts [by rw [hg]; rfl, (γ x).source, (γ x).target]
          Under.homMk (TopCat.ofHom ⟨Quot.lift (fun p ↦ γ p.1 p.2)
              fun p q hpq ↦ (h p hpq.1).trans (h q hpq.2).symm, continuous_quot_lift _
                (Path.continuous_uncurry_iff.2 g.right.hom.continuous)⟩)
            (by ext ⟨⟩; exact (γ X.pt).source)
        left_inv _ := by ext q; induction q using Quot.ind; rfl
        right_inv _ := rfl }
    homEquiv_naturality_left_symm _ _ := by ext q; induction q using Quot.ind; rfl
    homEquiv_naturality_right _ _ := rfl }

def iteratedLoop : ℕ → (PointedTopCat.{u} ⥤ PointedTopCat.{u})
  | 0 => 𝟭 _
  | n + 1 => loop ⋙ iteratedLoop n

def iteratedSuspension : ℕ → (PointedTopCat.{u} ⥤ PointedTopCat.{u})
  | 0 => 𝟭 _
  | n + 1 => iteratedSuspension n ⋙ suspension

def iteratedSuspensionLoopAdjunction : (n : ℕ) → iteratedSuspension.{u} n ⊣ iteratedLoop.{u} n
  | 0 => .id
  | n + 1 => (iteratedSuspensionLoopAdjunction n).comp suspensionLoopAdjunction

def suspensionMap (n : ℕ) : iteratedLoop.{u} n ⟶ suspension ⋙ iteratedLoop (n + 1) :=
  (Functor.leftUnitor _).inv ≫ Functor.whiskerRight suspensionLoopAdjunction.unit _ ≫
    (Functor.associator _ _ _).hom

def stabilization (n : ℕ) :
    iteratedSuspension.{u} n ⋙ iteratedLoop n ⟶ iteratedSuspension (n + 1) ⋙ iteratedLoop (n + 1) :=
  Functor.whiskerLeft _ (suspensionMap n) ≫ (Functor.associator _ _ _).inv

noncomputable def qSpace (X : PointedTopCat.{u}) : PointedTopCat.{u} :=
  let F := Functor.ofSequence (fun n ↦ (stabilization n).app X) ⋙ Under.forget _
  of (colimit F).carrier (colimit.ι F 0 X.pt)

def loopCommIso : (k : ℕ) → loop.{u} ⋙ iteratedLoop k ≅ iteratedLoop k ⋙ loop
  | 0 => Functor.rightUnitor _ ≪≫ (Functor.leftUnitor _).symm
  | k + 1 => Functor.isoWhiskerLeft loop (loopCommIso k) ≪≫ (Functor.associator _ _ _).symm

structure LoopSequence (n : ℕ∞) where
  obj : {i : ℕ // (i : ℕ∞) ≤ n} → PointedTopCat.{u}
  iso (i : ℕ) (h : ((i + 1 : ℕ) : ℕ∞) ≤ n) :
    obj ⟨i, le_trans (by exact_mod_cast i.le_succ) h⟩ ≅ loop.obj (obj ⟨i + 1, h⟩)

namespace LoopSequence

variable {n : ℕ∞}

@[ext]
structure Hom (Y Y' : LoopSequence.{u} n) where
  app : ∀ i, Y.obj i ⟶ Y'.obj i
  comm (i : ℕ) (h) : app _ ≫ (Y'.iso i h).hom = (Y.iso i h).hom ≫ loop.map (app ⟨i + 1, h⟩)

instance : Category (LoopSequence.{u} n) where
  Hom := Hom
  id _ := ⟨fun _ ↦ 𝟙 _, fun _ _ ↦ by
    rw [Category.id_comp, CategoryTheory.Functor.map_id, Category.comp_id]⟩
  comp f g := ⟨fun i ↦ f.app i ≫ g.app i, fun i h ↦ by
    rw [Category.assoc, g.comm, reassoc_of% (f.comm i h), Functor.map_comp]⟩
  id_comp f := Hom.ext (funext fun _ ↦ Category.id_comp _)
  comp_id f := Hom.ext (funext fun _ ↦ Category.comp_id _)
  assoc f g h := Hom.ext (funext fun _ ↦ Category.assoc _ _ _)

def forget (n : ℕ∞) : LoopSequence.{u} n ⥤ PointedTopCat.{u} where
  obj Y := Y.obj ⟨0, Nat.cast_zero (R := ℕ∞) ▸ zero_le⟩
  map f := f.app _

def top (m : ℕ) : LoopSequence.{u} m ⥤ PointedTopCat.{u} where
  obj Y := Y.obj ⟨m, le_rfl⟩
  map f := f.app _

def iterated (m : ℕ) : PointedTopCat.{u} ⥤ LoopSequence.{u} m :=
  have e (i : ℕ) (h : ((i + 1 : ℕ) : ℕ∞) ≤ m) :
      iteratedLoop (m - i) ≅ iteratedLoop (m - (i + 1)) ⋙ loop :=
    eqToIso (congrArg iteratedLoop (show m - i = m - (i + 1) + 1 by
      have : i + 1 ≤ m := by exact_mod_cast h
      omega)) ≪≫ loopCommIso (m - (i + 1))
  { obj Y := ⟨fun i ↦ (iteratedLoop (m - i.1)).obj Y, fun i h ↦ (e i h).app Y⟩
    map f := ⟨fun i ↦ (iteratedLoop (m - i.1)).map f, fun i h ↦ (e i h).hom.naturality f⟩
    map_id Y := Hom.ext (funext fun _ ↦ CategoryTheory.Functor.map_id _ _)
    map_comp f g := Hom.ext (funext fun _ ↦ CategoryTheory.Functor.map_comp _ _ _) }

end LoopSequence

def IsIteratedLoopSpace (n : ℕ∞) (X : PointedTopCat.{u}) : Prop :=
  (LoopSequence.forget n).essImage X

def IsIteratedLoopMap (n : ℕ∞) {X Y : PointedTopCat.{u}} (f : X ⟶ Y) : Prop :=
  (LoopSequence.forget n).mapArrow.essImage (Arrow.mk f)

def freeLoopSequence (m : ℕ) : PointedTopCat.{u} ⥤ LoopSequence.{u} m :=
  iteratedSuspension m ⋙ LoopSequence.iterated m

def loopSuspensionMonad (n : ℕ) : Monad PointedTopCat.{u} :=
  (iteratedSuspensionLoopAdjunction n).toMonad

def LoopSequence.toAlgebra (m : ℕ) : LoopSequence.{u} m ⥤ (loopSuspensionMonad.{u} m).Algebra :=
  LoopSequence.top m ⋙ Monad.comparison (iteratedSuspensionLoopAdjunction m)

end PointedTopCat
