/-
Loops at the identities of a functor on disks.
-/
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.RowPaths
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.ElementMoves

/-!
# Loops at the identities

A loop at the identity of an object acts on its values. The action is natural in morphisms that
intertwine two loops, goes along isomorphisms of values, and on pairs it is the action on the two
parts.

* `FactorizationHomology.Bridge.DiskFunctor.Elements.move_id_comp_move`, `move_id_comp`: naturality.
* `DiskFunctor.Elements.move_id_inv`, `move_id_conj`: inverse loops and isomorphic values.
* `DiskFunctor.Elements.move_carried`: loops carried along a path.
* `DiskFunctor.Pairing.move_id`: loops at a pair.
-/

universe v u vC uC

open CategoryTheory InfinityCat

noncomputable section

namespace FactorizationHomology.Bridge.DiskFunctor

variable {C : Type uC} [Category.{vC} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {hC : ContinuousComp C} {P : C → Prop} {F : DiskFunctor.{v, u} hC P}

namespace Elements

section Naturality

variable {Y Z : F.Elements} (m : Y ⟶ Z)

/-- Loops at the identities that a moving morphism intertwines. -/
theorem move_id_comp_move (β : Path (𝟙 Y.base.1) (𝟙 Y.base.1)) (b : Path (Hom.base m) (Hom.base m))
    (γ : Path (𝟙 Z.base.1) (𝟙 Z.base.1)) (h : ∀ t, β t ≫ b t = Hom.base m ≫ γ t) :
    move (𝟙 Y) β ≫ move m b = m ≫ move (𝟙 Z) γ := by
  have e : Hom.base m ≫ 𝟙 _ = 𝟙 _ ≫ Hom.base m :=
    (Category.comp_id _).trans (Category.id_comp _).symm
  refine (move_comp_move (𝟙 Y) β m b (pathPrecomp hC (Hom.base m) γ e e) fun t =>
    (pathPrecomp_apply hC _ _ _ _ t).trans (h t).symm).trans ?_
  exact (move_ext ((Category.id_comp m).trans (Category.comp_id m).symm) _ _ fun _ => rfl).trans
    (comp_move m (𝟙 Z) γ).symm

/-- Loops at the identities that a morphism intertwines. -/
theorem move_id_comp (β : Path (𝟙 Y.base.1) (𝟙 Y.base.1)) (γ : Path (𝟙 Z.base.1) (𝟙 Z.base.1))
    (h : ∀ t, β t ≫ Hom.base m = Hom.base m ≫ γ t) : move (𝟙 Y) β ≫ m = m ≫ move (𝟙 Z) γ :=
  (congrArg (move (𝟙 Y) β ≫ ·) (move_refl m).symm).trans
    (move_id_comp_move m β (Path.refl _) γ h)

end Naturality

variable {Y : F.Elements} {X : {D : C // P D}} {x y : F.obj X}

/-- A loop run backwards acts by the inverse. -/
theorem move_id_inv (γ : Path (𝟙 X.1) (𝟙 X.1)) (ζ : x ≅ x)
    (h : move (𝟙 (⟨X, x⟩ : F.Elements)) γ.symm = lift ζ.hom) :
    move (𝟙 (⟨X, x⟩ : F.Elements)) γ = lift ζ.inv := by
  have h₁ : move (𝟙 (⟨X, x⟩ : F.Elements)) γ.symm ≫ lift ζ.symm.hom = 𝟙 _ := by
    rw [h, Iso.symm_hom, lift_comp_lift, ζ.hom_inv_id, lift_id]
  have h₂ : move (𝟙 (⟨X, x⟩ : F.Elements)) γ ≫ lift ζ.hom = 𝟙 _ :=
    (congrArg (fun δ => move (𝟙 (⟨X, x⟩ : F.Elements)) δ ≫ lift ζ.hom) γ.symm_symm.symm).trans
      (move_lift_inv (n := 𝟙 _) (n' := 𝟙 _) γ.symm h₁)
  have h₃ := congrArg (· ≫ lift ζ.inv) h₂
  simp only [Category.assoc, lift_comp_lift, ζ.hom_inv_id, lift_id] at h₃
  exact (Category.comp_id _).symm.trans (h₃.trans (Category.id_comp _))

/-- The action of a loop goes along isomorphisms of values. -/
theorem move_id_conj (γ : Path (𝟙 X.1) (𝟙 X.1)) (c : x ≅ y) {f : x ⟶ x} {g : y ⟶ y}
    (hf : move (𝟙 (⟨X, x⟩ : F.Elements)) γ = lift f) (h : c.hom ≫ g = f ≫ c.hom) :
    move (𝟙 (⟨X, y⟩ : F.Elements)) γ = lift g := by
  have h₁ := move_id_comp (lift c.inv : (⟨X, y⟩ : F.Elements) ⟶ ⟨X, x⟩) γ γ
    fun t => (Category.comp_id _).trans (Category.id_comp _).symm
  have h₂ := congrArg (· ≫ lift c.hom) h₁
  simp only [hf, Category.assoc, lift_comp_lift, ← h, c.inv_hom_id, lift_id,
    c.inv_hom_id_assoc] at h₂
  exact (Category.comp_id _).symm.trans h₂

/-- A loop carried along a path moves a morphism as the loop before does. -/
theorem move_carried (m : Y ⟶ ⟨X, x⟩) {f : Y.base.1 ⟶ X.1}
    (q : Path f (Hom.base (Y := ⟨X, x⟩) m)) (b : Path f f) {φ : x ⟶ x}
    (h : move m ((q.symm.trans b).trans q) = m ≫ lift φ) :
    move (move m q.symm) b = move m q.symm ≫ lift φ := by
  let n : Y ⟶ ⟨X, x⟩ := move (move m q.symm) b
  have e : move n q = m ≫ lift φ :=
    ((move_ext (move_trans m q.symm b) q q fun _ => rfl).trans
      (move_trans m (q.symm.trans b) q)).trans h
  have e' : move (move n q) q.symm = n :=
    (move_trans n q q.symm).trans ((move_congr n ⟨(Path.Homotopy.reflTransSymm q).symm⟩).trans
      (move_refl n))
  exact e'.symm.trans ((move_ext e q.symm _ fun _ => (Category.comp_id _).symm).trans
    (move_comp m (lift φ) q.symm).symm)

end Elements

open Elements

variable {X Y Z : {D : C // P D}}

/-- A loop at a pair acts by the loops of the two parts. -/
theorem Pairing.move_id (π : F.Pairing X Y Z) {x : F.obj X} {y : F.obj Y}
    (β : Path (𝟙 Z.1) (𝟙 Z.1)) (γ : Path (𝟙 X.1) (𝟙 X.1)) (δ : Path (𝟙 Y.1) (𝟙 Y.1))
    (h₁ : ∀ t, β t ≫ π.fst = π.fst ≫ γ t) (h₂ : ∀ t, β t ≫ π.snd = π.snd ≫ δ t) {f : x ⟶ x}
    {g : y ⟶ y} (hf : move (𝟙 (⟨X, x⟩ : F.Elements)) γ = lift f)
    (hg : move (𝟙 (⟨Y, y⟩ : F.Elements)) δ = lift g) :
    move (𝟙 (π.pt x y)) β = π.liftMap f g := by
  refine (π.isPairing x y).hom_ext ?_ ?_
  · exact (move_id_comp (π.proj₁ x y) β γ h₁).trans ((congrArg (_ ≫ ·) hf).trans
      (π.liftMap_proj₁ f g).symm)
  · exact (move_id_comp (π.proj₂ x y) β δ h₂).trans ((congrArg (_ ≫ ·) hg).trans
      (π.liftMap_proj₂ f g).symm)

end FactorizationHomology.Bridge.DiskFunctor

end
