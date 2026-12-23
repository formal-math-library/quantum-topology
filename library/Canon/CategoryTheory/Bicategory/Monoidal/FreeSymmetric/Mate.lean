/-
Mates of pseudonaturality squares along adjoint equivalences.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.Symmetric

/-!
# Mates of naturality squares along adjoint equivalences

For an adjoint equivalence `e : F ≌ G` of homomorphisms of bicategories, the pseudonaturality
2-cells of the inverse transformation `e.inv` are determined by those of `e.hom`: they are
their mates along the component adjunctions. `mateNatIso` is the mate, and
`Equivalence.inv_naturality_eq_mateNatIso`, `Equivalence.hom_naturality_eq_mateNatIso` are the
two instances of this fact.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

namespace CategoryTheory.Bicategory

variable {M : Type u} [Bicategory.{w, v} M]

/-- The component at `x` of the unit of an adjoint equivalence `e : F ≌ G` of homomorphisms of
bicategories: the invertible 2-cell `𝟙 ≅ e_x ≫ e•_x`. -/
def Equivalence.unitAppIso {B : Type*} [Bicategory B] {F G : B ⥤ᵖ M} (e : F ≌ G) (x : B) :
    𝟙 (F.obj x) ≅ e.hom.app x ≫ e.inv.app x where
  hom := e.unit.hom.as.app x
  inv := e.unit.inv.as.app x
  hom_inv_id := congrArg (fun m => m.as.app x) e.unit.hom_inv_id
  inv_hom_id := congrArg (fun m => m.as.app x) e.unit.inv_hom_id

/-- The component at `x` of the counit of an adjoint equivalence `e : F ≌ G` of homomorphisms
of bicategories: the invertible 2-cell `e•_x ≫ e_x ≅ 𝟙`. -/
def Equivalence.counitAppIso {B : Type*} [Bicategory B] {F G : B ⥤ᵖ M} (e : F ≌ G) (x : B) :
    e.inv.app x ≫ e.hom.app x ≅ 𝟙 (G.obj x) where
  hom := e.counit.hom.as.app x
  inv := e.counit.inv.as.app x
  hom_inv_id := congrArg (fun m => m.as.app x) e.counit.hom_inv_id
  inv_hom_id := congrArg (fun m => m.as.app x) e.counit.inv_hom_id

/-- The mate of an invertible square `n : p ≫ v ≅ u ≫ q` along equivalences `u`, `v` with
inverses `u'`, `v'`: the square `q ≫ v' ≅ u' ≫ p` obtained by pasting the counit `ε` of `u` on
one side and the unit `η'` of `v` on the other. -/
def mateNatIso {a a' b b' : M} {u : a ⟶ a'} {u' : a' ⟶ a} {v : b ⟶ b'} {v' : b' ⟶ b}
    {p : a ⟶ b} {q : a' ⟶ b'} (ε : u' ≫ u ≅ 𝟙 a') (η' : 𝟙 b ≅ v ≫ v') (n : p ≫ v ≅ u ≫ q) :
    q ≫ v' ≅ u' ≫ p :=
  (λ_ _).symm ≪≫ whiskerRightIso ε.symm _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso u' ((α_ _ _ _).symm ≪≫ whiskerRightIso n.symm v' ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso p η'.symm ≪≫ ρ_ p)

/-- A square `x : q ≫ v' ≅ u' ≫ p` that is compatible with `n : p ≫ v ≅ u ≫ q` through the
units `η`, `η'` of adjoint equivalences `u ⊣ u'`, `v ⊣ v'` is the mate of `n`. -/
theorem eq_mateNatIso {a a' b b' : M} {u : a ⟶ a'} {u' : a' ⟶ a} {v : b ⟶ b'} {v' : b' ⟶ b}
    {p : a ⟶ b} {q : a' ⟶ b'} (η : 𝟙 a ≅ u ≫ u') (ε : u' ≫ u ≅ 𝟙 a') (η' : 𝟙 b ≅ v ≫ v')
    (tri : rightZigzag η.hom ε.hom = (ρ_ u').hom ≫ (λ_ u').inv)
    (n : p ≫ v ≅ u ≫ q) (x : q ≫ v' ≅ u' ≫ p)
    (h : p ◁ η'.hom ≫ (α_ p v v').inv ≫ n.hom ▷ v' ≫ (α_ u q v').hom ≫ u ◁ x.hom ≫
        (α_ u u' p).inv = (ρ_ p).hom ≫ (λ_ p).inv ≫ η.hom ▷ p) :
    x = mateNatIso ε η' n := by
  have h' : u ◁ x.hom = (α_ u q v').inv ≫ n.inv ▷ v' ≫ (α_ p v v').hom ≫ p ◁ η'.inv ≫
      (ρ_ p).hom ≫ (λ_ p).inv ≫ η.hom ▷ p ≫ (α_ u u' p).hom := by
    rw [← cancel_mono (α_ u u' p).inv, ← cancel_epi (α_ u q v').hom,
      ← cancel_epi (n.hom ▷ v'), ← cancel_epi (α_ p v v').inv, ← cancel_epi (p ◁ η'.hom)]
    simp only [Category.assoc, h, Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc,
      hom_inv_whiskerRight_assoc, Iso.inv_hom_id_assoc, whiskerLeft_hom_inv_assoc]
  have tri' : (λ_ (u' ≫ p)).inv ≫ ε.inv ▷ (u' ≫ p) ≫ (α_ u' u (u' ≫ p)).hom ≫
      u' ◁ ((α_ u u' p).inv ≫ η.inv ▷ p ≫ (λ_ p).hom) = 𝟙 _ := by
    have t : u' ◁ η.hom ≫ (α_ u' u u').inv ≫ ε.hom ▷ u' = (ρ_ u').hom ≫ (λ_ u').inv := by
      rw [← tri]; simp [rightZigzag, bicategoricalComp]
    have t' : ε.inv ▷ u' ≫ (α_ u' u u').hom ≫ u' ◁ η.inv = (λ_ u').hom ≫ (ρ_ u').inv := by
      have := congrArg Iso.inv (Iso.ext t : whiskerLeftIso u' η ≪≫ (α_ u' u u').symm ≪≫
        whiskerRightIso ε u' = ρ_ u' ≪≫ (λ_ u').symm)
      simpa using this
    calc _ = 𝟙 _ ⊗≫ (ε.inv ▷ u' ≫ (α_ u' u u').hom ≫ u' ◁ η.inv) ▷ p ⊗≫ 𝟙 _ := by
          bicategory
      _ = _ := by rw [t']; bicategory
  apply Iso.ext
  simp only [mateNatIso, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    whiskerLeft_comp]
  calc x.hom = x.hom ≫ 𝟙 _ := (Category.comp_id _).symm
    _ = x.hom ≫ (λ_ (u' ≫ p)).inv ≫ ε.inv ▷ (u' ≫ p) ≫ (α_ u' u (u' ≫ p)).hom ≫
      u' ◁ ((α_ u u' p).inv ≫ η.inv ▷ p ≫ (λ_ p).hom) := by rw [tri']
    _ = (λ_ _).inv ≫ ε.inv ▷ (q ≫ v') ≫ (α_ _ _ _).hom ≫ u' ◁ (u ◁ x.hom) ≫
      u' ◁ ((α_ u u' p).inv ≫ η.inv ▷ p ≫ (λ_ p).hom) := by
        rw [← associator_naturality_right_assoc, ← whisker_exchange_assoc,
          ← leftUnitor_inv_naturality_assoc]
    _ = _ := by
        rw [h']
        simp

variable {B : Type*} [Bicategory B] {F G : B ⥤ᵖ M} (e : F ≌ G)

/-- The pseudonaturality 2-cells of the inverse of an adjoint equivalence of homomorphisms are
the mates of those of the equivalence. -/
theorem Equivalence.inv_naturality_eq_mateNatIso {a b : B} (f : a ⟶ b) :
    e.inv.naturality f =
      mateNatIso (e.counitAppIso a) (e.unitAppIso b) (e.hom.naturality f) := by
  refine eq_mateNatIso (e.unitAppIso a) (e.counitAppIso a) (e.unitAppIso b)
    (e.appAdjunction a).right_triangle _ _ ?_
  exact (e.unit.hom.as.naturality f).trans (Category.assoc _ _ _)

/-- The pseudonaturality 2-cells of an adjoint equivalence of homomorphisms are the mates of
those of its inverse. -/
theorem Equivalence.hom_naturality_eq_mateNatIso {a b : B} (f : a ⟶ b) :
    e.hom.naturality f =
      mateNatIso (e.unitAppIso a).symm (e.counitAppIso b).symm (e.inv.naturality f) := by
  refine eq_mateNatIso (e.counitAppIso a).symm (e.unitAppIso a).symm (e.counitAppIso b).symm
    ?_ _ _ ?_
  · have h := congrArg Iso.inv (Iso.ext (e.appAdjunction a).left_triangle :
      leftZigzagIso (e.unitAppIso a) (e.counitAppIso a) = λ_ _ ≪≫ (ρ_ _).symm)
    rw [leftZigzagIso_inv] at h
    simpa using h
  · exact (e.counit.inv.as.naturality f).trans (Category.assoc _ _ _)

end CategoryTheory.Bicategory
