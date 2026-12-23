/-
Endomorphisms of unit objects of braided tensor categories identified by central algebras.
-/
import Canon.Lemmas.BraidedDualizability.UnitEndTransfer

/-!
# Identified endomorphisms of units travel through products, composites and equivalences

Two pairs of morphisms are identified by a central algebra when the central functor has the
same value on them.

* `BraidedDualizability.composite_map_middle`: in a composite the middle category acts on the
  unit through either factor with the same result.
* `BraidedDualizability.functor_map_unit_composite_congr`: a composite identifies what its
  factors identify through a chain of endomorphisms of the middle unit.
* `BraidedDualizability.functor_map_unit_product_congr_left_left`,
  `BraidedDualizability.functor_map_unit_product_congr_right_right`: a product identifies what a
  factor identifies on one side.
* `BraidedDualizability.eq_of_regular`: the regular central algebra identifies an endomorphism
  of the unit only with itself.
-/

namespace BraidedDualizability

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor TensorCat

open Functor.LaxMonoidal Functor.OplaxMonoidal

open scoped MonoidalLeftAction MonoidalRightAction

universe u

section Monoidal

variable {E : Type*} [Category E] [MonoidalCategory E]

/-- Endomorphisms of a unit object commute. -/
theorem unit_comp_comm (a b : 𝟙_ E ⟶ 𝟙_ E) : a ≫ b = b ≫ a := by
  rw [← cancel_epi (ρ_ (𝟙_ E)).hom]
  calc (ρ_ (𝟙_ E)).hom ≫ a ≫ b = a ▷ 𝟙_ E ≫ 𝟙_ E ◁ b ≫ (ρ_ (𝟙_ E)).hom := by
        rw [← rightUnitor_naturality_assoc, ← unitors_equal, leftUnitor_naturality]
    _ = 𝟙_ E ◁ b ≫ a ▷ 𝟙_ E ≫ (ρ_ (𝟙_ E)).hom := by rw [← whisker_exchange_assoc]
    _ = (ρ_ (𝟙_ E)).hom ≫ b ≫ a := by
        rw [rightUnitor_naturality, ← unitors_equal, leftUnitor_naturality_assoc]

/-- Two endomorphisms of an object isomorphic to the unit that correspond under an automorphism
are equal. -/
theorem eq_of_comp_iso {X : E} (e : X ≅ 𝟙_ E) {a b : X ⟶ X} (j : X ≅ X)
    (h : a ≫ j.hom = j.hom ≫ b) : a = b := by
  have hc : j.hom ≫ b = b ≫ j.hom := by
    have := unit_comp_comm (e.inv ≫ j.hom ≫ e.hom) (e.inv ≫ b ≫ e.hom)
    simpa [cancel_epi, cancel_mono] using this
  exact (cancel_mono j.hom).1 (h.trans hc)

end Monoidal

variable {k : Type u} [Field k]

section Units

variable {C₁ C₂ P R : Type*} [Category C₁] [Category C₂] [Category P] [Category R]
  [MonoidalCategory C₁] [MonoidalCategory C₂] [MonoidalCategory P]
  {E : Type*} [Category E] [MonoidalCategory E]

/-- Equal values at pure objects give equal values at the endomorphisms of the units, in the
first place. -/
theorem map_unitEndMap_left_congr {F : P × R ⥤ Center E} (V : C₁ × C₂ ⥤ P) [V.Monoidal]
    {s t : 𝟙_ (C₁ × C₂) ⟶ 𝟙_ (C₁ × C₂)} {r r' : R} {a a' : r ⟶ r'}
    (h : (F.map (Prod.mkHom (V.map s) a)).f = (F.map (Prod.mkHom (V.map t) a')).f) :
    (F.map (Prod.mkHom (unitEndMap V s) a)).f = (F.map (Prod.mkHom (unitEndMap V t) a')).f := by
  have e : ∀ (u : 𝟙_ (C₁ × C₂) ⟶ 𝟙_ (C₁ × C₂)) (b : r ⟶ r'), Prod.mkHom (unitEndMap V u) b =
      Prod.mkHom (ε V) (𝟙 r) ≫ Prod.mkHom (V.map u) b ≫ Prod.mkHom (η V) (𝟙 r') := fun u b => by
    ext <;> simp [unitEndMap]
  rw [e s, e t, F.map_comp, F.map_comp, F.map_comp, F.map_comp]
  change _ ≫ (F.map (Prod.mkHom (V.map s) a)).f ≫ _ = _ ≫ (F.map (Prod.mkHom (V.map t) a')).f ≫ _
  rw [h]

/-- Equal values at pure objects give equal values at the endomorphisms of the units, in the
second place. -/
theorem map_unitEndMap_right_congr {F : R × P ⥤ Center E} (V : C₁ × C₂ ⥤ P) [V.Monoidal]
    {s t : 𝟙_ (C₁ × C₂) ⟶ 𝟙_ (C₁ × C₂)} {r r' : R} {a a' : r ⟶ r'}
    (h : (F.map (Prod.mkHom a (V.map s))).f = (F.map (Prod.mkHom a' (V.map t))).f) :
    (F.map (Prod.mkHom a (unitEndMap V s))).f = (F.map (Prod.mkHom a' (unitEndMap V t))).f := by
  have e : ∀ (u : 𝟙_ (C₁ × C₂) ⟶ 𝟙_ (C₁ × C₂)) (b : r ⟶ r'), Prod.mkHom b (unitEndMap V u) =
      Prod.mkHom (𝟙 r) (ε V) ≫ Prod.mkHom b (V.map u) ≫ Prod.mkHom (𝟙 r') (η V) := fun u b => by
    ext <;> simp [unitEndMap]
  rw [e s, e t, F.map_comp, F.map_comp, F.map_comp, F.map_comp]
  change _ ≫ (F.map (Prod.mkHom a (V.map s))).f ≫ _ = _ ≫ (F.map (Prod.mkHom a' (V.map t))).f ≫ _
  rw [h]

end Units

section Product

variable {X X' XX Y Y' YY : BrTensCat k} {C : CentralAlg X Y} {C' : CentralAlg X' Y'}
  {PX : BrTensCat.Product X X' XX} {PY : BrTensCat.Product Y Y' YY} {E : CentralAlg XX YY}

/-- A product identifies on the first side what its first factor identifies there. -/
theorem functor_map_unit_product_congr_left_left (P : CentralAlg.Product C C' PX PY E)
    {a a' : 𝟙_ X.carrier ⟶ 𝟙_ X.carrier}
    (h : (C.functor.map (Prod.mkHom a (𝟙 (𝟙_ Y.bop.carrier)))).f =
      (C.functor.map (Prod.mkHom a' (𝟙 (𝟙_ Y.bop.carrier)))).f) :
    (E.functor.map (Prod.mkHom (unitEndMap PX.functor (Prod.mkHom a (𝟙 (𝟙_ X'.carrier))))
      (𝟙 (𝟙_ YY.bop.carrier)))).f =
      (E.functor.map (Prod.mkHom (unitEndMap PX.functor (Prod.mkHom a' (𝟙 (𝟙_ X'.carrier))))
        (𝟙 (𝟙_ YY.bop.carrier)))).f := by
  let p : X.carrier × Y.bop.carrier := (𝟙_ X.carrier, 𝟙_ Y.bop.carrier)
  let p' : X'.carrier × Y'.bop.carrier := (𝟙_ X'.carrier, 𝟙_ Y'.bop.carrier)
  let f : p ⟶ p := Prod.mkHom a (𝟙 (𝟙_ Y.bop.carrier))
  let g : p ⟶ p := Prod.mkHom a' (𝟙 (𝟙_ Y.bop.carrier))
  have hfg : (C.functor.map f).f = (C.functor.map g).f := h
  have ef := P.centralIso_naturality f (𝟙 p')
  have eg := P.centralIso_naturality g (𝟙 p')
  rw [hfg] at ef
  have h₁ := map_unitEndMap_left_congr PX.functor
    ((cancel_epi (P.centralIso p p').hom).1 (ef.symm.trans eg))
  have h₂ := map_unitEndMap_right_congr PY.functor h₁
  change (E.functor.map (Prod.mkHom (unitEndMap PX.functor (Prod.mkHom a (𝟙 (𝟙_ X'.carrier))))
      (unitEndMap PY.functor (𝟙 (𝟙_ (Y.bop.carrier × Y'.bop.carrier)))))).f =
    (E.functor.map (Prod.mkHom (unitEndMap PX.functor (Prod.mkHom a' (𝟙 (𝟙_ X'.carrier))))
      (unitEndMap PY.functor (𝟙 (𝟙_ (Y.bop.carrier × Y'.bop.carrier)))))).f at h₂
  erw [TensorCat.unitEndMap_id] at h₂
  exact h₂

/-- A product identifies on the second side what its second factor identifies there. -/
theorem functor_map_unit_product_congr_right_right (P : CentralAlg.Product C C' PX PY E)
    {b b' : 𝟙_ Y'.bop.carrier ⟶ 𝟙_ Y'.bop.carrier}
    (h : (C'.functor.map (Prod.mkHom (𝟙 (𝟙_ X'.carrier)) b)).f =
      (C'.functor.map (Prod.mkHom (𝟙 (𝟙_ X'.carrier)) b')).f) :
    (E.functor.map (Prod.mkHom (𝟙 (𝟙_ XX.carrier))
      ((unitEndMap PY.functor (Prod.mkHom (𝟙 (𝟙_ Y.carrier)) b)) :
        𝟙_ YY.bop.carrier ⟶ 𝟙_ YY.bop.carrier))).f =
      (E.functor.map (Prod.mkHom (𝟙 (𝟙_ XX.carrier))
        ((unitEndMap PY.functor (Prod.mkHom (𝟙 (𝟙_ Y.carrier)) b')) :
          𝟙_ YY.bop.carrier ⟶ 𝟙_ YY.bop.carrier))).f := by
  let p : X.carrier × Y.bop.carrier := (𝟙_ X.carrier, 𝟙_ Y.bop.carrier)
  let p' : X'.carrier × Y'.bop.carrier := (𝟙_ X'.carrier, 𝟙_ Y'.bop.carrier)
  let f : p' ⟶ p' := Prod.mkHom (𝟙 (𝟙_ X'.carrier)) b
  let g : p' ⟶ p' := Prod.mkHom (𝟙 (𝟙_ X'.carrier)) b'
  have hfg : (C'.functor.map f).f = (C'.functor.map g).f := h
  have ef := P.centralIso_naturality (𝟙 p) f
  have eg := P.centralIso_naturality (𝟙 p) g
  rw [hfg] at ef
  have h₁ := map_unitEndMap_left_congr PX.functor
    ((cancel_epi (P.centralIso p p').hom).1 (ef.symm.trans eg))
  have h₂ := map_unitEndMap_right_congr PY.functor h₁
  change (E.functor.map (Prod.mkHom (unitEndMap PX.functor (𝟙 (𝟙_ (X.carrier × X'.carrier))))
      (unitEndMap PY.functor (Prod.mkHom (𝟙 (𝟙_ Y.bop.carrier)) b)))).f =
    (E.functor.map (Prod.mkHom (unitEndMap PX.functor (𝟙 (𝟙_ (X.carrier × X'.carrier))))
      (unitEndMap PY.functor (Prod.mkHom (𝟙 (𝟙_ Y.bop.carrier)) b')))).f at h₂
  erw [TensorCat.unitEndMap_id] at h₂
  exact h₂

end Product

section Composite

attribute [local instance] endofunctorMonoidalCategory sectLMonoidal sectRMonoidal
attribute [local instance] CentralAlg.leftAction CentralAlg.rightAction
  CentralAlg.Composite.monoidal

variable {A B X : BrTensCat k} {C : CentralAlg A B} {D : CentralAlg B X} {E : CentralAlg A X}

/-- In a composite an endomorphism of the middle unit acts on the product of the units of the
factors through either factor with the same result. -/
theorem composite_map_middle (c : CentralAlg.Composite C D E) (w : 𝟙_ B.carrier ⟶ 𝟙_ B.carrier) :
    (c.balanced.functor.map (C.functor.map
        (Prod.mkHom (𝟙 (𝟙_ A.carrier)) (w : 𝟙_ B.bop.carrier ⟶ 𝟙_ B.bop.carrier))).f).app
        (D.functor.obj (𝟙_ B.carrier, 𝟙_ X.bop.carrier)).1 =
      (c.balanced.functor.obj (C.functor.obj (𝟙_ A.carrier, 𝟙_ B.bop.carrier)).1).map
        (D.functor.map (Prod.mkHom w (𝟙 (𝟙_ X.bop.carrier)))).f := by
  let m : C.carrier := (C.functor.obj (𝟙_ A.carrier, 𝟙_ B.bop.carrier)).1
  let n : D.carrier := (D.functor.obj (𝟙_ B.carrier, 𝟙_ X.bop.carrier)).1
  let φ : m ⟶ m := (C.functor.map
    (Prod.mkHom (𝟙 (𝟙_ A.carrier)) (w : 𝟙_ B.bop.carrier ⟶ 𝟙_ B.bop.carrier))).f
  let ψ : n ⟶ n := (D.functor.map (Prod.mkHom w (𝟙 (𝟙_ X.bop.carrier)))).f
  obtain ⟨eC⟩ : Nonempty (m ≅ 𝟙_ C.carrier) :=
    ⟨(Functor.Monoidal.εIso (C.functor ⋙ Center.forget C.carrier)).symm⟩
  obtain ⟨eD⟩ : Nonempty (n ≅ 𝟙_ D.carrier) :=
    ⟨(Functor.Monoidal.εIso (D.functor ⋙ Center.forget D.carrier)).symm⟩
  let l : m ⊗ m ≅ m := whiskerRightIso eC m ≪≫ λ_ m
  let r : n ⊗ n ≅ n := whiskerLeftIso n eD ≪≫ ρ_ n
  have hl : m ◁ φ ≫ l.hom = l.hom ≫ φ := by
    simp only [l, Iso.trans_hom, whiskerRightIso_hom, Category.assoc]
    rw [← leftUnitor_naturality, whisker_exchange_assoc]
  have hr : ψ ▷ n ≫ r.hom = r.hom ≫ ψ := by
    simp only [r, Iso.trans_hom, whiskerLeftIso_hom, Category.assoc]
    rw [← rightUnitor_naturality, whisker_exchange_assoc]
  have h : (c.balanced.functor.map (m ◁ φ)).app n ≫
        (c.balanced.balancing m (𝟙_ B.carrier) n).hom =
      (c.balanced.balancing m (𝟙_ B.carrier) n).hom ≫ (c.balanced.functor.obj m).map (ψ ▷ n) := by
    have h := c.balanced.balancing_naturality (𝟙 m) w (𝟙 n)
    rw [MonoidalRightAction.id_actionHom, MonoidalLeftAction.actionHom_id,
      CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, NatTrans.id_app,
      Category.id_comp, Category.id_comp] at h
    exact h
  let L := (c.balanced.functor.flip.obj n).mapIso l
  let R := (c.balanced.functor.obj m).mapIso r
  refine eq_of_comp_iso ((c.centralIso.app (𝟙_ A.carrier, 𝟙_ X.bop.carrier)) ≪≫
    (Functor.Monoidal.εIso (E.functor ⋙ Center.forget E.carrier)).symm)
    (L.symm ≪≫ c.balanced.balancing m (𝟙_ B.carrier) n ≪≫ R) ?_
  have hL : (c.balanced.functor.map (m ◁ φ)).app n ≫ L.hom =
      L.hom ≫ (c.balanced.functor.map φ).app n := by
    change (c.balanced.functor.flip.obj n).map _ ≫ _ = _ ≫ (c.balanced.functor.flip.obj n).map _
    simp only [L, Functor.mapIso_hom, ← Functor.map_comp, hl]
  have hR : (c.balanced.functor.obj m).map (ψ ▷ n) ≫ R.hom =
      R.hom ≫ (c.balanced.functor.obj m).map ψ := by
    simp only [R, Functor.mapIso_hom, ← Functor.map_comp, hr]
  change (c.balanced.functor.map φ).app n ≫ L.inv ≫
      (c.balanced.balancing m (𝟙_ B.carrier) n).hom ≫ R.hom =
    (L.inv ≫ (c.balanced.balancing m (𝟙_ B.carrier) n).hom ≫ R.hom) ≫
      (c.balanced.functor.obj m).map ψ
  rw [← cancel_epi L.hom, ← reassoc_of% hL, Iso.hom_inv_id_assoc]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  exact ((Category.assoc _ _ _).symm.trans (congrArg (fun t => t ≫ R.hom) h)).trans
    ((Category.assoc _ _ _).trans
      ((congrArg (fun t => (c.balanced.balancing m (𝟙_ B.carrier) n).hom ≫ t) hR).trans
        (Category.assoc _ _ _).symm))

/-- A composite of `C` and `D` identifies `s` with `q` when `C` carries `s` to `w₁` in the
middle, `D` identifies `w₁` with `w₂`, `C` identifies `w₂` with `w₃` and `D` carries `w₃` to
`q`. -/
theorem functor_map_unit_composite_congr (c : CentralAlg.Composite C D E)
    {s : 𝟙_ A.carrier ⟶ 𝟙_ A.carrier} {w₁ w₂ w₃ : 𝟙_ B.carrier ⟶ 𝟙_ B.carrier}
    {q : 𝟙_ X.bop.carrier ⟶ 𝟙_ X.bop.carrier}
    (h₁ : (C.functor.map (Prod.mkHom s (𝟙 (𝟙_ B.bop.carrier)))).f =
      (C.functor.map
        (Prod.mkHom (𝟙 (𝟙_ A.carrier)) (w₁ : 𝟙_ B.bop.carrier ⟶ 𝟙_ B.bop.carrier))).f)
    (h₂ : (D.functor.map (Prod.mkHom w₁ (𝟙 (𝟙_ X.bop.carrier)))).f =
      (D.functor.map (Prod.mkHom w₂ (𝟙 (𝟙_ X.bop.carrier)))).f)
    (h₃ : (C.functor.map
        (Prod.mkHom (𝟙 (𝟙_ A.carrier)) (w₂ : 𝟙_ B.bop.carrier ⟶ 𝟙_ B.bop.carrier))).f =
      (C.functor.map
        (Prod.mkHom (𝟙 (𝟙_ A.carrier)) (w₃ : 𝟙_ B.bop.carrier ⟶ 𝟙_ B.bop.carrier))).f)
    (h₄ : (D.functor.map (Prod.mkHom w₃ (𝟙 (𝟙_ X.bop.carrier)))).f =
      (D.functor.map (Prod.mkHom (𝟙 (𝟙_ B.carrier)) q)).f) :
    (E.functor.map (Prod.mkHom s (𝟙 (𝟙_ X.bop.carrier)))).f =
      (E.functor.map (Prod.mkHom (𝟙 (𝟙_ A.carrier)) q)).f := by
  let m : C.carrier := (C.functor.obj (𝟙_ A.carrier, 𝟙_ B.bop.carrier)).1
  let n : D.carrier := (D.functor.obj (𝟙_ B.carrier, 𝟙_ X.bop.carrier)).1
  have key : (c.balanced.functor.map
        (C.functor.map (Prod.mkHom s (𝟙 (𝟙_ B.bop.carrier)))).f).app n =
      (c.balanced.functor.obj m).map
        (D.functor.map (Prod.mkHom (𝟙 (𝟙_ B.carrier)) q)).f := by
    rw [h₁, composite_map_middle c w₁, h₂, ← composite_map_middle c w₂, h₃,
      composite_map_middle c w₃, h₄]
  have e := c.centralIso.hom.naturality
    (Prod.mkHom s (𝟙 (𝟙_ X.bop.carrier)) : (𝟙_ A.carrier, 𝟙_ X.bop.carrier) ⟶
      (𝟙_ A.carrier, 𝟙_ X.bop.carrier))
  have e' := c.centralIso.hom.naturality
    (Prod.mkHom (𝟙 (𝟙_ A.carrier)) q : (𝟙_ A.carrier, 𝟙_ X.bop.carrier) ⟶
      (𝟙_ A.carrier, 𝟙_ X.bop.carrier))
  refine (cancel_epi (c.centralIso.hom.app (𝟙_ A.carrier, 𝟙_ X.bop.carrier))).1
    (e.symm.trans (Eq.trans ?_ e'))
  refine congrArg (fun t => t ≫ _) ?_
  change (c.balanced.functor.map (C.left.map s).f).app _ ≫
      (c.balanced.functor.obj m).map (D.right.map (𝟙 (𝟙_ X.bop.carrier))).f =
    (c.balanced.functor.map (C.left.map (𝟙 (𝟙_ A.carrier))).f).app _ ≫
      (c.balanced.functor.obj m).map (D.right.map q).f
  have hs : (C.left.map (𝟙 (𝟙_ A.carrier))).f = 𝟙 m := by
    rw [CategoryTheory.Functor.map_id]; rfl
  have hq : (D.right.map (𝟙 (𝟙_ X.bop.carrier))).f = 𝟙 n := by
    rw [CategoryTheory.Functor.map_id]; rfl
  rw [hs, hq]
  refine (congrArg (fun t => _ ≫ t) ((c.balanced.functor.obj m).map_id n)).trans
    ((Category.comp_id _).trans (key.trans ?_))
  refine Eq.symm ((congrArg (fun t => NatTrans.app t n ≫ _) (c.balanced.functor.map_id m)).trans ?_)
  exact Category.id_comp _

end Composite

section Regular

variable {A : BrTensCat k}

/-- The regular central algebra identifies an endomorphism of the unit only with itself. -/
theorem eq_of_regular {s q : 𝟙_ A.carrier ⟶ 𝟙_ A.carrier}
    (h : ((CentralAlg.regular A).functor.map (Prod.mkHom s (𝟙 (𝟙_ A.bop.carrier)))).f =
      ((CentralAlg.regular A).functor.map
        (Prod.mkHom (𝟙 (𝟙_ A.carrier)) (q : 𝟙_ A.bop.carrier ⟶ 𝟙_ A.bop.carrier))).f) :
    s = q := by
  rw [← regular_map_unit_left_eq_right q] at h
  change s ⊗ₘ 𝟙 (𝟙_ A.carrier) = q ⊗ₘ 𝟙 (𝟙_ A.carrier) at h
  rw [tensorHom_id, tensorHom_id] at h
  rw [← cancel_epi (ρ_ (𝟙_ A.carrier)).hom, ← rightUnitor_naturality, h, rightUnitor_naturality]

end Regular

end BraidedDualizability
