import Canon.CobordismSingularities.Structured.FreeBoundaryAction
import Canon.CobordismSingularities.Structured.Suspension
import Canon.Lemmas.HigherCat.CoherentNat
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.CategoryTheory.Types.Basic

/-!
# Tests for products with the cube of looped directions, the boundary at the unit

* The product is the pushout that collapses the boundary of the cube times the diagram onto the
  boundary times the values at `⟨0⟩`.  Forgetting an action gives this product.
* With no looped direction the product is the diagram, naturally in it, and a suspended cell,
  that is its cell times the cube, is the cell.
* The product of the cube with the free diagram on a point is the pointed cell of the objects of
  the looping, and that of the free diagram on an arrow out of the unit is the pointed cell of the
  arrows out of the unit of the looping, in the first direction after the looped ones: the maps
  given by the universal point and arrow are isomorphisms.
* The product of the cube of `k` directions with the free diagram on a point has `3 ^ k + 1` points
  over the cube: the `3 ^ k` maps of the cube to itself with the unit, and the identity with the
  free point.
* Coherent maps out of the suspended free point are the objects of the looping.
* The faces of a suspended cell in the looped directions are at the unit, and the suspended point
  is not; in a target with a point at `⟨0⟩` the cells of the boundary part have equal images.
* The target of a suspended arrow is the suspended target, maps of diagrams move suspended cells by
  the map, and a group acts on them through the diagram; the sign of `O(1)` moves the suspension
  of the unit of `O(1)`.
-/

namespace CobordismSingularities.SuspensionSanity

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat

variable {n k m : ℕ}

/-- The action of the trivial group on the values of a diagram. -/
noncomputable def trivialMod
    (F : SegalGamma × (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}) :
    SegalGamma × (Fin m → SimplexCategory)ᵒᵖ ⥤ Mod SSet.{u} (𝟙_ SSet.{u}) where
  obj X := ⟨F.obj X⟩
  map f := @Mod.Hom.mk _ _ _ _ _ _ (𝟙_ SSet.{u}) _ _ _ (F.map f)
    ((isModHom_iff_smulApp (𝟙_ SSet.{u}) _ _ _).2 fun _ _ _ => rfl)
  map_id X := Mod.hom_ext _ _ (F.map_id X)
  map_comp f g := Mod.hom_ext _ _ (F.map_comp f g)

/-- Morphisms into a multi-index with only zeros are equal. -/
theorem hom_ext_of_zero {l c : Fin n → SimplexCategory} (hc : ∀ d, c d = ⦋0⦌) (f g : l ⟶ c) :
    f = g := by
  funext d
  have key : ∀ {x y : SimplexCategory}, y = ⦋0⦌ → ∀ a b : x ⟶ y, a = b := by
    rintro x y rfl a b
    exact SimplexCategory.isTerminalZero.hom_ext a b
  exact key (hc d) _ _

/-- An equality of multi-indices keeps the vertices. -/
theorem eqToHom_val {a b : Fin n → SimplexCategory} (q : a = b) (j : Fin n)
    (z : Fin ((a j).len + 1)) : (((eqToHom q : a ⟶ b) j).toOrderHom z).val = z.val := by
  subst q
  rfl

section Zero

/-- The directions after no looped one are all directions. -/
theorem lastDirection_zero (e : 0 + m = m) (j : Fin m) : lastDirection e j = j :=
  Fin.ext (Nat.zero_add _)

/-- A multi-index read in the directions after no looped one is itself. -/
def toLastDirections (e : 0 + m = m) :
    𝟭 (Fin m → SimplexCategory) ⟶ lastDirections e where
  app c := fun j => eqToHom (congrArg c (lastDirection_zero e j).symm)
  naturality c c' g := by
    funext j
    have key : ∀ (i : Fin m) (h : j = i),
        g j ≫ eqToHom (congrArg c' h) = eqToHom (congrArg c h) ≫ g i := by
      rintro i rfl
      simp
    exact key _ (lastDirection_zero e j).symm

variable (e : 0 + m = m) (A : SegalGamma × (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u})

/-- The comparison of an object of Segal's category and a multi-index with the pair whose
multi-index is read in the directions after no looped one. -/
def allDirections (X : SegalGamma × (Fin m → SimplexCategory)ᵒᵖ) :
    ((Functor.prod (𝟭 SegalGamma) (lastDirections e).op).obj X :
      SegalGamma × (Fin m → SimplexCategory)ᵒᵖ) ⟶ X :=
  Prod.mkHom (𝟙 X.1) ((toLastDirections e).app X.2.unop).op

/-- The simplex of a suspension with no looped direction, read in all directions. -/
noncomputable def zeroHom : cubeProductUnitOnBoundary e A ⟶ A where
  app X :=
    ({ app := fun Δ => ↾fun s => s.1.2 } :
      pointedProductObj (UnitPart.looped 0 (morphismIndex m 0)) (inLastDirections e A) X ⟶
        A.obj ((Functor.prod (𝟭 SegalGamma) (lastDirections e).op).obj X)) ≫
      A.map (allDirections e X)
  naturality X Y f := by
    refine NatTrans.ext (funext fun Δ => ConcreteCategory.hom_ext _ _ fun s => ?_)
    classical
    show (A.map _).app Δ (pointedProductStep _ (inLastDirections e A) f s.1.1 Δ s.1.2) =
      (A.map f).app Δ ((A.map _).app Δ s.1.2)
    rw [pointedProductStep, if_neg fun ⟨_, h, _⟩ => absurd h (Nat.not_lt_zero _)]
    simp only [inLastDirections, Functor.comp_map]
    erw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, ← A.map_comp, ← A.map_comp]
    refine congrArg (fun t => (A.map t).app Δ s.1.2) (Prod.ext ?_ ?_)
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
    · exact congrArg Quiver.Hom.op ((toLastDirections e).naturality f.2.unop).symm

/-- With no looped direction the suspension is the diagram. -/
theorem isIso_zeroHom : IsIso (zeroHom e A) := by
  have : ∀ X, IsIso ((zeroHom e A).app X) := fun X => by
    have : ∀ Δ, IsIso (((zeroHom e A).app X).app Δ) := fun Δ => by
      rw [isIso_iff_bijective]
      let g := allDirections e X
      let g' : X ⟶ (Functor.prod (𝟭 SegalGamma) (lastDirections e).op).obj X :=
        Prod.mkHom (𝟙 X.1) (Quiver.Hom.op (X := (lastDirections e).obj X.2.unop) (Y := X.2.unop)
          fun j => eqToHom (congrArg X.2.unop (lastDirection_zero e j)))
      have kv : ∀ {x y : SimplexCategory} (p : x = y) (z : Fin (x.len + 1)),
          ((eqToHom p).toOrderHom z).val = z.val := by
        rintro x y rfl z
        rfl
      have h₁ : g ≫ g' = 𝟙 ((Functor.prod (𝟭 SegalGamma) (lastDirections e).op).obj X) := by
        refine Prod.ext (Category.comp_id (𝟙 X.1)) (Quiver.Hom.unop_inj (funext fun j => ?_))
        refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x => Fin.ext ?_))
        exact (kv (congrArg X.2.unop (lastDirection_zero e j).symm) _).trans
          (kv (congrArg X.2.unop (lastDirection_zero e j)) x)
      have h₂ : g' ≫ g = 𝟙 X := by
        refine Prod.ext (Category.comp_id (𝟙 X.1)) (Quiver.Hom.unop_inj (funext fun j => ?_))
        refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x => Fin.ext ?_))
        exact (kv (congrArg X.2.unop (lastDirection_zero e j)) _).trans
          (kv (congrArg X.2.unop (lastDirection_zero e j).symm) x)
      have hg : Function.Bijective ((A.map g).app Δ) := by
        refine Function.bijective_iff_has_inverse.2 ⟨(A.map g').app Δ, fun a => ?_, fun a => ?_⟩
        · erw [← NatTrans.comp_app_apply, ← A.map_comp, h₁, A.map_id]
          rfl
        · erw [← NatTrans.comp_app_apply, ← A.map_comp, h₂, A.map_id]
          rfl
      refine ⟨fun s t h => Subtype.ext (Prod.ext
        (hom_ext_of_zero (fun d => morphismIndex_of_le (Nat.zero_le _)) _ _) (hg.1 h)), fun a => ?_⟩
      obtain ⟨b, hb⟩ := hg.2 a
      exact ⟨⟨(fun d => eqToHom (congrArg _ rfl) ≫ SimplexCategory.const _ _ 0, b),
        fun ⟨_, h, _⟩ => absurd h (Nat.not_lt_zero _)⟩, hb⟩
    exact NatIso.isIso_of_isIso_app _
  exact NatIso.isIso_of_isIso_app _

/-- Reading in all directions is natural in the diagram. -/
theorem cubeProductMap_comp_zeroHom {A' : SegalGamma × (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
    (t : A ⟶ A') : cubeProductMap e t ≫ zeroHom e A' = zeroHom e A ≫ t := by
  refine NatTrans.ext (funext fun X => NatTrans.ext (funext fun Δ => ?_))
  refine ConcreteCategory.hom_ext _ _ fun s => ?_
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app (t.naturality (allDirections e X)) Δ)
    s.1.2).symm

/-- A suspended cell read in all directions is the cell. -/
theorem zeroHom_suspensionCell (G : SSet.{u}) [GrpObj G]
    (F : SegalGamma × (Fin m → SimplexCategory)ᵒᵖ ⥤ Mod SSet.{u} G)
    (p : (F.obj (((1 : ℕ), op (zeroIndex m)) : SegalGamma × _)).X _⦋0⦌)
    (v : zeroIndex m ⟶ morphismIndex m 0)
    (s : ((pointedCellDiagram.{u} (UnitPart.looped 0 (morphismIndex m 0))).obj
      (((1 : ℕ), op (zeroIndex m)) : SegalGamma × _)) _⦋0⦌)
    (hs : s.down.1 = (v, (1 : Fin 2))) :
    ((cubeProductCell G 0 e F p ≫ zeroHom e (F ⋙ Mod.forget _)).app
      (((1 : ℕ), op (zeroIndex m)) : SegalGamma × _)).app _ s = p := by
  have h0 : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ := Subsingleton.elim _ _
  show (F.map _).hom.app _ ((F.obj _).X.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op
    ((F.map _).hom.app _ ((F.map _).hom.app _ p))) = p
  rw [h0, op_id, CategoryTheory.Functor.map_id, hs]
  show (F.map _).hom.app _ ((F.map _).hom.app _ ((F.map _).hom.app _ p)) = p
  erw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, ← Mod.comp_hom', ← Mod.comp_hom',
    ← F.map_comp, ← F.map_comp]
  refine Eq.trans (congrArg (fun t => (F.map t).hom.app _ p) (a₂ := 𝟙 _) (Prod.ext ?_ ?_)) ?_
  · refine SegalGamma.hom_ext fun t => ?_
    fin_cases t <;> rfl
  · exact Quiver.Hom.unop_inj (hom_ext_of_zero (fun _ => rfl) _ _)
  · rw [F.map_id]
    rfl

end Zero

section Universal

open scoped Classical in
/-- The image of the generator of a pointed cell under two maps. -/
theorem pointedCell_map_map {c : Fin m → SimplexCategory} (B : UnitPart c)
    {Y Z : SegalGamma × (Fin m → SimplexCategory)ᵒᵖ}
    (f : (((1 : ℕ), op c) : SegalGamma × _) ⟶ Y) (g : Y ⟶ Z)
    (v : (pointedCell B).obj (((1 : ℕ), op c) : SegalGamma × _))
    (hv : v.1 = (𝟙 c, (1 : Fin 2))) :
    ((pointedCell B).map g ((pointedCell B).map f v)).1 =
      (g.2.unop ≫ f.2.unop,
        if B.Mem (g.2.unop ≫ f.2.unop) then 0 else g.1.hom.toFun (f.1.hom.toFun (1 : Fin 2))) := by
  rw [← CategoryTheory.Functor.map_comp_apply]
  show ((f ≫ g).2.unop ≫ v.1.1,
    if B.Mem ((f ≫ g).2.unop ≫ v.1.1) then 0 else (f ≫ g).1.hom.toFun v.1.2) = _
  rw [hv]
  simp only [Category.comp_id]
  rfl

/-- The free diagram on a point, with the action of the trivial group. -/
noncomputable abbrev freePoint (m : ℕ) :
    SegalGamma × (Fin m → SimplexCategory)ᵒᵖ ⥤ Mod SSet.{u} (𝟙_ SSet.{u}) :=
  trivialMod (pointedCellDiagram (UnitPart.looped 0 (zeroIndex m)))

/-- Its point. -/
noncomputable def freePointVertex (m : ℕ) :
    ((freePoint.{u} m).obj (((1 : ℕ), op (zeroIndex m)) : SegalGamma × _)).X _⦋0⦌ :=
  ULift.up ⟨(𝟙 _, (1 : Fin 2)), fun ⟨_, h, _⟩ => absurd h (Nat.not_lt_zero _)⟩

/-- The simplices of the suspended free point in the image of the pointed cell. -/
theorem cubeProductCell_freePoint_apply (k : ℕ) (e : k + m = n)
    (X : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) (Δ : SimplexCategoryᵒᵖ)
    (s : ((pointedCellDiagram.{u}
      (UnitPart.looped k (morphismIndex n k))).obj X).obj Δ) :
    (((cubeProductCell (𝟙_ SSet.{u}) k e (freePoint.{u} m) (freePointVertex.{u} m)).app X).app
      Δ s).1.2.down.1.2 = s.down.1.2 := by
  classical
  refine (congrArg Prod.snd (pointedCell_map_map _ _ _ _ rfl)).trans ?_
  show (if _ then (0 : Fin (Nat.succ X.1)) else s.down.1.2) = s.down.1.2
  exact if_neg fun ⟨_, h, _⟩ => absurd h (Nat.not_lt_zero _)

/-- **The free object.**  The suspension of the free diagram on a point is the pointed cell of the
objects of the looping, so that theories out of it are these objects. -/
theorem isIso_cubeProductCell_freePoint (k : ℕ) (e : k + m = n) :
    IsIso (cubeProductCell (𝟙_ SSet.{u}) k e (freePoint.{u} m) (freePointVertex.{u} m)) := by
  classical
  have : ∀ X, IsIso ((cubeProductCell (𝟙_ SSet.{u}) k e (freePoint.{u} m)
      (freePointVertex.{u} m)).app X) := fun X => by
    have : ∀ Δ, IsIso (((cubeProductCell (𝟙_ SSet.{u}) k e (freePoint.{u} m)
        (freePointVertex.{u} m)).app X).app Δ) := fun Δ => by
      rw [isIso_iff_bijective]
      refine ⟨fun s t h => ?_, fun q => ?_⟩
      · have h1 : s.down.1.1 ≫ 𝟙 _ = t.down.1.1 ≫ 𝟙 _ := congrArg (fun q => q.1.1) h
        have h2 := ((cubeProductCell_freePoint_apply k e X Δ s).symm.trans
          (congrArg (fun q => q.1.2.down.1.2) h)).trans (cubeProductCell_freePoint_apply k e X Δ t)
        simp only [Category.comp_id] at h1
        exact ULift.ext _ _ (Subtype.ext (Prod.ext h1 h2))
      · rcases q with ⟨⟨χ, ⟨⟨⟨ψ, j⟩, hψ⟩⟩⟩, hq⟩
        have hj : (UnitPart.looped k (morphismIndex n k)).Mem χ → j = 0 := fun h => by
          have h2 := congrArg (fun a => (ULift.down a).1.2) (hq h)
          change (if _ then (0 : Fin (Nat.succ X.1)) else (toBasePoint X.1).hom.toFun j) = j at h2
          rw [if_neg fun ⟨_, h, _⟩ => absurd h (Nat.not_lt_zero _), toBasePoint_toFun] at h2
          exact h2.symm
        exact ⟨ULift.up ⟨(χ, j), hj⟩, Subtype.ext (Prod.ext (Category.comp_id χ)
          (ULift.ext _ _ (Subtype.ext (Prod.ext (hom_ext_of_zero (fun _ => rfl) _ _)
            (cubeProductCell_freePoint_apply k e X Δ _)))))⟩
    exact NatIso.isIso_of_isIso_app _
  exact NatIso.isIso_of_isIso_app _

/-- A segment has three maps to itself. -/
theorem natCard_segment : Nat.card ((⦋1⦌ : SimplexCategory) ⟶ ⦋1⦌) = 3 := by
  let f : ((⦋1⦌ : SimplexCategory) ⟶ ⦋1⦌) ≃ {p : Fin 2 × Fin 2 // p.1 ≤ p.2} :=
    { toFun := fun φ => ⟨(φ.toOrderHom (0 : Fin 2), φ.toOrderHom (1 : Fin 2)),
        φ.toOrderHom.monotone (Fin.zero_le (1 : Fin 2))⟩
      invFun := fun p => SimplexCategory.Hom.mk ⟨![p.1.1, p.1.2], fun a b h => by
        rcases p with ⟨⟨x, y⟩, hp⟩
        change Fin 2 at a b
        fin_cases a <;> fin_cases b <;> simp_all⟩
      left_inv := fun φ => by
        refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x => ?_))
        change Fin 2 at x
        fin_cases x <;> rfl
      right_inv := fun p => rfl }
  rw [Nat.card_congr f, Nat.card_eq_fintype_card]
  rfl

/-- A map of the cube of looped directions to itself is on the boundary unless it is the
identity. -/
theorem not_mem_looped_iff (φ : morphismIndex n k ⟶ morphismIndex n k) :
    ¬ (UnitPart.looped k (morphismIndex n k)).Mem φ ↔ φ = 𝟙 _ := by
  constructor
  · intro h
    funext d
    have key : ∀ (x : SimplexCategory) (ψ : x ⟶ x), (x = ⦋0⦌ ∨ x = ⦋1⦌ ∧
        ¬ ∃ a, ∀ y, ψ.toOrderHom y = a) → ψ = 𝟙 x := by
      rintro x ψ (rfl | ⟨rfl, hψ⟩)
      · exact SimplexCategory.isTerminalZero.hom_ext _ _
      · have hm : ψ.toOrderHom (0 : Fin 2) ≤ ψ.toOrderHom (1 : Fin 2) :=
          ψ.toOrderHom.monotone (Fin.zero_le (1 : Fin 2))
        have hne : ψ.toOrderHom (0 : Fin 2) ≠ ψ.toOrderHom (1 : Fin 2) := fun h =>
          hψ ⟨ψ.toOrderHom (0 : Fin 2), fun y => by
            change Fin 2 at y
            fin_cases y
            · rfl
            · exact h.symm⟩
        have hlt := lt_of_le_of_ne hm hne
        refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun y => ?_))
        change Fin 2 at y
        fin_cases y
        · refine Fin.ext ?_
          have h1 : (ψ.toOrderHom (0 : Fin 2)).val < (ψ.toOrderHom (1 : Fin 2)).val := hlt
          have h2 : (ψ.toOrderHom (1 : Fin 2)).val < 2 := (ψ.toOrderHom (1 : Fin 2)).isLt
          show (ψ.toOrderHom (0 : Fin 2)).val = 0
          omega
        · refine Fin.ext ?_
          have h1 : (ψ.toOrderHom (0 : Fin 2)).val < (ψ.toOrderHom (1 : Fin 2)).val := hlt
          have h2 : (ψ.toOrderHom (1 : Fin 2)).val < 2 := (ψ.toOrderHom (1 : Fin 2)).isLt
          show (ψ.toOrderHom (1 : Fin 2)).val = 1
          omega
    refine key _ (φ d) ?_
    by_cases hd : d.val < k
    · exact Or.inr ⟨morphismIndex_of_lt hd, fun ⟨a, ha⟩ => h ⟨d, hd, a, ha⟩⟩
    · exact Or.inl (morphismIndex_of_le (Nat.le_of_not_lt hd))
  · rintro rfl ⟨d, hd, a, ha⟩
    have key : ∀ (x : SimplexCategory), x = ⦋1⦌ → ∀ a : Fin (x.len + 1), ¬ ∀ y, y = a := by
      rintro x rfl a h
      exact zero_ne_one ((h (0 : Fin 2)).trans (h (1 : Fin 2)).symm)
    exact key _ (morphismIndex_of_lt hd) a ha

/-- The cube of `k` directions has `3 ^ k` maps to itself. -/
theorem natCard_cube (e : k + m = n) :
    Nat.card (morphismIndex n k ⟶ morphismIndex n k) = 3 ^ k := by
  subst e
  refine (Nat.card_pi (β := fun d => morphismIndex (k + m) k d ⟶ morphismIndex (k + m) k d)).trans
    ?_
  rw [Fin.prod_univ_add]
  have h1 : ∀ d : Fin k, Nat.card (morphismIndex (k + m) k (Fin.castAdd m d) ⟶
      morphismIndex (k + m) k (Fin.castAdd m d)) = 3 := fun d => by
    rw [morphismIndex_of_lt (show (Fin.castAdd m d).val < k from d.isLt)]
    exact natCard_segment
  have h2 : ∀ d : Fin m, Nat.card (morphismIndex (k + m) k (Fin.natAdd k d) ⟶
      morphismIndex (k + m) k (Fin.natAdd k d)) = 1 := fun d => by
    rw [morphismIndex_of_le (show k ≤ (Fin.natAdd k d).val from Nat.le_add_right k d)]
    have : Unique ((⦋0⦌ : SimplexCategory) ⟶ ⦋0⦌) :=
      ⟨⟨𝟙 _⟩, fun _ => SimplexCategory.isTerminalZero.hom_ext _ _⟩
    exact Nat.card_unique
  simp only [h1, h2, Finset.prod_const, Finset.card_univ, Fintype.card_fin, one_pow, mul_one]

/-- **The number of simplices.**  The product of the cube of `k` looped directions with the free
diagram on a point has `3 ^ k + 1` points over `⟨1⟩` and the cube itself: one over each map of the
cube to itself, the unit, and a second one over the identity alone, the only map which is constant
in no direction. -/
theorem natCard_cubeProduct (e : k + m = n) :
    Nat.card (((cubeProductUnitOnBoundary e
      (pointedCellDiagram.{u} (UnitPart.looped 0 (zeroIndex m)))).obj
        (((1 : ℕ), op (morphismIndex n k)) : SegalGamma × _)) _⦋0⦌) = 3 ^ k + 1 := by
  let X : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ := ((1 : ℕ), op (morphismIndex n k))
  let B := UnitPart.looped k (morphismIndex n k)
  have := isIso_cubeProductCell_freePoint.{u} k e
  have hb := (isIso_iff_bijective (((cubeProductCell (𝟙_ SSet.{u}) k e (freePoint.{u} m)
    (freePointVertex.{u} m)).app X).app (op ⦋0⦌))).1 inferInstance
  let f : Option (morphismIndex n k ⟶ morphismIndex n k) →
      ULift.{u} {p : (morphismIndex n k ⟶ morphismIndex n k) × Fin 2 // B.Mem p.1 → p.2 = 0} :=
    fun o => o.elim ⟨⟨(𝟙 _, 1), fun h => absurd h ((not_mem_looped_iff _).2 rfl)⟩⟩
      fun φ => ⟨⟨(φ, 0), fun _ => rfl⟩⟩
  have hf : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · rintro (_ | φ) (_ | ψ) h
      · rfl
      · exact absurd (congrArg (fun p => p.down.1.2) h) one_ne_zero
      · exact absurd (congrArg (fun p => p.down.1.2) h) zero_ne_one
      · exact congrArg some (congrArg (fun p => p.down.1.1) h)
    · rintro ⟨⟨⟨φ, j⟩, hj⟩⟩
      by_cases h : j = 0
      · subst h
        exact ⟨some φ, rfl⟩
      · obtain rfl : j = 1 := by omega
        obtain rfl := (not_mem_looped_iff φ).1 fun hm => h (hj hm)
        exact ⟨none, rfl⟩
  have : Finite (morphismIndex n k ⟶ morphismIndex n k) :=
    Nat.finite_of_card_ne_zero (natCard_cube e ▸ pow_ne_zero k three_ne_zero)
  rw [← natCard_cube e, ← Finite.card_option]
  exact (Nat.card_congr ((Equiv.ofBijective f hf).trans (Equiv.ofBijective _ hb))).symm

/-- The free diagram on an arrow out of the unit, with the action of the trivial group. -/
noncomputable abbrev freeArrow (m : ℕ) :
    SegalGamma × (Fin (m + 1) → SimplexCategory)ᵒᵖ ⥤ Mod SSet.{u} (𝟙_ SSet.{u}) :=
  trivialMod (pointedCellDiagram
    (UnitPart.outOfUnit (0 : Fin (m + 1)) (morphismIndex (m + 1) 1)))

/-- Its arrow is not at the unit. -/
theorem not_mem_freeArrow (m : ℕ) :
    ¬ (UnitPart.outOfUnit (0 : Fin (m + 1)) (morphismIndex (m + 1) 1)).Mem (𝟙 _) := by
  rintro (⟨_, h, _⟩ | h)
  · exact absurd h (Nat.not_lt_zero _)
  · exact absurd (congrArg Fin.val (h (1 : Fin 2))) one_ne_zero

/-- Its arrow. -/
noncomputable def freeArrowVertex (m : ℕ) :
    ((freeArrow.{u} m).obj (((1 : ℕ), op (morphismIndex (m + 1) 1)) : SegalGamma × _)).X _⦋0⦌ :=
  ULift.up ⟨(𝟙 _, (1 : Fin 2)), fun h => absurd h (not_mem_freeArrow m)⟩

/-- The start of the arrow is at the unit. -/
theorem isTrivialOn_freeArrowVertex (m : ℕ) :
    (UnitPart.outOfUnit (0 : Fin (m + 1)) (morphismIndex (m + 1) 1)).IsTrivialOn
      (A := Functor.curry.obj (freeArrow.{u} m ⋙ Mod.forget _)) (freeArrowVertex.{u} m) := by
  classical
  intro l φ hφ
  refine ULift.ext _ _ (Subtype.ext ?_)
  let c := morphismIndex (m + 1) 1
  let g : (((1 : ℕ), op c) : SegalGamma × _) ⟶ ((1 : ℕ), op l) := Prod.mkHom (𝟙 _) φ.op
  let z : (((1 : ℕ), op l) : SegalGamma × (Fin (m + 1) → SimplexCategory)ᵒᵖ) ⟶ ((1 : ℕ), op l) :=
    Prod.mkHom (SegalGamma.ofFun (m := 1) (m' := 1) fun _ => 0) (𝟙 _)
  refine (pointedCell_map_map _ g z _ rfl).trans ?_
  have h1 : φ ≫ 𝟙 c = φ := Category.comp_id φ
  have h2 : 𝟙 l ≫ φ = φ := Category.id_comp φ
  refine Prod.ext (h2.trans h1.symm) ?_
  exact (if_pos (h2.symm ▸ hφ)).trans (if_pos (h1.symm ▸ hφ)).symm

/-- A morphism out of the arrows is on the unit exactly when it is on the looped boundary or
starts the arrow. -/
theorem outOfUnit_iff (e : k + (m + 1) = n) {l : Fin n → SimplexCategory}
    (φ : l ⟶ morphismIndex n (k + 1)) :
    (UnitPart.outOfUnit (⟨k, by omega⟩ : Fin n) (morphismIndex n (k + 1))).Mem φ ↔
      (UnitPart.looped k (morphismIndex n k)).Mem (φ ≫ toLooped n k) ∨
        (UnitPart.outOfUnit (0 : Fin (m + 1)) (morphismIndex (m + 1) 1)).Mem
          ((lastDirections e).map φ ≫ eqToHom (lastDirections_morphismIndex e)) := by
  have hk : k < n := by omega
  have h0 : lastDirection e (0 : Fin (m + 1)) = ⟨k, hk⟩ := Fin.ext (Nat.add_zero _)
  have key : ∀ i : Fin n, i = ⟨k, hk⟩ → ((∀ x, ((φ i).toOrderHom x).val = 0) ↔
      ∀ x, ((φ ⟨k, hk⟩).toOrderHom x).val = 0) := by
    rintro i rfl
    exact Iff.rfl
  refine or_congr (looped_comp_toLooped φ).symm ?_
  constructor
  · intro h
    exact Or.inr fun x => Fin.ext ((eqToHom_val (lastDirections_morphismIndex e) 0 _).trans
      ((key _ h0).2 (fun y => congrArg Fin.val (h y)) x))
  · rintro (⟨_, h, _⟩ | h)
    · exact absurd h (Nat.not_lt_zero _)
    · exact fun x => Fin.ext ((key _ h0).1 (fun y =>
        (eqToHom_val (lastDirections_morphismIndex e) 0 _).symm.trans (congrArg Fin.val (h y) :)) x)

/-- The simplices of the suspended free arrow in the image of the pointed cell. -/
theorem cubeProductUnitCell_freeArrow_apply (k : ℕ) (e : k + (m + 1) = n)
    (X : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) (Δ : SimplexCategoryᵒᵖ)
    (s : ((pointedCellDiagram.{u}
      (UnitPart.outOfUnit (⟨k, by omega⟩ : Fin n) (morphismIndex n (k + 1)))).obj X).obj Δ) :
    (((cubeProductUnitCell (𝟙_ SSet.{u}) k e (freeArrow.{u} m) (freeArrowVertex.{u} m)
      (isTrivialOn_freeArrowVertex m)).app X).app Δ s).1.2.down.1 =
      ((lastDirections e).map s.down.1.1 ≫ eqToHom (lastDirections_morphismIndex e),
        s.down.1.2) := by
  classical
  refine (pointedCell_map_map _ _ _ _ rfl).trans (Prod.ext rfl ?_)
  show (if _ then (0 : Fin (Nat.succ X.1)) else s.down.1.2) = s.down.1.2
  split
  next h => exact (s.down.2 ((outOfUnit_iff e _).2 (Or.inr h))).symm
  next h => rfl

/-- **The free arrow.**  The suspension of the free diagram on an arrow out of the unit is the
pointed cell of the arrows out of the unit of the looping, in the direction after the looped
ones. -/
theorem isIso_cubeProductUnitCell_freeArrow (k : ℕ) (e : k + (m + 1) = n) :
    IsIso (cubeProductUnitCell (𝟙_ SSet.{u}) k e (freeArrow.{u} m) (freeArrowVertex.{u} m)
      (isTrivialOn_freeArrowVertex m)) := by
  classical
  have : ∀ X, IsIso ((cubeProductUnitCell (𝟙_ SSet.{u}) k e (freeArrow.{u} m)
      (freeArrowVertex.{u} m) (isTrivialOn_freeArrowVertex m)).app X) := fun X => by
    have : ∀ Δ, IsIso (((cubeProductUnitCell (𝟙_ SSet.{u}) k e (freeArrow.{u} m)
        (freeArrowVertex.{u} m) (isTrivialOn_freeArrowVertex m)).app X).app Δ) := fun Δ => by
      rw [isIso_iff_bijective]
      refine ⟨fun s t h => ?_, fun q => ?_⟩
      · rcases s with ⟨⟨⟨φ, j⟩, hj⟩⟩
        rcases t with ⟨⟨⟨φ', j'⟩, hj'⟩⟩
        have h1 : φ ≫ toLooped n k = φ' ≫ toLooped n k := congrArg (fun q => q.1.1) h
        have h12 := ((cubeProductUnitCell_freeArrow_apply.{u} k e X Δ
          (ULift.up.{u} ⟨(φ, j), hj⟩)).symm.trans
          (congrArg (fun q => q.1.2.down.1) h)).trans
          (cubeProductUnitCell_freeArrow_apply.{u} k e X Δ (ULift.up.{u} ⟨(φ', j'), hj'⟩))
        have h2 : (lastDirections e).map φ ≫ eqToHom (lastDirections_morphismIndex e) =
            (lastDirections e).map φ' ≫ eqToHom (lastDirections_morphismIndex e) :=
          congrArg Prod.fst h12
        have hφ : φ = φ' := by
          funext d
          by_cases hd : d.val < k
          · have := congrFun h1 d
            change φ d ≫ toLooped n k d = φ' d ≫ toLooped n k d at this
            simp only [toLooped, dif_pos hd] at this
            exact (cancel_mono _).1 this
          · obtain ⟨i, rfl⟩ : ∃ i : Fin (m + 1), lastDirection e i = d :=
              ⟨⟨d.val - k, by omega⟩, Fin.ext (by simp [lastDirection]; omega)⟩
            have := congrFun ((cancel_mono _).1 h2) i
            exact this
        have h3 : j = j' := congrArg Prod.snd h12
        subst hφ h3
        rfl
      · rcases q with ⟨⟨χ, ⟨⟨⟨ψ, j⟩, hψ⟩⟩⟩, hq⟩
        change (lastDirections e).obj X.2.unop ⟶ morphismIndex (m + 1) 1 at ψ
        let φ : X.2.unop ⟶ morphismIndex n (k + 1) := fun d =>
          if hd : d.val < k then χ d ≫ eqToHom ((morphismIndex_of_lt hd).trans
            (morphismIndex_of_lt (Nat.lt_succ_of_lt hd)).symm)
          else
            eqToHom (congrArg X.2.unop (Fin.ext (show d.val = k + (d.val - k) by omega))) ≫
              ψ ⟨d.val - k, by omega⟩ ≫ eqToHom (by
                simp only [morphismIndex]
                split <;> split <;> first | rfl | omega)
        have h1 : φ ≫ toLooped n k = χ := by
          funext d
          show φ d ≫ toLooped n k d = χ d
          by_cases hd : d.val < k
          · simp only [φ, toLooped, dif_pos hd, Category.assoc, eqToHom_trans, eqToHom_refl,
              Category.comp_id]
          · have hz : morphismIndex n k d = ⦋0⦌ := morphismIndex_of_le (Nat.le_of_not_lt hd)
            have : Subsingleton (X.2.unop d ⟶ morphismIndex n k d) := by
              rw [hz]
              exact ⟨SimplexCategory.isTerminalZero.hom_ext⟩
            exact Subsingleton.elim _ _
        have h2 : (lastDirections e).map φ ≫ eqToHom (lastDirections_morphismIndex e) = ψ := by
          funext i
          refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x => Fin.ext ?_))
          refine (eqToHom_val _ _ _).trans ?_
          show ((φ (lastDirection e i)).toOrderHom x).val = _
          have hd : ¬ (lastDirection e i).val < k := fun h => by simp [lastDirection] at h
          have key : ∀ (q : Fin (m + 1)) (_ : q = i) (a : X.2.unop (lastDirection e i) =
              X.2.unop (lastDirection e q))
              (b : morphismIndex (m + 1) 1 q = morphismIndex n (k + 1) (lastDirection e i)),
              ((eqToHom a ≫ ψ q ≫ eqToHom b).toOrderHom x).val = ((ψ i).toOrderHom x).val := by
            rintro q rfl a b
            have kb : ∀ {x y : SimplexCategory} (p : x = y) (z : Fin (x.len + 1)),
                ((eqToHom p).toOrderHom z).val = z.val := by
              rintro x y rfl z
              rfl
            exact (kb b _).trans
              (congrArg (fun t => Fin.val ((ψ q).toOrderHom t)) (Fin.ext (kb a x)))
          simp only [φ, dif_neg hd]
          exact key _ (Fin.ext (by simp [lastDirection])) _ _
        have h3 : (UnitPart.outOfUnit (⟨k, by omega⟩ : Fin n) (morphismIndex n (k + 1))).Mem φ →
            j = 0 := by
          intro h
          rcases (outOfUnit_iff e φ).1 h with h | h
          · rw [h1] at h
            have := congrArg (fun a => (ULift.down a).1.2) (hq h)
            change (if _ then (0 : Fin (Nat.succ X.1)) else (toBasePoint X.1).hom.toFun j) = j
              at this
            rw [toBasePoint_toFun] at this
            simpa using this.symm
          · rw [h2] at h
            exact hψ h
        refine ⟨ULift.up ⟨(φ, j), h3⟩, ?_⟩
        exact Subtype.ext (Prod.ext h1 (ULift.ext _ _ (Subtype.ext
          ((cubeProductUnitCell_freeArrow_apply k e X Δ _).trans (Prod.ext h2 rfl)))))
    exact NatIso.isIso_of_isIso_app _
  exact NatIso.isIso_of_isIso_app _

/-- Coherent maps out of the suspended free point are the objects of the looping. -/
theorem isIso_precomp_freePoint (i : Fin n) (e : i.val + m = n)
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) :
    IsIso (coherentNat.precomp (cubeProductCell (𝟙_ SSet.{u}) i.val e (freePoint.{u} m)
        (freePointVertex.{u} m)) (Functor.uncurry.obj C) :
      coherentNat _ _ ⟶ loopObjects i C) := by
  have := isIso_cubeProductCell_freePoint.{u} (n := n) (m := m) i.val e
  refine ⟨⟨coherentNat.precomp (inv (cubeProductCell (𝟙_ SSet.{u}) i.val e (freePoint.{u} m)
    (freePointVertex.{u} m))) _, ?_, ?_⟩⟩
  · exact (coherentNat.precomp_comp _ _ _).symm.trans
      ((congrArg (fun t => coherentNat.precomp t _) (IsIso.inv_hom_id _)).trans
        (coherentNat.precomp_id _ _))
  · exact (coherentNat.precomp_comp _ _ _).symm.trans
      ((congrArg (fun t => coherentNat.precomp t _) (IsIso.hom_inv_id _)).trans
        (coherentNat.precomp_id _ _))

end Universal

section Faces

variable (e : k + m = n) (A : SegalGamma × (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u})

/-- **Boundary at the unit.**  A cell of a suspension whose morphism is the identity of the looped
cell has trivial boundary in the looped directions. -/
theorem isTrivialOn_looped
    (s : ((cubeProductUnitOnBoundary e A).obj
      (((1 : ℕ), op (morphismIndex n k)) : SegalGamma × _)) _⦋0⦌)
    (hs : s.1.1 = 𝟙 _) :
    (UnitPart.looped k (morphismIndex n k)).IsTrivialOn
      (A := Functor.curry.obj (cubeProductUnitOnBoundary e A)) s := by
  classical
  intro l φ hφ
  let v : morphismIndex n k ⟶ morphismIndex n k := s.1.1
  have hv : v = 𝟙 _ := hs
  have h1 : 𝟙 l ≫ φ ≫ v = φ ≫ v := Category.id_comp _
  have hm : (UnitPart.looped k (morphismIndex n k)).Mem (φ ≫ v) := by
    rw [hv, Category.comp_id]
    exact hφ
  refine Subtype.ext (Prod.ext h1 ?_)
  let g : (((1 : ℕ), op (morphismIndex n k)) : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) ⟶
      ((1 : ℕ), op l) := Prod.mkHom (𝟙 _) φ.op
  let z : (((1 : ℕ), op l) : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) ⟶ ((1 : ℕ), op l) :=
    Prod.mkHom (SegalGamma.ofFun (m := 1) (m' := 1) fun _ => 0) (𝟙 _)
  show pointedProductStep _ (inLastDirections e A) z (φ ≫ v) _
      (pointedProductStep _ (inLastDirections e A) g v _ s.1.2) =
    pointedProductStep _ (inLastDirections e A) g v _ s.1.2
  simp only [pointedProductStep]
  have hz : (UnitPart.looped k (morphismIndex n k)).Mem (z.2.unop ≫ φ ≫ v) :=
    (UnitPart.looped k (morphismIndex n k)).comp _ hm
  have hg : (UnitPart.looped k (morphismIndex n k)).Mem (g.2.unop ≫ v) := hm
  rw [if_pos hz, if_pos hg]
  erw [unitPoint_naturality, unitPoint_idem]
  exact unitPoint_idem _ _ _ _

/-- **Length zero in a looped direction.**  A cell of a suspension that has length `0` in one of
the looped directions comes from the unit. -/
theorem atUnit_of_length_zero {l : SegalGamma} {c : Fin n → SimplexCategory} {d : Fin n}
    (hd : d.val < k) (hc : c d = ⦋0⦌)
    (s : ((cubeProductUnitOnBoundary e A).obj ((l, op c) : SegalGamma × _)) _⦋0⦌) :
    ((cubeProductUnitOnBoundary e A).map (Prod.mkHom (toBasePoint l) (𝟙 (op c)))).app _ s = s := by
  classical
  have hmem : (UnitPart.looped k (morphismIndex n k)).Mem s.1.1 := by
    have : Subsingleton (Fin ((c d).len + 1)) := by
      rw [hc]
      exact inferInstanceAs (Subsingleton (Fin 1))
    exact ⟨d, hd, (s.1.1 d).toOrderHom 0,
      fun x => congrArg _ (Subsingleton.elim (α := Fin ((c d).len + 1)) x 0)⟩
  refine Subtype.ext (Prod.ext (Category.id_comp _) ?_)
  show pointedProductStep _ _ _ s.1.1 _ s.1.2 = s.1.2
  rw [pointedProductStep, if_pos ((UnitPart.looped k _).comp _ hmem)]
  exact (unitPoint_idem _ ((l, op c) : SegalGamma × _) _ _).trans (s.2 hmem)

/-- **The boundary part and pointed targets.**  Where `C⟨0⟩` has at most one simplex, a map out of
a suspension sends all the cells of the boundary part at a multi-index to the same one, the unit:
collapsing them would not change the maps to such `C`. -/
theorem boundary_image_eq {C : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
    (η : cubeProductUnitOnBoundary e A ⟶ C) {l : SegalGamma} {c : Fin n → SimplexCategory}
    {Δ : SimplexCategoryᵒᵖ} [Subsingleton ((C.obj (((0 : ℕ), op c) : SegalGamma × _)).obj Δ)]
    (s t : ((cubeProductUnitOnBoundary e A).obj ((l, op c) : SegalGamma × _)).obj Δ)
    (hs : (UnitPart.looped k (morphismIndex n k)).Mem s.1.1)
    (ht : (UnitPart.looped k (morphismIndex n k)).Mem t.1.1) :
    (η.app ((l, op c) : SegalGamma × _)).app Δ s =
      (η.app ((l, op c) : SegalGamma × _)).app Δ t := by
  classical
  let z : ((l, op c) : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) ⟶ (l, op c) :=
    Prod.mkHom (toBasePoint l) (𝟙 _)
  let z₁ : ((l, op c) : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) ⟶ ((0 : ℕ), op c) :=
    Prod.mkHom (SegalGamma.ofFun (m := l) (m' := (0 : ℕ)) fun _ => 0) (𝟙 _)
  let z₀ : (((0 : ℕ), op c) : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) ⟶ (l, op c) :=
    Prod.mkHom (SegalGamma.ofFun (m := (0 : ℕ)) (m' := l) fun _ => 0) (𝟙 _)
  have hz : z₁ ≫ z₀ = z := Prod.ext (SegalGamma.hom_ext fun j => by
    refine Eq.trans ?_ (toBasePoint_toFun l j).symm
    induction j using Fin.cases with
    | zero => exact (z₁ ≫ z₀).1.hom.map_point
    | succ j => exact z₀.1.hom.map_point) (Category.id_comp _)
  have key : ∀ u : ((cubeProductUnitOnBoundary e A).obj ((l, op c) : SegalGamma × _)).obj Δ,
      (UnitPart.looped k (morphismIndex n k)).Mem u.1.1 → (η.app _).app Δ u =
        (C.map z₀).app Δ ((C.map z₁).app Δ ((η.app _).app Δ u)) := by
    intro u hu
    have hfix : ((cubeProductUnitOnBoundary e A).map z).app Δ u = u := by
      refine Subtype.ext (Prod.ext (Category.id_comp _) ?_)
      show pointedProductStep _ _ _ u.1.1 _ u.1.2 = u.1.2
      rw [pointedProductStep, if_pos ((UnitPart.looped k _).comp _ hu)]
      exact (unitPoint_idem _ ((l, op c) : SegalGamma × _) _ _).trans (u.2 hu)
    refine ((congrArg ((η.app _).app Δ) hfix).symm.trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app (η.naturality z) Δ) u :)).trans ?_
    show (C.map z).app Δ _ = _
    rw [← hz, C.map_comp]
    rfl
  rw [key s hs, key t ht]
  exact congrArg _ (Subsingleton.elim _ _)

/-- The identity of the looped cell is not on its boundary. -/
theorem not_looped_id (n k : ℕ) :
    ¬ (UnitPart.looped k (morphismIndex n k)).Mem (𝟙 _) := by
  rintro ⟨d, hd, a, ha⟩
  have h1 : 0 < (morphismIndex n k d).len := by
    rw [morphismIndex_of_lt hd]
    exact Nat.one_pos
  exact Fin.ne_of_val_ne (i := (0 : Fin ((morphismIndex n k d).len + 1)))
    (j := ⟨1, Nat.succ_lt_succ h1⟩) zero_ne_one ((ha 0).trans (ha ⟨1, Nat.succ_lt_succ h1⟩).symm)

/-- The generator of the pointed cell of the objects of the looping. -/
noncomputable def loopGenerator (n k : ℕ) :
    ((pointedCellDiagram.{u} (UnitPart.looped k (morphismIndex n k))).obj
      (((1 : ℕ), op (morphismIndex n k)) : SegalGamma × _)) _⦋0⦌ :=
  ULift.up ⟨(𝟙 _, (1 : Fin 2)), fun h => absurd h (not_looped_id n k)⟩

/-- The suspended point is not at the unit. -/
theorem suspendedPoint_ne_unit (k : ℕ) (e : k + m = n) :
    ((cubeProductUnitOnBoundaryMod (𝟙_ SSet.{u}) k e (freePoint.{u} m) ⋙ Mod.forget _).map
        (Prod.mkHom (toBasePoint (1 : ℕ)) (𝟙 _))).app _
      (((cubeProductCell (𝟙_ SSet.{u}) k e (freePoint.{u} m) (freePointVertex.{u} m)).app
        (((1 : ℕ), op (morphismIndex n k)) : SegalGamma × _)).app _ (loopGenerator.{u} n k)) ≠
      ((cubeProductCell (𝟙_ SSet.{u}) k e (freePoint.{u} m) (freePointVertex.{u} m)).app
        (((1 : ℕ), op (morphismIndex n k)) : SegalGamma × _)).app _ (loopGenerator.{u} n k) := by
  classical
  intro h
  have hi := isIso_cubeProductCell_freePoint.{u} (n := n) (m := m) k e
  let z : (((1 : ℕ), op (morphismIndex n k)) : SegalGamma × _) ⟶
      ((1 : ℕ), op (morphismIndex n k)) := Prod.mkHom (toBasePoint (1 : ℕ)) (𝟙 _)
  have hz := ConcreteCategory.congr_hom (NatTrans.congr_app
    ((cubeProductCell (𝟙_ SSet.{u}) k e (freePoint.{u} m) (freePointVertex.{u} m)).naturality z)
    (op ⦋0⦌)) (loopGenerator.{u} n k)
  have hb : Function.Injective
      (((cubeProductCell (𝟙_ SSet.{u}) k e (freePoint.{u} m) (freePointVertex.{u} m)).app
        (((1 : ℕ), op (morphismIndex n k)) : SegalGamma × _)).app (op ⦋0⦌)) :=
    ((isIso_iff_bijective _).1 inferInstance).1
  have h' := congrArg (fun t => (ULift.down t).1.2) (hb (hz.trans h))
  change (if _ then (0 : Fin 2) else (toBasePoint (1 : ℕ)).hom.toFun (1 : Fin 2)) = (1 : Fin 2)
    at h'
  rw [toBasePoint_toFun, ite_self] at h'
  exact absurd (congrArg Fin.val h') zero_ne_one

end Faces

section Cells

variable (G : SSet.{u}) [GrpObj G]

/-- The last vertex of the multi-index of 1-morphisms: the target. -/
def lastVertex (m : ℕ) : zeroIndex (m + 1) ⟶ morphismIndex (m + 1) 1 :=
  fun _ => SimplexCategory.const _ _ (Fin.last _)

/-- The target of a suspended arrow is the suspended target. -/
theorem target_suspensionUnitCell (k : ℕ) (e : k + (m + 1) = n)
    (A : SegalGamma × (Fin (m + 1) → SimplexCategory)ᵒᵖ ⥤ Mod SSet.{u} G)
    (p : (A.obj (((1 : ℕ), op (morphismIndex (m + 1) 1)) : SegalGamma × _)).X _⦋0⦌)
    (hp : (UnitPart.outOfUnit (0 : Fin (m + 1)) (morphismIndex (m + 1) 1)).IsTrivialOn
      (A := Functor.curry.obj (A ⋙ Mod.forget _)) p) :
    Functor.whiskerRight (pointedCellMap (targetHom ⟨k, by omega⟩)
        (outOfUnit_comp_targetHom ⟨k, by omega⟩))
        (uliftFunctor.{u, 0} ⋙ SimplicialObject.const (Type u)) ≫
      cubeProductUnitCell G k e A p hp =
    cubeProductCell G k e A ((A.map (Prod.mkHom (𝟙 _) (lastVertex m).op :
      (((1 : ℕ), op (morphismIndex (m + 1) 1)) : SegalGamma × _) ⟶
        ((1 : ℕ), op (zeroIndex (m + 1))))).hom.app _ p) := by
  have hk : k < n := by omega
  have h1 : targetHom (⟨k, hk⟩ : Fin n) ≫ toLooped n k = 𝟙 _ := by
    funext d
    by_cases hd : d.val < k
    · refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x => Fin.ext ?_))
      have kb : ∀ {x y : SimplexCategory} (p : x = y) (z : Fin (x.len + 1)),
          ((eqToHom p).toOrderHom z).val = z.val := by
        rintro x y rfl z
        rfl
      show ((toLooped n k d).toOrderHom _).val = x.val
      simp only [toLooped, dif_pos hd]
      exact (kb _ _).trans (targetHom_ne_val (fun h => hd.ne (congrArg Fin.val h)) x)
    · have hz : morphismIndex n k d = ⦋0⦌ := morphismIndex_of_le (Nat.le_of_not_lt hd)
      have : Subsingleton (morphismIndex n k d ⟶ morphismIndex n k d) := by
        rw [hz]
        exact ⟨SimplexCategory.isTerminalZero.hom_ext⟩
      exact Subsingleton.elim _ _
  have h2 : (lastDirections e).map (targetHom (⟨k, hk⟩ : Fin n)) ≫
      eqToHom (lastDirections_morphismIndex e) =
      toZero ((lastDirections e).obj (morphismIndex n k)) ≫ lastVertex m := by
    funext i
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x => Fin.ext ?_))
    refine (eqToHom_val _ _ _).trans ?_
    cases i using Fin.cases with
    | zero =>
      have h0 : ∀ d : Fin n, d = ⟨k, hk⟩ → ∀ y,
          ((targetHom (⟨k, hk⟩ : Fin n) d).toOrderHom y).val = 1 := by
        rintro d rfl y
        exact targetHom_self_val _ y
      exact h0 _ (Fin.ext (Nat.add_zero _)) x
    | succ i =>
      have hl : morphismIndex (m + 1) 1 i.succ = ⦋0⦌ :=
        morphismIndex_of_le (Nat.succ_le_succ (Nat.zero_le _))
      have hz : ∀ {a : SimplexCategory}, a = ⦋0⦌ → ∀ z : Fin (a.len + 1), z.val = 0 := by
        rintro a rfl z
        exact Nat.lt_one_iff.1 z.isLt
      refine (hz ?_ _).trans (hz hl _).symm
      exact morphismIndex_of_le (show k + 1 ≤ k + (i.succ : ℕ) by simp)
  refine NatTrans.ext (funext fun X => NatTrans.ext (funext fun Δ => ?_))
  refine ConcreteCategory.hom_ext _ _ fun s => Subtype.ext (Prod.ext ?_ ?_)
  · show (s.down.1.1 ≫ targetHom _) ≫ toLooped n k = s.down.1.1 ≫ 𝟙 _
    rw [Category.assoc, h1]
  · refine congrArg ((A.obj _).X.map _) ?_
    show (A.map _).hom.app _ ((A.map _).hom.app _ p) =
      (A.map _).hom.app _ ((A.map _).hom.app _ ((A.map _).hom.app _ p))
    erw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply,
      ← Mod.comp_hom', ← Mod.comp_hom', ← Mod.comp_hom', ← A.map_comp, ← A.map_comp, ← A.map_comp]
    refine congrArg (fun t => (A.map t).hom.app _ p) (Prod.ext rfl ?_)
    refine Quiver.Hom.unop_inj ?_
    show (lastDirections e).map (s.down.1.1 ≫ targetHom _) ≫
        eqToHom (lastDirections_morphismIndex e) =
      ((lastDirections e).map s.down.1.1 ≫ toZero _) ≫ lastVertex m
    rw [Functor.map_comp, Category.assoc, h2, Category.assoc]

variable (k : ℕ) (e : k + m = n)
  (A : SegalGamma × (Fin m → SimplexCategory)ᵒᵖ ⥤ Mod SSet.{u} G)

/-- Forgetting the action gives the product with the cube of the underlying diagram. -/
theorem cubeProductMod_comp_forget :
    cubeProductUnitOnBoundaryMod G k e A ⋙ Mod.forget _ =
      cubeProductUnitOnBoundary e (A ⋙ Mod.forget _) :=
  cubeProductUnitOnBoundaryMod_forget G e A

/-- A map of diagrams moves a suspended cell by the map. -/
theorem cubeProductCell_map {A' : SegalGamma × (Fin m → SimplexCategory)ᵒᵖ ⥤ Mod SSet.{u} G}
    (t : A ⟶ A') (p : (A.obj (((1 : ℕ), op (zeroIndex m)) : SegalGamma × _)).X _⦋0⦌) :
    cubeProductCell G k e A p ≫ Functor.whiskerRight (cubeProductModMap G k e t) (Mod.forget _) =
      cubeProductCell G k e A' ((t.app _).hom.app _ p) := by
  refine NatTrans.ext (funext fun X => NatTrans.ext (funext fun Δ => ?_))
  refine ConcreteCategory.hom_ext _ _ fun s => ?_
  refine Subtype.ext (Prod.ext rfl ?_)
  have nat : ∀ {Y Z} (f : Y ⟶ Z) (D : SimplexCategoryᵒᵖ) a,
      (t.app Z).hom.app D ((A.map f).hom.app D a) = (A'.map f).hom.app D ((t.app Y).hom.app D a) :=
    fun f D a => ConcreteCategory.congr_hom
      (NatTrans.congr_app (congrArg Mod.Hom.hom (t.naturality f)) D) a
  exact ((NatTrans.naturality_apply _ _ _).trans (congrArg _ ((nat _ _ _).trans
    (congrArg _ (nat _ _ _)))) :)

/-- A group acts on a suspended cell through the cell: at the identity of the looped cell a
vertex `g` takes the suspended cell to the suspension of the translate. -/
theorem smul_suspensionCell (g : G _⦋0⦌)
    (p : (A.obj (((1 : ℕ), op (zeroIndex m)) : SegalGamma × _)).X _⦋0⦌)
    (s : ((pointedCellDiagram.{u} (UnitPart.looped k (morphismIndex n k))).obj
      (((1 : ℕ), op (morphismIndex n k)) : SegalGamma × _)) _⦋0⦌) :
    smulApp G ((cubeProductUnitOnBoundaryMod G k e A).obj
      (((1 : ℕ), op (morphismIndex n k)) : SegalGamma × _)).X g
        (((cubeProductCell G k e A p).app _).app _ s) =
      ((cubeProductCell G k e A (smulApp G (A.obj _).X g p)).app _).app _ s := by
  refine Subtype.ext (Prod.ext rfl ?_)
  have h0 : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ := Subsingleton.elim _ _
  show smulApp G _ g ((A.obj _).X.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op _) =
    (A.obj _).X.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op _
  rw [h0]
  simp only [op_id, CategoryTheory.Functor.map_id]
  exact (map_hom_smulApp G _ _ _ _ _).symm.trans
    (congrArg _ (map_hom_smulApp G A _ _ _ _).symm)

end Cells

section Sign

open HigherBord

/-- The simplicial group of `O(1)`. -/
noncomputable abbrev signs : SSet.{0} :=
  ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin 1) ℝ)

/-- **The action of the suspension.**  The sign of `O(1)` moves the suspension of the unit of
`O(1)`, acting on itself. -/
theorem cubeProductMod_signs_moves (k : ℕ) :
    ∃ (g : signs _⦋0⦌) (x : ((cubeProductUnitOnBoundaryMod signs k (Nat.add_zero k)
        ((Functor.const (SegalGamma × (Fin 0 → SimplexCategory)ᵒᵖ)).obj (Mod.regular signs))).obj
        (((1 : ℕ), op (morphismIndex k k)) : SegalGamma × _)).X _⦋0⦌),
      smulApp signs ((cubeProductUnitOnBoundaryMod signs k (Nat.add_zero k)
        ((Functor.const (SegalGamma × (Fin 0 → SimplexCategory)ᵒᵖ)).obj (Mod.regular signs))).obj
        (((1 : ℕ), op (morphismIndex k k)) : SegalGamma × _)).X g x ≠ x := by
  have hm : (-1 : Matrix (Fin 1) (Fin 1) ℝ) ∈ Matrix.orthogonalGroup (Fin 1) ℝ := by
    simp [Matrix.mem_orthogonalGroup_iff]
  let g : signs _⦋0⦌ := ContinuousMap.const _ ⟨-1, hm⟩
  let p : signs _⦋0⦌ := ContinuousMap.const _ 1
  refine ⟨g, ((cubeProductCell signs k (Nat.add_zero k) _ p).app _).app _ (loopGenerator k k),
    fun h => ?_⟩
  have h0 : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ := Subsingleton.elim _ _
  have h1 := congrArg (fun q => q.1.2) h
  change smulApp signs signs g (signs.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op p) =
    signs.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op p at h1
  rw [h0, op_id, CategoryTheory.Functor.map_id] at h1
  have h2 := congrArg (fun q => ((show C(ExtSimplex 0, Matrix.orthogonalGroup (Fin 1) ℝ) from q)
    (ExtSimplex.vertex 0)).1 0 0) h1
  change ((-1 : Matrix (Fin 1) (Fin 1) ℝ) * (1 : Matrix (Fin 1) (Fin 1) ℝ) :
    Matrix (Fin 1) (Fin 1) ℝ) 0 0 = (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 at h2
  norm_num at h2

end Sign


section Pushout

/-- The morphisms into the cube that lie on its boundary, as a diagram of sets. -/
def boundaryMaps (n k : ℕ) : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ ⥤ Type u where
  obj X := ULift.{u} {φ : X.2.unop ⟶ morphismIndex n k //
    (UnitPart.looped k (morphismIndex n k)).Mem φ}
  map f := ↾fun φ => ⟨⟨f.2.unop ≫ φ.down.1, (UnitPart.looped k _).comp _ φ.down.2⟩⟩
  map_id X := by
    refine ConcreteCategory.hom_ext _ _ fun φ => ?_
    exact ULift.ext _ _ (Subtype.ext (Category.id_comp φ.down.1))
  map_comp f g := by
    refine ConcreteCategory.hom_ext _ _ fun φ => ?_
    exact ULift.ext _ _ (Subtype.ext (Category.assoc g.2.unop f.2.unop φ.down.1))

/-- The morphisms into the cube, as a diagram of sets. -/
def cubeMaps (n k : ℕ) : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ ⥤ Type u where
  obj X := ULift.{u} (X.2.unop ⟶ morphismIndex n k)
  map f := ↾fun φ => ⟨f.2.unop ≫ φ.down⟩
  map_id X := by
    refine ConcreteCategory.hom_ext _ _ fun φ => ?_
    exact ULift.ext _ _ (Category.id_comp φ.down)
  map_comp f g := by
    refine ConcreteCategory.hom_ext _ _ fun φ => ?_
    exact ULift.ext _ _ (Category.assoc g.2.unop f.2.unop φ.down)

/-- The inclusion of the boundary of the cube. -/
def boundaryInclusion (n k : ℕ) : boundaryMaps.{u} n k ⟶ cubeMaps.{u} n k where
  app _ := ↾fun φ => ⟨φ.down.1⟩

/-- The map to `⟨0⟩` and the map back, at a pair of an object and a multi-index. -/
abbrev throughZero (X : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) :
    (X ⟶ (((0 : ℕ), X.2) : SegalGamma × _)) × ((((0 : ℕ), X.2) : SegalGamma × _) ⟶ X) :=
  (Prod.mkHom (SegalGamma.ofFun (m := X.1) (m' := (0 : ℕ)) fun _ => 0) (𝟙 _),
    Prod.mkHom (SegalGamma.ofFun (m := (0 : ℕ)) (m' := X.1) fun j => j.elim0) (𝟙 _))

/-- Going to `⟨0⟩` and back is the morphism to the base point. -/
theorem throughZero_comp (X : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) :
    (throughZero X).1 ≫ (throughZero X).2 = Prod.mkHom (toBasePoint X.1) (𝟙 X.2) := by
  refine Prod.ext (SegalGamma.hom_ext fun j => ?_) (Category.comp_id _)
  refine Eq.trans ?_ (toBasePoint_toFun X.1 j).symm
  induction j using Fin.cases with
  | zero => exact ((throughZero X).1 ≫ (throughZero X).2).1.hom.map_point
  | succ j => exact (throughZero X).2.1.hom.map_point

/-- Coming from `⟨0⟩` and going back is the identity. -/
theorem throughZero_comp' (X : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) :
    (throughZero X).2 ≫ (throughZero X).1 = 𝟙 (((0 : ℕ), X.2) : SegalGamma × _) := by
  refine Prod.ext (SegalGamma.hom_ext fun j => ?_) (Category.comp_id _)
  exact Subsingleton.elim (α := Fin 1) _ _

variable (F : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ ⥤ SSet.{u})

/-- The values of a diagram at `⟨0⟩`, at every object of Segal's category. -/
abbrev valueAtZero : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ ⥤ SSet.{u} :=
  Functor.prod' ((Functor.const _).obj (show SegalGamma from (0 : ℕ)))
    (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ) ⋙ F

/-- The collapse of a diagram onto its values at `⟨0⟩`. -/
def toValueAtZero : F ⟶ valueAtZero F where
  app X := F.map (throughZero X).1
  naturality X Y f := by
    refine (F.map_comp _ _).symm.trans (Eq.trans ?_ (F.map_comp _ _))
    refine congrArg F.map (Prod.ext (SegalGamma.hom_ext fun j => ?_)
      ((Category.comp_id f.2).trans (Category.id_comp f.2).symm))
    exact Subsingleton.elim (α := Fin 1) _ _

variable (e : k + m = n) (A : SegalGamma × (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u})

open scoped Classical in
/-- The collapse of the product of the cube with a diagram along the unit over the boundary. -/
noncomputable def collapseBoundary :
    (cubeMaps.{u} n k ⋙ SimplicialObject.const (Type u)) ⊗ inLastDirections e A ⟶
      cubeProductUnitOnBoundary e A where
  app X :=
    { app := fun Δ => ↾fun q => ⟨(q.1.down,
        if (UnitPart.looped k (morphismIndex n k)).Mem q.1.down then
          (unitPoint (inLastDirections e A) X).app Δ q.2 else q.2),
        fun h => by rw [if_pos h, unitPoint_idem]⟩
      naturality := fun Δ Δ' θ => ConcreteCategory.hom_ext _ _ fun q => by
        refine Subtype.ext (Prod.ext rfl ?_)
        change (if (UnitPart.looped k (morphismIndex n k)).Mem q.1.down then
            (unitPoint (inLastDirections e A) X).app Δ'
              (((inLastDirections e A).obj X).map θ q.2)
            else ((inLastDirections e A).obj X).map θ q.2) =
          ((inLastDirections e A).obj X).map θ
            (if (UnitPart.looped k (morphismIndex n k)).Mem q.1.down then
              (unitPoint (inLastDirections e A) X).app Δ q.2 else q.2)
        split <;> simp only [NatTrans.naturality_apply] }
  naturality X Y f := by
    refine NatTrans.ext (funext fun Δ => ConcreteCategory.hom_ext _ _ fun q => ?_)
    refine Subtype.ext (Prod.ext rfl ?_)
    let B := UnitPart.looped k (morphismIndex n k)
    change (if B.Mem (f.2.unop ≫ q.1.down) then
        (unitPoint (inLastDirections e A) Y).app Δ (((inLastDirections e A).map f).app Δ q.2)
        else ((inLastDirections e A).map f).app Δ q.2) =
      pointedProductStep B (inLastDirections e A) f q.1.down Δ
        (if B.Mem q.1.down then (unitPoint (inLastDirections e A) X).app Δ q.2 else q.2)
    simp only [pointedProductStep]
    by_cases h : B.Mem q.1.down
    · simp only [if_pos (B.comp f.2.unop h), if_pos h, unitPoint_naturality, unitPoint_idem]
    · rw [if_neg h]

/-- The values at `⟨0⟩` over the boundary of the cube, in the product. -/
noncomputable def fromUnit :
    (boundaryMaps.{u} n k ⋙ SimplicialObject.const (Type u)) ⊗
        valueAtZero (inLastDirections e A) ⟶ cubeProductUnitOnBoundary e A where
  app X :=
    { app := fun Δ => ↾fun q => ⟨(q.1.down.1,
        ((inLastDirections e A).map (throughZero X).2).app Δ q.2), fun _ => by
          erw [← NatTrans.comp_app_apply, ← (inLastDirections e A).map_comp]
          refine congrArg (fun t => ((inLastDirections e A).map t).app Δ q.2)
            (Prod.ext (SegalGamma.hom_ext fun j => ?_) (Category.id_comp _))
          obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
          exact toBasePoint_toFun X.1 _⟩
      naturality := fun Δ Δ' θ => ConcreteCategory.hom_ext _ _ fun q => by
        refine Subtype.ext (Prod.ext rfl ?_)
        exact (NatTrans.naturality_apply ((inLastDirections e A).map (throughZero X).2) θ q.2 :) }
  naturality X Y f := by
    refine NatTrans.ext (funext fun Δ => ConcreteCategory.hom_ext _ _ fun q => ?_)
    refine Subtype.ext (Prod.ext rfl ?_)
    classical
    let B := UnitPart.looped k (morphismIndex n k)
    let F := inLastDirections e A
    let f₀ := Prod.mkHom (𝟙 (show SegalGamma from (0 : ℕ))) f.2
    change (F.map (throughZero Y).2).app Δ ((F.map f₀).app Δ q.2) =
      pointedProductStep B F f q.1.down.1 Δ ((F.map (throughZero X).2).app Δ q.2)
    rw [pointedProductStep, if_pos (B.comp f.2.unop q.1.down.2)]
    simp only [unitPoint]
    erw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply,
      ← F.map_comp, ← F.map_comp, ← F.map_comp]
    refine congrArg (fun t => (F.map t).app Δ q.2) (Prod.ext (SegalGamma.hom_ext fun j => ?_)
      ((Category.comp_id _).trans ((Category.comp_id _).trans (Category.id_comp _)).symm))
    obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact ((f₀ ≫ (throughZero Y).2).1.hom.map_point).trans
      (((throughZero X).2 ≫ f ≫ Prod.mkHom (toBasePoint Y.1) (𝟙 Y.2)).1.hom.map_point).symm

/-- **The collapse along the unit.**  The product with the cube, at the unit on the boundary, is
the pushout of the product of the cube with the diagram and the product of the boundary with the
values at `⟨0⟩`, over the product of the boundary with the diagram. -/
theorem isPushout_cubeProduct :
    IsPushout ((boundaryMaps.{u} n k ⋙ SimplicialObject.const (Type u)) ◁
        toValueAtZero (inLastDirections e A))
      (Functor.whiskerRight (boundaryInclusion.{u} n k) (SimplicialObject.const (Type u)) ▷
        inLastDirections e A)
      (fromUnit e A) (collapseBoundary e A) := by
  classical
  refine IsPushout.of_forall_isPushout_app fun X => IsPushout.of_forall_isPushout_app fun Δ => ?_
  let F := inLastDirections e A
  let B := UnitPart.looped k (morphismIndex n k)
  have hback : ∀ a, (F.map (throughZero X).2).app Δ ((F.map (throughZero X).1).app Δ a) =
      (unitPoint F X).app Δ a := fun a => by
    erw [← NatTrans.comp_app_apply, ← F.map_comp, throughZero_comp]
    rfl
  have hto : ∀ a, (F.map (throughZero X).1).app Δ ((F.map (throughZero X).2).app Δ a) = a :=
    fun a => by
      erw [← NatTrans.comp_app_apply, ← F.map_comp, throughZero_comp', F.map_id]
      rfl
  have hr : Function.Injective (((fromUnit e A).app X).app Δ) := fun q q' h => by
    have h1 := congrArg (fun s => s.1.1) h
    have h2 := congrArg (fun s => (F.map (throughZero X).1).app Δ s.1.2) h
    change q.1.down.1 = q'.1.down.1 at h1
    change (F.map (throughZero X).1).app Δ ((F.map (throughZero X).2).app Δ q.2) =
      (F.map (throughZero X).1).app Δ ((F.map (throughZero X).2).app Δ q'.2) at h2
    exact Prod.ext (ULift.ext _ _ (Subtype.ext h1)) ((hto _).symm.trans (h2.trans (hto _)))
  have : Mono (((fromUnit e A).app X).app Δ) := (mono_iff_injective _).2 hr
  refine Limits.Types.isPushout_of_isPullback_of_mono'
    ((Limits.Types.isPullback_iff _ _ _ _).2 ⟨?_, ?_, ?_⟩) ?_ ?_
  · refine ConcreteCategory.hom_ext _ _ fun q => Subtype.ext (Prod.ext ?_ ?_)
    · rfl
    show (F.map (throughZero X).2).app Δ ((F.map (throughZero X).1).app Δ q.2) =
      if B.Mem q.1.down.1 then (unitPoint F X).app Δ q.2 else q.2
    rw [if_pos q.1.down.2]
    exact hback _
  · rintro q q' ⟨-, h⟩
    exact Prod.ext (ULift.ext _ _ (Subtype.ext (congrArg (fun s => s.1.down) h)))
      (congrArg (fun s => s.2) h)
  · intro q q' h
    have h1 : q.1.down.1 = q'.1.down := by
      have := congrArg (fun s => s.1.1) h
      exact this
    have hm : B.Mem q'.1.down := h1 ▸ q.1.down.2
    have h2 : (F.map (throughZero X).2).app Δ q.2 =
        if B.Mem q'.1.down then (unitPoint F X).app Δ q'.2 else q'.2 := congrArg (fun s => s.1.2) h
    rw [if_pos hm] at h2
    refine ⟨(⟨⟨q'.1.down, hm⟩⟩, q'.2), Prod.ext (ULift.ext _ _ (Subtype.ext h1.symm)) ?_, rfl⟩
    exact (hto _).symm.trans ((congrArg _ ((hback _).trans h2.symm)).trans (hto _))
  · refine Set.eq_univ_of_forall fun s => ?_
    by_cases h : B.Mem s.1.1
    · refine Or.inl ⟨(⟨⟨s.1.1, h⟩⟩, (F.map (throughZero X).1).app Δ s.1.2), ?_⟩
      refine Subtype.ext (Prod.ext ?_ ?_)
      · rfl
      · exact (hback _).trans (s.2 h)
    · exact Or.inr ⟨(⟨s.1.1⟩, s.1.2), Subtype.ext (Prod.ext rfl (if_neg h))⟩
  · intro q q' hq hq' h
    have hn : ∀ u : (cubeMaps.{u} n k).obj X × (F.obj X).obj Δ,
        u ∉ Set.range (fun v : (boundaryMaps.{u} n k).obj X × (F.obj X).obj Δ =>
          ((ULift.up v.1.down.1 : (cubeMaps.{u} n k).obj X), v.2)) → ¬ B.Mem u.1.down :=
      fun u hu hm => hu ⟨(⟨⟨u.1.down, hm⟩⟩, u.2), rfl⟩
    have h2 : (if B.Mem q.1.down then (unitPoint F X).app Δ q.2 else q.2) =
        if B.Mem q'.1.down then (unitPoint F X).app Δ q'.2 else q'.2 := congrArg (fun s => s.1.2) h
    rw [if_neg (hn q hq), if_neg (hn q' hq')] at h2
    exact Prod.ext (ULift.ext _ _ (congrArg (fun s => s.1.1) h :)) h2

end Pushout

end CobordismSingularities.SuspensionSanity
