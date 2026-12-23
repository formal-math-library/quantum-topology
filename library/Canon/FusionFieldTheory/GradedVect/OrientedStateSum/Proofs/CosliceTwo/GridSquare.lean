/-
Squares in one direction with a degenerate side are triangles.
-/
import Canon.Bridge.Proofs.HigherCat.SegalSpace
import Canon.CobordismLow.Powers.Proofs.Cotensor
import Canon.FusionFieldTheory.GradedVect.Proofs.LaxCoslice.UnderCartesian

/-!
# Squares with a degenerate side

A square in the middle direction of a fibrant three-fold target is two triangles glued along their
diagonal, since two monotone maps into `[1]` are comparable at every pair of vertices. If the side
of the square at the end of the second factor is degenerate, one triangle is degenerate, so the
square is the other triangle, that is a pair of composable edges.

## Main definitions

* `FusionFieldTheory.CosliceTwo.grid`: products of a diagram with two shapes that differ in the
  middle direction.
* `FusionFieldTheory.CosliceTwo.collapse`: the collapse of a side of a square.

## Main results

* `FusionFieldTheory.CosliceTwo.isHomotopyPullback_collapse`: squares with a degenerate side are
  triangles.
* `FusionFieldTheory.CosliceTwo.isHomotopyPullback_collapse_edges`: and so composable pairs.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen
open Canon.GammaSpace (shape shapeMap homSpaces)

noncomputable section

namespace FusionFieldTheory.CosliceTwo

/-- Multi-indices varying in the middle direction. -/
abbrev midLine (a c : SimplexCategory) : SimplexCategory ⥤ (Fin 3 → SimplexCategory) :=
  sliceFunctor 1 ![a, ⦋0⦌, c]

/-- A map of multi-indices with another middle component. -/
def replaceMid {a c x y : SimplexCategory} {l : Fin 3 → SimplexCategory}
    (u : l ⟶ (midLine a c).obj x) (t : l 1 ⟶ y) : l ⟶ (midLine a c).obj y
  | 0 => u 0
  | 1 => t
  | 2 => u 2

/-- Maps into a line agree when their three components do. -/
theorem midLine_hom_ext {a c x : SimplexCategory} {l : Fin 3 → SimplexCategory}
    {u u' : l ⟶ (midLine a c).obj x} (h₀ : u 0 = u' 0) (h₁ : u 1 = u' 1) (h₂ : u 2 = u' 2) :
    u = u' :=
  funext fun
    | 0 => h₀
    | 1 => h₁
    | 2 => h₂

/-- The pairs of maps into two simplices. -/
def mapPairs (x y : SimplexCategory) : SimplexCategoryᵒᵖ ⥤ Type where
  obj m := (m.unop ⟶ x) × (m.unop ⟶ y)
  map g := ↾fun s ↦ (g.unop ≫ s.1, g.unop ≫ s.2)

/-- Maps of pairs read off the second map. -/
def shear {m x y : SimplexCategory} (τ : m ⟶ x) (σ : m ⟶ y) :
    mapPairs ⦋0⦌ m ⟶ mapPairs x y where
  app _ := ↾fun s ↦ (s.2 ≫ τ, s.2 ≫ σ)
  naturality {_ _} g := by
    ext s
    exact Prod.ext (Category.assoc g.unop s.2 τ) (Category.assoc g.unop s.2 σ)

/-- Maps to a point are equal. -/
theorem hom_zero_ext {m : SimplexCategory} (f g : m ⟶ ⦋0⦌) : f = g :=
  SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ ↦
    Subsingleton.elim (α := Fin 1) _ _))

/-- A triangle read as a pair of maps. -/
def collapsePoint {m : SimplexCategory} (s b : m ⟶ ⦋1⦌) : m ⟶ ⦋2⦌ :=
  SimplexCategory.Hom.mk ⟨fun t ↦ (⟨max (2 * (b t : Fin 2).val) (s t : Fin 2).val,
      max_lt (by have h : (b t : Fin 2).val < 2 := (b t : Fin 2).isLt; omega)
        (lt_trans (s t : Fin 2).isLt (by decide : 2 < 3))⟩ : Fin 3),
    fun _ _ h ↦ max_le_max (Nat.mul_le_mul_left 2 (b.toOrderHom.monotone h))
      (s.toOrderHom.monotone h)⟩

/-- **The collapse of the side of a square at the end of the second factor.** -/
def collapse : mapPairs ⦋1⦌ ⦋1⦌ ⟶ mapPairs ⦋0⦌ ⦋2⦌ where
  app m := ↾fun s ↦ (SimplexCategory.const m.unop ⦋0⦌ 0, collapsePoint s.1 s.2)
  naturality {_ _} g := by
    ext s
    exact Prod.ext (hom_zero_ext _ _) rfl

/-- The side of a square at the end of the second factor. -/
def endSide : mapPairs ⦋1⦌ ⦋0⦌ ⟶ mapPairs ⦋1⦌ ⦋1⦌ where
  app m := ↾fun s ↦ (s.1, s.2 ≫ SimplexCategory.δ 0)
  naturality {_ _} g := by
    ext s
    exact Prod.ext rfl (Category.assoc g.unop s.2 _)

/-- The side of a square at the start of the second factor. -/
def startSide : mapPairs ⦋1⦌ ⦋0⦌ ⟶ mapPairs ⦋1⦌ ⦋1⦌ where
  app m := ↾fun s ↦ (s.1, s.2 ≫ SimplexCategory.δ 1)
  naturality {_ _} g := by
    ext s
    exact Prod.ext rfl (Category.assoc g.unop s.2 _)

/-- The side of a square at the end of the first factor. -/
def lastSide : mapPairs ⦋0⦌ ⦋1⦌ ⟶ mapPairs ⦋1⦌ ⦋1⦌ :=
  shear (SimplexCategory.const ⦋1⦌ ⦋1⦌ 1) (𝟙 _)

/-- An edge of the first factor as one of the second. -/
def edgeSwap : mapPairs ⦋1⦌ ⦋0⦌ ⟶ mapPairs ⦋0⦌ ⦋1⦌ where
  app _ := ↾fun s ↦ (s.2, s.1)

/-- A map of the middle direction of the second factor. -/
abbrev along {x y : SimplexCategory} (g : x ⟶ y) : mapPairs ⦋0⦌ x ⟶ mapPairs ⦋0⦌ y :=
  shear (SimplexCategory.const _ _ 0) g

/-- Maps read off the second map compose. -/
theorem along_comp_shear {n m x y : SimplexCategory} (δ : n ⟶ m) (τ : m ⟶ x) (σ : m ⟶ y) :
    along δ ≫ shear τ σ = shear (δ ≫ τ) (δ ≫ σ) := by
  ext l s
  exact Prod.ext (Category.assoc s.2 δ τ) (Category.assoc s.2 δ σ)

/-- The two triangles of a square, collapsed. -/
theorem shear_comp_collapse (τ σ : (⦋2⦌ : SimplexCategory) ⟶ ⦋1⦌) :
    shear τ σ ≫ collapse = along (collapsePoint τ σ) := by
  ext l s
  exact Prod.ext (hom_zero_ext _ _) rfl

/-- An edge of the second factor as one of the first. -/
abbrev edgeBack : mapPairs ⦋0⦌ ⦋1⦌ ⟶ mapPairs ⦋1⦌ ⦋0⦌ :=
  shear (𝟙 _) (SimplexCategory.const _ _ 0)

/-- The collapse undoes the triangle through the start of the first factor. -/
theorem triangle_comp_collapse :
    shear (SimplexCategory.σ (1 : Fin 2)) (SimplexCategory.σ 0) ≫ collapse = 𝟙 _ := by
  rw [shear_comp_collapse, show collapsePoint (SimplexCategory.σ (1 : Fin 2))
    (SimplexCategory.σ 0) = 𝟙 _ by ext i : 3; fin_cases i <;> rfl]
  ext l s
  exact Prod.ext (hom_zero_ext _ _) (Category.comp_id s.2)

/-- The other triangle collapses to the diagonal. -/
theorem otherTriangle_comp_collapse :
    shear (SimplexCategory.σ (0 : Fin 2)) (SimplexCategory.σ 1) ≫ collapse =
      along (SimplexCategory.σ 1) ≫ along (SimplexCategory.δ (1 : Fin 3)) := by
  rw [shear_comp_collapse, show collapsePoint (SimplexCategory.σ (0 : Fin 2))
    (SimplexCategory.σ 1) = SimplexCategory.σ 1 ≫ SimplexCategory.δ 1 by
      ext i : 3; fin_cases i <;> rfl]
  ext l s
  exact Prod.ext (hom_zero_ext _ _) (Category.assoc s.2 _ _).symm

/-- Maps of the second factor compose. -/
theorem along_comp {x y z : SimplexCategory} (f : x ⟶ y) (g : y ⟶ z) :
    along f ≫ along g = along (f ≫ g) := by
  rw [along_comp_shear]
  ext l s
  exact Prod.ext (hom_zero_ext _ _) rfl

/-- The identity of the second factor. -/
theorem along_id (x : SimplexCategory) : along (𝟙 x) = 𝟙 _ := by
  ext l s
  exact Prod.ext (hom_zero_ext _ _) (Category.comp_id s.2)

/-- Two monotone maps into `[1]` are comparable. -/
theorem comparable {m : SimplexCategory} (s b : m ⟶ ⦋1⦌) :
    (∀ t, (b t : Fin 2).val ≤ (s t : Fin 2).val) ∨
      ∀ t, (s t : Fin 2).val ≤ (b t : Fin 2).val := by
  by_contra! h
  obtain ⟨⟨i, hi⟩, j, hj⟩ := h
  have h1 : (b i : Fin 2).val < 2 := (b i : Fin 2).isLt
  have h2 : (s j : Fin 2).val < 2 := (s j : Fin 2).isLt
  rcases le_total i j with h | h
  · have h3 : (b i : Fin 2).val ≤ (b j : Fin 2).val := b.toOrderHom.monotone h
    omega
  · have h3 : (s j : Fin 2).val ≤ (s i : Fin 2).val := s.toOrderHom.monotone h
    omega

/-- A pair of maps into `[1]` whose second is below the first lies on a triangle. -/
theorem collapsePoint_spec {m : SimplexCategory} (s b : m ⟶ ⦋1⦌)
    (h : ∀ t, (b t : Fin 2).val ≤ (s t : Fin 2).val) :
    collapsePoint s b ≫ SimplexCategory.σ (1 : Fin 2) = s ∧
      collapsePoint s b ≫ SimplexCategory.σ (0 : Fin 2) = b := by
  have key : ∀ (i j : Fin 2) (p : max (2 * j.val) i.val < 3), j.val ≤ i.val →
      Fin.predAbove (1 : Fin 2) (⟨max (2 * j.val) i.val, p⟩ : Fin 3) = i ∧
        Fin.predAbove (0 : Fin 2) (⟨max (2 * j.val) i.val, p⟩ : Fin 3) = j := by
    decide
  exact ⟨SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun t ↦
      (key (s t) (b t) _ (h t)).1)),
    SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun t ↦ (key (s t) (b t) _ (h t)).2))⟩

/-- Maps into `[2]` agree when their two degeneracies do. -/
theorem hom_two_ext {m : SimplexCategory} {f g : m ⟶ ⦋2⦌}
    (h₀ : f ≫ SimplexCategory.σ (0 : Fin 2) = g ≫ SimplexCategory.σ 0)
    (h₁ : f ≫ SimplexCategory.σ (1 : Fin 2) = g ≫ SimplexCategory.σ 1) : f = g := by
  have key : ∀ i j : Fin 3, Fin.predAbove (0 : Fin 2) i = Fin.predAbove 0 j →
      Fin.predAbove (1 : Fin 2) i = Fin.predAbove 1 j → i = j := by decide
  exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun t ↦ key (f t) (g t)
    (ConcreteCategory.congr_hom h₀ t) (ConcreteCategory.congr_hom h₁ t)))

/-- The two triangles meet in the diagonal. -/
theorem eq_diagonal {m : SimplexCategory} {f g : m ⟶ ⦋2⦌}
    (h₁ : f ≫ SimplexCategory.σ (1 : Fin 2) = g ≫ SimplexCategory.σ 0)
    (h₀ : f ≫ SimplexCategory.σ (0 : Fin 2) = g ≫ SimplexCategory.σ 1) :
    (f ≫ SimplexCategory.σ (1 : Fin 2)) ≫ SimplexCategory.δ (1 : Fin 3) = f ∧
      (f ≫ SimplexCategory.σ (1 : Fin 2)) ≫ SimplexCategory.δ (1 : Fin 3) = g := by
  have key : ∀ i j : Fin 3, Fin.predAbove (1 : Fin 2) i = Fin.predAbove 0 j →
      Fin.predAbove (0 : Fin 2) i = Fin.predAbove 1 j →
        (1 : Fin 3).succAbove (Fin.predAbove (1 : Fin 2) i) = i ∧
          (1 : Fin 3).succAbove (Fin.predAbove (1 : Fin 2) i) = j := by decide
  have h : ∀ t, _ := fun t ↦ key (f t) (g t)
    (ConcreteCategory.congr_hom h₁ t) (ConcreteCategory.congr_hom h₀ t)
  exact ⟨SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun t ↦ (h t).1)),
    SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun t ↦ (h t).2))⟩

variable (P : Canon.GammaSpace.{0} 3) (a' c' a c : SimplexCategory)

/-- The product of a diagram with two shapes with given entries in the middle direction. -/
abbrev grid (x y : SimplexCategory) : Canon.GammaSpace.{0} 3 :=
  (P ⊗ shape ((midLine a' c').obj x)) ⊗ shape ((midLine a c).obj y)

/-- The pair of middle components of two maps into lines. -/
abbrev midPair {x y : SimplexCategory} {l : Fin 3 → SimplexCategory}
    (u : l ⟶ (midLine a' c').obj x) (v : l ⟶ (midLine a c).obj y) :
    (mapPairs x y).obj (op (l 1)) :=
  (u 1, v 1)

/-- The map of products of shapes of a map of pairs. -/
def reindex {x y x' y' : SimplexCategory} (f : mapPairs x y ⟶ mapPairs x' y') :
    grid P a' c' a c x y ⟶ grid P a' c' a c x' y' where
  app p :=
    { app := fun q ↦ ↾fun z ↦
        ((z.1.1, replaceMid z.1.2 (f.app _ (midPair a' c' a c z.1.2 z.2)).1),
          replaceMid z.2 (f.app _ (midPair a' c' a c z.1.2 z.2)).2) }
  naturality p p' g := by
    refine SSet.hom_ext fun q ↦ ?_
    ext ⟨⟨z, u⟩, v⟩
    have h := ConcreteCategory.congr_hom (f.naturality (g.2.unop 1).op) (midPair a' c' a c u v)
    refine Prod.ext (Prod.ext rfl (midLine_hom_ext rfl ?_ rfl)) (midLine_hom_ext rfl ?_ rfl)
    · exact congrArg Prod.fst h
    · exact congrArg Prod.snd h

/-- Maps of products of shapes compose as the maps of pairs. -/
theorem reindex_comp {x y x' y' x'' y'' : SimplexCategory} (f : mapPairs x y ⟶ mapPairs x' y')
    (g : mapPairs x' y' ⟶ mapPairs x'' y'') :
    reindex P a' c' a c (f ≫ g) = reindex P a' c' a c f ≫ reindex P a' c' a c g := by
  refine NatTrans.ext (funext fun p ↦ SSet.hom_ext fun q ↦ ?_)
  ext ⟨⟨z, u⟩, v⟩
  exact Prod.ext (Prod.ext rfl (midLine_hom_ext rfl rfl rfl)) (midLine_hom_ext rfl rfl rfl)

/-- The identity of pairs. -/
theorem reindex_id (x y : SimplexCategory) : reindex P a' c' a c (𝟙 (mapPairs x y)) = 𝟙 _ := by
  refine NatTrans.ext (funext fun p ↦ SSet.hom_ext fun q ↦ ?_)
  ext ⟨⟨z, u⟩, v⟩
  exact Prod.ext (Prod.ext rfl (midLine_hom_ext rfl rfl rfl)) (midLine_hom_ext rfl rfl rfl)

/-- Maps of the second factor are maps of its shapes. -/
theorem reindex_along {x y : SimplexCategory} (g : x ⟶ y) :
    reindex P a' c' a c (along g) = _ ◁ shapeMap ((midLine a c).map g) := by
  refine NatTrans.ext (funext fun p ↦ SSet.hom_ext fun q ↦ ?_)
  ext ⟨⟨z, u⟩, v⟩
  refine Prod.ext (Prod.ext rfl (midLine_hom_ext rfl (hom_zero_ext _ _) rfl))
    (midLine_hom_ext ?_ rfl ?_)
  · exact (Category.comp_id (v 0)).symm
  · exact (Category.comp_id (v 2)).symm

/-- An edge of the first factor is one of the second. -/
theorem isIso_reindex_edgeSwap : IsIso (reindex P a' c' a c edgeSwap) := by
  refine ⟨reindex P a' c' a c edgeBack, ?_, ?_⟩ <;> rw [← reindex_comp, ← reindex_id] <;>
    congr 1 <;> ext l s
  · exact Prod.ext (Category.comp_id s.1) (hom_zero_ext _ _)
  · exact Prod.ext (hom_zero_ext _ _) (Category.comp_id s.2)

/-- **A square is two triangles along its diagonal.** -/
theorem isPushout_triangles :
    IsPushout (reindex P a' c' a c (along (SimplexCategory.δ (1 : Fin 3))))
      (reindex P a' c' a c (along (SimplexCategory.δ (1 : Fin 3))))
      (reindex P a' c' a c (shear (SimplexCategory.σ (1 : Fin 2)) (SimplexCategory.σ 0)))
      (reindex P a' c' a c (shear (SimplexCategory.σ (0 : Fin 2)) (SimplexCategory.σ 1))) := by
  refine IsPushout.of_forall_isPushout_app fun p ↦ IsPushout.of_forall_isPushout_app fun q ↦ ?_
  have : Mono (((reindex P a' c' a c
      (shear (SimplexCategory.σ (1 : Fin 2)) (SimplexCategory.σ 0))).app p).app q) := by
    rw [mono_iff_injective]
    rintro ⟨⟨z, u⟩, v⟩ ⟨⟨z', u'⟩, v'⟩ h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    obtain ⟨hz, hu⟩ := Prod.ext_iff.1 h1
    exact Prod.ext (Prod.ext hz
        (midLine_hom_ext (congrFun hu 0) (hom_zero_ext _ _) (congrFun hu 2)))
      (midLine_hom_ext (congrFun h2 0) (hom_two_ext (congrFun h2 1) (congrFun hu 1))
        (congrFun h2 2))
  refine Limits.Types.isPushout_of_isPullback_of_mono' ((Limits.Types.isPullback_iff _ _ _ _).2
    ⟨?_, ?_, ?_⟩) ?_ ?_
  · ext ⟨⟨z, u⟩, v⟩
    refine Prod.ext (Prod.ext rfl (midLine_hom_ext rfl ?_ rfl)) (midLine_hom_ext rfl ?_ rfl)
    all_goals
      refine (Category.assoc (v 1) _ _).trans ((congrArg (v 1 ≫ ·) ?_).trans
        (Category.assoc (v 1) _ _).symm)
      ext i : 3; fin_cases i <;> rfl
  · rintro ⟨⟨z, u⟩, v⟩ ⟨⟨z', u'⟩, v'⟩ ⟨h, -⟩
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    obtain ⟨hz, hu⟩ := Prod.ext_iff.1 h1
    exact Prod.ext (Prod.ext hz
        (midLine_hom_ext (congrFun hu 0) (hom_zero_ext _ _) (congrFun hu 2)))
      (midLine_hom_ext (congrFun h2 0)
        ((cancel_mono (SimplexCategory.δ (1 : Fin 3))).1 (congrFun h2 1)) (congrFun h2 2))
  · rintro ⟨⟨z, u⟩, v⟩ ⟨⟨z', u'⟩, v'⟩ h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    obtain ⟨hz, hu⟩ := Prod.ext_iff.1 h1
    obtain ⟨d, d'⟩ := eq_diagonal (congrFun hu 1) (congrFun h2 1)
    refine ⟨((z, u), replaceMid v ((v 1 : _ ⟶ ⦋2⦌) ≫ SimplexCategory.σ (1 : Fin 2))), ?_, ?_⟩
    · exact Prod.ext (Prod.ext rfl (midLine_hom_ext rfl (hom_zero_ext _ _) rfl))
        (midLine_hom_ext rfl d rfl)
    · exact Prod.ext (Prod.ext hz (midLine_hom_ext (congrFun hu 0) (hom_zero_ext _ _)
        (congrFun hu 2))) (midLine_hom_ext (congrFun h2 0) d' (congrFun h2 2))
  · refine Set.eq_univ_of_forall ?_
    rintro ⟨⟨z, u⟩, v⟩
    rcases comparable (u 1) (v 1) with h | h
    · exact .inl ⟨((z, replaceMid u (SimplexCategory.const _ ⦋0⦌ 0)),
        replaceMid v (collapsePoint (u 1) (v 1))), Prod.ext (Prod.ext rfl
          (midLine_hom_ext rfl (collapsePoint_spec _ _ h).1 rfl))
        (midLine_hom_ext rfl (collapsePoint_spec _ _ h).2 rfl)⟩
    · exact .inr ⟨((z, replaceMid u (SimplexCategory.const _ ⦋0⦌ 0)),
        replaceMid v (collapsePoint (v 1) (u 1))), Prod.ext (Prod.ext rfl
          (midLine_hom_ext rfl (collapsePoint_spec _ _ h).2 rfl))
        (midLine_hom_ext rfl (collapsePoint_spec _ _ h).1 rfl)⟩
  · rintro ⟨⟨z, u⟩, v⟩ ⟨⟨z', u'⟩, v'⟩ - - h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    obtain ⟨hz, hu⟩ := Prod.ext_iff.1 h1
    exact Prod.ext (Prod.ext hz
        (midLine_hom_ext (congrFun hu 0) (hom_zero_ext _ _) (congrFun hu 2)))
      (midLine_hom_ext (congrFun h2 0) (hom_two_ext (congrFun hu 1) (congrFun h2 1))
        (congrFun h2 2))

variable {P a' c' a c} {Z : Canon.GammaSpace.{0} 3}

/-- Restriction of maps out of products of shapes along a map of pairs. -/
abbrev pre (Z : Canon.GammaSpace.{0} 3) {x y x' y' : SimplexCategory}
    (f : mapPairs x y ⟶ mapPairs x' y') :
    Canon.mapSpace (grid P a' c' a c x' y') Z ⟶ Canon.mapSpace (grid P a' c' a c x y) Z :=
  Canon.mapSpace.precomp (reindex P a' c' a c f) Z

/-- Restrictions compose. -/
theorem pre_comp {x y x' y' x'' y'' : SimplexCategory} (f : mapPairs x y ⟶ mapPairs x' y')
    (g : mapPairs x' y' ⟶ mapPairs x'' y'') :
    (pre Z (f ≫ g) : Canon.mapSpace (grid P a' c' a c x'' y'') Z ⟶ _) = pre Z g ≫ pre Z f := by
  rw [pre, reindex_comp, Canon.mapSpace.precomp_comp]

/-- The identity restricts to the identity. -/
theorem pre_id (x y : SimplexCategory) :
    (pre Z (𝟙 (mapPairs x y)) : Canon.mapSpace (grid P a' c' a c x y) Z ⟶ _) = 𝟙 _ := by
  rw [pre, reindex_id, Canon.mapSpace.precomp_id]

variable (hZ : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace) (hZ' : Canon.IsInjectivelyFibrant Z)

include hZ hZ'

/-- **A triangle is a composable pair.** -/
theorem isHomotopyPullback_triangle :
    IsHomotopyPullback
      (pre (P := P) (a' := a') (c' := c') (a := a) (c := c) Z
        (along (SimplexCategory.δ (2 : Fin 3))))
      (pre Z (along (SimplexCategory.δ (0 : Fin 3))))
      (pre Z (along (SimplexCategory.δ (0 : Fin 2))))
      (pre Z (along (SimplexCategory.δ (1 : Fin 2)))) := by
  have h : IsSegalSpace ((midLine a c).op ⋙
      homSpaces (P ⊗ shape ((midLine a' c').obj ⦋0⦌)) Z) :=
    Bridge.isSegalSpace_of_canon (Canon.GammaSpace.isCompleteSegalSpace_direction_homSpaces
      hZ hZ' _ 1 ![a, ⦋0⦌, c]).toIsSegalSpace
  have e : ∀ {x y : SimplexCategory} (g : x ⟶ y),
      ((midLine a c).op ⋙ homSpaces (P ⊗ shape ((midLine a' c').obj ⦋0⦌)) Z).map g.op =
        pre Z (along g) :=
    fun g ↦ congrArg (Canon.mapSpace.precomp · Z) (reindex_along P a' c' a c g).symm
  have h2 := h.isHomotopyPullback_segal (m := 1) (n := 1) (N := 2) rfl
  rw [e, e, e, e,
    show SimplexCategory.subinterval (n := 2) 0 1 (by omega) = SimplexCategory.δ (2 : Fin 3) by
      ext i : 3; fin_cases i <;> rfl,
    show SimplexCategory.subinterval (n := 2) 1 1 (by omega) = SimplexCategory.δ (0 : Fin 3) by
      ext i : 3; fin_cases i <;> rfl,
    show SimplexCategory.const ⦋0⦌ ⦋1⦌ (Fin.last 1) = SimplexCategory.δ (0 : Fin 2) by
      ext i : 3; fin_cases i; rfl,
    show SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = SimplexCategory.δ (1 : Fin 2) by
      ext i : 3; fin_cases i; rfl] at h2
  exact h2

/-- **A square with a degenerate side is a triangle.** -/
theorem isHomotopyPullback_collapse :
    IsHomotopyPullback
      (pre (P := P) (a' := a') (c' := c') (a := a) (c := c) Z collapse)
      (pre Z (along (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2)))
      (pre Z endSide)
      (pre Z (edgeSwap ≫ along (SimplexCategory.σ 0))) := by
  have (X : Canon.GammaSpace.{0} 3) : SSet.KanComplex (Canon.mapSpace X Z) :=
    Canon.mapSpace.kanComplex hZ'
  have hid : SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) = 𝟙 ⦋1⦌ := by
    ext i : 3; fin_cases i <;> rfl
  have : Mono (reindex P a' c' a c (along (SimplexCategory.δ (1 : Fin 3)))) :=
    mono_of_mono_fac (show _ ≫ reindex P a' c' a c (along (SimplexCategory.σ (1 : Fin 2))) =
      𝟙 _ by rw [← reindex_comp, along_comp, hid, along_id, reindex_id])
  have : Fibration (pre (P := P) (a' := a') (c' := c') (a := a) (c := c) Z
      (along (SimplexCategory.δ (1 : Fin 3)))) := Canon.mapSpace.fibration_precomp _ hZ'
  have hP := (isHomotopyPullback_flip_iff _ _ _ _).1
    (isHomotopyPullback_of_isPullback_of_fibration
      (Canon.mapSpace.isPullback_precomp (isPushout_triangles P a' c' a c) Z))
  -- the triangle off the diagonal is degenerate on it
  have hQ : IsHomotopyPullback (pre (P := P) (a' := a') (c' := c') (a := a) (c := c) Z
      (along (SimplexCategory.δ (1 : Fin 3)))) (pre Z collapse)
      (pre Z (along (SimplexCategory.σ (1 : Fin 2))))
      (pre Z (shear (SimplexCategory.σ (0 : Fin 2)) (SimplexCategory.σ 1))) := by
    refine (hP.paste_iff ?_).1 ?_
    · rw [← pre_comp, ← pre_comp, otherTriangle_comp_collapse]
    · rw [← pre_comp, ← pre_comp, triangle_comp_collapse, pre_id, along_comp, hid, along_id,
        pre_id]
      exact (isHomotopyPullback_flip_iff _ _ _ _).1 (isHomotopyPullback_id_left _)
  -- a triangle with a degenerate last edge is an edge
  have hS : IsHomotopyPullback (pre (P := P) (a' := a') (c' := c') (a := a) (c := c) Z
      (along (SimplexCategory.δ (0 : Fin 2)))) (pre Z (along (SimplexCategory.σ (1 : Fin 2))))
      (pre Z (along (SimplexCategory.σ (0 : Fin 1))))
      (pre Z (along (SimplexCategory.δ (0 : Fin 3)))) := by
    refine (((isHomotopyPullback_flip_iff _ _ _ _).1
      (isHomotopyPullback_triangle hZ hZ')).paste_iff ?_).1 ?_
    · rw [← pre_comp, ← pre_comp, along_comp, along_comp]
      refine congrArg (fun φ ↦ pre Z (along φ)) ?_
      ext i : 3; fin_cases i <;> rfl
    · rw [← pre_comp, ← pre_comp, along_comp, along_comp,
        show SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.σ (0 : Fin 1) = 𝟙 _ from
          hom_zero_ext _ _,
        show SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) = 𝟙 _ by
          ext i : 3; fin_cases i <;> rfl, along_id, along_id, pre_id, pre_id]
      exact (isHomotopyPullback_flip_iff _ _ _ _).1 (isHomotopyPullback_id_left _)
  have h := (((isHomotopyPullback_flip_iff _ _ _ _).1 hS).paste_iff
    ((isHomotopyPullback_flip_iff _ _ _ _).1 hQ).w).2 ((isHomotopyPullback_flip_iff _ _ _ _).1 hQ)
  rw [← pre_comp, ← pre_comp, along_comp, along_comp_shear] at h
  have := isIso_reindex_edgeSwap P a' c' a c
  have : IsIso (pre (P := P) (a' := a') (c' := c') (a := a) (c := c) Z edgeSwap) :=
    (Canon.mapSpace.isoOfIso (asIso (reindex P a' c' a c edgeSwap)).symm Z).isIso_hom
  refine h.of_isIso (𝟙 _) (𝟙 _) (𝟙 _) (pre Z edgeSwap) (by simp) ?_ ?_ ?_
  · rw [Category.comp_id, Category.id_comp]
    refine congrArg (fun φ ↦ pre Z (along φ)) ?_
    ext i : 3; fin_cases i; rfl
  · rw [← pre_comp, Category.id_comp]
    refine congrArg (pre Z) ?_
    ext l s
    refine Prod.ext ((congrArg (s.1 ≫ ·) (by ext i : 3; fin_cases i <;> rfl)).trans
      (Category.comp_id s.1)) (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
      (funext fun t ↦ ?_)))
    exact (by decide : ∀ (i : Fin 2) (j : Fin 1),
      (1 : Fin 2).predAbove ((0 : Fin 3).succAbove i) = (0 : Fin 2).succAbove j) _ _
  · rw [Category.id_comp, pre_comp]

/-- **A square with a degenerate side is the composable pair of its two other sides off it.** -/
theorem isHomotopyPullback_collapse_edges :
    IsHomotopyPullback
      (pre (P := P) (a' := a') (c' := c') (a := a) (c := c) Z (startSide ≫ collapse))
      (pre Z (lastSide ≫ collapse))
      (pre Z (shear (SimplexCategory.δ 0) (𝟙 _)))
      (pre Z (along (SimplexCategory.δ 1))) := by
  have := isIso_reindex_edgeSwap P a' c' a c
  have : IsIso (pre (P := P) (a' := a') (c' := c') (a := a) (c := c) Z edgeSwap) :=
    (Canon.mapSpace.isoOfIso (asIso (reindex P a' c' a c edgeSwap)).symm Z).isIso_hom
  refine (isHomotopyPullback_triangle hZ hZ').of_isIso (𝟙 _) (pre Z edgeSwap) (𝟙 _) (𝟙 _)
    ?_ ?_ ?_ (by simp)
  · rw [Category.id_comp, ← pre_comp]
    refine congrArg (pre Z) ?_
    ext l s
    refine Prod.ext (hom_zero_ext _ _) (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
      (funext fun t ↦ ?_)))
    exact (by decide : ∀ (i : Fin 2) (j : Fin 1) (h : max (2 * ((1 : Fin 2).succAbove j).val)
      i.val < 3), (2 : Fin 3).succAbove i = ⟨_, h⟩) _ _ _
  · rw [Category.comp_id, Category.id_comp]
    refine congrArg (pre Z) ?_
    ext l s
    refine Prod.ext (hom_zero_ext _ _) (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
      (funext fun t ↦ ?_)))
    exact (by decide : ∀ (i : Fin 2) (h : max (2 * i.val) (1 : Fin 2).val < 3),
      (0 : Fin 3).succAbove i = ⟨_, h⟩) _ _
  · rw [Category.comp_id, ← pre_comp]
    refine congrArg (pre Z) ?_
    ext l s
    exact Prod.ext (hom_zero_ext _ _) rfl

end FusionFieldTheory.CosliceTwo
