import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Exact.Basic
import Mathlib.CategoryTheory.Comma.Arrow

/-!
# Homotopy groups with homotopy fibres

A category with homotopy groups and functorial homotopy fibres whose long exact sequences hold. For
two composable maps `f : X ⟶ Y` and `g : Y ⟶ Z` the braid of the three long exact sequences gives
the exact sequence
`π_k F(f) → π_k F(f ≫ g) → π_k F(g) → π_{k-1} F(f) → π_{k-1} F(f ≫ g)`.
-/

universe w v u

open CategoryTheory

namespace ComplementaryLemmas.Tower

/-- Homotopy groups `π_k`, for all integers `k`, and homotopy fibres on a category, with the long
exact sequence `π_k F(f) → π_k X → π_k Y → π_{k-1} F(f) → π_{k-1} X` of every map `f : X ⟶ Y`. -/
structure FiberTheory (C : Type u) [Category.{v} C] where
  /-- The homotopy groups. -/
  group : ℤ → C ⥤ AddCommGrpCat.{w}
  /-- The homotopy fibre of a map. -/
  fiber : Arrow C ⥤ C
  /-- The projection `F(f) ⟶ X` of the homotopy fibre of `f : X ⟶ Y`. -/
  proj : fiber ⟶ Arrow.leftFunc
  /-- The connecting homomorphism `π_k Y → π_{k'} F(f)`, for `k = 1 + k'`. -/
  boundary (k k' : ℤ) (h : 1 + k' = k) : Arrow.rightFunc ⋙ group k ⟶ fiber ⋙ group k'
  /-- Exactness of `π_k F(f) → π_k X → π_k Y`. -/
  exact_proj (k : ℤ) (a : Arrow C) :
    Function.Exact ((group k).map (proj.app a)) ((group k).map a.hom)
  /-- Exactness of `π_k X → π_k Y → π_{k-1} F(f)`. -/
  exact_boundary (k k' : ℤ) (h : 1 + k' = k) (a : Arrow C) :
    Function.Exact ((group k).map a.hom) ((boundary k k' h).app a)
  /-- Exactness of `π_k Y → π_{k-1} F(f) → π_{k-1} X`. -/
  exact_boundary_proj (k k' : ℤ) (h : 1 + k' = k) (a : Arrow C) :
    Function.Exact ((boundary k k' h).app a) ((group k').map (proj.app a))

variable {C : Type u} [Category.{v} C] (S : FiberTheory.{w} C)

/-- The homotopy fibre of an isomorphism has no homotopy. -/
theorem group_fiber_eq_zero (k : ℤ) (a : Arrow C) [IsIso a.hom]
    (x : (S.group k).obj (S.fiber.obj a)) : x = 0 := by
  have b (n : ℤ) : Function.Bijective ((S.group n).map a.hom) :=
    ConcreteCategory.bijective_of_isIso _
  have h := (S.exact_proj k a).apply_apply_eq_zero x
  obtain ⟨y, rfl⟩ := (S.exact_boundary_proj (1 + k) k rfl a x).1
    ((b k).1 (h.trans (map_zero _).symm))
  obtain ⟨z, rfl⟩ := (b (1 + k)).2 y
  exact (S.exact_boundary (1 + k) k rfl a).apply_apply_eq_zero z

/-- For a map whose source has no homotopy in two neighbouring degrees, the connecting homomorphism
between these degrees is an isomorphism. -/
theorem isIso_boundary (k k' : ℤ) (h : 1 + k' = k) (a : Arrow C)
    (h₁ : ∀ x : (S.group k).obj a.left, x = 0) (h₂ : ∀ x : (S.group k').obj a.left, x = 0) :
    IsIso ((S.boundary k k' h).app a) := by
  refine (ConcreteCategory.isIso_iff_bijective _).2 ⟨?_, fun y => ?_⟩
  · refine (injective_iff_map_eq_zero ((S.boundary k k' h).app a).hom).2 fun y hy => ?_
    obtain ⟨x, rfl⟩ := (S.exact_boundary k k' h a y).1 hy
    exact (congrArg ((S.group k).map a.hom) (h₁ x)).trans (map_zero _)
  · exact (S.exact_boundary_proj k k' h a y).1 (h₂ _)

section BraidLemma

variable {A B D x y z y' z' : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup D]
  [AddCommGroup x] [AddCommGroup y] [AddCommGroup z] [AddCommGroup y'] [AddCommGroup z']

/-- The braid lemma: exactness of the fourth sequence of a braid at its middle term. -/
theorem braid_exact_middle (α : A →+ B) (β : B →+ D) (pA : A →+ x) (pB : B →+ x) (pD : D →+ y)
    (f : x →+ y) (g' : y' →+ z') (δA : y' →+ A) (δB : z' →+ B) (δD : z' →+ D)
    (hA : Function.Exact pA f) (hB : Function.Exact δB pB) (hD : Function.Exact g' δD)
    (r₁ : ∀ u, pB (α u) = pA u) (r₂ : ∀ v, pD (β v) = f (pB v))
    (r₃ : ∀ y, α (δA y) = δB (g' y)) (r₄ : ∀ z, β (δB z) = δD z) (r₅ : ∀ u, β (α u) = 0) :
    Function.Exact α β := by
  intro v
  refine ⟨fun hv => ?_, ?_⟩
  · obtain ⟨u, hu⟩ := (hA (pB v)).1 (by rw [← r₂, hv, map_zero])
    obtain ⟨z, hz⟩ := (hB (v - α u)).1 (by rw [map_sub, r₁, hu, sub_self])
    obtain ⟨y, rfl⟩ := (hD z).1 (by rw [← r₄, hz, map_sub, hv, r₅, sub_zero])
    exact ⟨u + δA y, by rw [map_add, r₃, hz, add_sub_cancel]⟩
  · rintro ⟨u, rfl⟩
    exact r₅ u

/-- The braid lemma: exactness of the fourth sequence of a braid at its third term. -/
theorem braid_exact_right (β : B →+ D) (pB : B →+ x) (pD : D →+ y) (f : x →+ y) (g : y →+ z)
    (c : x →+ z) (δ : y →+ A) (δB : z' →+ B) (δD : z' →+ D) (hf : Function.Exact f δ)
    (hc : Function.Exact pB c) (hg : Function.Exact pD g) (hD : Function.Exact δD pD)
    (r₁ : ∀ a, c a = g (f a)) (r₂ : ∀ v, pD (β v) = f (pB v)) (r₃ : ∀ b, β (δB b) = δD b) :
    Function.Exact β (δ.comp pD) := by
  intro d
  refine ⟨fun hd => ?_, ?_⟩
  · obtain ⟨a, ha⟩ := (hf (pD d)).1 hd
    obtain ⟨v, rfl⟩ := (hc a).1 (by rw [r₁, ha, hg.apply_apply_eq_zero])
    obtain ⟨b, hb⟩ := (hD (d - β v)).1 (by rw [map_sub, r₂, ha, sub_self])
    exact ⟨v + δB b, by rw [map_add, r₃, hb, add_sub_cancel]⟩
  · rintro ⟨v, rfl⟩
    rw [AddMonoidHom.comp_apply, r₂, hf.apply_apply_eq_zero]

/-- The braid lemma: exactness of the fourth sequence of a braid at its first term. -/
theorem braid_exact_left (α : A →+ B) (pA : A →+ y') (pB : B →+ y') (pD : D →+ y) (f : x →+ y)
    (g : y →+ z) (c : x →+ z) (δ : y →+ A) (δB : z →+ B) (hf : Function.Exact f δ)
    (hA : Function.Exact δ pA) (hB : Function.Exact c δB) (hg : Function.Exact pD g)
    (r₁ : ∀ a, c a = g (f a)) (r₂ : ∀ u, pB (α u) = pA u) (r₃ : ∀ b, α (δ b) = δB (g b)) :
    Function.Exact (δ.comp pD) α := by
  intro u
  refine ⟨fun hu => ?_, ?_⟩
  · obtain ⟨b, rfl⟩ := (hA u).1 (by rw [← r₂, hu, map_zero])
    obtain ⟨a, ha⟩ := (hB (g b)).1 (by rw [← r₃, hu])
    obtain ⟨d, hd⟩ := (hg (b - f a)).1 (by rw [map_sub, ← r₁, ha, sub_self])
    exact ⟨d, by rw [AddMonoidHom.comp_apply, hd, map_sub, hf.apply_apply_eq_zero, sub_zero]⟩
  · rintro ⟨d, rfl⟩
    rw [AddMonoidHom.comp_apply, r₃, hg.apply_apply_eq_zero, map_zero]

end BraidLemma

section Braid

/-- Elementwise: the projection of a homotopy fibre is natural. -/
theorem proj_apply (k : ℤ) {a b : Arrow C} (φ : a ⟶ b)
    (x : (S.group k).obj (S.fiber.obj a)) :
    (S.group k).map (S.proj.app b) ((S.group k).map (S.fiber.map φ) x) =
      (S.group k).map φ.left ((S.group k).map (S.proj.app a) x) :=
  ConcreteCategory.congr_hom (((S.group k).map_comp _ _).symm.trans
    ((congrArg _ (S.proj.naturality φ)).trans ((S.group k).map_comp _ _))) x

/-- Elementwise: the connecting homomorphism of a homotopy fibre is natural. -/
theorem boundary_apply (k k' : ℤ) (h : 1 + k' = k) {a b : Arrow C} (φ : a ⟶ b)
    (y : (S.group k).obj a.right) :
    (S.group k').map (S.fiber.map φ) ((S.boundary k k' h).app a y) =
      (S.boundary k k' h).app b ((S.group k).map φ.right y) :=
  ConcreteCategory.congr_hom ((S.boundary k k' h).naturality φ).symm y

variable {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) {c : X ⟶ Z}

/-- The connecting homomorphism `π_k F(g) → π_k Y → π_{k'} F(f)`, `k = 1 + k'`, of two composable
maps `f : X ⟶ Y` and `g : Y ⟶ Z`. -/
noncomputable def pairBoundary (k k' : ℤ) (h : 1 + k' = k) :
    (S.group k).obj (S.fiber.obj (Arrow.mk g)) ⟶
      (S.group k').obj (S.fiber.obj (Arrow.mk f)) :=
  (S.group k).map (S.proj.app (Arrow.mk g)) ≫ (S.boundary k k' h).app (Arrow.mk f)

/-- The connecting homomorphism of two composable maps is natural. -/
theorem pairBoundary_naturality (k k' : ℤ) (h : 1 + k' = k) {X' Y' Z' : C} {f' : X' ⟶ Y'}
    {g' : Y' ⟶ Z'} (φ : Arrow.mk f ⟶ Arrow.mk f') (ψ : Arrow.mk g ⟶ Arrow.mk g')
    (e : φ.right = ψ.left) :
    (S.group k).map (S.fiber.map ψ) ≫ pairBoundary S f' g' k k' h =
      pairBoundary S f g k k' h ≫ (S.group k').map (S.fiber.map φ) := by
  ext x
  refine (congrArg ((S.boundary k k' h).app (Arrow.mk f')) (proj_apply S k ψ x)).trans ?_
  rw [← e]
  exact (boundary_apply S k k' h φ _).symm

variable {f g} (α : Arrow.mk f ⟶ Arrow.mk c) (β : Arrow.mk c ⟶ Arrow.mk g)
  (hα : α.left = 𝟙 X) (hα' : α.right = g) (hβ : β.left = f) (hβ' : β.right = 𝟙 Z)

include hα hα' hβ hβ' in
/-- The composite `F(f) → F(f ≫ g) → F(g)` is zero on homotopy, because it factors through the
homotopy fibre of the identity of `Y`. -/
theorem fiber_map_map_eq_zero (k : ℤ) (x : (S.group k).obj (S.fiber.obj (Arrow.mk f))) :
    (S.group k).map (S.fiber.map β) ((S.group k).map (S.fiber.map α) x) = 0 := by
  let γ : Arrow.mk f ⟶ Arrow.mk (𝟙 Y) := Arrow.homMk f (𝟙 Y) rfl
  let γ' : Arrow.mk (𝟙 Y) ⟶ Arrow.mk g := Arrow.homMk (𝟙 Y) g rfl
  have e : α ≫ β = γ ≫ γ' := by
    refine Arrow.hom_ext _ _ ?_ ?_
    · rw [Arrow.comp_left, Arrow.comp_left, hα, hβ]
      exact (Category.id_comp f).trans (Category.comp_id f).symm
    · rw [Arrow.comp_right, Arrow.comp_right, hα', hβ']
      exact (Category.comp_id g).trans (Category.id_comp g).symm
  have i : IsIso (Arrow.mk (𝟙 Y)).hom := inferInstanceAs (IsIso (𝟙 Y))
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← Functor.map_comp, e, Functor.map_comp,
    Functor.map_comp, ConcreteCategory.comp_apply, group_fiber_eq_zero S k _
      ((S.group k).map (S.fiber.map γ) x), map_zero]

include hα in
/-- The map `F(f) → F(f ≫ g)` lies over `X`. -/
theorem proj_left (k : ℤ) (u : (S.group k).obj (S.fiber.obj (Arrow.mk f))) :
    (S.group k).map (S.proj.app (Arrow.mk c)) ((S.group k).map (S.fiber.map α) u)
      = (S.group k).map (S.proj.app (Arrow.mk f)) u := by
  refine (proj_apply S k α u).trans ?_
  rw [hα]
  exact ConcreteCategory.congr_hom ((S.group k).map_id X) _

include hβ' in
/-- The map `F(f ≫ g) → F(g)` lies under the loops of `Z`. -/
theorem boundary_right (k k' : ℤ) (h : 1 + k' = k) (z : (S.group k).obj Z) :
    (S.group k').map (S.fiber.map β) ((S.boundary k k' h).app (Arrow.mk c) z) =
      (S.boundary k k' h).app (Arrow.mk g) z := by
  refine (boundary_apply S k k' h β z).trans
    (congrArg ((S.boundary k k' h).app (Arrow.mk g)) ?_)
  rw [hβ']
  exact ConcreteCategory.congr_hom ((S.group k).map_id Z) z

include hα hα' in
/-- Elementwise: the map `X ⟶ Z` is the composite of `f` and `g`. -/
theorem group_map_apply (k : ℤ) (x : (S.group k).obj X) :
    (S.group k).map c x = (S.group k).map g ((S.group k).map f x) := by
  have h := α.w
  rw [hα, hα'] at h
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  exact congrArg (fun m => (S.group k).map m x) ((Category.id_comp c).symm.trans h)

include hα hα' hβ hβ' in
/-- Exactness of `π_k F(f) → π_k F(f ≫ g) → π_k F(g)`. -/
theorem exact_fiber_map (k : ℤ) : Function.Exact ((S.group k).map (S.fiber.map α))
    ((S.group k).map (S.fiber.map β)) :=
  braid_exact_middle _ _ _ _ _ _ _ _ _ _ (S.exact_proj k (Arrow.mk f))
    (S.exact_boundary_proj (1 + k) k rfl (Arrow.mk c))
    (S.exact_boundary (1 + k) k rfl (Arrow.mk g)) (proj_left S α hα k)
    (fun v => (proj_apply S k β v).trans (by rw [hβ]; rfl))
    (fun y => (boundary_apply S (1 + k) k rfl α y).trans (by rw [hα']; rfl))
    (boundary_right S β hβ' (1 + k) k rfl) (fiber_map_map_eq_zero S α β hα hα' hβ hβ' k)

include hα hα' hβ hβ' in
/-- Exactness of `π_k F(f ≫ g) → π_k F(g) → π_{k-1} F(f)`. -/
theorem exact_pairBoundary (k k' : ℤ) (h : 1 + k' = k) :
    Function.Exact ((S.group k).map (S.fiber.map β)) (pairBoundary S f g k k' h) :=
  braid_exact_right _ _ _ _ _ _ _ _ _ (S.exact_boundary k k' h (Arrow.mk f))
    (S.exact_proj k (Arrow.mk c)) (S.exact_proj k (Arrow.mk g))
    (S.exact_boundary_proj (1 + k) k rfl (Arrow.mk g))
    (group_map_apply S α hα hα' k)
    (fun v => (proj_apply S k β v).trans (by rw [hβ]; rfl))
    (boundary_right S β hβ' (1 + k) k rfl)

include hα hα' in
/-- Exactness of `π_k F(g) → π_{k-1} F(f) → π_{k-1} F(f ≫ g)`. -/
theorem exact_pairBoundary_map (k k' : ℤ) (h : 1 + k' = k) :
    Function.Exact (pairBoundary S f g k k' h) ((S.group k').map (S.fiber.map α)) :=
  braid_exact_left _ _ _ _ _ _ _ _ _ (S.exact_boundary k k' h (Arrow.mk f))
    (S.exact_boundary_proj k k' h (Arrow.mk f))
    (S.exact_boundary k k' h (Arrow.mk c)) (S.exact_proj k (Arrow.mk g))
    (group_map_apply S α hα hα' k) (proj_left S α hα k')
    (fun b => (boundary_apply S k k' h α b).trans (by rw [hα']; rfl))

end Braid

end ComplementaryLemmas.Tower
