import Canon.Lemmas.ComplementaryLemmas.HomotopySpectralObject.FibreSequence
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# The exact sequence of two composable based maps

For based maps `f : X ⟶ Y` and `g : Y ⟶ Z` the homotopy fibres of `f`, `f ≫ g` and `g` have a long
exact sequence of homotopy groups. Below `π_2 F(g)` it ends with the cokernels of the maps on `π_2`:
`π_2 F(f ≫ g) → π_2 F(g) → coker π_2(f) → coker π_2(f ≫ g) → coker π_2(g) → 0`.
-/

universe v

open CategoryTheory Limits

noncomputable section

namespace ComplementaryLemmas

/-- The homotopy groups of a based map `f`: in degree `d + 1` the group `π_{d+2}` of the homotopy
fibre, and in degree `0` the cokernel of `π_2(f)`. -/
def arrowGroup : ℕ → (Arrow PointedTopCat.{v} ⥤ ModuleCat.{v} ℤ)
  | 0 => (homotopyModule 0).mapArrow ⋙ coker _
  | d + 1 => homotopyFibre ⋙ homotopyModule d

/-- The homomorphism from `π_{d+2} Y` to the homotopy group in degree `d` of `f : X ⟶ Y`. -/
def arrowBoundary : ∀ d, Arrow.rightFunc ⋙ homotopyModule.{v} d ⟶ arrowGroup d
  | 0 => Functor.whiskerLeft (homotopyModule 0).mapArrow (coker.π _)
  | d + 1 =>
    { app a := fibreConnecting a.hom d
      naturality a b φ := ModuleCat.hom_ext (LinearMap.ext fun y => by
        obtain ⟨γ, rfl⟩ := exists_cubeClass_eq y
        exact congrArg cubeClass (GenLoop.ext _ _ fun t =>
          Subtype.ext (Prod.ext (basedMap_pt φ.left).symm rfl))) }

/-- The kernel of `arrowBoundary` is the image of `π_{d+2} X`. -/
theorem exact_arrowBoundary (d : ℕ) (a : Arrow PointedTopCat.{v}) :
    Function.Exact ((homotopyModule d).map a.hom) ((arrowBoundary d).app a) := by
  cases d with
  | zero =>
    exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
      (ShortComplex.exact_cokernel ((homotopyModule 0).map a.hom))
  | succ d => exact exact_map_fibreConnecting a.hom d

/-- In degree `0` every element of the group of a based map comes from its target. -/
theorem arrowBoundary_zero_surjective (a : Arrow PointedTopCat.{v}) :
    Function.Surjective ((arrowBoundary 0).app a) :=
  (ModuleCat.epi_iff_surjective (cokernel.π ((homotopyModule 0).map a.hom))).1 inferInstance

/-- The homotopy fibre of an isomorphism has no homotopy. -/
theorem homotopyModule_fibre_eq_zero (d : ℕ) {X Y : PointedTopCat.{v}} (f : X ⟶ Y) [IsIso f]
    (x : (homotopyModule d).obj (PointedTopCat.homotopyFiber f)) : x = 0 := by
  have b (n : ℕ) : Function.Bijective ((homotopyModule n).map f) :=
    ConcreteCategory.bijective_of_isIso _
  have h := (exact_fibreProj f d).apply_apply_eq_zero x
  obtain ⟨y, rfl⟩ := (exact_fibreConnecting_proj f d x).1 ((b d).1 (h.trans (map_zero _).symm))
  obtain ⟨z, rfl⟩ := (b (d + 1)).2 y
  exact (exact_map_fibreConnecting f d).apply_apply_eq_zero z

/-- Elementwise: `arrowBoundary` is natural. -/
theorem arrowBoundary_apply (d : ℕ) {a b : Arrow PointedTopCat.{v}} (φ : a ⟶ b)
    (y : (homotopyModule d).obj a.right) :
    (arrowGroup d).map φ ((arrowBoundary d).app a y) =
      (arrowBoundary d).app b ((homotopyModule d).map φ.right y) :=
  ConcreteCategory.congr_hom ((arrowBoundary d).naturality φ).symm y

/-- Elementwise: the projection of the homotopy fibre is natural. -/
theorem fibreProj_apply (d : ℕ) {a b : Arrow PointedTopCat.{v}} (φ : a ⟶ b)
    (x : (arrowGroup (d + 1)).obj a) :
    (homotopyModule d).map (PointedTopCat.homotopyFiber.proj b.hom) ((arrowGroup (d + 1)).map φ x) =
      (homotopyModule d).map φ.left
        ((homotopyModule d).map (PointedTopCat.homotopyFiber.proj a.hom) x) := by
  obtain ⟨γ, rfl⟩ := exists_cubeClass_eq (X := PointedTopCat.homotopyFiber a.hom) x
  rfl

variable {X Y Z : PointedTopCat.{v}} (f : X ⟶ Y) (g : Y ⟶ Z) {c : X ⟶ Z}

/-- The connecting homomorphism of two based maps `f : X ⟶ Y` and `g : Y ⟶ Z`: the projection
`π_{d+2} F(g) → π_{d+2} Y`, followed by the homomorphism to the group of `f`. -/
def pairConnecting (d : ℕ) : (arrowGroup (d + 1)).obj (Arrow.mk g) ⟶
    (arrowGroup d).obj (Arrow.mk f) :=
  (homotopyModule d).map (PointedTopCat.homotopyFiber.proj g) ≫ (arrowBoundary d).app (Arrow.mk f)

variable {f g}

/-- The connecting homomorphism of two based maps is natural. -/
theorem pairConnecting_naturality (d : ℕ) {X' Y' Z' : PointedTopCat.{v}} {f' : X' ⟶ Y'}
    {g' : Y' ⟶ Z'} (φ : Arrow.mk f ⟶ Arrow.mk f') (ψ : Arrow.mk g ⟶ Arrow.mk g')
    (e : φ.right = ψ.left) :
    (arrowGroup (d + 1)).map ψ ≫ pairConnecting f' g' d =
      pairConnecting f g d ≫ (arrowGroup d).map φ := by
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  refine (congrArg ((arrowBoundary d).app (Arrow.mk f')) (fibreProj_apply d ψ x)).trans ?_
  rw [← e]
  exact (arrowBoundary_apply d φ _).symm

variable (α : Arrow.mk f ⟶ Arrow.mk c) (β : Arrow.mk c ⟶ Arrow.mk g)
  (hα : α.left = 𝟙 X) (hα' : α.right = g) (hβ : β.left = f) (hβ' : β.right = 𝟙 Z)

include hα hα' in
/-- Elementwise: the map `X ⟶ Z` is the composite of `f` and `g`. -/
theorem homotopyModule_map_apply (d : ℕ) (x : (homotopyModule d).obj X) :
    (homotopyModule d).map c x = (homotopyModule d).map g ((homotopyModule d).map f x) := by
  have h := α.w
  rw [hα, hα'] at h
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  exact congrArg (fun m => (homotopyModule d).map m x) ((Category.id_comp c).symm.trans h)

include hα in
/-- The map `F(f) → F(f ≫ g)` lies over `X`. -/
theorem fibreProj_left (d : ℕ) (u : (arrowGroup (d + 1)).obj (Arrow.mk f)) :
    (homotopyModule d).map (PointedTopCat.homotopyFiber.proj c) ((arrowGroup (d + 1)).map α u) =
      (homotopyModule d).map (PointedTopCat.homotopyFiber.proj f) u := by
  refine (fibreProj_apply d α u).trans ?_
  rw [hα]
  exact ConcreteCategory.congr_hom ((homotopyModule d).map_id X) _

include hβ in
/-- The map `F(f ≫ g) → F(g)` lies over `f`. -/
theorem fibreProj_right (d : ℕ) (u : (arrowGroup (d + 1)).obj (Arrow.mk c)) :
    (homotopyModule d).map (PointedTopCat.homotopyFiber.proj g) ((arrowGroup (d + 1)).map β u) =
      (homotopyModule d).map f ((homotopyModule d).map (PointedTopCat.homotopyFiber.proj c) u) := by
  rw [← hβ]
  exact fibreProj_apply d β u

include hα' in
/-- The map from the groups of `f` to those of `f ≫ g` lies under `g`. -/
theorem arrowBoundary_left (d : ℕ) (y : (homotopyModule d).obj Y) :
    (arrowGroup d).map α ((arrowBoundary d).app (Arrow.mk f) y) =
      (arrowBoundary d).app (Arrow.mk c) ((homotopyModule d).map g y) := by
  rw [← hα']
  exact arrowBoundary_apply d α y

include hβ' in
/-- The map from the groups of `f ≫ g` to those of `g` lies under `Z`. -/
theorem arrowBoundary_right (d : ℕ) (z : (homotopyModule d).obj Z) :
    (arrowGroup d).map β ((arrowBoundary d).app (Arrow.mk c) z) =
      (arrowBoundary d).app (Arrow.mk g) z := by
  refine (arrowBoundary_apply d β z).trans (congrArg ((arrowBoundary d).app (Arrow.mk g)) ?_)
  rw [hβ']
  exact ConcreteCategory.congr_hom ((homotopyModule d).map_id Z) z

include hα hα' hβ hβ' in
/-- The exact sequence at the group of `g` in degree `d + 1`. -/
theorem exact_pairConnecting (d : ℕ) :
    Function.Exact ((arrowGroup (d + 1)).map β) (pairConnecting f g d) :=
  Tower.braid_exact_right ((arrowGroup (d + 1)).map β).hom.toAddMonoidHom
    ((homotopyModule d).map (PointedTopCat.homotopyFiber.proj c)).hom.toAddMonoidHom
    ((homotopyModule d).map (PointedTopCat.homotopyFiber.proj g)).hom.toAddMonoidHom
    ((homotopyModule d).map f).hom.toAddMonoidHom
    ((homotopyModule d).map g).hom.toAddMonoidHom
    ((homotopyModule d).map c).hom.toAddMonoidHom
    ((arrowBoundary d).app (Arrow.mk f)).hom.toAddMonoidHom
    ((arrowBoundary (d + 1)).app (Arrow.mk c)).hom.toAddMonoidHom
    ((arrowBoundary (d + 1)).app (Arrow.mk g)).hom.toAddMonoidHom
    (exact_arrowBoundary d (Arrow.mk f)) (exact_fibreProj c d) (exact_fibreProj g d)
    (exact_fibreConnecting_proj g d) (homotopyModule_map_apply α hα hα' d)
    (fibreProj_right β hβ d) (arrowBoundary_right β hβ' (d + 1))

include hα hα' in
/-- The exact sequence at the group of `f` in degree `d`. -/
theorem exact_pairConnecting_map (d : ℕ) :
    Function.Exact (pairConnecting f g d) ((arrowGroup d).map α) := by
  cases d with
  | zero =>
    exact Tower.braid_exact_left (y' := Unit) ((arrowGroup 0).map α).hom.toAddMonoidHom 0 0
      ((homotopyModule 0).map (PointedTopCat.homotopyFiber.proj g)).hom.toAddMonoidHom
      ((homotopyModule 0).map f).hom.toAddMonoidHom
      ((homotopyModule 0).map g).hom.toAddMonoidHom
      ((homotopyModule 0).map c).hom.toAddMonoidHom
      ((arrowBoundary 0).app (Arrow.mk f)).hom.toAddMonoidHom
      ((arrowBoundary 0).app (Arrow.mk c)).hom.toAddMonoidHom
      (exact_arrowBoundary 0 (Arrow.mk f))
      (fun u => ⟨fun _ => arrowBoundary_zero_surjective (Arrow.mk f) u, fun _ => rfl⟩)
      (exact_arrowBoundary 0 (Arrow.mk c)) (exact_fibreProj g 0)
      (homotopyModule_map_apply α hα hα' 0) (fun _ => rfl) (arrowBoundary_left α hα' 0)
  | succ d =>
    exact Tower.braid_exact_left ((arrowGroup (d + 1)).map α).hom.toAddMonoidHom
      ((homotopyModule d).map (PointedTopCat.homotopyFiber.proj f)).hom.toAddMonoidHom
      ((homotopyModule d).map (PointedTopCat.homotopyFiber.proj c)).hom.toAddMonoidHom
      ((homotopyModule (d + 1)).map (PointedTopCat.homotopyFiber.proj g)).hom.toAddMonoidHom
      ((homotopyModule (d + 1)).map f).hom.toAddMonoidHom
      ((homotopyModule (d + 1)).map g).hom.toAddMonoidHom
      ((homotopyModule (d + 1)).map c).hom.toAddMonoidHom
      ((arrowBoundary (d + 1)).app (Arrow.mk f)).hom.toAddMonoidHom
      ((arrowBoundary (d + 1)).app (Arrow.mk c)).hom.toAddMonoidHom
      (exact_arrowBoundary (d + 1) (Arrow.mk f)) (exact_fibreConnecting_proj f d)
      (exact_arrowBoundary (d + 1) (Arrow.mk c)) (exact_fibreProj g (d + 1))
      (homotopyModule_map_apply α hα hα' (d + 1)) (fibreProj_left α hα d)
      (arrowBoundary_left α hα' (d + 1))

include hα hα' hβ hβ' in
/-- The composite from the groups of `f` to those of `g` is zero. In positive degrees it factors
through the homotopy fibre of the identity of `Y`. -/
theorem arrowGroup_map_map_eq_zero (d : ℕ) (u : (arrowGroup d).obj (Arrow.mk f)) :
    (arrowGroup d).map β ((arrowGroup d).map α u) = 0 := by
  cases d with
  | zero =>
    obtain ⟨y, rfl⟩ := arrowBoundary_zero_surjective (Arrow.mk f) u
    exact ((congrArg _ (arrowBoundary_left α hα' 0 y)).trans (arrowBoundary_right β hβ' 0 _)).trans
      ((exact_arrowBoundary 0 (Arrow.mk g)).apply_apply_eq_zero y)
  | succ d =>
    let γ : Arrow.mk f ⟶ Arrow.mk (𝟙 Y) := Arrow.homMk f (𝟙 Y) rfl
    let γ' : Arrow.mk (𝟙 Y) ⟶ Arrow.mk g := Arrow.homMk (𝟙 Y) g rfl
    have e : α ≫ β = γ ≫ γ' := by
      refine Arrow.hom_ext _ _ ?_ ?_
      · rw [Arrow.comp_left, Arrow.comp_left, hα, hβ]
        exact (Category.id_comp f).trans (Category.comp_id f).symm
      · rw [Arrow.comp_right, Arrow.comp_right, hα', hβ']
        exact (Category.comp_id g).trans (Category.id_comp g).symm
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, e, Functor.map_comp,
      ConcreteCategory.comp_apply]
    exact (congrArg _ (homotopyModule_fibre_eq_zero d (𝟙 Y) _)).trans (map_zero _)

include hα hα' hβ hβ' in
/-- The exact sequence at the group of `f ≫ g` in degree `d`. -/
theorem exact_arrowGroup_map (d : ℕ) :
    Function.Exact ((arrowGroup d).map α) ((arrowGroup d).map β) := by
  cases d with
  | zero =>
    exact Tower.braid_exact_middle (x := Unit) (y := Unit)
      ((arrowGroup 0).map α).hom.toAddMonoidHom ((arrowGroup 0).map β).hom.toAddMonoidHom 0 0 0 0
      ((homotopyModule 0).map g).hom.toAddMonoidHom
      ((arrowBoundary 0).app (Arrow.mk f)).hom.toAddMonoidHom
      ((arrowBoundary 0).app (Arrow.mk c)).hom.toAddMonoidHom
      ((arrowBoundary 0).app (Arrow.mk g)).hom.toAddMonoidHom
      (fun _ => ⟨fun _ => ⟨0, rfl⟩, fun _ => rfl⟩)
      (fun u => ⟨fun _ => arrowBoundary_zero_surjective (Arrow.mk c) u, fun _ => rfl⟩)
      (exact_arrowBoundary 0 (Arrow.mk g)) (fun _ => rfl) (fun _ => rfl)
      (arrowBoundary_left α hα' 0) (arrowBoundary_right β hβ' 0)
      (arrowGroup_map_map_eq_zero α β hα hα' hβ hβ' 0)
  | succ d =>
    exact Tower.braid_exact_middle
      ((arrowGroup (d + 1)).map α).hom.toAddMonoidHom
      ((arrowGroup (d + 1)).map β).hom.toAddMonoidHom
      ((homotopyModule d).map (PointedTopCat.homotopyFiber.proj f)).hom.toAddMonoidHom
      ((homotopyModule d).map (PointedTopCat.homotopyFiber.proj c)).hom.toAddMonoidHom
      ((homotopyModule d).map (PointedTopCat.homotopyFiber.proj g)).hom.toAddMonoidHom
      ((homotopyModule d).map f).hom.toAddMonoidHom
      ((homotopyModule (d + 1)).map g).hom.toAddMonoidHom
      ((arrowBoundary (d + 1)).app (Arrow.mk f)).hom.toAddMonoidHom
      ((arrowBoundary (d + 1)).app (Arrow.mk c)).hom.toAddMonoidHom
      ((arrowBoundary (d + 1)).app (Arrow.mk g)).hom.toAddMonoidHom
      (exact_fibreProj f d) (exact_fibreConnecting_proj c d)
      (exact_arrowBoundary (d + 1) (Arrow.mk g)) (fibreProj_left α hα d)
      (fibreProj_right β hβ d) (arrowBoundary_left α hα' (d + 1))
      (arrowBoundary_right β hβ' (d + 1))
      (arrowGroup_map_map_eq_zero α β hα hα' hβ hβ' (d + 1))

include hβ' in
/-- In degree `0` the group of `f ≫ g` maps onto the group of `g`. -/
theorem arrowGroup_zero_map_surjective : Function.Surjective ((arrowGroup 0).map β) := fun u => by
  obtain ⟨z, rfl⟩ := arrowBoundary_zero_surjective (Arrow.mk g) u
  exact ⟨_, arrowBoundary_right β hβ' 0 z⟩

end ComplementaryLemmas
