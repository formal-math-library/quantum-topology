/-
Cells of families into composites with a moving middle object.
-/
import Canon.FusionFieldTheory.Proofs.Boundary.CellsImages

/-!
# Descent of cells into composites with a moving middle object

Let a space of families `XK` map to a space of paths `XI` with two evaluations to `X` which agree
on it, and let constant families be a section. Let `u` and `u'` be families of arrows from a
constant object `c` to a family of objects `b` and back, and `η` a path from the constant path at
the value of `b` to `b` which starts at the identity and ends at `f`. Then the values of `u` and
`u'` absorb `f`, and letting `f` out of the one and absorbing it in the other carries the value at
the start of every cell of paths from a constant arrow into their composite to that at its end.

## Main results

* `FusionFieldTheory.Boundary.exists_endCell_halves`: **descent** of cells of paths.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace
open CobordismLow.DimensionTwo.DualPart
open FusionFieldTheory.Dualizable
open FusionFieldTheory.Extension (homImage homImageComp)
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Boundary

universe u

variable {n : ℕ} {XK XI X : NUpleSimplicialSpace.{u} (n + 2)}

/-- Arrows go along a composite of maps as along the maps. -/
theorem objMap_homSpaceMapOfEq_of_comp_eq (φ : XK ⟶ XI) (ψ : XI ⟶ X) {χ : XK ⟶ X}
    (e : φ ≫ ψ = χ) {x y : XK.Obj} {x' y' : XI.Obj} {x'' y'' : X.Obj} (hx : objMap φ x = x')
    (hy : objMap φ y = y') (hx' : objMap ψ x' = x'') (hy' : objMap ψ y' = y'')
    (hx'' : objMap χ x = x'') (hy'' : objMap χ y = y'') (a : (XK.homSpace x y).Obj) :
    objMap (homSpaceMapOfEq ψ hx' hy') (objMap (homSpaceMapOfEq φ hx hy) a) =
      objMap (homSpaceMapOfEq χ hx'' hy'') a := by
  subst e
  exact (congrArg (fun F => objMap F a)
    (homSpaceMapOfEq_comp φ ψ hx hy hx' hy' hx'' hy'')).symm

variable (hXI : IsCompleteNFoldSegal XI)
  (hX : IsCompleteNFoldSegal X) (τ : X ⟶ XK) (r : XK ⟶ XI) (E : Fin 2 → (XI ⟶ X)) (B : XK ⟶ X)
  (hB : ∀ i, r ≫ E i = B) (hτ : τ ≫ B = 𝟙 X)

include hτ in
/-- Constant families have their values. -/
theorem objMap_const (z : X.Obj) : objMap B (objMap τ z) = z :=
  congrArg (fun F => objMap F z) hτ

include hB in
/-- The values of restricted families. -/
theorem objMap_restrict (i : Fin 2) (z : XK.Obj) : objMap (E i) (objMap r z) = objMap B z :=
  congrArg (fun F => objMap F z) (hB i)

include hB hτ in
/-- The values of constant paths. -/
theorem objMap_constPath (i : Fin 2) (z : X.Obj) : objMap (E i) (objMap (τ ≫ r) z) = z :=
  (objMap_restrict r E B hB i (objMap τ z)).trans (objMap_const τ B hτ z)

variable [∀ x y, (hoCat.map (homSpaceMapOfEq (τ ≫ r) (x := x) (y := y) rfl rfl)).IsEquivalence]
  [∀ (x y : XI.Obj) (x' y' : X.Obj) (hx : objMap (E 0) x = x') (hy : objMap (E 0) y = y'),
    (hoCat.map (homSpaceMapOfEq (E 0) hx hy)).IsEquivalence]

/-- The value of an arrow of families out of a constant object. -/
abbrev valueOut {c : X.Obj} {b : XK.Obj} (u : (XK.homSpace (objMap τ c) b).Obj) :
    (X.homSpace c (objMap B b)).Obj :=
  objMap (homSpaceMapOfEq B (objMap_const τ B hτ c) rfl) u

/-- The value of an arrow of families into a constant object. -/
abbrev valueIn {c : X.Obj} {b : XK.Obj} (u : (XK.homSpace b (objMap τ c)).Obj) :
    (X.homSpace (objMap B b) c).Obj :=
  objMap (homSpaceMapOfEq B rfl (objMap_const τ B hτ c)) u

/-- The value at an end of a cell of paths from a constant arrow into a composite of restricted
families. -/
abbrev endCell (i : Fin 2) {c : X.Obj} {b : XK.Obj}
    {u : (XK.homSpace (objMap τ c) b).Obj} {u' : (XK.homSpace b (objMap τ c)).Obj}
    {k : (X.homSpace c c).Obj}
    (Θ : arr hXI (objMap (homSpaceMapOfEq (τ ≫ r) rfl rfl) k) ⟶
      arr hXI (objMap (homSpaceMapOfEq r (x' := objMap (τ ≫ r) c) rfl rfl) u) ≫
        arr hXI (objMap (homSpaceMapOfEq r (y' := objMap (τ ≫ r) c) rfl rfl) u')) :
    arr hX k ⟶ arr hX (valueOut τ B hτ u) ≫ arr hX (valueIn τ B hτ u') :=
  imageInto (cellsMarkMap hXI hX (E i)).pseudofunctor
    (obj_cellsMarkMap hXI hX (E i) (objMap_constPath τ r E B hB hτ i c))
    (obj_cellsMarkMap hXI hX (E i) (objMap_restrict r E B hB i b))
    (obj_cellsMarkMap hXI hX (E i) (objMap_constPath τ r E B hB hτ i c))
    (eqToIso ((cellsHom_obj_arr hXI hX (E i) (objMap_constPath τ r E B hB hτ i c)
      (objMap_constPath τ r E B hB hτ i c) _).trans (congrArg (arr hX)
      ((objMap_homSpaceMapOfEq_of_comp_eq (τ ≫ r) (E i)
        ((Category.assoc _ _ _).trans ((congrArg (τ ≫ ·) (hB i)).trans hτ)) rfl rfl _ _ rfl rfl
          k).trans (congrArg (fun F => objMap F k) (homSpaceMapOfEq_id c c rfl rfl))))))
    (eqToIso ((cellsHom_obj_arr hXI hX (E i) (objMap_constPath τ r E B hB hτ i c)
      (objMap_restrict r E B hB i b) _).trans (congrArg (arr hX)
      (objMap_homSpaceMapOfEq_of_comp_eq r (E i) (hB i) rfl rfl _ _ _ _ u))))
    (eqToIso ((cellsHom_obj_arr hXI hX (E i) (objMap_restrict r E B hB i b)
      (objMap_constPath τ r E B hB hτ i c) _).trans (congrArg (arr hX)
      (objMap_homSpaceMapOfEq_of_comp_eq r (E i) (hB i) rfl rfl _ _ _ _ u')))) Θ

include hB in
/-- **Descent.** The values of `u` and `u'` absorb the end `f` of a path of middle objects from
the identity, and letting `f` out of the second and absorbing it in the first carries the value at
the start of every cell of paths from a constant arrow into their composite to that at its end. -/
theorem exists_endCell_halves {c : X.Obj} {b : XK.Obj} (u : (XK.homSpace (objMap τ c) b).Obj)
    (u' : (XK.homSpace b (objMap τ c)).Obj)
    (η : pt hXI (objMap (τ ≫ r) (objMap B b)) ⟶ pt hXI (objMap r b))
    (he : (cellsHom hXI hX (E 0) (objMap_constPath τ r E B hB hτ 0 (objMap B b))
      (objMap_restrict r E B hB 0 b)).obj η ≅ 𝟙 (pt hX (objMap B b)))
    {f : pt hX (objMap B b) ⟶ pt hX (objMap B b)}
    (hf : (cellsHom hXI hX (E 1) (objMap_constPath τ r E B hB hτ 1 (objMap B b))
      (objMap_restrict r E B hB 1 b)).obj η ≅ f) :
    ∃ (φ : arr hX (valueOut τ B hτ u) ≫ f ≅ arr hX (valueOut τ B hτ u))
      (ψ : arr hX (valueIn τ B hτ u') ≅ f ≫ arr hX (valueIn τ B hτ u')),
      ∀ {k : (X.homSpace c c).Obj}
        (Θ : arr hXI (objMap (homSpaceMapOfEq (τ ≫ r) rfl rfl) k) ⟶
          arr hXI (objMap (homSpaceMapOfEq r (x' := objMap (τ ≫ r) c) rfl rfl) u) ≫
            arr hXI (objMap (homSpaceMapOfEq r (y' := objMap (τ ≫ r) c) rfl rfl) u')),
        endCell hXI hX τ r E B hB hτ 0 Θ ≫ _ ◁ ψ.hom ≫ (α_ _ f _).inv ≫ φ.hom ▷ _ =
          endCell hXI hX τ r E B hB hτ 1 Θ := by
  let b₀ := objMap B b
  let σ : X ⟶ XI := τ ≫ r
  let u₀ := valueOut τ B hτ u
  let u₀' := valueIn τ B hτ u'
  let uI := objMap (homSpaceMapOfEq r (x' := objMap σ c) rfl rfl) u
  let uI' := objMap (homSpaceMapOfEq r (y' := objMap σ c) rfl rfl) u'
  let v := objMap (homSpaceMapOfEq σ rfl rfl) u₀
  let w := objMap (homSpaceMapOfEq σ rfl rfl) u₀'
  have hσE : ∀ i, σ ≫ E i = 𝟙 X := fun i => by rw [Category.assoc, hB, hτ]
  have hc := fun i => objMap_constPath τ r E B hB hτ i c
  have hs := fun i => objMap_constPath τ r E B hB hτ i b₀
  have hb := fun i => objMap_restrict r E B hB i b
  let oc := fun i => obj_cellsMarkMap hXI hX (E i) (hc i)
  let os := fun i => obj_cellsMarkMap hXI hX (E i) (hs i)
  let ob := fun i => obj_cellsMarkMap hXI hX (E i) (hb i)
  have eu : ∀ i, (cellsHom hXI hX (E i) (hc i) (hb i)).obj (arr hXI uI) = arr hX u₀ := fun i =>
    (cellsHom_obj_arr _ _ _ _ _ _).trans (congrArg (arr hX)
      (objMap_homSpaceMapOfEq_of_comp_eq r (E i) (hB i) rfl rfl _ _ _ _ u))
  have eu' : ∀ i, (cellsHom hXI hX (E i) (hb i) (hc i)).obj (arr hXI uI') = arr hX u₀' := fun i =>
    (cellsHom_obj_arr _ _ _ _ _ _).trans (congrArg (arr hX)
      (objMap_homSpaceMapOfEq_of_comp_eq r (E i) (hB i) rfl rfl _ _ _ _ u'))
  have eσ : ∀ (i : Fin 2) {p q : X.Obj} (hp : objMap (E i) (objMap σ p) = p)
      (hq : objMap (E i) (objMap σ q) = q) (a : (X.homSpace p q).Obj),
      (cellsHom hXI hX (E i) hp hq).obj (arr hXI (objMap (homSpaceMapOfEq σ rfl rfl) a)) =
        arr hX a := fun i p q hp hq a =>
    (cellsHom_obj_arr _ _ _ _ _ _).trans (congrArg (arr hX)
      ((objMap_homSpaceMapOfEq_of_comp_eq σ (E i) (hσE i) rfl rfl _ _ rfl rfl a).trans
        (congrArg (fun F => objMap F a) (homSpaceMapOfEq_id p q rfl rfl))))
  have := isEquivalence_homImage_cells hXI hX (E 0) (hc 0) (hb 0)
  have := isEquivalence_homImage_cells hXI hX (E 0) (hs 0) (hc 0)
  -- the two comparisons which change the middle object to the constant path
  let φL : arr hXI v ≫ η ≅ arr hXI uI :=
    (cellsHom hXI hX (E 0) (hc 0) (hb 0)).preimageIso
      (homImageComp _ (oc 0) (os 0) (ob 0) (arr hXI v) η ≪≫
        Bicategory.whiskerRightIso (eqToIso (eσ 0 (hc 0) (hs 0) u₀)) _ ≪≫
          Bicategory.whiskerLeftIso _ he ≪≫ ρ_ _ ≪≫ (eqToIso (eu 0)).symm)
  let ψL : arr hXI w ≅ η ≫ arr hXI uI' :=
    (cellsHom hXI hX (E 0) (hs 0) (hc 0)).preimageIso
      (eqToIso (eσ 0 (hs 0) (hc 0) u₀') ≪≫ (λ_ _).symm ≪≫
        Bicategory.whiskerRightIso he.symm _ ≪≫
          Bicategory.whiskerLeftIso _ (eqToIso (eu' 0)).symm ≪≫
            (homImageComp _ (os 0) (ob 0) (oc 0) η (arr hXI uI')).symm)
  let Φ := fun (i : Fin 2) {e : pt hX b₀ ⟶ pt hX b₀}
    (ie : (cellsHom hXI hX (E i) (hs i) (hb i)).obj η ≅ e) =>
      imageAbsorbRight _ (oc i) (ob i) (os i) ie (eqToIso (eσ i (hc i) (hs i) u₀))
        (eqToIso (eu i)) φL
  let Ψ := fun (i : Fin 2) {e : pt hX b₀ ⟶ pt hX b₀}
    (ie : (cellsHom hXI hX (E i) (hs i) (hb i)).obj η ≅ e) =>
      imageAbsorbLeft _ (ob i) (os i) (oc i) ie (eqToIso (eσ i (hs i) (hc i) u₀'))
        (eqToIso (eu' i)) ψL
  obtain ⟨φ, ψ, hfix⟩ :=
    exists_absorption (Φ 0 (Iso.refl _)) (Φ 1 hf) (Ψ 0 (Iso.refl _)) (Ψ 1 hf) he
  refine ⟨φ, ψ, fun {k} ΘI => hfix _ _ ?_⟩
  let kI := objMap (homSpaceMapOfEq σ (x := c) (y := c) rfl rfl) k
  let ξ := ΘI ≫ φL.inv ▷ arr hXI uI' ≫ (α_ (arr hXI v) η (arr hXI uI')).hom ≫
    arr hXI v ◁ ψL.inv
  have := isEquivalence_homImage_cells hX hXI σ (x := c) (y := c) rfl rfl
  obtain ⟨ξ₀, hξ₀⟩ := imageInto_surjective (cellsMarkMap hX hXI σ).pseudofunctor
    (obj_cellsMarkMap hX hXI σ rfl) (obj_cellsMarkMap hX hXI σ rfl)
    (obj_cellsMarkMap hX hXI σ rfl) (eqToIso (cellsHom_obj_arr hX hXI σ _ _ k))
    (eqToIso (cellsHom_obj_arr hX hXI σ _ _ u₀)) (eqToIso (cellsHom_obj_arr hX hXI σ _ _ u₀')) ξ
  have hid : ∀ {p q : X.Obj} (a : (X.homSpace p q).Obj),
      (cellsHom hX hX (𝟙 X) (x := p) (y := q) (x' := p) (y' := q) rfl rfl).obj (arr hX a) =
        arr hX a := fun {p q} a =>
    (cellsHom_obj_arr hX hX (𝟙 X) _ _ a).trans
      (congrArg (fun F => arr hX (objMap F a)) (homSpaceMapOfEq_id p q rfl rfl))
  have hξ : ∀ i, imageInto _ (oc i) (os i) (oc i) (eqToIso (eσ i (hc i) (hc i) k))
      (eqToIso (eσ i (hc i) (hs i) u₀)) (eqToIso (eσ i (hs i) (hc i) u₀')) ξ =
        imageInto (cellsMarkMap hX hX (𝟙 X)).pseudofunctor (obj_cellsMarkMap hX hX _ rfl)
          (obj_cellsMarkMap hX hX _ rfl) (obj_cellsMarkMap hX hX _ rfl) (eqToIso (hid k))
          (eqToIso (hid u₀)) (eqToIso (hid u₀')) ξ₀ := fun i =>
    (congrArg (imageInto _ (oc i) (os i) (oc i) _ _ _) hξ₀.symm).trans
      (imageInto_comp _ _ ((comp_cellsMarkMap hX hXI hX σ (E i)).trans
        (congrArg (cellsMarkMap hX hX) (hσE i))) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ξ₀)
  have h : ∀ i {e : pt hX b₀ ⟶ pt hX b₀}
      (ie : (cellsHom hXI hX (E i) (hs i) (hb i)).obj η ≅ e), _ = _ := fun i e ie =>
    (imageInto_changeMiddle _ (oc i) (ob i) (os i) (oc i) ie (eqToIso (eσ i (hc i) (hc i) k))
      (eqToIso (eu i)) (eqToIso (eu' i)) (eqToIso (eσ i (hc i) (hs i) u₀))
      (eqToIso (eσ i (hs i) (hc i) u₀')) φL ψL ΘI).symm.trans (hξ i)
  exact (h 0 (Iso.refl _)).trans (h 1 hf).symm

end FusionFieldTheory.Boundary
