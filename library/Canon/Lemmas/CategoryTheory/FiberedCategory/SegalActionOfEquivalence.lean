import Canon.Lemmas.CategoryTheory.FiberedCategory.SegalAction
import Mathlib.CategoryTheory.Products.Basic

/-!
# Segal's condition from an equivalence of fibres

Let `r : 𝒳 ⥤ 𝒜` be over `q : 𝒜 ⥤ 𝒟`, with strongly cocartesian lifts that `r` preserves, and let
`t : d ⟶ o`.  If the fibre over `d` is, by `r` and a functor to the fibre over `o` given by
cocartesian arrows over `t`, equivalent to the product of the fibre of `q` over `d` and the fibre
over `o`, then an object over `d` is a pair of an object of `𝒜` and an object over `o`, and an
arrow into it from anywhere is a pair of arrows.

## Main results

* `CategoryTheory.SegalAction.exists_pair_of_equivalence`: pairs exist.
* `CategoryTheory.SegalAction.existsUnique_lift_of_equivalence`: arrows into pairs are pairs.
-/

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

namespace CategoryTheory.SegalAction

open CategoryTheory.Functor Category IsHomLift

variable {𝒟 : Type u₁} [Category.{v₁} 𝒟] {𝒜 : Type u₂} [Category.{v₂} 𝒜]
  {𝒳 : Type u₃} [Category.{v₃} 𝒳]

/-- The functor of fibres induced by a functor over the base. -/
def fiberMap (r : 𝒳 ⥤ 𝒜) (q : 𝒜 ⥤ 𝒟) (d : 𝒟) : (r ⋙ q).Fiber d ⥤ q.Fiber d :=
  Fiber.inducedFunctor (F := Fiber.fiberInclusion ⋙ r)
    (Fiber.fiberInclusion_comp_eq_const (p := r ⋙ q) (S := d))

variable {q : 𝒜 ⥤ 𝒟} {r : 𝒳 ⥤ 𝒜} {o d : 𝒟} (t : d ⟶ o) {𝒴 : Type u₄} [Category.{v₄} 𝒴]
  (J : 𝒴 ⥤ (r ⋙ q).Fiber d) (G : 𝒴 ⥤ (r ⋙ q).Fiber o)
  (τ : J ⋙ Fiber.fiberInclusion ⟶ G ⋙ Fiber.fiberInclusion)
  (hτ : ∀ y, (r ⋙ q).IsStronglyCocartesian (a := Fiber.fiberInclusion.obj (J.obj y))
    (b := Fiber.fiberInclusion.obj (G.obj y)) t (τ.app y))
  [((J ⋙ fiberMap r q d).prod' G).IsEquivalence]

include hτ in
/-- A pair of an object of `𝒜` over `d` and an object over `o` comes from an object over `d`. -/
theorem exists_pair_of_equivalence (a : 𝒜) (ha : q.obj a = d) (m : (r ⋙ q).Fiber o) :
    ∃ (Y : 𝒳) (η : Y ⟶ Fiber.fiberInclusion.obj m) (α : r.obj Y ≅ a),
      (r ⋙ q).IsStronglyCocartesian t η ∧ q.IsHomLift (𝟙 d) α.hom := by
  let y := ((J ⋙ fiberMap r q d).prod' G).objPreimage (Fiber.mk ha, m)
  let e := ((J ⋙ fiberMap r q d).prod' G).objObjPreimageIso (Fiber.mk ha, m)
  let α : (fiberMap r q d).obj (J.obj y) ≅ Fiber.mk ha :=
    (CategoryTheory.Prod.fst _ _).mapIso e
  let β : G.obj y ≅ m := (CategoryTheory.Prod.snd _ _).mapIso e
  have := hτ y
  have : (r ⋙ q).IsHomLift (a := Fiber.fiberInclusion.obj (G.obj y))
    (b := Fiber.fiberInclusion.obj m) (𝟙 o) (Fiber.fiberInclusion.map β.hom) := β.hom.2
  refine ⟨Fiber.fiberInclusion.obj (J.obj y), τ.app y ≫ Fiber.fiberInclusion.map β.hom,
    Fiber.fiberInclusion.mapIso α, ?_, α.hom.2⟩
  rw [← comp_id t]
  infer_instance

include hτ in
/-- The lifting property at an object in the image of `J`. -/
theorem existsUnique_lift_obj [J.IsEquivalence]
    (hlift : ∀ (x : 𝒳) {S : 𝒟} (f : (r ⋙ q).obj x ⟶ S),
      ∃ (y : 𝒳) (φ : x ⟶ y), (r ⋙ q).IsStronglyCocartesian f φ)
    (hmap : ∀ {R S : 𝒟} (f : R ⟶ S) {x y : 𝒳} (φ : x ⟶ y),
      (r ⋙ q).IsStronglyCocartesian f φ → q.IsStronglyCocartesian f (r.map φ))
    (y : 𝒴) {X m : 𝒳} (η : Fiber.fiberInclusion.obj (J.obj y) ⟶ m)
    (hη : (r ⋙ q).IsStronglyCocartesian t η) {R : 𝒟} (f : R ⟶ d)
    (gA : r.obj X ⟶ r.obj (Fiber.fiberInclusion.obj (J.obj y))) (gm : X ⟶ m)
    (hA : q.IsHomLift f gA) (hm : (r ⋙ q).IsHomLift (f ≫ t) gm) :
    ∃! g : X ⟶ Fiber.fiberInclusion.obj (J.obj y), r.map g = gA ∧ g ≫ η = gm := by
  let fm := Fiber.fiberInclusion (p := r ⋙ q) (S := d)
  have hX : (r ⋙ q).obj X = R := domain_eq q f gA
  have hmo : (r ⋙ q).obj m = o := codomain_eq (r ⋙ q) t η
  -- the object over `o` and the comparison with the value of `G`
  have := hτ y
  let j := IsStronglyCocartesian.map (r ⋙ q) t (τ.app y) (g := 𝟙 o) (comp_id t).symm η
  let j' := IsStronglyCocartesian.map (r ⋙ q) t η (g := 𝟙 o) (comp_id t).symm (τ.app y)
  have hjj : j ≫ j' = 𝟙 _ := by
    have : (r ⋙ q).IsHomLift (𝟙 o) (𝟙 ((G ⋙ Fiber.fiberInclusion).obj y)) :=
      IsHomLift.id (G.obj y).2
    exact IsStronglyCocartesian.ext (r ⋙ q) t (τ.app y) (𝟙 o) (by simp [j, j'])
  have hjj' : j' ≫ j = 𝟙 _ := by
    have : (r ⋙ q).IsHomLift (𝟙 o) (𝟙 m) := IsHomLift.id hmo
    exact IsStronglyCocartesian.ext (r ⋙ q) t η (𝟙 o) (by simp [j, j'])
  -- a cocartesian arrow to an object in the image of `J`
  obtain ⟨X', φ, hφ'⟩ := hlift X (eqToHom hX ≫ f)
  have hφ : (r ⋙ q).IsStronglyCocartesian f φ := by
    subst hX
    simpa using hφ'
  let x := J.objPreimage (Fiber.mk (codomain_eq (r ⋙ q) f φ))
  let ix := J.objObjPreimageIso (Fiber.mk (codomain_eq (r ⋙ q) f φ))
  let i : X' ≅ fm.obj (J.obj x) := fm.mapIso ix.symm
  have hi : (r ⋙ q).IsHomLift (𝟙 d) i.hom := ix.inv.2
  let ψ : X ⟶ fm.obj (J.obj x) := φ ≫ i.hom
  have hψ : (r ⋙ q).IsStronglyCocartesian f ψ := by
    rw [← comp_id f]
    exact inferInstanceAs ((r ⋙ q).IsStronglyCocartesian (f ≫ 𝟙 d) (φ ≫ i.hom))
  have hψA := hmap f ψ hψ
  let gA' := IsStronglyCocartesian.map q f (r.map ψ) (g := 𝟙 d) (comp_id f).symm gA
  have hτx := hτ x
  let gm' := IsStronglyCocartesian.map (r ⋙ q) f ψ (g := t) (f' := f ≫ t) rfl gm
  let k := IsStronglyCocartesian.map (r ⋙ q) t (τ.app x) (g := 𝟙 o) (comp_id t).symm gm'
  let H := (J ⋙ fiberMap r q d).prod' G
  let a₁ : (fiberMap r q d).obj (J.obj x) ⟶ (fiberMap r q d).obj (J.obj y) :=
    ⟨gA', inferInstanceAs (q.IsHomLift (𝟙 d) gA')⟩
  let a₂ : G.obj x ⟶ G.obj y :=
    ⟨k ≫ j', inferInstanceAs ((r ⋙ q).IsHomLift (𝟙 o) (k ≫ j'))⟩
  obtain ⟨h, hh⟩ := H.map_surjective (X := x) (Y := y) (a₁, a₂)
  have hh₁ : r.map (fm.map (J.map h)) = gA' :=
    congrArg Fiber.fiberInclusion.map (congrArg _root_.Prod.fst hh)
  have hh₂ : Fiber.fiberInclusion.map (G.map h) = k ≫ j' :=
    congrArg Fiber.fiberInclusion.map (congrArg _root_.Prod.snd hh)
  have hnat : ∀ u : x ⟶ y, fm.map (J.map u) ≫ η =
      τ.app x ≫ Fiber.fiberInclusion.map (G.map u) ≫ j := fun u => by
    have e : fm.map (J.map u) ≫ τ.app y = τ.app x ≫ Fiber.fiberInclusion.map (G.map u) :=
      τ.naturality u
    rw [← reassoc_of% e]
    simp [j]
  refine ⟨ψ ≫ fm.map (J.map h), ⟨?_, ?_⟩, fun g ⟨hgA, hgm⟩ => ?_⟩
  · rw [r.map_comp, hh₁]
    simp [gA']
  · have e : (k ≫ j') ≫ j = k :=
      (assoc _ _ _).trans ((congrArg (k ≫ ·) hjj').trans (comp_id k))
    refine (assoc ψ _ η).trans ?_
    rw [hnat, hh₂, e]
    simp [k, gm']
  · have hg : (r ⋙ q).IsHomLift f g := by
      have : q.IsHomLift f (r.map g) := hgA ▸ hA
      exact isHomLift_of_map f g
    let g' := IsStronglyCocartesian.map (r ⋙ q) f ψ (g := 𝟙 d) (comp_id f).symm g
    let g'' : J.obj x ⟶ J.obj y := ⟨g', inferInstanceAs ((r ⋙ q).IsHomLift (𝟙 d) g')⟩
    obtain ⟨h', hh'⟩ := J.map_surjective g''
    have hh'₀ : fm.map (J.map h') = g' := congrArg Fiber.fiberInclusion.map hh'
    suffices h' = h by
      rw [← this, hh'₀]
      simp [g']
    refine H.map_injective (Prod.ext (Fiber.hom_ext ?_) (Fiber.hom_ext ?_))
    · change r.map (fm.map (J.map h')) = r.map (fm.map (J.map h))
      rw [hh₁, hh'₀]
      have := isHomLift_map (q := q) (r := r) (𝟙 d) g'
      refine IsStronglyCocartesian.ext q f (r.map ψ) (𝟙 d) ?_
      rw [← r.map_comp]
      simpa [g', gA'] using hgA
    · change Fiber.fiberInclusion.map (G.map h') = Fiber.fiberInclusion.map (G.map h)
      have e : Fiber.fiberInclusion.map (G.map h') ≫ j = k := by
        have : (r ⋙ q).IsHomLift (a := Fiber.fiberInclusion.obj (G.obj x))
          (b := Fiber.fiberInclusion.obj (G.obj y)) (𝟙 o)
          (Fiber.fiberInclusion.map (G.map h')) := (G.map h').2
        refine IsStronglyCocartesian.ext (r ⋙ q) t (τ.app x) (𝟙 o) ?_
        rw [← hnat, hh'₀]
        simp only [k, IsStronglyCocartesian.fac]
        refine IsStronglyCocartesian.ext (r ⋙ q) f ψ t ?_
        simp [g', gm', hgm]
      rw [hh₂, ← e, assoc, hjj]
      exact (comp_id _).symm

include hτ in
/-- An arrow into an object over `d` is a pair of arrows. -/
theorem existsUnique_lift_of_equivalence [J.IsEquivalence]
    (hlift : ∀ (x : 𝒳) {S : 𝒟} (f : (r ⋙ q).obj x ⟶ S),
      ∃ (y : 𝒳) (φ : x ⟶ y), (r ⋙ q).IsStronglyCocartesian f φ)
    (hmap : ∀ {R S : 𝒟} (f : R ⟶ S) {x y : 𝒳} (φ : x ⟶ y),
      (r ⋙ q).IsStronglyCocartesian f φ → q.IsStronglyCocartesian f (r.map φ))
    {X Y m : 𝒳} (η : Y ⟶ m) (hη : (r ⋙ q).IsStronglyCocartesian t η) {R : 𝒟} (f : R ⟶ d)
    (gA : r.obj X ⟶ r.obj Y) (gm : X ⟶ m) (hA : q.IsHomLift f gA)
    (hm : (r ⋙ q).IsHomLift (f ≫ t) gm) :
    ∃! g : X ⟶ Y, r.map g = gA ∧ g ≫ η = gm := by
  let Y' : (r ⋙ q).Fiber d := Fiber.mk (domain_eq (r ⋙ q) t η)
  let e : J.obj (J.objPreimage Y') ≅ Y' := J.objObjPreimageIso Y'
  let e₀ : Fiber.fiberInclusion.obj (J.obj (J.objPreimage Y')) ≅ Y :=
    Fiber.fiberInclusion.mapIso e
  have : (r ⋙ q).IsHomLift (𝟙 d) e₀.hom := e.hom.2
  have : (r ⋙ q).IsHomLift (𝟙 d) e₀.inv := e.inv.2
  have hη' : (r ⋙ q).IsStronglyCocartesian t (e₀.hom ≫ η) := by
    rw [← id_comp t]
    infer_instance
  have hA' : q.IsHomLift f (gA ≫ r.map e₀.inv) := by
    have := isHomLift_map (q := q) (r := r) (𝟙 d) e₀.inv
    infer_instance
  obtain ⟨g, ⟨hg₁, hg₂⟩, huniq⟩ := existsUnique_lift_obj t J G τ hτ hlift hmap (J.objPreimage Y')
    (e₀.hom ≫ η) hη' f (gA ≫ r.map e₀.inv) gm hA' hm
  refine ⟨g ≫ e₀.hom, ⟨?_, by rw [assoc, hg₂]⟩, fun g' ⟨h₁, h₂⟩ => ?_⟩
  · rw [r.map_comp, hg₁, assoc, ← r.map_comp, e₀.inv_hom_id, r.map_id, comp_id]
  · rw [← huniq (g' ≫ e₀.inv) ⟨by rw [r.map_comp, h₁], by simp [h₂]⟩]
    simp

end CategoryTheory.SegalAction
