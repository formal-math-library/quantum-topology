import Mathlib.CategoryTheory.FiberedCategory.Cocartesian
import Mathlib.CategoryTheory.FiberedCategory.Fiber

/-!
# Segal's condition from a family of functors of fibres
-/

universe v₁ v₂ v₃ u₁ u₂ u₃ w

open CategoryTheory CategoryTheory.Functor Category IsHomLift

namespace ComplementaryLemmas

namespace CoherentModules

variable {𝒟 : Type u₁} [Category.{v₁} 𝒟] {𝒜 : Type u₂} [Category.{v₂} 𝒜] {q : 𝒜 ⥤ 𝒟}
  {d : 𝒟} {I : Type w} {o : I → 𝒟} (t : ∀ i, d ⟶ o i) {𝒴 : Type u₃} [Category.{v₃} 𝒴]
  (J : 𝒴 ⥤ q.Fiber d) (G : ∀ i, 𝒴 ⥤ q.Fiber (o i))
  (τ : ∀ i, J ⋙ Fiber.fiberInclusion ⟶ G i ⋙ Fiber.fiberInclusion)
  (hτ : ∀ i y, q.IsStronglyCocartesian (a := Fiber.fiberInclusion.obj (J.obj y))
    (b := Fiber.fiberInclusion.obj ((G i).obj y)) (t i) ((τ i).app y))

include hτ in
/-- The lifting property at an object in the image of `J`. -/
theorem existsUnique_family_obj [J.IsEquivalence]
    (hG : ∀ (y y' : 𝒴) (g : ∀ i, (G i).obj y ⟶ (G i).obj y'), ∃! h : y ⟶ y', ∀ i, (G i).map h = g i)
    (hlift : ∀ (x : 𝒜) {S : 𝒟} (f : q.obj x ⟶ S),
      ∃ (y : 𝒜) (φ : x ⟶ y), q.IsStronglyCocartesian f φ)
    (y : 𝒴) {x : I → 𝒜} (η : ∀ i, Fiber.fiberInclusion.obj (J.obj y) ⟶ x i)
    (hη : ∀ i, q.IsStronglyCocartesian (t i) (η i)) {u : 𝒜} {R : 𝒟} (hu : q.obj u = R) (f : R ⟶ d)
    (g : ∀ i, u ⟶ x i) (hg : ∀ i, q.IsHomLift (f ≫ t i) (g i)) :
    ∃! k : u ⟶ Fiber.fiberInclusion.obj (J.obj y), q.IsHomLift f k ∧ ∀ i, k ≫ η i = g i := by
  let fm := Fiber.fiberInclusion (p := q) (S := d)
  have hxo : ∀ i, q.obj (x i) = o i := fun i => codomain_eq q (t i) (η i)
  -- the comparison with the values of the functors
  let j := fun i => IsStronglyCocartesian.map q (t i) ((τ i).app y) (g := 𝟙 (o i))
    (comp_id (t i)).symm (η i)
  let j' := fun i => IsStronglyCocartesian.map q (t i) (η i) (g := 𝟙 (o i))
    (comp_id (t i)).symm ((τ i).app y)
  have hjj : ∀ i, j i ≫ j' i = 𝟙 _ := fun i => by
    have : q.IsHomLift (𝟙 (o i)) (𝟙 ((G i ⋙ Fiber.fiberInclusion).obj y)) :=
      IsHomLift.id ((G i).obj y).2
    exact IsStronglyCocartesian.ext q (t i) ((τ i).app y) (𝟙 (o i)) (by simp [j, j'])
  have hjj' : ∀ i, j' i ≫ j i = 𝟙 _ := fun i => by
    have : q.IsHomLift (𝟙 (o i)) (𝟙 (x i)) := IsHomLift.id (hxo i)
    exact IsStronglyCocartesian.ext q (t i) (η i) (𝟙 (o i)) (by simp [j, j'])
  -- a cocartesian arrow to an object in the image of `J`
  obtain ⟨X', φ, hφ'⟩ := hlift u (eqToHom hu ≫ f)
  have hφ : q.IsStronglyCocartesian f φ := by
    subst hu
    simpa using hφ'
  let z := J.objPreimage (Fiber.mk (codomain_eq q f φ))
  let iz := J.objObjPreimageIso (Fiber.mk (codomain_eq q f φ))
  let i₀ : X' ≅ fm.obj (J.obj z) := fm.mapIso iz.symm
  have hi : q.IsHomLift (𝟙 d) i₀.hom := iz.inv.2
  let ψ : u ⟶ fm.obj (J.obj z) := φ ≫ i₀.hom
  have hψ : q.IsStronglyCocartesian f ψ := by
    rw [← comp_id f]
    exact inferInstanceAs (q.IsStronglyCocartesian (f ≫ 𝟙 d) (φ ≫ i₀.hom))
  let g' := fun i => IsStronglyCocartesian.map q f ψ (g := t i) (f' := f ≫ t i) rfl (g i)
  let k := fun i => IsStronglyCocartesian.map q (t i) ((τ i).app z) (g := 𝟙 (o i))
    (comp_id (t i)).symm (g' i)
  obtain ⟨h, hh, huniq⟩ := hG z y fun i =>
    ⟨k i ≫ j' i, inferInstanceAs (q.IsHomLift (𝟙 (o i)) (k i ≫ j' i))⟩
  have hh₂ : ∀ i, Fiber.fiberInclusion.map ((G i).map h) = k i ≫ j' i := fun i =>
    congrArg Fiber.fiberInclusion.map (hh i)
  have hnat : ∀ (m : z ⟶ y) (i : I), fm.map (J.map m) ≫ η i =
      (τ i).app z ≫ Fiber.fiberInclusion.map ((G i).map m) ≫ j i := fun m i => by
    have e : fm.map (J.map m) ≫ (τ i).app y =
      (τ i).app z ≫ Fiber.fiberInclusion.map ((G i).map m) := (τ i).naturality m
    rw [← reassoc_of% e]
    simp [j]
  have hJ : ∀ m : z ⟶ y, q.IsHomLift (𝟙 d) (fm.map (J.map m)) := fun m => (J.map m).2
  refine ⟨ψ ≫ fm.map (J.map h), ⟨?_, fun i => ?_⟩, fun g₁ ⟨hg₁, hgi⟩ => ?_⟩
  · have := hJ h
    rw [← comp_id f]
    exact inferInstanceAs (q.IsHomLift (f ≫ 𝟙 d) (ψ ≫ fm.map (J.map h)))
  · have e : (k i ≫ j' i) ≫ j i = k i :=
      (assoc _ _ _).trans ((congrArg (k i ≫ ·) (hjj' i)).trans (comp_id (k i)))
    refine (assoc ψ _ (η i)).trans ?_
    rw [hnat, hh₂, e]
    simp [k, g']
  · let g₂ := IsStronglyCocartesian.map q f ψ (g := 𝟙 d) (comp_id f).symm g₁
    let g₃ : J.obj z ⟶ J.obj y := ⟨g₂, inferInstanceAs (q.IsHomLift (𝟙 d) g₂)⟩
    obtain ⟨h', hh'⟩ := J.map_surjective g₃
    have hh'₀ : fm.map (J.map h') = g₂ := congrArg Fiber.fiberInclusion.map hh'
    suffices h' = h by
      rw [← this, hh'₀]
      simp [g₂]
    refine huniq h' fun i => Fiber.hom_ext ?_
    change Fiber.fiberInclusion.map ((G i).map h') = k i ≫ j' i
    have e : Fiber.fiberInclusion.map ((G i).map h') ≫ j i = k i := by
      have : q.IsHomLift (a := Fiber.fiberInclusion.obj ((G i).obj z))
        (b := Fiber.fiberInclusion.obj ((G i).obj y)) (𝟙 (o i))
        (Fiber.fiberInclusion.map ((G i).map h')) := ((G i).map h').2
      refine IsStronglyCocartesian.ext q (t i) ((τ i).app z) (𝟙 (o i)) ?_
      rw [← hnat, hh'₀]
      simp only [k, IsStronglyCocartesian.fac]
      refine IsStronglyCocartesian.ext q f ψ (t i) ?_
      simp [g₂, g', hgi]
    rw [← e, assoc, hjj]
    exact (comp_id _).symm

include hτ in
/-- An arrow into an object over `d` is a family of arrows. -/
theorem existsUnique_family_lift [J.IsEquivalence]
    (hG : ∀ (y y' : 𝒴) (g : ∀ i, (G i).obj y ⟶ (G i).obj y'), ∃! h : y ⟶ y', ∀ i, (G i).map h = g i)
    (hlift : ∀ (x : 𝒜) {S : 𝒟} (f : q.obj x ⟶ S),
      ∃ (y : 𝒜) (φ : x ⟶ y), q.IsStronglyCocartesian f φ)
    {v : 𝒜} (hv : q.obj v = d) {x : I → 𝒜} (η : ∀ i, v ⟶ x i)
    (hη : ∀ i, q.IsStronglyCocartesian (t i) (η i)) {u : 𝒜} {R : 𝒟} (hu : q.obj u = R) (f : R ⟶ d)
    (g : ∀ i, u ⟶ x i) (hg : ∀ i, q.IsHomLift (f ≫ t i) (g i)) :
    ∃! k : u ⟶ v, q.IsHomLift f k ∧ ∀ i, k ≫ η i = g i := by
  let e : J.obj (J.objPreimage (Fiber.mk hv)) ≅ Fiber.mk hv := J.objObjPreimageIso _
  let e₀ : Fiber.fiberInclusion.obj (J.obj (J.objPreimage (Fiber.mk hv))) ≅ v :=
    Fiber.fiberInclusion.mapIso e
  have : q.IsHomLift (𝟙 d) e₀.hom := e.hom.2
  have : q.IsHomLift (𝟙 d) e₀.inv := e.inv.2
  have hη' : ∀ i, q.IsStronglyCocartesian (t i) (e₀.hom ≫ η i) := fun i => by
    have := hη i
    rw [← id_comp (t i)]
    infer_instance
  obtain ⟨k, ⟨hk, hki⟩, huniq⟩ := existsUnique_family_obj t J G τ hτ hG hlift
    (J.objPreimage (Fiber.mk hv)) (fun i => e₀.hom ≫ η i) hη' hu f g hg
  refine ⟨k ≫ e₀.hom, ⟨?_, fun i => by rw [assoc, hki]⟩, fun k' ⟨hk', hki'⟩ => ?_⟩
  · rw [← comp_id f]
    infer_instance
  · rw [← huniq (k' ≫ e₀.inv) ⟨?_, fun i => by simp [hki']⟩]
    · simp
    · rw [← comp_id f]
      infer_instance

include hτ in
/-- A family of objects comes from an object over `d`. -/
theorem exists_family_of_surjective (x : I → 𝒜) (hx : ∀ i, q.obj (x i) = o i)
    (hG : ∃ y : 𝒴, ∀ i, Nonempty ((G i).obj y ≅ Fiber.mk (hx i))) :
    ∃ (v : 𝒜) (η : ∀ i, v ⟶ x i), q.obj v = d ∧ ∀ i, q.IsStronglyCocartesian (t i) (η i) := by
  obtain ⟨y, e⟩ := hG
  refine ⟨Fiber.fiberInclusion.obj (J.obj y), fun i => (τ i).app y ≫
    Fiber.fiberInclusion.map (e i).some.hom, (J.obj y).2, fun i => ?_⟩
  have := hτ i y
  have : q.IsHomLift (a := Fiber.fiberInclusion.obj ((G i).obj y)) (b := x i) (𝟙 (o i))
    (Fiber.fiberInclusion.map (e i).some.hom) := (e i).some.hom.2
  have : IsIso (Fiber.fiberInclusion.map (e i).some.hom) := inferInstance
  rw [← comp_id (t i)]
  exact inferInstanceAs (q.IsStronglyCocartesian (t i ≫ 𝟙 (o i)) ((τ i).app y ≫
    Fiber.fiberInclusion.map (e i).some.hom))

end CoherentModules

end ComplementaryLemmas
