import Mathlib.CategoryTheory.FiberedCategory.Cartesian
import Mathlib.CategoryTheory.FiberedCategory.Cocartesian
import Mathlib.CategoryTheory.FiberedCategory.Fiber
import Mathlib.CategoryTheory.Localization.Predicate

/-!
# Cartesian arrows from derived counits

Let two fibres of a functor be localisations of categories `FA` and `FB`, and let transport
between them along an arrow of the base come from a functor `F` on these categories, with a
functor `G` back, a zigzag in place of a unit and a natural counit.  When the triangle composites
are inverted, a coCartesian arrow at a value of `G` followed by the counit is Cartesian.  This is
the criterion of `Adjunction.isCartesian_counit` without a choice of the derived adjunction.

## Main results

* `CategoryTheory.Functor.isCartesian_of_zigzag`.
-/

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

namespace CategoryTheory

open Functor

variable {𝒳 : Type u₁} [Category.{v₁} 𝒳] {𝒮 : Type u₂} [Category.{v₂} 𝒮] {P : 𝒳 ⥤ 𝒮}
  {R T : 𝒮} {φ : R ⟶ T} {FA : Type u₃} [Category.{v₃} FA] {FB : Type u₄} [Category.{v₄} FB]
  {WA : MorphismProperty FA} {WB : MorphismProperty FB}
  (GA : FA ⥤ P.Fiber R) [GA.IsLocalization WA] (GB : FB ⥤ P.Fiber T) [GB.IsLocalization WB]

/-- **A coCartesian arrow followed by a derived counit is Cartesian.** -/
theorem Functor.isCartesian_of_zigzag (F : FA ⥤ FB) (G : FB ⥤ FA)
    (hF : WA.IsInvertedBy (F ⋙ GB)) (hG : WB.IsInvertedBy (G ⋙ GA))
    (η : GA ⋙ Fiber.fiberInclusion ⟶ F ⋙ GB ⋙ Fiber.fiberInclusion)
    (hη : ∀ a, P.IsStronglyCocartesian φ (η.app a))
    {R₀ : FA ⥤ FA} (τ : R₀ ⟶ 𝟭 FA) (hτ : ∀ a, WA (τ.app a)) (ρ : R₀ ⟶ F ⋙ G)
    (c : G ⋙ F ⟶ 𝟭 FB) (h₁ : ∀ a, F.map (ρ.app a) ≫ c.app (F.obj a) = F.map (τ.app a))
    (z : FB) (h₂ : IsIso (GA.map (ρ.app (G.obj z) ≫ G.map (c.app z)))) :
    P.IsCartesian φ (η.app (G.obj z) ≫ Fiber.fiberInclusion.map (GB.map (c.app z))) := by
  have := Localization.inverts GA WA
  have := Localization.essSurj GA WA
  have : ∀ a, IsIso (GA.map (τ.app a)) := fun a => Localization.inverts GA WA _ (hτ a)
  have : ∀ a, IsIso (GB.map (F.map (τ.app a))) := fun a => hF _ (hτ a)
  let Φ := Localization.lift (F ⋙ GB) hF GA
  let Ψ := Localization.lift (G ⋙ GA) hG GB
  let s : GA ⋙ Φ ≅ F ⋙ GB := Localization.fac (F ⋙ GB) hF GA
  let t : GB ⋙ Ψ ≅ G ⋙ GA := Localization.fac (G ⋙ GA) hG GB
  let P' {a b : FA} (x : GA.obj a ⟶ GA.obj b) : GB.obj (F.obj a) ⟶ GB.obj (F.obj b) :=
    s.inv.app a ≫ Φ.map x ≫ s.hom.app b
  let R' {y y' : FB} (x : GB.obj y ⟶ GB.obj y') : GA.obj (G.obj y) ⟶ GA.obj (G.obj y') :=
    t.inv.app y ≫ Ψ.map x ≫ t.hom.app y'
  have P'comp : ∀ {a b d : FA} (x : GA.obj a ⟶ GA.obj b) (x' : GA.obj b ⟶ GA.obj d),
      P' (x ≫ x') = P' x ≫ P' x' := fun x x' => by simp [P']
  have R'comp : ∀ {a b d : FB} (x : GB.obj a ⟶ GB.obj b) (x' : GB.obj b ⟶ GB.obj d),
      R' (x ≫ x') = R' x ≫ R' x' := fun x x' => by simp [R']
  have P'map : ∀ {a b : FA} (f : a ⟶ b), P' (GA.map f) = GB.map (F.map f) := fun f =>
    (congrArg (s.inv.app _ ≫ ·) (s.hom.naturality f)).trans (s.inv_hom_id_app_assoc _ _)
  have R'map : ∀ {a b : FB} (f : a ⟶ b), R' (GB.map f) = GA.map (G.map f) := fun f =>
    (congrArg (t.inv.app _ ≫ ·) (t.hom.naturality f)).trans (t.inv_hom_id_app_assoc _ _)
  let u (a : FA) : GA.obj a ⟶ GA.obj (G.obj (F.obj a)) :=
    CategoryTheory.inv (GA.map (τ.app a)) ≫ GA.map (ρ.app a)
  have hu' : ∀ {a b : FA} (f : a ⟶ b), GA.map f ≫ u b = u a ≫ GA.map (G.map (F.map f)) :=
    fun {a b} f => by
      have h := τ.naturality f
      simp only [Functor.id_map] at h
      rw [← cancel_epi (GA.map (τ.app a)), ← Functor.map_comp_assoc, ← h, Functor.map_comp,
        Category.assoc, IsIso.hom_inv_id_assoc, ← Functor.map_comp, ρ.naturality, Category.assoc,
        IsIso.hom_inv_id_assoc, Functor.map_comp]
      rfl
  have hs : ∀ {a b : FA} (f : a ⟶ b),
      GB.map (F.map f) ≫ s.inv.app b = s.inv.app a ≫ Φ.map (GA.map f) := fun f => s.inv.naturality f
  have ht : ∀ {a b : FB} (f : a ⟶ b),
      GA.map (G.map f) ≫ t.inv.app b = t.inv.app a ≫ Ψ.map (GB.map f) := fun f => t.inv.naturality f
  have hs' : ∀ {a b : FA} (f : a ⟶ b),
      Φ.map (GA.map f) ≫ s.hom.app b = s.hom.app a ≫ GB.map (F.map f) := fun f => s.hom.naturality f
  have ht' : ∀ {a b : FB} (f : a ⟶ b),
      Ψ.map (GB.map f) ≫ t.hom.app b = t.hom.app a ≫ GA.map (G.map f) := fun f => t.hom.naturality f
  -- the unit is natural on the localisation
  let τ₀ : GA ⋙ 𝟭 (P.Fiber R) ⟶ GA ⋙ Φ ⋙ Ψ :=
    { app := fun a => u a ≫ t.inv.app (F.obj a) ≫ Ψ.map (s.inv.app a)
      naturality := fun a b f => by
        simp only [Functor.comp_map, Functor.id_map, Category.assoc]
        rw [reassoc_of% hu' f, reassoc_of% ht (F.map f), ← Ψ.map_comp, hs f, Ψ.map_comp] }
  let _ : Localization.Lifting GA WA (GA ⋙ 𝟭 (P.Fiber R)) (𝟭 (P.Fiber R)) := ⟨Iso.refl _⟩
  let _ : Localization.Lifting GA WA (GA ⋙ Φ ⋙ Ψ) (Φ ⋙ Ψ) := ⟨Iso.refl _⟩
  let α := Localization.liftNatTrans GA WA (GA ⋙ 𝟭 _) (GA ⋙ Φ ⋙ Ψ) (𝟭 _) (Φ ⋙ Ψ) τ₀
  have N₁ : ∀ {a b : FA} (x : GA.obj a ⟶ GA.obj b), x ≫ u b = u a ≫ R' (P' x) := fun {a b} x => by
    have hα : ∀ a, α.app (GA.obj a) = u a ≫ t.inv.app (F.obj a) ≫ Ψ.map (s.inv.app a) :=
      fun a => (Localization.liftNatTrans_app GA WA _ _ _ _ τ₀ a).trans
        ((Category.id_comp _).trans (Category.comp_id _))
    have h : x ≫ α.app (GA.obj b) = α.app (GA.obj a) ≫ Ψ.map (Φ.map x) := α.naturality x
    simp only [hα, Category.assoc] at h
    rw [← cancel_mono (t.inv.app (F.obj b) ≫ Ψ.map (s.inv.app b))]
    simp only [R', P', Category.assoc, Functor.map_comp, Iso.hom_inv_id_app_assoc]
    rw [h, ← Functor.map_comp Ψ (s.hom.app b), Iso.hom_inv_id_app]
    simp
  -- the counit is natural on the localisation
  let c₀ : GB ⋙ Ψ ⋙ Φ ⟶ GB ⋙ 𝟭 (P.Fiber T) :=
    { app := fun y => Φ.map (t.hom.app y) ≫ s.hom.app (G.obj y) ≫ GB.map (c.app y)
      naturality := fun a b f => by
        simp only [Functor.comp_map, Functor.id_map, Category.assoc]
        rw [← Φ.map_comp_assoc, ht' f, Φ.map_comp, Category.assoc, reassoc_of% hs' (G.map f),
          ← GB.map_comp, ← GB.map_comp]
        exact congrArg (fun w => _ ≫ _ ≫ GB.map w) (c.naturality f) }
  let _ : Localization.Lifting GB WB (GB ⋙ Ψ ⋙ Φ) (Ψ ⋙ Φ) := ⟨Iso.refl _⟩
  let _ : Localization.Lifting GB WB (GB ⋙ 𝟭 (P.Fiber T)) (𝟭 (P.Fiber T)) := ⟨Iso.refl _⟩
  let β := Localization.liftNatTrans GB WB (GB ⋙ Ψ ⋙ Φ) (GB ⋙ 𝟭 _) (Ψ ⋙ Φ) (𝟭 _) c₀
  have N₂ : ∀ {y y' : FB} (x : GB.obj y ⟶ GB.obj y'),
      P' (R' x) ≫ GB.map (c.app y') = GB.map (c.app y) ≫ x := fun {y y'} x => by
    have hβ : ∀ y, β.app (GB.obj y) =
        Φ.map (t.hom.app y) ≫ s.hom.app (G.obj y) ≫ GB.map (c.app y) :=
      fun y => (Localization.liftNatTrans_app GB WB _ _ _ _ c₀ y).trans
        ((Category.id_comp _).trans (Category.comp_id _))
    have h : Φ.map (Ψ.map x) ≫ β.app (GB.obj y') = β.app (GB.obj y) ≫ x := β.naturality x
    simp only [hβ, Category.assoc] at h
    rw [← cancel_epi (Φ.map (t.hom.app y) ≫ s.hom.app (G.obj y))]
    simp only [R', P', Category.assoc, Functor.map_comp, Iso.hom_inv_id_app_assoc]
    rw [← Φ.map_comp_assoc (t.hom.app y), Iso.hom_inv_id_app]
    simpa using h
  -- the coCartesian arrows are natural on the localisation
  let I : P.Fiber R ⥤ 𝒳 := Fiber.fiberInclusion
  let J : P.Fiber T ⥤ 𝒳 := Fiber.fiberInclusion
  let η₀ : GA ⋙ I ⟶ GA ⋙ Φ ⋙ J :=
    { app := fun a => η.app a ≫ J.map (s.inv.app a)
      naturality := fun a b f => by
        have h : I.map (GA.map f) ≫ η.app b = η.app a ≫ J.map (GB.map (F.map f)) := η.naturality f
        simp only [Functor.comp_map, Category.assoc]
        rw [reassoc_of% h, ← J.map_comp, ← J.map_comp, hs] }
  let _ : Localization.Lifting GA WA (GA ⋙ I) I := ⟨Iso.refl _⟩
  let _ : Localization.Lifting GA WA (GA ⋙ Φ ⋙ J) (Φ ⋙ J) := ⟨Iso.refl _⟩
  let γ := Localization.liftNatTrans GA WA (GA ⋙ I) (GA ⋙ Φ ⋙ J) I (Φ ⋙ J) η₀
  have N₃ : ∀ {a b : FA} (x : GA.obj a ⟶ GA.obj b),
      I.map x ≫ η.app b = η.app a ≫ J.map (P' x) := fun {a b} x => by
    have hγ : ∀ a, γ.app (GA.obj a) = η.app a ≫ J.map (s.inv.app a) :=
      fun a => (Localization.liftNatTrans_app GA WA _ _ _ _ η₀ a).trans
        ((Category.id_comp _).trans (Category.comp_id _))
    have h : I.map x ≫ γ.app (GA.obj b) = γ.app (GA.obj a) ≫ J.map (Φ.map x) := γ.naturality x
    simp only [hγ, Category.assoc] at h
    rw [← cancel_mono (J.map (s.inv.app b))]
    simp only [P', Category.assoc, Functor.map_comp]
    rw [h, ← Functor.map_comp J (s.hom.app b), Iso.hom_inv_id_app, J.map_id]
    simp
  -- composition with the counit is bijective
  have hbij : ∀ a, Function.Bijective
      fun x : GA.obj a ⟶ GA.obj (G.obj z) => P' x ≫ GB.map (c.app z) := by
    intro a
    have hu : P' (u a) ≫ GB.map (c.app (F.obj a)) = 𝟙 _ := by
      rw [P'comp, P'map, Category.assoc, ← Functor.map_comp, h₁,
        ← P'map (τ.app a), ← P'comp, IsIso.inv_hom_id]
      simpa [P'] using s.inv_hom_id_app a
    have hz : IsIso (u (G.obj z) ≫ GA.map (G.map (c.app z))) := by
      rw [Category.assoc, ← Functor.map_comp]
      infer_instance
    refine ⟨fun x x' e => ?_, fun y => ⟨u a ≫ R' y, ?_⟩⟩
    · rw [← cancel_mono (u (G.obj z) ≫ GA.map (G.map (c.app z))), reassoc_of% N₁ x,
        reassoc_of% N₁ x', ← R'map, ← R'comp, ← R'comp]
      exact congrArg (fun w => u a ≫ R' w) e
    · dsimp only
      rw [P'comp, Category.assoc]
      exact (congrArg (P' (u a) ≫ ·) (N₂ y)).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ y) hu).trans (Category.id_comp y)))
  have := hη (G.obj z)
  have hc : P.IsHomLift (𝟙 T) (Fiber.fiberInclusion.map (GB.map (c.app z))) := (GB.map (c.app z)).2
  have key : ∀ {a : FA} (x : GA.obj a ⟶ GA.obj (G.obj z)),
      I.map x ≫ η.app (G.obj z) ≫ J.map (GB.map (c.app z)) =
        η.app a ≫ J.map (P' x ≫ GB.map (c.app z)) := fun x => by
    rw [reassoc_of% N₃ x, ← J.map_comp]
  refine { universal_property := fun {w} φ' hφ' => ?_ }
  let wf : P.Fiber R := Fiber.mk (IsHomLift.domain_eq P φ φ')
  let a := GA.objPreimage wf
  let i : GA.obj a ≅ wf := GA.objObjPreimageIso wf
  let i' : I.obj (GA.obj a) ⟶ w := I.map i.hom
  have hi : P.IsHomLift (𝟙 R) i' := i.hom.2
  have : P.IsHomLift φ (i' ≫ φ') := inferInstance
  have := hη a
  let ψ := IsCocartesian.map P φ (η.app a) (i' ≫ φ')
  have hψ : P.IsHomLift (𝟙 T) ψ := inferInstance
  let ψf : GB.obj (F.obj a) ⟶ GB.obj z := ⟨ψ, hψ⟩
  obtain ⟨x, hx⟩ := (hbij a).2 ψf
  dsimp only at hx
  have hfac : η.app a ≫ J.map ψf = i' ≫ φ' := IsCocartesian.fac P φ (η.app a) _
  refine ⟨I.map (i.inv ≫ x), ⟨(i.inv ≫ x).2, ?_⟩, fun χ ⟨hχ, hχe⟩ => ?_⟩
  · refine (congrArg (· ≫ _) (I.map_comp i.inv x)).trans ((Category.assoc _ _ _).trans ?_)
    refine (congrArg (I.map i.inv ≫ ·) ((key x).trans ((congrArg (fun g => η.app a ≫ J.map g)
      hx).trans hfac))).trans ?_
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ φ') ((I.map_comp i.inv i.hom).symm.trans
      ((congrArg I.map i.inv_hom_id).trans (I.map_id wf)))).trans (Category.id_comp φ'))
  · let χ₁ : wf ⟶ GA.obj (G.obj z) := ⟨χ, hχ⟩
    suffices i.hom ≫ χ₁ = x by
      rw [← this, Iso.inv_hom_id_assoc]
      rfl
    refine (hbij a).1 ?_
    dsimp only
    rw [hx]
    have h₂ : P.IsHomLift (𝟙 T) (J.map (P' (i.hom ≫ χ₁) ≫ GB.map (c.app z))) :=
      (P' (i.hom ≫ χ₁) ≫ GB.map (c.app z)).2
    refine Fiber.hom_ext ?_
    have h₃ : P.IsHomLift (𝟙 T) (J.map ψf) := hψ
    refine IsCocartesian.ext P φ (η.app a) _ _ ?_
    rw [hfac, ← key, I.map_comp, Category.assoc]
    exact congrArg (I.map i.hom ≫ ·) hχe

end CategoryTheory
