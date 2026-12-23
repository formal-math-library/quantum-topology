import Canon.Lemmas.CategoryTheory.FiberedCategory.SegalAction
import Canon.Lemmas.CategoryTheory.FiberedCategory.UniversalAlong

/-!
# Actions on families

Let a category that is tensored also lie over a parameter of a family.  Then the objects that act
keep the parameter and the coCartesian arrows along it.

## Main results

* `CategoryTheory.SegalAction.IsTensored.nonempty_parameter_iso`
* `CategoryTheory.SegalAction.IsTensored.isCocart_valueMap`
-/

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

namespace CategoryTheory

open CategoryTheory.Functor Category

section Cocart

variable {𝒳 : Type u₁} [Category.{v₁} 𝒳] {ℬ : Type u₂} [Category.{v₂} ℬ] {F : 𝒳 ⥤ ℬ} {a b c : 𝒳}

/-- An arrow that is strongly coCartesian over its image. -/
def Functor.IsCocart (F : 𝒳 ⥤ ℬ) {a b : 𝒳} (φ : a ⟶ b) : Prop :=
  F.IsStronglyCocartesian (F.map φ) φ

/-- A strongly coCartesian arrow is so over its image. -/
theorem Functor.IsCocart.of_isStronglyCocartesian {R S : ℬ} {f : R ⟶ S} {φ : a ⟶ b}
    (h : F.IsStronglyCocartesian f φ) : F.IsCocart φ := by
  subst_hom_lift F f φ
  exact h

/-- It is strongly coCartesian over every arrow that it lies over. -/
theorem Functor.IsCocart.isStronglyCocartesian {R S : ℬ} {φ : a ⟶ b} (h : F.IsCocart φ)
    (f : R ⟶ S) [F.IsHomLift f φ] : F.IsStronglyCocartesian f φ := by
  subst_hom_lift F f φ
  exact h

/-- CoCartesian arrows compose. -/
theorem Functor.IsCocart.comp {φ : a ⟶ b} {ψ : b ⟶ c} (h : F.IsCocart φ) (h' : F.IsCocart ψ) :
    F.IsCocart (φ ≫ ψ) := by
  have : F.IsStronglyCocartesian (F.map φ) φ := h
  have : F.IsStronglyCocartesian (F.map ψ) ψ := h'
  exact .of_isStronglyCocartesian (f := F.map φ ≫ F.map ψ) inferInstance

/-- What follows a coCartesian arrow is coCartesian if the composite is. -/
theorem Functor.IsCocart.of_comp {φ : a ⟶ b} {ψ : b ⟶ c} (h : F.IsCocart φ)
    (h' : F.IsCocart (φ ≫ ψ)) : F.IsCocart ψ := by
  have : F.IsStronglyCocartesian (F.map φ) φ := h
  have : F.IsStronglyCocartesian (F.map φ ≫ F.map ψ) (φ ≫ ψ) := h'.isStronglyCocartesian _
  exact IsStronglyCocartesian.of_comp (p := F) (f := F.map φ) (φ := φ)

/-- Isomorphisms are coCartesian. -/
theorem Functor.IsCocart.of_isIso (φ : a ⟶ b) [IsIso φ] : F.IsCocart φ :=
  IsStronglyCocartesian.of_isIso F (F.map φ) φ

/-- A coCartesian arrow with an invertible image is invertible. -/
theorem Functor.IsCocart.isIso {φ : a ⟶ b} (h : F.IsCocart φ) [IsIso (F.map φ)] : IsIso φ :=
  have : F.IsStronglyCocartesian (F.map φ) φ := h
  IsStronglyCocartesian.isIso_of_base_isIso F (F.map φ) φ

/-- An arrow over its own image factors through a coCartesian one. -/
theorem Functor.IsCocart.existsUnique {φ : a ⟶ b} (h : F.IsCocart φ) (ψ : a ⟶ c)
    (g : F.obj b ⟶ F.obj c) (w : F.map φ ≫ g = F.map ψ) :
    ∃! χ : b ⟶ c, F.map χ = g ∧ φ ≫ χ = ψ := by
  have : F.IsStronglyCocartesian (F.map φ) φ := h
  have : F.IsHomLift (F.map φ ≫ g) ψ := w ▸ IsHomLift.map ψ
  obtain ⟨χ, ⟨h₁, h₂⟩, hu⟩ := IsStronglyCocartesian.universal_property F (F.map φ) φ g _ rfl ψ
  exact ⟨χ, ⟨(IsHomLift.eq_of_isHomLift F g χ).symm, h₂⟩, fun χ' ⟨e, h'⟩ =>
    hu χ' ⟨e ▸ IsHomLift.map χ', h'⟩⟩

/-- An arrow with unique factorisations is coCartesian. -/
theorem Functor.IsCocart.of_existsUnique {φ : a ⟶ b}
    (h : ∀ {c : 𝒳} (ψ : a ⟶ c) (g : F.obj b ⟶ F.obj c), F.map φ ≫ g = F.map ψ →
      ∃! χ : b ⟶ c, F.map χ = g ∧ φ ≫ χ = ψ) : F.IsCocart φ :=
  { universal_property' := fun {c} g ψ _ => by
      obtain ⟨χ, ⟨h₁, h₂⟩, hu⟩ := h ψ g (IsHomLift.eq_of_isHomLift F (F.map φ ≫ g) ψ)
      exact ⟨χ, ⟨h₁ ▸ IsHomLift.map χ, h₂⟩, fun χ' ⟨_, h'⟩ =>
        hu χ' ⟨(IsHomLift.eq_of_isHomLift F g χ').symm, h'⟩⟩ }

variable {ℰ : Type u₃} [Category.{v₃} ℰ] [Quiver.IsThin ℰ] {κ : 𝒳 ⥤ ℰ}

/-- A coCartesian arrow is so with a parameter. -/
theorem Functor.IsCocart.prod' {φ : a ⟶ b} (h : F.IsCocart φ) : (F.prod' κ).IsCocart φ :=
  .of_existsUnique fun ψ g w => by
    obtain ⟨χ, ⟨h₁, h₂⟩, hu⟩ := h.existsUnique ψ g.1 (congrArg (fun f => f.1) w)
    exact ⟨χ, ⟨Prod.hom_ext h₁ (Subsingleton.elim _ _), h₂⟩, fun χ' ⟨e, h'⟩ =>
      hu χ' ⟨congrArg (fun f => f.1) e, h'⟩⟩

/-- A coCartesian arrow that keeps the parameter is so without it. -/
theorem Functor.IsCocart.of_prod' {φ : a ⟶ b} (h : (F.prod' κ).IsCocart φ) [IsIso (κ.map φ)] :
    F.IsCocart φ :=
  .of_existsUnique fun {c} ψ g w => by
    let k : (F.prod' κ).obj b ⟶ (F.prod' κ).obj c :=
      Prod.mkHom g (CategoryTheory.inv (κ.map φ) ≫ κ.map ψ)
    obtain ⟨χ, ⟨h₁, h₂⟩, hu⟩ := h.existsUnique ψ k (Prod.hom_ext w (Subsingleton.elim _ _))
    exact ⟨χ, ⟨congrArg (fun f => f.1) h₁, h₂⟩, fun χ' ⟨e, h'⟩ =>
      hu χ' ⟨Prod.hom_ext e (Subsingleton.elim _ _), h'⟩⟩

omit [Quiver.IsThin ℰ] in
/-- The components of an arrow below. -/
theorem isHomLift_components {R S : ℬ × ℰ} (k : R ⟶ S) (φ : a ⟶ b) [(F.prod' κ).IsHomLift k φ] :
    F.IsHomLift k.1 φ ∧ κ.IsHomLift k.2 φ := by
  subst_hom_lift (F.prod' κ) k φ
  exact ⟨(inferInstance : F.IsHomLift (F.map φ) φ), (inferInstance : κ.IsHomLift (κ.map φ) φ)⟩

/-- An arrow over an invertible one has an invertible image. -/
theorem isIso_map_of_isHomLift (F : 𝒳 ⥤ ℬ) {R S : ℬ} (f : R ⟶ S) [hf : IsIso f] (φ : a ⟶ b)
    [F.IsHomLift f φ] : IsIso (F.map φ) := by
  subst_hom_lift F f φ
  exact hf

/-- Arrows that are coCartesian without the parameter keep it. -/
theorem Functor.IsCocart.isIso_parameter (hπ : (F.prod' κ).HasCocartesianLifts) {φ : a ⟶ b}
    (h : F.IsCocart φ) : IsIso (κ.map φ) := by
  let k : (F.prod' κ).obj a ⟶ (F.obj b, κ.obj a) := Prod.mkHom (F.map φ) (𝟙 _)
  obtain ⟨c, χ, hχ⟩ := hπ a k
  obtain ⟨h₁, h₂⟩ : F.IsHomLift (F.map φ) χ ∧ κ.IsHomLift (𝟙 (κ.obj a)) χ :=
    isHomLift_components k χ
  have : IsIso (κ.map χ) := isIso_map_of_isHomLift κ (𝟙 (κ.obj a)) χ
  have : F.IsStronglyCocartesian (F.map φ) χ :=
    (Functor.IsCocart.of_isStronglyCocartesian hχ).of_prod'.isStronglyCocartesian _
  have : F.IsStronglyCocartesian (F.map φ) φ := h
  let i : b ≅ c := IsCocartesian.codomainUniqueUpToIso F (F.map φ) φ χ
  have hi : φ ≫ i.hom = χ := IsCocartesian.fac F (F.map φ) φ χ
  have : IsIso (κ.map φ ≫ κ.map i.hom) := by
    rw [← κ.map_comp, hi]
    infer_instance
  exact IsIso.of_isIso_comp_right (κ.map φ) (κ.map i.hom)

end Cocart

namespace SegalAction.IsTensored

variable {𝒟 : Type u₁} [Category.{v₁} 𝒟] {𝒜 : Type u₂} [Category.{v₂} 𝒜] {𝒳 : Type u₃}
  [Category.{v₃} 𝒳] {ℰ : Type u₄} [Category.{v₄} ℰ] [Quiver.IsThin ℰ] {q : 𝒜 ⥤ 𝒟} {r : 𝒳 ⥤ 𝒜}
  {κ : 𝒳 ⥤ ℰ} {o : 𝒟} {T : ∀ ⦃d : 𝒟⦄, (d ⟶ o) → Prop} (hr : IsTensored q r o T)
  (hπ : ((r ⋙ q).prod' κ).HasCocartesianLifts) (W : Word q o T)

omit [Quiver.IsThin ℰ] in
/-- The projection of a pair is coCartesian. -/
theorem isCocart_proj (m : (r ⋙ q).Fiber o) : (r ⋙ q).IsCocart (hr.proj W m) :=
  .of_isStronglyCocartesian (f := W.t) inferInstance

omit [Quiver.IsThin ℰ] in
/-- The arrow from a pair to the value of the action is coCartesian. -/
theorem isCocart_toValue (m : (r ⋙ q).Fiber o) : (r ⋙ q).IsCocart (hr.toValue W m) :=
  .of_isStronglyCocartesian (f := W.s) inferInstance

include hπ in
/-- **The action keeps the parameter.** -/
theorem nonempty_parameter_iso (m : (r ⋙ q).Fiber o) :
    Nonempty (κ.obj (Fiber.fiberInclusion.obj m) ≅
      κ.obj (Fiber.fiberInclusion.obj ((act hr W).obj m))) := by
  have := (hr.isCocart_proj W m).isIso_parameter hπ
  have h := (hr.isCocart_toValue W m).isIso_parameter hπ
  exact ⟨(asIso (κ.map (hr.proj W m))).symm ≪≫ @asIso _ _ _ _ (κ.map (hr.toValue W m)) h⟩

include hπ in
/-- **The action keeps coCartesian arrows** along the parameter. -/
theorem isCocart_valueMap
    (hrπ : ∀ {a b : 𝒳} (φ : a ⟶ b), ((r ⋙ q).prod' κ).IsCocart φ → q.IsCocart (r.map φ))
    {m n : (r ⋙ q).Fiber o} (g : m ⟶ n)
    (hg : ((r ⋙ q).prod' κ).IsCocart (Fiber.fiberInclusion.map g)) :
    ((r ⋙ q).prod' κ).IsCocart (Fiber.fiberInclusion.map ((act hr W).map g)) := by
  let π := (r ⋙ q).prod' κ
  let G := pairMap hr (𝟙 W) g
  have hrG : IsIso (r.map G) := by
    have e : r.map G ≫ (hr.wordIso W n).hom = (hr.wordIso W m).hom ≫ 𝟙 _ := map_pairMap hr (𝟙 W) g
    have : IsIso (r.map G ≫ (hr.wordIso W n).hom) := by
      rw [e]
      infer_instance
    exact IsIso.of_isIso_comp_right (r.map G) (hr.wordIso W n).hom
  -- the coCartesian arrow and the rest
  obtain ⟨z, χ, hχ⟩ := hπ _ (π.map G)
  have hχ' := Functor.IsCocart.of_isStronglyCocartesian hχ
  let v : z ⟶ hr.pair W n :=
    IsStronglyCocartesian.map π (π.map G) χ (g := 𝟙 _) (comp_id _).symm G
  have hv : χ ≫ v = G := IsStronglyCocartesian.fac π (π.map G) χ (comp_id _).symm G
  have : π.IsHomLift (𝟙 (π.obj (hr.pair W n))) v :=
    IsStronglyCocartesian.map_isHomLift π (π.map G) χ (comp_id _).symm G
  have hπv : IsIso (π.map v) := isIso_map_of_isHomLift π (𝟙 (π.obj (hr.pair W n))) v
  have hBv : IsIso ((r ⋙ q).map v) :=
    inferInstanceAs (IsIso ((CategoryTheory.Prod.fst 𝒟 ℰ).map (π.map v)))
  have hκv : IsIso (κ.map v) :=
    inferInstanceAs (IsIso ((CategoryTheory.Prod.snd 𝒟 ℰ).map (π.map v)))
  -- the rest is invertible in the category that acts
  have hqχ : IsIso (q.map (r.map χ)) := by
    have : IsIso ((r ⋙ q).map χ ≫ (r ⋙ q).map v) := by
      rw [← (r ⋙ q).map_comp, hv]
      exact inferInstanceAs (IsIso (q.map (r.map G)))
    exact IsIso.of_isIso_comp_right ((r ⋙ q).map χ) ((r ⋙ q).map v)
  have hrχ : IsIso (r.map χ) := (hrπ χ hχ').isIso
  have hrv : IsIso (r.map v) := by
    have : IsIso (r.map χ ≫ r.map v) := by
      rw [← r.map_comp, hv]
      exact hrG
    exact IsIso.of_isIso_comp_left (r.map χ) (r.map v)
  -- and coCartesian to the object that is acted on
  have hvp : π.IsCocart (v ≫ hr.proj W n) := by
    refine hχ'.of_comp ?_
    rw [← assoc, hv, pairMap_proj]
    exact (hr.isCocart_proj W m).prod'.comp hg
  have := (hr.isCocart_proj W n).isIso_parameter hπ
  have : IsIso (κ.map (v ≫ hr.proj W n)) := by
    rw [κ.map_comp]
    infer_instance
  let f : (r ⋙ q).obj z ⟶ q.obj W.obj := (r ⋙ q).map v ≫ eqToHom (hr.obj_pair W n)
  have : (r ⋙ q).IsHomLift f v := inferInstance
  have : q.IsHomLift f (r.map v) := isHomLift_map _ _
  have := hr.isStronglyCocartesian_toPair W n f v (IsStronglyCocartesian.of_isIso q f (r.map v))
    (hvp.of_prod'.isStronglyCocartesian _)
  have : IsIso v := IsStronglyCocartesian.isIso_of_base_isIso (r ⋙ q) f v
  have hG : π.IsCocart G := hv ▸ hχ'.comp (.of_isIso v)
  refine (hr.isCocart_toValue W m).prod'.of_comp ?_
  change π.IsCocart (hr.toValue W m ≫ Fiber.fiberInclusion.map (valueMap hr (𝟙 W) g))
  rw [toValue_valueMap]
  exact hG.comp (hr.isCocart_toValue W n).prod'

end SegalAction.IsTensored

end CategoryTheory
