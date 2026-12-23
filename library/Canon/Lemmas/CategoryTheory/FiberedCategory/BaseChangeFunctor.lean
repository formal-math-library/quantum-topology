import Canon.Lemmas.CategoryTheory.FiberedCategory.BaseChange
import Canon.Lemmas.CategoryTheory.FiberedCategory.PullbackFunctor

/-!
# Functors to a pullback of categories

Let a category be a pullback: its objects and arrows are pairs of those of two others with one
image.  Then it receives the base change, and functors to it are pairs of functors.

## Main definitions and results

* `CategoryTheory.IsPullbackFunctor.ofBaseChange`: the functor from the base change.
* `CategoryTheory.IsPullbackFunctor.functor_ext`: functors to the pullback are pairs of functors.
-/

universe v₁ v₂ v₃ v₄ v₅ u₁ u₂ u₃ u₄ u₅

noncomputable section

namespace CategoryTheory.IsPullbackFunctor

open CategoryTheory.Functor (BaseChange)

variable {𝒟 : Type u₁} [Category.{v₁} 𝒟] {𝒜 : Type u₂} [Category.{v₂} 𝒜] {E : Type u₃}
  [Category.{v₃} E] {𝒮 : Type u₄} [Category.{v₄} 𝒮] {Φ : 𝒜 ⥤ E} {q : 𝒜 ⥤ 𝒟} {κ : 𝒟 ⥤ 𝒮} {P : E ⥤ 𝒮}
  (h : IsPullbackFunctor Φ q κ P)
include h

/-- An object of the base change comes from the pullback. -/
private theorem exists_pair (x : BaseChange κ P) :
    ∃ a : 𝒜, q.obj a = x.base ∧ Φ.obj a = x.total :=
  h.exists_obj x.base x.total x.obj_total

/-- An arrow of the base change comes from one of the pullback. -/
private theorem exists_map {x y : BaseChange κ P} (f : x ⟶ y) :
    ∃ φ : (h.exists_pair x).choose ⟶ (h.exists_pair y).choose, q.IsHomLift f.base φ ∧
      Φ.map φ = eqToHom (h.exists_pair x).choose_spec.2 ≫ f.total ≫
        eqToHom (h.exists_pair y).choose_spec.2.symm :=
  (h.existsUnique_hom f.base (h.exists_pair x).choose_spec.1 (h.exists_pair y).choose_spec.1 _
    inferInstance).exists

/-- **The functor from the base change** to a pullback. -/
def ofBaseChange : BaseChange κ P ⥤ 𝒜 where
  obj x := (h.exists_pair x).choose
  map f := (h.exists_map f).choose
  map_id x := h.hom_ext (𝟙 x.base) (h.exists_map (𝟙 x)).choose_spec.1
    (IsHomLift.id (h.exists_pair x).choose_spec.1)
    ((h.exists_map (𝟙 x)).choose_spec.2.trans (by simp))
  map_comp f g := by
    have hf := (h.exists_map f).choose_spec
    have hg := (h.exists_map g).choose_spec
    have := hf.1
    have := hg.1
    refine h.hom_ext (f.base ≫ g.base) (h.exists_map (f ≫ g)).choose_spec.1 inferInstance ?_
    rw [(h.exists_map (f ≫ g)).choose_spec.2, Φ.map_comp, hf.2, hg.2]
    simp

/-- Its first part. -/
theorem ofBaseChange_comp_base : h.ofBaseChange ⋙ q = BaseChange.toBase κ P := by
  refine Functor.ext (fun x => (h.exists_pair x).choose_spec.1) fun x y f => ?_
  have := (h.exists_map f).choose_spec.1
  exact IsHomLift.fac' q f.base (h.exists_map f).choose

/-- Its second part. -/
theorem ofBaseChange_comp_total : h.ofBaseChange ⋙ Φ = BaseChange.toTotal κ P :=
  Functor.ext (fun x => (h.exists_pair x).choose_spec.2) fun _ _ f => (h.exists_map f).choose_spec.2

/-- It keeps cocartesian arrows. -/
theorem isStronglyCocartesian_ofBaseChange {x y : BaseChange κ P} {f : x ⟶ y}
    (hf : P.IsStronglyCocartesian (κ.map f.base) f.total) :
    q.IsStronglyCocartesian f.base (h.ofBaseChange.map f) := by
  have key : ∀ {a b c d : E} (e : b = a) (e' : c = d) {g : a ⟶ c},
      P.IsStronglyCocartesian (κ.map f.base) g →
        P.IsStronglyCocartesian (κ.map f.base) (eqToHom e ≫ g ≫ eqToHom e') := by
    rintro _ _ _ _ rfl rfl g hg
    simpa using hg
  exact h.isStronglyCocartesian _ _ (h.exists_map f).choose_spec.1
    ((h.exists_map f).choose_spec.2 ▸ key _ _ hf)

/-- **Functors to a pullback are pairs of functors**, if its objects are pairs. -/
theorem functor_ext (hobj : ∀ a b : 𝒜, q.obj a = q.obj b → Φ.obj a = Φ.obj b → a = b)
    {ℬ : Type u₅} [Category.{v₅} ℬ] {F F' : ℬ ⥤ 𝒜} (h₁ : F ⋙ q = F' ⋙ q) (h₂ : F ⋙ Φ = F' ⋙ Φ) :
    F = F' := by
  refine Functor.ext (fun a => hobj _ _ (Functor.congr_obj h₁ a) (Functor.congr_obj h₂ a))
    fun a b f => h.hom_ext (q.map (F.map f)) inferInstance ?_ ?_
  · have e : q.map (F.map f) = q.map (eqToHom (hobj _ _ (Functor.congr_obj h₁ a)
        (Functor.congr_obj h₂ a)) ≫ F'.map f ≫ eqToHom (hobj _ _ (Functor.congr_obj h₁ b)
          (Functor.congr_obj h₂ b)).symm) := by
      simpa [eqToHom_map] using Functor.congr_hom h₁ f
    exact e ▸ inferInstance
  · simpa [eqToHom_map] using Functor.congr_hom h₂ f

end CategoryTheory.IsPullbackFunctor

end
