import Canon.Lemmas.CategoryTheory.FiberedCategory.SegalActionSpan

/-!
# The action read off from natural spans

## Main results

* `CategoryTheory.SegalAction.nonempty_iso_act`: natural spans of cocartesian arrows out of objects
  over a word compute the action of the word.
-/

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

namespace CategoryTheory.SegalAction

open CategoryTheory.Functor Category IsHomLift

variable {𝒟 : Type u₁} [Category.{v₁} 𝒟] {𝒜 : Type u₂} [Category.{v₂} 𝒜]
  {𝒳 : Type u₃} [Category.{v₃} 𝒳] {C : Type u₄} [Category.{v₄} C] {q : 𝒜 ⥤ 𝒟} {r : 𝒳 ⥤ 𝒜} {o : 𝒟}
  {T : ∀ ⦃d : 𝒟⦄, (d ⟶ o) → Prop}

/-- **Natural spans compute the action** of a word. -/
theorem nonempty_iso_act (hr : IsTensored q r o T) (W : Word q o T) (G B : C ⥤ (r ⋙ q).Fiber o)
    (X : C ⥤ 𝒳) (γ : X ⋙ r ≅ (Functor.const C).obj W.obj)
    (hγ : ∀ c, q.IsHomLift (𝟙 (q.obj W.obj)) (γ.hom.app c)) (π : X ⟶ G ⋙ Fiber.fiberInclusion)
    (hπ : ∀ c, (r ⋙ q).IsStronglyCocartesian (a := X.obj c)
      (b := Fiber.fiberInclusion.obj (G.obj c)) W.t (π.app c))
    (b : X ⟶ B ⋙ Fiber.fiberInclusion)
    (hb : ∀ c, (r ⋙ q).IsStronglyCocartesian (a := X.obj c)
      (b := Fiber.fiberInclusion.obj (B.obj c)) W.s (b.app c)) :
    Nonempty (G ⋙ act hr W ≅ B) := by
  have key (c : C) := by
    have := hγ c
    have := hπ c
    have := hb c
    have : q.IsHomLift (𝟙 (q.obj W.obj)) (γ.app c).hom := hγ c
    exact exists_spanIso hr W (γ.app c) (π.app c) (b.app c)
  choose α β hα hαr hαp hβ using key
  refine ⟨(NatIso.ofComponents β fun {c d} f => Fiber.hom_ext ?_).symm⟩
  have := hb c
  have e : X.map f ≫ α d = α c ≫ pairMap hr (𝟙 W) (G.map f) := hr.pair_hom_ext W _ (by
    rw [← cancel_mono (hr.wordIso W (G.obj d)).hom, r.map_comp, r.map_comp, assoc, assoc, hαr,
      map_pairMap, reassoc_of% (hαr c)]
    refine (γ.hom.naturality f).trans ?_
    exact rfl) (by
    rw [assoc, assoc, hαp, pairMap_proj, reassoc_of% (hαp c)]
    exact π.naturality f)
  have e₁ : b.app c ≫ Fiber.fiberInclusion.map (B.map f) ≫ Fiber.fiberInclusion.map (β d).hom =
      X.map f ≫ α d ≫ hr.toValue W (G.obj d) := by
    rw [← hβ d]
    exact (b.naturality_assoc f _).symm
  have e₂ : b.app c ≫ Fiber.fiberInclusion.map (β c).hom ≫
      Fiber.fiberInclusion.map (valueMap hr (𝟙 W) (G.map f)) =
        α c ≫ pairMap hr (𝟙 W) (G.map f) ≫ hr.toValue W (G.obj d) := by
    rw [reassoc_of% (hβ c), toValue_valueMap]
  refine IsStronglyCocartesian.ext (r ⋙ q) W.s (b.app c) (𝟙 o) ?_
  exact ((congrArg (b.app c ≫ ·) (Fiber.fiberInclusion.map_comp _ _)).trans e₁).trans
    (((reassoc_of% e) _).trans (e₂.symm.trans
      (congrArg (b.app c ≫ ·) (Fiber.fiberInclusion.map_comp _ _).symm)))

end CategoryTheory.SegalAction
