import Mathlib.CategoryTheory.Localization.Adjunction

/-!
# Universal morphisms into a localised forgetful functor

Let `l ⊣ r` be an adjunction of categories with weak equivalences, both functors preserving weak
equivalences, and let `P` be the functor that `r` induces on localisations.  A morphism
`φ : x ⟶ r.obj y` whose adjunct `l.obj x ⟶ y` is inverted by the localisation is a universal
morphism from the image of `x` to `P`.  So a presentation of a free object upstairs computes the
left adjoint downstairs, whatever functor represents it.

Functors inverting the weak equivalences that agree on a subcategory of resolutions agree
everywhere, which gives the square on all objects from one on the resolutions, and conversely a
morphism to `P` is universal if a jointly monic family of morphisms out of its target is
represented, up to an isomorphism, by one that is universal.

## Main results

* `CategoryTheory.Localization.nonempty_iso_of_resolution`: agreement on resolutions.
* `CategoryTheory.Functor.bijective_comp_map_of_detect`: universality tested on a jointly monic
  family.
* `CategoryTheory.Adjunction.bijective_comp_map_of_isIso_adjunct`: the criterion.
-/

namespace CategoryTheory.Adjunction

open Category

variable {A A' B B' : Type*} [Category* A] [Category* A'] [Category* B] [Category* B']
  {l : B ⥤ A} {r : A ⥤ B}

/-- **A localised universal morphism.**  If the adjunct of `φ : x ⟶ r.obj y` becomes invertible
in the localisation, then `φ` followed by the functor induced by `r` induces bijections of the
morphisms out of the image of `y`. -/
theorem bijective_comp_map_of_isIso_adjunct (adj : l ⊣ r) (L₁ : A ⥤ A') (WA : MorphismProperty A)
    [L₁.IsLocalization WA] (L₂ : B ⥤ B') (WB : MorphismProperty B) [L₂.IsLocalization WB]
    (hl : WB.IsInvertedBy (l ⋙ L₁)) (P : A' ⥤ B') (θ : r ⋙ L₂ ≅ L₁ ⋙ P) {x : B} {y : A}
    (φ : x ⟶ r.obj y) (hφ : IsIso (L₁.map ((adj.homEquiv x y).symm φ))) (z : A') :
    Function.Bijective fun m : L₁.obj y ⟶ z => L₂.map φ ≫ θ.hom.app y ≫ P.map m := by
  let G' : B' ⥤ A' := Localization.lift (l ⋙ L₁) hl L₂
  let e : l ⋙ L₁ ≅ L₂ ⋙ G' := (Localization.fac (l ⋙ L₁) hl L₂).symm
  let : CatCommSq l L₂ L₁ G' := ⟨e⟩
  let : CatCommSq r L₁ L₂ P := ⟨θ⟩
  let a := adj.localization L₂ WB L₁ WA G' P
  have hu : a.unit.app (L₂.obj x) =
      L₂.map (adj.unit.app x) ≫ θ.hom.app (l.obj x) ≫ P.map (e.hom.app x) :=
    adj.localization_unit_app L₂ WB L₁ WA G' P x
  have hc : Function.Bijective fun m : L₁.obj y ⟶ z =>
      e.inv.app x ≫ L₁.map ((adj.homEquiv x y).symm φ) ≫ m :=
    ((asIso (L₁.map ((adj.homEquiv x y).symm φ))).symm.homFromEquiv.trans
      (e.app x).homFromEquiv).bijective
  refine Eq.mp (congrArg Function.Bijective (funext fun m => ?_))
    ((a.homEquiv (L₂.obj x) z).bijective.comp hc)
  have hθ := θ.hom.naturality ((adj.homEquiv x y).symm φ)
  dsimp at hθ
  have hψ : adj.unit.app x ≫ r.map ((adj.homEquiv x y).symm φ) = φ :=
    (adj.homEquiv_unit x y _).symm.trans (Equiv.apply_symm_apply _ _)
  rw [Function.comp_apply, homEquiv_unit, hu, Functor.map_comp, Functor.map_comp, assoc, assoc,
    ← P.map_comp_assoc (e.hom.app x), Iso.hom_inv_id_app, Functor.map_id, id_comp,
    ← reassoc_of% hθ, ← L₂.map_comp_assoc, hψ]

end CategoryTheory.Adjunction

namespace CategoryTheory

open Category

/-- Functors that invert `W` and agree on resolutions `i.obj (R.obj X)`, connected with `X` by
natural zigzags in `W`, agree everywhere. -/
theorem Localization.nonempty_iso_of_resolution {A K T : Type*} [Category* A] [Category* K]
    [Category* T] {W : MorphismProperty A} {F G : A ⥤ T} (hF : W.IsInvertedBy F)
    (hG : W.IsInvertedBy G) {i : K ⥤ A} {R : A ⥤ K} {S : A ⥤ A} (r : R ⋙ i ⟶ S) (t : 𝟭 A ⟶ S)
    (hr : ∀ X, W (r.app X)) (ht : ∀ X, W (t.app X)) (e : i ⋙ F ≅ i ⋙ G) : Nonempty (F ≅ G) := by
  have : IsIso (Functor.whiskerRight r F) :=
    @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun X => hF _ (hr X)
  have : IsIso (Functor.whiskerRight t F) :=
    @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun X => hF _ (ht X)
  have : IsIso (Functor.whiskerRight r G) :=
    @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun X => hG _ (hr X)
  have : IsIso (Functor.whiskerRight t G) :=
    @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun X => hG _ (ht X)
  exact ⟨F.leftUnitor.symm ≪≫ asIso (Functor.whiskerRight t F) ≪≫
    (asIso (Functor.whiskerRight r F)).symm ≪≫ Functor.associator R i F ≪≫
    Functor.isoWhiskerLeft R e ≪≫ (Functor.associator R i G).symm ≪≫
    asIso (Functor.whiskerRight r G) ≪≫ (asIso (Functor.whiskerRight t G)).symm ≪≫ G.leftUnitor⟩

/-- **Universality tested on a jointly monic family.**  Let `μ₀ : x ⟶ P.obj y₀` be universal and
`μ : x ⟶ P.obj y` arbitrary.  Then `μ` is universal as soon as an isomorphism
`u : P.obj y₀ ⟶ P.obj y` represents, on a family `r j : y ⟶ w j` with jointly monic images, the
maps out of `y₀` that `μ ≫ P.map (r j)` induces. -/
theorem Functor.bijective_comp_map_of_detect {C D : Type*} [Category* C] [Category* D] {P : D ⥤ C}
    [P.ReflectsIsomorphisms] {x : C} {y₀ y : D} {μ₀ : x ⟶ P.obj y₀}
    (h₀ : ∀ z, Function.Bijective fun m : y₀ ⟶ z => μ₀ ≫ P.map m) {μ : x ⟶ P.obj y} {J : Type*}
    {w : J → D} (r : ∀ j, y ⟶ w j)
    (hr : ∀ a b : P.obj y₀ ⟶ P.obj y, (∀ j, a ≫ P.map (r j) = b ≫ P.map (r j)) → a = b)
    (u : P.obj y₀ ⟶ P.obj y) [IsIso u]
    (hu : ∀ j (e : y₀ ⟶ w j), μ₀ ≫ P.map e = μ ≫ P.map (r j) → u ≫ P.map (r j) = P.map e) (z : D) :
    Function.Bijective fun m : y ⟶ z => μ ≫ P.map m := by
  obtain ⟨e, he⟩ := (h₀ y).2 μ
  dsimp only at he
  have heu : P.map e = u := hr _ _ fun j => by
    rw [← P.map_comp, hu j (e ≫ r j) (by rw [P.map_comp, ← assoc, he])]
  have : IsIso (P.map e) := heu ▸ inferInstance
  have : IsIso e := isIso_of_reflects_iso e P
  refine Eq.mp (congrArg Function.Bijective (funext fun m => ?_))
    ((h₀ z).comp (asIso e).symm.homFromEquiv.bijective)
  simp [← he]

end CategoryTheory
