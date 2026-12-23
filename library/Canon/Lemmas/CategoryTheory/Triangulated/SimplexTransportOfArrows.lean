import Canon.Lemmas.CategoryTheory.FiberedCategory.SectionArrows
import Canon.Lemmas.CategoryTheory.Triangulated.FreeCosimplicialResolution

/-!
# The transport over the semisimplices of a section with cocartesian arrows

Evaluations of sections over a category `C` with arrows between the values, read along a fully
faithful functor from the semisimplices, give the transport of the maps out of the values of a
cocartesian section `x`, and free objects with sum values are free for it.

## Main results

* `CategoryTheory.SectionArrows.simplexTransport`: the transport.
* `CategoryTheory.SectionArrows.simplexTransport_isFree`: free objects.
-/

universe v v₁ v₂ v₃ u u₁ u₂ u₃

noncomputable section

open Simplicial CategoryTheory.Pretriangulated

namespace CategoryTheory.SectionArrows

variable {C : Type u} [Category.{v} C] {𝒳 : Type u₁} [Category.{v₁} 𝒳] {E : C → Type u₂}
  [∀ c, Category.{v₂} (E c)] [∀ c, Preadditive (E c)] {S : Type u₃} [Category.{v₃} S]
  [Preadditive S] {π : 𝒳 ⥤ C} {κ : ∀ c, E c ⥤ 𝒳} {G : ∀ c, S ⥤ E c} [∀ c, (G c).Additive]
  (T : SectionArrows π κ G) (hκ : ∀ c, π.IsFibreModel c (κ c)) {x : S}
  (hx : ∀ {c d : C} (θ : c ⟶ d), π.IsStronglyCocartesian θ ((T.arrow θ).app x))
  (Δ : SemiSimplexCategory ⥤ C) {L : ℕ → S}
  {η : ∀ n, (G (Δ.obj ⦋n⦌ₛ)).obj x ⟶ (G (Δ.obj ⦋n⦌ₛ)).obj (L n)}
  (hη : ∀ n M, Function.Bijective fun g : L n ⟶ M => η n ≫ (G (Δ.obj ⦋n⦌ₛ)).map g)

/-- The map of semisimplices of an injective map of simplices. -/
abbrev semiHom {n m : ℕ} (θ : ⦋n⦌ ⟶ ⦋m⦌) [Mono θ] : ⦋n⦌ₛ ⟶ ⦋m⦌ₛ :=
  @SemiSimplexCategory.homOfMono ⦋n⦌ₛ ⦋m⦌ₛ θ ‹Mono θ›

omit [Preadditive S] [∀ c, (G c).Additive] in
/-- Its map of simplices is the given one. -/
theorem map_semiHom {n m : ℕ} (θ : ⦋n⦌ ⟶ ⦋m⦌) [Mono θ] :
    SemiSimplexCategory.toSimplexCategory.map (semiHom θ) = θ :=
  @SemiSimplexCategory.toSimplexCategory_map_homOfMono ⦋n⦌ₛ ⦋m⦌ₛ θ ‹Mono θ›

/-- The transport along the injective maps of simplices. -/
def simplexTransport : SimplexTransport (fun n : ℕ => G (Δ.obj ⦋n⦌ₛ)) x where
  act θ _ M := AddMonoidHom.mk' (T.transportMap hκ hx (Δ.map (semiHom θ)) M)
    (T.transportMap_add hκ hx (fun M' => (hη _ M').2) (Δ.map (semiHom θ)) M)
  act_id M a := (congrArg (fun θ => T.transportMap hκ hx θ M a)
    ((congrArg Δ.map (SemiSimplexCategory.toSimplexCategory.map_injective
      (@map_semiHom _ _ (𝟙 _) inferInstance |>.trans
        (SemiSimplexCategory.toSimplexCategory.map_id _).symm))).trans (Δ.map_id _))).trans
    (T.transportMap_id hκ hx _ M a)
  act_comp θ θ' _ _ M a := (congrArg (fun θ => T.transportMap hκ hx θ M a)
    ((congrArg Δ.map (SemiSimplexCategory.toSimplexCategory.map_injective
      ((map_semiHom (θ ≫ θ')).trans ((congrArg₂ (· ≫ ·) (map_semiHom θ) (map_semiHom θ')).symm.trans
        (SemiSimplexCategory.toSimplexCategory.map_comp _ _).symm)))).trans
        (Δ.map_comp (semiHom θ) (semiHom θ')))).trans
    (T.transportMap_comp hκ hx _ _ M a)
  act_natural θ _ _ _ f a := T.transportMap_comp_map hκ hx (Δ.map (semiHom θ)) f a
  act_self θ _ := T.transportMap_self hκ hx (Δ.map (semiHom θ))

omit [Preadditive S] [∀ c, (G c).Additive] in
/-- The map of semisimplices of the map of simplices of a semisimplex. -/
theorem semiHom_simplexHom {n m : ℕ} (θ : ⦋n⦌ₛ ⟶ ⦋m⦌ₛ) :
    semiHom (SemiSimplexCategory.simplexHom θ) = θ :=
  SemiSimplexCategory.toSimplexCategory.map_injective
    (map_semiHom (SemiSimplexCategory.simplexHom θ))

omit [Preadditive S] [∀ c, (G c).Additive] in
/-- The map of semisimplices of a coface is the face. -/
theorem semiHom_δ {n : ℕ} (i : Fin (n + 2)) :
    semiHom (SimplexCategory.δ i) = SemiSimplexCategory.semiFace i :=
  SemiSimplexCategory.toSimplexCategory.map_injective
    ((map_semiHom _).trans (SemiSimplexCategory.simplexHom_semiFace i).symm)

/-- Free objects whose values are sums of the arrows from the generators are free for the
transport. -/
theorem simplexTransport_isFree [Δ.Full] [Δ.Faithful]
    (hsum : ∀ n m (Y : E (Δ.obj ⦋m⦌ₛ)) (k : (Δ.obj ⦋n⦌ₛ ⟶ Δ.obj ⦋m⦌ₛ) →
        ((κ _).obj ((G (Δ.obj ⦋n⦌ₛ)).obj x) ⟶ (κ (Δ.obj ⦋m⦌ₛ)).obj Y)),
      (∀ θ, π.IsHomLift θ (k θ)) → ∃! b : (G (Δ.obj ⦋m⦌ₛ)).obj (L n) ⟶ Y,
        ∀ θ, (κ _).map (η n) ≫ (T.arrow θ).app (L n) ≫ (κ _).map b = k θ) :
    (T.simplexTransport hκ hx Δ hη).IsFree L η where
  bijective := hη
  bijective_values n m Y := by
    have h := T.bijective_transportMap_comp hκ hx (η n) (hsum n m) Y
    refine ⟨fun b b' hb => h.1 (funext fun θ => ?_), fun φ => ?_⟩
    · obtain ⟨θ, rfl⟩ := Δ.map_surjective θ
      have := congrFun hb θ
      simp only [simplexTransport, AddMonoidHom.mk'_apply, semiHom_simplexHom] at this
      exact this
    · obtain ⟨b, hb⟩ := h.2 fun θ => φ (Δ.preimage θ)
      refine ⟨b, funext fun θ => ?_⟩
      simp only [simplexTransport, AddMonoidHom.mk'_apply, semiHom_simplexHom]
      refine (congrFun hb (Δ.map θ)).trans ?_
      rw [Functor.preimage_map]

end CategoryTheory.SectionArrows
