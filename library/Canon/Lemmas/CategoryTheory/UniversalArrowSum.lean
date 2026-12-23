import Canon.Lemmas.CategoryTheory.Monoidal.LeftProjectionFormula

/-!
# Coproducts and retracts of universal arrows

Coproducts and retracts of universal arrows are universal. So the projection formula for a monoidal
functor, which holds for the unit, holds for the retracts of coproducts of copies of the unit.

## Main results

* `CategoryTheory.Functor.IsUniversalArrowTo.of_isColimit`: coproducts.
* `CategoryTheory.Functor.IsUniversalArrowTo.of_fac`: retracts.
* `CategoryTheory.Functor.IsUniversalArrowTo.whiskerLeft_of_retract`: the projection formula.
-/

namespace CategoryTheory.Functor.IsUniversalArrowTo

open Category Limits MonoidalCategory LaxMonoidal OplaxMonoidal

variable {C D : Type*} [Category* C] [Category* D] {G : D ⥤ C}

/-- Coproducts of universal arrows are universal. -/
theorem of_isColimit {I : Type*} {M : I → C} {N : I → D} {η : ∀ i, M i ⟶ G.obj (N i)}
    (hη : ∀ i, G.IsUniversalArrowTo (η i)) {c : Cofan M} (hc : IsColimit c) {d : Cofan N}
    (hd : IsColimit d) {f : c.pt ⟶ G.obj d.pt} (hf : ∀ i, c.inj i ≫ f = η i ≫ G.map (d.inj i)) :
    G.IsUniversalArrowTo f := fun W ↦ by
  refine ⟨fun φ φ' h ↦ Cofan.IsColimit.hom_ext hd _ _ fun i ↦ (hη i W).1 ?_, fun g ↦ ?_⟩
  · dsimp only at h ⊢
    rw [G.map_comp, G.map_comp, ← reassoc_of% hf i, ← reassoc_of% hf i, h]
  · choose φ hφ using fun i ↦ (hη i W).2 (c.inj i ≫ g)
    refine ⟨Cofan.IsColimit.desc hd φ, Cofan.IsColimit.hom_ext hc _ _ fun i ↦ ?_⟩
    dsimp only at hφ ⊢
    rw [reassoc_of% hf i, ← G.map_comp, Cofan.IsColimit.fac, hφ]

/-- Retracts of universal arrows are universal. -/
theorem of_fac {M M' : C} {N N' : D} {η' : M' ⟶ G.obj N'} (hη' : G.IsUniversalArrowTo η')
    {η : M ⟶ G.obj N} {i : M ⟶ M'} {r : M' ⟶ M} (hr : i ≫ r = 𝟙 M) (s : Retract N N')
    (hi : i ≫ η' = η ≫ G.map s.i) (hr' : r ≫ η = η' ≫ G.map s.r) : G.IsUniversalArrowTo η :=
  fun W ↦ by
    refine ⟨fun φ φ' h ↦ ?_, fun g ↦ ?_⟩
    · have h' : s.r ≫ φ = s.r ≫ φ' := (hη' W).1 <| by
        dsimp only at h ⊢
        rw [G.map_comp, G.map_comp, ← reassoc_of% hr', ← reassoc_of% hr', h]
      rw [← id_comp φ, ← id_comp φ', ← s.retract, assoc, h', assoc]
    · obtain ⟨ψ, hψ⟩ := (hη' W).2 (r ≫ g)
      refine ⟨s.i ≫ ψ, ?_⟩
      dsimp only at hψ ⊢
      rw [G.map_comp, ← reassoc_of% hi, hψ, reassoc_of% hr]

/-- The projection formula at a retract of a coproduct of copies of the unit. -/
theorem whiskerLeft_of_retract {J : Type*} [MonoidalCategory C] [MonoidalCategory D] [G.Monoidal]
    [HasCoproduct fun _ : J ↦ 𝟙_ D] [PreservesColimitsOfShape (Discrete J) G] {A : C} {R : D}
    [PreservesColimitsOfShape (Discrete J) (tensorRight A)]
    [PreservesColimitsOfShape (Discrete J) (tensorRight R)] {u : A ⟶ G.obj R}
    (hu : G.IsUniversalArrowTo u) {B : D} (s : Retract B (∐ fun _ : J ↦ 𝟙_ D)) :
    G.IsUniversalArrowTo (G.obj B ◁ u ≫ μ G B R) := by
  let f (_ : J) := 𝟙_ D
  have hn {B B' : D} (t : B ⟶ B') : G.map t ▷ A ≫ G.obj B' ◁ u ≫ μ G B' R =
      (G.obj B ◁ u ≫ μ G B R) ≫ G.map (t ▷ R) := by
    rw [← whisker_exchange_assoc, μ_natural_left, assoc]
  have hs := coproductIsCoproduct f
  have h : G.IsUniversalArrowTo (G.obj (∐ f) ◁ u ≫ μ G (∐ f) R) :=
    of_isColimit (fun _ ↦ hu.whiskerLeft_of_invertible (λ_ (𝟙_ D)) (λ_ (𝟙_ D)))
      (isColimitCofanMkObjOfIsColimit (G ⋙ tensorRight A) f _ hs)
      (isColimitCofanMkObjOfIsColimit (tensorRight R) f _ hs) fun j ↦ hn (Sigma.ι f j)
  refine h.of_fac (i := G.map s.i ▷ A) (r := G.map s.r ▷ A) ?_ (s.map (tensorRight R)) (hn s.i)
    (hn s.r)
  simp [← comp_whiskerRight, ← G.map_comp]

end CategoryTheory.Functor.IsUniversalArrowTo
