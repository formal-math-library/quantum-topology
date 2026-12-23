import Canon.Lemmas.CategoryTheory.Triangulated.HomCommutesFiveTerm
import Canon.Lemmas.DerivedGeometry.PerfectStacks.CofreeDescent

/-!
# Compactness descends along the atlas of a quotient stack

Let `q ⊣ qs` be the adjunction of the atlas `X → X/G` and `A = q_* 𝟙`. If the unit lies in the
thick envelope of the objects `W ⊗ A`, then maps out of an object commute with a filtered cocone
as soon as maps out of its pullback commute with the cocones pulled back from its twists. So
compactness for filtered colimits, and not only for coproducts, is seen on the atlas.

## Main results

* `DerivedGeometry.PerfectStacks.homCommutes_of_pullback`: the descent.
-/

universe v u v₂ u₂ v₃ u₃ v₄ u₄

open CategoryTheory Limits Pretriangulated MonoidalCategory CategoryTheory.Triangulated
open scoped ZeroObject

namespace DerivedGeometry.PerfectStacks

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ] [HasZeroObject C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [MonoidalCategory C]
  [MonoidalPreadditive C] [∀ M : C, (tensorLeft M).CommShift ℤ]
  [∀ M : C, (tensorLeft M).IsTriangulated]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] {q : C ⥤ D} [q.Additive] {qs : D ⥤ C}
  {J : Type u₃} [Category.{v₃} J] [IsFiltered J] {T : Type u₄} [Category.{v₄} T]
  {F : J ⥤ T} {c : Cocone F} {Φ : T ⥤ C}

/-- The five lemma, in the second variable of the tensor product. -/
theorem homCommutes_tensorRight_of_triangle {Δ : Triangle C} (hΔ : Δ ∈ distTriang C) {x : C}
    (h₀ : HomCommutes (Φ ⋙ tensorRight (Δ.obj₃⟦(-1 : ℤ)⟧)) c x)
    (h₁ : HomCommutes (Φ ⋙ tensorRight Δ.obj₁) c x)
    (h₃ : HomCommutes (Φ ⋙ tensorRight Δ.obj₃) c x)
    (h₄ : HomCommutes (Φ ⋙ tensorRight (Δ.obj₁⟦(1 : ℤ)⟧)) c x) :
    HomCommutes (Φ ⋙ tensorRight Δ.obj₂) c x := by
  let t {I I' : C} (f : I ⟶ I') : Φ ⋙ tensorRight I ⟶ Φ ⋙ tensorRight I' :=
    Functor.whiskerLeft Φ ((tensoringRight C).map f)
  have hi := inv_rot_of_distTriang _ hΔ
  have hr := rot_of_distTriang _ hΔ
  have hz : ∀ {I I' I'' : C} (f : I ⟶ I') (g : I' ⟶ I''), f ≫ g = 0 → t f ≫ t g = 0 := by
    intro I I' I'' f g h
    ext M
    change Φ.obj M ◁ f ≫ Φ.obj M ◁ g = 0
    rw [← MonoidalCategory.whiskerLeft_comp, h, MonoidalPreadditive.whiskerLeft_zero]
  refine HomCommutes.of_exact (t Δ.invRotate.mor₁) (t Δ.mor₁) (t Δ.mor₂) (t Δ.mor₃)
    (hz _ _ (comp_distTriang_mor_zero₁₂ _ hi)) (hz _ _ (comp_distTriang_mor_zero₂₃ _ hΔ)) ?_
    (hz _ _ (comp_distTriang_mor_zero₁₂ _ hΔ)) ?_ ?_ h₀ h₁ h₃ h₄
  · intro M f hf
    obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₂ _
      ((tensorLeft (Φ.obj M)).map_distinguished _ hi) f hf
    exact ⟨g, hg.symm⟩
  · intro M f hf
    obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₂ _
      ((tensorLeft (Φ.obj M)).map_distinguished _ hΔ) f hf
    exact ⟨g, hg.symm⟩
  · intro M f hf
    obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₂ _
      ((tensorLeft (Φ.obj M)).map_distinguished _ hr) f hf
    exact ⟨g, hg.symm⟩

/-- **Compactness descends along the atlas**: maps out of the shifts of `X` commute with a
filtered cocone if maps out of their pullbacks commute with the pullbacks of its twists. -/
theorem homCommutes_of_pullback (adj : q ⊣ qs) {A : C} (proj : q ⋙ qs ≅ tensorRight A)
    [(tensorRight A).CommShift ℤ]
    (hone : ObjectProperty.triangEnvelope (fun I : C => ∃ W, Nonempty (I ≅ W ⊗ A)) (𝟙_ C)) {X : C}
    (hX : ∀ (W : C) (m : ℤ), HomCommutes ((Φ ⋙ tensorRight W) ⋙ q) c (q.obj (X⟦m⟧))) (m : ℤ) :
    HomCommutes Φ c (X⟦m⟧) := by
  let P : ObjectProperty C :=
    fun I => ∀ n m : ℤ, HomCommutes (Φ ⋙ tensorRight (I⟦n⟧)) c (X⟦m⟧)
  have hiso : ∀ {I I' : C}, (I ≅ I') → ∀ {x : C}, HomCommutes (Φ ⋙ tensorRight I) c x →
      HomCommutes (Φ ⋙ tensorRight I') c x := fun i =>
    HomCommutes.of_natIso (Functor.isoWhiskerLeft Φ ((tensoringRight C).mapIso i))
  have hret : ∀ {I I' : C}, Retract I I' → ∀ {x : C}, HomCommutes (Φ ⋙ tensorRight I') c x →
      HomCommutes (Φ ⋙ tensorRight I) c x := by
    intro I I' r x h
    have hri : ∀ M : C, M ◁ r.i ≫ M ◁ r.r = 𝟙 _ := fun M => by
      rw [← MonoidalCategory.whiskerLeft_comp, r.retract, MonoidalCategory.whiskerLeft_id]
    refine ⟨fun f => ?_, fun k g hg => ?_⟩
    · obtain ⟨k, g, hg⟩ := h.1 ((f : x ⟶ Φ.obj c.pt ⊗ I) ≫ Φ.obj c.pt ◁ r.i)
      refine ⟨k, g ≫ Φ.obj (F.obj k) ◁ r.r, ?_⟩
      let ι : F.obj k ⟶ c.pt := c.ι.app k
      replace hg : g ≫ Φ.map ι ▷ I' = f ≫ Φ.obj c.pt ◁ r.i := hg
      change (g ≫ Φ.obj (F.obj k) ◁ r.r) ≫ Φ.map ι ▷ I = f
      rw [Category.assoc, whisker_exchange, ← Category.assoc]
      exact (congrArg (· ≫ _) hg).trans
        ((Category.assoc _ _ _).trans ((congrArg (f ≫ ·) (hri _)).trans (Category.comp_id f)))
    · replace hg : g ≫ Φ.map (c.ι.app k) ▷ I = 0 := hg
      obtain ⟨k', l, hl⟩ := h.2 k ((g : x ⟶ Φ.obj (F.obj k) ⊗ I) ≫ Φ.obj (F.obj k) ◁ r.i) (by
        change (g ≫ _) ≫ Φ.map (c.ι.app k) ▷ I' = 0
        rw [Category.assoc, whisker_exchange, ← Category.assoc, hg, zero_comp])
      refine ⟨k', l, ?_⟩
      change g ≫ Φ.map (F.map l) ▷ I = 0
      replace hl : (g ≫ Φ.obj (F.obj k) ◁ r.i) ≫ Φ.map (F.map l) ▷ I' = 0 := hl
      rw [Category.assoc, whisker_exchange, ← Category.assoc] at hl
      rw [← Category.comp_id (g ≫ _), ← hri, ← Category.assoc]
      exact (congrArg (· ≫ _) hl).trans zero_comp
  have : P.IsStableUnderRetracts :=
    ⟨fun r h n m => hret (r.map (shiftFunctor C n)) (h n m)⟩
  have : P.IsClosedUnderIsomorphisms :=
    ⟨fun i h n m => hiso ((shiftFunctor C n).mapIso i) (h n m)⟩
  have : P.IsStableUnderShift ℤ :=
    ⟨fun a => ⟨fun I h n m => hiso ((shiftFunctorAdd C a n).app I) (h (a + n) m)⟩⟩
  have : P.IsTriangulatedClosed₂ := .mk' fun Δ hΔ h₁ h₃ n m => by
    let Δ' := (Triangle.shiftFunctor C n).obj Δ
    exact homCommutes_tensorRight_of_triangle (Δ := Δ')
      (Triangle.shift_distinguished Δ hΔ n)
      (hiso ((shiftFunctorAdd C n (-1)).app Δ.obj₃) (h₃ (n + -1) m)) (h₁ n m) (h₃ n m)
      (hiso ((shiftFunctorAdd C n 1).app Δ.obj₁) (h₁ (n + 1) m))
  have : P.IsTriangulated :=
    { exists_zero := ⟨0, isZero_zero C, fun n m => by
        have h : ∀ M, IsZero ((Φ ⋙ tensorRight ((0 : C)⟦n⟧)).obj M) := fun M =>
          (tensorLeft (Φ.obj M)).map_isZero ((shiftFunctor C n).map_isZero (isZero_zero C))
        obtain ⟨k⟩ := IsFiltered.nonempty (C := J)
        exact ⟨fun f => ⟨k, 0, (h _).eq_of_tgt _ _⟩, fun k g _ =>
          ⟨k, 𝟙 k, (h _).eq_of_tgt _ _⟩⟩⟩ }
  have hone' : P (𝟙_ C) := by
    refine ((ObjectProperty.triangEnvelope_le_iff _).2 ?_) _ hone
    rintro I ⟨W, ⟨i⟩⟩ n m
    refine hiso ((shiftFunctor C n).mapIso i ≪≫
      (((tensorRight A).commShiftIso n).app W).symm).symm ?_
    exact HomCommutes.of_natIso (Functor.isoWhiskerLeft ((Φ ⋙ tensorRight (W⟦n⟧))) proj ≪≫
      NatIso.ofComponents (fun M => α_ (Φ.obj M) (W⟦n⟧) A)
        fun f => associator_naturality_left _ _ _)
      ((HomCommutes.comp_iff adj ((Φ ⋙ tensorRight (W⟦n⟧)) ⋙ q)).2 (hX (W⟦n⟧) m))
  refine HomCommutes.of_natIso ?_ (hone' 0 m)
  exact Functor.isoWhiskerLeft Φ ((tensoringRight C).mapIso ((shiftFunctorZero C ℤ).app (𝟙_ C)) ≪≫
    rightUnitorNatIso C) ≪≫ Φ.rightUnitor

end DerivedGeometry.PerfectStacks
