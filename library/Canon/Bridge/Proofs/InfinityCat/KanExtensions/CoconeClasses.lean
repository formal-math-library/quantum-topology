import Canon.Bridge.Proofs.InfinityCat.KanExtensions.RestrictionClasses
import Canon.Lemmas.HigherCat.WeakEquivalence
import Canon.Lemmas.InfinityCat.AltSliceLeftFibration
import Canon.Lemmas.InfinityCat.ColimitHomotopyCategory
import Canon.Lemmas.InfinityCat.LeftStraighten.FibrewiseInitial
import Canon.Lemmas.InfinityCat.NerveSlice
import Canon.Lemmas.InfinityCat.OverSliceColimit
import Canon.Lemmas.InfinityCat.SliceLifting

/-!
# Colimits from classes of families of cocones

Two families of cocones with the same points and the same class, as transformations of families of
diagrams, are homotopic over the points.  So if restriction along `i : K' ⟶ K` is bijective on
classes of families of cocones under a diagram `p` on `K`, the slice under `p` is fibrewise
equivalent to the slice under `i ≫ p`, and `p` has a colimit as soon as `i ≫ p` has one.

See more: Lurie, *Higher topos theory*, Proposition 4.3.2.15 and Lemma 4.3.2.13.

## Main results

* `InfinityCat.KanExtensions.exists_homotopy_lift_of_cylinderHom_eq`
* `InfinityCat.KanExtensions.exists_isColimitCocone_of_restriction_bijective`
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite Limits
open CartesianMonoidalCategory (fst snd lift)
open HomologyTheories

universe u

noncomputable section

namespace InfinityCat.KanExtensions

variable {K K' Y E : SSet.{u}} [SSet.Quasicategory E]

/-- The prism carrying a triangle of transformations to a homotopy of families of cocones. -/
def conePrism (K Y : SSet.{u}) : (K ⊗ (Y ⊗ Δ[1])) ⊗ Δ[1] ⟶ K ⊗ (Y ⊗ Δ[2]) :=
  lift (fst (K ⊗ (Y ⊗ Δ[1])) Δ[1] ≫ fst K (Y ⊗ Δ[1]))
    (lift (fst (K ⊗ (Y ⊗ Δ[1])) Δ[1] ≫ snd K (Y ⊗ Δ[1]) ≫ fst Y Δ[1])
      (lift (fst (K ⊗ (Y ⊗ Δ[1])) Δ[1] ≫ snd K (Y ⊗ Δ[1]) ≫ snd Y Δ[1])
        (snd (K ⊗ (Y ⊗ Δ[1])) Δ[1]) ≫ squareToTriangle.{u}))

omit [SSet.Quasicategory E] in
/-- The prism at the start of the cocones. -/
theorem ι₀_conePrism : SSet.ι₀ ≫ conePrism K Y =
    K ◁ (fst Y Δ[1] ≫ SSet.ι₀) ≫ K ◁ (Y ◁ SSet.stdSimplex.δ (2 : Fin 3)) := by
  ext m ⟨k, y, t⟩
  · exact Eq.trans (b := k) rfl rfl
  · exact Eq.trans (b := y) rfl rfl
  · exact SSet.stdSimplex.ext _ _ fun l ↦
      (by decide : ∀ a : Fin 2, (![![0, 1], ![0, 2]] : Fin 2 → Fin 2 → Fin 3) a 0 =
        (2 : Fin 3).succAbove 0) (SSet.stdSimplex.asOrderHom t l)

omit [SSet.Quasicategory E] in
/-- The prism at the points of the cocones. -/
theorem ι₁_conePrism :
    SSet.ι₁ ≫ conePrism K Y = K ◁ (Y ◁ SSet.stdSimplex.δ (0 : Fin 3)) := by
  ext m ⟨k, y, t⟩
  · exact Eq.trans (b := k) rfl rfl
  · exact Eq.trans (b := y) rfl rfl
  · exact SSet.stdSimplex.ext _ _ fun l ↦
      (by decide : ∀ a : Fin 2, (![![0, 1], ![0, 2]] : Fin 2 → Fin 2 → Fin 3) a 1 =
        (0 : Fin 3).succAbove a) (SSet.stdSimplex.asOrderHom t l)

omit [SSet.Quasicategory E] in
/-- The prism at the start of the homotopy. -/
theorem whiskerLeft_ι₀_conePrism : (K ◁ SSet.ι₀) ▷ Δ[1] ≫ conePrism K Y =
    (α_ K Y Δ[1]).hom ≫ K ◁ (Y ◁ SSet.stdSimplex.δ (2 : Fin 3)) := by
  ext m ⟨⟨k, y⟩, t⟩
  · exact Eq.trans (b := k) rfl rfl
  · exact Eq.trans (b := y) rfl rfl
  · exact SSet.stdSimplex.ext _ _ fun l ↦
      (by decide : ∀ a : Fin 2, (![![0, 1], ![0, 2]] : Fin 2 → Fin 2 → Fin 3) 0 a =
        (2 : Fin 3).succAbove a) (SSet.stdSimplex.asOrderHom t l)

omit [SSet.Quasicategory E] in
/-- The prism at the end of the homotopy. -/
theorem whiskerLeft_ι₁_conePrism : (K ◁ SSet.ι₁) ▷ Δ[1] ≫ conePrism K Y =
    (α_ K Y Δ[1]).hom ≫ K ◁ (Y ◁ SSet.stdSimplex.δ (1 : Fin 3)) := by
  ext m ⟨⟨k, y⟩, t⟩
  · exact Eq.trans (b := k) rfl rfl
  · exact Eq.trans (b := y) rfl rfl
  · exact SSet.stdSimplex.ext _ _ fun l ↦
      (by decide : ∀ a : Fin 2, (![![0, 1], ![0, 2]] : Fin 2 → Fin 2 → Fin 3) 1 a =
        (1 : Fin 3).succAbove a) (SSet.stdSimplex.asOrderHom t l)

/-- Families of cocones with the same points and the same class are homotopic over the points. -/
theorem exists_homotopy_lift_of_cylinderHom_eq {p : K ⟶ E} {G G' : (K ⊗ Y) ⊗ Δ[1] ⟶ E}
    {v : Y ⟶ E} (h₀ : SSet.ι₀ ≫ G = fst K Y ≫ p) (h₁ : SSet.ι₁ ≫ G = snd K Y ≫ v)
    (h₀' : SSet.ι₀ ≫ G' = fst K Y ≫ p) (h₁' : SSet.ι₁ ≫ G' = snd K Y ≫ v)
    (h : cylinderHom (curryTransformation G) (f := MonoidalClosed.curry (fst K Y ≫ p))
        (g := MonoidalClosed.curry (snd K Y ≫ v)) (by rw [ι₀_curryTransformation, h₀])
        (by rw [ι₁_curryTransformation, h₁]) =
      cylinderHom (curryTransformation G') (by rw [ι₀_curryTransformation, h₀'])
        (by rw [ι₁_curryTransformation, h₁'])) :
    ∃ H : Y ⊗ Δ[1] ⟶ altSlice p, SSet.ι₀ ≫ H = altSlice.lift G v h₀ h₁ ∧
      SSet.ι₁ ≫ H = altSlice.lift G' v h₀' h₁' ∧ H ≫ altSlice.forget p = fst _ _ ≫ v := by
  let w := MonoidalClosed.curry (snd K Y ≫ v)
  obtain ⟨σ, s₂, s₀, s₁⟩ := (cylinderHom_comp_iff (a := curryTransformation G)
    (b := fst Y Δ[1] ≫ w) (c := curryTransformation G')
    (by rw [ι₀_curryTransformation, h₀]) (by rw [ι₁_curryTransformation, h₁])
    (SSet.ι₀_fst_assoc _ w) (SSet.ι₁_fst_assoc _ w)
    (by rw [ι₀_curryTransformation, h₀']) (by rw [ι₁_curryTransformation, h₁'])).1
      (by rw [cylinderHom_fst, Category.comp_id, h])
  let Q : (K ⊗ (Y ⊗ Δ[1])) ⊗ Δ[1] ⟶ E := conePrism K Y ≫ MonoidalClosed.uncurry σ
  have e₂ : (K ◁ (Y ◁ SSet.stdSimplex.δ (2 : Fin 3))) ≫ MonoidalClosed.uncurry σ =
      (α_ K Y Δ[1]).inv ≫ G :=
    ((uncurry_natural_left _ _).symm.trans (congrArg MonoidalClosed.uncurry s₂)).trans
      (uncurry_curry _)
  have e₁ : (K ◁ (Y ◁ SSet.stdSimplex.δ (1 : Fin 3))) ≫ MonoidalClosed.uncurry σ =
      (α_ K Y Δ[1]).inv ≫ G' :=
    ((uncurry_natural_left _ _).symm.trans (congrArg MonoidalClosed.uncurry s₁)).trans
      (uncurry_curry _)
  have e₀ : (K ◁ (Y ◁ SSet.stdSimplex.δ (0 : Fin 3))) ≫ MonoidalClosed.uncurry σ =
      K ◁ fst Y Δ[1] ≫ snd K Y ≫ v :=
    ((uncurry_natural_left _ _).symm.trans (congrArg MonoidalClosed.uncurry s₀)).trans
      ((uncurry_natural_left _ _).trans (congrArg (_ ≫ ·) (uncurry_curry _)))
  have hQ₀ : SSet.ι₀ ≫ Q = fst K (Y ⊗ Δ[1]) ≫ p := by
    rw [← Category.assoc, ι₀_conePrism, Category.assoc, e₂, ← Category.assoc]
    have e : K ◁ (fst Y Δ[1] ≫ SSet.ι₀) ≫ (α_ K Y Δ[1]).inv =
        K ◁ fst Y Δ[1] ≫ SSet.ι₀ := by
      ext : 2 <;> simp [SSet.comp_const]
    rw [e, Category.assoc, h₀, CartesianMonoidalCategory.whiskerLeft_fst_assoc]
  have hQ₁ : SSet.ι₁ ≫ Q = snd K (Y ⊗ Δ[1]) ≫ fst Y Δ[1] ≫ v := by
    rw [← Category.assoc, ι₁_conePrism, e₀, CartesianMonoidalCategory.whiskerLeft_snd_assoc]
  have hend : (K ◁ SSet.ι₀) ▷ Δ[1] ≫ Q = G ∧ (K ◁ SSet.ι₁) ▷ Δ[1] ≫ Q = G' := by
    constructor
    · rw [← Category.assoc, whiskerLeft_ι₀_conePrism, Category.assoc, e₂, Iso.hom_inv_id_assoc]
    · rw [← Category.assoc, whiskerLeft_ι₁_conePrism, Category.assoc, e₁, Iso.hom_inv_id_assoc]
  refine ⟨altSlice.lift Q (fst _ _ ≫ v) hQ₀ hQ₁, ?_, ?_, altSlice.lift_forget' _ _ _ _⟩
  · rw [altSlice.comp_lift]
    congr 1
    exact hend.1
  · rw [altSlice.comp_lift]
    congr 1
    exact hend.2

omit [SSet.Quasicategory E] in
/-- Restriction of families of cocones along a map of the shapes. -/
theorem lift_comp_precompOf (i : K' ⟶ K) {p : K ⟶ E} (G : (K ⊗ Y) ⊗ Δ[1] ⟶ E) (v : Y ⟶ E)
    (h₀ : SSet.ι₀ ≫ G = fst K Y ≫ p) (h₁ : SSet.ι₁ ≫ G = snd K Y ≫ v) :
    altSlice.lift G v h₀ h₁ ≫ altSlice.precompOf i (rfl : i ≫ p = i ≫ p) =
      altSlice.lift ((i ▷ Y) ▷ Δ[1] ≫ G) v
        (by rw [SSet.ι₀_comp_assoc, h₀, CartesianMonoidalCategory.whiskerRight_fst_assoc])
        (by rw [SSet.ι₁_comp_assoc, h₁, CartesianMonoidalCategory.whiskerRight_snd_assoc]) := by
  ext n z
  apply altSlice.obj_ext
  swap
  · rfl
  change (i ▷ SSet.stdSimplex.obj n.unop) ▷ Δ[1] ≫ (K ◁ _) ▷ Δ[1] ≫ G =
    (K' ◁ _) ▷ Δ[1] ≫ (i ▷ Y) ▷ Δ[1] ≫ G
  rw [← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, whisker_exchange]

omit [SSet.Quasicategory E] in
/-- Maps over a base which are inverse up to homotopies over it are weak equivalences on the
fibres. -/
theorem isWeakEquivalence_onFibre_of_homotopies {A B T : SSet.{u}} {pA : A ⟶ T} {pB : B ⟶ T}
    (Φ : A ⟶ B) (Ψ : B ⟶ A) (hΦ : Φ ≫ pB = pA) (hΨ : Ψ ≫ pA = pB)
    (H : A ⊗ Δ[1] ⟶ A) (H₀ : SSet.ι₀ ≫ H = Φ ≫ Ψ) (H₁ : SSet.ι₁ ≫ H = 𝟙 A)
    (Hf : H ≫ pA = fst _ _ ≫ pA)
    (H' : B ⊗ Δ[1] ⟶ B) (H₀' : SSet.ι₀ ≫ H' = Ψ ≫ Φ) (H₁' : SSet.ι₁ ≫ H' = 𝟙 B)
    (Hf' : H' ≫ pB = fst _ _ ≫ pB) (s : (Δ[0] : SSet.{u}) ⟶ T) :
    HigherCat.IsWeakEquivalence (SSet.leftFibrations.onFibre Φ hΦ s) := by
  have htr : ∀ {X : SSet.{u}} (π : X ⟶ T) (H : X ⊗ Δ[1] ⟶ X) (Ξ : X ⟶ X),
      SSet.ι₀ ≫ H = Ξ → SSet.ι₁ ≫ H = 𝟙 X → H ≫ π = fst _ _ ≫ π →
      ∀ (Ξs : pullback π s ⟶ pullback π s), Ξs ≫ pullback.fst π s = pullback.fst π s ≫ Ξ →
        HigherCat.HomotopyClass.mk Ξs = HigherCat.HomotopyClass.mk (𝟙 _) := by
    intro X π H Ξ h₀ h₁ hπ Ξs hΞs
    let Hs : pullback π s ⊗ Δ[1] ⟶ pullback π s :=
      pullback.lift (pullback.fst π s ▷ Δ[1] ≫ H) (fst _ _ ≫ pullback.snd π s) (by
        rw [Category.assoc, hπ, CartesianMonoidalCategory.whiskerRight_fst_assoc, Category.assoc,
          pullback.condition])
    refine HigherCat.HomotopyClass.mk_eq_of_homotopy ⟨Hs, ?_, ?_, ?_⟩
    · change SSet.ι₀ ≫ Hs = Ξs
      refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
      rw [Category.assoc, pullback.lift_fst, SSet.ι₀_comp_assoc, h₀, hΞs]
    · change SSet.ι₁ ≫ Hs = 𝟙 _
      refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
      rw [Category.assoc, pullback.lift_fst, SSet.ι₁_comp_assoc, h₁, Category.comp_id,
        Category.id_comp]
    · ext _ ⟨⟨_, h⟩, _⟩; simp at h
  refine HigherCat.isWeakEquivalence_of_homotopyInverse _
    (SSet.leftFibrations.onFibre Ψ hΨ s) ?_ ?_
  · exact htr _ H (Φ ≫ Ψ) H₀ H₁ Hf _ (by simp)
  · exact htr _ H' (Ψ ≫ Φ) H₀' H₁' Hf' _ (by simp)

/-- If restriction along `i` is bijective on the classes of families of cocones under `p`, then
`p` has a colimit as soon as its restriction has one. -/
theorem exists_isColimitCocone_of_restriction_bijective (i : K' ⟶ K) (p : K ⟶ E)
    (hsurj : ∀ (Y : SSet.{u}) [SSet.Quasicategory Y] (v : Y ⟶ E) (c : (K' ⊗ Y) ⊗ Δ[1] ⟶ E)
      (c₀ : SSet.ι₀ ≫ c = fst K' Y ≫ i ≫ p) (c₁ : SSet.ι₁ ≫ c = snd K' Y ≫ v),
      ∃ (k : (K ⊗ Y) ⊗ Δ[1] ⟶ E) (k₀ : SSet.ι₀ ≫ k = fst K Y ≫ p)
        (k₁ : SSet.ι₁ ≫ k = snd K Y ≫ v),
        cylinderHom (curryTransformation ((i ▷ Y) ▷ Δ[1] ≫ k))
            (f := MonoidalClosed.curry (fst K' Y ≫ i ≫ p))
            (g := MonoidalClosed.curry (snd K' Y ≫ v))
            (by rw [ι₀_curryTransformation, SSet.ι₀_comp_assoc, k₀,
              CartesianMonoidalCategory.whiskerRight_fst_assoc])
            (by rw [ι₁_curryTransformation, SSet.ι₁_comp_assoc, k₁,
              CartesianMonoidalCategory.whiskerRight_snd_assoc]) =
          cylinderHom (curryTransformation c) (by rw [ι₀_curryTransformation, c₀])
            (by rw [ι₁_curryTransformation, c₁]))
    (hinj : ∀ (Y : SSet.{u}) [SSet.Quasicategory Y] (v : Y ⟶ E)
      (k k' : (K ⊗ Y) ⊗ Δ[1] ⟶ E) (k₀ : SSet.ι₀ ≫ k = fst K Y ≫ p)
      (k₁ : SSet.ι₁ ≫ k = snd K Y ≫ v) (k₀' : SSet.ι₀ ≫ k' = fst K Y ≫ p)
      (k₁' : SSet.ι₁ ≫ k' = snd K Y ≫ v),
      cylinderHom (curryTransformation ((i ▷ Y) ▷ Δ[1] ≫ k))
            (f := MonoidalClosed.curry (fst K' Y ≫ i ≫ p))
            (g := MonoidalClosed.curry (snd K' Y ≫ v))
            (by rw [ι₀_curryTransformation, SSet.ι₀_comp_assoc, k₀,
              CartesianMonoidalCategory.whiskerRight_fst_assoc])
            (by rw [ι₁_curryTransformation, SSet.ι₁_comp_assoc, k₁,
              CartesianMonoidalCategory.whiskerRight_snd_assoc]) =
          cylinderHom (curryTransformation ((i ▷ Y) ▷ Δ[1] ≫ k'))
            (by rw [ι₀_curryTransformation, SSet.ι₀_comp_assoc, k₀',
              CartesianMonoidalCategory.whiskerRight_fst_assoc])
            (by rw [ι₁_curryTransformation, SSet.ι₁_comp_assoc, k₁',
              CartesianMonoidalCategory.whiskerRight_snd_assoc]) →
        cylinderHom (curryTransformation k) (f := MonoidalClosed.curry (fst K Y ≫ p))
            (g := MonoidalClosed.curry (snd K Y ≫ v)) (by rw [ι₀_curryTransformation, k₀])
            (by rw [ι₁_curryTransformation, k₁]) =
          cylinderHom (curryTransformation k') (by rw [ι₀_curryTransformation, k₀'])
            (by rw [ι₁_curryTransformation, k₁']))
    (hcol : ∃ (h : K' ⊗ Δ[1] ⟶ E) (x : E _⦋0⦌), SSet.ι₀ ≫ h = i ≫ p ∧ IsColimitCocone h x) :
    ∃ (h : K ⊗ Δ[1] ⟶ E) (x : E _⦋0⦌), SSet.ι₀ ≫ h = p ∧ IsColimitCocone h x := by
  have hA := altSlice.leftFibrations_forget p
  have hB := altSlice.leftFibrations_forget (i ≫ p)
  have := hA.innerFibration
  have : SSet.Quasicategory (altSlice p) := SSet.quasicategory_of_innerFibration (altSlice.forget p)
  have := hB.innerFibration
  have : SSet.Quasicategory (altSlice (i ≫ p)) :=
    SSet.quasicategory_of_innerFibration (altSlice.forget (i ≫ p))
  let Φ : altSlice p ⟶ altSlice (i ≫ p) := altSlice.precompOf i rfl
  have hΦ : Φ ≫ altSlice.forget (i ≫ p) = altSlice.forget p := altSlice.precompOf_comp_proj i rfl
  obtain ⟨Ga, va, a₀, a₁, hGa⟩ := altSlice.exists_lift_eq (𝟙 (altSlice p))
  obtain rfl : va = altSlice.forget p := by
    rw [← altSlice.lift_forget' Ga va a₀ a₁, hGa, Category.id_comp]
  obtain ⟨Gb, vb, b₀, b₁, hGb⟩ := altSlice.exists_lift_eq (𝟙 (altSlice (i ≫ p)))
  obtain rfl : vb = altSlice.forget (i ≫ p) := by
    rw [← altSlice.lift_forget' Gb vb b₀ b₁, hGb, Category.id_comp]
  obtain ⟨k, k₀, k₁, hk⟩ := hsurj _ _ Gb b₀ b₁
  let Ψ : altSlice (i ≫ p) ⟶ altSlice p := altSlice.lift k _ k₀ k₁
  have hΨ : Ψ ≫ altSlice.forget p = altSlice.forget (i ≫ p) := altSlice.lift_forget' _ _ _ _
  obtain ⟨H, H₀, H₁, Hf⟩ := exists_homotopy_lift_of_cylinderHom_eq _ _ b₀ b₁ hk
  rw [← lift_comp_precompOf i k _ k₀ k₁] at H₀
  rw [hGb] at H₁
  -- the other composite
  have l₀ : SSet.ι₀ ≫ (K ◁ Φ) ▷ Δ[1] ≫ k = fst K _ ≫ p := by
    rw [SSet.ι₀_comp_assoc, k₀, CartesianMonoidalCategory.whiskerLeft_fst_assoc]
  have l₁ : SSet.ι₁ ≫ (K ◁ Φ) ▷ Δ[1] ≫ k = snd K _ ≫ altSlice.forget p := by
    rw [SSet.ι₁_comp_assoc, k₁, CartesianMonoidalCategory.whiskerLeft_snd_assoc, hΦ]
  have hΦb : (i ▷ altSlice p) ▷ Δ[1] ≫ Ga = (K' ◁ Φ) ▷ Δ[1] ≫ Gb := by
    have e₁ : altSlice.lift Ga (altSlice.forget p) a₀ a₁ ≫ altSlice.precompOf i rfl = Φ := by
      rw [hGa, Category.id_comp]
    have e₂ : Φ ≫ altSlice.lift Gb (altSlice.forget (i ≫ p)) b₀ b₁ = Φ := by
      rw [hGb, Category.comp_id]
    rw [lift_comp_precompOf] at e₁
    rw [altSlice.comp_lift] at e₂
    exact (altSlice.eq_of_lift_eq (e₁.trans e₂.symm)).1
  have hx : (i ▷ altSlice p) ▷ Δ[1] ≫ (K ◁ Φ) ▷ Δ[1] ≫ k =
      (K' ◁ Φ) ▷ Δ[1] ≫ (i ▷ altSlice (i ≫ p)) ▷ Δ[1] ≫ k := by
    rw [← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, whisker_exchange]
  have hg₀ : Φ ≫ MonoidalClosed.curry (fst K' (altSlice (i ≫ p)) ≫ i ≫ p) =
      MonoidalClosed.curry (fst K' (altSlice p) ≫ i ≫ p) := by
    rw [← curry_natural_left, CartesianMonoidalCategory.whiskerLeft_fst_assoc]
  have hg₁ : Φ ≫ MonoidalClosed.curry (snd K' (altSlice (i ≫ p)) ≫ altSlice.forget (i ≫ p)) =
      MonoidalClosed.curry (snd K' (altSlice p) ≫ altSlice.forget p) := by
    rw [← curry_natural_left, CartesianMonoidalCategory.whiskerLeft_snd_assoc, hΦ]
  obtain ⟨H', H'₀, H'₁, Hf'⟩ := exists_homotopy_lift_of_cylinderHom_eq l₀ l₁ a₀ a₁
    (hinj _ _ _ _ l₀ l₁ a₀ a₁ ((cylinderHom_congr (by
        rw [hx, ← whiskerRight_curryTransformation])).trans
      ((cylinderHom_whiskerRight_congr Φ hk hg₀ hg₁).trans
        (cylinderHom_congr (by rw [whiskerRight_curryTransformation, hΦb])))))
  rw [hGa] at H'₁
  have H'₀' : SSet.ι₀ ≫ H' = Φ ≫ Ψ := by
    rw [H'₀, altSlice.comp_lift]
    congr 1
  -- on the fibres
  have hw := isWeakEquivalence_onFibre_of_homotopies Φ Ψ hΦ hΨ H' H'₀' H'₁ Hf' H H₀ H₁ Hf
  obtain ⟨h, x, h₀, hx₀⟩ := hcol
  obtain ⟨a, ha, -⟩ := SSet.leftFibrations.exists_isStronglyInitial hA hB Φ hΦ hw
    ((isColimitCocone_iff_isStronglyInitial_coconeVertexOf h x h₀ hx₀.choose).1 hx₀)
  obtain ⟨l, z, l₀', l₁', rfl⟩ := altSlice.exists_eq_coconeVertexOf a
  exact ⟨l, z, l₀', (isColimitCocone_iff_isStronglyInitial_coconeVertexOf l z l₀' l₁').2 ha⟩

end InfinityCat.KanExtensions
