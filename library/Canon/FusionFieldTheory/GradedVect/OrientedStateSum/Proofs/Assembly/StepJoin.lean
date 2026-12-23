/-
The equations of the steps of the standard tower from whiskered slabs with two circles.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Assembly.GenusPositive
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.SpanClauses

/-!
# The steps of the levels from their slabs

Let each step of the two chains of a tower be, read in bimodule functors, a transformation of a
slab whiskered by two outer parts, and let the vectors of the tuples at its two levels be, read
the same way, those of surfaces cut along the slab.  If, where the transformation of the slab is
not zero, the loops of the two circles compose as pairs, span the cells of the slab and fix the
cells into its cut on the circle that is filled, then the steps satisfy the equations that the
clause of the handlebodies asks at the levels; at the reversed chain the reading is carried along
the comparison of the objects of the two chains.

## Main results

* `FusionFieldTheory.Handles.Tower.apply_levelIndex`: a step at the levels of a hole.
* `FusionFieldTheory.Handles.Tower.eq_zero_of_whiskered`: a step read as zero.
* `FusionFieldTheory.Handles.Tower.exists_levelStep_snoc`: **the steps of the chain.**
* `FusionFieldTheory.Handles.Tower.exists_levelStep_init`: **the steps of the reversed chain.**
-/

open CategoryTheory TensorCat TensorCat.FinBimodCat
open scoped CategoryTheory.Bicategory

universe w v u

noncomputable section

namespace FusionFieldTheory.Handles.Tower

/-- What holds at the levels on the two sides of a hole holds at its place in the tower. -/
theorem apply_levelIndex {g j : ℕ} (hj : j < g) {P : Fin (g + 2) → Fin (g + 2) → Prop}
    (h : P (Fin.castSucc ⟨j, hj⟩).succ (Fin.succ ⟨j, hj⟩).succ) :
    P (levelIndex g j) (levelIndex g (j + 1)) := by
  have e₀ : levelIndex g j = (Fin.castSucc ⟨j, hj⟩).succ :=
    Fin.ext (congrArg (· + 1) (min_eq_left hj.le))
  have e₁ : levelIndex g (j + 1) = (Fin.succ ⟨j, hj⟩).succ :=
    Fin.ext (congrArg (· + 1) (min_eq_left hj))
  rwa [e₀, e₁]

variable {k : Type w} [Field k] {C D : FinTensorCat.{w, v, u} k} {o : FinBimodCat k C D}

/-- A morphism read as the zero transformation whiskered is zero. -/
theorem eq_zero_of_whiskered {Q₁ Q₂ : FinBimodCat k C D} {p : o ⟶ Q₁} {q : Q₂ ⟶ o}
    {d d' : Q₁ ⟶ Q₂} {η : d ⟶ d'} {S S' : o ⟶ o} (e : S ≅ p ≫ d ≫ q) (e' : S' ≅ p ≫ d' ≫ q)
    (u : S ⟶ S') (hη : η = 0) (hu : u ≫ e'.hom = e.hom ≫ p ◁ η ▷ q) : u = 0 := by
  have h₁ : η ▷ q = 0 := by
    rw [hη]
    exact (Bicategory.postcomp Q₁ q).map_zero _ _
  have h₂ : p ◁ η ▷ q = 0 := by
    rw [h₁]
    exact (Bicategory.precomp o p).map_zero _ _
  refine (cancel_mono e'.hom).1 ?_
  rw [hu, h₂, Limits.comp_zero, Limits.zero_comp]

variable {G : Type*} [Group G] [Fintype G] {K : Type*} [Category K] (V : K ⥤ (o ⟶ o)) {g : ℕ}
  {x : Fin (g + 2) → K} {a : ∀ i j, i ≤ j → (x i ⟶ x j)}
  (b : ∀ j, (Fin j → G) → (𝟙 o ⟶ V.obj (x (levelIndex g j))))
  (hcard : (Fintype.card G : k) ≠ 0)

include hcard

/-- **The steps of the chain at the levels.** A step read as a whiskered slab, at whose two levels
the vectors are those of cut surfaces, takes the vector of a tuple to one multiple of the sum over
its extensions. -/
theorem exists_levelStep_snoc
    (hcut : ∀ j < g, ∃ (Q₁ Q₂ : FinBimodCat k C D) (p : o ⟶ Q₁) (q : Q₂ ⟶ o) (b₁ : Q₁ ⟶ o)
      (b₂ : Q₂ ⟶ o) (d d₁ : Q₁ ⟶ Q₂) (η : d ⟶ d₁)
      (e : V.obj (x (levelIndex g j)) ≅ p ≫ d ≫ q)
      (e' : V.obj (x (levelIndex g (j + 1))) ≅ p ≫ d₁ ≫ q)
      (τ : G → G ≃ G) (gp : (Fin j → G) → (𝟙 o ⟶ p ≫ b₁)) (gq : (Fin j → G) → (b₂ ⟶ q))
      (M : G → G → (b₁ ⟶ b₁)) (L : b₁ ⟶ d₁ ≫ b₂) (γ : b₁ ⟶ d ≫ b₂),
      V.map (a _ _ (levelIndex_mono g j.le_succ)) ≫ e'.hom = e.hom ≫ p ◁ η ▷ q ∧
      (η ≠ 0 → (∀ s h s' h', M s h ≫ M s' h' = M (s * s') (h * h')) ∧
        (∀ φ : b₁ ⟶ d₁ ≫ b₂, ∃ c : G → G → k, φ = ∑ s, ∑ h, c s h • (M s h ≫ L)) ∧
        ∀ s (φ : b₁ ⟶ d ≫ b₂), M s 1 ≫ φ = φ) ∧
      (∀ z, b j z ≫ e.hom = slabVector (gp z) (gq z) γ) ∧
      ∀ z s h, b (j + 1) (Fin.snoc z (τ h s)) ≫ e'.hom = slabVector (gp z) (gq z) (M s h ≫ L)) :
    ∀ j < g, ∃ c : k, ∀ z, b j z ≫ V.map (a _ _ (levelIndex_mono g j.le_succ)) =
      c • ∑ t, b (j + 1) (Fin.snoc z t) := by
  intro j hj
  obtain ⟨Q₁, Q₂, p, q, b₁, b₂, d, d₁, η, e, e', τ, gp, gq, M, L, γ, hu, hcells, hv, hv'⟩ :=
    hcut j hj
  by_cases hη : η = 0
  · exact ⟨0, fun z => by rw [eq_zero_of_whiskered e e' _ hη hu, Limits.comp_zero, zero_smul]⟩
  obtain ⟨hM, hspan, hfix⟩ := hcells hη
  obtain ⟨c, hc⟩ := hspan (γ ≫ η ▷ b₂)
  exact exists_step_snoc_of_span τ gp gq M hM L hcard γ η c hc
    (fun s => by rw [← Category.assoc, hfix s γ]) e e' _ hu _ _ hv hv'

/-- **The steps of the reversed chain at the levels.** A step of the reversed chain read as a
whiskered slab, at whose two levels the vectors, carried to that chain, are those of cut surfaces,
either meets vanishing vectors or takes the vector of a tuple to one multiple of that of its
restriction. -/
theorem exists_levelStep_init {y : Fin (g + 2) → K} {a' : ∀ i j, i ≤ j → (y i ⟶ y j)}
    (m : ∀ l : Fin (g + 1), y l.succ.rev ≅ x l.succ)
    (hcut : ∀ j < g, ∃ (Q₁ Q₂ : FinBimodCat k C D) (p : o ⟶ Q₁) (q : Q₂ ⟶ o) (b₁ : Q₁ ⟶ o)
      (b₂ : Q₂ ⟶ o) (d₁ d : Q₁ ⟶ Q₂) (η : d₁ ⟶ d)
      (e : V.obj (y (levelIndex g (j + 1)).rev) ≅ p ≫ d₁ ≫ q)
      (e' : V.obj (y (levelIndex g j).rev) ≅ p ≫ d ≫ q)
      (τ : G → G ≃ G) (gp : (Fin j → G) → (𝟙 o ⟶ p ≫ b₁)) (gq : (Fin j → G) → (b₂ ⟶ q))
      (M : G → G → (b₁ ⟶ b₁)) (L : b₁ ⟶ d₁ ≫ b₂) (γ : b₁ ⟶ d ≫ b₂),
      V.map (a' _ _ (rev_levelIndex_le g j.le_succ)) ≫ e'.hom = e.hom ≫ p ◁ η ▷ q ∧
      (η ≠ 0 → (∀ s h s' h', M s h ≫ M s' h' = M (s * s') (h * h')) ∧
        (∃ Γ : b₁ ⟶ d ≫ b₂, ∀ φ : b₁ ⟶ d ≫ b₂, ∃ c : G → k, φ = ∑ h, c h • (M 1 h ≫ Γ)) ∧
        ∀ s (φ : b₁ ⟶ d ≫ b₂), M s 1 ≫ φ = φ) ∧
      (∀ z s h, b (j + 1) (Fin.snoc z (τ h s)) ≫ V.map (m (levelPlace g (j + 1))).inv ≫ e.hom =
        slabVector (gp z) (gq z) (M s h ≫ L)) ∧
      ∀ z h, b j z ≫ V.map (m (levelPlace g j)).inv ≫ e'.hom =
        slabVector (gp z) (gq z) (M 1 h ≫ γ)) :
    ∀ j < g, (∀ z, b j z = 0) ∨ ∃ c : k, ∀ z,
      b (j + 1) z ≫ V.map (m (levelPlace g (j + 1))).inv ≫
          V.map (a' _ _ (rev_levelIndex_le g j.le_succ)) ≫ V.map (m (levelPlace g j)).hom =
        c • b j (Fin.init z) := by
  intro j hj
  obtain ⟨Q₁, Q₂, p, q, b₁, b₂, d₁, d, η, e, e', τ, gp, gq, M, L, γ, hu, hcells, hv, hv'⟩ :=
    hcut j hj
  have key : ∀ {A A' B B' E E' : o ⟶ o} (mA : A ≅ A') (mB : B ≅ B') (f : A ⟶ B) (e : A ≅ E)
      (e' : B ≅ E') (t : E ⟶ E'), f ≫ e'.hom = e.hom ≫ t →
      (mA.inv ≫ f ≫ mB.hom) ≫ (mB.symm ≪≫ e').hom = (mA.symm ≪≫ e).hom ≫ t :=
    fun mA mB f e e' t h => by simp [h]
  by_cases hη : η = 0
  · have key₀ : ∀ {A A' B B' : o ⟶ o} (s : 𝟙 o ⟶ A) (t : A ⟶ A') (f : A' ⟶ B) (t' : B ⟶ B')
        (s' : 𝟙 o ⟶ B'), f = 0 → s ≫ t ≫ f ≫ t' = (0 : k) • s' := fun s t f t' s' h => by simp [h]
    exact Or.inr ⟨0, fun z => key₀ _ _ _ _ _ (eq_zero_of_whiskered e e' _ hη hu)⟩
  obtain ⟨hM, ⟨Γ, hspan⟩, hfix⟩ := hcells hη
  exact exists_step_init_of_span τ gp gq M hM L hcard γ η Γ hspan (fun s => hfix s _)
    ((V.mapIso (m (levelPlace g (j + 1)))).symm ≪≫ e)
    ((V.mapIso (m (levelPlace g j))).symm ≪≫ e') _
    (key (V.mapIso (m (levelPlace g (j + 1)))) (V.mapIso (m (levelPlace g j))) _ e e' _ hu)
    _ _ hv hv'

end FusionFieldTheory.Handles.Tower
