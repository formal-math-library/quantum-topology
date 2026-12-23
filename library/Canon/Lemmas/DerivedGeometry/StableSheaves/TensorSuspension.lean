import Canon.Lemmas.InfinityCat.ExactOfPreservesColimits
import Canon.Lemmas.InfinityCat.MultilinearCurrying
import Canon.Lemmas.InfinityCat.Stable.CofibreExistence
import Canon.Lemmas.InfinityCat.Stable.SuspensionCriterion
import Canon.Lemmas.InfinityCat.Stable.SuspensionTarget
import Canon.Lemmas.InfinityCat.TransportTensor
import Canon.Lemmas.SatakeTheory.Tori.Fibres.EquivalenceCancel

/-!
# Stability from a tensor product whose unit is a suspension

Let a pointed quasicategory with pushouts have a product that preserves pushouts and zero objects
in each variable, and let its unit be the suspension of an object `W`.  Then the product with `W`
is inverse to suspension, so the quasicategory is stable (compare Lurie, *Higher algebra*,
Corollary 1.4.2.27).

## Main result

* `InfinityCat.isStableCategory_of_tensor_suspension`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat

variable {X : SSet.{u}} [Quasicategory X]

omit [Quasicategory X] in
/-- A map to squares whose values are suspension squares is a map to suspension squares. -/
theorem exists_lift_suspensionDiagrams {A : SSet.{u}}
    (G : A ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj X)
    (h : ∀ a, (IsZeroVertex X ((homOfVertex (G.app _ a)).app _ (unitSquareVertex 0 1)) ∧
      IsPushoutSquare ((unitSquareTriangle 0 1).map (homOfVertex (G.app _ a)))
        ((unitSquareTriangle 1 0).map (homOfVertex (G.app _ a)))) ∧
      IsZeroVertex X ((homOfVertex (G.app _ a)).app _ (unitSquareVertex 1 0))) :
    ∃ G' : A ⟶ (suspensionDiagrams X : SSet.{u}), G' ≫ (suspensionDiagrams X).ι = G :=
  ⟨Subcomplex.lift G (by
    rintro n _ ⟨σ, rfl⟩ f
    have h := h (A.map f.op σ)
    rw [NatTrans.naturality_apply] at h
    exact h), Subcomplex.lift_ι _ _⟩

/-- **A pointed quasicategory with pushouts is stable when the unit of a product that preserves
them is a suspension.** -/
theorem isStableCategory_of_tensor_suspension (h₀ : ∃ v, IsZeroVertex X v)
    (hp : HasColimitsOfShape (Λ[2, 0] : SSet.{u}) X) (T : X ⊗ X ⟶ X)
    (hT : ∀ x, PreservesColimitsOfShape (Λ[2, 0] : SSet.{u}) (lift (SSet.const x) (𝟙 X) ≫ T))
    (hT₀ : ∀ x v, IsZeroVertex X v → IsZeroVertex X (T.app _ (x, v)))
    (w : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X) (hw₁ : IsZeroVertex X (w.app _ (unitSquareVertex 0 1)))
    (hw₂ : IsZeroVertex X (w.app _ (unitSquareVertex 1 0)))
    (hw : IsPushoutSquare ((unitSquareTriangle 0 1).map w) ((unitSquareTriangle 1 0).map w))
    (hW : PreservesColimitsOfShape (Λ[2, 0] : SSet.{u})
      (lift (𝟙 X) (SSet.const (w.app _ (unitSquareVertex 0 0))) ≫ T))
    (hW₀ : ∀ v, IsZeroVertex X v → IsZeroVertex X (T.app _ (v, w.app _ (unitSquareVertex 0 0))))
    (hU : AreNaturallyEquivalent
      (lift (𝟙 X) (SSet.const (w.app _ (unitSquareVertex 1 1))) ≫ T) (𝟙 X)) :
    IsStableCategory X := by
  let E₀ := (suspensionDiagrams X).ι ≫ evalAt X (unitSquareVertex 0 0)
  let E₁ := (suspensionDiagrams X).ι ≫ evalAt X (unitSquareVertex 1 1)
  have hE₀ : IsEquivalence E₀ := isEquivalence_suspensionFirstCorner h₀ hp
  have : Quasicategory (suspensionDiagrams X : SSet.{u}) := hE₀.1
  let P : X ⟶ X := lift (𝟙 X) (SSet.const (w.app _ (unitSquareVertex 0 0))) ≫ T
  have hPv : ∀ v, P.app _ v = T.app _ (v, w.app _ (unitSquareVertex 0 0)) := fun v =>
    congrArg (T.app _) (Prod.ext rfl (SSet.const_app_vertex _ v))
  -- the suspension squares given by the square of the unit
  let G₀ : X ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj X :=
    MonoidalClosed.curry (lift (snd _ _) (fst _ _ ≫ w) ≫ T)
  have hG₀ : ∀ x, homOfVertex (G₀.app _ x) = w ≫ lift (SSet.const x) (𝟙 X) ≫ T := fun x => by
    refine (homOfVertex_app_eq G₀ x).trans ?_
    rw [MonoidalClosed.uncurry_curry, comp_lift_assoc, comp_lift_assoc, lift_snd,
      lift_fst_assoc, Category.id_comp, Category.comp_id, SSet.comp_const]
  have hG₀e : ∀ q, G₀ ≫ evalAt X q = lift (𝟙 X) (SSet.const (w.app _ q)) ≫ T := fun q => by
    rw [comp_evalAt, MonoidalClosed.uncurry_curry, comp_lift_assoc, lift_snd, lift_fst_assoc,
      SSet.const_comp]
  obtain ⟨G, hG⟩ := exists_lift_suspensionDiagrams G₀ fun x => by
    have hv : ∀ q, (homOfVertex (G₀.app _ x)).app _ q = T.app _ (x, w.app _ q) := fun q => by
      rw [hG₀]
      exact congrArg (T.app _) (Prod.ext (SSet.const_app_vertex _ _) rfl)
    refine ⟨⟨(hv _).symm ▸ hT₀ x _ hw₁, ?_⟩, (hv _).symm ▸ hT₀ x _ hw₂⟩
    rw [hG₀]
    exact isPushoutSquare_comp_of_preserves (hT x) hw
  -- tensoring squares with `W`
  obtain ⟨Q, hQ⟩ := exists_lift_suspensionDiagrams
    ((suspensionDiagrams X).ι ≫ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).map P) fun F => by
    have hF := (mem_suspensionDiagrams_iff F.1).1 F.2
    have e : homOfVertex (((suspensionDiagrams X).ι ≫ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).map P).app
        _ F) = homOfVertex F.1 ≫ P := homOfVertex_map P F.1
    rw [e]
    refine ⟨⟨?_, isPushoutSquare_comp_of_preserves hW hF.1.2⟩, ?_⟩
    · exact (hPv _).symm ▸ hW₀ _ hF.1.1
    · exact (hPv _).symm ▸ hW₀ _ hF.2
  have hG0 : G ≫ E₀ = P :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ evalAt X _) hG).trans (hG₀e _))
  have hG1 : AreNaturallyEquivalent (G ≫ E₁) (𝟙 X) := by
    rw [show G ≫ E₁ = lift (𝟙 X) (SSet.const (w.app _ (unitSquareVertex 1 1))) ≫ T from
      (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ evalAt X _) hG).trans (hG₀e _))]
    exact hU
  have hQe : ∀ q, Q ≫ (suspensionDiagrams X).ι ≫ evalAt X q =
      ((suspensionDiagrams X).ι ≫ evalAt X q) ≫ P := fun q => by
    have e : (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).map P ≫ evalAt X q = evalAt X q ≫ P := rfl
    rw [← Category.assoc, hQ, Category.assoc, e, Category.assoc]
  have hQG : AreNaturallyEquivalent Q (E₀ ≫ G) := hE₀.cancel_right (by
    have e : Q ≫ E₀ = (E₀ ≫ G) ≫ E₀ := (hQe _).trans
      (((congrArg (E₀ ≫ ·) hG0).symm).trans (Category.assoc _ _ _).symm)
    rw [e]
    exact areNaturallyEquivalent_refl _)
  have h₁ : AreNaturallyEquivalent (E₁ ≫ G) (𝟙 _) := hE₀.cancel_right (by
    have e : (E₁ ≫ G) ≫ E₀ = Q ≫ E₁ :=
      (Category.assoc _ _ _).trans ((congrArg (E₁ ≫ ·) hG0).trans (hQe _).symm)
    rw [e, Category.id_comp]
    have h := (hQG.comp_right E₁).trans
      ((Category.assoc E₀ G E₁).symm ▸ hG1.comp_left E₀)
    rwa [Category.comp_id] at h)
  exact isStableCategory_of_suspension h₀ (fun g => exists_cofiber_of_hasColimitsOfShape hp h₀ g)
    ⟨hE₀.1, inferInstance, G, h₁.symm, hG1⟩

end InfinityCat

end
