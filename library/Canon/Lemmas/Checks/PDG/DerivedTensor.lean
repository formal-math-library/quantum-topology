/-
The derived tensor product of p-DG modules on resolutions.
-/
import Canon.Lemmas.Checks.PDG.InductionAdjoint

/-!
# The derived tensor product on resolutions

For a morphism `φ : B → A` of p-DG algebras over a field, a functor `F : D(B) → D(A)` is the
induction along `φ` exactly when it resolves a module, applies `A ⊗_B -` and passes to the derived
category (`Checks.PDGDerivedTensor.isInduction_iff_resolution`).  Every functorial resolution by
cofibrant modules may be taken
(`Checks.PDGDerivedTensor.isInduction_iff_cofibrant_resolution`).
-/

noncomputable section

open CategoryTheory

namespace Checks.PDGDerivedTensor

section General

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {E : Type u₃} [Category.{v₃} E] {W : MorphismProperty C}

/-- A retract of a left orthogonal object is left orthogonal. -/
theorem leftOrthogonal_of_retract {P R : C} (hR : W.LeftOrthogonal R) {s : P ⟶ R} {q : R ⟶ P}
    (h : s ≫ q = 𝟙 P) : W.LeftOrthogonal P := fun X Y f hf => by
  refine ⟨fun a b hab => ?_, fun b => ?_⟩
  · have h₁ : q ≫ a = q ≫ b := (hR f hf).1 (by simpa using congrArg (q ≫ ·) hab)
    simpa [reassoc_of% h] using congrArg (s ≫ ·) h₁
  · obtain ⟨c, hc⟩ := (hR f hf).2 (q ≫ b)
    exact ⟨s ≫ c, by simpa [reassoc_of% h] using congrArg (s ≫ ·) hc⟩

/-- A functor on the localisation is a left derived functor of `G` exactly when it is `G` on a
functorial resolution by left orthogonal objects. -/
theorem exists_isLeftDerivedFunctor_iff (L : C ⥤ D) [L.IsLocalization W] (G : C ⥤ E)
    {R : C ⥤ C} (ε : R ⟶ 𝟭 C) (hε : ∀ X, W (ε.app X)) (hR : ∀ X, W.LeftOrthogonal (R.obj X))
    (F : D ⥤ E) :
    (∃ θ : L ⋙ F ⟶ G, F.IsLeftDerivedFunctor θ W) ↔ Nonempty (L ⋙ F ≅ R ⋙ G) := by
  have hLε : ∀ X, IsIso (L.map (ε.app X)) := fun X => Localization.inverts L W _ (hε X)
  constructor
  · rintro ⟨θ, hθ⟩
    obtain ⟨F', θ', hθ', hY⟩ :=
      MorphismProperty.exists_isLeftDerivedFunctor_of_leftOrthogonal L G ε hε hR
    have : ∀ X, IsIso (θ'.app (R.obj X)) := fun X => hY _ (hR X)
    exact ⟨Functor.isoWhiskerLeft L (F'.leftDerivedUnique F θ θ' W) ≪≫ (NatIso.ofComponents
      (fun X => (asIso (F'.map (L.map (ε.app X)))).symm ≪≫ asIso (θ'.app (R.obj X)))
      fun {X Y} f => by
        have h₁ := θ'.naturality (R.map f)
        have h₂ := congrArg (fun g => F'.map (L.map g)) (ε.naturality f)
        simp only [Functor.map_comp, Functor.id_map] at h₂
        simp only [Functor.comp_map, Iso.trans_hom, Iso.symm_hom, asIso_inv, asIso_hom,
          Category.assoc, IsIso.eq_inv_comp, ← reassoc_of% h₂, IsIso.hom_inv_id_assoc]
        exact h₁)⟩
  · rintro ⟨e⟩
    exact ⟨_, Functor.isLeftDerivedFunctor_of_resolution L W ε hε (fun X => by
      have := MorphismProperty.isIso_of_leftOrthogonal L (hR (R.obj X)) (hR X) (ε.app (R.obj X))
      infer_instance) F e⟩

end General

open PDG

universe u

variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] {δ : ℤ} {A B : Alg k p δ}

/-- Morphisms from `P` lift along surjective quasi-isomorphisms. -/
def IsCofibrant (P : Mod B) : Prop :=
  ∀ ⦃M N : Mod B⦄ (q : M ⟶ N), Function.Surjective q.toLinearMap → IsQuasiIso q →
    ∀ f : P ⟶ N, ∃ g : P ⟶ M, g ≫ q = f

/-- Cofibrant modules are left orthogonal to the quasi-isomorphisms. -/
theorem IsCofibrant.leftOrthogonal {P : Mod B} (hP : IsCofibrant P) :
    (quasiIso B).LeftOrthogonal ((toHomotopy B).obj P) := by
  obtain ⟨R, q, hq, hq', hR⟩ := PDGResolution.exists_resolution P
  obtain ⟨s, hs⟩ := hP q hq hq' (𝟙 P)
  exact leftOrthogonal_of_retract hR (((toHomotopy B).map_comp s q).symm.trans
    ((congrArg _ hs).trans ((toHomotopy B).map_id P)))

variable (φ : AlgHom B A) {R : HomotopyCategory B ⥤ HomotopyCategory B}
  (ε : R ⟶ 𝟭 (HomotopyCategory B)) (hε : ∀ X, quasiIso B (ε.app X))

include hε

/-- **The induction is the tensor product with a resolution.** -/
theorem isInduction_iff_resolution (hR : ∀ X, (quasiIso B).LeftOrthogonal (R.obj X))
    (F : DerivedCategory B ⥤ DerivedCategory A) : IsInduction φ F ↔
      Nonempty ((quasiIso B).Q ⋙ F ≅ R ⋙ inductionTensorHomotopy φ ⋙ (quasiIso A).Q) :=
  exists_isLeftDerivedFunctor_iff (quasiIso B).Q _ ε hε hR F

/-- The induction is the tensor product with a cofibrant resolution. -/
theorem isInduction_iff_cofibrant_resolution (hR : ∀ X, IsCofibrant (R.obj X).as)
    (F : DerivedCategory B ⥤ DerivedCategory A) : IsInduction φ F ↔
      Nonempty ((quasiIso B).Q ⋙ F ≅ R ⋙ inductionTensorHomotopy φ ⋙ (quasiIso A).Q) :=
  isInduction_iff_resolution φ ε hε (fun X => (hR X).leftOrthogonal) F

end Checks.PDGDerivedTensor
