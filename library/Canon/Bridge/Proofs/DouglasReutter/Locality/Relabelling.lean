/-
Changes of the order of the vertices that keep the sums.
-/
import Canon.Bridge.Proofs.DouglasReutter.Locality.TwistSum

/-!
# Relabellings

A relabelling of linearly ordered vertices keeps the sums over closed signed complexes on them,
up to a complete choice of representatives that does not depend on the complex.  Relabellings are
closed under composition, and so form a monoid.

* `DouglasReutter.Locality.IsRelabelling`: relabellings.
* `DouglasReutter.Locality.IsRelabelling.mul`: composites.
-/

namespace DouglasReutter.Locality

open CategoryTheory Bicategory SemistrictMonoidal

universe w' w v u

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]
  [∀ a b : B, Preadditive (a ⟶ b)] {M : SemistrictMonoidal B}
  {k : Type w'} [Field k] [∀ a b : B, Linear k (a ⟶ b)] [IsAlgClosed k]
  (h : M.IsPrefusion k) {P : M.PlanarPivotal} (S : Pivotal P)
  {V : Type*} [LinearOrder V]

/-- Renaming the vertices by `π` keeps the sums over closed signed complexes, up to a complete
choice of representatives that does not depend on the complex. -/
def IsRelabelling (π : Equiv.Perm V) : Prop :=
  ∀ (ρ : Palette M) (R : Choice ρ V), R.IsComplete →
    ∃ (ρ' : Palette M) (R' : Choice ρ' V), R'.IsComplete ∧
      ∀ (F : Finset (Finset V)) (Sp : Finset V) (σ : Finset V → ℤˣ), IsClosedSigned F σ →
        ∀ (f₀ : Finset V → Label ρ k) (f₁ : Finset V → Label ρ' k),
          complexSum h S R σ (facesOf F Sp) f₀ =
            complexSum h S R' (relabelSign π σ)
              (facesOf (F.image (Finset.image π)) (Sp.image π)) f₁

/-- The identity is a relabelling. -/
theorem isRelabelling_one : IsRelabelling h S (1 : Equiv.Perm V) := fun ρ R hR =>
  ⟨ρ, R, hR, fun F Sp σ _ f₀ f₁ => by
    rw [relabelSign_one, Equiv.Perm.coe_one, Finset.image_id,
      show Finset.image (id : V → V) = id from funext fun _ => Finset.image_id, Finset.image_id]
    exact complexSum_facesOf_eq h S R F Sp f₀ f₁⟩

variable {h S}

/-- Composites of relabellings are relabellings. -/
theorem IsRelabelling.mul [Nontrivial V] {π₁ π₂ : Equiv.Perm V} (h₂ : IsRelabelling h S π₂)
    (h₁ : IsRelabelling h S π₁) : IsRelabelling h S (π₂ * π₁) := fun ρ R hR => by
  obtain ⟨ρ₁, R₁, hR₁, e₁⟩ := h₁ ρ R hR
  obtain ⟨ρ₂, R₂, hR₂, e₂⟩ := h₂ ρ₁ R₁ hR₁
  refine ⟨ρ₂, R₂, hR₂, fun F Sp σ hF f₀ f₁ => ?_⟩
  obtain ⟨x, y, hxy⟩ := exists_pair_ne V
  obtain ⟨X, ⟨hX, -⟩, -⟩ :=
    hR₁.1 {x, y} (Finset.card_pair hxy) M.tensorUnit h.isSimple_tensorUnit
  let l : Label ρ₁ k := .inl ⟨X, R₁.obj_subset _ hX⟩
  rw [e₁ F Sp σ hF f₀ fun _ => l, e₂ _ _ _ (hF.image π₁) (fun _ => l) f₁, relabelSign_mul]
  have himg : Finset.image π₂ ∘ Finset.image π₁ = Finset.image (⇑π₂ ∘ ⇑π₁) :=
    funext fun _ => Finset.image_image
  rw [Finset.image_image, Finset.image_image, himg, Equiv.Perm.coe_mul]

end DouglasReutter.Locality
