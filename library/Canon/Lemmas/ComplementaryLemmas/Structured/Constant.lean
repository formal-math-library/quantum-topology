import Canon.Geometry.Manifold.Bordism.Structured
import Canon.Lemmas.ComplementaryLemmas.Structured.ConstantFunctor

/-!
# Constant structures

An identification of structures of the constant pseudofunctor with value `C` is an isomorphism in
`C`, and two composites of identifications can only agree when the composites in `C` do.
-/

open CategoryTheory Opposite SmoothManifoldCat SmoothManifoldCat.CoorientedHalation Set

universe v u

noncomputable section

namespace ComplementaryLemmas.Structured

variable {d : ℕ} {C : Type u} [Category.{v} C] {X₀ X₁ X₂ X₃ : SmoothManifoldCat}
  {h₀ : X₀.CoorientedHalation d} {h₁ : X₁.CoorientedHalation d} {h₂ : X₂.CoorientedHalation d}
  {h₃ : X₃.CoorientedHalation d}
  {ρ : h₀.FStructure (constant d C)} {σ : h₁.FStructure (constant d C)}
  {σ' : h₂.FStructure (constant d C)} {τ : h₃.FStructure (constant d C)}

/-- The object of `C` that a constant structure is. -/
def value (ρ : h₀.FStructure (constant d C)) : C := ρ.s

/-- The isomorphism in `C` that an identification of constant structures is. -/
def valueIso {φ : X₀.M → X₁.M} {g : h₀.Germ h₁.Y (h₁.emb.toFun ∘ φ)} (r : ρ.Restriction σ g) :
    value ρ ≅ value σ :=
  r.iso

theorem pull_eq {φ : X₀.M → X₁.M} {g : h₀.Germ h₁.Y (h₁.emb.toFun ∘ φ)} (r : ρ.Restriction σ g)
    {U' : ManifoldWithInclusions.{0} d} (k : U' ⟶ r.U) : r.pull k = valueIso r := by
  have h₁ := constant_mapComp_app (C := C) r.i.op.toLoc k.op.toLoc (value ρ)
  have h₂ := constant_mapComp_app (C := C) r.j.op.toLoc k.op.toLoc (value σ)
  have h (a : value ρ ≅ value ρ) (b : value σ ≅ value σ) (ha : a = Iso.refl _)
      (hb : b = Iso.refl _) : a ≪≫ valueIso r ≪≫ b.symm = valueIso r := by
    rw [ha, hb, Iso.refl_symm, Iso.trans_refl, Iso.refl_trans]
  exact h _ _ h₁ h₂

theorem trans_eqToIso_trans {a b : C} {c : C} (p : a ≅ b) (q : b ≅ c) (h : b = b) :
    p ≪≫ eqToIso h ≪≫ q = p ≪≫ q := by
  rw [eqToIso_refl, Iso.refl_trans]

/-- A composite of identifications of constant structures is the composite in `C`. -/
theorem compOver_eq {φ : X₀.M → X₁.M} {ψ : X₁.M → X₃.M} {g : h₀.Germ h₁.Y (h₁.emb.toFun ∘ φ)}
    {g' : h₁.Germ h₃.Y (h₃.emb.toFun ∘ ψ)} (s : ρ.Restriction σ g) (r : σ.Restriction τ g')
    {U' : ManifoldWithInclusions.{0} d} (k₁ : U' ⟶ s.U) (k₂ : U' ⟶ r.U) (e : k₁ ≫ s.j = k₂ ≫ r.i) :
    s.compOver r k₁ k₂ e = valueIso s ≪≫ valueIso r :=
  (trans_eqToIso_trans (C := C) (s.pull k₁) (r.pull k₂) _).trans
    (congrArg₂ (fun (a : value ρ ≅ value σ) (b : value σ ≅ value τ) => a ≪≫ b) (pull_eq s k₁)
      (pull_eq r k₂))

theorem eq_of_trans_eqToIso {a b : C} {p q : a ≅ b} (h₁ : b = b) (h₂ : a = a)
    (h : p ≪≫ eqToIso h₁ = eqToIso h₂ ≪≫ q) : p = q := by
  rwa [eqToIso_refl, eqToIso_refl, Iso.trans_refl, Iso.refl_trans] at h

theorem trans_eqToIso_of_eq {a b : C} {p q : a ≅ b} (h₁ : b = b) (h₂ : a = a) (h : p = q) :
    p ≪≫ eqToIso h₁ = eqToIso h₂ ≪≫ q := by
  rw [eqToIso_refl, eqToIso_refl, Iso.trans_refl, Iso.refl_trans, h]

/-- Composites of identifications of constant structures that agree are equal in `C`. -/
theorem valueIso_eq_of_agreeOn {φ₁ : X₀.M → X₁.M} {φ₂ : X₀.M → X₂.M} {ψ₁ : X₁.M → X₃.M}
    {ψ₂ : X₂.M → X₃.M} {g₁ : h₀.Germ h₁.Y (h₁.emb.toFun ∘ φ₁)}
    {g₂ : h₀.Germ h₂.Y (h₂.emb.toFun ∘ φ₂)} {χ₁ : h₁.Germ h₃.Y (h₃.emb.toFun ∘ ψ₁)}
    {χ₂ : h₂.Germ h₃.Y (h₃.emb.toFun ∘ ψ₂)} {s₁ : ρ.Restriction σ g₁} {r₁ : σ.Restriction τ χ₁}
    {s₂ : ρ.Restriction σ' g₂} {r₂ : σ'.Restriction τ χ₂}
    (h : FStructure.Restriction.AgreeOn s₁ r₁ s₂ r₂) :
    valueIso s₁ ≪≫ valueIso r₁ = valueIso s₂ ≪≫ valueIso r₂ := by
  obtain ⟨U', k₁, k₂, k₃, k₄, e₁, e₂, eρ, eτ, -, h⟩ := h
  exact (compOver_eq s₁ r₁ k₁ k₂ e₁).symm.trans
    ((eq_of_trans_eqToIso (C := C) _ _ h).trans (compOver_eq s₂ r₂ k₃ k₄ e₂))

/-- A composite of identifications of constant structures is the composite in `C`. -/
theorem valueIso_eq_of_factors {φ : X₀.M → X₁.M} {ψ : X₁.M → X₃.M} {θ : X₀.M → X₃.M}
    {g : h₀.Germ h₁.Y (h₁.emb.toFun ∘ φ)} {g' : h₁.Germ h₃.Y (h₃.emb.toFun ∘ ψ)}
    {g'' : h₀.Germ h₃.Y (h₃.emb.toFun ∘ θ)} {s : ρ.Restriction σ g} {r : σ.Restriction τ g'}
    {t : ρ.Restriction τ g''} (h : s.Factors r t) :
    valueIso s ≪≫ valueIso r = valueIso t := by
  obtain ⟨U', k₁, k₂, k₃, e, eρ, eτ, -, h⟩ := h
  exact (compOver_eq s r k₁ k₂ e).symm.trans
    ((eq_of_trans_eqToIso (C := C) _ _ h).trans (pull_eq t k₃))

/-- Composites of identifications of constant structures agree when their embeddings do near `X₀`
and their isomorphisms do in `C`. -/
theorem agreeOn_of_eq {φ₁ : X₀.M → X₁.M} {φ₂ : X₀.M → X₂.M} {ψ₁ : X₁.M → X₃.M}
    {ψ₂ : X₂.M → X₃.M} {g₁ : h₀.Germ h₁.Y (h₁.emb.toFun ∘ φ₁)}
    {g₂ : h₀.Germ h₂.Y (h₂.emb.toFun ∘ φ₂)} {χ₁ : h₁.Germ h₃.Y (h₃.emb.toFun ∘ ψ₁)}
    {χ₂ : h₂.Germ h₃.Y (h₃.emb.toFun ∘ ψ₂)} {s₁ : ρ.Restriction σ g₁} {r₁ : σ.Restriction τ χ₁}
    {s₂ : ρ.Restriction σ' g₂} {r₂ : σ'.Restriction τ χ₂} {U' : ManifoldWithInclusions.{0} d}
    (k₁ : U' ⟶ s₁.U) (k₂ : U' ⟶ r₁.U) (k₃ : U' ⟶ s₂.U) (k₄ : U' ⟶ r₂.U)
    (e₁ : k₁ ≫ s₁.j = k₂ ≫ r₁.i) (e₂ : k₃ ≫ s₂.j = k₄ ≫ r₂.i) (eρ : k₁ ≫ s₁.i = k₃ ≫ s₂.i)
    (eτ : k₂ ≫ r₁.j = k₄ ≫ r₂.j)
    (hU : range ρ.toFun ⊆ range (ManifoldWithInclusions.Hom.toFun (k₁ ≫ s₁.i)))
    (h : valueIso s₁ ≪≫ valueIso r₁ = valueIso s₂ ≪≫ valueIso r₂) :
    FStructure.Restriction.AgreeOn s₁ r₁ s₂ r₂ := by
  exact ⟨U', k₁, k₂, k₃, k₄, e₁, e₂, eρ, eτ, hU, trans_eqToIso_of_eq (C := C) _ _
    ((compOver_eq s₁ r₁ k₁ k₂ e₁).trans (h.trans (compOver_eq s₂ r₂ k₃ k₄ e₂).symm))⟩

/-- An identification of constant structures is a composite when its embeddings are near `X₀` and
its isomorphism is in `C`. -/
theorem factors_of_eq {φ : X₀.M → X₁.M} {ψ : X₁.M → X₃.M} {θ : X₀.M → X₃.M}
    {g : h₀.Germ h₁.Y (h₁.emb.toFun ∘ φ)} {g' : h₁.Germ h₃.Y (h₃.emb.toFun ∘ ψ)}
    {g'' : h₀.Germ h₃.Y (h₃.emb.toFun ∘ θ)} {s : ρ.Restriction σ g} {r : σ.Restriction τ g'}
    {t : ρ.Restriction τ g''} {U' : ManifoldWithInclusions.{0} d} (k₁ : U' ⟶ s.U) (k₂ : U' ⟶ r.U)
    (k₃ : U' ⟶ t.U) (e : k₁ ≫ s.j = k₂ ≫ r.i) (eρ : k₁ ≫ s.i = k₃ ≫ t.i)
    (eτ : k₂ ≫ r.j = k₃ ≫ t.j)
    (hU : range ρ.toFun ⊆ range (ManifoldWithInclusions.Hom.toFun (k₁ ≫ s.i)))
    (h : valueIso s ≪≫ valueIso r = valueIso t) : s.Factors r t := by
  exact ⟨U', k₁, k₂, k₃, e, eρ, eτ, hU, trans_eqToIso_of_eq (C := C) _ _
    ((compOver_eq s r k₁ k₂ e).trans (h.trans (pull_eq t k₃).symm))⟩

end ComplementaryLemmas.Structured
