/-
2-cells over cylinders are invertible.
-/
import Canon.Lemmas.BordismPresentation.Signature.Proofs.Reach
import Canon.Lemmas.BordismPresentation.Signature.ShiftedGluing
import Canon.Lemmas.BordismPresentation.Signature.ShiftRealise

/-!
# 2-cells over cylinders are invertible

A 2-cell over the class of a cylinder differs from the identity by a shift.  Every component of
the cylinder contains both copies of a point of the surface, so composed with the opposite shift
of the identity it differs from the identity by zero, and is invertible.

## Main results

* `BordismPresentation.Signature.exists_source_target_mem`: components of a cylinder class.
* `BordismPresentation.Signature.invertibleOverCylinders`: the invertibility.
-/

open scoped Manifold ContDiff
open Set Function TopologicalSpace CategoryTheory Bicategory BordismB BordismB.CSig

noncomputable section

namespace BordismPresentation.Signature

variable {A B : Obj} {f g : CSig.Hom A B}

/-- Over the class of a cylinder every component of the bordism contains the two copies of a
point of the surface. -/
theorem exists_source_target_mem (X : TwoBordism f.bordism f.bordism)
    (h : TwoBordism.Class.mk X = TwoBordism.Class.id f.bordism) (p : X.carrier) :
    ∃ q, X.sourceCollar (Manifold.halfLineMk 0, q) ∈ connectedComponent p ∧
      X.targetCollar (Manifold.halfLineMk 0, q) ∈ connectedComponent p := by
  obtain ⟨ψ, -, r, hr, hS, hT, -, -⟩ := TwoBordism.Class.mk_eq_mk_iff.1 h.symm
  obtain ⟨⟨u, q⟩, rfl⟩ := ψ.surjective p
  have h0 : (Manifold.halfLineMk 0).1 0 = (0 : ℝ) := (halfLine_coord_eq_zero_iff _).2 rfl
  have hseg : ∀ v : Icc (0 : ℝ) 1, ψ (v, q) ∈ connectedComponent (ψ (u, q)) := fun v =>
    mem_connectedComponent_map
      (f := fun v : Icc (0 : ℝ) 1 => ψ ((v, q) : _ × f.bordism.carrier))
      (ψ.continuous.comp (continuous_id.prodMk continuous_const)) (b := u)
      (PreconnectedSpace.connectedComponent_eq_univ u ▸ mem_univ _)
  exact ⟨q, hS (_, q) (h0.trans_lt hr) ▸ hseg _, hT (_, q) (h0.trans_lt hr) ▸ hseg _⟩

/-- A shift is carried to representatives of the same two classes. -/
theorem ShiftsBy.exists_of_mk_eq {x x' y y' : TwoHom f g}
    {ψ : x.bordism.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (1 + 1)), (𝓡∂ 1).prod (𝓡∂ (1 + 1))⟯
      y.bordism.carrier}
    {φ : x.bordism.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (1 + 1)), (𝓡∂ 1).prod (𝓡∂ (1 + 1))⟯
      x'.bordism.carrier}
    {s : ConnectedComponents x.bordism.carrier →₀ ℤ} (h : ShiftsBy ψ s) (hφ : ShiftsBy φ 0)
    (hy : TwoClass.mk y = TwoClass.mk y') :
    ∃ χ, ShiftsBy (x := x') (y := y') χ (pushComponents φ.continuous s) := by
  obtain ⟨ψ', h'⟩ := (isRelated_of_mk_eq_mk hy).exists_shiftsBy
  exact ⟨_, ((hφ.symm.trans h).trans h').congr fun U hU => by
    simp [pushComponents]; rfl⟩

variable (B' : Bordism.ComponentwiseSignatureBordismBicategory)

/-- **2-cells over cylinders are invertible.** -/
theorem invertibleOverCylinders (hdet : ∀ A B : Obj, WeightsDetermine A B)
    (hloc : ∀ A B : Obj, GluingLocality A B) : InvertibleOverCylinders B' := by
  -- every such cell has a right inverse over the same class
  have key : ∀ {a b : B'.toSymMonBicat.carrier} {f : a ⟶ b} (γ : f ⟶ f),
      (B'.hom₂ γ).bordismClass = TwoBordism.Class.id (B'.hom f).bordism →
      ∃ δ : f ⟶ f, (B'.hom₂ δ).bordismClass = TwoBordism.Class.id (B'.hom f).bordism ∧
        γ ≫ δ = 𝟙 f := by
    intro a b f γ hγ
    obtain ⟨x, hx⟩ := Quot.exists_rep (B'.hom₂ γ)
    obtain ⟨e, he⟩ := Quot.exists_rep (B'.hom₂ (𝟙 f))
    have hx₀ : TwoBordism.Class.mk x.bordism = TwoBordism.Class.id (B'.hom f).bordism := by
      rw [← hγ, ← hx]; rfl
    have he₀ : TwoBordism.Class.mk e.bordism = TwoBordism.Class.id (B'.hom f).bordism := by
      rw [← B'.cells.hom₂_id f, ← he]; rfl
    obtain ⟨ψ, hψ⟩ := TwoBordism.Class.mk_eq_mk_iff.1 (he₀.trans hx₀.symm)
    obtain ⟨s, hs⟩ := exists_shiftsBy e x ψ hψ
    obtain ⟨d, χ, hd⟩ := exists_shiftsBy_of e (-s)
    have hd₀ : TwoBordism.Class.mk d.bordism = TwoBordism.Class.id (B'.hom f).bordism :=
      (TwoBordism.Class.mk_eq_mk_iff.2 ⟨χ, hd.1⟩).symm.trans he₀
    obtain ⟨δ, hδ⟩ : ∃ δ : f ⟶ f, B'.hom₂ δ = TwoClass.mk d :=
      ⟨_, Equiv.apply_symm_apply _ _⟩
    refine ⟨δ, by rw [hδ]; exact hd₀, ?_⟩
    rw [← Category.id_comp (𝟙 f)]
    refine B'.hom₂.injective ?_
    obtain ⟨e₁, e₂, z, he₁, he₂, hz, hg⟩ := B'.bicategoryCells.isVComp (𝟙 f) (𝟙 f)
    obtain ⟨x', d', z', hx', hd', hz', hg'⟩ := B'.bicategoryCells.isVComp γ δ
    obtain ⟨j₁, j₂, i₁, i₂, hG⟩ := exists_isGluedBy hg
    obtain ⟨j₁', j₂', i₁', i₂', hG'⟩ := exists_isGluedBy hg'
    obtain ⟨φ₁, h₁⟩ := (isRelated_of_mk_eq_mk (he.trans he₁.symm)).exists_shiftsBy
    obtain ⟨φ₂, h₂⟩ := (isRelated_of_mk_eq_mk (he.trans he₂.symm)).exists_shiftsBy
    obtain ⟨χ₁, hχ₁⟩ := hs.exists_of_mk_eq h₁ (hx.trans hx'.symm)
    obtain ⟨χ₂, hχ₂⟩ := hd.exists_of_mk_eq h₂ (hδ.symm.trans hd'.symm)
    obtain ⟨Ψ, hΨ⟩ := hG.exists_shiftsBy (hloc _ _) hG' hχ₁ hχ₂
    rw [← hz, ← hz']
    refine ((hΨ.isRelated fun U hU => ?_).mk_eq_mk (hdet _ _)).symm
    have hT := isClopen_trace z hU
    have hc := hG.continuous_maps
    rw [componentSum_add, componentSum_pushComponents hc.1 hT,
      componentSum_pushComponents hc.2 hT,
      componentSum_pushComponents φ₁.continuous (hT.preimage hc.1),
      componentSum_pushComponents φ₂.continuous (hT.preimage hc.2), componentSum_neg]
    suffices hset : φ₁ ⁻¹' (j₁ ⁻¹' boundingTrace z U) = φ₂ ⁻¹' (j₂ ⁻¹' boundingTrace z U) by
      rw [hset, add_neg_cancel]
    obtain ⟨-, -, hV, -⟩ := id hG
    obtain ⟨-, r₁, hr₁, -, ht₁, -⟩ := h₁.1
    obtain ⟨-, r₂, hr₂, hs₂, -⟩ := h₂.1
    have h0 : (Manifold.halfLineMk 0).1 0 = (0 : ℝ) := (halfLine_coord_eq_zero_iff _).2 rfl
    ext p
    obtain ⟨q, hqs, hqt⟩ := exists_source_target_mem e.bordism he₀ p
    have inv : ∀ {D : Set e.bordism.carrier}, IsClopen D →
        ∀ {r}, r ∈ connectedComponent p → (r ∈ D ↔ p ∈ D) := fun {D} hD {r} hr =>
      mem_iff_of_mem_connectedComponent (U := ⟨D, hD.2⟩) hD.1 hr
    rw [← inv ((hT.preimage hc.1).preimage φ₁.continuous) hqt,
      ← inv ((hT.preimage hc.2).preimage φ₂.continuous) hqs, mem_preimage, mem_preimage,
      mem_preimage, mem_preimage, ht₁ _ (h0.trans_lt hr₁),
      hs₂ (Manifold.halfLineMk 0, q) (h0.trans_lt hr₂),
      (hV.1.2.2.1.2 _ _).2 ⟨q, rfl, rfl⟩]
  intro a b f γ hγ
  obtain ⟨δ, hδ, h₁⟩ := key γ hγ
  obtain ⟨ζ, -, h₂⟩ := key δ hδ
  refine ⟨δ, h₁, ?_⟩
  rwa [show γ = ζ by rw [← Category.id_comp ζ, ← h₁, Category.assoc, h₂, Category.comp_id]]

end BordismPresentation.Signature

end
