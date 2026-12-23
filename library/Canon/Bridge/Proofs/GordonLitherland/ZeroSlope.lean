/-
The signature formula for a spanning surface of zero slope.
-/
import Canon.Bridge.Proofs.GordonLitherland.Homology
import Canon.Bridge.Proofs.GordonLitherland.HomologyForm
import Canon.Lemmas.GordonLitherland.KeyTheorem
import Canon.Lemmas.GordonLitherland.Loops.Spanning
import Canon.Lemmas.GordonLitherland.Position
import Canon.Lemmas.GordonLitherland.SignatureGlue
import Canon.Lemmas.Inertia.Gram

/-!
# Surfaces of zero slope

A spanning surface of zero slope and a Seifert surface cross one auxiliary surface as crossed
pairs, so their forms have one signature, which is that of the link.

## Main results

* `Knot.GordonLitherland.isSymm_and_signature_eq_of_slope_zero`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Matrix

noncomputable section

namespace Knot.GordonLitherland

variable {n : ℕ} {L : Link (𝓡 3) E3 n} {F : Set E3}

/-- A bilinear form with a symmetric matrix is symmetric. -/
theorem isSymm_of_toMatrix {V : Type*} [AddCommGroup V] [Module ℤ V] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (v : Module.Basis ι ℤ V) {G : LinearMap.BilinForm ℤ V}
    (h : (LinearMap.BilinForm.toMatrix v G).IsSymm) : G.IsSymm := by
  have hflip : G.flip = G := by
    refine (LinearMap.BilinForm.toMatrix v).injective (Matrix.ext fun i j => ?_)
    simpa [LinearMap.BilinForm.toMatrix_apply] using h.apply i j
  refine ⟨fun x y => ?_⟩
  conv_lhs => rw [← hflip]
  rfl

/-- For a surface of zero slope the matrix of a spanning family is symmetric and has the signature
of the link. -/
theorem isSymm_and_signature_eq_of_slope_zero (hn : 0 < n) (hF : L.IsSpanningSurface F)
    {m : Fin n → Fin n → ℤ} (hm : ∀ i j, IsTransferLinkingNumber F (L i) (L j) (m i j))
    (h0 : ∀ j, ∑ i, m i j = 0) {ι : Type} [Fintype ι] [DecidableEq ι] {a : ι → ℝ → E3}
    (ha : IsLinkingSpanning F a) {G : Matrix ι ι ℤ} (hG : IsTransferMatrix F a G) :
    G.IsSymm ∧ ∀ σ, IsSignature L σ → (G.map (Int.cast : ℤ → ℝ)).signature = σ := by
  obtain ⟨S, F', ν, r', A, ⟨k, c, hc⟩, ⟨k', c', hc'⟩, hF', x₁, a', b', ha', hrep, hA⟩ :=
    exists_crossedPairs_seifertSurface hn hF hm h0
  -- a spanning family of the auxiliary surface and its matrix
  have hint := hc.isSurfaceAt_right
  have hedge : ∀ p ∈ L.carrier, IsSurfaceWithEdgeAt S L.carrier p := fun p hp => by
    obtain ⟨φ, hφ, hps, hS, -, hL⟩ := hc.swap.exists_chart_edge p hp
    exact ⟨φ, hφ, hps, hS, hL⟩
  obtain ⟨s, b, hb⟩ := exists_isLinkingSpanning L.isClosed_carrier hc.isCompact_right hint hedge
  choose G₂ hG₂ using fun i j => exists_isTransferLinkingNumber hc.isCompact_right hint hedge
    (hb.1 i).contDiff (hb.1 i).periodic (hb.1 i).mem (hb.1 j).contDiff (hb.1 j).periodic
    (hb.1 j).mem
  -- the given surface
  obtain ⟨hsym, -, hsig⟩ := hc.isSymm_and_signature_eq ha hb hG (G₂ := Matrix.of G₂) hG₂
  refine ⟨hsym, fun σ hσ => ?_⟩
  -- the Seifert surface
  choose g' hg' hb' using hrep
  obtain ⟨-, -, hsig'⟩ := hc'.isSymm_and_signature_eq
    ((isSpanningSurface_of_isOrientedSurface hn hF').isLinkingSpanning_of_basis
      (hF'.1.elim fun _ hg => isConnected_iff_connectedSpace.2 hg.connectedSpace) ha' hg' hb') hb
    (isTransferMatrix_add_transpose hF' (fun i => ⟨ha' i,
      fun t => by simp [Circle.exp_add, Circle.exp_two_pi], fun t => (a' i _).2⟩) hA)
    (G₂ := Matrix.of G₂) hG₂
  have hAσ := hσ.2 r' A ⟨F', ν, hF', x₁, a', b', ha', fun i => ⟨g' i, hg' i, hb' i⟩, hA⟩
  rwa [IsSignature.seifertMatrixSignature, hsig', ← hsig] at hAσ

end Knot.GordonLitherland
