/-
Existence and associativity of gluings of bordisms with p₁-structure.
-/
import Canon.Lemmas.Bordism.GluingAssoc
import Canon.Lemmas.Bordism.P1.GluingCongr

/-!
# Existence and associativity of gluings of bordisms with `p₁`-structure

## Main results

* `BordismB.P1Cobordism.exists_isGluing`: every gluing of the underlying bordisms carries a
  `p₁`-structure that makes it a gluing of bordisms with `p₁`-structure.
* `BordismB.P1Cobordism.IsGluing.assoc`: associativity.
-/

open Set Function Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace BordismB.IsGluing

variable {M N P : ClosedOrientedManifold 2} {W₁ : BordismB M N} {W₂ : BordismB N P}
  {X : BordismB M P} {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier}
  (h : IsGluing W₁ W₂ X j₁ j₂)
include h

/-- The stabilised vectors at the incoming end of a gluing are those of the first piece. -/
theorem tangentMap_stableEndMap_inCollar (s : ℝ) (y : M.carrier)
    (u : (Fin 1 → ℝ) × TangentSpace (𝓡 2) y) :
    tangentMap (𝓡∂ 3) (𝓡∂ 3) j₁ ⟨W₁.inCollar (halfLineMk 0, y), stableEndMap W₁.inCollar s y u⟩ =
      ⟨X.inCollar (halfLineMk 0, y), stableEndMap X.inCollar s y u⟩ := by
  obtain ⟨ε, hε, hc⟩ := h.exists_inCollar
  have hev : j₁ ∘ W₁.inCollar =ᶠ[𝓝 (halfLineMk 0, y)] X.inCollar := by
    have hU : {p : EuclideanHalfSpace 1 × M.carrier | halfLineCoord p.1 < ε} ∈
        𝓝 (halfLineMk 0, y) :=
      (isOpen_lt (continuous_halfLineCoord.comp continuous_fst) continuous_const).mem_nhds
        (by simpa using hε)
    filter_upwards [hU] with p hp using hc p hp
  refine Bundle.TotalSpace.ext (h.inCollar_zero y) (heq_of_eq ?_)
  have hcomp := mfderiv_comp (halfLineMk 0, y) (h.contMDiff_left.mdifferentiable (by simp) _)
    (W₁.isLocalDiffeomorph_inCollar.contMDiff.mdifferentiable (by simp) (halfLineMk 0, y))
  rw [hev.mfderiv_eq] at hcomp
  exact (DFunLike.congr_fun hcomp _).symm

/-- The stabilised vectors at the outgoing end of a gluing are those of the second piece. -/
theorem tangentMap_stableEndMap_outCollar (s : ℝ) (y : P.carrier)
    (u : (Fin 1 → ℝ) × TangentSpace (𝓡 2) y) :
    tangentMap (𝓡∂ 3) (𝓡∂ 3) j₂
        ⟨W₂.outCollar (halfLineMk 0, y), stableEndMap W₂.outCollar s y u⟩ =
      ⟨X.outCollar (halfLineMk 0, y), stableEndMap X.outCollar s y u⟩ := by
  obtain ⟨ε, hε, hc⟩ := h.exists_outCollar
  have hev : j₂ ∘ W₂.outCollar =ᶠ[𝓝 (halfLineMk 0, y)] X.outCollar := by
    have hU : {p : EuclideanHalfSpace 1 × P.carrier | halfLineCoord p.1 < ε} ∈
        𝓝 (halfLineMk 0, y) :=
      (isOpen_lt (continuous_halfLineCoord.comp continuous_fst) continuous_const).mem_nhds
        (by simpa using hε)
    filter_upwards [hU] with p hp using hc p hp
  refine Bundle.TotalSpace.ext (h.outCollar_zero y) (heq_of_eq ?_)
  have hcomp := mfderiv_comp (halfLineMk 0, y) (h.contMDiff_right.mdifferentiable (by simp) _)
    (W₂.isLocalDiffeomorph_outCollar.contMDiff.mdifferentiable (by simp) (halfLineMk 0, y))
  rw [hev.mfderiv_eq] at hcomp
  exact (DFunLike.congr_fun hcomp _).symm

end BordismB.IsGluing

namespace BordismB.P1Cobordism

variable {M N P Q : P1Surface}

/-- The `p₁`-structures of composable bordisms agree along the middle surface. -/
theorem agree_seam (W₁ : P1Cobordism M N) (W₂ : P1Cobordism N P) (y : N.manifold.carrier)
    (u : (Fin 1 → ℝ) × TangentSpace (𝓡 2) y) :
    W₁.p1Structure.toFun (W₁.bordism.outCollar (halfLineMk 0, y))
        (0, stableEndMap W₁.bordism.outCollar (-1) y u) =
      W₂.p1Structure.toFun (W₂.bordism.inCollar (halfLineMk 0, y))
        (0, stableEndMap W₂.bordism.inCollar 1 y u) :=
  (W₁.restrict_outCollar y u).trans (W₂.restrict_inCollar y u).symm

/-- **Bordisms with `p₁`-structure can be glued**: a gluing `X` of the underlying bordisms carries
exactly one `p₁`-structure that restricts to those of `W₁` and `W₂`, and it restricts to the structures
of the two ends. -/
theorem exists_isGluing (W₁ : P1Cobordism M N) (W₂ : P1Cobordism N P)
    {X : BordismB M.manifold P.manifold} {j₁ : W₁.bordism.carrier → X.carrier}
    {j₂ : W₂.bordism.carrier → X.carrier} (h : BordismB.IsGluing W₁.bordism W₂.bordism X j₁ j₂) :
    ∃ (β : P1Lift X.orientation 0) (hin : _) (hout : _),
      W₁.IsGluing W₂ ⟨X, β, hin, hout⟩ j₁ j₂ := by
  obtain ⟨β, ⟨h₁, h₂⟩, -⟩ := h.existsUnique_restrict _ _ (agree_seam W₁ W₂)
  refine ⟨β, fun y u => ?_, fun y u => ?_,
    isGluing_iff.2 ⟨h, β, P1Lift.homotopic_equivalence.refl β, h₁, h₂⟩⟩
  · rw [← W₁.restrict_inCollar y u, ← h₁]
    exact congrArg (fun v : TangentBundle (𝓡∂ 3) X.carrier => β.toFun v.proj (0, v.2))
      (h.tangentMap_stableEndMap_inCollar 1 y u).symm
  · rw [← W₂.restrict_outCollar y u, ← h₂]
    exact congrArg (fun v : TangentBundle (𝓡∂ 3) X.carrier => β.toFun v.proj (0, v.2))
      (h.tangentMap_stableEndMap_outCollar (-1) y u).symm

variable {W₁ : P1Cobordism M N} {W₂ : P1Cobordism N P} {W₃ : P1Cobordism P Q}
  {X₁₂ : P1Cobordism M P} {X₂₃ : P1Cobordism N Q} {Z : P1Cobordism M Q}
  {i₁ : W₁.bordism.carrier → X₁₂.bordism.carrier} {i₂ : W₂.bordism.carrier → X₁₂.bordism.carrier}
  {l₂ : W₂.bordism.carrier → X₂₃.bordism.carrier} {l₃ : W₃.bordism.carrier → X₂₃.bordism.carrier}
  {k₁₂ : X₁₂.bordism.carrier → Z.bordism.carrier} {k₃ : W₃.bordism.carrier → Z.bordism.carrier}

/-- **Associativity of gluing of bordisms with `p₁`-structure.** -/
theorem IsGluing.assoc (h₁₂ : W₁.IsGluing W₂ X₁₂ i₁ i₂) (h₂₃ : W₂.IsGluing W₃ X₂₃ l₂ l₃)
    (h : X₁₂.IsGluing W₃ Z k₁₂ k₃) :
    W₁.IsGluing X₂₃ Z (k₁₂ ∘ i₁) (h₂₃.1.desc (k₁₂ ∘ i₂) k₃) := by
  obtain ⟨h₁₂, φ₁₂, hφ₁₂, h₁₂l, h₁₂r⟩ := isGluing_iff.1 h₁₂
  obtain ⟨h₂₃, φ₂₃, hφ₂₃, h₂₃l, h₂₃r⟩ := isGluing_iff.1 h₂₃
  obtain ⟨h, φ, hφ, hl, hr⟩ := isGluing_iff.1 h
  have hE {W : BordismB M.manifold Q.manifold} :
    Equivalence (P1Lift.Homotopic (o := W.orientation) (k := 0)) :=
    P1Lift.homotopic_equivalence
  obtain ⟨φ', hφ', hl', hr'⟩ := h.exists_homotopic (α₁ := φ₁₂) (α₂ := W₃.p1Structure)
    (by rw [hl]; exact hφ₁₂) (by rw [hr]; exact P1Lift.homotopic_equivalence.refl _)
  have hA := h₁₂.assoc h₂₃ h
  have hA₁ : hA.restrictLeft φ' = W₁.p1Structure := by
    rw [← h₁₂l, ← hl']
    exact (P1Lift.comap_comap φ' _ _ _ _ _ _ _).symm
  have hA₂ : hA.restrictRight φ' = φ₂₃ := by
    refine h₂₃.ext_restrict ?_ ?_
    · rw [h₂₃l, ← h₁₂r, ← hl']
      exact P1Lift.comap_comap_congr φ' (funext (h₁₂.assocMap_left h₂₃ h)) _ _ _ _ _ _ _ _ _ _ _
    · have hc : h₂₃.desc (k₁₂ ∘ i₂) k₃ ∘ l₃ = k₃ := funext (h₁₂.assocMap_right h₂₃ h)
      rw [h₂₃r, ← hr']
      exact (P1Lift.comap_comap φ' _ _ (hc.symm ▸ h.preserves_right) _ _ _ _).trans
        (P1Lift.comap_congr φ' hc _ _ _ _ _)
  obtain ⟨φ'', hφ'', hl'', hr''⟩ := hA.exists_homotopic (β := φ') (α₁ := W₁.p1Structure)
    (α₂ := X₂₃.p1Structure) (by rw [hA₁]; exact P1Lift.homotopic_equivalence.refl _)
    (by rw [hA₂]; exact P1Lift.homotopic_equivalence.symm hφ₂₃)
  exact isGluing_iff.2 ⟨hA, φ'', hE.trans hφ (hE.trans hφ' hφ''), hl'', hr''⟩

end BordismB.P1Cobordism
