/-
The calculus of relabelling the ends of a bordism.
-/
import Canon.Bordism.Unoriented.Relabel
import Canon.Bordism.Unoriented.Gluing
import Canon.Lemmas.Bordism.Unoriented.Equiv
import Canon.Lemmas.Bordism.Unoriented.GluingUnique
import Canon.Lemmas.Manifold.LocalDiffeomorphAt

/-!
# Relabelling the ends of a bordism: calculus

Rules for `Unoriented.BordismB.relabelIn` and `Unoriented.BordismB.relabelOut`: their collars,
compatibility with equivalence of bordisms, and naturality of gluings.

## Main results

* `Unoriented.BordismB.Equiv.relabelIn`, `Unoriented.BordismB.Equiv.relabelOut`: relabelling respects
  equivalence.
* `Unoriented.BordismB.relabelOut_relabelOut_symm`, `Unoriented.BordismB.relabelOut_symm_relabelOut`:
  relabelling the outgoing end along a diffeomorphism and along its inverse does nothing.
* `Unoriented.BordismB.IsGluing.relabelIn`, `Unoriented.BordismB.IsGluing.relabelOut`,
  `Unoriented.BordismB.IsGluing.relabelOut_right_iff`: relabelling an outer end of a glued pair is
  relabelling the same end of the gluing.
* `Unoriented.BordismB.IsGluing.relabelOut_left_iff`: relabelling the middle end on the first bordism
  is the same as relabelling it on the second.
* `Unoriented.BordismB.IsGluing.equiv_relabelIn_of_unit`,
  `Unoriented.BordismB.IsGluing.equiv_relabelOut_of_unit`: gluing with a relabelled unit is
  relabelling.
-/

namespace Unoriented

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace BordismB

variable {m : ℕ} {M M' N N' P P' : ClosedManifold m}

section Collars

variable (W : BordismB M N) (f : M'.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ M.carrier)
  (g : N.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N'.carrier)

/-- The in-collar of a bordism relabelled on the incoming side. -/
theorem relabelIn_inCollar (p : EuclideanHalfSpace 1 × M'.carrier) :
    (W.relabelIn f).inCollar p = W.inCollar (p.1, f p.2) :=
  rfl

/-- The out-collar of a bordism relabelled on the outgoing side. -/
theorem relabelOut_outCollar (p : EuclideanHalfSpace 1 × N'.carrier) :
    (W.relabelOut g).outCollar p = W.outCollar (p.1, g.symm p.2) :=
  rfl

/-- Relabelling on the incoming side does not change the incoming boundary. -/
theorem relabelIn_image_inCollar :
    (W.relabelIn f).inCollar '' {p | p.1.1 0 = 0} = W.inCollar '' {p | p.1.1 0 = 0} :=
  image_comp_prodMap_id f

/-- Relabelling on the outgoing side does not change the outgoing boundary. -/
theorem relabelOut_image_outCollar :
    (W.relabelOut g).outCollar '' {p | p.1.1 0 = 0} = W.outCollar '' {p | p.1.1 0 = 0} :=
  image_comp_prodMap_id g.symm

end Collars

section Inverse

variable (W : BordismB M N)

/-- Relabelling the outgoing side along equal diffeomorphisms gives equal bordisms. -/
theorem relabelOut_congr {g g' : N.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N'.carrier} (h : g = g') :
    W.relabelOut g = W.relabelOut g' := by
  subst h
  rfl

/-- Relabelling the outgoing side along a diffeomorphism and then along its inverse does
nothing. -/
theorem relabelOut_relabelOut_symm (g : N.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N'.carrier) :
    (W.relabelOut g).relabelOut g.symm = W :=
  relabelOut_congr W g.self_trans_symm

/-- Relabelling the outgoing side along the inverse of a diffeomorphism and then along the
diffeomorphism does nothing. -/
theorem relabelOut_symm_relabelOut (W : BordismB M N') (g : N.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N'.carrier) :
    (W.relabelOut g.symm).relabelOut g = W :=
  relabelOut_congr W g.symm_trans_self

end Inverse

section Equiv

variable {W W' : BordismB M N}

/-- Relabelling the incoming side respects equivalence of bordisms. -/
theorem Equiv.relabelIn (h : W.Equiv W') (f : M'.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ M.carrier) :
    (W.relabelIn f).Equiv (W'.relabelIn f) := by
  obtain ⟨ψ, ⟨ε, hε, hin⟩, hout⟩ := h
  exact ⟨ψ, ⟨ε, hε, fun p hp => hin (p.1, f p.2) hp⟩, hout⟩

/-- Relabelling the outgoing side respects equivalence of bordisms. -/
theorem Equiv.relabelOut (h : W.Equiv W') (g : N.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N'.carrier) :
    (W.relabelOut g).Equiv (W'.relabelOut g) := by
  obtain ⟨ψ, hin, ⟨ε, hε, hout⟩⟩ := h
  exact ⟨ψ, hin, ⟨ε, hε, fun p hp => hout (p.1, g.symm p.2) hp⟩⟩

end Equiv

namespace IsGluing

section Outer

variable {W₁ : BordismB M N} {W₂ : BordismB N P}

/-- Relabelling the outgoing end of the second of two glued bordisms is relabelling the outgoing
end of the gluing: the same two maps exhibit `X` as a gluing of `W₁` with `W₂` relabelled along
`g` exactly when they exhibit `X` relabelled along the inverse of `g` as a gluing of `W₁` with
`W₂`. -/
theorem relabelOut_right_iff {X : BordismB M P'} {j₁ : W₁.carrier → X.carrier}
    {j₂ : W₂.carrier → X.carrier} (g : P.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ P'.carrier) :
    IsGluing W₁ (W₂.relabelOut g) X j₁ j₂ ↔
      IsGluing W₁ W₂ (X.relabelOut g.symm) j₁ j₂ := by
  constructor
  · intro h
    obtain ⟨ε, hε, hc⟩ := h.exists_outCollar
    refine IsGluing.mk h.continuous_left h.continuous_right h.injective_left h.injective_right
      h.range_union h.eq_iff h.isLocalDiffeomorphAt_left
      h.isLocalDiffeomorphAt_right h.isLocalDiffeomorphAt_bicollar
      h.exists_inCollar ⟨ε, hε, fun p hp => ?_⟩
    have h2 : W₂.outCollar (p.1, g.symm (g p.2)) = W₂.outCollar p := by
      rw [g.symm_apply_apply]
    exact (congrArg j₂ h2).symm.trans (hc (p.1, g p.2) hp)
  · intro h
    obtain ⟨ε, hε, hc⟩ := h.exists_outCollar
    refine IsGluing.mk h.continuous_left h.continuous_right h.injective_left h.injective_right
      h.range_union h.eq_iff h.isLocalDiffeomorphAt_left
      h.isLocalDiffeomorphAt_right h.isLocalDiffeomorphAt_bicollar
      h.exists_inCollar ⟨ε, hε, fun p hp => ?_⟩
    have h2 : X.outCollar (p.1, g (g.symm p.2)) = X.outCollar p := by
      rw [g.apply_symm_apply]
    exact (hc (p.1, g.symm p.2) hp).trans h2

variable {X : BordismB M P} {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier}

/-- If `X` is a gluing of `W₁` and `W₂`, then `X` relabelled on the incoming side is a gluing of
`W₁` relabelled on the incoming side and `W₂`, with the same maps. -/
theorem relabelIn (h : IsGluing W₁ W₂ X j₁ j₂) (f : M'.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ M.carrier) :
    IsGluing (W₁.relabelIn f) W₂ (X.relabelIn f) j₁ j₂ := by
  obtain ⟨ε, hε, hc⟩ := h.exists_inCollar
  exact IsGluing.mk h.continuous_left h.continuous_right h.injective_left h.injective_right
    h.range_union h.eq_iff h.isLocalDiffeomorphAt_left
    h.isLocalDiffeomorphAt_right h.isLocalDiffeomorphAt_bicollar
    ⟨ε, hε, fun p hp => hc (p.1, f p.2) hp⟩ h.exists_outCollar

/-- If `X` is a gluing of `W₁` and `W₂`, then `X` relabelled on the outgoing side is a gluing of
`W₁` and `W₂` relabelled on the outgoing side, with the same maps. -/
theorem relabelOut (h : IsGluing W₁ W₂ X j₁ j₂) (g : P.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ P'.carrier) :
    IsGluing W₁ (W₂.relabelOut g) (X.relabelOut g) j₁ j₂ := by
  obtain ⟨ε, hε, hc⟩ := h.exists_outCollar
  exact IsGluing.mk h.continuous_left h.continuous_right h.injective_left h.injective_right
    h.range_union h.eq_iff h.isLocalDiffeomorphAt_left
    h.isLocalDiffeomorphAt_right h.isLocalDiffeomorphAt_bicollar
    h.exists_inCollar ⟨ε, hε, fun p hp => hc (p.1, g.symm p.2) hp⟩

end Outer

end IsGluing

section Middle

variable (W₁ : BordismB M N) (W₂ : BordismB N' P) (g : N.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N'.carrier)

/-- The bicollar of a pair of bordisms whose middle end is relabelled on the second bordism is
the bicollar of the pair relabelled on the first bordism, reparametrised by the
diffeomorphism. -/
theorem bicollar_relabelIn {X : Type*} (j₁ : W₁.carrier → X) (j₂ : W₂.carrier → X) :
    bicollar W₁ (W₂.relabelIn g) j₁ j₂ =
      bicollar (W₁.relabelOut g) W₂ j₁ j₂ ∘ Prod.map id g := by
  funext p
  simp only [bicollar, comp_apply, Prod.map_fst, Prod.map_snd, id_eq, relabelIn_inCollar,
    relabelOut_outCollar, Diffeomorph.symm_apply_apply]

variable {W₁ W₂} {X : BordismB M P} {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier}

/-- Relabelling the middle end on the first bordism or on the second is the same for gluings:
the same two maps exhibit `X` as a gluing of `W₁` relabelled on the outgoing side along `g` with
`W₂` exactly when they exhibit `X` as a gluing of `W₁` with `W₂` relabelled on the incoming side
along `g`. -/
theorem IsGluing.relabelOut_left_iff :
    IsGluing (W₁.relabelOut g) W₂ X j₁ j₂ ↔ IsGluing W₁ (W₂.relabelIn g) X j₁ j₂ := by
  have hD : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓘(ℝ, ℝ).prod (𝓡 m)) ∞
      (Prod.map (id : ℝ → ℝ) g) :=
    ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).prodCongr g).isLocalDiffeomorph
  constructor
  · intro h
    refine IsGluing.mk h.continuous_left h.continuous_right h.injective_left h.injective_right
      h.range_union (fun w₁ w₂ => (h.eq_iff w₁ w₂).trans ⟨?_, ?_⟩)
      (fun w hw => h.isLocalDiffeomorphAt_left w ?_)
      (fun w hw => h.isLocalDiffeomorphAt_right w ?_)
      (fun y => ?_) h.exists_inCollar h.exists_outCollar
    · rintro ⟨y, h1, h2⟩
      refine ⟨g.symm y, h1, ?_⟩
      rw [h2, relabelIn_inCollar, g.apply_symm_apply]
    · rintro ⟨y, h1, h2⟩
      refine ⟨g y, ?_, h2⟩
      rw [h1, relabelOut_outCollar, g.symm_apply_apply]
    · rwa [relabelOut_image_outCollar]
    · rwa [relabelIn_image_inCollar] at hw
    · rw [bicollar_relabelIn]
      exact (hD (0, y)).comp _ _ (h.isLocalDiffeomorphAt_bicollar (g y))
  · intro h
    refine IsGluing.mk h.continuous_left h.continuous_right h.injective_left h.injective_right
      h.range_union (fun w₁ w₂ => (h.eq_iff w₁ w₂).trans ⟨?_, ?_⟩)
      (fun w hw => h.isLocalDiffeomorphAt_left w ?_)
      (fun w hw => h.isLocalDiffeomorphAt_right w ?_)
      (fun y => ?_) h.exists_inCollar h.exists_outCollar
    · rintro ⟨y, h1, h2⟩
      refine ⟨g y, ?_, h2⟩
      rw [h1, relabelOut_outCollar, g.symm_apply_apply]
    · rintro ⟨y, h1, h2⟩
      refine ⟨g.symm y, h1, ?_⟩
      rw [h2, relabelIn_inCollar, g.apply_symm_apply]
    · rwa [relabelOut_image_outCollar] at hw
    · rwa [relabelIn_image_inCollar]
    · have h1 := h.isLocalDiffeomorphAt_bicollar (g.symm y)
      rw [bicollar_relabelIn] at h1
      have h2 := Manifold.isLocalDiffeomorphAt_of_comp_right (hD (0, g.symm y)) h1
      have h3 : Prod.map (id : ℝ → ℝ) g (0, g.symm y) = (0, y) := by
        simp
      rwa [h3] at h2

end Middle

namespace IsGluing

section Unit

/-- Gluing on the left with a relabelled unit is relabelling the incoming end: if gluing `C` on
the left of `W` relabelled along `f` gives back that bordism, then every gluing of `C` relabelled
along `f` on the outgoing side with `W` is equivalent to `W` relabelled along `f` on the incoming
side. -/
theorem equiv_relabelIn_of_unit {C : BordismB M' M'} {W : BordismB M N} {X : BordismB M' N}
    {f : M'.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ M.carrier}
    {j₁ : C.carrier → X.carrier} {j₂ : W.carrier → X.carrier}
    {k₁ : C.carrier → W.carrier} {k₂ : W.carrier → W.carrier}
    (h : IsGluing (C.relabelOut f) W X j₁ j₂)
    (hC : IsGluing C (W.relabelIn f) (W.relabelIn f) k₁ k₂) :
    X.Equiv (W.relabelIn f) :=
  ((relabelOut_left_iff f).1 h).equiv hC

/-- Gluing on the right with a relabelled unit is relabelling the outgoing end: if gluing `C` on
the right of `W` gives back `W`, then every gluing of `W` with `C` relabelled along `g` on the
outgoing side is equivalent to `W` relabelled along `g` on the outgoing side. -/
theorem equiv_relabelOut_of_unit {C : BordismB N N} {W : BordismB M N} {X : BordismB M N'}
    {g : N.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N'.carrier}
    {j₁ : W.carrier → X.carrier} {j₂ : C.carrier → X.carrier}
    {k₁ : W.carrier → W.carrier} {k₂ : C.carrier → W.carrier}
    (h : IsGluing W (C.relabelOut g) X j₁ j₂) (hC : IsGluing W C W k₁ k₂) :
    X.Equiv (W.relabelOut g) := by
  have h1 := ((relabelOut_right_iff g).1 h).equiv hC
  have h2 := h1.relabelOut g
  rwa [relabelOut_symm_relabelOut] at h2

end Unit

end IsGluing

end BordismB

end

end Unoriented
