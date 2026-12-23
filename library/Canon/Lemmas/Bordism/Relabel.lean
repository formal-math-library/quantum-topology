/-
The calculus of relabelling the ends of a bordism.
-/
import Canon.Bordism.Relabel
import Canon.Bordism.Gluing
import Canon.Lemmas.Bordism.Equiv
import Canon.Lemmas.Bordism.GluingUnique
import Canon.Lemmas.Manifold.LocalDiffeomorphAt

/-!
# Relabelling the ends of a bordism: calculus

Rules for `BordismB.relabelIn` and `BordismB.relabelOut`: their collars, compatibility with
equivalence of bordisms, functoriality in the diffeomorphism, and naturality of gluings.

## Main results

* `BordismB.Equiv.relabelIn`, `BordismB.Equiv.relabelOut`: relabelling respects equivalence.
* `BordismB.equiv_relabel_of_diffeomorph`: a diffeomorphism of bordisms covering diffeomorphisms
  of the ends gives an equivalence of relabelled bordisms.
* `BordismB.relabelIn_refl`, `BordismB.relabelIn_relabelIn`, `BordismB.relabelOut_refl`,
  `BordismB.relabelOut_relabelOut`, `BordismB.relabelOut_relabelIn`: functoriality.
* `BordismB.IsGluing.relabelIn`, `BordismB.IsGluing.relabelOut`,
  `BordismB.IsGluing.relabelIn_left_iff`, `BordismB.IsGluing.relabelOut_right_iff`: relabelling an
  outer end of a glued pair is relabelling the same end of the gluing.
* `BordismB.IsGluing.relabelOut_left_iff`: relabelling the middle end on the first bordism is the
  same as relabelling it on the second.
* `BordismB.IsGluing.equiv_relabelIn_of_unit`, `BordismB.IsGluing.equiv_relabelOut_of_unit`: gluing
  with a relabelled unit is relabelling.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace BordismB

variable {m : ℕ} {M M' M'' N N' N'' P P' : ClosedOrientedManifold m}

section Collars

variable (W : BordismB M N) (f : M'.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ M.carrier)
  (hf : M'.orientation.Preserves M.orientation f)
  (g : N.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N'.carrier) (hg : N.orientation.Preserves N'.orientation g)

/-- The in-collar of a bordism relabelled on the incoming side. -/
theorem relabelIn_inCollar (p : EuclideanHalfSpace 1 × M'.carrier) :
    (W.relabelIn f hf).inCollar p = W.inCollar (p.1, f p.2) :=
  rfl

/-- Relabelling on the incoming side does not change the out-collar. -/
theorem relabelIn_outCollar (p : EuclideanHalfSpace 1 × N.carrier) :
    (W.relabelIn f hf).outCollar p = W.outCollar p :=
  rfl

/-- Relabelling on the incoming side does not change the orientation. -/
theorem relabelIn_orientation : (W.relabelIn f hf).orientation = W.orientation :=
  rfl

/-- The out-collar of a bordism relabelled on the outgoing side. -/
theorem relabelOut_outCollar (p : EuclideanHalfSpace 1 × N'.carrier) :
    (W.relabelOut g hg).outCollar p = W.outCollar (p.1, g.symm p.2) :=
  rfl

/-- Relabelling on the outgoing side does not change the in-collar. -/
theorem relabelOut_inCollar (p : EuclideanHalfSpace 1 × M.carrier) :
    (W.relabelOut g hg).inCollar p = W.inCollar p :=
  rfl

/-- Relabelling on the outgoing side does not change the orientation. -/
theorem relabelOut_orientation : (W.relabelOut g hg).orientation = W.orientation :=
  rfl

/-- Relabelling on the incoming side does not change the incoming boundary. -/
theorem relabelIn_image_inCollar :
    (W.relabelIn f hf).inCollar '' {p | p.1.1 0 = 0} = W.inCollar '' {p | p.1.1 0 = 0} :=
  image_comp_prodMap_id f

/-- Relabelling on the outgoing side does not change the outgoing boundary. -/
theorem relabelOut_image_outCollar :
    (W.relabelOut g hg).outCollar '' {p | p.1.1 0 = 0} = W.outCollar '' {p | p.1.1 0 = 0} :=
  image_comp_prodMap_id g.symm

end Collars

section Functoriality

variable (W : BordismB M N)

/-- Relabelling the incoming side along the identity does nothing. -/
theorem relabelIn_refl
    (h : M.orientation.Preserves M.orientation (Diffeomorph.refl (𝓡 m) M.carrier ∞)) :
    W.relabelIn (Diffeomorph.refl (𝓡 m) M.carrier ∞) h = W :=
  rfl

/-- Relabelling the outgoing side along the identity does nothing. -/
theorem relabelOut_refl
    (h : N.orientation.Preserves N.orientation (Diffeomorph.refl (𝓡 m) N.carrier ∞)) :
    W.relabelOut (Diffeomorph.refl (𝓡 m) N.carrier ∞) h = W :=
  rfl

/-- Relabelling the incoming side twice is relabelling along the composite. -/
theorem relabelIn_relabelIn (f : M'.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ M.carrier)
    (hf : M'.orientation.Preserves M.orientation f)
    (f' : M''.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ M'.carrier)
    (hf' : M''.orientation.Preserves M'.orientation f')
    (h : M''.orientation.Preserves M.orientation (f'.trans f)) :
    (W.relabelIn f hf).relabelIn f' hf' = W.relabelIn (f'.trans f) h :=
  rfl

/-- Relabelling the outgoing side twice is relabelling along the composite. -/
theorem relabelOut_relabelOut (g : N.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N'.carrier)
    (hg : N.orientation.Preserves N'.orientation g)
    (g' : N'.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N''.carrier)
    (hg' : N'.orientation.Preserves N''.orientation g')
    (h : N.orientation.Preserves N''.orientation (g.trans g')) :
    (W.relabelOut g hg).relabelOut g' hg' = W.relabelOut (g.trans g') h :=
  rfl

/-- Relabelling the two sides can be done in either order. -/
theorem relabelOut_relabelIn (f : M'.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ M.carrier)
    (hf : M'.orientation.Preserves M.orientation f)
    (g : N.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N'.carrier) (hg : N.orientation.Preserves N'.orientation g) :
    (W.relabelIn f hf).relabelOut g hg = (W.relabelOut g hg).relabelIn f hf :=
  rfl

/-- Relabelling the incoming side along equal diffeomorphisms gives equal bordisms. -/
theorem relabelIn_congr {f f' : M'.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ M.carrier} (h : f = f')
    (hf : M'.orientation.Preserves M.orientation f)
    (hf' : M'.orientation.Preserves M.orientation f') :
    W.relabelIn f hf = W.relabelIn f' hf' := by
  subst h
  rfl

/-- Relabelling the outgoing side along equal diffeomorphisms gives equal bordisms. -/
theorem relabelOut_congr {g g' : N.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N'.carrier} (h : g = g')
    (hg : N.orientation.Preserves N'.orientation g)
    (hg' : N.orientation.Preserves N'.orientation g') :
    W.relabelOut g hg = W.relabelOut g' hg' := by
  subst h
  rfl

/-- Relabelling the incoming side along a diffeomorphism and then along its inverse does
nothing. -/
theorem relabelIn_relabelIn_symm (f : M'.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ M.carrier)
    (hf : M'.orientation.Preserves M.orientation f)
    (hf' : M.orientation.Preserves M'.orientation f.symm) :
    (W.relabelIn f hf).relabelIn f.symm hf' = W :=
  relabelIn_congr W f.symm_trans_self (hf.comp hf' (f.mdifferentiable (by simp))
    (f.symm.mdifferentiable (by simp))) (Manifold.Orientation.Preserves.id _)

/-- Relabelling the incoming side along the inverse of a diffeomorphism and then along the
diffeomorphism does nothing. -/
theorem relabelIn_symm_relabelIn (W : BordismB M' N) (f : M'.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ M.carrier)
    (hf : M'.orientation.Preserves M.orientation f)
    (hf' : M.orientation.Preserves M'.orientation f.symm) :
    (W.relabelIn f.symm hf').relabelIn f hf = W :=
  relabelIn_congr W f.self_trans_symm (hf'.comp hf (f.symm.mdifferentiable (by simp))
    (f.mdifferentiable (by simp))) (Manifold.Orientation.Preserves.id _)

/-- Relabelling the outgoing side along a diffeomorphism and then along its inverse does
nothing. -/
theorem relabelOut_relabelOut_symm (g : N.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N'.carrier)
    (hg : N.orientation.Preserves N'.orientation g)
    (hg' : N'.orientation.Preserves N.orientation g.symm) :
    (W.relabelOut g hg).relabelOut g.symm hg' = W :=
  relabelOut_congr W g.self_trans_symm (hg'.comp hg (g.symm.mdifferentiable (by simp))
    (g.mdifferentiable (by simp))) (Manifold.Orientation.Preserves.id _)

/-- Relabelling the outgoing side along the inverse of a diffeomorphism and then along the
diffeomorphism does nothing. -/
theorem relabelOut_symm_relabelOut (W : BordismB M N') (g : N.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N'.carrier)
    (hg : N.orientation.Preserves N'.orientation g)
    (hg' : N'.orientation.Preserves N.orientation g.symm) :
    (W.relabelOut g.symm hg').relabelOut g hg = W :=
  relabelOut_congr W g.symm_trans_self (hg.comp hg' (g.mdifferentiable (by simp))
    (g.symm.mdifferentiable (by simp))) (Manifold.Orientation.Preserves.id _)

end Functoriality

section Equiv

variable {W W' : BordismB M N}

/-- Relabelling the incoming side respects equivalence of bordisms. -/
theorem Equiv.relabelIn (h : W.Equiv W') (f : M'.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ M.carrier)
    (hf : M'.orientation.Preserves M.orientation f) :
    (W.relabelIn f hf).Equiv (W'.relabelIn f hf) := by
  obtain ⟨ψ, hψ, ⟨ε, hε, hin⟩, hout⟩ := h
  exact ⟨ψ, hψ, ⟨ε, hε, fun p hp => hin (p.1, f p.2) hp⟩, hout⟩

/-- Relabelling the outgoing side respects equivalence of bordisms. -/
theorem Equiv.relabelOut (h : W.Equiv W') (g : N.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N'.carrier)
    (hg : N.orientation.Preserves N'.orientation g) :
    (W.relabelOut g hg).Equiv (W'.relabelOut g hg) := by
  obtain ⟨ψ, hψ, hin, ⟨ε, hε, hout⟩⟩ := h
  exact ⟨ψ, hψ, hin, ⟨ε, hε, fun p hp => hout (p.1, g.symm p.2) hp⟩⟩

/-- Two bordisms relabelled on the incoming side along the same diffeomorphism are equivalent
exactly when the bordisms are. -/
theorem relabelIn_equiv_relabelIn_iff (f : M'.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ M.carrier)
    (hf : M'.orientation.Preserves M.orientation f) :
    (W.relabelIn f hf).Equiv (W'.relabelIn f hf) ↔ W.Equiv W' := by
  refine ⟨fun h => ?_, fun h => h.relabelIn f hf⟩
  have h' := h.relabelIn f.symm (preserves_symm f hf)
  rwa [relabelIn_relabelIn_symm, relabelIn_relabelIn_symm] at h'

/-- Two bordisms relabelled on the outgoing side along the same diffeomorphism are equivalent
exactly when the bordisms are. -/
theorem relabelOut_equiv_relabelOut_iff (g : N.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N'.carrier)
    (hg : N.orientation.Preserves N'.orientation g) :
    (W.relabelOut g hg).Equiv (W'.relabelOut g hg) ↔ W.Equiv W' := by
  refine ⟨fun h => ?_, fun h => h.relabelOut g hg⟩
  have h' := h.relabelOut g.symm (preserves_symm g hg)
  rwa [relabelOut_relabelOut_symm, relabelOut_relabelOut_symm] at h'

end Equiv

section Square

variable {W : BordismB M N} {W' : BordismB M' N'}

/-- A diffeomorphism between two bordisms which preserves orientation and which, near the
boundary, carries the collars of the first to the collars of the second through
diffeomorphisms `f` and `g` of the ends, exhibits the first bordism relabelled along `g` on the
outgoing side as equivalent to the second relabelled along `f` on the incoming side. -/
theorem equiv_relabel_of_diffeomorph
    (Φ : W.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ W'.carrier)
    (hΦ : W.orientation.Preserves W'.orientation Φ)
    (f : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ M'.carrier) (hf : M.orientation.Preserves M'.orientation f)
    (g : N.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N'.carrier) (hg : N.orientation.Preserves N'.orientation g)
    (hin : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
      Φ (W.inCollar p) = W'.inCollar (p.1, f p.2))
    (hout : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε →
      Φ (W.outCollar p) = W'.outCollar (p.1, g p.2)) :
    (W.relabelOut g hg).Equiv (W'.relabelIn f hf) := by
  obtain ⟨ε, hε, hc⟩ := hout
  refine ⟨Φ, hΦ, hin, ⟨ε, hε, fun p hp => ?_⟩⟩
  have h2 : W'.outCollar (p.1, g (g.symm p.2)) = W'.outCollar p := by
    rw [g.apply_symm_apply]
  exact (hc (p.1, g.symm p.2) hp).trans h2

/-- The first bordism relabelled on the outgoing side is equivalent to the second relabelled on
the incoming side exactly when some orientation-preserving diffeomorphism between them carries,
near the boundary, the collars of the first to the collars of the second through the two
diffeomorphisms of the ends. -/
theorem relabelOut_equiv_relabelIn_iff
    (f : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ M'.carrier) (hf : M.orientation.Preserves M'.orientation f)
    (g : N.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N'.carrier) (hg : N.orientation.Preserves N'.orientation g) :
    (W.relabelOut g hg).Equiv (W'.relabelIn f hf) ↔
      ∃ Φ : W.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ W'.carrier,
        W.orientation.Preserves W'.orientation Φ ∧
        (∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
          Φ (W.inCollar p) = W'.inCollar (p.1, f p.2)) ∧
        ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε →
          Φ (W.outCollar p) = W'.outCollar (p.1, g p.2) := by
  constructor
  · rintro ⟨Φ, hΦ, hin, ⟨ε, hε, hc⟩⟩
    refine ⟨Φ, hΦ, hin, ⟨ε, hε, fun p hp => ?_⟩⟩
    have h2 : W.outCollar (p.1, g.symm (g p.2)) = W.outCollar p := by
      rw [g.symm_apply_apply]
    exact (congrArg Φ h2).symm.trans (hc (p.1, g p.2) hp)
  · rintro ⟨Φ, hΦ, hin, hout⟩
    exact equiv_relabel_of_diffeomorph Φ hΦ f hf g hg hin hout

end Square

namespace IsGluing

section Outer

variable {W₁ : BordismB M N} {W₂ : BordismB N P}

/-- Relabelling the incoming end of the first of two glued bordisms is relabelling the incoming
end of the gluing: the same two maps exhibit `X` as a gluing of `W₁` relabelled along `f` with
`W₂` exactly when they exhibit `X` relabelled along the inverse of `f` as a gluing of `W₁` with
`W₂`. -/
theorem relabelIn_left_iff {X : BordismB M' P} {j₁ : W₁.carrier → X.carrier}
    {j₂ : W₂.carrier → X.carrier} (f : M'.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ M.carrier)
    (hf : M'.orientation.Preserves M.orientation f)
    (hf' : M.orientation.Preserves M'.orientation f.symm) :
    IsGluing (W₁.relabelIn f hf) W₂ X j₁ j₂ ↔ IsGluing W₁ W₂ (X.relabelIn f.symm hf') j₁ j₂ := by
  constructor
  · intro h
    obtain ⟨ε, hε, hc⟩ := h.exists_inCollar
    refine IsGluing.mk h.continuous_left h.continuous_right h.injective_left h.injective_right
      h.range_union h.eq_iff h.isLocalDiffeomorphAt_left h.preservesAt_left
      h.isLocalDiffeomorphAt_right h.preservesAt_right h.isLocalDiffeomorphAt_bicollar
      ⟨ε, hε, fun p hp => ?_⟩ h.exists_outCollar
    have h2 : W₁.inCollar (p.1, f (f.symm p.2)) = W₁.inCollar p := by
      rw [f.apply_symm_apply]
    exact (congrArg j₁ h2).symm.trans (hc (p.1, f.symm p.2) hp)
  · intro h
    obtain ⟨ε, hε, hc⟩ := h.exists_inCollar
    refine IsGluing.mk h.continuous_left h.continuous_right h.injective_left h.injective_right
      h.range_union h.eq_iff h.isLocalDiffeomorphAt_left h.preservesAt_left
      h.isLocalDiffeomorphAt_right h.preservesAt_right h.isLocalDiffeomorphAt_bicollar
      ⟨ε, hε, fun p hp => ?_⟩ h.exists_outCollar
    have h2 : X.inCollar (p.1, f.symm (f p.2)) = X.inCollar p := by
      rw [f.symm_apply_apply]
    exact (hc (p.1, f p.2) hp).trans h2

/-- Relabelling the outgoing end of the second of two glued bordisms is relabelling the outgoing
end of the gluing: the same two maps exhibit `X` as a gluing of `W₁` with `W₂` relabelled along
`g` exactly when they exhibit `X` relabelled along the inverse of `g` as a gluing of `W₁` with
`W₂`. -/
theorem relabelOut_right_iff {X : BordismB M P'} {j₁ : W₁.carrier → X.carrier}
    {j₂ : W₂.carrier → X.carrier} (g : P.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ P'.carrier)
    (hg : P.orientation.Preserves P'.orientation g)
    (hg' : P'.orientation.Preserves P.orientation g.symm) :
    IsGluing W₁ (W₂.relabelOut g hg) X j₁ j₂ ↔
      IsGluing W₁ W₂ (X.relabelOut g.symm hg') j₁ j₂ := by
  constructor
  · intro h
    obtain ⟨ε, hε, hc⟩ := h.exists_outCollar
    refine IsGluing.mk h.continuous_left h.continuous_right h.injective_left h.injective_right
      h.range_union h.eq_iff h.isLocalDiffeomorphAt_left h.preservesAt_left
      h.isLocalDiffeomorphAt_right h.preservesAt_right h.isLocalDiffeomorphAt_bicollar
      h.exists_inCollar ⟨ε, hε, fun p hp => ?_⟩
    have h2 : W₂.outCollar (p.1, g.symm (g p.2)) = W₂.outCollar p := by
      rw [g.symm_apply_apply]
    exact (congrArg j₂ h2).symm.trans (hc (p.1, g p.2) hp)
  · intro h
    obtain ⟨ε, hε, hc⟩ := h.exists_outCollar
    refine IsGluing.mk h.continuous_left h.continuous_right h.injective_left h.injective_right
      h.range_union h.eq_iff h.isLocalDiffeomorphAt_left h.preservesAt_left
      h.isLocalDiffeomorphAt_right h.preservesAt_right h.isLocalDiffeomorphAt_bicollar
      h.exists_inCollar ⟨ε, hε, fun p hp => ?_⟩
    have h2 : X.outCollar (p.1, g (g.symm p.2)) = X.outCollar p := by
      rw [g.apply_symm_apply]
    exact (hc (p.1, g.symm p.2) hp).trans h2

variable {X : BordismB M P} {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier}

/-- If `X` is a gluing of `W₁` and `W₂`, then `X` relabelled on the incoming side is a gluing of
`W₁` relabelled on the incoming side and `W₂`, with the same maps. -/
theorem relabelIn (h : IsGluing W₁ W₂ X j₁ j₂) (f : M'.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ M.carrier)
    (hf : M'.orientation.Preserves M.orientation f) :
    IsGluing (W₁.relabelIn f hf) W₂ (X.relabelIn f hf) j₁ j₂ := by
  obtain ⟨ε, hε, hc⟩ := h.exists_inCollar
  exact IsGluing.mk h.continuous_left h.continuous_right h.injective_left h.injective_right
    h.range_union h.eq_iff h.isLocalDiffeomorphAt_left h.preservesAt_left
    h.isLocalDiffeomorphAt_right h.preservesAt_right h.isLocalDiffeomorphAt_bicollar
    ⟨ε, hε, fun p hp => hc (p.1, f p.2) hp⟩ h.exists_outCollar

/-- If `X` is a gluing of `W₁` and `W₂`, then `X` relabelled on the outgoing side is a gluing of
`W₁` and `W₂` relabelled on the outgoing side, with the same maps. -/
theorem relabelOut (h : IsGluing W₁ W₂ X j₁ j₂) (g : P.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ P'.carrier)
    (hg : P.orientation.Preserves P'.orientation g) :
    IsGluing W₁ (W₂.relabelOut g hg) (X.relabelOut g hg) j₁ j₂ := by
  obtain ⟨ε, hε, hc⟩ := h.exists_outCollar
  exact IsGluing.mk h.continuous_left h.continuous_right h.injective_left h.injective_right
    h.range_union h.eq_iff h.isLocalDiffeomorphAt_left h.preservesAt_left
    h.isLocalDiffeomorphAt_right h.preservesAt_right h.isLocalDiffeomorphAt_bicollar
    h.exists_inCollar ⟨ε, hε, fun p hp => hc (p.1, g.symm p.2) hp⟩

end Outer

end IsGluing

section Middle

variable (W₁ : BordismB M N) (W₂ : BordismB N' P) (g : N.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N'.carrier)
  (hg : N.orientation.Preserves N'.orientation g)

/-- The bicollar of a pair of bordisms whose middle end is relabelled on the second bordism is
the bicollar of the pair relabelled on the first bordism, reparametrised by the
diffeomorphism. -/
theorem bicollar_relabelIn {X : Type*} (j₁ : W₁.carrier → X) (j₂ : W₂.carrier → X) :
    bicollar W₁ (W₂.relabelIn g hg) j₁ j₂ =
      bicollar (W₁.relabelOut g hg) W₂ j₁ j₂ ∘ Prod.map id g := by
  funext p
  simp only [bicollar, comp_apply, Prod.map_fst, Prod.map_snd, id_eq, relabelIn_inCollar,
    relabelOut_outCollar, Diffeomorph.symm_apply_apply]

variable {W₁ W₂} {X : BordismB M P} {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier}

/-- Relabelling the middle end on the first bordism or on the second is the same for gluings:
the same two maps exhibit `X` as a gluing of `W₁` relabelled on the outgoing side along `g` with
`W₂` exactly when they exhibit `X` as a gluing of `W₁` with `W₂` relabelled on the incoming side
along `g`. -/
theorem IsGluing.relabelOut_left_iff :
    IsGluing (W₁.relabelOut g hg) W₂ X j₁ j₂ ↔ IsGluing W₁ (W₂.relabelIn g hg) X j₁ j₂ := by
  have hD : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓘(ℝ, ℝ).prod (𝓡 m)) ∞
      (Prod.map (id : ℝ → ℝ) g) :=
    ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).prodCongr g).isLocalDiffeomorph
  constructor
  · intro h
    refine IsGluing.mk h.continuous_left h.continuous_right h.injective_left h.injective_right
      h.range_union (fun w₁ w₂ => (h.eq_iff w₁ w₂).trans ⟨?_, ?_⟩)
      (fun w hw => h.isLocalDiffeomorphAt_left w ?_) (fun w hw => h.preservesAt_left w ?_)
      (fun w hw => h.isLocalDiffeomorphAt_right w ?_) (fun w hw => h.preservesAt_right w ?_)
      (fun y => ?_) h.exists_inCollar h.exists_outCollar
    · rintro ⟨y, h1, h2⟩
      refine ⟨g.symm y, h1, ?_⟩
      rw [h2, relabelIn_inCollar, g.apply_symm_apply]
    · rintro ⟨y, h1, h2⟩
      refine ⟨g y, ?_, h2⟩
      rw [h1, relabelOut_outCollar, g.symm_apply_apply]
    · rwa [relabelOut_image_outCollar]
    · rwa [relabelOut_image_outCollar]
    · rwa [relabelIn_image_inCollar] at hw
    · rwa [relabelIn_image_inCollar] at hw
    · rw [bicollar_relabelIn]
      exact (hD (0, y)).comp _ _ (h.isLocalDiffeomorphAt_bicollar (g y))
  · intro h
    refine IsGluing.mk h.continuous_left h.continuous_right h.injective_left h.injective_right
      h.range_union (fun w₁ w₂ => (h.eq_iff w₁ w₂).trans ⟨?_, ?_⟩)
      (fun w hw => h.isLocalDiffeomorphAt_left w ?_) (fun w hw => h.preservesAt_left w ?_)
      (fun w hw => h.isLocalDiffeomorphAt_right w ?_) (fun w hw => h.preservesAt_right w ?_)
      (fun y => ?_) h.exists_inCollar h.exists_outCollar
    · rintro ⟨y, h1, h2⟩
      refine ⟨g y, ?_, h2⟩
      rw [h1, relabelOut_outCollar, g.symm_apply_apply]
    · rintro ⟨y, h1, h2⟩
      refine ⟨g.symm y, h1, ?_⟩
      rw [h2, relabelIn_inCollar, g.apply_symm_apply]
    · rwa [relabelOut_image_outCollar] at hw
    · rwa [relabelOut_image_outCollar] at hw
    · rwa [relabelIn_image_inCollar]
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
    {f : M'.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ M.carrier} {hf : M'.orientation.Preserves M.orientation f}
    {j₁ : C.carrier → X.carrier} {j₂ : W.carrier → X.carrier}
    {k₁ : C.carrier → W.carrier} {k₂ : W.carrier → W.carrier}
    (h : IsGluing (C.relabelOut f hf) W X j₁ j₂)
    (hC : IsGluing C (W.relabelIn f hf) (W.relabelIn f hf) k₁ k₂) :
    X.Equiv (W.relabelIn f hf) :=
  ((relabelOut_left_iff f hf).1 h).equiv hC

/-- Gluing on the right with a relabelled unit is relabelling the outgoing end: if gluing `C` on
the right of `W` gives back `W`, then every gluing of `W` with `C` relabelled along `g` on the
outgoing side is equivalent to `W` relabelled along `g` on the outgoing side. -/
theorem equiv_relabelOut_of_unit {C : BordismB N N} {W : BordismB M N} {X : BordismB M N'}
    {g : N.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N'.carrier} {hg : N.orientation.Preserves N'.orientation g}
    {j₁ : W.carrier → X.carrier} {j₂ : C.carrier → X.carrier}
    {k₁ : W.carrier → W.carrier} {k₂ : C.carrier → W.carrier}
    (h : IsGluing W (C.relabelOut g hg) X j₁ j₂) (hC : IsGluing W C W k₁ k₂) :
    X.Equiv (W.relabelOut g hg) := by
  have h1 := ((relabelOut_right_iff g hg (preserves_symm g hg)).1 h).equiv hC
  have h2 := h1.relabelOut g hg
  rwa [relabelOut_symm_relabelOut] at h2

end Unit

end IsGluing

end BordismB
