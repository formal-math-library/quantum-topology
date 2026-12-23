/-
Equivalence of bordisms with p₁-structure is an equivalence relation.
-/
import Canon.AlgebraicTopology.TQFT.Invertible.CentralExtension
import Canon.Lemmas.Bordism.P1.Pullback
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.OrientationPreserves

/-!
# Equivalence of bordisms with `p₁`-structure

`BordismB.P1Cobordism.Equiv W W'` asks for a diffeomorphism of the oriented bordisms that fixes the
collars near the boundary and pulls the `p₁`-structure back to a homotopic one.  It is an
equivalence relation, so two bordisms represent the same morphism exactly when they are related.

## Main results

* `BordismB.P1Cobordism.equiv_equivalence`: equivalence is an equivalence relation.
-/

open Manifold
open scoped ContDiff

noncomputable section

namespace Manifold.P1Lift

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']
  {o : Orientation I M} {o' : Orientation I' M'} {k : ℕ}

/-- Pull-backs along equal maps are equal. -/
theorem comap_congr (β : P1Lift o' k) {f g : M → M'} (h : f = g) (hf : o.Preserves o' f)
    (hg : o.Preserves o' g) (hfc : ContMDiff I I' 1 f) (hgc : ContMDiff I I' 1 g)
    (hk : k + Module.finrank ℝ E = 3) : β.comap hf hfc hk = β.comap hg hgc hk := by
  subst h
  rfl

/-- Successive pull-backs along two pairs of maps with the same composite are equal. -/
theorem comap_comap_congr {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
    [FiniteDimensional ℝ E''] {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''}
    {M'' : Type*} [TopologicalSpace M''] [ChartedSpace H'' M''] [IsManifold I'' 1 M'']
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
    {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 1 N]
    {o'' : Orientation I'' M''} {q : Orientation J N} (γ : P1Lift o'' k)
    {f : M → M'} {g : M' → M''} {f' : M → N} {g' : N → M''} (h : g ∘ f = g' ∘ f')
    (hf : o.Preserves o' f) (hg : o'.Preserves o'' g) (hf' : o.Preserves q f')
    (hg' : q.Preserves o'' g') (hfc : ContMDiff I I' 1 f) (hgc : ContMDiff I' I'' 1 g)
    (hfc' : ContMDiff I J 1 f') (hgc' : ContMDiff J I'' 1 g') (hk : k + Module.finrank ℝ E = 3)
    (hk' : k + Module.finrank ℝ E' = 3) (hk'' : k + Module.finrank ℝ F = 3) :
    (γ.comap hg hgc hk').comap hf hfc hk = (γ.comap hg' hgc' hk'').comap hf' hfc' hk := by
  have hgf : o.Preserves o'' (g ∘ f) := fun x => Orientation.PreservesAt.comp (hg (f x)) (hf x)
    (hgc.mdifferentiableAt one_ne_zero) (hfc.mdifferentiableAt one_ne_zero)
  rw [comap_comap γ hf hg hgf, comap_comap γ hf' hg' (h ▸ hgf), comap_congr γ h]

/-- Pulling back along a map and then along a right inverse changes nothing. -/
theorem comap_comap_of_rightInverse (β : P1Lift o' k) {f : M → M'} {g : M' → M}
    (hfg : Function.RightInverse g f) (hf : o.Preserves o' f) (hg : o'.Preserves o g)
    (hfc : ContMDiff I I' 1 f) (hgc : ContMDiff I' I 1 g) (hk : k + Module.finrank ℝ E = 3) :
    (β.comap hf hfc hk).comap hg hgc β.add_finrank = β := by
  have h : f ∘ g = id := funext hfg
  rw [comap_comap β hg hf (by rw [h]; exact Orientation.Preserves.id o'),
    comap_congr β h _ (Orientation.Preserves.id o') _ contMDiff_id, comap_id]

end Manifold.P1Lift

namespace BordismB.P1Cobordism

variable {M N : P1Surface} {W W' W'' : P1Cobordism M N}

/-- The condition of `BordismB.P1Cobordism.Equiv` on the structures in terms of the pull-back. -/
theorem exists_pullback_iff {ψ : W.bordism.carrier ≃ₘ^∞⟮𝓡∂ 3, 𝓡∂ 3⟯ W'.bordism.carrier}
    (hψ : W.bordism.orientation.Preserves W'.bordism.orientation ψ) :
    (∃ φ : P1Lift W.bordism.orientation 0,
      (∀ (x : W.bordism.carrier) (u : (Fin 0 → ℝ) × TangentSpace (𝓡∂ 3) x),
        φ.toFun x u = W'.p1Structure.toFun (ψ x) (u.1, mfderiv (𝓡∂ 3) (𝓡∂ 3) ψ x u.2)) ∧
      W.p1Structure.Homotopic φ) ↔
    W.p1Structure.Homotopic
      (W'.p1Structure.comap hψ (ψ.contMDiff.of_le (by simp)) W.p1Structure.add_finrank) :=
  ⟨fun ⟨_, h, hφ⟩ => P1Lift.eq_comap hψ (ψ.contMDiff.of_le (by simp)) h ▸ hφ,
    fun h => ⟨_, fun _ _ => rfl, h⟩⟩

/-- Every bordism with `p₁`-structure is equivalent to itself. -/
theorem Equiv.refl (W : P1Cobordism M N) : W.Equiv W := by
  refine ⟨Diffeomorph.refl _ _ _, Orientation.Preserves.id _, ⟨1, one_pos, fun _ _ => rfl⟩,
    ⟨1, one_pos, fun _ _ => rfl⟩, W.p1Structure, fun x u => ?_,
    P1Lift.homotopic_equivalence.refl _⟩
  change _ = W.p1Structure.toFun x (u.1, mfderiv (𝓡∂ 3) (𝓡∂ 3) id x u.2)
  rw [mfderiv_id]
  rfl

/-- Equivalence of bordisms with `p₁`-structure is symmetric. -/
theorem Equiv.symm (h : W.Equiv W') : W'.Equiv W := by
  obtain ⟨ψ, hψ, ⟨ε, hε, hin⟩, ⟨δ, hδ, hout⟩, h⟩ := h
  have h1 : (∞ : WithTop ℕ∞) ≠ 0 := by decide
  have hψ' : W'.bordism.orientation.Preserves W.bordism.orientation ψ.symm :=
    Orientation.Preserves.of_inverse hψ ψ.apply_symm_apply (ψ.contMDiff.mdifferentiable h1)
      (ψ.symm.contMDiff.mdifferentiable h1)
  refine ⟨ψ.symm, hψ', ⟨ε, hε, fun p hp => ?_⟩, ⟨δ, hδ, fun p hp => ?_⟩,
    (exists_pullback_iff hψ').2 (P1Lift.homotopic_equivalence.symm ?_)⟩
  · rw [← hin p hp, Diffeomorph.symm_apply_apply]
  · rw [← hout p hp, Diffeomorph.symm_apply_apply]
  · have h2 := ((exists_pullback_iff hψ).1 h).comap hψ' (ψ.symm.contMDiff.of_le (by simp))
      W'.p1Structure.add_finrank fun x hx => by
        rw [← ψ.symm.image_boundary h1]
        exact Set.mem_image_of_mem _ hx
    rwa [P1Lift.comap_comap_of_rightInverse W'.p1Structure ψ.apply_symm_apply] at h2

/-- Equivalence of bordisms with `p₁`-structure is transitive. -/
theorem Equiv.trans (h : W.Equiv W') (h' : W'.Equiv W'') : W.Equiv W'' := by
  obtain ⟨ψ, hψ, ⟨ε, hε, hin⟩, ⟨δ, hδ, hout⟩, h⟩ := h
  obtain ⟨ψ', hψ', ⟨ε', hε', hin'⟩, ⟨δ', hδ', hout'⟩, h'⟩ := h'
  have h1 : (∞ : WithTop ℕ∞) ≠ 0 := by decide
  have hψψ' : W.bordism.orientation.Preserves W''.bordism.orientation (ψ.trans ψ') :=
    Orientation.Preserves.comp (f := ψ') (g := ψ) hψ' hψ (ψ'.contMDiff.mdifferentiable h1)
      (ψ.contMDiff.mdifferentiable h1)
  refine ⟨ψ.trans ψ', hψψ', ⟨min ε ε', lt_min hε hε', fun p hp => ?_⟩,
    ⟨min δ δ', lt_min hδ hδ', fun p hp => ?_⟩, (exists_pullback_iff hψψ').2
      (P1Lift.homotopic_equivalence.trans ((exists_pullback_iff hψ).1 h) ?_)⟩
  · change ψ' (ψ (W.bordism.inCollar p)) = _
    rw [hin p (lt_of_lt_of_le hp (min_le_left _ _)),
      hin' p (lt_of_lt_of_le hp (min_le_right _ _))]
  · change ψ' (ψ (W.bordism.outCollar p)) = _
    rw [hout p (lt_of_lt_of_le hp (min_le_left _ _)),
      hout' p (lt_of_lt_of_le hp (min_le_right _ _))]
  · have h2 := ((exists_pullback_iff hψ').1 h').comap hψ (ψ.contMDiff.of_le (by simp))
      W.p1Structure.add_finrank fun x hx => by
        rw [← ψ.image_boundary h1]
        exact Set.mem_image_of_mem _ hx
    rwa [P1Lift.comap_comap W''.p1Structure hψ hψ' hψψ'] at h2

/-- Equivalence of bordisms with `p₁`-structure is an equivalence relation. -/
theorem equiv_equivalence (M N : P1Surface) : Equivalence (Equiv (M := M) (N := N)) :=
  ⟨Equiv.refl, Equiv.symm, Equiv.trans⟩

end BordismB.P1Cobordism
