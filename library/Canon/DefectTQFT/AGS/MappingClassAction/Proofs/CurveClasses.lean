import Canon.DefectTQFT.AGS.MappingClassAction.Proofs.BandOfLoop
import Canon.Lemmas.DefectTQFT.AGS.NonseparatingBand
import Canon.Lemmas.DefectTQFT.AGS.SeparatingBand
import Canon.Lemmas.DefectTQFT.AGS.StandardClasses

/-!
# The words of simple loops of the standard graph

A simple loop at the vertex that meets the cilium only there is the core of a band of a closed
surface whose group less a point is free on the loops of the graph.  The band separates or not,
and so the word of the loop is, up to inversion and an automorphism of the twist group, the loop
around some first handles or the first loop of the first handle.

## Main result

* `DefectTQFT.AGS.exists_standard_of_simpleLoop`
-/

namespace DefectTQFT.AGS

open Set Function Topology FactorizationHomology Surface
open Surface.FiniteOrderSimple (annulusMap core)
open scoped Manifold ContDiff

variable {g : ℕ}

/-- An isomorphism moves an element equal to another or its inverse. -/
theorem eq_or_eq_inv_symm {G H : Type*} [Group G] [Group H] (θ : G ≃* H) {a : G} {b : H}
    (h : θ a = b ∨ θ a = b⁻¹) : a = θ.symm b ∨ a = (θ.symm b)⁻¹ := by
  rw [← map_inv]
  exact h.imp (fun h => θ.eq_symm_apply.2 h) fun h => θ.eq_symm_apply.2 h

/-- **The words of simple loops.** -/
theorem exists_standard_of_simpleLoop (hg : 0 < g)
    (γ : Path (basePoint (standardPattern g)) (basePoint (standardPattern g)))
    {w : FreeGroup (Fin (2 * g))}
    (hγ : FundamentalGroup.Concat.mk γ = graphClassHom (standardPattern g) w)
    (hinj : InjOn γ (Ico 0 1))
    (hcil : ∀ t, γ t ∈ cilium (standardPattern g) → t = 0 ∨ t = 1) :
    ∃ σ ∈ twistGroup g, ∃ w₀ : FreeGroup (Fin (2 * g)),
      ((∃ i : Fin g, (i : ℕ) = 0 ∧ w₀ = handleA i) ∨
        ∃ (m : ℕ) (h : m ≤ g), w₀ = initialBoundary h) ∧
      (w = σ w₀ ∨ w = (σ w₀)⁻¹) := by
  obtain ⟨M, _, _, _, _, _, _, _, o, U, Ψ, hc, hi, θ, hM, hR, hw⟩ :=
    exists_band_of_simpleLoop hg γ hγ hinj hcil
  have hR' := eq_or_eq_inv_symm θ hR
  have hw' := eq_or_eq_inv_symm θ hw
  have hrange : ∀ {ι : Type} (f : FreeGroup ι →* FundamentalGroup _ (bandBase hi)),
      (θ.symm.toMonoidHom.comp f).range = f.range.map θ.symm.toMonoidHom := fun f =>
    MonoidHom.range_comp _ _
  have htop : (⊤ : Subgroup (FundamentalGroup _ (bandBase hi))).map θ.symm.toMonoidHom = ⊤ :=
    Subgroup.map_top_of_surjective _ θ.symm.surjective
  by_cases hsep : IsPreconnected (core Ψ)ᶜ
  · obtain ⟨k, Y, x, x', z, t, hk, hgen, hcx, hz, hx', hr⟩ :=
      exists_generators_of_nonseparating Ψ hc hi o hM hsep
    obtain ⟨σ, hσ, i, hi0, h⟩ := exists_standard_of_nonseparating hk (θ.symm.toMonoidHom.comp Y)
      (w := w) (x := θ.symm x) (x' := θ.symm x') (z := θ.symm z) (t := θ.symm t)
      (by rw [hrange, ← htop, ← hgen, Subgroup.map_sup, MonoidHom.map_closure, image_pair]; rfl)
      (by rcases hcx with e | e <;> simpa [e, or_comm] using hw')
      (hz.imp (congrArg θ.symm) fun e => (congrArg θ.symm e).trans (map_inv _ _))
      (hx'.imp (congrArg θ.symm) fun e => (congrArg θ.symm e).trans (map_inv _ _))
      (by
        rcases hr with e' | e' <;> have := congrArg θ.symm e' <;>
          simp only [map_mul, map_inv] at this <;> rcases hR' with e | e <;> simp [e, this])
    exact ⟨σ, hσ, _, .inl ⟨i, hi0, rfl⟩, h⟩
  · obtain ⟨m, k, X, Y, x, y, hmk, hgen, hcx, hx, hy, hr⟩ :=
      exists_generators_of_separating Ψ hc hi o hM hsep
    obtain ⟨σ, hσ, m', hm', h⟩ := exists_standard_of_separating hmk (θ.symm.toMonoidHom.comp X)
      (θ.symm.toMonoidHom.comp Y) (w := w) (x := θ.symm x) (y := θ.symm y)
      (by rw [hrange, hrange, ← Subgroup.map_sup, hgen, htop])
      (by rcases hcx with e | e <;> simpa [e, or_comm] using hw')
      (hx.imp (congrArg θ.symm) fun e => (congrArg θ.symm e).trans (map_inv _ _))
      (hy.imp (congrArg θ.symm) fun e => (congrArg θ.symm e).trans (map_inv _ _))
      (by
        rcases hr with e' | e' | e' | e' <;> have := congrArg θ.symm e' <;>
          simp only [map_mul, map_inv] at this <;> rcases hR' with e | e <;> simp [e, this])
    exact ⟨σ, hσ, _, .inr ⟨m', hm', rfl⟩, h⟩

end DefectTQFT.AGS
