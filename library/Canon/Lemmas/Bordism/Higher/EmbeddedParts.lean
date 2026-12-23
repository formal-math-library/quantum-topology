import Canon.Lemmas.Bordism.Higher.MidpointFunctor

/-!
# The part of a vertex between two cuts is a bordism

For the bordisms cut along one direction, the part of a vertex between two cutting points `u < v` is
a bordism from the fibre over `u` to the fibre over `v`. It is unique up to diffeomorphisms that
respect the incoming and the outgoing end and commute with the embeddings.

## Main results

* `HigherBord.PBordGamma.IsEmbeddedBordism.iff_exists_diffeomorph`
* `HigherBord.PBordGamma.exists_isEmbeddedBordism`
-/

open CategoryTheory Opposite Simplicial Set
open scoped Manifold ContDiff

namespace HigherBord

namespace PBordGamma

variable {k d : ℕ}

section

variable {K : (Fin d → SimplexCategory)ᵒᵖ} {q : (((PBordGamma (1 + k) d).obj (1 : ℕ)).obj K) _⦋0⦌}
  {i : Fin d} {u v : ℝ} {M N M' N' : Unoriented.BordismB.ClosedManifold k}

/-- **The part between two cuts is unique up to diffeomorphisms** that respect both ends and commute
with the embeddings. -/
theorem IsEmbeddedBordism.iff_exists_diffeomorph {W : Unoriented.BordismB M N}
    {J : W.carrier → TotalInf d 0} (h : IsEmbeddedBordism q i u v W J)
    (W' : Unoriented.BordismB M' N') (J' : W'.carrier → TotalInf d 0) :
    IsEmbeddedBordism q i u v W' J' ↔
      ∃ e : W'.carrier ≃ₘ^∞⟮𝓡∂ (k + 1), 𝓡∂ (k + 1)⟯ W.carrier, J' = J ∘ e ∧
        range (e ∘ W'.inEnd) = range W.inEnd ∧ range (e ∘ W'.outEnd) = range W.outEnd := by
  constructor
  · intro h'
    obtain ⟨e, he⟩ := h'.exists_diffeomorph h
    obtain rfl : J' = J ∘ e := funext fun x => (he x).symm
    obtain ⟨-, r, J₀, -, hinj, -, hJ, -, hri, hro⟩ := h
    obtain ⟨-, -, -, -, -, -, -, -, hri', hro'⟩ := h'
    have hJi : Function.Injective J := fun x y hxy => by
      rw [hJ x, hJ y] at hxy
      have h2 := Total.toInf_injective hxy
      exact hinj (Prod.ext (congrArg Prod.fst h2 :) (congrArg (fun t => t.2.1) h2 :))
    refine ⟨e, rfl, hJi.image_injective ?_, hJi.image_injective ?_⟩
    · rw [← range_comp, ← range_comp, hri]
      exact hri'
    · rw [← range_comp, ← range_comp, hro]
      exact hro'
  · rintro ⟨φ, rfl, hin, hout⟩
    obtain ⟨hc, r, J₀, hsm, hinj, himm, hJ, hr, hri, hro⟩ := h
    refine ⟨hc, r, J₀ ∘ φ, hsm.comp φ.contMDiff, hinj.comp φ.injective, fun x => ?_,
      fun x => hJ (φ x), (φ.surjective.range_comp J).trans hr, ?_, ?_⟩
    · have hd : mfderiv (𝓡∂ (k + 1)) 𝓘(ℝ, (Fin r → ℝ) × (Fin d → ℝ)) (J₀ ∘ φ) x =
          (mfderiv (𝓡∂ (k + 1)) 𝓘(ℝ, (Fin r → ℝ) × (Fin d → ℝ)) J₀ (φ x)).comp
            (mfderiv (𝓡∂ (k + 1)) (𝓡∂ (k + 1)) φ x) :=
        mfderiv_comp x ((hsm.mdifferentiable (by simp)) (φ x))
          ((φ.contMDiff.mdifferentiable (by simp)) x)
      rw [hd]
      have hφ : Function.Injective (mfderiv (𝓡∂ (k + 1)) (𝓡∂ (k + 1)) φ x) := by
        rw [← Diffeomorph.mfderivToContinuousLinearEquiv_coe φ (by simp)]
        exact ContinuousLinearEquiv.injective _
      exact (himm (φ x)).comp hφ
    · rw [← hri, Function.comp_assoc, range_comp J, hin, ← range_comp]
    · rw [← hro, Function.comp_assoc, range_comp J, hout, ← range_comp]

end

variable {K : (Fin (1 + 0) → SimplexCategory)ᵒᵖ}
  {q : (((PBordGamma (1 + k) (1 + 0)).obj (1 : ℕ)).obj K) _⦋0⦌} {u v : ℝ}

/-- The fibre over a cutting point is a closed manifold. -/
theorem exists_isStablyPlaced {j : Fin ((K.unop 0).len + 1)} (h : u ∈ cutInterval q 0 j) :
    ∃ (M : Unoriented.BordismB.ClosedManifold k) (a : M.carrier → ℕ → ℝ),
      IsStablyPlaced (levelFibre u (ExtSimplex.vertex 0) (total q 0)) a := by
  obtain ⟨r, hr⟩ := q.2.1
  obtain ⟨σ, hI, hM⟩ := hr 0
  have h1 := σ.exists_isStablyPlaced (c := u) (s := ExtSimplex.vertex 0) (hI ▸ h.2)
    (hI ▸ ⟨j, h.1.1, h.1.2⟩)
  rwa [hM] at h1

/-- **The part of a vertex between two cuts is a bordism**, from the fibre over the first to the
fibre over the second, unique up to diffeomorphisms that respect both ends and commute with the
embeddings. -/
theorem exists_isEmbeddedBordism (h : u < v ∧ ∃ j j', j ≤ j' ∧ u ∈ cutInterval q 0 j ∧
    v ∈ cutInterval q 0 j') :
    ∃ (M N : Unoriented.BordismB.ClosedManifold k) (W : Unoriented.BordismB M N)
      (J : W.carrier → TotalInf (1 + 0) 0), IsEmbeddedBordism q 0 u v W J ∧
        ∀ (M' N' : Unoriented.BordismB.ClosedManifold k) (W' : Unoriented.BordismB M' N')
          (J' : W'.carrier → TotalInf (1 + 0) 0), IsEmbeddedBordism q 0 u v W' J' ↔
            ∃ e : W'.carrier ≃ₘ^∞⟮𝓡∂ (k + 1), 𝓡∂ (k + 1)⟯ W.carrier, J' = J ∘ e ∧
              range (e ∘ W'.inEnd) = range W.inEnd ∧ range (e ∘ W'.outEnd) = range W.outEnd := by
  obtain ⟨huv, j, j', hjj', hu, hv⟩ := id h
  obtain ⟨M, a, ha⟩ := exists_isStablyPlaced hu
  obtain ⟨N, b, hb⟩ := exists_isStablyPlaced hv
  have hf : ∃ f : M ⟶ N,
      IsStableSlab (heightSlab u v (ExtSimplex.vertex 0) (total q 0)) a b f := by
    obtain ⟨r, hr⟩ := q.2.1
    obtain ⟨σ, hI, hM⟩ := hr 0
    have hu' : (σ.I 0).IsCut u (ExtSimplex.vertex 0) := hI ▸ ⟨j, hu.1.1, hu.1.2⟩
    have hv' : (σ.I 0).IsCut v (ExtSimplex.vertex 0) := hI ▸ ⟨j', hv.1.1, hv.1.2⟩
    rw [show total q 0 = _ from hM.symm] at ha hb ⊢
    refine σ.exists_isStableSlab (h := fun t => (v - u) * t + u) (by fun_prop) contDiff_const
      (fun t ht => ⟨?_, ?_⟩) (fun t ht => ?_) (by rwa [mul_zero, zero_add])
      (by rwa [mul_one, sub_add_cancel])
    · have := (hI ▸ hu.2.1 : (σ.I 0).a 0 (ExtSimplex.vertex 0) < u)
      nlinarith [ht.1]
    · have := (hI ▸ hv.2.2 : v < (σ.I 0).b (Fin.last _) (ExtSimplex.vertex 0))
      nlinarith [ht.2]
    · have hd : HasDerivAt (fun t => (v - u) * t + u) (v - u) t := by
        simpa using ((hasDerivAt_id t).const_mul (v - u)).add_const u
      rcases ht.1.eq_or_lt with rfl | h0
      · exact Or.inl (by rwa [mul_zero, zero_add])
      rcases ht.2.eq_or_lt with rfl | h1
      · exact Or.inl (by rwa [mul_one, sub_add_cancel])
      refine Or.inr ⟨⟨h0, h1⟩, ?_, by simp⟩
      rw [fderiv_apply_one_eq_deriv, hd.deriv]
      exact (sub_pos.2 huv).ne'
  obtain ⟨f, hf⟩ := hf
  obtain ⟨W, J, hJ, -⟩ := hf.exists_isEmbeddedBordism h ha hb
  exact ⟨M, N, W, J, hJ, fun _ _ => hJ.iff_exists_diffeomorph⟩

end PBordGamma

end HigherBord
