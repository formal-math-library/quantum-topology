/-
The bordism of a diffeomorphism, by its two ends alone.
-/
import Canon.Lemmas.Bordism.CollarUnique
import Canon.Lemmas.Bordism.ProductLines

/-!
# The bordism of a diffeomorphism by its two ends

The collars of the product `[0, 1] × M` do not matter: up to equivalence the bordism of a
diffeomorphism `f : M → N` is any bordism diffeomorphic to `[0, 1] × M` whose end `{0} × M` is
identified with `M` by the identity and whose end `{1} × M` is identified with `N` by `f`.

## Main result

* `BordismB.exists_isProduct_equiv_iff`
-/

open scoped Manifold ContDiff

noncomputable section

namespace BordismB

variable {m : ℕ} {M N : ClosedOrientedManifold m}

/-- The two ends of the product `[0, 1] × M` are the identity and `f`. -/
theorem IsProduct.ends {S : BordismB M N} {f : M.carrier → N.carrier}
    {c : (Set.Icc (0 : ℝ) 1 × M.carrier) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡 m), 𝓡∂ (m + 1)⟯ S.carrier}
    (h : IsProduct S f c) (x : M.carrier) :
    S.inCollar (Manifold.halfLineMk 0, x) = c (0, x) ∧
      S.outCollar (Manifold.halfLineMk 0, f x) = c (1, x) := by
  have h0 : (Manifold.halfLineMk 0).1 0 = 0 := Manifold.halfLineCoord_mk_of_nonneg le_rfl
  exact ⟨h.2.1 _ x 0 (by simp [h0]), h.2.2 _ x 1 (by simp [h0])⟩

/-- **The bordism of a diffeomorphism** `f : M → N` is, up to equivalence, any bordism
diffeomorphic to `[0, 1] × M` whose two ends are identified by the identity and by `f`, whatever its
collars are. -/
theorem exists_isProduct_equiv_iff {S : BordismB M N} {f : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier}
    (hf : M.orientation.Preserves N.orientation f) :
    (∃ T c, IsProduct T f c ∧ S.Equiv T) ↔
      ∃ c : (Set.Icc (0 : ℝ) 1 × M.carrier) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡 m), 𝓡∂ (m + 1)⟯ S.carrier,
        ((Manifold.Orientation.icc 0 1).prod M.orientation).Preserves S.orientation c ∧
        (∀ x, c (0, x) = S.inCollar (Manifold.halfLineMk 0, x)) ∧
        ∀ x, c (1, x) = S.outCollar (Manifold.halfLineMk 0, f x) := by
  constructor
  · rintro ⟨T, c, h, hST⟩
    obtain ⟨ψ, hψ, hin, hout⟩ := equiv_iff_exists_boundary.1 hST.symm
    exact ⟨c.trans ψ, h.1.diffeomorph_trans hψ,
      fun x => (congrArg ψ (h.ends x).1.symm).trans (hin x),
      fun x => (congrArg ψ (h.ends x).2.symm).trans (hout (f x))⟩
  · rintro ⟨c, hc, hin, hout⟩
    obtain ⟨T, c₀, h⟩ : ∃ T c₀, IsProduct T f c₀ := ⟨_, _, isProduct_ofDiffeoChart f hf⟩
    refine ⟨T, c₀, h, (equiv_of_boundary (c₀.symm.trans c)
      (h.1.diffeomorph_symm.diffeomorph_trans hc) (fun x => ?_) fun y => ?_).symm⟩
    · rw [(h.ends x).1, ← hin]
      exact congrArg c (c₀.symm_apply_apply _)
    · obtain ⟨x, rfl⟩ : ∃ x, f x = y := f.surjective y
      rw [(h.ends x).2, ← hout]
      exact congrArg c (c₀.symm_apply_apply _)

end BordismB
