/-
Smooth families of isomorphisms of bordisms and the classes of their mapping cylinders.
-/
import Canon.Lemmas.Bordism.Oriented.TwoClassForget

/-!
# Isotopic isomorphisms of bordisms

Two isomorphisms of bordisms which are joined by a smooth family of diffeomorphisms, all of them
equal to the collars near the two ends, have equal classes of mapping cylinders: the track of the
family, slowed down near the two faces, is the equivalence.  For planar models this is
`BordismB.IsPlanarEmbedding.ofDiffeo_eq_of_isotopy`; here the bordisms are arbitrary.

## Main results

* `BordismPresentation.Model.ofDiffeo_eq_of_smoothFamily`: the equality of the classes.
-/

open Set Filter BordismB
open scoped Manifold ContDiff Topology

noncomputable section

namespace BordismPresentation.Model

open TwoBordism (Class)

variable {m : ℕ} {M N : ClosedOrientedManifold m} {S T : BordismB M N}

/-- Two isomorphisms of bordisms `p`, `q` joined by a smooth family `H` with smooth inverse family
`H'`, each member of which carries the collars to the collars near the ends, have the same class
of mapping cylinders. -/
theorem ofDiffeo_eq_of_smoothFamily {p q : CollarDiffeo S T}
    {H : ℝ × S.carrier → T.carrier} {H' : ℝ × T.carrier → S.carrier}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ (m + 1))) (𝓡∂ (m + 1)) ∞ H)
    (hH' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ (m + 1))) (𝓡∂ (m + 1)) ∞ H')
    (hleft : ∀ s x, H' (s, H (s, x)) = x) (hright : ∀ s y, H (s, H' (s, y)) = y)
    (h0 : ∀ x, H (0, x) = p x) (h1 : ∀ x, H (1, x) = q x) {ε : ℝ} (hε : 0 < ε)
    (hin : ∀ s (z : EuclideanHalfSpace 1 × M.carrier), z.1.1 0 < ε →
      H (s, S.inCollar z) = T.inCollar z)
    (hout : ∀ s (z : EuclideanHalfSpace 1 × N.carrier), z.1.1 0 < ε →
      H (s, S.outCollar z) = T.outCollar z) :
    Class.ofDiffeo q = Class.ofDiffeo p := by
  refine Class.ofDiffeo_eq_of_symm_trans ?_
  let ρ : ℝ → ℝ := fun v => Real.smoothTransition (3 * v - 1)
  have hρ : ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ fun v : Icc (0 : ℝ) 1 => ρ v :=
    (Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const)).contMDiff.comp
      contMDiff_subtypeVal_Icc
  have hfst : ContMDiff ((𝓡∂ 1).prod (𝓡∂ (m + 1))) 𝓘(ℝ, ℝ) ∞
      fun z : Icc (0 : ℝ) 1 × T.carrier => ρ z.1 := hρ.comp contMDiff_fst
  let Ψ : (Icc (0 : ℝ) 1 × T.carrier) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (m + 1)), (𝓡∂ 1).prod (𝓡∂ (m + 1))⟯
      (Icc (0 : ℝ) 1 × T.carrier) :=
    { toFun := fun z => (z.1, H (0, H' (ρ z.1, z.2)))
      invFun := fun z => (z.1, H (ρ z.1, H' (0, z.2)))
      left_inv := fun z => Prod.ext rfl (by simp only [hleft, hright])
      right_inv := fun z => Prod.ext rfl (by simp only [hleft, hright])
      contMDiff_toFun := contMDiff_fst.prodMk
        (hH.comp (contMDiff_const.prodMk (hH'.comp (hfst.prodMk contMDiff_snd))))
      contMDiff_invFun := contMDiff_fst.prodMk
        (hH.comp (hfst.prodMk (hH'.comp (contMDiff_const.prodMk contMDiff_snd)))) }
  have hlow : ∀ (v : Icc (0 : ℝ) 1) y, (v : ℝ) ≤ 1 / 3 → Ψ (v, y) = (v, y) := fun v y hv => by
    refine Prod.ext rfl ?_
    show H (0, H' (ρ v, y)) = y
    rw [show ρ v = 0 from Real.smoothTransition.zero_of_nonpos (by linarith), hright]
  have hhigh : ∀ (v : Icc (0 : ℝ) 1) y, 2 / 3 ≤ (v : ℝ) →
      Ψ (v, y) = (v, (p.symm.trans q).symm y) := fun v y hv => by
    refine Prod.ext rfl ?_
    show H (0, H' (ρ v, y)) = p (q.symm y)
    rw [show ρ v = 1 from Real.smoothTransition.one_of_one_le (by linarith)]
    conv_lhs => rw [← q.apply_symm_apply y, ← h1, hleft]
    rw [h0]
  have hkeep : ∀ (v : Icc (0 : ℝ) 1) x y, (∀ s, H (s, x) = y) → Ψ (v, y) = (v, y) :=
    fun v x y h => by
      refine Prod.ext rfl ?_
      show H (0, H' (ρ v, y)) = y
      conv_lhs => rw [← h (ρ v), hleft, h 0]
  have hprofile : ∀ t : EuclideanHalfSpace 1, t.1 0 < min ε 1 →
      collarProfile (Manifold.halfLineCoord t) ≤ 1 / 3 := fun t ht => by
    have h0 := Manifold.halfLineCoord_nonneg t
    have : Manifold.halfLineCoord t < 1 := ht.trans_le (min_le_right _ _)
    unfold collarProfile
    rw [div_le_iff₀ (by linarith)]
    linarith
  rw [← Class.ofDiffeo_refl]
  refine Class.ofDiffeo_eq_of_forget (Eq.symm
    (Unoriented.BordismB.TwoBordism.Class.mk_eq_mk_iff.2
      ⟨Ψ, min ε 1, lt_min hε one_pos, fun z hz => ?_, fun z hz => ?_, fun z hz => ?_,
        fun z hz => ?_⟩))
  · exact hlow _ _ ((cylinderInCollar_fst z).le.trans (hprofile _ hz))
  · refine hhigh _ _ (le_trans ?_ (cylinderOutCollar_fst z).ge)
    linarith [hprofile _ hz]
  · have key : ∀ (v : Icc (0 : ℝ) 1) y, Ψ (v, T.inCollar (z.1, y)) = (v, T.inCollar (z.1, y)) :=
      fun v y => hkeep v _ _ fun s => hin s _ (hz.trans_le (min_le_left _ _))
    exact key _ _
  · have key : ∀ (v : Icc (0 : ℝ) 1) y,
        Ψ (v, T.outCollar (z.1, y)) = (v, T.outCollar (z.1, y)) :=
      fun v y => hkeep v _ _ fun s => hout s _ (hz.trans_le (min_le_left _ _))
    exact key _ _

end BordismPresentation.Model
