/-
Isotopies of the plane and the classes of mapping cylinders in planar models.
-/
import Canon.Bordism.TwoDim
import Canon.Lemmas.Bordism.DehnTwistClass

/-!
# Planar isotopies and classes of mapping cylinders

Two isomorphisms of a bordism which, in a planar model, are the two ends of an isotopy of the
plane that fixes the complement of the model and the collars near the boundary have equal classes
of mapping cylinders.

## Main results

* `BordismB.IsPlanarEmbedding.ofDiffeo_eq_of_isotopy`: the equality of the classes.
-/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace BordismB

open TwoBordism (Class)

variable {M N : ClosedOrientedManifold 1} {S : BordismB M N} {ι : S.carrier → ℂ}

/-- The two ends of an isotopy of the plane which fixes every point outside a planar model and
the collars near the boundary give equal classes of mapping cylinders. -/
theorem IsPlanarEmbedding.ofDiffeo_eq_of_isotopy (hι : S.IsPlanarEmbedding ι)
    {p q : CollarDiffeo S S} {K K' : ℝ × ℂ → ℂ} (hK : ContDiff ℝ ∞ K) (hK' : ContDiff ℝ ∞ K')
    (hinv : ∀ s z, K' (s, K (s, z)) = z ∧ K (s, K' (s, z)) = z)
    (h0 : ∀ x, ι (p x) = K (0, ι x)) (h1 : ∀ x, ι (q x) = K (1, ι x))
    (hcompl : ∀ s z, z ∉ range ι → K (s, z) = z) {ε : ℝ} (hε : 0 < ε)
    (hin : ∀ s t x, Manifold.halfLineCoord t < ε →
      K (s, ι (S.inCollar (t, x))) = ι (S.inCollar (t, x)))
    (hout : ∀ s t x, Manifold.halfLineCoord t < ε →
      K (s, ι (S.outCollar (t, x))) = ι (S.outCollar (t, x))) :
    Class.ofDiffeo q = Class.ofDiffeo p := by
  refine Class.ofDiffeo_eq_of_symm_trans ?_
  let ρ : ℝ → ℝ := fun v => Real.smoothTransition (3 * v - 1)
  let G : ℝ × ℂ → ℂ := fun z => K (0, K' (ρ z.1, z.2))
  let G' : ℝ × ℂ → ℂ := fun z => K (ρ z.1, K' (0, z.2))
  have hfix : ∀ {z}, (∀ s, K (s, z) = z) → ∀ s, K' (s, z) = z := fun {z} h s =>
    (congrArg (fun w => K' (s, w)) (h s)).symm.trans (hinv s z).1
  have hmap : ∀ {F : ℂ → ℂ}, Function.Injective F → (∀ z, z ∉ range ι → F z = z) →
      ∀ x, ∃ y, ι y = F (ι x) := fun {F} hF h x => by
    by_contra hne
    have e : F (F (ι x)) = F (ι x) := h _ fun ⟨y, hy⟩ => hne ⟨y, hy⟩
    exact hne ⟨x, (hF e).symm⟩
  have hKinj : ∀ s, Function.Injective fun z => K (s, z) := fun s a b h =>
    (hinv s a).1.symm.trans ((congrArg (fun w => K' (s, w)) h).trans (hinv s b).1)
  have hK'inj : ∀ s, Function.Injective fun z => K' (s, z) := fun s a b h =>
    (hinv s a).2.symm.trans ((congrArg (fun w => K (s, w)) h).trans (hinv s b).2)
  have hG : ∀ (v : Icc (0 : ℝ) 1) x, ∃ y, ι y = G ((v : ℝ), ι x) := fun v x =>
    hmap (F := fun z => G ((v : ℝ), z)) ((hKinj 0).comp (hK'inj (ρ (v : ℝ))))
      (fun z hz => by simp only [G, hfix (fun s => hcompl s z hz), hcompl _ z hz]) x
  have hG' : ∀ (v : Icc (0 : ℝ) 1) x, ∃ y, ι y = G' ((v : ℝ), ι x) := fun v x =>
    hmap (F := fun z => G' ((v : ℝ), z)) ((hKinj (ρ (v : ℝ))).comp (hK'inj 0))
      (fun z hz => by simp only [G', hfix (fun s => hcompl s z hz), hcompl _ z hz]) x
  choose L hL using hG
  choose L' hL' using hG'
  have hρ : ContDiff ℝ ∞ ρ :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hGc : ContDiff ℝ ∞ G := hK.comp (contDiff_const.prodMk
    (hK'.comp ((hρ.comp contDiff_fst).prodMk contDiff_snd)))
  have hGc' : ContDiff ℝ ∞ G' := hK.comp ((hρ.comp contDiff_fst).prodMk
    (hK'.comp (contDiff_const.prodMk contDiff_snd)))
  have hlift : ∀ {F : ℝ × ℂ → ℂ}, ContDiff ℝ ∞ F →
      ∀ {l : Icc (0 : ℝ) 1 → S.carrier → S.carrier}, (∀ v x, ι (l v x) = F ((v : ℝ), ι x)) →
        ContMDiff ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ∞
          fun z : Icc (0 : ℝ) 1 × S.carrier => (z.1, l z.1 z.2) := fun {F} hF {l} hl => by
    refine contMDiff_fst.prodMk fun z => hι.2.2.1 _ _ z ?_
    have e : (ι ∘ fun z : Icc (0 : ℝ) 1 × S.carrier => l z.1 z.2) =
        fun z => F ((z.1 : ℝ), ι z.2) := funext fun z => hl _ _
    rw [e]
    exact (hF.comp_contMDiff ((contMDiff_subtypeVal_Icc.comp contMDiff_fst).prodMk_space
      (hι.2.1.comp contMDiff_snd))).contMDiffAt
  let Ψ : (Icc (0 : ℝ) 1 × S.carrier) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (1 + 1)), (𝓡∂ 1).prod (𝓡∂ (1 + 1))⟯
      (Icc (0 : ℝ) 1 × S.carrier) :=
    { toFun := fun z => (z.1, L z.1 z.2)
      invFun := fun z => (z.1, L' z.1 z.2)
      left_inv := fun z => Prod.ext rfl (hι.1 (by
        rw [hL', hL]
        simp only [G, G', (hinv _ _).1, (hinv _ _).2]))
      right_inv := fun z => Prod.ext rfl (hι.1 (by
        rw [hL, hL']
        simp only [G, G', (hinv _ _).1, (hinv _ _).2]))
      contMDiff_toFun := hlift hGc hL
      contMDiff_invFun := hlift hGc' hL' }
  have hval : ∀ (v : Icc (0 : ℝ) 1) x y, ι y = G ((v : ℝ), ι x) → Ψ (v, x) = (v, y) :=
    fun v x y h => Prod.ext rfl (hι.1 ((hL v x).trans h.symm))
  have hlow : ∀ (v : Icc (0 : ℝ) 1) x, (v : ℝ) ≤ 1 / 3 → Ψ (v, x) = (v, x) := fun v x hv => by
    refine hval v x x ?_
    simp only [G, ρ, Real.smoothTransition.zero_of_nonpos (show 3 * (v : ℝ) - 1 ≤ 0 by linarith),
      (hinv _ _).2]
  have hhigh : ∀ (v : Icc (0 : ℝ) 1) x, 2 / 3 ≤ (v : ℝ) →
      Ψ (v, x) = (v, (p.symm.trans q).symm x) := fun v x hv => by
    refine hval v x _ ?_
    have e : ι x = ι (q (q.symm x)) := congrArg ι (q.apply_symm_apply x).symm
    rw [h1] at e
    simp only [G, ρ, Real.smoothTransition.one_of_one_le
      (show 1 ≤ 3 * (v : ℝ) - 1 by linarith)]
    rw [e, (hinv _ _).1, ← h0]
    rfl
  have hkeep : ∀ (v : Icc (0 : ℝ) 1) x, (∀ s, K (s, ι x) = ι x) → Ψ (v, x) = (v, x) :=
    fun v x h => hval v x x (by simp only [G, hfix h, h])
  rw [← Class.ofDiffeo_refl]
  refine Class.ofDiffeo_eq_of_forget (Eq.symm
    (Unoriented.BordismB.TwoBordism.Class.mk_eq_mk_iff.2
      ⟨Ψ, min ε 1, lt_min hε one_pos, fun z hz => ?_, fun z hz => ?_, fun z hz => ?_,
        fun z hz => ?_⟩))
  · refine hlow _ _ ((cylinderInCollar_fst z).le.trans ?_)
    have h0 := Manifold.halfLineCoord_nonneg z.1
    have : Manifold.halfLineCoord z.1 < 1 := hz.trans_le (min_le_right _ _)
    unfold collarProfile
    rw [div_le_iff₀ (by linarith)]
    linarith
  · refine hhigh _ _ (le_trans ?_ (cylinderOutCollar_fst z).ge)
    have h0 := Manifold.halfLineCoord_nonneg z.1
    have : Manifold.halfLineCoord z.1 < 1 := hz.trans_le (min_le_right _ _)
    have h : collarProfile (Manifold.halfLineCoord z.1) ≤ 1 / 3 := by
      unfold collarProfile
      rw [div_le_iff₀ (by linarith)]
      linarith
    linarith
  · have key : ∀ (v : Icc (0 : ℝ) 1) y, Ψ (v, S.inCollar (z.1, y)) = (v, S.inCollar (z.1, y)) :=
      fun v y => hkeep v _ fun s => hin s _ y (hz.trans_le (min_le_left _ _))
    exact key _ _
  · have key : ∀ (v : Icc (0 : ℝ) 1) y,
        Ψ (v, S.outCollar (z.1, y)) = (v, S.outCollar (z.1, y)) :=
      fun v y => hkeep v _ fun s => hout s _ y (hz.trans_le (min_le_left _ _))
    exact key _ _

end BordismB
