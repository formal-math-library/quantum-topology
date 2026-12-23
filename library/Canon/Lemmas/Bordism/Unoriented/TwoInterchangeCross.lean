/-
The two-sided collar of the common side of two stacked horizontal gluings, at the points where
the four pieces meet.
-/
import Canon.Lemmas.Bordism.Unoriented.TwoGluingUnique
import Canon.Lemmas.Bordism.Unoriented.TwoFacesNear

/-!
# The crossing of a vertical and a horizontal seam

Let `X₁` be a horizontal gluing of `W₁` and `W₁'`, let `X₂` be a horizontal gluing of `W₂` and
`W₂'`, and let `Z` be a vertical gluing of `X₁` and `X₂`.  Let `Y` be a vertical gluing of `W₁`
and `W₂`, and `Y'` one of `W₁'` and `W₂'`, and let `e : Y → Z` and `e' : Y' → Z` be the maps
which are the inclusions of the four pieces.  Over a point `y` of the middle object `N`, the
four pieces meet in one point of `Z`, where the vertical seam crosses the horizontal one.  This
file shows that the two-sided collar of the common side of `Y` and `Y'`, made of the collars of
the sides over `N`, is a local diffeomorphism at this point.

## Main results

* `Unoriented.BordismB.TwoBordism.isLocalDiffeomorphAt_horizontalBicollar_crossing`
-/

open scoped Manifold ContDiff Topology
open Set Function Manifold

namespace Unoriented

noncomputable section

namespace BordismB

namespace TwoBordism

variable {m : ℕ} {M N P : ClosedManifold m} {k₁ k₂ : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1}
  {S T U : BordismB M N} {S' T' U' : BordismB N P} {A B C : BordismB M P}
  {a₁ : S.carrier → A.carrier} {a₂ : S'.carrier → A.carrier}
  {b₁ : T.carrier → B.carrier} {b₂ : T'.carrier → B.carrier}
  {c₁ : U.carrier → C.carrier} {c₂ : U'.carrier → C.carrier}
  {W₁ : TwoBordism S T} {W₂ : TwoBordism T U} {W₁' : TwoBordism S' T'} {W₂' : TwoBordism T' U'}
  {X₁ : TwoBordism A B} {X₂ : TwoBordism B C} {Y : TwoBordism S U} {Y' : TwoBordism S' U'}
  {Z : TwoBordism A C}
  {h₁ : W₁.carrier → X₁.carrier} {h₁' : W₁'.carrier → X₁.carrier}
  {h₂ : W₂.carrier → X₂.carrier} {h₂' : W₂'.carrier → X₂.carrier}
  {v₁ : W₁.carrier → Y.carrier} {v₂ : W₂.carrier → Y.carrier}
  {v₁' : W₁'.carrier → Y'.carrier} {v₂' : W₂'.carrier → Y'.carrier}
  {z₁ : X₁.carrier → Z.carrier} {z₂ : X₂.carrier → Z.carrier}
  {e : Y.carrier → Z.carrier} {e' : Y'.carrier → Z.carrier}

/-- The points of the half line with coordinates `t` and `-t` have small coordinate when `t` is
small. -/
theorem halfLineMk_coord_lt_of_mem_Ioo {δ t : ℝ} (ht : t ∈ Ioo (-δ) δ) :
    (halfLineMk t).1 0 < δ ∧ (halfLineMk (-t)).1 0 < δ := by
  have hδ : 0 < δ := by linarith [ht.1, ht.2]
  rw [halfLineMk_coord_eq, halfLineMk_coord_eq]
  exact ⟨max_lt ht.2 hδ, max_lt (by linarith [ht.1]) hδ⟩

/-- **The crossing of the seams.**  Over a point `y` of the middle object, where the four pieces
of two stacked horizontal gluings meet, the two-sided collar of the common side of the two
vertical gluings `Y` and `Y'` is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_horizontalBicollar_crossing
    (hX₁ : IsHGluing W₁ W₁' X₁ a₁ a₂ b₁ b₂ h₁ h₁')
    (hX₂ : IsHGluing W₂ W₂' X₂ b₁ b₂ c₁ c₂ h₂ h₂')
    (hY : IsVGluing k₁ k₂ W₁ W₂ Y v₁ v₂) (hY' : IsVGluing k₁ k₂ W₁' W₂' Y' v₁' v₂')
    (hZ : IsVGluing k₁ k₂ X₁ X₂ Z z₁ z₂)
    (he₁ : ∀ w, e (v₁ w) = z₁ (h₁ w)) (he₂ : ∀ w, e (v₂ w) = z₂ (h₂ w))
    (he₁' : ∀ w, e' (v₁' w) = z₁ (h₁' w)) (he₂' : ∀ w, e' (v₂' w) = z₂ (h₂' w))
    (y : N.carrier) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞
      (horizontalBicollar Y Y' e e')
      (0, cylinderMap N k₁ ((BordismB.cylinder N).outCollar (halfLineMk 0, y))) := by
  -- the clauses of the five gluings which are used
  obtain ⟨⟨-, hB⟩, -, -, -, -, -, -, ⟨ε₁, hε₁, -, -, htgt₁, htgt₁'⟩, -, -⟩ := hX₁
  obtain ⟨-, -, -, -, -, -, -, ⟨ε₂, hε₂, hsrc₂, hsrc₂', -, -⟩, -, -⟩ := hX₂
  obtain ⟨-, -, -, -, -, -, -, -, -, hkN, εY, hεY, -, -, hout₁, hout₂⟩ := hY
  obtain ⟨-, -, -, -, -, -, -, -, -, -, εY', hεY', hin₁', hin₂', -, -⟩ := hY'
  have hbiZ := hZ.2.2.2.2.2.1
  -- the corners of the four pieces over `N`
  obtain ⟨δ₁, hδ₁, hW₁⟩ := W₁.exists_targetCollar_outCollar
  obtain ⟨δ₁', hδ₁', hW₁'⟩ := W₁'.exists_targetCollar_inCollar
  obtain ⟨δ₂, hδ₂, hW₂⟩ := W₂.exists_sourceCollar_outCollar
  obtain ⟨δ₂', hδ₂', hW₂'⟩ := W₂'.exists_sourceCollar_inCollar
  -- the bicollars of the seam of the side over `N` and of the seam of the middle bordism
  set cb : ℝ × N.carrier → (BordismB.cylinder N).carrier :=
    bicollar (BordismB.cylinder N) (BordismB.cylinder N) (cylinderMap N k₁) (cylinderMap N k₂)
    with hcb
  set bb : ℝ × N.carrier → B.carrier := bicollar T T' b₁ b₂ with hbb
  have hcb0 : cb (0, y) = cylinderMap N k₁ ((BordismB.cylinder N).outCollar (halfLineMk 0, y)) := by
    simp [hcb, bicollar]
  -- exchanging the two real coordinates
  let σ : (ℝ × ℝ × N.carrier) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡 m)),
      𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡 m))⟯ (ℝ × ℝ × N.carrier) :=
    { toEquiv := ⟨fun u => (u.2.1, u.1, u.2.2), fun u => (u.2.1, u.1, u.2.2), fun _ => rfl,
        fun _ => rfl⟩
      contMDiff_toFun := (contMDiff_fst.comp contMDiff_snd).prodMk
        (contMDiff_fst.prodMk (contMDiff_snd.comp contMDiff_snd))
      contMDiff_invFun := (contMDiff_fst.comp contMDiff_snd).prodMk
        (contMDiff_fst.prodMk (contMDiff_snd.comp contMDiff_snd)) }
  -- the two local diffeomorphisms to compare
  have hj : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡 m)))
      (𝓘(ℝ, ℝ).prod (𝓡∂ (m + 1))) ∞ (fun u : ℝ × ℝ × N.carrier => (u.1, cb u.2))
      ((0 : ℝ), ((0 : ℝ), y)) :=
    IsLocalDiffeomorphAt.prodMap ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph 0)
      (hkN.isLocalDiffeomorphAt_bicollar y)
  have hj' : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡 m)))
      ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞
      (fun u : ℝ × ℝ × N.carrier => verticalBicollar X₁ X₂ z₁ z₂ (u.2.1, bb (u.1, u.2.2)))
      ((0 : ℝ), ((0 : ℝ), y)) := by
    have h2 : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡 m)))
        (𝓘(ℝ, ℝ).prod (𝓡∂ (m + 1))) ∞ (fun u : ℝ × ℝ × N.carrier => (u.1, bb u.2))
        ((0 : ℝ), ((0 : ℝ), y)) :=
      IsLocalDiffeomorphAt.prodMap ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph 0)
        (hB.isLocalDiffeomorphAt_bicollar y)
    exact IsLocalDiffeomorphAt.comp _ _
      (IsLocalDiffeomorphAt.comp _ _ (σ.isLocalDiffeomorph ((0 : ℝ), ((0 : ℝ), y))) h2)
      (hbiZ (bb (0, y)))
  -- near the crossing the two-sided collar of the side is the one of the middle bordism
  have hev : ∀ δ : ℝ, 0 < δ → ∀ᶠ u : ℝ × ℝ × N.carrier in 𝓝 ((0 : ℝ), ((0 : ℝ), y)),
      u.1 ∈ Ioo (-δ) δ ∧ u.2.1 ∈ Ioo (-δ) δ := fun δ hδ =>
    (continuous_fst.continuousAt.eventually (Ioo_mem_nhds (by simpa using hδ) hδ)).and
      ((continuous_fst.comp continuous_snd).continuousAt.eventually
        (Ioo_mem_nhds (by simpa using hδ) hδ))
  have h : ∀ᶠ u : ℝ × ℝ × N.carrier in 𝓝 ((0 : ℝ), ((0 : ℝ), y)),
      horizontalBicollar Y Y' e e' (u.1, cb u.2) =
        verticalBicollar X₁ X₂ z₁ z₂ (u.2.1, bb (u.1, u.2.2)) := by
    filter_upwards [hev εY hεY, hev εY' hεY', hev ε₁ hε₁, hev ε₂ hε₂, hev δ₁ hδ₁, hev δ₁' hδ₁',
      hev δ₂ hδ₂, hev δ₂' hδ₂'] with u uY uY' u1 u2 d1 d1' d2 d2'
    obtain ⟨s, r, y'⟩ := u
    by_cases hs : s ≤ 0 <;> by_cases hr : r ≤ 0 <;>
      simp only [horizontalBicollar, verticalBicollar, hcb, hbb, bicollar, hs, hr, if_true,
        if_false]
    · rw [← hout₁ (halfLineMk (-s), _) (halfLineMk_coord_lt_of_mem_Ioo uY.1).2, he₁,
        ← hW₁ _ _ y' (halfLineMk_coord_lt_of_mem_Ioo d1.2).2
          (halfLineMk_coord_lt_of_mem_Ioo d1.1).2,
        htgt₁ (halfLineMk (-r), _) (halfLineMk_coord_lt_of_mem_Ioo u1.2).2]
    · rw [← hout₂ (halfLineMk (-s), _) (halfLineMk_coord_lt_of_mem_Ioo uY.1).2, he₂,
        ← hW₂ _ _ y' (halfLineMk_coord_lt_of_mem_Ioo d2.2).1
          (halfLineMk_coord_lt_of_mem_Ioo d2.1).2,
        hsrc₂ (halfLineMk r, _) (halfLineMk_coord_lt_of_mem_Ioo u2.2).1]
    · rw [← hin₁' (halfLineMk s, _) (halfLineMk_coord_lt_of_mem_Ioo uY'.1).1, he₁',
        ← hW₁' _ _ y' (halfLineMk_coord_lt_of_mem_Ioo d1'.2).2
          (halfLineMk_coord_lt_of_mem_Ioo d1'.1).1,
        htgt₁' (halfLineMk (-r), _) (halfLineMk_coord_lt_of_mem_Ioo u1.2).2]
    · rw [← hin₂' (halfLineMk s, _) (halfLineMk_coord_lt_of_mem_Ioo uY'.1).1, he₂',
        ← hW₂' _ _ y' (halfLineMk_coord_lt_of_mem_Ioo d2'.2).1
          (halfLineMk_coord_lt_of_mem_Ioo d2'.1).1,
        hsrc₂' (halfLineMk r, _) (halfLineMk_coord_lt_of_mem_Ioo u2.2).1]
  have key := Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq
    (ψ := horizontalBicollar Y Y' e e') hj hj' h
  rw [← hcb0]
  exact key

end TwoBordism

end BordismB

end

end Unoriented
