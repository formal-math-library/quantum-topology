/-
The collar of a side of a glued manifold with corners, made of the collars of the two pieces.
-/
import Canon.Lemmas.Bordism.Unoriented.TwoGluingUnique
import Canon.Lemmas.Bordism.Unoriented.GluingUnique
import Canon.Lemmas.Bordism.Unoriented.Boundary
import Canon.Lemmas.Bordism.SideCollar
import Canon.Lemmas.Manifold.HalfLineShrink
import Canon.Lemmas.Manifold.CircleExp

/-!
# The collar of a side of a glued manifold with corners

Two manifolds with corners `W₁` and `W₂` are glued along a common face `F` to a manifold `X`.
A face `E₁` of `W₁` and a face `E₂` of `W₂`, both adjacent to `F`, are glued at the same time,
along the end of `F` between them, to a face `E` of `X`.  This file builds the collar of `E` in
`X` out of the collars of `E₁` in `W₁` and of `E₂` in `W₂`.

The two collars fit together only near the corners, where they are compatible with the collars
of `F`.  So the half line is first shrunk into `[0, ε)` by `SmoothReparam.shrink ε`, which does
not change the collars near the faces.

## Main results

* `Unoriented.BordismB.exists_sideCollar_of_isGluing`: the collar exists; it is injective, a
  local diffeomorphism, and on each piece it is the collar of the piece after the shrinking of
  the half line.
-/

open scoped Manifold ContDiff
open Topology Set Function Manifold

noncomputable section

namespace Unoriented

namespace BordismB

variable {m : ℕ} {P₁ P P₂ : ClosedManifold m} {E₁ : BordismB P₁ P} {E₂ : BordismB P P₂}
  {E : BordismB P₁ P₂} {e₁ : E₁.carrier → E.carrier} {e₂ : E₂.carrier → E.carrier}
  {W₁ W₂ X F : Type} [TopologicalSpace W₁]
  [ChartedSpace (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace (m + 1))) W₁]
  [TopologicalSpace W₂]
  [ChartedSpace (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace (m + 1))) W₂]
  [TopologicalSpace X]
  [ChartedSpace (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace (m + 1))) X]
  [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace (m + 1)) F]
  {j₁ : W₁ → X} {j₂ : W₂ → X} {τ₁ : EuclideanHalfSpace 1 × F → W₁}
  {σ₂ : EuclideanHalfSpace 1 × F → W₂} {κ₁ : EuclideanHalfSpace 1 × E₁.carrier → W₁}
  {κ₂ : EuclideanHalfSpace 1 × E₂.carrier → W₂} {f : EuclideanHalfSpace 1 × P.carrier → F}
  {ε : ℝ}

/-- The collar of a glued side.  Let `j₁ : W₁ → X` and `j₂ : W₂ → X` glue `W₁` and `W₂` along a
face `F`, with collars `τ₁` in `W₁` and `σ₂` in `W₂` which make a smooth bicollar in `X`.  Let
`κ₁` be a collar in `W₁` of a bordism `E₁` and `κ₂` a collar in `W₂` of a bordism `E₂`, where
`e₁`, `e₂` present `E` as a gluing of `E₁` and `E₂` along `P`, and let `f` be a collar of `P` in
`F`.  Suppose that for `s, t < ε` the collars fit together at the corners,
`τ₁ (s, f (t, x)) = κ₁ (t, E₁.outCollar (s, x))` and
`σ₂ (s, f (t, x)) = κ₂ (t, E₂.inCollar (s, x))`, and that for `t < ε` the collars `κ₁` and `κ₂`
meet the face `F` only there.  Then some injective local diffeomorphism
`κ : [0, ∞) × E → X` is `j₁ ∘ κ₁` on `[0, ∞) × E₁` and `j₂ ∘ κ₂` on `[0, ∞) × E₂`, after the
half line is shrunk into `[0, ε)` by `SmoothReparam.shrink ε`. -/
theorem exists_sideCollar_of_isGluing (hE : IsGluing E₁ E₂ E e₁ e₂) (hε : 0 < ε)
    (hj₁ : Injective j₁) (hj₂ : Injective j₂)
    (hseam : ∀ w₁ w₂, j₁ w₁ = j₂ w₂ ↔ ∃ q : F,
      w₁ = τ₁ (halfLineMk 0, q) ∧ w₂ = σ₂ (halfLineMk 0, q))
    (hd₁ : ∀ w, w ∉ τ₁ '' {p | p.1.1 0 = 0} →
      IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ j₁ w)
    (hd₂ : ∀ w, w ∉ σ₂ '' {p | p.1.1 0 = 0} →
      IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ j₂ w)
    (hbic : ∀ q : F, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡∂ (m + 1)))
      ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞
      (fun p : ℝ × F => if p.1 ≤ 0 then j₁ (τ₁ (halfLineMk (-p.1), p.2))
        else j₂ (σ₂ (halfLineMk p.1, p.2))) (0, q))
    (hκ₁ : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ κ₁)
    (hκ₁i : Injective κ₁)
    (hκ₂ : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ κ₂)
    (hκ₂i : Injective κ₂)
    (hf : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ f) (hfi : Injective f)
    (hc₁ : ∀ (s t : EuclideanHalfSpace 1) (x : P.carrier), s.1 0 < ε → t.1 0 < ε →
      τ₁ (s, f (t, x)) = κ₁ (t, E₁.outCollar (s, x)))
    (hc₂ : ∀ (s t : EuclideanHalfSpace 1) (x : P.carrier), s.1 0 < ε → t.1 0 < ε →
      σ₂ (s, f (t, x)) = κ₂ (t, E₂.inCollar (s, x)))
    (hF₁ : ∀ (t : EuclideanHalfSpace 1) (c : E₁.carrier) (q : F), t.1 0 < ε →
      κ₁ (t, c) = τ₁ (halfLineMk 0, q) →
      ∃ x : P.carrier, c = E₁.outCollar (halfLineMk 0, x) ∧ q = f (t, x))
    (hF₂ : ∀ (t : EuclideanHalfSpace 1) (c : E₂.carrier) (q : F), t.1 0 < ε →
      κ₂ (t, c) = σ₂ (halfLineMk 0, q) →
      ∃ x : P.carrier, c = E₂.inCollar (halfLineMk 0, x) ∧ q = f (t, x)) :
    ∃ κ : EuclideanHalfSpace 1 × E.carrier → X,
      (∀ t c, κ (t, e₁ c) = j₁ (κ₁ (halfLineMap (SmoothReparam.shrink ε) t, c))) ∧
      (∀ t c, κ (t, e₂ c) = j₂ (κ₂ (halfLineMap (SmoothReparam.shrink ε) t, c))) ∧
      Injective κ ∧
      IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ κ := by
  set r : EuclideanHalfSpace 1 → EuclideanHalfSpace 1 :=
    halfLineMap (SmoothReparam.shrink ε) with hr
  have hmono : StrictMono (SmoothReparam.shrink ε) := SmoothReparam.strictMono_shrink hε
  have hρ0 : SmoothReparam.shrink ε 0 = 0 := SmoothReparam.shrink_zero hε
  have hrlt : ∀ t, (r t).1 0 < ε := by
    intro t
    show halfLineCoord (halfLineMk (SmoothReparam.shrink ε (halfLineCoord t))) < ε
    rw [halfLineCoord_mk_of_nonneg (SmoothReparam.shrink_nonneg hε (halfLineCoord_nonneg t))]
    exact SmoothReparam.shrink_lt hε _
  have hrinj : Injective r := injective_halfLineMap hmono hρ0
  have hz : (halfLineMk 0).1 0 < ε := by
    rw [(halfLine_coord_eq_zero_iff _).2 rfl]
    exact hε
  -- the two collars agree over the seam of `E`
  have hseamE : ∀ t x, j₁ (κ₁ (r t, E₁.outCollar (halfLineMk 0, x))) =
      j₂ (κ₂ (r t, E₂.inCollar (halfLineMk 0, x))) := by
    intro t x
    rw [← hc₁ (halfLineMk 0) (r t) x hz (hrlt t), ← hc₂ (halfLineMk 0) (r t) x hz (hrlt t)]
    exact (hseam _ _).2 ⟨_, rfl, rfl⟩
  have hcover : range (Prod.map id e₁ : EuclideanHalfSpace 1 × E₁.carrier →
      EuclideanHalfSpace 1 × E.carrier) ∪ range (Prod.map id e₂) = univ := by
    refine eq_univ_of_forall fun p => ?_
    have hp : p.2 ∈ range e₁ ∪ range e₂ := hE.range_union ▸ mem_univ _
    rcases hp with ⟨c, hc⟩ | ⟨c, hc⟩
    · exact Or.inl ⟨(p.1, c), Prod.ext rfl hc⟩
    · exact Or.inr ⟨(p.1, c), Prod.ext rfl hc⟩
  obtain ⟨κ, hκ1, hκ2⟩ := TwoBordism.exists_comparison_of_range_union
    (f₁ := fun p : EuclideanHalfSpace 1 × E₁.carrier => j₁ (κ₁ (r p.1, p.2)))
    (f₂ := fun p : EuclideanHalfSpace 1 × E₂.carrier => j₂ (κ₂ (r p.1, p.2))) hcover
    (injective_id.prodMap hE.injective_left) (injective_id.prodMap hE.injective_right)
    (by
      rintro ⟨t, c⟩ ⟨t', c'⟩ hab
      obtain ⟨ht, hcc⟩ := Prod.mk.inj hab
      obtain rfl : t = t' := ht
      obtain ⟨x, rfl, rfl⟩ := (hE.eq_iff c c').1 hcc
      exact hseamE t x)
  have hκ1' : ∀ t c, κ (t, e₁ c) = j₁ (κ₁ (r t, c)) := fun t c => hκ1 (t, c)
  have hκ2' : ∀ t c, κ (t, e₂ c) = j₂ (κ₂ (r t, c)) := fun t c => hκ2 (t, c)
  have hrd₁ : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞
      (Prod.map r (id : E₁.carrier → E₁.carrier)) :=
    isLocalDiffeomorph_prodMap_halfLineMap (SmoothReparam.contDiff_shrink ε)
      (SmoothReparam.deriv_shrink_pos hε) hρ0
  have hrd₂ : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞
      (Prod.map r (id : E₂.carrier → E₂.carrier)) :=
    isLocalDiffeomorph_prodMap_halfLineMap (SmoothReparam.contDiff_shrink ε)
      (SmoothReparam.deriv_shrink_pos hε) hρ0
  have hrdP : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) ((𝓡∂ 1).prod (𝓡 m)) ∞
      (Prod.map r (id : P.carrier → P.carrier)) :=
    isLocalDiffeomorph_prodMap_halfLineMap (SmoothReparam.contDiff_shrink ε)
      (SmoothReparam.deriv_shrink_pos hε) hρ0
  -- points of the two pieces with the same image lie over the seam of `E`
  have mixed : ∀ t t' c c', j₁ (κ₁ (r t, c)) = j₂ (κ₂ (r t', c')) → t = t' ∧ e₁ c = e₂ c' := by
    intro t t' c c' h
    obtain ⟨q, h1, h2⟩ := (hseam _ _).1 h
    obtain ⟨x, rfl, hq⟩ := hF₁ _ _ _ (hrlt t) h1
    obtain ⟨x', rfl, hq'⟩ := hF₂ _ _ _ (hrlt t') h2
    obtain ⟨h3, rfl⟩ := Prod.mk.inj (hfi (hq.symm.trans hq'))
    exact ⟨hrinj h3, (hE.eq_iff _ _).2 ⟨x, rfl, rfl⟩⟩
  refine ⟨κ, hκ1', hκ2', ?_, ?_⟩
  · rintro ⟨t, g⟩ ⟨t', g'⟩ h
    have hg : g ∈ range e₁ ∪ range e₂ := hE.range_union ▸ mem_univ _
    have hg' : g' ∈ range e₁ ∪ range e₂ := hE.range_union ▸ mem_univ _
    rcases hg with ⟨c, rfl⟩ | ⟨c, rfl⟩ <;> rcases hg' with ⟨c', rfl⟩ | ⟨c', rfl⟩
    · rw [hκ1', hκ1'] at h
      obtain ⟨h1, rfl⟩ := Prod.mk.inj (hκ₁i (hj₁ h))
      rw [hrinj h1]
    · rw [hκ1', hκ2'] at h
      obtain ⟨rfl, h2⟩ := mixed t t' c c' h
      rw [h2]
    · rw [hκ2', hκ1'] at h
      obtain ⟨rfl, h2⟩ := mixed t' t c' c h.symm
      rw [h2]
    · rw [hκ2', hκ2'] at h
      obtain ⟨h1, rfl⟩ := Prod.mk.inj (hκ₂i (hj₂ h))
      rw [hrinj h1]
  · rintro ⟨t, g⟩
    by_cases hs : g ∈ range fun x : P.carrier => e₁ (E₁.outCollar (halfLineMk 0, x))
    · -- over the seam of `E`: the bicollar of `E` is carried to the bicollar of `F`
      obtain ⟨x, rfl⟩ := hs
      have h1 : IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓘(ℝ, ℝ).prod (𝓡 m)))
          ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞
          (Prod.map (id : EuclideanHalfSpace 1 → EuclideanHalfSpace 1) (bicollar E₁ E₂ e₁ e₂))
          (t, ((0 : ℝ), x)) :=
        IsLocalDiffeomorphAt.prodMap
          ((Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph t)
          (hE.isLocalDiffeomorphAt_bicollar x)
      have h2 : IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓘(ℝ, ℝ).prod (𝓡 m)))
          ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞
          ((fun p : ℝ × F => if p.1 ≤ 0 then j₁ (τ₁ (halfLineMk (-p.1), p.2))
              else j₂ (σ₂ (halfLineMk p.1, p.2))) ∘
            Prod.map (id : ℝ → ℝ) (f ∘ Prod.map r (id : P.carrier → P.carrier)) ∘
            _root_.BordismB.prodLeftComm (𝓡∂ 1) (EuclideanHalfSpace 1) 𝓘(ℝ, ℝ) ℝ (𝓡 m)
              P.carrier) (t, ((0 : ℝ), x)) :=
        IsLocalDiffeomorphAt.comp _ _
          (IsLocalDiffeomorphAt.comp _ _
            ((_root_.BordismB.prodLeftComm (𝓡∂ 1) (EuclideanHalfSpace 1) 𝓘(ℝ, ℝ) ℝ (𝓡 m)
              P.carrier).isLocalDiffeomorph _)
            (IsLocalDiffeomorphAt.prodMap
              ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph _)
              (IsLocalDiffeomorphAt.comp _ _ (hrdP _) (hf _))))
          (hbic _)
      have h3 : ∀ᶠ u in 𝓝 ((t, ((0 : ℝ), x)) : EuclideanHalfSpace 1 × (ℝ × P.carrier)),
          κ (Prod.map (id : EuclideanHalfSpace 1 → EuclideanHalfSpace 1)
            (bicollar E₁ E₂ e₁ e₂) u) =
          ((fun p : ℝ × F => if p.1 ≤ 0 then j₁ (τ₁ (halfLineMk (-p.1), p.2))
              else j₂ (σ₂ (halfLineMk p.1, p.2))) ∘
            Prod.map (id : ℝ → ℝ) (f ∘ Prod.map r (id : P.carrier → P.carrier)) ∘
            _root_.BordismB.prodLeftComm (𝓡∂ 1) (EuclideanHalfSpace 1) 𝓘(ℝ, ℝ) ℝ (𝓡 m)
              P.carrier) u := by
        have hopen : IsOpen {u : EuclideanHalfSpace 1 × (ℝ × P.carrier) |
            -ε < u.2.1 ∧ u.2.1 < ε} :=
          (isOpen_lt continuous_const (continuous_fst.comp continuous_snd)).inter
            (isOpen_lt (continuous_fst.comp continuous_snd) continuous_const)
        filter_upwards [hopen.mem_nhds (show -ε < (0 : ℝ) ∧ (0 : ℝ) < ε from
          ⟨by linarith, hε⟩)] with u hu
        obtain ⟨t', s, x'⟩ := u
        obtain ⟨hs1, hs2⟩ : -ε < s ∧ s < ε := hu
        show κ (t', bicollar E₁ E₂ e₁ e₂ (s, x')) =
          if s ≤ 0 then j₁ (τ₁ (halfLineMk (-s), f (r t', x')))
          else j₂ (σ₂ (halfLineMk s, f (r t', x')))
        by_cases hs : s ≤ 0
        · have hb : bicollar E₁ E₂ e₁ e₂ (s, x') = e₁ (E₁.outCollar (halfLineMk (-s), x')) :=
            if_pos hs
          have hlt : (halfLineMk (-s)).1 0 < ε := by
            show halfLineCoord (halfLineMk (-s)) < ε
            rw [halfLineCoord_mk_of_nonneg (by linarith)]
            linarith
          rw [hb, hκ1', if_pos hs, hc₁ _ _ _ hlt (hrlt t')]
        · have hb : bicollar E₁ E₂ e₁ e₂ (s, x') = e₂ (E₂.inCollar (halfLineMk s, x')) :=
            if_neg hs
          have hlt : (halfLineMk s).1 0 < ε := by
            show halfLineCoord (halfLineMk s) < ε
            rw [halfLineCoord_mk_of_nonneg (by linarith)]
            exact hs2
          rw [hb, hκ2', if_neg hs, hc₂ _ _ _ hlt (hrlt t')]
      have h4 := isLocalDiffeomorphAt_of_eventually_comp_eq h1 h2 h3
      have h5 : Prod.map (id : EuclideanHalfSpace 1 → EuclideanHalfSpace 1)
          (bicollar E₁ E₂ e₁ e₂) (t, ((0 : ℝ), x)) =
          (t, e₁ (E₁.outCollar (halfLineMk 0, x))) :=
        Prod.ext rfl (hE.bicollar_zero x)
      rw [h5] at h4
      exact h4
    · have hg : g ∈ range e₁ ∪ range e₂ := hE.range_union ▸ mem_univ _
      rcases hg with ⟨c, rfl⟩ | ⟨c, rfl⟩
      · have hc : c ∉ E₁.outCollar '' {p | p.1.1 0 = 0} := by
          rintro ⟨⟨s, x⟩, hs0, rfl⟩
          obtain rfl := (halfLine_coord_eq_zero_iff s).1 hs0
          exact hs ⟨x, rfl⟩
        have h1 : IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ (m + 1)))
            ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞
            (Prod.map (id : EuclideanHalfSpace 1 → EuclideanHalfSpace 1) e₁) (t, c) :=
          IsLocalDiffeomorphAt.prodMap
            ((Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph t)
            (hE.isLocalDiffeomorphAt_left c hc)
        have h2 : IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ (m + 1)))
            ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞
            (j₁ ∘ κ₁ ∘ Prod.map r (id : E₁.carrier → E₁.carrier)) (t, c) := by
          refine IsLocalDiffeomorphAt.comp _ _
            (IsLocalDiffeomorphAt.comp _ _ (hrd₁ (t, c)) (hκ₁ _)) (hd₁ _ ?_)
          rintro ⟨⟨s, q⟩, hs0, hq⟩
          obtain rfl := (halfLine_coord_eq_zero_iff s).1 hs0
          obtain ⟨x, rfl, -⟩ := hF₁ _ _ _ (hrlt t) hq.symm
          exact hs ⟨x, rfl⟩
        have h3 : ∀ᶠ u in 𝓝 ((t, c) : EuclideanHalfSpace 1 × E₁.carrier),
            κ (Prod.map (id : EuclideanHalfSpace 1 → EuclideanHalfSpace 1) e₁ u) =
              (j₁ ∘ κ₁ ∘ Prod.map r (id : E₁.carrier → E₁.carrier)) u :=
          Filter.Eventually.of_forall fun u => hκ1' u.1 u.2
        have h4 := isLocalDiffeomorphAt_of_eventually_comp_eq h1 h2 h3
        exact h4
      · have hc : c ∉ E₂.inCollar '' {p | p.1.1 0 = 0} := by
          rintro ⟨⟨s, x⟩, hs0, rfl⟩
          obtain rfl := (halfLine_coord_eq_zero_iff s).1 hs0
          exact hs ⟨x, (hE.eq_iff _ _).2 ⟨x, rfl, rfl⟩⟩
        have h1 : IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ (m + 1)))
            ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞
            (Prod.map (id : EuclideanHalfSpace 1 → EuclideanHalfSpace 1) e₂) (t, c) :=
          IsLocalDiffeomorphAt.prodMap
            ((Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph t)
            (hE.isLocalDiffeomorphAt_right c hc)
        have h2 : IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ (m + 1)))
            ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞
            (j₂ ∘ κ₂ ∘ Prod.map r (id : E₂.carrier → E₂.carrier)) (t, c) := by
          refine IsLocalDiffeomorphAt.comp _ _
            (IsLocalDiffeomorphAt.comp _ _ (hrd₂ (t, c)) (hκ₂ _)) (hd₂ _ ?_)
          rintro ⟨⟨s, q⟩, hs0, hq⟩
          obtain rfl := (halfLine_coord_eq_zero_iff s).1 hs0
          obtain ⟨x, rfl, -⟩ := hF₂ _ _ _ (hrlt t) hq.symm
          exact hs ⟨x, (hE.eq_iff _ _).2 ⟨x, rfl, rfl⟩⟩
        have h3 : ∀ᶠ u in 𝓝 ((t, c) : EuclideanHalfSpace 1 × E₂.carrier),
            κ (Prod.map (id : EuclideanHalfSpace 1 → EuclideanHalfSpace 1) e₂ u) =
              (j₂ ∘ κ₂ ∘ Prod.map r (id : E₂.carrier → E₂.carrier)) u :=
          Filter.Eventually.of_forall fun u => hκ2' u.1 u.2
        have h4 := isLocalDiffeomorphAt_of_eventually_comp_eq h1 h2 h3
        exact h4

end BordismB

end Unoriented
