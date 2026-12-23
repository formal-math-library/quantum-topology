/-
Coupons of a shown figure made small by supported diffeomorphisms.
-/
import Canon.Bridge.Proofs.CGP.Exists.Shrink
import Canon.Homfly.GraphBasis.Proofs.Spanning.Drawable
import Canon.Homfly.GraphBasis.Proofs.Spanning.Upright

/-!
# Small coupons

Finitely many disjoint embedded squares are shrunk towards their centres by moves of space, one
square after the other, each move fixing the other squares.  So the coupons of a figure that is
shown in a filling have images of small diameter under a diffeomorphism with compact support in
any open set that holds them.

## Main results

* `SkeinStructure.GraphBasis.exists_smallMove_fixing`,
  `SkeinStructure.GraphBasis.exists_small_diffeomorph`: squares made small.
* `SkeinStructure.GraphBasis.IsShown.exists_small_coupons`: coupons made small.
-/

open CategoryTheory MonoidalCategory DGGPR RibbonGraphB RibbonGraphB.Exists Set Function
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace SkeinStructure.GraphBasis

variable {n : ℕ} {f : Fin n → ℝ × ℝ → ℝ × ℝ × ℝ}

/-- Squares are made small by a move that fixes a closed set away from them. -/
theorem exists_smallMove_fixing (hf : ∀ c, ContDiff ℝ ∞ (f c))
    (himm : ∀ c, ∀ q ∈ unitSquare, Injective (fderiv ℝ (f c) q))
    (hinj : ∀ c c', ∀ q ∈ unitSquare, ∀ q' ∈ unitSquare, f c q = f c' q' → c = c' ∧ q = q')
    {K : Set (ℝ × ℝ × ℝ)} (hK : IsClosed K) (hdisj : ∀ c, ∀ q ∈ unitSquare, f c q ∉ K)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ G, IsMove G ∧ (∀ τ, ∀ x ∈ K, G τ 0 x = x) ∧
      ∀ c, ∀ q ∈ unitSquare, ∀ q' ∈ unitSquare, dist (G 1 0 (f c q)) (G 1 0 (f c q')) < ρ := by
  suffices h : ∀ S : Finset (Fin n), ∃ G, IsMove G ∧ (∀ τ, ∀ x ∈ K, G τ 0 x = x) ∧
      (∀ τ, ∀ c ∉ S, ∀ q ∈ unitSquare, G τ 0 (f c q) = f c q) ∧
      ∀ c ∈ S, ∀ q ∈ unitSquare, ∀ q' ∈ unitSquare,
        dist (G 1 0 (f c q)) (G 1 0 (f c q')) < ρ by
    obtain ⟨G, hG, hfix, -, hsmall⟩ := h Finset.univ
    exact ⟨G, hG, hfix, fun c => hsmall c (Finset.mem_univ c)⟩
  intro S
  induction S using Finset.induction with
  | empty => exact ⟨_, isMove_id, fun _ _ _ => rfl, fun _ _ _ _ _ => rfl, by simp⟩
  | insert a S ha ih =>
    obtain ⟨G, hG, hGK, hfix, hsmall⟩ := ih
    -- what the next move fixes at the time zero
    set K' : Set (ℝ × ℝ × ℝ) :=
      K ∪ ⋃ c ∈ ({a}ᶜ : Set (Fin n)), (fun q => G 1 0 (f c q)) '' unitSquare with hK'
    have hK'c : IsClosed K' := hK.union ((toFinite _).isClosed_biUnion fun c _ =>
      ((isCompact_Icc.prod isCompact_Icc).image
        ((hG.contDiff_apply 1 0).continuous.comp (hf c).continuous)).isClosed)
    -- the square shrunk so far has a small image
    obtain ⟨δ, hδ, hδρ⟩ := Metric.continuousAt_iff.1
      ((hf a).continuous.continuousAt (x := mid)) (ρ / 2) (half_pos hρ)
    have hμ : min 1 δ ∈ Ioc (0 : ℝ) 1 := ⟨lt_min one_pos hδ, min_le_left _ _⟩
    obtain ⟨H, hH, hHfix, hHsmall⟩ := exists_shrinkMove
      (κ := fun p => f a p.2) ((hf a).comp contDiff_snd)
      (fun s _ q hq => himm a q hq) (fun s _ q hq q' hq' h => (hinj a a q hq q' hq' h).2)
      ((isClosed_singleton (x := (0 : ℝ))).prod hK'c) (fun s _ q hq hmem => by
        rcases hmem.2 with h | h
        · exact hdisj a q hq h
        · simp only [mem_iUnion, mem_image, exists_prop] at h
          obtain ⟨c, hc, q', hq', heq⟩ := h
          rw [← hfix 1 a ha q hq] at heq
          exact hc (hinj c a q' hq' q hq (hG.injective 1 0 heq)).1) hμ
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
    have hKfix : ∀ τ, ∀ x ∈ K', H τ 0 x = x := fun τ x hx =>
      hHfix τ 0 h0 x ⟨mem_singleton _, hx⟩
    have hmove : ∀ c ≠ a, ∀ τ, ∀ q ∈ unitSquare, H τ 0 (G 1 0 (f c q)) = G 1 0 (f c q) :=
      fun c hc τ q hq =>
      hKfix τ _ (Or.inr (mem_iUnion₂.2 ⟨c, hc, mem_image_of_mem _ hq⟩))
    refine ⟨thenMove G H, hG.then_isMove hH, fun τ x hx => ?_, fun τ c hc q hq => ?_,
      fun c hc q hq q' hq' => ?_⟩
    · show H _ 0 (G _ 0 x) = x
      rw [hGK _ x hx, hKfix _ x (Or.inl hx)]
    · simp only [Finset.mem_insert, not_or] at hc
      show H _ 0 (G _ 0 _) = _
      rw [hfix _ c hc.2 q hq]
      have := hmove c hc.1 (Real.smoothTransition (2 * τ - 1)) q hq
      rwa [hfix 1 c hc.2 q hq] at this
    · rcases eq_or_ne c a with rfl | hne
      · have key : ∀ p ∈ unitSquare,
            dist (thenMove G H 1 0 (f c p)) (f c mid) < ρ / 2 := fun p hp => by
          rw [thenMove_one, hfix 1 c ha p hp, hHsmall 1 0 h0 p hp,
            Real.smoothTransition.one_of_one_le le_rfl, one_mul, sub_sub_cancel]
          refine hδρ ?_
          have hp' : ‖p - mid‖ ≤ 1 / 2 := by
            obtain ⟨⟨a1, a2⟩, b1, b2⟩ := hp
            simp only [mid, Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs,
              max_le_iff, abs_le]
            exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hμ.1]
          nlinarith [min_le_right (1 : ℝ) δ, hμ.1, norm_nonneg (p - mid)]
        linarith [dist_triangle_right (thenMove G H 1 0 (f c q)) (thenMove G H 1 0 (f c q'))
          (f c mid), key q hq, key q' hq']
      · simpa only [thenMove_one, hmove c hne 1 q hq, hmove c hne 1 q' hq'] using
          hsmall c ((Finset.mem_insert.1 hc).resolve_left hne) q hq q' hq'

/-- **Squares made small.**  Finitely many disjoint embedded squares in an open set are made
small by a diffeomorphism of space with compact support in it. -/
theorem exists_small_diffeomorph (hf : ∀ c, ContDiff ℝ ∞ (f c))
    (himm : ∀ c, ∀ q ∈ unitSquare, Injective (fderiv ℝ (f c) q))
    (hinj : ∀ c c', ∀ q ∈ unitSquare, ∀ q' ∈ unitSquare, f c q = f c' q' → c = c' ∧ q = q')
    {O : Set (ℝ × ℝ × ℝ)} (hO : IsOpen O) (hmem : ∀ c, ∀ q ∈ unitSquare, f c q ∈ O)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ g : SpaceDiffeo, IsSupportedIn g O ∧
      ∀ c, ∀ q ∈ unitSquare, ∀ q' ∈ unitSquare, dist (g (f c q)) (g (f c q')) < ρ := by
  obtain ⟨G, hG, hGK, hsmall⟩ := exists_smallMove_fixing hf himm hinj hO.isClosed_compl
    (fun c q hq h => h (hmem c q hq)) hρ
  set K : Set (ℝ × ℝ × ℝ) := ⋃ c, f c '' unitSquare with hKdef
  have hK : IsCompact K := isCompact_iUnion fun c =>
    (isCompact_Icc.prod isCompact_Icc).image (hf c).continuous
  obtain ⟨g, C, hC, hCO, hfix, hdet, heq⟩ := exists_supported_diffeomorph hO
    (θ := fun u x => G u 0 x)
    (hG.contDiff.comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd))).contDiffOn
    (fun u x hx => by
      by_contra h
      have := hG.injective u 0 ((hGK u _ h).trans rfl)
      exact h (this.symm ▸ hx))
    (fun u => (hG.injective u 0).injOn) (fun u p _ => hG.immersion u 0 p)
    (fun x _ => hG.eq_id 0 le_rfl 0 x) hK
    (iUnion_subset fun c => image_subset_iff.2 fun q hq => hmem c q hq)
  refine ⟨g, ⟨hdet, C, hC, hCO, hfix⟩, fun c q hq q' hq' => ?_⟩
  rw [heq (mem_iUnion.2 ⟨c, mem_image_of_mem _ hq⟩),
    heq (mem_iUnion.2 ⟨c, mem_image_of_mem _ hq'⟩)]
  exact hsmall c q hq q' hq'

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S₀ S : DecoratedSurface C} {M : DecoratedCobordism S₀ S} {G : Figure C}

/-- **Coupons made small.**  A diffeomorphism with compact support in an open set that holds the
coupons of a shown figure carries each of them to a set of diameter below any given bound. -/
theorem IsShown.exists_small_coupons (h : IsShown M G) {O : Set (ℝ × ℝ × ℝ)} (hO : IsOpen O)
    (hmem : ∀ w ∈ G.2, ∀ q, w.1 q ∈ O) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ φ, IsSupportedIn φ O ∧ ∀ w ∈ (G.map φ).2, ∀ q q', dist (w.1 q) (w.1 q') < ρ := by
  obtain ⟨D, -, g, hg, he⟩ := h
  have hG : G = (innerFigure D.figure).map g.symm := by rw [he, map_map_symm]
  subst hG
  have hgc : ContDiff ℝ ∞ g.symm := g.symm.contMDiff.contDiff
  obtain ⟨φ, hφ, hsmall⟩ := exists_small_diffeomorph (f := fun c q => g.symm (D.plaque c q))
    (fun c => hgc.comp (D.plaque_contDiff c))
    (fun c q hq => by
      rw [show (fun q => g.symm (D.plaque c q)) = g.symm ∘ D.plaque c from rfl,
        fderiv_comp q (hgc.differentiable (by simp) _)
          ((D.plaque_contDiff c).differentiable (by simp) _)]
      exact (injective_of_det3_pos _ (hg.symm.1 _)).comp (D.plaque_immersion c q hq))
    (fun c c' q hq q' hq' e => D.plaque_injective c c' q q' hq hq' (g.symm.injective e))
    hO (fun c q hq => hmem _ (mem_image_of_mem _ (mem_range_self c)) ⟨q, hq⟩) hρ
  refine ⟨φ, hφ, ?_⟩
  rintro _ ⟨_, ⟨_, ⟨c, rfl⟩, rfl⟩, rfl⟩ q q'
  exact hsmall c q q.2 q' q'.2

end SkeinStructure.GraphBasis

end
