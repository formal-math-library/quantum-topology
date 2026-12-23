import Canon.Bridge.Proofs.MullerSkein.Lift
import Canon.Bridge.Proofs.MullerSkein.Surjective.Link
import Canon.Lemmas.Skein.Wall.Basic

/-!
# A tangle with vertical thin bands is a lift

A germ of a tangle over a marked surface with marked boundary whose bands are vertical near the
cores, with generic shadows, has thin bands which are the lift of the link of its shadows.

## Main results

* `Canon.MarkedSurface.exists_isotopicB_liftTangle`: a tangle isotopic to all such thin bands is
  isotopic to a lift.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.MarkedSurface

open _root_.Skein.KRel (core coreDom coreShadow IsTangleGerm IsTransverseEnds IsGenericShadows)

variable {S : MarkedSurface} {n m : ℕ} {c : Fin n → ℝ × ℝ → S.carrier × ℝ}
  {a : Fin m → ℝ × ℝ → S.carrier × ℝ}

variable (hS : S.BoundaryMarked) (hg : IsTangleGerm (𝓡∂ 2) (S.marked : Set S.carrier) c a)
  (he : IsTransverseEnds a) (hs : IsGenericShadows c a)

/-- The thin bands of a germ with vertical bands near the cores are the lift of the link of its
shadows. -/
theorem ofParam_eq_liftTangle {τ r : ℝ} (hr : r ≤ τ)
    (hvert : ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k, ∀ t, |t| ≤ τ →
      Sum.elim c a k (s, t) = ((core c a k s).1, (core c a k s).2 + t))
    (H : IsLiftHeight (germLink hS hg he hs) (germLink hS hg he hs).height r)
    (hp : _root_.Skein.IsTangleParam (𝓡∂ 2) (S.marked : Set S.carrier)
      (_root_.Skein.thinBand r c) (_root_.Skein.thinBand r a))
    (σ : Fin m → Bool → Unit) :
    _root_.Skein.StatedTangle.ofParam hp σ = liftTangle hS H := by
  have key : ∀ k : Fin n ⊕ Fin m, ∀ s ∈ coreDom (n := n) (m := m) k, ∀ t, |t| ≤ 1 →
      liftBand (germLink hS hg he hs) (germLink hS hg he hs).height r (finSumFinEquiv k) (s, t) =
        Sum.elim (_root_.Skein.thinBand r c) (_root_.Skein.thinBand r a) k (s, t) := by
    intro k s hs₀ t ht
    have hrt : |r * t| ≤ τ := by
      rw [abs_mul, abs_of_pos H.width_pos]
      exact (mul_le_of_le_one_right H.width_pos.le ht).trans hr
    show (coreShadow c a (finSumFinEquiv.symm (finSumFinEquiv k)) s,
        germHeight c a (finSumFinEquiv.symm (finSumFinEquiv k)) s + r * t) = _
    rw [Equiv.symm_apply_apply, germHeight_eq hs₀]
    have := (hvert k s hs₀ (r * t) hrt).symm
    cases k <;> simpa [_root_.Skein.thinBand_apply, coreShadow] using this
  have hset : _root_.Skein.bandSystemSet (_root_.Skein.thinBand r c) (_root_.Skein.thinBand r a) =
      (liftTangle hS H).1.1 := by
    ext p
    rw [mem_liftTangle_iff]
    constructor
    · rintro (⟨i, s, t, ht, rfl⟩ | hp')
      · refine ⟨finSumFinEquiv (Sum.inl i), s, ?_, t, abs_le.1 ht,
            key (Sum.inl i) s (mem_univ s) t ht⟩
        show s ∈ paramDomain (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl i))).isRight
        rw [Equiv.symm_apply_apply]
        exact mem_univ s
      · obtain ⟨j, ⟨s, t⟩, hst, rfl⟩ := mem_iUnion.1 hp'
        refine ⟨finSumFinEquiv (Sum.inr j), s, ?_, t, hst.2,
            key (Sum.inr j) s hst.1 t (abs_le.2 hst.2)⟩
        show s ∈ paramDomain (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr j))).isRight
        rw [Equiv.symm_apply_apply]
        exact hst.1
    · rintro ⟨i, s, hs₀, t, ht, rfl⟩
      obtain ⟨k, rfl⟩ := finSumFinEquiv.surjective i
      change s ∈ paramDomain (finSumFinEquiv.symm (finSumFinEquiv k)).isRight at hs₀
      rw [Equiv.symm_apply_apply, paramDomain_isRight] at hs₀
      rw [key k s hs₀ t (abs_le.2 ht)]
      cases k with
      | inl i => exact .inl ⟨i, s, t, abs_le.2 ht, rfl⟩
      | inr j => exact .inr (mem_iUnion.2 ⟨j, (s, t), ⟨hs₀, ht⟩, rfl⟩)
  refine Subtype.ext (Prod.ext hset (funext fun l => Set.ext fun p => ?_))
  rw [mem_liftTangle_ends_iff]
  constructor
  · intro h
    obtain ⟨j, t, ht, h⟩ := h
    obtain ⟨s, hs01, rfl⟩ : ∃ s ∈ ({0, 1} : Set ℝ), _root_.Skein.thinBand r a j (s, t) = p := by
      rcases h with ⟨-, h⟩ | ⟨-, h⟩
      exacts [⟨0, by simp, h⟩, ⟨1, by simp, h⟩]
    have hI : s ∈ Icc (0 : ℝ) 1 := by rcases hs01 with rfl | rfl <;> simp
    refine ⟨hset.le (.inr (mem_iUnion.2 ⟨j, (s, t), ⟨hI, ht⟩, rfl⟩)), ?_⟩
    rw [_root_.Skein.thinBand_apply, (hg.end_vertical j s hs01 _).1]
    exact (hg.end_vertical j s hs01 0).2
  · rintro ⟨hp', hm⟩
    obtain ⟨i, s, hs₀, t, ht, rfl⟩ := (mem_liftTangle_iff hS H).1 hp'
    obtain ⟨hi, b, rfl⟩ := ((germLink hS hg he hs).isTransverse.mem_marked_iff hs₀).1 hm
    obtain ⟨k, rfl⟩ := finSumFinEquiv.surjective i
    change (finSumFinEquiv.symm (finSumFinEquiv k)).isRight = true at hi
    rw [Equiv.symm_apply_apply] at hi
    obtain ⟨j, rfl⟩ := Sum.isRight_iff.1 hi
    refine ⟨j, t, ht, ?_⟩
    have hb : endParam b ∈ Icc (0 : ℝ) 1 := by cases b <;> simp [endParam]
    rw [key (Sum.inr j) _ hb t (abs_le.2 ht)]
    cases b
    · exact .inl ⟨Subsingleton.elim _ _, by simp [endParam]⟩
    · exact .inr ⟨Subsingleton.elim _ _, by simp [endParam]⟩

include hS hg he hs in
/-- A marked tangle isotopic to the thin bands of such a germ is isotopic to a lift. -/
theorem exists_isotopicB_liftTangle
    {T : _root_.Skein.MarkedTangle (𝓡∂ 2) (S.marked : Set S.carrier)} {σ : Fin m → Bool → Unit}
    {τ : ℝ} (hτ : 0 < τ)
    (hvert : ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k, ∀ t, |t| ≤ τ →
      Sum.elim c a k (s, t) = ((core c a k s).1, (core c a k s).2 + t))
    (hiso : ∀ w : ℝ, 0 < w → w ≤ τ → ∃ hp : _root_.Skein.IsTangleParam (𝓡∂ 2)
        (S.marked : Set S.carrier) (_root_.Skein.thinBand w c) (_root_.Skein.thinBand w a),
      T.IsotopicB (_root_.Skein.StatedTangle.ofParam hp σ)) :
    ∃ (L : Link S) (h : Fin L.numCurves → ℝ → ℝ) (r : ℝ) (H : IsLiftHeight L h r),
      T.IsotopicB (liftTangle hS H) := by
  obtain ⟨r₀, H₀⟩ := (isLinkHeight_germLink hS hg he hs).exists_isLiftHeight hS
  have hr : 0 < min r₀ τ := lt_min H₀.width_pos hτ
  obtain ⟨hp, hT⟩ := hiso _ hr (min_le_right _ _)
  exact ⟨_, _, _, H₀.mono hr (min_le_left _ _),
    ofParam_eq_liftTangle hS hg he hs (min_le_right _ _) hvert _ hp σ ▸ hT⟩

end Canon.MarkedSurface
