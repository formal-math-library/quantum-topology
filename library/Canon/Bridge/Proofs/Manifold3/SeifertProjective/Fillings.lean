/-
The second fibration of the bundle over the Möbius band.
-/
import Canon.Bridge.Proofs.Manifold3.SeifertFibred.BoundaryFilling
import Canon.Bridge.Proofs.Manifold3.SeifertThree.Pants
import Canon.Lemmas.Manifold.TopHomologyNonzero
import Canon.Lemmas.Manifold3.SeifertFibred.BandFoldDiscs
import Canon.Lemmas.Manifold3.SeifertFibred.BandFoldProduct
import Canon.Lemmas.Manifold3.SeifertFillingThree

/-!
# The second fibration of the bundle over the Möbius band

The circles `σ ↦ P ((σ, t), v)` fibre the bundle over the Möbius band over a disc, with two fibres
of order two.  A solid torus attached along the boundary either makes the space a Seifert manifold
`M(0, 0; r₁, r₂, r₃)`, or has one of these circles as meridian.

## Main result

* `Manifold3.exists_isSeifertManifold_or_meridian`.
-/

open Set Function Metric Topology
open scoped Manifold ComplexConjugate
open SolidTorusExtension (circleToDisc)

noncomputable section

namespace Manifold3

open BandFold

/-- The solid torus over a disc around a branch value, as a filling of the pants. -/
private theorem exists_hole_filling {M : Type*} [TopologicalSpace M] [T2Space M]
    {Θ : Circle × (ℝ × Circle) → M} (hΘc : Continuous Θ)
    (hΘ : ∀ x y : Circle × (ℝ × Circle), ‖fold x.2‖ ≤ 2 → ‖fold y.2‖ ≤ 2 →
      (Θ x = Θ y ↔ y = x ∨ y = (-x.1, BandFold.flip x.2)))
    {j : holedAnnulus 1 × Circle → M} (hj : IsClosedEmbedding j)
    (hjr : ∀ y : holedAnnulus 1 × Circle,
      ∃ x : Circle × (ℝ × Circle), fold x.2 = (y.1 : ℂ) ∧ j y = Θ x)
    (hjm : ∀ (b : holedAnnulus 1) (x : Circle × (ℝ × Circle)), fold x.2 = (b : ℂ) →
      ∃ τ, Θ x = j (b, τ))
    {c : ℂ} {β : Circle → holedAnnulus 1} (hc : ‖c‖ ≤ 3 / 4)
    (hβ : ∀ u, (β u : ℂ) = c + ((1 / 4 : ℝ) : ℂ) * ((u⁻¹ : Circle) : ℂ))
    (hA : ∀ z ∈ holedAnnulus 1, 1 / 4 ≤ ‖z - c‖) {ω : Circle}
    {μ : ℝ × Circle → ℝ × Circle} (hμc : Continuous μ) (hμμ : Involutive μ)
    (hμf : ∀ x, μ (BandFold.flip x) = BandFold.flip (μ x))
    (hμ : ∀ x, (ω : ℂ) ^ 2 * (fold x - c) = -fold (μ x)) :
    ∃ (r : ℚ) (G : closedBall (0 : ℂ) 1 × Circle → M), r.den = 2 ∧ IsClosedEmbedding G ∧
      range G = Θ '' {x | ‖fold x.2 - c‖ ≤ 1 / 4} ∧
      range j ∩ range G = j '' {x | x.1 ∈ range β} ∧
      G '' {x | ‖(x.1 : ℂ)‖ = 1} = j '' {x | x.1 ∈ range β} ∧
      ∀ t, G (solidTorusMeridian t) = j (slopeCurve β r t) := by
  have hfold : ∀ x y : Circle × (ℝ × Circle), ‖fold x.2‖ ≤ 2 → ‖fold y.2‖ ≤ 2 → Θ x = Θ y →
      fold x.2 = fold y.2 := fun x y hx hy h => by
    rcases (hΘ x y hx hy).1 h with rfl | rfl
    · rfl
    · exact (fold_flip _).symm
  have h2 : ∀ x : ℝ × Circle, ‖fold x - c‖ ≤ 1 / 4 → ‖fold x‖ ≤ 2 := fun x hx => by
    linarith [norm_le_norm_add_norm_sub' (fold x) c]
  obtain ⟨ψ, hψ, hψr, hψv⟩ := exists_disc_chart hμc hμμ hμf hμ hΘc
    fun x y hx hy => hΘ x y (h2 _ hx) (h2 _ hy)
  have hψn : ∀ a x, ψ a = Θ x → 4 * conj (fold x.2 - c) = (a.1 : ℂ) ^ 2 * (a.2 : ℂ) →
      4 * ‖fold x.2 - c‖ = ‖(a.1 : ℂ)‖ ^ 2 := fun a x _ h => by
    have := congrArg norm h
    simpa only [norm_mul, norm_pow, Circle.norm_coe, mul_one, Complex.norm_conj,
      Complex.norm_ofNat] using this
  obtain ⟨r, G, hden, -, hG, hGr, hGj, hGT, hGm⟩ := exists_filling_of_boundary hj hψ
    (p := -1) two_ne_zero (isCoprime_one_left.neg_left) (β := β)
    (fun z w => by
      obtain ⟨x, hx, hval⟩ := hψv (circleToDisc z, w)
      obtain ⟨τ, hτ⟩ := hjm (β (z ^ 2 * w ^ (-(-1 : ℤ)))) x (by
        rw [hβ, neg_neg, zpow_one, Circle.coe_inv_eq_conj]
        have h := congrArg conj hval
        simp only [SolidTorusExtension.circleToDisc, map_mul, map_ofNat, Complex.conj_conj,
          map_pow] at h
        simp only [Circle.coe_mul, Circle.coe_pow, map_mul, map_pow]
        push_cast
        linear_combination h / 4)
      exact ⟨τ, hx.trans hτ⟩)
    (fun a ⟨y, hy⟩ => by
      obtain ⟨x, hx, hval⟩ := hψv a
      obtain ⟨x', hxy, hx'⟩ := hjr y
      have hn := hψn a x hx hval
      have ha := mem_closedBall_zero_iff.1 a.1.2
      have hx2 : ‖fold x.2 - c‖ ≤ 1 / 4 := by nlinarith [norm_nonneg (a.1 : ℂ)]
      have he := hfold x x' (h2 _ hx2) (hxy ▸ (mem_holedAnnulus_one.1 y.1.2).1)
        (hx.symm.trans (hy.symm.trans hx'))
      have h3 := hA _ y.1.2
      rw [← hxy, ← he] at h3
      nlinarith [norm_nonneg (a.1 : ℂ)])
    fun u v => by
      obtain ⟨x, hxy, hx⟩ := hjr (β u, v)
      rw [hx]
      refine hψr x (le_of_eq ?_)
      rw [hxy, hβ, add_sub_cancel_left, norm_mul, Circle.norm_coe, Complex.norm_real]
      norm_num
  refine ⟨r, G, hden, hG, hGr.trans ?_, hGj, hGT, hGm⟩
  refine Subset.antisymm ?_ fun _ ⟨x, hx, he⟩ => he ▸ hψr x hx
  rintro _ ⟨a, rfl⟩
  obtain ⟨x, hx, hval⟩ := hψv a
  refine ⟨x, ?_, hx.symm⟩
  have ha := mem_closedBall_zero_iff.1 a.1.2
  show ‖fold x.2 - c‖ ≤ 1 / 4
  nlinarith [hψn a x hx hval, norm_nonneg (a.1 : ℂ)]

/-- A band with a solid torus whose meridian crosses the circles `σ ↦ P ((σ, 1), v)` is a Seifert
manifold over the sphere with three fillings; the denominators of the slopes are the number of
crossings, 2 and 2. -/
theorem exists_isSeifertManifold_of_band {M : Type*} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {P : (Circle × ℝ) × Circle → M} (hPc : Continuous P)
    (hflip : ∀ σ t v, P ((-σ, -t), v⁻¹) = P ((σ, t), v))
    (hker : ∀ x y : (Circle × ℝ) × Circle, |x.1.2| ≤ 1 → |y.1.2| ≤ 1 → P x = P y →
      y = x ∨ y = ((-x.1.1, -x.1.2), x.2⁻¹))
    {φ : closedBall (0 : ℂ) 1 × Circle → M} (hφ : IsClosedEmbedding φ)
    (hcov : ∀ m, m ∈ range φ ∨ ∃ x : (Circle × ℝ) × Circle, |x.1.2| ≤ 1 ∧ P x = m)
    (hmeet : ∀ a (x : (Circle × ℝ) × Circle), |x.1.2| ≤ 1 → φ a = P x →
      ‖(a.1 : ℂ)‖ = 1 ∧ |x.1.2| = 1)
    (hcore : ∀ u v, P ((u, 1), v) ∈ range φ) {p : ℤ} {q : ℕ} (hq : q ≠ 0)
    (hpq : IsCoprime p (q : ℤ))
    (hbd : ∀ z w : Circle, ∃ σ, φ (circleToDisc z, w) = P ((σ, 1), z ^ q * w ^ (-p))) :
    ∃ r₀ r₁ r₂ : ℚ, r₀.den = q ∧ r₁.den = 2 ∧ r₂.den = 2 ∧
      IsSeifertManifold 0 0 [r₀, r₁, r₂] M := by
  obtain ⟨η, hη, hηinv⟩ := exists_rim
  let Θ : Circle × (ℝ × Circle) → M := fun x =>
    P ((x.1, x.2.1 / height x.2.2), η x.2.2)
  have hΘc : Continuous Θ := by
    refine hPc.comp ((continuous_fst.prodMk ?_).prodMk
      (η.continuous.comp (continuous_snd.comp continuous_snd)))
    exact (continuous_fst.comp continuous_snd).div
      (continuous_height.comp (continuous_snd.comp continuous_snd)) fun x => (height_pos _).ne'
  have hΘt : ∀ x : ℝ × Circle, ‖fold x‖ ≤ 2 → |x.1 / height x.2| ≤ 1 := fun x hx => by
    rw [abs_div, abs_of_pos (height_pos _), div_le_one (height_pos _)]
    exact (norm_fold_le_two_iff x).1 hx
  have hΘflip : ∀ σ x, Θ (-σ, BandFold.flip x) = Θ (σ, x) := fun σ x => by
    simp only [Θ, BandFold.flip, height_inv, neg_div, hηinv, hflip]
  have hΘ : ∀ x y : Circle × (ℝ × Circle), ‖fold x.2‖ ≤ 2 → ‖fold y.2‖ ≤ 2 →
      (Θ x = Θ y ↔ y = x ∨ y = (-x.1, BandFold.flip x.2)) := by
    rintro ⟨σ, T, v⟩ ⟨σ', T', v'⟩ hx hy
    refine ⟨fun h => ?_, ?_⟩
    · rcases hker _ _ (hΘt _ hx) (hΘt _ hy) h with e | e <;>
        simp only [Prod.mk.injEq] at e <;> obtain ⟨⟨e1, e2⟩, e3⟩ := e
      · obtain rfl := η.injective e3
        exact Or.inl (by rw [e1, (div_left_inj' (height_pos _).ne').1 e2])
      · rw [← hηinv] at e3
        obtain rfl := η.injective e3
        rw [height_inv, ← neg_div, div_left_inj' (height_pos _).ne'] at e2
        exact Or.inr (by rw [e1, e2, BandFold.flip])
    · rintro (h | h)
      · rw [h]
      · rw [h]
        exact (hΘflip _ _).symm
  have hfold : ∀ x y : Circle × (ℝ × Circle), ‖fold x.2‖ ≤ 2 → ‖fold y.2‖ ≤ 2 → Θ x = Θ y →
      fold x.2 = fold y.2 := fun x y hx hy h => by
    rcases (hΘ x y hx hy).1 h with rfl | rfl
    · rfl
    · exact (fold_flip _).symm
  obtain ⟨j, hj, hjr, hjm⟩ := exists_product_chart isCompact_holedAnnulus_one
    (fun z hz => (mem_holedAnnulus_one.1 hz).1)
    (fun h => by have := (mem_holedAnnulus_one.1 h).2.1; norm_num at this)
    (fun h => by have := (mem_holedAnnulus_one.1 h).2.2; norm_num at this) hΘc hΘ
  -- the outer solid torus
  have hβ0 : ∀ u : Circle, (boundaryCircle 1 0 u : ℂ) = ((2 : ℝ) : ℂ) * (u : ℂ) := fun u => rfl
  obtain ⟨r₀, G₀, hd₀, -, hG₀, hG₀r, hG₀j, hG₀T, hG₀m⟩ :=
    exists_filling_of_boundary hj hφ hq hpq (β := boundaryCircle 1 0) (fun z w => by
      obtain ⟨σ, hσ⟩ := hbd z w
      obtain ⟨v, hv⟩ := η.surjective (z ^ q * w ^ (-p))
      obtain ⟨τ, hτ⟩ := hjm (boundaryCircle 1 0 (z ^ q * w ^ (-p))) (σ, (height v, v))
        (by rw [hη, hv, hβ0]; simp)
      refine ⟨τ, ?_⟩
      rw [hσ, ← hτ]
      simp only [Θ, hv, div_self (height_pos v).ne'])
      (fun a ⟨y, hy⟩ => by
        obtain ⟨x, hxy, hx⟩ := hjr y
        exact (hmeet a _ (hΘt x.2 (hxy ▸ (mem_holedAnnulus_one.1 y.1.2).1))
          (hy.symm.trans hx)).1)
      fun u v => by
        obtain ⟨x, hxy, hx⟩ := hjr (boundaryCircle 1 0 u, v)
        have h2 : |x.2.1| = height x.2.2 := (norm_fold_eq_two_iff x.2).1 (by
          rw [hxy, hβ0]; simp [Circle.norm_coe])
        rw [hx]
        rcases (abs_eq (height_pos _).le).1 h2 with h | h
        · simp only [Θ, h, div_self (height_pos _).ne']
          exact hcore _ _
        · rw [← hΘflip]
          simp only [Θ, BandFold.flip, h, neg_neg, height_inv, div_self (height_pos _).ne']
          exact hcore _ _
  -- the two solid tori of order two
  obtain ⟨r₁, G₁, hd₁, hG₁, hG₁r, hG₁j, hG₁T, hG₁m⟩ :=
    exists_hole_filling hΘc hΘ hj hjr hjm (c := 0) (β := boundaryCircle 1 1) (by norm_num)
      (fun u => (zero_add _).symm)
      (fun z hz => by simpa using (mem_holedAnnulus_one.1 hz).2.1)
      (ω := ⟨Complex.I, by simp [Submonoid.unitSphere]⟩) continuous_id (fun _ => rfl)
      (fun _ => rfl) fun x => by simp
  obtain ⟨r₂, G₂, hd₂, hG₂, hG₂r, hG₂j, hG₂T, hG₂m⟩ :=
    exists_hole_filling hΘc hΘ hj hjr hjm (c := ((3 / 4 : ℝ) : ℂ)) (β := boundaryCircle 1 2)
      (by norm_num)
      (fun u => by
        show holeCentre 1 0 + ((1 / (4 * (1 : ℕ)) : ℝ) : ℂ) * ((u⁻¹ : Circle) : ℂ) = _
        rw [holeCentre_one, show (1 / (4 * ((1 : ℕ) : ℝ))) = 1 / 4 by norm_num])
      (fun z hz => (mem_holedAnnulus_one.1 hz).2.2) (ω := 1) (μ := fun x => (x.1, -x.2))
      (continuous_fst.prodMk continuous_snd.neg) (fun x => by simp)
      (fun x => Prod.ext rfl (Circle.ext (by simp [BandFold.flip])))
      fun x => by
        apply Complex.ext <;> simp [fold]
        ring
  -- assembly
  let G : Fin 3 → closedBall (0 : ℂ) 1 × Circle → M := ![G₀, G₁, G₂]
  let r : Fin 3 → ℚ := ![r₀, r₁, r₂]
  have hd0 : ∀ c : ℂ, ‖c‖ ≤ 3 / 4 →
      Disjoint (range φ) (Θ '' {x | ‖fold x.2 - c‖ ≤ 1 / 4}) := fun c hc => by
    rw [Set.disjoint_left]
    rintro _ ⟨a, rfl⟩ ⟨x, hx, he⟩
    have h1 := norm_le_norm_add_norm_sub' (fold x.2) c
    have hx' : ‖fold x.2 - c‖ ≤ 1 / 4 := hx
    have h3 := (hmeet a _ (hΘt x.2 (by linarith)) he.symm).2
    rw [abs_div, abs_of_pos (height_pos _), div_eq_one_iff_eq (height_pos _).ne'] at h3
    linarith [(norm_fold_eq_two_iff x.2).2 h3]
  have hdisj : ∀ i k, i ≠ k → Disjoint (range (G i)) (range (G k)) := by
    have hc : ‖((3 / 4 : ℝ) : ℂ)‖ ≤ 3 / 4 := by norm_num
    have h01 : Disjoint (range G₀) (range G₁) := by
      rw [hG₀r, hG₁r]; exact hd0 0 (by norm_num)
    have h02 : Disjoint (range G₀) (range G₂) := by rw [hG₀r, hG₂r]; exact hd0 _ hc
    have h12 : Disjoint (range G₁) (range G₂) := by
      rw [hG₁r, hG₂r, Set.disjoint_left]
      rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
      have hx' : ‖fold x.2 - 0‖ ≤ 1 / 4 := hx
      have hy' : ‖fold y.2 - ((3 / 4 : ℝ) : ℂ)‖ ≤ 1 / 4 := hy
      rw [sub_zero] at hx'
      have hy2 := norm_le_norm_add_norm_sub' (fold y.2) ((3 / 4 : ℝ) : ℂ)
      have hn : ‖((3 / 4 : ℝ) : ℂ)‖ = 3 / 4 := by norm_num
      rw [hn] at hy2
      rw [hfold y x (by linarith) (by linarith) he] at hy'
      have h := norm_sub_norm_le ((3 / 4 : ℝ) : ℂ) (fold x.2)
      rw [hn, norm_sub_rev] at h
      linarith
    intro i k hik
    fin_cases i <;> fin_cases k <;>
      first | exact absurd rfl hik | exact h01 | exact h02 | exact h12 | exact h01.symm |
        exact h02.symm | exact h12.symm
  have hcover : range j ∪ ⋃ i, range (G i) = univ := by
    refine eq_univ_of_forall fun m => ?_
    rcases hcov m with h | ⟨⟨⟨σ, t⟩, u⟩, ht, rfl⟩
    · exact Or.inr (mem_iUnion.2 ⟨0, hG₀r.symm ▸ h⟩)
    obtain ⟨v, rfl⟩ := η.surjective u
    have he : P ((σ, t), η v) = Θ (σ, (t * height v, v)) := by
      simp only [Θ, mul_div_cancel_right₀ _ (height_pos v).ne']
    have h2 : ‖fold (t * height v, v)‖ ≤ 2 := by
      rw [norm_fold_le_two_iff, abs_mul, abs_of_pos (height_pos v)]
      exact mul_le_of_le_one_left (height_pos v).le ht
    rw [he]
    by_cases hA : fold (t * height v, v) ∈ holedAnnulus 1
    · obtain ⟨τ, hτ⟩ := hjm ⟨_, hA⟩ (σ, (t * height v, v)) rfl
      exact Or.inl ⟨(⟨_, hA⟩, τ), hτ.symm⟩
    simp only [mem_holedAnnulus_one, not_and_or, not_le] at hA
    rcases hA with h | h | h
    · linarith
    · exact Or.inr (mem_iUnion.2 ⟨1, hG₁r.symm ▸
        mem_image_of_mem Θ (show ‖_ - (0 : ℂ)‖ ≤ 1 / 4 by simpa using h.le)⟩)
    · exact Or.inr (mem_iUnion.2 ⟨2, hG₂r.symm ▸ mem_image_of_mem Θ (show ‖_ - _‖ ≤ _ from h.le)⟩)
  have : Small.{0} M :=
    Manifold.small_of_compactSpace_chartedSpace (EuclideanSpace ℝ (Fin 3)) M
  refine ⟨r₀, r₁, r₂, hd₀, hd₁, hd₂, isSeifertManifold_three_of_gluing (G := G) (r := r)
    ⟨hj, ?_, hdisj, hcover, ?_, ?_, ?_⟩⟩
  all_goals intro i; fin_cases i
  exacts [hG₀, hG₁, hG₂, hG₀j, hG₁j, hG₂j, hG₀T, hG₁T, hG₂T, hG₀m, hG₁m, hG₂m]

/-- A band with a fibred solid torus is a Seifert manifold over the sphere, or the solid torus has
the circles `σ ↦ P ((σ, 1), v)` as meridians. -/
theorem exists_isSeifertManifold_or_meridian {M : Type*} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {P : (Circle × ℝ) × Circle → M} (hPc : Continuous P)
    (hflip : ∀ σ t v, P ((-σ, -t), v⁻¹) = P ((σ, t), v))
    (hker : ∀ x y : (Circle × ℝ) × Circle, |x.1.2| ≤ 1 → |y.1.2| ≤ 1 → P x = P y →
      y = x ∨ y = ((-x.1.1, -x.1.2), x.2⁻¹))
    {φ : closedBall (0 : ℂ) 1 × Circle → M} (hφ : IsClosedEmbedding φ) {p : ℤ} {q : ℕ}
    (hpq : IsCoprime p (q : ℤ))
    (hcov : ∀ m, m ∈ range φ ∨ ∃ x : (Circle × ℝ) × Circle, |x.1.2| ≤ 1 ∧ P x = m)
    (hmeet : ∀ a (x : (Circle × ℝ) × Circle), |x.1.2| ≤ 1 → φ a = P x →
      ‖(a.1 : ℂ)‖ = 1 ∧ |x.1.2| = 1)
    (hbd : ∀ z w : Circle, ∃ v, φ (circleToDisc z, w) = P ((z ^ q * w ^ (-p), 1), v))
    (hcore : ∀ u v, P ((u, 1), v) ∈ range φ) :
    (∃ r₀ r₁ r₂ : ℚ, r₁.den = 2 ∧ r₂.den = 2 ∧ IsSeifertManifold 0 0 [r₀, r₁, r₂] M) ∨
      ∃ ψ : closedBall (0 : ℂ) 1 × Circle → M, IsClosedEmbedding ψ ∧ range ψ = range φ ∧
        (∀ a (x : (Circle × ℝ) × Circle), |x.1.2| ≤ 1 → ψ a = P x →
          ‖(a.1 : ℂ)‖ = 1 ∧ |x.1.2| = 1) ∧
        ∀ d v : Circle, ψ (circleToDisc d, v) = P ((d, 1), v) := by
  have hcd : Continuous circleToDisc := continuous_subtype_val.subtype_mk _
  let ι : Circle × Circle → M := fun y => P ((y.1, 1), y.2)
  have hι : IsClosedEmbedding ι := by
    refine (hPc.comp ((continuous_fst.prodMk continuous_const).prodMk
      continuous_snd)).isClosedEmbedding fun x y h => ?_
    rcases hker ((x.1, 1), x.2) ((y.1, 1), y.2) (by simp) (by simp) h with e | e <;>
      simp only [Prod.mk.injEq] at e
    · exact Prod.ext e.1.1.symm e.2.symm
    · norm_num at e
  have hι2 : ∀ z w : Circle, φ (circleToDisc z, w) ∈ range ι := fun z w => by
    obtain ⟨v, hv⟩ := hbd z w
    exact ⟨(_, v), hv.symm⟩
  let g : C(Circle × Circle, Circle) :=
    ⟨fun x => (invFun ι (φ (circleToDisc x.1, x.2))).2, continuous_snd.comp
      ((show ContinuousOn (invFun ι) (range ι) by
        rw [continuousOn_iff_continuous_domRestrict]
        refine hι.isEmbedding.toHomeomorph.symm.continuous.congr fun x => ?_
        obtain ⟨x, y, rfl⟩ := x
        rw [Set.domRestrict_apply, leftInverse_invFun hι.injective y]
        exact hι.isEmbedding.toHomeomorph.symm_apply_eq.2 rfl).comp_continuous
        (hφ.continuous.comp ((hcd.comp continuous_fst).prodMk continuous_snd))
        fun x => hι2 x.1 x.2)⟩
  have hg : ∀ z w : Circle,
      φ (circleToDisc z, w) = P ((z ^ q * w ^ (-p), 1), g (z, w)) := fun z w => by
    obtain ⟨v, hv⟩ := hbd z w
    simp only [g, ContinuousMap.coe_mk]
    rw [hv, show P ((z ^ q * w ^ (-p), 1), v) = ι (z ^ q * w ^ (-p), v) from rfl,
      leftInverse_invFun hι.injective]
  have hinj : ∀ x : Circle × Circle,
      Injective fun θ : Circle => g (θ ^ p * x.1, θ ^ q * x.2) := by
    intro x η θ h
    have he : ∀ θ : Circle,
        (θ ^ p * x.1) ^ q * (θ ^ q * x.2) ^ (-p) = x.1 ^ q * x.2 ^ (-p) := fun θ => by
      rw [mul_pow, mul_zpow, mul_mul_mul_comm, ← zpow_natCast, ← zpow_natCast, ← zpow_mul,
        ← zpow_mul, ← zpow_add, show p * (q : ℤ) + (q : ℤ) * -p = 0 by ring, zpow_zero, one_mul]
    have h1 := hg (η ^ p * x.1) (η ^ q * x.2)
    have h2 := hg (θ ^ p * x.1) (θ ^ q * x.2)
    rw [he] at h1 h2
    simp only at h
    rw [h, ← h2] at h1
    obtain ⟨h3, h4⟩ := Prod.ext_iff.1 (hφ.injective h1)
    have e1 : η ^ p = θ ^ p := mul_right_cancel (Circle.ext (congrArg Subtype.val h3 :))
    have e2 : η ^ q = θ ^ q := mul_right_cancel h4
    have := eq_one_of_zpow_eq_one hpq (θ := η * θ⁻¹)
      (by rw [mul_zpow, inv_zpow, e1, mul_inv_cancel])
      (by rw [zpow_natCast, mul_pow, inv_pow, e2, mul_inv_cancel])
    exact mul_inv_eq_one.1 this
  obtain ⟨a, b, σ, hab, hσn, hσ⟩ := exists_linear_fibreCoordinate g hinj
  let φ' : closedBall (0 : ℂ) 1 × Circle → M := fun y => φ (σ.symm y)
  have hφ' : IsClosedEmbedding φ' := hφ.comp σ.symm.isClosedEmbedding
  have hφ'r : range φ' = range φ := σ.symm.surjective.range_comp φ
  have hbd' : ∀ z' w' : Circle,
      φ' (circleToDisc z', w') = P ((z' ^ q * w' ^ (-p), 1), z' ^ a * w' ^ b) := by
    intro z' w'
    obtain ⟨⟨⟨d, hd⟩, w⟩, hy⟩ := σ.surjective (circleToDisc z', w')
    have hdn : ‖d‖ = 1 := by
      have h := hσn (⟨d, hd⟩, w)
      rw [hy] at h
      exact h.symm.trans (Circle.norm_coe z')
    obtain ⟨z, rfl⟩ : ∃ z : Circle, (z : ℂ) = d := ⟨⟨d, by simpa [mem_sphere_zero_iff_norm,
      Submonoid.unitSphere] using hdn⟩, rfl⟩
    obtain ⟨z₁, w₁, h1, h2, h3⟩ := hσ z w
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 (hy.symm.trans h1)
    obtain rfl : z' = z₁ := Circle.ext (congrArg Subtype.val e1 :)
    obtain rfl : w' = w₁ := e2
    rw [h2, h3, ← hg]
    exact congrArg φ (σ.symm_apply_eq.2 h1.symm)
  have hmeet' : ∀ y (x : (Circle × ℝ) × Circle), |x.1.2| ≤ 1 → φ' y = P x →
      ‖(y.1 : ℂ)‖ = 1 ∧ |x.1.2| = 1 := fun y x hx h => by
    obtain ⟨h1, h2⟩ := hmeet _ x hx h
    have h3 := hσn (σ.symm y)
    rw [σ.apply_symm_apply] at h3
    exact ⟨h3.trans h1, h2⟩
  have hdrop : ∀ {n : ℕ}, (∃ r₀ r₁ r₂ : ℚ, r₀.den = n ∧ r₁.den = 2 ∧ r₂.den = 2 ∧
      IsSeifertManifold 0 0 [r₀, r₁, r₂] M) → ∃ r₀ r₁ r₂ : ℚ, r₁.den = 2 ∧ r₂.den = 2 ∧
      IsSeifertManifold 0 0 [r₀, r₁, r₂] M :=
    fun ⟨r₀, r₁, r₂, _, h⟩ => ⟨r₀, r₁, r₂, h⟩
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · let e : closedBall (0 : ℂ) 1 × Circle ≃ₜ closedBall (0 : ℂ) 1 × Circle :=
      { toFun := fun y => (⟨conj (y.1 : ℂ), by simp [mem_closedBall_zero_iff.1 y.1.2]⟩, y.2)
        invFun := fun y => (⟨conj (y.1 : ℂ), by simp [mem_closedBall_zero_iff.1 y.1.2]⟩, y.2)
        left_inv := fun y => by simp
        right_inv := fun y => by simp
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    refine Or.inl (hdrop (exists_isSeifertManifold_of_band hPc hflip hker
      (hφ'.comp e.isClosedEmbedding) (by rwa [e.surjective.range_comp, hφ'r])
      (fun y x hx h => ?_) (by rwa [e.surjective.range_comp, hφ'r]) (q := a.natAbs) (p := -b)
      (Int.natAbs_ne_zero.2 ha.ne) ?_ fun z w => ?_))
    · obtain ⟨h1, h2⟩ := hmeet' (e y) x hx h
      exact ⟨by simpa [e] using h1, h2⟩
    · have : IsCoprime a b := by
        rcases hab with h | h
        · exact ⟨p, q, by linarith⟩
        · exact ⟨-p, -q, by linarith⟩
      rw [Int.ofNat_natAbs_of_nonpos ha.le]
      exact this.symm.neg_neg
    · refine ⟨(z⁻¹) ^ q * w ^ (-p), ?_⟩
      have he : e (circleToDisc z, w) = (circleToDisc z⁻¹, w) :=
        Prod.ext (Subtype.ext (Circle.coe_inv_eq_conj z).symm) rfl
      rw [comp_apply, he, hbd', neg_neg, ← zpow_natCast z a.natAbs,
        Int.ofNat_natAbs_of_nonpos ha.le, inv_zpow']
  · refine Or.inr ?_
    have hbq : b * (q : ℤ) = 1 ∨ b * (q : ℤ) = -1 := by simpa using hab
    have hq1 : q = 1 := by
      have : IsUnit (q : ℤ) := isUnit_of_dvd_unit ⟨b, by ring⟩
        (Int.isUnit_iff.2 hbq)
      have := Int.isUnit_iff_natAbs_eq.1 this
      simpa using this
    have hbb : ∀ v : Circle, (v ^ b) ^ b = v := fun v => by
      rw [hq1, Nat.cast_one, mul_one] at hbq
      rcases hbq with rfl | rfl <;> simp
    let e : closedBall (0 : ℂ) 1 × Circle ≃ₜ closedBall (0 : ℂ) 1 × Circle :=
      { toFun := fun y => (⟨(((y.2 ^ b) ^ p : Circle) : ℂ) * (y.1 : ℂ), by
            simp [Circle.norm_coe, mem_closedBall_zero_iff.1 y.1.2]⟩, y.2 ^ b)
        invFun := fun y => (⟨((y.2 ^ (-p) : Circle) : ℂ) * (y.1 : ℂ), by
            simp [Circle.norm_coe, mem_closedBall_zero_iff.1 y.1.2]⟩, y.2 ^ b)
        left_inv := fun y => Prod.ext (Subtype.ext (by
          simp only [← mul_assoc, ← Circle.coe_mul, ← zpow_add, neg_add_cancel, zpow_zero,
            Circle.coe_one, one_mul])) (hbb _)
        right_inv := fun y => Prod.ext (Subtype.ext (by
          simp only [hbb, ← mul_assoc, ← Circle.coe_mul, ← zpow_add, add_neg_cancel, zpow_zero,
            Circle.coe_one, one_mul])) (hbb _)
        continuous_toFun := by
          refine Continuous.prodMk (Continuous.subtype_mk ?_ _)
            ((continuous_zpow b).comp continuous_snd)
          exact (continuous_circleCoe.comp ((continuous_zpow p).comp ((continuous_zpow b).comp
            continuous_snd))).mul (continuous_subtype_val.comp continuous_fst)
        continuous_invFun := by
          refine Continuous.prodMk (Continuous.subtype_mk ?_ _)
            ((continuous_zpow b).comp continuous_snd)
          exact (continuous_circleCoe.comp ((continuous_zpow (-p)).comp continuous_snd)).mul
            (continuous_subtype_val.comp continuous_fst) }
    refine ⟨φ' ∘ e, hφ'.comp e.isClosedEmbedding, by rw [e.surjective.range_comp, hφ'r],
      fun y x hx h => ?_, fun d v => ?_⟩
    · obtain ⟨h1, h2⟩ := hmeet' (e y) x hx h
      exact ⟨by simpa [e, Circle.norm_coe] using h1, h2⟩
    · have he : e (circleToDisc d, v) = (circleToDisc ((v ^ b) ^ p * d), v ^ b) :=
        Prod.ext (Subtype.ext (Circle.coe_mul _ _).symm) rfl
      have h1 : ((v ^ b) ^ p * d) ^ q * (v ^ b) ^ (-p) = d := by
        rw [hq1, pow_one, zpow_neg, mul_comm _ d, mul_inv_cancel_right]
      rw [comp_apply, he, hbd', h1, zpow_zero, one_mul, hbb]
  · refine Or.inl (hdrop (exists_isSeifertManifold_of_band hPc hflip hker hφ' (by rwa [hφ'r])
      hmeet' (by rwa [hφ'r]) (q := a.natAbs) (p := -b) (Int.natAbs_ne_zero.2 ha.ne') ?_
      fun z w => ⟨z ^ q * w ^ (-p), ?_⟩))
    · have : IsCoprime a b := by
        rcases hab with h | h
        · exact ⟨p, q, by linarith⟩
        · exact ⟨-p, -q, by linarith⟩
      rw [Int.natAbs_of_nonneg ha.le]
      exact this.symm.neg_left
    · rw [hbd', neg_neg, ← zpow_natCast z a.natAbs, Int.natAbs_of_nonneg ha.le]

end Manifold3

end
