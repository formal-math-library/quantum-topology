import Canon.Lemmas.ConformalNet.TailAlgebra
import Canon.Lemmas.VonNeumann.FiniteFactor.TracialForm

/-!
# The algebras of an irreducible conformal net are scalar or properly infinite

Suppose an algebra `A(I)` of an irreducible conformal net on separable spaces were a finite factor
other than the scalars. Copies of it at sites accumulating at an interior point tend weakly to
scalars, which gives a tracial vector in its standard form. The vacuum sector axiom represents the
double `D` of a piece of `I` on that standard form. A partition of `A(I)` into `m` equivalent
projections gives, at sites accumulating at the fold of `D`, partitions of the finite factor
`A(D)` into `m²` equivalent projections, so their weak limit is `1/m²`; but the product of two
orthogonal members from the two sides kills the tracial vector.

## Main results

* `ConformalNet.Net.IsConformal.forall_scalar_or_exists_isometry`: scalar, or with a non-unitary
  isometry.
* `ConformalNet.Net.IsConformal.scalar_or_exists_isometry`: the same for two intervals at once.
* `ConformalNet.Net.IsConformal.forall_scalar_or_exists_two_isometries`: scalar, or with two
  isometries of orthogonal ranges.
-/

open Filter Topology Set VonNeumannAlgebra
open scoped InnerProductSpace

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

namespace Interval

variable {c ρ : ℝ}

/-- The sites accumulating at `c` from the right. -/
def site (hρ : 0 < ρ) (c : ℝ) (n : ℕ) : Interval :=
  ⟨c + ρ / ((n : ℝ) + 2), c + ρ / ((n : ℝ) + 1), by gcongr; norm_num⟩

/-- The sites lie to the right of `c`, within `ρ`. -/
theorem lt_site_lo (hρ : 0 < ρ) (c : ℝ) (n : ℕ) :
    c < (site hρ c n).lo ∧ (site hρ c n).hi ≤ c + ρ := by
  refine ⟨lt_add_of_pos_right c (by positivity), add_le_add_right ?_ c⟩
  exact div_le_self hρ.le (by linarith [Nat.cast_nonneg (α := ℝ) n])

/-- The sites tend to `c`. -/
theorem tendsto_site_hi (hρ : 0 < ρ) (c : ℝ) :
    Tendsto (fun n => (site hρ c n).hi) atTop (𝓝 c) := by
  have h : Tendsto (fun n : ℕ => ρ / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  simpa [site] using h.const_add c

/-- A later site lies to the left of an earlier one. -/
theorem site_hi_le (hρ : 0 < ρ) (c : ℝ) {n m : ℕ} (h : n < m) :
    (site hρ c m).hi ≤ (site hρ c n).lo := by
  refine add_le_add_right ?_ c
  have h' : (n : ℝ) + 1 ≤ m := by exact_mod_cast h
  exact div_le_div_of_nonneg_left hρ.le (by positivity) (by linarith)

/-- Different sites have disjoint interiors. -/
theorem disjoint_site (hρ : 0 < ρ) (c : ℝ) {n m : ℕ} (h : n ≠ m) :
    Disjoint (Ioo (site hρ c n).lo (site hρ c n).hi) (Ioo (site hρ c m).lo (site hρ c m).hi) := by
  rw [Set.disjoint_left]
  rintro t ⟨h1, h2⟩ ⟨h3, h4⟩
  rcases h.lt_or_gt with h' | h'
  · linarith [site_hi_le hρ c h']
  · linarith [site_hi_le hρ c h']

end Interval

namespace Net

variable {A : Net}

/-- A finite factor among the algebras makes every one finite. -/
theorem IsIrreducible.isFiniteFactor (hirr : A.IsIrreducible)
    {I J : Interval} (hI : (A.alg I).alg.IsFiniteFactor) : (A.alg J).alg.IsFiniteFactor := by
  refine ⟨fun z hz hz' => ?_, fun v hv hv1 => ?_⟩
  · obtain ⟨k, hk⟩ := (hirr J).inter_commutant.subset ⟨hz, hz'⟩
    exact ⟨k, by rw [← hk, Algebra.algebraMap_eq_smul_one]⟩
  · let f := A.mapHom (Interval.affine J I) (Interval.isPreserving_affine J I)
    have hf : ∀ x, A.map (Interval.affine I J) (f x) = x := fun x => by
      show A.map _ (A.map _ x) = x
      rw [← A.map_comp, Interval.affine_comp_affine_self, A.map_id]
    have h1 : star (⟨v, hv⟩ : (A.alg J).Elements) * ⟨v, hv⟩ = 1 := Subtype.ext hv1
    have h2 := congrArg f h1
    rw [_root_.map_mul, StarHomClass.map_star, _root_.map_one] at h2
    have h3 : f ⟨v, hv⟩ * star (f ⟨v, hv⟩) = 1 :=
      Subtype.ext (hI.mul_star_eq_one _ (f ⟨v, hv⟩).2 (congrArg Subtype.val h2))
    rw [← StarHomClass.map_star, ← _root_.map_mul, ← _root_.map_one f] at h3
    have h4 := congrArg (A.map (Interval.affine I J)) h3
    rw [hf, hf] at h4
    exact congrArg Subtype.val h4

variable (hA : A.IsConformal) (hirr : A.IsIrreducible)

include hA hirr

/-- A finite algebra other than the scalars has a tracial vector in each standard form. -/
theorem IsConformal.exists_tracial_vector {I : Interval}
    [TopologicalSpace.SeparableSpace (A.alg I).space] [Nontrivial (A.alg I).space]
    (hM : (A.alg I).alg.IsFiniteFactor)
    (hns : ∃ x ∈ (A.alg I).alg, ∀ c : ℂ, x ≠ c • (1 : (A.alg I).space →L[ℂ] (A.alg I).space))
    (S : StandardForm (A.alg I).alg) :
    ∃ Ω : S.space, Ω ≠ 0 ∧ ∀ p, IsStarProjection p → (S.right p).unop Ω = S.rep p Ω := by
  set c := (I.lo + I.hi) / 2 with hc
  have hρ : 0 < (I.hi - I.lo) / 4 := by linarith [I.lt]
  have hK : ∀ n, I.lo ≤ (Interval.site hρ c n).lo ∧ (Interval.site hρ c n).hi ≤ I.hi := fun n => by
    have h := Interval.lt_site_lo hρ c n
    have := I.lt
    constructor <;> linarith [h.1, h.2]
  let g : ℕ → Interval.Emb I I := fun n =>
    (Interval.Emb.incl (hK n).1 (hK n).2).comp (Interval.affine I (Interval.site hρ c n))
  have hg : ∀ n, (g n).IsPreserving := fun n => (Interval.Emb.isPreserving_comp _ _).2
    (iff_of_true (Interval.Emb.isPreserving_incl _ _) (Interval.isPreserving_affine _ _))
  have hgr : ∀ n, (g n).range ⊆ Icc (Interval.site hρ c n).lo (Interval.site hρ c n).hi := by
    rintro n _ ⟨x, rfl⟩
    exact (Interval.affine I (Interval.site hρ c n) x).2
  let α : ℕ → (A.alg I).Elements →⋆ₐ[ℂ] ((A.alg I).space →L[ℂ] (A.alg I).space) := fun n =>
    (A.alg I).alg.toStarSubalgebra.subtype.comp (A.mapHom (g n) (hg n))
  set U : Ultrafilter ℕ := Ultrafilter.of Filter.cofinite
  have hU : (U : Filter ℕ) ≤ Filter.cofinite := Ultrafilter.of_le _
  have hint : ∀ n, interior (g n).range ⊆
      Ioo (Interval.site hρ c n).lo (Interval.site hρ c n).hi := fun n =>
    (interior_mono (hgr n)).trans interior_Icc.subset
  have h : TailHoms (A.alg I).alg α U := by
    refine ⟨fun n x => (A.mapHom (g n) (hg n) x).2, fun n m hnm x y => ?_, hU, fun x => ?_⟩
    · exact hA.commute_val (g n) (g m)
        ((Interval.disjoint_site hρ c hnm).mono (hint n) (hint m)) x y
    refine hA.exists_tendsto_scalar hirr (c := c) (by linarith [I.lt]) (by linarith [I.lt]) U
      (fun n => A.map (g n) x) (C := ‖x.1‖) (fun n => (A.map_normal (g n)).1 x)
      fun L h₁ h₂ hcL => ?_
    have hev : ∀ᶠ n in atTop, Disjoint (interior (g n).range)
        (interior (Interval.Emb.incl (I := L) (J := I) h₁ h₂).range) := by
      rcases not_and_or.1 hcL with hcL | hcL <;> push Not at hcL
      · filter_upwards [(Interval.tendsto_site_hi hρ c).eventually_lt_const hcL] with n hn
        refine Set.disjoint_left.2 fun t ht ht' => ?_
        have h1 := (interior_subset ht')
        rw [Interval.Emb.range_incl] at h1
        linarith [(hint n ht).2, h1.1]
      · refine Eventually.of_forall fun n => Set.disjoint_left.2 fun t ht ht' => ?_
        have h1 := (interior_subset ht')
        rw [Interval.Emb.range_incl] at h1
        linarith [(hint n ht).1, (Interval.lt_site_lo hρ c n).1, h1.2]
    filter_upwards [hU (Nat.cofinite_eq_atTop ▸ hev)] with n hn z
    exact hA.commute_val (g n) _ hn x z
  exact h.exists_tracial_vector hM hns S

/-- **Scalar or infinite.** On separable spaces every algebra of an irreducible conformal net
consists of scalars or has a non-unitary isometry. -/
theorem IsConformal.forall_scalar_or_exists_isometry (I : Interval) :
    (∀ x ∈ (A.alg I).alg, ∃ c : ℂ, x = c • (1 : (A.alg I).space →L[ℂ] (A.alg I).space)) ∨
      ∃ v ∈ (A.alg I).alg, star v * v = 1 ∧ v * star v ≠ 1 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hns, hfin⟩ := hcon
  have hM : (A.alg I).alg.IsFiniteFactor := by
    refine ⟨fun z hz hz' => ?_, hfin⟩
    obtain ⟨k, hk⟩ := (hirr I).inter_commutant.subset ⟨hz, hz'⟩
    exact ⟨k, by rw [← hk, Algebra.algebraMap_eq_smul_one]⟩
  obtain ⟨x₀, hx₀, hx₀'⟩ := hns
  have : Nontrivial (A.alg I).space := by
    by_contra hn
    rw [not_nontrivial_iff_subsingleton] at hn
    exact hx₀' 0 (ContinuousLinearMap.ext fun v => Subsingleton.elim _ _)
  have := hA.separable I
  obtain ⟨m, hm, e, he⟩ := hM.exists_isUniformPartition ⟨x₀, hx₀, hx₀'⟩
  -- the vacuum sector of the left half
  let μ := (I.lo + I.hi) / 2
  have hμ : I.lo < μ ∧ μ < I.hi := by
    constructor <;> simp only [μ] <;> linarith [I.lt]
  obtain ⟨S, Φ, hΦn, hΦσ, hΦτ⟩ := hA.vacuumSectorLo I hμ.1 hμ.2
  obtain ⟨Ω, hΩ0, hΩ⟩ := hA.exists_tracial_vector hirr hM ⟨x₀, hx₀, hx₀'⟩ S
  let J := I.initial hμ.1
  let D := J.doubleLo
  have := hA.separable D
  let σ : Interval.Emb J D := Interval.Emb.incl (J := J.doubleLo)
    (by simp only [Interval.doubleLo, J, Interval.initial]; linarith [hμ.1]) (le_refl μ)
  have hΦσ' : ∀ x, Φ (A.map σ x) =
      S.rep (A.map (Interval.Emb.incl (I := J) (J := I) (le_refl I.lo) hμ.2.le) x) := hΦσ
  have hρ : 0 < J.hi - J.lo := sub_pos.2 J.lt
  let K := fun n => Interval.site hρ J.lo n
  have hK : ∀ n, J.lo ≤ (K n).lo ∧ (K n).hi ≤ J.hi := fun n => by
    have h := Interval.lt_site_lo hρ J.lo n
    exact ⟨h.1.le, h.2.trans_eq (add_sub_cancel _ _)⟩
  let g : ℕ → Interval.Emb I J := fun n =>
    (Interval.Emb.incl (hK n).1 (hK n).2).comp (Interval.affine I (K n))
  have hg : ∀ n, (g n).IsPreserving := fun n => (Interval.Emb.isPreserving_comp _ _).2
    (iff_of_true (Interval.Emb.isPreserving_incl _ _) (Interval.isPreserving_affine _ _))
  have hl : ∀ n, (σ.comp (g n)).IsPreserving := fun n =>
    (Interval.Emb.isPreserving_comp _ _).2 (iff_of_true (Interval.Emb.isPreserving_incl _ _) (hg n))
  have hr : ∀ n, ¬ (J.reflectLo.comp (g n)).IsPreserving := fun n h =>
    Interval.Emb.not_isPreserving_reflectLo J (((Interval.Emb.isPreserving_comp _ _).1 h).2 (hg n))
  have hrl : ∀ n, (σ.comp (g n)).range ⊆ Icc (K n).lo (K n).hi := by
    rintro n _ ⟨x, rfl⟩
    exact (Interval.affine I (K n) x).2
  have hrr : ∀ n, (J.reflectLo.comp (g n)).range ⊆
      Icc (2 * J.lo - (K n).hi) (2 * J.lo - (K n).lo) := by
    rintro n _ ⟨x, rfl⟩
    obtain ⟨h1, h2⟩ := (Interval.affine I (K n) x).2
    exact ⟨sub_le_sub_left h2 _, sub_le_sub_left h1 _⟩
  -- the algebras and partitions of the sites
  let fl : ∀ n, (A.alg I).Elements →⋆ₐ[ℂ] ((A.alg D).space →L[ℂ] (A.alg D).space) := fun n =>
    (A.alg D).alg.toStarSubalgebra.subtype.comp (A.mapHom (σ.comp (g n)) (hl n))
  let fr : ∀ n, (A.alg I).Elements →ₗ[ℂ] ((A.alg D).space →L[ℂ] (A.alg D).space) := fun n =>
    (A.alg D).alg.toStarSubalgebra.subtype.toAlgHom.toLinearMap.comp
      (A.map (J.reflectLo.comp (g n)))
  let G : ℕ → Set ((A.alg D).space →L[ℂ] (A.alg D).space) := fun n =>
    Set.range (fl n) ∪ Set.range (fr n)
  have hGstar : ∀ n, ∀ y ∈ G n, star y ∈ G n := by
    rintro n _ (⟨y, rfl⟩ | ⟨y, rfl⟩)
    · exact Or.inl ⟨star y, StarHomClass.map_star (fl n) y⟩
    · exact Or.inr ⟨star y, congrArg Subtype.val (A.map_star (J.reflectLo.comp (g n)) y)⟩
  have hGM : ∀ n, StarAlgebra.adjoin ℂ (G n) ≤ (A.alg D).alg.toStarSubalgebra := fun n =>
    StarAlgebra.adjoin_le (by
      rintro _ (⟨y, rfl⟩ | ⟨y, rfl⟩)
      · exact (A.map (σ.comp (g n)) y).2
      · exact (A.map (J.reflectLo.comp (g n)) y).2)
  have hcl : ∀ n n', n ≠ n' → ∀ {t : ℝ}, t ∈ Ioo (K n).lo (K n).hi →
      t ∉ Ioo (K n').lo (K n').hi ∧ t ∉ Ioo (2 * J.lo - (K n').hi) (2 * J.lo - (K n').lo) := by
    intro n n' hnn t ht
    refine ⟨Set.disjoint_left.1 (Interval.disjoint_site hρ J.lo hnn) ht, fun ht' => ?_⟩
    linarith [(Interval.lt_site_lo hρ J.lo n).1, (Interval.lt_site_lo hρ J.lo n').1, ht.1, ht'.2]
  have hcr : ∀ n n', n ≠ n' → ∀ {t : ℝ}, t ∈ Ioo (2 * J.lo - (K n).hi) (2 * J.lo - (K n).lo) →
      t ∉ Ioo (2 * J.lo - (K n').hi) (2 * J.lo - (K n').lo) := by
    intro n n' hnn t ht ht'
    exact Set.disjoint_left.1 (Interval.disjoint_site hρ J.lo hnn)
      (show 2 * J.lo - t ∈ Ioo (K n).lo (K n).hi from
        ⟨by linarith [ht.2], by linarith [ht.1]⟩)
      (show 2 * J.lo - t ∈ Ioo (K n').lo (K n').hi from
        ⟨by linarith [ht'.2], by linarith [ht'.1]⟩)
  have hil := fun n => (interior_mono (hrl n)).trans interior_Icc.subset
  have hir := fun n => (interior_mono (hrr n)).trans interior_Icc.subset
  have hGcomm : ∀ n n', n ≠ n' → ∀ y ∈ G n, ∀ z ∈ G n', y * z = z * y := by
    intro n n' hnn
    rintro _ (⟨y, rfl⟩ | ⟨y, rfl⟩) _ (⟨z, rfl⟩ | ⟨z, rfl⟩)
    · exact hA.commute_val _ _ (Set.disjoint_left.2 fun t h1 h2 =>
        (hcl n n' hnn (hil n h1)).1 (hil n' h2)) y z
    · exact hA.commute_val _ _ (Set.disjoint_left.2 fun t h1 h2 =>
        (hcl n n' hnn (hil n h1)).2 (hir n' h2)) y z
    · exact hA.commute_val _ _ (Set.disjoint_left.2 fun t h1 h2 =>
        (hcl n' n hnn.symm (hil n' h2)).2 (hir n h1)) y z
    · exact hA.commute_val _ _ (Set.disjoint_left.2 fun t h1 h2 =>
        hcr n n' hnn (hir n h1) (hir n' h2)) y z
  let y : ℕ → Fin m × Fin m → (A.alg D).space →L[ℂ] (A.alg D).space := fun n ab =>
    fl n ⟨e ab.1, he.mem _⟩ * fr n ⟨e ab.2, he.mem _⟩
  have hpl : ∀ n, IsUniformPartition (fl n).range fun a => fl n ⟨e a, he.mem a⟩ := fun n =>
    he.map (fl n)
  have hpr : ∀ n, IsUniformPartition (StarAlgebra.adjoin ℂ (Set.range (fr n)))
      fun a => fr n ⟨e a, he.mem a⟩ := fun n =>
    he.mapRev (fr n) (fun x => StarAlgebra.subset_adjoin ℂ _ ⟨x, rfl⟩)
      (congrArg Subtype.val (A.map_one (J.reflectLo.comp (g n))))
      (fun x => congrArg Subtype.val (A.map_star (J.reflectLo.comp (g n)) x))
      fun x x' => congrArg Subtype.val (A.map_mul_rev _ (hr n) x x')
  have hrange : ∀ n, ∀ y ∈ Set.range (fr n), star y ∈ Set.range (fr n) := by
    rintro n _ ⟨x, rfl⟩
    exact ⟨star x, congrArg Subtype.val (A.map_star (J.reflectLo.comp (g n)) x)⟩
  have hsite : IndependentSites (A.alg D).alg (fun n => StarAlgebra.adjoin ℂ (G n)) y := by
    refine ⟨hGM, fun n n' hnn a ha b hb => commute_adjoin (hGstar n) (hGcomm n n' hnn) ha hb,
      fun n => ?_⟩
    refine (hpl n).prod (hpr n) ?_ ?_ fun a ha b hb => ?_
    · rintro _ ⟨x, rfl⟩
      exact StarAlgebra.subset_adjoin ℂ _ (Or.inl ⟨x, rfl⟩)
    · exact StarAlgebra.adjoin_le fun x hx => StarAlgebra.subset_adjoin ℂ _ (Or.inr hx)
    · refine (commute_adjoin (hrange n) ?_ hb (StarAlgebra.subset_adjoin ℂ _ ha)).symm
      rintro _ ⟨x, rfl⟩ _ ⟨x', rfl⟩
      exact hA.commute_val _ _ (Set.disjoint_left.2 fun t h1 h2 => by
        linarith [(hir n h1).2, (hil n h2).1, (Interval.lt_site_lo hρ J.lo n).1]) x x'
  let a₀ : Fin m := ⟨0, by omega⟩
  let b₀ : Fin m := ⟨1, by omega⟩
  have hab : a₀ ≠ b₀ := fun h => by simp [a₀, b₀] at h
  set U : Ultrafilter ℕ := Ultrafilter.of Filter.cofinite
  have hU : (U : Filter ℕ) ≤ Filter.cofinite := Ultrafilter.of_le _
  let ys : ℕ → (A.alg D).Elements := fun n => ⟨y n (a₀, b₀), hGM n ((hsite.part n).mem _)⟩
  have hys : ∀ n, ‖(ys n).1‖ ≤ 1 := fun n => ((hsite.part n).isStarProjection _).norm_le
  have hcD : D.lo < J.lo ∧ J.lo < D.hi := by
    simp only [D, J, Interval.doubleLo, Interval.initial]
    constructor <;> linarith [hμ.1]
  obtain ⟨k, hk⟩ := hA.exists_tendsto_scalar hirr hcD.1 hcD.2 U ys hys fun L h₁ h₂ hcL => by
    have hev : ∀ᶠ n in atTop, ∀ t, t ∈ L.carrier →
        t ∉ Ioo (K n).lo (K n).hi ∧ t ∉ Ioo (2 * J.lo - (K n).hi) (2 * J.lo - (K n).lo) := by
      rcases not_and_or.1 hcL with hcL | hcL <;> push Not at hcL
      · filter_upwards [(Interval.tendsto_site_hi hρ J.lo).eventually_lt_const hcL] with n hn t ht
        refine ⟨fun h => ?_, fun h => ?_⟩
        · linarith [h.2, ht.1]
        · linarith [h.2, ht.1, (Interval.lt_site_lo hρ J.lo n).1]
      · filter_upwards [(Interval.tendsto_site_hi hρ J.lo).eventually_lt_const
          (show J.lo < 2 * J.lo - L.hi by linarith)] with n hn t ht
        refine ⟨fun h => ?_, fun h => ?_⟩
        · linarith [h.1, ht.2, (Interval.lt_site_lo hρ J.lo n).1]
        · linarith [h.1, ht.2]
    filter_upwards [hU (Nat.cofinite_eq_atTop ▸ hev)] with n hn z
    set w := (A.map (Interval.Emb.incl h₁ h₂) z).1
    have hz : ∀ t ∈ interior (Interval.Emb.incl (I := L) (J := D) h₁ h₂).range, t ∈ L.carrier :=
      fun t ht => (Interval.Emb.range_incl h₁ h₂).subset (interior_subset ht)
    have e1 : fl n ⟨e a₀, he.mem _⟩ * w = w * fl n ⟨e a₀, he.mem _⟩ :=
      hA.commute_val _ _ (Set.disjoint_left.2 fun t h1 h2 => (hn t (hz t h2)).1 (hil n h1)) _ z
    have e2 : fr n ⟨e b₀, he.mem _⟩ * w = w * fr n ⟨e b₀, he.mem _⟩ :=
      hA.commute_val _ _ (Set.disjoint_left.2 fun t h1 h2 => (hn t (hz t h2)).2 (hir n h1)) _ z
    show fl n _ * fr n _ * w = w * (fl n _ * fr n _)
    rw [mul_assoc, e2, ← mul_assoc, e1, mul_assoc]
  have : Nontrivial (A.alg D).space := by
    by_contra hn
    rw [not_nontrivial_iff_subsingleton] at hn
    refine hΩ0 ?_
    have h1 : (1 : (A.alg D).Elements) = 0 :=
      Subtype.ext (ContinuousLinearMap.ext fun v => Subsingleton.elim _ _)
    have h2 := congrArg (fun T : S.space →L[ℂ] S.space => T Ω) (congrArg Φ h1)
    rwa [_root_.map_one, map_zero, one_apply_eq_self, zero_apply] at h2
  have hkval : k = (Fintype.card (Fin m × Fin m) : ℂ)⁻¹ :=
    (IsIrreducible.isFiniteFactor hirr hM).eq_inv_card hsite hU (a₀, b₀) hk
  -- the products kill the tracial vector
  have hzero : ∀ n, Φ (ys n) Ω = 0 := fun n => by
    set jI := Interval.Emb.incl (I := J) (J := I) (le_refl I.lo) hμ.2.le
    let φ : (A.alg I).Elements →⋆ₐ[ℂ] (A.alg I).Elements :=
      (A.mapHom jI (Interval.Emb.isPreserving_incl _ _)).comp (A.mapHom (g n) (hg n))
    have hys' : ys n = A.map σ (A.map (g n) ⟨e a₀, he.mem _⟩) *
        A.map J.reflectLo (A.map (g n) ⟨e b₀, he.mem _⟩) := by
      rw [← A.map_comp, ← A.map_comp]
      rfl
    have hp : IsStarProjection (φ ⟨e b₀, he.mem _⟩) :=
      ⟨by
        rw [IsIdempotentElem, ← _root_.map_mul]
        exact congrArg φ (Subtype.ext (he.isStarProjection _).isIdempotentElem.eq),
       by
        rw [isSelfAdjoint_iff, ← StarHomClass.map_star]
        exact congrArg φ (Subtype.ext (he.isStarProjection _).isSelfAdjoint.star_eq)⟩
    rw [hys', _root_.map_mul, hΦσ', hΦτ, mul_apply_eq_comp]
    show S.rep (φ ⟨e a₀, he.mem _⟩) ((S.right (φ ⟨e b₀, he.mem _⟩)).unop Ω) = 0
    rw [hΩ _ hp, ← S.rep_mul_apply, ← _root_.map_mul,
      show (⟨e a₀, he.mem _⟩ * ⟨e b₀, he.mem _⟩ : (A.alg I).Elements) = 0 from
        Subtype.ext (he.mul_eq_zero _ _ hab), map_zero, map_zero, zero_apply]
  have hlim := IsNormalMap.tendsto Φ hΦn (l := (U : Filter ℕ)) (g := ys) (g₀ := k • 1)
    (r := 1) (Eventually.of_forall hys) (by
      rw [ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto]
      intro u v
      show Tendsto (fun n => ⟪v, (ys n).1 u⟫_ℂ) U (𝓝 ⟪v, (k • (1 : (A.alg D).Elements)).1 u⟫_ℂ)
      convert hk v u using 2
      show ⟪v, (k • (1 : (A.alg D).space →L[ℂ] (A.alg D).space)) u⟫_ℂ = _
      rw [smul_apply, one_apply_eq_self, inner_smul_right]) Ω Ω
  simp only [hzero, inner_zero_right] at hlim
  have hval := tendsto_nhds_unique hlim tendsto_const_nhds
  rw [map_smul, _root_.map_one, smul_apply, one_apply_eq_self, inner_smul_right,
    mul_eq_zero] at hval
  refine hval.elim (fun h0 => ?_) (inner_self_ne_zero.2 hΩ0)
  rw [h0, eq_comm, inv_eq_zero, Nat.cast_eq_zero, Fintype.card_prod, Fintype.card_fin] at hkval
  exact absurd hkval (Nat.mul_ne_zero (by omega) (by omega))

/-- Either every element of `A(I)` is a scalar or `A(J)` has a non-unitary isometry. -/
theorem IsConformal.scalar_or_exists_isometry (I J : Interval) :
    (∀ x : (A.alg I).Elements, ∃ c : ℂ, x = c • 1) ∨
      ∃ v : (A.alg J).Elements, star v * v = 1 ∧ v * star v ≠ 1 := by
  refine (hA.forall_scalar_or_exists_isometry hirr J).imp (fun h x => ?_) fun ⟨v, hv, h1, h2⟩ =>
    ⟨⟨v, hv⟩, Subtype.ext h1, fun h => h2 (congrArg Subtype.val h)⟩
  obtain ⟨c, hc⟩ := h _ (A.map (Interval.affine I J) x).2
  refine ⟨c, ?_⟩
  calc x = A.map (Interval.affine J I) (A.map (Interval.affine I J) x) := by
        rw [← A.map_comp, Interval.affine_comp_affine_self, A.map_id]
    _ = A.map (Interval.affine J I) (c • 1) := congrArg _ (Subtype.ext hc)
    _ = c • 1 := by rw [map_smul, A.map_one]

/-- **Scalar or properly infinite.** On separable spaces every algebra of an irreducible conformal
net consists of scalars or contains two isometries with orthogonal ranges. -/
theorem IsConformal.forall_scalar_or_exists_two_isometries (I : Interval) :
    (∀ x ∈ (A.alg I).alg, ∃ c : ℂ, x = c • (1 : (A.alg I).space →L[ℂ] (A.alg I).space)) ∨
      ∃ s ∈ (A.alg I).alg, ∃ t ∈ (A.alg I).alg,
        star s * s = 1 ∧ star t * t = 1 ∧ star s * t = 0 := by
  refine (hA.forall_scalar_or_exists_isometry hirr I).imp_right fun ⟨v, hv, h1, h2⟩ => ?_
  refine VonNeumannAlgebra.exists_two_isometries (A.alg I).alg (fun z hz hz' => ?_) hv h1 h2
  obtain ⟨k, hk⟩ := (hirr I).inter_commutant.subset ⟨hz, hz'⟩
  exact ⟨k, by rw [← hk, Algebra.algebraMap_eq_smul_one]⟩

end Net

end ConformalNet

end
