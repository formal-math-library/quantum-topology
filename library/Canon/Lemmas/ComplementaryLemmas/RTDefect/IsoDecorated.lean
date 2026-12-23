/-
Isomorphisms of decorated complexes keep the directions of walls.
-/
import Canon.Lemmas.ComplementaryLemmas.RTDefect.WallComponents
import Canon.Lemmas.DefectTQFT.TrivialRT.Decorate.EdgePath

/-!
# Isomorphisms as maps of decorated spheres

An isomorphism of decorated complexes is a piecewise linear homeomorphism of their realisations that
keeps the labels and the orientation of the strata.  So it is a map of the decorated sphere: it
keeps the directions of the walls and the signs of the points.

## Main results

* `ComplementaryLemmas.RTDefect.toHomeomorph_mem_decoratedGroup`: isomorphisms are maps of decorated
  spheres.
-/

open Set Filter Topology DefectTQFT DefectTQFT.StratifiedComplex DefectTQFT.RTDefect
open FurtherNotions.RTDefect

universe u

namespace ComplementaryLemmas.RTDefect

/-- A continuous selection of finitely many affine maps of the line is one of them on the right of
a point. -/
theorem exists_affineMap_right {W : Type*} [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
    [T2Space W] [IsTopologicalAddGroup W] [ContinuousSMul ℝ W] {φ : ℝ → W} (hφ : Continuous φ)
    {r s : ℝ} (hrs : r < s) {A : Set (ℝ →ᵃ[ℝ] W)} (hA : A.Finite)
    (h : ∀ t ∈ Ico r s, ∃ a ∈ A, φ t = a t) : ∃ a ∈ A, ∃ s' > r, ∀ t ∈ Ico r s', φ t = a t := by
  have hline (a : ℝ →ᵃ[ℝ] W) (x t u : ℝ) (hut : u ≠ t) :
      a x = AffineMap.lineMap (a t) (a u) ((x - t) / (u - t)) := by
    rw [← a.apply_lineMap]
    congr 1
    simp [AffineMap.lineMap_apply, div_mul_cancel₀ _ (sub_ne_zero.2 hut)]
  have hc (a : ℝ →ᵃ[ℝ] W) : Continuous a := by
    have e : ⇑a = AffineMap.lineMap (a 0) (a 1) := funext fun t => by
      simpa using hline a t 0 1 one_ne_zero
    exact e ▸ AffineMap.lineMap_continuous
  have hne : ∀ᶠ s' in 𝓝[>] r, ∀ a ∈ A, ∀ a' ∈ A, a ≠ a' → ∀ t ∈ Ioo r s', a t ≠ a' t := by
    refine (eventually_all_finite hA).2 fun a _ => (eventually_all_finite hA).2 fun a' _ => ?_
    by_cases h : ∃ t > r, a t = a' t
    · obtain ⟨t, ht, e⟩ := h
      filter_upwards [Ioo_mem_nhdsGT ht] with s' hs' hne u hu e'
      refine hne (AffineMap.ext fun x => ?_)
      have hut : u ≠ t := (hu.2.trans hs'.2).ne
      rw [hline a x t u hut, hline a' x t u hut, e, e']
    · push Not at h
      exact .of_forall fun s' _ u hu => h u hu.1
  obtain ⟨s', hs', hss'⟩ := (hne.and (Ioo_mem_nhdsGT hrs)).exists
  obtain ⟨t₀, ht₀⟩ := exists_between hss'.1
  obtain ⟨a, ha, e⟩ := h t₀ ⟨ht₀.1.le, ht₀.2.trans hss'.2⟩
  have hI : ∀ t ∈ Ioo r s', φ t = a t := by
    by_contra! h'
    obtain ⟨t₁, ht₁, e₁⟩ := h'
    have hcov : ∀ t ∈ Ioo r s', ∃ a' ∈ A, φ t = a' t := fun t ht =>
      h t ⟨ht.1.le, ht.2.trans hss'.2⟩
    obtain ⟨t, ht, h₁, h₂⟩ := isPreconnected_closed_iff.1 isPreconnected_Ioo {t | φ t = a t}
      (⋃ a' ∈ A \ {a}, {t | φ t = a' t}) (isClosed_eq hφ (hc a))
      ((hA.subset sdiff_subset).isClosed_biUnion fun a' ha' => isClosed_eq hφ (hc a'))
      (fun t ht => by
        obtain ⟨a', ha', e'⟩ := hcov t ht
        by_cases h : a' = a
        · exact .inl (h ▸ e')
        · exact .inr (mem_biUnion ⟨ha', h⟩ e')) ⟨t₀, ht₀, e⟩ (by
        obtain ⟨a', ha', e'⟩ := hcov t₁ ht₁
        exact ⟨t₁, ht₁, mem_biUnion ⟨ha', fun h => e₁ (h ▸ e')⟩ e'⟩)
    obtain ⟨a', ha', e'⟩ := mem_iUnion₂.1 h₂
    exact hs' a ha a' ha'.1 (Ne.symm ha'.2) t ht (h₁.symm.trans e')
  refine ⟨a, ha, s', hss'.1, fun t ht => ?_⟩
  rcases ht.1.eq_or_lt with rfl | h
  · have h := (isClosed_eq hφ (hc a)).closure_subset_iff.2 hI
    rw [closure_Ioo hss'.1.ne] at h
    exact h (left_mem_Icc.2 hss'.1.le)
  · exact hI t ⟨h, ht.2⟩

variable {L : Fin 4 → Type u} {S : StratifiedComplex L 1} {a b : ℕ}

/-- Near a point of an edge a map of a decorated sphere is affine on each side. -/
theorem eventually_isAffineOnHull (f : S.Iso S) (hab : a ≠ b) (h : {a, b} ∈ S.faces) {x : S.Space}
    (hx : S.support x.1 ⊆ {a, b}) : ∀ᶠ y in 𝓝 x, S.support y.1 ⊆ {a, b} → x.1 b < y.1 b →
      IsAffineOnHull f.toHomeomorph ![x, y] := by
  obtain ⟨hr, hxe⟩ := eq_edgePoint h hab hx
  set r := x.1 b
  rcases hr.2.eq_or_lt with hr1 | hr1
  · refine .of_forall fun y hy hxy => ?_
    linarith [(eq_edgePoint h hab hy).1.2]
  obtain ⟨u, hu, A, hA⟩ := f.isPL x
  have hc : ∀ᶠ t in 𝓝 r, edgePoint h t ∈ u :=
    (continuous_edgePoint h).continuousAt.eventually (by rwa [hxe])
  obtain ⟨s, hs, hsu⟩ : ∃ s > r, ∀ t ∈ Ico r s, t ∈ Icc (0 : ℝ) 1 ∧ edgePoint h t ∈ u := by
    obtain ⟨l, s, hs, hsu⟩ := mem_nhds_iff_exists_Ioo_subset.1 (hc.and (gt_mem_nhds hr1))
    exact ⟨s, hs.2, fun t ht => have ht' := hsu ⟨hs.1.trans_le ht.1, ht.2⟩
      ⟨⟨hr.1.trans ht.1, ht'.2.le⟩, ht'.1⟩⟩
  let e : ℝ →ᵃ[ℝ] (ℕ → ℝ) := AffineMap.lineMap (Pi.single a 1) (Pi.single b 1)
  obtain ⟨g, -, s', hs', hg⟩ := exists_affineMap_right
    (φ := fun t => (f.toHomeomorph (edgePoint h t)).1)
    (continuous_subtype_val.comp (f.toHomeomorph.continuous.comp (continuous_edgePoint h))) hs
    (A := (fun g : (ℕ → ℝ) →ᵃ[ℝ] (ℕ → ℝ) => g.comp e) '' (A : Set _)) (A.finite_toSet.image _)
    fun t ht => by
      obtain ⟨g, hg, e'⟩ := hA _ (hsu t ht).2
      refine ⟨_, mem_image_of_mem _ hg, e'.trans ?_⟩
      simp [e, edgePoint, projIcc_of_mem _ (hsu t ht).1]
  have hy : ∀ᶠ y in 𝓝 x, y.1 b < s' := by
    have hc : Continuous fun y : S.Space => y.1 b :=
      (continuous_apply b).comp continuous_subtype_val
    exact hc.continuousAt.eventually (gt_mem_nhds hs')
  filter_upwards [hy] with y hys hy hxy w hw
  obtain ⟨hy1, hye⟩ := eq_edgePoint h hab hy
  have hw1 : w 0 + w 1 = 1 := by simpa using hw.2
  have hw0 := hw.1 0
  have hw0' := hw.1 1
  have he {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : (edgePoint h t).1 = e t := by
    simp [e, edgePoint, projIcc_of_mem _ ht]
  have ht : w 0 * r + w 1 * y.1 b ∈ Icc r (y.1 b) := by
    constructor <;> nlinarith
  have key (g : ℝ →ᵃ[ℝ] (ℕ → ℝ)) : g (w 0 * r + w 1 * y.1 b) = w 0 • g r + w 1 • g (y.1 b) := by
    simpa using affineMap_sum_smul g w (by simpa using hw.2) ![r, y.1 b]
  refine ⟨edgePoint h (w 0 * r + w 1 * y.1 b), ?_, ?_⟩
  · rw [he ⟨hr.1.trans ht.1, ht.2.trans hy1.2⟩, key e, ← he hr, ← he hy1, hxe, hye]
    simp
  · have h₁ := hg _ ⟨ht.1, ht.2.trans_lt hys⟩
    have h₂ := hg _ ⟨le_rfl, hs'⟩
    have h₃ := hg _ ⟨hxy.le, hys⟩
    simp only [hxe, hye] at h₁ h₂ h₃
    rw [h₁, key g, ← h₂, ← h₃]
    simp

/-- The sign of an edge in its direction. -/
theorem orient_mul_of_isInward (hab : a ≠ b) (hi : IsInward S b a) (r : ℝ) :
    ((S.orient {a, b} : ℤ) : ℝ) * ((if a < b then 1 else -1) * r) = r := by
  rw [Finset.pair_comm, show S.orient {b, a} = shuffleSign {a} {b} from hi, shuffleSign,
    Finset.singleton_product_singleton, Finset.filter_singleton]
  rcases hab.lt_or_gt with h | h <;> simp [h, h.not_gt]

/-- Where a map of a decorated sphere is affine on an edge of a wall, it keeps its direction. -/
theorem isAhead_of_isAffineOnHull (f : S.Iso S) (hab : IsWallEdge S a b) (hi : IsInward S b a)
    {x y : S.Space} (hx : S.support x.1 ⊆ {a, b}) (hy : S.support y.1 ⊆ {a, b})
    (hxy : x.1 b < y.1 b) (hf : IsAffineOnHull f.toHomeomorph ![x, y]) :
    IsAhead S (f.toHomeomorph x) (f.toHomeomorph y) := by
  obtain ⟨hne, w, hw⟩ := hab
  obtain ⟨z, hz, hfz⟩ := hf (fun _ => 1 / 2) ⟨fun _ => by norm_num, by norm_num⟩
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hz hfz
  have h : {a, b} ∈ S.faces := mem_faces.2 (by rw [hw]; rfl)
  have hsum {a b : ℕ} (hne : a ≠ b) (h : {a, b} ∈ S.faces) {x : S.Space}
      (hx : S.support x.1 ⊆ {a, b}) : x.1 a = 1 - x.1 b := by
    have h₁ := sum_eq_one S x (subset_vertexFinset h) hx
    rw [Finset.sum_pair hne] at h₁
    linarith
  have hzs : S.support z.1 = {a, b} := by
    have h₁ := hsum hne h hx
    have h₂ := hsum hne h hy
    have h₃ := x.2.1 b
    have h₄ := y.2.1 a
    refine Finset.Subset.antisymm (fun v hv => ?_) (Finset.insert_subset ?_
      (Finset.singleton_subset_iff.2 ?_))
    · by_contra h
      refine (ne_zero_iff_mem_support z v).2 hv ?_
      rw [hz]
      simp [eq_zero_of_support_subset x hx h, eq_zero_of_support_subset y hy h]
    · rw [← ne_zero_iff_mem_support, hz]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith
    · rw [← ne_zero_iff_mem_support, hz]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith
  have hfl : S.label (S.support (f.toHomeomorph z).1) = some ⟨2, w⟩ :=
    (f.labelAt_eq z).trans (by rw [labelAt, hzs, hw])
  have hsub : S.support (f.toHomeomorph x).1 ⊆ S.support (f.toHomeomorph z).1 ∧
      S.support (f.toHomeomorph y).1 ⊆ S.support (f.toHomeomorph z).1 := by
    constructor <;> intro v hv <;> rw [← ne_zero_iff_mem_support] at hv ⊢ <;> rw [hfz] <;>
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    · have := ((f.toHomeomorph x).2.1 v).lt_of_ne' hv
      have := (f.toHomeomorph y).2.1 v
      linarith
    · have := ((f.toHomeomorph y).2.1 v).lt_of_ne' hv
      have := (f.toHomeomorph x).2.1 v
      linarith
  have hfxy : f.toHomeomorph x ≠ f.toHomeomorph y := fun e => by
    rw [f.toHomeomorph.injective e] at hxy
    exact hxy.false
  obtain ⟨a', b', hab', hi', hs⟩ : ∃ a' b', a' ≠ b' ∧ IsInward S b' a' ∧
      S.support (f.toHomeomorph z).1 = {a', b'} := by
    have h₁ := (nonempty_of_mem_faces (f.toHomeomorph z).2.2.2.1).card_pos
    have h₂ := card_le_two (f.toHomeomorph z).2.2.2.1 (labelAt_ne hfl (by decide))
    obtain h₃ | h₃ : (S.support (f.toHomeomorph z).1).card = 1 ∨
      (S.support (f.toHomeomorph z).1).card = 2 := by omega
    · obtain ⟨v, hv⟩ := Finset.card_eq_one.1 h₃
      rw [hv] at hsub
      have key (x : S.Space) (h : S.support x.1 ⊆ {v}) : S.support x.1 = {v} :=
        (nonempty_of_mem_faces x.2.2.2.1).subset_singleton_iff.1 h
      exact (hfxy (eq_of_support_eq_singleton (key _ hsub.1) (key _ hsub.2))).elim
    · obtain ⟨a', b', hab', hs⟩ := Finset.card_eq_two.1 h₃
      by_cases hi' : IsInward S b' a'
      · exact ⟨a', b', hab', hi', hs⟩
      · exact ⟨b', a', hab'.symm, (isInward_iff_not hab').2 hi', hs.trans (Finset.pair_comm _ _)⟩
  rw [hs] at hfl hsub
  have key := f.orientation_eq {a, b} {a', b'} 2 (Finset.card_pair hne) (Finset.card_pair hab')
    ![x, y] ⟨_, hw, by rw [Finset.card_pair hne]; rfl⟩ ⟨_, hfl, by rw [Finset.card_pair hab']; rfl⟩
    (fun i => by fin_cases i <;> assumption) (fun i => by fin_cases i; exacts [hsub.1, hsub.2]) hf
  refine ⟨a', b', ⟨hab', w, hfl⟩, hi', hsub.1, hsub.2, ?_⟩
  have h' : {a', b'} ∈ S.faces := mem_faces.2 (by rw [hfl]; rfl)
  have h₁ : (f.toHomeomorph x).1 b' ≠ (f.toHomeomorph y).1 b' := fun e => hfxy (by
    rw [← (eq_edgePoint h' hab' hsub.1).2, ← (eq_edgePoint h' hab' hsub.2).2, e])
  rw [frameDet_pair hne, frameDet_pair hab'] at key
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hsum hne h hx, hsum hne h hy,
    hsum hab' h' hsub.1, hsum hab' h' hsub.2] at key
  have key' := key (mul_ne_zero (by split_ifs <;> norm_num) (by linarith))
    (mul_ne_zero (by split_ifs <;> norm_num) (by contrapose! h₁; linarith))
  rw [orient_mul_of_isInward hne hi, orient_mul_of_isInward hab' hi'] at key'
  nlinarith

/-- **Isomorphisms of decorated complexes keep the directions of walls**, also if they are not
simplicial. -/
theorem toHomeomorph_mem_decoratedGroup (f : S.Iso S) : f.toHomeomorph ∈ decoratedGroup S := by
  have key (f : S.Iso S) (x : S.Space) : ∀ᶠ y in 𝓝 x,
      (IsAhead S x y → IsAhead S (f.toHomeomorph x) (f.toHomeomorph y)) ∧
      (IsAhead S y x → IsAhead S (f.toHomeomorph y) (f.toHomeomorph x)) := by
    have h : ∀ᶠ y in 𝓝 x, ∀ a ∈ S.vertexFinset, ∀ b ∈ S.vertexFinset, ∀ (_ : a ≠ b)
        (_ : {a, b} ∈ S.faces), S.support x.1 ⊆ {a, b} → S.support y.1 ⊆ {a, b} →
          x.1 b < y.1 b → IsAffineOnHull f.toHomeomorph ![x, y] := by
      refine (Filter.eventually_all_finset _).2 fun a _ =>
        (Filter.eventually_all_finset _).2 fun b _ => ?_
      by_cases h : a ≠ b ∧ {a, b} ∈ S.faces ∧ S.support x.1 ⊆ {a, b}
      · exact (eventually_isAffineOnHull f h.1 h.2.1 h.2.2).mono fun y hy _ _ _ => hy
      · exact .of_forall fun y h₁ h₂ h₃ => (h ⟨h₁, h₂, h₃⟩).elim
    filter_upwards [h] with y h
    have hf {a b : ℕ} (hab : IsWallEdge S a b) : {a, b} ∈ S.faces ∧ a ∈ S.vertexFinset ∧
        b ∈ S.vertexFinset := by
      have hf : {a, b} ∈ S.faces := mem_faces.2 (by rw [hab.2.choose_spec]; rfl)
      exact ⟨hf, subset_vertexFinset hf (by simp), subset_vertexFinset hf (by simp)⟩
    constructor
    · rintro ⟨a, b, hab, hi, hx, hy, hxy⟩
      obtain ⟨h₀, ha, hb⟩ := hf hab
      exact isAhead_of_isAffineOnHull f hab hi hx hy hxy (h a ha b hb hab.1 h₀ hx hy hxy)
    · rintro ⟨a, b, hab, hi, hy, hx, hxy⟩
      obtain ⟨h₀, ha, hb⟩ := hf hab
      refine isAhead_of_isAffineOnHull f hab hi hy hx hxy fun w hw => ?_
      have h₁ := sum_eq_one S x (subset_vertexFinset h₀) hx
      have h₂ := sum_eq_one S y (subset_vertexFinset h₀) hy
      rw [Finset.sum_pair hab.1] at h₁ h₂
      rw [Finset.pair_comm] at h₀ hx hy
      obtain ⟨z, hz, hfz⟩ := h b hb a ha hab.1.symm h₀ hx hy (by linarith) (w ∘ Equiv.swap 0 1)
        ⟨fun i => hw.1 _, by simpa [add_comm] using hw.2⟩
      exact ⟨z, by simpa [add_comm] using hz, by simpa [add_comm] using hfz⟩
  refine ⟨f.labelAt_eq, fun x => ?_, fun x l hx => ?_⟩
  · filter_upwards [key f x, f.toHomeomorph.continuous.continuousAt.eventually
      (key f.symm (f.toHomeomorph x))] with y h h'
    have e (z) : f.symm.toHomeomorph (f.toHomeomorph z) = z := f.toHomeomorph.symm_apply_apply z
    rw [e, e] at h'
    exact ⟨⟨h'.1, h.1⟩, ⟨h'.2, h.2⟩⟩
  · obtain ⟨a, b, ha, hb, -, -, h⟩ := f.exists_top_vertex x hx rfl
    have key {x : S.Space} {a : ℕ} (h : x.1 = Pi.single a 1) : S.support x.1 = {a} := by
      ext v
      rw [← ne_zero_iff_mem_support, h]
      simp [Pi.single_apply]
    rw [key ha, key hb, h]

end ComplementaryLemmas.RTDefect
