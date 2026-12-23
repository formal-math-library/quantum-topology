/-
The classes of the discs of an empty bigon or square at the product structure, by their domains.
-/
import Canon.FloerAnalysis.Domain
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.FloerAnalysis.CLS.Representative
import Canon.Lemmas.FloerAnalysis.NICE.ModelDiscs
import Canon.Lemmas.FloerAnalysis.TRI.Positivity
import Canon.Lemmas.HeegaardFloer.BigonModuli
import Canon.Lemmas.HeegaardFloer.BigonMultiplicity
import Canon.Lemmas.HeegaardFloer.ComplexStructurePath

/-!
# The domain of the model discs and their count

Let `u` be a disc that is holomorphic for the complex structure of the symmetric product.  A point
off the curves has multiplicity zero exactly when `u` avoids it.  A point of the open polygon off
the curves is crossed once and positively by the model disc, so the domain of the model disc is
the indicator of the polygon.  A disc with this domain avoids the outside of the polygon, so it is
a translate of the model disc: over all classes with this domain there is one orbit.

The points of a generator outside the polygon lie on other curves, but the curves of the corners
may cross the polygon again.  So the sides are only required to be open in the part of their
curves in the closed polygon.

## Main results

* `FloerAnalysis.NICE.BigonModel`, `FloerAnalysis.NICE.SquareModel`: the data of a polygon.
* `FloerAnalysis.NICE.hasClassMultiplicity_zero_iff`: multiplicity zero and avoidance.
* `FloerAnalysis.NICE.exists_singleton_bigon`, `FloerAnalysis.NICE.exists_singleton_square`: the
  one orbit of the classes with the domain of a bigon or a square.
-/

noncomputable section

namespace FloerAnalysis

namespace NICE

open Set Metric Complex Filter SymmetricProductSpace
open HeegaardFloer HeegaardFloer.ModelDisk
open scoped Manifold ContDiff Topology ComplexConjugate

variable {S : Type*} [TopologicalSpace S] {d : ℕ} {a b : Fin d → Set S}
  {x y : SymmetricProductSpace S d}

/-! ### Tuples in a torus -/

open Classical in
/-- The points of a tuple with one entry replaced. -/
theorem points_mk_update (p : Fin d → S) (i : Fin d) (q : S) :
    points (mk (Function.update p i q)) = q ::ₘ (Finset.univ.erase i).val.map p := by
  have h : ∀ p' : Fin d → S,
      points (mk p') = p' i ::ₘ (Finset.univ.erase i).val.map p' := fun p' => by
    rw [points_mk, ← Fin.univ_val_map, Finset.erase_val, ← Multiset.map_cons,
      Multiset.cons_erase (Finset.mem_univ i)]
  rw [h, Function.update_self]
  exact congrArg _ (Multiset.map_congr rfl fun k hk =>
    Function.update_of_ne (Finset.mem_erase.1 (Finset.mem_def.2 hk)).1 _ _)

open Classical in
/-- When one point of a tuple in a torus is replaced, the new tuple is in the torus exactly when
the new point is on the curve of the old one. -/
theorem mem_torus_iff_cons (hd : Pairwise (Function.onFun Disjoint a)) (hx : x ∈ torus a)
    {p q : S} {R : Multiset S} {i : Fin d} (hpx : points x = p ::ₘ R) (hp : p ∈ a i)
    {t : SymmetricProductSpace S d} (ht : points t = q ::ₘ R) : t ∈ torus a ↔ q ∈ a i := by
  obtain ⟨p₀, hp₀, rfl⟩ := hx
  have hi : p₀ i = p := by
    obtain ⟨l, hl⟩ := mem_points_mk.1 (hpx ▸ Multiset.mem_cons_self p R : p ∈ points (mk p₀))
    obtain rfl : l = i := by_contra fun hne =>
      Set.disjoint_left.1 (hd hne) (hl ▸ hp₀ l) hp
    exact hl
  have hR : R = (Finset.univ.erase i).val.map p₀ := by
    have h := points_mk_update p₀ i (p₀ i)
    rw [Function.update_eq_self, hpx, hi, Multiset.cons_inj_right] at h
    exact h
  constructor
  · rintro ⟨p', hp', rfl⟩
    have h : p' i ∈ q ::ₘ R := ht ▸ mem_points_mk.2 ⟨i, rfl⟩
    rcases Multiset.mem_cons.1 h with h | h
    · exact h ▸ hp' i
    · obtain ⟨l, hl, he⟩ := Multiset.mem_map.1 (hR ▸ h)
      exact absurd (hp' i) (Set.disjoint_left.1
        (hd (Finset.mem_erase.1 (Finset.mem_def.2 hl)).1) (he ▸ hp₀ l))
  · intro hq
    refine ⟨Function.update p₀ i q, fun k => ?_, SymmetricProductSpace.ext ?_⟩
    · rcases eq_or_ne k i with rfl | hne
      · rwa [Function.update_self]
      · rw [Function.update_of_ne hne]
        exact hp₀ k
    · rw [ht, points_mk_update, ← hR]

open Classical in
/-- When two points of a tuple in a torus are replaced, the new tuple is in the torus exactly
when the new points are on the two curves of the old ones. -/
theorem mem_torus_iff_cons_cons (hd : Pairwise (Function.onFun Disjoint a)) (hx : x ∈ torus a)
    {p p' ζ η : S} {R : Multiset S} {i j : Fin d} (hij : i ≠ j)
    (hpx : points x = p ::ₘ p' ::ₘ R) (hp : p ∈ a i) (hp' : p' ∈ a j)
    {t : SymmetricProductSpace S d} (ht : points t = ζ ::ₘ η ::ₘ R) :
    t ∈ torus a ↔ (ζ ∈ a i ∧ η ∈ a j) ∨ (η ∈ a i ∧ ζ ∈ a j) := by
  have key : ∀ {q q' : S}, points t = q ::ₘ q' ::ₘ R → q ∈ a i → q' ∈ a j → t ∈ torus a := by
    intro q q' hq hqi hqj
    obtain ⟨p₀, hp₀, rfl⟩ := hx
    obtain ⟨l, hl⟩ := mem_points_mk.1 (hpx ▸ Multiset.mem_cons_self p _ : p ∈ points (mk p₀))
    obtain rfl : l = i := by_contra fun hne => Set.disjoint_left.1 (hd hne) (hl ▸ hp₀ l) hp
    have hR : p' ::ₘ R = (Finset.univ.erase l).val.map p₀ := by
      have h := points_mk_update p₀ l (p₀ l)
      rw [Function.update_eq_self, hpx, hl, Multiset.cons_inj_right] at h
      exact h
    have hx' : mk (Function.update p₀ l q) ∈ torus a := ⟨_, fun k => by
      rcases eq_or_ne k l with rfl | hne
      · rwa [Function.update_self]
      · rw [Function.update_of_ne hne]
        exact hp₀ k, rfl⟩
    exact (mem_torus_iff_cons hd hx' (p := p') (R := q ::ₘ R) (i := j)
      (by rw [points_mk_update, ← hR, Multiset.cons_swap]) hp'
      (q := q') (by rw [hq, Multiset.cons_swap])).2 hqj
  refine ⟨?_, fun h => h.elim (fun h => key ht h.1 h.2)
    fun h => key (ht.trans (Multiset.cons_swap _ _ _)) h.1 h.2⟩
  rintro ⟨t₀, ht₀, rfl⟩
  obtain ⟨p₀, hp₀, rfl⟩ := hx
  have hR : ∀ r ∈ R, r ∉ a i ∧ r ∉ a j := by
    -- the two corners use up the entries on the two curves
    have huniq : ∀ k, ∀ r ∈ points (mk p₀), r ∈ a k → r = p₀ k := fun k r hr hrk => by
      obtain ⟨l, rfl⟩ := mem_points_mk.1 hr
      rw [show l = k from by_contra fun hne => Set.disjoint_left.1 (hd hne) (hp₀ l) hrk]
    have hcount : ∀ k, ((points (mk p₀)).filter fun r => r ∈ a k).card = 1 := fun k => by
      rw [points_mk, ← Fin.univ_val_map, Multiset.filter_map, Multiset.card_map]
      rw [show (Finset.univ : Finset (Fin d)).val.filter ((fun r => r ∈ a k) ∘ p₀) = {k} from ?_]
      · exact Multiset.card_singleton k
      refine (Multiset.Nodup.ext (Finset.univ.nodup.filter _) (Multiset.nodup_singleton k)).2
        fun l => ?_
      simp only [Multiset.mem_filter, Finset.mem_val, Finset.mem_univ, true_and,
        Function.comp_apply, Multiset.mem_singleton]
      exact ⟨fun h => by_contra fun hne => Set.disjoint_left.1 (hd hne) (hp₀ l) h,
        fun h => h ▸ hp₀ k⟩
    intro r hr
    constructor <;> intro hmem
    · have := hcount i
      rw [hpx, Multiset.filter_cons_of_pos _ hp, Multiset.card_cons] at this
      have h1 := Multiset.card_eq_zero.1 (Nat.succ_injective this)
      exact Multiset.filter_eq_nil.1 h1 r (Multiset.mem_cons_of_mem hr) hmem
    · have := hcount j
      rw [hpx, Multiset.cons_swap, Multiset.filter_cons_of_pos _ hp', Multiset.card_cons] at this
      have h1 := Multiset.card_eq_zero.1 (Nat.succ_injective this)
      exact Multiset.filter_eq_nil.1 h1 r (Multiset.mem_cons_of_mem hr) hmem
  have hcase : ∀ k, t₀ k ∈ a k → t₀ k ∉ R → t₀ k = ζ ∨ t₀ k = η := fun k _ hk => by
    have h : t₀ k ∈ ζ ::ₘ η ::ₘ R := ht ▸ mem_points_mk.2 ⟨k, rfl⟩
    rcases Multiset.mem_cons.1 h with h | h
    · exact Or.inl h
    · rcases Multiset.mem_cons.1 h with h | h
      · exact Or.inr h
      · exact absurd h hk
  have hne : t₀ i ≠ t₀ j := fun h => Set.disjoint_left.1 (hd hij) (h ▸ ht₀ i) (ht₀ j)
  rcases hcase i (ht₀ i) (fun h => (hR _ h).1 (ht₀ i)) with h | h <;>
    rcases hcase j (ht₀ j) (fun h => (hR _ h).2 (ht₀ j)) with h' | h'
  · exact absurd (h.trans h'.symm) hne
  · exact Or.inl ⟨h ▸ ht₀ i, h' ▸ ht₀ j⟩
  · exact Or.inr ⟨h ▸ ht₀ i, h' ▸ ht₀ j⟩
  · exact absurd (h.trans h'.symm) hne

/-- The points of a tuple in a torus lie on the curves. -/
theorem notMem_offCurves (hx : x ∈ torus a) {q : S} (hq : q ∈ points x) : q ∉ offCurves a b := by
  obtain ⟨p, hp, rfl⟩ := hx
  obtain ⟨k, rfl⟩ := mem_points_mk.1 hq
  exact fun h => h (Or.inl (mem_iUnion.2 ⟨k, hp k⟩))

/-! ### Multiplicities at the product structure -/

variable [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]

/-- **Multiplicity zero is avoidance.** At a point off the curves the class of a holomorphic disc
has multiplicity zero exactly when no tuple of the disc contains the point. -/
theorem hasClassMultiplicity_zero_iff
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hu : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) StandardDisk.smulI u)
    (hW : IsWhitneyDisk (torus a) (torus b) x y u) {p : S} (hp : p ∈ offCurves a b) :
    HasClassMultiplicity SymmetricProductSpace.mk a b p
        (Quot.mk _ ⟨u, hW⟩ : WhitneyClass (torus a) (torus b) x y) 0 ↔
      ∀ z, p ∉ points (u z) := by
  have hpa : ∀ k, p ∉ a k := fun k h => hp (Or.inl (mem_iUnion.2 ⟨k, h⟩))
  have hpb : ∀ k, p ∉ b k := fun k h => hp (Or.inr (mem_iUnion.2 ⟨k, h⟩))
  have hmem : ∀ (z : closedBall (0 : ℂ) 1),
      u z ∈ SymmetricProductSpace.mk '' {q | ∃ k, q k = p} ↔ p ∈ points (u z) := fun z => by
    constructor
    · rintro ⟨q, ⟨k, hk⟩, hq⟩
      exact hq ▸ mem_points_mk.2 ⟨k, hk⟩
    · intro h
      obtain ⟨q, hq⟩ := mk_surjective (u z)
      exact ⟨q, mem_points_mk.1 (hq.symm ▸ h), hq⟩
  constructor
  · intro h0 z hz
    obtain ⟨G, hG, hGl, hn⟩ :=
      (CLS.hasClassMultiplicity_iff_exists_hasWinding hpa hpb hW).1 h0
    refine (Polygon.nonneg_of_hasWinding (O := univ)
      (J := fun ζ => StandardDisk.smulI (stripCoordinate ζ)) isOpen_univ (subset_univ _)
      (fun _ _ _ _ _ => rfl) hu.1 (fun ζ hζ _ => hu.2 ζ hζ) (fun ζ hζ hcon => ?_) hG hGl hn).2
      rfl z ((hmem z).2 hz)
    rcases le_total 0 (ζ : ℂ).re with hre | hre
    · exact notMem_offCurves (b := b) (hW.2.2.1 ζ hζ hre) ((hmem ζ).1 hcon) hp
    · obtain ⟨q, hq, hqu⟩ := hW.2.2.2 ζ hζ hre
      obtain ⟨k, hk⟩ := mem_points_mk.1 (hqu.symm ▸ (hmem ζ).1 hcon)
      exact hpb k (hk ▸ hq k)
  · intro h
    refine ⟨u, hW, rfl, ∅, fun _ => 0, fun z hz => ?_, by simp, by simp⟩
    simp only [Finset.notMem_empty, iff_false, not_exists, not_and]
    intro q hq k hk
    refine h ⟨z, hz⟩ ?_
    rw [diskExtension, dif_pos hz] at hq
    exact hq ▸ mem_points_mk.2 ⟨k, hk⟩

omit [Nonempty S] in
/-- The image of the open disc of a disc chart is the interior of the image of the closed one. -/
theorem interior_image (C : DiscChart S) :
    interior (C.param '' closedBall 0 1) = C.param '' ball 0 1 := by
  refine Subset.antisymm (fun q hq => ?_)
    (interior_maximal (image_mono ball_subset_closedBall) C.isOpen_image)
  set e := chartAt ℂ q
  set U := e.target ∩ e.symm ⁻¹' interior (C.param '' closedBall 0 1)
  have hU : IsOpen U := e.isOpen_inter_preimage_symm isOpen_interior
  have hg : ContinuousOn (C.coord ∘ e.symm) U :=
    C.continuousOn_coord.comp (e.continuousOn_symm.mono inter_subset_left) fun w hw =>
      interior_subset hw.2
  have hginj : InjOn (C.coord ∘ e.symm) U := by
    intro w hw w' hw' h
    obtain ⟨c, hc, hcw⟩ := interior_subset hw.2
    obtain ⟨c', hc', hcw'⟩ := interior_subset hw'.2
    simp only [Function.comp_apply, ← hcw, ← hcw', C.coord_param c hc, C.coord_param c' hc'] at h
    exact e.symm.injOn hw.1 hw'.1 (by rw [← hcw, ← hcw', h])
  have hsub : (C.coord ∘ e.symm) '' U ⊆ closedBall 0 1 := by
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨c, hc, hcw⟩ := interior_subset hw.2
    simpa [Function.comp_apply, ← hcw, C.coord_param c hc] using hc
  obtain ⟨c, hc, rfl⟩ := interior_subset hq
  have hqU : e (C.param c) ∈ U :=
    ⟨e.map_source (mem_chart_source ℂ _), by
      rw [mem_preimage, e.left_inv (mem_chart_source ℂ _)]; exact hq⟩
  refine ⟨c, ?_, rfl⟩
  have h := interior_maximal hsub (Brouwer.isOpen_image_of_injOn hU hg hginj)
    (mem_image_of_mem _ hqU)
  rwa [interior_closedBall (0 : ℂ) one_ne_zero, Function.comp_apply,
    e.left_inv (mem_chart_source ℂ _), C.coord_param c hc] at h

omit [Nonempty S] in
/-- A point of the open chart that a disc takes once, along a function with non-zero derivative,
has multiplicity one. -/
theorem hasMultiplicity_one (C : DiscChart S)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)} {ζ₀ z₀ : ℂ}
    (hζ : ζ₀ ∈ ball (0 : ℂ) 1) (hz₀ : ‖z₀‖ < 1)
    (honly : ∀ z : closedBall (0 : ℂ) 1, C.param ζ₀ ∈ points (u z) → (z : ℂ) = z₀)
    {M : Multiset S} (hM : points (diskExtension u z₀) = C.param ζ₀ ::ₘ M)
    (hnot : C.param ζ₀ ∉ M) {g : ℂ → ℂ} {k : ℂ} (hg : HasDerivAt g k z₀) (hk : k ≠ 0)
    (hg0 : g z₀ = ζ₀) (hmem : ∀ᶠ z in 𝓝 z₀, C.param (g z) ∈ points (diskExtension u z)) :
    HasMultiplicity SymmetricProductSpace.mk (C.param ζ₀) u 1 := by
  classical
  set w := C.param ζ₀
  have hwc : C.param ⁻¹' (chartAt ℂ w).source ∈ 𝓝 ζ₀ :=
    C.continuous_param.continuousAt.preimage_mem_nhds
      ((chartAt ℂ w).open_source.mem_nhds (mem_chart_source ℂ w))
  have hpd : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) C.param ζ₀ :=
    C.mdifferentiableOn_param.mdifferentiableAt (isOpen_ball.mem_nhds hζ)
  have hF : DifferentiableAt ℂ (fun c => chartAt ℂ w (C.param c)) ζ₀ :=
    mdifferentiableAt_iff_differentiableAt.1
      ((mdifferentiableAt_atlas (chart_mem_atlas ℂ w) (mem_chart_source ℂ w)).comp ζ₀ hpd)
  have hG : DifferentiableAt ℂ (C.coord ∘ (chartAt ℂ w).symm) (chartAt ℂ w w) := by
    refine mdifferentiableAt_iff_differentiableAt.1 (MDifferentiableAt.comp _ ?_
      (mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ w)
        ((chartAt ℂ w).map_source (mem_chart_source ℂ w))))
    rw [(chartAt ℂ w).left_inv (mem_chart_source ℂ w)]
    exact C.mdifferentiableOn_coord.mdifferentiableAt
      (C.isOpen_image.mem_nhds ⟨ζ₀, hζ, rfl⟩)
  have hk' : deriv (fun c => chartAt ℂ w (C.param c)) ζ₀ ≠ 0 := by
    intro h0
    have h1 := HasDerivAt.comp ζ₀ hG.hasDerivAt (hF.hasDerivAt)
    rw [h0, mul_zero] at h1
    refine one_ne_zero (α := ℂ) ((hasDerivAt_id ζ₀).unique (h1.congr_of_eventuallyEq ?_))
    filter_upwards [hwc, isOpen_ball.mem_nhds hζ] with c hc hcb
    simp only [Function.comp_apply, id, (chartAt ℂ w).left_inv hc,
      C.coord_param c (ball_subset_closedBall hcb)]
  refine ⟨{z₀}, fun _ => 1, fun z hz => ?_, fun z hz => ?_, by simp⟩
  · rw [Finset.mem_singleton]
    constructor
    · rintro ⟨p, hp, j, hj⟩
      refine honly ⟨z, hz⟩ ?_
      rw [diskExtension, dif_pos hz] at hp
      exact hp ▸ mem_points_mk.2 ⟨j, hj⟩
    · rintro rfl
      obtain ⟨p, hp⟩ := mk_surjective (diskExtension u z)
      exact ⟨p, hp, mem_points_mk.1 (hp.symm ▸ hM ▸ Multiset.mem_cons_self _ _)⟩
  · obtain rfl := Finset.mem_singleton.1 hz
    refine ⟨hz₀, fun p hp => ?_, fun c => C.param (g c),
      (ContinuousLinearMap.toSpanSingleton ℂ (deriv (fun c => chartAt ℂ w (C.param c)) ζ₀ * k)
        ).restrictScalars ℝ, congrArg C.param hg0,
      C.continuous_param.continuousAt.comp hg.continuousAt, ?_, ?_, Or.inl rfl, ?_⟩
    · have hc : (points (mk p)).count w = 1 := by
        rw [hp, hM, Multiset.count_cons_self, Multiset.count_eq_zero_of_notMem hnot]
      rw [points_mk, ← Fin.univ_val_map, Multiset.count_map] at hc
      obtain ⟨j, hj⟩ := Multiset.card_eq_one.1 hc
      refine ⟨j, ?_, fun l hl => ?_⟩
      · have := hj.symm ▸ Multiset.mem_singleton_self j
        exact ((Multiset.mem_filter.1 this).2).symm
      · refine Multiset.mem_singleton.1 (hj ▸ Multiset.mem_filter.2 ⟨Finset.mem_univ l, hl.symm⟩)
    · filter_upwards [hmem] with c hc
      obtain ⟨p, hp⟩ := mk_surjective (diskExtension u c)
      exact ⟨p, hp, mem_points_mk.1 (hp.symm ▸ hc)⟩
    · have h := HasDerivAt.comp_of_eq z hF.hasDerivAt hg hg0.symm
      exact h.hasFDerivAt.restrictScalars ℝ
    · rw [Int.cast_one, one_mul, det_restrictScalars_toSpanSingleton]
      exact Complex.normSq_pos.2 (mul_ne_zero hk' hk)

/-! ### The domain -/

/-- **One orbit.** Let a holomorphic Whitney disc have its points in the closed polygon and among
fixed points on the curves, with multiplicity one at the points of the open polygon off the
curves, and let every such disc that avoids a dense part of the outside be a translate of it.
Then the function one on the polygon and zero outside is its domain, and it gives the only orbit
over all classes with this domain. -/
theorem exists_singleton_of_isTranslate (C : DiscChart S) (hd : Dense (offCurves a b))
    {R : Multiset S} (hR : ∀ q ∈ R, q ∉ offCurves a b)
    (hsph : ∀ ζ : ℂ, ‖ζ‖ = 1 → C.param ζ ∉ offCurves a b)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hW : IsWhitneyDisk (torus a) (torus b) x y u)
    (hu : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) StandardDisk.smulI u)
    (hsub : ∀ z, ∀ q ∈ points (u z), q ∈ C.param '' closedBall 0 1 ∨ q ∈ R)
    (hone : ∀ p ∈ offCurves a b, p ∈ C.param '' ball 0 1 →
      HasClassMultiplicity SymmetricProductSpace.mk a b p
        (Quot.mk _ ⟨u, hW⟩ : WhitneyClass (torus a) (torus b) x y) 1)
    (huniq : ∀ v, IsWhitneyDisk (torus a) (torus b) x y v →
      IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) StandardDisk.smulI v →
      (∀ q ∉ C.param '' ball 0 1, q ∈ closure (avoidedPoints u)) →
      (∀ q ∉ C.param '' ball 0 1, q ∈ closure (avoidedPoints v)) → IsTranslate u v)
    {f : S → ℤ} (hf₁ : ∀ p ∈ offCurves a b, p ∈ C.param '' ball 0 1 → f p = 1)
    (hf₀ : ∀ p ∈ offCurves a b, p ∉ C.param '' closedBall 0 1 → f p = 0) :
    IsDomain a b (Quot.mk _ ⟨u, hW⟩ : WhitneyClass (torus a) (torus b) x y) f ∧
      (⋃ (ψ : WhitneyClass (torus a) (torus b) x y) (_ : IsDomain a b ψ f),
        unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) StandardDisk.smulI (torus a) (torus b) x y ψ) =
      {{v | IsTranslate u v}} := by
  have hdom : IsDomain a b (Quot.mk _ ⟨u, hW⟩ : WhitneyClass (torus a) (torus b) x y) f := by
    intro p hp n
    have hpa : ∀ k, p ∉ a k := fun k h => hp (Or.inl (mem_iUnion.2 ⟨k, h⟩))
    have hpb : ∀ k, p ∉ b k := fun k h => hp (Or.inr (mem_iUnion.2 ⟨k, h⟩))
    have h : HasClassMultiplicity SymmetricProductSpace.mk a b p
        (Quot.mk _ ⟨u, hW⟩ : WhitneyClass (torus a) (torus b) x y) (f p) := by
      by_cases hpU : p ∈ C.param '' ball 0 1
      · rw [hf₁ p hp hpU]
        exact hone p hp hpU
      have hpK : p ∉ C.param '' closedBall 0 1 := by
        rintro ⟨ζ, hζ, rfl⟩
        rcases (mem_closedBall_zero_iff.1 hζ).lt_or_eq with h | h
        · exact hpU ⟨ζ, mem_ball_zero_iff.2 h, rfl⟩
        · exact hsph ζ h hp
      rw [hf₀ p hp hpK, hasClassMultiplicity_zero_iff hu hW hp]
      exact fun z hz => (hsub z p hz).elim hpK fun h => hR p h hp
    exact ⟨fun hn => DiagramClasses.hasClassMultiplicity_unique hpa hpb hn h, fun e => e ▸ h⟩
  have hout : ∀ q ∉ C.param '' ball 0 1,
      q ∈ closure ((C.param '' closedBall 0 1)ᶜ ∩ offCurves a b) := fun q hq =>
    closure_minimal (hd.open_subset_closure_inter C.isClosed_image.isOpen_compl) isClosed_closure
      (by rw [closure_compl, interior_image C]; exact hq)
  refine ⟨hdom, Set.ext fun O => ⟨fun hO => ?_, fun hO => ?_⟩⟩
  · simp only [mem_iUnion] at hO
    obtain ⟨ψ, hψ, v, ⟨-, hvW, rfl, hv⟩, rfl⟩ := hO
    refine (huniq v hvW hv (fun q hq => closure_mono (fun p hp z hz hpz => ?_) (hout q hq))
      fun q hq => closure_mono (fun p hp z hz hpz => ?_) (hout q hq)).setOf_eq
    · rw [diskExtension, dif_pos (ball_subset_closedBall hz)] at hpz
      exact (hsub _ p hpz).elim hp.1 fun h => hR p h hp.2
    · have h0 : HasClassMultiplicity SymmetricProductSpace.mk a b p
          (Quot.mk _ ⟨v, hvW⟩ : WhitneyClass (torus a) (torus b) x y) 0 :=
        (hψ p hp.2 0).2 (hf₀ p hp.2 hp.1).symm
      rw [hasClassMultiplicity_zero_iff hv hvW hp.2] at h0
      rw [diskExtension, dif_pos (ball_subset_closedBall hz)] at hpz
      exact h0 _ hpz
  · rw [mem_singleton_iff] at hO
    subst hO
    exact mem_iUnion₂.2 ⟨_, hdom, u, ⟨ComplexStructurePath.isAlmostComplexPath_smul_I, hW, rfl, hu⟩,
      rfl⟩

/-! ### The bigon -/

/-- A bigon of two families of curves at two tuples: a disc chart, an arc of the circle on one
curve of each family, each open in the part of its curve in the closed polygon, and the generators
made of its two ends and of common points outside. -/
structure BigonModel (a b : Fin d → Set S) (x y : SymmetricProductSpace S d) where
  /-- The chart of the polygon. -/
  chart : DiscChart S
  /-- The angle of the corner of the first tuple. -/
  φ₀ : ℝ
  /-- The angle of the corner of the second tuple. -/
  φ₁ : ℝ
  lt : φ₀ < φ₁
  lt' : φ₁ < φ₀ + 2 * Real.pi
  mem_torus : x ∈ torus a
  mem_torus' : x ∈ torus b
  /-- The points of the tuples outside the polygon. -/
  rest : Multiset S
  rest_notMem : ∀ q ∈ rest, q ∉ chart.param '' closedBall 0 1
  points_eq : points x = chart.param (circlePoint φ₀) ::ₘ rest
  points_eq' : points y = chart.param (circlePoint φ₁) ::ₘ rest
  /-- The curve of the first side. -/
  i : Fin d
  /-- The curve of the second side. -/
  j : Fin d
  side : ∀ ζ ∈ arc φ₀ φ₁, chart.param ζ ∈ a i
  side' : ∀ ζ ∈ arc φ₁ (φ₀ + 2 * Real.pi), chart.param ζ ∈ b j
  side_open : ∀ ζ ∈ arc φ₀ φ₁, ∀ᶠ ξ in 𝓝[closedBall 0 1] ζ,
    chart.param ξ ∈ a i → ξ ∈ arc φ₀ φ₁
  side_open' : ∀ ζ ∈ arc φ₁ (φ₀ + 2 * Real.pi), ∀ᶠ ξ in 𝓝[closedBall 0 1] ζ,
    chart.param ξ ∈ b j → ξ ∈ arc φ₁ (φ₀ + 2 * Real.pi)

omit [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- Every point of the circle is on one of two complementary arcs. -/
theorem mem_arc_or_mem_arc (φ₀ φ₁ : ℝ) {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    ζ ∈ arc φ₀ φ₁ ∨ ζ ∈ arc φ₁ (φ₀ + 2 * Real.pi) := by
  obtain ⟨t, ⟨h1, h2⟩, ht⟩ := exists_circlePoint_eq φ₀ hζ
  rcases le_total t φ₁ with h | h
  · exact Or.inl ⟨t, ⟨h1, h⟩, ht⟩
  · exact Or.inr ⟨t, ⟨h, h2.le⟩, ht⟩

omit [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- A disc of the bigon takes each point of the open disc once, with non-zero derivative. -/
theorem IsDiscMap.exists_preimage {φ₀ φ₁ : ℝ} {f : ℂ → ℂ} (hf : IsDiscMap φ₀ φ₁ f)
    (h01 : φ₀ < φ₁) (h10 : φ₁ < φ₀ + 2 * Real.pi) {ζ₀ : ℂ} (hζ : ‖ζ₀‖ < 1) :
    ∃ z₀, ‖z₀‖ < 1 ∧ f z₀ = ζ₀ ∧ (∀ z ∈ closedBall (0 : ℂ) 1, f z = ζ₀ → z = z₀) ∧
      ∃ k, k ≠ 0 ∧ HasDerivAt f k z₀ := by
  obtain ⟨a, c, ha, hc, he⟩ := hf.exists_eq_blaschke h01 h10
  have hc0 : c ≠ 0 := norm_ne_zero_iff.1 (by rw [hc]; norm_num)
  have hna : ‖-a‖ < 1 := by rwa [norm_neg]
  set r : ℂ → ℂ := fun w => blaschke (-a) (w / c)
  have hw : ‖ζ₀ / c‖ < 1 := by rwa [norm_div, hc, div_one]
  have hr : ‖r ζ₀‖ < 1 := norm_blaschke_lt_one hna hw
  have hfr : f (r ζ₀) = ζ₀ := by
    have h := blaschke_neg_blaschke hna hw.le
    rw [neg_neg] at h
    rw [he _ (mem_closedBall_zero_iff.2 hr.le), h, mul_div_cancel₀ _ hc0]
  have hrf : ∀ z ∈ closedBall (0 : ℂ) 1, r (f z) = z := fun z hz => by
    simp only [r, he z hz, mul_div_cancel_left₀ _ hc0]
    exact blaschke_neg_blaschke ha (mem_closedBall_zero_iff.1 hz)
  refine ⟨r ζ₀, hr, hfr, fun z hz h => by rw [← h, hrf z hz], _, ?_,
    (hf.differentiableOn.differentiableAt
      (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hr))).hasDerivAt⟩
  intro h0
  have hrd : DifferentiableAt ℂ r (f (r ζ₀)) := by
    rw [hfr]
    exact ((differentiableOn_blaschke hna).differentiableAt
      (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hw))).comp ζ₀
      (differentiableAt_id.div_const c)
  have h1 := HasDerivAt.comp (r ζ₀) hrd.hasDerivAt
    ((hf.differentiableOn.differentiableAt
      (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hr))).hasDerivAt)
  rw [h0, mul_zero] at h1
  refine one_ne_zero (α := ℂ) ((hasDerivAt_id (r ζ₀)).unique (h1.congr_of_eventuallyEq ?_))
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hr)] with z hz
  exact (hrf z (ball_subset_closedBall hz)).symm

omit [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- For a map of the closed disc, the part of a curve off a side that is open in it is closed. -/
theorem isClosed_sep_diff {e : ℂ → S} (he : ContinuousOn e (closedBall 0 1)) {A : Set S}
    (hA : IsClosed A) {T : Set ℂ}
    (hloc : ∀ ζ ∈ T, ∀ᶠ ξ in 𝓝[closedBall 0 1] ζ, e ξ ∈ A → ξ ∈ T) :
    IsClosed ((closedBall (0 : ℂ) 1 ∩ e ⁻¹' A) \ T) := by
  refine closure_subset_iff_isClosed.1 fun ζ hζ => ?_
  refine ⟨(he.preimage_isClosed_of_isClosed isClosed_closedBall hA).closure_subset
    (closure_mono sdiff_subset hζ), fun hT => ?_⟩
  have : (𝓝[(closedBall (0 : ℂ) 1 ∩ e ⁻¹' A) \ T] ζ).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.1 hζ
  obtain ⟨ξ, hξ, hmem⟩ := (((hloc ζ hT).filter_mono
    (nhdsWithin_mono ζ fun ξ (h : ξ ∈ (closedBall (0 : ℂ) 1 ∩ e ⁻¹' A) \ T) => h.1.1)).and
    self_mem_nhdsWithin).exists
  exact hmem.2 (hξ hmem.1.2)

/-- **One orbit for a bigon.** At the product structure a bigon has a holomorphic disc, with
domain the indicator of the polygon, and its translates are the only orbit over all classes with
this domain. -/
theorem exists_singleton_bigon (M : BigonModel a b x y) (hac : ∀ k, IsClosed (a k))
    (hbc : ∀ k, IsClosed (b k)) (hda : Pairwise (Function.onFun Disjoint a))
    (hdb : Pairwise (Function.onFun Disjoint b)) (hd : Dense (offCurves a b))
    {f : S → ℤ} (hf₁ : ∀ p ∈ offCurves a b, p ∈ M.chart.param '' ball 0 1 → f p = 1)
    (hf₀ : ∀ p ∈ offCurves a b, p ∉ M.chart.param '' closedBall 0 1 → f p = 0) :
    ∃ (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d))
      (hW : IsWhitneyDisk (torus a) (torus b) x y u),
      IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) StandardDisk.smulI u ∧
      IsDomain a b (Quot.mk _ ⟨u, hW⟩ : WhitneyClass (torus a) (torus b) x y) f ∧
      (⋃ (ψ : WhitneyClass (torus a) (torus b) x y) (_ : IsDomain a b ψ f),
        unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) StandardDisk.smulI (torus a) (torus b) x y ψ) =
      {{v | IsTranslate u v}} ∧
      ∃ g, IsDiscMap M.φ₀ M.φ₁ g ∧
        ∀ z : closedBall (0 : ℂ) 1, points (u z) = M.chart.param (g z) ::ₘ M.rest := by
  obtain ⟨C, φ₀, φ₁, h01, h10, hxa, hxb, R, hR, hx, hy, i, j, hai, hbj, hai', hbj'⟩ := M
  have hca := hai _ ⟨φ₀, left_mem_Icc.2 h01.le, rfl⟩
  have hcb : C.param (circlePoint φ₀) ∈ b j := hbj _
    ⟨φ₀ + 2 * Real.pi, right_mem_Icc.2 h10.le, circlePoint_add_two_pi _⟩
  have hTa : ∀ t ζ, points t = C.param ζ ::ₘ R → (t ∈ torus a ↔ C.param ζ ∈ a i) :=
    fun t ζ h => mem_torus_iff_cons hda hxa hx hca h
  have hTb : ∀ t ζ, points t = C.param ζ ::ₘ R → (t ∈ torus b ↔ C.param ζ ∈ b j) :=
    fun t ζ h => mem_torus_iff_cons hdb hxb hx hcb h
  have hRoff : ∀ q ∈ R, q ∉ offCurves a b := fun q hq =>
    notMem_offCurves hxa (hx ▸ Multiset.mem_cons_of_mem hq)
  have hn : 1 + Multiset.card R = d := by
    have := congrArg Multiset.card hx
    rw [Multiset.card_cons, card_points] at this
    omega
  obtain ⟨u, hW, hu, g, hg, hpts⟩ := exists_bigonWhitneyDisk C h01 h10 hn hx hy
    (fun t ζ hζ h => (hTa t ζ h).2 (hai ζ hζ)) fun t ζ hζ h => (hTb t ζ h).2 (hbj ζ hζ)
  refine ⟨u, hW, hu, and_assoc.1 ⟨exists_singleton_of_isTranslate C hd hRoff (fun ζ hζ => ?_) hW hu
    (fun z q hq => ?_) (fun p hp hpU => ?_) (fun v hvW hv huU hvU => ?_) hf₁ hf₀, g, hg, hpts⟩⟩
  · rcases mem_arc_or_mem_arc φ₀ φ₁ hζ with h | h
    · exact fun ho => ho (Or.inl (mem_iUnion.2 ⟨i, hai ζ h⟩))
    · exact fun ho => ho (Or.inr (mem_iUnion.2 ⟨j, hbj ζ h⟩))
  · rw [hpts, Multiset.mem_cons] at hq
    exact hq.imp (fun h => ⟨g z, mem_closedBall_zero_iff.2
      (hg.norm_le h01 h10 (mem_closedBall_zero_iff.1 z.2)), h.symm⟩) id
  · obtain ⟨ζ₀, hζ, rfl⟩ := hpU
    obtain ⟨z₀, hz₀, hgz, honly, k, hk, hgd⟩ := hg.exists_preimage h01 h10 (mem_ball_zero_iff.1 hζ)
    have hext : ∀ z ∈ closedBall (0 : ℂ) 1,
        points (diskExtension u z) = C.param (g z) ::ₘ R := fun z hz => by
      rw [diskExtension, dif_pos hz]
      exact hpts ⟨z, hz⟩
    have hKR : C.param ζ₀ ∉ R := fun h => hR _ h ⟨ζ₀, ball_subset_closedBall hζ, rfl⟩
    refine ⟨u, hW, rfl, hasMultiplicity_one C hζ hz₀ (fun z hz => honly z z.2 ?_)
      (by rw [hext z₀ (mem_closedBall_zero_iff.2 hz₀.le), hgz]) hKR hgd hk hgz ?_⟩
    · rw [hpts, Multiset.mem_cons] at hz
      exact (C.injOn (ball_subset_closedBall hζ) (mem_closedBall_zero_iff.2
        (hg.norm_le h01 h10 (mem_closedBall_zero_iff.1 z.2))) (hz.resolve_right hKR)).symm
    · filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hz₀)] with z hz
      rw [hext z (ball_subset_closedBall hz)]
      exact Multiset.mem_cons_self _ _
  · refine isTranslate_of_bigon C h01 h10 hR hx hy
      (isClosed_sep_diff C.continuous_param.continuousOn (hac i) hai')
      (isClosed_sep_diff C.continuous_param.continuousOn (hbc j) hbj')
      Set.disjoint_sdiff_right Set.disjoint_sdiff_right
      (fun t ht ζ hζ h => ?_) (fun t ht ζ hζ h => ?_) hW hvW hu hv huU hvU
    · rw [union_sdiff_self]
      exact Or.inr ⟨hζ, (hTa t ζ h).1 ht⟩
    · rw [union_sdiff_self]
      exact Or.inr ⟨hζ, (hTb t ζ h).1 ht⟩

/-! ### The square -/

/-- A square of two families of curves at two tuples: a disc chart, four arcs of the circle
alternately on two curves of each family, each open in the part of its curve in the closed
polygon, and the generators made of opposite corners and of common points outside. -/
structure SquareModel (a b : Fin d → Set S) (x y : SymmetricProductSpace S d) where
  /-- The chart of the polygon. -/
  chart : DiscChart S
  /-- The angles of the corners. -/
  corners : Corners
  mem_torus : x ∈ torus a
  mem_torus' : x ∈ torus b
  /-- The points of the tuples outside the polygon. -/
  rest : Multiset S
  rest_notMem : ∀ q ∈ rest, q ∉ chart.param '' closedBall 0 1
  points_eq : points x = chart.param (circlePoint corners.θ₀) ::ₘ
    chart.param (circlePoint corners.θ₂) ::ₘ rest
  points_eq' : points y = chart.param (circlePoint corners.θ₁) ::ₘ
    chart.param (circlePoint corners.θ₃) ::ₘ rest
  /-- The curve of the first side. -/
  i : Fin d
  /-- The curve of the third side. -/
  j : Fin d
  /-- The curve of the second side. -/
  k : Fin d
  /-- The curve of the fourth side. -/
  l : Fin d
  ne : i ≠ j
  ne' : k ≠ l
  side₀ : ∀ ζ ∈ arc corners.θ₀ corners.θ₁, chart.param ζ ∈ a i
  side₂ : ∀ ζ ∈ arc corners.θ₂ corners.θ₃, chart.param ζ ∈ a j
  side₁ : ∀ ζ ∈ arc corners.θ₁ corners.θ₂, chart.param ζ ∈ b k
  side₃ : ∀ ζ ∈ arc corners.θ₃ (corners.θ₀ + 2 * Real.pi), chart.param ζ ∈ b l
  side₀_open : ∀ ζ ∈ arc corners.θ₀ corners.θ₁, ∀ᶠ ξ in 𝓝[closedBall 0 1] ζ,
    chart.param ξ ∈ a i → ξ ∈ arc corners.θ₀ corners.θ₁
  side₂_open : ∀ ζ ∈ arc corners.θ₂ corners.θ₃, ∀ᶠ ξ in 𝓝[closedBall 0 1] ζ,
    chart.param ξ ∈ a j → ξ ∈ arc corners.θ₂ corners.θ₃
  side₁_open : ∀ ζ ∈ arc corners.θ₁ corners.θ₂, ∀ᶠ ξ in 𝓝[closedBall 0 1] ζ,
    chart.param ξ ∈ b k → ξ ∈ arc corners.θ₁ corners.θ₂
  side₃_open : ∀ ζ ∈ arc corners.θ₃ (corners.θ₀ + 2 * Real.pi), ∀ᶠ ξ in 𝓝[closedBall 0 1] ζ,
    chart.param ξ ∈ b l → ξ ∈ arc corners.θ₃ (corners.θ₀ + 2 * Real.pi)

omit [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- Two pairs with the same sum and product are equal up to order. -/
theorem eq_or_swap {p q r t : ℂ} (hs : p + q = r + t) (hp : p * q = r * t) :
    (p = r ∧ q = t) ∨ (p = t ∧ q = r) := by
  have h : (p - r) * (p - t) = 0 := by linear_combination p * hs - hp
  rcases mul_eq_zero.1 h with h | h <;> rw [sub_eq_zero] at h
  · exact Or.inl ⟨h, by linear_combination hs - h⟩
  · exact Or.inr ⟨h, by linear_combination hs - h⟩

omit [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- For two disjoint closed sets of the closed disc, two closed parts of them with closed
complements give closed disjoint sets of sums and products. -/
theorem exists_closed_sumProd {K₁ K₂ A₁ A₂ : Set ℂ} (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂)
    (hd : Disjoint K₁ K₂) (hA₂ : A₂ ⊆ K₂) (hc₁ : IsClosed (K₁ \ A₁))
    (hc₂ : IsClosed (K₂ \ A₂)) :
    ∃ E : Set (ℂ × ℂ), IsClosed E ∧ Disjoint (sumProd A₁ A₂) E ∧
      ∀ ζ ∈ K₁, ∀ η ∈ K₂, (ζ + η, ζ * η) ∈ sumProd A₁ A₂ ∪ E := by
  have hF : Continuous fun c : ℂ × ℂ => (c.1 + c.2, c.1 * c.2) := by fun_prop
  refine ⟨sumProd (K₁ \ A₁) K₂ ∪ sumProd K₁ (K₂ \ A₂),
    ((((hK₁.of_isClosed_subset hc₁ sdiff_subset).prod hK₂).image hF).isClosed).union
      (((hK₁.prod (hK₂.of_isClosed_subset hc₂ sdiff_subset)).image hF).isClosed),
    Set.disjoint_left.2 ?_, fun ζ hζ η hη => ?_⟩
  · rintro _ ⟨⟨r, t⟩, ⟨hr, ht⟩, rfl⟩ (⟨⟨p, q⟩, ⟨hp, hq⟩, he⟩ | ⟨⟨p, q⟩, ⟨hp, hq⟩, he⟩) <;>
      rcases eq_or_swap (congrArg Prod.fst he) (congrArg Prod.snd he) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [hp.2 hr, Set.disjoint_left.1 hd hp.1 (hA₂ ht), hq.2 ht,
      Set.disjoint_left.1 hd hp (hA₂ ht)]
  · by_cases h1 : ζ ∈ A₁
    · by_cases h2 : η ∈ A₂
      · exact Or.inl ⟨(ζ, η), ⟨h1, h2⟩, rfl⟩
      · exact Or.inr (Or.inr ⟨(ζ, η), ⟨hζ, hη, h2⟩, rfl⟩)
    · exact Or.inr (Or.inl ⟨(ζ, η), ⟨⟨hζ, h1⟩, hη⟩, rfl⟩)

omit [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- Inside the disc at most one point is opposite to itself. -/
theorem Corners.eq_of_opposite_eq_self (K : Corners) {ζ ξ : ℂ} (hζ : ‖ζ‖ < 1) (hξ : ‖ξ‖ < 1)
    (h : K.opposite ζ = ζ) (h' : K.opposite ξ = ξ) : ζ = ξ := by
  have e₁ := K.add_opposite hζ.le
  have e₂ := K.add_opposite hξ.le
  rw [h] at e₁
  rw [h'] at e₂
  have hz : (ζ - ξ) * (2 - conj K.center * (ζ + ξ)) = 0 := by linear_combination e₁ - e₂
  refine sub_eq_zero.1 ((mul_eq_zero.1 hz).resolve_right fun h0 => ?_)
  have h2 : ‖conj K.center * (ζ + ξ)‖ = 2 := by
    rw [← sub_eq_zero.1 h0]
    simp
  rw [norm_mul, Complex.norm_conj] at h2
  have h3 : ‖ζ + ξ‖ < 2 := (norm_add_le ζ ξ).trans_lt (by linarith)
  nlinarith [norm_nonneg K.center, K.norm_center_lt_one, norm_nonneg (ζ + ξ)]

omit [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- The product of a point and its opposite has non-zero derivative away from the point opposite
to itself, with an inverse near it. -/
theorem Corners.exists_inverse_mul_opposite (K : Corners) {ζ₀ : ℂ} (hζ : ‖ζ₀‖ < 1)
    (hne : K.opposite ζ₀ ≠ ζ₀) :
    ∃ (L : ℂ → ℂ) (l : ℂ), l ≠ 0 ∧ HasDerivAt L l (ζ₀ * K.opposite ζ₀) ∧
      L (ζ₀ * K.opposite ζ₀) = ζ₀ ∧
      ∀ᶠ w in 𝓝 (ζ₀ * K.opposite ζ₀), ‖L w‖ < 1 ∧ L w * K.opposite (L w) = w := by
  set P : ℂ → ℂ := fun ζ => ζ * K.opposite ζ
  set A := K.center
  have hden : ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → 1 - conj A * ζ ≠ 0 := fun ζ h =>
    one_sub_conj_mul_ne_zero K.norm_center_lt_one h
  have hPd : DifferentiableOn ℂ P (ball 0 1) := fun ζ hζb => by
    refine (differentiableAt_id.mul ?_).differentiableWithinAt
    exact ((differentiableOn_blaschke K.norm_center_lt_one).differentiableAt
      (isOpen_ball.mem_nhds hζb)).neg
  have hder : HasDerivAt P ((A - 2 * ζ₀ + conj A * ζ₀ ^ 2) / (1 - conj A * ζ₀) ^ 2) ζ₀ := by
    have h := (((hasDerivAt_id ζ₀).mul ((hasDerivAt_id ζ₀).const_sub A)).div
      (((hasDerivAt_id ζ₀).const_mul (conj A)).const_sub 1) (hden ζ₀ hζ.le))
    simp only [id] at h
    refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ζ => ?_)).congr_deriv ?_
    · simp only [P, Corners.opposite, blaschke, Pi.mul_apply, Pi.div_apply, id]
      rw [← neg_div, neg_sub, mul_div_assoc']
    · simp only [Pi.mul_apply, id]
      congr 1
      ring
  have hne' : (A - 2 * ζ₀ + conj A * ζ₀ ^ 2) / (1 - conj A * ζ₀) ^ 2 ≠ 0 := by
    refine div_ne_zero (fun h => hne ?_) (pow_ne_zero 2 (hden ζ₀ hζ.le))
    rw [Corners.opposite, blaschke, ← neg_div, div_eq_iff (hden ζ₀ hζ.le)]
    linear_combination h
  have hstrict : HasStrictDerivAt P _ ζ₀ :=
    ((hPd.analyticAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hζ))).contDiffAt (n := 1)
      ).hasStrictDerivAt' hder one_ne_zero
  have hl := hstrict.to_localInverse hne'
  have h0 : hstrict.localInverse P _ ζ₀ hne' (P ζ₀) = ζ₀ :=
    (hstrict.eventually_left_inverse hne').self_of_nhds
  refine ⟨_, _, inv_ne_zero hne', hl.hasDerivAt, h0, ?_⟩
  filter_upwards [hl.hasDerivAt.continuousAt.preimage_mem_nhds
    (isOpen_ball.mem_nhds (x := hstrict.localInverse P _ ζ₀ hne' (P ζ₀))
      (by rw [h0]; exact mem_ball_zero_iff.2 hζ)),
    hstrict.eventually_right_inverse hne'] with w hw hw'
  exact ⟨mem_ball_zero_iff.1 hw, hw'⟩

variable {R : Multiset S}

omit [Nonempty S] in
/-- The disc of a square crosses a point once when it is not opposite to itself. -/
theorem hasMultiplicity_one_square (C : DiscChart S) (K : Corners)
    (hR : ∀ q ∈ R, q ∉ C.param '' closedBall 0 1)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)} {s p : ℂ → ℂ}
    (hsp : K.IsPairMap s p)
    (hpts : ∀ z : closedBall (0 : ℂ) 1, ∀ ζ η : ℂ,
      ζ + η = s z → ζ * η = p z → points (u z) = C.param ζ ::ₘ C.param η ::ₘ R)
    {ζ₀ : ℂ} (hζ : ‖ζ₀‖ < 1) (hne : K.opposite ζ₀ ≠ ζ₀) :
    HasMultiplicity SymmetricProductSpace.mk (C.param ζ₀) u 1 := by
  have hη : ‖K.opposite ζ₀‖ < 1 := by
    rw [Corners.opposite, norm_neg]
    exact norm_blaschke_lt_one K.norm_center_lt_one hζ
  have hw : ‖ζ₀ * K.opposite ζ₀‖ < 1 := by
    rw [norm_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) hζ hη.le
  obtain ⟨z₀, hz₀, hpz, honly, k, hk, hpd⟩ :=
    hsp.isDiscMap.exists_preimage K.prod_lt.1 K.prod_lt.2 hw
  obtain ⟨L, l, hl, hLd, hL0, hLev⟩ := K.exists_inverse_mul_opposite hζ hne
  have hz₀c : z₀ ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hz₀.le
  have hext : ∀ z (hz : z ∈ closedBall (0 : ℂ) 1) (ξ : ℂ), ‖ξ‖ ≤ 1 → ξ * K.opposite ξ = p z →
      points (diskExtension u z) = C.param ξ ::ₘ C.param (K.opposite ξ) ::ₘ R := by
    intro z hz ξ hξ h
    rw [diskExtension, dif_pos hz]
    exact hpts ⟨z, hz⟩ _ _ (by rw [K.add_opposite hξ, h, hsp.sum_eq z hz]) h
  have hKR : C.param ζ₀ ∉ R :=
    fun h => hR _ h ⟨ζ₀, mem_closedBall_zero_iff.2 hζ.le, rfl⟩
  refine hasMultiplicity_one C (mem_ball_zero_iff.2 hζ) hz₀ (fun z hz => honly z z.2 ?_)
    (hext z₀ hz₀c ζ₀ hζ.le hpz.symm) (fun h => ?_)
    (hLd.comp_of_eq z₀ hpd hpz.symm) (mul_ne_zero hl hk)
    (by rw [Function.comp_apply, hpz, hL0]) ?_
  · obtain ⟨ζ, η, hζ1, hη1, hs, hp, -⟩ := K.exists_add_mul_eq
      (hsp.isDiscMap.norm_le K.prod_lt.1 K.prod_lt.2 (mem_closedBall_zero_iff.1 z.2))
    rw [hpts z ζ η (hs.trans (hsp.sum_eq z z.2).symm) hp, Multiset.mem_cons, Multiset.mem_cons]
      at hz
    have hcase : ∀ ξ ξ' : ℂ, ‖ξ‖ ≤ 1 → ξ + ξ' = ζ + η → ξ * ξ' = ζ * η →
        C.param ζ₀ = C.param ξ → p (z : ℂ) = ζ₀ * K.opposite ζ₀ := by
      intro ξ ξ' hξ e₁ e₂ e
      have := C.injOn (mem_closedBall_zero_iff.2 hζ.le) (mem_closedBall_zero_iff.2 hξ) e
      subst this
      rw [← hp, ← e₂, K.eq_opposite (η := ξ') hξ (by rw [e₁, e₂, hs, hp])]
    rcases hz with e | e | e
    · exact hcase ζ η hζ1 rfl rfl e
    · exact hcase η ζ hη1 (add_comm _ _) (mul_comm _ _) e
    · exact absurd e hKR
  · rw [Multiset.mem_cons] at h
    exact hne (C.injOn (mem_closedBall_zero_iff.2 hζ.le) (mem_closedBall_zero_iff.2 hη.le)
      (h.resolve_right hKR)).symm
  · filter_upwards [(hpz ▸ hpd.continuousAt.tendsto).eventually hLev,
      isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hz₀)] with z hz hzb
    rw [hext z (ball_subset_closedBall hzb) (L (p z)) hz.1.le hz.2]
    exact Multiset.mem_cons_self _ _

/-- **One orbit for a square.** At the product structure a square has a holomorphic disc, with
domain the indicator of the polygon, and its translates are the only orbit over all classes with
this domain. -/
theorem exists_singleton_square (M : SquareModel a b x y) (hac : ∀ k, IsClosed (a k))
    (hbc : ∀ k, IsClosed (b k)) (hda : Pairwise (Function.onFun Disjoint a))
    (hdb : Pairwise (Function.onFun Disjoint b)) (hd : Dense (offCurves a b))
    {f : S → ℤ} (hf₁ : ∀ p ∈ offCurves a b, p ∈ M.chart.param '' ball 0 1 → f p = 1)
    (hf₀ : ∀ p ∈ offCurves a b, p ∉ M.chart.param '' closedBall 0 1 → f p = 0) :
    ∃ (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d))
      (hW : IsWhitneyDisk (torus a) (torus b) x y u),
      IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) StandardDisk.smulI u ∧
      IsDomain a b (Quot.mk _ ⟨u, hW⟩ : WhitneyClass (torus a) (torus b) x y) f ∧
      (⋃ (ψ : WhitneyClass (torus a) (torus b) x y) (_ : IsDomain a b ψ f),
        unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) StandardDisk.smulI (torus a) (torus b) x y ψ) =
      {{v | IsTranslate u v}} ∧
      ∃ s p, M.corners.IsPairMap s p ∧ ∀ z : closedBall (0 : ℂ) 1, ∀ ζ η : ℂ,
        ζ + η = s z → ζ * η = p z →
          points (u z) = M.chart.param ζ ::ₘ M.chart.param η ::ₘ M.rest := by
  obtain ⟨C, K, hxa, hxb, R, hR, hx, hy, i, j, k, l, hij, hkl, hai, haj, hbk, hbl, hai', haj',
    hbk', hbl'⟩ := M
  have hTa : ∀ t ζ η, points t = C.param ζ ::ₘ C.param η ::ₘ R → (t ∈ torus a ↔
      (C.param ζ ∈ a i ∧ C.param η ∈ a j) ∨ (C.param η ∈ a i ∧ C.param ζ ∈ a j)) :=
    fun t ζ η h => mem_torus_iff_cons_cons hda hxa hij hx
      (hai _ ⟨_, left_mem_Icc.2 K.h01.le, rfl⟩) (haj _ ⟨_, left_mem_Icc.2 K.h23.le, rfl⟩) h
  have hTb : ∀ t ζ η, points t = C.param ζ ::ₘ C.param η ::ₘ R → (t ∈ torus b ↔
      (C.param ζ ∈ b k ∧ C.param η ∈ b l) ∨ (C.param η ∈ b k ∧ C.param ζ ∈ b l)) :=
    fun t ζ η h => mem_torus_iff_cons_cons hdb hxb hkl
      (hx.trans (Multiset.cons_swap _ _ _)) (hbk _ ⟨_, right_mem_Icc.2 K.h12.le, rfl⟩)
      (hbl _ ⟨_, right_mem_Icc.2 K.h30.le, circlePoint_add_two_pi _⟩) h
  have hRoff : ∀ q ∈ R, q ∉ offCurves a b := fun q hq =>
    notMem_offCurves hxa (hx ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hq))
  have hn : 2 + Multiset.card R = d := by
    have := congrArg Multiset.card hx
    rw [Multiset.card_cons, Multiset.card_cons, card_points] at this
    omega
  obtain ⟨u, hW, hu, s, p, hsp, hpts⟩ := exists_squareWhitneyDisk C K hn hx hy
    (fun t ζ hζ η hη h => (hTa t ζ η h).2 (Or.inl ⟨hai ζ hζ, haj η hη⟩))
    fun t ζ hζ η hη h => (hTb t ζ η h).2 (Or.inl ⟨hbk ζ hζ, hbl η hη⟩)
  have hsub : ∀ z, ∀ q ∈ points (u z), q ∈ C.param '' closedBall 0 1 ∨ q ∈ R := by
    intro z q hq
    obtain ⟨ζ, η, hζ1, hη1, hs, hp, -⟩ := K.exists_add_mul_eq
      (hsp.isDiscMap.norm_le K.prod_lt.1 K.prod_lt.2 (mem_closedBall_zero_iff.1 z.2))
    rw [hpts z ζ η (hs.trans (hsp.sum_eq z z.2).symm) hp, Multiset.mem_cons, Multiset.mem_cons]
      at hq
    rcases hq with rfl | rfl | h
    exacts [Or.inl ⟨ζ, mem_closedBall_zero_iff.2 hζ1, rfl⟩,
      Or.inl ⟨η, mem_closedBall_zero_iff.2 hη1, rfl⟩, Or.inr h]
  refine ⟨u, hW, hu, and_assoc.1 ⟨exists_singleton_of_isTranslate C hd hRoff (fun ζ hζ ho => ?_)
    hW hu hsub
    (fun q hq hqU => ?_) (fun v hvW hv huU hvU => ?_) hf₁ hf₀, s, p, hsp, hpts⟩⟩
  · have hA : ∀ {i : Fin d} {q : S}, q ∈ a i → q ∉ offCurves a b :=
      fun h ho => ho (Or.inl (mem_iUnion.2 ⟨_, h⟩))
    have hB : ∀ {i : Fin d} {q : S}, q ∈ b i → q ∉ offCurves a b :=
      fun h ho => ho (Or.inr (mem_iUnion.2 ⟨_, h⟩))
    rcases mem_arc_or_mem_arc K.θ₀ K.θ₂ hζ with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
    · rcases le_total t K.θ₁ with h | h
      · exact hA (hai _ ⟨t, ⟨ht.1, h⟩, rfl⟩) ho
      · exact hB (hbk _ ⟨t, ⟨h, ht.2⟩, rfl⟩) ho
    · rcases le_total t K.θ₃ with h | h
      · exact hA (haj _ ⟨t, ⟨ht.1, h⟩, rfl⟩) ho
      · exact hB (hbl _ ⟨t, ⟨h, ht.2⟩, rfl⟩) ho
  · -- the multiplicity is locally constant, and only one point is opposite to itself
    obtain ⟨ζ₀, hζ₀, rfl⟩ := hqU
    have hoff : ∀ {r : S}, r ∈ offCurves a b → (∀ m, r ∉ a m) ∧ ∀ m, r ∉ b m := fun hr =>
      ⟨fun m h => hr (Or.inl (mem_iUnion.2 ⟨m, h⟩)), fun m h => hr (Or.inr (mem_iUnion.2 ⟨m, h⟩))⟩
    obtain ⟨n, hn'⟩ := CLS.exists_hasClassMultiplicity (hoff hq).1 (hoff hq).2
      (Quot.mk _ ⟨u, hW⟩ : WhitneyClass (torus a) (torus b) x y)
    have hopen : IsOpen (offCurves a b) :=
      ((isClosed_iUnion_of_finite hac).union (isClosed_iUnion_of_finite hbc)).isOpen_compl
    have hev : ∀ᶠ ξ in 𝓝[≠] ζ₀, ‖ξ‖ < 1 ∧ K.opposite ξ ≠ ξ ∧ C.param ξ ∈ offCurves a b ∧
        HasClassMultiplicity SymmetricProductSpace.mk a b (C.param ξ)
          (Quot.mk _ ⟨u, hW⟩ : WhitneyClass (torus a) (torus b) x y) n := by
      have hcrit : ∀ᶠ ξ in 𝓝[≠] ζ₀, ‖ξ‖ < 1 → K.opposite ξ ≠ ξ := by
        by_cases h : K.opposite ζ₀ = ζ₀
        · filter_upwards [self_mem_nhdsWithin] with ξ hξ hξ1 hop using
            hξ (K.eq_of_opposite_eq_self hξ1 (mem_ball_zero_iff.1 hζ₀) hop h)
        · have hc : ContinuousAt K.opposite ζ₀ :=
            ((differentiableOn_blaschke K.norm_center_lt_one).differentiableAt
              (isOpen_ball.mem_nhds hζ₀)).neg.continuousAt
          filter_upwards [nhdsWithin_le_nhds
            ((hc.sub continuousAt_id).eventually_ne (sub_ne_zero.2 h))] with ξ hξ _
          exact sub_ne_zero.1 hξ
      filter_upwards [hcrit, nhdsWithin_le_nhds (isOpen_ball.mem_nhds hζ₀),
        nhdsWithin_le_nhds (C.continuous_param.continuousAt.preimage_mem_nhds
          (hopen.mem_nhds hq)),
        nhdsWithin_le_nhds (C.continuous_param.continuousAt.eventually
          (CLS.eventually_hasClassMultiplicity hac hbc (hoff hq).1 (hoff hq).2 hn'))]
        with ξ h1 h2 h3 h4
      exact ⟨mem_ball_zero_iff.1 h2, h1 (mem_ball_zero_iff.1 h2), h3, h4⟩
    obtain ⟨ξ, hξ, hξne, hξoff, hξn⟩ := hev.exists
    have h1 : HasClassMultiplicity SymmetricProductSpace.mk a b (C.param ξ)
        (Quot.mk _ ⟨u, hW⟩ : WhitneyClass (torus a) (torus b) x y) 1 :=
      ⟨u, hW, rfl, hasMultiplicity_one_square C K hR hsp hpts hξ hξne⟩
    exact DiagramClasses.hasClassMultiplicity_unique (hoff hξoff).1 (hoff hξoff).2 hξn h1 ▸ hn'
  · have hK : ∀ {A : Set S}, IsClosed A → IsCompact (closedBall (0 : ℂ) 1 ∩ C.param ⁻¹' A) :=
      fun h => (isCompact_closedBall 0 1).inter_right (h.preimage C.continuous_param)
    have hcb : ∀ {u v : ℝ} {ζ : ℂ}, ζ ∈ arc u v → ζ ∈ closedBall (0 : ℂ) 1 :=
      fun h => mem_closedBall_zero_iff.2 (norm_of_mem_arc h).le
    obtain ⟨Ea, hEa, hda', ha'⟩ := exists_closed_sumProd (hK (hac i)) (hK (hac j))
      (((hda hij).preimage C.param).mono inter_subset_right inter_subset_right)
      (fun ζ h => ⟨hcb h, haj ζ h⟩)
      (isClosed_sep_diff C.continuous_param.continuousOn (hac i) hai')
      (isClosed_sep_diff C.continuous_param.continuousOn (hac j) haj')
    obtain ⟨Eb, hEb, hdb', hb'⟩ := exists_closed_sumProd (hK (hbc k)) (hK (hbc l))
      (((hdb hkl).preimage C.param).mono inter_subset_right inter_subset_right)
      (fun ζ h => ⟨hcb h, hbl ζ h⟩)
      (isClosed_sep_diff C.continuous_param.continuousOn (hbc k) hbk')
      (isClosed_sep_diff C.continuous_param.continuousOn (hbc l) hbl')
    refine isTranslate_of_square C K hR hx hy hEa hEb hda' hdb'
      (fun t ht ζ hζ η hη h => ?_) (fun t ht ζ hζ η hη h => ?_) hW hvW hu hv huU hvU
    · rcases (hTa t ζ η h).1 ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ha' ζ ⟨hζ, h1⟩ η ⟨hη, h2⟩
      · rw [add_comm ζ η, mul_comm ζ η]
        exact ha' η ⟨hη, h1⟩ ζ ⟨hζ, h2⟩
    · rcases (hTb t ζ η h).1 ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hb' ζ ⟨hζ, h1⟩ η ⟨hη, h2⟩
      · rw [add_comm ζ η, mul_comm ζ η]
        exact hb' η ⟨hη, h1⟩ ζ ⟨hζ, h2⟩

end NICE

end FloerAnalysis
