import Canon.CobordismSingularities.LinkEvaluation
import Canon.CobordismSingularities.Structured.ProductGraphs
import Canon.Lemmas.CobordismSingularities.ParametrisedSum
import Canon.Lemmas.CobordismSingularities.SliceBox
import Canon.Lemmas.CobordismSingularities.Structured.Shift

/-!
# The free boundary of a product with smoothed fibres

In a product of manifolds with free boundary with smoothed fibres the stratum of the greatest
codimension is the boundary, put at the slots and framed by the frames.  It is a stratum.

## Main results

* `CobordismSingularities.StructuredSingularityDatum.isBundleStratum_productTop`: the new stratum.
-/

open CategoryTheory Bundle HigherBord Function

open scoped ContDiff

namespace CobordismSingularities

variable {n k l m : ℕ}

/-- The times in the last directions are read off from completed times. -/
theorem lastTimes_lastDirection (h : k + (n - (k + 1) + 1) = n) (a : ℝ)
    (t : Fin (n - (k + 1) + 1) → ℝ) (p : Fin (n - (k + 1) + 1)) :
    lastTimes n k a t (lastDirection h p) = t p := by
  have e : ¬ ((lastDirection h p : Fin n) : ℕ) < k := by simp [lastDirection]
  rw [lastTimes, if_neg e]
  exact congrArg t (Fin.ext (by simp [lastDirection]))

/-- In the first directions completed times have the given value. -/
theorem lastTimes_of_lt (a : ℝ) (t : Fin (n - (k + 1) + 1) → ℝ) {i : Fin n} (hi : (i : ℕ) < k) :
    lastTimes n k a t i = a :=
  if_pos hi

/-- Every direction is among the first ones or the last ones. -/
theorem exists_lastDirection_eq (h : k + (n - (k + 1) + 1) = n) {i : Fin n} (hi : ¬ (i : ℕ) < k) :
    ∃ p, lastDirection h p = i :=
  ⟨⟨(i : ℕ) - k, by omega⟩, Fin.ext (by simp [lastDirection]; omega)⟩

/-- Completed times depend on all the times in the last directions. -/
theorem lastTimes_injective (h : k + (n - (k + 1) + 1) = n) (a : ℝ) :
    Injective fun t => lastTimes n k a t := fun t t' e => funext fun p => by
  have := congrFun e (lastDirection h p)
  simpa [lastTimes_lastDirection] using this

/-- In the last directions the intervals of a product are those of the bordism. -/
theorem productIntervals_lastDirection (h : k + (n - (k + 1) + 1) = n) {c : Fin n → SimplexCategory}
    (φ : c ⟶ morphismIndex n k)
    (I : ∀ p : Fin (n - (k + 1) + 1), IntSimplex (c (lastDirection h p)).len l)
    (p : Fin (n - (k + 1) + 1)) : productIntervals h φ I (lastDirection h p) = I p := by
  have key : ∀ q, q = p → ∀ e : c (lastDirection h p) = c (lastDirection h q),
      (I q).reindex (eqToHom e).toOrderHom = I p := by
    rintro q rfl e
    rfl
  have e : ¬ ((lastDirection h p : Fin n) : ℕ) < k := by simp [lastDirection]
  rw [productIntervals, dif_neg e]
  exact key _ (Fin.ext (by simp [lastDirection])) _

/-- The intervals of a product leave the time `1/2` of the first directions free. -/
theorem productIntervals_free (h : k + (n - (k + 1) + 1) = n) {c : Fin n → SimplexCategory}
    (φ : c ⟶ morphismIndex n k)
    (I : ∀ p : Fin (n - (k + 1) + 1), IntSimplex (c (lastDirection h p)).len l) {i : Fin n}
    (hi : (i : ℕ) < k) (j : Fin ((c i).len + 1)) (s : ExtSimplex l) :
    1 / 2 < (productIntervals h φ I i).a j s ∨ (productIntervals h φ I i).b j s < 1 / 2 := by
  rw [productIntervals, dif_pos hi]
  simp only [IntSimplex.reindex, StructuredSingularityDatum.linkIntervalsOver, IntSimplex.spatial,
    linkIntervals, if_pos hi, endIntervals]
  split <;> [right; left] <;> norm_num

/-- Off the boundary of the looping, the times of a product lie in the box of its intervals. -/
theorem lastTimes_mem_boxFamily (h : k + (n - (k + 1) + 1) = n) {c : Fin n → SimplexCategory}
    {φ : c ⟶ morphismIndex n k} (hφ : ¬ (UnitPart.looped k (morphismIndex n k)).Mem φ)
    (I : ∀ p : Fin (n - (k + 1) + 1), IntSimplex (c (lastDirection h p)).len l)
    {q : (Fin (n - (k + 1) + 1) → ℝ) × ExtSimplex l} (hq : q ∈ boxFamily I) :
    ((lastTimes n k (1 / 2) q.1, q.2) : (Fin n → ℝ) × ExtSimplex l) ∈
      boxFamily (productIntervals h φ I) := by
  intro i
  by_cases hi : (i : ℕ) < k
  · have hlen : (morphismIndex n k i).len = 1 := by rw [morphismIndex_of_lt hi]
    have hne : ((φ i).toOrderHom 0 : ℕ) = 0 ∧
        ((φ i).toOrderHom (Fin.last (c i).len) : ℕ) ≠ 0 := by
      by_contra hc
      refine hφ ⟨i, hi, (φ i).toOrderHom 0, fun x => Fin.ext ?_⟩
      have h1 : ((φ i).toOrderHom 0 : ℕ) ≤ (φ i).toOrderHom x :=
        (φ i).toOrderHom.monotone (Fin.zero_le x)
      have h2 : ((φ i).toOrderHom x : ℕ) ≤ (φ i).toOrderHom (Fin.last _) :=
        (φ i).toOrderHom.monotone (Fin.le_last x)
      have h3 : ((φ i).toOrderHom (Fin.last (c i).len) : ℕ) <
          (morphismIndex n k i).len + 1 := Fin.isLt _
      omega
    simp only [lastTimes, if_pos hi, productIntervals, dif_pos hi, IntSimplex.reindex,
      StructuredSingularityDatum.linkIntervalsOver, IntSimplex.spatial, linkIntervals,
      endIntervals, hne.1, if_pos, if_neg hne.2]
    norm_num
  · obtain ⟨p, rfl⟩ := exists_lastDirection_eq h hi
    show (productIntervals h φ I (lastDirection h p)).a 0 q.2 <
        lastTimes n k (1 / 2) q.1 (lastDirection h p) ∧
      lastTimes n k (1 / 2) q.1 (lastDirection h p) <
        (productIntervals h φ I (lastDirection h p)).b (Fin.last _) q.2
    rw [productIntervals_lastDirection, lastTimes_lastDirection]
    exact hq p

/-- The times in the last directions of a point of the box of a product lie in the box of the
bordism. -/
theorem boxFamily_of_productIntervals (h : k + (n - (k + 1) + 1) = n) {c : Fin n → SimplexCategory}
    (φ : c ⟶ morphismIndex n k)
    (I : ∀ p : Fin (n - (k + 1) + 1), IntSimplex (c (lastDirection h p)).len l)
    {q : (Fin n → ℝ) × ExtSimplex l} (hq : q ∈ boxFamily (productIntervals h φ I)) :
    ((fun p => q.1 (lastDirection h p), q.2) :
      (Fin (n - (k + 1) + 1) → ℝ) × ExtSimplex l) ∈ boxFamily I := fun p => by
  simpa only [productIntervals_lastDirection] using hq (lastDirection h p)

namespace StructuredSingularityDatum

/-- The vector with given coordinates in a frame depends continuously on both. -/
theorem continuous_frameVector (X : StructuredSingularityDatum n (k + 1)) :
    Continuous fun q : X.TopFrame × EuclideanSpace ℝ (Fin (n - (k + 1))) =>
      (⟨q.1.proj, q.1.basis.repr.symm q.2⟩ : X.topBundle.Total) := by
  have h := continuous_totalSpace_sum_smul (F := EuclideanSpace ℝ (Fin (n - (k + 1))))
    (E := X.topBundle.Fiber) (Y := X.TopFrame × EuclideanSpace ℝ (Fin (n - (k + 1))))
    (Finset.univ : Finset (Fin (n - (k + 1)))) (f := fun q => q.1.proj)
    (OrthonormalFrameB.continuous_proj.comp continuous_fst)
    (c := fun i q => q.2 i) (v := fun i q => q.1.basis i)
    (fun i _ => (PiLp.continuous_apply 2 _ i).comp continuous_snd)
    (fun i _ => (OrthonormalFrameB.continuous_basis_apply i).comp continuous_fst)
  exact h.congr fun q => congrArg (TotalSpace.mk _) (q.1.basis.sum_repr_symm q.2)

/-- The new stratum of a product with free boundary: the free boundary, put at the slots and
framed by the frames. -/
theorem isBundleStratum_productTop (X : StructuredSingularityDatum n (k + 1))
    (α : C(ExtSimplex l, X.TopFrame)) {L : Type} {c : Fin n → SimplexCategory}
    (φ : c ⟶ morphismIndex n k)
    (I : ∀ p : Fin (n - (k + 1) + 1), IntSimplex (c (lastDirection X.length_eq p)).len l)
    (H : Fin m → Set (StratumGraph (n - (k + 1) + 1) 1 L l))
    (hH : IsStratum 0 I H)
    (hemp : (UnitPart.looped k (morphismIndex n k)).Mem φ → ∀ β, H β = ∅) :
    IsBundleStratum (j := k + 1) (E := X.topBundle.Fiber) 0 (productIntervals X.length_eq φ I)
      fun β => X.productTop α (H β) := by
  classical
  have hkn : k + 1 ≤ n := X.length_le
  obtain ⟨r, σ, hdisj, hσ⟩ := hH
  set N : ℕ := (Finset.range r).sup fun q => wallSlot k q + 1
  have hN : ∀ q < r, wallSlot k q < N := fun q hq =>
    Nat.lt_of_succ_le (Finset.le_sup (f := fun q => wallSlot k q + 1) (Finset.mem_range.2 hq))
  let L₀ : ℕ → ℕ := fun q => k + 2 * q + 1
  have hL₀ : Injective L₀ := fun a b e => by simp only [L₀] at e; omega
  have hd : Disjoint (Set.range (wallSlot k)) (Set.range L₀) := by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
    cases p with
    | zero => simp only [L₀, wallSlot_zero] at hq; omega
    | succ p =>
      have e := bodySlot_sub_add_one k p
      have h2 : 2 ^ (k + 1) * (p + 1) = 2 * (2 ^ k * (p + 1)) := by rw [pow_succ]; ring
      have h3 : k ≤ bodySlot k p := Nat.le_add_right _ _
      simp only [L₀, wallSlot] at hq
      omega
  let τ := (sliceBox (linkIntervals n k) (show k ≤ n by omega) (fun i hi j s => by
    simp only [linkIntervals, if_pos hi, endIntervals]
    split <;> [right; left] <;> norm_num)).spatial (fun _ : Fin (l + 1) => (0 : Fin 1))
  have hin : ∀ i : Fin n, (i : ℕ) < k → ∀ s, (τ.I i).a 0 s < 1 / 2 ∧
      1 / 2 < (τ.I i).b (Fin.last (morphismIndex n k i).len) s := fun i hi s => by
    have e : (Fin.last (morphismIndex n k i).len : ℕ) ≠ 0 := by
      rw [Fin.val_last, morphismIndex_of_lt hi]
      exact one_ne_zero
    simp only [τ, sliceBox, PBordSimplex.spatial, IntSimplex.spatial, linkIntervals, if_pos hi,
      endIntervals, Fin.val_zero, if_pos, if_neg e]
    norm_num
  have hex := fun β => exists_pBordSimplex_fibreSum (m := n - (k + 1))
    (d := n - (k + 1) + 1) (k := k) (show k + (n - (k + 1) + 1) = n by omega)
    (show n - (k + 1) + (n - (k + 1) + 1) = n - (k + 1) + 1 - 1 + (n - k) by omega)
    (σ β) τ (productIntervals X.length_eq φ I) (wallSlot_injective k) hL₀ hd hN
    (fun q hq => absurd hq (Nat.not_lt_zero q)) (fun b hb i hi => hb.2 i hi) hin
    (fun b hb t ht hbox => ⟨hbox, fun i hi => (ht i hi).trans (hb.2 i hi)⟩)
    (fun q hq => by
      rw [(hσ β).1]
      exact boxFamily_of_productIntervals X.length_eq φ I hq)
    (fun i j s t h1 h2 => by
      rw [(hσ β).1]
      change (productIntervals X.length_eq φ I (lastDirection X.length_eq i)).a j s ≤ t at h1
      change t ≤ (productIntervals X.length_eq φ I (lastDirection X.length_eq i)).b j s at h2
      rw [productIntervals_lastDirection] at h1 h2
      exact ⟨j, h1, h2⟩)
    (fun i hi => productIntervals_free X.length_eq φ I hi)
  choose ρ hρI hρM hρV using hex
  let P : (Fin (N + 1) → ℝ) → (Fin r → ℝ) :=
    fun x q => x ⟨wallSlot k q, Nat.lt_succ_of_lt (hN q q.2)⟩
  have hP : ∀ (x : Fin (N + 1) → ℝ) (u : Fin r → ℝ) (u₂ : Fin 0 → ℝ),
      extendZero (N + 1) x =
        extend (wallSlot k) (extendZero r u) 0 + extend L₀ (extendZero 0 u₂) 0 →
      P x = u ∧ extendZero (N + 1) x = wallSlotEmb k (extendZero r u) := by
    intro x u u₂ hx
    have h0 : extend L₀ (extendZero 0 u₂) 0 = 0 := funext fun i => by
      by_cases hi : ∃ q, L₀ q = i
      · obtain ⟨q, rfl⟩ := hi
        simp [hL₀.extend_apply, extendZero]
      · exact extend_apply' _ _ _ hi
    rw [h0, add_zero] at hx
    refine ⟨funext fun q => ?_, hx⟩
    have := congrFun hx (wallSlot k q)
    simpa [(wallSlot_injective k).extend_apply, extendZero, P,
      Nat.lt_succ_of_lt (hN q q.2)] using this
  let late : (Fin n → ℝ) → (Fin (n - (k + 1) + 1) → ℝ) :=
    fun t p => t (lastDirection X.length_eq p)
  let pt : Total (N + 1) n l → Total r (n - (k + 1) + 1) l :=
    fun x => (P x.1, late x.2.1, x.2.2)
  have hpt : ∀ β, ∀ x ∈ (ρ β).M, pt x ∈ (σ β).M ∧
      extendZero (N + 1) x.1 = wallSlotEmb k (extendZero r (pt x).1) ∧
      x.2.1 = lastTimes n k (1 / 2) (late x.2.1) := by
    intro β x hx
    rw [hρM] at hx
    obtain ⟨-, hf, a, ha, hax, b, -, -, he⟩ := hx
    obtain ⟨h1, h2⟩ := hP _ _ _ he
    have e : pt x = a := Prod.ext h1 hax.symm
    refine ⟨e ▸ ha, e ▸ h2, funext fun i => ?_⟩
    by_cases hi : (i : ℕ) < k
    · rw [hf i hi, lastTimes_of_lt _ _ hi]
    · obtain ⟨p, rfl⟩ := exists_lastDirection_eq X.length_eq hi
      rw [lastTimes_lastDirection]
  let vc : (Fin (N + 1) → ℝ) × (Fin n → ℝ) →
      (Fin r → ℝ) × (Fin (n - (k + 1) + 1) → ℝ) :=
    fun v => (P v.1, late v.2)
  have hvert : ∀ β, ∀ x ∈ (ρ β).M, ∀ v, v ∈ verticalSpace (ρ β).M x ↔
      vc v ∈ verticalSpace (σ β).M (pt x) ∧
        extendZero (N + 1) v.1 = wallSlotEmb k (extendZero r (vc v).1) ∧
        v.2 = lastTimes n k 0 (vc v).2 := by
    intro β x hx v
    obtain ⟨hx1, -, -⟩ := hpt β x hx
    have hx' := hx
    rw [hρM] at hx'
    obtain ⟨-, -, a, ha, hax, b, hb, hbx, he⟩ := hx'
    have ea : pt x = a := Prod.ext (hP _ _ _ he).1 hax.symm
    rw [ea, hρV β x hx a ha hax b hb hbx he v]
    constructor
    · rintro ⟨w, hw, u, -, hv, hv0, hv1⟩
      obtain ⟨h1, h2⟩ := hP _ _ _ hv
      have ew : vc v = w := Prod.ext h1 (funext hv1)
      refine ⟨ew ▸ hw, ew ▸ h2, funext fun i => ?_⟩
      by_cases hi : (i : ℕ) < k
      · rw [hv0 i hi, lastTimes_of_lt _ _ hi]
      · obtain ⟨p, rfl⟩ := exists_lastDirection_eq X.length_eq hi
        rw [lastTimes_lastDirection]
    · rintro ⟨hw, h1, h2⟩
      refine ⟨vc v, hw, 0, zero_mem _, h1.trans ?_, fun i hi => ?_, fun i => rfl⟩
      · funext i
        by_cases hi : ∃ q, L₀ q = i
        · obtain ⟨q, rfl⟩ := hi
          simp [wallSlotEmb, hL₀.extend_apply, extendZero]
        · simp [wallSlotEmb, extend_apply' _ _ _ hi]
      · rw [congrFun h2 i, lastTimes_of_lt _ _ hi]
  let R : (Fin r → ℝ) → (Fin (N + 1) → ℝ) := fun u i => wallSlotEmb k (extendZero r u) i
  have hR : ∀ u, extendZero (N + 1) (R u) = wallSlotEmb k (extendZero r u) := fun u => by
    refine extendZero_restrict fun i hi => ?_
    by_cases hs : ∃ q, wallSlot k q = i
    · obtain ⟨q, rfl⟩ := hs
      rw [wallSlotEmb_apply, extendZero, dif_neg fun hq => absurd (hN q hq) (by omega)]
    · exact extend_apply' _ _ _ hs
  have hPR : ∀ u, P (R u) = u := fun u => funext fun q => by
    show wallSlotEmb k (extendZero r u) (wallSlot k q) = _
    simp [wallSlotEmb_apply, extendZero]
  have hlate : ∀ c' t, late (lastTimes n k c' t) = t := fun c' t =>
    funext fun p => lastTimes_lastDirection X.length_eq c' t p
  refine ⟨N + 1, ρ, fun β β' hne => Set.disjoint_left.2 fun x hx hx' =>
      Set.disjoint_left.1 (hdisj hne) (hpt β x hx).1 (hpt β' x hx').1,
    fun β => ⟨hρI β, fun x hx p hp => absurd hp (Nat.not_lt_zero _), ?_⟩⟩
  obtain ⟨-, -, Fσ, hFσ, hlin, hG⟩ := hσ β
  have hnn : ∀ x : Total r (n - (k + 1) + 1) l, ∀ p : Fin r, (p : ℕ) < 0 → 0 ≤ x.1 p :=
    fun x p hp => absurd hp (Nat.not_lt_zero _)
  let ψ : cornerBundle (ρ β).M 0 → cornerBundle (σ β).M 0 := fun q =>
    ⟨(pt q.1.1, vc q.1.2),
      ⟨(hpt β _ q.2.1.1).1, ((hvert β _ q.2.1.1 _).1 q.2.1.2).1⟩, hnn _⟩
  have hψ : Continuous ψ := by
    refine Continuous.subtype_mk ?_ _
    have hPc : Continuous P := continuous_pi fun q => continuous_apply _
    have hlc : Continuous late := continuous_pi fun p => continuous_apply _
    exact ((hPc.comp (continuous_fst.comp continuous_fst)).prodMk
      ((hlc.comp (continuous_fst.comp (continuous_snd.comp continuous_fst))).prodMk
        (continuous_snd.comp (continuous_snd.comp continuous_fst)))).prodMk
      ((hPc.comp (continuous_fst.comp continuous_snd)).prodMk
        (hlc.comp (continuous_snd.comp continuous_snd))) |>.comp continuous_subtype_val
  refine ⟨fun q => ⟨(α q.1.1.2.2).proj, (α q.1.1.2.2).basis.repr.symm (Fσ (ψ q)).snd⟩,
    ?_, fun x hx _ => ?_, ?_⟩
  · exact (continuous_frameVector X).comp
      ((α.continuous.comp (continuous_snd.comp (continuous_snd.comp
        (continuous_fst.comp continuous_subtype_val)))).prodMk
        (continuous_snd.comp ((Bundle.Trivial.isInducing_toProd _ _).continuous.comp
          (hFσ.comp hψ))))
  · obtain ⟨lab, e, hval⟩ := hlin (pt x) (hpt β x hx).1 (hnn _)
    let f : verticalSpace (ρ β).M x →ₗ[ℝ] verticalSpace (σ β).M (pt x) :=
      { toFun := fun v => ⟨vc v.1, ((hvert β x hx v.1).1 v.2).1⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hf : Bijective f := by
      refine ⟨fun v v' hvv => ?_, fun w => ?_⟩
      · have h1 : vc v.1 = vc v'.1 := congrArg Subtype.val hvv
        obtain ⟨-, a1, a2⟩ := (hvert β x hx v.1).1 v.2
        obtain ⟨-, b1, b2⟩ := (hvert β x hx v'.1).1 v'.2
        refine Subtype.ext (Prod.ext (extendZero_injective _ ?_) ?_)
        · rw [a1, b1, h1]
        · rw [a2, b2, h1]
      · let v : (Fin (N + 1) → ℝ) × (Fin n → ℝ) := (R w.1.1, lastTimes n k 0 w.1.2)
        have hvw : vc v = w.1 := Prod.ext (hPR _) (hlate _ _)
        exact ⟨⟨v, (hvert β x hx v).2 ⟨hvw.symm ▸ w.2, hvw.symm ▸ hR w.1.1,
          hvw.symm ▸ rfl⟩⟩, Subtype.ext hvw⟩
    refine ⟨_, ((LinearEquiv.ofBijective f hf).trans e).trans
      (α x.2.2).basis.repr.symm.toLinearEquiv, fun q hq => ?_⟩
    subst hq
    have := hval (ψ q) rfl
    exact congrArg (fun y : TotalSpace (EuclideanSpace ℝ (Fin (n - (k + 1))))
        (Trivial (WithDiscreteTopology L) (EuclideanSpace ℝ (Fin (n - (k + 1))))) =>
      (⟨(α q.1.1.2.2).proj, (α q.1.1.2.2).basis.repr.symm y.snd⟩ : X.topBundle.Total)) this
  · ext z
    constructor
    · rintro ⟨zS, hzS, hz1, hz2⟩
      rw [hG] at hzS
      obtain ⟨⟨⟨a, w⟩, ⟨ha, hw⟩, ha0⟩, hzeq⟩ := hzS
      subst hzeq
      let x : Total (N + 1) n l := (R a.1, lastTimes n k (1 / 2) a.2.1, a.2.2)
      have hbox : a.2 ∈ boxFamily I := (hσ β).1 ▸ (σ β).subset_box a ha
      have hφ : ¬ (UnitPart.looped k (morphismIndex n k)).Mem φ := fun hm => by
        have := hemp hm β
        rw [hG, Set.eq_empty_iff_forall_notMem] at this
        exact this _ ⟨⟨(a, w), ⟨ha, hw⟩, hnn a⟩, rfl⟩
      have hxM : x ∈ (ρ β).M := by
        rw [hρM]
        refine ⟨lastTimes_mem_boxFamily X.length_eq hφ I hbox,
          fun i hi => lastTimes_of_lt _ _ hi, a, ha, ?_,
          (Fin.elim0, lastTimes n k (1 / 2) fun p => if (p : ℕ) = 0 then 7 / 8 else 1 / 2,
            a.2.2), ?_, rfl, ?_⟩
        · exact Prod.ext (hlate _ _).symm rfl
        · refine ⟨fun i => ?_, fun i hi =>
            lastTimes_of_lt (1 / 2) (fun p => if (p : ℕ) = 0 then 7 / 8 else 1 / 2) hi⟩
          by_cases hi : (i : ℕ) < k
          · show (linkIntervals n k i).a 0 _ <
                lastTimes n k (1 / 2) (fun p => if (p : ℕ) = 0 then 7 / 8 else 1 / 2) i ∧
              lastTimes n k (1 / 2) (fun p => if (p : ℕ) = 0 then 7 / 8 else 1 / 2) i <
                (linkIntervals n k i).b (Fin.last (morphismIndex n k i).len) _
            have e : (Fin.last (morphismIndex n k i).len : ℕ) ≠ 0 := by
              rw [Fin.val_last, morphismIndex_of_lt hi]
              exact one_ne_zero
            simp only [lastTimes_of_lt _ _ hi, linkIntervals, if_pos hi, endIntervals,
              Fin.val_zero, if_pos, if_neg e]
            norm_num
          · show (linkIntervals n k i).a 0 _ <
                lastTimes n k (1 / 2) (fun p => if (p : ℕ) = 0 then 7 / 8 else 1 / 2) i ∧
              lastTimes n k (1 / 2) (fun p => if (p : ℕ) = 0 then 7 / 8 else 1 / 2) i <
                (linkIntervals n k i).b (Fin.last (morphismIndex n k i).len) _
            simp only [lastTimes, linkIntervals, if_neg hi]
            by_cases hk : (i : ℕ) = k
            · simp [hk, upperInterval]
              norm_num
            · simp [hk, IntSimplex.unitFamily, show (i : ℕ) - k ≠ 0 by omega]
              norm_num
        · rw [hR]
          funext i
          by_cases hi : ∃ q, L₀ q = i
          · obtain ⟨q, rfl⟩ := hi
            simp [wallSlotEmb, hL₀.extend_apply, extendZero]
          · simp [wallSlotEmb, extend_apply' _ _ _ hi]
      let v : (Fin (N + 1) → ℝ) × (Fin n → ℝ) := (R w.1, lastTimes n k 0 w.2)
      have hpx : pt x = a := Prod.ext (hPR _) (Prod.ext (hlate _ _) rfl)
      have hvv : vc v = w := Prod.ext (hPR _) (hlate _ _)
      have hv : v ∈ verticalSpace (ρ β).M x :=
        (hvert β x hxM v).2 ⟨hvv.symm ▸ hpx.symm ▸ hw, hvv.symm ▸ hR w.1, hvv.symm ▸ rfl⟩
      refine ⟨⟨(x, v), ⟨hxM, hv⟩, fun p hp => absurd hp (Nat.not_lt_zero _)⟩,
        Prod.ext ?_ ?_⟩
      · rw [hz1]
        show (((extendZero (N + 1) (R a.1), _, _), (extendZero (N + 1) (R w.1), _)) :
          FamilyVector n l) = _
        rw [hR, hR]
        exact Prod.ext (Prod.ext (add_zero _).symm rfl) (Prod.ext (add_zero _).symm rfl)
      · rw [hz2]
        have hψx : ψ ⟨(x, v), ⟨hxM, hv⟩, fun p hp => absurd hp (Nat.not_lt_zero _)⟩ =
            ⟨(a, w), ⟨ha, hw⟩, ha0⟩ := Subtype.ext (Prod.ext hpx hvv)
        exact congrArg (fun q : cornerBundle (σ β).M 0 => (⟨(α a.2.2).proj,
          (α a.2.2).basis.repr.symm (Fσ q).snd⟩ : X.topBundle.Total)) hψx
    · rintro ⟨⟨⟨x, v⟩, ⟨hx, hv⟩, hc⟩, rfl⟩
      obtain ⟨-, h1, h2⟩ := hpt β x hx
      obtain ⟨-, v1, v2⟩ := (hvert β x hx v).1 hv
      let q : cornerBundle (σ β).M 0 := ψ ⟨(x, v), ⟨hx, hv⟩, hc⟩
      refine ⟨((q.1.1.toInf, (extendZero r q.1.2.1, q.1.2.2)), Fσ q), ?_, ?_, rfl⟩
      · rw [hG]
        exact ⟨q, rfl⟩
      exact Prod.ext (Prod.ext (h1.trans (add_zero _).symm) (Prod.ext h2 rfl))
        (Prod.ext (v1.trans (add_zero _).symm) v2)

end StructuredSingularityDatum

end CobordismSingularities
