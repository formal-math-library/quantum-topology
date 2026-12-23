/-
Simple curves between marked points that cut out no unpunctured monogon or digon are those that
cannot be contracted.
-/
import Canon.Lemmas.MarkedSurface.TaggedArc.Straighten
import Canon.Lemmas.Topology.FiniteUnionComponents
import Canon.MarkedSurface.TaggedArc.Proofs.PositiveLift

/-!
# Contractible curves between marked points

An arc of a bordered surface is a simple curve between marked points that cuts out no unpunctured
monogon or digon.  Fomin, Shapiro and Thurston say the last condition in a second way: the curve is
not contractible into the marked points or onto the boundary.  Here both are shown to be the same.

If the curve cuts out a disc, the disc carries the deformation.  In the other direction the
deformation lifts to the universal cover of the complement of the marked points, where it shows the
cusps that the curve joins: one cusp, or the two ends of a boundary edge.

## Main results

* `Checks.ContractibleCurve.IsContractible M γ`: the curve `γ` is contractible into `M` or onto the
  boundary.
* `Checks.ContractibleCurve.isContractible_of_cutsOut`: a curve that cuts out an unpunctured monogon
  or digon is contractible.
* `Checks.ContractibleCurve.isSimpleArcCurve_iff`: a simple curve between marked points is an arc if
  and only if it is not contractible.
-/

open Set Metric Filter Topology
open scoped Manifold ContDiff unitInterval

namespace Checks.ContractibleCurve

open MarkedSurface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] {M : Finset S}

/-- The curve `γ` is *contractible into `M` or onto the boundary*: with fixed ends, and without
meeting a marked point in between, it can be deformed into a curve in `M`, which is then one point,
or into a curve on the boundary with no marked point in between. -/
def IsContractible (M : Finset S) (γ : I → S) : Prop :=
  ∃ H : I × I → S, Continuous H ∧ (∀ t, H (0, t) = γ t) ∧ (∀ s, H (s, 0) = γ 0 ∧ H (s, 1) = γ 1) ∧
    (∀ s t, s ≠ 1 → t ≠ 0 → t ≠ 1 → H (s, t) ∉ M) ∧
    ((∀ t, H (1, t) ∈ M) ∨
      ∀ t, t ≠ 0 → t ≠ 1 → H (1, t) ∉ M ∧ H (1, t) ∈ (𝓡∂ 2).boundary S)

section Disc

variable [T2Space S] {γ : I → S} {e : closedBall (0 : ℂ) 1 → S} {z : I → closedBall (0 : ℂ) 1}

/-- A deformation of the disc that fixes the points over `M`, and moves no other point to one over
`M` before its end, deforms the curves in the image of the disc. -/
theorem isContractible_of_deformation (hγ : Continuous γ) (h0 : γ 0 ∈ M) (h1 : γ 1 ∈ M)
    (hint : ∀ t, t ≠ 0 → t ≠ 1 → γ t ∉ M) (he : Continuous e)
    (hinj : ∀ x y, e x = e y → x = y ∨ e x ∈ M) (hz : ∀ t, e (z t) = γ t)
    {K : I × closedBall (0 : ℂ) 1 → closedBall (0 : ℂ) 1} (hK : Continuous K)
    (hK0 : ∀ x, K (0, x) = x) (hKM : ∀ s x, e x ∈ M → e (K (s, x)) = e x)
    (hKs : ∀ s x, s ≠ 1 → e (K (s, x)) ∈ M → e x ∈ M)
    (hK1 : (∀ t, e (K (1, z t)) ∈ M) ∨ ∀ t, t ≠ 0 → t ≠ 1 →
      e (K (1, z t)) ∉ M ∧ e (K (1, z t)) ∈ (𝓡∂ 2).boundary S) : IsContractible M γ := by
  refine ⟨fun q => e (K (q.1, z q.2)), ?_, fun t => (congrArg e (hK0 _)).trans (hz t),
    fun s => ⟨(hKM s _ (hz 0 ▸ h0)).trans (hz 0), (hKM s _ (hz 1 ▸ h1)).trans (hz 1)⟩,
    fun s t hs ht0 ht1 h => hint t ht0 ht1 (hz t ▸ hKs s _ hs h), hK1⟩
  -- the pairs of a point of the square and a point of the disc over it
  let Z : Set ((I × I) × closedBall (0 : ℂ) 1) := {q | e q.2 = γ q.1.2}
  have hZ : IsClosed Z := isClosed_eq (by fun_prop) (by fun_prop)
  have : CompactSpace Z := isCompact_iff_compactSpace.1 hZ.isCompact
  have hp : Continuous fun q : Z => q.1.1 := by fun_prop
  have hq : IsQuotientMap fun q : Z => q.1.1 := hp.isClosedMap.isQuotientMap hp fun q =>
    ⟨⟨(q, z q.2), hz q.2⟩, rfl⟩
  refine hq.continuous_iff.2 ((he.comp (hK.comp (by fun_prop :
    Continuous fun q : Z => (q.1.1.1, q.1.2)))).congr fun q => ?_)
  have h : e q.1.2 = e (z q.1.1.2) := q.2.trans (hz _).symm
  rcases hinj _ _ h with h' | h'
  · exact congrArg (fun x => e (K (q.1.1.1, x))) h'
  · exact (hKM _ _ h').trans (h.trans (hKM _ _ (h ▸ h')).symm)

/-- A curve that bounds an embedded disc whose only marked point is on the curve can be contracted
into that point. -/
theorem isContractible_of_injective (hγ : Continuous γ) (h0 : γ 0 ∈ M) (h1 : γ 1 ∈ M)
    (hint : ∀ t, t ≠ 0 → t ≠ 1 → γ t ∉ M) (he : Continuous e) (hinj : Function.Injective e)
    (hz : ∀ t, e (z t) = γ t) {v : closedBall (0 : ℂ) 1} (hv : ∀ x, e x ∈ M → x = v) :
    IsContractible M γ := by
  have hz0 : e v ∈ M := by rwa [← hv (z 0) (by rwa [hz]), hz]
  refine isContractible_of_deformation hγ h0 h1 hint he (fun x y h => Or.inl (hinj h)) hz
    (K := fun q => ⟨(1 - q.1.1) • q.2.1 + q.1.1 • v.1, convex_closedBall (0 : ℂ) 1 q.2.2 v.2
      (by linarith [q.1.2.2]) q.1.2.1 (by ring)⟩) (Continuous.subtype_mk (by fun_prop) _)
    (fun x => Subtype.ext (by simp)) (fun s x hx => ?_) (fun s x hs hx => ?_) (Or.inl fun t => ?_)
  · rw [hv x hx]
    exact congrArg e (Subtype.ext (by simp [sub_smul]))
  · have h := congrArg Subtype.val (hv _ hx)
    have hs' : (1 - s.1 : ℝ) ≠ 0 := fun h => hs (Subtype.ext (sub_eq_zero.1 h).symm)
    rwa [show x = v from Subtype.ext (smul_right_injective ℂ hs'
      ((eq_sub_of_add_eq h).trans (by simp [sub_smul])))]
  · convert hz0
    simp

/-- A point of the circle on the real axis is a vertex. -/
theorem eq_one_or_eq_neg_one {z : ℂ} (hz : ‖z‖ = 1) (h : z.im = 0) : z = 1 ∨ z = -1 := by
  have h1 := Complex.normSq_eq_norm_sq z
  rw [Complex.normSq_apply, hz, h] at h1
  rcases mul_self_eq_one_iff.1 (by linarith : z.re * z.re = 1) with h' | h'
  · exact Or.inl (Complex.ext h' h)
  · exact Or.inr (Complex.ext h' (by simp [h]))

/-- A curve that bounds, together with a curve on the boundary, a disc whose only marked points are
its two vertices can be deformed onto the boundary. -/
theorem isContractible_of_vertices (hγ : Continuous γ) (h0 : γ 0 ∈ M) (h1 : γ 1 ∈ M)
    (hint : ∀ t, t ≠ 0 → t ≠ 1 → γ t ∉ M) (he : Continuous e)
    (hinj : ∀ x y, e x = e y → x = y ∨ e x ∈ M)
    (hcirc : e '' {z | (z : ℂ) ∈ sphere (0 : ℂ) 1} ⊆ range γ ∪ (𝓡∂ 2).boundary S)
    (hzs : ∀ t, ‖(z t : ℂ)‖ = 1) (hz : ∀ t, e (z t) = γ t)
    (hv : ∀ x, e x ∈ M ↔ (x : ℂ) = 1 ∨ (x : ℂ) = -1) : IsContractible M γ := by
  have hsq (x : closedBall (0 : ℂ) 1) : x.1.re * x.1.re + x.1.im * x.1.im ≤ 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
    exact pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.1 x.2)
  -- the reflection at the real axis, reached by moving all points vertically
  let K : I × closedBall (0 : ℂ) 1 → closedBall (0 : ℂ) 1 := fun q =>
    ⟨⟨q.2.1.re, (1 - 2 * q.1.1) * q.2.1.im⟩, by
      rw [mem_closedBall_zero_iff, ← sq_le_one_iff₀ (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
        Complex.normSq_apply]
      nlinarith [hsq q.2, mul_nonneg (mul_nonneg q.1.2.1 (sub_nonneg.2 q.1.2.2))
        (mul_self_nonneg q.2.1.im)]⟩
  have hK : Continuous K := Continuous.subtype_mk (Complex.equivRealProdCLM.symm.continuous.comp
    (by fun_prop : Continuous fun q : I × closedBall (0 : ℂ) 1 =>
      (q.2.1.re, (1 - 2 * q.1.1) * q.2.1.im))) _
  have hKM (s x) (h : e (K (s, x)) ∈ M) : e x ∈ M := by
    have h1 : x.1.re = 1 ∨ x.1.re = -1 := ((hv _).1 h).imp
      (fun h => by simpa [K] using congrArg Complex.re h)
      fun h => by simpa [K] using congrArg Complex.re h
    have h2 := hsq x
    have h3 : x.1.im = 0 := by rcases h1 with h1 | h1 <;> rw [h1] at h2 <;> nlinarith
    exact (hv x).2 (h1.imp (fun h => Complex.ext h h3) fun h => Complex.ext h (by simp [h3]))
  refine isContractible_of_deformation hγ h0 h1 hint he hinj hz hK
    (fun x => Subtype.ext (by simp [K])) (fun s x hx => congrArg e (Subtype.ext ?_))
    (fun s x _ => hKM s x) (Or.inr fun t ht0 ht1 => ?_)
  · rcases (hv x).1 hx with h | h <;> simp [K, h, Complex.ext_iff]
  have hn : e (K (1, z t)) ∉ M := fun h => hint t ht0 ht1 (hz t ▸ hKM _ _ h)
  have hconj : (K (1, z t) : ℂ) = (starRingEnd ℂ) (z t) :=
    Complex.ext (by simp [K]) (by simp [K]; ring)
  refine ⟨hn, (hcirc ⟨_, ?_, rfl⟩).resolve_left ?_⟩
  · rw [mem_ofPred_eq, hconj, mem_sphere_zero_iff_norm, Complex.norm_conj, hzs]
  rintro ⟨t', ht'⟩
  have hzt' : z t' = K (1, z t) := (hinj _ _ ((hz t').trans ht')).resolve_right fun h => hn (by
    rwa [← ht', ← hz])
  -- the points of the curve over the two halves of the circle
  let A (ε : ℝ) : Set I := {t | γ t ∈ e '' {w | ‖(w : ℂ)‖ = 1 ∧ 0 ≤ ε * (w : ℂ).im}}
  have hA (ε) : IsClosed (A ε) := by
    have h : IsClosed {w : closedBall (0 : ℂ) 1 | ‖(w : ℂ)‖ = 1 ∧ 0 ≤ ε * (w : ℂ).im} :=
      (isClosed_eq (by fun_prop) continuous_const).inter (isClosed_le continuous_const
        (continuous_const.mul (Complex.continuous_im.comp continuous_subtype_val)))
    exact (h.isCompact.image he).isClosed.preimage hγ
  have hAz (ε : ℝ) (s) (h : 0 ≤ ε * (z s : ℂ).im) : s ∈ A ε := ⟨z s, ⟨hzs s, h⟩, hz s⟩
  have him : (z t' : ℂ).im = -(z t : ℂ).im := by rw [hzt', hconj, Complex.conj_im]
  have hI : IsPreconnected (range FareySet.toUnitInterval) := by
    have := isPreconnected_iff_preconnectedSpace.1 (isPreconnected_Ioo (a := (0 : ℝ)) (b := 1))
    exact isPreconnected_range FareySet.continuous_toUnitInterval
  have ht := FareySet.exists_toUnitInterval_eq ht0 ht1
  have ht2 : t' ∈ range FareySet.toUnitInterval := FareySet.exists_toUnitInterval_eq
    (fun h => hn (ht' ▸ h ▸ h0)) fun h => hn (ht' ▸ h ▸ h1)
  obtain ⟨_, ⟨r, rfl⟩, ⟨w, ⟨hw1, hw2⟩, hw⟩, w', ⟨-, hw2'⟩, hw'⟩ :
      (range FareySet.toUnitInterval ∩ (A 1 ∩ A (-1))).Nonempty := by
    refine isPreconnected_closed_iff.1 hI _ _ (hA 1) (hA (-1)) (fun s _ => ?_) ?_ ?_
    · exact (le_total 0 (z s : ℂ).im).imp (fun h => hAz 1 s (by linarith))
        fun h => hAz (-1) s (by linarith)
    · rcases le_total 0 (z t : ℂ).im with h | h
      exacts [⟨t, ht, hAz 1 t (by linarith)⟩, ⟨t', ht2, hAz 1 t' (by linarith)⟩]
    · rcases le_total 0 (z t : ℂ).im with h | h
      exacts [⟨t', ht2, hAz (-1) t' (by linarith)⟩, ⟨t, ht, hAz (-1) t (by linarith)⟩]
  have hr : e w ∉ M :=
    hw ▸ hint _ (FareySet.toUnitInterval_ne_zero r) (FareySet.toUnitInterval_ne_one r)
  obtain rfl := (hinj _ _ (hw.trans hw'.symm)).resolve_right hr
  exact hr ((hv w).2 (eq_one_or_eq_neg_one hw1 (by linarith)))

/-- A curve between marked points that cuts out an unpunctured monogon or digon is contractible. -/
theorem isContractible_of_cutsOut (hγ : Continuous γ) (h0 : γ 0 ∈ M) (h1 : γ 1 ∈ M)
    (hint : ∀ t, t ≠ 0 → t ≠ 1 → γ t ∉ M) (h : CutsOutUnpuncturedPolygon (𝓡∂ 2) M (range γ)) :
    IsContractible M γ := by
  obtain ⟨e, he, hinj, hsub, hcirc, hM⟩ := h
  choose z hzs hz using fun t => hsub (mem_range_self t)
  by_cases hv : ∀ x : closedBall (0 : ℂ) 1, (x : ℂ) = 1 ∨ (x : ℂ) = -1 → e x ∈ M
  · exact isContractible_of_vertices hγ h0 h1 hint he (fun x y h => (hinj x y h).imp_right And.left)
      hcirc (fun t => mem_sphere_zero_iff_norm.1 (hzs t)) hz fun x => ⟨fun h => (hM x h).1, hv x⟩
  · push Not at hv
    obtain ⟨w, hw, hwM⟩ := hv
    -- only one vertex is marked, so the disc is embedded
    have heq {x y} (hx : e x ∈ M) (hy : e y ∈ M) : x = y := by
      have hxw : (x : ℂ) ≠ w := fun h => hwM (Subtype.ext h ▸ hx)
      have hyw : (y : ℂ) ≠ w := fun h => hwM (Subtype.ext h ▸ hy)
      have := (hM x hx).1
      have := (hM y hy).1
      exact Subtype.ext (by grind)
    exact isContractible_of_injective hγ h0 h1 hint he (fun x y h => (hinj x y h).elim id fun h' =>
      heq h'.1 (h ▸ h'.1)) hz (v := z 0) fun x hx => heq hx (by rwa [hz])

end Disc

section Cover

variable [T2Space S] {G C E ι : Type*} [Group G] [CircularOrder C] [MulAction G C]
  [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → {x : S // x ∉ (↑M : Set S)}} {cusp : C → Filter E}
  (T : FareySet.IdealTriangulation G p cusp ι) {γ : I → S}

include T

/-- A lift of a curve on the boundary runs from a cusp to the same cusp or to the other end of a
boundary edge. -/
theorem eq_or_exists_boundaryEdge {n : ℕ}
    {T₀ : Surface.IdealTriangulation {x : S // x ∉ (↑M : Set S)} (Fin n) ι}
    {π : C × C × C → Fin n × Fin 3}
    (hπ : FareySet.IdealTriangulation.IsCornerMap G T.label T₀.side π)
    (hL : FareySet.HasFaceLifts p cusp T.label T₀ π)
    (hb : ∀ t, t ≠ 0 → t ≠ 1 → γ t ∈ (𝓡∂ 2).boundary S) {u : Ioo (0 : ℝ) 1 → E} {a b : C}
    (h : FareySet.IsLiftedArc p cusp γ u a b) :
    a = b ∨ ∃ i, T.label s(a, b) = some i ∧ ¬ T.IsInnerEdge i := by
  have := T.isFareyAction
  have : Finite ι := T.finite_index
  have : ConnectedSpace (Ioo (0 : ℝ) 1) :=
    isConnected_iff_connectedSpace.1 (isConnected_Ioo zero_lt_one)
  have hpc : Continuous fun t => p (u t) := T.isQuotientCoveringMap.continuous.comp h.continuous
  -- the curve runs in one boundary edge
  have hedge (t) : ∃ i, T₀.IsBoundaryEdge i ∧ p (u t) ∈ T₀.edgeSet i := by
    have ht := hb _ (FareySet.toUnitInterval_ne_zero t) (FareySet.toUnitInterval_ne_one t)
    rw [← h.proj_eq] at ht
    exact (Surface.IdealTriangulation.coe_mem_boundary_iff
      (U := ⟨(↑M : Set S)ᶜ, M.finite_toSet.isClosed.isOpen_compl⟩) T₀ (p (u t))).1 ht
  obtain ⟨i, hi, ht₀⟩ := hedge ⟨1 / 2, by norm_num, by norm_num⟩
  have hmem (t) : p (u t) ∈ T₀.edgeSet i :=
    (isPreconnected_range hpc).subset_of_subset_iUnion_of_pairwise_disjoint T₀.isClosed_edgeSet
      (fun _ _ => T₀.edgeSet_disjoint) (range_subset_iff.2 fun t => mem_iUnion.2
        ((hedge t).imp fun _ => And.right)) ⟨_, mem_range_self _, ht₀⟩ (mem_range_self t)
  obtain ⟨f, k, rfl⟩ := T₀.side_surjective i
  obtain ⟨v, x, y, hcor, hπc⟩ := hπ.surj (f, k)
  have hvx : T.label s(v, x) = some (T₀.side f k) := by rw [hπ.label_eq v x y hcor, hπc]
  obtain ⟨w, hw, hpw, hw0, hw1⟩ := T.exists_lift_edgeArc hL hcor
  rw [hπc] at hpw
  obtain ⟨θ, hθ, hθu⟩ := FareySet.exists_reparam T₀ f k hpc hmem
  obtain ⟨g, hg⟩ := T.exists_smul_eq_lift (hw.comp hθ) h.continuous fun t => by
    rw [Function.comp_apply, hpw, hθu]
  -- at its ends the lift runs into the ends of the lifted edge
  have hend {l : Filter (Ioo (0 : ℝ) 1)} [l.NeBot] {c : C} (hc : Tendsto u l (cusp c)) :
      c = g • v ∨ c = g • x := by
    have hθl : Tendsto θ l (cocompact (Ioo (0 : ℝ) 1)) := by
      refine hasBasis_cocompact.tendsto_right_iff.2 fun A hA => ?_
      filter_upwards [((T.tendsto_cusp c).comp hc).eventually
        (hA.image (FareySet.isClosedEmbedding_edgeArc T₀ f k).continuous).compl_mem_cocompact]
        with t ht hA'
      exact ht ⟨θ t, hA', hθu t⟩
    have h := (((T.tendsto_smul_cusp g hw0).sup_sup (T.tendsto_smul_cusp g hw1)).mono_left
      FareySet.cocompact_Ioo_le).comp hθl
    rw [show (fun t => g • w t) ∘ θ = u from funext hg] at h
    by_contra hne
    push Not at hne
    exact hc.not_tendsto (disjoint_sup_right.2
      ⟨T.disjoint_cusp _ _ hne.1, T.disjoint_cusp _ _ hne.2⟩) h
  have := FareySet.neBot_comap_zero
  have := FareySet.neBot_comap_one
  refine or_iff_not_imp_left.2 fun hab => ⟨_, ?_, (isBoundaryEdge_iff_not_isInnerEdge T hπ _).1 hi⟩
  rw [← hvx, ← T.label_smul_mk g v x]
  rcases hend h.tendsto_zero with rfl | rfl <;> rcases hend h.tendsto_one with rfl | rfl
  exacts [absurd rfl hab, rfl, by rw [Sym2.eq_swap], absurd rfl hab]

omit [ChartedSpace (EuclideanHalfSpace 2) S] in
/-- Let a map `L` to the universal cover lie over a map `F` of the square that is constant, a marked
point, where `φ` is zero.  If the places where `φ` is small are connected, then `L` runs into only
one cusp there. -/
theorem cusp_eq_of_tendsto {A : Type*} [TopologicalSpace A] {L : A → E} (hL : Continuous L)
    {F : I × I → S} (hF : Continuous F) {r : A → I × I} (hpL : ∀ q, (p (L q)).1 = F (r q))
    {φ : I × I → ℝ} (hφ : Continuous φ) (hφ0 : ∀ q, 0 ≤ φ q) {m : S} (hm : m ∈ M)
    (hFm : ∀ q, φ q = 0 → F q = m) (hconn : ∀ ε > 0, IsPreconnected {q | φ (r q) < ε})
    {l l' : Filter (Ioo (0 : ℝ) 1)} [l.NeBot] [l'.NeBot] {j j' : Ioo (0 : ℝ) 1 → A}
    (hj : Tendsto (fun t => φ (r (j t))) l (𝓝 0)) (hj' : Tendsto (fun t => φ (r (j' t))) l' (𝓝 0))
    {a b : C} (ha : Tendsto (fun t => L (j t)) l (cusp a))
    (hb : Tendsto (fun t => L (j' t)) l' (cusp b)) : a = b := by
  set 𝓕 : Filter A := comap (fun q => φ (r q)) (𝓝 0)
  have hj : Tendsto j l 𝓕 := tendsto_comap_iff.2 hj
  have hj' : Tendsto j' l' 𝓕 := tendsto_comap_iff.2 hj'
  have : 𝓕.NeBot := hj.neBot
  have hbasis : ∀ s ∈ 𝓕, ∃ t ∈ 𝓕, t ⊆ s ∧ IsPreconnected t := fun s hs => by
    obtain ⟨U, hU, hUs⟩ := mem_comap.1 hs
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU
    exact ⟨{q | φ (r q) < ε}, mem_comap.2 ⟨_, Iio_mem_nhds hε, fun q hq => hq⟩, fun q hq =>
      hUs (hball (by simpa [abs_of_nonneg (hφ0 _)] using hq)), hconn ε hε⟩
  have hlim : Tendsto (fun q => (p (L q)).1) 𝓕 (𝓝 m) := by
    refine (nhds_basis_opens m).tendsto_right_iff.2 fun U ⟨hmU, hU⟩ => ?_
    have hK : IsCompact (φ '' (F ⁻¹' U)ᶜ) := (hU.preimage hF).isClosed_compl.isCompact.image hφ
    refine mem_comap.2 ⟨_, hK.isClosed.isOpen_compl.mem_nhds ?_, fun q hq => ?_⟩
    · rintro ⟨q, hq, h⟩
      exact hq (by rwa [mem_preimage, hFm q h])
    · by_contra h
      exact hq ⟨r q, fun h' => h (by rwa [mem_ofPred_eq, hpL]), rfl⟩
  obtain ⟨c, hc, -⟩ := T.existsUnique_tendsto_cusp hbasis hL
    (FareySet.tendsto_cocompact_of_tendsto hm hlim)
  exact (T.eq_of_tendsto_cusp ha (hc.comp hj)).trans (T.eq_of_tendsto_cusp (hc.comp hj') hb)

/-- The part of the square over the set `J` of times, without the ends of the curves. -/
def part (J : Set ℝ) : Set (ℝ × ℝ) := J ×ˢ Ioo 0 1

/-- The inclusion of a part in the square. -/
def incl {J : Set ℝ} (hJ : J ⊆ Icc 0 1) (q : part J) : I × I :=
  (⟨q.1.1, hJ q.2.1⟩, ⟨q.1.2, Ioo_subset_Icc_self q.2.2⟩)

omit [ChartedSpace (EuclideanHalfSpace 2) S] [T2Space S] in
/-- A deformation lifts to the universal cover. -/
theorem exists_lift_deformation {H : I × I → S} (hH : Continuous H) {J : Set ℝ} (hJ : Convex ℝ J)
    (hJI : J ⊆ Icc 0 1) (hJ0 : J.Nonempty)
    (hM : ∀ s t : I, s.1 ∈ J → t ≠ 0 → t ≠ 1 → H (s, t) ∉ M) :
    ∃ L : part J → E, Continuous L ∧ ∀ q, (p (L q)).1 = H (incl hJI q) := by
  have hD : Convex ℝ (part J) := hJ.prod (convex_Ioo 0 1)
  have : ContractibleSpace (part J) := hD.contractibleSpace
    (hJ0.prod ⟨1 / 2, by norm_num, by norm_num⟩)
  have : LocallyPathConnectedSpace (part J) := hD.locallyPathConnectedSpace
  obtain ⟨L, hL, hpL⟩ := T.exists_lift (f := fun q : part J => ⟨H (incl hJI q), hM _ _ q.2.1
    (fun h => q.2.2.1.ne' (congrArg Subtype.val h)) fun h => q.2.2.2.ne (congrArg Subtype.val h)⟩)
    (Continuous.subtype_mk (hH.comp (by unfold incl; fun_prop)) _)
  exact ⟨L, hL, fun q => congrArg Subtype.val (hpL q)⟩

omit T [T2Space S] in
/-- The places where a convex function is small are connected. -/
theorem isPreconnected_lt {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} (hf : ConvexOn ℝ D f) (ε : ℝ) :
    IsPreconnected {q : D | f q.1 < ε} := by
  rw [← IsInducing.subtypeVal.isPreconnected_image]
  convert (hf.convex_lt ε).isPreconnected using 1
  ext x
  simp [and_comm]

/-- A lift of a contractible curve runs from a cusp to the same cusp or to the other end of a
boundary edge. -/
theorem exists_isLiftedArc_of_isContractible {n : ℕ}
    {T₀ : Surface.IdealTriangulation {x : S // x ∉ (↑M : Set S)} (Fin n) ι}
    {π : C × C × C → Fin n × Fin 3}
    (hπ : FareySet.IdealTriangulation.IsCornerMap G T.label T₀.side π)
    (hL : FareySet.HasFaceLifts p cusp T.label T₀ π) (hγ : Continuous γ) (h0 : γ 0 ∈ M)
    (h1 : γ 1 ∈ M) (h : IsContractible M γ) : ∃ u a b, FareySet.IsLiftedArc p cusp γ u a b ∧
      (a = b ∨ ∃ i, T.label s(a, b) = some i ∧ ¬ T.IsInnerEdge i) := by
  obtain ⟨H, hH, hH0, hHe, hHM, hH1⟩ := h
  have := FareySet.neBot_comap_zero
  have := FareySet.neBot_comap_one
  have hsnd {J} (hJ : Convex ℝ J) : ConvexOn ℝ (part J) fun q => q.2 :=
    (LinearMap.snd ℝ ℝ ℝ).convexOn (hJ.prod (convex_Ioo 0 1))
  have hsub {J} (hJ : Convex ℝ J) : ConvexOn ℝ (part J) fun q => 1 - q.2 :=
    (convexOn_const 1 (hJ.prod (convex_Ioo 0 1))).sub
      ((LinearMap.snd ℝ ℝ ℝ).concaveOn (hJ.prod (convex_Ioo 0 1)))
  have ht0 : Tendsto (fun t : Ioo (0 : ℝ) 1 => t.1) (comap Subtype.val (𝓝 0)) (𝓝 0) :=
    tendsto_comap
  have ht1 : Tendsto (fun t : Ioo (0 : ℝ) 1 => 1 - t.1) (comap Subtype.val (𝓝 1)) (𝓝 0) := by
    simpa using (tendsto_comap (f := fun t : Ioo (0 : ℝ) 1 => t.1) (x := 𝓝 1)).const_sub (1 : ℝ)
  rcases hH1 with hH1 | hH1
  · -- the last curve is one point, hence the cusps of a lift can be joined near it
    have hcon : (range fun t => H (1, t)).Subsingleton := not_nontrivial_iff.1 fun hn =>
      (isPreconnected_range (by fun_prop)).infinite_of_nontrivial hn
        (M.finite_toSet.subset (range_subset_iff.2 hH1))
    have h10 (t) : H (1, t) = γ 0 := (hcon ⟨t, rfl⟩ ⟨0, rfl⟩).trans (hHe 1).1
    obtain ⟨L, hL', hpL⟩ := exists_lift_deformation T hH (convex_Ico 0 1) Ico_subset_Icc_self
      ⟨0, by norm_num⟩ fun s t hs => hHM s t fun h => hs.2.ne (congrArg Subtype.val h)
    let j (t : Ioo (0 : ℝ) 1) : part (Ico 0 1) := ⟨(0, t.1), ⟨le_rfl, one_pos⟩, t.2⟩
    obtain ⟨a, b, hu⟩ := T.exists_isLiftedArc_of_continuous hγ h0 h1 (u := fun t => L (j t))
      (hL'.comp (Continuous.subtype_mk (by fun_prop) _)) fun t => (hpL _).trans (hH0 _)
    have hφ : Continuous fun t : ℝ => min t (min (1 - t) (1 - 0)) := by fun_prop
    refine ⟨_, a, b, hu, Or.inl (cusp_eq_of_tendsto T hL' hH hpL (j := j) (j' := j)
      (l := comap Subtype.val (𝓝 0)) (l' := comap Subtype.val (𝓝 1))
      (φ := fun q => min q.2.1 (min (1 - q.2.1) (1 - q.1.1))) (by fun_prop)
      (fun q => le_min q.2.2.1 (le_min (sub_nonneg.2 q.2.2.2) (sub_nonneg.2 q.1.2.2))) h0
      (fun q hq => ?_) (fun ε hε => ?_) ((hφ.tendsto' 0 0 (by simp)).comp tendsto_comap)
      ((hφ.tendsto' 1 0 (by simp)).comp tendsto_comap) hu.tendsto_zero hu.tendsto_one)⟩
    · obtain ⟨s, t⟩ := q
      rcases min_choice t.1 (min (1 - t.1) (1 - s.1)) with h | h
      · obtain rfl : t = 0 := Subtype.ext (h.symm.trans hq)
        exact (hHe s).1
      rcases min_choice (1 - t.1) (1 - s.1) with h' | h'
      · obtain rfl : t = 1 := Subtype.ext (sub_eq_zero.1 (h'.symm.trans (h.symm.trans hq))).symm
        exact (hHe s).2.trans ((hHe 1).2.symm.trans (h10 1))
      · obtain rfl : s = 1 := Subtype.ext (sub_eq_zero.1 (h'.symm.trans (h.symm.trans hq))).symm
        exact h10 t
    · have hfst : ConvexOn ℝ (part (Ico 0 1)) fun q => 1 - q.1 :=
        (convexOn_const 1 ((convex_Ico 0 1).prod (convex_Ioo 0 1))).sub
          ((LinearMap.fst ℝ ℝ ℝ).concaveOn ((convex_Ico 0 1).prod (convex_Ioo 0 1)))
      let δ := min ε 1 / 2
      have hδ : 0 < δ := by positivity
      have hδε : δ < ε := by have := min_le_left ε 1; simp only [δ]; linarith
      have hδ1 : δ < 1 := by have := min_le_right ε 1; simp only [δ]; linarith
      have hp {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : ((1 - δ, t) : ℝ × ℝ) ∈ part (Ico 0 1) :=
        ⟨⟨by simpa using hδ1.le, by simpa using hδ⟩, ht⟩
      have hδ' : 1 - (1 - δ) < ε := by linarith
      simp only [min_lt_iff]
      exact .union (⟨(1 - δ, δ), hp ⟨hδ, hδ1⟩⟩ : part (Ico 0 1)) hδε (Or.inr hδ')
        (isPreconnected_lt (hsnd (convex_Ico 0 1)) ε) (.union
          (⟨(1 - δ, 1 - δ), hp ⟨by linarith, by linarith⟩⟩ : part (Ico 0 1)) hδ' hδ'
          (isPreconnected_lt (hsub (convex_Ico 0 1)) ε) (isPreconnected_lt hfst ε))
  · -- the lifts of the first and the last curve run between the same cusps
    obtain ⟨L, hL', hpL⟩ := exists_lift_deformation T hH (convex_Icc 0 1) subset_rfl
      ⟨0, by norm_num⟩ fun s t _ h0 h1 => by
        by_cases hs : s = 1
        exacts [hs ▸ (hH1 t h0 h1).1, hHM s t hs h0 h1]
    let j (s : I) (t : Ioo (0 : ℝ) 1) : part (Icc 0 1) := ⟨(s.1, t.1), s.2, t.2⟩
    have hj (s) : Continuous fun t => L (j s t) :=
      hL'.comp (Continuous.subtype_mk (by fun_prop) _)
    obtain ⟨a, b, hu⟩ := T.exists_isLiftedArc_of_continuous hγ h0 h1 (hj 0)
      fun t => (hpL _).trans (hH0 _)
    obtain ⟨a', b', hu'⟩ := T.exists_isLiftedArc_of_continuous (γ := fun t => H (1, t))
      (by fun_prop) ((hHe 1).1 ▸ h0) ((hHe 1).2 ▸ h1) (hj 1) fun t => hpL _
    obtain rfl := cusp_eq_of_tendsto T hL' hH hpL (j := j 0) (j' := j 1) (φ := fun q => q.2.1)
      (by fun_prop) (fun q => q.2.2.1) h0
      (fun q hq => (congrArg (fun t => H (q.1, t)) (Subtype.ext hq)).trans (hHe q.1).1)
      (fun ε _ => isPreconnected_lt (hsnd (convex_Icc 0 1)) ε) ht0 ht0 hu.tendsto_zero
      hu'.tendsto_zero
    obtain rfl := cusp_eq_of_tendsto T hL' hH hpL (j := j 0) (j' := j 1)
      (φ := fun q => 1 - q.2.1) (by fun_prop) (fun q => sub_nonneg.2 q.2.2.2) h1
      (fun q hq => (congrArg (fun t => H (q.1, t)) (Subtype.ext (sub_eq_zero.1 hq).symm)).trans
        (hHe q.1).2)
      (fun ε _ => isPreconnected_lt (hsub (convex_Icc 0 1)) ε) ht1 ht1 hu.tendsto_one
      hu'.tendsto_one
    exact ⟨_, a, b, hu, eq_or_exists_boundaryEdge T hπ hL (fun t h0 h1 => (hH1 t h0 h1).2) hu'⟩

end Cover

/-- **Definition 2.2, in other words**: a simple curve between marked points, off the marked points
and the boundary in between, is an arc if and only if it is not contractible into the marked points
or onto the boundary. -/
theorem isSimpleArcCurve_iff [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
    [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)] {o : Manifold.Orientation (𝓡∂ 2) S}
    (hS : IsBordered o M) {γ : I → S} (hγ : Continuous γ) (h0 : γ 0 ∈ M) (h1 : γ 1 ∈ M)
    (hinj : ∀ s t, γ s = γ t → s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0))
    (hint : ∀ t, t ≠ 0 → t ≠ 1 → γ t ∉ M ∧ γ t ∉ (𝓡∂ 2).boundary S) :
    IsSimpleArcCurve (𝓡∂ 2) M (range γ) ↔ ¬ IsContractible M γ := by
  refine ⟨fun h hγM => h.2 ?_, fun h => ⟨⟨γ, hγ, rfl, h0, h1, hinj, hint⟩, fun h' =>
    h (isContractible_of_cutsOut hγ h0 h1 (fun t ht0 ht1 => (hint t ht0 ht1).1) h')⟩⟩
  obtain ⟨G, C, _, _, _, E, _, _, _, p, cusp, ι, T, n, T₀, π, hπ, hL, -⟩ := hS.exists_isPositiveLift
  obtain ⟨u, a, b, hu, hab⟩ := exists_isLiftedArc_of_isContractible T hπ hL hγ h0 h1 hγM
  exact cutsOutUnpuncturedPolygon_of_hasCuspPair T hπ hL
    ⟨γ, hγ, rfl, h0, h1, hinj, hint, u, a, b, hu, rfl⟩ (hab.imp Sym2.mk_isDiag_iff.2 id)

end Checks.ContractibleCurve
