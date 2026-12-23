/-
The crossings of a disc of a small free pair with the points outside the inner radii.
-/
import Canon.Lemmas.FloerAnalysis.CPT.DiagramStrips
import Canon.Lemmas.FloerAnalysis.LINK.FreeClasses
import Canon.Lemmas.FloerAnalysis.LINK.FreeNeckModel
import Canon.Lemmas.FloerAnalysis.LINK.FreeRegions
import Canon.Lemmas.FloerAnalysis.LINK.FreeValidity
import Canon.Lemmas.FloerAnalysis.LINK.FreeZone
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.FreeOuter
import Canon.Lemmas.FloerAnalysis.MINUS.Bubble.DivisorCount
import Canon.Lemmas.FloerAnalysis.MINUS.Bubble.OpenCount
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.NeckGeometry

/-!
# The points outside of a disc of a small free pair

At a tuple with a point `q` outside the radii of the zone, which no tuple of the zone contains and
all of whose old tuples have the complex structure, the path of a small free pair is the complex
structure.  So a disc crosses the divisor of `q` at most as often as its multiplicity there, which
is that of the old class, and along a connected set of such points either all or none is met
inside a compact set of times on whose frontier none is.

## Main results

* `FloerAnalysis.Link.IsFreeNeckModel.eq_I_outer`: the complex structure.
* `FloerAnalysis.Link.IsFreeNeckModel.finite_and_ncard_outer_le`: the crossings.
* `FloerAnalysis.Link.IsFreeNeckModel.notMem_of_frontier`: the connected sets.
-/

open Set Metric Topology Filter SymmetricProductSpace HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Link

/-- The points all of whose tuples lie in an open set form an open set. -/
theorem isOpen_setOf_forall_tuple_mem {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {d : ℕ} {V : Set (SymmetricProductSpace X d)} (hV : IsOpen V) :
    IsOpen {q : X | ∀ p : Fin d → X, (∃ l, p l = q) → SymmetricProductSpace.mk p ∈ V} := by
  have heq : {q : X | ∀ p : Fin d → X, (∃ l, p l = q) → SymmetricProductSpace.mk p ∈ V} =
      (⋃ l, (fun p : Fin d → X => p l) '' (SymmetricProductSpace.mk ⁻¹' Vᶜ))ᶜ := by
    ext q
    simp only [mem_ofPred_eq, mem_compl_iff, mem_iUnion, mem_image, mem_preimage, not_exists,
      not_and]
    exact ⟨fun h l p hp hpq => hp (h p ⟨l, hpq⟩),
      fun h p ⟨l, hl⟩ => by_contra fun hn => h l p hn hl⟩
  rw [heq]
  exact (isClosed_iUnion_of_finite fun l => ((hV.isClosed_compl.preimage
    SymmetricProductSpace.mk.continuous).isCompact.image
      (continuous_apply l)).isClosed).isOpen_compl

variable {k : ℕ} {P : LinkPointed k} {A : AnalyticData P.D} {J : P.Path} {j₀ : Fin k}
  {S : FreeSetup P A J j₀} {τ η t : ℝ}
  {O O' : Set (SymmetricProductSpace P.D.Surface P.D.d)} {h : IsFreeScale τ (t ^ 40)}
  {χ : P.D.Surface → ℝ} {β : ℝ → ℝ}
  {A' : AnalyticData (freePairData S.target S.disjoint h).addPair}
  {J' : EndomorphismPath 𝓘(ℝ, Fin (P.D.d + 1) → ℂ)
    (SymmetricProductSpace P.D.Surface (P.D.d + 1))}

/-- A point of the coordinate off the centre is in no tuple of the zone, which has one point
inside radius three. -/
theorem FreeSetup.notMem_of_countP_eq_one (S : FreeSetup P A J j₀) [DecidablePred
    (· ∈ coordDisc S.coord 3)]
    (hO' : ∀ x ∈ O', (points x).countP (· ∈ coordDisc S.coord 3) = 1) {q : P.D.Surface}
    (hq : q ∈ coordDisc S.coord 3) (hq0 : q ≠ S.coord.point 0)
    {x : SymmetricProductSpace P.D.Surface P.D.d} (hx : x ∈ O') (hc : S.coord.point 0 ∈ points x) :
    q ∉ points x := fun hqx => by
  obtain ⟨m, hm⟩ := Multiset.exists_cons_of_mem hc
  have h := hO' x hx
  have hqm : q ∈ m := (Multiset.mem_cons.1 (hm ▸ hqx)).resolve_left hq0
  rw [hm, Multiset.countP_cons_of_pos _ ⟨S.coord.point_mem 0, by simp [S.coord.coord_point 0]⟩,
    Nat.add_eq_right] at h
  exact (Multiset.countP_eq_zero.1 h q hqm) hq

open Classical in
/-- **The complex structure at outer points.**  At a tuple with a point `q` of the set `U` the
path is the complex structure. -/
theorem IsFreeNeckModel.eq_I_outer (hM : IsFreeNeckModel S τ η O O' t h χ β A' J')
    {U : Set P.D.Surface}
    (hU7 : ∀ q ∈ U, q ∈ (S.coord.coord 0).source → t ^ 7 < ‖S.coord.coord 0 q‖)
    (hUz : ∀ q ∈ U, ∀ x ∈ O', S.coord.point 0 ∈ points x → q ∉ points x)
    (hUV : ∀ q ∈ U, ∀ p : Fin P.D.d → P.D.Surface, (∃ l, p l = q) →
      SymmetricProductSpace.mk p ∈ A.nearDiagonal)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {y : SymmetricProductSpace P.D.Surface (P.D.d + 1)}
    (hy : ∃ q ∈ points y, q ∈ U) (v : Fin (P.D.d + 1) → ℂ) : J' s y v = Complex.I • v := by
  have : Nonempty P.D.Surface := ⟨S.coord.point 0⟩
  obtain ⟨q, hq, hqU⟩ := hy
  by_cases hband : ∃ a ∈ points y, a ∈ coordBand S.coord (t ^ 7) 2
  · exact hM.eq_I_band s hs y hband v
  have ht := hM.pos
  have ht1 : t < 1 := hM.lt_half.trans (by norm_num)
  have h67 : t ^ 7 < t ^ 6 := pow_lt_pow_right_of_lt_one₀ ht ht1 (by norm_num)
  have h64 : t ^ 6 < (2 : ℝ) := (pow_le_one₀ ht.le ht1.le).trans_lt (by norm_num)
  by_cases hcnt : (points y).countP (· ∈ coordDisc S.coord (t ^ 6)) = 1
  · -- the tuple is split, the outer tuple has the point
    obtain ⟨hf, hf'⟩ := contMDiffOn_coordOuter S.coord (t ^ 6)
    set Φ := Stab.splitChart (d := P.D.d) (coordOuter S.coord (t ^ 6))
      (isOpen_coordDisc S.coord (t ^ 6)) (disjoint_coordOuter_coordDisc S.coord _) with hΦ
    have hout : ∀ a ∈ points y, a ∉ coordDisc S.coord (t ^ 6) →
        a ∈ (coordOuter S.coord (t ^ 6)).target := fun a ha had => by
      refine mem_coordOuter S.target (h64.trans (by norm_num)) fun has => ?_
      have hge : t ^ 6 ≤ ‖S.coord.coord 0 a‖ :=
        le_of_not_gt fun hlt => had ⟨has, mem_ball_zero_iff.2 hlt⟩
      refine lt_of_lt_of_le h64 (le_of_not_gt fun h2 => hband ⟨a, ha, has, ?_, h2⟩)
      linarith
    have hqd : q ∉ coordDisc S.coord (t ^ 6) := fun hd => hband
      ⟨q, hq, hd.1, hU7 q hqU hd.1, (mem_ball_zero_iff.1 hd.2).trans h64⟩
    have hyt : y ∈ Φ.target := (Stab.mem_splitChart_target_iff _ _ _).2
      ⟨fun a ha => (Classical.em (a ∈ coordDisc S.coord (t ^ 6))).elim Or.inr
          fun h => Or.inl (hout a ha h),
        by convert hcnt⟩
    rw [hM.eq_split s hs y hyt v]
    refine Stab.splitPath_apply_of_eq _ _ _ hf hf' (fun _ => ?_) v
    have hpts : points y = (Φ.symm y).2 ::ₘ (points (Φ.symm y).1).map
        (coordOuter S.coord (t ^ 6)) := by
      conv_lhs => rw [← Φ.right_inv hyt, hΦ, Stab.coe_splitChart, Stab.points_gluePoint]
    obtain ⟨-, hin⟩ := (Stab.mem_splitChart_source _ _ _).1 (Φ.map_target hyt)
    rw [hpts, Multiset.mem_cons] at hq
    obtain ⟨a, ha, hae⟩ := Multiset.mem_map.1 (hq.resolve_left fun he => hqd (he ▸ hin))
    obtain ⟨p, hp⟩ := mk_surjective (Φ.symm y).1
    have hqp : ∃ l, p l = q := by
      rw [← hp] at ha
      obtain ⟨l, rfl⟩ := mem_points_mk.1 ha
      exact ⟨l, hae⟩
    have hV := hUV q hqU p hqp
    rw [hp] at hV
    have hi : Scaling.modelMap (J s (Φ.symm y).1) = Scaling.mulI (Fin P.D.d → ℂ) :=
      ContinuousLinearMap.ext (S.good.1.2.1 s hs _ hV)
    exact (congrArg (Scaling.scaleToI _) hi).trans (Scaling.scaleToI_mulI _)
  · obtain ⟨p, rfl⟩ := mk_surjective y
    refine hM.eq_I_many s hs p hcnt (fun i j hz => ?_) v
    obtain ⟨hij, hi, hj, hni, hnj, hx⟩ := hz
    obtain ⟨m, rfl⟩ := mem_points_mk.1 hq
    have h10 : 2 * t ^ 10 < t ^ 7 := pow_ordering ht hM.lt_half (by norm_num)
    have h28 : t ^ 28 < t ^ 7 := pow_lt_pow_right_of_lt_one₀ ht ht1 (by norm_num)
    have hmi : m ≠ i := by
      rintro rfl
      linarith [hU7 _ hqU hi, hni.2]
    have hmj : m ≠ j := by
      rintro rfl
      linarith [hU7 _ hqU hj, hnj.2]
    obtain ⟨n, rfl⟩ := Fin.exists_succAbove_eq hmj
    obtain ⟨n', rfl⟩ := Fin.exists_succAbove_eq hij
    exact hUz _ hqU _ hx (mem_points_mk.2 ⟨n', if_pos rfl⟩)
      (mem_points_mk.2 ⟨n, if_neg hmi⟩)

/-- A point off the old circles and farther out than the two new ones is off all of them, and
the value there is the old one. -/
theorem IsFreeScale.freeDomain_of_outside {l : ℝ} (hl : IsFreeScale τ l) (hτ : 0 < τ)
    (f : P.D.Surface → ℤ) (v : Fin 3 → ℤ) {q : P.D.Surface}
    (hq : q ∈ offCurves (range ∘ P.D.lower) (range ∘ P.D.upper))
    (hq' : q ∈ (S.coord.coord 0).source → 3 * l < ‖S.coord.coord 0 q‖ * τ) :
    q ∈ offCurves (range ∘ (freePairData S.target S.disjoint hl).addPair.lower)
        (range ∘ (freePairData S.target S.disjoint hl).addPair.upper) ∧
      freeDomain S.coord τ l f v q = f q := by
  have hreg : ∀ i, q ∉ freeRegion S.coord τ l i := fun i hi => by
    obtain ⟨e', he', rfl⟩ := hi
    have hs := freePoint_mem_source S.target hl (freePiece_subset_scaled hl hτ i he')
    have h3 := mem_closedBall_zero_iff.1 (freePiece_subset_closedBall hl hτ i he')
    have := hq' hs
    rw [(coord_freePoint ((mem_ball_iff_mem_target S.target hl.pos).1
      (freePiece_subset_scaled hl hτ i he'))).2, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hl.pos.le] at this
    rw [le_div_iff₀ hτ] at h3
    nlinarith [hl.pos]
  refine ⟨?_, freeDomain_of_notMem hreg⟩
  by_cases hs : q ∈ (S.coord.coord 0).source
  · obtain ⟨e', he', rfl⟩ := exists_freePoint_eq S.target hl hs
    refine (freePoint_notMem_iff S.target S.disjoint hl hτ he').2 ⟨fun h0 => ?_, fun h0 => ?_⟩
    all_goals
      have h3 := hq' hs
      rw [(coord_freePoint ((mem_ball_iff_mem_target S.target hl.pos).1 he')).2, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg hl.pos.le] at h3
      have := (norm_lt_radius hτ (scale_bounds hl hτ).1 (e := e') (by
        first
          | exact Or.inl h0.le
          | exact Or.inr h0.le)).le
      rw [le_div_iff₀ hτ] at this
      nlinarith [hl.pos]
  · exact mem_offCurves_of_notMem_source S.target S.disjoint hl hq hs

variable {x' y' : (freePairData S.target S.disjoint h).addPair.Generator}
  {φ' : WhitneyClass (torus (range ∘ (freePairData S.target S.disjoint h).addPair.lower))
    (torus (range ∘ (freePairData S.target S.disjoint h).addPair.upper)) x'.1 y'.1}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace P.D.Surface (P.D.d + 1))}

/-- **The crossings.**  A disc crosses the divisor of a point of `U` off the curves at most as
often as its multiplicity there. -/
theorem IsFreeNeckModel.finite_and_ncard_outer_le (hM : IsFreeNeckModel S τ η O O' t h χ β A' J')
    {U : Set P.D.Surface} (hU : IsOpen U)
    (hU7 : ∀ q ∈ U, q ∈ (S.coord.coord 0).source → t ^ 7 < ‖S.coord.coord 0 q‖)
    (hUz : ∀ q ∈ U, ∀ x ∈ O', S.coord.point 0 ∈ points x → q ∉ points x)
    (hUV : ∀ q ∈ U, ∀ p : Fin P.D.d → P.D.Surface, (∃ l, p l = q) →
      SymmetricProductSpace.mk p ∈ A.nearDiagonal)
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin (P.D.d + 1) → ℂ) J'
      (torus (range ∘ (freePairData S.target S.disjoint h).addPair.lower))
      (torus (range ∘ (freePairData S.target S.disjoint h).addPair.upper)) x'.1 y'.1 φ')
    {q : P.D.Surface} (hq : q ∈ U)
    (hqo : q ∈ offCurves (range ∘ (freePairData S.target S.disjoint h).addPair.lower)
      (range ∘ (freePairData S.target S.disjoint h).addPair.upper)) {n : ℤ}
    (hn : IsClassMultiplicity (range ∘ (freePairData S.target S.disjoint h).addPair.lower)
      (range ∘ (freePairData S.target S.disjoint h).addPair.upper) q φ' n) :
    {z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) | q ∈ points (stripForm u z)}.Finite ∧
      ({z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) | q ∈ points (stripForm u z)}.ncard : ℤ) ≤ n := by
  have hoff := notMem_of_mem_offCurves hqo
  obtain ⟨-, hW, hcls, -⟩ := id hu
  exact Bubble.finite_and_ncard_preimage_le (V := {y | ∃ a ∈ points y, a ∈ U})
    (Bubble.isOpen_setOf_exists_mem hU) hoff.1 hoff.2
    (fun p ⟨j, hj⟩ => ⟨_, mem_points_mk.2 ⟨j, hj⟩, hq⟩) hn hW hcls
    (Bubble.IsHolomorphicIn.of_mem_moduliSpace
      (fun s hs y hy v => hM.eq_I_outer hU7 hUz hUV hs hy v) hu)

/-- **A connected set is missed.**  If the disc meets the divisor of no point of a connected
subset of `U` off the curves on the frontier of a compact set of times, and of one of them
nowhere on it, then of none. -/
theorem IsFreeNeckModel.notMem_of_frontier (hM : IsFreeNeckModel S τ η O O' t h χ β A' J')
    {U : Set P.D.Surface} (hU : IsOpen U)
    (hU7 : ∀ q ∈ U, q ∈ (S.coord.coord 0).source → t ^ 7 < ‖S.coord.coord 0 q‖)
    (hUz : ∀ q ∈ U, ∀ x ∈ O', S.coord.point 0 ∈ points x → q ∉ points x)
    (hUV : ∀ q ∈ U, ∀ p : Fin P.D.d → P.D.Surface, (∃ l, p l = q) →
      SymmetricProductSpace.mk p ∈ A.nearDiagonal)
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin (P.D.d + 1) → ℂ) J'
      (torus (range ∘ (freePairData S.target S.disjoint h).addPair.lower))
      (torus (range ∘ (freePairData S.target S.disjoint h).addPair.upper)) x'.1 y'.1 φ')
    {f : P.D.Surface → ℤ}
    (hf : IsDomain (range ∘ (freePairData S.target S.disjoint h).addPair.lower)
      (range ∘ (freePairData S.target S.disjoint h).addPair.upper) φ' f)
    {L : Set P.D.Surface} (hL : IsPreconnected L) (hLU : L ⊆ U)
    (hLo : L ⊆ offCurves (range ∘ (freePairData S.target S.disjoint h).addPair.lower)
      (range ∘ (freePairData S.target S.disjoint h).addPair.upper))
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hKT : K ⊆ Icc (0 : ℝ) 1 ×ˢ univ)
    (hfr : ∀ z ∈ K, z ∉ interior K → ∀ p ∈ points (stripForm u z), p ∉ L)
    {q : P.D.Surface} (hq : q ∈ L) (hqK : ∀ z ∈ interior K, q ∉ points (stripForm u z))
    {z : ℝ × ℝ} (hz : z ∈ K) {p : P.D.Surface} (hp : p ∈ points (stripForm u z)) : p ∉ L := by
  intro hpL
  have : CompactSpace P.D.Surface := P.D.isOfType.compactSpace
  have : Nonempty P.D.Surface := ⟨S.coord.point 0⟩
  have hv := hM.isStripSolution_stripForm hu
  set e := Complex.equivRealProdCLM with he
  set Q : Set ℂ := e.toHomeomorph ⁻¹' K with hQ
  have hQc : IsCompact Q := e.toHomeomorph.isCompact_preimage.2 hK
  have hint : interior Q = e.toHomeomorph ⁻¹' interior K :=
    (e.toHomeomorph.preimage_interior K).symm
  have hKO : interior K ⊆ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := fun w hw => by
    have := interior_mono hKT hw
    rwa [interior_prod_eq, interior_Icc, interior_univ] at this
  have hfin : ∀ b ∈ L, {w ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) |
      b ∈ points (stripForm u w)}.Finite := fun b hb =>
    (hM.finite_and_ncard_outer_le hU hU7 hUz hUV hu (hLU hb) (hLo hb)
      ((hf b (hLo hb) _).2 rfl)).1
  obtain ⟨w, hw, hqw⟩ := Bubble.forall_exists_mem_points
    (f := stripForm u ∘ e) (Q := Q) (P := L) (O := {y | ∃ a ∈ points y, a ∈ U}) hQc hL
    (Bubble.isOpen_setOf_exists_mem hU)
    ((StripDisc.continuousOn_stripForm u).comp e.continuous.continuousOn fun w hw => hKT hw)
    (fun b hb w hw hbw => by
      have hwi : w ∈ interior Q := by
        rw [hint]
        exact by_contra fun hn => hfr _ hw hn b hbw hb
      refine ⟨hwi, ⟨b, hbw, hLU hb⟩, ?_⟩
      have hbfin := ((hfin b hb).preimage e.injective.injOn)
      filter_upwards [nhdsWithin_le_nhds ((isOpen_interior).mem_nhds hwi),
        nhdsWithin_le_nhds ((hbfin.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds
          (show w ∉ e ⁻¹' {w ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) |
            b ∈ points (stripForm u w)} \ {w} from fun h => h.2 rfl)),
        self_mem_nhdsWithin] with x hxi hx hxw hbx
      exact hx ⟨⟨hKO (by rw [hint] at hxi; exact hxi), hbx⟩, hxw⟩)
    (fun w hw => by
      rw [hint] at hw
      have hwT := hKO hw
      obtain ⟨hmd, hCR⟩ := Bubble.mdifferentiableAt_comp_equivRealProd hv (w := w)
        ⟨mem_univ _, hwT⟩
      exact ⟨hmd, fun hwU => hCR fun ξ =>
        hM.eq_I_outer hU7 hUz hUV (Ioo_subset_Icc_self hwT.1) hwU ξ⟩)
    hpL (show e.symm z ∈ Q by simpa [hQ, e.apply_symm_apply] using hz)
    (show p ∈ points ((stripForm u ∘ e) (e.symm z)) by simpa using hp) q hq
  rw [hint] at hw
  exact hqK _ hw hqw

end FloerAnalysis.Link

end
