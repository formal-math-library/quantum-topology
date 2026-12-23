/-
Loops of stages whose curves die.
-/
import Canon.Lemmas.DiscEmbedding.Grope.StoreyLoops.Torus
import Canon.Lemmas.Covering.HoledPlanePotential

/-!
# A stage with trivial curves

The kept part of a disc is a retract of the plane less finitely many points. When a path transport
is trivial on the two curves of each torus of a stage, it is trivial on the circles round the
holes, so it has a potential on the kept part. The tubes with their tori meet it in these circles
alone, so the transport has a potential on the whole stage.

## Main results

* `DiscEmbedding.TubedDiscs.exists_retraction_kept`: the retraction.
* `DiscEmbedding.TubedDiscs.isPotentialPiece_stage`, `loopNullPiece_stage`.
-/

open Set Function Metric
open scoped Manifold ContDiff Topology unitInterval

noncomputable section

namespace DiscEmbedding

/-- The radial projection of the plane onto the closed unit disc. -/
private def toDisc (z : ℂ) : closedBall (0 : ℂ) 1 :=
  ⟨(max 1 ‖z‖)⁻¹ • z, by
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg (by positivity),
      inv_mul_le_iff₀ (by positivity), mul_one]
    exact le_max_right _ _⟩

private theorem continuous_toDisc : Continuous toDisc := by
  refine Continuous.subtype_mk (Continuous.smul (Continuous.inv₀ (continuous_const.max continuous_norm) fun z => ?_)
    continuous_id) _
  exact (lt_max_of_lt_left one_pos).ne'

private theorem toDisc_of_le {z : ℂ} (h : ‖z‖ ≤ 1) : (toDisc z : ℂ) = z := by
  simp [toDisc, max_eq_left h]

private theorem norm_toDisc {z : ℂ} (h : 1 ≤ ‖z‖) : ‖(toDisc z : ℂ)‖ = 1 := by
  simp [toDisc, max_eq_right h, (one_pos.trans_le h).ne']

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]

namespace TubedDiscs

variable {ι : Type*} (T : TubedDiscs J M ι)

open Classical in
/-- The centres of the holes in the disc `i`. -/
abbrev holeCentres (i : ι) : Finset ℂ :=
  (T.pairs.filter fun pq => pq.1.1 = i).image fun pq => pq.1.2

/-- The plane less the centres of the holes retracts onto the kept part. -/
theorem exists_retraction_kept (i : ι) :
    ∃ (p : C(↥((T.holeCentres i : Set ℂ)ᶜ), ↥(T.kept i)))
      (hk : T.kept i ⊆ (T.holeCentres i : Set ℂ)ᶜ), ∀ x, p (inclusion hk x) = x := by
  classical
  set r := T.tubeRadius with hrdef
  have hr : 0 < r := T.tubeRadius_pos.1
  set s := T.pairs.filter fun pq => pq.1.1 = i with hs
  set C : Set ℂ := (T.holeCentres i : Set ℂ) with hC
  have hCmem : ∀ x, x ∈ C ↔ ∃ pq ∈ s, pq.1.2 = x := fun x => by
    simp [hC, holeCentres, hs]
  -- pushing the holes out
  let push : ℂ → ℂ := fun x =>
    x + ∑ pq ∈ s, max 0 (r / ‖x - pq.1.2‖ - 1) • (x - pq.1.2)
  have hone : ∀ x, ∀ pq ∈ s, ‖x - pq.1.2‖ < r → ∀ pq' ∈ s, pq' ≠ pq → r ≤ ‖x - pq'.1.2‖ := by
    intro x pq hpq hx pq' hpq' hne
    rw [hs, Finset.mem_filter] at hpq hpq'
    by_contra hlt
    exact hne (PlumbedDiscs.eq_of_norm_sub_lt hpq'.1 hpq.1 (hpq'.2.trans hpq.2.symm)
      ((not_le.1 hlt).trans T.tubeRadius_lt_radius) (hx.trans T.tubeRadius_lt_radius))
  have hzero : ∀ x, ∀ pq : (ι × ℂ) × (ι × ℂ), r ≤ ‖x - pq.1.2‖ →
      max 0 (r / ‖x - pq.1.2‖ - 1) • (x - pq.1.2) = 0 := fun x pq hx => by
    rw [max_eq_left (by linarith [div_le_one_of_le₀ hx (norm_nonneg _)]), zero_smul]
  have hpush : ∀ x ∉ C, (toDisc (push x) : ℂ) ∈ T.kept i ∧
      (x ∈ T.kept i → (toDisc (push x) : ℂ) = x) := by
    intro x hxC
    by_cases hhole : ∃ pq ∈ s, ‖x - pq.1.2‖ < r
    · obtain ⟨pq, hpq, hx⟩ := hhole
      have hx0 : 0 < ‖x - pq.1.2‖ :=
        norm_pos_iff.2 (sub_ne_zero.2 fun h => hxC ((hCmem x).2 ⟨pq, hpq, h.symm⟩))
      have hgt : 1 ≤ r / ‖x - pq.1.2‖ := (one_le_div hx0).2 hx.le
      have he : push x = pq.1.2 + (r / ‖x - pq.1.2‖) • (x - pq.1.2) := by
        simp only [push]
        rw [Finset.sum_eq_single_of_mem pq hpq fun pq' hpq' hne =>
            hzero _ _ (hone x pq hpq hx pq' hpq' hne),
          max_eq_right (by linarith), sub_smul, one_smul]
        abel
      have hn : ‖push x - pq.1.2‖ = r := by
        rw [he, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity),
          div_mul_cancel₀ _ hx0.ne']
      have hpq' := Finset.mem_filter.1 (hs ▸ hpq)
      have hle : ‖push x‖ ≤ 1 := by
        linarith [norm_le_norm_add_norm_sub' (push x) pq.1.2, (T.norm_pairs pq hpq'.1).1,
          T.tubeRadius_lt_radius]
      rw [toDisc_of_le hle]
      refine ⟨⟨hle, fun pq'' h'' hi => ?_⟩, fun hk => absurd (hk.2 pq hpq'.1 hpq'.2) (not_le.2 hx)⟩
      by_cases hne : pq'' = pq
      · rw [hne, hn]
      · have := (T.separated pq hpq'.1 pq'' h'').1 (hpq'.2.trans hi.symm) (Ne.symm hne)
        linarith [norm_sub_le_norm_sub_add_norm_sub pq.1.2 (push x) pq''.1.2,
          norm_sub_rev (push x) pq.1.2, T.tubeRadius_lt_radius]
    · simp only [not_exists, not_and, not_lt] at hhole
      have he : push x = x := by
        simp only [push]
        rw [Finset.sum_eq_zero fun pq hpq => hzero _ _ (hhole pq hpq), add_zero]
      rw [he]
      refine ⟨?_, fun hk => toDisc_of_le hk.1⟩
      rcases le_total ‖x‖ 1 with h | h
      · rw [toDisc_of_le h]
        exact ⟨h, fun pq hpq hi => hhole pq (by simp [hs, hpq, hi])⟩
      · exact T.mem_kept_of_norm_eq_one (norm_toDisc h)
  let p : ↥Cᶜ → ↥(T.kept i) := fun x => ⟨toDisc (push x), (hpush x x.2).1⟩
  have hp : Continuous p := by
    refine (continuous_subtype_val.comp (continuous_toDisc.comp ?_)).subtype_mk _
    refine continuous_subtype_val.add (continuous_finsetSum s fun pq hpq => ?_)
    refine (continuous_const.max ((continuous_const.div (continuous_norm.comp
      (continuous_subtype_val.sub continuous_const)) fun x => ?_).sub continuous_const)).smul
      (continuous_subtype_val.sub continuous_const)
    exact norm_ne_zero_iff.2 (sub_ne_zero.2 fun h => x.2 ((hCmem _).2 ⟨pq, hpq, h.symm⟩))
  have hkC : T.kept i ⊆ Cᶜ := fun x hx hxC => by
    obtain ⟨pq, hpq, hxe⟩ := (hCmem x).1 hxC
    obtain ⟨h, hi⟩ := Finset.mem_filter.1 hpq
    exact not_lt.2 (hx.2 pq h hi) (by simp [← hxe, T.tubeRadius_pos.1])
  exact ⟨⟨p, hp⟩, hkC, fun x => Subtype.ext ((hpush x (hkC x.2)).2 x.2)⟩

/-- The kept part of a disc is path connected and locally path connected. -/
theorem pathConnected_kept (i : ι) :
    PathConnectedSpace ↥(T.kept i) ∧ LocallyPathConnectedSpace ↥(T.kept i) := by
  obtain ⟨p, hk, hp⟩ := T.exists_retraction_kept i
  have hfin : ((T.holeCentres i : Set ℂ)).Finite := Finset.finite_toSet _
  have : PathConnectedSpace ↥((T.holeCentres i : Set ℂ)ᶜ) :=
    isPathConnected_iff_pathConnectedSpace.1
      (hfin.countable.isPathConnected_compl_of_one_lt_rank (by simp [Complex.rank_real_complex]))
  have := hfin.isClosed.isOpen_compl.locallyPathConnectedSpace
  exact ⟨(LeftInverse.surjective (g := inclusion hk) hp).pathConnectedSpace p.continuous,
    (Topology.IsQuotientMap.of_inverse (continuous_inclusion hk) p.continuous
      hp).locallyPathConnectedSpace⟩

/-- **A stage with trivial curves** in an open set `W` is a piece for the path transport. -/
theorem isPotentialPiece_stage [T2Space M] {W : Set M} {G : Type*} [Group G]
    (τ : PathTransport ↥W G)
    (hX : ∀ x : ↥W, ∃ V ∈ 𝓝 x, ∀ (a : ↥W) (l : Path a a), (∀ t, l t ∈ V) →
      l.Homotopic (Path.refl a))
    (i : ι) (hW : T.stage i ⊆ W)
    (hlines : ∀ pq ∈ T.pairs, pq.1.1 = i → ∀ (x : ↥W) (γ : Path x x) (w : ℂ),
      w = 1 ∨ w = Complex.I →
      (∀ t : I, (γ t : M) = T.torus pq (-(1 + Complex.I) / 2 + ((t : ℝ) : ℂ) * w, 0)) →
      τ.toFun γ = 1) :
    IsPotentialPiece τ (Subtype.val ⁻¹' T.stage i : Set ↥W) := by
  classical
  set r := T.tubeRadius with hrdef
  have hr : 0 < r := T.tubeRadius_pos.1
  set s := T.pairs.filter fun pq => pq.1.1 = i with hs
  have hmem : ∀ {pq}, pq ∈ s → pq ∈ T.pairs ∧ pq.1.1 = i := fun h => Finset.mem_filter.1 (hs ▸ h)
  set P : (ι × ℂ) × (ι × ℂ) → Set ↥W := fun pq => Subtype.val ⁻¹' (T.tube pq ∪ T.punctured pq)
  have hsub : ∀ {pq}, pq ∈ s → T.tube pq ∪ T.punctured pq ⊆ W := fun hpq y hy =>
    hW (T.mem_stage_iff.2 (Or.inr ⟨_, (hmem hpq).1, (hmem hpq).2, hy⟩))
  have hP : ∀ pq ∈ s, IsPotentialPiece τ (P pq) := fun pq hpq =>
    T.isPotentialPiece_tube_union_punctured τ hX (hmem hpq).1 (hsub hpq)
      (hlines pq (hmem hpq).1 (hmem hpq).2)
  -- the kept part
  obtain ⟨_, _⟩ := T.pathConnected_kept i
  have := isCompact_iff_compactSpace.1 (T.isCompact_kept i)
  have hkW : ∀ x : ↥(T.kept i), T.toFun i ((x : ℂ), 0) ∈ W := fun x =>
    hW (T.mem_stage_iff.2 (Or.inl ⟨x, x.2, rfl⟩))
  let φ : C(↥(T.kept i), ↥W) := ⟨fun x => ⟨_, hkW x⟩,
    ((T.continuousOn_kept i).comp_continuous continuous_subtype_val Subtype.prop).subtype_mk _⟩
  have hfoot : ∀ pq ∈ s, ∀ z : ℂ, ‖z‖ = 1 → pq.1.2 + r • z ∈ T.kept i := fun pq hpq z hz => by
    have hn : ‖pq.1.2 + r • z - pq.1.2‖ = r := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le, hz, mul_one]
    refine ⟨?_, fun pq' h' hi => ?_⟩
    · linarith [norm_le_norm_add_norm_sub' (pq.1.2 + r • z) pq.1.2,
        (T.norm_pairs pq (hmem hpq).1).1, T.tubeRadius_lt_radius]
    · by_cases hne : pq' = pq
      · rw [hne, hn]
      · have := (T.separated pq (hmem hpq).1 pq' h').1 ((hmem hpq).2.trans hi.symm) (Ne.symm hne)
        linarith [norm_sub_le_norm_sub_add_norm_sub pq.1.2 (pq.1.2 + r • z) pq'.1.2,
          norm_sub_rev (pq.1.2 + r • z) pq.1.2, T.tubeRadius_lt_radius]
  -- the transport pulled back to the plane less the centres is trivial round the holes
  obtain ⟨p, hk, hp⟩ := T.exists_retraction_kept i
  let ψ : C(↥((T.holeCentres i : Set ℂ)ᶜ), ↥W) := φ.comp p
  let θ : PathTransport ↥((T.holeCentres i : Set ℂ)ᶜ) G :=
    { toFun := fun γ => τ.toFun (γ.map ψ.continuous)
      map_trans := fun γ γ' => by rw [Path.map_trans, τ.map_trans]
      map_homotopic := fun h => τ.map_homotopic (h.map ψ) }
  obtain ⟨u, hu⟩ := PathTransport.exists_potential_compl_finset _ θ fun c hc => by
    simp only [holeCentres, Finset.mem_image, Finset.mem_filter] at hc
    obtain ⟨pq, ⟨hpq, hi⟩, rfl⟩ := hc
    refine ⟨r, hr, fun d hd hne => ?_, fun x γ hγ => ?_⟩
    · simp only [holeCentres, Finset.mem_image, Finset.mem_filter] at hd
      obtain ⟨pq', ⟨hpq', hi'⟩, rfl⟩ := hd
      rw [dist_eq_norm]
      linarith [(T.separated pq' hpq' pq hpq).1 (hi'.trans hi.symm)
        fun e => hne (by rw [e]), T.tubeRadius_lt_radius]
    · have hps : pq ∈ s := by simp [hs, hpq, hi]
      refine (hP pq hps).toFun_eq_one _ fun t => Or.inl ?_
      have hn : ‖Complex.exp (2 * Real.pi * (t : ℝ) * Complex.I)‖ = 1 := by
        simp [Complex.norm_exp]
      have hpos : ((γ t : ↥((T.holeCentres i : Set ℂ)ᶜ)) : ℂ) ∈ T.kept i := by
        rw [hγ t, ← Complex.real_smul]
        exact hfoot pq hps _ hn
      have he : p (γ t) = ⟨_, hpos⟩ := by
        conv_lhs => rw [show γ t = inclusion hk ⟨_, hpos⟩ from Subtype.ext rfl]
        exact hp _
      show (φ (p (γ t)) : M) ∈ T.tube pq
      rw [he, T.tube_eq]
      refine ⟨(r • Complex.exp (2 * Real.pi * (t : ℝ) * Complex.I), 0),
        ⟨?_, le_rfl, T.height_pos.1.le⟩, ?_⟩
      · rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg hr.le, hn, mul_one]
      · simp [φ, tubePoint, hγ t, hi]
  have hbase : IsPotentialPiece τ (range φ) := by
    refine IsPotentialPiece.range hX φ (fun v l => ?_) fun v w h => ?_
    · refine (τ.toFun_congr _ ((l.map (continuous_inclusion hk)).map ψ.continuous)
        fun t => ?_).trans ((hu _ fun _ => mem_univ _).trans (inv_mul_cancel _))
      exact congrArg φ (hp (l t)).symm
    · obtain rfl := Subtype.ext (T.eq_of_kept v.2 w.2 (congrArg Subtype.val h)).2
      exact ⟨Path.refl v, (τ.toFun_congr _ (Path.refl _) fun _ => rfl).trans
        (PathTransport.map_refl τ _)⟩
  -- adding the tubes with their tori
  have hall : ∀ t ⊆ s, IsPotentialPiece τ (range φ ∪ ⋃ pq ∈ t, P pq) := by
    intro t
    induction t using Finset.induction with
    | empty =>
      intro _
      simpa using hbase
    | insert a t hat ih =>
      intro hts
      have ha : a ∈ s := hts (Finset.mem_insert_self a t)
      have hrest := ih ((Finset.subset_insert a t).trans hts)
      rw [Finset.set_biUnion_insert, union_left_comm, union_comm]
      refine hrest.union hX (hP a ha) ?_
      have hc : (range φ ∪ ⋃ pq ∈ t, P pq) ∩ P a =
          range fun z : Circle => φ ⟨a.1.2 + r • (z : ℂ), hfoot a ha z (Circle.norm_coe z)⟩ := by
        refine Subset.antisymm ?_ ?_
        · rintro y ⟨⟨x, rfl⟩ | hy, hya⟩
          · obtain ⟨⟨b, τ⟩, ⟨hb, hτ⟩, he⟩ | ⟨z, hz, he⟩ := hya
            · obtain ⟨-, hx, -⟩ := T.eq_of_kept_tube (hmem ha).1 x.2
                (mem_sphere_zero_iff_norm.1 hb) hτ he.symm
              refine ⟨⟨r⁻¹ • b, ?_⟩, congrArg φ (Subtype.ext ?_)⟩
              · rw [← SetLike.mem_coe, Submonoid.unitSphere, Submonoid.coe_set_mk,
                  Subsemigroup.coe_set_mk, mem_sphere_zero_iff_norm, norm_smul,
                  Real.norm_of_nonneg (inv_nonneg.2 hr.le), mem_sphere_zero_iff_norm.1 hb,
                  hrdef, inv_mul_cancel₀ T.tubeRadius_pos.1.ne']
              · simp [hx, hr.ne']
            · exact absurd he.symm (T.kept_ne_punctured (hmem ha).1 x.2 hz)
          · obtain ⟨pq, hpq, hy⟩ := mem_iUnion₂.1 hy
            refine absurd (T.eq_of_mem_tube_or_punctured (hmem (hts (Finset.mem_insert_of_mem hpq))).1
              (hmem ha).1 hy hya) fun e => hat (e ▸ hpq)
        · rintro _ ⟨z, rfl⟩
          refine ⟨Or.inl ⟨_, rfl⟩, Or.inl ?_⟩
          rw [T.tube_eq]
          refine ⟨(r • (z : ℂ), 0), ⟨?_, le_rfl, T.height_pos.1.le⟩, ?_⟩
          · rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg hr.le, Circle.norm_coe,
              mul_one]
          · simp [φ, tubePoint, (hmem ha).2]
      rw [hc]
      obtain ⟨_, _⟩ := interval_pathConnected
      have : PathConnectedSpace Circle := (Circle.exp_surjective).pathConnectedSpace (by fun_prop)
      exact isPathConnected_range (φ.continuous.comp
        ((by fun_prop : Continuous fun z : Circle => a.1.2 + r • (z : ℂ)).subtype_mk _))
  convert hall s subset_rfl using 1
  ext y
  rw [mem_preimage, T.mem_stage_iff]
  constructor
  · rintro (⟨x, hx, hxy⟩ | ⟨pq, h, hi, hy⟩)
    · exact Or.inl ⟨⟨x, hx⟩, Subtype.ext hxy⟩
    · exact Or.inr (mem_iUnion₂.2 ⟨pq, by simp [hs, h, hi], hy⟩)
  · rintro (⟨x, rfl⟩ | hy)
    · exact Or.inl ⟨x, x.2, rfl⟩
    · obtain ⟨pq, hpq, hy⟩ := mem_iUnion₂.1 hy
      exact Or.inr ⟨pq, (hmem hpq).1, (hmem hpq).2, hy⟩

/-- **A stage whose curves die** in an open set `W` is a piece with null loops there. -/
theorem loopNullPiece_stage [T2Space M] {W : Set M}
    (hX : ∀ x : ↥W, ∃ V ∈ 𝓝 x, ∀ (a : ↥W) (l : Path a a), (∀ t, l t ∈ V) →
      l.Homotopic (Path.refl a))
    (i : ι) (hW : T.stage i ⊆ W)
    (hlines : ∀ pq ∈ T.pairs, pq.1.1 = i → ∀ (x : ↥W) (γ : Path x x) (w : ℂ),
      w = 1 ∨ w = Complex.I →
      (∀ t : I, (γ t : M) = T.torus pq (-(1 + Complex.I) / 2 + ((t : ℝ) : ℂ) * w, 0)) →
      γ.Homotopic (Path.refl x)) :
    LoopNullPiece (Subtype.val ⁻¹' T.stage i : Set ↥W) :=
  .of_forall fun _ _ τ => T.isPotentialPiece_stage τ hX i hW fun pq hpq hi x γ w hw hγ =>
    (τ.map_homotopic (hlines pq hpq hi x γ w hw hγ)).trans (PathTransport.map_refl τ _)

end TubedDiscs

end DiscEmbedding

end
