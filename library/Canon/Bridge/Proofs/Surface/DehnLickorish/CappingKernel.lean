/-
Maps trivial on the surface cut along a curve are powers of the twist.
-/
import Canon.Bridge.Proofs.Surface.DehnLickorish.Capping
import Canon.Bridge.Proofs.Surface.DehnLickorish.Transfer
import Canon.Bridge.Proofs.Surface.DehnLickorish.TwistAction
import Canon.Lemmas.Surface.MapOfEqConj
import Canon.Lemmas.Surface.PointPush.Basic
import Canon.Lemmas.Surface.PointPush.Centre
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CurveCentraliser
import Canon.Other.Proofs.Lemmas.Manifold.Surface.GroupIso.NonseparatingBand
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.HomTwoCard

/-!
# The kernel of capping

On a surface of genus at least two a diffeomorphism that is the identity near a non-separating
curve and is homotopic to the identity on the complement of the curve has the class of a power of
the twist about the curve: it acts as a conjugation on the loops that miss the curve, so, corrected
by it, it multiplies a loop crossing once by a loop commuting with the curve, a power of the
curve; these loops generate, and Baer's theorem applies.

* `Canon.SimpleClosedCurve.mk_mem_zpowers_twistClass`: the kernel on the surface less the curve.
* `Canon.SimpleClosedCurve.CutAndCap.mk_mem_zpowers_twistClass_of_capHom`: the kernel of capping.
-/

noncomputable section

open Set Filter Function
open scoped Topology ContDiff Manifold unitInterval

open Path.Homotopic.Quotient renaming mk → qmk

namespace Canon

open AxisPunctures

section Loops

variable {X : Type*} [TopologicalSpace X] {x : X}

/-- Changing the base point along a loop after a map fixing it is a conjugation. -/
private theorem equivOfPath_map (f : C(X, X)) (hx : f x = x) (q : Path x x)
    (a : FundamentalGroup X x) :
    FundamentalGroup.fundamentalGroupMulEquivOfPath (q.cast hx rfl) (FundamentalGroup.map f x a) =
      FundamentalGroup.fromPath (qmk q) * FundamentalGroup.mapOfEq f hx a *
        (FundamentalGroup.fromPath (qmk q))⁻¹ := by
  have key : ∀ (y : X) (h : f x = y) (q : Path y x),
      FundamentalGroup.fundamentalGroupMulEquivOfPath (q.cast h rfl)
          (FundamentalGroup.map f x a) =
        FundamentalGroup.fundamentalGroupMulEquivOfPath q
          (FundamentalGroup.mapOfEq f h a) := by
    intro y h q
    subst h
    rw [FundamentalGroup.mapOfEq_apply, Path.Homotopic.Quotient.cast_rfl_rfl]
    rfl
  rw [key x hx q]
  rw [FundamentalGroup.mul_def, FundamentalGroup.mul_def, FundamentalGroup.inv_def]
  rfl

/-- Homotopic maps through maps fixing a point act alike at it. -/
private theorem mapOfEq_eq_of_homotopy {f g : C(X, X)} (H : f.Homotopy g)
    (hH : ∀ t, H (t, x) = x) (hf : f x = x) (hg : g x = x) :
    FundamentalGroup.mapOfEq f hf = FundamentalGroup.mapOfEq g hg := by
  refine MonoidHom.ext fun a => ?_
  induction a using Path.Homotopic.Quotient.ind with | mk p => ?_
  simp only [FundamentalGroup.mapOfEq_apply, ← Path.Homotopic.Quotient.mk_map,
    ← Path.Homotopic.Quotient.mk_cast]
  exact Path.Homotopic.Quotient.eq.2 (Surface.PointPush.homotopic_map_of_homotopy_fixing H hH p
    (fun _ => rfl) fun _ => rfl)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [IsManifold (𝓡 2) ∞ M] [T2Space M] {b : ℝ × ℝ → M}

omit [IsManifold (𝓡 2) ∞ M] in
/-- A path running as the straight path across a band gets the turns of the twist. -/
private theorem map_twist_of_eq_bandSeg (hb : IsAnnularBand (𝓡 2) b) (n : ℤ) {c : ℝ}
    (hc : 1 / 2 ≤ c) {y z : M} (P : Path y z) (E : Path z z) (hy : b (0, -c) = y)
    (hz : b (0, c) = z) (hP : ∀ t, P t = bandSeg hb (-c) c t)
    (hE : ∀ t, E t = bandEdge hb c t) (h0 : Band.twistMap hb n y = y)
    (h1 : Band.twistMap hb n z = z) :
    ((qmk P).map (Band.twistMap hb n)).cast h0.symm h1.symm =
      (qmk P).trans (FundamentalGroup.toPath (FundamentalGroup.fromPath (qmk E) ^ n)) := by
  subst hy hz
  rw [show P = bandSeg hb (-c) c from Path.ext (funext hP),
    show E = bandEdge hb c from Path.ext (funext hE)]
  exact Band.map_twist_bandSeg hb n hc h0 h1

end Loops

variable {S : ClosedOrientedManifold 2}

/-- The twist classes along a band are the powers of the twist class. -/
theorem Band.twistClass_eq_zpow {e : ℝ × ℝ → S.carrier} (he : IsAnnularBand (𝓡 2) e) (n : ℤ) :
    Band.twistClass S.orientation he n = Band.twistClass S.orientation he 1 ^ n := by
  let F : Multiplicative ℤ →* MappingClassGroup S.orientation (∅ : Set S.carrier) :=
    MonoidHom.mk' (fun k => Band.twistClass S.orientation he k.toAdd)
      fun a b => Band.twistClass_add S.orientation he _ _
  have h : (Multiplicative.ofAdd (1 : ℤ)) ^ n = Multiplicative.ofAdd n := by
    rw [← ofAdd_zsmul]; simp
  exact (congrArg F h).symm.trans (map_zpow F _ n)

namespace SimpleClosedCurve

variable {γ : SimpleClosedCurve (𝓡 2) S.carrier}

/-- **The kernel on the surface less a curve.** On a surface of genus at least two a
diffeomorphism that is the identity near a non-separating curve and is homotopic to the identity
inside the complement of the curve has the class of a power of the twist about it. -/
theorem mk_mem_zpowers_twistClass {g : ℕ} (hg : 2 ≤ g) (hS : IsSurfaceOfType g 0 S.carrier)
    (hγ : IsConnected γ.rangeᶜ) {e : ℝ × ℝ → S.carrier} (he : IsAnnularBand (𝓡 2) e)
    (hcore : ∀ t, e (t, 0) = γ t) (f : γ.germStabilizer)
    (H : C(I × ↥(γ.rangeᶜ), ↥(γ.rangeᶜ))) (hH0 : ∀ y, H (0, y) = y)
    (hH1 : ∀ y, (H (1, y) : S.carrier) = (f.1 : S.carrier ≃ₜ S.carrier) y) :
    MappingClassGroup.mk S.orientation ∅ f.1 ∈
      Subgroup.zpowers (Band.twistClass S.orientation he 1) := by
  have := hS.connectedSpace
  have hcard : homTwoCard S.carrier = 2 ^ (2 * g) := by
    obtain ⟨φ, -⟩ := StandardSurface.exists_diffeomorph_of_isSurfaceOfType S hS
    exact (homTwoCard_congr φ.toHomeomorph).trans (StandardSurface.homTwoCard_surface g)
  -- a thinner band, fixed by the map up to height one
  obtain ⟨δ, hδ, hfix⟩ := exists_strip_fixed f.2 he hcore
  have hσ : ContDiff ℝ ∞ fun s : ℝ => δ * s := contDiff_const.mul contDiff_id
  have hσ' : ∀ y, 0 < deriv (fun s : ℝ => δ * s) y := fun y => by simpa using hδ
  have hid : ∀ x : ℝ, 0 < deriv id x := fun x => by simp
  have hb := Band.isAnnularBand_comp_prod he (u := id) contDiff_id (fun _ => rfl) hid hσ hσ'
  have hclass : ∀ n, Band.twistClass S.orientation he n = Band.twistClass S.orientation hb n :=
    Band.twistClass_comp_prod he contDiff_id (fun _ => rfl) hid hσ hσ' hb
  have hbcore : ∀ t, (e ∘ Prod.map id fun s : ℝ => δ * s) (t, 0) = γ t := fun t => by
    simp [hcore]
  have hfb : ∀ q : ℝ × ℝ, |q.2| ≤ 1 →
      (f.1 : S.carrier ≃ₜ S.carrier) ((e ∘ Prod.map id fun s : ℝ => δ * s) q) =
        (e ∘ Prod.map id fun s : ℝ => δ * s) q := fun q hq => hfix _ (by
    show |δ * q.2| ≤ δ
    rw [abs_mul, abs_of_pos hδ]
    exact mul_le_of_le_one_right hδ.le hq)
  generalize (e ∘ Prod.map id fun s : ℝ => δ * s) = b at hb hclass hbcore hfb
  rw [hclass 1]
  -- the complement of the core
  let ι : Fin 1 → ℝ × ℝ → S.carrier := fun _ => b
  have hι : ∀ i, IsAnnularBand (𝓡 2) (ι i) := fun _ => hb
  have hd : Pairwise (Disjoint on fun i => Set.range (ι i)) := fun i j h =>
    absurd (Subsingleton.elim i j) h
  have hA : coreCompl ι = γ.rangeᶜ := by
    ext y
    exact ⟨fun h ⟨t, ht⟩ => h 0 t ((hbcore t).trans ht),
      fun h i t ht => h ⟨t, (hbcore t).symm.trans ht⟩⟩
  have hAc : IsConnected (coreCompl ι) := hA ▸ hγ
  have hside : ∀ s, coreSide s * 1 ≠ 0 := fun s => by simpa using coreSide_ne_zero s
  set x : S.carrier := b (0, coreSide true * 1)
  have hx : x ∈ coreCompl ι := apply_mem_coreCompl hι hd 0 (hside true)
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S.carrier
  have hpc := (isOpen_coreCompl hι).isConnected_iff_isPathConnected.1 hAc
  have hj := hpc.joinedIn x hx (b (0, coreSide false * 1))
    (apply_mem_coreCompl hι hd 0 (q := (0, coreSide false * 1)) (hside false))
  let w : ∀ (i : Fin 1) (s : Bool), Path x (ι i (0, coreSide s * 1)) := fun _ s =>
    match s with
    | false => hj.somePath
    | true => Path.refl x
  have hw : ∀ i s t, w i s t ∈ coreCompl ι := fun i s t => by
    cases s
    exacts [hj.somePath_mem t, hx]
  set X : FundamentalGroup S.carrier x := crossingLoop hb (coreSide false * 1) (coreSide true * 1)
    (qmk (w 0 false)) (qmk (w 0 true)) with hXdef
  set a : FundamentalGroup S.carrier x :=
    tie (qmk (w 0 true)) (qmk (bandEdge hb (coreSide true * 1))) with hadef
  set a' : FundamentalGroup S.carrier x :=
    tie (qmk (w 0 false)) (qmk (bandEdge hb (coreSide false * 1))) with ha'def
  have ha : a = FundamentalGroup.fromPath (qmk (bandEdge hb (coreSide true * 1))) := by
    show FundamentalGroup.fromPath (((qmk (Path.refl x)).trans _).trans
        (qmk (Path.refl x)).symm) = _
    rw [← Path.Homotopic.Quotient.mk_symm, Path.refl_symm, Path.Homotopic.Quotient.mk_refl,
      Path.Homotopic.Quotient.refl_trans, Path.Homotopic.Quotient.trans_refl]
  have ha1 : FundamentalGroup.fromPath (qmk (bandEdge hb (coreSide true * 1))) ≠ 1 := by
    intro h
    have hsep : IsPreconnected (Set.range fun t : ℝ => b (t, 0))ᶜ := by
      simp only [hbcore]
      exact hγ.isPreconnected
    have hns : ¬ SimplyConnectedSpace S.carrier := fun hsc => by
      obtain ⟨u, v, huv⟩ := exists_not_commute_of_four_lt_homTwoCard S.orientation (by
        rw [hcard]
        calc 4 < 2 ^ 4 := by norm_num
          _ ≤ _ := Nat.pow_le_pow_right two_pos (by omega)) x
      exact huv (Subsingleton.elim (α := FundamentalGroup S.carrier x) _ _)
    refine hb.not_isOfFinOrder_coreLoop hns hsep (isOfFinOrder_iff_pow_eq_one.2 ⟨1, one_pos, ?_⟩)
    have h2 := bandEdge_trans_bandSeg hb 0 (coreSide true * 1)
    rw [show qmk (bandEdge hb (coreSide true * 1)) = Path.Homotopic.Quotient.refl _ from h,
      Path.Homotopic.Quotient.trans_refl] at h2
    have h3 := congrArg (fun z => z.trans (qmk (bandSeg hb 0 (coreSide true * 1))).symm) h2
    simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.trans_refl] at h3
    rw [pow_one, show hb.coreLoop = bandEdge hb 0 from Path.ext rfl]
    exact h3
  -- the map is a conjugation on the loops off the curve
  let fm := (Canon.MappingClassGroup.toMap f.1)
  have hfx : fm x = x := hfb _ (by simp [coreSide])
  let x₀ : ↥(γ.rangeᶜ) := ⟨x, hA ▸ hx⟩
  let fA : C(↥(γ.rangeᶜ), ↥(γ.rangeᶜ)) :=
    ⟨fun y => H (1, y), H.continuous.comp (Continuous.prodMk_right 1)⟩
  have hHx : H (1, x₀) = x₀ := Subtype.ext ((hH1 x₀).trans hfx)
  let q₀ : Path x₀ x₀ :=
    { toFun := fun t => H (t, x₀)
      continuous_toFun := H.continuous.comp (Continuous.prodMk_left x₀)
      source' := hH0 x₀
      target' := hHx }
  let K : (ContinuousMap.id ↥(γ.rangeᶜ)).Homotopy fA :=
    { toFun := H, continuous_toFun := H.continuous
      map_zero_left := hH0, map_one_left := fun _ => rfl }
  set τ : FundamentalGroup S.carrier x :=
    FundamentalGroup.fromPath (qmk (q₀.map continuous_subtype_val)) with hτdef
  have hconj : ∀ p : Path x x, (∀ t, p t ∈ coreCompl ι) →
      FundamentalGroup.mapOfEq fm hfx (FundamentalGroup.fromPath (qmk p)) =
        τ * FundamentalGroup.fromPath (qmk p) * τ⁻¹ := by
    intro p hp
    let c : Path x₀ x₀ :=
      { toFun := fun t => ⟨p t, hA ▸ hp t⟩
        source' := Subtype.ext p.source
        target' := Subtype.ext p.target }
    let gc : Path x₀ x₀ := (c.map fA.continuous).cast hHx.symm hHx.symm
    have h := (Surface.PointPush.homotopic_trans_track K (q := q₀) (fun _ => rfl) c (gc := gc)
      fun _ => rfl).map (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(γ.rangeᶜ), S.carrier))
    simp only [ContinuousMap.coe_mk, Path.map_trans] at h
    have h' := FundamentalGroup.fromPath_mk_eq_iff.2 h
    rw [FundamentalGroup.fromPath_mk_trans, FundamentalGroup.fromPath_mk_trans] at h'
    have hgc : FundamentalGroup.mapOfEq fm hfx (FundamentalGroup.fromPath (qmk p)) =
        FundamentalGroup.fromPath (qmk (gc.map continuous_subtype_val)) := by
      rw [FundamentalGroup.mapOfEq_apply, ← Path.Homotopic.Quotient.mk_map,
        ← Path.Homotopic.Quotient.mk_cast]
      exact congrArg qmk (Path.ext (funext fun t => (hH1 (c t)).symm))
    have hc : c.map continuous_subtype_val = p := Path.ext rfl
    rw [hc] at h'
    rw [hgc, eq_mul_inv_iff_mul_eq, hτdef]
    exact h'.symm
  -- the crossing loop
  have hmem : ∀ (s : Bool) (p : Path x (b (0, coreSide s * 1))), (∀ t, p t ∈ coreCompl ι) →
      ∃ q : Path x x, (∀ t, q t ∈ coreCompl ι) ∧ FundamentalGroup.fromPath (qmk q) =
        tie (qmk p) (qmk (bandEdge hb (coreSide s * 1))) := fun s p hp =>
    PlanarModel.exists_loop_eq_tie hι hd 0 (hside s) p hp
  have hφa : ∀ s, FundamentalGroup.mapOfEq fm hfx
      (tie (qmk (w 0 s)) (qmk (bandEdge hb (coreSide s * 1)))) =
        τ * tie (qmk (w 0 s)) (qmk (bandEdge hb (coreSide s * 1))) * τ⁻¹ := fun s => by
    obtain ⟨q, hq, hqe⟩ := hmem s (w 0 s) (hw 0 s)
    rw [← hqe]
    exact hconj q hq
  have hXa : X * a' * X⁻¹ = a := crossingLoop_conj hb _ _ _ _
  set Y : FundamentalGroup S.carrier x := τ⁻¹ * FundamentalGroup.mapOfEq fm hfx X * τ with hYdef
  have hYa : Y * a' * Y⁻¹ = a := by
    have h := congrArg (FundamentalGroup.mapOfEq fm hfx) hXa
    rw [map_mul, map_mul, map_inv, hφa false, hφa true] at h
    have h4 : τ * (Y * a' * Y⁻¹) * τ⁻¹ = τ * a * τ⁻¹ :=
      Eq.trans (by rw [hYdef, ha'def]; group) h
    exact mul_left_cancel (mul_right_cancel h4)
  have hcomm : Commute (Y * X⁻¹) a := by
    rw [commute_iff_eq]
    calc Y * X⁻¹ * a = Y * a' * X⁻¹ := by rw [← hXa]; group
      _ = (Y * a' * Y⁻¹) * (Y * X⁻¹) := by group
      _ = a * (Y * X⁻¹) := by rw [hYa]
  rw [ha] at hcomm
  obtain ⟨n, hn⟩ := (hb.parallel (coreSide true * 1)).mem_zpowers_of_commute hg hcard
    (bandEdge hb (coreSide true * 1)) (fun _ => rfl) ha1 hcomm
  have hYX : FundamentalGroup.mapOfEq fm hfx X = τ * (a ^ n * X) * τ⁻¹ := by
    have h : Y = a ^ n * X := by
      rw [ha, show (FundamentalGroup.fromPath (qmk (bandEdge hb (coreSide true * 1)))) ^ n =
        Y * X⁻¹ from hn, inv_mul_cancel_right]
    rw [← h, hYdef]
    group
  -- the twist on the same loops
  have hTx : ∀ k, Band.twistMap hb k x = x := fun k =>
    Band.twist_apply_of_forall_ne hb k fun u s hs h => by
      have h' := (hb.injective_mod _ _ h).1
      simp [coreSide] at h'
      rw [h'] at hs
      norm_num at hs
  have hscale : ∀ (k : ℤ) (C : Set S.carrier), IsCompact C → C ⊆ coreCompl ι →
      ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∃ (hbε : IsAnnularBand (𝓡 2) fun q : ℝ × ℝ => b (q.1, ε * q.2))
        (hεx : Band.twistMap hbε k x = x),
        (∀ y ∈ C, Band.twistMap hbε k y = y) ∧
        FundamentalGroup.mapOfEq (Band.twistMap hb k) (hTx k) =
          FundamentalGroup.mapOfEq (Band.twistMap hbε k) hεx := by
    intro k C hC hCι
    obtain ⟨ε₀, hε₀, hstrip⟩ := exists_forall_notMem_strips hι hC hCι
    set ε := min ε₀ 1
    have hε : 0 < ε := lt_min hε₀ one_pos
    let u : ℝ → ℝ := fun t => 1 + Real.smoothTransition t * (ε - 1)
    have hu : ∀ t, 0 < u t ∧ u t ≤ 1 := fun t => by
      have h0 := Real.smoothTransition.nonneg t
      have h1 := Real.smoothTransition.le_one t
      constructor <;> simp only [u] <;> nlinarith [min_le_right ε₀ 1]
    have hband : ∀ t, IsAnnularBand (𝓡 2) fun q : ℝ × ℝ => b (q.1, u t * q.2) := fun t =>
      hb.comp_height (contDiff_const.mul contDiff_id) (mul_right_injective₀ (hu t).1.ne')
        fun s => by simpa using (hu t).1.ne'
    have hsm : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, ℝ × ℝ)) (𝓡 2) ∞
        fun p : ℝ × (ℝ × ℝ) => b (p.2.1, u p.1 * p.2.2) := by
      have hd : ContDiff ℝ ∞ fun p : ℝ × (ℝ × ℝ) => (p.2.1, u p.1 * p.2.2) :=
        (contDiff_fst.comp contDiff_snd).prodMk
          ((contDiff_const.add ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
            contDiff_const)).mul (contDiff_snd.comp contDiff_snd))
      exact hb.contMDiff.comp (hd.contMDiff.comp (contMDiff_fst.prodMk_space contMDiff_snd))
    have hfixx : ∀ t, Band.twist (fun q : ℝ × ℝ => b (q.1, u t * q.2)) k x = x := fun t =>
      Band.twist_apply_of_forall_ne (hband t) k fun v s hs h => by
        have h' := (hb.injective_mod _ _ h).1
        simp [coreSide] at h'
        nlinarith [(abs_lt.1 hs).2, (hu t).1, (hu t).2]
    have hu1 : u 1 = ε := by simp [u]
    have hu0 : (fun q : ℝ × ℝ => b (q.1, u 0 * q.2)) = b := funext fun q => by simp [u]
    have hbε : IsAnnularBand (𝓡 2) fun q : ℝ × ℝ => b (q.1, ε * q.2) := hu1 ▸ hband 1
    have hεx : Band.twistMap hbε k x = x := by
      show Band.twist (fun q : ℝ × ℝ => b (q.1, ε * q.2)) k x = x
      simpa only [hu1] using hfixx 1
    refine ⟨ε, hε, min_le_right _ _, hbε, hεx, fun y hy => ?_, ?_⟩
    · refine Band.twist_apply_of_forall_ne hbε k fun v s hs h => ?_
      refine hstrip 0 v (ε * s) ?_ ((show ι 0 (v, ε * s) = y from h).symm ▸ hy)
      rw [abs_mul, abs_of_pos hε]
      nlinarith [min_le_left ε₀ 1, abs_nonneg s]
    · refine mapOfEq_eq_of_homotopy
        ({ toFun := fun p => Band.twist (fun q : ℝ × ℝ => b (q.1, u p.1 * q.2)) k p.2
           continuous_toFun := (Band.contMDiff_twist_family hsm hband k).continuous.comp
             ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
           map_zero_left := fun y => ?_
           map_one_left := fun y => ?_ } : (Band.twistMap hb k).Homotopy (Band.twistMap hbε k))
        (fun t => hfixx t) _ _
      · show Band.twist _ k y = Band.twist b k y
        simp only [Set.Icc.coe_zero, hu0]
      · show Band.twist _ k y = Band.twist (fun q : ℝ × ℝ => b (q.1, ε * q.2)) k y
        simp only [Set.Icc.coe_one, hu1]
  have hTloop : ∀ (k : ℤ) (p : Path x x), (∀ t, p t ∈ coreCompl ι) →
      FundamentalGroup.mapOfEq (Band.twistMap hb k) (hTx k) (FundamentalGroup.fromPath (qmk p)) =
        FundamentalGroup.fromPath (qmk p) := fun k p hp => by
    obtain ⟨ε, -, -, hbε, hεx, hfix, hT⟩ :=
      hscale k (Set.range p) (_root_.isCompact_range p.continuous) (range_subset_iff.2 hp)
    rw [hT]
    exact mapOfEq_eq_self (Band.twistMap hbε k) hεx p fun t => hfix _ (mem_range_self t)
  have hTX : FundamentalGroup.mapOfEq (Band.twistMap hb n) (hTx n) X = a ^ n * X := by
    obtain ⟨ε, hε, hε1, hbε, hεx, hfix, hT⟩ :=
      hscale n (Set.range (w 0 false) ∪ Set.range (w 0 true))
        ((_root_.isCompact_range (Path.continuous _)).union
          (_root_.isCompact_range (Path.continuous _)))
        (union_subset (range_subset_iff.2 (hw 0 false)) (range_subset_iff.2 (hw 0 true)))
    have hu : Band.twistMap hbε n (b (0, coreSide false * 1)) = b (0, coreSide false * 1) :=
      hfix _ (.inl ⟨1, (w 0 false).target⟩)
    have hv : Band.twistMap hbε n x = x := hεx
    rw [hT, hXdef, hadef]
    refine mapOfEq_crossingLoop hb (Band.twistMap hbε n) hεx (w 0 false) (w 0 true)
      (fun t => hfix _ (.inl ⟨t, rfl⟩)) (fun t => hfix _ (.inr ⟨t, rfl⟩)) hu hv n ?_
    refine map_twist_of_eq_bandSeg hbε n (c := 1 / ε) ?_ _ _ ?_ ?_ (fun t => ?_) (fun t => ?_) hu hv
    · rw [le_div_iff₀ hε]; linarith
    · show b (0, ε * -(1 / ε)) = _
      congr 2; simp [coreSide, hε.ne']
    · show b (0, ε * (1 / ε)) = _
      congr 2; simp [coreSide, hε.ne']
    · simp only [bandSeg_apply, AffineMap.lineMap_apply_module, smul_eq_mul]
      congr 2
      simp [coreSide]
      field_simp
      ring
    · simp only [bandEdge_apply]
      congr 2
      simp [coreSide, hε.ne']
  -- the two agree up to the conjugation
  have hall : ∀ c, FundamentalGroup.mapOfEq fm hfx c =
      τ * FundamentalGroup.mapOfEq (Band.twistMap hb n) (hTx n) c * τ⁻¹ := by
    suffices h : FundamentalGroup.mapOfEq fm hfx =
        (MulAut.conj τ).toMonoidHom.comp
          (FundamentalGroup.mapOfEq (Band.twistMap hb n) (hTx n)) from
      fun c => DFunLike.congr_fun h c
    refine MonoidHom.eq_of_eqOn_dense
      (closure_crossings_eq_top hι hd hAc hx one_pos w hw) ?_
    rintro _ (⟨d, rfl⟩ | ⟨i, rfl⟩)
    · induction d using Path.Homotopic.Quotient.ind with | mk p => ?_
      have hp : ∀ t, (p t : S.carrier) ∈ coreCompl ι := fun t => (p t).2
      show FundamentalGroup.mapOfEq fm hfx
          (FundamentalGroup.fromPath (qmk (p.map continuous_subtype_val))) =
        τ * FundamentalGroup.mapOfEq (Band.twistMap hb n) (hTx n)
          (FundamentalGroup.fromPath (qmk (p.map continuous_subtype_val))) * τ⁻¹
      rw [hTloop n _ hp]
      exact hconj _ hp
    · obtain rfl := Subsingleton.elim i 0
      show FundamentalGroup.mapOfEq fm hfx X =
        τ * FundamentalGroup.mapOfEq (Band.twistMap hb n) (hTx n) X * τ⁻¹
      rw [hYX, hTX]
  -- Baer
  set h := f.1 * Band.twistDiffeo S.orientation hb (-n) with hhdef
  have hcomp : (Canon.MappingClassGroup.toMap h) = fm.comp (Band.twistMap hb (-n)) :=
    ContinuousMap.ext fun y => rfl
  have hfTx : (fm.comp (Band.twistMap hb (-n))) x = x := by
    rw [ContinuousMap.comp_apply, hTx (-n), hfx]
  have hhx : (Canon.MappingClassGroup.toMap h) x = x := by rw [hcomp]; exact hfTx
  have hinner : ∀ c, FundamentalGroup.mapOfEq (Canon.MappingClassGroup.toMap h) hhx c =
      τ * c * τ⁻¹ := by
    intro c
    have hTT : (Band.twistMap hb n).comp (Band.twistMap hb (-n)) = ContinuousMap.id S.carrier :=
      ContinuousMap.ext fun y => by
        show Band.twist b n (Band.twist b (-n) y) = y
        rw [← Band.twist_add hb, add_neg_cancel, Band.twist_zero hb]
    simp only [hcomp]
    rw [Surface.MapOfEq.mapOfEq_comp_self fm _ hfx (hTx (-n)), hall,
      ← Surface.MapOfEq.mapOfEq_comp_self (Band.twistMap hb n) _ (hTx n) (hTx (-n))]
    simp only [hTT]
    congr 2
    induction c using Path.Homotopic.Quotient.ind with | mk p => ?_
    exact mapOfEq_eq_self (ContinuousMap.id S.carrier) rfl p fun _ => rfl
  obtain ⟨Q, hQ⟩ := FundamentalGroup.exists_fromPath_mk τ⁻¹
  have h1 := MappingClassGroup.mk_eq_one_of_inner (S := S) (g := g) (by omega) hS h x
    (Q.cast hhx rfl) fun c => by
      rw [equivOfPath_map _ hhx, hinner, hQ]
      group
  refine ⟨n, ?_⟩
  rw [hhdef, map_mul, mul_eq_one_iff_eq_inv] at h1
  show Band.twistClass S.orientation hb 1 ^ n = _
  rw [h1, ← Band.twistClass, Band.twistClass_eq_zpow hb (-n), zpow_neg, inv_inv]

namespace CutAndCap

/-- **The kernel of capping.** A capped map homotopic to the identity inside the surface less the
two new points comes from a power of the twist about the curve. -/
theorem mk_mem_zpowers_twistClass_of_capHom (c : γ.CutAndCap) {g : ℕ} (hg : 2 ≤ g)
    (hS : IsSurfaceOfType g 0 S.carrier) (hγ : IsConnected γ.rangeᶜ) (f : γ.germStabilizer)
    (H : C(I × ↥(c.centresᶜ), ↥(c.centresᶜ))) (hH0 : ∀ y, H (0, y) = y)
    (hH1 : ∀ y, (H (1, y) : c.surface.carrier) =
      (c.capHom f : c.surface.carrier ≃ₜ c.surface.carrier) y) :
    MappingClassGroup.mk S.orientation ∅ f.1 ∈
      Subgroup.zpowers (Band.twistClass S.orientation c.isAnnularBand_band 1) := by
  let to' : C(↥(γ.rangeᶜ), ↥(c.centresᶜ)) :=
    ⟨fun x => ⟨c.toFun x, c.mapsTo_toFun x.2⟩,
      (c.contMDiffOn_toFun.continuousOn.comp_continuous continuous_subtype_val
        fun x => x.2).subtype_mk _⟩
  let back : C(↥(c.centresᶜ), ↥(γ.rangeᶜ)) :=
    ⟨fun y => ⟨c.invFun y, c.mapsTo_invFun y.2⟩,
      (c.contMDiffOn_invFun.continuousOn.comp_continuous continuous_subtype_val
        fun y => y.2).subtype_mk _⟩
  refine mk_mem_zpowers_twistClass hg hS hγ c.isAnnularBand_band c.band_core f
    (back.comp (H.comp ⟨fun p => (p.1, to' p.2), by fun_prop⟩)) (fun x => ?_) fun x => ?_
  · refine Subtype.ext ?_
    show c.invFun (H (0, to' x) : c.surface.carrier) = x
    rw [hH0]
    exact c.leftInvOn x.2
  · show c.invFun (H (1, to' x) : c.surface.carrier) = _
    rw [hH1]
    show c.invFun ((c.capHom f : c.surface.carrier ≃ₜ c.surface.carrier) (c.toFun x)) = _
    rw [capHom_apply_toFun f x.2]
    exact c.leftInvOn (apply_notMem_range f.2 x.2)

end CutAndCap

end SimpleClosedCurve

end Canon

end
