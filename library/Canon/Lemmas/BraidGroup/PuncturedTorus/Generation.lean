/-
The standard loops generate the braid group of the torus, closed or punctured.
-/
import Canon.Lemmas.BraidGroup.PuncturedTorus.Translations
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Generation of the braid group of the torus

A short straight motion between admissible coordinates is standard: both ends are moved slightly
to coordinates both of whose families are spread out, which costs nothing, and between those one
moves along one coordinate at a time (`cls_mem_of_forall_mem_ball`). A path of configurations is
locally such a motion, so all loops are standard
(`EllipticBraid.closure_standard_generators`).
-/

open Filter Topology unitInterval

namespace PuncturedTorusBraid

variable {hole : Prop} {m : ℕ}

/-- The admissible coordinates form an open set. -/
theorem isOpen_admissible : IsOpen {v : Fin (m + 1) → ℝ × ℝ | Admissible hole v} := by
  have hc : ∀ i, Continuous fun v : Fin (m + 1) → ℝ × ℝ =>
      EllipticBraid.torusPoint (unturn v i) := fun i =>
    (((AddCircle.continuous_mk' 1).comp ((continuous_apply i).snd.neg))).prodMk
      ((AddCircle.continuous_mk' 1).comp (continuous_apply i).fst)
  have e : {v : Fin (m + 1) → ℝ × ℝ | Admissible hole v} =
      {v | hole → ∀ i, EllipticBraid.torusPoint (unturn v i) ≠ 0} ∩
        ⋂ p : {p : Fin (m + 1) × Fin (m + 1) // p.1 ≠ p.2},
          {v | EllipticBraid.torusPoint (unturn v p.1.1) ≠
            EllipticBraid.torusPoint (unturn v p.1.2)} := by
    ext v
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    exact ⟨fun h => ⟨h.1, fun p e => p.2 (h.2 e)⟩,
      fun h => ⟨h.1, fun i j e => by_contra fun hij => h.2 ⟨(i, j), hij⟩ e⟩⟩
  have h0 : IsOpen {v : Fin (m + 1) → ℝ × ℝ |
      hole → ∀ i, EllipticBraid.torusPoint (unturn v i) ≠ 0} := by
    by_cases h : hole
    · simpa [h, Set.ofPred_forall] using
        isOpen_iInter_of_finite fun i => isOpen_ne_fun (hc i) continuous_const
    · simp [h]
  rw [e]
  exact h0.inter (isOpen_iInter_of_finite fun p => isOpen_ne_fun (hc p.1.1) (hc p.1.2))

/-- Real numbers with the same class in the circle differ by an integer. -/
theorem exists_int_of_coe_eq {r s : ℝ} (h : (r : UnitAddCircle) = s) : ∃ z : ℤ, r = s + z := by
  obtain ⟨z, hz⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1
    (show ((r - s : ℝ) : UnitAddCircle) = 0 by rw [AddCircle.coe_sub, h, sub_self])
  rw [zsmul_one] at hz
  exact ⟨z, by linarith⟩

/-- Coordinates of the same configuration differ by a renumbering and by integers. -/
theorem exists_shift {v w : Fin (m + 1) → ℝ × ℝ} (hv : Admissible hole v) (hw : Admissible hole w)
    (h : forget (place v hv) = forget (place w hw)) :
    ∃ (τ : Equiv.Perm (Fin (m + 1))) (p q : Fin (m + 1) → ℤ),
      ∀ i, w i = ((v (τ i)).1 + p i, (v (τ i)).2 + q i) := by
  obtain ⟨τ, hτ⟩ := forget_eq_iff.1 h
  have e : ∀ i, (((w i).1 : UnitAddCircle), ((w i).2 : UnitAddCircle)) =
      (((v (τ i)).1 : UnitAddCircle), ((v (τ i)).2 : UnitAddCircle)) := fun i => by
    rw [← turned_place hw, hτ, turned_renumber, Function.comp_apply, turned_place]
  choose p hp using fun i => exists_int_of_coe_eq (congrArg Prod.fst (e i))
  choose q hq using fun i => exists_int_of_coe_eq (congrArg Prod.snd (e i))
  exact ⟨τ, p, q, fun i => Prod.ext (hp i) (hq i)⟩

/-- Sorted coordinates moved slightly towards the base coordinates have both families of
coordinates spread out. -/
theorem eventually_spread {a : Fin (m + 1) → ℝ × ℝ} (ha : a ∈ sortedSet hole m) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, AffineMap.lineMap a (baseCoord m) ε ∈ sortedSet hole m ∧
      Spread (fun i => (AffineMap.lineMap a (baseCoord m) ε i).1) ∧
      Spread (fun i => (AffineMap.lineMap a (baseCoord m) ε i).2) := by
  have hne : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p : Fin (m + 1) × Fin (m + 1), p.1 ≠ p.2 →
      (AffineMap.lineMap a (baseCoord m) ε p.1).2 ≠
        (AffineMap.lineMap a (baseCoord m) ε p.2).2 := by
    refine eventually_all.2 fun p => ?_
    by_cases hp : p.1 = p.2
    · exact Eventually.of_forall fun ε h => absurd hp h
    by_cases he : (a p.1).2 = (a p.2).2
    · filter_upwards [self_mem_nhdsWithin] with ε hε _ h
      have hd : diag m p.1 ≠ diag m p.2 := strictMono_diag.injective.ne hp
      simp only [AffineMap.lineMap_apply_module, Pi.add_apply, Pi.smul_apply, Prod.snd_add,
        Prod.smul_snd, smul_eq_mul, he, add_right_inj] at h
      exact hd (mul_left_cancel₀ (ne_of_gt hε) h)
    · have hc : Continuous fun ε : ℝ => (AffineMap.lineMap a (baseCoord m) ε p.1).2 -
          (AffineMap.lineMap a (baseCoord m) ε p.2).2 := by
        simp only [AffineMap.lineMap_apply_module]
        fun_prop
      refine Eventually.filter_mono nhdsWithin_le_nhds ?_
      filter_upwards [(hc.continuousAt (x := (0 : ℝ))).eventually_ne
        (show _ ≠ (0 : ℝ) by simpa using sub_ne_zero.2 he)] with ε hε _ h
      exact hε (sub_eq_zero.2 h)
  have h1 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < 1 :=
    Eventually.filter_mono nhdsWithin_le_nhds (eventually_lt_nhds one_pos)
  filter_upwards [hne, h1, self_mem_nhdsWithin] with ε hinj hlt hpos
  rw [Set.mem_Ioi] at hpos
  set g := AffineMap.lineMap a (baseCoord m) ε
  have hg : g ∈ sortedSet hole m := by
    refine convex_sortedSet.segment_subset ha baseCoord_mem ?_
    rw [segment_eq_image_lineMap]
    exact ⟨ε, ⟨hpos.le, hlt.le⟩, rfl⟩
  have hb := fun i => baseCoord_mem_Ioo (m := m) i
  have hgi : ∀ i, g i = ((1 - ε) * (a i).1 + ε * (baseCoord m i).1,
      (1 - ε) * (a i).2 + ε * (baseCoord m i).2) := fun i => by
    simp [g, AffineMap.lineMap_apply_module, Prod.ext_iff]
  refine ⟨hg, spread_of_mem_Ioo (fun i => ⟨?_, (hg.1.mem_x i).2⟩) ?_,
    spread_of_mem_Ioo (fun i => ⟨?_, (hg.1.mem_y i).2⟩)
      fun i j h => by_contra fun hij => hinj (i, j) hij h⟩
  · rw [hgi]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (ha.1.mem_x i).1)
      (mul_pos hpos (hb i).1)
  · refine StrictMono.injective fun i j hij => ?_
    show (g i).1 < (g j).1
    have hle : (a i).1 ≤ (a j).1 := by
      rcases ha.2 i j hij with h | h
      exacts [h.le, h.1.le]
    rw [hgi, hgi]
    exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hle (by linarith))
      (mul_lt_mul_of_pos_left (baseCoord_lt hij) hpos)
  · rw [hgi]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (ha.1.mem_y i).1)
      (mul_pos hpos (show 0 < (baseCoord m i).2 from (hb i).1))

/-- Coordinates arbitrarily near given ones with both families spread out, reached by a trivial
motion. -/
theorem exists_near_spread {b : Fin (m + 1) → ℝ × ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hball : ∀ v ∈ Metric.ball b δ, Admissible hole v) :
    ∃ g ∈ Metric.ball b δ, cls hole b g = 1 ∧ Spread (fun i => (g i).1) ∧
      Spread fun i => (g i).2 := by
  have hb := hball b (Metric.mem_ball_self hδ)
  set S := forget (place b hb)
  set b' := sortedCoord S
  have hb' : b' ∈ sortedSet hole m := sortedCoord_mem S
  obtain ⟨τ, p, q, hpq⟩ := exists_shift hb'.1.admissible hb (forget_place_sortedCoord S)
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0, AffineMap.lineMap b' (baseCoord m) ε ∈ Metric.ball b' δ :=
    (((AffineMap.lineMap_continuous (R := ℝ) (p := b') (q := baseCoord m))).tendsto' 0 b'
      (by simp)).eventually (Metric.ball_mem_nhds b' hδ) |>.filter_mono nhdsWithin_le_nhds
  obtain ⟨ε, hε, hs, hx, hy⟩ := (hev.and (eventually_spread hb')).exists
  set g' := AffineMap.lineMap b' (baseCoord m) ε
  let g : Fin (m + 1) → ℝ × ℝ := fun i => ((g' (τ i)).1 + p i, (g' (τ i)).2 + q i)
  have hg : g ∈ Metric.ball b δ := by
    rw [Metric.mem_ball, dist_pi_lt_iff hδ] at hε ⊢
    intro i
    refine lt_of_eq_of_lt ?_ (hε (τ i))
    rw [hpq i]
    simp [g, Prod.dist_eq, Real.dist_eq]
  refine ⟨g, hg, ?_, ⟨fun i => ?_, fun i j e => τ.injective (hx.2 ?_)⟩,
    ⟨fun i => ?_, fun i j e => τ.injective (hy.2 ?_)⟩⟩
  · rw [← cls_eq_of_shift (fun v hv => admissible_of_mem_sortedSet v
      (convex_sortedSet.segment_subset hb' hs hv)) τ p q hpq fun _ => rfl]
    exact cls_sorted hb' hs
  · simpa [g] using hx.1 (τ i)
  · simpa [g] using e
  · simpa [g] using hy.1 (τ i)
  · simpa [g] using e

/-- A straight motion inside a ball of admissible coordinates, from its centre, is standard. -/
theorem cls_mem_of_forall_mem_ball {a b : Fin (m + 1) → ℝ × ℝ} {δ : ℝ}
    (hball : ∀ v ∈ Metric.ball a δ, Admissible hole v) (hb : b ∈ Metric.ball a δ) :
    cls hole a b ∈ standardSubgroup hole m := by
  have hδ : 0 < δ := Metric.pos_of_mem_ball hb
  obtain ⟨g, hg, hag, hgx, hgy⟩ := exists_near_spread hδ hball
  obtain ⟨δ', hδ', hsub⟩ := Metric.isOpen_iff.1 Metric.isOpen_ball b hb
  obtain ⟨g', hg'', hbg, hgx', -⟩ := exists_near_spread hδ' fun v hv => hball v (hsub hv)
  have hg' := hsub hg''
  set c := pts (fun i => (g' i).1) (fun i => (g i).2)
  have hc : c ∈ Metric.ball a δ := by
    rw [Metric.mem_ball, dist_pi_lt_iff hδ] at hg hg' ⊢
    intro i
    have h1 := hg i
    have h2 := hg' i
    rw [Prod.dist_eq, max_lt_iff] at h1 h2 ⊢
    exact ⟨h2.1, h1.2⟩
  have ha := Metric.mem_ball_self (x := a) hδ
  have hconv := convex_ball (E := Fin (m + 1) → ℝ × ℝ) a δ
  have hgb : cls hole g' b = 1 := by
    rw [cls_inv (fun v hv => hball v (hconv.segment_subset hb hg' hv)), hbg, inv_one]
  rw [cls_trans hball hconv ha hg' hb, cls_trans hball hconv ha hg hg',
    cls_trans hball hconv hg hc hg', hag, hgb, one_mul, mul_one]
  exact mul_mem (cls_mem_of_fst_eq (by exact hgx') fun _ => rfl)
    (cls_mem_of_snd_eq hgy (fun _ => rfl) hgx (by exact hgx'))

/-- The coordinates of a configuration near those of another one are admissible. -/
theorem admissible_nearCoord (f g : Ordered hole m) :
    Admissible hole (nearCoord (turned f) (turned g)) := by
  have e : ∀ i, EllipticBraid.torusPoint (unturn (nearCoord (turned f) (turned g)) i) =
      (g.1 i).1 := fun i => by
    simp [EllipticBraid.torusPoint, unturn, nearCoord, coord, dispVec, turned]
  exact ⟨fun hp i => by rw [e]; exact (g.1 i).2 hp,
    fun i j h => g.2 (Subtype.ext (by rw [← e, ← e]; exact h))⟩

/-- The coordinates of a configuration near those of another one give the configuration. -/
theorem place_nearCoord (f g : Ordered hole m)
    (h : Admissible hole (nearCoord (turned f) (turned g))) :
    place (nearCoord (turned f) (turned g)) h = g := by
  refine turned_inj (funext fun i => ?_)
  rw [turned_place]
  simp [nearCoord, coord, dispVec, turned]

/-- The coordinates of a configuration near those of another one depend continuously on it while
the displacements are small. -/
theorem continuousAt_nearCoord (f g : Ordered hole m)
    (hg : ∀ i, |(dispVec (turned f) (turned g) i).1| < 1 / 8 ∧
      |(dispVec (turned f) (turned g) i).2| < 1 / 8) :
    ContinuousAt (fun h : Ordered hole m => nearCoord (turned f) (turned h)) g := by
  have hd : ∀ x : UnitAddCircle, |disp₀ x| < 1 / 8 → ContinuousAt disp₀ x := fun x hx => by
    refine continuous_subtype_val.continuousAt.comp
      (AddCircle.continuousAt_equivIco 1 (-1 / 2) fun e => ?_)
    rw [e, disp₀_coe le_rfl (by norm_num)] at hx
    norm_num at hx
  have ht : ∀ i, ContinuousAt (fun h : Ordered hole m => turned h i) g := fun i =>
    ((continuous_apply i).comp continuous_turned).continuousAt
  refine continuousAt_pi.2 fun i => ?_
  have h1 : ContinuousAt (fun h : Ordered hole m => (turned h i).1 - (turned f i).1) g :=
    (ht i).fst.sub continuousAt_const
  have h2 : ContinuousAt (fun h : Ordered hole m => (turned h i).2 - (turned f i).2) g :=
    (ht i).snd.sub continuousAt_const
  have k1 : ContinuousAt (disp₀ ∘ fun h : Ordered hole m => (turned h i).1 - (turned f i).1) g :=
    ContinuousAt.comp_of_eq (hd _ (hg i).1) h1 rfl
  have k2 : ContinuousAt (disp₀ ∘ fun h : Ordered hole m => (turned h i).2 - (turned f i).2) g :=
    ContinuousAt.comp_of_eq (hd _ (hg i).2) h2 rfl
  exact (continuousAt_const.add k1).prodMk (continuousAt_const.add k2)

/-- The loops of short subpaths are standard. -/
theorem eventually_conn_subpath_mem {x y : Unordered hole m} (p : Path x y) (t : I) :
    ∀ᶠ s in 𝓝 t, conn (p.subpath t s) ∈ standardSubgroup hole m := by
  set f := numbering (p t)
  obtain ⟨U, hU, hinj⟩ := exists_injOn_forget f
  have hsmall : {g : Ordered hole m | ∀ i, |(dispVec (turned f) (turned g) i).1| < 1 / 8 ∧
      |(dispVec (turned f) (turned g) i).2| < 1 / 8} ∈ 𝓝 f :=
    continuous_turned.continuousAt.eventually (eventually_dispVec_small (turned f))
  set V := interior (U ∩ {g : Ordered hole m | ∀ i, |(dispVec (turned f) (turned g) i).1| < 1 / 8 ∧
    |(dispVec (turned f) (turned g) i).2| < 1 / 8})
  have hfV : f ∈ V := mem_interior_iff_mem_nhds.2 (inter_mem hU hsmall)
  have hVinj : Set.InjOn forget V := hinj.mono (interior_subset.trans Set.inter_subset_left)
  have : Nonempty (Ordered hole m) := ⟨f⟩
  let Γ : I → Ordered hole m := fun u => Function.invFunOn forget V (p u)
  set W := p ⁻¹' (forget '' V)
  have hW : IsOpen W := (isOpenMap_forget _ isOpen_interior).preimage p.continuous
  have htW : t ∈ W := ⟨f, hfV, forget_numbering _⟩
  have hΓ : ∀ u ∈ W, Γ u ∈ V ∧ forget (Γ u) = p u := fun u hu =>
    ⟨Function.invFunOn_mem hu, Function.invFunOn_eq hu⟩
  have hemb : IsOpenEmbedding fun g : V => forget g.1 :=
    .of_continuous_injective_isOpenMap (continuous_forget.comp continuous_subtype_val)
      (fun g h e => Subtype.ext (hVinj g.2 h.2 e))
      (isOpenMap_forget.comp isOpen_interior.isOpenMap_subtype_val)
  have hΓc : Continuous fun u : W => (⟨Γ u.1, (hΓ u.1 u.2).1⟩ : V) := by
    rw [hemb.isEmbedding.isInducing.continuous_iff]
    exact (p.continuous.comp continuous_subtype_val).congr fun u => ((hΓ u.1 u.2).2).symm
  let v : I → Fin (m + 1) → ℝ × ℝ := fun u => nearCoord (turned f) (turned (Γ u))
  have hv : ContinuousOn v W := by
    rw [continuousOn_iff_continuous_domRestrict, continuous_iff_continuousAt]
    intro u
    exact (continuousAt_nearCoord f _ (interior_subset (hΓ u.1 u.2).1).2).comp
      (f := fun u : W => Γ u.1) ((continuous_subtype_val.comp hΓc).continuousAt)
  have hvt : v t = coord (turned f) := by
    have : Γ t = f :=
      hVinj (hΓ t htW).1 hfV ((hΓ t htW).2.trans (forget_numbering (p t)).symm)
    simp [v, this]
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 isOpen_admissible (v t)
    (admissible_nearCoord f (Γ t))
  have hnear : W ∩ v ⁻¹' Metric.ball (v t) δ ∈ 𝓝 t :=
    inter_mem (hW.mem_nhds htW)
      ((hv.continuousAt (hW.mem_nhds htW)).preimage_mem_nhds (Metric.ball_mem_nhds _ hδ))
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.1 hnear
  filter_upwards [Metric.ball_mem_nhds t hr] with s hs
  have hI : ∀ u ∈ Set.uIcc t s, u ∈ W ∧ v u ∈ Metric.ball (v t) δ := fun u hu => by
    refine hsub ?_
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt] at hs ⊢
    rcases Set.mem_uIcc.1 hu with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rw [← Subtype.coe_le_coe] at h1 h2 <;> constructor <;> linarith
  rw [conn_subpath_eq_cls (fun w hw => hball hw) (convex_ball _ δ) p t s v
    (hv.mono fun u hu => (hI u hu).1) (fun u hu => (hI u hu).2) fun u hu h => ?_]
  · exact cls_mem_of_forall_mem_ball (fun w hw => hball hw) (hI s Set.right_mem_uIcc).2
  · rw [place_nearCoord f (Γ u) h, (hΓ u (hI u hu).1).2]

/-- The loop of every path is standard. -/
theorem conn_mem {x y : Unordered hole m} (p : Path x y) : conn p ∈ standardSubgroup hole m := by
  set S := {t : I | conn (p.subpath 0 t) ∈ standardSubgroup hole m}
  have h : ∀ t, ∀ᶠ s in 𝓝 t, (s ∈ S ↔ t ∈ S) := fun t => by
    filter_upwards [eventually_conn_subpath_mem p t] with s hs
    show conn (p.subpath 0 s) ∈ standardSubgroup hole m ↔ _
    rw [conn_subpath_trans p 0 t s]
    exact Subgroup.mul_mem_cancel_left _ hs
  have hclopen : IsClopen S :=
    ⟨isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun t ht =>
      (h t).mono fun s hs hsS => ht (hs.1 hsS)),
      isOpen_iff_mem_nhds.2 fun t ht => (h t).mono fun s hs => hs.2 ht⟩
  have h0 : (0 : I) ∈ S := by
    show conn (p.subpath 0 0) ∈ standardSubgroup hole m
    rw [Path.subpath_self, conn_refl]
    exact one_mem _
  rw [← conn_subpath_zero_one]
  exact (hclopen.eq_univ ⟨0, h0⟩).symm.subset (Set.mem_univ (1 : I))

end PuncturedTorusBraid

open PuncturedTorusBraid in
/-- The exchanges and the two loops of the last point generate the braid group of the torus, closed
or punctured. -/
theorem EllipticBraid.closure_standard_generators {hole : Prop} (n : ℕ) :
    Subgroup.closure (Set.range (EllipticBraid.exchange hole (n := n + 1)) ∪
      {EllipticBraid.horizontalLoop hole (Fin.last n),
        EllipticBraid.verticalLoop hole (Fin.last n)}) = ⊤ := by
  refine eq_top_iff.2 fun g _ => ?_
  obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath g)
  have hg : g = conn p := by
    rw [conn_loop, hp]
  rw [hg]
  exact conn_mem p
