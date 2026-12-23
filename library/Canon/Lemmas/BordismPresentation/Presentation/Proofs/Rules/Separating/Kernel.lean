/-
Maps supported on one side of a separating curve and trivial there are powers of the twist.
-/
import Canon.Bridge.Proofs.Surface.DehnLickorish.BandPush
import Canon.Bridge.Proofs.Surface.DehnLickorish.CappingKernel
import Canon.Bridge.Proofs.Surface.GenusTwo.TwistKernel
import Canon.Lemmas.FundamentalGroup.UnionGeneration

/-!
# The kernel on one side of a separating curve

On a surface of genus at least two let a curve which is not null-homotopic have the sides `A` and
`B`. A diffeomorphism that is the identity on `B` and near the curve and is homotopic to the
identity inside `A` has the class of a power of the twist about the curve: it conjugates the loops
of `A` by a loop commuting with the curve, hence by a power of the curve, and so does the twist
the loops of `B` thickened across the curve; these two sorts of loops generate.

## Main results

* `BordismPresentation.Separating.mapOfEq_eq_conj_of_mem`: a homotopy inside a set conjugates its
  loops by the track of the base point.
* `BordismPresentation.Separating.exists_homotopy_shift`: the shift round a band by `n` turns.
* `BordismPresentation.Separating.mk_mem_zpowers_twistClass`: the kernel.
-/

noncomputable section

open Set Function Filter Canon
open scoped Topology ContDiff Manifold unitInterval
open Path.Homotopic.Quotient renaming mk → qmk
open FundamentalGroup (fromPath)
open Canon.AxisPunctures (mapOfEq_eq_self)
open Surface.DehnLickorish (shiftFun shiftFun_apply bump bump_zero continuous_shiftFun
  isAnnularBand_parallel)

namespace BordismPresentation.Separating

/-- A map homotopic to the identity inside a set acts on the loops of the set by the conjugation
with the track of the base point. -/
theorem mapOfEq_eq_conj_of_mem {X : Type*} [TopologicalSpace X] {A : Set X} {g : C(X, X)}
    (K : C(I × A, A)) (hK0 : ∀ z, K (0, z) = z) (hK1 : ∀ z, (K (1, z) : X) = g z) {x : X}
    (hxA : x ∈ A) (hgx : g x = x) (q : Path x x) (hq : ∀ t, q t = K (t, ⟨x, hxA⟩))
    (p : Path x x) (hp : ∀ t, p t ∈ A) :
    FundamentalGroup.mapOfEq g hgx (fromPath (qmk p)) =
      fromPath (qmk q) * fromPath (qmk p) * (fromPath (qmk q))⁻¹ := by
  let x₀ : A := ⟨x, hxA⟩
  let gA : C(A, A) := ⟨fun z => K (1, z), K.continuous.comp (Continuous.prodMk_right 1)⟩
  have hKx : K (1, x₀) = x₀ := Subtype.ext ((hK1 x₀).trans hgx)
  let q₀ : Path x₀ x₀ :=
    { toFun := fun t => K (t, x₀)
      continuous_toFun := K.continuous.comp (Continuous.prodMk_left x₀)
      source' := hK0 x₀
      target' := hKx }
  let c : Path x₀ x₀ :=
    { toFun := fun t => ⟨p t, hp t⟩
      source' := Subtype.ext p.source
      target' := Subtype.ext p.target }
  let H : (ContinuousMap.id A).Homotopy gA :=
    { toFun := K, continuous_toFun := K.continuous
      map_zero_left := hK0, map_one_left := fun _ => rfl }
  let gc : Path x₀ x₀ := (c.map gA.continuous).cast hKx.symm hKx.symm
  have h := (Surface.PointPush.homotopic_trans_track H (q := q₀) (fun _ => rfl) c (gc := gc)
    fun _ => rfl).map (⟨Subtype.val, continuous_subtype_val⟩ : C(A, X))
  simp only [ContinuousMap.coe_mk, Path.map_trans] at h
  have h' := FundamentalGroup.fromPath_mk_eq_iff.2 h
  rw [FundamentalGroup.fromPath_mk_trans, FundamentalGroup.fromPath_mk_trans] at h'
  have hgc : FundamentalGroup.mapOfEq g hgx (fromPath (qmk p)) =
      fromPath (qmk (gc.map continuous_subtype_val)) := by
    rw [FundamentalGroup.mapOfEq_apply, ← Path.Homotopic.Quotient.mk_map,
      ← Path.Homotopic.Quotient.mk_cast]
    exact congrArg qmk (Path.ext (funext fun t => (hK1 (c t)).symm))
  have hc : c.map continuous_subtype_val = p := Path.ext rfl
  have hq₀ : q₀.map continuous_subtype_val = q := Path.ext (funext fun t => (hq t).symm)
  rw [hc, hq₀] at h'
  rw [hgc, eq_mul_inv_iff_mul_eq]
  exact h'.symm

section Shift

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [J.Boundaryless]
  {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace H X] [IsManifold J ∞ X]
  {e : ℝ × ℝ → X}

omit [FiniteDimensional ℝ E] [IsManifold J ∞ X] in
/-- The shift round a band by `n` turns is a homotopy from the identity to the twist by `n` along
the lower parallel band composed with the twist by `-n` along the upper one. -/
theorem exists_homotopy_shift (he : IsAnnularBand J e) (n : ℤ) :
    ∃ K : C(I × X, X), (∀ z, K (0, z) = z) ∧
      (∀ (t : I) u, K (t, e (u, 0)) = e (u + n * t, 0)) ∧
      ∀ z, K (1, z) = Band.twist (e ∘ Prod.map id fun s => s + -1) n
        (Band.twist (e ∘ Prod.map id fun s => s + 1) (-n) z) := by
  refine ⟨⟨fun p => shiftFun e (n * p.1) p.2, (continuous_shiftFun he).comp
    ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd)⟩,
    fun z => ?_, fun t u => ?_, fun z => ?_⟩
  · change shiftFun e (n * ((0 : I) : ℝ)) z = z
    by_cases hr : z ∈ range e
    · obtain ⟨q, rfl⟩ := hr
      simp [shiftFun_apply he]
    · exact extend_apply' _ _ _ hr
  · change shiftFun e (n * t) (e (u, 0)) = _
    rw [shiftFun_apply he, bump_zero, mul_one]
  · change shiftFun e (n * ((1 : I) : ℝ)) z = _
    have hval : ∀ (c : ℝ) (k : ℤ) (u s : ℝ),
        Band.twist (e ∘ Prod.map id fun s => s + c) k (e (u, s)) =
          e (u + k * Band.step (s - c), s) := fun c k u s => by
      have h := Band.twist_apply (isAnnularBand_parallel he c) k (u, s - c)
      simpa [Band.shear] using h
    by_cases hr : z ∈ range e
    · obtain ⟨⟨u, s⟩, rfl⟩ := hr
      rw [shiftFun_apply he, hval, hval]
      congr 2
      simp only [bump, sub_neg_eq_add, Set.Icc.coe_one, mul_one]
      push_cast
      ring
    · have hc : ∀ c : ℝ, z ∉ range (e ∘ Prod.map id fun s => s + c) := fun c h =>
        hr (range_comp_subset_range _ _ h)
      rw [Band.twist_of_notMem (hc _), Band.twist_of_notMem (hc _)]
      exact extend_apply' _ _ _ hr

end Shift

variable {S : ClosedOrientedManifold 2} {γ : SimpleClosedCurve (𝓡 2) S.carrier}

/-- **The kernel on one side.** On a surface of genus at least two let `A` and `B` be the sides of
a curve, not null-homotopic, in a band about it. A diffeomorphism which is the identity on `B` and
on the middle of the band and is homotopic to the identity inside `A` has the class of a power of
the twist about the curve. -/
theorem mk_mem_zpowers_twistClass {g : ℕ} (hg : 2 ≤ g) (hS : IsSurfaceOfType g 0 S.carrier)
    {b : ℝ × ℝ → S.carrier} (hb : IsAnnularBand (𝓡 2) b) (hcore : ∀ t, b (t, 0) = γ t)
    {A B : Set S.carrier} (hA : IsOpen A) (hB : IsOpen B) (hAB : Disjoint A B)
    (hcov : A ∪ B = γ.rangeᶜ) (hAc : IsConnected A) (hBc : IsConnected B)
    (hpos : ∀ q : ℝ × ℝ, 0 < q.2 → b q ∈ A) (hneg : ∀ q : ℝ × ℝ, q.2 < 0 → b q ∈ B)
    (hδ : fromPath (qmk (bandEdge hb 0)) ≠ 1)
    (f : markedDiffeomorphismGroup S.orientation (∅ : Set S.carrier))
    (hfb : ∀ q : ℝ × ℝ, |q.2| ≤ 1 → (f : S.carrier ≃ₜ S.carrier) (b q) = b q)
    (hfB : ∀ y ∈ B, (f : S.carrier ≃ₜ S.carrier) y = y)
    (K : C(I × A, A)) (hK0 : ∀ z, K (0, z) = z)
    (hK1 : ∀ z, (K (1, z) : S.carrier) = (f : S.carrier ≃ₜ S.carrier) z) :
    MappingClassGroup.mk S.orientation ∅ f ∈
      Subgroup.zpowers (Band.twistClass S.orientation hb 1) := by
  have := hS.connectedSpace
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S.carrier
  have hcard : homTwoCard S.carrier = 2 ^ (2 * g) := by
    obtain ⟨φ, -⟩ := StandardSurface.exists_diffeomorph_of_isSurfaceOfType S hS
    exact (homTwoCard_congr φ.toHomeomorph).trans (StandardSurface.homTwoCard_surface g)
  set x : S.carrier := b (0, 1 / 2)
  set δ : FundamentalGroup S.carrier x := fromPath (qmk (bandEdge hb (1 / 2))) with hδdef
  have hxA : x ∈ A := hpos _ (by norm_num)
  -- the curve is not trivial at any height
  have hδ1 : δ ≠ 1 := by
    intro h
    refine hδ ?_
    have h2 := bandEdge_trans_bandSeg hb 0 (1 / 2)
    rw [show qmk (bandEdge hb (1 / 2)) = Path.Homotopic.Quotient.refl _ from h,
      Path.Homotopic.Quotient.trans_refl] at h2
    have h3 := congrArg (fun z => z.trans (qmk (bandSeg hb 0 (1 / 2))).symm) h2
    simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.trans_refl] at h3
    exact h3
  -- the thickened side
  set V : Set S.carrier := B ∪ b '' (univ ×ˢ Ioo (-1) 1)
  have hVo : IsOpen V := hB.union
    (hb.isLocalDiffeomorph.isLocalHomeomorph.isOpenMap _ (isOpen_univ.prod isOpen_Ioo))
  have hxV : x ∈ V := .inr ⟨(0, 1 / 2), ⟨trivial, by norm_num⟩, rfl⟩
  have hVc : IsConnected V := hBc.union
    ⟨b (0, -1 / 2), hneg _ (by norm_num), (0, -1 / 2), ⟨trivial, by norm_num⟩, rfl⟩
    (hb.isConnected_image_prod (isConnected_Ioo (by norm_num)))
  have hfV : ∀ y ∈ V, (f : S.carrier ≃ₜ S.carrier) y = y := by
    rintro y (hy | ⟨q, ⟨-, hq⟩, rfl⟩)
    · exact hfB y hy
    · exact hfb q (abs_le.2 ⟨hq.1.le, hq.2.le⟩)
  have hUV : A ∪ V = univ := eq_univ_of_forall fun y => by
    by_cases hy : y ∈ γ.range
    · obtain ⟨t, rfl⟩ := hy
      exact .inr (.inr ⟨(t, 0), ⟨trivial, by norm_num⟩, hcore t⟩)
    · rcases (hcov.symm ▸ hy : y ∈ A ∪ B) with h | h
      exacts [.inl h, .inr (.inl h)]
  have hcoreA : ∀ t, b (t, 0) ∉ A := fun t h =>
    (hcov ▸ (.inl h) : b (t, 0) ∈ γ.rangeᶜ) ⟨t, (hcore t).symm⟩
  have hinter : A ∩ V = b '' (univ ×ˢ Ioo 0 1) := by
    refine subset_antisymm ?_ (image_subset_iff.2 fun q hq =>
      ⟨hpos q hq.2.1, .inr ⟨q, ⟨trivial, by linarith [hq.2.1], hq.2.2⟩, rfl⟩⟩)
    rintro _ ⟨hyA, hyB | ⟨q, ⟨-, hq⟩, rfl⟩⟩
    · exact absurd hyB (Set.disjoint_left.1 hAB hyA)
    · rcases lt_trichotomy q.2 0 with h | h | h
      · exact absurd (hneg q h) (Set.disjoint_left.1 hAB hyA)
      · exact absurd (show b (q.1, 0) ∈ A by rwa [← h]) (hcoreA q.1)
      · exact ⟨q, ⟨trivial, h, hq.2⟩, rfl⟩
  -- the map on the loops of the two parts
  let fm := (Canon.MappingClassGroup.toMap f)
  have hfx : fm x = x := hfV x hxV
  let q₀ : Path x x :=
    { toFun := fun t => K (t, ⟨x, hxA⟩)
      continuous_toFun := continuous_subtype_val.comp
        (K.continuous.comp (Continuous.prodMk_left _))
      source' := congrArg Subtype.val (hK0 _)
      target' := (hK1 _).trans hfx }
  have hfA : ∀ p : Path x x, (∀ t, p t ∈ A) → FundamentalGroup.mapOfEq fm hfx (fromPath (qmk p)) =
      fromPath (qmk q₀) * fromPath (qmk p) * (fromPath (qmk q₀))⁻¹ := fun p hp =>
    mapOfEq_eq_conj_of_mem K hK0 hK1 hxA hfx q₀ (fun _ => rfl) p hp
  have hedgeA : ∀ t, bandEdge hb (1 / 2) t ∈ A := fun t => hpos _ (by norm_num)
  have hedgeV : ∀ t, bandEdge hb (1 / 2) t ∈ V := fun t =>
    .inr ⟨((t : ℝ), 1 / 2), ⟨trivial, by norm_num⟩, rfl⟩
  have hfδ : FundamentalGroup.mapOfEq fm hfx δ = δ :=
    mapOfEq_eq_self fm hfx _ fun t => hfV _ (hedgeV t)
  have hcomm : Commute (fromPath (qmk q₀)) δ := by
    have h := hfA _ hedgeA
    rw [← hδdef, hfδ, eq_mul_inv_iff_mul_eq] at h
    exact h.symm
  obtain ⟨n, hn⟩ := (hb.parallel (1 / 2)).mem_zpowers_of_commute hg hcard
    (bandEdge hb (1 / 2)) (fun _ => rfl) hδ1 hcomm
  replace hn : δ ^ n = fromPath (qmk q₀) := hn
  -- the twist, seen as a shift on the thickened side
  have hσ : ContDiff ℝ ∞ fun s : ℝ => 2 * s + 1 / 2 :=
    (contDiff_const.mul contDiff_id).add contDiff_const
  have hσ' : ∀ y, 0 < deriv (fun s : ℝ => 2 * s + 1 / 2) y := fun y => by simp
  have hid : ∀ t : ℝ, 0 < deriv id t := fun t => by simp
  have he := Band.isAnnularBand_comp_prod hb (u := id) contDiff_id (fun _ => rfl) hid hσ hσ'
  set e := b ∘ Prod.map id fun s : ℝ => 2 * s + 1 / 2 with hedef
  have hlo := isAnnularBand_parallel he (-1)
  have hhi := isAnnularBand_parallel he 1
  have hclass : ∀ k, Band.twistClass S.orientation hb k = Band.twistClass S.orientation hlo k :=
    fun k => (Band.twistClass_comp_prod hb contDiff_id (fun _ => rfl) hid hσ hσ' he k).trans
      (Band.twistClass_comp_prod he contDiff_id (fun _ => rfl) hid
        (contDiff_id.add contDiff_const) (fun y => by simp) hlo k)
  have hfixhi : ∀ (k : ℤ), ∀ y ∈ V, Band.twist (e ∘ Prod.map id fun s => s + 1) k y = y :=
    fun k y hy => Band.twist_apply_of_forall_ne hhi k fun u s hs h => by
      have hpos' : 1 < 2 * (s + 1) + 1 / 2 := by linarith [(abs_lt.1 hs).1]
      have hyA : y ∈ A := h ▸ hpos _ (by simpa using by linarith)
      rcases hy with hyB | ⟨q, ⟨-, hq⟩, rfl⟩
      · exact Set.disjoint_left.1 hAB hyA hyB
      · have := (hb.injective_mod _ _ h).1
        simp only [Prod.map_apply, id_eq] at this
        linarith [hq.2]
  have hfixlo : ∀ (k : ℤ), ∀ y ∈ A, Band.twist (e ∘ Prod.map id fun s => s + -1) k y = y :=
    fun k y hy => Band.twist_apply_of_forall_ne hlo k fun u s hs h =>
      Set.disjoint_left.1 hAB hy (h ▸ hneg _ (by simpa using by linarith [(abs_lt.1 hs).2]))
  have hTx : Band.twistMap hlo n x = x := hfixlo n x hxA
  obtain ⟨L, hL0, hLe, hL1⟩ := exists_homotopy_shift he n
  have hex : e (0, 0) = x := by simp [e, x]
  have htrack : ∀ p : Path x x, (∀ t, p t ∈ V) →
      FundamentalGroup.mapOfEq (Band.twistMap hlo n) hTx (fromPath (qmk p)) =
        δ ^ n * fromPath (qmk p) * (δ ^ n)⁻¹ := by
    intro p hp
    have hb' : b ((0 : ℝ) + n, 1 / 2) = x := hb.apply_add_int 0 _ n
    let g : C(S.carrier, S.carrier) :=
      ⟨fun z => L (1, z), L.continuous.comp (Continuous.prodMk_right 1)⟩
    have hgx : g x = x := by
      show L (1, x) = x
      rw [← hex, hLe, hex]
      show b ((0 : ℝ) + n * ((1 : I) : ℝ), 2 * 0 + 1 / 2) = x
      simpa [x] using hb.apply_add_int 0 (1 / 2) n
    have hgT : FundamentalGroup.mapOfEq (Band.twistMap hlo n) hTx (fromPath (qmk p)) =
        FundamentalGroup.mapOfEq g hgx (fromPath (qmk p)) := by
      simp only [FundamentalGroup.mapOfEq_apply, ← Path.Homotopic.Quotient.mk_map,
        ← Path.Homotopic.Quotient.mk_cast]
      exact congrArg qmk (Path.ext (funext fun t => by
        show Band.twist _ n (p t) = L (1, p t)
        rw [hL1, hfixhi _ _ (hp t)]))
    have hpow : δ ^ n =
        fromPath (qmk (bandLink hb (q := (0, 1 / 2)) (q' := (0 + (n : ℝ), 1 / 2)) rfl hb')) := by
      rw [← Band.bandLoop_zpow hb (v := (0, 1 / 2)) rfl n hb', hδdef,
        show bandLoop hb (q := (0, 1 / 2)) (rfl : b (0, 1 / 2) = x) = bandEdge hb (1 / 2) from
          Path.ext (funext fun t => by simp [bandLoop])]
    rw [hgT, hpow]
    refine mapOfEq_eq_conj_of_mem (A := univ)
      ⟨fun z => ⟨L (z.1, z.2), trivial⟩, (L.continuous.comp (continuous_fst.prodMk
        (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩
      (fun z => Subtype.ext (hL0 z)) (fun z => rfl) trivial hgx _ (fun t => ?_) p fun _ => trivial
    refine Eq.trans ?_ ((congrArg (fun z => L (t, z)) hex.symm).trans (hLe t 0)).symm
    simp [bandLink, e, AffineMap.lineMap_apply_module, mul_comm, ← add_mul]
  -- the product is a conjugation
  set h := f * Band.twistDiffeo S.orientation hlo n with hhdef
  have hhx : (Canon.MappingClassGroup.toMap h) x = x := by
    show fm (Band.twistMap hlo n x) = x
    rw [hTx, hfx]
  have hall : FundamentalGroup.mapOfEq (Canon.MappingClassGroup.toMap h) hhx =
      (MulAut.conj (δ ^ n)).toMonoidHom := by
    have hcompo : ∀ c, FundamentalGroup.mapOfEq (Canon.MappingClassGroup.toMap h) hhx c =
        FundamentalGroup.mapOfEq fm hfx
          (FundamentalGroup.mapOfEq (Band.twistMap hlo n) hTx c) := fun c => by
      have hcomp : (Canon.MappingClassGroup.toMap h) = fm.comp (Band.twistMap hlo n) :=
        ContinuousMap.ext fun y => rfl
      simp only [hcomp]
      exact Surface.MapOfEq.mapOfEq_comp_self fm _ hfx hTx c
    refine MonoidHom.eq_of_eqOn_dense (s := (MonoidHom.eqLocus
      (FundamentalGroup.mapOfEq (Canon.MappingClassGroup.toMap h) hhx)
      (MulAut.conj (δ ^ n)).toMonoidHom : Set (FundamentalGroup S.carrier x))) ?_ fun _ hc => hc
    rw [Subgroup.closure_eq]
    refine FundamentalGroup.eq_top_of_isOpen_union hA hVo hUV
      (hA.isConnected_iff_isPathConnected.1 hAc) (hVo.isConnected_iff_isPathConnected.1 hVc)
      ((hA.inter hVo).isConnected_iff_isPathConnected.1
        (hinter ▸ hb.isConnected_image_prod (isConnected_Ioo (by norm_num)))) ⟨hxA, hxV⟩ _
      (fun p hp => ?_) fun p hp => ?_
    · show FundamentalGroup.mapOfEq (Canon.MappingClassGroup.toMap h) hhx (fromPath (qmk p)) = _
      rw [hcompo, mapOfEq_eq_self (Band.twistMap hlo n) hTx p fun t => hfixlo n _ (hp t),
        hfA p hp, ← hn]
      rfl
    · show FundamentalGroup.mapOfEq (Canon.MappingClassGroup.toMap h) hhx (fromPath (qmk p)) = _
      rw [hcompo, htrack p hp, map_mul, map_mul, map_inv, map_zpow, hfδ,
        mapOfEq_eq_self fm hfx p fun t => hfV _ (hp t)]
      rfl
  have h1 := Surface.GenusTwo.mk_eq_one_of_conj (by omega : 1 ≤ g) hS h hhx (δ ^ n)
    fun c => DFunLike.congr_fun hall c
  refine ⟨-n, ?_⟩
  rw [hhdef, map_mul, mul_eq_one_iff_eq_inv] at h1
  show Band.twistClass S.orientation hb 1 ^ (-n) = _
  rw [h1, ← Band.twistClass, ← hclass, Band.twistClass_eq_zpow hb n, zpow_neg]

end BordismPresentation.Separating
