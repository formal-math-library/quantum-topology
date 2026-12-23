import Canon.CobordismSingularities.Structured.Proofs.Extend.Flatten.Correction
import Canon.CobordismSingularities.Structured.Proofs.Extend.PushBand

/-!
# The corrections near the walls and along maps of simplices

Near the wall of the pushed coordinate the correction is the identity, so exact bands there stay;
near a wall of a smaller codimension it is the correction of the stratum of that codimension; and
it commutes with maps of extended simplices.

## Main results

* `CobordismSingularities.Extend.exists_correctVec_eq_self`: near the pushed wall.
* `CobordismSingularities.Extend.exists_correctVec_shallow`: near a shallower wall.
* `CobordismSingularities.Extend.correctedStrata_spatial`: naturality in the simplex.
-/

open Bundle Filter Function HigherBord Set Topology
open scoped ContDiff

noncomputable section

namespace CobordismSingularities.Extend

variable {n k m l l' : ℕ} {K : Fin n → ℕ}

/-- Finitely many positive continuous functions have a positive continuous lower bound. -/
theorem exists_pos_le {ι T : Type} [Finite ι] [TopologicalSpace T] {S : Set T} {f : ι → T → ℝ}
    (hc : ∀ i, ContinuousOn (f i) S) (hpos : ∀ i, ∀ t ∈ S, 0 < f i t) :
    ∃ ε : T → ℝ, ContinuousOn ε S ∧ (∀ t ∈ S, 0 < ε t) ∧ ∀ i t, ε t ≤ f i t := by
  have := Fintype.ofFinite ι
  refine ⟨fun t => Finset.univ.inf' Finset.univ_nonempty fun o : Option ι =>
    o.elim 1 fun i => f i t, ContinuousOn.finset_inf'_apply _ fun o _ => ?_, fun t ht => ?_,
    fun i t => Finset.inf'_le (fun o : Option ι => o.elim 1 fun i => f i t)
      (Finset.mem_univ (some i))⟩
  · cases o with
    | none => exact continuousOn_const
    | some i => exact hc i
  · refine (Finset.lt_inf'_iff _).2 fun o _ => ?_
    cases o with
    | none => exact one_pos
    | some i => exact hpos i t ht

variable {X : SingularityShape n k} {p : X.toStructured.Tuple m K l} {i₀ : Fin k} {A W : ℝ}
  {d : ExtSimplex l → ℝ} {j : Fin ((i₀ : ℕ) + 1)} {β : Fin m}

/-- **Near the pushed wall the correction is the identity.** -/
theorem exists_correctVec_eq_self (h : IsCorrectable p i₀ A W d) (j : Fin ((i₀ : ℕ) + 1))
    (β : Fin m) : ∃ ε : (Fin n → ℝ) × ExtSimplex l → ℝ, ContinuousOn ε (boxFamily p.intervals) ∧
      (∀ t ∈ boxFamily p.intervals, 0 < ε t) ∧
      ∀ y ∈ cornerVectors p j β, y.1.1 (radialCoord k i₀) < ε y.1.2 →
        correctVec p i₀ A W d j β y = y := by
  obtain ⟨εc, hcc, hcpos, hcol⟩ := p.2.2.2.2.1 i₀ j β
  choose εn hnc hnpos hnest using fun i : {i : Fin k // i₀ < i} =>
    h.flat.nested_below i.1 ⟨i₀, i.2⟩ i.2 (Nat.lt_succ_self _) j β
  obtain ⟨ε, hc, hpos, hle⟩ := exists_pos_le (f := εn) hnc hnpos
  refine ⟨fun t => min W (min (εc t) (ε t)), continuousOn_const.inf (hcc.inf hc),
    fun t ht => lt_min h.depth.pos (lt_min (hcpos t ht) (hpos t ht)), fun y hy hlt => ?_⟩
  by_cases hex : ∃ i, i₀ < i ∧ y.1.1 (radialCoord k i) < A
  swap
  · exact correctVec_of_not_exists hex
  obtain ⟨i, hi, hiA⟩ := hex
  obtain ⟨z, hz, rfl⟩ := hy
  obtain ⟨hW, hlt'⟩ := lt_min_iff.1 hlt
  obtain ⟨hεc, hε⟩ := lt_min_iff.1 hlt'
  obtain ⟨zS, hS, eS, heS, e', a, a', b, b', hb, hyS, hmem, ha, ha1, ha', hra', ht, he', hv⟩ :=
    exists_corner (i' := ⟨i₀, hi⟩) (j := j) h.flat hi hcol hz hiA hεc
  have ha'1 : a' < εn ⟨i, hi⟩ zS.1.1.2 := by
    rw [ht, hra']
    exact hε.trans_le (hle ⟨i, hi⟩ _)
  obtain ⟨hq, heq⟩ := nested_band (i' := ⟨i₀, hi⟩) h.isLink (hnest ⟨i, hi⟩) hS heS hb hyS hmem
    ha ha1 ha' ha'1 he' b'
  have hval : (cornerPoint i i₀ a' b' eS.1.1 e').1 (radialCoord i i₀) = a' := by
    have h0 := (eq_zero_of_mem_link (j := Fin.succ ⟨i₀, hi⟩) h.isLink heS (r := radialCoord i i₀)
      (_root_.CobordismSingularities.radialCoord_notMem_stratumCoords hi (Nat.lt_succ_self _))).1
    simp [cornerPoint, productPoint, h0, linkEmb_eq_zero (linkCoord_ne_radialCoord
      (show (i₀ : ℕ) < i from hi))]
  have hy' : z.1 = bandVector p i (j.castLE (Nat.succ_le_succ hi.le)) β
      (zS.1, cornerPoint i i₀ a' b' eS.1.1 e') a b := hv.trans heq
  rw [hy', correctVec_bandVector h hi hq ha ha1]
  dsimp only
  rw [hval, correctScale_of_le h.depth.pos (h.depth.mem _) (hra' ▸ hW.le), correctLink_one]

/-- An exact band at the pushed wall stays one after the correction. -/
theorem exists_isExactBand_correctedStrata (h : IsCorrectable p i₀ A W d)
    {ε₁ : (Fin n → ℝ) × ExtSimplex l → ℝ} (hc : ContinuousOn ε₁ (boxFamily p.intervals))
    (hpos : ∀ t ∈ boxFamily p.intervals, 0 < ε₁ t)
    (hband : IsExactBand (radialCoord k i₀) ε₁
      (p.strata (j.castLE (Nat.succ_le_succ i₀.isLt.le)) β)) :
    ∃ ε : (Fin n → ℝ) × ExtSimplex l → ℝ, ContinuousOn ε (boxFamily p.intervals) ∧
      (∀ t ∈ boxFamily p.intervals, 0 < ε t) ∧
      IsExactBand (radialCoord k i₀) ε (correctedStrata p i₀ A W d j β) ∧
      ∀ z, z.1.1.1 (radialCoord k i₀) < ε z.1.1.2 →
        (z ∈ correctedStrata p i₀ A W d j β ↔
          z ∈ p.strata (j.castLE (Nat.succ_le_succ i₀.isLt.le)) β) := by
  obtain ⟨ε₂, hc₂, hpos₂, hid⟩ := exists_correctVec_eq_self h j β
  refine ⟨fun t => min (ε₁ t) (ε₂ t), hc.inf hc₂, fun t ht => lt_min (hpos t ht) (hpos₂ t ht),
    ?_⟩
  have hiff : ∀ z, z.1.1.1 (radialCoord k i₀) < min (ε₁ z.1.1.2) (ε₂ z.1.1.2) →
      (z ∈ correctedStrata p i₀ A W d j β ↔
        z ∈ p.strata (j.castLE (Nat.succ_le_succ i₀.isLt.le)) β) := fun z hz => by
    refine ⟨fun hz' => ?_, fun hz' => ⟨⟨z, hz', rfl⟩, ?_⟩⟩
    · simpa only [hid z.1 hz'.1 (hz.trans_le (min_le_right _ _))] using hz'.2
    · rw [hid z.1 ⟨z, hz', rfl⟩ (hz.trans_le (min_le_right _ _))]
      exact hz'
  refine ⟨fun z hlt => ?_, hiff⟩
  rw [hiff z hlt, hband z (hlt.trans_le (min_le_left _ _))]
  refine and_congr_right fun h0 => (hiff ((setPt _ 0 z.1.1, z.1.2), z.2) ?_).symm
  rw [setPt_apply, setPt_snd]
  exact lt_of_le_of_lt h0 hlt

/-- **Near a wall of a smaller codimension the correction is that of its stratum.** -/
theorem exists_correctVec_shallow (h : IsCorrectable p i₀ A W d) {i : Fin k} (hi : i < i₀)
    (j : Fin ((i : ℕ) + 1)) (β : Fin m) :
    ∃ ε : (Fin n → ℝ) × ExtSimplex l → ℝ, ContinuousOn ε (boxFamily p.intervals) ∧
      (∀ t ∈ boxFamily p.intervals, 0 < ε t) ∧
      ∀ q ∈ wallSource p i j β,
        (correctVec p i₀ A W d ⟨(i : ℕ) + 1, Nat.succ_lt_succ hi⟩ β q.1, q.2) ∈
            wallSource p i j β ∧
        ∀ a b : ℝ, 0 ≤ a → a < ε q.1.1.2 →
          correctVec p i₀ A W d (j.castLE (Nat.succ_le_succ hi.le)) β (bandVector p i j β q a b) =
            bandVector p i j β
              (correctVec p i₀ A W d ⟨(i : ℕ) + 1, Nat.succ_lt_succ hi⟩ β q.1, q.2) a b := by
  obtain ⟨εc, hcc, hcpos, hcol⟩ := p.2.2.2.2.1 i j β
  choose εn hnc hnpos hnest using fun i'' : {i'' : Fin k // i₀ < i''} =>
    h.flat.nested_below i''.1 ⟨i, hi.trans i''.2⟩ i''.2 (Nat.lt_succ_of_lt hi) j β
  obtain ⟨ε, hc, hpos, hle⟩ := exists_pos_le (f := εn) hnc hnpos
  refine ⟨fun t => min (εc t) (ε t), hcc.inf hc,
    fun t ht => lt_min (hcpos t ht) (hpos t ht), fun q hq => ?_⟩
  obtain ⟨zq, hzq, hq1, hv⟩ := mem_wallSource_iff.1 hq
  have hy₁ : q.1 ∈ cornerVectors p (⟨(i : ℕ) + 1, Nat.succ_lt_succ hi⟩ : Fin ((i₀ : ℕ) + 1)) β :=
    ⟨zq, hzq, hq1⟩
  obtain ⟨zc, hzc, hzc1⟩ := correctVec_mem h hy₁
  have hsame : (correctVec p i₀ A W d ⟨(i : ℕ) + 1, Nat.succ_lt_succ hi⟩ β q.1, q.2) ∈
      wallSource p i j β := by
    refine mem_wallSource_iff.2 ⟨zc, hzc, hzc1, ?_⟩
    rw [show zc.2.proj = zq.2.proj from (proj_eq (p.2.1 i.succ) β hzc hzq
      ((congrArg Prod.fst hzc1).trans ((correctVec_fst h hy₁).1.trans
        (congrArg Prod.fst hq1.symm))) :)]
    exact hv
  refine ⟨hsame, fun a b ha hlt => ?_⟩
  obtain ⟨hεc, hε⟩ := lt_min_iff.1 hlt
  have hcoord : ∀ i'' : Fin k, i₀ < i'' → (bandVector p i j β q a b).1.1 (radialCoord k i'') =
      q.1.1.1 (radialCoord k i'') := fun i'' hi'' => by
    have h1 : (i : ℕ) < i'' := hi.trans hi''
    have h2 := i''.isLt
    conv_rhs => rw [← (wallFun_proj hq).1, indicator_of_mem (show radialCoord k i'' ∈
      stratumCoords k ((i : ℕ) + 1) from Or.inl (by simp only [radialCoord]; omega))]
    exact update_of_ne (by simp only [radialCoord]; omega) _ _
  by_cases hex : ∃ i'', i₀ < i'' ∧ q.1.1.1 (radialCoord k i'') < A
  swap
  · rw [correctVec_of_not_exists hex, correctVec_of_not_exists]
    rintro ⟨i'', hi'', hlt''⟩
    exact hex ⟨i'', hi'', hcoord i'' hi'' ▸ hlt''⟩
  obtain ⟨i'', hi'', hA⟩ := hex
  have hii : (i : ℕ) < i'' := hi.trans hi''
  obtain ⟨w, hw⟩ := exists_mem_strata_bandVector (h.regular i j) hcol hq ha hεc b
  obtain ⟨zS, hS, eS, heS, e', a₁, a', b₁, b', hb, hyS, hmem, ha₁, ha₁A, ha', hra', ht, he',
      hv'⟩ := exists_corner (i' := ⟨i, hii⟩) (j := j) h.flat hi'' hcol hw
    ((hcoord i'' hi'').trans_lt hA) ((bandVector_radial _ _ _).1.trans_lt hεc)
  obtain rfl : a' = a := hra'.trans (bandVector_radial _ _ _).1
  obtain rfl : b' = b := (bandVector_radial _ _ _).2.symm.trans
    ((congrArg (fun v : FamilyVector n l => v.2.1 _) hv').symm.trans (bandVector_radial _ _ _).2)
  obtain rfl : q = (bandVector p i'' (Fin.succ ⟨i, hii⟩) β (zS.1, eS.1.1) a₁ b₁, e') := by
    rw [← bandSource_bandVector (a := a') (b := b') hq]
    exact (congrArg (bandSource p i j β) hv').trans (bandSource_bandVector he')
  have ha'n : a' < εn ⟨i'', hi''⟩ zS.1.1.2 := hε.trans_le (hle ⟨i'', hi''⟩ _)
  obtain ⟨hqc, heq⟩ := nested_band (i' := ⟨i, hii⟩) h.isLink (hnest ⟨i'', hi''⟩) hS heS hb hyS hmem
    ha₁ ha₁A ha' ha'n he' b'
  -- the corrected stratum of the link
  set s := correctScale i₀ A W (d zS.1.1.2.2)
    (bandVector p i'' (Fin.succ ⟨i, hii⟩) β (zS.1, eS.1.1) a₁ b₁).1.1
    (eS.1.1.1 (radialCoord i'' i₀)) with hs
  have hyS' : (zS.1, correctLink (radialCoord i'' i₀) s eS.1.1) ∈
      wallSource p i'' (Fin.succ ⟨i, hii⟩) β :=
    correct_mem_wallSource (j := ⟨(i : ℕ) + 1, Nat.succ_lt_succ hi⟩) h hi'' (q := (zS.1, eS.1.1))
      hyS fun h4 => h.scale_eq_one _ _ _ h4
  have hCq : correctVec p i₀ A W d ⟨(i : ℕ) + 1, Nat.succ_lt_succ hi⟩ β
      (bandVector p i'' (Fin.succ ⟨i, hii⟩) β (zS.1, eS.1.1) a₁ b₁) =
        bandVector p i'' (Fin.succ ⟨i, hii⟩) β
          (zS.1, correctLink (radialCoord i'' i₀) s eS.1.1) a₁ b₁ :=
    correctVec_bandVector (j := ⟨(i : ℕ) + 1, Nat.succ_lt_succ hi⟩) h hi'' hyS ha₁ ha₁A b₁
  obtain ⟨zS₂, hS₂, e2, ⟨zE, hzE, hzE2⟩⟩ := mem_wallSource_iff.1 hyS'
  obtain rfl : zS₂ = zS := eq_of_fst_eq (p.2.1 _) β hS₂ hS e2
  obtain ⟨hzx, hzp⟩ := Prod.ext_iff.1 hzE2
  dsimp only at hzx hzp
  obtain ⟨v, hv2⟩ := (h.regular i'' (Fin.succ ⟨i, hii⟩)).full zE hzE b₁ zS₂.2 hzx.symm
  rw [hzp] at hv2
  have hmem' : (bandVector p i'' (Fin.succ ⟨i, hii⟩) β
      (zS₂.1, correctLink (radialCoord i'' i₀) s eS.1.1) a₁ b₁, v) ∈
        p.strata (Fin.castLE (Nat.succ_le_succ i''.isLt.le) (Fin.succ ⟨i, hii⟩)) β :=
    (h.flat.collared i'' hi'' _ β _ ((bandVector_radial _ _ _).1.trans_lt ha₁A)).2
      ⟨zS₂, hS, _, hv2, _, mem_walls_iff.2 ⟨hyS', rfl⟩, a₁, b₁, ha₁, rfl,
        congrArg Prod.fst (bandVector_eq hyS' _ _), congrArg Prod.snd (bandVector_eq hyS' _ _),
        rfl⟩
  dsimp only at hsame ⊢
  rw [hCq] at hsame ⊢
  obtain ⟨-, heq'⟩ := nested_band (i' := ⟨i, hii⟩) h.isLink (hnest ⟨i'', hi''⟩) hS hv2
    (eS := (((correctLink (radialCoord i'' i₀) s eS.1.1), (b₁, zS₂.2)), v)) rfl hyS' hmem'
    ha₁ ha₁A ha' ha'n hsame b'
  refine Eq.trans ?_ heq'.symm
  rw [show bandVector p i j β _ a' b' = _ from heq]
  refine (correctVec_bandVector (j := j.castLE (Nat.succ_le_succ hi.le)) h hi'' hqc ha₁ ha₁A
    b₁).trans ?_
  refine congrArg (fun e => bandVector p i'' _ β (zS₂.1, e) a₁ b₁) ?_
  have hne : radialCoord i'' i₀ ≠ radialCoord i'' i := by
    have : (i₀ : ℕ) < i'' := hi''
    have : (i : ℕ) < i₀ := hi
    simp only [radialCoord]
    omega
  have hnot : ∀ c, linkCoord i'' i c ≠ radialCoord i'' i₀ := fun c => by
    have : (i₀ : ℕ) < i'' := hi''
    have : (i : ℕ) < i₀ := hi
    rcases lt_or_ge c (i : ℕ) with hc | hc
    · rw [linkCoord_of_lt hc]; simp only [radialCoord]; omega
    · rw [linkCoord_of_le hc]; simp only [radialCoord]; omega
  obtain ⟨hpt, hvec⟩ := correctLink_cornerPoint_shallow (a := a') (b := b') (s := s)
    (eS := eS.1.1) (e := e') hne hnot
  refine Eq.trans ?_ hvec
  refine congrArg (fun x => correctLink _ x _) ?_
  dsimp only
  rw [hpt, hs]
  refine correctScale_congr fun i₁ hi₁ => ?_
  exact (congrArg (fun v : FamilyVector n l => v.1.1 (radialCoord k i₁)) heq).symm.trans
    (hcoord i₁ hi₁)

/-- Flatness from a codimension on is kept by maps of simplices. -/
theorem IsFlatAbove.spatial {c : ℕ} (h : IsFlatAbove p c A) (f : Fin (l' + 1) → Fin (l + 1)) :
    IsFlatAbove (p.spatial f) c A := by
  have hnest : ∀ (i : Fin k) (i' : Fin (i : ℕ)) (j : Fin ((i' : ℕ) + 1)) (β : Fin m)
      (ε : (Fin n → ℝ) × ExtSimplex l → ℝ), IsNestedWithin p i i' j β A ε →
      IsNestedWithin (p.spatial f) i i' j β A fun t => ε (t.1, ExtSimplex.map f t.2) :=
    fun i i' j β ε hε zS hS eS heS y e' q q' a a' b b' ha ha1 ha' ha'1 hv hy hq hq' =>
      hε (GraphInf.map f zS) hS eS heS y e' q q' a a' b b' ha ha1 ha' ha'1 hv hy hq hq'
  refine ⟨h.pos, fun i hi j β z hz => ?_, fun i i' hi j β => ?_, fun i i' hi hi' j β => ?_⟩
  · show z ∈ GraphInf.map f ⁻¹' p.strata _ β ↔ _
    exact (h.collared i hi j β (GraphInf.map f z) hz).trans
      (Set.ext_iff.1 (X.toStructured.coneGraph_preimage f i j _ _) z).symm
  · exact hnest i i' j β _ (h.nested i i' hi j β)
  · obtain ⟨ε, hc, hpos, hε⟩ := h.nested_below i i' hi hi' j β
    exact ⟨fun t => ε (t.1, ExtSimplex.map f t.2), hc.comp (continuous_fst.prodMk
      ((ExtSimplex.continuous_map f).comp continuous_snd)).continuousOn fun t ht => ht,
      fun t ht => hpos _ ht, hnest i i' j β _ hε⟩

/-- A correctable bordism stays one under maps of simplices. -/
theorem IsCorrectable.spatial (h : IsCorrectable p i₀ A W d) (f : Fin (l' + 1) → Fin (l + 1)) :
    IsCorrectable (p.spatial f) i₀ A W fun s => d (ExtSimplex.map f s) where
  length_le := h.length_le
  isLink := h.isLink
  flat := h.flat.spatial f
  depth := by
    obtain ⟨τ, hτ, hd⟩ := h.depth.exists_smooth
    exact ⟨h.depth.pos, fun s => h.depth.mem _, fun x => τ (ExtSimplex.pushforward f x),
      hτ.comp (ExtSimplex.pushforward f).contDiff, fun s => hd _⟩
  wide i hi β z hz := h.wide i hi β (GraphInf.map f z) hz

/-- The correction commutes with maps of simplices. -/
theorem correctVec_spatial (h : IsCorrectable p i₀ A W d) (f : Fin (l' + 1) → Fin (l + 1))
    {y : FamilyVector n l'} (hy : y ∈ cornerVectors (p.spatial f) j β) :
    (TotalInf.map f (correctVec (p.spatial f) i₀ A W (fun s => d (ExtSimplex.map f s)) j β y).1,
        (correctVec (p.spatial f) i₀ A W (fun s => d (ExtSimplex.map f s)) j β y).2) =
      correctVec p i₀ A W d j β (TotalInf.map f y.1, y.2) := by
  by_cases hex : ∃ i, i₀ < i ∧ y.1.1 (radialCoord k i) < A
  swap
  · rw [correctVec_of_not_exists hex, correctVec_of_not_exists]
    exact hex
  obtain ⟨i, hi, hlt⟩ := hex
  set jj := j.castLE (Nat.succ_le_succ hi.le)
  obtain ⟨q, hq, a, b, s, ha, ha1, -, -, -, hs, hyq, hq', hC⟩ :=
    exists_reading (h.spatial f) hy hi hlt
  have hmap : ∀ q ∈ wallSource (p.spatial f) i jj β, mapSource f q ∈ wallSource p i jj β ∧
      ∀ a b : ℝ, bandVector p i jj β (mapSource f q) a b =
        (TotalInf.map f (bandVector (p.spatial f) i jj β q a b).1,
          (bandVector (p.spatial f) i jj β q a b).2) := by
    intro q hq
    have hw : (q, wallFun (p.spatial f) i jj β q) ∈ (p.spatial f).walls i jj β :=
      mem_walls_iff.2 ⟨hq, rfl⟩
    obtain ⟨hm, he⟩ := mem_walls_iff.1 (show (mapSource f q, wallFun (p.spatial f) i jj β q) ∈
      p.walls i jj β from hw)
    refine ⟨hm, fun a b => ?_⟩
    rw [bandVector, wallImage, he]
    rfl
  obtain ⟨hm, he⟩ := hmap q hq
  obtain ⟨-, he'⟩ := hmap _ hq'
  rw [hC, ← he', hyq, ← he, correctVec_bandVector h hi hm ha ha1]
  refine congrArg (fun x => bandVector p i jj β ((mapSource f q).1, correctLink _ x q.2) a b) ?_
  rw [hs, he]
  have ht : y.1.2 = q.1.1.2 := by rw [hyq]; rfl
  rw [← hyq, ht]
  rfl

/-- **The corrected strata commute with maps of simplices.** -/
theorem correctedStrata_spatial (h : IsCorrectable p i₀ A W d) (f : Fin (l' + 1) → Fin (l + 1))
    (j : Fin ((i₀ : ℕ) + 1)) (β : Fin m) :
    correctedStrata (p.spatial f) i₀ A W (fun s => d (ExtSimplex.map f s)) j β =
      GraphInf.map f ⁻¹' correctedStrata p i₀ A W d j β := by
  ext z
  constructor
  · rintro ⟨hy, hz⟩
    obtain ⟨z', hz', he⟩ := id hy
    refine ⟨⟨GraphInf.map f z', hz', ?_⟩, ?_⟩
    · show (TotalInf.map f z'.1.1, z'.1.2) = (TotalInf.map f z.1.1, z.1.2)
      rw [he]
    · show (correctVec p i₀ A W d j β (TotalInf.map f z.1.1, z.1.2), z.2) ∈ _
      rw [← correctVec_spatial h f hy]
      exact hz
  · rintro ⟨⟨z', hz', he⟩, hz⟩
    have hy : z.1 ∈ cornerVectors (p.spatial f) j β := by
      refine ⟨(z.1, z'.2), ?_, rfl⟩
      show GraphInf.map f (z.1, z'.2) ∈ p.strata _ β
      rw [show GraphInf.map f (z.1, z'.2) = z' from Prod.ext he.symm rfl]
      exact hz'
    refine ⟨hy, ?_⟩
    show GraphInf.map f (correctVec (p.spatial f) i₀ A W _ j β z.1, z.2) ∈ p.strata _ β
    change (correctVec p i₀ A W d j β (TotalInf.map f z.1.1, z.1.2), z.2) ∈ _ at hz
    rw [← correctVec_spatial h f hy] at hz
    exact hz

end CobordismSingularities.Extend
