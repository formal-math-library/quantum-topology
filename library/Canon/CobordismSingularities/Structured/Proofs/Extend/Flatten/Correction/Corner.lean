import Canon.CobordismSingularities.Collar.Proofs.Coords
import Canon.CobordismSingularities.Structured.Proofs.Extend.Flatten.Correction.Link

/-!
# The correction at two deeper corners

Where two bands meet, a vector of a stratum comes from a vector near a corner of the link of the
greater codimension, and the corrections read in the two bands agree.

## Main results

* `CobordismSingularities.Extend.nested_band`: the two readings of a vector at a corner.
* `CobordismSingularities.Extend.exists_corner`: such a reading exists.
* `CobordismSingularities.Extend.correctAt_eq`: the corrections agree.
* `CobordismSingularities.Extend.correctVec_bandVector`: the correction in any band.
-/

open Bundle Function HigherBord Set

noncomputable section

namespace CobordismSingularities.Extend

variable {n k m l : ℕ} {K : Fin n → ℕ} {X : SingularityShape n k}
  {p : X.toStructured.Tuple m K l}

/-- **The two readings of a vector at a corner.** -/
theorem nested_band (hX : ∀ i x, X.IsLink i x) {i : Fin k} {i' : Fin (i : ℕ)}
    {j : Fin ((i' : ℕ) + 1)} {β : Fin m} {A : ℝ} {ε : (Fin n → ℝ) × ExtSimplex l → ℝ}
    (hn : IsNestedWithin p i i' j β A ε) {zS : X.toStructured.Graph i.succ l}
    (hS : zS ∈ p.strata i.succ β)
    {eS : (PointVector × (ℝ × (X.toStructured.bundle i.succ).Total)) ×
      (X.toStructured.bundle (i'.succ.castLE (Nat.succ_le_succ i.isLt.le))).Total}
    (heS : eS ∈ X.toStructured.link i i'.succ) {a a' b : ℝ} (hb : eS.1.2 = (b, zS.2))
    (hy : (zS.1, eS.1.1) ∈ wallSource p i i'.succ β)
    (hmem : (bandVector p i i'.succ β (zS.1, eS.1.1) a b, eS.2) ∈
      p.strata (i'.succ.castLE (Nat.succ_le_succ i.isLt.le)) β)
    (ha : 0 ≤ a) (ha1 : a < A) (ha' : 0 ≤ a') (ha'1 : a' < ε zS.1.1.2) {e' : PointVector}
    (he' : (bandVector p i i'.succ β (zS.1, eS.1.1) a b, e') ∈
      wallSource p (i'.castLE i.isLt.le) j β) (b' : ℝ) :
    (zS.1, cornerPoint i i' a' b' eS.1.1 e') ∈
        wallSource p i (j.castLE (Nat.succ_le_succ i'.isLt.le)) β ∧
      bandVector p (i'.castLE i.isLt.le) j β
          (bandVector p i i'.succ β (zS.1, eS.1.1) a b, e') a' b' =
        bandVector p i (j.castLE (Nat.succ_le_succ i'.isLt.le)) β
          (zS.1, cornerPoint i i' a' b' eS.1.1 e') a b := by
  obtain ⟨zy, hzy, e1, hv⟩ := mem_wallSource_iff.1 he'
  obtain rfl : zy = (bandVector p i i'.succ β (zS.1, eS.1.1) a b, eS.2) :=
    eq_of_fst_eq (p.2.1 _) β hzy hmem e1
  obtain ⟨y', hy'⟩ := exists_linkWall_of_isLinkFibre (j := j)
    (SingularityShape.isLinkFibre_toStructured hX i) eS heS e' hv
  rw [show eS.1.2.2.proj = zS.2.proj by rw [hb]] at hy'
  obtain ⟨-, -, -, -, -, -, hpt⟩ := id hy'
  obtain rfl : y' = productPoint i i' eS.1.1 e' := hpt
  have key := hn zS hS eS heS (wallFun p i i'.succ β (zS.1, eS.1.1)) e'
    (wallFun p (i'.castLE i.isLt.le) j β (bandVector p i i'.succ β (zS.1, eS.1.1) a b, e')) _
    a a' b b' ha ha1 ha' ha'1 hb (mem_walls_iff.2 ⟨hy, rfl⟩)
    (by
      have e := bandVector_eq hy a b
      rw [mem_walls_iff]
      rw [show ((((Pi.single (radialCoord k i) a + (wallFun p i i'.succ β (zS.1, eS.1.1)).1,
        zS.1.1.2), (Pi.single (radialCoord k i) b + (wallFun p i i'.succ β (zS.1, eS.1.1)).2,
          zS.1.2.2)), e') : FamilyVector n l × PointVector) =
            (bandVector p i i'.succ β (zS.1, eS.1.1) a b, e') from Prod.ext e.symm rfl]
      exact ⟨he', rfl⟩) hy'
  obtain ⟨hq, hval⟩ := mem_walls_iff.1 key
  have hq' : (zS.1, cornerPoint i i' a' b' eS.1.1 e') ∈
      wallSource p i (j.castLE (Nat.succ_le_succ i'.isLt.le)) β := hq
  refine ⟨hq', ?_⟩
  rw [bandVector_eq he', bandVector_eq hq']
  change wallFun p i _ β (zS.1, cornerPoint i i' a' b' eS.1.1 e') = _ at hval
  rw [hval]
  exact Prod.ext (Prod.ext (add_sub_cancel _ _).symm rfl)
    (Prod.ext (add_sub_cancel _ _).symm rfl)

/-- **A vector in two bands comes from one near a corner of the deeper link.** -/
theorem exists_corner {c : ℕ} {A : ℝ} (hflat : IsFlatAbove p c A) {i : Fin k} (hi : c ≤ i)
    {i' : Fin (i : ℕ)} {j : Fin ((i' : ℕ) + 1)} {β : Fin m}
    {ε : (Fin n → ℝ) × ExtSimplex l → ℝ}
    (hcol : X.toStructured.IsCollared (i'.castLE i.isLt.le) j ε
      (p.strata (i'.castLE i.isLt.le).succ β)
      (p.strata (j.castLE (Nat.succ_le_succ (i'.castLE i.isLt.le).isLt.le)) β)
      (p.walls (i'.castLE i.isLt.le) j β))
    {z : X.toStructured.Graph (j.castLE (Nat.succ_le_succ (i'.castLE i.isLt.le).isLt.le)) l}
    (hz : z ∈ p.strata (j.castLE (Nat.succ_le_succ (i'.castLE i.isLt.le).isLt.le)) β)
    (hlt : z.1.1.1 (radialCoord k i) < A) (hlt' : z.1.1.1 (radialCoord k i') < ε z.1.1.2) :
    ∃ zS ∈ p.strata i.succ β, ∃ eS ∈ X.toStructured.link i i'.succ, ∃ (e' : PointVector)
      (a a' b b' : ℝ), eS.1.2 = (b, zS.2) ∧ (zS.1, eS.1.1) ∈ wallSource p i i'.succ β ∧
        (bandVector p i i'.succ β (zS.1, eS.1.1) a b, eS.2) ∈
          p.strata (i'.succ.castLE (Nat.succ_le_succ i.isLt.le)) β ∧
        0 ≤ a ∧ a < A ∧ 0 ≤ a' ∧ a' = z.1.1.1 (radialCoord k i') ∧ zS.1.1.2 = z.1.1.2 ∧
        (bandVector p i i'.succ β (zS.1, eS.1.1) a b, e') ∈
          wallSource p (i'.castLE i.isLt.le) j β ∧
        z.1 = bandVector p (i'.castLE i.isLt.le) j β
          (bandVector p i i'.succ β (zS.1, eS.1.1) a b, e') a' b' := by
  obtain ⟨zS', hS', zE', -, a', b', hq', ha', hra', -, -, he'⟩ := exists_bandVector hcol hz hlt'
  have hne : radialCoord k i ≠ radialCoord k i' := by
    have := i.isLt; have := i'.isLt
    simp only [radialCoord]; omega
  have hr : z.1.1.1 (radialCoord k i) = zS'.1.1.1 (radialCoord k i) := by
    rw [he', ← (wallFun_proj hq').1, indicator_of_mem (show radialCoord k i ∈
      stratumCoords k (((i'.castLE i.isLt.le : Fin k) : ℕ) + 1) from Or.inl (by
        have := i.isLt; have := i'.isLt
        simp only [radialCoord, Fin.val_castLE]; omega))]
    exact update_of_ne hne _ _
  have ht : zS'.1.1.2 = z.1.1.2 := by rw [he']; rfl
  obtain ⟨zS, hS, eS, heS, a, b, hy, ha, hra, hb, hval, he⟩ :=
    exists_bandVector (j := i'.succ) (hflat.collared i hi i'.succ β) (z := zS') hS'
      (hr.symm.trans_lt hlt)
  have hmem : (bandVector p i i'.succ β (zS.1, eS.1.1) a b, eS.2) ∈
      p.strata (i'.succ.castLE (Nat.succ_le_succ i.isLt.le)) β := by
    rw [← he, hval]
    exact hS'
  refine ⟨zS, hS, eS, heS, zE'.1.1, a, a', b, b', hb, hy, hmem, ha, ?_, ha', hra', ?_, ?_, ?_⟩
  · rw [hra, ← hr]
    exact hlt
  · rw [← ht, he]
    rfl
  · rw [← he]
    exact hq'
  · rw [← he]
    exact he'

variable {i₀ : Fin k} {A W : ℝ} {d : ExtSimplex l → ℝ}

/-- The correction of a vector in a band, read in that band. -/
theorem correctAt_bandVector {i : Fin k} (hi : i₀ < i) {j : Fin ((i₀ : ℕ) + 1)} {β : Fin m}
    {q : FamilyVector n l × PointVector}
    (hq : q ∈ wallSource p i (j.castLE (Nat.succ_le_succ hi.le)) β) (a b : ℝ) :
    correctAt p i₀ A W d hi j β (bandVector p i (j.castLE (Nat.succ_le_succ hi.le)) β q a b) =
      bandVector p i (j.castLE (Nat.succ_le_succ hi.le)) β
        (q.1, correctLink (radialCoord i i₀) (correctScale i₀ A W (d q.1.1.2.2)
          (bandVector p i (j.castLE (Nat.succ_le_succ hi.le)) β q a b).1.1
          (q.2.1 (radialCoord i i₀))) q.2) a b := by
  simp only [correctAt, bandSource_bandVector hq, bandVector_radial]
  rfl

/-- The factor is one where the coordinate of the link is four widths or more. -/
theorem IsCorrectable.scale_eq_one (h : IsCorrectable p i₀ A W d) (s : ExtSimplex l) (y : ℕ → ℝ)
    (x : ℝ) (hx : 4 * W ≤ x) : correctScale i₀ A W (d s) y x = 1 :=
  correctScale_of_four_le h.depth.pos (h.depth.mem s).1 hx

/-- **The corrections read in two bands agree.** -/
theorem correctAt_eq (h : IsCorrectable p i₀ A W d) {i : Fin k} {i' : Fin (i : ℕ)}
    (hi : i₀ < i) (hi' : i₀ < i'.castLE i.isLt.le) {j : Fin ((i₀ : ℕ) + 1)} {β : Fin m}
    {z : X.toStructured.Graph (j.castLE (Nat.succ_le_succ i₀.isLt.le)) l}
    (hz : z ∈ p.strata (j.castLE (Nat.succ_le_succ i₀.isLt.le)) β)
    (hlt : z.1.1.1 (radialCoord k i) < A) (hlt' : z.1.1.1 (radialCoord k i') < A) :
    correctAt p i₀ A W d hi j β z.1 = correctAt p i₀ A W d hi' j β z.1 := by
  have hc : (i₀ : ℕ) + 1 ≤ i' := hi'
  have hii : (i₀ : ℕ) + 1 ≤ i := hi
  let j' : Fin ((i' : ℕ) + 1) := j.castLE (Nat.succ_le_succ hi'.le)
  obtain ⟨zS, hS, eS, heS, e', a, a', b, b', hb, hy, hmem, ha, ha1, ha', hra', ht, he', hv⟩ :=
    exists_corner (j := j') h.flat hii (h.flat.collared (i'.castLE i.isLt.le) hc j' β) hz hlt hlt'
  have hn := h.flat.nested i i' hc j' β
  have ha'1 : a' < A := hra' ▸ hlt'
  obtain ⟨hq, heq⟩ := nested_band h.isLink hn hS heS hb hy hmem ha ha1 ha' ha'1 he' b'
  set q' := bandVector p i i'.succ β (zS.1, eS.1.1) a b
  set s := correctScale i₀ A W (d q'.1.2.2) z.1.1.1 (e'.1 (radialCoord i' i₀)) with hs
  have hR : linkCoord i i' (radialCoord i' i₀) = radialCoord i i₀ :=
    Collar.linkCoord_radialCoord (show (i₀ : ℕ) < i' from hi') i'.isLt.le
  have hnot : linkCoord i i' (radialCoord i' i₀) ∉ stratumCoords i ((i' : ℕ) + 1) := by
    rw [hR]
    exact _root_.CobordismSingularities.radialCoord_notMem_stratumCoords hi
      (Nat.lt_succ_of_lt (show (i₀ : ℕ) < i' from hi'))
  obtain ⟨h1, h2⟩ := eq_zero_of_mem_link h.isLink heS hnot
  obtain ⟨hpt, hvec⟩ := correctLink_cornerPoint_deep (a := a') (b := b') (e := e') i'.isLt h1 h2 s
  have he'' : (q', correctLink (radialCoord i' i₀) s e') ∈
      wallSource p (i'.castLE i.isLt.le) j' β :=
    correct_mem_wallSource h hi' (q := (q', e')) he' fun h4 =>
      h.scale_eq_one _ _ _ h4
  obtain ⟨-, heq'⟩ := nested_band h.isLink hn hS heS hb hy hmem ha ha1 ha' ha'1 he'' b'
  have h3 : correctAt p i₀ A W d hi' j β z.1 =
      bandVector p (i'.castLE i.isLt.le) j' β (q', correctLink (radialCoord i' i₀) s e') a' b' := by
    rw [hs, hv]
    exact correctAt_bandVector hi' he' a' b'
  rw [h3, heq', hv, heq]
  refine (correctAt_bandVector hi hq a b).trans ?_
  refine congrArg (fun e => bandVector p i _ β (zS.1, e) a b) ?_
  rw [← hvec, ← hR]
  refine congrArg (fun x => correctLink _ x _) ?_
  dsimp only
  rw [hpt, hs, hv, heq]
  rfl

/-- **The correction in any band of a deeper wall.** -/
theorem correctVec_bandVector (h : IsCorrectable p i₀ A W d) {i : Fin k} (hi : i₀ < i)
    {j : Fin ((i₀ : ℕ) + 1)} {β : Fin m} {q : FamilyVector n l × PointVector}
    (hq : q ∈ wallSource p i (j.castLE (Nat.succ_le_succ hi.le)) β) {a : ℝ} (ha : 0 ≤ a)
    (ha1 : a < A) (b : ℝ) :
    correctVec p i₀ A W d j β (bandVector p i (j.castLE (Nat.succ_le_succ hi.le)) β q a b) =
      bandVector p i (j.castLE (Nat.succ_le_succ hi.le)) β
        (q.1, correctLink (radialCoord i i₀) (correctScale i₀ A W (d q.1.1.2.2)
          (bandVector p i (j.castLE (Nat.succ_le_succ hi.le)) β q a b).1.1
          (q.2.1 (radialCoord i i₀))) q.2) a b := by
  set v := bandVector p i (j.castLE (Nat.succ_le_succ hi.le)) β q a b
  obtain ⟨w, hw⟩ := exists_mem_strata_bandVector (h.regular i _)
    (h.flat.collared i hi (j.castLE (Nat.succ_le_succ hi.le)) β) hq ha ha1 b
  have hlt : v.1.1 (radialCoord k i) < A := (bandVector_radial _ _ _).1.trans_lt ha1
  have hex : ∃ i', i₀ < i' ∧ v.1.1 (radialCoord k i') < A := ⟨i, hi, hlt⟩
  obtain ⟨hi', hlt'⟩ := hex.choose_spec
  refine (dif_pos hex).trans (Eq.trans ?_ (correctAt_bandVector hi hq a b))
  rcases lt_trichotomy (hex.choose : ℕ) (i : ℕ) with hlt2 | heq | hgt
  · exact (correctAt_eq h (i' := ⟨hex.choose, hlt2⟩) hi hi' hw hlt hlt').symm
  · have : ∀ i'' (hi'' : i₀ < i''), i'' = i →
        correctAt p i₀ A W d hi'' j β v = correctAt p i₀ A W d hi j β v := by
      rintro _ _ rfl
      rfl
    exact this _ hi' (Fin.ext heq)
  · exact correctAt_eq h (i' := ⟨i, hgt⟩) hi' hi hw hlt' hlt

end CobordismSingularities.Extend
