/-
The Alexander trick in the star of a vertex of a labelled complex.
-/
import Canon.Lemmas.DecompositionSpace.BingWhitehead.Isotopy
import Canon.Lemmas.DefectTQFT.Bord.Rays

/-!
# Isotopies in the star of a vertex

A homeomorphism of a labelled complex that moves only points close to a vertex and keeps the labels
is the end of an isotopy of the same kind: it is shrunk towards the vertex.

## Main results

* `Topology.exists_homeomorph_of_fibers`: two maps of a compact space with the same fibres.
* `DefectTQFT.StratifiedComplex.exists_isotopy_slice_one_eq`: the isotopy.
-/

open Set Function Topology DecompositionSpace
open scoped unitInterval

namespace Topology

variable {K X Y : Type*} [TopologicalSpace K] [CompactSpace K] [TopologicalSpace X]
  [TopologicalSpace Y] {p : K → X} {q : K → Y}

/-- A map that is constant on the fibres of a surjection of a compact space descends. -/
theorem continuous_comp_surjInv [T2Space X] (hp : Continuous p) (hq : Continuous q)
    (hps : Surjective p) (h : ∀ a b, p a = p b → q a = q b) :
    Continuous (q ∘ surjInv hps) ∧ ∀ a, q (surjInv hps (p a)) = q a := by
  have e : ∀ a, q (surjInv hps (p a)) = q a := fun a => h _ a (surjInv_eq hps _)
  exact ⟨(hp.isClosedMap.isQuotientMap hp hps).continuous_iff.2 (hq.congr fun a => (e a).symm), e⟩

/-- **Maps with the same fibres**: two continuous surjections of a compact space with the same
fibres differ by a homeomorphism. -/
theorem exists_homeomorph_of_fibers [T2Space X] [T2Space Y] (hp : Continuous p) (hq : Continuous q)
    (hps : Surjective p) (hqs : Surjective q) (h : ∀ a b, p a = p b ↔ q a = q b) :
    ∃ H : X ≃ₜ Y, ∀ a, H (p a) = q a := by
  obtain ⟨h₁, e₁⟩ := continuous_comp_surjInv hp hq hps fun a b => (h a b).1
  obtain ⟨h₂, e₂⟩ := continuous_comp_surjInv hq hp hqs fun a b => (h a b).2
  refine ⟨⟨⟨q ∘ surjInv hps, p ∘ surjInv hqs, fun x => ?_, fun y => ?_⟩, h₁, h₂⟩, e₁⟩
  · obtain ⟨a, rfl⟩ := hps x
    exact (congrArg (p ∘ surjInv hqs) (e₁ a)).trans (e₂ a)
  · obtain ⟨a, rfl⟩ := hqs y
    exact (congrArg (q ∘ surjInv hps) (e₂ a)).trans (e₁ a)

end Topology

namespace DefectTQFT.StratifiedComplex

universe u

variable {n c : ℕ} {L : Fin (n + 1) → Type u} {Q : StratifiedComplex L c} {w : ℕ}

/-- The segments from a vertex to the points of its open star. -/
theorem segment_mem_points (y : Q.Space) (hy : 0 < y.1 w) (s : I) :
    (1 - (s : ℝ)) • Pi.single w 1 + (s : ℝ) • y.1 ∈ Q.points := by
  by_cases h : y.1 = Pi.single w 1
  · rw [h, ← add_smul, sub_add_cancel, one_smul, ← h]
    exact y.2
  · obtain ⟨z, r, h0, h1, -, e⟩ := exists_eq_ray y hy h
    rw [e, ray_comp]
    exact ray_mem_points z (mul_nonneg s.2.1 h0.le) (mul_le_one₀ s.2.2 h0.le h1.le)

/-- Every point of the star at height less than `s * R` comes from one at height less than `R`. -/
theorem exists_segment_eq (y : Q.Space) {s R : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (hR : R < 1)
    (hy : 1 - s * R < y.1 w) :
    ∃ z : Q.Space, 1 - R < z.1 w ∧ y.1 = (1 - s) • Pi.single w 1 + s • z.1 := by
  have hsR : s * R < 1 := by nlinarith
  by_cases h : y.1 = Pi.single w 1
  · refine ⟨y, ?_, ?_⟩
    · rw [h, Pi.single_eq_same] at hy ⊢
      nlinarith
    · rw [h, ← add_smul, sub_add_cancel, one_smul]
  · obtain ⟨z, r, h0, h1, hr, e⟩ := exists_eq_ray y (by linarith) h
    have hrs : r / s < R := by
      rw [div_lt_iff₀ hs]
      linarith
    refine ⟨⟨ray w (r / s) z.1, ray_mem_points z (by positivity) (by linarith)⟩, ?_, ?_⟩
    · show 1 - R < ray w (r / s) z.1 w
      rw [ray_self (apply_eq_zero_of_link z)]
      linarith
    · show y.1 = (1 - s) • Pi.single w 1 + s • ray w (r / s) z.1
      rw [e, ray_comp, mul_div_cancel₀ _ hs.ne']

/-- The point of the segment from the vertex `w` to a point of its open star. -/
def segmentPoint (s : I) (y : {y : Q.Space // 0 < y.1 w}) : Q.Space :=
  ⟨_, segment_mem_points y.1 y.2 s⟩

theorem segmentPoint_apply_self (s : I) (y : {y : Q.Space // 0 < y.1 w}) :
    (segmentPoint s y).1 w = 1 - s * (1 - y.1.1 w) := by
  simp [segmentPoint]
  ring

theorem segmentPoint_one (y : {y : Q.Space // 0 < y.1 w}) : segmentPoint 1 y = y.1 :=
  Subtype.ext (by simp [segmentPoint])

theorem segmentPoint_eq_iff {s : I} {y z : {y : Q.Space // 0 < y.1 w}} :
    segmentPoint s y = segmentPoint s z ↔ s = 0 ∨ y = z := by
  rw [Subtype.ext_iff, segmentPoint, segmentPoint, add_right_inj, ← sub_eq_zero, ← smul_sub,
    smul_eq_zero, sub_eq_zero, Subtype.ext_iff (a1 := y), Subtype.ext_iff (a1 := y.1)]
  exact or_congr_left (by rw [← Subtype.coe_inj]; rfl)

theorem continuous_segmentPoint :
    Continuous fun q : I × {y : Q.Space // 0 < y.1 w} => segmentPoint q.1 q.2 := by
  refine Continuous.subtype_mk ?_ _
  fun_prop

/-- The points of a segment from a vertex lie in one stratum. -/
theorem labelAt_segmentPoint {s : I} (hs : s ≠ 0) (y : {y : Q.Space // 0 < y.1 w}) :
    Q.labelAt (segmentPoint s y) = Q.labelAt y.1 := by
  have hs' : (0 : ℝ) < s := lt_of_le_of_ne s.2.1 fun h => hs (Subtype.ext h.symm)
  refine congrArg Q.label (Finset.filter_congr fun k _ => not_congr ?_)
  rcases eq_or_ne k w with rfl | hk
  · have h1 : (segmentPoint s y).1 k ≠ 0 := by
      have := mul_pos hs' y.2
      have := s.2.2
      rw [segmentPoint_apply_self]
      nlinarith
    exact iff_of_false h1 y.2.ne'
  · simp [segmentPoint, hk, hs'.ne']

/-- **The Alexander trick.**  A homeomorphism that keeps the labels and the points outside a small
star of the vertex `w` is the end of an isotopy of the same kind. -/
theorem exists_isotopy_slice_one_eq {R : ℝ} (hR : R < 1) (H : Q.Space ≃ₜ Q.Space)
    (hH : ∀ y : Q.Space, y.1 w ≤ 1 - R → H y = y) (hl : ∀ y, Q.labelAt (H y) = Q.labelAt y)
    {U : Set Q.Space} (hU : ∀ y : Q.Space, 1 - R < y.1 w → y ∈ U) :
    ∃ Φ : SupportedIsotopy Q.Space U, (∀ t y, Q.labelAt (Φ.slice t y) = Q.labelAt y) ∧
      ∀ y, Φ.slice 1 y = H y := by
  have hH' : ∀ y : Q.Space, 1 - R < (H y).1 w ↔ 1 - R < y.1 w := fun y => by
    constructor <;> intro h <;> by_contra hn
    · rw [hH y (not_lt.1 hn)] at h
      exact hn h
    · rw [H.injective (hH _ (not_lt.1 hn))] at hn
      exact hn h
  have hpos : ∀ {y : Q.Space}, 1 - R ≤ y.1 w → 0 < y.1 w := fun h => by linarith
  have hHc : ∀ {y : Q.Space}, 1 - R ≤ y.1 w → 1 - R ≤ (H y).1 w := fun {y} h => by
    rcases h.lt_or_eq with h | h
    · exact ((hH' y).2 h).le
    · rw [hH y h.ge, h]
  have hle : ∀ y : Q.Space, y.1 w ≤ 1 := fun y => by
    by_cases h0 : 0 < y.1 w
    · by_cases h : y.1 = Pi.single w 1
      · rw [h, Pi.single_eq_same]
      · obtain ⟨-, r, h0, -, hr, -⟩ := exists_eq_ray y h0 h
        linarith
    · linarith
  let C := {y : Q.Space // 1 - R ≤ y.1 w}
  let F := {q : I × Q.Space // q.2.1 w ≤ 1 - q.1 * R}
  have : CompactSpace C := isCompact_iff_compactSpace.1
    (isClosed_le continuous_const ((continuous_apply w).comp continuous_subtype_val)).isCompact
  have hF : IsClosed {q : I × Q.Space | q.2.1 w ≤ 1 - q.1 * R} :=
    isClosed_le (((continuous_apply w).comp continuous_subtype_val).comp continuous_snd)
      (by fun_prop)
  have : CompactSpace F := isCompact_iff_compactSpace.1 hF.isCompact
  let p : (I × C) ⊕ F → I × Q.Space :=
    Sum.elim (fun a => (a.1, segmentPoint a.1 ⟨a.2.1, hpos a.2.2⟩)) Subtype.val
  let q : (I × C) ⊕ F → I × Q.Space :=
    Sum.elim (fun a => (a.1, segmentPoint a.1 ⟨H a.2.1, hpos (hHc a.2.2)⟩)) Subtype.val
  have hv : Continuous fun a : I × C => a.2.1 := continuous_subtype_val.comp continuous_snd
  have hp : Continuous p := (continuous_fst.prodMk (continuous_segmentPoint.comp
    (continuous_fst.prodMk (hv.subtype_mk _)))).sumElim continuous_subtype_val
  have hq : Continuous q := (continuous_fst.prodMk (continuous_segmentPoint.comp
    (continuous_fst.prodMk ((H.continuous.comp hv).subtype_mk _)))).sumElim continuous_subtype_val
  -- a point of the star meets the rest only on its rim, or at time `0`
  have hrim : ∀ (s : I) (z : Q.Space) (hz : 0 < z.1 w), (segmentPoint s ⟨z, hz⟩).1 w ≤ 1 - s * R →
      s = 0 ∨ H z = z := fun s z hz h => by
    rcases eq_or_lt_of_le s.2.1 with h0 | h0
    · exact .inl (Subtype.ext h0.symm)
    · rw [segmentPoint_apply_self] at h
      refine .inr (hH _ ?_)
      have := le_of_mul_le_mul_left (show (s : ℝ) * R ≤ s * (1 - z.1 w) by linarith) h0
      linarith
  have hmix : ∀ (a : I × C) (f : F), p (.inl a) = f.1 ↔ q (.inl a) = f.1 := fun a f => by
    have key : ∀ (z z' : Q.Space) (hz : 0 < z.1 w) (hz' : 0 < z'.1 w), (H z = z → z = z') →
        (a.1, segmentPoint a.1 ⟨z, hz⟩) = f.1 → (a.1, segmentPoint a.1 ⟨z', hz'⟩) = f.1 := by
      intro z z' hz hz' h e
      have h1 := f.2
      rw [← e] at h1
      rw [← e, Prod.mk_right_inj, segmentPoint_eq_iff]
      exact (hrim a.1 z hz h1).imp id fun h' => Subtype.ext (h h').symm
    exact ⟨key _ _ _ _ fun h => h.symm, key _ _ _ _ fun h => H.injective h⟩
  have hfib : ∀ a b, p a = p b ↔ q a = q b := by
    rintro (a | f) (b | f')
    · show (a.1, _) = (b.1, _) ↔ (a.1, _) = (b.1, _)
      rw [Prod.mk_inj, Prod.mk_inj]
      refine and_congr_right fun h => ?_
      rw [h, segmentPoint_eq_iff, segmentPoint_eq_iff]
      exact or_congr_right (by simp only [Subtype.mk.injEq, H.injective.eq_iff])
    · exact hmix a f'
    · rw [eq_comm, eq_comm (a := q _)]
      exact hmix b f
    · exact Iff.rfl
  have hsurj : ∀ (s : I) (y : Q.Space), ¬ y.1 w ≤ 1 - s * R →
      ∃ z, 1 - R < z.1 w ∧ ∀ hz, segmentPoint s ⟨z, hz⟩ = y := fun s y h => by
    have hs : (0 : ℝ) < s := lt_of_le_of_ne s.2.1 fun h0 => h (by rw [← h0]; linarith [hle y])
    obtain ⟨z, hz, e⟩ := exists_segment_eq y hs s.2.2 hR (not_le.1 h)
    exact ⟨z, hz, fun _ => Subtype.ext e.symm⟩
  have hps : Surjective p := fun ⟨s, y⟩ => by
    by_cases h : y.1 w ≤ 1 - s * R
    · exact ⟨.inr ⟨(s, y), h⟩, rfl⟩
    · obtain ⟨z, hz, e⟩ := hsurj s y h
      exact ⟨.inl (s, ⟨z, hz.le⟩), Prod.ext rfl (e _)⟩
  have hqs : Surjective q := fun ⟨s, y⟩ => by
    by_cases h : y.1 w ≤ 1 - s * R
    · exact ⟨.inr ⟨(s, y), h⟩, rfl⟩
    · obtain ⟨z, hz, e⟩ := hsurj s y h
      have hz' : 1 - R < (H.symm z).1 w := (hH' _).1 (by rwa [H.apply_symm_apply])
      refine ⟨.inl (s, ⟨H.symm z, hz'.le⟩), Prod.ext rfl ?_⟩
      show segmentPoint s ⟨H (H.symm z), _⟩ = y
      simp only [H.apply_symm_apply]
      exact e _
  obtain ⟨T, hT⟩ := exists_homeomorph_of_fibers hp hq hps hqs hfib
  have hrest : ∀ (s : I) (y : Q.Space), y.1 w ≤ 1 - s * R → T (s, y) = (s, y) := fun s y h =>
    hT (.inr ⟨(s, y), h⟩)
  refine ⟨⟨T, fun a => ?_, fun y => hrest 0 y ?_, fun s y hy => hrest s y ?_⟩, fun s y => ?_,
    fun y => ?_⟩
  · obtain ⟨b, rfl⟩ := hps a
    rw [hT]
    rcases b with b | b <;> rfl
  · simpa using hle y
  · have h1 : y.1 w ≤ 1 - R := not_lt.1 fun h => hy (hU y h)
    have := hle y
    rcases le_total 0 R with h0 | h0
    · nlinarith [s.2.2]
    · nlinarith [s.2.1]
  · show Q.labelAt (T (s, y)).2 = _
    by_cases h : y.1 w ≤ 1 - s * R
    · rw [hrest s y h]
    · obtain ⟨z, hz, e⟩ := hsurj s y h
      have hs : s ≠ 0 := fun h0 => h (by rw [h0]; simpa using hle y)
      have h1 : p (.inl (s, ⟨z, hz.le⟩)) = (s, y) := Prod.ext rfl (e _)
      rw [← h1, hT]
      exact (labelAt_segmentPoint hs _).trans ((hl z).trans
        ((labelAt_segmentPoint hs ⟨z, hpos hz.le⟩).symm.trans (by rw [e])))
  · show (T (1, y)).2 = _
    by_cases h : y.1 w ≤ 1 - (1 : I) * R
    · rw [hrest 1 y h, hH y (by simpa using h)]
    · have h' : 1 - R ≤ y.1 w := by simpa using (not_le.1 h).le
      have h1 : p (.inl (1, ⟨y, h'⟩)) = (1, y) := Prod.ext rfl (segmentPoint_one _)
      rw [← h1, hT]
      exact segmentPoint_one _

end DefectTQFT.StratifiedComplex
