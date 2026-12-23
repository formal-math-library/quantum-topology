/-
The ribbons of the dual graph, joined from their legs.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Dual.Graph
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.DualGraph.Ends
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.DualGraph.Leg

/-!
# The ribbons of the dual graph

A ribbon of a glued face runs along the leg to that face for the first half of its time and back
along the leg of the other tetrahedron for the second; a ribbon of a free face is one leg, run
outwards or inwards.

## Main definitions

* `FieldTheoryResults.Orbifold.Dual.legRate`: the speed of a leg along its ribbon.
* `FieldTheoryResults.Orbifold.Dual.dualStrand`: the framed ribbons.

## Main results

* `FieldTheoryResults.Orbifold.Dual.contMDiffOn_dualStrand`: they are smooth.
* `FieldTheoryResults.Orbifold.Dual.arcOf_eq_of_leg_eq`: they are embedded.
-/

open Set Filter Function RibbonGraphB BordismB Manifold AbstractSimplicialComplex DefectTQFT
open scoped Manifold ContDiff Topology

noncomputable section

namespace FieldTheoryResults.Orbifold.Dual

section Cells

variable {M : Type} [TopologicalSpace M] {T : TriangulationB M}

/-- A point of an open tetrahedron is in no other tetrahedron. -/
theorem eq_of_mem_cellInterior {s s' : T.Simplex 3} {x : M} (hx : x ∈ cellInterior s)
    (hx' : x ∈ T.simplex s'.1) : s = s' := by
  refine Subtype.ext (Finset.eq_of_subset_of_card_le (fun v hv => ?_) (by rw [s.2.2, s'.2.2]))
  obtain ⟨j, rfl⟩ : ∃ j, s.vertex j = v := by
    simpa [← Set.mem_range, TriangulationB.Simplex.vertex] using hv
  by_contra hn
  exact (hx j).ne' ((mem_simplex_iff.1 hx').2 _ hn)

/-- The quarters of the four faces do not meet. -/
theorem eq_of_inQuarter {i i' : Fin 4} {x : Fin 4 → ℝ} (h : InQuarter i x) (h' : InQuarter i' x)
    (hx : ∑ j, x j = 1) : i = i' := by
  simp only [InQuarter] at h h'
  rw [Fin.sum_univ_four] at hx
  fin_cases i <;> fin_cases i' <;>
    first
    | rfl
    | (simp [Fin.rev, Fin.add_def] at h h'; linarith [h.1, h.2, h'.1, h'.2])

/-- The centre of a face is in no open tetrahedron. -/
theorem facePoint_notMem_cellInterior (s s' : T.Simplex 3) (i : Fin 4) :
    facePoint T s i ∉ cellInterior s' := fun h => by
  have hsub : s'.1 ⊆ (s.face i).1 := fun v hv => by
    obtain ⟨j, rfl⟩ : ∃ j, s'.vertex j = v := by
      simpa [← Set.mem_range, TriangulationB.Simplex.vertex] using hv
    by_contra hn
    have h' : 0 < DefectTQFT.coordinates T (facePoint T s i) (s'.vertex j) := h j
    rw [coordinates_facePoint, if_neg hn] at h'
    exact h'.false
  have := Finset.card_le_card hsub
  rw [s'.2.2, (s.face i).2.2] at this
  omega

/-- The centre of a face determines it. -/
theorem face_eq_of_facePoint_eq {s s' : T.Simplex 3} {i i' : Fin 4}
    (h : facePoint T s' i' = facePoint T s i) : s'.face i' = s.face i := by
  refine Subtype.ext (Finset.ext fun v => ?_)
  have e := congrArg (fun x => DefectTQFT.coordinates T x v) h
  simp only [coordinates_facePoint] at e
  by_cases h1 : v ∈ (s'.face i').1 <;> by_cases h2 : v ∈ (s.face i).1 <;>
    simp [h1, h2] at e ⊢

/-- The faces of a tetrahedron are distinct. -/
theorem face_injective (s : T.Simplex 3) : Function.Injective s.face := fun i j h => by
  by_contra hne
  have hi : s.vertex i ∈ (s.face j).1 :=
    Finset.mem_erase.2 ⟨s.vertex.injective.ne hne, Finset.orderEmbOfFin_mem s.1 s.2.2 i⟩
  exact (Finset.mem_erase.1 (h ▸ hi : s.vertex i ∈ (s.face i).1)).1 rfl

end Cells

variable {X Y : BordismB.ClosedOrientedManifold 2} {W : BordismB X Y} {τ : OrderedTriangulation X}
  {τ' : OrderedTriangulation Y} (t : BordismTriangulation W τ τ')

/-- The triangle of a face of the system. -/
def arcFace (a : Fin (orbifoldSystem t).card × Fin 4) : t.toTriangulation.Simplex 2 :=
  (orbifoldTet t a.1).face a.2.rev

/-- Two faces at one triangle have one ribbon. -/
theorem arcOf_eq_of_arcFace_eq {a b : Fin (orbifoldSystem t).card × Fin 4}
    (h : arcFace t b = arcFace t a) :
    (orbifoldSystem t).arcOf b = (orbifoldSystem t).arcOf a ∧
      (b = a ∨ (orbifoldSystem t).mate a = some b) := by
  by_cases htet : orbifoldTet t b.1 = orbifoldTet t a.1
  · have h1 : b.1 = a.1 := (orbifoldTet t).injective htet
    have h' : (orbifoldTet t a.1).face b.2.rev = (orbifoldTet t a.1).face a.2.rev := by
      rw [← h1]
      rw [arcFace, arcFace, ← h1] at h
      exact h
    obtain rfl : b = a := Prod.ext h1 (Fin.rev_injective (face_injective _ h'))
    exact ⟨rfl, Or.inl rfl⟩
  · have hm := (mate_orbifoldSystem t a b).2 ⟨htet, h⟩
    exact ⟨(TetraSystem.arcOf_mate hm).symm, Or.inr hm⟩

/-- The triangle of the ribbon at a face. -/
theorem arcFace_arcOf (a : Fin (orbifoldSystem t).card × Fin 4) :
    arcFace t ((orbifoldSystem t).arcOf a).1 = arcFace t a := by
  by_cases h : (orbifoldSystem t).IsArc a
  · rw [(orbifoldSystem t).arcOf_of_isArc h]
  · obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 (not_or.1 h).2
    rw [(orbifoldSystem t).arcOf_val_of_not h hb]
    exact ((mate_orbifoldSystem t a b).1 hb).2

/-- The ribbons correspond to the triangles. -/
theorem bijective_arcFace :
    Function.Bijective fun a : (orbifoldSystem t).Arc => arcFace t a.1 := by
  refine ⟨fun a b h => ?_, fun f => ?_⟩
  · have e := (arcOf_eq_of_arcFace_eq t h).1
    rwa [(orbifoldSystem t).arcOf_of_isArc a.2, (orbifoldSystem t).arcOf_of_isArc b.2] at e
  · obtain ⟨σ, hσ⟩ := t.exists_tetrahedron f.2.1
    obtain ⟨i, hi⟩ := TriangulationB.Simplex.exists_face_eq (s := σ) (t := f) hσ
    refine ⟨(orbifoldSystem t).arcOf ((orbifoldTet t).symm σ, i.rev),
      (arcFace_arcOf t _).trans ?_⟩
    rw [arcFace, Equiv.apply_symm_apply, Fin.rev_rev]
    exact hi

/-- The speed of a leg along its ribbon, negative when it is run backwards. -/
def legRate (a : Fin (orbifoldSystem t).card × Fin 4) : ℝ :=
  outward ((orbifoldSystem t).outgoing a) * if (orbifoldSystem t).mate a = none then 1 else 2

/-- The time of the ribbon at a parameter of a leg is affine in it. -/
theorem arcParam_eq (a : Fin (orbifoldSystem t).card × Fin 4) (v : ℝ) :
    (orbifoldSystem t).arcParam a v =
      level (!(orbifoldSystem t).outgoing a) + v / legRate t a := by
  simp only [TetraSystem.arcParam, legRate, outward, level]
  cases (orbifoldSystem t).mate a <;> cases (orbifoldSystem t).outgoing a <;> simp <;> ring

/-- The speed of a leg is not zero. -/
theorem legRate_ne_zero (a : Fin (orbifoldSystem t).card × Fin 4) : legRate t a ≠ 0 := by
  rw [legRate, outward]
  split_ifs <;> norm_num

/-- With the sign of the tetrahedron the speed runs against the coordinate opposite to the
face. -/
theorem tetSign_mul_legRate_neg (a : Fin (orbifoldSystem t).card × Fin 4) :
    tetSign t a.1 * (-1) ^ (a.2.rev : ℕ) * legRate t a < 0 := by
  rw [tetSign_mul_pow, legRate, outward]
  split_ifs <;> norm_num

/-- The times of legs are times of ribbons. -/
theorem arcParam_mem (a : Fin (orbifoldSystem t).card × Fin 4) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    (orbifoldSystem t).arcParam a v ∈ Icc (0 : ℝ) 1 := by
  rw [arcParam_eq, legRate, outward, level]
  cases (orbifoldSystem t).outgoing a <;> simp <;> split_ifs <;> constructor <;>
    linarith [hv.1, hv.2]

/-- Different parameters of a leg have different times. -/
theorem arcParam_injective (a : Fin (orbifoldSystem t).card × Fin 4) :
    Function.Injective ((orbifoldSystem t).arcParam a) := fun v w h => by
  have := add_left_cancel ((arcParam_eq t a v).symm.trans (h.trans (arcParam_eq t a w)))
  rwa [div_left_inj' (legRate_ne_zero t a)] at this

/-- The time at the end of a glued leg is the middle. -/
theorem arcParam_one_of_mate {a b : Fin (orbifoldSystem t).card × Fin 4}
    (h : (orbifoldSystem t).mate a = some b) : (orbifoldSystem t).arcParam a 1 = 1 / 2 := by
  rw [arcParam_eq, legRate, outward, level, h, if_neg (Option.some_ne_none b)]
  cases (orbifoldSystem t).outgoing a <;> norm_num

/-- Every time of a ribbon is a time of one of its legs. -/
theorem exists_arcParam (a : (orbifoldSystem t).Arc) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    ∃ b v, v ∈ Icc (0 : ℝ) 1 ∧ (orbifoldSystem t).arcOf b = a ∧
      (orbifoldSystem t).arcParam b v = u := by
  have ha := (orbifoldSystem t).arcOf_of_isArc a.2
  cases hm : (orbifoldSystem t).mate a.1 with
  | none =>
    cases ho : (orbifoldSystem t).outgoing a.1
    · refine ⟨a.1, 1 - u, ⟨by linarith [hu.2], by linarith [hu.1]⟩, ha, ?_⟩
      simp [arcParam_eq, legRate, outward, level, ho, hm]
      ring
    · exact ⟨a.1, u, hu, ha, by simp [arcParam_eq, legRate, outward, level, ho, hm]⟩
  | some b =>
    have ho : (orbifoldSystem t).outgoing a.1 = true := a.2.resolve_right (by simp [hm])
    rcases le_total u (1 / 2) with h | h
    · refine ⟨a.1, 2 * u, ⟨by linarith [hu.1], by linarith⟩, ha, ?_⟩
      simp [arcParam_eq, legRate, outward, level, ho, hm]
    · refine ⟨b, 2 - 2 * u, ⟨by linarith [hu.2], by linarith⟩,
        ((arcOf_eq_of_arcFace_eq t ((mate_orbifoldSystem t a.1 b).1 hm).2).1).trans ha, ?_⟩
      have hb := (orbifoldSystem t).outgoing_mate hm
      have hb' : (orbifoldSystem t).outgoing b = false := by simp_all
      simp [arcParam_eq, legRate, outward, level, hb', (orbifoldSystem t).mate_symm _ _ hm]
      ring

variable (L : Fin (orbifoldSystem t).card × Fin 4 → ℝ → TangentBundle (𝓡∂ (2 + 1)) W.carrier)

/-- The framed ribbon at a face, joined from the legs `L` as `TetraSystem.arcFrame` is from those of
the model. -/
def dualStrand (a : (orbifoldSystem t).Arc) (u : ℝ) : TangentBundle (𝓡∂ (2 + 1)) W.carrier :=
  match (orbifoldSystem t).mate a.1 with
  | none => L a.1 (if (orbifoldSystem t).outgoing a.1 then u else 1 - u)
  | some b => if u ≤ 1 / 2 then L a.1 (2 * u) else L b (2 - 2 * u)

variable {t L} {P : Fin (orbifoldSystem t).card × Fin 4 → ℝ →
    TangentBundle (𝓡∂ (2 + 1)) W.carrier}
  {Q : ∀ k, CouponSquare (T := t.toTriangulation) (orbifoldTet t k) (tetSign t k)}
  (hP : IsDualGerms t P) (hL : ∀ a, IsLeg (Q a.1) a.2.rev (P a) (L a))

include hL in
/-- A leg ends at the start of its germ. -/
theorem leg_one (a : Fin (orbifoldSystem t).card × Fin 4) : L a 1 = P a 0 := by
  obtain ⟨c, hc, h⟩ := (hL a).final
  rw [h 1 ⟨hc.le, le_rfl⟩, sub_self]

include hP hL

/-- A leg ends at the centre of its face. -/
theorem leg_one_proj (a : Fin (orbifoldSystem t).card × Fin 4) :
    (L a 1).1 = facePoint t.toTriangulation (orbifoldTet t a.1) a.2.rev := by
  obtain ⟨δ, hg⟩ := hP.isGerm a
  rw [leg_one hL, hg.base]

/-- A leg stays in its tetrahedron. -/
theorem leg_mem_simplex (a : Fin (orbifoldSystem t).card × Fin 4) {v : ℝ}
    (hv : v ∈ Icc (0 : ℝ) 1) :
    (L a v).1 ∈ t.toTriangulation.simplex (orbifoldTet t a.1).1 := by
  rcases hv.2.eq_or_lt with rfl | h
  · rw [leg_one_proj hP hL]
    exact cellPoint_mem _ _
  · exact cellInterior_subset _ ((hL a).mem v ⟨hv.1, h⟩)

/-- **At the time of a leg the ribbon is at the leg.** -/
theorem dualStrand_arcParam (a : Fin (orbifoldSystem t).card × Fin 4) {v : ℝ}
    (hv : v ∈ Icc (0 : ℝ) 1) :
    dualStrand t L ((orbifoldSystem t).arcOf a) ((orbifoldSystem t).arcParam a v) = L a v := by
  cases hm : (orbifoldSystem t).mate a with
  | none =>
    rw [(orbifoldSystem t).arcOf_of_isArc (Or.inr hm)]
    simp only [dualStrand, hm]
    cases ho : (orbifoldSystem t).outgoing a
    · simp [arcParam_eq, legRate, outward, level, ho, hm]
      congr 1
      ring
    · simp [arcParam_eq, legRate, outward, level, ho, hm]
  | some b =>
    cases ho : (orbifoldSystem t).outgoing a
    · have hm' := (orbifoldSystem t).mate_symm _ _ hm
      have hb : (orbifoldSystem t).outgoing b = true := by
        have := (orbifoldSystem t).outgoing_mate hm
        simp_all
      have hna : ¬(orbifoldSystem t).IsArc a := by simp [TetraSystem.IsArc, ho, hm]
      rw [show (orbifoldSystem t).arcOf a = ⟨b, Or.inl hb⟩ from
        Subtype.ext ((orbifoldSystem t).arcOf_val_of_not hna hm)]
      simp only [dualStrand, hm']
      have e : (orbifoldSystem t).arcParam a v = 1 - v / 2 := by
        simp [arcParam_eq, legRate, outward, level, ho, hm]
        ring
      simp only [e]
      split_ifs with h
      · obtain rfl : v = 1 := le_antisymm hv.2 (by linarith)
        rw [show 2 * ((1 : ℝ) - 1 / 2) = 1 by norm_num, leg_one hL, leg_one hL]
        exact (hP.joined b a hm' hb).1
      · congr 1
        ring
    · rw [(orbifoldSystem t).arcOf_of_isArc (Or.inl ho)]
      simp only [dualStrand, hm]
      have e : (orbifoldSystem t).arcParam a v = v / 2 := by
        simp [arcParam_eq, legRate, outward, level, ho, hm]
      simp only [e]
      rw [if_pos (by linarith [hv.2])]
      congr 1
      ring

/-- **The ribbons are smooth.** -/
theorem contMDiffOn_dualStrand (a : (orbifoldSystem t).Arc) :
    ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)).tangent ∞ (dualStrand t L a) (Icc 0 1) := by
  have haff : ∀ c d : ℝ, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ fun u : ℝ => c + d * u := fun c d =>
    (contDiff_const.add (contDiff_const.mul contDiff_id)).contMDiff
  unfold dualStrand
  cases hm : (orbifoldSystem t).mate a.1 with
  | none =>
    cases (orbifoldSystem t).outgoing a.1
    · exact ((hL a.1).smooth.comp ((haff 1 (-1)).contMDiffOn (s := Icc 0 1)) fun u hu =>
        ⟨by linarith [hu.2], by linarith [hu.1]⟩).congr fun u _ => by simp [sub_eq_add_neg]
    · exact (hL a.1).smooth.congr fun u _ => by simp
  | some b =>
    have ho : (orbifoldSystem t).outgoing a.1 = true := a.2.resolve_right (by simp [hm])
    obtain ⟨hj, r, hr, hJ⟩ := hP.joined a.1 b hm ho
    obtain ⟨ca, hca, hfa⟩ := (hL a.1).final
    obtain ⟨cb, hcb, hfb⟩ := (hL b).final
    show ContMDiffOn _ _ _ (fun u => if u ≤ 1 / 2 then L a.1 (2 * u) else L b (2 - 2 * u)) _
    intro u hu
    rcases lt_trichotomy u (1 / 2) with h | rfl | h
    · refine (((hL a.1).smooth.comp ((haff 0 2).contMDiffOn (s := Icc 0 (1 / 2))) fun w hw =>
        ⟨by linarith [hw.1], by linarith [hw.2]⟩) u ⟨hu.1, h.le⟩).congr_of_eventuallyEq
        ?_ ?_ |>.mono_of_mem_nhdsWithin ?_
      · exact eventually_of_mem (inter_mem_nhdsWithin _ (Iio_mem_nhds h)) fun w hw => by
          simp only [comp_apply, zero_add]
          exact if_pos (mem_Iio.1 hw.2).le
      · simp only [comp_apply, zero_add]
        exact if_pos h.le
      · exact mem_nhdsWithin_iff_exists_mem_nhds_inter.2
          ⟨Iio (1 / 2), Iio_mem_nhds h, fun w hw => ⟨hw.2.1, (mem_Iio.1 hw.1).le⟩⟩
    · have hd : 0 < min r (min (1 - ca) (1 - cb)) :=
        lt_min hr (lt_min (sub_pos.2 hca) (sub_pos.2 hcb))
      set d := min r (min (1 - ca) (1 - cb))
      have hd1 : d ≤ r := min_le_left _ _
      have hd2 : d ≤ 1 - ca := (min_le_right _ _).trans (min_le_left _ _)
      have hd3 : d ≤ 1 - cb := (min_le_right _ _).trans (min_le_right _ _)
      set V := Icc (1 / 2 - d / 2) (1 / 2 + d / 2) ∩ Icc (0 : ℝ) 1
      refine ((hJ.comp ((haff (-1) 2).contMDiffOn (s := V)) fun w hw =>
        ⟨by linarith [hw.1.1], by linarith [hw.1.2]⟩).congr (fun w hw => ?_) (1 / 2)
          ⟨⟨by linarith, by linarith⟩, hu⟩).mono_of_mem_nhdsWithin ?_
      · simp only [comp_apply]
        split_ifs with h1 h2 h2
        · rw [hfa (2 * w) ⟨by linarith [hw.1.1], by linarith⟩]
          congr 1
          ring
        · linarith
        · linarith
        · rw [hfb (2 - 2 * w) ⟨by linarith [hw.1.2], by linarith⟩]
          congr 1
          ring
      · exact mem_nhdsWithin_iff_exists_mem_nhds_inter.2
          ⟨Icc (1 / 2 - d / 2) (1 / 2 + d / 2), Icc_mem_nhds (by linarith) (by linarith),
            Subset.rfl⟩
    · refine (((hL b).smooth.comp ((haff 2 (-2)).contMDiffOn (s := Icc (1 / 2) 1)) fun w hw =>
        ⟨by linarith [hw.2], by linarith [hw.1]⟩) u ⟨h.le, hu.2⟩).congr_of_eventuallyEq
        ?_ ?_ |>.mono_of_mem_nhdsWithin ?_
      · exact eventually_of_mem (inter_mem_nhdsWithin _ (Ioi_mem_nhds h)) fun w hw => by
          simp only [comp_apply, neg_mul, ← sub_eq_add_neg]
          exact if_neg (not_le.2 (mem_Ioi.1 hw.2))
      · simp only [comp_apply, neg_mul, ← sub_eq_add_neg]
        exact if_neg (not_le.2 h)
      · exact mem_nhdsWithin_iff_exists_mem_nhds_inter.2
          ⟨Ioi (1 / 2), Ioi_mem_nhds h, fun w hw => ⟨(mem_Ioi.1 hw.1).le, hw.2.2⟩⟩

/-- **The velocity of a ribbon** at the time of a leg is that of the leg, times the speed. -/
theorem mfderivWithin_dualStrand (a : Fin (orbifoldSystem t).card × Fin 4) {v : ℝ}
    (hv : v ∈ Icc (0 : ℝ) 1) :
    (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun u => (dualStrand t L ((orbifoldSystem t).arcOf a) u).1)
      (Icc 0 1) ((orbifoldSystem t).arcParam a v) (1 : ℝ) : EuclideanSpace ℝ (Fin (2 + 1))) =
      legRate t a • ((germVelocity (L a) 1 v).2 : EuclideanSpace ℝ (Fin (2 + 1))) := by
  have hf : HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ((orbifoldSystem t).arcParam a) (Icc 0 1) v
      (ContinuousLinearMap.toSpanSingleton ℝ ((legRate t a)⁻¹ : ℝ)) := by
    rw [show (orbifoldSystem t).arcParam a = _ from funext (arcParam_eq t a)]
    refine hasMFDerivWithinAt_iff_hasFDerivWithinAt.2 (HasDerivAt.hasDerivWithinAt ?_)
    exact (((hasDerivAt_id v).div_const (legRate t a)).const_add _).congr_deriv (one_div _)
  have hg := ((contMDiffOn_proj (contMDiffOn_dualStrand hP hL ((orbifoldSystem t).arcOf a))
    ((orbifoldSystem t).arcParam a v)
    (arcParam_mem t a hv)).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt
  have h := ((hg.comp v hf fun w hw => arcParam_mem t a hw).congr_of_eventuallyEq
    (eventually_nhdsWithin_of_forall fun w hw => by
      show (L a w).1 = _
      exact congrArg Bundle.TotalSpace.proj (dualStrand_arcParam hP hL a hw).symm)
    (congrArg Bundle.TotalSpace.proj (dualStrand_arcParam hP hL a hv).symm)).mfderivWithin
    (uniqueMDiffOn_iff_uniqueDiffOn.2 (uniqueDiffOn_Icc zero_lt_one) v hv)
  let D : ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) := mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1))
    (fun u => (dualStrand t L ((orbifoldSystem t).arcOf a) u).1) (Icc 0 1)
    ((orbifoldSystem t).arcParam a v)
  have e : ((germVelocity (L a) 1 v).2 : EuclideanSpace ℝ (Fin (2 + 1))) =
      D ((1 : ℝ) • (legRate t a)⁻¹) := DFunLike.congr_fun h (1 : ℝ)
  refine (Eq.trans ?_ (D.map_smul (legRate t a) ((1 : ℝ) • (legRate t a)⁻¹))).trans
    (congrArg (fun y : EuclideanSpace ℝ (Fin (2 + 1)) => legRate t a • y) e.symm)
  exact congrArg D (by simp [legRate_ne_zero t a])

/-- **Legs meet on one ribbon at one time only.** -/
theorem arcOf_eq_of_leg_eq {a b : Fin (orbifoldSystem t).card × Fin 4} {v w : ℝ}
    (hv : v ∈ Icc (0 : ℝ) 1) (hw : w ∈ Icc (0 : ℝ) 1) (h : (L a v).1 = (L b w).1) :
    (orbifoldSystem t).arcOf a = (orbifoldSystem t).arcOf b ∧
      (orbifoldSystem t).arcParam a v = (orbifoldSystem t).arcParam b w := by
  have hends : ∀ c d : Fin (orbifoldSystem t).card × Fin 4, ∀ x ∈ Icc (0 : ℝ) 1,
      (L c 1).1 = (L d x).1 → x = 1 := fun c d x hx e => by
    rcases hx.2.eq_or_lt with h1 | h1
    · exact h1
    · rw [leg_one_proj hP hL] at e
      exact absurd (e ▸ (hL d).mem x ⟨hx.1, h1⟩ :) (facePoint_notMem_cellInterior _ _ _)
  rcases hv.2.eq_or_lt with rfl | hv1
  · obtain rfl := hends a b w hw h
    rw [leg_one_proj hP hL, leg_one_proj hP hL] at h
    obtain ⟨ha, rfl | hm⟩ := arcOf_eq_of_arcFace_eq t (face_eq_of_facePoint_eq h.symm :
      arcFace t b = arcFace t a)
    · exact ⟨rfl, rfl⟩
    · exact ⟨ha.symm, (arcParam_one_of_mate t hm).trans
        (arcParam_one_of_mate t ((orbifoldSystem t).mate_symm _ _ hm)).symm⟩
  · have hw1 : w < 1 := hw.2.lt_of_ne fun e => hv1.ne (hends b a v hv (e ▸ h.symm))
    have ht : orbifoldTet t a.1 = orbifoldTet t b.1 :=
      eq_of_mem_cellInterior ((hL a).mem v ⟨hv.1, hv1⟩) (h ▸ leg_mem_simplex hP hL b hw)
    have hq : a.2.rev = b.2.rev := eq_of_inQuarter ((hL a).quarter v hv)
      (by rw [h, ht]; exact (hL b).quarter w hw) (sum_bary _)
    obtain rfl : a = b := Prod.ext ((orbifoldTet t).injective ht) (Fin.rev_injective hq)
    obtain ⟨δ, hg⟩ := hP.isGerm a
    exact ⟨rfl, by rw [(hL a).injOn t.isOfClass hg hv hw h]⟩

/-- At a point of a ribbon in a tetrahedron at its triangle the ribbon is on the leg of that
tetrahedron. -/
theorem exists_leg_of_mem_simplex {a : Fin (orbifoldSystem t).card × Fin 4} {v : ℝ}
    (hv : v ∈ Icc (0 : ℝ) 1) {s : t.toTriangulation.Simplex 3} {i : Fin 4}
    (hi : s.face i = arcFace t a) (hx : (L a v).1 ∈ t.toTriangulation.simplex s.1) :
    ∃ c w, w ∈ Icc (0 : ℝ) 1 ∧ orbifoldTet t c.1 = s ∧ c.2.rev = i ∧
      (orbifoldSystem t).arcOf c = (orbifoldSystem t).arcOf a ∧
        (orbifoldSystem t).arcParam c w = (orbifoldSystem t).arcParam a v := by
  rcases hv.2.eq_or_lt with rfl | hv1
  · let c : Fin (orbifoldSystem t).card × Fin 4 := ((orbifoldTet t).symm s, i.rev)
    have hc1 : orbifoldTet t c.1 = s := Equiv.apply_symm_apply _ _
    have hc2 : c.2.rev = i := Fin.rev_rev i
    have hpt : (L c 1).1 = (L a 1).1 := by
      rw [leg_one_proj hP hL, leg_one_proj hP hL, hc1, hc2]
      exact facePoint_eq hi
    exact ⟨c, 1, hv, hc1, hc2, arcOf_eq_of_leg_eq hP hL hv hv hpt⟩
  · obtain rfl := eq_of_mem_cellInterior ((hL a).mem v ⟨hv.1, hv1⟩) hx
    exact ⟨a, v, hv, rfl, (face_injective _ hi).symm, rfl, rfl⟩

end FieldTheoryResults.Orbifold.Dual

end
