import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.InclChart
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.PreimageSubmanifold
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.OrdinaryFieldTheory.EmbeddedElement

/-!
# Objects and elements of the bordisms in one direction, read at changed times

An object or element over the point is read at times depending smoothly on the time and
continuously on a parameter. Where such a change of time is critical, and over the new intervals,
it has to land in the given intervals, where the time is submersive. The result is a family of
bordisms over the parameters.

## Main definitions

* `Canon.Bordism.IsRetiming x J F`: changes of time along which `x` can be read on the grid `J`.
* `Canon.Bordism.BordismFamilyOfDim.retime`: the family obtained.

## Main results

* `Canon.Bordism.BordismFamilyOfDim.retime_reindex`: restrictions of the family.
* `Canon.Bordism.BordismFamilyOfDim.retime_eq_self`: the unchanged times give `x` back.
-/

open CategoryTheory Simplicial Set Filter
open scoped ContDiff Topology

noncomputable section

namespace Canon.Bordism

variable {d l : ℕ} {k k' k₁ k₁' : Fin 1 → ℕ}

/-- A change of time `F`, depending on a parameter, along which the element `x` can be read on the
grid `J`: it is smooth in the time, carries the box of `J` into that of `x`, and where it is
critical and over the intervals of `J` it lands in intervals of `x`. -/
structure IsRetiming (x : BordismFamilyOfDim (d + 1) 1 1 k 0) (J : IntervalGrid k' l)
    (F : ℝ × TopologicalSimplex l → ℝ) : Prop where
  /-- It is smooth in the time, continuously in the parameter. -/
  smooth : IsSmoothAlongFibres F univ
  /-- It carries the box into that of the element. -/
  mapsTo : ∀ (t : ℝ) (s : TopologicalSimplex l),
    t ∈ Ioo ((J 0).lo 0 s) ((J 0).hi (Fin.last (k' 0)) s) →
      F (t, s) ∈ Ioo ((x.intervals 0).lo 0 (stdSimplex.vertex 0))
        ((x.intervals 0).hi (Fin.last (k 0)) (stdSimplex.vertex 0))
  /-- Where it is critical it lands in an interval. -/
  critical : ∀ (t : ℝ) (s : TopologicalSimplex l),
    t ∈ Ioo ((J 0).lo 0 s) ((J 0).hi (Fin.last (k' 0)) s) → fibreDeriv F (t, s) 1 = 0 →
      ∃ j, F (t, s) ∈ Icc ((x.intervals 0).lo j (stdSimplex.vertex 0))
        ((x.intervals 0).hi j (stdSimplex.vertex 0))
  /-- Over the new intervals it lands in intervals. -/
  submersive : ∀ (t : ℝ) (s : TopologicalSimplex l) (j : Fin (k' 0 + 1)),
    t ∈ Ioo ((J 0).lo 0 s) ((J 0).hi (Fin.last (k' 0)) s) → t ∈ Icc ((J 0).lo j s) ((J 0).hi j s) →
      ∃ j', F (t, s) ∈ Icc ((x.intervals 0).lo j' (stdSimplex.vertex 0))
        ((x.intervals 0).hi j' (stdSimplex.vertex 0))

/-- In one direction the box consists of the times between the outer end points. -/
theorem IntervalGrid.mem_box_one {J : IntervalGrid k l} {q : (Fin 1 → ℝ) × TopologicalSimplex l} :
    q ∈ J.box ↔ q.1 0 ∈ Ioo ((J 0).lo 0 q.2) ((J 0).hi (Fin.last (k 0)) q.2) :=
  ⟨fun h ↦ h 0, fun h i ↦ by rwa [Subsingleton.elim i 0]⟩

namespace BordismFamilyOfDim

variable (x : BordismFamilyOfDim (d + 1) 1 1 k 0)

/-- The point of an element under a point of its reading at changed times. -/
def retimePoint (F : ℝ × TopologicalSimplex l → ℝ) (p : Point 1 l) : Point 1 0 :=
  ((p.1.1, fun _ ↦ F (p.1.2 0, p.2)), stdSimplex.vertex 0)

/-- The points over the box of `J` which the change of time carries into `x`. -/
def retimeSet (J : IntervalGrid k' l) (F : ℝ × TopologicalSimplex l → ℝ) : Set (Point 1 l) :=
  {p | timeParam p ∈ J.box ∧ retimePoint F p ∈ x.part 0}

variable {x}

/-- Over an interval of the element its time is submersive. -/
theorem exists_tangent_time_of_mem_interval {N : ℕ}
    (hN : ∀ p ∈ x.part 0, ∀ j, N ≤ j → p.1.1 j = 0)
    {q : ((Fin N → ℝ) × (Fin 1 → ℝ)) × TopologicalSimplex 0}
    (hq : inclPoint N q ∈ x.part 0) {j : Fin (k 0 + 1)}
    (ht : q.1.2 0 ∈ Icc ((x.intervals 0).lo j (stdSimplex.vertex 0))
      ((x.intervals 0).hi j (stdSimplex.vertex 0))) :
    ∃ e ∈ Submodule.span ℝ (tangentConeAt ℝ {e | (e, q.2) ∈ inclPoint N ⁻¹' x.part 0} q.1),
      e.2 0 ≠ 0 := by
  obtain ⟨e, he, he'⟩ := (x.isBordismFamily 0).submersive _ hq 0 j
    (by rw [eq_vertex_zero (inclPoint N q).2]; exact ht) fun _ ↦ 1
  rw [verticalTangent_inclPoint hN] at he
  obtain ⟨e₀, he₀, rfl⟩ := he
  exact ⟨e₀, he₀, fun h ↦ zero_ne_one (h.symm.trans (he' 0 le_rfl))⟩

/-- An element read at changed times is a family of bordisms. -/
theorem isBordismFamilyOfDim_retimeSet {J : IntervalGrid k' l}
    {F : ℝ × TopologicalSimplex l → ℝ} (h : IsRetiming x J F) :
    IsBordismFamilyOfDim (d + 1) J (x.retimeSet J F) := by
  have hFc : Continuous F := continuousOn_univ.1 h.smooth.continuousOn
  have hrc : Continuous (retimePoint (l := l) F) := by unfold retimePoint; fun_prop
  have hclosed : ∀ p ∈ closure (x.retimeSet J F), timeParam p ∈ J.box → p ∈ x.retimeSet J F :=
    fun p hp hb ↦ ⟨hb, (x.isBordismFamily 0).isClosed _
      (map_mem_closure hrc hp fun q hq ↦ hq.2)
      (IntervalGrid.mem_box_one.2 (h.mapsTo _ _ (IntervalGrid.mem_box_one.1 hb)))⟩
  have hbdd : Bornology.IsBounded ((fun p : Point 1 l ↦ p.1.1) '' x.retimeSet J F) :=
    (x.isBordismFamily 0).bounded.subset <| by
      rintro _ ⟨p, hp, rfl⟩
      exact ⟨_, hp.2, rfl⟩
  obtain ⟨N, hN, hfam⟩ := (x.isBordismFamily 0).exists_chart
  let Ψ : ((Fin N → ℝ) × (Fin 1 → ℝ)) × TopologicalSimplex l → (Fin N → ℝ) × (Fin 1 → ℝ) :=
    fun q ↦ (q.1.1, fun _ ↦ F (q.1.2 0, q.2))
  let g : TopologicalSimplex l → TopologicalSimplex 0 := fun _ ↦ stdSimplex.vertex 0
  let V : Set (((Fin N → ℝ) × (Fin 1 → ℝ)) × TopologicalSimplex l) :=
    inclPoint N ⁻¹' (timeParam ⁻¹' J.box)
  have hV : IsOpen V :=
    (J.isOpen_box.preimage continuous_timeParam).preimage (continuous_inclPoint N)
  let L : (Fin N → ℝ) × (Fin 1 → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj 0).comp (ContinuousLinearMap.snd ℝ _ _)
  have hΨ : IsSmoothAlongFibres Ψ V :=
    IsSmoothAlongFibres.prodMk (IsSmoothAlongFibres.of_contDiff (g := Prod.fst) contDiff_fst)
      (IsSmoothAlongFibres.comp_contDiff
        (f := fun q : ((Fin N → ℝ) × (Fin 1 → ℝ)) × TopologicalSimplex l ↦ F (L q.1, q.2))
        (g := fun t : ℝ ↦ fun _ : Fin 1 ↦ t) (contDiff_pi.2 fun _ ↦ contDiff_id)
        ((h.smooth.comp_right isOpen_univ L).mono fun _ _ ↦ mem_univ _) hV)
  have hdΨ : ∀ q v, fibreDeriv Ψ q v =
      (v.1, fun _ ↦ v.2 0 * fibreDeriv F (q.1.2 0, q.2) 1) := by
    intro q v
    have hL : HasFDerivAt (fun e : (Fin N → ℝ) × (Fin 1 → ℝ) ↦ F (L e, q.2))
        ((fibreDeriv F (L q.1, q.2)).comp L) q.1 :=
      HasFDerivAt.comp (g := fun t ↦ F (t, q.2)) q.1
        (h.smooth.hasFDerivAt (q := (L q.1, q.2)) (mem_univ _)) L.hasFDerivAt
    have hd : fibreDeriv Ψ q = (ContinuousLinearMap.fst ℝ _ _).prod
        (ContinuousLinearMap.pi fun _ ↦ (fibreDeriv F (L q.1, q.2)).comp L) :=
      (hasFDerivAt_fst.prodMk (hasFDerivAt_pi.2 fun _ ↦ hL)).fderiv
    rw [hd]
    refine Prod.ext rfl (funext fun _ ↦ ?_)
    show fibreDeriv F (q.1.2 0, q.2) (v.2 0) = v.2 0 * fibreDeriv F (q.1.2 0, q.2) 1
    conv_lhs => rw [show v.2 0 = v.2 0 • (1 : ℝ) by rw [smul_eq_mul, mul_one], map_smul,
      smul_eq_mul]
  have hbox : ∀ q ∈ V, q.1.2 0 ∈ Ioo ((J 0).lo 0 q.2) ((J 0).hi (Fin.last (k' 0)) q.2) :=
    fun q hq ↦ IntervalGrid.mem_box_one.1 (show timeParam (inclPoint N q) ∈ J.box from hq)
  obtain ⟨hsub, htan⟩ := hfam.preimage_transverse (d' := d + 1) (g := g) continuous_const hV hΨ
    rfl fun q hqV hqM ↦ by
      refine eq_top_iff.2 fun w _ ↦ ?_
      by_cases h0 : fibreDeriv F (q.1.2 0, q.2) 1 = 0
      · obtain ⟨j, hj⟩ := h.critical _ _ (hbox q hqV) h0
        obtain ⟨a, ha, ha0⟩ :=
          exists_tangent_time_of_mem_interval hN (q := (Ψ q, g q.2)) hqM (j := j) hj
        refine Submodule.mem_sup.2 ⟨_, ⟨(w.1 - (w.2 0 / a.2 0) • a.1, 0), rfl⟩,
          (w.2 0 / a.2 0) • a, Submodule.smul_mem _ _ ha, ?_⟩
        rw [ContinuousLinearMap.coe_coe, hdΨ]
        refine Prod.ext (sub_add_cancel _ _) (funext fun i ↦ ?_)
        rw [Subsingleton.elim i 0]
        simp [h0, ha0]
      · refine Submodule.mem_sup.2 ⟨_, ⟨(w.1, fun _ ↦ w.2 0 / fibreDeriv F (q.1.2 0, q.2) 1),
          rfl⟩, 0, Submodule.zero_mem _, ?_⟩
        rw [ContinuousLinearMap.coe_coe, hdΨ, add_zero]
        refine Prod.ext rfl (funext fun i ↦ ?_)
        rw [Subsingleton.elim i 0]
        exact div_mul_cancel₀ _ h0
  have hset : inclPoint N ⁻¹' x.retimeSet J F =
      V ∩ (fun q ↦ (Ψ q, g q.2)) ⁻¹' (inclPoint N ⁻¹' x.part 0) := rfl
  rw [← hset] at hsub htan
  have hsN : ∀ p ∈ x.retimeSet J F, ∀ j, N ≤ j → p.1.1 j = 0 := fun p hp ↦ hN _ hp.2
  refine
    .intro (mem_box := fun p hp ↦ hp.1)
      (exists_chart := ⟨N, hsN, hsub⟩)
      (isClosed := hclosed)
      (proper := fun K hK hKb ↦ isCompact_of_isClosed_of_bounded hclosed hbdd hK hKb)
      (bounded := hbdd)
      (submersive := fun p hp i j hij w ↦ ?_)
  obtain ⟨q, rfl⟩ := exists_inclPoint (hsN p hp)
  obtain rfl : i = 0 := Subsingleton.elim _ _
  obtain ⟨j', hj'⟩ := h.submersive _ _ j (hbox q hp.1) hij
  obtain ⟨a, ha, ha0⟩ :=
    exists_tangent_time_of_mem_interval hN (q := (Ψ q, g q.2)) hp.2 (j := j') hj'
  rw [verticalTangent_inclPoint hsN, htan q hp]
  set c := fibreDeriv F (q.1.2 0, q.2) 1
  refine ⟨inclLinear 1 N ((w 0 * (c / a.2 0)) • a.1, fun _ ↦ w 0),
    Submodule.mem_map_of_mem (Submodule.mem_comap.2 ?_), fun i _ ↦ ?_⟩
  · rw [ContinuousLinearMap.coe_coe, hdΨ]
    convert Submodule.smul_mem _ (w 0 * (c / a.2 0)) ha using 1
    refine Prod.ext rfl (funext fun i ↦ ?_)
    rw [Subsingleton.elim i 0]
    show w 0 * c = w 0 * (c / a.2 0) * a.2 0
    field_simp
  · rw [Subsingleton.elim i 0]
    rfl

/-- An element read at changed times, as a family over the parameters. -/
def retime (x : BordismFamilyOfDim (d + 1) 1 1 k 0) (J : IntervalGrid k' l)
    (F : ℝ × TopologicalSimplex l → ℝ) (h : IsRetiming x J F) :
    BordismFamilyOfDim (d + 1) 1 1 k' l where
  intervals := J
  part _ := x.retimeSet J F
  isBordismFamily _ := isBordismFamilyOfDim_retimeSet h
  disjoint i j hij := absurd (Subsingleton.elim i j) hij

/-- A point of an element read at changed times. -/
theorem mem_retime {J : IntervalGrid k' l} {F : ℝ × TopologicalSimplex l → ℝ}
    (h : IsRetiming x J F) {β : Fin 1} {p : Point 1 l} :
    p ∈ (x.retime J F h).part β ↔ timeParam p ∈ J.box ∧ retimePoint F p ∈ x.part 0 :=
  Iff.rfl

/-- Restricting an element read at changed times is reading a restriction at the restricted
changes. -/
theorem retime_reindex {a b : SimplexCategory}
    {J : IntervalGrid k' b.len} {F : ℝ × TopologicalSimplex b.len → ℝ} (h : IsRetiming x J F)
    (g : ∀ i, Fin (k₁' i + 1) →o Fin (k' i + 1)) (θ : a ⟶ b)
    {g' : ∀ i, Fin (k₁ i + 1) →o Fin (k i + 1)} {x' : BordismFamilyOfDim (d + 1) 1 1 k₁ 0}
    {J' : IntervalGrid k₁' a.len} {F' : ℝ × TopologicalSimplex a.len → ℝ}
    (h' : IsRetiming x' J' F') (hx : x.reindex some g' (𝟙 ⦋0⦌) = x') (hJ : J' = J.reindex g θ)
    (hF : ∀ t s, t ∈ Ioo ((J' 0).lo 0 s) ((J' 0).hi (Fin.last (k₁' 0)) s) →
      F' (t, s) = F (t, TopologicalSimplex.map θ s)) :
    (x.retime J F h).reindex some g θ = x'.retime J' F' h' := by
  subst hJ hx
  refine BordismFamilyOfDim.ext rfl (funext fun β ↦ Set.ext fun p ↦ ?_)
  obtain rfl : β = 0 := Subsingleton.elim _ _
  have hr : timeParam p ∈ (J.reindex g θ).box → ((retimePoint F' p).1,
      TopologicalSimplex.map (𝟙 (⦋0⦌ : SimplexCategory)) (retimePoint F' p).2) =
      retimePoint F (p.1, TopologicalSimplex.map θ p.2) := fun hb ↦ by
    simp [retimePoint, hF (p.1.2 0) p.2 (IntervalGrid.mem_box_one.1 hb),
      TopologicalSimplex.map_id]
  rw [mem_reindex_part, mem_retime, mem_retime, mem_reindex_part]
  constructor
  · rintro ⟨hb, -, hp⟩
    exact ⟨hb, IntervalGrid.mem_box_one.2 (h'.mapsTo _ _ (IntervalGrid.mem_box_one.1 hb)),
      (hr hb).symm ▸ hp⟩
  · rintro ⟨hb, -, hp⟩
    exact ⟨hb, J.mapsTo_box_reindex g θ (x := timeParam p) hb, hr hb ▸ hp⟩

/-- Changes of time which agree over the box of equal grids give equal families. -/
theorem retime_congr {J J' : IntervalGrid k' l} {F F' : ℝ × TopologicalSimplex l → ℝ}
    {h : IsRetiming x J F} {h' : IsRetiming x J' F'} (hJ : J = J')
    (hF : ∀ t s, t ∈ Ioo ((J' 0).lo 0 s) ((J' 0).hi (Fin.last (k' 0)) s) → F (t, s) = F' (t, s)) :
    x.retime J F h = x.retime J' F' h' := by
  subst hJ
  refine BordismFamilyOfDim.ext rfl (funext fun β ↦ Set.ext fun p ↦ and_congr_right fun hb ↦ ?_)
  simp only [retimePoint, hF (p.1.2 0) p.2 (IntervalGrid.mem_box_one.1 hb)]

/-- An element read at unchanged times is itself. -/
theorem retime_eq_self {F : ℝ × TopologicalSimplex 0 → ℝ} (h : IsRetiming x x.intervals F)
    (hF : ∀ t s, F (t, s) = t) : x.retime x.intervals F h = x := by
  refine BordismFamilyOfDim.ext rfl (funext fun β ↦ Set.ext fun p ↦ ?_)
  obtain rfl : β = 0 := Subsingleton.elim _ _
  have hp : retimePoint F p = p := by
    refine Prod.ext (Prod.ext rfl (funext fun i ↦ ?_)) (eq_vertex_zero p.2).symm
    rw [Subsingleton.elim i 0]
    exact hF _ _
  rw [mem_retime, hp]
  exact ⟨fun hq ↦ hq.2, fun hq ↦ ⟨(x.isBordismFamily 0).mem_box p hq, hq⟩⟩

end BordismFamilyOfDim

end Canon.Bordism
