/-
Tests for the value of the tunneled caltrop: its boundary surface and its discs, the labels of the
pieces of the boundary surface, and the vector that is the value.
-/
import Canon.AlgebraicTopology.TQFT.ModularFunctor.StandardSurface.Model.Sanity
import Canon.AlgebraicTopology.TQFT.ModularFunctor.StateSum.TunneledCaltrop
import Canon.Lemmas.ComplementaryLemmas.ModularFunctor.AnnulusLine
import Canon.Lemmas.ComplementaryLemmas.ModularFunctor.PlaneStep
import Canon.Lemmas.ComplementaryLemmas.ModularFunctor.PreferredFamily

/-!
# Tests: the value of the tunneled caltrop
-/

namespace ComplementaryLemmas.TunneledCaltrop

open Set Topology ModularFunctor.LabelSet TensorProduct StateSum
open scoped DirectSum

/-- The boundary of the tunneled caltrop is its frontier in the plane in which it lies. -/
theorem boundary_eq_frontier : boundary = Subtype.val ''
    frontier {y : {y : Fin 4 → ℝ // ∑ i, y i = 1} | (y : Fin 4 → ℝ) ∈ tunneledCaltrop} := by
  set S := {y : {y : Fin 4 → ℝ // ∑ i, y i = 1} | (y : Fin 4 → ℝ) ∈ tunneledCaltrop} with hS
  have hc (k : Fin 4) : Continuous fun y : {y : Fin 4 → ℝ // ∑ i, y i = 1} => y.1 k :=
    (continuous_apply k).comp continuous_subtype_val
  have hmem {y : Fin 4 → ℝ} : y ∈ tunneledCaltrop ↔ y ∈ caltrop ∧ ∀ t, ∃ k,
      k ≠ (tunnelEnds t).1 ∧ k ≠ (tunnelEnds t).2 ∧ 1 / 36 ≤ |y k - 1 / 18| := by
    simp only [tunneledCaltrop, tunnel, mem_sdiff, mem_iUnion, mem_ofPred_eq, not_exists, not_and,
      not_forall, not_lt, exists_prop]
    exact and_congr_right fun h => forall_congr' fun t => ⟨fun h' => h' h, fun h' _ => h'⟩
  have hclosed : IsClosed S := by
    have : S = (⋂ i, {y | 0 ≤ y.1 i} ∩ {y | y.1 i ≤ 2 / 3}) ∩ ⋂ t, ⋃ k : {k // k ≠
        (tunnelEnds t).1 ∧ k ≠ (tunnelEnds t).2}, {y | 1 / 36 ≤ |y.1 k.1 - 1 / 18|} := by
      ext y
      simp [hS, hmem, caltrop, y.2, and_assoc]
    rw [this]
    exact (isClosed_iInter fun i => (isClosed_le continuous_const (hc i)).inter
      (isClosed_le (hc i) continuous_const)).inter (isClosed_iInter fun t =>
        isClosed_iUnion_of_finite fun k => isClosed_le continuous_const
          ((hc k.1).sub continuous_const).abs)
  have hopen : (⋂ i, {y | 0 < y.1 i} ∩ {y | y.1 i < 2 / 3}) ∩ (⋂ t, ⋃ k : {k // k ≠
      (tunnelEnds t).1 ∧ k ≠ (tunnelEnds t).2}, {y | 1 / 36 < |y.1 k.1 - 1 / 18|}) ⊆
        interior S := by
    refine interior_maximal (fun y hy => hmem.2 ?_) ?_
    · simp only [mem_inter_iff, mem_iInter, mem_iUnion, mem_ofPred_eq] at hy
      exact ⟨⟨y.2, fun i => ⟨(hy.1 i).1.le, (hy.1 i).2.le⟩⟩, fun t =>
        (hy.2 t).elim fun k hk => ⟨k, k.2.1, k.2.2, hk.le⟩⟩
    · exact (isOpen_iInter_of_finite fun i => (isOpen_lt continuous_const (hc i)).inter
        (isOpen_lt (hc i) continuous_const)).inter (isOpen_iInter_of_finite fun t =>
          isOpen_iUnion fun k => isOpen_lt continuous_const ((hc k.1).sub continuous_const).abs)
  rw [hclosed.frontier_eq]
  ext y
  constructor
  · rintro ⟨hy, h⟩
    refine ⟨⟨y, hy.1.1⟩, ⟨hy, ?_⟩, rfl⟩
    have hne (i : Fin 4) : ∃ j, j ≠ i := exists_ne i
    obtain ⟨i, hi | hi⟩ | ⟨t, ht⟩ := h
    · obtain ⟨j, hj⟩ := hne i
      refine notMem_interior_of_step (d := Pi.single j 1 - Pi.single i 1) (by simp) ?_
      rintro r hr z hz h
      have := (hz.1.2 i).1
      rw [h] at this
      simp [hi, hj.symm] at this
      linarith [hr.1]
    · obtain ⟨j, hj⟩ := hne i
      refine notMem_interior_of_step (d := Pi.single i 1 - Pi.single j 1) (by simp) ?_
      rintro r hr z hz h
      have := (hz.1.2 i).2
      rw [h] at this
      simp [hi, hj.symm] at this
      linarith [hr.1]
    · refine notMem_interior_of_step (d := fun k => if k = (tunnelEnds t).1 then
        ∑ j, (if j = (tunnelEnds t).1 ∨ j = (tunnelEnds t).2 then 0 else y j - 1 / 18) else
          if k = (tunnelEnds t).2 then 0 else 1 / 18 - y k) ?_ ?_
      · fin_cases t <;> simp [tunnelEnds, Fin.sum_univ_four] <;> ring
      · rintro r hr z hz h
        refine hz.2 (mem_iUnion.2 ⟨t, hz.1, fun k h₁ h₂ => ?_⟩)
        have : z.1 k - 1 / 18 = (1 - r) * (y k - 1 / 18) := by
          rw [h]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, if_neg h₁, if_neg h₂]
          ring
        rw [this, abs_mul, abs_of_pos (sub_pos.2 hr.2)]
        have := ht.2 k h₁ h₂
        nlinarith [hr.1, hr.2, abs_nonneg (y k - 1 / 18)]
  · rintro ⟨y, ⟨hy, hy'⟩, rfl⟩
    refine ⟨hy, ?_⟩
    by_contra h
    push Not at h
    refine hy' (hopen ?_)
    simp only [mem_inter_iff, mem_iInter, mem_iUnion, mem_ofPred_eq]
    refine ⟨fun i => ⟨(hy.1.2 i).1.lt_of_ne' (h.1 i).1, (hy.1.2 i).2.lt_of_ne (h.1 i).2⟩,
      fun t => ?_⟩
    by_contra h'
    push Not at h'
    exact h.2 t ⟨hy, fun k h₁ h₂ => h' ⟨k, h₁, h₂⟩⟩

/-- The discs lie in no tunnel. -/
theorem mem_disc_iff {t : Fin 6} {y : Fin 4 → ℝ} : y ∈ disc t ↔ y ∈ caltrop ∧
    ∃ s ≤ 1 / 36, ∀ k, k ≠ (tunnelEnds t).1 → k ≠ (tunnelEnds t).2 → y k = s := by
  refine ⟨fun h => ⟨h.1.1, h.2⟩, fun ⟨h, s, hs, hk⟩ => ⟨⟨h, fun h' => ?_⟩, s, hs, hk⟩⟩
  obtain ⟨t', -, h'⟩ := mem_iUnion.1 h'
  obtain ⟨hsum, hb⟩ := h
  rw [Fin.sum_univ_four] at hsum
  have hb0 := hb 0
  have hb1 := hb 1
  have hb2 := hb 2
  have hb3 := hb 3
  clear hb
  fin_cases t <;> fin_cases t' <;>
    simp [tunnelEnds, Fin.forall_fin_succ, abs_lt] at hk h' <;> grind

/-- The discs are convex. -/
theorem convex_disc (t : Fin 6) : Convex ℝ (disc t) := by
  intro x hx y hy a b ha hb hab
  rw [mem_disc_iff] at hx hy ⊢
  obtain ⟨⟨hx, hx'⟩, s, hs, hxs⟩ := hx
  obtain ⟨⟨hy, hy'⟩, r, hr, hyr⟩ := hy
  refine ⟨⟨?_, fun i => ?_⟩, a * s + b * r, by nlinarith, fun k h h' => ?_⟩
  · simp [Finset.sum_add_distrib, ← Finset.mul_sum, hx, hy, hab]
  · have := hx' i
    have := hy' i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    constructor <;> nlinarith
  · simp [hxs k h h', hyr k h h']

/-- Different discs do not meet. -/
theorem pairwise_disjoint_disc : Pairwise fun t t' => Disjoint (disc t) (disc t') := by
  intro t t' h
  refine disjoint_left.2 fun y hy hy' => ?_
  obtain ⟨⟨hsum, hb⟩, s, hs, hk⟩ := mem_disc_iff.1 hy
  obtain ⟨-, s', hs', hk'⟩ := mem_disc_iff.1 hy'
  rw [Fin.sum_univ_four] at hsum
  have hb0 := hb 0
  have hb1 := hb 1
  have hb2 := hb 2
  have hb3 := hb 3
  clear hb hy hy'
  fin_cases t <;> fin_cases t' <;>
    first | exact h rfl | (simp [tunnelEnds, Fin.forall_fin_succ] at hk hk'; grind)

open ModularFunctor

variable {L : Type} [LabelSet L]

/-- Labels of the glued pieces that are dual on each annulus come from labels of the tunnels and of
the rims, and from only one choice of them. -/
theorem existsUnique_labeling {Q : ∀ n, StandardSurface (n + 1)} (T : Marking Q)
    (l : T.pieces.all.surface.GluingLabelings T.pairing
      (⟨T.split, fun _ => one⟩ : LabeledExtendedSurface L) T.gluing)
    (hl : ∀ t, l.1 (T.pieces.wallCircle t 1) = dual (l.1 (T.pieces.wallCircle t 0))) :
    ∃! mn : (Fin 6 → L) × (Fin 4 → L), T.labeling mn.1 mn.2 = l := by
  refine ⟨(fun t => l.1 (T.pieces.wallCircle t 0), fun c => l.1 (T.pieces.outerCircle c)),
    Subtype.ext (funext fun i => ?_), ?_⟩
  · obtain ⟨c, rfl⟩ | ⟨c, j, rfl⟩ | ⟨t, j, rfl⟩ := T.pieces.exists_circle i
    · exact T.pieces.label_outerCircle ..
    · refine (T.pieces.label_capCircle ..).trans ?_
      have h := l.2.1 (T.pieces.capCircle c j)
        (T.label_pairing (L := L) (fun _ => one) (fun _ => one) _).1
      have hd : Function.Injective (dual : L → L) := Function.Involutive.injective dual_dual
      cases j using Fin.cases with
      | zero =>
        rw [← T.pairing_outer, T.isGluingVia.1, T.pairing_outer] at h
        exact (congrArg dual h).trans (dual_dual _)
      | succ k =>
        rw [T.pairing_cap] at h
        rw [capLabel, Fin.cons_succ]
        split_ifs at h ⊢
        · exact (congrArg dual h).trans (dual_dual _)
        · exact hd ((hl _).symm.trans h)
    · refine (T.pieces.label_wallCircle ..).trans ?_
      fin_cases j
      exacts [rfl, (hl t).symm]
  · rintro ⟨m, n⟩ rfl
    refine Prod.ext (funext fun t => ?_) (funext fun c => ?_)
    · exact (T.pieces.label_wallCircle m n t 0).symm
    · exact (T.pieces.label_outerCircle m n c).symm

variable [Finite L]

/-- A vector of the boundary surface all of whose components are zero is zero. -/
theorem eq_zero_of_component (V : ModularFunctor L) {Q : ∀ n, StandardSurface (n + 1)}
    (T : Marking Q) {x : V.space (⟨T.surface, fun _ => one⟩ : LabeledExtendedSurface L)}
    (h : ∀ m n, T.component m n V x = 0) : x = 0 := by
  refine (V.map T.change).map_eq_zero_iff.1 ((V.gluing.iso (Z := ⟨T.split, fun _ => one⟩) T.gluing
    T.isGluingVia).map_eq_zero_iff.1 (DFinsupp.ext fun l => ?_))
  by_cases hl : ∀ t, l.1 (T.pieces.wallCircle t 1) = dual (l.1 (T.pieces.wallCircle t 0))
  · obtain ⟨⟨m, n⟩, rfl, -⟩ := existsUnique_labeling T l hl
    exact (T.pieces.iso m n V).map_eq_zero_iff.1 (h m n)
  · push Not at hl
    obtain ⟨t, ht⟩ := hl
    have h₀ : (Q 1).numbering 1 ≠ (Q 1).numbering 0 := fun h =>
      one_ne_zero ((Q 1).numbering.injective h)
    have h₁ := Module.finrank_zero_iff.1 ((V.annulus ⟨(Q 1).toExtendedSurface, fun k =>
      l.1 (T.pieces.all.circle (.inr (T.pieces.walls.circle t k)))⟩ (Q 1).isAnnulus _ _ h₀).2 ht)
    have h₂ := T.pieces.all.subsingleton_right V (fun k => l.1 (T.pieces.all.circle (.inl k))) _
      (T.pieces.walls.subsingleton V (fun t k =>
        l.1 (T.pieces.all.circle (.inr (T.pieces.walls.circle t k)))) t h₁)
    rw [T.pieces.walls.label_restrict fun k => l.1 (T.pieces.all.circle (.inr k))] at h₂
    have h₃ : Sum.elim (fun k => l.1 (T.pieces.all.circle (.inl k)))
        (fun k => l.1 (T.pieces.all.circle (.inr k))) ∘ T.pieces.all.circle.symm = l.1 := by
      funext i
      obtain ⟨i | i, rfl⟩ := T.pieces.all.circle.surjective i <;> simp
    rw [h₃] at h₂
    exact h₂.elim _ _

/-- The space of several surfaces on pure tensors: the first surface is joined to the union of the
others. -/
theorem iso_cons_symm_tprod (V : ModularFunctor L) {n : ℕ} {Y : Fin (n + 2) → ExtendedSurface}
    {Z : ExtendedSurface} (s : SurfaceSum (fun i => Y i.succ) Z) (U : SurfaceUnion (Y 0) Z)
    (l : ∀ i, (Y i).boundaryIndex → L) (x : ∀ i, V.space ⟨Y i, l i⟩) :
    ((SurfaceSum.cons s U).iso V l).symm (⨂ₜ[ℂ] i, x i) =
      (U.iso V (l 0) (s.label fun i => l i.succ)).symm
        (x 0 ⊗ₜ[ℂ] (s.iso V fun i => l i.succ).symm (⨂ₜ[ℂ] i, x i.succ)) :=
  congrArg (fun z => (U.iso V (l 0) (s.label fun i => l i.succ)).symm
    ((TensorProduct.congr (.refl ℂ _) (s.iso V fun i => l i.succ)).symm z))
      (unconsTensor_tprod (fun i => (V.space ⟨Y i, l i⟩ : Type)) x)

variable {V : ModularFunctor.WithDuality L} {Q : ∀ n, StandardSurface (n + 1)} (T : Marking Q)
    {ψ : ((Q 0).labeled fun _ => (one : L)).Hom ((Q 0).labeled fun _ => (one : L)).reverse}
    {C : ∀ n, StandardSurface.Capping L Q n}
    (β β' : {β : ∀ n, V.space ((Q n).labeled fun _ => one) // IsPreferredFamily V Q ψ C β})

/-- The value does not depend on the sign of the preferred elements. -/
theorem tunneledCaltropValue_eq : tunneledCaltropValue V T β = tunneledCaltropValue V T β' := by
  have : β.1 11 = β'.1 11 := preferred_eq (Q 0).isDisk β'.2 β.2 (by decide)
  simp only [tunneledCaltropValue, this]

theorem tunneledCaltropValue_apply (mn : (Fin 6 → L) × (Fin 4 → L)) :
    tunneledCaltropValue V T β mn = T.component mn.1 mn.2 V.toModularFunctor
      (T.ofDiscs V.toModularFunctor (β.1 11)) := by
  classical
  have := Fintype.ofFinite L
  exact congrFun ((DirectSum.linearEquivFunOnFintype ℂ ((Fin 6 → L) × (Fin 4 → L)) fun mn =>
    V.tunneledCaltropCoeff (Q 3) mn.1 mn.2 ⊗[ℂ] V.annulusStackSpace (Q 1) mn.1).apply_symm_apply
      fun mn => T.component mn.1 mn.2 V.toModularFunctor (T.ofDiscs V.toModularFunctor (β.1 11))) mn

/-- The value of the tunneled caltrop is not zero. -/
theorem tunneledCaltropValue_ne_zero : tunneledCaltropValue V T β ≠ 0 := by
  classical
  intro h
  have h₀ := eq_zero_of_component V.toModularFunctor T fun m n =>
    (tunneledCaltropValue_apply T β (m, n)).symm.trans (DFunLike.congr_fun h (m, n))
  refine preferred_ne_zero (Q 0).isDisk β.2 11 ?_
  exact DirectSum.of_injective (β := fun l : (Q 11).GluingLabelings T.discPairing
    (⟨T.surface, fun _ => one⟩ : LabeledExtendedSurface L) T.discGluing =>
      V.space ⟨(Q 11).toExtendedSurface, l.1⟩) _
        (((LinearEquiv.map_eq_zero_iff _).1 h₀).trans (map_zero _).symm)

/-- The value of the tunneled caltrop is `Σ φ_{mn} ⊗ β_m` for exactly one family `φ`, whatever
nonzero elements of the spaces of the annuli `β_m` is made of. -/
theorem existsUnique_tensor {b : ∀ a : L, V.space ((Q 1).labeled ![a, dual a])}
    (hb : ∀ a, b a ≠ 0) :
    ∃! φ : ∀ mn : (Fin 6 → L) × (Fin 4 → L), V.tunneledCaltropCoeff (Q 3) mn.1 mn.2,
      ∀ mn, tunneledCaltropValue V T β mn = φ mn ⊗ₜ V.annulusStackElement (Q 1) b mn.1 := by
  have h (mn : (Fin 6 → L) × (Fin 4 → L)) := existsUnique_annulusStack_coeff V.toModularFunctor
    (Q 1).isAnnulus hb mn.1 (tunneledCaltropValue V T β mn)
  choose φ hφ hφ' using h
  exact ⟨φ, fun mn => (hφ mn).symm, fun φ' h => funext fun mn => hφ' mn _ (h mn).symm⟩

end ComplementaryLemmas.TunneledCaltrop
