/-
The quadruple of the auxiliary family and the upper families of the surgery triangle.
-/
import Canon.Lemmas.FloerAnalysis.SURG.Plus.AuxFamily

/-!
# The auxiliary quadruple

For small `ε` the auxiliary family, the cores with the meridian, the middle family and the third
family form a quadruple with the basepoint of the frame.

## Main definitions

* `FloerAnalysis.Surgery.TriangleFrame.auxFamilies`: the four families.
* `FloerAnalysis.Surgery.TriangleFrame.auxQuadruple`: the quadruple.

## Main results

* `FloerAnalysis.Surgery.TriangleFrame.circleSet_auxFamilies_subset_inner`: they are inner.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Filter Function Manifold Manifold3 HeegaardFloer HeegaardFloer.CurveFamily

noncomputable section

namespace FloerAnalysis.Surgery.TriangleFrame

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {t : ℕ} (F : TriangleFrame S t)
  {ε : ℝ}

/-- The auxiliary family and the three upper families. -/
def auxFamilies (hε : 0 < ε) (hε' : ε ≤ 1) : Fin 4 → Fin (t + 1) → Circle → S :=
  ![F.auxSystem hε hε', F.meridianSystem, F.middleSystem hε hε', F.longitudeSystem ε]

/-- The four families are inner. -/
theorem circleSet_auxFamilies_subset_inner (hε : 0 < ε) (hε' : ε ≤ 1) (hε8 : ε < 1 / 8)
    (hr : ε ≤ F.radius) (a : Fin 4) : circleSet (F.auxFamilies hε hε' a) ⊆ F.inner := by
  have h := F.upperSet_subset_inner hε hε8 hr
  simp only [upperSet, union_subset_iff] at h
  fin_cases a
  exacts [F.auxSystem_subset_inner hε hε' (by linarith) hr, h.1.1, h.1.2, h.2]

variable [RiemannSurface S] [Nonempty S]

omit [Nonempty S] in
/-- Any two of the four families cross. -/
theorem crosses_auxFamilies (hε : 0 < ε) (hε2 : ε < 1 / 2) (hr : ε ≤ F.radius) {i j : Fin 4}
    (hij : i ≠ j) :
    Crosses (F.auxFamilies hε (by linarith) i) (F.auxFamilies hε (by linarith) j) := by
  obtain ⟨h12, h13, h23⟩ := F.crosses_upper hε hε2 hr
  obtain ⟨h01, h02, h03⟩ := F.crosses_auxSystem hε hε2 hr
  have symm : ∀ {d : ℕ} {a b : Fin d → Circle → S}, Crosses a b → Crosses b a :=
    fun hab i j s u e hne => hab j i u s e.symm (by
      rw [im_conj_mul_eq_signedArea] at hne ⊢
      simp only [signedArea] at hne ⊢
      linarith)
  fin_cases i <;> fin_cases j
  all_goals first
    | exact absurd rfl hij
    | exact h01
    | exact h02
    | exact h03
    | exact h12
    | exact h13
    | exact h23
    | exact symm h01
    | exact symm h02
    | exact symm h03
    | exact symm h12
    | exact symm h13
    | exact symm h23

omit [RiemannSurface S] [Nonempty S] in
/-- No point lies on all three upper families, whatever the small width. -/
theorem meridian_middle_longitude_no_triple (hε : 0 < ε) (hε2 : ε < 1 / 2) (hr : ε ≤ F.radius) :
    circleSet F.meridianSystem ∩ (circleSet (F.middleSystem hε (by linarith)) ∩
      circleSet (F.longitudeSystem ε)) = ∅ := by
  refine eq_empty_of_forall_notMem ?_
  rintro p ⟨hβ, hp⟩
  rcases F.mem_middle_longitude hε hε2 hr hp with ⟨i, s, hs, rfl⟩ | rfl
  · rw [circleSet_meridianSystem] at hβ
    have h0 := (F.band_mem_iff i (h := fun _ => 0) (fun _ => rfl) (fun _ => by simp)
      (range_subset_iff.2 fun v => ⟨_, F.meridian_mem_cross v, rfl⟩)
      (x := (s, ε * Real.sin s)) (abs_middleGraph_lt hε (by linarith) s)).1 hβ
    have hsin : Real.sin s = 0 := (mul_eq_zero.1 h0).resolve_left hε.ne'
    nlinarith [Real.sin_sq_add_cos_sq s]
  · rw [← squeezedTorus_second] at hβ
    obtain ⟨m, hm⟩ := (F.squeezedTorus_mem_meridianSystem_iff hε (by linarith)
      (squeezePair_mem_cross_of_intCast F.radius_pos (Or.inr ⟨0, by simp⟩))).1 hβ
    simp only at hm
    have h0 : (0 : ℝ) < m := by linarith
    have h1 : (m : ℝ) < 1 := by linarith
    have h0' : 0 < m := by exact_mod_cast h0
    have h1' : m < 1 := by exact_mod_cast h1
    omega

/-- **The auxiliary quadruple**, when the upper families do not disconnect. -/
def auxQuadruple (hε : 0 < ε) (hε' : ε ≤ 1) (hε8 : ε < 1 / 8) (hr : ε ≤ F.radius)
    (hS : _root_.Surface.IsOfType S (t + 1) 0 0)
    (hconn : ∀ i, i ≠ 0 → IsPreconnected (circleSet (F.families hε hε' i))ᶜ) : MultiDiagram 4 where
  two_le := by norm_num
  genus := t + 1
  k := 1
  d := t + 1
  d_add_one := rfl
  d_pos := Nat.succ_pos t
  Surface := S
  isOfType := hS
  curve := F.auxFamilies hε hε'
  w := fun _ => F.base
  curve_isSmoothEmbedding := fun i => by
    fin_cases i
    exacts [F.isSmoothEmbedding_auxSystem hε (by linarith) hr, F.isSmoothEmbedding_meridianSystem,
      F.isSmoothEmbedding_middleSystem hε (by linarith) hr,
      F.isSmoothEmbedding_longitudeSystem hε (by linarith)]
  curve_disjoint := fun i => by
    fin_cases i
    exacts [F.disjoint_auxSystem hε (by linarith) hr, F.disjoint_meridianSystem,
      F.disjoint_middleSystem hε (by linarith) hr,
      F.disjoint_longitudeSystem hε (by linarith)]
  transverse := fun i j hij => F.crosses_auxFamilies hε (by linarith) hr hij
  no_triple_point := fun i j l hij hjl hil m m' m'' => by
    have hε2 : ε < 1 / 2 := by linarith
    obtain ⟨e₁, e₂, e₃⟩ := F.auxSystem_no_triple hε hε2 hr
    have e₄ := F.meridian_middle_longitude_no_triple hε hε2 hr
    refine eq_empty_of_forall_notMem fun p hp => ?_
    obtain ⟨⟨h1, h2⟩, h3⟩ := hp
    have hi : p ∈ circleSet (F.auxFamilies hε hε' i) := mem_iUnion.2 ⟨m, h1⟩
    have hj : p ∈ circleSet (F.auxFamilies hε hε' j) := mem_iUnion.2 ⟨m', h2⟩
    have hl : p ∈ circleSet (F.auxFamilies hε hε' l) := mem_iUnion.2 ⟨m'', h3⟩
    fin_cases i <;> fin_cases j <;> fin_cases l
    all_goals first
      | exact absurd rfl hij
      | exact absurd rfl hjl
      | exact absurd rfl hil
      | exact notMem_empty p (e₁.subset ⟨by assumption, by assumption, by assumption⟩)
      | exact notMem_empty p (e₂.subset ⟨by assumption, by assumption, by assumption⟩)
      | exact notMem_empty p (e₃.subset ⟨by assumption, by assumption, by assumption⟩)
      | exact notMem_empty p (e₄.subset ⟨by assumption, by assumption, by assumption⟩)
  w_injective := fun a b _ => Subsingleton.elim a b
  w_notMem := fun _ i hm =>
    F.base_outside (F.circleSet_auxFamilies_subset_inner hε hε' hε8 hr i hm)
  component := fun i p hp => by
    have hpre : IsPreconnected (circleSet (F.auxFamilies hε hε' i))ᶜ := by
      fin_cases i
      exacts [F.isPreconnected_compl_auxSystem hε (by linarith) hr, hconn 1 (by decide),
        hconn 2 (by decide), hconn 3 (by decide)]
    exact ⟨0, hpre.subset_connectedComponentIn hp Subset.rfl
        (fun hm => F.base_outside (F.circleSet_auxFamilies_subset_inner hε hε' hε8 hr i hm)),
      fun m _ => Subsingleton.elim m 0⟩

end FloerAnalysis.Surgery.TriangleFrame

end
