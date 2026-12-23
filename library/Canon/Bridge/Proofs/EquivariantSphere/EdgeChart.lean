/-
The chart along an interior edge.
-/
import Canon.Bridge.Proofs.EquivariantSphere.Surgery
import Canon.Lemmas.Manifold3.EquivariantSphere.EdgeSectors

/-!
# The chart along an edge

Let every triangle at an edge of a manifold complex lie in two tetrahedra.  The tetrahedra at the
edge contain a cycle through any given triangle; the coordinates around the edge give an open
embedding of a box by invariance of domain, so the cycle has all the tetrahedra at the edge.

## Main results

* `EquivariantSphere.ncard_eq_two_of_mem_interiorPart`: the hypothesis at an interior point.
* `EquivariantSphere.exists_isEdgeCycle`: the cycle through a triangle.
* `EquivariantSphere.IsEdgeCycle.isOpenEmbedding_edgeMap`: the chart.
* `EquivariantSphere.IsEdgeCycle.exists_tetra_eq`: no other tetrahedra meet the edge.
-/

open Set Topology

noncomputable section

namespace EquivariantSphere

variable {V : Type*} [DecidableEq V] {T : Set (Finset V)} {A B : V}

/-- A triangle at an edge with an interior point is in two tetrahedra. -/
theorem ncard_eq_two_of_mem_interiorPart (hT : IsManifoldComplex T) {p : V → ℝ}
    (hp : p ∈ interiorPart T) (hpe : p ∈ cell {A, B}) (hAB : A ≠ B) {g : V} (hgA : g ≠ A)
    (hgB : g ≠ B) (hg : ∃ s ∈ T, ({A, B, g} : Finset V) ⊆ s) :
    {s ∈ T | ({A, B, g} : Finset V) ⊆ s}.ncard = 2 := by
  have hc : ({A, B, g} : Finset V).card = 3 := Finset.card_eq_three.2
    ⟨A, B, g, hAB, Ne.symm hgA, Ne.symm hgB, rfl⟩
  obtain ⟨s, hs, hgs⟩ := hg
  have hfin : {s ∈ T | ({A, B, g} : Finset V) ⊆ s}.Finite :=
    (hT.finite_star A).subset fun u hu => ⟨hu.1, hu.2 (by simp)⟩
  have h1 : {s ∈ T | ({A, B, g} : Finset V) ⊆ s}.ncard ≠ 1 := fun h =>
    hp.2 _ hc h (cell_mono (by intro x; simp; tauto) hpe)
  have := hT.ncard_le_two _ hc
  have := (Set.ncard_pos hfin).2 ⟨s, hs, hgs⟩
  omega

/-- **The cycle of tetrahedra through a triangle at an edge.** -/
theorem exists_isEdgeCycle (hT : IsManifoldComplex T) (hAB : A ≠ B)
    (hedge : ∀ g, g ≠ A → g ≠ B → (∃ s ∈ T, ({A, B, g} : Finset V) ⊆ s) →
      {s ∈ T | ({A, B, g} : Finset V) ⊆ s}.ncard = 2)
    {f : V} (hfA : f ≠ A) (hfB : f ≠ B) (hf : ∃ s ∈ T, ({A, B, f} : Finset V) ⊆ s) :
    ∃ n v, IsEdgeCycle T A B n v ∧ v 0 = f := by
  classical
  -- neighbours in the link of the edge
  let R : V → V → Prop := fun a b =>
    a ≠ A ∧ a ≠ B ∧ b ≠ A ∧ b ≠ B ∧ a ≠ b ∧ ({A, B, a, b} : Finset V) ∈ T
  have hsymm : ∀ a b, R a b → R b a := fun a b ⟨h1, h2, h3, h4, h5, h6⟩ =>
    ⟨h3, h4, h1, h2, h5.symm, by rwa [Finset.pair_comm b a]⟩
  have hquad : ∀ a, a ≠ A → a ≠ B → ∀ s ∈ T, ({A, B, a} : Finset V) ⊆ s →
      ∃ b, R a b ∧ s = {A, B, a, b} := by
    intro a ha hb s hs hsub
    have h3 : ({A, B, a} : Finset V).card = 3 := Finset.card_eq_three.2
      ⟨A, B, a, hAB, Ne.symm ha, Ne.symm hb, rfl⟩
    obtain ⟨b, hbs, hbn⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := ({A, B, a} : Finset V))
      (t := s) (by rw [h3, hT.card_eq s hs]; omega)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hbn
    have e : s = {A, B, a, b} := by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl
        exacts [hsub (by simp), hsub (by simp), hsub (by simp), hbs]
      · rw [hT.card_eq s hs, Finset.card_insert_of_notMem (by simp [hAB, Ne.symm ha, Ne.symm hbn.1]),
          Finset.card_insert_of_notMem (by simp [Ne.symm hb, Ne.symm hbn.2.1]),
          Finset.card_pair (Ne.symm hbn.2.2)]
    exact ⟨b, ⟨ha, hb, hbn.1, hbn.2.1, Ne.symm hbn.2.2, e ▸ hs⟩, e⟩
  have hR : ∀ a b c d, R a b → R a c → R a d → c = b ∨ d = b ∨ c = d := by
    intro a b c d hb hc hd
    have h2 := hedge a hb.1 hb.2.1 ⟨_, hb.2.2.2.2.2, by intro x; simp; tauto⟩
    obtain ⟨s₁, s₂, -, hs⟩ := Set.ncard_eq_two.1 h2
    have hmem : ∀ x, R a x → ({A, B, a, x} : Finset V) = s₁ ∨ ({A, B, a, x} : Finset V) = s₂ :=
      fun x hx => by
        have : ({A, B, a, x} : Finset V) ∈ {s ∈ T | ({A, B, a} : Finset V) ⊆ s} :=
          ⟨hx.2.2.2.2.2, by intro y; simp; tauto⟩
        rw [hs] at this
        exact this
    have hinj : ∀ x y, R a x → R a y → ({A, B, a, x} : Finset V) = {A, B, a, y} → x = y :=
      fun x y hx hy e => by
        have : x ∈ ({A, B, a, y} : Finset V) := e ▸ by simp
        simpa [hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2.1.symm] using this
    rcases hmem b hb with e₁ | e₁ <;> rcases hmem c hc with e₂ | e₂ <;>
      rcases hmem d hd with e₃ | e₃ <;>
      first
      | exact Or.inl (hinj c b hc hb (e₂.trans e₁.symm))
      | exact Or.inr (Or.inl (hinj d b hd hb (e₃.trans e₁.symm)))
      | exact Or.inr (Or.inr (hinj c d hc hd (e₂.trans e₃.symm)))
  have hother : ∀ a b, R a b → ∃ c, R a c ∧ c ≠ b := by
    intro a b hb
    have h2 := hedge a hb.1 hb.2.1 ⟨_, hb.2.2.2.2.2, by intro x; simp; tauto⟩
    obtain ⟨s, hs, hne⟩ :=
      Set.exists_ne_of_one_lt_ncard (h2.ge : 1 < _) ({A, B, a, b} : Finset V)
    obtain ⟨c, hc, e⟩ := hquad a hb.1 hb.2.1 s hs.1 hs.2
    exact ⟨c, hc, fun h => hne (h ▸ e)⟩
  choose nxt hnxt using hother
  obtain ⟨s₀, hs₀, hfs₀⟩ := hf
  obtain ⟨b₀, hfb, -⟩ := hquad f hfA hfB s₀ hs₀ hfs₀
  -- the walk
  let step : {p : V × V // R p.1 p.2} → {p : V × V // R p.1 p.2} := fun p =>
    ⟨(p.1.2, nxt p.1.2 p.1.1 (hsymm _ _ p.2)), (hnxt p.1.2 p.1.1 (hsymm _ _ p.2)).1⟩
  let w : ℕ → V := fun k => (step^[k] ⟨(f, b₀), hfb⟩).1.1
  have hstep : ∀ k, (step^[k] ⟨(f, b₀), hfb⟩).1.2 = w (k + 1) := fun k => by
    simp only [w, Function.iterate_succ_apply']
    rfl
  have hw : ∀ k, R (w k) (w (k + 1)) := fun k => hstep k ▸ (step^[k] ⟨(f, b₀), hfb⟩).2
  have hw2 : ∀ k, w (k + 2) ≠ w k := fun k => by
    rw [← hstep (k + 1), Function.iterate_succ_apply']
    exact (hnxt _ _ (hsymm _ _ (step^[k] ⟨(f, b₀), hfb⟩).2)).2
  have hfinite : (Set.range w).Finite := by
    refine (((hT.finite_star A).biUnion fun s _ => s.finite_toSet).subset ?_)
    rintro _ ⟨k, rfl⟩
    exact mem_biUnion (show ({A, B, w k, w (k + 1)} : Finset V) ∈ {s ∈ T | A ∈ s} from
      ⟨(hw k).2.2.2.2.2, by simp⟩) (by simp)
  have hrep : ∃ n, ∃ i < n, w i = w n := by
    obtain ⟨i, j, hij, h⟩ := hfinite.exists_lt_map_eq_of_forall_mem (t := Set.range w)
      fun k => mem_range_self k
    exact ⟨j, i, hij, h⟩
  obtain ⟨i, hi, hin⟩ := Nat.find_spec hrep
  have hmin : ∀ a b, a < b → b < Nat.find hrep → w a ≠ w b :=
    fun a b hab hb h => Nat.find_min hrep hb ⟨a, hab, h⟩
  generalize Nat.find hrep = n at hi hin hmin
  have hi0 : i = 0 := by
    by_contra hne
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (show i ≠ 0 from hne)
    have h1 : n ≠ m + 2 := fun h => (hw (m + 1)).2.2.2.2.1 (h ▸ hin)
    have h2 : n ≠ m + 3 := fun h => hw2 (m + 1) (h ▸ hin).symm
    obtain ⟨p, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (show n ≠ 0 by omega)
    rcases hR (w (m + 1)) (w m) (w (m + 2)) (w p) (hsymm _ _ (hw m)) (hw (m + 1))
      (hin ▸ hsymm _ _ (hw p)) with h | h | h
    · exact hw2 m h
    · exact hmin m p (by omega) (by omega) h.symm
    · exact hmin (m + 2) p (by omega) (by omega) h
  subst hi0
  refine ⟨n, w, ⟨hAB, ?_, hin.symm, ?_, fun k _ => (hw k).1, fun k _ => (hw k).2.1,
    fun k _ => (hw k).2.2.2.2.2⟩, rfl⟩
  · by_contra hlt
    rcases (show n = 1 ∨ n = 2 by omega) with rfl | rfl
    · exact (hw 0).2.2.2.2.1 hin
    · exact hw2 0 hin.symm
  · intro a ha b hb h
    rcases lt_trichotomy a b with hab | hab | hab
    · exact absurd h (hmin a b hab hb)
    · exact hab
    · exact absurd h.symm (hmin b a hab ha)

variable {n : ℕ} {v : ℕ → V}

/-- The chart as a map of the box into the polyhedron. -/
def IsEdgeCycle.edgeMap (hv : IsEdgeCycle T A B n v) (q : edgeBox) : polyhedron T :=
  ⟨edgeChart A B n v q, hv.edgeChart_mem_polyhedron q.2⟩

/-- The value of the chart. -/
@[simp] theorem IsEdgeCycle.coe_edgeMap (hv : IsEdgeCycle T A B n v) (q : edgeBox) :
    (hv.edgeMap q : V → ℝ) = edgeChart A B n v q := rfl

variable (hT : IsManifoldComplex T) (hv : IsEdgeCycle T A B n v)
  (hedge : ∀ g, g ≠ A → g ≠ B → (∃ s ∈ T, ({A, B, g} : Finset V) ⊆ s) →
    {s ∈ T | ({A, B, g} : Finset V) ⊆ s}.ncard = 2)
include hT hv hedge

omit hT in
/-- The chart has its values in the interior. -/
theorem IsEdgeCycle.edgeChart_mem_interiorPart {q : ℝ × ℝ × ℝ} (hq : q ∈ edgeBox) :
    edgeChart A B n v q ∈ interiorPart T := by
  refine ⟨hv.edgeChart_mem_polyhedron hq, fun F hF h1 hmem => ?_⟩
  obtain ⟨hA, hB⟩ := hv.pos_edgeChart hq
  have hAF : A ∈ F := by_contra fun h => hA.ne' (hmem.1 A h)
  have hBF : B ∈ F := by_contra fun h => hB.ne' (hmem.1 B h)
  obtain ⟨g, hg, hgn⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := ({A, B} : Finset V))
    (t := F) (by rw [Finset.card_pair hv.ne, hF]; omega)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hgn
  have e : F = {A, B, g} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      exacts [hAF, hBF, hg]
    · rw [hF, Finset.card_eq_three.2 ⟨A, B, g, hv.ne, Ne.symm hgn.1, Ne.symm hgn.2, rfl⟩]
  subst e
  obtain ⟨s, hs⟩ := Set.nonempty_of_ncard_ne_zero (by rw [h1]; exact one_ne_zero)
  have := hedge g hgn.1 hgn.2 ⟨s, hs.1, hs.2⟩
  omega

/-- **The chart along the edge is an open embedding of the box.** -/
theorem IsEdgeCycle.isOpenEmbedding_edgeMap : IsOpenEmbedding hv.edgeMap := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    (hv.continuousOn_edgeChart.domRestrict.subtype_mk _)
    (fun q q' h => Subtype.ext (hv.injOn_edgeChart q.2 q'.2 (congrArg Subtype.val h)))
    fun U hU => ?_
  let e₀ := (EuclideanSpace.equiv (Fin 3) ℝ).toHomeomorph
  let Φ : EuclideanSpace ℝ (Fin 3) → ℝ × ℝ × ℝ := fun x => (x 0, x 1, x 2)
  have hΦc : Continuous Φ := by fun_prop
  have hΦi : Function.Injective Φ := fun x y h => by
    simp only [Φ, Prod.ext_iff] at h
    ext i
    fin_cases i <;> simp_all
  have hΦs : Function.Surjective Φ := fun q =>
    ⟨e₀.symm ![q.1, q.2.1, q.2.2], by simp [Φ, e₀]⟩
  obtain ⟨W, hW, rfl⟩ := hU
  classical
  let G : EuclideanSpace ℝ (Fin 3) → polyhedron T := fun x =>
    if h : Φ x ∈ edgeBox then hv.edgeMap ⟨Φ x, h⟩ else hv.edgeMap ⟨(1 / 2, 0, 0), by
      refine ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩⟩
  have hG : ∀ x, (h : Φ x ∈ edgeBox) → G x = hv.edgeMap ⟨Φ x, h⟩ := fun x h => dif_pos h
  have himage : hv.edgeMap '' (Subtype.val ⁻¹' W) = G '' (Φ ⁻¹' (edgeBox ∩ W)) := by
    ext y
    constructor
    · rintro ⟨⟨q, hq⟩, hqW, rfl⟩
      obtain ⟨x, rfl⟩ := hΦs q
      exact ⟨x, ⟨hq, hqW⟩, hG x hq⟩
    · rintro ⟨x, ⟨hx, hxW⟩, rfl⟩
      exact ⟨⟨Φ x, hx⟩, hxW, (hG x hx).symm⟩
  rw [himage]
  refine isOpen_image_of_charts ((isOpen_edgeBox.inter hW).preimage hΦc) ?_
    (fun x hx y hy h => hΦi ?_) fun x hx => ?_
  · rw [IsInducing.subtypeVal.continuousOn_iff]
    refine (hv.continuousOn_edgeChart.comp hΦc.continuousOn fun x hx => hx.1).congr fun x hx => ?_
    simp [hG x hx.1]
  · have := congrArg Subtype.val h
    rw [hG x hx.1, hG y hy.1] at this
    exact hv.injOn_edgeChart hx.1 hy.1 this
  · refine hT.exists_chart (G x) ?_
    rw [hG x hx.1]
    exact hv.edgeChart_mem_interiorPart hedge hx.1

/-- **The cycle has every tetrahedron at the edge.** -/
theorem IsEdgeCycle.exists_tetra_eq {s : Finset V} (hs : s ∈ T) (hA : A ∈ s) (hB : B ∈ s) :
    ∃ i < n, s = {A, B, v i, v (i + 1)} := by
  have hc := hT.card_eq s hs
  have hAB : ({A, B} : Finset V) ⊆ s := by
    intro x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (rfl | rfl) <;> assumption
  -- points of the open tetrahedron near the middle of the edge
  have h0 : ((1 : ℝ) / 2, (0 : ℝ), (0 : ℝ)) ∈ edgeBox := by
    refine ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
  obtain ⟨O, hO, hOe⟩ :=
    isOpen_induced_iff.1 (hv.isOpenEmbedding_edgeMap hT hedge).isOpen_range
  set P := edgeChart A B n v (1 / 2, 0, 0) with hP
  have hPO : P ∈ O := by
    have : hv.edgeMap ⟨_, h0⟩ ∈ Subtype.val ⁻¹' O := hOe ▸ mem_range_self _
    exact this
  have hPe : P = edgePoint A B (1 / 2) := by
    have := hv.three_le
    have e := hv.edgeChart_apply (i := 0) (t := 1 / 2) (m := 0) (σ := 0) (by omega) le_rfl
    rw [edgePlane_origin] at e
    rw [hP, show ((1 : ℝ) / 2, (0 : ℝ), (0 : ℝ)) = (1 / 2, (0 : ℝ × ℝ)) from rfl, e,
      sectorPoint_zero, if_pos le_rfl, collarPoint_zero]
  have hPcell : P ∈ cell s := by
    rw [hPe]
    refine ⟨fun u hu => ?_, fun u => ?_, ?_⟩
    · simp [edgePoint, show u ≠ A by rintro rfl; exact hu hA, show u ≠ B by rintro rfl; exact hu hB]
    · simp only [edgePoint, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      split_ifs <;> norm_num
    · rw [← Finset.sum_subset hAB fun u _ hu => ?_, Finset.sum_pair hv.ne]
      · simp [edgePoint, hv.ne, hv.ne.symm]
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
        simp [edgePoint, hu.1, hu.2]
  have htend : Filter.Tendsto (fun δ => radial s (1 - δ) P) (𝓝[>] (0 : ℝ)) (𝓝 P) := by
    have hcont : Continuous fun δ : ℝ => radial s (1 - δ) P := by
      unfold radial
      fun_prop
    have := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa [radial] using this
  obtain ⟨δ, hδO, hδ⟩ := ((htend.eventually (hO.mem_nhds hPO)).and
    (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 from one_pos))).exists
  have hwcell := radial_mem_cell hPcell (sub_nonneg.2 hδ.2.le) (sub_le_self 1 hδ.1.le)
  have hmem : (⟨_, mem_iUnion₂.2 ⟨s, hs, hwcell⟩⟩ : polyhedron T) ∈ range hv.edgeMap := by
    rw [← hOe]
    exact hδO
  obtain ⟨q, hq⟩ := hmem
  obtain ⟨i, hi, m, hm, σ, hσ, -, e⟩ := hv.exists_coordinates q.2
  refine ⟨i, hi, Finset.eq_of_subset_of_card_le (fun u hu => by_contra fun hu' => ?_)
    (by rw [hv.card_eq hi, hc])⟩
  have hzero := (hv.sectorPoint_mem_cell hi (Ioo_subset_Icc_self q.2.1) (Ioo_subset_Icc_self hm)
    (Ico_subset_Icc_self hσ)).1 u hu'
  rw [← e, show edgeChart A B n v q = radial s (1 - δ) P from congrArg Subtype.val hq] at hzero
  simp only [radial, Pi.add_apply, Pi.smul_apply, smul_eq_mul, centre_of_mem hu, hc,
    sub_sub_cancel] at hzero
  push_cast at hzero
  nlinarith [mul_nonneg (sub_nonneg.2 hδ.2.le) (hPcell.2.1 u), hδ.1]

end EquivariantSphere
