/-
Oriented charts around the points of complexes modelled on defect data.
-/
import Canon.Lemmas.DefectTQFT.Bord.StrataAdjacency
import Canon.Lemmas.DefectTQFT.SmoothBord.ModelChart
import Canon.Lemmas.FurtherTheory.PointDefects.Rays

/-!
# The strata of a modelled complex are oriented topological manifolds

The stratum of a vertex that is modelled on defect data has an oriented chart around it.  As every
point is a vertex of some triangulation, so has the stratum of every point in the open star of a
modelled vertex.

## Main results

* `DefectTQFT.StratifiedComplex.exists_isOriented_of_isModelledAt`: charts at modelled vertices.
* `DefectTQFT.StratifiedComplex.exists_isOriented`: charts at all points near them.
-/

open Filter Topology SignedModel OrientedStratified Finset
open scoped Manifold

noncomputable section

universe u

namespace DefectTQFT.StratifiedComplex

variable {n c k : ℕ} {L : Fin (n + 1) → Type u} {P Q : StratifiedComplex L c} {v : ℕ}

/-- The complexes `P` and `Q` have the same simplices with the same data around the vertex `v`. -/
structure AgreeAround (P Q : StratifiedComplex L c) (v : ℕ) : Prop where
  label_eq : ∀ s, v ∈ s → P.label s = Q.label s
  orient_eq : ∀ s, v ∈ s → P.IsTop s → P.orient s = Q.orient s

namespace AgreeAround

theorem symm (h : AgreeAround P Q v) : AgreeAround Q P v :=
  ⟨fun s hs => (h.label_eq s hs).symm, fun s hs ⟨x, hx, hc⟩ =>
    (h.orient_eq s hs ⟨x, (h.label_eq s hs).trans hx, hc⟩).symm⟩

theorem mem_faces (h : AgreeAround P Q v) {w : P.Space} (hw : 0 < w.1 v) :
    P.support w.1 ∈ Q.faces := by
  have hv := (ne_zero_iff_mem_support w v).1 hw.ne'
  rw [StratifiedComplex.mem_faces, ← h.label_eq _ hv]
  exact w.2.2.2.1

theorem mem_points (h : AgreeAround P Q v) {w : P.Space} (hw : 0 < w.1 v) : w.1 ∈ Q.points :=
  mem_points_of_mem_faces (h.mem_faces hw) w.2.1 (fun _ => eq_zero_of_support_subset w subset_rfl)
    (sum_eq_one P w (filter_subset _ _) subset_rfl)

theorem support_eq (h : AgreeAround P Q v) {w : P.Space} (hw : 0 < w.1 v) :
    Q.support w.1 = P.support w.1 := by
  ext u
  rw [← ne_zero_iff_mem_support w, ← ne_zero_iff_mem_support ⟨w.1, h.mem_points hw⟩]

theorem mem_indexSet (h : AgreeAround P Q v) {i : ℕ} {w : P.Space} (hw : 0 < w.1 v)
    (hi : w ∈ P.indexSet i) : ⟨w.1, h.mem_points hw⟩ ∈ Q.indexSet i := by
  obtain ⟨y, hy, hyi⟩ := hi
  refine ⟨y, ?_, hyi⟩
  rw [labelAt, h.support_eq hw, ← h.label_eq _ ((ne_zero_iff_mem_support w v).1 hw.ne')]
  exact hy

/-- The common part of the strata of one index. -/
def homeomorph (h : AgreeAround P Q v) (i : ℕ) :
    {w : P.indexSet i | 0 < w.1.1 v} ≃ₜ {w : Q.indexSet i | 0 < w.1.1 v} where
  toFun w := ⟨⟨⟨w.1.1.1, h.mem_points w.2⟩, h.mem_indexSet w.2 w.1.2⟩, w.2⟩
  invFun w := ⟨⟨⟨w.1.1.1, h.symm.mem_points w.2⟩, h.symm.mem_indexSet w.2 w.1.2⟩, w.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem exists_openPartialHomeomorph (h : AgreeAround P Q v) {i : ℕ} {w : P.indexSet i}
    (hw : 0 < w.1.1 v) : ∃ b : OpenPartialHomeomorph (P.indexSet i) (Q.indexSet i),
      (∀ z, z ∈ b.source ↔ 0 < z.1.1 v) ∧ ∀ z ∈ b.source, (b z).1.1 = z.1.1 := by
  have ho (K : StratifiedComplex L c) : IsOpen {z : K.indexSet i | 0 < z.1.1 v} :=
    isOpen_lt continuous_const ((continuous_apply v).comp
      (continuous_subtype_val.comp continuous_subtype_val))
  let U : TopologicalSpace.Opens (P.indexSet i) := ⟨_, ho P⟩
  let V : TopologicalSpace.Opens (Q.indexSet i) := ⟨_, ho Q⟩
  let d := U.openPartialHomeomorphSubtypeCoe ⟨⟨w, hw⟩⟩
  let e := V.openPartialHomeomorphSubtypeCoe ⟨h.homeomorph i ⟨w, hw⟩⟩
  refine ⟨d.symm ≫ₕ ((h.homeomorph i).toOpenPartialHomeomorph ≫ₕ e), fun z => ?_, fun z hz => ?_⟩
  · simp [d, e, U]
  · exact congrArg (fun z : P.indexSet i => z.1.1) (d.right_inv hz.1)

end AgreeAround

/-- A complex agrees around a vertex with the cone on its link. -/
theorem agreeAround_coneOver {x : Σ i, L i} (hx : P.label {v} = some x) (hk : k + c = x.1)
    (h0 : 0 < k) : AgreeAround P (coneOver (P.link v) v x (by omega)) v := by
  have hlab : ∀ s, v ∈ s → s ≠ {v} → (P.link v).label (s.erase v) = P.label s := fun s hs hne => by
    change (if v ∈ s.erase v ∨ s.erase v = ∅ then none else P.label (insert v (s.erase v))) = _
    rw [if_neg, insert_erase hs]
    rintro (h | h)
    · exact notMem_erase v s h
    · exact ((erase_eq_empty_iff _ _).1 h).elim (fun h' => notMem_empty v (h' ▸ hs)) hne
  have hcone : ∀ s, v ∈ s → P.label s = (coneOver (P.link v) v x (by omega)).label s :=
    fun s hs => by
      rw [label_coneOver]
      split_ifs with h
      · rw [h, hx]
      · exact (hlab s hs h).symm
  refine ⟨hcone, fun s hs ⟨y, hy, hc⟩ => ?_⟩
  have hne : s ≠ {v} := by
    rintro rfl
    obtain rfl := Option.some_inj.1 (hx.symm.trans hy)
    rw [card_singleton] at hc
    omega
  have hf : s.erase v ∈ (P.link v).faces := by
    rw [mem_faces, hlab s hs hne, hy]
    rfl
  rw [orient_coneOver ⟨y, (hcone s hs).symm.trans hy, hc⟩ hne, orient_link ((isTop_link hf).2
    (by rw [insert_erase hs]; exact ⟨y, hy, hc⟩)), insert_erase hs, mul_assoc,
    Int.units_mul_self, mul_one]

variable {Z Z' : Type*} [TopologicalSpace Z] [TopologicalSpace Z'] {C : Set (Fin k → ℝ)}

/-- An oriented chart of a complex is one of another complex that has the same data there. -/
theorem IsOriented.trans {f : Z → P.Space} {e : OpenPartialHomeomorph Z (SignedModel C)}
    (he : P.IsOriented f e) {f' : Z' → Q.Space} {b : OpenPartialHomeomorph Z' Z}
    (hb : ∀ z ∈ b.source, (f' z).1 = (f (b z)).1)
    (hs : ∀ z ∈ b.source, P.support (f' z).1 = Q.support (f' z).1)
    (ho : ∀ z ∈ b.source, Q.IsTop (Q.support (f' z).1) → P.IsTop (Q.support (f' z).1) ∧
      P.orient (Q.support (f' z).1) = Q.orient (Q.support (f' z).1)) :
    Q.IsOriented f' (b ≫ₕ e) := by
  intro s hsc hsQ z hz hzs hi
  subst hzs
  obtain ⟨g, hg, hgy⟩ := he hsc (ho z hz.1 hsQ).1 (b z) hz.2 (by rw [← hb z hz.1, hs z hz.1]) hi
  refine ⟨g, (ho z hz.1 hsQ).2 ▸ hg, ?_⟩
  filter_upwards [(b.continuousAt hz.1).eventually hgy, b.open_source.mem_nhds hz.1] with y hy hyb
  rw [hb y hyb]
  exact hy

/-- The points of a stratum of dimension zero have oriented charts. -/
theorem exists_isOriented_of_eq {w : P.indexSet c} (hw : w.1.1 = Pi.single v 1) :
    ∃ e : OpenPartialHomeomorph (P.indexSet c) (SignedModel (fullSpace 0)),
      w ∈ e.source ∧ P.IsOriented Subtype.val e := by
  have hws := support_eq_singleton hw
  have hone : ∀ z : P.indexSet c, 0 < z.1.1 v → z = w := fun z hz => by
    obtain ⟨y, hy, hyx⟩ := z.2
    have hzv : {v} ⊆ P.support z.1.1 :=
      singleton_subset_iff.2 ((ne_zero_iff_mem_support z.1 v).1 hz.ne')
    have hzs := (eq_of_subset_of_card_le hzv (by
      have := P.card_le hy
      rw [card_singleton]
      omega)).symm
    exact Subtype.ext (eq_of_simplexCoords_eq (card_singleton v) hzs.subset hws.subset
      (hzs ▸ z.1.2.2.2.1) (Subsingleton.elim _ _))
  have hw1 : IsOpen {w} := by
    convert isOpen_lt continuous_const ((continuous_apply v).comp (continuous_subtype_val.comp
      continuous_subtype_val) : Continuous fun z : P.indexSet c => z.1.1 v) using 1
    ext z
    exact ⟨fun h => by rw [show z = w from h]; simp [hw], hone z⟩
  refine ⟨{ toPartialEquiv := PartialEquiv.single w (P.orient {v}, ⟨0, Set.mem_univ _⟩)
            open_source := hw1
            open_target := isOpen_discrete _
            continuousOn_toFun := continuousOn_singleton _ _
            continuousOn_invFun := continuousOn_singleton _ _ }, rfl,
    fun s hs hsP z hz hzs hi => ⟨_root_.id, ?_, ?_⟩⟩
  · obtain rfl : z = w := hz
    convert hasLocalDegree_id _ using 1
    rw [← hzs, hws]
    exact Int.units_mul_self _
  · exact Eventually.of_forall fun y => Subsingleton.elim _ _

/-- A modelled vertex has an oriented chart of its stratum. -/
theorem exists_isOriented_of_isModelledAt {adj : ∀ i : Fin n, L i.castSucc → ℤˣ → Class L (i + 1)}
    (h : IsModelledAt adj P v) {i : ℕ} {w : P.indexSet i} (hw : w.1.1 = Pi.single v 1) :
    ∃ (k : ℕ) (_ : k + c = i) (e : OpenPartialHomeomorph (P.indexSet i)
      (SignedModel (fullSpace k))), w ∈ e.source ∧ P.IsOriented Subtype.val e := by
  obtain ⟨x, o, hx, hc, hmod⟩ := h
  obtain ⟨S, ⟨E⟩⟩ : ∃ S, Equivalent (P.link v) (joinSphere (c + 1) x o S) := by
    rcases hmod with ⟨-, -, hE⟩ | ⟨i, y, ε, S, rfl, -, -, -, -, hE⟩
    exacts [⟨_, hE⟩, ⟨_, hE⟩]
  obtain rfl : (x.1 : ℕ) = i := by
    obtain ⟨y, hy, rfl⟩ := w.2
    rw [labelAt, support_eq_singleton hw, hx] at hy
    rw [Option.some_inj.1 hy]
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hc
  rcases k.eq_zero_or_pos with rfl | h0
  · obtain rfl : c = x.1 := by omega
    obtain ⟨e, he⟩ := exists_isOriented_of_eq hw
    exact ⟨0, Nat.zero_add _, e, he⟩
  have hA := agreeAround_coneOver hx hk.symm h0
  have hwv : 0 < w.1.1 v := by simp [hw]
  obtain ⟨b, hbs, hb⟩ := hA.exists_openPartialHomeomorph hwv
  have hv : v ∉ (P.link v).vertices := fun h => (mem_faces_link.1 h).1 (mem_singleton_self v)
  have ha : 2 * (k + 1) ∉ (joinSphere (c + 1) x o S).vertices := fun h => by
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 h
    have := mem_range.1 ((label_joinSphere_eq hy).2.1.subset
      (mem_evenPart.2 (mem_singleton_self (2 * (k + 1)))))
    omega
  obtain ⟨F, hF, -⟩ := exists_iso_coneOver E hv ha x hc
  have hlab : ∀ z, z ∈ (coneOver (P.link v) v x hc).indexSet x.1 ↔
      F.toHomeomorph z ∈ (modelCone x o S hk.symm).indexSet x.1 := fun z => by
    simp only [indexSet, Set.mem_ofPred_eq, F.labelAt_eq]
  let G := F.toHomeomorph.subtype hlab
  have hG := (isOriented_modelChart (x := x) (o := o) (S := S) (hk := hk.symm) h0).comp_iso
    (isPart_subtype hk.symm) F.symm
  refine ⟨k, hk.symm, (b ≫ₕ G.toOpenPartialHomeomorph) ≫ₕ modelChart x o S hk.symm (o * (-1) ^ k),
    ⟨⟨(hbs w).2 hwv, Set.mem_univ _⟩, ?_⟩, hG.trans (fun z hz => ?_)
      (fun z hz => hA.support_eq ((hbs z).1 hz.1)) fun z hz hT => ?_⟩
  · change 0 < (F.toHomeomorph (b w).1).1 (2 * (k + 1))
    rw [hF _ (by rw [hb w ((hbs w).2 hwv), hw, Pi.single_eq_same]), Pi.single_eq_same]
    exact one_pos
  · change _ = (F.toHomeomorph.symm (F.toHomeomorph (b z).1)).1
    rw [F.toHomeomorph.symm_apply_apply, hb z hz.1]
  · have hzv : 0 < z.1.1 v := (hbs z).1 hz.1
    have hvs := (ne_zero_iff_mem_support z.1 v).1 hzv.ne'
    obtain ⟨y, hy, hyc⟩ := hT
    exact ⟨⟨y, (hA.label_eq _ hvs).symm.trans hy, hyc⟩, (hA.orient_eq _ hvs ⟨y, hy, hyc⟩).symm⟩

/-- Every point in the open star of a modelled vertex has an oriented chart of its stratum. -/
theorem exists_isOriented {D : DefectData.{u} n} {P : StratifiedComplex D.Label c} {a : ℕ}
    (ha : IsModelledAt D.adjacency P a) {i : ℕ} {w : P.indexSet i} (hw : 0 < w.1.1 a) :
    ∃ (k : ℕ) (_ : k + c = i) (e : OpenPartialHomeomorph (P.indexSet i)
      (SignedModel (fullSpace k))), w ∈ e.source ∧ P.IsOriented Subtype.val e := by
  obtain ⟨R, E, m, x, hm, hx, hxw⟩ := FurtherTheory.PointDefects.exists_vertex_at w.1
  have hmod := FurtherTheory.PointDefects.isModelledAt_of_iso E ha x hx (by rwa [hxw])
  have hlab : ∀ z, z ∈ P.indexSet i ↔ E.toHomeomorph.symm z ∈ R.indexSet i := fun z => by
    have h := E.labelAt_eq (E.toHomeomorph.symm z)
    rw [E.toHomeomorph.apply_symm_apply] at h
    simp only [indexSet, Set.mem_ofPred_eq, h]
  have hxi : E.toHomeomorph.symm w.1 = x := by rw [← hxw, E.toHomeomorph.symm_apply_apply]
  obtain ⟨k, hk, e, hxe, he⟩ := exists_isOriented_of_isModelledAt hmod
    (w := ⟨x, hxi ▸ (hlab w.1).1 w.2⟩) hx
  refine ⟨k, hk, (E.toHomeomorph.symm.subtype hlab).toOpenPartialHomeomorph ≫ₕ e,
    ⟨Set.mem_univ _, ?_⟩, (he.comp_iso (isPart_subtype hk) E).trans (fun z _ => ?_)
      (fun _ _ => rfl) fun _ _ h => ⟨h, rfl⟩⟩
  · change E.toHomeomorph.symm.subtype hlab w ∈ e.source
    rwa [show E.toHomeomorph.symm.subtype hlab w = ⟨x, _⟩ from Subtype.ext hxi]
  · exact congrArg Subtype.val (E.toHomeomorph.apply_symm_apply z.1).symm

end DefectTQFT.StratifiedComplex
