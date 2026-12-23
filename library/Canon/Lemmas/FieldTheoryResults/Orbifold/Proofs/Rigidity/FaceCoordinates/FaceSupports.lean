/-
Changes of coordinates supported near the barycentres of the faces.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.FaceCoordinates.CommonFace
import Canon.Lemmas.TopologicalFour.Tower.Squeeze

/-!
# Supports at the faces

Half balls at the barycentres of the faces of all tetrahedra, read in the space, meet only along
glued faces.  They miss the squares of a traced graph, and each trace meets only those of its
own face.  So changes supported in them combine into one.

## Main definitions

* `FieldTheoryResults.Orbifold.Rigidity.FaceCoordinates.faceSupport`: the half ball at a face.
* `FieldTheoryResults.Orbifold.Rigidity.FaceCoordinates.groupSupport`: those at a face and its mate.

## Main results

* `FieldTheoryResults.Orbifold.Rigidity.FaceCoordinates.exists_supportRadius`
* `FieldTheoryResults.Orbifold.Rigidity.FaceCoordinates.exists_combined_change`
-/

open Set Filter Function Metric
open DefectTQFT DefectTQFT.TetraSystem DefectTQFT.DualModel
open scoped Topology

noncomputable section

namespace FieldTheoryResults.Orbifold.Rigidity.FaceCoordinates

variable {W : Type} [TopologicalSpace W] {B : Set W} (T : TetraSystem W B)

/-- The half ball of radius `r` at the barycentre of the face `a`, in the space. -/
def faceSupport (r : ℝ) (a : Fin T.card × Fin 4) : Set W :=
  T.faceMap a '' (closedBall 0 r ∩ {w | 0 ≤ w.2.2})

/-- The half balls at a face and at the face glued to it. -/
def groupSupport (r : ℝ) (a : Fin T.card × Fin 4) : Set W :=
  faceSupport T r a ∪ ⋃ b ∈ T.mate a, faceSupport T r b

/-- The half balls are closed. -/
theorem isClosed_groupSupport [T2Space W] {r : ℝ} (hr : r < 1 / 12) (a : Fin T.card × Fin 4) :
    IsClosed (groupSupport T r a) := by
  have h : ∀ b, IsClosed (faceSupport T r b) := fun b =>
    (((isCompact_closedBall 0 r).inter_right (isClosed_le continuous_const
      (by fun_prop))).image_of_continuousOn ((T.continuousOn_faceMap b).mono
        (inter_subset_inter_left _ (closedBall_subset_ball hr)))).isClosed
  exact (h a).union (isClosed_iUnion_of_finite fun b => isClosed_iUnion_of_finite fun _ => h b)

theorem mem_groupSupport_of_mate {r : ℝ} {a b : Fin T.card × Fin 4} (h : T.mate a = some b) :
    groupSupport T r a = groupSupport T r b := by
  simp [groupSupport, h, T.mate_symm a b h, union_comm]

/-- A point inside the tetrahedron of a face in its half ball. -/
theorem exists_of_chart_mem_faceSupport {r : ℝ} (hr : r < 1 / 12) {k : Fin T.card}
    {p : ℝ × ℝ × ℝ} (hp : p ∈ openTetrahedron) {a : Fin T.card × Fin 4}
    (h : T.chart k p ∈ faceSupport T r a) :
    k = a.1 ∧ ∃ w ∈ closedBall (0 : ℝ × ℝ × ℝ) r, p = faceDiffeo a.2 w := by
  obtain ⟨w, ⟨hw, hw0⟩, e⟩ := h
  rcases T.eq_of_chart_eq_chart (openTetrahedron_subset_openStar hp)
      (faceDiffeo_mem_openStar a.2 (closedBall_subset_ball hr hw) hw0).1 e.symm with
    ⟨e1, e2⟩ | ⟨j, -, -, hj, -⟩
  · exact ⟨e1, w, hw, e2⟩
  · exact absurd hj (hp j).ne'

/-- Near a point of the quarter of a face `c` only the half balls of `c` and of its mate are
met. -/
theorem eq_or_mate_of_mem_faceSupport {r : ℝ} (hr : r < 1 / 12)
    (hq : ∀ j : Fin 4, ∀ w ∈ closedBall (0 : ℝ × ℝ × ℝ) r, faceDiffeo j w ∈ quarterRegion j)
    {c a : Fin T.card × Fin 4} {p : ℝ × ℝ × ℝ} (hp : p ∈ quarterRegion c.2)
    (hp' : p ∈ openTetrahedron ∨ p = faceDiffeo c.2 0)
    (h : T.chart c.1 p ∈ faceSupport T r a) : a = c ∨ T.mate c = some a := by
  rcases hp' with hp' | rfl
  · obtain ⟨e1, w, hw, rfl⟩ := exists_of_chart_mem_faceSupport T hr hp' h
    exact Or.inl (Prod.ext e1.symm (eq_of_mem_quarterRegion (hq a.2 w hw) hp))
  · obtain ⟨w, ⟨hw, hw0⟩, e⟩ := h
    rcases T.eq_of_faceMap_eq (mem_ball_self (by norm_num)) (le_refl (0 : ℝ))
        (closedBall_subset_ball hr hw) hw0 e.symm with ⟨e1, e2⟩ | ⟨hm, -, -⟩
    · exact Or.inl (Prod.ext e1.symm (eq_of_mem_quarterRegion (hq a.2 w hw) (e2 ▸ hp)))
    · exact Or.inr hm

/-- The half balls of a group meet no others. -/
theorem disjoint_groupSupport {r : ℝ} (hr : r < 1 / 12)
    (hq : ∀ j : Fin 4, ∀ w ∈ closedBall (0 : ℝ × ℝ × ℝ) r, faceDiffeo j w ∈ quarterRegion j)
    {a b : Fin T.card × Fin 4} (h : (groupSupport T r a ∩ groupSupport T r b).Nonempty) :
    b = a ∨ T.mate a = some b := by
  have key : ∀ a b, (faceSupport T r a ∩ faceSupport T r b).Nonempty →
      b = a ∨ T.mate a = some b := by
    rintro a b ⟨_, ⟨w, ⟨hw, hw0⟩, rfl⟩, w', ⟨hw', hw0'⟩, e⟩
    rcases T.eq_of_faceMap_eq (closedBall_subset_ball hr hw) hw0 (closedBall_subset_ball hr hw')
        hw0' e.symm with ⟨e1, e2⟩ | ⟨hm, -, -⟩
    · exact Or.inl (Prod.ext e1.symm (eq_of_mem_quarterRegion (hq b.2 w' hw') (e2 ▸ hq a.2 w hw)))
    · exact Or.inr hm
  have hsym : ∀ {a b}, b = a ∨ T.mate a = some b → a = b ∨ T.mate b = some a :=
    fun h => h.imp Eq.symm (T.mate_symm _ _)
  have htr : ∀ {a c b}, T.mate a = some c → (b = c ∨ T.mate c = some b) →
      b = a ∨ T.mate a = some b := fun {a c b} hm h => by
    rcases h with rfl | h
    · exact Or.inr hm
    · exact Or.inl (Option.some_injective _ (h.symm.trans (T.mate_symm a c hm)))
  obtain ⟨x, hxa, hxb⟩ := h
  rcases hxa with hxa | hxa <;> rcases hxb with hxb | hxb
  · exact key a b ⟨x, hxa, hxb⟩
  · obtain ⟨d, hd, hxd⟩ := mem_iUnion₂.1 hxb
    exact hsym (htr hd (hsym (key a d ⟨x, hxa, hxd⟩)))
  · obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.1 hxa
    exact htr hc (key c b ⟨x, hxc, hxb⟩)
  · obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.1 hxa
    obtain ⟨d, hd, hxd⟩ := mem_iUnion₂.1 hxb
    exact htr hc (hsym (htr hd (hsym (key c d ⟨x, hxc, hxd⟩))))

/-- Small half balls lie in the quarters and nearer to the faces than compact sets inside. -/
theorem exists_supportRadius {K : Fin T.card → Set (ℝ × ℝ × ℝ)} (hK : ∀ k, IsCompact (K k))
    (hKo : ∀ k, K k ⊆ openTetrahedron) :
    ∃ r > (0 : ℝ), r < 1 / 12 ∧
      (∀ j : Fin 4, ∀ w ∈ closedBall (0 : ℝ × ℝ × ℝ) r, faceDiffeo j w ∈ quarterRegion j) ∧
      ∀ a, ∀ k, ∀ p ∈ K k, T.chart k p ∉ groupSupport T r a := by
  obtain ⟨R, hR, hR12, hnear⟩ := exists_nearFace
    (isCompact_iUnion hK) (iUnion_subset hKo)
  have hball : closedBall (0 : ℝ × ℝ × ℝ) (R / 2) ⊆ ball 0 R :=
    closedBall_subset_ball (by linarith)
  refine ⟨R / 2, half_pos hR, by linarith, fun j w hw => (hnear j w (hball hw)).1,
    fun a k p hp hmem => ?_⟩
  have key : ∀ b, T.chart k p ∉ faceSupport T (R / 2) b := fun b hb => by
    obtain ⟨-, w, hw, rfl⟩ := exists_of_chart_mem_faceSupport T (by linarith) (hKo k hp) hb
    have h := (hnear b.2 w (hball hw)).2 _ (mem_iUnion.2 ⟨k, hp⟩)
    rw [show (legCoord b.2 (faceDiffeo b.2 w)).2.2 = w.2.2 / 4 from bary_faceDiffeo_self _ _] at h
    exact lt_irrefl _ h
  rcases hmem with h | h
  · exact key a h
  · obtain ⟨b, -, hb⟩ := mem_iUnion₂.1 h
    exact key b hb

/-- **Changes at the faces combined.**  One homeomorphism is each given change near the points
that meet only its half balls and the identity near the points that meet none. -/
theorem exists_combined_change [T2Space W] {r : ℝ} (hr : r < 1 / 12)
    (hq : ∀ j : Fin 4, ∀ w ∈ closedBall (0 : ℝ × ℝ × ℝ) r, faceDiffeo j w ∈ quarterRegion j)
    (e : Fin T.card × Fin 4 → W ≃ₜ W) (hoff : ∀ a, ∀ x ∉ groupSupport T r a, e a x = x)
    (hmate : ∀ a b, T.mate a = some b → e a = e b) :
    ∃ E : W ≃ₜ W,
      (∀ a, EqOn E (e a) (groupSupport T r a)) ∧
      (∀ a x, (∀ b, b ≠ a → T.mate a ≠ some b → x ∉ groupSupport T r b) → E =ᶠ[𝓝 x] e a) ∧
      ∀ x, (∀ b, x ∉ groupSupport T r b) → E =ᶠ[𝓝 x] id ∧ E x = x := by
  let I := {a : Fin T.card × Fin 4 // ∀ b, T.mate a = some b → toLex a < toLex b}
  have hI : ∀ a, (∀ b, T.mate a = some b → toLex a < toLex b) ∨
      ∃ b, T.mate a = some b ∧ ∀ c, T.mate b = some c → toLex b < toLex c := fun a => by
    rcases Option.eq_none_or_eq_some (T.mate a) with h | ⟨b, h⟩
    · exact Or.inl fun b hb => by simp [h] at hb
    · rcases lt_or_gt_of_ne (show toLex a ≠ toLex b from fun e => T.mate_ne a
        (h.trans (congrArg some (toLex.injective e).symm))) with hlt | hlt
      · exact Or.inl fun c hc => by rwa [← Option.some_injective _ (h.symm.trans hc)]
      · refine Or.inr ⟨b, h, fun c hc => ?_⟩
        rwa [← Option.some_injective _ ((T.mate_symm a b h).symm.trans hc)]
  have hd : Pairwise (Function.onFun Disjoint fun i : I => groupSupport T r i.1) := by
    intro i j hij
    rw [Function.onFun, disjoint_iff_inter_eq_empty]
    by_contra hne
    rcases disjoint_groupSupport T hr hq (nonempty_iff_ne_empty.2 hne) with h | h
    · exact hij (Subtype.ext h.symm)
    · exact lt_asymm (i.2 _ h) (j.2 _ (T.mate_symm _ _ h))
  obtain ⟨E, hE, hEoff⟩ := TopologicalFour.exists_homeomorph_of_disjoint_supports hd
    (fun i : I => e i.1) fun i x hx => hoff i.1 x hx
  have hrep : ∀ a, ∃ i : I, groupSupport T r i.1 = groupSupport T r a ∧ e i.1 = e a ∧
      (i.1 = a ∨ T.mate a = some i.1) := fun a => by
    rcases hI a with h | ⟨b, hb, h⟩
    · exact ⟨⟨a, h⟩, rfl, rfl, Or.inl rfl⟩
    · exact ⟨⟨b, h⟩, (mem_groupSupport_of_mate T hb).symm, (hmate a b hb).symm, Or.inr hb⟩
  have heq : ∀ a, EqOn E (e a) (groupSupport T r a) := fun a x hx => by
    obtain ⟨i, h1, h2, -⟩ := hrep a
    rw [← h2]
    exact hE i (h1.symm ▸ hx)
  have hout : ∀ x, (∀ b, x ∉ groupSupport T r b) → E x = x := fun x hx =>
    hEoff x fun h => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact hx i.1 hi
  refine ⟨E, heq, fun a x hx => ?_, fun x hx => ⟨?_, hout x hx⟩⟩
  · have hclosed : ∀ᶠ y in 𝓝 x, ∀ b, b ≠ a → T.mate a ≠ some b → y ∉ groupSupport T r b :=
      eventually_all.2 fun b => by
        by_cases h1 : b = a
        · exact Eventually.of_forall fun y h => absurd h1 h
        by_cases h2 : T.mate a = some b
        · exact Eventually.of_forall fun y _ h => absurd h2 h
        exact mem_of_superset ((isClosed_groupSupport T hr b).isOpen_compl.mem_nhds (hx b h1 h2))
          fun y hy _ _ => hy
    filter_upwards [hclosed] with y hy
    by_cases hya : y ∈ groupSupport T r a
    · exact heq a hya
    · rw [hoff a y hya]
      refine hout y fun b hb => ?_
      by_cases h1 : b = a
      · exact hya (h1 ▸ hb)
      by_cases h2 : T.mate a = some b
      · exact hya ((mem_groupSupport_of_mate T h2).symm ▸ hb)
      exact hy b h1 h2 hb
  · filter_upwards [eventually_all.2 fun b =>
      (isClosed_groupSupport T hr b).isOpen_compl.mem_nhds (hx b)] with y hy
    exact hout y hy

end FieldTheoryResults.Orbifold.Rigidity.FaceCoordinates

end
