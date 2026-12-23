/-
Homeomorphisms of labelled complexes made piecewise linear along edges.
-/
import Canon.Lemmas.DefectTQFT.Bord.EdgeSlide
import Canon.Lemmas.DefectTQFT.Bord.TopIso
import Canon.Surface.ConjugacyProblem.Proofs.Encoded.EdgeArc
import Canon.Surface.ConjugacyProblem.Proofs.Encoded.ListComplex

/-!
# Homeomorphisms made piecewise linear along edges

A homeomorphism of labelled complexes that takes edges into edges becomes piecewise linear on them
by an isotopy which keeps every open simplex: on each edge it is followed by an increasing map, and
these maps extend to isotopies of the complex.

## Main results

* `DefectTQFT.StratifiedComplex.exists_slide`: the increasing map of an edge.
* `DefectTQFT.StratifiedComplex.exists_isotopy_isPLOn_lines`: the isotopy.
-/

open Set DecompositionSpace Canon NormalSurfaces.Conjugacy
open scoped unitInterval

universe u

namespace DefectTQFT.StratifiedComplex

variable {n c : ℕ} {L : Fin (n + 1) → Type u} {P Q : StratifiedComplex L c} {a b N : ℕ}

/-- The first coordinates of a point. -/
def restrictTo (N : ℕ) : (ℕ → ℝ) →ₗ[ℝ] Fin (N + 1) → ℝ := LinearMap.funLeft ℝ ℝ (↑)

/-- A point on an edge lies on an edge of the full simplex. -/
theorem restrictTo_mem_edgeUnion (hP : ∀ v ∈ P.vertexFinset, v < N + 1) {x : P.Space}
    (hx : (P.support x.1).card ≤ 2) :
    restrictTo N x.1 ∈ edgeUnion (listComplex (N, [List.range (N + 1)])) := by
  let s : Finset (Fin (N + 1)) := Finset.univ.filter fun i => (i : ℕ) ∈ P.support x.1
  have hs : s.card ≤ 2 := (Finset.card_le_card_of_injOn (fun i : Fin (N + 1) => (i : ℕ))
    (fun i hi => (Finset.mem_filter.1 hi).2) Fin.val_injective.injOn).trans hx
  refine mem_iUnion₂.2 ⟨s.map unitVertex, ⟨(mem_faces_listComplex _).2 ⟨?_, _,
    List.mem_singleton_self _, fun i _ => List.mem_range.2 i.2⟩, (Finset.card_map _).trans_le hs⟩,
    (convexHull_map_unitVertex _).symm.subset ⟨⟨fun i => x.2.1 i, ?_⟩, fun i hi => ?_⟩⟩
  · obtain ⟨v, hv⟩ := P.nonempty_of_mem_faces x.2.2.2.1
    exact ⟨⟨v, hP v (mem_support.1 hv).1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hv⟩⟩
  · refine (Fin.sum_univ_eq_sum_range x.1 (N + 1)).trans (Eq.trans ?_ x.2.2.2.2)
    exact (Finset.sum_subset (fun v hv => Finset.mem_range.2 (hP v hv))
      fun v _ hv => x.2.2.1 v hv).symm
  · exact eq_zero_of_support_subset x subset_rfl fun h =>
      hi (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)

theorem continuous_restrictTo : Continuous (restrictTo N) :=
  continuous_pi fun i => continuous_apply (i : ℕ)

theorem eq_of_restrictTo_eq (hP : ∀ v ∈ P.vertexFinset, v < N + 1) {x y : P.Space}
    (h : restrictTo N x.1 = restrictTo N y.1) : x = y :=
  Subtype.ext (funext fun v => by
    by_cases hv : v < N + 1
    · exact congrFun h ⟨v, hv⟩
    · have h0 : v ∉ P.vertexFinset := fun h => hv (hP v h)
      rw [x.2.2.1 v h0, y.2.2.1 v h0])

/-- A homeomorphism is piecewise linear on the preimage of an edge after an increasing map of the
edge. -/
theorem exists_slide (g : P.Space ≃ₜ Q.Space) (hab : a ≠ b) (hQ : {a, b} ∈ Q.faces)
    (hg : ∀ x, Q.support (g x).1 ⊆ {a, b} → (P.support x.1).card ≤ 2) :
    ∃ k : I → I, Continuous k ∧ k 0 = 0 ∧ k 1 = 1 ∧ StrictMono k ∧
      ∃ A : Finset ((ℕ → ℝ) →ᵃ[ℝ] (ℕ → ℝ)), ∀ (x : P.Space) (u : I),
        g x = edgePoint hab hQ u → ∃ α ∈ A, (edgePoint hab hQ (k u)).1 = α x.1 := by
  classical
  obtain ⟨N, hN⟩ : ∃ N, ∀ v ∈ P.vertexFinset ∪ Q.vertexFinset, v < N + 1 :=
    ⟨(P.vertexFinset ∪ Q.vertexFinset).sup id, fun v hv => Nat.lt_succ_of_le
      (Finset.le_sup (f := id) hv)⟩
  have hb : b < N + 1 := hN b (Finset.mem_union_right _ (Q.subset_vertexFinset hQ (by simp)))
  have hP : ∀ v ∈ P.vertexFinset, v < N + 1 := fun v hv => hN v (Finset.mem_union_left _ hv)
  have hQ' : ∀ v ∈ Q.vertexFinset, v < N + 1 := fun v hv => hN v (Finset.mem_union_right _ hv)
  let r := restrictTo N
  have hr : Continuous r := continuous_restrictTo
  let e : I → Q.Space := fun u => edgePoint hab hQ u
  have he : Continuous e := continuous_edgePoint.comp continuous_subtype_val
  have hei : Function.Injective e := fun u v h => Subtype.ext (injOn_edgePoint u.2 v.2 h)
  have heb : ∀ u : I, (edgePoint hab hQ u).1 b = u := fun u => by
    simp [edgePoint_val u.2.1 u.2.2, hab.symm]
  have hsupp : ∀ u, Q.support (e u).1 ⊆ {a, b} := fun u v hv => by
    by_contra h
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
    exact (mem_support.1 hv).2 (by simp [e, edgePoint_val u.2.1 u.2.2, h.1, h.2])
  let γ : C(I, Fin (N + 1) → ℝ) := ⟨fun u => r (g.symm (e u)).1, by fun_prop⟩
  let γ' : C(I, Fin (N + 1) → ℝ) := ⟨fun u => r (e u).1, by fun_prop⟩
  have hγ : Function.Injective γ := fun u v h =>
    hei (g.symm.injective (eq_of_restrictTo_eq hP h))
  have hγ' : Function.Injective γ' := fun u v h => hei (eq_of_restrictTo_eq hQ' h)
  have hfin := finite_faces_listComplex (N, [List.range (N + 1)])
  obtain ⟨f, hf, hf0, hf1⟩ := exists_bijOn_arc hfin hfin hγ hγ'
    (range_subset_iff.2 fun u => restrictTo_mem_edgeUnion hP (hg _ (by simpa using hsupp u)))
    (range_subset_iff.2 fun u => restrictTo_mem_edgeUnion hQ'
      ((Finset.card_le_card (hsupp u)).trans Finset.card_le_two))
  choose k hk using fun u => hf.bijOn.mapsTo (mem_range_self u)
  have hk0 : k 0 = 0 := hγ' ((hk 0).trans hf0)
  have hk1 : k 1 = 1 := hγ' ((hk 1).trans hf1)
  have hkc : Continuous k := (γ'.continuous.isClosedEmbedding hγ').isEmbedding.continuous_iff.2 (by
    rw [show γ' ∘ k = f ∘ γ from funext hk]
    exact hf.isPiecewiseAffineOn.1.comp_continuous γ.continuous mem_range_self)
  have hki : Function.Injective k := fun u v h => hγ (hf.bijOn.injOn (mem_range_self u)
    (mem_range_self v) ((hk u).symm.trans ((congrArg γ' h).trans (hk v))))
  refine ⟨k, hkc, hk0, hk1, (hkc.strictMono_of_inj hki).resolve_right fun h => ?_, ?_⟩
  · have := h (zero_lt_one (α := I))
    rw [hk0, hk1] at this
    exact this.not_gt zero_lt_one
  obtain ⟨A, hA, hAf⟩ := hf.isPiecewiseAffineOn.exists_finite_selection
    (isCompact_range γ.continuous)
  let ea : ℕ → ℝ := Pi.single a 1
  let ρ : (Fin (N + 1) → ℝ) →ₗ[ℝ] ℕ → ℝ := (LinearMap.proj ⟨b, hb⟩).smulRight (Pi.single b 1 - ea)
  let α : ((Fin (N + 1) → ℝ) →ᴬ[ℝ] Fin (N + 1) → ℝ) → (ℕ → ℝ) →ᵃ[ℝ] ℕ → ℝ := fun p =>
    (ρ.toAffineMap.comp ((p : (Fin (N + 1) → ℝ) →ᵃ[ℝ] Fin (N + 1) → ℝ).comp r.toAffineMap)) +
      AffineMap.const ℝ (ℕ → ℝ) ea
  refine ⟨hA.toFinset.image α, fun x u hx => ?_⟩
  have hx' : r x.1 = γ u := by
    show r x.1 = r (g.symm (e u)).1
    rw [show e u = g x from hx.symm, g.symm_apply_apply]
  obtain ⟨p, hp, hpx⟩ := hAf (γ u) (mem_range_self u)
  refine ⟨α p, Finset.mem_image_of_mem α (hA.mem_toFinset.2 hp), ?_⟩
  have h1 : p (r x.1) ⟨b, hb⟩ = k u := by
    rw [hx', ← hpx, ← hk]
    exact heb (k u)
  show (edgePoint hab hQ (k u)).1 = ρ (p (r x.1)) + ea
  rw [show ρ (p (r x.1)) = (k u : ℝ) • (Pi.single b 1 - ea) from
    congrArg (· • (Pi.single b 1 - ea : ℕ → ℝ)) h1]
  funext v
  simp only [edgePoint_val (k u).2.1 (k u).2.2, ea, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
    Pi.single_apply, smul_eq_mul]
  split_ifs <;> ring

/-- **Homeomorphisms made piecewise linear along edges.**  A homeomorphism which takes no point
inside a triangle to a graph `B` of edges becomes piecewise linear over the graph by an isotopy,
which keeps every open simplex and rests away from the edges of `B`. -/
theorem exists_isotopy_isPLOn_lines (g : P.Space ≃ₜ Q.Space) {B : Set (Finset ℕ)}
    (hB : ∀ s ∈ B, s ∈ Q.faces ∧ s.card ≤ 2) (hBs : ∀ s ∈ B, ∀ t ⊆ s, t.Nonempty → t ∈ B)
    (hg : ∀ x, Q.support (g x).1 ∈ B → (P.support x.1).card ≤ 2) :
    ∃ H : SupportedIsotopy Q.Space
        {y | ∃ a b, a ≠ b ∧ {a, b} ∈ B ∧ 1 / 2 < y.1 a + y.1 b ∧ y.1 a ≠ 0 ∧ y.1 b ≠ 0},
      (∀ t y, Q.support (H.slice t y).1 = Q.support y.1) ∧
      IsPLOn (fun x => H.slice 1 (g x)) {x | Q.support (g x).1 ∈ B} := by
  classical
  set O : Set Q.Space :=
    {y | ∃ a b, a ≠ b ∧ {a, b} ∈ B ∧ 1 / 2 < y.1 a + y.1 b ∧ y.1 a ≠ 0 ∧ y.1 b ≠ 0}
  have key : ∀ T : Finset (Finset ℕ), (∀ s ∈ T, s ∈ B ∧ s.card = 2) →
      ∃ (H : SupportedIsotopy Q.Space O) (A : Finset ((ℕ → ℝ) →ᵃ[ℝ] ℕ → ℝ)),
        (∀ t y, Q.support (H.slice t y).1 = Q.support y.1) ∧
        (∀ t y, (∀ s ∈ T, ¬ s ⊆ Q.support y.1) → H.slice t y = y) ∧
        ∀ x, ∀ s ∈ T, Q.support (g x).1 ⊆ s → ∃ α ∈ A, (H.slice 1 (g x)).1 = α x.1 := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact fun _ => ⟨.refl, ∅, fun _ _ => rfl, fun _ _ _ => rfl, by simp⟩
    | insert s T hs ih =>
      intro hT
      obtain ⟨H, A, hH, hHr, hHA⟩ := ih fun u hu => hT u (Finset.mem_insert_of_mem hu)
      obtain ⟨hsB, hs2⟩ := hT s (Finset.mem_insert_self s T)
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hs2
      have hQ := (hB _ hsB).1
      obtain ⟨k, hkc, hk0, hk1, hk, A', hA'⟩ := exists_slide g hab hQ fun x hx =>
        hg x (hBs _ hsB _ hx (Q.nonempty_of_mem_faces (g x).2.2.2.1))
      obtain ⟨H', hH', hH'k⟩ := exists_isotopy_edge hab hQ hkc hk0 hk1 hk
      let H'' : SupportedIsotopy Q.Space O := ⟨H'.track, H'.fst_track, H'.track_zero, fun t y hy =>
        H'.track_of_notMem t y fun h => hy ⟨a, b, hab, hsB, h⟩⟩
      have hH'' : ∀ t y, H''.slice t y = H'.slice t y := fun _ _ => rfl
      have hrest : ∀ t y, ¬ {a, b} ⊆ Q.support y.1 → H'.slice t y = y := fun t y hy =>
        H'.slice_of_notMem t fun h => hy fun v hv => by
          by_contra hn
          have h0 := eq_zero_of_support_subset y subset_rfl hn
          rcases Finset.mem_insert.1 hv with rfl | hv
          · exact h.2.1 h0
          · exact h.2.2 (Finset.mem_singleton.1 hv ▸ h0)
      have hne : ∀ u ∈ T, ¬ u ⊆ {a, b} := fun u hu h => hs (Finset.eq_of_subset_of_card_le h (by
        rw [hs2, (hT u (Finset.mem_insert_of_mem hu)).2]) ▸ hu)
      refine ⟨H.trans H'', A ∪ A', fun t y => ?_, fun t y hy => ?_, fun x u hu hx => ?_⟩
      · rw [H.trans_slice, hH'', hH', hH]
      · rw [H.trans_slice, hHr t y fun u hu => hy u (Finset.mem_insert_of_mem hu), hH'',
          hrest t y (hy _ (Finset.mem_insert_self _ T))]
      · rw [H.trans_slice, hH'']
        rcases Finset.mem_insert.1 hu with rfl | hu
        · rw [hHr 1 (g x) fun u hu h => hne u hu (h.trans hx)]
          have hv := eq_edgePoint (hab := hab) (h := hQ) (g x) hx
          let v : I := ⟨(g x).1 b, (g x).2.1 b, by linarith [add_le_one hab (g x), (g x).2.1 a]⟩
          obtain ⟨α, hα, e⟩ := hA' x v hv
          exact ⟨α, Finset.mem_union_right A hα, by rw [hv, hH'k v, e]⟩
        · obtain ⟨α, hα, e⟩ := hHA x u hu hx
          refine ⟨α, Finset.mem_union_left A' hα, ?_⟩
          rw [hrest, e]
          rw [hH]
          exact fun h => hs (Finset.eq_of_subset_of_card_le (h.trans hx) (by
            rw [hs2, (hT u (Finset.mem_insert_of_mem hu)).2]) ▸ hu)
  have hBf : B.Finite := Q.finite_faces.subset fun s hs => (hB s hs).1
  obtain ⟨H, A, hH, -, hHA⟩ := key (hBf.toFinset.filter fun s => s.card = 2) fun s hs =>
    ⟨hBf.mem_toFinset.1 (Finset.mem_filter.1 hs).1, (Finset.mem_filter.1 hs).2⟩
  let C : ℕ → (ℕ → ℝ) →ᵃ[ℝ] ℕ → ℝ := fun v => AffineMap.const ℝ (ℕ → ℝ) (Pi.single v 1 : ℕ → ℝ)
  refine ⟨H, hH, fun x => ⟨univ, Filter.univ_mem, A ∪ Q.vertexFinset.image C, fun y _ => ?_⟩⟩
  have hy := hB _ y.2
  rcases hy.2.lt_or_eq with h | h
  · obtain ⟨v, hv⟩ := Finset.card_eq_one.1 (le_antisymm (Nat.lt_succ_iff.1 h)
      (Finset.card_pos.2 (Q.nonempty_of_mem_faces hy.1)))
    refine ⟨C v, Finset.mem_union_right _ (Finset.mem_image_of_mem C
      (Q.subset_vertexFinset hy.1 (hv ▸ Finset.mem_singleton_self v))), ?_⟩
    exact eq_single_of_support_subset_singleton _ ((hH 1 (g y.1)).trans hv).le
  · obtain ⟨α, hα, e⟩ := hHA y.1 _ (Finset.mem_filter.2 ⟨hBf.mem_toFinset.2 y.2, h⟩) subset_rfl
    exact ⟨α, Finset.mem_union_left _ hα, e⟩

end DefectTQFT.StratifiedComplex
