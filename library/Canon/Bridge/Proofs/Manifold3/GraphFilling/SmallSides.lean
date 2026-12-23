/-
Seifert fibred domains with small outer sides.
-/
import Canon.Bridge.Proofs.Manifold3.GraphFilling.Attach

/-!
# Seifert fibred domains with small outer sides

A closed orientable irreducible 3-manifold without torsion in its group, without collared tori
injective on fundamental groups and without thin cover by sets with null-homotopic inclusions is
Seifert fibred if it has a connected Seifert fibred domain bounded by collared tori each of which
bounds, outside the domain, a solid torus or a set in a cell.

Route: the inclusion of the domain is not null-homotopic, for then so would be those of the outer
sides, and they would make a cover without three common points. The sets in cells are exchanged
for solid tori one at a time; the tori they bound stay null-homotopic, so none gets a solid torus
or a cell around the domain, and in the end the domain is filled.

## Main results

* `Manifold3.GraphFilling.union_sides_eq_univ`
* `Manifold3.GraphFilling.nonempty_seifertFibration_of_small_sides`
-/

noncomputable section

open Set Function Topology Metric
open Canon (SolidTorus IsTube)
open scoped Manifold

namespace Manifold3.GraphFilling

variable {X : Type} [TopologicalSpace X]

/-- A solid torus with null-homotopic boundary torus is null-homotopic. -/
theorem nullhomotopic_of_isTube {σ : SolidTorus → X} (hσ : IsTube σ)
    (h : (⟨fun t => σ (SolidTorus.boundaryMap t),
      hσ.isEmbedding.continuous.comp SolidTorus.continuous_boundaryMap⟩ :
        C(Canon.Torus, X)).Nullhomotopic) :
    (⟨Subtype.val, continuous_subtype_val⟩ : C(range σ, X)).Nullhomotopic := by
  let τ : C(closedBall (0 : ℂ) 1 × Circle, X) :=
    ⟨fun p => σ (p.2, p.1), hσ.isEmbedding.continuous.comp (by fun_prop)⟩
  let one : C(Circle, closedBall (0 : ℂ) 1 × Circle) :=
    ⟨fun z => ((SolidTorus.boundaryMap (z, 1)).2, z), by fun_prop⟩
  obtain ⟨y, hy⟩ := h.comp_left ⟨fun z : Circle => (z, (1 : Circle)), by fun_prop⟩
  have h1 : (τ.comp one).Homotopic (ContinuousMap.const Circle y) := hy
  have hcore : (⟨fun z => τ (⟨0, mem_closedBall_self zero_le_one⟩, z), by fun_prop⟩ :
      C(Circle, X)).Nullhomotopic := ⟨y, (homotopic_core τ one).symm.trans h1⟩
  let f : C(range σ, closedBall (0 : ℂ) 1 × Circle) :=
    ⟨fun x => ((hσ.isEmbedding.toHomeomorph.symm x).2, (hσ.isEmbedding.toHomeomorph.symm x).1),
      by fun_prop⟩
  obtain ⟨y', hy'⟩ := hcore.comp_left ⟨fun x => (f x).2, by fun_prop⟩
  have hf : τ.comp f = ⟨Subtype.val, continuous_subtype_val⟩ := ContinuousMap.ext fun x =>
    congrArg Subtype.val (hσ.isEmbedding.toHomeomorph.apply_symm_apply x)
  exact ⟨y', hf ▸ (homotopic_core τ f).trans hy'⟩

/-- A set in a cell is null-homotopic. -/
theorem nullhomotopic_of_cell {φ : EuclideanSpace ℝ (Fin 3) → X} (hφ : IsOpenEmbedding φ)
    {W : Set X} (hW : W ⊆ range φ) :
    (⟨Subtype.val, continuous_subtype_val⟩ : C(W, X)).Nullhomotopic := by
  let f : C(W, EuclideanSpace ℝ (Fin 3)) :=
    ⟨fun x => hφ.isEmbedding.toHomeomorph.symm ⟨x, hW x.2⟩,
      hφ.isEmbedding.toHomeomorph.symm.continuous.comp (continuous_subtype_val.subtype_mk _)⟩
  have hf : (⟨φ, hφ.continuous⟩ : C(EuclideanSpace ℝ (Fin 3), X)).comp f =
      ⟨Subtype.val, continuous_subtype_val⟩ := ContinuousMap.ext fun x =>
    congrArg Subtype.val (hφ.isEmbedding.toHomeomorph.apply_symm_apply ⟨_, hW x.2⟩)
  have h := ((id_nullhomotopic (EuclideanSpace ℝ (Fin 3))).comp_right
    (⟨φ, hφ.continuous⟩ : C(EuclideanSpace ℝ (Fin 3), X))).comp_left f
  rw [ContinuousMap.comp_id, hf] at h
  exact h

variable [T2Space X] [SecondCountableTopology X] [CompactSpace X]
  [ConnectedSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]

omit [T2Space X] [SecondCountableTopology X] [CompactSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] in
/-- A domain and closed sets on the outer sides of all its tori make up the space. -/
theorem union_sides_eq_univ {ι : Type*} [Finite ι] {C : Set X} (hC : IsClosed C)
    (hne : C.Nonempty) {e : ι → Canon.Torus × ℝ → X} (he : ∀ i, IsOpenEmbedding (e i))
    (hside : ∀ i p, e i p ∈ C ↔ p.2 ≤ 0) (hfr : frontier C ⊆ ⋃ i, range fun x => e i (x, 0))
    {W : ι → Set X} (hW : ∀ i, IsClosed (W i))
    (hWfr : ∀ i, frontier (W i) ⊆ range fun x => e i (x, 0))
    (hWs : ∀ i p, e i p ∈ W i ↔ 0 ≤ p.2) : C ∪ ⋃ i, W i = univ := by
  have hcl : IsClosed (C ∪ ⋃ i, W i) := hC.union (isClosed_iUnion_of_finite hW)
  have hop : IsOpen (C ∪ ⋃ i, W i) := by
    refine isOpen_iff_mem_nhds.2 fun x hx => ?_
    have hlevn : ∀ i y, C ∪ ⋃ i, W i ∈ 𝓝 (e i (y, 0)) := fun i y =>
      Filter.mem_of_superset ((he i).isOpenMap.range_mem_nhds (y, 0)) <| range_subset_iff.2
        fun p => (le_total p.2 0).imp (hside i p).2 fun h => mem_iUnion.2 ⟨i, (hWs i p).2 h⟩
    rcases hx with hx | hx
    · by_cases hi : x ∈ interior C
      · exact Filter.mem_of_superset (mem_interior_iff_mem_nhds.1 hi) subset_union_left
      · obtain ⟨i, y, rfl⟩ := mem_iUnion.1 (hfr ⟨subset_closure hx, hi⟩)
        exact hlevn i y
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      by_cases hi' : x ∈ interior (W i)
      · exact Filter.mem_of_superset (mem_interior_iff_mem_nhds.1 hi')
          ((subset_iUnion W i).trans subset_union_right)
      · obtain ⟨y, rfl⟩ := hWfr i ⟨subset_closure hi, hi'⟩
        exact hlevn i y
  exact IsClopen.eq_univ ⟨hcl, hop⟩ ⟨_, Or.inl hne.some_mem⟩

omit [T2Space X] [SecondCountableTopology X] [CompactSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] in
/-- The domain is not null-homotopic when its outer sides are null-homotopic as soon as it is. -/
theorem not_nullhomotopic_domain
    (hthin : ∀ (n : ℕ) (U : Fin n → Set X), (∀ a, IsOpen (U a)) → (∀ x, ∃ a, x ∈ U a) →
      (∀ a b c d, b < a → c < b → d < c → U a ∩ U b ∩ U c ∩ U d = ∅) →
      (∀ a, (⟨Subtype.val, continuous_subtype_val⟩ : C(U a, X)).Nullhomotopic) → False)
    {ι : Type*} [Finite ι] {C : Set X} (hC : IsClosed C) (hCc : IsPreconnected C)
    (hne : C.Nonempty) {e : ι → Canon.Torus × ℝ → X} (he : ∀ i, IsOpenEmbedding (e i))
    (hside : ∀ i p, e i p ∈ C ↔ p.2 ≤ 0) (hdis : Pairwise (Disjoint on fun i => range (e i)))
    (hfr : frontier C ⊆ ⋃ i, range fun x => e i (x, 0)) {W : ι → Set X}
    (hW : ∀ i, IsClosed (W i)) (hWfr : ∀ i, frontier (W i) ⊆ range fun x => e i (x, 0))
    (hWs : ∀ i p, e i p ∈ W i ↔ 0 ≤ p.2)
    (hnull : (⟨Subtype.val, continuous_subtype_val⟩ : C(C, X)).Nullhomotopic → ∀ i,
      (⟨Subtype.val, continuous_subtype_val⟩ : C(W i, X)).Nullhomotopic) :
    ¬ (⟨Subtype.val, continuous_subtype_val⟩ : C(C, X)).Nullhomotopic := by
  intro hCn
  have hlev : Pairwise fun i k =>
      Disjoint (range fun x => e i (x, 0)) (range fun x => e k (x, 0)) := fun i k hik =>
    (hdis hik).mono (range_subset_iff.2 fun x => mem_range_self _)
      (range_subset_iff.2 fun x => mem_range_self _)
  have hWd : Pairwise fun i k => Disjoint (W i) (W k) := fun i k hik =>
    CompressibleTorus.disjoint_of_sides hC hCc he hside hlev hik (hW i) (hW k) (hWfr i) (hWfr k)
      (hWs i) (hWs k)
  have hCW : ∀ i, C ∩ W i ⊆ range fun x => e i (x, 0) := fun i =>
    CompressibleTorus.inter_subset_of_sides (he i) hC hCc (hWfr i) (hside i) (hWs i)
  have hA : C ∪ ⋃ i, W i = univ := union_sides_eq_univ hC hne he hside hfr hW hWfr hWs
  -- the cover by the open parts and the collars
  have := Fintype.ofFinite ι
  let V : Option ι ⊕ ι → Set X :=
    Sum.elim (fun o => o.elim (interior C) fun i => interior (W i)) fun i => range (e i)
  let m := Fintype.equivFin (Option ι ⊕ ι)
  have hV : ∀ o o', o ≠ o' → Disjoint (V (Sum.inl o)) (V (Sum.inl o')) := by
    have h : ∀ i, Disjoint (interior C) (interior (W i)) := fun i => by
      refine disjoint_left.2 fun x hx hx' => ?_
      obtain ⟨y, rfl⟩ := hCW i ⟨interior_subset hx, interior_subset hx'⟩
      exact CompressibleTorus.level_notMem_interior (he i).continuous
        (fun p hp => (hWs i p).1 hp) y hx'
    rintro (_ | i) (_ | k) hne
    · exact absurd rfl hne
    · exact h k
    · exact (h i).symm
    · exact (hWd fun h => hne (congrArg some h)).mono interior_subset interior_subset
  refine hthin _ (fun a => V (m.symm a)) (fun a => ?_) (fun x => ?_)
    (fun a b c d hab hbc hcd => ?_) fun a => ?_
  · rcases m.symm a with (_ | i) | i
    · exact isOpen_interior
    · exact isOpen_interior
    · exact (he i).isOpen_range
  · suffices h : ∃ v, x ∈ V v by
      obtain ⟨v, hv⟩ := h
      exact ⟨m v, by rwa [m.symm_apply_apply]⟩
    rcases hA.ge (mem_univ x) with hx | hx
    · by_cases hi : x ∈ interior C
      · exact ⟨Sum.inl none, hi⟩
      · obtain ⟨i, y, rfl⟩ := mem_iUnion.1 (hfr ⟨subset_closure hx, hi⟩)
        exact ⟨Sum.inr i, mem_range_self _⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      by_cases hi' : x ∈ interior (W i)
      · exact ⟨Sum.inl (some i), hi'⟩
      · obtain ⟨y, rfl⟩ := hWfr i ⟨subset_closure hi, hi'⟩
        exact ⟨Sum.inr i, mem_range_self _⟩
  · refine eq_empty_iff_forall_notMem.2 fun x ⟨⟨⟨ha, hb⟩, hc⟩, _⟩ => ?_
    have hne1 : m.symm b ≠ m.symm a := fun h => hab.ne (m.symm.injective h)
    have hne2 : m.symm c ≠ m.symm b := fun h => hbc.ne (m.symm.injective h)
    have hne3 : m.symm c ≠ m.symm a := fun h => (hbc.trans hab).ne (m.symm.injective h)
    have hpair : ∀ v w : Option ι ⊕ ι, v ≠ w → x ∈ V v → x ∈ V w → v.isLeft ≠ w.isLeft := by
      rintro (o | i) (o' | k) hvw hv hw h
      · exact disjoint_left.1 (hV o o' fun h => hvw (congrArg Sum.inl h)) hv hw
      · exact Bool.noConfusion h
      · exact Bool.noConfusion h
      · exact disjoint_left.1 (hdis fun h => hvw (congrArg Sum.inr h)) hv hw
    have h1 := hpair _ _ hne1 hb ha
    have h2 := hpair _ _ hne2 hc hb
    have h3 := hpair _ _ hne3 hc ha
    revert h1 h2 h3
    cases (m.symm a).isLeft <;> cases (m.symm b).isLeft <;> cases (m.symm c).isLeft <;> decide
  · suffices h : ∀ v, (⟨Subtype.val, continuous_subtype_val⟩ : C(V v, X)).Nullhomotopic from
      h (m.symm a)
    rintro ((_ | i) | i)
    · exact hCn.comp_left ⟨inclusion interior_subset, continuous_inclusion _⟩
    · exact (hnull hCn i).comp_left ⟨inclusion interior_subset, continuous_inclusion _⟩
    · -- the collar shrinks onto the torus in the domain
      let g : C(range (e i), C) := ⟨fun x =>
        ⟨e i (((he i).isEmbedding.toHomeomorph.symm x).1, 0), (hside i _).2 le_rfl⟩,
        ((he i).continuous.comp ((continuous_fst.comp
          (he i).isEmbedding.toHomeomorph.symm.continuous).prodMk continuous_const)).subtype_mk _⟩
      obtain ⟨y, hy⟩ := hCn.comp_left g
      refine ⟨y, ContinuousMap.Homotopic.trans
        ⟨⟨⟨fun p : unitInterval × range (e i) =>
          e i (((he i).isEmbedding.toHomeomorph.symm p.2).1,
            (1 - (p.1 : ℝ)) * ((he i).isEmbedding.toHomeomorph.symm p.2).2),
          (he i).continuous.comp (by fun_prop)⟩, fun x => ?_, fun x => ?_⟩⟩ hy⟩
      · simp only [ContinuousMap.coe_mk, Icc.coe_zero, sub_zero,
          one_mul, Prod.mk.eta]
        exact congrArg Subtype.val ((he i).isEmbedding.toHomeomorph.apply_symm_apply x)
      · simp only [Icc.coe_one, sub_self, zero_mul, g]
        rfl

variable [IsManifold (𝓡 3) 1 X]

/-- **Seifert fibred domains with small outer sides.** If each torus of a connected Seifert
fibred domain bounds a solid torus or a set in a cell outside it, the manifold is Seifert
fibred. -/
theorem nonempty_seifertFibration_of_small_sides (hor : Manifold.IsOrientableB (𝓡 3) X)
    (hirr : IsIrreducible X)
    (hnt : ∀ (c : Canon.Torus × ℝ → X) (hc : IsOpenEmbedding c), ¬ Injective (FundamentalGroup.map
      (⟨fun x => c (x, 0), hc.continuous.comp (by fun_prop)⟩ : C(Canon.Torus, X)) (1, 1)))
    (htf : ∀ (y : X) (g : FundamentalGroup X y), IsOfFinOrder g → g = 1)
    (hthin : ∀ (n : ℕ) (U : Fin n → Set X), (∀ a, IsOpen (U a)) → (∀ x, ∃ a, x ∈ U a) →
      (∀ a b c d, b < a → c < b → d < c → U a ∩ U b ∩ U c ∩ U d = ∅) →
      (∀ a, (⟨Subtype.val, continuous_subtype_val⟩ : C(U a, X)).Nullhomotopic) → False)
    {ι : Type*} [Finite ι] {C : Set X} (hC : IsClosed C) (hCc : IsPreconnected C)
    (hne : C.Nonempty) (S : SeifertFibration C) {e : ι → Canon.Torus × ℝ → X}
    (he : ∀ i, IsOpenEmbedding (e i)) (hside : ∀ i p, e i p ∈ C ↔ p.2 ≤ 0)
    (hdis : Pairwise (Disjoint on fun i => range (e i)))
    (hfr : frontier C ⊆ ⋃ i, range fun x => e i (x, 0))
    (hsmall : ∀ i, ∃ W : Set X, IsClosed W ∧ (frontier W ⊆ range fun x => e i (x, 0)) ∧
      (∀ p, e i p ∈ W ↔ 0 ≤ p.2) ∧
      ((∃ σ : SolidTorus → X, IsTube σ ∧ range σ = W ∧
          σ '' range SolidTorus.boundaryMap = range fun x => e i (x, 0)) ∨
        ∃ φ : EuclideanSpace ℝ (Fin 3) → X, IsOpenEmbedding φ ∧ W ⊆ range φ)) :
    Nonempty (SeifertFibration X) := by
  classical
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) X
  have : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have := Fintype.ofFinite ι
  choose W hW hWfr hWs hWkind using hsmall
  have hlev : Pairwise fun i k =>
      Disjoint (range fun x => e i (x, 0)) (range fun x => e k (x, 0)) := fun i k hik =>
    (hdis hik).mono (range_subset_iff.2 fun x => mem_range_self _)
      (range_subset_iff.2 fun x => mem_range_self _)
  have hCn : ¬ (⟨Subtype.val, continuous_subtype_val⟩ : C(C, X)).Nullhomotopic := by
    refine not_nullhomotopic_domain hthin hC hCc hne he hside hdis hfr hW hWfr hWs fun hn i => ?_
    rcases hWkind i with ⟨σ, hσ, hσW, hσb⟩ | ⟨φ, hφ, hWφ⟩
    · rw [← hσW]
      refine nullhomotopic_of_isTube hσ ?_
      have hmem : ∀ t, σ (SolidTorus.boundaryMap t) ∈ C := fun t => by
        obtain ⟨x, hx⟩ := hσb.subset (mem_image_of_mem σ (mem_range_self t))
        exact hx ▸ (hside i _).2 le_rfl
      exact hn.comp_left ⟨fun t => ⟨σ (SolidTorus.boundaryMap t), hmem t⟩,
        (hσ.isEmbedding.continuous.comp SolidTorus.continuous_boundaryMap).subtype_mk hmem⟩
    · exact nullhomotopic_of_cell hφ hWφ
  suffices H : ∀ (D : Finset ι) (C : Set X) (e : ι → Canon.Torus × ℝ → X)
      (he : ∀ i, IsOpenEmbedding (e i)),
      IsClosed C → IsPreconnected C → C.Nonempty → SeifertFibration C →
      (∀ i p, e i p ∈ C ↔ p.2 ≤ 0) →
      (Pairwise fun i k => Disjoint (range fun x => e i (x, 0)) (range fun x => e k (x, 0))) →
      frontier C ⊆ (⋃ i, range fun x => e i (x, 0)) →
      ¬ (⟨Subtype.val, continuous_subtype_val⟩ : C(C, X)).Nullhomotopic →
      (∀ i ∈ D, (⟨fun x => e i (x, 0), (he i).continuous.comp (by fun_prop)⟩ :
        C(Canon.Torus, X)).Nullhomotopic) →
      (∀ i ∉ D, ∃ σ : SolidTorus → X, IsTube σ ∧
        σ '' range SolidTorus.boundaryMap = range (fun x => e i (x, 0)) ∧
        ∀ p, e i p ∈ range σ ↔ 0 ≤ p.2) → Nonempty (SeifertFibration X) by
    refine H (Finset.univ.filter fun i => ¬ ∃ σ : SolidTorus → X, IsTube σ ∧
        σ '' range SolidTorus.boundaryMap = range (fun x => e i (x, 0)) ∧
        ∀ p, e i p ∈ range σ ↔ 0 ≤ p.2)
      C e he hC hCc hne S hside hlev hfr hCn (fun i hi => ?_) fun i hi => by simpa using hi
    rcases hWkind i with ⟨σ, hσ, hσW, hσb⟩ | ⟨φ, hφ, hWφ⟩
    · exact absurd ⟨σ, hσ, hσb, fun p => hσW ▸ hWs i p⟩ (Finset.mem_filter.1 hi).2
    · exact (nullhomotopic_of_cell hφ hWφ).comp_left
        ⟨fun x => ⟨e i (x, 0), (hWs i _).2 le_rfl⟩,
          ((he i).continuous.comp (by fun_prop)).subtype_mk _⟩
  intro D
  induction D using Finset.induction_on with
  | empty =>
    intro C e he hC hCc hne S hside hdis hfr _ _ ht
    choose σ hσ hσb hσs using fun i => ht i (Finset.notMem_empty i)
    exact nonempty_seifertFibration_of_seifert_filling hor htf hthin hC hCc hne S he hside hdis
      hfr σ hσ hσb hσs
  | insert i D hiD IH =>
    intro C e he hC hCc hne S hside hdis hfr hCn hnull ht
    have hlnull := hnull i (Finset.mem_insert_self i D)
    rcases CompressibleTorus.exists_tube_or_region hirr (he i) (1, 1)
        (hnt _ (he i)) with ⟨σ, hσ, hσb⟩ |
      ⟨φ, R, U, j, σ, hφ, hU, hUne, hUφ, hUfr, hUlev, hj, hjh, hσ, -, hint, hσb⟩
    · obtain ⟨-, hcl, hσfr, hσne, hσu⟩ := CompressibleTorus.tube_region hσ
      rcases CompressibleTorus.side_or_side (he i) hcl (hσfr.trans hσb.subset) hσne hσu with
        hs | hs
      · -- the solid torus would contain the domain
        have hsub := CompressibleTorus.subset_of_sides (he i) hC hCc hcl (hσfr.trans hσb.subset)
          (hside i) hs
        refine (hCn ?_).elim
        refine (nullhomotopic_of_isTube hσ ?_).comp_left
          ⟨inclusion hsub, continuous_inclusion _⟩
        have hmem : ∀ t, σ (SolidTorus.boundaryMap t) ∈ range fun x => e i (x, 0) := fun t =>
          hσb.subset (mem_image_of_mem σ (mem_range_self t))
        let E := (he i).isEmbedding.toHomeomorph
        let q : C(Canon.Torus, Canon.Torus) :=
          ⟨fun t => (E.symm ⟨σ (SolidTorus.boundaryMap t),
            let ⟨x, hx⟩ := hmem t; ⟨(x, 0), hx⟩⟩).1,
            continuous_fst.comp (E.symm.continuous.comp
              ((hσ.isEmbedding.continuous.comp SolidTorus.continuous_boundaryMap).subtype_mk _))⟩
        obtain ⟨y, hy⟩ := hlnull.comp_left q
        refine ⟨y, ?_⟩
        convert hy using 1
        refine ContinuousMap.ext fun t => ?_
        obtain ⟨x, hx⟩ := hmem t
        have hEx : (E.symm ⟨σ (SolidTorus.boundaryMap t), ⟨(x, 0), hx⟩⟩) = (x, 0) :=
          E.symm_apply_eq.2 (Subtype.ext hx.symm)
        show σ (SolidTorus.boundaryMap t) = e i (q t, 0)
        simp only [q, ContinuousMap.coe_mk, hEx]
        exact hx.symm
      · refine IH C e he hC hCc hne S hside hdis hfr hCn
          (fun k hk => hnull k (Finset.mem_insert_of_mem hk)) fun k hk => ?_
        rcases eq_or_ne k i with rfl | hki
        · exact ⟨σ, hσ, hσb, hs⟩
        · exact ht k (by simp [hki, hk])
    have hVu : closure U ≠ univ := fun h => by
      have hcl : closedBall (0 : EuclideanSpace ℝ (Fin 3)) R = univ := by
        refine eq_univ_of_forall fun x => ?_
        obtain ⟨y, hy, hyx⟩ := hUφ (h ▸ mem_univ (φ x))
        rwa [← hφ.injective hyx]
      exact noncompact_univ _ (hcl ▸ isCompact_closedBall 0 R)
    rcases CompressibleTorus.side_or_side (he i) isClosed_closure
        (frontier_closure_subset.trans hUfr)
        (hUne.mono (interior_maximal subset_closure hU)) hVu with hs | hs
    · exact (hCn (nullhomotopic_of_cell hφ ((CompressibleTorus.subset_of_sides (he i) hC hCc
        isClosed_closure (frontier_closure_subset.trans hUfr) (hside i) hs).trans
          (hUφ.trans (image_subset_range _ _))))).elim
    obtain ⟨J, e', hJe, hJh, -, he', he'0, he's, he'fr, he't⟩ :=
      CompressibleTorus.exists_step hC hCc he hside hdis hfr (D := (D : Set ι))
        (fun k hk hki => ht k (by simp [hki, Finset.mem_coe.not.1 hk])) hUfr hUlev hs j hj hjh
        hσ hint hσb
    have : CompactSpace C := isCompact_iff_compactSpace.1 hC.isCompact
    have : PreconnectedSpace C := isPreconnected_iff_preconnectedSpace.1 hCc
    have : Nonempty C := hne.to_subtype
    have hlevC : ∀ k x, e k (x, 0) ∈ C := fun k x => (hside k _).2 le_rfl
    refine IH (range J) e' he' (isCompact_range J.continuous).isClosed
      (isPreconnected_range J.continuous) (range_nonempty _) (S.map hJe.toHomeomorph) he's ?_
      he'fr (fun hn => hCn ?_) (fun k hk => ?_) fun k hk => he't k (by simpa using hk)
    · intro k l hkl
      refine disjoint_left.2 ?_
      rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
      have h : e' l (y, 0) = e' k (x, 0) := hy
      rw [he'0 l y (hlevC l y), he'0 k x (hlevC k x)] at h
      exact disjoint_left.1 (hdis hkl) (mem_range_self x)
        ⟨y, congrArg Subtype.val (hJe.injective h)⟩
    · obtain ⟨y, hy⟩ := hn.comp_left ⟨rangeFactorization J, J.continuous.rangeFactorization⟩
      exact ⟨y, hJh.trans hy⟩
    · obtain ⟨y, hy⟩ := hnull k (Finset.mem_insert_of_mem hk)
      let l : C(Canon.Torus, C) :=
        ⟨fun x => ⟨e k (x, 0), hlevC k x⟩, ((he k).continuous.comp (by fun_prop)).subtype_mk _⟩
      refine ⟨y, ?_⟩
      have h1 : (J.comp l).Homotopic (ContinuousMap.const _ y) :=
        (hJh.symm.comp (.refl l)).trans hy
      convert h1 using 1
      exact ContinuousMap.ext fun x => he'0 k x _

end Manifold3.GraphFilling
