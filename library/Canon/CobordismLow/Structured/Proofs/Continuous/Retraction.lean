import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.FibreRetraction

/-!
# A neighbourhood retraction onto a closed fibrewise submanifold

A fibrewise submanifold which is closed in an open set has a retraction of an open neighbourhood,
over the parameters. Retractions near compact parts are patched along a compact exhaustion of the
open set: the changes made at one stage are supported away from the earlier compact sets, so the
sequence is eventually constant near every point.

## Main results

* `CobordismLow.exists_retraction_nhds`
-/

open Set Filter Canon.Bordism
open scoped ContDiff Topology

namespace CobordismLow

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {P : Type} [MetricSpace P] {d : ℕ} {S : Set (E × P)}

/-- A retraction extends over a compact part of the family, changing only inside a given open
set around it. -/
theorem exists_retraction_extend (hS : IsFibrewiseSubmanifold d S) {K A : Set (E × P)}
    (hK : IsCompact K) (hKS : K ⊆ S) (hA : IsOpen A) (hKA : K ⊆ A) {U : Set (E × P)}
    {r : E × P → E} (hr : IsRetractionPreserving S 0 U r) :
    ∃ U' r', IsRetractionPreserving S 0 U' r' ∧ U ∩ S ⊆ U' ∧ K ⊆ U' ∧
      ∀ x ∉ A, (x ∈ U' ↔ x ∈ U) ∧ r' x = r x := by
  classical
  have hloc : ∀ p : K, ∃ N : Set (E × P), IsOpen N ∧ p.1 ∈ N ∧ ∀ U r,
      IsRetractionPreserving S 0 U r → ∃ U' r', IsRetractionPreserving S 0 U' r' ∧
        U ∩ S ⊆ U' ∧ N ∩ S ⊆ U' ∧ ∀ x ∉ A, (x ∈ U' ↔ x ∈ U) ∧ r' x = r x := by
    intro p
    set T := Submodule.span ℝ (tangentConeAt ℝ {e | (e, p.1.2) ∈ S} p.1.1) with hT
    obtain ⟨π₀, hπ₀⟩ := LinearMap.exists_leftInverse_of_injective T.subtype T.ker_subtype
    let π : E →L[ℝ] T := π₀.toContinuousLinearMap
    have hπ : ∀ y : T, π y = y := fun y ↦ DFunLike.congr_fun hπ₀ y
    obtain ⟨O, W, σ, hO, hW, hpW, hσ, hval, huniq⟩ := hS.exists_graph (hKS p.2) hT π hπ
    obtain ⟨φ, N, hφ, hN, hpN, hφW, hφN⟩ :=
      exists_cutoff ((hW.inter hA).mem_nhds ⟨hpW, hKA p.2⟩)
    refine ⟨N, hN, hpN, fun U r hr ↦ ?_⟩
    obtain ⟨U', r', hr', hsub, hNU, hout, -⟩ := hr.exists_extend (π := π) (fun _ ↦ rfl) hO hW hσ
      hval huniq hφ hN (hφW.trans inter_subset_left) hφN
    exact ⟨U', r', hr', hsub, hNU, fun x hx ↦ hout x fun h ↦ hx (hφW h).2⟩
  choose N hN hpN hstep using hloc
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover N hN fun p hp ↦ mem_iUnion.2 ⟨⟨p, hp⟩, hpN _⟩
  suffices ∀ t : Finset K, ∃ U' r', IsRetractionPreserving S 0 U' r' ∧ U ∩ S ⊆ U' ∧
      (∀ p ∈ t, N p ∩ S ⊆ U') ∧ ∀ x ∉ A, (x ∈ U' ↔ x ∈ U) ∧ r' x = r x by
    obtain ⟨U', r', hr', hsub, hU', hout⟩ := this t
    refine ⟨U', r', hr', hsub, fun x hx ↦ ?_, hout⟩
    obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 (ht hx)
    exact hU' p hp ⟨hxp, hKS hx⟩
  intro t
  induction t using Finset.induction_on with
  | empty => exact ⟨U, r, hr, inter_subset_left, by simp, fun _ _ ↦ ⟨Iff.rfl, rfl⟩⟩
  | insert p t hp ih =>
    obtain ⟨U₁, r₁, hr₁, hsub₁, hU₁, hout₁⟩ := ih
    obtain ⟨U₂, r₂, hr₂, hsub₂, hNp, hout₂⟩ := hstep p U₁ r₁ hr₁
    refine ⟨U₂, r₂, hr₂, fun x hx ↦ hsub₂ ⟨hsub₁ hx, hx.2⟩, fun q hq ↦ ?_, fun x hx ↦
      ⟨(hout₂ x hx).1.trans (hout₁ x hx).1, (hout₂ x hx).2.trans (hout₁ x hx).2⟩⟩
    rcases Finset.mem_insert.1 hq with rfl | hq
    · exact hNp
    · exact fun x hx ↦ hsub₂ ⟨hU₁ q hq hx, hx.2⟩

/-- A locally compact, σ-compact space has compact sets, each in the interior of the next one and
beginning with two empty ones, such that each point is in the shell after the first set with it in
its interior. -/
private theorem exists_shells {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X]
    [SigmaCompactSpace X] :
    ∃ e : ℕ → Set X, (∀ j, IsCompact (e j)) ∧ (∀ j, e j ⊆ interior (e (j + 1))) ∧ Monotone e ∧
      ∀ x, ∃ i, x ∈ e (i + 2) \ interior (e (i + 1)) := by
  classical
  let ex : CompactExhaustion X := default
  let e : ℕ → Set X := fun
    | 0 => ∅
    | 1 => ∅
    | j + 2 => ex j
  have hes : ∀ j, e j ⊆ interior (e (j + 1)) := fun
    | 0 => empty_subset _
    | 1 => empty_subset _
    | j + 2 => ex.subset_interior_succ j
  refine ⟨e, fun j ↦ ?_, hes,
    monotone_nat_of_le_succ fun j ↦ (hes j).trans interior_subset, fun x ↦ ?_⟩
  · match j with
    | 0 => exact isCompact_empty
    | 1 => exact isCompact_empty
    | j + 2 => exact ex.isCompact j
  · refine ⟨ex.find x, ex.mem_find x, fun h ↦ ?_⟩
    have h' := interior_subset h
    revert h'
    rcases hn : ex.find x with _ | i
    · exact fun h' ↦ h'
    · exact fun h' ↦ absurd (ex.mem_iff_find_le.1 h') (by rw [hn]; exact Nat.not_succ_le_self i)

/-- A fibrewise submanifold closed in an open set is, over the parameters, a retract of an open
neighbourhood. -/
theorem exists_retraction_nhds [LocallyCompactSpace P] [SecondCountableTopology P]
    (hS : IsFibrewiseSubmanifold d S) {B : Set (E × P)} (hB : IsOpen B) (hSB : S ⊆ B)
    (hcl : ∀ x ∈ closure S, x ∈ B → x ∈ S) :
    ∃ (U : Set (E × P)) (r : E × P → E), IsOpen U ∧ S ⊆ U ∧ ContinuousOn r U ∧
      (∀ x ∈ U, (r x, x.2) ∈ S) ∧ ∀ x ∈ S, r x = x.1 := by
  classical
  have : LocallyCompactSpace B := hB.locallyCompactSpace
  obtain ⟨e, hec, hes, hem, hshell⟩ := exists_shells (X := B)
  have hval : IsOpenMap (Subtype.val : B → E × P) := hB.isOpenMap_subtype_val
  let K : ℕ → Set (E × P) := fun j ↦ S ∩ Subtype.val '' (e (j + 2) \ interior (e (j + 1)))
  let A : ℕ → Set (E × P) := fun j ↦ Subtype.val '' (interior (e (j + 3)) \ e j)
  have hKc : ∀ j, IsCompact (K j) := fun j ↦ by
    have hc : IsCompact (Subtype.val '' (e (j + 2) \ interior (e (j + 1)))) :=
      ((hec (j + 2)).diff isOpen_interior).image continuous_subtype_val
    have h : K j = closure S ∩ Subtype.val '' (e (j + 2) \ interior (e (j + 1))) :=
      Subset.antisymm (inter_subset_inter_left _ subset_closure) fun x hx ↦
        ⟨hcl x hx.1 (Subtype.coe_image_subset _ _ hx.2), hx.2⟩
    exact h ▸ hc.inter_left isClosed_closure
  have hAo : ∀ j, IsOpen (A j) := fun j ↦ hval _ (isOpen_interior.sdiff (hec j).isClosed)
  have hKA : ∀ j, K j ⊆ A j := fun j ↦ inter_subset_right.trans <| image_mono fun x hx ↦
    ⟨hes (j + 2) hx.1, fun h ↦ hx.2 (hes j h)⟩
  -- the sequence of retractions
  choose nU nr hnr hnS hnK hnout using fun j (U : Set (E × P)) (r : E × P → E)
    (h : IsRetractionPreserving S 0 U r) ↦
      exists_retraction_extend hS (hKc j) inter_subset_left (hAo j) (hKA j) h
  let st : ℕ → {q : Set (E × P) × (E × P → E) // IsRetractionPreserving S 0 q.1 q.2} :=
    fun j ↦ j.rec ⟨(∅, fun x ↦ x.1), isOpen_empty,
      IsSmoothAlongFibres.of_contDiff (g := id) contDiff_id, fun _ h ↦ h.elim, fun _ h ↦ h.elim⟩
      fun i q ↦ ⟨(nU i q.1.1 q.1.2 q.2, nr i q.1.1 q.1.2 q.2), hnr i _ _ q.2⟩
  have hst : ∀ j x, x ∉ A j → (x ∈ (st (j + 1)).1.1 ↔ x ∈ (st j).1.1) ∧
      (st (j + 1)).1.2 x = (st j).1.2 x := fun j x hx ↦
    hnout j _ _ (st j).2 x hx
  have hkeep : ∀ j i, j ≤ i → (st j).1.1 ∩ S ⊆ (st i).1.1 := fun j i hji ↦ by
    induction hji with
    | refl => exact inter_subset_left
    | step _ ih => exact fun x hx ↦ hnS _ _ _ (st _).2 ⟨ih hx, hx.2⟩
  -- stabilisation over the interior of each compact set
  let O : ℕ → Set (E × P) := fun j ↦ Subtype.val '' interior (e j)
  have hOm : Monotone O := fun i j h ↦ image_mono (interior_mono (hem h))
  have hstab : ∀ j i, j ≤ i → ∀ x ∈ O j, (x ∈ (st i).1.1 ↔ x ∈ (st j).1.1) ∧
      (st i).1.2 x = (st j).1.2 x := by
    intro j i hji x hx
    induction hji with
    | refl => exact ⟨Iff.rfl, rfl⟩
    | @step i hji ih =>
      obtain ⟨y, hy, rfl⟩ := hx
      have hnA : (y : E × P) ∉ A i := by
        rintro ⟨z, hz, hzy⟩
        obtain rfl := Subtype.ext hzy
        exact hz.2 (hem hji (interior_subset hy))
      exact ⟨(hst i _ hnA).1.trans ih.1, (hst i _ hnA).2.trans ih.2⟩
  have hOo : ∀ j, IsOpen (O j) := fun j ↦ hval _ isOpen_interior
  have hcov : ∀ x ∈ B, ∃ j, x ∈ O j := fun x hx ↦ by
    obtain ⟨i, hi⟩ := hshell ⟨x, hx⟩
    exact ⟨i + 3, ⟨x, hx⟩, hes (i + 2) hi.1, rfl⟩
  have hSU : ∀ x ∈ S, ∃ i, x ∈ (st i).1.1 := fun x hx ↦ by
    obtain ⟨i, hi⟩ := hshell ⟨x, hSB hx⟩
    exact ⟨i + 1, hnK i _ _ (st i).2 ⟨hx, ⟨x, hSB hx⟩, hi, rfl⟩⟩
  let r : E × P → E := fun x ↦ if h : ∃ j, x ∈ O j then (st (Nat.find h)).1.2 x else x.1
  have hr : ∀ j, ∀ x ∈ O j, r x = (st j).1.2 x := fun j x hx ↦ by
    have h : ∃ i, x ∈ O i := ⟨j, hx⟩
    rw [show r x = _ from dif_pos h]
    exact ((hstab _ _ (Nat.find_min' h hx) x (Nat.find_spec h)).2).symm
  refine ⟨⋃ j, O j ∩ (st j).1.1, r, isOpen_iUnion fun j ↦ (hOo j).inter (st j).2.1,
    fun x hx ↦ ?_, continuousOn_of_forall_continuousAt fun x hx ↦ ?_, fun x hx ↦ ?_,
    fun x hx ↦ ?_⟩
  · obtain ⟨i, hi⟩ := hSU x hx
    obtain ⟨j, hj⟩ := hcov x (hSB hx)
    exact mem_iUnion.2 ⟨max i j, hOm (le_max_right i j) hj,
      hkeep i _ (le_max_left i j) ⟨hi, hx⟩⟩
  · obtain ⟨j, hj⟩ := mem_iUnion.1 hx
    refine ContinuousAt.congr ((st j).2.2.1.continuousOn.continuousAt
      ((st j).2.1.mem_nhds hj.2)) ?_
    filter_upwards [(hOo j).mem_nhds hj.1] with y hy using (hr j y hy).symm
  · obtain ⟨j, hj⟩ := mem_iUnion.1 hx
    rw [hr j x hj.1]
    exact ((st j).2.2.2.1 x hj.2).1
  · obtain ⟨i, hi⟩ := hSU x hx
    obtain ⟨j, hj⟩ := hcov x (hSB hx)
    rw [hr _ x (hOm (le_max_right i j) hj)]
    exact (st _).2.2.2.2 x (hkeep i _ (le_max_left i j) ⟨hi, hx⟩) hx

end CobordismLow
