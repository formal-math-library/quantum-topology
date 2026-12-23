/-
The sides of a bicollared torus, and cyclic free products.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.Toroidal.CompressingDisc
import Canon.Lemmas.FundamentalGroup.VanKampen
import Canon.Lemmas.FundamentalGroup.VanKampenCollar
import Canon.Lemmas.FundamentalGroup.BasePoint
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.GroupTheory.Coprod.Basic

/-!
# The sides of a cut torus

Two elementary facts for the two sides of a bicollared torus: they are path connected if the space
is, and a side with the collar retracts onto the side.  Also, a free product is cyclic only if one
of its factors is trivial.

## Main results

* `Monoid.Coprod.subsingleton_or_subsingleton`
* `Manifold3.CyclicSurgery.IsTorusCut.pathConnectedSpace_left`,
  `Manifold3.CyclicSurgery.IsTorusCut.exists_retraction`
-/

noncomputable section

open Set Topology Function Metric

/-- Two non-trivial elements of the two factors of a free product do not commute. -/
theorem Monoid.Coprod.subsingleton_or_subsingleton (G H : Type*) [Group G] [Group H]
    (h : IsCyclic (Monoid.Coprod G H)) : Subsingleton G ∨ Subsingleton H := by
  classical
  by_contra hne
  simp only [not_or, not_subsingleton_iff_nontrivial] at hne
  obtain ⟨hG, hH⟩ := hne
  obtain ⟨a, ha⟩ := exists_ne (1 : G)
  obtain ⟨b, hb⟩ := exists_ne (1 : H)
  let f₁ : G →* Function.End (G × H) :=
    { toFun := fun g => fun p => if p.2 = 1 then (g * p.1, p.2) else p
      map_one' := funext fun p => by
        show (if p.2 = 1 then (1 * p.1, p.2) else p) = p
        rw [one_mul, Prod.mk.eta, ite_self]
      map_mul' := fun g g' => funext fun p => by
        show _ = (fun q : G × H => if q.2 = 1 then (g * q.1, q.2) else q) _
        by_cases hp : p.2 = 1 <;> simp [hp, mul_assoc] }
  let f₂ : H →* Function.End (G × H) :=
    { toFun := fun g => fun p => if p.1 = 1 then (p.1, g * p.2) else p
      map_one' := funext fun p => by
        show (if p.1 = 1 then (p.1, 1 * p.2) else p) = p
        rw [one_mul, Prod.mk.eta, ite_self]
      map_mul' := fun g g' => funext fun p => by
        show _ = (fun q : G × H => if q.1 = 1 then (q.1, g * q.2) else q) _
        by_cases hp : p.1 = 1 <;> simp [hp, mul_assoc] }
  obtain ⟨c, hc⟩ := h.exists_zpow_surjective
  obtain ⟨m, hm⟩ := hc (Monoid.Coprod.inl a)
  obtain ⟨n, hn⟩ := hc (Monoid.Coprod.inr b)
  have hcomm : (Monoid.Coprod.inl a : Monoid.Coprod G H) * Monoid.Coprod.inr b =
      Monoid.Coprod.inr b * Monoid.Coprod.inl a := by
    rw [← hm, ← hn]
    exact zpow_mul_comm c m n
  have h2 := congrFun (congrArg (Monoid.Coprod.lift f₁ f₂) hcomm) (1, 1)
  rw [map_mul, map_mul, Monoid.Coprod.lift_apply_inl, Monoid.Coprod.lift_apply_inr] at h2
  change f₁ a (f₂ b (1, 1)) = f₂ b (f₁ a (1, 1)) at h2
  have e₁ : f₁ a (f₂ b (1, 1)) = ((1 : G), b) := by
    show (fun p : G × H => if p.2 = 1 then (a * p.1, p.2) else p)
      ((fun p : G × H => if p.1 = 1 then (p.1, b * p.2) else p) (1, 1)) = _
    simp [hb]
  have e₂ : f₂ b (f₁ a (1, 1)) = (a, (1 : H)) := by
    show (fun p : G × H => if p.1 = 1 then (p.1, b * p.2) else p)
      ((fun p : G × H => if p.2 = 1 then (a * p.1, p.2) else p) (1, 1)) = _
    simp [ha]
  rw [e₁, e₂] at h2
  exact ha (congrArg Prod.fst h2).symm

namespace FundamentalGroup

/-- An induced map after another, with the base point renamed. -/
theorem mapOfEq_map_apply {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {g : C(Y, Z)} {f : C(X, Y)} {k : C(X, Z)} (hk : g.comp f = k) {x : X}
    (h : g (f x) = k x) (a : FundamentalGroup X x) :
    mapOfEq g h (map f x a) = map k x a := by
  subst hk
  rw [mapOfEq_apply]
  induction a using Quotient.inductionOn with
  | _ l => rfl

end FundamentalGroup

namespace Manifold3.CyclicSurgery

/-- Of two closed sets which cover a path connected space and share a path connected non-empty
part, the first is path connected. -/
theorem pathConnectedSpace_of_closed_cover {W : Type*} [TopologicalSpace W] [PathConnectedSpace W]
    {A B : Set W} (hA : IsClosed A) (hB : IsClosed B) (hu : A ∪ B = univ)
    (hi : IsPathConnected (A ∩ B)) : PathConnectedSpace A := by
  refine isPathConnected_iff_pathConnectedSpace.1 ?_
  obtain ⟨u, hu'⟩ := hi.nonempty
  refine ⟨u, hu'.1, fun {x} hx => JoinedIn.symm ?_⟩
  let γ := PathConnectedSpace.somePath x u
  obtain ⟨s, hs⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).inter_right
    (hB.preimage γ.continuous_extend)).exists_isLeast ⟨1, right_mem_Icc.2 zero_le_one, by
      simp only [mem_preimage, Path.extend_one]; exact hu'.2⟩
  have hsub : ∀ t ∈ Ico 0 s, γ.extend t ∈ A := fun t ht =>
    (eq_univ_iff_forall.1 hu _).resolve_right fun h =>
      not_lt.2 (hs.2 ⟨⟨ht.1, ht.2.le.trans hs.1.1.2⟩, h⟩) ht.2
  have hsA : γ.extend s ∈ A := by
    rcases hs.1.1.1.eq_or_lt with h0 | h0
    · rw [← h0, Path.extend_zero]; exact hx
    · refine hA.closure_subset ?_
      refine mem_closure_of_tendsto (γ.continuous_extend.continuousWithinAt.tendsto
        (x := s) (s := Iio s)) ?_
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds h0)]
        with t ht ht'
      exact hsub t ⟨le_of_lt ht', ht⟩
  have hmem : γ.extend '' Icc 0 s ⊆ A := by
    rintro _ ⟨t, ht, rfl⟩
    exact ht.2.lt_or_eq.elim (fun h => hsub t ⟨ht.1, h⟩) fun h => h ▸ hsA
  have hpc : IsPathConnected (γ.extend '' Icc 0 s) :=
    ((convex_Icc 0 s).isPathConnected (nonempty_Icc.2 hs.1.1.1)).image γ.continuous_extend
  refine ((hpc.joinedIn x ⟨0, left_mem_Icc.2 hs.1.1.1, γ.extend_zero⟩ _
    ⟨s, right_mem_Icc.2 hs.1.1.1, rfl⟩).mono hmem).trans ?_
  exact (hi.joinedIn _ ⟨hsA, hs.1.2⟩ _ hu').mono inter_subset_left

namespace IsTorusCut

variable {W : Type} [TopologicalSpace W] {e : (Circle × Circle) × ℝ → W} {A B : Set W}

/-- The opposite collar exchanges the sides. -/
theorem symm (hc : IsTorusCut e A B) : IsTorusCut (fun p => e (p.1, -p.2)) B A where
  isOpenEmbedding := hc.isOpenEmbedding.comp
    (IsOpenEmbedding.id.prodMap (Homeomorph.neg ℝ).isOpenEmbedding)
  isClosed_left := hc.isClosed_right
  isClosed_right := hc.isClosed_left
  union_eq := (union_comm B A).trans hc.union_eq
  inter_eq := by simpa [neg_zero] using (inter_comm B A).trans hc.inter_eq
  mem_left_iff p := (hc.mem_right_iff (p.1, -p.2)).trans (by simp)
  mem_right_iff p := (hc.mem_left_iff (p.1, -p.2)).trans (by simp)

/-- The first side is path connected. -/
theorem pathConnectedSpace_left [PathConnectedSpace W] (hc : IsTorusCut e A B) :
    PathConnectedSpace A := by
  refine pathConnectedSpace_of_closed_cover hc.isClosed_left hc.isClosed_right hc.union_eq ?_
  rw [hc.inter_eq]
  exact isPathConnected_range (hc.isOpenEmbedding.continuous.comp
    (continuous_id.prodMk continuous_const))

/-- The second side is path connected. -/
theorem pathConnectedSpace_right [PathConnectedSpace W] (hc : IsTorusCut e A B) :
    PathConnectedSpace B :=
  hc.symm.pathConnectedSpace_left

/-- The first side with the collar retracts onto the first side, down the collar. -/
theorem exists_retraction (hc : IsTorusCut e A B) :
    ∃ r : C(↥(A ∪ range e), A), ∀ p : ↥(A ∪ range e), (p : W) ∈ A → (r p : W) = p := by
  classical
  have he := hc.isOpenEmbedding
  let E := he.isEmbedding.toHomeomorph
  let f : ↥(A ∪ range e) → A := fun p => if h : (p : W) ∈ A then ⟨p, h⟩ else
    hc.leftTorus (E.symm ⟨p, p.2.resolve_left h⟩).1
  refine ⟨⟨f, ?_⟩, fun p hp => show (f p : W) = p by simp [f, hp]⟩
  rw [← continuousOn_univ, show (univ : Set ↥(A ∪ range e)) =
      Subtype.val ⁻¹' A ∪ Subtype.val ⁻¹' B by rw [← preimage_union, hc.union_eq, preimage_univ]]
  refine ContinuousOn.union_of_isClosed ?_ ?_ (hc.isClosed_left.preimage continuous_subtype_val)
    (hc.isClosed_right.preimage continuous_subtype_val)
  · rw [IsInducing.subtypeVal.continuousOn_iff]
    exact continuous_subtype_val.continuousOn.congr fun p hp => by
      simp [f, show (p : W) ∈ A from hp]
  · rw [IsInducing.subtypeVal.continuousOn_iff, continuousOn_iff_continuous_domRestrict]
    have hR : ∀ q : (Subtype.val ⁻¹' B : Set ↥(A ∪ range e)), ((q : ↥(A ∪ range e)) : W) ∈ range e :=
      fun q => q.1.2.elim (fun hA => by
        obtain ⟨x, hx⟩ := hc.inter_eq.subset ⟨hA, q.2⟩
        exact ⟨(x, 0), hx⟩) id
    refine (he.continuous.comp (((continuous_fst.comp E.symm.continuous).comp
      ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk hR)).prodMk
      (continuous_const (y := (0 : ℝ))))).congr fun q => ?_
    show e ((E.symm ⟨_, hR q⟩).1, 0) = (f q.1 : W)
    by_cases hA : ((q.1 : ↥(A ∪ range e)) : W) ∈ A
    · obtain ⟨x, hx⟩ := hc.inter_eq.subset ⟨hA, q.2⟩
      have hE : E.symm ⟨_, hR q⟩ = (x, 0) := by
        rw [E.symm_apply_eq]
        exact Subtype.ext hx.symm
      rw [hE]
      show e (x, 0) = _
      rw [show (f q.1 : W) = ((q.1 : ↥(A ∪ range e)) : W) by simp [f, hA]]
      exact hx
    · simp [f, hA, leftTorus]

end IsTorusCut

end Manifold3.CyclicSurgery
