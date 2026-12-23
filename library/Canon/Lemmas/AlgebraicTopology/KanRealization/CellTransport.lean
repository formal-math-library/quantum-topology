/-
Transports over the closed simplices give Serre fibrations over a realisation.
-/
import Canon.Lemmas.AlgebraicTopology.KanRealization.Cells
import Canon.Lemmas.Topology.CompactTransportCell

/-!
# Maps to a realisation with transports over the simplices

Let `q : E → |B|` be a map such that the pullback of `q` to every nondegenerate simplex of `B`
has a transport.  Then every point of a finite union of closed cells has a neighbourhood in it
with a transport, by induction on the cells; as a compact subset of the realisation lies in
finitely many cells, `q` is a Serre fibration.

## Main results

* `SSet.exists_radialRetraction`: the retraction of a punctured simplex to its boundary.
* `SSet.exists_hasCompactTransport_cells`: the transports over finite unions of cells.
-/

noncomputable section

universe u v

open CategoryTheory Simplicial Opposite Set Topology

namespace SSet

/-- A simplex without its barycentre retracts to its boundary. -/
theorem exists_radialRetraction (n : ℕ) :
    ∃ (b : _root_.stdSimplex ℝ (Fin (n + 1)))
      (r : _root_.stdSimplex ℝ (Fin (n + 1)) → _root_.stdSimplex ℝ (Fin (n + 1))),
      (∀ j, 0 < b j) ∧ ContinuousOn r {b}ᶜ ∧ (∀ t ≠ b, ∃ j, r t j = 0) ∧
        ∀ t, (∃ j, t j = 0) → r t = t := by
  classical
  set c : ℝ := ((n : ℝ) + 1)⁻¹ with hc
  have hc0 : 0 < c := by positivity
  have hnc : ((n : ℝ) + 1) * c = 1 := mul_inv_cancel₀ (by positivity)
  let b : _root_.stdSimplex ℝ (Fin (n + 1)) :=
    ⟨fun _ => c, fun _ => hc0.le, by simp [hnc]⟩
  set g : _root_.stdSimplex ℝ (Fin (n + 1)) → ℝ := fun t =>
    Finset.univ.sup' Finset.univ_nonempty fun j => 1 - ((n : ℝ) + 1) * t j with hg
  have hgc : Continuous g := Continuous.finset_sup'_apply _ fun j _ => continuous_const.sub
    (continuous_const.mul ((continuous_apply j).comp continuous_subtype_val))
  have hgj : ∀ t j, 1 - ((n : ℝ) + 1) * t j ≤ g t := fun t j =>
    Finset.le_sup' (fun j => 1 - ((n : ℝ) + 1) * t j) (Finset.mem_univ j)
  have hgb : ∀ t, t ≠ b → 0 < g t := by
    intro t ht
    by_contra hle
    have hall : ∀ j, c ≤ t j := fun j => by
      have := (hgj t j).trans (not_lt.1 hle)
      rw [hc, inv_le_iff_one_le_mul₀ (by positivity)]
      linarith
    have hsum : ∑ j, (t j - c) = 0 := by
      simp [Finset.sum_sub_distrib, _root_.stdSimplex.sum_eq_one t, hnc]
    refine ht (_root_.stdSimplex.ext (funext fun j => ?_))
    have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sub_nonneg.2 (hall j)).1 hsum j
      (Finset.mem_univ j)
    exact sub_eq_zero.1 this
  have hnonneg : ∀ t, 0 < g t → ∀ j, 0 ≤ c + (t j - c) / g t := by
    intro t hgt j
    have h : c + (t j - c) / g t = (c * g t + (t j - c)) / g t := by field_simp
    rw [h]
    refine div_nonneg ?_ hgt.le
    have h1 := mul_le_mul_of_nonneg_left (hgj t j) hc0.le
    have h2 : c * (1 - ((n : ℝ) + 1) * t j) = c - t j := by linear_combination (-(t j)) * hnc
    linarith
  let R : ∀ t : _root_.stdSimplex ℝ (Fin (n + 1)), 0 < g t → _root_.stdSimplex ℝ (Fin (n + 1)) :=
    fun t h => ⟨fun j => c + (t j - c) / g t, hnonneg t h, by
      rw [Finset.sum_add_distrib]
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, _root_.stdSimplex.sum_eq_one t]
      simp [hnc]⟩
  have hR : ∀ t h j, R t h j = c + (t j - c) / g t := fun _ _ _ => rfl
  refine ⟨b, fun t => if h : 0 < g t then R t h else t, fun _ => hc0, ?_, fun t ht => ?_,
    fun t ⟨j, hj⟩ => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    refine continuous_induced_rng.2 (continuous_pi fun j => ?_)
    have h1 : Continuous fun t : ({b}ᶜ : Set (_root_.stdSimplex ℝ (Fin (n + 1)))) =>
        c + ((t.1 : _root_.stdSimplex ℝ (Fin (n + 1))) j - c) / g t.1 :=
      continuous_const.add (((((continuous_apply j).comp continuous_subtype_val).comp
        continuous_subtype_val).sub continuous_const).div₀ (hgc.comp continuous_subtype_val)
          fun t => (hgb t.1 t.2).ne')
    refine h1.congr fun t => ?_
    rw [Function.comp_apply, Set.domRestrict_apply, dif_pos (hgb t.1 t.2)]
  · obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := Fin (n + 1)))
      fun j => 1 - ((n : ℝ) + 1) * t j
    refine ⟨j, ?_⟩
    dsimp only
    rw [dif_pos (hgb t ht), hR t (hgb t ht)]
    have h1 : g t = 1 - ((n : ℝ) + 1) * t j := hj
    have h2 : t j - c = -c * g t := by
      rw [h1]; linear_combination (-(t j)) * hnc
    rw [h2, mul_div_cancel_right₀ _ (hgb t ht).ne', add_neg_cancel]
  · have hg1 : g t = 1 := by
      refine le_antisymm (Finset.sup'_le _ _ fun i _ => ?_) ?_
      · have := mul_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1) (_root_.stdSimplex.zero_le t i)
        linarith
      · simpa [hj] using hgj t j
    dsimp only
    rw [dif_pos (hg1.symm ▸ one_pos)]
    refine _root_.stdSimplex.ext (funext fun i => ?_)
    rw [hR t (hg1.symm ▸ one_pos), hg1, div_one, add_sub_cancel]

variable {B : SSet.{u}} {E : Type v} [TopologicalSpace E] [T2Space (SSet.toTop.obj B)]

/-- The union of the closed cells of a finite set of simplices is closed. -/
theorem isClosed_cells (A : Finset (Σ n, B.nonDegenerate n)) :
    IsClosed (⋃ c ∈ A, range (simplexMap c.2.1)) :=
  A.finite_toSet.isClosed_biUnion fun _ _ => (isCompact_range (ContinuousMap.continuous _)).isClosed

/-- If the pullback to every nondegenerate simplex has a transport, then every point of a finite
union of closed cells has a neighbourhood in it with a transport. -/
theorem exists_hasCompactTransport_cells (q : C(E, SSet.toTop.obj B))
    (hq : ∀ (n : ℕ) (σ : B.nonDegenerate n), ∃ κ : _root_.stdSimplex ℝ (Fin (n + 1)) →
        _root_.stdSimplex ℝ (Fin (n + 1)) → E → E,
      (∀ t' t e, q e = simplexMap σ.1 t → q (κ t' t e) = simplexMap σ.1 t') ∧
      (∀ t e, q e = simplexMap σ.1 t → κ t t e = e) ∧
      (∀ t'' t' t e, q e = simplexMap σ.1 t → κ t'' t' (κ t' t e) = κ t'' t e) ∧
      ∀ (Z : Type) [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
        (t' t : C(Z, _root_.stdSimplex ℝ (Fin (n + 1)))) (e : C(Z, E)),
        (∀ z, q (e z) = simplexMap σ.1 (t z)) → Continuous fun z => κ (t' z) (t z) (e z))
    (A : Finset (Σ n, B.nonDegenerate n)) :
    ∀ x ∈ ⋃ c ∈ A, range (simplexMap c.2.1), ∃ V : Set (SSet.toTop.obj B), IsOpen V ∧ x ∈ V ∧
      HasCompactTransport q (V ∩ ⋃ c ∈ A, range (simplexMap c.2.1)) := by
  classical
  suffices key : ∀ (N : ℕ) (A : Finset (Σ n, B.nonDegenerate n)), (∀ c ∈ A, c.1 < N) →
      ∀ x ∈ ⋃ c ∈ A, range (simplexMap c.2.1), ∃ V : Set (SSet.toTop.obj B), IsOpen V ∧ x ∈ V ∧
        HasCompactTransport q (V ∩ ⋃ c ∈ A, range (simplexMap c.2.1)) from
    key (A.sup Sigma.fst + 1) A fun c hc => Nat.lt_succ_of_le (Finset.le_sup (f := Sigma.fst) hc)
  intro N
  induction N with
  | zero =>
    intro A hA x hx
    obtain ⟨c, hc, -⟩ := mem_iUnion₂.1 hx
    exact absurd (hA c hc) (Nat.not_lt_zero _)
  | succ N ih =>
    intro A hA
    -- the simplices below dimension `N` and the cells of the faces of the others
    choose fdim fmap hfepi fcell hfcell using fun (σ : B.nonDegenerate N)
        (k : Σ k : Fin N, (⦋(k : ℕ)⦌ : SimplexCategory) ⟶ ⦋N⦌) =>
      B.exists_nonDegenerate (B.map k.2.op σ.1)
    have hfdim : ∀ σ k, fdim σ k < N := fun σ k =>
      haveI := hfepi σ k
      (SimplexCategory.len_le_of_epi (fmap σ k)).trans_lt k.1.2
    have : ∀ k : Fin N, Fintype ((⦋(k : ℕ)⦌ : SimplexCategory) ⟶ ⦋N⦌) := fun _ =>
      Fintype.ofFinite _
    set A₀ : Finset (Σ n, B.nonDegenerate n) :=
      A.filter fun c : Σ n, B.nonDegenerate n => c.1 < N with hA₀
    set top : Finset (B.nonDegenerate N) :=
      A.preimage (fun σ => (⟨N, σ⟩ : Σ n, B.nonDegenerate n))
        (fun σ _ τ _ h => eq_of_heq (Sigma.mk.inj_iff.1 h).2) with htop
    set A₁ : Finset (Σ n, B.nonDegenerate n) :=
      A₀ ∪ top.biUnion fun σ => Finset.univ.image fun k => ⟨fdim σ k, fcell σ k⟩ with hA₁
    have hA₁N : ∀ c ∈ A₁, c.1 < N := by
      intro c hc
      simp only [hA₁, hA₀, Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion,
        Finset.mem_image] at hc
      rcases hc with hc | ⟨σ, -, k, -, rfl⟩
      · exact hc.2
      · exact hfdim σ k
    suffices hstep : ∀ T : Finset (B.nonDegenerate N), T ⊆ top →
        ∀ x ∈ (⋃ c ∈ A₁, range (simplexMap c.2.1)) ∪ ⋃ σ ∈ T, range (simplexMap σ.1),
          ∃ V : Set (SSet.toTop.obj B), IsOpen V ∧ x ∈ V ∧ HasCompactTransport q
            (V ∩ ((⋃ c ∈ A₁, range (simplexMap c.2.1)) ∪ ⋃ σ ∈ T, range (simplexMap σ.1))) by
      have hsub : (⋃ c ∈ A, range (simplexMap c.2.1)) ⊆
          (⋃ c ∈ A₁, range (simplexMap c.2.1)) ∪ ⋃ σ ∈ top, range (simplexMap σ.1) := by
        refine iUnion₂_subset fun c hc => ?_
        rcases Nat.lt_succ_iff_lt_or_eq.1 (hA c hc) with hlt | heq
        · exact subset_union_of_subset_left (subset_biUnion_of_mem (u := fun c => range
            (simplexMap c.2.1)) (Finset.mem_union_left _ ((Finset.mem_filter
              (p := fun c : Σ n, B.nonDegenerate n => c.1 < N)).2 ⟨hc, hlt⟩))) _
        · obtain ⟨n, σ⟩ := c
          obtain rfl : n = N := heq
          refine subset_union_of_subset_right (subset_biUnion_of_mem
            (u := fun σ : B.nonDegenerate n => range (simplexMap σ.1)) (x := σ) ?_) _
          exact Finset.mem_preimage.2 hc
      intro x hx
      obtain ⟨V, hV, hxV, hVt⟩ := hstep top subset_rfl x (hsub hx)
      exact ⟨V, hV, hxV, hVt.mono (inter_subset_inter_right _ hsub)⟩
    intro T
    induction T using Finset.induction with
    | empty =>
      intro _
      simpa using ih A₁ hA₁N
    | @insert σ T hσ ihT =>
      intro hT
      obtain ⟨κ, hκp, hκid, hκκ, hκc⟩ := hq N σ
      obtain ⟨b, r, hb, hr, hrd, hrid⟩ := exists_radialRetraction N
      have hlow : ∀ t : _root_.stdSimplex ℝ (Fin (N + 1)), (∃ j, t j = 0) →
          simplexMap σ.1 t ∈ ⋃ c ∈ A₁, range (simplexMap c.2.1) := by
        intro t ht
        obtain ⟨k, i, w, hi, hw, hiw⟩ := exists_interior_face t
        have hk : k < N := by
          by_contra hle
          obtain ⟨j, hj⟩ := ht
          have hle' : k ≤ N := by simpa using Fintype.card_le_of_injective _ hi.injective
          obtain rfl : k = N := by omega
          obtain ⟨a, rfl⟩ := (Finite.injective_iff_surjective
            (f := (i : Fin (k + 1) → Fin (k + 1)))).1 hi.injective j
          have := (stdSimplex_map_pos_iff i w (i a)).2 ⟨a, rfl, hw a⟩
          rw [hiw, hj] at this
          exact lt_irrefl _ this
        refine mem_iUnion₂.2 ⟨⟨_, fcell σ ⟨⟨k, hk⟩, i⟩⟩, Finset.mem_union_right _
          (Finset.mem_biUnion.2 ⟨σ, hT (Finset.mem_insert_self _ _),
            Finset.mem_image.2 ⟨⟨⟨k, hk⟩, i⟩, Finset.mem_univ _, rfl⟩⟩), ?_⟩
        rw [← hiw, ← simplexMap_map]
        exact ⟨_, ((congrArg (fun y => simplexMap y w) (hfcell σ ⟨⟨k, hk⟩, i⟩)).trans
          (simplexMap_map _ _ _)).symm⟩
      have hint : ∀ t : _root_.stdSimplex ℝ (Fin (N + 1)), (¬∃ j, t j = 0) → ∀ j, 0 < t j :=
        fun t ht j => lt_of_le_of_ne (_root_.stdSimplex.zero_le t j) fun h => ht ⟨j, h.symm⟩
      have hres := exists_hasCompactTransport_union_cell q (simplexMap σ.1)
        (d := {t | ∃ j, t j = 0}) (b := b) (fun ⟨j, hj⟩ => (hb j).ne' hj) hr hrd hrid
        (S := (⋃ c ∈ A₁, range (simplexMap c.2.1)) ∪ ⋃ τ ∈ T, range (simplexMap τ.1))
        ((isClosed_cells A₁).union (T.finite_toSet.isClosed_biUnion fun τ _ =>
          (isCompact_range (ContinuousMap.continuous _)).isClosed))
        (fun t ht => Or.inl (hlow t ht)) (fun t ht => ?_) (fun t ht t' htt => ?_)
        hκp hκid hκκ hκc (ihT fun τ hτ => hT (Finset.mem_insert_of_mem hτ))
      · rw [Finset.set_biUnion_insert, union_left_comm,
          union_comm (range (simplexMap σ.1))]
        exact hres
      · have hd := cellDim_simplexMap σ t (hint t ht)
        rintro (h | h)
        · obtain ⟨c, hc, s, hs⟩ := mem_iUnion₂.1 h
          have := cellDim_simplexMap_le c.2.1 s
          rw [hs, hd] at this
          exact absurd (hA₁N c hc) (by omega)
        · obtain ⟨τ, hτ, s, hs⟩ := mem_iUnion₂.1 h
          by_cases hs0 : ∃ j, s j = 0
          · have := cellDim_simplexMap_lt τ.1 s hs0
            rw [hs, hd] at this
            exact lt_irrefl _ this
          · have h2 := eq_of_simplexMap_eq τ σ s t (hint s hs0) (hint t ht) hs
            simp only [Sigma.mk.injEq, heq_eq_eq, true_and, Prod.mk.injEq] at h2
            exact hσ (h2.1 ▸ hτ)
      · by_cases hs0 : ∃ j, t' j = 0
        · have := cellDim_simplexMap_lt σ.1 t' hs0
          rw [htt, cellDim_simplexMap σ t (hint t ht)] at this
          exact absurd this (lt_irrefl _)
        · have h2 := eq_of_simplexMap_eq σ σ t' t (hint t' hs0) (hint t ht) htt
          simp only [Sigma.mk.injEq, heq_eq_eq, true_and, Prod.mk.injEq] at h2
          exact h2

end SSet
