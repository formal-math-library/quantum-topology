/-
Extending maps over a realisation cell by cell.
-/
import Canon.Lemmas.AlgebraicTopology.KanRealization.Cells
import Mathlib.Topology.TietzeExtension

/-!
# Extension cell by cell

* `SSet.exists_extend_cells`: a continuous function on a closed union of cells extends to the
  whole realisation as soon as it can be extended from the boundary of every other cell, a given
  pointwise condition being kept.
* `SSet.t2Space_toTop`: realisations are Hausdorff.
-/

noncomputable section

universe u v

open CategoryTheory Simplicial Opposite Limits Topology

namespace SSet

variable {X : SSet.{u}}

/-- The boundary of the topological simplex is closed. -/
theorem isClosed_exists_eq_zero (n : ℕ) :
    IsClosed ({t | ∃ j, t j = 0} : Set (_root_.stdSimplex ℝ (Fin (n + 1)))) := by
  have : ({t | ∃ j, t j = 0} : Set (_root_.stdSimplex ℝ (Fin (n + 1)))) =
      ⋃ j, ({t | t j = 0} : Set (_root_.stdSimplex ℝ (Fin (n + 1)))) := by
    ext t
    simp
  rw [this]
  exact isClosed_iUnion_of_finite fun j =>
    isClosed_eq ((continuous_apply j).comp continuous_subtype_val) continuous_const

/-- A boundary point of a simplex lies on a face. -/
theorem exists_map_δ_eq {n : ℕ} (t : _root_.stdSimplex ℝ (Fin (n + 2))) (j : Fin (n + 2))
    (hj : t j = 0) :
    ∃ s : _root_.stdSimplex ℝ (Fin (n + 1)),
      _root_.stdSimplex.map (SimplexCategory.δ j) s = t := by
  classical
  have hsum : ∑ a, t (j.succAbove a) = 1 := by
    have := _root_.stdSimplex.sum_eq_one t
    rwa [Fin.sum_univ_succAbove (fun a => t a) j, hj, zero_add] at this
  refine ⟨⟨fun a => t (j.succAbove a), fun a => _root_.stdSimplex.zero_le _ _, hsum⟩,
    _root_.stdSimplex.ext (funext fun i => ?_)⟩
  rw [_root_.stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨a, rfl⟩
  · rw [hj]
    refine Finset.sum_eq_zero fun a ha => ?_
    exact absurd (Finset.mem_filter.1 ha).2 (Fin.succAbove_ne _ a)
  · refine (Finset.sum_eq_single a (fun b hb hne => ?_) (fun h => ?_)).trans rfl
    · exact absurd (Fin.succAbove_right_injective (Finset.mem_filter.1 hb).2) hne
    · exact (h (Finset.mem_filter.2 ⟨Finset.mem_univ a, rfl⟩)).elim

/-- The interior of the topological simplex is dense. -/
theorem eq_univ_of_isClosed_of_interior_subset {n : ℕ}
    {C : Set (_root_.stdSimplex ℝ (Fin (n + 1)))} (hC : IsClosed C)
    (h : ∀ t : _root_.stdSimplex ℝ (Fin (n + 1)), (∀ j, 0 < t j) → t ∈ C) : C = Set.univ := by
  refine Set.eq_univ_of_forall fun t => ?_
  let f : ℕ → _root_.stdSimplex ℝ (Fin (n + 1)) := fun k =>
    ⟨fun j => (1 - 1 / (k + 2 : ℝ)) * t j + 1 / (k + 2 : ℝ) * (1 / (n + 1 : ℝ)), fun j => by
      have hk : 1 / (k + 2 : ℝ) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      have := _root_.stdSimplex.zero_le t j
      have : 0 ≤ 1 - 1 / (k + 2 : ℝ) := by linarith
      positivity, by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        _root_.stdSimplex.sum_eq_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      have hn : ((n + 1 : ℕ) : ℝ) • (1 / (n + 1 : ℝ)) = 1 := by
        rw [smul_eq_mul]
        push_cast
        field_simp
      rw [← Nat.cast_smul_eq_nsmul ℝ, hn]
      ring⟩
  refine hC.mem_of_tendsto (f := f) (b := Filter.atTop) ?_ (Filter.Eventually.of_forall fun k =>
    h _ fun j => ?_)
  · rw [tendsto_subtype_rng]
    refine tendsto_pi_nhds.2 fun j => ?_
    have h0 : Filter.Tendsto (fun k : ℕ => 1 / (k + 2 : ℝ)) Filter.atTop (𝓝 0) :=
      squeeze_zero (fun k => by positivity)
        (fun k => one_div_le_one_div_of_le (by positivity) (by linarith))
        tendsto_one_div_add_atTop_nhds_zero_nat
    have := ((h0.const_sub 1).mul_const (t j)).add (h0.mul_const (1 / (n + 1 : ℝ)))
    rw [sub_zero, one_mul, zero_mul, add_zero] at this
    exact this
  · have hk : 1 / (k + 2 : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    have h1 : 0 ≤ (1 - 1 / (k + 2 : ℝ)) * t j :=
      mul_nonneg (by linarith) (_root_.stdSimplex.zero_le t j)
    have h2 : (0 : ℝ) < 1 / (k + 2 : ℝ) * (1 / (n + 1 : ℝ)) := by positivity
    exact add_pos_of_nonneg_of_pos h1 h2

/-- The affine map of a split epimorphism is surjective. -/
theorem stdSimplex_map_surjective {n m : ℕ} (e : ⦋n⦌ ⟶ ⦋m⦌) [Epi e] :
    Function.Surjective (_root_.stdSimplex.map e :
      _root_.stdSimplex ℝ (Fin (n + 1)) → _root_.stdSimplex ℝ (Fin (m + 1))) := by
  have : IsSplitEpi e := isSplitEpi_of_epi e
  exact fun s => ⟨_root_.stdSimplex.map (section_ e) s, by
    rw [← stdSimplex_map_comp, IsSplitEpi.id]; exact _root_.stdSimplex.map_id_apply s⟩

/-- The points that are given or lie in a cell of dimension below `n`. -/
def extendDomain (S : Set (SSet.toTop.obj X)) (n : ℕ) : Set (SSet.toTop.obj X) :=
  S ∪ {x | cellDim x < n}

/-- A closed union of cells contains every closed cell whose interior it meets. -/
theorem simplexMap_mem_of_cell {S : Set (SSet.toTop.obj X)} (hS : IsClosed S)
    (hcell : ∀ n (σ : X.nonDegenerate n) (t s : _root_.stdSimplex ℝ (Fin (n + 1))),
      (∀ j, 0 < t j) → (∀ j, 0 < s j) → simplexMap σ.1 t ∈ S → simplexMap σ.1 s ∈ S)
    {n : ℕ} (σ : X.nonDegenerate n) {t : _root_.stdSimplex ℝ (Fin (n + 1))} (ht : ∀ j, 0 < t j)
    (h : simplexMap σ.1 t ∈ S) (s : _root_.stdSimplex ℝ (Fin (n + 1))) : simplexMap σ.1 s ∈ S :=
  Set.eq_univ_iff_forall.1 (eq_univ_of_isClosed_of_interior_subset
    (hS.preimage (simplexMap σ.1).continuous) fun r hr => hcell n σ t r ht hr h) s

/-- A function on a closed union of cells extends over the realisation, keeping a pointwise
condition, if this is possible from the boundary of each of the other cells. -/
theorem exists_extend_cells {Z : Type v} [TopologicalSpace Z] (S : Set (SSet.toTop.obj X))
    (hS : IsClosed S)
    (hcell : ∀ n (σ : X.nonDegenerate n) (t s : _root_.stdSimplex ℝ (Fin (n + 1))),
      (∀ j, 0 < t j) → (∀ j, 0 < s j) → simplexMap σ.1 t ∈ S → simplexMap σ.1 s ∈ S)
    (g : C(S, Z)) (Q : SSet.toTop.obj X → Z → Prop) (hg : ∀ a : S, Q a (g a))
    (h : ∀ n (σ : X.nonDegenerate n), (∀ t, (∀ j, 0 < t j) → simplexMap σ.1 t ∉ S) →
      ∀ b : {t : _root_.stdSimplex ℝ (Fin (n + 1)) // ∃ j, t j = 0} → Z, Continuous b →
        (∀ t, Q (simplexMap σ.1 t.1) (b t)) →
          ∃ c : C(_root_.stdSimplex ℝ (Fin (n + 1)), Z),
            (∀ t, c t.1 = b t) ∧ ∀ t, Q (simplexMap σ.1 t) (c t)) :
    ∃ G : C(SSet.toTop.obj X, Z), (∀ a : S, G a = g a) ∧ ∀ x, Q x (G x) := by
  classical
  choose y ty hty hy using exists_cell (X := X)
  let Good : ∀ n, (extendDomain S n → Z) → Prop := fun n G =>
    (∀ a : S, G ⟨a, Or.inl a.2⟩ = g a) ∧ (∀ x : extendDomain S n, Q x.1 (G x)) ∧
      ∀ m (σ : X _⦋m⦌) (hσ : ∀ t, simplexMap σ t ∈ extendDomain S n),
        Continuous fun t => G ⟨simplexMap σ t, hσ t⟩
  have step : ∀ (n : ℕ) (G : {G : extendDomain S n → Z // Good n G}),
      ∃ G' : {G : extendDomain S (n + 1) → Z // Good (n + 1) G}, ∀ x (hx : x ∈ extendDomain S n),
        G'.1 ⟨x, hx.imp_right Nat.lt_succ_of_lt⟩ = G.1 ⟨x, hx⟩ := by
    rintro n ⟨G, hGg, hGQ, hGc⟩
    have hbd : ∀ (σ : X.nonDegenerate n)
        (t : {t : _root_.stdSimplex ℝ (Fin (n + 1)) // ∃ j, t j = 0}),
        simplexMap σ.1 t.1 ∈ extendDomain S n := fun σ t =>
      Or.inr (cellDim_simplexMap_lt σ.1 t.1 t.2)
    have hbc : ∀ σ : X.nonDegenerate n,
        Continuous fun t => G ⟨simplexMap σ.1 t.1, hbd σ t⟩ := by
      intro σ
      rcases n with _ | n
      · have : IsEmpty {t : _root_.stdSimplex ℝ (Fin (0 + 1)) // ∃ j, t j = 0} := ⟨fun t => by
          obtain ⟨j, hj⟩ := t.2
          rw [Subsingleton.elim (α := _root_.stdSimplex ℝ (Fin (0 + 1))) t.1 (_root_.stdSimplex.vertex j)] at hj
          simp at hj
          ⟩
        exact continuous_of_discreteTopology
      · rw [continuous_iff_isClosed]
        intro s hs
        let F : Fin (n + 2) → Set (_root_.stdSimplex ℝ (Fin (n + 2))) := fun j =>
          _root_.stdSimplex.map (SimplexCategory.δ j) ''
            ((fun r => G ⟨simplexMap (X.map (SimplexCategory.δ j).op σ.1) r, Or.inr
              (lt_of_le_of_lt (cellDim_simplexMap_le _ _) (Nat.lt_succ_self n))⟩) ⁻¹' s)
        have hF : IsClosed (⋃ j, F j) := isClosed_iUnion_of_finite fun j =>
          ((hs.preimage (hGc n (X.map (SimplexCategory.δ j).op σ.1) _)).isCompact.image
            (_root_.stdSimplex.continuous_map _)).isClosed
        convert hF.preimage continuous_subtype_val using 1
        ext t
        obtain ⟨j, hj⟩ := t.2
        simp only [Set.mem_preimage, Set.mem_iUnion, F, Set.mem_image]
        constructor
        · intro ht
          obtain ⟨r, hr⟩ := exists_map_δ_eq t.1 j hj
          refine ⟨j, r, ?_, hr⟩
          have h' : (⟨simplexMap (X.map (SimplexCategory.δ j).op σ.1) r, Or.inr
              (lt_of_le_of_lt (cellDim_simplexMap_le _ _) (Nat.lt_succ_self n))⟩ :
              extendDomain S (n + 1)) = ⟨simplexMap σ.1 t.1, hbd σ t⟩ :=
            Subtype.ext (show _ = simplexMap σ.1 t.1 by rw [← hr, ← simplexMap_map])
          rw [h']
          exact ht
        · rintro ⟨i, r, hr, hrt⟩
          have h' : (⟨simplexMap (X.map (SimplexCategory.δ i).op σ.1) r, Or.inr
              (lt_of_le_of_lt (cellDim_simplexMap_le _ _) (Nat.lt_succ_self n))⟩ :
              extendDomain S (n + 1)) = ⟨simplexMap σ.1 t.1, hbd σ t⟩ :=
            Subtype.ext (show _ = simplexMap σ.1 t.1 by rw [← hrt, ← simplexMap_map])
          rw [h'] at hr
          exact hr
    have hc : ∀ σ : X.nonDegenerate n, ∃ c : C(_root_.stdSimplex ℝ (Fin (n + 1)), Z),
        (∀ t, (∀ j, 0 < t j) → simplexMap σ.1 t ∉ S) →
          (∀ t, c t.1 = G ⟨simplexMap σ.1 t.1, hbd σ t⟩) ∧ ∀ t, Q (simplexMap σ.1 t) (c t) := by
      intro σ
      by_cases hσ : ∀ t, (∀ j, 0 < t j) → simplexMap σ.1 t ∉ S
      · obtain ⟨c, hc⟩ := h n σ hσ _ (hbc σ) fun t => hGQ ⟨_, hbd σ t⟩
        exact ⟨c, fun _ => hc⟩
      · simp only [not_forall, not_not] at hσ
        obtain ⟨t, ht, htS⟩ := hσ
        exact ⟨⟨fun s => g ⟨simplexMap σ.1 s, simplexMap_mem_of_cell hS hcell σ ht htS s⟩,
          g.continuous.comp ((simplexMap σ.1).continuous.subtype_mk _)⟩,
          fun hn => absurd htS (hn t ht)⟩
    choose c hc using hc
    have hnew : ∀ x ∈ extendDomain S (n + 1), x ∉ extendDomain S n → cellDim x = n := by
      intro x hx hxn
      rcases hx with hx | hx
      · exact absurd (Or.inl hx) hxn
      · exact Nat.eq_of_le_of_lt_succ (not_lt.1 fun h => hxn (Or.inr h)) hx
    let cell : ∀ x, cellDim x = n → X.nonDegenerate n := fun x hx => hx ▸ y x
    let coord : ∀ x, cellDim x = n → _root_.stdSimplex ℝ (Fin (n + 1)) := fun x hx => hx ▸ ty x
    have hcoord : ∀ x (hx : cellDim x = n),
        (∀ j, 0 < coord x hx j) ∧ simplexMap (cell x hx).1 (coord x hx) = x := by
      rintro x rfl
      exact ⟨hty x, hy x⟩
    let G' : extendDomain S (n + 1) → Z := fun x =>
      if hx : x.1 ∈ extendDomain S n then G ⟨x.1, hx⟩
      else c (cell x.1 (hnew x.1 x.2 hx)) (coord x.1 (hnew x.1 x.2 hx))
    have hnewS : ∀ x (hx : x ∈ extendDomain S (n + 1)) (hxn : x ∉ extendDomain S n) t,
        (∀ j, 0 < t j) → simplexMap (cell x (hnew x hx hxn)).1 t ∉ S := by
      intro x hx hxn t ht htS
      obtain ⟨hp, hv⟩ := hcoord x (hnew x hx hxn)
      exact hxn (Or.inl (hv ▸ hcell _ _ t _ ht hp htS))
    have hpos : ∀ (x : extendDomain S (n + 1)) (hx : x.1 ∈ extendDomain S n),
        G' x = G ⟨x.1, hx⟩ := fun x hx => dif_pos hx
    refine ⟨⟨G', fun a => ?_, fun x => ?_, fun m σ hσ => ?_⟩, fun x hx => dif_pos hx⟩
    · exact (dif_pos (show a.1 ∈ extendDomain S n from Or.inl a.2)).trans (hGg a)
    · by_cases hx : x.1 ∈ extendDomain S n
      · simpa only [G', dif_pos hx] using hGQ ⟨x.1, hx⟩
      · have := ((hc (cell x.1 (hnew x.1 x.2 hx))) (hnewS x.1 x.2 hx)).2
          (coord x.1 (hnew x.1 x.2 hx))
        rw [(hcoord x.1 _).2] at this
        simpa only [G', dif_neg hx] using this
    · obtain ⟨k, e, he, τ, hτ⟩ := X.exists_nonDegenerate σ
      have hτmem : ∀ r, simplexMap τ.1 r ∈ extendDomain S (n + 1) := by
        intro r
        obtain ⟨t, rfl⟩ := stdSimplex_map_surjective e r
        have := hσ t
        rwa [hτ, simplexMap_map] at this
      suffices hcont : Continuous fun r => G' ⟨simplexMap τ.1 r, hτmem r⟩ by
        refine (hcont.comp (_root_.stdSimplex.continuous_map e)).congr fun t => ?_
        exact congrArg G' (Subtype.ext (show simplexMap τ.1 (_root_.stdSimplex.map e t) = simplexMap σ t by
          rw [hτ, simplexMap_map]))
      by_cases hk : ∀ r, simplexMap τ.1 r ∈ extendDomain S n
      · exact (hGc k τ.1 hk).congr fun r => (hpos ⟨_, hτmem r⟩ (hk r)).symm
      · simp only [not_forall] at hk
        obtain ⟨r₀, hr₀⟩ := hk
        have hint : ∀ r, (∀ j, 0 < r j) → simplexMap τ.1 r ∉ S := fun r hr hrS =>
          hr₀ (Or.inl (simplexMap_mem_of_cell hS hcell τ hr hrS r₀))
        have hkn : k = n := by
          have h1 : n ≤ k := by
            have := (hnew _ (hτmem r₀) hr₀) ▸ cellDim_simplexMap_le τ.1 r₀
            exact this
          obtain ⟨b, hb⟩ : ∃ b : _root_.stdSimplex ℝ (Fin (k + 1)), ∀ j, 0 < b j := by
            by_contra hno
            simp only [not_exists] at hno
            have := eq_univ_of_isClosed_of_interior_subset (isClosed_empty (X := _root_.stdSimplex ℝ (Fin (k + 1)))) fun t ht => absurd ht (hno t)
            exact (Set.univ_eq_empty_iff.1 this.symm).false r₀
          rcases hτmem b with hbS | hbd'
          · exact absurd hbS (hint b hb)
          · change cellDim _ < n + 1 at hbd'
            rw [cellDim_simplexMap τ b hb] at hbd'
            omega
        subst hkn
        refine (c τ).continuous.congr fun r => ?_
        by_cases hr : simplexMap τ.1 r ∈ extendDomain S k
        · have hz : ∃ j, r j = 0 := by
            by_contra hno
            have hr' : ∀ j, 0 < r j := fun j => lt_of_le_of_ne (_root_.stdSimplex.zero_le r j)
              fun hj => hno ⟨j, hj.symm⟩
            rcases hr with hrS | hrd
            · exact hint r hr' hrS
            · change cellDim _ < k at hrd
              rw [cellDim_simplexMap τ r hr'] at hrd
              exact lt_irrefl _ hrd
          exact ((hc τ hint).1 ⟨r, hz⟩).trans (hpos ⟨_, hτmem r⟩ hr).symm
        · have hr' : ∀ j, 0 < r j := fun j => lt_of_le_of_ne (_root_.stdSimplex.zero_le r j)
            fun hj => hr (Or.inr (cellDim_simplexMap_lt τ.1 r ⟨j, hj.symm⟩))
          refine Eq.trans ?_ (dif_neg hr).symm
          obtain ⟨hp, hv⟩ := hcoord _ (hnew _ (hτmem r) hr)
          have := eq_of_simplexMap_eq (cell _ (hnew _ (hτmem r) hr)) τ _ r hp hr' hv
          exact (congrArg (fun p : X.nonDegenerate k × _root_.stdSimplex ℝ (Fin (k + 1)) =>
            c p.1 p.2) (eq_of_heq (Sigma.mk.inj this).2)).symm
  have hzero : ∀ x, x ∈ extendDomain S 0 → x ∈ S := fun x hx =>
    hx.resolve_right (Nat.not_lt_zero _)
  have base : {G : extendDomain S 0 → Z // Good 0 G} :=
    ⟨fun x => g ⟨x.1, hzero x.1 x.2⟩, fun a => rfl, fun x => hg ⟨x.1, hzero x.1 x.2⟩,
      fun m σ hσ => g.continuous.comp ((simplexMap σ).continuous.subtype_mk _)⟩
  choose next hnext using step
  let seq : ∀ n, {G : extendDomain S n → Z // Good n G} := fun n => Nat.rec base next n
  have hmono : ∀ (n m : ℕ) x (hx : x ∈ extendDomain S n) (hle : n ≤ m),
      (seq m).1 ⟨x, hx.imp_right fun hd => lt_of_lt_of_le hd hle⟩ = (seq n).1 ⟨x, hx⟩ := by
    intro n m x hx hle
    induction hle with
    | refl => rfl
    | @step m hle ih => exact (hnext m (seq m) x _).trans ih
  have hmem : ∀ x, x ∈ extendDomain S (cellDim x + 1) := fun x => Or.inr (Nat.lt_succ_self _)
  refine ⟨⟨fun x => (seq _).1 ⟨x, hmem x⟩, continuous_iff_simplexMap.2 fun n σ => ?_⟩,
    fun a => (seq (cellDim a.1 + 1)).2.1 a, fun x => (seq _).2.2.1 ⟨x, hmem x⟩⟩
  refine ((seq (n + 1)).2.2.2 n σ.1 fun t =>
    Or.inr (Nat.lt_succ_of_le (cellDim_simplexMap_le σ.1 t))).congr fun t => ?_
  exact hmono _ _ _ (hmem _) (Nat.succ_le_succ (cellDim_simplexMap_le σ.1 t))

/-- Two distinct points of a realisation are separated by a continuous real function. -/
theorem exists_separating {a b : SSet.toTop.obj X} (hab : a ≠ b) :
    ∃ G : C(SSet.toTop.obj X, ℝ), G a = 1 ∧ G b = 0 := by
  classical
  let g : C((∅ : Set (SSet.toTop.obj X)), ℝ) :=
    ⟨fun x => (Set.notMem_empty _ x.2).elim, continuous_of_discreteTopology⟩
  suffices hcells : ∀ n (σ : X.nonDegenerate n)
      (f : {t : _root_.stdSimplex ℝ (Fin (n + 1)) // ∃ j, t j = 0} → ℝ), Continuous f →
      (∀ t, (simplexMap σ.1 t.1 = a → f t = 1) ∧ (simplexMap σ.1 t.1 = b → f t = 0)) →
      ∃ c : C(_root_.stdSimplex ℝ (Fin (n + 1)), ℝ), (∀ t, c t.1 = f t) ∧
        ∀ t, (simplexMap σ.1 t = a → c t = 1) ∧ (simplexMap σ.1 t = b → c t = 0) by
    obtain ⟨G, -, hG⟩ := exists_extend_cells (∅ : Set (SSet.toTop.obj X)) isClosed_empty
      (fun _ _ _ _ _ _ h => h.elim) g (fun x v => (x = a → v = 1) ∧ (x = b → v = 0))
      (fun x => (Set.notMem_empty _ x.2).elim) fun n σ _ => hcells n σ
    exact ⟨G, (hG a).1 rfl, (hG b).2 rfl⟩
  intro n σ f hf hQ
  let B : Set (_root_.stdSimplex ℝ (Fin (n + 1))) := {t | ∃ j, t j = 0}
  let T : Set (_root_.stdSimplex ℝ (Fin (n + 1))) :=
    {t | (∀ j, 0 < t j) ∧ (simplexMap σ.1 t = a ∨ simplexMap σ.1 t = b)}
  have huniq : ∀ x, ({t | (∀ j, 0 < t j) ∧ simplexMap σ.1 t = x} :
      Set (_root_.stdSimplex ℝ (Fin (n + 1)))).Subsingleton := fun x t ht s hs =>
    congrArg Prod.snd (eq_of_heq (Sigma.mk.inj
      (eq_of_simplexMap_eq σ σ t s ht.1 hs.1 (ht.2.trans hs.2.symm))).2)
  have hT : T.Finite := ((huniq a).finite.union (huniq b).finite).subset fun t ht =>
    ht.2.imp (fun h => ⟨ht.1, h⟩) fun h => ⟨ht.1, h⟩
  let F : _root_.stdSimplex ℝ (Fin (n + 1)) → ℝ := fun t =>
    if ht : t ∈ B then f ⟨t, ht⟩ else if simplexMap σ.1 t = a then 1 else 0
  have hB : ContinuousOn F B := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact hf.congr fun t => ((dif_pos t.2 : F t.1 = f ⟨t.1, t.2⟩)).symm
  have hF : ContinuousOn F (B ∪ T) :=
    hB.union_of_isClosed (hT.continuousOn F) (isClosed_exists_eq_zero n) hT.isClosed
  obtain ⟨c, hc⟩ := ContinuousMap.exists_restrict_eq
    ((isClosed_exists_eq_zero n).union hT.isClosed)
    ⟨_, continuousOn_iff_continuous_domRestrict.1 hF⟩
  have hc' : ∀ t (ht : t ∈ B ∪ T), c t = F t := fun t ht => DFunLike.congr_fun hc ⟨t, ht⟩
  refine ⟨c, fun t => (hc' t.1 (Or.inl t.2)).trans (dif_pos t.2), fun t => ?_⟩
  by_cases hz : t ∈ B
  · rw [hc' t (Or.inl hz), show F t = f ⟨t, hz⟩ from dif_pos hz]
    exact hQ ⟨t, hz⟩
  · have hp : ∀ j, 0 < t j := fun j => lt_of_le_of_ne (_root_.stdSimplex.zero_le t j)
      fun hj => hz ⟨j, hj.symm⟩
    have hFt : F t = if simplexMap σ.1 t = a then 1 else 0 := dif_neg hz
    constructor
    · intro hta
      rw [hc' t (Or.inr ⟨hp, Or.inl hta⟩), hFt, if_pos hta]
    · intro htb
      rw [hc' t (Or.inr ⟨hp, Or.inr htb⟩), hFt, if_neg fun hta => hab (hta.symm.trans htb)]

/-- The realisation of a simplicial set is Hausdorff. -/
theorem t2Space_toTop : T2Space (SSet.toTop.obj X) := by
  refine ⟨fun a b hab => ?_⟩
  obtain ⟨G, h1, h0⟩ := exists_separating hab
  obtain ⟨U, V, hU, hV, hUa, hVb, hd⟩ := t2_separation (show G a ≠ G b by rw [h1, h0]; norm_num)
  exact ⟨G ⁻¹' U, G ⁻¹' V, hU.preimage G.continuous, hV.preimage G.continuous, hUa, hVb,
    hd.preimage G⟩

end SSet
