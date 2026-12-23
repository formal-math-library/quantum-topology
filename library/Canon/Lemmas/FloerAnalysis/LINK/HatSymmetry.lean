/-
The totals of hat grid homology of a link are symmetric.
-/
import Canon.Lemmas.FloerAnalysis.LINK.GridTilde
import Canon.Lemmas.Grid.EulerCharacteristic
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# The symmetry of hat grid homology of a link

The tilde totals are the sums of the translates of the hat totals by the sums of basis vectors
over the sets of unmarked columns.  As the hat totals have finite support, the symmetry
`s ↦ -s - (n_c - 1)_c` of the tilde totals gives the symmetry `s ↦ -s` of the hat totals
(Manolescu, Ozsváth, Szabó and Thurston, Section 2).

## Main results

* `FloerAnalysis.Link.eq_zero_of_sum_translate_eq_zero`: sums of translates determine a function.
* `FloerAnalysis.Link.hatTotal_neg`: the symmetry.
-/

noncomputable section

open scoped Manifold

namespace FloerAnalysis.Link

open _root_.Grid _root_.Grid.Diagram

variable {n l : ℕ} {κ ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A finitely supported function whose sums over the translates by the sums of subsets of basis
vectors vanish is zero. -/
theorem eq_zero_of_sum_translate_eq_zero (f : κ → ι) (V : Finset κ) {g : (ι → ℚ) → ℤ}
    (hfin : g.support.Finite)
    (h : ∀ s, ∑ T ∈ V.powerset, g (s + ∑ i ∈ T, (Pi.single (f i) 1 : ι → ℚ)) = 0) : g = 0 := by
  classical
  by_contra hg
  have hne : g.support.Nonempty := Function.support_nonempty_iff.2 hg
  obtain ⟨s₀, hs₀, hmin⟩ := Finset.exists_min_image hfin.toFinset (fun s => ∑ c, s c)
    (by simpa using hne)
  have h0 := h (s₀ - ∑ i ∈ V, Pi.single (f i) 1)
  rw [Finset.sum_eq_single V] at h0
  · rw [sub_add_cancel] at h0
    exact (by simpa using hs₀ : g s₀ ≠ 0) h0
  · intro T hT hTV
    by_contra hne'
    have hsub : T ⊆ V := Finset.mem_powerset.1 hT
    have hlt : (T.card : ℚ) < V.card :=
      Nat.cast_lt.2 (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hsub, hTV⟩))
    have hsum : ∀ U : Finset κ,
        ∑ c, (∑ i ∈ U, Pi.single (f i) (1 : ℚ) : ι → ℚ) c = (U.card : ℚ) := fun U => by
      simp only [Finset.sum_apply]
      rw [Finset.sum_comm]
      simp [Pi.single_apply]
    have hle := hmin _ (hfin.mem_toFinset.2 hne')
    simp only [Pi.add_apply, Pi.sub_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      hsum] at hle
    linarith
  · exact fun hV => absurd (Finset.mem_powerset.2 Finset.Subset.rfl) hV

variable (G : Diagram n) (u : G.Component → Fin n)

/-- The total over the Maslov gradings of hat grid homology with the marked columns `u`. -/
def hatTotal (s : G.Component → ℚ) : ℕ :=
  ∑ᶠ d : ℤ, Module.finrank (ZMod 2)
    (G.gridHomology (ZMod 2) (fun _ => 1) (Finset.univ.image u) d s)

variable (hu : ∀ c, G.comp (u c) = c)

include hu in
/-- Hat grid homology is nonzero in finitely many bidegrees only. -/
theorem finite_setOf_finrank_gridHomology_ne_zero :
    {p : ℤ × (G.Component → ℚ) | Module.finrank (ZMod 2)
      (G.gridHomology (ZMod 2) (fun _ => 1) (Finset.univ.image u) p.1 p.2) ≠ 0}.Finite := by
  classical
  refine (G.finite_setOf_nontrivial_gridHomology (ZMod 2) (S := fun _ => 1) (Or.inl rfl)
    (Finset.univ.image u)
    fun c => ⟨u c, Finset.mem_image_of_mem u (Finset.mem_univ c), hu c⟩).subset fun p hp => ?_
  rw [Set.mem_ofPred_eq] at hp ⊢
  exact Module.nontrivial_of_finrank_pos (Nat.pos_of_ne_zero hp)

/-- The dimension of a finite product of finite-dimensional spaces. -/
private theorem finrank_pi_moduleCat {α : Type} [Fintype α] (φ : α → ModuleCat.{0} (ZMod 2))
    (h : ∀ a, Module.Finite (ZMod 2) (φ a)) :
    Module.finrank (ZMod 2) (∀ a, φ a) = ∑ a, Module.finrank (ZMod 2) (φ a) :=
  Module.finrank_pi_fintype _

include hu in
/-- A tilde dimension is the sum of translated hat dimensions. -/
theorem finrank_gridHomology_univ_eq_sum (d : ℤ) (s : G.Component → ℚ) :
    Module.finrank (ZMod 2) (G.gridHomology (ZMod 2) (fun _ => 1) Finset.univ d s) =
      ∑ T ∈ (Finset.univ.image u)ᶜ.powerset, Module.finrank (ZMod 2)
        (G.gridHomology (ZMod 2) (fun _ => 1) (Finset.univ.image u) (d + T.card)
          (s + ∑ i ∈ T, Pi.single (G.comp i) 1)) := by
  classical
  obtain ⟨F⟩ := G.nonempty_gridHomology_univ_equiv_pi_subsets (k := ZMod 2) u hu d s
  have hfin : ∀ T : {T : Finset (Fin n) // T ⊆ (Finset.univ.image u)ᶜ}, Module.Finite (ZMod 2)
      (G.gridHomology (ZMod 2) (fun _ => 1) (Finset.univ.image u) (d + T.1.card)
        (s + ∑ i ∈ T.1, Pi.single (G.comp i) 1)) := fun T =>
    G.finite_gridHomology (ZMod 2) _ _ _ _
  rw [F.finrank_eq, finrank_pi_moduleCat (fun T : {T : Finset (Fin n) //
    T ⊆ (Finset.univ.image u)ᶜ} => G.gridHomology (ZMod 2) (fun _ => 1) (Finset.univ.image u)
      (d + T.1.card) (s + ∑ i ∈ T.1, Pi.single (G.comp i) 1)) hfin]
  have key : ∀ φ : Finset (Fin n) → ℕ, ∑ T : {T : Finset (Fin n) //
      T ⊆ (Finset.univ.image u)ᶜ}, φ T.1 = ∑ T ∈ (Finset.univ.image u)ᶜ.powerset, φ T :=
    fun φ => (Finset.sum_subtype _ (fun T => Finset.mem_powerset) φ).symm
  convert key fun T => Module.finrank (ZMod 2) (G.gridHomology (ZMod 2) (fun _ => 1)
    (Finset.univ.image u) (d + T.card) (s + ∑ i ∈ T, Pi.single (G.comp i) 1)) using 2

include hu in
/-- A tilde total is the sum of translated hat totals. -/
theorem finsum_finrank_gridHomology_univ_eq_sum (s : G.Component → ℚ) :
    ∑ᶠ d : ℤ, Module.finrank (ZMod 2) (G.gridHomology (ZMod 2) (fun _ => 1) Finset.univ d s) =
      ∑ T ∈ (Finset.univ.image u)ᶜ.powerset,
        hatTotal G u (s + ∑ i ∈ T, Pi.single (G.comp i) 1) := by
  classical
  let f : Finset (Fin n) → ℤ → ℕ := fun T d => Module.finrank (ZMod 2)
    (G.gridHomology (ZMod 2) (fun _ => 1) (Finset.univ.image u) d
      (s + ∑ i ∈ T, Pi.single (G.comp i) 1))
  have h1 : ∀ d, Module.finrank (ZMod 2)
      (G.gridHomology (ZMod 2) (fun _ => 1) Finset.univ d s) =
        ∑ T ∈ (Finset.univ.image u)ᶜ.powerset, f T (d + T.card) :=
    fun d => finrank_gridHomology_univ_eq_sum G u hu d s
  rw [finsum_congr h1, finsum_sum_comm]
  · refine Finset.sum_congr rfl fun T _ => ?_
    exact finsum_comp_equiv (Equiv.addRight (T.card : ℤ)) (f := f T)
  · intro T _
    refine ((finite_setOf_finrank_gridHomology_ne_zero G u hu).image
      (fun p => p.1 - (T.card : ℤ))).subset fun d hd => ?_
    exact ⟨(d + T.card, s + ∑ i ∈ T, Pi.single (G.comp i) 1), hd, add_sub_cancel_right _ _⟩

include hu in
/-- **The symmetry of hat grid homology of a link.** -/
theorem hatTotal_neg {start : Fin l → Fin n}
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l}
    (hG : G.PresentsAt start K) (e : G.Component ≃ Fin l) (he : ∀ i, e (G.comp (start i)) = i)
    (s : G.Component → ℚ) : hatTotal G u (-s) = hatTotal G u s := by
  classical
  set V := (Finset.univ.image u)ᶜ with hV
  set N : G.Component → ℚ := ∑ i ∈ V, Pi.single (G.comp i) 1 with hN
  have hNc : ∀ c, N c = (G.numO c : ℚ) - 1 := fun c => by
    have hdiff : V.filter (fun i => G.comp i = c) = G.columns c \ {u c} := by
      ext i
      simp only [hV, Finset.mem_filter, Finset.mem_compl, Finset.mem_image, Finset.mem_univ,
        true_and, Finset.mem_sdiff, Finset.mem_singleton, G.mem_columns, not_exists]
      constructor
      · rintro ⟨h1, rfl⟩
        exact ⟨rfl, fun h => h1 (G.comp i) h.symm⟩
      · rintro ⟨rfl, h2⟩
        refine ⟨fun c' hc' => h2 ?_, rfl⟩
        rw [← hc', hu]
    have hcard : (G.columns c \ {u c}).card + 1 = G.numO c := by
      rw [Grid.Diagram.numO, ← Finset.card_sdiff_add_card_eq_card
        (Finset.singleton_subset_iff.2 (G.mem_columns.2 (hu c))), Finset.card_singleton]
    rw [hN, Finset.sum_apply]
    simp only [Pi.single_apply, eq_comm (a := c), Finset.sum_boole, hdiff, ← hcard]
    push_cast
    ring
  set g : (G.Component → ℚ) → ℤ := fun s => (hatTotal G u s : ℤ) - hatTotal G u (-s) with hg
  have hsupp : (Function.support fun s => hatTotal G u s).Finite := by
    refine ((finite_setOf_finrank_gridHomology_ne_zero G u hu).image Prod.snd).subset
      fun t ht => ?_
    by_contra hn
    refine ht (finsum_eq_zero_of_forall_eq_zero fun d => ?_)
    by_contra hd
    exact hn ⟨(d, t), hd, rfl⟩
  have hgfin : g.support.Finite := by
    refine (hsupp.union (hsupp.preimage neg_injective.injOn)).subset fun t ht => ?_
    by_contra hn
    simp only [Set.mem_union, Set.mem_preimage, Function.mem_support, not_or, not_not] at hn
    exact ht (by simp [hg, hn.1, hn.2])
  have key := eq_zero_of_sum_translate_eq_zero G.comp V hgfin fun t => by
    have h1 := tildeTotal_neg G hG e he fun i => t (e.symm i)
    simp only [tildeTotal] at h1
    rw [show (fun c => t (e.symm (e c))) = t from funext fun c => by simp,
      show (fun c => -t (e.symm (e c)) - ((G.numO (e.symm (e c)) : ℚ) - 1)) = -t - N from
        funext fun c => by simp [hNc], finsum_finrank_gridHomology_univ_eq_sum G u hu,
      finsum_finrank_gridHomology_univ_eq_sum G u hu] at h1
    rw [← hV] at h1
    have h2 : ∑ T ∈ V.powerset, hatTotal G u (-t - N + ∑ i ∈ T, Pi.single (G.comp i) 1) =
        ∑ T ∈ V.powerset, hatTotal G u (-(t + ∑ i ∈ T, Pi.single (G.comp i) 1)) := by
      refine Finset.sum_nbij' (V \ ·) (V \ ·)
        (fun T _ => Finset.mem_powerset.2 Finset.sdiff_subset)
        (fun T _ => Finset.mem_powerset.2 Finset.sdiff_subset)
        (fun T hT => Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.1 hT))
        (fun T hT => Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.1 hT))
        fun T hT => congrArg (hatTotal G u) ?_
      rw [hN, ← Finset.sum_sdiff (Finset.mem_powerset.1 hT)]
      abel
    simp only [hg, Finset.sum_sub_distrib, sub_eq_zero]
    exact_mod_cast h1.trans h2
  have := congrFun key s
  simp only [hg, Pi.zero_apply] at this
  omega

end FloerAnalysis.Link
