/-
Periodic domains through a handleslide.
-/
import Canon.FloerAnalysis.Moves
import Canon.Lemmas.FloerAnalysis.BP.SlidePants
import Canon.Lemmas.FloerAnalysis.BP.SlideSplit
import Canon.Lemmas.FloerAnalysis.ISO.PeriodicBridge

/-!
# Periodic domains through a handleslide

A function that splits along a family and a slid family differs by a multiple of the indicator of
the pair of pants from one that splits along the family and the old one.  The two agree off the
pants, and if the second vanishes so does the first.

## Main results

* `FloerAnalysis.BP.exists_isSplit_of_isSmoothHandleslide`: the statement above.
-/

open Set Filter Topology Metric
open scoped Manifold ContDiff

namespace FloerAnalysis.BP

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S]
  [T2Space S] {ι : Type*} [Fintype ι] {avoid : Set S}

/-- **Periodic domains through a handleslide.** -/
theorem exists_isSplit_of_isSmoothHandleslide {n m : ℕ} {γ : Fin n → Circle → S}
    {γ' : Fin m → Circle → S} (F : Isotopy.CutFamily S ι) {G : Isotopy.CutFamily S (Fin n)}
    (hG : ∀ l, G.curve l = range (γ l)) {G' : Isotopy.CutFamily S (Fin m)}
    (hG' : ∀ l, G'.curve l = range (γ' l)) (h : IsSmoothHandleslide avoid γ γ')
    (hX : ∀ p ∈ F.union ∩ G'.union,
      ∃ c, Manifold3.IsCrossingChart univ F.union G'.union p c)
    (hold : ∀ l, ∃ y ∈ range (γ l), y ∉ F.union) {φ : S → ℤ}
    (hφ : IsSplit F.union G'.union φ) :
    ∃ ψ : S → ℤ, IsSplit F.union G.union ψ ∧
      (∀ x ∈ avoid, x ∉ F.union ∪ G.union → x ∉ G'.union → ψ x = φ x) ∧
      ((∀ x ∉ F.union ∪ G.union, ψ x = 0) → ∀ x ∉ F.union ∪ G'.union, φ x = 0) := by
  classical
  obtain ⟨σ, i, j, hij, hsame, U, P, hUo, hsub, hinj, hP, hd, hav, -, hset⟩ := h
  obtain ⟨hKc, hfr, hbd⟩ := pants_image_topology hUo hsub hinj hP hd
  set K := P '' Manifold3.discWithHoles 2 with hK
  set C := range (γ' (σ j)) with hC
  -- the three boundary circles are three disjoint sets
  have hsub3 : ∀ a r, sphere a r ⊆ Manifold3.discWithHoles 2 →
      P '' sphere a r ⊆ P '' U := fun a r h => image_mono (h.trans hsub)
  have hmem : ∀ T ∈ ({range (γ i), range (γ j), C} : Set (Set S)),
      T ⊆ K ∧ T ⊆ closure (interior K) ∧ T ⊆ closure Kᶜ := fun T hT => hbd T (hset ▸ hT)
  have hdis3 : ∀ a r b s, sphere a r ⊆ U → sphere b s ⊆ U → Disjoint (sphere a r) (sphere b s) →
      Disjoint (P '' sphere a r) (P '' sphere b s) := fun a r b s h1 h2 h3 =>
    (hinj.image_inter h1 h2 ▸ by rw [h3.inter_eq, image_empty] :
      P '' sphere a r ∩ P '' sphere b s = ∅) |> disjoint_iff_inter_eq_empty.2
  have hjC : Disjoint (range (γ j)) C := by
    have hne : ∀ {a : ℂ} {r : ℝ}, 0 ≤ r → (P '' sphere a r).Nonempty := fun hr =>
      (NormedSpace.sphere_nonempty.2 hr).image P
    have hs : ∀ T ∈ ({P '' sphere (0 : ℂ) 3, P '' sphere 0 (1 / 4), P '' sphere 1 (1 / 4)} :
        Set (Set S)), T ⊆ K := fun T hT => (hbd T hT).1
    have hin : ∀ {z : ℂ}, z ∈ sphere (0 : ℂ) 3 ∪ sphere 0 (1 / 4) ∪ sphere 1 (1 / 4) → z ∈ U :=
      fun {z} hz => hsub <| by
        have hd0 : dist (1 : ℂ) 0 = 1 := by simp
        have h1 := dist_triangle z 1 0
        have h2 := dist_triangle_left (1 : ℂ) 0 z
        have e1 : ‖z - 1‖ = dist z 1 := (dist_eq_norm z 1).symm
        have e0 : ‖z‖ = dist z 0 := (dist_zero_right z).symm
        rcases hz with (hz | hz) | hz <;> rw [mem_sphere] at hz <;>
          refine ⟨by rw [e0]; norm_num; linarith, fun k hk => ?_⟩ <;>
          interval_cases k <;> simp only [Nat.cast_zero, Nat.cast_one, sub_zero, e1, e0] <;>
          linarith
    have hd01 := hdis3 0 3 0 (1 / 4) (fun z hz => hin (Or.inl (Or.inl hz)))
      (fun z hz => hin (Or.inl (Or.inr hz))) (Set.disjoint_left.2 fun z h1 h2 => by
        rw [mem_sphere] at h1 h2; linarith)
    have hd02 := hdis3 0 3 1 (1 / 4) (fun z hz => hin (Or.inl (Or.inl hz)))
      (fun z hz => hin (Or.inr hz)) (Set.disjoint_left.2 fun z h1 h2 => by
        rw [mem_sphere] at h1 h2
        have := dist_triangle z 1 0
        have h3 : dist (1 : ℂ) 0 = 1 := by simp
        linarith)
    have hd12 := hdis3 0 (1 / 4) 1 (1 / 4) (fun z hz => hin (Or.inl (Or.inr hz)))
      (fun z hz => hin (Or.inr hz)) (Set.disjoint_left.2 fun z h1 h2 => by
        rw [mem_sphere] at h1 h2
        have := dist_triangle_left (1 : ℂ) 0 z
        have h3 : dist (1 : ℂ) 0 = 1 := by simp
        linarith)
    set A₀ := P '' sphere (0 : ℂ) 3
    set A₁ := P '' sphere (0 : ℂ) (1 / 4)
    set A₂ := P '' sphere (1 : ℂ) (1 / 4)
    have n0 : A₀.Nonempty := hne (by norm_num)
    have n1 : A₁.Nonempty := hne (by norm_num)
    have n2 : A₂.Nonempty := hne (by norm_num)
    have hj : range (γ j) = A₀ ∨ range (γ j) = A₁ ∨ range (γ j) = A₂ := by
      have : range (γ j) ∈ ({A₀, A₁, A₂} : Set (Set S)) := hset ▸ Or.inr (Or.inl rfl)
      exact this
    have hCm : C = A₀ ∨ C = A₁ ∨ C = A₂ := by
      have : C ∈ ({A₀, A₁, A₂} : Set (Set S)) := hset ▸ Or.inr (Or.inr rfl)
      exact this
    have hne' : range (γ j) ≠ C := by
      intro he
      have h3 : ∀ T ∈ ({A₀, A₁, A₂} : Set (Set S)), T = range (γ i) ∨ T = C := by
        rw [hset, he]
        rintro T (h | h | h)
        exacts [Or.inl h, Or.inr h, Or.inr h]
      have e0 := h3 A₀ (Or.inl rfl)
      have e1 := h3 A₁ (Or.inr (Or.inl rfl))
      have e2 := h3 A₂ (Or.inr (Or.inr rfl))
      have f01 : A₀ ≠ A₁ := fun e => n0.ne_empty (disjoint_self.1 (by rwa [← e] at hd01))
      have f02 : A₀ ≠ A₂ := fun e => n0.ne_empty (disjoint_self.1 (by rwa [← e] at hd02))
      have f12 : A₁ ≠ A₂ := fun e => n1.ne_empty (disjoint_self.1 (by rwa [← e] at hd12))
      rcases e0 with e0 | e0 <;> rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2
      all_goals
        first
        | exact f01 (e0.trans e1.symm)
        | exact f02 (e0.trans e2.symm)
        | exact f12 (e1.trans e2.symm)
    rcases hj with e | e | e <;> rcases hCm with e' | e' | e' <;> rw [e, e'] at hne' ⊢
    all_goals
      first
      | exact absurd rfl hne'
      | exact hd01
      | exact hd02
      | exact hd12
      | exact hd01.symm
      | exact hd02.symm
      | exact hd12.symm
  have hCG : C ⊆ G'.union := (hG' (σ j)).symm.subset.trans (subset_iUnion G'.curve (σ j))
  have hBC : Disjoint G.union C := by
    refine Set.disjoint_iUnion_left.2 fun l => ?_
    rw [hG l]
    rcases eq_or_ne l j with rfl | hl
    · exact hjC
    · rw [← hsame l hl, hC, ← hG', ← hG']
      exact G'.disjoint fun e => hl (σ.injective e)
  have hsub' : G'.union ⊆ G.union ∪ C := by
    refine iUnion_subset fun l => ?_
    obtain ⟨l, rfl⟩ := σ.surjective l
    rw [hG']
    rcases eq_or_ne l j with rfl | hl
    · exact subset_union_right
    · rw [hsame l hl, ← hG]
      exact (subset_iUnion G.curve l).trans subset_union_left
  have hD : Dense (F.union ∪ (G.union ∪ C))ᶜ := by
    rw [compl_union, compl_union]
    exact (F.dense_compl_union.inter_of_isOpen_left
      ((G.dense_compl_union.inter_of_isOpen_left
        (hC ▸ hG' (σ j) ▸ (G'.isCut (σ j)).dense_compl) G.isClosed_union.isOpen_compl))
      F.isClosed_union.isOpen_compl)
  have hfr' : frontier K ⊆ G.union ∪ C := by
    refine hfr.trans ?_
    have hall : ∀ T ∈ ({range (γ i), range (γ j), C} : Set (Set S)), T ⊆ G.union ∪ C := by
      rintro T (rfl | rfl | rfl)
      · exact (hG i ▸ subset_iUnion G.curve i).trans subset_union_left
      · exact (hG j ▸ subset_iUnion G.curve j).trans subset_union_left
      · exact subset_union_right
    rw [← hset] at hall
    exact union_subset (union_subset (hall _ (Or.inl rfl)) (hall _ (Or.inr (Or.inl rfl))))
      (hall _ (Or.inr (Or.inr rfl)))
  have hCin := hmem C (Or.inr (Or.inr rfl))
  have hjin := hmem (range (γ j)) (Or.inr (Or.inl rfl))
  have hcurve : ∀ q ∈ C, ∀ N ∈ 𝓝 q, ∃ y ∈ N ∩ C, y ∉ F.union := by
    intro q hq N hN
    obtain ⟨y, hy, hyC, hyF⟩ := mem_closure_iff_nhds.1
      (Isotopy.subset_closure_sdiff_union (Isotopy.exists_crossingChart_swap hX) (σ j)
        (by rwa [hG'] : q ∈ G'.curve (σ j))) N hN
    exact ⟨y, ⟨hy, by rwa [hC, ← hG']⟩, hyF⟩
  have hφ' : IsSplit F.union (G.union ∪ C) φ := fun p => by
    obtain ⟨V, hV, hpV, f, g, hf, hg, hfg⟩ := hφ p
    exact ⟨V, hV, hpV, f, g, hf, hg.mono fun x hx => ⟨hx.1, fun h => hx.2 (hsub' h)⟩,
      fun x hx => hfg x ⟨hx.1, fun h => hx.2 (h.imp_right fun h => hsub' h)⟩⟩
  obtain ⟨k, ψ, hψ, hval⟩ := exists_isSplit_sub_indicator (c := G'.cut (σ j)) F.isClosed_union
    G.isClosed_union (hC ▸ hG' (σ j) ▸ G'.isCut (σ j))
    (hC ▸ hG' (σ j) ▸ G'.isConnected (σ j)) hBC hKc hfr' hCin.2.1 hCin.2.2 hcurve hD hφ'
  refine ⟨ψ, hψ, fun x hx hxG hxG' => ?_, fun hzero => ?_⟩
  · rw [hval x fun h => h.elim (fun h => hxG (Or.inl h))
        fun h => h.elim (fun h => hxG (Or.inr h)) fun h => hxG' (hCG h),
      indicator_of_notMem (fun h => Set.disjoint_left.1 hav h hx), mul_zero, sub_zero]
  have heq : ∀ x ∉ F.union ∪ (G.union ∪ C),
      φ x = k * K.indicator (fun _ => (1 : ℤ)) x := fun x hx => by
    have := hval x hx
    rw [hzero x fun h => hx (h.imp_right Or.inl)] at this
    linarith
  have hO : IsOpen (F.union ∪ G'.union)ᶜ :=
    (F.isClosed_union.union G'.isClosed_union).isOpen_compl
  -- the multiple is zero, seen at the old circle
  obtain ⟨y, hyj, hyF⟩ := hold j
  have hyG' : y ∉ G'.union := fun h => by
    obtain ⟨l, hl⟩ := G'.mem_union.1 h
    obtain ⟨l, rfl⟩ := σ.surjective l
    rw [hG'] at hl
    rcases eq_or_ne l j with rfl | hlj
    · exact Set.disjoint_left.1 hjC hyj hl
    · rw [hsame l hlj, ← hG] at hl
      exact Set.disjoint_left.1 (G.disjoint hlj) hl (by rwa [hG])
  have hev : ∀ᶠ x in 𝓝 y, φ x = φ y :=
    ((hφ.continuousOn.continuousAt (hO.mem_nhds fun h => h.elim hyF hyG'))).preimage_mem_nhds
      ((isOpen_discrete {φ y}).mem_nhds rfl)
  obtain ⟨N, hNsub, hN, hyN⟩ := _root_.mem_nhds_iff.1 hev
  have hvalue : ∀ O : Set S, IsOpen O → y ∈ closure O → ∀ e : ℤ,
      (∀ x ∈ O, K.indicator (fun _ => (1 : ℤ)) x = e) → φ y = k * e := by
    intro O hOo hyO e he
    obtain ⟨x, hxN, hxO⟩ := mem_closure_iff.1 hyO N hN hyN
    obtain ⟨x, ⟨hxN, hxO⟩, hx⟩ := hD.inter_open_nonempty _ (hN.inter hOo) ⟨x, hxN, hxO⟩
    rw [← show φ x = φ y from hNsub hxN, heq x hx, he x hxO]
  have h1 := hvalue _ isOpen_interior (hjin.2.1 hyj) 1 fun x hx =>
    indicator_of_mem (interior_subset hx) _
  have h0 := hvalue _ hKc.isOpen_compl (hjin.2.2 hyj) 0 fun x hx => indicator_of_notMem hx _
  have hk : k = 0 := by linarith
  intro x hx
  refine eq_of_continuousAt_of_mem_closure (g := fun _ => 0)
    (hφ.continuousOn.continuousAt (hO.mem_nhds hx)) continuousAt_const (hD x) ?_
  filter_upwards [self_mem_nhdsWithin] with x' hx'
  rw [heq x' hx', hk, zero_mul]

end FloerAnalysis.BP
