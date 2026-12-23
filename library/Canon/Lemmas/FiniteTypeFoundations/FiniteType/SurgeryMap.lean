/-
The map of diagrams onto a graded quotient of the Y-filtration, from brackets of graphs.
-/
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.YFiltration

/-!
# The surgery map

A rule sending each coloured graph without struts with `k` trivalent vertices to an element of
step `k` of the Y-filtration, such that modulo step `k + 1` it respects renaming, AS and IHX and
is onto, and such that its value starts with the graph, gives the map of diagrams onto the graded
quotient which the values undo.

## Main results

* `FiniteTypeFoundations.DiagramSpace.exists_lift_of_rule`: the linear map of a rule on graphs.
* `FiniteTypeFoundations.card_legs_le`: a graph without struts has at most three legs a vertex.
* `FiniteTypeFoundations.exists_surgeryMap_of_brackets`: the surgery map.
-/

noncomputable section

namespace FiniteTypeFoundations

open Jacobi

variable {g f k : ℕ}

/-- A graph without struts has at most three legs for each vertex. -/
theorem card_legs_le {C V L : Type} [Fintype V] [Fintype L] {G : Diagram V L} {col : L → C}
    (h : DiagramSpace.IsSubstantial Set.univ G col) : Fintype.card L ≤ 3 * Fintype.card V := by
  have key : ∀ l : L, ∃ x : V × Fin 3, G.pair (Sum.inr l) = Sum.inl x := fun l => by
    rcases hl : G.pair (Sum.inr l) with x | l'
    · exact ⟨x, rfl⟩
    · exact absurd ⟨trivial, trivial⟩ (h l l' hl)
  choose x hx using key
  have hinj : Function.Injective x := fun l l' e =>
    Sum.inr_injective (G.pair_injective ((hx l).trans ((congrArg Sum.inl e).trans (hx l').symm)))
  have := Fintype.card_le_of_injective x hinj
  rwa [Fintype.card_prod, Fintype.card_fin, mul_comm] at this

/-- The part without struts of internal degree `k` of a combination. -/
abbrev strutlessPart (g f k : ℕ) :
    DiagramSpace ℚ (Fin g ⊕ Fin f) →ₗ[ℚ] DiagramSpace ℚ (Fin g ⊕ Fin f) :=
  DiagramSpace.keep ℚ (DiagramSpace.isSubstantial_stable Set.univ) ∘ₗ
    DiagramSpace.keep ℚ (DiagramSpace.vertexCount_stable k)

/-- The terms of a series without struts of internal degree `k`. -/
theorem exists_component_strutless {d : JacobiSeries ℚ (Fin g ⊕ Fin f)}
    (hd : d ∈ strutless g f k) (n : ℕ) :
    ∃ y ∈ DiagramSpace.degreePart ℚ (Fin g ⊕ Fin f) n,
      GradedCompletion.component _ n d = strutlessPart g f k y := by
  obtain ⟨a, rfl⟩ := hd
  refine ⟨GradedCompletion.component _ n a, GradedCompletion.component_mem n a, ?_⟩
  simp only [JacobiSeries.yPart, JacobiSeries.iDegreePart, LinearMap.comp_apply,
    GradedCompletion.component_mapL]

/-- Without struts, internal degree `k` stops at degree `2 k`. -/
theorem strutlessPart_eq_zero {n : ℕ} (hn : 2 * k < n) {y : DiagramSpace ℚ (Fin g ⊕ Fin f)}
    (hy : y ∈ DiagramSpace.degreePart ℚ _ n) : strutlessPart g f k y = 0 := by
  refine DiagramSpace.degreePart_induction (P := fun y => strutlessPart g f k y = 0) hy
    (map_zero _) (fun p L _ _ G col hp => ?_)
    (fun a b ha hb => by rw [map_add, ha, hb, add_zero])
    (fun r a ha => by rw [map_smul, ha, smul_zero])
  rw [LinearMap.comp_apply, DiagramSpace.keep_of]
  split_ifs with hk
  · rw [DiagramSpace.keep_of]
    split_ifs with hs
    · have h := card_legs_le hs
      rw [Fintype.card_fin] at h
      rw [Nat.card_fin] at hk
      omega
    · rfl
  · exact map_zero _

/-- **The linear map of a rule on graphs**: a rule on the coloured graphs with `k` vertices of a
stable kind that respects renaming, AS and IHX extends to a linear map on all combinations, which
sees only their part of that kind with `k` vertices. -/
theorem DiagramSpace.exists_lift_of_rule {C : Type} {V : Type*} [AddCommGroup V] [Module ℚ V]
    {P : DiagramSpace.Condition C} (hP : P.Stable)
    (β : ∀ (L : Type) [Fintype L], Diagram (Fin k) L → (L → C) → V)
    (hren : ∀ (L L' : Type) [Fintype L] [Fintype L'] (e : Equiv.Perm (Fin k)) (u : L ≃ L')
      (G : Diagram (Fin k) L) (col : L' → C), P _ _ G (col ∘ u) →
      β L' (G.map (Equiv.sumCongr (Equiv.prodCongr e (Equiv.refl (Fin 3))) u)) col =
        β L G (col ∘ u))
    (has : ∀ (L : Type) [Fintype L] [DecidableEq L] (G : Diagram (Fin k) L) (col : L → C)
      (v : Fin k) (i j : Fin 3), i ≠ j → P _ _ G col →
      β L (G.conj (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)))) col + β L G col = 0)
    (hihx : ∀ (L : Type) [Fintype L] [DecidableEq L] (G : Diagram (Fin k) L) (col : L → C)
      (v w : Fin k), v ≠ w → G.pair (Sum.inl (v, 0)) = Sum.inl (w, 0) → P _ _ G col →
      β L G col = β L (G.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 1)))) col +
        β L (G.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 2)))) col) :
    ∃ F : DiagramSpace ℚ C →ₗ[ℚ] V,
      (∀ (L : Type) [Fintype L] (G : Diagram (Fin k) L) (col : L → C), P _ _ G col →
        F (DiagramSpace.of ℚ G col) = β L G col) ∧
      ∀ x, F (DiagramSpace.keep ℚ hP
        (DiagramSpace.keep ℚ (DiagramSpace.vertexCount_stable k) x)) = F x := by
  classical
  let F : DiagramSpace ℚ C →ₗ[ℚ] V :=
    DiagramSpace.lift
      (fun L _ _ col => Space.lift
        (fun n G => if h : n = k then (if P _ _ G col then β L (h ▸ G) col else 0) else 0)
        (fun n G e => by
          by_cases h : n = k
          · subst h
            simp only [dite_true, show P _ _ (G.relabel e) col ↔ P _ _ G col from
              hP.map _ _ _ _ e (Equiv.refl L) G col]
            split_ifs with hs
            · exact hren L L e (Equiv.refl L) G col hs
            · rfl
          · simp only [dif_neg h])
        (fun n G v i j hij => by
          by_cases h : n = k
          · subst h
            simp only [dite_true, hP.swap_slots _ _ G col v i j]
            split_ifs with hs
            · exact eq_neg_iff_add_eq_zero.mpr (has L G col v i j hij hs)
            · exact neg_zero.symm
          · simp only [dif_neg h, neg_zero])
        (fun n G v w hvw hp => by
          by_cases h : n = k
          · subst h
            simp only [dite_true, hP.ihx _ _ G col v w 1 hp (by decide),
              hP.ihx _ _ G col v w 2 hp (by decide)]
            split_ifs with hs
            · exact hihx L G col v w hvw hp hs
            · exact (add_zero 0).symm
          · simp only [dif_neg h, add_zero]))
      (fun L L' _ _ _ _ e col x => by
        induction x using Space.induction_on with
        | h0 => simp
        | hadd x y hx hy => simp only [map_add, hx, hy]
        | hsmul r x hx => simp only [map_smul, hx]
        | hof n G =>
          rw [Space.relabelLegs_of, Space.lift_of, Space.lift_of]
          by_cases h : n = k
          · subst h
            simp only [dite_true, show P _ _ (G.relabelLegs e) col ↔ P _ _ G (col ∘ e) from
              hP.map _ _ _ _ (Equiv.refl (Fin n)) e G col]
            split_ifs with hs
            · exact hren L L' (Equiv.refl _) e G col hs
            · rfl
          · simp only [dif_neg h])
  have hof : ∀ (n : ℕ) (L : Type) [Fintype L] (G : Diagram (Fin n) L) (col : L → C),
      F (DiagramSpace.of ℚ G col) =
        if h : n = k then (if P _ _ G col then β L (h ▸ G) col else 0) else 0 :=
    fun n L _ G col => by
      refine (DiagramSpace.lift_of _ _ G col).trans ?_
      rw [Diagram.cls_fin, Space.lift_of]
  refine ⟨F, fun L _ G col hs => ?_, fun x => ?_⟩
  · rw [hof, dif_pos rfl, if_pos hs]
  · refine LinearMap.congr_fun (f := F ∘ₗ DiagramSpace.keep ℚ hP ∘ₗ
      DiagramSpace.keep ℚ (DiagramSpace.vertexCount_stable k)) (g := F)
      (DiagramSpace.hom_ext fun n L _ _ G col => ?_) x
    rw [LinearMap.comp_apply, LinearMap.comp_apply, DiagramSpace.keep_of, Nat.card_fin]
    by_cases h : n = k
    · rw [if_pos h, DiagramSpace.keep_of]
      split_ifs with hs
      · rfl
      · rw [map_zero, hof, dif_pos h, if_neg hs]
    · rw [if_neg h, map_zero, map_zero, hof, dif_neg h]

variable {M₀ : LagrangianClass g f}

/-- **The surgery map from brackets of graphs**: a rule on coloured graphs without struts with
`k` vertices that respects renaming, AS and IHX and is onto modulo step `k + 1`, and whose value
starts with the graph, gives a section of the values on the graded quotient. -/
theorem exists_surgeryMap_of_brackets (z : yGraphClass M₀ → topSubstantial ℚ g f)
    (A : Matrix (Fin g ⊕ Fin f) (Fin g ⊕ Fin f) ℚ)
    (h1 : ∀ x ∈ yFiltration M₀ (k + 1), zMap z x ∈ JacobiSeries.iFilter ℚ _ (k + 1))
    (β : ∀ (L : Type) [Fintype L], Diagram (Fin k) L → (L → Fin g ⊕ Fin f) →
      (yGraphClass M₀ →₀ ℚ))
    (hren : ∀ (L L' : Type) [Fintype L] [Fintype L'] (e : Equiv.Perm (Fin k)) (u : L ≃ L')
      (G : Diagram (Fin k) L) (col : L' → Fin g ⊕ Fin f),
      DiagramSpace.IsSubstantial Set.univ G (col ∘ u) →
      β L' (G.map (Equiv.sumCongr (Equiv.prodCongr e (Equiv.refl (Fin 3))) u)) col -
        β L G (col ∘ u) ∈ yFiltration M₀ (k + 1))
    (has : ∀ (L : Type) [Fintype L] [DecidableEq L] (G : Diagram (Fin k) L)
      (col : L → Fin g ⊕ Fin f) (v : Fin k) (i j : Fin 3), i ≠ j →
      DiagramSpace.IsSubstantial Set.univ G col →
      β L (G.conj (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)))) col + β L G col ∈
        yFiltration M₀ (k + 1))
    (hihx : ∀ (L : Type) [Fintype L] [DecidableEq L] (G : Diagram (Fin k) L)
      (col : L → Fin g ⊕ Fin f) (v w : Fin k), v ≠ w →
      G.pair (Sum.inl (v, 0)) = Sum.inl (w, 0) → DiagramSpace.IsSubstantial Set.univ G col →
      β L G col - (β L (G.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 1)))) col +
        β L (G.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 2)))) col) ∈
        yFiltration M₀ (k + 1))
    (hspan : yFiltration M₀ k ≤ Submodule.span ℚ {x | ∃ (m : ℕ) (G : Diagram (Fin k) (Fin m))
        (col : Fin m → Fin g ⊕ Fin f),
        DiagramSpace.IsSubstantial Set.univ G col ∧ x = β (Fin m) G col} ⊔
      yFiltration M₀ (k + 1))
    (hmem : ∀ (L : Type) [Fintype L] (G : Diagram (Fin k) L) (col : L → Fin g ⊕ Fin f),
      DiagramSpace.IsSubstantial Set.univ G col → β L G col ∈ yFiltration M₀ k)
    (hval : ∀ (L : Type) [Fintype L] (G : Diagram (Fin k) L) (col : L → Fin g ⊕ Fin f) (n : ℕ)
      (h : DiagramSpace.of ℚ G col ∈ DiagramSpace.degreePart ℚ _ n),
      DiagramSpace.IsSubstantial Set.univ G col →
      zMap z (β L G col) - JacobiSeries.expStruts ℚ A *
        GradedCompletion.ofHomogeneous (DiagramSpace.degreePart ℚ _) n
          ⟨DiagramSpace.of ℚ G col, h⟩ ∈ JacobiSeries.iFilter ℚ _ (k + 1)) :
    ∃ (A : Matrix (Fin g ⊕ Fin f) (Fin g ⊕ Fin f) ℚ)
      (S : strutless g f k →ₗ[ℚ] (yGraphClass M₀ →₀ ℚ)),
      LinearMap.range S ≤ yFiltration M₀ k ∧
      yFiltration M₀ k ≤ LinearMap.range S ⊔ yFiltration M₀ (k + 1) ∧
      ∀ d, zMap z (S d) - JacobiSeries.expStruts ℚ A * d.1 ∈
        JacobiSeries.iFilter ℚ _ (k + 1) := by
  classical
  let q := (yFiltration M₀ (k + 1)).mkQ
  obtain ⟨F, hF, hF'⟩ := DiagramSpace.exists_lift_of_rule
    (DiagramSpace.isSubstantial_stable (C := Fin g ⊕ Fin f) Set.univ)
    (fun L _ G col => q (β L G col))
    (fun L L' _ _ e u G col hs => (Submodule.Quotient.eq _).mpr (hren L L' e u G col hs))
    (fun L _ _ G col v i j hij hs => by
      rw [← map_add]
      exact (Submodule.Quotient.mk_eq_zero _).mpr (has L G col v i j hij hs))
    (fun L _ _ G col v w hvw hp hs => by
      rw [← map_add]
      exact (Submodule.Quotient.eq _).mpr (hihx L G col v w hvw hp hs))
  obtain ⟨s, hs⟩ := q.exists_rightInverse_of_surjective (Submodule.range_mkQ _)
  let J : strutless g f k →ₗ[ℚ] DiagramSpace ℚ (Fin g ⊕ Fin f) :=
    (∑ n ∈ Finset.range (2 * k + 1), GradedCompletion.component _ n) ∘ₗ
      (strutless g f k).subtype
  have hFk : ∀ x, F x ∈ (yFiltration M₀ k).map q := by
    intro x
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply]
    refine LinearMap.congr_fun (f := ((yFiltration M₀ k).map q).mkQ ∘ₗ F) (g := 0)
      (DiagramSpace.hom_ext fun n L _ _ G col => ?_) x
    rw [LinearMap.comp_apply, LinearMap.zero_apply, ← hF', DiagramSpace.keep_of, Nat.card_fin]
    by_cases h : n = k
    · subst h
      rw [if_pos rfl, DiagramSpace.keep_of]
      split_ifs with hG
      · rw [hF L G col hG, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact Submodule.mem_map_of_mem (hmem L G col hG)
      · simp
    · simp [if_neg h]
  refine ⟨A, s ∘ₗ F ∘ₗ J, ?_, ?_, fun d => ?_⟩
  · rintro _ ⟨d, rfl⟩
    obtain ⟨y, hy, he⟩ := hFk (J d)
    have e : q (s (F (J d))) = q y := (LinearMap.congr_fun hs _).trans he.symm
    have h := add_mem ((yFiltration_antitone M₀ k.le_succ) ((Submodule.Quotient.eq _).mp e)) hy
    simpa using h
  · refine hspan.trans (sup_le ?_ le_sup_right)
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨m, G, col, hG, rfl⟩
    obtain ⟨r, hr⟩ := DiagramSpace.even_card_vertices G
    rw [Fintype.card_fin, Fintype.card_fin] at hr
    have hmem : DiagramSpace.of ℚ G col ∈ DiagramSpace.degreePart ℚ _ r :=
      DiagramSpace.of_mem_degreePart G col (by simp; omega)
    have hd : GradedCompletion.ofHomogeneous (DiagramSpace.degreePart ℚ _) r ⟨_, hmem⟩ ∈
        strutless g f k := ⟨GradedCompletion.ofHomogeneous _ r ⟨_, hmem⟩,
      GradedCompletion.ext fun n => by
        simp only [JacobiSeries.yPart, JacobiSeries.iDegreePart, LinearMap.comp_apply,
          GradedCompletion.component_mapL, GradedCompletion.component_ofHomogeneous]
        split_ifs
        · rw [DiagramSpace.keep_of, if_pos (Nat.card_fin k), DiagramSpace.keep_of, if_pos hG]
        · simp⟩
    have hr2 : r ∈ Finset.range (2 * k + 1) := by
      have := card_legs_le hG
      simp only [Fintype.card_fin] at this
      rw [Finset.mem_range]
      omega
    have hJ : J ⟨_, hd⟩ = DiagramSpace.of ℚ G col := by
      simp only [J, LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.sum_apply,
        GradedCompletion.component_ofHomogeneous, Finset.sum_ite_eq', hr2, if_true]
    refine Submodule.mem_sup.mpr ⟨(s ∘ₗ F ∘ₗ J) ⟨_, hd⟩, LinearMap.mem_range_self _ _,
      β _ G col - (s ∘ₗ F ∘ₗ J) ⟨_, hd⟩, ?_, add_sub_cancel _ _⟩
    rw [← Submodule.Quotient.mk_eq_zero]
    show q (_ - _) = 0
    rw [map_sub, LinearMap.comp_apply, ← LinearMap.comp_apply q s, hs, LinearMap.id_apply,
      LinearMap.comp_apply, hJ, hF _ _ _ hG, sub_self]
  · let p := (JacobiSeries.iFilter ℚ (Fin g ⊕ Fin f) (k + 1)).mkQ
    let Z := Submodule.mapQ (yFiltration M₀ (k + 1))
      (JacobiSeries.iFilter ℚ (Fin g ⊕ Fin f) (k + 1)) (zMap z)
      (fun x hx => Submodule.mem_comap.mpr (h1 x hx))
    have hπ : ∀ n, ∀ y ∈ DiagramSpace.degreePart ℚ (Fin g ⊕ Fin f) n,
        strutlessPart g f k y ∈ DiagramSpace.degreePart ℚ _ n := fun n y hy =>
      DiagramSpace.keep_mem_degreePart (DiagramSpace.isSubstantial_stable Set.univ) n _
        (DiagramSpace.keep_mem_degreePart (DiagramSpace.vertexCount_stable k) n _ hy)
    let T n : DiagramSpace.degreePart ℚ (Fin g ⊕ Fin f) n →ₗ[ℚ]
        JacobiSeries ℚ (Fin g ⊕ Fin f) :=
      GradedCompletion.ofHomogeneous _ n ∘ₗ (strutlessPart g f k).restrict (hπ n)
    have key : ∀ n, ∀ y : DiagramSpace.degreePart ℚ (Fin g ⊕ Fin f) n,
        Z (F (strutlessPart g f k y.1)) = p (JacobiSeries.expStruts ℚ A * T n y) := by
      intro n y
      let T' := p ∘ₗ LinearMap.mulLeft ℚ (JacobiSeries.expStruts ℚ A) ∘ₗ T n
      suffices ∃ h, Z (F (strutlessPart g f k y.1)) = T' ⟨y.1, h⟩ by
        obtain ⟨_, h⟩ := this
        exact h
      refine DiagramSpace.degreePart_induction (P := fun a =>
        ∃ h, Z (F (strutlessPart g f k a)) = T' ⟨a, h⟩) y.2
        ⟨Submodule.zero_mem _, by rw [map_zero, map_zero, map_zero]; exact (map_zero T').symm⟩ ?_
        (fun a b ⟨ha, ea⟩ ⟨hb, eb⟩ => ⟨add_mem ha hb, by
          rw [map_add, map_add, map_add, ea, eb, ← map_add]; rfl⟩)
        (fun r a ⟨ha, ea⟩ => ⟨Submodule.smul_mem _ r ha, by
          rw [map_smul, map_smul, map_smul, ea, ← map_smul]; rfl⟩)
      intro m L _ _ G col hm
      refine ⟨DiagramSpace.of_mem_degreePart G col (by simpa using hm), ?_⟩
      by_cases hk : Nat.card (Fin m) = k ∧ DiagramSpace.IsSubstantial Set.univ G col
      · obtain rfl : m = k := (Nat.card_fin m).symm.trans hk.1
        have e : strutlessPart g f m (DiagramSpace.of ℚ G col) = DiagramSpace.of ℚ G col := by
          rw [LinearMap.comp_apply, DiagramSpace.keep_of, if_pos hk.1, DiagramSpace.keep_of,
            if_pos hk.2]
        have eT : T n ⟨DiagramSpace.of ℚ G col, DiagramSpace.of_mem_degreePart G col
            (by simpa using hm)⟩ = GradedCompletion.ofHomogeneous _ n
              ⟨DiagramSpace.of ℚ G col, DiagramSpace.of_mem_degreePart G col
                (by simpa using hm)⟩ :=
          congrArg (GradedCompletion.ofHomogeneous _ n) (Subtype.ext e)
        rw [e, hF _ _ _ hk.2]
        show _ = p (_ * T n _)
        rw [eT]
        exact (Submodule.Quotient.eq _).mpr (hval L G col n _ hk.2)
      · have e : strutlessPart g f k (DiagramSpace.of ℚ G col) = 0 := by
          rw [LinearMap.comp_apply, DiagramSpace.keep_of]
          split_ifs with h'
          · rw [DiagramSpace.keep_of, if_neg fun h => hk ⟨h', h⟩]
          · exact map_zero _
        have eT : T n ⟨DiagramSpace.of ℚ G col, DiagramSpace.of_mem_degreePart G col
            (by simpa using hm)⟩ = 0 :=
          (congrArg (GradedCompletion.ofHomogeneous _ n) (Subtype.ext e)).trans (map_zero _)
        show _ = p (_ * T n _)
        rw [e, eT]
        simp
    choose y hy hc using exists_component_strutless d.2
    have hd : d.1 = ∑ n ∈ Finset.range (2 * k + 1), T n ⟨y n, hy n⟩ := by
      refine GradedCompletion.ext fun e => ?_
      have he : ∀ n, GradedCompletion.component (DiagramSpace.degreePart ℚ _) e (T n ⟨y n, hy n⟩) =
          if e = n then strutlessPart g f k (y n) else 0 := fun n =>
        GradedCompletion.component_ofHomogeneous n e _
      rw [map_sum]
      simp only [he, Finset.sum_ite_eq, Finset.mem_range]
      split_ifs with h
      · exact hc e
      · rw [hc e, strutlessPart_eq_zero (by omega) (hy e)]
    have hJ : J d = ∑ n ∈ Finset.range (2 * k + 1), strutlessPart g f k (y n) := by
      simp only [J, LinearMap.comp_apply, LinearMap.sum_apply, Submodule.subtype_apply, hc]
    refine (Submodule.Quotient.eq _).mp ?_
    show Z (q (s (F (J d)))) = p (_ * d.1)
    rw [← LinearMap.comp_apply q s, hs, LinearMap.id_apply, hJ, map_sum, map_sum, hd,
      Finset.mul_sum, map_sum]
    exact Finset.sum_congr rfl fun n _ => key n ⟨y n, hy n⟩

end FiniteTypeFoundations

end
