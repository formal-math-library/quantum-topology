/-
The surgery map of homology cylinders from a rule on coloured graphs.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Values
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Clauses
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.SurgeryMap

/-!
# The surgery map of homology cylinders

A rule that sends each connected coloured graph without struts with `k` vertices to a rational
class of degree `k`, respects renaming, AS and IHX, is onto and whose classes have the graphs as
the lowest terms of their transported values gives the map of diagrams that these lowest terms
undo.

## Main definitions

* `CylinderLie.IsGraphRule`: such a rule.

## Main results

* `CylinderLie.exists_surgeryMap_of_graphRule`: the surgery map.
-/

noncomputable section

namespace FiniteTypeFoundations

open SymplecticJacobi StrandChord

/-- A series multiplied by an exponential of struts has the same part without struts. -/
theorem JacobiSeries.yPart_expStruts_mul {C : Type} [Fintype C] (A : Matrix C C ℚ)
    (y : JacobiSeries ℚ C) :
    JacobiSeries.yPart ℚ C (JacobiSeries.expStruts ℚ A * y) = JacobiSeries.yPart ℚ C y := by
  classical
  have h : ∀ d, DiagramSpace.keepY C (GradedCompletion.component _ d
      (JacobiSeries.expStruts ℚ A)) = if d = 0 then 1 else 0 := fun d => by
    rw [JacobiSeries.expStruts, JacobiSeries.component_exp_ofHomogeneous, map_smul]
    rcases d with _ | e
    · rw [if_pos rfl, pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one, map_one, one_smul,
        DiagramSpace.one_def, DiagramSpace.keep_of, if_pos]
      exact fun l => l.elim0
    · rw [if_neg (by omega), pow_succ', DiagramSpace.keepY_mul_eq]
      simp [DiagramSpace.strutsOfMatrix, DiagramSpace.keepY_strut]
  refine GradedCompletion.ext fun n => ?_
  simp only [JacobiSeries.yPart, GradedCompletion.component_mapL, GradedCompletion.component_mul,
    map_sum, DiagramSpace.keepY_mul_eq]
  rw [Finset.sum_eq_single ((0, n) : ℕ × ℕ)]
  · rw [h, if_pos rfl, one_mul]
  · intro p hp hne
    rw [h, if_neg, zero_mul]
    intro h0
    exact hne (Prod.ext h0 (by simpa [h0] using Finset.HasAntidiagonal.mem_antidiagonal.mp hp))
  · simp

namespace CylinderLie

variable {g : ℕ}

/-- **A rule on graphs**: it sends connected coloured graphs without struts with `k` vertices to
rational classes of degree `k`, respects renaming, AS and IHX, its values span the classes of
degree `k`, and a linear map that reads the terms of degree `k` of `Z` on the classes takes the
value of a graph to the transport of the graph. -/
structure IsGraphRule (Z : Cylinder g → Series (RationalHomology g))
    (ω : RationalHomology g →ₗ[ℚ] RationalHomology g →ₗ[ℚ] ℚ)
    (T : CongruenceFiltration (Cylinder g)) (k : ℕ+)
    (β : ∀ (L : Type) [Fintype L], Jacobi.Diagram (Fin k) L → (L → Fin g ⊕ Fin g) →
      RationalAssociatedGraded T) : Prop where
  rename : ∀ (L L' : Type) [Fintype L] [Fintype L'] (e : Equiv.Perm (Fin k)) (u : L ≃ L')
    (G : Jacobi.Diagram (Fin k) L) (col : L' → Fin g ⊕ Fin g),
    G.Connected → DiagramSpace.IsSubstantial Set.univ G (col ∘ u) →
    β L' (G.map (Equiv.sumCongr (Equiv.prodCongr e (Equiv.refl (Fin 3))) u)) col =
      β L G (col ∘ u)
  antisymm : ∀ (L : Type) [Fintype L] [DecidableEq L] (G : Jacobi.Diagram (Fin k) L)
    (col : L → Fin g ⊕ Fin g) (v : Fin k) (i j : Fin 3), i ≠ j → G.Connected →
    DiagramSpace.IsSubstantial Set.univ G col →
    β L (G.conj (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)))) col + β L G col = 0
  ihx : ∀ (L : Type) [Fintype L] [DecidableEq L] (G : Jacobi.Diagram (Fin k) L)
    (col : L → Fin g ⊕ Fin g) (v w : Fin k), v ≠ w →
    G.pair (Sum.inl (v, 0)) = Sum.inl (w, 0) → G.Connected →
    DiagramSpace.IsSubstantial Set.univ G col →
    β L G col = β L (G.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 1)))) col +
      β L (G.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 2)))) col
  spans : ∀ x hx, rationalPieceClass T k x hx ∈ Submodule.span ℚ {y | ∃ (m : ℕ)
    (G : Jacobi.Diagram (Fin k) (Fin m)) (col : Fin m → Fin g ⊕ Fin g),
    G.Connected ∧ DiagramSpace.IsSubstantial Set.univ G col ∧ y = β (Fin m) G col}
  mem : ∀ (L : Type) [Fintype L] (G : Jacobi.Diagram (Fin k) L) (col : L → Fin g ⊕ Fin g),
    G.Connected → DiagramSpace.IsSubstantial Set.univ G col →
    β L G col ∈ Submodule.span ℚ {u | ∃ x hx, u = rationalPieceClass T k x hx}
  value : ∀ (L : Type) [Fintype L] (G : Jacobi.Diagram (Fin k) L) (col : L → Fin g ⊕ Fin g),
    G.Connected → DiagramSpace.IsSubstantial Set.univ G col →
    ∀ (e : RationalAssociatedGraded T →ₗ[ℚ] SymplecticJacobi.Space (RationalHomology g)),
      (∀ x hx, e (rationalPieceClass T k x hx) = (Z x).component k) →
      ∀ (r : ℕ) (hr : DiagramSpace.of ℚ G col ∈ DiagramSpace.degreePart ℚ _ r),
        e (β L G col) = (Series.chiInverseSPhi ω rationalMeridian rationalParallel
          (GradedCompletion.ofHomogeneous _ r ⟨_, hr⟩)).component k

/-- The truncation of a connected series without struts of internal degree `k` is of that
kind. -/
theorem connectedYProj_truncation {k : ℕ} {d : JacobiSeries ℚ (Fin g ⊕ Fin g)}
    (hd : d ∈ connectedStrutless g k) (N : ℕ) :
    DiagramSpace.connectedYProj _ k (JacobiSeries.truncation d N) =
      JacobiSeries.truncation d N := by
  obtain ⟨x, rfl⟩ := hd
  simp only [JacobiSeries.truncation, map_sum, LinearMap.comp_apply,
    Series.component_connectedPart_yPart_iDegreePart, DiagramSpace.connectedYProj_idem]

/-- **The surgery map of homology cylinders from a rule on graphs**: it is onto the classes of
degree `k`, and the lowest terms of the transported values undo it. -/
theorem exists_surgeryMap_of_graphRule {T : CongruenceFiltration (Cylinder g)} (k : ℕ+)
    {β : ∀ (L : Type) [Fintype L], Jacobi.Diagram (Fin k) L → (L → Fin g ⊕ Fin g) →
        RationalAssociatedGraded T}
    {ω : RationalHomology g →ₗ[ℚ] RationalHomology g →ₗ[ℚ] ℚ}
    {Z : Cylinder g → Series (RationalHomology g)} (hβ : IsGraphRule Z ω T k β) :
    ∃ S : connectedStrutless g k →ₗ[ℚ] RationalAssociatedGraded T,
      LinearMap.range S = Submodule.span ℚ {u | ∃ x hx, u = rationalPieceClass T k x hx} ∧
      ∀ (e : RationalAssociatedGraded T →ₗ[ℚ] SymplecticJacobi.Space (RationalHomology g)),
        (∀ x hx, e (rationalPieceClass T k x hx) = (Z x).component k) → ∀ d, e (S d) =
          (Series.chiInverseSPhi ω rationalMeridian rationalParallel d.1).component k := by
  classical
  -- the rule as a linear map on all combinations
  have hst : DiagramSpace.Condition.Stable (C := Fin g ⊕ Fin g)
      (fun _ _ G col => G.Connected ∧ DiagramSpace.IsSubstantial Set.univ G col) :=
    ⟨fun V W L M f u G col => and_congr (DiagramSpace.connected_stable.map V W L M f u G col)
        ((DiagramSpace.isSubstantial_stable Set.univ).map V W L M f u G col),
      fun V L _ _ G col v i j => and_congr
        (DiagramSpace.connected_stable.swap_slots V L G col v i j)
        ((DiagramSpace.isSubstantial_stable Set.univ).swap_slots V L G col v i j),
      fun V L _ _ G col v w j hp hj => and_congr
        (DiagramSpace.connected_stable.ihx V L G col v w j hp hj)
        ((DiagramSpace.isSubstantial_stable Set.univ).ihx V L G col v w j hp hj)⟩
  obtain ⟨F, hFof, hFkeep⟩ := DiagramSpace.exists_lift_of_rule hst β
    (fun L L' _ _ e u G col h => hβ.rename L L' e u G col h.1 h.2)
    (fun L _ _ G col v i j hij h => hβ.antisymm L G col v i j hij h.1 h.2)
    (fun L _ _ G col v w hvw hp h => hβ.ihx L G col v w hvw hp h.1 h.2)
  let N := 2 * (k : ℕ) + 1
  let J : JacobiSeries ℚ (Fin g ⊕ Fin g) →ₗ[ℚ] DiagramSpace ℚ (Fin g ⊕ Fin g) :=
    ∑ n ∈ Finset.range N, GradedCompletion.component _ n
  let Ψ := Space.degreeProj (H := RationalHomology g) k ∘ₗ
    Space.chiInverseSPhi ω rationalMeridian rationalParallel
  have hJ : ∀ s, J s = JacobiSeries.truncation s N := fun s => by
    simp [J, JacobiSeries.truncation, LinearMap.sum_apply]
  have hΨ : ∀ s, Ψ (J s) =
      (Series.chiInverseSPhi ω rationalMeridian rationalParallel s).component k := fun s => by
    rw [Series.component_chiInverseSPhi ω _ _ s k (Nat.lt_succ_self _), hJ]
    rfl
  -- a graph as a series of its degree
  have hgen : ∀ {L : Type} [Fintype L] (G : Jacobi.Diagram (Fin k) L) (col : L → Fin g ⊕ Fin g),
      DiagramSpace.IsSubstantial Set.univ G col → ∃ (r : ℕ)
        (h : DiagramSpace.of ℚ G col ∈ DiagramSpace.degreePart ℚ _ r),
        J (GradedCompletion.ofHomogeneous _ r ⟨_, h⟩) = DiagramSpace.of ℚ G col := by
    intro L _ G col hs
    obtain ⟨r, hr⟩ := DiagramSpace.even_card_vertices G
    rw [Fintype.card_fin] at hr
    have := card_legs_le hs
    rw [Fintype.card_fin] at this
    refine ⟨r, DiagramSpace.of_mem_degreePart G col (by rw [Fintype.card_fin]; omega), ?_⟩
    simp only [J, LinearMap.sum_apply, GradedCompletion.component_ofHomogeneous,
      Finset.sum_ite_eq', Finset.mem_range, N, show r < 2 * (k : ℕ) + 1 by omega, if_true]
  -- what the lowest terms do with the rule
  have hval : ∀ (e : RationalAssociatedGraded T →ₗ[ℚ] SymplecticJacobi.Space (RationalHomology g)),
      (∀ x hx, e (rationalPieceClass T k x hx) = (Z x).component k) →
      ∀ {L : Type} [Fintype L] (G : Jacobi.Diagram (Fin k) L) (col : L → Fin g ⊕ Fin g),
        G.Connected → DiagramSpace.IsSubstantial Set.univ G col →
        e (β L G col) = Ψ (DiagramSpace.of ℚ G col) := by
    intro e he L _ G col hG hs
    obtain ⟨r, hr, hJr⟩ := hgen G col hs
    rw [hβ.value L G col hG hs e he r hr, ← hΨ, hJr]
  -- the lowest terms undo the rule
  have hproj : ∀ x, F (DiagramSpace.connectedYProj _ k x) = F x := fun x => by
    refine LinearMap.congr_fun (f := F ∘ₗ DiagramSpace.connectedYProj _ k) (g := F)
      (DiagramSpace.hom_ext fun n L _ _ G col => ?_) x
    rw [LinearMap.comp_apply, DiagramSpace.connectedYProj_of]
    split_ifs with h'
    · rfl
    · rw [map_zero, ← hFkeep (DiagramSpace.of ℚ G col), DiagramSpace.keep_of, Nat.card_fin]
      by_cases h : n = k
      · rw [if_pos h, DiagramSpace.keep_of, if_neg, map_zero]
        exact fun hc => h' ⟨hc.1, (DiagramSpace.isSubstantial_univ_iff G col).1 hc.2,
          by rw [Fintype.card_fin, h]⟩
      · rw [if_neg h, map_zero, map_zero]
  refine ⟨F ∘ₗ J ∘ₗ (connectedStrutless g k).subtype, le_antisymm ?_ ?_,
    fun e he d => ?_⟩
  · rintro _ ⟨d, rfl⟩
    have : ∀ x, F x ∈ Submodule.span ℚ {u | ∃ x hx, u = rationalPieceClass T k x hx} := fun x => by
      refine (Submodule.Quotient.mk_eq_zero _).mp (LinearMap.congr_fun
        (f := (Submodule.span ℚ _).mkQ ∘ₗ F) (g := 0)
        (DiagramSpace.hom_ext fun n L _ _ G col => ?_) x)
      rw [LinearMap.comp_apply, LinearMap.zero_apply, ← hproj, DiagramSpace.connectedYProj_of]
      split_ifs with h
      · obtain ⟨hG, hY, hn⟩ := h
        rw [Fintype.card_fin] at hn
        subst hn
        have hs := (DiagramSpace.isSubstantial_univ_iff G col).2 hY
        rw [hFof L G col ⟨hG, hs⟩]
        exact (Submodule.Quotient.mk_eq_zero _).mpr (hβ.mem L G col hG hs)
      · simp
    exact this _
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, hx, rfl⟩
    refine (Submodule.span_le.mpr ?_) (hβ.spans x hx)
    rintro _ ⟨m, G, col, hG, hs, rfl⟩
    obtain ⟨r, hr, hrJ⟩ := hgen G col hs
    refine ⟨⟨GradedCompletion.ofHomogeneous _ r ⟨_, hr⟩,
      GradedCompletion.ofHomogeneous _ r ⟨_, hr⟩, GradedCompletion.ext fun n => ?_⟩, ?_⟩
    · rw [LinearMap.comp_apply, LinearMap.comp_apply,
        Series.component_connectedPart_yPart_iDegreePart,
        GradedCompletion.component_ofHomogeneous]
      split_ifs
      · rw [DiagramSpace.connectedYProj_of, if_pos ⟨hG,
          (DiagramSpace.isSubstantial_univ_iff G col).1 hs, Fintype.card_fin _⟩]
      · exact map_zero _
    · rw [LinearMap.comp_apply, LinearMap.comp_apply, Submodule.subtype_apply, hrJ,
        hFof (Fin m) G col ⟨hG, hs⟩]
  · have key : ∀ x, e (F x) = Ψ (DiagramSpace.connectedYProj _ k x) := fun x => by
      refine LinearMap.congr_fun (f := e ∘ₗ F)
        (g := Ψ ∘ₗ DiagramSpace.connectedYProj _ k)
        (DiagramSpace.hom_ext fun n L _ _ G col => ?_) x
      rw [LinearMap.comp_apply, LinearMap.comp_apply, ← hproj,
        DiagramSpace.connectedYProj_of]
      split_ifs with h
      · obtain ⟨hG, hY, hn⟩ := h
        rw [Fintype.card_fin] at hn
        subst hn
        have hs := (DiagramSpace.isSubstantial_univ_iff G col).2 hY
        rw [hFof L G col ⟨hG, hs⟩]
        exact hval e he G col hG hs
      · simp
    rw [LinearMap.comp_apply, LinearMap.comp_apply, key, Submodule.subtype_apply, hJ,
      connectedYProj_truncation d.2, ← hJ, hΨ]

end CylinderLie

end FiniteTypeFoundations

end
