/-
Perturbations that are chosen by a locally constant function of the bare map.
-/
import Canon.Lemmas.BareCurves.LimitClass
import Canon.Lemmas.BareCurves.Value.SplitFamily

/-!
# Choice of perturbations

Finitely many perturbations are joined to one, which agrees with one of them near each bare map.
For example the choice may depend on the class of the map.

## Main definition

* `BareCurves.selectFamily Λ c hc`: the perturbation that agrees with `Λ (c u)` near the bare map
  `u`.

## Main result

* `BareCurves.hasWeight_selectFamily`: the weights of its solutions.
-/

open AlgebraicTopology Filter Function Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

section Coordinate

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {β : ι → Type*} [∀ j, Fintype (β j)] (i : ι)

/-- The mean value over a product of a function of one coordinate. -/
theorem sum_apply_div_card [∀ j, Nonempty (β j)] (f : β i → ℚ) :
    (∑ x : ∀ j, β j, f (x i)) / Fintype.card (∀ j, β j) = (∑ a, f a) / Fintype.card (β i) := by
  have h1 : ∑ x : ∀ j, β j, f (x i) = Fintype.card (∀ j : {j // j ≠ i}, β j) * ∑ a, f a := by
    rw [← (Equiv.piSplitAt i β).symm.sum_comp, Fintype.sum_prod_type_right]
    simp
  have h2 : (Fintype.card (∀ j : {j // j ≠ i}, β j) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [h1, Fintype.card_congr (Equiv.piSplitAt i β), Fintype.card_prod, Nat.cast_mul, mul_comm,
    mul_div_mul_right _ _ h2]

/-- Permutations of one coordinate. -/
theorem exists_perm_equivFin_symm (π : Equiv.Perm (β i)) :
    ∃ π' : Equiv.Perm (Fin (Fintype.card (∀ j, β j))), ∀ k,
      (Fintype.equivFin (∀ j, β j)).symm (π' k) i =
        π ((Fintype.equivFin (∀ j, β j)).symm k i) := by
  let e := Fintype.equivFin (∀ j, β j)
  let π' : Equiv.Perm (∀ j, β j) := Equiv.piCongrRight (update (fun j => Equiv.refl (β j)) i π)
  exact ⟨e.symm.trans (π'.trans e), fun k => by simp [π', e]⟩

end Coordinate

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {σ : SymplecticForm 𝓘(ℝ, E) X} {J : EndoField E X}
  {ι : Type*} [Fintype ι]

section Select

variable {L : Set X}

open Classical in
/-- The perturbations `Λ j`, chosen by a locally constant function `c` of the bare map. -/
def selectFamily (Λ : ι → StaticFamily σ J L) (c : BareMap L → ι)
    (hc : ∀ u P, ∀ᶠ q in nearly σ J u P, c q.1 = c u) : StaticFamily σ J L where
  number := Fintype.card (∀ j, Fin (Λ j).number)
  number_pos := Fintype.card_pos_iff.2 ⟨fun j => ⟨0, (Λ j).number_pos⟩⟩
  branch _ u k := (Λ (c u)).branch () u ((Fintype.equivFin _).symm k (c u))
  comp_self _ u _ := (Λ (c u)).comp_self () u _
  contMDiff _ u _ := (Λ (c u)).contMDiff () u _
  exists_support := by
    choose K hK hKL h using fun j => (Λ j).exists_support
    exact ⟨⋃ j, K j, isClosed_iUnion_of_finite hK, disjoint_iUnion_left.2 hKL,
      fun _ u _ p x hx => h (c u) () u _ p x fun h => hx (mem_iUnion_of_mem _ h)⟩
  continuity _ u P O hO hPO K hK ε hε := by
    have h1 := (Λ (c u)).continuity () u P O hO hPO K hK ε hε
    rw [nhds_discrete, pure_prod, eventually_map] at h1 ⊢
    filter_upwards [h1, hc u P] with q ⟨π, hπ⟩ hq
    obtain ⟨π', h2⟩ := exists_perm_equivFin_symm (β := fun j => Fin (Λ j).number) (c u) π
    refine ⟨π', fun k p hp x hx => ?_⟩
    suffices ∀ j, j = c u → IsWithin σ J ε x ((Λ j).branch () q.1
        ((Fintype.equivFin _).symm (π' k) j) (q.2 p) x)
          ((Λ (c u)).branch () u ((Fintype.equivFin _).symm k (c u)) p x) from this _ hq
    rintro _ rfl
    rw [h2]
    exact hπ _ p hp x hx

variable {Λ : ι → StaticFamily σ J L} {c : BareMap L → ι}
  {hc : ∀ u P, ∀ᶠ q in nearly σ J u P, c q.1 = c u} {u : BareMap L}

theorem isSmall_selectFamily {ε : ℝ} (hΛ : ∀ j, (Λ j).IsSmall ε) :
    (selectFamily Λ c hc).IsSmall ε := fun _ u _ => hΛ (c u) () u _

/-- The solutions are those of the chosen perturbation. -/
theorem exists_isHolomorphic_selectFamily_iff :
    (∃ k, u.IsHolomorphic ((selectFamily Λ c hc).branch () u k)) ↔
      ∃ k, u.IsHolomorphic ((Λ (c u)).branch () u k) := by
  classical
  refine ⟨fun ⟨k, hk⟩ => ⟨_, hk⟩, fun ⟨k, hk⟩ => ?_⟩
  let x : ∀ j, Fin (Λ j).number := update (fun j => ⟨0, (Λ j).number_pos⟩) (c u) k
  refine ⟨Fintype.equivFin _ x, ?_⟩
  show u.IsHolomorphic ((Λ (c u)).branch () u
    ((Fintype.equivFin _).symm (Fintype.equivFin _ x) (c u)))
  rwa [Equiv.symm_apply_apply, show x (c u) = k from update_self ..]

end Select

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {i : M → X} {o : Orientation (𝓡 3) M}
  {closes : C(Circle, OrientedFrameBundle o) → Prop} {Λ : ι → StaticFamily σ J (range i)}
  {c : BareMap (range i) → ι} {hc : ∀ u P, ∀ᶠ q in nearly σ J u P, c q.1 = c u}
  {u : BareMap (range i)}

/-- **The weights** are those for the chosen perturbation. -/
theorem hasWeight_selectFamily {w : ℚ} (hw : HasWeight closes (Λ (c u)) () u w) :
    HasWeight closes (selectFamily Λ c hc) () u w := by
  classical
  obtain ⟨B, ε, hB, h3, h4, rfl⟩ := hw
  obtain ⟨h1, O, hu, hO, h2⟩ := isFrozenNear_iff.1 hB
  refine ⟨fun k => B ((Fintype.equivFin _).symm k (c u)), fun k =>
    ε ((Fintype.equivFin _).symm k (c u)), isFrozenNear_iff.2 ⟨fun k hk => h1 _ hk,
      {v ∈ O | c v = c u}, ⟨hu, rfl⟩, fun v hv P => ?_, fun v hv => ?_⟩,
      exists_isHolomorphic_selectFamily_iff.2 h3, fun k hk => h4 _ hk, ?_⟩
  · filter_upwards [hO v hv.1 P, hc v P] with q hq hq' using ⟨hq, hq'.trans hv.2⟩
  · obtain ⟨π, hπ⟩ := h2 v hv.1
    obtain ⟨π', h6⟩ := exists_perm_equivFin_symm (β := fun j => Fin (Λ j).number) (c u) π
    refine ⟨π', fun k hk p x hx => ?_⟩
    suffices ∀ j, j = c u → (Λ j).branch () v ((Fintype.equivFin _).symm (π' k) j) p x =
        B ((Fintype.equivFin _).symm k (c u)) () x from this _ hv.2
    rintro _ rfl
    exact (congrArg (fun a => (Λ (c u)).branch () v a p x) (h6 k)).trans (hπ _ hk p x hx)
  · have hne (j : ι) : Nonempty (Fin (Λ j).number) := ⟨⟨0, (Λ j).number_pos⟩⟩
    let f (k : Fin (Λ (c u)).number) : ℚ :=
      if u.IsHolomorphic ((Λ (c u)).branch () u k) then ((ε k : ℤ) : ℚ) else 0
    have h5 := sum_apply_div_card (β := fun j => Fin (Λ j).number) (c u) f
    have h6 {m : ℕ} (p : Fin m → Prop) (g : Fin m → ℤ) :
        ((∑ᶠ (k) (_ : p k), g k : ℤ) : ℚ) = ∑ k, if p k then (g k : ℚ) else 0 := by
      simp only [finsum_eq_if, finsum_eq_sum_of_fintype]
      simp
    rw [Fintype.card_fin] at h5
    rw [h6, h6]
    exact h5.symm.trans (congrArg (· / _)
      ((Fintype.equivFin (∀ j, Fin (Λ j).number)).symm.sum_comp fun x => f (x (c u))).symm)

end BareCurves
