/-
The parallels of the two-wheel in a formal Gaussian integral in two variables.
-/
import Canon.Lemmas.Checks.Aarhus.Proofs.TwoVertexPart
import Canon.Lemmas.Jacobi.Parallel.StrandTheta
import Canon.Lemmas.Jacobi.Wheeling.Pairing
import Canon.Lemmas.Jacobi.Wheeling.TwoStruts

/-!
# The parallels of the two-wheel paired with struts

The wheel with two legs, its legs coloured in all ways by two colours, pairs with the exponential of
the struts with matrix `A` to minus the sum of the entries of `A` times the theta graph.

## Main results

* `Jacobi.strutPairing_wheel_two`: the pairing of a coloured wheel with two legs.
* `Jacobi.strutPairing_doubledColours_wheels`: the same for the term of degree two of the wheels
  element.
-/

noncomputable section

namespace Jacobi

open TangleSpace TangleDiagram GradedCompletion ConjectureProofs.RWKKT.Gluing

variable {k : Type*} [Field k] {m : ℕ}

/-- The two legs of the wheel with two spokes, joined, give the theta graph. -/
theorem joinEnds_wheel_two {D : TangleDiagram (Colour m)} (v : D.V ≃ Fin 2) (l : D.L ≃ Fin 2)
    (h : (D.graph.relabel v).relabelLegs l = wheelGraph 2) (e : Fin 1 × Bool ≃ D.L) :
    joinEnds 1 (Space.relabelLegs k e.symm (D.graph.cls k)) = Diagram.theta.cls k := by
  have h0 : ∀ e : Fin 1 × Bool ≃ Fin 2,
    ((wheelGraph 2).relabelLegs e.symm).glueLoops flipEnds = 0 := by decide
  have h1 : ∀ e : Fin 1 × Bool ≃ Fin 2,
    ((((wheelGraph 2).relabelLegs e.symm).glue flipEnds
      (Diagram.glueValid_of_involutive _ flipEnds_flipEnds)).relabelLegs
        (Equiv.equivOfIsEmpty _ Empty)) = Diagram.theta := by
    intro e
    apply Diagram.ext
    revert e
    decide
  have h2 : Space.relabelLegs k e.symm (D.graph.cls k) =
      Space.relabelLegs k (e.trans l).symm ((wheelGraph 2).cls k) := by
    rw [Space.relabelLegs_cls, Space.relabelLegs_cls, ← h, ← Diagram.cls_relabel _ v]
    unfold Diagram.relabelLegs Diagram.relabel
    rw [Diagram.map_map, Diagram.map_map, Diagram.map_map]
    congr 2
    ext x
    rcases x with ⟨w, i⟩ | y <;> simp [Diagram.legEquiv, Diagram.vertexEquiv]
  rw [h2, joinEnds, LinearMap.comp_apply, Space.relabelLegs_cls, Space.contract_cls, h0, pow_zero,
    one_smul, Space.relabelLegs_cls, h1]

variable [CharZero k]

/-- **The pairing of a coloured wheel with two legs** with the exponential of the struts. -/
theorem strutPairing_wheel_two (A : Matrix (Colour m) (Colour m) k) (hA : A.IsSymm)
    (f : Fin 2 → Fin m) :
    strutPairing A (of k (colourKinds m) ((wheelDiagram 2).liftLegs f)) =
      -A (f 0) (f 1) • Diagram.theta.cls k := by
  obtain ⟨v, l, hsite, hgraph⟩ : ∃ (v : ((wheelDiagram 2).liftLegs f).V ≃ Fin 2)
      (l : ((wheelDiagram 2).liftLegs f).L ≃ Fin 2),
      (∀ x, ((wheelDiagram 2).liftLegs f).site x = f (l x)) ∧
        (((wheelDiagram 2).liftLegs f).graph.relabel v).relabelLegs l = wheelGraph 2 := by
    refine ⟨Equiv.refl (Fin 2), Equiv.refl (Fin 2), fun x => TangleDiagram.site_eq_of_mem _
      (List.mem_filter.2 ⟨List.mem_finRange x, by simp; rfl⟩), Diagram.ext fun x => ?_⟩
    rcases x with ⟨v, i⟩ | y
    · fin_cases v <;> fin_cases i <;> rfl
    · fin_cases y <;> rfl
  generalize (wheelDiagram 2).liftLegs f = D at v l hsite hgraph ⊢
  have hprod : ∀ e : Fin 1 × Bool ≃ Fin 2,
      (∏ j, A (f (e (j, false))) (f (e (j, true)))) = A (f 0) (f 1) := by
    intro e
    have he : ∀ e : Fin 1 × Bool ≃ Fin 2, e (0, false) = 0 ∧ e (0, true) = 1 ∨
        e (0, false) = 1 ∧ e (0, true) = 0 := by decide
    rw [Fintype.prod_unique]
    change A (f (e (0, false))) (f (e (0, true))) = _
    rcases he e with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    exact hA.apply _ _
  have hgen : ∀ K : ℕ, Fintype.card D.L / 2 = K →
      strutPairing A (of k (colourKinds m) D) = ((-2 : k)⁻¹ ^ K / (K.factorial : k)) •
        ∑ e : Fin K × Bool ≃ D.L, (∏ j, A (D.site (e (j, false))) (D.site (e (j, true)))) •
          joinEnds K (Space.relabelLegs k e.symm (D.graph.cls k)) := by
    rintro K rfl
    refine (lift_of _ _ _ _ _ _ _).trans ?_
    simp only [glueThroughStruts, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply]
  rw [hgen 1 (by rw [Fintype.card_congr l, Fintype.card_fin]),
    Finset.sum_congr rfl (g := fun _ => A (f 0) (f 1) • Diagram.theta.cls k) fun e _ => by
    rw [joinEnds_wheel_two v l hgraph e, ← hprod (e.trans l)]
    simp only [hsite, Equiv.trans_apply], Finset.sum_const, Finset.card_univ,
    Fintype.card_congr (Equiv.equivCongr (Equiv.refl (Fin 1 × Bool)) l),
    show Fintype.card (Fin 1 × Bool ≃ Fin 2) = 2 by decide, ← Nat.cast_smul_eq_nsmul k, smul_smul,
    smul_smul]
  congr 1
  norm_num

/-- Colouring the legs of diagrams with `d` vertices keeps the number of vertices. -/
theorem vertexTerm_doubledColours {d : ℕ} {u : OpenSpace k} (hu : u ∈ OpenSpace.balancedPart k d)
    (v : ℕ) : vertexTerm v (doubledColours k u) = if d = v then doubledColours k u else 0 := by
  have h : OpenSpace.balancedPart k d ≤ (⊥ : Submodule k (TangleSpace k (colourKinds 2))).comap
      ((vertexTerm v).comp (doubledColours k) - if d = v then doubledColours k else 0) := by
    refine OpenSpace.balancedPart_le_comap _ _ d fun C hC _ => ?_
    have hV : ∀ f : C.L → Fin 2, Fintype.card (C.liftLegs f).V = d := fun _ => hC
    rw [Submodule.mem_bot, LinearMap.sub_apply, LinearMap.comp_apply]
    split_ifs with hd
    · rw [doubledColours_of, map_sum, sub_eq_zero]
      exact Finset.sum_congr rfl fun f _ => (vertexTerm_of v _).trans (if_pos ((hV f).trans hd))
    · rw [doubledColours_of, map_sum, LinearMap.zero_apply, sub_zero]
      exact Finset.sum_eq_zero fun f _ =>
        (vertexTerm_of v _).trans (if_neg fun h => hd ((hV f).symm.trans h))
  have h' := (Submodule.mem_bot k).1 (h hu)
  rw [LinearMap.sub_apply, LinearMap.comp_apply, sub_eq_zero] at h'
  split_ifs at h' ⊢ <;> exact h'

/-- The parallels of combinations of diagrams with `d` vertices have `d` vertices. -/
theorem parallelStrands_mem_strandVertexSpan {d v : ℕ} (h : v ≤ d) {u : OpenSpace k}
    (hu : u ∈ OpenSpace.balancedPart k d) :
    parallelStrands k 2 (lineSymmetrization k u) ∈ strandVertexSpan k 2 v := by
  have e : parallelStrands k 2 (lineSymmetrization k u) = symmetrization k (List.finRange 2)
      (colourKinds 2) (fun _ => SiteKind.interval) (List.nodup_finRange 2) (fun _ _ => ⟨rfl, rfl⟩)
      (fun t ht => absurd (List.mem_finRange t) ht) (doubledColours k u) :=
    parallelStrands_symmetrizationAt u
  rw [e]
  refine symmetrization_mem_span (P := fun D => v ≤ Fintype.card D.V) _ _ _
    (fun _ _ _ hD _ => hD) ?_
  refine OpenSpace.balancedPart_le_comap (doubledColours k) (Submodule.span k
    {x | ∃ D : TangleDiagram (Fin 2), v ≤ Fintype.card D.V ∧ x = of k (colourKinds 2) D}) d
    (fun C hC _ => ?_) hu
  rw [doubledColours_of]
  exact Submodule.sum_mem _ fun f _ =>
    Submodule.subset_span ⟨_, h.trans (Nat.le_of_eq hC.symm), rfl⟩

/-- **The term of degree two of the wheels element**, coloured in all ways by two colours and paired
with the exponential of the struts. -/
theorem strutPairing_doubledColours_wheels (A : Matrix (Colour 2) (Colour 2) k) (hA : A.IsSymm) :
    strutPairing A (doubledColours k (component _ 2 (wheelsElement k))) =
      (-(∑ i, ∑ j, A i j) / 48) • Diagram.theta.cls k := by
  have h : doubledColours k (wheel k 2) = ∑ f : Fin 2 → Fin 2,
      of k (colourKinds 2) ((wheelDiagram 2).liftLegs f) := doubledColours_of _
  rw [component_two_wheelsElement, map_smul, map_smul, h, map_sum,
    Finset.sum_congr rfl fun f _ => strutPairing_wheel_two A hA f, ← Finset.sum_smul, smul_smul]
  congr 1
  rw [← (finTwoArrowEquiv (Fin 2)).symm.sum_comp, Fintype.sum_prod_type]
  simp only [finTwoArrowEquiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Finset.sum_neg_distrib]
  ring

end Jacobi

end
