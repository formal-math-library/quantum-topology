import Canon.AlgebraicTopology.Quasicategory.Ambidexterity.BeckChevalley

universe u

namespace SSet.BeckChevalleyFibrationHornExample

open CategoryTheory Simplicial

/-- The identity of a simplicial set is an inner fibration.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Definition 4.1.3.

Catalogue: ht-def-beck-chevalley-fibration. -/
scoped instance innerFibration_id (X : SSet.{u}) : InnerFibration (𝟙 X) :=
  ⟨innerFibrations.id_mem X⟩

/-- Every edge is coCartesian for the identity map: the lifts are the given simplices.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Definition 4.1.3.

Catalogue: ht-def-beck-chevalley-fibration. -/
theorem isCocartesianEdge_id (X : SSet.{u}) (e : X _⦋1⦌) : IsCocartesianEdge (𝟙 X) e := by
  intro n σ τ _ sq
  exact ⟨⟨{ l := τ, fac_left := by simpa only [Category.comp_id] using sq.w.symm }⟩⟩

/-- Every edge is Cartesian for the identity map: the lifts are the given simplices.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Definition 4.1.3.

Catalogue: ht-def-beck-chevalley-fibration. -/
theorem isCartesianEdge_id (X : SSet.{u}) (e : X _⦋1⦌) : IsCartesianEdge (𝟙 X) e := by
  intro n σ τ _ sq
  exact ⟨⟨{ l := τ, fac_left := by simpa only [Category.comp_id] using sq.w.symm }⟩⟩

/-- The identity of any simplicial set `X` is a Beck–Chevalley fibration
(`IsBeckChevalleyFibration`): every edge is Cartesian and coCartesian, and every comparison
edge `v` lies over a degenerate edge, so it is itself degenerate and invertible. No condition on
`X` is used, nor that the square is a pullback.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Definition 4.1.3.
Catalogue: ht-def-beck-chevalley-fibration. -/
theorem isBeckChevalleyFibration_id (X : SSet.{u}) : IsBeckChevalleyFibration (𝟙 X) := by
  refine ⟨inferInstance, fun c s hs => ⟨s, hs, rfl, isCartesianEdge_id X s⟩,
    fun c s hs => ⟨s, hs, rfl, isCocartesianEdge_id X s⟩, ?_⟩
  intro x'' x y'' y f'' g g'' f h τ₁ τ₂ _ c'' c d e e' a b' a' b v w k T₁ T₂ T₃ _ _ _ _ _ _ h₃
  have h₃' : T₃.simplex = X.σ 1 f''.edge := h₃
  have hv : v.edge = (Edge.id y'').edge := by
    rw [← T₃.d₀, h₃']
    exact (Edge.CompStruct.compId f'').d₀
  have he : e = y'' := by
    rw [← v.src_eq, hv]
    exact (Edge.id y'').src_eq
  have he' : e' = y'' := by
    rw [← v.tgt_eq, hv]
    exact (Edge.id y'').tgt_eq
  subst he he'
  obtain rfl := Edge.ext hv
  exact ⟨Edge.InvStruct.invStructId _⟩

/-- The inner horn `Λ[2, 1]` is not a quasi-category: the identity of `Λ[2, 1]` would extend to
`Δ[2]`, and the image of the top simplex would have all three vertices, so it would be the top
simplex, which the horn does not hold.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Definition 4.1.3.
Catalogue: ht-def-beck-chevalley-fibration. -/
theorem not_quasicategory_horn : ¬ (Λ[2, 1] : SSet.{u}).Quasicategory := by
  intro h
  obtain ⟨σ, hσ⟩ := h.hornFilling' (n := 0) (i := 1) (𝟙 _) (by decide) (by decide)
  let id₂ : Δ[2] _⦋2⦌ := stdSimplex.objEquiv.symm (𝟙 _)
  have hv (k : Fin 3) : ((σ.app _ id₂).1 : Δ[2] _⦋2⦌) k = k := by
    let f := (SimplexCategory.const ⦋0⦌ ⦋2⦌ k).op
    have hm : Δ[2].map f id₂ ∈ (Λ[2, 1] : Δ[2].Subcomplex).obj _ := by
      rw [horn_obj_zero]; trivial
    have h1 : σ.app _ (Δ[2].map f id₂) = ⟨_, hm⟩ :=
      (congr_arg (fun t => t.app _ (⟨_, hm⟩ : (Λ[2, 1] : SSet.{u}) _⦋0⦌)) hσ).symm
    exact congr_arg (fun t : (Λ[2, 1] : SSet.{u}) _⦋0⦌ => (t.1 : Δ[2] _⦋0⦌) 0)
      ((NatTrans.naturality_apply σ f id₂).symm.trans h1)
  refine (σ.app _ id₂).2 (Set.eq_univ_of_forall fun j => Or.inl ⟨j, ?_⟩)
  exact hv j

/-- The witness of the width: the identity of the inner horn `Λ[2, 1]` is a Beck–Chevalley
fibration in the sense of `SSet.IsBeckChevalleyFibration`, and its base `Λ[2, 1]` is not a
quasi-category, so it is not an ∞-category admitting pullbacks, as Definition 4.1.3 assumes.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Definition 4.1.3.
Catalogue: ht-def-beck-chevalley-fibration. -/
theorem isBeckChevalleyFibration_id_horn_not_quasicategory :
    IsBeckChevalleyFibration (𝟙 (Λ[2, 1] : SSet.{u})) ∧ ¬ (Λ[2, 1] : SSet.{u}).Quasicategory :=
  ⟨isBeckChevalleyFibration_id _, not_quasicategory_horn⟩

/-- The printed case back: over the quasi-category `Δ[0]` (the point; that it admits pullbacks is
not proved here)
the identity is a Beck–Chevalley fibration as well.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Definition 4.1.3.
Catalogue: ht-def-beck-chevalley-fibration. -/
theorem isBeckChevalleyFibration_id_point :
    IsBeckChevalleyFibration (𝟙 (Δ[0] : SSet.{u})) ∧ (Δ[0] : SSet.{u}).Quasicategory :=
  ⟨isBeckChevalleyFibration_id _,
    (quasicategory_iff_of_isTerminal (𝟙 _) stdSimplex.isTerminalObj₀).2
      ⟨innerFibrations.id_mem _⟩⟩

end SSet.BeckChevalleyFibrationHornExample
