import Canon.AlgebraicTopology.Quasicategory.Square

universe u

namespace SquareWideningFibreProduct

open CategoryTheory Simplicial SSet

/-- The simplicial set `J ⊆ Δ[4]`: the simplices of `∂Δ¹ ⋆ Λ²₂` together with the simplices all
of whose vertices lie in `{0, 1}` (the edge `0 ⟶ 1` and its degeneracies). -/
def joinWithEdge : (Δ[0 + 4] : SSet.{u}).Subcomplex where
  obj U := {s | s ∈ (boundaryJoinCospanShape.{u} 0).obj U ∨
    ∀ j, (stdSimplex.asOrderHom s j).val ≤ 1}
  map φ s hs := by
    rcases hs with h | h
    · exact Or.inl ((boundaryJoinCospanShape.{u} 0).map φ h)
    · exact Or.inr fun j => h _

/-- A map `f : Y ⟶ Δ[m']` that sends each vertex `y` of `Y` to `g (e y)` sends every simplex `y`
of `Y` to the simplex with vertices `g (e y)`. -/
theorem asOrderHom_app_of_vertices {Y : SSet.{u}} {m m' d : ℕ} (e : Y ⟶ Δ[m])
    (f : Y ⟶ Δ[m']) (g : Fin (m + 1) → Fin (m' + 1))
    (hv : ∀ y : Y _⦋0⦌,
      stdSimplex.asOrderHom (f.app _ y) 0 = g (stdSimplex.asOrderHom (e.app _ y) 0))
    (y : Y _⦋d⦌) (j : Fin (d + 1)) :
    stdSimplex.asOrderHom (f.app _ y) j = g (stdSimplex.asOrderHom (e.app _ y) j) := by
  have h := hv (Y.map (SimplexCategory.const ⦋0⦌ ⦋d⦌ j).op y)
  rw [NatTrans.naturality_apply, NatTrans.naturality_apply] at h
  exact h

/-- `J` is not a quasi-category: the inner horn `Λ²₁ ⟶ J` on the edges `0 ⟶ 1` and `1 ⟶ 2` of
`Δ[4]` has no filler. -/
theorem not_quasicategory : ¬ Quasicategory (joinWithEdge.{u} : SSet.{u}) := by
  intro hq
  let g : Fin 3 → Fin (0 + 4 + 1) := fun j => ⟨j.val, by omega⟩
  let σ₀ : (Λ[2, 1] : SSet.{u}) ⟶ (joinWithEdge.{u} : SSet.{u}) :=
    { app := fun _ => ↾fun s => ⟨stdSimplex.objMk ⟨fun j => g (stdSimplex.asOrderHom s.1 j),
        fun _ _ h => Fin.mk_le_mk.2 (Fin.le_iff_val_le_val.1
          ((stdSimplex.asOrderHom s.1).monotone h))⟩, by
        obtain ⟨i, hi1, hi⟩ := (mem_horn_iff_notMem_range _ _).1 s.2
        have hr (a) : stdSimplex.asOrderHom s.1 a ≠ i := fun h => hi ⟨a, h⟩
        fin_cases i
        · refine Or.inl ⟨Or.inr fun ⟨a, ha⟩ => ?_, ⟨0, by omega⟩, by simp, fun ⟨a, ha⟩ => ?_⟩
          · have h1 := congrArg Fin.val ha
            have h2 := (stdSimplex.asOrderHom s.1 a).isLt
            change (stdSimplex.asOrderHom s.1 a).val = 0 + 3 at h1
            omega
          · have h1 := congrArg Fin.val ha
            change (stdSimplex.asOrderHom s.1 a).val = 0 at h1
            exact hr a (Fin.ext h1)
        · exact absurd rfl hi1
        · refine Or.inr fun a => ?_
          have h2 := (stdSimplex.asOrderHom s.1 a).isLt
          have h3 : (stdSimplex.asOrderHom s.1 a).val ≠ 2 := fun h => hr a (Fin.ext h)
          change (stdSimplex.asOrderHom s.1 a).val ≤ 1
          omega⟩
      naturality := fun _ _ _ => rfl }
  obtain ⟨σ, hσ⟩ := hq.hornFilling' σ₀ (by decide) (by decide)
  let t : (Δ[2] : SSet.{u}) _⦋2⦌ := stdSimplex.objMk OrderHom.id
  have key := asOrderHom_app_of_vertices (𝟙 _) (σ ≫ (joinWithEdge.{u}).ι) g (fun y => by
    have hy : y ∈ (Λ[2, 1] : (Δ[2] : SSet.{u}).Subcomplex).obj _ := by
      rw [horn_obj_zero]; trivial
    have h := congrArg (fun φ => ((φ.app _ ⟨y, hy⟩ : (joinWithEdge.{u} : SSet.{u}) _⦋0⦌)).1) hσ
    change _ = ((σ.app _ y : (joinWithEdge.{u} : SSet.{u}) _⦋0⦌)).1 at h
    change stdSimplex.asOrderHom ((σ.app _ y : (joinWithEdge.{u} : SSet.{u}) _⦋0⦌)).1 0 = _
    rw [← h]
    rfl) t
  have hk (j : Fin 3) :
      (stdSimplex.asOrderHom (σ.app _ t : (joinWithEdge.{u} : SSet.{u}) _⦋2⦌).1 j).val = j.val :=
    congrArg Fin.val (key j)
  rcases (σ.app _ t).2 with ⟨-, i, hi, hi'⟩ | h
  · apply hi'
    refine ⟨(⟨i.val, by omega⟩ : Fin 3), Fin.ext ?_⟩
    exact hk _
  · have := h 2
    rw [hk] at this
    exact absurd this (by decide)

/-- `∂Δ¹ ⋆ Λ²₂ ⊆ J`. -/
theorem boundaryJoin_le : boundaryJoinCospanShape.{u} 0 ≤ joinWithEdge.{u} :=
  fun _ _ h => Or.inl h

/-- The square `(i, j) ↦ 1 + i + 2j` of `Δ[4]`, a commutative square in `J`. -/
def squareInJoin : CommSquare (joinWithEdge.{u} : SSet.{u}) :=
  squareToJoin.{u} 0 ≫ Subcomplex.homOfLE boundaryJoin_le

/-- The square `squareInJoin` is a monomorphism: its four vertices `1, 2, 3, 4` are distinct and
its two 2-simplices `{1, 2, 4}` and `{1, 3, 4}` are not degenerate. -/
theorem mono_squareInJoin : Mono (squareInJoin.{u}) := by
  have : Mono (squareToJoin.{u} 0) := by
    rw [NatTrans.mono_iff_mono_app]
    intro U
    rw [mono_iff_injective]
    intro p q h
    obtain ⟨⟨d⟩⟩ := U
    have key (j : Fin (d + 1)) :
        stdSimplex.asOrderHom p.1 j = stdSimplex.asOrderHom q.1 j ∧
          stdSimplex.asOrderHom p.2 j = stdSimplex.asOrderHom q.2 j := by
      have h' := congrArg (fun x : (Δ[0 + 4] : SSet.{u}) _⦋d⦌ => (x j).val)
        (congrArg Subtype.val h)
      change 0 + 1 + (stdSimplex.asOrderHom p.1 j).val + 2 * (stdSimplex.asOrderHom p.2 j).val =
        0 + 1 + (stdSimplex.asOrderHom q.1 j).val + 2 * (stdSimplex.asOrderHom q.2 j).val at h'
      have := (stdSimplex.asOrderHom p.1 j).isLt
      have := (stdSimplex.asOrderHom p.2 j).isLt
      have := (stdSimplex.asOrderHom q.1 j).isLt
      have := (stdSimplex.asOrderHom q.2 j).isLt
      constructor <;> apply Fin.ext <;> omega
    exact Prod.ext (SSet.stdSimplex.ext _ _ fun j => (key j).1)
      (SSet.stdSimplex.ext _ _ fun j => (key j).2)
  unfold squareInJoin
  infer_instance

/-- The 3-simplex `{0, 1, 2, 4}` of `Δ[4]`, a simplex of `Δ¹ ⋆ Λ²₂` (it misses `y' = 3`). -/
def simplex0124 : (joinCospanShape.{u} 0 : SSet.{u}) _⦋3⦌ :=
  ⟨stdSimplex.objMk ⟨![0, 1, 2, 4], by decide⟩, Or.inr fun ⟨a, ha⟩ => by
    have h := congrArg Fin.val ha
    fin_cases a <;> revert h <;> decide⟩

/-- The square `squareInJoin` is not Cartesian in `J`: the inclusion `∂Δ¹ ⋆ Λ²₂ ⊆ J` is the
square on the cone `{1} ⋆ Λ²₂` and has no extension over `Δ¹ ⋆ Λ²₂`. -/
theorem not_isCartesian_squareInJoin : ¬ (squareInJoin.{u}).IsCartesian := by
  intro h
  obtain ⟨b, hb⟩ := h 0 (Subcomplex.homOfLE boundaryJoin_le) rfl
  have key := asOrderHom_app_of_vertices (d := 3) (joinCospanShape.{u} 0).ι
    (b ≫ (joinWithEdge.{u}).ι) id (fun y => by
      have hy : y.1 ∈ (boundaryJoinCospanShape.{u} 0).obj _ := by
        refine ⟨y.2, ?_⟩
        by_cases hv : (stdSimplex.asOrderHom y.1 0).val = 0
        · refine ⟨⟨1, by omega⟩, by simp, fun ⟨a, ha⟩ => ?_⟩
          have ha0 : a = 0 := Subsingleton.elim (α := Fin 1) _ _
          subst ha0
          have := congrArg Fin.val ha
          change (stdSimplex.asOrderHom y.1 0).val = 1 at this
          omega
        · refine ⟨⟨0, by omega⟩, by simp, fun ⟨a, ha⟩ => ?_⟩
          have ha0 : a = 0 := Subsingleton.elim (α := Fin 1) _ _
          subst ha0
          exact hv (congrArg Fin.val ha)
      have h := congrArg (fun φ => ((φ.app _ ⟨y.1, hy⟩ : (joinWithEdge.{u} : SSet.{u}) _⦋0⦌)).1) hb
      exact congrArg (fun x => stdSimplex.asOrderHom x 0) h)
  have hk (j : Fin 4) : stdSimplex.asOrderHom (b.app _ simplex0124 :
      (joinWithEdge.{u} : SSet.{u}) _⦋3⦌).1 j = stdSimplex.asOrderHom simplex0124.{u}.1 j :=
    key simplex0124 j
  rcases (b.app _ simplex0124).2 with ⟨-, i, hi, hi'⟩ | h
  · fin_cases i
    · exact hi' ⟨0, (hk 0).trans rfl⟩
    · exact hi' ⟨1, (hk 1).trans rfl⟩
    all_goals exact absurd hi (by decide)
  · have := h 2
    rw [hk] at this
    exact absurd this (by decide)

/-- The square `squareInJoin` extends its own lower corner but does not exhibit its apex as the
fibre product of that corner in `J`, since it is not Cartesian. -/
theorem not_isFibreProduct_squareInJoin :
    ¬ (squareInJoin.{u}).lowerCorner.IsFibreProduct squareInJoin :=
  fun h => not_isCartesian_squareInJoin h.2

/-- The width of `SSet.LowerCorner.IsFibreProduct`: the simplicial set `J` is not a
quasi-category, and the predicate is decided at a non-degenerate square in it and its own lower
corner: `squareInJoin` is a monomorphism and is not a fibre product of that corner. -/
theorem isFibreProduct_of_not_quasicategory :
    (Mono (squareInJoin.{u}) ∧ ¬ (squareInJoin.{u}).lowerCorner.IsFibreProduct squareInJoin) ∧
      ¬ Quasicategory (joinWithEdge.{u} : SSet.{u}) :=
  ⟨⟨mono_squareInJoin, not_isFibreProduct_squareInJoin⟩, not_quasicategory⟩

end SquareWideningFibreProduct
