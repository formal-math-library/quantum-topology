import Canon.AlgebraicTopology.Quasicategory.Square

universe u

namespace SquareWideningCorners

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

/-- The lower corner `2 ⟶ 4 ⟵ 3` of `J`: the horn `Λ²₂` carried into the face `{2, 3, 4}` of
`Δ[4]` by `v ↦ 2 + v`. It lies in `∂Δ¹ ⋆ Λ²₂`. -/
def cornerInJoin : LowerCorner (joinWithEdge.{u} : SSet.{u}) where
  app _ := ↾fun s => ⟨stdSimplex.objMk ⟨fun j => ⟨2 + (stdSimplex.asOrderHom s.1 j).val, by
      have := (stdSimplex.asOrderHom s.1 j).isLt
      change _ < 0 + 4 + 1; omega⟩, fun _ _ h => Fin.mk_le_mk.2 (by
      have := Fin.le_iff_val_le_val.1 ((stdSimplex.asOrderHom s.1).monotone h); omega)⟩, by
    obtain ⟨i, hi2, hi⟩ := (mem_horn_iff_notMem_range _ _).1 s.2
    have hr (a) : stdSimplex.asOrderHom s.1 a ≠ i := fun h => hi ⟨a, h⟩
    refine Or.inl ⟨?_, ⟨0, by omega⟩, by simp, fun ⟨a, ha⟩ => ?_⟩
    · fin_cases i
      · refine Or.inl fun ⟨a, ha⟩ => hr a (Fin.ext ?_)
        have h1 := congrArg Fin.val ha
        change 2 + (stdSimplex.asOrderHom s.1 a).val = 0 + 2 at h1
        change _ = 0
        omega
      · refine Or.inr fun ⟨a, ha⟩ => hr a (Fin.ext ?_)
        have h1 := congrArg Fin.val ha
        change 2 + (stdSimplex.asOrderHom s.1 a).val = 0 + 3 at h1
        change _ = 1
        omega
      · exact absurd rfl hi2
    · have h1 := congrArg Fin.val ha
      change 2 + (stdSimplex.asOrderHom s.1 a).val = 0 at h1
      omega⟩
  naturality _ _ _ := rfl

/-- The span `2 ⟵ 1 ⟶ 3` of `J`: the horn `Λ²₀` carried into the face `{1, 2, 3}` of `Δ[4]` by
`v ↦ 1 + v`. It lies in `∂Δ¹ ⋆ Λ²₂`. -/
def spanInJoin : UpperCorner (joinWithEdge.{u} : SSet.{u}) where
  app _ := ↾fun s => ⟨stdSimplex.objMk ⟨fun j => ⟨1 + (stdSimplex.asOrderHom s.1 j).val, by
      have := (stdSimplex.asOrderHom s.1 j).isLt
      change _ < 0 + 4 + 1; omega⟩, fun _ _ h => Fin.mk_le_mk.2 (by
      have := Fin.le_iff_val_le_val.1 ((stdSimplex.asOrderHom s.1).monotone h); omega)⟩, by
    obtain ⟨i, hi0, hi⟩ := (mem_horn_iff_notMem_range _ _).1 s.2
    have hr (a) : stdSimplex.asOrderHom s.1 a ≠ i := fun h => hi ⟨a, h⟩
    refine Or.inl ⟨?_, ⟨0, by omega⟩, by simp, fun ⟨a, ha⟩ => ?_⟩
    · fin_cases i
      · exact absurd rfl hi0
      · refine Or.inl fun ⟨a, ha⟩ => hr a (Fin.ext ?_)
        have h1 := congrArg Fin.val ha
        change 1 + (stdSimplex.asOrderHom s.1 a).val = 0 + 2 at h1
        change _ = 1
        omega
      · refine Or.inr fun ⟨a, ha⟩ => hr a (Fin.ext ?_)
        have h1 := congrArg Fin.val ha
        change 1 + (stdSimplex.asOrderHom s.1 a).val = 0 + 3 at h1
        change _ = 2
        omega
    · have h1 := congrArg Fin.val ha
      change 1 + (stdSimplex.asOrderHom s.1 a).val = 0 at h1
      omega⟩
  naturality _ _ _ := rfl

/-- The lower corner `cornerInJoin` is a monomorphism: its vertices `2, 3, 4` are distinct. -/
theorem mono_cornerInJoin : Mono (cornerInJoin.{u}) := by
  rw [NatTrans.mono_iff_mono_app]
  intro U
  rw [mono_iff_injective]
  intro p q h
  obtain ⟨⟨d⟩⟩ := U
  apply Subtype.ext
  refine SSet.stdSimplex.ext _ _ fun j => Fin.ext ?_
  have h' := congrArg (fun x : (joinWithEdge.{u} : SSet.{u}) _⦋d⦌ =>
    (stdSimplex.asOrderHom x.1 j).val) h
  change 2 + (stdSimplex.asOrderHom p.1 j).val = 2 + (stdSimplex.asOrderHom q.1 j).val at h'
  change (stdSimplex.asOrderHom p.1 j).val = (stdSimplex.asOrderHom q.1 j).val
  omega

/-- The span `spanInJoin` is a monomorphism: its vertices `1, 2, 3` are distinct. -/
theorem mono_spanInJoin : Mono (spanInJoin.{u}) := by
  rw [NatTrans.mono_iff_mono_app]
  intro U
  rw [mono_iff_injective]
  intro p q h
  obtain ⟨⟨d⟩⟩ := U
  apply Subtype.ext
  refine SSet.stdSimplex.ext _ _ fun j => Fin.ext ?_
  have h' := congrArg (fun x : (joinWithEdge.{u} : SSet.{u}) _⦋d⦌ =>
    (stdSimplex.asOrderHom x.1 j).val) h
  change 1 + (stdSimplex.asOrderHom p.1 j).val = 1 + (stdSimplex.asOrderHom q.1 j).val at h'
  change (stdSimplex.asOrderHom p.1 j).val = (stdSimplex.asOrderHom q.1 j).val
  omega

/-- The width of `SSet.LowerCorner`, `SSet.UpperCorner` and their constructors: the simplicial
set `J` is not a quasi-category, and it bears a lower corner and a span that are monomorphisms
(so not degenerate), each built by `SSet.LowerCorner.mk`, resp. `SSet.UpperCorner.mk`, from two
edges of `J`. -/
theorem corners_of_not_quasicategory :
    ((Mono (cornerInJoin.{u}) ∧ ∃ (f v : Δ[1] ⟶ (joinWithEdge.{u} : SSet.{u}))
        (h : stdSimplex.δ 0 ≫ f = stdSimplex.δ 0 ≫ v), LowerCorner.mk f v h = cornerInJoin) ∧
      (Mono (spanInJoin.{u}) ∧ ∃ (u' f' : Δ[1] ⟶ (joinWithEdge.{u} : SSet.{u}))
        (h : stdSimplex.δ 1 ≫ u' = stdSimplex.δ 1 ≫ f'), UpperCorner.mk u' f' h = spanInJoin)) ∧
      ¬ Quasicategory (joinWithEdge.{u} : SSet.{u}) := by
  refine ⟨⟨⟨mono_cornerInJoin, horn₂₂.ι₀₂ ≫ cornerInJoin, horn₂₂.ι₁₂ ≫ cornerInJoin,
    by rw [← Category.assoc, ← Category.assoc, horn₂₂.isPushout.w], ?_⟩,
    ⟨mono_spanInJoin, horn₂₀.ι₀₁ ≫ spanInJoin, horn₂₀.ι₀₂ ≫ spanInJoin,
    by rw [← Category.assoc, ← Category.assoc, horn₂₀.isPushout.w], ?_⟩⟩, not_quasicategory⟩
  · exact horn₂₂.isPushout.hom_ext (horn₂₂.isPushout.inl_desc _ _ _)
      (horn₂₂.isPushout.inr_desc _ _ _)
  · exact horn₂₀.isPushout.hom_ext (horn₂₀.isPushout.inl_desc _ _ _)
      (horn₂₀.isPushout.inr_desc _ _ _)

end SquareWideningCorners
