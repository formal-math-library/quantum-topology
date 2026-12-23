import Canon.AlgebraicTopology.Quasicategory.Square
import Canon.Lemmas.Quasicategory.SquareNerve

universe u

section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial SSet

namespace SquareSanity

/-- The lower corner built from two arrows `f`, `v` with a common target has exactly these
legs, `f` along `02` and `v` along `12` (the two-source diagram of a pullback).
Catalogue: ht-def-span-and-cospan. -/
theorem lowerCorner_mk_legs {X : SSet.{u}} (f v : Δ[1] ⟶ X)
    (h : stdSimplex.δ 0 ≫ f = stdSimplex.δ 0 ≫ v) :
    horn₂₂.ι₀₂ ≫ LowerCorner.mk f v h = f ∧ horn₂₂.ι₁₂ ≫ LowerCorner.mk f v h = v :=
  ⟨horn₂₂.isPushout.inl_desc _ _ _, horn₂₂.isPushout.inr_desc _ _ _⟩

/-- A lower corner is exactly its two legs; it is the corner built from them.
Catalogue: ht-def-span-and-cospan. -/
theorem lowerCorner_eq_mk {X : SSet.{u}} (p : LowerCorner X) :
    p = LowerCorner.mk (horn₂₂.ι₀₂ ≫ p) (horn₂₂.ι₁₂ ≫ p)
      (by rw [← Category.assoc, ← Category.assoc, horn₂₂.isPushout.w]) :=
  horn₂₂.isPushout.hom_ext (horn₂₂.isPushout.inl_desc _ _ _).symm
    (horn₂₂.isPushout.inr_desc _ _ _).symm

/-- The span built from two arrows `u`, `f'` with a common source has `u` along `01` and
`f'` along `02`. Catalogue: ht-def-span-and-cospan. -/
theorem upperCorner_mk_legs {X : SSet.{u}} (u' f' : Δ[1] ⟶ X)
    (h : stdSimplex.δ 1 ≫ u' = stdSimplex.δ 1 ≫ f') :
    horn₂₀.ι₀₁ ≫ UpperCorner.mk u' f' h = u' ∧ horn₂₀.ι₀₂ ≫ UpperCorner.mk u' f' h = f' :=
  ⟨horn₂₀.isPushout.inl_desc _ _ _, horn₂₀.isPushout.inr_desc _ _ _⟩

/-- Characterisation: the lower corner of the first projection `Δ¹ × Δ¹ ⟶ Δ¹` (`x ↦ 1`, `y' ↦ 0`,
`y ↦ 1`) has `f` constant at `1` and `v` the identity of `Δ¹`.
Catalogue: ht-def-commutative-square. -/
theorem lowerCorner_fst :
    horn₂₂.ι₀₂ ≫ CommSquare.lowerCorner (fst (Δ[1] : SSet.{u}) Δ[1]) =
        SSet.const (stdSimplex.obj₀Equiv.symm 1) ∧
      horn₂₂.ι₁₂ ≫ CommSquare.lowerCorner (fst (Δ[1] : SSet.{u}) Δ[1]) = 𝟙 Δ[1] := by
  refine ⟨?_, ?_⟩ <;> simp only [CommSquare.lowerCorner, squareLowerCorner, LowerCorner.mk,
    ← Category.assoc, IsPushout.inl_desc, IsPushout.inr_desc, lift_fst]

/-- Characterisation: the lower corner of the second projection `Δ¹ × Δ¹ ⟶ Δ¹` (`x ↦ 0`,
`y' ↦ 1`, `y ↦ 1`) has `f` the identity and `v` constant at `1`.
Catalogue: ht-def-commutative-square. -/
theorem lowerCorner_snd :
    horn₂₂.ι₀₂ ≫ CommSquare.lowerCorner (snd (Δ[1] : SSet.{u}) Δ[1]) = 𝟙 Δ[1] ∧
      horn₂₂.ι₁₂ ≫ CommSquare.lowerCorner (snd (Δ[1] : SSet.{u}) Δ[1]) =
        SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
  refine ⟨?_, ?_⟩ <;> simp only [CommSquare.lowerCorner, squareLowerCorner, LowerCorner.mk,
    ← Category.assoc, IsPushout.inl_desc, IsPushout.inr_desc, lift_snd]

/-- The apex `x' = (0, 0)` of `⊡`. -/
abbrev apexVertex : squareShape.{u} _⦋0⦌ :=
  (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 0)

/-- Characterisation: the morphism of lower corners of a square `σ` starts at the degenerate
lower corner on the apex `x' = σ(0, 0)`.
Catalogue: ht-def-morphism-of-lower-corners-encoding-a-commutative-square. -/
theorem source_toLowerCornerMorphism {X : SSet.{u}} (σ : CommSquare X) :
    σ.toLowerCornerMorphism.source = LowerCorner.const (σ.app _ apexVertex) := by
  have key : lift (𝟙 _) (SSet.const ((stdSimplex.obj₀Equiv (n := 1)).symm 0)) ≫
      lowerCornerCollapse.{u} = SSet.const apexVertex := by
    apply horn₂₂.isPushout.hom_ext <;> apply yonedaEquiv.injective <;> apply Prod.ext <;>
      apply SSet.stdSimplex.ext <;> intro i <;> fin_cases i <;> rfl
  change lift (𝟙 _) (SSet.const ((stdSimplex.obj₀Equiv (n := 1)).symm 0)) ≫
    lowerCornerCollapse ≫ σ = SSet.const (σ.app _ apexVertex)
  rw [← Category.assoc, key, SSet.const_comp]

/-- Characterisation: the morphism of lower corners of a square `σ` ends at the lower corner
`(x, y', y, f, v)` of `σ`.
Catalogue: ht-def-morphism-of-lower-corners-encoding-a-commutative-square. -/
theorem target_toLowerCornerMorphism {X : SSet.{u}} (σ : CommSquare X) :
    σ.toLowerCornerMorphism.target = σ.lowerCorner := by
  have key : lift (𝟙 _) (SSet.const ((stdSimplex.obj₀Equiv (n := 1)).symm 1)) ≫
      lowerCornerCollapse.{u} = squareLowerCorner := by
    apply horn₂₂.isPushout.hom_ext <;>
      simp only [squareLowerCorner, LowerCorner.mk, IsPushout.inl_desc, IsPushout.inr_desc] <;>
      apply yonedaEquiv.injective <;> apply Prod.ext <;> apply SSet.stdSimplex.ext <;> intro i <;>
      fin_cases i <;> rfl
  change lift (𝟙 _) (SSet.const ((stdSimplex.obj₀Equiv (n := 1)).symm 1)) ≫
    lowerCornerCollapse ≫ σ = squareLowerCorner ≫ σ
  rw [← Category.assoc, key]

/-- The morphism of lower corners of the first projection `Δ¹ × Δ¹ ⟶ Δ¹` starts at the
constant corner on its apex `0`. Restricting to the end `1` instead of `0` gives its own lower
corner, whose leg `v` is the identity of `Δ¹`, not constant.
Catalogue: ht-def-morphism-of-lower-corners-encoding-a-commutative-square. -/
theorem source_toLowerCornerMorphism_fst :
    (CommSquare.toLowerCornerMorphism (fst (Δ[1] : SSet.{u}) Δ[1])).source =
      LowerCorner.const (stdSimplex.obj₀Equiv.symm 0) :=
  source_toLowerCornerMorphism _

/-- Degenerate: in the terminal ∞-category `Δ⁰` every commutative square is Cartesian.
Catalogue: ht-def-pullback. -/
theorem isCartesian_of_point (σ : CommSquare (Δ[0] : SSet.{u})) : σ.IsCartesian :=
  fun _ _ _ => ⟨SSet.const (stdSimplex.obj₀Equiv.symm 0), stdSimplex.isTerminalObj₀.hom_ext _ _⟩

/-- The square `(i, j) ↦ max i j` in `Δ¹`. -/
def veeSquare : CommSquare (Δ[1] : SSet.{u}) where
  app _ := ↾fun p => stdSimplex.objMk ⟨fun j => max (stdSimplex.asOrderHom p.1 j)
    (stdSimplex.asOrderHom p.2 j), fun _ _ h => max_le_max
      ((stdSimplex.asOrderHom p.1).monotone h) ((stdSimplex.asOrderHom p.2).monotone h)⟩
  naturality _ _ _ := rfl

/-- The map `∂Δ¹ ⋆ Λ²₂ ⟶ Δ¹` sending the vertex `1` (the cone point) to `0` and all other
vertices to `1`; it is monotone on each simplex because no simplex contains both `0` and `1`. -/
def testMap : (boundaryJoinCospanShape.{u} 0 : SSet.{u}) ⟶ Δ[1] where
  app _ := ↾fun s =>
    have key (j j') : ¬ ((stdSimplex.asOrderHom s.1 j).val = 0 ∧
        (stdSimplex.asOrderHom s.1 j').val = 1) := by
      rintro ⟨h₀, h₁⟩
      obtain ⟨-, i, hi, hi'⟩ := s.2
      rcases (by omega : i.val = 0 ∨ i.val = 1) with h | h
      · exact hi' ⟨j, Fin.ext (h₀.trans h.symm)⟩
      · exact hi' ⟨j', Fin.ext (h₁.trans h.symm)⟩
    have aux : ∀ a a' : Fin 5, a ≤ a' → ¬ (a.val = 0 ∧ a'.val = 1) →
        (if a.val = 1 then (0 : Fin 2) else 1) ≤ (if a'.val = 1 then 0 else 1) := by decide
    stdSimplex.objMk ⟨fun j => if (stdSimplex.asOrderHom s.1 j).val = 1 then (0 : Fin 2) else 1,
      fun j j' hj => aux _ _ ((stdSimplex.asOrderHom s.1).monotone hj) (key j j')⟩
  naturality _ _ _ := rfl

/-- `testMap` is `veeSquare` on the cone `{1} ⋆ Λ²₂`. -/
theorem squareToJoin_testMap : squareToJoin.{u} 0 ≫ testMap = veeSquare := by
  ext U p
  obtain ⟨⟨d⟩⟩ := U
  apply SSet.stdSimplex.ext
  intro j
  change (if 0 + 1 + (stdSimplex.asOrderHom p.1 j).val + 2 * (stdSimplex.asOrderHom p.2 j).val = 1
    then (0 : Fin 2) else 1) = max (stdSimplex.asOrderHom p.1 j) (stdSimplex.asOrderHom p.2 j)
  generalize stdSimplex.asOrderHom p.1 j = a
  generalize stdSimplex.asOrderHom p.2 j = b
  fin_cases a <;> fin_cases b <;> rfl

/-- The cone `{n} ⋆ Λ²₂` has its apex `(0, 0)` at the last vertex `n = 1` of `Δ¹`
(vertex `1` of `Δ[4]`). This is the check `squareToJoin_testMap` makes at the apex. It fails if
the apex sits at the first vertex `0`, which gives an initial cone, a colimit-type condition.
Catalogue: ht-def-pullback. -/
theorem squareToJoin_app_apex :
    ((squareToJoin.{u} 0).app _ ((stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 0) :
      squareShape.{u} _⦋0⦌)).1 = stdSimplex.obj₀Equiv.symm 1 :=
  SSet.stdSimplex.ext _ _ fun i => by fin_cases i; rfl

/-- The edge `0 ⟶ 1` of `Δ[4]`, a 1-simplex of `Δ¹ ⋆ Λ²₂` (it misses `x = 2`). -/
def edge01 : (joinCospanShape.{u} 0 : SSet.{u}) _⦋1⦌ :=
  ⟨stdSimplex.objMk ⟨fun j => ⟨j.val, by have h : j.val < 2 := j.isLt; change _ < 0 + 4 + 1; omega⟩,
    fun _ _ h => h⟩, Or.inl fun ⟨j, hj⟩ => by
      have h₁ := congrArg Fin.val hj
      have h₂ : j.val < 2 := j.isLt
      change j.val = 0 + 2 at h₁
      omega⟩

/-- The vertex `1 - i` of `edge01` (its face `δ i`), a vertex of `∂Δ¹ ⋆ Λ²₂`. -/
def edgeVertex (i : Fin 2) : (boundaryJoinCospanShape.{u} 0 : SSet.{u}) _⦋0⦌ :=
  ⟨(Δ[0 + 4] : SSet.{u}).map (SimplexCategory.δ i).op edge01.1,
    (joinCospanShape.{u} 0).map (SimplexCategory.δ i).op edge01.2,
    ⟨i.val, by have := i.isLt; omega⟩, Nat.le_of_lt_succ i.isLt, fun ⟨j, hj⟩ => by
      have h := congrArg Fin.val hj
      fin_cases i <;> fin_cases j <;> revert h <;> decide⟩

/-- Non-instance: the square `(i, j) ↦ max i j` in `Δ¹` is not Cartesian. In `[1]` the pullback
of `1 ⟶ 1 ⟵ 1` is `1`, not the apex `0`. The square is a pushout square, so this fails if limits
and colimits (final and initial cones) are swapped. Catalogue: ht-def-pullback. -/
theorem not_isCartesian_veeSquare : ¬ (veeSquare.{u}).IsCartesian := by
  intro h
  obtain ⟨b, hb⟩ := h 0 testMap squareToJoin_testMap
  have hv (i : Fin 2) : (Δ[1] : SSet.{u}).map (SimplexCategory.δ i).op (b.app _ edge01) =
      testMap.app _ (edgeVertex i) := by
    rw [← NatTrans.naturality_apply]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hb _) (edgeVertex i)
  have h0 := congrArg (fun x : (Δ[1] : SSet.{u}) _⦋0⦌ => x 0) (hv 1)
  have h1 := congrArg (fun x : (Δ[1] : SSet.{u}) _⦋0⦌ => x 0) (hv 0)
  change (b.app _ edge01 : (Δ[1] : SSet.{u}) _⦋1⦌) 0 = 1 at h0
  change (b.app _ edge01 : (Δ[1] : SSet.{u}) _⦋1⦌) 1 = 0 at h1
  have hm : (b.app _ edge01 : (Δ[1] : SSet.{u}) _⦋1⦌) 0 ≤ (b.app _ edge01) 1 :=
    stdSimplex.monotone_apply _ (Fin.zero_le 1)
  rw [h0, h1] at hm
  exact absurd hm (by decide)

/-- The vertex `v` of `Δ[n + 3]` (`n = k + 1`), a vertex of `∂Δⁿ ⋆ Λ²₂`. -/
def joinVertex (k : ℕ) (v : Fin (k + 4 + 1)) : (boundaryJoinCospanShape.{u} k : SSet.{u}) _⦋0⦌ :=
  ⟨stdSimplex.obj₀Equiv.symm v, by
    have hr : Set.range (stdSimplex.asOrderHom (stdSimplex.obj₀Equiv.{u}.symm v)) = {v} := by
      ext w; simp only [Set.mem_range, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨0, h.symm⟩⟩
    change (_ ∉ _ ∨ _ ∉ _) ∧ _; rw [hr]; simp only [Set.mem_singleton_iff]
    refine ⟨not_and_or.1 fun h => by have := congrArg Fin.val (h.1.trans h.2.symm); simp at this,
      if hv : v.val = 0 then ⟨⟨1, by omega⟩, by change 1 ≤ k + 1; omega, fun h => ?_⟩ else
        ⟨⟨0, by omega⟩, by change 0 ≤ k + 1; omega, fun h => hv (congrArg Fin.val h).symm⟩⟩
    exact absurd (congrArg Fin.val h) (by simp [hv])⟩

/-- A map `∂Δⁿ ⋆ Λ²₂ ⟶ Δ¹` is determined by its values on vertices. -/
theorem app_joinVertex {k d : ℕ} (a : (boundaryJoinCospanShape.{u} k : SSet.{u}) ⟶ Δ[1])
    (s : (boundaryJoinCospanShape.{u} k : SSet.{u}) _⦋d⦌) (j : Fin (d + 1)) :
    (a.app _ s : (Δ[1] : SSet.{u}) _⦋d⦌) j =
      (a.app _ (joinVertex k (stdSimplex.asOrderHom s.1 j)) : (Δ[1] : SSet.{u}) _⦋0⦌) 0 := by
  have h : joinVertex k (stdSimplex.asOrderHom s.1 j) =
      (boundaryJoinCospanShape.{u} k : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋d⦌ j).op s :=
    Subtype.ext (SSet.stdSimplex.ext _ _ fun i => by fin_cases i; rfl)
  rw [h, NatTrans.naturality_apply]
  rfl

/-- The edge `v ⟶ w` (`v ≤ w`) of `Δ[n + 3]`. -/
def edgeSimplex {k : ℕ} (v w : Fin (k + 4 + 1)) (h : v ≤ w) : (Δ[k + 4] : SSet.{u}) _⦋1⦌ :=
  stdSimplex.objMk ⟨fun i => if i = 0 then v else w, fun i i' hi => by
    fin_cases i <;> fin_cases i' <;> simp_all⟩

/-- The edge `v ⟶ w` (`v ≤ w`) of `Δ[n + 3]`, when it lies in `∂Δⁿ ⋆ Λ²₂`. -/
def joinEdge (k : ℕ) (v w : Fin (k + 4 + 1)) (h : v ≤ w)
    (hj : ¬ (v.val = k + 2 ∧ w.val = k + 3))
    (hb : ∃ i : Fin (k + 4 + 1), i.val ≤ k + 1 ∧ i ≠ v ∧ i ≠ w) :
    (boundaryJoinCospanShape.{u} k : SSet.{u}) _⦋1⦌ :=
  ⟨edgeSimplex v w h, by
    have hr (x : Fin (k + 4 + 1))
        (hx : x ∈ Set.range (stdSimplex.asOrderHom (edgeSimplex.{u} v w h))) : x = v ∨ x = w := by
      obtain ⟨i, rfl⟩ := hx; fin_cases i
      exacts [Or.inl rfl, Or.inr rfl]
    obtain ⟨i, hi, hiv, hiw⟩ := hb
    refine ⟨not_and_or.1 fun ⟨h₂, h₃⟩ => hj ?_, i, hi, fun hx => (hr i hx).elim hiv hiw⟩
    have := Fin.le_iff_val_le_val.1 h
    rcases hr _ h₂ with h₂ | h₂ <;> rcases hr _ h₃ with h₃ | h₃ <;>
      have h₂ := congrArg Fin.val h₂ <;> have h₃ := congrArg Fin.val h₃ <;>
      simp only at h₂ h₃ <;> omega⟩

/-- A vertex `i ≤ n` of `Δ[n + 3]` that an edge `v ⟶ w` with `w > n` misses. -/
theorem exists_missed_vertex {k : ℕ} (v w : Fin (k + 4 + 1)) (hw : k + 1 < w.val) :
    ∃ i : Fin (k + 4 + 1), i.val ≤ k + 1 ∧ i ≠ v ∧ i ≠ w := by
  by_cases hv : v.val = 0
  · refine ⟨⟨1, by omega⟩, by simp, fun h => ?_, fun h => ?_⟩ <;>
      simp only [Fin.ext_iff] at h <;> omega
  · refine ⟨⟨0, by omega⟩, by simp, fun h => ?_, fun h => ?_⟩ <;>
      simp only [Fin.ext_iff] at h <;> omega

/-- Test (Cisinski Prop. 6.6.8 in `Δ¹ = N[1]`): the first projection `Δ¹ × Δ¹ ⟶ Δ¹`
(`x' = 0`, `x = 1`, `y' = 0`, `y = 1`) is Cartesian. Here `y = 1` is final, so it exhibits
`0 = 1 × 0`. A definition without the condition that the test map is `σ` on `{n} ⋆ Λ²₂` fails
here. Catalogue: ht-def-pullback. -/
theorem isCartesian_fst : CommSquare.IsCartesian (fst (Δ[1] : SSet.{u}) Δ[1]) := by
  intro k a ha
  let g (v : Fin (k + 4 + 1)) : Fin 2 := (a.app _ (joinVertex k v) : (Δ[1] : SSet.{u}) _⦋0⦌) 0
  have hy : g ⟨k + 3, by omega⟩ = 0 := by
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app ha (Opposite.op ⦋0⦌))
      ((stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 1) : squareShape.{u} _⦋0⦌)
    have hv : (squareToJoin.{u} k).app _
        ((stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 1) : squareShape.{u} _⦋0⦌) =
          joinVertex k ⟨k + 3, by omega⟩ :=
      Subtype.ext (SSet.stdSimplex.ext _ _ fun i => by fin_cases i; rfl)
    change a.app _ ((squareToJoin.{u} k).app _ _) = _ at h
    rw [hv] at h
    change (a.app _ (joinVertex k ⟨k + 3, by omega⟩) : (Δ[1] : SSet.{u}) _⦋0⦌) 0 = 0
    rw [h]; rfl
  have hedge (v w : Fin (k + 4 + 1)) (h : v ≤ w) (hj : ¬ (v.val = k + 2 ∧ w.val = k + 3))
      (hw : k + 1 < w.val) : g v ≤ g w := by
    let e := joinEdge.{u} k v w h hj (exists_missed_vertex v w hw)
    have hm : (a.app _ e : (Δ[1] : SSet.{u}) _⦋1⦌) 0 ≤ (a.app _ e) 1 :=
      stdSimplex.monotone_apply _ (Fin.zero_le 1)
    rw [app_joinVertex a e 0, app_joinVertex a e 1] at hm
    exact hm
  have hmono (v w : Fin (k + 4 + 1)) (h : v ≤ w) (hj : ¬ (v.val = k + 2 ∧ w.val = k + 3)) :
      g v ≤ g w := by
    have hvw := Fin.le_iff_val_le_val.1 h
    by_cases hv : v.val ≤ k + 1
    · have h0 : g v ≤ g ⟨k + 3, by omega⟩ :=
        hedge _ _ (Fin.le_iff_val_le_val.2 (by simp; omega)) (by omega) (by simp)
      rw [hy, Fin.le_zero_iff] at h0
      rw [h0]; exact Fin.zero_le _
    · exact hedge _ _ h hj (by omega)
  have hjoin {U : SimplexCategoryᵒᵖ} (s : (joinCospanShape.{u} k : SSet.{u}).obj U) (j j') :
      ¬ ((stdSimplex.asOrderHom s.1 j).val = k + 2 ∧ (stdSimplex.asOrderHom s.1 j').val = k + 3) :=
    fun ⟨h₂, h₃⟩ => s.2.elim (fun h => h ⟨j, Fin.ext h₂⟩) (fun h => h ⟨j', Fin.ext h₃⟩)
  refine ⟨⟨fun _ => ↾fun s => stdSimplex.objMk ⟨fun j => g (stdSimplex.asOrderHom s.1 j),
      fun j j' hj => hmono _ _ ((stdSimplex.asOrderHom s.1).monotone hj) (hjoin s j j')⟩,
    fun _ _ _ => rfl⟩, ?_⟩
  ext U s
  obtain ⟨⟨d⟩⟩ := U
  apply SSet.stdSimplex.ext
  intro j
  exact (app_joinVertex a s j).symm

/-- Degenerate: in `Δ⁰` every square exhibits its apex as the fibre product of its lower corner.
Catalogue: ht-not-fibre-product. -/
theorem isFibreProduct_of_point (σ : CommSquare (Δ[0] : SSet.{u})) :
    σ.lowerCorner.IsFibreProduct σ :=
  ⟨rfl, isCartesian_of_point σ⟩

/-- Non-instance: extending a lower corner is not enough. `veeSquare` extends its own lower corner
`1 ⟶ 1 ⟵ 1` but does not exhibit its apex `0` as `1 ×_1 1`. Catalogue: ht-not-fibre-product. -/
theorem not_isFibreProduct_veeSquare : ¬ (veeSquare.{u}).lowerCorner.IsFibreProduct veeSquare :=
  fun h => not_isCartesian_veeSquare h.2

/-- Non-instance: some square in `Δ¹` does not exhibit its apex as the fibre product of its own
lower corner (`veeSquare`). So extending a lower corner is not enough: a fibre product also needs
the Cartesian condition. Catalogue: ht-not-fibre-product. -/
theorem exists_not_isFibreProduct_lowerCorner :
    ∃ σ : CommSquare (Δ[1] : SSet.{u}), ¬ σ.lowerCorner.IsFibreProduct σ :=
  ⟨veeSquare, not_isFibreProduct_veeSquare⟩

/-- Non-instance: being Cartesian is not enough either. The projection square `fst` in `Δ¹`
(`x' = 0 = 1 ∧ 0`) does not exhibit its apex as a fibre product of the constant corner on `0`,
which it does not extend. Catalogue: ht-not-fibre-product. -/
theorem not_isFibreProduct_const_fst :
    ¬ (LowerCorner.const (stdSimplex.obj₀Equiv.symm 0)).IsFibreProduct
      (fst (Δ[1] : SSet.{u}) Δ[1]) := fun h => by
  have := (lowerCorner_fst.{u}).2
  rw [h.1, LowerCorner.const, comp_const] at this
  exact absurd this (by decide)

end SquareSanity

end

namespace SSet.CartesianSquareSanity

open CategoryTheory Simplicial NerveMaps SquareNerve

section Monoid

variable {M : Type u} [Monoid M]

/-- Pullbacks in a category with one object.  In the nerve of a monoid `M`, whose arrows are the
elements of `M` and in which `f * u` is `u` followed by `f`, the commutative square with sides
`u : x' ⟶ x`, `f : x ⟶ y`, `f' : x' ⟶ y'` and `v : y' ⟶ y` is Cartesian exactly when every pair
`(p, q)` with `f * p = v * q` is `(u * n, f' * n)` for one and only one `n`. -/
theorem isCartesian_square_iff_existsUnique (u f' f v : M) (h : f * u = v * f') :
    CommSquare.IsCartesian (square u f' f v h) ↔
      ∀ p q : M, f * p = v * q → ∃! n, u * n = p ∧ f' * n = q :=
  isCartesian_square_iff u f' f v h

/-- The square with sides `1`, `1`, `f`, `f` is Cartesian exactly when `f` is a monomorphism:
`f * p = f * q` only if `p = q`. -/
theorem isCartesian_square_one_iff_cancel (f : M) :
    CommSquare.IsCartesian (square 1 1 f f rfl) ↔ ∀ p q : M, f * p = f * q → p = q :=
  (isCartesian_square_iff 1 1 f f rfl).trans
    ⟨fun H p q hpq ↦ by
      obtain ⟨n, ⟨h₁, h₂⟩, -⟩ := H p q hpq
      exact h₁.symm.trans h₂,
    fun H p q hpq ↦ ⟨p, ⟨one_mul p, (one_mul p).trans (H p q hpq)⟩,
      fun n hn ↦ (one_mul n).symm.trans hn.1⟩⟩

/-- An identity pulls back to an identity: the square with sides `u`, `1`, `1`, `u` is
Cartesian. -/
theorem isCartesian_square_of_one (u : M) (h : 1 * u = u * 1) :
    CommSquare.IsCartesian (square u 1 1 u h) :=
  (isCartesian_square_iff u 1 1 u h).2 fun p q hpq ↦
    ⟨q, ⟨((one_mul p).symm.trans hpq).symm, one_mul q⟩, fun n hn ↦ (one_mul n).symm.trans hn.2⟩

/-- In the nerve of a group every commutative square is Cartesian. -/
theorem isCartesian_square_of_group {G : Type u} [Group G] (u f' f v : G) (h : f * u = v * f') :
    CommSquare.IsCartesian (square u f' f v h) :=
  (isCartesian_square_iff u f' f v h).2 fun p q hpq ↦
    ⟨u⁻¹ * p, ⟨mul_inv_cancel_left u p, by
      rw [eq_inv_mul_of_mul_eq h.symm, mul_assoc, mul_assoc, mul_inv_cancel_left, hpq,
        inv_mul_cancel_left]⟩,
      fun n hn ↦ eq_inv_mul_of_mul_eq hn.1⟩

/-- In the nerve of the multiplicative monoid `ℕ`, the commutative square with sides `2`, `2`,
`1`, `1` is not Cartesian: the pair `(1, 1)` does not factor through it, as `2 * n ≠ 1`. -/
theorem not_isCartesian_square_two :
    ¬ CommSquare.IsCartesian (square (2 : ℕ) 2 1 1 rfl) := fun hc ↦ by
  obtain ⟨n, hn, -⟩ := exists_of_isCartesian_square (2 : ℕ) 2 1 1 rfl hc 1 1 rfl
  omega

/-- Factoring every cone is not enough.  In the nerve of the monoid of the maps `ℕ → ℕ`, every
pair `(p, p)` factors through the commutative square with sides `pred`, `pred`, `id`, `id`, as
`pred ∘ (succ ∘ p) = p`; but `(pred, pred)` factors through both the identity and the map
`0 ↦ 1`, `n + 1 ↦ n + 1`, so the square is not Cartesian. -/
theorem not_isCartesian_square_pred :
    ¬ CommSquare.IsCartesian (square (M := Function.End ℕ) Nat.pred Nat.pred 1 1 rfl) :=
  fun hc ↦ by
    have e := eq_of_isCartesian_square (M := Function.End ℕ) Nat.pred Nat.pred 1 1 rfl hc
      (fun x ↦ if x = 0 then 1 else x) id (funext fun x ↦ by cases x <;> rfl)
      (funext fun x ↦ by cases x <;> rfl)
    exact absurd (congrFun e 0) (by decide)

end Monoid

section Preorder

variable {P : Type u} [Preorder P]

/-- Pullbacks in a preorder.  In the nerve of a preorder, the commutative square with corners
`w ≤ a`, `w ≤ b`, `a ≤ c`, `b ≤ c` is Cartesian exactly when `w` is a greatest lower bound of
`a` and `b`. -/
theorem isCartesian_orderSquare_iff_isGLB (w a b c : P) (hwa : w ≤ a) (hwb : w ≤ b) (hac : a ≤ c)
    (hbc : b ≤ c) :
    CommSquare.IsCartesian (orderSquare w a b c hwa hwb hac hbc) ↔ IsGLB {a, b} w :=
  isCartesian_nerve_iff _

/-- In a lattice, the square with corners `a ⊓ b`, `a`, `b`, `a ⊔ b` is Cartesian. -/
theorem isCartesian_orderSquare_inf_sup {L : Type u} [Lattice L] (a b : L) :
    CommSquare.IsCartesian
      (orderSquare (a ⊓ b) a b (a ⊔ b) inf_le_left inf_le_right le_sup_left le_sup_right) :=
  (isCartesian_nerve_iff _).2 isGLB_pair

/-- In the chain `0 < 1 < 2`, the square with corners `0`, `1`, `1`, `2` is not Cartesian: `1`
lies below `1` and `1`, and not below `0`. -/
theorem not_isCartesian_orderSquare_fin_three (h₁ : (0 : Fin 3) ≤ 1) (h₂ : (1 : Fin 3) ≤ 2) :
    ¬ CommSquare.IsCartesian (orderSquare (0 : Fin 3) 1 1 2 h₁ h₁ h₂ h₂) := fun hc ↦ by
  have hle : (1 : Fin 3) ≤ 0 := ((isCartesian_nerve_iff _).1 hc).2
    (show (1 : Fin 3) ∈ lowerBounds {1, 1} by rintro _ (rfl | rfl) <;> exact le_rfl)
  exact absurd hle (by decide)

end Preorder

end SSet.CartesianSquareSanity
