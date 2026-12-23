/-
Cubes with a circle at one vertex, and the patterns of invariance under the Reidemeister moves.
-/
import Canon.Lemmas.BarNatan.CubeZigzag

/-!
# Cubes with a circle at a vertex

When a crossing through which a small circle runs is smoothed in its two ways, one of the smoothings
has the circle and the other one does not.  There are four morphisms between them: the saddle that
merges the circle with the strand next to it, the saddle that splits it off, and the creation and
the removal of the circle by a disc.  Bar-Natan's relations give equations between these morphisms,
and this file derives from the equations, in any preadditive category, that the formal complexes of
the two sides of each of the three Reidemeister moves are homotopy equivalent.

## Main definitions

* `BarNatan.CubeCircle`: a vertex of a cube has a circle that runs through all crossings.

## Main results

* `BarNatan.CubeCircle.nonempty_homotopyEquiv_one`: the pattern of the first move.
* `BarNatan.CubeCircle.nonempty_homotopyEquiv_two`: the pattern of the second move.
* `BarNatan.CubeCircle.nonempty_homotopyEquiv_three`,
  `BarNatan.CubeCircle.nonempty_homotopyEquiv_three'`: the pattern of the third move, in two cases.
-/

open CategoryTheory

namespace BarNatan

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- Two vertices are joined by an edge when they differ in one coordinate. -/
theorem isCubeEdge_or_iff {ι : Type} [Fintype ι] [DecidableEq ι] {s t : ι → Bool} :
    IsCubeEdge t s ∨ IsCubeEdge s t ↔ ∃ i, s = Function.update t i (!t i) := by
  refine ⟨?_, fun ⟨i, hi⟩ => ?_⟩
  · rintro (h | h) <;> obtain ⟨i, hi, rfl⟩ := h.exists_update <;> refine ⟨i, ?_⟩
    · rw [hi, Bool.not_false]
    · rw [Function.update_self, Function.update_idem, Bool.not_true, ← hi, Function.update_eq_self]
  · subst hi
    cases h : t i
    · exact Or.inl (isCubeEdge_update h)
    · have h' := isCubeEdge_update (s := Function.update t i false) (c := i)
        (Function.update_self ..)
      rw [Function.update_idem, ← h, Function.update_eq_self] at h'
      exact Or.inr h'

/-- The vertex `v` of a cube has a circle that runs through all crossings: the vertices next to `v`
are one object `Y`, and `X v` is `Y` with the circle.  The circle can be created and removed by
discs, the edges of the cube merge it with a strand and split it off, and a neck beside the strand
can be cut. -/
structure CubeCircle {ι : Type} [Fintype ι] {X : (ι → Bool) → C} (e : ∀ s s', X s ⟶ X s')
    (v : ι → Bool) (Y : C) where
  /-- The creation of the circle. -/
  birth : Y ⟶ X v
  /-- The removal of the circle. -/
  death : X v ⟶ Y
  /-- A vertex next to `v` is `Y`. -/
  iso s : IsCubeEdge v s ∨ IsCubeEdge s v → (X s ≅ Y)
  birth_comp s h : birth ≫ e v s = (iso s h).inv
  comp_death s h : e s v ≫ death = (iso s h).hom
  birth_death : birth ≫ death = 0
  exists_neck : ∃ f g, 𝟙 (X v) = f ≫ birth + death ≫ g

namespace CubeCircle

attribute [reassoc (attr := simp)] birth_death

section

variable {ι : Type} [Fintype ι] {X : (ι → Bool) → C} {e : ∀ s s', X s ⟶ X s'} {v : ι → Bool} {Y : C}
  (c : CubeCircle e v Y) {s s' : ι → Bool}

/-- Merging a new circle with a strand changes nothing. -/
@[reassoc (attr := simp)]
theorem iso_birth_comp (h : IsCubeEdge v s ∨ IsCubeEdge s v) :
    (c.iso s h).hom ≫ c.birth ≫ e v s = 𝟙 (X s) := by
  rw [c.birth_comp s h, Iso.hom_inv_id]

/-- Splitting off a circle and removing it changes nothing. -/
@[reassoc (attr := simp)]
theorem comp_death_iso (h : IsCubeEdge v s ∨ IsCubeEdge s v) :
    e s v ≫ c.death ≫ (c.iso s h).inv = 𝟙 (X s) := by
  rw [← Category.assoc, c.comp_death s h, Iso.hom_inv_id]

/-- The circle is merged with a strand at one crossing and split off at another one. -/
theorem neck (h : IsCubeEdge v s ∨ IsCubeEdge s v) (h' : IsCubeEdge v s' ∨ IsCubeEdge s' v) :
    e v s ≫ (c.iso s h).hom ≫ c.birth + c.death ≫ (c.iso s' h').inv ≫ e s' v -
      c.death ≫ (c.iso s' h').inv ≫ e s' v ≫ e v s ≫ (c.iso s h).hom ≫ c.birth = 𝟙 (X v) := by
  obtain ⟨f, g, hfg⟩ := c.exists_neck
  have h1 : c.birth ≫ (𝟙 _ - e v s ≫ (c.iso s h).hom ≫ c.birth) = 0 := by
    simp [reassoc_of% c.birth_comp s h]
  have h2 : (𝟙 _ - c.death ≫ (c.iso s' h').inv ≫ e s' v) ≫ c.death = 0 := by
    simp [c.comp_death s' h']
  have h3 := congrArg (fun x => (𝟙 _ - c.death ≫ (c.iso s' h').inv ≫ e s' v) ≫ x ≫
    (𝟙 _ - e v s ≫ (c.iso s h).hom ≫ c.birth)) hfg
  simp only [Category.id_comp, Preadditive.add_comp, Preadditive.comp_add, Category.assoc, h1,
    Limits.comp_zero, reassoc_of% h2, Limits.zero_comp, add_zero] at h3
  rw [← sub_eq_zero, ← neg_eq_zero, ← h3]
  simp only [Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp, Category.comp_id,
    Category.assoc]
  abel

end

section One

variable {ι₀ : Type} [Fintype ι₀] [DecidableEq ι₀] [IsEmpty ι₀] {X₀ : (ι₀ → Bool) → C}
  {e₀ : ∀ s s', X₀ s ⟶ X₀ s'} (he₀ : IsCommCube e₀) {v₀ : ι₀ → Bool} (lo₀ : LinearOrder ι₀)
  (so₀ : LinearOrder (ι₀ → Bool)) (shift₀ : ℤ)

/-- **The pattern of the first Reidemeister move.**  If one of the two smoothings of a kink is the
other one with a circle, then the formal complex of the kink is homotopy equivalent to that of the
strand. -/
theorem nonempty_homotopyEquiv_one {X : (Fin 1 → Bool) → C} {e : ∀ s s', X s ⟶ X s'}
    (he : IsCommCube e) {Y : C} {b : Bool} (c : CubeCircle e ![b] Y) (i : X₀ v₀ ≅ Y)
    (lo : LinearOrder (Fin 1)) (so : LinearOrder (Fin 1 → Bool)) :
    Nonempty (HomotopyEquiv (cubeComplex e₀ he₀ lo₀ so₀ shift₀)
      (cubeComplex e he lo so (shift₀ + b.toNat))) := by
  cases b
  · set j := c.iso ![true] (by decide) with hj
    have h := c.neck (s := ![true]) (s' := ![true]) (by decide) (by decide)
    let i' := i ≪≫ j.symm
    let D : CubeRetractBot e (X₀ v₀) :=
      { F := i'.hom ≫
          (e ![true] ![false] - e ![true] ![false] ≫ e ![false] ![true] ≫ j.hom ≫ c.birth)
        G := c.death ≫ j.inv ≫ i'.inv
        k := j.hom ≫ c.birth
        F_comp_edge := by simp [hj]
        F_comp_G := by simp [hj]
        edge_comp_k := by simp [hj, ← h, add_sub_assoc]
        k_comp_edge := by simp [hj] }
    simpa using ⟨D.homotopyEquiv he₀ he lo₀ so₀ shift₀ lo so v₀⟩
  · set j := c.iso ![false] (by decide) with hj
    have h := c.neck (s := ![false]) (s' := ![false]) (by decide) (by decide)
    let i' := i ≪≫ j.symm
    let D : CubeRetractTop e (X₀ v₀) :=
      { F := i'.hom ≫ j.hom ≫ c.birth
        G := (e ![true] ![false] - c.death ≫ j.inv ≫ e ![false] ![true] ≫ e ![true] ![false]) ≫
          i'.inv
        k := c.death ≫ j.inv
        edge_comp_G := by simp [hj]
        F_comp_G := by simp [hj]
        edge_comp_k := by simp [hj]
        k_comp_edge := by
          rw [← h]
          simp [hj]
          abel }
    exact ⟨D.homotopyEquiv he₀ he lo₀ so₀ shift₀ lo so v₀⟩

end One

/-- The part of a cube at some of its vertices has the same circle. -/
def comp {ι κ : Type} [Fintype ι] [Fintype κ] {X : (ι → Bool) → C} {e : ∀ s s', X s ⟶ X s'} {Y : C}
    (g : (κ → Bool) → ι → Bool) {v : κ → Bool} (c : CubeCircle e (g v) Y)
    (hg : ∀ s s', IsCubeEdge s s' → IsCubeEdge (g s) (g s') ∨ IsCubeEdge (g s') (g s)) :
    CubeCircle (X := fun s => X (g s)) (fun s s' => e (g s) (g s')) v Y where
  birth := c.birth
  death := c.death
  iso s h := c.iso (g s) (h.elim (hg v s) fun h => (hg s v h).symm)
  birth_comp s _ := c.birth_comp (g s) _
  comp_death s _ := c.comp_death (g s) _
  birth_death := c.birth_death
  exists_neck := c.exists_neck

/-- The circle in a face of the cube. -/
def face {n : ℕ} {X : (Fin (n + 1) → Bool) → C} {e : ∀ s s', X s ⟶ X s'} {Y : C} {v : Fin n → Bool}
    {b : Bool} (c : CubeCircle e (cubeSnoc v b) Y) : CubeCircle (X := fun s => X (cubeSnoc s b))
      (fun s s' => e (cubeSnoc s b) (cubeSnoc s' b)) v Y :=
  c.comp (fun s => cubeSnoc s b) fun _ _ h => Or.inl ((isCubeEdge_cubeSnoc b).2 h)

section Two

variable {X : (Fin 2 → Bool) → C} {e : ∀ s s', X s ⟶ X s'} (he : IsCommCube e) {W Y : C}

/-- The data of the second Reidemeister move for a circle at the vertex `01`. -/
def retractTwo₀₁ (c : CubeCircle e ![false, true] Y) (i : W ≅ X ![true, false]) :
    CubeRetractTwo e W :=
  .ofCircle₀₁ i (c.death ≫ (c.iso ![false, false] (by decide)).inv)
    ((c.iso ![true, true] (by decide)).hom ≫ c.birth) _ _ rfl rfl (by simp) (by simp) (by simp) (by
      rw [← c.neck (s := ![true, true]) (s' := ![false, false]) (by decide) (by decide)]
      have h := he ![false, false] ![false, true] ![true, false] ![true, true] (by decide)
        (by decide) (by decide) (by decide)
      simp [reassoc_of% h])

/-- The data of the second Reidemeister move for a circle at the vertex `10`. -/
def retractTwo₁₀ (c : CubeCircle e ![true, false] Y) (i : W ≅ X ![false, true]) :
    CubeRetractTwo e W :=
  .ofCircle₁₀ i (c.death ≫ (c.iso ![false, false] (by decide)).inv)
    ((c.iso ![true, true] (by decide)).hom ≫ c.birth) _ _ rfl rfl (by simp) (by simp) (by simp) (by
      rw [← c.neck (s := ![true, true]) (s' := ![false, false]) (by decide) (by decide)]
      have h := he ![false, false] ![true, false] ![false, true] ![true, true] (by decide)
        (by decide) (by decide) (by decide)
      simp [reassoc_of% h])

/-- **The pattern of the second Reidemeister move.**  If one of the smoothings of the two crossings
is its two neighbours with a circle, then the formal complex of the diagram is homotopy equivalent
to the smoothing opposite to it. -/
theorem nonempty_homotopyEquiv_two {ι₀ : Type} [Fintype ι₀] [DecidableEq ι₀] [IsEmpty ι₀]
    {X₀ : (ι₀ → Bool) → C} {e₀ : ∀ s s', X₀ s ⟶ X₀ s'} (he₀ : IsCommCube e₀) {v₀ : ι₀ → Bool}
    (c : CubeCircle e ![true, false] Y) (i : X₀ v₀ ≅ X ![false, true]) (lo₀ : LinearOrder ι₀)
    (so₀ : LinearOrder (ι₀ → Bool)) (shift₀ : ℤ) (lo : LinearOrder (Fin 2))
    (so : LinearOrder (Fin 2 → Bool)) :
    Nonempty (HomotopyEquiv (cubeComplex e₀ he₀ lo₀ so₀ shift₀)
      (cubeComplex e he lo so (shift₀ + 1))) :=
  let ⟨j⟩ := nonempty_cubeComplex_iso e he Fin.instLinearOrder lo so so (shift₀ + 1)
  ⟨((c.retractTwo₁₀ he i).homotopyEquiv he₀ he lo₀ so₀ shift₀ so v₀).trans (HomotopyEquiv.ofIso j)⟩

end Two

section Three

variable {X X' : (Fin 3 → Bool) → C} {e : ∀ s s', X s ⟶ X s'} {e' : ∀ s s', X' s ⟶ X' s'}
  (he : IsCommCube e) (he' : IsCommCube e') {Y Y' : C} (lo lo' : LinearOrder (Fin 3))
  (so so' : LinearOrder (Fin 3 → Bool)) (shift : ℤ)

/-- **The pattern of the third Reidemeister move**, when the circle of the two triangles lies at a
vertex of height one.  The faces where the last coordinate is `1` are isomorphic, and the saddles
from the vertex opposite to the circle in the other faces agree. -/
theorem nonempty_homotopyEquiv_three (c : CubeCircle e (cubeSnoc ![true, false] false) Y)
    (c' : CubeCircle e' (cubeSnoc ![false, true] false) Y')
    (i : X (cubeSnoc ![false, true] false) ≅ X' (cubeSnoc ![true, false] false))
    (β : ∀ t : Fin 2 → Bool, X (cubeSnoc t true) ≅ X' (cubeSnoc t true))
    (hβ : IsCubeHom (X := fun t => X (cubeSnoc t true)) (X' := fun t => X' (cubeSnoc t true))
      (fun t t' => e (cubeSnoc t true) (cubeSnoc t' true))
      (fun t t' => e' (cubeSnoc t true) (cubeSnoc t' true)) (fun t => (β t).hom))
    (h : e (cubeSnoc ![false, true] false) (cubeSnoc ![true, true] false) ≫
        (c.iso (cubeSnoc ![true, true] false) (by decide)).hom ≫
          (c.iso (cubeSnoc ![true, false] true) (by decide)).inv ≫ (β ![true, false]).hom =
      i.hom ≫ e' (cubeSnoc ![true, false] false) (cubeSnoc ![true, false] true))
    (h' : e (cubeSnoc ![false, true] false) (cubeSnoc ![false, true] true) ≫
        (β ![false, true]).hom ≫ (c'.iso (cubeSnoc ![false, true] true) (by decide)).hom ≫
          (c'.iso (cubeSnoc ![true, true] false) (by decide)).inv =
      i.hom ≫ e' (cubeSnoc ![true, false] false) (cubeSnoc ![true, true] false)) :
    Nonempty (HomotopyEquiv (cubeComplex e he lo so shift) (cubeComplex e' he' lo' so' shift)) := by
  refine nonempty_homotopyEquiv_cubeComplex_of_retractTwo he he'
    (c.face.retractTwo₁₀ (he.face false) (Iso.refl _)) (c'.face.retractTwo₀₁ (he'.face false) i)
    β hβ ?_ ?_ lo lo' so so' shift
  · change 𝟙 _ ≫ e _ _ ≫ _ =
      (i.hom ≫ e' _ _ ≫ ((c'.iso (cubeSnoc ![true, true] false) _).hom ≫ c'.birth)) ≫ e' _ _
    simp only [Category.assoc, Category.id_comp]
    rw [← Category.assoc i.hom, ← h', c'.birth_comp _ (by decide)]
    simp
  · refine Eq.trans ?_ h
    change (𝟙 _ ≫ e _ _ ≫ ((c.iso (cubeSnoc ![true, true] false) _).hom ≫ c.birth)) ≫ e _ _ ≫ _ = _
    simp only [Category.assoc, Category.id_comp]
    rw [← Category.assoc c.birth, c.birth_comp]

/-- **The pattern of the third Reidemeister move**, when the circle of the two triangles lies at a
vertex of height two.  The faces where the last coordinate is `0` are isomorphic, and the saddles
to the vertex opposite to the circle in the other faces agree. -/
theorem nonempty_homotopyEquiv_three' (c : CubeCircle e (cubeSnoc ![true, false] true) Y)
    (c' : CubeCircle e' (cubeSnoc ![false, true] true) Y')
    (i : X (cubeSnoc ![false, true] true) ≅ X' (cubeSnoc ![true, false] true))
    (α : ∀ t : Fin 2 → Bool, X (cubeSnoc t false) ≅ X' (cubeSnoc t false))
    (hα : IsCubeHom (X := fun t => X (cubeSnoc t false)) (X' := fun t => X' (cubeSnoc t false))
      (fun t t' => e (cubeSnoc t false) (cubeSnoc t' false))
      (fun t t' => e' (cubeSnoc t false) (cubeSnoc t' false)) (fun t => (α t).hom))
    (h : e (cubeSnoc ![false, false] true) (cubeSnoc ![false, true] true) ≫ i.hom =
      ((c.iso (cubeSnoc ![false, false] true) (by decide)).hom ≫
        (c.iso (cubeSnoc ![true, false] false) (by decide)).inv ≫ (α ![true, false]).hom) ≫
          e' (cubeSnoc ![true, false] false) (cubeSnoc ![true, false] true))
    (h' : e (cubeSnoc ![false, true] false) (cubeSnoc ![false, true] true) ≫ i.hom =
      ((α ![false, true]).hom ≫ (c'.iso (cubeSnoc ![false, true] false) (by decide)).hom ≫
        (c'.iso (cubeSnoc ![false, false] true) (by decide)).inv) ≫
          e' (cubeSnoc ![false, false] true) (cubeSnoc ![true, false] true)) :
    Nonempty (HomotopyEquiv (cubeComplex e he lo so shift) (cubeComplex e' he' lo' so' shift)) := by
  refine nonempty_homotopyEquiv_cubeComplex_of_retractTwo' he he'
    (c.face.retractTwo₁₀ (he.face true) (Iso.refl _)) (c'.face.retractTwo₀₁ (he'.face true) i).neg
    α hα ?_ ?_ lo lo' so so' shift
  · rw [← cancel_mono i.hom]
    change (e _ _ ≫ 𝟙 _) ≫ i.hom = ((α ![false, true]).hom ≫ e' _ _ ≫
      (-(-(((c'.death ≫ (c'.iso (cubeSnoc ![false, false] true) _).inv) ≫ e' _ _) ≫ i.inv)))) ≫
        i.hom
    rw [Category.comp_id, h']
    simp only [Category.assoc, neg_neg, Iso.inv_hom_id, Category.comp_id]
    rw [← Category.assoc (e' _ _) c'.death, c'.comp_death]
  · rw [← cancel_mono i.hom]
    change (e _ _ ≫ (-(((c.death ≫ (c.iso (cubeSnoc ![false, false] true) _).inv) ≫ e _ _) ≫
      𝟙 _))) ≫ i.hom = ((α ![true, false]).hom ≫ e' _ _ ≫ (-i.inv)) ≫ i.hom
    simp only [Category.assoc, Category.comp_id, Preadditive.comp_neg, Preadditive.neg_comp,
      Iso.inv_hom_id]
    rw [← Category.assoc (e _ _) c.death, c.comp_death _ (by decide), h]
    simp

end Three

end CubeCircle

end BarNatan
