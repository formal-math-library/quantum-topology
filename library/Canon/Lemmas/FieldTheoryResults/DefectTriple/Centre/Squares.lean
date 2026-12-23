/-
Squares of arrows under a map, cut into slices.
-/
import Canon.Lemmas.InfinityCat.ColimitSkeleta.Shapes
import Canon.Lemmas.InfinityCat.CommaFinal
import Mathlib.AlgebraicTopology.SimplicialSet.Degenerate

/-!
# Squares of arrows

For a map `F : C ⟶ D` a square on `Δ[k] ⊗ Δ[k]` consists of arrows out of values of `F` whose
starts come from the first variable and whose targets come from the second.  The squares form a
simplicial set with a map to the arrows by the diagonal.  It is the union of the cells
`Δ[m] ⊗ cells F τ`, with `cells F τ` the slice under `F ∘ τ`: the diagonal form of the mapping
simplex of the slices (compare Lurie, *Higher topos theory*, 3.2.2).

## Main definitions and results

* `FieldTheoryResults.DefectTriple.Squares.squares F`, `Squares.diag`, `Squares.target`.
* `FieldTheoryResults.DefectTriple.Squares.cell`, `Squares.skeleton`, with `cellSquare_mem_skeleton_iff` and
  `eq_of_cellSquare_eq`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat

noncomputable section

namespace FieldTheoryResults.DefectTriple.Squares

variable {C D Y Y' Y'' : SSet.{u}} (F : C ⟶ D)

/-- Maps of standard simplices compose as the morphisms of the simplex category. -/
theorem map_comp_map {a b c : SimplexCategory} (f : a ⟶ b) (g : b ⟶ c) :
    SSet.stdSimplex.{u}.map f ≫ SSet.stdSimplex.map g = SSet.stdSimplex.map (f ≫ g) :=
  (SSet.stdSimplex.{u}.map_comp f g).symm

/-- Arrows with the starts on the first and the targets on the second variable. -/
@[ext]
structure Square (Y : SSet.{u}) : Type u where
  /-- The starts. -/
  start : Y ⟶ C
  /-- The arrows. -/
  cylinder : (Y ⊗ Y) ⊗ Δ[1] ⟶ D
  /-- The targets. -/
  target : Y ⟶ D
  /-- The arrows begin at the values of the starts. -/
  ι₀_cylinder : ι₀ ≫ cylinder = fst Y Y ≫ start ≫ F
  /-- The arrows end at the targets. -/
  ι₁_cylinder : ι₁ ≫ cylinder = snd Y Y ≫ target

variable {F}

/-- Restriction of a square along a map of both variables. -/
@[simps]
def Square.comp (s : Square F Y) (f : Y' ⟶ Y) : Square F Y' where
  start := f ≫ s.start
  cylinder := (f ⊗ₘ f) ▷ Δ[1] ≫ s.cylinder
  target := f ≫ s.target
  ι₀_cylinder := by rw [ι₀_comp_assoc, s.ι₀_cylinder, tensorHom_fst_assoc, Category.assoc]
  ι₁_cylinder := by rw [ι₁_comp_assoc, s.ι₁_cylinder, tensorHom_snd_assoc]

theorem Square.comp_comp (s : Square F Y) (f : Y' ⟶ Y) (g : Y'' ⟶ Y') :
    (s.comp f).comp g = s.comp (g ≫ f) :=
  Square.ext (Category.assoc _ _ _).symm
    (by simp [← comp_whiskerRight_assoc]) (Category.assoc _ _ _).symm

theorem Square.comp_id (s : Square F Y) : s.comp (𝟙 Y) = s :=
  Square.ext (Category.id_comp _) (by simp) (Category.id_comp _)

/-- The arrows on the diagonal of a square. -/
def Square.arrow (s : Square F Y) : Y ⟶ arrowsFrom F :=
  arrowsFrom.mk s.start (CartesianMonoidalCategory.lift (𝟙 Y) (𝟙 Y) ▷ Δ[1] ≫ s.cylinder)
    (by rw [ι₀_comp_assoc, s.ι₀_cylinder, lift_fst_assoc, Category.id_comp])

theorem Square.arrow_π (s : Square F Y) : s.arrow ≫ arrowsFrom.π F = s.target := by
  rw [← arrowsFrom.ι₁_homotopy, arrow, arrowsFrom.homotopy_mk, ι₁_comp_assoc, s.ι₁_cylinder,
    lift_snd_assoc, Category.id_comp]

theorem Square.comp_arrow (s : Square F Y) (f : Y' ⟶ Y) : f ≫ s.arrow = (s.comp f).arrow := by
  refine arrowsFrom.hom_ext ?_ ?_
  · simp [arrow, arrowsFrom.mk_base]
  · rw [arrowsFrom.homotopy_comp, arrow, arrow, arrowsFrom.homotopy_mk, arrowsFrom.homotopy_mk,
      ← comp_whiskerRight_assoc, comp_lift, Category.comp_id, comp_cylinder,
      ← comp_whiskerRight_assoc, lift_map, Category.id_comp]

variable (F) in
/-- The simplicial set of squares. -/
def squares : SSet.{u} where
  obj k := Square F (SSet.stdSimplex.obj k.unop)
  map θ := ↾fun s => s.comp (SSet.stdSimplex.map θ.unop)
  map_id k := ConcreteCategory.hom_ext _ _ fun s =>
    (congrArg s.comp (SSet.stdSimplex.map_id k.unop)).trans s.comp_id
  map_comp θ φ := ConcreteCategory.hom_ext _ _ fun s =>
    (congrArg s.comp (SSet.stdSimplex.{u}.map_comp φ.unop θ.unop)).trans (s.comp_comp _ _).symm

variable (F) in
/-- The targets of squares. -/
def target : squares F ⟶ D where
  app _ := ↾fun s => SSet.yonedaEquiv s.target
  naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun s =>
    (yonedaEquiv_naturality θ.unop s.target).symm

variable (F) in
/-- The diagonal arrows of squares. -/
def diag : squares F ⟶ arrowsFrom F where
  app _ := ↾fun s => SSet.yonedaEquiv s.arrow
  naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun s =>
    (congrArg SSet.yonedaEquiv (s.comp_arrow _).symm).trans
      (yonedaEquiv_naturality θ.unop s.arrow).symm

theorem diag_π : diag F ≫ arrowsFrom.π F = target F :=
  SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun s =>
    (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv s.arrow_π)

/-! ### Cells -/

variable {m n : ℕ}

variable (F) in
/-- The squares with given starts: the slice under their values. -/
abbrev cells (τ : (Δ[n] : SSet.{u}) ⟶ C) : SSet.{u} :=
  altSlice (τ ≫ F)

variable (F) in
/-- Restriction of cells along a map of the starts. -/
def cellsMap (g : (Δ[m] : SSet.{u}) ⟶ Δ[n]) {τ : (Δ[n] : SSet.{u}) ⟶ C}
    {τ' : (Δ[m] : SSet.{u}) ⟶ C} (h : g ≫ τ = τ') : cells F τ ⟶ cells F τ' :=
  altSlice.restrictTo g (by rw [← h, Category.assoc])

theorem cellsMap_app (g : (Δ[m] : SSet.{u}) ⟶ Δ[n]) {τ : (Δ[n] : SSet.{u}) ⟶ C}
    {τ' : (Δ[m] : SSet.{u}) ⟶ C} (h : g ≫ τ = τ') {k : SimplexCategoryᵒᵖ}
    (c : (cells F τ).obj k) :
    ((cellsMap F g h).app k c).1 = ((g ▷ _) ▷ Δ[1] ≫ c.1.1, c.1.2) := by
  have key : ∀ {q : (Δ[m] : SSet.{u}) ⟶ D} (hq : g ≫ τ ≫ F = q),
      ((altSlice.restrictTo g hq).app k c).1 = ((g ▷ _) ▷ Δ[1] ≫ c.1.1, c.1.2) := by
    rintro _ rfl
    simp only [altSlice.restrictTo, eqToHom_refl, Category.comp_id]
    rfl
  exact key _

/-- Restrictions of cells compose. -/
theorem cellsMap_cellsMap {l : ℕ} (g : (Δ[m] : SSet.{u}) ⟶ Δ[n]) (g' : (Δ[l] : SSet.{u}) ⟶ Δ[m])
    {g'' : (Δ[l] : SSet.{u}) ⟶ Δ[n]} (e : g' ≫ g = g'') {τ : (Δ[n] : SSet.{u}) ⟶ C}
    {τ' : (Δ[m] : SSet.{u}) ⟶ C} {τ'' : (Δ[l] : SSet.{u}) ⟶ C} (h : g ≫ τ = τ')
    (h' : g' ≫ τ' = τ'') (h'' : g'' ≫ τ = τ'') {k : SimplexCategoryᵒᵖ}
    (c : (cells F τ).obj k) :
    (cellsMap F g' h').app k ((cellsMap F g h).app k c) = (cellsMap F g'' h'').app k c := by
  subst e
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (altSlice.restrictTo_comp g g' _
    (by rw [← h', Category.assoc] : g' ≫ τ' ≫ F = τ'' ≫ F)) k) c

/-- The square of a point of a simplex and a cell over it. -/
def cellSquare (τ : (Δ[n] : SSet.{u}) ⟶ C) {k : SimplexCategoryᵒᵖ}
    (f : SSet.stdSimplex.obj k.unop ⟶ (Δ[n] : SSet.{u})) (c : (cells F τ).obj k) :
    Square F (SSet.stdSimplex.obj k.unop) where
  start := f ≫ τ
  cylinder := (f ▷ _) ▷ Δ[1] ≫ c.1.1
  target := c.1.2
  ι₀_cylinder := by rw [ι₀_comp_assoc, c.2.1, whiskerRight_fst_assoc, Category.assoc]
  ι₁_cylinder := by rw [ι₁_comp_assoc, c.2.2, whiskerRight_snd_assoc]

theorem cellSquare_comp_cellsMap (g : (Δ[m] : SSet.{u}) ⟶ Δ[n]) {τ : (Δ[n] : SSet.{u}) ⟶ C}
    {τ' : (Δ[m] : SSet.{u}) ⟶ C} (h : g ≫ τ = τ') {k : SimplexCategoryᵒᵖ}
    (f : SSet.stdSimplex.obj k.unop ⟶ (Δ[m] : SSet.{u})) (c : (cells F τ).obj k) :
    cellSquare τ' f ((cellsMap F g h).app k c) = cellSquare τ (f ≫ g) c := by
  have hc := cellsMap_app g h c
  refine Square.ext ?_ ?_ ?_
  · exact (congrArg (f ≫ ·) h.symm).trans (Category.assoc _ _ _).symm
  · change (f ▷ _) ▷ Δ[1] ≫ _ = ((f ≫ g) ▷ _) ▷ Δ[1] ≫ c.1.1
    refine (congrArg ((f ▷ _) ▷ Δ[1] ≫ ·) (congrArg Prod.fst hc)).trans ?_
    exact (by rw [comp_whiskerRight, comp_whiskerRight_assoc])
  · exact congrArg Prod.snd hc

/-- Cell squares restrict along both variables. -/
theorem cellSquare_map {τ : (Δ[n] : SSet.{u}) ⟶ C} {k l : SimplexCategoryᵒᵖ} (θ : k ⟶ l)
    (f : SSet.stdSimplex.obj k.unop ⟶ (Δ[n] : SSet.{u})) (c : (cells F τ).obj k) :
    cellSquare τ (SSet.stdSimplex.map θ.unop ≫ f) ((cells F τ).map θ c) =
      (cellSquare τ f c).comp (SSet.stdSimplex.map θ.unop) := by
  refine Square.ext (Category.assoc _ _ _) ?_ rfl
  ext d ⟨⟨a, b⟩, t⟩
  rfl

/-- The cell over a simplex of the starts. -/
def cell (τ : (Δ[n] : SSet.{u}) ⟶ C) : (Δ[n] : SSet.{u}) ⊗ cells F τ ⟶ squares F where
  app _ := ↾fun x => cellSquare τ (SSet.yonedaEquiv.symm x.1) x.2
  naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun x =>
    (congrArg (fun f => cellSquare τ f ((cells F τ).map θ x.2))
      (SSet.yonedaEquiv_symm_naturality_left θ.unop x.1).symm).trans
      (cellSquare_map θ (SSet.yonedaEquiv.symm x.1) x.2)

theorem whiskerRight_cell (g : (Δ[m] : SSet.{u}) ⟶ Δ[n]) {τ : (Δ[n] : SSet.{u}) ⟶ C}
    {τ' : (Δ[m] : SSet.{u}) ⟶ C} (h : g ≫ τ = τ') :
    (Δ[m] : SSet.{u}) ◁ cellsMap F g h ≫ cell τ' = g ▷ _ ≫ cell τ := by
  ext k ⟨a, c⟩
  refine (cellSquare_comp_cellsMap g h _ c).trans ?_
  rw [SSet.yonedaEquiv_symm_comp]
  rfl

theorem cell_target (τ : (Δ[n] : SSet.{u}) ⟶ C) :
    cell τ ≫ target F = snd _ _ ≫ altSlice.forget (τ ≫ F) :=
  rfl

/-- Every square is in a cell. -/
theorem exists_cell_eq {k : ℕ} (s : (squares F) _⦋k⦌) :
    ∃ (τ : (Δ[k] : SSet.{u}) ⟶ C) (c : (cells F τ) _⦋k⦌),
      cellSquare τ (𝟙 _) c = s := by
  refine ⟨s.start, ⟨(s.cylinder, s.target), s.ι₀_cylinder, s.ι₁_cylinder⟩,
    Square.ext (Category.id_comp _) ?_ rfl⟩
  simp [cellSquare]

/-! ### The skeleton -/

variable (F) in
/-- The squares in cells of dimension below `n`. -/
def skeleton (n : ℕ) : (squares F).Subcomplex where
  obj k := {s | ∃ m, m < n ∧ ∃ (τ : (Δ[m] : SSet.{u}) ⟶ C)
    (f : SSet.stdSimplex.obj k.unop ⟶ (Δ[m] : SSet.{u})) (c : (cells F τ).obj k),
      cellSquare τ f c = s}
  map θ _ := fun ⟨m, hm, τ, f, c, h⟩ =>
    ⟨m, hm, τ, _, _, (cellSquare_map θ f c).trans (congrArg (fun s => Square.comp s _) h)⟩

theorem cellSquare_mem_skeleton (hmn : m < n) (τ : (Δ[m] : SSet.{u}) ⟶ C)
    {k : SimplexCategoryᵒᵖ} (f : SSet.stdSimplex.obj k.unop ⟶ (Δ[m] : SSet.{u}))
    (c : (cells F τ).obj k) : cellSquare τ f c ∈ (skeleton F n).obj k :=
  ⟨m, hmn, τ, f, c, rfl⟩

theorem mem_skeleton {k : ℕ} (s : (squares F) _⦋k⦌) : s ∈ (skeleton F (k + 1)).obj _ := by
  obtain ⟨τ, c, rfl⟩ := exists_cell_eq s
  exact cellSquare_mem_skeleton k.lt_succ_self τ _ c

theorem skeleton_mono {n' : ℕ} (h : n ≤ n') : skeleton F n ≤ skeleton F n' := by
  exact fun k s ⟨m, hm, τ, f, c, e⟩ => ⟨m, hm.trans_le h, τ, f, c, e⟩

variable (F) in
/-- The cells that come from lower simplices of starts. -/
def lowerCells (τ : (Δ[n] : SSet.{u}) ⟶ C) : (cells F τ).Subcomplex where
  obj k := {c | ∃ m, m < n ∧ ∃ (g : (Δ[n] : SSet.{u}) ⟶ Δ[m]) (τ' : (Δ[m] : SSet.{u}) ⟶ C)
    (h : g ≫ τ' = τ) (c' : (cells F τ').obj k), (cellsMap F g h).app k c' = c}
  map θ _ := fun ⟨m, hm, g, τ', h, c', e⟩ =>
    ⟨m, hm, g, τ', h, _,
      (NatTrans.naturality_apply (cellsMap F g h) θ c').trans (congrArg _ e)⟩

/-- A map of simplices that is not onto misses a face. -/
theorem exists_eq_comp_δ {k : ℕ} (f : (Δ[k] : SSet.{u}) ⟶ Δ[n + 1])
    (hf : SSet.yonedaEquiv f ∈ (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj _) :
    ∃ (j : Fin (n + 2)) (g : (Δ[k] : SSet.{u}) ⟶ Δ[n]), f = g ≫ SSet.stdSimplex.δ j := by
  obtain ⟨j, hj⟩ := (mem_boundary_iff_notMem_range _).1 hf
  obtain ⟨θ, rfl⟩ := SSet.stdSimplex.map_surjective f
  rw [SSet.yonedaEquiv_map] at hj
  obtain ⟨θ', hθ'⟩ : ∃ θ' : ⦋k⦌ ⟶ ⦋n⦌, θ = θ' ≫ SimplexCategory.δ j :=
    SimplexCategory.eq_comp_δ_of_not_surjective' θ j fun x h => hj ⟨x, h⟩
  exact ⟨j, SSet.stdSimplex.map θ', (congrArg _ hθ').trans (map_comp_map _ _).symm⟩

/-- An endomorphism of a simplex onto it is the identity. -/
theorem eq_id_of_notMem_boundary (f : (Δ[n] : SSet.{u}) ⟶ Δ[n])
    (hf : SSet.yonedaEquiv f ∉ (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).obj _) : f = 𝟙 _ := by
  obtain ⟨θ, rfl⟩ := SSet.stdSimplex.map_surjective f
  rw [SSet.yonedaEquiv_map] at hf
  have : Epi θ := SimplexCategory.epi_iff_surjective.2 fun j => by
    by_contra h
    exact hf ((mem_boundary_iff_notMem_range _).2 ⟨j, fun ⟨i, hi⟩ => h ⟨i, hi⟩⟩)
  rw [SimplexCategory.eq_id_of_epi θ]
  exact SSet.stdSimplex.map_id _

/-- A map onto a simplex has sections through every point. -/
theorem exists_section {k : ℕ} (f : (Δ[k] : SSet.{u}) ⟶ Δ[n])
    (hf : SSet.yonedaEquiv f ∉ (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).obj _) :
    (∃ β, β ≫ f = 𝟙 _) ∧ ∀ f' : (Δ[k] : SSet.{u}) ⟶ Δ[n],
      (∀ β, β ≫ f = 𝟙 _ → β ≫ f' = 𝟙 _) → f' = f := by
  obtain ⟨θ, rfl⟩ := SSet.stdSimplex.map_surjective f
  rw [SSet.yonedaEquiv_map] at hf
  have hθ : Function.Surjective θ.toOrderHom := fun j => by
    by_contra h
    exact hf ((mem_boundary_iff_notMem_range _).2 ⟨j, fun ⟨i, hi⟩ => h ⟨i, hi⟩⟩)
  have key : ∀ x, ∃ β : ⦋n⦌ ⟶ ⦋k⦌, β ≫ θ = 𝟙 _ ∧
      β.toOrderHom (θ.toOrderHom x) = x := fun x => by
    choose b hb using hθ
    let b' : Fin (n + 1) → Fin (k + 1) := fun y => if y = θ.toOrderHom x then x else b y
    have hb' : ∀ y, θ.toOrderHom (b' y) = y := fun y => by
      dsimp [b']
      split_ifs with h
      · exact h.symm
      · exact hb y
    refine ⟨SimplexCategory.Hom.mk ⟨b', fun y z hyz => ?_⟩, ?_, if_pos rfl⟩
    · by_contra! h
      have h' := θ.toOrderHom.monotone h.le
      rw [hb', hb'] at h'
      exact h.ne (congrArg b' (le_antisymm h' hyz))
    · ext y : 3
      exact hb' y
  refine ⟨⟨SSet.stdSimplex.map (key 0).choose, by
    rw [map_comp_map, (key 0).choose_spec.1]
    exact SSet.stdSimplex.map_id _⟩, fun f' hf' => ?_⟩
  obtain ⟨θ', rfl⟩ := SSet.stdSimplex.map_surjective f'
  refine congrArg _ ?_
  ext x : 3
  obtain ⟨β, hβ, hβx⟩ := key x
  have h := hf' (SSet.stdSimplex.map β)
    (by
    rw [map_comp_map, hβ]
    exact SSet.stdSimplex.map_id _)
  rw [map_comp_map] at h
  have h' := SimplexCategory.congr_toOrderHom_apply (SSet.stdSimplex.map_injective
    (h.trans (SSet.stdSimplex.map_id _).symm))
    (θ.toOrderHom x)
  simpa [hβx] using h'

/-- Cancelling a section of the second coordinate map of an equality of squares. -/
theorem exists_cellsMap_eq {k : ℕ} {τ : (Δ[n] : SSet.{u}) ⟶ C} {τ' : (Δ[m] : SSet.{u}) ⟶ C}
    {f : (Δ[k] : SSet.{u}) ⟶ Δ[n]} {f' : (Δ[k] : SSet.{u}) ⟶ Δ[m]} {c : (cells F τ) _⦋k⦌}
    {c' : (cells F τ') _⦋k⦌} (h : cellSquare τ f c = cellSquare τ' f' c')
    (β : (Δ[n] : SSet.{u}) ⟶ Δ[k]) (hβ : β ≫ f = 𝟙 _) :
    ∃ hg : (β ≫ f') ≫ τ' = τ, (cellsMap F (β ≫ f') hg).app _ c' = c := by
  have h₁ : f ≫ τ = f' ≫ τ' := congrArg Square.start h
  have h₂ : (f ▷ _) ▷ Δ[1] ≫ c.1.1 = (f' ▷ _) ▷ Δ[1] ≫ c'.1.1 := congrArg Square.cylinder h
  refine ⟨by rw [Category.assoc, ← h₁, reassoc_of% hβ], ?_⟩
  refine Subtype.ext ((cellsMap_app _ _ c').trans (Prod.ext ?_ (congrArg Square.target h).symm))
  change ((β ≫ f') ▷ _) ▷ Δ[1] ≫ c'.1.1 = c.1.1
  rw [comp_whiskerRight, comp_whiskerRight_assoc, ← h₂, ← comp_whiskerRight_assoc,
    ← comp_whiskerRight, hβ, id_whiskerRight, id_whiskerRight, Category.id_comp]

/-- The cells of dimension `n` meet lower cells over the boundary and in the lower cells. -/
theorem cellSquare_mem_skeleton_iff {k : ℕ} (τ : (Δ[n] : SSet.{u}) ⟶ C)
    (f : (Δ[k] : SSet.{u}) ⟶ Δ[n]) (c : (cells F τ) _⦋k⦌) :
    cellSquare τ f c ∈ (skeleton F n).obj _ ↔
      SSet.yonedaEquiv f ∈ (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).obj _ ∨
        c ∈ (lowerCells F τ).obj _ := by
  constructor
  · intro hs
    refine or_iff_not_imp_left.2 fun hf => ?_
    obtain ⟨m, hm, τ', f', c', hx⟩ := hs
    obtain ⟨⟨β, hβ⟩, -⟩ := exists_section f hf
    obtain ⟨hg, hc⟩ := exists_cellsMap_eq hx.symm β hβ
    exact ⟨m, hm, _, τ', hg, c', hc⟩
  · rintro (hf | ⟨m, hm, g, τ', h, c', e⟩)
    · obtain _ | n := n
      · simp [boundary_zero] at hf
      · obtain ⟨j, g, rfl⟩ := exists_eq_comp_δ f hf
        rw [← cellSquare_comp_cellsMap _ rfl]
        exact cellSquare_mem_skeleton n.lt_succ_self _ _ _
    · rw [← e, cellSquare_comp_cellsMap]
      exact cellSquare_mem_skeleton hm _ _ _

/-- Outside the lower cells the cells of one dimension are disjoint. -/
theorem eq_of_cellSquare_eq {k : ℕ} {τ τ' : (Δ[n] : SSet.{u}) ⟶ C}
    {f f' : (Δ[k] : SSet.{u}) ⟶ Δ[n]} {c : (cells F τ) _⦋k⦌} {c' : (cells F τ') _⦋k⦌}
    (h : cellSquare τ f c = cellSquare τ' f' c')
    (hs : cellSquare τ f c ∉ (skeleton F n).obj _) :
    ∃ hτ : τ = τ', f = f' ∧ hτ ▸ c = c' := by
  rw [cellSquare_mem_skeleton_iff, not_or] at hs
  obtain ⟨⟨β₀, hβ₀⟩, huniq⟩ := exists_section f hs.1
  obtain rfl : f' = f := huniq f' fun β hβ => by
    refine eq_id_of_notMem_boundary _ fun hb => ?_
    obtain ⟨hg, hc⟩ := exists_cellsMap_eq h β hβ
    obtain _ | n := n
    · simp [boundary_zero] at hb
    · obtain ⟨j, g, hj⟩ := exists_eq_comp_δ _ hb
      refine hs.2 ⟨n, n.lt_succ_self, g, _, (by rw [← Category.assoc, ← hj, hg]),
        (cellsMap F (SSet.stdSimplex.δ j) rfl).app _ c', ?_⟩
      exact (cellsMap_cellsMap _ g hj.symm rfl _ hg c').trans hc
  obtain ⟨hg, hc⟩ := exists_cellsMap_eq h β₀ hβ₀
  rw [hβ₀] at hg
  obtain rfl : τ' = τ := by simpa using hg
  refine ⟨rfl, rfl, ?_⟩
  rw [← hc]
  refine Subtype.ext ?_
  rw [cellsMap_app]
  simp [hβ₀]

end FieldTheoryResults.DefectTriple.Squares

end
