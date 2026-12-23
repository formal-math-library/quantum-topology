import Canon.AlgebraicTopology.Spectrum.SModule.Homology
import Canon.Lemmas.CellRounds.Basic

/-!
# The skeleta of a module with one cell

Over any smash structure and any S-algebra `R`, let `Y` be obtained from an initial `R`-module `X`
by attaching one cone on a sphere module of dimension `q`.

* `ComplementaryLemmas.SkeletalFiltration.oneCell`: this is a CW structure of `Y`, whose skeleta are `X`
  below dimension `q + 1` and `Y` from there on, with the attaching step between them.
* `ComplementaryLemmas.SkeletalFiltration.step`: the filtration `⋯ = X = X ⟶ Y = Y = ⋯` of `Y`, with
  `exists_iso_of_lt` and `exists_iso_of_le`.
-/

universe w v u

open CategoryTheory Limits HomotopicalAlgebra CoordinateFree

noncomputable section

namespace ComplementaryLemmas.SkeletalFiltration

section Step

variable {C : Type u} [Category.{v} C] {X Y : C}

/-- The degrees below `d` and the degrees from `d` on. -/
def stage (d : ℤ) : ℤ →o Fin 2 where
  toFun n := if n < d then 0 else 1
  monotone' m n h := by
    dsimp only
    split_ifs
    · exact le_rfl
    · exact Fin.zero_le _
    · omega
    · exact le_rfl

theorem stage_of_lt {d n : ℤ} (h : n < d) : stage d n = 0 := if_pos h

theorem stage_of_le {d n : ℤ} (h : d ≤ n) : stage d n = 1 := if_neg h.not_gt

/-- The filtration `⋯ = X = X ⟶ Y = Y = ⋯` whose one step, from degree `d - 1` to degree `d`, is the
map `i`. -/
def step (d : ℤ) (i : X ⟶ Y) : ℤ ⥤ C :=
  (stage d).monotone.functor ⋙ ComposableArrows.mk₁ i

/-- The filtration `⋯ = X = X ⟶ Y = Y = ⋯` maps to `Y`. -/
def stepIncl (d : ℤ) (i : X ⟶ Y) : step d i ⟶ (Functor.const ℤ).obj Y where
  app n := (ComposableArrows.mk₁ i).map (homOfLE (Fin.le_last (stage d n)))
  naturality _ n h := ((ComposableArrows.mk₁ i).map_comp ((stage d).monotone.functor.map h)
    (homOfLE (Fin.le_last (stage d n)))).symm.trans (Category.comp_id _).symm

/-- Below degree `d` the filtration is `X`, mapped to `Y` by `i`. -/
theorem exists_iso_of_lt {d n : ℤ} (h : n < d) (i : X ⟶ Y) :
    ∃ e : X ≅ (step d i).obj n, e.hom ≫ (stepIncl d i).app n = i := by
  have key (k : Fin 2) (hk : k = 0) : ∃ e : X ≅ (ComposableArrows.mk₁ i).obj k,
      e.hom ≫ (ComposableArrows.mk₁ i).map (homOfLE (Fin.le_last k)) = i := by
    subst hk
    exact ⟨Iso.refl X, Category.id_comp i⟩
  exact key _ (stage_of_lt h)

/-- From degree `d` on the filtration is `Y`, mapped to `Y` by the identity. -/
theorem exists_iso_of_le {d n : ℤ} (h : d ≤ n) (i : X ⟶ Y) :
    ∃ e : Y ≅ (step d i).obj n, e.hom ≫ (stepIncl d i).app n = 𝟙 Y := by
  have key (k : Fin 2) (hk : k = 1) : ∃ e : Y ≅ (ComposableArrows.mk₁ i).obj k,
      e.hom ≫ (ComposableArrows.mk₁ i).map (homOfLE (Fin.le_last k)) = 𝟙 Y := by
    subst hk
    exact ⟨Iso.refl Y, Category.id_comp (𝟙 Y)⟩
  exact key _ (stage_of_le h)

end Step

section Complex

variable {C : Type u} [Category.{v} C] {A B X Y I : C} {b : A ⟶ B} {g : A ⟶ X} {i f : X ⟶ Y}
  {c : B ⟶ Y}

/-- The complex with one cell, of dimension `d`, which is attached along a pushout square. -/
def oneCellComplex (hI : IsInitial I) (h : IsPushout g b i c) (d : ℤ) (hf : i = f) :
    RelativeCellComplex.{w} (fun (_ : ℕ) (_ : ℤ) => b) f :=
  let e : RelativeCellComplex.{w} (fun (_ : ℕ) (_ : ℤ) => b) (i ≫ 𝟙 Y) :=
    CellRounds.cons (CellRounds.refl _ hI Y) (CellRounds.attachOne (g := fun _ : ℤ => b) d h)
  { F := e.F
    isoBot := e.isoBot
    isWellOrderContinuous := e.isWellOrderContinuous
    incl := e.incl
    isColimit := e.isColimit
    fac := e.fac.trans ((Category.comp_id i).trans hf)
    attachCells := e.attachCells }

/-- The cell of the complex with one cell. -/
def theCell (hI : IsInitial I) (h : IsPushout g b i c) (d : ℤ) (hf : i = f) :
    (oneCellComplex.{w} hI h d hf).Cells :=
  ⟨0, not_isMax 0, PUnit.unit⟩

theorem eq_theCell (hI : IsInitial I) (h : IsPushout g b i c) (d : ℤ) (hf : i = f)
    (γ : (oneCellComplex.{w} hI h d hf).Cells) : γ = theCell hI h d hf := by
  obtain ⟨_ | j, hj, k⟩ := γ
  · rfl
  · exact k.elim

end Complex

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {𝕃 : Monad (Spectrum.{u, v} (IndexingSet.univ : IndexingSet U))} {L : LSmashStructure 𝕃}
  {R : L.SAlgebra}

open LSmashStructure.SAlgebra

section Subcomplex

variable {S D : ℤ → R.Mod} {i : ∀ n, S n ⟶ D n} {X M : R.Mod} {f : X ⟶ M}
  (c : RelCellStructure.{w} i f)

/-- The subcomplex of all cells. -/
def allCells : c.Subcomplex where
  obj := M
  base := f
  str := c
  ι := 𝟙 M
  base_ι := Category.comp_id f
  cellMap := Function.Embedding.refl _
  cellMap_j _ := rfl
  cellMap_i _ := rfl
  cell_ι _ := (Category.comp_id _).trans (Category.id_comp _).symm

/-- The subcomplex without cells. -/
def noCells (hX : IsInitial X) : c.Subcomplex where
  obj := X
  base := 𝟙 X
  str := CellRounds.refl i hX X
  ι := f
  base_ι := Category.id_comp f
  cellMap := ⟨fun γ => (γ.k : PEmpty).elim, fun γ => (γ.k : PEmpty).elim⟩
  cellMap_j γ := (γ.k : PEmpty).elim
  cellMap_i γ := (γ.k : PEmpty).elim
  cell_ι γ := (γ.k : PEmpty).elim

end Subcomplex

variable {X Y : R.Mod} (hX : IsInitial X) (a : Σ q : ℤ, Σ S : IntSphereSpectrum.{u, v}
    (IndexingSet.univ : IndexingSet U) q, SmashWithSpace.{u, 0, v} S.spectrum (1 : unitInterval))
  {g : L.freeRModule R a.2.1.spectrum ⟶ X} {i : X ⟶ Y} {c : L.freeRModule R a.2.2.spectrum ⟶ Y}
  (h : IsPushout g (L.sphereCell R a) i c)

/-- The skeleta of a module `Y` with one cell, the cone on a sphere module of dimension `a.1`: they
are the initial module `X` below dimension `a.1 + 1`, and `Y` from there on. -/
def oneCell : SkeletalFiltration Y where
  zero := X
  isInitial := hX
  sphere _ := L.freeRModule R a.2.1.spectrum
  disc _ := L.freeRModule R a.2.2.spectrum
  boundary _ := L.sphereCell R a
  cells := oneCellComplex hX h (a.1 + 1) (hX.hom_ext i (hX.to Y))
  exists_sphereCell γ := by
    obtain rfl := eq_theCell _ _ _ _ γ
    exact ⟨a, rfl, ⟨Iso.refl _⟩⟩
  isCW γ := by
    obtain rfl := eq_theCell _ _ _ _ γ
    refine ⟨noCells _ hX, fun δ => (δ.k : PEmpty).elim, g, ?_⟩
    change g ≫ hX.to Y = 𝟙 _ ≫ ((g ≫ 𝟙 X) ≫ 𝟙 X) ≫ i ≫ 𝟙 Y
    simp [hX.hom_ext i (hX.to Y)]
  skeleton := step (a.1 + 1) i
  incl := stepIncl (a.1 + 1) i
  exists_isSkeleton n := by
    rcases lt_or_ge n (a.1 + 1) with hn | hn
    · obtain ⟨e, he⟩ := exists_iso_of_lt hn i
      refine ⟨noCells _ hX, fun γ => ⟨?_, fun h => ?_⟩, e, he.trans (hX.hom_ext _ _)⟩
      · rintro ⟨δ, -⟩
        exact (δ.k : PEmpty).elim
      · obtain rfl := eq_theCell _ _ _ _ γ
        exact absurd h hn.not_ge
    · obtain ⟨e, he⟩ := exists_iso_of_le hn i
      refine ⟨allCells _, fun γ => ⟨fun _ => ?_, fun _ => ⟨γ, rfl⟩⟩, e, he⟩
      obtain rfl := eq_theCell _ _ _ _ γ
      exact hn

theorem oneCell_skeleton : (oneCell hX a h).skeleton = step (a.1 + 1) i := rfl

theorem oneCell_incl : (oneCell hX a h).incl = stepIncl (a.1 + 1) i := rfl

include hX h in
/-- A module with one cell, the cone on a sphere module of dimension `a.1`, has a CW structure whose
skeleta are initial below dimension `a.1 + 1` and the whole module from there on. -/
theorem exists_isInitial_skeleton : ∃ F : SkeletalFiltration Y,
    (∀ n < a.1 + 1, Nonempty (IsInitial (F.skeleton.obj n))) ∧
      ∀ n, a.1 + 1 ≤ n → IsIso (F.incl.app n) := by
  refine ⟨oneCell hX a h, fun n hn => ?_, fun n hn => ?_⟩
  · obtain ⟨e, -⟩ := exists_iso_of_lt hn i
    exact ⟨hX.ofIso e⟩
  · obtain ⟨e, he⟩ := exists_iso_of_le hn i
    have h' : (stepIncl (a.1 + 1) i).app n = e.inv :=
      ((Iso.eq_inv_comp e).2 he).trans (Category.comp_id _)
    change IsIso ((stepIncl (a.1 + 1) i).app n)
    rw [h']
    exact e.isIso_inv

end ComplementaryLemmas.SkeletalFiltration
