import Canon.CobordismProgram.Wall.Proofs.Planar.AlignedHeights
import Canon.CobordismProgram.Wall.Proofs.Planar.ChainModels
import Canon.CobordismProgram.Wall.Proofs.Planar.CombinedFamilies
import Canon.Lemmas.CobordismProgram.DiscreteFibres
import Canon.Other.Proofs.HigherCategory.Bordism.Point

/-!
# Sheets with rising walls are chains

At each index the sheets with rising walls map to the chains with a label or none by a weak
equivalence.  In the fibre over a chain with a label the sheets over finitely many simplices are
straightened to the standard sheets of a family of heights, and any two such families with that
chain are joined; in the fibre over nothing only the grid is left, and it moves linearly.

## Main results

* `CobordismProgram.Walls.Planar.HeightFamily.eqvGen_joined_of_hasChain`.
* `CobordismProgram.Walls.Planar.isWeakEquivalence_sheetsToChains_app`.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Set Canon
  Canon.Bordism HigherCat
open CobordismLow (Opens.fieldBord Local.Index)
open CobordismProgram.Excision (IsAdmissible)
open CobordismProgram.Chains (Chain chainsDiagram)

noncomputable section

namespace CobordismProgram.Walls.Planar

open CobordismLow

variable {q : (Fin 2 → SimplexCategory)ᵒᵖ} {d : Local.Index 2} {a : SimplexCategory}

namespace HeightFamily

/-- Joined families, also along chains of joins, read as the same chain. -/
theorem HasChain.of_eqvGen {S : SSet.{0}} {D E : HeightFamily q S} {c : Chain q}
    (hD : D.HasChain c) (h : Relation.EqvGen Joined D E) : E.HasChain c := by
  have key : ∀ {L : SimplexCategoryᵒᵖ} (z : S.obj L), (D.value z).chain = (E.value z).chain := by
    clear hD
    induction h with
    | rel _ _ h => exact h.chain_eq
    | refl _ => exact fun _ ↦ rfl
    | symm _ _ _ ih => exact fun z ↦ (ih z).symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact fun z ↦ (ih₁ z).trans (ih₂ z)
  intro L z
  exact (key z).symm.trans (hD z)

/-- **Two families over finitely many simplices with one chain are joined**: both are made regular,
the one is aligned with the other by changes of times, and then they are combined linearly. -/
theorem eqvGen_joined_of_hasChain {S : SSet.{0}} [S.Finite] {D E : HeightFamily q S}
    {c : Chain q} (hD : D.HasChain c) (hE : E.HasChain c) :
    Relation.EqvGen Joined D E := by
  obtain ⟨D₁, hD₁, hD₁r⟩ := exists_joined_isRegular D
  obtain ⟨E₁, hE₁, hE₁r⟩ := exists_joined_isRegular E
  obtain ⟨D₂, hD₂, h₂⟩ :=
    exists_joined_aligned D₁ E₁ hD₁r hE₁r (hD.of_eqvGen hD₁) (hE.of_eqvGen hE₁)
  refine .trans _ _ _ hD₁ (.trans _ _ _ hD₂ (.trans _ _ _
    (eqvGen_joined_of_mid_eq (fun z ↦ (h₂ z).1) hE₁r (fun z i j s ↦ ((h₂ z).2.1 i j s).symm)
      fun z s t ht ↦ (h₂ z).2.2 s t ?_) (.symm _ _ hE₁)))
  rwa [(h₂ z).2.1, (h₂ z).2.1] at ht

end HeightFamily

/-- The height one everywhere. -/
def BoundedHeight.flat (I : IntervalGrid (fun i ↦ (q.unop i).len) a.len) : BoundedHeight q a where
  grid := I
  height _ := 1
  isSheetHeight :=
    { smooth := IsSmoothAlongFibres.of_contDiff (g := fun _ : Fin 2 → ℝ ↦ (1 : ℝ)) contDiff_const
      rises := fun _ _ h ↦ absurd h one_ne_zero
      cut₀ := fun _ _ _ _ h ↦ absurd h one_ne_zero
      cut₁ := fun _ _ _ _ h ↦ absurd h one_ne_zero }
  isBounded := Bornology.isBounded_singleton.subset (image_subset_iff.2 fun _ _ ↦ rfl)

/-- The standard sheet of a bounded height reads as its chain with the label. -/
theorem sheetElement_bordism_data {m : ℕ} (X : BoundedHeight q a) (β : Option (Fin m)) :
    sheetElement (X.data β).bordism = β.map (·, X.chain) :=
  sheetElement_bordism _ X.isSheetHeight (fun _ _ _ ↦ by simp [BoundedHeight.data, standardData,
    axisPoint]) _

/-- A sheet reading as a chain with a label has that label, and its height has that chain. -/
theorem sheetLabel_eq_of_sheetElement {m : ℕ}
    {σ : StructuredFamily (fieldStructure (frameType 2 2)) m (fun i ↦ (q.unop i).len) a}
    {β : Fin m} {c : Chain q} (h : sheetElement σ = some (β, c)) :
    sheetLabel σ = some β ∧
      ∀ hF : IsSheetHeight σ.family.intervals (sheetHeight σ),
        readHeight hF (stdSimplex.vertex 0) = c := by
  unfold sheetElement at h
  split at h
  · obtain ⟨γ, hγ, e⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨rfl, hc⟩ := Prod.ext_iff.1 e
    exact ⟨hγ, fun _ ↦ hc⟩
  · exact (Option.some_ne_none _ h.symm).elim

/-- A sheet without a label is that of its grid with the height one. -/
theorem eq_bordism_data_flat {m : ℕ}
    {σ : StructuredFamily (fieldStructure (frameType 2 2)) m (fun i ↦ (q.unop i).len) a}
    (h : IsSheet σ) (hl : sheetLabel σ = none) :
    ((BoundedHeight.flat σ.family.intervals).data none).bordism = σ := by
  refine Eq.trans (GraphData.bordism_ext _ (E := unitData h) rfl hl.symm fun _ _ hs ↦ ?_)
    (h.bordism_data _ _)
  simp [BoundedHeight.data, standardData] at hs

section Families

variable {L L' : SimplexCategoryᵒᵖ}

/-- A sheet with a rising wall as a family of bordisms with frames. -/
abbrev sheetOf (x : (risingSheets.toDiagram.obj d).obj L) :
    StructuredFamily (fieldStructure (frameType 2 2)) d.1 (fun i ↦ (d.2.unop i).len) L.unop :=
  Subtype.val x

/-- The height of a labelled sheet with a rising wall, with its grid. -/
def sheetBoundedHeight (x : (risingSheets.toDiagram.obj d).obj L)
    (hl : (sheetLabel (sheetOf x)).isSome) : BoundedHeight d.2 L.unop where
  grid := (sheetOf x).family.intervals
  height := sheetHeight (sheetOf x)
  isSheetHeight := isSheetHeight_sheetHeight x.2.2 (isSheet_of_mem_risingSheets x.2) hl
  isBounded := (isSmoothAlongFibres_sheetHeight (isSheet_of_mem_risingSheets x.2)).2

/-- The height is natural. -/
theorem same_sheetBoundedHeight (f : L ⟶ L') (x : (risingSheets.toDiagram.obj d).obj L)
    (hl : (sheetLabel (sheetOf x)).isSome) (y : (risingSheets.toDiagram.obj d).obj L')
    (hy : y = (risingSheets.toDiagram.obj d).map f x) (hl' : (sheetLabel (sheetOf y)).isSome) :
    ((sheetBoundedHeight x hl).pull f.unop).Same (sheetBoundedHeight y hl') := by
  subst hy
  exact ⟨rfl, (sheetHeight_reindex (isSheet_of_mem_risingSheets x.2) hl f.unop).symm⟩

/-- A labelled sheet straightened by an amount at each parameter. -/
def straightenSheet (x : (risingSheets.toDiagram.obj d).obj L)
    (hl : (sheetLabel (sheetOf x)).isSome)
    (u : C(TopologicalSimplex L.unop.len, unitInterval)) :
    (risingSheets.toDiagram.obj d).obj L :=
  ⟨(straightenData x.2.2 (isSheet_of_mem_risingSheets x.2) hl u).bordism,
    mem_risingSheets_bordism (isRisingData_straightenData _ _ _ u)⟩

/-- Straightening is natural. -/
theorem map_straightenSheet (f : L ⟶ L') (x : (risingSheets.toDiagram.obj d).obj L)
    (hl : (sheetLabel (sheetOf x)).isSome)
    (u : C(TopologicalSimplex L.unop.len, unitInterval))
    (y : (risingSheets.toDiagram.obj d).obj L')
    (hy : y = (risingSheets.toDiagram.obj d).map f x) (hl' : (sheetLabel (sheetOf y)).isSome) :
    (risingSheets.toDiagram.obj d).map f (straightenSheet x hl u) =
      straightenSheet y hl' (u.comp (TopologicalSimplex.map f.unop)) := by
  subst hy
  exact Subtype.ext (reindex_straightenData x.2.2 (isSheet_of_mem_risingSheets x.2) hl u f.unop
    ((risingSheets.toDiagram.obj d).map f x).2.2
    (isSheet_of_mem_risingSheets ((risingSheets.toDiagram.obj d).map f x).2) hl')

variable {S : SSet.{0}} (s : S ⟶ risingSheets.toDiagram.obj d) {β : Fin d.1} {c : Chain d.2}

/-- Sheets with one label and chain are homotopic to the standard sheets of a family with that
chain. -/
theorem exists_homotopy_toSheets
    (hs : ∀ {L : SimplexCategoryᵒᵖ} (z : S.obj L),
      sheetElement (q := d.2) (sheetOf (s.app L z)) = some (β, c)) :
    ∃ D : HeightFamily d.2 S,
      D.HasChain c ∧ Nonempty (SSet.Homotopy s (D.toSheets (some β))) := by
  have hl : ∀ {L : SimplexCategoryᵒᵖ} (z : S.obj L),
      (sheetLabel (sheetOf (s.app L z))).isSome := fun z ↦ by
    simp [(sheetLabel_eq_of_sheetElement (hs z)).1]
  refine ⟨⟨fun z ↦ sheetBoundedHeight _ (hl z), fun f z ↦
      same_sheetBoundedHeight f _ (hl z) _ (NatTrans.naturality_apply s f z) _⟩,
    fun z ↦ (sheetLabel_eq_of_sheetElement (hs z)).2 _, ?_⟩
  refine ⟨SSet.RelativeMorphism.Homotopy.mk
    { app := fun L ↦ ↾fun x ↦ straightenSheet _ (hl x.1) (edgeParam x.2)
      naturality := fun L L' f ↦ ConcreteCategory.hom_ext _ _ fun x ↦ by
        change straightenSheet _ (hl (S.map f x.1)) (edgeParam ((Δ[1] : SSet.{0}).map f x.2)) =
          (risingSheets.toDiagram.obj d).map f (straightenSheet _ (hl x.1) (edgeParam x.2))
        rw [edgeParam_map]
        exact (map_straightenSheet f _ (hl x.1) _ _ (NatTrans.naturality_apply s f x.1) _).symm }
    (SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun z ↦ Subtype.ext
      (bordism_straightenData_zero _ _ _ fun t ↦ edgeParam_ι₀ z t))
    (SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun z ↦ Subtype.ext ?_)
    (by ext k ⟨⟨x, hx⟩, _⟩; exact False.elim hx)⟩
  refine (bordism_straightenData_one _ _ (hl z) fun t ↦ edgeParam_ι₁ z t).trans ?_
  exact GraphData.bordism_ext _ rfl (sheetLabel_eq_of_sheetElement (hs z)).1
    fun _ _ _ ↦ ⟨rfl, rfl⟩

/-- Sheets without a label are those of a family of grids with the height one. -/
theorem exists_toSheets_none
    (hs : ∀ {L : SimplexCategoryᵒᵖ} (z : S.obj L),
      sheetElement (q := d.2) (sheetOf (s.app L z)) = none) :
    ∃ D : HeightFamily d.2 S, D.toSheets none = s ∧
      ∀ {L : SimplexCategoryᵒᵖ} (z : S.obj L),
        D.value z = BoundedHeight.flat (sheetOf (s.app L z)).family.intervals := by
  have hl : ∀ {L : SimplexCategoryᵒᵖ} (z : S.obj L),
      sheetLabel (sheetOf (s.app L z)) = none := fun z ↦ by
    by_contra h
    have hσ := (s.app _ z).2
    exact h (Option.map_eq_none_iff.1 ((sheetElement_eq (σ := sheetOf (s.app _ z))
      (isSheetHeight_sheetHeight hσ.2 (isSheet_of_mem_risingSheets hσ)
        (Option.isSome_iff_ne_none.2 h)) (stdSimplex.vertex 0)).symm.trans (hs z)))
  refine ⟨⟨fun z ↦ BoundedHeight.flat (sheetOf (s.app _ z)).family.intervals, fun f z ↦
    ⟨by rw [NatTrans.naturality_apply s f z]; rfl, fun _ _ ↦ rfl⟩⟩,
    SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun z ↦ Subtype.ext
      (eq_bordism_data_flat (isSheet_of_mem_risingSheets (s.app L z).2) (hl z)),
    fun _ ↦ rfl⟩

end Families

/-- Moving the grids linearly joins families of grids with the height one. -/
theorem joined_flat {S : SSet.{0}} {D E : HeightFamily q S}
    (hD : ∀ {L : SimplexCategoryᵒᵖ} (z : S.obj L),
      D.value z = BoundedHeight.flat (D.value z).grid)
    (hE : ∀ {L : SimplexCategoryᵒᵖ} (z : S.obj L),
      E.value z = BoundedHeight.flat (E.value z).grid) :
    D.Joined E := by
  refine ⟨⟨fun x ↦ BoundedHeight.flat
    ((D.value x.1).grid.combine (E.value x.1).grid (edgeParam x.2)),
    fun f x ↦ ⟨?_, fun _ _ ↦ rfl⟩⟩, fun z ↦ ⟨?_, ?_⟩, fun z ↦ ⟨?_, ?_⟩⟩
  · change ((D.value x.1).grid.combine (E.value x.1).grid (edgeParam x.2)).reindex
      (fun _ ↦ OrderHom.id) f.unop = (D.value (S.map f x.1)).grid.combine
        (E.value (S.map f x.1)).grid (edgeParam ((Δ[1] : SSet.{0}).map f x.2))
    rw [← (D.same_map f x.1).grid_eq, ← (E.same_map f x.1).grid_eq, edgeParam_map]
    rfl
  · exact combine_eq_of_eq_zero _ _ fun s ↦ edgeParam_ι₀ z s
  · rw [hD z]
    exact fun _ _ ↦ rfl
  · exact combine_eq_of_eq_one _ _ fun s ↦ edgeParam_ι₁ z s
  · rw [hE z]
    exact fun _ _ ↦ rfl

/-- In each fibre of the reading every finite family of sheets is null homotopic. -/
theorem exists_nullhomotopy_sheets (i : Chains.Element d) (S : SSet.{0}) [S.Finite]
    (s : S ⟶ risingSheets.toDiagram.obj d)
    (hs : ∀ {L : SimplexCategoryᵒᵖ} (z : S.obj L),
      sheetElement (q := d.2) (sheetOf (s.app L z)) = i) :
    ∃ (v : (risingSheets.toDiagram.obj d) _⦋0⦌)
      (H : S ⊗ Δ[1] ⟶ risingSheets.toDiagram.obj d),
      sheetElement (q := d.2) (sheetOf v) = i ∧ SSet.ι₀ ≫ H = s ∧
        SSet.ι₁ ≫ H = SSet.const v := by
  have : SSet.KanComplex (risingSheets.toDiagram.obj d) := kanComplex_risingSheets d
  suffices h : ∃ (D : HeightFamily d.2 S) (X : BoundedHeight d.2 ⦋0⦌) (β : Option (Fin d.1)),
      Nonempty (SSet.Homotopy s (D.toSheets β)) ∧
        Relation.EqvGen HeightFamily.Joined D (HeightFamily.const S X) ∧
          β.map (·, X.chain) = i by
    obtain ⟨D, X, β, h₁, h₂, hi⟩ := h
    obtain ⟨H⟩ := SSet.KanHomotopy.homotopy_trans h₁ (HeightFamily.nonempty_homotopy h₂ β)
    exact ⟨_, H.h, (sheetElement_bordism_data X β).trans hi, H.h₀,
      H.h₁.trans (HeightFamily.toSheets_const S X β)⟩
  obtain _ | ⟨β, c⟩ := i
  · obtain ⟨D, hD, hflat⟩ := exists_toSheets_none s hs
    refine ⟨D, BoundedHeight.flat (unitGrid _ _), none,
      hD ▸ ⟨SSet.RelativeMorphism.Homotopy.refl _⟩, .rel _ _ (joined_flat (fun z ↦ ?_)
        fun z ↦ rfl), rfl⟩
    rw [hflat z]
    rfl
  · obtain ⟨D, hDc, hD⟩ := exists_homotopy_toSheets s hs
    obtain ⟨I, F, hF, hb, hc⟩ := exists_sheetHeight d.2 c
    let X : BoundedHeight d.2 ⦋0⦌ := ⟨I, F, hF, hb⟩
    have hX : X.chain = c := hc _
    exact ⟨D, X, some β, hD, HeightFamily.eqvGen_joined_of_hasChain hDc
      fun _ ↦ (BoundedHeight.chain_pull X _).trans hX, by simp [hX]⟩

/-- **Sheets with rising walls are chains with a label or none**, levelwise. -/
theorem isWeakEquivalence_sheetsToChains_app (d : Local.Index 2) :
    SSet.IsWeakEquivalence (sheetsToChains.app d) := by
  have : SSet.KanComplex (risingSheets.toDiagram.obj d) := kanComplex_risingSheets d
  refine isWeakEquivalence_of_nullhomotopic_fibres (I := Chains.Element d)
    (sheetsToChains.app d) fun i S _ s hz ↦ exists_nullhomotopy_sheets i S s fun {L} z ↦ ?_
  exact (discrete_app_map (s ≫ sheetsToChains.app d)
    (SimplexCategory.const ⦋0⦌ L.unop 0).op z).symm.trans (hz _)

end CobordismProgram.Walls.Planar
