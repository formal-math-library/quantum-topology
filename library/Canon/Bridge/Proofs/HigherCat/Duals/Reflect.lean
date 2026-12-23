import Canon.Lemmas.HigherCat.AdjunctionReflection

/-!
# Adjoints along levelwise weak equivalences

Having for every 1-morphism 4-simplices presenting adjunctions with that 1-morphism, up to a path,
as the left and as the right adjoint is invariant under levelwise weak homotopy equivalences of
bisimplicial spaces with Kan levels; it implies that all adjoints exist.

## Main results

* `HigherCat.Bridge.admitsAdjointCells_iff_of_isWeakEquivalence`: invariance.
* `HigherCat.Bridge.hasDualCells_iff_of_isWeakEquivalence`,
  `HigherCat.Bridge.HasDualCells.hasDuals`: the same for duals of a `Γ`-object.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits

namespace HigherCat

namespace Bridge

section Cells

variable {Y Y' : SimplicialObject (SimplicialObject SSet.{u})} (φ : Y ⟶ Y')

variable (Y) in
/-- The 1-morphism `f` is, up to a path, the left adjoint of an adjunction presented by a
4-simplex and the right adjoint of another. -/
def HasAdjointCells (f : ((Y _⦋1⦌) _⦋0⦌) _⦋0⦌) : Prop :=
  (∃ ω, AdmitsAdjoints.IsAdjunctionCell Y ω ∧ SSet.π₀.mk (edgeOf Y ω 1 2) = SSet.π₀.mk f) ∧
    ∃ ω, AdmitsAdjoints.IsAdjunctionCell Y ω ∧ SSet.π₀.mk (edgeOf Y ω 2 3) = SSet.π₀.mk f

variable (Y) in
/-- Every 1-morphism is, up to paths, a left and a right adjoint. -/
def AdmitsAdjointCells : Prop :=
  ∀ f, HasAdjointCells Y f

/-- The property of a 1-morphism only depends on its path component. -/
theorem HasAdjointCells.congr {f g : ((Y _⦋1⦌) _⦋0⦌) _⦋0⦌} (e : SSet.π₀.mk f = SSet.π₀.mk g)
    (h : HasAdjointCells Y f) : HasAdjointCells Y g :=
  ⟨h.1.imp fun _ hω => ⟨hω.1, hω.2.trans e⟩, h.2.imp fun _ hω => ⟨hω.1, hω.2.trans e⟩⟩

/-- The component of an edge of the image of a simplex. -/
theorem π₀_mk_edgeOf_map {n : ℕ} (ω : ((Y _⦋n⦌) _⦋0⦌) _⦋0⦌) (a b : Fin (n + 1)) :
    SSet.π₀.mk (edgeOf Y' (((φ.app (op ⦋n⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) ω) a b) =
      SSet.mapπ₀ ((φ.app (op ⦋1⦌)).app (op ⦋0⦌)) (SSet.π₀.mk (edgeOf Y ω a b)) := by
  rw [edgeOf_map, SSet.mapπ₀_mk]

/-- Maps of bisimplicial spaces carry the property to the image. -/
theorem HasAdjointCells.map {f : ((Y _⦋1⦌) _⦋0⦌) _⦋0⦌} (h : HasAdjointCells Y f) :
    HasAdjointCells Y' (((φ.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) f) := by
  constructor
  · obtain ⟨ω, hω, e⟩ := h.1
    exact ⟨_, UnitCounitCell.map φ hω,
      by rw [π₀_mk_edgeOf_map, e, SSet.mapπ₀_mk]⟩
  · obtain ⟨ω, hω, e⟩ := h.2
    exact ⟨_, UnitCounitCell.map φ hω,
      by rw [π₀_mk_edgeOf_map, e, SSet.mapπ₀_mk]⟩

variable (hY : ∀ a b, SSet.KanComplex ((Y.obj a).obj b))
  (hY' : ∀ a b, SSet.KanComplex ((Y'.obj a).obj b))
  (hφ : ∀ a b, IsWeakEquivalence ((φ.app a).app b))

include hY hY' hφ in
/-- Levelwise weak equivalences reflect having adjoints up to paths. -/
theorem HasAdjointCells.of_map {f : ((Y _⦋1⦌) _⦋0⦌) _⦋0⦌}
    (h : HasAdjointCells Y' (((φ.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) f)) :
    HasAdjointCells Y f := by
  have key : ∀ {a b : Fin 5} {ω' : ((Y' _⦋4⦌) _⦋0⦌) _⦋0⦌},
      AdmitsAdjoints.IsAdjunctionCell Y' ω' →
      SSet.π₀.mk (edgeOf Y' ω' a b) =
        SSet.π₀.mk (((φ.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) f) →
      ∃ ω, AdmitsAdjoints.IsAdjunctionCell Y ω ∧
        SSet.π₀.mk (edgeOf Y ω a b) = SSet.π₀.mk f := by
    intro a b ω' hω' e
    obtain ⟨c, hc⟩ := (hφ (op ⦋4⦌) (op ⦋0⦌)).bijective_mapπ₀.2 (SSet.π₀.mk ω')
    obtain ⟨ω, rfl⟩ := SSet.π₀.mk_surjective c
    rw [SSet.mapπ₀_mk] at hc
    refine ⟨ω, AdmitsAdjoints.IsAdjunctionCell.of_map φ hY hY' hφ
      (isAdjunctionCell_of_π₀_eq hY' hc.symm hω'), ?_⟩
    refine (hφ (op ⦋1⦌) (op ⦋0⦌)).bijective_mapπ₀.1 ?_
    rw [← π₀_mk_edgeOf_map, SSet.mapπ₀_mk, ← e]
    refine ((SSet.mapπ₀_mk _ _).symm.trans (congrArg (SSet.mapπ₀
      ((Y'.map (SimplexCategory.mkOfLe a (a ⊔ b) le_sup_left).op).app (op ⦋0⦌))) hc)).trans ?_
    exact SSet.mapπ₀_mk _ _
  obtain ⟨⟨ω₁, h₁, e₁⟩, ⟨ω₂, h₂, e₂⟩⟩ := h
  exact ⟨key h₁ e₁, key h₂ e₂⟩

include hY hY' hφ in
/-- Having adjoints up to paths is invariant under levelwise weak equivalences. -/
theorem admitsAdjointCells_iff_of_isWeakEquivalence :
    AdmitsAdjointCells Y ↔ AdmitsAdjointCells Y' := by
  refine ⟨fun h f => ?_, fun h f => ?_⟩
  · obtain ⟨c, hc⟩ := (hφ (op ⦋1⦌) (op ⦋0⦌)).bijective_mapπ₀.2 (SSet.π₀.mk f)
    obtain ⟨g, rfl⟩ := SSet.π₀.mk_surjective c
    rw [SSet.mapπ₀_mk] at hc
    exact ((h g).map φ).congr hc
  · exact .of_map φ hY hY' hφ (h _)

/-- A path between two 1-morphisms gives an invertible 2-morphism between them. -/
theorem exists_isIso_of_π₀_eq {X : SimplicialObject SSet.{u}} [SSet.KanComplex (X _⦋0⦌)]
    {x y : (X _⦋0⦌) _⦋0⦌} (h : SSet.π₀.mk x = SSet.π₀.mk y) :
    ∃ e : HoArrow X, e.IsIso ∧ e.src = x ∧ e.tgt = y := by
  obtain ⟨γ⟩ := nonempty_edge_of_π₀_mk_eq (X _⦋0⦌) h
  obtain ⟨f, g, t, t', h₁, h₂, h₃, h₄, h₅, h₆⟩ := exists_inverse_arrows_of_edge X γ
  exact ⟨⟨x, y, SSet.π₀.mk f⟩,
    ⟨⟨⟨y, x, SSet.π₀.mk g⟩, x, y, x, _, _, _,
        ⟨t, congrArg _ h₁, congrArg _ h₂, congrArg _ h₃⟩, rfl, rfl, rfl⟩,
      ⟨⟨y, x, SSet.π₀.mk g⟩, y, x, y, _, _, _,
        ⟨t', congrArg _ h₄, congrArg _ h₅, h₆.elim SSet.π₀.sound⟩, rfl, rfl, rfl⟩⟩, rfl, rfl⟩

/-- A 1-morphism with adjoints up to paths has a left and a right adjoint. -/
theorem HasAdjointCells.exists_isAdjointPair [SSet.KanComplex ((Y _⦋1⦌) _⦋0⦌)]
    {f : ((Y _⦋1⦌) _⦋0⦌) _⦋0⦌} (h : HasAdjointCells Y f) :
    (∃ l, AdmitsAdjoints.IsAdjointPair Y l f) ∧ ∃ r, AdmitsAdjoints.IsAdjointPair Y f r := by
  obtain ⟨⟨ω, hω, e⟩, ⟨ω', hω', e'⟩⟩ := h
  exact ⟨⟨edgeOf Y ω' 1 2, ω', hω', ⟨HoArrow.id _, HoArrow.isIso_id _, rfl, rfl⟩,
      exists_isIso_of_π₀_eq e'.symm⟩,
    ⟨edgeOf Y ω 2 3, ω, hω, exists_isIso_of_π₀_eq e.symm,
      ⟨HoArrow.id _, HoArrow.isIso_id _, rfl, rfl⟩⟩⟩

end Cells

section NUple

variable {N : ℕ}

/-- The map of bisimplicial spaces of cells induced by a map of n-uple simplicial spaces. -/
def cellsMap (j : ℕ) {X X' : NUpleSimplicialSpace.{u} N} (F : X ⟶ X') :
    X.cells j ⟶ X'.cells j :=
  Functor.curry.map (Functor.whiskerLeft _ (Functor.whiskerLeft (cellIndexFunctor j N).op F))

/-- An n-uple simplicial space with adjoints up to paths in a dimension admits adjoints there. -/
theorem AdmitsAdjointCells.admitsAdjoints {j : ℕ} {X : NUpleSimplicialSpace.{u} N}
    (hX : ∀ k, SSet.KanComplex (X.obj k)) (h : AdmitsAdjointCells (X.cells j)) :
    AdmitsAdjoints j X := fun f => by
  have : SSet.KanComplex (((X.cells j) _⦋1⦌) _⦋0⦌) := hX _
  exact (h f).exists_isAdjointPair

/-- Having adjoints up to paths in a dimension is invariant under levelwise weak equivalences. -/
theorem admitsAdjointCells_cells_iff (j : ℕ) {X X' : NUpleSimplicialSpace.{u} N} (F : X ⟶ X')
    (hX : ∀ k, SSet.KanComplex (X.obj k)) (hX' : ∀ k, SSet.KanComplex (X'.obj k))
    (hF : ∀ k, IsWeakEquivalence (F.app k)) :
    AdmitsAdjointCells (X.cells j) ↔ AdmitsAdjointCells (X'.cells j) :=
  admitsAdjointCells_iff_of_isWeakEquivalence (cellsMap j F) (fun _ _ => hX _) (fun _ _ => hX' _)
    (fun _ _ => hF _)

end NUple

section Gamma

variable {n : ℕ}

/-- Duals of objects and adjoints of cells of a `Γ`-object, up to paths. -/
def HasDualCells (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) : Prop :=
  AdmitsAdjointCells ((deloopingSpace A).cells 1) ∧
    ∀ j, 0 < j → j < n → AdmitsAdjointCells ((A.obj (1 : ℕ)).cells j)

/-- Duals up to paths are duals. -/
theorem HasDualCells.hasDuals {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    (hA : ∀ m k, SSet.KanComplex ((A.obj m).obj k)) (h : HasDualCells A) : HasDuals A :=
  ⟨AdmitsAdjointCells.admitsAdjoints (fun _ => hA _ _) h.1,
    fun j hj hjn => AdmitsAdjointCells.admitsAdjoints (hA _) (h.2 j hj hjn)⟩

/-- Duals up to paths are invariant under levelwise weak equivalences of `Γ`-objects with Kan
levels. -/
theorem hasDualCells_iff_of_isWeakEquivalence {A A' : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    (F : A ⟶ A') (hA : ∀ m k, SSet.KanComplex ((A.obj m).obj k))
    (hA' : ∀ m k, SSet.KanComplex ((A'.obj m).obj k))
    (hF : ∀ m k, IsWeakEquivalence ((F.app m).app k)) :
    HasDualCells A ↔ HasDualCells A' :=
  and_congr
    (admitsAdjointCells_cells_iff 1 ((deloopingSpaceFunctor n).map F) (fun _ => hA _ _)
      (fun _ => hA' _ _) (fun _ => hF _ _))
    (forall₃_congr fun j _ _ =>
      admitsAdjointCells_cells_iff j (F.app (1 : ℕ)) (hA _) (hA' _) (hF _))

end Gamma

end Bridge

end HigherCat
