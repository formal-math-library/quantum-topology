import Canon.CobordismProgram.Wall.Proofs.Base.Two.OffWallPairing

/-!
# Pairings of rising curves from their lists

A pairing given by a curve and its ends goes to universal pairings, on a side of the wall, when
its framed curves have no compact piece, the curve crosses its first level upwards at one name
and downwards at another, and the second point is the upward one.

## Main definitions

* `CobordismProgram.Walls.pairingOf`: the map out of the diagram of a pairing given by a curve and
  its ends.

## Main results

* `CobordismProgram.Walls.exists_names`: a renaming carrying the two names of a pairing to others.
* `CobordismProgram.Walls.isUniversalPairing_of_crossingFamily`: on a side these pairings go to
  universal pairings.
-/

open CategoryTheory Limits Simplicial Opposite Set HigherCat Canon.Bordism
open CobordismLow (Local.Sub Local.model)
open CobordismLow.Opens (fieldBord value)
open CobordismLow.DimensionOne (Diagram Index.mk dualBase baseToList toListBord openBord openBordι
  framesFieldIso foldTwo endArrow pairingEnds pairingAttach
  crossingFamily contBord corepAt)
open CobordismLow.DimensionOne.Lists (Name Family upAt downAt capFamily posName negName familyVertex
  renameLists)
open CobordismLow.Slices (elementMap corepMap_elementMap)
open Canon (mapSpace)

noncomputable section

namespace CobordismProgram.Walls

section General

variable {F : Diagram}

/-- Maps out of the diagram of a pairing are determined by the curve and its ends. -/
theorem dualBase_hom_ext {f g : dualBase ⟶ F} (ha : dualBase.arrow ≫ f = dualBase.arrow ≫ g)
    (hp : dualBase.points ≫ f = dualBase.points ≫ g)
    (hu : dualBase.unit ≫ f = dualBase.unit ≫ g) : f = g :=
  pushout.hom_ext ha (coprod.hom_ext
    ((Category.assoc _ _ _).symm.trans (hp.trans (Category.assoc _ _ _)))
    ((Category.assoc _ _ _).symm.trans (hu.trans (Category.assoc _ _ _))))

variable (T : (F.obj (Index.mk 1 1)) _⦋0⦌) (P : (F.obj (Index.mk 2 0)) _⦋0⦌)
  (U : (F.obj (Index.mk 0 0)) _⦋0⦌)
  (hs : (F.map (endArrow 1)).app _ T = (F.map foldTwo).app _ P)
  (ht : (F.map (endArrow 0)).app _ T = (F.map CobordismLow.DimensionOne.unitArrow).app _ U)

/-- **The pairing given by a curve and its ends.** -/
def pairingOf : dualBase ⟶ F :=
  pushout.desc (elementMap T) (coprod.desc (elementMap P) (elementMap U))
    (coprod.hom_ext
      (by simp only [pairingEnds, pairingAttach, coprod.inl_desc_assoc, coprod.inl_map_assoc,
            coprod.inl_desc]
          rw [corepMap_elementMap, corepMap_elementMap, hs])
      (by simp only [pairingEnds, pairingAttach, coprod.inr_desc_assoc, coprod.inr_map_assoc,
            coprod.inr_desc]
          rw [corepMap_elementMap, corepMap_elementMap, ht]))

/-- Its curve. -/
theorem arrow_pairingOf : dualBase.arrow ≫ pairingOf T P U hs ht = elementMap T :=
  pushout.inl_desc _ _ _

/-- Its points. -/
theorem points_pairingOf : dualBase.points ≫ pairingOf T P U hs ht = elementMap P :=
  (Category.assoc _ _ _).trans
    ((congrArg (coprod.inl ≫ ·) (pushout.inr_desc _ _ _)).trans (coprod.inl_desc _ _))

/-- Its unit. -/
theorem unit_pairingOf : dualBase.unit ≫ pairingOf T P U hs ht = elementMap U :=
  (Category.assoc _ _ _).trans
    ((congrArg (coprod.inr ≫ ·) (pushout.inr_desc _ _ _)).trans (coprod.inr_desc _ _))

end General

/-- **A renaming carrying the two names of a pairing to any other two.** -/
theorem exists_names {a b : Name} (h : a ≠ b) :
    ∃ e : Name ≃ Name, e posName = a ∧ e negName = b := by
  classical
  refine ⟨(Equiv.swap posName a).trans (Equiv.swap (Equiv.swap posName a negName) b), ?_,
    Equiv.swap_apply_left _ _⟩
  simp only [Equiv.trans_apply, Equiv.swap_apply_left]
  refine Equiv.swap_apply_of_ne_of_ne (fun e ↦ CobordismLow.DimensionOne.Lists.posName_ne_negName
    ((Equiv.swap posName a).injective ((Equiv.swap_apply_left _ _).trans e))) h

/-- The framing of a bordism with a field of one vector. -/
theorem exists_framing {d : CobordismLow.DimensionOne.Index} {L : SimplexCategoryᵒᵖ}
    (y : ((fieldBord (frameType 1 1)).obj d).obj L) :
    ∃ φ : Framing y.family.total, (framesFieldIso.inv.app d).app L y = ⟨y.family, φ⟩ ∧
      ∀ p, φ.vec p = value (D := frameType 1 1) y p := by
  obtain ⟨σ, hσ⟩ : ∃ σ, (framesFieldIso.hom.app d).app L σ = y :=
    ⟨_, congrArg (fun t : CobordismLow.DimensionOne.fieldBord (frameType 1 1) ⟶
      CobordismLow.DimensionOne.fieldBord (frameType 1 1) ↦ (t.app d).app L y)
        framesFieldIso.inv_hom_id⟩
  have hinv : (framesFieldIso.inv.app d).app L y = σ :=
    hσ ▸ congrArg (fun t : contBord ⟶ contBord ↦ (t.app d).app L σ) framesFieldIso.hom_inv_id
  obtain ⟨F, φ⟩ := σ
  obtain rfl : F = y.family := congrArg Sigma.fst hσ
  exact ⟨φ, hinv, fun p ↦ StructuredFamily.value_congr hσ p.2 p.2⟩

/-- **A pairing whose curve and ends go to open bordisms goes to a pairing of these.** -/
theorem exists_pairingOf_openBordι {F : Diagram} (Φ : F ⟶ contBord) {T P U} (hs ht)
    (σ : (openBord.obj (Index.mk 1 1)) _⦋0⦌) (π : (openBord.obj (Index.mk 2 0)) _⦋0⦌)
    (υ : (openBord.obj (Index.mk 0 0)) _⦋0⦌) (hσ : (Φ.app _).app _ T = σ.1)
    (hπ : (Φ.app _).app _ P = π.1) (hυ : (Φ.app _).app _ U = υ.1) :
    ∃ hs' ht', pairingOf (F := F) T P U hs ht ≫ Φ =
      pairingOf σ π υ hs' ht' ≫ openBordι := by
  have nat : ∀ {d d' : CobordismLow.DimensionOne.Index} (u : d ⟶ d') (x : (F.obj d) _⦋0⦌),
      (Φ.app d').app _ ((F.map u).app _ x) = (contBord.map u).app _ ((Φ.app d).app _ x) :=
    fun u x ↦ ConcreteCategory.congr_hom (NatTrans.congr_app (Φ.naturality u) _) x
  refine ⟨Subtype.ext ?_, Subtype.ext ?_, ?_⟩
  · show (contBord.map _).app _ σ.1 = (contBord.map _).app _ π.1
    rw [← hσ, ← hπ, ← nat, ← nat, hs]
  · show (contBord.map _).app _ σ.1 = (contBord.map _).app _ υ.1
    rw [← hσ, ← hυ, ← nat, ← nat, ht]
  have key : ∀ {d} {f : CobordismLow.Local.corep d ⟶ dualBase} {x : (F.obj d) _⦋0⦌}
      {y : (openBord.obj d) _⦋0⦌} {g : dualBase ⟶ F} {g' : dualBase ⟶ openBord},
      f ≫ g = elementMap x →
      f ≫ g' = elementMap y → (Φ.app d).app _ x = y.1 → f ≫ g ≫ Φ = f ≫ g' ≫ openBordι :=
    fun {d f x y g g'} h₁ h₂ h ↦ (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Φ) h₁).trans
      ((CobordismLow.Local.elementMap_comp x Φ).trans ((congrArg elementMap h).trans
        ((CobordismLow.Local.elementMap_comp y openBordι).symm.trans
          ((congrArg (· ≫ openBordι) h₂).symm.trans (Category.assoc _ _ _))))))
  exact dualBase_hom_ext (key (arrow_pairingOf _ _ _ _ _) (arrow_pairingOf _ _ _ _ _) hσ)
    (key (points_pairingOf _ _ _ _ _) (points_pairingOf _ _ _ _ _) hπ)
    (key (unit_pairingOf _ _ _ _ _) (unit_pairingOf _ _ _ _ _) hυ)

/-- The lists of an open bordism with given lists. -/
theorem elementMap_toListBord {m k : ℕ} (σ : (openBord.obj (Index.mk m k)) _⦋0⦌)
    {G : Family m k} (h : ∀ s, crossingFamily σ.2 σ.1.2 s = G) :
    elementMap σ ≫ toListBord = elementMap (familyVertex G) :=
  (CobordismLow.Local.elementMap_comp _ _).trans (congrArg elementMap (ComposableArrows.ext₀ (h _)))

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1}

/-- **A pairing of rising curves on a side goes to universal pairings** when its framed curves have
no compact piece, its curve goes up at one name and turns down at another, the second point is
the upward one and there is nothing in the unit. -/
theorem isUniversalPairing_of_crossingFamily (hC : IsSymmetricMonoidalComplete C) {r : ℝ}
    (hr : r ≠ 0) {T : ((risingHalf 0 r).toDiagram.obj (Index.mk 1 1)) _⦋0⦌}
    {P : ((risingHalf 0 r).toDiagram.obj (Index.mk 2 0)) _⦋0⦌}
    {U : ((risingHalf 0 r).toDiagram.obj (Index.mk 0 0)) _⦋0⦌}
    (hs : ((risingHalf 0 r).toDiagram.map (endArrow 1)).app _ T =
      ((risingHalf 0 r).toDiagram.map foldTwo).app _ P)
    (ht : ((risingHalf 0 r).toDiagram.map (endArrow 0)).app _ T =
      ((risingHalf 0 r).toDiagram.map CobordismLow.DimensionOne.unitArrow).app _ U)
    {a b : Name} (hab : a ≠ b)
    (σ : (openBord.obj (Index.mk 1 1)) _⦋0⦌) (π : (openBord.obj (Index.mk 2 0)) _⦋0⦌)
    (υ : (openBord.obj (Index.mk 0 0)) _⦋0⦌)
    (hσ : ((sideFrame 0 r ≫ framesFieldIso.inv).app _).app _ T = σ.1)
    (hπ : ((sideFrame 0 r ≫ framesFieldIso.inv).app _).app _ P = π.1)
    (hυ : ((sideFrame 0 r ≫ framesFieldIso.inv).app _).app _ U = υ.1)
    (lσ : ∀ s, crossingFamily σ.2 σ.1.2 s = capFamily hab)
    {hv hv'}
    (lπ : ∀ s, crossingFamily π.2 π.1.2 s = Family.ofVec ![[downAt 0 b], [upAt 0 a]] hv hv')
    (Z : (mapSpace (sideHalf 0 r 1).toDiagram (Local.model C)) _⦋0⦌) :
    IsUniversalPairing hC ((mapSpace.precomp (pairingOf T P U hs ht ≫
      Local.Sub.homOfLE (risingHalf_le_sideHalf 0 r)) (Local.model C)).app (op ⦋0⦌) Z) := by
  obtain ⟨hs', ht', hq⟩ := exists_pairingOf_openBordι (sideFrame 0 r ≫ framesFieldIso.inv) hs ht
    σ π υ hσ hπ hυ
  obtain ⟨e, ea, eb⟩ := exists_names hab
  refine isUniversalPairing_offWall hC hr (q := pairingOf σ π υ hs' ht') (e := e) ?_ ?_ Z
  · rw [← reassoc_of% hq, Iso.inv_hom_id, Category.comp_id]
  have hr' : ∀ {m k : ℕ} (G : Family m k), corepAt (familyVertex G) ≫ renameLists e =
      elementMap (familyVertex (G.rename e)) := fun G ↦
    (CobordismLow.Local.elementMap_comp (familyVertex G) (renameLists e)).trans
      (congrArg elementMap (ComposableArrows.ext₀ rfl))
  refine dualBase_hom_ext ?_ ?_ ?_
  · rw [← Category.assoc, arrow_swapBase, ← Category.assoc, arrow_pairingOf, ← Category.assoc,
      CobordismLow.DimensionOne.arrow_baseToList, hr', elementMap_toListBord σ lσ]
    exact congrArg (elementMap ∘ familyVertex) (Family.ext (funext fun β ↦ by
      obtain rfl : β = 0 := Subsingleton.elim _ _
      ext l
      simp [Family.mem_lists_rename, capFamily, ea, eb, eq_comm]))
  · rw [← Category.assoc, points_swapBase, Category.assoc, ← Category.assoc dualBase.points,
      points_pairingOf, ← Category.assoc dualBase.points,
      CobordismLow.DimensionOne.points_baseToList, hr', elementMap_toListBord π lπ,
      corepMap_elementMap, CobordismLow.DimensionOne.Lists.map_familyVertex]
    exact congrArg (elementMap ∘ familyVertex) ((Family.pull_ofVec_eq
      (w := ![[upAt 0 a], [downAt 0 b]]) (hw := fun β ↦
        (CobordismLow.DimensionOne.Lists.capPoints hab).isList β _ (Finset.mem_singleton_self _))
      (ht := by simp [CobordismLow.DimensionOne.Lists.site, hab])
      (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)).trans (Family.ext (funext fun β ↦ by
        ext l
        fin_cases β <;> simp [Family.mem_lists_rename, CobordismLow.DimensionOne.Lists.capPoints,
          ea, eb, eq_comm])))
  · rw [← Category.assoc, unit_swapBase, ← Category.assoc, unit_pairingOf, ← Category.assoc,
      CobordismLow.DimensionOne.unit_baseToList, hr',
      elementMap_toListBord υ (G := CobordismLow.DimensionOne.Lists.noPoint.rename e) fun s ↦
        Family.ext (funext fun β ↦ β.elim0)]

end CobordismProgram.Walls
