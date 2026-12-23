import Canon.CobordismLurie.DualizablePart.Proofs.Generators.Part
import Canon.Lemmas.Checks.Proofs.HigherCat.AdjointsWithoutEnd
import Canon.Lemmas.Checks.Proofs.HigherCat.ReversedDuals

/-!
# Full dualizability from a dual with chains of adjoints

An object of a symmetric monoidal (∞,2)- or (∞,3)-category is fully dualizable when it has a dual
whose coevaluation and evaluation have adjoints without end and, for three directions, when the
units and the counits of these adjunctions have adjoints without end as well. The objects and the
higher morphisms in question generate a symmetric monoidal part with duals; here an object and its
dual are duals of each other on both sides.

## Main results

* `Checks.DualizableDegrees.isFullyDualizable_iff_isFullyDualizableObject`: two directions.
* `Checks.DualizableDegrees.isFullyDualizable_iff_isThreeDualizableObject`: three directions.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart (π₀_eq_of_isIso_arrow)
open CobordismLurie.DualizablePart (raise HasAdjointsAmong isFullyDualizable_of_adjointsAmong)
open IsTwoDualizableObject
  (IsAdjointPairOf IsDualityOf IsIsoArrow HasAdjointChain HasAdjointChainOf)

namespace Checks.DualizableDegrees

section Classes

variable {X : SimplicialObject SSet.{u}} (hX : IsCompleteSegalSpace X) {a b c : HoArrow X}
include hX

/-- An invertible first factor does not change the component of an arrow. -/
theorem edgeClass_eq_of_isComposite_left (ha : a.IsIso) (h : HoArrow.IsComposite a b c) :
    c.edgeClass = b.edgeClass := by
  obtain ⟨h₁, h₂, h₃⟩ := h.endpoints
  obtain ⟨x, y, f⟩ := a
  obtain ⟨y₁, z, g⟩ := b
  obtain ⟨x₁, z₁, k⟩ := c
  obtain rfl : y = y₁ := h₁
  obtain rfl : x₁ = x := h₂
  obtain rfl : z₁ = z := h₃
  let f' : (⟨x₁⟩ : HoPoint hX.1) ⟶ ⟨y⟩ := f
  let g' : (⟨y⟩ : HoPoint hX.1) ⟶ ⟨z₁⟩ := g
  let k' : (⟨x₁⟩ : HoPoint hX.1) ⟶ ⟨z₁⟩ := k
  have : IsIso f' := (HoPoint.isIso_iff f').2 ha
  have e : f' ≫ g' = k' := (HoPoint.isComposite_arrow_iff f' g' k').1 h
  show (HoPoint.arrow k').edgeClass = (HoPoint.arrow g').edgeClass
  rw [← e]
  exact FusionFieldTheory.edgeClass_comp_left hX f' g'

/-- An invertible second factor does not change the component of an arrow. -/
theorem edgeClass_eq_of_isComposite_right (hb : b.IsIso) (h : HoArrow.IsComposite a b c) :
    c.edgeClass = a.edgeClass := by
  obtain ⟨h₁, h₂, h₃⟩ := h.endpoints
  obtain ⟨x, y, f⟩ := a
  obtain ⟨y₁, z, g⟩ := b
  obtain ⟨x₁, z₁, k⟩ := c
  obtain rfl : y = y₁ := h₁
  obtain rfl : x₁ = x := h₂
  obtain rfl : z₁ = z := h₃
  let f' : (⟨x₁⟩ : HoPoint hX.1) ⟶ ⟨y⟩ := f
  let g' : (⟨y⟩ : HoPoint hX.1) ⟶ ⟨z₁⟩ := g
  let k' : (⟨x₁⟩ : HoPoint hX.1) ⟶ ⟨z₁⟩ := k
  have : IsIso g' := (HoPoint.isIso_iff g').2 hb
  have e : f' ≫ g' = k' := (HoPoint.isComposite_arrow_iff f' g' k').1 h
  show (HoPoint.arrow k').edgeClass = (HoPoint.arrow f').edgeClass
  rw [← e]
  exact FusionFieldTheory.edgeClass_comp_right hX f' g'

/-- Isomorphic arrows lie in one component. -/
theorem edgeClass_eq_of_isIsoArrow (h : IsIsoArrow a b) : a.edgeClass = b.edgeClass := by
  obtain ⟨p, q, c, hp, hq, h₁, h₂⟩ := h
  exact (edgeClass_eq_of_isComposite_right hX hq h₁).symm.trans
    (edgeClass_eq_of_isComposite_left hX hp h₂)

end Classes

/-- An adjunction of two 1-morphisms is presented by a 4-simplex with their components. -/
theorem exists_unitCounitCellOf_of_isAdjointPairOf
    {Y : SimplicialObject (SimplicialObject SSet.{u})} (hY : IsCompleteSegalSpace (Y _⦋1⦌))
    {l r : ((Y _⦋1⦌) _⦋0⦌) _⦋0⦌} {η ε : HoArrow (Y _⦋1⦌)}
    (h : IsAdjointPairOf Y l r η ε) :
    ∃ ω, UnitCounitCellOf Y ω η ε ∧ SSet.π₀.mk (edgeOf Y ω 1 2) = SSet.π₀.mk l ∧
      SSet.π₀.mk (edgeOf Y ω 2 3) = SSet.π₀.mk r := by
  obtain ⟨ω, hω, ⟨i, hi, his, hit⟩, ⟨j, hj, hjs, hjt⟩⟩ := h
  refine ⟨ω, hω, ?_, ?_⟩
  · rw [← his, ← hit]
    exact (π₀_eq_of_isIso_arrow hY i hi).symm
  · rw [← hjs, ← hjt]
    exact (π₀_eq_of_isIso_arrow hY j hj).symm

section Cells

variable {N k : ℕ} {Z : NUpleSimplicialSpace.{0} N}

/-- The component of the arrow of a `(k + 1)`-morphism, raised to the next degree, is that of the
morphism. -/
theorem raise_edgeClass_cellArrow (c : (((Z.cells (k + 1)) _⦋1⦌) _⦋0⦌) _⦋0⦌) :
    raise (Z.cellArrow k c).edgeClass = SSet.π₀.mk c := by
  have key : ∀ {K K' : Fin N → SimplexCategory} (h : K = K') (h' : K' = K)
      (c : (Z.obj (op K)) _⦋0⦌), (Z.map (eqToHom h).op).app (op ⦋0⦌)
        ((Z.map (eqToHom h').op).app (op ⦋0⦌) c) = c := by
    rintro K _ rfl h' c
    rw [eqToHom_refl, op_id, Z.map_id]
    rfl
  exact (congrArg raise (HoArrow.edgeClass_ofEdge _)).trans ((SSet.mapπ₀_mk _ _).trans
    (congrArg SSet.π₀.mk (key _ (cellIndexFunctor_obj_succ k N) c)))

/-- A duality of `k`-morphisms is presented by a 4-simplex with their components, and with those of
the unit and the counit. -/
theorem exists_unitCounitCellOf_of_isDualityOf (hZ : IsCompleteSegalSpace ((Z.cells k) _⦋1⦌))
    {l r : (((Z.cells k) _⦋1⦌) _⦋0⦌) _⦋0⦌} {c e : (((Z.cells (k + 1)) _⦋1⦌) _⦋0⦌) _⦋0⦌}
    (h : IsDualityOf (Z.cells k) l r (Z.cellArrow k c) (Z.cellArrow k e)) :
    ∃ ω η ε, UnitCounitCellOf (Z.cells k) ω η ε ∧
      SSet.π₀.mk (edgeOf (Z.cells k) ω 1 2) = SSet.π₀.mk l ∧
      SSet.π₀.mk (edgeOf (Z.cells k) ω 2 3) = SSet.π₀.mk r ∧
      raise η.edgeClass = SSet.π₀.mk c ∧ raise ε.edgeClass = SSet.π₀.mk e := by
  obtain ⟨η, ε, h, hη, hε⟩ := h
  obtain ⟨ω, hω, hl, hr⟩ := exists_unitCounitCellOf_of_isAdjointPairOf hZ h
  exact ⟨ω, η, ε, hω, hl, hr,
    (congrArg raise (edgeClass_eq_of_isIsoArrow hZ hη)).trans (raise_edgeClass_cellArrow c),
    (congrArg raise (edgeClass_eq_of_isIsoArrow hZ hε)).trans (raise_edgeClass_cellArrow e)⟩

variable (Z) in
/-- The components of the `k`-morphisms with a property. -/
def classesOf (k : ℕ) (P : (((Z.cells k) _⦋1⦌) _⦋0⦌) _⦋0⦌ → Prop) :
    Set (SSet.π₀ (((Z.cells k) _⦋1⦌) _⦋0⦌)) :=
  {c | ∃ f, SSet.π₀.mk f = c ∧ P f}

/-- The components of the `k`-morphisms in chains of adjoints have adjoints among them. -/
theorem exists_adjoints_of_mem_chains (hZ : IsCompleteSegalSpace ((Z.cells k) _⦋1⦌))
    {c : SSet.π₀ (((Z.cells k) _⦋1⦌) _⦋0⦌)}
    (h : c ∈ classesOf Z k (HasAdjointChain (Z.cells k))) :
    (∃ ω η ε, UnitCounitCellOf (Z.cells k) ω η ε ∧ SSet.π₀.mk (edgeOf (Z.cells k) ω 1 2) = c ∧
      SSet.π₀.mk (edgeOf (Z.cells k) ω 2 3) ∈ classesOf Z k (HasAdjointChain (Z.cells k))) ∧
    ∃ ω η ε, UnitCounitCellOf (Z.cells k) ω η ε ∧ SSet.π₀.mk (edgeOf (Z.cells k) ω 2 3) = c ∧
      SSet.π₀.mk (edgeOf (Z.cells k) ω 1 2) ∈ classesOf Z k (HasAdjointChain (Z.cells k)) := by
  obtain ⟨f, rfl, h⟩ := h
  obtain ⟨r, hr, hr'⟩ := h.exists_right
  obtain ⟨l, hl, hl'⟩ := h.exists_left
  obtain ⟨η, ε, hr⟩ := (isAdjointPair_iff_exists_isAdjointPairOf _ _).1 hr
  obtain ⟨η', ε', hl⟩ := (isAdjointPair_iff_exists_isAdjointPairOf _ _).1 hl
  obtain ⟨ω, hω, h₁, h₂⟩ := exists_unitCounitCellOf_of_isAdjointPairOf hZ hr
  obtain ⟨ω', hω', h₁', h₂'⟩ := exists_unitCounitCellOf_of_isAdjointPairOf hZ hl
  exact ⟨⟨ω, η, ε, hω, h₁, r, h₂.symm, hr'⟩, ω', η', ε', hω', h₂', l, h₁'.symm, hl'⟩

/-- The components of the `k`-morphisms in chains of adjoints, whose units and counits lie in chains
of adjoints, have adjoints among them, with units and counits in chains of adjoints. -/
theorem exists_adjoints_of_mem_chainsOf (hZ : IsCompleteSegalSpace ((Z.cells k) _⦋1⦌))
    {c : SSet.π₀ (((Z.cells k) _⦋1⦌) _⦋0⦌)}
    (h : c ∈ classesOf Z k (HasAdjointChainOf (Z.cells k) (Z.cells (k + 1)) (Z.cellArrow k))) :
    (∃ ω η ε, UnitCounitCellOf (Z.cells k) ω η ε ∧ SSet.π₀.mk (edgeOf (Z.cells k) ω 1 2) = c ∧
      SSet.π₀.mk (edgeOf (Z.cells k) ω 2 3) ∈
        classesOf Z k (HasAdjointChainOf (Z.cells k) (Z.cells (k + 1)) (Z.cellArrow k)) ∧
      raise η.edgeClass ∈ classesOf Z (k + 1) (HasAdjointChain (Z.cells (k + 1))) ∧
      raise ε.edgeClass ∈ classesOf Z (k + 1) (HasAdjointChain (Z.cells (k + 1)))) ∧
    ∃ ω η ε, UnitCounitCellOf (Z.cells k) ω η ε ∧ SSet.π₀.mk (edgeOf (Z.cells k) ω 2 3) = c ∧
      SSet.π₀.mk (edgeOf (Z.cells k) ω 1 2) ∈
        classesOf Z k (HasAdjointChainOf (Z.cells k) (Z.cells (k + 1)) (Z.cellArrow k)) ∧
      raise η.edgeClass ∈ classesOf Z (k + 1) (HasAdjointChain (Z.cells (k + 1))) ∧
      raise ε.edgeClass ∈ classesOf Z (k + 1) (HasAdjointChain (Z.cells (k + 1))) := by
  obtain ⟨_, rfl, g, υ, ν, rfl, h⟩ := h
  have shift : ∀ m : ℤ,
      HasAdjointChainOf (Z.cells k) (Z.cells (k + 1)) (Z.cellArrow k) (g m) := fun m =>
    ⟨fun n => g (n + m), fun n => υ (n + m), fun n => ν (n + m), congrArg g (zero_add m),
      fun n => by
        have := h (n + m)
        rwa [show n + m + 1 = n + 1 + m by omega] at this⟩
  obtain ⟨h₁, h₂, h₃⟩ := h 0
  obtain ⟨h₁', h₂', h₃'⟩ := h (-1)
  obtain ⟨ω, η, ε, hω, e₁, e₂, e₃, e₄⟩ := exists_unitCounitCellOf_of_isDualityOf hZ h₁
  obtain ⟨ω', η', ε', hω', e₁', e₂', e₃', e₄'⟩ := exists_unitCounitCellOf_of_isDualityOf hZ h₁'
  exact ⟨⟨ω, η, ε, hω, e₁, ⟨_, e₂.symm, shift _⟩, ⟨_, e₃.symm, h₂⟩, _, e₄.symm, h₃⟩,
    ω', η', ε', hω', e₂', ⟨_, e₁'.symm, shift _⟩, ⟨_, e₃'.symm, h₂'⟩, _, e₄'.symm, h₃'⟩

end Cells

section Gamma

variable {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}

/-- The components of an object and of its dual have adjoints among them, with the components of the
coevaluation and of the evaluation as units and counits. -/
theorem exists_adjoints_of_isDualityOf (hA : IsSymmetricMonoidalComplete A) (hn : 1 ≤ n)
    {x x' : ((((deloopingSpace A).cells 1) _⦋1⦌) _⦋0⦌) _⦋0⦌}
    {c e : ((((deloopingSpace A).cells 2) _⦋1⦌) _⦋0⦌) _⦋0⦌}
    (h : IsDualityOf ((deloopingSpace A).cells 1) x' x ((deloopingSpace A).cellArrow 1 c)
      ((deloopingSpace A).cellArrow 1 e))
    {S : Set (SSet.π₀ ((((deloopingSpace A).cells 2) _⦋1⦌) _⦋0⦌))} (hc : SSet.π₀.mk c ∈ S)
    (he : SSet.π₀.mk e ∈ S) {y : SSet.π₀ ((((deloopingSpace A).cells 1) _⦋1⦌) _⦋0⦌)}
    (hy : y = SSet.π₀.mk x ∨ y = SSet.π₀.mk x') :
    (∃ ω η ε, UnitCounitCellOf ((deloopingSpace A).cells 1) ω η ε ∧
      SSet.π₀.mk (edgeOf ((deloopingSpace A).cells 1) ω 1 2) = y ∧
      (SSet.π₀.mk (edgeOf ((deloopingSpace A).cells 1) ω 2 3) = SSet.π₀.mk x ∨
        SSet.π₀.mk (edgeOf ((deloopingSpace A).cells 1) ω 2 3) = SSet.π₀.mk x') ∧
      raise η.edgeClass ∈ S ∧ raise ε.edgeClass ∈ S) ∧
    ∃ ω η ε, UnitCounitCellOf ((deloopingSpace A).cells 1) ω η ε ∧
      SSet.π₀.mk (edgeOf ((deloopingSpace A).cells 1) ω 2 3) = y ∧
      (SSet.π₀.mk (edgeOf ((deloopingSpace A).cells 1) ω 1 2) = SSet.π₀.mk x ∨
        SSet.π₀.mk (edgeOf ((deloopingSpace A).cells 1) ω 1 2) = SSet.π₀.mk x') ∧
      raise η.edgeClass ∈ S ∧ raise ε.edgeClass ∈ S := by
  have hs := isCompleteSegalSpace_cells_deloopingSpace hA one_pos hn
  obtain ⟨ω, η, ε, hω, h₁, h₂, hη, hε⟩ := exists_unitCounitCellOf_of_isDualityOf hs h
  obtain ⟨ω', η', ε', hω', e₁, e₂, ⟨i, hi, hη'⟩, j, hj, hε'⟩ :=
    exists_unitCounitCellOf_swap A hs.1 hω
  replace e₁ := (congrArg SSet.π₀.mk e₁).trans h₂
  replace e₂ := (congrArg SSet.π₀.mk e₂).trans h₁
  have hc' : raise η'.edgeClass ∈ S := by
    rwa [edgeClass_eq_of_isComposite_left hs hi hη', hη]
  have he' : raise ε'.edgeClass ∈ S := by
    rwa [edgeClass_eq_of_isComposite_left hs hj hε', hε]
  rw [← hη] at hc
  rw [← hε] at he
  rcases hy with rfl | rfl
  · exact ⟨⟨ω', η', ε', hω', e₁, .inr e₂, hc', he'⟩, ω, η, ε, hω, h₂, .inr h₁, hc, he⟩
  · exact ⟨⟨ω, η, ε, hω, h₁, .inl h₂, hc, he⟩, ω', η', ε', hω', e₂, .inl e₁, hc', he'⟩

end Gamma

/-- The components of an object, its dual and chains of higher morphisms. -/
def dualClasses {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}
    (x x' : ((((deloopingSpace A).cells 1) _⦋1⦌) _⦋0⦌) _⦋0⦌)
    (P : ((((deloopingSpace A).cells 2) _⦋1⦌) _⦋0⦌) _⦋0⦌ → Prop)
    (Q : ((((deloopingSpace A).cells 3) _⦋1⦌) _⦋0⦌) _⦋0⦌ → Prop) :
    ∀ k, Set (SSet.π₀ ((((deloopingSpace A).cells k) _⦋1⦌) _⦋0⦌)) := fun k =>
  match k with
  | 1 => {SSet.π₀.mk x, SSet.π₀.mk x'}
  | 2 => classesOf (deloopingSpace A) 2 P
  | 3 => classesOf (deloopingSpace A) 3 Q
  | _ => Set.univ

/-- **Fully dualizable objects of an (∞,2)-category.** An object of a symmetric monoidal
(∞,2)-category comes from a symmetric monoidal (∞,2)-category with duals exactly when it has a dual
whose coevaluation and evaluation have adjoints without end. -/
theorem isFullyDualizable_iff_isFullyDualizableObject
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} (hA : IsSymmetricMonoidalComplete A)
    (x : (A.obj (1 : ℕ)).Obj) : IsFullyDualizable A x ↔ IsFullyDualizableObject A x := by
  refine ⟨isFullyDualizableObject_of_isFullyDualizable hA, fun ⟨_, x', ev, coev, h, he, hc⟩ => ?_⟩
  refine isFullyDualizable_of_adjointsAmong (n := 1) A hA (dualClasses (deloopingArrow A x) x'
    (HasAdjointChain ((deloopingSpace A).cells 2)) fun _ => True) ?_ x (Or.inl rfl)
  intro k hk₀ hk c hcc
  obtain rfl | rfl : k = 1 ∨ k = 2 := by omega
  · exact exists_adjoints_of_isDualityOf hA one_le_two h
      (S := classesOf (deloopingSpace A) 2 (HasAdjointChain ((deloopingSpace A).cells 2)))
      ⟨_, rfl, hc⟩ ⟨_, rfl, he⟩ hcc
  · obtain ⟨⟨ω, η, ε, hω, h₁, h₂⟩, ω', η', ε', hω', h₁', h₂'⟩ := exists_adjoints_of_mem_chains
      (isCompleteSegalSpace_cells_deloopingSpace hA two_pos le_rfl) hcc
    have top : ∀ c : SSet.π₀ ((((deloopingSpace A).cells 3) _⦋1⦌) _⦋0⦌),
        c ∈ classesOf (deloopingSpace A) 3 fun _ => True := fun c =>
      let ⟨f, hf⟩ := c.mk_surjective
      ⟨f, hf, trivial⟩
    exact ⟨⟨ω, η, ε, hω, h₁, h₂, top _, top _⟩, ω', η', ε', hω', h₁', h₂', top _, top _⟩

/-- **Fully dualizable objects of an (∞,3)-category.** An object of a symmetric monoidal
(∞,3)-category comes from a symmetric monoidal (∞,3)-category with duals exactly when it has a dual
whose coevaluation and evaluation have adjoints without end, the units and the counits of which have
adjoints without end. -/
theorem isFullyDualizable_iff_isThreeDualizableObject
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (hA : IsSymmetricMonoidalComplete A)
    (x : (A.obj (1 : ℕ)).Obj) : IsFullyDualizable A x ↔ IsThreeDualizableObject A x := by
  refine ⟨isThreeDualizableObject_of_isFullyDualizable hA, fun ⟨_, x', ev, coev, h, he, hc⟩ => ?_⟩
  refine isFullyDualizable_of_adjointsAmong (n := 2) A hA (dualClasses (deloopingArrow A x) x'
    (HasAdjointChainOf ((deloopingSpace A).cells 2) ((deloopingSpace A).cells 3)
      ((deloopingSpace A).cellArrow 2))
    (HasAdjointChain ((deloopingSpace A).cells 3))) ?_ x (Or.inl rfl)
  intro k hk₀ hk c hcc
  obtain rfl | rfl | rfl : k = 1 ∨ k = 2 ∨ k = 3 := by omega
  · exact exists_adjoints_of_isDualityOf hA (by omega) h
      (S := classesOf (deloopingSpace A) 2 (HasAdjointChainOf ((deloopingSpace A).cells 2)
        ((deloopingSpace A).cells 3) ((deloopingSpace A).cellArrow 2)))
      ⟨_, rfl, hc⟩ ⟨_, rfl, he⟩ hcc
  · exact exists_adjoints_of_mem_chainsOf
      (isCompleteSegalSpace_cells_deloopingSpace hA two_pos (by omega)) hcc
  · obtain ⟨⟨ω, η, ε, hω, h₁, h₂⟩, ω', η', ε', hω', h₁', h₂'⟩ := exists_adjoints_of_mem_chains
      (isCompleteSegalSpace_cells_deloopingSpace hA three_pos le_rfl) hcc
    exact ⟨⟨ω, η, ε, hω, h₁, h₂, trivial, trivial⟩, ω', η', ε', hω', h₁', h₂', trivial, trivial⟩

end Checks.DualizableDegrees
