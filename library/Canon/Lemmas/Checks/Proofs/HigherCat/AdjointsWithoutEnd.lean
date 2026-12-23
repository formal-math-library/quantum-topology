import Canon.CobordismGeneral.DualPart.Proofs.CellsLevels
import Canon.CobordismLurie.DualizablePart.Proofs
import Canon.Lemmas.Checks.Witnesses.TruncatedDualizable
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.EdgeClass

/-!
# Duals with chains of adjoints from full dualizability

In a symmetric monoidal n-fold Segal space with duals every object has a dual, and the coevaluation
and the evaluation, like all 1-morphisms, have adjoints without end; for three directions so do the
units and the counits of these adjunctions. A fully dualizable object comes from an object of such a
space, so it has a dual whose coevaluation and evaluation have adjoints without end.

## Main results

* `Checks.DualizableDegrees.isFullyDualizableObject_of_isFullyDualizable`
* `Checks.DualizableDegrees.isThreeDualizableObject_of_isFullyDualizable`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart (π₀_eq_of_isIso_arrow)
open IsTwoDualizableObject (IsDualityOf IsIsoArrow HasAdjointChainOf)

namespace Checks.DualizableDegrees

/-- Every arrow of a Segal space is isomorphic to the arrow of an edge. -/
theorem exists_isIsoArrow_ofEdge {X : SimplicialObject SSet.{u}} (hX : IsSegalSpace X)
    (a : HoArrow X) : ∃ e : (X _⦋1⦌) _⦋0⦌, IsIsoArrow a (HoArrow.ofEdge e) := by
  suffices h : ∀ {p q : HoPoint hX} (f : p ⟶ q),
      ∃ e : (X _⦋1⦌) _⦋0⦌, IsIsoArrow (HoPoint.arrow f) (HoArrow.ofEdge e) from
    h (p := ⟨a.src⟩) (q := ⟨a.tgt⟩) a.2.2
  intro p q f
  obtain ⟨e, s, t, hs, ht, i, j, hi, hj, -, hf⟩ :=
    BraidedDualizability.FFT.exists_edge_between_isos f
  refine ⟨e, HoPoint.arrow i, HoPoint.arrow (inv j), HoPoint.arrow (i ≫ HoPoint.edgeHom e hs ht),
    (HoPoint.isIso_iff i).1 hi, (HoPoint.isIso_iff _).1 inferInstance, ?_, ?_⟩
  · exact (HoPoint.isComposite_arrow_iff _ _ _).2 (by rw [hf]; simp)
  · rw [← HoPoint.arrow_edgeHom e hs ht]
    exact HoPoint.isComposite_arrow _ _

variable {N : ℕ} {X : NUpleSimplicialSpace.{u} N} {j : ℕ}

/-- Every 2-morphism between `j`-morphisms is isomorphic to the arrow of a `(j + 1)`-morphism. -/
theorem exists_isIsoArrow_cellArrow (hX : IsSegalSpace ((X.cells j) _⦋1⦌))
    (a : HoArrow ((X.cells j) _⦋1⦌)) : ∃ c, IsIsoArrow a (X.cellArrow j c) := by
  obtain ⟨e, he⟩ := exists_isIsoArrow_ofEdge hX a
  obtain ⟨c, hc⟩ := X.exists_cellArrow_eq_ofEdge j e
  exact ⟨c, hc ▸ he⟩

/-- An adjunction of `j`-morphisms has a unit and a counit that are `(j + 1)`-morphisms, up to
isomorphism. -/
theorem exists_isDualityOf (hX : IsSegalSpace ((X.cells j) _⦋1⦌))
    {l r : (((X.cells j) _⦋1⦌) _⦋0⦌) _⦋0⦌} (h : AdmitsAdjoints.IsAdjointPair (X.cells j) l r) :
    ∃ c e, IsDualityOf (X.cells j) l r (X.cellArrow j c) (X.cellArrow j e) := by
  obtain ⟨η, ε, h⟩ := (isAdjointPair_iff_exists_isAdjointPairOf l r).1 h
  obtain ⟨c, hc⟩ := exists_isIsoArrow_cellArrow hX η
  obtain ⟨e, he⟩ := exists_isIsoArrow_cellArrow hX ε
  exact ⟨c, e, η, ε, h, hc, he⟩

/-- When the morphisms of two degrees have adjoints, those of the first lie in chains of adjoints
whose units and counits lie in chains of adjoints. -/
theorem hasAdjointChainOf_of_admitsAdjoints (hX : IsSegalSpace ((X.cells j) _⦋1⦌))
    (h : AdmitsAdjoints j X) (h' : AdmitsAdjoints (j + 1) X)
    (f : (((X.cells j) _⦋1⦌) _⦋0⦌) _⦋0⦌) :
    HasAdjointChainOf (X.cells j) (X.cells (j + 1)) (X.cellArrow j) f := by
  obtain ⟨g, h₀, hg⟩ := (hasAdjointChain_iff f).1 (hasAdjointChain_of_forall h f)
  choose υ ν hυν using fun n => exists_isDualityOf hX (hg n)
  exact ⟨g, υ, ν, h₀, fun n => ⟨hυν n, hasAdjointChain_of_forall h' _,
    hasAdjointChain_of_forall h' _⟩⟩

section Gamma

variable {n : ℕ} {D : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (hD : IsSymmetricMonoidalComplete D)
include hD

/-- The 2-morphisms between the morphisms of positive degree of the bar construction form a complete
Segal space. -/
theorem isCompleteSegalSpace_cells_deloopingSpace {k : ℕ} (hk₀ : 0 < k) (hk : k ≤ n) :
    IsCompleteSegalSpace (((deloopingSpace D).cells k) _⦋1⦌) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  exact CobordismGeneral.DualPart.isCompleteSegalSpace_cells_row (Nat.lt_succ_of_le hk)
    (CobordismGeneral.DualPart.satisfiesCSS_deloopingSpace_succ (B := D) (i := ⟨j, hk⟩)
      fun m => (hD.2 m).2.2 _) _

/-- A dual of an object is one of every object in the same component. -/
theorem isDualityOf_congr (hn : 1 ≤ n) {x y : (D.obj (1 : ℕ)).Obj}
    (h : SSet.π₀.mk x = SSet.π₀.mk y) {x' : ((((deloopingSpace D).cells 1) _⦋1⦌) _⦋0⦌) _⦋0⦌}
    {c e : HoArrow (((deloopingSpace D).cells 1) _⦋1⦌)}
    (hx : IsDualityOf ((deloopingSpace D).cells 1) x' (deloopingArrow D x) c e) :
    IsDualityOf ((deloopingSpace D).cells 1) x' (deloopingArrow D y) c e := by
  obtain ⟨η, ε, ⟨ω, hω, hl, i, hi, his, hit⟩, hη, hε⟩ := hx
  have hs := isCompleteSegalSpace_cells_deloopingSpace hD one_pos hn
  have := hs.1.1 0
  refine ⟨η, ε, ⟨ω, hω, hl, exists_isIso_of_π₀_eq (Eq.trans ?_ ((congrArg SSet.π₀.mk his).symm.trans
    ((π₀_eq_of_isIso_arrow hs i hi).trans (congrArg SSet.π₀.mk hit))))⟩, hη, hε⟩
  exact π₀_mk_app_eq ((D.obj (1 : ℕ)).map (toZero fun i : Fin n =>
    (cellIndexFunctor 1 (n + 1)).obj (⦋1⦌, ⦋0⦌) i.succ).op) h.symm

/-- In a symmetric monoidal complete n-fold Segal space with duals every object has a dual whose
coevaluation and evaluation are 1-morphisms. -/
theorem exists_isDualityOf_of_hasDuals (hn : 1 ≤ n) (h : HasDuals D) (x : (D.obj (1 : ℕ)).Obj) :
    ∃ x' c e, IsDualityOf ((deloopingSpace D).cells 1) x' (deloopingArrow D x)
      ((deloopingSpace D).cellArrow 1 c) ((deloopingSpace D).cellArrow 1 e) := by
  obtain ⟨x', hx'⟩ := (h.1 (deloopingArrow D x)).1
  exact ⟨x', exists_isDualityOf (isCompleteSegalSpace_cells_deloopingSpace hD one_pos hn).1 hx'⟩

end Gamma

/-- A fully dualizable object of a symmetric monoidal (∞,2)-category has a dual whose coevaluation
and evaluation lie in chains of adjoints. -/
theorem isFullyDualizableObject_of_isFullyDualizable
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} (hA : IsSymmetricMonoidalComplete A)
    {x : (A.obj (1 : ℕ)).Obj} (h : IsFullyDualizable A x) : IsFullyDualizableObject A x := by
  obtain ⟨D, ι, hD, hd, -, -, hx⟩ :=
    CobordismLurie.exists_universal_part_with_duals_proved 2 (by omega) A hA
  obtain ⟨d, hdx⟩ := (hx x).2 h
  have h' := (hasDuals_iff_hasAdjoints_deloopingSpace D two_pos).1 hd
  obtain ⟨d', c, e, hce⟩ := exists_isDualityOf_of_hasDuals hD one_le_two hd d
  have chain := hasAdjointChain_of_forall (h' 2 two_pos (by omega))
  obtain ⟨-, x', ev, coev, h₁, h₂, h₃⟩ := IsFullyDualizableObject.map hA ι
    (x := d) ⟨hD, d', e, c, hce, chain e, chain c⟩
  exact ⟨hA, x', ev, coev, isDualityOf_congr hA one_le_two
    ((isEquivalentObj_iff_of_isCompleteNFoldSegal (hA.2 _) _ _).1 hdx) h₁, h₂, h₃⟩

/-- A fully dualizable object of a symmetric monoidal (∞,3)-category has a dual whose coevaluation
and evaluation lie in chains of adjoints whose units and counits lie in chains of adjoints. -/
theorem isThreeDualizableObject_of_isFullyDualizable
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (hA : IsSymmetricMonoidalComplete A)
    {x : (A.obj (1 : ℕ)).Obj} (h : IsFullyDualizable A x) : IsThreeDualizableObject A x := by
  obtain ⟨D, ι, hD, hd, -, -, hx⟩ :=
    CobordismLurie.exists_universal_part_with_duals_proved 3 (by omega) A hA
  obtain ⟨d, hdx⟩ := (hx x).2 h
  have h' := (hasDuals_iff_hasAdjoints_deloopingSpace D three_pos).1 hd
  obtain ⟨d', c, e, hce⟩ := exists_isDualityOf_of_hasDuals hD (by omega) hd d
  have chain := hasAdjointChainOf_of_admitsAdjoints
    (isCompleteSegalSpace_cells_deloopingSpace hD two_pos (by omega)).1
    (h' 2 two_pos (by omega)) (h' 3 three_pos (by omega))
  obtain ⟨-, x', ev, coev, h₁, h₂, h₃⟩ := IsThreeDualizableObject.map hA ι
    (x := d) ⟨hD, d', e, c, hce, chain e, chain c⟩
  exact ⟨hA, x', ev, coev, isDualityOf_congr hA (by omega)
    ((isEquivalentObj_iff_of_isCompleteNFoldSegal (hA.2 _) _ _).1 hdx) h₁, h₂, h₃⟩

end Checks.DualizableDegrees
