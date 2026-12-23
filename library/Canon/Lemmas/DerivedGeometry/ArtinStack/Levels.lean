import Canon.DerivedGeometry.ArtinStack.Levels
import Canon.Lemmas.DerivedGeometry.SliceTriangle
import Canon.Lemmas.DerivedGeometry.SmoothPointsInitial
import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.LevelSmooth
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.InitialBaseChange

/-!
# Smooth affines over a stack, at all levels

An affine over a stack whose base changes to affines are affine is smooth of some level exactly when
these base changes are smooth, and then it is smooth of every level.  Nothing is asked here of the
diagonal of the stack.

## Main results

* `DerivedGeometry.isSmoothOfLevel_of_isStronglyInitial`: smooth affines over an affine stack.
* `DerivedGeometry.IsAffineMorphismWith.isSmoothOfLevel`: smooth affine maps.
* `DerivedGeometry.isSmoothOfLevel_iff_of_isAffineMorphism`: the converse for affine maps.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat

noncomputable section

namespace DerivedGeometry

section Edges

variable {B X Y : SSet.{u + 1}} [Quasicategory Y] (q : Y ⟶ B) {S : Set (B _⦋1⦌)}
  (hcomp : ∀ t : B _⦋2⦌, B.δ 2 t ∈ S → B.δ 0 t ∈ S → B.δ 1 t ∈ S)
  (hinv : ∀ {a b : B _⦋0⦌} (e : Edge a b), IsInvertibleEdge e → e.edge ∈ S)
include hcomp hinv

/-- The map carried by a point of an affine lies over `S` exactly when the edge to it from the
identity does. -/
theorem slicePointEdge_mem_iff {z : Y _⦋0⦌} {x : (altSlice (SSet.const z : Δ[0] ⟶ Y)) _⦋0⦌}
    (σ : Edge (sliceIdentity z) x) : q.app _ (slicePointEdge x).edge ∈ S ↔
      q.app _ ((altSlice.forget (SSet.const z : Δ[0] ⟶ Y)).app _ σ.edge) ∈ S := by
  let σ' := (σ.map (altSlice.forget (SSet.const z : Δ[0] ⟶ Y))).ofEq (SSet.yonedaEquiv_const z) rfl
  have h := homMk_slicePointEdge σ σ' rfl
  exact ⟨mem_of_homMk_eq q hcomp hinv (e' := σ') h, mem_of_homMk_eq q hcomp hinv (e := σ') h.symm⟩

/-- A point of a fibre product that is reached over `S` from a point over `S` is one over `S`. -/
theorem edge_mem_of_edge {f : X ⟶ Y} {z : Y _⦋0⦌}
    {c w : (pointFibreProduct f z : SSet.{u + 1}) _⦋0⦌} (hc : q.app _ (pointFibreProduct.edge c) ∈ S)
    (e : Edge c w) (he : q.app _ (f.app _ e.edge.1.1) ∈ S) :
    q.app _ (pointFibreProduct.edge w) ∈ S := by
  let τ := altSlice.forget (SSet.const z : Δ[0] ⟶ Y)
  have hi := HomInitial.isStronglyInitial_identity z
  let e' : Edge c.1.2 w.1.2 := e.map ((pointFibreProduct f z).ι ≫ snd _ _)
  obtain ⟨σ⟩ := hi.nonempty_edge c.1.2
  obtain ⟨ρ⟩ := hi.nonempty_edge w.1.2
  obtain ⟨t⟩ := hi.nonempty_compStruct σ e' ρ
  have h : f.app _ e.edge.1.1 = τ.app _ e'.edge := e.edge.2
  rw [h] at he
  let t' := (t.map τ).map q
  have key := hcomp t'.simplex (by
    rw [t'.d₂]
    exact (slicePointEdge_mem_iff q hcomp hinv σ).1 hc) (by
    rw [t'.d₀]
    exact he)
  rw [t'.d₁] at key
  exact (slicePointEdge_mem_iff q hcomp hinv ρ).2 key

end Edges

/-- The fibre product of the affine of a point `w` with that of an initial point `c` is affine,
corepresented by a point that carries any given map from `c` to `w`. -/
theorem exists_isStronglyInitial_of_edge {Y : SSet.{u + 1}} [Quasicategory Y] {c w : Y _⦋0⦌}
    (hc : IsStronglyInitial c) (e : Edge c w) :
    ∃ d : (pointFibreProduct (altSlice.forget (SSet.const w : Δ[0] ⟶ Y)) c : SSet.{u + 1}) _⦋0⦌,
      IsStronglyInitial d ∧ pointFibreProduct.edge d = e.edge := by
  obtain ⟨e, rfl, rfl⟩ := e
  let d : (pointFibreProduct (altSlice.forget (SSet.const (Y.δ 0 e) : Δ[0] ⟶ Y)) (Y.δ 1 e) :
      SSet.{u + 1}) _⦋0⦌ := ⟨(sliceIdentity _, edgePoint e), by
    exact (SSet.yonedaEquiv_const _).trans (SSet.yonedaEquiv_const _).symm⟩
  refine ⟨d, ?_, slicePointEdge_edgePoint e⟩
  refine IsStronglyInitial.of_trivialFibrations (φ := (pointFibreProduct _ _).ι ≫ fst _ _)
    (MorphismProperty.of_isPullback (P := (MorphismProperty.monomorphisms _).rlp)
      (isPullback_fibreProduct _ _).flip (HomInitial.trivialFibrations_forget hc.isHomInitial)) ?_
  exact HomInitial.isStronglyInitial_identity _

variable {k : Type u} [CommRing k]

/-- The fibre product over a prestack of two affines is a prestack. -/
theorem leftFibrations_fibreProduct {Y : Over (animatedAlgebras k)} [Quasicategory Y.left]
    (hY : leftFibrations Y.hom) (y z : AffineOver Y) : leftFibrations (y.fibreProduct z).hom :=
  MorphismProperty.comp_mem leftHornInclusions.rlp ((pointFibreProduct y.toStack z).ι ≫ fst _ _)
    (y.toStack ≫ Y.hom)
    (MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
      (isPullback_fibreProduct _ _).flip (altSlice.leftFibrations_forget _))
    (MorphismProperty.comp_mem leftHornInclusions.rlp _ _ (altSlice.leftFibrations_forget _) hY)

/-- Over an affine stack the identity is smooth of every level, and the affines that are smooth of
some level are those of smooth maps of algebras. -/
theorem isSmoothOfLevel_of_isStronglyInitial (n : ℕ) :
    ∀ {Y : Over (animatedAlgebras k)}, leftFibrations Y.hom → ∀ {c : AffineOver Y},
      IsStronglyInitial c → IsSmoothOfLevel n Y c ∧ ∀ {w : AffineOver Y},
        IsSmoothOfLevel n Y w → ∀ e : Edge c w,
          animatedAlgebras.IsSmooth (Y.hom.app _ e.edge) := by
  have := animatedAlgebras.quasicategory k
  have hcomp := Prestack.isSmooth_δ_one (k := k)
  have hinv : ∀ {a b : (animatedAlgebras k) _⦋0⦌} (e : Edge a b), IsInvertibleEdge e →
      animatedAlgebras.IsSmooth e.edge := animatedAlgebras.isSmooth_of_isInvertibleEdge
  induction n with
  | zero =>
    intro Y hY c hc
    have := hY.innerFibration
    have : Quasicategory Y.left := quasicategory_of_innerFibration Y.hom
    refine ⟨Prestack.isSmoothPoint_of_isHomInitial ⟨Y, hY⟩ hc.isHomInitial, fun {w} hw e => ?_⟩
    obtain ⟨c', hc', hs⟩ := IsAffineMorphismWith.exists_initial hw c
    obtain ⟨d, hd, hde⟩ := exists_isStronglyInitial_of_edge hc e
    obtain ⟨i⟩ := hc'.nonempty_edge d
    have hi := hinv _ ((hc'.isInvertibleEdge hd i).map (w.fibreProduct c).hom)
    rw [← hde]
    exact edge_mem_of_edge Y.hom (S := {e | animatedAlgebras.IsSmooth e}) hcomp hinv hs i hi
  | succ n ih =>
    intro Y hY c hc
    have := hY.innerFibration
    have : Quasicategory Y.left := quasicategory_of_innerFibration Y.hom
    refine ⟨fun z w hw => ?_, fun {w} hw e => ?_⟩
    · obtain ⟨c', hc', hs⟩ :=
        (Prestack.isSmoothPoint_of_isHomInitial ⟨Y, hY⟩ hc.isHomInitial).exists_initial z
      obtain ⟨i⟩ := hc'.nonempty_edge w
      exact edge_mem_of_edge Y.hom (S := {e | animatedAlgebras.IsSmooth e}) hcomp hinv hs i
        ((ih (leftFibrations_fibreProduct hY c z) hc').2 hw i)
    · obtain ⟨d, hd, hde⟩ := exists_isStronglyInitial_of_edge hc e
      rw [← hde]
      exact hw c d (ih (leftFibrations_fibreProduct hY w c) hd).1

/-- **Smooth affine maps are smooth of every level.** -/
theorem IsAffineMorphismWith.isSmoothOfLevel {Y : Over (animatedAlgebras k)}
    (hY : leftFibrations Y.hom) {y : AffineOver Y}
    (hy : IsAffineMorphismWith Y.hom {e | animatedAlgebras.IsSmooth e} y.toStack) (n : ℕ) :
    IsSmoothOfLevel n Y y := by
  have := animatedAlgebras.quasicategory k
  have := hY.innerFibration
  have : Quasicategory Y.left := quasicategory_of_innerFibration Y.hom
  cases n with
  | zero => exact hy
  | succ n =>
    intro z w hw
    obtain ⟨c, hc, hs⟩ := hy.exists_initial z
    obtain ⟨i⟩ := hc.nonempty_edge w
    exact edge_mem_of_edge Y.hom (S := {e | animatedAlgebras.IsSmooth e}) Prestack.isSmooth_δ_one
      animatedAlgebras.isSmooth_of_isInvertibleEdge hs i
      ((isSmoothOfLevel_of_isStronglyInitial n (leftFibrations_fibreProduct hY y z) hc).2 hw i)

/-- **An affine map is smooth of some level exactly when its base changes are smooth.** -/
theorem isSmoothOfLevel_iff_of_isAffineMorphism {Y : Over (animatedAlgebras k)}
    (hY : leftFibrations Y.hom) {y : AffineOver Y} (hy : IsAffineMorphism y.toStack) {n : ℕ} :
    IsSmoothOfLevel n Y y ↔
      IsAffineMorphismWith Y.hom {e | animatedAlgebras.IsSmooth e} y.toStack := by
  have := animatedAlgebras.quasicategory k
  have := hY.innerFibration
  have : Quasicategory Y.left := quasicategory_of_innerFibration Y.hom
  refine ⟨fun h => ?_, fun h => h.isSmoothOfLevel hY n⟩
  cases n with
  | zero => exact h
  | succ n =>
    refine ⟨animatedAlgebras.quasicategory k, hY,
      MorphismProperty.comp_mem leftHornInclusions.rlp _ _ (altSlice.leftFibrations_forget _) hY,
      fun z => ?_⟩
    obtain ⟨c, hc⟩ := hy z
    exact ⟨c, hc, h z c
      (isSmoothOfLevel_of_isStronglyInitial n (leftFibrations_fibreProduct hY y z) hc).1⟩

end DerivedGeometry

end
