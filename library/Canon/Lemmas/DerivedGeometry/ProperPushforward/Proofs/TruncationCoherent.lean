import Canon.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence
import Canon.Bridge.Proofs.DerivedGeometry.IndProper.QCohExact
import Canon.Lemmas.DerivedGeometry.IndCoherent.Proofs.BoundedBelowFinite
import Canon.Lemmas.DerivedGeometry.IndCoherent.Proofs.CoherentOfCover
import Canon.Lemmas.DerivedGeometry.IndCoherent.Proofs.TStructure
import Canon.Lemmas.DerivedGeometry.IndCoherent.QCohColimits
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Charts.BasicOpen
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE

/-!
# Coconnective truncations of sheaves bounded below with finite homology are coherent

A quasi-coherent sheaf whose values at a finite cover by charts are bounded below with finitely
generated homology, for instance the pullback of a coherent sheaf along a map of infinite Tor
amplitude, has coherent truncations `τ^{≥ n}` for the t-structure read on affine opens.

See more: Gaitsgory–Rozenblyum, *A study in derived algebraic geometry* I.4, 5.2.

## Main results

* `DerivedGeometry.forall_isCoherent_obj₃_of_distTriang`: over an affine;
* `DerivedGeometry.Prestack.truncGE_mem_coherentObjects`: on a prestack with a cover by charts;
* `DerivedGeometry.Prestack.plus_of_mem_coherentObjects`,
  `DerivedGeometry.Prestack.isLE_of_homologyVanishes`: bounds read on charts.
-/

universe w u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated CategoryTheory.Triangulated
  MonoidalCategory CartesianMonoidalCategory SSet Simplicial Opposite InfinityFoundations
  InfinityCat

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [Field k] [CharZero k]

/-- Finite generation of homology passes along isomorphisms, over any vertex. -/
theorem forall_hasFiniteHomology_of_iso {v : (DGAlgebra k) _⦋0⦌}
    {x y : (underlying (modProj v) : SSet.{u + 1}) _⦋0⦌} (e : hoObj x ≅ hoObj y) {n : ℤ}
    (hx : ∀ a, ((tupleOf x.1.1).obj a).toDGModule.HasFiniteHomology n) :
    ∀ a, ((tupleOf y.1.1).obj a).toDGModule.HasFiniteHomology n :=
  forall_tupleOf_of_retract { i := e.inv, r := e.hom, retract := e.inv_hom_id }
    (fun M => M.HasFiniteHomology n) (fun g h hgh hN => hN.of_maps g h hgh) hx

/-- An exact functor to modules over a vertex carries a triangle that truncates homology at `c`
to one whose last term is coherent if the middle one is bounded below with finite homology. -/
theorem forall_isCoherent_obj₃_of_distTriang {C : SSet.{u + 1}} [Quasicategory C]
    [HasShift (hoFunctor.obj C) ℤ] [HasZeroObject (hoFunctor.obj C)]
    [Preadditive (hoFunctor.obj C)] [∀ n : ℤ, (shiftFunctor (hoFunctor.obj C) n).Additive]
    [Pretriangulated (hoFunctor.obj C)]
    {φ : SuspensionIso C (shiftFunctor (hoFunctor.obj C) (1 : ℤ))}
    (hdist : ∀ T : Triangle (hoFunctor.obj C), T ∈ distTriang _ ↔ IsCofiberTriangle φ T)
    {v : (DGAlgebra k) _⦋0⦌} [IsNoetherianRing (CommDGAlgCat.zeroHomology (algebraOf v).1)]
    (G : C ⟶ (underlying (modProj v) : SSet.{u + 1}))
    (hG : PreservesColimitsOfShape (Λ[2, 0] : SSet.{u + 1}) G)
    (hG₀ : ∀ x, IsZeroVertex C x →
      IsZeroVertex (underlying (modProj v) : SSet.{u + 1}) (G.app _ x))
    {T : Triangle (hoFunctor.obj C)} (hT : T ∈ distTriang _) {b c : ℤ}
    (hlow : ∀ m, m < c → ∀ a,
      ((tupleOf (G.app _ T.obj₁.as.as).1.1).obj a).toDGModule.HomologyVanishes m)
    (hhigh : ∀ m, c ≤ m → ∀ a,
      ((tupleOf (G.app _ T.obj₃.as.as).1.1).obj a).toDGModule.HomologyVanishes m)
    (hbd : ∀ m, m < b → ∀ a,
      ((tupleOf (G.app _ T.obj₂.as.as).1.1).obj a).toDGModule.HomologyVanishes m)
    (hfin : ∀ m a, ((tupleOf (G.app _ T.obj₂.as.as).1.1).obj a).toDGModule.HasFiniteHomology m) :
    ∀ a, ((tupleOf (G.app _ T.obj₃.as.as).1.1).obj a).toDGModule.IsCoherent := by
  have hM := isStableCategory_underlying_modProj (v := v)
  have := hM.quasicategory
  obtain ⟨D, hD, ⟨e⟩⟩ := (hdist T).1 hT
  have hv : ∀ a b, (cofiberShapeSquare D 2).app _ (unitSquareVertex a b) =
      D.app _ (cofiberShapeVertex a.castSucc b) := fun a b => by
    refine congrArg (D.app _) (Prod.ext (SSet.stdSimplex.ext _ _ fun l => ?_) rfl)
    fin_cases a <;> rfl
  let F := (hoFunctor.map G).toFunctor
  have i₁ : hoObj (G.app _ T.obj₁.as.as) ≅
      hoObj (G.app _ ((cofiberShapeSquare D 2).app _ (unitSquareVertex 0 0))) :=
    F.mapIso (Triangle.π₁.mapIso e ≪≫ eqToIso (congrArg hoObj (hv 0 0).symm))
  have i₂ : hoObj (G.app _ T.obj₂.as.as) ≅
      hoObj (G.app _ ((cofiberShapeSquare D 2).app _ (unitSquareVertex 1 0))) :=
    F.mapIso (Triangle.π₂.mapIso e ≪≫ eqToIso (congrArg hoObj (hv 1 0).symm))
  have i₃ : hoObj (G.app _ T.obj₃.as.as) ≅
      hoObj (G.app _ ((cofiberShapeSquare D 2).app _ (unitSquareVertex 1 1))) :=
    F.mapIso (Triangle.π₃.mapIso e ≪≫ eqToIso (congrArg hoObj (hv 1 1).symm))
  have hz := hG₀ _ ((congrArg (IsZeroVertex C) (hv 0 1)).mpr hD.isZero_lower)
  have hpo := isPushoutSquare_comp_of_preserves hG hD.isPushout_left
  refine fun a => ⟨⟨b, c, fun m hm => ?_⟩, fun m => ?_⟩
  · by_cases hc : c ≤ m
    · exact hhigh m hc a
    · exact forall_homologyVanishes_of_iso i₃.symm (homologyVanishes_of_isPushoutSquare_fibre
        (z := cofiberShapeSquare D 2 ≫ G) hz hpo
        (forall_homologyVanishes_of_iso i₁ (hlow _ (by omega)))
        (forall_homologyVanishes_of_iso i₂ (hbd _ (by omega)))) a
  · by_cases hc : c ≤ m
    · exact (hhigh m hc a).hasFiniteHomology
    · exact forall_hasFiniteHomology_of_iso i₃.symm (hasFiniteHomology_of_isPushoutSquare_fibre
        (z := cofiberShapeSquare D 2 ≫ G) hz hpo
        (fun a => (forall_homologyVanishes_of_iso i₁ (hlow _ (by omega)) a).hasFiniteHomology)
        (forall_hasFiniteHomology_of_iso i₂ (hfin _))) a

namespace Prestack

variable {Z : Prestack k}
  [HasShift (hoFunctor.obj (QCoh Z : SSet.{u + 1})) ℤ]
  [Preadditive (hoFunctor.obj (QCoh Z : SSet.{u + 1}))]
  [HasZeroObject (hoFunctor.obj (QCoh Z : SSet.{u + 1}))]
  [∀ n : ℤ, (shiftFunctor (hoFunctor.obj (QCoh Z : SSet.{u + 1})) n).Additive]
  [Pretriangulated (hoFunctor.obj (QCoh Z : SSet.{u + 1}))]
  {ψ : SuspensionIso (QCoh Z : SSet.{u + 1})
    (shiftFunctor (hoFunctor.obj (QCoh Z : SSet.{u + 1})) (1 : ℤ))}
  (hdist : ∀ T : Triangle (hoFunctor.obj (QCoh Z : SSet.{u + 1})),
    T ∈ distTriang _ ↔ IsCofiberTriangle ψ T)
  {t : TStructure (hoFunctor.obj (QCoh Z : SSet.{u + 1}))}

section

variable (hle : connectiveSheaves Z = {F | t.le 0 (hoObj F)})
  (hge : ∀ F, t.ge 0 (hoObj F) → ∀ (y : AffineChart Z) a (n : ℤ), 0 < n →
    ((valueTuple Z F y.1).obj a).toDGModule.HomologyVanishes n)

include hdist hle hge

/-- **The truncations `τ^{≥ n}` of a sheaf bounded below with finite homology at a finite cover
by charts are coherent.** -/
theorem truncGE_mem_coherentObjects
    (hZ : ∀ y, IsAffineOpenPoint Z y → animatedAlgebras.IsAlmostFiniteType (Z.proj.app _ y))
    {ι : Type w} [Finite ι]
    {c : ι → AffineChart Z}
    (hcov : ∀ x, IsField (pointRing (animatedAlgebras.piZero k) Z.proj x) →
      ∃ i, Nonempty (Edge (c i).1.1.1 x))
    {L : (QCoh Z : SSet.{u + 1}) _⦋0⦌} {b : ℤ}
    (hbd : ∀ i a, ∀ m < b, ((valueTuple Z L (c i).1).obj a).toDGModule.HomologyVanishes m)
    (hfin : ∀ i a m, ((valueTuple Z L (c i).1).obj a).toDGModule.HasFiniteHomology m) (n : ℤ) :
    ((t.truncGE n).obj (hoObj L)).as.as ∈ coherentObjects Z := by
  have hT := isEquivalence_toAnimated k
  have hD := isStableCategory_qcoh Z
  have := hD.quasicategory
  refine mem_coherentObjects_of_charts hT hcov (exists_basicOpen (Y := Z) hT) fun i => ?_
  have := isNoetherianRing_zeroHomology_of_isAffineOpenPoint hZ (c i).1 (c i).2
  have hev := preservesSmallColimits_underlyingEvaluation Z (c i).1
  have hM := isStableCategory_underlying_modProj (v := (dgPoints.algebra Z).app _ (c i).1)
  have := hM.quasicategory
  have hG₀ := fun x (hx : IsZeroVertex (QCoh Z : SSet.{u + 1}) x) =>
    isZeroVertex_app_of_preservesSmallColimits hev hM.exists_zero hx
  have hG : PreservesColimitsOfShape (Λ[2, 0] : SSet.{u + 1})
      (underlyingEvaluation Z (c i).1) :=
    (preservesSmallColimits_iff _).1 hev _ fun _ => inferInstance
  refine forall_isCoherent_obj₃_of_distTriang hdist (underlyingEvaluation Z (c i).1) hG hG₀
    (t.triangleLTGE_distinguished n (hoObj L)) (b := b) (c := 1 - n) ?_ ?_
    (fun m hm a => hbd i a m hm) fun m a => hfin i a m
  · intro m hm
    have h₁ : (((t.truncLT n).obj (hoObj L))⟦n - 1⟧).as.as ∈ connectiveSheaves Z := by
      rw [hle]
      exact t.le_shift (n - 1) (n - 1) 0 (add_zero _) _ (t.le_of_isLE _ _)
    have h₂ := (forall_homologyVanishes_shift_iff ψ hD (underlyingEvaluation Z (c i).1) hG hG₀
      ((t.truncLT n).obj (hoObj L)) (n - 1) (m + (n - 1))).1 fun a => h₁ (c i).1 a _ (by omega)
    rw [add_sub_cancel_right] at h₂
    exact h₂
  · intro m hm
    have h₁ := hge _ (t.ge_shift n n 0 (add_zero _) _ (t.ge_of_isGE ((t.truncGE n).obj (hoObj L)) n))
    have h₂ := (forall_homologyVanishes_shift_iff ψ hD (underlyingEvaluation Z (c i).1) hG hG₀
      ((t.truncGE n).obj (hoObj L)) n (m + n)).1 fun a => h₁ (c i) a _ (by omega)
    rw [add_sub_cancel_right] at h₂
    exact h₂

end

variable (ψ)

include ψ

omit [HasZeroObject (hoFunctor.obj (QCoh Z : SSet.{u + 1}))]
  [Preadditive (hoFunctor.obj (QCoh Z : SSet.{u + 1}))]
  [∀ n : ℤ, (shiftFunctor (hoFunctor.obj (QCoh Z : SSet.{u + 1})) n).Additive]
  [Pretriangulated (hoFunctor.obj (QCoh Z : SSet.{u + 1}))] in
/-- Vanishing of homology at a chart of a shifted sheaf is vanishing in a shifted degree. -/
theorem forall_homologyVanishes_valueTuple_shift_iff (y : AffineChart Z)
    (X : hoFunctor.obj (QCoh Z : SSet.{u + 1})) (n m : ℤ) :
    (∀ a, ((valueTuple Z (X⟦n⟧).as.as y.1).obj a).toDGModule.HomologyVanishes m) ↔
      ∀ a, ((valueTuple Z X.as.as y.1).obj a).toDGModule.HomologyVanishes (m - n) := by
  have := (isStableCategory_qcoh Z).quasicategory
  have hev := preservesSmallColimits_underlyingEvaluation Z y.1
  have hM := isStableCategory_underlying_modProj (v := (dgPoints.algebra Z).app _ y.1)
  have := hM.quasicategory
  exact forall_homologyVanishes_shift_iff ψ (isStableCategory_qcoh Z) (underlyingEvaluation Z y.1)
    ((preservesSmallColimits_iff _).1 hev _ fun _ => inferInstance)
    (fun _ hx => isZeroVertex_app_of_preservesSmallColimits hev hM.exists_zero hx) X n m

/-- Coherent sheaves are bounded below for the t-structure read on charts. -/
theorem plus_of_mem_coherentObjects
    (hge : ∀ F, (∀ (y : AffineChart Z) a (n : ℤ), 0 < n →
      ((valueTuple Z F y.1).obj a).toDGModule.HomologyVanishes n) → t.ge 0 (hoObj F))
    {s : (QCoh Z : SSet.{u + 1}) _⦋0⦌} (hs : s ∈ coherentObjects Z) : t.plus (hoObj s) := by
  obtain ⟨⟨b, c, hbc⟩, -⟩ := hs
  refine ⟨-c, ?_⟩
  have : t.IsGE ((hoObj s : hoFunctor.obj (QCoh Z : SSet.{u + 1}))⟦-c⟧) 0 :=
    ⟨hge _ fun y a n hn => (forall_homologyVanishes_valueTuple_shift_iff ψ y (hoObj s) (-c) n).2
      (fun a => hbc y.1 y.2 a _ (Or.inr (by omega))) a⟩
  exact t.isGE_of_shift (hoObj s) (-c) (-c) 0

/-- A sheaf without homology below `-N` at the charts of a cover is `≤ N`. -/
theorem isLE_of_homologyVanishes (hle : ∀ F ∈ connectiveSheaves Z, t.le 0 (hoObj F))
    {ι : Type w} [Finite ι] {c : ι → AffineChart Z}
    (hcov : ∀ x, IsField (pointRing (animatedAlgebras.piZero k) Z.proj x) →
      ∃ i, Nonempty (Edge (c i).1.1.1 x))
    (X : hoFunctor.obj (QCoh Z : SSet.{u + 1})) (N : ℤ)
    (h : ∀ i a, ∀ n < -N, ((valueTuple Z X.as.as (c i).1).obj a).toDGModule.HomologyVanishes n) :
    t.IsLE X N := by
  have : t.IsLE (X⟦N⟧) 0 := ⟨hle _ (mem_connectiveSheaves_of_charts (isEquivalence_toAnimated k)
    hcov _ fun i a n hn => (forall_homologyVanishes_valueTuple_shift_iff ψ (c i) X N n).2
      (fun a => h i a _ (by omega)) a)⟩
  exact t.isLE_of_shift X N N 0

end Prestack

end DerivedGeometry

end
