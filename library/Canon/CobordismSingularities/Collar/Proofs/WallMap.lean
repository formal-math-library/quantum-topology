import Canon.CobordismSingularities.Reduction.Proofs.Move
import Canon.CobordismSingularities.Test.Proofs.Defs
import Canon.Lemmas.CobordismSingularities.Test.WallSlice
import Canon.Lemmas.Bordism.Higher.StrGammaEmpty
import Canon.Lemmas.HigherCat.Contractible

/-!
# The wall as a map onto framed bordisms of one dimension less

A framed bordism with free boundary of dimension `m + 1` has as its wall a framed bordism of
dimension `m`.  Without the first coordinate of `ℝ^∞`, which vanishes there, the wall is a map of
diagrams.  Under it a bordism off the hyperplane goes to an empty one, and the empty bordisms, with
their intervals, form a part seen as the point.

## Main definitions

* `CobordismSingularities.Collar.wallOff G`: the wall without its first coordinate.
* `CobordismSingularities.Collar.wallMap m d`: the map of diagrams.
* `CobordismSingularities.Collar.emptyTuples m d`: the part of the empty bordisms.
* `CobordismSingularities.Collar.toEmptyTuples m d`: the wall of the included framed bordisms.
-/

open CategoryTheory Simplicial Opposite Bundle HigherCat HigherBord CobordismLow
  CobordismLow.Local
open CobordismProgram.Fold (FrGraph)
open CobordismSingularities.Test (FrGraph' padValue wallGraph bdryDiagram)

noncomputable section

namespace CobordismSingularities.Collar

variable {m d l l' M : ℕ} {k : Fin d → ℕ}

/-- The wall without its first coordinate: the triples which become, with a zero put in front and
the value padded by zero, triples of the graph. -/
def wallOff (G : Set (FrGraph m d l)) : Set (FrGraph' m d l) :=
  {w | (((shiftInf 0 w.1.1.1, w.1.1.2), (shiftInf 0 w.1.2.1, w.1.2.2)),
    TotalSpace.mk' (EuclideanSpace ℝ (Fin (m + 1))) PUnit.unit (padValue w.2.2)) ∈ G}

/-- A bordism moved off the hyperplane has no wall. -/
theorem wallOff_shift (G : Set (FrGraph m d l)) : wallOff (GraphInf.shift 1 '' G) = ∅ := by
  refine Set.eq_empty_of_forall_notMem ?_
  rintro w ⟨z, -, hz⟩
  exact one_ne_zero (congrArg (fun u : FrGraph m d l => u.1.1.1 0) hz : (1 : ℝ) = 0)

/-- The positions of a wall with the first one moved behind the others. -/
def dropZero (r : ℕ) : (Fin (r + 1) → ℝ) →L[ℝ] Fin (r + 1) → ℝ :=
  ContinuousLinearMap.pi fun a =>
    if h : (a : ℕ) < r then
      ContinuousLinearMap.proj (⟨(a : ℕ) + 1, Nat.succ_lt_succ h⟩ : Fin (r + 1))
    else ContinuousLinearMap.proj 0

/-- Moving the first position behind the others is injective. -/
theorem dropZero_injective (r : ℕ) : Function.Injective (dropZero r) := fun v v' h => by
  funext a
  induction a using Fin.cases with
  | zero => simpa [dropZero] using congrFun h (Fin.last r)
  | succ a =>
    have := congrFun h a.castSucc
    simpa [dropZero, a.isLt, Fin.succ] using this

/-- On positions with first entry zero it drops that entry. -/
theorem extendZero_dropZero {r : ℕ} (v : Fin (r + 1) → ℝ) (hv : v 0 = 0) (p : ℕ) :
    extendZero (r + 1) (dropZero r v) p = extendZero (r + 1) v (p + 1) := by
  unfold extendZero dropZero
  rcases lt_trichotomy p r with hp | rfl | hp
  · simp [hp, Nat.lt_succ_of_lt hp]
  · simp [hv]
  · simp [show ¬ p < r + 1 by omega, show ¬ p + 1 < r + 1 by omega]

/-- The move of graphs that drops the first position. -/
def dropTriple {F : Type} {X : Type} {E : X → Type} (z : GraphInf F E d l) : GraphInf F E d l :=
  (((fun p => z.1.1.1 (p + 1), z.1.1.2), (fun p => z.1.2.1 (p + 1), z.1.2.2)), z.2)

/-- A sequence with first entry zero is the shift of its tail. -/
theorem shiftInf_tail {v : ℕ → ℝ} (h : v 0 = 0) : shiftInf 0 (fun p => v (p + 1)) = v := by
  funext p
  cases p with
  | zero => exact h.symm
  | succ p => rfl

/-- The wall of a family that crosses the hyperplane transversally and is inward framed there,
without its first coordinate, is a framed family of one dimension less. -/
theorem exists_strSimplex_wallOff {r : ℕ}
    (σ : StrSimplex (EuclideanSpace ℝ (Fin (m + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (m + 1)))) (r + 1) (m + 1) d k l)
    (htr : GraphInf.IsTransverse σ.I σ.graphInf) (hin : GraphInf.IsInwardFramed σ.graphInf) :
    ∃ τ : StrSimplex (EuclideanSpace ℝ (Fin m))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin m))) (r + 1 + (r + 1)) m d k l,
      τ.I = σ.I ∧ τ.graphInf = wallOff σ.graphInf := by
  obtain ⟨τ₀, hI, hM, hG⟩ := Test.exists_strSimplex_wall σ htr hin
  have hpt : ∀ x ∈ τ₀.M, x.1 0 = 0 := fun x hx => (hM.subset hx).2
  have hvert : ∀ w ∈ τ₀.graphInf, w.1.1.1 0 = 0 ∧ w.1.2.1 0 = 0 := by
    intro w hw
    obtain ⟨h0, hz⟩ := (hG.subset hw : w ∈ wallGraph σ.graphInf)
    refine ⟨h0, ?_⟩
    have hs := hin _ hz h0
    have hlast : GraphInf.lastCoord ((w.1, TotalSpace.mk' (EuclideanSpace ℝ (Fin (m + 1)))
        PUnit.unit (padValue w.2.2)) : FrGraph m d l) = 0 := by
      simp [GraphInf.lastCoord, padValue]
    rw [hlast, sign_zero] at hs
    exact sign_eq_zero_iff.1 hs.symm
  obtain ⟨τ, hτI, hτG⟩ := Reduction.exists_strSimplex_affine (R := r + 1) τ₀
    (A := fun _ => dropZero r) contDiff_const (fun _ => dropZero_injective r)
    (b := fun _ => 0) contDiff_const
    (((dropZero r).lipschitz.isBounded_image τ₀.isBounded).subset (by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨x.1, ⟨x, hx, rfl⟩, (add_zero _).symm⟩))
    (Φ := dropTriple) (fun x hx u hu v => by
      obtain ⟨z, ⟨q, rfl⟩, hz⟩ : ∃ z ∈ τ₀.graphInf,
          z.1 = (x.toInf, (extendZero (r + 1) u.1, u.2)) :=
        ⟨_, ⟨⟨(x, u), hx, hu⟩, rfl⟩, rfl⟩
      have h0 := hvert _ ⟨q, rfl⟩
      rw [hz] at h0
      have hu0 : u.1 0 = 0 := by simpa [extendZero] using h0.2
      have hd : (Reduction.moveVec
          (fun e : Ambient (r + 1) d l => dropZero r e.1 + (0 : Fin (r + 1) → ℝ)) x u).1 =
          dropZero r u.1 := by
        have h : HasFDerivAt (fun e : Ambient (r + 1) d l => dropZero r e.1)
            ((dropZero r).comp (ContinuousLinearMap.fst ℝ (Fin (r + 1) → ℝ)
              ((Fin d → ℝ) × (Fin (l + 1) → ℝ)))) x.toAmbient :=
          ((dropZero r).comp (ContinuousLinearMap.fst ℝ (Fin (r + 1) → ℝ)
            ((Fin d → ℝ) × (Fin (l + 1) → ℝ)))).hasFDerivAt
        simp only [add_zero, Reduction.moveVec, h.fderiv]
        rfl
      refine Prod.ext (Prod.ext (Prod.ext ?_ rfl) (Prod.ext ?_ rfl)) rfl
      · funext p
        simp only [add_zero]
        exact (extendZero_dropZero x.1 (hpt x hx) p).symm
      · funext p
        show extendZero (r + 1) u.1 (p + 1) = extendZero (r + 1) _ p
        rw [hd]
        exact (extendZero_dropZero u.1 hu0 p).symm)
  refine ⟨τ, hτI.trans hI, ?_⟩
  rw [hτG]
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨h1, h2⟩ := hvert z hz
    simp only [wallOff, dropTriple, Set.mem_ofPred_eq, shiftInf_tail h1, shiftInf_tail h2]
    exact (hG.subset hz : z ∈ wallGraph σ.graphInf).2
  · intro hw
    exact ⟨(((shiftInf 0 w.1.1.1, w.1.1.2), (shiftInf 0 w.1.2.1, w.1.2.2)), w.2),
      hG.symm.subset ⟨rfl, hw⟩, rfl⟩

/-- The walls of a tuple form a tuple of framed bordisms. -/
theorem isTuple_wallOff (p : StableFrBdryTuple m d M k l) :
    (∃ r : ℕ, ∀ β : Fin M, ∃ σ : StrSimplex (EuclideanSpace ℝ (Fin m))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin m))) r m d k l,
      σ.I = p.1.1.1 ∧ σ.graphInf = wallOff (p.1.1.2 β)) ∧
    Pairwise (Function.onFun Disjoint fun β =>
      GraphInf.support _ _ (wallOff (p.1.1.2 β))) := by
  obtain ⟨q, hI, htr, hG⟩ := p.1.2
  obtain ⟨⟨r, hσ⟩, hdisj⟩ := q.2
  choose σ₀ hσI hσG using hσ
  choose σ hσI' hσG' using fun β => StrSimplex.exists_graphInf_eq (Nat.le_succ r) (σ₀ β)
  have hI₀ : ∀ β, (σ β).I = p.1.1.1 := fun β => (hσI' β).trans ((hσI β).trans hI)
  have hGσ : ∀ β, (σ β).graphInf = q.1.2 β := fun β => (hσG' β).trans (hσG β)
  have hw : ∀ β, wallOff (p.1.1.2 β) = wallOff (q.1.2 β) := fun β => by
    rw [hG β]
    ext w
    exact ⟨fun h => h.1, fun h => ⟨h, le_refl (0 : ℝ)⟩⟩
  refine ⟨⟨r + 1 + (r + 1), fun β => ?_⟩, fun β β' hne => ?_⟩
  · obtain ⟨τ, hτI, hτG⟩ := exists_strSimplex_wallOff (σ β) (hI₀ β ▸ hGσ β ▸ htr β)
      fun z hz h0 => p.2 β z (hG β ▸ ⟨hGσ β ▸ hz, h0.ge⟩) h0
    exact ⟨τ, hτI.trans (hI₀ β), hτG.trans ((congrArg wallOff (hGσ β)).trans (hw β).symm)⟩
  · show Disjoint (GraphInf.support _ _ (wallOff _)) (GraphInf.support _ _ (wallOff _))
    rw [hw β, hw β']
    refine Set.disjoint_left.2 ?_
    rintro y ⟨w, hw1, rfl⟩ ⟨w', hw2, he⟩
    refine Set.disjoint_left.1 (hdisj hne) ⟨_, hw1, rfl⟩ ⟨_, hw2, ?_⟩
    change w'.1.1 = w.1.1 at he
    show (shiftInf 0 w'.1.1.1, w'.1.1.2) = (shiftInf 0 w.1.1.1, w.1.1.2)
    rw [he]

/-- The walls of a tuple, as a tuple. -/
def wallTuple (p : StableFrBdryTuple m d M k l) :
    StableStrTuple (EuclideanSpace ℝ (Fin m))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin m))) m d M k l :=
  ⟨(p.1.1.1, fun β => wallOff (p.1.1.2 β)), isTuple_wallOff p⟩

variable (m d)

/-- The wall, as a map of diagrams. -/
def wallMap : bdryDiagram m d ⟶ Functor.uncurry.obj (PBordFrGamma m d) where
  app U :=
    { app := fun _ => ↾fun p => wallTuple p
      naturality := fun _ _ _ => ConcreteCategory.hom_ext _ _ fun _ =>
        Subtype.ext (Prod.ext rfl rfl) }
  naturality U V a := by
    ext L p
    refine Subtype.ext (Prod.ext rfl (funext fun β => ?_))
    ext w
    constructor
    · rintro ⟨h, h'⟩
      obtain ⟨β', hβ'⟩ := Set.mem_iUnion.1 h
      obtain ⟨hb, hz⟩ := Set.mem_iUnion.1 hβ'
      exact ⟨Set.mem_iUnion.2 ⟨β', Set.mem_iUnion.2 ⟨hb, hz⟩⟩, h'⟩
    · rintro ⟨h, h'⟩
      obtain ⟨β', hβ'⟩ := Set.mem_iUnion.1 h
      obtain ⟨hb, hz⟩ := Set.mem_iUnion.1 hβ'
      exact ⟨Set.mem_iUnion.2 ⟨β', Set.mem_iUnion.2 ⟨hb, hz⟩⟩, h'⟩

/-- The tuples all whose members are empty. -/
def emptyTuples : Sub (Functor.uncurry.obj (PBordFrGamma m d)) :=
  Sub.ofMem (fun {_ _} p => ∀ β, p.1.2 β = ∅)
    (fun f p h β => by
      refine Set.eq_empty_of_forall_notMem fun z hz => ?_
      have h' : GraphInf.map f.unop.toOrderHom z ∈ p.1.2 β := hz
      rw [h β] at h'
      exact h')
    fun a _ p h β => by
      refine Set.eq_empty_of_forall_notMem fun z hz => ?_
      obtain ⟨β', hβ'⟩ := Set.mem_iUnion.1 hz.1
      have h' := (Set.mem_iUnion.1 hβ').2
      rw [h β'] at h'
      exact h'

/-- The wall of an included framed bordism is empty. -/
def toEmptyTuples :
    Functor.uncurry.obj (PBordFrGamma (m + 1) d) ⟶ (emptyTuples m d).toDiagram :=
  Sub.lift (Functor.uncurry.map (PBordFrBdryGamma.inclusion m d) ≫ wallMap m d) (emptyTuples m d)
    fun _ _ => wallOff_shift _

/-- The wall of the inclusion is the map to the empty bordisms followed by their inclusion. -/
theorem toEmptyTuples_ι : toEmptyTuples m d ≫ (emptyTuples m d).ι =
    Functor.uncurry.map (PBordFrBdryGamma.inclusion m d) ≫ wallMap m d :=
  rfl

/-- The empty bordisms at an index are weakly contractible. -/
theorem isWeakEquivalence_toUnit_emptyTuples (U : Index d) :
    HigherCat.IsWeakEquivalence (CartesianMonoidalCategory.toUnit
      ((emptyTuples m d).toDiagram.obj U)) := by
  let toI : (emptyTuples m d).toDiagram.obj U ⟶ (IntN d).obj U.2 :=
    { app := fun _ => TypeCat.ofHom fun p => p.1.1.1
      naturality := fun _ _ _ => rfl }
  let ofI : (IntN d).obj U.2 ⟶ (emptyTuples m d).toDiagram.obj U :=
    { app := fun L => TypeCat.ofHom fun I =>
        ⟨PBordStrGamma.emptySimplex (EuclideanSpace ℝ (Fin m))
          (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin m))) m U.1 I, fun _ => rfl⟩
      naturality := fun L L' f => by
        ext I
        exact Subtype.ext (Subtype.ext (Prod.ext rfl (funext fun _ => Set.preimage_empty.symm))) }
  refine HigherCat.isWeakEquivalence_toUnit_of_retract toI ofI ?_
    (IntN.isWeakEquivalence_toUnit d U.2)
  ext L p
  exact Subtype.ext (Subtype.ext (Prod.ext rfl (funext fun β => (p.2 β).symm)))

/-- The empty bordisms are locally the point. -/
theorem isLocal_toPoint_emptyTuples :
    IsLocal (CobordismProgram.Retract.toPoint (emptyTuples m d).toDiagram) := by
  refine isLocal_of_levelwise fun U => ?_
  have : IsIso (CartesianMonoidalCategory.toUnit ((CobordismProgram.Retract.point d).obj U)) :=
    ⟨{ app := fun _ => ↾fun _ => CobordismProgram.Retract.pointHom U,
       naturality := fun _ _ _ => rfl },
      SSet.hom_ext fun l => by
        ext x
        exact Subsingleton.elim (α := CobordismProgram.Retract.pointIndex d ⟶ U) _ _,
      CartesianMonoidalCategory.toUnit_unique _ _⟩
  refine HigherCat.IsWeakEquivalence.of_comp_right (isWeakEquivalence_of_isIso
    (CartesianMonoidalCategory.toUnit ((CobordismProgram.Retract.point d).obj U))) ?_
  rw [show (CobordismProgram.Retract.toPoint (emptyTuples m d).toDiagram).app U ≫
    CartesianMonoidalCategory.toUnit ((CobordismProgram.Retract.point d).obj U) =
      CartesianMonoidalCategory.toUnit _ from CartesianMonoidalCategory.toUnit_unique _ _]
  exact isWeakEquivalence_toUnit_emptyTuples m d U

end CobordismSingularities.Collar
