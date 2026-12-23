import Canon.CobordismSingularities.Collar.Proofs.Phi
import Canon.CobordismSingularities.Collar.Proofs.ProductSimplex
import Canon.CobordismSingularities.Collar.Proofs.WallMap

/-!
# The stratum of a label with empty link

When all strata of the link at a label of the greatest codimension are empty, a framed bordism of
the dimension of the stratum, moved to its body coordinates and labelled, is a bordism of the
datum without other strata.  The product of a bordism with free boundary with the link is the
bordism given in this way by its wall.

## Main definitions

* `CobordismSingularities.Collar.IsEmptyLink X x`: the link at `x` has no point.
* `CobordismSingularities.Collar.stratumGraph k a`: the move to the body coordinates, with label.
* `CobordismSingularities.Collar.stratumMap h`: the map of diagrams.

## Main results

* `CobordismSingularities.Collar.phi_eq_wallMap_stratumMap`: they are the bordisms of the walls.
-/

open CategoryTheory Simplicial Opposite Bundle HigherCat HigherBord CobordismLow
  CobordismLow.Local
open CobordismProgram.Fold (FrGraph frameCoord)
open CobordismSingularities.Test (FrGraph' padValue bdryDiagram collaredSub IsCollared)

noncomputable section

namespace CobordismSingularities.Collar

variable {n k l l' : ℕ} {L : Type}

/-- Different body coordinates of the stratum of greatest codimension stay different. -/
theorem injective_wallCoord_succ (k : ℕ) : Function.Injective fun q => wallCoord k (q + 1) :=
  fun _ _ h => Nat.succ_injective (wallCoord_injective k h)

/-- A triple moved to the body coordinates of the stratum, with a label. -/
def stratumGraph (k : ℕ) (a : L) (w : FrGraph' (n - (k + 1)) n l) : StratumGraph n (k + 1) L l :=
  (((push (fun q => wallCoord k (q + 1)) w.1.1.1, w.1.1.2),
    (push (fun q => wallCoord k (q + 1)) w.1.2.1, w.1.2.2)),
    ⟨WithTopology.toTopology ⊥ a, w.2.snd⟩)

/-- The move commutes with changes of the parameter. -/
theorem image_stratumGraph_preimage (a : L) (f : Fin (l' + 1) → Fin (l + 1))
    (G : Set (FrGraph' (n - (k + 1)) n l)) :
    stratumGraph k a '' (GraphInf.map f ⁻¹' G) = GraphInf.map f ⁻¹' (stratumGraph k a '' G) := by
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨_, hw, rfl⟩
  · rintro ⟨w, hw, hz⟩
    refine ⟨(((w.1.1.1, z.1.1.2), w.1.2), w.2), ?_, ?_⟩
    · have e : GraphInf.map f ((((w.1.1.1, z.1.1.2), w.1.2), w.2) : FrGraph' (n - (k + 1)) n l') =
          w := Prod.ext (Prod.ext (Prod.ext rfl
            (congrArg (fun u => u.1.1.2) hz).symm) rfl) rfl
      show GraphInf.map f _ ∈ G
      rw [e]
      exact hw
    · refine Prod.ext (Prod.ext (Prod.ext ?_ rfl) ?_) ?_
      · exact congrArg (fun u => u.1.1.1) hz
      · exact congrArg (fun u => u.1.2) hz
      · exact (congrArg Prod.snd hz :)

/-- Framed tuples moved to body coordinates are strata without corners. -/
theorem isStratum_stratumGraph (a : L) {M : ℕ} {K : Fin n → ℕ}
    (p : StableStrTuple (EuclideanSpace ℝ (Fin (n - (k + 1))))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n - (k + 1))))) (n - (k + 1)) n M K l) :
    IsStratum 0 p.1.1 fun β => stratumGraph k a '' p.1.2 β := by
  let ι : ℕ → ℕ := fun q => wallCoord k (q + 1)
  have hι : ι.Injective := injective_wallCoord_succ k
  obtain ⟨p', hI, hG⟩ := Reduction.exists_stableStrTuple_map p
    (Φ := fun z => (((push ι z.1.1.1, z.1.1.2), (push ι z.1.2.1, z.1.2.2)), z.2))
    (fun y => (push ι y.1, y.2)) (fun _ => rfl)
    (fun y _ y' _ h => Prod.ext (funext fun q => by
      rw [← push_apply hι y.1 q, ← push_apply hι y'.1 q]
      exact congrFun (congrArg Prod.fst h) (ι q)) (congrArg Prod.snd h :)) fun r =>
    ⟨r + ((Finset.range r).sup ι + 1), fun σ _ _ => by
      let N := (Finset.range r).sup ι + 1
      have hN : ∀ q, q < r → ι q < N := fun q hq =>
        Nat.lt_succ_of_le (Finset.le_sup (f := ι) (Finset.mem_range.2 hq))
      refine Reduction.exists_strSimplex_affine (R := N) σ
        (A := fun _ => place ι r N) contDiff_const (fun _ v v' h => ?_)
        (b := fun _ => 0) contDiff_const ?_ ?_
      · funext q
        have := congrFun h ⟨ι q, hN q q.2⟩
        rwa [place_apply_mem hι v _ q rfl, place_apply_mem hι v' _ q rfl] at this
      · exact ((place ι r N).lipschitz.isBounded_image σ.isBounded).subset (by
          rintro _ ⟨x, hx, rfl⟩
          exact ⟨x.1, ⟨x, hx, rfl⟩, (add_zero _).symm⟩)
      · intro x _ u _ v
        have hd : (Reduction.moveVec
            (fun e : Ambient r n l => place ι r N e.1 + (0 : Fin N → ℝ)) x u).1 =
            place ι r N u.1 := by
          have h : HasFDerivAt (fun e : Ambient r n l => place ι r N e.1)
              ((place ι r N).comp (ContinuousLinearMap.fst ℝ (Fin r → ℝ)
                ((Fin n → ℝ) × (Fin (l + 1) → ℝ)))) x.toAmbient :=
            ((place ι r N).comp (ContinuousLinearMap.fst ℝ (Fin r → ℝ)
              ((Fin n → ℝ) × (Fin (l + 1) → ℝ)))).hasFDerivAt
          simp only [add_zero, Reduction.moveVec, h.fderiv]
          rfl
        refine Prod.ext (Prod.ext (Prod.ext ?_ rfl) (Prod.ext ?_ rfl)) rfl
        · simp only [add_zero]
          exact (extendZero_place hι hN x.1).symm
        · exact ((congrArg (extendZero N) hd).trans (extendZero_place hι hN u.1)).symm⟩
  have h := isStratum_label (j := k + 1) a p'
  simp only [hG, Set.image_image] at h
  exact hI ▸ h

variable (X : SingularityDatum n (k + 1)) (x : X.Label (Fin.last (k + 1)))

/-- The link at `x` has no point. -/
def IsEmptyLink : Prop := ∀ j, X.link (Fin.last k) x j = ∅

/-- The strata given by a framed bordism of the dimension of the stratum at `x`: its moved copy
with the label `x`, and nothing else. -/
def stratumGraphs (G : Set (FrGraph' (n - (k + 1)) n l)) :
    ∀ j : Fin (k + 2), Set (X.toShape.Graph j l) :=
  Fin.lastCases (stratumGraph k x '' G) fun _ => ∅

/-- The deepest stratum is the moved copy of the framed bordism. -/
theorem stratumGraphs_last (G : Set (FrGraph' (n - (k + 1)) n l)) :
    stratumGraphs X x G (Fin.last (k + 1)) = stratumGraph k x '' G :=
  Fin.lastCases_last

/-- The other strata are empty. -/
theorem stratumGraphs_castSucc (G : Set (FrGraph' (n - (k + 1)) n l)) (j : Fin (k + 1)) :
    stratumGraphs X x G j.castSucc = ∅ :=
  Fin.lastCases_castSucc _

variable {X x}

/-- They form a bordism of the datum when the link is empty. -/
theorem isTuple_stratumGraphs (hE : IsEmptyLink X x) {M : ℕ} {K : Fin n → ℕ}
    (p : StableStrTuple (EuclideanSpace ℝ (Fin (n - (k + 1))))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n - (k + 1))))) (n - (k + 1)) n M K l) :
    X.toShape.IsTuple p.1.1 fun j β => stratumGraphs X x (p.1.2 β) j := by
  refine ⟨fun j => ?_, ⟨fun j β z hz q hq => ?_, fun i j β => ?_⟩, X.isLink, X.length_le⟩
  · induction j using Fin.lastCases with
    | last =>
      simp only [stratumGraphs_last, Fin.val_last, Nat.sub_self]
      exact isStratum_stratumGraph x p
    | cast j =>
      simp only [stratumGraphs_castSucc]
      exact isStratum_empty _
  · induction j using Fin.lastCases with
    | last =>
      obtain ⟨w, -, rfl⟩ := (stratumGraphs_last X x _).subset hz
      have hq' : q ∉ Set.range fun q => wallCoord k (q + 1) := by
        rintro ⟨q', rfl⟩
        exact hq (wallCoord_succ_mem_stratumCoords le_rfl q')
      exact ⟨push_apply_of_notMem hq' _, push_apply_of_notMem hq' _⟩
    | cast j =>
      exact ((stratumGraphs_castSucc X x _ j).subset hz).elim
  · refine ⟨fun _ => 1, continuousOn_const, fun _ _ => one_pos, fun z _ => ?_⟩
    refine iff_of_false (fun hz =>
      (stratumGraphs_castSucc X x _ (j.castLE (Nat.succ_le_of_lt i.isLt))).subset hz) ?_
    rintro ⟨zS, hS, zE, hzE, -⟩
    induction i using Fin.lastCases with
    | last =>
      obtain ⟨w, -, hw⟩ : zS ∈ stratumGraph k x '' p.1.2 β :=
        (stratumGraphs_last X x _).subset hS
      have hlab : zS.2.proj.ofTopology = x := by rw [← hw]; rfl
      rw [hlab] at hzE
      exact (hE j).subset hzE
    | cast i =>
      have hS' : zS ∈ stratumGraphs X x (p.1.2 β) i.succ.castSucc := hS
      rw [stratumGraphs_castSucc] at hS'
      exact hS'

/-- The framed bordisms of the dimension of the stratum as bordisms of the datum. -/
def stratumMap (hE : IsEmptyLink X x) :
    Functor.uncurry.obj (PBordFrGamma (n - (k + 1)) n) ⟶ Functor.uncurry.obj X.bord where
  app U :=
    { app := fun L => ↾fun p =>
        ⟨(p.1.1, fun j β => stratumGraphs X x (p.1.2 β) j), isTuple_stratumGraphs hE p⟩
      naturality := fun L L' f => by
        ext p : 3
        refine Subtype.ext (Prod.ext rfl (funext fun j => funext fun β => ?_))
        induction j using Fin.lastCases with
        | last =>
          show stratumGraphs X x _ _ = GraphInf.map _ ⁻¹' stratumGraphs X x _ _
          rw [stratumGraphs_last, stratumGraphs_last]
          exact image_stratumGraph_preimage x _ _
        | cast j =>
          show stratumGraphs X x _ _ = GraphInf.map _ ⁻¹' stratumGraphs X x _ _
          rw [stratumGraphs_castSucc, stratumGraphs_castSucc, Set.preimage_empty] }
  naturality U U' a := by
    ext L p : 4
    refine Subtype.ext (Prod.ext rfl (funext fun j => funext fun β => ?_))
    induction j using Fin.lastCases with
    | last =>
      refine (stratumGraphs_last X x _).trans ?_
      refine (Set.image_inter_preimage (stratumGraph k x) _
        {z : StratumGraph n (k + 1) (X.Label (Fin.last (k + 1))) _ |
          z.1.1.2 ∈ boxFamily fun d => (p.1.1 d).reindex (a.2.unop d).toOrderHom}).trans
        (congrArg (· ∩ _) ?_)
      refine (Set.image_iUnion₂ _ _).trans (Set.iUnion₂_congr fun β' _ => ?_)
      exact (stratumGraphs_last X x _).symm
    | cast j =>
      refine (stratumGraphs_castSucc X x _ j).trans (Set.eq_empty_of_forall_notMem ?_).symm
      rintro z ⟨hz, -⟩
      obtain ⟨β', hβ'⟩ := Set.mem_iUnion.1 hz
      exact (stratumGraphs_castSucc X x _ j).subset (Set.mem_iUnion.1 hβ').2

/-- The move to the body coordinates keeps all of a triple. -/
theorem stratumGraph_injective (a : L) :
    Function.Injective (stratumGraph (n := n) (l := l) k a) := by
  intro w w' h
  have hpush : ∀ v v' : ℕ → ℝ, push (fun q => wallCoord k (q + 1)) v =
      push (fun q => wallCoord k (q + 1)) v' → v = v' := fun v v' e => funext fun q => by
    rw [← push_apply (injective_wallCoord_succ k) v q,
      ← push_apply (injective_wallCoord_succ k) v' q, e]
  refine Prod.ext (Prod.ext (Prod.ext (hpush _ _ (congrArg (fun u => u.1.1.1) h :))
    (congrArg (fun u => u.1.1.2) h :)) (Prod.ext (hpush _ _ (congrArg (fun u => u.1.2.1) h :))
      (congrArg (fun u => u.1.2.2) h :))) ?_
  exact TotalSpace.ext rfl (heq_of_eq (congrArg (fun u => u.2.snd) h :))

/-- A framed bordism of the dimension of the stratum is determined by its bordism of the datum. -/
theorem injective_stratumMap (hE : IsEmptyLink X x) {U : Index n} {L : SimplexCategoryᵒᵖ} :
    Function.Injective (((stratumMap hE).app U).app L) := by
  intro p q e
  have e' := Subtype.ext_iff.1 e
  refine Subtype.ext (Prod.ext (congrArg Prod.fst e' :) (funext fun β => ?_))
  refine (stratumGraph_injective (k := k) x).image_injective ?_
  rw [← stratumGraphs_last X x, ← stratumGraphs_last X x]
  exact congrFun (congrFun (congrArg Prod.snd e' :) (Fin.last (k + 1))) β

/-- A sequence that starts with zero, moved with the radial coordinate, is its tail moved to the
body coordinates. -/
theorem push_wallCoord_eq (k : ℕ) {v : ℕ → ℝ} (h : v 0 = 0) :
    push (wallCoord k) v = push (fun q => wallCoord k (q + 1)) fun q => v (q + 1) := by
  funext q
  by_cases hq : q ∈ Set.range fun q => wallCoord k (q + 1)
  · obtain ⟨q', rfl⟩ := hq
    rw [push_apply (wallCoord_injective k), push_apply (injective_wallCoord_succ k)]
  · rw [push_apply_of_notMem hq]
    by_cases hq' : q ∈ Set.range (wallCoord k)
    · obtain ⟨q', rfl⟩ := hq'
      cases q' with
      | zero => rw [push_apply (wallCoord_injective k), h]
      | succ q' => exact absurd ⟨q', rfl⟩ hq
    · rw [push_apply_of_notMem hq']

/-- The labelled wall of an inward framed graph is its wall without the radial coordinate, moved
to the body coordinates and labelled. -/
theorem wallPart_wallCoord (a : L) {GW : Set (FrGraph (n - (k + 1)) n l)}
    (hin : GraphInf.IsInwardFramed GW) :
    wallPart (wallCoord k) (WithTopology.toTopology ⊥ a) GW =
      stratumGraph k a '' wallOff GW := by
  ext z
  constructor
  · rintro ⟨zW, hW, h0, hv, h1, h2, h3, h4⟩
    have hlast : frameCoord zW (Fin.last _) = 0 := by
      have hs := hin zW hW h0
      rw [hv, sign_zero] at hs
      exact sign_eq_zero_iff.1 (by simpa [GraphInf.lastCoord, frameCoord] using hs)
    refine ⟨(((fun q => zW.1.1.1 (q + 1), zW.1.1.2), (fun q => zW.1.2.1 (q + 1), zW.1.2.2)),
      TotalSpace.mk' _ PUnit.unit z.2.snd), ?_, ?_⟩
    · show _ ∈ GW
      rw [shiftInf_tail h0, shiftInf_tail hv]
      refine cast (congrArg (· ∈ GW) ?_) hW
      refine Prod.ext rfl (TotalSpace.ext rfl (heq_of_eq (PiLp.ext fun i => ?_)))
      refine Fin.lastCases ?_ (fun q => ?_) i
      · simpa [padValue, frameCoord] using hlast
      · simpa [padValue, frameCoord] using (h4 q).symm
    · refine Prod.ext (Prod.ext ?_ ?_) (TotalSpace.ext h3.symm HEq.rfl)
      · rw [h1, push_wallCoord_eq k h0]
        rfl
      · rw [h2, push_wallCoord_eq k hv]
        rfl
  · rintro ⟨w, hw, rfl⟩
    refine ⟨_, hw, rfl, rfl, Prod.ext ?_ rfl, Prod.ext ?_ rfl, rfl, fun q => ?_⟩
    · exact (push_wallCoord_eq k (v := shiftInf 0 w.1.1.1) rfl).symm
    · exact (push_wallCoord_eq k (v := shiftInf 0 w.1.2.1) rfl).symm
    · simp [stratumGraph, padValue, frameCoord]

/-- The product with an empty link is given by the wall. -/
theorem phiGraphs_eq_stratumGraphs (hE : IsEmptyLink X x)
    {GW : Set (FrGraph (n - (k + 1)) n l)} (hin : GraphInf.IsInwardFramed GW) (j : Fin (k + 2)) :
    phiGraphs X x GW j = stratumGraphs X x (wallOff GW) j := by
  induction j using Fin.lastCases with
  | last =>
    rw [phiGraphs_last, stratumGraphs_last]
    exact wallPart_wallCoord x hin
  | cast j =>
    rw [phiGraphs_castSucc, stratumGraphs_castSucc]
    refine Set.eq_empty_of_forall_notMem ?_
    rintro z ⟨-, -, zE, hzE, -⟩
    rw [hE j] at hzE
    exact hzE

/-- **The product with an empty link** is the wall followed by the stratum at the label. -/
theorem phi_eq_wallMap_stratumMap (hE : IsEmptyLink X x) (h : IsProductLabel X x) :
    phi h = (collaredSub (n - (k + 1)) n).ι ≫ wallMap (n - (k + 1)) n ≫ stratumMap hE := by
  ext U L p
  refine Subtype.ext (Prod.ext rfl (funext fun j => funext fun β => ?_))
  exact phiGraphs_eq_stratumGraphs hE (p.1.2 β) j

end CobordismSingularities.Collar
