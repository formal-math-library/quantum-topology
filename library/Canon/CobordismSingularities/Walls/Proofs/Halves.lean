import Canon.CobordismSingularities.DomainWall
import Canon.CobordismSingularities.Test.Proofs.Assembly
import Canon.CobordismSingularities.Walls.Proofs.Deformations
import Canon.CobordismSingularities.Walls.Proofs.Glue
import Canon.CobordismSingularities.Walls.Proofs.Parts
import Canon.CobordismSingularities.Walls.Proofs.Sides

/-!
# The two halves of a bordism with singularities of two points

A bordism of the datum of domain walls has two sides, bordisms with the end of the half-interval
as link; forgetting their strata gives two bordisms with free boundary, exactly collared, with
the same boundary.  They are the two parts of one bordism with a domain wall, and this is the
comparison map.

## Main definitions

* `CobordismSingularities.Walls.halfMap n s`: the half of the side `s`.
* `CobordismSingularities.Walls.comparisonMap n`: the comparison map.

## Main results

* `CobordismSingularities.Walls.comparisonMap_injective`: it is injective.
* `CobordismSingularities.Walls.comparisonMap_mem_modelSub`: it lands in the model.
-/

open CategoryTheory Simplicial Opposite Bundle Set HigherCat HigherBord CobordismLow
  CobordismLow.Local CobordismProgram CobordismProgram.Fold

noncomputable section

namespace CobordismSingularities.Walls

open Test

variable {n m m' l l' : ℕ} {K : Fin (n + 1) → ℕ}

/-! ### The shape -/

/-- The shape of the datum of domain walls. -/
abbrev wallShape (n : ℕ) : SingularityShape (n + 1) 1 := (wallDatum n).toShape

/-- The shape of the end of the half-interval. -/
abbrev endShape (n : ℕ) : SingularityShape (n + 1) 1 := (halfIntervalEnd n).datum.toShape

/-- There are two labels of codimension zero. -/
instance finite_wallShape_label : Finite ((wallShape n).Label 0) := inferInstanceAs (Finite Bool)

/-- There is a label of codimension zero. -/
instance nonempty_wallShape_label : Nonempty ((wallShape n).Label 0) :=
  inferInstanceAs (Nonempty Bool)

/-- There is one label of codimension one. -/
instance uniqueWallShapeLabelOne : Unique ((wallShape n).Label (0 : Fin 1).succ) :=
  inferInstanceAs (Unique PUnit)

/-- The end of the half-interval has one label of codimension zero. -/
instance uniqueEndShapeLabelZero : Unique ((endShape n).Label 0) :=
  uniqueLabelZero (halfIntervalEnd n)

/-- The end of the half-interval has one label of codimension one. -/
instance uniqueEndShapeLabelOne : Unique ((endShape n).Label (0 : Fin 1).succ) :=
  uniqueLabelOne (halfIntervalEnd n)

/-- The places of the two points. -/
def wallPos (s : Bool) : ℕ → ℝ := shiftInf (if s then 0 else 1) 0

/-- The signs of the two frames. -/
def wallSgn (s : Bool) : Bool := !s

/-- The frame of a point of a side is that of the end of the half-interval, flipped by the sign. -/
theorem wallFrame_eq (s : Bool) (v : Fin (n + 1) → ℝ) :
    wallFrame n s v = flipLast n (wallSgn s) (∑ i, v i • halfIntervalFrame n i) := by
  have h : ∀ u : Fin (n + 1) → ℝ, ((WithLp.linearEquiv 2 ℝ (Fin (n + 1) → ℝ)).symm.trans
      (halfIntervalFrame n).repr.symm.toLinearEquiv) u = ∑ i, u i • halfIntervalFrame n i :=
    repr_symm_trans_apply
  rw [wallFrame, LinearEquiv.trans_apply, h]
  cases s
  · refine PiLp.ext fun j => ?_
    rw [flipLast_apply]
    simp only [wallSgn, Bool.not_false, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul,
      Pi.smul_apply, smul_eq_mul]
    have hb : ∀ i, halfIntervalFrame n i j =
        if j = (finRotate (n + 1)).symm i then 1 else 0 := fun i => by
      rw [halfIntervalFrame, OrthonormalBasis.reindex_apply, EuclideanSpace.basisFun_apply,
        PiLp.single_apply]
    have hsum : ∀ u : Fin (n + 1) → ℝ, ∑ i, u i * halfIntervalFrame n i j =
        u (finRotate (n + 1) j) := fun u => by
      rw [Finset.sum_eq_single (finRotate (n + 1) j)]
      · simp [hb]
      · intro i _ hi
        rw [hb, if_neg (fun h => hi (by rw [h, Equiv.apply_symm_apply])), mul_zero]
      · simp
    rw [hsum, hsum]
    by_cases hj : j = Fin.last n
    · subst hj
      simp
    · have h0 : finRotate (n + 1) j ≠ 0 := fun h => hj ((finRotate (n + 1)).injective
        (h.trans finRotate_last.symm))
      have h0' : j + 1 ≠ 0 := by simpa using h0
      simp [hj, h0']
  · refine PiLp.ext fun j => ?_
    rw [flipLast_apply]
    simp [wallSgn]

/-- The links of the datum of domain walls are two signed points. -/
theorem isSignedPointsLink_wallShape (n : ℕ) :
    IsSignedPointsLink (wallShape n) wallPos wallSgn where
  isLink := (wallDatum n).isLink
  finite s := ⟨1, fun p hp => by
    obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hp
    rw [Nat.add_comm]
    rfl⟩
  mem x z hz := by
    obtain ⟨β, hβ⟩ := Set.mem_iUnion.1 hz
    obtain ⟨h1, -, h3, h4⟩ := mem_wallPoints.1 hβ
    have hs : z.2.proj.ofTopology = wallPointSide β := by rw [h4]
    refine ⟨?_, h3.trans (funext fun p => by cases p <;> rfl), ?_⟩
    · rw [h1, hs]
      fin_cases β <;> simp [wallPointSide, wallPos]
    · rw [hs, h4]
      exact wallFrame_eq _ _
  exists_mem x (a : Bool) u := by
    let β : Fin 2 := if a then 0 else 1
    have hs : wallPointSide β = a := by cases a <;> rfl
    obtain ⟨t, ht⟩ : ∃ t : Fin (n + 1) → ℝ, ((t, ExtSimplex.vertex 0) :
        (Fin (n + 1) → ℝ) × ExtSimplex 0) ∈ boxFamily (linkIntervals (n + 1) 0) :=
      ⟨fun d => if (d : ℕ) = 0 then 7 / 8 else 1 / 2, fun d => by
        simp only [linkIntervals, Nat.not_lt_zero, if_false]
        split
        · exact ⟨show (3 / 4 : ℝ) < 7 / 8 by norm_num, show (7 / 8 : ℝ) < 1 by norm_num⟩
        · exact ⟨show (0 : ℝ) < 1 / 2 by norm_num, show (1 / 2 : ℝ) < 1 by norm_num⟩⟩
    refine ⟨(((shiftInf ((β : ℕ) : ℝ) 0, (t, ExtSimplex.vertex 0)), (shiftInf 0 0, u)),
      ⟨WithTopology.toTopology ⊥ (wallPointSide β), wallFrame n (wallPointSide β) u⟩),
        Set.mem_iUnion.2 ⟨β, mem_wallPoints.2 ⟨rfl, ht, rfl, rfl⟩⟩, hs, rfl⟩

/-- The two places qualify as translations. -/
theorem isOffset_wallPos : IsOffset (linkPos (wallPos true)) (linkPos (wallPos false)) :=
  isOffset_linkEmb (by simp)

/-! ### The halves -/

/-- The side of a label, as a map to the bordisms with the end of the half-interval as link. -/
def sideMap (n : ℕ) (s : Bool) : (wallDatum n).bord ⟶ (halfIntervalEnd n).datum.bord where
  app _ :=
    { app := fun _ =>
        { app := fun _ => TypeCat.ofHom (sideTuple (Y := endShape n)
            (isSignedPointsLink_wallShape n) (isPointLink_halfIntervalEnd n) s)
          naturality := fun _ _ f => by
            ext p : 3
            exact sideTuple_spatial (Y := endShape n) (isSignedPointsLink_wallShape n)
              (isPointLink_halfIntervalEnd n) s f.unop.toOrderHom p }
      naturality := fun _ _ g => by
        ext L p : 4
        exact sideTuple_reindex (Y := endShape n) (isSignedPointsLink_wallShape n)
          (isPointLink_halfIntervalEnd n) s (fun d => (g.unop d).toOrderHom) p }
  naturality _ _ f := by
    ext K L p : 6
    exact sideTuple_gamma (Y := endShape n) (isSignedPointsLink_wallShape n)
      (isPointLink_halfIntervalEnd n) s f.hom.toFun p

/-- The half of a label, with free boundary. -/
def halfTuple (s : Bool) (p : (wallShape n).Tuple m K l) :
    StableFrBdryTuple n (n + 1) m K l :=
  forgetTuple (isPointLink_halfIntervalEnd n)
    (sideTuple (isSignedPointsLink_wallShape n) (isPointLink_halfIntervalEnd n) s p)

/-- The half of a label, as a map to the bordisms with free boundary. -/
def halfMap (n : ℕ) (s : Bool) : (wallDatum n).bord ⟶ PBordFrBdryGamma n (n + 1) :=
  sideMap n s ≫ forgetStratum (X := endShape n) (isPointLink_halfIntervalEnd n)

/-- The triples on the hyperplane without first velocity of a graph are those of its wall. -/
theorem mem_iff_mem_wallStratum {L : Type} [Unique L] {H : Set (FrGraph n (n + 1) l)}
    (hH : GraphInf.IsInwardFramed H) {z : FrGraph n (n + 1) l} (h0 : z.1.1.1 0 = 0)
    (hv : z.1.2.1 0 = 0) :
    z ∈ H ↔ frameCoord z (Fin.last n) = 0 ∧
      ((z.1, TotalSpace.mk' _ (WithTopology.toTopology ⊥ default)
        (WithLp.toLp 2 fun i : Fin n => frameCoord z i.castSucc)) :
          StratumGraph (n + 1) 1 L l) ∈ wallStratum L H := by
  have key : frameCoord z (Fin.last n) = 0 →
      ((z.1, TotalSpace.mk' (EuclideanSpace ℝ (Fin (n + 1))) PUnit.unit
        (padValue (WithLp.toLp 2 fun i : Fin n => frameCoord z i.castSucc))) :
          FrGraph n (n + 1) l) = z := fun h => by
    refine Prod.ext rfl (TotalSpace.ext (Subsingleton.elim _ _) (heq_of_eq (PiLp.ext fun j => ?_)))
    induction j using Fin.lastCases with
    | last =>
      show _ = frameCoord z (Fin.last n)
      simpa [padValue] using h.symm
    | cast j =>
      show _ = frameCoord z j.castSucc
      simp [padValue]
  constructor
  · intro hz
    have hl : frameCoord z (Fin.last n) = 0 := sign_eq_zero_iff.1 ((hH z hz h0).trans (by
      rw [hv, sign_zero]))
    exact ⟨hl, h0, (key hl).symm ▸ hz⟩
  · rintro ⟨hl, -, hz⟩
    exact key hl ▸ hz

/-- The two halves have the same boundary. -/
theorem halfTuple_wall (p : (wallShape n).Tuple m K l) (β : Fin m) (z : FrGraph n (n + 1) l)
    (h0 : z.1.1.1 0 = 0) (hv : z.1.2.1 0 = 0) :
    z ∈ (halfTuple true p).1.1.2 β ↔ z ∈ (halfTuple false p).1.1.2 β := by
  have h : ∀ s : Bool, wallStratum ((endShape n).Label (0 : Fin 1).succ)
      ((halfTuple s p).1.1.2 β) = wallLabelled (wallShape n) (endShape n) '' p.1.2 1 β :=
    fun s => ((bulk_spec (isPointLink_halfIntervalEnd n) (sideTuple
      (isSignedPointsLink_wallShape n) (isPointLink_halfIntervalEnd n) s p).2 β).2.2.2).symm
  rw [mem_iff_mem_wallStratum (L := (endShape n).Label (0 : Fin 1).succ) ((halfTuple true p).2 β)
      h0 hv,
    mem_iff_mem_wallStratum (L := (endShape n).Label (0 : Fin 1).succ) ((halfTuple false p).2 β)
      h0 hv, h, h]

/-- The halves are the parts of a bordism with a domain wall. -/
theorem areHalves_halfMap (n : ℕ) : AreHalves (halfMap n true) (halfMap n false) :=
  fun _ _ _ p => exists_glue (halfTuple true p) (halfTuple false p) rfl
    (isCollared_forgetTuple _ _) (isCollared_forgetTuple _ _) (halfTuple_wall p)

/-- **The comparison map**: the bordism with a domain wall with the halves of the two labels as
parts. -/
def comparisonMap (n : ℕ) : (wallDatum n).bord ⟶ PBordFrWallGamma n (n + 1) :=
  glueMap (halfMap n true) (halfMap n false) (areHalves_halfMap n)

variable {M : SegalGamma} {A : (Fin (n + 1) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}

/-- **The comparison map is injective.** -/
theorem comparisonMap_injective :
    Function.Injective ((((comparisonMap n).app M).app A).app L) :=
  glueMap_injective _ fun p q h h' => sideTuple_injective (isSignedPointsLink_wallShape n)
    (isPointLink_halfIntervalEnd n) fun (a : Bool) => by
      refine forgetTuple_injective (isPointLink_halfIntervalEnd n) ?_
      cases a
      · exact h'
      · exact h

/-- The translated halves of a bordism stay apart. -/
theorem halfTuple_separated (p : (wallShape n).Tuple m K l) {β β' : Fin m}
    {z z' : FrGraph n (n + 1) l} (hz : z ∈ (halfTuple true p).1.1.2 β)
    (hz' : z' ∈ (halfTuple false p).1.1.2 β') (hq : z'.1.1.2 = z.1.1.2) :
    z.1.1.1 + linkPos (wallPos true) ≠ z'.1.1.1 + linkPos (wallPos false) := by
  intro e
  obtain ⟨u, hu, rfl⟩ := hz
  obtain ⟨u', hu', rfl⟩ := hz'
  refine Set.disjoint_left.1 (disjoint_lift_sideTuple (isSignedPointsLink_wallShape n)
    (isPointLink_halfIntervalEnd n) p (a := true) (a' := false) (β := β) (β' := β')
    fun h => Bool.false_ne_true (congrArg Prod.fst h).symm) ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      ⟨_, ⟨u', hu', rfl⟩, ?_⟩
  exact Prod.ext e.symm hq

/-- **The comparison map lands in the model.** -/
theorem comparisonMap_mem_modelSub (p : (((wallDatum n).bord.obj M).obj A).obj L) :
    (modelSub n (n + 1) (linkPos (wallPos true)) (linkPos (wallPos false))).Mem (d := (M, A))
      (l := L) ((((comparisonMap n).app M).app A).app L p) := by
  obtain ⟨h, h'⟩ := glueElem_spec (areHalves_halfMap n) p
  refine ⟨(mem_collaredWallSub_iff _).2 ⟨?_, ?_⟩, ?_⟩
  · exact (congrArg (fun q : StableFrBdryTuple n (n + 1) _ _ _ =>
      (Local.Sub.inter (collaredSub n (n + 1)) (supportedSub n (n + 1))).Mem (d := (M, A))
        (l := L) q) h).mpr
          ⟨isCollared_forgetTuple (X := endShape n) (isPointLink_halfIntervalEnd n) _,
        isWallSupported_forgetTuple (X := endShape n) (isPointLink_halfIntervalEnd n) _⟩
  · exact (congrArg (fun q : StableFrBdryTuple n (n + 1) _ _ _ =>
      (Local.Sub.inter (collaredSub n (n + 1)) (supportedSub n (n + 1))).Mem (d := (M, A))
        (l := L) q) h').mpr
          ⟨isCollared_forgetTuple (X := endShape n) (isPointLink_halfIntervalEnd n) _,
        isWallSupported_forgetTuple (X := endShape n) (isPointLink_halfIntervalEnd n) _⟩
  · intro β β' z hz z' hz' hq h0 h0'
    have e : (halfTuple true p).1.1.2 β = _ := (congrArg (fun q => q.1.1.2 β) h).symm
    have e' : (halfTuple false p).1.1.2 β' = _ := (congrArg (fun q => q.1.1.2 β') h').symm
    exact halfTuple_separated p (z := z) (β := β) (β' := β')
      ((Set.ext_iff.1 e z).2 ⟨hz, h0⟩) (z' := reflTriple z')
      ((Set.ext_iff.1 e' (reflTriple z')).2 ⟨⟨z', hz', rfl⟩, neg_nonneg.2 h0'⟩) hq

end CobordismSingularities.Walls
