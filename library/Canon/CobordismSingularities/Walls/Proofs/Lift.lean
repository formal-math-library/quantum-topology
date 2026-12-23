import Canon.CobordismSingularities.Test.Proofs.Comparison
import Canon.CobordismSingularities.Walls.Proofs.Halves

/-!
# Every bordism of the model comes from two points as link

The two parts of a bordism of the model lift to bordisms with the end of the half-interval as
link; these have the same stratum of codimension one and, put at the two places, are disjoint, so
they are the sides of one bordism of the datum of domain walls.  Hence the comparison map is a
weak equivalence at every index.

## Main results

* `CobordismSingularities.Walls.range_comparisonMap`: the image of the comparison map.
* `CobordismSingularities.Walls.isWeakEquivalence_comparisonMap`: it is a weak equivalence.
-/

open CategoryTheory Simplicial Opposite Bundle Set HigherCat HigherBord CobordismLow
  CobordismLow.Local CobordismProgram CobordismProgram.Fold

noncomputable section

namespace CobordismSingularities.Walls

open Test

variable {n m l : ℕ} {K : Fin (n + 1) → ℕ}

/-- A tuple with free boundary with collars, as a bordism with the end of the half-interval as
link. -/
def liftHalf (P : StableFrBdryTuple n (n + 1) m K l) (hc : ∀ β, IsCollared P.1.1.1 (P.1.1.2 β))
    (hs : ∀ β, IsWallSupported (P.1.1.2 β)) : (endShape n).Tuple m K l :=
  ⟨(P.1.1.1, freeStrata (endShape n) P.1.1.2),
    isTuple_ofFree (isPointLink_halfIntervalEnd n) P hc hs⟩

/-- The two parts of a bordism with a domain wall have the same wall. -/
theorem wallStratum_plus_reflTuple (q : StableWallTuple n (n + 1) m K l) (L : Type) (β : Fin m) :
    wallStratum L ((reflTuple q).plus.1.1.2 β) = wallStratum L (q.plus.1.1.2 β) := by
  ext w
  refine and_congr_right fun h0 => ?_
  have hl : ∀ a : EuclideanSpace ℝ (Fin n), padValue a (Fin.last n) = 0 := fun a => by
    simp [padValue]
  have h2 : ∀ u : FrGraph n (n + 1) l, u.1.1.1 0 = 0 → frameCoord u (Fin.last n) = 0 →
      u ∈ q.1.1.2 β → reflTriple u = u := fun u hu0 hul hu => by
    have hv : u.1.2.1 0 = 0 := sign_eq_zero_iff.1 (((q.2 β).2 u hu hu0).symm.trans (by
      rw [show GraphInf.lastCoord u = 0 from hul, sign_zero]))
    refine Prod.ext (Prod.ext (Prod.ext ?_ rfl) (Prod.ext ?_ rfl))
      (TotalSpace.ext (Subsingleton.elim _ _) (heq_of_eq ?_))
    · funext i
      by_cases hi : i = 0 <;> simp [reflTriple, reflSeq, hi, hu0]
    · funext i
      by_cases hi : i = 0 <;> simp [reflTriple, reflSeq, hi, hv]
    · show negLast n (frameCoord u) = frameCoord u
      rw [negLast_apply, hul]
      simp
  constructor
  · rintro ⟨⟨u, hu, e⟩, h⟩
    have he := congrArg reflTriple e
    rw [reflTriple_reflTriple] at he
    have hu0 : u.1.1.1 0 = 0 := by
      rw [he]
      exact neg_eq_zero.2 h0
    have hul : frameCoord u (Fin.last n) = 0 := by
      show GraphInf.lastCoord u = 0
      rw [he, lastCoord_reflTriple, neg_eq_zero]
      exact hl _
    rw [h2 u hu0 hul hu] at e
    exact ⟨e ▸ hu, h⟩
  · rintro ⟨hu, h⟩
    exact ⟨⟨_, hu, h2 _ h0 (hl _) hu⟩, h⟩

/-- A separated bordism with a domain wall has its parts disjoint at the two places. -/
theorem disjoint_lift_parts (q : StableWallTuple n (n + 1) m K l)
    (hsep : IsSeparated n (n + 1) (linkPos (wallPos true)) (linkPos (wallPos false)) q.1.1.2)
    {P : Bool → StableFrBdryTuple n (n + 1) m K l} (ht : P true = q.plus)
    (hf : P false = (reflTuple q).plus) (a a' : Bool) (β β' : Fin m) (hne : (a, β) ≠ (a', β')) :
    Disjoint ((fun z : (wallShape n).Graph 0 l => z.1.1) '' (liftTriple wallPos wallSgn a ''
        (unlabel ⁻¹' (P a).1.1.2 β : Set ((endShape n).Graph 0 l))))
      ((fun z : (wallShape n).Graph 0 l => z.1.1) '' (liftTriple wallPos wallSgn a' ''
        (unlabel ⁻¹' (P a').1.1.2 β' : Set ((endShape n).Graph 0 l)))) := by
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩ ⟨_, ⟨u', hu', rfl⟩, e⟩
  have hq : u'.1.1.2 = u.1.1.2 := (congrArg Prod.snd e :)
  have hx : u'.1.1.1 + linkPos (wallPos a') = u.1.1.1 + linkPos (wallPos a) :=
    (congrArg Prod.fst e :)
  have hcross : ∀ (γ γ' : Fin m) (z z' : (endShape n).Graph 0 l),
      unlabel z ∈ (P true).1.1.2 γ → unlabel z' ∈ (P false).1.1.2 γ' → z'.1.1.2 = z.1.1.2 →
      z.1.1.1 + linkPos (wallPos true) ≠ z'.1.1.1 + linkPos (wallPos false) := by
    intro γ γ' z z' hz hz' hqz
    rw [ht] at hz
    rw [hf] at hz'
    obtain ⟨⟨v, hv, he⟩, h0'⟩ := hz'
    have he' : v = reflTriple (unlabel z') := by rw [← he, reflTriple_reflTriple]
    subst he'
    have h := hsep γ γ' _ hz.1 _ hv hqz hz.2 (neg_nonpos.2 h0')
    change z.1.1.1 + _ ≠ reflSeq (reflSeq z'.1.1.1) + _ at h
    rwa [reflSeq_reflSeq] at h
  by_cases hab : a' = a
  · subst hab
    have hββ' : β ≠ β' := fun h => hne (by rw [h])
    have hx' : u'.1.1.1 = u.1.1.1 := add_right_cancel hx
    obtain ⟨q', -, -, hG⟩ := (P a').1.2
    have hd := q'.2.2 hββ'
    exact Set.disjoint_left.1 hd ⟨_, ((Set.ext_iff.1 (hG β) _).1 hu).1, rfl⟩
      ⟨_, ((Set.ext_iff.1 (hG β') _).1 hu').1, Prod.ext hx' hq⟩
  · cases a <;> cases a'
    · exact absurd rfl hab
    · exact hcross β' β u' u hu' hu hq.symm hx
    · exact hcross β β' u u' hu hu' hq hx.symm
    · exact absurd rfl hab

variable {M : SegalGamma} {A : (Fin (n + 1) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}

/-- **Every bordism of the model is the image of one of the datum.** -/
theorem exists_comparisonMap_eq (q : (((PBordFrWallGamma n (n + 1)).obj M).obj A).obj L)
    (h : (modelSub n (n + 1) (linkPos (wallPos true)) (linkPos (wallPos false))).Mem (d := (M, A))
      (l := L) q) :
    ∃ p, (((comparisonMap n).app M).app A).app L p = q := by
  obtain ⟨⟨⟨hc, hs⟩, ⟨hc', hs'⟩⟩, hsep⟩ := h
  let P : Bool → StableFrBdryTuple n (n + 1) M (fun i => (A.unop i).len) L.unop.len := fun s =>
    if s then StableWallTuple.plus q else StableWallTuple.plus (reflTuple q)
  have hPc : ∀ s β, IsCollared (P s).1.1.1 ((P s).1.1.2 β) := Bool.rec hc' hc
  have hPs : ∀ s β, IsWallSupported ((P s).1.1.2 β) := Bool.rec hs' hs
  let t : (wallShape n).Label 0 → (endShape n).Tuple M (fun i => (A.unop i).len) L.unop.len :=
    fun s => liftHalf (P s) (hPc s) (hPs s)
  have hI : ∀ s, (t s).1.1 = q.1.1.1 := Bool.rec rfl rfl
  have hW : ∀ s, (t s).1.2 1 = fun β => wallStratum ((endShape n).Label 1) (q.plus.1.1.2 β) :=
    Bool.rec (funext fun β => wallStratum_plus_reflTuple q _ β) rfl
  refine ⟨unionTuple (isSignedPointsLink_wallShape n) (isPointLink_halfIntervalEnd n) t q.1.1.1 hI
    _ hW (disjoint_lift_parts q hsep (P := P) rfl rfl), glueMap_eq _ ?_ ?_⟩
  · exact ((congrArg (forgetTuple (isPointLink_halfIntervalEnd n))
      (sideTuple_unionTuple (isSignedPointsLink_wallShape n) (isPointLink_halfIntervalEnd n) t
        q.1.1.1 hI _ hW (disjoint_lift_parts q hsep (P := P) rfl rfl) true)).trans
      (forgetTuple_ofFree (isPointLink_halfIntervalEnd n) (P true) (hPc true) (hPs true))).symm
  · exact ((congrArg (forgetTuple (isPointLink_halfIntervalEnd n))
      (sideTuple_unionTuple (isSignedPointsLink_wallShape n) (isPointLink_halfIntervalEnd n) t
        q.1.1.1 hI _ hW (disjoint_lift_parts q hsep (P := P) rfl rfl) false)).trans
      (forgetTuple_ofFree (isPointLink_halfIntervalEnd n) (P false) (hPc false) (hPs false))).symm

/-- **The image of the comparison map is the model.** -/
theorem range_comparisonMap :
    Set.range ((((comparisonMap n).app M).app A).app L) =
      ((modelSub n (n + 1) (linkPos (wallPos true)) (linkPos (wallPos false))).set (M, A)).obj L :=
  Set.Subset.antisymm (Set.range_subset_iff.2 fun p => comparisonMap_mem_modelSub p)
    fun q hq => exists_comparisonMap_eq q hq

variable (M A) in
/-- **The comparison map is a weak equivalence** at every index. -/
theorem isWeakEquivalence_comparisonMap :
    IsWeakEquivalence (((comparisonMap n).app M).app A) :=
  isWeakEquivalence_of_range_modelSub isOffset_wallPos (a := (M, A)) _
    (fun _ => comparisonMap_injective) fun _ => range_comparisonMap

end CobordismSingularities.Walls
