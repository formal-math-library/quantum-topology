import Canon.Bridge.Proofs.ShadowStateSum.Rows.Germs

/-!
# The legs of a row at a core

At the core of a vertex every sector has been passed, so the leg at which a sector starts lies in
its last triangle.  The two legs of a corner there are opposite strands of one triangle.

## Main definitions

* `Canon.ShadowRow.fullLeg`: a leg with every sector passed.

## Main results

* `Canon.ShadowRow.coreLeg_eq`: the legs of the bundle at the core.
* `Canon.ShadowRow.fullLeg_corner`, `Canon.ShadowRow.fullLeg_pair`,
  `Canon.ShadowRow.fullLeg_true`: opposite legs.
-/

noncomputable section

open Geometry Geometry.SimplicialComplex Canon.GluingSpines

namespace Canon.ShadowRow

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {T : SimplicialComplex ℝ E} (ε : T.RegionOrientation) (F : T.GermFrame)

/-- Corners are symmetric. -/
theorem sameCorner_symm {v : E} {s t : Finset E} (h : T.SameCorner v s t) :
    T.SameCorner v t s := by
  induction h with
  | refl => exact .refl
  | tail _ h ih =>
    obtain ⟨h₁, h₂, h₃, h₄, z, hz, hvz, hs⟩ := h
    exact .head ⟨h₂, h₁, h₄, h₃, z, by rwa [Finset.inter_comm], hvz, hs⟩ ih

/-- The signs at the two ends of a corner are opposite. -/
theorem toFun_eq_iff_of_sameCorner {v a b y y' : E} (ha : T.IsSingularEdge v a)
    (hb : T.IsSingularEdge v b) (hab : a ≠ b) (h₀ : T.IsOrderedFace ![v, a, y])
    (h₁ : T.IsOrderedFace ![v, b, y']) (h : T.SameCorner v {v, a, y} {v, b, y'}) :
    ε.toFun ![v, b, y'] = 1 ↔ ¬ε.toFun ![v, a, y] = 1 := by
  have e := germLeg_eq_negLeg (ι := Unit) (col := fun _ ↦ ()) ε (fun _ _ _ _ ↦ rfl) ha hb hab h₀
    h₁ h
  simp [germLeg, TensorCat.negLeg] at e
  by_cases h1 : ε.toFun ![v, a, y] = 1 <;> by_cases h2 : ε.toFun ![v, b, y'] = 1 <;> simp_all

variable [Nonempty (Triangle T)]

omit [Nonempty (Triangle T)] [DecidableEq E] in
theorem flipStrand_flipStrand (p : Triangle T × Bool) :
    flipStrand (flipStrand p) = p := by
  simp [flipStrand]

open Classical in
/-- A leg with every sector passed. -/
def fullLeg (g : Germ T) (i : Fin 3) : Triangle T × Bool :=
  legStrand ε F g ⟨id, fun i ↦ decide (HasSector ε F g.1.1 g.1.2 i)⟩ i

/-- The legs of the bundle at the core. -/
theorem coreLeg_eq (g : Germ T) (k : Fin 3) :
    coreLeg ε F g k = fullLeg ε F g
      (open Classical in (if IsTurnedGerm F g.1.1 g.1.2 then ![1, 2, 0] else id) k) := by
  classical
  obtain ⟨ho, hp⟩ := stateFrom_zero (decide (IsTurnedGerm F g.1.1 g.1.2))
    (fun i ↦ decide (HasSector ε F g.1.1 g.1.2 i)) (bijective_edgeOrder F g)
  simp only [coreLeg, stateAt, germSteps, fullLeg, legStrand, ho, hp]
  by_cases h : IsTurnedGerm F g.1.1 g.1.2 <;> simp [h]

variable (hK : IsSpineComplex T)
include hK

/-- The two legs of a corner at a core are opposite strands of one triangle. -/
theorem fullLeg_corner {g g' : Germ T} (hv : g'.1.1 = g.1.1) (hne : g.1.2 ≠ g'.1.2) {i i' : Fin 3}
    (hc : T.SameCorner g.1.1 {g.1.1, g.1.2, F.side g.1.1 g.1.2 i}
      {g.1.1, g'.1.2, F.side g.1.1 g'.1.2 i'}) :
    fullLeg ε F g' i' = flipStrand (fullLeg ε F g i) := by
  classical
  obtain ⟨⟨v, x⟩, hx⟩ := g
  obtain ⟨⟨v', x'⟩, hx'⟩ := g'
  obtain rfl : v' = v := hv
  dsimp only at hne hc
  have key : ∀ {x x' : E} (hx : T.IsSingularEdge v' x) (hx' : T.IsSingularEdge v' x') {i i' : Fin 3},
      x ≠ x' → T.SameCorner v' {v', x, F.side v' x i} {v', x', F.side v' x' i'} →
      ε.toFun ![v', x, F.side v' x i] = 1 →
      fullLeg ε F ⟨(v', x'), hx'⟩ i' = flipStrand (fullLeg ε F ⟨(v', x), hx⟩ i) := by
    intro x x' hx hx' i i' hne hc h1
    have h' : ¬ε.toFun ![v', x', F.side v' x' i'] = 1 := fun h ↦
      (toFun_eq_iff_of_sameCorner ε hx hx' hne (F.isOrderedFace_side hx i)
        (F.isOrderedFace_side hx' i') hc).1 h h1
    obtain ⟨e₁, e₂⟩ := sameCorner_chain ε hK hx h1 hx' hne (F.isOrderedFace_side hx' i') hc
    have hns : ¬HasSector ε F v' x' i' := fun h ↦ h' h.1
    have hlen : (if HasSector ε F v' x i then sectorLength ε v' (F.side v' x i)
        else 0) = sectorLength ε v' (F.side v' x i) := by
      split_ifs with h
      · rfl
      · have : ¬0 < sectorLength ε v' (F.side v' x i) := fun c ↦ h ⟨h1, c⟩
        omega
    simp only [fullLeg, legStrand, flipStrand, id, h1, h', decide_false, decide_true,
      decide_eq_true_eq, Bool.not_true, Prod.mk.injEq, and_true]
    rw [hlen, if_neg hns]
    rw [chainTriangle, chainTriangle]
    refine congrArg toTriangle ?_
    rw [← e₁, ← e₂]
    simp [chainPoint, Finset.pair_comm]
  by_cases h1 : ε.toFun ![v', x, F.side v' x i] = 1
  · exact key hx hx' hne hc h1
  · have h' := (toFun_eq_iff_of_sameCorner ε hx hx' hne (F.isOrderedFace_side hx i)
      (F.isOrderedFace_side hx' i') hc).2 h1
    rw [key hx' hx hne.symm (sameCorner_symm hc) h', flipStrand_flipStrand]

/-- The legs of a corner at a vertex of valence two. -/
theorem fullLeg_pair (v : PairVertex T) (j : Fin 3) :
    fullLeg ε F (v.germ F 1) j.rev = flipStrand (fullLeg ε F (v.germ F 0) j) :=
  fullLeg_corner ε F hK (g := v.germ F 0) (g' := v.germ F 1) rfl
    ((injective_of_range_ncard _ (F.pair_spec v.1 v.2).1 v.2).ne (by decide))
    ((F.pair_spec v.1 v.2).2 j)

/-- The legs of a corner at a true vertex. -/
theorem fullLeg_true (v : TrueVertex T) {p q : Fin 4} {i j : Fin 3} (hp : planarTarget p i = q)
    (hq : planarTarget q j = p) :
    fullLeg ε F (v.germ F q) j = flipStrand (fullLeg ε F (v.germ F p) i) :=
  fullLeg_corner ε F hK (g := v.germ F p) (g' := v.germ F q) rfl
    ((injective_of_range_ncard _ (F.quad_spec v.1 v.2).1 v.2).ne fun e ↦ by
      subst e
      exact (by decide : ∀ p i, planarTarget p i ≠ p) p i hp)
    ((F.quad_spec v.1 v.2).2 p q i j hp hq)

omit hK [Nonempty (Triangle T)] in
/-- The germs that a true vertex takes turned and those at the right of its letters `H`. -/
theorem trueGerm_flags (v : TrueVertex T) (p : Fin 4) :
    (IsTurnedGerm F v.1 (F.quadNumbering v.1 p) ↔ 2 ≤ p) ∧
      rightAtCore F v.1 (F.quadNumbering v.1 p) = decide (p = 1 ∨ p = 2) := by
  have hi := injective_of_range_ncard _ (F.quad_spec v.1 v.2).1 v.2
  refine ⟨⟨fun ⟨_, q, hq, e⟩ ↦ hi e ▸ hq, fun h ↦ ⟨v.2, p, h, rfl⟩⟩, ?_⟩
  simp only [rightAtCore, v.2, true_and, hi.eq_iff]
  exact decide_eq_decide.2 (or_congr eq_comm eq_comm)

omit hK [Nonempty (Triangle T)] in
/-- A vertex of valence two takes no germ turned or at the right of a letter `H`. -/
theorem pairGerm_flags (v : PairVertex T) (x : E) :
    ¬IsTurnedGerm F v.1 x ∧ rightAtCore F v.1 x = false := by
  simp [IsTurnedGerm, rightAtCore, v.2]

end Canon.ShadowRow
