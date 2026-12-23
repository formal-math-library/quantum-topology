import Canon.KhovanovRozansky.CobordismMap.Witnesses.Monogon
import Canon.Lemmas.KhovanovRozansky.ArcsInside
import Canon.Lemmas.KhovanovRozansky.ChiConstantTerm

/-!
# The first Reidemeister move in its disc

The matching with one arc of the circle inside the disc is made by the kink step, and cutting the
complex of the kink off to its oriented resolution is no morphism inside that disc, for the tests of
the maps assigned to movies.
-/

noncomputable section

namespace KhovanovRozansky.Test

open CategoryTheory MatrixFactorization MvPolynomial

open scoped DirectSum

attribute [local instance] isEmpty_position uniquePosition isEmpty_markVar isEmpty_minimalVar
    isEmpty_dart_circles

variable (n : ℕ)

/-- The lemmas on the first Reidemeister move are about the matching of `kinkStep`. -/
theorem kinkMove_matching_eq : KinkMove.matching = monogonMatching := by
  refine congrArg (fun M => (⟨circleMarking 1 2, monogonMarking, monogonPositions, M⟩ :
    DiscMatching (circles 1) kink)) (PEquiv.ext fun x => ?_)
  obtain ⟨r, rfl⟩ := circle_marks x
  exact congrArg (fun i => some (KinkMove.outerMark i)) (KinkMove.circleMarkNumber_eq r)

/-- The matching of the move is made by `kinkStep`. -/
theorem isMadeBy_kinkMove : KinkMove.matching.IsMadeBy kinkStep := by
  rw [kinkMove_matching_eq]
  exact isMadeBy_monogon rfl fun _ _ _ => trivial

open KinkMove in
/-- On the disc of the move every mark of the circle is on the boundary, so that a morphism linear
over the outside is local. -/
theorem isLocalMorphism_kinkMove {p : ZMod 2} {h q : ℤ}
    {f : circleMarks.Chain n →ₗ[ℚ] kinkMarks.Chain n} (hf : matching.IsInsideMap n p h q f) :
    matching.IsLocalMorphism n p h q f := by
  have hL := isMadeBy_kinkMove
  refine ⟨fun r r' hr => ⟨(hL.2.2.1 r r' hr).1, (hL.2.2.1 r r' hr).2.1⟩, hL.2.2.2.1, hL.2.2.2.2.1,
    hf, fun x x' _ hx => absurd ?_ (hx (.inr (.inl (circleArc 1))) ?_)⟩
  · have hg : circleMarks.linkArcs.get (circleArc 1) =
        (KinkMove.circleMark 1, KinkMove.circleMark 0) := rfl
    show x ∈ [(circleMarks.linkArcs.get (circleArc 1)).1,
      (circleMarks.linkArcs.get (circleArc 1)).2]
    rw [hg]
    obtain ⟨i, rfl⟩ := circle_mark x
    fin_cases i <;> simp
  · change positions _ = none
    simp [positions, PEquiv.single, circleArc]

/-- Property. A matching has its own disc. -/
theorem hasDiscOf_self {X Y : Σ P : Diagram.PD, P.Orientation} (L : DiscMatching X Y) :
    L.HasDiscOf L :=
  ⟨fun _ _ => Iff.rfl, fun _ _ _ h => h, fun x x' h => ⟨x, x', h, rfl, rfl⟩⟩

section EdgeHomotopy

variable {n : ℕ}

open KinkMove in
/-- The cut-off of the complex of the kink to the oriented resolution of its crossing. -/
def kinkCutoff (n : ℕ) : kinkMarks.Chain n →ₗ[ℚ] kinkMarks.Chain n :=
  ofKinkCoord n ∘ₗ LinearMap.pi fun b => LinearMap.pi fun e =>
    bif b then 0 else kinkCoord n false e

open KinkMove in
theorem kinkCoord_kinkCutoff (v : kinkMarks.Chain n) (b : Bool) (e : Fin 2) :
    kinkCoord n b e (kinkCutoff n v) = bif b then 0 else kinkCoord n false e v := by
  rw [kinkCutoff, LinearMap.comp_apply, kinkCoord_ofKinkCoord]
  cases b <;> rfl

open KinkMove in
theorem hasTridegree_kinkCutoff {ε : ZMod 2} {i j : ℤ} {v : kinkMarks.Chain n}
    (hv : kinkMarks.HasTridegree n ε i j v) :
    kinkMarks.HasTridegree n ε i j (kinkCutoff n v) :=
  (kink_hasTridegree_iff n ε i j _).2 fun b e y => by
    rw [kinkCoord_kinkCutoff]
    cases b
    · exact (kink_hasTridegree_iff n ε i j v).1 hv false e y
    · simp [HasDegree.zero]

open KinkMove in
theorem factorDifferential_kinkCutoff (v : kinkMarks.Chain n) :
    kinkMarks.factorDifferential n (kinkCutoff n v) =
      kinkCutoff n (kinkMarks.factorDifferential n v) :=
  kink_ext n fun c e => funext fun y => by
    rw [kinkCoord_kinkCutoff, kinkCoord_factorDifferential, kinkCoord_factorDifferential]
    cases c
    · simp [kinkCoord_kinkCutoff]
    · rcases y with y | y <;> fin_cases y <;> simp [kinkCoord_kinkCutoff, Curl.LoopData.dOne]

open KinkMove in
/-- The two basis elements with which `wideCycle` is a cycle in the resolution with a wide edge. -/
def wideCycle (n : ℕ) : kinkMarks.Chain n :=
  ofKinkCoord n fun b e =>
    bif b then (if e = 0 then Curl.vec 0 1 0 0 else Curl.vec 0 0 (-(loop n).t) 1) else 0

open KinkMove in
theorem factorDifferential_wideCycle : kinkMarks.factorDifferential n (wideCycle n) = 0 := by
  refine kink_ext n fun b e => funext fun y => ?_
  rw [kinkCoord_factorDifferential, map_zero]
  simp only [wideCycle, kinkCoord_ofKinkCoord]
  cases b
  · rcases y with y | y <;> fin_cases y <;> simp [Curl.LoopData.dZero]
  · have hπ : (loop n).incl (arcPoly n (MvPolynomial.X 1) (MvPolynomial.X 0)) =
        (loop n).incl (arcPoly n (MvPolynomial.X 0) (MvPolynomial.X 1)) :=
      congrArg (loop n).incl (arcPoly_comm n _ _)
    have h₁ : (loop n).u₁ + (loop n).t * (loop n).u₂ =
        (loop n).incl (arcPoly n (MvPolynomial.X 0) (MvPolynomial.X 1)) := (loop n).rel₁.trans hπ
    rcases y with y | y <;> fin_cases y <;> fin_cases e <;>
      simp [Curl.LoopData.dOne, outerEntry, paritySign, Fin.sum_univ_two, Curl.loopData] at h₁ ⊢ <;>
      first
        | ring1
        | linear_combination h₁
        | linear_combination -h₁

open KinkMove in
theorem edgeDifferential_kinkCutoff (v : kinkMarks.Chain n) :
    kinkMarks.edgeDifferential n (kinkCutoff n v) = 0 :=
  kink_ext n fun b e => by
    rw [kinkCoord_edgeDifferential, kinkCoord_kinkCutoff, map_zero, cond_true]
    cases b
    · exact funext fun y => by rcases y with y | y <;> fin_cases y <;> simp [Curl.LoopData.chiOne]
    · rfl

open KinkMove in
theorem kinkCutoff_edgeDifferential (v : kinkMarks.Chain n) :
    kinkCutoff n (kinkMarks.edgeDifferential n v) = kinkMarks.edgeDifferential n v :=
  kink_ext n fun b e => by
    rw [kinkCoord_kinkCutoff, kinkCoord_edgeDifferential, kinkCoord_edgeDifferential]
    cases b <;> rfl

open KinkMove in
theorem moveHomotopy_edgeDifferential_wideCycle :
    moveHomotopy n (kinkMarks.edgeDifferential n (wideCycle n)) = -wideCycle n :=
  kink_ext n fun b e => by
    rw [kinkCoord_moveHomotopy, kinkCoord_edgeDifferential, map_neg]
    simp only [wideCycle, kinkCoord_ofKinkCoord]
    cases b
    · exact neg_zero.symm
    · simp only [cond_true, cond_false]
      rw [(loop n).negRetr_chiOne rfl]

open KinkMove in
/-- A boundary has no constant term at the second even element of the wide edge. -/
theorem constantCoeff_boundary (hn : 2 ≤ n) (w : kinkMarks.Chain n) :
    constantCoeff (kinkCoord n true 0 (kinkMarks.factorDifferential n w) (Sum.inl 1)) = 0 := by
  have hπ : constantCoeff ((loop n).incl (loop n).π) = 0 := by
    have h := ArcsInside.constantCoeff_arcPoly (n := n) (show 0 < n by omega) (1 : Fin 2) 0
    simpa [Curl.loopData, constantCoeff_rename] using h
  have hu₂ : constantCoeff (loop n).u₂ = 0 :=
    constantCoeff_eq_zero_of_hasDegree (hasDegree_wideEdgeU₂ n _ _ _ _) (by omega)
  have hu₁ : constantCoeff (loop n).u₁ = 0 := by
    have ht : constantCoeff (loop n).t = 0 := by simp [Curl.loopData]
    rw [(loop n).u₁_eq, map_sub, map_mul, hπ, ht, zero_mul, sub_zero]
  rw [kinkCoord_factorDifferential]
  simp [Curl.LoopData.dOne, outerEntry, paritySign, Fin.sum_univ_two, Curl.loopData] at hu₁ hu₂ ⊢
  simp [hu₁, hu₂]

end EdgeHomotopy

end KhovanovRozansky.Test

end
