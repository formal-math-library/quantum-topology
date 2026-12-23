/-
Tests for the absolute grading of the minus complex at a vertex.
-/
import Canon.HeegaardFloer.InfinityImage.Witnesses.TwoWaves
import Canon.HeegaardFloer.MinusGrading
import Canon.HeegaardFloer.TorsionStructure.Sanity
import Canon.KnotFloer.MappingCone
import Canon.Lemmas.FloerTheory.CorrectionTerm.MinusTop
import Canon.Lemmas.FloerTheory.GenusOneExample.Witnesses.Values
import Canon.Lemmas.FloerTheory.SphereCircleVertex.Witnesses.MinusRadial
import Canon.Lemmas.FloerTheory.TorsionGrading.SelfConjugate
import Canon.Lemmas.FloerAnalysis.SpinClass.SphereVectorField
import Canon.Lemmas.HeegaardFloer.GenusZeroVertex
import Canon.Lemmas.HeegaardFloer.MinusGrading

/-!
# Tests for the absolute grading of the minus complex

* In `CF^∞` the generator `x` of the hat complex keeps its degree as `[x, 0]`, a cycle `[x, i]` of
  `CF⁺` has the degree of the pair in `HF⁺`, `U` lowers degrees by two, and the degrees differ by
  `μ - 2 n + 2 (i - j)` as the relative grading does.
* The integral function is the relative grading of the pairs, and the degrees of the generators
  determine the grading: only a whole number can move between the function and the shift.  In
  positive genus every torsion structure has one, given by the degrees in `CF^∞`, and without
  indeterminacy the differential lowers it by one.
* On the diagram of genus one of the sphere with three generators every absolute grading gives the
  pairs the degrees `2 i`, `2 i - 1`, `2 i - 2`, and `HF⁻(S³)` is topped in degree `-2`.
* On a diagram of genus zero every grading gives the pairs the degrees `2 i`.
* Degree one at every generator gives no grading, nor do the other flavours, nor a `Spin^c`
  structure of `S² × S¹` that is not torsion, nor a generator of genus zero in another degree than
  zero, nor the levels alone where the generators differ in degree.
* A map has integral degree `k` exactly when it is homogeneous of degree `k` for this grading:
  the identity has degree zero, `U` degree `-2` and the differential degree `-1`.  Degrees add under
  composition, and a map other than zero has at most one.
-/

namespace FloerAnalysis.MinusGradingSanity

open scoped Manifold ContDiff
open HeegaardFloer KnotFloer FloerVertex

section Pairs

variable {X : BasedThreeManifold} {s : Manifold.VectorFieldClass (𝓡 3) X.carrier}
  {deg : DegreeFamily} {D : AnalyticDiagram X.orientation}

/-- Value. `U`, which takes `[x, i]` to `[x, i - 1]`, lowers the degree of a pair by two. -/
theorem pairDegree_sub_one (x : D.Generator) (i : ℤ) :
    IsMinusGrading.pairDegree deg D x (i - 1) = IsMinusGrading.pairDegree deg D x i - 2 := by
  unfold IsMinusGrading.pairDegree
  push_cast
  ring

/-- Value. The map from the hat complex, which takes `x` to `[x, 0]`, keeps degrees. -/
theorem pairDegree_zero (x : D.Generator) : IsMinusGrading.pairDegree deg D x 0 = deg D x := by
  simp [IsMinusGrading.pairDegree]

variable {M : ↥(torus (Set.range ∘ D.lower) ∩ torus (Set.range ∘ D.upper)) → ℤ} {a : ℚ}

/-- Link. The map `π` to `HF⁺` keeps degrees: where `[x, i]` with `i ≥ 0` is a cycle of `CF⁺`, its
class has the degree of the pair. -/
theorem hasPlusDegree_mk (h : IsLiftedGrading deg D s M a) (J : D.StructurePath)
    (x : D.spinGenerators s) (i : Flavour.plus.levels)
    (v : stableCycles (lowerLevel (ZMod 2) (D.spinGenerators s) Flavour.plus.levels)
      (levelDifferential (fun x y : D.spinGenerators s =>
        levelCount SymmetricProductSpace.mk (Set.range ∘ D.lower) (Set.range ∘ D.upper)
          D.basepoint J (x.1 : D.SymProduct) y.1) Flavour.plus.levels))
    (hv : (Module.AEval'.of _).symm v.1 = Finsupp.single (x, i) 1) :
    HasPlusDegree deg D s J (IsMinusGrading.pairDegree deg D x i) (Submodule.Quotient.mk v) := by
  refine ⟨M, a, M x + 2 * i, h, AddSubgroup.subset_closure ⟨v, ?_, rfl⟩, ?_⟩
  · rw [hv]
    exact Finsupp.single_mem_supported (ZMod 2) 1 rfl
  · unfold IsMinusGrading.pairDegree
    rw [h.2 x x.2]
    push_cast
    ring

/-- Link. For a lift of a relative grading without indeterminacy the degrees of the pairs differ
as in the source: for a class of disks from `x` to `y` of index `μ` and multiplicity `n` at the
basepoint the difference of `[x, i]` and `[y, j]` is `μ - 2 n + 2 (i - j)`. -/
theorem pairDegree_sub_pairDegree (h : IsLiftedGrading deg D s M a)
    (h0 : D.gradingIndeterminacy (D.spinGenerators s) = 0) {x y : D.Generator}
    (hx : x ∈ D.spinGenerators s) (hy : y ∈ D.spinGenerators s)
    (φ : WhitneyClass (torus (Set.range ∘ D.lower)) (torus (Set.range ∘ D.upper))
      (x : D.SymProduct) y) {μ n : ℤ}
    (hμ : IsMaslovIndex (Set.range ∘ D.lower) (Set.range ∘ D.upper) φ μ)
    (hn : HasClassMultiplicity SymmetricProductSpace.mk (Set.range ∘ D.lower)
      (Set.range ∘ D.upper) D.basepoint φ n) (i j : ℤ) :
    IsMinusGrading.pairDegree deg D x i - IsMinusGrading.pairDegree deg D y j =
      ((μ - 2 * n + 2 * (i - j) : ℤ) : ℚ) := by
  have h1 := h.1 x hx y hy φ μ n hμ hn
  rw [show gradingIndeterminacyModel SymmetricProductSpace.mk (Set.range ∘ D.lower)
    (Set.range ∘ D.upper) D.basepoint (D.spinGenerators s) = 0 from h0] at h1
  simp only [Nat.cast_zero, Int.modEq_zero_iff] at h1
  have h2 : (M x : ℚ) - M y = ((μ - 2 * n : ℤ) : ℚ) := by exact_mod_cast h1
  unfold IsMinusGrading.pairDegree
  rw [h.2 x hx, h.2 y hy]
  push_cast at h2 ⊢
  linarith

end Pairs

section General

variable {X : BasedThreeManifold} {f : Flavour} {s : Manifold.VectorFieldClass (𝓡 3) X.carrier}
  {deg : DegreeFamily} {n : FloerVertex X f s}
  {gr gr' : n.diagram.spinGenerators s × f.levels → ℤ} {c c' : ℚ}

/-- Link. The integral function is the relative grading of the pairs, which the absolute one lifts
with the same shift. -/
theorem exists_isLiftedGrading (h : n.IsMinusGrading deg gr c) :
    ∃ M, IsLiftedGrading deg n.diagram s M c ∧
      gr = levelDegree fun x : n.diagram.spinGenerators s => M x :=
  h.exists_isLiftedGrading

/-- Link. Without indeterminacy, as in a torsion structure, the grading differs on two pairs as the
relative grading of the source does: for a class of disks from `x` to `y` of index `μ` and
multiplicity `m` at the basepoint, `[x, i]` is `μ - 2 m + 2 (i - j)` above `[y, j]`. -/
theorem sub_eq (h : n.IsMinusGrading deg gr c)
    (h0 : n.diagram.gradingIndeterminacy (n.diagram.spinGenerators s) = 0)
    (x y : n.diagram.spinGenerators s)
    (φ : WhitneyClass (torus (Set.range ∘ n.diagram.lower)) (torus (Set.range ∘ n.diagram.upper))
      (x.1 : n.diagram.SymProduct) y.1) {μ m : ℤ}
    (hμ : IsMaslovIndex (Set.range ∘ n.diagram.lower) (Set.range ∘ n.diagram.upper) φ μ)
    (hm : HasClassMultiplicity SymmetricProductSpace.mk (Set.range ∘ n.diagram.lower)
      (Set.range ∘ n.diagram.upper) n.diagram.basepoint φ m) (i j : f.levels) :
    gr (x, i) - gr (y, j) = μ - 2 * m + 2 * ((i : ℤ) - j) := by
  obtain ⟨M, hM, -⟩ := exists_isLiftedGrading h
  have h1 := pairDegree_sub_pairDegree hM h0 x.2 y.2 φ hμ hm i j
  rw [← h.2.2.2.2.2 (x, i), ← h.2.2.2.2.2 (y, j), add_sub_add_right_eq_sub] at h1
  exact_mod_cast h1

/-- Property. The degrees of the generators determine the grading. -/
theorem unique (h : n.IsMinusGrading deg gr c) (h' : n.IsMinusGrading deg gr' c') (p) :
    (gr p : ℚ) + c = gr' p + c' :=
  (h.2.2.2.2.2 p).trans (h'.2.2.2.2.2 p).symm

/-- Property. The shift is free up to a whole number alone: with `k` added to the integral function
there is a grading exactly when `k` is taken from the shift. -/
theorem isMinusGrading_add_iff (h : n.IsMinusGrading deg gr c)
    (hne : (n.diagram.spinGenerators s).Nonempty) (k : ℤ) :
    n.IsMinusGrading deg (fun p => gr p + k) c' ↔ c' = c - k := by
  obtain ⟨x, hx⟩ := hne
  have h1 : (-1 : ℤ) ∈ f.levels := h.1 ▸ show (-1 : ℤ) < 0 by norm_num
  refine ⟨fun h' => ?_, ?_⟩
  · have := unique h h' (⟨x, hx⟩, ⟨-1, h1⟩)
    push_cast at this
    linarith
  · rintro rfl
    obtain ⟨M, hM, rfl⟩ := exists_isLiftedGrading h
    refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, ⟨fun x => M x + k, fun x hx y hy φ μ m hμ hm => ?_,
      fun x hx => ?_, hM.3⟩, fun p => ?_⟩
    · have := hM.1 x hx y hy φ μ m hμ hm
      rwa [add_sub_add_right_eq_sub]
    · rw [hM.2 x hx]
      push_cast
      ring
    · rw [← h.2.2.2.2.2 p]
      push_cast
      ring

/-- Property. `U` lowers the grading by two. -/
theorem lower_step (h : n.IsMinusGrading deg gr c) (x : n.diagram.spinGenerators s)
    (i j : f.levels) (hij : (j : ℤ) = i - 1) : gr (x, j) = gr (x, i) - 2 := by
  have h1 := h.2.2.2.2.2 (x, i)
  have h2 := h.2.2.2.2.2 (x, j)
  simp only [hij, pairDegree_sub_one] at h1 h2
  exact_mod_cast (by linarith : (gr (x, j) : ℚ) = gr (x, i) - 2)

/-- Property. In positive genus an absolute grading grades the minus complex of every structure
with torsion first Chern class. -/
theorem exists_isMinusGrading (hf : f.levels = Set.Iio 0)
    (hs : HasTorsionChernClass X.orientation s) (hdeg : IsAbsoluteGrading deg)
    (hg : 0 < n.diagram.genus) : ∃ gr c, n.IsMinusGrading deg gr c := by
  obtain ⟨M, a, hM⟩ := hdeg.lifts n.diagram s hg hs
  exact ⟨_, a, hM.isMinusGrading hf hs hdeg fun h0 => absurd h0 hg.ne'⟩

/-- Link. In positive genus an integral function with a shift is the grading exactly when it gives
every pair its degree in `CF^∞`. -/
theorem isMinusGrading_iff (hf : f.levels = Set.Iio 0)
    (hs : HasTorsionChernClass X.orientation s) (hdeg : IsAbsoluteGrading deg)
    (hg : 0 < n.diagram.genus) : n.IsMinusGrading deg gr c ↔
      ∀ p, (gr p : ℚ) + c = IsMinusGrading.pairDegree deg n.diagram p.1 p.2 :=
  ⟨fun h => h.2.2.2.2.2, isMinusGrading_of_forall hf hs hdeg fun h0 => absurd h0 hg.ne'⟩

/-- Link. In such a grading a map has the integral degree `k` exactly when it is homogeneous of
that degree. -/
theorem hasDegree_iff (h : n.IsMinusGrading deg gr c) (φ : n.Chains →ₗ[ZMod 2] n.Chains) (k : ℤ) :
    n.HasDegree deg n k φ ↔ IsHomogeneous gr gr k φ := by
  refine ⟨fun hφ p q hq => ?_, fun hφ p q hq => ?_⟩
  · have h1 := hφ p q hq
    have hp := h.2.2.2.2.2 p
    have hq' := h.2.2.2.2.2 q
    unfold IsMinusGrading.pairDegree at hp hq'
    exact_mod_cast (by linarith : (gr q : ℚ) = gr p + k)
  · have h1 : (gr q : ℚ) = gr p + k := by exact_mod_cast hφ p q hq
    have hp := h.2.2.2.2.2 p
    have hq' := h.2.2.2.2.2 q
    unfold IsMinusGrading.pairDegree at hp hq'
    linarith

/-- Property. Without indeterminacy, as in a torsion structure, the differential lowers the grading
by one. -/
theorem isHomogeneous_chainDifferential (h : n.IsMinusGrading deg gr c)
    (h0 : n.diagram.gradingIndeterminacy (n.diagram.spinGenerators s) = 0) :
    IsHomogeneous gr gr (-1) n.chainDifferential := by
  obtain ⟨M, hM, rfl⟩ := exists_isLiftedGrading h
  have : Finite n.diagram.Generator := AnalyticBridge.finite_generator n.diagram
  intro p q hq
  have := (GradedTower.isGradedBy_levelCount n.path hM.1 h0).lowersByOne f.levels p q
    (Finsupp.mem_support_iff.1 hq)
  omega

/-- Value. There the differential has degree minus one. -/
theorem hasDegree_chainDifferential (h : n.IsMinusGrading deg gr c)
    (h0 : n.diagram.gradingIndeterminacy (n.diagram.spinGenerators s) = 0) :
    n.HasDegree deg n (-1) n.chainDifferential := by
  exact_mod_cast (hasDegree_iff h _ (-1)).2 (isHomogeneous_chainDifferential h h0)

end General

section Waves

/-- The differential of three generators with two arrows out of the second squares to zero. -/
theorem levelDifferential_levelDifferential {G R : Type*} [CommRing R] {κ : G → G → ℤ → R}
    {g : Fin 3 → G} {ε δ : R} (H : TwoArrows.IsTwoArrows κ g ε δ) (L : Set ℤ) (v : G × L →₀ R) :
    levelDifferential κ L (levelDifferential κ L v) = 0 := by
  have h1 : ∀ k, levelDifferential κ L v (g 1, k) = 0 := fun k => by simp [H.differential_apply]
  refine Finsupp.ext fun ⟨x, k⟩ => ?_
  obtain ⟨j, rfl⟩ := H.bijective.2 x
  simp [H.differential_apply _ (levelDifferential κ L v), h1]

open FloerTheory FloerTheory.GenusOneExample

variable (s : Manifold.VectorFieldClass (𝓡 3) basedSphere.carrier) {deg : DegreeFamily}

/-- Every absolute grading gives the generators `a`, `b`, `c` of the vertex of genus one of the
sphere the degrees `0`, `-1`, `-2`. -/
theorem deg_waves (hdeg : IsAbsoluteGrading deg) (k : Fin 3) :
    deg (vertex Flavour.minus s).diagram (spinGenerator Flavour.minus s k).1 =
      ((-(k : ℕ) : ℤ) : ℚ) := by
  obtain ⟨M, a, hM, ha⟩ := TwoWaves.exists_isLiftedGrading hdeg s
  have h0 := (TwoWaves.isRelativeGrading_degree (analyticDiagram.spinGenerators s)).2
  have hG : ∀ x, x ∈ analyticDiagram.spinGenerators s := fun x =>
    (Set.ext_iff.1 (spinGenerators_eq_univ s) x).2 trivial
  obtain ⟨h1, h2⟩ := TwoWaves.degree_eq hG hM.1 h0
  have h3 : deg analyticDiagram (generator k) = M (generator k) + a := hM.2 _ (hG _)
  refine h3.trans ?_
  have h4 : (M (generator 0) : ℚ) = -a := by linarith
  have h5 : M (generator k) = M (generator 0) - (k : ℕ) := by
    fin_cases k <;> simp <;> omega
  rw [h5]
  push_cast
  linarith

/-- Example. On the vertex of genus one of the sphere with the generators `a`, `b`, `c` and an
arrow from `b` to `c` every absolute grading gives `[a, i]`, `[b, i]`, `[c, i]` the degrees `2 i`,
`2 i - 1`, `2 i - 2`. -/
theorem isMinusGrading_waves (hdeg : IsAbsoluteGrading deg) :
    ∃ gr, (vertex Flavour.minus s).IsMinusGrading deg gr 0 ∧
      ∀ (k : Fin 3) (i : Flavour.minus.levels),
        gr (spinGenerator Flavour.minus s k, i) = 2 * (i : ℤ) - (k : ℕ) := by
  let e := Equiv.ofBijective _ (spinGenerator_bijective Flavour.minus s)
  have hgr : ∀ (k : Fin 3) (i : Flavour.minus.levels),
      2 * (i : ℤ) - (e.symm (spinGenerator Flavour.minus s k) : ℕ) = 2 * (i : ℤ) - (k : ℕ) :=
    fun k i => congrArg (fun j : Fin 3 => 2 * (i : ℤ) - (j : ℕ)) (e.symm_apply_apply k)
  have : Subsingleton (Manifold.VectorFieldClass (𝓡 3) basedSphere.carrier) :=
    SphereVectorField.subsingleton_vectorFieldClass
  refine ⟨fun p => 2 * (p.2 : ℤ) - (e.symm p.1 : ℕ), (isMinusGrading_iff rfl
    (TorsionGrading.hasTorsionChernClass_of_conj_eq _ (this.elim _ _)) hdeg Nat.one_pos).2 ?_, hgr⟩
  rintro ⟨x, i⟩
  obtain ⟨k, rfl⟩ := (spinGenerator_bijective Flavour.minus s).2 x
  rw [IsMinusGrading.pairDegree, deg_waves s hdeg k]
  refine (congrArg (fun j : ℤ => (j : ℚ) + 0) (hgr k i)).trans ?_
  push_cast
  ring

/-- Non-example. The levels alone, `[x, i]` in degree `2 i`, are no grading of this vertex with any
shift, as its generators differ in degree. -/
theorem not_isMinusGrading_two_mul (c : ℚ) :
    ¬ (vertex Flavour.minus s).IsMinusGrading deg (fun p => 2 * (p.2 : ℤ)) c := fun h => by
  obtain ⟨gr, h0, hgr⟩ := isMinusGrading_waves s h.2.2.1
  let i : Flavour.minus.levels := ⟨-1, show (-1 : ℤ) < 0 by norm_num⟩
  have h1 := unique h h0 (spinGenerator Flavour.minus s 0, i)
  have h2 := unique h h0 (spinGenerator Flavour.minus s 1, i)
  rw [hgr] at h1 h2
  norm_num [i] at h1 h2
  linarith

/-- Value. `HF⁻(S³)` is topped in degree `-2`: on this vertex, in every such grading, that and no
other number is the greatest degree of a class that no power of `U` kills. -/
theorem isCorrectionTerm_waves {gr c} (h : (vertex Flavour.minus s).IsMinusGrading deg gr c)
    (d : ℚ) : HeegaardFloer.IsCorrectionTerm
      (B := (vertex Flavour.minus s).diagram.spinGenerators s × Flavour.minus.levels)
      (vertex Flavour.minus s).chainU (vertex Flavour.minus s).chainDifferential gr c d ↔
        d = -2 := by
  obtain ⟨M, hgr, hM⟩ : ∃ M : (vertex Flavour.minus s).diagram.spinGenerators s → ℤ,
      gr = levelDegree M ∧
        ∀ k : Fin 3, (M (spinGenerator Flavour.minus s k) : ℚ) + c = ((-(k : ℕ) : ℤ) : ℚ) := by
    obtain ⟨M, hl, hgr⟩ := exists_isLiftedGrading h
    exact ⟨fun x => M x, hgr, fun k =>
      (hl.2 _ (spinGenerator Flavour.minus s k).2).symm.trans (deg_waves s h.2.2.1 k)⟩
  have H : TwoArrows.IsTwoArrows (fun x y : (vertex Flavour.minus s).diagram.spinGenerators s =>
      levelCount SymmetricProductSpace.mk (Set.range ∘ (vertex Flavour.minus s).diagram.lower)
        (Set.range ∘ (vertex Flavour.minus s).diagram.upper)
        (vertex Flavour.minus s).diagram.basepoint (vertex Flavour.minus s).path x.1.1 y.1.1)
      (spinGenerator Flavour.minus s) 1 (count Flavour.minus s 1 0 1) :=
    ⟨spinGenerator_bijective _ s, levelCount_vertex _ s⟩
  have h0 := hM 0
  have h1 := hM 1
  have h2 := hM 2
  norm_num at h0 h1 h2
  have h₀ : M (spinGenerator Flavour.minus s 0) = M (spinGenerator Flavour.minus s 1) + 1 := by
    exact_mod_cast (by linarith : (M (spinGenerator Flavour.minus s 0) : ℚ) =
      M (spinGenerator Flavour.minus s 1) + 1)
  have h₂ : M (spinGenerator Flavour.minus s 1) = M (spinGenerator Flavour.minus s 2) + 1 := by
    exact_mod_cast (by linarith : (M (spinGenerator Flavour.minus s 1) : ℚ) =
      M (spinGenerator Flavour.minus s 2) + 1)
  have := H.finite
  obtain ⟨e⟩ := H.nonempty_infinity_equiv isUnit_one
  have key := CorrectionTerm.isCorrectionTerm_minus_iff (H.isGradedBy h₀ h₂)
    (levelDifferential_levelDifferential H _) e (c - 2) d
  rw [sub_add_cancel, ← hgr] at key
  refine key.trans ((H.isLevelTowerBottom_iff h₀ h₂ isUnit_one _ _).trans ?_)
  rw [show (M (spinGenerator Flavour.minus s 0) : ℚ) + (c - 2) = -2 by linarith]

end Waves

section NonExamples

variable {X : BasedThreeManifold} {f : Flavour} {s : Manifold.VectorFieldClass (𝓡 3) X.carrier}
  {deg : DegreeFamily}

/-- Non-example. Degree one at every generator gives no grading of any vertex, as it is not the
absolute grading. -/
theorem not_isMinusGrading_one (n : FloerVertex X f s) (gr c) :
    ¬ n.IsMinusGrading (fun ⦃_⦄ _ _ _ _ _ ⦃_⦄ _ _ => 1) gr c := fun h => by
  have h1 := deg_waves (Manifold.VectorFieldClass.mk _
    Manifold3.isRelativeVectorField_quatFrame_single) h.2.2.1 0
  norm_num at h1

/-- Non-example. The complexes of the other flavours have no such grading. -/
theorem not_isMinusGrading_of_zero_mem (n : FloerVertex X f s) (hf : 0 ∈ f.levels) (gr c) :
    ¬ n.IsMinusGrading deg gr c :=
  fun h => lt_irrefl (0 : ℤ) ((Set.ext_iff.1 h.1 0).1 hf)

open FloerTheory.SphereCircleVertex in
/-- Non-example. The minus complex of `S² × S¹` in the structure of the radial field, whose first
Chern class is twice a generator, has no such grading. -/
theorem not_isMinusGrading_radial (gr c) : ¬ minusRadialVertex.IsMinusGrading deg gr c :=
  fun h => TorsionStructureSanity.not_hasTorsionChernClass_radialClass h.2.1

/-- Value. On a vertex of genus zero, where an absolute grading leaves the degree of the generator
free, there is a grading exactly when this degree is zero, and then it is `2 i`. -/
theorem isMinusGrading_genusZero {n : FloerVertex X f s} (hf : f.levels = Set.Iio 0)
    (hs : HasTorsionChernClass X.orientation s) (hdeg : IsAbsoluteGrading deg)
    (hg : n.diagram.genus = 0) : n.IsMinusGrading deg (fun p => 2 * (p.2 : ℤ)) 0 ↔
      ∀ x ∈ n.diagram.spinGenerators s, deg n.diagram x = 0 := by
  refine ⟨fun h => h.2.2.2.1 hg, fun h => ⟨hf, hs, hdeg, fun _ => h,
    ⟨fun _ => 0, isRelativeGrading_of_genus_eq_zero hg _ _, fun x hx => by simp [h x hx], hs⟩,
    fun p => ?_⟩⟩
  rw [IsMinusGrading.pairDegree, h _ p.1.2]
  push_cast
  ring

/-- Value. On a vertex of genus zero, as the diagram of `S³` without curves is one, every grading
gives `[x, i]` the degree `2 i`, so that `HF⁻(S³)` is topped in degree `-2` there too. -/
theorem add_eq_of_genus_eq_zero {n : FloerVertex X f s} {gr c} (h : n.IsMinusGrading deg gr c)
    (hg : n.diagram.genus = 0) (p) : (gr p : ℚ) + c = 2 * ((p.2 : ℤ) : ℚ) := by
  rw [h.2.2.2.2.2 p, IsMinusGrading.pairDegree, h.2.2.2.1 hg _ p.1.2, zero_add]

end NonExamples

section Degree

variable {X : BasedThreeManifold} {s : Manifold.VectorFieldClass (𝓡 3) X.carrier}
  {deg : DegreeFamily} {n : FloerVertex X Flavour.minus s}

/-- Value. The identity has degree zero. -/
theorem hasDegree_id : n.HasDegree deg n 0 LinearMap.id := by
  intro p q hq
  obtain rfl : q = p := by
    classical
    exact Finset.mem_singleton.1 (Finsupp.support_single_subset hq)
  ring

/-- The variable takes a pair to the one a level below. -/
theorem lowerLevel_single {G : Type*} {L : Set ℤ} (p : G × L) (h : (p.2 : ℤ) - 1 ∈ L) :
    lowerLevel (ZMod 2) G L (Finsupp.single p 1) = Finsupp.single (p.1, ⟨(p.2 : ℤ) - 1, h⟩) 1 := by
  simp [lowerLevel, h]

/-- Value. `U` has degree minus two. -/
theorem hasDegree_chainU : n.HasDegree deg n (-2) n.chainU := by
  intro p q hq
  by_cases hl : (p.2 : ℤ) - 1 ∈ Flavour.minus.levels
  · have hU : n.chainU (Finsupp.single p 1) = Finsupp.single (p.1, ⟨(p.2 : ℤ) - 1, hl⟩) 1 := by
      exact lowerLevel_single _ hl
    rw [hU] at hq
    obtain rfl : q = _ := by
      classical
      exact Finset.mem_singleton.1 (Finsupp.support_single_subset hq)
    push_cast
    ring
  · exact absurd hl (not_not.2 (show (p.2 : ℤ) - 1 < 0 by
      have : (p.2 : ℤ) < 0 := p.2.2
      omega))

/-- Non-example. Where there is a generator `U` does not have degree zero. -/
theorem not_hasDegree_chainU_zero (hne : (n.diagram.spinGenerators s).Nonempty) :
    ¬ n.HasDegree deg n 0 n.chainU := by
  obtain ⟨x, hx⟩ := hne
  intro h
  have hU : n.chainU (Finsupp.single (⟨x, hx⟩, ⟨-1, by simp [Flavour.minus]⟩) 1) =
      Finsupp.single (⟨x, hx⟩, ⟨-2, by simp [Flavour.minus]⟩) 1 := by
    exact lowerLevel_single _ (show (-1 : ℤ) - 1 < 0 by norm_num)
  have h1 := h _ (⟨x, hx⟩, ⟨-2, by simp [Flavour.minus]⟩) (by rw [hU]; simp)
  norm_num at h1

end Degree

section Composite

variable {X₁ X₂ X₃ : BasedThreeManifold} {f : Flavour}
  {s₁ : Manifold.VectorFieldClass (𝓡 3) X₁.carrier}
  {s₂ : Manifold.VectorFieldClass (𝓡 3) X₂.carrier}
  {s₃ : Manifold.VectorFieldClass (𝓡 3) X₃.carrier}
  {deg : DegreeFamily} {n₁ : FloerVertex X₁ f s₁} {n₂ : FloerVertex X₂ f s₂}
  {n₃ : FloerVertex X₃ f s₃}

/-- Property. Degrees add under composition, also between different vertices and manifolds. -/
theorem hasDegree_comp {k l : ℚ} {φ : n₁.Chains →ₗ[ZMod 2] n₂.Chains}
    {ψ : n₂.Chains →ₗ[ZMod 2] n₃.Chains} (hφ : n₁.HasDegree deg n₂ k φ)
    (hψ : n₂.HasDegree deg n₃ l ψ) : n₁.HasDegree deg n₃ (k + l) (ψ ∘ₗ φ) := by
  classical
  intro p r hr
  let v : n₂.diagram.spinGenerators s₂ × f.levels →₀ ZMod 2 := φ (Finsupp.single p 1)
  let Ψ : (n₂.diagram.spinGenerators s₂ × f.levels →₀ ZMod 2) →ₗ[ZMod 2]
      (n₃.diagram.spinGenerators s₃ × f.levels →₀ ZMod 2) := ψ
  replace hr : r ∈ (Ψ v).support := hr
  rw [← Finsupp.sum_single v, map_finsuppSum] at hr
  obtain ⟨q, hq, hr'⟩ := Finset.mem_biUnion.1 (Finsupp.support_sum hr)
  have hone : v q = 1 :=
    (Fin.exists_fin_two.1 ⟨_, rfl⟩).resolve_left (Finsupp.mem_support_iff.1 hq)
  rw [hone] at hr'
  linarith [hφ p q hq, hψ q r hr']

/-- Property. The zero map has every degree. -/
theorem hasDegree_zero (k : ℚ) : n₁.HasDegree deg n₂ k 0 :=
  fun _ q hq => absurd hq (Finset.notMem_empty q)

/-- Property. A map other than zero has at most one degree. -/
theorem hasDegree_unique {k l : ℚ} {φ : n₁.Chains →ₗ[ZMod 2] n₂.Chains}
    (hk : n₁.HasDegree deg n₂ k φ) (hl : n₁.HasDegree deg n₂ l φ) (hφ : φ ≠ 0) : k = l := by
  obtain ⟨p, hp⟩ : ∃ p : n₁.diagram.spinGenerators s₁ × f.levels,
      φ (Finsupp.single p 1) ≠ 0 := by
    by_contra! h
    exact hφ (Finsupp.lhom_ext' fun p => LinearMap.ext_ring (h p))
  obtain ⟨q, hq⟩ := Finsupp.support_nonempty_iff.2 hp
  linarith [hk p q hq, hl p q hq]

end Composite

end FloerAnalysis.MinusGradingSanity
