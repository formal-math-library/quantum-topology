/-
Tests for the identification induced by the cells of a Khovanov spectrum.
-/
import Canon.Khovanov.BurnsideFunctor.Sanity
import Canon.Khovanov.CellularIdentification
import Canon.Khovanov.Homology.Sanity
import Canon.Khovanov.Spectrum.Sanity
import Canon.Lemmas.Khovanov.CellularIdentification

/-!
# Tests for the identification induced by the cells

* The spectrum with cells is a Khovanov spectrum, every Khovanov spectrum has cells and an
  identification induced by them, and this identification is the only one.
* A family of isomorphisms that is twisted by an automorphism of Khovanov homology is not
  induced by the cells, as the crossingless diagram of two circles shows.
* The round circle has cells in every quantum grading.
* The matchings: a Khovanov functor is exactly a functor with a matching, so every Khovanov functor
  has one, as the trefoil does; the functor without arrows on the generators of the kink has none,
  whatever the bijections are. A matching lifts the Khovanov differential to the functor.
* The ladybug rule: on two overlapping circles a matching says which composable pairs the functor
  identifies, and it is no longer a matching when the labels of the two circles of one state are
  exchanged.
-/

namespace KhovanovB

namespace CellularIdentificationSanity

open Diagram Topology CategoryTheory Burnside Set

section Matching

/-- Link. A functor is a Khovanov functor exactly when its sets have bijections that match them with
the Khovanov generators. -/
theorem isBurnsideFunctor_iff_exists_isGeneratorMatching {D : PD} {o : D.Orientation}
    {J : Set ℤ}
    {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube D.numCrossings)) FiniteSet.{0}} :
    IsBurnsideFunctor D o J F ↔ ∃ e, IsGeneratorMatching D o J F e :=
  Iff.rfl

/-- Example. The left-handed trefoil has a functor with a matching in every set of quantum
gradings. -/
theorem exists_isGeneratorMatching_trefoilLeft (o : Example.trefoilLeft.Orientation) (J : Set ℤ) :
    ∃ F e, IsGeneratorMatching Example.trefoilLeft o J F e :=
  (BurnsideFunctorSanity.exists_isBurnsideFunctor_trefoilLeft o J).imp fun _ hF =>
    isBurnsideFunctor_iff_exists_isGeneratorMatching.1 hF

/-- Non-example. On the diagram of the unknot with one positive crossing, whose differential is
not zero, no bijections match the functor without arrows on all generators with them. -/
theorem not_isGeneratorMatching_discrete_kink : ∀ e,
    ¬ IsGeneratorMatching Example.kink Example.kinkOrientation Set.univ
      (BurnsideFunctorSanity.discrete Example.kink Example.kinkOrientation Set.univ) e :=
  fun e he => BurnsideFunctorSanity.not_isBurnsideFunctor_discrete_kink
    (isBurnsideFunctor_iff_exists_isGeneratorMatching.2 ⟨e, he⟩)

/-- Non-example at a Khovanov functor. The property is one of the bijections and not of the
functor alone: for the diagram of the unknot with one positive crossing there are a matching and
bijections that differ from it by exchanging the labels `1` and `x` on the vertex `1` only, and
these bijections are no matching, since `1 ⊗ 1` is sent by the differential to `1` and not to
`x`. -/
theorem exists_isGeneratorMatching_and_not :
    ∃ F e e', IsGeneratorMatching Example.kink Example.kinkOrientation Set.univ F e ∧
      ¬ IsGeneratorMatching Example.kink Example.kinkOrientation Set.univ F e' := by
  obtain ⟨F, hF⟩ := BurnsideFunctorSanity.exists_isBurnsideFunctor_of_isPlanar
    (D := Example.kink) (by decide) Example.kinkOrientation Set.univ
  obtain ⟨e, he⟩ := isBurnsideFunctor_iff_exists_isGeneratorMatching.1 hF
  let flip : ∀ s : Example.kink.State, Equiv.Perm
      (BurnsideFunctorSanity.Gen Example.kink Example.kinkOrientation Set.univ s) := fun s =>
    Function.Involutive.toPerm
      (fun l => if s (0 : Fin 1) then ⟨fun Z => !l.1 Z, mem_univ _⟩ else l)
      fun l => by
        cases hs : s (0 : Fin 1)
        · simp
        · exact Subtype.ext (funext fun Z => by simp)
  refine ⟨F, e, fun s => (e s).trans (flip s), he, fun he' => ?_⟩
  obtain ⟨y, hy⟩ := (e fun _ => false).surjective ⟨fun _ => false, mem_univ _⟩
  obtain ⟨x, hx⟩ := (e (Function.update (fun _ => false) (0 : Fin 1) true)).surjective
    ⟨fun _ => false, mem_univ _⟩
  have h := (he.1 (fun _ => false) (0 : Fin 1) rfl
    (BurnsideFunctorSanity.edgeHom (fun _ => false) (0 : Fin 1) rfl) x y).symm.trans
    (he'.1 (fun _ => false) (0 : Fin 1) rfl
      (BurnsideFunctorSanity.edgeHom (fun _ => false) (0 : Fin 1) rfl) x y)
  simp only [flip, Equiv.trans_apply, hx, hy] at h
  revert h
  decide +kernel

end Matching

section Edges

/-- Property. A Khovanov functor lifts the Khovanov complex: for a matching `e`, the coefficient of
the generator of `x` in the Khovanov differential of the generator of `y` is, up to the sign of the
edge, the number of elements from `x` to `y` in the correspondence of the edge. -/
theorem differential_single_eq_edgeSign_mul_card {D : PD} {o : D.Orientation} {J : Set ℤ}
    {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube D.numCrossings)) FiniteSet.{0}} {e}
    (he : IsGeneratorMatching D o J F e) {s : D.State} {c : D.Crossing} (hc : s c = false)
    (f : (⟨⟨Function.update s c true⟩⟩ : LocallyDiscrete (Cube D.numCrossings)) ⟶ ⟨⟨s⟩⟩)
    (x : (F.obj ⟨⟨Function.update s c true⟩⟩).carrier) (y : (F.obj ⟨⟨s⟩⟩).carrier) :
    differential ℤ D (Pi.single ⟨s, (e s y).1⟩ 1) ⟨Function.update s c true, (e _ x).1⟩ =
      edgeSign (D := D) s c *
        Nat.card {t : (F.map f).carrier // (F.map f).source t = x ∧ (F.map f).target t = y} := by
  rw [HomologySanity.differential_single, he.1 s c hc f x y]
  split_ifs with h
  · rw [h]
    simp
  · rw [Nat.cast_one, mul_one]
    exact LadybugBetween.incidence_eq_edgeSign hc rfl h

end Edges

section Ladybug

open BurnsideFunctorSanity

variable {o : overlap.Orientation}
  {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube overlap.numCrossings)) FiniteSet.{0}} {e}

/-- Value: the ladybug rule. For a matching of two overlapping circles, a composable pair through
the vertex `10` of the cube and one through the vertex `01`, with the same source and the same
target, are identified by the functor exactly when their middle generators have the same label on
the circles through the dart `(0, 1)`, which belong to the right pair. -/
theorem compEquiv_eq_iff_overlap (he : IsGeneratorMatching overlap o univ F e)
    (f₁ : (⟨⟨s₁₁⟩⟩ : LocallyDiscrete (Cube overlap.numCrossings)) ⟶ ⟨⟨s₁₀⟩⟩)
    (f₂ : (⟨⟨s₁₀⟩⟩ : LocallyDiscrete (Cube overlap.numCrossings)) ⟶ ⟨⟨s₀⟩⟩)
    (g₁ : (⟨⟨s₁₁⟩⟩ : LocallyDiscrete (Cube overlap.numCrossings)) ⟶ ⟨⟨s₀₁⟩⟩)
    (g₂ : (⟨⟨s₀₁⟩⟩ : LocallyDiscrete (Cube overlap.numCrossings)) ⟶ ⟨⟨s₀⟩⟩)
    (p : pairs F f₁ f₂) (q : pairs F g₁ g₂) (hs : pairSource p = pairSource q)
    (ht : pairTarget p = pairTarget q) :
    compEquiv F f₁ f₂ p = compEquiv F g₁ g₂ q ↔
      (e _ (pairMiddle p)).1 (overlap.dartCircle _ (a₀, 1)) =
        (e _ (pairMiddle q)).1 (overlap.dartCircle _ (a₀, 1)) := by
  have key : ∀ (lz : overlap.Circle s₀ → Bool)
      (ly : overlap.Circle (Function.update s₀ a₀ true) → Bool)
      (ly' : overlap.Circle (Function.update s₀ b₀ true) → Bool)
      (lx : overlap.Circle (Function.update (Function.update s₀ a₀ true) b₀ true) → Bool),
      differentialCoeff overlap ⟨Function.update s₀ a₀ true, ly⟩ ⟨s₀, lz⟩ ≠ 0 →
      differentialCoeff overlap ⟨Function.update (Function.update s₀ a₀ true) b₀ true, lx⟩
        ⟨Function.update s₀ a₀ true, ly⟩ ≠ 0 →
      differentialCoeff overlap ⟨Function.update s₀ b₀ true, ly'⟩ ⟨s₀, lz⟩ ≠ 0 →
      differentialCoeff overlap ⟨Function.update (Function.update s₀ a₀ true) b₀ true, lx⟩
        ⟨Function.update s₀ b₀ true, ly'⟩ ≠ 0 →
      ((∀ Z₁ Z₂, LadybugMatched overlap s₀ a₀ b₀ Z₁ Z₂ → ly Z₁ = ly' Z₂) ↔
        ly (overlap.dartCircle _ (a₀, 1)) = ly' (overlap.dartCircle _ (a₀, 1))) := by
    decide +kernel
  have i1 := incidence_ne_zero_of_edges he.1 (show s₀ a₀ = false from rfl) rfl f₂ p.1.1
  have i2 := incidence_ne_zero_of_edges he.1
    (show Function.update s₀ a₀ true b₀ = false by decide) rfl f₁ p.1.2
  have j1 := incidence_ne_zero_of_edges he.1 (show s₀ b₀ = false from rfl) rfl g₂ q.1.1
  have j2 := incidence_ne_zero_of_edges he.1
    (show Function.update s₀ b₀ true a₀ = false by decide)
    (show s₁₁ = Function.update (Function.update s₀ b₀ true) a₀ true by decide) g₁ q.1.2
  rw [← p.2] at i1
  rw [← q.2, ← show (F.map f₂).target p.1.1 = (F.map g₂).target q.1.1 from ht] at j1
  rw [← show (F.map f₁).source p.1.2 = (F.map g₁).source q.1.2 from hs] at j2
  have k := key _ _ _ _ i1 i2 j1 j2
  refine (mapComp_eq_iff_of_clauses (by decide) he.1 he.2 (by decide : a₀ ≠ b₀) rfl rfl
    f₁ f₂ g₁ g₂ p q).trans ?_
  exact ⟨fun h => k.1 (h.2.2 (by decide)), fun h => ⟨hs, ht, fun _ => k.2 h⟩⟩

/-- The permutation of the generators over the state `s` of two overlapping circles that exchanges
the labels of the two circles of the state `10`, and is the identity over the other states. -/
def exchange (o : overlap.Orientation) (s : overlap.State) :
    Equiv.Perm (Gen overlap o univ s) :=
  Function.Involutive.toPerm
    (fun l => ⟨fun Z => l.1 (if s = s₁₀ then
      Equiv.swap (overlap.dartCircle s (a₀, 1)) (overlap.dartCircle s (a₀, 2)) Z else Z),
      mem_univ _⟩)
    fun l => Subtype.ext (funext fun Z => by split_ifs <;> simp [*])

/-- Non-example: the ladybug rule is needed. From a matching of two overlapping circles one gets no
matching by exchanging the labels of the two circles of the state `10`, although the two labels
always occur together: the differential of a generator contains both labellings or none. -/
theorem not_isGeneratorMatching_exchange (he : IsGeneratorMatching overlap o univ F e) :
    ¬ IsGeneratorMatching overlap o univ F fun s => (e s).trans (exchange o s) := by
  intro he'
  have le : ∀ s t : overlap.State, (∀ i, t i ≤ s i) →
      Nonempty ((⟨⟨s⟩⟩ : LocallyDiscrete (Cube overlap.numCrossings)) ⟶ ⟨⟨t⟩⟩) := fun s t h =>
    ⟨(show (⟨s⟩ : Cube overlap.numCrossings) ⟶ ⟨t⟩ from ⟨⟨h⟩⟩).toLoc⟩
  obtain ⟨f₁⟩ := le s₁₁ s₁₀ (by decide)
  obtain ⟨f₂⟩ := le s₁₀ s₀ (by decide)
  obtain ⟨g₁⟩ := le s₁₁ s₀₁ (by decide)
  obtain ⟨g₂⟩ := le s₀₁ s₀ (by decide)
  obtain ⟨-, -, ⟨p, q, hpq⟩, -⟩ := mapComp_eq_iff_overlap o F ⟨e, he⟩ f₁ f₂ g₁ g₂
  obtain ⟨hs, ht, -⟩ := (mapComp_eq_iff_of_clauses (by decide) he.1 he.2 (by decide : a₀ ≠ b₀)
    rfl rfl f₁ f₂ g₁ g₂ p q).1 hpq
  have h1 := (compEquiv_eq_iff_overlap he f₁ f₂ g₁ g₂ p q hs ht).1 hpq
  have h2 := (compEquiv_eq_iff_overlap he' f₁ f₂ g₁ g₂ p q hs ht).1 hpq
  have h3 : (e _ (pairMiddle p)).1 (overlap.dartCircle _ (a₀, 2)) =
      (e _ (pairMiddle q)).1 (overlap.dartCircle _ (a₀, 1)) := by
    simpa [exchange, show s₀₁ ≠ s₁₀ by decide] using h2
  have key : ∀ (lz : overlap.Circle s₀ → Bool)
      (ly : overlap.Circle (Function.update s₀ a₀ true) → Bool)
      (lx : overlap.Circle (Function.update (Function.update s₀ a₀ true) b₀ true) → Bool),
      differentialCoeff overlap ⟨Function.update s₀ a₀ true, ly⟩ ⟨s₀, lz⟩ ≠ 0 →
      differentialCoeff overlap ⟨Function.update (Function.update s₀ a₀ true) b₀ true, lx⟩
        ⟨Function.update s₀ a₀ true, ly⟩ ≠ 0 →
      ly (overlap.dartCircle _ (a₀, 1)) ≠ ly (overlap.dartCircle _ (a₀, 2)) := by
    decide +kernel
  have i1 := incidence_ne_zero_of_edges he.1 (show s₀ a₀ = false from rfl) rfl f₂ p.1.1
  rw [← p.2] at i1
  exact key _ _ _ i1 (incidence_ne_zero_of_edges he.1
    (show Function.update s₀ a₀ true b₀ = false by decide) rfl f₁ p.1.2) (h1.trans h3.symm)

end Ladybug

section Cells

variable {D : Diagram.PD} {o : D.Orientation} {j : ℤ} {k : ℕ}
  {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube D.numCrossings)) FiniteSet.{0}}
  {R : SpatialRefinement F k}
  {e : ∀ s : D.State, (F.obj ⟨⟨s⟩⟩).carrier ≃
    {l : D.Circle s → Bool //
      (EnhancedState.mk s l).qDegree + (Finset.univ.filter fun c => D.sign o c = 1).card -
        2 * (Finset.univ.filter fun c => D.sign o c = -1).card ∈ ({j} : Set ℤ)}}

/-- The spectrum with the cells of a refinement of a Khovanov functor is a Khovanov spectrum. -/
theorem isSpectrum_cellSpectrum (he : IsGeneratorMatching D o {j} F e) :
    IsSpectrum D o {j} (cellSpectrum o R) :=
  ⟨F, isBurnsideFunctor_iff_exists_isGeneratorMatching.2 ⟨e, he⟩, k, R, rfl⟩

/-- Every Khovanov spectrum in one quantum grading has cells, and they induce an identification
of its cohomology with Khovanov homology. -/
theorem exists_isCellularIdentification {X : FormalSuspension.{0}} (h : IsSpectrum D o {j} X) :
    ∃ (F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube D.numCrossings)) FiniteSet.{0})
      (k : ℕ) (R : SpatialRefinement F k) (e : _)
      (Φ : ∀ i : ℤ, (cellSpectrum o R).reducedCohomology (ZMod 2) (ZMod 2) i ≃ₗ[ZMod 2]
        homology (ZMod 2) D o i j),
      X = cellSpectrum o R ∧ IsCellularIdentification o R e Φ := by
  obtain ⟨F, hF, k, R, rfl⟩ := h
  obtain ⟨e, he⟩ := isBurnsideFunctor_iff_exists_isGeneratorMatching.1 hF
  obtain ⟨Φ, hΦ, -⟩ := existsUnique_isCellularIdentification R he
  exact ⟨F, k, R, e, Φ, rfl, hΦ⟩

variable {Φ Φ' : ∀ i : ℤ, (cellSpectrum o R).reducedCohomology (ZMod 2) (ZMod 2) i ≃ₗ[ZMod 2]
  homology (ZMod 2) D o i j}

/-- The cells fix the identification. -/
theorem isCellularIdentification_unique (h : IsCellularIdentification o R e Φ)
    (h' : IsCellularIdentification o R e Φ') : Φ = Φ' :=
  (existsUnique_isCellularIdentification R h.1).unique h h'

/-- Non-example. Where the homology in one degree is `𝔽₂²`, some family of isomorphisms is not
the identification induced by the cells. -/
theorem exists_not_isCellularIdentification (h : IsCellularIdentification o R e Φ) {i : ℤ}
    (a : homology (ZMod 2) D o i j ≃ₗ[ZMod 2] ZMod 2 × ZMod 2) :
    ∃ Φ', ¬ IsCellularIdentification o R e Φ' := by
  classical
  let T : homology (ZMod 2) D o i j ≃ₗ[ZMod 2] homology (ZMod 2) D o i j :=
    (a.trans (LinearEquiv.prodComm (ZMod 2) (ZMod 2) (ZMod 2))).trans a.symm
  refine ⟨fun i' => if h : i' = i then h ▸ (Φ i).trans T else Φ i', fun h' => ?_⟩
  have h0 := congrFun (isCellularIdentification_unique h h') i
  rw [dif_pos rfl] at h0
  have h1 := congrArg a (LinearEquiv.congr_fun h0 ((Φ i).symm (a.symm (1, 0))))
  simp [T] at h1

end Cells

section TwoCircles

open HomologySanity Example

/-- Example and non-example: the diagram of two circles without crossings, in the quantum
grading `0`, where its homology is `𝔽₂²`.  It has a Khovanov spectrum with cells and exactly one
identification induced by them, and an automorphism of `𝔽₂²` carries this identification to one
that is not induced by the cells. -/
theorem exists_isCellularIdentification_unlink_two (o : (unlink 2).Orientation) :
    ∃ (F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube (unlink 2).numCrossings))
        FiniteSet.{0}) (k : ℕ) (R : SpatialRefinement F k) (e : _)
      (Φ : ∀ i : ℤ, (cellSpectrum o R).reducedCohomology (ZMod 2) (ZMod 2) i ≃ₗ[ZMod 2]
        homology (ZMod 2) (unlink 2) o i 0),
      IsCellularIdentification o R e Φ ∧
        (∀ Φ', IsCellularIdentification o R e Φ' → Φ' = Φ) ∧
        ∃ Φ', ¬ IsCellularIdentification o R e Φ' := by
  obtain ⟨X, hX, -⟩ := SpectrumSanity.exists_isSpectrum_of_isPlanar (D := unlink 2) (by decide) o
    {0} 0 (by decide)
  obtain ⟨F, k, R, e, Φ, -, hΦ⟩ := exists_isCellularIdentification hX
  obtain ⟨-, ⟨a⟩, -⟩ := homology_unlink_two (ZMod 2) o
  exact ⟨F, k, R, e, Φ, hΦ, fun Φ' h => isCellularIdentification_unique h hΦ,
    exists_not_isCellularIdentification hΦ a⟩

end TwoCircles

section Unknot

open HomologySanity Example

/-- Value. Every Khovanov spectrum of the round circle in a quantum grading has cells whose
identification is induced by them. -/
theorem nonempty_cells_unknot (o : Example.unknot.Orientation) (j : ℤ) :
    ∃ (F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube Example.unknot.numCrossings))
        FiniteSet.{0}) (k : ℕ) (R : SpatialRefinement F k) (e : _)
      (Φ : ∀ i : ℤ, (cellSpectrum o R).reducedCohomology (ZMod 2) (ZMod 2) i ≃ₗ[ZMod 2]
        homology (ZMod 2) Example.unknot o i j), IsCellularIdentification o R e Φ := by
  obtain ⟨X, hX, -⟩ := SpectrumSanity.exists_isSpectrum_unknot o {j}
  obtain ⟨F, k, R, e, Φ, -, hΦ⟩ := exists_isCellularIdentification hX
  exact ⟨F, k, R, e, Φ, hΦ⟩

end Unknot

end CellularIdentificationSanity

end KhovanovB
