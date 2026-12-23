/-
The SO(3) invariant normalised on the 3-sphere in the two parts of the library.
-/
import Canon.Bridge.Proofs.BHMV.PairSum
import Canon.Bridge.Proofs.Export.Invariant.SO3Components
import Canon.Bridge.Proofs.Manifold.ClosedOriented
import Canon.Bordism.Basic
import Canon.Export.Invariant.SO3KirbyMelvinValue
import Canon.Lemmas.WRT.OddLevelRoots
import Canon.Other.Proofs.Lemmas.QuantumInvariant.EvenKirbyBracket
import Canon.Other.Proofs.Lemmas.QuantumInvariant.PairValueUniv
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SO3.ManifoldInvariance

/-!
# The SO(3) value normalised on the 3-sphere and `⟨·⟩'_r`

A value of a component, multiplied by `η`, is a value of the other development, where the product
over the components is unique; the number of components is that of the connected components, and
`η` is not zero.

## Main results

* `Export.SO3Colours.colouredSum_levelColours`
* `Export.SO3Colours.eta_mul_diagramValue_isSO3RTInvariant`
* `Export.SO3Colours.existsUnique_kirbyMelvinValue`
-/

open scoped Manifold ContDiff
open Metric Canon TopologicalSpace

noncomputable section

namespace Export.SO3Colours

variable {r : ℕ} {a : ℂˣ}

/-- On a diagram of a framed link the even colours and the colours below `(r - 1) / 2` have the
same sum. -/
theorem colouredSum_levelColours {n : ℕ}
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (hr : Odd r)
    (h3 : 3 ≤ r) (ha : IsPrimitiveRoot (a : ℂ) (2 * r)) {P : Diagram.PD} {o : P.Orientation}
    {f : P.Component → ℤ} (hP : P.IsFramedDiagramOfSphere o f L) :
    WRT.colouredSum a (WRT.levelColours r) P o f =
      WRT.colouredSum a (Finset.range ((r - 1) / 2)) P o f := by
  classical
  obtain ⟨M, rfl⟩ := hr
  obtain ⟨K, D, comp, par, e, -, hD, hm, he, hfe⟩ := hP
  obtain ⟨g, hg, hf⟩ :=
    Canon.SpatialFramedLink.exists_framingNumber_eq_apply K.toPeriodOne L.framing
  have hf' : ∀ s, (⟨K.toPeriodOne, g, hg⟩ : SpatialFramedLink).framingNumber (e s) = f s :=
    fun s => (hf (e s)).trans (hfe s).symm
  let v : Fin n → Fin M → ℂ := fun _ x =>
    (Polynomial.Chebyshev.S ℂ ((x : ℕ) : ℤ)).eval (-((a ^ 2 : ℂˣ) : ℂ) - ((a ^ 2)⁻¹ : ℂˣ))
  let v' : Fin n → Fin M → ℂ := fun _ x =>
    bracketEval a (unknotColourValue (bhmvColour (2 * M + 1) x))
  have hM : (2 * M + 1 - 1) / 2 = M := by omega
  have hhalf : WRT.colouredSum a (Finset.range ((2 * M + 1 - 1) / 2)) P o f =
      Skein.SpaceBracket.threadValue a (⟨K.toPeriodOne, g, hg⟩ : SpatialFramedLink).toFramedLink
        fun i : Fin n => ∑ x, v i x • Polynomial.Chebyshev.S ℂ ((x : ℕ) : ℤ) :=
    (congrArg (LinkPoly.multiBracketAt a P) (funext fun s => by
      rw [WRT.twistedColor, hM, Finset.sum_range])).trans
      (WRT.multiBracketAt_twisted_eq_threadValue a hm hD e he hf' v fun _ x => (x : ℕ))
  have heven : WRT.colouredSum a (WRT.levelColours (2 * M + 1)) P o f =
      Skein.SpaceBracket.threadValue a (⟨K.toPeriodOne, g, hg⟩ : SpatialFramedLink).toFramedLink fun i : Fin n =>
        ∑ x, v' i x • Polynomial.Chebyshev.S ℂ ((bhmvColour (2 * M + 1) x : ℕ) : ℤ) := by
    refine (congrArg (LinkPoly.multiBracketAt a P) (funext fun s => ?_)).trans
      (WRT.multiBracketAt_twisted_eq_threadValue a hm hD e he hf' v'
        fun _ x => bhmvColour (2 * M + 1) x)
    rw [WRT.twistedColor_levelColours]
    exact Fintype.sum_equiv (finCongr hM) _ _ fun x => rfl
  rw [heven, hhalf]
  refine (Eq.trans ?_ (Skein.SpaceBracket.threadValue_kirbyPolynomial_eq_even (by omega) ha
    (⟨K.toPeriodOne, g, hg⟩ : SpatialFramedLink).toFramedLink).symm).trans ?_
  · refine congrArg (Skein.SpaceBracket.threadValue a (⟨K.toPeriodOne, g, hg⟩ : SpatialFramedLink).toFramedLink) (funext fun i => ?_)
    have hodd : ¬ Even (2 * M + 1) := Nat.not_even_iff_odd.2 ⟨M, rfl⟩
    simp only [ProductToSum.evenKirbyColour, ← Polynomial.smul_eq_C_mul,
      ← Fin.sum_univ_eq_sum_range, v', bhmvColour, if_neg hodd]
    refine Finset.sum_congr rfl fun x _ => ?_
    push_cast
    congr 1
    rw [unknotColourValue, ProductToSum.circleWeight, ← Polynomial.eval₂_at_apply,
      ← Polynomial.eval_map, Polynomial.Chebyshev.map_S]
    congr 1
    simp [circleValue, bracketEval, LaurentPolynomial.eval₂_T]
  · refine congrArg (Skein.SpaceBracket.threadValue a (⟨K.toPeriodOne, g, hg⟩ : SpatialFramedLink).toFramedLink) (funext fun i => ?_)
    rw [Skein.Slide.kirbyPolynomial, Nat.add_sub_cancel, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun x _ => congrArg (· • _) ?_
    rw [Skein.Slide.kirbyWeight_eq_circleWeight, ProductToSum.circleWeight]
    simp [v, zpow_neg, zpow_ofNat]

/-- The constant `κ` is `η` times the bracket of the positive curl for the colours below
`(r - 1) / 2`. -/
theorem kappa_eq (hr : Odd r) (h3 : 3 ≤ r) (ha : IsPrimitiveRoot (a : ℂ) (2 * r)) :
    WRT.kappa r a = LinkDiagram.so3Eta r a *
      WRT.colouredStabilizer a (Finset.range ((r - 1) / 2)) 1 := by
  rw [WRT.kappa_eq_bhmvKappa, LinkDiagram.bhmvKappa,
    (colouredStabilizer_eq_evenKirbyBracket_curl hr h3 ha).1.1,
    LinkDiagram.pairBracket_univ_of_odd _ hr]

/-- A surgery diagram's number, times `η`, is a value of the other development. -/
theorem eta_mul_diagramValue_isSO3RTInvariant {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {oM : Manifold.Orientation (𝓡 3) M} (hr : Odd r) (h3 : 3 ≤ r)
    (ha : IsPrimitiveRoot (a : ℂ) (2 * r)) {P : Diagram.PD} {o : P.Orientation}
    {f : P.Component → ℤ} (hP : WRT.IsSurgeryDiagram P o f M oM)
    {T : ClosedOrientedManifold 3} (hT : AreOrientedHomeomorphic oM.toOther T.orientation) :
    T.IsSO3RTInvariant r a
      (LinkDiagram.so3Eta r a * IsSO3KirbyMelvinValue.diagramValue r a P o f) := by
  have key := so3Value_isSO3RTInvariant hr h3 ha hP hT
  obtain ⟨n, L, hD, -⟩ := hP
  convert key using 1
  rw [IsSO3KirbyMelvinValue.diagramValue, ← WRT.inv_kappa_eq hr h3 a (Or.inl ha), inv_zpow',
    colouredSum_levelColours hr h3 ha hD, kappa_eq hr h3 ha, WRT.eta_eq_so3Eta, Matrix.signature,
    pow_add, pow_one, neg_sub, neg_add_eq_sub]
  ring

/-- Disjoint connected open sets that cover are as many as the connected components. -/
theorem card_eq_of_components {M : Type*} [TopologicalSpace M] {k : ℕ}
    {U : Fin k → Opens M} (hc : ∀ i, IsConnected (U i : Set M))
    (hcover : ∀ x, ∃! i, x ∈ U i) : k = Nat.card (ConnectedComponents M) := by
  choose p hp using fun i => (hc i).nonempty
  have hclopen : ∀ i, IsClopen (U i : Set M) := fun i => by
    refine ⟨isOpen_compl_iff.1 ?_, (U i).isOpen⟩
    have : (U i : Set M)ᶜ = ⋃ j ∈ {j | j ≠ i}, (U j : Set M) := by
      ext x
      simp only [Set.mem_compl_iff, Set.mem_iUnion₂, Set.mem_ofPred_eq, exists_prop]
      exact ⟨fun hx => (hcover x).exists.imp fun j hj => ⟨fun e => hx (e ▸ hj), hj⟩,
        fun ⟨j, hji, hj⟩ hi => hji ((hcover x).unique hj hi)⟩
    rw [this]
    exact isOpen_biUnion fun j _ => (U j).isOpen
  have hcomp : ∀ i, connectedComponent (p i) = (U i : Set M) := fun i =>
    Set.Subset.antisymm ((hclopen i).connectedComponent_subset (hp i))
      ((hc i).isPreconnected.subset_connectedComponent (hp i))
  have hbij : Function.Bijective fun i => ConnectedComponents.mk (p i) := by
    refine ⟨fun i j hij => ?_, fun c => ?_⟩
    · have h := ConnectedComponents.coe_eq_coe.1 hij
      rw [hcomp, hcomp] at h
      exact (hcover (p i)).unique (hp i) (h ▸ hp i : p i ∈ (U j : Set M))
    · obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
      obtain ⟨i, hi, -⟩ := hcover x
      refine ⟨i, (ConnectedComponents.coe_eq_coe'.2 ?_).symm⟩
      rw [hcomp]
      exact hi
  simpa using Nat.card_eq_of_bijective _ hbij

/-- Exactly one number is a value of the SO(3) invariant normalised on the 3-sphere: the
multiplicative value of the other development is unique. -/
theorem existsUnique_kirbyMelvinValue (M : BordismB.ClosedOrientedManifold 3) (r : ℕ)
    (hr : 3 ≤ r) (hodd : Odd r) (a : ℂˣ) (ha : IsPrimitiveRoot (a : ℂ) (2 * r)) :
    ∃! z : ℂ, IsSO3KirbyMelvinValue r a M.carrier M.orientation z := by
  have hη : LinkDiagram.so3Eta r a ≠ 0 := by
    refine div_ne_zero (LinkDiagram.sq_sub_inv_sq_ne_zero ha hr) (mul_ne_zero Complex.I_ne_zero ?_)
    exact Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (by exact_mod_cast (by omega : 0 < r)))
  have hX : AreOrientedHomeomorphic M.orientation.toOther M.toOther.orientation :=
    AreOrientedHomeomorphic.refl _
  obtain ⟨k, U, hconn, hcover, hclosed⟩ := exists_components (M := M.carrier)
  choose D o f hD using fun i =>
    haveI : CompactSpace (U i) := isCompact_iff_compactSpace.1 (hclosed i).isCompact
    haveI : ConnectedSpace (U i) := isConnected_iff_connectedSpace.1 (hconn i)
    exists_isSurgeryDiagram (M.orientation.restrictOpens (U i))
  refine ⟨∏ i, IsSO3KirbyMelvinValue.diagramValue r a (D i) (o i) (f i),
    ⟨⟨hr, hodd, Or.inl ha⟩, k, U, _, hconn, hcover, fun i => ⟨D i, o i, f i, hD i, rfl⟩, rfl⟩, ?_⟩
  rintro z ⟨-, k', U', w, hconn', hcover', hw, rfl⟩
  have h₁ := isMultiplicativeSO3RTInvariant_of_components hodd hr ha
    (oM := M.orientation) hcover
    (fun i T hT => eta_mul_diagramValue_isSO3RTInvariant hodd hr ha (hD i) hT) hX
  have h₂ := isMultiplicativeSO3RTInvariant_of_components hodd hr ha
    (oM := M.orientation) hcover' (w := fun i => LinkDiagram.so3Eta r a * w i)
    (fun i T hT => by
      obtain ⟨D', o', f', hD', hw'⟩ := hw i
      rw [hw']
      exact eta_mul_diagramValue_isSO3RTInvariant hodd hr ha hD' hT) hX
  obtain rfl : k' = k :=
    (card_eq_of_components hconn' hcover').trans (card_eq_of_components hconn hcover).symm
  have h := (M.toOther.existsUnique_isMultiplicativeSO3RTInvariant hr hodd ha).unique h₂ h₁
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin] at h
  exact mul_left_cancel₀ (pow_ne_zero _ hη) h

end Export.SO3Colours

end
