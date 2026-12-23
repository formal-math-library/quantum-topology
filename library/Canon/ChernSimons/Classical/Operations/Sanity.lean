/-
Tests of the operations on Chern–Simons lines.
-/
import Canon.ChernSimons.Classical.Action.Sanity
import Canon.ChernSimons.Classical.Field.Sanity
import Canon.ChernSimons.Classical.Operations
import Canon.FurtherTheory.CharacteristicCocycle.Sanity
import Canon.Lemmas.ChernSimons.CircleAction.Holonomy
import Canon.Lemmas.ChernSimons.ClassicalAction
import Canon.Lemmas.ChernSimons.FieldActions
import Canon.Lemmas.ChernSimons.FiniteLevel.TorusField
import Canon.Lemmas.ChernSimons.LineOperations
import Canon.Lemmas.ChernSimons.LinePushforward
import Canon.Lemmas.ChernSimons.RelativeCycles
import Canon.Lemmas.ChernSimons.SectionFormula
import Canon.Lemmas.ChernSimons.SlabDeck
import Canon.Lemmas.ChernSimons.TrivialCircleCut
import Canon.Lemmas.ChernSimons.TrivialFields
import Canon.Lemmas.ChernSimons.TrivialTranslate
import Canon.Lemmas.FurtherTheory.ChernSimons.DeckStep
import Canon.Lemmas.FurtherTheory.ChernSimons.FamilyPushforward
import Canon.Lemmas.FurtherTheory.ChernSimons.FiniteGaugeGroup
import Canon.Lemmas.FurtherTheory.ChernSimons.SectionChange
import Canon.Lemmas.Geometry.Manifold.ChainHomotopy
import Canon.Lemmas.Geometry.Manifold.SmoothSingularCycles

/-!
# Tests of the operations on Chern–Simons lines

* The exponential of the vertex sum is a unit vector, the action of the ball, multiplicative on
  disjoint unions and conjugated by reversal.
* Over empty surfaces the operations are those of the complex numbers: reversal is conjugation,
  the product is multiplication and the trace of a cut is the identity, while zero is no trace;
  the action of the empty manifold is one and the map of an isomorphism is the identity.
* For every universal data the holonomy of a closed field with a section is the exponential of
  the integral of its Chern–Simons form, with that sign.
* The character of a connection has the Chern–Weil form as its value on boundaries.  In dimension
  at most three it is natural and does not depend on the classifying map: over a constant map it is
  the integral of the transgression form, one quarter for a connection on the three-torus.  For the
  group `(ℤ / 4) ^ 3` it is one quarter on the torus, for the trivial group zero; there the holonomy
  and the action of a section are one.
* For a finite group `Γ` the holonomy is Freed and Quinn's action (1.2): for every cocycle `α` on
  `BΓ` with values in `ℝ/ℤ` there are universal data with the holonomy `exp (2πi α(F_* [X]))`.
* The flat field of `(ℤ / 4) ^ 3` on the torus has holonomy and action `exp (2πi / 4)`, told from
  its conjugate and from one; its bundle has no section, so it has no action of sections.  The
  holonomy is inverted on `-X` and multiplies on disjoint unions.
* For every universal data of the circle at the square of the winding cocycle a closed field on
  the torus has the holonomy and the action of sections `i`, and no other.
* A gauge transformation of the section changes the integral of the Chern–Simons form by an integer,
  that of formula (2.4).
* For every universal data a field has one action, of unit norm; it is natural in isomorphisms,
  multiplicative on disjoint unions, glued by the trace and conjugated on `-X` by the reversal.
* Reversals, products and traces exist and are unique, and a field with boundary has no holonomy.
* The boundary of a cut is the disjoint union of its three parts, so `a ⊗ b ⊗ conj c` is one element
  of its line, and the trace sends it to `⟨b, c⟩ a`.
* Every isomorphism of fields has one map of lines, an isometry; these compose and are smooth in the
  connection.  An automorphism over the identity of the two-torus has the map `i`.
-/

namespace ChernSimons.OperationsSanity

noncomputable section

open Bundle MulOpposite Supplements.ChernSimons
open scoped Manifold ContDiff ComplexConjugate

open ChernSimons.TrivialGroup

section General

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
  {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4} (D : UniversalData I G ξ lam)

/-- The line of a field on a closed surface. -/
abbrev Line (S : SurfaceField I G) := D.line S.surface.orientation S.connection

/-- The classifying maps of a field on a closed surface. -/
abbrev _root_.Supplements.ChernSimons.Maps (S : SurfaceField I G) :=
  PrincipalBundle.connectionMaps D.connection S.connection

/-- The fundamental cycles of the surface of a field. -/
abbrev _root_.Supplements.ChernSimons.SurfaceCycle (S : SurfaceField I G) :=
  Manifold.SmoothFundamentalCycle S.surface.orientation 2

/-- The map of lines of an isomorphism with identity maps is the identity. -/
theorem isPushforwardOf_id (S : SurfaceField I G) (h : S.Iso S)
    (hb : ⇑h.base = id) (hm : h.map = id) : IsPushforwardOf D h LinearMap.id := by
  refine ⟨h.mem_connectionMaps, h.proj_map, h.preserves, ?_⟩
  intro s F F' y y' hF hy
  have hF' : F' = F := Subtype.ext (by rw [hF, hm]; rfl)
  have hpush : ∀ c, Manifold.pushChain h.base.contMDiff 2 c = c := fun c => by
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb' => rw [map_add, ha, hb']
    | single σ n =>
      rw [Manifold.pushChain_single]
      exact congrArg (Finsupp.single · n) (Subtype.ext (funext fun x => congrFun hb _))
  have hy' : y' = y := by
    obtain ⟨c, hc⟩ := y
    obtain ⟨c', hc'⟩ := y'
    obtain rfl : c = c' := hy.trans (hpush c')
    rfl
  rw [hF', hy']
  rfl

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] in
/-- Empty stored boundary means a manifold without boundary points: the manifold is closed. -/
theorem boundary_eq_empty (W : ThreeManifoldField I G) [IsEmpty W.boundary.surface.carrier] :
    (𝓡∂ 3).boundary W.carrier = ∅ :=
  W.isBoundary.2.2.1.symm.trans (Set.range_eq_empty _)

/-- An action of sections is had only by fields with no boundary point and with a section, and
by one number: it is the value at each section and each fundamental cycle. -/
theorem isSectionAction_unique {W : ThreeManifoldField I G} {z z' : Circle}
    (h : IsSectionAction D W z) (h' : IsSectionAction D W z') :
    IsEmpty W.boundary.surface.carrier ∧ z = z' := by
  refine ⟨boundary_eq_empty_iff.1 h.1, ?_⟩
  obtain ⟨σ, hσ, hσp⟩ := h.2.1
  obtain ⟨x⟩ := h.2.2.1
  rw [h.2.2.2 σ hσ hσp x, h'.2.2.2 σ hσ hσp x]

section Character

variable {EX HX : Type} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX]
  {IX : ModelWithCorners ℝ EX HX} {X : Type} [TopologicalSpace X] [ChartedSpace HX X]
  [IsManifold IX ∞ X] {EP HP : Type} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP} {P : PrincipalBundle.{0} G X}
  [ChartedSpace HP P.E] [IsManifold IP ∞ P.E] {hP : P.IsSmooth IX I IP}
  {A : ∀ p : P.E, TangentSpace IP p →L[ℝ] GroupLieAlgebra I G} {hA : P.IsConnection I IP hP A}

/-- On boundaries the character is the period of the Chern–Weil form of the connection, modulo the
integers. -/
theorem pullbackCharacter_toCycles (x : FurtherTheory.CharacteristicCocycle D hA)
    (C : Manifold.SmoothSimplex IX X 4 →₀ ℤ) :
    (pullbackCharacter D x).1 (((Manifold.smoothSingularChainComplex IX X).toCycles 4 3).hom C) =
      (Manifold.chainIntegral IX x.curvature C : AddCircle (1 : ℝ)) := by
  show ((x.cochain (((Manifold.smoothSingularChainComplex IX X).iCycles 3).hom
    (((Manifold.smoothSingularChainComplex IX X).toCycles 4 3).hom C)) : ℝ) :
      AddCircle (1 : ℝ)) = _
  erw [Manifold.smoothSingularChainComplex.iCycles_toCycles IX X 3 C]
  show ((x.cochain (Manifold.chainBoundary 3 C) : ℝ) : AddCircle (1 : ℝ)) = _
  rw [x.cochain_boundary, AddCircle.coe_sub,
    (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨_, zsmul_one _⟩, sub_zero]

/-- Over a manifold of dimension at most three the character of a connection does not depend on the
classifying map: every cocycle has that of a classifying map of the connection. -/
theorem pullbackCharacter_eq_ofClassifyingMap [FiniteDimensional ℝ EX] [T2Space X]
    [SecondCountableTopology X] (hdim : Module.finrank ℝ EX ≤ 3)
    (x : FurtherTheory.CharacteristicCocycle D hA)
    (F : PrincipalBundle.connectionMaps D.connection A) {f : X → D.B}
    (hf : ContMDiff IX D.IB ∞ f) (hfF : ∀ p, f (P.proj p) = D.bundle.proj (F.1 p)) :
    pullbackCharacter D x = pullbackCharacter D (.ofClassifyingMap D hA F hf hfF) := by
  refine Subtype.ext (AddMonoidHom.ext fun z => ?_)
  exact FurtherTheory.CharacteristicCocycleSanity.cochain_eq_of_classifyingMap hdim x F hf hfF
    (congrArg (fun g => g.hom z) ((Manifold.smoothSingularChainComplex IX X).iCycles_d 3 2))

/-- The character depends on the bundle and the connection alone, over a manifold of dimension at
most three: two classifying maps, whatever connections they pull back, give the same one. -/
theorem pullbackCharacter_independent [FiniteDimensional ℝ EX] [T2Space X]
    [SecondCountableTopology X] (hdim : Module.finrank ℝ EX ≤ 3)
    (x y : FurtherTheory.CharacteristicCocycle D hA) :
    pullbackCharacter D x = pullbackCharacter D y := by
  obtain ⟨F, hF⟩ := D.exists_connectionMap IX (hdim.trans (by norm_num)) IP P hP A hA
  obtain ⟨f, hf, hfF⟩ := hP.exists_baseMap D.isSmooth hF.1 hF.2.1
  exact (pullbackCharacter_eq_ofClassifyingMap D hdim x ⟨F, hF⟩ hf hfF).trans
    (pullbackCharacter_eq_ofClassifyingMap D hdim y ⟨F, hF⟩ hf hfF).symm

end Character

/-- The smooth singular cycles of dimension three in a three-manifold. -/
abbrev Cycles (W : ThreeManifoldField I G) : ModuleCat.{0} ℤ :=
  (Manifold.smoothSingularChainComplex (𝓡∂ 3) W.carrier).cycles 3

/-- The chain of simplices that a cycle is. -/
abbrev chainOf {W : ThreeManifoldField I G} (z : Cycles W) :
    Manifold.SmoothSimplex (𝓡∂ 3) W.carrier 3 →₀ ℤ :=
  ((Manifold.smoothSingularChainComplex (𝓡∂ 3) W.carrier).iCycles 3).hom z

/-- The character is natural, as a characteristic class is: a map `g` of three-manifolds covered by
a map of bundles that pulls the connection back pulls the character back, `χ'(z) = χ(g_* z)`. -/
theorem pullbackCharacter_natural {W' W : ThreeManifoldField I G}
    (x' : FurtherTheory.CharacteristicCocycle D W'.isConnection)
    (x : FurtherTheory.CharacteristicCocycle D W.isConnection)
    (ψ : PrincipalBundle.connectionMaps W.connection W'.connection) {g : W'.carrier → W.carrier}
    (hg : ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞ g)
    (hgψ : ∀ p, W.bundle.proj (ψ.1 p) = g (W'.bundle.proj p)) (z' : Cycles W') (z : Cycles W)
    (hz : chainOf z = Manifold.pushChain hg 3 (chainOf z')) :
    (pullbackCharacter D x').1 z' = (pullbackCharacter D x).1 z := by
  have : SecondCountableTopology (EuclideanHalfSpace 3) :=
    inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin 3) // 0 ≤ x 0})
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) W.carrier
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) W'.carrier
  obtain ⟨F⟩ := (D.connectionMaps_nonempty_threeManifold W.isConnection).to_subtype
  obtain ⟨f, hf, hfF⟩ := D.exists_baseMap_threeManifold W.isSmooth F
  rw [pullbackCharacter_eq_ofClassifyingMap D finrank_euclideanSpace_fin.le x F hf hfF,
    pullbackCharacter_eq_ofClassifyingMap D finrank_euclideanSpace_fin.le x'
      ⟨F.1 ∘ ψ.1, PrincipalBundle.comp_mem_connectionMaps F.2 ψ.2⟩ (hf.comp hg) fun p =>
        (congrArg f (hgψ p)).symm.trans (hfF (ψ.1 p))]
  show (D.cochain (Manifold.pushChain (hf.comp hg) 3 (chainOf z')) : AddCircle (1 : ℝ)) =
    (D.cochain (Manifold.pushChain hf 3 (chainOf z)) : AddCircle (1 : ℝ))
  rw [hz]
  exact congrArg (fun C => ((D.cochain C : ℝ) : AddCircle (1 : ℝ)))
    (Manifold.pushChain_pushChain hg hf 3 _).symm

/-- Every closed field has a holonomy: the value of the character does not depend on the classifying
map or on the fundamental cycle. -/
theorem exists_isHolonomy (W : ThreeManifoldField I G) [IsEmpty W.boundary.surface.carrier] :
    ∃ z, IsHolonomy D W z := by
  obtain ⟨s, hs, -, hunit⟩ := exists_isActionOf D W
  obtain ⟨e, he⟩ := exists_lineEquiv_of_isEmpty D (S := W.boundary) inferInstance
  obtain ⟨⟨F'⟩, ⟨y⟩⟩ := exists_classifying_cycle D W.boundary
  have : IsEmpty W.boundary.bundle.E := ⟨fun q => isEmptyElim (W.boundary.bundle.proj q)⟩
  refine ⟨⟨s.1 F' y, mem_sphere_zero_iff_norm.2 (hunit F' y)⟩, boundary_eq_empty W,
    fun F f hf hfF x c hc => Subtype.ext ?_⟩
  refine (hs F F' x y f hf (funext fun q => isEmptyElim q) ?_ hfF).trans ?_
  · rw [x.chainBoundary_eq_zero_of_isEmpty W.isBoundary, Manifold.smoothChain_eq_zero y.chain,
      map_zero]
  · rw [← hc]
    rfl

/-- The holonomy of a closed field is the exponential of the invariant `CS(A)` of the field; in
particular it is unique. -/
theorem isHolonomy_eq_closedActionValue (W : ThreeManifoldField I G)
    {z : Circle} (hz : IsHolonomy D W z) {CS : AddCircle (1 : ℝ)}
    (hCS : D.IsClosedActionValue W.orientation W.connection CS) :
    z = AddCircle.toCircle CS := by
  obtain ⟨hbd, ⟨F, x, f, hf, hfF⟩, hall⟩ := hCS
  obtain ⟨c, hc⟩ := x.isFundamentalCycle.2.1
  have hx : Manifold.chainBoundary 2 x.chain = 0 := by
    apply Manifold.toSingularChain_injective 2
    rw [← Manifold.singularChainBoundary_toSingularChain, map_zero, ← hc]
    have hc0 : c = 0 := Finsupp.ext fun τ => by
      have h := (TopCat.toSSetObjEquiv _ _ τ (stdSimplex.vertex 0)).2
      simp [hbd] at h
    rw [hc0, map_zero]
  obtain ⟨u, hu⟩ :=
    Manifold.smoothSingularChainComplex.exists_iCycles_eq_succ (𝓡∂ 3) W.carrier 2 x.chain hx
  rw [hz.2 F f hf hfF x u hu, ← hall F x f hf hfF, ← hu]
  rfl

/-- The holonomy of a closed field is the exponential of the invariant `CS(A)` of the field. -/
theorem isHolonomy_iff_isClosedActionValue (W : ThreeManifoldField I G)
    [IsEmpty W.boundary.surface.carrier] (z : Circle) :
    IsHolonomy D W z ↔
      ∃ CS, D.IsClosedActionValue W.orientation W.connection CS ∧ z = AddCircle.toCircle CS := by
  constructor
  · intro hz
    obtain ⟨-, ⟨y⟩⟩ := exists_classifying_cycle D W.boundary
    obtain ⟨x₀, -⟩ := y.exists_chainBoundary_eq_push W.contMDiff_incl W.isBoundary
    obtain ⟨F₀⟩ := (D.connectionMaps_nonempty_threeManifold W.isConnection).to_subtype
    obtain ⟨f₀, hf₀, hfF₀⟩ := D.exists_baseMap_threeManifold W.isSmooth F₀
    have key : ∀ (F : PrincipalBundle.connectionMaps D.connection W.connection)
        (x : Manifold.SmoothFundamentalCycle W.orientation 3) (f : W.carrier → D.B)
        (hf : ContMDiff (𝓡∂ 3) D.IB ∞ f), (∀ p, f (W.bundle.proj p) = D.bundle.proj (F.1 p)) →
        z = AddCircle.toCircle
          (D.cochain (Manifold.pushChain hf 3 x.chain) : AddCircle (1 : ℝ)) := by
      intro F x f hf hfF
      obtain ⟨c, hc⟩ := Manifold.smoothSingularChainComplex.exists_iCycles_eq_succ (𝓡∂ 3) W.carrier
        2 x.chain (x.chainBoundary_eq_zero_of_isEmpty W.isBoundary)
      rw [hz.2 F f hf hfF x c hc, ← hc]
      rfl
    exact ⟨_, ⟨boundary_eq_empty W, ⟨F₀, x₀, f₀, hf₀, hfF₀⟩, fun F x f hf hfF =>
      AddCircle.injective_toCircle one_ne_zero ((key F x f hf hfF).symm.trans
        (key F₀ x₀ f₀ hf₀ hfF₀))⟩, key F₀ x₀ f₀ hf₀ hfF₀⟩
  · rintro ⟨CS, hCS, rfl⟩
    obtain ⟨w, hw⟩ := exists_isHolonomy D W
    rwa [← isHolonomy_eq_closedActionValue D W hw hCS]

/-- For every universal data the holonomy of a closed field is the action of each section: the
value of the cochain on the image of a fundamental cycle is the integral of the Chern–Simons form
pulled back by the section, with this sign and factor. -/
theorem isSectionAction_of_isHolonomy (W : ThreeManifoldField I G)
    [IsEmpty W.boundary.surface.carrier]
    (hsec : ∃ σ : W.carrier → W.bundle.E, ContMDiff (𝓡∂ 3) W.IP ∞ σ ∧
      ∀ p, W.bundle.proj (σ p) = p) {z : Circle} (hs : IsHolonomy D W z) :
    IsSectionAction D W z := by
  obtain ⟨-, ⟨y⟩⟩ := exists_classifying_cycle D W.boundary
  obtain ⟨x₀, -⟩ := y.exists_chainBoundary_eq_push W.contMDiff_incl W.isBoundary
  refine ⟨boundary_eq_empty W, hsec, ⟨x₀⟩, fun σ hσ hσp x => ?_⟩
  have : SecondCountableTopology (EuclideanHalfSpace 3) :=
    inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin 3) // 0 ≤ x 0})
  have : SecondCountableTopology W.carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) W.carrier
  obtain ⟨F⟩ := (D.connectionMaps_nonempty_threeManifold W.isConnection).to_subtype
  obtain ⟨f, hf, hfF⟩ := D.exists_baseMap_threeManifold W.isSmooth F
  have hx := x.chainBoundary_eq_zero_of_isEmpty W.isBoundary
  obtain ⟨u, hu⟩ :=
    Manifold.smoothSingularChainComplex.exists_iCycles_eq_succ (𝓡∂ 3) W.carrier 2 x.chain hx
  rw [hs.2 F f hf hfF x u hu]
  refine congrArg AddCircle.toCircle ?_
  rw [← D.cochain_pushChain_eq_chernSimonsForm W.isConnection finrank_euclideanSpace_fin.le F hf
    hfF hσ hσp hx, ← hu]
  rfl

/-- The integral over a fundamental cycle of a three-manifold of the pullback of a three-form `β` by
a map `f`. -/
abbrev pullIntegral {W : ThreeManifoldField I G} {EN HN N : Type} [NormedAddCommGroup EN]
    [NormedSpace ℝ EN] [TopologicalSpace HN] [TopologicalSpace N] [ChartedSpace HN N]
    {J : ModelWithCorners ℝ EN HN} (x : Manifold.SmoothFundamentalCycle W.orientation 3)
    (f : W.carrier → N) (β : (p : N) → TangentSpace J p [⋀^Fin 3]→L[ℝ] ℝ) : ℝ :=
  Manifold.chainIntegral (𝓡∂ 3) (Manifold.pullback (𝓡∂ 3) J f β) x.chain

/-- The integral `S_X(σ)` of the Chern–Simons form, pulled back by a map `σ` into the bundle. -/
abbrev sectionIntegral {W : ThreeManifoldField I G}
    (x : Manifold.SmoothFundamentalCycle W.orientation 3) (σ : W.carrier → W.bundle.E) : ℝ :=
  pullIntegral x σ (PrincipalBundle.chernSimonsForm I W.IP W.bundle (k := 1) D.form
    ⟨W.connection, W.isConnection⟩)

/-- The three-form `-⅙ ⟨θ ∧ [θ ∧ θ]⟩` on the group, with `θ` the Maurer–Cartan form. -/
abbrev _root_.Supplements.ChernSimons.cartanForm :
    (g : G) → TangentSpace I g [⋀^Fin 3]→L[ℝ] ℝ :=
  -(1 / 6 : ℝ) • Manifold.wedgeOne I (LieGroup.InvariantQuadraticForm.trCLM D.form)
    (LieGroup.leftMaurerCartan (G := G) I) (Manifold.wedgeOne I (LieGroup.lieBracketCLM I G)
      (LieGroup.leftMaurerCartan (G := G) I) (LieGroup.leftMaurerCartan (G := G) I))

/-- A gauge transformation `g : X → G` of the section changes the integral `S_X` by that of
`-⅙ ⟨g^*θ ∧ [g^*θ ∧ g^*θ]⟩`, (2.4), and this number is an integer. -/
theorem isSectionAction_gauge {W : ThreeManifoldField I G} {z : Circle}
    (hz : IsSectionAction D W z) {σ : W.carrier → W.bundle.E} (hσ : ContMDiff (𝓡∂ 3) W.IP ∞ σ)
    (hσp : ∀ p, W.bundle.proj (σ p) = p) {g : W.carrier → G} (hg : ContMDiff (𝓡∂ 3) I ∞ g)
    (x : Manifold.SmoothFundamentalCycle W.orientation 3) :
    ∃ n : ℤ, sectionIntegral D x (fun p => op (g p) • σ p) = sectionIntegral D x σ + n ∧
      n = pullIntegral (J := I) x g (cartanForm D) := by
  have : IsEmpty W.boundary.surface.carrier := (isSectionAction_unique D hz hz).1
  have h := FurtherTheory.chainIntegral_smul_chernSimonsForm D.form
    (⟨W.connection, W.isConnection⟩ : W.bundle.connections I W.IP W.isSmooth) hσ hg
    (x.chainBoundary_eq_zero_of_isEmpty W.isBoundary)
  have h1 := (hz.2.2.2 _ (W.isSmooth.contMDiff_smul.comp (hσ.prodMk hg))
    (fun p => (W.bundle.proj_smul _ _).trans (hσp p)) x).symm.trans (hz.2.2.2 σ hσ hσp x)
  have h2 := AddCircle.injective_toCircle one_ne_zero h1
  obtain ⟨n, hn⟩ := AddCircle.coe_eq_zero_iff (1 : ℝ) |>.1
    ((AddCircle.coe_sub (1 : ℝ) _ _).trans (sub_eq_zero.2 h2))
  rw [zsmul_one] at hn
  refine ⟨n, ?_, ?_⟩
  · rw [hn]; exact (add_sub_cancel _ _).symm
  · rw [FurtherTheory.WessZuminoWitten.form_eq, ← one_div] at h
    rw [hn]; exact sub_eq_iff_eq_add'.2 h

/-- Only the identity and conjugation occur: an isometry between lines keeps the modulus of
scalars. -/
theorem norm_ringHom_eq_of_isIsometry {S' S : SurfaceField I G} {σ : ℂ →+* ℂ}
    {Ψ : Line D S' →ₛₗ[σ] Line D S} (h : IsIsometry D Ψ) (z : ℂ) : ‖σ z‖ = ‖z‖ := by
  obtain ⟨u, hu, -⟩ := exists_isUnitVector D S'
  obtain ⟨⟨F⟩, ⟨y⟩⟩ := exists_classifying_cycle D S
  obtain ⟨⟨F'⟩, ⟨y'⟩⟩ := exists_classifying_cycle D S'
  have h1 := h.norm_eq (z • u) F y F' y'
  rw [LinearMap.map_smulₛₗ] at h1
  have h2 : ‖σ z * (Ψ u).1 F y‖ = ‖z * u.1 F' y'‖ := h1
  rwa [norm_mul, norm_mul, h.norm_eq u F y F' y', hu, mul_one, mul_one] at h2

/-- A linear map of lines is an isometry exactly when it is a bijection that keeps the norm of every
section. -/
theorem isIsometry_iff_norm_eq {S' S : SurfaceField I G}
    (Ψ : Line D S' →ₗ[ℂ] Line D S) :
    IsIsometry D Ψ ↔ Function.Bijective Ψ ∧
      ∀ (s : Line D S') F y F' y', ‖(Ψ s).1 F y‖ = ‖s.1 F' y'‖ :=
  ⟨fun h => ⟨h.bijective, fun s F y F' y' => h.norm_eq s F y F' y'⟩,
    fun h => IsIsometry.of_norm_eq h.1 h.2⟩

/-- Every surface has a reversal, it is an isometry, and there is only one. -/
theorem existsUnique_isReversal (S : SurfaceField I G) :
    ∃ Φ, IsReversal D S Φ ∧ IsIsometry D Φ ∧ ∀ Φ', IsReversal D S Φ' → Φ' = Φ := by
  obtain ⟨Φ, hΦ, hi⟩ := exists_isReversal D S
  refine ⟨Φ, hΦ, hi, fun Φ' hΦ' => LinearMap.ext fun s => ?_⟩
  obtain ⟨⟨F⟩, ⟨y⟩⟩ := exists_classifying_cycle D S
  obtain ⟨y', hy⟩ := y.exists_neg
  exact lineOf_ext_apply (F := F) (y := y) ((hΦ' s F y y' hy).trans (hΦ s F y y' hy).symm)

/-- The maps of isomorphisms compose: a composite is the map of any isomorphism with the composed
maps. -/
theorem isPushforwardOf_comp {S'' S' S : SurfaceField I G} {h' : S''.Iso S'} {h : S'.Iso S}
    {k : S''.Iso S} (hb : k.base = h'.base.trans h.base) (hm : k.map = h.map ∘ h'.map)
    {Ψ' : Line D S'' →ₗ[ℂ] Line D S'} {Ψ : Line D S' →ₗ[ℂ] Line D S}
    (hΨ' : IsPushforwardOf D h' Ψ') (hΨ : IsPushforwardOf D h Ψ) :
    IsPushforwardOf D k (Ψ.comp Ψ') := by
  show D.IsPushforward k.map k.base (Ψ.comp Ψ')
  rw [hb, hm]
  exact hΨ.comp hΨ' h.mem_connectionMaps h'.preserves

/-- The maps of lines of inverse isomorphisms are inverse to one another, so the map goes
forwards along the isomorphism. -/
theorem isPushforwardOf_inverse {S' S : SurfaceField I G} {h' : S'.Iso S} {h : S.Iso S'}
    {k : S'.Iso S'} (hk : ⇑k.base = id) (hkm : k.map = id)
    (hb : k.base = h'.base.trans h.base) (hm : k.map = h.map ∘ h'.map)
    {Ψ' : Line D S' →ₗ[ℂ] Line D S} {Ψ : Line D S →ₗ[ℂ] Line D S'}
    (hΨ' : IsPushforwardOf D h' Ψ') (hΨ : IsPushforwardOf D h Ψ) :
    Ψ.comp Ψ' = LinearMap.id :=
  (isPushforwardOf_comp D hb hm hΨ' hΨ).unique (isPushforwardOf_id D S' k hk hkm)
    k.mem_connectionMaps k.preserves

/-- Every map of an isomorphism keeps the modulus of a section, at every classifying map and
cycle. -/
theorem norm_apply_of_isPushforwardOf {S' S : SurfaceField I G} {h : S'.Iso S}
    {Ψ : Line D S' →ₗ[ℂ] Line D S} (hΨ : IsPushforwardOf D h Ψ) (s : Line D S') (F y)
    (F' y') : ‖(Ψ s).1 F y‖ = ‖s.1 F' y'‖ := by
  obtain ⟨y₁, -, hy⟩ := y.exists_eq_push h.base h.preserves
  rw [hΨ.apply_eq h.mem_connectionMaps s F hy]
  exact norm_lineOf_apply s _ _ F' y'

/-- Every isomorphism of fields has a map of lines, only one, and it is an isometry: the map (1.9)
of any isomorphism. -/
theorem existsUnique_isPushforwardOf {S' S : SurfaceField I G} (h : S'.Iso S) :
    ∃ Ψ, IsPushforwardOf D h Ψ ∧ IsIsometry D Ψ ∧ ∀ Ψ', IsPushforwardOf D h Ψ' → Ψ' = Ψ := by
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ, IsPushforwardOf D h Ψ :=
    UniversalData.exists_isPushforward (D := D) h.mem_connectionMaps h.preserves h.proj_map
  refine ⟨Ψ, hΨ, IsIsometry.of_norm_eq ⟨fun s t e => ?_, fun t => ?_⟩
    (norm_apply_of_isPushforwardOf D hΨ), fun Ψ' hΨ' =>
      hΨ'.unique hΨ h.mem_connectionMaps h.preserves⟩
  all_goals
    obtain ⟨⟨F⟩, ⟨y⟩⟩ := exists_classifying_cycle D S
    obtain ⟨y', -, hy⟩ := y.exists_eq_push h.base h.preserves
    let F' : PrincipalBundle.connectionMaps D.connection S'.connection :=
      ⟨F.1 ∘ h.map, PrincipalBundle.comp_mem_connectionMaps F.2 h.mem_connectionMaps⟩
    have hval : ∀ s, (Ψ s).1 F y = s.1 F' y' :=
      fun s => hΨ.apply_eq h.mem_connectionMaps s F hy
  · refine lineOf_ext_apply (F := F') (y := y') ?_
    rw [← hval, ← hval, e]
  · obtain ⟨u, hu, -⟩ := exists_isUnitVector D S'
    have hne : u.1 F' y' ≠ 0 := norm_ne_zero_iff.1 (by rw [hu]; exact one_ne_zero)
    refine ⟨(t.1 F y / u.1 F' y') • u, lineOf_ext_apply (F := F) (y := y) ?_⟩
    rw [hval]
    exact div_mul_cancel₀ _ hne

/-- The maps of isomorphisms are smooth in the connection, as the lines are: along a family of
connections and its pullback by one bundle map they take smooth sections to smooth sections. -/
theorem isSmoothSection_isPushforwardOf {P' P : SurfaceBundle I G} {V : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {γ' : V → P'.Connection}
    {γ : V → P.Connection} (hγ : P.IsSmoothFamily γ)
    (h : ∀ v, (P'.field (γ' v)).Iso (P.field (γ v)))
    (hb : ∀ v, (h v).base = (h 0).base) (hm : ∀ v, (h v).map = (h 0).map)
    {Ψ : ∀ v, Line D (P'.field (γ' v)) →ₗ[ℂ] Line D (P.field (γ v))}
    (hΨ : ∀ v, IsPushforwardOf D (h v) (Ψ v)) {σ : ∀ v, Line D (P'.field (γ' v))}
    (hσ : IsSmoothSection D P' γ' σ) : IsSmoothSection D P γ fun v => Ψ v (σ v) :=
  FurtherTheory.ChernSimonsFamily.isSmoothSection_pushforward (ψ := (h 0).map) (φ := (h 0).base) hγ
    (fun v => by
      have e : D.IsPushforward (h v).map (h v).base (Ψ v) := hΨ v
      rwa [hb, hm] at e) hσ

/-- The product of a disjoint union exists, carries the tensor product of the lines bijectively
and is the only one. -/
theorem existsUnique_isUnionProduct {S₁ S₂ S : SurfaceField I G} {h₁ : S₁.Hom S} {h₂ : S₂.Hom S}
    (h : SurfaceField.IsUnion h₁ h₂) : ∃! μ, IsUnionProduct D h₁ h₂ μ := by
  obtain ⟨μ, hμ, -⟩ := exists_isUnionProduct D h
  refine ⟨μ, hμ, fun μ' hμ' => LinearMap.ext fun s₁ => LinearMap.ext fun s₂ => ?_⟩
  obtain ⟨⟨F⟩, ⟨y⟩⟩ := exists_classifying_cycle D S
  obtain ⟨Φ, hΦ, hΦo⟩ := h.exists_diffeomorph
  obtain ⟨y₁, y₂, hy⟩ := y.exists_split hΦ h₁.contMDiff_base h₂.contMDiff_base hΦo
  exact lineOf_ext_apply (F := F) (y := y)
    ((hμ'.2 s₁ s₂ F ⟨_, PrincipalBundle.comp_mem_connectionMaps F.2 h₁.mem_connectionMaps⟩
      ⟨_, PrincipalBundle.comp_mem_connectionMaps F.2 h₂.mem_connectionMaps⟩ y y₁ y₂ rfl rfl
      hy).trans (hμ.2 s₁ s₂ F _ _ y y₁ y₂ rfl rfl hy).symm)

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] in
/-- The boundary of a cut manifold is the disjoint union of `∂X` and the two copies of `Y`, and
every fundamental cycle of it is the sum of those of the three parts. -/
theorem cut_boundary_parts {W : ThreeManifoldField I G} {S : SurfaceField I G} (C : W.Cut S) :
    Function.Bijective (Sum.elim C.old.base (Sum.elim C.plus.base C.minus.base)) ∧
      ∀ y : Manifold.SmoothFundamentalCycle C.cut.boundary.surface.orientation 2,
        ∃ (y₀ : Manifold.SmoothFundamentalCycle W.boundary.surface.orientation 2)
          (y₁ y₂ : Manifold.SmoothFundamentalCycle S.surface.orientation 2),
          y.chain = Manifold.pushChain C.old.contMDiff_base 2 y₀.chain +
            Manifold.pushChain C.plus.contMDiff_base 2 y₁.chain -
            Manifold.pushChain C.minus.contMDiff_base 2 y₂.chain := by
  obtain ⟨Φ, hΦ, -⟩ := C.exists_diffeomorph_boundary
  exact ⟨hΦ ▸ Φ.bijective, exists_cut_cycle_split C⟩

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] in
/-- The three parts of the bundle over the boundary of a cut lie over `∂X`, `Y` and `-Y`, whose
disjoint union is the boundary as an oriented surface. -/
theorem _root_.Supplements.ChernSimons.exists_proj_cutBoundary {W : ThreeManifoldField I G}
    {S : SurfaceField I G} (C : W.Cut S) :
    ∃ Φ : (W.boundary.surface.carrier ⊕ (S.surface.carrier ⊕ S.reverse.surface.carrier)) ≃ₘ⟮𝓡 2,
        𝓡 2⟯ C.cut.boundary.surface.carrier,
      (W.boundary.surface.orientation.sum
        (S.surface.orientation.sum S.reverse.surface.orientation)).Preserves
          C.cut.boundary.surface.orientation Φ ∧
      ∀ p, C.cut.boundary.bundle.proj (cutBoundary C p) =
        Φ (p.map W.boundary.bundle.proj (Sum.map S.bundle.proj S.reverse.bundle.proj)) := by
  obtain ⟨Φ, hΦ, ho⟩ := C.exists_diffeomorph_boundary
  refine ⟨Φ, ho, fun p => ?_⟩
  rcases p with p | p | p
  exacts [(C.old.proj_map p).trans (congrFun hΦ (.inl _)).symm,
    (C.plus.proj_map p).trans (congrFun hΦ (.inr (.inl _))).symm,
    (C.minus.proj_map p).trans (congrFun hΦ (.inr (.inr _))).symm]

/-- Every cut has a trace and only one. -/
theorem existsUnique_isGluingTrace' {W : ThreeManifoldField I G} {S : SurfaceField I G}
    (C : W.Cut S) : ∃! Tr, IsGluingTrace D C Tr :=
  existsUnique_isGluingTrace D C

/-- The element `s` of the line of the boundary of a cut is `a ⊗ b ⊗ conj c`: at a classifying map
and the sum of cycles of the three parts, the one of `-Y` negated, its value is that of `a`, `b` and
`conj c` at the restrictions of the map and at the cycles. -/
def _root_.Supplements.ChernSimons.IsTensor {W : ThreeManifoldField I G} {S : SurfaceField I G}
    (C : W.Cut S) (a : Line D W.boundary) (b c : Line D S) (s : Line D C.cut.boundary) : Prop :=
  ∀ (F : Maps D C.cut.boundary) (F₀ : Maps D W.boundary) (F₁ F₂ : Maps D S)
    (y : SurfaceCycle C.cut.boundary) (y₀ : SurfaceCycle W.boundary) (y₁ y₂ : SurfaceCycle S),
    F₀.1 = F.1 ∘ C.old.map → F₁.1 = F.1 ∘ C.plus.map → F₂.1 = F.1 ∘ C.minus.map →
    y.chain = Manifold.pushChain C.old.contMDiff_base 2 y₀.chain +
      Manifold.pushChain C.plus.contMDiff_base 2 y₁.chain -
      Manifold.pushChain C.minus.contMDiff_base 2 y₂.chain →
    s.1 F y = a.1 F₀ y₀ * b.1 F₁ y₁ * conj (c.1 F₂ y₂)

/-- For all `a`, `b` and `c` exactly one element of the line of the boundary of the cut is
`a ⊗ b ⊗ conj c`, and every trace sends it to `⟨b, c⟩ a`. -/
theorem existsUnique_isGluingTrace_apply {W : ThreeManifoldField I G} {S : SurfaceField I G}
    (C : W.Cut S) {Tr : Line D C.cut.boundary →ₗ[ℂ] Line D W.boundary} (hTr : IsGluingTrace D C Tr)
    (a : Line D W.boundary) (b c : Line D S) :
    ∃! s, IsTensor D C a b c s ∧ ∀ (F : Maps D S) (y : SurfaceCycle S),
      Tr s = (b.1 F y * conj (c.1 F y)) • a := by
  obtain ⟨s, hs⟩ := exists_cut_section C a b c
  refine ⟨s, ⟨fun F F₀ F₁ F₂ y y₀ y₁ y₂ h₀ h₁ h₂ =>
    hs F F₀ F₁ F₂ y y₀ y₁ y₂ ((eq_cutBoundary_iff C).2 ⟨h₀, h₁, h₂⟩), fun F y =>
      Subtype.ext (funext fun F₀ => funext fun y₀ => hTr a b c s hs F₀ y₀ F y)⟩, fun t ht => ?_⟩
  obtain ⟨⟨F⟩, ⟨y⟩⟩ := exists_classifying_cycle D C.cut.boundary
  obtain ⟨y₀, y₁, y₂, hy⟩ := exists_cut_cycle_split C y
  exact lineOf_ext_apply (F := F) (y := y)
    ((ht.1 F ⟨_, PrincipalBundle.comp_mem_connectionMaps F.2 C.old.mem_connectionMaps⟩
      ⟨_, PrincipalBundle.comp_mem_connectionMaps F.2 C.plus.mem_connectionMaps⟩
      ⟨_, PrincipalBundle.comp_mem_connectionMaps F.2 C.minus.mem_connectionMaps⟩ y y₀ y₁ y₂
      rfl rfl rfl hy).trans (hs F _ _ _ y y₀ y₁ y₂
        ((eq_cutBoundary_iff C).2 ⟨rfl, rfl, rfl⟩) hy).symm)

/-- The product of a disjoint union, named only by its values, is a bijection from the tensor
product of the lines and an isometry. -/
theorem isUnionProduct_isometry {S₁ S₂ S : SurfaceField I G} {h₁ : S₁.Hom S} {h₂ : S₂.Hom S}
    {μ : Line D S₁ →ₗ[ℂ] Line D S₂ →ₗ[ℂ] Line D S} (hμ : IsUnionProduct D h₁ h₂ μ) :
    Function.Bijective (TensorProduct.lift μ) ∧ ∀ s₁ s₂ (F : Maps D S) (y : SurfaceCycle S)
      (F₁ : Maps D S₁) (y₁ : SurfaceCycle S₁) (F₂ : Maps D S₂) (y₂ : SurfaceCycle S₂),
        ‖(μ s₁ s₂).1 F y‖ = ‖s₁.1 F₁ y₁‖ * ‖s₂.1 F₂ y₂‖ := by
  obtain ⟨ν, hν, hb, hu⟩ := exists_isUnionProduct D hμ.1
  obtain rfl : μ = ν := (existsUnique_isUnionProduct D hμ.1).unique hμ hν
  refine ⟨hb, fun s₁ s₂ F y F₁ y₁ F₂ y₂ => ?_⟩
  obtain ⟨u₁, hu₁, hspan₁⟩ := exists_isUnitVector D S₁
  obtain ⟨u₂, hu₂, hspan₂⟩ := exists_isUnitVector D S₂
  obtain ⟨c₁, rfl⟩ := hspan₁ s₁
  obtain ⟨c₂, rfl⟩ := hspan₂ s₂
  simp only [map_smul, LinearMap.smul_apply]
  show ‖c₂ * (c₁ * (μ u₁ u₂).1 F y)‖ = ‖c₁ * u₁.1 F₁ y₁‖ * ‖c₂ * u₂.1 F₂ y₂‖
  simp only [norm_mul, hu u₁ u₂ hu₁ hu₂ F y, hu₁ F₁ y₁, hu₂ F₂ y₂, mul_one]
  exact mul_comm _ _

/-- For every universal data and field there is exactly one action, and it has unit norm. -/
theorem existsUnique_isActionOf (W : ThreeManifoldField I G) :
    (∃! s, IsActionOf D W s) ∧ ∀ s, IsActionOf D W s → IsUnitVector D s := by
  obtain ⟨s, hs, hu, hn⟩ := exists_isActionOf D W
  exact ⟨⟨s, hs, hu⟩, fun s' hs' => hu s' hs' ▸ hn⟩

/-- No multiple of an action by a number other than one is an action. -/
theorem not_isActionOf_smul {W : ThreeManifoldField I G} {s : Line D W.boundary}
    (hs : IsActionOf D W s) {c : ℂ} (hc : c ≠ 1) : ¬ IsActionOf D W (c • s) := fun h => by
  obtain ⟨⟨F⟩, ⟨y⟩⟩ := exists_classifying_cycle D W.boundary
  have h1 := (existsUnique_isActionOf D W).2 s hs F y
  have h2 : c * s.1 F y = s.1 F y :=
    congrArg (fun u : Line D W.boundary => u.1 F y) (isActionOf_unique h hs)
  have h0 : s.1 F y ≠ 0 := fun e => by simp [e] at h1
  exact hc (mul_right_cancel₀ h0 (h2.trans (one_mul _).symm))

/-- The map of lines of an isomorphism of fields carries the action to the action: functoriality,
(1.10). -/
theorem apply_action_of_isPushforwardOf {W' W : ThreeManifoldField I G} (φ : W'.Iso W)
    {Ψ : Line D W'.boundary →ₗ[ℂ] Line D W.boundary} (hΨ : IsPushforwardOf D φ.boundary Ψ)
    {s' : Line D W'.boundary} (hs' : IsActionOf D W' s') {s : Line D W.boundary}
    (hs : IsActionOf D W s) : Ψ s' = s :=
  isActionOf_natural hΨ hs' hs

/-- What reversal sends to the action of `X` is the action of `-X`: orientation, (1.12). -/
theorem isExponentiatedAction_of_isReversal {W : ThreeManifoldField I G}
    {Φ : Line D W.boundary.reverse →ₛₗ[starRingEnd ℂ] Line D W.boundary}
    (hΦ : IsReversal D W.boundary Φ) {s : Line D W.boundary} (hs : IsActionOf D W s)
    {t : Line D W.boundary.reverse} (ht : Φ t = s) :
    D.IsExponentiatedAction (-W.orientation) W.contMDiff_incl W.restriction W.connection
      (oY := W.boundary.reverse.surface.orientation) W.isBoundary.neg W.mem_connectionMaps
      W.proj_restriction t :=
  isExponentiatedAction_reverse hs fun F y y' h => by
    rw [← ht, hΦ t F y y' h, Complex.conj_conj]

/-- The product of a disjoint union carries the actions of the parts to the action:
additivity, (1.14). -/
theorem apply_action_of_isUnionProduct {W₁ W₂ W : ThreeManifoldField I G} {h₁ : W₁.Hom W}
    {h₂ : W₂.Hom W} (h : ThreeManifoldField.IsUnion h₁ h₂)
    {μ : Line D W₁.boundary →ₗ[ℂ] Line D W₂.boundary →ₗ[ℂ] Line D W.boundary}
    (hμ : IsUnionProduct D h₁.boundary h₂.boundary μ)
    {s₁ : Line D W₁.boundary} {s₂ : Line D W₂.boundary} {s : Line D W.boundary}
    (hs₁ : IsActionOf D W₁ s₁) (hs₂ : IsActionOf D W₂ s₂) (hs : IsActionOf D W s) :
    μ s₁ s₂ = s :=
  isUnionProduct_apply_action h hμ hs₁ hs₂ hs

/-- Every cut has a trace, and it carries the action of the cut field to the action: gluing,
(1.15). -/
theorem exists_trace_apply_action {W : ThreeManifoldField I G} {S : SurfaceField I G}
    (C : W.Cut S) : ∃ (Tr : Line D C.cut.boundary →ₗ[ℂ] Line D W.boundary) (s : Line D W.boundary)
      (sc : Line D C.cut.boundary), IsGluingTrace D C Tr ∧ IsActionOf D W s ∧
        IsActionOf D C.cut sc ∧ Tr sc = s := by
  obtain ⟨Tr, hTr, -⟩ := existsUnique_isGluingTrace' D C
  obtain ⟨s, hs, -⟩ := exists_isActionOf D W
  obtain ⟨sc, hsc, -⟩ := exists_isActionOf D C.cut
  exact ⟨Tr, s, sc, hTr, hs, hsc, isGluingTrace_apply_action hTr hs hsc⟩

/-- The holonomy of a closed field is the number that is its action. -/
theorem apply_eq_of_isHolonomy {W : ThreeManifoldField I G} {z : Circle} (hz : IsHolonomy D W z)
    {s : Line D W.boundary} (hs : IsActionOf D W s)
    (F' : PrincipalBundle.connectionMaps D.connection W.boundary.connection)
    (y : Manifold.SmoothFundamentalCycle W.boundary.surface.orientation 2) :
    s.1 F' y = z := by
  have := boundary_eq_empty_iff.1 hz.1
  have : IsEmpty W.boundary.bundle.E := ⟨fun q => isEmptyElim (W.boundary.bundle.proj q)⟩
  obtain ⟨x, hx⟩ := y.exists_chainBoundary_eq_push W.contMDiff_incl W.isBoundary
  obtain ⟨F⟩ := (D.connectionMaps_nonempty_threeManifold W.isConnection).to_subtype
  obtain ⟨f, hf, hfF⟩ := D.exists_baseMap_threeManifold W.isSmooth F
  obtain ⟨c, hc⟩ := Manifold.smoothSingularChainComplex.exists_iCycles_eq_succ (𝓡∂ 3) W.carrier 2
    x.chain (x.chainBoundary_eq_zero_of_isEmpty W.isBoundary)
  rw [hz.2 F f hf hfF x c hc, hs F F' x y f hf (funext fun q => isEmptyElim q) hx hfF, ← hc]
  rfl

/-- A closed field has one holonomy. -/
theorem isHolonomy_unique {W : ThreeManifoldField I G} {z z' : Circle}
    (hz : IsHolonomy D W z) (hz' : IsHolonomy D W z') : z = z' := by
  obtain ⟨s, hs, -⟩ := exists_isActionOf D W
  obtain ⟨⟨F⟩, ⟨y⟩⟩ := exists_classifying_cycle D W.boundary
  exact Subtype.ext ((apply_eq_of_isHolonomy D hz hs F y).symm.trans
    (apply_eq_of_isHolonomy D hz' hs F y))

/-- The holonomy of a closed field is the value on a fundamental cycle of the character of any
cocycle of its connection, also of one whose classifying map pulls back another connection. -/
theorem isHolonomy_iff_pullbackCharacter (W : ThreeManifoldField I G)
    [IsEmpty W.boundary.surface.carrier]
    (x : FurtherTheory.CharacteristicCocycle D W.isConnection)
    (y : Manifold.SmoothFundamentalCycle W.orientation 3) (c : Cycles W)
    (hc : chainOf c = y.chain) (z : Circle) :
    IsHolonomy D W z ↔ z = AddCircle.toCircle ((pullbackCharacter D x).1 c) := by
  have key : ∀ w : Circle, IsHolonomy D W w →
      w = AddCircle.toCircle ((pullbackCharacter D x).1 c) := fun w hw => by
    have : SecondCountableTopology (EuclideanHalfSpace 3) :=
      inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin 3) // 0 ≤ x 0})
    have : SecondCountableTopology W.carrier :=
      ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) W.carrier
    obtain ⟨F⟩ := (D.connectionMaps_nonempty_threeManifold W.isConnection).to_subtype
    obtain ⟨f, hf, hfF⟩ := D.exists_baseMap_threeManifold W.isSmooth F
    rw [hw.2 F f hf hfF y c hc,
      pullbackCharacter_eq_ofClassifyingMap D finrank_euclideanSpace_fin.le x F hf hfF]
  refine ⟨key z, fun h => ?_⟩
  obtain ⟨w, hw⟩ := exists_isHolonomy D W
  rwa [h, ← key w hw]

/-- The same field on the manifold with the opposite orientation. -/
@[reducible] def reverseField (W : ThreeManifoldField I G) : ThreeManifoldField I G :=
  { W with
    orientation := -W.orientation
    boundary := W.boundary.reverse
    isBoundary := W.isBoundary.neg }

/-- Reversing the orientation inverts the holonomy, the law (1.12). -/
theorem isHolonomy_reverseField {W : ThreeManifoldField I G} {z : Circle}
    (hz : IsHolonomy D W z) : IsHolonomy D (reverseField W) z⁻¹ := by
  refine ⟨hz.1, fun F f hf hfF x c hc => ?_⟩
  have hx : Manifold.IsFundamentalCycle W.orientation
      (Manifold.toSingularChain 3 (-x.chain)) := by
    have h := x.isFundamentalCycle.neg_orientation
    rwa [Manifold.Orientation.neg_neg, ← map_neg] at h
  rw [hz.2 F f hf hfF ⟨-x.chain, hx⟩ (-c)
      ((map_neg _ c).trans (congrArg Neg.neg hc)), map_neg,
    AddCircle.toCircle_neg, inv_inv]

/-- The holonomy of a disjoint union is the product of the holonomies, the law (1.14). -/
theorem isHolonomy_union {W₁ W₂ W : ThreeManifoldField I G} {h₁ : W₁.Hom W} {h₂ : W₂.Hom W}
    (h : ThreeManifoldField.IsUnion h₁ h₂) {z₁ z₂ z : Circle} (hz₁ : IsHolonomy D W₁ z₁)
    (hz₂ : IsHolonomy D W₂ z₂) (hz : IsHolonomy D W z) : z = z₁ * z₂ := by
  obtain ⟨μ, hμ, -, -⟩ := exists_isUnionProduct D h.2.1
  obtain ⟨s₁, hs₁, -⟩ := exists_isActionOf D W₁
  obtain ⟨s₂, hs₂, -⟩ := exists_isActionOf D W₂
  obtain ⟨s, hs, -⟩ := exists_isActionOf D W
  obtain ⟨⟨F⟩, ⟨y⟩⟩ := exists_classifying_cycle D W.boundary
  obtain ⟨Φ, hΦ, hΦo⟩ := SurfaceField.IsUnion.exists_diffeomorph h.2.1
  obtain ⟨y₁, y₂, hy⟩ := y.exists_split hΦ h₁.boundary.contMDiff_base h₂.boundary.contMDiff_base hΦo
  have e : (z : ℂ) = z₁ * z₂ := by
    rw [← apply_eq_of_isHolonomy D hz hs F y, ← isUnionProduct_apply_action h hμ hs₁ hs₂ hs,
      hμ.2 s₁ s₂ F ⟨_, PrincipalBundle.comp_mem_connectionMaps F.2 h₁.boundary.mem_connectionMaps⟩
        ⟨_, PrincipalBundle.comp_mem_connectionMaps F.2 h₂.boundary.mem_connectionMaps⟩
        y y₁ y₂ rfl rfl hy,
      apply_eq_of_isHolonomy D hz₁ hs₁, apply_eq_of_isHolonomy D hz₂ hs₂]
  exact Subtype.ext e

/-- The value `α(F_* c)` of a cocycle on the image of a chain of a three-manifold. -/
abbrev _root_.Supplements.ChernSimons.valueOnImage {W : ThreeManifoldField I G}
    (α : AlgebraicTopology.singularCocyclesB ℤ BG (AddCircle (1 : ℝ)) 3) (F : C(W.carrier, BG))
    (c : Manifold.SmoothSimplex (𝓡∂ 3) W.carrier 3 →₀ ℤ) : AddCircle (1 : ℝ) :=
  Finsupp.linearCombination ℤ (fun σ : Manifold.SmoothSimplex (𝓡∂ 3) W.carrier 3 =>
    AlgebraicTopology.singularCochainMap ℤ (AddCircle (1 : ℝ)) 3 F α.1 σ.toSingular) c

/-- A finite gauge group gives back the action (1.2): every cocycle `α` on `BΓ` with values in
`ℝ/ℤ` has universal data, at a level that it determines, for which the holonomy of a closed field is
`exp (2πi α(F_* [X]))`, with any classifying map `F` of the bundle and any fundamental cycle. -/
theorem exists_isHolonomy_iff_finite [Finite G] [T2Space G] (hξ : IsUniversalPrincipalBundle G ξ)
    (α : AlgebraicTopology.singularCocyclesB ℤ BG (AddCircle (1 : ℝ)) 3) :
    ∃ (lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4) (D : UniversalData I G ξ lam),
      ∀ (W : ThreeManifoldField I G) [IsEmpty W.boundary.surface.carrier] (F : C(W.carrier, BG)),
        (letI : MulAction G W.bundle.E :=
          MulAction.compHom W.bundle.E (MulEquiv.inv' G).toMonoidHom
         IsPrincipalBundle.IsClassifyingMap G ξ W.bundle.proj F) →
        ∀ (x : Manifold.SmoothFundamentalCycle W.orientation 3) (z : Circle),
          IsHolonomy D W z ↔ z = AddCircle.toCircle (valueOnImage α F x.chain) := by
  obtain ⟨lam, D, γ, hγ, hα⟩ :=
    FurtherTheory.ChernSimons.FiniteGaugeGroup.exists_universalData I hξ α
  refine ⟨lam, D, fun W _ F hF x z => ?_⟩
  have key : ∀ w, IsHolonomy D W w → w = AddCircle.toCircle (valueOnImage α F x.chain) :=
      fun w hw => by
    obtain ⟨K⟩ := (D.connectionMaps_nonempty_threeManifold W.isConnection).to_subtype
    obtain ⟨f, hf, hfK⟩ := D.exists_baseMap_threeManifold W.isSmooth K
    have hx := x.chainBoundary_eq_zero_of_isEmpty W.isBoundary
    obtain ⟨c, hc⟩ :=
      Manifold.smoothSingularChainComplex.exists_iCycles_eq_succ (𝓡∂ 3) W.carrier 2 x.chain hx
    rw [hw.2 K f hf hfK x c hc]
    refine congrArg AddCircle.toCircle (Eq.trans ?_
      (FurtherTheory.ChernSimons.FiniteGaugeGroup.coe_cochain_eq_pairing hγ hα K.2.1.continuous
        K.2.2.1 hf hfK hF hx))
    rw [← hc]
    rfl
  refine ⟨key z, fun h => ?_⟩
  obtain ⟨w, hw⟩ := exists_isHolonomy D W
  rwa [h, ← key w hw]

end General

/-- For every universal data of the circle at the square of the winding cocycle a connection of
the trivial bundle on the three-torus has the action of sections `i` and the same holonomy, and no
other: neither is one or conjugate to itself. -/
theorem exists_isSectionAction_I (D : UniversalData (𝓡 1) Circle
    (MilnorJoin.proj Circle)
    (Submodule.Quotient.mk
      (CircleLevel.windingSquare MilnorJoin.isPrincipalBundle_proj))) :
    ∃ (W : ThreeManifoldField (𝓡 1) Circle) (z : Circle), (z : ℂ) = Complex.I ∧
      IsSectionAction D W z ∧ IsHolonomy D W z ∧ ¬ IsSectionAction D W z⁻¹ ∧
        ¬ IsSectionAction D W 1 ∧ ¬ IsHolonomy D W z⁻¹ := by
  obtain ⟨W, z, hI, h1, hinv, hh, hs⟩ := CircleAction.exists_closedField_holonomy_I D
  exact ⟨W, z, hI, (hs z).2 rfl, (hh z).2 rfl, fun h => hinv ((hs _).1 h).symm,
    fun h => h1 ((hs _).1 h).symm, fun h => hinv ((hh _).1 h).symm⟩

/-- Over a constant map of bases the character is all transgression: for every universal data of
the circle at the square of the winding cocycle a connection on the three-torus has there the value
one quarter, although the universal cochain has no value on a constant map. -/
theorem exists_pullbackCharacter_constant (D : UniversalData (𝓡 1) Circle
    (MilnorJoin.proj Circle)
    (Submodule.Quotient.mk
      (CircleLevel.windingSquare MilnorJoin.isPrincipalBundle_proj))) :
    ∃ (x : FurtherTheory.CharacteristicCocycle D
        (CircleAction.isConnection_torusConnection (Real.sqrt (Real.pi / 2))))
      (z : ((Manifold.smoothSingularChainComplex (𝓡 3) (Manifold.FlatTorus 3)).cycles 3 :
        ModuleCat.{0} ℤ)),
      (∀ p q, x.base p = x.base q) ∧
        (pullbackCharacter D x).1 z = ((1 / 4 : ℝ) : AddCircle (1 : ℝ)) := by
  obtain ⟨x, y, hb, hv⟩ :=
    FurtherTheory.CharacteristicCocycleSanity.exists_constant_torus_quarter D
  obtain ⟨z, hz⟩ := Manifold.smoothSingularChainComplex.exists_iCycles_eq_succ (𝓡 3)
    (Manifold.FlatTorus 3) 2 y.chain y.chainBoundary_eq_zero
  refine ⟨x, z, hb, Eq.trans ?_ hv⟩
  rw [← hz]
  rfl

section Torus

open FiniteLevel

attribute [local instance] FiniteLevel.charts FiniteLevel.lieGroup

/-- For the group `(ℤ / 4)³` the character of the bundle `x ↦ 4 x` over the torus has the value one
quarter on every fundamental cycle: it is no function of the curvature, which vanishes. -/
theorem pullbackCharacter_torus
    (x : FurtherTheory.CharacteristicCocycle FiniteLevel.data FiniteLevel.isConnection_torus)
    (y : Manifold.SmoothFundamentalCycle (Manifold.FlatTorus.orientation 3) 3)
    (z : ((Manifold.smoothSingularChainComplex (𝓡 3) (Manifold.FlatTorus 3)).cycles 3 :
      ModuleCat.{0} ℤ))
    (hz : ((Manifold.smoothSingularChainComplex (𝓡 3) (Manifold.FlatTorus 3)).iCycles 3).hom z =
      y.chain) :
    (pullbackCharacter FiniteLevel.data x).1 z = ((1 / 4 : ℝ) : AddCircle (1 : ℝ)) := by
  obtain ⟨F, hF⟩ := FiniteLevel.data.exists_connectionMap (𝓡 3)
    (show Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) ≤ 4 by simp) (𝓡 3) FiniteLevel.torus
    FiniteLevel.isSmooth_torus 0 FiniteLevel.isConnection_torus
  obtain ⟨f, hf, hfF⟩ :=
    FiniteLevel.isSmooth_torus.exists_baseMap FiniteLevel.data.isSmooth hF.1 hF.2.1
  rw [pullbackCharacter_eq_ofClassifyingMap _ finrank_euclideanSpace_fin.le x ⟨F, hF⟩ hf hfF]
  refine Eq.trans ?_ (FiniteLevel.coe_cochain_torus hF hf hfF y)
  rw [← hz]
  rfl

/-- The flat field on the torus, a non-trivial bundle, has the holonomy `exp (2πi / 4)`. -/
theorem isHolonomy_torusField :
    IsHolonomy FiniteLevel.data FiniteLevel.torusField
      (AddCircle.toCircle ((1 / 4 : ℝ) : AddCircle (1 : ℝ))) := by
  have : IsEmpty FiniteLevel.torusField.boundary.surface.carrier :=
    inferInstanceAs (IsEmpty Empty)
  refine ⟨boundary_eq_empty _, fun F f hf hfF x c hc => ?_⟩
  have e := FiniteLevel.coe_cochain_torusField F hf hfF x
  rw [← hc] at e
  exact congrArg AddCircle.toCircle e.symm

/-- A quarter gives a holonomy that is neither one nor conjugate to itself: the conjugate is no
holonomy, and neither is one. -/
theorem not_isHolonomy_torusField_conj :
    ¬ IsHolonomy FiniteLevel.data FiniteLevel.torusField
        (AddCircle.toCircle ((-(1 / 4) : ℝ) : AddCircle (1 : ℝ))) ∧
      ¬ IsHolonomy FiniteLevel.data FiniteLevel.torusField 1 := by
  have key : ∀ b : ℝ, (4 : ℝ) * b = -1 ∨ b = 0 →
      ¬ IsHolonomy FiniteLevel.data FiniteLevel.torusField
        (AddCircle.toCircle (b : AddCircle (1 : ℝ))) := fun b hb h => by
    obtain ⟨F⟩ := (FiniteLevel.data.connectionMaps_nonempty_threeManifold
      FiniteLevel.torusField.isConnection).to_subtype
    obtain ⟨f, hf, hfF⟩ := FiniteLevel.data.exists_baseMap_threeManifold
      FiniteLevel.torusField.isSmooth F
    obtain ⟨x⟩ := FiniteLevel.nonempty_fundamentalCycle_torusField
    obtain ⟨c, hc⟩ := Manifold.smoothSingularChainComplex.exists_iCycles_eq_succ (𝓡∂ 3)
      FiniteLevel.torusField.carrier 2 x.chain x.chainBoundary_eq_zero
    have e := AddCircle.injective_toCircle one_ne_zero ((h.2 F f hf hfF x c hc).trans
      (isHolonomy_torusField.2 F f hf hfF x c hc).symm)
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1
      ((AddCircle.coe_sub (1 : ℝ) _ b).trans (sub_eq_zero.2 e.symm))
    rw [zsmul_eq_mul, mul_one] at hn
    rcases hb with hb | hb
    · have : (4 * n : ℤ) = 2 := by exact_mod_cast (by linarith : (4 : ℝ) * n = 2)
      omega
    · have : (4 * n : ℤ) = 1 := by exact_mod_cast (by linarith : (4 : ℝ) * n = 1)
      omega
  refine ⟨key _ (Or.inl (by norm_num)), ?_⟩
  simpa using key 0 (Or.inr rfl)

/-- The action of the torus is the number `exp (2πi / 4)`, not its conjugate. -/
theorem apply_eq_of_isActionOf_torusField
    {s : Line FiniteLevel.data FiniteLevel.torusField.boundary}
    (hs : IsActionOf FiniteLevel.data FiniteLevel.torusField s) (F' y) :
    s.1 F' y = (AddCircle.toCircle ((1 / 4 : ℝ) : AddCircle (1 : ℝ)) : ℂ) :=
  apply_eq_of_isHolonomy _ isHolonomy_torusField hs F' y

/-- The bundle over the torus has no section, so no number is the action of its sections,
although it has a holonomy. -/
theorem not_isSectionAction_torusField (z : Circle) :
    ¬ IsSectionAction FiniteLevel.data FiniteLevel.torusField z :=
  fun h => FiniteLevel.not_exists_section_torusField h.2.1

end Torus

section Deck

open FurtherTheory.DeckStep

attribute [local instance] FiniteLevel.charts FiniteLevel.lieGroup FiniteLevel.cyclicCharts
  FiniteLevel.isManifold_cyclic

/-- The step of the bundle of four tori over the two-torus moves no point of the surface, and its
map of lines is `i`, not the identity: it is known from the map of bundles. -/
theorem isPushforwardOf_deckIso_iff
    (Ψ : Line FiniteLevel.data slabField →ₗ[ℂ] Line FiniteLevel.data slabField) :
    IsPushforwardOf FiniteLevel.data deckIso Ψ ↔ Ψ = Complex.I • LinearMap.id := by
  have key : ∀ Φ, IsPushforwardOf FiniteLevel.data deckIso Φ → Φ = Complex.I • LinearMap.id :=
    fun _ h => FiniteLevel.eq_smul_id_of_isPushforward_deck h
  refine ⟨key Ψ, fun h => ?_⟩
  obtain ⟨Φ, hΦ, -⟩ := existsUnique_isPushforwardOf FiniteLevel.data deckIso
  rwa [h, ← key Φ hΦ]

/-- The map of lines of the step back, the inverse automorphism, is `-i`. -/
theorem isPushforwardOf_deckBackIso_iff
    (Ψ : Line FiniteLevel.data slabField →ₗ[ℂ] Line FiniteLevel.data slabField) :
    IsPushforwardOf FiniteLevel.data deckBackIso Ψ ↔ Ψ = (-Complex.I) • LinearMap.id := by
  have key : ∀ Φ, IsPushforwardOf FiniteLevel.data deckBackIso Φ →
      Φ = (-Complex.I) • LinearMap.id :=
    fun _ h => FiniteLevel.eq_smul_id_of_isPushforward_deck_symm h
  refine ⟨key Ψ, fun h => ?_⟩
  obtain ⟨Φ, hΦ, -⟩ := existsUnique_isPushforwardOf FiniteLevel.data deckBackIso
  rwa [h, ← key Φ hΦ]

end Deck

attribute [local instance] charts lieGroup

variable [MulAction Unit Unit] (a : ℝ)

/-- The section `exp (2πi a ∑ n F(τ(v₀)))` on a surface of the trivial group. -/
abbrev vertexVector (M : BordismB.ClosedOrientedManifold 2) : Line (data a) (surfaceField M) :=
  ⟨_, ActionSanity.vertexSection_mem a M.orientation⟩

/-- It has unit norm: the example. -/
theorem isUnitVector_vertexVector (M : BordismB.ClosedOrientedManifold 2) :
    IsUnitVector (data a) (vertexVector a M) :=
  fun _ _ => Circle.norm_coe _

/-- It is the action of the ball's field: the example. -/
theorem isActionOf_ballField :
    IsActionOf (data a) FieldSanity.ballField (vertexVector a FieldSanity.sphere) :=
  ActionSanity.isExponentiatedAction_vertexSection a _ _ _ FieldSanity.ballField.isBoundary

/-- Reversal carries the vector of `-Y` to the vector of `Y`: the cycle is negated and the value
conjugated. -/
theorem isReversal_apply_vertexVector (M : BordismB.ClosedOrientedManifold 2)
    {Φ : Line (data a) (surfaceField M).reverse →ₛₗ[starRingEnd ℂ] Line (data a) (surfaceField M)}
    (hΦ : IsReversal (data a) (surfaceField M) Φ)
    (F : PrincipalBundle.connectionMaps (data a).connection (surfaceField M).connection)
    (y : Manifold.SmoothFundamentalCycle M.orientation 2)
    (y' : Manifold.SmoothFundamentalCycle (surfaceField M).reverse.surface.orientation 2)
    (hy : y'.chain = -y.chain) :
    (Φ ⟨_, ActionSanity.vertexSection_mem a (-M.orientation)⟩).1 F y =
      (vertexVector a M).1 F y := by
  rw [hΦ _ F y y' hy]
  show conj (Circle.exp _ : ℂ) = (Circle.exp _ : ℂ)
  erw [hy]
  rw [map_neg, mul_neg, mul_neg, Circle.exp_neg, ← Circle.coe_inv_eq_conj, inv_inv]

/-- The vectors of the parts multiply to the vector of a disjoint union. -/
theorem isUnionProduct_apply_vertexVector (M N : BordismB.ClosedOrientedManifold 2)
    {S : BordismB.ClosedOrientedManifold 2}
    (h₁ : SurfaceField.Hom (surfaceField M) (surfaceField S))
    (h₂ : SurfaceField.Hom (surfaceField N) (surfaceField S))
    {μ : Line (data a) (surfaceField M) →ₗ[ℂ] Line (data a) (surfaceField N) →ₗ[ℂ]
      Line (data a) (surfaceField S)}
    (hμ : IsUnionProduct (data a) h₁ h₂ μ) (F : Maps (data a) (surfaceField S))
    (y : Manifold.SmoothFundamentalCycle S.orientation 2)
    (y₁ : Manifold.SmoothFundamentalCycle M.orientation 2)
    (y₂ : Manifold.SmoothFundamentalCycle N.orientation 2)
    (hy : y.chain = Manifold.pushChain h₁.contMDiff_base 2 y₁.chain +
      Manifold.pushChain h₂.contMDiff_base 2 y₂.chain) :
    (μ (vertexVector a M) (vertexVector a N)).1 F y = (vertexVector a S).1 F y := by
  have hm₁ : h₁.map = h₁.base := funext h₁.proj_map
  have hm₂ : h₂.map = h₂.base := funext h₂.proj_map
  rw [hμ.2 _ _ F
    ⟨F.1 ∘ h₁.base, mem_connectionMaps (F.2.1.comp h₁.contMDiff_base)⟩
    ⟨F.1 ∘ h₂.base, mem_connectionMaps (F.2.1.comp h₂.contMDiff_base)⟩
    y y₁ y₂ (congrArg (F.1 ∘ ·) hm₁).symm (congrArg (F.1 ∘ ·) hm₂).symm hy]
  show (Circle.exp _ : ℂ) * (Circle.exp _ : ℂ) = (Circle.exp _ : ℂ)
  erw [hy]
  rw [map_add, vertexSum_pushChain, vertexSum_pushChain,
    ← Circle.coe_mul, ← Circle.exp_add, mul_add, mul_add]

/-! ### Empty surfaces -/

/-- The number `z` as a vector of the line of the empty surface. -/
abbrev number (z : ℂ) : Line (data a) emptySurfaceField :=
  ⟨fun _ _ => z, UniversalData.const_mem_line (data a) _ _ z⟩

/-- There is a classifying map over the empty surface. -/
abbrev emptyMap :
    PrincipalBundle.connectionMaps (data a).connection emptySurfaceField.connection :=
  ⟨fun _ => (0 : ℝ), fun q => isEmptyElim q, fun _ q => isEmptyElim q, fun q => isEmptyElim q⟩

/-- The empty surface has a fundamental cycle. -/
abbrev emptyCycle :
    Manifold.SmoothFundamentalCycle emptySurfaceField.surface.orientation 2 :=
  ⟨0, by simp, by simp, fun p => isEmptyElim p⟩

/-- The only classifying map and the only cycle give all values of a vector. -/
theorem apply_eq (s : Line (data a) emptySurfaceField)
    (F : PrincipalBundle.connectionMaps (data a).connection emptySurfaceField.connection)
    (y : Manifold.SmoothFundamentalCycle emptySurfaceField.surface.orientation 2) :
    s.1 F y = s.1 (emptyMap a) emptyCycle := by
  obtain rfl : F = emptyMap a := Subtype.ext (funext fun q => isEmptyElim q)
  obtain ⟨c, hc⟩ := y
  obtain rfl : c = 0 := Manifold.smoothChain_eq_zero c
  rfl

/-- Zero is no unit vector. -/
theorem not_isUnitVector_zero : ¬ IsUnitVector (data a) (0 : Line (data a) emptySurfaceField) :=
  fun h => zero_ne_one (norm_zero.symm.trans (h (emptyMap a) emptyCycle))

/-- A number is a unit vector exactly if its absolute value is one. -/
theorem isUnitVector_number_iff {z : ℂ} : IsUnitVector (data a) (number a z) ↔ ‖z‖ = 1 :=
  ⟨fun h => h (emptyMap a) emptyCycle, fun h _ _ => h⟩

/-- The identity is an isometry. -/
theorem isIsometry_id :
    IsIsometry (data a) (LinearMap.id : Line (data a) emptySurfaceField →ₗ[ℂ] _) :=
  ⟨Or.inl rfl, Function.bijective_id, fun _ hs => hs⟩

/-- Doubling is no isometry. -/
theorem not_isIsometry_two :
    ¬ IsIsometry (data a)
      ((2 : ℂ) • (LinearMap.id : Line (data a) emptySurfaceField →ₗ[ℂ] _)) := fun h => by
  have h' := h.2.2 (number a 1) (fun _ _ => norm_one) (emptyMap a) emptyCycle
  simp at h'

/-- The reversal of the empty surface exists and is an isometry: complex conjugation. -/
theorem exists_isReversal_empty :
    ∃ Φ, IsReversal (data a) emptySurfaceField Φ ∧ IsIsometry (data a) Φ := by
  let y₀ : Manifold.SmoothFundamentalCycle emptySurfaceField.reverse.surface.orientation 2 :=
    ⟨0, by simp, by simp, fun p => isEmptyElim p⟩
  have heq : ∀ (s : Line (data a) emptySurfaceField.reverse) F y,
      s.1 F y = s.1 (emptyMap a) y₀ := fun s F y => by
    obtain rfl : F = emptyMap a := Subtype.ext (funext fun q => isEmptyElim q)
    obtain ⟨c, hc⟩ := y
    obtain rfl : c = 0 := Manifold.smoothChain_eq_zero c
    rfl
  let Φ : Line (data a) emptySurfaceField.reverse →ₛₗ[starRingEnd ℂ]
      Line (data a) emptySurfaceField :=
    { toFun := fun s => number a (conj (s.1 (emptyMap a) y₀))
      map_add' := fun s t => Subtype.ext (funext fun _ => funext fun _ => map_add _ _ _)
      map_smul' := fun z s => Subtype.ext (funext fun _ => funext fun _ => map_mul _ _ _) }
  refine ⟨Φ, fun s F y y' _ => congrArg conj (heq s F y').symm, Or.inr rfl,
    ⟨fun s t hst => ?_, fun t => ?_⟩,
    fun s hs F y => (RCLike.norm_conj _).trans (hs (emptyMap a) y₀)⟩
  · have h := congrArg (fun u : Line (data a) emptySurfaceField =>
      conj (u.1 (emptyMap a) emptyCycle)) hst
    simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, Complex.conj_conj] at h
    exact Subtype.ext (funext fun F => funext fun y => ((heq s F y).trans h).trans (heq t F y).symm)
  · exact ⟨⟨fun _ _ => conj (t.1 (emptyMap a) emptyCycle),
      UniversalData.const_mem_line (data a) _ _ _⟩, Subtype.ext (funext fun F => funext fun y =>
      (Complex.conj_conj _).trans (apply_eq a t F y).symm)⟩

/-- Multiplication is the product of the lines of two empty parts. -/
theorem exists_isUnionProduct_empty :
    ∃ μ, IsUnionProduct (data a) (emptyHom emptySurfaceField emptySurfaceField)
      (emptyHom emptySurfaceField emptySurfaceField) μ := by
  have hU : SurfaceField.IsUnion (emptyHom emptySurfaceField emptySurfaceField)
      (emptyHom emptySurfaceField emptySurfaceField) := by
    unfold SurfaceField.IsUnion
    exact ⟨Set.disjoint_iff_forall_ne.2 fun p => isEmptyElim p,
      codisjoint_iff_le_sup.2 fun p _ => isEmptyElim p⟩
  obtain ⟨μ, hμ, -⟩ := exists_isUnionProduct (data a) hU
  exact ⟨μ, hμ⟩

/-- Every product of two empty parts multiplies one and one to one. -/
theorem isUnionProduct_one_one
    {μ : Line (data a) emptySurfaceField →ₗ[ℂ] Line (data a) emptySurfaceField →ₗ[ℂ]
      Line (data a) emptySurfaceField}
    (hμ : IsUnionProduct (data a) (emptyHom emptySurfaceField emptySurfaceField)
      (emptyHom emptySurfaceField emptySurfaceField) μ) :
    (μ (number a 1) (number a 1)).1 (emptyMap a) emptyCycle = 1 := by
  rw [hμ.2 _ _ (emptyMap a) (emptyMap a) (emptyMap a) emptyCycle emptyCycle emptyCycle
    (funext fun q => isEmptyElim q) (funext fun q => isEmptyElim q) (by simp)]
  exact mul_one _

/-- A surface and itself make no disjoint union, so no map is the product of their lines. -/
theorem not_isUnionProduct_refl (M : BordismB.ClosedOrientedManifold 2) [hM : Nonempty M.carrier]
    (μ : Line (data a) (surfaceField M) →ₗ[ℂ] Line (data a) (surfaceField M) →ₗ[ℂ]
      Line (data a) (surfaceField M)) :
    ¬ IsUnionProduct (data a) (SurfaceField.Iso.refl (surfaceField M)).toHom
      (SurfaceField.Iso.refl (surfaceField M)).toHom μ :=
  fun h => h.1.disjoint.le_bot ⟨⟨hM.some, rfl⟩, ⟨hM.some, rfl⟩⟩

/-- For the cut along the empty surface the identity is the trace: `⟨b, c⟩` is `b conj c`. -/
theorem isGluingTrace_id : IsGluingTrace (data a) emptyCut LinearMap.id := by
  intro x b c s hs F₀ y₀ F y
  show s.1 F₀ y₀ = _
  rw [hs F₀ F₀ F F y₀ y₀ y y (funext fun q => isEmptyElim q)
    ((Manifold.smoothChain_eq_zero (M := emptySurfaceField.surface.carrier) _).trans
      (Manifold.smoothChain_eq_zero (M := emptySurfaceField.surface.carrier) _).symm)]
  ring

/-- The action of the empty manifold is one, and not just of norm one. -/
theorem eq_one_of_isActionOf (s : Line (data a) emptyField.boundary)
    (hs : IsActionOf (data a) emptyField s) : s.1 (emptyMap a) emptyCycle = 1 :=
  ActionSanity.eq_one_of_isEmpty (data a) hs
    ⟨fun _ => (0 : ℝ), fun q => isEmptyElim q, fun _ q => isEmptyElim q, fun q => isEmptyElim q⟩
    (emptyMap a) ⟨0, by simp, by simp, fun p => isEmptyElim p⟩ emptyCycle
    (funext fun q => isEmptyElim q) ((map_zero _).trans (map_zero _).symm)

/-- On the empty surface the map of lines of an isomorphism is the identity, with no scalar. -/
theorem eq_id_of_isPushforwardOf (h : emptySurfaceField.Iso emptySurfaceField)
    {Ψ : Line (data a) emptySurfaceField →ₗ[ℂ] Line (data a) emptySurfaceField}
    (hΨ : IsPushforwardOf (data a) h Ψ) : Ψ = LinearMap.id :=
  LinearMap.ext fun s => Subtype.ext (funext fun F => funext fun y =>
    hΨ.2.2.2 s F F y y (funext fun q => isEmptyElim q)
      ((Manifold.smoothChain_eq_zero (M := emptySurfaceField.surface.carrier) _).trans
        (Manifold.smoothChain_eq_zero (M := emptySurfaceField.surface.carrier) _).symm))

/-- Zero is no trace. -/
theorem not_isGluingTrace_zero : ¬ IsGluingTrace (data a) emptyCut 0 := fun h => by
  have h' := h (number a 1) (number a 1) (number a 1) (number a 1)
    (fun _ _ _ _ _ _ _ _ _ _ => by simp) (emptyMap a) emptyCycle (emptyMap a) emptyCycle
  have h1 : (0 : ℂ) = 1 * conj (1 : ℂ) * 1 := h'
  simp at h1

/-! ### Closed manifolds -/

/-- For the trivial group the character vanishes. -/
theorem pullbackCharacter_eq_zero {EX HX : Type} [NormedAddCommGroup EX] [NormedSpace ℝ EX]
    [TopologicalSpace HX] {IX : ModelWithCorners ℝ EX HX} {X : Type} [TopologicalSpace X]
    [ChartedSpace HX X] [IsManifold IX ∞ X] {EP HP : Type} [NormedAddCommGroup EP]
    [NormedSpace ℝ EP] [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
    {P : PrincipalBundle.{0} Unit X} [ChartedSpace HP P.E] [IsManifold IP ∞ P.E]
    {hP : P.IsSmooth IX (𝓡 0) IP}
    {A : ∀ p : P.E, TangentSpace IP p →L[ℝ] GroupLieAlgebra (𝓡 0) Unit}
    {hA : P.IsConnection (𝓡 0) IP hP A} (x : FurtherTheory.CharacteristicCocycle (data a) hA) :
    pullbackCharacter (data a) x = 0 := by
  refine Subtype.ext (AddMonoidHom.ext fun z => ?_)
  have hd : Manifold.chainBoundary 2
      (((Manifold.smoothSingularChainComplex IX X).iCycles 3).hom z) = 0 :=
    congrArg (fun g => g.hom z) ((Manifold.smoothSingularChainComplex IX X).iCycles_d 3 2)
  have hx : x.map ∈ PrincipalBundle.connectionMaps (data a).connection A :=
    ⟨x.contMDiff_map, x.map_smul, fun _ => ContinuousLinearMap.ext fun _ =>
      Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _⟩
  refine (congrArg (fun r : ℝ => (r : AddCircle (1 : ℝ)))
    (FurtherTheory.CharacteristicCocycleSanity.cochain_of_connectionMap x hx _)).trans ?_
  show ((edgeCochain a (Manifold.pushChain x.contMDiff_base 3
    (((Manifold.smoothSingularChainComplex IX X).iCycles 3).hom z)) : ℝ) :
      AddCircle (1 : ℝ)) = 0
  erw [edgeCochain_eq, Manifold.chainBoundary_pushChain x.contMDiff_base 2, hd]
  simp

/-- For the trivial group the holonomy of a closed manifold is one. -/
theorem isHolonomy_one (W : ThreeManifoldField (𝓡 0) Unit) [IsEmpty W.boundary.surface.carrier] :
    IsHolonomy (data a) W 1 := by
  refine ⟨boundary_eq_empty W, fun F f hf hfF x c _ => ?_⟩
  rw [pullbackCharacter_eq_zero]
  simp

/-- The holonomy of the empty manifold is one. -/
theorem eq_one_of_isHolonomy (z : Circle) (hz : IsHolonomy (data a) emptyField z) : z = 1 := by
  have h := hz.2
    ⟨fun _ => (0 : ℝ), fun q => isEmptyElim q, fun _ q => isEmptyElim q, fun q => isEmptyElim q⟩
    (fun p => isEmptyElim p) (fun p => isEmptyElim p) (fun p => isEmptyElim p)
  rw [h ⟨0, by simp, by simp, fun p => isEmptyElim p⟩ 0 (map_zero _)]
  simp

/-- Minus one is no holonomy of the empty manifold. -/
theorem not_isHolonomy_neg_one : ¬ IsHolonomy (data a) emptyField (Circle.exp Real.pi) :=
  fun h => by
    have h1 := congrArg ((↑) : Circle → ℂ) (eq_one_of_isHolonomy a _ h)
    rw [Circle.coe_exp, Complex.exp_pi_mul_I, Circle.coe_one] at h1
    norm_num at h1

/-- The ball is not closed, so no number is its holonomy or the action of a section. -/
theorem not_isHolonomy_ballField (z : Circle) :
    ¬ IsHolonomy (data a) FieldSanity.ballField z ∧
      ¬ IsSectionAction (data a) FieldSanity.ballField z := by
  have hn : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  obtain ⟨v⟩ := hn
  exact ⟨fun h => (boundary_eq_empty_iff.1 h.1).false v,
    fun h => (isSectionAction_unique _ h h).1.false v⟩

/-- The cylinder `[0, 1] × M` is not closed either. -/
theorem not_isHolonomy_cylinderThreeField (M : BordismB.ClosedOrientedManifold 2)
    [hM : Nonempty M.carrier] (z : Circle) : ¬ IsHolonomy (data a) (cylinderThreeField M) z :=
  fun h => (boundary_eq_empty_iff.1 h.1).false (Sum.inl hM.some)

/-- For the trivial group one is the action of every section: the form vanishes. -/
theorem isSectionAction_one (W : ThreeManifoldField (𝓡 0) Unit)
    [IsEmpty W.boundary.surface.carrier]
    (hsec : ∃ σ : W.carrier → W.bundle.E, ContMDiff (𝓡∂ 3) W.IP ∞ σ ∧
      ∀ p, W.bundle.proj (σ p) = p) : IsSectionAction (data a) W 1 := by
  obtain ⟨-, ⟨y⟩⟩ := exists_classifying_cycle (data a) W.boundary
  obtain ⟨x₀, -⟩ := y.exists_chainBoundary_eq_push W.contMDiff_incl W.isBoundary
  refine ⟨boundary_eq_empty W, hsec, ⟨x₀⟩, fun σ _ _ x => ?_⟩
  have h0 : Manifold.pullback (𝓡∂ 3) W.IP σ
      (PrincipalBundle.chernSimonsForm (𝓡 0) W.IP W.bundle (data a).form
        ⟨W.connection, W.isConnection⟩) = 0 := by
    funext p
    ext v
    have hp : ∀ q, PrincipalBundle.chernSimonsForm (𝓡 0) W.IP W.bundle (data a).form
        ⟨W.connection, W.isConnection⟩ q = 0 := fun q => by
      simp only [PrincipalBundle.chernSimonsForm, LieGroup.chernSimonsForm]
      erw [chernWeilForm_zero]
      refine (congrArg (fun z => ContinuousAlternatingMap.compContinuousLinearMap z _)
        ((intervalIntegral.integral_congr (g := fun _ =>
          (0 : (W.EP × EuclideanSpace ℝ (Fin 0)) [⋀^Fin (2 * 1 + 1)]→L[ℝ] ℝ)) fun t _ => ?_).trans
          intervalIntegral.integral_zero)).trans (ContinuousAlternatingMap.ext fun w => rfl)
      exact ContinuousAlternatingMap.ext fun w => rfl
    simp [Manifold.pullback, hp]
  rw [h0, Manifold.chainIntegral_zero]
  simp

/-- The action of a section of the empty manifold is one. -/
theorem eq_one_of_isSectionAction (z : Circle) (hz : IsSectionAction (data a) emptyField z) :
    z = 1 := by
  rw [hz.2.2.2 (fun p => p) (fun p => isEmptyElim p) (fun _ => rfl)
    ⟨0, by simp, by simp, fun p => isEmptyElim p⟩, map_zero, AddCircle.coe_zero]
  simp

/-- The circle times a surface, with the identity as section, has the action one of sections. -/
theorem isSectionAction_circleField (M : BordismB.ClosedOrientedManifold 2) :
    IsSectionAction (data a) (circleField M) 1 :=
  haveI : IsEmpty (circleField M).boundary.surface.carrier := inferInstanceAs (IsEmpty Empty)
  isSectionAction_one a (circleField M) ⟨id, contMDiff_id, fun _ => rfl⟩

/-- Minus one is no action of a section of the empty manifold. -/
theorem not_isSectionAction_neg_one :
    ¬ IsSectionAction (data a) emptyField (Circle.exp Real.pi) := fun h => by
  have h1 := congrArg ((↑) : Circle → ℂ) (eq_one_of_isSectionAction a _ h)
  rw [Circle.coe_exp, Complex.exp_pi_mul_I, Circle.coe_one] at h1
  norm_num at h1

/-- A translation of the torus other than the identity has a map of lines, and it keeps the
modulus of every section. -/
theorem exists_isPushforwardOf_translate {t : Manifold.FlatTorus 2} (ht : t ≠ 0) :
    ⇑(translateIso t).base ≠ id ∧ ∃ Ψ, IsPushforwardOf (data a) (translateIso t) Ψ :=
  ⟨translateIso_ne_id ht, exists_isPushforwardOf_translateIso a t⟩

/-- A cut along a surface that is not empty, that of `S¹ × M` along `{1} × M`, has a trace and
only one. -/
theorem existsUnique_isGluingTrace_circleCut (M : BordismB.ClosedOrientedManifold 2) :
    ∃! Tr, IsGluingTrace (data a) (circleCut M) Tr :=
  existsUnique_isGluingTrace' _ (circleCut M)

/-- On that cut the trace carries the action of `[0, 1] × M` to the action of `S¹ × M`. -/
theorem trace_circleCut_apply_action (M : BordismB.ClosedOrientedManifold 2) :
    ∃ (Tr : Line (data a) (circleCut M).cut.boundary →ₗ[ℂ] Line (data a) (circleField M).boundary)
      (s : Line (data a) (circleField M).boundary) (sc : Line (data a) (circleCut M).cut.boundary),
      IsGluingTrace (data a) (circleCut M) Tr ∧ IsUnitVector (data a) s ∧
        IsActionOf (data a) (circleCut M).cut sc ∧ Tr sc = s := by
  obtain ⟨Tr, s, sc, hTr, hs, hsc, h⟩ := exists_trace_apply_action (data a) (circleCut M)
  exact ⟨Tr, s, sc, hTr, (existsUnique_isActionOf _ _).2 s hs, hsc, h⟩

end

end ChernSimons.OperationsSanity
