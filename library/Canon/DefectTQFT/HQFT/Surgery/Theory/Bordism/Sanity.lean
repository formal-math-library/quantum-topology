/-
Tests for extended coloured cobordisms.
-/
import Canon.DGGPR.DecoratedSurface
import Canon.DefectTQFT.HQFT.ExtendedHQFT.Sanity
import Canon.DefectTQFT.HQFT.Surgery.Theory.Bordism
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.TorusLines
import Canon.Lemmas.FurtherTheory.GraphHQFT.BareComposite
import Canon.Lemmas.FurtherTheory.GraphHQFT.BeadedComposite
import Canon.Lemmas.FurtherTheory.GraphHQFT.MarkedTorus
import Canon.Lemmas.HQFT.AbsorbCylinder
import Canon.Lemmas.Supplements.GraphHQFT.ForgetBasepoints
import Canon.Lemmas.Supplements.GraphHQFT.LagrangianExchange
import Canon.Lemmas.Manifold.CompactCohomologyOneFinite
import Canon.Lemmas.FurtherNotions.SurgeryHQFT.SolidTorus
import Canon.Lemmas.FieldTheoryResults.RTDefect.ClassSplit.PartCohomology
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.Unique.GluingExists

/-!
# Tests for extended coloured cobordisms

* Every coloured surface carries a Lagrangian subspace; the zero subspace of a torus and half of the
  classes of two tori are none.  Surfaces without marked points are extended X-surfaces.
* For the trivial group a marked point has one colour, which can be any object, and so has an arc;
  over a one-point space there is only one class of maps.
* A coloured cobordism has one extension of each weight.
* A composite has exactly one weight, and two empty manifolds have no composite with points.
  Cylinders between three Lagrangian subspaces have the weight `a + b - μ(λ₁, λ₂, λ₃)`, which is
  `a + b + 1` for three lines of a torus; the cylinder of weight zero is a unit; over a surface
  without first cohomology weights are added.
* Cobordisms without graphs compose as weighted X-cobordisms do.
* Over a torus with a marked point two cylinders with an arc compose to the cylinder with a coupon
  in the arc, for one colour of the coupon and one weight.
* For the trivial group and a one-point space the extended coloured surfaces up to isomorphism are
  the source's punctured surfaces with Lagrangian subspaces, wherever their base points are.
* Closed manifolds need no graph, and Lagrangian subspaces put no condition on a cobordism.
* The weight of a composite depends only on the morphisms that the cobordisms represent, and
  composition is associative, weights included.
* A cobordism from the empty surface carries to its outgoing surface the classes that extend over
  it; two solid tori glued by a quarter turn have a composite, whose weight is corrected by one.
-/

noncomputable section

namespace DefectTQFT.SurgeryBordismSanity

open CategoryTheory MonoidalCategory TensorCat HQFT AlgebraicTopology ExtendedHQFTSanity
open FurtherTheory.GraphHQFT Manifold.FlatTorus SurfaceModel ExtendedColouredXGraph
open scoped Manifold ContDiff

universe w w' v' v u

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  (S : BraidedGCrossed k G C) (φ : FundamentalGroup.Concat X x ≃* G)

/-! ### Surfaces -/

/-- An extended X-surface as an extended coloured surface without marked points. -/
def unmarked (M : ExtendedXSurface X x) : ExtendedColouredSurface S φ where
  toColouredSurface := .ofXManifold S φ M.toXManifold
  lagrangian := M.lagrangian
  isLagrangian := M.isLagrangian

variable {S φ}

/-- **Example.**  Every coloured surface, with marked points or not, has a Lagrangian subspace. -/
theorem exists_extendedColouredSurface (M : ColouredSurface S φ) :
    ∃ E : ExtendedColouredSurface S φ, E.toColouredSurface = M := by
  obtain ⟨β, hβ⟩ := FieldTheoryResults.RTDefect.exists_isCupPairing (closedSurface M)
  have : FiniteDimensional ℝ (singularCohomologyB ℝ (closedSurface M).carrier ℝ 1) :=
    singularCohomologyB.finite_one_of_compactSpace ℝ ℝ (𝓡 2) _
  obtain ⟨L, hL, hmax⟩ := (wellFounded_gt
    (α := Submodule ℝ (singularCohomologyB ℝ (closedSurface M).carrier ℝ 1))).has_min
    {L | ∀ a ∈ L, ∀ b ∈ L, β a b = 0} ⟨⊥, fun a ha b _ => by
      rw [(Submodule.mem_bot ℝ).1 ha, map_zero, LinearMap.zero_apply]⟩
  exact ⟨⟨M, L, β, hβ, hL, fun L' hle hL' => (hle.eq_or_lt).elim (fun e => e.ge)
    fun hlt => absurd hlt (hmax L' hL')⟩, rfl⟩

/-- **Non-example.**  The torus with the zero subspace is no extended coloured surface. -/
theorem not_exists_torus_bot :
    ¬ ∃ E : ExtendedColouredSurface S φ, E.toColouredSurface = .ofXManifold S φ (torusX x) ∧
      HEq E.lagrangian (⊥ : Submodule ℝ (singularCohomologyB ℝ (torusX x).M ℝ 1)) := by
  rintro ⟨⟨T, L, h⟩, rfl, h0⟩
  cases eq_of_heq h0
  exact not_exists_extTorus_bot x ⟨⟨torusX x, ⊥, h⟩, rfl, HEq.rfl⟩

/-- **Non-example.**  Two tori with the classes that vanish on the second one, half of all classes,
are no extended coloured surface. -/
theorem not_exists_twoTori_ker :
    ¬ ∃ E : ExtendedColouredSurface S φ, E.toColouredSurface = .ofXManifold S φ (twoTori x) ∧
      HEq E.lagrangian (LinearMap.ker (singularCohomologyB.map ℝ ℝ 1 (ContinuousMap.sumInr :
        C(Manifold.FlatTorus 2, Manifold.FlatTorus 2 ⊕ Manifold.FlatTorus 2)))) := by
  rintro ⟨⟨T, L, h⟩, rfl, h0⟩
  exact ExtendedHQFTSanity.not_exists_twoTori_ker x ⟨⟨sumX x (torusX x) (torusX x), L, h⟩, rfl, h0⟩

/-- **The notion without marked points.**  An X-surface with a subspace of its first cohomology is
an extended coloured surface without marked points if and only if it is an extended X-surface. -/
theorem exists_unmarked_iff (M : XManifold.{0} X x 2)
    (L : Submodule ℝ (singularCohomologyB ℝ M.M ℝ 1)) :
    (∃ E : ExtendedColouredSurface S φ, E.toColouredSurface = .ofXManifold S φ M ∧
      HEq E.lagrangian L) ↔ ∃ E : ExtendedXSurface X x, E.toXManifold = M ∧ HEq E.lagrangian L := by
  constructor
  · rintro ⟨⟨T, L, h⟩, rfl, h0⟩
    cases eq_of_heq h0
    exact ⟨⟨M, _, h⟩, rfl, HEq.rfl⟩
  · rintro ⟨E, rfl, h⟩
    exact ⟨unmarked S φ E, rfl, h⟩

/-- **The source's surfaces.**  For the trivial group, a closed surface with marked points, an
object for each of them and a Lagrangian subspace, as an extended coloured surface. -/
def ofObjects [Subsingleton G] (M : MarkedSurface X x) (U : M.marks → C)
    (hU : ∀ a, S.grading.component 1 (U a)) {L : Submodule ℝ (singularCohomologyB ℝ M.M ℝ 1)}
    (hL : ({ carrier := M.M, orientation := M.orientation.toOrientation } :
      BordismB.ClosedOrientedManifold 2).IsLagrangianB L) : ExtendedColouredSurface S φ where
  toColouredSurface := .ofTracks M (fun a => (M.exists_track a).choose_spec.some) U
    fun a => by rw [Subsingleton.elim (MarkedSurface.elem φ _) 1]; exact hU a
  lagrangian := L
  isLagrangian := hL

/-- There every track of a marked point has its object as colour. -/
theorem nonempty_colour_iso [Subsingleton G] {M : MarkedSurface X x} {U : M.marks → C}
    (hU : ∀ a, S.grading.component 1 (U a)) {L : Submodule ℝ (singularCohomologyB ℝ M.M ℝ 1)}
    (hL : ({ carrier := M.M, orientation := M.orientation.toOrientation } :
      BordismB.ClosedOrientedManifold 2).IsLagrangianB L) {p : M.Point} {a : M.marks}
    (γ : M.Track p a) : Nonempty ((ofObjects (φ := φ) M U hU hL).colour γ ≅ U a) :=
  ⟨(S.action.congrIso (Subsingleton.elim _ 1)).app _ ≪≫ S.action.unitIso.app _⟩

/-- Over a one-point space a surface carries only one class of maps. -/
theorem mapClass_eq [Subsingleton X] (E : ExtendedColouredSurface S φ)
    (c : BasedMap.HomotopyClass X x ↥E.marksᶜ (Subtype.val ⁻¹' E.basepoints)) : E.mapClass = c := by
  obtain ⟨f, hf⟩ := Quotient.exists_rep E.mapClass
  obtain ⟨g, rfl⟩ := Quotient.exists_rep c
  rw [← hf]
  exact congrArg _ (Subtype.ext (ContinuousMap.ext fun _ => Subsingleton.elim _ _))

/-! ### Cobordisms -/

variable [RightRigidCategory C]

/-- **The source's graphs.**  For the trivial group all tracks of an arc have the same colour, up to
isomorphism. -/
theorem nonempty_arc_colour_iso [Subsingleton G] {M N : ExtendedColouredSurface S φ}
    (P : ExtendedColouredXGraph M N) {p q : P.Point} {r : Fin P.graph.arcs}
    (γ : P.Track p (.inl r)) (γ' : P.Track q (.inl r)) :
    Nonempty (P.colouring.colour γ' ≅ P.colouring.colour γ) :=
  ⟨P.colouring.iso (γ'.trans γ.symm) γ γ' (by
    rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.trans_refl]) 1 (Subsingleton.elim _ _) ≪≫ S.action.unitIso.app _⟩

/-- A coloured cobordism has exactly one extension of each weight. -/
theorem existsUnique_weight {M N : ExtendedColouredSurface S φ}
    (P : ColouredCobordism M.toColouredSurface N.toColouredSurface) (n : ℤ) :
    ∃! Q : ExtendedColouredXGraph M N, Q.toCobordism = P ∧ Q.weight = n :=
  ⟨⟨P, n⟩, ⟨rfl, rfl⟩, by rintro ⟨_, _⟩ ⟨rfl, rfl⟩; rfl⟩

variable (S φ) in
/-- A weighted X-cobordism whose bases are identified with extended X-surfaces, as an extended
coloured graph with no strata. -/
def bare (W : WeightedXCobordism X x) {M N : ExtendedXSurface X x} (f : M.Iso W.base₀)
    (e : N.Iso W.base₁) : ExtendedColouredXGraph (unmarked S φ M) (unmarked S φ N) where
  toCobordism := .ofXCobordism S φ W.toXCobordism f.toXHomeomorph e.toXHomeomorph
  weight := W.weight

/-! ### Composition -/

/-- The Lagrangian subspace of the incoming surface carried through the manifold. -/
def push {L M : ExtendedColouredSurface S φ} (P : ExtendedColouredXGraph L M) :
    Submodule ℝ (singularCohomologyB ℝ M.M ℝ 1) :=
  (L.lagrangian.comap (restrict P.source)).map (restrict P.target)

/-- The Lagrangian subspace of the outgoing surface carried back through the manifold. -/
def pull {M N : ExtendedColouredSurface S φ} (P : ExtendedColouredXGraph M N) :
    Submodule ℝ (singularCohomologyB ℝ M.M ℝ 1) :=
  (N.lagrangian.comap (restrict P.target)).map (restrict P.source)

/-- Any intersection form of the middle surface gives the weight of a composite. -/
theorem isComposite_iff {L M N : ExtendedColouredSurface S φ} {P : ExtendedColouredXGraph L M}
    {R : ExtendedColouredXGraph M N} {Q : ExtendedColouredXGraph L N}
    (h : Nonempty (P.toCobordism.Composite R.toCobordism Q.toCobordism))
    {β : LinearMap.BilinForm ℝ (singularCohomologyB ℝ M.M ℝ 1)}
    (hβ : (closedSurface M.toColouredSurface).IsCupPairing (p := 1) (q := 1) ℝ β) :
    P.IsComposite R Q ↔
      Q.weight = P.weight + R.weight - β.maslovIndexB (push P) M.lagrangian (pull R) := by
  refine ⟨?_, fun hw => ⟨h, β, hβ, hw⟩⟩
  rintro ⟨-, β', hβ', hw⟩
  rwa [← hβ'.eq hβ]

/-- A composite of the coloured cobordisms is a composite of the extended graphs for exactly one
weight. -/
theorem existsUnique_isComposite {L M N : ExtendedColouredSurface S φ}
    (P : ExtendedColouredXGraph L M) (R : ExtendedColouredXGraph M N)
    {Q : ColouredCobordism L.toColouredSurface N.toColouredSurface}
    (h : Nonempty (P.toCobordism.Composite R.toCobordism Q)) :
    ∃! n : ℤ, P.IsComposite R ⟨Q, n⟩ := by
  obtain ⟨β, hβ, -⟩ := id M.isLagrangian
  exact ⟨_, (isComposite_iff (Q := ⟨Q, _⟩) h hβ).2 rfl, fun n hn =>
    (isComposite_iff (Q := ⟨Q, _⟩) h hβ).1 hn⟩

/-- **Non-example.**  Two empty manifolds are composed to no manifold with points. -/
theorem isEmpty_of_isComposite {L M N : ExtendedColouredSurface S φ}
    {P : ExtendedColouredXGraph L M} {R : ExtendedColouredXGraph M N}
    {Q : ExtendedColouredXGraph L N} (h : P.IsComposite R Q) (hP : IsEmpty P.space.W)
    (hR : IsEmpty R.space.W) : IsEmpty Q.space.W := by
  obtain ⟨⟨D⟩, -⟩ := h
  refine ⟨fun w => ?_⟩
  obtain ⟨p, -⟩ | ⟨p, -⟩ := D.range_union.ge (Set.mem_univ w)
  exacts [hP.false p, hR.false p]

/-- Over a surface without first cohomology, such as a sphere or the empty surface, the weights are
added. -/
theorem isComposite_iff_add {L M N : ExtendedColouredSurface S φ} {P : ExtendedColouredXGraph L M}
    {R : ExtendedColouredXGraph M N} {Q : ExtendedColouredXGraph L N}
    (h : Nonempty (P.toCobordism.Composite R.toCobordism Q.toCobordism))
    (hM : Subsingleton (singularCohomologyB ℝ M.M ℝ 1)) :
    P.IsComposite R Q ↔ Q.weight = P.weight + R.weight := by
  obtain ⟨β, hβ⟩ : ∃ β : LinearMap.BilinForm ℝ (singularCohomologyB ℝ M.M ℝ 1),
      (closedSurface M.toColouredSurface).IsCupPairing (p := 1) (q := 1) ℝ β :=
    M.isLagrangian.imp fun _ h => h.1
  have h0 : ∀ a b, β a b = 0 := fun a b => by rw [Subsingleton.elim a 0, map_zero]; rfl
  rw [isComposite_iff h hβ, LinearMap.BilinForm.maslovIndexB_eq_zero_of_forall_mem β
    (fun a _ b _ => h0 a b) (fun a _ b _ => by simp [Subsingleton.elim a 0]), sub_zero]

/-- The outgoing Lagrangian subspace carried back to a surface that is identified with the incoming
base. -/
theorem pull_bare (W : WeightedXCobordism X x) {M : ExtendedXSurface X x} (f : M.Iso W.base₀) :
    pull (bare S φ W f (isoRefl x W.base₁)) =
      W.pullLagrangian.map (singularCohomologyB.map ℝ ℝ 1
        ⟨f.toXHomeomorph.toDiffeomorph, f.toXHomeomorph.toDiffeomorph.continuous⟩) := by
  have h : restrict (bare S φ W f (isoRefl x W.base₁)).source =
      singularCohomologyB.map ℝ ℝ 1
        ⟨f.toXHomeomorph.toDiffeomorph, f.toXHomeomorph.toDiffeomorph.continuous⟩ ∘ₗ
      singularCohomologyB.map ℝ ℝ 1
        (⟨W.toXCobordism.incl₀, W.toXCobordism.isClosedEmbedding₀.continuous⟩ :
          C(W.toXCobordism.xBase₀.M, W.toXCobordism.W)) :=
    singularCohomologyB.map_comp ℝ ℝ 1
      (⟨W.toXCobordism.incl₀, W.toXCobordism.isClosedEmbedding₀.continuous⟩ :
        C(W.toXCobordism.xBase₀.M, W.toXCobordism.W))
      ⟨f.toXHomeomorph.toDiffeomorph, f.toXHomeomorph.toDiffeomorph.continuous⟩
  rw [pull, h]
  exact Submodule.map_comp _ _ _

/-- **The notion without graphs.**  Weighted X-cobordisms that are glued as manifolds are composed
as weighted X-cobordisms if and only if they are composed as extended coloured graphs. -/
theorem isComposite_iff_isGluing {W₀ W₁ W : WeightedXCobordism X x} (f : W₀.base₁.Iso W₁.base₀)
    (g : XCobordism.Gluing W₀.toXCobordism W₁.toXCobordism W.toXCobordism f.toXHomeomorph)
    (e₀ : W₀.base₀.Iso W.base₀) (e₁ : W₁.base₁.Iso W.base₁) (h₀ : e₀.toXHomeomorph = g.base₀)
    (h₁ : e₁.toXHomeomorph = g.base₁) :
    (bare S φ W₀ (isoRefl x _) (isoRefl x _)).IsComposite (bare S φ W₁ f (isoRefl x _))
      (bare S φ W e₀ e₁) ↔ WeightedXCobordism.IsGluing W₀ W₁ W f g := by
  obtain ⟨β, hβ⟩ : ∃ β : LinearMap.BilinForm ℝ (singularCohomologyB ℝ W₀.toXCobordism.xBase₁.M ℝ 1),
      (toClosedSurface W₀.toXCobordism.xBase₁).IsCupPairing (p := 1) (q := 1) ℝ β :=
    W₀.isLagrangian₁.imp fun _ h => h.1
  refine (isComposite_iff (P := bare S φ W₀ (isoRefl x _) (isoRefl x _))
    (R := bare S φ W₁ f (isoRefl x _)) (Q := bare S φ W e₀ e₁) (β := β) ?_ hβ).trans ?_
  · exact ColouredCobordism.nonempty_composite_ofXCobordism g (.refl _) _ _ _ _ _ _ (fun _ => rfl)
      (fun m => by rw [h₀]; rfl) fun m => by rw [h₁]; rfl
  · rw [pull_bare]
    refine ⟨fun h => ⟨?_, ?_, β, hβ, h⟩, ?_⟩
    · exact (congrArg (fun e : XManifold.XHomeomorph _ _ => W.lagrangian₀.map
        (singularCohomologyB.map ℝ ℝ 1 ⟨e.toDiffeomorph, e.toDiffeomorph.continuous⟩))
          h₀).symm.trans e₀.map_lagrangian
    · exact (congrArg (fun e : XManifold.XHomeomorph _ _ => W.lagrangian₁.map
        (singularCohomologyB.map ℝ ℝ 1 ⟨e.toDiffeomorph, e.toDiffeomorph.continuous⟩))
          h₁).symm.trans e₁.map_lagrangian
    · rintro ⟨-, -, β', hβ', hw⟩
      rwa [← hβ'.eq hβ]

variable (S φ) in
/-- The cylinder over an X-surface, with no graph, between two Lagrangian subspaces. -/
def cylinder (M : XManifold.{0} X x 2) {L L' : Submodule ℝ (singularCohomologyB ℝ M.M ℝ 1)}
    (hL : (toClosedSurface M).IsLagrangianB L) (hL' : (toClosedSurface M).IsLagrangianB L')
    (n : ℤ) : ExtendedColouredXGraph (unmarked S φ ⟨M, L, hL⟩) (unmarked S φ ⟨M, L', hL'⟩) where
  toCobordism := .ofXCobordism S φ M.cylinderCobordism (.refl _) (.refl _)
  weight := n

section Cylinder

variable {M : XManifold.{0} X x 2} {L₁ L₂ L₃ : Submodule ℝ (singularCohomologyB ℝ M.M ℝ 1)}
  (h₁ : (toClosedSurface M).IsLagrangianB L₁) (h₂ : (toClosedSurface M).IsLagrangianB L₂)
  (h₃ : (toClosedSurface M).IsLagrangianB L₃)

/-- **The correction.**  Cylinders over a surface between three Lagrangian subspaces compose to the
cylinder whose weight is the sum of the weights minus the Maslov index of the subspaces, and to no
other one. -/
theorem isComposite_cylinder_iff {β : LinearMap.BilinForm ℝ (singularCohomologyB ℝ M.M ℝ 1)}
    (hβ : (toClosedSurface M).IsCupPairing (p := 1) (q := 1) ℝ β) (a b c : ℤ) :
    (cylinder S φ M h₁ h₂ a).IsComposite (cylinder S φ M h₂ h₃ b) (cylinder S φ M h₁ h₃ c) ↔
      c = a + b - β.maslovIndexB L₁ L₂ L₃ :=
  (isComposite_iff (P := cylinder S φ M h₁ h₂ a) (R := cylinder S φ M h₂ h₃ b)
    (Q := cylinder S φ M h₁ h₃ c) (β := β)
    (ColouredCobordism.nonempty_composite_ofXCobordism (cylGluing x M) (.refl _) _ _ _ _ _ _
      (fun _ => rfl) (fun _ => rfl) fun _ => rfl) hβ).trans
    (congrArg₂ (fun A B => c = a + b - β.maslovIndexB A L₂ B)
      (pushLagrangian_cylW x M L₁ L₂ h₁ h₂ a) (pullLagrangian_cylW x M L₂ L₃ h₂ h₃ b)).to_iff

end Cylinder

variable (S φ) in
/-- The cylinder over the torus, with no graph, from one non-zero line to another. -/
def lineCylinder {u u' : singularCohomologyB ℝ (Manifold.FlatTorus 2) ℝ 1} (hu : u ≠ 0)
    (hu' : u' ≠ 0) (n : ℤ) :=
  cylinder S φ (torusX x) (isLagrangianB_line x hu) (isLagrangianB_line x hu') n

/-- **The sign of the correction.**  The cylinders from the first winding line of the torus to the
second and from the second to that of the sum compose to a cylinder of weight `a + b + 1`. -/
theorem isComposite_torus_iff (a b c : ℤ) :
    (lineCylinder (x := x) S φ (windingClassOne_ne_zero ℝ) (windingClassTwo_ne_zero ℝ)
        a).IsComposite (lineCylinder S φ (windingClassTwo_ne_zero ℝ) windingSum_ne_zero b)
      (lineCylinder S φ (windingClassOne_ne_zero ℝ) windingSum_ne_zero c) ↔ c = a + b + 1 := by
  refine (isComposite_cylinder_iff (S := S) (φ := φ) (M := torusX x) _ _ _
    ((isCupPairing_torusX_iff x).2 rfl) a b c).trans ?_
  erw [LinearMap.BilinForm.maslovIndex_span_singleton _ (periodForm_self ℝ)
    (periodForm_windingClassOne_windingClassTwo ℝ)]
  rw [sub_neg_eq_add]

variable (S φ) in
/-- A weighted cobordism with another Lagrangian subspace of its outgoing base and another weight,
as an extended coloured graph with no strata. -/
def retarget (W : WeightedXCobordism X x)
    {L : Submodule ℝ (singularCohomologyB ℝ W.toXCobordism.xBase₁.M ℝ 1)}
    (hL : (toClosedSurface W.toXCobordism.xBase₁).IsLagrangianB L) (c : ℤ) :
    ExtendedColouredXGraph (unmarked S φ W.base₀) (unmarked S φ ⟨W.toXCobordism.xBase₁, L, hL⟩) :=
  bare S φ ⟨W.toXCobordism, W.lagrangian₀, W.isLagrangian₀, L, hL, c⟩ (isoRefl x W.base₀)
    (isoRefl x ⟨W.toXCobordism.xBase₁, L, hL⟩)

/-- **A cylinder glued on.**  A weighted cobordism with the cylinder over its outgoing base between
two Lagrangian subspaces glued on is the same cobordism, with the weight corrected by the Maslov
index of the subspace carried through it and of those two. -/
theorem isComposite_bare_iff (W : WeightedXCobordism X x)
    {β : LinearMap.BilinForm ℝ (singularCohomologyB ℝ W.toXCobordism.xBase₁.M ℝ 1)}
    (hβ : (toClosedSurface W.toXCobordism.xBase₁).IsCupPairing (p := 1) (q := 1) ℝ β)
    {L : Submodule ℝ (singularCohomologyB ℝ W.toXCobordism.xBase₁.M ℝ 1)}
    (hL : (toClosedSurface W.toXCobordism.xBase₁).IsLagrangianB L) (b c : ℤ) :
    (bare S φ W (isoRefl x _) (isoRefl x _)).IsComposite
        (cylinder S φ W.toXCobordism.xBase₁ W.isLagrangian₁ hL b) (retarget S φ W hL c) ↔
      c = W.weight + b - β.maslovIndexB W.pushLagrangian W.lagrangian₁ L := by
  obtain ⟨u, h₀, h₁, D, hD₀, hD₁, hu⟩ := W.toXCobordism.exists_absorbed₁
  refine (isComposite_iff (P := bare S φ W (isoRefl x _) (isoRefl x _))
    (R := cylinder S φ W.toXCobordism.xBase₁ W.isLagrangian₁ hL b) (Q := retarget S φ W hL c)
    (β := β) (ColouredCobordism.nonempty_composite_ofXCobordism D hu _ _ _ _ _ _ (fun _ => rfl)
      (fun m => ?_) fun m => ?_) hβ).trans
      (congrArg (fun B => c = _ - β.maslovIndexB _ _ B)
        (pullLagrangian_cylW x W.toXCobordism.xBase₁ W.lagrangian₁ L W.isLagrangian₁ hL b)).to_iff
  · exact W.toXCobordism.isClosedEmbedding₀.injective ((hD₀ m).symm.trans (D.incl₀_comp m))
  · exact W.toXCobordism.isClosedEmbedding₁.injective ((hD₁ m).symm.trans (D.incl₁_comp m))

/-- **The unit.**  The cylinder of weight zero from a Lagrangian subspace to itself is a unit: glued
to a weighted cobordism it does not change the weight. -/
theorem isComposite_unit_iff (W : WeightedXCobordism X x) (c : ℤ) :
    (bare S φ W (isoRefl x _) (isoRefl x _)).IsComposite
        (cylinder S φ W.toXCobordism.xBase₁ W.isLagrangian₁ W.isLagrangian₁ 0)
        (bare S φ { W with weight := c } (isoRefl x W.base₀) (isoRefl x W.base₁)) ↔
      c = W.weight := by
  obtain ⟨β, hβ, h⟩ := id W.isLagrangian₁
  have hμ := β.maslovIndexB_eq_zero_of_forall_mem (L₁ := W.pushLagrangian) h.1
    fun v _ w hw hvw => (Submodule.add_mem_iff_left _ hw).1 hvw
  refine (isComposite_bare_iff W hβ W.isLagrangian₁ 0 c).trans
    ((congrArg (fun z : ℤ => c = W.weight + 0 - z) hμ).to_iff.trans ?_)
  rw [add_zero, sub_zero]

/-! ### With a marked point -/

section Marked

variable {A : Type} [CommGroup A] (a : A) {u₁ u₂ : singularCohomologyB ℝ (Manifold.FlatTorus 2) ℝ 1}
  (h₁ : u₁ ≠ 0) (h₂ : u₂ ≠ 0)

/-- The torus with one marked point, coloured by a line, and with the line of a class. -/
def markedTorus : ExtendedColouredSurface (lines (1 : A →* PUnit.{1})) pointEquiv where
  toColouredSurface := pin (exists_upright_torus PUnit.unit).choose_spec.2.2.1
    (exists_upright_torus PUnit.unit).choose_spec.2.2.2 pointEquiv a
      (ContinuousMap.const (torusX PUnit.unit.{1}).M PUnit.unit) fun _ _ => rfl
  lagrangian := Submodule.span ℝ {u₁}
  isLagrangian := isLagrangianB_line (PUnit.unit : PUnit.{1}) h₁

/-- The cylinder over it with a vertical arc, between the lines of two classes.  The arc and the
marked point have the same colour, identified by a scalar. -/
def arcCylinder (s : ℚˣ) (n : ℤ) : ExtendedColouredXGraph (markedTorus a h₁) (markedTorus a h₂) :=
  ⟨strand (exists_upright_torus PUnit.unit).choose_spec.2.2.1
    (exists_upright_torus PUnit.unit).choose_spec.2.2.2 pointEquiv a _ (fun _ _ => rfl) s, n⟩

/-- The cylinder with two arcs and between them a coupon, coloured by a scalar. -/
def couponCylinder (c : ℚ) (n : ℤ) :
    ExtendedColouredXGraph (markedTorus a h₁) (markedTorus a h₂) :=
  ⟨beaded (exists_upright_torus PUnit.unit).choose_spec.2.2.1
    (exists_upright_torus PUnit.unit).choose_spec.2.2.2 pointEquiv a _ (fun _ _ => rfl) c, n⟩

/-- **With a graph.**  Two cylinders over the torus with a marked point are composed to the cylinder
with a coupon at the place where they are glued if and only if the coupon has the product of their
scalars as colour and the weight is the sum, corrected as for cylinders without graph. -/
theorem isComposite_marked_iff (s u : ℚˣ) (c : ℚ) (l m n : ℤ) :
    (arcCylinder a (windingClassOne_ne_zero ℝ) (windingClassTwo_ne_zero ℝ) s l).IsComposite
        (arcCylinder a (windingClassTwo_ne_zero ℝ) windingSum_ne_zero u m)
        (couponCylinder a (windingClassOne_ne_zero ℝ) windingSum_ne_zero c n) ↔
      c = s * u ∧ n = l + m + 1 := by
  have hμ : l + m - (periodForm ℝ).maslovIndexB (Submodule.span ℝ {windingClassOne ℝ})
      (Submodule.span ℝ {windingClassTwo ℝ})
      (Submodule.span ℝ {windingClassOne ℝ + windingClassTwo ℝ}) = l + m + 1 := by
    rw [LinearMap.BilinForm.maslovIndex_span_singleton _ (periodForm_self ℝ)
      (periodForm_windingClassOne_windingClassTwo ℝ), sub_neg_eq_add]
  have key := fun hc : c = s * u =>
    (isComposite_iff
      (P := arcCylinder a (windingClassOne_ne_zero ℝ) (windingClassTwo_ne_zero ℝ) s l)
      (R := arcCylinder a (windingClassTwo_ne_zero ℝ) windingSum_ne_zero u m)
      (Q := couponCylinder a (windingClassOne_ne_zero ℝ) windingSum_ne_zero c n)
      (nonempty_composite_beaded_iff.2 hc) (β := periodForm ℝ)
      ((isCupPairing_torusX_iff (PUnit.unit : PUnit.{1})).2 rfl)).trans
    (congrArg₂ (fun A B => n = l + m - (periodForm ℝ).maslovIndexB A _ B)
      (map_comap_bottom (PUnit.unit : PUnit.{1}) (torusX PUnit.unit) _)
      (map_comap_top (PUnit.unit : PUnit.{1}) (torusX PUnit.unit) _)).to_iff
  exact ⟨fun H => have hc := nonempty_composite_beaded_iff.1 H.1
    ⟨hc, ((key hc).1 H).trans hμ⟩, fun H => (key H.1).2 (H.2.trans hμ.symm)⟩

end Marked

end DefectTQFT.SurgeryBordismSanity

namespace Supplements.SurgeryBordismSanity

open CategoryTheory MonoidalCategory TensorCat HQFT AlgebraicTopology
open DefectTQFT DefectTQFT.SurgeryBordismSanity DefectTQFT.SurfaceModel
open FurtherTheory.GraphHQFT Set ExtendedColouredXGraph
open scoped Manifold ContDiff

universe w w' v' v u

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

/-! ### The punctured surfaces of the source -/

/-- The punctured surface `D`, with its colours and Lagrangian subspace, is the extended coloured
surface `E` without its base points and its class of maps. -/
structure Underlying (D : DGGPR.DecoratedSurface C) (E : ExtendedColouredSurface S φ) where
  /-- The identification of the surfaces. -/
  toDiffeomorph : E.M ≃ₘ⟮𝓡 2, 𝓡 2⟯ D.surface.carrier
  preserves : E.orientation.toOrientation.Preserves D.surface.orientation toDiffeomorph
  map_lagrangian : D.lagrangian.map (singularCohomologyB.map ℝ ℝ 1
    ⟨toDiffeomorph, toDiffeomorph.continuous⟩) = E.lagrangian
  /-- The identification of the marked points. -/
  mark : E.marks ≃ D.marks
  pt_mark : ∀ a, (mark a).1.pt = toDiffeomorph a
  positive_mark : ∀ a, (mark a).1.positive = E.sign a
  vec_mark : ∀ a : E.marks, SameRay ℝ (mfderiv (𝓡 2) (𝓡 2) toDiffeomorph (a : E.M)
    (E.direction a).someVector : EuclideanSpace ℝ (Fin 2)) (mark a).1.vec
  colour_mark : ∀ {p : E.Point} {a : E.marks} (γ : E.Track p a),
    Nonempty (E.colour γ ≅ (mark a).1.colour)

/-- For the trivial group every object has degree one. -/
theorem component_one [Subsingleton G] (U : C) : S.grading.component 1 U := by
  obtain ⟨n, g, Y, b, hY, ⟨hb⟩, ⟨e⟩⟩ := S.grading.exists_decomposition U
  have := S.grading.isClosedUnderIsomorphisms 1
  exact (S.grading.component 1).prop_of_iso e.symm
    (S.grading.biproduct_mem 1 b hb fun i => Subsingleton.elim (g i) 1 ▸ hY i)

/-- **The source's surfaces.**  For the trivial group every extended coloured surface is one of the
source's punctured surfaces with base points and a class of maps. -/
theorem exists_underlying [Subsingleton G] (E : ExtendedColouredSurface S φ) :
    ∃ D : DGGPR.DecoratedSurface C, Nonempty (Underlying D E) := by
  choose p t using fun a => E.exists_track a
  let m (a : E.marks) : DGGPR.MarkedPoint C (closedSurface E.toColouredSurface) :=
    ⟨a.1, E.sign a, (E.direction a).someVector, (E.direction a).someVector_ne_zero,
      E.colour (t a).some⟩
  have hm : Function.Injective m := fun a b h => Subtype.ext (congrArg DGGPR.MarkedPoint.pt h)
  have := E.finite_marks.to_subtype
  refine ⟨⟨⟨closedSurface E.toColouredSurface, E.lagrangian, E.isLagrangian⟩, range m,
    finite_range m, ?_⟩, ⟨⟨.refl _ _ _, .id _, ?_, Equiv.ofInjective m hm, fun _ => rfl,
      fun _ => rfl, fun a => ?_, fun {q a} γ => ?_⟩⟩⟩
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ h
    exact congrArg m (Subtype.ext h)
  · exact (congrArg (fun f => E.lagrangian.map f) (singularCohomologyB.map_id ℝ ℝ 1)).trans
      (Submodule.map_id _)
  · change SameRay ℝ (mfderiv (𝓡 2) (𝓡 2) id (a : E.M) (E.direction a).someVector) _
    rw [mfderiv_id]
    exact SameRay.rfl
  · exact ⟨E.frame (t a).some γ 1 (Subsingleton.elim _ _) ≪≫ S.action.unitIso.app _⟩

variable (S φ) in
/-- Every punctured surface of the source becomes an extended coloured surface. -/
theorem exists_extendedColouredSurface_over [Subsingleton G] (D : DGGPR.DecoratedSurface C) :
    ∃ E : ExtendedColouredSurface S φ, Nonempty (Underlying D E) := by
  obtain ⟨B, hB, hB'⟩ :=
    exists_basepoints two_pos (D.finite_marks.image DGGPR.MarkedPoint.pt)
  choose q hq hqp using fun a : (DGGPR.MarkedPoint.pt '' D.marks : Set D.surface.carrier) => a.2
  let M : MarkedSurface X x :=
    { M := D.surface.carrier
      orientation := SphereCobordism.ofOrientation D.surface.orientation
      basepoints := B
      existsUnique_basepoint := hB'
      marks := DGGPR.MarkedPoint.pt '' D.marks
      finite_marks := D.finite_marks.image _
      disjoint_marks := hB
      direction := fun a => rayOfNeZero ℝ (M := TangentSpace (𝓡 2) a.1)
        (show EuclideanSpace ℝ (Fin 2) from (q a).vec) (q a).vec_ne_zero
      sign := fun a => (q a).positive
      mapClass := .mk ⟨.const _ x, fun _ _ => rfl⟩ }
  have ho : M.orientation.toOrientation = D.surface.orientation :=
    SphereCobordism.toOrientation_ofOrientation _
  have hL : ({ carrier := M.M, orientation := M.orientation.toOrientation } :
      BordismB.ClosedOrientedManifold 2).IsLagrangianB D.lagrangian := by
    rw [ho]
    exact D.isLagrangian
  refine ⟨ofObjects M (fun a => (q a).colour) (fun a => component_one _) hL,
    ⟨⟨.refl _ _ _, ?_, ?_, ⟨fun a => ⟨q a, hq a⟩, fun p => ⟨p.1.pt, p.1, p.2, rfl⟩,
      fun a => Subtype.ext (hqp a), fun p => Subtype.ext (D.injOn_pt (hq _) p.2 (hqp _))⟩,
      fun a => hqp a, fun _ => rfl, fun a => ?_, fun {p a} γ => ?_⟩⟩⟩
  · change M.orientation.toOrientation.Preserves _ _
    rw [ho]
    exact .id _
  · exact (congrArg (fun f => D.lagrangian.map f) (singularCohomologyB.map_id ℝ ℝ 1)).trans
      (Submodule.map_id _)
  · change SameRay ℝ (mfderiv (𝓡 2) (𝓡 2) id (a.1 : M.M) (M.direction a).someVector) _
    rw [mfderiv_id]
    exact (ray_eq_iff _ _).1 ((M.direction a).someVector_ray)
  · exact nonempty_colour_iso (fun a => component_one _) hL γ

/-- **Base points say nothing there.**  Over a one-point space two extended coloured surfaces with
the same punctured surface are isomorphic, wherever their base points are. -/
theorem exists_isoOnto [Subsingleton G] [Subsingleton X] {D : DGGPR.DecoratedSurface C}
    {E E' : ExtendedColouredSurface S φ} (h : Underlying D E) (h' : Underlying D E') :
    ∃ F : E.toColouredSurface.IsoOnto E'.toColouredSurface univ,
      E'.lagrangian.map (singularCohomologyB.map ℝ ℝ 1
        ⟨F.toFun, F.isLocalDiffeomorph.contMDiff.continuous⟩) = E.lagrangian := by
  let g : E.M ≃ₘ⟮𝓡 2, 𝓡 2⟯ E'.M := h.toDiffeomorph.trans h'.toDiffeomorph.symm
  have hg (m : E.M) : h'.toDiffeomorph (g m) = h.toDiffeomorph m :=
    h'.toDiffeomorph.apply_symm_apply _
  have hga (a : E.marks) : g a = (h'.mark.symm (h.mark a)).1 := by
    have hi : Function.Injective h'.toDiffeomorph := h'.toDiffeomorph.injective
    refine hi ((hg a).trans ?_)
    rw [← h.pt_mark, ← h'.pt_mark, Equiv.apply_symm_apply]
  have hgm (m : E.M) : g m ∈ E'.marks ↔ m ∈ E.marks := by
    refine ⟨fun hm => ?_, fun hm => ?_⟩
    · have e : g (h.mark.symm (h'.mark ⟨g m, hm⟩)) = g m := by
        rw [hga, Equiv.apply_symm_apply, Equiv.symm_apply_apply]
      exact g.injective e ▸ Subtype.coe_prop _
    · rw [hga ⟨m, hm⟩]
      exact Subtype.coe_prop _
  have hmark (a : E.marks) : h'.mark ⟨g a, (hgm a).2 a.2⟩ = h.mark a :=
    (Equiv.eq_symm_apply _).1 (Subtype.ext (hga a))
  have ho : E.orientation.IsPreserving E'.orientation g :=
    (E.orientation.isPreserving_iff_preservesAt E'.orientation).2
      ((h'.preserves.of_inverse h'.toDiffeomorph.apply_symm_apply
        (h'.toDiffeomorph.mdifferentiable (by simp))
        (h'.toDiffeomorph.symm.mdifferentiable (by simp))).comp h.preserves
          (h'.toDiffeomorph.symm.mdifferentiable (by simp))
          (h.toDiffeomorph.mdifferentiable (by simp)))
  have hd (a : E.marks) : SameRay ℝ (mfderiv (𝓡 2) (𝓡 2) g (a : E.M) (E.direction a).someVector)
      (E'.direction ⟨g a, (hgm a).2 a.2⟩).someVector := by
    have hi : Function.Injective (mfderiv (𝓡 2) (𝓡 2) h'.toDiffeomorph (g a)) := by
      rw [← h'.toDiffeomorph.isLocalDiffeomorph.mfderivToContinuousLinearEquiv_coe (by simp)]
      exact (h'.toDiffeomorph.isLocalDiffeomorph.mfderivToContinuousLinearEquiv
        (by simp) _).injective
    have e := (DFunLike.congr_fun (mfderiv_congr (I := 𝓡 2) (I' := 𝓡 2) (x := (a : E.M))
      (funext hg : h'.toDiffeomorph ∘ g = h.toDiffeomorph)) (E.direction a).someVector).symm.trans
        (mfderiv_comp_apply (a : E.M) (h'.toDiffeomorph.mdifferentiable (by simp) _)
          (g.mdifferentiable (by simp) _) _)
    have h₁ := (congrArg (fun u : EuclideanSpace ℝ (Fin 2) => SameRay ℝ u (h.mark a).1.vec) e).mp
      (h.vec_mark a)
    have h₂ := h'.vec_mark ⟨g a, (hgm a).2 a.2⟩
    rw [hmark] at h₂
    exact hi.sameRay_map_iff.1 (h₁.trans h₂.symm fun h0 => absurd h0 (h.mark a).1.vec_ne_zero)
  obtain ⟨F, hF⟩ := Supplements.GraphHQFT.exists_isoOnto_homotopic (M := E.toColouredSurface)
    (N := E'.toColouredSurface) g ho hgm hd
    (fun a => by rw [← h'.positive_mark, hmark, h.positive_mark]) fun a {p q} γ γ' => by
      have e := h'.colour_mark γ'
      rw [hmark] at e
      exact ⟨(h.colour_mark γ).some ≪≫ e.some.symm⟩
  refine ⟨F, ?_⟩
  rw [← singularCohomologyB.map_eq_of_homotopic ℝ ℝ 1 hF, ← h'.map_lagrangian, ← h.map_lagrangian,
    ← Submodule.map_comp, ← singularCohomologyB.map_comp]
  exact congrArg (fun f => D.lagrangian.map (singularCohomologyB.map ℝ ℝ 1 f))
    (ContinuousMap.ext hg)

/-! ### Cobordisms -/

variable [RightRigidCategory C]

/-- **Closed manifolds.**  A closed manifold with a map to `X`, without graph and with any weight,
is an extended graph from an empty surface to itself. -/
theorem exists_closed (W : XCobordism.{0} X x 2) (h₀ : IsEmpty W.xBase₀.M) (h₁ : IsEmpty W.xBase₁.M)
    (n : ℤ) : ∃ (E : ExtendedColouredSurface S φ) (P : ExtendedColouredXGraph E E), IsEmpty E.M ∧
      P.toColouredXGraph = .ofXCobordism S φ W ∧ P.weight = n := by
  have hE : IsEmpty (closedSurface (.ofXManifold S φ W.xBase₀)).carrier := h₀
  exact ⟨⟨.ofXManifold S φ W.xBase₀, ⊥,
    BordismB.ClosedOrientedManifold.isLagrangian_of_isEmpty _ _⟩,
    ⟨.ofXCobordism S φ W (.refl _) (FieldTheoryResults.SurgeryHQFT.emptyHomeo _ _ h₀ h₁), n⟩, h₀, rfl, rfl⟩

/-- **Lagrangian subspaces put no condition on a cobordism.**  An extended graph from `M` to `N` is
also one to `N` with any other Lagrangian subspace. -/
theorem exists_other_lagrangian {M N : ExtendedColouredSurface S φ} (P : ExtendedColouredXGraph M N)
    {L : Submodule ℝ (singularCohomologyB ℝ N.M ℝ 1)}
    (hL : (closedSurface N.toColouredSurface).IsLagrangianB L) :
    ∃ P' : ExtendedColouredXGraph M ⟨N.toColouredSurface, L, hL⟩,
      P'.toCobordism = P.toCobordism ∧ P'.weight = P.weight :=
  ⟨⟨P.toCobordism, P.weight⟩, rfl, rfl⟩

/-- **Composites exist with those of the cobordisms.**  Every composite of the coloured cobordisms
is one of the extended graphs with some weight, which can be negative. -/
theorem exists_isComposite {L M N : ExtendedColouredSurface S φ} (P : ExtendedColouredXGraph L M)
    (R : ExtendedColouredXGraph M N) {Q : ColouredCobordism L.toColouredSurface N.toColouredSurface}
    (h : Nonempty (P.toCobordism.Composite R.toCobordism Q)) :
    ∃ Q' : ExtendedColouredXGraph L N, Q'.toCobordism = Q ∧ P.IsComposite R Q' := by
  obtain ⟨n, hn, -⟩ := existsUnique_isComposite P R h
  exact ⟨⟨Q, n⟩, rfl, hn⟩

/-- The Lagrangian subspaces carried through a cobordism depend only on the morphism that it
represents. -/
theorem push_eq_and_pull_eq {L M : ExtendedColouredSurface S φ} {P P' : ExtendedColouredXGraph L M}
    (h : P.toCobordism.SameMorphism P'.toCobordism) : push P = push P' ∧ pull P = pull P' :=
  ⟨GraphHQFT.push_eq_of_sameMorphism h _, GraphHQFT.pull_eq_of_sameMorphism h _⟩

/-- **The weight of a composite is one of morphisms.**  It depends only on the weights of the two
extended graphs and on the morphisms that their cobordisms represent. -/
theorem weight_eq_of_sameMorphism {L M N : ExtendedColouredSurface S φ}
    {P P' : ExtendedColouredXGraph L M} {R R' : ExtendedColouredXGraph M N}
    {Q Q' : ExtendedColouredXGraph L N} (hP : P.toCobordism.SameMorphism P'.toCobordism)
    (hR : R.toCobordism.SameMorphism R'.toCobordism) (hn : P.weight = P'.weight)
    (hm : R.weight = R'.weight) (h : P.IsComposite R Q) (h' : P'.IsComposite R' Q') :
    Q.weight = Q'.weight := by
  obtain ⟨β, hβ, -⟩ := id M.isLagrangian
  rw [(isComposite_iff h.1 hβ).1 h, (isComposite_iff h'.1 hβ).1 h', hn, hm,
    (push_eq_and_pull_eq hP).1, (push_eq_and_pull_eq hR).2]

/-- **The carried subspaces are Lagrangian**, forwards and backwards. -/
theorem isLagrangian_push_and_isLagrangian_pull {L M : ExtendedColouredSurface S φ}
    (P : ExtendedColouredXGraph L M) :
    (closedSurface M.toColouredSurface).IsLagrangianB (push P) ∧
      (closedSurface L.toColouredSurface).IsLagrangianB (pull P) := by
  obtain ⟨β, hβ, hL⟩ := L.isLagrangian
  obtain ⟨β', hβ', hM⟩ := M.isLagrangian
  have h := (GraphHQFT.underlyingBordism P.toCobordism).isLagrangianB_pushLagrangian hβ hβ' hL
  have h' := (GraphHQFT.underlyingBordism P.toCobordism).isLagrangianB_pullLagrangian hβ hβ' hM
  rw [GraphHQFT.pushLagrangian_underlyingBordism] at h
  rw [GraphHQFT.pullLagrangian_underlyingBordism] at h'
  exact ⟨⟨β', hβ', h⟩, β, hβ, h'⟩

/-- **Fillings.**  A cobordism from an empty surface carries to its outgoing surface the classes that
extend over it. -/
theorem push_eq_range {L M : ExtendedColouredSurface S φ} (P : ExtendedColouredXGraph L M)
    (h : IsEmpty L.M) : push P = LinearMap.range (restrict P.target) := by
  have := singularCohomologyB.subsingleton_of_isEmpty (X := L.M) ℝ ℝ 1
  rw [push, Subsingleton.elim L.lagrangian ⊤, Submodule.comap_top, Submodule.map_top]

/-- A cobordism to an empty surface carries back the classes that extend over it. -/
theorem pull_eq_range {M N : ExtendedColouredSurface S φ} (P : ExtendedColouredXGraph M N)
    (h : IsEmpty N.M) : pull P = LinearMap.range (restrict P.source) := by
  have := singularCohomologyB.subsingleton_of_isEmpty (X := N.M) ℝ ℝ 1
  rw [pull, Subsingleton.elim N.lagrangian ⊤, Submodule.comap_top, Submodule.map_top]

section SolidTorus

open DefectTQFT.ExtendedHQFTSanity FurtherTheory Manifold.FlatTorus FurtherNotions.SurgeryHQFT

variable (x) in
/-- The empty surface at the other end of a solid torus. -/
def emptyEnd : ExtendedXSurface X x where
  toXManifold := (solidTorus x).xBase₀
  lagrangian := ⊥
  isLagrangian :=
    have : IsEmpty (toClosedSurface (solidTorus x).xBase₀).carrier :=
      inferInstanceAs (IsEmpty SphereCobordism.emptySurface.M)
    BordismB.ClosedOrientedManifold.isLagrangian_of_isEmpty _ _

variable {u : singularCohomologyB ℝ (Manifold.FlatTorus 2) ℝ 1} (hu : u ≠ 0) (n : ℤ)

variable (x S φ) in
/-- The solid torus of weight `n`, from the empty surface to the torus with the line of a class. -/
def filling : ExtendedColouredXGraph (unmarked S φ (emptyEnd x))
    (unmarked S φ (extTorus x u hu)) where
  toCobordism := .ofXCobordism S φ (solidTorus x) (.refl _) (.refl _)
  weight := n

variable (x S φ) in
/-- The reversed solid torus of weight `n`, from the torus to the empty surface.  Its boundary is
identified with the torus by a quarter turn. -/
def turnedFilling : ExtendedColouredXGraph (unmarked S φ (extTorus x u hu))
    (unmarked S φ (emptyEnd x)) where
  toCobordism := .ofXCobordism S φ (solidTorus x).reverse (matrixX x quarterTurn) (.refl _)
  weight := n

theorem push_filling : push (filling x S φ hu n) = Submodule.span ℝ {windingClassTwo ℝ} :=
  (push_eq_range _ (inferInstanceAs (IsEmpty SphereCobordism.emptySurface.M))).trans
    range_map_solidTorusEnd

theorem pull_turnedFilling :
    pull (turnedFilling x S φ hu n) = Submodule.span ℝ {windingClassOne ℝ} := by
  let f : C(Manifold.FlatTorus 2, Manifold.FlatTorus 2) :=
    ⟨(matrixX x quarterTurn).toDiffeomorph, (matrixX x quarterTurn).toDiffeomorph.continuous⟩
  have key : LinearMap.range (singularCohomologyB.map ℝ ℝ 1 (solidTorusEnd.comp f)) =
      Submodule.span ℝ {windingClassOne ℝ} := by
    rw [singularCohomologyB.map_comp, LinearMap.range_comp, range_map_solidTorusEnd]
    exact map_matrixX_span x quarterTurn map_quarterTurn
  exact (pull_eq_range _ (inferInstanceAs (IsEmpty SphereCobordism.emptySurface.M))).trans
    ((congrArg (fun g => LinearMap.range (singularCohomologyB.map ℝ ℝ 1 g))
      (ContinuousMap.ext fun _ => rfl)).trans key)

/-- **Two solid tori.**  Two solid tori, glued by a quarter turn along the torus with the line of
the sum of the winding classes, have a composite, and its weight is corrected by one. -/
theorem isComposite_filling (a b : ℤ) :
    (∃ Q, (filling x S φ windingSum_ne_zero a).IsComposite
        (turnedFilling x S φ windingSum_ne_zero b) Q) ∧
      ∀ Q, (filling x S φ windingSum_ne_zero a).IsComposite
        (turnedFilling x S φ windingSum_ne_zero b) Q → Q.weight = a + b + 1 := by
  constructor
  · obtain ⟨W, ⟨g⟩⟩ := FieldTheoryResults.HQFTUnique.exists_gluing (solidTorus x) (solidTorus x).reverse
      (matrixX x quarterTurn)
    obtain ⟨Q, -, h⟩ := exists_isComposite (filling x S φ windingSum_ne_zero a)
      (turnedFilling x S φ windingSum_ne_zero b)
      (ColouredCobordism.nonempty_composite_ofXCobordism g (.refl _) (.refl _) (.refl _)
        (matrixX x quarterTurn) (.refl _) g.base₀ g.base₁ (fun _ => rfl) (fun _ => rfl)
          fun _ => rfl)
    exact ⟨Q, h⟩
  · intro Q h
    have hμ : (periodForm ℝ).maslovIndexB (Submodule.span ℝ {windingClassTwo ℝ})
        (Submodule.span ℝ {windingClassOne ℝ + windingClassTwo ℝ})
        (Submodule.span ℝ {windingClassOne ℝ}) = -1 := by
      rw [LinearMap.BilinForm.maslovIndex_swap_right _ (periodForm_self ℝ),
        LinearMap.BilinForm.maslovIndex_swap_left _ (periodForm_self ℝ),
        LinearMap.BilinForm.maslovIndex_span_singleton _ (periodForm_self ℝ)
          (periodForm_windingClassOne_windingClassTwo ℝ), neg_neg]
    refine ((isComposite_iff h.1 (β := periodForm ℝ) ((isCupPairing_torusX_iff x).2 rfl)).1
      h).trans ?_
    rw [push_filling, pull_turnedFilling]
    exact (congrArg (fun n : ℤ => a + b - n) hμ).trans (sub_neg_eq_add _ _)

end SolidTorus

/-- **Isomorphic objects.**  The cylinders between two Lagrangian subspaces of a surface, in the two
directions, compose to the cylinder whose weight is the sum, for weight zero to the unit. -/
theorem isComposite_cylinder_back_iff {M : XManifold.{0} X x 2}
    {L L' : Submodule ℝ (singularCohomologyB ℝ M.M ℝ 1)}
    (h : (toClosedSurface M).IsLagrangianB L) (h' : (toClosedSurface M).IsLagrangianB L')
    (a b c : ℤ) : (cylinder S φ M h h' a).IsComposite (cylinder S φ M h' h b)
      (cylinder S φ M h h c) ↔ c = a + b := by
  obtain ⟨β, hβ⟩ : ∃ β : LinearMap.BilinForm ℝ (singularCohomologyB ℝ M.M ℝ 1),
      (toClosedSurface M).IsCupPairing (p := 1) (q := 1) ℝ β := h.imp fun _ h => h.1
  have hμ := LinearMap.BilinForm.maslovIndex_swap_outer β hβ.isAlt L L' L
  rw [isComposite_cylinder_iff h h' h hβ, self_eq_neg.1 hμ, sub_zero]

/-- **Associativity.**  Let `P'` be composed of `P` and `R`, and `R'` of `R` and `T`.  If `Q` is
composed of `P'` and `T`, and its coloured cobordism also of those of `P` and `R'`, then `Q` is
composed of `P` and `R'`: the weights agree. -/
theorem isComposite_assoc {K L M N : ExtendedColouredSurface S φ} {P : ExtendedColouredXGraph K L}
    {R : ExtendedColouredXGraph L M} {T : ExtendedColouredXGraph M N}
    {P' : ExtendedColouredXGraph K M} {R' : ExtendedColouredXGraph L N}
    {Q : ExtendedColouredXGraph K N} (hP : P.IsComposite R P') (hR : R.IsComposite T R')
    (h : Nonempty (P.toCobordism.Composite R'.toCobordism Q.toCobordism))
    (hQ : P'.IsComposite T Q) : P.IsComposite R' Q := by
  obtain ⟨⟨D⟩, β, hβ, hP⟩ := hP
  obtain ⟨⟨D'⟩, β', hβ', hR⟩ := hR
  have hw {a b c p q r s : ℤ} (h : p + q = r + s) : a + b - p + c - q = a + (b + c - r) - s := by
    omega
  refine (isComposite_iff h hβ).2 (((isComposite_iff hQ.1 hβ').1 hQ).trans ?_)
  rw [hP, hR]
  exact hw (GraphHQFT.maslovIndex_exchange D D' hβ hβ' K.isLagrangian L.isLagrangian
    M.isLagrangian N.isLagrangian)

end Supplements.SurgeryBordismSanity

end
