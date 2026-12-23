/-
Walls on the parts of surfaces and bordisms.
-/
import Canon.DefectTQFT.RTDefect.Proofs.Value.Images
import Canon.Lemmas.FieldTheoryResults.RTDefect.ClassSplit.ExtendedParts
import Canon.Lemmas.FieldTheoryResults.RTDefect.ClassSplit.PartUnion

/-!
# Walls on parts

A pattern of walls is pulled back to the part where a locally constant function has one value.
Tameness, product form near the ends, carrying maps and homeomorphisms relative to the ends pass
to the parts.

## Main definitions and results

* `FieldTheoryResults.RTDefect.patternComap`, `FieldTheoryResults.RTDefect.patternPart`.
* `FieldTheoryResults.RTDefect.isWallBordism_bordismPart`: parts of wall bordisms.
* `FieldTheoryResults.RTDefect.isCarried_patternPart`: parts of carrying maps.
* `FieldTheoryResults.RTDefect.isOrientedRelEnds_part`: parts of homeomorphisms relative to the ends.
-/

open Set Function Filter Topology TopologicalSpace CategoryTheory MonoidalCategory BordismB
open DefectTQFT DefectTQFT.RTDefect
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace FieldTheoryResults.RTDefect

variable {K : Type*}

section Maps

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A homeomorphism that respects two locally constant functions, between their fibres. -/
def fiberHomeomorph (e : X ≃ₜ Y) {c : LocallyConstant X K} {c' : LocallyConstant Y K}
    (h : ∀ x, c' (e x) = c x) (r : K) : fiberOpens c r ≃ₜ fiberOpens c' r :=
  e.subtype fun x => (iff_of_eq (congrArg (· = r) (h x))).symm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H X] [ChartedSpace H Y] {U : Opens X} {V : Opens Y}

/-- The restriction of a map to open subsets is differentiable where the map is. -/
theorem mdifferentiableAt_restrict_of_eq {f : X → Y} {g : U → V} (hg : ∀ x, (g x : Y) = f x)
    {x : U} (h : MDifferentiableAt I I f (x : X)) : MDifferentiableAt I I g x := by
  have h' : MDifferentiableAt I I (Subtype.val ∘ g) x :=
    (show (Subtype.val : V → Y) ∘ g = f ∘ Subtype.val from funext hg) ▸
      h.comp x ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
  rw [← mdifferentiableWithinAt_univ, mdifferentiableWithinAt_iff_target] at h' ⊢
  exact ⟨Topology.IsInducing.subtypeVal.continuousWithinAt_iff.2 h'.1, h'.2⟩

end Maps

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

section Comap

variable {X X' Y Y' : Type*} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace Y]
  [TopologicalSpace Y']

/-- A pattern seen through a map. -/
def patternComap (f : X → Y) (W : WallPattern θ Y) : WallPattern θ X where
  support := f ⁻¹' W.support
  front := f ⁻¹' W.front
  colour x := W.colour ⟨f x.1, x.2⟩

/-- The pattern on the part where a locally constant function has one value. -/
abbrev patternPart (W : WallPattern θ Y) (c : LocallyConstant Y K) (r : K) :
    WallPattern θ (fiberOpens c r) :=
  patternComap Subtype.val W

omit [Preadditive C] [MonoidalPreadditive C] in
/-- A pattern seen through a map is carried by the map. -/
theorem isCarried_patternComap (f : X → Y) (W : WallPattern θ Y) :
    (patternComap f W).IsCarried f W :=
  ⟨fun _ => Iff.rfl, fun _ _ => Eventually.of_forall fun _ => Iff.rfl, fun _ => rfl⟩

omit [Preadditive C] [MonoidalPreadditive C] in
/-- A carrying map gives one between patterns seen through maps that commute with it. -/
theorem isCarried_patternComap_of_comm {W : WallPattern θ X} {W' : WallPattern θ Y} {h : X → Y}
    (hW : W.IsCarried h W') {f : X' → X} {f' : Y' → Y} {g : X' → Y'} (hf : Continuous f)
    (hg : ∀ x, f' (g x) = h (f x)) :
    (patternComap f W).IsCarried g (patternComap f' W') := by
  refine ⟨fun x => ?_, fun x hx => ?_, fun x => ?_⟩
  · show f' (g x) ∈ W'.support ↔ f x ∈ W.support
    rw [hg]
    exact hW.mem_support_iff _
  · refine ((hf.tendsto x).eventually (hW.mem_front_iff _ hx)).mono fun y hy => ?_
    show f' (g y) ∈ W'.front ↔ f y ∈ W.front
    rwa [hg]
  · exact (congrArg W'.colour (Subtype.ext (hg x.1))).trans (hW.colour_eq ⟨f x.1, x.2⟩)

omit [Preadditive C] [MonoidalPreadditive C] in
/-- A pattern seen through an open embedding is tame over the tame region. -/
theorem isTameOn_patternComap {n : ℕ} [NeZero n] {W : WallPattern θ Y} {U : Set Y}
    (hW : W.IsTameOn n U) {f : X → Y} (hf : IsOpenEmbedding f) :
    (patternComap f W).IsTameOn n (f ⁻¹' U) where
  isClosed := hW.isClosed.preimage hf.continuous
  exists_chart x hx := by
    have : Nonempty X := ⟨x⟩
    obtain ⟨φ, hxφ, hφ⟩ := hW.exists_chart (f x) hx
    exact ⟨(hf.toOpenPartialHomeomorph f).trans φ, ⟨trivial, hxφ⟩, fun y hy => hφ (f y) hy.2⟩
  eventually_colour_eq x :=
    (((hf.continuous.comp continuous_subtype_val).subtype_mk fun y => y.2).tendsto x).eventually
      (hW.eventually_colour_eq ⟨f x.1, x.2⟩)

end Comap

variable {S S' : BordismB.ExtendedSurface}

section Parts

variable {M N : ClosedOrientedManifold 2} (V : BordismB M N) {W : WallPattern θ V.carrier}
  {Wᵢ : WallPattern θ M.carrier} {Wₒ : WallPattern θ N.carrier}
  {c : LocallyConstant V.carrier K} {cM : LocallyConstant M.carrier K}
  {cN : LocallyConstant N.carrier K} (hM : ∀ x, c (V.inEnd x) = cM x)
  (hN : ∀ y, c (V.outEnd y) = cN y)

omit [Preadditive C] [MonoidalPreadditive C] in
/-- Walls that are products near the incoming end stay so on the parts. -/
theorem isProductNearEnd_inCollar_part (h : WallPattern.IsProductNearEnd V.inCollar W Wᵢ) (r : K) :
    WallPattern.IsProductNearEnd (bordismPart V c hM hN r).inCollar (patternPart W c r)
      (patternPart Wᵢ cM r) := by
  obtain ⟨ε, hε, hp⟩ := h.exists_depth
  exact ⟨ε, hε, fun t ht y => hp t ht y.1⟩

omit [Preadditive C] [MonoidalPreadditive C] in
/-- Walls that are products near the outgoing end stay so on the parts. -/
theorem isProductNearEnd_outCollar_part (h : WallPattern.IsProductNearEnd V.outCollar W Wₒ)
    (r : K) :
    WallPattern.IsProductNearEnd (bordismPart V c hM hN r).outCollar (patternPart W c r)
      (patternPart Wₒ cN r) := by
  obtain ⟨ε, hε, hp⟩ := h.exists_depth
  exact ⟨ε, hε, fun t ht y => hp t ht y.1⟩

omit [Preadditive C] [MonoidalPreadditive C] in
/-- **The part of a wall bordism is a wall bordism.** -/
theorem isWallBordism_bordismPart {T T' : BordismB.ExtendedSurface}
    {U : BordismB T.surface T'.surface} {cU : LocallyConstant U.carrier K}
    {cT : LocallyConstant T.surface.carrier K} {cT' : LocallyConstant T'.surface.carrier K}
    (hT : ∀ x, cU (U.inEnd x) = cT x) (hT' : ∀ y, cU (U.outEnd y) = cT' y)
    {W : WallPattern θ U.carrier} {Wᵢ : WallPattern θ T.surface.carrier}
    {Wₒ : WallPattern θ T'.surface.carrier} (h : IsWallBordism U W Wᵢ Wₒ)
    (a : PartLagrangians T.surface cT) (b : PartLagrangians T'.surface cT') (r : K) :
    IsWallBordism (S := extendedPart a r) (S' := extendedPart b r) (bordismPart U cU hT hT' r)
      (patternPart W cU r) (patternPart Wᵢ cT r) (patternPart Wₒ cT' r) where
  isTameOn := by
    rw [ModelWithCorners.interior_open]
    exact isTameOn_patternComap h.isTameOn
      (cU.isLocallyConstant.isOpen_fiber r).isOpenEmbedding_subtypeVal
  inEnd := isProductNearEnd_inCollar_part U hT hT' h.inEnd r
  outEnd := isProductNearEnd_outCollar_part U hT hT' h.outEnd r

end Parts

/-- The part of a surface with circles at a chosen subspace. -/
def circleSurfacePart (X : CircleSurface θ) {c : LocallyConstant X.surface.surface.carrier K}
    (a : PartLagrangians X.surface.surface c) (r : K) : CircleSurface θ where
  surface := extendedPart a r
  pattern := patternPart X.pattern c r
  isTameOn := isTameOn_patternComap X.isTameOn
    (c.isLocallyConstant.isOpen_fiber r).isOpenEmbedding_subtypeVal

omit [Preadditive C] [MonoidalPreadditive C] in
/-- A map that carries walls carries their parts. -/
theorem isCarried_patternPart {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {c : LocallyConstant X K} {c' : LocallyConstant Y K} {W : WallPattern θ X}
    {W' : WallPattern θ Y} {h : X → Y} (hW : W.IsCarried h W') (r : K)
    {g : fiberOpens c r → fiberOpens c' r} (hg : ∀ x, (g x : Y) = h x) :
    (patternPart W c r).IsCarried g (patternPart W' c' r) :=
  isCarried_patternComap_of_comm hW continuous_subtype_val hg

/-- **A homeomorphism relative to the ends restricts to the parts.** -/
theorem isOrientedRelEnds_part {P Q : ClosedOrientedManifold 2} {V V' : BordismB P Q}
    {e : V.carrier ≃ₜ V'.carrier} (he : IsOrientedRelEnds e) {c : LocallyConstant V.carrier K}
    {c' : LocallyConstant V'.carrier K} (hce : ∀ x, c' (e x) = c x)
    {cP : LocallyConstant P.carrier K} {cQ : LocallyConstant Q.carrier K}
    (hP : ∀ x, c (V.inEnd x) = cP x) (hQ : ∀ y, c (V.outEnd y) = cQ y)
    (hP' : ∀ x, c' (V'.inEnd x) = cP x) (hQ' : ∀ y, c' (V'.outEnd y) = cQ y) (r : K) :
    IsOrientedRelEnds (V := bordismPart V c hP hQ r) (V' := bordismPart V' c' hP' hQ' r)
      (fiberHomeomorph e hce r) where
  apply_inEnd x := Subtype.ext (he.apply_inEnd x.1)
  apply_outEnd x := Subtype.ext (he.apply_outEnd x.1)
  preservesAt x := by
    obtain ⟨y, hy, hi, hd, ho⟩ := he.preservesAt x.1
    have hyr : c y = r := (c.isLocallyConstant.apply_eq_of_isPreconnected
      isPreconnected_connectedComponent hy mem_connectedComponent).trans x.2
    refine ⟨⟨y, hyr⟩, ClosedOrientedManifold.mem_connectedComponent_subtype
      (c.isLocallyConstant.isClopen_fiber r) x.2 hyr hy, ?_,
      mdifferentiableAt_restrict_of_eq (f := e) (fun _ => rfl) hd, ?_⟩
    · show (⟨y, hyr⟩ : fiberOpens c r) ∈ (𝓡∂ (2 + 1)).interior (fiberOpens c r)
      rw [ModelWithCorners.interior_open]
      exact hi
    · refine Manifold.Orientation.PreservesAt.of_comp_left
        (g := (Subtype.val : fiberOpens c' r → V'.carrier))
        (V'.orientation.restrictOpens_preserves _ _) ?_
        ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
        (mdifferentiableAt_restrict_of_eq (f := e) (fun _ => rfl) hd)
      rw [show (Subtype.val : fiberOpens c' r → V'.carrier) ∘ fiberHomeomorph e hce r =
        e ∘ (Subtype.val : fiberOpens c r → V.carrier) from rfl]
      exact Manifold.Orientation.PreservesAt.comp ho (V.orientation.restrictOpens_preserves _ _) hd
        ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)

omit [Preadditive C] [MonoidalPreadditive C] in
/-- The part of a product of circles with the interval is the product of the part. -/
theorem isCarried_productPattern_part {M : ClosedOrientedManifold 2}
    {cM : LocallyConstant M.carrier K} {c : LocallyConstant (cylinder M).carrier K}
    (hin : ∀ x, c ((cylinder M).inEnd x) = cM x) (hout : ∀ x, c ((cylinder M).outEnd x) = cM x)
    (W : WallPattern θ M.carrier) (r : K) :
    (patternPart (productPattern W) c r).IsCarried (cylinderPartDiffeomorph hin hout r)
      (productPattern (M := manifoldPart M cM r) (patternPart W cM r)) :=
  ⟨fun _ => Iff.rfl, fun _ _ => Eventually.of_forall fun _ => Iff.rfl, fun _ => rfl⟩

omit [Preadditive C] [MonoidalPreadditive C] in
/-- The union of the parts of two patterns is carried to the part of their union. -/
theorem isCarried_sumPattern_part {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [ChartedSpace H X] [ChartedSpace H Y]
    {cX : LocallyConstant X K} {cY : LocallyConstant Y K} {c : LocallyConstant (X ⊕ Y) K}
    (hl : ∀ x, c (Sum.inl x) = cX x) (hr : ∀ y, c (Sum.inr y) = cY y) (W : WallPattern θ X)
    (W' : WallPattern θ Y) (r : K) :
    (sumPattern (patternPart W cX r) (patternPart W' cY r)).IsCarried
      (fiberSumDiffeomorph (I := I) hl hr r) (patternPart (sumPattern W W') c r) := by
  refine ⟨?_, fun _ _ => Eventually.of_forall ?_, ?_⟩
  · rintro (x | y) <;> simp [sumPattern, patternComap]
  · rintro (x | y) <;> simp [sumPattern, patternComap]
  · rintro ⟨x | y, h⟩ <;> rfl

end FieldTheoryResults.RTDefect

end
