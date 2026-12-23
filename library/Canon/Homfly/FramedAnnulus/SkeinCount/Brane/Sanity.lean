import Canon.Homfly.FramedAnnulus.SkeinCount.Brane
import Canon.Homfly.FramedAnnulus.SkeinCount.FourChain.Sanity
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.FurtherProofs.SkeinCount.BoundaryLink
import Canon.Lemmas.FurtherProofs.SkeinCount.BoundaryLinkExists
import Canon.Lemmas.FurtherProofs.SkeinCount.ChainSign
import Canon.Lemmas.FurtherProofs.SkeinCount.FlatChain
import Canon.Lemmas.FurtherProofs.SkeinCount.FourChainMap
import Canon.Lemmas.FurtherProofs.SkeinCount.ImmersedThreefold
import Canon.Lemmas.FurtherProofs.SkeinCount.KnotBrane
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

/-!
# Tests for brane data

The model is `ℝ³` in `ℂ³`, also taken as the thickened plane.  There are brane data on it, and some
linking numbers are computed.  For all brane data the chain leaves `ℝ³` at each point of its
boundary, complex lines through `ℝ³` meet it there with opposite signs, and links that are nowhere
tangent to the field are framed by it.  An open solid torus of `ℝ³` has no brane data.  In general
the boundary of a transverse curve is a framed link, and its class in the skein depends on the curve
only.  The Lagrangians of knots in the resolved conifold have brane data, too.
-/

noncomputable section

open Set SkeinsOnBranes Polynomial
open scoped Manifold ContDiff

namespace SkeinCount.BraneSanity

variable {p₀ : Manifold.OrientedFrameBundle (Manifold.Orientation.euclidean 3)}
  {𝔰 : Manifold.SpinStructureB _ p₀}

variable (𝔰) in
/-- Brane data on `ℝ³` in `ℂ³`: the field `∂/∂x₃` and the space `y₁ = y₂ = 0`. -/
def flat : Brane Flat.complexStructure Flat.real 𝔰 where
  field _ := Flat.field
  chain := flatChain

/-- **The source's model**: three-space is spin, and with the field `∂/∂x₃` and the space
`y₁ = y₂ = 0` it has brane data in `ℂ³`. -/
theorem exists_brane : ∃ (p₀ : Manifold.OrientedFrameBundle (Manifold.Orientation.euclidean 3))
    (𝔰 : Manifold.SpinStructureB _ p₀)
    (B : Brane (fun _ : Fin 3 → ℂ => Complex.I • ContinuousLinearMap.id ℝ (Fin 3 → ℂ))
      (fun (x : EuclideanSpace ℝ (Fin 3)) k => (x k : ℂ)) 𝔰),
    (∀ x, B.field x = EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) ∧
      range B.chain.toFun = {z | (z 0).im = 0 ∧ (z 1).im = 0} := by
  obtain ⟨p₀⟩ := Manifold.nonempty_orientedFrameBundle_euclidean 3
  obtain ⟨𝔰⟩ := Manifold.nonempty_spinStructure_space p₀
  refine ⟨p₀, 𝔰, flat 𝔰, fun _ => rfl, Set.ext fun z => ⟨?_, fun ⟨h0, h1⟩ => ?_⟩⟩
  · rintro ⟨v | v, rfl⟩ <;> constructor <;>
      simp [flat, flatChain, SkeinsOnBranes.Flat.chainMap, Flat.halfLinear_apply]
  · have key (c : ℝ) (hc : 0 ≤ c) : ∃ v : EuclideanHalfSpace 4, ∀ e : ℝ,
        Flat.halfLinear e v.1 = ![((z 0).re : ℂ), (z 1).re, (z 2).re + c * (e * Complex.I)] :=
      ⟨⟨WithLp.toLp 2 ![c, (z 0).re, (z 1).re, (z 2).re], hc⟩, fun e => by
        simp [Flat.halfLinear_apply]⟩
    rcases le_total 0 (z 2).im with h | h
    · obtain ⟨v, hv⟩ := key _ h
      refine ⟨.inl v, (hv 1).trans (funext fun k => ?_)⟩
      fin_cases k <;> apply Complex.ext <;> simp [h0, h1]
    · obtain ⟨v, hv⟩ := key _ (neg_nonneg.2 h)
      refine ⟨.inr v, (hv (-1)).trans (funext fun k => ?_)⟩
      fin_cases k <;> apply Complex.ext <;> simp [h0, h1]

/-- Brane data on the thickened plane, taken as a part of three-space. -/
theorem nonempty_brane_thickening [ConnectedSpace (thickening univ)]
    {q₀ : Manifold.OrientedFrameBundle (thickeningOrientation univ)}
    (τ : Manifold.SpinStructureB _ q₀) :
    Nonempty (Brane Flat.complexStructure (fun m : thickening univ => Flat.real m) τ) := by
  have hx : ∀ x, x ∈ thickening univ := fun x => by
    show Homfly.shadow x ∈ interior univ
    rw [interior_univ]
    trivial
  have hh : IsHomeomorph (Subtype.val : thickening univ → EuclideanSpace ℝ (Fin 3)) :=
    ⟨continuous_subtype_val, (thickening univ).isOpen.isOpenMap_subtype_val,
      Subtype.val_injective, fun x => ⟨⟨x, hx x⟩, rfl⟩⟩
  exact ⟨{
    field := fun _ => Flat.field
    chain :=
      { isFourChain_chainMap.comp contMDiff_subtype_val hh
          (Manifold.Orientation.restrictOpens_preserves _ _) (contMDiff_upward _) fun m =>
          DFunLike.congr_fun (Manifold.mfderiv_opens_subtype_val _ m) Flat.field with
        carrier := Flat.Chain
        orientation := Flat.chainOrientation
        toFun := SkeinsOnBranes.Flat.chainMap
        edge := Flat.boundaryParam ∘ Sum.map Subtype.val Subtype.val } }⟩

/-- **The Lagrangians of knots**: in the resolved conifold a framed knot has a Lagrangian with brane
data for every tame almost complex structure and every spin structure.  The vector field is the
framing of the knot. -/
theorem exists_brane_knotLagrangian
    {η : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) →
      ((Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) [⋀^Fin 2]→L[ℝ] ℝ}
    (hη : ConifoldTransition.IsAsymptoticToConeForm η)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
    {e : X → (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)} {σ : SymplecticForm 𝓘(ℝ, E) X}
    (he : IsResolvedConifold η e σ) (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ i : thickening Homfly.Annulus.region → X,
      IsKnotLagrangian η (fun t => spherePoint (K.toFun 0 t))
        (fun t => fderiv ℝ spherePoint (K.toFun 0 t) (K.framing 0 t)) (e ∘ i) ∧
      ∀ J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x,
        IsAlmostComplexStructure J → σ.IsTamed J →
          ∀ (q₀ : Manifold.OrientedFrameBundle (thickeningOrientation Homfly.Annulus.region))
            (τ : Manifold.SpinStructureB _ q₀), ∃ B : Brane J i τ,
              ∀ m, B.field m = EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
  obtain ⟨i, hi, h⟩ := exists_isKnotLagrangian hη he K
  exact ⟨i, hi, fun J hJ ht q₀ τ => ⟨.ofChain τ (h J hJ ht).some, fun _ => rfl⟩⟩

/-- The chain of brane data on `ℝ³` leaves it at each point of its boundary. -/
theorem exists_notMem_range (B : Brane Flat.complexStructure Flat.real 𝔰)
    (m : EuclideanSpace ℝ (Fin 3) ⊕ EuclideanSpace ℝ (Fin 3)) :
    ∃ ν, (show Fin 3 → ℂ from mfderiv (𝓡∂ 4) 𝓘(ℝ, Fin 3 → ℂ) B.chain.toFun (B.chain.edge m) ν) ∉
      range Flat.real := by
  obtain ⟨ν, -, h⟩ := B.chain.isFourChain.exists_ray m
  have h0 := B.chain.isFourChain.field_ne_zero
  refine ⟨ν, ?_⟩
  rintro ⟨x, hx⟩
  have key : ∀ v : EuclideanSpace ℝ (Fin 3), Flat.real x = -(Complex.I • Flat.real v) ∨
      Flat.real x = Complex.I • Flat.real v → v = 0 := fun v hv => by
    ext k
    rcases hv with hv | hv <;>
      simpa [Flat.real_apply, eq_comm] using congrArg Complex.im (congrFun hv k)
  have hf : ∀ p, turnedField Flat.complexStructure Flat.real B.field p =
      Complex.I • Flat.real (B.field p) := fun p => congrArg Flat.mulI (mfderiv_real p (B.field p))
  rcases m with p | p
  · exact h0 p (key _ (.inl ((hx.trans h).trans (congrArg Neg.neg (hf p)))))
  · exact h0 p (key _ (.inr ((hx.trans h).trans (hf p))))

/-- **The framing and the linking number have a constant sum** when the boundary `γ` of a curve
becomes tangent to the field, for `s = 0`.  The framing of `γ` by `∂/∂x₃` is the number of crossings,
with signs, in its projection along `∂/∂x₃`. -/
theorem crossings_add_linkingNumber {a s : ℝ} (ha : a ≠ 0) (hs : s ≠ 0) {γ : ℝ → Fin 3 → ℝ}
    (hγ : ∀ t, γ t = ![t ^ 2, t * (t ^ 2 + s), a * t]) :
    (∑ᶠ q ∈ {q : ℝ × ℝ | q.1 < q.2 ∧ γ q.1 0 = γ q.2 0 ∧ γ q.1 1 = γ q.2 1},
        (SignType.sign (Matrix.of ![deriv γ q.1, deriv γ q.2, γ q.1 - γ q.2]).det : ℤ)) +
      (flat 𝔰).chain.linkingNumber Flat.isAlmostComplexStructure
        (polyCurve ![X ^ 2, X * (X ^ 2 + C s), C a * X]) = if 0 < a then 1 else -1 :=
  FourChainSanity.crossings_add_linkingNumber ha hs hγ

/-- When an interior point of a curve passes through `ℝ³`, the linking number changes its sign. -/
theorem linkingNumber_flat {s : ℝ} (hs : s ≠ 0) :
    (flat 𝔰).chain.linkingNumber Flat.isAlmostComplexStructure
        (polyCurve ![X * (X ^ 2 + 1), X ^ 2 + 1, C s * X]) = if s < 0 then 1 else -1 :=
  FourChainSanity.linkingNumber_through hs

/-- A complex line `x + z A` through `ℝ³` meets the chain of all brane data with the sign `1` where
the chain leaves `ℝ³` along `Jv`, and `-1` where it leaves along `-Jv`, if the real part of `A`, the
imaginary part and the field form a positive frame. -/
theorem intersectionSign_complexLine (B : Brane Flat.complexStructure Flat.real 𝔰)
    {x : EuclideanSpace ℝ (Fin 3)} {A : Fin 3 → ℂ}
    (h : 0 < (Matrix.of ![fun k => (A k).re, fun k => (A k).im,
      (show EuclideanSpace ℝ (Fin 3) from B.field x)]).det) :
    Manifold.intersectionSign (.euclidean 2) B.chain.orientation
        (almostComplexOrientation Flat.isAlmostComplexStructure)
        (fun a => Flat.real x + (⟨a 0, a 1⟩ : ℂ) • A) B.chain.toFun 0 (B.chain.edge (.inl x)) = 1 ∧
      Manifold.intersectionSign (.euclidean 2) B.chain.orientation
        (almostComplexOrientation Flat.isAlmostComplexStructure)
        (fun a => Flat.real x + (⟨a 0, a 1⟩ : ℂ) • A) B.chain.toFun 0 (B.chain.edge (.inr x)) =
          -1 := by
  have h1 := B.chain.intersectionSign_complexLine (B.chain.isFourChain.field_ne_zero x) A
  rwa [sign_pos h] at h1

/-- A link in `ℝ³` that is nowhere tangent to the field is framed by it. -/
theorem isSurfaceTangle_field (B : Brane Flat.complexStructure Flat.real 𝔰)
    (D : Homfly.ClosedLink univ)
    (h : ∀ j t (a : ℝ), (show EuclideanSpace ℝ (Fin 3) from B.field ((D.1.2.2.2 j).1 t)) ≠
      a • deriv (D.1.2.2.2 j).1 t) :
    Homfly.IsSurfaceTangle univ ∅ ∅ ⟨D.1.1, D.1.2.1, D.1.2.2.1, fun j =>
      ((D.1.2.2.2 j).1, fun t => B.field ((D.1.2.2.2 j).1 t))⟩ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := D.2
  refine ⟨h1, fun j => ⟨(h2 j).1, ?_, (h2 j).2.2.1, fun t => ?_, fun t => ⟨?_, h j t⟩⟩, h3, h4, h5,
    h6, h7, h8, h9, h10⟩
  · exact (contMDiff_vectorSpace_iff_contDiff.1 B.chain.isFourChain.contMDiff_field).comp (h2 j).1
  · exact congrArg (fun p => (show EuclideanSpace ℝ (Fin 3) from B.field p)) ((h2 j).2.2.1 t)
  · exact ((h2 j).2.2.2.2 t).1

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
  {M : Type} [TopologicalSpace M] [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {i : M → X} {o : Manifold.Orientation (𝓡 3) M}
  {q₀ : Manifold.OrientedFrameBundle o} {τ : Manifold.SpinStructureB o q₀}

/-- A threefold with brane data is closed in `X`. -/
theorem isClosed_range (B : Brane J i τ) : IsClosed (range i) := by
  obtain ⟨-, -, h, -⟩ := B.chain.isFourChain.isBoundary
  have h1 := B.chain.isFourChain.isProperMap.isClosedMap _
    ((𝓡∂ 4).isClosed_boundary (M := B.chain.carrier) (n := 1) one_ne_zero)
  rw [← h, ← range_comp] at h1
  refine (congrArg IsClosed (Set.ext fun p => ⟨?_, ?_⟩)).mp h1
  · rintro ⟨m, rfl⟩
    exact ⟨_, (B.chain.isFourChain.apply_edge m).symm⟩
  · rintro ⟨m, rfl⟩
    exact ⟨.inl m, B.chain.isFourChain.apply_edge _⟩

/-- Brane data belong to a Lagrangian in a symplectic manifold of dimension six with a tame almost
complex structure. -/
theorem exists_isLagrangianEmbedding (B : Brane J i τ) :
    Module.finrank ℝ E = 6 ∧ IsAlmostComplexStructure J ∧
      ∃ σ : SymplecticForm 𝓘(ℝ, E) X, σ.IsTamed J ∧ σ.IsLagrangianEmbedding (𝓡 3) i := by
  obtain ⟨σ, hJ, hi⟩ := B.chain.isFourChain.exists_isLagrangianEmbedding
  refine ⟨hi.2.1.trans ?_, B.chain.isFourChain.isAlmostComplexStructure, σ, hJ, hi⟩
  rw [finrank_euclideanSpace_fin]

/-- There are no brane data on an open solid torus of `ℝ³`, which ends at finite distance. -/
theorem isEmpty_brane_annulus
    {q₀ : Manifold.OrientedFrameBundle (thickeningOrientation Homfly.Annulus.region)}
    (τ : Manifold.SpinStructureB _ q₀) : IsEmpty (Brane Flat.complexStructure
      (fun m : thickening Homfly.Annulus.region => Flat.real m) τ) := by
  refine ⟨fun B => ?_⟩
  have h : Flat.real ⁻¹' range (fun m : thickening Homfly.Annulus.region => Flat.real m) =
      thickening Homfly.Annulus.region :=
    Set.ext fun x => ⟨fun ⟨m, hm⟩ => Flat.real_injective hm ▸ m.2, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
  have h1 : IsClopen (thickening Homfly.Annulus.region : Set (EuclideanSpace ℝ (Fin 3))) :=
    ⟨h ▸ (isClosed_range B).preimage Flat.real.continuous, (thickening _).isOpen⟩
  rcases isClopen_iff.1 h1 with h2 | h2
  · exact isConnected_thickening_region.nonempty.ne_empty h2
  · have h3 : Homfly.shadow 0 = 0 := by apply Complex.ext <;> simp [Homfly.shadow]
    have h4 := (Homfly.Annulus.mem_interior_region.1 (h2.ge (mem_univ 0))).1
    rw [h3, norm_zero] at h4
    exact zero_lt_one.not_gt h4

/-- The opposite field belongs to brane data, too, with the same linking numbers. -/
theorem exists_neg (hJ : IsAlmostComplexStructure J) (B : Brane J i τ) :
    ∃ B' : Brane J i τ, B'.field = -B.field ∧
      ∀ (S : Type) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
        [BorderedRiemannSurface S] (u : S → X),
        B'.chain.linkingNumber hJ u = B.chain.linkingNumber hJ u :=
  ⟨{ field := -B.field
     chain := { B.chain.isFourChain.neg with
       carrier := B.chain.carrier
       orientation := B.chain.orientation
       toFun := B.chain.toFun
       edge := B.chain.edge ∘ Sum.swap } }, rfl, fun _ _ _ _ _ => rfl⟩

/-- The boundary of a transverse curve, framed by the field, has exactly one class in the skein of a
thickened surface. -/
theorem existsUnique_boundaryClass {F : Set ℂ} [ConnectedSpace (thickening F)]
    {q₀ : Manifold.OrientedFrameBundle (thickeningOrientation F)}
    {τ : Manifold.SpinStructureB _ q₀} {i : thickening F → X} (B : Brane J i τ)
    (hi : Manifold.IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, E) ∞ i) {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [BorderedRiemannSurface S] [CompactSpace S] {u : S → X}
    (hu : B.chain.IsTransverse u) (hinj : InjOn u ((𝓡∂ 2).boundary S)) {R : Type*} [CommRing R]
    (x v : Rˣ) (z : R) :
    ∃! y, ∃ D : Homfly.ClosedLink F, IsBoundaryLink i B.field u D ∧
      y = Homfly.ClosedSkein.mk x v z D := by
  obtain ⟨D, hD⟩ := B.exists_isBoundaryLink hi hu hinj
  refine ⟨_, ⟨D, hD, rfl⟩, ?_⟩
  rintro _ ⟨D', hD', rfl⟩
  exact hD'.mk_eq (hi.contMDiff.mdifferentiable (by norm_num)) hi.isEmbedding.injective
    (hi.isImmersion.injective_mfderiv (by norm_num)) (hu.contMDiff.mdifferentiable (by norm_num))
    hD x v z

end SkeinCount.BraneSanity

end
