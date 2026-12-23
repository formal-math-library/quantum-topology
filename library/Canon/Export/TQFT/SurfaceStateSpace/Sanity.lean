/-
Tests for `Canon.Export.TQFT.SurfaceStateSpace`.
-/
import Canon.Export.TQFT.SurfaceStateSpace
import Canon.Lemmas.Export.TQFT.CliffordExists
import Canon.Lemmas.Export.TQFT.TorusLevels
import Canon.Lemmas.Manifold.Orientation.OpensSummand
import Canon.Lemmas.Manifold.Orientation.OpensTop
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.WRT.EmptyVector
import Canon.Lemmas.WRT.SkeinOperatorFamily
import Canon.Lemmas.WRT.SplittingTopPiece
import Canon.Lemmas.WRT.SplittingTransport
import Canon.WRT.BHMVSpace.Sanity
import Mathlib.LinearAlgebra.PiTensorProduct.Basis

/-!
# Tests for the state spaces of surfaces with several components

* One piece gives back the space of that piece, no piece the ring.
* Splittings that diffeomorphisms of the 3-sphere carry to each other give isomorphic spaces.
* At a primitive `2p`-th root of unity, `p ≥ 3`, the space of `n` tori has dimension
  `⌊(p - 1) / 2⌋ ^ n`, and two tori are an example; at a parameter that is no root of unity the
  space of the torus has infinite dimension.
* Every link of a partitioned surface has exactly one cylinder operator, that of the empty link is
  the identity, and the operators of the links extend to a homomorphism of algebras.
* A piece oriented against the surface has no operator.
* The torus, as one piece, is an example: the identity is the operator of the empty link and zero
  is not, and the meridian of the first solid torus has an operator other than the identity.
-/

noncomputable section

namespace Export

namespace SurfaceStateSpaceSanity

open scoped Manifold ContDiff TensorProduct
open Skein

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {G₀ : Type*} [TopologicalSpace G₀] {J : ModelWithCorners ℝ E₀ G₀} [J.Boundaryless]
  {F : Type*} [TopologicalSpace F] [ChartedSpace G₀ F] [IsManifold J ∞ F] [T2Space F]
  {oF : Manifold.Orientation J F} {ι : Type*}
  {U : ι → TopologicalSpace.Opens F} {oU : ∀ i, Manifold.Orientation J (U i)} {g : ι → ℕ}
  {R : Type*} [CommRing R] {A : Rˣ}

omit [J.Boundaryless] [T2Space F] in
/-- One piece gives back its space. -/
theorem nonempty_linearEquiv_single [Subsingleton ι] (s : ∀ i, WRT.HeegaardSplitting (oU i) (g i))
    (i₀ : ι) :
    Nonempty (surfaceStateSpace s R A ≃ₗ[R] WRT.BHMVSpace (s i₀) R A) :=
  ⟨PiTensorProduct.subsingletonEquiv i₀⟩

omit [J.Boundaryless] [T2Space F] in
/-- No piece gives the ring. -/
theorem nonempty_linearEquiv_isEmpty [IsEmpty ι] (s : ∀ i, WRT.HeegaardSplitting (oU i) (g i)) :
    Nonempty (surfaceStateSpace s R A ≃ₗ[R] R) :=
  ⟨PiTensorProduct.isEmptyEquiv ι⟩

omit [J.Boundaryless] [T2Space F] in
/-- With no piece there are as many vectors as scalars, not a single one as in a product. -/
theorem nonempty_equiv_isEmpty [IsEmpty ι] (s : ∀ i, WRT.HeegaardSplitting (oU i) (g i)) :
    Nonempty (surfaceStateSpace s R A ≃ R) :=
  ⟨(PiTensorProduct.isEmptyEquiv ι).toEquiv⟩

omit [J.Boundaryless] in
/-- A link has at most one cylinder operator. -/
theorem isCylinderOperator_unique {s : ∀ i, WRT.HeegaardSplitting (oU i) (g i)}
    {L : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ)} {T T' : Module.End R (surfaceStateSpace s R A)}
    (h : IsCylinderOperator oF s L T) (h' : IsCylinderOperator oF s L T') : T = T' := by
  obtain ⟨-, -, Li, hLi, rfl⟩ := h
  obtain ⟨-, -, Li', hLi', rfl⟩ := h'
  refine congrArg PiTensorProduct.map (funext fun i => ?_)
  rw [FramedLink.ext ((hLi i).trans (hLi' i).symm)]

/-- The operators of the links of a partitioned surface exist, are those of a homomorphism of
algebras, and that of the empty link is the identity. -/
theorem exists_algHom_isCylinderOperator (hU : ∀ x : F, ∃! i, x ∈ U i)
    (hoU : ∀ i, (oU i).Preserves oF Subtype.val) (s : ∀ i, WRT.HeegaardSplitting (oU i) (g i)) :
    (∃ ρ : SkeinModule (thickenedOrientation oF) R A →ₐ[R]
        Module.End R (surfaceStateSpace s R A),
      ∀ L, IsCylinderOperator oF s L (ρ (SkeinModule.mk (thickenedOrientation oF) R A L))) ∧
    IsCylinderOperator oF s (∅ : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ))
      (1 : Module.End R (surfaceStateSpace s R A)) := by
  obtain ⟨ρ, hρ⟩ := WRT.HeegaardSplitting.exists_algHom_skeinOperator_family hU hoU s R A
  have h : ∀ L, IsCylinderOperator oF s L (ρ (SkeinModule.mk (thickenedOrientation oF) R A L)) :=
    fun L => ⟨hU, hoU, L.clopenPart hU, fun i => rfl, hρ L⟩
  refine ⟨⟨ρ, h⟩, ?_⟩
  have h1 := h ∅
  rwa [← SkeinAlgebra.one_def, map_one] at h1

omit [J.Boundaryless] in
/-- Without a partition there is no operator. -/
theorem not_isCylinderOperator_of_not_mem {s : ∀ i, WRT.HeegaardSplitting (oU i) (g i)} {x : F}
    (hx : ∀ i, x ∉ U i) (L : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ))
    (T : Module.End R (surfaceStateSpace s R A)) : ¬ IsCylinderOperator oF s L T := fun h => by
  obtain ⟨i, hi, -⟩ := h.1 x
  exact hx i hi

omit [J.Boundaryless] in
/-- When a piece carries the orientation opposite to that of the surface there is no operator. -/
theorem not_isCylinderOperator_of_reversed {s : ∀ i, WRT.HeegaardSplitting (oU i) (g i)} {i : ι}
    {x : U i} (hi : (oU i).PreservesAt (-oF) Subtype.val x)
    (L : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ))
    (T : Module.End R (surfaceStateSpace s R A)) : ¬ IsCylinderOperator oF s L T := fun h => by
  obtain ⟨B, hB, eB⟩ := h.2.1 i x
  obtain ⟨C, hC, eC⟩ := hi
  obtain rfl : B = C := LinearEquiv.ext fun v => (hB v).trans (hC v).symm
  exact Module.Ray.ne_neg_self _ (eB.symm.trans eC)

/-! ### Other splittings -/

section Splittings

variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  {G₁ : Type*} [TopologicalSpace G₁] {J' : ModelWithCorners ℝ E₁ G₁}
  {F' : Type*} [TopologicalSpace F'] [ChartedSpace G₁ F'] [IsManifold J' ∞ F']
  {U' : ι → TopologicalSpace.Opens F'} {oU' : ∀ i, Manifold.Orientation J' (U' i)} {g' : ι → ℕ}

omit [J.Boundaryless] [T2Space F] in
/-- **Other splittings give an isomorphic space.**  Let diffeomorphisms of the sphere carry the
splittings `s i` to the splittings `s' i`, as Waldhausen's theorem provides for any two of the same
genus.  Then the state spaces are isomorphic, and the vectors of links correspond. -/
theorem exists_linearEquiv_of_diffeomorph {s : ∀ i, WRT.HeegaardSplitting (oU i) (g i)}
    {s' : ∀ i, WRT.HeegaardSplitting (oU' i) (g' i)}
    {Φ : ι → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hΦ : ∀ i, (s i).orientation.Preserves (s' i).orientation (Φ i))
    (hl : ∀ i x, Φ i x ∈ (s' i).lower ↔ x ∈ (s i).lower) :
    ∃ e : surfaceStateSpace s R A ≃ₗ[R] surfaceStateSpace s' R A,
      ∀ (L : ∀ i, FramedLink (𝓡 3) (s i).lower) (L' : ∀ i, FramedLink (𝓡 3) (s' i).lower),
        (∀ i, Subtype.val '' (L' i : Set (s' i).lower) =
          Φ i '' (Subtype.val '' (L i : Set (s i).lower))) →
        e (⨂ₜ[R] i, WRT.BHMVSpace.ofLink (s i) R A (L i)) =
          ⨂ₜ[R] i, WRT.BHMVSpace.ofLink (s' i) R A (L' i) := by
  choose e he using fun i => WRT.HeegaardSplitting.exists_linearEquiv_of_diffeomorph (hΦ i)
    (hl i) R A
  exact ⟨PiTensorProduct.congr e, fun L L' hL => by
    rw [PiTensorProduct.congr_tprod]
    exact congrArg _ (funext fun i => he i _ _ (hL i))⟩

omit [J.Boundaryless] [T2Space F] in
/-- **The dimension for tori.**  At a primitive `2p`-th root of unity, `p ≥ 3`, a surface of `n`
tori with splittings that diffeomorphisms carry to the one along the Clifford torus has a space of
dimension `⌊(p - 1) / 2⌋ ^ n`, the value of Verlinde's formula. -/
theorem finrank_tori [Finite ι] {s : ∀ i, WRT.HeegaardSplitting (oU i) (g i)}
    {s₀ : WRT.HeegaardSplitting Surface.torusOrientation 1} (h₀ : IsCliffordSplitting s₀)
    {Φ : ι → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hΦ : ∀ i, (s i).orientation.Preserves s₀.orientation (Φ i))
    (hl : ∀ i x, Φ i x ∈ s₀.lower ↔ x ∈ (s i).lower) {K : Type*} [Field K] {A : Kˣ} {p : ℕ}
    (hp : 3 ≤ p) (hA : IsPrimitiveRoot (A : K) (2 * p)) :
    Module.finrank K (surfaceStateSpace s K A) = ((p - 1) / 2) ^ Nat.card ι := by
  obtain ⟨h1, h2⟩ := CliffordTorus.eq_of_isCliffordSplitting h₀
  have hf : Module.finrank K (WRT.BHMVSpace s₀ K A) = (p - 1) / 2 :=
    TorusLevels.finrank_eq s₀ h1 h2 hp (hA.pow (by omega) rfl)
  have : Module.Finite K (WRT.BHMVSpace s₀ K A) :=
    Module.finite_of_finrank_pos (by rw [hf]; omega)
  have b := Module.finBasisOfFinrankEq K _ hf
  choose e he using fun i =>
    WRT.HeegaardSplitting.exists_linearEquiv_of_diffeomorph (hΦ i) (hl i) K A
  rw [Module.finrank_eq_nat_card_basis (Basis.piTensorProduct fun i => b.map (e i).symm),
    Nat.card_fun, Nat.card_fin]

omit [J.Boundaryless] [T2Space F] in
/-- **The number of vectors.**  Over a field with `q` elements the space of `n` tori has
`q ^ ⌊(p - 1) / 2⌋ ^ n` vectors. -/
theorem card_tori [Finite ι] {s : ∀ i, WRT.HeegaardSplitting (oU i) (g i)}
    {s₀ : WRT.HeegaardSplitting Surface.torusOrientation 1} (h₀ : IsCliffordSplitting s₀)
    {Φ : ι → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hΦ : ∀ i, (s i).orientation.Preserves s₀.orientation (Φ i))
    (hl : ∀ i x, Φ i x ∈ s₀.lower ↔ x ∈ (s i).lower) {K : Type*} [Field K] {A : Kˣ} {p : ℕ}
    (hp : 3 ≤ p) (hA : IsPrimitiveRoot (A : K) (2 * p)) :
    Nat.card (surfaceStateSpace s K A) = Nat.card K ^ ((p - 1) / 2) ^ Nat.card ι := by
  have h := finrank_tori h₀ hΦ hl hp hA
  have : Module.Finite K (surfaceStateSpace s K A) :=
    Module.finite_of_finrank_pos (by rw [h]; exact pow_pos (by omega) _)
  rw [Module.natCard_eq_pow_finrank (K := K), h]

omit [J.Boundaryless] [T2Space F] in
/-- A parameter `A` that is no root of unity belongs to no `p`: there the space of the torus has
infinite dimension. -/
theorem not_finite_torus [Subsingleton ι] (i₀ : ι) {s : ∀ i, WRT.HeegaardSplitting (oU i) (g i)}
    {s₀ : WRT.HeegaardSplitting Surface.torusOrientation 1} (h₀ : IsCliffordSplitting s₀)
    {Φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hΦ : (s i₀).orientation.Preserves s₀.orientation Φ)
    (hl : ∀ x, Φ x ∈ s₀.lower ↔ x ∈ (s i₀).lower) {K : Type*} [Field K] {A : Kˣ}
    (hA : ∀ m, 0 < m → (A : K) ^ m ≠ 1) : ¬ Module.Finite K (surfaceStateSpace s K A) := by
  intro _
  obtain ⟨h1, h2⟩ := CliffordTorus.eq_of_isCliffordSplitting h₀
  obtain ⟨e, -⟩ := WRT.HeegaardSplitting.exists_linearEquiv_of_diffeomorph hΦ hl K A
  obtain ⟨f⟩ := nonempty_linearEquiv_single (R := K) (A := A) s i₀
  exact TorusLevels.not_finite s₀ h1 h2 hA (Module.Finite.equiv (f.trans e))

end Splittings

/-- **Example: two tori.**  The disjoint union of two tori, with a splitting along each, has for
every `p ≥ 3` a space of dimension `⌊(p - 1) / 2⌋ ^ 2` at a primitive `2p`-th root of unity. -/
theorem exists_two_tori :
    ∃ (U : Bool → TopologicalSpace.Opens ((Circle × Circle) ⊕ (Circle × Circle)))
      (oU : ∀ i, Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (U i))
      (s : ∀ i, WRT.HeegaardSplitting (oU i) 1),
      (∀ x, ∃! i, x ∈ U i) ∧
      (∀ i, (oU i).Preserves (Surface.torusOrientation.sum Surface.torusOrientation) Subtype.val) ∧
      ∀ (K : Type) [Field K] (A : Kˣ) (p : ℕ), 3 ≤ p → IsPrimitiveRoot (A : K) (2 * p) →
        Module.finrank K (surfaceStateSpace s K A) = ((p - 1) / 2) ^ 2 := by
  obtain ⟨s₀, h₀, -⟩ := CliffordTorus.exists_isCliffordSplitting
  let U : Bool → TopologicalSpace.Opens ((Circle × Circle) ⊕ (Circle × Circle)) := fun b =>
    cond b (Manifold.opensRangeInl _ _) (Manifold.opensRangeInr _ _)
  let o := Surface.torusOrientation.sum Surface.torusOrientation
  have key : ∀ b, ∃ t : WRT.HeegaardSplitting (o.restrictOpens (U b)) 1,
      t.lower = s₀.lower ∧ t.orientation = s₀.orientation := fun b => by
    cases b
    · obtain ⟨t, h1, h2, -⟩ := s₀.exists_splitting_of_diffeomorph
        (Manifold.diffeomorphOpensRangeInr ((𝓡 1).prod (𝓡 1)) (Circle × Circle)
          (Circle × Circle)).symm
        (Manifold.Orientation.Preserves.diffeomorph_symm
          (Surface.torusOrientation.preserves_diffeomorphOpensRangeInr Surface.torusOrientation))
      exact ⟨t, h1, h2⟩
    · obtain ⟨t, h1, h2, -⟩ := s₀.exists_splitting_of_diffeomorph
        (Manifold.diffeomorphOpensRangeInl ((𝓡 1).prod (𝓡 1)) (Circle × Circle)
          (Circle × Circle)).symm
        (Manifold.Orientation.Preserves.diffeomorph_symm
          (Surface.torusOrientation.preserves_diffeomorphOpensRangeInl Surface.torusOrientation))
      exact ⟨t, h1, h2⟩
  choose s hl ho using key
  refine ⟨U, fun b => o.restrictOpens (U b), s, fun x => ?_, fun b => o.restrictOpens_preserves _,
    fun K _ A p hp hA => ?_⟩
  · rcases x with x | x
    · refine ⟨true, ⟨x, rfl⟩, fun b hb => ?_⟩
      cases b
      · obtain ⟨y, hy⟩ := hb
        exact absurd hy Sum.inr_ne_inl
      · rfl
    · refine ⟨false, ⟨x, rfl⟩, fun b hb => ?_⟩
      cases b
      · rfl
      · obtain ⟨y, hy⟩ := hb
        exact absurd hy Sum.inl_ne_inr
  · rw [finrank_tori h₀ (Φ := fun _ => Diffeomorph.refl _ _ _) (fun i => ?_) (fun i x => ?_) hp hA,
      Nat.card_eq_fintype_card, Fintype.card_bool]
    · rw [ho]
      exact Manifold.Orientation.preserves_diffeomorph_refl _
    · rw [hl]
      rfl

/-! ### The torus as one piece -/

/-- The torus as one piece: with a splitting along it, the identity is the operator of the empty
link and zero is not. -/
theorem exists_torus :
    ∃ (U : Fin 1 → TopologicalSpace.Opens (Circle × Circle))
      (oU : ∀ i, Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (U i))
      (s : ∀ i, WRT.HeegaardSplitting (oU i) 1),
      IsCylinderOperator Surface.torusOrientation s ∅
          (1 : Module.End ℚ (surfaceStateSpace s ℚ (1 : ℚˣ))) ∧
        ¬ IsCylinderOperator Surface.torusOrientation s ∅
          (0 : Module.End ℚ (surfaceStateSpace s ℚ (1 : ℚˣ))) := by
  let o := Surface.torusOrientation.restrictOpens (⊤ : TopologicalSpace.Opens (Circle × Circle))
  obtain ⟨s₁⟩ := WRT.Clifford.nonempty_heegaardSplitting_top
  have hU : ∀ x : Circle × Circle,
      ∃! i : Fin 1, x ∈ (fun _ => (⊤ : TopologicalSpace.Opens (Circle × Circle))) i :=
    fun x => ⟨0, trivial, fun j _ => Subsingleton.elim j 0⟩
  have h1 := (exists_algHom_isCylinderOperator (R := ℚ) (A := (1 : ℚˣ)) hU
    (fun _ : Fin 1 => Surface.torusOrientation.restrictOpens_preserves ⊤) fun _ => s₁).2
  refine ⟨fun _ => ⊤, fun _ => o, fun _ => s₁, h1, fun h0 => ?_⟩
  have h01 := isCylinderOperator_unique h1 h0
  obtain ⟨e⟩ := nonempty_linearEquiv_single (R := ℚ) (A := (1 : ℚˣ)) (fun _ : Fin 1 => s₁) 0
  refine WRT.BHMVSpaceSanity.mk_mk_empty_ne_zero_sphere s₁ (1 : ℚˣ) ?_
  have := congrArg (fun T : Module.End ℚ _ => e (T (e.symm
    (WRT.BHMVSpace.mk s₁ ℚ 1 (SkeinModule.mk s₁.lowerOrientation ℚ 1 ∅))))) h01
  simpa using this

/-- **The meridian has an operator other than the identity.**  On the torus as one piece, split
along the Clifford torus, at `A = 1` the operator of a band over the meridian of the first solid
torus multiplies the vector of the empty link by `-2`. -/
theorem exists_torus_meridian :
    ∃ (U : Fin 1 → TopologicalSpace.Opens (Circle × Circle))
      (oU : ∀ i, Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (U i))
      (s : ∀ i, WRT.HeegaardSplitting (oU i) 1)
      (L : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((Circle × Circle) × ℝ))
      (T : Module.End ℚ (surfaceStateSpace s ℚ (1 : ℚˣ))),
      IsCylinderOperator Surface.torusOrientation s L T ∧
        ¬ IsCylinderOperator Surface.torusOrientation s L
          (1 : Module.End ℚ (surfaceStateSpace s ℚ (1 : ℚˣ))) := by
  obtain ⟨s₁, hl, hb⟩ := WRT.Clifford.exists_heegaardSplitting_top
  let o := Surface.torusOrientation.restrictOpens (⊤ : TopologicalSpace.Opens (Circle × Circle))
  have hU : ∀ x : Circle × Circle,
      ∃! i : Fin 1, x ∈ (fun _ => (⊤ : TopologicalSpace.Opens (Circle × Circle))) i :=
    fun x => ⟨0, trivial, fun j _ => Subsingleton.elim j 0⟩
  have hab : -Real.log 3 < Real.log (7 / 5) := by
    have h1 := Real.log_pos (show (1 : ℝ) < 3 by norm_num)
    have h2 := Real.log_pos (show (1 : ℝ) < 7 / 5 by norm_num)
    linarith
  let L := FramedLink.ofSet (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
    (torusCurve 0 1 ×ˢ Set.Icc (-Real.log 3) (Real.log (7 / 5)))
  have hL : (L : Set ((Circle × Circle) × ℝ)) = _ :=
    coe_ofSet_torusCurve_prod_Icc (isCoprime_zero_left.2 isUnit_one) hab
  obtain ⟨ρ, hρ⟩ := (exists_algHom_isCylinderOperator (R := ℚ) (A := (1 : ℚˣ)) hU
    (fun _ : Fin 1 => Surface.torusOrientation.restrictOpens_preserves ⊤) fun _ => s₁).1
  obtain ⟨-, -, Li, hLi, hT⟩ := hρ L
  refine ⟨fun _ => ⊤, fun _ => o, fun _ => s₁, L,
    ρ (SkeinModule.mk (thickenedOrientation Surface.torusOrientation) ℚ 1 L), hρ L, fun h1 => ?_⟩
  have h01 := hT.symm.trans (isCylinderOperator_unique (hρ L) h1)
  obtain ⟨K, hK⟩ := s₁.isSplittingCollar.exists_coe_eq_collar_union s₁.preserves_lower
    s₁.coe_collar (Li 0) (L' := ∅) (by rw [FramedLink.coe_empty]; exact Set.disjoint_empty _)
  have hKs : Subtype.val '' (K : Set s₁.lower) = Subtype.val '' (WRT.Clifford.collar ''
      (torusCurve 0 1 ×ˢ Set.Icc (-Real.log 3) (Real.log (7 / 5)))) := by
    rw [hK, FramedLink.coe_empty, Set.union_empty, hLi 0, ← hL, Set.image_image, Set.image_image]
    ext z
    constructor
    · rintro ⟨q, hq, rfl⟩
      refine ⟨((q.1 : Circle × Circle), q.2), hq, ?_⟩
      dsimp only
      rw [s₁.coe_collar]
      rw [hb]
      rfl
    · rintro ⟨q, hq, rfl⟩
      refine ⟨((⟨q.1, TopologicalSpace.Opens.mem_top _⟩ : ↥(⊤ : TopologicalSpace.Opens _)),
        q.2), hq, ?_⟩
      dsimp only
      rw [s₁.coe_collar]
      rw [hb]
      rfl
  let v := WRT.BHMVSpace.mk s₁ ℚ 1 (SkeinModule.mk s₁.lowerOrientation ℚ 1 ∅)
  have hv : WRT.skeinOperator s₁ ℚ 1 (SkeinModule.mk (thickenedOrientation o) ℚ 1 (Li 0)) v =
      -((2 : ℚ) • v) := by
    rw [s₁.skeinOperator_mk, s₁.isCollarAction_collarAction ℚ 1 (Li 0) ∅ K
      (by rw [FramedLink.coe_empty]; exact Set.disjoint_empty _) hK,
      WRT.Clifford.mk_meridian_of_eq (U := s₁.lower) hl s₁.lowerOrientation 1 hKs, map_neg,
      map_smul]
    norm_num [v]
  have h2 := congrArg (fun T : Module.End ℚ _ => PiTensorProduct.subsingletonEquiv (R := ℚ)
    (s := fun _ : Fin 1 => WRT.BHMVSpace s₁ ℚ 1) 0 (T (PiTensorProduct.tprod ℚ fun _ => v))) h01
  simp only [PiTensorProduct.map_tprod, Module.End.one_apply,
    PiTensorProduct.subsingletonEquiv_apply_tprod] at h2
  refine WRT.BHMVSpaceSanity.mk_mk_empty_ne_zero_sphere s₁ (1 : ℚˣ) ?_
  change v = 0
  have h3 : (3 : ℚ) • v = 0 := by linear_combination (norm := module) -(hv.symm.trans h2)
  simpa using h3

end SurfaceStateSpaceSanity

end Export

end
