import Canon.Geometry.Manifold.Bordism.Corners.Depth
import Canon.Geometry.Manifold.Bordism.FramedTwo
import Canon.AlgebraicTopology.TQFT.Extended.CobordismHypothesis

open Set Function Manifold Bundle Matrix Real Module
open scoped ContDiff

noncomputable section

universe u

local notation "𝓠" m:max => modelWithCornersEuclideanQuadrant m
local notation "𝔼" n:max => EuclideanSpace ℝ (Fin n)

namespace Manifold.XStructure

variable {Y : Type*} [TopologicalSpace Y] {n : ℕ} {ζ : Y → Type*} [∀ y, AddCommGroup (ζ y)]
  [∀ y, Module ℝ (ζ y)] [TopologicalSpace (TotalSpace (𝔼 n) ζ)] {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [Bundle.IsRankVectorBundle n ζ]

local notation "ℝᵏ" => 𝔼 (n - finrank ℝ E)
local notation "T̃" M:max => TotalSpace (E × ℝᵏ) ((TangentSpace I : M → Type _) ×ᵇ Trivial M ℝᵏ)

/-- The pullback `S ∘ L` of a tangential structure along a bundle automorphism `L` of `T̃M`.
Direction: at `x` it applies `L x` first, then `S.fiberEquiv x`. The dual of §A.2.5
(Remark A.15(2)) is such a pullback.
See more: Freed–Teleman, Gapped boundary theories in three dimensions, §A.2.4, unnumbered.
Catalogue: qt-def-isomorphism-of-manifolds-with-corners-equipped-with-tangenti. -/
def precomp (S : XStructure n ζ I M)
    (L : ∀ x, (TangentSpace I x × ℝᵏ) ≃ₗ[ℝ] (TangentSpace I x × ℝᵏ))
    (hL : Continuous fun p : T̃ M => (⟨p.proj, L p.proj p.2⟩ : T̃ M))
    (hL' : Continuous fun p : T̃ M => (⟨p.proj, (L p.proj).symm p.2⟩ : T̃ M)) :
    XStructure n ζ I M where
  toFun := S.toFun
  fiberEquiv x := (L x).trans (S.fiberEquiv x)
  continuous_toFun_total := S.continuous_toFun_total.comp hL
  continuous_invFun_total := hL'.comp S.continuous_invFun_total

/-- The bundle map `id ⊕ A` of `T̃M` for a linear map `A` of the trivial summand `ℝ^{n-k}`.
Direction: `(x, v, w) ↦ (x, v, A w)`. With `A` the reflection of Remark A.15(2) it underlies the
dual of §A.2.5.
See more: Freed–Teleman, Gapped boundary theories in three dimensions, §A.2.4, unnumbered.
Catalogue: qt-def-isomorphism-of-manifolds-with-corners-equipped-with-tangenti. -/
def trivialMap (A : ℝᵏ →L[ℝ] ℝᵏ) : C(T̃ M, T̃ M) where
  toFun p := ⟨p.proj, (p.2.1, A p.2.2)⟩
  continuous_toFun := by
    have hD := FiberBundle.Prod.isInducing_diag E (TangentSpace I : M → Type _) ℝᵏ (Trivial M ℝᵏ)
    have hT := (Trivial.isInducing_toProd M ℝᵏ).continuous.comp
      (continuous_snd.comp hD.continuous)
    have h1 : Continuous fun p : T̃ M => p.proj := hT.fst
    have h3 : Continuous fun p : T̃ M => p.2.2 := hT.snd
    refine hD.continuous_iff.2 ((continuous_fst.comp hD.continuous).prodMk ?_)
    exact (Trivial.isInducing_toProd M ℝᵏ).continuous_iff.2 (h1.prodMk (A.continuous.comp h3))

/-- `S ∘ (id ⊕ A)` for an automorphism `A` of the trivial summand `ℝ^{n-k}` of `T̃M`.
Direction: `id ⊕ A` acts first, then `S`. The dual object (`Bordism.BordObject.dualObject`) is
such a pullback, `A` the reflection of the last summand (§A.2.5).
See more: Freed–Teleman, Gapped boundary theories in three dimensions, §A.2.4, unnumbered.
Catalogue: qt-def-isomorphism-of-manifolds-with-corners-equipped-with-tangenti. -/
def precompTrivial (S : XStructure n ζ I M) (A : ℝᵏ ≃L[ℝ] ℝᵏ) : XStructure n ζ I M :=
  S.precomp (fun _ => (LinearEquiv.refl ℝ E).prodCongr A.toLinearEquiv)
    (trivialMap (A : ℝᵏ →L[ℝ] ℝᵏ)).continuous (trivialMap (A.symm : ℝᵏ →L[ℝ] ℝᵏ)).continuous

/-- The index of the last trivial summand `R_{-(n-k)}` of `T̃M = TM ⊕ ℝ^{n-k}` (needs `k < n`).
It is `n - k - 1`; the reflection of §A.2.5 reverses the sign on this summand.
See more: Freed–Teleman, Gapped boundary theories in three dimensions, §A.2.5, unnumbered.
Catalogue: qt-con-dual-of-a-k-morphism-and-of-a-closed-k-manifold-object-of-k. -/
def lastTrivial (h : finrank ℝ E < n) : Fin (n - finrank ℝ E) := ⟨n - finrank ℝ E - 1, by omega⟩

/-- The hyperplane reflection of `ℝ^{n-k}` that is `-1` on the summand `R_{-(n-k)}`.
It fixes the other trivial summands (§A.2.5).
See more: Freed–Teleman, Gapped boundary theories in three dimensions, §A.2.5, unnumbered.
Catalogue: qt-con-dual-of-a-k-morphism-and-of-a-closed-k-manifold-object-of-k. -/
def trivialReflection (h : finrank ℝ E < n) : ℝᵏ ≃ₗᵢ[ℝ] ℝᵏ :=
  (ℝ ∙ EuclideanSpace.single (lastTrivial h) (1 : ℝ))ᗮ.reflection

end Manifold.XStructure

namespace Manifold.XStructure

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

/-- `ℝ × ℝ^m ≅ ℝ^{m+1}`, the first summand becoming the first coordinate.
See more: Freed–Teleman, Gapped boundary theories in three dimensions, §A.2.6, unnumbered.
Catalogue: qt-def-induced-n-framing-under-bord-fr-n-1-bord-fr-n. -/
def consEuclidean (m : ℕ) : (ℝ × 𝔼 m) ≃ₗ[ℝ] 𝔼 (m + 1) :=
  ((LinearEquiv.refl ℝ ℝ).prodCongr (EuclideanSpace.equiv (Fin m) ℝ).toLinearEquiv).trans
    ((Fin.consLinearEquiv ℝ fun _ : Fin (m + 1) => ℝ).trans
      (EuclideanSpace.equiv (Fin (m + 1)) ℝ).toLinearEquiv.symm)

/-- The splitting `ℝ^{n+1-k} ≅ ℝ_{-1} ⊕ ℝ^{n-k}` of the trivial summands of `T̃X` in `Bord_{n+1}`
(`k ≤ n`): the new summand first, labelled `-1`, the old labels shifted by one.
See more: Freed–Teleman, Gapped boundary theories in three dimensions, §A.2.6, unnumbered.
Catalogue: qt-def-induced-n-framing-under-bord-fr-n-1-bord-fr-n. -/
def splitTrivial (h : finrank ℝ E ≤ n) :
    𝔼 (n + 1 - finrank ℝ E) ≃ₗ[ℝ] ℝ × 𝔼 (n - finrank ℝ E) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
    (finCongr (by omega : n + 1 - finrank ℝ E = n - finrank ℝ E + 1))).toLinearEquiv.trans
    (consEuclidean (n - finrank ℝ E)).symm

/-- The induced `(n+1)`-framing of an `n`-framing `T̃M ≅ ℝⁿ` (an `XStructure` for the trivial
bundle `ℝⁿ` over a point), `dim M ≤ n`: the new trivial summand `ℝ_{-1}` goes to the new first
standard basis vector, `T̃M_{Bord_{n+1}} = ℝ_{-1} ⊕ T̃M ≅ ℝ ⊕ ℝⁿ = ℝ^{n+1}`.
§A.2.6 prints ⸢appends⸣; Remark A.21 ⸢prepended⸣: first position, label −1. Lean's n is the
print's n−1. (A.14) prints ℝ^{n−k} ⊕ TX; here TM × ℝ^{n−k}.
See more: Freed–Teleman, Gapped boundary theories in three dimensions, §A.2.6, unnumbered.
Catalogue: qt-def-induced-n-framing-under-bord-fr-n-1-bord-fr-n. -/
def stabilize (S : XStructure n (Trivial Unit (𝔼 n)) I M) (h : finrank ℝ E ≤ n) :
    XStructure (n + 1) (Trivial Unit (𝔼 (n + 1))) I M where
  toFun := ContinuousMap.const M ()
  fiberEquiv x :=
    ((((LinearEquiv.refl ℝ (TangentSpace I x)).prodCongr (splitTrivial h)).trans
      (LinearEquiv.prodAssoc ℝ _ ℝ _).symm).trans
      (((LinearEquiv.prodComm ℝ _ ℝ).prodCongr (LinearEquiv.refl ℝ _)).trans
        (LinearEquiv.prodAssoc ℝ ℝ _ _))).trans
      (((LinearEquiv.refl ℝ ℝ).prodCongr (S.fiberEquiv x)).trans (consEuclidean n))
  continuous_toFun_total := by
    have hD₁ := FiberBundle.Prod.isInducing_diag E (TangentSpace I : M → Type _)
      (𝔼 (n + 1 - finrank ℝ E)) (Trivial M (𝔼 (n + 1 - finrank ℝ E)))
    have hT₁ := (Trivial.isInducing_toProd M (𝔼 (n + 1 - finrank ℝ E))).continuous.comp
      (continuous_snd.comp hD₁.continuous)
    have hD₀ := FiberBundle.Prod.isInducing_diag E (TangentSpace I : M → Type _)
      (𝔼 (n - finrank ℝ E)) (Trivial M (𝔼 (n - finrank ℝ E)))
    have hs := (splitTrivial h).toLinearMap.continuous_of_finiteDimensional
    have hc := (consEuclidean n).toLinearMap.continuous_of_finiteDimensional
    have hdrop : Continuous fun p : TotalSpace (E × 𝔼 (n + 1 - finrank ℝ E))
        ((TangentSpace I : M → Type _) ×ᵇ Trivial M (𝔼 (n + 1 - finrank ℝ E))) =>
        (⟨p.proj, (p.2.1, (splitTrivial h p.2.2).2)⟩ : TotalSpace (E × 𝔼 (n - finrank ℝ E))
          ((TangentSpace I : M → Type _) ×ᵇ Trivial M (𝔼 (n - finrank ℝ E)))) := by
      refine hD₀.continuous_iff.2 ((continuous_fst.comp hD₁.continuous).prodMk ?_)
      exact (Trivial.isInducing_toProd M _).continuous_iff.2
        (hT₁.fst.prodMk (continuous_snd.comp (hs.comp hT₁.snd)))
    have hP := (inducing_pullbackTotalSpaceEmbedding (𝔼 n) (Trivial Unit (𝔼 n)) S.toFun).continuous
    have hS : Continuous fun p : TotalSpace (E × 𝔼 (n + 1 - finrank ℝ E))
        ((TangentSpace I : M → Type _) ×ᵇ Trivial M (𝔼 (n + 1 - finrank ℝ E))) =>
        (S.fiberEquiv p.proj (p.2.1, (splitTrivial h p.2.2).2) : 𝔼 n) :=
      ((Trivial.isInducing_toProd Unit (𝔼 n)).continuous.comp
        (hP.comp (S.continuous_toFun_total.comp hdrop)).snd).snd
    refine (inducing_pullbackTotalSpaceEmbedding (𝔼 (n + 1)) (Trivial Unit (𝔼 (n + 1)))
      _).continuous_iff.2 (hT₁.fst.prodMk ?_)
    refine (Trivial.isInducing_toProd Unit (𝔼 (n + 1))).continuous_iff.2
      (continuous_const.prodMk ?_)
    exact hc.comp ((continuous_fst.comp (hs.comp hT₁.snd)).prodMk hS)
  continuous_invFun_total := by
    have hD₁ := FiberBundle.Prod.isInducing_diag E (TangentSpace I : M → Type _)
      (𝔼 (n + 1 - finrank ℝ E)) (Trivial M (𝔼 (n + 1 - finrank ℝ E)))
    have hD₀ := FiberBundle.Prod.isInducing_diag E (TangentSpace I : M → Type _)
      (𝔼 (n - finrank ℝ E)) (Trivial M (𝔼 (n - finrank ℝ E)))
    have hs := (splitTrivial h).symm.toLinearMap.continuous_of_finiteDimensional
    have hc := (consEuclidean n).symm.toLinearMap.continuous_of_finiteDimensional
    have hQ := (inducing_pullbackTotalSpaceEmbedding (𝔼 (n + 1)) (Trivial Unit (𝔼 (n + 1)))
      (ContinuousMap.const M ())).continuous
    have hq₁ := hQ.fst
    have hq₂ : Continuous fun q : TotalSpace (𝔼 (n + 1))
        (⇑(ContinuousMap.const M ()) *ᵖ (Trivial Unit (𝔼 (n + 1)))) =>
        (consEuclidean n).symm q.2 :=
      hc.comp ((Trivial.isInducing_toProd Unit (𝔼 (n + 1))).continuous.comp hQ.snd).snd
    have hlift : Continuous fun q : TotalSpace (𝔼 (n + 1))
        (⇑(ContinuousMap.const M ()) *ᵖ (Trivial Unit (𝔼 (n + 1)))) =>
        (⟨q.proj, ((consEuclidean n).symm q.2).2⟩ :
          TotalSpace (𝔼 n) (⇑S.toFun *ᵖ (Trivial Unit (𝔼 n)))) := by
      refine (inducing_pullbackTotalSpaceEmbedding (𝔼 n) (Trivial Unit (𝔼 n))
        S.toFun).continuous_iff.2 (hq₁.prodMk ?_)
      exact (Trivial.isInducing_toProd Unit (𝔼 n)).continuous_iff.2
        ((S.toFun.continuous.comp hq₁).prodMk hq₂.snd)
    have hR := S.continuous_invFun_total.comp hlift
    have hT₀ := (Trivial.isInducing_toProd M (𝔼 (n - finrank ℝ E))).continuous.comp
      (continuous_snd.comp (hD₀.continuous.comp hR))
    refine hD₁.continuous_iff.2 ((continuous_fst.comp (hD₀.continuous.comp hR)).prodMk ?_)
    exact (Trivial.isInducing_toProd M _).continuous_iff.2
      (hq₁.prodMk (hs.comp ((continuous_fst.comp hq₂).prodMk hT₀.snd)))

end Manifold.XStructure

namespace Bordism

open XStructure

variable {Y : Type*} [TopologicalSpace Y] {n : ℕ} {ζ : Y → Type*} [∀ y, AddCommGroup (ζ y)]
  [∀ y, Module ℝ (ζ y)] [TopologicalSpace (TotalSpace (𝔼 n) ζ)] [Bundle.IsRankVectorBundle n ζ]

/-- An object of the bordism category `Bord_n` with tangential structures of type `(Y, ζ)`, for
any `n ≥ 0`: a compact `0`-manifold `X`, that is, a finite set of points, together with a
`(Y, ζ)`-structure on the trivial bundle `X × ℝⁿ` (the tangent bundle of `X`, of rank `0`, made
of rank `n` by `n` trivial lines).  The type of structure, in the source a map
`ρ_n : X_n → BGL_n(ℝ)`, is given by the space `Y = X_n` and the family `ζ` of real vector spaces
of dimension `n` over it, the pullback of the universal bundle; a lift of the classifying map of
`X × ℝⁿ` through `ρ_n` is then a map `X → Y` covered by linear isomorphisms `ℝⁿ ≅ ζ`.  With `Y` a
point and `ζ = ℝⁿ` the structure is an `n`-framing of the points; for `n = 0` that is no datum,
and an object is a finite set.

See more: freed-teleman-gapped-boundary-3d p.34
See more: freed-teleman-gapped-boundary-3d p.32
See more: freed-teleman-gapped-boundary-3d p.34
Convention: the tangential structure is always a field; objects without structure are those of the universal bundle over `Y = BGL_n(ℝ)`, where the lift is a contractible choice.
Catalogue: qt-def-object-of-bord-n. -/
structure BordObject (n : ℕ) (ζ : Y → Type*) [∀ y, AddCommGroup (ζ y)] [∀ y, Module ℝ (ζ y)]
    [TopologicalSpace (TotalSpace (𝔼 n) ζ)] [Bundle.IsRankVectorBundle n ζ] where
  /-- The points. -/
  carrier : Type u
  [topologicalSpace : TopologicalSpace carrier]
  [chartedSpace : ChartedSpace (EuclideanQuadrant 0) carrier]
  [isManifold : IsManifold (𝓠 0) ∞ carrier]
  [compactSpace : CompactSpace carrier]
  /-- The tangential structure. -/
  tangential : XStructure n ζ (𝓠 0) carrier

attribute [instance] BordObject.topologicalSpace BordObject.chartedSpace BordObject.isManifold
  BordObject.compactSpace

namespace DepthMorphism

variable {k d : ℕ} {X : Type u} [TopologicalSpace X] [ChartedSpace (EuclideanQuadrant k) X]
  [IsManifold (𝓠 k) ∞ X] [CompactSpace X] [T2Space X]

/-- Exchange `X^0_{-(j₀+1)}` and `X^1_{-(j₀+1)}` when all deeper pieces are empty (`d ≤ j₀ + 1`).
See more: Freed–Teleman, Gapped boundary theories in three dimensions, §A.2.5, unnumbered.
Catalogue: qt-con-dual-of-a-k-morphism-and-of-a-closed-k-manifold-object-of-k. -/
def swapLevel (B : DepthMorphism n k d X) (j₀ : ℕ) (h : d ≤ j₀ + 1) : DepthMorphism n k d X where
  pos_n := B.pos_n
  k_le_n := B.k_le_n
  d_le_k := B.d_le_k
  depth_le := B.depth_le
  piece δ j := B.piece (if j = j₀ then !δ else δ) j
  depth_piece_le _ j := B.depth_piece_le _ j
  isEmpty_piece _ j := B.isEmpty_piece _ j
  nonempty_top hd := by
    have hB := B.nonempty_top hd
    by_cases h' : d - 1 = j₀
    · subst h'
      simp only [↓reduceIte, Bool.not_false, Bool.not_true]
      exact hB.symm
    · simp only [h', ↓reduceIte]
      exact hB
  ψ _ j := B.ψ _ j
  ψPiece _ j _ l := B.ψPiece _ j _ l
  isSmoothEmbedding_ψ _ j := B.isSmoothEmbedding_ψ _ j
  isSmoothEmbedding_ψPiece _ j _ l := B.isSmoothEmbedding_ψPiece _ j _ l
  isBoundaryDecomposition := by
    have hi : Involutive fun a : Bool × ℕ => ((if a.2 = j₀ then !a.1 else a.1), a.2) :=
      fun ⟨δ, j⟩ => by by_cases h : j = j₀ <;> simp only [h, ↓reduceIte, Bool.not_not]
    exact ⟨fun a b hab => B.isBoundaryDecomposition.1 (hi.injective.ne hab),
      (hi.surjective.iUnion_comp _).trans B.isBoundaryDecomposition.2⟩
  isBoundaryDecomposition_piece δ j := by
    have hi : Involutive fun a : Bool × ℕ => ((if j + 1 + a.2 = j₀ then !a.1 else a.1), a.2) :=
      fun ⟨ε, l⟩ => by by_cases h : j + 1 + l = j₀ <;> simp only [h, ↓reduceIte, Bool.not_not]
    exact ⟨fun a b hab => (B.isBoundaryDecomposition_piece _ j).1 (hi.injective.ne hab),
      (hi.surjective.iUnion_comp _).trans (B.isBoundaryDecomposition_piece _ j).2⟩
  ψ_ψPiece δ i ε l t s z := by
    by_cases hi : i = j₀
    · exact ((B.isEmpty_piece _ _ (by omega)).false z).elim
    · rw [if_neg hi]; exact B.ψ_ψPiece δ i _ l t s z

/-- The dual of a `k`-morphism: exchange `X^0_{-k}` and `X^1_{-k}`.
See more: Freed–Teleman, Gapped boundary theories in three dimensions, §A.2.5, unnumbered.
Catalogue: qt-con-dual-of-a-k-morphism-and-of-a-closed-k-manifold-object-of-k. -/
def dual (B : DepthMorphism n k d X) : DepthMorphism n k d X :=
  B.swapLevel (k - 1) (by have := B.d_le_k; omega)

/-- A `k`-morphism of `Bord_n` is one of `Bord_{n+1}` (Definition A.6 verbatim; `T̃X` gains a
trivial summand, labelled `-1`, and all codimensions shift by one).
See more: Freed–Teleman, Gapped boundary theories in three dimensions, §A.2.6, unnumbered.
Catalogue: qt-con-the-inclusion-bord-n-1-bord-n. -/
def inclusion (B : DepthMorphism n k d X) : DepthMorphism (n + 1) k d X :=
  { B with pos_n := n.succ_pos, k_le_n := B.k_le_n.trans n.le_succ }

omit [CompactSpace X] [T2Space X] in
/-- The induced `(n + 1)`-framing of an `n`-framed manifold with corners `X` of dimension
`k ≤ n`, under the passage from `Bord_n` to `Bord_{n+1}`.  There the inflated tangent bundle
`TX ⊕ ℝ^{n+1-k}` has one more trivial line than `TX ⊕ ℝ^{n-k}`: the new line is the first of
the trivial lines (codimension label `-1`), and the old lines follow in their order, each label
lowered by one.  The induced framing sends the unit vector of the new line to the first vector
of the standard basis of `ℝ^{n+1}` and is the old framing on the old summands, with the old
frame vectors in their order after the new one: on `ℝ ⊕ (TX ⊕ ℝ^{n-k})` it is `id ⊕ S`.  A
framing is a tangential structure for the trivial bundle `ℝⁿ` over a point, given as the
isomorphism from the inflated tangent bundle to `ℝⁿ`, the inverse of the source's frame; the
number `n` here is the source's `n - 1`, so that `Bord_0 → Bord_1` is the case `n = 0`.

See more: freed-teleman-gapped-boundary-3d p.36
See more: freed-teleman-gapped-boundary-3d p.37
See more: freed-teleman-gapped-boundary-3d p.36
Convention: the inflated tangent bundle is written with `TX` first and then the trivial lines by increasing codimension, where the source writes the trivial lines first; the new frame vector is the first one.
Catalogue: qt-def-induced-n-framing-under-bord-fr-n-1-bord-fr-n. -/
def stabilizeFraming (hk : k ≤ n) (S : XStructure n (Trivial Unit (𝔼 n)) (𝓠 k) X) :
    XStructure (n + 1) (Trivial Unit (𝔼 (n + 1))) (𝓠 k) X :=
  S.stabilize (by rw [finrank_euclideanSpace_fin]; exact hk)

end DepthMorphism

namespace OrthoFramedPoints

variable {m : Type} [Fintype m] [DecidableEq m]

/-- The evaluation `P ⊔ P^∨ → ∅` of a framed object: the cylinder `[0,1] × P`, constant framing,
ends incoming (`p` at `t = 0`, `p^∨` at `t = 1`).
See more: Freed–Teleman, Gapped boundary theories in three dimensions, §A.2.5, unnumbered.
Catalogue: qt-con-evaluation-and-coevaluation-duality-morphisms. -/
def evaluation (P : OrthoFramedPoints m) : OrthoFramedArcs m :=
  ⟨P.carrier, fun p => .const _ (P.frame p), fun _ _ => .incoming⟩

/-- The coevaluation `∅ → P^∨ ⊔ P`: the cylinder `[0,1] × P`, constant framing, ends outgoing.
See more: Freed–Teleman, Gapped boundary theories in three dimensions, §A.2.5, unnumbered.
Catalogue: qt-con-evaluation-and-coevaluation-duality-morphisms. -/
def coevaluation (P : OrthoFramedPoints m) : OrthoFramedArcs m :=
  ⟨P.carrier, fun p => .const _ (P.frame p), fun _ _ => .outgoing⟩

/-- The induced framing under `Bord^fr_{n-1} → Bord^fr_n`: prepend the standard vector on the new
summand `ℝ` (label `-1`), `F ↦ 1 ⊕ F`. This is the pointwise, orthonormal special case of
`Manifold.XStructure.stabilize`, which carries the general linear width. The new summand comes
first, with label `-1`; §A.2.6 prints ⸤appends⸥, Remark A.21 ⸤prepended⸥.
See more: Freed–Teleman, Gapped boundary theories in three dimensions, §A.2.6, unnumbered.
Catalogue: qt-def-induced-n-framing-under-bord-fr-n-1-bord-fr-n. -/
def stabilizeFrame (F : orthogonalGroup m ℝ) : orthogonalGroup (Fin 1 ⊕ m) ℝ :=
  ⟨fromBlocks 1 0 0 F, (mem_orthogonalGroup_iff _ _).2 (by
    rw [fromBlocks_transpose, fromBlocks_multiply, (mem_orthogonalGroup_iff _ _).1 F.2]
    simp only [transpose_one, mul_one, transpose_zero, Matrix.mul_zero, add_zero,
      Matrix.zero_mul, Matrix.mul_one, zero_add, fromBlocks_one])⟩

/-- The labels of `ℝ_{-1} ⊕ (ℝ_{-2} ⊕ ⋯ ⊕ ℝ_{-(ℓ+2)})` as those of `ℝ^{ℓ+2}`, new summand first.
See more: Freed–Teleman, Gapped boundary theories in three dimensions, §A.2.6, unnumbered.
Catalogue: qt-def-induced-n-framing-under-bord-fr-n-1-bord-fr-n. -/
def stabilizeIndex (ℓ : ℕ) : Fin 1 ⊕ Fin (ℓ + 1) ≃ Fin (ℓ + 2) :=
  finSumFinEquiv.trans (finCongr (by omega))

/-- The induced `(ℓ+2)`-framing `1 ⊕ F` of an `(ℓ+1)`-frame, indexed by `Fin (ℓ + 2)`.
Orthonormal and pointwise: the new summand sits at index `0`, label `-1`, and the old labels
shift by one. §A.2.6 prints ⸤appends⸥, Remark A.21 ⸤prepended⸥.
See more: Freed–Teleman, Gapped boundary theories in three dimensions, §A.2.6, unnumbered.
Catalogue: qt-def-induced-n-framing-under-bord-fr-n-1-bord-fr-n. -/
def stabilizeFinFrame {ℓ : ℕ} (F : orthogonalGroup (Fin (ℓ + 1)) ℝ) :
    orthogonalGroup (Fin (ℓ + 2)) ℝ :=
  ⟨reindex (stabilizeIndex ℓ) (stabilizeIndex ℓ) (stabilizeFrame F : Matrix _ _ ℝ),
    (mem_orthogonalGroup_iff _ _).2 (by
      rw [reindex_apply, transpose_submatrix, submatrix_mul_equiv,
        (mem_orthogonalGroup_iff _ _).1 (stabilizeFrame F).2, submatrix_one_equiv])⟩

/-- The `(ℓ+2)`-framed object induced by an `(ℓ+1)`-framed one: each frame `F ↦ 1 ⊕ F`.
This is the `k = 0` orthonormal model only. `Manifold.XStructure.stabilize` carries the printed
notion of §A.2.6 for general `k`-morphisms.
See more: Freed–Teleman, Gapped boundary theories in three dimensions, §A.2.6, unnumbered.
Catalogue: qt-def-induced-n-framing-under-bord-fr-n-1-bord-fr-n. -/
def stabilize {ℓ : ℕ} (P : OrthoFramedPoints (Fin (ℓ + 1))) : OrthoFramedPoints (Fin (ℓ + 2)) :=
  ⟨P.carrier, fun p => stabilizeFinFrame (P.frame p)⟩

/-- The reflection of `ℝ^{ℓ+1}` in the last summand (label `-(ℓ+1)`). In `Bord_n` with
`n = ℓ + 1` this is the reflection of `ξⁿ`, label `-n`, index `Fin.last ℓ`.
See more: Freed–Teleman, Gapped boundary theories in three dimensions, §A.2.5, unnumbered.
Catalogue: qt-con-dual-object-x-in-bord-n. -/
def reflectLastFrame (ℓ : ℕ) : orthogonalGroup (Fin (ℓ + 1)) ℝ :=
  ⟨diagonal fun i => if i = Fin.last ℓ then -1 else 1, (mem_orthogonalGroup_iff _ _).2 (by
    rw [diagonal_transpose, diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext i; split_ifs <;> norm_num)⟩

/-- The `+` point of `Bord^fr_{ℓ+1}`: one point, standard framing of `ℝ_{-1} ⊕ ⋯ ⊕ ℝ_{-(ℓ+1)}`.
See more: Freed–Teleman, Gapped boundary theories in three dimensions, Remark A.21.
Catalogue: qt-def-the-and-points-in-bord-fr-general. -/
def standardPos (ℓ : ℕ) : OrthoFramedPoints (Fin (ℓ + 1)) := ⟨Unit, fun _ => 1⟩

/-- The points of an orthonormally framed object, as a discrete space.
See more: Freed–Teleman, Gapped boundary theories in three dimensions, §A.2.5, unnumbered.
Catalogue: qt-def-the-and-points-in-bord-fr-general. -/
def PointSpace (P : OrthoFramedPoints m) : Type := P.carrier

/-- The discrete topology on the points.
See more: Freed–Teleman, Gapped boundary theories in three dimensions, §A.2.5, unnumbered.
Catalogue: qt-def-the-and-points-in-bord-fr-general. -/
instance (P : OrthoFramedPoints m) : TopologicalSpace P.PointSpace := ⊥

/-- The points are discrete.
See more: Freed–Teleman, Gapped boundary theories in three dimensions, §A.2.5, unnumbered.
Catalogue: qt-def-the-and-points-in-bord-fr-general. -/
instance (P : OrthoFramedPoints m) : DiscreteTopology P.PointSpace := ⟨rfl⟩

/-- The points are finite.
See more: Freed–Teleman, Gapped boundary theories in three dimensions, §A.2.5, unnumbered.
Catalogue: qt-def-the-and-points-in-bord-fr-general. -/
instance (P : OrthoFramedPoints m) : Finite P.PointSpace := inferInstanceAs (Finite P.carrier)

/-- The points as a `0`-manifold: each chart is the constant map to the point `ℝ⁰_+`.
See more: Freed–Teleman, Gapped boundary theories in three dimensions, §A.2.5, unnumbered.
Catalogue: qt-def-the-and-points-in-bord-fr-general. -/
instance (P : OrthoFramedPoints m) : ChartedSpace (EuclideanQuadrant 0) P.PointSpace :=
  letI : Unique (EuclideanQuadrant 0) :=
    { default := ⟨0, fun i => i.elim0⟩, uniq := fun _ => Subtype.ext (Subsingleton.elim _ _) }
  ChartedSpace.ofDiscreteTopology

/-- The points as a smooth `0`-manifold (all transition maps are maps of `ℝ⁰`).
See more: Freed–Teleman, Gapped boundary theories in three dimensions, §A.2.5, unnumbered.
Catalogue: qt-def-the-and-points-in-bord-fr-general. -/
instance (P : OrthoFramedPoints m) : IsManifold (𝓠 0) ∞ P.PointSpace :=
  isManifold_of_contDiffOn _ _ _ fun _ _ _ _ => contDiff_of_subsingleton.contDiffOn

/-- The orthonormal frame `F` acting on `ℝ^ℓ`, `v ↦ F v`.
See more: Freed–Teleman, Gapped boundary theories in three dimensions, §A.2.5, unnumbered.
Catalogue: qt-def-the-and-points-in-bord-fr-general. -/
def frameEquiv {ℓ : ℕ} (F : orthogonalGroup (Fin ℓ) ℝ) : 𝔼 ℓ ≃ₗ[ℝ] 𝔼 ℓ :=
  ((EuclideanSpace.equiv (Fin ℓ) ℝ).toLinearEquiv.trans (UnitaryGroup.toLinearEquiv F)).trans
    (EuclideanSpace.equiv (Fin ℓ) ℝ).toLinearEquiv.symm

/-- `ℝ^{ℓ-0} = ℝ^ℓ`: the trivial summands of `T̃X` of a `0`-manifold `X` in `Bord_ℓ`.
See more: Freed–Teleman, Gapped boundary theories in three dimensions, §A.2.5, unnumbered.
Catalogue: qt-def-the-and-points-in-bord-fr-general. -/
def pointTrivialEquiv (ℓ : ℕ) : 𝔼 (ℓ - finrank ℝ (𝔼 0)) ≃ₗᵢ[ℝ] 𝔼 ℓ :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr (by simp))

/-- The framing of the points of `P` in `Bord_ℓ`: at `p`, `T̃_p = 0 ⊕ ℝ^ℓ ≅ ℝ^ℓ` is the frame
`F_p = P.frame p`, `v ↦ F_p v`.
See more: Freed–Teleman, Gapped boundary theories in three dimensions, Remark A.21.
Catalogue: qt-def-the-and-points-in-bord-fr-general. -/
def framing {ℓ : ℕ} (P : OrthoFramedPoints (Fin ℓ)) :
    XStructure ℓ (Trivial Unit (𝔼 ℓ)) (𝓠 0) P.PointSpace where
  toFun := ContinuousMap.const _ ()
  fiberEquiv p := ((LinearEquiv.uniqueProd (R := ℝ) (M₂ := 𝔼 0)).trans
    (pointTrivialEquiv ℓ).toLinearEquiv).trans (frameEquiv (P.frame p))
  continuous_toFun_total := by
    have hD := FiberBundle.Prod.isInducing_diag (𝔼 0)
      (TangentSpace (𝓠 0) : P.PointSpace → Type _) (𝔼 (ℓ - finrank ℝ (𝔼 0)))
      (Trivial P.PointSpace (𝔼 (ℓ - finrank ℝ (𝔼 0))))
    have hT := (Trivial.isInducing_toProd P.PointSpace _).continuous.comp
      (continuous_snd.comp hD.continuous)
    have hF : Continuous fun x : P.PointSpace => (P.frame x : Matrix (Fin ℓ) (Fin ℓ) ℝ) :=
      continuous_of_discreteTopology
    refine (inducing_pullbackTotalSpaceEmbedding (𝔼 ℓ) (Trivial Unit (𝔼 ℓ)) _).continuous_iff.2
      (hT.fst.prodMk ?_)
    refine (Trivial.isInducing_toProd Unit (𝔼 ℓ)).continuous_iff.2 (continuous_const.prodMk ?_)
    exact (EuclideanSpace.equiv (Fin ℓ) ℝ).symm.continuous.comp ((hF.comp hT.fst).matrix_mulVec
      ((EuclideanSpace.equiv (Fin ℓ) ℝ).continuous.comp
        ((pointTrivialEquiv ℓ).continuous.comp hT.snd)))
  continuous_invFun_total := by
    have hD := FiberBundle.Prod.isInducing_diag (𝔼 0)
      (TangentSpace (𝓠 0) : P.PointSpace → Type _) (𝔼 (ℓ - finrank ℝ (𝔼 0)))
      (Trivial P.PointSpace (𝔼 (ℓ - finrank ℝ (𝔼 0))))
    have hP := (inducing_pullbackTotalSpaceEmbedding (𝔼 ℓ) (Trivial Unit (𝔼 ℓ))
      (ContinuousMap.const P.PointSpace ())).continuous
    have h1 := hP.fst
    have h2 := ((Trivial.isInducing_toProd Unit (𝔼 ℓ)).continuous.comp hP.snd).snd
    have hF : Continuous fun x : P.PointSpace => (↑(P.frame x)⁻¹ : Matrix (Fin ℓ) (Fin ℓ) ℝ) :=
      continuous_of_discreteTopology
    refine hD.continuous_iff.2 (Continuous.prodMk ?_ ?_)
    · have h0 := (Bundle.contMDiff_zeroSection ℝ
        (TangentSpace (𝓠 0) : P.PointSpace → Type _) (F := 𝔼 0) (IB := 𝓠 0)
        (n := ∞)).continuous
      refine (h0.comp h1).congr fun q => ?_
      simp only [Function.comp_apply, zeroSection]
      congr 1
      exact Subsingleton.elim (α := 𝔼 0) _ _
    · refine (Trivial.isInducing_toProd P.PointSpace _).continuous_iff.2 (h1.prodMk ?_)
      exact (pointTrivialEquiv ℓ).symm.continuous.comp
        ((EuclideanSpace.equiv (Fin ℓ) ℝ).symm.continuous.comp ((hF.comp h1).matrix_mulVec
          ((EuclideanSpace.equiv (Fin ℓ) ℝ).continuous.comp h2)))

end OrthoFramedPoints

end Bordism
