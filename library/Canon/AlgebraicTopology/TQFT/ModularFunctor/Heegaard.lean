import Canon.CategoryTheory.Monoidal.Fusion.ModularCategory
import Canon.AlgebraicTopology.TQFT.ModularFunctor.Basic
import Canon.Topology.ThreeManifold.ReshetikhinTuraev.TQFT
import Canon.Skein.CharacterVariety.Casson
import Canon.Topology.MappingClassGroup.Torelli
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.PiTensorProduct.Basic

open CategoryTheory MonoidalCategory HQFT
open scoped DirectSum TensorProduct Manifold

noncomputable section

universe u' v u

namespace ModularFunctor

/-- A cutting pattern of a closed surface into genus zero pieces: finitely many pieces `S_k`, and
for each the ordered cuts on its boundary `∂S_k = ⊔ α_i - ⊔ β_j` (`inc k = [α_i]`,
`out k = [β_j]`), every cut occurring once as an `α` and once as a `β`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §8.27.9, unnumbered.
Catalogue: qt-con-the-vector-space-s-for-a-genus-zero-surface-with-boundary-an. -/
structure CutPattern where
  /-- The pieces `S_k`. -/
  piece : Type
  [fintypePiece : Fintype piece]
  /-- The cuts. -/
  cut : Type
  [decEqCut : DecidableEq cut]
  /-- The incoming boundary circles `α_i` of `S_k`, in order. -/
  inc : piece → List cut
  /-- The outgoing boundary circles `β_j` of `S_k`, in order. -/
  out : piece → List cut
  count_inc : ∀ e, ∑ k, (inc k).count e = 1
  count_out : ∀ e, ∑ k, (out k).count e = 1

attribute [instance] CutPattern.fintypePiece CutPattern.decEqCut

/-- The surface cut by `P`: piece `k` is `S² = ℂ ∪ ∞` minus the open unit discs about `3j`,
`j < n_k` (its `α`s then its `β`s; `S²` if `n_k = 0`), and the `β`-circle of a cut at `3j + w` is
glued to its `α`-circle at `3j' + w̄`, `|w| = 1`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §8.27.9, unnumbered.
Catalogue: qt-con-the-vector-space-s-for-a-genus-zero-surface-with-boundary-an. -/
abbrev CutPattern.GluedSurface (P : CutPattern) : Type :=
  Quot fun a b : (Σ k : P.piece, {p : OnePoint ℂ // ∀ (j : Fin ((P.inc k).length +
      (P.out k).length)) (z : ℂ), p = z → 1 ≤ ‖z - 3 * ((j : ℕ) : ℂ)‖}) =>
    ∃ (i : Fin (P.out a.1).length) (i' : Fin (P.inc b.1).length) (w : ℂ), ‖w‖ = 1 ∧
      (P.out a.1)[i] = (P.inc b.1)[i'] ∧
      (a.2 : OnePoint ℂ) = ((3 * (((P.inc a.1).length + i : ℕ) : ℂ) + w : ℂ) : OnePoint ℂ) ∧
      (b.2 : OnePoint ℂ) = ((3 * ((i' : ℕ) : ℂ) + starRingEnd ℂ w : ℂ) : OnePoint ℂ)

/-- The cutting of a closed genus `g` surface along `g` A-cycles `γ_1, …, γ_g`: one piece, the
sphere with `2g` holes, with `γ_i` as its `i`-th `α` and its `i`-th `β`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §8.27.9, unnumbered.
Catalogue: qt-con-the-vector-b-for-a-handlebody-via-a-cycle-cutting. -/
def CutPattern.aCycle (g : ℕ) : CutPattern where
  piece := Unit
  cut := Fin g
  inc _ := List.finRange g
  out _ := List.finRange g
  count_inc e := by
    simp only [List.count_eq_one_of_mem (List.nodup_finRange g) (List.mem_finRange e),
      Finset.univ_unique, Finset.sum_singleton]
  count_out e := by
    simp only [List.count_eq_one_of_mem (List.nodup_finRange g) (List.mem_finRange e),
      Finset.univ_unique, Finset.sum_singleton]

/-- The model point `z ∈ ℂ` of piece `k` of `P`, in the glued surface (the point `∞` of the piece
if `z` lies in one of its removed open discs).
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §8.27.9, unnumbered.
Catalogue: qt-con-modular-functor. -/
def CutPattern.pieceMap (P : CutPattern) (k : P.piece) (z : ℂ) : P.GluedSurface :=
  if h : ∀ j : Fin ((P.inc k).length + (P.out k).length), 1 ≤ ‖z - 3 * ((j : ℕ) : ℂ)‖ then
    Quot.mk _ ⟨k, z, fun j _ hz => OnePoint.coe_injective hz ▸ h j⟩
  else Quot.mk _ ⟨k, OnePoint.infty, fun _ _ hz => absurd hz.symm (OnePoint.coe_ne_infty _)⟩

/-- A marking `e : S ≅ P.GluedSurface` of an oriented surface is oriented if, on the interior of
every piece `k` (the points of `ℂ = ℝ²` at distance `> 1` from every `3j`), the model map
`z ↦ e⁻¹ z` into `S` is orientation preserving: its derivative in the oriented charts of `S` has
positive determinant against the standard orientation of `ℂ`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §8.27.9, unnumbered.
Catalogue: qt-con-modular-functor. -/
def CutPattern.IsOrientedMarking (P : CutPattern) (S : XManifold.{u'} PUnit.{1} PUnit.unit 2)
    (e : S.M ≃ₜ P.GluedSurface) : Prop :=
  ∀ (k : P.piece) (x : EuclideanSpace ℝ (Fin 2)),
    (∀ j : Fin ((P.inc k).length + (P.out k).length),
      1 < ‖Complex.orthonormalBasisOneI.repr.symm x - 3 * ((j : ℕ) : ℂ)‖) →
    0 < (((S.orientation.sign (e.symm (P.pieceMap k
        (Complex.orthonormalBasisOneI.repr.symm x))) : ℤ)) : ℝ) *
      LinearMap.det (show EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) from
        mfderiv (𝓡 2) (𝓡 2)
          (fun y => e.symm (P.pieceMap k (Complex.orthonormalBasisOneI.repr.symm y))) x).toLinearMap

end ModularFunctor

open ModularFunctor

namespace CategoryTheory.RibbonCategory

section StateSpace

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [Preadditive C]

/-- `τ(S) = Hom_C(⊗_i X_{α_i}, ⊗_j X_{β_j})` for a genus zero surface `S` with
`∂S = ⊔ α_i - ⊔ β_j`, the circles labelled by simple classes `α`, `β` (representatives `out`).
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §8.27.9, unnumbered.
Catalogue: qt-con-the-vector-space-s-for-a-genus-zero-surface-with-boundary-an. -/
abbrev genusZeroSpace (α β : List (SimpleClass C)) : Type v :=
  tensorList (α.map fun i => i.1.out) ⟶ tensorList (β.map fun i => i.1.out)

variable [Linear ℂ C]

/-- `τ(S) = ⊕_L ⊗_k τ(S_k^{(L)})` for a closed surface cut by `P`, the sum over all labellings
`L` of the cuts by simple classes of `C`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §8.27.9, unnumbered.
Catalogue: qt-con-the-vector-space-s-for-a-genus-zero-surface-with-boundary-an. -/
abbrev cutStateSpace (P : CutPattern) :=
  ⨁ L : P.cut → SimpleClass C,
    ⨂[ℂ] k : P.piece, genusZeroSpace C ((P.inc k).map L) ((P.out k).map L)

variable [IsAbsolutelySimple ℂ (𝟙_ C)]

open scoped Classical in
/-- The vector `τ(B) ∈ τ(S)` of a handlebody `B` with `∂B = S`, for the cutting of `S` along the
`g` A-cycles (meridians of `B`): the identity of `𝟙 ⊗ ⋯ ⊗ 𝟙` in the summand `X_1 = ⋯ = X_g = 𝟙`
(`Hom_C(⊗ X_i, ⊗ X_i) ≅ Hom_C(𝟙, X_1 ⊗ X_1* ⊗ ⋯ ⊗ X_g ⊗ X_g*)`, `id ↦ ⊗ coev`).
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §8.27.9, unnumbered.
Catalogue: qt-con-the-vector-b-for-a-handlebody-via-a-cycle-cutting. -/
def handlebodyVector (g : ℕ) : cutStateSpace C (CutPattern.aCycle g) :=
  DirectSum.of _ (fun _ => ⟨_root_.Quotient.mk (isIsomorphicSetoid C) (𝟙_ C), Simple.of_iso
      (Classical.choice (_root_.Quotient.mk_out (s := isIsomorphicSetoid C) (𝟙_ C)))⟩)
    (PiTensorProduct.tprod ℂ fun _ => 𝟙 _)

end StateSpace

variable (C : Type u) [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [BraidedCategory C]
  [RibbonCategory C] [IsAbsolutelySimple ℂ (𝟙_ C)]

/-- The modular functor `τ = τ_C` of a modular category `C` of multiplicative central charge 1
(`p₊ = √dim C`): a 3-dimensional TQFT (finite-dimensional `τ(S)` for closed oriented surfaces,
`τ(M) : τ(S₁) → τ(S₂)` for cobordisms, monoidal, composition to gluing) with, for every oriented
marking `e : S ≅ P.GluedSurface` by a cutting `P` into genus zero pieces, an identification
`τ(S) ≅ ⊕_L ⊗_k Hom_C(⊗ X_α, ⊗ X_β)`, natural in the marking under the mapping class action, such
that the positive Dehn twist along a cut circle `c` acts on the summand `L` by `θ_{L(c)}`, and
such that a handlebody whose A-cycles bound discs has vector `τ(B)(1) = handlebodyVector C g`.
Not recorded: the change-of-cutting compatibility (two cuttings of `S`
related by the fusion, braiding and `S` isomorphisms, e.g. the A- and B-cycle markings of the torus
by the `S`-matrix), and `τ(M)` = the Reshetikhin–Turaev invariant for closed `M`. The carrier
pins the state spaces and their cut descriptions, the `T`-action of cut twists and the handlebody
vectors of `τ_C`, but the relation between different cuttings, hence the `S`-action, stays free.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §8.27.9, unnumbered.
Catalogue: qt-con-modular-functor. -/
structure ModularFunctorTQFT extends HQFT.{u'} PUnit.{1} PUnit.unit 2 ℂ where
  isModular : IsModular C
  /-- Multiplicative central charge 1: `p₊ = ∑ d_i² θ_i = √dim C` (the `IsChiral` convention). -/
  gaussSum_eq : gaussSum C = (Real.sqrt (globalDim C).re : ℂ)
  /-- The identification of `τ(S)` with its description by an oriented marking `S ≅ P`. -/
  cutIso : ∀ (S : XManifold.{u'} PUnit.{1} PUnit.unit 2) (P : CutPattern)
    (e : S.M ≃ₜ P.GluedSurface), P.IsOrientedMarking S e → (space S ≃ₗ[ℂ] cutStateSpace C P)
  /-- Naturality in the marking: `cutIso (e' ∘ φ) = cutIso e' ∘ φ_#`. -/
  cutIso_trans : ∀ {S S' : XManifold.{u'} PUnit.{1} PUnit.unit 2} (φ : S.XHomeomorph S')
    (P : CutPattern) (e' : S'.M ≃ₜ P.GluedSurface)
    (he : P.IsOrientedMarking S (φ.toDiffeomorph.toHomeomorph.trans e'))
    (he' : P.IsOrientedMarking S' e'),
    cutIso S P _ he = (act φ).trans (cutIso S' P e' he')
  /-- The twist law: for the `j`-th `α`-circle `c` of piece `k` and an annulus `ψ` about it
  (oriented as `(θ, t) ↦ 3j + e^{t - 1/2} e^{2πiθ}` on `t ∈ [1/2, 1]`), every `φ` homotopic to
  the positive Dehn twist along `ψ` acts on the summand `L` by `θ_{L(c)}`. -/
  cutIso_dehnTwist : ∀ (S : XManifold.{u'} PUnit.{1} PUnit.unit 2) (P : CutPattern)
    (e : S.M ≃ₜ P.GluedSurface) (he : P.IsOrientedMarking S e) (k : P.piece)
    (j : Fin (P.inc k).length) {ψ : UnitAddCircle × ℝ → S.M} (hψ : Topology.IsOpenEmbedding ψ),
    (∀ (θ : UnitAddCircle) (t : ℝ), 1 / 2 ≤ t → t ≤ 1 → e (ψ (θ, t)) =
      P.pieceMap k (3 * ((j : ℕ) : ℂ) + Real.exp (t - 1 / 2) * (θ.toCircle : ℂ))) →
    ∀ φ : S.XHomeomorph S, ContinuousMap.Homotopic
        (φ.toDiffeomorph.toHomeomorph : C(S.M, S.M)) (Homeomorph.dehnTwist hψ) →
      ∀ (v : cutStateSpace C P) (L : P.cut → SimpleClass C),
        cutIso S P e he (act φ ((cutIso S P e he).symm v)) L =
          twistScalar (L (P.inc k)[j]).1.out • v L
  /-- The handlebody law: `B : ∅ → S` a genus `g` handlebody and `e` an oriented marking by the
  A-cycle cutting whose cut circles bound embedded discs in `B`: `τ(B)(1) ↦ handlebodyVector`. -/
  cutIso_handlebody : ∀ (g : ℕ) (B : XCobordism.{u'} PUnit.{1} PUnit.unit 2)
    (hB : IsEmpty B.xBase₀.M), Nonempty (B.W ≃ₜ standardHandlebody g) →
    ∀ (e : B.xBase₁.M ≃ₜ (CutPattern.aCycle g).GluedSurface)
      (he : (CutPattern.aCycle g).IsOrientedMarking B.xBase₁ e),
    (∀ i : Fin g, ∃ D : ℂ → B.W, ContinuousOn D (Metric.closedBall 0 1) ∧
      Set.InjOn D (Metric.closedBall 0 1) ∧ ∀ w : ℂ, ‖w‖ = 1 →
        D w = B.incl₁ (e.symm ((CutPattern.aCycle g).pieceMap () (3 * ((i : ℕ) : ℂ) + w)))) →
    cutIso _ _ e he (τ B ((unitIso _ hB).symm 1)) = handlebodyVector C g

variable {C}

/-- `⟨τ(B*), τ(g) τ(B)⟩`, for `B : ∅ → S`, `B* : S' → ∅` and `g : S → S'`: `τ(B)(1) ∈ τ(S)`,
moved by `τ(g)`, evaluated by `τ(B*) ∈ τ(S')*`; for a Heegaard splitting it computes `τ(M)`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §8.27.9, unnumbered.
Catalogue: qt-con-heegaard-splitting-computation-of-the-modular-functor. -/
def ModularFunctorTQFT.heegaardPairing (Z : ModularFunctorTQFT.{u'} C)
    {B B' : XCobordism.{u'} PUnit.{1} PUnit.unit 2} (hB : IsEmpty B.xBase₀.M)
    (hB' : IsEmpty B'.xBase₁.M) (g : B.xBase₁.XHomeomorph B'.xBase₀) : ℂ :=
  Z.unitIso _ hB' (Z.τ B' (Z.act g (Z.τ B ((Z.unitIso _ hB).symm 1))))

end CategoryTheory.RibbonCategory
