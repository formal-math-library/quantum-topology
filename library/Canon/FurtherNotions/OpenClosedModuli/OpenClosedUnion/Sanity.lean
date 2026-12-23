/-
Tests for disjoint union of open–closed surfaces on chains.
-/
import Canon.Lemmas.FurtherNotions.CircleCapping.CapDegree
import Canon.Lemmas.FurtherNotions.CircleCapping.CappingExists
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.Branes
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.Morphisms
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.SingleSurfaces
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.SurfaceCounts
import Canon.Models.FurtherNotions.BoundaryPermutations
import Canon.Models.FurtherNotions.CircleDisc
import Canon.FurtherNotions.OpenClosedModuli.OpenClosedUnion
import Canon.FurtherNotions.OpenClosedModuli.OpenInclusion

/-!
# Tests for disjoint union of open–closed surfaces

* The product of boundary types lists the boundaries of the first factor first.
* The product of two surfaces is their disjoint union; its section is the product of the sections.
* For surfaces without circles it is the product of chains on the moduli spaces of open surfaces.
* A map of D-branes gives a symmetric monoidal functor.
* The braiding consists of strips and annuli that cross, and is not the identity.
* The symmetric groups act on products through the braiding.
* With odd powers of the determinant lines, the exchange of two equal discs or annuli changes the
  sign.
-/

noncomputable section

namespace FurtherNotions.OpenClosedModuli.OpenClosedUnionSanity

universe u

open AlgebraicTopology CategoryTheory ChainFactorization ChainDGCategory Module
open DGSymmetricMonoidalCategory OpenClosedChains _root_.StatementNotions.OpenModuli
open scoped TensorProduct

variable {L K : Type u} [Field K] [CharZero K] {d e e' : ℤ} {n : ℕ}
  {X X' Y Y' : OpenClosedChains K d L}

/-- The boundaries of the first factor come first. -/
theorem tensorObj_boundary :
    (tensorObj (R := K) X Y).boundary.numClosed = X.boundary.numClosed + Y.boundary.numClosed ∧
      List.ofFn (tensorObj (R := K) X Y).boundary.src =
        List.ofFn X.boundary.src ++ List.ofFn Y.boundary.src ∧
      List.ofFn (tensorObj (R := K) X Y).boundary.tgt =
        List.ofFn X.boundary.tgt ++ List.ofFn Y.boundary.tgt :=
  ⟨rfl, List.ofFn_fin_append _ _, List.ofFn_fin_append _ _⟩

/-- The product does not commute. -/
theorem exists_tensorObj_ne {a b : L} (h : a ≠ b) :
    ∃ X Y : OpenClosedChains K d L, tensorObj (R := K) X Y ≠ tensorObj (R := K) Y X :=
  ⟨⟨⟨0, 1, fun _ => a, fun _ => a⟩⟩, ⟨⟨0, 1, fun _ => b, fun _ => b⟩⟩, fun e => h <|
    Option.some.inj (congrArg (fun Z : OpenClosedChains K d L => (List.ofFn Z.boundary.src)[0]?) e)⟩

/-- Single surfaces between the boundaries of two objects, with sections of degree `e` of the power
of the determinant line. -/
abbrev Surfaces (X Y : OpenClosedChains K d L) (e : ℤ) : Type _ :=
  TwistedSimplex (det K d X.boundary Y.boundary) 0 e

/-- The union of two surfaces. -/
theorem tensorHom_surface {x : Surfaces X X' e} {y : Surfaces Y Y' e'}
    {z : Surfaces (tensorObj (R := K) X Y) (tensorObj (R := K) X' Y') (e + e')}
    (h : IsUnion x y z) : tensorHom (R := K) (surface x) (surface y) = surface z :=
  union_surfaceChain h

/-- The section over the union is the image of the tensor product of the sections under the natural
isomorphism of determinant lines. -/
theorem tensorHom_surface_of_isUnionIso {x : Surfaces X X' e} {y : Surfaces Y Y' e'}
    {z : Surfaces (tensorObj (R := K) X Y) (tensorObj (R := K) X' Y') (e + e')} {i j φ}
    (h : OpenClosedFamily.IsUnion x.1 y.1 z.1 i j) (hφ : IsUnionIso h φ)
    (hz : φ (sectionLine x ⊗ₜ sectionLine y) = sectionLine z) :
    tensorHom (R := K) (surface x) (surface y) = surface z :=
  tensorHom_surface ⟨i, j, φ, h, hφ, hz⟩

/-- The union of open surfaces is the one in the category of chains on their moduli spaces. -/
theorem tensorHom_openInclusion_map {X X' Y Y' : ModuliChains K d L} (f : X ⟶ X') (g : Y ⟶ Y') :
    tensorHom (R := K) ((openInclusion K d L).map f) ((openInclusion K d L).map g) =
      (openInclusion K d L).map (tensorHom (R := K) f g) :=
  ofOpenMap_tensorHom f g

/-- A map of D-branes gives a symmetric monoidal functor. -/
theorem exists_monoidal_mapBranes {L' : Type u} (f : L → L') :
    ∃ F : DGSymmetricMonoidalFunctor K (OpenClosedChains K d L) (OpenClosedChains K d L'),
      F.toFunctor = mapBranes f ∧ ∀ X Y, IsIso (F.μ X Y) :=
  ⟨mapBranesMonoidal f, rfl, fun X Y => inferInstanceAs (IsIso (branesUnion f X Y).hom)⟩

/-- The braiding consists of strips and annuli that exchange the boundaries. -/
theorem surface_eq_braiding
    {x : TwistedSimplex (det K d (X.boundary.union Y.boundary) (Y.boundary.union X.boundary)) 0 0}
    (h : IsThin (.swap X.boundary Y.boundary) x) :
    surface (X := tensorObj (R := K) X Y) (Y := tensorObj (R := K) Y X) x =
      (braiding (R := K) X Y).hom :=
  chain.injective ((surfaceChain_eq_thin h).trans (chain_braiding X Y).symm)

/-- The braiding of an object with itself is not the identity. -/
theorem braiding_hom_ne_id (h : X.boundary.numClosed ≠ 0 ∨ X.boundary.numOpen ≠ 0) :
    (braiding (R := K) X X).hom ≠ 𝟙 (tensorObj (R := K) X X) := fun he => by
  have h1 : BoundaryIso.swap X.boundary X.boundary = .refl (X.boundary.union X.boundary) :=
    thin_injective ((chain_braiding X X).symm.trans (congrArg chain he))
  rcases h with h | h
  · have h0 := BoundaryIso.swap_closed_val (α := X.boundary) (β := X.boundary)
      ⟨0, Nat.add_pos_left (Nat.pos_of_ne_zero h) _⟩
    rw [h1, if_pos (Nat.pos_of_ne_zero h)] at h0
    exact h h0.symm
  · have h0 := BoundaryIso.swap_intervals_val (α := X.boundary) (β := X.boundary)
      ⟨0, Nat.add_pos_left (Nat.pos_of_ne_zero h) _⟩
    rw [h1, if_pos (Nat.pos_of_ne_zero h)] at h0
    exact h h0.symm

section Permutations

open BoundaryPermutations Equiv

variable {Z : OpenClosedChains K d L} {a b c : Fin n → OpenClosedChains K d L} {σ τ : Perm (Fin n)}

/-- Strips and annuli glue to strips and annuli. -/
theorem thinIso_trans (e : BoundaryIso X.boundary Y.boundary)
    (f : BoundaryIso Y.boundary Z.boundary) : thinIso e ≪≫ thinIso f = thinIso (e.trans f) :=
  Iso.ext (chain.injective ((chain_comp _ _).trans ((congrArg₂ (fun g f => comp K d _ _ _ g f)
    (chain_thinIso f) (chain_thinIso e)).trans
      ((thin_comp_thin e f).trans (chain_thinIso (e.trans f)).symm))))

/-- Strips and annuli side by side. -/
theorem tensorHom_thinIso (e : BoundaryIso X.boundary X'.boundary)
    (f : BoundaryIso Y.boundary Y'.boundary) :
    tensorHom (R := K) (thinIso e).hom (thinIso f).hom =
      (thinIso (X := tensorObj (R := K) X Y) (Y := tensorObj (R := K) X' Y') (e.union f)).hom :=
  chain.injective ((chain_tensorHom _ _).trans ((congrArg₂
    (fun f g => union K d _ _ _ _ f g) (chain_thinIso e) (chain_thinIso f)).trans
      ((union_thin e f).trans (chain_thinIso (e.union f)).symm)))

/-- The product `a 0 ⊗ (a 1 ⊗ ⋯)` of `n` objects. -/
def prod (a : Fin n → OpenClosedChains K d L) : OpenClosedChains K d L :=
  ⟨BoundaryPermutations.union fun i => (a i).boundary⟩

theorem prod_succ (a : Fin (n + 1) → OpenClosedChains K d L) :
    prod a = tensorObj (R := K) (a 0) (prod fun i => a i.succ) :=
  rfl

/-- The isomorphism that puts the factors of a product in another order. -/
def permutation (σ : Perm (Fin n)) (h : ∀ i, b i = a (σ i)) : prod b ≅ prod a :=
  thinIso (reorder (σ := σ) fun i => congrArg boundary (h i))

/-- The isomorphisms that permute the factors compose as in the symmetric group. -/
theorem permutation_trans (h : ∀ i, b i = a (σ i)) (h' : ∀ i, c i = b (τ i))
    (h'' : ∀ i, c i = a ((σ * τ) i)) :
    permutation τ h' ≪≫ permutation σ h = permutation (σ * τ) h'' :=
  (thinIso_trans _ _).trans (congrArg thinIso (reorder_trans _ _ _))

/-- A permutation that keeps the first factor. -/
theorem permutation_cons (X : OpenClosedChains K d L) (h : ∀ i, b i = a (σ i))
    (h' : ∀ i, (Fin.cons X b : Fin (n + 1) → OpenClosedChains K d L) i =
      (Fin.cons X a : Fin (n + 1) → OpenClosedChains K d L) (Perm.decomposeFin.symm (0, σ) i)) :
    (permutation (Perm.decomposeFin.symm (0, σ)) h').hom =
      tensorHom (R := K) (𝟙 X) (permutation σ h).hom := by
  have hX : (thinIso (.refl X.boundary)).hom = 𝟙 X := chain.injective (chain_thinIso _)
  have hb (i) : (b i).boundary = (a (σ i)).boundary := congrArg boundary (h i)
  rw [← hX, permutation, permutation, reorder_eq_union (σ := σ) (fun i => by simp)
    (Perm.decomposeFin_symm_apply_zero 0 σ) hb _ (.refl X.boundary) (fun _ => rfl) fun _ => rfl]
  exact (tensorHom_thinIso (Y := prod b) (Y' := prod a) (.refl X.boundary) (reorder hb)).symm

/-- The exchange of the first two factors is the braiding. -/
theorem permutation_swap (X Y : OpenClosedChains K d L)
    (h : ∀ i, (Fin.cons X (Fin.cons Y a) : Fin (n + 2) → OpenClosedChains K d L) i =
      (Fin.cons Y (Fin.cons X a) : Fin (n + 2) → OpenClosedChains K d L) (swap 0 1 i)) :
    (associator (R := K) X Y (prod a)).hom ≫ (permutation (swap 0 1) h).hom =
      tensorHom (R := K) (braiding (R := K) X Y).hom (𝟙 (prod a)) ≫
        (associator (R := K) Y X (prod a)).hom := by
  have ha : (thinIso (.refl (prod a).boundary)).hom = 𝟙 (prod a) :=
    chain.injective (chain_thinIso _)
  let b : Fin (n + 2) → OpenClosedChains K d L := Fin.cons X (Fin.cons Y a)
  let c : Fin (n + 2) → OpenClosedChains K d L := Fin.cons Y (Fin.cons X a)
  have hb (i) : (b i).boundary = (c (swap 0 1 i)).boundary := congrArg _ (h i)
  have h0 := tensorHom_thinIso (X := tensorObj (R := K) X Y) (X' := tensorObj (R := K) Y X)
    (.swap X.boundary Y.boundary) (.refl (prod a).boundary)
  have h1 := thinIso_trans (K := K) (d := d)
    (X := tensorObj (R := K) (tensorObj (R := K) X Y) (prod a))
    (Y := tensorObj (R := K) (tensorObj (R := K) Y X) (prod a))
    (Z := tensorObj (R := K) Y (tensorObj (R := K) X (prod a)))
    ((BoundaryIso.swap X.boundary Y.boundary).union (.refl _))
    (.assoc Y.boundary X.boundary (prod a).boundary)
  have h2 := thinIso_trans (K := K) (d := d)
    (X := tensorObj (R := K) (tensorObj (R := K) X Y) (prod a)) (Y := prod b) (Z := prod c)
    (.assoc X.boundary Y.boundary (prod a).boundary)
    (reorder (b := fun i => (b i).boundary) (a := fun i => (c i).boundary) hb)
  rw [ha] at h0
  refine (congrArg Iso.hom h2).trans (Eq.trans ?_
    ((congrArg Iso.hom h1).symm.trans (congrArg (· ≫ _) h0.symm)))
  exact congrArg (fun e => (thinIso e).hom) (BoundaryIso.ext_apply
    (fun k => (renumber_swap true hb _).trans (swap_union_closed_val _ _ _ k).symm)
    fun k => (renumber_swap false hb _).trans (swap_union_intervals_val _ _ _ k).symm)

end Permutations

/-- One circle. -/
abbrev circle (K : Type u) (d : ℤ) (L : Type u) : OpenClosedChains K d L :=
  ⟨⟨1, 0, Fin.elim0, Fin.elim0⟩⟩

/-- One interval between two copies of a D-brane. -/
abbrev interval (K : Type u) (d : ℤ) (b : L) : OpenClosedChains K d L :=
  ⟨⟨0, 1, fun _ => b, fun _ => b⟩⟩

/-- The empty boundary type. -/
abbrev empty (K : Type u) (d : ℤ) (L : Type u) : OpenClosedChains K d L :=
  ⟨(OpenBoundary.empty L).1⟩

/-- The disc whose boundary is a circle has degree `d`.  With odd powers of the determinant lines,
the exchange of two of them changes the sign. -/
theorem exists_disc : ∃ f : circle K d L ⟶ empty K d L,
    (∀ c, ChainDGCategory.d (R := K) (circle K d L) (empty K d L) c ≠ f) ∧
      tensorHom (R := K) f f =
        d.negOnePow •
          ((braiding (R := K) (circle K d L) (circle K d L)).hom ≫ tensorHom (R := K) f f) := by
  have : SimplyConnectedSpace (CircleDisc.family L 0).carrier :=
    inferInstanceAs (SimplyConnectedSpace CircleDisc.disc)
  have : IsEmpty (Fin (empty K d L).boundary.numClosed ⊕ Fin (empty K d L).boundary.numOpen) :=
    inferInstanceAs (IsEmpty (Fin 0 ⊕ Fin 0))
  obtain ⟨o, ho⟩ := exists_boundary_ne_of_simplyConnected K d (α := (circle K d L).boundary)
    (β := (empty K d L).boundary) (CircleDisc.family L 0)
  let x : TwistedSimplex (det K d (circle K d L).boundary (empty K d L).boundary) 0 _ :=
    ofOriented ⟨CircleDisc.family L 0, o⟩
  have hf : surface x ∈ homDeg (R := K) (circle K d L) (empty K d L) d := by
    have h : ((0 : ℕ) : ℤ) + d * (CircleDisc.family L 0).degree = d := by
      have : SimplyConnectedSpace (ExtendedSimplex 0 × (CircleDisc.family L 0).carrier) :=
        SimplyConnectedSpace.prod
      obtain ⟨h0, h1⟩ :=
        finrank_zero_of_simplyConnected (ExtendedSimplex 0 × (CircleDisc.family L 0).carrier)
      rw [OpenClosedFamily.degree, h0, finrank_zero_of_subsingleton]
      simp
    exact (congrArg (fun m => surfaceChain x ∈ SurfaceChains.ofDegree (det K d _ _) m) h).mp
      (SurfaceChains.surfaceChain_mem x)
  refine ⟨surface x, ho, ?_⟩
  have h := braiding_naturality (R := K) hf hf
  have hb : (braiding (R := K) (empty K d L) (empty K d L)).hom = 𝟙 _ :=
    StrictUnitalDGSymmetricMonoidalCategory.braiding_unit (R := K) (empty K d L)
  rwa [hb, Category.comp_id, Int.negOnePow_mul_self] at h

/-- An annulus from a circle to an interval has degree `-d`.  With odd powers of the determinant
lines, the exchange of two of them changes the sign. -/
theorem exists_annulus (b : L) : ∃ f : circle K d L ⟶ interval K d b,
    f ∈ homDeg (R := K) (circle K d L) (interval K d b) (-d) ∧
      tensorHom (R := K) f f ≫ (braiding (R := K) (interval K d b) (interval K d b)).hom =
        d.negOnePow •
          ((braiding (R := K) (circle K d L) (circle K d L)).hom ≫ tensorHom (R := K) f f) ∧
      (Even d → ∀ c, ChainDGCategory.d (R := K) _ _ c ≠ tensorHom (R := K) f f) := by
  let I : OpenBoundary L := ⟨(interval K d b).boundary, rfl⟩
  obtain ⟨A, g, hA⟩ := CircleCapping.exists_isCapping (α := (circle K d L).boundary) (β := I)
    (Equiv.sumEmpty (Fin 1) (Fin 0)) (fun _ => rfl) (fun k => k.elim0) fun k => k.elim0
  obtain ⟨o⟩ := nonempty_orientation A
  let x : TwistedSimplex (det K d (circle K d L).boundary (interval K d b).boundary) 0 _ :=
    ofOriented ⟨A, o⟩
  have hf : surface x ∈ homDeg (R := K) (circle K d L) (interval K d b) (-d) := by
    have h : ((0 : ℕ) : ℤ) + d * A.degree = -d := by
      rw [hA.degree_eq]
      simp
    exact (congrArg (fun m => surfaceChain x ∈ SurfaceChains.ofDegree (det K d _ _) m) h).mp
      (SurfaceChains.surfaceChain_mem x)
  refine ⟨surface x, hf, ?_, fun hd c hc => ?_⟩
  · have h := braiding_naturality (R := K) hf hf
    rwa [neg_mul_neg, Int.negOnePow_mul_self] at h
  · obtain ⟨z, hz⟩ := (isCompatible_isUnion _ _ _ _).1 x x
    obtain ⟨o', h, -⟩ := (isCompatible_isUnion _ _ _ _).2 hz (line_ofOriented _) (line_ofOriented _)
    refine boundary_ne_surfaceChain_of_even hd h (by simp) (chain c) ?_
    exact (congrArg chain (hc.trans (tensorHom_surface (Y := circle K d L) hz)))

end FurtherNotions.OpenClosedModuli.OpenClosedUnionSanity

end
