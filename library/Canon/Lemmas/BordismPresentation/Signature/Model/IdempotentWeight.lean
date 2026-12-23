/-
Idempotent 2-cells over the identity of a connected 1-cell have weight zero.
-/
import Canon.Lemmas.BordismPresentation.Signature.Model.BallEnds
import Canon.Lemmas.BordismPresentation.Signature.Model.GoodWeights
import Canon.Lemmas.BordismPresentation.Signature.Determined
import Canon.Lemmas.BordismPresentation.Signature.Reached
import Canon.Lemmas.BordismPresentation.Signature.Weight
import Canon.Lemmas.BordismPresentation.Signature.Parts

/-!
# Idempotent cells

The closed-up 3-manifold of a 2-cell over the cylinder of a 1-cell with a connected bounding
manifold and a nonempty bounding surface at an end is connected.  So such a cell has one signature
weight, which doubles when the cell, good at its target, is composed with itself: an idempotent
one has weight zero.

## Main results

* `BordismPresentation.Signature.preconnectedSpace_bounding_of_bordismClass_eq_id`.
* `BordismPresentation.Signature.hasZeroSignature_of_idempotent`.
-/

open scoped Manifold ContDiff
open Set Function TopologicalSpace CategoryTheory Bicategory
open BordismB BordismB.CSig Bordism

noncomputable section

namespace BordismPresentation.Signature

/-- A space with the extension property is preconnected. -/
theorem preconnectedSpace_of_tietzeExtension (Y : Type) [TopologicalSpace Y]
    [TietzeExtension.{0, 0} Y] : PreconnectedSpace Y := by
  refine ⟨isPreconnected_of_forall_pair fun a _ b _ => ?_⟩
  obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq (X := ℝ) (s := {0, 1})
    (Set.toFinite _).isClosed
    (⟨fun p => if p.1 = 0 then a else b, continuous_of_discreteTopology⟩ :
      C(({0, 1} : Set ℝ), Y))
  refine ⟨range g, subset_univ _, ⟨0, ?_⟩, ⟨1, ?_⟩, isPreconnected_range g.continuous⟩
  · simpa using DFunLike.congr_fun hg ⟨0, mem_insert _ _⟩
  · simpa using DFunLike.congr_fun hg ⟨1, mem_insert_of_mem _ rfl⟩

variable {A B : Obj}

/-- The bounding 4-manifold over the cylinder of a 1-cell with connected bounding manifold is
connected. -/
theorem preconnectedSpace_bounding_of_bordismClass_eq_id {f : CSig.Hom A B}
    [PreconnectedSpace f.bounding.carrier] [Nonempty A.bounding.carrier] (x : TwoHom f f)
    (hx : (TwoClass.mk x).bordismClass = TwoBordism.Class.id f.bordism) :
    PreconnectedSpace x.bounding.carrier := by
  have hr : IsReached x.bordism :=
    ((TwoBordism.Class.mk_eq_mk_iff.1 hx.symm).isReached
      (TwoBordism.isReached_cylinder f.bordism))
  obtain ⟨hsrc, htgt, -, -⟩ := x.incl_faces
  obtain ⟨⟨cS, cIn, cX, -, cT⟩, -⟩ := x.continuous_incl_and_cover
  obtain ⟨a⟩ := ‹Nonempty A.bounding.carrier›
  let w₀ := f.boundaryIncl (f.inclIn a)
  have hS : ∀ w, x.inclSource w ∈ connectedComponent (x.inclSource w₀) := fun w =>
    (isPreconnected_range cS).subset_connectedComponent (mem_range_self _) (mem_range_self _)
  have hST : x.inclTarget w₀ ∈ connectedComponent (x.inclSource w₀) := by
    have hl : IsPreconnected (range fun u : Icc (0 : ℝ) 1 => x.inclIn (u, a)) :=
      isPreconnected_range (cIn.comp (Continuous.prodMk_left _))
    exact hl.subset_connectedComponent ⟨_, (x.isClosedUp.faces.1.1 a).symm⟩
      ⟨_, (x.isClosedUp.faces.2.1.1 a).symm⟩
  have hT : ∀ w, x.inclTarget w ∈ connectedComponent (x.inclSource w₀) := fun w =>
    mem_connectedComponent_trans
      ((isPreconnected_range cT).subset_connectedComponent (mem_range_self w₀) (mem_range_self w))
      hST
  have hX : ∀ p, x.inclBordism p ∈ connectedComponent (x.inclSource w₀) := fun p => by
    obtain ⟨q, hq, hqp⟩ := (TwoBordism.isReached_iff _).1 hr p
    have h : x.inclBordism q ∈ connectedComponent (x.inclSource w₀) := by
      rcases hq with ⟨s, rfl⟩ | ⟨s, rfl⟩
      · exact (hsrc s).symm ▸ hS _
      · exact (htgt s).symm ▸ hT _
    have h' : x.inclBordism q ∈ connectedComponent (x.inclBordism p) :=
      cX.image_connectedComponent_subset p ⟨q, hqp, rfl⟩
    rw [connectedComponent_eq h, ← connectedComponent_eq h']
    exact mem_connectedComponent
  have hW : ∀ w, x.boundaryIncl (x.inclSource w₀) ∈ connectedComponent w := fun w => by
    obtain ⟨p, hp⟩ := x.exists_boundaryIncl_inclBordism_mem w
    have h : x.boundaryIncl (x.inclBordism p) ∈
        connectedComponent (x.boundaryIncl (x.inclSource w₀)) :=
      mem_connectedComponent_map
        (x.bounding.isLocalDiffeomorph_collar.contMDiff.continuous.comp (by fun_prop)) (hX p)
    rw [connectedComponent_eq hp, ← connectedComponent_eq h]
    exact mem_connectedComponent
  refine ⟨isPreconnected_of_forall (x.boundaryIncl (x.inclSource w₀)) fun w _ =>
    ⟨connectedComponent w, subset_univ _, hW w, mem_connectedComponent,
      isPreconnected_connectedComponent⟩⟩

section Cells

variable {M : ComponentwiseSignatureBordismBicategory} {a b : M.toSymMonBicat.carrier}

/-- **An idempotent 2-cell over an identity has weight zero**, when it is good at its target and
the bounding manifolds are connected. -/
theorem hasZeroSignature_of_idempotent {f : a ⟶ b} [PreconnectedSpace (M.hom f).bounding.carrier]
    [Nonempty (M.obj a).bounding.carrier] {E : f ⟶ f} (hE : E ≫ E = E)
    (hid : (M.hom₂ E).bordismClass = TwoBordism.Class.id (M.hom f).bordism)
    (hgood : IsTargetGoodCell (B := M) E) : (M.hom₂ E).HasZeroSignature := by
  obtain ⟨x, y, z, hx, hy, hz, j₁, j₂, i₁, i₂, κ₁, κ₂, -, hg, -⟩ := M.bicategoryCells.isVComp E E
  rw [hE] at hz
  have hp : PreconnectedSpace z.bounding.carrier :=
    preconnectedSpace_bounding_of_bordismClass_eq_id z (hz.symm ▸ hid)
  obtain ⟨s, hs⟩ := z.bounding.exists_isSignature_restrictOpens finrank_closedModel ⊤ isClosed_univ
  have hsum := isSignature_add_of_isTargetGood (hgood x hx) hg ⊤ isClosed_univ
    ((CSig.TwoClass.isSignature_iff_of_mk_eq_mk (hx.trans hz.symm)).2 hs)
    ((CSig.TwoClass.isSignature_iff_of_mk_eq_mk (hy.trans hz.symm)).2 hs)
  have h0 : s + s = s := z.bounding.isSignature_restrictOpens_unique ⊤ isClosed_univ hsum hs
  obtain rfl : s = 0 := by omega
  refine ⟨z, hz, fun U hU => ?_⟩
  rcases isClopen_iff.1 (⟨hU, U.2⟩ : IsClopen (U : Set z.bounding.carrier)) with h | h
  · obtain rfl : U = ⊥ := Opens.ext h
    obtain ⟨t, ht⟩ := z.bounding.exists_isSignature_restrictOpens finrank_closedModel ⊥ hU
    have h2 := z.bounding.isSignature_add hU hU (by simp) (T := ⊥) (by simp) ht ht
    have h3 : t + t = t := z.bounding.isSignature_restrictOpens_unique ⊥ hU h2 ht
    obtain rfl : t = 0 := by omega
    exact ht
  · obtain rfl : U = ⊤ := Opens.ext h
    exact hs

end Cells

end BordismPresentation.Signature
