/-
The parts of closed manifolds and of bordisms on which a locally constant function has one value.
-/
import Canon.Bordism.Ends
import Canon.Lemmas.Bordism.BoundingRestrict
import Canon.Lemmas.Bordism.Components
import Canon.Lemmas.Manifold.LocalDiffeomorphCodRestrict
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Parts of manifolds and bordisms

A locally constant function cuts a closed oriented manifold, and a bordism, into open and closed
parts, one for each value.  The part of a bordism is a bordism between the parts of its ends,
with the collars restricted.

## Main definitions

* `FieldTheoryResults.RTDefect.manifoldPart M c r`: the points of `M` where `c` is `r`.
* `FieldTheoryResults.RTDefect.bordismPart W c hM hN r`: the points of `W` where `c` is `r`, as a bordism
  between the parts of the ends.
* `FieldTheoryResults.RTDefect.manifoldPartIncl`, `FieldTheoryResults.RTDefect.bordismPartIncl`: the inclusions.
-/

open scoped Manifold ContDiff Topology
open Set Function TopologicalSpace BordismB

noncomputable section

namespace FieldTheoryResults.RTDefect

variable {K : Type*} {m : ℕ}

/-- The fibre of a locally constant function, as an open subset. -/
def fiberOpens {X : Type*} [TopologicalSpace X] (c : LocallyConstant X K) (r : K) : Opens X :=
  ⟨c ⁻¹' {r}, c.isLocallyConstant.isOpen_fiber r⟩

/-- The fibre of a locally constant function is closed. -/
theorem isClosed_fiberOpens {X : Type*} [TopologicalSpace X] (c : LocallyConstant X K) (r : K) :
    IsClosed (fiberOpens c r : Set X) :=
  (c.isLocallyConstant.isClopen_fiber r).isClosed

/-- The part of a closed oriented manifold where `c` has the value `r`. -/
@[reducible]
def manifoldPart (M : ClosedOrientedManifold m) (c : LocallyConstant M.carrier K) (r : K) :
    ClosedOrientedManifold m :=
  M.restrictOpens (fiberOpens c r) (isClosed_fiberOpens c r)

/-- The inclusion of a part of a closed oriented manifold. -/
def manifoldPartIncl (M : ClosedOrientedManifold m) (c : LocallyConstant M.carrier K) (r : K) :
    C((manifoldPart M c r).carrier, M.carrier) :=
  ⟨Subtype.val, continuous_subtype_val⟩

/-- The inclusion of a part of a manifold preserves the orientations. -/
theorem preserves_manifoldPartIncl (M : ClosedOrientedManifold m)
    (c : LocallyConstant M.carrier K) (r : K) :
    (manifoldPart M c r).orientation.Preserves M.orientation (manifoldPartIncl M c r) :=
  M.orientation.restrictOpens_preserves _

section Collar

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A locally constant function is constant along the half lines of a continuous collar. -/
theorem apply_collar_eq {f : EuclideanHalfSpace 1 × X → Y} (hf : Continuous f)
    (c : LocallyConstant Y K) (t : EuclideanHalfSpace 1) (x : X) :
    c (f (t, x)) = c (f (Manifold.halfLineMk 0, x)) := by
  have hg : IsLocallyConstant fun s : ℝ => c (f (Manifold.halfLineMk s, x)) :=
    c.isLocallyConstant.comp_continuous
      (hf.comp (Manifold.continuous_halfLineMk.prodMk continuous_const))
  rw [← hg.apply_eq_of_preconnectedSpace (Manifold.halfLineCoord t) 0, Manifold.halfLineMk_coord]

end Collar

variable {M N : ClosedOrientedManifold m} (W : BordismB M N) (c : LocallyConstant W.carrier K)

/-- A locally constant function has along the incoming collar its values at the end. -/
theorem apply_inCollar_eq (p : EuclideanHalfSpace 1 × M.carrier) :
    c (W.inCollar p) = c (W.inEnd p.2) :=
  apply_collar_eq W.isLocalDiffeomorph_inCollar.contMDiff.continuous c p.1 p.2

/-- A locally constant function has along the outgoing collar its values at the end. -/
theorem apply_outCollar_eq (p : EuclideanHalfSpace 1 × N.carrier) :
    c (W.outCollar p) = c (W.outEnd p.2) :=
  apply_collar_eq W.isLocalDiffeomorph_outCollar.contMDiff.continuous c p.1 p.2

/-- A collar between parts, with values in a part, is a local diffeomorphism. -/
theorem isLocalDiffeomorph_partCollar {P : ClosedOrientedManifold m}
    {f : EuclideanHalfSpace 1 × P.carrier → W.carrier}
    (hf : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ f)
    (cP : LocallyConstant P.carrier K) (r : K) (hmem : ∀ p : EuclideanHalfSpace 1 × fiberOpens cP r,
      f (p.1, p.2) ∈ fiberOpens c r) :
    IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞
      fun p : EuclideanHalfSpace 1 × fiberOpens cP r =>
        (⟨f (p.1, p.2), hmem p⟩ : fiberOpens c r) :=
  Manifold.isLocalDiffeomorph_codRestrict_opens
    (fun p => (((Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph p.1).prodMap
      (Manifold.isLocalDiffeomorph_subtype_val (fiberOpens cP r) p.2)).comp _ _ (hf _)) _ hmem

/-- A collar between parts keeps an orientation that the collar keeps. -/
theorem preserves_partCollar {P : ClosedOrientedManifold m}
    {f : EuclideanHalfSpace 1 × P.carrier → W.carrier}
    (hf : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ f)
    {o : Manifold.Orientation (𝓡∂ (m + 1)) W.carrier}
    (ho : (BordismB.halfLine.prod P.orientation).Preserves o f)
    (cP : LocallyConstant P.carrier K) (r : K)
    (hmem : ∀ p : EuclideanHalfSpace 1 × fiberOpens cP r, f (p.1, p.2) ∈ fiberOpens c r) :
    (BordismB.halfLine.prod (P.orientation.restrictOpens (fiberOpens cP r))).Preserves
      (o.restrictOpens (fiberOpens c r))
      (fun p : EuclideanHalfSpace 1 × fiberOpens cP r =>
        (⟨f (p.1, p.2), hmem p⟩ : fiberOpens c r)) := by
  intro p
  have hd : MDifferentiable ((𝓡∂ 1).prod (𝓡 m)) ((𝓡∂ 1).prod (𝓡 m))
      (Prod.map id Subtype.val :
        EuclideanHalfSpace 1 × fiberOpens cP r → EuclideanHalfSpace 1 × P.carrier) :=
    mdifferentiable_id.prodMap ((contMDiff_subtype_val (n := 1)).mdifferentiable one_ne_zero)
  have h1 : (BordismB.halfLine.prod (P.orientation.restrictOpens (fiberOpens cP r))).PreservesAt
      o (f ∘ Prod.map id Subtype.val) p :=
    Manifold.Orientation.PreservesAt.comp (ho _)
      (Manifold.Orientation.Preserves.prodMap (fun t => BordismB.halfLine.preservesAt_id t)
        (P.orientation.restrictOpens_preserves (fiberOpens cP r)) mdifferentiable_id
        ((contMDiff_subtype_val (n := 1)).mdifferentiable one_ne_zero) p)
      (hf.contMDiff.mdifferentiable (by simp) _) (hd p)
  exact Manifold.Orientation.PreservesAt.of_comp_left (o.restrictOpens_preserves _ _) h1
    ((contMDiff_subtype_val (n := 1)).mdifferentiable one_ne_zero _)
    ((isLocalDiffeomorph_partCollar W c hf cP r hmem p).mdifferentiableAt (by simp))

variable {cM : LocallyConstant M.carrier K} {cN : LocallyConstant N.carrier K}
  (hM : ∀ x, c (W.inEnd x) = cM x) (hN : ∀ y, c (W.outEnd y) = cN y)

/-- The part of a bordism where `c` has the value `r`, between the parts of its ends. -/
@[reducible]
def bordismPart (r : K) : BordismB (manifoldPart M cM r) (manifoldPart N cN r) where
  carrier := fiberOpens c r
  compactSpace := isCompact_iff_compactSpace.1 (isClosed_fiberOpens c r).isCompact
  orientation := W.orientation.restrictOpens _
  inCollar p := ⟨W.inCollar (p.1, p.2.1),
    ((apply_inCollar_eq W c _).trans (hM _)).trans p.2.2⟩
  outCollar p := ⟨W.outCollar (p.1, p.2.1),
    ((apply_outCollar_eq W c _).trans (hN _)).trans p.2.2⟩
  isLocalDiffeomorph_inCollar :=
    isLocalDiffeomorph_partCollar W c W.isLocalDiffeomorph_inCollar cM r _
  injective_inCollar p q h := by
    have h' := W.injective_inCollar (congrArg Subtype.val h)
    exact Prod.ext (congrArg Prod.fst h' :) (Subtype.ext (congrArg Prod.snd h' :))
  preserves_inCollar :=
    preserves_partCollar W c W.isLocalDiffeomorph_inCollar W.preserves_inCollar cM r _
  isLocalDiffeomorph_outCollar :=
    isLocalDiffeomorph_partCollar W c W.isLocalDiffeomorph_outCollar cN r _
  injective_outCollar p q h := by
    have h' := W.injective_outCollar (congrArg Subtype.val h)
    exact Prod.ext (congrArg Prod.fst h' :) (Subtype.ext (congrArg Prod.snd h' :))
  reverses_outCollar :=
    preserves_partCollar W c W.isLocalDiffeomorph_outCollar (o := -W.orientation)
      W.reverses_outCollar cN r _
  disjoint_range := disjoint_left.2 fun _ ⟨p, hp⟩ ⟨q, hq⟩ =>
    disjoint_left.1 W.disjoint_range ⟨(p.1, p.2.1), congrArg Subtype.val hp⟩
      ⟨(q.1, q.2.1), congrArg Subtype.val hq⟩
  boundary_eq := by
    rw [ModelWithCorners.boundary_open, W.boundary_eq]
    ext w
    constructor
    · rintro (⟨p, hp, hpw⟩ | ⟨p, hp, hpw⟩)
      · refine Or.inl ⟨(p.1, ⟨p.2, ?_⟩), hp, Subtype.ext hpw⟩
        show cM p.2 = r
        rw [← hM, ← apply_inCollar_eq W c p, hpw]
        exact w.2
      · refine Or.inr ⟨(p.1, ⟨p.2, ?_⟩), hp, Subtype.ext hpw⟩
        show cN p.2 = r
        rw [← hN, ← apply_outCollar_eq W c p, hpw]
        exact w.2
    · rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
      · exact Or.inl ⟨(p.1, p.2.1), hp, rfl⟩
      · exact Or.inr ⟨(p.1, p.2.1), hp, rfl⟩

/-- The inclusion of a part of a bordism. -/
def bordismPartIncl (r : K) : C((bordismPart W c hM hN r).carrier, W.carrier) :=
  ⟨Subtype.val, continuous_subtype_val⟩

end FieldTheoryResults.RTDefect

end
