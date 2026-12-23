/-
The first two components of a standard surface.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Natural.Feet
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Natural.Genus

/-!
# The first two components

The first components of a standard surface are open and closed, and a diffeomorphism of standard
surfaces which sends a point of one first component to the other has equally many handles there;
the first two components are exchanged by a diffeomorphism.

## Main results

* `BordismPresentation.StandardPiece.eq_of_mem_first`: equal genera.
* `BordismPresentation.StandardPiece.exists_exchangeFirst`: the exchange.
* `BordismPresentation.StandardPiece.second_notMem_first`: the two components are apart.
-/

open scoped Manifold ContDiff
open Set CategoryTheory Bicategory BordismB

noncomputable section

universe w v u₁

namespace BordismPresentation.StandardPiece

open Generation Surgery StandardAction Componentwise

variable {φ₀ : anomalyFreeModularPresentation.{0}.Model (BordismBicat 1)}

/-- A point in the component of a point of the first surface is in the first surface. -/
theorem mem_first_of_mem_component {a : ℕ} {A : List ℕ}
    {w : (componentValue φ₀ a).carrier} {z : (standardSurface φ₀ (a :: A)).carrier}
    (h : inFirst (componentValue φ₀ a) (closedValue φ₀ A) w ∈ connectedComponent z) :
    z ∈ range (inFirst (componentValue φ₀ a) (closedValue φ₀ A)) :=
  (isClopen_range_inFirst _ _).connectedComponent_subset (mem_range_self w)
    (mem_connectedComponent_symm h)

/-- The second component is apart from the first. -/
theorem second_notMem_first {a b : ℕ} {A : List ℕ} (w : (componentValue φ₀ b).carrier) :
    surfaceEquiv (closedValue φ₀ (a :: b :: A)) (glueR (componentValue φ₀ a)
        (closedValue φ₀ (b :: A)) (glueL (componentValue φ₀ b) (closedValue φ₀ A) w)) ∉
      range (inFirst (componentValue φ₀ a) (closedValue φ₀ (b :: A))) := fun ⟨v, hv⟩ =>
  glueL_ne_glueR _ _ v _ ((surfaceEquiv _).injective hv)

/-- The first two components are apart. -/
theorem second_notMem_component {a b : ℕ} {A : List ℕ} (v : (componentValue φ₀ a).carrier)
    (w : (componentValue φ₀ b).carrier) :
    surfaceEquiv (closedValue φ₀ (a :: b :: A)) (glueR (componentValue φ₀ a)
        (closedValue φ₀ (b :: A)) (glueL (componentValue φ₀ b) (closedValue φ₀ A) w)) ∉
      connectedComponent (inFirst (componentValue φ₀ a) (closedValue φ₀ (b :: A)) v) := fun h =>
  second_notMem_first w ((isClopen_range_inFirst _ _).connectedComponent_subset
    (mem_range_self v) h)

variable (hty : ∀ h,
  Surface.IsOfType (valueBordism φ₀.obj φ₀.hom (closedComponentSentence h)).carrier h 0 0)

include hty in
/-- **Equal genera.**  A diffeomorphism which sends a point of the first component into the
component of one of the other first component has one genus there. -/
theorem eq_of_mem_first {a b : ℕ} {A B : List ℕ}
    (f : (standardSurface φ₀ (a :: A)).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
      (standardSurface φ₀ (b :: B)).carrier)
    (hf : (standardSurface φ₀ (a :: A)).orientation.Preserves
      (standardSurface φ₀ (b :: B)).orientation f)
    {w : (componentValue φ₀ a).carrier} {v : (componentValue φ₀ b).carrier}
    (h : inFirst (componentValue φ₀ b) (closedValue φ₀ B) v ∈
      connectedComponent (f (inFirst (componentValue φ₀ a) (closedValue φ₀ A) w))) : a = b := by
  have : PreconnectedSpace (componentValue φ₀ a).carrier :=
    (hty a).connectedSpace.toPreconnectedSpace
  have : PreconnectedSpace (componentValue φ₀ b).carrier :=
    (hty b).connectedSpace.toPreconnectedSpace
  obtain ⟨v', hv'⟩ := mem_first_of_mem_component h
  have h₀ : collarDiffeo f hf (glueL (componentValue φ₀ a) (closedValue φ₀ A) w) =
      glueL (componentValue φ₀ b) (closedValue φ₀ B) v' :=
    (congrArg (surfaceEquiv _).symm hv'.symm).trans ((surfaceEquiv _).symm_apply_apply _)
  obtain ⟨hl, hr⟩ := mem_range_of_preconnected (S := componentValue φ₀ a)
    (T := componentValue φ₀ b) (collarDiffeo f hf) h₀
  obtain ⟨p, -, -⟩ := exists_eq_glueDiffeo (S := componentValue φ₀ a)
    (T := componentValue φ₀ b) (collarDiffeo f hf) hl hr
  exact ((hty a).of_homeomorph p.toDiffeomorph.toHomeomorph).genus_unique (hty b)

/-- **The first two components exchanged.** -/
theorem exists_exchangeFirst {N : SymMonBicat.{w, v, u₁}}
    (φ : anomalyFreeModularPresentation.{0}.Model N) (a b : ℕ) (A : List ℕ) :
    ∃ (q : (standardSurface φ₀ (b :: a :: A)).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
        (standardSurface φ₀ (a :: b :: A)).carrier)
      (_ : (standardSurface φ₀ (b :: a :: A)).orientation.Preserves
        (standardSurface φ₀ (a :: b :: A)).orientation q),
      ∀ v, q (inFirst (componentValue φ₀ b) (closedValue φ₀ (a :: A)) v) =
        surfaceEquiv (closedValue φ₀ (a :: b :: A)) (glueR (componentValue φ₀ a)
          (closedValue φ₀ (b :: A)) (glueL (componentValue φ₀ b) (closedValue φ₀ A) v)) := by
  obtain ⟨q, -, hp⟩ := exists_isLifted_ins φ₀ φ
    (Ins.skip (c := a) .head : Ins b (a :: A) (a :: b :: A))
  refine ⟨surfaceDiffeo q, preserves_surfaceDiffeo q, fun v => ?_⟩
  show surfaceEquiv _ (q ((surfaceEquiv _).symm (surfaceEquiv _ _))) = _
  exact congrArg (surfaceEquiv _)
    ((congrArg q ((surfaceEquiv _).symm_apply_apply _)).trans (hp v))

end BordismPresentation.StandardPiece
