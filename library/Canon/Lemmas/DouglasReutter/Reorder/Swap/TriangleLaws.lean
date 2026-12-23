/-
Simplicity and dimension of the exchanged 1-morphism of a triangle.
-/
import Canon.Lemmas.Bicategory.Presemisimple.HomDimUniform
import Canon.Lemmas.Bicategory.Presemisimple.ScalarEnd
import Canon.Lemmas.Bicategory.Semistrict.TraceNondegenerate
import Canon.Lemmas.DouglasReutter.Dimension.Dual
import Canon.Lemmas.DouglasReutter.Moves.Balance
import Canon.Lemmas.DouglasReutter.Reorder.Swap.Tetrahedron

/-!
# Laws of the exchanged triangle

The chosen adjoint of a simple 1-morphism is simple, and of the same dimension when the traces
are 2-spherical.  As bending by the fold of `A#` is an equivalence, linear on 2-morphisms and
keeping back traces, the exchange of the two lowest vertices of a triangle is a bijection between
the isomorphism classes of simple 1-morphisms and keeps dimensions.

## Main results

* `DouglasReutter.Reorder.simple_dual`: adjoints of simple 1-morphisms.
* `DouglasReutter.Reorder.simple_swapTri`, `dim_swapTri`, `nonempty_iso_swapTri_iff`,
  `exists_swapIso`: the exchange.
-/

namespace DouglasReutter.Reorder

open CategoryTheory Bicategory SemistrictMonoidal Limits

universe w' w v u

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] {M : SemistrictMonoidal B}
  {P : M.PlanarPivotal} (S : Pivotal P) [∀ a b : B, Preadditive (a ⟶ b)] {k : Type w'} [Field k]
  [∀ a b : B, Linear k (a ⟶ b)] [IsAlgClosed k] (h : M.IsPrefusion k)

include h in
/-- The chosen adjoint of a simple 1-morphism is simple. -/
theorem simple_dual {a b : B} (f : a ⟶ b) [Simple f] : Simple (P.dual f) := by
  have := h.locallyLinear
  have := h.isPresemisimple.isLocallySemisimple
  have := (h.isFiniteSemisimpleCategory b a).toIsSemisimpleCategory
  have hf : ¬IsZero f := fun hz => id_nonzero f (hz.eq_of_src _ _)
  refine IsPresemisimple.simple_of_end_scalar k ((P.adj f).not_isZero_right hf) fun φ => ?_
  obtain ⟨c, hc⟩ := h.exists_eq_smul_id f ((conjugateEquiv (P.adj f) (P.adj f)).symm φ)
  refine ⟨c, ?_⟩
  rw [Equiv.symm_apply_eq] at hc
  rw [hc, conjugateEquiv_map_smul, Bicategory.conjugateEquiv_id]

omit [IsAlgClosed k] in
/-- Bending by the fold of `A#` is additive. -/
theorem additive_swapBend (h : M.IsPrefusion k) (A X Y : B) : (swapBend S A X Y).Additive :=
  have := h.locallyLinear
  ⟨fun {_ _ α β} => (congrArg (· ▷ swapFold S A X) (h.tensorLeft_map_add _ α β)).trans
    (LocallyLinear.add_whiskerRight (k := k) _ _ _)⟩

variable {A X Y : B}

include h in
/-- **The exchanged 1-morphism of a simple triangle is simple.** -/
theorem simple_swapTri (t : M.tensorObj A X ⟶ Y) [Simple t] : Simple (swapTri S t) := by
  have := isEquivalence_swapBend S (A := A) (X := X) (Y := Y)
  have := additive_swapBend S h A X Y
  have := simple_dual (P := P) h t
  exact simple_obj (swapBend S A X Y) (P.dual t)

/-- **The exchange keeps dimensions.** -/
theorem dim_swapTri (hS : S.IsSpherical) (t : M.tensorObj A X ⟶ Y) :
    h.dim S (swapTri S t) = h.dim S t :=
  (congrArg h.endUnitEquiv ((congrArg S.backTrace ((swapBend S A X Y).map_id _).symm).trans
    (backTrace_swapBend S hS _))).trans (Moves.dim_dual h S t)

omit [∀ a b : B, Preadditive (a ⟶ b)] [IsAlgClosed k] in
/-- Chosen adjoints of isomorphic 1-morphisms are isomorphic. -/
def dualIso {a b : B} {f g : a ⟶ b} (e : f ≅ g) : P.dual f ≅ P.dual g :=
  conjugateIsoEquiv (P.adj f) (P.adj g) e.symm

omit [∀ a b : B, Preadditive (a ⟶ b)] in
/-- Exchanged 1-morphisms are isomorphic exactly when the old ones are. -/
theorem nonempty_iso_swapTri_iff (t t' : M.tensorObj A X ⟶ Y) :
    Nonempty (swapTri S t ≅ swapTri S t') ↔ Nonempty (t ≅ t') := by
  have := isEquivalence_swapBend S (A := A) (X := X) (Y := Y)
  refine ⟨fun ⟨e⟩ => ?_, fun ⟨e⟩ => ⟨(swapBend S A X Y).mapIso (dualIso e)⟩⟩
  exact ⟨eqToIso (P.dual_dual t).symm ≪≫ dualIso ((swapBend S A X Y).preimageIso e) ≪≫
    eqToIso (P.dual_dual t')⟩

omit [∀ a b : B, Preadditive (a ⟶ b)] in
/-- Every 1-morphism of the exchanged triangle is an exchanged one. -/
theorem exists_swapIso (g : M.tensorObj (S.dualObj A) Y ⟶ X) :
    ∃ t : M.tensorObj A X ⟶ Y, Nonempty (SwapIso S t g) := by
  have := isEquivalence_swapBend S (A := A) (X := X) (Y := Y)
  exact ⟨P.dual ((swapBend S A X Y).objPreimage g),
    ⟨((swapBend S A X Y).objObjPreimageIso g).symm ≪≫
      eqToIso (congrArg (swapBend S A X Y).obj (P.dual_dual _)).symm⟩⟩

include h in
/-- A 1-morphism whose exchange is simple is simple. -/
theorem simple_of_swapIso {t : M.tensorObj A X ⟶ Y} {g : M.tensorObj (S.dualObj A) Y ⟶ X}
    (c : SwapIso S t g) [Simple g] : Simple t := by
  have := isEquivalence_swapBend S (A := A) (X := X) (Y := Y)
  have := additive_swapBend S h A X Y
  have : Simple (swapTri S t) := Simple.of_iso c.symm
  have := (simple_obj_iff (swapBend S A X Y) (P.dual t)).1 this
  have := simple_dual (P := P) h (P.dual t)
  exact Simple.of_iso (eqToIso (P.dual_dual t).symm)

end DouglasReutter.Reorder
