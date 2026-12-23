/-
Banach spaces for operators on several pieces.
-/
import Canon.Lemmas.FloerApplications.Taubes.Signs.Chain
import Canon.Lemmas.FloerAnalysis.CR.FredholmLocalisation
import Canon.Lemmas.FloerAnalysis.CR.FredholmOperations
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.WeakSpaces

/-!
# Banach spaces for operators on several pieces

If linear maps are realised by operators between Banach spaces, their product is realised by the
product of the operators.

## Main definition

* `FarFloer.Taubes.pieceSpaces n W W'`: the products of the spaces.

## Main result

* `FarFloer.Taubes.realises_pieceSpaces`: the product of the operators.
-/

open FurtherProofs.InstantonKnot (WeakSpaces)
open Set

noncomputable section

namespace FarFloer.Taubes

variable {X Y E F E' F' : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F'] [NormedSpace ℝ F']
  {U : Submodule ℝ X} {V : Submodule ℝ Y} {n : ℕ}

variable (n) in
/-- The product of one space and `n` copies of another. -/
def pieceSpaces (W : WeakSpaces U E F) (W' : WeakSpaces V E' F') :
    WeakSpaces (pieceSpace n U V) (E × (Fin n → E')) (F × (Fin n → F')) where
  value :=
    { toFun := fun x => (W.value ⟨x.1.1, x.2.1⟩, fun k => W'.value ⟨x.1.2 k, x.2.2 k trivial⟩)
      map_add' := fun x y => Prod.ext (map_add W.value ⟨x.1.1, x.2.1⟩ ⟨y.1.1, y.2.1⟩) (funext
        fun k => map_add W'.value ⟨x.1.2 k, x.2.2 k trivial⟩ ⟨y.1.2 k, y.2.2 k trivial⟩)
      map_smul' := fun c x => Prod.ext (map_smul W.value c ⟨x.1.1, x.2.1⟩) (funext
        fun k => map_smul W'.value c ⟨x.1.2 k, x.2.2 k trivial⟩) }
  incl := W.incl.prodMap (.piMap fun _ => W'.incl)
  value_injective x y h := by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    exact Subtype.ext (Prod.ext (congrArg Subtype.val (W.value_injective h1))
      (funext fun k => congrArg Subtype.val (W'.value_injective (congrFun h2 k))))
  incl_injective := W.incl_injective.prodMap fun _ _ h =>
    funext fun k => W'.incl_injective (congrFun h k)
  denseRange_value := by
    refine (W.denseRange_value.prodMap (DenseRange.piMap fun _ : Fin n =>
      W'.denseRange_value)).mono ?_
    rintro _ ⟨⟨x, y⟩, rfl⟩
    exact ⟨⟨(x, fun k => y k), x.2, fun k _ => (y k).2⟩, rfl⟩

variable {W : WeakSpaces U E F} {W' : WeakSpaces V E' F'} {D : X → X} {D' : Fin n → Y → Y}
  {L : E →L[ℝ] F} {L' : Fin n → E' →L[ℝ] F'}

/-- **The product of the maps** is realised by the product of the operators. -/
theorem realises_pieceSpaces (h : W.Realises D L) (h' : ∀ k, W'.Realises (D' k) (L' k)) :
    (pieceSpaces n W W').Realises (fun x => (D x.1, fun k => D' k (x.2 k)))
      (L.prodMap (.piMap L')) where
  isLinearMap := ⟨fun x y => Prod.ext (h.isLinearMap.map_add ⟨x.1.1, x.2.1⟩ ⟨y.1.1, y.2.1⟩)
      (funext fun k => (h' k).isLinearMap.map_add ⟨x.1.2 k, x.2.2 k trivial⟩
        ⟨y.1.2 k, y.2.2 k trivial⟩),
    fun c x => Prod.ext (h.isLinearMap.map_smul c ⟨x.1.1, x.2.1⟩)
      (funext fun k => (h' k).isLinearMap.map_smul c ⟨x.1.2 k, x.2.2 k trivial⟩)⟩
  exists_weak u f huf := by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 huf
    obtain ⟨x, hx, hx'⟩ := h.exists_weak ⟨u.1.1, u.2.1⟩ ⟨f.1.1, f.2.1⟩ h1
    choose y hy hy' using fun k => (h' k).exists_weak ⟨u.1.2 k, u.2.2 k trivial⟩
      ⟨f.1.2 k, f.2.2 k trivial⟩ (congrFun h2 k)
    exact ⟨(x, y), Prod.ext hx (funext hy), Prod.ext hx' (funext hy')⟩
  exists_good x f hxf := by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hxf
    obtain ⟨u, hu, hu'⟩ := h.exists_good x.1 ⟨f.1.1, f.2.1⟩ h1
    choose w hw hw' using fun k => (h' k).exists_good (x.2 k) ⟨f.1.2 k, f.2.2 k trivial⟩
      (congrFun h2 k)
    exact ⟨⟨(u, fun k => w k), u.2, fun k _ => (w k).2⟩, Prod.ext hu (funext hw),
      Prod.ext hu' (funext hw')⟩

theorem isFredholm_pieces [CompleteSpace E] [CompleteSpace F] [CompleteSpace E'] [CompleteSpace F']
    (h : L.IsFredholm) (h' : ∀ k, (L' k).IsFredholm) : (L.prodMap (.piMap L')).IsFredholm :=
  (FloerAnalysis.isFredholm_prodMap h (FloerAnalysis.isFredholm_piMap L' h').1).1

end FarFloer.Taubes
