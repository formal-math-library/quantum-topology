/-
A ring of operators in which the diagrams of a presented 2-category can be computed with.
-/
import Canon.Bicategory.Presented.Diagram
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.LinearAlgebra.Pi

/-!
# Computing with diagrams by operators

Fix a presentation of a linear 2-category (`PresentedBicategory.Hom₂`) and a source object `a`.
The 2-morphisms with source `a` between all pairs of words form one module
`PresentedBicategory.Fam`, the families `f` with `f w z : Hom₂ a w z`. Every layer acts on this
module by vertical composition: `PresentedBicategory.layerOp a l` sends `f` to the family whose
entry at `(w, z)` is the class of `l` from `w`, followed by the entry of `f` at the word where
`l` ends. This extends to a homomorphism of algebras `PresentedBicategory.rep` from the free
algebra on the layers to the linear endomorphisms of `Fam`.

* `PresentedBicategory.rep_apply_of_mem_cells`: a span of diagrams from `x` to `y` acts on the
  entries at `x` by composition with its class.
* `PresentedBicategory.mem_ideal_iff_wordProj_rep`: a span of diagrams from `x` to `y` is a
  relation exactly when its operator vanishes on the entries at `x`.
* `PresentedBicategory.layerOp_exch`: the interchange law for two layers side by side, as an
  equality of operators.

In this way an equality of 2-morphisms becomes an equality between composites of operators
applied to an arbitrary family, which can be rewritten in place, with no bookkeeping of
associativity, sources or targets.
-/

universe u₁ u₂ u₃ u₄

namespace PresentedBicategory

variable {X : Type u₁} {L : Type u₂} {G : Type u₃}

namespace Hom₂

variable {k : Type u₄} [CommRing k] {act : L → X → X} {reg : G → X} {dom cod : G → List L}
  {R : X → List L → List L → Set (PreCell k L G)} {a : X} {x y z : List L}

/-- Composing zero with a 2-morphism gives zero. -/
theorem zero_comp (g : Hom₂ k act reg dom cod R a y z) :
    comp (0 : Hom₂ k act reg dom cod R a x y) g = 0 := by
  have h := smul_comp (0 : k) (0 : Hom₂ k act reg dom cod R a x y) g
  rwa [zero_smul, zero_smul] at h

/-- Composing a 2-morphism with zero gives zero. -/
theorem comp_zero (f : Hom₂ k act reg dom cod R a x y) :
    comp f (0 : Hom₂ k act reg dom cod R a y z) = 0 := by
  have h := comp_smul (0 : k) f (0 : Hom₂ k act reg dom cod R a y z)
  rwa [zero_smul, zero_smul] at h

end Hom₂

variable (k : Type u₄) [CommRing k] (act : L → X → X) (reg : G → X) (dom cod : G → List L)
  (R : X → List L → List L → Set (PreCell k L G))

/-- The families of 2-morphisms with source object `a`: one 2-morphism from `w` to `z` for
every pair of words. -/
abbrev Fam (a : X) : Type (max u₂ u₃ u₄) := ∀ w z : List L, Hom₂ k act reg dom cod R a w z

/-- `IsLayer act reg dom cod a l`: seen from the base object `a`, the layer `l = (u, g, v)` is
a diagram: the generator `g` lives over the object `v · a` and goes between words with the same
target. -/
def IsLayer (a : X) (l : Layer L G) : Prop :=
  reg l.2.1 = wordAct act l.2.2 a ∧
    wordAct act (dom l.2.1) (reg l.2.1) = wordAct act (cod l.2.1) (reg l.2.1)

variable {act reg dom cod}

/-- A one-layer diagram is a layer that is a diagram, and it starts at `u ++ dom g ++ v`. -/
theorem isDiag_singleton_iff {a : X} {w y : List L} {l : Layer L G} :
    IsDiag act reg dom cod a w y [l] ↔
      IsLayer act reg dom cod a l ∧ w = l.1 ++ dom l.2.1 ++ l.2.2 ∧
        l.1 ++ cod l.2.1 ++ l.2.2 = y :=
  ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.2.2.1, h.2.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2.1, h.2.2⟩⟩

variable (act reg dom cod)

open Classical in
/-- The class of the layer `l` as a 2-morphism from the word `w` to the word at which `l` ends;
it is zero when `l` is not a diagram starting at `w`. -/
noncomputable def layerCell (a : X) (w : List L) (l : Layer L G) :
    Hom₂ k act reg dom cod R a w (l.1 ++ cod l.2.1 ++ l.2.2) :=
  if h : IsDiag act reg dom cod a w (l.1 ++ cod l.2.1 ++ l.2.2) [l] then
    Hom₂.mk R (FreeAlgebra.ι k l) (ι_mem_cells h)
  else 0

/-- The operator of a layer `l` on the families of 2-morphisms with source `a`: the entry of
the result at `(w, z)` is the class of `l` from `w` followed by the entry of the family at the
word where `l` ends. -/
noncomputable def layerOp (a : X) (l : Layer L G) :
    Module.End k (Fam k act reg dom cod R a) where
  toFun f w z := Hom₂.comp (layerCell k act reg dom cod R a w l) (f (l.1 ++ cod l.2.1 ++ l.2.2) z)
  map_add' f g := by
    funext w z
    exact Hom₂.comp_add _ _ _
  map_smul' c f := by
    funext w z
    exact Hom₂.comp_smul c _ _

/-- The action of the free algebra on the layers on the families of 2-morphisms with source
`a`: a product of layers acts by the composite of their operators, the first layer last. -/
noncomputable def rep (a : X) :
    PreCell k L G →ₐ[k] Module.End k (Fam k act reg dom cod R a) :=
  FreeAlgebra.lift k (layerOp k act reg dom cod R a)

open Classical in
/-- The projection of the families of 2-morphisms onto the entries that start at the
word `x`. -/
noncomputable def wordProj (a : X) (x : List L) : Module.End k (Fam k act reg dom cod R a) where
  toFun f w z := if w = x then f w z else 0
  map_add' f g := by
    funext w z
    by_cases h : w = x <;> simp [h]
  map_smul' c f := by
    funext w z
    by_cases h : w = x <;> simp [h]

open Classical in
/-- The family of the identity 2-morphisms: the identity at every pair `(w, w)` and zero
elsewhere. -/
noncomputable def idFam (a : X) : Fam k act reg dom cod R a := fun w z =>
  if h : w = z then h ▸ Hom₂.one R a w else 0

variable {k act reg dom cod R}

/-- The operator of a single layer. -/
@[simp]
theorem rep_ι (a : X) (l : Layer L G) :
    rep k act reg dom cod R a (FreeAlgebra.ι k l) = layerOp k act reg dom cod R a l :=
  FreeAlgebra.lift_ι_apply _ _

/-- Entries of the operator of a layer. -/
theorem layerOp_apply (a : X) (l : Layer L G) (f : Fam k act reg dom cod R a) (w z : List L) :
    layerOp k act reg dom cod R a l f w z =
      Hom₂.comp (layerCell k act reg dom cod R a w l) (f (l.1 ++ cod l.2.1 ++ l.2.2) z) :=
  rfl

/-- The class of a layer from the word where it starts. -/
theorem layerCell_of_isDiag {a : X} {w : List L} {l : Layer L G}
    (h : IsDiag act reg dom cod a w (l.1 ++ cod l.2.1 ++ l.2.2) [l]) :
    layerCell k act reg dom cod R a w l = Hom₂.mk R (FreeAlgebra.ι k l) (ι_mem_cells h) :=
  dif_pos h

/-- The class of a layer from a word where it does not start is zero. -/
theorem layerCell_of_not_isDiag {a : X} {w : List L} {l : Layer L G}
    (h : ¬IsDiag act reg dom cod a w (l.1 ++ cod l.2.1 ++ l.2.2) [l]) :
    layerCell k act reg dom cod R a w l = 0 :=
  dif_neg h

open Classical in
/-- Entries of a projected family. -/
theorem wordProj_apply (a : X) (x : List L) (f : Fam k act reg dom cod R a) (w z : List L) :
    wordProj k act reg dom cod R a x f w z = if w = x then f w z else 0 :=
  rfl

/-- The entries of a projected family at the word of the projection are unchanged. -/
@[simp]
theorem wordProj_apply_self (a : X) (x : List L) (f : Fam k act reg dom cod R a) (z : List L) :
    wordProj k act reg dom cod R a x f x z = f x z :=
  if_pos rfl

/-- Projecting twice onto the same word is projecting once. -/
@[simp]
theorem wordProj_wordProj (a : X) (x : List L) (f : Fam k act reg dom cod R a) :
    wordProj k act reg dom cod R a x (wordProj k act reg dom cod R a x f) =
      wordProj k act reg dom cod R a x f := by
  funext w z
  by_cases h : w = x <;> simp [wordProj_apply, h]

/-- The entry of the family of identities at `(y, y)` is the identity. -/
@[simp]
theorem idFam_self (a : X) (y : List L) :
    idFam k act reg dom cod R a y y = Hom₂.one R a y :=
  dif_pos rfl

/-- The operator of a diagram from `x` to `y` acts on the entries at `x` by composition with
the class of the diagram. -/
theorem rep_apply_of_isDiag {a : X} {x y : List L} {d : List (Layer L G)}
    (hd : IsDiag act reg dom cod a x y d) (f : Fam k act reg dom cod R a) (z : List L) :
    rep k act reg dom cod R a (d.map (FreeAlgebra.ι k)).prod f x z =
      Hom₂.comp (Hom₂.mk R _ (prod_mem_cells hd)) (f y z) := by
  induction d generalizing x with
  | nil =>
    rw [isDiag_nil_iff] at hd
    subst hd
    have h1 : rep k act reg dom cod R a ((([] : List (Layer L G)).map
        (FreeAlgebra.ι k)).prod) = 1 :=
      map_one _
    rw [h1]
    exact (Hom₂.one_comp (f x z)).symm
  | cons l d ih =>
    obtain ⟨h1, h2, h3, h4⟩ := hd
    have hl : IsDiag act reg dom cod a x (l.1 ++ cod l.2.1 ++ l.2.2) [l] := ⟨h1, h2, h3, rfl⟩
    have e : rep k act reg dom cod R a ((List.map (FreeAlgebra.ι k) (l :: d)).prod) f x z =
        Hom₂.comp (layerCell k act reg dom cod R a x l)
          (rep k act reg dom cod R a ((List.map (FreeAlgebra.ι k) d).prod) f
            (l.1 ++ cod l.2.1 ++ l.2.2) z) := by
      rw [List.map_cons, List.prod_cons, map_mul, rep_ι]
      rfl
    rw [e, ih h4, layerCell_of_isDiag hl, ← Hom₂.comp_assoc]
    rfl

/-- The operator of a span of diagrams from `x` to `y` acts on the entries at `x` by
composition with its class. -/
theorem rep_apply_of_mem_cells {a : X} {x y : List L} {m : PreCell k L G}
    (hm : m ∈ cells k act reg dom cod a x y) (f : Fam k act reg dom cod R a) (z : List L) :
    rep k act reg dom cod R a m f x z = Hom₂.comp (Hom₂.mk R m hm) (f y z) := by
  induction hm using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨d, hd, rfl⟩ := hm
    exact rep_apply_of_isDiag hd f z
  | zero =>
    rw [map_zero]
    exact (Hom₂.zero_comp (f y z)).symm
  | add m m' hm hm' ih ih' =>
    rw [map_add]
    exact (congrArg₂ (· + ·) ih ih').trans (Hom₂.add_comp _ _ _).symm
  | smul c m hm ih =>
    rw [map_smul]
    exact (congrArg (c • ·) ih).trans (Hom₂.smul_comp c _ _).symm

/-- A span of diagrams from `x` to `y` is a relation exactly when its operator vanishes on the
entries at `x`. -/
theorem mem_ideal_iff_wordProj_rep {a : X} {x y : List L} {m : PreCell k L G}
    (hm : m ∈ cells k act reg dom cod a x y) :
    m ∈ ideal k act reg dom cod R a x y ↔
      ∀ f : Fam k act reg dom cod R a,
        wordProj k act reg dom cod R a x (rep k act reg dom cod R a m f) = 0 := by
  constructor
  · intro h f
    funext w z
    rw [wordProj_apply]
    split_ifs with hw
    · subst hw
      rw [rep_apply_of_mem_cells hm, (Hom₂.mk_eq_zero_iff (hm := hm)).2 h, Hom₂.zero_comp]
      rfl
    · rfl
  · intro h
    have h1 := congrFun (congrFun (h (idFam k act reg dom cod R a)) x) y
    rw [wordProj_apply_self, rep_apply_of_mem_cells hm, idFam_self] at h1
    have h2 : Hom₂.mk R m hm = 0 := (Hom₂.comp_one _).symm.trans h1
    exact Hom₂.mk_eq_zero_iff.1 h2

/-- A relation, with words written on both sides, acts by zero on the entries at its first
word. -/
theorem wordProj_rep_whisk_eq_zero {a b : X} {x y : List L} (u v : List L)
    (hb : wordAct act v a = b) {ρ : PreCell k L G} (hρ : ρ ∈ ideal k act reg dom cod R b x y)
    (f : Fam k act reg dom cod R a) :
    wordProj k act reg dom cod R a (u ++ x ++ v) (rep k act reg dom cod R a
        (whisk k u v ρ) f) = 0 := by
  subst hb
  have h1 := whisk_mem_ideal u v hρ
  exact (mem_ideal_iff_wordProj_rep (ideal_le_cells _ _ _ h1)).1 h1 f

/-- The operator of a layer that is a diagram is unchanged by projecting first onto the entries
at the word where the layer ends. -/
theorem layerOp_wordProj (a : X) (l : Layer L G) (f : Fam k act reg dom cod R a) :
    layerOp k act reg dom cod R a l (wordProj k act reg dom cod R a (l.1 ++ cod l.2.1 ++ l.2.2) f) =
      layerOp k act reg dom cod R a l f := by
  funext w z
  rw [layerOp_apply, layerOp_apply, wordProj_apply_self]

/-- The result of the operator of a layer is concentrated in the entries at the word where the
layer starts. -/
theorem wordProj_layerOp (a : X) (l : Layer L G) (f : Fam k act reg dom cod R a) :
    wordProj k act reg dom cod R a (l.1 ++ dom l.2.1 ++ l.2.2) (layerOp k act reg dom cod R a l f) =
      layerOp k act reg dom cod R a l f := by
  funext w z
  rw [wordProj_apply]
  split_ifs with hw
  · rfl
  · rw [layerOp_apply, layerCell_of_not_isDiag fun hd => hw (isDiag_singleton_iff.1 hd).2.1,
      Hom₂.zero_comp]

/-- The interchange law for two layers side by side, as an equality of operators: for
generators `g` and `g'` with the words `p`, `q`, `r` around them, applying `g` and then `g'` is
the same as applying `g'` and then `g`. -/
theorem layerOp_exch {a : X} (p : List L) (g : G) (q : List L) (g' : G) (r : List L)
    (h1 : IsLayer act reg dom cod a (p, g, q ++ dom g' ++ r))
    (h2 : IsLayer act reg dom cod a (p ++ cod g ++ q, g', r))
    (f : Fam k act reg dom cod R a) :
    layerOp k act reg dom cod R a (p, g, q ++ dom g' ++ r)
        (layerOp k act reg dom cod R a (p ++ cod g ++ q, g', r) f) =
      layerOp k act reg dom cod R a (p ++ dom g ++ q, g', r)
        (layerOp k act reg dom cod R a (p, g, q ++ cod g' ++ r) f) := by
  have hreg : wordAct act (q ++ dom g' ++ r) a = wordAct act (q ++ cod g' ++ r) a := by
    rw [wordAct_append, wordAct_append, wordAct_append, wordAct_append, ← h2.1, h2.2]
  have h3 : IsLayer act reg dom cod a (p ++ dom g ++ q, g', r) := h2
  have h4 : IsLayer act reg dom cod a (p, g, q ++ cod g' ++ r) := ⟨h1.1.trans hreg, h1.2⟩
  have d1 : IsDiag act reg dom cod a (p ++ dom g ++ (q ++ dom g' ++ r))
      (p ++ cod g ++ q ++ cod g' ++ r)
      [(p, g, q ++ dom g' ++ r), (p ++ cod g ++ q, g', r)] :=
    ⟨h1.1, h1.2, rfl, h2.1, h2.2, by simp only [List.append_assoc], rfl⟩
  have d2 : IsDiag act reg dom cod a (p ++ dom g ++ (q ++ dom g' ++ r))
      (p ++ cod g ++ q ++ cod g' ++ r)
      [(p ++ dom g ++ q, g', r), (p, g, q ++ cod g' ++ r)] :=
    ⟨h3.1, h3.2, by simp only [List.append_assoc], h4.1, h4.2, by simp only [List.append_assoc],
      by rw [isDiag_nil_iff]; simp only [List.append_assoc]⟩
  have hex : FreeAlgebra.ι k (p, g, q ++ dom g' ++ r) * FreeAlgebra.ι k (p ++ cod g ++ q, g', r) -
      FreeAlgebra.ι k (p ++ dom g ++ q, g', r) * FreeAlgebra.ι k (p, g, q ++ cod g' ++ r) ∈
        ideal k act reg dom cod R a (p ++ dom g ++ (q ++ dom g' ++ r))
          (p ++ cod g ++ q ++ cod g' ++ r) :=
    mem_ideal_of_mem_exch ⟨p, g, q, g', r, d1, d2, rfl⟩
  have h5 := (mem_ideal_iff_wordProj_rep (ideal_le_cells _ _ _ hex)).1 hex f
  rw [map_sub, map_mul, map_mul, rep_ι, rep_ι, rep_ι, rep_ι, LinearMap.sub_apply, map_sub,
    sub_eq_zero, Module.End.mul_apply, Module.End.mul_apply] at h5
  have e1 := wordProj_layerOp (R := R) a (p, g, q ++ dom g' ++ r)
    (layerOp k act reg dom cod R a (p ++ cod g ++ q, g', r) f)
  have e2 := wordProj_layerOp (R := R) a (p ++ dom g ++ q, g', r)
    (layerOp k act reg dom cod R a (p, g, q ++ cod g' ++ r) f)
  have e3 : p ++ dom g ++ q ++ dom g' ++ r = p ++ dom g ++ (q ++ dom g' ++ r) := by
    simp only [List.append_assoc]
  dsimp only at e1 e2
  rw [e3] at e2
  rw [← e1, ← e2]
  exact h5

end PresentedBicategory
