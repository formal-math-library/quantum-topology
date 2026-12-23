import Canon.Lemmas.BordismPresentation.StringNet.Words.LineTurn
import Canon.Lemmas.BordismPresentation.StringNet.Words.LineOps
import Canon.Lemmas.StringNet.EdgeGraph
import Canon.Lemmas.StringNet.WordPairing

/-!
# Contracting one strand between two vertices

The composite of two values along a single leg is the value of the first vertex with the second
one put on its first leg, which is how the vertices at the ends of an erased edge are contracted.

## Main results

* `BordismPresentation.StringNets.bend_singleton`: bending one leg is the mate of the evaluation.
* `BordismPresentation.StringNets.rotateBy_glueLines_singleton`: composing along one leg.
* `BordismPresentation.StringNets.heq_eraseEdgeVertex`: the merged vertex of an erased edge.
-/

open _root_.BordismPresentation.StringNet (lineObj opposite oppositeLine castLine turnOff
  rotateLine glueLines)
open _root_.StringNet (contractLeg walk leg legPairing signedPairing Orientation boundaryWord
  eraseEdgeVertex heq_appIso_map)

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Autonomous

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

omit [RightRigidCategory C] in
/-- A letter bent into a word, computed on objects. -/
theorem inWord_bend_letter {ι : Type*} {o : ι → C} {a b : ι} (V : List ι)
    (f : listObj o [] ⟶ listObj o (b :: V)) (e : o a ⊗ o b ⟶ 𝟙_ C)
    (k : [a] = [a] ++ ([] ++ [])) (k' : a :: b :: V = [a] ++ ((b :: V) ++ []))
    (l : a :: b :: V = [] ++ ([a, b] ++ V)) (l' : V = [] ++ ([] ++ V)) :
    inWord [a] [] k k' f ≫
        inWord [] V l l' (o a ◁ (ρ_ (o b)).hom ≫ e : listObj o [a, b] ⟶ listObj o []) =
      (ρ_ (o a)).hom ≫ contractLeg e (f : 𝟙_ C ⟶ o b ⊗ listObj o V) := by
  simp only [inWord, onLeft_nil, onRight_comp, onRight_castIso, castIso_hom_trans, castIso_refl,
    Iso.refl_hom, Category.id_comp, Category.comp_id, Category.assoc]
  simp only [onRight, onLeft, List.cons_append, List.nil_append, appIso_cons_hom, appIso_cons_inv,
    appIso_nil_hom, appIso_nil_inv, contractLeg]
  monoidal

variable [PivotalCategoryB C]

/-- Bending one leg is the mate of its evaluation. -/
theorem bend_singleton (a : C × Bool) (V : List (C × Bool))
    (h : opposite a :: V = revFlip opposite [a] ++ V) (g : 𝟙_ C ⟶ lineObj (opposite a :: V)) :
    linePairing.bend [a] h g =
      (ρ_ (lineLetter a)).hom ≫ contractLeg (letterEval a) g := by
  have hcap : linePairing.cap [a] =
      lineLetter a ◁ (ρ_ (lineLetter (opposite a))).hom ≫ letterEval a := by
    rw [LetterPairing.cap]
    erw [inWord_id_self, Category.id_comp]
    exact turnOff_eq _
  unfold LetterPairing.bend
  rw [hcap]
  refine Eq.trans ?_ (inWord_bend_letter (o := lineLetter) (a := a) (b := opposite a) V g
    (letterEval a) rfl (by simp) rfl rfl)
  refine inWord_comp_congr (o := lineLetter) _ _ ?_ ?_ ?_ ?_ ?_ _ _ _ _ _ _ _ _ _ _ <;> simp

/-- **Composing along one leg.**  The value of two vertices joined by the strand `a`, read from
the first leg of the second vertex, is the first vertex with the mate of the second on its first
leg. -/
theorem rotateBy_glueLines_singleton (a : C × Bool) (V W : List (C × Bool))
    (f : 𝟙_ C ⟶ lineObj (a :: V)) (g : 𝟙_ C ⟶ lineObj (oppositeLine [a] ++ W)) :
    rotateBy V W (glueLines V [a] W (rotateLine a V f) g) =
      f ≫ contractLeg (letterEval a) (g : 𝟙_ C ⟶ lineLetter (opposite a) ⊗ lineObj W) ▷ lineObj V ≫
          (appIso lineLetter W V).inv := by
  rw [glueLines_eq V [a] W _ _ rfl (by simp) (by simp), rotateLine_eq a V f rfl rfl, rotateBy_eq,
    linePairing.turn_comp (U := V) (V := [a]) (V' := W) (T := []) (B := V) (L' := [a] ++ V)
      (Y := [a]) (Y' := W) rfl rfl rfl rfl _ _ (by simp) rfl rfl (by simp) rfl (by simp),
    turn_turn]
  congr 1
  refine (congrArg (fun x => inWord _ _ _ _ x) (bend_singleton a W rfl g)).trans ?_
  simp only [inWord, onRight, onLeft, List.nil_append, castIso_refl, Iso.refl_hom,
    appIso_cons_hom, appIso_nil_hom, Category.id_comp, Category.comp_id, Category.assoc]
  monoidal_nf
  simp

omit [RightRigidCategory C] [PivotalCategoryB C] [MonoidalCategory C] in
/-- Isomorphisms that are equal up to equalities of objects have such inverses. -/
theorem heq_inv_of_heq_hom {X Y X' Y' : C} (hX : X = X') (hY : Y = Y') {i : X ≅ Y} {j : X' ≅ Y'}
    (h : HEq i.hom j.hom) : HEq i.inv j.inv := by
  subst hX hY
  rw [Iso.ext (eq_of_heq h)]

omit [RightRigidCategory C] [PivotalCategoryB C] in
/-- Mates that are equal up to equalities of objects. -/
theorem contractLeg_whiskerRight_congr {A B W V A' B' W' V' : C} (hA : A = A') (hB : B = B')
    (hW : W = W') (hV : V = V') {e : B ⊗ A ⟶ 𝟙_ C} {e' : B' ⊗ A' ⟶ 𝟙_ C} (he : HEq e e')
    {g : 𝟙_ C ⟶ A ⊗ W} {g' : 𝟙_ C ⟶ A' ⊗ W'} (hg : HEq g g') :
    HEq (contractLeg e g ▷ V) (contractLeg e' g' ▷ V') := by
  subst hA hB hW hV
  rw [eq_of_heq he, eq_of_heq hg]

/-- The evaluation of a signed colour is the pairing of a strand with itself turned round. -/
theorem heq_letterEval_signedPairing {b b' : Bool} (hb : b = !b') {Z Z' : C} (hZ : Z = Z') :
    HEq (letterEval (Z, b)) (signedPairing b' Z') := by
  subst hZ
  cases b' <;> subst hb <;> rfl

universe t

variable {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}

/-- **The merged vertex of an erased edge is a composite along one leg.**  With the colours read
from the two faces at the edge, the value of the two vertices joined by the strand across it,
read from the side after the erased dart, is the vertex of the graph with the edge erased. -/
theorem heq_eraseEdgeVertex (h : M.IsEdgeErasure M' ι d) (ho : ∀ x, o'.1 x = o.1 (ι x))
    (hd : base (M.face d) = d) (hd' : base (M.face (M.flip d)) = M.flip d)
    (hbase : ∀ f, ι (base' f) = (M.rot⁻¹ * M.flip) d ∨
      base (M.face (ι (base' f))) = ι (base' f))
    (X : E → C) (ψ : ∀ f, 𝟙_ C ⟶ boundaryWord M o base X f) {f : F'}
    (hx : ι (base' f) = (M.rot⁻¹ * M.flip) d)
    {a : C × Bool} (ha : a = (X (M.edge (M.flip d)), o.1 (M.flip d)))
    {V₀ W₀ : List (C × Bool)}
    (hV : V₀ = (walk M (M.flip d)).tail.map fun y => (X (M.edge y), o.1 y))
    (hW : W₀ = (walk M d).tail.map fun y => (X (M.edge y), o.1 y))
    (φR : 𝟙_ C ⟶ lineObj (a :: V₀)) (φL : 𝟙_ C ⟶ lineObj (oppositeLine [a] ++ W₀))
    (hR : HEq φR (ψ (M.face (M.flip d)))) (hL : HEq φL (ψ (M.face d))) :
    HEq (rotateBy V₀ W₀ (glueLines V₀ [a] W₀ (rotateLine a V₀ φR) φL))
      (eraseEdgeVertex h ho hd hd' hbase X ψ f) := by
  subst hV hW ha
  rw [rotateBy_glueLines_singleton, eraseEdgeVertex, dif_pos hx]
  simp only [Category.assoc]
  have hopp : lineLetter (opposite ((X (M.edge (M.flip d)), o.1 (M.flip d)) : C × Bool)) =
      leg M o X d := by
    change _root_.StringNet.signed (!o.1 (M.flip d)) (X (M.edge (M.flip d))) = _
    rw [o.2, M.edge_flip_eq, Bool.not_not]
  have hmapObj := fun l : List D =>
    _root_.StringNet.listObj_map (C := C) lineLetter (fun y => (X (M.edge y), o.1 y)) l
  refine (heq_comp (f' := ψ (M.face (M.flip d)) ≫
      eqToHom (_root_.StringNet.boundaryWord_eq_tensor (o := o) X hd'))
    (g' := contractLeg (legPairing o X d) (ψ (M.face d) ≫
        eqToHom (_root_.StringNet.boundaryWord_eq_tensor (o := o) X hd)) ▷
        listObj (leg M o X) (walk M (M.flip d)).tail ≫
      (appIso (leg M o X) (walk M d).tail (walk M (M.flip d)).tail).inv) rfl ?_ ?_ ?_ ?_).trans ?_
  · exact congrArg₂ (· ⊗ ·) rfl (hmapObj _)
  · exact (congrArg (listObj lineLetter) List.map_append.symm).trans (hmapObj _)
  · exact hR.trans (comp_eqToHom_heq _ _).symm
  · refine heq_comp (congrArg₂ (· ⊗ ·) rfl (hmapObj _)) (congrArg₂ (· ⊗ ·) (hmapObj _) (hmapObj _))
      ((congrArg (listObj lineLetter) List.map_append.symm).trans (hmapObj _))
      (contractLeg_whiskerRight_congr hopp rfl (hmapObj _) (hmapObj _) ?_
        (hL.trans (comp_eqToHom_heq _ _).symm)) ?_
    · refine (heq_letterEval_signedPairing (o.2 d) (congrArg X (M.edge_flip_eq d))).trans ?_
      rw [legPairing]
      exact (eqToHom_comp_heq _ _).symm
    · exact heq_inv_of_heq_hom
          ((congrArg (listObj lineLetter) List.map_append.symm).trans (hmapObj _))
        (congrArg₂ (· ⊗ ·) (hmapObj _) (hmapObj _)) (heq_appIso_map _ lineLetter _ _)
  · simp only [← Category.assoc]
    exact (comp_eqToHom_heq _ _).symm

end BordismPresentation.StringNets
