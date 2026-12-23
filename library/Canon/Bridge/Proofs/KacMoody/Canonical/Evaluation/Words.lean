/-
Words of raising letters in the action on the modules over all contents.
-/
import Canon.Bridge.Proofs.KacMoody.ActionEval
import Canon.Bridge.Proofs.Stendhal.GeneralAction
import Canon.Lemmas.KacMoody.HalfLift

/-!
# Words of raising letters

A word of raising letters takes a module over the algebras `T^lam(ν)` of all contents to the part
that the idempotent of the word, the strands added at the far right, fixes. A dot or a crossing
on the word acts there by the product with the same dot or crossing on the added strands.

* `Canon.Stendhal.Components.shiftWord`: the strands of a word added at the far right.
* `Canon.Stendhal.Components.upVal`: the inclusion of the image of a module under a word.
* `Canon.Stendhal.Components.upVal_eval_dot`, `Canon.Stendhal.Components.upVal_eval_cross`: the
  values of dots and crossings.
-/

noncomputable section

open CategoryTheory PresentedBicategory
open scoped ModuleCat.Algebra

namespace Canon.Stendhal.Components

open KacMoody (upWord Gen gen InvGen invDom invCod)
open KacMoody.ActionBridge (model)

universe u v w

open scoped Classical

variable {I : Type u} {D : CartanDatum I} {k : Type v} [Field k] {P : KLRParameters D k}
  {ℓ : ℕ} {lam : Fin ℓ → I → ℕ}

variable (P lam) in
/-- The black strands of a word of colours, added at the far right in the order of the word. -/
def shiftWord : List I → Components P lam →ₙₐ[k] Components P lam
  | [] => NonUnitalAlgHom.id k _
  | s :: x => (shiftWord x).comp (shift P lam s)

/-- The strands of the empty word change nothing. -/
@[simp]
theorem shiftWord_nil (b : Components P lam) : shiftWord P lam [] b = b :=
  rfl

/-- The first letter of a word is added first. -/
@[simp]
theorem shiftWord_cons (s : I) (x : List I) (b : Components P lam) :
    shiftWord P lam (s :: x) b = shiftWord P lam x (shift P lam s b) :=
  rfl

/-- Added strands lengthen the tail. -/
theorem shiftWord_tail (x L : List I) :
    shiftWord P lam x (tail P lam L) = tail P lam (L ++ x) := by
  induction x generalizing L with
  | nil => simp
  | cons s x ih => rw [shiftWord_cons, shift_tail, ih, List.append_assoc, List.singleton_append]

/-- A dot under added strands moves away from the right end. -/
theorem shiftWord_lastDot_mul (x : List I) {c : ℕ} (hc : 1 ≤ c) (b : Components P lam) :
    shiftWord P lam x (lastDot P lam c * b) =
      lastDot P lam (c + x.length) * shiftWord P lam x b := by
  induction x generalizing c b with
  | nil => rfl
  | cons s x ih =>
    rw [shiftWord_cons, shift_lastDot_mul s hc, ih (by omega), shiftWord_cons, List.length_cons,
      add_right_comm, add_assoc]

/-- A crossing under added strands moves away from the right end. -/
theorem shiftWord_lastCross_mul (x : List I) {c : ℕ} (hc : 2 ≤ c) (b : Components P lam) :
    shiftWord P lam x (lastCross P lam c * b) =
      lastCross P lam (c + x.length) * shiftWord P lam x b := by
  induction x generalizing c b with
  | nil => rfl
  | cons s x ih =>
    rw [shiftWord_cons, shift_lastCross_mul s hc, ih (by omega), shiftWord_cons, List.length_cons,
      add_right_comm, add_assoc]

/-- The dot on the first strand of an added word. -/
theorem shiftWord_dot (i : I) (x : List I) :
    shiftWord P lam x (dot P lam i) =
      lastDot P lam (1 + x.length) * tail P lam (i :: x) := by
  rw [dot, shiftWord_lastDot_mul x le_rfl, shiftWord_tail, List.singleton_append]

/-- The crossing of the first two strands of an added word. -/
theorem shiftWord_cross (i j : I) (x : List I) :
    shiftWord P lam x (cross P lam i j) =
      lastCross P lam (2 + x.length) * tail P lam (i :: j :: x) := by
  rw [cross, shiftWord_lastCross_mul x le_rfl, shiftWord_tail]
  rfl

variable {X : Type w} [AddCommGroup X] {h : I → X →+ ℤ}
  {M N : ModuleCat.{max u v} (Components P lam)}

variable (P lam h M) in
/-- The image of a module under a word of raising letters, inside the module. -/
def upVal : ∀ x : List I,
    (wordObj (model (action P lam) h).map (upWord x) M : ModuleCat _) →+ M
  | [] => AddMonoidHom.id M
  | s :: x => (upVal x).comp (AddSubgroup.subtype
      (TwoKacMoody.Strand.fixedPart (shift P lam s)
        (wordObj (model (action P lam) h).map (upWord x) M)))

/-- An element acts on the image through the strands of the word. -/
theorem upVal_smul (x : List I) (b : Components P lam)
    (m : (wordObj (model (action P lam) h).map (upWord x) M : ModuleCat _)) :
    upVal P lam h M x (b • m) = shiftWord P lam x b • upVal P lam h M x m := by
  induction x generalizing b with
  | nil => rfl
  | cons s x ih => exact ih _ _

/-- The inclusion commutes with maps. -/
theorem upVal_wordMap (x : List I) (f : M ⟶ N)
    (m : (wordObj (model (action P lam) h).map (upWord x) M : ModuleCat _)) :
    upVal P lam h N x (((model (action P lam) h).wordMap (upWord x) f).hom m) =
      f.hom (upVal P lam h M x m) := by
  induction x with
  | nil => rfl
  | cons s x ih => exact ih _

/-- The inclusion is injective. -/
theorem upVal_injective (x : List I) : Function.Injective (upVal P lam h M x) := by
  induction x with
  | nil => exact Function.injective_id
  | cons s x ih => exact ih.comp Subtype.val_injective

/-- The image is fixed by the idempotent of the word. -/
theorem shiftWord_one_smul_upVal (x : List I)
    (m : (wordObj (model (action P lam) h).map (upWord x) M : ModuleCat _)) :
    shiftWord P lam x 1 • upVal P lam h M x m = upVal P lam h M x m := by
  rw [← upVal_smul, one_smul]

/-- The inclusion is linear. -/
theorem upVal_smul_scalar (x : List I) (r : k)
    (m : (wordObj (model (action P lam) h).map (upWord x) M : ModuleCat _)) :
    upVal P lam h M x (r • m) = r • upVal P lam h M x m := by
  show upVal P lam h M x (algebraMap k (Components P lam) r • m) = _
  rw [upVal_smul, Algebra.algebraMap_eq_smul_one, map_smul, smul_assoc, shiftWord_one_smul_upVal]

/-- Every fixed element is in the image. -/
theorem exists_upVal_eq (x : List I) {n : M} (hn : shiftWord P lam x 1 • n = n) :
    ∃ m, upVal P lam h M x m = n := by
  induction x generalizing n with
  | nil => exact ⟨n, rfl⟩
  | cons s x ih =>
    obtain ⟨m, rfl⟩ := ih (n := n) (by
      conv_lhs => rw [← hn, smul_smul, shiftWord_cons, ← map_mul, one_mul]
      exact hn)
    rw [shiftWord_cons, ← upVal_smul] at hn
    exact ⟨⟨m, upVal_injective x hn⟩, rfl⟩

/-- Further letters on the left change nothing in the value of a map. -/
theorem upVal_of_heq_wordMap {a b : List I} {e : Components P lam}
    (φ : wordObj (model (action P lam) h).map (upWord a) M ⟶
      wordObj (model (action P lam) h).map (upWord b) M)
    (hφ : ∀ m, upVal P lam h M b (φ.hom m) = e • upVal P lam h M a m) (u : List I)
    (f : wordObj (model (action P lam) h).map (upWord (u ++ a)) M ⟶
      wordObj (model (action P lam) h).map (upWord (u ++ b)) M)
    (hf : f ≍ (model (action P lam) h).wordMap (upWord u) φ)
    (m : (wordObj (model (action P lam) h).map (upWord (u ++ a)) M : ModuleCat _)) :
    upVal P lam h M (u ++ b) (f.hom m) = e • upVal P lam h M (u ++ a) m := by
  induction u with
  | nil =>
    obtain rfl := eq_of_heq hf
    exact hφ m
  | cons s u ih =>
    have key : ∀ c : List I, wordObj (model (action P lam) h).map (upWord (u ++ c)) M =
        wordObj (model (action P lam) h).map (upWord u)
          (wordObj (model (action P lam) h).map (upWord c) M) := fun c => by
      rw [KacMoody.upWord_append, FunctorModel.wordObj_append]
    obtain ⟨g, hg⟩ : ∃ g : wordObj (model (action P lam) h).map (upWord (u ++ a)) M ⟶
        wordObj (model (action P lam) h).map (upWord (u ++ b)) M,
        g ≍ (model (action P lam) h).wordMap (upWord u) φ :=
      ⟨eqToHom (key a) ≫ (model (action P lam) h).wordMap (upWord u) φ ≫ eqToHom (key b).symm,
        (eqToHom_comp_heq_iff _ _ _).2 ((comp_eqToHom_heq_iff _ _ _).2 HEq.rfl)⟩
    obtain rfl : f = ((action P lam).G (.pos s)).map g :=
      eq_of_heq (hf.trans
        ((model (action P lam) h).wordMap_heq [((1 : ℤˣ), s)] (key a) (key b) hg).symm)
    exact ih g hg _

/-- A dot on a word of raising letters acts by the dot on the added strands. -/
theorem upVal_eval_dot (a : X) (α : I → X) (x₁ : List I) (i : I) (x₂ : List I)
    (m : (wordObj (model (action P lam) h).map (upWord (x₁ ++ i :: x₂)) M : ModuleCat _)) :
    upVal P lam h M (x₁ ++ i :: x₂) (((model (action P lam) h).eval M
        (upWord (x₁ ++ i :: x₂)) (upWord (x₁ ++ i :: x₂))
        (gen k α a (upWord x₁) (Gen.dot i) (upWord x₂))).hom m) =
      shiftWord P lam x₂ (dot P lam i) • upVal P lam h M (x₁ ++ i :: x₂) m :=
  upVal_of_heq_wordMap (a := i :: x₂) (b := i :: x₂)
    (((action P lam).dot i).app (wordObj (model (action P lam) h).map (upWord x₂) M))
    (fun _ => upVal_smul x₂ (dot P lam i) _) x₁ _
    ((model (action P lam) h).eval_ι_heq M (upWord x₁) _ (upWord x₂)
      (by simp [upWord]; rfl) (by simp [upWord]; rfl)) m

/-- A crossing on a word of raising letters acts by the crossing of the added strands. -/
theorem upVal_eval_cross (a : X) (α : I → X) (x₁ : List I) (i j : I) (x₂ : List I)
    (m : (wordObj (model (action P lam) h).map (upWord (x₁ ++ i :: j :: x₂)) M : ModuleCat _)) :
    upVal P lam h M (x₁ ++ j :: i :: x₂) (((model (action P lam) h).eval M
        (upWord (x₁ ++ i :: j :: x₂)) (upWord (x₁ ++ j :: i :: x₂))
        (gen k α a (upWord x₁) (Gen.cross i j) (upWord x₂))).hom m) =
      shiftWord P lam x₂ (cross P lam i j) • upVal P lam h M (x₁ ++ i :: j :: x₂) m :=
  upVal_of_heq_wordMap (a := i :: j :: x₂) (b := j :: i :: x₂)
    (((action P lam).cross i j).app (wordObj (model (action P lam) h).map (upWord x₂) M))
    (fun _ => upVal_smul x₂ (cross P lam i j) _) x₁ _
    ((model (action P lam) h).eval_ι_heq M (upWord x₁) _ (upWord x₂)
      (by simp [upWord]; rfl) (by simp [upWord]; rfl)) m

open KacMoody (HalfGen halfUp)

/-- A layer of `B` on upward strands is a diagram. -/
theorem halfUp_layer_mem_cells (α : I → X) (a : X) (l : Layer I (HalfGen I)) :
    halfUp k α a (FreeAlgebra.ι k l) ∈
      cells k (KacMoody.act α) (Gen.reg (KacMoody.invReg h)) (Gen.dom (invDom h))
        (Gen.cod (invCod h)) a (upWord (l.1 ++ HalfGen.dom l.2.1 ++ l.2.2))
        (upWord (l.1 ++ HalfGen.cod l.2.1 ++ l.2.2)) := by
  refine KacMoody.halfUp_mem_cells a ?_
  simpa using prod_mem_cells (k := k) (d := [l])
    (show IsDiag (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ()) HalfGen.dom HalfGen.cod ()
        (l.1 ++ HalfGen.dom l.2.1 ++ l.2.2) (l.1 ++ HalfGen.cod l.2.1 ++ l.2.2) [l] from
      ⟨rfl, rfl, rfl, isDiag_nil _ _⟩)

variable (P lam) in
/-- The element of a layer of dots and crossings on upward strands. -/
def layerElt : Layer I (HalfGen I) → Components P lam
  | (_, (i, none), x₂) => shiftWord P lam x₂ (dot P lam i)
  | (_, (i, some j), x₂) => shiftWord P lam x₂ (cross P lam i j)

variable (P lam) in
/-- The element of a span of diagrams of Rouquier's category of quiver Hecke algebras. The first
diagram of a product acts first, hence the opposite algebra. -/
def preElt : PreCell k I (HalfGen I) →ₐ[k] (Components P lam)ᵐᵒᵖ :=
  FreeAlgebra.lift k fun l => MulOpposite.op (layerElt P lam l)

/-- The element of a layer. -/
theorem preElt_ι (l : Layer I (HalfGen I)) :
    preElt P lam (FreeAlgebra.ι k l) = MulOpposite.op (layerElt P lam l) :=
  FreeAlgebra.lift_ι_apply _ _

/-- A layer of `B` on upward strands acts by its element. -/
theorem upVal_eval_layer (a : X) (α : I → X) (l : Layer I (HalfGen I)) {x y : List I}
    (hx : l.1 ++ HalfGen.dom l.2.1 ++ l.2.2 = x) (hy : l.1 ++ HalfGen.cod l.2.1 ++ l.2.2 = y)
    (z : (wordObj (model (action P lam) h).map (upWord x) M : ModuleCat _)) :
    upVal P lam h M y (((model (action P lam) h).eval M (upWord x) (upWord y)
        (halfUp k α a (FreeAlgebra.ι k l))).hom z) =
      layerElt P lam l • upVal P lam h M x z := by
  obtain ⟨u, ⟨i, _ | j⟩, v⟩ := l
  · obtain rfl : u ++ i :: v = x := by simpa [HalfGen.dom] using hx
    obtain rfl : u ++ i :: v = y := by simpa [HalfGen.cod] using hy
    rw [show (FreeAlgebra.ι k ((u, (i, none), v) : Layer I (HalfGen I))) =
      KacMoody.halfDot k u i v from rfl, KacMoody.halfUp_halfDot]
    exact upVal_eval_dot a α u i v z
  · obtain rfl : u ++ i :: j :: v = x := by simpa [HalfGen.dom] using hx
    obtain rfl : u ++ j :: i :: v = y := by simpa [HalfGen.cod] using hy
    rw [show (FreeAlgebra.ι k ((u, (i, some j), v) : Layer I (HalfGen I))) =
      KacMoody.halfCross k u i j v from rfl, KacMoody.halfUp_halfCross]
    exact upVal_eval_cross a α u i j v z

/-- A diagram on upward strands acts by its element. -/
theorem upVal_eval_halfUp (a : X) (α : I → X) {x y : List I} {m : PreCell k I (HalfGen I)}
    (hm : m ∈ cells k (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ()) HalfGen.dom
      HalfGen.cod () x y)
    (z : (wordObj (model (action P lam) h).map (upWord x) M : ModuleCat _)) :
    upVal P lam h M y (((model (action P lam) h).eval M (upWord x) (upWord y)
        (halfUp k α a m)).hom z) =
      (preElt P lam m).unop • upVal P lam h M x z := by
  induction hm using Submodule.span_induction generalizing z with
  | zero => simp
  | add m m' _ _ hm hm' => simp [hm, hm', add_smul]
  | smul r m _ hm =>
    simp only [map_smul, ModuleCat.hom_smul, LinearMap.smul_apply, MulOpposite.unop_smul]
    rw [upVal_smul_scalar, hm, smul_assoc]
  | mem m hm =>
    obtain ⟨d, hd, rfl⟩ := hm
    induction d generalizing x with
    | nil =>
      cases hd
      simp
    | cons l d ih =>
      obtain ⟨h1, h2, h3, hd⟩ := hd
      subst h3
      have hl := halfUp_layer_mem_cells (k := k) (h := h) α a l
      have hd' := KacMoody.halfUp_mem_cells (k := k) (α := α) (regEx := KacMoody.invReg h)
        (domEx := invDom h) (codEx := invCod h) a (prod_mem_cells hd)
      rw [List.map_cons, List.prod_cons, map_mul (halfUp k α a),
        FunctorModel.eval_mul _ M hl hd', ModuleCat.hom_comp, LinearMap.comp_apply, ih _ hd,
        map_mul (preElt P lam), preElt_ι, MulOpposite.unop_mul, MulOpposite.unop_op, mul_smul,
        upVal_eval_layer a α l rfl rfl z]

end Canon.Stendhal.Components

end
