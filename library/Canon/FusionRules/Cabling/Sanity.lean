import Canon.FusionRules.Cabling
import Canon.FusionRules.TangleWord.Sanity
import Canon.Lemmas.FusionRules.ScaledTangleMap
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.Trace

/-!
# Tests for the cabling axiom

* Orientation: exchanging the marks of the ribbon reads `l` as `l*` and `y` as `ŷ`.
* The element of a pairing that corresponds to the identity: for a perfect pairing it is the
  only element whose contraction with every vector `w` is `w`, and its pairing is the dimension,
  which is `2` for the evaluation pairing of `k²` with its dual; it is `1 ⊗ c⁻¹` for the pairing
  `(a, b) ↦ c * a * b` of `k`.
* Cables: the row of strands of a dual row; the crossing of two rows has one crossing for
  every pair of strands; the weight of a cabled word for a function of two labels is the weight
  of the word for the products over the rows.
* Ribbons: the number of marked ribbons of a strand, the unknot, the Hopf link, the trefoil,
  the two-cable of the unknot and the closures of braids on three strands; a word without marks
  has none. The two-cables of the unknot, the trefoil and the Hopf link have twice as many
  ribbons and four crossings for every crossing of two marked strands.
-/

namespace FusionRules

namespace CablingSanity

open scoped DirectSum TensorProduct

open SatisfiesCabling TangleWordSanity

universe u u' v w

variable {k : Type w} [Field k]

/-! ### Cables -/

section Weight

variable {M : Type u} {N : Type u'} {dual : M → M} {dual' : N → N}

theorem weight_crossRow (β : N → N → k) (over : Bool) (a : N) (v : List N) :
    (crossRow dual' over a v).weight β =
      (v.map fun b => if over then β a b else (β b a)⁻¹).prod := by
  induction v with
  | nil => rfl
  | cons b v ih =>
    rw [crossRow, TangleWord.weight_cons, TangleWord.weight_whisker, ih, List.map_cons,
      List.prod_cons]
    cases over <;> rfl

theorem weight_crossRows (β : N → N → k) (over : Bool) (u v : List N) :
    (crossRows dual' over u v).weight β =
      (u.map fun a => (v.map fun b => if over then β a b else (β b a)⁻¹).prod).prod := by
  induction u with
  | nil => rw [crossRows, TangleWord.weight_ofEq]; rfl
  | cons a u ih =>
    rw [crossRows, TangleWord.weight_comp, TangleWord.weight_whisker,
      TangleWord.weight_whisker, ih, weight_crossRow, List.map_cons, List.prod_cons, mul_comm]

theorem weight_cupRow (β : N → N → k) (u : List N) : (cupRow dual' u).weight β = 1 := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    rw [cupRow, TangleWord.weight_cons, TangleWord.weight_whisker, ih, mul_one]
    rfl

theorem weight_capRow (β : N → N → k) (u : List N) : (capRow dual' u).weight β = 1 := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    rw [capRow, TangleWord.weight_comp, TangleWord.weight_whisker, ih, one_mul]
    exact one_mul (1 : k)

/-- The product over two rows of the inverses is the inverse of the product over the rows in
the other order. -/
theorem prod_map_prod_map_inv (β : N → N → k) (u v : List N) :
    (u.map fun i => (v.map fun j => (β j i)⁻¹).prod).prod =
      ((v.map fun j => (u.map fun i => β j i).prod).prod)⁻¹ := by
  induction u with
  | nil => simp
  | cons a u ih =>
    rw [List.map_cons, List.prod_cons, ih]
    simp only [List.map_cons, List.prod_cons, List.prod_map_mul, mul_inv]
    congr 1
    rw [List.prod_inv, List.map_map]
    rfl

/-- The weight of an elementary tangle in which every strand is replaced by a row of parallel
strands is its weight for the function whose value at two labels is the product of the values
of `β` on their two rows. -/
theorem weight_cableLetter (β : N → N → k) (f : M → List N)
    (hf : ∀ a, f (dual a) = dualRow dual' (f a)) (g : TangleLetter M) :
    (cableLetter f hf g).weight β =
      g.weight fun a b => ((f a).map fun i => ((f b).map fun j => β i j).prod).prod := by
  rcases g with ⟨a, b⟩ | ⟨a, b⟩ | a | a
  · change ((crossRows dual' true (f a) (f b)).whisker [] [] (by simp) (by simp)).weight β = _
    rw [TangleWord.weight_whisker, weight_crossRows]
    rfl
  · change ((crossRows dual' false (f a) (f b)).whisker [] [] (by simp) (by simp)).weight β = _
    rw [TangleWord.weight_whisker, weight_crossRows]
    exact prod_map_prod_map_inv β (f a) (f b)
  · change ((cupRow dual' (f a)).whisker [] [] (by simp) (by simp [hf])).weight β = _
    rw [TangleWord.weight_whisker, weight_cupRow]
    rfl
  · change ((capRow dual' (f a)).whisker [] [] (by simp [hf]) (by simp)).weight β = _
    rw [TangleWord.weight_whisker, weight_capRow]
    rfl

/-- The weight of a word in which every strand is replaced by a row of parallel strands, the
strand labelled `a` by the row `f a`, is the weight of the word for the function whose value at
two labels is the product of the values of `β` on their two rows. -/
theorem weight_cable (β : N → N → k) (f : M → List N)
    (hf : ∀ a, f (dual a) = dualRow dual' (f a)) {r r' : List M} (w : TangleWord dual r r') :
    (cable f hf w).weight β =
      w.weight fun a b => ((f a).map fun i => ((f b).map fun j => β i j).prod).prod := by
  obtain ⟨l, hl⟩ := w
  change ((l.flatMap fun t => ((cableLetter f hf t.2.1).whisker (t.1.flatMap f)
    (t.2.2.flatMap f) rfl rfl).1).map fun t => t.2.1.weight β).prod =
      (l.map fun t => t.2.1.weight fun a b =>
        ((f a).map fun i => ((f b).map fun j => β i j).prod).prod).prod
  clear hl
  induction l with
  | nil => rfl
  | cons t l ih =>
    rw [List.flatMap_cons, List.map_append, List.prod_append, ih, List.map_cons,
      List.prod_cons, ← weight_cableLetter β f hf t.2.1,
      ← TangleWord.weight_whisker β (t.1.flatMap f) (t.2.2.flatMap f)
        (cableLetter f hf t.2.1) rfl rfl]
    rfl

/-- The dual of a row of two labels. -/
theorem dualRow_pair (a b : N) : dualRow dual' [a, b] = [dual' b, dual' a] :=
  rfl

/-- The dual of the dual of a row is the row, for an involution. -/
theorem dualRow_dualRow (hd : ∀ a, dual' (dual' a) = a) (l : List N) :
    dualRow dual' (dualRow dual' l) = l := by
  simp [dualRow, Function.comp_def, hd]

/-- In the crossing of two rows every strand of the first row crosses over every strand of the
second row once: with the weight `2` at every crossing `X₊` the weight is `2 ^ (m * n)`. -/
theorem weight_crossRows_crossing (u v : List N) :
    (crossRows dual' true u v).weight (fun _ _ => (2 : k)) = 2 ^ (u.length * v.length) := by
  rw [weight_crossRows, mul_comm, pow_mul]
  simp

/-- In the crossing of two rows by crossings `X₋` every strand of the first row crosses under
every strand of the second row once. -/
theorem weight_crossRows_crossingInv (u v : List N) :
    (crossRows dual' false u v).weight (fun _ _ => (2 : k)) =
      2⁻¹ ^ (u.length * v.length) := by
  rw [weight_crossRows, mul_comm, pow_mul]
  simp

/-- The crossing of two rows of one strand each is one crossing, beside no other strand. -/
theorem crossRows_single (a b : N) :
    (crossRows dual' true [a] [b]).1 = [([], TangleLetter.crossing a b, [])] ∧
      (crossRows dual' false [a] [b]).1 = [([], TangleLetter.crossingInv a b, [])] :=
  ⟨rfl, rfl⟩

/-- The crossing of a row of two strands over one strand: the right strand of the row crosses
first. -/
theorem crossRows_pair_single (a b c : N) :
    (crossRows dual' true [a, b] [c]).1 =
      [([a], TangleLetter.crossing b c, []), ([], TangleLetter.crossing a c, [b])] :=
  rfl

/-- The nested cups and caps of a row of two strands. -/
theorem cupRow_pair (a b : N) :
    (cupRow dual' [a, b]).1 =
        [([], TangleLetter.cup a, []), ([a], TangleLetter.cup b, [dual' a])] ∧
      (capRow dual' [a, b]).1 =
        [([a], TangleLetter.cap b, [dual' a]), ([], TangleLetter.cap a, [])] :=
  ⟨rfl, rfl⟩

/-- The cable of the empty word is the empty word. -/
theorem cable_nil (f : M → List N) (hf : ∀ a, f (dual a) = dualRow dual' (f a)) (r : List M) :
    cable f hf (TangleWord.nil r) = TangleWord.nil (r.flatMap f) :=
  rfl

/-- The cable of a word by rows of one strand each is the word with its labels changed. -/
theorem cable_single (f : M → N) (hf : ∀ a, f (dual a) = dual' (f a)) {r r' : List M}
    (w : TangleWord dual r r') :
    (cable (fun a => [f a]) (fun a => congrArg (fun b => [b]) (hf a)) w).1 = (w.map f hf).1 := by
  have key : ∀ (g : TangleLetter M) (P S : List N),
      ((cableLetter (dual := dual) (dual' := dual') (fun a => [f a])
        (fun a => congrArg (fun b => [b]) (hf a)) g).whisker P S rfl rfl).1 =
          [(P, g.map f, S)] := by
    intro g P S
    rcases g with ⟨a, b⟩ | ⟨a, b⟩ | a | a <;>
      exact congrArg (fun P' => [(P', _, S)]) (List.append_nil P)
  obtain ⟨l, hl⟩ := w
  change (l.flatMap fun t => ((cableLetter (fun a => [f a]) _ t.2.1).whisker
    (t.1.flatMap fun a => [f a]) (t.2.2.flatMap fun a => [f a]) rfl rfl).1) =
      l.map fun t => (t.1.map f, t.2.1.map f, t.2.2.map f)
  clear hl
  induction l with
  | nil => rfl
  | cons t l ih =>
    rw [List.flatMap_cons, ih, key, List.map_cons, List.map_eq_flatMap (l := t.1),
      List.map_eq_flatMap (l := t.2.2)]
    rfl

end Weight

/-! ### Ribbons -/

section Ribbons

variable {L : Type u} (dual : L → L)

/-- The unknot with the label or mark `m`: a cup and a cap. -/
def loop (m : L ⊕ Bool) : TangleWord (Sum.map dual not) [] [] :=
  .cons [] (.cup m) [] rfl rfl (.cons [] (.cap m) [] rfl rfl (.nil []))

/-- The closure of the braid `σ₁ᵏ` on two strands with the labels or marks `m` and `m'`, for
`k = 2` the Hopf link: two nested cups, the two strands on the left crossing twice, and two
nested caps. -/
def link (m m' : L ⊕ Bool) : TangleWord (Sum.map dual not) [] [] :=
  .cons [] (.cup m) [] rfl rfl <|
    .cons [m] (.cup m') [Sum.map dual not m] rfl rfl <|
      .cons [] (.crossing m m') [Sum.map dual not m', Sum.map dual not m] rfl rfl <|
        .cons [] (.crossing m' m) [Sum.map dual not m', Sum.map dual not m] rfl rfl <|
          .cons [m] (.cap m') [Sum.map dual not m] rfl rfl <|
            .cons [] (.cap m) [] rfl rfl (.nil [])

/-- The trefoil with the label or mark `m`: the closure of the braid `σ₁³` on two strands. -/
def trefoil (m : L ⊕ Bool) : TangleWord (Sum.map dual not) [] [] :=
  .cons [] (.cup m) [] rfl rfl <|
    .cons [m] (.cup m) [Sum.map dual not m] rfl rfl <|
      .cons [] (.crossing m m) [Sum.map dual not m, Sum.map dual not m] rfl rfl <|
        .cons [] (.crossing m m) [Sum.map dual not m, Sum.map dual not m] rfl rfl <|
          .cons [] (.crossing m m) [Sum.map dual not m, Sum.map dual not m] rfl rfl <|
            .cons [m] (.cap m) [Sum.map dual not m] rfl rfl <|
              .cons [] (.cap m) [] rfl rfl (.nil [])

/-- The ends of the empty word that are marked are its ribbons. -/
theorem ribbons_nil (r : List (L ⊕ Bool)) :
    ribbons (TangleWord.nil r : TangleWord (Sum.map dual not) r r) = r.countP Sum.isRight :=
  rfl

/-- A marked strand is one ribbon, a strand with a label none. -/
theorem ribbons_strand (a : L) :
    ribbons (TangleWord.nil [Sum.inr false] : TangleWord (Sum.map dual not) _ _) = 1 ∧
      ribbons (TangleWord.nil [Sum.inl a] : TangleWord (Sum.map dual not) _ _) = 0 :=
  ⟨rfl, rfl⟩

/-- The marked unknot is one ribbon, the unknot with a label none. -/
theorem ribbons_loop (a : L) :
    ribbons (loop dual (Sum.inr false)) = 1 ∧ ribbons (loop dual (Sum.inl a)) = 0 :=
  ⟨rfl, rfl⟩

/-- Two marked unknots, one above the other, are two ribbons. -/
theorem ribbons_loop_comp_loop :
    ribbons ((loop dual (Sum.inr false)).comp (loop dual (Sum.inr false))) = 2 :=
  rfl

/-- The Hopf link with both components marked has two ribbons, with one component marked one,
with none marked none. -/
theorem ribbons_link (a b : L) :
    ribbons (link dual (Sum.inr false) (Sum.inr false)) = 2 ∧
      ribbons (link dual (Sum.inr false) (Sum.inl a)) = 1 ∧
        ribbons (link dual (Sum.inl a) (Sum.inr true)) = 1 ∧
          ribbons (link dual (Sum.inl a) (Sum.inl b)) = 0 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The marked trefoil is one ribbon. -/
theorem ribbons_trefoil : ribbons (trefoil dual (Sum.inr false)) = 1 :=
  rfl

/-- A marked cup and a marked cap are one ribbon each, and so is a marked strand with a
zigzag, a cup on its right followed by a cap on its left. -/
theorem ribbons_cup_cap :
    ribbons (TangleWord.cons [] (.cup (Sum.inr false)) [] rfl rfl
        (.nil _) : TangleWord (Sum.map dual not) [] _) = 1 ∧
      ribbons (TangleWord.cons [] (.cap (Sum.inr false)) [] rfl rfl
        (.nil _) : TangleWord (Sum.map dual not) _ []) = 1 ∧
      ribbons (TangleWord.cons [Sum.inr false] (.cup (Sum.inr true)) []
        rfl rfl (.cons [] (.cap (Sum.inr false)) [Sum.inr false] rfl rfl
          (.nil _)) : TangleWord (Sum.map dual not) [Sum.inr false] [Sum.inr false]) = 1 :=
  ⟨rfl, rfl, rfl⟩

/-- The two-cable of the unknot, two nested cups and two nested caps, has two ribbons. -/
theorem ribbons_cupRow_comp_capRow :
    ribbons ((cupRow (Sum.map dual not) [Sum.inr false, Sum.inr false]).comp
      (capRow (Sum.map dual not) [Sum.inr false, Sum.inr false])) = 2 :=
  rfl

/-- The closure of a braid word on three marked strands, with labels in `Unit`: three nested
cups, the braid word on the three strands on the left, and three nested caps. -/
def closure (b : TangleWord (Sum.map (id : Unit → Unit) not)
    [Sum.inr false, Sum.inr false, Sum.inr false]
    [Sum.inr false, Sum.inr false, Sum.inr false]) :
    TangleWord (Sum.map (id : Unit → Unit) not) [] [] :=
  (cupRow _ [Sum.inr false, Sum.inr false, Sum.inr false]).comp
    ((b.whisker [] [Sum.inr true, Sum.inr true, Sum.inr true] rfl rfl).comp
      (capRow _ [Sum.inr false, Sum.inr false, Sum.inr false]))

/-- The closures of the braids `1`, `σ₁`, `σ₂⁻¹`, `σ₁σ₂` and `σ₁σ₂σ₁` on three marked strands
have three, two, two, one and two ribbons: as many as the permutation of the braid has
cycles. -/
theorem ribbons_closure :
    ribbons (closure (.nil _)) = 3 ∧
      ribbons (closure (.cons [] (.crossing (Sum.inr false) (Sum.inr false)) [Sum.inr false]
        rfl rfl (.nil _))) = 2 ∧
      ribbons (closure (.cons [Sum.inr false] (.crossingInv (Sum.inr false) (Sum.inr false)) []
        rfl rfl (.nil _))) = 2 ∧
      ribbons (closure (.cons [] (.crossing (Sum.inr false) (Sum.inr false)) [Sum.inr false]
        rfl rfl (.cons [Sum.inr false] (.crossing (Sum.inr false) (Sum.inr false)) [] rfl rfl
          (.nil _)))) = 1 ∧
      ribbons (closure (.cons [] (.crossing (Sum.inr false) (Sum.inr false)) [Sum.inr false]
        rfl rfl (.cons [Sum.inr false] (.crossing (Sum.inr false) (Sum.inr false)) [] rfl rfl
          (.cons [] (.crossing (Sum.inr false) (Sum.inr false)) [Sum.inr false] rfl rfl
            (.nil _))))) = 2 := by
  decide

/-- The rows of the two-cable of the marked ribbons, with labels in `Unit`: a marked strand
becomes two marked strands, a strand with a label is kept. -/
def double : Unit ⊕ Bool → List (Unit ⊕ Bool)
  | .inl a => [.inl a]
  | .inr b => [.inr b, .inr b]

theorem double_dual (a : Unit ⊕ Bool) :
    double (Sum.map id not a) = dualRow (Sum.map (id : Unit → Unit) not) (double a) := by
  rcases a with a | _ | _ <;> rfl

/-- The two-cables of the marked unknot and of the marked trefoil have two ribbons, that of the
Hopf link with two marked components four, with one marked component two. -/
theorem ribbons_cable_double :
    ribbons (cable double double_dual (loop id (Sum.inr false))) = 2 ∧
      ribbons (cable double double_dual (trefoil id (Sum.inr false))) = 2 ∧
      ribbons (cable double double_dual (link id (Sum.inr false) (Sum.inr false))) = 4 ∧
      ribbons (cable double double_dual (link id (Sum.inr false) (Sum.inl ()))) = 2 := by
  decide

/-- In a two-cable a crossing of two marked strands becomes four crossings of the same kind, a
crossing of a marked strand with another strand two, and a cup or a cap of a marked strand two
cups or caps: the two-cable of the trefoil has twelve crossings `X₊`, that of the Hopf link with
one marked component four crossings `X₊` and ten simple tangles, and that of a crossing `X₋`
of two marked strands four crossings `X₋`. -/
theorem writhe_cable_double :
    writhe (cable double double_dual (trefoil id (Sum.inr false))) = 12 ∧
      writhe (cable double double_dual (link id (Sum.inr false) (Sum.inl ()))) = 4 ∧
      length (cable double double_dual (link id (Sum.inr false) (Sum.inl ()))) = 10 ∧
      writhe (cable double double_dual (TangleWord.cons []
        (TangleLetter.crossingInv (Sum.inr false) (Sum.inr false)) [] rfl rfl (.nil _) :
          TangleWord (Sum.map id not) [Sum.inr false, Sum.inr false] _)) = -4 := by
  decide

/-- A word without marks has no marked ribbon. -/
theorem ribbons_map_inl {r r' : List L} (E : TangleWord dual r r') :
    ribbons (E.map Sum.inl fun _ => rfl : TangleWord (Sum.map dual not) _ _) = 0 := by
  have key : ∀ (l : List (List L × TangleLetter L × List L)) (ids : List ℕ) (n : ℕ),
      ((l.map fun t => (t.1.map (Sum.inl : L → L ⊕ Bool), t.2.1.map (Sum.inl : L → L ⊕ Bool),
        t.2.2.map (Sum.inl : L → L ⊕ Bool))).foldl
          (fun σ t => ribbonsStep t.2.1 t.1.length σ) (ids, n, 0)).2.2 = 0 := by
    intro l
    induction l with
    | nil => exact fun _ _ => rfl
    | cons t l ih =>
      intro ids n
      obtain ⟨p, g, s⟩ := t
      rcases g with ⟨a, b⟩ | ⟨a, b⟩ | a | a <;> exact ih _ _
  rw [ribbons, show (r.map Sum.inl).countP Sum.isRight = 0 by simp]
  exact key E.1 _ _

end Ribbons

/-! ### The element of a pairing that corresponds to the identity -/

section DualElement

variable {V V' : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  [AddCommGroup V'] [Module k V']

omit [FiniteDimensional k V] in
/-- Contracting the second factor of an element of `V ⊗ V*` with a vector `w` of `V` applies to
`w` the endomorphism of `V` that the element stands for. -/
theorem rid_lTensor_applyₗ (c : V ⊗[k] Module.Dual k V) (w : V) :
    TensorProduct.rid k V (LinearMap.lTensor V (LinearMap.applyₗ w) c) =
      dualTensorHom k V V (TensorProduct.comm k V (Module.Dual k V) c) w := by
  induction c using TensorProduct.induction_on with
  | zero => simp
  | tmul v f => simp
  | add a b ha hb => simp [ha, hb]

/-- The coevaluation of `V` stands for the identity of `V`. -/
theorem dualTensorHom_comm_coevaluation :
    dualTensorHom k V V (TensorProduct.comm k V (Module.Dual k V) (coevaluation k V 1)) =
      LinearMap.id := by
  refine LinearMap.ext fun w => ?_
  rw [coevaluation_apply_one]
  simp only [map_sum, TensorProduct.comm_tmul, LinearMap.sum_apply, dualTensorHom_apply,
    Module.Basis.coord_apply, LinearMap.id_apply]
  exact (Module.Basis.ofVectorSpace k V).sum_repr w

theorem dualElement_apply (B : V →ₗ[k] V' →ₗ[k] k) [B.IsPerfPair] :
    dualElement B =
      LinearMap.lTensor V B.flip.toPerfPair.symm.toLinearMap (coevaluation k V 1) :=
  rfl

omit [FiniteDimensional k V] in
/-- Contracting the second factor of an element `c` of `V ⊗ V'` with a vector `w` of `V` by a
perfect pairing `B` applies to `w` the endomorphism of `V` that `c` stands for when `B`
identifies `V'` with the dual of `V`. -/
theorem rid_lTensor_eq_dualTensorHom (B : V →ₗ[k] V' →ₗ[k] k) [B.IsPerfPair] (c : V ⊗[k] V')
    (w : V) :
    TensorProduct.rid k V (LinearMap.lTensor V (B w) c) =
      dualTensorHom k V V (TensorProduct.comm k V (Module.Dual k V)
        (LinearMap.lTensor V B.flip.toPerfPair.toLinearMap c)) w := by
  rw [← rid_lTensor_applyₗ, ← LinearMap.lTensor_comp_apply]
  rfl

/-- The element of a perfect pairing `B` stands for the identity of `V`. -/
theorem dualTensorHom_dualElement (B : V →ₗ[k] V' →ₗ[k] k) [B.IsPerfPair] :
    dualTensorHom k V V (TensorProduct.comm k V (Module.Dual k V)
      (LinearMap.lTensor V B.flip.toPerfPair.toLinearMap (dualElement B))) = LinearMap.id := by
  have h : B.flip.toPerfPair.toLinearMap ∘ₗ B.flip.toPerfPair.symm.toLinearMap = LinearMap.id :=
    LinearMap.ext fun f => B.flip.toPerfPair.apply_symm_apply f
  rw [dualElement_apply, ← LinearMap.lTensor_comp_apply, h, LinearMap.lTensor_id,
    LinearMap.id_apply, dualTensorHom_comm_coevaluation]

/-- The element `dualElement B` of a perfect pairing `B` is the only element `c` of `V ⊗ V'`
whose contraction with every vector `w` of `V` is `w`: the one that corresponds to the identity
of `V`. -/
theorem dualElement_eq_iff (B : V →ₗ[k] V' →ₗ[k] k) [B.IsPerfPair] (c : V ⊗[k] V') :
    dualElement B = c ↔ ∀ w, TensorProduct.rid k V (LinearMap.lTensor V (B w) c) = w := by
  constructor
  · rintro rfl w
    rw [rid_lTensor_eq_dualTensorHom, dualTensorHom_dualElement, LinearMap.id_apply]
  · intro hc
    have h1 : dualTensorHom k V V (TensorProduct.comm k V (Module.Dual k V)
        (LinearMap.lTensor V B.flip.toPerfPair.toLinearMap c)) =
        dualTensorHom k V V (TensorProduct.comm k V (Module.Dual k V)
          (LinearMap.lTensor V B.flip.toPerfPair.toLinearMap (dualElement B))) := by
      rw [dualTensorHom_dualElement]
      exact LinearMap.ext fun w => (rid_lTensor_eq_dualTensorHom B c w).symm.trans (hc w)
    exact ((LinearEquiv.lTensor V B.flip.toPerfPair).injective
      ((TensorProduct.comm k V (Module.Dual k V)).injective
        ((dualTensorHomEquiv k V V).injective h1))).symm

/-- The pairing of the element of a perfect pairing is the dimension of `V`, the trace of the
identity. -/
theorem lift_dualElement (B : V →ₗ[k] V' →ₗ[k] k) [B.IsPerfPair] :
    TensorProduct.lift B (dualElement B) = Module.finrank k V := by
  have key : ∀ c : V ⊗[k] V', TensorProduct.lift B c =
      LinearMap.trace k V (dualTensorHom k V V (TensorProduct.comm k V (Module.Dual k V)
        (LinearMap.lTensor V B.flip.toPerfPair.toLinearMap c))) := by
    intro c
    induction c using TensorProduct.induction_on with
    | zero => simp
    | tmul v v' =>
      rw [LinearMap.lTensor_tmul, TensorProduct.comm_tmul, LinearMap.trace_eq_contract_apply,
        contractLeft_apply]
      rfl
    | add a b ha hb => simp only [map_add, ha, hb]
  rw [key, dualTensorHom_dualElement, LinearMap.trace_id]

/-- Example in dimension `2`: the pairing of the element of the evaluation pairing of `k²` with
its dual is `2`. -/
theorem lift_dualElement_dualEval :
    TensorProduct.lift (Module.Dual.eval k (Fin 2 → k))
      (dualElement (Module.Dual.eval k (Fin 2 → k))) = 2 := by
  rw [lift_dualElement, Module.finrank_fin_fun, Nat.cast_ofNat]

/-- Example: the element of the pairing `(a, b) ↦ c * a * b` of `k` with itself, for `c ≠ 0`,
is `1 ⊗ c⁻¹`. -/
theorem dualElement_smul_mul {c : k} (hc : c ≠ 0) [(c • LinearMap.mul k k).IsPerfPair] :
    dualElement (c • LinearMap.mul k k) = (1 : k) ⊗ₜ[k] c⁻¹ := by
  refine (dualElement_eq_iff _ _).2 fun w => ?_
  simp only [LinearMap.smul_apply, LinearMap.mul_apply', LinearMap.lTensor_tmul,
    TensorProduct.rid_tmul, smul_eq_mul, mul_one]
  rw [mul_left_comm, mul_inv_cancel₀ hc, mul_one]

/-- The pairing `(a, b) ↦ c * a * b` of `k` with itself is perfect for `c ≠ 0`. -/
theorem isPerfPair_smul_mul {c : k} (hc : c ≠ 0) : (c • LinearMap.mul k k).IsPerfPair :=
  LinearMap.IsPerfPair.of_injective
    (fun a b h => by
      have h1 := LinearMap.congr_fun h 1
      simpa [hc] using h1)
    (fun a b h => by
      have h1 := LinearMap.congr_fun h 1
      simpa [hc] using h1)

end DualElement

section Group

variable {M : Type u} {dual : M → M} {G : Type} [CommGroup G]

/-- A function multiplicative in its first argument takes the product of a nonempty row to the
product of its values. -/
theorem prod_map_left (β : G → G → k) (h₁ : ∀ a b c, β (a * b) c = β a c * β b c) {u : List G}
    (hu : u ≠ []) (c : G) : (u.map fun a => β a c).prod = β u.prod c := by
  induction u with
  | nil => exact absurd rfl hu
  | cons a u ih =>
    cases u with
    | nil => simp
    | cons b u =>
      rw [List.map_cons, List.prod_cons, ih (List.cons_ne_nil b u), ← h₁, ← List.prod_cons]

/-- A function multiplicative in its second argument takes the product of a nonempty row to the
product of its values. -/
theorem prod_map_right (β : G → G → k) (h₂ : ∀ a b c, β a (b * c) = β a b * β a c) {v : List G}
    (hv : v ≠ []) (a : G) : (v.map fun b => β a b).prod = β a v.prod :=
  prod_map_left (fun b a => β a b) (fun b c a => h₂ a b c) hv a

/-- For a function `β` of two labels in a commutative group that is multiplicative in each
argument, the product of its values on two nonempty rows is its value at their products. -/
theorem prod_map_prod_map (β : G → G → k) (h₁ : ∀ a b c, β (a * b) c = β a c * β b c)
    (h₂ : ∀ a b c, β a (b * c) = β a b * β a c) {u v : List G} (hu : u ≠ []) (hv : v ≠ []) :
    (u.map fun i => (v.map fun j => β i j).prod).prod = β u.prod v.prod := by
  simp only [prod_map_right β h₂ hv]
  exact prod_map_left β h₁ hu _

/-- The product of the row that replaces a strand of a tangle with a marked ribbon is the label
of the strand when the ribbon is labelled by the product of the row. -/
theorem prod_cableLabel (l : List G) (a : G ⊕ Bool) :
    (cableLabel (fun a : G => a⁻¹) l a).prod = ribbonLabel (fun a : G => a⁻¹) l.prod a := by
  rcases a with a | _ | _
  · simp [cableLabel, ribbonLabel]
  · rfl
  · simp [cableLabel, ribbonLabel, dualRow, List.prod_reverse, List.prod_inv]

/-- For a function `β` of two labels in a commutative group that is multiplicative in each
argument, the weight of a word with its marked ribbon replaced by parallel copies labelled by
a nonempty row `l` is its weight with the product of `l` on the ribbon. -/
theorem weight_ribbonCable (β : G → G → k) (h₁ : ∀ a b c, β (a * b) c = β a c * β b c)
    (h₂ : ∀ a b c, β a (b * c) = β a b * β a c) {l : List G} (hl : l ≠ [])
    {r r' : List (G ⊕ Bool)} (D : TangleWord (Sum.map (fun a : G => a⁻¹) not) r r') :
    (ribbonCable inv_inv l D).weight β = (label inv_inv l.prod D).weight β := by
  have hne : ∀ a : G ⊕ Bool, cableLabel (fun a : G => a⁻¹) l a ≠ [] := by
    rintro (a | _ | _)
    · exact List.cons_ne_nil a []
    · exact hl
    · simpa [cableLabel, dualRow] using hl
  rw [ribbonCable, label, TangleWord.weight_map, weight_cable]
  simp only [prod_map_prod_map β h₁ h₂ (hne _) (hne _), prod_cableLabel]

variable [DecidableEq G]

omit [DecidableEq G] in
/-- The weight of the two-cable of a marked strand crossing over a strand labelled `c`, and of
that crossing with a label on the marked strand. -/
theorem weight_crossing_left (β : G → G → k) (a b c y : G) :
    (ribbonCable inv_inv [a, b] (TangleWord.cons [] (TangleLetter.crossing (Sum.inr false)
        (Sum.inl c)) [] rfl rfl (TangleWord.nil _) :
          TangleWord (Sum.map (fun a : G => a⁻¹) not) _ _)).weight β = β a c * β b c ∧
      (label inv_inv y (TangleWord.cons [] (TangleLetter.crossing (Sum.inr false)
        (Sum.inl c)) [] rfl rfl (TangleWord.nil _) :
          TangleWord (Sum.map (fun a : G => a⁻¹) not) _ _)).weight β = β y c := by
  constructor
  · rw [ribbonCable, weight_cable, TangleWord.weight_cons, TangleWord.weight_nil]
    simp [TangleLetter.weight, cableLabel]
  · rw [label, TangleWord.weight_map, TangleWord.weight_cons, TangleWord.weight_nil]
    simp [TangleLetter.weight, ribbonLabel]

omit [DecidableEq G] in
/-- The weight of the two-cable of a marked strand crossing under a strand labelled `c`, and of
that crossing with a label on the marked strand. -/
theorem weight_crossing_right (β : G → G → k) (a b c y : G) :
    (ribbonCable inv_inv [a, b] (TangleWord.cons [] (TangleLetter.crossing (Sum.inl c)
        (Sum.inr false)) [] rfl rfl (TangleWord.nil _) :
          TangleWord (Sum.map (fun a : G => a⁻¹) not) _ _)).weight β = β c a * β c b ∧
      (label inv_inv y (TangleWord.cons [] (TangleLetter.crossing (Sum.inl c)
        (Sum.inr false)) [] rfl rfl (TangleWord.nil _) :
          TangleWord (Sum.map (fun a : G => a⁻¹) not) _ _)).weight β = β c y := by
  constructor
  · rw [ribbonCable, weight_cable, TangleWord.weight_cons, TangleWord.weight_nil]
    simp [TangleLetter.weight, cableLabel]
  · rw [label, TangleWord.weight_map, TangleWord.weight_cons, TangleWord.weight_nil]
    simp [TangleLetter.weight, ribbonLabel]

end Group

section Consequences

variable {L : Type u} [DecidableEq L] {dual : L → L} {one : L}

omit [DecidableEq L] in
/-- The other orientation of the ribbon: exchanging the two marks is the same as reading the row
`l` as `l*` and the label `y` as `ŷ`. -/
theorem reversed_ribbon (hd : ∀ a, dual (dual a) = a) (l : List L) (y : L) (m : L ⊕ Bool) :
    cableLabel dual l (Sum.map id not m) = cableLabel dual (dualRow dual l) m ∧
      ribbonLabel dual y (Sum.map id not m) = ribbonLabel dual (dual y) m := by
  rcases m with a | _ | _
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨(dualRow_dualRow hd l).symm, (hd y).symm⟩

end Consequences

end CablingSanity

end FusionRules
