/-
Type DA bimodules over the algebras of slices, by their maps on all elements.
-/
import Canon.Lemmas.BorderedKnot.SliceAlgebraLaws
import Canon.Lemmas.Checks.BorderedKnot.MultilinearOperations
import Canon.Lemmas.Checks.BorderedKnot.SliceIdempotents

/-!
# Type DA bimodules by their maps on all elements

Ozsváth and Szabó define a type DA bimodule by maps `δ¹` on the tensor products, over the
idempotents, of a bimodule with copies of the incoming algebra.  Here their definition is written
down for a bimodule with a finite basis, with the structure equation, strict units and gradings, and
it is shown to be the condition on pure elements that this library asks for.

## Main definitions

* `Checks.BorderedKnot.IsTypeDA X δ`: the maps `δ` form a type DA bimodule on the generators of `X`.

## Main results

* `Checks.BorderedKnot.isDABimodule_iff_exists_isTypeDA`: the two definitions agree.

## See more

* P. Ozsváth, Z. Szabó, *Kauffman states, bordered algebras, and a bigraded knot invariant*,
  section 2
-/

open BorderedKnot SliceAlgebra
open BorderedKnot.DAOperations (Composable)
open Checks.SliceIdempotents

namespace Checks.BorderedKnot

variable {m k : ℕ} {S : Finset ℕ} {V : Type*} [AddCommGroup V] [Module SliceField V]

/-- The extension of a function of lists only takes values on lists of terms. -/
theorem extendList_mem {f : List (PureElement m k S) → V} {N : Submodule SliceField V}
    {bs : List (SliceAlgebra m k S)}
    (h : ∀ as, List.Forall₂ (fun a b => coeff b a ≠ 0) as bs → f as ∈ N) : extendList f bs ∈ N := by
  induction bs generalizing f with
  | nil => exact h [] .nil
  | cons b bs ih =>
    rw [extendList_cons]
    refine Submodule.sum_mem _ fun p hp => N.smul_mem _ (ih fun as has => h _ (.cons ?_ has))
    exact Finsupp.mem_support_iff.1 hp

theorem extendList_eq_zero {f : List (PureElement m k S) → V} {bs : List (SliceAlgebra m k S)}
    (h : ∀ as, List.Forall₂ (fun a b => coeff b a ≠ 0) as bs → f as = 0) : extendList f bs = 0 :=
  (Submodule.mem_bot SliceField).1 (extendList_mem fun as has => (h as has : f as ∈ ⊥))

theorem coeff_basisElem_ne_zero {p q : PureElement m k S} (h : coeff (basisElem p) q ≠ 0) :
    p = q := by
  by_contra hne
  exact h (Finsupp.single_eq_of_ne (Ne.symm hne))

theorem left_eq_of_coeff_ne_zero {s : IdemState m k} {b : SliceAlgebra m k S}
    {p : PureElement m k S} (h : coeff (idempotent s * b) p ≠ 0) : p.left = s := by
  obtain ⟨q, r, hq, -, hp⟩ := exists_mul_of_coeff_ne_zero h
  rw [(PureElement.of_mul_eq_some hp).2.2.1, ← coeff_basisElem_ne_zero hq]
  rfl

theorem right_eq_of_coeff_ne_zero {s : IdemState m k} {b : SliceAlgebra m k S}
    {p : PureElement m k S} (h : coeff (b * idempotent s) p ≠ 0) : p.right = s := by
  obtain ⟨q, r, -, hr, hp⟩ := exists_mul_of_coeff_ne_zero h
  rw [(PureElement.of_mul_eq_some hp).2.2.2.1, ← coeff_basisElem_ne_zero hr]
  rfl

theorem exists_idem_of_coeff_ne_zero {p : PureElement m k S} (h : coeff 1 p ≠ 0) :
    ∃ s, PureElement.idem s = p := by
  rw [one_def, coeff_eq, map_sum, Finsupp.finsetSum_apply] at h
  obtain ⟨s, -, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨s, coeff_basisElem_ne_zero hs⟩

theorem map_eq_map_of_forall₂ {α : Type*} {f : PureElement m k S → α}
    {bs : List (SliceAlgebra m k S × α)} (h : ∀ b ∈ bs, ∀ p, coeff b.1 p ≠ 0 → f p = b.2)
    {as : List (PureElement m k S)}
    (has : List.Forall₂ (fun a b => coeff b a ≠ 0) as (bs.map Prod.fst)) :
    as.map f = bs.map Prod.snd := by
  induction bs generalizing as with
  | nil =>
    cases has
    rfl
  | cons b bs ih =>
    cases has with
    | cons ha has =>
      exact congrArg₂ _ (h b (by simp) _ ha) (ih (fun c hc => h c (by simp [hc])) has)

theorem right_eq_left_of_composable {s t : IdemState m k} {l l' : List (PureElement m k S)}
    {a c : PureElement m k S} (h : Composable s (l ++ a :: c :: l') t) : a.right = c.left := by
  induction l generalizing s with
  | nil => exact h.2.1.symm
  | cons b l ih => exact ih h.2

theorem right_eq_of_composable {s t : IdemState m k} {l : List (PureElement m k S)}
    {a : PureElement m k S} (h : Composable s (l ++ [a]) t) : a.right = t := by
  induction l generalizing s with
  | nil => exact h.2
  | cons b l ih => exact ih h.2

theorem composable_of_forall {s t : IdemState m k} {as : List (PureElement m k S)}
    (h₀ : as = [] → s = t) (h₁ : ∀ a l, as = a :: l → a.left = s)
    (h₂ : ∀ l a c l', as = l ++ a :: c :: l' → a.right = c.left)
    (h₃ : ∀ l a, as = l ++ [a] → a.right = t) : Composable s as t := by
  induction as generalizing s with
  | nil => exact h₀ rfl
  | cons a as ih =>
    exact ⟨h₁ a as rfl, ih (fun h => h₃ [] a (congrArg _ h))
      (fun c l h => (h₂ [] a c l (congrArg _ h)).symm) (fun l b c l' h => h₂ (a :: l) b c l'
        (congrArg _ h)) fun l b h => h₃ (a :: l) b (congrArg _ h)⟩

variable {m₂ k₂ m₁ k₁ : ℕ} {S₂ S₁ : Finset ℕ}

/-- **Strictly unital, graded type DA bimodules as the source defines them**, on a bimodule with the
finite basis `X.Gen` over the idempotents of the two algebras.  The coefficient of `y` in
`δ¹(x ⊗ b₁ ⊗ … ⊗ bₗ)` is `δ x [b₁, …, bₗ] y`, for maps of bimodules `δ¹` from the tensor products of
`X` with copies of the incoming algebra to that of the outgoing algebra with `X`, all over
idempotents. -/
structure IsTypeDA (X : DAOperations m₂ k₂ S₂ m₁ k₁ S₁)
    (δ : X.Gen → List (SliceAlgebra m₁ k₁ S₁) → X.Gen → SliceAlgebra m₂ k₂ S₂) : Prop where
  /-- The maps are linear in every element. -/
  isLinearMap : ∀ x y l l', IsLinearMap SliceField fun b => δ x (l ++ b :: l') y
  /-- They are linear over the idempotents of the outgoing algebra. -/
  outgoing : ∀ x bs y, idempotent (X.left x) * δ x bs y = δ x bs y
  /-- The values are in the tensor product of the outgoing algebra and `X` over idempotents. -/
  tensor : ∀ x bs y, δ x bs y * idempotent (X.left y) = δ x bs y
  /-- An idempotent passes from the basis element `x` to the first element. -/
  first : ∀ x b bs y s,
    δ x (idempotent s * b :: bs) y = if X.right x = s then δ x (b :: bs) y else 0
  /-- An idempotent passes from one element to the next. -/
  next : ∀ x l b c l' y s,
    δ x (l ++ b * idempotent s :: c :: l') y = δ x (l ++ b :: idempotent s * c :: l') y
  /-- The maps are linear over the idempotents of the incoming algebra. -/
  last : ∀ x l b y s,
    δ x (l ++ [b * idempotent s]) y = if X.right y = s then δ x (l ++ [b]) y else 0
  /-- So is the map without inputs. -/
  last_nil : ∀ x y, X.right x ≠ X.right y → δ x [] y = 0
  /-- The value on a unit alone is `1 ⊗ x`. -/
  unit_self : ∀ x, δ x [1] x = idempotent (X.left x)
  unit_other : ∀ x y, x ≠ y → δ x [1] y = 0
  /-- The value on several elements with a unit among them is zero. -/
  unit_among : ∀ x bs y, 2 ≤ bs.length → 1 ∈ bs → δ x bs y = 0
  /-- On `l` homogeneous elements the Maslov degree goes up by `l - 1`, and the Alexander degree is
  kept. -/
  graded : ∀ x (bs : List (SliceAlgebra m₁ k₁ S₁ × ℤ × ℚ)) y,
    (∀ b ∈ bs, ∀ p, coeff b.1 p ≠ 0 → p.maslov = b.2.1 ∧ p.alexander = b.2.2) →
      ∀ p, coeff (δ x (bs.map Prod.fst) y) p ≠ 0 →
        p.maslov + X.maslov y = X.maslov x + (bs.map fun b => b.2.1).sum + bs.length - 1 ∧
        p.alexander + X.alexander y = X.alexander x + (bs.map fun b => b.2.2).sum
  /-- The structure equation. -/
  structure_eq : ∀ x (bs : List (SliceAlgebra m₁ k₁ S₁)) y,
    differential (δ x bs y) +
      (∑ j : Fin bs.length, δ x (bs.set (j : ℕ) (differential bs[(j : ℕ)])) y) +
      (∑ j : Fin (bs.length - 1), δ x (bs.take (j : ℕ) ++
        ((bs[(j : ℕ)]'(by omega)) * (bs[(j : ℕ) + 1]'(by omega))) :: bs.drop ((j : ℕ) + 2)) y) +
      ∑ j ∈ Finset.range (bs.length + 1), ∑ z, δ x (bs.take j) z * δ z (bs.drop j) y = 0

/-- The maps `δ¹` of operations on pure elements. -/
noncomputable def inputMaps (X : DAOperations m₂ k₂ S₂ m₁ k₁ S₁) (x : X.Gen)
    (bs : List (SliceAlgebra m₁ k₁ S₁)) (y : X.Gen) : SliceAlgebra m₂ k₂ S₂ :=
  extendList (fun as => X.op x as y) bs

section Maps

variable {X : DAOperations m₂ k₂ S₂ m₁ k₁ S₁} (x : X.Gen) (l l' : List (SliceAlgebra m₁ k₁ S₁))
  (b c : SliceAlgebra m₁ k₁ S₁) (y : X.Gen) {s t : IdemState m₁ k₁}

theorem isLinearMap_inputMaps : IsLinearMap SliceField fun b => inputMaps X x (l ++ b :: l') y :=
  isLinearMap_extendList _ l l'

theorem inputMaps_map (as : List (PureElement m₁ k₁ S₁)) :
    inputMaps X x (as.map basisElem) y = X.op x as y :=
  extendList_map _ as

theorem inputMaps_eq_sum_left (h : ∀ t ≠ s, inputMaps X x (l ++ idempotent t * b :: l') y = 0) :
    inputMaps X x (l ++ b :: l') y = inputMaps X x (l ++ idempotent s * b :: l') y := by
  conv_lhs => rw [← one_mul b, ← sum_idempotent, Finset.sum_mul]
  exact (map_sum (isLinearMap_inputMaps x l l' y).mk' _ _).trans
    (Finset.sum_eq_single s (fun t _ ht => h t ht) (by simp))

theorem inputMaps_eq_sum_right (h : ∀ t ≠ s, inputMaps X x (l ++ b * idempotent t :: l') y = 0) :
    inputMaps X x (l ++ b :: l') y = inputMaps X x (l ++ b * idempotent s :: l') y := by
  conv_lhs => rw [← mul_one b, ← sum_idempotent, Finset.mul_sum]
  exact (map_sum (isLinearMap_inputMaps x l l' y).mk' _ _).trans
    (Finset.sum_eq_single s (fun t _ ht => h t ht) (by simp))

variable {x l l' b c y}

theorem inputMaps_eq_zero (hX : X.IsDABimodule) (h : ∀ as,
    List.Forall₂ (fun a b => coeff b a ≠ 0) as l → ¬ Composable (X.right x) as (X.right y)) :
    inputMaps X x l y = 0 :=
  extendList_eq_zero fun as has => by
    by_contra hne
    exact h as has (hX.incoming x as y hne)

theorem inputMaps_first (hX : X.IsDABimodule) (hs : X.right x ≠ s) :
    inputMaps X x (idempotent s * b :: l) y = 0 :=
  inputMaps_eq_zero hX fun as has hc => by
    cases has with
    | cons ha _ => exact hs (hc.1.symm.trans (left_eq_of_coeff_ne_zero ha))

theorem inputMaps_last (hX : X.IsDABimodule) (hs : X.right y ≠ s) :
    inputMaps X x (l ++ [b * idempotent s]) y = 0 :=
  inputMaps_eq_zero hX fun as has hc => by
    have hd := List.forall₂_drop_append _ _ _ has
    rw [← as.take_append_drop l.length] at hc
    generalize as.drop l.length = d at hd hc
    cases hd with
    | cons ha hd =>
      cases hd
      exact hs ((right_eq_of_composable hc).symm.trans (right_eq_of_coeff_ne_zero ha))

theorem inputMaps_next (hX : X.IsDABimodule) (hs : s ≠ t) :
    inputMaps X x (l ++ b * idempotent s :: idempotent t * c :: l') y = 0 :=
  inputMaps_eq_zero hX fun as has hc => by
    have hd := List.forall₂_drop_append _ _ _ has
    rw [← as.take_append_drop l.length] at hc
    generalize as.drop l.length = d at hd hc
    cases hd with
    | cons ha hd =>
      cases hd with
      | cons ha' hd =>
        exact hs ((right_eq_of_coeff_ne_zero ha).symm.trans
          ((right_eq_left_of_composable hc).trans (left_eq_of_coeff_ne_zero ha')))

end Maps

/-- **Type DA bimodules are those of the source**: operations on pure elements satisfy the
conditions of this library if and only if they are the values of maps `δ¹` that form a type DA
bimodule. -/
theorem isDABimodule_iff_exists_isTypeDA (X : DAOperations m₂ k₂ S₂ m₁ k₁ S₁) :
    X.IsDABimodule ↔ ∃ δ, IsTypeDA X δ ∧ ∀ x as y, δ x (as.map basisElem) y = X.op x as y := by
  constructor
  · intro h
    have hunit : ∀ x y, inputMaps X x [1] y = X.op x [PureElement.idem (X.right x)] y := fun x y =>
      (inputMaps_eq_sum_left x [] [] 1 y fun t ht => inputMaps_first h ht.symm).trans <|
        (congrArg (fun b => inputMaps X x [b] y) (mul_one _)).trans (inputMaps_map x y [_])
    refine ⟨inputMaps X, ?_, fun x as y => inputMaps_map x y as⟩
    exact {
      isLinearMap := fun x y l l' => isLinearMap_inputMaps x l l' y
      outgoing := fun x bs y => (extendList_linearMap (mulHom (idempotent (X.left x)))
        (fun as => X.op x as y) bs).symm.trans (congrArg (extendList · bs) (funext fun as =>
          idem_mul_of_left fun b hb => (h.outgoing x as y b hb).1))
      tensor := fun x bs y => by
        rw [inputMaps, mul_eq, ← LinearMap.flip_apply, ← extendList_linearMap]
        refine congrArg (extendList · bs) (funext fun as => ?_)
        rw [LinearMap.flip_apply, ← mul_eq]
        exact mul_idem_of_right fun b hb => (h.outgoing x as y b hb).2
      first := fun x b bs y s => by
        split_ifs with hs
        · exact (inputMaps_eq_sum_left x [] bs b y fun t ht =>
            inputMaps_first h (hs ▸ ht.symm)).symm
        · exact inputMaps_first h hs
      next := fun x l b c l' y s => by
        have := inputMaps_eq_sum_left x (l ++ [b * idempotent s]) l' c y (s := s) fun t ht => by
          rw [List.append_assoc]
          exact inputMaps_next h ht.symm
        rw [List.append_assoc, List.append_assoc] at this
        exact this.trans (inputMaps_eq_sum_right x l _ b y fun t ht => inputMaps_next h ht).symm
      last := fun x l b y s => by
        split_ifs with hs
        · exact (inputMaps_eq_sum_right x l [] b y fun t ht =>
            inputMaps_last h (hs ▸ ht.symm)).symm
        · exact inputMaps_last h hs
      last_nil := fun x y hxy => inputMaps_eq_zero h fun as has hc => by
        cases has
        exact hxy hc
      unit_self := fun x => (hunit x x).trans (h.unit_self x)
      unit_other := fun x y hxy => (hunit x y).trans (h.unit_other x y hxy)
      unit_among := fun x bs y hbs h1 => extendList_eq_zero fun as has => by
        obtain ⟨l, l', rfl⟩ := List.append_of_mem h1
        refine h.unit_among x as y (has.length_eq ▸ hbs) ?_
        have hd := List.forall₂_drop_append _ _ _ has
        have hm : ∀ a ∈ as.drop l.length, a ∈ as := fun a => List.mem_of_mem_drop
        generalize as.drop l.length = d at hd hm
        cases hd with
        | cons ha hd =>
          obtain ⟨s, rfl⟩ := exists_idem_of_coeff_ne_zero ha
          exact ⟨s, hm _ (by simp)⟩
      graded := fun x bs y hb p hp => by
        let N : Submodule SliceField (SliceAlgebra m₂ k₂ S₂) := Finsupp.supported _ _
          {p | p.maslov + X.maslov y = X.maslov x + (bs.map fun b => b.2.1).sum + bs.length - 1 ∧
            p.alexander + X.alexander y = X.alexander x + (bs.map fun b => b.2.2).sum}
        have hN : inputMaps X x (bs.map Prod.fst) y ∈ N := extendList_mem fun as has q hq => by
          have hmap := map_eq_map_of_forall₂ (f := fun a => (a.maslov, a.alexander))
            (fun b hb' p hp => Prod.ext (hb b hb' p hp).1 (hb b hb' p hp).2) has
          have h₁ := congrArg (List.map Prod.fst) hmap
          have h₂ := congrArg (List.map Prod.snd) hmap
          have h₃ := has.length_eq
          simp only [List.map_map, Function.comp_def, List.length_map] at h₁ h₂ h₃
          have hq := Finsupp.mem_support_iff.1 hq
          exact ⟨h₁ ▸ h₃ ▸ h.maslov_op x as y q hq, h₂ ▸ h.alexander_op x as y q hq⟩
        exact hN (Finsupp.mem_support_iff.2 hp)
      structure_eq := (forall_relation_eq_zero_iff X
        (fun x y l l' => isLinearMap_inputMaps x l l' y)
        fun x as y => inputMaps_map x y as).1 h.structure_eq }
  · rintro ⟨δ, h, hδ⟩
    have hz : ∀ x l l' y, δ x (l ++ 0 :: l') y = 0 := fun x l l' y =>
      (h.isLinearMap x y l l').map_zero
    have hgr : ∀ x as y (b : PureElement m₂ k₂ S₂), coeff (X.op x as y) b ≠ 0 →
        b.maslov + X.maslov y = X.maslov x + (as.map PureElement.maslov).sum + as.length - 1 ∧
        b.alexander + X.alexander y = X.alexander x + (as.map PureElement.alexander).sum := by
      intro x as y b hb
      have := h.graded x (as.map fun a => (basisElem a, a.maslov, a.alexander)) y
        (fun c hc p hp => by
          obtain ⟨a, -, rfl⟩ := List.mem_map.1 hc
          rw [coeff_basisElem_ne_zero hp]
          exact ⟨rfl, rfl⟩) b
      simp only [List.map_map, List.length_map, Function.comp_def] at this
      exact this (hδ x as y ▸ hb)
    have hunit : ∀ x y, X.op x [PureElement.idem (X.right x)] y = δ x [1] y := fun x y =>
      (hδ x [_] y).symm.trans <| (congrArg (fun b => δ x [b] y)
        (mul_one (idempotent (X.right x))).symm).trans <| (h.first x 1 [] y _).trans (if_pos rfl)
    exact {
      outgoing := fun x as y b hb => by
        rw [← hδ] at hb
        exact ⟨left_eq_of_coeff_ne_zero (h.outgoing x _ y ▸ hb),
          right_eq_of_coeff_ne_zero (h.tensor x _ y ▸ hb)⟩
      incoming := fun x as y hne => by
        rw [← hδ] at hne
        refine composable_of_forall (fun h₀ => ?_) (fun a l h₁ => ?_) (fun l a c l' h₂ => ?_)
          fun l a h₃ => ?_
        all_goals subst as
        all_goals by_contra hxy
        all_goals refine hne ?_
        · exact h.last_nil x y hxy
        · have := h.first x (basisElem a) (l.map basisElem) y (X.right x)
          rw [if_pos rfl, idempotent_mul_basisElem, if_neg (Ne.symm hxy)] at this
          exact this.symm.trans (hz x [] _ y)
        · have := h.next x (l.map basisElem) (basisElem a) (basisElem c) (l'.map basisElem) y
            a.right
          rw [basisElem_mul_idempotent, if_pos rfl, idempotent_mul_basisElem, if_neg hxy] at this
          rw [List.map_append, List.map_cons, List.map_cons, this, List.append_cons]
          exact hz x _ _ y
        · have := h.last x (l.map basisElem) (basisElem a) y a.right
          rw [basisElem_mul_idempotent, if_pos rfl, if_neg (Ne.symm hxy)] at this
          rw [List.map_append, List.map_singleton, this]
      unit_self := fun x => (hunit x x).trans (h.unit_self x)
      unit_other := fun x y hxy => (hunit x y).trans (h.unit_other x y hxy)
      unit_among := fun x as y has hs => by
        obtain ⟨s, hs⟩ := hs
        obtain ⟨l, l', rfl⟩ := List.append_of_mem hs
        rw [← hδ, List.map_append, List.map_cons]
        cases l' with
        | cons c l' =>
          have := h.next x (l.map basisElem) 1 (basisElem c) (l'.map basisElem) y s
          rw [one_mul] at this
          exact this.trans (h.unit_among _ _ _ (by simp; omega) (by simp))
        | nil =>
          obtain ⟨l, c, rfl⟩ := List.eq_nil_or_concat l |>.resolve_left (by rintro rfl; simp at has)
          have := h.next x (l.map basisElem) (basisElem c) 1 [] y s
          rw [mul_one] at this
          rw [List.concat_eq_append, List.map_append, List.append_assoc]
          exact this.symm.trans (h.unit_among _ _ _ (by simp) (by simp))
      maslov_op := fun x as y b hb => (hgr x as y b hb).1
      alexander_op := fun x as y b hb => (hgr x as y b hb).2
      structure_eq := (forall_relation_eq_zero_iff X h.isLinearMap hδ).2 h.structure_eq }

end Checks.BorderedKnot
