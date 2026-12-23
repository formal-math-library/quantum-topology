/-
The standard isotopies of discs as paths of boxes.
-/
import Canon.Lemmas.FactorizationHomology.DiskRecognition.HalfTurnBoxes
import Canon.Lemmas.FactorizationHomology.DiskRecognition.LabelledBoxes
import Canon.Lemmas.InfinityCat.OperadicNerveTuple
import Canon.Published2.DiscEmbeddings.HalfTurn

/-!
# The standard isotopies of discs as paths of boxes

Several planes are embedded in the plane as low and high boxes: those of one kind stand side by side
in their order, and a low one is beside a high one or below it. The isotopies of associativity and
of the units of the little discs, with boxes in the discs, are homotopic to paths of such boxes, and
so is the half-turn that exchanges two discs, with low boxes in the first and high boxes in the
second. As paths of boxes with the same labels and the same ends are homotopic, two ways from one
product of discs to another that are composed of these isotopies are homotopic.

## Main definitions

* `FactorizationHomology.Disk2Op.IsBoxPath`: paths that are homotopic to paths of boxes.

## Main results

* `FactorizationHomology.Disk2Op.IsBoxPath.homotopic`
* `FactorizationHomology.Disk2Op.IsBoxPath.mul`, `isBoxPath_unit`, `isBoxPath_assoc`,
  `isBoxPath_braid`
-/

universe u

open CategoryTheory Topology InfinityCat.OperadicNerve
open scoped unitInterval

noncomputable section

namespace FactorizationHomology.Disk2Op

open IncreasingMap

variable {m n : ℕ}

/-- The planes with a label are those that are not discarded. -/
theorem HasSides.index_eq_some_iff {l : Fin n → Option Bool} {a b : Fin n → IncreasingMap}
    {f : planes.{u} n ⟶ planes.{u} 1} (h : HasSides l a b f) (i : Fin n) :
    Fam.Hom.index f i = some 0 ↔ l i ≠ none := by
  unfold Fam.Hom.index
  rw [h i]
  cases l i <;> simp

/-- Boxes in boxes that stand side by side are boxes. -/
theorem isBoxes_tuple_comp {k : planes.{u} m ⟶ planes.{u} 1} {p q : Fin m → IncreasingMap}
    (hk : ∀ j, k.1 j = Sum.inr ⟨0, Surface.planeProd (p j) (q j)⟩)
    {l : Fin m → Fin n → Option Bool} {l' : Fin n → Option Bool}
    (hl : ∀ i s, l' i = some s ↔ ∃ j, l j i = some s)
    (hd : ∀ i j j', l j i ≠ none → l j' i ≠ none → j = j')
    (h₁ : ∀ j j' i i' s, j ≠ j' → i < i' → l j i = some s → l j' i' = some s →
      ∀ x y, p j x < p j' y)
    (h₂ : ∀ j j' i i', j ≠ j' → l j i = some false → l j' i' = some true →
      (∀ x y, p j x ≠ p j' y) ∨ ∀ x y, q j x < q j' y)
    {f : Fin m → (planes.{u} n ⟶ planes.{u} 1)} (hf : ∀ j, IsBoxes (l j) (f j)) :
    IsBoxes l' (Fam.Hom.tuple (Y := planes m) f ≫ k) := by
  classical
  choose a b hab hs using hf
  let A (i : Fin n) : IncreasingMap :=
    if h : ∃ j, l j i ≠ none then (a h.choose i).comp (p h.choose) else .id
  let B (i : Fin n) : IncreasingMap :=
    if h : ∃ j, l j i ≠ none then (b h.choose i).comp (q h.choose) else .id
  have hA {i : Fin n} {j : Fin m} (h : l j i ≠ none) :
      A i = (a j i).comp (p j) ∧ B i = (b j i).comp (q j) := by
    have h' : ∃ j, l j i ≠ none := ⟨j, h⟩
    have e := hd i _ _ h'.choose_spec h
    simp only [A, B, dif_pos h', e, and_self]
  have hn {j : Fin m} {i : Fin n} {s : Bool} (h : l j i = some s) : l j i ≠ none := by simp [h]
  refine ⟨A, B, ⟨fun i i' s hii' hi hi' x y => ?_, fun i i' hi hi' => ?_⟩, fun i => ?_⟩
  · obtain ⟨j, hj⟩ := (hl i s).1 hi
    obtain ⟨j', hj'⟩ := (hl i' s).1 hi'
    change A i x < A i' y
    rw [(hA (hn hj)).1, (hA (hn hj')).1]
    by_cases e : j = j'
    · subst e
      exact (p j).strictMono ((hab j).1 i i' s hii' hj hj' x y)
    · exact h₁ j j' i i' s e hii' hj hj' _ _
  · obtain ⟨j, hj⟩ := (hl i false).1 hi
    obtain ⟨j', hj'⟩ := (hl i' true).1 hi'
    change (∀ x y, A i x ≠ A i' y) ∨ ∀ x y, B i x < B i' y
    rw [(hA (hn hj)).1, (hA (hn hj')).1, (hA (hn hj)).2, (hA (hn hj')).2]
    by_cases e : j = j'
    · subst e
      exact ((hab j).2 i i' hj hj').imp (fun h x y e => h x y ((p j).injective e))
        fun h x y => (q j).strictMono (h x y)
    · exact (h₂ j j' i i' e hj hj').imp (fun h x y => h _ _) fun h x y => h _ _
  · have hf' (i j j') (h : Fam.Hom.index (f j) i = some 0) (h' : Fam.Hom.index (f j') i = some 0) :
        j = j' := hd i j j' (((hs j).index_eq_some_iff i).1 h) (((hs j').index_eq_some_iff i).1 h')
    rw [Fam.comp_apply]
    change Fam.compComponent (Fam.tupleComponent (Fam.Hom.tupleIndex f) f i) k.1 = _
    cases hi : l' i with
    | none =>
      have h0 : Fam.Hom.tupleIndex (Y := planes.{u} m) f i = none := by
        cases h : Fam.Hom.tupleIndex (Y := planes.{u} m) f i with
        | none => rfl
        | some j =>
          obtain ⟨s, hs'⟩ := Option.ne_none_iff_exists'.1
            (((hs j).index_eq_some_iff i).1 ((Fam.Hom.tupleIndex_eq_some_iff hf').1 h))
          exact absurd ((hl i s).2 ⟨j, hs'⟩) (by simp [hi])
      rw [Fam.tupleComponent_of_none _ h0]
      rfl
    | some s =>
      obtain ⟨j, hj⟩ := (hl i s).1 hi
      rw [Fam.tupleComponent_of_some _ ((Fam.Hom.tupleIndex_eq_some_iff hf').2
        (((hs j).index_eq_some_iff i).2 (hn hj))), hs j i, hj, (hA (hn hj)).1, (hA (hn hj)).2]
      exact Fam.compComponent_inr_of_eq_inr (X := planes.{u} n) (Y := planes m) (Z := planes 1)
        (i := i) (j := j) (G := k.1) (Surface.planeProd (a j i) (b j i)) (hk j)

/-- Tuples of homotopic paths are homotopic. -/
theorem homotopic_tuple {X : Fam (Surface.forget.{u} false) (Surface.continuous_comp.{u} false)}
    {f g : Fin m → (X ⟶ planes.{u} 1)} {γ γ' : ∀ j, Path (f j) (g j)}
    (h : ∀ j, (γ j).Homotopic (γ' j)) {p q : X ⟶ planes.{u} m} {ε ε' : Path p q}
    (hε : ∀ t, ε t = Fam.Hom.tuple (Y := planes m) fun j => γ j t)
    (hε' : ∀ t, ε' t = Fam.Hom.tuple (Y := planes m) fun j => γ' j t) : ε.Homotopic ε' := by
  let G (j : Fin m) := (h j).some
  have hG (x y : I × I) (j : Fin m) : Fam.Hom.index (G j x) = Fam.Hom.index (G j y) :=
    ((Fam.isLocallyConstant_hom_index X (planes 1)).comp_continuous
      (G j).continuous).apply_eq_of_preconnectedSpace x y
  refine ⟨{
    toFun := fun x => Fam.Hom.tuple (Y := planes m) fun j => G j x
    continuous_toFun := Fam.Hom.continuous_tuple (fun j => (G j).continuous) hG
    map_zero_left := fun t => ?_
    map_one_left := fun t => ?_
    prop' := fun s t ht => ?_ }⟩
  · exact (congrArg _ (funext fun j => (G j).map_zero_left t)).trans (hε t).symm
  · exact (congrArg _ (funext fun j => (G j).map_one_left t)).trans (hε' t).symm
  · exact (congrArg _ (funext fun j => (G j).prop' s t ht)).trans (hε t).symm

/-- The path is homotopic to a path of boxes with these labels. -/
def IsBoxPath (l : Fin n → Option Bool) {f g : planes.{u} n ⟶ planes 1} (γ : Path f g) : Prop :=
  ∃ δ : Path f g, γ.Homotopic δ ∧ ∀ t, IsBoxes l (δ t)

namespace IsBoxPath

variable {l l' : Fin n → Option Bool} {f g h p q : planes.{u} n ⟶ planes 1}

/-- A path of boxes. -/
theorem of_forall {γ : Path f g} (h : ∀ t, IsBoxes l (γ t)) : IsBoxPath l γ := ⟨γ, .refl γ, h⟩

/-- A path of boxes begins at boxes. -/
theorem source {γ : Path f g} (h : IsBoxPath l γ) : IsBoxes l f := by
  obtain ⟨δ, -, hδ⟩ := h
  exact δ.source ▸ hδ 0

/-- Paths of boxes with the same labels and the same ends are homotopic. -/
theorem homotopic {γ δ : Path f g} (hγ : IsBoxPath l γ) (hδ : IsBoxPath l δ) :
    γ.Homotopic δ := by
  obtain ⟨γ', h, hγ'⟩ := hγ
  obtain ⟨δ', h', hδ'⟩ := hδ
  exact h.trans ((homotopic_of_isBoxes hγ' hδ').trans h'.symm)

/-- Two paths of boxes, one after the other. -/
theorem trans {γ : Path f g} {δ : Path g h} (hγ : IsBoxPath l γ) (hδ : IsBoxPath l δ) :
    IsBoxPath l (γ.trans δ) := by
  obtain ⟨γ', h, hγ'⟩ := hγ
  obtain ⟨δ', h', hδ'⟩ := hδ
  refine ⟨γ'.trans δ', h.hcomp h', fun t => ?_⟩
  rw [Path.trans_apply]
  split_ifs
  exacts [hγ' _, hδ' _]

/-- A path of boxes, backwards. -/
theorem symm {γ : Path f g} (hγ : IsBoxPath l γ) : IsBoxPath l γ.symm := by
  obtain ⟨γ', h, hγ'⟩ := hγ
  exact ⟨γ'.symm, Nonempty.map Path.Homotopy.symm₂ h, fun t => hγ' _⟩

end IsBoxPath

/-- Paths of boxes in boxes that stand side by side are paths of boxes. -/
theorem isBoxPath_tuple_comp {k : planes.{u} m ⟶ planes.{u} 1} {a b : Fin m → IncreasingMap}
    (hk : ∀ j, k.1 j = Sum.inr ⟨0, Surface.planeProd (a j) (b j)⟩)
    {l : Fin m → Fin n → Option Bool} {l' : Fin n → Option Bool}
    (hl : ∀ i s, l' i = some s ↔ ∃ j, l j i = some s)
    (hd : ∀ i j j', l j i ≠ none → l j' i ≠ none → j = j')
    (h₁ : ∀ j j' i i' s, j ≠ j' → i < i' → l j i = some s → l j' i' = some s →
      ∀ x y, a j x < a j' y)
    (h₂ : ∀ j j' i i', j ≠ j' → l j i = some false → l j' i' = some true →
      (∀ x y, a j x ≠ a j' y) ∨ ∀ x y, b j x < b j' y)
    {f g : Fin m → (planes.{u} n ⟶ planes.{u} 1)} {γ : ∀ j, Path (f j) (g j)}
    (hγ : ∀ j, IsBoxPath (l j) (γ j)) {p q : planes.{u} n ⟶ planes 1} (ε : Path p q)
    (hε : ∀ t, ε t = Fam.Hom.tuple (Y := planes m) (fun j => γ j t) ≫ k) : IsBoxPath l' ε := by
  choose γ' hγ' h' using hγ
  let K : C(planes.{u} n ⟶ planes.{u} m, planes.{u} n ⟶ planes 1) :=
    ⟨fun f => f ≫ k, (Fam.continuous_comp_hom _ _ _).comp (continuous_id.prodMk continuous_const)⟩
  have e0 : p = K (Fam.Hom.tuple (Y := planes m) f) :=
    ε.source.symm.trans ((hε 0).trans (congrArg K (Fam.Hom.tuplePath (Y := planes m) γ).source))
  have e1 : q = K (Fam.Hom.tuple (Y := planes m) g) :=
    ε.target.symm.trans ((hε 1).trans (congrArg K (Fam.Hom.tuplePath (Y := planes m) γ).target))
  have hh := ((homotopic_tuple hγ' (ε := Fam.Hom.tuplePath γ) (ε' := Fam.Hom.tuplePath γ')
    (fun _ => rfl) fun _ => rfl).map K).pathCast e0 e1
  have e : ((Fam.Hom.tuplePath (Y := planes m) γ).map K.continuous).cast e0 e1 = ε :=
    Path.ext (funext fun t => (hε t).symm)
  exact ⟨_, e ▸ hh, fun t => isBoxes_tuple_comp hk hl hd h₁ h₂ fun j => h' j t⟩

section

variable {l l' l'' : Fin n → Option Bool} {f g h p q : planes.{u} n ⟶ planes 1}

/-- Where all planes are discarded there are no boxes. -/
theorem isBoxPath_refl_of_index_eq_none (hf : ∀ i, Fam.Hom.index f i = none) :
    IsBoxPath (fun _ => none) (Path.refl f) :=
  .of_forall fun _ => ⟨fun _ => .id, fun _ => .id, ⟨fun _ _ _ _ h => by simp at h,
    fun _ _ h => by simp at h⟩, fun i => Fam.Hom.eq_inl_of_index_eq_none f (hf i)⟩

/-- The plane itself is a box. -/
theorem isBoxPath_refl_memberHom {j : Fin n} (h : ∀ i, l i ≠ none ↔ i = j) :
    IsBoxPath l (Path.refl (Fam.memberHom (planes.{u} n) j)) := by
  have h' {i : Fin n} {s : Bool} (hi : l i = some s) : i = j := (h i).1 (by simp [hi])
  refine .of_forall fun _ => ⟨fun _ => .id, fun _ => .id, ⟨fun i i' s hii' hi hi' => ?_,
    fun i i' hi hi' => ?_⟩, fun i => ?_⟩
  · exact absurd ((h' hi).trans (h' hi').symm) hii'.ne
  · obtain rfl : i = i' := (h' hi).trans (h' hi').symm
    simp [hi] at hi'
  · by_cases hi : i = j
    · subst hi
      obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.1 ((h i).2 rfl)
      simp only [hs, Option.elim_some, Surface.planeProd_id]
      exact Fam.memberHom_apply_self (planes.{u} n) i
    · rw [not_not.1 fun h' => hi ((h i).1 h')]
      exact Fam.memberHom_apply_of_ne (planes.{u} n) hi

/-- Paths of boxes in the left and in the right half of the plane. -/
theorem IsBoxPath.mul {f' g' : planes.{u} n ⟶ planes 1} {γ : Path f g} {δ : Path f' g'}
    (hγ : IsBoxPath l γ) (hδ : IsBoxPath l' δ) (h₁ : ∀ i, l i = none ∨ l' i = none)
    (h₂ : ∀ i i' b, l i = some b → l' i' = some b → i < i') (ε : Path p q)
    (hε : ∀ t, ε t = Fam.Hom.tuple (Y := planes 2) ![γ t, δ t] ≫ mulMap.toHom) :
    IsBoxPath (fun i => l i <|> l' i) ε := by
  refine isBoxPath_tuple_comp (k := mulMap.toHom) (a := ![negExp, exp]) (b := fun _ => .id)
    (fun _ => rfl) (l := ![l, l']) (fun i s => ?_) (fun i => ?_) ?_ ?_
    (f := ![f, f']) (g := ![g, g']) (γ := fun | 0 => γ | 1 => δ) (Fin.forall_fin_two.2 ⟨hγ, hδ⟩) ε
    fun t => (hε t).trans (congrArg (· ≫ _) (congrArg _ (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))))
  · rcases h₁ i with h | h <;> simp [Fin.exists_fin_two, h]
  · rcases h₁ i with h | h <;> simp [Fin.forall_fin_two, h]
  · simp only [Fin.forall_fin_two]
    exact ⟨⟨by simp, fun _ _ _ _ _ _ _ x y => (negExp_neg x).trans (exp_pos y)⟩,
      fun i i' s _ h hi hi' => absurd h (h₂ i' i s hi' hi).not_gt, by simp⟩
  · simp only [Fin.forall_fin_two]
    exact ⟨⟨by simp, fun _ _ _ _ _ => .inl fun x y => ((negExp_neg x).trans (exp_pos y)).ne⟩,
      fun _ _ _ _ _ => .inl fun x y => ((negExp_neg y).trans (exp_pos x)).ne', by simp⟩

/-- Boxes during the isotopy of a unit. -/
theorem isBoxPath_unit (hf : IsBoxPath l (Path.refl f)) (a : IncreasingMap) (ε : Path p q)
    (hε : ∀ t, ε t = f ≫ (unitIsotopy a t).toHom) : IsBoxPath l ε := by
  obtain ⟨b, c, h, hs⟩ := hf.source
  refine .of_forall fun t => ⟨fun i => (b i).comp (mix t .id a), c, ⟨fun i j s hij hi hj x y =>
    (mix t .id a).strictMono (h.1 i j s hij hi hj x y), fun i j hi hj => (h.2 i j hi hj).imp_left
      fun h x y e => h x y ((mix t .id a).injective e)⟩, fun i => ?_⟩
  rw [hε t, Fam.comp_apply, hs i]
  cases l i with
  | none => rfl
  | some s => rfl

/-- Boxes during the isotopy of associativity. -/
theorem isBoxPath_assoc (hf : IsBoxPath l (Path.refl f)) (hg : IsBoxPath l' (Path.refl g))
    (hh : IsBoxPath l'' (Path.refl h)) (h₁ : ∀ i, l i = none ∨ l' i = none)
    (h₂ : ∀ i, l i = none ∨ l'' i = none) (h₃ : ∀ i, l' i = none ∨ l'' i = none)
    (h₁' : ∀ i i' b, l i = some b → l' i' = some b → i < i')
    (h₂' : ∀ i i' b, l i = some b → l'' i' = some b → i < i')
    (h₃' : ∀ i i' b, l' i = some b → l'' i' = some b → i < i') (ε : Path p q)
    (hε : ∀ t, ε t = Fam.Hom.tuple (Y := planes 3) ![f, g, h] ≫ (assocIsotopy t).toHom) :
    IsBoxPath (fun i => l i <|> l' i <|> l'' i) ε := by
  refine .of_forall fun t => (hε t).symm ▸ ?_
  let a (j : Fin 3) : IncreasingMap := mix t
    ((![negExp, exp, .id] j).comp (![negExp, exp] (![0, 0, 1] j)))
    ((![IncreasingMap.id, negExp, exp] j).comp (![negExp, exp] (![0, 1, 1] j)))
  have ha (j j' : Fin 3) (hj : j < j') (x y : ℝ) : a j x < a j' y := by
    rcases fin_three_lt hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (mix_lt (negExp_comp_negExp_lt x) (negExp_neg x)).trans
        (lt_mix (exp_comp_negExp_gt y) (negExp_comp_exp_gt y))
    · refine (mix_lt (negExp_comp_negExp_lt x) (negExp_neg x)).trans
        (lt_of_le_of_lt ?_ (lt_mix (exp_pos y) (exp_comp_exp_gt y)))
      nlinarith [t.2.1, t.2.2]
    · exact (mix_lt (exp_comp_negExp_lt x) (negExp_comp_exp_lt x)).trans
        (lt_mix (exp_pos y) (exp_comp_exp_gt y))
  refine isBoxes_tuple_comp (k := (assocIsotopy t).toHom) (p := a) (q := fun _ => .id)
    (fun _ => rfl) (l := ![l, l', l'']) (fun i s => ?_) (fun i => ?_) (fun j j' i i' s hj => ?_)
    (fun j j' i i' hj _ _ => .inl fun x y => ?_) (f := ![f, g, h]) ?_
  · rcases h₁ i with h | h <;> rcases h₂ i with h' | h' <;> rcases h₃ i with h'' | h'' <;>
      simp [Fin.exists_fin_succ, h, h', h'']
  · rcases h₁ i with h | h <;> rcases h₂ i with h' | h' <;> rcases h₃ i with h'' | h'' <;>
      simp [Fin.forall_fin_succ, h, h', h'']
  · rcases hj.lt_or_gt with hj | hj
    · exact fun _ _ _ => ha j j' hj
    · intro h hi hi'
      refine absurd h (lt_asymm ?_)
      rcases fin_three_lt hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [h₁' i' i s hi' hi, h₂' i' i s hi' hi, h₃' i' i s hi' hi]
  · exact hj.lt_or_gt.elim (fun h => (ha j j' h x y).ne) fun h => (ha j' j h y x).ne'
  · exact Fin.forall_fin_succ.2 ⟨hf.source, Fin.forall_fin_two.2 ⟨hg.source, hh.source⟩⟩

/-- Low boxes in the first and high boxes in the second of two planes that are moved as boxes, the
first one never above the second, are moved as boxes. -/
theorem isBoxPath_of_homotopic (hf : IsBoxPath l (Path.refl f)) (hg : IsBoxPath l' (Path.refl g))
    (h₀ : ∀ i, l i ≠ some true) (h₁ : ∀ i, l' i ≠ some false)
    (h : ∀ i, l i = none ∨ l' i = none) {k k' : planes.{u} 2 ⟶ planes 1} {β δ : Path k k'}
    (hβ : β.Homotopic δ) (hδ : ∀ t, ∃ a b h, δ t = prodHom (fun _ => 0) a b h ∧
      ((∀ x y, a 0 x < a 1 y) ∨ (∀ x y, a 1 x < a 0 y) ∨ ∀ x y, b 0 x < b 1 y)) (ε : Path p q)
    (hε : ∀ t, ε t = Fam.Hom.tuple (Y := planes 2) ![f, g] ≫ β t) :
    IsBoxPath (fun i => l i <|> l' i) ε := by
  let K : C(planes.{u} 2 ⟶ planes.{u} 1, planes.{u} n ⟶ planes 1) :=
    ⟨fun k => Fam.Hom.tuple (Y := planes 2) ![f, g] ≫ k,
      (Fam.continuous_comp_hom _ _ _).comp (continuous_const.prodMk continuous_id)⟩
  have e0 : p = K k := ε.source.symm.trans ((hε 0).trans (congrArg K β.source))
  have e1 : q = K k' := ε.target.symm.trans ((hε 1).trans (congrArg K β.target))
  have hh := (hβ.map K).pathCast e0 e1
  have e : (β.map K.continuous).cast e0 e1 = ε := Path.ext (funext fun t => (hε t).symm)
  refine ⟨_, e ▸ hh, fun t => ?_⟩
  obtain ⟨a, b, hab, ht, H⟩ := hδ t
  change IsBoxes _ (Fam.Hom.tuple (Y := planes 2) ![f, g] ≫ δ t)
  rw [ht]
  refine isBoxes_tuple_comp (p := a) (q := b) (fun _ => rfl) (l := ![l, l']) (fun i s => ?_)
    (fun i => ?_) (fun j j' i i' s hj _ hi hi' => ?_) (fun j j' i i' hj hi hi' => ?_)
    (Fin.forall_fin_two.2 ⟨hf.source, hg.source⟩)
  · rcases h i with h | h <;> simp [Fin.exists_fin_two, h]
  · rcases h i with h | h <;> simp [Fin.forall_fin_two, h]
  · fin_cases j <;> fin_cases j' <;> cases s <;>
      first | exact absurd rfl hj | exact absurd hi (h₀ i) | exact absurd hi' (h₀ i') |
        exact absurd hi (h₁ i) | exact absurd hi' (h₁ i')
  · fin_cases j <;> fin_cases j' <;>
      first | exact absurd rfl hj | exact absurd hi (h₁ i) | skip
    rcases H with H | H | H
    exacts [.inl fun x y => (H x y).ne, .inl fun x y => (H y x).ne', .inr H]

/-- Low boxes in the first and high boxes in the second of two discs that are exchanged by a
half-turn. -/
theorem isBoxPath_braid (hf : IsBoxPath l (Path.refl f)) (hg : IsBoxPath l' (Path.refl g))
    (h₀ : ∀ i, l i ≠ some true) (h₁ : ∀ i, l' i ≠ some false)
    (h : ∀ i, l i = none ∨ l' i = none) (ε : Path p q)
    (hε : ∀ t, ε t = Fam.Hom.tuple (Y := planes 2) ![f, g] ≫ (braidIsotopy t).toHom) :
    IsBoxPath (fun i => l i <|> l' i) ε := by
  obtain ⟨δ, hδ, hb⟩ := exists_boxes_braid.{u} Published2.DiscEmbeddings.halfTurn fun _ => rfl
  exact isBoxPath_of_homotopic hf hg h₀ h₁ h hδ hb ε hε

end

end FactorizationHomology.Disk2Op

end
