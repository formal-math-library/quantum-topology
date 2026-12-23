import Canon.Lemmas.ComplementaryLemmas.ArithmeticTheory.Value

/-!
# Filling a puncture with the vacuum

The one-dimensional space in degree zero, put at a new point, does not change the part of degree
zero of a tensor product of graded vector spaces.

## Main definitions

* `ComplementaryLemmas.ArithmeticTheory.vacuum E A`: the line in degree zero.
* `ComplementaryLemmas.ArithmeticTheory.IsExtension X`: the functor `X` puts the vacuum at a new point.
* `ComplementaryLemmas.ArithmeticTheory.IsExtension.glue`: the comparison of the values.
-/

universe u w w'

open CategoryTheory

namespace ComplementaryLemmas.ArithmeticTheory

variable {P : Type w} [DecidableEq P] {S : Finset P} {E : Type u} [Field E] {A : Type w'}
  [AddCommMonoid A]

/-- The line in degree zero. -/
def vacuum (E : Type u) (A : Type w') [AddCommMonoid A] : GradedSpace E A :=
  ⟨1, fun _ => 0⟩

/-- A new point with one basis vector does not change a box. -/
theorem box_insert {w : P} {d : P → ℕ} (hd : d w = 1) :
    box (insert w S) (fun v => d v) = box S (fun v => d v) := by
  ext t
  simp only [mem_box, Subtype.forall, Finset.mem_insert]
  refine ⟨fun h => ⟨fun p hp => ?_, fun p hp => h.2 p (.inr hp)⟩,
    fun h => ⟨fun p hp => h.1 p fun hp' => hp (.inr hp'), fun p hp => ?_⟩⟩
  · by_cases hpw : p = w
    · have := h.2 p (.inl hpw)
      rw [hpw, hd] at this
      rw [hpw]
      exact Nat.lt_one_iff.1 this
    · exact h.1 p fun h' => h'.elim hpw hp
  · by_cases hpS : p ∈ S
    · exact h.2 p hpS
    · obtain rfl := hp.resolve_right hpS
      rw [h.1 p hpS, hd]
      exact one_pos

omit [Field E] in
/-- The vacuum at a new point does not change the classes. -/
theorem classes_insert {w : P} (hw : w ∉ S) (g : P → GradedSpace E A) (hg : g w = vacuum E A) :
    classes (insert w S) (fun v => g v) = classes S (fun v => g v) := by
  ext s
  have h : ∑ v : ↥(insert w S), (g v).deg (s v) = ∑ v : S, (g v).deg (s v) := by
    rw [Finset.sum_coe_sort (insert w S) fun p => (g p).deg (s p),
      Finset.sum_coe_sort S fun p => (g p).deg (s p), Finset.sum_insert hw, hg]
    exact zero_add _
  change _ ∈ box (insert w S) (fun v => (g v).dim) ∧ _ = _ ↔ _ ∈ box S (fun v => (g v).dim) ∧ _ = _
  rw [box_insert (d := fun p => (g p).dim) (by rw [hg]; rfl), h]

omit [AddCommMonoid A] in
/-- The identity of the vacuum at a new point does not change a tensor product of matrices. -/
theorem column_insert {w : P} (hw : w ∉ S) {x y : ∀ _ : S, GradedSpace E A}
    {x' y' : ∀ _ : ↥(insert w S), GradedSpace E A} (f : ∀ v, x v ⟶ y v) (f' : ∀ v, x' v ⟶ y' v)
    {d : P → ℕ} (m : P → ℕ → ℕ → E) (hd : d w = 1) (hm : m w 0 0 = 1) (hy : ∀ v, (y v).dim = d v)
    (hy' : ∀ v, (y' v).dim = d v) (hf : ∀ v, (f v).1 = m v) (hf' : ∀ v, (f' v).1 = m v) {s : P → ℕ}
    (hs : s w = 0) : column f' s = column f s := by
  rw [column, column, funext hy, funext hy', box_insert hd]
  refine Finset.sum_congr rfl fun t ht => congrArg _ ?_
  simp only [entry, hf, hf']
  rw [Finset.prod_coe_sort (insert w S) fun p => m p (s p) (t p),
    Finset.prod_coe_sort S fun p => m p (s p) (t p), Finset.prod_insert hw, hs,
    (mem_box.1 ht).1 w hw, hm, one_mul]

/-- The span of a set of classes. -/
noncomputable abbrev span (E : Type u) [Field E] (T : Set (P → ℕ)) : ModuleCat.{max w u} E :=
  ModuleCat.of E (Finsupp.supported E E T)

omit [DecidableEq P] in
/-- Two linear maps with the same coefficients correspond under equalities of sets of classes. -/
theorem comp_eqToHom_span {T₁ T₁' T₂ T₂' : Set (P → ℕ)} (h₁ : T₁ = T₁') (h₂ : T₂ = T₂')
    (L : span E T₁ ⟶ span E T₂) (L' : span E T₁' ⟶ span E T₂')
    (h : ∀ ξ : span E T₁, (L ξ).1 = (L' ⟨ξ.1, h₁ ▸ ξ.2⟩).1) :
    L ≫ eqToHom (congrArg (span E) h₂) = eqToHom (congrArg (span E) h₁) ≫ L' := by
  subst h₁ h₂
  rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp]
  exact ModuleCat.hom_ext (LinearMap.ext fun ξ => Subtype.ext (h ξ))

variable {w : P}

/-- A functor that puts the vacuum at a new point. -/
structure IsExtension (X : (∀ _ : S, GradedSpace E A) ⥤ (∀ _ : ↥(insert w S), GradedSpace E A)) :
    Prop where
  obj (x) (v) : X.obj x v = if h : v.1 ∈ S then x ⟨v, h⟩ else vacuum E A
  map {x y} (f : x ⟶ y) (v) : (X.map f v).1 =
    if h : v.1 ∈ S then (f ⟨v, h⟩).1 else (𝟙 (vacuum E A) : vacuum E A ⟶ vacuum E A).1

variable {X : (∀ _ : S, GradedSpace E A) ⥤ (∀ _ : ↥(insert w S), GradedSpace E A)}

/-- The vacuum at a new point does not change the classes. -/
theorem IsExtension.classes_eq (hX : IsExtension X) (hw : w ∉ S) (x : ∀ _ : S, GradedSpace E A) :
    classes S x = classes (insert w S) (X.obj x) := by
  let g (p : P) : GradedSpace E A := if h : p ∈ S then x ⟨p, h⟩ else vacuum E A
  have h₁ : x = fun v : S => g v := funext fun v => by simp [g]
  have h₂ : X.obj x = fun v : ↥(insert w S) => g v := funext fun v => hX.obj x v
  rw [h₂, classes_insert hw g (dif_neg hw), ← h₁]

/-- The value of a morphism has the same coefficients after a point with the vacuum is added. -/
theorem IsExtension.tensor_eq (hX : IsExtension X) (hw : w ∉ S) {x y : ∀ _ : S, GradedSpace E A}
    (f : x ⟶ y) {ξ : (P → ℕ) →₀ E} (hξ : ξ ∈ Finsupp.supported E E (classes S x)) :
    tensor f ξ = tensor (X.map f) ξ := by
  rw [tensor, tensor, Finsupp.linearCombination_apply, Finsupp.linearCombination_apply]
  refine Finsupp.sum_congr fun s hs => congrArg _ (Eq.symm ?_)
  refine column_insert hw f (X.map f) (d := fun p => if h : p ∈ S then (y ⟨p, h⟩).dim else 1)
    (fun p => if h : p ∈ S then (f ⟨p, h⟩).1 else
      (𝟙 (vacuum E A) : vacuum E A ⟶ vacuum E A).1) (dif_neg hw) ?_ (fun v => by simp)
    (fun v => ?_) (fun v => by simp) (fun v => hX.map f v)
    ((mem_box.1 (hξ hs).1).1 w hw)
  · simp [hw, GradedSpace.id_apply, vacuum]
  · rw [hX.obj]
    split_ifs <;> rfl

/-- Filling a puncture with the vacuum. -/
noncomputable def IsExtension.glue (hX : IsExtension X) (hw : w ∉ S) :
    value S E A ≅ X ⋙ value (insert w S) E A :=
  NatIso.ofComponents (fun x => eqToIso (congrArg (span E) (hX.classes_eq hw x)))
    fun {x y} f => (comp_eqToHom_span (hX.classes_eq hw x) (hX.classes_eq hw y)
      ((value S E A).map f) ((value (insert w S) E A).map (X.map f))
      fun ξ => hX.tensor_eq hw f ξ.2 :)

end ComplementaryLemmas.ArithmeticTheory
