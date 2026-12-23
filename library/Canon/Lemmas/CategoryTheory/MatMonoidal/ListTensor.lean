import Canon.Lemmas.CategoryTheory.MatMonoidal.Monoidal
import Canon.Lemmas.Autonomous.ListTensorCongr
import Canon.Lemmas.Autonomous.WordEval

/-!
# List tensor products in the additive envelope

Let `o : L → Mat_ C` be a family of objects of the additive envelope of a monoidal preadditive
category `C`. A member of the list tensor product `Autonomous.listObj o w` is a choice of a member
of `o x` for every letter `x` of the word `w`.

* `Mat_.lab o w i`: the list of the letters of `w` with the chosen members, for a member `i` of
  the list tensor product, and `Mat_.letterObj o`: the object of `C` of a letter with a chosen
  member. The member `i` itself is the list tensor product in `C` of the objects of its letters
  (`Mat_.listObj_X`).
* `Mat_.join o a r`, `Mat_.split o a r`: the members of the tensor product of `a ++ r` are the
  pairs of a member for `a` and a member for `r`.
* `Mat_.appIso_hom_apply_join`, `Mat_.appIso_hom_apply_of_ne` and the same for the inverse: the
  comparison isomorphism `Autonomous.appIso o a r` is monomial along `Mat_.split`, with the
  comparison isomorphisms in `C` as entries.
* `Mat_.slabMap_apply_ne_zero`: a nonzero entry of a slab map `Autonomous.WordCat.slabMap`
  joins two members with the same passive letters, at a nonzero entry of the middle morphism.
* `Mat_.slabMap_heq`: the entry of a slab map at such a pair of members depends only on the
  objects of the letters and on the entry of the middle morphism.
-/

universe v u w

open CategoryTheory MonoidalCategory Autonomous Autonomous.WordCat
attribute [local instance] CategoryTheory.Mat_.instMonoidalCategoryStruct_canon
  CategoryTheory.Mat_.instMonoidalCategory_canon

namespace CategoryTheory.Mat_

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C]

omit [MonoidalCategory C] [MonoidalPreadditive C] in
/-- An entry of a composite of two matrices with at most one nonzero term. -/
theorem comp_apply_eq_of_forall_ne {M N K : Mat_ C} (F : M ⟶ N) (G : N ⟶ K) (i : M.ι) (k : K.ι)
    (j : N.ι) (h : ∀ j', j' ≠ j → F i j' ≫ G j' k = 0) : (F ≫ G) i k = F i j ≫ G j k := by
  rw [comp_apply]
  exact Finset.sum_eq_single j (fun j' _ hj' => h j' hj')
    (fun h' => absurd (Finset.mem_univ _) h')

omit [MonoidalPreadditive C] in
/-- The entries of a matrix followed by an inverse associator. -/
theorem comp_associator_inv_apply {P M N K : Mat_ C} (F : P ⟶ M ⊗ (N ⊗ K)) (i : P.ι) (a : M.ι)
    (b : N.ι) (c : K.ι) :
    (F ≫ (α_ M N K).inv) i ((a, b), c) =
      F i (a, (b, c)) ≫ (α_ (M.X a) (N.X b) (K.X c)).inv :=
  comp_mono_apply (M := tensorObj M (tensorObj N K)) (N := tensorObj (tensorObj M N) K) F
    (fun p => ((p.1, p.2.1), p.2.2))
    (fun p q h => by
      obtain ⟨p₁, p₂, p₃⟩ := p
      obtain ⟨q₁, q₂, q₃⟩ := q
      simp only [Prod.mk.injEq] at h
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
      rfl)
    (fun p => (α_ (M.X p.1) (N.X p.2.1) (K.X p.2.2)).inv) i (a, (b, c))

omit [MonoidalPreadditive C] in
/-- The entries of an associator followed by a matrix. -/
theorem associator_hom_comp_apply {P M N K : Mat_ C} (G : M ⊗ (N ⊗ K) ⟶ P) (a : M.ι) (b : N.ι)
    (c : K.ι) (k : P.ι) :
    ((α_ M N K).hom ≫ G) ((a, b), c) k =
      (α_ (M.X a) (N.X b) (K.X c)).hom ≫ G (a, (b, c)) k :=
  mono_comp_apply (M := tensorObj (tensorObj M N) K) (N := tensorObj M (tensorObj N K))
    (fun p => (p.1.1, (p.1.2, p.2))) (fun p => (α_ (M.X p.1.1) (N.X p.1.2) (K.X p.2)).hom) G
    ((a, b), c) k

variable {L : Type w} (o : L → Mat_ C)

/-- The object of `C` of a letter with a chosen member. -/
def letterObj (p : Σ x : L, (o x).ι) : C :=
  (o p.1).X p.2

/-- The letters of a member of a list tensor product: the letters of the word, each with the
chosen member of its object. -/
def lab : (w : List L) → (listObj o w).ι → List (Σ x : L, (o x).ι)
  | [], _ => []
  | x :: w, i => ⟨x, i.1⟩ :: lab w i.2

/-- The letters of a member of the tensor product of a word with a first letter. -/
theorem lab_cons (x : L) (w : List L) (i : (listObj o (x :: w)).ι) :
    lab o (x :: w) i = ⟨x, i.1⟩ :: lab o w i.2 := rfl

/-- The letters of a member of the tensor product of a word lie over the letters of the word. -/
theorem map_fst_lab (w : List L) (i : (listObj o w).ι) : (lab o w i).map Sigma.fst = w := by
  induction w with
  | nil => rfl
  | cons x w ih => exact congrArg (x :: ·) (ih i.2)

/-- A member of a list tensor product is determined by its letters. -/
theorem lab_injective (w : List L) : Function.Injective (lab o w) := by
  induction w with
  | nil =>
    intro i j _
    exact Subsingleton.elim (α := PUnit) i j
  | cons x w ih =>
    intro i j h
    have h' : (⟨x, i.1⟩ : Σ x : L, (o x).ι) :: lab o w i.2 = ⟨x, j.1⟩ :: lab o w j.2 := h
    rw [List.cons.injEq] at h'
    obtain ⟨h₁, h₂⟩ := h'
    exact Prod.ext (eq_of_heq (Sigma.mk.inj_iff.1 h₁).2) (ih h₂)

/-- A member of a list tensor product in the additive envelope is the list tensor product of the
objects of its letters. -/
theorem listObj_X (w : List L) (i : (listObj o w).ι) :
    (listObj o w).X i = listObj (letterObj o) (lab o w i) := by
  induction w with
  | nil => rfl
  | cons x w ih => exact congrArg ((o x).X i.1 ⊗ ·) (ih i.2)

/-- Two members of list tensor products with the same objects of letters are equal objects. -/
theorem listObj_X_eq_of_map_eq {L' : Type w} {o' : L' → Mat_ C} {w : List L} {w' : List L'}
    {i : (listObj o w).ι} {i' : (listObj o' w').ι}
    (h : (lab o w i).map (letterObj o) = (lab o' w' i').map (letterObj o')) :
    (listObj o w).X i = (listObj o' w').X i' := by
  rw [listObj_X, listObj_X]
  exact listObj_eq_of_map_eq h

/-- The member of the tensor product of a concatenation given by a member for each of the two
words. -/
def join : (a r : List L) → (listObj o a).ι × (listObj o r).ι → (listObj o (a ++ r)).ι
  | [], _, p => p.2
  | _ :: a, r, p => (p.1.1, join a r (p.1.2, p.2))

/-- The members for the two words of a member of the tensor product of a concatenation. -/
def split : (a r : List L) → (listObj o (a ++ r)).ι → (listObj o a).ι × (listObj o r).ι
  | [], _, i => (PUnit.unit, i)
  | _ :: a, r, i => ((i.1, (split a r i.2).1), (split a r i.2).2)

/-- Joining the two parts of a member gives the member back. -/
theorem join_split (a r : List L) (i : (listObj o (a ++ r)).ι) :
    join o a r (split o a r i) = i := by
  induction a with
  | nil => rfl
  | cons x a ih => exact Prod.ext rfl (ih i.2)

/-- The two parts of a joined member are the given members. -/
theorem split_join (a r : List L) (p : (listObj o a).ι × (listObj o r).ι) :
    split o a r (join o a r p) = p := by
  induction a with
  | nil => rfl
  | cons x a ih =>
    obtain ⟨⟨p₀, p₁⟩, p₂⟩ := p
    have h := ih (p₁, p₂)
    have h₁ : (split o a r (join o a r (p₁, p₂))).1 = p₁ := by rw [h]
    have h₂ : (split o a r (join o a r (p₁, p₂))).2 = p₂ := by rw [h]
    exact Prod.ext (Prod.ext rfl h₁) h₂

/-- Joining members is injective. -/
theorem join_injective (a r : List L) : Function.Injective (join o a r) :=
  Function.LeftInverse.injective (split_join o a r)

/-- The letters of a joined member are the letters of the two members. -/
theorem lab_join (a r : List L) (p : (listObj o a).ι × (listObj o r).ι) :
    lab o (a ++ r) (join o a r p) = lab o a p.1 ++ lab o r p.2 := by
  induction a with
  | nil => rfl
  | cons x a ih =>
    obtain ⟨⟨p₀, p₁⟩, p₂⟩ := p
    exact congrArg ((⟨x, p₀⟩ : Σ x : L, (o x).ι) :: ·) (ih (p₁, p₂))

/-- A joined member is the list tensor product of the objects of the letters of the two
members. -/
theorem listObj_X_join (a r : List L) (p : (listObj o a).ι × (listObj o r).ι) :
    (listObj o (a ++ r)).X (join o a r p) =
      listObj (letterObj o) (lab o a p.1 ++ lab o r p.2) := by
  rw [listObj_X, lab_join]

/-- The comparison isomorphism of a concatenation vanishes away from the pairs of parts of
members. -/
theorem appIso_hom_apply_of_ne (a r : List L) {i : (listObj o (a ++ r)).ι}
    {p : (listObj o a).ι × (listObj o r).ι} (h : i ≠ join o a r p) :
    (appIso o a r).hom i p = 0 := by
  induction a with
  | nil =>
    refine mono_apply_of_ne (M := listObj o r) (N := tensorObj unitSingle (listObj o r))
      (fun i => (PUnit.unit, i)) (fun i => (λ_ ((listObj o r).X i)).inv) ?_
    intro h'
    have h'' : i = p.2 := by rw [← h']
    exact h h''
  | cons x a ih =>
    obtain ⟨i₀, i'⟩ := i
    obtain ⟨⟨k₀, k₁⟩, k₂⟩ := p
    rw [appIso_cons_hom]
    refine (comp_associator_inv_apply _ _ _ _ _).trans ?_
    by_cases h₀ : i₀ = k₀
    · subst h₀
      have h' : i' ≠ join o a r (k₁, k₂) := fun e => h (Prod.ext rfl e)
      rw [whiskerLeft_apply_self, ih h', MonoidalPreadditive.whiskerLeft_zero, Limits.zero_comp]
    · rw [whiskerLeft_apply_of_ne _ _ h₀, Limits.zero_comp]

/-- The entry of the comparison isomorphism of a concatenation at a joined member is the
comparison isomorphism of the objects of its letters. -/
theorem appIso_hom_apply_join (a r : List L) (p : (listObj o a).ι × (listObj o r).ι) :
    HEq ((appIso o a r).hom (join o a r p) p)
      (appIso (letterObj o) (lab o a p.1) (lab o r p.2)).hom := by
  induction a with
  | nil =>
    obtain ⟨⟨⟩, i⟩ := p
    have e : (appIso o [] r).hom (join o [] r (PUnit.unit, i)) (PUnit.unit, i) =
        (λ_ ((listObj o r).X i)).inv :=
      mono_apply_self (M := listObj o r) (N := tensorObj unitSingle (listObj o r))
        (fun i => (PUnit.unit, i)) (fun i => (λ_ ((listObj o r).X i)).inv) i
    rw [e]
    exact leftUnitor_inv_heq (listObj_X o r i)
  | cons x a ih =>
    obtain ⟨⟨k₀, k₁⟩, k₂⟩ := p
    have e₁ := listObj_X o a k₁
    have e₂ := listObj_X o r k₂
    have e₃ := listObj_X_join o a r (k₁, k₂)
    have e : (appIso o (x :: a) r).hom (join o (x :: a) r ((k₀, k₁), k₂)) ((k₀, k₁), k₂) =
        (o x).X k₀ ◁ (appIso o a r).hom (join o a r (k₁, k₂)) (k₁, k₂) ≫
          (α_ ((o x).X k₀) ((listObj o a).X k₁) ((listObj o r).X k₂)).inv := by
      rw [appIso_cons_hom]
      refine (comp_associator_inv_apply _ _ _ _ _).trans ?_
      exact congrArg (· ≫ _) (whiskerLeft_apply_self _ _ _ _ _)
    rw [e]
    change HEq _ ((appIso (letterObj o) (⟨x, k₀⟩ :: lab o a k₁) (lab o r k₂)).hom)
    rw [appIso_cons_hom]
    refine heq_comp (congrArg ((o x).X k₀ ⊗ ·) e₃)
      (congrArg ((o x).X k₀ ⊗ ·) (congrArg₂ (· ⊗ ·) e₁ e₂))
      (congrArg₂ (· ⊗ ·) (congrArg ((o x).X k₀ ⊗ ·) e₁) e₂) ?_ ?_
    · exact whiskerLeft_heq rfl e₃ (congrArg₂ (· ⊗ ·) e₁ e₂) (ih (k₁, k₂))
    · exact associator_inv_heq rfl e₁ e₂

/-- The inverse comparison isomorphism of a concatenation vanishes away from the pairs of parts
of members. -/
theorem appIso_inv_apply_of_ne (a r : List L) {i : (listObj o (a ++ r)).ι}
    {p : (listObj o a).ι × (listObj o r).ι} (h : i ≠ join o a r p) :
    (appIso o a r).inv p i = 0 := by
  induction a with
  | nil =>
    refine mono_apply_of_ne (M := tensorObj unitSingle (listObj o r)) (N := listObj o r)
      (fun p => p.2) (fun p => (λ_ ((listObj o r).X p.2)).hom) ?_
    intro h'
    exact h h'.symm
  | cons x a ih =>
    obtain ⟨i₀, i'⟩ := i
    obtain ⟨⟨k₀, k₁⟩, k₂⟩ := p
    rw [appIso_cons_inv]
    refine (associator_hom_comp_apply _ _ _ _ _).trans ?_
    by_cases h₀ : k₀ = i₀
    · subst h₀
      have h' : i' ≠ join o a r (k₁, k₂) := fun e => h (Prod.ext rfl e)
      rw [whiskerLeft_apply_self, ih h', MonoidalPreadditive.whiskerLeft_zero, Limits.comp_zero]
    · rw [whiskerLeft_apply_of_ne _ _ h₀, Limits.comp_zero]

/-- The entry of the inverse comparison isomorphism of a concatenation at a joined member is the
inverse comparison isomorphism of the objects of its letters. -/
theorem appIso_inv_apply_join (a r : List L) (p : (listObj o a).ι × (listObj o r).ι) :
    HEq ((appIso o a r).inv p (join o a r p))
      (appIso (letterObj o) (lab o a p.1) (lab o r p.2)).inv := by
  induction a with
  | nil =>
    obtain ⟨⟨⟩, i⟩ := p
    have e : (appIso o [] r).inv (PUnit.unit, i) (join o [] r (PUnit.unit, i)) =
        (λ_ ((listObj o r).X i)).hom :=
      mono_apply_self (M := tensorObj unitSingle (listObj o r)) (N := listObj o r)
        (fun p => p.2) (fun p => (λ_ ((listObj o r).X p.2)).hom) (PUnit.unit, i)
    rw [e]
    exact leftUnitor_hom_heq (listObj_X o r i)
  | cons x a ih =>
    obtain ⟨⟨k₀, k₁⟩, k₂⟩ := p
    have e₁ := listObj_X o a k₁
    have e₂ := listObj_X o r k₂
    have e₃ := listObj_X_join o a r (k₁, k₂)
    have e : (appIso o (x :: a) r).inv ((k₀, k₁), k₂) (join o (x :: a) r ((k₀, k₁), k₂)) =
        (α_ ((o x).X k₀) ((listObj o a).X k₁) ((listObj o r).X k₂)).hom ≫
          (o x).X k₀ ◁ (appIso o a r).inv (k₁, k₂) (join o a r (k₁, k₂)) := by
      rw [appIso_cons_inv]
      refine (associator_hom_comp_apply _ _ _ _ _).trans ?_
      exact congrArg (_ ≫ ·) (whiskerLeft_apply_self _ _ _ _ _)
    rw [e]
    change HEq _ ((appIso (letterObj o) (⟨x, k₀⟩ :: lab o a k₁) (lab o r k₂)).inv)
    rw [appIso_cons_inv]
    refine heq_comp (congrArg₂ (· ⊗ ·) (congrArg ((o x).X k₀ ⊗ ·) e₁) e₂)
      (congrArg ((o x).X k₀ ⊗ ·) (congrArg₂ (· ⊗ ·) e₁ e₂))
      (congrArg ((o x).X k₀ ⊗ ·) e₃) ?_ ?_
    · exact associator_hom_heq rfl e₁ e₂
    · exact whiskerLeft_heq rfl (congrArg₂ (· ⊗ ·) e₁ e₂) e₃ (ih (k₁, k₂))

/-- The image of the letters of a joined member under a map is the concatenation of the images
of the letters of the two members. -/
theorem map_lab_join {β : Type*} (g : (Σ x : L, (o x).ι) → β) (a r : List L)
    (p : (listObj o a).ι × (listObj o r).ι) :
    (lab o (a ++ r) (join o a r p)).map g = (lab o a p.1).map g ++ (lab o r p.2).map g := by
  rw [lab_join, List.map_append]

/-- The entries between joined members of a morphism conjugated by the comparison isomorphisms
of two concatenations: only the pairs of parts of the two members contribute. -/
theorem appIso_conj_apply_join (a r b s : List L)
    (F : listObj o a ⊗ listObj o r ⟶ listObj o b ⊗ listObj o s)
    (p : (listObj o a).ι × (listObj o r).ι) (q : (listObj o b).ι × (listObj o s).ι) :
    ((appIso o a r).hom ≫ F ≫ (appIso o b s).inv) (join o a r p) (join o b s q) =
      (appIso o a r).hom (join o a r p) p ≫ F p q ≫ (appIso o b s).inv q (join o b s q) := by
  have e₁ : ((appIso o a r).hom ≫ F ≫ (appIso o b s).inv) (join o a r p) (join o b s q) =
      (appIso o a r).hom (join o a r p) p ≫ (F ≫ (appIso o b s).inv) p (join o b s q) :=
    comp_apply_eq_of_forall_ne (N := listObj o a ⊗ listObj o r) _ _ _ _ p fun p' hp' => by
      rw [appIso_hom_apply_of_ne o a r (fun e => hp' (join_injective o a r e).symm),
        Limits.zero_comp]
  have e₂ : (F ≫ (appIso o b s).inv) p (join o b s q) =
      F p q ≫ (appIso o b s).inv q (join o b s q) :=
    comp_apply_eq_of_forall_ne (N := listObj o b ⊗ listObj o s) _ _ _ _ q fun q' hq' => by
      rw [appIso_inv_apply_of_ne o b s (fun e => hq' (join_injective o b s e).symm),
        Limits.comp_zero]
  rw [e₁, e₂]

section Slab

variable {S : Sig.{w}} (o : S.Label → Mat_ C)

/-- The entries of a slab map without passive strands on the left, between joined members. -/
theorem slabMap_nil_apply_join {a b : List S.Label} (f : listObj o a ⟶ listObj o b)
    (r : List S.Label) (p : (listObj o a).ι × (listObj o r).ι)
    (q : (listObj o b).ι × (listObj o r).ι) :
    slabMap o [] f r (join o a r p) (join o b r q) =
      (appIso o a r).hom (join o a r p) p ≫ (f ▷ listObj o r) p q ≫
        (appIso o b r).inv q (join o b r q) := by
  rw [slabMap_nil]
  exact appIso_conj_apply_join o a r b r (f ▷ listObj o r) p q

/-- A nonzero entry of a slab map joins two members with the same passive members on the left,
at a nonzero entry of the slab map without passive strands on the left. -/
theorem slabMap_apply_join_ne_zero (l : List S.Label) {a b : List S.Label}
    (f : listObj o a ⟶ listObj o b) (r : List S.Label) {iL kL : (listObj o l).ι}
    {i : (listObj o (a ++ r)).ι} {k : (listObj o (b ++ r)).ι}
    (h : slabMap o l f r (join o l (a ++ r) (iL, i)) (join o l (b ++ r) (kL, k)) ≠ 0) :
    iL = kL ∧ slabMap o [] f r i k ≠ 0 := by
  induction l with
  | nil => exact ⟨Subsingleton.elim (α := PUnit) _ _, h⟩
  | cons x l ih =>
    obtain ⟨i₀, iL⟩ := iL
    obtain ⟨k₀, kL⟩ := kL
    have e : slabMap o (x :: l) f r (join o (x :: l) (a ++ r) ((i₀, iL), i))
          (join o (x :: l) (b ++ r) ((k₀, kL), k)) =
        (o x ◁ slabMap o l f r) (i₀, join o l (a ++ r) (iL, i))
          (k₀, join o l (b ++ r) (kL, k)) := rfl
    rw [e] at h
    by_cases h₀ : i₀ = k₀
    · subst h₀
      rw [whiskerLeft_apply_self] at h
      have h' : slabMap o l f r (join o l (a ++ r) (iL, i)) (join o l (b ++ r) (kL, k)) ≠ 0 := by
        intro e'
        rw [e', MonoidalPreadditive.whiskerLeft_zero] at h
        exact h rfl
      obtain ⟨h₁, h₂⟩ := ih h'
      exact ⟨by rw [h₁], h₂⟩
    · exact absurd (whiskerLeft_apply_of_ne _ _ h₀ _ _) h

/-- A nonzero entry of a slab map joins two members with the same passive members on both sides,
at a nonzero entry of the middle morphism. -/
theorem slabMap_apply_ne_zero (l : List S.Label) {a b : List S.Label}
    (f : listObj o a ⟶ listObj o b) (r : List S.Label) {i : (listObj o (l ++ (a ++ r))).ι}
    {k : (listObj o (l ++ (b ++ r))).ι} (h : slabMap o l f r i k ≠ 0) :
    ∃ (iL : (listObj o l).ι) (i₁ : (listObj o a).ι) (k₁ : (listObj o b).ι)
      (iR : (listObj o r).ι), i = join o l (a ++ r) (iL, join o a r (i₁, iR)) ∧
        k = join o l (b ++ r) (iL, join o b r (k₁, iR)) ∧ f i₁ k₁ ≠ 0 := by
  obtain ⟨⟨iL, I⟩, rfl⟩ : ∃ p, join o l (a ++ r) p = i := ⟨_, join_split o l (a ++ r) i⟩
  obtain ⟨⟨kL, K⟩, rfl⟩ : ∃ p, join o l (b ++ r) p = k := ⟨_, join_split o l (b ++ r) k⟩
  obtain ⟨rfl, h'⟩ := slabMap_apply_join_ne_zero o l f r h
  obtain ⟨⟨i₁, iR⟩, rfl⟩ : ∃ p, join o a r p = I := ⟨_, join_split o a r I⟩
  obtain ⟨⟨k₁, kR⟩, rfl⟩ : ∃ p, join o b r p = K := ⟨_, join_split o b r K⟩
  rw [slabMap_nil_apply_join] at h'
  have h₁ : (f ▷ listObj o r) (i₁, iR) (k₁, kR) ≠ 0 := by
    intro e
    rw [e, Limits.zero_comp, Limits.comp_zero] at h'
    exact h' rfl
  by_cases hR : iR = kR
  · subst hR
    rw [whiskerRight_apply_self] at h₁
    refine ⟨iL, i₁, k₁, iR, rfl, rfl, fun e => h₁ ?_⟩
    rw [e, MonoidalPreadditive.zero_whiskerRight]
  · exact absurd (whiskerRight_apply_of_ne f (listObj o r) i₁ k₁ hR) h₁

variable {o} {o' : S.Label → Mat_ C}

/-- The entry of a slab map without passive strands on the left, at two members with the same
passive members, depends only on the objects of the letters and on the entry of the middle
morphism. -/
theorem slabMap_nil_heq {a b : List S.Label} (f : listObj o a ⟶ listObj o b)
    (f' : listObj o' a ⟶ listObj o' b) (r : List S.Label) {i₁ : (listObj o a).ι}
    {i₁' : (listObj o' a).ι} {k₁ : (listObj o b).ι} {k₁' : (listObj o' b).ι}
    {iR : (listObj o r).ι} {iR' : (listObj o' r).ι}
    (hi : (lab o a i₁).map (letterObj o) = (lab o' a i₁').map (letterObj o'))
    (hk : (lab o b k₁).map (letterObj o) = (lab o' b k₁').map (letterObj o'))
    (hR : (lab o r iR).map (letterObj o) = (lab o' r iR').map (letterObj o'))
    (hf : HEq (f i₁ k₁) (f' i₁' k₁')) :
    HEq (slabMap o [] f r (join o a r (i₁, iR)) (join o b r (k₁, iR)))
      (slabMap o' [] f' r (join o' a r (i₁', iR')) (join o' b r (k₁', iR'))) := by
  rw [slabMap_nil_apply_join, slabMap_nil_apply_join, whiskerRight_apply_self,
    whiskerRight_apply_self]
  have ea : (listObj o a).X i₁ = (listObj o' a).X i₁' := listObj_X_eq_of_map_eq o hi
  have eb : (listObj o b).X k₁ = (listObj o' b).X k₁' := listObj_X_eq_of_map_eq o hk
  have er : (listObj o r).X iR = (listObj o' r).X iR' := listObj_X_eq_of_map_eq o hR
  have e₀ : (listObj o (a ++ r)).X (join o a r (i₁, iR)) =
      (listObj o' (a ++ r)).X (join o' a r (i₁', iR')) :=
    listObj_X_eq_of_map_eq o (by rw [map_lab_join, map_lab_join, hi, hR])
  have e₃ : (listObj o (b ++ r)).X (join o b r (k₁, iR)) =
      (listObj o' (b ++ r)).X (join o' b r (k₁', iR')) :=
    listObj_X_eq_of_map_eq o (by rw [map_lab_join, map_lab_join, hk, hR])
  have hA : HEq ((appIso o a r).hom (join o a r (i₁, iR)) (i₁, iR))
      ((appIso o' a r).hom (join o' a r (i₁', iR')) (i₁', iR')) :=
    ((appIso_hom_apply_join o a r (i₁, iR)).trans (appIso_hom_heq hi hR)).trans
      (appIso_hom_apply_join o' a r (i₁', iR')).symm
  have hB : HEq ((appIso o b r).inv (k₁, iR) (join o b r (k₁, iR)))
      ((appIso o' b r).inv (k₁', iR') (join o' b r (k₁', iR'))) :=
    ((appIso_inv_apply_join o b r (k₁, iR)).trans (appIso_inv_heq hk hR)).trans
      (appIso_inv_apply_join o' b r (k₁', iR')).symm
  exact heq_comp e₀ (congrArg₂ (· ⊗ ·) ea er) e₃ hA
    (heq_comp (congrArg₂ (· ⊗ ·) ea er) (congrArg₂ (· ⊗ ·) eb er) e₃
      (whiskerRight_heq ea eb er hf) hB)

/-- The entry of a slab map at two members with the same passive members depends only on the
objects of the letters and on the entry of the middle morphism. -/
theorem slabMap_heq (l : List S.Label) {a b : List S.Label} (f : listObj o a ⟶ listObj o b)
    (f' : listObj o' a ⟶ listObj o' b) (r : List S.Label) {iL : (listObj o l).ι}
    {iL' : (listObj o' l).ι} {i₁ : (listObj o a).ι} {i₁' : (listObj o' a).ι}
    {k₁ : (listObj o b).ι} {k₁' : (listObj o' b).ι} {iR : (listObj o r).ι}
    {iR' : (listObj o' r).ι}
    (hL : (lab o l iL).map (letterObj o) = (lab o' l iL').map (letterObj o'))
    (hi : (lab o a i₁).map (letterObj o) = (lab o' a i₁').map (letterObj o'))
    (hk : (lab o b k₁).map (letterObj o) = (lab o' b k₁').map (letterObj o'))
    (hR : (lab o r iR).map (letterObj o) = (lab o' r iR').map (letterObj o'))
    (hf : HEq (f i₁ k₁) (f' i₁' k₁')) :
    HEq (slabMap o l f r (join o l (a ++ r) (iL, join o a r (i₁, iR)))
        (join o l (b ++ r) (iL, join o b r (k₁, iR))))
      (slabMap o' l f' r (join o' l (a ++ r) (iL', join o' a r (i₁', iR')))
        (join o' l (b ++ r) (iL', join o' b r (k₁', iR')))) := by
  induction l with
  | nil => exact slabMap_nil_heq f f' r hi hk hR hf
  | cons x l ih =>
    obtain ⟨i₀, iL⟩ := iL
    obtain ⟨i₀', iL'⟩ := iL'
    have hL' : (o x).X i₀ = (o' x).X i₀' ∧
        (lab o l iL).map (letterObj o) = (lab o' l iL').map (letterObj o') := by
      have := hL
      simp only [lab_cons, List.map_cons, List.cons.injEq] at this
      exact this
    have e : ∀ (o : S.Label → Mat_ C) (f : listObj o a ⟶ listObj o b) (i₀ : (o x).ι)
        (I : (listObj o (l ++ (a ++ r))).ι) (K : (listObj o (l ++ (b ++ r))).ι),
        slabMap o (x :: l) f r (i₀, I) (i₀, K) = (o x).X i₀ ◁ slabMap o l f r I K :=
      fun o f i₀ I K => whiskerLeft_apply_self (o x) (slabMap o l f r) i₀ I K
    have e₁ : (listObj o (l ++ (a ++ r))).X (join o l (a ++ r) (iL, join o a r (i₁, iR))) =
        (listObj o' (l ++ (a ++ r))).X (join o' l (a ++ r) (iL', join o' a r (i₁', iR'))) :=
      listObj_X_eq_of_map_eq o (by
        rw [map_lab_join, map_lab_join, map_lab_join, map_lab_join, hL'.2, hi, hR])
    have e₂ : (listObj o (l ++ (b ++ r))).X (join o l (b ++ r) (iL, join o b r (k₁, iR))) =
        (listObj o' (l ++ (b ++ r))).X (join o' l (b ++ r) (iL', join o' b r (k₁', iR'))) :=
      listObj_X_eq_of_map_eq o (by
        rw [map_lab_join, map_lab_join, map_lab_join, map_lab_join, hL'.2, hk, hR])
    exact ((heq_of_eq (e o f i₀ _ _)).trans
      (whiskerLeft_heq hL'.1 e₁ e₂ (ih hL'.2))).trans (heq_of_eq (e o' f' i₀' _ _)).symm

end Slab

end CategoryTheory.Mat_
