import Canon.Other.Proofs.Lemmas.Category.Monoidal.ClosedComposites

/-!
# Closed composites of elbows and twisted letters

In a symmetric monoidal category two different letters carry elbows with the zigzag equations,
and every letter a class of twists, endomorphisms of its object, such that a twist on either leg
of the coevaluation can be moved to the other. A composite of elbows, exchanges and twists from
the empty product to itself is then a product of loops, each a coevaluation, one twist on the
first letter and an evaluation.

## Main definitions

* `CobordismLow.TwistedComposites.IsTwist`: a twist of one letter of a product.
* `CobordismLow.TwistedComposites.IsComposite`: composites of elbows, exchanges and twists.
* `CobordismLow.TwistedComposites.loops`: a product of loops.

## Main results

* `CobordismLow.TwistedComposites.IsComposite.exists_eq_loops`: closed composites are products
  of loops.
-/

namespace CobordismLow.TwistedComposites

open CategoryTheory MonoidalCategory Canon.MonoidalElbows

universe v u o

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

section Naturality

variable {X X' Y Y' : C}

/-- An exchange carries a morphism of the first factor to the second. -/
theorem whiskerRight_swap (f : X ⟶ X') (Y Z : C) :
    f ▷ (Y ⊗ Z) ≫ swap X' Y Z = swap X Y Z ≫ Y ◁ f ▷ Z := by
  simp only [swap, associator_inv_naturality_left_assoc, Category.assoc]
  rw [← comp_whiskerRight_assoc, BraidedCategory.braiding_naturality_left,
    comp_whiskerRight_assoc, associator_naturality_middle]

/-- An exchange carries a morphism of the second factor to the first. -/
theorem whiskerLeft_whiskerRight_swap (g : Y ⟶ Y') (X Z : C) :
    X ◁ g ▷ Z ≫ swap X Y' Z = swap X Y Z ≫ g ▷ (X ⊗ Z) := by
  simp only [swap, associator_inv_naturality_middle_assoc, Category.assoc]
  rw [← comp_whiskerRight_assoc, BraidedCategory.braiding_naturality_right,
    comp_whiskerRight_assoc, associator_naturality_left]

omit [SymmetricCategory C] in
/-- A morphism of the first inserted factor turns the coevaluation. -/
theorem coevFirst_comp_whiskerRight {A A' B : C} (c : 𝟙_ C ⟶ A ⊗ B) (f : A ⟶ A') (X : C) :
    coevFirst c X ≫ f ▷ (B ⊗ X) = coevFirst (c ≫ f ▷ B) X := by
  simp [coevFirst]

omit [SymmetricCategory C] in
/-- A morphism of the second inserted factor turns the coevaluation. -/
theorem coevFirst_comp_whiskerLeft {A B B' : C} (c : 𝟙_ C ⟶ A ⊗ B) (g : B ⟶ B') (X : C) :
    coevFirst c X ≫ A ◁ g ▷ X = coevFirst (c ≫ A ◁ g) X := by
  simp [coevFirst]

variable {A B : C} {e : A ⊗ B ⟶ 𝟙_ C} {c : 𝟙_ C ⟶ A ⊗ B}

/-- A zigzag on the first factor with a twisted coevaluation leaves the twist. -/
theorem coev_swap_swap_ev_twist (hz : IsZigzag e c) (f : A ⟶ A) (X : C) :
    A ◁ coevFirst (c ≫ f ▷ B) X ≫ A ◁ swap A B X ≫ evFirst e (A ⊗ X) = f ▷ X := by
  rw [← coevFirst_comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc A (f ▷ (B ⊗ X)), whiskerRight_swap,
    MonoidalCategory.whiskerLeft_comp_assoc, evFirst_naturality,
    reassoc_of% hz.coev_swap_swap_ev]

/-- A zigzag on the second factor with a twisted coevaluation leaves the twist. -/
theorem coev_swap_ev_twist (hz : IsZigzag e c) (g : B ⟶ B) (X : C) :
    coevFirst (c ≫ A ◁ g) (B ⊗ X) ≫ A ◁ swap B B X ≫ evFirst e (B ⊗ X) = g ▷ X := by
  rw [← coevFirst_comp_whiskerLeft, Category.assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc A (g ▷ (B ⊗ X)), whiskerRight_swap,
    MonoidalCategory.whiskerLeft_comp_assoc, evFirst_naturality,
    reassoc_of% hz.coev_swap_ev]

omit [SymmetricCategory C] in
/-- The two sides of a composite in front are whiskered in turn. -/
theorem whiskerLeft_assoc₃ (Z : C) {P Q R W : C} (f : P ⟶ Q) (g : Q ⟶ R) (m : Z ⊗ R ⟶ W) :
    Z ◁ f ≫ Z ◁ g ≫ m = Z ◁ (f ≫ g) ≫ m := by simp

/-- An inserted pair passes a factor that is brought to the front. -/
@[reassoc]
theorem coevFirst_pass {X X' : C} (c : 𝟙_ C ⟶ A ⊗ B) (Z : C) (m : X' ⟶ Z ⊗ X) :
    coevFirst c X' ≫ A ◁ (B ◁ m ≫ swap B Z X) ≫ swap A Z (B ⊗ X) = m ≫ Z ◁ coevFirst c X := by
  rw [whiskerLeft_coevFirst, ← coevFirst_naturality_assoc,
    MonoidalCategory.whiskerLeft_comp, Category.assoc]

/-- An inserted pair both of whose legs pass factors that are then evaluated is an evaluation
followed by an inserted pair. -/
theorem coevFirst_pass_pass_evFirst {X X' X'' : C} (e : A ⊗ B ⟶ 𝟙_ C) (c : 𝟙_ C ⟶ A ⊗ B)
    (m : X'' ⟶ A ⊗ X') (n : X' ⟶ B ⊗ X) :
    coevFirst c X'' ≫ A ◁ (B ◁ m ≫ swap B A X') ≫ swap A A (B ⊗ X') ≫
        A ◁ (A ◁ (B ◁ n ≫ swap B B X) ≫ swap A B (B ⊗ X)) ≫ evFirst e _ =
      (m ≫ A ◁ n) ≫ evFirst e X ≫ coevFirst c X := by
  rw [coevFirst_pass_assoc, whiskerLeft_assoc₃, coevFirst_pass, MonoidalCategory.whiskerLeft_comp,
    Category.assoc, evFirst_naturality, Category.assoc]

end Naturality

variable {O : Type o} (obj : O → C) {a b : O} (S : ∀ x, (obj x ⟶ obj x) → Prop)
  (e : obj a ⊗ obj b ⟶ 𝟙_ C) (c : 𝟙_ C ⟶ obj a ⊗ obj b)

/-- A twist of one letter, the others unchanged. -/
inductive IsTwist : ∀ {L : List O}, (nest obj L ⟶ nest obj L) → Prop
  /-- A twist of the first letter. -/
  | front {x : O} {h : obj x ⟶ obj x} (hh : S x h) (L : List O) :
      IsTwist (L := x :: L) (h ▷ nest obj L)
  /-- A twist behind a letter. -/
  | cons (x : O) {L : List O} {τ : nest obj L ⟶ nest obj L} (hτ : IsTwist τ) :
      IsTwist (L := x :: L) (obj x ◁ τ)

/-- Composites of exchanges and twists anywhere, and of elbows at the front. -/
inductive IsComposite : ∀ {L L' : List O}, (nest obj L ⟶ nest obj L') → Prop
  /-- A composite of exchanges. -/
  | exchange {L L' : List O} {p : nest obj L ⟶ nest obj L'} (hp : IsExchange obj p) :
      IsComposite p
  /-- A twist. -/
  | twist {L : List O} {τ : nest obj L ⟶ nest obj L} (hτ : IsTwist obj S τ) : IsComposite τ
  /-- The first two letters evaluated. -/
  | ev (L : List O) : IsComposite (L := a :: b :: L) (L' := L) (evFirst e (nest obj L))
  /-- Two letters inserted at the front. -/
  | coev (L : List O) : IsComposite (L := L) (L' := a :: b :: L) (coevFirst c (nest obj L))
  /-- A composite. -/
  | comp {L L' L'' : List O} {p : nest obj L ⟶ nest obj L'} {q : nest obj L' ⟶ nest obj L''}
      (hp : IsComposite p) (hq : IsComposite q) : IsComposite (p ≫ q)

/-- The loop of a twist of the first letter. -/
def loop (f : obj a ⟶ obj a) : 𝟙_ C ⟶ 𝟙_ C := c ≫ f ▷ obj b ≫ e

/-- The product of the loops of a list of twists. -/
def loops (l : List (obj a ⟶ obj a)) : 𝟙_ C ⟶ 𝟙_ C :=
  l.foldr (fun f x ↦ loop obj e c f ≫ x) (𝟙 _)

omit [SymmetricCategory C] in
/-- A loop appended to a product is composed last. -/
theorem loops_append_singleton (l : List (obj a ⟶ obj a)) (f : obj a ⟶ obj a) :
    loops obj e c (l ++ [f]) = loops obj e c l ≫ loop obj e c f := by
  induction l with
  | nil => simp [loops]
  | cons g l ih =>
    change loop obj e c g ≫ loops obj e c (l ++ [f]) = _
    rw [ih]
    exact (Category.assoc _ _ _).symm

/-- What evaluations after exchanges and twists, times loops, can make of a product. -/
inductive IsMatching : ∀ {L : List O}, (nest obj L ⟶ 𝟙_ C) → Prop
  /-- Nothing to evaluate. -/
  | nil : IsMatching (L := []) (𝟙 (𝟙_ C))
  /-- A further loop. -/
  | loop {L : List O} {g : nest obj L ⟶ 𝟙_ C} {f : obj a ⟶ obj a} (hf : S a f)
      (hg : IsMatching g) : IsMatching (g ≫ loop obj e c f)
  /-- A further pair. -/
  | ev {L : List O} {g : nest obj L ⟶ 𝟙_ C} (hg : IsMatching g) :
      IsMatching (L := a :: b :: L) (evFirst e (nest obj L) ≫ g)
  /-- Letters in another order. -/
  | exchange {L L' : List O} {p : nest obj L ⟶ nest obj L'} {g : nest obj L' ⟶ 𝟙_ C}
      (hp : IsExchange obj p) (hg : IsMatching g) : IsMatching (p ≫ g)
  /-- A letter twisted first. -/
  | twist {L : List O} {τ : nest obj L ⟶ nest obj L} {g : nest obj L ⟶ 𝟙_ C}
      (hτ : IsTwist obj S τ) (hg : IsMatching g) : IsMatching (τ ≫ g)

variable {obj S e c}

/-- A twist after exchanges is a twist before them. -/
theorem exists_twist_of_isExchange {L L' : List O} {p : nest obj L ⟶ nest obj L'}
    (h : IsExchange obj p) {τ : nest obj L' ⟶ nest obj L'} (hτ : IsTwist obj S τ) :
    ∃ τ' : nest obj L ⟶ nest obj L, IsTwist obj S τ' ∧ p ≫ τ = τ' ≫ p := by
  induction h with
  | id => exact ⟨τ, hτ, by simp⟩
  | comp _ _ ihp ihq =>
    obtain ⟨τ₁, h₁, e₁⟩ := ihq hτ
    obtain ⟨τ₂, h₂, e₂⟩ := ihp h₁
    exact ⟨τ₂, h₂, by rw [Category.assoc, e₁, reassoc_of% e₂]⟩
  | cons x _ ih =>
    cases hτ with
    | front hh _ => exact ⟨_, .front hh _, whisker_exchange _ _⟩
    | cons _ hτ =>
      obtain ⟨τ', h', e'⟩ := ih hτ
      exact ⟨_, .cons x h', by rw [← whiskerLeft_comp, e', whiskerLeft_comp]⟩
  | swap x y L =>
    cases hτ with
    | front hh _ => exact ⟨_, .cons x (.front hh L), (whiskerLeft_whiskerRight_swap _ _ _).symm⟩
    | cons _ hτ =>
      cases hτ with
      | front hh _ => exact ⟨_, .front hh (y :: L), (whiskerRight_swap _ _ _).symm⟩
      | cons _ hτ => exact ⟨_, .cons x (.cons y hτ), (swap_naturality _ _ _).symm⟩

/-- A matching of no letters is a product of loops. -/
theorem IsMatching.exists_eq_loops {L : List O} {g : nest obj L ⟶ 𝟙_ C}
    (h : IsMatching obj S e c g) (hL : L = []) :
    ∃ l : List (obj a ⟶ obj a), (∀ f ∈ l, S a f) ∧
      g = eqToHom (congrArg (nest obj) hL) ≫ loops obj e c l := by
  induction h with
  | nil => exact ⟨[], by simp, by simp [loops]⟩
  | @loop L g f hf _ ih =>
    obtain ⟨l, hl, rfl⟩ := ih hL
    refine ⟨l ++ [f], fun x hx ↦ ?_, by rw [loops_append_singleton, Category.assoc]⟩
    rcases List.mem_append.1 hx with h' | h'
    exacts [hl x h', (List.mem_singleton.1 h') ▸ hf]
  | ev => simp at hL
  | @exchange L L' p g hp _ ih =>
    obtain ⟨rfl, rfl⟩ := hp.eq_eqToHom (by simp [hL])
    simpa using ih hL
  | twist hτ => subst hL; nomatch hτ

section Insert

variable (hz : IsZigzag e c) (hab : a ≠ b)
  (hmul : ∀ {f g : obj a ⟶ obj a}, S a f → S a g → S a (f ≫ g))
  (ha : ∀ {f : obj a ⟶ obj a}, S a f → ∃ g, S b g ∧ c ≫ f ▷ obj b = c ≫ obj a ◁ g)
  (hb : ∀ {g : obj b ⟶ obj b}, S b g → ∃ f, S a f ∧ c ≫ obj a ◁ g = c ≫ f ▷ obj b)

include hz hab ha in
/-- A twisted pair inserted in front of an evaluation and exchanged is a matching, if inserting
into what follows gives one. -/
theorem isMatching_coev_pulls_ev {L L₀ L₁ : List O} (P : Pull a (a :: b :: L) L₀)
    (Q : Pull b L₀ L₁) {k : nest obj L₁ ⟶ 𝟙_ C} (hk : IsMatching obj S e c k)
    {f : obj a ⟶ obj a} (hf : S a f)
    (hins : ∀ L', ∀ π : nest obj (a :: b :: L') ⟶ nest obj L₁, IsExchange obj π →
      IsMatching obj S e c (coevFirst (c ≫ f ▷ obj b) (nest obj L') ≫ π ≫ k)) :
    IsMatching obj S e c (coevFirst (c ≫ f ▷ obj b) (nest obj L) ≫ P.hom obj ≫
      obj a ◁ Q.hom obj ≫ evFirst e (nest obj L₁) ≫ k) := by
  cases P with
  | head _ =>
    cases Q with
    | head _ =>
      simp only [Pull.hom, MonoidalCategory.whiskerLeft_id, Category.id_comp,
        coevFirst_evFirst_comp, Category.assoc]
      exact hk.loop hf
    | cons _ Q =>
      obtain ⟨g, hg, hfg⟩ := ha hf
      simp only [Pull.hom, MonoidalCategory.whiskerLeft_comp, Category.id_comp, Category.assoc]
      rw [coevFirst_naturality_assoc, hfg, reassoc_of% coev_swap_ev_twist hz g]
      exact (hk.twist (.front hg _)).exchange Q.isExchange
  | cons _ P =>
    cases P with
    | head _ => exact absurd rfl hab
    | @cons _ _ L₂ P =>
      cases Q with
      | head _ => exact absurd rfl hab
      | cons _ Q =>
        cases Q with
        | head _ =>
          simp only [Pull.hom, MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.assoc]
          rw [coevFirst_pass_assoc, reassoc_of% coev_swap_swap_ev_twist hz f]
          exact (hk.twist (.front hf _)).exchange P.isExchange
        | @cons _ _ L₃ Q =>
          simp only [Pull.hom, Category.assoc]
          rw [reassoc_of% coevFirst_pass_pass_evFirst e (c ≫ f ▷ obj b) (P.hom obj) (Q.hom obj)]
          refine .exchange P.isExchange (.exchange (Q.isExchange.cons a) (.ev ?_))
          simpa using hins L₃ (𝟙 _) (.id _)

include hz hab hmul ha hb in
/-- A matching stays one when a twisted pair is inserted anywhere. -/
theorem IsMatching.insert {L' : List O} {g : nest obj L' ⟶ 𝟙_ C}
    (h : IsMatching obj S e c g) (L : List O) {π : nest obj (a :: b :: L) ⟶ nest obj L'}
    (hπ : IsExchange obj π) {f : obj a ⟶ obj a} (hf : S a f) :
    IsMatching obj S e c (coevFirst (c ≫ f ▷ obj b) (nest obj L) ≫ π ≫ g) := by
  induction h generalizing L f with
  | nil => simpa using hπ.length_eq
  | loop hf' _ ih => simpa only [Category.assoc] using (ih L hπ hf).loop hf'
  | exchange hp _ ih => simpa only [Category.assoc] using ih L (hπ.comp hp) hf
  | twist hτ _ ih =>
    obtain ⟨τ', hτ', hc⟩ := exists_twist_of_isExchange hπ hτ
    rw [reassoc_of% hc, ← Category.assoc]
    cases hτ' with
    | @front _ h hh _ =>
      rw [coevFirst_comp_whiskerRight, Category.assoc, ← comp_whiskerRight]
      exact ih L hπ (hmul hf hh)
    | cons _ hτ' =>
      cases hτ' with
      | @front _ g hg _ =>
        obtain ⟨f', hf', he⟩ := hb hg
        rw [coevFirst_comp_whiskerLeft, Category.assoc, ← whisker_exchange, reassoc_of% he,
          ← comp_whiskerRight]
        exact ih L hπ (hmul hf' hf)
      | cons _ hτ' =>
        rw [coevFirst_naturality, Category.assoc]
        exact (ih L hπ hf).twist hτ'
  | @ev L'' g hg ih =>
    obtain ⟨L₀, P, π₁, hπ₁, rfl⟩ := hπ.factor
    obtain ⟨L₁, Q, π₂, hπ₂, rfl⟩ := hπ₁.factor
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, evFirst_naturality_assoc]
    exact isMatching_coev_pulls_ev hz hab ha P Q (hg.exchange hπ₂) hf fun L' π hπ' ↦ by
      simpa only [Category.assoc] using ih L' (hπ'.comp hπ₂) hf

variable (hone : S a (𝟙 (obj a)))

include hz hab hmul ha hb hone in
/-- A composite followed by a matching is a matching. -/
theorem IsComposite.isMatching {L L' : List O} {p : nest obj L ⟶ nest obj L'}
    (h : IsComposite obj S e c p) {g : nest obj L' ⟶ 𝟙_ C} (hg : IsMatching obj S e c g) :
    IsMatching obj S e c (p ≫ g) := by
  induction h with
  | exchange hp => exact hg.exchange hp
  | twist hτ => exact hg.twist hτ
  | ev L => exact hg.ev
  | coev L => simpa using hg.insert hz hab hmul ha hb L (.id _) hone
  | comp _ _ ihp ihq => rw [Category.assoc]; exact ihp (ihq hg)

include hz hab hmul ha hb hone in
/-- A composite of elbows, exchanges and twists from the empty product to itself is a product of
loops. -/
theorem IsComposite.exists_eq_loops {p : nest obj [] ⟶ nest obj []}
    (h : IsComposite obj S e c p) :
    ∃ l : List (obj a ⟶ obj a), (∀ f ∈ l, S a f) ∧ p = loops obj e c l := by
  obtain ⟨l, hl, hp⟩ := (h.isMatching hz hab hmul ha hb hone .nil).exists_eq_loops rfl
  exact ⟨l, hl, by simpa using hp⟩

end Insert

/-- A letter may be put in front of a composite. -/
theorem IsComposite.cons (x : O) {L L' : List O} {p : nest obj L ⟶ nest obj L'}
    (h : IsComposite obj S e c p) :
    IsComposite obj S e c (L := x :: L) (L' := x :: L') (obj x ◁ p) := by
  induction h with
  | exchange hp => exact .exchange (hp.cons x)
  | twist hτ => exact .twist (hτ.cons x)
  | comp _ _ ihp ihq =>
    rw [MonoidalCategory.whiskerLeft_comp]
    exact ihp.comp ihq
  | ev L =>
    rw [whiskerLeft_evFirst, ← Category.assoc]
    exact (IsComposite.exchange ((IsExchange.swap x a (b :: L)).comp
      ((IsExchange.swap x b L).cons a))).comp (.ev (x :: L))
  | coev L =>
    rw [whiskerLeft_coevFirst]
    exact (IsComposite.coev (x :: L)).comp
      (.exchange (((IsExchange.swap b x L).cons a).comp (.swap a x (b :: L))))

end CobordismLow.TwistedComposites
