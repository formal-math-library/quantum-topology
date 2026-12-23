/-
Closed words cut at one strand.
-/
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SeifertModel.Pieces

/-!
# Closed words cut at one strand

The product of a line with a marked strand is the product of the strands up to it with that of the
strands after it.  Letters before the marked strand act on the first factor and letters after it
on the product of the marked strand with the second, so a word that goes back and forth between
the two sides is a composite of morphisms of these two kinds.

## Main definitions

* `Canon.BraidLine.lineEnd`: the endomorphism of a line given by a closed word.
* `Canon.BraidLine.snocIso`, `Canon.BraidLine.splitIso`: the products at the marked strand.

## Main results

* `Canon.BraidLine.lineEnd_splitIso_left`, `Canon.BraidLine.lineEnd_splitIso_right`: the letters
  of the two sides.
* `Canon.BraidLine.lineEnd_pair`: a clasp of two strands.
* `Canon.BraidLine.lineEnd_last_clasp`, `Canon.BraidLine.lineEnd_before_last`: the letters at and
  before a last strand.
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace Canon.BraidLine

universe v u w'

variable {α : Type w'} {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The endomorphism of a line that a closed word gives. -/
def lineEnd (f : α → C) {L : List α} {v : List (ℕ × Bool)} (h : top L v = L) :
    tensorList f L ⟶ tensorList f L :=
  act f L v ≫ eqToHom (congrArg (tensorList f) h)

/-- The endomorphism on an equal line. -/
theorem lineEnd_cast (f : α → C) {L L' : List α} (e : L = L') {v : List (ℕ × Bool)}
    (h : top L v = L) (h' : top L' v = L') :
    lineEnd f h ≫ eqToHom (congrArg (tensorList f) e) =
      eqToHom (congrArg (tensorList f) e) ≫ lineEnd f h' := by
  subst e; simp

/-- The endomorphism of a product of two closed words. -/
theorem lineEnd_append (f : α → C) {L : List α} {u v : List (ℕ × Bool)} (hu : top L u = L)
    (hv : top L v = L) (h : top L (u ++ v) = L) :
    lineEnd f h = lineEnd f hu ≫ lineEnd f hv := by
  have key : ∀ {S : List α} (eS : S = L) (e : top S v = L),
      act f S v ≫ eqToHom (congrArg (tensorList f) e) =
        eqToHom (congrArg (tensorList f) eS) ≫ lineEnd f hv := by
    intro S eS e
    subst eS
    simp [lineEnd]
  rw [lineEnd, lineEnd, act_append]
  simp only [Category.assoc, eqToHom_trans]
  exact congrArg (_ ≫ ·) (key hu ((top_append _ _ _).symm.trans h))

/-- The product of a line and a last strand. -/
def snocIso (f : α → C) (l : List α) (x : α) :
    tensorList f (l ++ [x]) ≅ tensorList f l ⊗ f x :=
  tensorListAppendIso f l [x] ≪≫ whiskerLeftIso (tensorList f l) (ρ_ (f x))

/-- The product of a line cut at the marked strand `x`. -/
def splitIso (f : α → C) (l : List α) (x : α) (B : List α) :
    tensorList f (l ++ [x] ++ B) ≅ (tensorList f l ⊗ f x) ⊗ tensorList f B :=
  tensorListAppendIso f (l ++ [x]) B ≪≫ whiskerRightIso (snocIso f l x) (tensorList f B)

/-- Letters before the marked strand act on the first factor. -/
theorem lineEnd_splitIso_left (f : α → C) {l : List α} {x : α} {B : List α}
    {v : List (ℕ × Bool)} (hv : ∀ y ∈ v, y.1 < l.length) (h : top (l ++ [x] ++ B) v = l ++ [x] ++ B)
    (h' : top (l ++ [x]) v = l ++ [x]) :
    lineEnd f h ≫ (splitIso f l x B).hom = (splitIso f l x B).hom ≫
      ((snocIso f l x).inv ≫ lineEnd f h' ≫ (snocIso f l x).hom) ▷ tensorList f B := by
  have hlen : ∀ y ∈ v, y.1 + 1 < (l ++ [x]).length := fun y hy => by
    have := hv y hy; simp; omega
  have key : ∀ {T : List α} (eT : T = l ++ [x]) (e : top (l ++ [x] ++ B) v = T ++ B)
      (b : tensorList f (l ++ [x]) ⟶ tensorList f T),
      act f (l ++ [x] ++ B) v ≫ eqToHom (congrArg (tensorList f) e) ≫
          (tensorListAppendIso f T B).hom =
        (tensorListAppendIso f (l ++ [x]) B).hom ≫ b ▷ tensorList f B →
      lineEnd f h ≫ (tensorListAppendIso f (l ++ [x]) B).hom =
        (tensorListAppendIso f (l ++ [x]) B).hom ≫
          (b ≫ eqToHom (congrArg (tensorList f) eT)) ▷ tensorList f B := by
    intro T eT e b hb
    subst eT
    rw [eqToHom_refl, Category.comp_id, ← hb, lineEnd, Category.assoc]
  have h₁ := key h' (top_append_right _ _ _ hlen) _ (act_append_right f (l ++ [x]) B v hlen)
  simp only [splitIso, Iso.trans_hom, whiskerRightIso_hom, Category.assoc]
  rw [reassoc_of% h₁]
  simp [lineEnd]

/-- Letters after the marked strand act on it and the second factor. -/
theorem lineEnd_splitIso_right (f : α → C) {l : List α} {x : α} {B : List α}
    {q : List (ℕ × Bool)} (hq' : top (x :: B) q = x :: B)
    (h : top (l ++ [x] ++ B) (shift l.length q) = l ++ [x] ++ B) :
    lineEnd f h ≫ (splitIso f l x B).hom = (splitIso f l x B).hom ≫
      (α_ _ _ _).hom ≫ tensorList f l ◁ lineEnd f hq' ≫ (α_ _ _ _).inv := by
  have e₀ : l ++ x :: B = l ++ [x] ++ B := by simp
  have hQ : top (l ++ x :: B) (shift l.length q) = l ++ x :: B := by rw [top_shift, hq']
  have h₁ : lineEnd f hQ ≫ (tensorListAppendIso f l (x :: B)).hom =
      (tensorListAppendIso f l (x :: B)).hom ≫ tensorList f l ◁ lineEnd f hq' :=
    (Category.assoc _ _ _).trans (act_shift f l (x :: B) (x :: B) q hq' hQ)
  have hI : (splitIso f l x B).hom = eqToHom (congrArg (tensorList f) e₀).symm ≫
      (tensorListAppendIso f l (x :: B)).hom ≫ (α_ _ _ _).inv := by
    have key : ∀ {U U' R P X K : C} (j : U ≅ P ⊗ X ⊗ K) (p : U' = U) (j' : U' ⟶ R ⊗ K)
        (r : R ⟶ P ⊗ X ⊗ 𝟙_ C),
        j' ≫ r ▷ K = eqToHom p ≫ j.hom ≫
          P ◁ (X ◁ (λ_ K).inv ≫ (α_ X (𝟙_ C) K).inv) ≫ (α_ _ _ _).inv →
        j' ≫ (r ≫ P ◁ (ρ_ X).hom) ▷ K = eqToHom p ≫ j.hom ≫ (α_ P X K).inv := by
      intro U U' R P X K j p j' r h
      rw [comp_whiskerRight, reassoc_of% h]
      congr 2
      monoidal
    simp only [splitIso, snocIso, Iso.trans_hom, whiskerRightIso_hom]
    exact key (tensorListAppendIso f l (x :: B)) (congrArg (tensorList f) e₀).symm _ _
      (tensorListAppendIso_assoc f l [x] B)
  have key : ∀ {U' U V Z : C} (p : U' ⟶ U) (M : U' ⟶ U') (N : U ⟶ U) (j : U ⟶ V) (n : V ⟶ V)
      (a : Z ≅ V), M ≫ p = p ≫ N → N ≫ j = j ≫ n →
      M ≫ p ≫ j ≫ a.inv = (p ≫ j ≫ a.inv) ≫ a.hom ≫ n ≫ a.inv := by
    intro U' U V Z p M N j n a h h'
    rw [reassoc_of% h, reassoc_of% h']
    simp
  rw [hI]
  exact key _ _ _ _ _ (α_ (tensorList f l) (f x) (tensorList f B))
    (lineEnd_cast f e₀.symm h hQ) h₁

/-- The two letters of a clasp keep the line. -/
theorem top_pair (x y : α) (b : Bool) : top [x, y] [(0, b), (0, b)] = [x, y] := rfl

/-- Two strands clasped act by their double crossing. -/
theorem lineEnd_pair (f : α → C) (x y : α) (b : Bool) :
    lineEnd f (top_pair x y b) =
      (whiskerLeftIso (f x) (ρ_ (f y))).hom ≫
        (overUnder (f x) (f y) b ≫ overUnder (f y) (f x) b) ≫
        (whiskerLeftIso (f x) (ρ_ (f y))).inv := by
  show (((α_ _ _ _).inv ≫ overUnder (f x) (f y) b ▷ 𝟙_ C ≫ (α_ _ _ _).hom) ≫
    ((α_ _ _ _).inv ≫ overUnder (f y) (f x) b ▷ 𝟙_ C ≫ (α_ _ _ _).hom) ≫ 𝟙 _) ≫ 𝟙 _ = _
  simp only [Category.comp_id, whiskerLeftIso_hom, whiskerLeftIso_inv]
  monoidal

/-- The clasp of a last strand with the strand before it, in the product of a line with these. -/
theorem lineEnd_last_clasp {α : Type*} (f : α → C) (l : List α) (s t : α) (b : Bool)
    (h : top (l ++ [s] ++ [t]) [(l.length, b), (l.length, b)] = l ++ [s] ++ [t]) :
    lineEnd f h ≫ ((splitIso f l s [t]).hom ≫ (tensorList f l ⊗ f s) ◁ (ρ_ (f t)).hom) =
      ((splitIso f l s [t]).hom ≫ (tensorList f l ⊗ f s) ◁ (ρ_ (f t)).hom) ≫
        (α_ _ _ _).hom ≫ tensorList f l ◁ (overUnder (f s) (f t) b ≫ overUnder (f t) (f s) b) ≫
          (α_ _ _ _).inv := by
  have key : ∀ {U P S T T' : C} (L : U ⟶ U) (I : U ⟶ (P ⊗ S) ⊗ T') (r : T' ≅ T)
      (M : S ⊗ T ⟶ S ⊗ T),
      L ≫ I = I ≫ (α_ P S T').hom ≫
          P ◁ ((whiskerLeftIso S r).hom ≫ M ≫ (whiskerLeftIso S r).inv) ≫ (α_ P S T').inv →
      L ≫ (I ≫ (P ⊗ S) ◁ r.hom) =
        (I ≫ (P ⊗ S) ◁ r.hom) ≫ (α_ P S T).hom ≫ P ◁ M ≫ (α_ P S T).inv := by
    intro U P S T T' L I r M h
    rw [reassoc_of% h]
    simp
  refine key _ _ (ρ_ (f t)) _ ?_
  have hsplit := lineEnd_splitIso_right f (q := [(0, b), (0, b)]) (top_pair s t b) h
  rw [lineEnd_pair] at hsplit
  exact hsplit

/-- Letters before a marked strand, in the product of the line with that and a last strand. -/
theorem lineEnd_before_last {α : Type*} (f : α → C) (l : List α) (s t : α)
    {v : List (ℕ × Bool)} (hv : ∀ y ∈ v, y.1 < l.length)
    (h' : top (l ++ [s]) v = l ++ [s]) (h : top (l ++ [s] ++ [t]) v = l ++ [s] ++ [t]) :
    lineEnd f h ≫ ((splitIso f l s [t]).hom ≫ (tensorList f l ⊗ f s) ◁ (ρ_ (f t)).hom) =
      ((splitIso f l s [t]).hom ≫ (tensorList f l ⊗ f s) ◁ (ρ_ (f t)).hom) ≫
        ((snocIso f l s).inv ≫ lineEnd f h' ≫ (snocIso f l s).hom) ▷ f t := by
  have key : ∀ {U P T T' : C} (L : U ⟶ U) (I : U ⟶ P ⊗ T') (r : T' ⟶ T) (A : P ⟶ P),
      L ≫ I = I ≫ A ▷ T' → L ≫ (I ≫ P ◁ r) = (I ≫ P ◁ r) ≫ A ▷ T := by
    intro U P T T' L I r A h
    rw [reassoc_of% h, Category.assoc, whisker_exchange]
  exact key _ _ _ _ (lineEnd_splitIso_left f hv h h')

variable [RightRigidCategory C] [RibbonCategory C] {k : Type*} [Field k] [Preadditive C]
  [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] [IsFiniteSemisimpleSpherical k C]

/-- The trace of a closed word is that of its endomorphism. -/
theorem lineTrace_eq_traceScalar_lineEnd (f : α → C) {L : List α} {v : List (ℕ × Bool)}
    (h : top L v = L) : lineTrace k f L v = StateSum.traceScalar k _ (lineEnd f h) :=
  lineTrace_eq h

end Canon.BraidLine

end
