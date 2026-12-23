import Canon.Lemmas.ComplementaryLemmas.BasedSets.Products
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Algebra.FreeMonoid.Basic
import Mathlib.Algebra.GroupWithZero.WithZero
import Mathlib.GroupTheory.Congruence.Hom
import Mathlib.GroupTheory.Perm.Fin

/-!
# The tensor algebra and the symmetric algebra of a based set

The words in the points of a based set `M` besides the base point, together with a zero, are the
tensor algebra of `M`, the sum of the powers `Mⁿ`. The words up to the order of their letters are
the symmetric algebra. The two are treated together: the order does not matter if a proposition `q`
holds.

This file imports no file about `𝕃`-spectra, so that the variants of the monads on `𝕃`-spectra can
be tested on words.

## Main definitions

* `ComplementaryLemmas.BasedSets.wordMonad`: the monad of words.
* `ComplementaryLemmas.BasedSets.wordSummand`: the words of length `n`, as a map from `Mⁿ`.

## Main results

* `ComplementaryLemmas.BasedSets.existsUnique_wordSummand`: the words are the sum of the powers.
-/

open CategoryTheory BasedSetModel

noncomputable section

namespace ComplementaryLemmas.BasedSets

/-- Words are equal up to the order of their letters, if `q` holds. -/
def wordCon (q : Prop) (α : Type) : Con (FreeMonoid α) where
  r v w := v.toList.Perm w.toList ∧ (q ∨ v = w)
  iseqv :=
    { refl := fun _ => ⟨.refl _, .inr rfl⟩
      symm := fun h => ⟨h.1.symm, h.2.imp_right Eq.symm⟩
      trans := fun h h' => ⟨h.1.trans h'.1, h.2.elim .inl fun e => h'.2.imp_right e.trans⟩ }
  mul' {_ v w _} h h' := ⟨h.1.append h'.1, h.2.elim .inl fun e => h'.2.imp_right fun e' =>
    (congrArg (· * w) e).trans (congrArg (v * ·) e')⟩

variable {q : Prop} {L M N : Alg} {R : Type} [MonoidWithZero R] {n : ℕ}

variable (q M) in
/-- The words in the points of `M` besides the base point, up to order if `q` holds, and a zero. -/
abbrev Words : Type := WithZero (wordCon q (Pt M)).Quotient

theorem words_mul_comm (hq : q) (v w : Words q M) : v * w = w * v := by
  rcases v with _ | v
  · exact (zero_mul w).trans (mul_zero w).symm
  · rcases w with _ | w
    · rfl
    · induction v, w using Con.induction_on₂ with
      | H v w => exact congrArg WithZero.coe ((Con.eq _).2 ⟨List.perm_append_comm, .inl hq⟩)

variable (q M) in
/-- The words of one letter. -/
def letter : M ⟶ mkAlg (Words q M) 0 :=
  toMk M (fun x => (ofCar x).elim 0 fun a => ((FreeMonoid.of a : (wordCon q (Pt M)).Quotient) :
    Words q M)) (by rw [ofCar_pt]; rfl)

theorem fn_letter (a : Pt M) : fn (letter q M) a.1 =
    ((FreeMonoid.of a : (wordCon q (Pt M)).Quotient) : Words q M) := by
  change (ofCar a.1).elim 0 _ = _
  rw [ofCar_val]
  rfl

/-- If order matters, then only equal letters commute. -/
theorem eq_of_letter_mul_comm {a b : Pt M} (h : fn (letter False M) a.1 * fn (letter False M) b.1 =
    fn (letter False M) b.1 * fn (letter False M) a.1) : a = b := by
  rw [fn_letter, fn_letter] at h
  have h' := ((Con.eq _).1 (WithZero.coe_injective h)).2.resolve_left id
  exact (List.cons.inj h').1

/-- The homomorphism that takes the letters to given words. -/
def lift (f : M ⟶ mkAlg (Words q N) 0) : Words q M →*₀ Words q N :=
  WithZero.lift' ((wordCon q (Pt M)).lift (FreeMonoid.lift fun a => fn f a.1) fun {v w} h => by
    rcases h.2 with hq | rfl
    · refine (FreeMonoid.lift_apply _ v).trans (Eq.trans ?_ (FreeMonoid.lift_apply _ w).symm)
      exact (h.1.map _).prod_eq' (List.pairwise_of_forall (words_mul_comm hq))
    · rfl)

theorem letter_lift (f : M ⟶ mkAlg (Words q N) 0) : letter q M ≫ ofHom (lift f) = f :=
  hom_ext' fun x => by
    by_cases hx : x = pt M
    · subst hx
      exact (fn_base _).trans (fn_base f).symm
    · exact congrArg (lift f) (fn_letter ⟨x, hx⟩)

/-- Homomorphisms are equal if they agree on the letters. -/
theorem ofHom_ext {g h : Words q M →*₀ R} (e : letter q M ≫ ofHom g = letter q M ≫ ofHom h) :
    ofHom g = ofHom h := by
  refine congrArg ofHom (WithZero.monoidWithZeroHom_ext (Con.hom_ext ?_))
  refine (FreeMonoid.hom_eq fun a => ?_)
  exact (congrArg g (fn_letter a)).symm.trans ((congrArg (fun k => fn k a.1) e).trans
      (congrArg h (fn_letter a)))

variable (q M) in
/-- The product of a word of words. -/
def join : mkAlg (Words q (mkAlg (Words q M) 0)) 0 ⟶ mkAlg (Words q M) 0 := ofHom (lift (𝟙 _))

theorem letter_join : letter q (mkAlg (Words q M) 0) ≫ join q M = 𝟙 _ := letter_lift _

variable (q) in
/-- The words of the images of the letters. -/
def wordMap (f : M ⟶ N) : mkAlg (Words q M) 0 ⟶ mkAlg (Words q N) 0 :=
  ofHom (lift (f ≫ letter q N))

theorem letter_wordMap (f : M ⟶ N) : letter q M ≫ wordMap q f = f ≫ letter q N := letter_lift _

variable (q) in
/-- The monad of words. -/
def wordMonad : Monad Alg where
  obj M := mkAlg (Words q M) 0
  map := wordMap q
  map_id M := ofHom_ext (h := .id _) (letter_lift _)
  map_comp f g := ofHom_ext (h := (lift (g ≫ letter q _)).comp (lift (f ≫ letter q _))) (by
    change letter q _ ≫ wordMap q (f ≫ g) = letter q _ ≫ wordMap q f ≫ wordMap q g
    rw [letter_wordMap, ← Category.assoc, letter_wordMap, Category.assoc, Category.assoc,
      letter_wordMap])
  η := { app := letter q, naturality := fun _ _ f => (letter_wordMap f).symm }
  μ :=
    { app := join q
      naturality := fun M N f => ofHom_ext
        (g := (lift (𝟙 _)).comp (lift (wordMap q f ≫ letter q _)))
        (h := (lift (f ≫ letter q _)).comp (lift (𝟙 _))) (by
          change letter q _ ≫ wordMap q (wordMap q f) ≫ join q N =
            letter q _ ≫ join q M ≫ wordMap q f
          rw [← Category.assoc, ← Category.assoc, letter_wordMap, letter_join, Category.assoc,
            letter_join, Category.comp_id, Category.id_comp]) }
  assoc M := ofHom_ext (g := (lift (𝟙 _)).comp (lift (join q M ≫ letter q _)))
    (h := (lift (𝟙 _)).comp (lift (𝟙 _))) (by
      change letter q _ ≫ wordMap q (join q M) ≫ join q M = letter q _ ≫ join q _ ≫ join q M
      rw [← Category.assoc, ← Category.assoc, letter_wordMap, letter_join, Category.assoc,
        letter_join, Category.comp_id, Category.id_comp])
  left_unit M := letter_join
  right_unit M := ofHom_ext (g := (lift (𝟙 _)).comp (lift (letter q M ≫ letter q _)))
    (h := .id _) (by
      change letter q _ ≫ wordMap q (letter q M) ≫ join q M = letter q M
      rw [← Category.assoc, letter_wordMap, Category.assoc, letter_join, Category.comp_id])

theorem fn_prodMap_letter (n : ℕ) (v : Fin n → Pt M) : fn (prodMap (letter q M) n) (some v) =
    ((FreeMonoid.ofList (List.ofFn v) : (wordCon q (Pt M)).Quotient) : Words q M) := by
  have h := FreeMonoid.lift_ofList FreeMonoid.of (List.ofFn v)
  rw [show FreeMonoid.lift FreeMonoid.of = MonoidHom.id (FreeMonoid (Pt M)) from
    FreeMonoid.hom_eq fun _ => rfl, MonoidHom.id_apply] at h
  rw [h, fn_prodMap, ← Con.coe_mk', ← WithZero.coeMonoidHom_apply, map_list_prod, map_list_prod,
    List.map_ofFn, List.map_ofFn, List.map_ofFn]
  exact congrArg (fun w => (List.ofFn w).prod) (funext fun i => fn_letter (v i))

variable (q) in
/-- The words of length `n`. -/
def wordSummand (n : ℕ) : power n ⟶ (wordMonad q : Alg ⥤ Alg) where
  app M := prodMap (letter q M) n
  naturality _ N f := (pwMap_prodMap f (letter q N) n).trans
    ((congrArg (prodMap · n) (letter_wordMap f).symm).trans (prodMap_ofHom _ _ n).symm)

/-- A function of finite sequences that does not depend on the order has equal values at words that
are equal up to order. -/
theorem apply_get_eq_of_perm {α Y : Type} {v w : List α} (h : v.Perm w)
    (F : ∀ n, (Fin n → α) → Y) (hF : ∀ n (σ : Equiv.Perm (Fin n)) v, F n (v ∘ σ) = F n v) :
    F _ v.get = F _ w.get := by
  induction h generalizing F with
  | nil => rfl
  | cons a h ih =>
    have hc (l : List α) : (a :: l).get = Fin.cons a l.get := funext fun i => by
      induction i using Fin.cases <;> rfl
    rw [hc, hc]
    refine ih (fun n v => F (n + 1) (Fin.cons a v)) fun n σ v => ?_
    refine Eq.trans (congrArg (F (n + 1)) (funext fun i => ?_))
      (hF (n + 1) (Equiv.Perm.decomposeFin.symm (0, σ)) (Fin.cons a v))
    induction i using Fin.cases <;> simp
  | swap a b l =>
    refine Eq.trans (congrArg (F _) (funext fun i => ?_)) (hF _ (Equiv.swap 0 1) (a :: b :: l).get)
    induction i using Fin.cases with
    | zero => rfl
    | succ i =>
      induction i using Fin.cases with
      | zero => rfl
      | succ i =>
        rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
          (Fin.succ_succ_ne_one i)]
        rfl
  | trans _ _ ih ih' => exact (ih F hF).trans (ih' F hF)

theorem powerAct_prodMap (hq : q) (σ : Equiv.Perm (Fin n)) :
    (powerAct n σ).app M ≫ prodMap (letter q M) n = prodMap (letter q M) n := hom_ext' fun x => by
  rcases x with _ | v
  · rfl
  · exact (Equiv.Perm.ofFn_comp_perm σ fun i => fn (letter q M) (v i).1).prod_eq'
      (List.pairwise_of_forall (words_mul_comm hq))

/-- The words are the sum of the powers, up to order if `q` holds. -/
theorem existsUnique_wordSummand {Y : Alg} (g : ∀ n, pwObj n M ⟶ Y)
    (hg : q → ∀ n σ, (powerAct n σ).app M ≫ g n = g n) :
    ∃! φ : mkAlg (Words q M) 0 ⟶ Y, ∀ n, prodMap (letter q M) n ≫ φ = g n := by
  let F (v : List (Pt M)) : car Y := fn (g v.length) (some v.get)
  have hF (n : ℕ) (v : Fin n → Pt M) : F (List.ofFn v) = fn (g n) (some v) :=
    congrArg (fun s : Σ n, Fin n → Pt M => fn (g s.1) (some s.2))
      (List.equivSigmaTuple.apply_symm_apply ⟨n, v⟩)
  have hF' (v w : FreeMonoid (Pt M)) (h : wordCon q (Pt M) v w) : F v.toList = F w.toList := by
    rcases h.2 with hq | rfl
    · exact apply_get_eq_of_perm h.1 (fun n v => fn (g n) (some v)) fun n σ v =>
        congrArg (fun k : pwObj n M ⟶ Y => fn k (some v)) (hg hq n σ)
    · rfl
  refine ⟨ofMk Y (WithZero.recZeroCoe (pt Y) fun w => Con.liftOn w (fun v => F v.toList) hF') rfl,
    fun n => hom_ext' fun x => ?_, fun ψ hψ => hom_ext' fun x => ?_⟩
  · rcases x with _ | v
    · exact (fn_base (g n)).symm
    · exact (congrArg (fn (ofMk Y _ rfl)) (fn_prodMap_letter n v)).trans (hF n v)
  · rcases x with _ | w
    · exact fn_base ψ
    · induction w using Con.induction_on with
      | H w =>
        have h := congrArg (fun k => fn k (some w.toList.get)) (hψ w.toList.length)
        refine Eq.trans (congrArg (fn ψ) ?_) h
        refine Eq.trans ?_ (fn_prodMap_letter _ w.toList.get).symm
        exact congrArg (fun l => ((FreeMonoid.ofList l : (wordCon q (Pt M)).Quotient) : Words q M))
          (List.ofFn_get w.toList).symm

variable {X : Alg} {k b : ℕ}

theorem prodMap_join : prodMap (letter q (mkAlg (Words q M) 0)) k ≫ join q M =
    prodMap (𝟙 (mkAlg (Words q M) 0)) k :=
  (prodMap_ofHom _ _ k).trans (congrArg (prodMap · k) letter_join)

theorem powerZero_inv_join : powerZero.inv.app _ ≫ prodMap (letter q _) 0 ≫ join q M =
    powerZero.inv.app M ≫ prodMap (letter q M) 0 := by
  rw [prodMap_join, powerZero_inv_prodMap, powerZero_inv_prodMap]

theorem comp_powerOneInv_join (f : X ⟶ mkAlg (Words q M) 0) :
    (f ≫ powerOneInv _) ≫ prodMap (letter q _) 1 ≫ join q M = 𝟙 X ≫ f := by
  rw [prodMap_join, Category.assoc, powerOneInv_prodMap, Category.comp_id, Category.id_comp]

theorem powerSucc_join {A : X ⟶ pwObj (k + 1) (mkAlg (Words q M) 0)} {B : X ⟶ pwObj n M}
    (h : A ≫ prodMap (letter q _) (k + 1) ≫ join q M = B ≫ prodMap (letter q M) n)
    {c : smObj (pwObj n M) (pwObj b M) ⟶ pwObj (n + b) M}
    (hc : c ≫ prodMap (letter q M) (n + b) =
      smMap (prodMap (letter q M) n) (prodMap (letter q M) b) ≫ mul (Words q M)) :
    (smMap A (𝟙 _) ≫ smMap (𝟙 _) (prodMap (letter q M) b) ≫ (powerSucc k _).inv) ≫
        prodMap (letter q _) (k + 2) ≫ join q M =
      (smMap B (𝟙 _) ≫ c) ≫ prodMap (letter q M) (n + b) := by
  rw [prodMap_join, ← powerSucc_prodMap]
  rw [prodMap_join] at h
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [hc, smMap_smMap_mul, smMap_smMap_mul, smMap_smMap_mul, Category.id_comp, Category.id_comp,
    Category.id_comp, Category.comp_id, h]

end ComplementaryLemmas.BasedSets
