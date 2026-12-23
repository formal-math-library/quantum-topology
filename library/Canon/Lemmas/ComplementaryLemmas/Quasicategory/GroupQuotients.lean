import Canon.Lemmas.ComplementaryLemmas.Spectral.UnitsFunctor.SpecialFunctor
import Mathlib.CategoryTheory.EffectiveEpi.Basic

/-!
# Commutative group objects as functors on finite based sets, and their quotients

A commutative group object of a category gives a functor on the finite based sets `⟨n⟩`, with its
powers as values. Let `p` be a map of such functors that is an effective epimorphism at `⟨1⟩` and an
epimorphism at every `⟨n⟩`. A map that is trivial on the kernel of `p` factors through `p` in
exactly one way.

## Main definitions and results

* `ComplementaryLemmas.GroupQuotients.IsGroup`: functors of commutative group objects.
* `ComplementaryLemmas.GroupQuotients.existsUnique_comp_eq`: the factorization.
* `ComplementaryLemmas.GroupQuotients.epi_app`: epimorphisms on powers.
* `ComplementaryLemmas.GroupQuotients.nonempty_unique_hom_to`,
  `ComplementaryLemmas.GroupQuotients.nonempty_unique_hom_from`: the trivial group is a zero object.
-/

universe v u

open CategoryTheory Limits Opposite ComplementaryLemmas.SpecialFunctor

noncomputable section

namespace ComplementaryLemmas.GroupQuotients

variable {C : Type u} [Category.{v} C]

/-- The points of a functor on the finite based sets `⟨n⟩` over an object `T`. -/
abbrev pointsOver (F : FinBasedSet.Skel ⥤ C) (T : C) : FinBasedSet.Skel ⥤ Type v :=
  F ⋙ coyoneda.obj (op T)

/-- A map on points. -/
abbrev pointsOverMap {F G : FinBasedSet.Skel ⥤ C} (α : F ⟶ G) (T : C) :
    pointsOver F T ⟶ pointsOver G T :=
  Functor.whiskerRight α _

/-- A functor on the finite based sets `⟨n⟩` is a commutative group object if its points over every
object form a commutative group. -/
structure IsGroup (F : FinBasedSet.Skel ⥤ C) : Prop where
  /-- the value at `⟨n⟩` is the `n`-th power of the value at `⟨1⟩` -/
  isSpecial (T : C) : IsSpecial (pointsOver F T)
  /-- points are invertible -/
  isInvertible (T : C) (a : T ⟶ F.obj (fin 1)) : IsInvertible (pointsOver F T) a

variable {F F₂ H : FinBasedSet.Skel ⥤ C} (hF : IsGroup F) (hF₂ : IsGroup F₂) (hH : IsGroup H)
  (p : F ⟶ F₂) (t : F ⟶ H)

include hF in
/-- A map that is trivial on the kernel of `p` takes points with the same image under `p` to the
same point. -/
theorem comp_eq_of_kernel {T : C} (ht : ∀ a : T ⟶ F.obj (fin 1), a ≫ p.app (fin 1) =
    (hF₂.isSpecial T).one → a ≫ t.app (fin 1) = (hH.isSpecial T).one) {a b : T ⟶ F.obj (fin 1)}
    (hab : a ≫ p.app (fin 1) = b ≫ p.app (fin 1)) : a ≫ t.app (fin 1) = b ≫ t.app (fin 1) := by
  let := (hF.isSpecial T).commMonoid
  let S := hF.isSpecial T
  have hp (x y : T ⟶ F.obj (fin 1)) := S.app_mul (hF₂.isSpecial T) (pointsOverMap p T) x y
  have ht' (x y : T ⟶ F.obj (fin 1)) := S.app_mul (hH.isSpecial T) (pointsOverMap t T) x y
  obtain ⟨c, hc⟩ := (S.isInvertible_iff_exists a).1 (hF.isInvertible T a)
  have hb : S.mul a (S.mul c b) = b :=
    (mul_assoc (G := (pointsOver F T).obj (fin 1)) a c b).symm.trans
      ((congrArg (S.mul · b) hc).trans (one_mul (M := (pointsOver F T).obj (fin 1)) b))
  have hd : S.mul c b ≫ p.app (fin 1) = (hF₂.isSpecial T).one :=
    (hp c b).trans ((congrArg _ hab.symm).trans ((hp c a).symm.trans ((congrArg
      (fun x : T ⟶ F.obj (fin 1) ↦ x ≫ p.app (fin 1)) ((mul_comm
        (G := (pointsOver F T).obj (fin 1)) c a).trans hc)).trans
          (S.app_one (hF₂.isSpecial T) (pointsOverMap p T)))))
  let := (hH.isSpecial T).commMonoid
  have h := (congrArg (fun x : T ⟶ F.obj (fin 1) ↦ x ≫ t.app (fin 1)) hb).symm.trans
    ((ht' a (S.mul c b)).trans (congrArg _ (ht _ hd)))
  exact (h.trans (mul_one (M := (pointsOver H T).obj (fin 1)) _)).symm

include hF in
/-- **Quotients.** Let `p` be a map of commutative group objects that is an effective epimorphism on
underlying objects and an epimorphism on powers. Every map that is trivial on the kernel of `p`
factors through `p` in exactly one way. -/
theorem existsUnique_comp_eq [EffectiveEpi (p.app (fin 1))] [∀ n, Epi (p.app n)]
    (ht : ∀ (T : C) (a : T ⟶ F.obj (fin 1)), a ≫ p.app (fin 1) = (hF₂.isSpecial T).one →
      a ≫ t.app (fin 1) = (hH.isSpecial T).one) : ∃! s : F₂ ⟶ H, p ≫ s = t := by
  let s₁ : F₂.obj (fin 1) ⟶ H.obj (fin 1) := EffectiveEpi.desc (p.app (fin 1)) (t.app (fin 1))
    fun a b ↦ comp_eq_of_kernel hF hF₂ hH p t (ht _)
  have hs₁ : p.app (fin 1) ≫ s₁ = t.app (fin 1) := EffectiveEpi.fac _ _ _
  let s (n : ℕ) : F₂.obj (fin n) ⟶ H.obj (fin n) :=
    (hH.isSpecial (F₂.obj (fin n))).tuple fun i ↦ F₂.map (char {i}) ≫ s₁
  have hs (n : ℕ) : p.app (fin n) ≫ s n = t.app (fin n) := by
    refine (hH.isSpecial (F.obj (fin n))).ext fun i ↦ ?_
    have h : s n ≫ H.map (char {i}) = F₂.map (char {i}) ≫ s₁ :=
      (hH.isSpecial (F₂.obj (fin n))).map_char_tuple _ i
    change (p.app (fin n) ≫ s n) ≫ H.map (char {i}) = t.app (fin n) ≫ H.map (char {i})
    rw [Category.assoc, h, ← p.naturality_assoc, hs₁, t.naturality]
  refine ⟨{ app := s, naturality := fun m n f ↦ ?_ }, NatTrans.ext (funext hs), fun r hr ↦ ?_⟩
  · rw [← cancel_epi (p.app m), ← p.naturality_assoc]
    exact (congrArg _ (hs n)).trans ((t.naturality f).trans
      ((congrArg (· ≫ H.map f) (hs m).symm).trans (Category.assoc _ _ _)))
  · refine NatTrans.ext (funext fun n ↦ (cancel_epi (p.app n)).1 ?_)
    exact (congrArg (fun φ ↦ φ.app n) hr).trans (hs n).symm

/-- Finitely many points of `F₂⟨1⟩` come from points of `F⟨1⟩` after an epimorphism, if every point
does. -/
theorem exists_epi_lift {p₁ : F.obj (fin 1) ⟶ F₂.obj (fin 1)}
    (h : ∀ (T : C) (y : T ⟶ F₂.obj (fin 1)), ∃ (T' : C) (c : T' ⟶ T) (x : T' ⟶ F.obj (fin 1)),
      Epi c ∧ x ≫ p₁ = c ≫ y) {n : ℕ} {T : C} (y : Fin n → (T ⟶ F₂.obj (fin 1))) :
    ∃ (T' : C) (c : T' ⟶ T) (x : Fin n → (T' ⟶ F.obj (fin 1))),
      Epi c ∧ ∀ i, x i ≫ p₁ = c ≫ y i := by
  induction n with
  | zero => exact ⟨T, 𝟙 T, fun i ↦ i.elim0, inferInstance, fun i ↦ i.elim0⟩
  | succ n ih =>
    obtain ⟨T₁, c₁, x₁, _, h₁⟩ := ih (Fin.tail y)
    obtain ⟨T₂, c₂, x₂, _, h₂⟩ := h T₁ (c₁ ≫ y 0)
    refine ⟨T₂, c₂ ≫ c₁, Fin.cons x₂ fun i ↦ c₂ ≫ x₁ i, inferInstance, fun i ↦ ?_⟩
    cases i using Fin.cases with
    | zero => exact h₂.trans (Category.assoc _ _ _).symm
    | succ i =>
      exact (Category.assoc _ _ _).trans ((congrArg (c₂ ≫ ·) (h₁ i)).trans
        (Category.assoc _ _ _).symm)

include hF hF₂ in
/-- A map of commutative group objects is an epimorphism on powers if every point of `F₂⟨1⟩` comes
from a point of `F⟨1⟩` after an epimorphism. -/
theorem epi_app (h : ∀ (T : C) (y : T ⟶ F₂.obj (fin 1)), ∃ (T' : C) (c : T' ⟶ T)
    (x : T' ⟶ F.obj (fin 1)), Epi c ∧ x ≫ p.app (fin 1) = c ≫ y) (n : ℕ) : Epi (p.app (fin n)) := by
  obtain ⟨T, c, x, _, hx⟩ := exists_epi_lift h fun i : Fin n ↦ F₂.map (char {i})
  let z : T ⟶ F.obj (fin n) := (hF.isSpecial T).tuple x
  have hz : z ≫ p.app (fin n) = c := (hF₂.isSpecial T).ext fun i ↦ by
    change (z ≫ p.app (fin n)) ≫ F₂.map (char {i}) = c ≫ F₂.map (char {i})
    have h : z ≫ F.map (char {i}) = x i := (hF.isSpecial T).map_char_tuple x i
    rw [Category.assoc, ← p.naturality, ← Category.assoc, h, hx]
  exact ⟨fun u v huv ↦ (cancel_epi c).1 (by rw [← hz, Category.assoc, huv, Category.assoc])⟩

include hH in
/-- Maps of commutative group objects with the same component at `⟨1⟩` are equal. -/
theorem natTrans_ext {s s' : F ⟶ H} (h : s.app (fin 1) = s'.app (fin 1)) : s = s' :=
  NatTrans.ext (funext fun n ↦ (hH.isSpecial (F.obj n)).ext fun i ↦ by
    change s.app n ≫ H.map (char {i}) = s'.app n ≫ H.map (char {i})
    exact (s.naturality _).symm.trans ((congrArg (F.map (char {i}) ≫ ·) h).trans (s'.naturality _)))

section Zero

variable {Z : FinBasedSet.Skel ⥤ C} (hZ : IsGroup Z) (h : IsTerminal (Z.obj (fin 1)))

include hZ h

/-- The values of a group object with terminal underlying object are terminal. -/
theorem hom_ext_of_isTerminal {T : C} {n : ℕ} (a b : T ⟶ Z.obj (fin n)) : a = b :=
  (hZ.isSpecial T).ext fun _ ↦ h.hom_ext _ _

/-- There is exactly one map to a group object with terminal underlying object. -/
theorem nonempty_unique_hom_to : Nonempty (Unique (F ⟶ Z)) :=
  ⟨⟨{ app := fun n ↦ (hZ.isSpecial (F.obj n)).tuple fun _ : Fin n ↦ h.from _
      naturality := fun _ _ _ ↦ hom_ext_of_isTerminal hZ h _ _ }⟩,
    fun _ ↦ NatTrans.ext (funext fun _ ↦ hom_ext_of_isTerminal hZ h _ _)⟩

include hF

/-- There is exactly one map from a group object with terminal underlying object. -/
theorem nonempty_unique_hom_from : Nonempty (Unique (Z ⟶ F)) := by
  have h₀ {T : C} (a b : T ⟶ F.obj (fin 0)) : a = b := (hF.isSpecial T).ext fun i ↦ i.elim0
  let t (T : C) : T ⟶ F.obj (fin 0) := (hF.isSpecial T).tuple fun i ↦ i.elim0
  let z (n : ℕ) : fin 0 ⟶ fin n := ofPartial fun i ↦ i.elim0
  refine ⟨⟨{ app := fun n ↦ t (Z.obj n) ≫ F.map (z n), naturality := fun m n f ↦ ?_ }⟩,
    fun s ↦ NatTrans.ext (funext fun n ↦ ?_)⟩
  · have hz : z m ≫ f = z n := hom_ext fun i ↦ i.elim0
    rw [← Category.assoc, h₀ (Z.map f ≫ t _) (t _), Category.assoc, ← F.map_comp, hz]
  · let w : Z.obj n ⟶ Z.obj (fin 0) := (hZ.isSpecial (Z.obj n)).tuple fun i ↦ i.elim0
    have hw : w ≫ Z.map (z n) = 𝟙 _ := hom_ext_of_isTerminal hZ h _ _
    exact (Category.id_comp _).symm.trans ((congrArg (· ≫ s.app n) hw.symm).trans
      ((Category.assoc _ _ _).trans ((congrArg (w ≫ ·) (s.naturality (z n))).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ F.map (z n)) (h₀ _ _))))))

end Zero

end ComplementaryLemmas.GroupQuotients
