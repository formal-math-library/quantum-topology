/-
Cyclic vectors of words of steps from generating maps at model objects.
-/
import Canon.Lemmas.Diagram.StepFunctors
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Cyclic vectors of words from generation at model objects

Fix a class of model objects on each row.  Suppose that the image of a model object under each
step receives a map from a model object whose image in the values of all continuations generates
under the dots of the line below the step, that the squares of the dots vanish at models and that
the values of models of the empty row are cyclic.  Then one vector generates the value of every
word at a model under its dots, and these square to zero.  Only the naturality of the dots enters:
no isomorphism of functors has to respect the shifts.

## Main results

* `Diagram.StepFunctors.exists_generator`
-/

open CategoryTheory

namespace Diagram.StepFunctors

universe w v v' u

variable {L : Type*} {K : Type w} [CommRing K] {C : ℕ → Type u} [∀ n, Category.{v} (C n)]
  {next : L → ℕ → ℕ} (F : StepFunctors.{w, v, v'} K C next)

/-- The places of the lines of a word that starts from `n`. -/
def IsPlace (next : L → ℕ → ℕ) (A : List L) (n : ℕ) (p : ℕ × ℕ) : Prop :=
  ∃ P S, A = P ++ S ∧ S.length = p.1 ∧ p.2 < lastRow next P n

theorem IsPlace.le_length {A : List L} {n : ℕ} {p : ℕ × ℕ} (h : IsPlace next A n p) :
    p.1 ≤ A.length := by
  obtain ⟨P, S, rfl, hS, -⟩ := h
  simp only [List.length_append]
  omega

theorem IsPlace.cons {A : List L} {n : ℕ} {p : ℕ × ℕ} {s : L}
    (h : IsPlace next A (next s n) p) : IsPlace next (s :: A) n p := by
  obtain ⟨P, S, rfl, hS, hp⟩ := h
  exact ⟨s :: P, S, rfl, hS, hp⟩

theorem isPlace_bottom (A : List L) {n a : ℕ} (ha : a < n) : IsPlace next A n (A.length, a) :=
  ⟨[], A, rfl, rfl, ha⟩

theorem IsPlace.cases {A : List L} {n : ℕ} {p : ℕ × ℕ} {s : L}
    (h : IsPlace next (s :: A) n p) :
    IsPlace next A (next s n) p ∨ p.1 = A.length + 1 ∧ p.2 < n := by
  obtain ⟨_ | ⟨r, P⟩, S, he, hS, hp⟩ := h
  · obtain rfl : s :: A = S := by simpa using he
    exact Or.inr ⟨by simpa using hS.symm, hp⟩
  · obtain ⟨rfl, rfl⟩ := List.cons.inj he
    exact Or.inl ⟨P, S, rfl, hS, hp⟩

/-- The operator of a dot on the value of a word at an object. -/
def dotEnd (A : List L) {n : ℕ} (X : C n) (p : ℕ × ℕ) : Module.End K ((F.along A n).obj X) :=
  ((F.dotAt A n p).app X).hom

variable {F}

/-- A map of objects commutes with the dots. -/
theorem dotEnd_map (A : List L) {n : ℕ} {X Y : C n} (f : X ⟶ Y) (p : ℕ × ℕ)
    (v : (F.along A n).obj X) :
    F.dotEnd A Y p (((F.along A n).map f).hom v) = ((F.along A n).map f).hom (F.dotEnd A X p v) :=
  congrArg (fun g : (F.along A n).obj X ⟶ (F.along A n).obj Y => g.hom v)
    ((F.dotAt A n p).naturality f)

/-- The value of a word as that of the rest at the image under its first step. -/
theorem dotEnd_cons (s : L) (A : List L) {n : ℕ} (X : C n) {t : ℕ} (ht : t ≤ A.length) (a : ℕ) :
    F.dotEnd (s :: A) X (t, a) = F.dotEnd A ((F.step s n).obj X) (t, a) :=
  congrArg ModuleCat.Hom.hom (F.dotAt_above s A n a ht X)

/-- The dots of a word at an object generate the span of a vector to everything. -/
def IsGenerator (F : StepFunctors.{w, v, v'} K C next) (A : List L) {n : ℕ} (X : C n)
    (g : (F.along A n).obj X) : Prop :=
  ∀ S : Submodule K ((F.along A n).obj X), g ∈ S →
    (∀ p, IsPlace next A n p → ∀ v ∈ S, F.dotEnd A X p v ∈ S) → S = ⊤

variable {M : ∀ n, C n → Prop}

/-- **One vector generates the value of a word at a model, and the dots square to zero**, given
generating maps of models into the images of models under steps, the squares of dots at models and
cyclic values on the empty row. -/
theorem exists_generator (hF : F.IsCompatible) (W : List L → ℕ → Prop)
    (hW₀ : ∀ n, W [] n → n = 0) (hW : ∀ s A n, W (s :: A) n → W A (next s n))
    (hbase : ∀ X, M 0 X → ∃ g : (F.value 0).obj X, Submodule.span K {g} = ⊤)
    (hstep : ∀ s n X A, M n X → W (s :: A) n →
      ∃ (X' : C (next s n)) (ι : X' ⟶ (F.step s n).obj X), M _ X' ∧
        ∀ (B : List L), W (s :: B) n → ∀ S : Submodule K ((F.along (s :: B) n).obj X),
          LinearMap.range ((F.along B _).map ι).hom ≤ S →
          (∀ a, a < n → ∀ v ∈ S, F.dotEnd (s :: B) X (B.length + 1, a) v ∈ S) → S = ⊤)
    (hsq : ∀ n X, M n X → ∀ a, a < n → ∀ (B : List L), W B n →
      F.dotEnd B X (B.length, a) * F.dotEnd B X (B.length, a) = 0) :
    ∀ (A : List L) (n : ℕ), W A n → ∀ X, M n X →
      ∃ g, IsGenerator F A X g ∧ ∀ p, IsPlace next A n p →
        F.dotEnd A X p * F.dotEnd A X p = 0
  | [], n, hA, X, hX => by
    obtain rfl : n = 0 := hW₀ n hA
    obtain ⟨g, hg⟩ := hbase X hX
    refine ⟨g, fun S hS _ => top_unique (hg ▸ (Submodule.span_le.2 (Set.singleton_subset_iff.2 hS))),
      fun p hp => ?_⟩
    obtain ⟨P, S, he, -, hp⟩ := hp
    obtain ⟨rfl, rfl⟩ := List.nil_eq_append_iff.1 he
    exact absurd hp (Nat.not_lt_zero _)
  | s :: A, n, hA, X, hX => by
    obtain ⟨X', ι, hX', hgen⟩ := hstep s n X A hX hA
    obtain ⟨g, hg, hzero⟩ := exists_generator hF W hW₀ hW hbase hstep hsq A _ (hW s A n hA) X' hX'
    let j := ((F.along A (next s n)).map ι).hom
    have habove : ∀ {p}, IsPlace next A (next s n) p → ∀ v,
        F.dotEnd (s :: A) X p (j v) = j (F.dotEnd A X' p v) := fun {p} hp v => by
      obtain ⟨t, a⟩ := p
      rw [dotEnd_cons s A X hp.le_length a]
      exact dotEnd_map A ι (t, a) v
    have hall : ∀ S : Submodule K ((F.along (s :: A) n).obj X), j g ∈ S →
        (∀ p, IsPlace next (s :: A) n p → ∀ v ∈ S, F.dotEnd (s :: A) X p v ∈ S) → S = ⊤ := by
      intro S hS hclosed
      refine hgen A hA S ?_ fun a ha v hv => hclosed _ (isPlace_bottom _ ha) v hv
      have h := hg (S.comap j) hS fun p hp v hv => by
        show j _ ∈ S
        rw [← habove hp v]
        exact hclosed p hp.cons _ hv
      rintro _ ⟨v, rfl⟩
      exact (h ▸ Submodule.mem_top : v ∈ S.comap j)
    refine ⟨j g, hall, fun p hp => ?_⟩
    rcases hp.cases with hp' | ⟨h₁, h₂⟩
    · -- the square kills the generator and commutes with every dot
      have hcomm : ∀ q, IsPlace next (s :: A) n q →
          Commute (F.dotEnd (s :: A) X p) (F.dotEnd (s :: A) X q) := fun q hq => by
        obtain ⟨t, a⟩ := p
        obtain ⟨t', a'⟩ := q
        exact congrArg ModuleCat.Hom.hom
          (hF.dotAt_comm (s :: A) n t' t a' a hq.le_length (hp'.cons).le_length X)
      have h := hall (LinearMap.ker (F.dotEnd (s :: A) X p * F.dotEnd (s :: A) X p)) ?_
        fun q hq v hv => ?_
      · exact LinearMap.ext fun v => (h ▸ Submodule.mem_top : v ∈ LinearMap.ker _)
      · show F.dotEnd (s :: A) X p (F.dotEnd (s :: A) X p (j g)) = 0
        rw [habove hp', habove hp', ← Module.End.mul_apply, hzero p hp', LinearMap.zero_apply]
        exact map_zero _
      · have hc := LinearMap.congr_fun ((hcomm q hq).mul_left (hcomm q hq)).eq v
        simp only [LinearMap.mem_ker, Module.End.mul_apply] at hv hc ⊢
        rw [hc, hv, map_zero]
    · obtain ⟨t, a⟩ := p
      obtain rfl : t = (s :: A).length := by simpa using h₁
      exact hsq n X hX a h₂ (s :: A) hA

/-- **Dots that agree at models agree.** If two places of the lines next to a step have one
operator whenever the step is applied to a model, they have one wherever the step stands in a
word at a model. -/
theorem dotEnd_eq_of_models (hF : F.IsCompatible) (W : List L → ℕ → Prop)
    (hW : ∀ s A n, W (s :: A) n → W A (next s n))
    (hstep : ∀ s n X A, M n X → W (s :: A) n →
      ∃ (X' : C (next s n)) (ι : X' ⟶ (F.step s n).obj X), M _ X' ∧
        ∀ (B : List L), W (s :: B) n → ∀ S : Submodule K ((F.along (s :: B) n).obj X),
          LinearMap.range ((F.along B _).map ι).hom ≤ S →
          (∀ a, a < n → ∀ v ∈ S, F.dotEnd (s :: B) X (B.length + 1, a) v ∈ S) → S = ⊤)
    {B : List L} {s : L} {k : ℕ} {p q : ℕ × ℕ} (hp : p.1 ≤ B.length + 1) (hq : q.1 ≤ B.length + 1)
    (hs : ∀ Y, M k Y → F.dotEnd (s :: B) Y p = F.dotEnd (s :: B) Y q) :
    ∀ (P : List L) (n : ℕ) X, M n X → W (P ++ s :: B) n → lastRow next P n = k →
      F.dotEnd (P ++ s :: B) X p = F.dotEnd (P ++ s :: B) X q
  | [], n, X, hX, _, hk => by
    obtain rfl : n = k := hk
    exact hs X hX
  | r :: P, n, X, hX, hA, hk => by
    obtain ⟨X', ι, hX', hgen⟩ := hstep r n X _ hX hA
    have ih := dotEnd_eq_of_models hF W hW hstep hp hq hs P _ X' hX' (hW r _ n hA) hk
    let j : (F.along (P ++ s :: B) _).obj X' →ₗ[K] (F.along (r :: (P ++ s :: B)) n).obj X :=
      ((F.along (P ++ s :: B) _).map ι).hom
    obtain ⟨t, a⟩ := p
    obtain ⟨t', a'⟩ := q
    have ht : t ≤ (P ++ s :: B).length := by simp at hp ⊢; omega
    have ht' : t' ≤ (P ++ s :: B).length := by simp at hq ⊢; omega
    have h := hgen (P ++ s :: B) hA (LinearMap.ker (F.dotEnd (r :: (P ++ s :: B)) X (t, a) -
      F.dotEnd (r :: (P ++ s :: B)) X (t', a'))) ?_ fun b _ v hv => ?_
    · exact sub_eq_zero.1 (LinearMap.ext fun v => (h ▸ Submodule.mem_top : v ∈ LinearMap.ker _))
    · rintro _ ⟨v, rfl⟩
      show j v ∈ _
      refine LinearMap.mem_ker.2 ((LinearMap.sub_apply _ _ _).trans (sub_eq_zero.2 ?_))
      rw [dotEnd_cons r _ X ht, dotEnd_cons r _ X ht']
      exact (dotEnd_map _ ι (t, a) v).trans (by rw [ih]; exact (dotEnd_map _ ι (t', a') v).symm)
    · have h₁ : Commute (F.dotEnd (r :: (P ++ s :: B)) X (t, a))
          (F.dotEnd (r :: (P ++ s :: B)) X ((P ++ s :: B).length + 1, b)) :=
        congrArg ModuleCat.Hom.hom (hF.dotAt_comm _ n _ t b a le_rfl (ht.trans (Nat.le_succ _)) X)
      have h₂ : Commute (F.dotEnd (r :: (P ++ s :: B)) X (t', a'))
          (F.dotEnd (r :: (P ++ s :: B)) X ((P ++ s :: B).length + 1, b)) :=
        congrArg ModuleCat.Hom.hom (hF.dotAt_comm _ n _ t' b a' le_rfl (ht'.trans (Nat.le_succ _)) X)
      have hc := LinearMap.congr_fun (h₁.sub_left h₂).eq v
      simp only [LinearMap.mem_ker, Module.End.mul_apply] at hv hc ⊢
      rw [hc, hv, map_zero]

end Diagram.StepFunctors
