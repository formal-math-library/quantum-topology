/-
Coherent families of collections of little boxes on the chains of a category.
-/
import Canon.HomotopyCoherent.Diagram
import Canon.Lemmas.Burnside.ChainLength
import Canon.Lemmas.Burnside.LaxComp
import Canon.Lemmas.Quiver.PathSplit

/-!
# Coherent families of little boxes

Let `F` be a strictly unitary lax 2-functor from a category `C` to the Burnside category. A
family of collections of little boxes assigns to every sequence `P` of composable non-identity
morphisms of `C` and every sequence of parameters a collection of little boxes labelled by the
correspondence `F` of the composite of `P`. The family is coherent when, where the parameter
between two parts of `P` is `0`, the collection is the composite of the collections of the two
parts, and, where the parameter between two morphisms of `P` is `1`, it is the collection of
the sequence in which these two morphisms are composed.

The values prescribed by these two rules on the faces of the cube of parameters of `P` agree
where the faces meet: this is `Burnside.face_unique`, the reason why a coherent family can be
built by induction on the length of `P`.

## Main definitions

* `Burnside.IsChain n p`: the sequence `p` has between `1` and `n` morphisms, none of them an
  identity.
* `Burnside.BoxFamily F k n`: the families of collections of little boxes on the chains of
  length at most `n`.
* `Burnside.Face0 E P t e`, `Burnside.Face1 E P t e`: the collection `e` is prescribed for
  `P` at the parameters `t` by the rule for a parameter `0`, respectively `1`.
* `Burnside.Coherent F k E`: the family `E` is coherent.

## Main results

* `Burnside.face_unique`: for a coherent family on the chains of length at most `n`, the
  rules prescribe at most one collection for a sequence of `n + 1` morphisms and a sequence of
  parameters.
-/

universe v₁ u₁ u

open CategoryTheory Bicategory BoxMap

namespace Burnside

variable {C : Type u₁} [Category.{v₁} C]

/-- The sequence `p` has between `1` and `n` morphisms, none of them an identity. -/
def IsChain (n : ℕ) {x y : C} (p : Quiver.Path x y) : Prop :=
  NoIdentity p ∧ 0 < p.length ∧ p.length ≤ n

/-- The sequence `t` without its first `a` terms. -/
def shift (a : ℕ) (t : ℕ → unitInterval) (j : ℕ) : unitInterval :=
  t (a + j)

theorem shift_shift (a b : ℕ) (t : ℕ → unitInterval) :
    shift b (shift a t) = shift (a + b) t := by
  funext j
  simp only [shift, Nat.add_assoc]

theorem skip_of_lt (t : ℕ → unitInterval) {i j : ℕ} (h : j < i) :
    HomotopyCoherentDiagram.skip i t j = t j :=
  if_pos h

theorem skip_of_le (t : ℕ → unitInterval) {i j : ℕ} (h : i ≤ j) :
    HomotopyCoherentDiagram.skip i t j = t (j + 1) :=
  if_neg (not_lt.2 h)

theorem shift_skip (a b : ℕ) (t : ℕ → unitInterval) :
    shift a (HomotopyCoherentDiagram.skip (a + b) t) =
      HomotopyCoherentDiagram.skip b (shift a t) := by
  funext j
  simp only [HomotopyCoherentDiagram.skip, shift]
  split_ifs <;> first | rfl | (exfalso; omega)

theorem shift_skip_of_le {a b : ℕ} (h : a ≤ b) (t : ℕ → unitInterval) :
    shift b (HomotopyCoherentDiagram.skip a t) = shift (b + 1) t := by
  funext j
  simp only [HomotopyCoherentDiagram.skip, shift]
  split_ifs <;> first | rfl | (exfalso; omega) | exact congrArg t (by omega)

theorem skip_skip (a : ℕ) (t : ℕ → unitInterval) :
    HomotopyCoherentDiagram.skip a (HomotopyCoherentDiagram.skip a t) =
      HomotopyCoherentDiagram.skip a (HomotopyCoherentDiagram.skip (a + 1) t) := by
  funext j
  simp only [HomotopyCoherentDiagram.skip]
  split_ifs <;> first | rfl | (exfalso; omega)

theorem skip_skip_of_lt (a c : ℕ) (t : ℕ → unitInterval) :
    HomotopyCoherentDiagram.skip (a + 1 + c) (HomotopyCoherentDiagram.skip a t) =
      HomotopyCoherentDiagram.skip a (HomotopyCoherentDiagram.skip (a + 2 + c) t) := by
  funext j
  simp only [HomotopyCoherentDiagram.skip]
  split_ifs <;> first | rfl | (exfalso; omega)

theorem composePath_eq_of_eq_comp {x y z : C} {P : Quiver.Path x z} {p : Quiver.Path x y}
    {q : Quiver.Path y z} (h : P = p.comp q) : composePath p ≫ composePath q = composePath P := by
  rw [h, composePath_comp]

theorem composePath_eq_of_eq_contract {w x y z z' : C} {P : Quiver.Path w z'}
    {p : Quiver.Path w x} {f : x ⟶ y} {g : y ⟶ z} {q : Quiver.Path z z'}
    (h : P = (p.cons f).comp (g.toPath.comp q)) :
    composePath ((p.cons (f ≫ g)).comp q) = composePath P := by
  rw [h]
  simp [composePath_comp]

variable (F : StrictlyUnitaryLaxFunctor (LocallyDiscrete C) FiniteSet.{u}) (k : ℕ)

/-- The families of collections of little boxes on the chains of length at most `n`: to a
chain `p` and a sequence of parameters, such a family gives a collection of little boxes
labelled by the correspondence `F` of the composite of `p`. -/
abbrev BoxFamily (n : ℕ) : Type _ :=
  ∀ ⦃x y : C⦄ (p : Quiver.Path x y), IsChain n p → (ℕ → unitInterval) →
    Config k (F.map (composePath p).toLoc).source

variable {F k} {n : ℕ}

/-- The collection `e` is prescribed for the sequence `P` at the parameters `t` by the rule
for a parameter `0`: `P` is a sequence `p` followed by a sequence `q`, the parameter between
them is `0`, and `e` is the composite of the collections of `p` and of `q`, relabelled along
the structure 2-morphism of `F`. -/
def Face0 (E : BoxFamily F k n) ⦃x z : C⦄ (P : Quiver.Path x z) (t : ℕ → unitInterval)
    (e : Config k (F.map (composePath P).toLoc).source) : Prop :=
  ∃ (y : C) (p : Quiver.Path x y) (q : Quiver.Path y z) (hp : IsChain n p) (hq : IsChain n q)
    (h : P = p.comp q), t (p.length - 1) = 0 ∧
      e = relabel (compHom F (composePath p) (composePath q) (composePath P)
        (composePath_eq_of_eq_comp h)) (boxComp (E q hq (shift p.length t)) (E p hp t))

/-- The collection `e` is prescribed for the sequence `P` at the parameters `t` by the rule
for a parameter `1`: the parameter between two consecutive morphisms `f` and `g` of `P` is
`1`, and `e` is the collection of the sequence in which `f` and `g` are replaced by `f ≫ g`,
at the parameters `t` without that parameter. -/
def Face1 (E : BoxFamily F k n) ⦃w z' : C⦄ (P : Quiver.Path w z') (t : ℕ → unitInterval)
    (e : Config k (F.map (composePath P).toLoc).source) : Prop :=
  ∃ (x y z : C) (p : Quiver.Path w x) (f : x ⟶ y) (g : y ⟶ z) (q : Quiver.Path z z')
    (hP' : IsChain n ((p.cons (f ≫ g)).comp q)) (h : P = (p.cons f).comp (g.toPath.comp q)),
    t p.length = 1 ∧
      e = relabel (castHom F (composePath_eq_of_eq_contract h))
        (E _ hP' (HomotopyCoherentDiagram.skip p.length t))

variable (F k) in
/-- A family of collections of little boxes on the chains of length at most `n` is coherent
when it is continuous in the parameters, the collection of a chain of `j` morphisms depends
only on the first `j - 1` parameters, and it takes the values prescribed by the rules for a
parameter `0` and for a parameter `1`. -/
structure Coherent (E : BoxFamily F k n) : Prop where
  /-- The collections depend continuously on the parameters. -/
  continuous : ∀ ⦃x y : C⦄ (p : Quiver.Path x y) (hp : IsChain n p), Continuous (E p hp)
  /-- The collection of a chain of `j` morphisms depends only on the first `j - 1`
  parameters. -/
  dep : ∀ ⦃x y : C⦄ (p : Quiver.Path x y) (hp : IsChain n p) (t t' : ℕ → unitInterval),
    (∀ j, j + 1 < p.length → t j = t' j) → E p hp t = E p hp t'
  /-- The rule for a parameter `0`. -/
  zero : ∀ ⦃x z : C⦄ (P : Quiver.Path x z) (hP : IsChain n P) (t : ℕ → unitInterval)
    (e : Config k (F.map (composePath P).toLoc).source), Face0 E P t e → E P hP t = e
  /-- The rule for a parameter `1`. -/
  one : ∀ ⦃x z : C⦄ (P : Quiver.Path x z) (hP : IsChain n P) (t : ℕ → unitInterval)
    (e : Config k (F.map (composePath P).toLoc).source), Face1 E P t e → E P hP t = e

namespace Coherent

variable {E : BoxFamily F k n} (hE : Coherent F k E)

include hE

theorem zero' {x y z : C} (P : Quiver.Path x z) (p : Quiver.Path x y) (q : Quiver.Path y z)
    (hP : IsChain n P) (hp : IsChain n p) (hq : IsChain n q) (h : P = p.comp q)
    (t : ℕ → unitInterval) (ht : t (p.length - 1) = 0) :
    E P hP t = relabel (compHom F (composePath p) (composePath q) (composePath P)
      (composePath_eq_of_eq_comp h)) (boxComp (E q hq (shift p.length t)) (E p hp t)) :=
  hE.zero P hP t _ ⟨y, p, q, hp, hq, h, ht, rfl⟩

theorem one' {w x y z z' : C} (P : Quiver.Path w z') (p : Quiver.Path w x) (f : x ⟶ y)
    (g : y ⟶ z) (q : Quiver.Path z z') (hP : IsChain n P)
    (hP' : IsChain n ((p.cons (f ≫ g)).comp q)) (h : P = (p.cons f).comp (g.toPath.comp q))
    (t : ℕ → unitInterval) (ht : t p.length = 1) :
    E P hP t = relabel (castHom F (composePath_eq_of_eq_contract h))
      (E _ hP' (HomotopyCoherentDiagram.skip p.length t)) :=
  hE.one P hP t _ ⟨x, y, z, p, f, g, q, hP', h, ht, rfl⟩

end Coherent

/-- The collections of a family at two equal chains agree, up to the relabelling along the
equality of the composites. -/
theorem BoxFamily.congr (E : BoxFamily F k n) {x y : C} {P P' : Quiver.Path x y} (h : P = P')
    (hP : IsChain n P) (hP' : IsChain n P') (t : ℕ → unitInterval) :
    E P hP t = relabel (castHom F (congrArg composePath h.symm)) (E P' hP' t) := by
  subst h
  rfl

/-- Two values prescribed by the rule for a parameter `0` agree, when the first one splits
the sequence at an earlier place. -/
theorem face00_of_le {E : BoxFamily F k n} (hE : Coherent F k E) {x z : C}
    (P : Quiver.Path x z) (t : ℕ → unitInterval)
    {y y' : C} (p₁ : Quiver.Path x y) (p₂ : Quiver.Path y z) (q₁ : Quiver.Path x y')
    (q₂ : Quiver.Path y' z) (hp₁ : IsChain n p₁) (hp₂ : IsChain n p₂) (hq₁ : IsChain n q₁)
    (hq₂ : IsChain n q₂) (h : P = p₁.comp p₂) (h' : P = q₁.comp q₂)
    (ht : t (p₁.length - 1) = 0) (ht' : t (q₁.length - 1) = 0) (hl : p₁.length ≤ q₁.length) :
    relabel (compHom F (composePath p₁) (composePath p₂) (composePath P)
        (composePath_eq_of_eq_comp h)) (boxComp (E p₂ hp₂ (shift p₁.length t)) (E p₁ hp₁ t)) =
      relabel (compHom F (composePath q₁) (composePath q₂) (composePath P)
        (composePath_eq_of_eq_comp h')) (boxComp (E q₂ hq₂ (shift q₁.length t)) (E q₁ hq₁ t)) := by
  subst h
  by_cases hl' : p₁.length = q₁.length
  · obtain ⟨rfl, h₁, h₂⟩ := Quiver.Path.eq_of_comp_eq_comp_of_length_eq p₁ p₂ q₁ q₂ h' hl'
    obtain rfl := eq_of_heq h₁
    obtain rfl := eq_of_heq h₂
    rfl
  · obtain ⟨r, rfl, rfl⟩ := Quiver.Path.exists_eq_comp_of_comp_eq_comp p₁ p₂ q₁ q₂ h' hl
    have hrlen : 0 < r.length := by
      rw [Quiver.Path.length_comp] at hl'
      omega
    have hr : IsChain n r := by
      refine ⟨((noIdentity_comp p₁ r).1 hq₁.1).2, hrlen, ?_⟩
      have := hq₁.2.2
      rw [Quiver.Path.length_comp] at this
      omega
    have ht₂ : shift p₁.length t (r.length - 1) = 0 := by
      rw [Quiver.Path.length_comp] at ht'
      rw [shift, ← ht']
      congr 1
      omega
    rw [hE.zero' (r.comp q₂) r q₂ hp₂ hr hq₂ rfl (shift p₁.length t) ht₂,
      hE.zero' (p₁.comp r) p₁ r hq₁ hp₁ hr rfl t ht, shift_shift, Quiver.Path.length_comp]
    exact (relabel_compHom_assoc F (composePath p₁) (composePath r) (composePath q₂) _ _ _ _
      _ _ _).symm

/-- A value prescribed by the rule for a parameter `0` and a value prescribed by the rule for
a parameter `1` agree. -/
theorem face01 {m : ℕ} (hC : ChainLengthLE C m) {E : BoxFamily F k n} (hE : Coherent F k E)
    {x₀ z₀ : C} (P : Quiver.Path x₀ z₀) (t : ℕ → unitInterval)
    {y₀ : C} (p₁ : Quiver.Path x₀ y₀) (p₂ : Quiver.Path y₀ z₀) (hp₁ : IsChain n p₁)
    (hp₂ : IsChain n p₂) (h : P = p₁.comp p₂) (ht : t (p₁.length - 1) = 0)
    {x y z : C} (p : Quiver.Path x₀ x) (f : x ⟶ y) (g : y ⟶ z) (q : Quiver.Path z z₀)
    (hP' : IsChain n ((p.cons (f ≫ g)).comp q)) (h' : P = (p.cons f).comp (g.toPath.comp q))
    (ht' : t p.length = 1) :
    relabel (compHom F (composePath p₁) (composePath p₂) (composePath P)
        (composePath_eq_of_eq_comp h)) (boxComp (E p₂ hp₂ (shift p₁.length t)) (E p₁ hp₁ t)) =
      relabel (castHom F (composePath_eq_of_eq_contract h'))
        (E _ hP' (HomotopyCoherentDiagram.skip p.length t)) := by
  subst h
  rcases Nat.lt_trichotomy p₁.length (p.length + 1) with hlt | heq | hgt
  · have h'' : p₁.comp p₂ = p.comp (f.toPath.comp (g.toPath.comp q)) := by
      rw [h']
      simp only [Quiver.Hom.toPath, ← Quiver.Path.comp_assoc, Quiver.Path.comp_cons,
        Quiver.Path.comp_nil]
    obtain ⟨r, rfl, rfl⟩ :=
      Quiver.Path.exists_eq_comp_of_comp_eq_comp p₁ p₂ p _ h'' (by omega)
    have e₂ : r.comp (f.toPath.comp (g.toPath.comp q)) = (r.cons f).comp (g.toPath.comp q) := by
      simp only [Quiver.Hom.toPath, ← Quiver.Path.comp_assoc, Quiver.Path.comp_cons,
        Quiver.Path.comp_nil]
    have hP₂' : IsChain n ((r.cons (f ≫ g)).comp q) := by
      refine ⟨hC.noIdentity_contract r f g q (e₂ ▸ hp₂.1), ?_, ?_⟩
      · simp only [Quiver.Path.length_comp, Quiver.Path.length_cons]
        omega
      · have := hp₂.2.2
        simp only [Quiver.Path.length_comp, Quiver.Path.length_cons, Quiver.Path.length_toPath]
          at this ⊢
        omega
    have ht₂ : shift p₁.length t r.length = 1 := by
      rw [shift, ← Quiver.Path.length_comp]
      exact ht'
    have e₃ : ((p₁.comp r).cons (f ≫ g)).comp q = p₁.comp ((r.cons (f ≫ g)).comp q) := by
      simp only [← Quiver.Path.comp_assoc, Quiver.Path.comp_cons]
    have hp₁pos := hp₁.2.1
    have ht₃ : HomotopyCoherentDiagram.skip (p₁.comp r).length t (p₁.length - 1) = 0 := by
      rw [skip_of_lt t (by rw [Quiver.Path.length_comp]; omega)]
      exact ht
    have hdep : E p₁ hp₁ (HomotopyCoherentDiagram.skip (p₁.comp r).length t) = E p₁ hp₁ t :=
      hE.dep p₁ hp₁ _ _ fun j hj => skip_of_lt t (by rw [Quiver.Path.length_comp]; omega)
    rw [hE.one' _ r f g q hp₂ hP₂' e₂ (shift p₁.length t) ht₂,
      hE.zero' _ p₁ ((r.cons (f ≫ g)).comp q) hP' hp₁ hP₂' e₃ _ ht₃, hdep,
      Quiver.Path.length_comp, shift_skip, relabel_compHom_castHom_right,
      relabel_castHom_compHom]
  · exfalso
    rw [heq, Nat.add_sub_cancel, ht'] at ht
    exact one_ne_zero ht
  · have h'' : ((p.cons f).cons g).comp q = p₁.comp p₂ := by
      rw [h']
      simp only [Quiver.Hom.toPath, ← Quiver.Path.comp_assoc, Quiver.Path.comp_cons,
        Quiver.Path.comp_nil]
    obtain ⟨r, rfl, rfl⟩ :=
      Quiver.Path.exists_eq_comp_of_comp_eq_comp _ q p₁ p₂ h''
        (by simp only [Quiver.Path.length_cons]; omega)
    have e₁ : ((p.cons f).cons g).comp r = (p.cons f).comp (g.toPath.comp r) := by
      simp only [Quiver.Hom.toPath, ← Quiver.Path.comp_assoc, Quiver.Path.comp_cons,
        Quiver.Path.comp_nil]
    have hp₁' : IsChain n ((p.cons (f ≫ g)).comp r) := by
      refine ⟨hC.noIdentity_contract p f g r (e₁ ▸ hp₁.1), ?_, ?_⟩
      · simp only [Quiver.Path.length_comp, Quiver.Path.length_cons]
        omega
      · have := hp₁.2.2
        simp only [Quiver.Path.length_comp, Quiver.Path.length_cons] at this ⊢
        omega
    have e₃ : (p.cons (f ≫ g)).comp (r.comp p₂) = ((p.cons (f ≫ g)).comp r).comp p₂ := by
      simp only [← Quiver.Path.comp_assoc]
    have ht₃ : HomotopyCoherentDiagram.skip p.length t
        (((p.cons (f ≫ g)).comp r).length - 1) = 0 := by
      rw [skip_of_le t (by simp only [Quiver.Path.length_comp, Quiver.Path.length_cons]; omega),
        ← ht]
      congr 1
      simp only [Quiver.Path.length_comp, Quiver.Path.length_cons]
      omega
    have hsh : shift ((p.cons (f ≫ g)).comp r).length (HomotopyCoherentDiagram.skip p.length t) =
        shift (((p.cons f).cons g).comp r).length t := by
      rw [shift_skip_of_le (by simp only [Quiver.Path.length_comp, Quiver.Path.length_cons]; omega)]
      congr 1
      simp only [Quiver.Path.length_comp, Quiver.Path.length_cons]
      omega
    rw [hE.one' _ p f g r hp₁ hp₁' e₁ t ht',
      hE.zero' _ ((p.cons (f ≫ g)).comp r) p₂ hP' hp₁' hp₂ e₃ _ ht₃, hsh,
      relabel_compHom_castHom_left, relabel_castHom_compHom]

/-- Two values prescribed by the rule for a parameter `1` agree, when the first one composes
two morphisms at an earlier place. -/
theorem face11_of_le {m : ℕ} (hC : ChainLengthLE C m) {E : BoxFamily F k n}
    (hE : Coherent F k E) {x₀ z₀ : C} (P : Quiver.Path x₀ z₀) (t : ℕ → unitInterval)
    {x y z : C} (p : Quiver.Path x₀ x) (f : x ⟶ y) (g : y ⟶ z) (q : Quiver.Path z z₀)
    (hP' : IsChain n ((p.cons (f ≫ g)).comp q)) (h : P = (p.cons f).comp (g.toPath.comp q))
    (ht : t p.length = 1)
    {x' y' z' : C} (p' : Quiver.Path x₀ x') (f' : x' ⟶ y') (g' : y' ⟶ z')
    (q' : Quiver.Path z' z₀) (hP'' : IsChain n ((p'.cons (f' ≫ g')).comp q'))
    (h' : P = (p'.cons f').comp (g'.toPath.comp q')) (ht' : t p'.length = 1)
    (hl : p.length ≤ p'.length) :
    relabel (castHom F (composePath_eq_of_eq_contract h))
        (E _ hP' (HomotopyCoherentDiagram.skip p.length t)) =
      relabel (castHom F (composePath_eq_of_eq_contract h'))
        (E _ hP'' (HomotopyCoherentDiagram.skip p'.length t)) := by
  subst h
  rcases Nat.lt_trichotomy p'.length (p.length + 1) with hlt | heq | hgt
  · have hl' : (p.cons f).length = (p'.cons f').length := by
      simp only [Quiver.Path.length_cons]
      omega
    obtain ⟨rfl, h₁, h₂⟩ := Quiver.Path.eq_of_comp_eq_comp_of_length_eq (p.cons f)
      (g.toPath.comp q) (p'.cons f') (g'.toPath.comp q') h' hl'
    have h₁' := eq_of_heq h₁
    obtain rfl := Quiver.Path.obj_eq_of_cons_eq_cons h₁'
    obtain rfl := eq_of_heq (Quiver.Path.heq_of_cons_eq_cons h₁')
    obtain rfl := eq_of_heq (Quiver.Path.hom_heq_of_cons_eq_cons h₁')
    obtain ⟨rfl, h₃, h₄⟩ := Quiver.Path.toPath_comp_eq_toPath_comp g q g' q' (eq_of_heq h₂)
    obtain rfl := eq_of_heq h₃
    obtain rfl := eq_of_heq h₄
    rfl
  · have h'' : (p.cons f).comp (g.toPath.comp q) =
        p'.comp (f'.toPath.comp (g'.toPath.comp q')) := by
      rw [h']
      simp only [Quiver.Hom.toPath, ← Quiver.Path.comp_assoc, Quiver.Path.comp_cons,
        Quiver.Path.comp_nil]
    obtain ⟨rfl, h₁, h₂⟩ := Quiver.Path.eq_of_comp_eq_comp_of_length_eq (p.cons f)
      (g.toPath.comp q) p' _ h'' (by simp only [Quiver.Path.length_cons]; omega)
    obtain rfl := eq_of_heq h₁
    obtain ⟨rfl, h₃, h₄⟩ :=
      Quiver.Path.toPath_comp_eq_toPath_comp g q f' (g'.toPath.comp q') (eq_of_heq h₂)
    obtain rfl := eq_of_heq h₃
    obtain rfl := eq_of_heq h₄
    have hP₃ : IsChain n ((p.cons ((f ≫ g) ≫ g')).comp q') := by
      refine ⟨hC.noIdentity_contract p (f ≫ g) g' q' hP'.1, ?_, ?_⟩
      · simp only [Quiver.Path.length_comp, Quiver.Path.length_cons]
        omega
      · have := hP'.2.2
        simp only [Quiver.Path.length_comp, Quiver.Path.length_cons, Quiver.Path.length_toPath]
          at this ⊢
        omega
    have e₂ : ((p.cons f).cons (g ≫ g')).comp q' =
        (p.cons f).comp ((g ≫ g').toPath.comp q') := by
      simp only [Quiver.Hom.toPath, ← Quiver.Path.comp_assoc, Quiver.Path.comp_cons,
        Quiver.Path.comp_nil]
    have hP₄ : IsChain n ((p.cons (f ≫ g ≫ g')).comp q') := by
      refine ⟨hC.noIdentity_contract p f (g ≫ g') q' (e₂ ▸ hP''.1), ?_, ?_⟩
      · simp only [Quiver.Path.length_comp, Quiver.Path.length_cons]
        omega
      · have := hP''.2.2
        simp only [Quiver.Path.length_comp, Quiver.Path.length_cons] at this ⊢
        omega
    have e₃ : (p.cons ((f ≫ g) ≫ g')).comp q' = (p.cons (f ≫ g ≫ g')).comp q' := by
      rw [Category.assoc]
    have ht₁ : HomotopyCoherentDiagram.skip p.length t p.length = 1 := by
      rw [skip_of_le t le_rfl]
      exact ht'
    have ht₂ : HomotopyCoherentDiagram.skip (p.cons f).length t p.length = 1 := by
      rw [skip_of_lt t (by simp only [Quiver.Path.length_cons]; omega)]
      exact ht
    rw [hE.one' _ p (f ≫ g) g' q' hP' hP₃ rfl _ ht₁, hE.one' _ p f (g ≫ g') q' hP'' hP₄ e₂ _ ht₂,
      E.congr e₃ hP₃ hP₄, Quiver.Path.length_cons, skip_skip, relabel_castHom_castHom,
      relabel_castHom_castHom, relabel_castHom_castHom]
  · have h'' : ((p.cons f).cons g).comp q = p'.comp (f'.toPath.comp (g'.toPath.comp q')) := by
      have h₀ := h'
      simp only [Quiver.Hom.toPath, ← Quiver.Path.comp_assoc, Quiver.Path.comp_cons,
        Quiver.Path.comp_nil] at h₀ ⊢
      exact h₀
    obtain ⟨r, rfl, rfl⟩ := Quiver.Path.exists_eq_comp_of_comp_eq_comp ((p.cons f).cons g) q p' _
      h'' (by simp only [Quiver.Path.length_cons]; omega)
    have e₁ : (p.cons (f ≫ g)).comp (r.comp (f'.toPath.comp (g'.toPath.comp q'))) =
        (((p.cons (f ≫ g)).comp r).cons f').comp (g'.toPath.comp q') := by
      simp only [Quiver.Hom.toPath, ← Quiver.Path.comp_assoc, Quiver.Path.comp_cons,
        Quiver.Path.comp_nil]
    have hP₃ : IsChain n ((((p.cons (f ≫ g)).comp r).cons (f' ≫ g')).comp q') := by
      refine ⟨hC.noIdentity_contract _ f' g' q' (e₁ ▸ hP'.1), ?_, ?_⟩
      · simp only [Quiver.Path.length_comp, Quiver.Path.length_cons]
        omega
      · have := hP'.2.2
        simp only [Quiver.Path.length_comp, Quiver.Path.length_cons, Quiver.Path.length_toPath]
          at this ⊢
        omega
    have e₂ : ((((p.cons f).cons g).comp r).cons (f' ≫ g')).comp q' =
        (p.cons f).comp (g.toPath.comp ((r.cons (f' ≫ g')).comp q')) := by
      simp only [Quiver.Hom.toPath, ← Quiver.Path.comp_assoc, Quiver.Path.comp_cons,
        Quiver.Path.comp_nil]
    have hP₄ : IsChain n ((p.cons (f ≫ g)).comp ((r.cons (f' ≫ g')).comp q')) := by
      refine ⟨hC.noIdentity_contract p f g _ (e₂ ▸ hP''.1), ?_, ?_⟩
      · simp only [Quiver.Path.length_comp, Quiver.Path.length_cons]
        omega
      · have := hP''.2.2
        simp only [Quiver.Path.length_comp, Quiver.Path.length_cons] at this ⊢
        omega
    have e₃ : (((p.cons (f ≫ g)).comp r).cons (f' ≫ g')).comp q' =
        (p.cons (f ≫ g)).comp ((r.cons (f' ≫ g')).comp q') := by
      simp only [← Quiver.Path.comp_assoc, Quiver.Path.comp_cons]
    have l₁ : ((p.cons (f ≫ g)).comp r).length = p.length + 1 + r.length := by
      simp only [Quiver.Path.length_comp, Quiver.Path.length_cons]
    have l₂ : (((p.cons f).cons g).comp r).length = p.length + 2 + r.length := by
      simp only [Quiver.Path.length_comp, Quiver.Path.length_cons]
    have ht₁ : HomotopyCoherentDiagram.skip p.length t ((p.cons (f ≫ g)).comp r).length = 1 := by
      rw [skip_of_le t (by omega), ← ht']
      congr 1
      omega
    have ht₂ : HomotopyCoherentDiagram.skip (((p.cons f).cons g).comp r).length t p.length = 1 := by
      rw [skip_of_lt t (by omega)]
      exact ht
    rw [hE.one' _ _ f' g' q' hP' hP₃ e₁ _ ht₁, hE.one' _ p f g _ hP'' hP₄ e₂ _ ht₂,
      E.congr e₃ hP₃ hP₄, l₁, l₂, skip_skip_of_lt, relabel_castHom_castHom,
      relabel_castHom_castHom, relabel_castHom_castHom]

/-- For a coherent family on the chains of length at most `n`, the rules for a parameter `0`
and for a parameter `1` prescribe at most one collection of little boxes for a sequence of
composable morphisms and a sequence of parameters. -/
theorem face_unique {m : ℕ} (hC : ChainLengthLE C m) {E : BoxFamily F k n} (hE : Coherent F k E)
    {x z : C} (P : Quiver.Path x z) (t : ℕ → unitInterval)
    (e e' : Config k (F.map (composePath P).toLoc).source)
    (h : Face0 E P t e ∨ Face1 E P t e) (h' : Face0 E P t e' ∨ Face1 E P t e') : e = e' := by
  rcases h with ⟨y₁, p₁, p₂, hp₁, hp₂, h, ht, rfl⟩ | ⟨x₁, y₁, z₁, p, f, g, q, hP', h, ht, rfl⟩ <;>
    rcases h' with ⟨y₂, q₁, q₂, hq₁, hq₂, h', ht', rfl⟩ |
      ⟨x₂, y₂, z₂, p', f', g', q', hP'', h', ht', rfl⟩
  · rcases le_total p₁.length q₁.length with hl | hl
    · exact face00_of_le hE P t p₁ p₂ q₁ q₂ hp₁ hp₂ hq₁ hq₂ h h' ht ht' hl
    · exact (face00_of_le hE P t q₁ q₂ p₁ p₂ hq₁ hq₂ hp₁ hp₂ h' h ht' ht hl).symm
  · exact face01 hC hE P t p₁ p₂ hp₁ hp₂ h ht p' f' g' q' hP'' h' ht'
  · exact (face01 hC hE P t q₁ q₂ hq₁ hq₂ h' ht' p f g q hP' h ht).symm
  · rcases le_total p.length p'.length with hl | hl
    · exact face11_of_le hC hE P t p f g q hP' h ht p' f' g' q' hP'' h' ht' hl
    · exact (face11_of_le hC hE P t p' f' g' q' hP'' h' ht' p f g q hP' h ht hl).symm

end Burnside
