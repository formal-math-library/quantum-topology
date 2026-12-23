import Canon.DerivedGeometry.DG.ModuleTensor

/-!
# Functions on words in a dg algebra

For a dg algebra `A` and dg modules `M` and `N`, a cochain takes a word `(a₁, …, aₚ)` in `A` and
an element `x` of `M` to an element of `N`.  This file has the differential and the composition of
cochains.  Degrees are homological, as for `DGAlgCat`, and the letters count one degree more: a
cochain of degree `n` takes letters of degrees `e₁, …, eₚ` and a point of degree `m` to a point of
degree `e₁ + ⋯ + eₚ + m + p - n`.

## Main definitions

* `ComplementaryLemmas.Cobar.cobarD`: the differential of a cochain;
* `ComplementaryLemmas.Cobar.composite`: the composite of two cochains;
* `ComplementaryLemmas.Cobar.IsMultilinear`, `ComplementaryLemmas.Cobar.HasTotalDegree`: the cochains that are
  linear in each letter and in the point, and those of a given degree;
* `ComplementaryLemmas.Cobar.cochains M N n`: the cochains of degree `n`;
* `ComplementaryLemmas.Cobar.extend`: a function on words with values in `A`, as a cochain.
-/

universe u v

open DerivedGeometry DerivedGeometry.Twist

namespace ComplementaryLemmas.Cobar

variable {k : Type v} [CommRing k] {A : DGAlgCat.{u} k}

/-- The ground ring acts on a dg module through the dg algebra. -/
instance (priority := low) groundModule (M : DGModule A) : Module k M.carrier :=
  Module.compHom M.carrier (algebraMap k A.carrier)

instance (priority := low) groundTower (M : DGModule A) : IsScalarTower k A.carrier M.carrier where
  smul_assoc c a x := by
    change (c • a) • x = algebraMap k A.carrier c • (a • x)
    rw [Algebra.smul_def, mul_smul]

variable {M N : DGModule A} {V : Type*} [AddCommGroup V]

/-- The value of `f` after multiplying by `a` from the left: `f (a a₁, a₂, …, aₚ; x)`, or
`f (a x)` on the empty word. -/
def mergeLetter (f : List A.carrier → M.carrier → V) (a : A.carrier) :
    List A.carrier → M.carrier → V
  | [], x => f [] (a • x)
  | b :: l, x => f (a * b :: l) x

/-- The value of `f` on the differential of `(a₁, …, aₚ; x)` in the bar construction: the sum of
the terms with `d aᵢ` for `aᵢ`, with `d x` for `x`, with `aᵢ aᵢ₊₁` for `aᵢ, aᵢ₊₁` and with `aₚ x`
for `aₚ, x`.  Each letter that is passed is replaced by `-(-1) ^ |a| a`, and the first factor of a
product `a b` by `(-1) ^ |a| a`. -/
def barD : (List A.carrier → M.carrier → V) → List A.carrier → M.carrier → V
  | f, [], x => f [] (M.d x)
  | f, a :: l, x => f (A.d a :: l) x + mergeLetter f (twist A a) l x +
      barD (fun l' => f (-twist A a :: l')) l x

/-- The first letter acts on the value at the other ones:
`(-1) ^ ((n + 1) |a₁|) a₁ f (a₂, …, aₚ; x)` for a cochain of degree `n`. -/
noncomputable def leftAction (n : ℤ) (f : List A.carrier → M.carrier → N.carrier) :
    List A.carrier → M.carrier → N.carrier
  | [], _ => 0
  | a :: l, x => twistPow A (n + 1) a • f l x

/-- The differential of a cochain of degree `n`: the differential of `N` after `f`, with the sign
`(-1) ^ n`, plus the first letter acting on the value at the other ones, minus `f` after the
differential of the bar construction. -/
noncomputable def cobarD (n : ℤ) (f : List A.carrier → M.carrier → N.carrier)
    (l : List A.carrier) (x : M.carrier) : N.carrier :=
  (n.negOnePow : ℤ) • N.d (f l x) + leftAction n f l x - barD f l x

/-- The sign of a letter of degree `e` that passes a cochain of degree `n`: `(-1) ^ (n (e + 1))`. -/
noncomputable def shiftSign (A : DGAlgCat.{u} k) (n : ℤ) : A.carrier →+ A.carrier :=
  (n.negOnePow : ℤ) • twistPow A n

/-- The composite of `f`, of degree `n`, and `g`: the sum over `q` of
`± g (a₁, …, a_q; f (a_{q+1}, …, aₚ; x))`, with the sign of the first `q` letters passing `f`. -/
noncomputable def composite (n : ℤ) : (List A.carrier → N.carrier → V) →
    (List A.carrier → M.carrier → N.carrier) → List A.carrier → M.carrier → V
  | g, f, [], x => g [] (f [] x)
  | g, f, a :: l, x => g [] (f (a :: l) x) + composite n (fun l' => g (shiftSign A n a :: l')) f l x

/-- Linear over the ground ring in each letter and in the point. -/
def IsMultilinear {M : DGModule A} {V : Type*} [AddCommGroup V] [Module k V]
    (f : List A.carrier → M.carrier → V) : Prop :=
  (∀ l (c : k) a b l' x,
    f (l ++ (c • a + b) :: l') x = c • f (l ++ a :: l') x + f (l ++ b :: l') x) ∧
      ∀ l (c : k) x y, f l (c • x + y) = c • f l x + f l y

theorem IsMultilinear.letter {M : DGModule A} {V : Type*} [AddCommGroup V] [Module k V]
    {f : List A.carrier → M.carrier → V} (hf : IsMultilinear f) (l : List A.carrier) (c : k)
    (a b : A.carrier) (l' : List A.carrier) (x : M.carrier) :
    f (l ++ (c • a + b) :: l') x = c • f (l ++ a :: l') x + f (l ++ b :: l') x :=
  hf.1 l c a b l' x

theorem IsMultilinear.point {M : DGModule A} {V : Type*} [AddCommGroup V] [Module k V]
    {f : List A.carrier → M.carrier → V} (hf : IsMultilinear f) (l : List A.carrier) (c : k)
    (x y : M.carrier) : f l (c • x + y) = c • f l x + f l y :=
  hf.2 l c x y

/-- A cochain of degree `n` takes letters of degrees `e₁, …, eₚ` and a point of degree `m` to a
point of degree `e₁ + ⋯ + eₚ + m + p - n`. -/
def HasTotalDegree (n : ℤ) (f : List A.carrier → M.carrier → N.carrier) : Prop :=
  ∀ ⦃l : List A.carrier⦄ ⦃e : List ℤ⦄, List.Forall₂ (fun a i => a ∈ A.deg i) l e →
    ∀ ⦃m : ℤ⦄ ⦃x : M.carrier⦄, x ∈ M.deg m → f l x ∈ N.deg (e.sum + m + l.length - n)

/-- The cochains of degree `n` from `M` to `N`, linear in each letter and in the point. -/
def cochains (M N : DGModule A) (n : ℤ) :
    Submodule k (List A.carrier → M.carrier → N.carrier) where
  carrier := {f | IsMultilinear f ∧ HasTotalDegree n f}
  add_mem' hf hg := by
    refine ⟨⟨fun l c a b l' x => ?_, fun l c x y => ?_⟩, fun _ _ h _ _ hx =>
      add_mem (hf.2 h hx) (hg.2 h hx)⟩
    · simp only [Pi.add_apply, hf.1.letter, hg.1.letter, smul_add]
      abel
    · simp only [Pi.add_apply, hf.1.point, hg.1.point, smul_add]
      abel
  zero_mem' := ⟨⟨fun _ _ _ _ _ _ => by simp, fun _ _ _ _ => by simp⟩,
    fun _ _ _ _ _ _ => zero_mem _⟩
  smul_mem' c f hf := by
    refine ⟨⟨fun l c' a b l' x => ?_, fun l c' x y => ?_⟩, fun l e h m x hx => ?_⟩
    · simp only [Pi.smul_apply, hf.1.letter, smul_add, smul_comm c c']
    · simp only [Pi.smul_apply, hf.1.point, smul_add, smul_comm c c']
    · have hc : algebraMap k A.carrier c ∈ A.deg 0 := by
        rw [Algebra.algebraMap_eq_smul_one]
        exact Submodule.smul_mem _ c (SetLike.one_mem_graded A.deg)
      have h1 := N.smul_mem hc (hf.2 h hx)
      rwa [zero_add] at h1

/-- A function on words in `A` with values in `A`, as a cochain from `A` to `A`: the value is
multiplied by the point. -/
def extend (f : List A.carrier → A.carrier) :
    List A.carrier → (DGModule.self A).carrier → A.carrier :=
  fun l (b : A.carrier) => f l * b

end ComplementaryLemmas.Cobar
