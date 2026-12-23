import Canon.Lemmas.BMW.KauffmanTrace

/-!
# Kauffman's invariant from a tower of algebras with traces

A tower of algebras `𝔄 n` with elements that satisfy the relations of the Birman–Murakami–Wenzl
algebras, and with traces that satisfy the conditions of a Markov trace on these elements,
computes Kauffman's invariant of regular isotopy on closed braids: the value on the closure
diagram of a braid word on `n + 1` strands is `δ ^ n` times the trace of the product of the
word.

## Main definitions and results

* `BMWAlgebraB.wordProd G G' w`: the product of a braid word in a monoid, with `G i` for the
  generators and `G' i` for their inverses.
* `BMWAlgebraB.map_ofBraid_mk`: an algebra map out of a Birman–Murakami–Wenzl algebra sends the
  image of the braid of a word to the product of the word.
* `BMWAlgebraB.isMarkovFamily_of_tower`: algebra maps from the Birman–Murakami–Wenzl algebras to a
  tower of algebras with traces of Markov type pull the traces back to a Markov family.
* `BMWAlgebraB.apply_closureDiagram_of_tower`: the value of Kauffman's invariant on closed braids,
  from such a tower.
-/

namespace BMWAlgebraB

open Braid Diagram LinkPoly

/-! ### The product of a braid word -/

/-- The product of the elements of a braid word in a monoid: `G i` for the letter `(i, true)`
and `G' i` for the letter `(i, false)`. -/
def wordProd {A : Type*} [Monoid A] {m : ℕ} (G G' : Fin m → A) (w : List (Fin m × Bool)) : A :=
  (w.map fun x => bif x.2 then G x.1 else G' x.1).prod

section WordProd

variable {A : Type*} [Monoid A] {m : ℕ} (G G' : Fin m → A)

/-- The product of the empty word is `1`. -/
@[simp]
theorem wordProd_nil : wordProd G G' [] = 1 :=
  rfl

/-- The product of a word is the element of its first letter times the product of the rest. -/
theorem wordProd_cons (x : Fin m × Bool) (w : List (Fin m × Bool)) :
    wordProd G G' (x :: w) = (bif x.2 then G x.1 else G' x.1) * wordProd G G' w := by
  rw [wordProd, List.map_cons, List.prod_cons, wordProd]

end WordProd

section Map

variable {R : Type*} [CommRing R] (a z : Rˣ) {n : ℕ} {A : Type*} [Ring A] [Algebra R A]

/-- An algebra map out of the Birman–Murakami–Wenzl algebra sends the image of the braid of a
word to the product of the word, taken with the images of the crossing generators and of their
inverses. -/
theorem map_ofBraid_mk (ρ : BMWAlgebraB R a z n →ₐ[R] A) (w : List (Fin (n - 1) × Bool)) :
    ρ ((ofBraid a z n (BraidGroup.mk n (FreeGroup.mk w)) : (BMWAlgebraB R a z n)ˣ) :
        BMWAlgebraB R a z n) =
      wordProd (fun i => ρ (g a z i : BMWAlgebraB R a z n))
        (fun i => ρ (((g a z i)⁻¹ : (BMWAlgebraB R a z n)ˣ) : BMWAlgebraB R a z n)) w := by
  induction w with
  | nil => rw [ofBraid_mk_nil, map_one, wordProd_nil]
  | cons x w ih =>
    obtain ⟨i, b⟩ := x
    rw [ofBraid_mk_cons, map_mul, ih, wordProd_cons]
    cases b
    · rw [ofBraid_mk_singleton_false]
      rfl
    · rw [ofBraid_mk_singleton_true]
      rfl

end Map

/-! ### The Markov family of a tower -/

/-- **The Markov family of a tower of algebras with traces.**  Let `ρ n` be algebra maps from the
Birman–Murakami–Wenzl algebras to algebras `𝔄 n`, with `G n i` and `G' n i` the images of the
crossing generators and of their inverses, let `ι n : 𝔄 n → 𝔄 (n + 1)` be algebra maps that keep
these elements, and let `t n` be traces on the `𝔄 n` with `t 1 1 = 1`, `t (n + 1) (ι x) = t n x`,
`δ t (ι x * G_last) = a t x` and `δ t (ι x * G'_last) = a⁻¹ t x`.  Then the maps `t n ∘ ρ n`
form a Markov family. -/
theorem isMarkovFamily_of_tower {R : Type*} [CommRing R] {a z : Rˣ}
    (𝔄 : ℕ → Type*) [∀ n, Ring (𝔄 n)] [∀ n, Algebra R (𝔄 n)]
    (G G' : ∀ n, Fin (n - 1) → 𝔄 n) (t : ∀ n, 𝔄 n →ₗ[R] R) (ι : ∀ n, 𝔄 n →ₐ[R] 𝔄 (n + 1))
    (ρ : ∀ n, BMWAlgebraB R a z n →ₐ[R] 𝔄 n)
    (hρg : ∀ n (i : Fin (n - 1)), ρ n (g a z i : BMWAlgebraB R a z n) = G n i)
    (hρg' : ∀ n (i : Fin (n - 1)),
      ρ n (((g a z i)⁻¹ : (BMWAlgebraB R a z n)ˣ) : BMWAlgebraB R a z n) = G' n i)
    (htr : ∀ n (x y : 𝔄 n), t n (x * y) = t n (y * x)) (hone : t 1 1 = 1)
    (hιG : ∀ n (i : Fin (n - 1)),
      ι n (G n i) = G (n + 1) (Fin.castLE (Nat.sub_le_sub_right (Nat.le_succ n) 1) i))
    (hιG' : ∀ n (i : Fin (n - 1)),
      ι n (G' n i) = G' (n + 1) (Fin.castLE (Nat.sub_le_sub_right (Nat.le_succ n) 1) i))
    (htower : ∀ n (x : 𝔄 n), t (n + 1) (ι n x) = t n x)
    (hstab : ∀ n (x : 𝔄 (n + 1)), delta a z * t (n + 1 + 1) (ι (n + 1) x *
      G (n + 1 + 1) (Fin.last n)) = (a : R) * t (n + 1) x)
    (hstab' : ∀ n (x : 𝔄 (n + 1)), delta a z * t (n + 1 + 1) (ι (n + 1) x *
      G' (n + 1 + 1) (Fin.last n)) = ((a⁻¹ : Rˣ) : R) * t (n + 1) x) :
    IsMarkovFamily a z fun n => t n ∘ₗ (ρ n).toLinearMap := by
  -- the maps `ρ n` are compatible with the two towers
  have hcomp : ∀ n (x : BMWAlgebraB R a z n),
      ρ (n + 1) (incl a z (Nat.le_succ n) x) = ι n (ρ n x) := by
    intro n x
    have h : (ρ (n + 1)).comp (incl a z (Nat.le_succ n)) = (ι n).comp (ρ n) := by
      refine algHom_ext a z (fun i => ?_) (fun i => ?_)
      · rw [AlgHom.comp_apply, AlgHom.comp_apply, incl_g, hρg, hρg, hιG]
      · rw [AlgHom.comp_apply, AlgHom.comp_apply, incl_e, e_eq, e_eq]
        simp only [map_sub, map_smul, map_add, map_one, hρg, hρg', hιG, hιG']
    exact AlgHom.congr_fun h x
  have hg : ∀ n (x : BMWAlgebraB R a z (n + 1)),
      delta a z * t (n + 2) (ρ (n + 2) (incl a z (Nat.le_succ (n + 1)) x *
        ((g a z (Fin.last n) : (BMWAlgebraB R a z (n + 2))ˣ) : BMWAlgebraB R a z (n + 2)))) =
        (a : R) * t (n + 1) (ρ (n + 1) x) := by
    intro n x
    rw [map_mul, hcomp, hρg]
    exact hstab n _
  have hg' : ∀ n (x : BMWAlgebraB R a z (n + 1)),
      delta a z * t (n + 2) (ρ (n + 2) (incl a z (Nat.le_succ (n + 1)) x *
        (((g a z (Fin.last n))⁻¹ : (BMWAlgebraB R a z (n + 2))ˣ) : BMWAlgebraB R a z (n + 2)))) =
        ((a⁻¹ : Rˣ) : R) * t (n + 1) (ρ (n + 1) x) := by
    intro n x
    rw [map_mul, hcomp, hρg']
    exact hstab' n _
  refine ⟨?_, fun n x => ?_, fun n x y => ?_, fun n x => ?_, fun n x => ?_, fun n x => ?_⟩
  · rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_one, hone]
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      AlgHom.toLinearMap_apply, hcomp, htower]
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      AlgHom.toLinearMap_apply, map_mul (ρ n), map_mul (ρ n), htr]
  · exact hg n x
  · exact hg' n x
  · -- `e = z⁻¹ (g + g⁻¹) - 1`, and `δ = (a + a⁻¹) z⁻¹ - 1`
    have h1 := hg n x
    have h2 := hg' n x
    have h3 : t (n + 2) (ρ (n + 2) (incl a z (Nat.le_succ (n + 1)) x)) =
        t (n + 1) (ρ (n + 1) x) := by
      rw [hcomp]
      exact htower (n + 1) _
    have hd : delta a z = ((a : R) + ((a⁻¹ : Rˣ) : R)) * ((z⁻¹ : Rˣ) : R) - 1 := rfl
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, smul_eq_mul]
    rw [e_eq, mul_sub, mul_one, mul_smul_comm, mul_add, map_sub, map_smul, map_add, map_sub,
      map_smul, map_add, smul_eq_mul]
    linear_combination ((z⁻¹ : Rˣ) : R) * h1 + ((z⁻¹ : Rˣ) : R) * h2 - delta a z * h3 -
      t (n + 1) (ρ (n + 1) x) * hd

/-! ### Kauffman's invariant -/

/-- **Kauffman's invariant from a tower of algebras with traces.**  Let `𝔄 n` be algebras
over a field with elements `G n i`, `G' n i`, `E n i` that satisfy the relations of the
Birman–Murakami–Wenzl algebras with parameters `a`, `z` (those asked by `BMWAlgebraB.lift`), maps
`ι n : 𝔄 n → 𝔄 (n + 1)` that keep the generators and traces `t n` with `t 1 1 = 1`,
`t (n + 1) (ι x) = t n x`, `δ t (ι x * G_last) = a t x` and `δ t (ι x * G'_last) = a⁻¹ t x`.  Then
every `Λ` with the properties of Kauffman's invariant takes the value `δ ^ n * t (n + 1) (·)` on
the closure diagram of a braid word on `n + 1` strands, at the product of the word. -/
theorem apply_closureDiagram_of_tower {K : Type*} [Field K] {a z : Kˣ} (hδ0 : delta a z ≠ 0)
    (𝔄 : ℕ → Type*) [∀ n, Ring (𝔄 n)] [∀ n, Algebra K (𝔄 n)]
    (G G' E : ∀ n, Fin (n - 1) → 𝔄 n) (t : ∀ n, 𝔄 n →ₗ[K] K) (ι : ∀ n, 𝔄 n →ₐ[K] 𝔄 (n + 1))
    (hinv : ∀ n i, G n i * G' n i = 1) (hinv' : ∀ n i, G' n i * G n i = 1)
    (hskein : ∀ n i, G n i + G' n i = (z : K) • (1 + E n i))
    (hbraid : ∀ n (i j : Fin (n - 1)), j.val = i.val + 1 →
      G n i * G n j * G n i = G n j * G n i * G n j)
    (hfar : ∀ n (i j : Fin (n - 1)), i.val + 2 ≤ j.val → G n i * G n j = G n j * G n i)
    (heee : ∀ n (i j : Fin (n - 1)), (j.val = i.val + 1 ∨ i.val = j.val + 1) →
      E n i * E n j * E n i = E n i)
    (hgge : ∀ n (i j : Fin (n - 1)), (j.val = i.val + 1 ∨ i.val = j.val + 1) →
      G n i * G n j * E n i = E n j * E n i)
    (hegg : ∀ n (i j : Fin (n - 1)), (j.val = i.val + 1 ∨ i.val = j.val + 1) →
      E n i * G n j * G n i = E n i * E n j)
    (hgE : ∀ n i, G n i * E n i = ((a⁻¹ : Kˣ) : K) • E n i)
    (hEg : ∀ n i, E n i * G n i = ((a⁻¹ : Kˣ) : K) • E n i)
    (hege : ∀ n (i j : Fin (n - 1)), (j.val = i.val + 1 ∨ i.val = j.val + 1) →
      E n i * G n j * E n i = (a : K) • E n i)
    (htr : ∀ n (x y : 𝔄 n), t n (x * y) = t n (y * x)) (hone : t 1 1 = 1)
    (hιG : ∀ n (i : Fin (n - 1)),
      ι n (G n i) = G (n + 1) (Fin.castLE (Nat.sub_le_sub_right (Nat.le_succ n) 1) i))
    (hιG' : ∀ n (i : Fin (n - 1)),
      ι n (G' n i) = G' (n + 1) (Fin.castLE (Nat.sub_le_sub_right (Nat.le_succ n) 1) i))
    (htower : ∀ n (x : 𝔄 n), t (n + 1) (ι n x) = t n x)
    (hstab : ∀ n (x : 𝔄 (n + 1)), delta a z * t (n + 1 + 1) (ι (n + 1) x *
      G (n + 1 + 1) (Fin.last n)) = (a : K) * t (n + 1) x)
    (hstab' : ∀ n (x : 𝔄 (n + 1)), delta a z * t (n + 1 + 1) (ι (n + 1) x *
      G' (n + 1 + 1) (Fin.last n)) = ((a⁻¹ : Kˣ) : K) * t (n + 1) x)
    {Λ : PD → K} (hΛ : IsKauffmanLambda a (z : K) Λ) (n : ℕ)
    (w : List (Fin (n + 1 - 1) × Bool)) :
    Λ (closureDiagram w) = delta a z ^ n * t (n + 1) (wordProd (G (n + 1)) (G' (n + 1)) w) := by
  -- the algebra maps from the Birman–Murakami–Wenzl algebras, by the universal property
  let ρ : ∀ n, BMWAlgebraB K a z n →ₐ[K] 𝔄 n := fun n =>
    lift a z (fun i => ⟨G n i, G' n i, hinv n i, hinv' n i⟩) (E n) (hskein n) (hbraid n)
      (hfar n) (heee n) (hgge n) (hegg n) (hgE n) (hEg n) (hege n)
  have hρg : ∀ n (i : Fin (n - 1)), ρ n (g a z i : BMWAlgebraB K a z n) = G n i :=
    fun n i => lift_g ..
  have hρg' : ∀ n (i : Fin (n - 1)),
      ρ n (((g a z i)⁻¹ : (BMWAlgebraB K a z n)ˣ) : BMWAlgebraB K a z n) = G' n i :=
    fun n i => lift_g_inv ..
  have hτ := isMarkovFamily_of_tower 𝔄 G G' t ι ρ hρg hρg' htr hone hιG hιG' htower hstab hstab'
  rw [hτ.apply_closureDiagram hδ0 hΛ n w, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    map_ofBraid_mk]
  congr 3
  · exact funext fun i => hρg (n + 1) i
  · exact funext fun i => hρg' (n + 1) i

end BMWAlgebraB
