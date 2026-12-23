import Canon.AlgebraicTopology.TQFT.OpenClosed.NonCompact
import Canon.DerivedGeometry.DG.RestrictScalars
import Canon.Lemmas.ComplementaryLemmas.Cobar.DegreeZero
import Canon.Lemmas.ComplementaryLemmas.Cobar.FreeSource
import Canon.Lemmas.ComplementaryLemmas.Cobar.Pushforward
import Canon.Lemmas.ComplementaryLemmas.Cobar.TorusClasses
import Canon.Lemmas.Manifold.DifferentialForm.Constant
import Canon.Published3.Manifold.DeRhamPullback

/-!
# Tests for strings on the cochain level, branes and non-compact theories

* Formulas for the differentials, on words with up to two letters.  If the dg algebra and the
  modules have degree zero, the differential is the alternating sum of the source.
* The strings of degree zero from a manifold to a connected submanifold, up to boundaries, are the
  real numbers.
* The branes of the linear maps of tori, and the class of a circle in a torus.
* Every theory on all cobordisms restricts to a non-compact theory.
-/

namespace ComplementaryLemmas.NonCompactSanity

open CategoryTheory Cobar DerivedGeometry Twist
open scoped Manifold ContDiff

universe u v

section Cobar

variable {k : Type v} [CommRing k] {A : DGAlgCat.{u} k} {L M N P : DGModule A} {n m : ℤ}

/-- The differential of the cobar complex on a cochain of degree `n`. -/
theorem cobarComplex_d (f : cochains M N n) :
    ((CobarComplex M N).d n (n + 1)).hom f = differential M N n f := by
  have h : (CobarComplex M N).d n (n + 1) = ModuleCat.ofHom (differential M N n) :=
    CochainComplex.of_d (fun n => ModuleCat.of k (cochains M N n))
      (fun n => ModuleCat.ofHom (differential M N n)) n
  exact congrArg (fun φ : ModuleCat.of k (cochains M N n) ⟶ ModuleCat.of k (cochains M N (n + 1)) =>
    φ.hom f) h

/-- Value at the empty word: a cochain must commute with the differentials to be closed. -/
theorem differential_nil (f : cochains M N n) (x : M.carrier) :
    (differential M N n f).1 [] x = (n.negOnePow : ℤ) • N.d (f.1 [] x) - f.1 [] (M.d x) := by
  change (n.negOnePow : ℤ) • N.d (f.1 [] x) + 0 - f.1 [] (M.d x) = _
  rw [add_zero]

/-- Value at a word with one letter of degree `i`. -/
theorem differential_singleton (f : cochains M N n) {i : ℤ} {a : A.carrier} (ha : a ∈ A.deg i)
    (x : M.carrier) : (differential M N n f).1 [a] x = (n.negOnePow : ℤ) • N.d (f.1 [a] x) +
      (((n + 1) * i).negOnePow : ℤ) • a • f.1 [] x - f.1 [A.d a] x -
        (i.negOnePow : ℤ) • f.1 [] (a • x) + (i.negOnePow : ℤ) • f.1 [a] (M.d x) := by
  change (n.negOnePow : ℤ) • N.d (f.1 [a] x) + twistPow A (n + 1) a • f.1 [] x -
    (f.1 [A.d a] x + f.1 [] (twist A a • x) + f.1 [-twist A a] (M.d x)) = _
  rw [twistPow_apply _ ha, twist_apply ha, f.2.1.head_neg, f.2.1.head_zsmul, smul_assoc, smul_assoc,
    f.2.1.point_zsmul]
  abel

section DegreeZero

/-! If `A`, `M` and `N` have no differential and `A` has degree zero, the differential is the
alternating sum of the source. -/

variable (hA : ∀ a, a ∈ A.deg 0) (dA : ∀ a, A.d a = 0) (dM : ∀ x, M.d x = 0) (dN : ∀ x, N.d x = 0)

include hA dA dM dN

theorem differential_one_letter (f : cochains M N n) (a : A.carrier) (x : M.carrier) :
    (differential M N n f).1 [a] x = a • f.1 [] x - f.1 [] (a • x) := by
  rw [differential_singleton f (hA a), dN, dA, dM, f.2.1.head_zero, f.2.1.point_zero]
  simp

theorem differential_two_letters (f : cochains M N n) (a b : A.carrier) (x : M.carrier) :
    (differential M N n f).1 [a, b] x = a • f.1 [b] x - f.1 [a * b] x + f.1 [a] (b • x) := by
  have ht : ∀ a, twist A a = a := fun a => by rw [twist_apply (hA a)]; simp
  have ht' : ∀ a, twistPow A (n + 1) a = a := fun a => by rw [twistPow_apply _ (hA a)]; simp
  have hh := f.2.1.letter_add
  have hn : ∀ l a l' x, f.1 (l ++ -a :: l') x = -f.1 (l ++ a :: l') x := fun l a l' x =>
    map_neg (AddMonoidHom.mk' (fun a => f.1 (l ++ a :: l') x) fun a b => hh l a b l' x) a
  have h0 : ∀ l l' x, f.1 (l ++ 0 :: l') x = 0 := fun l l' x =>
    map_zero (AddMonoidHom.mk' (fun a => f.1 (l ++ a :: l') x) fun a b => hh l a b l' x)
  change (n.negOnePow : ℤ) • N.d (f.1 [a, b] x) + twistPow A (n + 1) a • f.1 [b] x -
    (f.1 [A.d a, b] x + f.1 [twist A a * b] x + (f.1 [-twist A a, A.d b] x +
      f.1 [-twist A a] (twist A b • x) + f.1 [-twist A a, -twist A b] (M.d x))) = _
  have e1 := h0 [] [b] x
  have e2 := h0 [-a] [] x
  have e3 := hn [] a [] (b • x)
  simp only [List.nil_append, List.cons_append] at e1 e2 e3
  rw [dN, dA, dA, dM, ht, ht, ht', f.2.1.point_zero, e1, e2, e3, smul_zero]
  abel

end DegreeZero

/-- Value: the maps `φ : M → N`, taken as cochains that vanish on all words with letters, that are
closed of degree zero are the maps of dg modules. -/
theorem differential_eq_zero_iff (f : cochains M N 0) (hf : ∀ a l x, f.1 (a :: l) x = 0) :
    differential M N 0 f = 0 ↔
      (∀ x, f.1 [] (M.d x) = N.d (f.1 [] x)) ∧
        ∀ (a : A.carrier) x, f.1 [] (a • x) = a • f.1 [] x := by
  have h1 : ∀ x, (differential M N 0 f).1 [] x = N.d (f.1 [] x) - f.1 [] (M.d x) := fun x => by
    rw [differential_nil]
    simp
  have h2 : ∀ a x, (differential M N 0 f).1 [a] x = twist A a • f.1 [] x - f.1 [] (twist A a • x) :=
    fun a x => by
      change ((0 : ℤ).negOnePow : ℤ) • N.d (f.1 [a] x) + twistPow A (0 + 1) a • f.1 [] x -
        (f.1 [A.d a] x + f.1 [] (twist A a • x) + f.1 [-twist A a] (M.d x)) = _
      rw [hf, hf, hf, zero_add, twist_eq_twistPow]
      simp
  constructor
  · intro h
    rw [h] at h1 h2
    refine ⟨fun x => (sub_eq_zero.1 (h1 x).symm).symm, fun a x => ?_⟩
    have h3 := h2 (twist A a) x
    rw [twist_twist] at h3
    exact (sub_eq_zero.1 h3.symm).symm
  · rintro ⟨h3, h4⟩
    refine Subtype.ext (funext₂ fun l x => ?_)
    rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩
    · rw [h1, h3, sub_self]
      rfl
    · rw [h2, h4, sub_self]
      rfl
    · have h5 : (fun l' => f.1 (-twist A a :: l')) = fun l' x =>
          (0 : N.carrier →+ N.carrier) (f.1 l' x) := funext₂ fun l' x => hf _ _ _
      change ((0 : ℤ).negOnePow : ℤ) • N.d (f.1 (a :: b :: l) x) +
        twistPow A (0 + 1) a • f.1 (b :: l) x - (f.1 (A.d a :: b :: l) x +
          f.1 (twist A a * b :: l) x + barD (fun l' => f.1 (-twist A a :: l')) (b :: l) x) = 0
      rw [hf, hf, hf, hf, h5, barD_map]
      simp

theorem d_value (f : cochains M N n) (hf : differential M N n f = 0) (x : M.carrier) :
    (n.negOnePow : ℤ) • N.d (f.1 [] x) = f.1 [] (M.d x) := by
  rw [← sub_eq_zero, ← differential_nil, hf]
  rfl

/-- The map `b ↦ b u` from `A` to `N` for an element `u` of degree zero, as a cochain. -/
noncomputable def multiples (u : N.carrier) (hu : u ∈ N.deg 0) : cochains (DGModule.self A) N 0 :=
  ⟨fun
    | [], (b : A.carrier) => b • u
    | _ :: _, _ => 0, by
    refine ⟨⟨fun l c a b l' x => ?_, fun l c (x : A.carrier) (y : A.carrier) => ?_⟩,
      fun l e h m x hx => ?_⟩
    · rcases l with _ | ⟨e, l⟩ <;>
      · change (0 : N.carrier) = c • 0 + 0
        rw [smul_zero, add_zero]
    · rcases l with _ | ⟨e, l⟩
      · change (algebraMap k A.carrier c * x + y) • u = algebraMap k A.carrier c • x • u + y • u
        rw [add_smul, mul_smul]
      · change (0 : N.carrier) = c • 0 + 0
        rw [smul_zero, add_zero]
    · rcases h with _ | ⟨ha, h⟩
      · simpa using N.smul_mem hx hu
      · exact zero_mem _⟩

theorem multiples_nil {u : N.carrier} (hu : u ∈ N.deg 0) (b : A.carrier) :
    (multiples u hu).1 [] b = b • u :=
  rfl

/-- Property: this map is closed exactly if `u` is. -/
theorem differential_multiples_eq_zero_iff {u : N.carrier} (hu : u ∈ N.deg 0) :
    differential (DGModule.self A) N 0 (multiples u hu) = 0 ↔ N.d u = 0 := by
  refine (differential_eq_zero_iff _ fun _ _ _ => rfl).trans ⟨fun h => ?_, fun hd =>
    ⟨fun (b : A.carrier) => ?_, fun a (b : A.carrier) => mul_smul a b u⟩⟩
  · have h1 : A.d 1 • u = N.d ((1 : A.carrier) • u) := h.1 (1 : A.carrier)
    rw [d_one, zero_smul, one_smul] at h1
    exact h1.symm
  · change A.d b • u = N.d (b • u)
    rw [N.d_smul_twist, hd, smul_zero, add_zero]

/-- Example: if the closed elements of `N` of degree zero are the multiples of `u`, the closed
cochains from `A` to `N` of degree zero are, up to boundaries, the multiples of `b ↦ b u`. -/
theorem exists_eq_smul_add {u : N.carrier} (hu : u ∈ N.deg 0) (hd : N.d u = 0)
    (hN : ∀ y ∈ N.deg 0, N.d y = 0 → ∃ c : k, y = c • u)
    (f : cochains (DGModule.self A) N 0) (hf : differential _ _ 0 f = 0) :
    ∃ (c : k) (g : cochains (DGModule.self A) N (-1)), ∀ l b,
      f.1 l b = c • (multiples u hu).1 l b + (differential _ _ (-1) g).1 l b := by
  have hy : f.1 [] (1 : A.carrier) ∈ N.deg 0 := by
    simpa using f.2.2 .nil (SetLike.one_mem_graded A.deg)
  have hy' : N.d (f.1 [] (1 : A.carrier)) = 0 := by
    have h := d_value f hf (1 : A.carrier)
    have h1 : (DGModule.self A).d (1 : A.carrier) = 0 := d_one
    rwa [h1, f.2.1.point_zero, Int.negOnePow_zero, Units.val_one, one_smul] at h
  obtain ⟨c, hc⟩ := hN _ hy hy'
  have hc' : f.1 [] (1 : A.carrier) = c • (multiples u hu).1 [] (1 : A.carrier) := by
    rw [hc, multiples_nil, one_smul]
  have h1 : differential _ _ 0 (f - c • multiples u hu) = 0 := by
    rw [map_sub, hf, map_smul, (differential_multiples_eq_zero_iff hu).2 hd, smul_zero, sub_zero]
  obtain ⟨g, hg, h⟩ := exists_cobarD_eq (f - c • multiples u hu).2 (sub_eq_zero.2 hc') fun l b =>
    congrFun₂ (congrArg Subtype.val h1) l b
  rw [zero_sub] at hg h
  exact ⟨c, ⟨g, hg⟩, fun l b => sub_eq_iff_eq_add'.1 (h l b).symm⟩

/-- If `N` has no elements of degree one, a map `b ↦ b u` is no boundary unless `u` is zero. -/
theorem multiples_ne {u : N.carrier} (hu : u ∈ N.deg 0) (hu' : u ≠ 0)
    (hN : ∀ y ∈ N.deg 1, y = 0) (g : cochains (DGModule.self A) N (-1)) :
    (multiples u hu).1 ≠ (differential _ _ (-1) g).1 := fun h => by
  have h1 : (DGModule.self A).d (1 : A.carrier) = 0 := d_one
  have h2 : g.1 [] (1 : A.carrier) = 0 := hN _ (by
    simpa using g.2.2 .nil (SetLike.one_mem_graded A.deg))
  have h3 := (congrFun₂ h [] (1 : A.carrier)).trans (differential_nil g (1 : A.carrier))
  rw [h1, h2, map_zero, smul_zero, g.2.1.point_zero, sub_zero, multiples_nil, one_smul] at h3
  exact hu' h3

end Cobar

section Hochschild

variable {k : Type v} [CommRing k] {A : DGAlgCat.{u} k} {n m : ℤ}

/-- The differential of the Hochschild complex on a cochain of degree `n`. -/
theorem chasSullivanComplex_d (f : hochschildCochains A n) :
    ((ChasSullivanComplex A).d n (n + 1)).hom f = hochschildDifferential A n f := by
  have h : (ChasSullivanComplex A).d n (n + 1) = ModuleCat.ofHom (hochschildDifferential A n) :=
    CochainComplex.of_d (fun n => ModuleCat.of k (hochschildCochains A n))
      (fun n => ModuleCat.ofHom (hochschildDifferential A n)) n
  exact congrArg (fun φ : ModuleCat.of k (hochschildCochains A n) ⟶
    ModuleCat.of k (hochschildCochains A (n + 1)) => φ.hom f) h

/-- Value at the empty word. -/
theorem hochschildDifferential_nil (f : hochschildCochains A n) :
    (hochschildDifferential A n f).1 [] = (n.negOnePow : ℤ) • A.d (f.1 []) := by
  change (n.negOnePow : ℤ) • A.d (f.1 [] * 1) + 0 - f.1 [] * A.d 1 = _
  rw [mul_one, d_one, mul_zero, add_zero, sub_zero]

theorem map_neg_head (f : hochschildCochains A n) (a : A.carrier) (l : List A.carrier) :
    f.1 (-a :: l) = -f.1 (a :: l) :=
  map_neg (AddMonoidHom.mk' (fun a => f.1 (a :: l)) fun a b => letter_add f.2 [] a b l) a

theorem map_zsmul_head (f : hochschildCochains A n) (z : ℤ) (a : A.carrier) (l : List A.carrier) :
    f.1 (z • a :: l) = z • f.1 (a :: l) :=
  map_zsmul (AddMonoidHom.mk' (fun a => f.1 (a :: l)) fun a b => letter_add f.2 [] a b l) z a

/-- Value at a word with one letter of degree `i`. -/
theorem hochschildDifferential_singleton (f : hochschildCochains A n) {i : ℤ} {a : A.carrier}
    (ha : a ∈ A.deg i) : (hochschildDifferential A n f).1 [a] = (n.negOnePow : ℤ) • A.d (f.1 [a]) +
      (((n + 1) * i).negOnePow : ℤ) • (a * f.1 []) - f.1 [A.d a] -
        (i.negOnePow : ℤ) • (f.1 [] * a) := by
  change (n.negOnePow : ℤ) • A.d (f.1 [a] * 1) + twistPow A (n + 1) a * (f.1 [] * 1) -
    (f.1 [A.d a] * 1 + f.1 [] * (twist A a * 1) + f.1 [-twist A a] * A.d 1) = _
  rw [twistPow_apply _ ha, twist_apply ha, d_one, mul_zero, add_zero]
  simp only [mul_one, smul_mul_assoc, mul_smul_comm]
  abel

/-- Value at a word with two letters of degrees `i` and `j`. -/
theorem hochschildDifferential_pair (f : hochschildCochains A n) {i j : ℤ} {a b : A.carrier}
    (ha : a ∈ A.deg i) (hb : b ∈ A.deg j) : (hochschildDifferential A n f).1 [a, b] =
      (n.negOnePow : ℤ) • A.d (f.1 [a, b]) + (((n + 1) * i).negOnePow : ℤ) • (a * f.1 [b]) -
        f.1 [A.d a, b] + (i.negOnePow : ℤ) • f.1 [a, A.d b] - (i.negOnePow : ℤ) • f.1 [a * b] +
          ((i + j).negOnePow : ℤ) • (f.1 [a] * b) := by
  change (n.negOnePow : ℤ) • A.d (f.1 [a, b] * 1) + twistPow A (n + 1) a * (f.1 [b] * 1) -
    (f.1 [A.d a, b] * 1 + f.1 [twist A a * b] * 1 + (f.1 [-twist A a, A.d b] * 1 +
      f.1 [-twist A a] * (twist A b * 1) + f.1 [-twist A a, -twist A b] * A.d 1)) = _
  rw [map_neg_head, map_neg_head, twistPow_apply _ ha, twist_apply ha, twist_apply hb, d_one,
    mul_zero, add_zero, smul_mul_assoc _ a b, map_zsmul_head, map_zsmul_head, map_zsmul_head,
    Int.negOnePow_add, Units.val_mul, mul_smul]
  simp only [mul_one, smul_mul_assoc, mul_smul_comm, neg_mul, smul_neg,
    smul_comm (j.negOnePow : ℤ)]
  abel

/-- Property: the identity of the closed string algebra is closed. -/
theorem hochschildDifferential_one : hochschildDifferential A 0 (hochschildOne A) = 0 := by
  have h : differential (DGModule.self A) (DGModule.self A) 0
      ⟨extend (hochschildOne A).1, (hochschildOne A).2⟩ = 0 :=
    (differential_eq_zero_iff _ fun _ _ x => zero_mul (x : A.carrier)).2
      ⟨fun (b : A.carrier) => (one_mul (A.d b)).trans (congrArg A.d (one_mul b).symm),
        fun a (b : A.carrier) => (one_mul (a * b)).trans (congrArg (a * ·) (one_mul b).symm)⟩
  exact Subtype.ext (funext fun l => congrFun₂ (congrArg Subtype.val h) l (1 : A.carrier))

/-- Value: the product at the empty word. -/
theorem hochschildCup_nil (f : hochschildCochains A m) (g : hochschildCochains A n) :
    (hochschildCup f g).1 [] = ((m * n).negOnePow : ℤ) • (f.1 [] * g.1 []) := by
  change ((m * n).negOnePow : ℤ) • (f.1 [] * (g.1 [] * 1)) = _
  rw [mul_one]

theorem extend_cup (f : hochschildCochains A m) (g : hochschildCochains A n) :
    extend (hochschildCup f g).1 = ((m * n).negOnePow : ℤ) •
      composite (N := DGModule.self A) n (extend f.1) (extend g.1) :=
  funext₂ fun l b => (smul_mul_assoc _ _ _).trans
    (congrArg _ (composite_extend n f.1 g.1 l b).symm)

/-- Property: the differential is a derivation of the product. -/
theorem hochschildDifferential_cup (f : hochschildCochains A m) (g : hochschildCochains A n)
    (l : List A.carrier) : (hochschildDifferential A (m + n) (hochschildCup f g)).1 l =
      (hochschildCup (hochschildDifferential A m f) g).1 l +
        (m.negOnePow : ℤ) • (hochschildCup f (hochschildDifferential A n g)).1 l := by
  let F := yonedaComp _ _ _ n m (⟨_, g.2⟩ : cochains (DGModule.self A) (DGModule.self A) n)
    (⟨_, f.2⟩ : cochains (DGModule.self A) (DGModule.self A) m)
  have h1 := congrFun₂ (congrArg Subtype.val (map_zsmul (differential _ _ (n + m))
    ((m * n).negOnePow : ℤ) F)) l (1 : A.carrier)
  have h2 := cobarD_composite (P := DGModule.self A) f.2.1 m n (extend g.1) l (1 : A.carrier)
  have h3 : (hochschildDifferential A (m + n) (hochschildCup f g)).1 l = ((m * n).negOnePow : ℤ) •
      cobarD (M := DGModule.self A) (N := DGModule.self A) (n + m)
        (composite n (extend f.1) (extend g.1)) l (1 : A.carrier) := by
    change cobarD (N := DGModule.self A) (m + n) (extend (hochschildCup f g).1) l
      (1 : A.carrier) = _
    rw [extend_cup, add_comm m n]
    exact h1
  have h4 : (hochschildCup (hochschildDifferential A m f) g).1 l = (((m + 1) * n).negOnePow : ℤ) •
      composite (N := DGModule.self A) n (cobarD (N := DGModule.self A) m (extend f.1))
        (extend g.1) l (1 : A.carrier) := by
    rw [← cobarD_extend f.2]
    rfl
  have h5 : (hochschildCup f (hochschildDifferential A n g)).1 l = ((m * (n + 1)).negOnePow : ℤ) •
      composite (N := DGModule.self A) (n + 1) (extend f.1)
        (cobarD (N := DGModule.self A) n (extend g.1)) l (1 : A.carrier) := by
    rw [← cobarD_extend g.2]
    rfl
  have h6 : ∀ x y : A.carrier, ((m * n).negOnePow : ℤ) • ((n.negOnePow : ℤ) • x + y) =
      (((m + 1) * n).negOnePow : ℤ) • x +
        (m.negOnePow : ℤ) • ((m * (n + 1)).negOnePow : ℤ) • y := fun x y => by
    rw [smul_add, smul_smul, smul_smul, ← Units.val_mul, ← Units.val_mul, ← Int.negOnePow_add,
      ← Int.negOnePow_add, add_mul, one_mul]
    refine congrArg (fun z : ℤˣ => _ + (z : ℤ) • y) ((Int.negOnePow_eq_iff _ _).2 ⟨-m, by ring⟩)
  rw [h3, h4, h5]
  exact (congrArg (((m * n).negOnePow : ℤ) • ·) h2).trans (h6 _ _)

/-- The degree of the value at the empty word. -/
theorem mem_deg (f : hochschildCochains A n) : f.1 [] ∈ A.deg (-n) := by
  have h : f.1 [] * 1 ∈ A.deg (([] : List ℤ).sum + 0 + ([] : List A.carrier).length - n) :=
    f.2.2 .nil (SetLike.one_mem_graded A.deg)
  rw [mul_one] at h
  simpa using h

/-- Property: the identity is neutral on the right. -/
theorem hochschildCup_one (f : hochschildCochains A n) (l : List A.carrier) :
    (hochschildCup f (hochschildOne A)).1 l = f.1 l := by
  have h : ∀ (f : List A.carrier → A.carrier) (l : List A.carrier),
      composite (N := DGModule.self A) 0 (extend f) (extend (hochschildOne A).1) l (1 : A.carrier) =
        f l := fun f l => by
    induction l generalizing f with
    | nil =>
      change f [] * (1 * 1) = _
      rw [mul_one, mul_one]
    | cons a l ih =>
      have h1 : shiftSign A 0 a = a := by simp [shiftSign_apply, twistPow]
      have h2 : f [] * ((0 : A.carrier) * 1) = 0 := by rw [zero_mul, mul_zero]
      exact (congrArg₂ (· + ·) h2 (ih fun l' => f (shiftSign A 0 a :: l'))).trans
        ((zero_add _).trans (by rw [h1]))
  have h1 := h f.1 l
  change ((n * 0).negOnePow : ℤ) • composite (N := DGModule.self A) 0 (extend f.1)
    (extend (hochschildOne A).1) l (1 : A.carrier) = _
  rw [h1, mul_zero, Int.negOnePow_zero, Units.val_one, one_smul]

/-- Property: the identity is neutral on the left. -/
theorem one_hochschildCup (f : hochschildCochains A n) (l : List A.carrier) :
    (hochschildCup (hochschildOne A) f).1 l = f.1 l := by
  have h : composite (N := DGModule.self A) n (extend (hochschildOne A).1) (extend f.1) l
      (1 : A.carrier) = f.1 l := by
    cases l with
    | nil =>
      change 1 * (f.1 [] * 1) = _
      rw [one_mul, mul_one]
    | cons a l =>
      have h1 : (fun l' (b : A.carrier) => extend (hochschildOne A).1 (shiftSign A n a :: l') b) =
          fun l' b => (0 : A.carrier →+ A.carrier) (extend f.1 l' b) :=
        funext₂ fun l' b => zero_mul b
      have h2 := (congrArg (fun g => composite (N := DGModule.self A) n g (extend f.1) l
        (1 : A.carrier)) h1).trans (composite_map n 0 _ _ _ _)
      have h3 : 1 * (f.1 (a :: l) * 1) = f.1 (a :: l) := by rw [one_mul, mul_one]
      exact (congrArg₂ (· + ·) h3 h2).trans (add_zero _)
  change ((0 * n).negOnePow : ℤ) • composite (N := DGModule.self A) n (extend (hochschildOne A).1)
    (extend f.1) l (1 : A.carrier) = _
  rw [h, zero_mul, Int.negOnePow_zero, Units.val_one, one_smul]

end Hochschild

section Category

open GradedLinearQuiver Quiver

variable {k : Type v} [CommRing k] {A : DGAlgCat.{u} k} {Obj : Type u} (M : Obj → DGModule A)
  {Y Z W : Obj} {n m : ℤ}

/-- The first operation is the differential of the cobar complex. -/
theorem mu_one (f : cochains (M Y) (M Z) n) :
    (YonedaAInfinityCategory M).μ (Path.nil.cons (cobarArrow M f)) =
      single M (n + 1) (differential _ _ n f) :=
  totalD_single M f

/-- The second operation is the Yoneda composition, with the sign of the first cochain. -/
theorem mu_two (f : cochains (M Y) (M Z) n) (g : cochains (M Z) (M W) m) :
    (YonedaAInfinityCategory M).mu2 (cobarArrow M f) (cobarArrow M g) =
      (n.negOnePow : ℤ) • single M (n + m) (yonedaComp _ _ _ n m f g) :=
  totalMul_single M f g

/-- Property: there are no operations on three or more morphisms. -/
theorem isDG_yoneda : (YonedaAInfinityCategory M).IsDG := fun p h =>
  DGOperations.operation_of_three_le p h

/-- A morphism is closed for the first operation exactly if it is a closed cochain. -/
theorem mu_one_eq_zero_iff (f : cochains (M Y) (M Z) n) :
    (YonedaAInfinityCategory M).μ (Path.nil.cons (cobarArrow M f)) = (0 : TotalHom M Y Z) ↔
      differential _ _ n f = 0 := by
  have h1 : single M (n + 1) (differential _ _ n f) = 0 ↔ differential _ _ n f = 0 :=
    ⟨fun h => DirectSum.of_injective (β := fun n => cochains (M Y) (M Z) n) _
      (h.trans (map_zero _).symm), fun h => (congrArg _ h).trans (map_zero _)⟩
  exact ⟨fun h => h1.1 ((mu_one M f).symm.trans h), fun h => (mu_one M f).trans (h1.2 h)⟩

/-- Value: the composite of two maps that ignore the letters is the composite of maps. -/
theorem yonedaComp_nil {L N P : DGModule A} (f : cochains L N n) (g : cochains N P m)
    (x : L.carrier) : (yonedaComp L N P n m f g).1 [] x = g.1 [] (f.1 [] x) :=
  rfl

/-- Value: the composite at a word with one letter of degree `i`. -/
theorem yonedaComp_singleton {L N P : DGModule A} (f : cochains L N n) (g : cochains N P m) {i : ℤ}
    {a : A.carrier} (ha : a ∈ A.deg i) (x : L.carrier) : (yonedaComp L N P n m f g).1 [a] x =
      g.1 [] (f.1 [a] x) + ((n * (i + 1)).negOnePow : ℤ) • g.1 [a] (f.1 [] x) := by
  change g.1 [] (f.1 [a] x) + g.1 [shiftSign A n a] (f.1 [] x) = _
  rw [shiftSign_apply, twistPow_apply n ha, smul_smul, ← Units.val_mul, ← Int.negOnePow_add,
    g.2.1.head_zsmul, mul_add, mul_one, add_comm n]

end Category

section DeRham

/-! The dg algebra of the differential forms on a connected manifold. -/

open Published3 Manifold

set_option maxSynthPendingDepth 3

variable {E E' : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'} {X Y : Type v} [TopologicalSpace X]
  [ChartedSpace H X] [IsManifold I ∞ X] [TopologicalSpace Y] [ChartedSpace H' Y] [IsManifold J ∞ Y]

/-- The closed functions on a connected manifold are the constant ones. -/
theorem exists_eq_smul_one [ConnectedSpace X] {y : DeRhamForms I X}
    (hy : y ∈ DeRhamForms.deg I X 0) (hd : DeRhamForms.d I X y = 0) : ∃ c : ℝ, y = c • 1 := by
  have key : ∀ θ : smoothForms I X 0, DeRhamForms.d I X (DeRhamForms.of I X 0 θ) = 0 →
      ∃ c : ℝ, DeRhamForms.of I X 0 θ = c • 1 := fun θ h => by
    have h1 : DeRhamForms.diff I X 0 θ = 0 := DeRhamForms.of_injective
      ((DeRhamForms.d_of θ).symm.trans (h.trans (map_zero _).symm))
    have h2 : extDeriv I θ.1 = 0 := congrArg Subtype.val h1
    obtain ⟨x₀⟩ : Nonempty X := inferInstance
    refine ⟨θ.1 x₀ ![], ?_⟩
    have h3 : θ = θ.1 x₀ ![] • DeRhamForms.unit I X := by
      refine Subtype.ext (funext fun x => ContinuousAlternatingMap.ext fun v => ?_)
      rw [Subsingleton.elim v ![]]
      exact (eq_of_extDeriv_eq_zero θ.2 h2 x x₀).trans (mul_one _).symm
    exact (congrArg (DeRhamForms.of I X 0) h3).trans (map_smul _ _ _)
  obtain rfl | ⟨q, θ, hq, rfl⟩ := DeRhamForms.eq_zero_or_of hy
  · exact ⟨0, (zero_smul _ _).symm⟩
  · obtain rfl : q = 0 := by omega
    exact key θ hd

/-- The differential forms on `Y` as a dg module over those on `X`, for a smooth map from `Y` to `X`
such as the inclusion of a submanifold. -/
noncomputable def formsOn (f : C^∞⟮J, Y; I, X⟯) : DGModule (deRhamAlgebra I X).obj :=
  (DGModule.self (deRhamAlgebra J Y).obj).restrictScalars (deRhamPullback f).hom

/-- The constant function `1` on `Y`. -/
theorem one_mem_formsOn (f : C^∞⟮J, Y; I, X⟯) : (1 : DeRhamForms J Y) ∈ (formsOn f).deg 0 :=
  SetLike.one_mem_graded (deRhamAlgebra J Y).obj.deg

/-- Example: the strings of degree zero from `X` to a connected submanifold `Y` are, up to
boundaries, the real multiples of the restriction of forms from `X` to `Y`. -/
theorem exists_eq_smul_add_formsOn [ConnectedSpace Y] (r : C^∞⟮J, Y; I, X⟯)
    (f : cochains (DGModule.self (deRhamAlgebra I X).obj) (formsOn r) 0)
    (hf : differential _ _ 0 f = 0) :
    ∃ (c : ℝ) (g : cochains (DGModule.self (deRhamAlgebra I X).obj) (formsOn r) (-1)), ∀ l b,
      f.1 l b = c • (multiples _ (one_mem_formsOn r)).1 l b + (differential _ _ (-1) g).1 l b := by
  refine exists_eq_smul_add (one_mem_formsOn r) (d_one (A := (deRhamAlgebra J Y).obj))
    (fun y hy hd => ?_) f hf
  obtain ⟨c, hc⟩ := exists_eq_smul_one (I := J) (X := Y) hy hd
  refine ⟨c, hc.trans ?_⟩
  change c • (1 : DeRhamForms J Y) =
    DeRhamForms.pullback r (algebraMap ℝ (DeRhamForms I X) c) * (1 : DeRhamForms J Y)
  rw [AlgHom.commutes, ← Algebra.smul_def]

/-- The restriction of forms is no boundary. -/
theorem multiples_ne_formsOn [Nonempty Y] (r : C^∞⟮J, Y; I, X⟯)
    (g : cochains (DGModule.self (deRhamAlgebra I X).obj) (formsOn r) (-1)) :
    (multiples _ (one_mem_formsOn r)).1 ≠ (differential _ _ (-1) g).1 := by
  refine multiples_ne _ (fun h => ?_) (fun y hy => ?_) g
  · have h1 : DeRhamForms.of J Y 0 (DeRhamForms.unit J Y) = 0 := h
    have h2 : DeRhamForms.unit J Y = 0 := DeRhamForms.of_injective (h1.trans (map_zero _).symm)
    obtain ⟨y⟩ : Nonempty Y := inferInstance
    exact one_ne_zero (α := ℝ) (congrArg (fun η : smoothForms J Y 0 => η.1 y ![]) h2)
  · obtain rfl | ⟨q, θ, hq, rfl⟩ := DeRhamForms.eq_zero_or_of (I := J) (M := Y) hy
    · rfl
    · omega

/-- Example: a closed cochain of degree zero of the Hochschild complex of a connected manifold has a
constant function as its value at the empty word. -/
theorem exists_eq_smul_hochschildOne [ConnectedSpace X]
    (f : hochschildCochains (deRhamAlgebra I X).obj 0) (hf : hochschildDifferential _ 0 f = 0) :
    ∃ c : ℝ, f.1 [] = c • (hochschildOne (deRhamAlgebra I X).obj).1 [] := by
  have h1 := hochschildDifferential_nil f
  rw [hf, Int.negOnePow_zero, Units.val_one, one_smul] at h1
  have h2 := mem_deg f
  rw [neg_zero] at h2
  exact exists_eq_smul_one h2 h1.symm

/-- Example: multiplication by a function on a connected manifold is a closed morphism only if the
function is constant. -/
theorem exists_eq_smul_one_of_mu_one [ConnectedSpace X] {y : DeRhamForms I X}
    (hy : y ∈ DeRhamForms.deg I X 0)
    (h : (YonedaAInfinityCategory fun _ : PUnit => DGModule.self (deRhamAlgebra I X).obj).μ
      (Quiver.Path.nil.cons (cobarArrow _ (Y := PUnit.unit) (Z := PUnit.unit) (multiples y hy))) =
        (0 : TotalHom (fun _ : PUnit => DGModule.self (deRhamAlgebra I X).obj) PUnit.unit
          PUnit.unit)) : ∃ c : ℝ, y = c • 1 :=
  exists_eq_smul_one hy ((differential_multiples_eq_zero_iff hy).1
    ((mu_one_eq_zero_iff _ _).1 h))

end DeRham

section Brane

variable {k C H : Type*} [Field k] [Ring C] [Algebra k C] [FiniteDimensional k C]
  [Ring H] [Algebra k H] [FiniteDimensional k H] {𝒞 : ℕ → Submodule k C} [GradedAlgebra 𝒞]
  {ℋ : ℕ → Submodule k H} [GradedAlgebra ℋ] (B : SubmanifoldBrane 𝒞 ℋ)

open Checks.GradedCommutativity Pushforward

/-- Property: the pushforward is the only adjoint of the pullback. -/
theorem eq_pushforward {p : H →ₗ[k] C}
    (hp : ∀ h c, B.integralX (p h * c) = B.integralY (h * B.pullback c)) : p = B.pushforward :=
  (existsUnique_adjoint B.integralX_isFrobeniusTrace B.integralY B.pullback.toLinearMap).unique hp
    B.integralX_pushforward_mul

/-- Property: the projection formula. -/
theorem pushforward_mul_pullback (h : H) (c : C) :
    B.pushforward (h * B.pullback c) = B.pushforward h * c := by
  refine sub_eq_zero.1 (eq_zero_of_mul_right B.integralX_isFrobeniusTrace fun c' => ?_)
  rw [sub_mul, map_sub, B.integralX_pushforward_mul, mul_assoc (B.pushforward h),
    B.integralX_pushforward_mul, map_mul B.pullback, mul_assoc, sub_self]

/-- Property: the pushforward raises degrees by the difference of the dimensions. -/
theorem pushforward_mem {i j : ℕ} {h : H} (hh : h ∈ ℋ i) (hj : j + B.dimY = i + B.dimX) :
    B.pushforward h ∈ 𝒞 j := by
  have h1 : ∀ {m : ℕ} {c : C}, c ∈ 𝒞 m → j + m = B.dimX → ∀ x,
      B.integralX (GradedRing.proj 𝒞 j x * c) = B.integralX (x * c) := fun {m c} hc hm x => by
    induction x using DirectSum.Decomposition.inductionOn 𝒞 with
    | zero => rw [map_zero]
    | add x y hx hy => rw [map_add, add_mul, map_add, hx, hy, add_mul, map_add]
    | @homogeneous l x =>
      rw [GradedRing.proj_apply]
      by_cases hl : l = j
      · subst hl
        rw [DirectSum.decompose_of_mem_same 𝒞 x.2]
      · rw [DirectSum.decompose_of_mem_ne 𝒞 x.2 hl, zero_mul, map_zero,
          B.integralX_eq_zero (SetLike.mul_mem_graded x.2 hc) fun h => hl (by omega)]
  have h2 : GradedRing.proj 𝒞 j (B.pushforward h) = B.pushforward h := by
    refine sub_eq_zero.1 (eq_zero_of_mul_right B.integralX_isFrobeniusTrace fun c => ?_)
    rw [sub_mul, map_sub]
    induction c using DirectSum.Decomposition.inductionOn 𝒞 with
    | zero => rw [mul_zero, mul_zero, sub_self]
    | add c c' hc hc' =>
      rw [mul_add, mul_add, map_add, map_add, add_sub_add_comm, hc, hc', add_zero]
    | @homogeneous m c =>
      by_cases hm : j + m = B.dimX
      · rw [h1 c.2 hm, sub_self]
      · rw [B.integralX_pushforward_mul, GradedRing.proj_apply, B.integralX_eq_zero
          (SetLike.mul_mem_graded (SetLike.coe_mem (DirectSum.decompose 𝒞 _ j)) c.2) hm,
          B.integralY_eq_zero (SetLike.mul_mem_graded hh (B.pullback_mem c.2)) fun h =>
            hm (by omega), sub_zero]
  exact h2 ▸ SetLike.coe_mem (DirectSum.decompose 𝒞 _ j)

/-- Property: the two maps between open and closed strings are adjoint. -/
theorem integralX_openAdjoint_mul (Ψ : B.OpenAlgebra) (c : C) :
    B.integralX (B.openAdjoint Ψ * c) = B.openTrace (Ψ * B.openInclusion c) := by
  simp [SubmanifoldBrane.openAdjoint, SubmanifoldBrane.openTrace, SubmanifoldBrane.openInclusion,
    B.integralX_pushforward_mul, Matrix.trace, Matrix.scalar_apply, Matrix.mul_diagonal,
    Finset.sum_mul]

/-- Value: the identity matrix. -/
theorem openTrace_one : B.openTrace 1 = B.openConstant * (B.rank * B.integralY 1) := by
  have h : ((B.rank : ℕ) : H) = B.rank • (1 : H) := (nsmul_one _).symm
  simp only [SubmanifoldBrane.openTrace, LinearMap.smul_apply, LinearMap.comp_apply,
    Matrix.traceLinearMap_apply, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
  rw [h, map_nsmul, nsmul_eq_mul]

/-- Property: the open strings form a Frobenius algebra. -/
theorem isFrobeniusTrace_openTrace : B.openTrace.IsFrobeniusTrace := by
  refine fun J hJ => (Submodule.eq_bot_iff J).2 fun Ψ hΨ => Matrix.ext fun i j => ?_
  refine eq_zero_of_mul_left B.integralY_isFrobeniusTrace fun h => ?_
  have h1 := hJ _ (J.mul_mem_left (Matrix.single j i h) hΨ)
  simpa [SubmanifoldBrane.openTrace, B.openConstant_isUnit.ne_zero, Matrix.trace_single_mul]
    using h1

/-- Property: the open string functional does not see the order of two factors, up to the sign of
two odd factors. -/
theorem openTrace_mul {i j : ℕ} {Φ Ψ : B.OpenAlgebra} (hΦ : ∀ a b, Φ a b ∈ ℋ i)
    (hΨ : ∀ a b, Ψ a b ∈ ℋ j) :
    B.openTrace (Φ * Ψ) = ((-1 : ℤˣ) ^ (i * j)) • B.openTrace (Ψ * Φ) := by
  have h : (Φ * Ψ).trace = ((-1 : ℤˣ) ^ (i * j)) • (Ψ * Φ).trace := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.smul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      (isGradedComm_iff ℋ).1 B.commY (hΦ b a) (hΨ a b)
  simp only [SubmanifoldBrane.openTrace, LinearMap.smul_apply, LinearMap.comp_apply,
    Matrix.traceLinearMap_apply]
  rw [h, Units.smul_def, Units.smul_def, map_zsmul, smul_comm]

/-- Counterexample: the matrices of size two, in degree zero, are not the cohomology of `X`, since
they do not commute. -/
theorem isEmpty_of_matrix_left :
    IsEmpty (SubmanifoldBrane (degreeZero k (Matrix (Fin 2) (Fin 2) k)) ℋ) := ⟨fun B => by
  have h := (isGradedComm_iff _).1 B.commX (mem_degreeZero (Matrix.single 0 1 1))
    (mem_degreeZero (Matrix.single 1 0 1))
  simpa using congrFun₂ h 0 0⟩

/-- Counterexample: nor are they the cohomology of `Y`. -/
theorem isEmpty_of_matrix_right :
    IsEmpty (SubmanifoldBrane 𝒞 (degreeZero k (Matrix (Fin 2) (Fin 2) k))) := ⟨fun B => by
  have h := (isGradedComm_iff _).1 B.commY (mem_degreeZero (Matrix.single 0 1 1))
    (mem_degreeZero (Matrix.single 1 0 1))
  simpa using congrFun₂ h 0 0⟩

end Brane

section Torus

open ExteriorAlgebra Module TorusClasses Pushforward

variable {k V W I J : Type*} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  [AddCommGroup W] [Module k W] [FiniteDimensional k W] [LinearOrder I] [Fintype I] [LinearOrder J]
  [Fintype J] (b : Basis I k V) (c : Basis J k W)

/-- Example: the brane of a linear map from a torus to another, with the map `f` on the first
cohomology, with matrices of size `N`. -/
noncomputable def torusBrane (f : V →ₗ[k] W) (N : ℕ) :
    SubmanifoldBrane (fun i : ℕ => ⋀[k]^i V) (fun i : ℕ => ⋀[k]^i W) where
  commX := isGradedComm k V
  commY := isGradedComm k W
  dimX := Fintype.card I
  dimY := Fintype.card J
  integralX := integral b
  integralY := integral c
  integralX_eq_zero := integral_eq_zero b
  integralY_eq_zero := integral_eq_zero c
  integralX_isFrobeniusTrace := isFrobeniusTrace_integral b
  integralY_isFrobeniusTrace := isFrobeniusTrace_integral c
  pullback := ExteriorAlgebra.map f
  pullback_mem {i x} hx := by
    have h : LinearMap.range (ι k (M := V)) ^ i ≤
        (LinearMap.range (ι k (M := W)) ^ i).comap (ExteriorAlgebra.map f).toLinearMap := by
      rw [← Submodule.map_le_iff_le_comap, Submodule.map_pow]
      refine pow_le_pow_left' ?_ i
      rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
      exact ⟨f v, (map_apply_ι f v).symm⟩
    exact h hx
  pushforward := (existsUnique_adjoint (isFrobeniusTrace_integral b) (integral c)
    (ExteriorAlgebra.map f).toLinearMap).choose
  integralX_pushforward_mul := (existsUnique_adjoint (isFrobeniusTrace_integral b) (integral c)
    (ExteriorAlgebra.map f).toLinearMap).choose_spec.1
  rank := N
  openConstant := 1
  openConstant_isUnit := isUnit_one

/-- Value: the integral over the torus of a product of two classes of degree one. -/
theorem integral_mul (v w : Fin 2 → k) :
    integral (Pi.basisFun k (Fin 2)) (ι k v * ι k w) = v 0 * w 1 - v 1 * w 0 := by
  have h : ι k v * ι k w = ιMulti k 2 ![v, w] := by simp [ιMulti_apply]
  rw [h, integral_ιMulti, Pi.basisFun_det_apply, Matrix.det_fin_two]
  simp [mul_comm]

/-- Value: for a circle in a torus, the pushforward of `1` is the class dual to the circle. -/
theorem pushforward_one (N : ℕ) : (torusBrane (Pi.basisFun k (Fin 2)) (Basis.singleton (Fin 1) k)
    (LinearMap.proj 0) N).pushforward 1 = -ι k (Pi.single 1 1) := by
  set B := torusBrane (Pi.basisFun k (Fin 2)) (Basis.singleton (Fin 1) k) (LinearMap.proj 0) N
  have h1 : ι k (Pi.single 1 1 : Fin 2 → k) ∈ ⋀[k]^1 (Fin 2 → k) := by
    rw [exteriorPower, pow_one]
    exact LinearMap.mem_range_self _ _
  refine eq_neg_of_add_eq_zero_left (eq_zero_of_mul_right B.integralX_isFrobeniusTrace fun c => ?_)
  rw [add_mul, map_add, B.integralX_pushforward_mul, one_mul]
  induction c using DirectSum.Decomposition.inductionOn fun i => ⋀[k]^i (Fin 2 → k) with
  | zero => simp
  | add c c' hc hc' => rw [map_add, map_add, mul_add, map_add, add_add_add_comm, hc, hc', add_zero]
  | @homogeneous m c =>
    by_cases hm : m = 1
    · subst hm
      obtain ⟨v, hv⟩ : (c : ExteriorAlgebra k (Fin 2 → k)) ∈ LinearMap.range (ι k) := by
        rw [← pow_one (LinearMap.range (ι k))]
        exact c.2
      have h2 : B.integralX (ι k (Pi.single 1 1) * ι k v) = -v 0 :=
        (integral_mul _ v).trans (by simp)
      have h3 : B.integralY (B.pullback (ι k v)) = v 0 := by
        have h4 : B.pullback (ι k v) = ιMulti k 1 ![v 0] :=
          (map_apply_ι _ v).trans (by simp [ιMulti_apply])
        rw [h4]
        refine (integral_ιMulti (Basis.singleton (Fin 1) k) _).trans ?_
        simp [Basis.det_apply, Basis.toMatrix_apply]
      rw [← hv, h2, h3, add_neg_cancel]
    · rw [B.integralX_eq_zero (SetLike.mul_mem_graded h1 c.2) fun h => hm (by
        have h : 1 + m = 2 := h
        omega), B.integralY_eq_zero (B.pullback_mem c.2) hm, add_zero]

/-- The cohomology of a torus is not commutative. -/
theorem mul_ne_mul : ι ℂ (Pi.single 0 1 : Fin 2 → ℂ) * ι ℂ (Pi.single 1 1) ≠
    ι ℂ (Pi.single 1 1) * ι ℂ (Pi.single 0 1) := fun h => by
  have h1 := congrArg (integral (Pi.basisFun ℂ (Fin 2))) h
  rw [integral_mul, integral_mul] at h1
  norm_num at h1

/-- Counterexample: the coefficient of `1` is not an integral over a torus. -/
theorem integralX_ne {H : Type*} [Ring H] [Algebra k H] [FiniteDimensional k H] [Nontrivial V]
    {ℋ : ℕ → Submodule k H} [GradedAlgebra ℋ] (B : SubmanifoldBrane (fun i : ℕ => ⋀[k]^i V) ℋ) :
    B.integralX ≠ algebraMapInv.toLinearMap := fun h => by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  refine hv ((ι_eq_zero_iff v).1 (eq_zero_of_mul_left B.integralX_isFrobeniusTrace fun x => ?_))
  rw [h]
  change algebraMapInv (x * ι k v) = 0
  rw [map_mul, algebraMapInv, lift_ι_apply]
  exact mul_zero _

end Torus

end ComplementaryLemmas.NonCompactSanity

section NonCompact

open CategoryTheory MonoidalCategory ClosedOrientedManifold

universe u v

variable {n : ℕ} {Y₀ Y₁ : ClosedOrientedManifold.{u} n}

/-- The empty cobordism has positive boundary. -/
theorem ClosedOrientedManifold.Cobordism.isPositiveBoundary_of_isEmpty (W : Cobordism Y₀ Y₁)
    [IsEmpty W.W] : W.IsPositiveBoundary :=
  fun w => isEmptyElim w

/-- A non-empty cobordism to the empty manifold does not have positive boundary. -/
theorem ClosedOrientedManifold.Cobordism.not_isPositiveBoundary_of_isEmpty (W : Cobordism Y₀ Y₁)
    [IsEmpty Y₁] [Nonempty W.W] : ¬ W.IsPositiveBoundary := fun h =>
  let ⟨y, _⟩ := h (Classical.arbitrary W.W)
  isEmptyElim y

variable {C : OrientedBordismCategory.{u} n} {K : Type v} [Field K] {S : DisjointUnionMonoidal C}

/-- Any empty cobordism, between any objects of any realisation `S`, is admissible for a
non-compact theory: its class lies in `S.positiveBoundary`. -/
theorem ClosedOrientedManifold.DisjointUnionMonoidal.positiveBoundary_of_isEmpty
    (S : DisjointUnionMonoidal C) {Y Y' : S.Cob} (W : Cobordism Y Y') [IsEmpty W.W] :
    S.positiveBoundary W.toClass :=
  ⟨W, rfl, Cobordism.isPositiveBoundary_of_isEmpty W⟩

/-- The state space of the empty manifold is one-dimensional: `ε : K ⟶ Z(∅)` is an isomorphism. -/
theorem NonCompactTQFT.finrank_obj_tensorUnit (Z : NonCompactTQFT K S) :
    Module.finrank K (Z.obj (𝟙_ S.Cob)) = 1 := by
  have := Z.isIso_ε
  exact (asIso Z.ε).toLinearEquiv.finrank_eq.symm.trans (Module.finrank_self K)

/-- Every TQFT restricts to a non-compact theory with the same state spaces and maps. -/
theorem TQFT.exists_nonCompactTQFT (Z : TQFT K S) :
    ∃ Z' : NonCompactTQFT K S, Z'.obj = Z.toFunctor.obj ∧
      ∀ {Y Y' : S.Cob} (f : Y ⟶ Y') h, HEq (Z'.map f h) (Z.toFunctor.map f) :=
  ⟨{ obj := Z.toFunctor.obj
     map := fun f _ => Z.toFunctor.map f
     map_id := fun Y _ => Z.toFunctor.map_id Y
     map_comp := fun f g _ _ _ => Z.toFunctor.map_comp f g
     ε := Functor.LaxMonoidal.ε Z.toFunctor
     μ := Functor.LaxMonoidal.μ Z.toFunctor
     isIso_ε := (Functor.Monoidal.εIso Z.toFunctor).isIso_hom
     isIso_μ := fun Y Y' => (Functor.Monoidal.μIso Z.toFunctor Y Y').isIso_hom
     μ_natural := fun f g _ _ _ => Functor.LaxMonoidal.μ_natural Z.toFunctor f g
     associativity := fun X Y Z' _ => Functor.LaxMonoidal.associativity Z.toFunctor X Y Z'
     left_unitality := fun X _ => Functor.LaxMonoidal.left_unitality Z.toFunctor X
     right_unitality := fun X _ => Functor.LaxMonoidal.right_unitality Z.toFunctor X
     map_twist := fun Y Y' W hW _ x y => Z.map_twist Y Y' W hW x y }, rfl, fun _ _ => HEq.rfl⟩

end NonCompact
