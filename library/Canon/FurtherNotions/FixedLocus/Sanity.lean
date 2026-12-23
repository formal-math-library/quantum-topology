/-
Tests for the integrals over the loci of torus-fixed stable maps.
-/
import Canon.Lemmas.GromovWitten.ELSV.Geometry
import Canon.Lemmas.GromovWitten.EllipticPsi.PsiNumber
import Canon.Lemmas.FurtherNotions.FixedLocus.Hurwitz
import Canon.Lemmas.FurtherNotions.FixedLocus.Vertex
import Canon.FurtherNotions.CoverClass.Sanity

/-!
# Tests for the integrals over fixed loci

Sums over all fixed loci are Gromov–Witten invariants, whatever the weights of the torus:
* a line with the normal bundle `O(-1) ⊕ O(-1)` counts `1`, its double covers count `1/8`, and in
  genus one it counts `1/12` (`integral_line`, `integral_double_covers`, `integral_line_genus_one`);
* one line in the plane joins two points, the lines through one point count `1` with `ψ` there, and
  one curve of bidegree `(1, 1)` on the quadric `ℙ¹ × ℙ¹` joins three points
  (`integral_line_in_plane`, `integral_lines_through_point`, `integral_curve_in_quadric`);
* the dilaton equation (`integral_line_dilaton`);
* the covers of the line with given simple branch points, in every genus and degree
  (`integral_covers`);
* constant maps of the sphere and of elliptic curves (`integral_constant_sphere`,
  `integral_constant_elliptic`), and none where no curve is stable (`integral_constant_unstable`).

The formula of Faber and Pandharipande for the maps of degree one to the projective line is
`integral_degree_one`.  For a curve with discs the factor of the vertex in the formula of Li, Liu,
Liu and Zhou is `integral_discs`, and their formal integrals over `M̄_{0,1}` and `M̄_{0,2}` are
`integral_formal`.  The numbering of the vertices does not matter (`integral_comp_perm`), nor does
the end of a line at which one begins (`integral_reverse`).
-/

noncomputable section

open Finset GromovWitten StableNodalCurve StableMappingClass.Moduli StableMappingClass.Recon
open FurtherTheory hiding hodgeClass isPureDegree_hodgeClass
open FurtherNotions.CoverClass.Sanity

namespace FurtherNotions.FixedLocus.Sanity

variable {r : ℕ} (w : Fin r → ℂ) (x y : ℂ)

/-! ### One vertex -/

/-- A point that is neither a node nor marked. -/
theorem integral_vertexClass_free :
    DeligneMumford.integral 0 _ (vertexClass 0 w [x] []).1 = x :=
  (integral_vertexClass_point w (List.cons_ne_nil _ _) (by simp)).trans (by simp)

/-- A marked point. -/
theorem integral_vertexClass_mark (k : ℕ) :
    DeligneMumford.integral 0 _ (vertexClass 0 w [x] [k]).1 = (-x) ^ k :=
  (integral_vertexClass_point w (List.cons_ne_nil _ _) (by simp)).trans (by simp)

/-- A node of two components. -/
theorem integral_vertexClass_node :
    DeligneMumford.integral 0 _ (vertexClass 0 w [x, y] []).1 = (∏ t, w t) / (x + y) :=
  (integral_vertexClass_point w (List.cons_ne_nil _ _) (by simp)).trans
    (by simp [div_eq_mul_inv])

/-- The Euler class of the dual Hodge bundle in its Chern classes. -/
theorem dualHodgeClass_eq_sum (g n : ℕ) (u : ℂ) : dualHodgeClass g n u =
    ∑ j ∈ range (g + 1), ((-1) ^ j * u ^ (g - j)) • hodgeClass g n j := by
  rw [dualHodgeClass_eq, dualHodgePolynomial, map_sum]
  exact sum_congr rfl fun j _ => by
    rw [map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, Algebra.smul_def]

/-- **A vertex that is a contracted curve** is an integral over the space of stable curves. -/
theorem integral_vertexClass_curve (g : ℕ) (z : List ℂ) (a : List ℕ)
    (h : 2 < 2 * g + z.length + a.length) {n : ℕ} (hn : z.length + a.length = n) :
    DeligneMumford.integral g _ (vertexClass g w z a).1 = DeligneMumford.integral g n
      (algebraMap ℂ (evenRing (Moduli g n)) ((∏ t, w t) ^ (z.length - 1 : ℤ)) *
        (∏ t, dualHodgeClass g n (w t)) *
        (∏ j : Fin z.length, Ring.inverse (algebraMap ℂ (evenRing (Moduli g n)) z[j] -
          cotangentClass ⟨j, by omega⟩)) *
          ∏ j : Fin a.length, cotangentClass ⟨z.length + j, by omega⟩ ^ a[j] :
        evenRing (Moduli g n)).1 := by
  have hN : numPoints g z.length a.length = n := by
    rw [numPoints]
    split_ifs <;> omega
  subst hN
  rw [vertexClass, mapClass, curveClass, if_pos h]
  simp only [markClass, if_pos h]
  exact congrArg (fun c : vertexRing g z a => DeligneMumford.integral g _ c.1)
    (congrArg₂ _ (congrArg _ (prod_congr rfl fun j _ => by rw [psi, dif_pos]))
      (prod_congr rfl fun j _ => by rw [psi, dif_pos]))

/-- A contracted curve with one node. -/
theorem integral_vertexClass_one_node {g : ℕ} (hg : g ≠ 0) :
    DeligneMumford.integral g _ (vertexClass g w [x] []).1 =
      DeligneMumford.integral g 1 ((∏ t, dualHodgeClass g 1 (w t)) *
        Ring.inverse (algebraMap ℂ _ x - cotangentClass 0) : evenRing (Moduli g 1)).1 := by
  have h : 2 < 2 * g + [x].length + [].length (α := ℕ) := by
    rw [List.length_singleton, List.length_nil]
    omega
  have e {R : Type 1} [CommRing R] [Algebra ℂ R] (p : ℂ) (D : R) (I : Fin 1 → R) (M : Fin 0 → R) :
      algebraMap ℂ R (p ^ ((1 : ℕ) - 1 : ℤ)) * D * (∏ j, I j) * ∏ j, M j = D * I 0 := by
    simp
  exact (integral_vertexClass_curve w g [x] [] h (n := 1) rfl).trans
    (congrArg (fun c : evenRing (Moduli g 1) => DeligneMumford.integral g 1 c.1) (e _ _ _ _))

/-! ### The locus -/

/-- The ends of a cover: it joins `p` and `q`, each a vertex with a direction. -/
def join {V : ℕ} (p q : Fin V × Fin r) (s : Bool) : Fin V × Fin r :=
  bif s then q else p

/-- The integral over a fixed locus where the tangent lines at the vertices have the weights `z`. -/
theorem integral_eq {V E : ℕ} (g : Fin V → ℕ) {w : Fin V → Fin r → ℂ}
    {ends : Fin E → Bool → Fin V × Fin r} (l : Fin E → Fin r → ℤ) {d : Fin E → ℕ}
    (a : Fin V → List ℕ) {x z : Fin V → List ℂ} (h : ∀ i, branches w ends d x i = z i) :
    integral g w ends l d a x =
      (∏ e, coverClass (w (ends e false).1 (ends e false).2) (w (ends e false).1) (l e) (d e)) *
        (∏ i, DeligneMumford.integral (g i) _ (vertexClass (g i) (w i) (z i) (a i)).1) /
          ∏ e, (d e : ℂ) := by
  obtain rfl : branches w ends d x = z := funext h
  exact integral_eq_prod_integral ..

/-- No cover and one vertex. -/
theorem integral_one_vertex (g : ℕ) (a : List ℕ) (x : Fin 1 → List ℂ) :
    integral ![g] ![w] ![] ![] ![] ![a] x =
      DeligneMumford.integral g _ (vertexClass g w (x 0) a).1 := by
  rw [integral_eq _ _ _ (z := x) fun i => List.append_nil _, Fin.prod_univ_one, univ_eq_empty,
    prod_empty, prod_empty, one_mul, div_one]
  rfl

/-- A cover of degree `d` of a line that has the directions `t` and `t'` at its ends. -/
theorem integral_one_cover (g g' : ℕ) (w' : Fin r → ℂ) (t t' : Fin r) (l : Fin r → ℤ) (d : ℕ)
    (a a' : List ℕ) :
    integral ![g, g'] ![w, w'] ![join (0, t) (1, t')] ![l] ![d] ![a, a'] =
      coverClass (w t) w l d *
        (DeligneMumford.integral g _ (vertexClass g w [w t / d] a).1 *
          DeligneMumford.integral g' _ (vertexClass g' w' [w' t' / d] a').1) / d := by
  rw [integral_eq _ _ _ (z := ![[w t / d], [w' t' / d]]) fun i => by fin_cases i <;> rfl,
    Fin.prod_univ_two, Fin.prod_univ_one, Fin.prod_univ_one]
  rfl

/-- **One may begin at either end of a line.** -/
theorem integral_reverse (g g' : ℕ) {w w' : Fin r → ℂ} {t : Fin r} {l : Fin r → ℤ} (hl : l t = 2)
    (h : ∀ i, w' i = w i - l i * w t) {d : ℕ} (hd : d ≠ 0) (a a' : List ℕ) :
    integral ![g', g] ![w', w] ![join (0, t) (1, t)] ![l] ![d] ![a', a] =
      integral ![g, g'] ![w, w'] ![join (0, t) (1, t)] ![l] ![d] ![a, a'] := by
  have hc := coverClass_reverse (w t) w l (Nat.cast_ne_zero.2 hd)
  have ht : w' t = -w t := by
    rw [h, hl]
    push_cast
    ring
  rw [← funext h, ← ht] at hc
  rw [integral_one_cover, integral_one_cover, hc,
    mul_comm (DeligneMumford.integral g' _ (vertexClass g' w' [w' t / d] a').1)]

/-- **The numbering of the vertices** does not matter. -/
theorem integral_comp_perm {V E : ℕ} (σ : Equiv.Perm (Fin V)) (g : Fin V → ℕ)
    (w : Fin V → Fin r → ℂ) (ends : Fin E → Bool → Fin V × Fin r) (l : Fin E → Fin r → ℤ)
    (d : Fin E → ℕ) (a : Fin V → List ℕ) (x : Fin V → List ℂ) :
    integral (g ∘ σ) (w ∘ σ) (fun e s => (σ.symm (ends e s).1, (ends e s).2)) l d (a ∘ σ) (x ∘ σ) =
      integral g w ends l d a x := by
  rw [integral_eq _ _ _ (z := branches w ends d x ∘ σ) fun i => ?_, integral_eq_prod_integral]
  · simp only [Function.comp_apply, Equiv.apply_symm_apply]
    exact congrArg (fun y => _ * y / _) (Equiv.prod_comp σ fun i =>
      DeligneMumford.integral (g i) _ (vertexClass (g i) (w i) (branches w ends d x i) (a i)).1)
  · simp only [branches, Function.comp_apply, Equiv.symm_apply_eq]

/-! ### Lines with the normal bundle `O(-1) ⊕ O(-1)` -/

/-- The tangent weights at one end of such a line, for a torus that preserves the volume form.  At
the other end they are `lineWeights (-t) (b + t)`. -/
def lineWeights (t b : ℂ) : Fin 3 → ℂ :=
  ![t, b, -t - b]

section Line

variable {t : ℂ} (ht : t ≠ 0) (b : ℂ)
include ht

/-- An isomorphism to the line. -/
theorem integral_isomorphism (g g' : ℕ) (a a' : List ℕ) :
    integral ![g, g'] ![lineWeights t b, lineWeights (-t) (b + t)] ![join (0, 0) (1, 0)]
      ![![2, -1, -1]] ![1] ![a, a'] = -(t ^ 2)⁻¹ *
        (DeligneMumford.integral g _ (vertexClass g (lineWeights t b) [t] a).1 *
          DeligneMumford.integral g' _ (vertexClass g' (lineWeights (-t) (b + t)) [-t] a').1) := by
  have hc := coverClass_conifold ht b (-t - b) one_ne_zero
  have h (u v : ℂ) : lineWeights u v 0 / (1 : ℕ) = u := by simp [lineWeights]
  rw [integral_one_cover, h, h]
  refine (congrArg (fun c => c * _ / _) hc).trans ?_
  simp

/-- **A rigid line counts once.** -/
theorem integral_line :
    integral ![0, 0] ![lineWeights t b, lineWeights (-t) (b + t)] ![join (0, 0) (1, 0)]
      ![![2, -1, -1]] ![1] ![[], []] = 1 := by
  rw [integral_isomorphism ht, integral_vertexClass_free, integral_vertexClass_free]
  field_simp

/-- Two covers of degree one. -/
theorem integral_two_covers {w w' w'' : Fin 3 → ℂ} {ends : Fin 2 → Bool → Fin 3 × Fin 3}
    {z z' z'' : List ℂ} (h : ∀ j, ![w, w', w''] (ends j false).1 = lineWeights t b ∧
      (ends j false).2 = 0)
    (hz : ∀ i, branches ![w, w', w''] ends ![1, 1] (fun _ => []) i = ![z, z', z''] i) :
    integral ![0, 0, 0] ![w, w', w''] ends (fun _ => ![2, -1, -1]) ![1, 1] ![[], [], []] =
      (t ^ 4)⁻¹ * (DeligneMumford.integral 0 _ (vertexClass 0 w z []).1 *
        DeligneMumford.integral 0 _ (vertexClass 0 w' z' []).1 *
          DeligneMumford.integral 0 _ (vertexClass 0 w'' z'' []).1) := by
  have hc : coverClass (lineWeights t b 0) (lineWeights t b) ![2, -1, -1] 1 = _ :=
    coverClass_conifold ht b (-t - b) one_ne_zero
  rw [integral_eq _ _ _ hz, Fin.prod_univ_two, Fin.prod_univ_two, Fin.prod_univ_three, (h 0).1,
    (h 0).2, (h 1).1, (h 1).2]
  refine (congrArg (fun c => c * c * _ / _) hc).trans ?_
  simp
  field_simp
  rfl

/-- **Its double covers count `1/8`.**  Those that are fixed are ramified over the two fixed points,
or consist of two copies of the line that meet in one of these and can be exchanged. -/
theorem integral_double_covers {w w' : Fin 3 → ℂ} (h : w = lineWeights t b)
    (h' : w' = lineWeights (-t) (b + t)) :
    integral ![0, 0] ![w, w'] ![join (0, 0) (1, 0)] ![![2, -1, -1]] ![2] ![[], []] +
      integral ![0, 0, 0] ![w, w', w'] ![join (0, 0) (1, 0), join (0, 0) (2, 0)]
        (fun _ => ![2, -1, -1]) ![1, 1] ![[], [], []] / 2 +
      integral ![0, 0, 0] ![w, w, w'] ![join (0, 0) (2, 0), join (1, 0) (2, 0)]
        (fun _ => ![2, -1, -1]) ![1, 1] ![[], [], []] / 2 = 1 / 8 := by
  subst h h'
  have hc : coverClass (lineWeights t b 0) (lineWeights t b) ![2, -1, -1] 2 = _ :=
    coverClass_conifold ht b (-t - b) two_ne_zero
  have hw (u v : ℂ) : ∏ i, lineWeights u v i = u * v * (-u - v) := Fin.prod_univ_three _
  rw [integral_one_cover, hc, integral_two_covers ht b
      (z := [t / (1 : ℕ), t / (1 : ℕ)]) (z' := [-t / (1 : ℕ)]) (z'' := [-t / (1 : ℕ)])
      (fun j => by fin_cases j <;> exact ⟨rfl, rfl⟩) fun i => by fin_cases i <;> rfl,
    integral_two_covers ht b
      (z := [t / (1 : ℕ)]) (z' := [t / (1 : ℕ)]) (z'' := [-t / (1 : ℕ), -t / (1 : ℕ)])
      (fun j => by fin_cases j <;> exact ⟨rfl, rfl⟩) fun i => by fin_cases i <;> rfl]
  simp only [integral_vertexClass_free, integral_vertexClass_node, hw]
  simp [lineWeights, show Ico 1 2 = {1} from rfl]
  field_simp
  ring

/-- **The dilaton equation** for a rigid line: with `ψ` at one marked point it counts `-2`. -/
theorem integral_line_dilaton :
    integral ![0, 0] ![lineWeights t b, lineWeights (-t) (b + t)] ![join (0, 0) (1, 0)]
        ![![2, -1, -1]] ![1] ![[1], []] +
      integral ![0, 0] ![lineWeights t b, lineWeights (-t) (b + t)] ![join (0, 0) (1, 0)]
        ![![2, -1, -1]] ![1] ![[], [1]] = -2 := by
  rw [integral_isomorphism ht, integral_isomorphism ht, integral_vertexClass_mark,
    integral_vertexClass_mark, integral_vertexClass_free, integral_vertexClass_free]
  field_simp
  norm_num

end Line

/-! ### Genus one -/

/-- Products of two classes of degree two vanish on the space of elliptic curves. -/
theorem mul_eq_zero_of_isPureDegree {c c' : evenRing (Moduli 1 1)} (h : IsPureDegree 2 c.1)
    (h' : IsPureDegree 2 c'.1) : c * c' = 0 := by
  obtain ⟨x, hx⟩ := h.mul h'
  refine Subtype.ext (hx.trans ?_)
  rw [DeligneMumford.eq_zero_of_degree_lt (by norm_num) x]
  exact map_zero _

theorem isPureDegree_hodgeClass_one : IsPureDegree 2 (hodgeClass 1 1 1).1 :=
  isPureDegree_hodgeClass (by norm_num) 1

theorem isPureDegree_cotangentClass : IsPureDegree 2 (cotangentClass (g := 1) (0 : Fin 1)).1 :=
  DeligneMumford.exists_of_two_eq_psi 0

theorem dualHodgeClass_one (u : ℂ) :
    dualHodgeClass 1 1 u = algebraMap ℂ _ u - hodgeClass 1 1 1 := by
  rw [dualHodgeClass_eq_sum]
  simp [sum_range_succ, hodgeClass_zero (g := 1) (n := 1) (by norm_num),
    Algebra.algebraMap_eq_smul_one, sub_eq_add_neg]

/-- The integrals of `1`, `ψ` and `λ₁`. -/
theorem integral_elliptic (u v w : ℂ) : DeligneMumford.integral 1 1
    (algebraMap ℂ (evenRing (Moduli 1 1)) u + v • cotangentClass 0 - w • hodgeClass 1 1 1).1 =
      (v - w) / 24 := by
  have h : DeligneMumford.integral 1 1 (hodgeClass 1 1 1).1 = 1 / 24 :=
    integral_lambda_one_one DeligneMumford.isDeligneMumford_data isHodgeFamily_hodgeClass
      satisfiesElsv_hodgeClass
  have h' : DeligneMumford.integral 1 1 (cotangentClass (g := 1) (0 : Fin 1)).1 = 1 / 24 := by
    have := integral_psiClass_of_isDeligneMumford DeligneMumford.isDeligneMumford_data
    rw [DeligneMumford.psiClass_data] at this
    exact this
  have h0 : DeligneMumford.integral 1 1 1 = 0 := by
    obtain ⟨c, hc⟩ := isPureDegree_one (X := Moduli 1 1)
    rw [hc]
    exact (DeligneMumford.existsUnique_integral 1 1).choose_spec.1.1 0 c (by norm_num)
  rw [Algebra.algebraMap_eq_smul_one]
  change DeligneMumford.integral 1 1 (u • 1 + v • (cotangentClass (g := 1) (0 : Fin 1)).1 -
    w • (hodgeClass 1 1 1).1) = _
  rw [map_sub, map_add, map_smul, map_smul, map_smul, h, h', h0]
  simp only [smul_eq_mul]
  ring

section Algebra

variable {R : Type*} [CommRing R] [Algebra ℂ R] {l p : R}

/-- The product of the Euler classes. -/
theorem prod_sub (hl : l * l = 0) {r : ℕ} {u : Fin r → ℂ} (hu : ∀ i, u i ≠ 0) :
    ∏ i, (algebraMap ℂ R (u i) - l) = (∏ i, u i) • (1 - (∑ i, (u i)⁻¹) • l) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have e : algebraMap ℂ R (u 0) * algebraMap ℂ R (u 0)⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ (hu 0), map_one]
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_succ, ih fun i => hu i.succ]
    simp only [Algebra.smul_def, map_mul, map_add]
    linear_combination (algebraMap ℂ R (∏ i : Fin r, u i.succ) *
      algebraMap ℂ R (∑ i : Fin r, (u i.succ)⁻¹)) * hl +
        algebraMap ℂ R (∏ i : Fin r, u i.succ) * l * e

/-- The class of a contracted curve of genus one with one node. -/
theorem prod_sub_mul_inverse (hll : l * l = 0) (hlp : l * p = 0) (hpp : p * p = 0) {r : ℕ}
    {u : Fin r → ℂ} (hu : ∀ i, u i ≠ 0) {x : ℂ} (hx : x ≠ 0) :
    (∏ i, (algebraMap ℂ R (u i) - l)) * Ring.inverse (algebraMap ℂ R x - p) =
      algebraMap ℂ R ((∏ i, u i) / x) + ((∏ i, u i) / x ^ 2) • p -
        ((∏ i, u i) * (∑ i, (u i)⁻¹) / x) • l := by
  rw [prod_sub hll hu, inverse_algebraMap_sub (N := 2) (by rw [sq, hpp]) hx]
  simp only [sum_range_succ, sum_range_zero, div_eq_mul_inv, ← inv_pow, Algebra.smul_def, map_mul,
    map_pow]
  linear_combination -(algebraMap ℂ R (∏ i, u i) * algebraMap ℂ R (∑ i, (u i)⁻¹) *
    algebraMap ℂ R x⁻¹ ^ 2) * hlp

end Algebra

/-- A contracted elliptic curve with one node. -/
theorem integral_vertexClass_elliptic (hw : ∀ t, w t ≠ 0) {x : ℂ} (hx : x ≠ 0) :
    DeligneMumford.integral 1 _ (vertexClass 1 w [x] []).1 =
      (∏ t, w t) * (1 / x ^ 2 - (∑ t, (w t)⁻¹) / x) / 24 := by
  have h : (∏ t, dualHodgeClass 1 1 (w t)) *
      Ring.inverse (algebraMap ℂ (evenRing (Moduli 1 1)) x - cotangentClass 0) =
        algebraMap ℂ (evenRing (Moduli 1 1)) ((∏ i, w i) / x) +
          ((∏ i, w i) / x ^ 2) • cotangentClass 0 -
            ((∏ i, w i) * (∑ i, (w i)⁻¹) / x) • hodgeClass 1 1 1 := by
    rw [prod_congr rfl fun t _ => dualHodgeClass_one (w t)]
    exact prod_sub_mul_inverse
      (mul_eq_zero_of_isPureDegree isPureDegree_hodgeClass_one isPureDegree_hodgeClass_one)
      (mul_eq_zero_of_isPureDegree isPureDegree_hodgeClass_one isPureDegree_cotangentClass)
      (mul_eq_zero_of_isPureDegree isPureDegree_cotangentClass isPureDegree_cotangentClass) hw hx
  rw [integral_vertexClass_one_node w x Nat.one_ne_zero, h, integral_elliptic]
  ring

/-- **In genus one a rigid line counts `1/12`.** -/
theorem integral_line_genus_one {t b : ℂ} (ht : t ≠ 0) (hb : b ≠ 0) (hbt : b + t ≠ 0) :
    integral ![1, 0] ![lineWeights t b, lineWeights (-t) (b + t)] ![join (0, 0) (1, 0)]
        ![![2, -1, -1]] ![1] ![[], []] +
      integral ![0, 1] ![lineWeights t b, lineWeights (-t) (b + t)] ![join (0, 0) (1, 0)]
        ![![2, -1, -1]] ![1] ![[], []] = 1 / 12 := by
  have hw {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0) (huv : v + u ≠ 0) : ∀ i, lineWeights u v i ≠ 0 := by
    have : -u - v ≠ 0 := fun h => huv (by linear_combination -h)
    simp [Fin.forall_fin_succ, lineWeights, hu, hv, this]
  rw [integral_isomorphism ht, integral_isomorphism ht, integral_vertexClass_free,
    integral_vertexClass_free, integral_vertexClass_elliptic _ (hw ht hb hbt) ht,
    integral_vertexClass_elliptic _ (hw (neg_ne_zero.2 ht) hbt (by simpa)) (neg_ne_zero.2 ht)]
  have hbt' : -t - b ≠ 0 := fun h => hbt (by linear_combination -h)
  simp [lineWeights, Fin.prod_univ_three, Fin.sum_univ_three]
  field_simp
  ring

/-! ### Maps of degree one to the projective line -/

/-- The integral of `H(k) / (1 + k ψ)` over `M̄_{g,1}` for `H(k) = ∑ kⁱ λ_(g-i)`, where `M̄_{0,1}`
is a point. -/
def lineFactor (k : ℂ) : ℕ → ℂ
  | 0 => 1
  | g + 1 => DeligneMumford.integral (g + 1) 1
      ((∑ i ∈ range (g + 2), k ^ i • hodgeClass (g + 1) 1 (g + 1 - i)) *
        Ring.inverse (1 + k • cotangentClass 0)).1

/-- The vertex at a fixed point of the projective line. -/
theorem integral_vertexClass_line {x : ℂ} (hx : x ^ 2 = 1) (g : ℕ) :
    DeligneMumford.integral g _ (vertexClass g ![x] [x] []).1 =
      x * (-1) ^ g * lineFactor (-x) g := by
  obtain _ | g := g
  · rw [integral_vertexClass_free, lineFactor, pow_zero, mul_one, mul_one]
  have hx0 : x ≠ 0 := fun h => by norm_num [h] at hx
  have h1 : dualHodgeClass (g + 1) 1 x = (-1 : ℂ) ^ (g + 1) •
      ∑ i ∈ range (g + 2), (-x) ^ i • hodgeClass (g + 1) 1 (g + 1 - i) := by
    rw [dualHodgeClass_eq_sum, ← sum_range_reflect, smul_sum]
    refine sum_congr rfl fun i hi => ?_
    have hi : i ≤ g + 1 := Nat.lt_succ_iff.1 (mem_range.1 hi)
    rw [show g + 1 + 1 - 1 - i = g + 1 - i by omega, Nat.sub_sub_self hi, smul_smul, neg_pow x i,
      ← mul_assoc, ← pow_add]
    congr 2
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hi
    rw [hj, Nat.add_sub_cancel_left, show i + j + i = j + 2 * i by omega, pow_add, pow_mul]
    norm_num
  have h2 : Ring.inverse (algebraMap ℂ (evenRing (Moduli (g + 1) 1)) x - cotangentClass 0) =
      x • Ring.inverse (1 + (-x) • cotangentClass 0) := by
    have e : algebraMap ℂ (evenRing (Moduli (g + 1) 1)) x - cotangentClass 0 =
        (1 + (-x) • cotangentClass 0) * algebraMap ℂ _ x := by
      rw [add_mul, one_mul, smul_mul_assoc, mul_comm (cotangentClass 0), ← Algebra.smul_def,
        smul_smul, neg_mul, ← sq, hx, neg_one_smul, sub_eq_add_neg]
    have hX : algebraMap ℂ (evenRing (Moduli (g + 1) 1)) x * algebraMap ℂ _ x = 1 := by
      rw [← map_mul, ← sq, hx, map_one]
    have h : Ring.inverse (algebraMap ℂ (evenRing (Moduli (g + 1) 1)) x) = algebraMap ℂ _ x :=
      Ring.inverse_unit (Units.mkOfMulEqOne _ _ hX)
    rw [e, Ring.mul_inverse_rev, h, ← Algebra.smul_def]
  refine (integral_vertexClass_one_node ![x] x (Nat.add_one_ne_zero g)).trans ?_
  rw [Fin.prod_univ_one, Matrix.cons_val_zero, h1, h2, smul_mul_smul_comm, lineFactor,
    mul_comm x]
  exact map_smul (DeligneMumford.integral (g + 1) 1) _ _

theorem coverClass_line {t : ℂ} (ht : t ≠ 0) {d : ℕ} (hd : d ≠ 0) : coverClass t ![t] ![2] d =
    (-1) ^ d * (d : ℂ) ^ (2 * d) / ((d.factorial : ℂ) ^ 2 * t ^ (2 * d)) := by
  have h := coverClass_projectiveSpace ht ![] hd fun i => i.elim0
  rw [show (Fin.cons 2 fun _ => 1 : Fin 1 → ℤ) = ![2] from funext fun i => by fin_cases i; rfl] at h
  exact h.trans (mul_one _)

/-- **The covers of degree `d` of the projective line** that are ramified over the two fixed points
have `d` automorphisms. -/
theorem integral_cover {t : ℂ} (ht : t ≠ 0) {d : ℕ} (hd : d ≠ 0) :
    integral ![0, 0] ![![t], ![-t]] ![join (0, 0) (1, 0)] ![![2]] ![d] ![[], []] =
      (-1) ^ d * (d : ℂ) ^ (2 * d) / ((d.factorial : ℂ) ^ 2 * t ^ (2 * d)) *
        (t / d * (-t / d)) / d := by
  rw [integral_one_cover, integral_vertexClass_free, integral_vertexClass_free,
    ← coverClass_line ht hd]
  rfl

/-- **The integral over the maps of degree one** from the page: a pair of contracted curves of genus
`g₁` and `g₂` gives `(-1)^g ∫ H₁(-1) / (1 - ψ₁) H₂(1) / (1 + ψ₂)`. -/
theorem integral_degree_one (g₁ g₂ : ℕ) :
    integral ![g₁, g₂] ![![1], ![-1]] ![join (0, 0) (1, 0)] ![![2]] ![1] ![[], []] =
      (-1) ^ (g₁ + g₂) * lineFactor (-1) g₁ * lineFactor 1 g₂ := by
  have hc : coverClass (![1] 0) (![1] : Fin 1 → ℂ) ![2] 1 = -1 :=
    (coverClass_line one_ne_zero one_ne_zero).trans (by norm_num)
  have h (u : ℂ) : ![u] 0 / (1 : ℕ) = u := by simp
  rw [integral_one_cover, h, h, integral_vertexClass_line (one_pow 2),
    integral_vertexClass_line (by norm_num), hc, neg_neg]
  push_cast
  ring

/-! ### Curves through points -/

/-- An isomorphism to a line in the plane, in the direction `i` at one of its points. -/
theorem coverClass_plane {s t : ℂ} (hs : s ≠ 0) (ht : t ≠ 0) (hst : t - s ≠ 0) :
    coverClass s ![s, t] ![2, 1] 1 = -1 / (s ^ 2 * (t * (t - s))) ∧
      coverClass t ![s, t] ![1, 2] 1 = -1 / (t ^ 2 * (s * (s - t))) := by
  have hst' : s - t ≠ 0 := fun h => hst (by linear_combination -h)
  have h (u : ℂ) : u - 2 * u = -u := by ring
  constructor <;> rw [coverClass_eq_prod, Fin.prod_univ_two] <;>
    simp [prod_filter, show Icc (0 : ℤ) 2 = {0, 1, 2} from rfl,
      show Icc (0 : ℤ) 1 = {0, 1} from rfl, hs, ht, hst, hst', h] <;> field_simp

/-- **One line in the plane joins two points**: the integral of their classes is one.  The line has
the first direction at one of them and the second at the other. -/
theorem integral_line_in_plane {s t : ℂ} (hs : s ≠ 0) (ht : t ≠ 0) (hst : t - s ≠ 0) :
    s * t * ((t - s) * -s) * integral ![0, 0] ![![s, t], ![t - s, -s]] ![join (0, 0) (1, 1)]
      ![![2, 1]] ![1] ![[0], [0]] = 1 := by
  rw [integral_one_cover, integral_vertexClass_mark, integral_vertexClass_mark]
  refine (congrArg (fun c => _ * (c * _ / _)) (coverClass_plane hs ht hst).1).trans ?_
  simp
  field_simp

/-- **Lines in the plane through a point**, with `ψ` there: the two fixed ones sum to one. -/
theorem integral_lines_through_point {s t : ℂ} (hs : s ≠ 0) (ht : t ≠ 0) (hst : t - s ≠ 0) :
    s * t * (integral ![0, 0] ![![s, t], ![t - s, -s]] ![join (0, 0) (1, 1)] ![![2, 1]] ![1]
        ![[1], []] +
      integral ![0, 0] ![![s, t], ![-t, s - t]] ![join (0, 1) (1, 0)] ![![1, 2]] ![1]
        ![[1], []]) = 1 := by
  have hst' : s - t ≠ 0 := fun h => hst (by linear_combination -h)
  rw [integral_one_cover, integral_one_cover, integral_vertexClass_mark, integral_vertexClass_mark,
    integral_vertexClass_free, integral_vertexClass_free]
  refine (congrArg₂ (fun c c' => _ * (c * _ / _ + c' * _ / _)) (coverClass_plane hs ht hst).1
    (coverClass_plane hs ht hst).2).trans ?_
  simp
  field_simp
  ring

/-- A contracted sphere with two nodes and a marked point. -/
theorem integral_vertexClass_three {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) :
    DeligneMumford.integral 0 _ (vertexClass 0 w [x, y] [0]).1 = (∏ t, w t) / (x * y) := by
  have hψ (j : Fin 3) : cotangentClass (g := 0) j = 0 :=
    Subtype.ext ((pow_one _).symm.trans (DeligneMumford.psi_pow_eq_zero j one_pos))
  have e {R : Type 1} [CommRing R] [Algebra ℂ R] {D M : R} {I : Fin 2 → R} (hD : D = 1) (hM : M = 1)
      (hI : ∀ j, I j = algebraMap ℂ R (![x, y] j)⁻¹) :
      algebraMap ℂ R ((∏ t, w t) ^ ((2 : ℕ) - 1 : ℤ)) * D * (∏ j, I j) * M =
        algebraMap ℂ R ((∏ t, w t) / (x * y)) := by
    rw [hD, hM, Fin.prod_univ_two, hI, hI]
    simp [div_eq_mul_inv]
    ring
  refine (integral_vertexClass_curve w 0 [x, y] [0] (by simp) (n := 3) rfl).trans
    ((congrArg (fun c : evenRing (Moduli 0 3) => DeligneMumford.integral 0 3 c.1)
      (e (prod_eq_one fun t _ => dualHodgeClass_zero (n := 3) (by norm_num) _)
        (prod_eq_one fun j _ => ?_) fun j => ?_)).trans (integral_algebraMap rfl _))
  · fin_cases j
    exact pow_zero _
  · have h {z : ℂ} (hz : z ≠ 0) (c : evenRing (Moduli 0 3)) (hc : c = 0) :
        Ring.inverse (algebraMap ℂ (evenRing (Moduli 0 3)) z - c) = algebraMap ℂ _ z⁻¹ := by
      rw [hc, sub_zero]
      exact Ring.inverse_unit (Units.mkOfMulEqOne _ _
        (by rw [← map_mul, mul_inv_cancel₀ hz, map_one]))
    fin_cases j
    exacts [h hx _ (hψ _), h hy _ (hψ _)]

/-- **One curve of bidegree `(1, 1)` on the quadric** joins three points: among the fixed ones, it
is a line of each of the two families, and they meet in the second point. -/
theorem integral_curve_in_quadric {s t : ℂ} (hs : s ≠ 0) (ht : t ≠ 0) :
    s * t * (-s * t) * (-s * -t) * integral ![0, 0, 0] ![![s, t], ![-s, t], ![-s, -t]]
      ![join (0, 0) (1, 0), join (1, 1) (2, 1)] ![![2, 0], ![0, 2]] ![1, 1]
      ![[0], [0], [0]] = 1 := by
  have hc : coverClass s ![s, t] ![2, 0] 1 = -(s ^ 2 * t)⁻¹ ∧
      coverClass t ![-s, t] ![0, 2] 1 = (s * t ^ 2)⁻¹ := by
    have h (u : ℂ) : u - 2 * u = -u := by ring
    constructor <;> rw [coverClass_eq_prod, Fin.prod_univ_two] <;>
      simp [prod_filter, show Icc (0 : ℤ) 2 = {0, 1, 2} from rfl, hs, ht, h] <;> field_simp
  rw [integral_eq _ _ _ (z := ![[s / (1 : ℕ)], [-s / (1 : ℕ), t / (1 : ℕ)], [-t / (1 : ℕ)]])
    fun i => by fin_cases i <;> rfl, Fin.prod_univ_two, Fin.prod_univ_two, Fin.prod_univ_three]
  refine (congrArg₂ (fun c i => _ * (c * i / _)) (congrArg₂ (· * ·) hc.1 hc.2)
    (congrArg₂ (· * ·) (congrArg₂ (· * ·) (integral_vertexClass_mark _ _ _)
      (integral_vertexClass_three _ (by simpa) (by simpa)))
        (integral_vertexClass_mark _ _ _))).trans ?_
  simp
  field_simp

/-! ### Covers of the line with given branch points -/

/-- **Covers of the projective line**, in every genus and degree.  The class of `r` branch points,
pulled back from the space of branch divisors, vanishes at the fixed maps with a branch point over
the second fixed point of the line, and is `r! t ^ r` at the others.  The integral over these is the
number of the covers with `r` different simple branch points `b`, the points over infinity being
numbered. -/
theorem integral_covers {g d r : ℕ} (hd : 0 < d) (hr : r + 2 = 2 * g + 2 * d) {b : Fin r → ℂ}
    (hb : Function.Injective b) {t : ℂ} (ht : t ≠ 0) :
    ∃ (N : ℕ) (M : FramedCover b (fun _ : Fin d => 1) → Fin N), Function.Surjective M ∧
      (∀ C D, M C = M D ↔ ∃ e, C.IsIso D e) ∧
        (N : ℂ) = r.factorial * t ^ r * integral (V := 1 + d) (E := d)
          (Fin.append (fun _ => g) fun _ => 0) (Fin.append (fun _ => ![t]) fun _ => ![-t])
          (fun j s => (finSumFinEquiv (bif s then .inr j else .inl 0), 0)) (fun _ => ![2])
          (fun _ => 1) fun _ => [] := by
  obtain ⟨N, M, hM, h, e⟩ := exists_covers hd hr hb ht
  exact ⟨N, M, hM, fun C D => (h C D).1, e⟩

/-! ### Constant maps -/

/-- **Constant maps of elliptic curves** with one marked point to a fixed point: the integral is
`-1/24` times the quotient of the two highest Chern classes of the tangent space. -/
theorem integral_constant_elliptic (hw : ∀ t, w t ≠ 0) :
    integral ![1] ![w] ![] ![] ![] ![[0]] = -(∑ t, (w t)⁻¹) / 24 := by
  have h := prod_sub (R := evenRing (Moduli 1 1))
    (mul_eq_zero_of_isPureDegree isPureDegree_hodgeClass_one isPureDegree_hodgeClass_one) hw
  rw [← prod_congr rfl fun t _ => dualHodgeClass_one (w t)] at h
  have e {R : Type 1} [CommRing R] [Algebra ℂ R] {D M l : R} (p : R) (I : Fin 0 → R)
      (hD : D = (∏ t, w t) • (1 - (∑ t, (w t)⁻¹) • l)) (hM : M = 1) :
      algebraMap ℂ R ((∏ t, w t) ^ ((0 : ℕ) - 1 : ℤ)) * D * (∏ j, I j) * M =
        algebraMap ℂ R 1 + (0 : ℂ) • p - (∑ t, (w t)⁻¹) • l := by
    rw [hD, hM, ← Algebra.smul_def, smul_smul]
    simp [prod_ne_zero_iff.2 fun t _ => hw t]
  rw [integral_one_vertex, integral_vertexClass_curve w 1 [] [0] (by simp) (n := 1) rfl]
  refine (congrArg (fun c : evenRing (Moduli 1 1) => DeligneMumford.integral 1 1 c.1)
    (e (cotangentClass 0) _ h (prod_eq_one fun j _ => ?_))).trans ?_
  · fin_cases j
    exact pow_zero _
  · rw [integral_elliptic, zero_sub]

/-- **Constant maps of the sphere** with three marked points: the integral of `1` over the fixed
point. -/
theorem integral_constant_sphere :
    integral ![0] ![w] ![] ![] ![] ![[0, 0, 0]] = (∏ t, w t)⁻¹ := by
  have e {R : Type 1} [CommRing R] [Algebra ℂ R] {D M : R} (I : Fin 0 → R) (hD : D = 1)
      (hM : M = 1) : algebraMap ℂ R ((∏ t, w t) ^ ((0 : ℕ) - 1 : ℤ)) * D * (∏ j, I j) * M =
        algebraMap ℂ R (∏ t, w t)⁻¹ := by
    simp [hD, hM]
  rw [integral_one_vertex, integral_vertexClass_curve w 0 [] [0, 0, 0] (by simp) (n := 3) rfl]
  refine (congrArg (fun c : evenRing (Moduli 0 3) => DeligneMumford.integral 0 3 c.1)
    (e _ (prod_eq_one fun t _ => dualHodgeClass_zero (n := 3) (by norm_num) _)
      (prod_eq_one fun j _ => ?_))).trans (integral_algebraMap rfl _)
  fin_cases j <;> exact pow_zero _

/-- Without a contracted curve or a cover there are no maps. -/
theorem integral_constant_unstable : integral ![0] ![w] ![] ![] ![] ![[0, 0]] = 0 := by
  have := isEmpty_moduli_of_le_two (g := 0) (n := 2) (by norm_num)
  have h := DeligneMumford.subsingleton_cohomology_of_isEmpty (X := Moduli 0 2)
  rw [integral_one_vertex]
  exact (congrArg (DeligneMumford.integral 0 2) (h.elim _ 0)).trans (map_zero _)

/-! ### Discs, with a point as the target -/

/-- **The formal integrals over `M̄_{0,1}` and `M̄_{0,2}`** of `1 / (x - ψ)`, of
`1 / ((x - ψ₁) (y - ψ₂))` and of `ψ₂ / (x - ψ₁)`. -/
theorem integral_formal : integral ![0] ![![]] ![] ![] ![] ![[]] ![[x]] = x ∧
    integral ![0] ![![]] ![] ![] ![] ![[]] ![[x, y]] = 1 / (x + y) ∧
    integral ![0] ![![]] ![] ![] ![] ![[1]] ![[x]] = -x := by
  rw [integral_one_vertex, integral_one_vertex, integral_one_vertex]
  refine ⟨integral_vertexClass_free _ x, ?_, ?_⟩
  · exact (integral_vertexClass_node _ x y).trans (by simp)
  · exact (integral_vertexClass_mark _ x 1).trans (pow_one _)

/-- The integral of `1 / (x - ψ)` over `M̄_{1,1}`. -/
theorem integral_psi_elliptic {x : ℂ} (hx : x ≠ 0) :
    integral ![1] ![![]] ![] ![] ![] ![[]] ![[x]] = 1 / (24 * x ^ 2) := by
  rw [integral_one_vertex]
  refine (integral_vertexClass_elliptic _ (fun t => t.elim0) hx).trans ?_
  simp
  ring

/-- The integral of `ψ` over `M̄_{1,1}`, the point marked. -/
theorem integral_psi_marked : integral ![1] ![![]] ![] ![] ![] ![[1]] = 1 / 24 := by
  have e {R : Type 1} [CommRing R] [Algebra ℂ R] (I D : Fin 0 → R) (M : Fin 1 → R) :
      algebraMap ℂ R ((∏ t, (![] : Fin 0 → ℂ) t) ^ ((0 : ℕ) - 1 : ℤ)) * (∏ t, D t) * (∏ j, I j) *
        ∏ j, M j = M 0 := by
    simp
  have h := integral_elliptic 0 1 0
  rw [map_zero, zero_add, one_smul, zero_smul, sub_zero, sub_zero] at h
  rw [integral_one_vertex, integral_vertexClass_curve ![] 1 [] [1] (by simp) (n := 1) rfl]
  exact (congrArg (fun c : evenRing (Moduli 1 1) => DeligneMumford.integral 1 1 c.1)
    ((e _ _ _).trans (pow_one _))).trans h

/-! ### Discs in a threefold -/

/-- The inverse of a multiple. -/
theorem inverse_smul {R : Type*} [CommRing R] [Algebra ℂ R] {c : ℂ} (hc : c ≠ 0) (x : R) :
    Ring.inverse (c • x) = c⁻¹ • Ring.inverse x := by
  have h : Ring.inverse (algebraMap ℂ R c) = algebraMap ℂ R c⁻¹ :=
    Ring.inverse_unit (Units.mkOfMulEqOne _ _ (by rw [← map_mul, mul_inv_cancel₀ hc, map_one]))
  rw [Algebra.smul_def, Ring.mul_inverse_rev, h, mul_comm, Algebra.smul_def]

/-- The factor of a disc of degree `k` and weight `u`. -/
theorem smul_inverse_smul {R : Type*} [CommRing R] [Algebra ℂ R] {u k : ℂ} (hu : u ≠ 0)
    (hk : k ≠ 0) (p : R) : k • Ring.inverse (u • (algebraMap ℂ R u - k • p)) =
      u⁻¹ • Ring.inverse (algebraMap ℂ R (u / k) - p) := by
  have e : algebraMap ℂ R u - k • p = k • (algebraMap ℂ R (u / k) - p) := by
    rw [smul_sub, Algebra.smul_def k (algebraMap ℂ R _), ← map_mul, mul_div_cancel₀ _ hk]
  rw [e, inverse_smul hu, inverse_smul hk, smul_comm, smul_inv_smul₀ hk]

/-- **The factor of the vertex of a threefold** from lllz p.50: on a curve of genus `g` lie the
centres of `n` discs, of which the `j`-th has the direction `i j` and the degree `ν j`.  On the page
it is divided by one weight `w (i j)` of each disc, which here remains with the disc. -/
theorem integral_discs {g n : ℕ} (h : 2 < 2 * g + n) {w : Fin 3 → ℂ} (hw : ∀ t, w t ≠ 0)
    (i : Fin n → Fin 3) {ν : Fin n → ℕ} (hν : ∀ j, ν j ≠ 0) :
    integral ![g] ![w] ![] ![] ![] ![[]] ![.ofFn fun j => w (i j) / ν j] =
      (∏ j, w (i j)) * DeligneMumford.integral g n
        ((∏ t, w t ^ (n - 1 : ℤ) • dualHodgeClass g n (w t)) *
          ∏ j, (ν j : ℂ) • Ring.inverse
            (w (i j) • (algebraMap ℂ _ (w (i j)) - (ν j : ℂ) • cotangentClass j)) :
          evenRing (Moduli g n)).1 := by
  have hl : (List.ofFn fun j => w (i j) / ν j).length = n := List.length_ofFn
  have e {R : Type 1} [CommRing R] [Algebra ℂ R] (D : Fin 3 → R) {I : Fin n → R} {N : ℕ}
      (hN : N = n) {J : Fin N → R} (hJ : ∀ j, J j = I (j.cast hN)) (M : Fin 0 → R) :
      algebraMap ℂ R ((∏ t, w t) ^ (N - 1 : ℤ)) * (∏ t, D t) * (∏ j, J j) * ∏ j, M j =
        (∏ j, w (i j)) • ((∏ t, w t ^ (n - 1 : ℤ) • D t) * ∏ j, (w (i j))⁻¹ • I j) := by
    subst hN
    have hp : ∏ j, w (i j) ≠ 0 := prod_ne_zero_iff.2 fun j _ => hw _
    obtain rfl : J = I := funext hJ
    rw [univ_eq_empty (α := Fin 0), prod_empty, mul_one, prod_smul, prod_smul, prod_inv_distrib,
      mul_smul_comm, smul_inv_smul₀ hp, prod_zpow, smul_mul_assoc, Algebra.smul_def, mul_assoc]
  refine (integral_one_vertex ..).trans ((integral_vertexClass_curve w g
    (.ofFn fun j => w (i j) / ν j) [] (by simpa [hl] using h) (n := n) (by simp)).trans ?_)
  simp only [smul_inverse_smul (hw _) (Nat.cast_ne_zero.2 (hν _))]
  refine (congrArg (fun c : evenRing (Moduli g n) => DeligneMumford.integral g n c.1)
    (e _ hl (fun j => ?_) _)).trans (map_smul (DeligneMumford.integral g n) _ _)
  rw [Fin.getElem_fin, List.getElem_ofFn]
  rfl

end FurtherNotions.FixedLocus.Sanity

end
