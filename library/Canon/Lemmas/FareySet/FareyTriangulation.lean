import Canon.Lemmas.FareySet.FlipAdjacency
import Canon.Lemmas.FareySet.FlipExistence
import Canon.Lemmas.FareySet.Modular
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Data.Int.Interval

/-!
# The Farey triangulation

Two cusps of the upper half plane, rational numbers or the point at infinity, are joined by an
edge of the Farey triangulation when the determinant of their primitive homogeneous coordinates
is `1` or `-1`. These edges do not cross, by the Plücker relation between the determinants of
four vectors; a pair of cusps crosses finitely many of them; and every other pair of distinct
cusps crosses one of them, which is found by one step of the Euclidean algorithm. The modular
group permutes the edges, so that the Farey triangulation is an ideal triangulation of the
surface uniformised by any subgroup of the modular group without elements of finite order: its
edges are the orbits of the edges of the Farey triangulation.

For the sphere with three punctures, whose fundamental group consists of the matrices congruent
to the identity modulo `2` with diagonal entries congruent to `1` modulo `4`, the cusps form
three orbits, the classes of the primitive homogeneous coordinates modulo `2`; an edge joins two
cusps of different classes, and its index is the third class. The surface has three edges and
two faces, with the same three sides in opposite orders.

## Main definitions

* `FareySet.Modular.ofFareyLabel`: an ideal triangulation from a labelling of the edges of the
  Farey triangulation.
* `FareySet.Modular.fareyTriangulation`: the Farey triangulation, as an ideal triangulation of
  the surface uniformised by a subgroup of the modular group without elements of finite order.
* `FareySet.Modular.kind`: the three classes of cusps modulo `2`, the three punctures of the
  sphere.
* `FareySet.Modular.thricePuncturedSphere`: the Farey triangulation of the sphere with three
  punctures, with its three edges indexed.

## Main results

* `FareySet.Modular.not_linked_of_abs_det_eq_one`,
  `FareySet.Modular.finite_linked_abs_det_eq_one`,
  `FareySet.Modular.exists_linked_abs_det_eq_one`: the edges of the Farey triangulation do not
  cross, a pair of cusps crosses finitely many of them, and every other pair of distinct cusps
  crosses one of them.
* `FareySet.Modular.card_orbits`: under the fundamental group of the sphere with three punctures
  the cusps form three orbits, the three punctures.
* `FareySet.Modular.cornerCount_thricePuncturedSphere`,
  `FareySet.Modular.adjacency_thricePuncturedSphere`: two different edges of the sphere with
  three punctures bound one corner in each order, so that the adjacency matrix vanishes.
* `FareySet.Modular.exists_isFlip_thricePuncturedSphere`: the diagonal exchange of the Farey
  triangulation of the sphere with three punctures in an edge, whose new edge joins two lifts of
  the same puncture.
-/

namespace FareySet

namespace Modular

open scoped MatrixGroups

/-! ### The Farey triangulation of the upper half plane

Two cusps are joined by an edge of the Farey triangulation when the determinant of their
primitive homogeneous coordinates is `1` or `-1`. -/

/-- The Plücker relation between the determinants of four vectors. -/
theorem det_mul_det (u v w z : ℤ × ℤ) :
    det u v * det w z = det u w * det v z - det u z * det v w := by
  simp only [det]
  ring

/-- Two pairs of vectors, the first of determinant `1` or `-1`, are not linked when the second
has determinant `1` or `-1`: the signs of the determinants of linked pairs force a determinant at
least `2` in absolute value. -/
theorem two_le_abs_det_of_linked {u v w z : ℤ × ℤ}
    (h3 : 0 < det u w * det w v * det v u) (h4 : 0 < det v z * det z u * det u v) :
    |det u w * det v z| + |det w v * det z u| = |det u v| * |det w z| ∧
      det u w * det v z ≠ 0 ∧ det w v * det z u ≠ 0 := by
  have hpl := det_mul_det u v w z
  rw [det_swap z u, det_swap w v] at hpl
  have hn : det u v ≠ 0 := by
    intro h
    rw [h, mul_zero] at h4
    exact lt_irrefl _ h4
  have h5 := mul_pos h3 h4
  have e : det u w * det w v * det v u * (det v z * det z u * det u v) =
      -((det u w * det v z) * (det w v * det z u)) * det u v ^ 2 := by
    rw [det_swap u v]
    ring
  rw [e] at h5
  have hX : (det u w * det v z) * (det w v * det z u) < 0 := by
    have hpos : 0 < det u v ^ 2 := by positivity
    have := (mul_pos_iff_of_pos_right hpos).mp h5
    linarith
  have hpl' : det u v * det w z = det u w * det v z - det w v * det z u := by
    rw [hpl]
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [← abs_mul, hpl']
    rcases mul_neg_iff.mp hX with ⟨h6, h7⟩ | ⟨h6, h7⟩
    · rw [abs_of_pos h6, abs_of_neg h7, abs_of_pos (by linarith)]
      ring
    · rw [abs_of_neg h6, abs_of_pos h7, abs_of_neg (by linarith)]
      ring
  · intro h
    rw [h, zero_mul] at hX
    exact lt_irrefl _ hX
  · intro h
    rw [h, mul_zero] at hX
    exact lt_irrefl _ hX

/-- Two edges of the Farey triangulation do not cross. -/
theorem not_linked_of_abs_det_eq_one {a b c d : Cusp} (h1 : |det (vec a) (vec b)| = 1)
    (h2 : |det (vec c) (vec d)| = 1) (h3 : sbtw a c b) (h4 : sbtw b d a) : False := by
  rw [sbtw_iff_det] at h3 h4
  obtain ⟨h5, h6, h7⟩ := two_le_abs_det_of_linked h3 h4
  rw [h1, h2] at h5
  have h8 := abs_pos.mpr h6
  have h9 := abs_pos.mpr h7
  omega

/-- Finitely many cusps have determinants bounded by `N` with two given independent vectors. -/
theorem finite_setOf_abs_det_le {u v : ℤ × ℤ} (h : det u v ≠ 0) (N : ℤ) :
    {x : Cusp | |det u (vec x)| ≤ N ∧ |det (vec x) v| ≤ N}.Finite := by
  have hinj : Function.Injective (fun x : Cusp => (det u (vec x), det (vec x) v)) := by
    intro x y hxy
    simp only [Prod.mk.injEq, det] at hxy
    obtain ⟨e1, e2⟩ := hxy
    simp only [det] at h
    have h1 : (u.1 * v.2 - u.2 * v.1) * ((vec x).1 - (vec y).1) = 0 := by
      linear_combination v.1 * e1 + u.1 * e2
    have h2 : (u.1 * v.2 - u.2 * v.1) * ((vec x).2 - (vec y).2) = 0 := by
      linear_combination v.2 * e1 + u.2 * e2
    have h3 : (vec x).1 = (vec y).1 := by
      rcases mul_eq_zero.mp h1 with h' | h'
      · exact absurd h' h
      · linarith
    have h4 : (vec x).2 = (vec y).2 := by
      rcases mul_eq_zero.mp h2 with h' | h'
      · exact absurd h' h
      · linarith
    rw [← ofVec_vec x, ← ofVec_vec y, Prod.ext h3 h4]
  refine Set.Finite.subset
    (((Set.finite_Icc (-N) N).prod (Set.finite_Icc (-N) N)).preimage hinj.injOn) ?_
  intro x hx
  simp only [Set.mem_ofPred_eq, abs_le] at hx
  simp only [Set.mem_preimage, Set.mem_prod, Set.mem_Icc]
  exact hx

/-- A pair of cusps crosses only finitely many edges of the Farey triangulation. -/
theorem finite_linked_abs_det_eq_one (a b : Cusp) :
    {p : Cusp × Cusp | |det (vec p.1) (vec p.2)| = 1 ∧ sbtw a p.1 b ∧ sbtw b p.2 a}.Finite := by
  by_cases hab : det (vec a) (vec b) = 0
  · refine Set.Finite.subset Set.finite_empty ?_
    rintro ⟨c, d⟩ ⟨-, -, h4⟩
    rw [sbtw_iff_det, hab, mul_zero] at h4
    exact absurd h4 (lt_irrefl _)
  · have hS := finite_setOf_abs_det_le hab |det (vec a) (vec b)|
    refine Set.Finite.subset (hS.prod hS) ?_
    rintro ⟨c, d⟩ ⟨h1, h3, h4⟩
    rw [sbtw_iff_det] at h3 h4
    obtain ⟨h5, h6, h7⟩ := two_le_abs_det_of_linked h3 h4
    rw [h1, mul_one, abs_mul, abs_mul] at h5
    have hp : 1 ≤ |det (vec a) (vec c)| := Int.one_le_abs (left_ne_zero_of_mul h6)
    have hs : 1 ≤ |det (vec b) (vec d)| := Int.one_le_abs (right_ne_zero_of_mul h6)
    have hq : 1 ≤ |det (vec c) (vec b)| := Int.one_le_abs (left_ne_zero_of_mul h7)
    have ht : 1 ≤ |det (vec d) (vec a)| := Int.one_le_abs (right_ne_zero_of_mul h7)
    have h8 : |det (vec a) (vec d)| = |det (vec d) (vec a)| := by rw [det_swap, abs_neg]
    have h9 : |det (vec d) (vec b)| = |det (vec b) (vec d)| := by rw [det_swap, abs_neg]
    simp only [Set.mem_prod, Set.mem_ofPred_eq]
    rw [h8, h9]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith

/-- Two vectors of determinant `-1` have coprime coordinates. -/
theorem isCoprime_of_det_eq_neg_one {p q : ℤ × ℤ} (h : det p q = -1) :
    IsCoprime p.1 p.2 ∧ IsCoprime q.1 q.2 := by
  simp only [det] at h
  exact ⟨⟨-q.2, q.1, by linear_combination (-1 : ℤ) * h⟩,
    ⟨p.2, -p.1, by linear_combination (-1 : ℤ) * h⟩⟩

/-- Between two vectors `u` and `w` of determinant at least `2`, the second with coprime
coordinates, there is a pair of vectors of determinant `-1` linked with them: if `v'` completes
`u` to a basis, the vectors `k u + v'` and `(k + 1) u + v'` for the right integer `k`. -/
theorem exists_linked_det_eq_neg_one {u v' w : ℤ × ℤ} (huv : det u v' = 1)
    (hw : IsCoprime w.1 w.2) (hn : 2 ≤ det u w) :
    ∃ wc wd : ℤ × ℤ, det wc wd = -1 ∧ 0 < det u wc * det wc w * det w u ∧
      0 < det w wd * det wd u * det u w := by
  obtain ⟨k, ρ, hx, hρ, hρn⟩ : ∃ k ρ : ℤ, det u w * k + ρ = det w v' ∧ 0 ≤ ρ ∧ ρ < det u w :=
    ⟨det w v' / det u w, det w v' % det u w, Int.mul_ediv_add_emod _ _,
      Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩
  have hρ0 : ρ ≠ 0 := by
    intro h0
    rw [h0, add_zero] at hx
    simp only [det] at hx huv hn
    have h1 : det u w ∣ w.1 := ⟨k * u.1 + v'.1, by
      simp only [det]
      linear_combination (-w.1) * huv - u.1 * hx⟩
    have h2 : det u w ∣ w.2 := ⟨k * u.2 + v'.2, by
      simp only [det]
      linear_combination (-w.2) * huv - u.2 * hx⟩
    have h3 := hw.isUnit_of_dvd' h1 h2
    rw [Int.isUnit_iff] at h3
    simp only [det] at h3
    omega
  refine ⟨(k * u.1 + v'.1, k * u.2 + v'.2), ((k + 1) * u.1 + v'.1, (k + 1) * u.2 + v'.2),
    ?_, ?_, ?_⟩
  · simp only [det] at huv ⊢
    linear_combination (-1 : ℤ) * huv
  · have e1 : det u (k * u.1 + v'.1, k * u.2 + v'.2) = 1 := by
      simp only [det] at huv ⊢
      linear_combination huv
    have e2 : det (k * u.1 + v'.1, k * u.2 + v'.2) w = -ρ := by
      simp only [det] at hx ⊢
      linear_combination hx
    rw [e1, e2, det_swap u w]
    have : 0 < ρ := lt_of_le_of_ne hρ (Ne.symm hρ0)
    nlinarith
  · have e1 : det w ((k + 1) * u.1 + v'.1, (k + 1) * u.2 + v'.2) = ρ - det u w := by
      simp only [det] at hx ⊢
      linear_combination (-1 : ℤ) * hx
    have e2 : det ((k + 1) * u.1 + v'.1, (k + 1) * u.2 + v'.2) u = -1 := by
      simp only [det] at huv ⊢
      linear_combination (-1 : ℤ) * huv
    rw [e1, e2]
    nlinarith

/-- A pair of distinct cusps that is not an edge of the Farey triangulation crosses an edge. -/
theorem exists_linked_abs_det_eq_one {a b : Cusp} (hab : a ≠ b)
    (h : |det (vec a) (vec b)| ≠ 1) :
    ∃ c d : Cusp, |det (vec c) (vec d)| = 1 ∧ sbtw a c b ∧ sbtw b d a := by
  have h0 : det (vec a) (vec b) ≠ 0 := by
    intro h0
    apply hab
    rw [← ofVec_vec a, ← ofVec_vec b]
    exact (ofVec_eq_ofVec_iff (vec_ne_zero a) (vec_ne_zero b)).mpr h0
  obtain ⟨w, hw, hwb, hn⟩ :
      ∃ w : ℤ × ℤ, IsCoprime w.1 w.2 ∧ ofVec w = b ∧ 2 ≤ det (vec a) w := by
    rcases lt_or_gt_of_ne h0 with hneg | hpos
    · refine ⟨-vec b, ?_, ?_, ?_⟩
      · simpa using (isCoprime_vec b).neg_neg
      · rw [ofVec_neg, ofVec_vec]
      · rw [det_neg_right]
        have := abs_of_neg hneg
        omega
    · refine ⟨vec b, isCoprime_vec b, ofVec_vec b, ?_⟩
      have := abs_of_pos hpos
      omega
  obtain ⟨r, s, hrs⟩ := isCoprime_vec a
  have huv : det (vec a) (-s, r) = 1 := by
    simp only [det]
    linear_combination hrs
  obtain ⟨wc, wd, hcd, h1, h2⟩ := exists_linked_det_eq_neg_one huv hw hn
  obtain ⟨hc, hd⟩ := isCoprime_of_det_eq_neg_one hcd
  refine ⟨ofVec wc, ofVec wd, ?_, ?_, ?_⟩
  · rw [abs_det_vec_ofVec hc hd, hcd]
    simp
  · have h3 := (sbtw_ofVec_iff (vec_ne_zero a) (ne_zero_of_isCoprime hc)
      (ne_zero_of_isCoprime hw)).mpr h1
    rwa [ofVec_vec, hwb] at h3
  · have h3 := (sbtw_ofVec_iff (ne_zero_of_isCoprime hw) (ne_zero_of_isCoprime hd)
      (vec_ne_zero a)).mpr h2
    rwa [ofVec_vec, hwb] at h3

/-- Three different cusps. -/
theorem exists_three_cusps : ∃ a b c : Cusp, a ≠ b ∧ b ≠ c ∧ a ≠ c :=
  ⟨infty, ofRat 0, ofRat 1, (ofRat_ne_infty 0).symm, fun h => by simpa using ofRat_injective h,
    (ofRat_ne_infty 1).symm⟩

/-- An ideal triangulation of the surface uniformised by a subgroup `Γ` of the modular group,
from a labelling of the edges of the Farey triangulation: the pairs of cusps with an index are
the edges of the Farey triangulation, the labelling is symmetric and invariant under `Γ`, two
pairs with the same index are translates of each other, and every index is used. -/
noncomputable def ofFareyLabel {Γ : Subgroup SL(2, ℤ)} [IsFareyAction Γ Cusp] {ι : Type*} [Finite ι]
    (f : Cusp → Cusp → Option ι) (hf : ∀ x y, (f x y).isSome ↔ |det (vec x) (vec y)| = 1)
    (hsymm : ∀ x y, f x y = f y x) (hsmul : ∀ (g : Γ) (x y : Cusp), f (g • x) (g • y) = f x y)
    (horbit : ∀ (a b c d : Cusp) (i : ι), f a b = some i → f c d = some i →
      ∃ g : Γ, s(g • a, g • b) = s(c, d))
    (hsurj : ∀ i : ι, ∃ a b : Cusp, f a b = some i) :
    ModelTriangulation Γ Cusp ι :=
  IdealTriangulation.ofPairs f hsymm hsmul horbit hsurj
    (fun a => by
      have h := hf a a
      rw [det_self, abs_zero] at h
      cases hfa : f a a with
      | none => rfl
      | some i =>
        rw [hfa] at h
        exact absurd (h.mp rfl) (by norm_num))
    (fun a b c d h1 h2 => not_linked_of_abs_det_eq_one ((hf a b).mp h1) ((hf c d).mp h2))
    (fun a b => by simpa only [hf] using finite_linked_abs_det_eq_one a b)
    (fun a b hab h => by
      have hn : |det (vec a) (vec b)| ≠ 1 := fun h' => by
        have h'' := (hf a b).mpr h'
        rw [h] at h''
        exact absurd h'' (by simp)
      obtain ⟨c, d, h1, h2, h3⟩ := exists_linked_abs_det_eq_one hab hn
      exact ⟨c, d, (hf c d).mpr h1, h2, h3⟩)
    exists_three_cusps

/-- The index of a pair of cusps in the triangulation built from a labelling of the edges of the
Farey triangulation. -/
theorem ofFareyLabel_label {Γ : Subgroup SL(2, ℤ)} [IsFareyAction Γ Cusp] {ι : Type*} [Finite ι]
    (f : Cusp → Cusp → Option ι) (hf hsymm hsmul horbit hsurj) (x y : Cusp) :
    (ofFareyLabel (Γ := Γ) f hf hsymm hsmul horbit hsurj).label s(x, y) = f x y :=
  rfl

/-- The lifted edges of the triangulation built from a labelling of the edges of the Farey
triangulation are the edges of the Farey triangulation. -/
theorem isEdge_ofFareyLabel {Γ : Subgroup SL(2, ℤ)} [IsFareyAction Γ Cusp] {ι : Type*} [Finite ι]
    (f : Cusp → Cusp → Option ι) (hf hsymm hsmul horbit hsurj) (x y : Cusp) :
    (ofFareyLabel (Γ := Γ) f hf hsymm hsmul horbit hsurj).IsEdge s(x, y) ↔
      |det (vec x) (vec y)| = 1 :=
  hf x y

/-! ### The surface uniformised by a subgroup of the modular group -/

/-- Two edges of the Farey triangulation are equivalent under a subgroup `Γ` of the modular group
when an element of `Γ` maps the first to the second. -/
def edgeSetoid (Γ : Subgroup SL(2, ℤ)) :
    Setoid {p : Cusp × Cusp // |det (vec p.1) (vec p.2)| = 1} where
  r p q := ∃ g : Γ, s(g • p.1.1, g • p.1.2) = s(q.1.1, q.1.2)
  iseqv :=
    { refl := fun p => ⟨1, by rw [one_smul, one_smul]⟩
      symm := by
        rintro p q ⟨g, hg⟩
        refine ⟨g⁻¹, ?_⟩
        have h := congrArg (Sym2.map fun x => g⁻¹ • x) hg
        simp only [Sym2.map_mk, inv_smul_smul] at h
        exact h.symm
      trans := by
        rintro p q r ⟨g, hg⟩ ⟨g', hg'⟩
        refine ⟨g' * g, ?_⟩
        have h := congrArg (Sym2.map fun x => g' • x) hg
        simp only [Sym2.map_mk] at h
        rw [mul_smul, mul_smul, h, hg'] }

/-- The edges of the surface uniformised by a subgroup `Γ` of the modular group, in its Farey
triangulation: the orbits of the edges of the Farey triangulation of the upper half plane. -/
abbrev Edge (Γ : Subgroup SL(2, ℤ)) : Type :=
  Quotient (edgeSetoid Γ)

open Classical in
/-- The labelling of the pairs of cusps by the edges of the surface uniformised by a subgroup
`Γ` of the modular group: an edge of the Farey triangulation is sent to its orbit. -/
noncomputable def orbitLabel (Γ : Subgroup SL(2, ℤ)) (x y : Cusp) : Option (Edge Γ) :=
  if h : |det (vec x) (vec y)| = 1 then some (Quotient.mk (edgeSetoid Γ) ⟨(x, y), h⟩) else none

/-- The pairs with an index are the edges of the Farey triangulation. -/
theorem orbitLabel_isSome (Γ : Subgroup SL(2, ℤ)) (x y : Cusp) :
    (orbitLabel Γ x y).isSome ↔ |det (vec x) (vec y)| = 1 := by
  unfold orbitLabel
  split_ifs with h <;> simp [h]

/-- The index of an edge of the Farey triangulation is its orbit. -/
theorem orbitLabel_of_abs_det (Γ : Subgroup SL(2, ℤ)) {x y : Cusp}
    (h : |det (vec x) (vec y)| = 1) :
    orbitLabel Γ x y = some (Quotient.mk (edgeSetoid Γ) ⟨(x, y), h⟩) := by
  unfold orbitLabel
  rw [dif_pos h]

/-- The edges of the Farey triangulation with a given index. -/
theorem orbitLabel_eq_some_iff (Γ : Subgroup SL(2, ℤ)) {x y a b : Cusp}
    (h : |det (vec a) (vec b)| = 1) :
    orbitLabel Γ x y = some (Quotient.mk (edgeSetoid Γ) ⟨(a, b), h⟩) ↔
      ∃ g : Γ, s(g • x, g • y) = s(a, b) := by
  by_cases hxy : |det (vec x) (vec y)| = 1
  · rw [orbitLabel_of_abs_det Γ hxy, Option.some_inj, Quotient.eq]
    rfl
  · constructor
    · intro h'
      have h'' := (orbitLabel_isSome Γ x y).mp (by rw [h']; rfl)
      exact absurd h'' hxy
    · rintro ⟨g, hg⟩
      exfalso
      apply hxy
      rw [← abs_det_vec_smul (g : SL(2, ℤ)) x y]
      rcases Sym2.eq_iff.mp hg with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [← Subgroup.smul_def, ← Subgroup.smul_def, h1, h2]
        exact h
      · rw [← Subgroup.smul_def, ← Subgroup.smul_def, h1, h2, det_swap, abs_neg]
        exact h

/-- Every edge of the Farey triangulation is the image, under an element of the modular group,
of the edge that joins the point at infinity to `0`. -/
theorem exists_smul_infty_zero {a b : Cusp} (h : |det (vec a) (vec b)| = 1) :
    ∃ g : SL(2, ℤ), g • infty = a ∧ g • ofRat 0 = b := by
  obtain ⟨v, hv, hvb⟩ : ∃ v : ℤ × ℤ, det (vec a) v = 1 ∧ ofVec v = b := by
    rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp h with h1 | h1
    · exact ⟨vec b, h1, ofVec_vec b⟩
    · exact ⟨-vec b, by rw [det_neg_right, h1, neg_neg], by rw [ofVec_neg, ofVec_vec]⟩
  have hdet : (vec a).1 * v.2 - v.1 * (vec a).2 = 1 := by
    simp only [det] at hv
    linear_combination hv
  let g : SL(2, ℤ) := ⟨!![(vec a).1, v.1; (vec a).2, v.2], by
    rw [Matrix.det_fin_two_of]
    exact hdet⟩
  have h00 : g 0 0 = (vec a).1 := rfl
  have h01 : g 0 1 = v.1 := rfl
  have h10 : g 1 0 = (vec a).2 := rfl
  have h11 : g 1 1 = v.2 := rfl
  refine ⟨g, ?_, ?_⟩
  · have h1 : act g (vec infty) = vec a := by
      rw [vec_infty]
      simp only [act, h00, h01, h10, h11, mul_one, mul_zero, add_zero]
    rw [smul_def, h1, ofVec_vec]
  · have h2 : act g (vec (ofRat 0)) = v := by
      rw [vec_ofRat]
      simp only [act, h00, h01, h10, h11, Rat.num_zero, Rat.den_zero, Nat.cast_one, mul_one,
        mul_zero, zero_add]
    rw [smul_def, h2, hvb]

/-- The surface uniformised by a subgroup of finite index of the modular group has finitely many
edges in its Farey triangulation: every edge of the Farey triangulation is a translate, by an
element of the subgroup, of the image of the edge from infinity to `0` under one of finitely
many coset representatives. -/
instance finite_edge (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] : Finite (Edge Γ) := by
  have h0 : ∀ g : SL(2, ℤ), |det (vec (g⁻¹ • infty)) (vec (g⁻¹ • ofRat 0))| = 1 := fun g => by
    rw [abs_det_vec_smul, vec_infty, vec_ofRat]
    simp [det]
  let f : SL(2, ℤ) ⧸ Γ → Edge Γ := Quotient.lift
    (fun g => Quotient.mk (edgeSetoid Γ) ⟨(g⁻¹ • infty, g⁻¹ • ofRat 0), h0 g⟩) (by
      intro g₁ g₂ h
      have h' : g₁⁻¹ * g₂ ∈ Γ := QuotientGroup.leftRel_apply.mp h
      have h'' : g₂⁻¹ * g₁ ∈ Γ := by
        have h3 := Γ.inv_mem h'
        rwa [mul_inv_rev, inv_inv] at h3
      refine Quotient.sound ⟨⟨g₂⁻¹ * g₁, h''⟩, ?_⟩
      change s((g₂⁻¹ * g₁) • g₁⁻¹ • infty, (g₂⁻¹ * g₁) • g₁⁻¹ • ofRat 0) =
        s(g₂⁻¹ • infty, g₂⁻¹ • ofRat 0)
      rw [← mul_smul, ← mul_smul, mul_assoc, mul_inv_cancel, mul_one])
  refine Finite.of_surjective f fun e => ?_
  induction e using Quotient.ind with
  | _ p =>
    obtain ⟨g, hg1, hg2⟩ := exists_smul_infty_zero p.2
    refine ⟨((g⁻¹ : SL(2, ℤ)) : SL(2, ℤ) ⧸ Γ), Quotient.sound ⟨1, ?_⟩⟩
    change s((1 : Γ) • (g⁻¹)⁻¹ • infty, (1 : Γ) • (g⁻¹)⁻¹ • ofRat 0) = s(p.1.1, p.1.2)
    rw [one_smul, one_smul, inv_inv, hg1, hg2]

/-- The Farey triangulation of the upper half plane itself has infinitely many edges: the edges
from the point at infinity to the integers are pairwise different. -/
theorem infinite_edge_bot : Infinite (Edge (⊥ : Subgroup SL(2, ℤ))) := by
  have h0 : ∀ n : ℤ, |det (vec infty) (vec (ofRat n))| = 1 := fun n => by
    rw [vec_infty, vec_ofRat]
    simp [det]
  refine Infinite.of_injective
    (fun n : ℤ => Quotient.mk (edgeSetoid ⊥) ⟨(infty, ofRat n), h0 n⟩) fun n m h => ?_
  obtain ⟨g, hg⟩ := Quotient.exact h
  have hg1 : g = 1 := Subsingleton.elim _ _
  subst hg1
  change s((1 : (⊥ : Subgroup SL(2, ℤ))) • infty, (1 : (⊥ : Subgroup SL(2, ℤ))) • ofRat n) =
    s(infty, ofRat m) at hg
  rw [one_smul, one_smul] at hg
  rcases Sym2.eq_iff.mp hg with ⟨-, h2⟩ | ⟨h1, -⟩
  · exact_mod_cast ofRat_injective h2
  · exact absurd h1.symm (ofRat_ne_infty _)

/-- The Farey triangulation, as an ideal triangulation of the surface uniformised by a subgroup
`Γ` of the modular group without elements of finite order: the cusps are the rational numbers and
the point at infinity, two cusps are joined by an edge when their primitive homogeneous
coordinates have determinant `1` or `-1`, and the edges of the surface are the orbits of these
pairs. -/
noncomputable def fareyTriangulation (Γ : Subgroup SL(2, ℤ)) [IsFareyAction Γ Cusp]
    [Finite (Edge Γ)] : ModelTriangulation Γ Cusp (Edge Γ) :=
  ofFareyLabel (orbitLabel Γ) (orbitLabel_isSome Γ)
    (fun x y => by
      by_cases h : |det (vec x) (vec y)| = 1
      · have h' : |det (vec y) (vec x)| = 1 := by rw [det_swap, abs_neg]; exact h
        rw [orbitLabel_of_abs_det Γ h, orbitLabel_of_abs_det Γ h', Option.some_inj, Quotient.eq]
        exact ⟨1, by rw [one_smul, one_smul]; exact Sym2.eq_swap⟩
      · have h' : ¬ |det (vec y) (vec x)| = 1 := by rw [det_swap, abs_neg]; exact h
        unfold orbitLabel
        rw [dif_neg h, dif_neg h'])
    (fun g x y => by
      by_cases h : |det (vec x) (vec y)| = 1
      · rw [orbitLabel_of_abs_det Γ h, orbitLabel_eq_some_iff]
        exact ⟨g⁻¹, by rw [inv_smul_smul, inv_smul_smul]⟩
      · have h' : ¬ |det (vec (g • x)) (vec (g • y))| = 1 := by
          rw [Subgroup.smul_def, Subgroup.smul_def, abs_det_vec_smul]
          exact h
        unfold orbitLabel
        rw [dif_neg h, dif_neg h'])
    (fun a b c d i h1 h2 => by
      have hcd := (orbitLabel_isSome Γ c d).mp (by rw [h2]; rfl)
      rw [orbitLabel_of_abs_det Γ hcd] at h2
      rw [← Option.some.inj h2] at h1
      exact (orbitLabel_eq_some_iff Γ hcd).mp h1)
    (fun i => by
      induction i using Quotient.ind with
      | _ p => exact ⟨p.1.1, p.1.2, orbitLabel_of_abs_det Γ p.2⟩)

/-- The lifted edges of the Farey triangulation of the surface uniformised by `Γ` are the pairs
of cusps whose primitive homogeneous coordinates have determinant `1` or `-1`. -/
theorem isEdge_fareyTriangulation (Γ : Subgroup SL(2, ℤ)) [IsFareyAction Γ Cusp]
    [Finite (Edge Γ)] (x y : Cusp) :
    (fareyTriangulation Γ).IsEdge s(x, y) ↔ |det (vec x) (vec y)| = 1 :=
  isEdge_ofFareyLabel _ _ _ _ _ _ x y

/-- Two lifted edges of the Farey triangulation of the surface uniformised by `Γ` have the same
index exactly when they are translates of each other under `Γ`. -/
theorem fareyTriangulation_label_eq_iff (Γ : Subgroup SL(2, ℤ)) [IsFareyAction Γ Cusp]
    [Finite (Edge Γ)] {x y a b : Cusp} (h : |det (vec a) (vec b)| = 1) :
    (fareyTriangulation Γ).label s(x, y) = (fareyTriangulation Γ).label s(a, b) ↔
      ∃ g : Γ, s(g • x, g • y) = s(a, b) := by
  unfold fareyTriangulation
  rw [ofFareyLabel_label, ofFareyLabel_label, orbitLabel_of_abs_det Γ h, orbitLabel_eq_some_iff]

/-! ### The sphere with three punctures -/

/-- The kind of a vector: `0` if its second coordinate is even, `1` if its second coordinate is
odd and the first even, `2` if both are odd. The kinds of the primitive homogeneous coordinates
of the cusps are the three punctures of the sphere. -/
def kind (u : ℤ × ℤ) : Fin 3 :=
  if Even u.2 then 0 else if Even u.1 then 1 else 2

/-- Opposite vectors have the same kind. -/
theorem kind_neg (u : ℤ × ℤ) : kind (-u) = kind u := by
  simp [kind]

/-- The fundamental group of the sphere with three punctures preserves the kinds. -/
theorem kind_act {g : SL(2, ℤ)} (hg : g ∈ sanov) (u : ℤ × ℤ) : kind (act g u) = kind u := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩⟩ := mem_sanov.mp hg
  have h1 : Even (act g u).1 ↔ Even u.1 := by
    have e : (act g u).1 = u.1 + 2 * (2 * a * u.1 + b * u.2) := by
      simp only [act]
      linear_combination u.1 * ha + u.2 * hb
    rw [e, Int.even_add]
    simp
  have h2 : Even (act g u).2 ↔ Even u.2 := by
    have e : (act g u).2 = u.2 + 2 * (c * u.1 + 2 * d * u.2) := by
      simp only [act]
      linear_combination u.1 * hc + u.2 * hd
    rw [e, Int.even_add]
    simp
  simp only [kind, h1, h2]

/-- Two vectors of the same kind have an even determinant. -/
theorem even_det_of_kind_eq {u v : ℤ × ℤ} (h : kind u = kind v) : Even (det u v) := by
  by_cases h1 : Even u.1 <;> by_cases h2 : Even u.2 <;> by_cases h3 : Even v.1 <;>
    by_cases h4 : Even v.2 <;>
    simp [kind, det, Int.even_sub, Int.even_mul, h1, h2, h3, h4] at h ⊢

/-- The fundamental group of the sphere with three punctures preserves the kinds of the cusps. -/
theorem kind_vec_smul {g : SL(2, ℤ)} (hg : g ∈ sanov) (x : Cusp) :
    kind (vec (g • x)) = kind (vec x) := by
  rcases vec_smul g x with h | h
  · rw [h, kind_act hg]
  · rw [h, kind_neg, kind_act hg]

/-- The labelling of the pairs of cusps by the edges of the Farey triangulation, seen from the
sphere with three punctures: two cusps are joined by an edge when their primitive homogeneous
coordinates have determinant `1` or `-1`; the two ends of an edge have different kinds, and the
index of the edge is the third kind (the opposite of the sum of the two kinds). -/
def sphereLabel (x y : Cusp) : Option (Fin 3) :=
  if |det (vec x) (vec y)| = 1 then some (-(kind (vec x) + kind (vec y))) else none

/-- The pairs that are edges of the Farey triangulation. -/
theorem sphereLabel_isSome {x y : Cusp} :
    (sphereLabel x y).isSome ↔ |det (vec x) (vec y)| = 1 := by
  simp only [sphereLabel]
  split_ifs with h <;> simp [h]

/-- The pairs of a given index. -/
theorem sphereLabel_eq_some {x y : Cusp} {i : Fin 3} :
    sphereLabel x y = some i ↔
      |det (vec x) (vec y)| = 1 ∧ -(kind (vec x) + kind (vec y)) = i := by
  simp only [sphereLabel]
  split_ifs with h <;> simp [h]

/-- The pairs that are not edges. -/
theorem sphereLabel_eq_none {x y : Cusp} : sphereLabel x y = none ↔ |det (vec x) (vec y)| ≠ 1 := by
  simp only [sphereLabel]
  split_ifs with h <;> simp [h]

/-- The labelling is symmetric. -/
theorem sphereLabel_symm (x y : Cusp) : sphereLabel x y = sphereLabel y x := by
  simp only [sphereLabel, det_swap (vec x) (vec y), abs_neg, add_comm]

/-- The labelling is invariant under the fundamental group of the sphere with three punctures. -/
theorem sphereLabel_smul (g : sanov) (x y : Cusp) :
    sphereLabel (g • x) (g • y) = sphereLabel x y := by
  have h1 := abs_det_vec_smul (g : SL(2, ℤ)) x y
  have h2 := kind_vec_smul g.2 x
  have h3 := kind_vec_smul g.2 y
  simp only [sphereLabel, Subgroup.smul_def, h1, h2, h3]

/-- The edge of the Farey triangulation joining the cusps `∞` and `0`. -/
theorem sphereLabel_infty_zero : sphereLabel infty (ofRat 0) = some 2 := by
  rw [sphereLabel_eq_some, vec_infty, vec_ofRat]
  decide

/-- The edge of the Farey triangulation joining the cusps `∞` and `1`. -/
theorem sphereLabel_infty_one : sphereLabel infty (ofRat 1) = some 1 := by
  rw [sphereLabel_eq_some, vec_infty, vec_ofRat]
  decide

/-- The edge of the Farey triangulation joining the cusps `0` and `1`. -/
theorem sphereLabel_zero_one : sphereLabel (ofRat 0) (ofRat 1) = some 0 := by
  rw [sphereLabel_eq_some, vec_ofRat, vec_ofRat]
  decide

/-- Every index is the index of an edge. -/
theorem sphereLabel_surj (i : Fin 3) : ∃ a b : Cusp, sphereLabel a b = some i := by
  fin_cases i
  · exact ⟨_, _, sphereLabel_zero_one⟩
  · exact ⟨_, _, sphereLabel_infty_one⟩
  · exact ⟨_, _, sphereLabel_infty_zero⟩

/-! ### Transitivity on the edges of a given index -/

/-- A vector with coprime coordinates does not have two even coordinates. -/
theorem not_even_of_isCoprime {u : ℤ × ℤ} (hu : IsCoprime u.1 u.2) : ¬ (Even u.1 ∧ Even u.2) := by
  rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  obtain ⟨r, s, hrs⟩ := hu
  have h2 : (2 : ℤ) ∣ 1 := ⟨r * a + s * b, by rw [ha, hb] at hrs; linear_combination (-1 : ℤ) * hrs⟩
  omega

/-- Two vectors of the same kind with coprime coordinates are congruent modulo `2`. -/
theorem dvd_sub_of_kind_eq {u u' : ℤ × ℤ} (hu : IsCoprime u.1 u.2) (hu' : IsCoprime u'.1 u'.2)
    (h : kind u = kind u') : (2 : ℤ) ∣ u'.1 - u.1 ∧ (2 : ℤ) ∣ u'.2 - u.2 := by
  have h1 := not_even_of_isCoprime hu
  have h2 := not_even_of_isCoprime hu'
  rw [← even_iff_two_dvd, ← even_iff_two_dvd, Int.even_sub, Int.even_sub]
  by_cases e1 : Even u.1 <;> by_cases e2 : Even u.2 <;> by_cases e3 : Even u'.1 <;>
    by_cases e4 : Even u'.2 <;> simp [kind, e1, e2, e3, e4] at h h1 h2 ⊢

/-- Two vectors of determinant `1` have coprime coordinates. -/
theorem isCoprime_of_det_eq_one {p q : ℤ × ℤ} (h : det p q = 1) :
    IsCoprime p.1 p.2 ∧ IsCoprime q.1 q.2 := by
  simp only [det] at h
  exact ⟨⟨q.2, -q.1, by linear_combination h⟩, ⟨-p.2, p.1, by linear_combination h⟩⟩

/-- The matrix of determinant one with given entries. -/
def mk (a b c d : ℤ) (h : a * d - b * c = 1) : SL(2, ℤ) :=
  ⟨!![a, b; c, d], by rw [Matrix.det_fin_two_of]; exact h⟩

@[simp]
theorem mk_apply_zero_zero (a b c d : ℤ) (h : a * d - b * c = 1) : mk a b c d h 0 0 = a := rfl

@[simp]
theorem mk_apply_zero_one (a b c d : ℤ) (h : a * d - b * c = 1) : mk a b c d h 0 1 = b := rfl

@[simp]
theorem mk_apply_one_zero (a b c d : ℤ) (h : a * d - b * c = 1) : mk a b c d h 1 0 = c := rfl

@[simp]
theorem mk_apply_one_one (a b c d : ℤ) (h : a * d - b * c = 1) : mk a b c d h 1 1 = d := rfl

/-- Two bases of determinant `1` with vectors of the same kinds are exchanged, up to a common
sign, by an element of the fundamental group of the sphere with three punctures. -/
theorem exists_mem_sanov_act_eq {u v u' v' : ℤ × ℤ} (h : det u v = 1) (h' : det u' v' = 1)
    (hk : kind u = kind u') (hk' : kind v = kind v') :
    ∃ g ∈ sanov, (act g u = u' ∧ act g v = v') ∨ (act g u = -u' ∧ act g v = -v') := by
  obtain ⟨hu, hv⟩ := isCoprime_of_det_eq_one h
  obtain ⟨hu', hv'⟩ := isCoprime_of_det_eq_one h'
  obtain ⟨⟨p1, hp1⟩, ⟨p2, hp2⟩⟩ := dvd_sub_of_kind_eq hu hu' hk
  obtain ⟨⟨q1, hq1⟩, ⟨q2, hq2⟩⟩ := dvd_sub_of_kind_eq hv hv' hk'
  simp only [det] at h h'
  have hdet : (u'.1 * v.2 - v'.1 * u.2) * (v'.2 * u.1 - u'.2 * v.1) -
      (v'.1 * u.1 - u'.1 * v.1) * (u'.2 * v.2 - v'.2 * u.2) = 1 := by
    linear_combination (u'.1 * v'.2 - u'.2 * v'.1) * h + h'
  have e00 : u'.1 * v.2 - v'.1 * u.2 - 1 = 2 * (p1 * v.2 - q1 * u.2) := by
    linear_combination h + v.2 * hp1 - u.2 * hq1
  have e11 : v'.2 * u.1 - u'.2 * v.1 - 1 = 2 * (q2 * u.1 - p2 * v.1) := by
    linear_combination h + u.1 * hq2 - v.1 * hp2
  have e01 : v'.1 * u.1 - u'.1 * v.1 = 2 * (q1 * u.1 - p1 * v.1) := by
    linear_combination u.1 * hq1 - v.1 * hp1
  have e10 : u'.2 * v.2 - v'.2 * u.2 = 2 * (p2 * v.2 - q2 * u.2) := by
    linear_combination v.2 * hp2 - u.2 * hq2
  generalize p1 * v.2 - q1 * u.2 = A at e00
  generalize q2 * u.1 - p2 * v.1 = D at e11
  generalize q1 * u.1 - p1 * v.1 = B at e01
  generalize p2 * v.2 - q2 * u.2 = C at e10
  have hAD : A + D = 2 * (B * C - A * D) := by
    have e00' : u'.1 * v.2 - v'.1 * u.2 = 1 + 2 * A := by linear_combination e00
    have e11' : v'.2 * u.1 - u'.2 * v.1 = 1 + 2 * D := by linear_combination e11
    rw [e00', e11', e01, e10] at hdet
    linarith
  by_cases hA : Even A
  · obtain ⟨A', hA'⟩ := hA
    refine ⟨mk _ _ _ _ hdet, ?_, Or.inl ⟨?_, ?_⟩⟩
    · rw [mem_sanov]
      simp only [mk_apply_zero_zero, mk_apply_zero_one, mk_apply_one_zero, mk_apply_one_one]
      refine ⟨⟨A', by omega⟩, ⟨B, e01⟩, ⟨C, e10⟩, ⟨B * C - A * D - A', by omega⟩⟩
    · simp only [act, mk_apply_zero_zero, mk_apply_zero_one, mk_apply_one_zero, mk_apply_one_one]
      ext
      · simp only
        linear_combination u'.1 * h
      · simp only
        linear_combination u'.2 * h
    · simp only [act, mk_apply_zero_zero, mk_apply_zero_one, mk_apply_one_zero, mk_apply_one_one]
      ext
      · simp only
        linear_combination v'.1 * h
      · simp only
        linear_combination v'.2 * h
  · obtain ⟨A', hA'⟩ := Int.not_even_iff_odd.mp hA
    have hdet' : (-(u'.1 * v.2 - v'.1 * u.2)) * (-(v'.2 * u.1 - u'.2 * v.1)) -
        (-(v'.1 * u.1 - u'.1 * v.1)) * (-(u'.2 * v.2 - v'.2 * u.2)) = 1 := by
      linear_combination hdet
    refine ⟨mk _ _ _ _ hdet', ?_, Or.inr ⟨?_, ?_⟩⟩
    · rw [mem_sanov]
      simp only [mk_apply_zero_zero, mk_apply_zero_one, mk_apply_one_zero, mk_apply_one_one]
      refine ⟨⟨-(A' + 1), by omega⟩, ⟨-B, by omega⟩, ⟨-C, by omega⟩,
        ⟨-(B * C - A * D - A'), by omega⟩⟩
    · simp only [act, mk_apply_zero_zero, mk_apply_zero_one, mk_apply_one_zero, mk_apply_one_one]
      ext
      · simp only [Prod.fst_neg]
        linear_combination (-u'.1) * h
      · simp only [Prod.snd_neg]
        linear_combination (-u'.2) * h
    · simp only [act, mk_apply_zero_zero, mk_apply_zero_one, mk_apply_one_zero, mk_apply_one_one]
      ext
      · simp only [Prod.fst_neg]
        linear_combination (-v'.1) * h
      · simp only [Prod.snd_neg]
        linear_combination (-v'.2) * h

/-- For an edge of the Farey triangulation, homogeneous coordinates of the second end that form
a basis of determinant `1` with the primitive coordinates of the first end. -/
theorem exists_det_eq_one {a b : Cusp} (h : |det (vec a) (vec b)| = 1) :
    ∃ v : ℤ × ℤ, det (vec a) v = 1 ∧ ofVec v = b ∧ kind v = kind (vec b) := by
  rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp h with h1 | h1
  · exact ⟨vec b, h1, ofVec_vec b, rfl⟩
  · refine ⟨-vec b, ?_, ?_, kind_neg _⟩
    · rw [det_neg_right, h1, neg_neg]
    · rw [ofVec_neg, ofVec_vec]

/-- Two edges of the Farey triangulation whose ends have the same kinds are exchanged by an
element of the fundamental group of the sphere with three punctures. -/
theorem exists_mem_sanov_smul_eq {a b c d : Cusp} (hab : |det (vec a) (vec b)| = 1)
    (hcd : |det (vec c) (vec d)| = 1) (hk : kind (vec a) = kind (vec c))
    (hk' : kind (vec b) = kind (vec d)) : ∃ g ∈ sanov, g • a = c ∧ g • b = d := by
  obtain ⟨v, hv, hvb, hkv⟩ := exists_det_eq_one hab
  obtain ⟨v', hv', hvd, hkv'⟩ := exists_det_eq_one hcd
  obtain ⟨g, hg, h⟩ := exists_mem_sanov_act_eq hv hv' hk (by rw [hkv, hkv', hk'])
  have hv0 : v ≠ 0 := ne_zero_of_isCoprime (isCoprime_of_det_eq_one hv).2
  refine ⟨g, hg, ?_, ?_⟩
  · rw [smul_def]
    rcases h with ⟨h1, -⟩ | ⟨h1, -⟩
    · rw [h1, ofVec_vec]
    · rw [h1, ofVec_neg, ofVec_vec]
  · rw [← hvb, smul_ofVec g hv0]
    rcases h with ⟨-, h2⟩ | ⟨-, h2⟩
    · rw [h2, hvd]
    · rw [h2, ofVec_neg, hvd]

/-- The two ends of an edge of the Farey triangulation have different kinds. -/
theorem kind_ne_of_abs_det_eq_one {a b : Cusp} (h : |det (vec a) (vec b)| = 1) :
    kind (vec a) ≠ kind (vec b) := by
  intro hk
  obtain ⟨r, hr⟩ := even_det_of_kind_eq hk
  rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp h with h1 | h1 <;> omega

/-- Two edges of the Farey triangulation with the same index are translates of each other under
the fundamental group of the sphere with three punctures. -/
theorem sphereLabel_orbit (a b c d : Cusp) (i : Fin 3) (h1 : sphereLabel a b = some i)
    (h2 : sphereLabel c d = some i) : ∃ g : sanov, s(g • a, g • b) = s(c, d) := by
  rw [sphereLabel_eq_some] at h1 h2
  obtain ⟨h1, h1'⟩ := h1
  obtain ⟨h2, h2'⟩ := h2
  have key : ∀ x y x' y' : Fin 3, x ≠ y → x' ≠ y' → -(x + y) = -(x' + y') →
      (x = x' ∧ y = y') ∨ (x = y' ∧ y = x') := by decide
  rcases key _ _ _ _ (kind_ne_of_abs_det_eq_one h1) (kind_ne_of_abs_det_eq_one h2)
    (h1'.trans h2'.symm) with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · obtain ⟨g, hg, h3, h4⟩ := exists_mem_sanov_smul_eq h1 h2 e1 e2
    refine ⟨⟨g, hg⟩, ?_⟩
    rw [Subgroup.mk_smul, Subgroup.mk_smul, h3, h4]
  · have h2s : |det (vec d) (vec c)| = 1 := by rw [det_swap, abs_neg]; exact h2
    obtain ⟨g, hg, h3, h4⟩ := exists_mem_sanov_smul_eq h1 h2s e1 e2
    refine ⟨⟨g, hg⟩, ?_⟩
    rw [Subgroup.mk_smul, Subgroup.mk_smul, h3, h4]
    exact Sym2.eq_swap

/-- The Farey triangulation, as an ideal triangulation of the sphere with three punctures with
its three edges indexed: the cusps are the rational numbers and the point at infinity, the group
is the fundamental group of the sphere with three punctures, two cusps are joined by an edge when
their primitive homogeneous coordinates have determinant `1` or `-1`, and the three edges of the
surface are the three classes of such pairs. -/
noncomputable def thricePuncturedSphere :
    ModelTriangulation sanov Cusp (Fin 3) :=
  ofFareyLabel sphereLabel (fun _ _ => sphereLabel_isSome) sphereLabel_symm sphereLabel_smul
    sphereLabel_orbit sphereLabel_surj

/-- The index of a pair of cusps in the Farey triangulation. -/
theorem thricePuncturedSphere_label (x y : Cusp) :
    thricePuncturedSphere.label s(x, y) = sphereLabel x y :=
  rfl

/-! ### Faces, corners and diagonal exchanges of the Farey triangulation -/

/-- The cusp at infinity and two rational cusps in increasing order are in counterclockwise
order. -/
theorem sbtw_infty_ofRat {r s : ℚ} (h : r < s) : sbtw infty (ofRat r) (ofRat s) :=
  sbtw_iff.mpr (Or.inr (Or.inl ⟨ofRat_lt_ofRat.mpr h, ofRat_lt_infty s⟩))

/-- The edge of the Farey triangulation joining the cusps `∞` and `2`. -/
theorem sphereLabel_infty_two : sphereLabel infty (ofRat 2) = some 2 := by
  rw [sphereLabel_eq_some, vec_infty, vec_ofRat]
  decide

/-- The edge of the Farey triangulation joining the cusps `1` and `2`. -/
theorem sphereLabel_one_two : sphereLabel (ofRat 1) (ofRat 2) = some 0 := by
  rw [sphereLabel_eq_some, vec_ofRat, vec_ofRat]
  decide

/-- The corners of the Farey triangulation between two edges, in terms of the labelling. -/
theorem mem_cornerSet_thricePuncturedSphere {i j : Fin 3} {v x y : Cusp} :
    (v, x, y) ∈ thricePuncturedSphere.cornerSet i j ↔
      sbtw v x y ∧ sphereLabel v x = some i ∧ sphereLabel v y = some j ∧ (sphereLabel x y).isSome :=
  Iff.rfl

/-- The kinds of the three cusps of a corner of the Farey triangulation between the edges `i`
and `j`: the two edges are different, and each cusp has the kind that is the index of the
opposite side. -/
theorem kind_of_mem_cornerSet {i j : Fin 3} {v x y : Cusp}
    (h : (v, x, y) ∈ thricePuncturedSphere.cornerSet i j) :
    i ≠ j ∧ kind (vec v) = -(i + j) ∧ kind (vec x) = j ∧ kind (vec y) = i := by
  rw [mem_cornerSet_thricePuncturedSphere, sphereLabel_eq_some, sphereLabel_eq_some,
    sphereLabel_isSome] at h
  obtain ⟨-, h1, h2, h3⟩ := h
  have key : ∀ a b c i j : Fin 3, a ≠ b → a ≠ c → b ≠ c → -(a + b) = i → -(a + c) = j →
      i ≠ j ∧ a = -(i + j) ∧ b = j ∧ c = i := by decide
  exact key _ _ _ _ _ (kind_ne_of_abs_det_eq_one h1.1) (kind_ne_of_abs_det_eq_one h2.1)
    (kind_ne_of_abs_det_eq_one h3) h1.2 h2.2

/-- Two different edges of the Farey triangulation bound a corner. -/
theorem cornerSet_thricePuncturedSphere_nonempty {i j : Fin 3} (hij : i ≠ j) :
    (thricePuncturedSphere.cornerSet i j).Nonempty := by
  have h01 : (0 : ℚ) < 1 := by norm_num
  have h12 : (1 : ℚ) < 2 := by norm_num
  have e1 := sphereLabel_infty_zero
  have e2 := sphereLabel_infty_one
  have e3 := sphereLabel_zero_one
  have e4 := sphereLabel_infty_two
  have e5 := sphereLabel_one_two
  have e1' := (sphereLabel_symm (ofRat 0) infty).trans e1
  have e2' := (sphereLabel_symm (ofRat 1) infty).trans e2
  have e3' := (sphereLabel_symm (ofRat 1) (ofRat 0)).trans e3
  have e4' := (sphereLabel_symm (ofRat 2) infty).trans e4
  have e5' := (sphereLabel_symm (ofRat 2) (ofRat 1)).trans e5
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact ⟨(ofRat 1, ofRat 2, infty), mem_cornerSet_thricePuncturedSphere.mpr
      ⟨(sbtw_infty_ofRat h12).cyclic_left, e5, e2', by rw [e4']; rfl⟩⟩
  · exact ⟨(ofRat 0, ofRat 1, infty), mem_cornerSet_thricePuncturedSphere.mpr
      ⟨(sbtw_infty_ofRat h01).cyclic_left, e3, e1', by rw [e2']; rfl⟩⟩
  · exact ⟨(ofRat 1, infty, ofRat 0), mem_cornerSet_thricePuncturedSphere.mpr
      ⟨(sbtw_infty_ofRat h01).cyclic_right, e2', e3', by rw [e1]; rfl⟩⟩
  · exact absurd rfl hij
  · exact ⟨(infty, ofRat 1, ofRat 2), mem_cornerSet_thricePuncturedSphere.mpr
      ⟨sbtw_infty_ofRat h12, e2, e4, by rw [e5]; rfl⟩⟩
  · exact ⟨(ofRat 2, infty, ofRat 1), mem_cornerSet_thricePuncturedSphere.mpr
      ⟨(sbtw_infty_ofRat h12).cyclic_right, e4', e5', by rw [e2]; rfl⟩⟩
  · exact ⟨(infty, ofRat 0, ofRat 1), mem_cornerSet_thricePuncturedSphere.mpr
      ⟨sbtw_infty_ofRat h01, e1, e2, by rw [e3]; rfl⟩⟩
  · exact absurd rfl hij

/-- The sphere with three punctures has two faces, and each of them has one corner between two
given different edges, in one order for the first face and in the other order for the second:
the number of corners from an edge to a different edge is `1`, and no corner has twice the same
edge. -/
theorem cornerCount_thricePuncturedSphere (i j : Fin 3) :
    thricePuncturedSphere.cornerCount i j = if i = j then 0 else 1 := by
  rw [IdealTriangulation.cornerCount_eq]
  split_ifs with hij
  · have h0 : thricePuncturedSphere.cornerSet i j = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro ⟨v, x, y⟩ h
      exact (kind_of_mem_cornerSet h).1 hij
    rw [h0, Set.image_empty, Set.ncard_empty]
  · obtain ⟨⟨v, x, y⟩, hp⟩ := cornerSet_thricePuncturedSphere_nonempty hij
    have h1 : tripleOrbit sanov '' thricePuncturedSphere.cornerSet i j =
        {tripleOrbit sanov (v, x, y)} := by
      apply Set.Subset.antisymm
      · rintro _ ⟨⟨v', x', y'⟩, hq, rfl⟩
        rw [Set.mem_singleton_iff, tripleOrbit_eq_iff]
        obtain ⟨-, k1, k2, -⟩ := kind_of_mem_cornerSet hq
        obtain ⟨-, k1', k2', -⟩ := kind_of_mem_cornerSet hp
        have hq' := mem_cornerSet_thricePuncturedSphere.mp hq
        have hp' := mem_cornerSet_thricePuncturedSphere.mp hp
        obtain ⟨g, hg, h1, h2⟩ := exists_mem_sanov_smul_eq (sphereLabel_eq_some.mp hq'.2.1).1
          (sphereLabel_eq_some.mp hp'.2.1).1 (k1.trans k1'.symm) (k2.trans k2'.symm)
        have hgq := (thricePuncturedSphere.smul_mem_cornerSet_iff (⟨g, hg⟩ : sanov)).mpr hq
        rw [Subgroup.mk_smul, Subgroup.mk_smul, Subgroup.mk_smul, h1, h2,
          IdealTriangulation.mem_cornerSet_iff] at hgq
        have hp'' := (IdealTriangulation.mem_cornerSet_iff _).mp hp
        refine ⟨⟨g, hg⟩, h1, h2, ?_⟩
        rw [Subgroup.mk_smul]
        refine thricePuncturedSphere.corner_unique hgq.1 hp''.1 hgq.2.2.2 ?_ hp''.2.2.2 ?_
        · rw [Sym2.eq_swap]
          exact thricePuncturedSphere.isEdge_of_label_eq_some hgq.2.2.1
        · rw [Sym2.eq_swap]
          exact thricePuncturedSphere.isEdge_of_label_eq_some hp''.2.2.1
      · rintro _ rfl
        exact ⟨_, hp, rfl⟩
    rw [h1, Set.ncard_singleton]

/-- The adjacency matrix of the Farey triangulation of the sphere with three punctures
vanishes: two edges bound two corners, one in each order. -/
theorem adjacency_thricePuncturedSphere (i j : Fin 3) :
    thricePuncturedSphere.adjacency i j = 0 := by
  unfold IdealTriangulation.adjacency
  rw [cornerCount_thricePuncturedSphere, cornerCount_thricePuncturedSphere]
  by_cases hij : i = j
  · simp [hij]
  · simp [hij, Ne.symm hij]

/-- The primitive homogeneous coordinates of the cusp `1/2`. -/
theorem vec_half : vec (ofRat (1 / 2)) = (1, 2) := by
  rw [vec_ofRat]
  norm_num

/-- The edge of the Farey triangulation joining the cusps `0` and `1/2`. -/
theorem sphereLabel_zero_half : sphereLabel (ofRat 0) (ofRat (1 / 2)) = some 2 := by
  rw [sphereLabel_eq_some, vec_half, vec_ofRat]
  decide

/-- The edge of the Farey triangulation joining the cusps `1/2` and `1`. -/
theorem sphereLabel_half_one : sphereLabel (ofRat (1 / 2)) (ofRat 1) = some 1 := by
  rw [sphereLabel_eq_some, vec_half, vec_ofRat]
  decide

/-- The cusps `∞` and `1/2` are not joined by an edge of the Farey triangulation. -/
theorem sphereLabel_infty_half : sphereLabel infty (ofRat (1 / 2)) = none := by
  rw [sphereLabel_eq_none, vec_infty, vec_half]
  decide

/-- A pair of cusps with an index is an edge of the Farey triangulation. -/
theorem isEdge_of_sphereLabel {x y : Cusp} {i : Fin 3} (h : sphereLabel x y = some i) :
    thricePuncturedSphere.IsEdge s(x, y) :=
  thricePuncturedSphere.isEdge_of_label_eq_some h

/-- The two faces of the Farey triangulation along the edge from `0` to `1` form the square with
vertices `∞`, `0`, `1/2`, `1`. -/
theorem isLiftedSquare_thricePuncturedSphere :
    thricePuncturedSphere.IsLiftedSquare infty (ofRat 0) (ofRat (1 / 2)) (ofRat 1) :=
  ⟨sbtw_infty_ofRat (by norm_num), (sbtw_infty_ofRat (by norm_num)).cyclic_left,
    isEdge_of_sphereLabel sphereLabel_infty_zero, isEdge_of_sphereLabel sphereLabel_zero_half,
    isEdge_of_sphereLabel sphereLabel_half_one,
    isEdge_of_sphereLabel ((sphereLabel_symm _ _).trans sphereLabel_infty_one),
    isEdge_of_sphereLabel sphereLabel_zero_one⟩

/-- The Farey triangulation of the sphere with three punctures has a diagonal exchange at the
edge of index `0`: in the new triangulation, the edge of index `0` joins the cusps `∞` and
`1/2`. -/
theorem exists_isFlip_thricePuncturedSphere :
    ∃ T' : ModelTriangulation sanov Cusp (Fin 3),
      thricePuncturedSphere.IsFlip T' 0 ∧ T'.label s(infty, ofRat (1 / 2)) = some 0 := by
  refine isLiftedSquare_thricePuncturedSphere.exists_isFlip ?_ ?_ ?_ ?_ ?_
  · exact sphereLabel_zero_one
  · rw [thricePuncturedSphere_label, sphereLabel_infty_zero]; decide
  · rw [thricePuncturedSphere_label, sphereLabel_zero_half]; decide
  · rw [thricePuncturedSphere_label, sphereLabel_half_one]; decide
  · rw [thricePuncturedSphere_label, sphereLabel_symm, sphereLabel_infty_one]; decide

/-! ### The three punctures -/

/-- Two vectors with an odd determinant have different kinds. -/
theorem kind_ne_of_odd_det {u v : ℤ × ℤ} (h : Odd (det u v)) : kind u ≠ kind v :=
  fun hk => (Int.not_even_iff_odd.mpr h) (even_det_of_kind_eq hk)

/-- A vector with coprime coordinates is completed to a basis of determinant `1` by a vector of
any other kind. -/
theorem exists_det_eq_one_of_kind_ne {u : ℤ × ℤ} (hu : IsCoprime u.1 u.2) {k : Fin 3}
    (hk : k ≠ kind u) : ∃ v : ℤ × ℤ, det u v = 1 ∧ kind v = k := by
  obtain ⟨r, s, hrs⟩ := hu
  have h1 : det u (-s, r) = 1 := by
    simp only [det]
    linear_combination hrs
  have h2 : det u (-s + u.1, r + u.2) = 1 := by
    simp only [det]
    linear_combination hrs
  have h3 : det (-s, r) (-s + u.1, r + u.2) = -1 := by
    simp only [det]
    linear_combination (-1 : ℤ) * hrs
  have n1 : kind u ≠ kind (-s, r) := kind_ne_of_odd_det (by rw [h1]; decide)
  have n2 : kind u ≠ kind (-s + u.1, r + u.2) := kind_ne_of_odd_det (by rw [h2]; decide)
  have n3 : kind (-s, r) ≠ kind (-s + u.1, r + u.2) := kind_ne_of_odd_det (by rw [h3]; decide)
  have key : ∀ a b c k : Fin 3, a ≠ b → a ≠ c → b ≠ c → k ≠ a → b = k ∨ c = k := by decide
  rcases key _ _ _ _ n1 n2 n3 hk with h | h
  · exact ⟨_, h1, h⟩
  · exact ⟨_, h2, h⟩

/-- Two cusps are in the same orbit of the fundamental group of the sphere with three punctures
exactly when they have the same kind. -/
theorem exists_smul_eq_iff (a b : Cusp) :
    (∃ g : sanov, g • a = b) ↔ kind (vec a) = kind (vec b) := by
  constructor
  · rintro ⟨g, rfl⟩
    exact (kind_vec_smul g.2 a).symm
  · intro h
    have hk : kind (vec a) + 1 ≠ kind (vec a) := by
      have key : ∀ k : Fin 3, k + 1 ≠ k := by decide
      exact key _
    obtain ⟨v, hv, hkv⟩ := exists_det_eq_one_of_kind_ne (isCoprime_vec a) hk
    obtain ⟨v', hv', hkv'⟩ := exists_det_eq_one_of_kind_ne (isCoprime_vec b) (h ▸ hk)
    obtain ⟨g, hg, hgu⟩ := exists_mem_sanov_act_eq hv hv' h (by rw [hkv, hkv', h])
    refine ⟨⟨g, hg⟩, ?_⟩
    rw [Subgroup.mk_smul, smul_def]
    rcases hgu with ⟨h1, -⟩ | ⟨h1, -⟩
    · rw [h1, ofVec_vec]
    · rw [h1, ofVec_neg, ofVec_vec]

/-- The surface has three punctures: the cusps form three orbits under the fundamental group of
the sphere with three punctures. -/
theorem card_orbits : Nat.card (MulAction.orbitRel.Quotient sanov Cusp) = 3 := by
  have hwd : ∀ a b : Cusp, (MulAction.orbitRel sanov Cusp).r a b →
      kind (vec a) = kind (vec b) := by
    rintro a b ⟨g, rfl⟩
    exact kind_vec_smul g.2 b
  have hf : Function.Bijective
      (Quotient.lift (s := MulAction.orbitRel sanov Cusp) (fun a => kind (vec a)) hwd) := by
    constructor
    · intro x y
      induction x using Quotient.ind with
      | _ a =>
        induction y using Quotient.ind with
        | _ b =>
          intro h
          obtain ⟨g, hg⟩ := (exists_smul_eq_iff b a).mpr h.symm
          exact Quotient.sound (s := MulAction.orbitRel sanov Cusp) ⟨g, hg⟩
    · intro k
      fin_cases k
      · exact ⟨Quotient.mk _ infty, rfl⟩
      · exact ⟨Quotient.mk _ (ofRat 0), rfl⟩
      · exact ⟨Quotient.mk _ (ofRat 1), rfl⟩
  rw [Nat.card_congr (Equiv.ofBijective _ hf), Nat.card_fin]

end Modular

end FareySet
