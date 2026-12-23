/-
Tests for transverse links, transverse isotopy and the self-linking number.
-/
import Canon.Knot.Transverse
import Canon.Knot.Transverse.BraidAxis
import Canon.Knot.SelfLinking
import Canon.Lemmas.Knot.ContactPushoff
import Canon.Lemmas.Knot.FamilyThrough
import Canon.Lemmas.Knot.ShiftedCircles
import Canon.Lemmas.Knot.TwistedPair

/-!
# Tests for transverse links

The contact form is evaluated and shown to be contact; circles about the axis and suitably tilted
circles beside it are transverse, others are not; transverse isotopy is an equivalence relation on
transverse links that implies equivalence; every transverse link has exactly one self-linking
number, an invariant of transverse isotopy, with the value `-1` on the unit circle.
-/

namespace Knot

open scoped Manifold ContDiff

namespace TransverseSanity

variable {n : ℕ}

/-! ### The contact form -/

/-- At the point `(2, 3, 5)` the form takes the values `-3, 2, 1` on the coordinate vectors. -/
theorem standardContactForm_values :
    standardContactForm !₂[2, 3, 5] !₂[1, 0, 0] = -3 ∧
      standardContactForm !₂[2, 3, 5] !₂[0, 1, 0] = 2 ∧
      standardContactForm !₂[2, 3, 5] !₂[0, 0, 1] = 1 := by
  simp [standardContactForm_apply]

/-- In cylindrical coordinates the form is `dz + r² dθ`. -/
theorem standardContactForm_cylindrical (r θ z a b c : ℝ) :
    standardContactForm !₂[r * Real.cos θ, r * Real.sin θ, z]
      !₂[a * Real.cos θ - b * (r * Real.sin θ), a * Real.sin θ + b * (r * Real.cos θ), c] =
      c + r ^ 2 * b := by
  simp [standardContactForm_apply]
  linear_combination (r ^ 2 * b) * Real.sin_sq_add_cos_sq θ

/-- The exterior derivative of the form on two vectors, and the contact condition: `α ∧ dα` is
twice the volume form, at every point. -/
theorem standardContactForm_wedge_derivative (p : EuclideanSpace ℝ (Fin 3)) :
    let dα : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ := fun u v =>
      deriv (fun s : ℝ => standardContactForm (p + s • u) v) 0 -
        deriv (fun s : ℝ => standardContactForm (p + s • v) u) 0
    standardContactForm p !₂[1, 0, 0] * dα !₂[0, 1, 0] !₂[0, 0, 1] +
        standardContactForm p !₂[0, 1, 0] * dα !₂[0, 0, 1] !₂[1, 0, 0] +
        standardContactForm p !₂[0, 0, 1] * dα !₂[1, 0, 0] !₂[0, 1, 0] = 2 := by
  simp [standardContactForm_apply]
  norm_num

/-! ### Transverse links -/

/-- The form on the velocity of the circle `(c + r cos t, r sin t, a sin t)`. -/
theorem standardContactForm_inclinedCircle (c r a : ℝ) (hr : r ≠ 0) (i : Fin 1) (t : ℝ) :
    standardContactForm (inclinedCircle c r a hr i t) (deriv (inclinedCircle c r a hr i) t) =
      r ^ 2 + (a + c * r) * Real.cos t := by
  rw [deriv_inclinedCircle, standardContactForm_apply]
  simp [inclinedCurve]
  linear_combination r ^ 2 * Real.sin_sq_add_cos_sq t

/-- The circle `(c + r cos t, r sin t, a sin t)` is transverse when `|a + c r| < r²`. -/
theorem isTransverse_inclinedCircle (c r a : ℝ) (hr : r ≠ 0) (h : |a + c * r| < r ^ 2) :
    (inclinedCircle c r a hr).IsTransverse := by
  intro i t
  rw [standardContactForm_inclinedCircle]
  have h1 : |(a + c * r) * Real.cos t| ≤ |a + c * r| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one t)
  linarith [neg_abs_le ((a + c * r) * Real.cos t)]

/-- Example. The unit circle of the plane, counterclockwise, is transverse. -/
theorem isTransverse_unknot : Knot.unknot.IsTransverse := by
  rw [← inclinedCircle_eq_unknot]
  exact isTransverse_inclinedCircle 0 1 0 one_ne_zero (by norm_num)

/-- Example. A tilted circle beside the axis is transverse, and it is no closed braid. -/
theorem isTransverse_beside :
    (inclinedCircle 3 1 (-3) one_ne_zero).IsTransverse ∧
      ¬ (inclinedCircle 3 1 (-3) one_ne_zero).IsClosedBraidAboutAxis := by
  refine ⟨isTransverse_inclinedCircle 3 1 (-3) one_ne_zero (by norm_num), fun h => ?_⟩
  have h0 := h 0 Real.pi
  rw [deriv_inclinedCircle] at h0
  norm_num [inclinedCurve] at h0

/-- Non-example. A closed braid that is too steep is not transverse. -/
theorem not_isTransverse_steep :
    (inclinedCircle 0 1 5 one_ne_zero).IsClosedBraidAboutAxis ∧
      ¬ (inclinedCircle 0 1 5 one_ne_zero).IsTransverse := by
  refine ⟨fun i t => ?_, fun h => ?_⟩
  · rw [deriv_inclinedCircle]
    simp [inclinedCurve]
    nlinarith [Real.sin_sq_add_cos_sq t]
  · have h0 := h 0 Real.pi
    rw [standardContactForm_inclinedCircle] at h0
    norm_num at h0

/-- Non-example. A horizontal circle beside the axis is not transverse. -/
theorem not_isTransverse_horizontal_beside :
    ¬ (inclinedCircle 3 1 0 one_ne_zero).IsTransverse := by
  intro h
  have h0 := h 0 Real.pi
  rw [standardContactForm_inclinedCircle] at h0
  norm_num at h0

/-- Non-example. The unit circle run clockwise is transverse with the wrong orientation, hence
not transverse. -/
theorem not_isTransverse_reverse : ¬ Knot.unknot.reverse.IsTransverse := by
  intro h
  have h0 := h 0 0
  have hfun : (Knot.unknot.reverse 0 : ℝ → EuclideanSpace ℝ (Fin 3)) =
      fun t => unknot 0 (-t) :=
    funext fun _ => rfl
  rw [hfun, deriv_comp_neg] at h0
  rw [show (Knot.unknot 0 : ℝ → EuclideanSpace ℝ (Fin 3)) = unknotCurve from rfl] at h0
  norm_num [standardContactForm_apply, unknotCurve, (hasDerivAt_unknotCurve 0).deriv] at h0
  simp at h0
  linarith

/-- Renumbering the components does not change transversality. -/
theorem isTransverse_reindex {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (h : L.IsTransverse)
    (σ : Equiv.Perm (Fin n)) :
    (L.reindex σ).IsTransverse := fun i => h (σ i)

/-- Increasing changes of parameter preserve transversality. -/
theorem isTransverse_reparam {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (h : L.IsTransverse)
    (φ : Fin n → ℝ → ℝ)
    (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) (hpos : ∀ i t, 0 < deriv (φ i) t)
    (hper : ∀ i t, φ i (t + 2 * Real.pi) = φ i t + 2 * Real.pi) :
    (L.reparam φ hφ hpos hper).IsTransverse := by
  intro i t
  have hd : HasDerivAt (L i ∘ φ i) (deriv (φ i) t • deriv (L i) (φ i t)) t :=
    (((L.contDiff i).differentiable (by simp)) (φ i t)).hasDerivAt.scomp t
      (((hφ i).differentiable (by simp)) t).hasDerivAt
  have e : ((L.reparam φ hφ hpos hper) i : ℝ → EuclideanSpace ℝ (Fin 3)) = L i ∘ φ i :=
    funext fun _ => rfl
  rw [e, hd.deriv, map_smul, smul_eq_mul]
  exact mul_pos (hpos i t) (h i (φ i t))

/-! ### Transverse isotopy -/

/-- A family through transverse links gives a transverse isotopy. -/
theorem transverselyIsotopic_of_joinedThrough {L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (h : Link.JoinedThrough Link.IsTransverse L L') : L.TransverselyIsotopic L' := by
  obtain ⟨F, hF, h0, h1, hP⟩ := h
  exact ⟨1, F, hF, h0, h1, hP⟩

/-- Both ends of a transverse isotopy are transverse. -/
theorem isTransverse_of_transverselyIsotopic {L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (h : L.TransverselyIsotopic L') : L.IsTransverse ∧ L'.IsTransverse := by
  obtain ⟨σ, F, -, h0, h1, hF⟩ := h
  refine ⟨?_, h1 ▸ hF 1⟩
  have := isTransverse_reindex (h0 ▸ hF 0) σ⁻¹
  rwa [Link.reindex_reindex, mul_inv_cancel] at this

/-- Transverse isotopy is reflexive on transverse links. -/
theorem transverselyIsotopic_refl {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (h : L.IsTransverse) :
    L.TransverselyIsotopic L :=
  transverselyIsotopic_of_joinedThrough (.refl h)

/-- Transverse isotopy is symmetric. -/
theorem transverselyIsotopic_symm {L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (h : L.TransverselyIsotopic L') :
    L'.TransverselyIsotopic L := by
  obtain ⟨σ, F, hF, h0, h1, hP⟩ := h
  have hj : Link.JoinedThrough (Link.IsTransverse (n := n)) (L.reindex σ) L' :=
    ⟨F, hF, h0, h1, hP⟩
  obtain ⟨G, hG, g0, g1, gP⟩ :=
    Link.JoinedThrough.reindex (P := Link.IsTransverse (n := n)) σ⁻¹
      (fun K hK => isTransverse_reindex hK σ⁻¹) hj.symm
  rw [Link.reindex_reindex, mul_inv_cancel, Link.reindex_one] at g1
  exact ⟨σ⁻¹, G, hG, g0, g1, gP⟩

/-- Transverse isotopy is transitive. -/
theorem transverselyIsotopic_trans {L L' L'' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (h : L.TransverselyIsotopic L')
    (h' : L'.TransverselyIsotopic L'') : L.TransverselyIsotopic L'' := by
  obtain ⟨σ, F, hF, h0, h1, hP⟩ := h
  obtain ⟨τ, G, hG, g0, g1, gP⟩ := h'
  have hj : Link.JoinedThrough (Link.IsTransverse (n := n)) (L.reindex σ) L' :=
    ⟨F, hF, h0, h1, hP⟩
  have hk : Link.JoinedThrough (Link.IsTransverse (n := n)) (L'.reindex τ) L'' :=
    ⟨G, hG, g0, g1, gP⟩
  obtain ⟨H, hH, e0, e1, eP⟩ :=
    (Link.JoinedThrough.reindex (P := Link.IsTransverse (n := n)) τ
      (fun K hK => isTransverse_reindex hK τ) hj).trans hk
  rw [Link.reindex_reindex] at e0
  exact ⟨σ * τ, H, hH, e0, e1, eP⟩

/-- Components are unnumbered: a renumbering is a transverse isotopy. -/
theorem transverselyIsotopic_reindex {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (h : L.IsTransverse)
    (σ : Equiv.Perm (Fin n)) : L.TransverselyIsotopic (L.reindex σ) :=
  ⟨σ, fun _ => L.reindex σ, Link.isSmoothFamily_const _, rfl, rfl,
    fun _ => isTransverse_reindex h σ⟩

/-- Parametrizations are immaterial: increasing changes of parameter are transverse isotopies. -/
theorem transverselyIsotopic_reparam {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (h : L.IsTransverse) (φ : Fin n → ℝ → ℝ)
    (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) (hpos : ∀ i t, 0 < deriv (φ i) t)
    (hper : ∀ i t, φ i (t + 2 * Real.pi) = φ i t + 2 * Real.pi) :
    L.TransverselyIsotopic (L.reparam φ hφ hpos hper) :=
  transverselyIsotopic_of_joinedThrough
    (Link.joinedThrough_reparam (isTransverse_reparam h) φ hφ hpos hper)

/-- Transversely isotopic links are equivalent as oriented links. -/
theorem equivalent_of_transverselyIsotopic {L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (h : L.TransverselyIsotopic L') : L.Equivalent L' := by
  obtain ⟨σ, F, hF, h0, h1, -⟩ := h
  exact ⟨σ, F, hF, h0, h1⟩

/-- A linear path of parameters along which the circles stay transverse is a transverse
isotopy. -/
theorem transverselyIsotopic_inclinedCircle {c r a c' r' a' : ℝ} (hr : r ≠ 0) (hr' : r' ≠ 0)
    (h : ∀ u ∈ Set.Icc (0 : ℝ) 1, (1 - u) * r + u * r' ≠ 0 ∧
      |((1 - u) * a + u * a') + ((1 - u) * c + u * c') * ((1 - u) * r + u * r')| <
        ((1 - u) * r + u * r') ^ 2) :
    (inclinedCircle c r a hr).TransverselyIsotopic (inclinedCircle c' r' a' hr') := by
  refine transverselyIsotopic_of_joinedThrough (Link.joinedThrough_of_curveFamily _ _
    (fun u _ => inclinedCurve ((1 - u) * c + u * c') ((1 - u) * r + u * r') ((1 - u) * a + u * a'))
    (fun i => ?_) (fun u hu i => (inclinedCircle _ _ _ (h u hu).1).periodic i)
    (fun u hu i => (inclinedCircle _ _ _ (h u hu).1).deriv_ne_zero i)
    (fun u hu i j s t e => (inclinedCircle _ _ _ (h u hu).1).injective (i := i) (j := j) e)
    (fun u hu K hK => ?_) (fun i t => by simp [inclinedCircle, Link.ofContDiff]) fun i t => by
      simp [inclinedCircle, Link.ofContDiff])
  · refine contDiff_inclinedCurve ?_ ?_ ?_ contDiff_snd <;>
      exact ((contDiff_const.sub contDiff_fst).mul contDiff_const).add
        (contDiff_fst.mul contDiff_const)
  · intro i t
    have e : (K i : ℝ → EuclideanSpace ℝ (Fin 3)) =
        inclinedCircle _ _ _ (h u hu).1 i := funext (hK i)
    rw [hK, e]
    exact isTransverse_inclinedCircle _ _ _ _ (h u hu).2 i t

/-- Example. The unit circle is transversely isotopic to the circle of radius `2`. -/
theorem transverselyIsotopic_unknot_radius_two :
    Knot.unknot.TransverselyIsotopic (inclinedCircle 0 2 0 two_ne_zero) := by
  rw [← inclinedCircle_eq_unknot]
  refine transverselyIsotopic_inclinedCircle one_ne_zero two_ne_zero fun u hu => ⟨?_, ?_⟩
  · linarith [hu.1]
  · simp only [mul_zero, add_zero, zero_mul, abs_zero]
    nlinarith [hu.1]

/-- Example. The unit circle is transversely isotopic to a transverse circle beside the axis, so
transverse isotopy does not stay among closed braids. -/
theorem transverselyIsotopic_unknot_beside :
    Knot.unknot.TransverselyIsotopic (inclinedCircle 3 1 (-3) one_ne_zero) := by
  rw [← inclinedCircle_eq_unknot]
  exact transverselyIsotopic_inclinedCircle one_ne_zero one_ne_zero fun u _ =>
    ⟨by norm_num, by ring_nf; norm_num⟩

/-- Non-example. The unit circle is not transversely isotopic to itself run clockwise, nor to the
steep circle about the axis, although it is isotopic to the latter. -/
theorem not_transverselyIsotopic_reverse :
    ¬ Knot.unknot.TransverselyIsotopic Knot.unknot.reverse ∧
      ¬ Knot.unknot.TransverselyIsotopic (inclinedCircle 0 1 5 one_ne_zero) :=
  ⟨fun h => not_isTransverse_reverse (isTransverse_of_transverselyIsotopic h).2,
    fun h => not_isTransverse_steep.2 (isTransverse_of_transverselyIsotopic h).2⟩

/-! ### The self-linking number -/

/-- A transverse link has exactly one self-linking number. -/
theorem existsUnique_isTransverseSelfLinkingNumber {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (h : L.IsTransverse) :
    ∃! z : ℤ, L.IsTransverseSelfLinkingNumber z := by
  obtain ⟨k, ε₀, hε₀, hk⟩ := h.exists_contactLinking
  refine ⟨∑ i, ∑ j, if i = j then k i else L.linkingNumber i j,
    (Link.isTransverseSelfLinkingNumber_iff h).2 ⟨ε₀, hε₀, fun ε hε hle => ?_⟩,
    fun z hz => hz.unique ((Link.isTransverseSelfLinkingNumber_iff h).2
      ⟨ε₀, hε₀, fun ε hε hle => ?_⟩)⟩ <;>
  simp only [hk ε hε hle]

/-- A link that is not transverse has no self-linking number. -/
theorem not_isTransverseSelfLinkingNumber_steep (z : ℤ) :
    ¬ (inclinedCircle 0 1 5 one_ne_zero).IsTransverseSelfLinkingNumber z :=
  fun h => not_isTransverse_steep.2 h.1

/-- The self-linking number of a link is the sum of those of its components and of the linking
numbers of the ordered pairs of different components. -/
theorem isTransverseSelfLinkingNumber_eq_sum {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {z : ℤ}
    {k : Fin n → ℤ}
    (hz : L.IsTransverseSelfLinkingNumber z)
    (hk : ∀ i, (L.component i).IsTransverseSelfLinkingNumber (k i)) :
    z = ∑ i, k i + ∑ i, ∑ j, L.linkingNumber i j := by
  obtain ⟨k', ε₀, hε₀, hk'⟩ := hz.1.exists_contactLinking
  have ek : ∀ i, k i = k' i := fun i => (hk i).unique
    ((Link.isTransverseSelfLinkingNumber_iff (hk i).1).2 ⟨ε₀, hε₀, fun ε hε hle => by
      have e : (L.component i).contactLinking ε 0 0 = L.contactLinking ε i i := rfl
      rw [Fin.sum_univ_one, Fin.sum_univ_one, e, hk' ε hε hle, if_pos rfl]⟩)
  refine hz.unique ((Link.isTransverseSelfLinkingNumber_iff hz.1).2 ⟨ε₀, hε₀, fun ε hε hle => ?_⟩)
  simp only [hk' ε hε hle, ek]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), if_pos rfl,
    ← Finset.add_sum_erase Finset.univ (L.linkingNumber i) (Finset.mem_univ i),
    Link.linkingNumber_self, zero_add]
  congr 1
  exact Finset.sum_congr rfl fun j hj => if_neg (Finset.mem_erase.1 hj).1.symm

/-- For a transverse knot the self-linking number is that of the knot framed by the section
`∂_x + y ∂_z` of the contact planes. -/
theorem isTransverseSelfLinkingNumber_iff_framed {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : L.IsTransverse)
    {z : ℤ} : L.IsTransverseSelfLinkingNumber z ↔ h.contactFramed.IsSelfLinkingNumber z := by
  obtain ⟨k, ε₀, hε₀, hk⟩ := h.contactFramed.exists_int_forall_linkingIntegral_pushoff
  rw [Link.isTransverseSelfLinkingNumber_iff h]
  constructor
  · rintro ⟨ε₁, hε₁, hz⟩
    refine ⟨min ε₀ ε₁, lt_min hε₀ hε₁, fun ε hε hle => ?_⟩
    obtain ⟨P, h0, h1⟩ := (hk ε hε (hle.trans (min_le_left _ _)) 0).2
    refine ⟨P, h0, h1, ?_⟩
    have e := hz ε hε (hle.trans (min_le_right _ _))
    rw [Fin.sum_univ_one, Fin.sum_univ_one] at e
    rw [← e, Link.linkingNumber, if_neg (by decide), h0, h1]
    rfl
  · rintro ⟨ε₁, hε₁, hz⟩
    refine ⟨ε₁, hε₁, fun ε hε hle => ?_⟩
    obtain ⟨P, h0, h1, rfl⟩ := hz ε hε hle
    rw [Fin.sum_univ_one, Fin.sum_univ_one, Link.linkingNumber, if_neg (by decide), h0, h1]
    rfl

/-- The self-linking number is invariant under transverse isotopy. -/
theorem isTransverseSelfLinkingNumber_of_transverselyIsotopic
    {L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (h : L.TransverselyIsotopic L') {z : ℤ} (hz : L.IsTransverseSelfLinkingNumber z) :
    L'.IsTransverseSelfLinkingNumber z := by
  obtain ⟨σ, F, hF, h0, rfl, hP⟩ := h
  have hiso : (hP 0).contactFramed.IsotopicB (hP 1).contactFramed :=
    ⟨fun u => (hP u).contactFramed, fun i => Link.contMDiff_prod_iff_contDiff.1 (hF i),
      fun i => contDiff_contactSection.comp (Link.contMDiff_prod_iff_contDiff.1 (hF i)), rfl, rfl⟩
  obtain ⟨ε₁, hε₁, h1⟩ := hiso.exists_pos_forall_linkingIntegral_pushoff_eq
  obtain ⟨k, ε₂, hε₂, h2⟩ := (hP 0).exists_contactLinking
  obtain ⟨k', ε₃, hε₃, h3⟩ := (hP 1).exists_contactLinking
  obtain ⟨ε₄, hε₄, h4⟩ := (Link.isTransverseSelfLinkingNumber_iff hz.1).1 hz
  refine (Link.isTransverseSelfLinkingNumber_iff (hP 1)).2
    ⟨min (min ε₁ ε₂) (min ε₃ ε₄), by positivity, fun ε hε hle => ?_⟩
  simp only [le_min_iff] at hle
  obtain ⟨⟨l1, l2⟩, l3, l4⟩ := hle
  rw [← h4 ε hε l4]
  have e : ∀ i j, (F 1).contactLinking ε i j = L.contactLinking ε (σ i) (σ j) := by
    intro i j
    have e0 : (F 0).contactLinking ε i j = L.contactLinking ε (σ i) (σ j) := by rw [h0]; rfl
    rw [← e0]
    by_cases hij : i = j
    · subst hij
      exact congrArg (fun x => round (x / (4 * Real.pi))) (h1 ε hε l1 i).symm
    · rw [h3 ε hε l3, h2 ε hε l2, if_neg hij, if_neg hij,
        Link.IsotopicB.linkingNumber_eq ⟨F, hF, rfl, rfl⟩ i j]
  simp only [e]
  exact (Fintype.sum_equiv σ _ _ fun i => Fintype.sum_equiv σ _ _ fun j => rfl)

/-- The self-linking number of the unit circle is `-1`: the contact planes make one turn about
it against its flat framing. -/
theorem isTransverseSelfLinkingNumber_unknot :
    Knot.unknot.IsTransverseSelfLinkingNumber (-1) := by
  obtain ⟨K, hK, hv⟩ := FramedLink.exists_unknot_twisted 1
  obtain ⟨ε₀, hε₀, h⟩ := FramedLink.exists_pos_forall_linkingIntegral_pushoff_unknot 1 hK hv
  have hd : ∀ t, deriv (Knot.unknot 0) t = !₂[-Real.sin t, Real.cos t, 0] := fun t =>
    (hasDerivAt_unknotCurve t).deriv
  have hiso : K.IsotopicB isTransverse_unknot.contactFramed := by
    refine FramedLink.isotopic_add_tangent K _ (fun i t => by rw [hK]; rfl)
      (fun _ t => -Real.sin t) fun i t => ?_
    obtain rfl := Subsingleton.elim i 0
    show contactSection (unknotCurve t) = K.framing 0 t + _ • deriv (K.toFun 0) t
    rw [show K.toFun 0 = Knot.unknot 0 by rw [hK], hd, hv]
    ext k
    fin_cases k <;> simp [contactSection, unknotCurve]
    · linarith [Real.sin_sq_add_cos_sq t]
    · ring
  obtain ⟨ε₁, hε₁, h1⟩ := hiso.exists_pos_forall_linkingIntegral_pushoff_eq
  refine (Link.isTransverseSelfLinkingNumber_iff isTransverse_unknot).2
    ⟨min ε₀ ε₁, lt_min hε₀ hε₁, fun ε hε hle => ?_⟩
  rw [Fin.sum_univ_one, Fin.sum_univ_one]
  refine Link.curveLinkingNumber_eq_of_linkingIntegral_eq ?_
  exact ((h1 ε hε (hle.trans (min_le_right _ _)) 0).symm.trans
    (h ε hε (hle.trans (min_le_left _ _))))

/-- The self-linking number of the unit circle is neither `0`, that of its flat framing, nor
`1`. -/
theorem not_isTransverseSelfLinkingNumber_unknot :
    ¬ Knot.unknot.IsTransverseSelfLinkingNumber 0 ∧
      ¬ Knot.unknot.IsTransverseSelfLinkingNumber 1 :=
  ⟨fun h => absurd (h.unique isTransverseSelfLinkingNumber_unknot) (by norm_num),
    fun h => absurd (h.unique isTransverseSelfLinkingNumber_unknot) (by norm_num)⟩

/-- Example. The transverse circle beside the axis has self-linking number `-1` as well. -/
theorem isTransverseSelfLinkingNumber_beside :
    (inclinedCircle 3 1 (-3) one_ne_zero).IsTransverseSelfLinkingNumber (-1) :=
  isTransverseSelfLinkingNumber_of_transverselyIsotopic transverselyIsotopic_unknot_beside
    isTransverseSelfLinkingNumber_unknot

/-- Example. The unit circle with a circle twisted about it is a transverse link; both components
have self-linking number `-1`, their linking number is `-1`, and the link has self-linking number
`-4`, not the sum `-2` of those of its components. -/
theorem isTransverseSelfLinkingNumber_pair :
    twistedPair.IsTransverseSelfLinkingNumber (-4) ∧
      ¬ twistedPair.IsTransverseSelfLinkingNumber (-2) := by
  have hT : twistedPair.IsTransverse := fun i t => by
    rw [standardContactForm_apply]
    exact twistedPair_contact_pos i t
  have hk : ∀ i, (twistedPair.component i).IsTransverseSelfLinkingNumber (-1) := by
    intro i
    refine isTransverseSelfLinkingNumber_of_transverselyIsotopic ?_
      isTransverseSelfLinkingNumber_unknot
    fin_cases i
    · have e : twistedPair.component 0 = Knot.unknot := by
        ext j t
        rfl
      exact e ▸ transverselyIsotopic_refl isTransverse_unknot
    · refine transverselyIsotopic_of_joinedThrough (Link.joinedThrough_of_curveFamily _ _
        (fun u _ => twistedCurve (u * (1 / 10))) (fun i => ?_) (fun u _ i => periodic_twistedCurve _)
        (fun u hu i t e => ?_) (fun u hu i j s t e => ⟨Subsingleton.elim i j, ?_⟩)
        (fun u hu K hK => ?_) (fun i t => ?_) fun i t => ?_)
      · exact contDiff_twistedCurve (contDiff_id.mul contDiff_const)
      · have := twistedCurve_contact_pos (ε := u * (1 / 10))
          (by rw [abs_of_nonneg (by linarith [hu.1])]; linarith [hu.2]) t
        rw [e] at this
        simp at this
      · have e0 : (1 + u * (1 / 10) * Real.cos s) * Real.cos s =
            (1 + u * (1 / 10) * Real.cos t) * Real.cos t := by
          simpa [twistedCurve] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) e
        have e1 : (1 + u * (1 / 10) * Real.cos s) * Real.sin s =
            (1 + u * (1 / 10) * Real.cos t) * Real.sin t := by
          simpa [twistedCurve] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) e
        have ec : Real.cos s = Real.cos t := by
          have hp : (Real.cos s - Real.cos t) *
              (1 + u * (1 / 10) * (Real.cos s + Real.cos t)) = 0 := by linear_combination e0
          have hne : 1 + u * (1 / 10) * (Real.cos s + Real.cos t) ≠ 0 := by
            nlinarith [Real.neg_one_le_cos s, Real.neg_one_le_cos t, hu.1, hu.2]
          linarith [(mul_eq_zero.1 hp).resolve_right hne]
        rw [ec] at e1
        have hr : 1 + u * (1 / 10) * Real.cos t ≠ 0 := by
          nlinarith [Real.neg_one_le_cos t, hu.1, hu.2]
        exact unknotCurve_injective (by simp [unknotCurve, ec, mul_left_cancel₀ hr e1])
      · intro i t
        rw [hK, show (K i : ℝ → EuclideanSpace ℝ (Fin 3)) = _ from funext (hK i),
          standardContactForm_apply]
        exact twistedCurve_contact_pos
          (by rw [abs_of_nonneg (by linarith [hu.1])]; linarith [hu.2]) t
      · simp [twistedCurve, Knot.unknot, Link.ofContDiff, unknotCurve]
      · show twistedCurve (1 * (1 / 10)) t = twistedCurve (1 / 10) t
        rw [one_mul]
  obtain ⟨z, hz, -⟩ := existsUnique_isTransverseSelfLinkingNumber hT
  have e := isTransverseSelfLinkingNumber_eq_sum hz hk
  simp [Fin.sum_univ_two, twistedPair.linkingNumber_symm 1 0, linkingNumber_twistedPair] at e
  subst e
  exact ⟨hz, fun h => absurd (h.unique hz) (by norm_num)⟩

end TransverseSanity

end Knot
