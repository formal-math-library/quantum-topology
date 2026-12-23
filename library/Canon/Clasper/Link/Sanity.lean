/-
Tests for `Canon.Clasper.Link`: links with arcs and circles, their end points and equivalence.
-/
import Canon.Clasper.Link
import Canon.Lemmas.Clasper.Link
import Canon.Lemmas.Clasper.Thickened
import Canon.Lemmas.Clasper.Annulus
import Canon.Lemmas.Clasper.MulAbs
import Canon.Knot.Standard
import Canon.Knot.SmoothAmbient
import Canon.Lemmas.Knot.Translate
import Canon.Lemmas.Knot.TrefoilKnotted

namespace Clasper

namespace Link

namespace Sanity

open scoped Manifold ContDiff

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {a c : ℕ}
  {P : Fin a × Bool → M}

/-! ### The structure of a link -/

/-- A point lies on a link exactly when an arc or a circle passes through it. -/
theorem mem_carrier_iff (γ : Link I M P c) (x : M) :
    x ∈ γ.carrier ↔ (∃ i t, γ.arc i t = x) ∨ ∃ j s, γ.toFun j s = x :=
  mem_carrier

/-- The image of a link is the union of the images of its arcs and of the image of the closed
link formed by its circles. -/
theorem carrier_eq_union (γ : Link I M P c) :
    γ.carrier = (⋃ i, Set.range (γ.arc i)) ∪ γ.toLink.carrier := rfl

/-- Without arcs the image of a link is the image of its closed link. -/
theorem carrier_of_no_arcs {P : Fin 0 × Bool → M} (γ : Link I M P c) :
    γ.carrier = γ.toLink.carrier :=
  carrier_eq_toLink_carrier γ

/-- Two points of the arcs coincide only if they are the same point of the same arc: the arcs are
embedded and pairwise disjoint. -/
theorem arc_eq_iff (γ : Link I M P c) (i i' : Fin a) (t t' : Set.Icc (0 : ℝ) 1) :
    γ.arc i t = γ.arc i' t' ↔ i = i' ∧ t = t' :=
  ⟨γ.arc_injective, fun h => by rw [h.1, h.2]⟩

/-- The arcs are disjoint from the circles. -/
theorem disjoint_arc_circle (γ : Link I M P c) (i : Fin a) :
    Disjoint (Set.range (γ.arc i)) γ.toLink.carrier := by
  rw [Set.disjoint_left]
  rintro x ⟨t, rfl⟩ hx
  obtain ⟨j, s, h⟩ := Knot.Link.mem_carrier.1 hx
  exact γ.arc_ne_circle i t j s h.symm

/-- A link restricts to its pattern on the boundary of the source manifold: the `i`-th arc runs
from the point `P (i, false)` to the point `P (i, true)`. -/
theorem arc_zero_one (γ : Link I M P c) (i : Fin a) :
    γ.arc i (0 : unitInterval) = P (i, false) ∧ γ.arc i (1 : unitInterval) = P (i, true) :=
  ⟨γ.arc_zero i, γ.arc_one i⟩

/-- The end points of a link are the points of its pattern. -/
theorem endPoint_eq_pattern (γ : Link I M P c) : γ.endPoint = P :=
  funext γ.endPoint_eq

/-- Two links of the same pattern have the same end points. -/
theorem endPoint_eq_endPoint (γ γ' : Link I M P c) : γ.endPoint = γ'.endPoint := by
  rw [endPoint_eq_pattern, endPoint_eq_pattern]

/-- The points of the pattern of a link lie on the boundary of the manifold. -/
theorem pattern_mem_boundary' (γ : Link I M P c) (e : Fin a × Bool) : P e ∈ I.boundary M :=
  γ.pattern_mem_boundary e

/-- The pattern of a link is injective: the `2a` end points are pairwise distinct. -/
theorem pattern_injective' (γ : Link I M P c) : Function.Injective P :=
  γ.pattern_injective

/-- There is no link of a pattern that is not injective. -/
theorem isEmpty_of_not_injective (hP : ¬ Function.Injective P) : IsEmpty (Link I M P c) :=
  ⟨fun γ => hP γ.pattern_injective⟩

/-- There is no link of a pattern with a point outside the boundary of the manifold. -/
theorem isEmpty_of_not_mem_boundary (e : Fin a × Bool) (hP : P e ∉ I.boundary M) :
    IsEmpty (Link I M P c) :=
  ⟨fun γ => hP (γ.pattern_mem_boundary e)⟩

/-- A link meets the boundary of the manifold exactly in the points of its pattern: the
embedding is proper. -/
theorem carrier_inter_boundary' (γ : Link I M P c) :
    γ.carrier ∩ I.boundary M = Set.range P := by
  rw [γ.carrier_inter_boundary, endPoint_eq_pattern]

/-- The pattern fixes the labels of the arcs: if an arc of one link and an arc of another link
of the same pattern have the same image, then they carry the same label. -/
theorem eq_of_range_arc_eq (γ γ' : Link I M P c) (i j : Fin a)
    (h : Set.range (γ.arc i) = Set.range (γ'.arc j)) : i = j := by
  have h1 : γ.arc i (0 : unitInterval) ∈ Set.range (γ'.arc j) := h ▸ Set.mem_range_self _
  obtain ⟨t, ht⟩ := h1
  rw [γ.arc_zero, ← γ'.arc_zero] at ht
  exact (γ'.arc_injective ht).1.symm

/-- The points of an arc other than its end points are interior points of the manifold. -/
theorem arc_mem_interior_iff' (γ : Link I M P c) (i : Fin a) (t : Set.Icc (0 : ℝ) 1) :
    γ.arc i t ∈ I.interior M ↔ 0 < (t : ℝ) ∧ (t : ℝ) < 1 :=
  γ.arc_mem_interior_iff i t

/-- At its initial point an arc is not tangent to the boundary: some smooth function vanishing on
the boundary has non-zero derivative along the arc there. -/
theorem arc_transverse_zero (γ : Link I M P c) (i : Fin a) :
    ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ f ∧ (∀ x ∈ I.boundary M, f x = 0) ∧
      mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (fun s => f (γ.arc i s)) (0 : unitInterval) ≠ 0 :=
  γ.arc_transverse' i 0 (Or.inl rfl)

/-- In a manifold without boundary a link has no arcs: it is a closed link. -/
theorem arcs_eq_zero [BoundarylessManifold I M] (γ : Link I M P c) : a = 0 :=
  γ.arcs_eq_zero_of_boundaryless

/-! ### Equivalence -/

/-- Equivalence of links of a given pattern is an equivalence relation. -/
theorem equivalent_equivalence' :
    Equivalence (Equivalent (I := I) (M := M) (P := P) (c := c)) :=
  equivalent_equivalence

/-- An equivalence is an isotopy relative to the end points: it is realised by a family of
diffeomorphisms of the manifold, starting at the identity, all of which fix the points of the
pattern. -/
theorem equivalent_fixes_pattern (γ γ' : Link I M P c) (h : γ.Equivalent γ') :
    ∃ ψ : ℝ → M ≃ₘ⟮I, I⟯ M, ψ 0 = Diffeomorph.refl I M ∞ ∧ (∀ t e, ψ t (P e) = P e) ∧
      γ'.carrier = ψ 1 '' γ.carrier := by
  obtain ⟨ψ, -, h0, hfix, harc, hcirc⟩ := h
  refine ⟨ψ, h0, hfix, ?_⟩
  ext x
  simp only [mem_carrier, Set.mem_image]
  constructor
  · rintro (⟨i, t, rfl⟩ | ⟨j, s, rfl⟩)
    · obtain ⟨φ, -, hφ⟩ := harc i
      exact ⟨γ.arc i (φ t), Or.inl ⟨i, φ t, rfl⟩, (hφ t).symm⟩
    · obtain ⟨φ, -, hφ⟩ := hcirc j
      exact ⟨γ.toFun j (φ s), Or.inr ⟨j, φ s, rfl⟩, (hφ s).symm⟩
  · rintro ⟨y, ⟨i, t, rfl⟩ | ⟨j, s, rfl⟩, rfl⟩
    · obtain ⟨φ, -, hφ⟩ := harc i
      exact Or.inl ⟨i, φ.symm t, by rw [hφ, Diffeomorph.apply_symm_apply]⟩
    · obtain ⟨φ, -, hφ⟩ := hcirc j
      exact Or.inr ⟨j, φ.symm s, by rw [hφ, Diffeomorph.apply_symm_apply]⟩

/-- An equivalence is realised by a diffeomorphism of the manifold carrying the image of the first
link onto the image of the second. -/
theorem equivalent_image_carrier (γ γ' : Link I M P c) (h : γ.Equivalent γ') :
    ∃ ψ : M ≃ₘ⟮I, I⟯ M, γ'.carrier = ψ '' γ.carrier :=
  h.exists_image_carrier

/-- The closed links of equivalent links are isotopic in the sense of `Knot.Link.IsotopicB`. -/
theorem equivalent_isotopic_toLink (γ γ' : Link I M P c) (h : γ.Equivalent γ') :
    γ.toLink.IsotopicB γ'.toLink :=
  h.isotopic_toLink

/-- For links without arcs, equivalence is smooth ambient isotopy, in the sense of
`Knot.SmoothAmbientIsotopic`, of the families of circles after a change of parameter of each
circle by a diffeomorphism of the line commuting with the translation by `2π`. -/
theorem equivalent_iff_smoothAmbientIsotopic [IsManifold I ∞ M] [T2Space M]
    {P : Fin 0 × Bool → M} (γ γ' : Link I M P c) :
    γ.Equivalent γ' ↔
      ∃ φ : Fin c → (ℝ ≃ₘ⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ),
        (∀ j s, φ j (s + 2 * Real.pi) = φ j s + 2 * Real.pi) ∧
          Knot.SmoothAmbientIsotopic I (fun q : Fin c × ℝ => γ.toFun q.1 (φ q.1 q.2))
            (fun q : Fin c × ℝ => γ'.toFun q.1 q.2) := by
  constructor
  · rintro ⟨ψ, hsm, h0, -, -, hcirc⟩
    choose φ hφper hφ using hcirc
    exact ⟨φ, hφper, inferInstance, inferInstance, ψ, hsm, h0, funext fun q => (hφ q.1 q.2).symm⟩
  · rintro ⟨φ, hφper, -, -, ψ, hsm, h0, h1⟩
    refine ⟨ψ, hsm, h0, fun _ e => e.1.elim0, fun i => i.elim0,
      fun j => ⟨φ j, hφper j, fun s => ?_⟩⟩
    exact (congrFun h1 (j, s)).symm

end General

/-! ### Examples in dimension one -/

/-- The interval `[0, 1]`, run through by the identity, is a link with one arc in itself.  Its
pattern places the initial point at `0` and the final point at `1`, the two boundary points of
the interval. -/
noncomputable def intervalArc : Link (𝓡∂ 1) (Set.Icc (0 : ℝ) 1)
    (fun e : Fin 1 × Bool => if e.2 then (1 : unitInterval) else 0) 0 where
  toLink := ⟨fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0,
    fun j => j.elim0⟩
  arc _ t := t
  arc_zero' _ := rfl
  arc_one' _ := rfl
  arc_contMDiff' _ := contMDiff_id
  arc_mfderiv_ne_zero' _ t := by
    intro h0
    have h1 : mfderiv (𝓡∂ 1) (𝓡∂ 1) (fun s : Set.Icc (0 : ℝ) 1 => s) t (1 : TangentSpace (𝓡∂ 1) t) =
        (0 : TangentSpace (𝓡∂ 1) t) := by rw [h0]; rfl
    have h2 : mfderiv (𝓡∂ 1) (𝓡∂ 1) (fun s : Set.Icc (0 : ℝ) 1 => s) t =
        ContinuousLinearMap.id ℝ (TangentSpace (𝓡∂ 1) t) := mfderiv_id
    rw [h2] at h1
    have h3 : (1 : TangentSpace (𝓡∂ 1) t) = 0 := h1
    have h4 := mfderiv_subtypeVal_Icc_one t
    rw [h3, map_zero] at h4
    exact (zero_ne_one : (0 : ℝ) ≠ 1) h4
  arc_injective' _ _ _ _ h := ⟨Subsingleton.elim _ _, h⟩
  arc_ne_circle' _ _ j := j.elim0
  arc_mem_boundary_iff' _ t := by
    rw [boundary_Icc]
    constructor
    · rintro (h | h)
      · exact Or.inl (congrArg Subtype.val h)
      · exact Or.inr (congrArg Subtype.val h)
    · rintro (h | h)
      · exact Or.inl (Subtype.ext h)
      · exact Or.inr (Subtype.ext h)
  arc_transverse' _ t ht := by
    have h2 : HasDerivAt (fun u : ℝ => u * (1 - u)) (1 * (1 - (t : ℝ)) + (t : ℝ) * -1) (t : ℝ) :=
      (hasDerivAt_id' (t : ℝ)).mul ((hasDerivAt_id' (t : ℝ)).const_sub 1)
    refine ⟨fun s => (s : ℝ) * (1 - (s : ℝ)), ?_, ?_, ?_⟩
    · exact (contDiff_id.mul (contDiff_const.sub contDiff_id)).contMDiff.comp
        contMDiff_subtypeVal_Icc
    · intro x hx
      rw [boundary_Icc] at hx
      rcases hx with h | h
      · have h' : (x : ℝ) = 0 := congrArg Subtype.val h
        change (x : ℝ) * (1 - (x : ℝ)) = 0
        rw [h']; ring
      · have h' : (x : ℝ) = 1 := congrArg Subtype.val h
        change (x : ℝ) * (1 - (x : ℝ)) = 0
        rw [h']; ring
    · intro h0
      have h1 := mfderiv_comp_subtypeVal_Icc_one (g := fun u : ℝ => u * (1 - u)) t
        h2.differentiableAt
      rw [h0, h2.deriv] at h1
      have h3 : (0 : ℝ) = 1 * (1 - (t : ℝ)) + (t : ℝ) * -1 := h1
      rcases ht with ht | ht
      · rw [ht] at h3; norm_num at h3
      · rw [ht] at h3; norm_num at h3
  circle_mem_interior' j := j.elim0

/-- The arc of the interval link is the identity. -/
theorem intervalArc_arc (t : Set.Icc (0 : ℝ) 1) : intervalArc.arc 0 t = t := rfl

/-- The interval link runs from `0` to `1`: its initial point is `0` and its final point is `1`. -/
theorem endPoint_intervalArc :
    intervalArc.endPoint (0, false) = (0 : unitInterval) ∧
      intervalArc.endPoint (0, true) = (1 : unitInterval) :=
  ⟨rfl, rfl⟩

/-- The image of the interval link is the whole interval. -/
theorem carrier_intervalArc : intervalArc.carrier = Set.univ := by
  ext x
  simp only [Set.mem_univ, iff_true]
  exact mem_carrier.2 (Or.inl ⟨0, x, rfl⟩)

/-- There is no link in the interval whose pattern places both end points of an arc at `0`: the
final point of an arc differs from its initial point. -/
theorem isEmpty_link_interval_const :
    IsEmpty (Link (𝓡∂ 1) (Set.Icc (0 : ℝ) 1) (fun _ : Fin 1 × Bool => (0 : unitInterval)) 0) := by
  refine ⟨fun γ => ?_⟩
  have h := γ.pattern_injective (a₁ := (0, false)) (a₂ := (0, true)) rfl
  simp at h

/-- There is no link in the interval whose pattern places an end point at the interior point
`1 / 2`: the end points of the arcs lie on the boundary. -/
theorem isEmpty_link_interval_half (P : Fin 1 × Bool → Set.Icc (0 : ℝ) 1)
    (hP : (P (0, true) : ℝ) = 1 / 2) : IsEmpty (Link (𝓡∂ 1) (Set.Icc (0 : ℝ) 1) P 0) := by
  refine ⟨fun γ => ?_⟩
  have h := γ.pattern_mem_boundary (0, true)
  rw [boundary_Icc] at h
  rcases h with h | h
  · have h' : (P (0, true) : ℝ) = 0 := congrArg Subtype.val h
    rw [hP] at h'
    norm_num at h'
  · have h' : (P (0, true) : ℝ) = 1 := congrArg Subtype.val h
    rw [hP] at h'
    norm_num at h'

/-- There is no link with two arcs in the interval, whatever the pattern: four distinct end
points do not fit in a boundary with two points. -/
theorem isEmpty_link_two_arcs_interval (P : Fin 2 × Bool → Set.Icc (0 : ℝ) 1) :
    IsEmpty (Link (𝓡∂ 1) (Set.Icc (0 : ℝ) 1) P 0) := by
  refine ⟨fun γ => ?_⟩
  have hb : ∀ e, γ.endPoint e = ⊥ ∨ γ.endPoint e = ⊤ := fun e => by
    have h := γ.endPoint_mem_boundary e
    rw [boundary_Icc] at h
    exact h
  have hinj := γ.endPoint_injective
  have key : ∀ e e' : Fin 2 × Bool, γ.endPoint e = γ.endPoint e' → e = e' := fun e e' h => hinj h
  rcases hb (0, false) with h1 | h1 <;> rcases hb (0, true) with h2 | h2 <;>
    rcases hb (1, false) with h3 | h3
  · exact absurd (key _ _ (h1.trans h2.symm)) (by decide)
  · exact absurd (key _ _ (h1.trans h2.symm)) (by decide)
  · exact absurd (key _ _ (h1.trans h3.symm)) (by decide)
  · exact absurd (key _ _ (h2.trans h3.symm)) (by decide)
  · exact absurd (key _ _ (h2.trans h3.symm)) (by decide)
  · exact absurd (key _ _ (h1.trans h3.symm)) (by decide)
  · exact absurd (key _ _ (h1.trans h2.symm)) (by decide)
  · exact absurd (key _ _ (h1.trans h2.symm)) (by decide)

/-- The arc of a link in the interval is an immersion: if it is the restriction of a function
`g`, differentiable at a point of the interval, then the derivative of `g` there is not zero. -/
theorem deriv_ne_zero_of_arc_interval {P : Fin 1 × Bool → Set.Icc (0 : ℝ) 1}
    (γ : Link (𝓡∂ 1) (Set.Icc (0 : ℝ) 1) P 0) {g : ℝ → ℝ}
    (hg : ∀ s : Set.Icc (0 : ℝ) 1, (γ.arc 0 s : ℝ) = g s) (t : Set.Icc (0 : ℝ) 1)
    (hd : DifferentiableAt ℝ g t) : deriv g t ≠ 0 := fun h0 =>
  γ.arc_mfderiv_ne_zero 0 t (Clasper.mfderiv_Icc_eq_zero_of_deriv_eq_zero
    ((γ.arc_contMDiff 0).mdifferentiableAt (by simp)) hg hd h0)

/-- No link in the interval has the arc `t ↦ 1/2 + 4 (t - 1/2)³`.  This is a smooth bijection of
the interval onto itself which fixes the end points and crosses them with non-zero speed, but it
is stationary at `1/2`: the differential of an arc of a link vanishes nowhere. -/
theorem not_arc_interval_cubic {P : Fin 1 × Bool → Set.Icc (0 : ℝ) 1}
    (γ : Link (𝓡∂ 1) (Set.Icc (0 : ℝ) 1) P 0) :
    ¬ ∀ s : Set.Icc (0 : ℝ) 1, (γ.arc 0 s : ℝ) = 1 / 2 + 4 * ((s : ℝ) - 1 / 2) ^ 3 := by
  intro h
  have hd : HasDerivAt (fun u : ℝ => 1 / 2 + 4 * (u - 1 / 2) ^ 3)
      (4 * (3 * ((1 / 2 : ℝ) - 1 / 2) ^ 2 * 1)) (1 / 2 : ℝ) :=
    ((((hasDerivAt_id' (1 / 2 : ℝ)).sub_const (1 / 2)).pow 3).const_mul 4).const_add (1 / 2)
  have ht : ((⟨1 / 2, by norm_num, by norm_num⟩ : Set.Icc (0 : ℝ) 1) : ℝ) = 1 / 2 := rfl
  refine deriv_ne_zero_of_arc_interval γ (g := fun u : ℝ => 1 / 2 + 4 * (u - 1 / 2) ^ 3) h
    ⟨1 / 2, by norm_num, by norm_num⟩ (by rw [ht]; exact hd.differentiableAt) ?_
  rw [ht, hd.deriv]
  norm_num

/-- No link in the interval has the arc `t ↦ 1/2 + (t - 1/2)/2 + (t - 1/2) |t - 1/2|`.  This is
a bijection of the interval onto itself which fixes the end points and has a continuous derivative
without zeros, but it is not twice differentiable at `1/2`: the arcs of a link are smooth. -/
theorem not_arc_interval_not_smooth {P : Fin 1 × Bool → Set.Icc (0 : ℝ) 1}
    (γ : Link (𝓡∂ 1) (Set.Icc (0 : ℝ) 1) P 0) :
    ¬ ∀ s : Set.Icc (0 : ℝ) 1, (γ.arc 0 s : ℝ) =
      1 / 2 + ((s : ℝ) - 1 / 2) / 2 + ((s : ℝ) - 1 / 2) * |(s : ℝ) - 1 / 2| := by
  intro h
  set g : ℝ → ℝ := fun u => 1 / 2 + (u - 1 / 2) / 2 + (u - 1 / 2) * |u - 1 / 2| with hg
  have h1 : ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ fun s : Set.Icc (0 : ℝ) 1 => (γ.arc 0 s : ℝ) :=
    contMDiff_subtypeVal_Icc.comp (γ.arc_contMDiff 0)
  have h2 : ContDiffOn ℝ ∞ g (Set.Icc 0 1) :=
    contMDiffOn_iff_contDiffOn.1 ((h1.comp_contMDiffOn (contMDiffOn_projIcc (x := (0 : ℝ))
      (y := 1))).congr fun u hu => by
        rw [Function.comp_apply, h, Set.projIcc_of_mem _ hu])
  have h3 : ContDiffOn ℝ 1 (deriv g) (Set.Ioo 0 1) :=
    (h2.mono Set.Ioo_subset_Icc_self).deriv_of_isOpen isOpen_Ioo (WithTop.coe_le_coe.2 le_top)
  have hx : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  have h4 : DifferentiableAt ℝ (deriv g) (1 / 2) :=
    (h3.differentiableOn one_ne_zero).differentiableAt (isOpen_Ioo.mem_nhds hx)
  have h5 : deriv g = fun u => 1 / 2 + 2 * |u - 1 / 2| := funext fun u =>
    (Clasper.hasDerivAt_mul_abs_arc u).deriv
  rw [h5] at h4
  have h4' : DifferentiableAt ℝ (fun u : ℝ => 1 / 2 + 2 * |u - 1 / 2|) ((0 : ℝ) + 1 / 2) := by
    rwa [zero_add]
  have h6 := ((h4'.comp (0 : ℝ) (differentiableAt_id.add_const (1 / 2 : ℝ))).sub_const
    (1 / 2 : ℝ)).div_const 2
  refine not_differentiableAt_abs_zero (h6.congr_of_eventuallyEq (Filter.Eventually.of_forall ?_))
  intro v
  simp only [Function.comp_apply, id_eq, add_sub_cancel_right, add_sub_cancel_left,
    mul_div_cancel_left₀ _ (two_ne_zero (α := ℝ))]

/-- There is no link with an arc in the real line, which has no boundary. -/
theorem isEmpty_link_arc_line (P : Fin 1 × Bool → ℝ) : IsEmpty (Link 𝓘(ℝ, ℝ) ℝ P 0) :=
  ⟨fun γ => one_ne_zero γ.arcs_eq_zero_of_boundaryless⟩

/-! ### Examples in the thickened plane -/

/-- The trivial string link: `n` vertical segments over the points `(0, 0), …, (n - 1, 0)` in the
product of the plane and the interval.  Its pattern places the end points of the `k`-th arc at
the points `((k, 0), 0)` and `((k, 0), 1)`. -/
noncomputable def trivialStringLink (n : ℕ) :
    Link ((𝓡 2).prod (𝓡∂ 1)) (EuclideanSpace ℝ (Fin 2) × Set.Icc (0 : ℝ) 1)
      (fun e : Fin n × Bool => (!₂[(e.1 : ℝ), 0], if e.2 then (1 : unitInterval) else 0)) 0 :=
  ofGraph (fun k _ => !₂[(k : ℝ), 0]) (fun _ => contMDiff_const) fun k k' _ h => by
    have h1 : (k : ℝ) = (k' : ℝ) := by simpa using congrFun (congrArg (fun v => v.ofLp) h) 0
    exact Fin.ext (by exact_mod_cast h1)

/-- The arcs of the trivial string link. -/
theorem trivialStringLink_arc (n : ℕ) (k : Fin n) (t : Set.Icc (0 : ℝ) 1) :
    (trivialStringLink n).arc k t = (!₂[(k : ℝ), 0], t) := rfl

/-- The end points of the trivial string link: the `k`-th arc runs from the bottom to the top. -/
theorem trivialStringLink_endPoint (n : ℕ) (k : Fin n) :
    (trivialStringLink n).endPoint (k, false) = (!₂[(k : ℝ), 0], 0) ∧
      (trivialStringLink n).endPoint (k, true) = (!₂[(k : ℝ), 0], 1) :=
  ⟨rfl, rfl⟩

/-- The image of the trivial string link. -/
theorem carrier_trivialStringLink (n : ℕ) :
    (trivialStringLink n).carrier = {q | ∃ k : Fin n, q.1 = !₂[(k : ℝ), 0]} := by
  ext q
  rw [mem_carrier]
  constructor
  · rintro (⟨k, t, rfl⟩ | ⟨j, -⟩)
    · exact ⟨k, rfl⟩
    · exact j.elim0
  · rintro ⟨k, hk⟩
    exact Or.inl ⟨k, q.2, Prod.ext hk.symm rfl⟩

/-- The trivial string link meets the boundary of the thickened plane in the `2n` points
`((k, 0), 0)` and `((k, 0), 1)`. -/
theorem carrier_trivialStringLink_inter_boundary (n : ℕ) :
    (trivialStringLink n).carrier ∩
        ((𝓡 2).prod (𝓡∂ 1)).boundary (EuclideanSpace ℝ (Fin 2) × Set.Icc (0 : ℝ) 1) =
      {q | (∃ k : Fin n, q.1 = !₂[(k : ℝ), 0]) ∧ (q.2 = 0 ∨ q.2 = 1)} := by
  rw [carrier_inter_boundary']
  ext q
  constructor
  · rintro ⟨⟨k, b⟩, rfl⟩
    refine ⟨⟨k, rfl⟩, ?_⟩
    cases b
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro ⟨⟨k, hk⟩, h | h⟩
    · exact ⟨(k, false), Prod.ext hk.symm h.symm⟩
    · exact ⟨(k, true), Prod.ext hk.symm h.symm⟩

/-- A link of the pattern of the trivial string link on two strands keeps the labels of the
strands: its arc `0` does not start at the point `((1, 0), 0)`, where the arc `1` starts. -/
theorem arc_zero_ne_of_pattern_trivialStringLink
    (γ : Link ((𝓡 2).prod (𝓡∂ 1)) (EuclideanSpace ℝ (Fin 2) × Set.Icc (0 : ℝ) 1)
      (fun e : Fin 2 × Bool => (!₂[(e.1 : ℝ), 0], if e.2 then (1 : unitInterval) else 0)) 0) :
    γ.arc 0 (0 : unitInterval) ≠ (!₂[(1 : ℝ), 0], 0) := by
  rw [γ.arc_zero]
  intro h
  have h2 : (!₂[((0 : Fin 2) : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) = !₂[(1 : ℝ), 0] :=
    congrArg Prod.fst h
  have h3 := congrFun (congrArg (fun v => v.ofLp) h2) 0
  simp at h3

section Thickened

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [BoundarylessManifold I S] {a c : ℕ} {P : Fin a × Bool → S × Set.Icc (0 : ℝ) 1}

/-- An arc of a link in a thickened manifold `S × [0, 1]` leaves its initial point with non-zero
vertical speed: if its height is the restriction of a function `g` differentiable at `0`, then
the derivative of `g` at `0` is not zero.  Otherwise the arc would have at its initial point the
velocity of its projection to the bottom or the top, along which every function that vanishes on
the boundary is constant. -/
theorem deriv_height_ne_zero (γ : Link (I.prod (𝓡∂ 1)) (S × Set.Icc (0 : ℝ) 1) P c) (i : Fin a)
    {g : ℝ → ℝ} (hg : ∀ s : Set.Icc (0 : ℝ) 1, ((γ.arc i s).2 : ℝ) = g s)
    (hd : DifferentiableAt ℝ g 0) : deriv g 0 ≠ 0 := by
  intro h0
  obtain ⟨f, hf, hfb, hfd⟩ := γ.arc_transverse' i 0 (Or.inl rfl)
  apply hfd
  have harc : MDifferentiableAt (𝓡∂ 1) (I.prod (𝓡∂ 1)) (γ.arc i) 0 :=
    (γ.arc_contMDiff i).mdifferentiableAt (by simp)
  have ha : MDifferentiableAt (𝓡∂ 1) I (fun s => (γ.arc i s).1) 0 :=
    (contMDiff_fst.comp (γ.arc_contMDiff i)).mdifferentiableAt (by simp)
  have hb : MDifferentiableAt (𝓡∂ 1) (𝓡∂ 1) (fun s => (γ.arc i s).2) 0 :=
    (contMDiff_snd.comp (γ.arc_contMDiff i)).mdifferentiableAt (by simp)
  have hb0 : mfderiv (𝓡∂ 1) (𝓡∂ 1) (fun s => (γ.arc i s).2) 0 = 0 :=
    Clasper.mfderiv_Icc_eq_zero_of_deriv_eq_zero hb hg hd h0
  -- the initial point lies at the bottom or at the top
  have hlev : ((γ.arc i 0).2 : ℝ) = 0 ∨ ((γ.arc i 0).2 : ℝ) = 1 := by
    have h1 := (γ.arc_mem_boundary_iff i 0).2 (Or.inl rfl)
    rw [ModelWithCorners.boundary_of_boundaryless_left] at h1
    have h2 : (γ.arc i 0).2 ∈ (𝓡∂ 1).boundary (Set.Icc (0 : ℝ) 1) := h1.2
    rw [boundary_Icc] at h2
    rcases h2 with h | h
    · exact Or.inl (congrArg Subtype.val h)
    · exact Or.inr (congrArg Subtype.val h)
  -- the projection of the arc to that level has the same velocity at the initial point
  have hβ : MDifferentiableAt (𝓡∂ 1) (I.prod (𝓡∂ 1))
      (fun s => ((γ.arc i s).1, (γ.arc i 0).2)) 0 := ha.prodMk mdifferentiableAt_const
  have e1 : mfderiv (𝓡∂ 1) (I.prod (𝓡∂ 1)) (γ.arc i) 0 =
      mfderiv (𝓡∂ 1) (I.prod (𝓡∂ 1)) (fun s => ((γ.arc i s).1, (γ.arc i 0).2)) 0 := by
    have h1 : γ.arc i = fun s => ((γ.arc i s).1, (γ.arc i s).2) := rfl
    rw [h1, mfderiv_prodMk ha hb, mfderiv_prodMk ha mdifferentiableAt_const, hb0, mfderiv_const]
  have hfβ : (fun s : Set.Icc (0 : ℝ) 1 => f ((γ.arc i s).1, (γ.arc i 0).2)) = fun _ => 0 :=
    funext fun s => hfb _ (by
      rw [ModelWithCorners.boundary_of_boundaryless_left]
      refine ⟨Set.mem_univ _, ?_⟩
      change (γ.arc i 0).2 ∈ (𝓡∂ 1).boundary (Set.Icc (0 : ℝ) 1)
      rw [boundary_Icc]
      rcases hlev with h | h
      · exact Or.inl (Subtype.ext h)
      · exact Or.inr (Subtype.ext h))
  have hfd' : MDifferentiableAt (I.prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) f (γ.arc i 0) :=
    hf.mdifferentiableAt (by simp)
  have c1 : mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (fun s => f (γ.arc i s)) 0 =
      (mfderiv (I.prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) f (γ.arc i 0)).comp
        (mfderiv (𝓡∂ 1) (I.prod (𝓡∂ 1)) (γ.arc i) 0) := mfderiv_comp 0 hfd' harc
  have c2 : mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (fun s => f ((γ.arc i s).1, (γ.arc i 0).2)) 0 =
      (mfderiv (I.prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) f (γ.arc i 0)).comp
        (mfderiv (𝓡∂ 1) (I.prod (𝓡∂ 1)) (fun s => ((γ.arc i s).1, (γ.arc i 0).2)) 0) :=
    mfderiv_comp 0 hfd' hβ
  rw [c1, e1, ← c2, hfβ, mfderiv_const]
  rfl

end Thickened

/-- No link in the thickened plane has an arc whose height at the time `t` is `t²`, such as
`t ↦ ((t, 0), t²)`: this arc is smooth, injective, has non-vanishing velocity and meets the
boundary exactly in its end points, but it is tangent to the bottom at its initial point.  The
arcs of a link are transverse to the boundary. -/
theorem not_arc_height_sq {a : ℕ}
    {P : Fin a × Bool → EuclideanSpace ℝ (Fin 2) × Set.Icc (0 : ℝ) 1}
    (γ : Link ((𝓡 2).prod (𝓡∂ 1)) (EuclideanSpace ℝ (Fin 2) × Set.Icc (0 : ℝ) 1) P 0)
    (i : Fin a) : ¬ ∀ s : Set.Icc (0 : ℝ) 1, ((γ.arc i s).2 : ℝ) = (s : ℝ) ^ 2 := by
  intro h
  have hd : HasDerivAt (fun u : ℝ => u ^ 2) (2 * (0 : ℝ) ^ (2 - 1) * 1) (0 : ℝ) :=
    (hasDerivAt_id' (0 : ℝ)).pow 2
  refine deriv_height_ne_zero γ i (g := fun u : ℝ => u ^ 2) h hd.differentiableAt ?_
  rw [hd.deriv]
  norm_num

/-! ### An arc and a circle in the thickened plane -/

/-- A link with an arc and a circle in the thickened plane: the vertical segment over the origin
together with the unit circle about the point `(3, 0)` at the height `1 / 2`. -/
noncomputable def segmentCircle :
    Link ((𝓡 2).prod (𝓡∂ 1)) (EuclideanSpace ℝ (Fin 2) × Set.Icc (0 : ℝ) 1)
      (fun e : Fin 1 × Bool => (!₂[(0 : ℝ), 0], if e.2 then (1 : unitInterval) else 0)) 1 :=
  ofGraphLink (fun _ _ => !₂[(0 : ℝ), 0]) (fun _ => contMDiff_const)
    (fun k k' _ _ => Subsingleton.elim k k')
    (liftedCircle 3 (fun _ => 1 / 2) contDiff_const (fun _ => rfl)
      fun _ => ⟨by norm_num, by norm_num⟩)
    (fun _ _ => by
      change (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1
      constructor <;> norm_num)
    (fun _ _ s h => by
      have h1 : (0 : ℝ) = 3 + Real.cos s := congrFun (congrArg (fun v => v.ofLp) h) 0
      linarith [Real.neg_one_le_cos s])

/-- The arc of the fixture `segmentCircle` is the vertical segment over the origin. -/
theorem segmentCircle_arc (t : Set.Icc (0 : ℝ) 1) :
    segmentCircle.arc 0 t = (!₂[(0 : ℝ), 0], t) := rfl

/-- The circle of the fixture `segmentCircle` is the unit circle about the point `(3, 0)`, run
counterclockwise at the height `1 / 2`. -/
theorem segmentCircle_circle (s : ℝ) :
    (segmentCircle.toFun 0 s).1 = !₂[3 + Real.cos s, Real.sin s] ∧
      ((segmentCircle.toFun 0 s).2 : ℝ) = 1 / 2 :=
  ⟨rfl, rfl⟩

/-- The image of the fixture `segmentCircle`: the points over the origin and the points of the
round circle at the height `1 / 2`. -/
theorem carrier_segmentCircle :
    segmentCircle.carrier = {q | q.1 = !₂[(0 : ℝ), 0]} ∪
      {q | (q.1 0 - 3) ^ 2 + q.1 1 ^ 2 = 1 ∧ (q.2 : ℝ) = 1 / 2} := by
  ext q
  rw [mem_carrier]
  constructor
  · rintro (⟨k, t, rfl⟩ | ⟨j, s, rfl⟩)
    · exact Or.inl rfl
    · refine Or.inr ⟨?_, rfl⟩
      change (3 + Real.cos s - 3) ^ 2 + Real.sin s ^ 2 = 1
      rw [add_sub_cancel_left, Real.cos_sq_add_sin_sq]
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inl ⟨0, q.2, Prod.ext h.symm rfl⟩
    · obtain ⟨s, hc, hs⟩ := Knot.exists_cos_eq_sin_eq h1
      refine Or.inr ⟨0, s, Prod.ext ?_ (Subtype.ext h2.symm)⟩
      ext i
      fin_cases i
      · change 3 + Real.cos s = q.1 0
        rw [hc]
        ring
      · exact hs

/-- The link with an arc and a circle meets the boundary of the thickened plane exactly in the
two end points of its arc: the circle stays inside. -/
theorem carrier_segmentCircle_inter_boundary :
    segmentCircle.carrier ∩
        ((𝓡 2).prod (𝓡∂ 1)).boundary (EuclideanSpace ℝ (Fin 2) × Set.Icc (0 : ℝ) 1) =
      {(!₂[(0 : ℝ), 0], 0), (!₂[(0 : ℝ), 0], 1)} := by
  rw [carrier_inter_boundary']
  ext q
  constructor
  · rintro ⟨⟨k, b⟩, rfl⟩
    cases b
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (h | h)
    · exact ⟨(0, false), h.symm⟩
    · exact ⟨(0, true), h.symm⟩

/-- No link in the thickened plane has a circle component whose height at the parameter `s` is
`(1 + cos s) / 2`, such as the circle `s ↦ ((cos s, sin s), (1 + cos s) / 2)`: this is a smooth
embedded circle, but it touches the top at `s = 0` and the bottom at `s = π`.  The circles of a
link lie in the interior of the manifold. -/
theorem not_circle_height_cos {a c : ℕ}
    {P : Fin a × Bool → EuclideanSpace ℝ (Fin 2) × Set.Icc (0 : ℝ) 1}
    (γ : Link ((𝓡 2).prod (𝓡∂ 1)) (EuclideanSpace ℝ (Fin 2) × Set.Icc (0 : ℝ) 1) P c)
    (j : Fin c) : ¬ ∀ s : ℝ, ((γ.toFun j s).2 : ℝ) = (1 + Real.cos s) / 2 := by
  intro h
  have h1 := (mem_interior_thickened_iff _).1 (γ.circle_mem_interior j Real.pi)
  rw [h Real.pi, Real.cos_pi] at h1
  norm_num at h1

/-- The vertical segment over the origin and the unit circle about the point `(1, 0)` at the
height `1 / 2` are not an arc and a circle of one link of the thickened plane: they cross at the
point `((0, 0), 1 / 2)`, and the arcs of a link are disjoint from its circles. -/
theorem not_circle_of_arc_segment {a c : ℕ}
    {P : Fin a × Bool → EuclideanSpace ℝ (Fin 2) × Set.Icc (0 : ℝ) 1}
    (γ : Link ((𝓡 2).prod (𝓡∂ 1)) (EuclideanSpace ℝ (Fin 2) × Set.Icc (0 : ℝ) 1) P c)
    (i : Fin a) (j : Fin c) (harc : ∀ t, γ.arc i t = (!₂[(0 : ℝ), 0], t)) :
    ¬ ∀ s : ℝ, (γ.toFun j s).1 = !₂[1 + Real.cos s, Real.sin s] ∧
      ((γ.toFun j s).2 : ℝ) = 1 / 2 := by
  intro h
  obtain ⟨h1, h2⟩ := h Real.pi
  apply γ.arc_ne_circle i ⟨1 / 2, by norm_num, by norm_num⟩ j Real.pi
  rw [harc]
  refine Prod.ext ?_ (Subtype.ext h2.symm)
  rw [h1, Real.cos_pi, Real.sin_pi]
  norm_num

/-! ### Examples in the annulus -/

/-- The arc in the annulus `Circle × [0, 1]` that is the graph of the angle function `b`: at the
height `s` it passes through the point of the circle of angle `b s`.  The angles `b 0` and `b 1`
are multiples of `2π`, so that the arc runs from the point `(1, 0)` of the lower boundary circle
to the point `(1, 1)` of the upper one. -/
noncomputable def annulusArc (b : ℝ → ℝ) (hb : ContDiff ℝ ∞ b) (h0 : Circle.exp (b 0) = 1)
    (h1 : Circle.exp (b 1) = 1) :
    Link ((𝓡 1).prod (𝓡∂ 1)) (Circle × Set.Icc (0 : ℝ) 1)
      (fun e : Fin 1 × Bool => ((1 : Circle), if e.2 then (1 : unitInterval) else 0)) 0 :=
  { ofGraph (J := 𝓡 1) (fun (_ : Fin 1) (s : Set.Icc (0 : ℝ) 1) => Circle.exp (b s))
      (fun _ => contMDiff_circleExp.comp (hb.contMDiff.comp contMDiff_subtypeVal_Icc))
      (fun _ _ _ _ => Subsingleton.elim _ _) with
    arc_zero' := fun _ => Prod.ext h0 rfl
    arc_one' := fun _ => Prod.ext h1 rfl }

/-- The arc of the fixture `annulusArc`. -/
theorem annulusArc_arc (b : ℝ → ℝ) (hb : ContDiff ℝ ∞ b) (h0 : Circle.exp (b 0) = 1)
    (h1 : Circle.exp (b 1) = 1) (s : Set.Icc (0 : ℝ) 1) :
    (annulusArc b hb h0 h1).arc 0 s = (Circle.exp (b s), s) := rfl

/-- Arcs in the annulus that are graphs of angle functions are classified by their winding: two
such arcs, from `(1, 0)` to `(1, 1)`, are equivalent exactly when their angles increase by the
same amount from the bottom to the top.  This is where the isotopy is relative to the end
points: an isotopy that lets the upper end point turn around its circle unwinds every such
arc. -/
theorem equivalent_iff_angle_sub_eq
    (γ γ' : Link ((𝓡 1).prod (𝓡∂ 1)) (Circle × Set.Icc (0 : ℝ) 1)
      (fun e : Fin 1 × Bool => ((1 : Circle), if e.2 then (1 : unitInterval) else 0)) 0)
    {b b' : ℝ → ℝ} (hb : ContDiff ℝ ∞ b) (hb' : ContDiff ℝ ∞ b')
    (hγ : ∀ s : Set.Icc (0 : ℝ) 1, γ.arc 0 s = (Circle.exp (b s), s))
    (hγ' : ∀ s : Set.Icc (0 : ℝ) 1, γ'.arc 0 s = (Circle.exp (b' s), s)) :
    γ.Equivalent γ' ↔ b 1 - b 0 = b' 1 - b' 0 := by
  constructor
  · rintro ⟨ψ, hsm, hψ0, hfix, harc, -⟩
    obtain ⟨φ, hφ0, hφ⟩ := harc 0
    have hφ1 := diffeomorph_Icc_apply_one hφ0
    have hp0 : Set.projIcc (0 : ℝ) 1 zero_le_one 0 = (0 : unitInterval) := Set.projIcc_left _
    have hp1 : Set.projIcc (0 : ℝ) 1 zero_le_one 1 = (1 : unitInterval) := Set.projIcc_right _
    have hcφ : Continuous fun s : ℝ => φ (Set.projIcc 0 1 zero_le_one s) :=
      φ.continuous.comp continuous_projIcc
    have hc : Continuous fun s : ℝ => γ.arc 0 (φ (Set.projIcc 0 1 zero_le_one s)) :=
      (γ.continuous_arc 0).comp hcφ
    have hF : Continuous fun p : ℝ × ℝ =>
        (ψ p.1 (γ.arc 0 (φ (Set.projIcc 0 1 zero_le_one p.2)))).1 :=
      continuous_fst.comp
        (hsm.continuous.comp (continuous_fst.prodMk (hc.comp continuous_snd)))
    have hside0 : ∀ t, ψ t (γ.arc 0 (φ (Set.projIcc 0 1 zero_le_one 0))) =
        ((1 : Circle), (0 : unitInterval)) := by
      intro t
      rw [hp0, hφ0, γ.arc_zero]
      exact hfix t (0, false)
    have hside1 : ∀ t, ψ t (γ.arc 0 (φ (Set.projIcc 0 1 zero_le_one 1))) =
        ((1 : Circle), (1 : unitInterval)) := by
      intro t
      rw [hp1, hφ1, γ.arc_one]
      exact hfix t (0, true)
    have key := Circle.angle_sub_eq_of_homotopy_rel hF
      (fun t => by simp only [hside0]) (fun t => by simp only [hside1])
      (β := fun s => b (φ (Set.projIcc 0 1 zero_le_one s)))
      (β' := fun s => b' (Set.projIcc 0 1 zero_le_one s))
      (hb.continuous.comp (continuous_subtype_val.comp hcφ))
      (hb'.continuous.comp (continuous_subtype_val.comp (continuous_projIcc (h := zero_le_one))))
      (fun s => by
        change (ψ 0 (γ.arc 0 (φ (Set.projIcc 0 1 zero_le_one s)))).1 = _
        rw [hψ0, hγ]
        rfl)
      (fun s => by
        change (ψ 1 (γ.arc 0 (φ (Set.projIcc 0 1 zero_le_one s)))).1 = _
        rw [← hφ, hγ'])
    simp only [hp0, hp1, hφ0, hφ1] at key
    simpa using key
  · intro h
    have he0 : Circle.exp (b 0) = 1 :=
      congrArg Prod.fst ((hγ 0).symm.trans (γ.arc_zero 0))
    have he0' : Circle.exp (b' 0) = 1 :=
      congrArg Prod.fst ((hγ' 0).symm.trans (γ'.arc_zero 0))
    have hδ : Circle.exp (b' 0 - b 0) = 1 := by
      rw [Circle.exp_sub, he0, he0', div_one]
    have hd : ContDiff ℝ ∞ fun s => b' s - b s - (b' 0 - b 0) :=
      (hb'.sub hb).sub contDiff_const
    refine ⟨annulusShear _ hd, contMDiff_annulusShear _ hd, annulusShear_zero _ hd, ?_, ?_,
      fun j => j.elim0⟩
    · rintro t ⟨i, e⟩
      cases e
      · simp
      · have h1 : b' 1 - b 1 - (b' 0 - b 0) = 0 := by linarith
        simp [h1]
    · intro i
      obtain rfl : i = 0 := Subsingleton.elim _ _
      refine ⟨Diffeomorph.refl _ _ _, rfl, fun t => ?_⟩
      change γ'.arc 0 t = annulusShear _ hd 1 (γ.arc 0 t)
      rw [hγ, hγ', annulusShear_apply]
      refine Prod.ext ?_ rfl
      change Circle.exp (b' t) =
        Circle.exp (1 * (b' t - b t - (b' 0 - b 0))) * Circle.exp (b t)
      rw [← Circle.exp_add]
      have h2 : 1 * (b' (t : ℝ) - b t - (b' 0 - b 0)) + b t = b' t - (b' 0 - b 0) := by ring
      rw [h2, Circle.exp_sub, hδ, div_one]

/-- The arc of the annulus that turns `n` times around while it climbs from `(1, 0)` to
`(1, 1)`: at the height `s` it passes through the point of angle `2π n s`.  For `n = 0` it is
the radial segment. -/
noncomputable def turnArc (n : ℤ) :
    Link ((𝓡 1).prod (𝓡∂ 1)) (Circle × Set.Icc (0 : ℝ) 1)
      (fun e : Fin 1 × Bool => ((1 : Circle), if e.2 then (1 : unitInterval) else 0)) 0 :=
  annulusArc (fun s => 2 * Real.pi * n * s) (contDiff_const.mul contDiff_id) (by simp)
    (by
      rw [mul_one, mul_comm]
      exact Circle.exp_int_mul_two_pi n)

/-- The arc of the fixture `turnArc`. -/
theorem turnArc_arc (n : ℤ) (s : Set.Icc (0 : ℝ) 1) :
    (turnArc n).arc 0 s = (Circle.exp (2 * Real.pi * n * s), s) := rfl

/-- The arc that does not turn is the radial segment over the point `1` of the circle. -/
theorem turnArc_zero_arc (s : Set.Icc (0 : ℝ) 1) : (turnArc 0).arc 0 s = (1, s) := by
  rw [turnArc_arc]
  simp

/-- At the height `1 / 2` the arc that turns once passes through the point `-1` of the circle,
which is opposite to the point `1` through which the radial segment passes. -/
theorem turnArc_one_arc_half :
    (turnArc 1).arc 0 ⟨1 / 2, by norm_num, by norm_num⟩ =
      (Circle.exp Real.pi, ⟨1 / 2, by norm_num, by norm_num⟩) := by
  rw [turnArc_arc]
  refine Prod.ext ?_ rfl
  change Circle.exp (2 * Real.pi * ((1 : ℤ) : ℝ) * (1 / 2)) = Circle.exp Real.pi
  congr 1
  push_cast
  ring

/-- The arcs `turnArc n` are pairwise inequivalent: the number of turns is kept by an isotopy
relative to the end points.  So there are infinitely many classes of links of one pattern in
the annulus. -/
theorem equivalent_turnArc_iff (m n : ℤ) : (turnArc m).Equivalent (turnArc n) ↔ m = n := by
  rw [equivalent_iff_angle_sub_eq (turnArc m) (turnArc n)
    (b := fun s => 2 * Real.pi * m * s) (b' := fun s => 2 * Real.pi * n * s)
    (contDiff_const.mul contDiff_id) (contDiff_const.mul contDiff_id)
    (turnArc_arc m) (turnArc_arc n)]
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  constructor
  · intro h
    have h1 : (2 * Real.pi) * (m : ℝ) = (2 * Real.pi) * (n : ℝ) := by linarith
    exact_mod_cast mul_left_cancel₀ hpi h1
  · rintro rfl
    rfl

/-- The radial segment is not equivalent to the arc that turns once around the annulus. -/
theorem not_equivalent_turnArc_zero_one : ¬ (turnArc 0).Equivalent (turnArc 1) := by
  rw [equivalent_turnArc_iff]
  exact zero_ne_one

/-- The clause on the end points cannot be dropped: an isotopy of the annulus that fixes the lower
boundary circle and turns the upper one carries the radial segment onto the arc that turns `n`
times. -/
theorem exists_isotopy_turnArc (n : ℤ) :
    ∃ ψ : ℝ → (Circle × Set.Icc (0 : ℝ) 1) ≃ₘ⟮(𝓡 1).prod (𝓡∂ 1), (𝓡 1).prod (𝓡∂ 1)⟯
        (Circle × Set.Icc (0 : ℝ) 1),
      ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 1).prod (𝓡∂ 1))) ((𝓡 1).prod (𝓡∂ 1)) ∞
          (fun p : ℝ × (Circle × Set.Icc (0 : ℝ) 1) => ψ p.1 p.2) ∧
        ψ 0 = Diffeomorph.refl ((𝓡 1).prod (𝓡∂ 1)) (Circle × Set.Icc (0 : ℝ) 1) ∞ ∧
        (∀ t z, ψ t (z, (0 : unitInterval)) = (z, (0 : unitInterval))) ∧
        ∀ s, (turnArc n).arc 0 s = ψ 1 ((turnArc 0).arc 0 s) := by
  have hd : ContDiff ℝ ∞ fun s : ℝ => 2 * Real.pi * n * s := contDiff_const.mul contDiff_id
  refine ⟨annulusShear _ hd, contMDiff_annulusShear _ hd, annulusShear_zero _ hd, ?_, ?_⟩
  · intro t z
    simp
  · intro s
    rw [turnArc_zero_arc, turnArc_arc]
    simp

/-- A real equivalence of links with arcs: the radial segment is equivalent to the arc through
the points of angle `s * (1 - s)`, which leaves the segment and comes back to it. -/
theorem equivalent_turnArc_zero_of_arc
    (γ : Link ((𝓡 1).prod (𝓡∂ 1)) (Circle × Set.Icc (0 : ℝ) 1)
      (fun e : Fin 1 × Bool => ((1 : Circle), if e.2 then (1 : unitInterval) else 0)) 0)
    (hγ : ∀ s : Set.Icc (0 : ℝ) 1, γ.arc 0 s = (Circle.exp ((s : ℝ) * (1 - s)), s)) :
    (turnArc 0).Equivalent γ := by
  rw [equivalent_iff_angle_sub_eq (turnArc 0) γ
    (b := fun s => 2 * Real.pi * (0 : ℤ) * s) (b' := fun s => s * (1 - s))
    (contDiff_const.mul contDiff_id) (contDiff_id.mul (contDiff_const.sub contDiff_id))
    (turnArc_arc 0) hγ]
  simp

/-! ### Examples in space -/

/-- The unknot in `ℝ³` as a link without arcs. -/
noncomputable def unknot :
    Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (fun e : Fin 0 × Bool => e.1.elim0) 1 :=
  ofLink Knot.unknot

/-- The left-handed trefoil in `ℝ³` as a link without arcs. -/
noncomputable def leftTrefoil :
    Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (fun e : Fin 0 × Bool => e.1.elim0) 1 :=
  ofLink Knot.leftTrefoil

/-- The closed link of the fixture `unknot` is the unknot, and it has no arcs. -/
theorem toLink_unknot : unknot.toLink = Knot.unknot := rfl

/-- The closed link of the fixture `leftTrefoil` is the left-handed trefoil. -/
theorem toLink_leftTrefoil : leftTrefoil.toLink = Knot.leftTrefoil := rfl

/-- The image of the unknot is that of the closed link `Knot.unknot`. -/
theorem carrier_unknot : unknot.carrier = Knot.unknot.carrier := carrier_eq_toLink_carrier _

/-- There is no link with an arc in `ℝ³`, which has no boundary. -/
theorem isEmpty_link_arc_space (c : ℕ) (P : Fin 1 × Bool → EuclideanSpace ℝ (Fin 3)) :
    IsEmpty (Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) P c) :=
  ⟨fun γ => one_ne_zero γ.arcs_eq_zero_of_boundaryless⟩

/-- For closed links in `ℝ³`, equivalence is isotopy in the sense of `Knot.Link.IsotopicB`. -/
theorem equivalent_iff_isotopic (c : ℕ) {P : Fin 0 × Bool → EuclideanSpace ℝ (Fin 3)}
    (γ γ' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) P c) :
    γ.Equivalent γ' ↔ γ.toLink.IsotopicB γ'.toLink :=
  equivalent_iff_isotopic_toLink

/-- A translate of the unknot is equivalent to the unknot. -/
theorem equivalent_translate_unknot (v : EuclideanSpace ℝ (Fin 3))
    (γ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (fun e : Fin 0 × Bool => e.1.elim0) 1)
    (hγ : ∀ t, γ.toFun 0 t = Knot.unknot 0 t + v) : γ.Equivalent unknot := by
  refine equivalent_iff_isotopic_toLink.2 ?_
  have h : γ.toLink = Knot.unknot.translate v := by
    apply Knot.Link.ext
    intro j t
    obtain rfl : j = 0 := Subsingleton.elim _ _
    exact hγ t
  rw [h]
  exact Knot.Link.translate_isotopic Knot.unknot v

/-- The unknot is equivalent to itself. -/
theorem equivalent_unknot_self : unknot.Equivalent unknot := Equivalent.refl _

/-- The trefoil is not equivalent to the unknot. -/
theorem not_equivalent_leftTrefoil_unknot : ¬ leftTrefoil.Equivalent unknot := by
  intro h
  obtain ⟨ψ, hψ⟩ := h.exists_image_carrier
  apply Knot.not_coarseEquivalent_leftTrefoil_unknot
  refine ⟨ψ.toHomeomorph, ?_⟩
  have h1 : unknot.carrier = ψ '' leftTrefoil.carrier := hψ
  rw [carrier_eq_toLink_carrier, carrier_eq_toLink_carrier] at h1
  exact h1.symm

end Sanity

end Link

end Clasper
