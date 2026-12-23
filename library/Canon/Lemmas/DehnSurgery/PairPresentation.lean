/-
Surgery maps and tubes off the surgery link: the surgery on the empty link, the image of a tube
under a surgery map, and tubes whose parallels bound discs.
-/
import Canon.Knot.Framing
import Canon.Lemmas.DehnSurgery.TubeFraming
import Canon.Lemmas.Knot.SolidTorusWinding
import Canon.Lemmas.Knot.SphereFramingLinking
import Canon.Lemmas.Knot.TubePreservesOrientation
import Canon.Lemmas.Knot.TubeTransfer
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Manifold.Orientation.OpensExtend
import Canon.Lemmas.Manifold3.OrientedSurgeryUnique
import Canon.Lemmas.Manifold3.SurgeryMap
import Canon.Manifold3.SurgeryMap
import Canon.WRT.LinkTrace

/-!
# Tubes carried by a surgery map

A surgery map `g : Y → M` identifies the complement of the surgery link in `Y` with an open part
of the result `M`.  A tube of another link of `Y` which lies off the surgery link is carried by
`g` to a tube in `M`; this file builds that tube and decides when it is zero-framed.

## Main results

* `Manifold3.isSurgeryMap_fin_zero_iff`: the surgery maps of the empty link are the smooth
  homeomorphisms which preserve orientation.
* `Knot.Tube.isZeroFramed_iff_of_homeomorph`: a homeomorphism of the ambient manifolds which
  carries a tube to a tube carries zero-framed tubes to zero-framed tubes.
* `Knot.Tube.isZeroFramed_of_disc`: a tube whose parallels bound discs off their components is
  zero-framed.
* `Knot.Tube.isZeroFramed_iff_corePair`: in the 3-sphere a tube is zero-framed when the
  components have linking number zero with their parallels.
* `Manifold3.IsSurgeryMap.exists_tube`: the image under a surgery map of a tube off the surgery
  link is a tube.
* `Manifold3.IsSurgeryMap.exists_isZeroFramed_tube`: the image is zero-framed if the parallels
  of the tube bound discs off the surgery link and off their components.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Knot.Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] {m n : ℕ}
  {L : Link (𝓡 3) M n}

/-- The parametrizations of the tube of a sublink are those of the tube. -/
@[simp] theorem sublink_apply (T : Tube L) (f : Fin m ↪ Fin n) (j : Fin m) (x : ℝ × ℂ) :
    T.sublink f j x = T (f j) x := rfl

/-- A component of a link with its parallel with respect to the tube of a sublink is that
component with its parallel with respect to the tube. -/
theorem corePair_sublink (T : Tube L) (f : Fin m ↪ Fin n) (j : Fin m) :
    (T.sublink f).corePair j = T.corePair (f j) := rfl

/-- A homeomorphism carries the loops whose class in the abelianised fundamental group is
trivial to such loops: if `γ'` is the image of the loop `γ` under a homeomorphism, then `γ'` is
null-homologous exactly when `γ` is. -/
theorem abelianization_eq_one_iff_of_homeomorph {X X' : Type*} [TopologicalSpace X]
    [TopologicalSpace X'] (h : X ≃ₜ X') {b : X} {b' : X'} (γ : Path b b) (γ' : Path b' b')
    (hγ : ∀ s, γ' s = h (γ s)) :
    Abelianization.of (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ')) = 1 ↔
      Abelianization.of (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) = 1 := by
  obtain rfl : b' = h b := by
    have h0 := hγ 0
    rwa [γ'.source, γ.source] at h0
  obtain rfl : γ' = γ.map h.continuous := Path.ext (funext hγ)
  let e : FundamentalGroup X b ≃* FundamentalGroup X' (h b) :=
    MulEquiv.ofBijective (FundamentalGroup.map (h : C(X, X')) b)
      (FundamentalGroup.map_homeomorph_bijective h b)
  have key : Abelianization.of
        (e (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) = 1 ↔
      Abelianization.of (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) = 1 := by
    rw [← abelianizationCongr_of, map_eq_one_iff _ (MulEquiv.injective _)]
  exact key

/-- If a homeomorphism `φ` of the ambient manifolds carries the `i`-th solid torus of the tube
`T` to that of the tube `T'`, parametrizations included, then the parallel of `T'` is
null-homologous in the complement of its component exactly when the parallel of `T` is. -/
theorem parallelHomology_eq_one_iff_of_homeomorph (T : Tube L) {L' : Link (𝓡 3) M' n}
    (T' : Tube L') (φ : M ≃ₜ M') (i : Fin n) (hφ : ∀ x, T' i x = φ (T i x)) :
    T'.parallelHomology i = 1 ↔ T.parallelHomology i = 1 := by
  have hr : ∀ y : M, y ∈ (Set.range (L i))ᶜ ↔ φ y ∈ (Set.range (L' i))ᶜ := by
    intro y
    refine not_congr ⟨?_, ?_⟩
    · rintro ⟨t, rfl⟩
      exact ⟨t, by rw [← T'.core, hφ, T.core]⟩
    · rintro ⟨t, ht⟩
      refine ⟨t, φ.injective ?_⟩
      rw [← ht, ← T'.core, hφ, T.core]
  exact abelianization_eq_one_iff_of_homeomorph (φ.subtype hr) (T.parallelLoop i)
    (T'.parallelLoop i) fun s => Subtype.ext (hφ _)

/-- A homeomorphism of the ambient manifolds which carries the tube `T` to the tube `T'`,
parametrizations included, carries zero-framed tubes to zero-framed tubes. -/
theorem isZeroFramed_iff_of_homeomorph (T : Tube L) {L' : Link (𝓡 3) M' n} (T' : Tube L')
    (φ : M ≃ₜ M') (hφ : ∀ i x, T' i x = φ (T i x)) : T'.IsZeroFramed ↔ T.IsZeroFramed :=
  forall_congr' fun i => T.parallelHomology_eq_one_iff_of_homeomorph T' φ i (hφ i)

/-- A tube is zero-framed if each of its parallels bounds a disc off its component: if, for
each `i`, a map `D i` of the plane is continuous on the closed unit disc, sends the point
`e^{it}` of the unit circle to the point `T i (t, 1)` of the parallel, and sends no point of the
disc to the `i`-th component. -/
theorem isZeroFramed_of_disc (T : Tube L) (D : Fin n → ℂ → M)
    (hD : ∀ i, ContinuousOn (D i) (Metric.closedBall 0 1))
    (hbd : ∀ (i : Fin n) (t : ℝ), D i (Complex.exp (t * Complex.I)) = T i (t, 1))
    (hoff : ∀ i, ∀ w ∈ Metric.closedBall (0 : ℂ) 1, D i w ∉ Set.range (L i)) :
    T.IsZeroFramed := by
  intro i
  -- the point of the disc at the fraction `r` of the way from `e^{2πis}` to `1`
  let c : unitInterval × unitInterval → ℂ := fun q =>
    (1 - (q.1 : ℝ) : ℝ) * Complex.exp ((2 * Real.pi * (q.2 : ℝ) : ℝ) * Complex.I) + ((q.1 : ℝ) : ℂ)
  have hc : Continuous c := by fun_prop
  have hmem : ∀ q, c q ∈ Metric.closedBall (0 : ℂ) 1 := by
    intro q
    rw [mem_closedBall_zero_iff]
    have h1 : ‖((1 - (q.1 : ℝ) : ℝ) : ℂ) *
        Complex.exp ((2 * Real.pi * (q.2 : ℝ) : ℝ) * Complex.I)‖ = 1 - (q.1 : ℝ) := by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (sub_nonneg.2 q.1.2.2)]
    have h2 : ‖((q.1 : ℝ) : ℂ)‖ = (q.1 : ℝ) := by
      rw [Complex.norm_real, Real.norm_of_nonneg q.1.2.1]
    calc ‖c q‖ ≤ _ := norm_add_le _ _
      _ = 1 := by rw [h1, h2]; ring
  have hone : D i 1 = T i (0, 1) := by
    have h := hbd i 0
    rwa [Complex.ofReal_zero, zero_mul, Complex.exp_zero] at h
  have hF : Continuous fun q => D i (c q) := (hD i).comp_continuous hc hmem
  let F : Path.Homotopy (T.parallelLoop i) (Path.refl (T.framingBase i)) :=
    { toFun := fun q => ⟨D i (c q), hoff i _ (hmem q)⟩
      continuous_toFun := Continuous.subtype_mk hF _
      map_zero_left := fun s => by
        apply Subtype.ext
        show D i (c (0, s)) = T i (2 * Real.pi * s, 1)
        rw [← hbd]
        simp [c]
      map_one_left := fun s => by
        apply Subtype.ext
        show D i (c (1, s)) = T i (0, 1)
        rw [← hone]
        simp [c]
      prop' := fun r s hs => by
        apply Subtype.ext
        rcases hs with rfl | rfl
        · show D i (c (r, 0)) = T i (2 * Real.pi * (0 : unitInterval), 1)
          have h0 : c (r, 0) = 1 := by simp [c]
          rw [h0, hone]
          simp
        · show D i (c (r, 1)) = T i (2 * Real.pi * (1 : unitInterval), 1)
          have h1 : c (r, 1) = 1 := by
            simp only [c, Set.Icc.coe_one, mul_one]
            rw [show ((2 * Real.pi : ℝ) : ℂ) * Complex.I = 2 * Real.pi * Complex.I by
              push_cast; ring, Complex.exp_two_pi_mul_I]
            push_cast
            ring
          rw [h1, hone]
          have h2 := T.periodic i 0 1
          simpa using h2.symm }
  unfold parallelHomology
  have h1 : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (T.parallelLoop i)) = 1 :=
    Quotient.sound ⟨F⟩
  rw [h1, map_one]

section Sphere

variable {L : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- A tube of a link of the 3-sphere is zero-framed exactly when each component has linking
number `0` with its parallel. -/
theorem isZeroFramed_iff_corePair (T : Tube L) :
    T.IsZeroFramed ↔ ∀ i, (T.corePair i).sphereLinkingNumber 0 1 = 0 :=
  forall_congr' fun i => T.abelianization_parallel_eq_one_iff i (T.parallelLoop i) fun _ => rfl

end Sphere

end Knot.Tube

namespace Manifold3

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]

section EmptyLink

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H' M] [IsManifold I' ∞ M]

/-- **Surgery on the empty link.**  The surgery maps of the empty link are the smooth
homeomorphisms which preserve orientation: nothing is removed and nothing is glued in. -/
theorem isSurgeryMap_fin_zero_iff (oY : Manifold.Orientation (𝓡 3) Y)
    {L : Knot.Link (𝓡 3) Y 0} (T : Knot.Tube L) (p q : Fin 0 → ℤ)
    (oM : Manifold.Orientation I' M) (g : Y → M) :
    IsSurgeryMap oY T p q oM g ↔
      ∃ φ : Y ≃ₜ M, (∀ y, φ y = g y) ∧ ContMDiff (𝓡 3) I' ∞ g ∧ oY.Preserves oM g := by
  have hmem : ∀ y : Y, y ∈ L.complement := fun y => by
    rw [Knot.Link.mem_complement]
    exact fun i => i.elim0
  constructor
  · rintro ⟨-, -, h, r, s, he, hes, ⟨oU, hU, heo⟩, -, -, hcov, -⟩
    have hsurj : Function.Surjective g := by
      intro x
      have hx : x ∈ Set.range (fun y : L.complement => g y) ∪ ⋃ i, Set.range (h i) := by
        rw [hcov]
        trivial
      rcases hx with ⟨y, rfl⟩ | hx
      · exact ⟨y, rfl⟩
      · simp at hx
    have hemb : Topology.IsEmbedding g :=
      he.isEmbedding.comp (Topology.IsEmbedding.id.codRestrict _ hmem)
    refine ⟨hemb.toHomeomorphOfSurjective hsurj, fun y => rfl, fun y => ?_, fun y => ?_⟩
    · exact Manifold.contMDiffAt_of_eq_on_opens hes (fun z => rfl) ⟨y, hmem y⟩
    · exact Manifold.Orientation.preservesAt_of_eq_on_opens hU heo (hes.of_le (by simp))
        (fun z => rfl) ⟨y, hmem y⟩
  · rintro ⟨φ, hφ, hgs, hgo⟩
    obtain rfl : ⇑φ = g := funext hφ
    refine ⟨φ.t2Space, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      ?_, ?_, ⟨oY.restrictOpens L.complement,
        Manifold.Orientation.restrictOpens_preserves oY _, fun y => ?_⟩, fun i => i.elim0,
      fun i => i.elim0, ?_, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0⟩
    · exact φ.isOpenEmbedding.comp L.complement.isOpen.isOpenEmbedding_subtypeVal
    · exact hgs.comp contMDiff_subtype_val
    · exact Manifold.Orientation.PreservesAt.comp (hgo _)
        (Manifold.Orientation.restrictOpens_preserves oY _ y) (hgs.mdifferentiableAt (by simp))
        ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
    · ext x
      simp only [Set.mem_union, Set.mem_range, Set.mem_univ, iff_true]
      exact Or.inl ⟨⟨φ.symm x, hmem _⟩, by simp⟩

end EmptyLink

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {oY : Manifold.Orientation (𝓡 3) Y} {L : Knot.Link (𝓡 3) Y n}
  {T : Knot.Tube L} {p q : Fin n → ℤ} {oM : Manifold.Orientation (𝓡 3) M} {g : Y → M}

/-- **The image of a tube under a surgery map.**  A tube `T₀` of a link of `Y`, all of whose
points lie off the surgery link, is carried by a surgery map `g` to a tube of a link of the
result: the parametrizations of the new tube are those of `T₀` followed by `g`. -/
theorem IsSurgeryMap.exists_tube (hg : IsSurgeryMap oY T p q oM g) {k : ℕ}
    {K₀ : Knot.Link (𝓡 3) Y k} (T₀ : Knot.Tube K₀) (hT₀ : ∀ i x, T₀ i x ∈ L.complement) :
    ∃ (K₁ : Knot.Link (𝓡 3) M k) (TK : Knot.Tube K₁), ∀ i x, TK i x = g (T₀ i x) := by
  obtain ⟨_, -, h, r, s, he, hes, ⟨oU, -, heo⟩, -⟩ := hg
  exact ⟨_, (T₀.restrict L.complement
      (fun i t => by
        rw [← T₀.core]
        exact hT₀ i _)
      hT₀).map (fun y : L.complement => g y) hes he.injective
      fun y => (SurgeryData.bijective_mfderiv_of_preservesAt (heo y)).injective,
    fun i x => rfl⟩

/-- **A zero-framed image.**  Let `T₀` be a tube of a knot of `Y` which lies off the surgery
link, and let the parallel of `T₀` bound a disc off the surgery link and off the knot: a map
`D` of the plane, continuous on the closed unit disc, with `D (e^{it}) = T₀ 0 (t, 1)`.  Then
the image of `T₀` under a surgery map is a zero-framed tube of a knot of the result. -/
theorem IsSurgeryMap.exists_isZeroFramed_tube (hg : IsSurgeryMap oY T p q oM g)
    {K₀ : Knot.Link (𝓡 3) Y 1} (T₀ : Knot.Tube K₀) (hT₀ : ∀ x, T₀ 0 x ∈ L.complement)
    (D : ℂ → Y) (hD : ContinuousOn D (Metric.closedBall 0 1))
    (hbd : ∀ t : ℝ, D (Complex.exp (t * Complex.I)) = T₀ 0 (t, 1))
    (hDL : ∀ w ∈ Metric.closedBall (0 : ℂ) 1, D w ∈ L.complement)
    (hDK : ∀ w ∈ Metric.closedBall (0 : ℂ) 1, D w ∉ Set.range (K₀ 0)) :
    ∃ (K₁ : Knot.Link (𝓡 3) M 1) (TK : Knot.Tube K₁),
      (∀ x, TK 0 x = g (T₀ 0 x)) ∧ TK.IsZeroFramed := by
  have hT₀' : ∀ i x, T₀ i x ∈ L.complement := fun i x => by
    rw [Subsingleton.elim i 0]
    exact hT₀ x
  obtain ⟨K₁, TK, hTK⟩ := hg.exists_tube T₀ hT₀'
  refine ⟨K₁, TK, hTK 0, TK.isZeroFramed_of_disc (fun _ w => g (D w)) (fun i => ?_)
    (fun i t => ?_) fun i w hw => ?_⟩
  · exact hg.continuousOn.comp hD hDL
  · rw [Subsingleton.elim i 0, hTK, hbd]
  · rw [Subsingleton.elim i 0]
    rintro ⟨t, ht⟩
    rw [← TK.core, hTK] at ht
    have h1 : T₀ 0 (t, 0) = D w := hg.injOn (hT₀ _) (hDL w hw) ht
    exact hDK w hw ⟨t, by rw [← T₀.core, h1]⟩

end Manifold3
