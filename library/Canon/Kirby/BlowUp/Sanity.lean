/-
Tests for the first Kirby move.
-/
import Canon.Kirby.BlowUp
import Canon.Knot.Ambient
import Canon.Knot.Standard
import Canon.Lemmas.Kirby.ClaspDisc
import Canon.Lemmas.Kirby.FlatDisc
import Canon.Lemmas.Kirby.HopfDisc
import Canon.Lemmas.Knot.LinkingDeterminant
import Canon.Lemmas.Knot.SpanningDisc
import Canon.Lemmas.Knot.TrefoilKnotted

/-!
# Tests for `Kirby.IsStabilization`

* Examples: adding a last circle with framing `1` or `-1` to the standard trivial link, and taking
  it away again; the unknot with framing `±1` and the empty link; the deletion of a component with
  framing `±1` that bounds a disc missing the others.
* Non-examples: a knot and the Hopf link, whatever the framings (each circle of the Hopf link
  meets every disc spanned by the other); a great circle and the clasp link, of the type of the
  Whitehead link, whose linking numbers vanish; the empty link and the trefoil, whatever its framing
  (the trefoil is knotted and bounds no embedded disc); a new circle with a framing other than
  `±1`; changed framings on the old circles; a framed link and itself.
* Properties: the move is symmetric, changes the number of components by one and the sum of the
  framings by `±1`, and keeps the remaining components; in `ℝ³` the component inserted or
  eliminated is carried onto the standard unknot by a homeomorphism of the space; it is
  respected by relabelling and reorienting the components, by smooth injective immersions of the
  ambient manifold and by the passage from `ℝ³` to the 3-sphere; the component inserted or
  eliminated has linking number zero with the others, and in the 3-sphere the move keeps the
  absolute value of the determinant of the linking matrix and the values of its linking form.
-/

namespace Kirby

open scoped Manifold ContDiff

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [Fact (Knot.IsSphereOrSpace (𝓡 3) M)] {m n : ℕ}

/-! ### Components bounding a disc that misses the others -/

/-- Every component of the standard trivial link is unknotted and unlinked from the others: it
bounds the flat disc it encloses in the plane `z = 0`. -/
theorem isSplitUnknot_unlink (n : ℕ) (k : Fin n) : IsSplitUnknot (Knot.unlink n) k :=
  exists_disc_unlinkCurve n k

/-- The standard unknot bounds a disc. -/
theorem isSplitUnknot_unknot : IsSplitUnknot Knot.unknot 0 := by
  refine ⟨flatDisc 0, contMDiff_flatDisc _, (flatDisc_injective _).injOn,
    fun w _ => mfderiv_flatDisc_injective _ w, fun t => ?_,
    fun j hj => absurd (Subsingleton.elim j 0) hj⟩
  rw [flatDisc_exp]
  exact (congrFun Knot.unknotCurve_eq_xyCircle t).symm

/-- Neither component of the Hopf link is unlinked from the other: every disc bounded by one of
the two circles meets the other circle. -/
theorem not_isSplitUnknot_hopfLink (k : Fin 2) : ¬ IsSplitUnknot Knot.hopfLink k := by
  rintro ⟨d, hd, -, -, hb, hmiss⟩
  have hc : ContinuousOn d (Metric.closedBall 0 1) := hd.continuous.continuousOn
  fin_cases k
  · obtain ⟨w, hw, s, hs⟩ := exists_eq_xzCircle_of_boundary_xyCircle hc (fun t => by
      rw [hb t]
      exact congrFun (Knot.hopfCurve_zero.trans Knot.unknotCurve_eq_xyCircle) t)
    refine hmiss 1 (by decide) s ⟨w, hw, ?_⟩
    rw [hs]
    exact (congrFun Knot.hopfCurve_one s).symm
  · obtain ⟨w, hw, s, hs⟩ := exists_eq_xyCircle_of_boundary_xzCircle hc (fun t => by
      rw [hb t]
      exact congrFun Knot.hopfCurve_one t)
    refine hmiss 0 (by decide) s ⟨w, hw, ?_⟩
    rw [hs]
    exact (congrFun (Knot.hopfCurve_zero.trans Knot.unknotCurve_eq_xyCircle) s).symm

/-- Unlinked means linking number zero, in `ℝ³`: a component that bounds an embedded disc missing
the other components has linking number zero with each of them. -/
theorem IsSplitUnknot.linkingNumber_eq_zero
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {k : Fin n} (h : IsSplitUnknot L k)
    (j : Fin n) : L.linkingNumber j k = 0 := by
  obtain ⟨d, hd, -, -, hb, hmiss⟩ := h
  by_cases hj : j = k
  · rw [hj, Knot.Link.linkingNumber_self]
  · exact L.linkingNumber_eq_zero_of_disc j k hd.continuous.continuousOn hb
      fun w hw ⟨t, ht⟩ => hmiss j hj t ⟨w, hw, ht.symm⟩

/-- Unlinked means linking number zero, in the 3-sphere: a component that bounds an embedded disc
missing the other components has linking number zero with each of them. -/
theorem IsSplitUnknot.sphereLinkingNumber_eq_zero
    {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {k : Fin n}
    (h : IsSplitUnknot L k) (j : Fin n) : L.sphereLinkingNumber j k = 0 := by
  obtain ⟨d, hd, -, -, hb, hmiss⟩ := h
  by_cases hj : j = k
  · rw [hj, Knot.Link.sphereLinkingNumber_self]
  · exact L.sphereLinkingNumber_eq_zero_of_disc j k hd hb
      fun w hw ⟨t, ht⟩ => hmiss j hj t ⟨w, hw, ht.symm⟩

/-! ### Invariance -/

/-- A component that bounds an embedded disc missing the other components is unknotted: for a
link in `ℝ³`, a homeomorphism of `ℝ³` maps its image onto the image of the standard unknot. -/
theorem IsSplitUnknot.coarseEquivalent_unknot
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {k : Fin n} (h : IsSplitUnknot L k) :
    Knot.CoarseEquivalent (Set.range (L k)) Knot.unknot.carrier := by
  obtain ⟨d, hd, hinj, himm, hb, -⟩ := h
  refine Knot.SpanningDisc.coarseEquivalent_range_unknot L k (contMDiff_iff_contDiff.1 hd) hinj
    (fun w hw => ?_) hb
  have h1 := himm w hw
  rwa [mfderiv_eq_fderiv] at h1

/-- The trefoil bounds no embedded disc: it is knotted. -/
theorem not_isSplitUnknot_leftTrefoil : ¬ IsSplitUnknot Knot.leftTrefoil 0 := by
  intro h
  refine Knot.not_coarseEquivalent_leftTrefoil_unknot ?_
  rw [Knot.carrier_leftTrefoil_eq_range]
  exact h.coarseEquivalent_unknot

section Map

variable {M' : Type} [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M']
  [Fact (Knot.IsSphereOrSpace (𝓡 3) M')]

omit [Fact (Knot.IsSphereOrSpace (𝓡 3) M)] [Fact (Knot.IsSphereOrSpace (𝓡 3) M')] in
/-- A smooth injective immersion of 3-manifolds carries a component that bounds a disc missing the
other components to a component of the same kind. -/
theorem IsSplitUnknot.map [IsManifold (𝓡 3) ∞ M'] [T2Space M']
    {L : Knot.Link (𝓡 3) M n} {k : Fin n} (h : IsSplitUnknot L k)
    (f : M → M') (hf : ContMDiff (𝓡 3) (𝓡 3) ∞ f) (hinj : Function.Injective f)
    (hd : ∀ x, Function.Injective (mfderiv (𝓡 3) (𝓡 3) f x)) :
    IsSplitUnknot (L.map f hf hinj hd) k := by
  obtain ⟨d, hdc, hdi, hdm, hb, hmiss⟩ := h
  refine ⟨f ∘ d, hf.comp hdc, hinj.comp_injOn hdi, fun w hw => ?_, fun t => congrArg f (hb t), ?_⟩
  · have h1 : MDifferentiableAt (𝓡 3) (𝓡 3) f (d w) := hf.mdifferentiableAt (by simp)
    have h2 : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 3) d w := hdc.mdifferentiableAt (by simp)
    rw [mfderiv_comp w h1 h2]
    exact (hd (d w)).comp (hdm w hw)
  · rintro j hj t ⟨w, hw, hwt⟩
    exact hmiss j hj t ⟨w, hw, hinj hwt⟩

/-- The first Kirby move is respected by smooth injective immersions of the ambient manifold, in
particular by diffeomorphisms. -/
theorem IsBlowUp.map [IsManifold (𝓡 3) ∞ M'] [T2Space M']
    {L : Knot.IntFramedLink (𝓡 3) M m} {L' : Knot.IntFramedLink (𝓡 3) M n}
    (h : IsBlowUp L L') (f : M → M') (hf : ContMDiff (𝓡 3) (𝓡 3) ∞ f)
    (hinj : Function.Injective f) (hd : ∀ x, Function.Injective (mfderiv (𝓡 3) (𝓡 3) f x)) :
    IsBlowUp (⟨L.toLink.map f hf hinj hd, L.framing⟩ : Knot.IntFramedLink (𝓡 3) M' m)
      (⟨L'.toLink.map f hf hinj hd, L'.framing⟩ : Knot.IntFramedLink (𝓡 3) M' n) := by
  obtain ⟨k, ι, hι, hsub, hfr, hk, hs⟩ := h
  refine ⟨k, ι, hι, ?_, hfr, hk, hs.map f hf hinj hd⟩
  rw [← hsub]
  exact Knot.Link.ext fun i t => rfl

end Map

/-- A blow-up of framed links in `ℝ³` is a blow-up of the corresponding framed links in the
3-sphere. -/
theorem IsBlowUp.toSphere {L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
    {L' : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (h : IsBlowUp L L') :
    IsBlowUp L.toSphere L'.toSphere :=
  h.map Knot.stereoInv Knot.contMDiff_stereoInv Knot.stereoInv_injective
    Knot.mfderiv_stereoInv_injective

omit [Fact (Knot.IsSphereOrSpace (𝓡 3) M)] in
/-- Reversing the orientation of a component that bounds a disc missing the other components, or
of any other component, does not change this property. -/
theorem IsSplitUnknot.reorient {L : Knot.Link (𝓡 3) M n} {k : Fin n} (h : IsSplitUnknot L k)
    (ε : Fin n → Bool) : IsSplitUnknot (L.reorient ε) k := by
  obtain ⟨d, hdc, hdi, hdm, hb, hmiss⟩ := h
  have hmiss' : ∀ j, j ≠ k → ∀ t, L.reorient ε j t ∉ d '' Metric.closedBall 0 1 :=
    fun j hj t => hmiss j hj _
  cases hε : ε k with
  | false =>
    refine ⟨d, hdc, hdi, hdm, fun t => ?_, hmiss'⟩
    rw [hb t]
    show L k t = L k (Knot.Link.flip (ε k) t)
    rw [hε, Knot.Link.flip_false]
  | true =>
    have hconj : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (Complex.conjCLE : ℂ → ℂ) :=
      Complex.conjCLE.contDiff.contMDiff
    have hball : ∀ w : ℂ, w ∈ Metric.closedBall (0 : ℂ) 1 →
        Complex.conjCLE w ∈ Metric.closedBall (0 : ℂ) 1 := fun w hw => by
      simpa using hw
    refine ⟨d ∘ Complex.conjCLE, hdc.comp hconj, fun w hw w' hw' hww' => ?_, fun w hw => ?_,
      fun t => ?_, ?_⟩
    · exact Complex.conjCLE.injective (hdi (hball w hw) (hball w' hw') hww')
    · have h1 : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 3) d (Complex.conjCLE w) :=
        hdc.mdifferentiableAt (by simp)
      have h2 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Complex.conjCLE : ℂ → ℂ) w :=
        hconj.mdifferentiableAt (by simp)
      rw [mfderiv_comp w h1 h2]
      refine (hdm _ (hball w hw)).comp ?_
      rw [mfderiv_eq_fderiv, ContinuousLinearEquiv.fderiv]
      exact Complex.conjCLE.injective
    · show d (Complex.conjCLE (Complex.exp (t * Complex.I))) = L k (Knot.Link.flip (ε k) t)
      rw [hε, Knot.Link.flip_true, ← hb (-t)]
      congr 1
      simp [← Complex.exp_conj]
    · rintro j hj t ⟨w, hw, hwt⟩
      exact hmiss' j hj t ⟨Complex.conjCLE w, hball w hw, hwt⟩

/-! ### Insertion of a component -/

/-- A blow-up adds exactly one component. -/
theorem IsBlowUp.card_eq {L : Knot.IntFramedLink (𝓡 3) M m} {L' : Knot.IntFramedLink (𝓡 3) M n}
    (h : IsBlowUp L L') : n = m + 1 := by
  obtain ⟨k, ι, hι, -⟩ := h
  have h1 : (Set.range ι).ncard = m := by
    rw [Set.ncard_range_of_injective ι.injective]
    simp
  have h2 : ({k}ᶜ : Set (Fin n)).ncard = n - 1 := by
    rw [Set.ncard_compl, Set.ncard_singleton]
    simp
  have h3 : 0 < n := k.pos
  rw [hι, h2] at h1
  omega

/-- No framed link is a blow-up of itself. -/
theorem not_isBlowUp_self (L : Knot.IntFramedLink (𝓡 3) M n) : ¬ IsBlowUp L L := fun h => by
  have := h.card_eq
  omega

/-- The components of a framed link are components of each of its blow-ups. -/
theorem IsBlowUp.carrier_subset {L : Knot.IntFramedLink (𝓡 3) M m}
    {L' : Knot.IntFramedLink (𝓡 3) M n} (h : IsBlowUp L L') :
    L.toLink.carrier ⊆ L'.toLink.carrier := by
  obtain ⟨k, ι, -, hsub, -⟩ := h
  rw [← hsub]
  intro x hx
  simp only [Knot.Link.carrier, Set.mem_iUnion, Set.mem_range] at hx ⊢
  obtain ⟨i, t, rfl⟩ := hx
  exact ⟨ι i, t, rfl⟩

/-- A blow-up changes the sum of the framings by `1` or by `-1`. -/
theorem IsBlowUp.sum_framing {L : Knot.IntFramedLink (𝓡 3) M m}
    {L' : Knot.IntFramedLink (𝓡 3) M n} (h : IsBlowUp L L') :
    ∑ j, L'.framing j = ∑ i, L.framing i + 1 ∨ ∑ j, L'.framing j = ∑ i, L.framing i - 1 := by
  obtain ⟨k, ι, hι, -, hfr, hk, -⟩ := h
  have hsum : ∑ j, L'.framing j = L'.framing k + ∑ i, L.framing i := by
    rw [← Finset.add_sum_erase Finset.univ L'.framing (Finset.mem_univ k)]
    congr 1
    have himg : Finset.univ.erase k = Finset.univ.map ι := by
      ext x
      have hx : x ∈ Set.range ι ↔ x ∈ ({k}ᶜ : Set (Fin n)) := by rw [hι]
      simp only [Set.mem_range, Set.mem_compl_iff, Set.mem_singleton_iff] at hx
      simp [hx]
    rw [himg, Finset.sum_map]
    exact Finset.sum_congr rfl fun i _ => hfr i
  rcases hk with hk | hk <;> rw [hsum, hk]
  · left; ring
  · right; ring

/-- The linking matrix after a blow-up in the 3-sphere is the old one with one more row and
column, which vanish off the diagonal entry `±1`: its determinant is the determinant of the
linking matrix of the old link, up to sign. -/
theorem IsBlowUp.det_linkingMatrix
    {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {L' : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (h : IsBlowUp L L') :
    (L'.toLink.linkingMatrix L'.framing).det = (L.toLink.linkingMatrix L.framing).det ∨
      (L'.toLink.linkingMatrix L'.framing).det = -(L.toLink.linkingMatrix L.framing).det := by
  obtain ⟨k, ι, hι, hL, hf, hk, hsplit⟩ := h
  have hdet := Knot.Link.det_linkingMatrix_eq_mul_of_forall_eq_zero L.toLink L'.toLink L.framing
    L'.framing k ι hι hL hf fun j _ => by
      rw [Knot.Link.sphereLinkingNumber_symm]
      exact hsplit.sphereLinkingNumber_eq_zero j
  rcases hk with hk | hk
  · left
    rw [hdet, hk, one_mul]
  · right
    rw [hdet, hk, neg_one_mul]

/-- A blow-up in the 3-sphere keeps the values of the linking form of the linking matrix
(`Matrix.linkingFormValues`): the new row and column vanish off the diagonal entry `±1`. -/
theorem IsBlowUp.linkingFormValues_linkingMatrix
    {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {L' : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (h : IsBlowUp L L') :
    (L'.toLink.linkingMatrix L'.framing).linkingFormValues =
      (L.toLink.linkingMatrix L.framing).linkingFormValues := by
  obtain ⟨k, ι, hι, hL, hf, hk, hsplit⟩ := h
  refine Knot.Link.linkingFormValues_linkingMatrix_of_forall_eq_zero L.toLink L'.toLink L.framing
    L'.framing k ι hι hL hf (fun j _ => ?_) (by rcases hk with hk | hk <;> rw [hk] <;> norm_num)
  rw [Knot.Link.sphereLinkingNumber_symm]
  exact hsplit.sphereLinkingNumber_eq_zero j

/-- The blow-ups of the standard trivial link with `n` components that are the standard trivial
link with `n + 1` components: the last circle is the new component, the first `n` framings are
kept and the last framing is `1` or `-1`. -/
theorem isBlowUp_unlink_iff (n : ℕ) (f : Fin n → ℤ) (g : Fin (n + 1) → ℤ) :
    IsBlowUp (⟨Knot.unlink n, f⟩ : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
        (⟨Knot.unlink (n + 1), g⟩ : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1)) ↔
      (∀ i : Fin n, g i.castSucc = f i) ∧ (g (Fin.last n) = 1 ∨ g (Fin.last n) = -1) := by
  constructor
  · rintro ⟨k, ι, hι, hsub, hfr, hk, -⟩
    have hιi : ∀ i, ι i = i.castSucc := by
      intro i
      have h : Knot.unlink (n + 1) (ι i) 0 = Knot.unlink n i 0 :=
        congrFun (congrFun (congrArg Knot.Link.toFun hsub) i) 0
      exact Fin.ext (Knot.unlinkCurve_injective h).1
    have hk' : k = Fin.last n := by
      by_contra hne
      obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 hne
      have hmem : ι j ∈ Set.range ι := ⟨j, rfl⟩
      rw [hι, hιi] at hmem
      exact hmem rfl
    subst hk'
    exact ⟨fun i => by rw [← hιi]; exact hfr i, hk⟩
  · rintro ⟨hfr, hk⟩
    refine ⟨Fin.last n, Fin.castSuccEmb, ?_, ?_, hfr, hk, isSplitUnknot_unlink _ _⟩
    · ext x
      simp only [Fin.castSuccEmb_apply, Set.mem_range, Set.mem_compl_iff, Set.mem_singleton_iff]
      exact Fin.exists_castSucc_eq
    · exact Knot.Link.ext fun i t => rfl

/-- Inserting the standard unknot with framing `1` or `-1` into the empty link. -/
theorem isBlowUp_empty_unknot_iff (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 0)
    (f : Fin 1 → ℤ) :
    IsBlowUp L (⟨Knot.unknot, f⟩ : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) ↔
      f 0 = 1 ∨ f 0 = -1 := by
  have hu : Knot.unknot = Knot.unlink 1 := by
    refine Knot.Link.ext fun i t => ?_
    fin_cases i
    exact (congrFun Knot.unlinkCurve_zero t).symm
  have hL : L = ⟨Knot.unlink 0, L.framing⟩ := by
    obtain ⟨L, fr⟩ := L
    congr
    exact Knot.Link.ext fun i => i.elim0
  rw [hu, hL, isBlowUp_unlink_iff]
  simp

/-- The component inserted by a blow-up of framed links in `ℝ³` has framing `±1` and is
unknotted: a homeomorphism of `ℝ³` maps its image onto the image of the standard unknot. -/
theorem IsBlowUp.exists_coarseEquivalent_unknot
    {L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
    {L' : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (h : IsBlowUp L L') :
    ∃ k : Fin n, (L'.framing k = 1 ∨ L'.framing k = -1) ∧
      Knot.CoarseEquivalent (Set.range (L'.toLink k)) Knot.unknot.carrier := by
  obtain ⟨k, -, -, -, -, hf, hk⟩ := h
  exact ⟨k, hf, hk.coarseEquivalent_unknot⟩

/-- The Hopf link, whatever the framings, is not a blow-up of any framed link: neither of its
components is unlinked from the other. -/
theorem not_isBlowUp_hopfLink (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m)
    (f : Fin 2 → ℤ) :
    ¬ IsBlowUp L (⟨Knot.hopfLink, f⟩ : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2) := by
  rintro ⟨k, -, -, -, -, -, h⟩
  exact not_isSplitUnknot_hopfLink k h

/-- Deleting from a framed link a component with framing `±1` that is unknotted and unlinked from
the others gives a framed link of which the given one is a blow-up. -/
theorem isBlowUp_sublink_succAbove (L' : Knot.IntFramedLink (𝓡 3) M (n + 1)) (k : Fin (n + 1))
    (hk : L'.framing k = 1 ∨ L'.framing k = -1) (hs : IsSplitUnknot L'.toLink k) :
    IsBlowUp (⟨L'.toLink.sublink k.succAboveEmb, fun i => L'.framing (k.succAbove i)⟩ :
      Knot.IntFramedLink (𝓡 3) M n) L' := by
  refine ⟨k, k.succAboveEmb, ?_, rfl, fun _ => rfl, hk, hs⟩
  ext x
  simp

/-- Relabelling the components of the larger framed link does not affect a blow-up. -/
theorem IsBlowUp.reindex_right {L : Knot.IntFramedLink (𝓡 3) M m}
    {L' : Knot.IntFramedLink (𝓡 3) M n} (h : IsBlowUp L L') (σ : Equiv.Perm (Fin n)) :
    IsBlowUp L (⟨L'.toLink.reindex σ, fun j => L'.framing (σ j)⟩ :
      Knot.IntFramedLink (𝓡 3) M n) := by
  obtain ⟨k, ι, hι, hsub, hfr, hk, d, hd, hinj, himm, hb, hmiss⟩ := h
  refine ⟨σ.symm k, ι.trans σ.symm.toEmbedding, ?_, ?_, fun i => ?_, ?_, d, hd, hinj, himm, ?_, ?_⟩
  · ext x
    have hx : σ x ∈ Set.range ι ↔ σ x ∈ ({k}ᶜ : Set (Fin n)) := by rw [hι]
    simp only [Set.mem_range, Set.mem_compl_iff, Set.mem_singleton_iff] at hx
    simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Set.mem_range,
      Set.mem_compl_iff, Set.mem_singleton_iff, Equiv.symm_apply_eq, Equiv.eq_symm_apply]
    exact hx
  · rw [← hsub]
    refine Knot.Link.ext fun i t => ?_
    show L'.toLink (σ (σ.symm (ι i))) t = L'.toLink (ι i) t
    rw [Equiv.apply_symm_apply]
  · show L'.framing (σ (σ.symm (ι i))) = L.framing i
    rw [Equiv.apply_symm_apply]
    exact hfr i
  · show L'.framing (σ (σ.symm k)) = 1 ∨ L'.framing (σ (σ.symm k)) = -1
    rw [Equiv.apply_symm_apply]
    exact hk
  · intro t
    show d (Complex.exp (t * Complex.I)) = L'.toLink (σ (σ.symm k)) t
    rw [Equiv.apply_symm_apply]
    exact hb t
  · intro j hj t
    exact hmiss (σ j) (fun h => hj (by rw [← h, Equiv.symm_apply_apply])) t

/-- Relabelling the components of the smaller framed link does not affect a blow-up. -/
theorem IsBlowUp.reindex_left {L : Knot.IntFramedLink (𝓡 3) M m}
    {L' : Knot.IntFramedLink (𝓡 3) M n} (h : IsBlowUp L L') (σ : Equiv.Perm (Fin m)) :
    IsBlowUp (⟨L.toLink.reindex σ, fun j => L.framing (σ j)⟩ : Knot.IntFramedLink (𝓡 3) M m)
      L' := by
  obtain ⟨k, ι, hι, hsub, hfr, hk, hs⟩ := h
  refine ⟨k, σ.toEmbedding.trans ι, ?_, ?_, fun i => hfr (σ i), hk, hs⟩
  · rw [← hι]
    ext x
    simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Set.mem_range]
    exact ⟨fun ⟨i, hi⟩ => ⟨σ i, hi⟩, fun ⟨i, hi⟩ => ⟨σ.symm i, by rw [Equiv.apply_symm_apply, hi]⟩⟩
  · rw [← hsub]
    exact Knot.Link.ext fun i t => rfl

/-- Reversing the orientations of some components of the larger framed link, and of the
corresponding components of the smaller one, does not affect a blow-up. -/
theorem IsBlowUp.reorient_right {L : Knot.IntFramedLink (𝓡 3) M m}
    {L' : Knot.IntFramedLink (𝓡 3) M n} (h : IsBlowUp L L') (ε' : Fin n → Bool) :
    ∃ ε : Fin m → Bool, IsBlowUp
      (⟨L.toLink.reorient ε, L.framing⟩ : Knot.IntFramedLink (𝓡 3) M m)
      (⟨L'.toLink.reorient ε', L'.framing⟩ : Knot.IntFramedLink (𝓡 3) M n) := by
  obtain ⟨k, ι, hι, hsub, hfr, hk, hs⟩ := h
  refine ⟨fun i => ε' (ι i), k, ι, hι, ?_, hfr, hk, hs.reorient ε'⟩
  rw [← hsub]
  exact Knot.Link.ext fun i t => rfl

/-- Reversing the orientations of some components of the smaller framed link, and of the
corresponding components of the larger one, does not affect a blow-up. -/
theorem IsBlowUp.reorient_left {L : Knot.IntFramedLink (𝓡 3) M m}
    {L' : Knot.IntFramedLink (𝓡 3) M n} (h : IsBlowUp L L') (ε : Fin m → Bool) :
    ∃ ε' : Fin n → Bool, IsBlowUp
      (⟨L.toLink.reorient ε, L.framing⟩ : Knot.IntFramedLink (𝓡 3) M m)
      (⟨L'.toLink.reorient ε', L'.framing⟩ : Knot.IntFramedLink (𝓡 3) M n) := by
  obtain ⟨k, ι, hι, hsub, hfr, hk, hs⟩ := h
  classical
  refine ⟨fun j => if hj : ∃ i, ι i = j then ε hj.choose else false, k, ι, hι, ?_, hfr, hk,
    hs.reorient _⟩
  rw [← hsub]
  refine Knot.Link.ext fun i t => ?_
  have hi : ∃ i', ι i' = ι i := ⟨i, rfl⟩
  have hc : hi.choose = i := ι.injective hi.choose_spec
  show L'.toLink (ι i) (Knot.Link.flip (if hj : ∃ i', ι i' = ι i then ε hj.choose else false) t) =
    L'.toLink (ι i) (Knot.Link.flip (ε i) t)
  rw [dif_pos hi, hc]

/-! ### The first Kirby move -/

/-- The first Kirby move is symmetric: read one way it inserts a component, read the other way it
eliminates it. -/
theorem isStabilization_comm (L : Knot.IntFramedLink (𝓡 3) M m)
    (L' : Knot.IntFramedLink (𝓡 3) M n) : IsStabilization L L' ↔ IsStabilization L' L :=
  Or.comm

/-- The first Kirby move changes the number of components by exactly one. -/
theorem isStabilization_card (L : Knot.IntFramedLink (𝓡 3) M m)
    (L' : Knot.IntFramedLink (𝓡 3) M n) (h : IsStabilization L L') : n = m + 1 ∨ m = n + 1 :=
  h.imp IsBlowUp.card_eq IsBlowUp.card_eq

/-- No framed link is related to itself by the first Kirby move. -/
theorem not_isStabilization_self (L : Knot.IntFramedLink (𝓡 3) M n) : ¬ IsStabilization L L :=
  fun h => by
    have := isStabilization_card L L h
    omega

/-- The first Kirby move changes the sum of the framings by `1` or by `-1`. -/
theorem isStabilization_sum_framing (L : Knot.IntFramedLink (𝓡 3) M m)
    (L' : Knot.IntFramedLink (𝓡 3) M n) (h : IsStabilization L L') :
    ∑ j, L'.framing j = ∑ i, L.framing i + 1 ∨ ∑ j, L'.framing j = ∑ i, L.framing i - 1 := by
  rcases h with h | h
  · exact h.sum_framing
  · rcases h.sum_framing with h' | h'
    · exact Or.inr (by rw [h']; ring)
    · exact Or.inl (by rw [h']; ring)

/-- The first Kirby move in the 3-sphere keeps the absolute value of the determinant of the
linking matrix, which is the order of the first homology group of the manifold obtained by
surgery (zero if the group is infinite). -/
theorem isStabilization_natAbs_det_linkingMatrix
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
    (L' : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (h : IsStabilization L L') :
    (L'.toLink.linkingMatrix L'.framing).det.natAbs =
      (L.toLink.linkingMatrix L.framing).det.natAbs := by
  rcases h with h | h
  · rcases h.det_linkingMatrix with h | h <;> rw [h]
    rw [Int.natAbs_neg]
  · rcases h.det_linkingMatrix with h | h <;> rw [h]
    rw [Int.natAbs_neg]

/-- The first Kirby move in the 3-sphere keeps the values of the linking form of the linking
matrix, the numbers `yᵀ A y` modulo `1` for the rational vectors `y` with `A y` integral: up to
the sign convention, the values of the linking form of the manifold obtained by surgery. -/
theorem isStabilization_linkingFormValues_linkingMatrix
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
    (L' : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (h : IsStabilization L L') :
    (L'.toLink.linkingMatrix L'.framing).linkingFormValues =
      (L.toLink.linkingMatrix L.framing).linkingFormValues := by
  rcases h with h | h
  · exact h.linkingFormValues_linkingMatrix
  · exact h.linkingFormValues_linkingMatrix.symm

/-- Under the first Kirby move the framed link with fewer components consists of components of
the other one. -/
theorem isStabilization_carrier (L : Knot.IntFramedLink (𝓡 3) M m)
    (L' : Knot.IntFramedLink (𝓡 3) M n) (h : IsStabilization L L') :
    L.toLink.carrier ⊆ L'.toLink.carrier ∨ L'.toLink.carrier ⊆ L.toLink.carrier :=
  h.imp IsBlowUp.carrier_subset IsBlowUp.carrier_subset

/-- The standard trivial links with `n` and `n + 1` components, with framings `f` and `g`, are
related by the first Kirby move exactly when the first `n` framings agree and the last circle has
framing `1` or `-1`. -/
theorem isStabilization_unlink_iff (n : ℕ) (f : Fin n → ℤ) (g : Fin (n + 1) → ℤ) :
    IsStabilization
        (⟨Knot.unlink n, f⟩ : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
        (⟨Knot.unlink (n + 1), g⟩ : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1)) ↔
      (∀ i : Fin n, g i.castSucc = f i) ∧ (g (Fin.last n) = 1 ∨ g (Fin.last n) = -1) := by
  rw [← isBlowUp_unlink_iff]
  refine ⟨fun h => h.resolve_right fun h' => ?_, Or.inl⟩
  have := h'.card_eq
  omega

/-- The empty link and the standard unknot with framing `a` are related by the first Kirby move
exactly when `a` is `1` or `-1`. -/
theorem isStabilization_empty_unknot_iff
    (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 0) (f : Fin 1 → ℤ) :
    IsStabilization L
        (⟨Knot.unknot, f⟩ : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) ↔
      f 0 = 1 ∨ f 0 = -1 := by
  rw [← isBlowUp_empty_unknot_iff L f]
  refine ⟨fun h => h.resolve_right fun h' => ?_, Or.inl⟩
  have := h'.card_eq
  omega

/-- No knot is related to the Hopf link by the first Kirby move, whatever the framings: neither
circle of the Hopf link can be eliminated, as it is linked with the other one. -/
theorem not_isStabilization_hopfLink
    (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (g : Fin 2 → ℤ) :
    ¬ IsStabilization L
      (⟨Knot.hopfLink, g⟩ : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2) := by
  rintro (h | h)
  · exact not_isBlowUp_hopfLink L g h
  · have := h.card_eq
    omega

/-- "Unlinked" means split from the other components, not linking number zero.  The clasp link
`Kirby.claspLink`, a link of the type of the Whitehead link, consists of a great circle and of a
curve that runs around it and hooks into itself.  All its linking numbers vanish, and the second
component bounds a smooth singular disc that misses the great circle.  Still, whatever the
framings, the first Kirby move can neither insert the second component next to the great circle
nor eliminate it: the second component bounds no embedded disc that misses the great circle. -/
theorem not_isStabilization_claspLink (f : Fin 1 → ℤ) (g : Fin 2 → ℤ) :
    (∀ i j, claspLink.sphereLinkingNumber i j = 0) ∧
      (∃ d : ℂ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ d ∧
        (∀ t : ℝ, d (Complex.exp (t * Complex.I)) = claspLink 1 t) ∧
        ∀ t, claspLink 0 t ∉ d '' Metric.closedBall 0 1) ∧
      ¬ IsStabilization (⟨claspLink.component 0, f⟩ :
          Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
        ⟨claspLink, g⟩ := by
  refine ⟨sphereLinkingNumber_claspLink, ⟨claspDisc, contMDiff_claspDisc,
    fun t => Subtype.ext (claspDiscFun_exp t), ?_⟩, ?_⟩
  · rintro t ⟨w, -, hw⟩
    exact claspDiscFun_ne_claspAxisCurve w t (congrArg Subtype.val hw)
  rintro (⟨k, ι, hι, hsub, -, -, d, hd, hinj, -, hbd, hmiss⟩ | h)
  · have h0 : claspLink (ι 0) 0 = claspLink 0 0 :=
      congrFun (congrFun (congrArg Knot.Link.toFun hsub) 0) 0
    have hmem : ι 0 ∈ Set.range ι := ⟨0, rfl⟩
    rw [hι, (claspLink.injective h0).1] at hmem
    obtain rfl : k = 1 := by
      have : (0 : Fin 2) ≠ k := hmem
      omega
    exact not_exists_disc_claspLink_one ⟨d, hd.continuous, hinj, hbd, hmiss 0 (by decide)⟩
  · have := h.card_eq
    omega

/-- A knotted component can be neither inserted nor eliminated: the trefoil, whatever its
framing, is not related to the empty link by the first Kirby move. -/
theorem not_isStabilization_leftTrefoil
    (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 0) (f : Fin 1 → ℤ) :
    ¬ IsStabilization L
      (⟨Knot.leftTrefoil, f⟩ : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) := by
  rintro (⟨k, -, -, -, -, -, h⟩ | h)
  · obtain rfl : k = 0 := Subsingleton.elim _ _
    exact not_isSplitUnknot_leftTrefoil h
  · have := h.card_eq
    omega

/-- The component inserted by the first Kirby move in `ℝ³` has framing `±1` and is unknotted: if
`L'` has more components than `L`, a homeomorphism of `ℝ³` maps the image of one of its
components, with framing `±1`, onto the image of the standard unknot. -/
theorem isStabilization_exists_coarseEquivalent_unknot
    (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m)
    (L' : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (h : IsStabilization L L')
    (hmn : m < n) :
    ∃ k : Fin n, (L'.framing k = 1 ∨ L'.framing k = -1) ∧
      Knot.CoarseEquivalent (Set.range (L'.toLink k)) Knot.unknot.carrier := by
  rcases h with h | h
  · exact h.exists_coarseEquivalent_unknot
  · have := h.card_eq
    omega

/-- Eliminating from a framed link a component with framing `±1` that bounds an embedded disc
missing the other components is a first Kirby move. -/
theorem isStabilization_sublink_succAbove (L : Knot.IntFramedLink (𝓡 3) M (n + 1))
    (k : Fin (n + 1)) (hk : L.framing k = 1 ∨ L.framing k = -1)
    (hs : IsSplitUnknot L.toLink k) :
    IsStabilization L (⟨L.toLink.sublink k.succAboveEmb, fun i => L.framing (k.succAbove i)⟩ :
      Knot.IntFramedLink (𝓡 3) M n) :=
  Or.inr (isBlowUp_sublink_succAbove L k hk hs)

/-- The first Kirby move does not depend on the labelling of the components. -/
theorem isStabilization_reindex (L : Knot.IntFramedLink (𝓡 3) M m)
    (L' : Knot.IntFramedLink (𝓡 3) M n) (h : IsStabilization L L') (σ : Equiv.Perm (Fin m))
    (τ : Equiv.Perm (Fin n)) :
    IsStabilization (⟨L.toLink.reindex σ, fun j => L.framing (σ j)⟩ :
        Knot.IntFramedLink (𝓡 3) M m)
      (⟨L'.toLink.reindex τ, fun j => L'.framing (τ j)⟩ : Knot.IntFramedLink (𝓡 3) M n) :=
  h.imp (fun h => (h.reindex_left σ).reindex_right τ) fun h => (h.reindex_left τ).reindex_right σ

/-- The first Kirby move does not depend on the orientations of the components: after reversing
some components of one framed link, the corresponding components of the other can be reversed so
that the two are still related. -/
theorem isStabilization_reorient (L : Knot.IntFramedLink (𝓡 3) M m)
    (L' : Knot.IntFramedLink (𝓡 3) M n) (h : IsStabilization L L') (ε : Fin m → Bool) :
    ∃ ε' : Fin n → Bool, IsStabilization
      (⟨L.toLink.reorient ε, L.framing⟩ : Knot.IntFramedLink (𝓡 3) M m)
      (⟨L'.toLink.reorient ε', L'.framing⟩ : Knot.IntFramedLink (𝓡 3) M n) := by
  rcases h with h | h
  · obtain ⟨ε', h'⟩ := h.reorient_left ε
    exact ⟨ε', Or.inl h'⟩
  · obtain ⟨ε', h'⟩ := h.reorient_right ε
    exact ⟨ε', Or.inr h'⟩

/-- The first Kirby move is respected by smooth injective immersions of the ambient manifold, in
particular by diffeomorphisms. -/
theorem isStabilization_map {M' : Type} [TopologicalSpace M']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) ∞ M'] [T2Space M']
    [Fact (Knot.IsSphereOrSpace (𝓡 3) M')]
    (L : Knot.IntFramedLink (𝓡 3) M m)
    (L' : Knot.IntFramedLink (𝓡 3) M n) (h : IsStabilization L L') (f : M → M')
    (hf : ContMDiff (𝓡 3) (𝓡 3) ∞ f) (hinj : Function.Injective f)
    (hd : ∀ x, Function.Injective (mfderiv (𝓡 3) (𝓡 3) f x)) :
    IsStabilization (⟨L.toLink.map f hf hinj hd, L.framing⟩ : Knot.IntFramedLink (𝓡 3) M' m)
      (⟨L'.toLink.map f hf hinj hd, L'.framing⟩ : Knot.IntFramedLink (𝓡 3) M' n) :=
  h.imp (fun h => h.map f hf hinj hd) fun h => h.map f hf hinj hd

/-- Framed links in `ℝ³` related by the first Kirby move are related by it as framed links in the
3-sphere. -/
theorem isStabilization_toSphere (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m)
    (L' : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (h : IsStabilization L L') :
    IsStabilization L.toSphere L'.toSphere :=
  h.imp IsBlowUp.toSphere IsBlowUp.toSphere

/-- In the 3-sphere: the images of the standard trivial links with `n` and `n + 1` components,
the last circle carrying the framing `1`, are related by the first Kirby move. -/
theorem isStabilization_toSphere_unlink (n : ℕ) (f : Fin n → ℤ) :
    IsStabilization
      (Knot.IntFramedLink.toSphere ⟨Knot.unlink n, f⟩)
      (Knot.IntFramedLink.toSphere ⟨Knot.unlink (n + 1), Fin.snoc (α := fun _ => ℤ) f 1⟩) :=
  isStabilization_toSphere _ _
    ((isStabilization_unlink_iff n f _).2 ⟨fun i => by simp, Or.inl (by simp)⟩)

end Kirby
