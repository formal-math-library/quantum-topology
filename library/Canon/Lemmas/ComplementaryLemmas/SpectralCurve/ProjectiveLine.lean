import Canon.AlgebraicGeometry.Hitchin.SpectralCurve
import Canon.Lemmas.SatakeTheory.CohomologyNotions.ProjectiveLineTwist
import Canon.Lemmas.StatementNotions.AmpleLineBundle.Twist

/-!
# A spectral curve over the projective line

Over a field in which `2` is invertible, the spectral curve of the sections `0` of `𝒪(1)` and
`x₀ x₁` of `𝒪(2)` of the projective line has the equation `t ^ 2 + x = 0` in the coordinate `x`. It
has one point above `x = 0` and two points above `x = -1`.

## Main results

* `ComplementaryLemmas.SpectralCurve.exists_spectralCurve_projectiveLine`: this curve.
-/

noncomputable section

universe u

open CategoryTheory Limits Polynomial AlgebraicGeometry Scheme.Modules TopologicalSpace

attribute [local instance] DerivedGeometry.sectionsAlgebra

namespace ComplementaryLemmas.SpectralCurve

section Ring

variable {R k : Type u} [CommRing R] [Field k] {ev : R →+* k} {x : R} {P : R[X]}

/-- The points of the curve `t ^ 2 + x = 0` with values in a field. -/
theorem eval₂_eq_zero (hP : P = X ^ 2 + C x) {c : k} (hc : c ^ 2 + ev x = 0) :
    P.eval₂ ev c = 0 := by
  simpa [hP] using hc

/-- Where `x` vanishes, the curve `t ^ 2 + x = 0` has one point. -/
theorem eq_ker_lift (hev : Function.Surjective ev) (hP : P = X ^ 2 + C x)
    (hc : (0 : k) ^ 2 + ev x = 0) (q : Ideal (AdjoinRoot P)) [q.IsPrime]
    (hq : q.comap (AdjoinRoot.of P) = RingHom.ker ev) :
    q = RingHom.ker (AdjoinRoot.lift ev 0 (eval₂_eq_zero hP hc)) := by
  have hmem (r : R) (hr : ev r = 0) : AdjoinRoot.of P r ∈ q := by
    rw [← Ideal.mem_comap, hq]
    exact hr
  have hroot : AdjoinRoot.root P ∈ q := by
    refine Ideal.IsPrime.mem_of_pow_mem ‹_› 2 ?_
    have h : AdjoinRoot.root P ^ 2 + AdjoinRoot.of P x = 0 := by
      have h' := AdjoinRoot.eval₂_root P
      rwa [hP, eval₂_add, eval₂_pow, eval₂_X, eval₂_C, ← hP] at h'
    rw [eq_neg_of_add_eq_zero_left h]
    exact neg_mem (hmem x (by simpa using hc))
  have hsurj : Function.Surjective (AdjoinRoot.lift ev 0 (eval₂_eq_zero hP hc)) := fun c => by
    obtain ⟨r, rfl⟩ := hev c
    exact ⟨AdjoinRoot.of P r, AdjoinRoot.lift_of _⟩
  refine ((RingHom.ker_isMaximal_of_surjective _ hsurj).eq_of_le Ideal.IsPrime.ne_top' ?_).symm
  intro b hb
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective b
  rw [RingHom.mem_ker, AdjoinRoot.lift_mk, eval₂_at_zero] at hb
  rw [← divX_mul_X_add p, map_add, map_mul]
  exact add_mem (Ideal.mul_mem_left _ _ hroot) (hmem _ hb)

/-- A point of the curve lies above the point of the base. -/
theorem comap_ker_lift {c : k} (hc : P.eval₂ ev c = 0) :
    (RingHom.ker (AdjoinRoot.lift ev c hc)).comap (AdjoinRoot.of P) = RingHom.ker ev := by
  ext r
  rw [Ideal.mem_comap, RingHom.mem_ker, RingHom.mem_ker, AdjoinRoot.lift_of]

/-- Opposite values of the root are different points if `2` is invertible. -/
theorem ker_lift_ne (h2 : (2 : k) ≠ 0) (hev : Function.Surjective ev) {c d : k} (hc : c ≠ 0)
    (hd : d = -c) (hPc : P.eval₂ ev c = 0) (hPd : P.eval₂ ev d = 0) :
    RingHom.ker (AdjoinRoot.lift ev c hPc) ≠ RingHom.ker (AdjoinRoot.lift ev d hPd) := by
  intro h
  obtain ⟨r, hr⟩ := hev c
  have hmem : AdjoinRoot.root P - AdjoinRoot.of P r ∈ RingHom.ker (AdjoinRoot.lift ev c hPc) := by
    rw [RingHom.mem_ker, map_sub, AdjoinRoot.lift_root, AdjoinRoot.lift_of, hr, sub_self]
  rw [h, RingHom.mem_ker, map_sub, AdjoinRoot.lift_root, AdjoinRoot.lift_of, hr, hd] at hmem
  exact mul_ne_zero h2 hc (by linear_combination -hmem)

end Ring

section Points

variable {Y : Scheme.{u}} {D : Y.Modules} (hD : D.IsInvertible) {r : ℕ}
  (a : ∀ i : Fin r, Γ(tensorPower D (i + 1), ⊤))

/-- The points of a spectral curve above a point of a chart are the primes of the ring with a root
of the equation adjoined that lie above it. -/
theorem exists_equiv_points (c : Chart D) (p : PrimeSpectrum Γ(Y, c.opens)) :
    ∃ f : {q : PrimeSpectrum (AdjoinRoot (c.equation a)) //
        q.comap (AdjoinRoot.of (c.equation a)) = p} →
      {z : (spectralCurve hD a).left // (spectralCurve hD a).hom z = c.isAffineOpen.fromSpec p},
      Function.Bijective f := by
  let g : c.curve a ⟶ (spectralCurve hD a).left := colimit.ι (gluingData a hD).functor c
  have hg : IsPullback g (c.proj a) (spectralCurve hD a).hom c.isAffineOpen.fromSpec :=
    ((gluingData a hD).isPullback_natTrans_ι_toBase c).flip
  have hopen : IsOpenImmersion g := MorphismProperty.of_isPullback hg.flip inferInstance
  have hw (q : c.curve a) :
      (spectralCurve hD a).hom (g q) = c.isAffineOpen.fromSpec (c.proj a q) := by
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hg.w]
  refine ⟨fun q => ⟨g q.1, (hw q.1).trans (congrArg _ q.2)⟩, fun q q' h => ?_, fun z => ?_⟩
  · exact Subtype.ext (g.isOpenEmbedding.injective (congrArg Subtype.val h))
  · obtain ⟨q, hq, hq'⟩ := Scheme.exists_preimage_of_isPullback hg z.1 p z.2
    exact ⟨⟨q, hq'⟩, Subtype.ext hq⟩

end Points

/-- A homogeneous coordinate as a section of `𝒪(1)`. -/
theorem exists_res_eq_ratio_smul {A : Type u} [CommRing A] {Y : Scheme.{u}} {t : Y ⟶ Spec (.of A)}
    (D : ProjectiveChartData t) (j : D.index) : ∃ s : Γ(D.twist 1, ⊤),
      ∀ l, (D.twist 1).res le_top s = D.ratio l j • D.twistGenerator 1 l := by
  obtain ⟨σ, hσ⟩ := TransitionCocycle.exists_coordinate_eq (C := D.twistCocycle 1)
    (M := functionsModule Y) (W := ⊤)
    (fun k => (show Γ(functionsModule Y, D.chart k ⊓ ⊤) from
      Y.presheaf.map (homOfLE inf_le_left).op (D.ratio k j))) fun i k => by
    have h := D.ratio_mul_res (W := D.chart i ⊓ D.chart k ⊓ ⊤) (inf_le_left.trans inf_le_left)
      (inf_le_left.trans inf_le_right) j
    show toFunctions (_ • _) = toFunctions _
    rw [toFunctions_smul, toFunctions_res, toFunctions_res]
    simp only [ProjectiveChartData.twistCocycle, toFunctions, pow_one,
      ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, homOfLE_comp]
    exact h
  refine ⟨σ, fun l => ?_⟩
  have h := congrArg ((D.twist 1).res (le_inf le_rfl le_top : D.chart l ≤ D.chart l ⊓ ⊤))
    ((D.twistCocycle 1).res_eq_coordinate_smul_generator σ l)
  rw [hσ, res_smul, res_res, res_res, res_self] at h
  refine h.trans (congrArg (· • _) ?_)
  exact (resRing_resRing _ _ _).trans (ConcreteCategory.congr_hom (Y.presheaf.map_id _) _)

/-- Over a field in which `2` is invertible there is a spectral curve over the projective line, of
sections of `𝒪(1)` and `𝒪(1) ^ 2`, with one point above one point of the line and two points above
another. -/
theorem exists_spectralCurve_projectiveLine (k : Type u) [Field k] (h2 : (2 : k) ≠ 0) :
    ∃ (hD : ((SatakeTheory.projectiveLineCharts k).twist 1).IsInvertible)
      (a : ∀ i : Fin 2, Γ(tensorPower ((SatakeTheory.projectiveLineCharts k).twist 1) (i + 1), ⊤))
      (y y' : (projectiveLine k).left), (∃! z, (spectralCurve hD a).hom z = y) ∧
        ∃ z z', z ≠ z' ∧ (spectralCurve hD a).hom z = y' ∧ (spectralCurve hD a).hom z' = y' := by
  let D := SatakeTheory.projectiveLineCharts k
  let o : D.index := (0 : Fin 2)
  let l : D.index := (1 : Fin 2)
  have hD := StatementNotions.isInvertible_twist D 1
  obtain ⟨s, hs⟩ := exists_res_eq_ratio_smul D o
  obtain ⟨s', hs'⟩ := exists_res_eq_ratio_smul D l
  let a : ∀ i : Fin 2, Γ(tensorPower (D.twist 1) (i + 1), ⊤)
    | 0 => 0
    | 1 => tmul (powSection s 1) s'
  let c : Chart (D.twist 1) := ⟨D.chart o, D.isAffineOpen_chart o, D.twistGenerator 1 o,
    fun _ h => D.bijective_smul_twistGenerator 1 h⟩
  have h0 : c.coeff a 0 = 0 := coord_eq _ (by rw [zero_smul]; exact (map_zero _).symm)
  have h1 : c.coeff a 1 = D.ratio o l := by
    refine coord_eq _ (Eq.symm ?_)
    have h : (tensorPower (D.twist 1) 2).res (le_top : D.chart o ≤ ⊤) (tmul (powSection s 1) s') =
        tmul (powSection ((D.twist 1).res le_top s) 1) ((D.twist 1).res le_top s') :=
      (res_tmul le_top _ _).trans (congrArg (tmul · _) (res_powSection le_top 1))
    refine h.trans ?_
    rw [hs, hs', D.ratio_self, one_smul]
    exact tmul_smul_right _ _ _
  have hP : c.equation a = X ^ 2 + C (D.ratio o l) := by
    rw [Chart.equation, map_eval_eq, Fin.sum_univ_two, h0, h1]
    simp
  -- the points of the chart with a given coordinate
  let ev (b : k) : Γ((projectiveLine k).left, D.chart o) →+* k :=
    (evalRingHom b).comp (SatakeTheory.chartFunctions k 0).symm.toRingEquiv.toRingHom
  have hx (b : k) (f : k[X]) : ev b (SatakeTheory.chartFunctions k 0 f) = f.eval b :=
    congrArg (eval b) ((SatakeTheory.chartFunctions k 0).symm_apply_apply f)
  have hx1 (b : k) : ev b (D.ratio o l) = b := by
    have h : SatakeTheory.chartFunctions k 0 X = D.ratio o l := SatakeTheory.chartFunctions_X k 0
    rw [← h, hx, eval_X]
  have hev (b : k) : Function.Surjective (ev b) := fun c => ⟨_, (hx b (C c)).trans eval_C⟩
  let p (b : k) : PrimeSpectrum Γ((projectiveLine k).left, D.chart o) :=
    ⟨RingHom.ker (ev b), RingHom.ker_isPrime _⟩
  refine ⟨hD, a, c.isAffineOpen.fromSpec (p 0), c.isAffineOpen.fromSpec (p (-1)), ?_, ?_⟩
  · obtain ⟨f, hf⟩ := exists_equiv_points hD a c (p 0)
    have h : (0 : k) ^ 2 + ev 0 (D.ratio o l) = 0 := by rw [hx1]; simp
    refine ⟨(f ⟨⟨_, RingHom.ker_isPrime _⟩,
      PrimeSpectrum.ext (comap_ker_lift (eval₂_eq_zero hP h))⟩).1, (f _).2, fun z hz => ?_⟩
    obtain ⟨⟨q, hq⟩, hqz⟩ := hf.2 ⟨z, hz⟩
    have hq' : q = ⟨_, RingHom.ker_isPrime _⟩ := PrimeSpectrum.ext
      (eq_ker_lift (hev 0) hP h q.asIdeal (congrArg PrimeSpectrum.asIdeal hq))
    exact (congrArg Subtype.val hqz).symm.trans (congrArg (fun x => (f x).1) (Subtype.ext hq'))
  · obtain ⟨f, hf⟩ := exists_equiv_points hD a c (p (-1))
    have h : (1 : k) ^ 2 + ev (-1) (D.ratio o l) = 0 := by rw [hx1]; simp
    have h' : (-1 : k) ^ 2 + ev (-1) (D.ratio o l) = 0 := by rw [hx1]; simp
    refine ⟨(f ⟨⟨_, RingHom.ker_isPrime _⟩, PrimeSpectrum.ext (comap_ker_lift
      (eval₂_eq_zero hP h))⟩).1, (f ⟨⟨_, RingHom.ker_isPrime _⟩, PrimeSpectrum.ext (comap_ker_lift
      (eval₂_eq_zero hP h'))⟩).1, fun heq => ?_, (f _).2, (f _).2⟩
    exact ker_lift_ne h2 (hev (-1)) one_ne_zero rfl _ _
      (congrArg (fun x => x.1.asIdeal) (hf.1 (Subtype.ext heq)))

end ComplementaryLemmas.SpectralCurve
