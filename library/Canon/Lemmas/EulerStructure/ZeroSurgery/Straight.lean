/-
Fields without zeros made straight on a solid torus.
-/
import Canon.Lemmas.EulerStructure.Locus.NullLoop
import Canon.Lemmas.EulerStructure.Locus.TubeReplace
import Canon.Lemmas.EulerStructure.TubeCoordinates

/-!
# Straightening a field on a solid torus

A field without zeros is homotopic through such fields to one which on a solid torus runs
against the core: it is first carried to its values on the core, whose loop is contracted in the
non-zero vectors.

## Main results

* `Knot.Tube.exists_field_replace`: a field replaced inside a solid torus.
* `Knot.Tube.exists_straight`: the straightened field.
-/

open scoped Manifold ContDiff Topology unitInterval
open Set Metric Filter SmoothEulerStructure

noncomputable section

namespace Knot.Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {L : Link (𝓡 3) M 1} (T : Tube L)
  {G : ∀ x : M, TangentSpace (𝓡 3) x}

/-- **A field replaced inside a solid torus.**  A moving family `g` of coordinates which on the
boundary of the solid torus of radius `R` is the given field gives a moving field. -/
theorem exists_field_replace (R : ℝ)
    (hG : Continuous fun x => (⟨x, G x⟩ : TangentBundle (𝓡 3) M)) {g : ℝ × ℝ × ℂ → ℝ × ℂ}
    (hg : Continuous g) (hper : ∀ s t w, g (s, t + 2 * Real.pi, w) = g (s, t, w))
    (hedge : ∀ s p, ‖p.2‖ = R → g (s, p) = T.coords 0 G p) :
    ∃ F : ℝ → ∀ x : M, TangentSpace (𝓡 3) x,
      Continuous (fun q : ℝ × M => (⟨q.2, F q.1 q.2⟩ : TangentBundle (𝓡 3) M)) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ p, ‖p.2‖ ≤ R → T.coords 0 (F s) p = g (s, p)) ∧
      ∀ s x, (∀ p, ‖p.2‖ ≤ R → T 0 p ≠ x) → F s x = G x := by
  let f : M → C(I, TangentBundle (𝓡 3) M) := fun x => ContinuousMap.const I ⟨x, G x⟩
  have hf : Continuous f := ContinuousMap.continuous_const'.comp hG
  let gc : C((ℝ × ℂ) × I, TangentBundle (𝓡 3) M) :=
    ⟨fun q => ⟨T 0 q.1, mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T 0) q.1 (g ((q.2 : ℝ), q.1))⟩,
      T.continuous_tangent_apply 0 continuous_fst
        (hg.comp ((continuous_subtype_val.comp continuous_snd).prodMk continuous_fst))⟩
  let gY : Fin 1 → ℝ × ℂ → C(I, TangentBundle (𝓡 3) M) := fun _ => gc.curry
  obtain ⟨f', hf', hin, hoff⟩ := T.exists_replace R (A := univ) hf.continuousOn gY
    (fun _ => gc.curry.continuous.continuousOn)
    (fun i t z => by
      ext s : 1
      show gc ((t + 2 * Real.pi, z), s) = gc ((t, z), s)
      have e : t + 2 * Real.pi = t + ((1 : ℤ) : ℝ) * (2 * Real.pi) := by simp
      refine Bundle.TotalSpace.ext ?_ (heq_of_eq ?_)
      · exact T.periodic 0 t z
      · show (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T 0) _ _ : EuclideanSpace ℝ (Fin 3)) = _
        dsimp only
        rw [hper, e, T.mfderiv_add_int_mul 0 t 1 z]
        rfl)
    fun i p hp _ => by
      obtain rfl := Subsingleton.elim i 0
      ext s : 1
      show gc (p, s) = f (T 0 p) s
      refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
      show (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T 0) p (g ((s : ℝ), p)) :
        EuclideanSpace ℝ (Fin 3)) = G (T 0 p)
      rw [hedge _ p hp, T.mfderiv_coords]
  have hproj : ∀ x (s : I), (f' x s).proj = x := fun x s => by
    by_cases hx : ∀ i p, ‖p.2‖ ≤ R → T i p ≠ x
    · rw [hoff x hx]
      rfl
    · push Not at hx
      obtain ⟨i, p, hp, rfl⟩ := hx
      obtain rfl := Subsingleton.elim i 0
      rw [hin 0 p hp]
      rfl
  refine ⟨fun s x => ((f' x (projIcc 0 1 zero_le_one s)).2 : EuclideanSpace ℝ (Fin 3)), ?_,
    fun s hs p hp => T.coords_of_eq 0 ?_, fun s x hx => ?_⟩
  · have h1 : Continuous fun q : ℝ × M => f' q.2 (projIcc 0 1 zero_le_one q.1) :=
      continuous_eval.comp (((continuousOn_univ.1 hf').comp continuous_snd).prodMk
        ((continuous_projIcc (h := zero_le_one' ℝ)).comp continuous_fst))
    exact h1.congr fun q => Bundle.TotalSpace.ext (hproj _ _) (heq_of_eq rfl)
  · show ((f' (T 0 p) (projIcc 0 1 zero_le_one s)).2 : EuclideanSpace ℝ (Fin 3)) = _
    rw [hin 0 p hp, projIcc_of_mem zero_le_one hs]
    rfl
  · show ((f' x (projIcc 0 1 zero_le_one s)).2 : EuclideanSpace ℝ (Fin 3)) = G x
    rw [hoff x fun i p hp => by rw [Subsingleton.elim i 0]; exact hx p hp]
    rfl

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] in
/-- A cut-off between two radii. -/
private theorem cut_eq {a b : ℝ} (hab : a < b) :
    ∃ c : ℝ → ℝ, Continuous c ∧ (∀ r, c r ∈ Icc (0 : ℝ) 1) ∧ (∀ r, r ≤ a → c r = 1) ∧
      ∀ r, b ≤ r → c r = 0 := by
  refine ⟨fun r => max 0 (min 1 ((b - r) / (b - a))), by fun_prop,
    fun r => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, fun r hr => ?_, fun r hr => ?_⟩
  · dsimp only
    rw [min_eq_left, max_eq_right zero_le_one]
    rw [one_le_div (by linarith)]
    linarith
  · exact max_eq_left ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith)
      (by linarith)))

/-- **Straightening.**  A field without zeros is homologous to one which on the solid torus runs
against the core. -/
theorem exists_straight (hG : IsRelativeVectorField (𝓡 3) G) :
    ∃ (G₁ : ∀ x : M, TangentSpace (𝓡 3) x) (_ : IsRelativeVectorField (𝓡 3) G₁),
      Homologous (𝓡 3) G G₁ ∧ ∀ p : ℝ × ℂ, ‖p.2‖ ≤ 1 → T.coords 0 G₁ p = (-1, 0) := by
  set c₀ : ℝ → ℝ × ℂ := fun t => T.coords 0 G (t, 0)
  have hcoords : Continuous (fun p => T.coords 0 G p) := by
    rw [← continuousOn_univ]
    exact T.continuousOn_coords 0 (F := fun _ => G) continuousOn_id
      (hG.1.comp (T.continuous 0)).continuousOn
  have hne : ∀ p, T.coords 0 G p ≠ 0 := fun p h => hG.2.1 _ ((T.coords_eq_zero_iff 0).1 h)
  have hperc : ∀ t w, T.coords 0 G (t + 2 * Real.pi, w) = T.coords 0 G (t, w) := fun t w => by
    have := T.coords_add_int_mul 0 (u := G) t 1 w
    simpa using this
  set e := T.derivEquiv 0 (0, 0)
  obtain ⟨H, hH, hH0, hHper, hHs, hHe⟩ := Locus.exists_periodic_homotopy_const
    (c := fun t => e (c₀ t)) (e.continuous.comp (hcoords.comp (by fun_prop)))
    (fun t => congrArg e (hperc t 0)) (fun t h => hne _ (e.map_eq_zero_iff.1 h))
    (p := e (-1, 0)) (fun h => by simpa using congrArg Prod.fst (e.map_eq_zero_iff.1 h))
  obtain ⟨c, hc, hcI, hc1, hc0⟩ := cut_eq (show (3 / 2 : ℝ) < 2 by norm_num)
  obtain ⟨b, hb, hbI, hb1, hb0⟩ := cut_eq (show (1 : ℝ) < 3 / 2 by norm_num)
  let late : ℝ → ℝ := fun s => max 0 (2 * s - 1)
  let early : ℝ → ℝ := fun s => max 0 (min (2 * s) 1)
  let g : ℝ × ℝ × ℂ → ℝ × ℂ := fun q =>
    T.coords 0 G (q.2.1, ((1 - early q.1 * c ‖q.2.2‖ : ℝ) : ℂ) * q.2.2) +
      (e.symm (H (late q.1 * b ‖q.2.2‖, q.2.1)) - c₀ q.2.1)
  have hgc : Continuous g := by
    refine (hcoords.comp ?_).add
      ((e.symm.continuous.comp (hH.comp ?_)).sub (hcoords.comp ?_)) <;> fun_prop
  have hzero : ∀ s p, late s * b ‖p.2‖ = 0 →
      g (s, p) = T.coords 0 G (p.1, ((1 - early s * c ‖p.2‖ : ℝ) : ℂ) * p.2) := fun s p h => by
    simp [g, h, hHs 0 p.1 le_rfl]
  have hpos : ∀ s p, late s * b ‖p.2‖ ≠ 0 → g (s, p) = e.symm (H (late s * b ‖p.2‖, p.1)) := by
    intro s p h
    obtain ⟨hlate, hbp⟩ := mul_ne_zero_iff.1 h
    have h1 : ‖p.2‖ ≤ 3 / 2 := le_of_not_ge fun hge => hbp (hb0 _ hge)
    have h2 : early s = 1 := by
      have : 0 < 2 * s - 1 := by
        by_contra hle
        exact hlate (max_eq_left (not_lt.1 hle))
      simp only [early]
      rw [min_eq_right (by linarith), max_eq_right zero_le_one]
    simp [g, h2, hc1 _ h1, c₀]
  obtain ⟨F, hF, hFin, hFoff⟩ := T.exists_field_replace 2 hG.1 hgc
    (fun s t w => by simp only [g, c₀, hperc, hHper]) fun s p hp => by
      rw [hzero s p (by rw [hb0 _ (by rw [hp]; norm_num), mul_zero]), hc0 _ (by rw [hp])]
      simp
  have hF0 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, F s x ≠ 0 := by
    intro s hs x h
    by_cases hx : ∀ p, ‖p.2‖ ≤ 2 → T 0 p ≠ x
    · exact hG.2.1 x ((hFoff s x hx).symm.trans h)
    · push Not at hx
      obtain ⟨p, hp, rfl⟩ := hx
      have h1 := (T.coords_eq_zero_iff 0).2 h
      rw [hFin s hs p hp] at h1
      rcases eq_or_ne (late s * b ‖p.2‖) 0 with hz | hz
      · rw [hzero s p hz] at h1
        exact hne _ h1
      · rw [hpos s p hz] at h1
        exact hH0 _ (e.symm.map_eq_zero_iff.1 h1)
  have hnb : ∀ x : M, x ∉ (𝓡 3).boundary M := fun x hx => by
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
    exact absurd hx (notMem_empty x)
  have h0 : ∀ x, F 0 x = G x := fun x => by
    by_cases hx : ∀ p, ‖p.2‖ ≤ 2 → T 0 p ≠ x
    · exact hFoff 0 x hx
    · push Not at hx
      obtain ⟨p, hp, rfl⟩ := hx
      have h1 := hFin 0 ⟨le_rfl, zero_le_one⟩ p hp
      rw [hzero 0 p (by simp [late])] at h1
      rw [← T.mfderiv_coords 0 (u := F 0), ← T.mfderiv_coords 0 (u := G), h1]
      simp [early]
  have h1 : IsRelativeVectorField (𝓡 3) (F 1) :=
    ⟨hF.comp (continuous_const.prodMk continuous_id), hF0 1 ⟨zero_le_one, le_rfl⟩,
      fun x hx => absurd hx (hnb x)⟩
  refine ⟨F 1, h1, fun x => ⟨F, hF.continuousOn, fun t ht y _ =>
    ⟨hF0 t ht y, fun hb => absurd hb (hnb y)⟩, fun y _ => ⟨h0 y, rfl⟩⟩, fun p hp => ?_⟩
  rw [hFin 1 ⟨zero_le_one, le_rfl⟩ p (hp.trans one_le_two)]
  have h2 : late 1 * b ‖p.2‖ = 1 := by simp [late, hb1 _ hp]; norm_num
  rw [hpos 1 p (by rw [h2]; exact one_ne_zero), h2, hHe 1 _ le_rfl]
  exact e.symm_apply_apply _

end Knot.Tube
