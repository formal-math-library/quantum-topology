import Canon.Braid.Homological.PuncturedDisc
import Canon.Lemmas.Topology.AlexanderTrick
import Canon.Lemmas.Topology.DiscTwist
import Canon.Lemmas.Topology.LogChange

/-!
# The total winding number of a braid of the punctured disc

Let `h` be a homeomorphism of the closed unit disc that fixes the boundary circle and permutes
the finite set `P` of marked points.  The Alexander trick joins the identity to `h` through
homeomorphisms `h_s` that fix the boundary and move the marked points.  The product of the
differences `h_s p - h_s q` over the ordered pairs of distinct marked points is a closed curve
in the plane without the origin; the number of its turns around the origin is the total winding
number of `h`: each pair of marked points contributes the number of half turns that the two
points make around each other.

The total winding number is additive, and it does not change under isotopies through
homeomorphisms that fix the boundary and permute the marked points, so it is a homomorphism
`Braid.discWinding P` from the braid group of the punctured disc to the integers.  It can be
computed along any family of homeomorphisms that fix the boundary and join the identity to `h`.

## Main definitions and results

* `Braid.pairProd S φ`: the product of the differences `φ x - φ y` over the ordered pairs of
  distinct points of `S`.
* `Braid.discWinding P`: the total winding number, a homomorphism from
  `Braid.DiscBraidGroup P` to `Multiplicative ℤ`.
* `Braid.discWinding_mk_of_family`: the total winding number from any family of injective maps
  of the disc that fix the boundary and join the identity to `h`.
-/

open Metric Set Filter Topology

open scoped Real

namespace AlexanderTrick

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The extension by the identity of an injective self-map of the ball that fixes the sphere is
injective. -/
theorem ext_injective {k : closedBall (0 : E) 1 → closedBall (0 : E) 1}
    (hk : Function.Injective k)
    (hfix : ∀ x : closedBall (0 : E) 1, ‖(x : E)‖ = 1 → k x = x) :
    Function.Injective (ext k) := by
  have key : ∀ y y' : E, ‖y‖ ≤ 1 → 1 < ‖y'‖ → ext k y ≠ ext k y' := by
    intro y y' hy hy' h
    rw [ext_of_norm_le k hy, ext_of_one_le hfix hy'.le] at h
    have h1 : ‖(k ⟨y, by simpa using hy⟩ : E)‖ ≤ 1 := mem_closedBall_zero_iff.1 (k _).2
    rw [h] at h1
    exact absurd h1 (not_le.2 hy')
  intro y y' h
  rcases le_or_gt ‖y‖ 1 with hy | hy <;> rcases le_or_gt ‖y'‖ 1 with hy' | hy'
  · rw [ext_of_norm_le k hy, ext_of_norm_le k hy'] at h
    exact congrArg Subtype.val (hk (Subtype.ext h))
  · exact absurd h (key y y' hy hy')
  · exact absurd h.symm (key y' y hy' hy)
  · rwa [ext_of_one_le hfix hy.le, ext_of_one_le hfix hy'.le] at h

/-- Every stage of the Alexander family of an injective map that fixes the sphere is
injective. -/
theorem family_injective {k : closedBall (0 : E) 1 → closedBall (0 : E) 1}
    (hk : Function.Injective k)
    (hfix : ∀ x : closedBall (0 : E) 1, ‖(x : E)‖ = 1 → k x = x) (t : ℝ) :
    Function.Injective fun x => family k (t, x) := by
  intro x y h
  rcases eq_or_ne t 0 with rfl | ht
  · simpa [family_zero] using h
  · simp only [family_of_ne_zero k ht] at h
    have h1 := ext_injective hk hfix (smul_right_injective E ht h)
    exact smul_right_injective E (inv_ne_zero ht) h1

/-- The Alexander family of the identity is constant. -/
theorem family_id (t : ℝ) (x : E) :
    family (fun z : closedBall (0 : E) 1 => z) (t, x) = x := by
  simp [family, disp]

/-- The Alexander families of a continuous family of self-maps of the ball are jointly
continuous in the parameter, the time and the point. -/
theorem continuous_family_param {A : Type*} [TopologicalSpace A]
    {K : A × closedBall (0 : E) 1 → closedBall (0 : E) 1} (hK : Continuous K) :
    Continuous fun q : A × ℝ × E => family (fun z => K (q.1, z)) (q.2.1, q.2.2) := by
  have hD : Continuous fun p : A × E => disp (fun z => K (p.1, z)) p.2 := by
    unfold disp
    refine Continuous.sub ?_ (continuous_radial.comp continuous_snd)
    exact continuous_subtype_val.comp (hK.comp (continuous_fst.prodMk
      ((continuous_radial.comp continuous_snd).subtype_mk _)))
  unfold family
  refine (continuous_snd.comp continuous_snd).add ?_
  rw [continuous_iff_continuousAt]
  rintro ⟨a₀, t₀, x₀⟩
  rcases eq_or_ne t₀ 0 with rfl | ht
  · have h0 : (0 : ℝ) • disp (fun z => K (a₀, z)) ((0 : ℝ)⁻¹ • x₀) = 0 := zero_smul _ _
    show Tendsto (fun q : A × ℝ × E => q.2.1 • disp (fun z => K (q.1, z)) (q.2.1⁻¹ • q.2.2))
      (𝓝 (a₀, 0, x₀)) (𝓝 ((0 : ℝ) • disp (fun z => K (a₀, z)) ((0 : ℝ)⁻¹ • x₀)))
    rw [h0]
    refine Filter.Tendsto.zero_smul_isBoundedUnder_le
      ((continuous_fst.comp continuous_snd).tendsto' _ _ rfl) ?_
    exact isBoundedUnder_of ⟨2, fun q => norm_disp_le _ _⟩
  · have ht' : ContinuousAt (fun q : A × ℝ × E => q.2.1) (a₀, t₀, x₀) :=
      (continuous_fst.comp continuous_snd).continuousAt
    have hc : ContinuousAt (fun q : A × ℝ × E => q.2.1⁻¹) (a₀, t₀, x₀) :=
      ContinuousAt.inv₀ ht' ht
    have hx : ContinuousAt (fun q : A × ℝ × E => q.2.2) (a₀, t₀, x₀) :=
      (continuous_snd.comp continuous_snd).continuousAt
    have hd : ContinuousAt (fun q : A × ℝ × E => disp (fun z => K (q.1, z)) (q.2.1⁻¹ • q.2.2))
        (a₀, t₀, x₀) :=
      ContinuousAt.comp (f := fun q : A × ℝ × E => (q.1, q.2.1⁻¹ • q.2.2))
        (g := fun p : A × E => disp (fun z => K (p.1, z)) p.2) hD.continuousAt
        (continuousAt_fst.prodMk (hc.smul hx))
    exact ht'.smul hd

end AlexanderTrick

namespace Braid

/-! ### The product over the pairs of points -/

/-- The product of the differences `φ x - φ y` over the ordered pairs `(x, y)` of distinct points
of the finite set `S`. -/
noncomputable def pairProd (S : Finset ℂ) (φ : ℂ → ℂ) : ℂ :=
  ∏ x ∈ S.offDiag, (φ x.1 - φ x.2)

/-- The product over the pairs does not vanish for a map that is injective on `S`. -/
theorem pairProd_ne_zero {S : Finset ℂ} {φ : ℂ → ℂ} (hφ : Set.InjOn φ S) : pairProd S φ ≠ 0 := by
  refine Finset.prod_ne_zero_iff.2 fun x hx => ?_
  obtain ⟨h1, h2, h3⟩ := Finset.mem_offDiag.1 hx
  exact sub_ne_zero.2 fun h => h3 (hφ h1 h2 h)

/-- The product over the pairs only depends on the values of the map on `S`. -/
theorem pairProd_congr {S : Finset ℂ} {φ ψ : ℂ → ℂ} (h : ∀ x ∈ S, φ x = ψ x) :
    pairProd S φ = pairProd S ψ := by
  refine Finset.prod_congr rfl fun x hx => ?_
  obtain ⟨h1, h2, -⟩ := Finset.mem_offDiag.1 hx
  rw [h _ h1, h _ h2]

/-- The product over the pairs is symmetric: it does not change when the points of `S` are
permuted first. -/
theorem pairProd_comp {S : Finset ℂ} {ψ : ℂ → ℂ} (hψ : Set.BijOn ψ S S) (φ : ℂ → ℂ) :
    pairProd S (fun x => φ (ψ x)) = pairProd S φ := by
  unfold pairProd
  refine Finset.prod_nbij (fun x => (ψ x.1, ψ x.2)) ?_ ?_ ?_ fun _ _ => rfl
  · intro x hx
    obtain ⟨h1, h2, h3⟩ := Finset.mem_offDiag.1 hx
    exact Finset.mem_offDiag.2 ⟨hψ.mapsTo h1, hψ.mapsTo h2, fun h => h3 (hψ.injOn h1 h2 h)⟩
  · intro x hx y hy hxy
    obtain ⟨h1, h2, -⟩ := Finset.mem_offDiag.1 (Finset.mem_coe.1 hx)
    obtain ⟨h1', h2', -⟩ := Finset.mem_offDiag.1 (Finset.mem_coe.1 hy)
    have ha := congrArg Prod.fst hxy
    have hb := congrArg Prod.snd hxy
    exact Prod.ext (hψ.injOn h1 h1' ha) (hψ.injOn h2 h2' hb)
  · intro y hy
    obtain ⟨h1, h2, h3⟩ := Finset.mem_offDiag.1 (Finset.mem_coe.1 hy)
    obtain ⟨x1, hx1, e1⟩ := hψ.surjOn h1
    obtain ⟨x2, hx2, e2⟩ := hψ.surjOn h2
    have h12 : x1 ≠ x2 := fun h => h3 (by rw [← e1, ← e2, h])
    exact ⟨(x1, x2), Finset.mem_coe.2 (Finset.mem_offDiag.2 ⟨hx1, hx2, h12⟩), Prod.ext e1 e2⟩

/-- The product over the pairs depends continuously on a parameter if the images of the points
do. -/
theorem continuous_pairProd {A : Type*} [TopologicalSpace A] (S : Finset ℂ) {Φ : A → ℂ → ℂ}
    (h : ∀ x, Continuous fun a => Φ a x) : Continuous fun a => pairProd S (Φ a) :=
  continuous_finsetProd _ fun x _ => (h x.1).sub (h x.2)

/-! ### The curve of the Alexander isotopy -/

/-- The product over the pairs of points of `S` along the Alexander isotopy of a self-map `k` of
the closed unit disc, as a curve in the plane. -/
noncomputable def alexanderCurve (S : Finset ℂ)
    (k : closedBall (0 : ℂ) 1 → closedBall (0 : ℂ) 1) (s : unitInterval) : ℂ :=
  pairProd S fun x => AlexanderTrick.family k ((s : ℝ), x)

/-- The curve of the identity is constant. -/
theorem alexanderCurve_id (S : Finset ℂ) :
    alexanderCurve S (fun z => z) = fun _ => pairProd S fun x => x := by
  funext s
  simp only [alexanderCurve, AlexanderTrick.family_id]

/-- For a family `K s` of injective maps of the disc that fix the boundary circle, the change
of the logarithm along the curve of `K 0`, plus the change along the products over the pairs
for the maps `K s`, is the change along the curve of `K 1`. -/
theorem logChange_alexanderCurve_add (S : Finset ℂ)
    {K : unitInterval × closedBall (0 : ℂ) 1 → closedBall (0 : ℂ) 1} (hK : Continuous K)
    (hinj : ∀ s, Function.Injective fun z => K (s, z))
    (hfix : ∀ (s : unitInterval) (z : closedBall (0 : ℂ) 1), ‖(z : ℂ)‖ = 1 → K (s, z) = z) :
    Complex.logChange (alexanderCurve S fun z => K (0, z)) +
        Complex.logChange (fun s => pairProd S (AlexanderTrick.ext fun z => K (s, z))) =
      Complex.logChange (alexanderCurve S fun z => K (1, z)) := by
  have hG : Continuous fun p : unitInterval × unitInterval =>
      pairProd S fun x => AlexanderTrick.family (fun z => K (p.1, z)) ((p.2 : ℝ), x) := by
    refine continuous_pairProd S fun x => ?_
    exact (AlexanderTrick.continuous_family_param hK).comp
      (continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).prodMk
        continuous_const))
  have h0 : ∀ p : unitInterval × unitInterval,
      (pairProd S fun x => AlexanderTrick.family (fun z => K (p.1, z)) ((p.2 : ℝ), x)) ≠ 0 :=
    fun p => pairProd_ne_zero
      (AlexanderTrick.family_injective (hinj p.1) (hfix p.1) (p.2 : ℝ)).injOn
  have h := Complex.logChange_boundary hG h0
  simp only [Set.Icc.coe_zero, Set.Icc.coe_one, AlexanderTrick.family_zero,
    AlexanderTrick.family_one] at h
  have hid : (pairProd S fun x => x) ≠ 0 := pairProd_ne_zero fun _ _ _ _ h => h
  rw [Complex.logChange_const hid, zero_add] at h
  exact h.symm

/-- The change of the logarithm along the curve of a composite is the sum of the changes along
the curves of the two maps, when the second map permutes the points of `S`. -/
theorem logChange_alexanderCurve_comp (S : Finset ℂ)
    {k k' : closedBall (0 : ℂ) 1 → closedBall (0 : ℂ) 1}
    (hk : Continuous k) (hinj : Function.Injective k)
    (hfix : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → k z = z)
    (hk' : Continuous k') (hinj' : Function.Injective k')
    (hfix' : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → k' z = z)
    (hS : Set.BijOn (AlexanderTrick.ext k') S S) :
    Complex.logChange (alexanderCurve S (k ∘ k')) =
      Complex.logChange (alexanderCurve S k') + Complex.logChange (alexanderCurve S k) := by
  have hG : Continuous fun p : unitInterval × unitInterval =>
      pairProd S fun x =>
        AlexanderTrick.family k ((p.1 : ℝ), AlexanderTrick.family k' ((p.2 : ℝ), x)) := by
    refine continuous_pairProd S fun x => ?_
    refine (AlexanderTrick.continuous_family hk).comp
      ((continuous_subtype_val.comp continuous_fst).prodMk ?_)
    exact (AlexanderTrick.continuous_family hk').comp
      ((continuous_subtype_val.comp continuous_snd).prodMk continuous_const)
  have h0 : ∀ p : unitInterval × unitInterval, (pairProd S fun x =>
      AlexanderTrick.family k ((p.1 : ℝ), AlexanderTrick.family k' ((p.2 : ℝ), x))) ≠ 0 :=
    fun p => pairProd_ne_zero
      ((AlexanderTrick.family_injective hinj hfix (p.1 : ℝ)).comp
        (AlexanderTrick.family_injective hinj' hfix' (p.2 : ℝ))).injOn
  have h := Complex.logChange_diag hG h0
  simp only [Set.Icc.coe_zero, Set.Icc.coe_one, AlexanderTrick.family_zero,
    AlexanderTrick.family_one, AlexanderTrick.family_comp hfix hfix'] at h
  have htop : (fun s : unitInterval => pairProd S fun x =>
      AlexanderTrick.family k ((s : ℝ), AlexanderTrick.ext k' x)) = alexanderCurve S k :=
    funext fun s => pairProd_comp hS fun x => AlexanderTrick.family k ((s : ℝ), x)
  rw [htop] at h
  exact h

/-- The curve of a map that fixes the boundary circle and permutes the points of `S` is closed,
so the logarithm changes along it by an integer multiple of `2 π i`. -/
theorem exists_int_logChange_alexanderCurve (S : Finset ℂ)
    {k : closedBall (0 : ℂ) 1 → closedBall (0 : ℂ) 1}
    (hk : Continuous k) (hinj : Function.Injective k)
    (hfix : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → k z = z)
    (hS : Set.BijOn (AlexanderTrick.ext k) S S) :
    ∃ n : ℤ, Complex.logChange (alexanderCurve S k) = n * (2 * π * Complex.I) := by
  refine Complex.exists_int_logChange ?_ (fun s => pairProd_ne_zero
    (AlexanderTrick.family_injective hinj hfix (s : ℝ)).injOn) ?_
  · refine continuous_pairProd S fun x => ?_
    exact (AlexanderTrick.continuous_family hk).comp
      (continuous_subtype_val.prodMk continuous_const)
  · simp only [alexanderCurve, Set.Icc.coe_zero, Set.Icc.coe_one, AlexanderTrick.family_zero,
      AlexanderTrick.family_one]
    exact (pairProd_comp hS fun x => x).symm

/-! ### The total winding number -/

/-- The marked points of the disc as a finite set of complex numbers. -/
noncomputable def punctureFinset (P : Finset (ball (0 : ℂ) 1)) : Finset ℂ :=
  P.map ⟨Subtype.val, Subtype.val_injective⟩

/-- The finite set of the marked points is the set `Braid.punctures P`. -/
theorem coe_punctureFinset (P : Finset (ball (0 : ℂ) 1)) :
    (punctureFinset P : Set ℂ) = punctures P := by
  simp [punctureFinset, punctures]

/-- The marked points lie in the open unit disc. -/
theorem norm_lt_one_of_mem_punctureFinset {P : Finset (ball (0 : ℂ) 1)} {x : ℂ}
    (hx : x ∈ punctureFinset P) : ‖x‖ < 1 := by
  obtain ⟨p, -, rfl⟩ := Finset.mem_map.1 hx
  exact mem_ball_zero_iff.1 p.2

/-- A member of the group of homeomorphisms of the punctured disc permutes the marked points. -/
theorem bijOn_ext_of_mem {P : Finset (ball (0 : ℂ) 1)}
    {h : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1} (hh : h ∈ discHomeoGroup P) :
    Set.BijOn (AlexanderTrick.ext h) (punctureFinset P) (punctureFinset P) := by
  have hle : ∀ x ∈ punctures P, ‖x‖ ≤ 1 := by
    intro x hx
    rw [← coe_punctureFinset] at hx
    exact (norm_lt_one_of_mem_punctureFinset (Finset.mem_coe.1 hx)).le
  rw [coe_punctureFinset]
  refine ⟨fun x hx => ?_, (AlexanderTrick.ext_injective h.injective hh.1).injOn, fun y hy => ?_⟩
  · rw [AlexanderTrick.ext_of_norm_le _ (hle x hx)]
    exact (hh.2 ⟨x, _⟩).2 hx
  · have hy1 : y ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 (hle y hy)
    have hx : ‖(h.symm ⟨y, hy1⟩ : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 (h.symm ⟨y, hy1⟩).2
    refine ⟨(h.symm ⟨y, hy1⟩ : ℂ), ?_, ?_⟩
    · refine (hh.2 (h.symm ⟨y, hy1⟩)).1 ?_
      rw [Homeomorph.apply_symm_apply]
      exact hy
    · rw [AlexanderTrick.ext_of_norm_le _ hx]
      exact congrArg Subtype.val (h.apply_symm_apply ⟨y, hy1⟩)

/-- The total winding number of a homeomorphism `h` of the disc that fixes the boundary circle
and permutes the marked points: the number of turns around the origin of the product of the
differences `h_s p - h_s q`, over the ordered pairs of distinct marked points, along the
Alexander isotopy `h_s` from the identity to `h`. -/
noncomputable def windingOfHomeo (P : Finset (ball (0 : ℂ) 1))
    (h : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1) : ℤ :=
  Complex.logTurns (alexanderCurve (punctureFinset P) h)

/-- Along the curve of a member of the group the logarithm changes by `2 π i` times the total
winding number. -/
theorem logChange_alexanderCurve_of_mem {P : Finset (ball (0 : ℂ) 1)}
    {h : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1} (hh : h ∈ discHomeoGroup P) :
    Complex.logChange (alexanderCurve (punctureFinset P) h) =
      windingOfHomeo P h * (2 * π * Complex.I) := by
  obtain ⟨n, hn⟩ := exists_int_logChange_alexanderCurve (punctureFinset P) h.continuous
    h.injective hh.1 (bijOn_ext_of_mem hh)
  rw [windingOfHomeo, Complex.logTurns_eq hn, hn]

/-- The total winding number of the identity is zero. -/
theorem windingOfHomeo_one (P : Finset (ball (0 : ℂ) 1)) : windingOfHomeo P 1 = 0 := by
  refine Complex.logTurns_eq ?_
  have h : alexanderCurve (punctureFinset P)
      ((1 : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1) :
        closedBall (0 : ℂ) 1 → closedBall (0 : ℂ) 1) =
      fun _ => pairProd (punctureFinset P) fun x => x :=
    alexanderCurve_id (punctureFinset P)
  rw [h, Complex.logChange_const (pairProd_ne_zero fun _ _ _ _ h => h)]
  simp

/-- The total winding number is additive. -/
theorem windingOfHomeo_mul {P : Finset (ball (0 : ℂ) 1)}
    {h g : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1} (hh : h ∈ discHomeoGroup P)
    (hg : g ∈ discHomeoGroup P) :
    windingOfHomeo P (h * g) = windingOfHomeo P h + windingOfHomeo P g := by
  have h1 := logChange_alexanderCurve_comp (punctureFinset P) h.continuous h.injective hh.1
    g.continuous g.injective hg.1 (bijOn_ext_of_mem hg)
  have h2 : alexanderCurve (punctureFinset P)
      ((h * g : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1) :
        closedBall (0 : ℂ) 1 → closedBall (0 : ℂ) 1) =
      alexanderCurve (punctureFinset P) (h ∘ g) := rfl
  rw [← h2, logChange_alexanderCurve_of_mem ((discHomeoGroup P).mul_mem hh hg),
    logChange_alexanderCurve_of_mem hh, logChange_alexanderCurve_of_mem hg, ← add_mul] at h1
  have h3 := mul_right_cancel₀ Complex.two_pi_I_ne_zero h1
  have h4 : windingOfHomeo P (h * g) = windingOfHomeo P g + windingOfHomeo P h := by
    exact_mod_cast h3
  rw [h4, add_comm]

/-- The total winding number of `h` can be computed along any family `K s` of injective maps of
the disc that fix the boundary circle and join the identity to `h`: it is the number of turns
of the product over the pairs of marked points of the differences of their images. -/
theorem windingOfHomeo_of_family {P : Finset (ball (0 : ℂ) 1)}
    {h : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1}
    {K : unitInterval × closedBall (0 : ℂ) 1 → closedBall (0 : ℂ) 1} (hK : Continuous K)
    (hinj : ∀ s, Function.Injective fun z => K (s, z))
    (hfix : ∀ (s : unitInterval) (z : closedBall (0 : ℂ) 1), ‖(z : ℂ)‖ = 1 → K (s, z) = z)
    (h0 : ∀ z, K (0, z) = z) (h1 : ∀ z, K (1, z) = h z) {n : ℤ}
    (hn : Complex.logChange
      (fun s => pairProd (punctureFinset P) (AlexanderTrick.ext fun z => K (s, z))) =
        n * (2 * π * Complex.I)) :
    windingOfHomeo P h = n := by
  refine Complex.logTurns_eq ?_
  have hadd := logChange_alexanderCurve_add (punctureFinset P) hK hinj hfix
  have e0 : (fun z => K (0, z)) = fun z => z := funext h0
  have e1 : (fun z => K (1, z)) = h := funext h1
  rw [e0, e1, alexanderCurve_id,
    Complex.logChange_const (pairProd_ne_zero fun _ _ _ _ hxy => hxy), zero_add, hn] at hadd
  exact hadd.symm

/-- A homeomorphism that is isotopic to the identity through the group of the punctured disc has
total winding number zero. -/
theorem windingOfHomeo_eq_zero_of_isotopicThrough {P : Finset (ball (0 : ℂ) 1)}
    {g : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1}
    (hg : Homeomorph.IsotopicThrough (discHomeoGroup P) g 1) : windingOfHomeo P g = 0 := by
  obtain ⟨F, h0, h1, hF⟩ := Homeomorph.isotopicThrough_iff.1 hg
  refine Complex.logTurns_eq ?_
  have hinj : ∀ s, Function.Injective fun z => F (s, z) := by
    intro s
    obtain ⟨k, -, hk⟩ := hF s
    have e : (fun z => F (s, z)) = k := funext fun z => (hk z).symm
    rw [e]
    exact k.injective
  have hfix : ∀ (s : unitInterval) (z : closedBall (0 : ℂ) 1), ‖(z : ℂ)‖ = 1 → F (s, z) = z := by
    intro s z hz
    obtain ⟨k, hkG, hk⟩ := hF s
    rw [← hk z]
    exact hkG.1 z hz
  have h := logChange_alexanderCurve_add (punctureFinset P) F.continuous hinj hfix
  have e0 : (fun z => F (0, z)) = g := funext h0
  have e1 : (fun z => F (1, z)) = fun z => z := funext h1
  have etop : (fun s => pairProd (punctureFinset P) (AlexanderTrick.ext fun z => F (s, z))) =
      fun _ => pairProd (punctureFinset P) fun x => x := by
    funext s
    obtain ⟨k, hkG, hk⟩ := hF s
    have e : (fun z => F (s, z)) = k := funext fun z => (hk z).symm
    rw [e]
    exact pairProd_comp (bijOn_ext_of_mem hkG) fun x => x
  rw [e0, e1, etop, alexanderCurve_id,
    Complex.logChange_const (pairProd_ne_zero fun _ _ _ _ h => h), add_zero] at h
  rw [h]
  simp

/-- The total winding number as a homomorphism on the group of homeomorphisms of the punctured
disc. -/
noncomputable def discWindingHom (P : Finset (ball (0 : ℂ) 1)) :
    discHomeoGroup P →* Multiplicative ℤ where
  toFun h := Multiplicative.ofAdd (windingOfHomeo P h.1)
  map_one' := by
    show Multiplicative.ofAdd (windingOfHomeo P 1) = 1
    rw [windingOfHomeo_one]
    rfl
  map_mul' h g := by
    show Multiplicative.ofAdd (windingOfHomeo P (h.1 * g.1)) = _
    rw [windingOfHomeo_mul h.2 g.2, ofAdd_add]

/-- The total winding number of a braid of the punctured disc: the homomorphism from the braid
group of the disc with marked points `P` to the integers that sends the class of a homeomorphism
`h` to the number of turns around the origin of the product of the differences `h_s p - h_s q`,
over the ordered pairs of distinct marked points, along an isotopy `h_s` from the identity to
`h` through homeomorphisms that fix the boundary circle.  Each pair of marked points contributes
the number of half turns that its two points make around each other, counterclockwise. -/
noncomputable def discWinding (P : Finset (ball (0 : ℂ) 1)) :
    DiscBraidGroup P →* Multiplicative ℤ :=
  QuotientGroup.lift (Homeomorph.isotopicToOne (discHomeoGroup P)) (discWindingHom P)
    fun g hg => by
      rw [MonoidHom.mem_ker]
      show Multiplicative.ofAdd (windingOfHomeo P g.1) = 1
      rw [windingOfHomeo_eq_zero_of_isotopicThrough (Homeomorph.mem_isotopicToOne.1 hg)]
      rfl

/-- The total winding number of the class of a homeomorphism. -/
theorem discWinding_mk (P : Finset (ball (0 : ℂ) 1)) (h : discHomeoGroup P) :
    discWinding P (QuotientGroup.mk h) = Multiplicative.ofAdd (windingOfHomeo P h.1) :=
  rfl

/-- The total winding number of the class of `h` from a family of maps of the plane that are
injective on the closed unit disc, map it to itself, fix the unit circle pointwise and join the
identity to `h`: if the logarithm of the product, over the ordered pairs of distinct marked
points, of the differences of their images changes by `2 π i n` along the family, then the
total winding number is `n`. -/
theorem discWinding_mk_of_family {P : Finset (ball (0 : ℂ) 1)} (h : discHomeoGroup P)
    {Φ : unitInterval × ℂ → ℂ} (hΦ : Continuous Φ)
    (hmem : ∀ (s : unitInterval) (z : ℂ), ‖z‖ ≤ 1 → ‖Φ (s, z)‖ ≤ 1)
    (hinj : ∀ s : unitInterval, Set.InjOn (fun z => Φ (s, z)) (closedBall (0 : ℂ) 1))
    (hfix : ∀ (s : unitInterval) (z : ℂ), ‖z‖ = 1 → Φ (s, z) = z)
    (h0 : ∀ z : ℂ, ‖z‖ ≤ 1 → Φ (0, z) = z)
    (h1 : ∀ z : closedBall (0 : ℂ) 1,
      Φ (1, z) = (h : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1) z) {n : ℤ}
    (hn : Complex.logChange (fun s => pairProd (punctureFinset P) fun z => Φ (s, z)) =
      n * (2 * π * Complex.I)) :
    discWinding P (QuotientGroup.mk h) = Multiplicative.ofAdd n := by
  rw [discWinding_mk]
  congr 1
  have hle : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ ≤ 1 := fun z => mem_closedBall_zero_iff.1 z.2
  let K : unitInterval × closedBall (0 : ℂ) 1 → closedBall (0 : ℂ) 1 := fun q =>
    ⟨Φ (q.1, q.2), mem_closedBall_zero_iff.2 (hmem q.1 q.2 (hle q.2))⟩
  have hK : Continuous K :=
    (hΦ.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  refine windingOfHomeo_of_family (K := K) hK (fun s z z' hzz' => ?_) (fun s z hz => ?_)
    (fun z => ?_) (fun z => ?_) ?_
  · exact Subtype.ext (hinj s z.2 z'.2 (congrArg Subtype.val hzz'))
  · exact Subtype.ext (hfix s z hz)
  · exact Subtype.ext (h0 z (hle z))
  · exact Subtype.ext (h1 z)
  · rw [← hn]
    congr 1
    funext s
    refine pairProd_congr fun x hx => ?_
    rw [AlexanderTrick.ext_of_norm_le _ (norm_lt_one_of_mem_punctureFinset hx).le]

/-! ### The total winding number of a half twist -/

/-- The product over the pairs of points of a set with one more point. -/
theorem pairProd_insert {S : Finset ℂ} {a : ℂ} (ha : a ∉ S) (φ : ℂ → ℂ) :
    pairProd (insert a S) φ = pairProd S φ * ∏ y ∈ S, ((φ a - φ y) * (φ y - φ a)) := by
  classical
  unfold pairProd
  have h1 : Disjoint S.offDiag ({a} ×ˢ S) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨h1, -, -⟩ := Finset.mem_offDiag.1 hx
    obtain ⟨h2, -⟩ := Finset.mem_product.1 hx'
    rw [Finset.mem_singleton] at h2
    exact ha (h2 ▸ h1)
  have h2 : Disjoint (S.offDiag ∪ {a} ×ˢ S) (S ×ˢ {a}) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨-, h2⟩ := Finset.mem_product.1 hx'
    rw [Finset.mem_singleton] at h2
    rcases Finset.mem_union.1 hx with h | h
    · obtain ⟨-, h3, -⟩ := Finset.mem_offDiag.1 h
      exact ha (h2 ▸ h3)
    · obtain ⟨-, h3⟩ := Finset.mem_product.1 h
      exact ha (h2 ▸ h3)
  rw [Finset.offDiag_insert ha, Finset.prod_union h2, Finset.prod_union h1, Finset.prod_product,
    Finset.prod_product, Finset.prod_singleton, mul_assoc, ← Finset.prod_mul_distrib]
  simp only [Finset.prod_singleton]

/-- Along the twists about `c` with radius `ρ` and angle growing from `0` to `π`, the logarithm
of the product over the pairs of points of `S` changes by `2 π i`, if exactly two points of `S`
are at a distance less than `ρ` from `c`, and these are opposite points `c - w` and `c + w` of
the disc of radius `ρ / 2`, which the twists rotate rigidly. -/
theorem logChange_pairProd_rotate {S : Finset ℂ} {c : ℂ} {ρ : ℝ} (hρ : 0 < ρ) {w : ℂ}
    (hw0 : w ≠ 0) (hw : ‖w‖ ≤ ρ / 2) (ha : c - w ∈ S) (hb : c + w ∈ S)
    (hfar : ∀ y ∈ S, y ≠ c - w → y ≠ c + w → ρ ≤ ‖y - c‖) :
    Complex.logChange (fun s : unitInterval => pairProd S (DiscTwist.rotate c ρ ((s : ℝ) * π))) =
      2 * π * Complex.I := by
  classical
  have hab : c - w ≠ c + w := by
    intro h
    apply hw0
    linear_combination (-1 / 2 : ℂ) * h
  have hbS : c + w ∈ S.erase (c - w) := Finset.mem_erase.2 ⟨hab.symm, hb⟩
  have hS : S = insert (c - w) (insert (c + w) ((S.erase (c - w)).erase (c + w))) := by
    rw [Finset.insert_erase hbS, Finset.insert_erase ha]
  have hb' : c + w ∉ (S.erase (c - w)).erase (c + w) := Finset.notMem_erase _ _
  have ha' : c - w ∉ insert (c + w) ((S.erase (c - w)).erase (c + w)) := by
    rw [Finset.insert_erase hbS]
    exact Finset.notMem_erase _ _
  generalize (S.erase (c - w)).erase (c + w) = S' at hS hb' ha'
  have hS' : ∀ y ∈ S', ρ ≤ ‖y - c‖ := by
    intro y hy
    have hyS : y ∈ S := by
      rw [hS]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hy)
    refine hfar y hyS ?_ ?_
    · rintro rfl
      exact ha' (Finset.mem_insert_of_mem hy)
    · rintro rfl
      exact hb' hy
  have hRa : ∀ s : ℝ, DiscTwist.rotate c ρ (s * π) (c - w) =
      c - w * Complex.exp (((s * π : ℝ) : ℂ) * Complex.I) := by
    intro s
    have hn : ‖c - w - c‖ ≤ ρ / 2 := by simpa using hw
    rw [DiscTwist.rotate_of_le_half hρ _ hn]
    ring
  have hRb : ∀ s : ℝ, DiscTwist.rotate c ρ (s * π) (c + w) =
      c + w * Complex.exp (((s * π : ℝ) : ℂ) * Complex.I) := by
    intro s
    have hn : ‖c + w - c‖ ≤ ρ / 2 := by simpa using hw
    rw [DiscTwist.rotate_of_le_half hρ _ hn]
    ring
  have hRy : ∀ s : ℝ, ∀ y ∈ S', DiscTwist.rotate c ρ (s * π) y = y :=
    fun s y hy => DiscTwist.rotate_of_le hρ _ (hS' y hy)
  have hformula : ∀ s : unitInterval, pairProd S (DiscTwist.rotate c ρ ((s : ℝ) * π)) =
      (pairProd S' (fun x => x) * (-4 * w ^ 2)) * (Complex.exp (2 * π * Complex.I * s) *
        ∏ y ∈ S', (((c - y) ^ 2 - w ^ 2 * Complex.exp (2 * π * Complex.I * s)) *
          ((c - y) ^ 2 - w ^ 2 * Complex.exp (2 * π * Complex.I * s)))) := by
    intro s
    have hE : Complex.exp (2 * π * Complex.I * s) =
        Complex.exp ((((s : ℝ) * π : ℝ) : ℂ) * Complex.I) ^ 2 := by
      rw [← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    have key : (∏ y ∈ S', ((DiscTwist.rotate c ρ ((s : ℝ) * π) (c + w) -
          DiscTwist.rotate c ρ ((s : ℝ) * π) y) *
        (DiscTwist.rotate c ρ ((s : ℝ) * π) y - DiscTwist.rotate c ρ ((s : ℝ) * π) (c + w)))) *
        ∏ y ∈ S', ((DiscTwist.rotate c ρ ((s : ℝ) * π) (c - w) -
          DiscTwist.rotate c ρ ((s : ℝ) * π) y) *
        (DiscTwist.rotate c ρ ((s : ℝ) * π) y - DiscTwist.rotate c ρ ((s : ℝ) * π) (c - w))) =
        ∏ y ∈ S', (((c - y) ^ 2 - w ^ 2 * Complex.exp (2 * π * Complex.I * s)) *
          ((c - y) ^ 2 - w ^ 2 * Complex.exp (2 * π * Complex.I * s))) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun y hy => ?_
      rw [hRy s y hy, hRa, hRb, hE]
      ring
    rw [hS, pairProd_insert ha', pairProd_insert hb', Finset.prod_insert hb',
      pairProd_congr (hRy s), ← key, hRa, hRb, hE]
    ring
  have hγ : ∀ y : ℂ, Continuous fun s : unitInterval =>
      (c - y) ^ 2 - w ^ 2 * Complex.exp (2 * π * Complex.I * s) := fun y => by fun_prop
  have hnorm : ∀ y ∈ S', ∀ s : unitInterval,
      ‖(c - y) ^ 2 - w ^ 2 * Complex.exp (2 * π * Complex.I * s) - (c - y) ^ 2‖ <
        ‖(c - y) ^ 2‖ := by
    intro y hy s
    have h1 : 2 * π * Complex.I * s = ((2 * π * (s : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast
      exact mul_right_comm _ _ _
    have h2 : ‖w‖ < ‖c - y‖ := by
      rw [norm_sub_rev]
      exact (hw.trans_lt (half_lt_self hρ)).trans_le (hS' y hy)
    rw [sub_sub_cancel_left, norm_neg, norm_mul, h1, Complex.norm_exp_ofReal_mul_I, mul_one,
      norm_pow, norm_pow]
    exact pow_lt_pow_left₀ h2 (norm_nonneg _) two_ne_zero
  have hne : ∀ y ∈ S', ∀ s : unitInterval,
      (c - y) ^ 2 - w ^ 2 * Complex.exp (2 * π * Complex.I * s) ≠ 0 := by
    intro y hy s h0
    have h1 := hnorm y hy s
    rw [h0, zero_sub, norm_neg] at h1
    exact lt_irrefl _ h1
  have hzero : ∀ y ∈ S', Complex.logChange (fun s : unitInterval =>
      ((c - y) ^ 2 - w ^ 2 * Complex.exp (2 * π * Complex.I * s)) *
        ((c - y) ^ 2 - w ^ 2 * Complex.exp (2 * π * Complex.I * s))) = 0 := by
    intro y hy
    have h1 : Complex.logChange (fun s : unitInterval =>
        (c - y) ^ 2 - w ^ 2 * Complex.exp (2 * π * Complex.I * s)) = 0 := by
      refine Complex.logChange_eq_zero_of_norm_sub_lt (hγ y) (hnorm y hy) ?_
      simp
    rw [Complex.logChange_mul (hγ y) (hne y hy) (hγ y) (hne y hy), h1, add_zero]
  have hC : pairProd S' (fun x => x) * (-4 * w ^ 2) ≠ 0 :=
    mul_ne_zero (pairProd_ne_zero fun _ _ _ _ h => h)
      (mul_ne_zero (by norm_num) (pow_ne_zero 2 hw0))
  have hprod : Continuous fun s : unitInterval =>
      ∏ y ∈ S', (((c - y) ^ 2 - w ^ 2 * Complex.exp (2 * π * Complex.I * s)) *
        ((c - y) ^ 2 - w ^ 2 * Complex.exp (2 * π * Complex.I * s))) :=
    continuous_finsetProd _ fun y _ => (hγ y).mul (hγ y)
  have hprod0 : ∀ s : unitInterval,
      ∏ y ∈ S', (((c - y) ^ 2 - w ^ 2 * Complex.exp (2 * π * Complex.I * s)) *
        ((c - y) ^ 2 - w ^ 2 * Complex.exp (2 * π * Complex.I * s))) ≠ 0 :=
    fun s => Finset.prod_ne_zero_iff.2 fun y hy => mul_ne_zero (hne y hy s) (hne y hy s)
  have hexp : Continuous fun s : unitInterval => Complex.exp (2 * π * Complex.I * s) := by
    fun_prop
  have hstep : Complex.logChange (fun s : unitInterval =>
      (pairProd S' (fun x => x) * (-4 * w ^ 2)) * (Complex.exp (2 * π * Complex.I * s) *
        ∏ y ∈ S', (((c - y) ^ 2 - w ^ 2 * Complex.exp (2 * π * Complex.I * s)) *
          ((c - y) ^ 2 - w ^ 2 * Complex.exp (2 * π * Complex.I * s))))) =
      Complex.logChange (fun s : unitInterval => Complex.exp (2 * π * Complex.I * s) *
        ∏ y ∈ S', (((c - y) ^ 2 - w ^ 2 * Complex.exp (2 * π * Complex.I * s)) *
          ((c - y) ^ 2 - w ^ 2 * Complex.exp (2 * π * Complex.I * s)))) :=
    Complex.logChange_const_mul hC (hexp.mul hprod)
      fun s => mul_ne_zero (Complex.exp_ne_zero _) (hprod0 s)
  have hsum : Complex.logChange (fun s : unitInterval =>
      ∏ y ∈ S', (((c - y) ^ 2 - w ^ 2 * Complex.exp (2 * π * Complex.I * s)) *
        ((c - y) ^ 2 - w ^ 2 * Complex.exp (2 * π * Complex.I * s)))) = 0 := by
    rw [Complex.logChange_prod S' (fun (y : ℂ) (s : unitInterval) =>
        ((c - y) ^ 2 - w ^ 2 * Complex.exp (2 * π * Complex.I * s)) *
          ((c - y) ^ 2 - w ^ 2 * Complex.exp (2 * π * Complex.I * s)))
        (fun y _ => (hγ y).mul (hγ y)) fun y hy s => mul_ne_zero (hne y hy s) (hne y hy s)]
    exact Finset.sum_eq_zero hzero
  rw [funext hformula, hstep,
    Complex.logChange_mul hexp (fun s => Complex.exp_ne_zero _) hprod hprod0,
    Complex.logChange_exp_two_pi, hsum, add_zero]

/-- A half twist has total winding number one.  Let `g` be a member of the group of the
punctured disc that acts as the twist about `c` with radius `ρ` and angle `π`.  If exactly two
marked points are at a distance less than `ρ` from `c`, and these are opposite points `c - w`
and `c + w` of the disc of radius `ρ / 2`, which the twist turns rigidly by a half turn, then
the total winding number of the class of `g` is `1`. -/
theorem discWinding_mk_of_rotate_pi {P : Finset (ball (0 : ℂ) 1)} (g : discHomeoGroup P) {c : ℂ}
    {ρ : ℝ} (hρ : 0 < ρ) (hc : ‖c‖ + ρ ≤ 1)
    (hg : ∀ z : closedBall (0 : ℂ) 1,
      ((g : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1) z : ℂ) = DiscTwist.rotate c ρ π z)
    {w : ℂ} (hw0 : w ≠ 0) (hw : ‖w‖ ≤ ρ / 2) (ha : c - w ∈ punctures P)
    (hb : c + w ∈ punctures P)
    (hfar : ∀ y ∈ punctures P, y ≠ c - w → y ≠ c + w → ρ ≤ ‖y - c‖) :
    discWinding P (QuotientGroup.mk g) = Multiplicative.ofAdd 1 := by
  rw [← coe_punctureFinset] at ha hb hfar
  refine discWinding_mk_of_family g
    (Φ := fun q => DiscTwist.rotate c ρ ((q.1 : ℝ) * π) q.2) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · unfold DiscTwist.rotate DiscTwist.profile
    fun_prop
  · exact fun s z hz => DiscTwist.norm_rotate_le hρ hc _ hz
  · intro s z _ z' _ h
    have h' := congrArg (DiscTwist.rotate c ρ (-((s : ℝ) * π))) h
    simpa [DiscTwist.rotate_rotate, DiscTwist.rotate_zero] using h'
  · exact fun s z hz => DiscTwist.rotate_of_norm_eq_one hρ hc _ hz
  · intro z _
    simp [DiscTwist.rotate_zero]
  · intro z
    simp [hg]
  · rw [logChange_pairProd_rotate hρ hw0 hw (Finset.mem_coe.1 ha) (Finset.mem_coe.1 hb)
      fun y hy => hfar y (Finset.mem_coe.2 hy)]
    simp

end Braid
