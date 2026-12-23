/-
The character of a double branched covering: its value on meridians.
-/
import Canon.Lemmas.BranchedCover.FlatChartLift
import Canon.Lemmas.Covering.Classification
import Canon.Lemmas.FundamentalGroup.BasePoint

/-!
# The character of a double branched covering

Let `p : M → X` be a double covering branched along a non-empty set `B` with path-connected
complement.  Over the complement `p` is a connected covering with two sheets, so the loops of
the complement that lift to loops form the kernel of a homomorphism `χ` from the group of the
complement to the group with two elements.  The meridian of a flat chart of `(X, B)` does not
lift to a loop: in the lifted chart (`BranchedCover.FlatChart.exists_lift`) the covering is the
map `(z, t) ↦ (z ^ 2, t)`, and the lift of the circle `t ↦ exp (2 π i t)` starting at `ε = ± 1`
is the half circle `t ↦ ε exp (π i t)`, which ends at `- ε`.  So `χ` takes the non-trivial value
on every meridian, whatever path carries it to the base point.

## Main results

* `BranchedCover.FlatChart.monodromy_meridian_ne`: the meridian of a flat chart interchanges the
  two points of the fibre over its base point.
* `BranchedCover.exists_monoidHom_range_map_eq_ker`: the character, with its kernel and its
  value on meridians.
-/

open Set Topology Manifold3 unitInterval

noncomputable section

namespace BranchedCover

variable {M X : Type*} [TopologicalSpace M] [TopologicalSpace X] {p : M → X} {B : Set X}

/-- **Meridians do not lift to loops.**  For a double covering branched along `B`, the lift of
the meridian of a flat chart of the base that starts at a point over the base point of the
meridian ends at the other point over it. -/
theorem FlatChart.monodromy_meridian_ne (hp : IsDoubleBranchedCover p B) (c : FlatChart X B)
    (b : Bᶜ.restrictPreimage p ⁻¹' {c.base}) :
    (isCoveringMap_restrictPreimage hp).monodromy (Path.Homotopic.Quotient.mk c.meridian) b ≠
      b := by
  have hq := isCoveringMap_restrictPreimage hp
  obtain ⟨c', hs, hc⟩ := FlatChart.exists_lift hp c
  -- the point `b` in the lifted chart
  have hpb : p ((b : ↥(p ⁻¹' Bᶜ)) : M) =
      c.toHomeomorph.symm (Complex.exp ((0 : ℝ) * Complex.I), 0) := congrArg Subtype.val b.2
  have hbs' : p ((b : ↥(p ⁻¹' Bᶜ)) : M) ∈ c.source := by
    rw [hpb]
    exact (c.toHomeomorph.symm _).2
  have hbs : ((b : ↥(p ⁻¹' Bᶜ)) : M) ∈ c'.source := (Set.ext_iff.1 hs _).2 hbs'
  set z : ℂ := (c'.toHomeomorph ⟨_, hbs⟩).1 with hz
  have hb := hc _ hbs hbs'
  have hb1 : c.toHomeomorph ⟨p ((b : ↥(p ⁻¹' Bᶜ)) : M), hbs'⟩ = (1, 0) := by
    have h1 : (⟨p ((b : ↥(p ⁻¹' Bᶜ)) : M), hbs'⟩ : c.source) =
        c.toHomeomorph.symm (Complex.exp ((0 : ℝ) * Complex.I), 0) := Subtype.ext hpb
    rw [h1, Homeomorph.apply_symm_apply]
    simp
  rw [hb1] at hb
  have hz2 : z ^ 2 = 1 := (congrArg Prod.fst hb).symm
  have ht : (c'.toHomeomorph ⟨_, hbs⟩).2 = 0 := (congrArg Prod.snd hb).symm
  have hz0 : z ≠ 0 := by
    intro h0
    rw [h0] at hz2
    norm_num at hz2
  -- the half circle from `b`
  have hmem : ∀ s : I, (c'.toHomeomorph.symm
      (z * Complex.exp (Real.pi * (s : ℝ) * Complex.I), 0) : M) ∈ p ⁻¹' Bᶜ := by
    intro s h
    have h1 := (c'.mem_iff _).1 h
    rw [Homeomorph.apply_symm_apply] at h1
    exact mul_ne_zero hz0 (Complex.exp_ne_zero _) h1
  let Γ : I → ↥(p ⁻¹' Bᶜ) := fun s =>
    ⟨c'.toHomeomorph.symm (z * Complex.exp (Real.pi * (s : ℝ) * Complex.I), 0), hmem s⟩
  have hΓc : Continuous Γ :=
    Continuous.subtype_mk (continuous_subtype_val.comp (c'.toHomeomorph.symm.continuous.comp
      (by fun_prop))) _
  have hΓp : ∀ s : I, Bᶜ.restrictPreimage p (Γ s) = c.meridian s := by
    intro s
    apply Subtype.ext
    rw [FlatChart.meridian_apply, FlatChart.coe_circlePt]
    show p (c'.toHomeomorph.symm (z * Complex.exp (Real.pi * (s : ℝ) * Complex.I), 0) : M) = _
    have hy : (c'.toHomeomorph.symm (z * Complex.exp (Real.pi * (s : ℝ) * Complex.I), 0) : M) ∈
        c'.source := (c'.toHomeomorph.symm _).2
    have hy' : p (c'.toHomeomorph.symm (z * Complex.exp (Real.pi * (s : ℝ) * Complex.I), 0) : M) ∈
        c.source := (Set.ext_iff.1 hs _).1 hy
    have h1 := hc _ hy hy'
    rw [Subtype.coe_eta, Homeomorph.apply_symm_apply] at h1
    have h2 : (z * Complex.exp (Real.pi * (s : ℝ) * Complex.I)) ^ 2 =
        Complex.exp (((2 * Real.pi * (s : ℝ) : ℝ) : ℂ) * Complex.I) := by
      rw [mul_pow, hz2, one_mul, ← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [h2] at h1
    have h3 := congrArg (fun x => ((c.toHomeomorph.symm x : c.source) : X)) h1
    simp only [Homeomorph.symm_apply_apply] at h3
    exact h3
  have hΓ0 : Γ 0 = b := by
    apply Subtype.ext
    show (c'.toHomeomorph.symm (z * Complex.exp (Real.pi * ((0 : I) : ℝ) * Complex.I), 0) : M) = _
    have h1 : (z * Complex.exp (Real.pi * ((0 : I) : ℝ) * Complex.I), (0 : ℝ)) =
        c'.toHomeomorph ⟨_, hbs⟩ := by
      refine Prod.ext ?_ ht.symm
      simp [hz]
    rw [h1, Homeomorph.symm_apply_apply]
  have hmono := hq.monodromy_mk_eq_of_lift c.meridian b hΓc hΓp hΓ0
  intro heq
  rw [heq] at hmono
  have h1 : (((b : ↥(p ⁻¹' Bᶜ)) : M)) =
      (c'.toHomeomorph.symm (z * Complex.exp (Real.pi * ((1 : I) : ℝ) * Complex.I), 0) : M) :=
    congrArg Subtype.val hmono
  have h2 : c'.toHomeomorph ⟨_, hbs⟩ =
      (z * Complex.exp (Real.pi * ((1 : I) : ℝ) * Complex.I), 0) := by
    have h3 : (⟨_, hbs⟩ : c'.source) =
        c'.toHomeomorph.symm (z * Complex.exp (Real.pi * ((1 : I) : ℝ) * Complex.I), 0) :=
      Subtype.ext h1
    rw [h3, Homeomorph.apply_symm_apply]
  have h4 : z = z * Complex.exp (Real.pi * ((1 : I) : ℝ) * Complex.I) := congrArg Prod.fst h2
  rw [Icc.coe_one, Complex.ofReal_one, mul_one, Complex.exp_pi_mul_I] at h4
  have h5 : 2 * z = 0 := by linear_combination h4
  exact hz0 (by simpa using h5)

/-- **The character of a double branched covering.**  Let `p : M → X` be a double covering
branched along a non-empty set `B` with path-connected complement and `a` a point of `M` off the
preimage of `B`.  There is a homomorphism `χ` from the group of the complement of `B` at `p a` to
the group with two elements whose kernel is the image of the group of the preimage of the
complement, on which the map induced by `p` is injective, and which takes the non-trivial
value on the meridian of every flat chart of `(X, B)`, carried to the base point along any
path. -/
theorem exists_monoidHom_range_map_eq_ker (hp : IsDoubleBranchedCover p B) (hB : B.Nonempty)
    [PathConnectedSpace ↥Bᶜ] (a : ↥(p ⁻¹' Bᶜ)) :
    ∃ χ : FundamentalGroup ↥Bᶜ (Bᶜ.restrictPreimage p a) →* Multiplicative (ZMod 2),
      Function.Injective (FundamentalGroup.map
        ⟨Bᶜ.restrictPreimage p, (isCoveringMap_restrictPreimage hp).continuous⟩ a) ∧
      (FundamentalGroup.map
        ⟨Bᶜ.restrictPreimage p, (isCoveringMap_restrictPreimage hp).continuous⟩ a).range =
          χ.ker ∧
      ∀ (c : FlatChart X B) (γ : Path c.base (Bᶜ.restrictPreimage p a)),
        χ (FundamentalGroup.fundamentalGroupMulEquivOfPath γ
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk c.meridian))) =
            Multiplicative.ofAdd 1 := by
  have hq := isCoveringMap_restrictPreimage hp
  have hpcM' : PathConnectedSpace ↥(p ⁻¹' Bᶜ) := pathConnectedSpace_preimage_compl hp hB
  obtain ⟨χ, -, hχ⟩ := hq.exists_monoidHom_zmod_two
    (natCard_fiber_restrictPreimage hp _) ⟨a, rfl⟩
  refine ⟨χ, hq.injective_path_homotopic_map a a, ?_, fun c γ => ?_⟩
  · have h1 : FundamentalGroup.mapOfEq ⟨Bᶜ.restrictPreimage p, hq.continuous⟩
        (rfl : Bᶜ.restrictPreimage p a = Bᶜ.restrictPreimage p a) =
        FundamentalGroup.map ⟨Bᶜ.restrictPreimage p, hq.continuous⟩ a := by
      ext g
      rw [FundamentalGroup.mapOfEq_apply, FundamentalGroup.map_apply]
      exact Path.Homotopic.Quotient.cast_rfl_rfl _
    ext g
    rw [MonoidHom.mem_ker, ← hχ, ← hq.mem_range_mapOfEq_iff ⟨a, rfl⟩, ← h1]
  · -- the value is not trivial, since the transported meridian does not lift to a loop
    have hne : χ (FundamentalGroup.fundamentalGroupMulEquivOfPath γ
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk c.meridian))) ≠ 1 := by
      rw [Ne, ← hχ, FundamentalGroup.fundamentalGroupMulEquivOfPath_apply,
        hq.monodromy_trans_apply, hq.monodromy_trans_apply]
      intro heq
      have hback : hq.monodromy (Path.Homotopic.Quotient.mk γ)
          (hq.monodromy (Path.Homotopic.Quotient.mk γ.symm) ⟨a, rfl⟩) = ⟨a, rfl⟩ := by
        rw [← hq.monodromy_trans_apply, ← Path.Homotopic.Quotient.mk_trans,
          ← Path.Homotopic.Quotient.eq.2 ⟨Path.Homotopy.reflSymmTrans γ⟩,
          Path.Homotopic.Quotient.mk_refl, hq.monodromy_refl]
        rfl
      exact FlatChart.monodromy_meridian_ne hp c _
        ((hq.monodromy_bijective (Path.Homotopic.Quotient.mk γ)).1 (heq.trans hback.symm))
    -- the group with two elements
    have hcases : ∀ y : Multiplicative (ZMod 2), y ≠ 1 → y = Multiplicative.ofAdd 1 := by
      decide
    exact hcases _ hne
