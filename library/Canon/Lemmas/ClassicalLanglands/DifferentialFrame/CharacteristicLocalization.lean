/-
Characteristic varieties and localisation of differential frames.
-/
import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.GoodFiltration
import Mathlib.RingTheory.Localization.Defs
import Mathlib.RingTheory.Spectrum.Prime.RingHom

/-!
# Localisation of filtered modules over a differential frame

Two frames are compatible along a localisation `R → R'` when a ring map `ψ : D → D'` carries
functions to functions and lifts to lifts. A module over `D'` localising one over `D` gets the
fractions of a filtration; its graded module is the localisation of the graded module, so
goodness and the characteristic variety pass to the localisation.

## Main results

* `DifferentialFrame.IsModuleLocalization.filtration`: the fractions of a filtration.
* `DifferentialFrame.IsModuleLocalization.isGood`: they are good for a good filtration.
* `DifferentialFrame.IsModuleLocalization.annihilator_gr`,
  `DifferentialFrame.IsModuleLocalization.zeroLocus_annihilator_gr`: the characteristic variety of
  the localisation is the restriction of that of the module.
-/

noncomputable section

open MvPolynomial

universe u v w

namespace DifferentialFrame

variable {R R' : Type u} {D D' : Type v} [CommRing R] [CommRing R'] [Ring D] [Ring D'] {n : ℕ}

/-- A ring map carrying a frame to a frame over a localisation of the functions. -/
structure IsFrameLocalization (S : Submonoid R) [Algebra R R'] (Φ : DifferentialFrame R D n)
    (Ψ : DifferentialFrame R' D' n) (ψ : D →+* D') : Prop where
  isLocalization : IsLocalization S R'
  map_coeff : ∀ c, ψ (Φ.coeff c) = Ψ.coeff (algebraMap R R' c)
  map_op : ∀ i, ψ (Φ.op i) = Ψ.op i

variable {S : Submonoid R} [Algebra R R'] {Φ : DifferentialFrame R D n}
  {Ψ : DifferentialFrame R' D' n} {ψ : D →+* D'}

theorem IsFrameLocalization.map_nf (h : IsFrameLocalization S Φ Ψ ψ) (p : MvPolynomial (Fin n) R) :
    ψ (Φ.nf p) = Ψ.nf (MvPolynomial.map (algebraMap R R') p) := by
  induction p using MvPolynomial.induction_on with
  | C c => rw [map_C, nf_C, nf_C, h.map_coeff]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, map_X, nf_mul_X, hp, h.map_op]

variable (S) in
/-- Denominators of a symbol clear inside the same degree. -/
theorem exists_map_eq_C_mul [IsLocalization S R'] {d : ℕ} {q : MvPolynomial (Fin n) R'}
    (hq : q ∈ polyLT R' n d) :
    ∃ t ∈ S, ∃ p ∈ polyLT R n d,
      MvPolynomial.map (algebraMap R R') p = C (algebraMap R R' t) * q := by
  refine polyLT_induction (P := fun q => ∃ t ∈ S, ∃ p ∈ polyLT R n d,
    MvPolynomial.map (algebraMap R R') p = C (algebraMap R R' t) * q) ?_ ?_ ?_ hq
  · exact ⟨1, one_mem S, 0, zero_mem _, by simp⟩
  · rintro a b ⟨t, ht, p, hp, ep⟩ ⟨t', ht', p', hp', ep'⟩
    refine ⟨t * t', mul_mem ht ht', t' • p + t • p',
      add_mem (Submodule.smul_mem _ _ hp) (Submodule.smul_mem _ _ hp'), ?_⟩
    simp only [smul_eq_C_mul, map_add, map_mul, map_C, ep, ep']
    ring
  · intro α c hα
    obtain ⟨⟨r, s⟩, hrs⟩ := IsLocalization.surj S c
    exact ⟨s, s.2, monomial α r, monomial_mem_polyLT r hα, by
      rw [map_monomial, C_mul_monomial, mul_comm, hrs]⟩

/-- A semilinear map exhibiting `M'` as the localisation of `M` at the inverted functions. -/
structure IsModuleLocalization (S : Submonoid R) [Algebra R R'] (Φ : DifferentialFrame R D n)
    (Ψ : DifferentialFrame R' D' n) (ψ : D →+* D') {M M' : Type w} [AddCommGroup M] [Module D M]
    [AddCommGroup M'] [Module D' M'] (ℓ : M →+ M') : Prop
    extends IsFrameLocalization S Φ Ψ ψ where
  map_smul : ∀ (P : D) (m : M), ℓ (P • m) = ψ P • ℓ m
  surj : ∀ y : M', ∃ s ∈ S, ∃ m, Ψ.coeff (algebraMap R R' s) • y = ℓ m
  exists_of_eq_zero : ∀ m, ℓ m = 0 → ∃ s ∈ S, Φ.coeff s • m = 0

namespace IsModuleLocalization

variable {M M' : Type w} [AddCommGroup M] [Module D M] [AddCommGroup M'] [Module D' M']
  {ℓ : M →+ M'} (h : IsModuleLocalization S Φ Ψ ψ ℓ) (G : Φ.Filtration M)

include h

theorem coeff_smul (c : R) (m : M) : Ψ.coeff (algebraMap R R' c) • ℓ m = ℓ (Φ.coeff c • m) := by
  rw [h.map_smul, h.map_coeff]

omit h in
theorem coeff_smul_mul (s t : R) (y : M') :
    Ψ.coeff (algebraMap R R' (s * t)) • y =
      Ψ.coeff (algebraMap R R' s) • Ψ.coeff (algebraMap R R' t) • y := by
  rw [map_mul, map_mul, mul_smul]

/-- The fractions with numerator of degree `< j`. -/
def level (j : ℕ) : AddSubgroup M' where
  carrier := {y | ∃ s ∈ S, ∃ m ∈ G.level j, Ψ.coeff (algebraMap R R' s) • y = ℓ m}
  zero_mem' := ⟨1, one_mem S, 0, zero_mem _, by simp⟩
  add_mem' := by
    rintro y z ⟨s, hs, m, hm, e⟩ ⟨t, ht, m', hm', e'⟩
    have hc : ∀ (c : R) {x : M}, x ∈ G.level j → Φ.coeff c • x ∈ G.level j := fun c x hx => by
      simpa using G.smul_mem' (a := 0) (Φ.coeff_mem_orderLT c) hx
    refine ⟨t * s, mul_mem ht hs, Φ.coeff t • m + Φ.coeff s • m', add_mem (hc t hm) (hc s hm'), ?_⟩
    rw [smul_add, coeff_smul_mul (Ψ := Ψ), e, map_add, h.coeff_smul, mul_comm t s, coeff_smul_mul (Ψ := Ψ), e',
      h.coeff_smul]
  neg_mem' := by
    rintro y ⟨s, hs, m, hm, e⟩
    exact ⟨s, hs, -m, neg_mem hm, by rw [smul_neg, e, map_neg]⟩

theorem apply_mem_level {j : ℕ} {m : M} (hm : m ∈ G.level j) : ℓ m ∈ h.level G j :=
  ⟨1, one_mem S, m, hm, by simp⟩

/-- The filtration of a localised module by fractions. -/
def filtration : Ψ.Filtration M' where
  level := h.level G
  level_zero := by
    have := h.isLocalization
    refine (AddSubgroup.eq_bot_iff_forall _).2 ?_
    rintro y ⟨s, hs, m, hm, e⟩
    rw [G.level_zero, AddSubgroup.mem_bot] at hm
    obtain ⟨u, hu⟩ := (IsLocalization.map_units R' (⟨s, hs⟩ : S)).exists_left_inv
    calc y = Ψ.coeff (u * algebraMap R R' s) • y := by rw [hu, map_one, one_smul]
      _ = 0 := by rw [map_mul, mul_smul, e, hm, map_zero, smul_zero]
  mono' := by
    rintro i j hij y ⟨s, hs, m, hm, e⟩
    exact ⟨s, hs, m, G.mono' hij hm, e⟩
  exhaustive y := by
    obtain ⟨s, hs, m, e⟩ := h.surj y
    obtain ⟨j, hj⟩ := G.exhaustive m
    exact ⟨j, s, hs, m, hj, e⟩
  smul_mem' := by
    have := h.isLocalization
    rintro a j P y hP ⟨s, hs, m, hm, e⟩
    obtain ⟨u, hu⟩ := (IsLocalization.map_units R' (⟨s, hs⟩ : S)).exists_left_inv
    have hy : y = Ψ.coeff u • ℓ m := by rw [← e, ← mul_smul, ← map_mul, hu, map_one, one_smul]
    have hP' : P * Ψ.coeff u ∈ Ψ.orderLT (a + 1) :=
      Ψ.mul_mem_orderLT (a := a) (b := 1) hP (Ψ.coeff_mem_orderLT u)
    obtain ⟨t, ht, p, hp, hpq⟩ := exists_map_eq_C_mul S (Ψ.mem_orderLT.1 hP')
    refine ⟨t, ht, Φ.nf p • m, G.smul_mem' (Φ.nf_mem_orderLT hp) hm, ?_⟩
    rw [hy, h.map_smul, h.map_nf, hpq, nf_C_mul, AddEquiv.apply_symm_apply]
    simp only [mul_smul]

/-- The map to the graded module of the fractions. -/
def grLift : G.Gr →+ (h.filtration G).Gr :=
  DirectSum.toAddMonoid fun j =>
    QuotientAddGroup.lift _
      (((h.filtration G).cls j).comp (AddMonoidHom.mk' (fun x : G.level (j + 1) =>
        (⟨ℓ x, h.apply_mem_level G x.2⟩ : (h.filtration G).level (j + 1)))
          fun x y => Subtype.ext (map_add ℓ (x : M) y)))
      fun _ hx => ((h.filtration G).cls_eq_zero_iff _).2
        (h.apply_mem_level G (AddSubgroup.mem_addSubgroupOf.1 hx))

theorem grLift_cls (j : ℕ) (x : G.level (j + 1)) :
    h.grLift G (G.cls j x) = (h.filtration G).cls j ⟨ℓ x, h.apply_mem_level G x.2⟩ :=
  DirectSum.toAddMonoid_of _ _ _

theorem grLift_smul (s : MvPolynomial (Fin n) R) (z : G.Gr) :
    h.grLift G (s • z) = MvPolynomial.map (algebraMap R R') s • h.grLift G z := by
  induction z using G.gr_induction with
  | zero => simp only [smul_zero, map_zero]
  | add p q hp hq => simp only [smul_add, map_add, hp, hq]
  | cls j x =>
    induction s using MvPolynomial.induction_on' with
    | monomial α c =>
      rw [G.monomial_smul_cls, grLift_cls, grLift_cls, map_monomial,
        (h.filtration G).monomial_smul_cls]
      refine (h.filtration G).cls_congr rfl ?_
      change ℓ (Φ.nf (monomial α c) • (x : M)) = Ψ.nf (monomial α (algebraMap R R' c)) • ℓ x
      rw [← map_monomial (algebraMap R R'), ← h.map_nf, h.map_smul]
    | add p q hp hq => simp only [add_smul, map_add, hp, hq]

/-- Every element of the graded module of the fractions is a fraction. -/
theorem grLift_surj (z : (h.filtration G).Gr) :
    ∃ s ∈ S, ∃ x, (C (algebraMap R R' s) : MvPolynomial (Fin n) R') • z = h.grLift G x := by
  induction z using (h.filtration G).gr_induction with
  | zero => exact ⟨1, one_mem S, 0, by simp⟩
  | add p q hp hq =>
    obtain ⟨s, hs, x, e⟩ := hp
    obtain ⟨t, ht, y, e'⟩ := hq
    refine ⟨t * s, mul_mem ht hs, (C t : MvPolynomial (Fin n) R) • x +
      (C s : MvPolynomial (Fin n) R) • y, ?_⟩
    rw [smul_add, map_add, h.grLift_smul, h.grLift_smul, map_C, map_C, ← e, ← e', ← mul_smul,
      ← mul_smul, ← C_mul, ← C_mul, map_mul, mul_comm (algebraMap R R' s)]
  | cls j y =>
    obtain ⟨s, hs, m, hm, e⟩ := y.2
    refine ⟨s, hs, G.cls j ⟨m, hm⟩, ?_⟩
    rw [(h.filtration G).smul_cls (isHomogeneous_C _ _), grLift_cls]
    refine (h.filtration G).cls_congr (zero_add j) ?_
    change Ψ.nf (C (algebraMap R R' s)) • (y : M') = ℓ m
    rw [nf_C, e]

/-- A class that becomes zero is killed by a denominator. -/
theorem exists_smul_cls_eq_zero {j : ℕ} (x : G.level (j + 1))
    (hx : h.grLift G (G.cls j x) = 0) :
    ∃ u ∈ S, (C u : MvPolynomial (Fin n) R) • G.cls j x = 0 := by
  rw [grLift_cls, Filtration.cls_eq_zero_iff] at hx
  obtain ⟨s, hs, m, hm, e⟩ := hx
  obtain ⟨u, hu, hu'⟩ := h.exists_of_eq_zero (Φ.coeff s • (x : M) - m)
    (by rw [map_sub, ← h.coeff_smul, e, sub_self])
  refine ⟨u * s, mul_mem hu hs, ?_⟩
  rw [G.smul_cls (isHomogeneous_C _ _), G.cls_eq_zero_iff]
  rw [smul_sub, sub_eq_zero, ← mul_smul, ← map_mul] at hu'
  change Φ.nf (C (u * s)) • (x : M) ∈ G.level (0 + j)
  rw [nf_C, hu']
  exact G.smul_mem' (a := 0) (Φ.coeff_mem_orderLT u) hm

/-- Fractions of a good filtration form a good filtration. -/
theorem isGood {G : Φ.Filtration M} (hG : G.IsGood) : (h.filtration G).IsGood := by
  classical
  have := h.isLocalization
  obtain ⟨T, hT⟩ := hG.fg_top
  refine ⟨⟨T.image (h.grLift G), eq_top_iff.2 fun z _ => ?_⟩⟩
  obtain ⟨s, hs, x, e⟩ := h.grLift_surj G z
  obtain ⟨u, hu⟩ := (IsLocalization.map_units R' (⟨s, hs⟩ : S)).exists_left_inv
  have hz : z = (C u : MvPolynomial (Fin n) R') • h.grLift G x := by
    rw [← e, ← mul_smul, ← C_mul, hu, C_1, one_smul]
  rw [hz]
  refine Submodule.smul_mem _ _ ?_
  have hx : x ∈ Submodule.span _ (T : Set G.Gr) := hT ▸ Submodule.mem_top
  clear hz e
  induction hx using Submodule.span_induction with
  | mem y hy =>
    exact Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hy))
  | zero => rw [map_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul c a _ ha => rw [h.grLift_smul]; exact Submodule.smul_mem _ _ ha

/-- The annihilator of the graded module of the fractions is the extended annihilator. -/
theorem annihilator_gr {G : Φ.Filtration M} (hG : G.IsGood) :
    Module.annihilator (MvPolynomial (Fin n) R') (h.filtration G).Gr =
      (Module.annihilator (MvPolynomial (Fin n) R) G.Gr).map
        (MvPolynomial.map (algebraMap R R')) := by
  classical
  have := h.isLocalization
  refine le_antisymm (fun q hq => ?_) (Ideal.map_le_iff_le_comap.2 fun p hp => ?_)
  · obtain ⟨T, hT⟩ : ∃ T : Finset (Σ j, G.level (j + 1)), Submodule.span (MvPolynomial (Fin n) R)
        ((fun t : Σ j, G.level (j + 1) => G.cls t.1 t.2) '' T) = ⊤ := by
      have hspan : Submodule.span (MvPolynomial (Fin n) R)
          (Set.range fun t : Σ j, G.level (j + 1) => G.cls t.1 t.2) = ⊤ := by
        refine eq_top_iff.2 fun y _ => ?_
        induction y using G.gr_induction with
        | zero => exact zero_mem _
        | add p q hp hq => exact add_mem (hp trivial) (hq trivial)
        | cls j x => exact Submodule.subset_span ⟨⟨j, x⟩, rfl⟩
      obtain ⟨s, hs, hs'⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).1 (hspan ▸ hG.fg_top)
      obtain ⟨T, -, hT⟩ := Finset.subset_set_image_iff.1
        (show (↑s : Set G.Gr) ⊆ (fun t : Σ j, G.level (j + 1) => G.cls t.1 t.2) '' Set.univ by
          rwa [Set.image_univ])
      exact ⟨T, by rw [← Finset.coe_image, hT, ← hs', hspan]⟩
    rw [← sum_homogeneousComponent q]
    refine sum_mem fun a _ => ?_
    have hqa := (h.filtration G).homogeneousComponent_mem_annihilator hq a
    obtain ⟨t, ht, p, -, hp⟩ :=
      exists_map_eq_C_mul (R := R) S (mem_polyLT_totalDegree (homogeneousComponent a q))
    set p₀ := homogeneousComponent a p
    have hp₀ : MvPolynomial.map (algebraMap R R') p₀ =
        C (algebraMap R R' t) * homogeneousComponent a q := by
      refine MvPolynomial.ext _ _ fun m => ?_
      have hm := congrArg (MvPolynomial.coeff m) hp
      simp only [coeff_map, coeff_C_mul, p₀, coeff_homogeneousComponent] at hm ⊢
      split_ifs with hd
      · rw [if_pos hd] at hm
        exact hm
      · simp
    have hkill : ∀ t ∈ T, ∃ u ∈ S, (C u : MvPolynomial (Fin n) R) • p₀ • G.cls t.1 t.2 = 0 := fun t _ => by
      have hz : h.grLift G (p₀ • G.cls t.1 t.2) = 0 := by
        rw [h.grLift_smul, hp₀, mul_smul, Module.mem_annihilator.1 hqa, smul_zero]
      rw [G.smul_cls (homogeneousComponent_isHomogeneous a p)] at hz ⊢
      exact h.exists_smul_cls_eq_zero G _ hz
    choose! u hu hu' using hkill
    have hmem : C (∏ x ∈ T, u x) * p₀ ∈ Module.annihilator (MvPolynomial (Fin n) R) G.Gr := by
      rw [Module.mem_annihilator]
      intro y
      have hy : y ∈ Submodule.span (MvPolynomial (Fin n) R)
          ((fun t : Σ j, G.level (j + 1) => G.cls t.1 t.2) '' T) := hT ▸ Submodule.mem_top
      induction hy using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨x, hx, rfl⟩ := hz
        rw [← Finset.prod_erase_mul _ _ hx, C_mul, mul_assoc, mul_smul, mul_smul, hu' x hx,
          smul_zero]
      | zero => exact smul_zero _
      | add z w _ _ hz hw => rw [smul_add, hz, hw, add_zero]
      | smul c z _ hz => rw [smul_comm, hz, smul_zero]
    have hunit : IsUnit (C (algebraMap R R' (∏ x ∈ T, u x) * algebraMap R R' t) :
        MvPolynomial (Fin n) R') := by
      refine IsUnit.map C ?_
      rw [← map_mul]
      exact IsLocalization.map_units R'
        (⟨_, mul_mem (prod_mem fun x hx => hu x hx) ht⟩ : S)
    refine (Ideal.unit_mul_mem_iff_mem _ hunit).1 ?_
    rw [C_mul, mul_assoc, ← hp₀, ← map_C (algebraMap R R'), ← map_mul]
    exact Ideal.mem_map_of_mem _ hmem
  · rw [Ideal.mem_comap, Module.mem_annihilator]
    intro z
    obtain ⟨s, hs, x, e⟩ := h.grLift_surj G z
    obtain ⟨u, hu⟩ := (IsLocalization.map_units R' (⟨s, hs⟩ : S)).exists_left_inv
    have hz : z = (C u : MvPolynomial (Fin n) R') • h.grLift G x := by rw [← e, ← mul_smul, ← C_mul, hu, C_1, one_smul]
    rw [hz, smul_comm, ← h.grLift_smul, Module.mem_annihilator.1 hp, map_zero, smul_zero]

/-- The characteristic variety of the localisation is the preimage of that of the module. -/
theorem zeroLocus_annihilator_gr {G : Φ.Filtration M} (hG : G.IsGood) :
    PrimeSpectrum.zeroLocus
        (Module.annihilator (MvPolynomial (Fin n) R') (h.filtration G).Gr :
          Set (MvPolynomial (Fin n) R')) =
      PrimeSpectrum.comap (MvPolynomial.map (algebraMap R R')) ⁻¹'
        PrimeSpectrum.zeroLocus
          (Module.annihilator (MvPolynomial (Fin n) R) G.Gr : Set (MvPolynomial (Fin n) R)) := by
  rw [PrimeSpectrum.preimage_comap_zeroLocus, h.annihilator_gr hG, Ideal.map,
    PrimeSpectrum.zeroLocus_span]

end IsModuleLocalization

end DifferentialFrame
