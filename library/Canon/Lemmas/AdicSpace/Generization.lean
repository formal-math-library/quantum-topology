import Canon.AlgebraicGeometry.Adic.AdicSpace.Meet
import Canon.Lemmas.AdicSpace.IntegralElements

/-!
# The maximal generization of a point of an adic spectrum

A point `x` of `Spa(A, A⁺)` has a maximal generization, whose valuation only keeps of `|f(x)|` what
the topology sees: two values are compared up to factors all of whose powers are bounded by the
inverses of the values of the topologically nilpotent elements of `A`. At a point where all of
these vanish the valuation of the maximal generization is trivial.

* `Valuation.coarsen`: a valuation with its values compared up to such factors.
* `StalkValuation.generization`: the valuation of the maximal generization of `x` on the stalk.
-/

noncomputable section

open CategoryTheory Opposite TopologicalSpace Topology

universe u

namespace Valuation

variable {R Γ₀ : Type*} [CommRing R] [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation R Γ₀}

/-- Smaller values are smaller up to factors. -/
theorem mul_pow_le_pow_of_le {Φ : Set Γ₀} (hΦ : ∀ φ ∈ Φ, φ ≤ 1) {a b : R} (h : v a ≤ v b) :
    (v b = 0 → v a = 0) ∧ ∀ φ ∈ Φ, ∀ n : ℕ, φ * v a ^ n ≤ v b ^ n :=
  ⟨fun hb => le_zero_iff.1 (hb ▸ h), fun φ hφ n =>
    (mul_le_of_le_one_left zero_le (hΦ φ hφ)).trans (pow_le_pow_left₀ zero_le h n)⟩

/-- The comparison of the values of `v` up to the factors all of whose powers are bounded by the
inverses of the elements of `Φ`, as a valuation. -/
@[instance_reducible]
def coarsen (v : Valuation R Γ₀) (Φ : Set Γ₀) (hΦ : ∀ φ ∈ Φ, φ ≤ 1) : ValuativeRel R where
  vle a b := (v b = 0 → v a = 0) ∧ ∀ φ ∈ Φ, ∀ n : ℕ, φ * v a ^ n ≤ v b ^ n
  vle_total a b := (le_total (v a) (v b)).imp (mul_pow_le_pow_of_le hΦ) (mul_pow_le_pow_of_le hΦ)
  vle_trans {c b a} hab hbc := ⟨fun hc => hab.1 (hbc.1 hc), fun φ hφ n => by
    have h1 := hab.2 φ hφ (n + n)
    have h2 := hbc.2 φ hφ (n + n)
    refine le_of_not_gt fun hlt => ?_
    have h3 : v c ^ n * v c ^ n < φ * v a ^ n * (φ * v a ^ n) :=
      mul_lt_mul'' hlt hlt zero_le zero_le
    refine absurd h3 (not_lt.2 ?_)
    calc φ * v a ^ n * (φ * v a ^ n) = φ * (φ * v a ^ (n + n)) := by
          rw [pow_add, mul_mul_mul_comm, mul_assoc]
      _ ≤ φ * v b ^ (n + n) := mul_le_mul_right h1 φ
      _ ≤ v c ^ (n + n) := h2
      _ = v c ^ n * v c ^ n := pow_add _ _ _⟩
  vle_add {a b c} hac hbc := by
    rcases le_total (v a) (v b) with h | h
    · have h1 : v (a + b) ≤ v b := (v.map_add a b).trans (max_le h le_rfl)
      exact ⟨fun hc => le_zero_iff.1 (h1.trans_eq (hbc.1 hc)), fun φ hφ n =>
        (mul_le_mul_right (pow_le_pow_left₀ zero_le h1 n) φ).trans (hbc.2 φ hφ n)⟩
    · have h1 : v (a + b) ≤ v a := (v.map_add a b).trans (max_le le_rfl h)
      exact ⟨fun hc => le_zero_iff.1 (h1.trans_eq (hac.1 hc)), fun φ hφ n =>
        (mul_le_mul_right (pow_le_pow_left₀ zero_le h1 n) φ).trans (hac.2 φ hφ n)⟩
  mul_vle_mul_left {a b} hab c := ⟨fun h => by
    rw [map_mul, mul_eq_zero] at h ⊢
    exact h.imp hab.1 id, fun φ hφ n => by
    rw [map_mul, map_mul, mul_pow, mul_pow, ← mul_assoc]
    exact mul_le_mul_left (hab.2 φ hφ n) _⟩
  vle_mul_cancel {a b c} hc h := by
    have hc0 : v c ≠ 0 := fun h0 => hc ⟨fun _ => h0, fun φ hφ n => by
      rw [h0, map_zero]
      exact mul_le_of_le_one_left zero_le (hΦ φ hφ)⟩
    refine ⟨fun hb => ?_, fun φ hφ n => ?_⟩
    · have := h.1 (by rw [map_mul, hb, zero_mul])
      rw [map_mul, mul_eq_zero] at this
      exact this.resolve_right hc0
    · have := h.2 φ hφ n
      rw [map_mul, map_mul, mul_pow, mul_pow, ← mul_assoc] at this
      exact le_of_mul_le_mul_right this (pow_pos (pos_iff_ne_zero.2 hc0) n)
  not_vle_one_zero h := one_ne_zero ((map_one v).symm.trans (h.1 (map_zero v)))
  vle_mul_comm {a b} := by
    rw [mul_comm a b]
    exact ⟨id, fun φ hφ n => mul_le_of_le_one_left zero_le (hΦ φ hφ)⟩

end Valuation

/-- A valuation given by the comparison of values is the comparison of the values of some
valuation. -/
theorem ValuativeRel.exists_valuation {R : Type u} [CommRing R] (r : ValuativeRel R) :
    ∃ (Γ₀ : Type u) (_ : LinearOrderedCommGroupWithZero Γ₀) (v : Valuation R Γ₀),
      ∀ a b, r.vle a b ↔ v a ≤ v b :=
  ⟨_, inferInstance, ValuativeRel.valuation R, fun _ _ => Valuation.vle_iff_le _⟩

namespace StalkValuation

open Spa

variable {A : Type u} [CommRing A] [TopologicalSpace A] {P : HuberPair A}

/-- The values at `x` of the topologically nilpotent elements of `A`. -/
def nilpotentValues (x : Spa P) :
    letI := stalkValuation x ((road P).axioms x)
    Set (ValuativeRel.ValueGroupWithZero (Stalk x)) :=
  letI := stalkValuation x ((road P).axioms x)
  (fun f : A => ValuativeRel.valuation (Stalk x)
    (germ ⊤ x trivial (toStructureSections P _ f))) '' {f | IsTopologicallyNilpotent f}

/-- The values of the topologically nilpotent elements of `A` are at most `1`. -/
theorem le_one_of_mem_nilpotentValues (x : Spa P) : ∀ φ ∈ nilpotentValues x, φ ≤ 1 := by
  let _ := stalkValuation x ((road P).axioms x)
  rintro _ ⟨f, hf, rfl⟩
  dsimp only
  rw [← map_one (ValuativeRel.valuation (Stalk x)), ← Valuation.vle_iff_le,
    ← germ_one ⊤ x trivial, ← map_one (toStructureSections P _)]
  exact (stalkRel_germ_toStructureSections_iff x f 1).2
    (x.2.2 f (P.mem_plus_of_isTopologicallyNilpotent hf))

/-- The valuation of the maximal generization of `x` on the stalk at `x`. -/
@[instance_reducible]
def generization (x : Spa P) : ValuativeRel (Stalk x) :=
  letI := stalkValuation x ((road P).axioms x)
  (ValuativeRel.valuation (Stalk x)).coarsen (nilpotentValues x) (le_one_of_mem_nilpotentValues x)

/-- The comparison of two germs at the maximal generization of `x`, in terms of their comparison
at `x`. -/
theorem generization_vle_iff (x : Spa P) (a b : Stalk x) :
    (generization x).vle a b ↔ (stalkRel x b 0 → stalkRel x a 0) ∧
      ∀ f : A, IsTopologicallyNilpotent f → ∀ n : ℕ,
        stalkRel x (germ ⊤ x trivial (toStructureSections P _ f) * a ^ n) (b ^ n) := by
  let _ := stalkValuation x ((road P).axioms x)
  have hv : ∀ c d, stalkRel x c d ↔ ValuativeRel.valuation (Stalk x) c ≤
      ValuativeRel.valuation (Stalk x) d := fun c d =>
    Valuation.vle_iff_le (x := c) (y := d) (ValuativeRel.valuation (Stalk x))
  simp only [hv, map_mul, map_pow, map_zero, le_zero_iff]
  exact and_congr_right fun _ => Set.forall_mem_image

/-- Smaller values at `x` are smaller at its maximal generization. -/
theorem generization_vle_of_stalkRel {x : Spa P} {a b : Stalk x} (h : stalkRel x a b) :
    (generization x).vle a b := by
  let _ := stalkValuation x ((road P).axioms x)
  exact Valuation.mul_pow_le_pow_of_le (le_one_of_mem_nilpotentValues x)
    ((Valuation.vle_iff_le (x := a) (y := b) (ValuativeRel.valuation (Stalk x))).1 h)

/-- At a point where the topologically nilpotent elements of `A` vanish, the functions that vanish
at the point form an open subset of `A⟨T/s⟩`. -/
theorem mem_nhds_psiHat_eq_zero (x : Spa P)
    (hx : ∀ f : A, IsTopologicallyNilpotent f → x.1.vle f 0) (p : RationalPresentation A)
    (hs : IsUnit (toK x p.s)) (hψ : Continuous (psi x p hs)) :
    {f : p.CompletedRing | psiHat x p hs hψ f = 0} ∈ 𝓝 (0 : p.CompletedRing) := by
  have := P.isHuberRing
  obtain ⟨A₀, hA₀, I, hIfg, hI⟩ := P.isHuberRing.exists_isRingOfDefinition
  have hb : (𝓝 (0 : p.AwayRing)).HasBasis (fun _ : ℕ => True) fun n =>
      (AddSubgroup.closure {z : p.AwayRing | ∃ i ∈ I ^ n, ∃ r ∈ Subring.closure
        (algebraMap A p.AwayRing '' (A₀ : Set A) ∪ frac p '' (p.T : Set A)),
        z = algebraMap A p.AwayRing (i : A) * r} : Set p.AwayRing) :=
    rationalLocalizationTopology_hasBasis p.T p.s p.isOpen_span A₀ hA₀ I hIfg hI
  have hker : ((psi x p hs).toAddMonoidHom.ker : Set p.AwayRing) ∈ 𝓝 (0 : p.AwayRing) := by
    refine Filter.mem_of_superset (hb.mem_of_mem (i := 1) trivial)
      ((AddSubgroup.closure_le _).2 ?_)
    rintro _ ⟨i, hi, r, -, rfl⟩
    rw [pow_one] at hi
    change psi x p hs _ = 0
    have h0 : toK x (i : A) = 0 := by
      have h1 := (vK_toK_le_iff x (i : A) 0).2 (hx _ (hI.isTopologicallyNilpotent_coe hi))
      rwa [map_zero, map_zero, le_zero_iff, Valuation.zero_iff] at h1
    rw [map_mul, ← RingHom.comp_apply, psi_comp_algebraMap, h0, zero_mul]
  refine Filter.mem_of_superset
    (UniformSpace.Completion.isDenseInducing_coe.closure_image_mem_nhds hker) ?_
  refine closure_minimal ?_ (isClosed_eq UniformSpace.Completion.continuous_extension
    continuous_const)
  rintro _ ⟨z, hz, rfl⟩
  exact (UniformSpace.Completion.extensionHom_coe _ hψ z).trans hz

/-- The valuation of the maximal generization is continuous in the sense of `(V)`. -/
theorem isOpen_not_generization_vle (x : Spa P) (U : Opens (TopCat.of (Spa P))) (hx : x ∈ U)
    (b : (structurePresheaf P).obj (op U)) :
    IsOpen {a : (structurePresheaf P).obj (op U) |
      ¬ (generization x).vle (germ U x hx b) (germ U x hx a)} := by
  obtain ⟨Γ', _, w, hw⟩ := (generization x).exists_valuation
  let g : structureSections P (U : Set (Spa P)) →+* Stalk x :=
    (TopCat.Presheaf.germ (structurePresheaf P ⋙ forget₂ TopCommRingCat CommRingCat) U x hx).hom
  change IsOpen {a : structureSections P (U : Set (Spa P)) | ¬ (generization x).vle (g b) (g a)}
  by_cases hb : w (g b) = 0
  · convert isOpen_empty
    refine Set.eq_empty_of_forall_notMem fun a ha => ha ((hw _ _).2 ?_)
    exact hb.trans_le zero_le
  let G : AddSubgroup (structureSections P (U : Set (Spa P))) :=
    { carrier := {a | ¬ (generization x).vle (g b) (g a)}
      zero_mem' := by
        change ¬ (generization x).vle (g b) (g 0)
        rwa [hw, map_zero, map_zero, le_zero_iff]
      add_mem' := by
        intro a a' ha ha'
        change ¬ (generization x).vle (g b) (g a) at ha
        change ¬ (generization x).vle (g b) (g a') at ha'
        change ¬ (generization x).vle (g b) (g (a + a'))
        rw [hw, not_le] at ha ha' ⊢
        rw [map_add]
        exact w.map_add_lt ha ha'
      neg_mem' := by
        intro a ha
        change ¬ (generization x).vle (g b) (g (-a))
        rw [hw, map_neg, Valuation.map_neg, ← hw]
        exact ha }
  refine AddSubgroup.isOpen_of_mem_nhds G (g := 0) ?_
  have hb0 : ¬ (generization x).vle (g b) 0 := by rwa [hw, map_zero, le_zero_iff]
  by_cases hf : ∀ f : A, IsTopologicallyNilpotent f → x.1.vle f 0
  · obtain ⟨p, hxp, hpU⟩ := H_basis_holds P U.1 U.2 x hx
    have hs := H_isUnit_s_holds x p hxp
    have hψ := H_psi_continuous_holds x p hxp hs
    have hc : Filter.Tendsto (fun a : structureSections P (U : Set (Spa P)) => a.1 ⟨p, hpU⟩)
        (𝓝 0) (𝓝 0) := ((continuous_apply (⟨p, hpU⟩ :
          {q : RationalPresentation A // rationalOpen P q.T q.s ⊆ U})).comp
        continuous_subtype_val).tendsto 0
    refine Filter.mem_of_superset (hc (mem_nhds_psiHat_eq_zero x hf p hs hψ)) fun a ha hba =>
      hb0 ((generization x).vle_trans hba (generization_vle_of_stalkRel ?_))
    rw [← germ_zero U x hx]
    refine ((road P).stalkRel_iff x U hx a 0 p hpU hxp hs hψ).2 ?_
    change vK x (psiHat x p hs hψ (a.1 ⟨p, hpU⟩)) ≤ _
    rw [show psiHat x p hs hψ (a.1 ⟨p, hpU⟩) = 0 from ha, map_zero]
    exact zero_le
  · push Not at hf
    obtain ⟨f, hf, hf0⟩ := hf
    let b' : structureSections P (U : Set (Spa P)) := b
    have ho := (road P).isOpen_vlt x U hx (toStructureSections P _ f * b')
    have hres : g (toStructureSections P _ f) = germ ⊤ x trivial (toStructureSections P _ f) :=
      germ_restrict le_top x hx (toStructureSections P _ f)
    refine Filter.mem_of_superset (ho.mem_nhds ?_) fun a ha hba => ha ?_
    · change ¬ stalkRel x (g (toStructureSections P _ f * b')) (g 0)
      rw [map_mul, map_zero, ← zero_mul (g b')]
      intro h0
      have h1 := ((road P).axioms x).mul_cancel (fun h => hb0 (generization_vle_of_stalkRel h)) h0
      rw [hres, ← germ_zero ⊤ x trivial, ← map_zero (toStructureSections P _)] at h1
      exact hf0 ((stalkRel_germ_toStructureSections_iff x f 0).1 h1)
    · have := ((generization_vle_iff x _ _).1 hba).2 f hf 1
      rw [pow_one, pow_one, ← hres] at this
      change stalkRel x (g (toStructureSections P _ f * b')) (g a)
      rw [map_mul]
      exact this

end StalkValuation
