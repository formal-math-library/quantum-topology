import Canon.Lemmas.AdicSpace.RationalInclusion
import Canon.Lemmas.AdicSpace.StalkGerm

/-!
# Integral sections are the sections bounded by one at every point

The sections of `𝒪_X⁺` are the sections `f` of the structure presheaf `𝒪_X` of `Spa(A, A⁺)` with
`|f(x)| ≤ 1` at every point of their domain.

* `Spa.RationalPresentation.mem_plusSubring_iff`, `Spa.mem_structurePlusSections_iff`: the
  description of `A⟨T/s⟩⁺` and of `𝒪_X⁺`.
-/

noncomputable section

open TopologicalSpace Topology

universe u

namespace Spa

open StalkValuation

variable {A : Type u} [CommRing A] [TopologicalSpace A]

/-- The subring `A⁺[T/s]` of `A(T/s)` is open. -/
theorem RationalPresentation.isOpen_plusAdjoin (P : HuberPair A) (p : RationalPresentation A) :
    IsOpen (p.plusAdjoin P : Set p.AwayRing) :=
  (exists_isBounded_subring P p.s p.isOpen_span).2.2

/-- On `A⟨T/s⟩⁺` the valuations of the points of `U(T/s)` are at most `1`. -/
theorem RationalPresentation.vK_psiHat_le_one (P : HuberPair A) (p : RationalPresentation A)
    {x : Spa P} (hxp : x ∈ rationalOpen P p.T p.s) (hs : IsUnit (toK x p.s))
    (hψ : Continuous (psi x p hs)) {f : p.CompletedRing} (hf : f ∈ p.plusSubring P) :
    vK x (psiHat x p hs hψ f) ≤ 1 := by
  let B : Subring (K x) := (vK x).integer
  have hclosed : IsClosed (B : Set (K x)) := Valued.isClosed_integer _
  have hgen : p.plusAdjoin P ≤ B.comap (psi x p hs) := by
    refine Subring.closure_le.2 ?_
    rintro _ (⟨a, ha, rfl⟩ | ⟨t, ht, rfl⟩)
    · change vK x (psi x p hs (algebraMap A p.AwayRing a)) ≤ 1
      rw [← RingHom.comp_apply, psi_comp_algebraMap, ← map_one (vK x), ← map_one (toK x),
        vK_toK_le_iff]
      exact x.2.2 a ha
    · change vK x (psi x p hs (frac p t)) ≤ 1
      have hmul : psi x p hs (frac p t) * toK x p.s = toK x t := by
        rw [← psi_comp_algebraMap x p hs, RingHom.comp_apply, RingHom.comp_apply, ← map_mul]
        exact congrArg _ (IsLocalization.mk'_spec (Localization.Away p.s) t
          (⟨p.s, Submonoid.mem_powers p.s⟩ : Submonoid.powers p.s))
      have hs0 : 0 < vK x (toK x p.s) :=
        pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 hs.ne_zero)
      refine le_of_mul_le_mul_right ?_ hs0
      rw [← map_mul, hmul, one_mul]
      exact (vK_toK_le_iff x t p.s).2 (hxp.1 t ht)
  have hint : (integralClosure (p.plusAdjoin P) p.AwayRing).toSubring.map
      UniformSpace.Completion.coeRingHom ≤ B.comap (psiHat x p hs hψ) := by
    rintro _ ⟨y, hy, rfl⟩
    change psiHat x p hs hψ (y : p.CompletedRing) ∈ B
    rw [psiHat, UniformSpace.Completion.extensionHom_coe]
    exact (Valuation.integer.integers (vK x)).mem_of_integral
      (IsIntegral.map_of_comp_eq
        (((psi x p hs).comp (p.plusAdjoin P).subtype).codRestrict B
          fun z => hgen z.2) (psi x p hs) (RingHom.ext fun _ => rfl) hy)
  exact Subring.topologicalClosure_minimal _ hint
    (hclosed.preimage UniformSpace.Completion.continuous_extension) hf

/-- An element of `A(T/s)` that is not integral over `A⁺[T/s]` has a value larger than `1` at some
point of `U(T/s)`. -/
theorem RationalPresentation.exists_one_lt_of_not_isIntegral (P : HuberPair A)
    (p : RationalPresentation A) {z : p.AwayRing} (hz : ¬ IsIntegral (p.plusAdjoin P) z) :
    ∃ x ∈ rationalOpen P p.T p.s, ∀ hs : IsUnit (toK x p.s), 1 < vK x (psi x p hs z) := by
  have hplus : ∀ a ∈ P.plus, algebraMap A p.AwayRing a ∈ p.plusAdjoin P := fun a ha =>
    Subring.subset_closure (Or.inl ⟨a, ha, rfl⟩)
  have hC : ∀ (i : A) (c : p.AwayRing), IsTopologicallyNilpotent i →
      ∃ n : ℕ, algebraMap A p.AwayRing i ^ n * c ∈ p.plusAdjoin P := by
    intro i c hi
    have h1 := (((H_topology_mem_holds p).2.1.tendsto 0).comp hi).mul_const c
    simp only [map_zero, zero_mul, Function.comp_def, map_pow] at h1
    exact (h1.eventually ((p.isOpen_plusAdjoin P).mem_nhds (Subring.zero_mem _))).exists
  obtain ⟨Γ₀, _, w, hw, hw1, hwz⟩ :=
    P.exists_valuation_of_not_isIntegral (algebraMap A p.AwayRing) (p.plusAdjoin P) hplus hC hz
  let x : Spa P := ⟨ValuativeRel.ofValuation (w.comap (algebraMap A p.AwayRing)), hw,
    fun a ha => by
      change w (algebraMap A p.AwayRing a) ≤ w (algebraMap A p.AwayRing 1)
      rw [map_one, map_one]
      exact hw1 _ (hplus a ha)⟩
  have hx : ∀ a b : A, x.1.vle a b ↔
      w (algebraMap A p.AwayRing a) ≤ w (algebraMap A p.AwayRing b) := fun _ _ => Iff.rfl
  have hu : IsUnit (algebraMap A p.AwayRing p.s) :=
    IsLocalization.Away.algebraMap_isUnit (S := Localization.Away p.s) p.s
  have hs0 : w (algebraMap A p.AwayRing p.s) ≠ 0 := (hu.map w).ne_zero
  refine ⟨x, ⟨fun t ht => ?_, fun h0 => hs0 ?_⟩, fun hs => ?_⟩
  · have hfrac : algebraMap A p.AwayRing t = frac p t * algebraMap A p.AwayRing p.s :=
      (IsLocalization.mk'_spec (Localization.Away p.s) t
        (⟨p.s, Submonoid.mem_powers p.s⟩ : Submonoid.powers p.s)).symm
    rw [hx, hfrac, map_mul]
    exact mul_le_of_le_one_left zero_le
      (hw1 _ (Subring.subset_closure (Or.inr ⟨t, ht, rfl⟩)))
  · rwa [hx, map_zero, map_zero, le_zero_iff] at h0
  · obtain ⟨⟨b, ⟨_, n, rfl⟩⟩, hb⟩ :=
      IsLocalization.surj (Submonoid.powers p.s) (S := Localization.Away p.s) z
    have hbz : z * algebraMap A p.AwayRing (p.s ^ n) = algebraMap A p.AwayRing b := hb
    by_contra hle
    have key : vK x (toK x b) ≤ vK x (toK x (p.s ^ n)) := by
      rw [← psi_comp_algebraMap x p hs, RingHom.comp_apply, RingHom.comp_apply, ← hbz, map_mul,
        map_mul]
      exact mul_le_of_le_one_left zero_le (not_lt.1 hle)
    have hw' := (hx _ _).1 ((vK_toK_le_iff x b (p.s ^ n)).1 key)
    rw [← hbz, map_mul] at hw'
    have hsn : 0 < w (algebraMap A p.AwayRing (p.s ^ n)) := by
      rw [map_pow, map_pow]
      exact pow_pos (pos_iff_ne_zero.2 hs0) n
    exact absurd (le_of_mul_le_mul_right (hw'.trans_eq (one_mul _).symm) hsn) (not_le.2 hwz)

/-- An element of `A⟨T/s⟩` lies in `A⟨T/s⟩⁺` exactly when its value is at most `1` at every point
of `U(T/s)`. -/
theorem RationalPresentation.mem_plusSubring_iff (P : HuberPair A) (p : RationalPresentation A)
    (f : p.CompletedRing) : f ∈ p.plusSubring P ↔ ∀ x ∈ rationalOpen P p.T p.s,
      ∀ (hs : IsUnit (toK x p.s)) (hψ : Continuous (psi x p hs)),
        vK x (psiHat x p hs hψ f) ≤ 1 := by
  refine ⟨fun hf x hx hs hψ => p.vK_psiHat_le_one P hx hs hψ hf, fun h => ?_⟩
  have hle : (UniformSpace.Completion.coeRingHom '' (p.plusAdjoin P : Set p.AwayRing)) ⊆
      ((integralClosure (p.plusAdjoin P) p.AwayRing).toSubring.map
        UniformSpace.Completion.coeRingHom : Subring p.CompletedRing) := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨y, isIntegral_algebraMap (R := p.plusAdjoin P) (x := ⟨y, hy⟩), rfl⟩
  have h0 : (p.plusSubring P : Set p.CompletedRing) ∈ 𝓝 (0 : p.CompletedRing) := by
    have h1 := UniformSpace.Completion.isDenseInducing_coe.closure_image_mem_nhds
      ((p.isOpen_plusAdjoin P).mem_nhds (Subring.zero_mem _))
    exact Filter.mem_of_superset h1 (closure_mono hle)
  have hf : {y : p.CompletedRing | y - f ∈ p.plusSubring P} ∈ 𝓝 f := by
    have h1 := (continuous_sub_right f).tendsto f
    rw [sub_self] at h1
    exact h1 h0
  obtain ⟨_, hzf, ⟨z, rfl⟩⟩ :=
    mem_closure_iff_nhds.1 (UniformSpace.Completion.denseRange_coe f) _ hf
  have hz : IsIntegral (p.plusAdjoin P) z := by
    by_contra hz
    obtain ⟨x, hx, hxz⟩ := p.exists_one_lt_of_not_isIntegral P hz
    have hs := H_isUnit_s_holds x p hx
    have hψ := H_psi_continuous_holds x p hx hs
    have h1 : vK x (psiHat x p hs hψ (z : p.CompletedRing)) ≤ 1 := by
      rw [← sub_add_cancel (z : p.CompletedRing) f, map_add]
      exact ((vK x).map_add _ _).trans (max_le (p.vK_psiHat_le_one P hx hs hψ hzf) (h x hx hs hψ))
    rw [psiHat, UniformSpace.Completion.extensionHom_coe] at h1
    exact absurd h1 (not_le.2 (hxz hs))
  have hz' : (z : p.CompletedRing) ∈ p.plusSubring P :=
    Subring.le_topologicalClosure _ ⟨z, hz, rfl⟩
  have := Subring.sub_mem _ hz' hzf
  rwa [sub_sub_cancel] at this

/-- A section of the structure sheaf of `Spa(A, A⁺)` over `W` lies in `𝒪_X⁺(W)` exactly when
`|f(x)| ≤ 1` at every point `x` of `W`. -/
theorem mem_structurePlusSections_iff (P : HuberPair A) (W : Opens (TopCat.of (Spa P)))
    (f : structureSections P (W : Set (Spa P))) :
    f ∈ structurePlusSections P (W : Set (Spa P)) ↔
      ∀ (x : Spa P) (hx : x ∈ W), stalkRel x (germ W x hx f) (germ W x hx 1) := by
  have key : ∀ (p : RationalPresentation A) (hp : rationalOpen P p.T p.s ⊆ (W : Set (Spa P)))
      (x : Spa P) (hx : x ∈ rationalOpen P p.T p.s) (hs : IsUnit (toK x p.s))
      (hψ : Continuous (psi x p hs)),
      stalkRel x (germ W x (hp hx) f) (germ W x (hp hx) 1) ↔
        vK x (psiHat x p hs hψ (f.1 ⟨p, hp⟩)) ≤ 1 := by
    intro p hp x hx hs hψ
    refine ((road P).stalkRel_iff x W (hp hx) f 1 p hp hx hs hψ).trans ?_
    change _ ≤ vK x (psiHat x p hs hψ 1) ↔ _
    rw [map_one, map_one]
  refine ⟨fun hf x hx => ?_, fun h p => (p.1.mem_plusSubring_iff P _).2 fun x hx hs hψ =>
    (key p.1 p.2 x hx hs hψ).1 (h x (p.2 hx))⟩
  obtain ⟨p, hxp, hp⟩ := H_basis_holds P W.1 W.2 x hx
  have hs := H_isUnit_s_holds x p hxp
  exact (key p hp x hxp hs (H_psi_continuous_holds x p hxp hs)).2
    ((p.mem_plusSubring_iff P _).1 (hf ⟨p, hp⟩) x hxp hs _)

end Spa
