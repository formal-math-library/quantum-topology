import Canon.AlgebraicGeometry.Adic.LocusQuotient

/-!
# Orbits and translates in the quotient of a locus

An automorphism of the pair carries presentations to presentations and their completed rings
semilinearly to each other, and two points have one image when an iterate of it joins them.
-/

noncomputable section

open CategoryTheory Opposite TopologicalSpace Topology StalkValuation

universe u v

section Valued

variable {R : Type*} [Ring R] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] [Valued R Γ₀]

/-- Near an element of nonzero value the value is constant. -/
theorem Valued.eventually_value_eq {a : R} (h : Valued.v a ≠ 0) :
    ∀ᶠ z in 𝓝 a, Valued.v z = Valued.v a := by
  have hr : Valued.v.restrict a ≠ 0 := by simpa [Valuation.restrict_eq_zero_iff] using h
  filter_upwards [(Valued.isOpen_sphere R hr).mem_nhds (show a ∈ {x | _} from rfl)] with z hz
  exact le_antisymm ((Valuation.restrict_le_iff _).1 hz.le)
    ((Valuation.restrict_le_iff _).1 hz.ge)

/-- Near an element of value zero the value lies below any nonzero value. -/
theorem Valued.eventually_value_lt {a b : R} (h : Valued.v a = 0) (hb : Valued.v b ≠ 0) :
    ∀ᶠ z in 𝓝 a, Valued.v z < Valued.v b := by
  have ha : Valued.v.restrict a < Valued.v.restrict b :=
    (Valuation.restrict_lt_iff _).2 (h ▸ zero_lt_iff.2 hb)
  filter_upwards [(Valued.isOpen_ball R (Valued.v.restrict b)).mem_nhds ha] with z hz
  exact (Valuation.restrict_lt_iff _).1 hz

end Valued

/-- Two continuous maps to valued fields that give equivalent valuations on a dense subring give
equivalent valuations. -/
theorem Valued.le_iff_of_denseRange {C B K₁ K₂ : Type*} [CommRing C] [CommRing B]
    [TopologicalSpace B] [Field K₁] [Field K₂] {Γ₁ Γ₂ : Type*}
    [LinearOrderedCommGroupWithZero Γ₁] [LinearOrderedCommGroupWithZero Γ₂] [Valued K₁ Γ₁]
    [Valued K₂ Γ₂] {j : C →+* B} (hj : DenseRange j) {h₁ : B →+* K₁} {h₂ : B →+* K₂}
    (c₁ : Continuous h₁) (c₂ : Continuous h₂)
    (h : ∀ a b : C, Valued.v (h₁ (j a)) ≤ Valued.v (h₁ (j b)) ↔
      Valued.v (h₂ (j a)) ≤ Valued.v (h₂ (j b))) (a b : B) :
    Valued.v (h₁ a) ≤ Valued.v (h₁ b) ↔ Valued.v (h₂ a) ≤ Valued.v (h₂ b) := by
  have heq : ∀ c d : C, Valued.v (h₁ (j c)) = Valued.v (h₁ (j d)) ↔
      Valued.v (h₂ (j c)) = Valued.v (h₂ (j d)) := fun c d => by
    rw [le_antisymm_iff, le_antisymm_iff, h c d, h d c]
  have hzero : ∀ c, Valued.v (h₁ (j c)) = 0 ↔ Valued.v (h₂ (j c)) = 0 := fun c => by
    simpa using heq c 0
  have key : ∀ y : B, ∃ c : C, Valued.v (h₁ (j c)) = Valued.v (h₁ y) ∧
      Valued.v (h₂ (j c)) = Valued.v (h₂ y) := by
    intro y
    have hne₁ : Valued.v (h₁ y) = 0 → Valued.v (h₂ y) = 0 := by
      intro h0
      by_contra h2
      have hN := (c₂.tendsto y).eventually (Valued.eventually_value_eq h2)
      obtain ⟨c, hc⟩ := hj.exists_mem_open isOpen_interior ⟨y, mem_interior_iff_mem_nhds.2 hN⟩
      have hc' : Valued.v (h₂ (j c)) = Valued.v (h₂ y) := (interior_subset hc :)
      have hc0 : Valued.v (h₁ (j c)) ≠ 0 := fun e => h2 (hc' ▸ (hzero c).1 e)
      obtain ⟨d, hd⟩ := hj.exists_mem_open isOpen_interior ⟨y, mem_interior_iff_mem_nhds.2
        (hN.and ((c₁.tendsto y).eventually (Valued.eventually_value_lt h0 hc0)))⟩
      obtain ⟨hd₂, hd₁⟩ := (interior_subset hd :)
      exact hd₁.ne ((heq d c).2 (hd₂.trans hc'.symm))
    have hne₂ : Valued.v (h₂ y) = 0 → Valued.v (h₁ y) = 0 := by
      intro h0
      by_contra h2
      have hN := (c₁.tendsto y).eventually (Valued.eventually_value_eq h2)
      obtain ⟨c, hc⟩ := hj.exists_mem_open isOpen_interior ⟨y, mem_interior_iff_mem_nhds.2 hN⟩
      have hc' : Valued.v (h₁ (j c)) = Valued.v (h₁ y) := (interior_subset hc :)
      have hc0 : Valued.v (h₂ (j c)) ≠ 0 := fun e => h2 (hc' ▸ (hzero c).2 e)
      obtain ⟨d, hd⟩ := hj.exists_mem_open isOpen_interior ⟨y, mem_interior_iff_mem_nhds.2
        (hN.and ((c₂.tendsto y).eventually (Valued.eventually_value_lt h0 hc0)))⟩
      obtain ⟨hd₁, hd₂⟩ := (interior_subset hd :)
      exact hd₂.ne ((heq d c).1 (hd₁.trans hc'.symm))
    by_cases h0 : Valued.v (h₁ y) = 0
    · exact ⟨0, by simp [h0], by simp [hne₁ h0]⟩
    · obtain ⟨c, hc⟩ := hj.exists_mem_open isOpen_interior ⟨y, mem_interior_iff_mem_nhds.2
        (((c₁.tendsto y).eventually (Valued.eventually_value_eq h0)).and
          ((c₂.tendsto y).eventually (Valued.eventually_value_eq (mt hne₂ h0))))⟩
      exact ⟨c, (interior_subset hc :)⟩
  obtain ⟨c, hc₁, hc₂⟩ := key a
  obtain ⟨d, hd₁, hd₂⟩ := key b
  rw [← hc₁, ← hc₂, ← hd₁, ← hd₂]
  exact h c d

namespace Spa.LocusAutomorphism

variable {A : Type u} [CommRing A] [TopologicalSpace A] {P : HuberPair A} {u : A}
  (g : LocusAutomorphism P u)

open Classical in
/-- The presentation `(Φ(T), Φ(s))`. -/
def translate (p : RationalPresentation A) : RationalPresentation A where
  T := p.T.image g.toRingEquiv
  s := g.toRingEquiv p.s
  isOpen_span := by
    rw [Finset.coe_image, show (g.toRingEquiv : A → A) '' (p.T : Set A) =
      (g.toRingEquiv : A →+* A) '' (p.T : Set A) from rfl, ← Ideal.map_span,
      Ideal.map_comap_of_equiv]
    exact p.isOpen_span.preimage g.continuous_symm

/-- `U(Φ(T)/Φ(s))` is the preimage of `U(T/s)`. -/
theorem rationalOpen_translate (p : RationalPresentation A) :
    rationalOpen P (g.translate p).T (g.translate p).s =
      g.pullback ⁻¹' rationalOpen P p.T p.s := by
  ext x
  simp only [rationalOpen, translate, Finset.forall_mem_image, Set.mem_preimage, Set.mem_ofPred_eq]
  refine and_congr Iff.rfl (not_congr ?_)
  show _ ↔ x.1.vle (g.toRingEquiv p.s) (g.toRingEquiv 0)
  rw [map_zero]

/-- `Φ(s)` is a unit of `A(Φ(T)/Φ(s))`. -/
theorem isUnit_translate (p : RationalPresentation A) :
    IsUnit ((algebraMap A (g.translate p).AwayRing).comp (g.toRingEquiv : A →+* A) p.s) :=
  IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (g.translate p).s)
    (g.translate p).s

/-- `Φ` extended to `A(T/s) → A(Φ(T)/Φ(s))`. -/
def translateLift (p : RationalPresentation A) : p.AwayRing →+* (g.translate p).AwayRing :=
  IsLocalization.Away.lift (S := Localization.Away p.s) p.s (g.isUnit_translate p)

/-- `translateLift` is `Φ`-semilinear. -/
theorem translateLift_algebraMap (p : RationalPresentation A) (a : A) :
    g.translateLift p (algebraMap A p.AwayRing a) =
      algebraMap A (g.translate p).AwayRing (g.toRingEquiv a) :=
  IsLocalization.Away.lift_eq (S := Localization.Away p.s) p.s (g.isUnit_translate p) a

/-- `translateLift` is continuous. -/
theorem continuous_translateLift (p : RationalPresentation A) :
    Continuous (g.translateLift p) := by
  classical
  obtain ⟨hna, hcont, hpb⟩ := H_topology_mem_holds (g.translate p)
  refine H_continuous_of_lift_holds p (g.translate p).AwayRing hna _ ?_ fun t ht => ?_
  · convert hcont.comp g.continuous_toRingEquiv using 1
    exact funext (g.translateLift_algebraMap p)
  · have h : g.translateLift p (frac p t) = frac (g.translate p) (g.toRingEquiv t) := by
      change IsLocalization.lift (S := Localization.Away p.s) _
        (IsLocalization.mk' (Localization.Away p.s) t
          (⟨p.s, Submonoid.mem_powers p.s⟩ : Submonoid.powers p.s)) = _
      rw [IsLocalization.lift_mk'_spec]
      exact (IsLocalization.mk'_spec' (Localization.Away (g.translate p).s) (g.toRingEquiv t)
        (⟨(g.translate p).s, Submonoid.mem_powers _⟩ :
          Submonoid.powers (g.translate p).s)).symm
    rw [h]
    exact hpb _ (Finset.mem_image_of_mem _ ht)

/-- The completed semilinear map `A⟨T/s⟩ → A⟨Φ(T)/Φ(s)⟩`. -/
def translateMap (p : RationalPresentation A) :
    p.CompletedRing →+* (g.translate p).CompletedRing :=
  UniformSpace.Completion.extensionHom
    (UniformSpace.Completion.coeRingHom.comp (g.translateLift p))
    ((UniformSpace.Completion.continuous_coe _).comp (g.continuous_translateLift p))

/-- `translateMap` is continuous. -/
theorem continuous_translateMap (p : RationalPresentation A) : Continuous (g.translateMap p) :=
  UniformSpace.Completion.continuous_extension

/-- `translateMap` on `A(T/s)`. -/
theorem translateMap_coe (p : RationalPresentation A) (a : p.AwayRing) :
    g.translateMap p (a : p.CompletedRing) =
      ((g.translateLift p a : (g.translate p).AwayRing) : (g.translate p).CompletedRing) :=
  UniformSpace.Completion.extensionHom_coe _ _ a

/-- `translateMap` is `Φ`-semilinear. -/
theorem translateMap_comp (p : RationalPresentation A) :
    (g.translateMap p).comp p.toCompletedRing =
      (g.translate p).toCompletedRing.comp (g.toRingEquiv : A →+* A) := by
  ext a
  refine (g.translateMap_coe p (algebraMap A p.AwayRing a)).trans ?_
  exact congrArg (fun z : (g.translate p).AwayRing => (z : (g.translate p).CompletedRing))
    (g.translateLift_algebraMap p a)

/-- A translate of an adapted presentation is adapted. -/
theorem isAdapted_translate {p : RationalPresentation A} (hp : p.IsAdapted u) :
    (g.translate p).IsAdapted u := by
  have h := hp.map (g.translateLift p)
  rw [g.translateLift_algebraMap] at h
  obtain ⟨k, hk⟩ := g.radical_eq.le (Ideal.le_radical (Ideal.mem_span_singleton_self _))
  obtain ⟨e, he⟩ := Ideal.mem_span_singleton'.1 hk
  refine isUnit_of_mul_isUnit_right (x := algebraMap A (g.translate p).AwayRing e) ?_
  rw [← map_mul, he, map_pow]
  exact h.pow k

/-- The preimage of a set of orbits is stable under `φ`. -/
theorem pullback_mem_preimage {W : Set g.OrbitSpace} (y : {x : Spa P // ¬ x.1.vle u 0}) :
    g.pullback y.1 ∈ g.preimage W ↔ g.proj y ∈ W := by
  have e : g.proj (g.homeomorph y) = g.proj y :=
    Quotient.sound ⟨⟨_, Subgroup.mem_zpowers _⟩, rfl⟩
  constructor
  · rintro ⟨z, hz, hzy⟩
    have : z = g.homeomorph y := Subtype.ext hzy
    subst this
    exact e ▸ hz
  · exact fun h => ⟨g.homeomorph y, show g.proj _ ∈ W from e.symm ▸ h, rfl⟩

/-- A translate of a presentation inside the preimage of `W` lies inside it. -/
def translateIndex {W : Set g.OrbitSpace} (p : g.Index W) : g.Index W :=
  ⟨g.translate p.1, g.isAdapted_translate p.2.1, fun x hx => by
    rw [g.rationalOpen_translate] at hx
    obtain ⟨z, hz, hzx⟩ := p.2.2 hx
    have hx0 : ¬ x.1.vle u 0 := fun h0 => z.2 <| by
      rw [hzx]
      refine not_not.1 fun h1 => ?_
      have h2 : ¬ x.1.vle (g.toRingEquiv u) 0 := by
        intro h3; apply h1
        show x.1.vle (g.toRingEquiv u) (g.toRingEquiv 0)
        rwa [map_zero]
      exact not_vle_zero_of_mem_radical
        (g.radical_eq.le (Ideal.le_radical (Ideal.mem_span_singleton_self _))) h2 h0
    exact ⟨⟨x, hx0⟩, (g.pullback_mem_preimage ⟨x, hx0⟩).1 ⟨z, hz, hzx⟩, rfl⟩⟩

/-- The `j`-th iterate of `φ` pulls back along the `j`-th iterate of `Φ`. -/
theorem vle_homeomorph_pow (j : ℕ) (y : {x : Spa P // ¬ x.1.vle u 0}) (a b : A) :
    (((g.homeomorph.toEquiv : Equiv.Perm {x : Spa P // ¬ x.1.vle u 0}) ^ j) y).1.1.vle a b ↔
      y.1.1.vle (g.toRingEquiv^[j] a) (g.toRingEquiv^[j] b) := by
  induction j generalizing a b with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, Function.iterate_succ_apply, Function.iterate_succ_apply,
      ← ih]
    exact Iff.rfl

/-- Two points of the locus have one image iff an iterate of `Φ` carries one to the other. -/
theorem proj_eq_proj_iff (y z : {x : Spa P // ¬ x.1.vle u 0}) :
    g.proj y = g.proj z ↔ ∃ n : ℕ,
      (∀ a b, z.1.1.vle a b ↔ y.1.1.vle (g.toRingEquiv^[n] a) (g.toRingEquiv^[n] b)) ∨
      (∀ a b, y.1.1.vle a b ↔ z.1.1.vle (g.toRingEquiv^[n] a) (g.toRingEquiv^[n] b)) := by
  let e : Equiv.Perm {x : Spa P // ¬ x.1.vle u 0} := g.homeomorph.toEquiv
  have hext : ∀ v w : {x : Spa P // ¬ x.1.vle u 0}, (∀ a b, v.1.1.vle a b ↔ w.1.1.vle a b) →
      v = w := fun v w h =>
    Subtype.ext (Subtype.ext (ValuativeRel.ext (funext₂ fun a b => propext (h a b))))
  constructor
  · intro h
    obtain ⟨⟨σ, hσ⟩, hy⟩ := Quotient.exact h
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hσ
    have hy' : (e ^ k) z = y := hy
    obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
    · refine ⟨n, Or.inr fun a b => ?_⟩
      rw [← hy', zpow_natCast]
      exact g.vle_homeomorph_pow n z a b
    · refine ⟨n, Or.inl fun a b => ?_⟩
      have hz : (e ^ n) y = z := by
        rw [← hy', ← Equiv.Perm.mul_apply, ← zpow_natCast, ← zpow_add, add_neg_cancel, zpow_zero,
          Equiv.Perm.one_apply]
      rw [← hz]
      exact g.vle_homeomorph_pow n y a b
  · rintro ⟨n, h | h⟩
    · have hz : z = (e ^ n) y := hext _ _ fun a b => (h a b).trans (g.vle_homeomorph_pow n y a b).symm
      rw [hz]
      refine Eq.symm ?_
      exact Quotient.sound ⟨⟨e ^ (n : ℤ), n, rfl⟩, by rw [← zpow_natCast]; rfl⟩
    · have hy : y = (e ^ n) z := hext _ _ fun a b => (h a b).trans (g.vle_homeomorph_pow n z a b).symm
      rw [hy]
      exact Quotient.sound ⟨⟨e ^ (n : ℤ), n, rfl⟩, by rw [← zpow_natCast]; rfl⟩

/-- `Φ⁻¹(Φ(s))` is a unit of `A(T/s)`. -/
theorem isUnit_translateBack (p : RationalPresentation A) :
    IsUnit ((algebraMap A p.AwayRing).comp (g.toRingEquiv.symm : A →+* A) (g.translate p).s) := by
  show IsUnit (algebraMap A p.AwayRing (g.toRingEquiv.symm (g.toRingEquiv p.s)))
  rw [RingEquiv.symm_apply_apply]
  exact IsLocalization.Away.algebraMap_isUnit (S := Localization.Away p.s) p.s

/-- `Φ⁻¹` extended to `A(Φ(T)/Φ(s)) → A(T/s)`. -/
def translateBack (p : RationalPresentation A) : (g.translate p).AwayRing →+* p.AwayRing :=
  IsLocalization.Away.lift (S := Localization.Away (g.translate p).s) (g.translate p).s
    (g.isUnit_translateBack p)

/-- `translateBack` is `Φ⁻¹`-semilinear. -/
theorem translateBack_algebraMap (p : RationalPresentation A) (a : A) :
    g.translateBack p (algebraMap A (g.translate p).AwayRing a) =
      algebraMap A p.AwayRing (g.toRingEquiv.symm a) :=
  IsLocalization.Away.lift_eq (S := Localization.Away (g.translate p).s) (g.translate p).s
    (g.isUnit_translateBack p) a

/-- `translateBack` is continuous. -/
theorem continuous_translateBack (p : RationalPresentation A) :
    Continuous (g.translateBack p) := by
  classical
  obtain ⟨hna, hcont, hpb⟩ := H_topology_mem_holds p
  refine H_continuous_of_lift_holds (g.translate p) p.AwayRing hna _ ?_ fun t ht => ?_
  · convert hcont.comp g.continuous_symm using 1
    exact funext (g.translateBack_algebraMap p)
  · obtain ⟨t₀, ht₀, rfl⟩ := Finset.mem_image.1 ht
    have h : g.translateBack p (frac (g.translate p) (g.toRingEquiv t₀)) = frac p t₀ := by
      change IsLocalization.lift (S := Localization.Away (g.translate p).s) _
        (IsLocalization.mk' (Localization.Away (g.translate p).s) (g.toRingEquiv t₀)
          (⟨(g.translate p).s, Submonoid.mem_powers _⟩ : Submonoid.powers (g.translate p).s)) = _
      rw [IsLocalization.lift_mk'_spec]
      show algebraMap A p.AwayRing (g.toRingEquiv.symm (g.toRingEquiv t₀)) =
        algebraMap A p.AwayRing (g.toRingEquiv.symm (g.toRingEquiv p.s)) * frac p t₀
      rw [RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply]
      exact (IsLocalization.mk'_spec' (Localization.Away p.s) t₀
        (⟨p.s, Submonoid.mem_powers _⟩ : Submonoid.powers p.s)).symm
    rw [h]
    exact hpb _ ht₀

end Spa.LocusAutomorphism
