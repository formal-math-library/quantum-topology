import Canon.AlgebraicGeometry.Shimura.Perfectoid.GenericFiber
import Mathlib.Algebra.DualNumber
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Etale.Pi
import Mathlib.RingTheory.Spectrum.Prime.RingHom
import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.RingTheory.WittVector.Complete
import Mathlib.RingTheory.WittVector.Compare

universe u

open CategoryTheory Opposite

open scoped TensorProduct

noncomputable section

namespace AlgebraicGeometry.GenericFiberSanity

/-- `ℤ/(1)` is the zero ring. -/
theorem subsingleton_int_quot_one : Subsingleton (ℤ ⧸ Ideal.span {(1 : ℤ)}) :=
  Ideal.Quotient.subsingleton_iff.mpr Ideal.span_singleton_one

/-- `ℤ → ℤ/(0)` is an isomorphism of rings. -/
theorem isIso_int_quot_zero :
    IsIso (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {(0 : ℤ)}))) := by
  let e : ℤ ≃+* ℤ ⧸ Ideal.span {(0 : ℤ)} := RingEquiv.ofBijective (Ideal.Quotient.mk _)
    ⟨(injective_iff_map_eq_zero _).mpr fun x hx => by
      rwa [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, zero_dvd_iff] at hx,
     Ideal.Quotient.mk_surjective⟩
  exact (inferInstance : IsIso e.toCommRingCatIso.hom)

/-- `ℤ → ℤ[1/1]`, with both rings lifted to universe `u`, is an isomorphism of rings. -/
theorem isIso_int_away_one :
    IsIso (CommRingCat.ofHom ((ULift.ringEquiv.{0, u}.symm.toRingHom.comp
      (algebraMap ℤ (Localization.Away (1 : ℤ)))).comp ULift.ringEquiv.{0, u}.toRingHom)) := by
  have h : Function.Bijective (algebraMap ℤ (Localization.Away (1 : ℤ))) := by
    let e := IsLocalization.atOne ℤ (Localization.Away (1 : ℤ))
    have : ⇑(algebraMap ℤ (Localization.Away (1 : ℤ))) = ⇑e := funext fun r =>
      (e.commutes r).symm
    rw [this]
    exact e.bijective
  let f : ULift.{u} ℤ →+* ULift.{u} (Localization.Away (1 : ℤ)) :=
    (ULift.ringEquiv.symm.toRingHom.comp (algebraMap ℤ (Localization.Away (1 : ℤ)))).comp
      ULift.ringEquiv.toRingHom
  have h' : Function.Bijective f :=
    ULift.ringEquiv.{0, u}.symm.bijective.comp (h.comp ULift.ringEquiv.{0, u}.bijective)
  exact (inferInstance : IsIso (RingEquiv.ofBijective f h').toCommRingCatIso.hom)

/-- `ℤ[1/0]` is the zero ring. -/
theorem subsingleton_int_away_zero : Subsingleton (Localization.Away (0 : ℤ)) :=
  IsLocalization.subsingleton (M := Submonoid.powers (0 : ℤ)) (Submonoid.mem_powers 0)

/-- `R/J → S/JS` is étale when `R → S` is. -/
theorem etale_quotientMap {R S : Type u} [CommRing R] [CommRing S] {f : R →+* S} (hf : f.Etale)
    (J : Ideal R) (I : Ideal S) (h : J ≤ I.comap f) (hI : J.map f = I) :
    (Ideal.quotientMap I f h).Etale := by
  subst hI
  algebraize [f]
  let e : (R ⧸ J) ⊗[R] S ≃+* S ⧸ J.map (algebraMap R S) :=
    ((Algebra.TensorProduct.comm R (R ⧸ J) S).toRingEquiv.trans
      (Algebra.TensorProduct.quotIdealMapEquivTensorQuot S J).symm.toRingEquiv)
  have : Ideal.quotientMap (J.map (algebraMap R S)) (algebraMap R S) h =
      (e : (R ⧸ J) ⊗[R] S →+* _).comp (algebraMap (R ⧸ J) ((R ⧸ J) ⊗[R] S)) := by
    apply Ideal.Quotient.ringHom_ext
    ext r
    apply e.symm.injective
    simp only [RingHom.coe_comp, Function.comp_apply, Ideal.quotientMap_mk, RingHom.coe_coe,
      RingEquiv.symm_apply_apply, e]
    change (Algebra.TensorProduct.comm R (R ⧸ J) S).symm
      (Algebra.TensorProduct.quotIdealMapEquivTensorQuot S J
        (Ideal.Quotient.mk _ (algebraMap R S r))) = _
    rw [Algebra.TensorProduct.quotIdealMapEquivTensorQuot_mk]
    simp only [Algebra.TensorProduct.comm_symm_tmul, Algebra.TensorProduct.algebraMap_apply]
    rw [Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul]
    congr 1
    exact (Algebra.algebraMap_eq_smul_one r).symm
  show (Ideal.quotientMap (J.map (algebraMap R S)) (algebraMap R S) h).Etale
  rw [this]
  have h' : (algebraMap (R ⧸ J) ((R ⧸ J) ⊗[R] S)).Etale :=
    RingHom.etale_algebraMap.mpr inferInstance
  exact RingHom.Etale.respectsIso.1 _ e h'

/-- `x ≡ y mod Iⁿ` in a ring is `x - y ∈ Iⁿ`. -/
theorem smodEq_iff_sub_mem {S : Type*} [CommRing S] (I : Ideal S) (n : ℕ) (x y : S) :
    x ≡ y [SMOD (I ^ n • ⊤ : Submodule S S)] ↔ x - y ∈ I ^ n := by
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]

/-- `a`-adic completeness transported along `S ≃+ T^ι` that matches `aⁿS` with `(bⁿT)^ι`. -/
theorem isAdicComplete_of_addEquiv {S T ι : Type*} [CommRing S] [CommRing T] (a : S) (b : T)
    [hT : IsAdicComplete (Ideal.span {b}) T] (φ : S ≃+ (ι → T))
    (hφ : ∀ (n : ℕ) (x : S), x ∈ Ideal.span {a} ^ n ↔ ∀ i, φ x i ∈ Ideal.span {b} ^ n) :
    IsAdicComplete (Ideal.span {a}) S where
  haus' x hx := φ.injective <| by
    rw [map_zero]
    funext i
    refine hT.haus' (φ x i) fun n => ?_
    rw [smodEq_iff_sub_mem, sub_zero]
    have hxn := (smodEq_iff_sub_mem _ _ _ _).mp (hx n)
    rw [sub_zero] at hxn
    exact (hφ n x).mp hxn i
  prec' f hf := by
    have hf' : ∀ i {k n : ℕ}, k ≤ n →
        φ (f k) i ≡ φ (f n) i [SMOD (Ideal.span {b} ^ k • ⊤ : Submodule T T)] :=
      fun i k n h => by
        rw [smodEq_iff_sub_mem, ← Pi.sub_apply, ← map_sub]
        exact (hφ k _).mp ((smodEq_iff_sub_mem _ _ _ _).mp (hf h)) i
    choose L hL using fun i => hT.prec' _ (hf' i)
    refine ⟨φ.symm L, fun n => ?_⟩
    rw [smodEq_iff_sub_mem, hφ]
    intro i
    rw [map_sub, φ.apply_symm_apply, Pi.sub_apply, ← smodEq_iff_sub_mem]
    exact hL i n

/-- `qⁿ` divides a function exactly when it divides each value. -/
theorem mem_span_natCast_pow_pi {X S : Type*} [CommRing S] (q n : ℕ) (F : X → S) :
    F ∈ Ideal.span {(q : X → S)} ^ n ↔ ∀ x, F x ∈ Ideal.span {(q : S)} ^ n := by
  simp only [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨G, rfl⟩ x
    exact ⟨G x, rfl⟩
  · intro h
    choose G hG using h
    exact ⟨G, funext hG⟩

/-- `qⁿ` divides `a + bε` exactly when it divides `a` and `b`. -/
theorem mem_span_natCast_pow_dualNumber {W : Type*} [CommRing W] (q n : ℕ) (x : DualNumber W) :
    x ∈ Ideal.span {(q : DualNumber W)} ^ n ↔
      x.fst ∈ Ideal.span {(q : W)} ^ n ∧ x.snd ∈ Ideal.span {(q : W)} ^ n := by
  simp only [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  rw [← TrivSqZeroExt.inl_natCast, TrivSqZeroExt.inl_pow]
  constructor
  · rintro ⟨y, rfl⟩
    rw [TrivSqZeroExt.inl_mul_eq_smul]
    exact ⟨⟨y.fst, rfl⟩, ⟨y.snd, rfl⟩⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    refine ⟨TrivSqZeroExt.inl a + TrivSqZeroExt.inr b, ?_⟩
    rw [TrivSqZeroExt.inl_mul_eq_smul]
    ext
    · simp [ha]
    · simp [hb]

/-- `(q²ab + (a s₁ + b r₁)ε) q = r s` when `r₀ = qa` and `s₀ = qb`. -/
theorem dualNumber_mul_eq {W : Type*} [CommRing W] (q : ℕ) (r s : DualNumber W) (a b : W)
    (ha : r.fst = q * a) (hb : s.fst = q * b) :
    (TrivSqZeroExt.inl (q * a * b) + TrivSqZeroExt.inr (a * s.snd + b * r.snd) : DualNumber W) *
      (q : DualNumber W) = r * s := by
  apply TrivSqZeroExt.ext
  · simp [ha, hb]
    ring
  · simp [ha, hb]
    ring

/-- `W[ε] ≅ W × W` as additive groups. -/
def dualAddEquiv (W : Type*) [CommRing W] : DualNumber W ≃+ (Bool → W) where
  toFun x b := cond b x.fst x.snd
  invFun g := (g true, g false)
  left_inv _ := rfl
  right_inv g := funext fun b => by cases b <;> rfl
  map_add' _ _ := funext fun b => by cases b <;> rfl

section Classification

variable {A : Type} [CommRing A] (m : Ideal A) [m.IsMaximal]

local instance : Field (A ⧸ m) := Ideal.Quotient.field m

variable [IsSepClosed (A ⧸ m)] (hm : m * m = ⊥)
variable (B : Type) [CommRing B] [Algebra A B] [Algebra.Etale A B]

/-- The points of the closed fibre of `Spec B → Spec A`. -/
abbrev Pts : Type := PrimeSpectrum (B ⧸ m.map (algebraMap A B))

instance etale_fib : Algebra.Etale (A ⧸ m) (B ⧸ m.map (algebraMap A B)) :=
  RingHom.etale_algebraMap.mp (etale_quotientMap (RingHom.etale_algebraMap.mpr inferInstance)
    m _ Ideal.le_comap_map rfl)

instance finite_pts : Finite (Pts m B) := by
  have := Algebra.FormallyUnramified.finite_of_free (A ⧸ m) (B ⧸ m.map (algebraMap A B))
  have : IsArtinianRing (B ⧸ m.map (algebraMap A B)) := isArtinian_of_tower (A ⧸ m) inferInstance
  infer_instance

/-- `B/mB ≅ (A/m)^{Spec(B/mB)}`. -/
def fibEquiv : (B ⧸ m.map (algebraMap A B)) ≃ₐ[A ⧸ m] (Pts m B → A ⧸ m) :=
  Algebra.FormallyEtale.equivPiOfIsSepClosed (A ⧸ m) (B ⧸ m.map (algebraMap A B))

/-- `A^X → (A/m)^X`. -/
def redPi : (Pts m B → A) →ₐ[A] (Pts m B → A ⧸ m) := AlgHom.compLeft (Ideal.Quotient.mkₐ A m) _

theorem redPi_surjective : Function.Surjective (redPi m B) := fun y =>
  ⟨fun x => (Ideal.Quotient.mk_surjective (y x)).choose,
    funext fun x => (Ideal.Quotient.mk_surjective (y x)).choose_spec⟩

include hm in
theorem isNilpotent_ker_redPi : IsNilpotent (RingHom.ker (redPi m B).toRingHom) := by
  refine ⟨2, le_bot_iff.mp ?_⟩
  rw [pow_two]
  refine Ideal.mul_le.mpr fun r hr s hs => (Ideal.mem_bot).mpr (funext fun x => ?_)
  have hr' : r x ∈ m := Ideal.Quotient.eq_zero_iff_mem.mp (congrFun hr x)
  have hs' : s x ∈ m := Ideal.Quotient.eq_zero_iff_mem.mp (congrFun hs x)
  have := Ideal.mul_mem_mul hr' hs'
  rw [hm] at this
  exact this

include hm in
theorem isNilpotent_ker_mk :
    IsNilpotent (RingHom.ker (Ideal.Quotient.mkₐ A (m.map (algebraMap A B))).toRingHom) := by
  refine ⟨2, ?_⟩
  show RingHom.ker (Ideal.Quotient.mk (m.map (algebraMap A B))) ^ 2 = ⊥
  rw [Ideal.mk_ker, ← Ideal.map_pow, pow_two, hm, Ideal.map_bot]

/-- `B → A^X`, the lift of `B → B/mB ≅ (A/m)^X`. -/
def toPi : B →ₐ[A] (Pts m B → A) :=
  Algebra.FormallySmooth.liftOfSurjective
    (((fibEquiv m B).toAlgHom.restrictScalars A).comp (Ideal.Quotient.mkₐ A _))
    (redPi m B) (redPi_surjective m B) (isNilpotent_ker_redPi m hm B)

/-- `A^X → B`, the lift of `A^X → (A/m)^X ≅ B/mB`. -/
def ofPi : (Pts m B → A) →ₐ[A] B :=
  Algebra.FormallySmooth.liftOfSurjective
    (((fibEquiv m B).symm.toAlgHom.restrictScalars A).comp (redPi m B))
    (Ideal.Quotient.mkₐ A _) (Ideal.Quotient.mkₐ_surjective A _) (isNilpotent_ker_mk m hm B)

theorem redPi_toPi (b : B) :
    redPi m B (toPi m hm B b) = fibEquiv m B (Ideal.Quotient.mkₐ A _ b) :=
  Algebra.FormallySmooth.liftOfSurjective_apply _ _ _ _ b

theorem mk_ofPi (x : Pts m B → A) :
    Ideal.Quotient.mkₐ A _ (ofPi m hm B x) = (fibEquiv m B).symm (redPi m B x) :=
  Algebra.FormallySmooth.liftOfSurjective_apply _ _ _ _ x

/-- `B ≅ A^X`. -/
def piEquiv : B ≃ₐ[A] (Pts m B → A) :=
  AlgEquiv.ofAlgHom (toPi m hm B) (ofPi m hm B)
    (Algebra.FormallyUnramified.ext' (redPi m B).toRingHom
      (isNilpotent_ker_redPi m hm B) _ _ fun x => by
        change redPi m B (toPi m hm B (ofPi m hm B x)) = redPi m B x
        rw [redPi_toPi, mk_ofPi, AlgEquiv.apply_symm_apply])
    (Algebra.FormallyUnramified.ext'
      (Ideal.Quotient.mkₐ A (m.map (algebraMap A B))).toRingHom
      (isNilpotent_ker_mk m hm B) _ _ fun x => by
        change Ideal.Quotient.mkₐ A _ (ofPi m hm B (toPi m hm B x)) = Ideal.Quotient.mkₐ A _ x
        rw [mk_ofPi, redPi_toPi, AlgEquiv.symm_apply_apply])

variable {B} (B' : Type) [CommRing B'] [Algebra A B'] [Algebra.Etale A B']

/-- `B/mB → B'/mB'` induced by `φ : B → B'`. -/
def fibMap (φ : B →ₐ[A] B') :
    (B ⧸ m.map (algebraMap A B)) →ₐ[A ⧸ m] (B' ⧸ m.map (algebraMap A B')) :=
  let ψ := Ideal.quotientMapₐ (m.map (algebraMap A B')) φ
    (Ideal.map_le_iff_le_comap.mp (by
      change Ideal.map (φ : B →+* B') _ ≤ _
      rw [Ideal.map_map, AlgHom.comp_algebraMap]))
  { ψ with
    commutes' := fun r => by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
      exact ψ.commutes a }

/-- Precomposition `A^X → A^{X'}` with `X' → X`. -/
def precompPi (φ : B →ₐ[A] B') : (Pts m B → A) →ₐ[A] (Pts m B' → A) :=
  AlgHom.pi fun s => Pi.evalAlgHom A (fun _ => A) (PrimeSpectrum.comap (fibMap m B' φ : _ →+* _) s)

omit [IsSepClosed (A ⧸ m)] in
theorem redPi_precompPi (φ : B →ₐ[A] B') (F : Pts m B → A) (s : Pts m B') :
    redPi m B' (precompPi m B' φ F) s =
      redPi m B F (PrimeSpectrum.comap (fibMap m B' φ : _ →+* _) s) := rfl

/-- `B ≅ A^X` is natural in `B`. -/
theorem toPi_map (φ : B →ₐ[A] B') (b : B) (s : Pts m B') :
    toPi m hm B' (φ b) s = toPi m hm B b (PrimeSpectrum.comap (fibMap m B' φ : _ →+* _) s) := by
  have key : ∀ b, redPi m B' (toPi m hm B' (φ b)) =
      redPi m B' (precompPi m B' φ (toPi m hm B b)) := fun b => by
    funext s
    rw [redPi_toPi, redPi_precompPi, redPi_toPi]
    have e := (Algebra.FormallyEtale.equivPiOfIsSepClosed_comap (fibMap m B' φ)
      (Ideal.Quotient.mkₐ A (m.map (algebraMap A B)) b) s)
    have e2 : fibMap m B' φ (Ideal.Quotient.mkₐ A (m.map (algebraMap A B)) b) =
      Ideal.Quotient.mkₐ A (m.map (algebraMap A B')) (φ b) := rfl
    rw [e2] at e
    exact e.symm
  have h : (toPi m hm B').comp φ = (precompPi m B' φ).comp (toPi m hm B) :=
    Algebra.FormallyUnramified.ext' (redPi m B').toRingHom (isNilpotent_ker_redPi m hm B') _ _ key
  exact congrFun (AlgHom.congr_fun h b) s

omit [IsSepClosed (A ⧸ m)] [Algebra.Etale A B'] in
include hm in
/-- Every prime of `B` lies over a point of the closed fibre. -/
theorem exists_comap_mk (t : PrimeSpectrum B') :
    ∃ s : Pts m B', PrimeSpectrum.comap (Ideal.Quotient.mk _) s = t := by
  have : t ∈ Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk (m.map (algebraMap A B')))) := by
    rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective, Ideal.mk_ker]
    intro x hx
    have h2 : x * x ∈ m.map (algebraMap A B') * m.map (algebraMap A B') := Ideal.mul_mem_mul hx hx
    rw [← Ideal.map_mul, hm, Ideal.map_bot, Ideal.mem_bot] at h2
    exact t.isPrime.mem_of_pow_mem 2 (by rw [pow_two, h2]; exact Ideal.zero_mem _)
  exact this

end Classification

/-- Reducing `Spec ℤ` modulo the unit `1` gives the empty scheme. -/
theorem reductionMod_one_isEmpty : IsEmpty (Scheme.reductionMod (𝟙 (Spec (.of ℤ))) (1 : ℤ)) := by
  have := subsingleton_int_quot_one
  have : IsEmpty (Spec (.of (ℤ ⧸ Ideal.span {(1 : ℤ)}))) :=
    inferInstanceAs (IsEmpty (PrimeSpectrum _))
  unfold Scheme.reductionMod
  exact ⟨fun x => isEmptyElim ((Limits.pullback.snd (𝟙 (Spec (.of ℤ)))
    (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {(1 : ℤ)}))))).base x)⟩

/-- Reducing `Spec ℤ` modulo `0` gives `Spec ℤ`, the pullback of the identity along itself. -/
theorem reductionMod_zero_iso :
    Nonempty (Scheme.reductionMod (𝟙 (Spec (.of ℤ))) (0 : ℤ) ≅
      Limits.pullback (𝟙 (Spec (.of ℤ))) (𝟙 (Spec (.of ℤ)))) := by
  have := isIso_int_quot_zero
  unfold Scheme.reductionMod
  exact ⟨asIso (Limits.pullback.fst _ _) ≪≫ (asIso (Limits.pullback.fst _ _)).symm⟩

/-- `(Spec ℤ)/2 = Spec(ℤ/2)`, the fibre at the prime `2`. -/
theorem reductionMod_two_iso :
    Nonempty (Scheme.reductionMod (𝟙 (Spec (.of ℤ))) (2 : ℤ) ≅
      Spec (.of (ℤ ⧸ Ideal.span {(2 : ℤ)}))) := by
  unfold Scheme.reductionMod
  exact ⟨asIso (Limits.pullback.snd _ _)⟩

/-- `Y[1/0]` is empty for every `Y`: `ℤ[1/0] = 0`. -/
theorem awayBaseChange_zero_isEmpty (Y : Scheme.{u}) : IsEmpty (Y.awayBaseChange 0) := by
  have := subsingleton_int_away_zero
  have : IsEmpty (Spec (.of (ULift.{u} (Localization.Away (0 : ℤ))))) :=
    inferInstanceAs (IsEmpty (PrimeSpectrum _))
  unfold Scheme.awayBaseChange
  exact ⟨fun x => isEmptyElim ((Limits.pullback.snd (specULiftZIsTerminal.from Y)
    (Spec.map (CommRingCat.ofHom ((ULift.ringEquiv.symm.toRingHom.comp
      (algebraMap ℤ (Localization.Away (0 : ℤ)))).comp ULift.ringEquiv.toRingHom)))).base x)⟩

/-- `Y[1/1] = Y`, the pullback of the identity of `Y` along itself. -/
theorem awayBaseChange_one_iso (Y : Scheme.{u}) :
    Nonempty (Y.awayBaseChange 1 ≅ Limits.pullback (𝟙 Y) (𝟙 Y)) := by
  have := isIso_int_away_one.{u}
  unfold Scheme.awayBaseChange
  exact ⟨asIso (Limits.pullback.fst _ _) ≪≫ (asIso (Limits.pullback.fst _ _)).symm⟩

/-- `(Spec ℤ)[1/2] = Spec ℤ[1/2]`. -/
theorem awayBaseChange_specZ_two :
    Nonempty ((Spec (.of ℤ)).awayBaseChange 2 ≅ Spec (.of (Localization.Away (2 : ℤ)))) := by
  have : IsIso (specULiftZIsTerminal.{0}.from (Spec (.of ℤ))) :=
    Limits.isIso_of_isTerminal specZIsTerminal specULiftZIsTerminal _
  unfold Scheme.awayBaseChange
  exact ⟨asIso (Limits.pullback.snd _ _) ≪≫ (Scheme.Spec.mapIso
    (ULift.ringEquiv.{0, 0} (R := Localization.Away (2 : ℤ))).toCommRingCatIso.op).symm⟩

section Comparison

variable {p : ℕ} [Fact p.Prime] {Kp : Type} [Group Kp] {R : Action CommRingCat.{0} Kp}
  [IsAdicComplete (Ideal.span {(p : R.V)}) R.V]

/-- `Kp` acts trivially on every `V ∈ U_s̄,ét`: each `g ∈ Kp` acts on the lift `B̃` by a map
that reduces to the identity of `B = 𝒪(V)`. -/
theorem red_smul (C : EquivariantGenericFiberComparison p R)
    (V : (Spec (.of (R.V ⧸ Ideal.span {(p : R.V)}))).AffineEtale) (g : Kp)
    (x : (C.lift.obj V).unop.right.V) :
    C.red V (((C.lift.obj V).unop.right.ρ g).hom x) = C.red V x := by
  rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, C.ker_red]
  exact C.smul_sub_mem V g x

/-- The special fibre of the lift `Ṽ` is `V`: `B̃/pB̃ ≅ B`. -/
theorem nonempty_specialFiber_equiv (C : EquivariantGenericFiberComparison p R)
    (V : (Spec (.of (R.V ⧸ Ideal.span {(p : R.V)}))).AffineEtale) :
    Nonempty ((C.lift.obj V).unop.right.V ⧸ Ideal.span {(p : (C.lift.obj V).unop.right.V)} ≃+*
      (unop V.toComma.left : CommRingCat.{0})) := by
  rw [← C.ker_red V]
  exact ⟨RingHom.quotientKerEquivOfSurjective (C.red_surjective V)⟩

/-- Degenerate case: if some `g ∈ Kp` acts non-trivially on `U_s = Spec(R/p)`, there is no
comparison datum. -/
theorem isEmpty_of_not_smul_sub_mem (h : ∃ (g : Kp) (x : R.V),
    (R.ρ g).hom x - x ∉ Ideal.span {(p : R.V)}) :
    IsEmpty (EquivariantGenericFiberComparison p R) := by
  obtain ⟨g, x, hx⟩ := h
  exact ⟨fun C => hx (C.smul_sub_mem_base g x)⟩

/-- Degenerate case: if `p = 0` in `R`, the reduction `B̃ → B` is an isomorphism, so the lift of
`V = Spec B` is `B` itself. -/
theorem bijective_red_of_natCast_eq_zero (hp : (p : R.V) = 0)
    (C : EquivariantGenericFiberComparison p R)
    (V : (Spec (.of (R.V ⧸ Ideal.span {(p : R.V)}))).AffineEtale) :
    Function.Bijective (C.red V) := by
  refine ⟨(RingHom.injective_iff_ker_eq_bot _).mpr ?_, C.red_surjective V⟩
  rw [C.ker_red V, Ideal.span_singleton_eq_bot]
  exact (map_natCast (C.lift.obj V).unop.hom.hom.hom p).symm.trans
    ((congrArg _ hp).trans (map_zero _))

/-- The lift is the source's formal lift, not an uncompleted one: `B̃_V` is `p`-adically complete,
so `p` lies in its Jacobson radical. (`B̃ × B̃[1/p]`, an uncompleted étale lift, fails this.) -/
theorem natCast_mem_jacobson_bot (C : EquivariantGenericFiberComparison p R)
    (V : (Spec (.of (R.V ⧸ Ideal.span {(p : R.V)}))).AffineEtale) :
    (p : (C.lift.obj V).unop.right.V) ∈ (⊥ : Ideal (C.lift.obj V).unop.right.V).jacobson :=
  @IsAdicComplete.le_jacobson_bot _ _ (Ideal.span {(p : (C.lift.obj V).unop.right.V)})
    (C.isAdicComplete V) _ (Ideal.subset_span rfl)

end Comparison

/-- `𝔽₂ = ℤ/2` with the trivial action of the trivial group. -/
abbrev f2Trivial : Action CommRingCat.{0} PUnit.{1} := Action.trivial PUnit.{1} (.of (ZMod 2))

/-- `𝔽₂` is `2`-adically complete: `(2) = 0` in `𝔽₂`. -/
instance isAdicComplete_f2Trivial :
    IsAdicComplete (Ideal.span {((2 : ℕ) : f2Trivial.V)}) f2Trivial.V := by
  rw [show Ideal.span {((2 : ℕ) : f2Trivial.V)} = ⊥ from Ideal.span_singleton_eq_bot.mpr rfl]
  infer_instance

/-- `ℤ/2 ⟶ (ℤ/2)/(2)` is bijective: `2 = 0` in `ℤ/2`. -/
theorem bijective_f2_quot_two :
    Function.Bijective (Ideal.Quotient.mk (Ideal.span {((2 : ℕ) : ZMod 2)})) := by
  have h : ((2 : ℕ) : ZMod 2) = 0 := rfl
  refine ⟨(injective_iff_map_eq_zero _).mpr fun x hx => ?_, Ideal.Quotient.mk_surjective⟩
  rwa [Ideal.Quotient.eq_zero_iff_mem, h, Ideal.mem_span_singleton, zero_dvd_iff] at hx

/-- The structure map `𝔽₂/(2) → B` of an étale `Spec B → Spec(𝔽₂/(2))`. -/
def f2StructureMap
    (V : (Spec (.of (f2Trivial.V ⧸ Ideal.span {((2 : ℕ) : f2Trivial.V)}))).AffineEtale) :
    CommRingCat.of (f2Trivial.V ⧸ Ideal.span {((2 : ℕ) : f2Trivial.V)}) ⟶ unop V.left :=
  Spec.preimage V.hom

/-- The lift `V ↦ B`, with the trivial action, over `𝔽₂ → 𝔽₂/(2) → B`. -/
def f2LiftObj
    (V : (Spec (.of (f2Trivial.V ⧸ Ideal.span {((2 : ℕ) : f2Trivial.V)}))).AffineEtale) :
    Under f2Trivial :=
  Under.mk (Y := Action.trivial PUnit.{1} (unop V.left))
    { hom := CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {((2 : ℕ) : f2Trivial.V)})) ≫
        f2StructureMap V
      comm := fun _ => by
        change 𝟙 _ ≫ _ = _ ≫ 𝟙 _
        rw [Category.id_comp, Category.comp_id] }

/-- `f : V ⟶ W` in the affine étale site commutes with the structure maps. -/
theorem f2StructureMap_comp
    {V W : (Spec (.of (f2Trivial.V ⧸ Ideal.span {((2 : ℕ) : f2Trivial.V)}))).AffineEtale}
    (f : V ⟶ W) : f2StructureMap W ≫ f.left.unop = f2StructureMap V := by
  apply Spec.map_injective
  rw [Spec.map_comp]
  simp only [f2StructureMap, Spec.map_preimage]
  exact f.w

/-- The lift functor `V ↦ B` of the degenerate model. -/
def f2Lift : (Spec (.of (f2Trivial.V ⧸ Ideal.span {((2 : ℕ) : f2Trivial.V)}))).AffineEtale ⥤
    (Under f2Trivial)ᵒᵖ where
  obj V := op (f2LiftObj V)
  map {V W} f := (Under.homMk (U := f2LiftObj W) (V := f2LiftObj V)
    { hom := f.left.unop
      comm := fun _ => (Category.id_comp _).trans (Category.comp_id _).symm }
    (by
      ext1
      change (_ ≫ f2StructureMap W) ≫ f.left.unop = _ ≫ f2StructureMap V
      exact (Category.assoc _ _ _).trans
        (congrArg (CommRingCat.ofHom
          (Ideal.Quotient.mk (Ideal.span {((2 : ℕ) : f2Trivial.V)})) ≫ ·)
          (f2StructureMap_comp f)))).op
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `2 = 0` in every `B` of the affine étale site of `Spec(𝔽₂/(2))`. -/
theorem f2_two_eq_zero
    (V : (Spec (.of (f2Trivial.V ⧸ Ideal.span {((2 : ℕ) : f2Trivial.V)}))).AffineEtale) :
    ((2 : ℕ) : (unop V.left : CommRingCat.{0})) = 0 := by
  rw [← map_natCast ((f2StructureMap V).hom.comp
    (Ideal.Quotient.mk (Ideal.span {((2 : ℕ) : f2Trivial.V)}))) 2]
  exact (congrArg _ (show ((2 : ℕ) : ZMod 2) = 0 from rfl)).trans (map_zero _)

/-- DEGENERATE witness of `EquivariantGenericFiberComparison`: `R = 𝔽₂` with the trivial action
of the trivial group and `p = 2`, so that `p = 0` in `R`, `R/p = R`, and `V = Spec B` lifts to
`B` itself with the identity reduction. The generic fibre is empty. -/
def degenerateComparison : EquivariantGenericFiberComparison 2 f2Trivial where
  smul_sub_mem_base _ x := by
    rw [show (f2Trivial.ρ _).hom x = x from rfl, sub_self]
    exact Ideal.zero_mem _
  lift := f2Lift
  isAdicComplete V := by
    show IsAdicComplete (Ideal.span {((2 : ℕ) : (unop V.left : CommRingCat.{0}))})
      (unop V.left : CommRingCat.{0})
    rw [Ideal.span_singleton_eq_bot.mpr (f2_two_eq_zero V)]
    infer_instance
  etale_quotientMap V n := by
    have hV : Etale (Spec.map (f2StructureMap V)) := by
      rw [f2StructureMap, Spec.map_preimage]
      exact V.prop
    have hf : (f2Lift.obj V).unop.hom.hom.hom.Etale :=
      RingHom.Etale.stableUnderComposition _ _
        (RingHom.Etale.of_bijective bijective_f2_quot_two) (HasRingHomProperty.Spec_iff.mp hV)
    exact etale_quotientMap hf _ _ _
      (by rw [Ideal.map_pow, Ideal.map_span, Set.image_singleton, map_natCast])
  red _ := RingHom.id _
  red_surjective _ := Function.surjective_id
  ker_red V :=
    ((RingHom.injective_iff_ker_eq_bot _).mp Function.injective_id).trans
      (Ideal.span_singleton_eq_bot.mpr (f2_two_eq_zero V)).symm
  red_over V := by
    conv_lhs => rw [← Spec.map_preimage V.hom]
    rw [← Spec.map_comp]
    rfl
  red_map _ _ := rfl
  lift_cover _ _ h := h
  smul_sub_mem V _ x := by
    rw [show ((f2Lift.obj V).unop.right.ρ _).hom x = x from rfl, sub_self]
    exact Ideal.zero_mem _

section Model

variable (p : ℕ) [Fact p.Prime]

/-- `𝔽̄_p`. -/
abbrev Fbar : Type := AlgebraicClosure (ZMod p)

/-- `W(𝔽̄_p)`. -/
abbrev Wbar : Type := WittVector p (Fbar p)

/-- `1 + pℤ_p`, the kernel of `ℤ_p^× → 𝔽_p^×`. -/
abbrev principalUnits : Subgroup ℤ_[p]ˣ :=
  (Units.map (PadicInt.toZMod : ℤ_[p] →+* ZMod p).toMonoidHom).ker

/-- `ℤ_p = W(𝔽_p) → W(𝔽̄_p)`. -/
def padicToWitt : ℤ_[p] →+* Wbar p :=
  (WittVector.map (algebraMap (ZMod p) (Fbar p))).comp (WittVector.equiv p).symm.toRingHom

/-- `a + bε ↦ a + cbε`. -/
def scaleEps (c : Wbar p) : DualNumber (Wbar p) →ₐ[Wbar p] DualNumber (Wbar p) :=
  TrivSqZeroExt.map (c • LinearMap.id)

theorem scaleEps_fst (c : Wbar p) (x : DualNumber (Wbar p)) : (scaleEps p c x).fst = x.fst :=
  TrivSqZeroExt.fst_map _ _

theorem scaleEps_snd (c : Wbar p) (x : DualNumber (Wbar p)) :
    (scaleEps p c x).snd = c * x.snd :=
  TrivSqZeroExt.snd_map _ _

/-- `u ∈ 1 + pℤ_p` acts on `W(𝔽̄_p)[ε]` by `ε ↦ uε`. -/
def dualRho : principalUnits p →* End (CommRingCat.of (DualNumber (Wbar p))) where
  toFun g := CommRingCat.ofHom (scaleEps p (padicToWitt p ((g : ℤ_[p]ˣ) : ℤ_[p]))).toRingHom
  map_one' := CommRingCat.hom_ext <| RingHom.ext fun x => by
    show scaleEps p (padicToWitt p ((1 : principalUnits p) : ℤ_[p]ˣ)) x = x
    ext <;> simp [scaleEps_fst, scaleEps_snd]
  map_mul' g h := CommRingCat.hom_ext <| RingHom.ext fun x => by
    show scaleEps p (padicToWitt p ((g * h : principalUnits p) : ℤ_[p]ˣ)) x =
      scaleEps p (padicToWitt p (g : ℤ_[p]ˣ)) (scaleEps p (padicToWitt p (h : ℤ_[p]ˣ)) x)
    ext <;> simp [scaleEps_fst, scaleEps_snd, mul_assoc]

theorem scaleEps_sub_eq (c d : Wbar p) (hd : c - 1 = p * d) (x : DualNumber (Wbar p)) :
    TrivSqZeroExt.inr (d * x.snd) * (p : DualNumber (Wbar p)) = scaleEps p c x - x := by
  apply TrivSqZeroExt.ext
  · simp [scaleEps_fst]
  · simp [scaleEps_snd]
    linear_combination (-TrivSqZeroExt.snd x) * hd

/-- `R = W(𝔽̄_p)[ε]/(ε²)` with `1 + pℤ_p` acting by `ε ↦ uε`. -/
def dualRing : Action CommRingCat.{0} (principalUnits p) :=
  { V := CommRingCat.of (DualNumber (Wbar p)), ρ := dualRho p }

instance isAdicComplete_dualRing :
    IsAdicComplete (Ideal.span {(p : (dualRing p).V)}) (dualRing p).V :=
  isAdicComplete_of_addEquiv (p : DualNumber (Wbar p)) (p : Wbar p) (dualAddEquiv _) fun n x => by
    rw [mem_span_natCast_pow_dualNumber, Bool.forall_bool]
    exact and_comm

/-- `W(𝔽̄_p)[ε] → 𝔽̄_p`, `a + bε ↦ a mod p`. -/
def resid : (dualRing p).V →+* Fbar p :=
  WittVector.constantCoeff.comp (TrivSqZeroExt.fstHom (Wbar p) (Wbar p) (Wbar p)).toRingHom

/-- `R/p = 𝔽̄_p[ε]/(ε²)`. -/
abbrev Ared : Type := (dualRing p).V ⧸ Ideal.span {(p : (dualRing p).V)}

/-- `R/p → 𝔽̄_p`. -/
def residA : Ared p →+* Fbar p :=
  Ideal.Quotient.lift _ (resid p) fun a ha => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    rw [map_mul, map_natCast, CharP.cast_eq_zero, mul_zero]

theorem residA_surjective : Function.Surjective (residA p) := fun a =>
  ⟨Ideal.Quotient.mk _ (TrivSqZeroExt.inl (WittVector.teichmuller p a)),
    WittVector.teichmuller_coeff_zero p a⟩

/-- The maximal ideal `(ε)` of `R/p`. -/
abbrev mA : Ideal (Ared p) := RingHom.ker (residA p)

instance : (mA p).IsMaximal := RingHom.ker_isMaximal_of_surjective _ (residA_surjective p)

instance : Field (Ared p ⧸ mA p) := Ideal.Quotient.field _

instance : IsSepClosed (Ared p ⧸ mA p) := by
  haveI := IsAlgClosed.of_ringEquiv (Fbar p) (Ared p ⧸ mA p)
    (RingHom.quotientKerEquivOfSurjective (residA_surjective p)).symm
  infer_instance

theorem exists_fst_eq_of_mem_mA (x : DualNumber (Wbar p))
    (hx : Ideal.Quotient.mk (Ideal.span {(p : (dualRing p).V)}) x ∈ mA p) :
    ∃ a, x.fst = p * a := by
  have h : x.fst ∈ RingHom.ker (WittVector.constantCoeff : Wbar p →+* Fbar p) := hx
  rw [WittVector.ker_constantCoeff, Ideal.mem_span_singleton'] at h
  obtain ⟨a, ha⟩ := h
  exact ⟨a, by rw [← ha, mul_comm]⟩

theorem mA_mul_self : mA p * mA p = ⊥ := by
  refine le_bot_iff.mp (Ideal.mul_le.mpr fun r hr s hs => ?_)
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective s
  obtain ⟨a, ha⟩ := exists_fst_eq_of_mem_mA p r hr
  obtain ⟨b, hb⟩ := exists_fst_eq_of_mem_mA p s hs
  rw [Ideal.mem_bot, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton']
  refine ⟨TrivSqZeroExt.inl (p * a * b) +
    TrivSqZeroExt.inr (a * TrivSqZeroExt.snd s + b * TrivSqZeroExt.snd r), ?_⟩
  exact dualNumber_mul_eq p r s a b ha hb

variable {p}

/-- The structure map `R/p → B` of an étale `V = Spec B → Spec(R/p)`. -/
def toB (V : (Spec (.of (Ared p))).AffineEtale) : Ared p →+* (unop V.left : CommRingCat.{0}) :=
  (Spec.preimage V.hom).hom

/-- `B` as an `R/p`-algebra. -/
@[instance_reducible]
def algB (V : (Spec (.of (Ared p))).AffineEtale) :
    Algebra (Ared p) (unop V.left : CommRingCat.{0}) :=
  (toB V).toAlgebra

theorem etale_toB (V : (Spec (.of (Ared p))).AffineEtale) : (toB V).Etale := by
  have hV : Etale (Spec.map (Spec.preimage V.hom)) := by
    rw [Spec.map_preimage]
    exact V.prop
  exact HasRingHomProperty.Spec_iff.mp hV

theorem algebraEtale_algB (V : (Spec (.of (Ared p))).AffineEtale) :
    letI := algB V
    Algebra.Etale (Ared p) (unop V.left : CommRingCat.{0}) :=
  letI := algB V
  RingHom.etale_algebraMap.mp (etale_toB V)

theorem toB_comp {V W : (Spec (.of (Ared p))).AffineEtale} (f : V ⟶ W) :
    f.left.unop.hom.comp (toB W) = toB V := by
  have h : Spec.preimage W.hom ≫ f.left.unop = Spec.preimage V.hom := by
    apply Spec.map_injective
    rw [Spec.map_comp]
    simp only [Spec.map_preimage]
    exact f.w
  simp only [toB]
  rw [← h, CommRingCat.hom_comp]

/-- The points `X_V = Spec(B/εB)` of the closed fibre of `V`. -/
abbrev ptsV (V : (Spec (.of (Ared p))).AffineEtale) : Type :=
  PrimeSpectrum ((unop V.left : CommRingCat.{0}) ⧸ (mA p).map (toB V))

instance (V : (Spec (.of (Ared p))).AffineEtale) : Finite (ptsV V) :=
  letI := algB V
  haveI := algebraEtale_algB V
  finite_pts (mA p) (unop V.left : CommRingCat.{0})

/-- `B ≅ (R/p)^{X_V}`. -/
def piEquivV (V : (Spec (.of (Ared p))).AffineEtale) :
    (unop V.left : CommRingCat.{0}) ≃+* (ptsV V → Ared p) :=
  letI := algB V
  haveI := algebraEtale_algB V
  (piEquiv (mA p) (mA_mul_self p) (unop V.left : CommRingCat.{0})).toRingEquiv

theorem piEquivV_symm_const (V : (Spec (.of (Ared p))).AffineEtale) (a : Ared p) :
    (piEquivV V).symm (fun _ => a) = toB V a :=
  letI := algB V
  haveI := algebraEtale_algB V
  (piEquiv (mA p) (mA_mul_self p) (unop V.left : CommRingCat.{0})).symm.commutes a

/-- `B_W/εB_W → B_V/εB_V` for `f : V ⟶ W`. -/
def fibMapV {V W : (Spec (.of (Ared p))).AffineEtale} (f : V ⟶ W) :
    (unop W.left : CommRingCat.{0}) ⧸ (mA p).map (toB W) →+*
      (unop V.left : CommRingCat.{0}) ⧸ (mA p).map (toB V) :=
  Ideal.quotientMap _ f.left.unop.hom (Ideal.map_le_iff_le_comap.mp (by
    rw [Ideal.map_map, toB_comp]))

/-- `X_V → X_W` for `f : V ⟶ W`. -/
def ptsMap {V W : (Spec (.of (Ared p))).AffineEtale} (f : V ⟶ W) : ptsV V → ptsV W :=
  PrimeSpectrum.comap (fibMapV f)

theorem piEquivV_map {V W : (Spec (.of (Ared p))).AffineEtale} (f : V ⟶ W)
    (b : (unop W.left : CommRingCat.{0})) (s : ptsV V) :
    piEquivV V (f.left.unop.hom b) s = piEquivV W b (ptsMap f s) := by
  letI := algB V
  letI := algB W
  haveI := algebraEtale_algB V
  haveI := algebraEtale_algB W
  let φ : (unop W.left : CommRingCat.{0}) →ₐ[Ared p] (unop V.left : CommRingCat.{0}) :=
    { f.left.unop.hom with commutes' := fun a => RingHom.congr_fun (toB_comp f) a }
  exact toPi_map (mA p) (mA_mul_self p) (unop V.left : CommRingCat.{0}) φ b s

theorem ptsMap_id (V : (Spec (.of (Ared p))).AffineEtale) (s : ptsV V) : ptsMap (𝟙 V) s = s := by
  ext x
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
  rfl

theorem ptsMap_comp {U V W : (Spec (.of (Ared p))).AffineEtale} (f : U ⟶ V) (g : V ⟶ W)
    (s : ptsV U) : ptsMap (f ≫ g) s = ptsMap g (ptsMap f s) := by
  ext x
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
  rfl

theorem dualRing_rho_apply (g : principalUnits p) (x : (dualRing p).V) :
    ((dualRing p).ρ g).hom x = scaleEps p (padicToWitt p ((g : ℤ_[p]ˣ) : ℤ_[p])) x := rfl

/-- `B̃ = R^X` with `1 + pℤ_p` acting diagonally. -/
def liftAct (X : Type) : Action CommRingCat.{0} (principalUnits p) where
  V := CommRingCat.of (X → (dualRing p).V)
  ρ :=
    { toFun g := CommRingCat.ofHom (RingHom.pi fun x => ((dualRing p).ρ g).hom.comp
        (Pi.evalRingHom _ x))
      map_one' := CommRingCat.hom_ext <| RingHom.ext fun F => funext fun x => by
        change ((dualRing p).ρ 1).hom (F x) = F x
        rw [map_one]
        rfl
      map_mul' g h := CommRingCat.hom_ext <| RingHom.ext fun F => funext fun x => by
        change ((dualRing p).ρ (g * h)).hom (F x) =
          ((dualRing p).ρ g).hom (((dualRing p).ρ h).hom (F x))
        rw [map_mul]
        rfl }

/-- The lift `Ṽ = Spf R^{X_V}` of `V`, under `R` by the constants. -/
def liftObj (V : (Spec (.of (Ared p))).AffineEtale) : Under (dualRing p) :=
  Under.mk (Y := liftAct (ptsV V))
    { hom := CommRingCat.ofHom (algebraMap (dualRing p).V (ptsV V → (dualRing p).V))
      comm := fun _ => rfl }

/-- Precomposition with `X_V → X_W`. -/
def precompV {V W : (Spec (.of (Ared p))).AffineEtale} (f : V ⟶ W) :
    (ptsV W → (dualRing p).V) →+* (ptsV V → (dualRing p).V) :=
  RingHom.pi fun s => Pi.evalRingHom _ (ptsMap f s)

/-- The lift of `f : V ⟶ W`. -/
def liftMap {V W : (Spec (.of (Ared p))).AffineEtale} (f : V ⟶ W) : liftObj W ⟶ liftObj V :=
  Under.homMk (U := liftObj W) (V := liftObj V)
    { hom := CommRingCat.ofHom (precompV f)
      comm := fun _ => rfl }
    (by
      ext1
      rfl)

/-- The lift functor `V ↦ R^{X_V}`. -/
def liftFunctor : (Spec (.of (Ared p))).AffineEtale ⥤ (Under (dualRing p))ᵒᵖ where
  obj V := op (liftObj V)
  map f := (liftMap f).op
  map_id V := by
    apply Quiver.Hom.unop_inj
    ext F
    funext s
    change F (ptsMap (𝟙 V) s) = F s
    rw [ptsMap_id]
  map_comp f g := by
    apply Quiver.Hom.unop_inj
    ext F
    funext s
    change F (ptsMap (f ≫ g) s) = F (ptsMap g (ptsMap f s))
    rw [ptsMap_comp]

/-- The reduction `R^{X_V} → (R/p)^{X_V} ≅ B`. -/
def redV (V : (Spec (.of (Ared p))).AffineEtale) :
    (ptsV V → (dualRing p).V) →+* (unop V.left : CommRingCat.{0}) :=
  (piEquivV V).symm.toRingHom.comp (RingHom.pi fun s => (Ideal.Quotient.mk _).comp
    (Pi.evalRingHom _ s))

theorem piEquivV_redV (V : (Spec (.of (Ared p))).AffineEtale) (F : ptsV V → (dualRing p).V) :
    piEquivV V (redV V F) = fun s => Ideal.Quotient.mk _ (F s) :=
  (piEquivV V).apply_symm_apply _

/-- `u - 1 ∈ pℤ_p` for `u ∈ 1 + pℤ_p`, pushed to `W(𝔽̄_p)`. -/
theorem exists_padicToWitt_sub_one (g : principalUnits p) :
    ∃ d, padicToWitt p ((g : ℤ_[p]ˣ) : ℤ_[p]) - 1 = p * d := by
  have hg : PadicInt.toZMod ((g : ℤ_[p]ˣ) : ℤ_[p]) = 1 :=
    congrArg Units.val (MonoidHom.mem_ker.mp g.2)
  have hmem : ((g : ℤ_[p]ˣ) : ℤ_[p]) - 1 ∈ RingHom.ker (PadicInt.toZMod : ℤ_[p] →+* ZMod p) := by
    rw [RingHom.mem_ker, map_sub, hg, map_one, sub_self]
  rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton'] at hmem
  obtain ⟨e, he⟩ := hmem
  exact ⟨padicToWitt p e, by rw [← map_one (padicToWitt p), ← map_sub, ← he, map_mul, map_natCast,
    mul_comm]⟩

/-- `u·x - x ∈ pR`. -/
theorem scaleEps_sub_mem (g : principalUnits p) (x : (dualRing p).V) :
    ((dualRing p).ρ g).hom x - x ∈ Ideal.span {(p : (dualRing p).V)} := by
  obtain ⟨d, hd⟩ := exists_padicToWitt_sub_one g
  rw [Ideal.mem_span_singleton']
  exact ⟨_, scaleEps_sub_eq p _ d hd x⟩

theorem redV_surjective (V : (Spec (.of (Ared p))).AffineEtale) :
    Function.Surjective (redV V) := by
  intro b
  obtain ⟨F, hF⟩ : ∃ F : ptsV V → (dualRing p).V,
      (fun s => Ideal.Quotient.mk _ (F s)) = piEquivV V b :=
    ⟨fun s => (Ideal.Quotient.mk_surjective (piEquivV V b s)).choose,
      funext fun s => (Ideal.Quotient.mk_surjective (piEquivV V b s)).choose_spec⟩
  exact ⟨F, (piEquivV V).injective ((piEquivV_redV V F).trans hF)⟩

theorem ker_redV (V : (Spec (.of (Ared p))).AffineEtale) :
    RingHom.ker (redV V) = Ideal.span {(p : ptsV V → (dualRing p).V)} := by
  ext F
  have h1 := mem_span_natCast_pow_pi (X := ptsV V) (S := (dualRing p).V) p 1 F
  rw [pow_one, pow_one] at h1
  rw [RingHom.mem_ker, ← (piEquivV V).injective.eq_iff, map_zero, piEquivV_redV, h1, funext_iff]
  simp only [Pi.zero_apply, Ideal.Quotient.eq_zero_iff_mem]

theorem redV_precompV {V W : (Spec (.of (Ared p))).AffineEtale} (f : V ⟶ W)
    (F : ptsV W → (dualRing p).V) : redV V (precompV f F) = f.left.unop.hom (redV W F) := by
  apply (piEquivV V).injective
  funext s
  rw [piEquivV_map, piEquivV_redV, piEquivV_redV]
  rfl

theorem redV_algebraMap (V : (Spec (.of (Ared p))).AffineEtale) :
    (redV V).comp (algebraMap (dualRing p).V (ptsV V → (dualRing p).V)) =
      (Spec.preimage V.hom).hom.comp (Ideal.Quotient.mk _) := by
  ext r
  show (piEquivV V).symm (fun _ => Ideal.Quotient.mk _ r) = toB V (Ideal.Quotient.mk _ r)
  exact piEquivV_symm_const V _

theorem liftCover {ι : Type} {V : (Spec (.of (Ared p))).AffineEtale}
    (W : ι → (Spec (.of (Ared p))).AffineEtale) (f : ∀ i, W i ⟶ V)
    (h : ∀ x : PrimeSpectrum (unop V.left : CommRingCat.{0}),
      ∃ i y, PrimeSpectrum.comap (f i).left.unop.hom y = x)
    (P : PrimeSpectrum (ptsV V → (dualRing p).V)) :
    ∃ i y, PrimeSpectrum.comap (precompV (f i)) y = P := by
  obtain ⟨⟨s, Q⟩, rfl⟩ :=
    (PrimeSpectrum.sigmaToPi_bijective (fun _ : ptsV V => ((dualRing p).V : Type))).2 P
  obtain ⟨i, t, ht⟩ := h (PrimeSpectrum.comap (Ideal.Quotient.mk _) s)
  letI := algB (W i)
  obtain ⟨s', rfl⟩ := exists_comap_mk (mA p) (mA_mul_self p) _ t
  have hs : ptsMap (f i) s' = s := by
    apply PrimeSpectrum.comap_injective_of_surjective _ Ideal.Quotient.mk_surjective
    rw [← ht, ptsMap, ← PrimeSpectrum.comap_comp_apply, ← PrimeSpectrum.comap_comp_apply]
    rfl
  subst hs
  exact ⟨i, PrimeSpectrum.sigmaToPi _ ⟨s', Q⟩, by ext1; rfl⟩

variable (p) in
/-- MODEL of `EquivariantGenericFiberComparison` (Caraiani–Scholze, pp. 85–86): `R = W(𝔽̄_p)[ε]`,
`p`-adically complete, with `Kp = 1 + pℤ_p` acting by `ε ↦ uε` (trivial modulo `p`, not the
identity); `V = Spec B ↦ R^{X_V}` with the diagonal action, `X_V` the points of `Spec(B/εB)`. -/
def dualComparison : EquivariantGenericFiberComparison p (dualRing p) where
  smul_sub_mem_base := scaleEps_sub_mem
  lift := liftFunctor
  isAdicComplete V :=
    isAdicComplete_of_addEquiv (p : ptsV V → (dualRing p).V) (p : (dualRing p).V)
      (AddEquiv.refl _) fun n F => mem_span_natCast_pow_pi p n F
  etale_quotientMap V n :=
    etale_quotientMap ((RingHom.etale_algebraMap (R := (dualRing p).V)
      (S := ptsV V → (dualRing p).V)).mpr inferInstance) _ _ _
      (by rw [Ideal.map_pow, Ideal.map_span, Set.image_singleton, map_natCast]; rfl)
  red := redV
  red_surjective := redV_surjective
  ker_red := ker_redV
  red_over V := by
    conv_lhs => rw [← Spec.map_preimage V.hom]
    rw [← Spec.map_comp]
    congr 1
    ext1
    exact (redV_algebraMap V).symm
  red_map f F := redV_precompV f F
  lift_cover W f h := liftCover W f h
  smul_sub_mem V g F := by
    choose G hG using fun s => Ideal.mem_span_singleton'.mp (scaleEps_sub_mem g (F s))
    exact Ideal.mem_span_singleton'.mpr ⟨G, funext hG⟩

/-- The action of `1 + 2ℤ₂` on `W(𝔽̄₂)[ε]` is not the identity: `-1` sends `ε` to `-ε`. -/
theorem dualRing_two_rho_ne :
    ∃ (g : principalUnits 2) (x : (dualRing 2).V), ((dualRing 2).ρ g).hom x ≠ x := by
  refine ⟨⟨-1, MonoidHom.mem_ker.mpr (Units.ext (by simp))⟩,
    TrivSqZeroExt.inr 1, fun h => ?_⟩
  have h2 : (scaleEps 2 (padicToWitt 2 ((-1 : ℤ_[2]ˣ) : ℤ_[2])) (TrivSqZeroExt.inr 1)).snd =
      (TrivSqZeroExt.inr (1 : Wbar 2) : DualNumber (Wbar 2)).snd :=
    congrArg TrivSqZeroExt.snd h
  simp only [scaleEps_snd, TrivSqZeroExt.snd_inr, mul_one, Units.val_neg, Units.val_one,
    map_neg, map_one] at h2
  have h3 : ((2 : ℕ) : Wbar 2) = 0 := by
    have h4 := neg_eq_iff_add_eq_zero.mp h2
    rw [one_add_one_eq_two] at h4
    exact_mod_cast h4
  exact one_ne_zero (WittVector.eq_zero_of_p_mul_eq_zero (1 : Wbar 2) (by rw [one_mul]; exact h3))

/-- The model at `p = 2`. -/
def dualComparisonTwo : EquivariantGenericFiberComparison 2 (dualRing 2) := dualComparison 2

end Model

end AlgebraicGeometry.GenericFiberSanity
