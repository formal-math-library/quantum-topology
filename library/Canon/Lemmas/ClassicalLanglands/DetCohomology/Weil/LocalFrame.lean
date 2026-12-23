import Canon.Lemmas.ClassicalLanglands.DetCohomology.Weil.CokernelFrame
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.LocalProperties.Projective
import Mathlib.RingTheory.Localization.Free
import Mathlib.RingTheory.QuasiFinite.Basic

/-!
# Frames of the cokernels near a point of the base

When the cokernel of a map of line bundles on a chart is finite over the base, it is projective
there, so are the functions on the divisor, and near every prime of the base there are a frame of
the bundle and a generator of the cokernel up to a function not in the prime, with a basis of the
functions on the divisor up to the same function.

## Main statements

* `DetCohomology.Weil.exists_nearBasis`.
* `DetCohomology.Weil.TripleHom.finite_quotient`, `DetCohomology.Weil.TripleHom.projective_quotient`.
* `DetCohomology.Weil.TripleHom.exists_nearFrame`.
-/

open Module Polynomial

universe u

namespace DetCohomology.Weil

/-- A basis up to a scalar: maps to and from a free module whose composites are that scalar. -/
structure NearBasis {R : Type u} [CommRing R] (g : R) (B : Type u) [AddCommGroup B] [Module R B]
    (d : ℕ) where
  /-- The combination of the vectors. -/
  vec : (Fin d → R) →ₗ[R] B
  /-- The coordinates, times the scalar. -/
  coord : B →ₗ[R] Fin d → R
  coord_vec : ∀ c, coord (vec c) = g • c
  vec_coord : ∀ x, vec (coord x) = g • x

/-- Near every prime a finite projective module has a basis up to a scalar. -/
theorem exists_nearBasis {R : Type u} [CommRing R] (B : Type u) [AddCommGroup B] [Module R B]
    [Module.Finite R B] [Module.Projective R B] (𝔭 : Ideal R) [𝔭.IsPrime] :
    ∃ g ∉ 𝔭, ∃ d, Nonempty (NearBasis g B d) := by
  classical
  let Rp := Localization.AtPrime 𝔭
  let f := LocalizedModule.mkLinearMap 𝔭.primeCompl B
  have : Module.Finite Rp (LocalizedModule 𝔭.primeCompl B) :=
    Module.Finite.of_isLocalizedModule 𝔭.primeCompl (Rₚ := Rp) f
  have : Module.Projective Rp (LocalizedModule 𝔭.primeCompl B) :=
    Module.projective_of_isLocalizedModule 𝔭.primeCompl f
  have : Module.Free Rp (LocalizedModule 𝔭.primeCompl B) := Module.free_of_flat_of_isLocalRing
  have : Module.FinitePresentation R B := Module.finitePresentation_of_projective R B
  let b := Module.finBasis Rp (LocalizedModule 𝔭.primeCompl B)
  obtain ⟨g, hg, b', -⟩ :=
    Module.FinitePresentation.exists_basis_localizedModule_powers 𝔭.primeCompl f Rp b
  let Rg := Localization (.powers g)
  let fg := LocalizedModule.mkLinearMap (.powers g) B
  choose xk hxk using fun i ↦ IsLocalizedModule.surj (.powers g) fg (b' i)
  let vec : (Fin (Module.finrank Rp (LocalizedModule 𝔭.primeCompl B)) → R) →ₗ[R] B :=
    Fintype.linearCombination R fun i ↦ (xk i).1
  have hu : ∀ i, IsUnit (algebraMap R Rg ((xk i).2 : R)) := fun i ↦
    IsLocalization.map_units Rg (xk i).2
  let b'' : Basis _ Rg (LocalizedModule.Away g B) := b'.unitsSMul fun i ↦ (hu i).unit
  have hb'' : ∀ i, b'' i = fg (xk i).1 := fun i ↦ by
    rw [Basis.unitsSMul_apply, ← hxk i, Units.smul_def, IsUnit.unit_spec, algebraMap_smul]
    rfl
  have hfg : ∀ c, fg (vec c) = ∑ i, algebraMap R Rg (c i) • b'' i := fun c ↦ by
    simp [vec, Fintype.linearCombination_apply, hb'']
  have hsurj : ∀ x : B, ∃ n : ℕ, g ^ n • x ∈ LinearMap.range vec := by
    intro x
    choose c hc using fun i ↦ IsLocalization.surj (Submonoid.powers g) (b''.repr (fg x) i)
    let s : Submonoid.powers g := ∏ i, (c i).2
    let a := fun i ↦ (∏ j ∈ Finset.univ.erase i, ((c j).2 : R)) * (c i).1
    have h : fg ((s : R) • x) = fg (vec a) := by
      rw [hfg, map_smul]
      conv_lhs => rw [← b''.sum_repr (fg x)]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← algebraMap_smul Rg (s : R), smul_smul]
      congr 1
      rw [map_mul, ← hc i, show (s : R) = (∏ j ∈ Finset.univ.erase i, ((c j).2 : R)) * (c i).2 by
        rw [Submonoid.coe_finsetProd, Finset.prod_erase_mul _ _ (Finset.mem_univ i)], map_mul]
      ring
    obtain ⟨⟨_, m, rfl⟩, hm⟩ := (IsLocalizedModule.eq_iff_exists (.powers g) fg).1 h
    obtain ⟨n, hn⟩ := s.2
    refine ⟨m + n, g ^ m • a, ?_⟩
    rw [map_smul, pow_add, mul_smul, show g ^ n = (s : R) from hn]
    exact hm.symm
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := R) (M := B)
  choose n hn using hsurj
  let m := S.sup n
  have hrange : ∀ x : B, g ^ m • x ∈ LinearMap.range vec := by
    intro x
    have hx : x ∈ Submodule.span R (S : Set B) := hS ▸ Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem x hx =>
      rw [show g ^ m = g ^ (m - n x) * g ^ n x by
        rw [← pow_add, Nat.sub_add_cancel (Finset.le_sup (f := n) hx)], mul_smul]
      exact Submodule.smul_mem _ _ (hn x)
    | zero => simp
    | add x y _ _ hx hy => rw [smul_add]; exact add_mem hx hy
    | smul r x _ hx => rw [smul_comm]; exact Submodule.smul_mem _ r hx
  obtain ⟨θ, hθ⟩ := Module.projective_lifting_property vec.rangeRestrict
    ((g ^ m • LinearMap.id (R := R) (M := B)).codRestrict (LinearMap.range vec) hrange)
    vec.surjective_rangeRestrict
  have hθ' : ∀ x, vec (θ x) = g ^ m • x := fun x ↦
    congrArg Subtype.val (LinearMap.congr_fun hθ x)
  have hker : ∀ c, vec c = 0 → ∀ i, ∃ k : ℕ, g ^ k * c i = 0 := by
    intro c hc i
    have h0 : (∑ j, algebraMap R Rg (c j) • b'' j) = 0 := by rw [← hfg, hc, map_zero]
    obtain ⟨⟨_, k, rfl⟩, hk⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers g) Rg _).1
      (Fintype.linearIndependent_iff.1 b''.linearIndependent _ h0 i)
    exact ⟨k, hk⟩
  choose k hk using fun j ↦ hker (θ (vec (Pi.single j 1)) - g ^ m • Pi.single j 1)
    (by rw [map_sub, hθ', map_smul, sub_self])
  let K := Finset.univ.sup fun ji : Fin (Module.finrank Rp (LocalizedModule 𝔭.primeCompl B)) ×
    Fin (Module.finrank Rp (LocalizedModule 𝔭.primeCompl B)) ↦ k ji.1 ji.2
  refine ⟨g ^ (K + m), fun h ↦ hg (Ideal.IsPrime.mem_of_pow_mem ‹_› _ h), _,
    ⟨⟨vec, g ^ K • θ, fun c ↦ ?_, fun x ↦ by
      rw [LinearMap.smul_apply, map_smul, hθ', smul_smul, ← pow_add]⟩⟩⟩
  suffices (g ^ K • θ).comp vec = g ^ (K + m) • LinearMap.id from LinearMap.congr_fun this c
  refine (Pi.basisFun R _).ext fun j ↦ funext fun i ↦ ?_
  simp only [Pi.basisFun_apply, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply,
    Pi.smul_apply, smul_eq_mul]
  have := hk j i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, sub_eq_zero] at this
  have hle : k j i ≤ K :=
    Finset.le_sup (f := fun ji : Fin _ × Fin _ ↦ k ji.1 ji.2) (Finset.mem_univ (j, i))
  rw [← Nat.sub_add_cancel hle, pow_add, mul_assoc, this, pow_add, pow_add]
  ring

variable {R P : Type u} [CommRing R] [CommRing P] [Algebra R P] {r : ℕ} {S : Setting P r}
  {T T' : Triple S} (σ : TripleHom T T') {A : Subalgebra R P}
  {SE : Submodule A S.E.carrier} {SY : Submodule A T.Y.carrier} {SY' : Submodule A T'.Y.carrier}

namespace TripleHom

theorem ideal_mul_mem_of_apply (K' : TripleCover T' SE SY') {w : T.Y.carrier} (hw : w ∈ SY)
    (m : Fin K'.coverE.size) (h : σ.Y w ∈ SY') :
    K'.coverE.f m * ⟨K'.ψ m (σ.Y w), K'.ψ_mem m _ h⟩ ∈ σ.ideal SY SY' := by
  intro y hy
  refine ⟨(K'.ψ m y * K'.coverE.f m) • w, Cover.smul_mem_of_mem
    (mul_mem (K'.ψ_mem m y hy) (K'.coverE.f m).2) hw, ?_⟩
  rw [map_smul, mul_smul, K'.smul_eqY, MulMemClass.coe_mul, mul_comm, mul_smul, K'.smul_eqY,
    smul_comm]

variable {u : Pˣ}

theorem exists_monic_smul_mem (hu : (u : P) ∈ A)
    [Module.Finite R (CokernelFrame.cokernel σ.Y SY SY')] :
    ∃ q : R[X], q.Monic ∧ ∀ y ∈ SY', ∃ w ∈ SY, σ.Y w = aeval (u : P) q • y := by
  obtain ⟨q, hq, hq0⟩ := LinearMap.exists_monic_and_aeval_eq_zero
    (R := R) (M := CokernelFrame.cokernel σ.Y SY SY')
    (Algebra.lsmul R R (CokernelFrame.cokernel σ.Y SY SY') (⟨u, hu⟩ : A))
  refine ⟨q, hq, fun y hy ↦ ?_⟩
  have h := LinearMap.congr_fun hq0 (Submodule.Quotient.mk ⟨y, hy⟩)
  rw [aeval_algHom_apply, Algebra.lsmul_coe, LinearMap.zero_apply] at h
  simp only [] at h
  rw [← Submodule.Quotient.mk_smul,
    Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.mem_map] at h
  obtain ⟨w, hw, e⟩ := h
  refine ⟨w, hw, e.trans ?_⟩
  have hc : ((aeval (⟨u, hu⟩ : A) q : A) : P) = aeval (u : P) q :=
    (aeval_algHom_apply A.val _ q).symm
  rw [← hc]
  rfl

/-- A finite cokernel of a map of line bundles on a chart is projective over the base. -/
theorem projective_cokernel [Module.Free R P] (C : Chart R u) (hC : C.ring = A)
    (K : TripleCover T SE SY) (K' : TripleCover T' SE SY') (hσ : Function.Injective σ.Y)
    (hmap : ∀ y ∈ SY, σ.Y y ∈ SY') [Module.Finite R (CokernelFrame.cokernel σ.Y SY SY')] :
    Module.Projective R (CokernelFrame.cokernel σ.Y SY SY') := by
  obtain ⟨q, hq, hqy⟩ := σ.exists_monic_smul_mem (hC ▸ C.coe_mem : (u : P) ∈ A) (SY := SY)
    (SY' := SY')
  obtain ⟨D, hD, hD'⟩ := C.exists_retraction_mul hq
  obtain ⟨Tr, hT, hT'⟩ := K.coverY.exists_extend (ρ := D) (hC ▸ hD) (aeval (u : P) q)
    fun p hp ↦ hD' p (hC.symm ▸ hp)
  choose w hw hwe using fun y : SY'.restrictScalars R ↦ hqy y.1 y.2
  let W : SY'.restrictScalars R →ₗ[R] T.Y.carrier :=
    { toFun := w
      map_add' := fun y z ↦ hσ (by simp [hwe, smul_add])
      map_smul' := fun c y ↦ hσ (by simp [hwe, LinearMap.map_smul_of_tower, smul_comm c]) }
  let ret : SY'.restrictScalars R →ₗ[R] SY'.restrictScalars R := LinearMap.id -
    ((σ.Y.restrictScalars R).comp (Tr.comp W)).codRestrict _ fun y ↦ hmap _ (hT _)
  let π : (SY'.restrictScalars R) →ₗ[R] CokernelFrame.cokernel σ.Y SY SY' :=
    { toFun := fun x ↦ Submodule.Quotient.mk (⟨x.1, x.2⟩ : SY')
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hker : ∀ x : SY'.restrictScalars R, π x = 0 → ret x = 0 := by
    intro x hx
    obtain ⟨v, hv, e⟩ := (Submodule.Quotient.mk_eq_zero _).1 hx
    refine Subtype.ext ?_
    show (x : T'.Y.carrier) - σ.Y (Tr (w x)) = 0
    have hwv : w x = aeval (u : P) q • v := hσ <| by
      rw [hwe, map_smul]; exact congrArg _ (show σ.Y v = x.1 from e).symm
    rw [hwv, hT' v hv, show σ.Y v = x.1 from e, sub_self]
  have hπ : Function.Surjective π := fun x ↦ by
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact ⟨⟨y.1, y.2⟩, rfl⟩
  have := K'.coverY.projective_carrier C hC
  refine Module.Projective.of_split
    ((LinearMap.ker π).liftQ ret (fun x hx ↦ hker x hx) ∘ₗ
      (π.quotKerEquivOfSurjective hπ).symm.toLinearMap) π (LinearMap.ext fun x ↦ ?_)
  obtain ⟨y, rfl⟩ := hπ x
  have h2 : (π.quotKerEquivOfSurjective hπ).symm (π y) = Submodule.Quotient.mk y := by
    rw [LinearEquiv.symm_apply_eq]; rfl
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, h2]
  show π (ret y) = π y
  rw [LinearMap.sub_apply, map_sub, LinearMap.id_apply, sub_eq_self]
  exact (Submodule.Quotient.mk_eq_zero _).2 ⟨_, hT _, rfl⟩

/-- The functions on the divisor act on the generators of the pieces in the cokernel. -/
noncomputable def quotientToCokernels (K' : TripleCover T' SE SY') :
    (A ⧸ σ.ideal SY SY') →ₗ[R] Fin K'.coverE.size → CokernelFrame.cokernel σ.Y SY SY' :=
  (LinearMap.pi fun m ↦ Submodule.liftQ _ (LinearMap.toSpanSingleton A _
      (Submodule.Quotient.mk (⟨K'.l m, K'.l_mem m⟩ : SY'))) fun p hp ↦ by
    obtain ⟨w, hw, e⟩ := hp _ (K'.l_mem m)
    rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, ← Submodule.Quotient.mk_smul,
      Submodule.Quotient.mk_eq_zero]
    exact ⟨w, hw, e⟩).restrictScalars R

theorem quotientToCokernels_mk (K' : TripleCover T' SE SY') (a : A) (m : Fin K'.coverE.size) :
    σ.quotientToCokernels (SY := SY) K' (Ideal.Quotient.mk _ a) m =
      Submodule.Quotient.mk (a • (⟨K'.l m, K'.l_mem m⟩ : SY')) :=
  rfl

include σ in
/-- The functions on the divisor are, over the base, a direct summand of finitely many copies of
the cokernel. -/
theorem exists_section_quotient (K' : TripleCover T' SE SY') :
    ∃ p : (Fin K'.coverE.size → CokernelFrame.cokernel σ.Y SY SY') →ₗ[R] A ⧸ σ.ideal SY SY',
      p.comp (σ.quotientToCokernels K') = LinearMap.id := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun A).1
    (show (1 : A) ∈ Ideal.span (Set.range fun m ↦ K'.coverE.f m ^ 2) by rw [K'.span_pow]; trivial)
  let l : Fin K'.coverE.size → SY' := fun m ↦ ⟨K'.l m, K'.l_mem m⟩
  let ψA : Fin K'.coverE.size → SY' →ₗ[A] A := fun m ↦
    { toFun := fun y ↦ ⟨K'.ψ m y, K'.ψ_mem m _ y.2⟩
      map_add' := fun y z ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun a y ↦ Subtype.ext (map_smul (K'.ψ m) (a : P) y.1) }
  let pA : (Fin K'.coverE.size → CokernelFrame.cokernel σ.Y SY SY') →ₗ[A] A ⧸ σ.ideal SY SY' :=
    ∑ m, (Submodule.liftQ _ ((c m * K'.coverE.f m) • (Submodule.mkQ _).comp (ψA m)) fun y hy ↦ by
      obtain ⟨w, hw, e⟩ := hy
      rw [LinearMap.mem_ker, LinearMap.smul_apply, LinearMap.comp_apply, Submodule.mkQ_apply,
        ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, smul_eq_mul, mul_assoc]
      refine Ideal.mul_mem_left _ _ ?_
      have e' : σ.Y w = (y : T'.Y.carrier) := e
      convert σ.ideal_mul_mem_of_apply K' hw m (e' ▸ y.2) using 1
      exact Subtype.ext (by simp [ψA, e'])).comp (LinearMap.proj m)
  refine ⟨pA.restrictScalars R, LinearMap.ext fun x ↦ ?_⟩
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, LinearMap.id_apply, quotientToCokernels, pA,
    LinearMap.coe_sum, Finset.sum_apply, LinearMap.proj_apply, LinearMap.pi_apply,
    Submodule.liftQ_apply, LinearMap.toSpanSingleton_apply, ← Submodule.Quotient.mk_smul,
    LinearMap.smul_apply, Submodule.mkQ_apply]
  conv_rhs => rw [← one_mul a, ← hc, Finset.sum_mul]
  rw [← Submodule.mkQ_apply (σ.ideal SY SY'), map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ congrArg _ ?_
  rw [← smul_eq_mul, ← smul_eq_mul]
  refine Subtype.ext ?_
  simp [ψA, K'.ψ_l, Subalgebra.smul_def, sq]
  ring

include σ in
theorem finite_quotient (K' : TripleCover T' SE SY')
    [Module.Finite R (CokernelFrame.cokernel σ.Y SY SY')] :
    Module.Finite R (A ⧸ σ.ideal SY SY') := by
  obtain ⟨p, h⟩ := σ.exists_section_quotient (SY := SY) K'
  exact Module.Finite.of_surjective p fun x ↦ ⟨_, LinearMap.congr_fun h x⟩

include σ in
theorem projective_quotient (K' : TripleCover T' SE SY')
    [Module.Projective R (CokernelFrame.cokernel σ.Y SY SY')] :
    Module.Projective R (A ⧸ σ.ideal SY SY') := by
  classical
  obtain ⟨p, h⟩ := σ.exists_section_quotient (SY := SY) K'
  have : Module.Projective R (Fin K'.coverE.size →₀ CokernelFrame.cokernel σ.Y SY SY') :=
    Module.Projective.of_equiv (finsuppLequivDFinsupp R).symm
  have : Module.Projective R (Fin K'.coverE.size → CokernelFrame.cokernel σ.Y SY SY') :=
    Module.Projective.of_equiv (Finsupp.linearEquivFunOnFinite R _ _)
  exact Module.Projective.of_split _ p h

/-- A frame of the bundle and a generator of the cokernel up to the scalar `f`. -/
structure NearFrame (f : R) (SE : Submodule A S.E.carrier) (SY : Submodule A T.Y.carrier)
    (SY' : Submodule A T'.Y.carrier) where
  /-- The tuple of sections of the bundle. -/
  e : Fin r → S.E.carrier
  e_mem : ∀ j, e j ∈ SE
  /-- The section of the line bundle. -/
  ν : T'.Y.carrier
  ν_mem : ν ∈ SY'
  genY : ∀ y ∈ SY', ∃ p : A, ∃ w ∈ SY, f • y = (p : P) • ν + σ.Y w
  genE : ∀ v ∈ SE, ∃ c : Fin r → A, ∃ δ ∈ σ.ideal SY SY' • SE, f • v = (∑ j, (c j : P) • e j) + δ

/-- Near every prime of the base there is a frame up to a scalar. -/
theorem exists_nearFrame (K' : TripleCover T' SE SY')
    [Module.Finite R (A ⧸ σ.ideal SY SY')] (𝔭 : Ideal R) [𝔭.IsPrime] :
    ∃ f ∉ 𝔭, Nonempty (NearFrame σ f SE SY SY') := by
  classical
  let I := σ.ideal SY SY'
  have : Fintype (𝔭.primesOver (A ⧸ I)) := (Algebra.QuasiFinite.finite_primesOver 𝔭).fintype
  let Q : 𝔭.primesOver (A ⧸ I) → Ideal A := fun q ↦ q.1.comap (Ideal.Quotient.mk I)
  have hQp : ∀ q, (Q q).IsPrime := fun q ↦ have := q.2.1; Ideal.comap_isPrime _ _
  have hQne : ∀ q q', q' ≠ q → ¬ Q q' ≤ Q q := by
    intro q q' hne hle
    refine hne (Subtype.ext ?_)
    have := q'.2.1
    have hle' : q'.1 ≤ q.1 := fun x hx ↦ by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      exact hle hx
    rcases hle'.lt_or_eq with hlt | heq
    · have h := Ideal.IsIntegral.comap_lt_comap (R := R) hlt
      exact absurd (q'.2.2.over.symm.trans q.2.2.over) h.ne
    · exact heq
  choose a ha ha' using fun q q' (h : q' ≠ q) ↦ SetLike.not_le_iff_exists.1 (hQne q q' h)
  let c : 𝔭.primesOver (A ⧸ I) → A := fun q ↦
    ∏ q' ∈ (Finset.univ.erase q).attach, a q q'.1 (Finset.ne_of_mem_erase q'.2)
  have hc : ∀ q, c q ∉ Q q := fun q h ↦ by
    obtain ⟨q', -, hq'⟩ := (hQp q).prod_mem_iff.1 h
    exact ha' _ _ _ hq'
  have hc' : ∀ q q', q' ≠ q → c q ∈ Q q' := fun q q' h ↦
    Ideal.prod_mem _ (Finset.mem_attach _ ⟨q', Finset.mem_erase.2 ⟨h, Finset.mem_univ _⟩⟩) (ha q q' h)
  have hk : ∀ q, ∃ k, K'.coverE.f k ∉ Q q := by
    intro q
    by_contra! h
    refine (hQp q).ne_top (top_le_iff.1 ?_)
    rw [← K'.coverE.span_f, Ideal.span_le]
    rintro _ ⟨k, rfl⟩
    exact h k
  choose k hk using hk
  let e : Fin r → S.E.carrier := fun j ↦ ∑ q, (c q : P) • K'.coverE.e (k q) j
  let ν : T'.Y.carrier := ∑ q, (c q : P) • K'.l (k q)
  have he : ∀ j, e j ∈ SE := fun j ↦ SE.sum_mem fun q _ ↦
    Cover.smul_mem_of_mem (c q).2 (K'.coverE.e_mem _ _)
  have hν : ν ∈ SY' := SY'.sum_mem fun q _ ↦ Cover.smul_mem_of_mem (c q).2 (K'.l_mem _)
  let J : Ideal A :=
    { carrier := {x | (∀ y ∈ SY', ∃ p : A, ∃ w ∈ SY, (x : P) • y = (p : P) • ν + σ.Y w) ∧
        ∀ v ∈ SE, ∃ c : Fin r → A, ∃ δ ∈ I • SE, (x : P) • v = (∑ j, (c j : P) • e j) + δ}
      add_mem' := fun {x x'} hx hx' ↦ ⟨fun y hy ↦ by
          obtain ⟨p, w, hw, h⟩ := hx.1 y hy
          obtain ⟨p', w', hw', h'⟩ := hx'.1 y hy
          exact ⟨p + p', w + w', add_mem hw hw', by
            rw [AddMemClass.coe_add, add_smul, h, h', AddMemClass.coe_add, add_smul, map_add]
            abel⟩, fun v hv ↦ by
          obtain ⟨p, w, hw, h⟩ := hx.2 v hv
          obtain ⟨p', w', hw', h'⟩ := hx'.2 v hv
          exact ⟨p + p', w + w', add_mem hw hw', by
            rw [AddMemClass.coe_add, add_smul, h, h']
            simp only [Pi.add_apply, AddMemClass.coe_add, add_smul, Finset.sum_add_distrib]
            abel⟩⟩
      zero_mem' := ⟨fun y _ ↦ ⟨0, 0, zero_mem _, by simp⟩,
        fun v _ ↦ ⟨0, 0, zero_mem _, by simp⟩⟩
      smul_mem' := fun z x hx ↦ ⟨fun y hy ↦ by
          obtain ⟨p, w, hw, h⟩ := hx.1 y hy
          exact ⟨z * p, (z : P) • w, Cover.smul_mem_of_mem z.2 hw, by
            rw [smul_eq_mul, MulMemClass.coe_mul, mul_smul, h, smul_add, smul_smul, map_smul]
            rfl⟩, fun v hv ↦ by
          obtain ⟨p, w, hw, h⟩ := hx.2 v hv
          exact ⟨fun j ↦ z * p j, (z : P) • w, Submodule.smul_mem _ z hw, by
            rw [smul_eq_mul, MulMemClass.coe_mul, mul_smul, h, smul_add, Finset.smul_sum]
            simp [mul_smul]⟩⟩ }
  have hIJ : I ≤ J := fun x hx ↦ ⟨fun y hy ↦ by
      obtain ⟨w, hw, h⟩ := hx y hy
      exact ⟨0, w, hw, by simp [h]⟩, fun v hv ↦ ⟨0, _, Submodule.smul_mem_smul hx hv,
        by simp [Subalgebra.smul_def]⟩⟩
  have hJ : ∀ q, ¬ J ≤ Q q := by
    intro q hle
    let M : Matrix (Fin r) (Fin r) A := Matrix.of fun i j ↦
      ⟨K'.coverE.φ (k q) i (e j), K'.coverE.φ_mem _ i _ (he j)⟩
    let n : A := ⟨K'.ψ (k q) ν, K'.ψ_mem _ _ hν⟩
    let mk := Ideal.Quotient.mk (Q q)
    have hsum : ∀ (x : 𝔭.primesOver (A ⧸ I) → A), mk (∑ q', c q' * x q') = mk (c q) * mk (x q) := by
      intro x
      rw [map_sum, Finset.sum_eq_single q (fun q' _ h ↦ by
        rw [map_mul, Ideal.Quotient.eq_zero_iff_mem.2 (hc' q' q h.symm), zero_mul]) (by simp),
        map_mul]
    have hM : mk M.det = (mk (c q) * mk (K'.coverE.f (k q))) ^ r := by
      rw [RingHom.map_det, show mk.mapMatrix M = Matrix.diagonal fun _ ↦
        mk (c q) * mk (K'.coverE.f (k q)) from Matrix.ext fun i j ↦ by
          rw [RingHom.mapMatrix_apply, Matrix.map_apply]
          have h1 : M i j = ∑ q', c q' * ⟨K'.coverE.φ (k q) i (K'.coverE.e (k q') j),
              K'.coverE.φ_mem _ i _ (K'.coverE.e_mem _ _)⟩ :=
            Subtype.ext (by simp [M, e, map_sum, AddSubmonoidClass.coe_finsetSum])
          rw [h1, hsum]
          by_cases hij : i = j
          · subst hij; simp [K'.coverE.φ_e]
          · rw [Matrix.diagonal_apply_ne _ hij, ← map_mul]
            refine (congrArg mk (Subtype.ext ?_)).trans (map_zero mk)
            simp [K'.coverE.φ_e, hij]]
      simp
    have hn : mk n = mk (c q) * mk (K'.coverE.f (k q)) := by
      have h1 : n = ∑ q', c q' * ⟨K'.ψ (k q) (K'.l (k q')), K'.ψ_mem _ _ (K'.l_mem _)⟩ :=
        Subtype.ext (by simp [n, ν, map_sum, AddSubmonoidClass.coe_finsetSum])
      rw [h1, hsum]
      congr 2
      exact Subtype.ext (by simp [K'.ψ_l])
    have hmem : K'.coverE.f (k q) * M.det * n ∈ J := by
      refine ⟨fun y hy ↦ ⟨K'.coverE.f (k q) * M.det * ⟨K'.ψ (k q) y, K'.ψ_mem _ y hy⟩, 0,
        zero_mem _, ?_⟩, fun v hv ↦ ⟨fun j ↦ n * K'.coverE.f (k q) * ∑ i, M.adjugate j i *
          ⟨K'.coverE.φ (k q) i v, K'.coverE.φ_mem _ i v hv⟩, 0, zero_mem _, ?_⟩⟩
      · have h1 := K'.smul_eqY (k q) y
        have h2 := K'.smul_eqY (k q) ν
        simp only [MulMemClass.coe_mul, map_zero, add_zero, mul_smul, n]
        rw [smul_comm (K'.coverE.f (k q) : P) (M.det : P),
          smul_comm (K'.coverE.f (k q) : P) (M.det : P),
          smul_comm (K'.coverE.f (k q) : P) (K'.ψ (k q) ν),
          smul_comm (K'.coverE.f (k q) : P) (K'.ψ (k q) y), h1, h2,
          smul_comm (K'.ψ (k q) ν)]
      · rw [add_zero, mul_comm, MulMemClass.coe_mul, mul_smul]
        simp only [MulMemClass.coe_mul, mul_smul, ← Finset.smul_sum]
        congr 1
        have hM' : ∀ i, ∑ j, ((∑ i', M.adjugate j i' * ⟨K'.coverE.φ (k q) i' v,
            K'.coverE.φ_mem _ i' v hv⟩ : A) : P) * K'.coverE.φ (k q) i (e j) =
            (M.det : P) * K'.coverE.φ (k q) i v := by
          intro i
          let w : Fin r → A := fun i' ↦ ⟨K'.coverE.φ (k q) i' v, K'.coverE.φ_mem _ i' v hv⟩
          have := congrFun (congrArg (fun X ↦ Matrix.mulVec X w) M.mul_adjugate) i
          simp only [← Matrix.mulVec_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
            Pi.smul_apply, smul_eq_mul] at this
          have h' := congrArg (Subtype.val : A → P) this
          simp only [Matrix.mulVec, dotProduct, MulMemClass.coe_mul,
            AddSubmonoidClass.coe_finsetSum, w] at h'
          rw [← h']
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [M, Matrix.of_apply, AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul]
          ring
        rw [smul_comm (K'.coverE.f (k q) : P) (M.det : P), K'.coverE.smul_eq, Finset.smul_sum,
          Finset.smul_sum]
        simp_rw [smul_comm (K'.coverE.f (k q) : P), K'.coverE.smul_eq, Finset.smul_sum]
        rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun x i ↦ _ • _)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [smul_smul, ← hM', Finset.sum_smul]
        simp [smul_smul]
    have h := hle hmem
    rw [← Ideal.Quotient.eq_zero_iff_mem] at h
    have := hQp q
    have hne : mk (c q) * mk (K'.coverE.f (k q)) ≠ 0 := mul_ne_zero
      (mt Ideal.Quotient.eq_zero_iff_mem.1 (hc q)) (mt Ideal.Quotient.eq_zero_iff_mem.1 (hk q))
    change mk (K'.coverE.f (k q) * M.det * n) = 0 at h
    rw [map_mul, map_mul, hM, hn] at h
    exact mul_ne_zero (mul_ne_zero (mt Ideal.Quotient.eq_zero_iff_mem.1 (hk q)) (pow_ne_zero _ hne))
      hne h
  obtain ⟨f, hfJ, hf⟩ : ∃ f, algebraMap R A f ∈ J ∧ f ∉ 𝔭 := by
    by_contra! h
    have hle : (J.map (Ideal.Quotient.mk I)).comap (algebraMap R (A ⧸ I)) ≤ 𝔭 := fun f hf ↦ by
      refine h f ?_
      have : algebraMap R A f ∈ (J.map (Ideal.Quotient.mk I)).comap (Ideal.Quotient.mk I) := hf
      rwa [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
        Ideal.mk_ker, sup_eq_left.2 hIJ] at this
    obtain ⟨q, hq, hqp, hq𝔭⟩ := Ideal.exists_ideal_over_prime_of_isIntegral 𝔭 _ hle
    exact hJ ⟨q, hqp, ⟨hq𝔭.symm⟩⟩ fun x hx ↦ hq (Ideal.mem_map_of_mem _ hx)
  exact ⟨f, hf, ⟨{
    e := e
    e_mem := he
    ν := ν
    ν_mem := hν
    genY := fun y hy ↦ by
      obtain ⟨p, w, hw, h⟩ := hfJ.1 y hy
      exact ⟨p, w, hw, by rw [← h, Subalgebra.coe_algebraMap, algebraMap_smul]⟩
    genE := fun v hv ↦ by
      obtain ⟨p, w, hw, h⟩ := hfJ.2 v hv
      exact ⟨p, w, hw, by rw [← h, Subalgebra.coe_algebraMap, algebraMap_smul]⟩ }⟩⟩

end TripleHom

end DetCohomology.Weil
