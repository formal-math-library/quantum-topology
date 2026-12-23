import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Operators
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Flat.Basic

/-!
# Jets along maps

Let `e : S → T` be a map of algebras over `R`, where `S` has finite projective principal parts. On
`T ⊗ S`, modulo a power of the kernel of the map to `T`, a function on `S` is determined by the
values under `e` of its derivatives in the direction of the fibres. Let the module `C` over `R` be
supported on a closed subset, and torsion-free there. If some maps `e` meet all components of the
inverse image of the closed subset, an element of `S ⊗ C` is zero if the values under them of all
its derivatives are.

## Main definitions and results

* `DerivedGeometry.SmoothCrystals.jet`: the value under a map of a derivative.
* `DerivedGeometry.SmoothCrystals.exists_taylor_graph`: Taylor's formula along a map.
* `DerivedGeometry.SmoothCrystals.eq_zero_of_forall_jet_eq_zero`
-/

noncomputable section

open TensorProduct

namespace DerivedGeometry.SmoothCrystals

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra R T]

variable {C : Type*} [AddCommGroup C] [Module R C]

/-- The value under a map of the derivative of an element of a base change. -/
def jet (e : S →ₐ[R] T) (P : differentialOperators R S) : S ⊗[R] C →ₗ[R] T ⊗[R] C :=
  LinearMap.rTensor C (e.toLinearMap ∘ₗ (P : Module.End R S))

/-- The jet of a pure tensor. -/
@[simp]
theorem jet_tmul (e : S →ₐ[R] T) (P : differentialOperators R S) (s : S) (c : C) :
    jet e P (s ⊗ₜ[R] c) = e ((P : Module.End R S) s) ⊗ₜ c :=
  rfl

/-- Jets are natural in the module. -/
theorem jet_lTensor (e : S →ₐ[R] T) (P : differentialOperators R S) {C' : Type*} [AddCommGroup C']
    [Module R C'] (f : C →ₗ[R] C') (x : S ⊗[R] C) :
    jet e P (LinearMap.lTensor S f x) = LinearMap.lTensor T f (jet e P x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul s c => simp

variable [∀ n, Module.Finite S (PrincipalParts R S n)]
  [∀ n, Module.Projective S (PrincipalParts R S n)]

/-- The map `e : S → T`, on the base change of `S` to `T`. -/
abbrev graphMap (e : S →ₐ[R] T) : T ⊗[R] S →ₐ[T] T :=
  Algebra.TensorProduct.lift (AlgHom.id T T) e fun _ _ => Commute.all _ _

/-- **Taylor's formula along a map**, modulo a power of the ideal of its graph. -/
theorem exists_taylor_graph (e : S →ₐ[R] T) (n : ℕ) :
    ∃ (m : ℕ) (P : Fin m → differentialOperators R S) (w : Fin m → T ⊗[R] S), ∀ s : S,
      (1 : T) ⊗ₜ[R] s - ∑ j, e ((P j : Module.End R S) s) • w j ∈
        RingHom.ker (graphMap e) ^ (n + 1) := by
  obtain ⟨m, f, g, -, -, hfg⟩ :=
    Module.Finite.exists_comp_eq_id_of_projective S (PrincipalParts R S n)
  let K := RingHom.ker (graphMap e) ^ (n + 1)
  let B := (T ⊗[R] S) ⧸ K
  let i : S →ₐ[R] B := (Ideal.Quotient.mkₐ R K).comp Algebra.TensorProduct.includeRight
  let l : S →ₐ[R] B := ((Ideal.Quotient.mkₐ R K).comp Algebra.TensorProduct.includeLeft).comp e
  have hspan : Ideal.span (Set.range fun s : S => i s - l s) ^ (n + 1) = ⊥ := by
    refine le_bot_iff.1 ((Ideal.pow_right_mono (J := (RingHom.ker (graphMap e)).map
      (Ideal.Quotient.mk K)) (Ideal.span_le.2 ?_) _).trans ?_)
    · rintro _ ⟨s, rfl⟩
      refine (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).2
        ⟨(1 : T) ⊗ₜ[R] s - e s ⊗ₜ[R] (1 : S), by simp [RingHom.mem_ker], ?_⟩
      rw [map_sub]
      rfl
    · rw [← Ideal.map_pow, Ideal.map_quotient_self]
  let q : PrincipalParts R S n →ₐ[R] B := PrincipalParts.lift _ _ hspan
  have hq : ∀ (s : S) (p : PrincipalParts R S n), q (s • p) = e s • q p := fun s p => by
    rw [Algebra.smul_def, map_mul, PrincipalParts.lift_algebraMap, Algebra.smul_def]
    rfl
  choose w hw using fun j => Ideal.Quotient.mk_surjective (q (f (Pi.single j 1)))
  refine ⟨m, fun j => ⟨restrictSecond n ((LinearMap.proj j).comp g), n,
    (restrictSecond_bijOn (k := R) (R := S) (N := S) n).2.le (LinearMap.mem_range_self _ _)⟩, w,
    fun s => ?_⟩
  have h : PrincipalParts.incl R S n s =
      ∑ j, g (PrincipalParts.incl R S n s) j • f (Pi.single j 1) := by
    conv_lhs => rw [← LinearMap.id_apply (R := S) (PrincipalParts.incl R S n s), ← hfg,
      LinearMap.comp_apply, LinearMap.pi_apply_eq_sum_univ f]
    exact Finset.sum_congr rfl fun i _ => congrArg _ (congrArg f (funext fun j => by
      simp [Pi.single_apply, eq_comm]))
  refine Ideal.Quotient.eq_zero_iff_mem.1 ((map_sub _ _ _).trans (sub_eq_zero.2 ?_))
  refine (PrincipalParts.lift_incl _ _ hspan s).symm.trans ((congrArg q h).trans ?_)
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hq, ← hw j]
  rfl

/-- A function whose jets along a flat map vanish on a closed subset vanishes there near the image
of the map. -/
theorem exists_mul_mem_of_forall_jet_mem [IsNoetherianRing (T ⊗[R] S)] [Module.Flat R T]
    (e : S →ₐ[R] T) {I : Ideal R} {s : S}
    (hs : ∀ P : differentialOperators R S,
      e ((P : Module.End R S) s) ∈ I.map (algebraMap R T)) {q : Ideal S}
    (hq : q.map e ≠ ⊤) : ∃ u ∉ q, u * s ∈ I.map (algebraMap R S) := by
  let A := T ⊗[R] S
  let K := I.map (algebraMap R A)
  have hK : ∀ t ∈ I.map (algebraMap R T), ∀ w : A, t • w ∈ K := fun t ht w => by
    rw [Algebra.smul_def]
    refine Ideal.mul_mem_right _ _ ?_
    have h := Ideal.mem_map_of_mem (algebraMap T A) ht
    rwa [Ideal.map_map, ← IsScalarTower.algebraMap_eq] at h
  have h₀ : Ideal.Quotient.mk K ((1 : T) ⊗ₜ[R] s) ∈
      (⨅ i : ℕ, RingHom.ker (graphMap e) ^ i • ⊤ : Submodule A (A ⧸ K)) := by
    refine (Submodule.mem_iInf _).2 fun i => ?_
    obtain ⟨m, P, w, h⟩ := exists_taylor_graph e i
    have h' : Ideal.Quotient.mk K ((1 : T) ⊗ₜ[R] s) =
        Ideal.Quotient.mk K ((1 : T) ⊗ₜ[R] s - ∑ j, e ((P j : Module.End R S) s) • w j) := by
      rw [map_sub, Ideal.Quotient.eq_zero_iff_mem.2
        (sum_mem fun j _ => hK _ (hs (P j)) (w j)), sub_zero]
    rw [h', ← Ideal.Quotient.algebraMap_eq, Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem_smul (Ideal.pow_le_pow_right i.le_succ (h s)) trivial
  obtain ⟨r, hr⟩ := (Ideal.mem_iInf_smul_pow_eq_bot_iff (RingHom.ker (graphMap e)) _).1 h₀
  let φ : S →ₗ[R] S ⧸ I.map (algebraMap R S) :=
    (Ideal.Quotient.mkₐ R (I.map (algebraMap R S))).toLinearMap ∘ₗ LinearMap.mulRight R s
  have h₁ : LinearMap.lTensor T φ (1 - r.1) = 0 := by
    let g := Algebra.TensorProduct.map (AlgHom.id R T)
      (Ideal.Quotient.mkₐ R (I.map (algebraMap R S)))
    have hφ : ∀ y : T ⊗[R] S, LinearMap.lTensor T φ y = g (y * (1 : T) ⊗ₜ[R] s) := fun y => by
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => rw [map_add, hx, hy, add_mul, map_add]
      | tmul t u => simp [φ, g]
    have hg : K ≤ RingHom.ker g := Ideal.map_le_iff_le_comap.2 fun b hb => by
      refine (RingHom.mem_ker).2 ((g.commutes b).trans ?_)
      rw [Algebra.algebraMap_eq_smul_one, Algebra.TensorProduct.one_def, ← TensorProduct.tmul_smul,
        ← Algebra.algebraMap_eq_smul_one]
      exact (congrArg _ (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem _ hb))).trans
        (TensorProduct.tmul_zero _ _)
    rw [hφ]
    refine hg (Ideal.Quotient.eq_zero_iff_mem.1 ?_)
    rw [map_mul, map_sub, map_one, sub_mul, one_mul, sub_eq_zero]
    exact ((Algebra.smul_def _ _).symm.trans hr).symm
  obtain ⟨z, hz⟩ := (Module.Flat.lTensor_exact T (LinearMap.exact_subtype_ker_map φ) _).1 h₁
  have h₂ : graphMap e (LinearMap.lTensor T (LinearMap.ker φ).subtype z) = 1 := by
    rw [hz, map_sub, r.2, map_one, sub_zero]
  by_contra h
  push Not at h
  refine hq ((Ideal.eq_top_iff_one _).2 (h₂ ▸ ?_))
  clear hz h₂
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add]; exact add_mem hx hy
  | tmul t u =>
    have hu : u.1 ∈ q := by
      by_contra hu
      exact h _ hu (Ideal.Quotient.eq_zero_iff_mem.1 u.2)
    simpa using Ideal.mul_mem_left _ t (Ideal.mem_map_of_mem e hu)

variable {J : Type*} {T : J → Type*} [∀ j, CommRing (T j)] [∀ j, Algebra R (T j)]
  [∀ j, Module.Flat R (T j)] [∀ j, IsNoetherianRing (T j ⊗[R] S)] (e : ∀ j, S →ₐ[R] T j)
  {I : Ideal R} (hI : (I.map (algebraMap R S)).IsRadical)
  (he : ∀ q ∈ (I.map (algebraMap R S)).minimalPrimes, ∃ j, q.map (e j) ≠ ⊤)

include hI he

/-- Let some flat maps meet all components of the inverse image of a closed subset. A function whose
jets along them vanish on the subset vanishes on its inverse image. -/
theorem mem_map_of_forall_jet_mem {s : S}
    (hs : ∀ j, ∀ P : differentialOperators R S,
      e j ((P : Module.End R S) s) ∈ I.map (algebraMap R (T j))) :
    s ∈ I.map (algebraMap R S) := by
  rw [← hI.radical, ← Ideal.sInf_minimalPrimes, Ideal.mem_sInf]
  intro q hq
  obtain ⟨j, hj⟩ := he q hq
  obtain ⟨u, hu, hus⟩ := exists_mul_mem_of_forall_jet_mem (e j) (hs j) hj
  exact (hq.1.1.mem_or_mem (hq.1.2 hus)).resolve_left hu

/-- **An element all of whose jets along flat maps vanish is zero**, for a module which is part of a
free one on a closed subset, if the maps meet all components of its inverse image. -/
theorem eq_zero_of_forall_jet_eq_zero [IsNoetherianRing R] [Module.Flat R S]
    (hC : ∀ c : C, ∃ n : ℕ, ∀ a ∈ I ^ n, a • c = 0) {ι : Type*}
    (ψ : Submodule.torsionBySet R C I →ₗ[R] ι →₀ R ⧸ I) (hψ : Function.Injective ψ) {x : S ⊗[R] C}
    (hx : ∀ j, ∀ P : differentialOperators R S, jet (e j) P x = 0) : x = 0 := by
  have htors : ∀ y : S ⊗[R] C, ∃ n : ℕ, ∀ a ∈ I ^ n, a • y = 0 := fun y => by
    induction y using TensorProduct.induction_on with
    | zero => exact ⟨0, fun a _ => smul_zero a⟩
    | add y z hy hz =>
      obtain ⟨n, hn⟩ := hy
      obtain ⟨m, hm⟩ := hz
      exact ⟨max n m, fun a ha => by
        rw [smul_add, hn a (Ideal.pow_le_pow_right (le_max_left n m) ha),
          hm a (Ideal.pow_le_pow_right (le_max_right n m) ha), add_zero]⟩
    | tmul s c =>
      obtain ⟨n, hn⟩ := hC c
      exact ⟨n, fun a ha => by rw [← TensorProduct.tmul_smul, hn a ha, TensorProduct.tmul_zero]⟩
  by_contra hx0
  classical
  have hmin := Nat.find_spec (htors x)
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero fun h : Nat.find (htors x) = 0 =>
    hx0 (by simpa using hmin 1 (by simp [h]))
  obtain ⟨a, ha, hay⟩ : ∃ a ∈ I ^ m, a • x ≠ 0 := by
    have := Nat.find_min (htors x) (hm ▸ m.lt_succ_self)
    push Not at this
    exact this
  have hker : ∀ b ∈ I, b • a • x = 0 := fun b hb => by
    rw [smul_smul]
    exact hmin _ (hm ▸ (pow_succ' I m ▸ Ideal.mul_mem_mul hb ha))
  obtain ⟨t, ht⟩ := (isNoetherianRing_iff_ideal_fg R).1 ‹_› I
  let g : C →ₗ[R] (t → C) := LinearMap.pi fun i => LinearMap.lsmul R C i
  have hex : Function.Exact (Submodule.torsionBySet R C I).subtype g := fun c => by
    rw [Submodule.coe_subtype, Subtype.range_coe, SetLike.mem_coe, ← ht,
      ← Submodule.torsionBySet_eq_torsionBySet_span, Submodule.mem_torsionBySet_iff]
    exact ⟨fun h i => congrFun h i, fun h => funext h⟩
  have hpi : ∀ y : S ⊗[R] C, TensorProduct.piRight R R S (fun _ : t => C)
      (LinearMap.lTensor S g y) = fun i => i.1 • y := fun y => by
    induction y using TensorProduct.induction_on with
    | zero => ext; simp
    | add y z hy hz => rw [map_add, map_add, hy, hz]; ext; simp
    | tmul s c => ext i; simp [g]
  obtain ⟨z, hz⟩ := (Module.Flat.lTensor_exact S hex (a • x)).1
    ((TensorProduct.piRight R R S fun _ : t => C).injective (by
      rw [hpi, map_zero]
      exact funext fun i => hker i (ht ▸ Ideal.subset_span i.2)))
  obtain ⟨i, hz0⟩ : ∃ i, LinearMap.lTensor S (Finsupp.lapply i ∘ₗ ψ) z ≠ 0 := by
    by_contra h
    push Not at h
    have h' : LinearMap.lTensor S ψ z = 0 := (TensorProduct.finsuppRight R R S (R ⧸ I) ι).injective
      (Finsupp.ext fun i => by
        rw [TensorProduct.finsuppRight_apply, ← LinearMap.lTensor_comp_apply, h, map_zero]
        rfl)
    refine hay ?_
    rw [← hz, (map_eq_zero_iff _ (Module.Flat.lTensor_preserves_injective_linearMap ψ hψ)).1 h',
      map_zero]
  let χ := Finsupp.lapply i ∘ₗ ψ
  obtain ⟨s, hs⟩ : ∃ s : S, LinearMap.lTensor S χ z = s ⊗ₜ[R] (1 : R ⧸ I) := by
    induction LinearMap.lTensor S χ z using TensorProduct.induction_on with
    | zero => exact ⟨0, (TensorProduct.zero_tmul _ _).symm⟩
    | add y z hy hz =>
      obtain ⟨s, rfl⟩ := hy
      obtain ⟨t, rfl⟩ := hz
      exact ⟨s + t, (TensorProduct.add_tmul _ _ _).symm⟩
    | tmul s r =>
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
      refine ⟨r • s, ?_⟩
      rw [TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
      rfl
  have hjet : ∀ j, ∀ P : differentialOperators R S,
      e j ((P : Module.End R S) s) ∈ I.map (algebraMap R (T j)) := fun j P => by
    have h : jet (e j) P z = 0 := by
      refine (map_eq_zero_iff _ (Module.Flat.lTensor_preserves_injective_linearMap _
        (Submodule.torsionBySet R C I).subtype_injective)).1
        ((jet_lTensor (e j) P _ z).symm.trans ?_)
      rw [hz, map_smul, hx, smul_zero]
    have h' := jet_lTensor (e j) P χ z
    rw [hs, h, map_zero, jet_tmul] at h'
    have h₂ := congrArg (TensorProduct.tensorQuotEquivQuotSMul (T j) I) h'
    rw [map_zero, ← map_one (Ideal.Quotient.mk I), TensorProduct.tensorQuotEquivQuotSMul_tmul_mk,
      one_smul, Submodule.Quotient.mk_eq_zero, Ideal.smul_top_eq_map] at h₂
    exact h₂
  refine hz0 (hs.trans ?_)
  refine Submodule.span_induction ?_ (TensorProduct.zero_tmul _ _)
    (fun s t _ _ hs ht => by rw [TensorProduct.add_tmul, hs, ht, add_zero])
    (fun b s _ hs => by
      rw [smul_eq_mul, ← smul_eq_mul, ← TensorProduct.smul_tmul', hs, smul_zero])
    (mem_map_of_forall_jet_mem e hI he hjet)
  rintro _ ⟨b, hb, rfl⟩
  rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul, Algebra.smul_def, mul_one,
    Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem.2 hb, TensorProduct.tmul_zero]

end DerivedGeometry.SmoothCrystals
