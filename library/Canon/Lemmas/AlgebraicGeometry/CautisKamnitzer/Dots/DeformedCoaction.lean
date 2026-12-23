/-
The torus on the rings of deformed chains.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Charts.Weight
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Dots.DeformedUniversal

/-!
# The weight coaction of a universal deformed chain

Integers `e` growing by `d` along each block make the torus multiply `z` by `t ^ (-d)`, so it
carries a deformed chain with parameters `c ε` to one with parameters `c t ^ d ε`.  Hence the ring
of a universal deformed chain has a coaction in which `ε` has weight `d`, natural in maps of such
rings and equal to the one of the universal chain after forgetting `ε`.

## Main results

* `CautisKamnitzer.IsDeformedChain.scale`, `CautisKamnitzer.IsDeformedFramed.scale`
* `CautisKamnitzer.IsWeightCoaction.isCoaction`, `CautisKamnitzer.IsWeightCoaction.natural`
* `CautisKamnitzer.IsUniversalDeformed.exists_isWeightCoaction`
-/

noncomputable section

open DualNumber TrivSqZeroExt LaurentPolynomial LaurentCoaction Submodule

namespace Submodule

/-- A diagonal automorphism keeps frames. -/
theorem IsFramed.map_scaleEquiv {A : Type} [CommRing A] {N : ℕ} {κ : Type} [Fintype κ]
    [DecidableEq κ] {S : Submodule A (Fin 2 × Fin N → A)} {s : κ → Fin 2 × Fin N}
    (h : S.IsFramed s) (u : Fin 2 × Fin N → Aˣ) :
    (S.map (CautisKamnitzer.scaleEquiv u).toLinearMap).IsFramed s := by
  obtain ⟨M, hM⟩ := h
  have hone (r r' : κ) : M (s r) r' = (1 : Matrix κ κ A) r r' :=
    congrFun (congrFun hM.1 r) r'
  refine ⟨Matrix.of fun x r => (u x : A) * M x r * ((u (s r))⁻¹ : Aˣ), ?_, le_antisymm ?_ ?_⟩
  · ext r r'
    simp only [Matrix.submatrix_apply, Matrix.of_apply, id_eq, hone]
    rcases eq_or_ne r r' with rfl | hne
    · rw [Matrix.one_apply_eq, mul_one, Units.mul_inv]
    · rw [Matrix.one_apply_ne hne, mul_zero, zero_mul]
  · rintro _ ⟨v, hv, rfl⟩
    refine ⟨fun r => (u (s r) : A) * v (s r), funext fun x => ?_⟩
    have h1 := congrFun (hM.mem_iff.1 hv) x
    simp only [Matrix.mulVec, dotProduct, Function.comp_apply] at h1
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
      LinearEquiv.coe_coe, CautisKamnitzer.scaleEquiv_apply]
    rw [← h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [mul_assoc ((u x : A) * M x r), ← mul_assoc (((u (s r))⁻¹ : Aˣ) : A), Units.inv_mul,
      one_mul, mul_assoc]
  · rintro _ ⟨a, rfl⟩
    refine ⟨_, hM.mulVec_mem fun r => ((u (s r))⁻¹ : Aˣ) * a r, funext fun x => ?_⟩
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
      LinearEquiv.coe_coe, CautisKamnitzer.scaleEquiv_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => by ring

end Submodule

namespace CautisKamnitzer

open Chain

variable {A B R R' : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B] [CommRing R]
  [Algebra ℂ R] [CommRing R'] [Algebra ℂ R'] {N n : ℕ}

omit [Algebra ℂ A] in
/-- **A scaling of a deformed chain** is one for the multiplied parameters. -/
theorem IsDeformedChain.scale {p : ℕ → A} {L : ℕ → Submodule A (Fin 2 × Fin N → A)}
    (h : IsDeformedChain n p L) {u : Fin 2 × Fin N → Aˣ} {c : Aˣ} (hu : IsShiftCompatible u c) :
    IsDeformedChain n (fun k => (c : A) * p k) fun k => (L k).map (scaleEquiv u).toLinearMap := by
  refine ⟨by simp only [h.1, Submodule.map_bot], fun k hk => ⟨map_mono (h.2 k hk).1, ?_⟩⟩
  rintro _ ⟨v, hv, rfl⟩
  refine ⟨(c : A) • (shift A N v - p k • v), smul_mem _ _ ((h.2 k hk).2 v hv), ?_⟩
  rw [LinearEquiv.coe_coe, map_smul, map_sub, map_smul, shift_scaleEquiv hu, smul_sub, mul_smul]

omit [Algebra ℂ A] in
/-- Scalings keep charts. -/
theorem IsDeformedFramed.scale {S : Finset (Frame N n)}
    {L : ℕ → Submodule A (Fin 2 × Fin N → A)} (h : IsDeformedFramed S L)
    (u : Fin 2 × Fin N → Aˣ) :
    IsDeformedFramed S fun k => (L k).map (scaleEquiv u).toLinearMap :=
  fun s hs i => (h s hs i).map_scaleEquiv u

/-- Multiples of the parameters. -/
theorem mul_deformationParam (c : Fin n → ℂ) (r e : A) (k : ℕ) :
    r * deformationParam c e k = deformationParam c (r * e) k := by
  unfold deformationParam
  split_ifs
  · exact mul_left_comm _ _ _
  · exact mul_zero r

/-- The base change of a deformed chain along an algebra map. -/
theorem IsDeformedChain.map_algHom {c : Fin n → ℂ} {e : A}
    {L : ℕ → Submodule A (Fin 2 × Fin N → A)} (h : IsDeformedChain n (deformationParam c e) L)
    (f : A →ₐ[ℂ] B) :
    IsDeformedChain n (deformationParam c (f e)) fun k => coordMap f.toRingHom (L k) := by
  have := h.map f.toRingHom
  rwa [show (fun k => f.toRingHom (deformationParam c e k)) = deformationParam c (f e) from
    funext fun k => map_deformationParam f c e k] at this

omit [Algebra ℂ A] [Algebra ℂ B] in
/-- Base change of a submodule scaled by powers of a unit. -/
theorem coordMap_map_zpow (f : A →+* B) (e : Fin 2 × Fin N → ℤ) (x : Aˣ)
    (S : Submodule A (Fin 2 × Fin N → A)) :
    coordMap f (S.map (scaleEquiv fun p => x ^ e p).toLinearMap) =
      (coordMap f S).map
        (scaleEquiv fun p => Units.map (f : A →* B) x ^ e p).toLinearMap := by
  rw [coordMap_map_scaleEquiv]
  exact congrArg (fun u => (coordMap f S).map (scaleEquiv u).toLinearMap)
    (funext fun p => map_zpow _ _ _)

/-- The parameter and the members determine the maps out of the ring. -/
def IsDetectedBy (η : A) (L : ℕ → Submodule A (Fin 2 × Fin N → A)) (n : ℕ) : Prop :=
  ∀ (B : Type) [CommRing B] [Algebra ℂ B] (φ ψ : A →ₐ[ℂ] B), φ η = ψ η →
    (∀ k ≤ n, coordMap φ.toRingHom (L k) = coordMap ψ.toRingHom (L k)) → φ = ψ

/-- The specification of the coaction: the members scaled by `T`, and `η` of weight `d`. -/
def IsWeightCoaction (e : Fin 2 × Fin N → ℤ) (d : ℤ) (η : A)
    (L : ℕ → Submodule A (Fin 2 × Fin N → A)) (n : ℕ) (ρ : A →ₐ[ℂ] A[T;T⁻¹]) : Prop :=
  ρ η = C η * T d ∧ ∀ k ≤ n, coordMap ρ.toRingHom (L k) =
    (coordMap C (L k)).map (scaleEquiv fun p => unitT A ^ e p).toLinearMap

variable {e : Fin 2 × Fin N → ℤ} {d : ℤ} {η : A} {L : ℕ → Submodule A (Fin 2 × Fin N → A)}
  {ρ : A →ₐ[ℂ] A[T;T⁻¹]}

/-- Substituting a unit for `T` after the coaction scales the members by it. -/
theorem IsWeightCoaction.exists_algHom_eval₂ (hρ : IsWeightCoaction e d η L n ρ) (g : A →ₐ[ℂ] B)
    (x : Bˣ) :
    ∃ ψ : A →ₐ[ℂ] B, (∀ r, ψ r = eval₂ g.toRingHom x (ρ r)) ∧
      ψ η = g η * ((x ^ d : Bˣ) : B) ∧
      ∀ k ≤ n, coordMap ψ.toRingHom (L k) =
        (coordMap g.toRingHom (L k)).map (scaleEquiv fun p => x ^ e p).toLinearMap := by
  let ψ : A →ₐ[ℂ] B :=
    { (eval₂ g.toRingHom x).comp ρ.toRingHom with
      commutes' := fun a => by
        show eval₂ g.toRingHom x (ρ (algebraMap ℂ A a)) = _
        rw [ρ.commutes, LaurentPolynomial.algebraMap_apply, eval₂_C]
        exact g.commutes a }
  refine ⟨ψ, fun r => rfl, ?_, fun k hk => ?_⟩
  · show eval₂ g.toRingHom x (ρ η) = _
    rw [hρ.1, eval₂_C_mul_T]
    rfl
  · show coordMap ((eval₂ g.toRingHom x).comp ρ.toRingHom) (L k) = _
    rw [← coordMap_coordMap, hρ.2 k hk, coordMap_map_zpow, coordMap_coordMap,
      show (eval₂ g.toRingHom x).comp C = g.toRingHom from RingHom.ext fun r => eval₂_C _ x r,
      show Units.map (eval₂ g.toRingHom x : A[T;T⁻¹] →* B) (unitT A) = x from Units.ext (by
        show eval₂ g.toRingHom x (unitT A : A[T;T⁻¹]) = x
        rw [coe_unitT, eval₂_T, zpow_one])]

/-- **A map with this specification is a coaction** when it is determined by it. -/
theorem IsWeightCoaction.isCoaction (hρ : IsWeightCoaction e d η L n ρ)
    (hL : IsDetectedBy η L n) : IsCoaction ρ := by
  refine isCoaction_of_comp_eq (fun r => ?_) fun r => ?_
  · obtain ⟨ψ, hψ, hε, hm⟩ := hρ.exists_algHom_eval₂ (AlgHom.id ℂ A) 1
    refine (hψ r).symm.trans (DFunLike.congr_fun (hL A ψ (AlgHom.id ℂ A) ?_ ?_) r)
    · rw [hε, one_zpow, Units.val_one, mul_one]
    · intro k hk
      rw [hm k hk, show (scaleEquiv fun p : Fin 2 × Fin N => (1 : Aˣ) ^ e p).toLinearMap =
          LinearMap.id from LinearMap.ext fun v => funext fun i => by
        show (((1 : Aˣ) ^ e i : Aˣ) : A) * v i = v i
        rw [one_zpow, Units.val_one, one_mul], Submodule.map_id]
  · let ι : A[T;T⁻¹] →ₐ[ℂ] (A[T;T⁻¹])[T;T⁻¹] := IsScalarTower.toAlgHom ℂ A[T;T⁻¹] _
    let x : ((A[T;T⁻¹])[T;T⁻¹])ˣ := unitT A[T;T⁻¹]
    let y : ((A[T;T⁻¹])[T;T⁻¹])ˣ := Units.map (C : A[T;T⁻¹] →+* _) (unitT A)
    obtain ⟨ψ₁, hψ₁, hε₁, hm₁⟩ := hρ.exists_algHom_eval₂ (ι.comp ρ) x
    obtain ⟨ψ₂, hψ₂, hε₂, hm₂⟩ :=
      hρ.exists_algHom_eval₂ (ι.comp (IsScalarTower.toAlgHom ℂ A A[T;T⁻¹])) (y * x)
    refine (hψ₁ r).symm.trans (Eq.trans (DFunLike.congr_fun (hL _ ψ₁ ψ₂ ?_ ?_) r) (hψ₂ r))
    · rw [hε₁, hε₂, AlgHom.comp_apply, hρ.1, map_mul, (Commute.all y x).mul_zpow, Units.val_mul,
        show (ι (T d) : (A[T;T⁻¹])[T;T⁻¹]) = ((y ^ d : _ˣ) : (A[T;T⁻¹])[T;T⁻¹]) by
          rw [← coe_unitT_zpow (R := A), ← map_zpow]
          rfl, mul_assoc]
      rfl
    · intro k hk
      rw [hm₁ k hk, hm₂ k hk,
        show (ι.comp ρ).toRingHom = ι.toRingHom.comp ρ.toRingHom from rfl, ← coordMap_coordMap,
        hρ.2 k hk, coordMap_map_zpow, coordMap_coordMap, ← Submodule.map_comp]
      refine congrArg (fun f => (coordMap _ (L k)).map f)
        (LinearMap.ext fun v => funext fun p => ?_)
      show ((x ^ e p : _ˣ) : (A[T;T⁻¹])[T;T⁻¹]) *
          (((y ^ e p : _ˣ) : (A[T;T⁻¹])[T;T⁻¹]) * v p) =
        (((y * x) ^ e p : _ˣ) : (A[T;T⁻¹])[T;T⁻¹]) * v p
      rw [(Commute.all y x).mul_zpow, Units.val_mul]
      ring

/-- **Maps that keep the parameter and the members respect the coactions.** -/
theorem IsWeightCoaction.natural {η' : B} {L' : ℕ → Submodule B (Fin 2 × Fin N → B)}
    {ρ' : B →ₐ[ℂ] B[T;T⁻¹]} (hρ : IsWeightCoaction e d η L n ρ) (hL : IsDetectedBy η L n)
    (hρ' : IsWeightCoaction e d η' L' n ρ') {φ : A →ₐ[ℂ] B} (hη : φ η = η')
    (hφ : ∀ k ≤ n, coordMap φ.toRingHom (L k) = L' k) (r : A) :
    ρ' (φ r) = eval₂ (C.comp φ.toRingHom) (unitT B) (ρ r) := by
  let g : A →ₐ[ℂ] B[T;T⁻¹] := (IsScalarTower.toAlgHom ℂ B _).comp φ
  obtain ⟨ψ, hψ, hψε, hm⟩ := hρ.exists_algHom_eval₂ g (unitT B)
  refine (DFunLike.congr_fun (hL _ (ρ'.comp φ) ψ ?_ fun k hk => ?_) r).trans (hψ r)
  · rw [AlgHom.comp_apply, hη, hρ'.1, hψε, coe_unitT_zpow, AlgHom.comp_apply, hη]
    rfl
  · rw [hm k hk, ← coordMap_algHom_comp, hφ k hk, hρ'.2 k hk,
      show g.toRingHom = (C : B →+* B[T;T⁻¹]).comp φ.toRingHom from rfl,
      ← coordMap_coordMap, hφ k hk]

omit η L ρ in
/-- The coaction of a universal chain meets the specification with parameter zero. -/
theorem isWeightCoaction_member {he : IsWeight e d} {W : Chain A N n} {σ : A →ₐ[ℂ] A[T;T⁻¹]}
    (hσ : W.map σ.toRingHom = (W.map C).scale (he.isShiftCompatible (unitT A))) :
    IsWeightCoaction e d 0 W.member n σ :=
  ⟨by rw [map_zero, map_zero, zero_mul], fun k _ => by
    rw [← member_map, hσ, member_scale, member_map]⟩

/-- A classifying square-zero deformed chain has a weight coaction. -/
theorem exists_isWeightCoaction_of_classifies {S : Finset (Frame N n)} {c : Fin n → ℂ}
    (hη : η * η = 0) (hL : IsDeformedChain n (deformationParam c η) L)
    (hf : IsDeformedFramed S L) (he : IsWeight e d)
    (hcl : ∀ (B : Type) [CommRing B] [Algebra ℂ B] (b : B), b * b = 0 →
      ∀ L' : ℕ → Submodule B (Fin 2 × Fin N → B), IsDeformedChain n (deformationParam c b) L' →
        IsDeformedFramed S L' →
          ∃ φ : A →ₐ[ℂ] B, φ η = b ∧ ∀ k ≤ n, coordMap φ.toRingHom (L k) = L' k) :
    ∃ ρ : A →ₐ[ℂ] A[T;T⁻¹], IsWeightCoaction e d η L n ρ := by
  let κ : A →ₐ[ℂ] A[T;T⁻¹] := IsScalarTower.toAlgHom ℂ A A[T;T⁻¹]
  have hd := (hL.map_algHom κ).scale (he.isShiftCompatible (unitT A))
  rw [show (fun k => ((unitT A ^ d : (A[T;T⁻¹])ˣ) : A[T;T⁻¹]) *
      deformationParam c (κ η) k) = deformationParam c (C η * T d) from funext fun k => by
    rw [mul_deformationParam, coe_unitT_zpow, mul_comm]
    rfl] at hd
  obtain ⟨ρ, hρη, hρ⟩ := hcl A[T;T⁻¹] (C η * T d)
    (by rw [mul_mul_mul_comm, ← map_mul, hη, map_zero, zero_mul]) _ hd
    ((hf.map κ.toRingHom).scale _)
  exact ⟨ρ, hρη, fun k hk => hρ k hk⟩

namespace IsUniversalDeformed

variable {S : Finset (Frame N n)} {c : Fin n → ℂ}
  {L : ℕ → Submodule R[ε] (Fin 2 × Fin N → R[ε])}

/-- Maps out of the universal deformed chain are determined by their values on `ε` and on it. -/
theorem isDetectedBy (hL : IsUniversalDeformed S c L) : IsDetectedBy ε L n :=
  fun B _ _ φ ψ hε h => by
    have he : φ ε * φ ε = 0 := by rw [← map_mul, eps_mul_eps, map_zero]
    exact (hL.2.2 B (φ ε) he _ (hL.1.map_algHom φ) (hL.2.1.map φ.toRingHom)).unique
      ⟨rfl, fun k _ => rfl⟩ ⟨hε.symm, fun k hk => (h k hk).symm⟩

/-- **The weight coaction of a universal deformed chain.** -/
theorem exists_isWeightCoaction (hL : IsUniversalDeformed S c L) (he : IsWeight e d) :
    ∃ ρ : R[ε] →ₐ[ℂ] R[ε][T;T⁻¹], IsWeightCoaction e d ε L n ρ :=
  exists_isWeightCoaction_of_classifies eps_mul_eps hL.1 hL.2.1 he fun B _ _ b hb L' hd hf =>
    (hL.2.2 B b hb L' hd hf).exists

end IsUniversalDeformed

end CautisKamnitzer

end
