import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Connectivity
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.LinearComplex

/-!
# Connectivity in terms of linear complexes

A map of semifree algebras induces a semilinear map of linear complexes. If it is bijective on
`H₀` and the fibre of the map of linear complexes is acyclic, the map is bijective on homology.
The flatness wanted in degree one comes for free: changes of coordinates congruent to the identity
move an element whose linear part vanishes only by products of two boundaries.

* `CommDGAlgCat.mapZeroHomology`: the map on `H₀`;
* `DerivedGeometry.linearComplexMap`: the map of linear complexes;
* `DerivedGeometry.hasAcyclicLinearFibre_of_linearComplex`: the criterion.
-/

universe u

open CategoryTheory DirectSum

namespace CommDGAlgCat

variable {k : Type u} [CommRing k] {A B : CommDGAlgCat.{u} k}

/-- The map on `H₀` induced by a map. -/
noncomputable def mapZeroHomology (φ : B ⟶ A) : B.zeroHomology →ₐ[k] A.zeroHomology :=
  Ideal.Quotient.liftₐ B.zeroBoundaries (A.toZeroHomology.comp (zeroCyclesMap φ)) fun z hz => by
    obtain ⟨y, hy, hyz⟩ := hz
    refine Ideal.Quotient.eq_zero_iff_mem.2 ⟨φ.hom.toAlgHom y, φ.hom.map_mem hy, ?_⟩
    rw [← φ.hom.map_d, hyz]
    rfl

end CommDGAlgCat

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {A B : CommDGAlgCat.{u} k} (GA : FreeGenerators A)
  (GB : FreeGenerators B) (φ : B ⟶ A)

theorem classZero_map (b : B.obj.carrier) :
    GA.classZero (φ.hom.toAlgHom b) = CommDGAlgCat.mapZeroHomology φ (GB.classZero b) := by
  refine congrArg A.toZeroHomology (Subtype.ext ?_)
  show (decompose A.obj.deg (φ.hom.toAlgHom b) 0 : A.obj.carrier) =
    φ.hom.toAlgHom (decompose B.obj.deg b 0 : B.obj.carrier)
  rw [CommDGAlgCat.map_decompose]

/-- The semilinear map of linear complexes induced by a map. -/
noncomputable def linearComplexMap :
    GB.LinearModule →ₛₗ[(CommDGAlgCat.mapZeroHomology φ).toRingHom] GA.LinearModule where
  toFun m := m.sum fun i h =>
    CommDGAlgCat.mapZeroHomology φ h • GA.linearPart (φ.hom.toAlgHom (GB.gen i))
  map_add' m m' := Finsupp.sum_add_index' (by simp) (by simp [add_smul])
  map_smul' h m := by
    rw [Finsupp.sum_smul_index' (by simp), Finsupp.smul_sum]
    simp [mul_smul]

theorem linearComplexMap_single (i : GB.Index) (h : B.zeroHomology) :
    linearComplexMap GA GB φ (Finsupp.single i h) =
      CommDGAlgCat.mapZeroHomology φ h • GA.linearPart (φ.hom.toAlgHom (GB.gen i)) := by
  show (Finsupp.single i h).sum (fun i h =>
    CommDGAlgCat.mapZeroHomology φ h • GA.linearPart (φ.hom.toAlgHom (GB.gen i))) = _
  exact Finsupp.sum_single_index (by simp)

variable [Algebra ℚ k]

/-- The map of linear complexes computes the linear part of an image. -/
theorem linearPart_map (b : B.obj.carrier) :
    GA.linearPart (φ.hom.toAlgHom b) = linearComplexMap GA GB φ (GB.linearPart b) := by
  induction b using GB.induction_on with
  | hone => rw [map_one, GA.linearPart_one, GB.linearPart_one, map_zero]
  | hzero => rw [map_zero, map_zero, map_zero, LinearMap.map_zero]
  | hadd a b ha hb => rw [map_add, map_add, map_add, ha, hb, LinearMap.map_add]
  | hsmul c a ha =>
    rw [map_smul, map_smul, ha, map_smul, ← algebraMap_smul B.zeroHomology c (GB.linearPart a),
      LinearMap.map_smulₛₗ]
    show _ = CommDGAlgCat.mapZeroHomology φ (algebraMap k _ c) • _
    rw [AlgHom.commutes, algebraMap_smul]
  | hgen i a ha =>
    rw [map_mul, GA.linearPart_mul, GB.linearPart_mul, ha, map_add, map_smulₛₗ, map_smulₛₗ,
      GB.linearPart_gen, linearComplexMap_single, map_one, one_smul, classZero_map GA GB,
      classZero_map GA GB]
    rfl

variable {GB}

/-- An element of degree zero with vanishing linear part only moves by products of two
boundaries under changes of coordinates congruent to the identity. -/
theorem isFlatBoundary_of_linearPart_eq_zero {f : B.obj.carrier} (hf : f ∈ B.obj.deg 0)
    (h : GB.linearPart f = 0) : IsFlatBoundary GB f := by
  intro y hy hyx
  have hsq : ∀ x ∈ boundaryZero B, ∀ x' ∈ boundaryZero B, x * x' ∈ boundarySquare B := by
    rintro _ ⟨c, hc, rfl⟩ _ ⟨e, he, rfl⟩
    exact Submodule.subset_span ⟨c, hc, e, he, rfl⟩
  have hsq' : ∀ a ∈ B.obj.deg 0, ∀ x ∈ boundarySquare B, a * x ∈ boundarySquare B := by
    intro a ha x hx
    induction hx using Submodule.span_induction with
    | zero => simp
    | add p q _ _ hp hq => rw [mul_add]; exact add_mem hp hq
    | smul c p _ hp => rw [Algebra.mul_smul_comm]; exact Submodule.smul_mem _ c hp
    | mem p hp =>
      obtain ⟨c, hc, e, he, rfl⟩ := hp
      rw [← mul_assoc]
      exact hsq _ (mul_mem_boundaryZero GB ha ⟨c, hc, rfl⟩) _ ⟨e, he, rfl⟩
  let C : B.obj.carrier → Prop := fun r => r ∈ B.obj.deg 0 ∧
    ∃ c : GB.Index →₀ B.obj.carrier, (∀ i, c i ∈ B.obj.deg 0) ∧
      (∀ i, GB.degree i ≠ 0 → c i = 0) ∧ (∀ i, GB.classZero (c i) = GB.linearPart r i) ∧
      GB.extend y r - r - (c.sum fun i p => p * (y i - GB.gen i)) ∈ boundarySquare B
  have key : C f := by
    refine GB.deg_induction (C := C) ?_ ?_ ?_ ?_ ?_ hf
    · exact ⟨SetLike.one_mem_graded B.obj.deg, 0, fun _ => zero_mem _, fun _ _ => rfl,
        fun i => by simp [GB.linearPart_one], by simp [GB.extend_one]⟩
    · exact ⟨zero_mem _, 0, fun _ => zero_mem _, fun _ _ => rfl, fun i => by simp, by simp⟩
    · rintro r r' ⟨hr, c, hc₁, hc₂, hc₃, hc₄⟩ ⟨hr', e, he₁, he₂, he₃, he₄⟩
      refine ⟨add_mem hr hr', c + e, fun i => add_mem (hc₁ i) (he₁ i),
        fun i hi => by simp [hc₂ i hi, he₂ i hi], fun i => by simp [hc₃, he₃], ?_⟩
      rw [map_add, Finsupp.sum_add_index' (by simp) (by simp [add_mul])]
      convert add_mem hc₄ he₄ using 1
      abel
    · rintro s r ⟨hr, c, hc₁, hc₂, hc₃, hc₄⟩
      refine ⟨Submodule.smul_mem _ s hr, s • c, fun i => Submodule.smul_mem _ s (hc₁ i),
        fun i hi => by simp [hc₂ i hi], fun i => by simp [hc₃], ?_⟩
      rw [map_smul, Finsupp.sum_smul_index' (by simp)]
      convert Submodule.smul_mem _ s hc₄ using 1
      simp [smul_sub, Finsupp.smul_sum, Algebra.smul_mul_assoc]
    · intro j hj r ⟨hr, c, hc₁, hc₂, hc₃, hc₄⟩
      have hj0 : GB.degree j = 0 := by omega
      have hx : GB.gen j ∈ B.obj.deg 0 := by simpa [hj0] using GB.gen_mem j
      have hyj : y j - GB.gen j ∈ boundaryZero B := hyx j hj0
      have hd : GB.extend y r - r ∈ boundaryZero B := by
        have := extend_sub_mem_boundaryZero GB GB hy GB.gen_mem hyx hr
        rwa [GB.extend_gen_eq_self] at this
      refine ⟨by simpa using SetLike.mul_mem_graded hx hr,
        c.mapRange (GB.gen j * ·) (mul_zero _) + Finsupp.single j r, fun i => ?_, fun i hi => ?_,
        fun i => ?_, ?_⟩
      · classical
        rw [Finsupp.add_apply, Finsupp.mapRange_apply, Finsupp.single_apply]
        refine add_mem (by simpa using SetLike.mul_mem_graded hx (hc₁ i)) ?_
        split_ifs
        exacts [hr, zero_mem _]
      · have : i ≠ j := fun e => hi (e ▸ hj0)
        simp [hc₂ i hi, Finsupp.single_eq_of_ne this]
      · rw [GB.linearPart_mul, GB.linearPart_gen, Finsupp.add_apply, Finsupp.mapRange_apply,
          Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply, map_add, map_mul, hc₃,
          smul_eq_mul, smul_eq_mul]
        by_cases hij : i = j
        · subst hij; simp
        · simp [Finsupp.single_eq_of_ne hij]
      · rw [GB.extend_gen_mul hy, Finsupp.sum_add_index' (by simp) (by simp [add_mul]),
          Finsupp.sum_mapRange_index (by simp), Finsupp.sum_single_index (by simp)]
        have e : y j * GB.extend y r - GB.gen j * r -
            ((c.sum fun i p => GB.gen j * p * (y i - GB.gen i)) + r * (y j - GB.gen j)) =
          GB.gen j * (GB.extend y r - r - c.sum fun i p => p * (y i - GB.gen i)) +
            (y j - GB.gen j) * (GB.extend y r - r) := by
          rw [B.property hr (show y j - GB.gen j ∈ B.obj.deg 0 from boundaryZero_le_deg hyj),
            mul_zero, Int.negOnePow_zero, Units.val_one, one_smul,
            show (c.sum fun i p => GB.gen j * p * (y i - GB.gen i)) =
              GB.gen j * c.sum fun i p => p * (y i - GB.gen i) by
            rw [Finsupp.mul_sum]; simp [mul_assoc]]
          noncomm_ring
        rw [e]
        exact add_mem (hsq' _ hx _ hc₄) (hsq _ hyj _ hd)
  obtain ⟨-, c, hc₁, hc₂, hc₃, hc₄⟩ := key
  have hsum : (c.sum fun i p => p * (y i - GB.gen i)) ∈ boundarySquare B :=
    Submodule.sum_mem _ fun i _ => by
      show c i * (y i - GB.gen i) ∈ _
      by_cases hi : GB.degree i = 0
      · refine hsq _ ((GB.classZero_eq_zero_iff (hc₁ i)).1 ?_) _ (hyx i hi)
        rw [hc₃, h, Finsupp.zero_apply]
      · rw [hc₂ i hi, zero_mul]
        exact zero_mem _
  simpa using add_mem hc₄ hsum

variable (GB) in
/-- **Connectivity criterion.** The map is bijective on `H₀` and every cycle of the fibre of
linear complexes bounds. -/
theorem hasAcyclicLinearFibre_of_linearComplex
    (hH : Function.Bijective (CommDGAlgCat.mapZeroHomology φ))
    (hfib : ∀ (n : ℕ) (x : GB.LinearModule) (y : GA.LinearModule),
      (∀ i, GB.degree i ≠ n → x i = 0) → (∀ i, GA.degree i ≠ n + 1 → y i = 0) →
      GB.linearD x = 0 → linearComplexMap GA GB φ x = GA.linearD y →
      ∃ (x₁ : GB.LinearModule) (y₂ : GA.LinearModule),
        (∀ i, GB.degree i ≠ n + 1 → x₁ i = 0) ∧ (∀ i, GA.degree i ≠ n + 2 → y₂ i = 0) ∧
          x = GB.linearD x₁ ∧ y - linearComplexMap GA GB φ x₁ = GA.linearD y₂) :
    HasAcyclicLinearFibre φ GB where
  injective_zero b hb hφb := by
    have hφ : φ.hom.toAlgHom b ∈ A.obj.deg 0 := φ.hom.map_mem hb
    rw [← GA.classZero_eq_zero_iff hφ, classZero_map GA GB] at hφb
    exact (GB.classZero_eq_zero_iff hb).1 (hH.1 (hφb.trans (map_zero _).symm))
  surjective_zero a ha := by
    obtain ⟨h, hh⟩ := hH.2 (GA.classZero a)
    obtain ⟨b, hb, rfl⟩ := GB.exists_classZero_eq h
    refine ⟨b, hb, (GA.classZero_eq_zero_iff (sub_mem ha (φ.hom.map_mem hb))).1 ?_⟩
    rw [map_sub, classZero_map GA GB, hh, sub_self]
  linear_one a ha hda := by
    obtain ⟨x₁, y₂, hx₁, hy₂, hx, hy⟩ := hfib 0 0 (GA.linearPart a) (fun i _ => rfl)
      (fun i hi => GA.linearPart_apply_eq_zero ha (by simpa using hi)) (map_zero _)
      (by rw [map_zero, ← GA.linearPart_d, hda, map_zero])
    obtain ⟨b, hb, hb'⟩ := GB.exists_linearPart_eq le_rfl x₁ hx₁
    obtain ⟨c, hc, hc'⟩ := GA.exists_linearPart_eq (n := 2) (by omega) y₂ hy₂
    rw [Nat.cast_one] at hb
    rw [Nat.cast_ofNat] at hc
    refine ⟨b, hb, c, hc, ?_, isFlatBoundary_of_linearPart_eq_zero
      (by simpa using B.obj.d_mem hb) (by rw [GB.linearPart_d, hb', ← hx])⟩
    rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) from Nat.cast_one.symm, GA.mem_indecomposableKernel_iff le_rfl
      (by simpa using sub_mem (sub_mem ha (φ.hom.map_mem hb)) (by simpa using A.obj.d_mem hc)),
      map_sub, map_sub, GA.linearPart_d, hc', linearPart_map GA GB, hb', hy, sub_self]
  linear n hn b hb hdb a ha hba := by
    obtain ⟨x₁, y₂, hx₁, hy₂, hx, hy⟩ := hfib n (GB.linearPart b) (GA.linearPart a)
      (fun i hi => GB.linearPart_apply_eq_zero hb (by exact_mod_cast hi))
      (fun i hi => GA.linearPart_apply_eq_zero ha (by omega))
      (by rw [← GB.linearPart_d, hdb, map_zero])
      (by rw [← GA.linearPart_d, ← hba, linearPart_map GA GB])
    obtain ⟨b₁, hb₁, hb₁'⟩ := GB.exists_linearPart_eq (n := n + 1) (by omega) x₁ hx₁
    obtain ⟨c, hc, hc'⟩ := GA.exists_linearPart_eq (n := n + 2) (by omega) y₂ hy₂
    rw [Nat.cast_add, Nat.cast_one] at hb₁
    rw [Nat.cast_add, Nat.cast_ofNat] at hc
    refine ⟨b₁, hb₁, c, hc, ?_, ?_⟩
    · rw [GB.mem_indecomposableKernel_iff hn (sub_mem hb (by simpa using B.obj.d_mem hb₁)),
        map_sub, GB.linearPart_d, hb₁', ← hx, sub_self]
    · have hmem : a - φ.hom.toAlgHom b₁ - A.obj.d c ∈ A.obj.deg ((n : ℤ) + 1) :=
        sub_mem (sub_mem ha (φ.hom.map_mem hb₁))
          (by simpa [show (n : ℤ) + 2 - 1 = n + 1 by ring] using A.obj.d_mem hc)
      rw [show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by push_cast; ring] at hmem ⊢
      rw [GA.mem_indecomposableKernel_iff (by omega) hmem, map_sub, map_sub, GA.linearPart_d, hc',
        linearPart_map GA GB, hb₁', hy, sub_self]

end DerivedGeometry
