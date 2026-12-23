import Canon.Lemmas.DerivedGeometry.EtaleLift.DerivationTest

/-!
# Null derivation tests force a quasi-isomorphism

Let `φ : B ⟶ A` be a map of semifree commutative dg algebras over a `ℚ`-algebra that is bijective
on `H₀` and injective on linear complexes, as the inclusion into a cell extension is.  If every
derivation test of positive degree is null, the cokernel of the map of linear complexes is
acyclic in positive degrees, so the fibre is acyclic and `φ` is bijective on homology.

## Main results

* `DerivedGeometry.FreeGenerators.eq_linearCombination_linearPart`: a derivation over the classes
  is linear in the linear part.
* `DerivedGeometry.hasAcyclicLinearFibre_of_nullTests`: the criterion.
-/

universe u

open CategoryTheory CommDGAlgCat DirectSum

namespace DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k] {A B : CommDGAlgCat.{u} k}

/-- A derivation over the classes is determined linearly by the linear part. -/
theorem FreeGenerators.eq_linearCombination_linearPart (G : FreeGenerators A)
    {N : Type u} [AddCommGroup N] [Module k N] [Module A.zeroHomology N]
    [IsScalarTower k A.zeroHomology N] {h : A.obj.carrier →ₗ[k] N} (h_one : h 1 = 0)
    (h_mul : ∀ a b, h (a * b) = G.classZero a • h b + G.classZero b • h a) (a : A.obj.carrier) :
    h a = Finsupp.linearCombination A.zeroHomology (fun i => h (G.gen i)) (G.linearPart a) := by
  induction a using G.induction_on with
  | hone => rw [h_one, G.linearPart_one, map_zero]
  | hzero => simp
  | hadd a b ha hb => simp [ha, hb]
  | hsmul c a ha =>
    rw [map_smul, map_smul, ha, ← algebraMap_smul A.zeroHomology c (G.linearPart a), map_smul,
      algebraMap_smul]
  | hgen i a ha =>
    rw [h_mul, G.linearPart_mul, map_add, map_smul, map_smul, G.linearPart_gen,
      Finsupp.linearCombination_single, one_smul, ha]

variable (GA : FreeGenerators A) (GB : FreeGenerators B) (φ : B ⟶ A)

/-- The map of linear complexes keeps the degrees of the generators. -/
theorem linearComplexMap_apply_eq_zero {n : ℕ} {x : GB.LinearModule}
    (hx : ∀ i, GB.degree i ≠ n → x i = 0) {i : GA.Index} (hi : GA.degree i ≠ n) :
    linearComplexMap GA GB φ x i = 0 := by
  induction x using Finsupp.induction_linear generalizing i with
  | zero => rw [LinearMap.map_zero]; simp
  | add a b _ _ =>
    show ((a + b).sum fun j h =>
      mapZeroHomology φ h • GA.linearPart (φ.hom.toAlgHom (GB.gen j))) i = 0
    rw [Finsupp.sum, Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun j hj => ?_
    by_cases hjn : GB.degree j = n
    · rw [Finsupp.smul_apply, GA.linearPart_apply_eq_zero (φ.hom.map_mem (GB.gen_mem j))
        (by rw [hjn]; exact_mod_cast hi), smul_zero]
    · exact absurd (hx j hjn) (Finsupp.mem_support_iff.1 hj)
  | single j h =>
    rw [linearComplexMap_single]
    by_cases hjn : GB.degree j = n
    · rw [Finsupp.smul_apply, GA.linearPart_apply_eq_zero (φ.hom.map_mem (GB.gen_mem j))
        (by rw [hjn]; exact_mod_cast hi), smul_zero]
    · have h0 := hx j hjn
      rw [Finsupp.single_eq_same] at h0
      simp [h0]

/-- The map of linear complexes commutes with the differentials. -/
theorem linearComplexMap_linearD (x : GB.LinearModule) :
    linearComplexMap GA GB φ (GB.linearD x) = GA.linearD (linearComplexMap GA GB φ x) := by
  induction x using Finsupp.induction_linear with
  | zero => rw [map_zero GB.linearD, LinearMap.map_zero, map_zero]
  | add a b ha hb => simp only [LinearMap.map_add, ha, hb]
  | single i h =>
    rw [GB.linearD_single, LinearMap.map_smulₛₗ, linearComplexMap_single, map_smul,
      ← GA.linearPart_d, ← φ.hom.map_d, linearPart_map GA GB φ]
    rfl

open Classical in
/-- Filtering by degree commutes with the map of linear complexes. -/
theorem linearComplexMap_filter (n : ℕ) (x : GB.LinearModule) :
    linearComplexMap GA GB φ (x.filter fun i => GB.degree i = n) =
      (linearComplexMap GA GB φ x).filter fun i => GA.degree i = n := by
  induction x using Finsupp.induction_linear with
  | zero => rw [Finsupp.filter_zero, LinearMap.map_zero, Finsupp.filter_zero]
  | add a b ha hb => simp only [Finsupp.filter_add, LinearMap.map_add, ha, hb]
  | single i h =>
    by_cases hi : GB.degree i = n
    · rw [Finsupp.filter_single_of_pos (fun j => GB.degree j = n) hi]
      refine ((Finsupp.filter_eq_self_iff _ _).2 fun j hj => ?_).symm
      by_contra hjn
      exact hj (linearComplexMap_apply_eq_zero GA GB φ (n := n)
        (fun l hl => Finsupp.single_eq_of_ne fun e => hl (by rw [e, hi])) hjn)
    · rw [Finsupp.filter_single_of_neg (fun j => GB.degree j = n) hi, LinearMap.map_zero, eq_comm,
        Finsupp.filter_eq_zero_iff]
      exact fun j hj => linearComplexMap_apply_eq_zero GA GB φ (n := GB.degree i)
        (fun l hl => Finsupp.single_eq_of_ne fun e => hl (by rw [e])) fun e => hi (e ▸ hj)

open Classical in
/-- Filtering by degree shifts through the differential of the linear complex. -/
theorem linearD_filter (G : FreeGenerators A) (n : ℕ) (x : G.LinearModule) :
    G.linearD (x.filter fun i => G.degree i = n + 1) =
      (G.linearD x).filter fun i => G.degree i = n := by
  induction x using Finsupp.induction_linear with
  | zero => rw [Finsupp.filter_zero, map_zero, Finsupp.filter_zero]
  | add a b ha hb => simp only [Finsupp.filter_add, LinearMap.map_add, ha, hb]
  | single i h =>
    have hd : ∀ j, (G.degree j : ℤ) ≠ G.degree i - 1 → G.linearPart (A.obj.d (G.gen i)) j = 0 :=
      fun j hj => G.linearPart_apply_eq_zero (A.obj.d_mem (G.gen_mem i)) hj
    by_cases hi : G.degree i = n + 1
    · rw [Finsupp.filter_single_of_pos (fun j => G.degree j = n + 1) hi, G.linearD_single]
      refine ((Finsupp.filter_eq_self_iff _ _).2 fun j hj => ?_).symm
      by_contra hjn
      exact hj (by rw [Finsupp.smul_apply, hd j (by omega), smul_zero])
    · rw [Finsupp.filter_single_of_neg (fun j => G.degree j = n + 1) hi, LinearMap.map_zero, eq_comm,
        G.linearD_single, Finsupp.filter_eq_zero_iff]
      intro j hj
      rw [Finsupp.smul_apply, hd j (by omega), smul_zero]

variable {GA GB φ} in
/-- A cycle of the cokernel of the map of linear complexes in degree `n + 1` bounds when the
tests of that degree are null. -/
theorem exists_eq_add_linearD (n : ℕ) (hH : Function.Bijective (mapZeroHomology φ))
    (hT : NullTests φ GA.classZero ((n : ℤ) + 1)) {y : GA.LinearModule}
    (hy : ∀ i, GA.degree i ≠ n + 1 → y i = 0) {x : GB.LinearModule}
    (hxy : linearComplexMap GA GB φ x = GA.linearD y) :
    ∃ (x₁ : GB.LinearModule) (y₂ : GA.LinearModule),
      (∀ i, GB.degree i ≠ n + 1 → x₁ i = 0) ∧ (∀ i, GA.degree i ≠ n + 2 → y₂ i = 0) ∧
        y = linearComplexMap GA GB φ x₁ + GA.linearD y₂ := by
  classical
  let : RingHomSurjective (mapZeroHomology φ).toRingHom := ⟨hH.2⟩
  -- The generators of degree `n + 1`, modulo boundaries and the source.
  let S : Submodule A.zeroHomology GA.LinearModule :=
    (LinearMap.range GA.linearD ⊔ LinearMap.range (linearComplexMap GA GB φ)) ⊔
      Submodule.span A.zeroHomology (Set.range fun i : {i // GA.degree i ≠ n + 1} =>
        Finsupp.single i.1 (1 : A.zeroHomology))
  have hoff : ∀ z : GA.LinearModule, (∀ i, GA.degree i = n + 1 → z i = 0) → z ∈ S := fun z hz => by
    rw [← z.sum_single]
    refine Submodule.sum_mem _ fun i hi => Submodule.mem_sup_right ?_
    rw [← Finsupp.smul_single_one]
    exact Submodule.smul_mem _ _
      (Submodule.subset_span ⟨⟨i, fun e => Finsupp.mem_support_iff.1 hi (hz i e)⟩, rfl⟩)
  let D : A.obj.carrier →ₗ[k] GA.LinearModule ⧸ S := (S.mkQ.restrictScalars k) ∘ₗ GA.linearPart
  have hD : IsDerivationInto φ GA.classZero D ((n : ℤ) + 1) := by
    refine ⟨fun m hm a ha => ?_, fun r => ?_, fun a b => ?_⟩
    · exact (Submodule.Quotient.mk_eq_zero S).2
        (hoff _ fun i hi => GA.linearPart_apply_eq_zero ha (by omega))
    · exact (Submodule.Quotient.mk_eq_zero S).2 (Submodule.mem_sup_left (Submodule.mem_sup_right
        ⟨GB.linearPart r, (linearPart_map GA GB φ r).symm⟩))
    · show S.mkQ (GA.linearPart (a * b)) = _
      rw [GA.linearPart_mul, map_add, map_smul, map_smul]
      rfl
  have hDd : ∀ a, D (A.obj.d a) = 0 := fun a =>
    (Submodule.Quotient.mk_eq_zero S).2 (Submodule.mem_sup_left (Submodule.mem_sup_left
      ⟨GA.linearPart a, (GA.linearPart_d a).symm⟩))
  obtain ⟨h, hh, hDh⟩ := hT _ D hD hDd
  -- The primitive kills the image of the source.
  let H := Finsupp.linearCombination A.zeroHomology fun i => h (GA.gen i)
  have hHmap : ∀ x, H (linearComplexMap GA GB φ x) = 0 := fun x => by
    induction x using Finsupp.induction_linear with
    | zero => rw [LinearMap.map_zero, map_zero]
    | add a b ha hb => simp only [LinearMap.map_add, ha, hb, add_zero]
    | single i c =>
      rw [linearComplexMap_single, map_smul, ← GA.eq_linearCombination_linearPart hh.map_one hh.leibniz,
        hh.map_image, smul_zero]
  obtain ⟨a, ha, haj⟩ := GA.exists_linearPart_eq (n := n + 1) (Nat.le_add_left 1 n) y hy
  have hyS : y ∈ S := by
    rw [← haj, ← Submodule.Quotient.mk_eq_zero]
    show D a = 0
    rw [hDh, GA.eq_linearCombination_linearPart hh.map_one hh.leibniz, GA.linearPart_d, haj, ← hxy]
    exact hHmap x
  obtain ⟨p, hp, q, hq, hpq⟩ := Submodule.mem_sup.1 hyS
  obtain ⟨_, ⟨w, rfl⟩, _, ⟨v, rfl⟩, hwv⟩ := Submodule.mem_sup.1 hp
  refine ⟨v.filter fun i => GB.degree i = n + 1, w.filter fun i => GA.degree i = n + 2,
    fun i hi => by simp [hi], fun i hi => by simp [hi], ?_⟩
  have hq0 : q.filter (fun i => GA.degree i = n + 1) = 0 := by
    rw [Finsupp.filter_eq_zero_iff]
    intro i hi
    clear hpq
    induction hq using Submodule.span_induction with
    | zero => rfl
    | add a b _ _ ha hb => rw [Finsupp.add_apply, ha, hb, add_zero]
    | smul c a _ ha => rw [Finsupp.smul_apply, ha, smul_zero]
    | mem z hz =>
      obtain ⟨l, rfl⟩ := hz
      exact Finsupp.single_eq_of_ne fun e => l.2 (e ▸ hi)
  rw [linearComplexMap_filter, show n + 2 = (n + 1) + 1 from rfl, linearD_filter GA (n + 1) w,
    ← Finsupp.filter_add, add_comm (linearComplexMap GA GB φ v), hwv]
  have := congrArg (fun z : GA.LinearModule => z.filter fun i => GA.degree i = n + 1) hpq
  simp only [Finsupp.filter_add, hq0, add_zero] at this
  rw [this]
  refine ((Finsupp.filter_eq_self_iff _ _).2 fun i hi => ?_).symm
  by_contra hne
  exact hi (hy i hne)

/-- **Hurewicz criterion.** A map that is bijective on `H₀`, injective on linear complexes and
has null derivation tests in positive degrees has an acyclic fibre of linear complexes. -/
theorem hasAcyclicLinearFibre_of_nullTests (hH : Function.Bijective (mapZeroHomology φ))
    (hinj : Function.Injective (linearComplexMap GA GB φ))
    (hT : ∀ j : ℕ, 1 ≤ j → NullTests φ GA.classZero j) : HasAcyclicLinearFibre φ GB := by
  refine hasAcyclicLinearFibre_of_linearComplex GA GB φ hH fun n x y _ hy _ hxy => ?_
  obtain ⟨x₁, y₂, hx₁, hy₂, e⟩ := exists_eq_add_linearD n hH
    (by simpa using hT (n + 1) (Nat.le_add_left 1 n)) hy hxy
  refine ⟨x₁, y₂, hx₁, hy₂, hinj ?_, by rw [e, add_sub_cancel_left]⟩
  rw [hxy, e, map_add, GA.linearD_linearD, add_zero, ← linearComplexMap_linearD]

end DerivedGeometry
