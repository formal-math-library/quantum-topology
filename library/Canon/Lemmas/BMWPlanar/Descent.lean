/-
From the planar algebra BMW to the algebras of Birman, Murakami and Wenzl: injectivity at generic
parameters and descent to every point.
-/
import Canon.Lemmas.BMWPlanar.MarkovRules
import Canon.Lemmas.BMWPlanar.RelationsBaseChange
import Canon.Lemmas.BMW.BaseChange
import Canon.Lemmas.BMW.GenericBasis

/-!
# From the planar algebra BMW back to the Birman–Murakami–Wenzl algebras

Let `ψ` be an algebra map from the Birman–Murakami–Wenzl algebra on `n` strands to the `n`-th
algebra of the planar algebra BMW that takes the generators to the placed boxes.

* Over the ring of Laurent polynomials in the two parameters, `ψ` is injective as soon as there
  is a linear form on the closed networks that is `1` on the empty network: the closure is then a
  linear form with the Markov rules, and such forms are nondegenerate
  (`PlanarAlgebraB.BMW.injective_of_generic`).
* If `ψ` is bijective over a ring `K`, then for every ring homomorphism `K →+* K'` there is an
  algebra map from the planar algebra over `K'`, at the images of the parameters, to the
  Birman–Murakami–Wenzl algebra that takes the placed boxes to the generators and their inverses:
  a tangle goes to the image of its preimage under `ψ`, and the relations at the images of the
  parameters are images of relations (`PlanarAlgebraB.BMW.exists_algHom_of_bijective`).
* Together, for all non-zero complex parameters
  (`PlanarAlgebraB.BMW.exists_algHom_presented_of_generic`).
-/

namespace PlanarAlgebraB

universe u w

namespace Presented

variable {L : ℕ → Type u} (K : Type w) [CommRing K]
  (R : Set (Σ j : ℕ, MonoidAlgebra K (TangleB L false j j)))

/-- An algebra map on combinations of tangles that vanishes on the consequences of the relations
descends to the algebra of the planar algebra. -/
theorem exists_algHom_of_le_ker (k : ℕ) {A : Type*} [Ring A] [Algebra K A]
    (f : MonoidAlgebra K (TangleB L false k k) →ₐ[K] A)
    (h : relationSpan K R k ≤ LinearMap.ker f.toLinearMap) :
    ∃ F : Presented K R k →ₐ[K] A, ∀ y, F (mk K R k y) = f y := by
  have hle : (relationIdeal K R k).ringCon ≤ RingCon.ker f.toRingHom := by
    intro y z hyz
    have hm : y - z ∈ relationSpan K R k :=
      (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).1 ((TwoSidedIdeal.rel_iff _ y z).1 hyz)
    have h0 := h hm
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at h0
    exact h0
  exact ⟨RingCon.liftₐ _ f hle, fun y => rfl⟩

end Presented

namespace BMW

open BMWAlgebraB

/-! ### Injectivity at generic parameters -/

section Generic

/-- The value of a closed string is not zero in the ring of Laurent polynomials. -/
theorem delta_generic_ne_zero : BMWAlgebraB.delta genericA genericX ≠ 0 := by
  intro h
  have h1 := BMWAlgebraB.map_delta (genericEval 1 1 : GenericRing →+* ℂ) genericA genericX
  have ha : Units.map ((genericEval 1 1 : GenericRing →+* ℂ) : GenericRing →* ℂ) genericA = 1 :=
    Units.ext (genericEval_genericA 1 1)
  have hx : Units.map ((genericEval 1 1 : GenericRing →+* ℂ) : GenericRing →* ℂ) genericX = 1 :=
    Units.ext (genericEval_genericX 1 1)
  rw [h, map_zero, ha, hx] at h1
  norm_num [BMWAlgebraB.delta] at h1

variable {n : ℕ}
  (ψ : BMWAlgebraB GenericRing genericA genericX n →ₐ[GenericRing]
    Presented GenericRing (relationsWithLoop genericA genericX) n)
  (hψ : ∀ i : Fin (n - 1),
    ψ (BMWAlgebraB.g genericA genericX i : BMWAlgebraB GenericRing genericA genericX n) =
        Presented.mk GenericRing (relationsWithLoop genericA genericX) n (MonoidAlgebra.of _ _
          (place (if (i : ℕ) % 2 = 0 then Label.R else Label.Q) n i)) ∧
      ψ (((BMWAlgebraB.g genericA genericX i)⁻¹ : (BMWAlgebraB GenericRing genericA genericX n)ˣ) :
          BMWAlgebraB GenericRing genericA genericX n) =
        Presented.mk GenericRing (relationsWithLoop genericA genericX) n (MonoidAlgebra.of _ _
          (place (if (i : ℕ) % 2 = 0 then Label.Q else Label.R) n i)))
  (Z : Presented GenericRing (relationsWithLoop genericA genericX) 0 →ₗ[GenericRing] GenericRing)
  (hZ : Z 1 = 1)

include hψ hZ

/-- Over the ring of Laurent polynomials in the two parameters, an algebra map from the
Birman–Murakami–Wenzl algebra to the planar algebra BMW that takes the generators to the placed
boxes is injective, if some linear form on the closed networks is `1` on the empty network. -/
theorem injective_of_generic : Function.Injective ψ := by
  refine (injective_iff_map_eq_zero ψ).2 fun w hw => ?_
  refine eq_zero_of_trace_mul_eq_zero_of_isDomain genericA genericX
    algebraicIndependent_genericRing n
    (Z.comp ((Presented.closure GenericRing _ n).comp ψ.toLinearMap)) ?_ ?_ ?_ ?_
  · show Z (Presented.closure GenericRing _ n (ψ 1)) ≠ 0
    rw [map_one, closure_one, map_smul, hZ, smul_eq_mul, mul_one]
    exact pow_ne_zero n delta_generic_ne_zero
  · intro t ht u hu v hv
    show _ * Z (Presented.closure GenericRing _ n (ψ (u * gSeq genericA genericX n t * v))) =
      _ * Z (Presented.closure GenericRing _ n (ψ (u * v)))
    have h := congrArg Z (delta_smul_closure_mul_gSeq_mul genericA genericX ψ hψ ht hu hv)
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h
    exact h
  · intro t ht u hu v hv
    show _ * Z (Presented.closure GenericRing _ n (ψ (u * eSeq genericA genericX n t * v))) =
      Z (Presented.closure GenericRing _ n (ψ (u * v)))
    have h := congrArg Z (delta_smul_closure_mul_eSeq_mul genericA genericX ψ hψ ht hu hv)
    rw [map_smul, smul_eq_mul] at h
    exact h
  · intro y
    show Z (Presented.closure GenericRing _ n (ψ (w * y))) = 0
    rw [map_mul, hw, zero_mul, map_zero, map_zero]

end Generic

/-! ### Descent along a ring homomorphism -/

section Descent

variable {K K' : Type*} [CommRing K] [CommRing K'] (f : K →+* K') (a x : Kˣ) {n : ℕ}
  (ψ : BMWAlgebraB K a x n →ₐ[K] Presented K (relationsWithLoop a x) n)
  (hψ : Function.Bijective ψ)

/-- A tangle acts on the Birman–Murakami–Wenzl algebra over `K'` as the image of its preimage
under a bijective map `ψ` over `K`. -/
noncomputable def descentHom :
    TangleB Label false n n →*
      BMWAlgebraB K' (Units.map (f : K →* K') a) (Units.map (f : K →* K') x) n where
  toFun T := BMWAlgebraB.mapRingHom f a x n
    ((AlgEquiv.ofBijective ψ hψ).symm (Presented.mk K _ n (MonoidAlgebra.of K _ T)))
  map_one' := by rw [map_one, map_one, map_one, map_one]
  map_mul' S T := by rw [map_mul, map_mul, map_mul, map_mul]

/-- The linear extension of `descentHom`, on the image of a combination of tangles over `K`. -/
theorem lift_descentHom_mapRingHom (y : MonoidAlgebra K (TangleB Label false n n)) :
    MonoidAlgebra.lift K' _ _ (descentHom f a x ψ hψ)
        (MonoidAlgebra.mapRingHom (TangleB Label false n n) f y) =
      BMWAlgebraB.mapRingHom f a x n ((AlgEquiv.ofBijective ψ hψ).symm (Presented.mk K _ n y)) := by
  induction y using MonoidAlgebra.induction_linear with
  | zero => rw [map_zero, map_zero, map_zero, map_zero, map_zero]
  | add y z hy hz => rw [map_add, map_add, hy, hz, map_add, map_add, map_add]
  | single T c =>
    rw [MonoidAlgebra.mapRingHom_single, MonoidAlgebra.lift_single, mk_single_eq_smul_mk_of,
      map_smul, BMWAlgebraB.mapRingHom_smul]
    rfl

/-- The linear extension of `descentHom` vanishes on the consequences of the relations at the
images of the parameters. -/
theorem relationSpan_le_ker_lift_descentHom :
    relationSpan K' (relationsWithLoop (Units.map (f : K →* K') a) (Units.map (f : K →* K') x)) n ≤
      LinearMap.ker (MonoidAlgebra.lift K' _ _ (descentHom f a x ψ hψ)).toLinearMap := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨j, r, A, hr, rfl⟩
  obtain ⟨r', hr', rfl⟩ := exists_mem_relationsWithLoop_eq_mapRingHom f a x hr
  show MonoidAlgebra.lift K' _ _ (descentHom f a x ψ hψ) _ = 0
  rw [mapDomain_mapRingHom, lift_descentHom_mapRingHom, mk_act_relation_eq_zero hr' A, map_zero,
    map_zero]

include hψ in
/-- **Descent.**  If the map `ψ` from the Birman–Murakami–Wenzl algebra to the planar algebra
BMW over `K`, which takes the generators and their inverses to the placed boxes, is bijective,
then for every ring homomorphism `f : K →+* K'` there is an algebra map from the planar algebra
over `K'` at the images of the parameters to the Birman–Murakami–Wenzl algebra that takes the
placed boxes to the generators and their inverses. -/
theorem exists_algHom_of_bijective
    (hgen : ∀ i : Fin (n - 1),
      ψ (BMWAlgebraB.g a x i : BMWAlgebraB K a x n) =
          Presented.mk K (relationsWithLoop a x) n (MonoidAlgebra.of K _
            (place (if (i : ℕ) % 2 = 0 then Label.R else Label.Q) n i)) ∧
        ψ (((BMWAlgebraB.g a x i)⁻¹ : (BMWAlgebraB K a x n)ˣ) : BMWAlgebraB K a x n) =
          Presented.mk K (relationsWithLoop a x) n (MonoidAlgebra.of K _
            (place (if (i : ℕ) % 2 = 0 then Label.Q else Label.R) n i))) :
    ∃ φ : Presented K' (relationsWithLoop (Units.map (f : K →* K') a)
        (Units.map (f : K →* K') x)) n →ₐ[K']
        BMWAlgebraB K' (Units.map (f : K →* K') a) (Units.map (f : K →* K') x) n,
      ∀ i : Fin (n - 1),
        φ (Presented.mk K' _ n (MonoidAlgebra.of K' _ (place Label.R n i))) =
            (if (i : ℕ) % 2 = 0 then BMWAlgebraB.g _ _ i else (BMWAlgebraB.g _ _ i)⁻¹ :
              (BMWAlgebraB K' (Units.map (f : K →* K') a) (Units.map (f : K →* K') x) n)ˣ) ∧
          φ (Presented.mk K' _ n (MonoidAlgebra.of K' _ (place Label.Q n i))) =
            (if (i : ℕ) % 2 = 0 then (BMWAlgebraB.g _ _ i)⁻¹ else BMWAlgebraB.g _ _ i :
              (BMWAlgebraB K' (Units.map (f : K →* K') a) (Units.map (f : K →* K') x) n)ˣ) := by
  obtain ⟨φ, hφ⟩ := Presented.exists_algHom_of_le_ker K' _ n
    (MonoidAlgebra.lift K' _ _ (descentHom f a x ψ hψ))
    (relationSpan_le_ker_lift_descentHom f a x ψ hψ)
  have hval : ∀ T : TangleB Label false n n, φ (Presented.mk K' _ n (MonoidAlgebra.of K' _ T)) =
      BMWAlgebraB.mapRingHom f a x n
        ((AlgEquiv.ofBijective ψ hψ).symm (Presented.mk K _ n (MonoidAlgebra.of K _ T))) := by
    intro T
    rw [hφ, MonoidAlgebra.lift_of]
    rfl
  have hg : ∀ i : Fin (n - 1), (AlgEquiv.ofBijective ψ hψ).symm (ψ (BMWAlgebraB.g a x i)) =
      BMWAlgebraB.g a x i := fun i => (AlgEquiv.ofBijective ψ hψ).symm_apply_apply _
  have hg' : ∀ i : Fin (n - 1), (AlgEquiv.ofBijective ψ hψ).symm
      (ψ (((BMWAlgebraB.g a x i)⁻¹ : (BMWAlgebraB K a x n)ˣ) : BMWAlgebraB K a x n)) =
      (((BMWAlgebraB.g a x i)⁻¹ : (BMWAlgebraB K a x n)ˣ) : BMWAlgebraB K a x n) :=
    fun i => (AlgEquiv.ofBijective ψ hψ).symm_apply_apply _
  refine ⟨φ, fun i => ?_⟩
  rw [hval, hval]
  by_cases hi : (i : ℕ) % 2 = 0
  · have h1 := (hgen i).1
    have h2 := (hgen i).2
    rw [if_pos hi] at h1 h2
    rw [if_pos hi, if_pos hi, ← h1, ← h2, hg, hg', BMWAlgebraB.mapRingHom_g,
      BMWAlgebraB.mapRingHom_g_inv]
    exact ⟨rfl, rfl⟩
  · have h1 := (hgen i).1
    have h2 := (hgen i).2
    rw [if_neg hi] at h1 h2
    rw [if_neg hi, if_neg hi, ← h1, ← h2, hg, hg', BMWAlgebraB.mapRingHom_g,
      BMWAlgebraB.mapRingHom_g_inv]
    exact ⟨rfl, rfl⟩

end Descent

/-! ### All complex parameters -/

/-- **From the planar algebra BMW to the Birman–Murakami–Wenzl algebras.**  Suppose that over the
ring of Laurent polynomials in the two parameters there are a surjective algebra map from the
Birman–Murakami–Wenzl algebra on `n` strands to the `n`-th algebra of the planar algebra BMW that
takes the generators and their inverses to the placed boxes, and a linear form on the closed
networks that is `1` on the empty network.  Then for all non-zero complex parameters there is an
algebra map from the `n`-th algebra of the planar algebra to the Birman–Murakami–Wenzl algebra
that takes the placed boxes to the generators and their inverses. -/
theorem exists_algHom_presented_of_generic {n : ℕ}
    (ψ : BMWAlgebraB GenericRing genericA genericX n →ₐ[GenericRing]
      Presented GenericRing (relationsWithLoop genericA genericX) n)
    (hsurj : Function.Surjective ψ)
    (hψ : ∀ i : Fin (n - 1),
      ψ (BMWAlgebraB.g genericA genericX i : BMWAlgebraB GenericRing genericA genericX n) =
          Presented.mk GenericRing (relationsWithLoop genericA genericX) n (MonoidAlgebra.of _ _
            (place (if (i : ℕ) % 2 = 0 then Label.R else Label.Q) n i)) ∧
        ψ (((BMWAlgebraB.g genericA genericX i)⁻¹ : (BMWAlgebraB GenericRing genericA genericX n)ˣ) :
            BMWAlgebraB GenericRing genericA genericX n) =
          Presented.mk GenericRing (relationsWithLoop genericA genericX) n (MonoidAlgebra.of _ _
            (place (if (i : ℕ) % 2 = 0 then Label.Q else Label.R) n i)))
    (Z : Presented GenericRing (relationsWithLoop genericA genericX) 0 →ₗ[GenericRing] GenericRing)
    (hZ : Z 1 = 1) (a x : ℂˣ) :
    ∃ φ : Presented ℂ (relationsWithLoop a x) n →ₐ[ℂ] BMWAlgebraB ℂ a x n, ∀ i : Fin (n - 1),
      φ (Presented.mk ℂ (relationsWithLoop a x) n (MonoidAlgebra.of ℂ _ (place Label.R n i))) =
          (if (i : ℕ) % 2 = 0 then BMWAlgebraB.g a x i else (BMWAlgebraB.g a x i)⁻¹ :
            (BMWAlgebraB ℂ a x n)ˣ) ∧
        φ (Presented.mk ℂ (relationsWithLoop a x) n (MonoidAlgebra.of ℂ _ (place Label.Q n i))) =
          (if (i : ℕ) % 2 = 0 then (BMWAlgebraB.g a x i)⁻¹ else BMWAlgebraB.g a x i :
            (BMWAlgebraB ℂ a x n)ˣ) := by
  have hbij : Function.Bijective ψ := ⟨injective_of_generic ψ hψ Z hZ, hsurj⟩
  have key : ∀ a' x' : ℂˣ,
      Units.map ((genericEval a x : GenericRing →+* ℂ) : GenericRing →* ℂ) genericA = a' →
      Units.map ((genericEval a x : GenericRing →+* ℂ) : GenericRing →* ℂ) genericX = x' →
      ∃ φ : Presented ℂ (relationsWithLoop a' x') n →ₐ[ℂ] BMWAlgebraB ℂ a' x' n,
        ∀ i : Fin (n - 1),
          φ (Presented.mk ℂ (relationsWithLoop a' x') n
              (MonoidAlgebra.of ℂ _ (place Label.R n i))) =
            (if (i : ℕ) % 2 = 0 then BMWAlgebraB.g a' x' i else (BMWAlgebraB.g a' x' i)⁻¹ :
              (BMWAlgebraB ℂ a' x' n)ˣ) ∧
          φ (Presented.mk ℂ (relationsWithLoop a' x') n
              (MonoidAlgebra.of ℂ _ (place Label.Q n i))) =
            (if (i : ℕ) % 2 = 0 then (BMWAlgebraB.g a' x' i)⁻¹ else BMWAlgebraB.g a' x' i :
              (BMWAlgebraB ℂ a' x' n)ˣ) := by
    rintro a' x' rfl rfl
    exact exists_algHom_of_bijective (genericEval a x : GenericRing →+* ℂ) genericA genericX ψ
      hbij hψ
  exact key a x (Units.ext (genericEval_genericA a x)) (Units.ext (genericEval_genericX a x))

end BMW

end PlanarAlgebraB
