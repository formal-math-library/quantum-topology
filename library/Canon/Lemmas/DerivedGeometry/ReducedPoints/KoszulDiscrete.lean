import Canon.DerivedGeometry.DG.DegreeZeroAlgebra
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.LinearFibre
import Canon.Lemmas.DerivedGeometry.ReducedPoints.TowerLifting

/-!
# The discrete tower under the Koszul algebras of powers

A connective commutative dg algebra maps to its `H₀`, placed in degree zero, naturally; in degree
zero the kernel consists of boundaries and in positive degrees it is everything.  For the Koszul
algebras of the powers of a list of cycles this gives a map of towers whose kernel has pro-zero
homology, the hypothesis of `CommDGAlgCat.exists_eventual_lift`.

## Main definitions

* `CommDGAlgCat.toHomologyAlgebra hX`: the map `X ⟶ H₀(X)`.
* `CommDGAlgCat.toHomologyTower`: the map of towers.

## Main results

* `CommDGAlgCat.isKernelProZero_koszulStage`, `CommDGAlgCat.exists_primitive_koszulStage`.
-/

universe u

open CategoryTheory Opposite DirectSum

namespace CommDGAlgCat

variable {k : Type u} [CommRing k] {X Y : CommDGAlgCat.{u} k}

section

variable (hX : ∀ i : ℤ, i < 0 → ∀ a ∈ X.obj.deg i, a = 0)

include hX in
/-- In a connective algebra the part of degree zero is multiplicative. -/
theorem decompose_mul_zero_of_connective (x y : X.obj.carrier) :
    (decompose X.obj.deg (x * y) 0 : X.obj.carrier) =
      (decompose X.obj.deg x 0 : X.obj.carrier) * decompose X.obj.deg y 0 := by
  induction x using DirectSum.Decomposition.inductionOn X.obj.deg with
  | zero => simp
  | add a b ha hb =>
    simp only [add_mul, decompose_add, DirectSum.add_apply, Submodule.coe_add, ha, hb]
  | @homogeneous i a =>
    induction y using DirectSum.Decomposition.inductionOn X.obj.deg with
    | zero => simp
    | add c e hc he =>
      simp only [mul_add, decompose_add, DirectSum.add_apply, Submodule.coe_add, hc, he]
    | @homogeneous j c =>
      rcases lt_or_ge i 0 with hi | hi
      · simp [hX i hi _ a.2]
      rcases lt_or_ge j 0 with hj | hj
      · simp [hX j hj _ c.2]
      by_cases hi0 : i = 0
      · subst hi0
        by_cases hj0 : j = 0
        · subst hj0
          rw [decompose_of_mem_same _ a.2, decompose_of_mem_same _ c.2, decompose_of_mem_same _
            (by simpa using SetLike.mul_mem_graded a.2 c.2)]
        · rw [decompose_of_mem_ne _ c.2 hj0, decompose_of_mem_ne _
            (SetLike.mul_mem_graded a.2 c.2) (by omega), mul_zero]
      · rw [decompose_of_mem_ne _ a.2 hi0, decompose_of_mem_ne _
          (SetLike.mul_mem_graded a.2 c.2) (by omega), zero_mul]

/-- The part of degree zero of a connective algebra, as an algebra map to the cycles. -/
noncomputable def zeroPartHom : X.obj.carrier →ₐ[k] zeroCycles X where
  toFun x := ⟨decompose X.obj.deg x 0, SetLike.coe_mem _,
    hX _ (by norm_num : (0 : ℤ) - 1 < 0) _ (X.obj.d_mem (SetLike.coe_mem _))⟩
  map_one' := Subtype.ext (decompose_of_mem_same _ (SetLike.one_mem_graded X.obj.deg))
  map_mul' x y := Subtype.ext (decompose_mul_zero_of_connective hX x y)
  map_zero' := Subtype.ext (by simp)
  map_add' x y := Subtype.ext (by simp [decompose_add])
  commutes' c := Subtype.ext <| decompose_of_mem_same _ (by
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ c (SetLike.one_mem_graded X.obj.deg))

/-- The part of degree zero of an element of degree zero. -/
theorem zeroPartHom_cycle (z : zeroCycles X) : zeroPartHom hX z.1 = z :=
  Subtype.ext (decompose_of_mem_same _ z.2.1)

/-- **A connective algebra maps to its `H₀` in degree zero.** -/
noncomputable def toHomologyAlgebra : X ⟶ ofAlgebra k X.zeroHomology :=
  ObjectProperty.homMk
    { toAlgHom := (toZeroHomology X).comp (zeroPartHom hX)
      map_mem := fun {n} {z} hz => by
        by_cases hn : n = 0
        · subst hn
          exact mem_degreeZeroDeg_zero _
        · have : zeroPartHom hX z = 0 := Subtype.ext (decompose_of_mem_ne _ hz hn)
          show toZeroHomology X (zeroPartHom hX z) ∈ degreeZeroDeg k X.zeroHomology n
          rw [this, map_zero]
          exact zero_mem _
      map_d := fun z => by
        show toZeroHomology X (zeroPartHom hX (X.obj.d z)) = 0
        refine (Ideal.Quotient.eq_zero_iff_mem (I := zeroBoundaries X)).2
          ⟨decompose X.obj.deg z 1, SetLike.coe_mem _, ?_⟩
        show X.obj.d _ = (decompose X.obj.deg (X.obj.d z) 0 : X.obj.carrier)
        rw [d_decompose, sub_self] }

/-- The map to `H₀` on elements. -/
theorem toHomologyAlgebra_apply (z : X.obj.carrier) :
    (toHomologyAlgebra hX).hom.toAlgHom z = toZeroHomology X (zeroPartHom hX z) :=
  rfl

/-- The map to `H₀` is surjective in each degree. -/
theorem exists_toHomologyAlgebra_eq (i : ℤ) (c : X.zeroHomology)
    (hc : c ∈ (ofAlgebra k X.zeroHomology).obj.deg i) :
    ∃ a ∈ X.obj.deg i, (toHomologyAlgebra hX).hom.toAlgHom a = c := by
  by_cases hi : i = 0
  · subst hi
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective (I := zeroBoundaries X) c
    exact ⟨z.1, z.2.1, congrArg (toZeroHomology X) (zeroPartHom_cycle hX z)⟩
  · exact ⟨0, zero_mem _, (map_zero _).trans (eq_zero_of_mem_degreeZeroDeg hi hc).symm⟩

/-- The map to `H₀` kills positive degrees. -/
theorem toHomologyAlgebra_of_pos {i : ℤ} (hi : 0 < i) {z : X.obj.carrier} (hz : z ∈ X.obj.deg i) :
    (toHomologyAlgebra hX).hom.toAlgHom z = 0 :=
  eq_zero_of_mem_degreeZeroDeg hi.ne' ((toHomologyAlgebra hX).hom.map_mem hz)

/-- In degree zero the kernel of the map to `H₀` consists of boundaries. -/
theorem exists_primitive_of_toHomologyAlgebra_eq_zero {z : X.obj.carrier}
    (hz : z ∈ X.obj.deg 0) (h : (toHomologyAlgebra hX).hom.toAlgHom z = 0) :
    ∃ c ∈ X.obj.deg 1, X.obj.d c = z := by
  obtain ⟨c, hc, e⟩ := (Ideal.Quotient.eq_zero_iff_mem (I := zeroBoundaries X)).1 h
  exact ⟨c, hc, e.trans (decompose_of_mem_same _ hz)⟩

end

/-- A map of algebras, in degree zero. -/
noncomputable def ofAlgebraMap {A B : Type u} [CommRing A] [Algebra k A] [CommRing B]
    [Algebra k B] (g : A →ₐ[k] B) : ofAlgebra k A ⟶ ofAlgebra k B :=
  ObjectProperty.homMk
    { toAlgHom := g
      map_mem := fun {n} {x} hx => by
        by_cases hn : n = 0
        · subst hn
          exact mem_degreeZeroDeg_zero _
        · obtain rfl := eq_zero_of_mem_degreeZeroDeg hn hx
          show g 0 ∈ degreeZeroDeg k B n
          rw [map_zero]
          exact zero_mem _
      map_d := fun _ => map_zero g }

/-- The map to `H₀` is natural. -/
theorem toHomologyAlgebra_naturality (hX : ∀ i : ℤ, i < 0 → ∀ a ∈ X.obj.deg i, a = 0)
    (hY : ∀ i : ℤ, i < 0 → ∀ a ∈ Y.obj.deg i, a = 0) (f : X ⟶ Y) :
    f ≫ toHomologyAlgebra hY = toHomologyAlgebra hX ≫ ofAlgebraMap (mapZeroHomology f) := by
  refine ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext fun z => ?_))
  show toZeroHomology Y (zeroPartHom hY (f.hom.toAlgHom z)) =
    toZeroHomology Y (zeroCyclesMap f (zeroPartHom hX z))
  exact congrArg (toZeroHomology Y) (Subtype.ext (map_decompose f z 0).symm)

section Tower

variable (F : ℕᵒᵖ ⥤ CommDGAlgCat.{u} k)

/-- The tower of the `H₀`. -/
noncomputable def homologyTower : ℕᵒᵖ ⥤ CommDGAlgCat.{u} k where
  obj n := ofAlgebra k (F.obj n).zeroHomology
  map f := ofAlgebraMap (mapZeroHomology (F.map f))
  map_id n := ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext <|
    Ideal.Quotient.algHom_ext k <| AlgHom.ext fun z => by
      show toZeroHomology _ (zeroCyclesMap (F.map (𝟙 n)) z) = _
      rw [F.map_id]
      rfl)
  map_comp f g := ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext <|
    Ideal.Quotient.algHom_ext k <| AlgHom.ext fun z => by
      show toZeroHomology _ (zeroCyclesMap (F.map (f ≫ g)) z) = _
      rw [F.map_comp]
      rfl)

variable (hF : ∀ (n : ℕ) (i : ℤ), i < 0 → ∀ a ∈ (F.obj (op n)).obj.deg i, a = 0)

/-- The map of a tower of connective algebras to the tower of the `H₀`. -/
noncomputable def toHomologyTower : F ⟶ homologyTower F where
  app n := toHomologyAlgebra (hF n.unop)
  naturality _ _ f := toHomologyAlgebra_naturality _ _ (F.map f)

end Tower

section Koszul

variable [Algebra ℚ k] {A : CommDGAlgCat.{u} k}
  (hA : ∀ i : ℤ, i < 0 → ∀ a ∈ A.obj.deg i, a = 0)
  (hH : ∀ q : ℤ, 0 < q → homogeneousCycles A q ≤ homogeneousBoundaries A q)
  (l : List (zeroCycles A))

/-- The map of the Koszul tower to the tower of the `H₀`: the derived quotients by the powers
map to the ordinary ones. -/
noncomputable abbrev koszulToHomology :
    (koszulStage l).tower ⟶ homologyTower (koszulStage l).tower :=
  toHomologyTower _ fun n => koszulStage_eq_zero_of_neg hA l (op n)

include hH in
/-- The kernel of the map to the `H₀` has pro-zero homology. -/
theorem isKernelProZero_koszulStage [IsNoetherianRing A.zeroHomology] (q : ℕ) :
    IsKernelProZero (koszulToHomology hA l) ((q : ℤ) - 1) := by
  intro n
  have hneg := koszulStage_eq_zero_of_neg hA l
  match q with
  | 0 =>
    refine ⟨n, le_rfl, fun z hz _ => ⟨0, zero_mem _, map_zero _, ?_⟩⟩
    rw [hneg (op n) _ (by norm_num) z hz.1, map_zero, map_zero]
  | 1 =>
    refine ⟨n, le_rfl, fun z hz hz₀ => ?_⟩
    obtain ⟨c, hc, hcd⟩ := exists_primitive_of_toHomologyAlgebra_eq_zero
      (fun i hi => hneg (op n) i hi) (by simpa using hz.1) hz₀
    refine ⟨c, by simpa using hc, toHomologyAlgebra_of_pos _ zero_lt_one hc, hcd.trans ?_⟩
    exact (congrArg (fun f : (koszulStage l).tower.obj (op n) ⟶ (koszulStage l).tower.obj (op n) =>
      f.hom.toAlgHom z) ((koszulStage l).tower.map_id (op n))).symm
  | q + 2 =>
    obtain ⟨m, h, hm⟩ := isProZero_koszulStage hA hH l (((q + 2 : ℕ) : ℤ) - 1) (by omega) n
    refine ⟨m, h, fun z hz _ => ?_⟩
    obtain ⟨c, hc, hcd⟩ := mem_homogeneousBoundaries.1 (hm z hz)
    exact ⟨c, hc, toHomologyAlgebra_of_pos _ (by omega : (0 : ℤ) < ((q + 2 : ℕ) : ℤ) - 1 + 1) hc,
      hcd⟩

include hH in
/-- Above the number of elements the kernel has no homology. -/
theorem exists_primitive_koszulStage (n q : ℕ) (hq : l.length + 1 < q)
    (z : ((koszulStage l).tower.obj (op n)).obj.carrier)
    (hz : z ∈ homogeneousCycles ((koszulStage l).tower.obj (op n)) ((q : ℤ) - 1))
    (_ : ((koszulToHomology hA l).app (op n)).hom.toAlgHom z = 0) :
    ∃ c ∈ ((koszulStage l).tower.obj (op n)).obj.deg (q : ℤ),
      ((koszulToHomology hA l).app (op n)).hom.toAlgHom c = 0 ∧
        ((koszulStage l).tower.obj (op n)).obj.d c = z := by
  obtain ⟨c, hc, hcd⟩ := mem_homogeneousBoundaries.1
    (cycles_le_boundaries_koszulStage hH l (op n) ((q : ℤ) - 1) (by omega) hz)
  rw [sub_add_cancel] at hc
  exact ⟨c, hc, toHomologyAlgebra_of_pos _ (by omega : (0 : ℤ) < (q : ℤ)) hc, hcd⟩

end Koszul

end CommDGAlgCat
