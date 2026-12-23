import Canon.Lemmas.DerivedGeometry.EtaleLift.DerivationTest
import Canon.Lemmas.DerivedGeometry.EtaleLift.PathIntegral
import Canon.Lemmas.DerivedGeometry.EtaleLift.SquareZeroShift

/-!
# A homotopy to the trivial derivation makes a test null

A test `D` of degree `j` of a map `φ : R ⟶ B` over an augmentation `ε : B → T` is the same as a
map `B ⟶ T ⊕ N[j]` over `T` under `R`.  If that map is homotopic relative to `R` to the one of the
zero test, the integral of the homotopy shows that `D` is null.  No condition over `T` on the
homotopy is needed: a homotopy of maps into a discrete algebra is constant.

## Main results

* `CommDGAlgCat.exists_of_homotopy`: from a homotopy to a primitive.
* `CommDGAlgCat.nullTests_of_homotopy`: if all these maps are homotopic to the trivial one, the
  tests are null.
-/

universe u

open CategoryTheory DirectSum TrivSqZeroExt DerivedGeometry

namespace CommDGAlgCat

variable {k : Type u} [CommRing k] {R B : CommDGAlgCat.{u} k} {φ : R ⟶ B} {T : Type u}
  [CommRing T] [Algebra k T] {ε : B.obj.carrier →ₐ[k] T} {N : Type u} [AddCommGroup N]
  [Module k N] [Module T N] [Module Tᵐᵒᵖ N] [IsCentralScalar T N] [IsScalarTower k T N] {j : ℤ}

/-- The map to `T ⊕ N[j]` of a derivation of degree `j` over `ε` that kills boundaries. -/
noncomputable def testHom (hε₀ : ∀ n : ℤ, n ≠ 0 → ∀ x ∈ B.obj.deg n, ε x = 0)
    (hεd : ∀ x, ε (B.obj.d x) = 0) {D : B.obj.carrier →ₗ[k] N}
    (hD : IsDerivationInto φ ε D j) (hDd : ∀ x, D (B.obj.d x) = 0) :
    B ⟶ squareZeroShift k T N j :=
  ObjectProperty.homMk
    { toAlgHom := (AlgHom.ofLinearMap
        { toFun := fun x => (inl (ε x) + inr (D x) : TrivSqZeroExt T N)
          map_add' := fun x y => by
            show (inl (ε (x + y)) + inr (D (x + y)) : TrivSqZeroExt T N) =
              (inl (ε x) + inr (D x)) + (inl (ε y) + inr (D y))
            ext <;> simp
          map_smul' := fun c x => by
            show (inl (ε (c • x)) + inr (D (c • x)) : TrivSqZeroExt T N) =
              c • (inl (ε x) + inr (D x))
            ext <;> simp }
        (by
          have h₁ := hD.leibniz 1 1
          rw [one_mul, map_one ε, one_smul] at h₁
          show (inl (ε 1) + inr (D 1) : TrivSqZeroExt T N) = 1
          rw [map_one, left_eq_add.1 h₁, inr_zero, add_zero, inl_one])
        (fun x y => by
          show (inl (ε (x * y)) + inr (D (x * y)) : TrivSqZeroExt T N) =
            (inl (ε x) + inr (D x)) * (inl (ε y) + inr (D y))
          ext <;> simp [hD.leibniz, op_smul_eq_smul]) :
        B.obj.carrier →ₐ[k] TrivSqZeroExt T N)
      map_mem := fun {n x} hx => ⟨fun h => by
          show (inl (ε x) + inr (D x) : TrivSqZeroExt T N).fst = 0
          simp [hε₀ n h x hx],
        fun h => by
          show (inl (ε x) + inr (D x) : TrivSqZeroExt T N).snd = 0
          simp [hD.eq_zero_of_ne n h x hx]⟩
      map_d := fun x => by
        show (inl (ε (B.obj.d x)) + inr (D (B.obj.d x)) : TrivSqZeroExt T N) = 0
        simp [hεd, hDd] }

theorem testHom_apply (hε₀ : ∀ n : ℤ, n ≠ 0 → ∀ x ∈ B.obj.deg n, ε x = 0)
    (hεd : ∀ x, ε (B.obj.d x) = 0) {D : B.obj.carrier →ₗ[k] N}
    (hD : IsDerivationInto φ ε D j) (hDd : ∀ x, D (B.obj.d x) = 0) (x : B.obj.carrier) :
    (testHom hε₀ hεd hD hDd).hom.toAlgHom x = (inl (ε x) + inr (D x) : TrivSqZeroExt T N) :=
  rfl

section Paths

variable [Algebra ℚ k]

omit [Algebra ℚ k] in
/-- In a positive degree a path in `T ⊕ N[j]` has no base part. -/
theorem map_base_eq_zero_of_pos {m : ℤ} (hm : 0 < m)
    {z : (PathForms.obj (squareZeroShift k T N j)).obj.carrier}
    (hz : z ∈ (PathForms.obj (squareZeroShift k T N j)).obj.deg m) :
    (PathForms.map (squareZeroShiftBase k T N j)).hom.toAlgHom z = 0 := by
  have key : ∀ (i l : ℤ) (a : TrivSqZeroExt T N) (w : PolynomialForm k 1), i + l = m →
      a ∈ shiftDeg k T N j i → w ∈ PolynomialForm.deg k 1 l →
      (PathForms.map (squareZeroShiftBase k T N j)).hom.toAlgHom
        (PathForms.pure (squareZeroShift k T N j) a w) = 0 := fun i l a w hil ha hw => by
    refine (PathForms.map_pure (squareZeroShiftBase k T N j) _ _).trans ?_
    by_cases hi : i = 0
    · rw [PolynomialForm.deg_of_pos (by omega : 0 < l)] at hw
      rw [(Submodule.mem_bot k).1 hw]
      exact (congrArg (PathForms.ofTensor _) (TensorProduct.tmul_zero _ _)).trans (map_zero _)
    · have h0 : (inl a.fst : TrivSqZeroExt T N) = 0 := by rw [ha.1 hi, inl_zero]
      refine (congrArg (fun b => PathForms.pure (squareZeroShift k T N j) b w) h0).trans ?_
      exact (congrArg (PathForms.ofTensor _) (TensorProduct.zero_tmul _ _)).trans (map_zero _)
  have hle : tensorDeg (squareZeroShift k T N j) (PolynomialForm.dgAlgebra k 1) m ≤
      LinearMap.ker ((PathForms.map (squareZeroShiftBase k T N j)).hom.toAlgHom.toLinearMap :
        TensorCarrier (squareZeroShift k T N j) (PolynomialForm.dgAlgebra k 1) →ₗ[k] _) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨i, l, a, w, hil, ha, hw, rfl⟩
    exact key i l a w hil ha hw
  exact hle hz

omit [Algebra ℚ k] in
/-- Paths without base part multiply to zero. -/
theorem sub_map_base_mul (y z : (PathForms.obj (squareZeroShift k T N j)).obj.carrier) :
    (y - (PathForms.map (squareZeroShiftBase k T N j)).hom.toAlgHom y) *
      (z - (PathForms.map (squareZeroShiftBase k T N j)).hom.toAlgHom z) = 0 := by
  let Y := squareZeroShift k T N j
  have hpure : ∀ (a : Y.obj.carrier) (w : PolynomialForm k 1),
      PathForms.pure Y a w - (PathForms.map (squareZeroShiftBase k T N j)).hom.toAlgHom
        (PathForms.pure Y a w) =
        PathForms.pure Y (a - (squareZeroShiftBase k T N j).hom.toAlgHom a) w := fun a w => by
    rw [PathForms.map_pure, PathForms.pure, PathForms.pure, PathForms.pure,
      TensorProduct.sub_tmul, map_sub]
  induction y using (tensor_induction (A := Y) (B := PolynomialForm.dgAlgebra k 1)) with
  | h0 => erw [map_zero, sub_zero, zero_mul]
  | hadd y y' hy hy' =>
    erw [map_add, add_sub_add_comm, add_mul, hy, hy', add_zero]
  | h i l a w ha hw =>
    induction z using (tensor_induction (A := Y) (B := PolynomialForm.dgAlgebra k 1)) with
    | h0 => erw [map_zero, sub_zero, mul_zero]
    | hadd z z' hz hz' =>
      erw [map_add, add_sub_add_comm, mul_add, hz, hz', add_zero]
    | h i' l' a' w' ha' hw' =>
      erw [hpure, hpure]
      have hsub : a' - (squareZeroShiftBase k T N j).hom.toAlgHom a' ∈ Y.obj.deg i' :=
        sub_mem ha' ((squareZeroShiftBase k T N j).hom.map_mem ha')
      refine (tm_mul (A := Y) (B := PolynomialForm.dgAlgebra k 1) _ w' hw hsub).trans ?_
      erw [sub_base_mul_sub_base, zero_tm, smul_zero]
      rfl

/-- A homotopy relative to `R` from a map with module part `D₀` to the map of a test `D` gives a
primitive of `D - D₀`. -/
theorem exists_of_homotopy_between (hB : ∀ n : ℤ, n < 0 → ∀ x ∈ B.obj.deg n, x = 0)
    (hε₀ : ∀ n : ℤ, n ≠ 0 → ∀ x ∈ B.obj.deg n, ε x = 0) (hεd : ∀ x, ε (B.obj.d x) = 0)
    {D : B.obj.carrier →ₗ[k] N} (hD : IsDerivationInto φ ε D j) (hDd : ∀ x, D (B.obj.d x) = 0)
    (H : B ⟶ PathForms.obj (squareZeroShift k T N j))
    (hR : φ ≫ H = φ ≫ testHom hε₀ hεd hD hDd ≫ PathForms.const _)
    (D₀ : B.obj.carrier →ₗ[k] N)
    (h0 : ∀ x, (PathForms.eval _ 0).hom.toAlgHom (H.hom.toAlgHom x) =
      (inl (ε x) + inr (D₀ x) : TrivSqZeroExt T N))
    (h1 : H ≫ PathForms.eval _ 1 = testHom hε₀ hεd hD hDd) :
    ∃ h : B.obj.carrier →ₗ[k] N, IsDerivationInto φ ε h (j - 1) ∧
      ∀ x, D x - D₀ x = h (B.obj.d x) := by
  let Y := squareZeroShift k T N j
  let q := (PathForms.map (squareZeroShiftBase k T N j)).hom.toAlgHom
  -- The base part of the homotopy is constant.
  have hbase : ∀ x, q (H.hom.toAlgHom x) =
      (PathForms.const Y).hom.toAlgHom (inl (ε x) : TrivSqZeroExt T N) := fun x => by
    induction x using DirectSum.Decomposition.inductionOn B.obj.deg with
    | zero => simp only [map_zero, inl_zero]; exact (map_zero (PathForms.const Y).hom.toAlgHom).symm
    | add a b ha hb =>
      simp only [map_add, inl_add, ha, hb]
      exact (map_add (PathForms.const Y).hom.toAlgHom _ _).symm
    | @homogeneous m a =>
      rcases lt_trichotomy m 0 with hm | rfl | hm
      · simp only [hB m hm a.1 a.2, map_zero, inl_zero]
        exact (map_zero (PathForms.const Y).hom.toAlgHom).symm
      · let z := q (H.hom.toAlgHom a.1) -
          (PathForms.const Y).hom.toAlgHom (inl (ε a.1) : TrivSqZeroExt T N)
        have hinl : (inl (ε a.1) : TrivSqZeroExt T N) ∈ Y.obj.deg 0 :=
          ⟨fun h => absurd rfl h, fun _ => snd_inl N (ε a.1)⟩
        have hz : z ∈ (PathForms.obj Y).obj.deg 0 :=
          sub_mem ((PathForms.map _).hom.map_mem (H.hom.map_mem a.2))
            ((PathForms.const Y).hom.map_mem hinl)
        have hz0 : (PathForms.eval Y 0).hom.toAlgHom z = 0 := by
          erw [map_sub, PathForms.eval_map, h0, PathForms.eval_const, squareZeroShiftBase_apply,
            fst_add, fst_inl, fst_inr, add_zero, sub_self]
        have hqz : q z = z := by
          show q (q (H.hom.toAlgHom a.1) - _) = _
          rw [map_sub]
          refine congrArg₂ (· - ·) ?_ ?_
          · obtain ⟨u, hu⟩ := (PathForms.ofTensor Y).surjective (H.hom.toAlgHom a.1)
            rw [← hu]
            clear hu
            induction u using TensorProduct.induction_on with
            | zero => simp
            | add u v hu hv => simp only [map_add, hu, hv]
            | tmul b w =>
              show q (q (PathForms.pure Y b w)) = q (PathForms.pure Y b w)
              rw [PathForms.map_pure, PathForms.map_pure]
              exact congrArg (fun b => PathForms.pure Y b w)
                (congrArg (fun t => (inl t : TrivSqZeroExt T N)) (fst_inl N b.fst))
          · erw [PathForms.map_const, squareZeroShiftBase_apply, fst_inl]
        have hdz : (PathForms.obj Y).obj.d z = 0 := by
          erw [map_sub, ← (PathForms.const Y).hom.map_d, ← (PathForms.map _).hom.map_d,
            ← H.hom.map_d, hB _ (by omega) _ (B.obj.d_mem a.2), map_zero, map_zero, sub_eq_zero]
          exact (map_zero (PathForms.const Y).hom.toAlgHom).symm
        obtain ⟨w, hw, -, hwz⟩ := PathForms.exists_primitive_of_eval_zero hz hz0 hdz
        refine sub_eq_zero.1 ?_
        show z = 0
        rw [← hqz, ← hwz, (PathForms.map _).hom.map_d, map_base_eq_zero_of_pos (by omega) hw,
          map_zero]
      · rw [map_base_eq_zero_of_pos hm (H.hom.map_mem a.2), hε₀ m (by omega) a.1 a.2, inl_zero]
        exact (map_zero (PathForms.const Y).hom.toAlgHom).symm
  let h : B.obj.carrier →ₗ[k] N :=
    (TrivSqZeroExt.sndHom T N).restrictScalars k ∘ₗ
      (PathForms.integral Y : (PathForms.obj Y).obj.carrier →ₗ[k] TrivSqZeroExt T N) ∘ₗ
        H.hom.toAlgHom.toLinearMap
  have hh : ∀ x, h x = (PathForms.integral Y (H.hom.toAlgHom x) : TrivSqZeroExt T N).snd :=
    fun _ => rfl
  refine ⟨h, ⟨fun m hm x hx => ?_, fun r => ?_, fun a b => ?_⟩, fun x => ?_⟩
  · rw [hh]
    exact (PathForms.integral_mem (H.hom.map_mem hx)).2 (by omega)
  · rw [hh, show H.hom.toAlgHom (φ.hom.toAlgHom r) = _ from
      congrArg (fun F : R ⟶ PathForms.obj Y => F.hom.toAlgHom r) hR]
    erw [PathForms.integral_const]
    rfl
  · -- Write the two values as constant base parts plus parts without base.
    set u := H.hom.toAlgHom a
    set v := H.hom.toAlgHom b
    let ca := (PathForms.const Y).hom.toAlgHom (inl (ε a) : TrivSqZeroExt T N)
    let cb := (PathForms.const Y).hom.toAlgHom (inl (ε b) : TrivSqZeroExt T N)
    have hmem : ∀ t : T, (inl t : TrivSqZeroExt T N) ∈ Y.obj.deg 0 :=
      fun t => ⟨fun h => absurd rfl h, fun _ => snd_inl N t⟩
    have hcomm : u * cb = cb * u := by
      have hcb : cb ∈ (PathForms.obj Y).obj.deg 0 := (PathForms.const Y).hom.map_mem (hmem _)
      clear_value u
      induction u using DirectSum.Decomposition.inductionOn (PathForms.obj Y).obj.deg with
      | zero => simp
      | add x y hx hy => rw [add_mul, mul_add, hx, hy]
      | @homogeneous m x => simpa using (PathForms.obj Y).property x.2 hcb
    have hprod : u * v = ca * v + cb * u - ca * cb := by
      have h₀ := sub_map_base_mul u v
      rw [show (PathForms.map (squareZeroShiftBase k T N j)).hom.toAlgHom u = ca from hbase a,
        show (PathForms.map (squareZeroShiftBase k T N j)).hom.toAlgHom v = cb from hbase b,
        sub_mul, mul_sub, mul_sub, hcomm] at h₀
      rw [← sub_eq_zero]
      exact h₀ ▸ (by abel)
    rw [hh, hh, hh, map_mul, show H.hom.toAlgHom a * H.hom.toAlgHom b = _ from hprod, map_sub,
      map_add]
    erw [PathForms.integral_const_mul (hmem _), PathForms.integral_const_mul (hmem _),
      ← map_mul (PathForms.const Y).hom.toAlgHom, PathForms.integral_const, sub_zero]
    have key : ∀ (c : T) (y : TrivSqZeroExt T N), (inl c * y).snd = c • y.snd := fun c y => by
      simp
    exact congrArg₂ (· + ·) (key (ε a) _) (key (ε b) _)
  · rw [hh, H.hom.map_d, PathForms.integral_d,
      show (PathForms.eval Y 1).hom.toAlgHom (H.hom.toAlgHom x) = _ from
        congrArg (fun F : B ⟶ Y => F.hom.toAlgHom x) h1, h0, testHom_apply]
    show D x - D₀ x =
      ((inl (ε x) + inr (D x) : TrivSqZeroExt T N) - (inl (ε x) + inr (D₀ x)) - 0).snd
    simp

/-- A homotopy relative to `R` from a map with trivial module part to the map of a test gives a
primitive of the test. -/
theorem exists_of_homotopy (hB : ∀ n : ℤ, n < 0 → ∀ x ∈ B.obj.deg n, x = 0)
    (hε₀ : ∀ n : ℤ, n ≠ 0 → ∀ x ∈ B.obj.deg n, ε x = 0) (hεd : ∀ x, ε (B.obj.d x) = 0)
    {D : B.obj.carrier →ₗ[k] N} (hD : IsDerivationInto φ ε D j) (hDd : ∀ x, D (B.obj.d x) = 0)
    (H : B ⟶ PathForms.obj (squareZeroShift k T N j))
    (hR : φ ≫ H = φ ≫ testHom hε₀ hεd hD hDd ≫ PathForms.const _)
    (h0 : ∀ x, (PathForms.eval _ 0).hom.toAlgHom (H.hom.toAlgHom x) =
      (inl (ε x) : TrivSqZeroExt T N))
    (h1 : H ≫ PathForms.eval _ 1 = testHom hε₀ hεd hD hDd) :
    ∃ h : B.obj.carrier →ₗ[k] N, IsDerivationInto φ ε h (j - 1) ∧ ∀ x, D x = h (B.obj.d x) := by
  obtain ⟨h, hh, he⟩ := exists_of_homotopy_between hB hε₀ hεd hD hDd H hR 0
    (fun x => (h0 x).trans (show (inl (ε x) : TrivSqZeroExt T N) = inl (ε x) + inr 0 by simp)) h1
  exact ⟨h, hh, fun x => by simpa using he x⟩

omit [Module Tᵐᵒᵖ N] [IsCentralScalar T N] in
/-- The tests of degree `j` are null when every map to some `T ⊕ N[j]` of a test is homotopic
relative to `R` to the map without module part. -/
theorem nullTests_of_homotopy (hB : ∀ n : ℤ, n < 0 → ∀ x ∈ B.obj.deg n, x = 0)
    (hε₀ : ∀ n : ℤ, n ≠ 0 → ∀ x ∈ B.obj.deg n, ε x = 0) (hεd : ∀ x, ε (B.obj.d x) = 0)
    (hH : ∀ (N : Type u) [AddCommGroup N] [Module k N] [Module T N] [Module Tᵐᵒᵖ N]
      [IsCentralScalar T N] [IsScalarTower k T N] (D : B.obj.carrier →ₗ[k] N)
      (hD : IsDerivationInto φ ε D j) (hDd : ∀ x, D (B.obj.d x) = 0),
      ∃ H : B ⟶ PathForms.obj (squareZeroShift k T N j),
        φ ≫ H = φ ≫ testHom hε₀ hεd hD hDd ≫ PathForms.const _ ∧
          (∀ x, (PathForms.eval _ 0).hom.toAlgHom (H.hom.toAlgHom x) =
            (inl (ε x) : TrivSqZeroExt T N)) ∧
          H ≫ PathForms.eval _ 1 = testHom hε₀ hεd hD hDd) :
    NullTests φ ε j := by
  intro N _ _ _ _ D hD hDd
  let : Module Tᵐᵒᵖ N :=
    Module.compHom N ((RingEquiv.toOpposite T).symm : Tᵐᵒᵖ ≃+* T).toRingHom
  have : IsCentralScalar T N := ⟨fun _ _ => rfl⟩
  obtain ⟨H, hR, h0, h1⟩ := hH N D hD hDd
  exact exists_of_homotopy hB hε₀ hεd hD hDd H hR h0 h1

end Paths

end CommDGAlgCat
