import Canon.DerivedGeometry.DG.ZeroHomologyMap
import Canon.Lemmas.DerivedGeometry.AnimatedDG.DiscreteTensor
import Canon.Lemmas.DerivedGeometry.EtaleLift.CellHomology
import Canon.Lemmas.DerivedGeometry.ReducedPoints.KoszulDiscrete

/-!
# The tensor product of discrete algebras is discrete over a flat factor

Let `X` and `Y` be semifree commutative dg algebras without homology outside degree zero, with
`H₀(X)` flat over the ground ring.  Then `X ⊗ Y` has no homology outside degree zero and
`H₀(X ⊗ Y) = H₀(X) ⊗ H₀(Y)`, compatibly with the maps of both factors.

## Main results

* `CommDGAlgCat.exists_primitive_toHomologyAlgebra`;
* `CommDGAlgCat.exists_zeroHomology_tensor_equiv`.
-/

universe u

open CategoryTheory DerivedGeometry DirectSum
open scoped TensorProduct

noncomputable section

namespace CommDGAlgCat

variable {k : Type u} [CommRing k] {X Y : CommDGAlgCat.{u} k}

/-- For a connective algebra without higher homology the kernel of the map to `H₀` is acyclic. -/
theorem exists_primitive_toHomologyAlgebra (hX : ∀ i : ℤ, i < 0 → ∀ a ∈ X.obj.deg i, a = 0)
    (hd : ∀ q : ℤ, q ≠ 0 → homogeneousCycles X q ≤ homogeneousBoundaries X q)
    (a : X.obj.carrier) (ha : (toHomologyAlgebra hX).hom.toAlgHom a = 0) (hda : X.obj.d a = 0) :
    ∃ c, (toHomologyAlgebra hX).hom.toAlgHom c = 0 ∧ X.obj.d c = a := by
  refine exists_kernel_primitive _ (fun m a hm ha hda => ?_) a ha hda
  rcases lt_trichotomy m 0 with h | rfl | h
  · exact ⟨0, zero_mem _, map_zero _, by rw [map_zero, hX m h a hm]⟩
  · obtain ⟨c, hc, e⟩ := exists_primitive_of_toHomologyAlgebra_eq_zero hX hm ha
    exact ⟨c, by simpa using hc, toHomologyAlgebra_of_pos hX one_pos hc, e⟩
  · obtain ⟨c, hc, e⟩ := hd m h.ne' ⟨hm, hda⟩
    exact ⟨c, hc, toHomologyAlgebra_of_pos hX (by omega) hc, e⟩

/-- The map to the homology in degree zero is surjective. -/
theorem surjective_toHomologyAlgebra (hX : ∀ i : ℤ, i < 0 → ∀ a ∈ X.obj.deg i, a = 0) :
    Function.Surjective (toHomologyAlgebra hX).hom.toAlgHom :=
  surjective_of_forall_mem _ (exists_toHomologyAlgebra_eq hX)

variable {A : Type u} [CommRing A] [Algebra k A] (r : X ⟶ ofAlgebra k A)

/-- A surjection onto an ordinary algebra with acyclic kernel is a resolution: there is no
homology outside degree zero and `H₀` is the algebra. -/
theorem exists_zeroHomology_equiv_of_resolution (hr : Function.Surjective r.hom.toAlgHom)
    (hker : ∀ a, r.hom.toAlgHom a = 0 → X.obj.d a = 0 →
      ∃ c, r.hom.toAlgHom c = 0 ∧ X.obj.d c = a) :
    (∀ q : ℤ, q ≠ 0 → homogeneousCycles X q ≤ homogeneousBoundaries X q) ∧
      ∃ e : X.zeroHomology ≃ₐ[k] A,
        ∀ z : zeroCycles X, e (toZeroHomology X z) = r.hom.toAlgHom z.1 := by
  have hbd : ∀ (q : ℤ) (z : X.obj.carrier), z ∈ X.obj.deg q → X.obj.d z = 0 →
      r.hom.toAlgHom z = 0 → z ∈ homogeneousBoundaries X q := fun q z hz hdz hrz => by
    obtain ⟨c, -, hc⟩ := hker z hrz hdz
    exact ⟨decompose X.obj.deg c (q + 1), SetLike.coe_mem _, by
      rw [d_decompose, hc, add_sub_cancel_right, decompose_of_mem_same _ hz]⟩
  refine ⟨fun q hq z hz =>
    hbd q z hz.1 hz.2 (eq_zero_of_mem_degreeZeroDeg hq (r.hom.map_mem hz.1)), ?_⟩
  let f : zeroCycles X →ₐ[k] A := r.hom.toAlgHom.comp (zeroCycles X).val
  have hzero : ∀ z ∈ zeroBoundaries X, f z = 0 := by
    rintro z ⟨y, -, hy⟩
    exact (congrArg r.hom.toAlgHom hy.symm).trans ((r.hom.map_d y).trans rfl)
  refine ⟨AlgEquiv.ofBijective (Ideal.Quotient.liftₐ (zeroBoundaries X) f hzero)
    ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun s => ?_⟩, fun z => rfl⟩
  · obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨c, hc, e⟩ := hbd 0 z.1 z.2.1 z.2.2 hx
    exact Ideal.Quotient.eq_zero_iff_mem.2 ⟨c, by simpa using hc, e⟩
  · obtain ⟨a, ha⟩ := hr s
    obtain ⟨c, hc₀, hc⟩ := hker (X.obj.d a) ((r.hom.map_d a).trans rfl) (X.obj.d_d a)
    let b := decompose X.obj.deg (a - c) 0
    refine ⟨Ideal.Quotient.mk _ ⟨b.1, b.2, ?_⟩, ?_⟩
    · rw [d_decompose, map_sub, hc, sub_self, decompose_zero]
      rfl
    · show r.hom.toAlgHom b.1 = s
      rw [show r.hom.toAlgHom b.1 =
          (decompose (ofAlgebra k A).obj.deg (r.hom.toAlgHom (a - c)) 0 : A) from
        map_decompose r (a - c) 0, map_sub, hc₀, sub_zero, ha]
      exact decompose_of_mem_same _ (mem_degreeZeroDeg_zero s)

/-- **The tensor product of semifree algebras without higher homology.** Over a factor with flat
`H₀` it has no homology outside degree zero, and `H₀` is the tensor product. -/
theorem exists_zeroHomology_tensor_equiv (hX : IsSemifree X) (hY : IsSemifree Y)
    [Module.Flat k X.zeroHomology]
    (hXd : ∀ q : ℤ, q ≠ 0 → homogeneousCycles X q ≤ homogeneousBoundaries X q)
    (hYd : ∀ q : ℤ, q ≠ 0 → homogeneousCycles Y q ≤ homogeneousBoundaries Y q) :
    (∀ q : ℤ, q ≠ 0 →
        homogeneousCycles (tensor X Y) q ≤ homogeneousBoundaries (tensor X Y) q) ∧
      ∃ e : (tensor X Y).zeroHomology ≃ₐ[k] X.zeroHomology ⊗[k] Y.zeroHomology,
        (∀ x, e (zeroHomologyMap (tensorLeft X Y) x) = x ⊗ₜ 1) ∧
          ∀ y, e (zeroHomologyMap (tensorRight X Y) y) = 1 ⊗ₜ y := by
  have hneg : ∀ {Z : CommDGAlgCat.{u} k}, IsSemifree Z → ∀ i : ℤ, i < 0 →
      ∀ a ∈ Z.obj.deg i, a = 0 := fun hZ i hi a ha =>
    (Submodule.eq_bot_iff _).1 (hZ.deg_eq_bot i hi) a ha
  let f := toHomologyAlgebra (hneg hX)
  let g := toHomologyAlgebra (hneg hY)
  obtain ⟨hd, e, he⟩ := exists_zeroHomology_equiv_of_resolution (tensorToOfAlgebra f g)
    (surjective_tensorToOfAlgebra (surjective_toHomologyAlgebra _)
      (surjective_toHomologyAlgebra _))
    (exists_primitive_tensorToOfAlgebra hY (surjective_toHomologyAlgebra _)
      (exists_primitive_toHomologyAlgebra _ hXd) (surjective_toHomologyAlgebra _)
      (exists_primitive_toHomologyAlgebra _ hYd))
  refine ⟨hd, e, fun x => ?_, fun y => ?_⟩
  · obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
    refine (he _).trans ((tensorToOfAlgebra_tm f g z.1 1).trans ?_)
    rw [map_one]
    exact congrArg (fun w : zeroCycles X => toZeroHomology X w ⊗ₜ[k] (1 : Y.zeroHomology))
      (zeroPartHom_cycle (hneg hX) z)
  · obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
    refine (he _).trans ((tensorToOfAlgebra_tm f g 1 z.1).trans ?_)
    rw [map_one]
    exact congrArg (fun w : zeroCycles Y => (1 : X.zeroHomology) ⊗ₜ[k] toZeroHomology Y w)
      (zeroPartHom_cycle (hneg hY) z)

end CommDGAlgCat

end
