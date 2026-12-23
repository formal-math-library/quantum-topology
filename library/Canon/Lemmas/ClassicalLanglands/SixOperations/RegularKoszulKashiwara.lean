import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.KashiwaraEquivalence
import Canon.Lemmas.ClassicalLanglands.SixOperations.RegularKoszulTor
import Canon.Lemmas.ClassicalLanglands.SixOperations.RelativeDeRhamModule
import Mathlib.Algebra.Module.LinearMap.End

/-!
# The Koszul complex of the coordinates on a module supported on a slice

On a module killed by powers of the coordinates cutting out a slice each coordinate maps the
common kernel of the others onto itself, in characteristic zero.  So the Koszul complex of the
coordinates is the kernel of Kashiwara's equivalence in the lowest degree.  For `D ⧸ ∑ D y` this
is the Tor of the transfer bimodules of the closed immersion.

## Main results

* `WeylAction.IsTorsionX.exists_X_apply_eq`: surjectivity on common kernels.
* `DifferentialFrame.Slice.quasiIso_koszulBottom_coord`: the Koszul complex is the kernel.
* `DifferentialFrame.Slice.isTorsion_quotient`: `D ⧸ ∑ D y` is supported on the slice.
* `DifferentialFrame.Slice.quotientKernelEquiv`: its kernel is the ring of the slice.
-/

noncomputable section

universe u

open CategoryTheory ClassicalLanglands.SixOperations

namespace WeylAction

variable {k : Type*} [Field k] [CharZero k] {n : ℕ} {M : Type*} [AddCommGroup M] [Module k M]
  {W : WeylAction k n M}

/-- On a module killed by powers of the coordinates, a coordinate maps the common kernel of some
others onto itself. -/
theorem IsTorsionX.exists_X_apply_eq (h : W.IsTorsionX) (s : Set (Fin n)) {i : Fin n} (hi : i ∉ s)
    {x : M} (hx : ∀ l ∈ s, W.X l x = 0) : ∃ y, (∀ l ∈ s, W.X l y = 0) ∧ W.X i y = x := by
  classical
  obtain ⟨v, rfl⟩ := h.derivationMap_surjective x
  have hv : ∀ l ∈ s, (model k n W.kernelX).X l v = 0 := fun l hl =>
    W.derivationMap_injective (by rw [X_derivationMap, hx l hl, map_zero])
  -- integrate along the `i`th variable
  let w : (Fin n →₀ ℕ) →₀ W.kernelX :=
    v.sum fun a u => Finsupp.single (a + Finsupp.single i 1) ((-((a i + 1 : ℕ) : k))⁻¹ • u)
  have hne : ∀ m : ℕ, (-((m + 1 : ℕ) : k)) ≠ 0 := fun m =>
    neg_ne_zero.2 (Nat.cast_ne_zero.2 (Nat.succ_ne_zero m))
  have hw : ∀ a, w (a + Finsupp.single i 1) = (-((a i + 1 : ℕ) : k))⁻¹ • v a := fun a => by
    rw [Finsupp.sum_apply, Finsupp.sum_eq_single a]
    · rw [Finsupp.single_eq_same]
    · exact fun b _ hb => Finsupp.single_eq_of_ne fun e => hb (add_right_cancel e).symm
    · simp
  have hw0 : ∀ b : Fin n →₀ ℕ, b i = 0 → w b = 0 := fun b hb => by
    rw [Finsupp.sum_apply]
    refine Finset.sum_eq_zero fun a _ => Finsupp.single_eq_of_ne fun e => ?_
    simp [e] at hb
  refine ⟨W.derivationMap w, fun l hl => ?_, ?_⟩
  · rw [← X_derivationMap, show (model k n W.kernelX).X l w = 0 from ?_, map_zero]
    have hli : l ≠ i := fun e => hi (e ▸ hl)
    ext1 b
    rw [model_X_apply, Finsupp.zero_apply]
    by_cases hb : b i = 0
    · rw [hw0 _ (by simp [hb, Ne.symm hli]), smul_zero]
    · obtain ⟨c, rfl⟩ : ∃ c, b = c + Finsupp.single i 1 :=
        ⟨_, (tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hb))).symm⟩
      have h0 := congrArg (· c) (hv l hl)
      simp only [model_X_apply, Finsupp.zero_apply, smul_eq_zero, hne, false_or] at h0
      rw [add_right_comm, hw, h0, smul_zero, smul_zero]
  · rw [← X_derivationMap]
    congr 1
    ext1 b
    rw [model_X_apply, hw, smul_inv_smul₀ (hne _)]

end WeylAction

namespace DifferentialFrame.Slice

variable {R D : Type u} [CommRing R] [Ring D] {R₀ D₀ : Type u} [CommRing R₀] [Ring D₀] {r s : ℕ}
  {Φ : DifferentialFrame R D (r + s)} {Φ₀ : DifferentialFrame R₀ D₀ r} (S : Φ.Slice Φ₀)
  (M : Type u) [AddCommGroup M] [Module D M]

/-- Multiplication by the coordinates cutting out the slice. -/
abbrev coordEnd (j : Fin s) : ModuleCat.of ℤ M ⟶ ModuleCat.of ℤ M :=
  ModuleCat.ofHom (DistribSMul.toAddMonoidHom M (Φ.coeff (S.coord j))).toIntLinearMap

theorem coordEnd_comm (i j : Fin s) :
    S.coordEnd M i ≫ S.coordEnd M j = S.coordEnd M j ≫ S.coordEnd M i :=
  ModuleCat.hom_ext <| LinearMap.ext fun m => by
    show Φ.coeff (S.coord j) • Φ.coeff (S.coord i) • m =
      Φ.coeff (S.coord i) • Φ.coeff (S.coord j) • m
    rw [← mul_smul, ← mul_smul, ← map_mul, ← map_mul, mul_comm]

/-- The inclusion of the common kernel of the coordinates. -/
abbrev kernelIncl : ModuleCat.of ℤ (S.kernel M) ⟶ ModuleCat.of ℤ M :=
  ModuleCat.ofHom (S.kernel M).subtype.toIntLinearMap

theorem kernelIncl_coordEnd (j : Fin s) : S.kernelIncl M ≫ S.coordEnd M j = 0 :=
  ModuleCat.hom_ext <| LinearMap.ext fun m => (S.mem_kernel (M := M)).1 m.2 j

/-- On a module supported on the slice the Koszul complex of the coordinates is the kernel in the
lowest degree. -/
theorem quasiIso_koszulBottom_coord [Module ℚ M] (h : S.IsTorsion M) :
    QuasiIso (CochainComplex.koszulBottom (S.coordEnd M) (S.coordEnd_comm M) (S.kernelIncl M)
      (S.kernelIncl_coordEnd M)) :=
  CochainComplex.quasiIso_koszulBottom s _ _ _ _ Subtype.val_injective
    (fun x hx => ⟨⟨x, (S.mem_kernel (M := M)).2 hx⟩, rfl⟩)
    fun i _ hx => (S.isTorsionX_weyl h).exists_X_apply_eq {l | l < i}
      (lt_irrefl (a := i)) hx

/-- The quotient of the operators by the left ideal of the coordinates is supported on the
slice. -/
theorem isTorsion_quotient :
    S.IsTorsion (D ⧸ RightQuotient.leftIdeal (fun j => Φ.coeff (S.coord j)) s) := by
  refine S.isTorsion_of_span_eq_top (T := {Submodule.Quotient.mk (1 : D)})
    (eq_top_iff.2 fun x _ => ?_) fun t ht j => ⟨1, ?_⟩
  · obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    refine Submodule.mem_span_singleton.2 ⟨x, ?_⟩
    rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
  · rw [Set.mem_singleton_iff.1 ht, pow_one, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one,
      Submodule.Quotient.mk_eq_zero]
    exact Submodule.subset_span ⟨j, j.2, rfl⟩

/-- The quotient of the operators by the left ideal of the coordinates. -/
abbrev CoordQuotient : Type u :=
  D ⧸ RightQuotient.leftIdeal (fun j => Φ.coeff (S.coord j)) s

/-- The class of one lies in the kernel. -/
def quotientGenerator : S.kernel S.CoordQuotient :=
  ⟨Submodule.Quotient.mk (1 : D), fun j => by
    rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one, Submodule.Quotient.mk_eq_zero]
    exact Submodule.subset_span ⟨j, j.2, rfl⟩⟩

theorem quotientGenerator_injective :
    Function.Injective fun d : D₀ => d • S.quotientGenerator := by
  let mR : Module R D₀ := Module.compHom D₀ (Φ₀.coeff.comp S.proj)
  have hR : ∀ (f : R) (u : D₀), f • u = Φ₀.coeff (S.proj f) • u := fun _ _ => rfl
  -- the quotient maps to the pushforward of the ring of the slice
  let π : S.CoordQuotient →ₗ[D] S.Pushforward D₀ :=
    Submodule.liftQ _ (LinearMap.toSpanSingleton D _ (S.unit (1 : D₀))) <| by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨j, -, rfl⟩
      exact S.unit_mem_kernel hR (1 : D₀) j
  let πK : S.kernel S.CoordQuotient →+ S.kernel (S.Pushforward D₀) :=
    (π.toAddMonoidHom.comp (S.kernel S.CoordQuotient).subtype).codRestrict _ fun u j => by
      show Φ.coeff (S.coord j) • π (u : S.CoordQuotient) = 0
      rw [← map_smul, u.2 j, map_zero]
  let πK' : S.kernel S.CoordQuotient →ₗ[D₀] S.kernel (S.Pushforward D₀) :=
    { πK with
      map_smul' := Φ₀.map_smul_of_generators πK
        (fun a u => by
          obtain ⟨a, rfl⟩ := S.proj_surjective a
          refine Subtype.ext ?_
          show π ((Φ₀.coeff (S.proj a) • u : S.kernel S.CoordQuotient) : S.CoordQuotient) = _
          rw [coe_coeff_smul, coe_coeff_smul, map_smul]
          rfl)
        fun i u => Subtype.ext <| by
          show π ((Φ₀.op i • u : S.kernel S.CoordQuotient) : S.CoordQuotient) = _
          rw [coe_op_smul, coe_op_smul, map_smul]
          rfl }
  have hπ : πK' S.quotientGenerator = S.unitHom hR 1 := Subtype.ext <| by
    show π (Submodule.Quotient.mk (1 : D)) = S.unit (1 : D₀)
    exact (Submodule.liftQ_apply _ _ _).trans (one_smul D _)
  intro d d' h
  have h' := congrArg πK' h
  simp only [map_smul, hπ] at h'
  rw [← map_smul, ← map_smul, smul_eq_mul, smul_eq_mul, mul_one, mul_one] at h'
  exact S.unit_injective hR (congrArg Subtype.val h')

/-- **The ring of the slice**: it is the kernel of the coordinates in `D ⧸ ∑ D y`. -/
def quotientKernelEquiv [Algebra ℚ R] [Module ℚ S.CoordQuotient] :
    D₀ ≃ₗ[D₀] S.kernel S.CoordQuotient :=
  LinearEquiv.ofBijective (LinearMap.toSpanSingleton D₀ _ S.quotientGenerator)
    ⟨S.quotientGenerator_injective, by
      have h : S.IsTorsion S.CoordQuotient := S.isTorsion_quotient
      rw [← LinearMap.range_eq_top, ← restrict_expand h (LinearMap.range _)]
      have htop : expand h (LinearMap.range
          (LinearMap.toSpanSingleton D₀ _ S.quotientGenerator)) = ⊤ := by
        have hgen : (S.quotientGenerator : S.CoordQuotient) ∈ expand h (LinearMap.range
            (LinearMap.toSpanSingleton D₀ _ S.quotientGenerator)) := fun a => by
          classical
          rw [components_coe, Finsupp.single_apply]
          split_ifs
          exacts [⟨1, one_smul D₀ _⟩, zero_mem _]
        refine eq_top_iff.2 fun x _ => ?_
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
        have hx : x • (S.quotientGenerator : S.CoordQuotient) = Submodule.Quotient.mk x := by
          rw [quotientGenerator, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
        exact hx ▸ Submodule.smul_mem _ x hgen
      rw [htop]
      exact Submodule.eq_top_iff'.2 fun u => trivial⟩

end DifferentialFrame.Slice

end
