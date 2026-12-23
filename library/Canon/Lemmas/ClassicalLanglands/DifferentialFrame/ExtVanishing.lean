import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.Duality
import Canon.Lemmas.RingTheory.Filtered.ExtTop

/-!
# Extensions of holonomic modules by the ring of operators

Over a coordinate frame with regular symbol algebra of equidimension `2 n`, a module with
characteristic variety of dimension at most `n` has no extensions by the ring of operators, or by
a free module on one generator, away from degree `n`; those of degree `n` are again such a
module, over the opposite ring with the transposed frame. For every finitely generated module
the extensions vanish above degree `n` and are finitely generated on the right in each degree.

## Main results

* `DifferentialFrame.HasCharDimLE.subsingleton_ext`
* `DifferentialFrame.HasCharDimLE.dualExt`
* `DifferentialFrame.subsingleton_ext_of_lt`, `DifferentialFrame.finite_dualExt`
-/

open CategoryTheory Abelian MvPolynomial FilteredAlgebra

universe w v u

noncomputable section

namespace DifferentialFrame

variable {R : Type u} {D : Type v} [CommRing R] [Ring D] {n : ℕ} {Φ : DifferentialFrame R D n}
  [IsNoetherianRing R] {k : Type u} [Field k] [CharZero k] [Algebra k R] [Algebra.FiniteType k R]

omit [IsNoetherianRing R] in
/-- Vanishing of extensions into the operators passes along isomorphisms of both modules. -/
theorem subsingleton_ext_of_iso [HasExt.{w} (ModuleCat.{v} D)] {M N L : ModuleCat.{v} D}
    (f : N ≅ M) (e : L ≅ ModuleCat.of D D) {i : ℕ}
    (h : ∀ y : Ext.{w} N (ModuleCat.of D D) i, y = 0) : Subsingleton (Ext.{w} M L i) := by
  refine subsingleton_of_forall_eq 0 fun x => ?_
  have h₁ := h (((Ext.mk₀ f.hom).comp x (zero_add i)).comp (Ext.mk₀ e.hom) (add_zero i))
  have h₂ : (Ext.mk₀ f.hom).comp x (zero_add i) = 0 := by
    have := congrArg (fun y => y.comp (Ext.mk₀ e.inv) (add_zero i)) h₁
    simpa using this
  have := congrArg (fun y => (Ext.mk₀ f.inv).comp y (zero_add i)) h₂
  simpa using this

/-- **Ext vanishing for holonomic modules.** Only `Ext^n` of a module with characteristic variety
of dimension at most `n` into the operators is non-zero. -/
theorem HasCharDimLE.subsingleton_ext [HasExt.{w} (ModuleCat.{v} D)] (hΦ : Φ.IsCoordinate k)
    (hreg : ∀ (P : Ideal (MvPolynomial (Fin n) R)) [P.IsPrime],
      IsRegularLocalRing (Localization.AtPrime P))
    (hdim : ∀ (P : Ideal (MvPolynomial (Fin n) R)) [P.IsPrime],
      (P.height : WithBot ℕ∞) + ringKrullDim (MvPolynomial (Fin n) R ⧸ P) = (n + n : ℕ))
    {M L : ModuleCat.{v} D} (hM : Φ.HasCharDimLE M n) (e : L ≅ ModuleCat.of D D) {i : ℕ}
    (hi : i ≠ n) : Subsingleton (Ext.{w} M L i) := by
  classical
  obtain ⟨G, hG, hGdim⟩ := hM.exists_isGood
  obtain ⟨t, π, hπ, hker, ⟨ε⟩⟩ := hG.exists_stage
  have hsupp : ∀ P : Ideal (MvPolynomial (Fin n) R), P.IsPrime →
      Module.annihilator (MvPolynomial (Fin n) R)
        ((Fin t.rank → MvPolynomial (Fin n) R) ⧸ Φ.symbolRing.symbolSpan t.shift t.sub) ≤ P →
        n ≤ P.height :=
    fun P hP hle =>
      (ringKrullDim_le_iff_le_height hdim P).1 (hGdim P hP (ε.annihilator_eq ▸ hle))
  let f : Φ.symbolRing.stageModule t 0 ≅ M :=
    ((Submodule.quotEquivOfEq _ _ hker.symm).trans
      (π.quotKerEquivOfSurjective hπ)).toModuleIso
  exact subsingleton_ext_of_iso f e
    (Φ.symbolRing.ext_stage_eq_zero t (Φ.hasHeightBound_op hΦ hdim) hreg hsupp hi)

/-- Every finitely generated module is presented by a stage. -/
theorem exists_stageModule_iso (M : ModuleCat.{v} D) [Module.Finite D M] :
    ∃ t : SymbolRing.Stage D, Nonempty (Φ.symbolRing.stageModule t 0 ≅ M) := by
  obtain ⟨G, hG⟩ := DifferentialFrame.exists_isGood Φ M
  obtain ⟨t, π, hπ, hker, -⟩ := hG.exists_stage
  exact ⟨t, ⟨((Submodule.quotEquivOfEq _ _ hker.symm).trans
    (π.quotKerEquivOfSurjective hπ)).toModuleIso⟩⟩

/-- **The global dimension is at most `n`.** The extensions of a finitely generated module by
the operators vanish above degree `n`. -/
theorem subsingleton_ext_of_lt [HasExt.{w} (ModuleCat.{v} D)] (hΦ : Φ.IsCoordinate k)
    (hreg : ∀ (P : Ideal (MvPolynomial (Fin n) R)) [P.IsPrime],
      IsRegularLocalRing (Localization.AtPrime P))
    (hdim : ∀ (P : Ideal (MvPolynomial (Fin n) R)) [P.IsPrime],
      (P.height : WithBot ℕ∞) + ringKrullDim (MvPolynomial (Fin n) R ⧸ P) = (n + n : ℕ))
    {M L : ModuleCat.{v} D} [Module.Finite D M] (e : L ≅ ModuleCat.of D D) {i : ℕ}
    (hi : n < i) : Subsingleton (Ext.{w} M L i) := by
  obtain ⟨t, ⟨f⟩⟩ := exists_stageModule_iso (Φ := Φ) M
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  refine subsingleton_ext_of_iso f e (Φ.symbolRing.ext_stage_eq_zero_of_exact t 0 ?_)
  rw [Nat.zero_add]
  exact Φ.symbolRing.ker_dualDifferential_le_of_le (Φ.hasHeightBound_op hΦ hdim) hreg t
    (Nat.lt_add_one_iff.1 hi)

/-- The extensions of a finitely generated module by the operators are finitely generated modules
over the opposite ring. -/
theorem finite_dualExt (Φ : DifferentialFrame R D n) [HasExt.{w} (ModuleCat.{v} D)] (M : ModuleCat.{v} D) [Module.Finite D M]
    (i : ℕ) : Module.Finite Dᵐᵒᵖ (DualExt.{w} M i) := by
  classical
  obtain ⟨t, ⟨f⟩⟩ := exists_stageModule_iso (Φ := Φ) M
  have : IsNoetherianRing Dᵐᵒᵖ :=
    isNoetherianRing_iff.2 (Φ.transpose.isNoetherian_of_finite Dᵐᵒᵖ)
  let F := Φ.symbolRing
  let T : (((Fin (F.stage t i).rank → D) ⧸ (F.stage t i).sub) →ₗ[D] D) →ₗ[Dᵐᵒᵖ]
      DualExt.{w} M i := (dualExtMap f.inv i).comp (F.topMap t i)
  have hsurj : Function.Surjective T := fun x => by
    obtain ⟨y, rfl⟩ := dualExtMap_surjective f.symm i x
    obtain ⟨φ, rfl⟩ := F.topMap_surjective t i y
    exact ⟨φ, rfl⟩
  have := Module.Finite.of_injective
    ((ProjectiveDual.dualVectorEquiv D (Fin (F.stage t i).rank)).toLinearMap.comp
      (LinearMap.lcomp Dᵐᵒᵖ D (F.stage t i).sub.mkQ)) (fun φ ψ h => Submodule.linearMap_qext _
        ((ProjectiveDual.dualVectorEquiv D (Fin (F.stage t i).rank)).injective h))
  exact Module.Finite.of_surjective T hsurj

omit [CharZero k] in
/-- The homology of the dual of the cut resolution in the last place maps onto the extensions of
the presented module in that degree. -/
theorem exists_surjective_dualHomology (Φ : DifferentialFrame R D n)
    [HasExt.{w} (ModuleCat.{v} D)] (t : SymbolRing.Stage D) {M : ModuleCat.{v} D}
    (e : ((Fin t.rank → D) ⧸ t.sub) ≃ₗ[D] M) :
    ∃ g : ((Φ.symbolRing.CutModule t n n →ₗ[D] D) ⧸ Φ.dualBoundaries t n) →ₗ[Dᵐᵒᵖ]
        DualExt.{w} M n, Function.Surjective g := by
  set F := Φ.symbolRing with hF
  let ε := Submodule.quotEquivOfEq (F.cutSub t n n) (F.stage t n).sub (F.cutSub_self t)
  let T : (F.CutModule t n n →ₗ[D] D) →ₗ[Dᵐᵒᵖ] DualExt.{w} M n :=
    ((dualExtMap e.toModuleIso.inv n).comp (F.topMap t n)).comp
      (LinearMap.lcomp Dᵐᵒᵖ D ε.symm.toLinearMap)
  have hsurj : Function.Surjective T := fun x => by
    obtain ⟨y, rfl⟩ := dualExtMap_surjective e.toModuleIso.symm n x
    obtain ⟨φ, rfl⟩ := F.topMap_surjective t n y
    exact ⟨φ ∘ₗ ε.toLinearMap, congrArg (fun φ => dualExtMap e.toModuleIso.inv n (F.topMap t n φ))
      (LinearMap.ext fun z => congrArg φ (ε.apply_symm_apply z))⟩
  refine ⟨(Φ.dualBoundaries t n).liftQ T ?_, fun x =>
    (hsurj x).imp' Submodule.Quotient.mk fun φ hφ => hφ⟩
  cases n with
  | zero => exact bot_le
  | succ j =>
    rintro _ ⟨ψ, rfl⟩
    rw [LinearMap.mem_ker]
    let ψ' : (Fin (F.stage t j).rank → D) →ₗ[D] D := ψ.comp (F.cutSub t (j + 1) j).mkQ
    have h : (LinearMap.lcomp Dᵐᵒᵖ D (F.cutDifferential t (j + 1) j) ψ) ∘ₗ ε.symm.toLinearMap =
        ψ' ∘ₗ (F.stageInclusion t j).hom :=
      Submodule.linearMap_qext _ (LinearMap.ext fun x => rfl)
    exact (congrArg (fun φ => dualExtMap e.toModuleIso.inv (j + 1) (F.topMap t (j + 1) φ)) h).trans
      ((congrArg _ (F.topMap_comp t j ψ')).trans (map_zero _))

/-- **The dual of a holonomic module is holonomic.** The extensions of degree `n` by the
operators, as a module over the opposite ring, have characteristic variety of dimension at most
`n` for the transposed frame. -/
theorem HasCharDimLE.dualExt [HasExt.{w} (ModuleCat.{v} D)] (hΦ : Φ.IsCoordinate k)
    (hreg : ∀ (P : Ideal (MvPolynomial (Fin n) R)) [P.IsPrime],
      IsRegularLocalRing (Localization.AtPrime P))
    (hdim : ∀ (P : Ideal (MvPolynomial (Fin n) R)) [P.IsPrime],
      (P.height : WithBot ℕ∞) + ringKrullDim (MvPolynomial (Fin n) R ⧸ P) = (n + n : ℕ))
    {M : ModuleCat.{v} D} (hM : Φ.HasCharDimLE M n) :
    Φ.transpose.HasCharDimLE (DualExt.{w} M n) n := by
  obtain ⟨t, e, -, -, -, hE⟩ := Φ.exists_dual_resolution hdim hΦ hreg hM
  obtain ⟨g, hg⟩ := Φ.exists_surjective_dualHomology t e
  exact hE.of_surjective g hg

end DifferentialFrame
