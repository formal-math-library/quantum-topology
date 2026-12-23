import Canon.AlgebraicGeometry.DModule.Crystal
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.CategoryTheory.Limits.Constructions.EventuallyConstant

/-!
# The pullback to formal schemes

The union of the pullbacks of a module to the closed subschemes `Spec (B/Jⁿ)`:

* `ComplementaryLemmas.UpperShriek.nonempty_iso_of_pow_eq_bot`: for nilpotent `J` it is the pullback `f^!`.
* `ComplementaryLemmas.UpperShriek.exists_pow_smul_eq_zero`: its elements are killed by powers of `J`.
-/

noncomputable section

universe u

open CategoryTheory Limits CommRingCat

namespace ComplementaryLemmas.UpperShriek

variable (sh : CommRingCat.UpperShriek.{u}) {A B C : CommRingCat.{u}}

/-- If `p` is bijective, `Hom_B(C, -) → id`, `φ ↦ φ(1)`, is invertible. -/
theorem isIso_counit (p : B ⟶ C) (hp : Function.Bijective p.hom) :
    IsIso (ModuleCat.restrictCoextendScalarsAdj.{u} p.hom).counit := by
  have : (ModuleCat.restrictScalars.{u} p.hom).IsEquivalence :=
    ModuleCat.restrictScalars_isEquivalence_of_ringEquiv (RingEquiv.ofBijective p.hom hp)
  have := (ModuleCat.restrictCoextendScalarsAdj.{u} p.hom).isEquivalence_right_of_isEquivalence_left
  infer_instance

variable [IsNoetherianRing A] [IsNoetherianRing B]

/-- If `Z = Spec B`, all sections of `f^! M` are supported on `Z`. -/
theorem isIso_supportInclusion (f : A ⟶ B) (p : B ⟶ C) (g : A ⟶ C) (w : f ≫ p = g)
    (hp : p.hom.Finite) (hq : f.hom.QuasiFinite) (ht : f.hom.FiniteType) (hq' : g.hom.QuasiFinite)
    (ht' : g.hom.FiniteType) (hb : Function.Bijective p.hom) :
    IsIso (supportInclusion sh f p g w hp hq ht hq' ht') := by
  have := isIso_counit p hb
  unfold supportInclusion
  infer_instance

variable (J : Ideal B) (f : A ⟶ B) (hq : ((Ideal.Quotient.mk J).comp f.hom).QuasiFinite)
  (ht : ((Ideal.Quotient.mk J).comp f.hom).FiniteType)

omit [IsNoetherianRing B] in
/-- If `Jᵐ = 0`, then `B/Jᵐ⁺¹ = B/Jᵐ`. -/
theorem bijective_factorPowSucc {m : ℕ} (hm : J ^ m = ⊥) :
    Function.Bijective (Ideal.Quotient.factorPowSucc J m) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_,
    Ideal.Quotient.factor_surjective (Ideal.pow_le_pow_right m.le_succ)⟩
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hb : b ∈ J ^ m := Ideal.Quotient.eq_zero_iff_mem.1 hx
  rw [hm, Ideal.mem_bot] at hb
  rw [hb, map_zero]

/-- If `Jⁿ = 0`, the sequence of the `f_n^! M` is constant from `n` on. -/
theorem isEventuallyConstantFrom {n : ℕ} (hn : J ^ n = ⊥) :
    (formalSystem sh J f hq ht).IsEventuallyConstantFrom n := by
  have key (m : ℕ) (h : n ≤ m) : IsIso ((formalSystem sh J f hq ht).map (homOfLE h)) := by
    induction m, h using Nat.le_induction with
    | base =>
      rw [show homOfLE (le_refl n) = 𝟙 n from rfl, CategoryTheory.Functor.map_id]
      infer_instance
    | succ m h ih =>
      have hm : J ^ m = ⊥ := le_bot_iff.1 ((Ideal.pow_le_pow_right h).trans hn.le)
      rw [← homOfLE_comp h (Nat.le_add_right m 1), Functor.map_comp]
      have : IsIso ((formalSystem sh J f hq ht).map (homOfLE (Nat.le_add_right m 1))) := by
        rw [formalSystem, Functor.ofSequence_map_homOfLE_succ]
        have : IsIso (formalStep sh J f hq ht m) :=
          isIso_supportInclusion sh _ _ _ _ _ _ _ _ _ (bijective_factorPowSucc J hm)
        exact @IsIso.comp_isIso _ _ _ _ _ _ _
          (Functor.isoWhiskerLeft (formalStage sh J f hq ht m) (ModuleCat.restrictScalarsComp'
            (Ideal.Quotient.mk (J ^ (m + 1))) (Ideal.Quotient.factorPowSucc J m)
            (Ideal.Quotient.mk (J ^ m)) rfl)).isIso_hom
          (Functor.isoWhiskerRight (asIso (formalStep sh J f hq ht m))
            (ModuleCat.restrictScalars (Ideal.Quotient.mk (J ^ (m + 1))))).isIso_hom
      infer_instance
  exact fun m φ => key m (leOfHom φ)

variable {J f hq ht} (c : ColimitCocone (formalSystem sh J f hq ht))

/-- If `J` is nilpotent, the union is `f^!` itself. -/
theorem nonempty_iso_of_pow_eq_bot {n : ℕ} (hn : J ^ n = ⊥) (hq' : f.hom.QuasiFinite)
    (ht' : f.hom.FiniteType) : Nonempty (c.cocone.pt ≅ sh.functor f hq' ht') := by
  have := (isEventuallyConstantFrom sh J f hq ht hn).isIso_ι_of_isColimit c.isColimit
  have hb : Function.Bijective (Ideal.Quotient.mk (J ^ n)) := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, Ideal.Quotient.mk_surjective⟩
    rwa [Ideal.Quotient.eq_zero_iff_mem, hn, Ideal.mem_bot] at hx
  have := isIso_supportInclusion sh f (ofHom (Ideal.Quotient.mk (J ^ n))) _ rfl
    (.of_surjective _ Ideal.Quotient.mk_surjective) hq' ht'
    (ComplementaryLemmas.Thickening.quasiFinite_mk_pow_comp (IsNoetherian.noetherian J) ht hq n)
    (ComplementaryLemmas.Thickening.finiteType_mk_pow_comp (IsNoetherian.noetherian J) ht n) hb
  exact ⟨(asIso (c.cocone.ι.app n)).symm ≪≫ @asIso _ _ _ _ _ this⟩

/-- Every element of the union is killed by a power of `J`. -/
theorem exists_pow_smul_eq_zero (M : ModuleCat.{u} A) (x : c.cocone.pt.obj M) :
    ∃ n, ∀ b ∈ J ^ n, b • x = 0 := by
  let T (n : ℕ) := Submodule.torsionBySet B (c.cocone.pt.obj M) (J ^ n : Ideal B)
  have hT : Monotone T := fun m n h => Submodule.torsionBySet_le_torsionBySet_of_subset
    (Ideal.pow_le_pow_right h)
  have h0 : ModuleCat.ofHom (⨆ n, T n).mkQ = 0 := by
    refine (isColimitOfPreserves ((evaluation _ _).obj M) c.isColimit).hom_ext fun n => ?_
    ext y
    change (⨆ n, T n).mkQ (((c.cocone.ι.app n).app M).hom y) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    refine (le_iSup T n) ((Submodule.mem_torsionBySet_iff _ _).2 fun b => ?_)
    have hb : (b : B) • y = 0 := by
      change Ideal.Quotient.mk (J ^ n) (b : B) •
        (show (formalStage sh J f hq ht n).obj M from y) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.2 b.2, zero_smul]
    exact (map_smul ((c.cocone.ι.app n).app M).hom (b : B) y).symm.trans
      ((congrArg _ hb).trans (map_zero _))
  have hx : x ∈ ⨆ n, T n := by
    rw [← Submodule.ker_mkQ (⨆ n, T n), LinearMap.mem_ker]
    exact congrArg (fun q => q.hom x) h0
  obtain ⟨n, hn⟩ := (Submodule.mem_iSup_of_directed _ hT.directed_le).1 hx
  exact ⟨n, fun b hb => (Submodule.mem_torsionBySet_iff _ _).1 hn ⟨b, hb⟩⟩

end ComplementaryLemmas.UpperShriek
