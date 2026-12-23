import Mathlib.CategoryTheory.Abelian.Ext
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Data.ZMod.Basic

open CategoryTheory Limits

namespace ExtOneZModTwoInt

/-- `Ext¹_ℤ(ℤ/2, ℤ) ≅ ℤ/2`: Mathlib's `Ext ℤ (ModuleCat ℤ) 1`, evaluated at `ℤ/2` and `ℤ`, is
`ℤ`-linearly equivalent to `ℤ/2`. It is computed on the projective resolution
`0 → ℤ --×2--> ℤ → ℤ/2 → 0` through `ProjectiveResolution.isoExt`, as the cokernel of
`Hom(ℤ, ℤ) --(· ∘ ×2)--> Hom(ℤ, ℤ)`.
Catalogue: ht-def-ext-functor. -/
theorem ext_one_zmod_two_int :
    Nonempty (((Ext ℤ (ModuleCat ℤ) 1).obj (Opposite.op (ModuleCat.of ℤ (ZMod 2)))).obj
      (ModuleCat.of ℤ ℤ) ≃ₗ[ℤ] ModuleCat.of ℤ (ZMod 2)) := by
  let X : ℕ → ModuleCat.{0} ℤ := fun k => match k with
    | 0 => ModuleCat.of ℤ ℤ
    | 1 => ModuleCat.of ℤ ℤ
    | _ + 2 => ModuleCat.of ℤ PUnit
  let d : ∀ k : ℕ, X (k + 1) ⟶ X k := fun k => match k with
    | 0 => ModuleCat.ofHom ((2 : ℤ) • LinearMap.id)
    | _ + 1 => 0
  let C : ChainComplex (ModuleCat.{0} ℤ) ℕ :=
    ChainComplex.of X d fun k => by cases k <;> exact zero_comp
  let aug : C.X 0 ⟶ ModuleCat.of ℤ (ZMod 2) :=
    ModuleCat.ofHom (Int.castAddHom (ZMod 2)).toIntLinearMap
  have hda : C.d 1 0 ≫ aug = 0 := by
    refine ModuleCat.hom_ext (LinearMap.ext fun (x : ℤ) => ?_)
    change (((2 : ℤ) * x : ℤ) : ZMod 2) = 0
    rw [Int.cast_mul, show ((2 : ℤ) : ZMod 2) = 0 from rfl, zero_mul]
  have hS : (ShortComplex.mk (C.d 1 0) aug hda).ShortExact := by
    refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
    · rw [ShortComplex.moduleCat_exact_iff]
      intro (x : ℤ) hx
      obtain ⟨y, hy⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x 2).1 hx
      exact ⟨y, hy.symm⟩
    · rw [ModuleCat.mono_iff_injective]
      change Function.Injective (fun x : ℤ => (2 : ℤ) * x)
      exact mul_right_injective₀ two_ne_zero
    · rw [ModuleCat.epi_iff_surjective]
      intro (y : ZMod 2)
      obtain ⟨x, hx⟩ := ZMod.intCast_surjective y
      exact ⟨x, hx⟩
  let π : C ⟶ (ChainComplex.single₀ (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ (ZMod 2)) :=
    (ChainComplex.toSingle₀Equiv _ _).symm ⟨aug, hda⟩
  have hπ : QuasiIso π := ⟨fun k => by
    cases k with
    | zero =>
      rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros']
      · exact ⟨hS.exact, hS.epi_g⟩
      all_goals rfl
    | succ k =>
      rw [quasiIsoAt_iff_exactAt']
      · rw [HomologicalComplex.exactAt_iff' _ (k + 2) (k + 1) k
            (by simp only [ChainComplex.prev, Nat.reduceEqDiff])
            (by simp only [ChainComplex.next_nat_succ]),
          ShortComplex.moduleCat_exact_iff]
        match k with
        | 0 =>
          intro (x : ℤ) hx
          have hx0 : x = 0 :=
            (ModuleCat.mono_iff_injective _).1 hS.mono_f (hx.trans (map_zero _).symm)
          exact ⟨0, by rw [map_zero]; exact hx0.symm⟩
        | k + 1 => exact fun x _ => ⟨0, Subsingleton.elim (α := PUnit) _ _⟩
      · exact ChainComplex.exactAt_succ_single_obj _ _⟩
  let P : ProjectiveResolution (ModuleCat.of ℤ (ZMod 2)) :=
    { complex := C
      projective := fun k => match k with
        | 0 => inferInstanceAs (Projective (ModuleCat.of ℤ ℤ))
        | 1 => inferInstanceAs (Projective (ModuleCat.of ℤ ℤ))
        | _ + 2 => inferInstanceAs (Projective (ModuleCat.of ℤ PUnit))
      π := π
      quasiIso := hπ }
  let N : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ
  let K := P.complex.linearYonedaObj ℤ N
  let S := K.sc' 0 1 2
  have hz : IsZero (C.X 2) :=
    @ModuleCat.isZero_of_subsingleton _ _ _ (inferInstanceAs (Subsingleton PUnit))
  have hs : Subsingleton (C.X 2 ⟶ N) := ⟨hz.eq_of_src⟩
  have hg : S.g = 0 := (@ModuleCat.isZero_of_subsingleton _ _ S.X₃ hs).eq_of_tgt _ _
  let ev : S.X₂ ⟶ ModuleCat.of ℤ (ZMod 2) := ModuleCat.ofHom
    { toFun := fun φ => (((φ : C.X 1 ⟶ N).hom (1 : ℤ) : ℤ) : ZMod 2)
      map_add' := fun φ ψ => Int.cast_add _ _
      map_smul' := fun r φ => by
        change (((r • (φ : C.X 1 ⟶ N).hom (1 : ℤ) : ℤ)) : ZMod 2) = r • _
        rw [smul_eq_mul, Int.cast_mul, zsmul_eq_mul] }
  have hfev : S.f ≫ ev = 0 := by
    refine ModuleCat.hom_ext (LinearMap.ext fun ψ => ?_)
    change (((ψ : C.X 0 ⟶ N).hom ((2 : ℤ) • (1 : ℤ)) : ℤ) : ZMod 2) = 0
    rw [LinearMap.map_smul, smul_eq_mul, Int.cast_mul,
      show ((2 : ℤ) : ZMod 2) = 0 from rfl, zero_mul]
  let T : ShortComplex (ModuleCat.{0} ℤ) := ShortComplex.mk S.f ev hfev
  have hT : T.Exact := by
    rw [ShortComplex.moduleCat_exact_iff]
    intro φ hφ
    obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 hφ
    refine ⟨(ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ ℤ c) : C.X 0 ⟶ N), ?_⟩
    refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
    change ((2 : ℤ) • (1 : ℤ)) • c = (φ : C.X 1 ⟶ N).hom (1 : ℤ)
    rw [hc, smul_eq_mul, smul_eq_mul, mul_one]
    rfl
  have hev : Epi T.g := by
    rw [ModuleCat.epi_iff_surjective]
    intro (y : ZMod 2)
    obtain ⟨x, hx⟩ := ZMod.intCast_surjective y
    refine ⟨(ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ ℤ x) : C.X 1 ⟶ N), ?_⟩
    change (((1 : ℤ) • x : ℤ) : ZMod 2) = y
    rw [one_smul, hx]
  exact ⟨(P.isoExt 1 N ≪≫ K.homologyIsoSc' 0 1 2 (ComplexShape.prev_eq' _ rfl)
      (ComplexShape.next_eq' _ rfl) ≪≫
    (ShortComplex.RightHomologyData.ofIsColimitCokernelCofork S hg _
      hT.gIsCokernel).homologyIso).toLinearEquiv⟩

/-- A `ℤ`-linear equivalence `Ext¹_ℤ(ℤ/2, ℤ) ≃ₗ[ℤ] ℤ/2`, taken from
`ext_one_zmod_two_int`.
Catalogue: ht-def-ext-functor. -/
noncomputable example :
    ((Ext ℤ (ModuleCat ℤ) 1).obj (Opposite.op (ModuleCat.of ℤ (ZMod 2)))).obj
      (ModuleCat.of ℤ ℤ) ≃ₗ[ℤ] ModuleCat.of ℤ (ZMod 2) :=
  Classical.choice ext_one_zmod_two_int

end ExtOneZModTwoInt
