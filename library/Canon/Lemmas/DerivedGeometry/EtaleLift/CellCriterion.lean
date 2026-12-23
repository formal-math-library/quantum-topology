import Canon.Lemmas.DerivedGeometry.EtaleLift.DerivationTest
import Canon.Lemmas.DerivedGeometry.EtaleLift.SmoothFlat
import Canon.Lemmas.DerivedGeometry.EtaleLift.SquareHomology

/-!
# Smooth and étale cell extensions are recognised by derivation tests

For a cell extension that is of finite presentation on `H₀`, being flat and smooth on `H₀` is the
vanishing of the tests of positive degree, and being flat and étale on `H₀` that of all tests.

## Main results

* `DerivedGeometry.CellExtension.formallySmooth_zeroCyclesMap`: cells of degree zero are free.
* `DerivedGeometry.CellExtension.isFlatMap_and_smooth_iff_nullTests`,
  `DerivedGeometry.CellExtension.isFlatMap_and_etale_iff_nullTests`: the criteria.
-/

universe u

open CategoryTheory DirectSum CommDGAlgCat

namespace DerivedGeometry.CellExtension

attribute [local instance] CellExtension.order

variable {k : Type u} [CommRing k] [Algebra ℚ k] {R : CommDGAlgCat.{u} k} {E : CellExtension R}

/-- The cycles of degree zero of an extension are formally smooth over those of the base. -/
theorem formallySmooth_zeroCyclesMap (GA : FreeGenerators E.total) (GR : FreeGenerators R) :
    (zeroCyclesMap E.incl).toRingHom.FormallySmooth := by
  algebraize [(zeroCyclesMap E.incl).toRingHom]
  refine Algebra.FormallySmooth.of_comp_surjective fun C _ _ I hI π => ?_
  let : Algebra k C := ((algebraMap R.zeroCycles C).comp (algebraMap k R.zeroCycles)).toAlgebra
  have : IsScalarTower k R.zeroCycles C := IsScalarTower.of_algebraMap_eq' rfl
  choose y hy using fun i => Ideal.Quotient.mk_surjective (π (GA.zeroPart (E.gen i)))
  let x : E.Index → (ofAlgebra k C).obj.carrier := fun i => if E.degree i = 0 then y i else 0
  have hx : ∀ i, x i ∈ (ofAlgebra k C).obj.deg (E.degree i : ℤ) := fun i => by
    show x i ∈ degreeZeroDeg k C _
    by_cases hi : E.degree i = 0
    · rw [hi]
      exact mem_degreeZeroDeg_zero _
    · rw [show x i = 0 from if_neg hi]
      exact zero_mem _
  let φ : R.obj.carrier →ₐ[k] C := (IsScalarTower.toAlgHom k R.zeroCycles C).comp GR.zeroPart
  have hφ : ∀ {N : ℤ} {a : R.obj.carrier}, a ∈ R.obj.deg N →
      φ a ∈ (ofAlgebra k C).obj.deg N := fun {N a} ha => by
    show φ a ∈ degreeZeroDeg k C N
    by_cases hN : N = 0
    · subst hN
      exact mem_degreeZeroDeg_zero _
    · rw [show φ a = 0 by
        show algebraMap R.zeroCycles C (GR.zeroPart a) = 0
        rw [show GR.zeroPart a = 0 from Subtype.ext (decompose_of_mem_ne _ ha hN), map_zero]]
      exact zero_mem _
  let G : E.total.obj.carrier →ₐ[k] C := algLift (A := ofAlgebra k C) φ hφ hx
  have hG : ∀ r, G (E.incl.hom.toAlgHom r) = algebraMap R.zeroCycles C (GR.zeroPart r) :=
    fun r => algLift_incl (A := ofAlgebra k C) φ hφ hx r
  have hincl : ∀ r, GA.zeroPart (E.incl.hom.toAlgHom r) =
      zeroCyclesMap E.incl (GR.zeroPart r) := fun r => Subtype.ext (by
    show (decompose E.total.obj.deg (E.incl.hom.toAlgHom r) 0 : E.total.obj.carrier) = _
    rw [← map_decompose]
    rfl)
  have key : ∀ p, Ideal.Quotient.mk I (G p) = π (GA.zeroPart p) := by
    refine fun p => AlgHom.congr_fun (algHom_ext (E := E)
      (φ := (Ideal.Quotient.mkₐ k I).comp G)
      (ψ := { toRingHom := π.toRingHom.comp GA.zeroPart.toRingHom
              commutes' := fun c => by
                show π (GA.zeroPart (algebraMap k _ c)) = _
                rw [GA.zeroPart.commutes, ← (zeroCyclesMap E.incl).commutes]
                exact π.commutes (algebraMap k R.zeroCycles c) })
      (fun r => ?_) fun i => ?_) p
    · show Ideal.Quotient.mk I (G _) = π (GA.zeroPart _)
      rw [hG, hincl]
      exact (π.commutes (GR.zeroPart r)).symm
    · show Ideal.Quotient.mk I (G (E.gen i)) = π (GA.zeroPart (E.gen i))
      rw [show G (E.gen i) = x i from algLift_gen (A := ofAlgebra k C) φ hφ hx i]
      by_cases hi : E.degree i = 0
      · rw [show x i = y i from if_pos hi, hy]
      · rw [show x i = 0 from if_neg hi, show GA.zeroPart (E.gen i) = 0 from
          Subtype.ext (decompose_of_mem_ne _ (E.gen_mem i) (by omega)), map_zero, map_zero]
  refine ⟨{ toRingHom := G.toRingHom.comp E.total.zeroCycles.val.toRingHom
            commutes' := fun r => (hG r.1).trans (congrArg (algebraMap R.zeroCycles C)
              (Subtype.ext (decompose_of_mem_same _ r.2.1))) }, AlgHom.ext fun z => ?_⟩
  exact (key z.1).trans (congrArg π (Subtype.ext (decompose_of_mem_same _ z.2.1)))

variable (GA : FreeGenerators E.total)

/-- **Smooth extensions are those with null tests of positive degree.** -/
theorem isFlatMap_and_smooth_iff_nullTests (hR : IsSemifree R)
    (hfp : (mapZeroHomology E.incl).toRingHom.FinitePresentation) :
    IsFlatMap E.incl ∧ (mapZeroHomology E.incl).toRingHom.Smooth ↔
      ∀ j : ℕ, 1 ≤ j → NullTests E.incl GA.classZero j := by
  refine ⟨fun h j hj => nullTests_of_isFlatMap_of_smooth GA hR h.1 h.2 hj, fun hT => ?_⟩
  obtain ⟨GR⟩ := FreeGenerators.nonempty_of_isSemifree hR
  have hs : (mapZeroHomology E.incl).toRingHom.Smooth := RingHom.smooth_def.2
    ⟨formallySmooth_mapZeroHomology (fun _ hn _ hx => GA.eq_zero_of_neg hn hx) (classZero_val GA)
      (fun _ => GA.classZero_of_ne) (formallySmooth_zeroCyclesMap GA GR)
      (by simpa using hT 1 le_rfl), hfp⟩
  exact ⟨isFlatMap_of_nullTests_of_smooth GA hR hs hT, hs⟩

/-- The tests of degree zero vanish when `H₀` is formally unramified over that of the base. -/
theorem nullTests_zero_of_formallyUnramified
    (h : (mapZeroHomology E.incl).toRingHom.FormallyUnramified) :
    NullTests E.incl GA.classZero 0 := by
  intro N _ _ _ _ D hD hDd
  algebraize [(mapZeroHomology E.incl).toRingHom]
  let : Module R.zeroHomology N := Module.compHom N (mapZeroHomology E.incl).toRingHom
  have : IsScalarTower R.zeroHomology E.total.zeroHomology N :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have hsurj : Function.Surjective E.total.toZeroHomology := Ideal.Quotient.mk_surjective
  let D₀ : E.total.zeroHomology → N := fun t => D (Function.surjInv hsurj t).1
  have hD₀ : ∀ z, D₀ (E.total.toZeroHomology z) = D z.1 := fun z => by
    obtain ⟨y, -, hy⟩ :=
      Ideal.Quotient.eq.1 (Function.surjInv_eq hsurj (E.total.toZeroHomology z))
    rw [← sub_eq_zero]
    show D _ - D _ = 0
    rw [← map_sub]
    exact (congrArg D hy.symm).trans (hDd y)
  have hmul : ∀ a b, D₀ (a * b) = a • D₀ b + b • D₀ a := fun a b => by
    obtain ⟨a, rfl⟩ := hsurj a
    obtain ⟨b, rfl⟩ := hsurj b
    rw [← map_mul, hD₀, hD₀, hD₀]
    exact (hD.leibniz a.1 b.1).trans (by rw [classZero_val, classZero_val])
  have hbase : ∀ r : R.zeroHomology, D₀ (algebraMap R.zeroHomology E.total.zeroHomology r) = 0 :=
      fun r => by
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective (I := R.zeroBoundaries) r
    exact (hD₀ (zeroCyclesMap E.incl c)).trans (hD.map_image c.1)
  let δ : Derivation R.zeroHomology E.total.zeroHomology N :=
    Derivation.mk'
      { toFun := D₀
        map_add' := fun a b => by
          obtain ⟨a, rfl⟩ := hsurj a
          obtain ⟨b, rfl⟩ := hsurj b
          rw [← map_add, hD₀, hD₀, hD₀]
          exact map_add D a.1 b.1
        map_smul' := fun r a => by
          rw [Algebra.smul_def, hmul, hbase, smul_zero, add_zero, RingHom.id_apply]
          rfl }
      hmul
  have hδ : ∀ t, D₀ t = 0 := fun t => by
    rw [show D₀ t = δ t from rfl, ← δ.liftKaehlerDifferential_comp_D t,
      Subsingleton.elim (KaehlerDifferential.D _ _ t) 0, map_zero]
  refine ⟨0, ⟨fun _ _ _ _ => rfl, fun _ => rfl, fun _ _ => by simp⟩, fun x => ?_⟩
  rw [LinearMap.zero_apply]
  induction x using DirectSum.Decomposition.inductionOn E.total.obj.deg with
  | zero => exact map_zero D
  | add a b ha hb => rw [map_add, ha, hb, add_zero]
  | @homogeneous m a =>
    rcases eq_or_ne m 0 with rfl | hm
    · exact (hD₀ ⟨a.1, a.2, GA.eq_zero_of_neg (by omega) (E.total.obj.d_mem a.2)⟩).symm.trans
        (hδ _)
    · exact hD.eq_zero_of_ne m hm _ a.2

/-- **Étale extensions are those with null tests in every degree.** -/
theorem isFlatMap_and_etale_iff_nullTests (hR : IsSemifree R)
    (hfp : (mapZeroHomology E.incl).toRingHom.FinitePresentation) :
    IsFlatMap E.incl ∧ (mapZeroHomology E.incl).toRingHom.Etale ↔
      ∀ j : ℕ, NullTests E.incl GA.classZero j := by
  rw [RingHom.etale_iff_formallyUnramified_and_smooth]
  constructor
  · rintro ⟨hflat, hu, hs⟩ j
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · exact nullTests_zero_of_formallyUnramified GA hu
    · exact nullTests_of_isFlatMap_of_smooth GA hR hflat hs hj
  · intro hT
    obtain ⟨GR⟩ := FreeGenerators.nonempty_of_isSemifree hR
    obtain ⟨hflat, hs⟩ := (isFlatMap_and_smooth_iff_nullTests GA hR hfp).2 fun j _ => hT j
    exact ⟨hflat, formallyUnramified_mapZeroHomology (fun _ hn _ hx => GR.eq_zero_of_neg hn hx)
      (classZero_val GA) (fun _ => GA.classZero_of_ne) (by simpa using hT 0), hs⟩

end DerivedGeometry.CellExtension
