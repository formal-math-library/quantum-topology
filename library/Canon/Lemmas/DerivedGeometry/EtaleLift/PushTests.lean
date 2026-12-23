import Canon.Lemmas.DerivedGeometry.Cells.PushExtension
import Canon.Lemmas.DerivedGeometry.Cells.Semifree
import Canon.Lemmas.DerivedGeometry.EtaleLift.CellCriterion
import Mathlib.RingTheory.RingHom.Smooth

/-!
# Cobase change of smooth cell extensions

The derivation tests of a cell extension pass to its cobase change along any map, and the
homology in degree zero of the cobase change is the base change of that of the extension.  So the
cobase change of an extension that is flat and smooth on `H₀` is again one.

## Main results

* `DerivedGeometry.CellExtension.nullTests_push`: tests pass to the cobase change.
* `DerivedGeometry.CellExtension.mapZeroHomology_push_of_stableUnderBaseChange`: properties
  stable under base change do on `H₀`, smoothness in particular.
* `DerivedGeometry.CellExtension.isFlatMap_and_smooth_push`: flat smooth extensions are stable.
-/

universe u

open CategoryTheory CommDGAlgCat TensorProduct

namespace DerivedGeometry

/-- A map on `H₀` of a semifree algebra as a map of dg algebras to a ring in degree zero. -/
noncomputable def FreeGenerators.toOfAlgebra {k : Type u} [CommRing k] {A : CommDGAlgCat.{u} k}
    (G : FreeGenerators A) {T : Type u} [CommRing T] [Algebra k T]
    (χ : A.zeroHomology →ₐ[k] T) : A ⟶ ofAlgebra k T :=
  ObjectProperty.homMk
    { toAlgHom := χ.comp G.classZero
      map_mem := fun {m x} hx => by
        show χ (G.classZero x) ∈ degreeZeroDeg k T m
        by_cases hm : m = 0
        · subst hm
          exact mem_degreeZeroDeg_zero _
        · rw [G.classZero_of_ne hm hx, map_zero]
          exact zero_mem _
      map_d := fun x => by
        show χ (G.classZero (A.obj.d x)) = 0
        rw [G.classZero_d, map_zero] }

namespace CellExtension

attribute [local instance] CellExtension.order

variable {k : Type u} [CommRing k] [Algebra ℚ k] {R R' : CommDGAlgCat.{u} k} {E : CellExtension R}
  (φ : R ⟶ R')

/-- **Tests pass to the cobase change.** -/
theorem nullTests_push (GA : FreeGenerators E.total) (GA' : FreeGenerators (E.push φ).total)
    {j : ℤ} (hE : NullTests E.incl GA.classZero j) :
    NullTests (E.push φ).incl GA'.classZero j := by
  intro N _ _ _ _ D hD hDd
  set σ := mapZeroHomology (E.pushHom φ)
  let : Module E.total.zeroHomology N := Module.compHom N σ.toRingHom
  have : IsScalarTower k E.total.zeroHomology N := IsScalarTower.of_algebraMap_smul fun c x => by
    show σ (algebraMap k _ c) • x = c • x
    rw [σ.commutes, algebraMap_smul]
  have hσ : ∀ x, GA'.classZero ((E.pushHom φ).hom.toAlgHom x) = σ (GA.classZero x) :=
    classZero_map GA' GA (E.pushHom φ)
  have hincl : ∀ r, (E.pushHom φ).hom.toAlgHom (E.incl.hom.toAlgHom r) =
      (E.push φ).incl.hom.toAlgHom (φ.hom.toAlgHom r) :=
    fun r => congrArg (fun F : R ⟶ (E.push φ).total => F.hom.toAlgHom r) (E.incl_pushHom φ)
  obtain ⟨h, hh, hDh⟩ := hE N (D ∘ₗ (E.pushHom φ).hom.toAlgHom.toLinearMap)
    ⟨fun m hm x hx => hD.eq_zero_of_ne m hm _ ((E.pushHom φ).hom.map_mem hx),
      fun r => (congrArg D (hincl r)).trans (hD.map_image _),
      fun a b => (congrArg D (map_mul (E.pushHom φ).hom.toAlgHom a b)).trans
        ((hD.leibniz _ _).trans (by rw [hσ, hσ]; rfl))⟩
    (fun x => (congrArg D ((E.pushHom φ).hom.map_d x)).trans (hDd _))
  have hε : ∀ n : ℤ, n ≠ 0 → ∀ x ∈ (E.push φ).total.obj.deg n, GA'.classZero x = 0 :=
    fun _ => GA'.classZero_of_ne
  let L : ((E.push φ).Index →₀ (E.push φ).total.zeroHomology) →ₗ[(E.push φ).total.zeroHomology]
      N := Finsupp.linearCombination _ fun i => h (E.gen i)
  have hL : ∀ x, L ((E.push φ).degreeProj _ (j - 1) x) = L x := fun x => by
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | single i a =>
      rw [degreeProj_single]
      split_ifs with hi
      · rfl
      · rw [map_zero, Finsupp.linearCombination_single,
          hh.eq_zero_of_ne _ hi _ (E.gen_mem i), smul_zero]
  have hh' := (E.push φ).isDerivationInto_comp_differential GA'.classZero hε hL
  set h' := L.restrictScalars k ∘ₗ (E.push φ).differential GA'.classZero hε with h'_def
  -- the new derivation restricts to the old one
  have hres : ∀ x, h' ((E.pushHom φ).hom.toAlgHom x) = h x := fun x => by
    induction x using E.induction_generators with
    | one => rw [map_one, hh'.map_one, hh.map_one]
    | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
    | incl_mul a p hp =>
      rw [map_mul, hh'.leibniz, hh.leibniz, hincl, hh'.map_image, hh.map_image, smul_zero,
        smul_zero, hp, ← hincl, hσ]
      rfl
    | gen_mul i p hp =>
      rw [map_mul, hh'.leibniz, hh.leibniz, hp, hσ, hσ]
      show σ (GA.classZero (E.gen i)) • h p + σ (GA.classZero p) • _ =
        σ (GA.classZero (E.gen i)) • h p + σ (GA.classZero p) • h (E.gen i)
      refine congrArg (fun v => σ (GA.classZero (E.gen i)) • h p + σ (GA.classZero p) • v) ?_
      rw [E.pushHom_gen, h'_def]
      show L ((E.push φ).differential GA'.classZero hε ((E.push φ).gen i)) = _
      rw [differential_gen, Finsupp.linearCombination_single, one_smul]
  refine ⟨h', hh', fun x => ?_⟩
  show D x = L ((E.push φ).differential GA'.classZero hε ((E.push φ).total.obj.d x))
  rw [(E.push φ).differential_d GA'.classZero hε GA'.classZero_d,
    (E.push φ).eq_linearCombination_differential GA'.classZero hε hD.map_image hD.leibniz]
  set z := (E.push φ).differential GA'.classZero hε x
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single i a =>
    rw [Finsupp.linearCombination_single,
      show Finsupp.single i a = a • Finsupp.single i 1 by simp, map_smul, map_smul,
      differentialD_single]
    refine congrArg (a • ·) ?_
    show D _ = h' ((E.push φ).total.obj.d ((E.push φ).gen i))
    rw [← E.pushHom_gen, ← (E.pushHom φ).hom.map_d, hres, ← hDh]
    rfl

/-- Maps out of `H₀` of the cobase change are known on `H₀` of the two algebras. -/
theorem zeroHomology_push_hom_ext (GR' : FreeGenerators R') (GA : FreeGenerators E.total)
    (GA' : FreeGenerators (E.push φ).total) {T : Type u} [Ring T] [Algebra k T]
    {F F' : (E.push φ).total.zeroHomology →ₐ[k] T}
    (h₁ : ∀ a, F (mapZeroHomology (E.push φ).incl a) = F' (mapZeroHomology (E.push φ).incl a))
    (h₂ : ∀ b, F (mapZeroHomology (E.pushHom φ) b) = F' (mapZeroHomology (E.pushHom φ) b)) :
    F = F' := by
  have key : F.comp GA'.classZero = F'.comp GA'.classZero :=
    algHom_ext (E := E.push φ) (φ := F.comp GA'.classZero) (ψ := F'.comp GA'.classZero) (fun r => by
      show F (GA'.classZero _) = F' (GA'.classZero _)
      rw [classZero_map GA' GR', h₁]) fun i => by
      show F (GA'.classZero _) = F' (GA'.classZero _)
      rw [← E.pushHom_gen, classZero_map GA' GA, h₂]
  refine AlgHom.ext fun t => ?_
  obtain ⟨x, -, rfl⟩ := GA'.exists_classZero_eq t
  exact AlgHom.congr_fun key x

/-- Compatible maps out of `H₀` of the two algebras extend to `H₀` of the cobase change. -/
theorem exists_zeroHomology_push_desc (GR : FreeGenerators R) (GR' : FreeGenerators R')
    (GA : FreeGenerators E.total) {T : Type u} [CommRing T] [Algebra k T]
    (χ₁ : R'.zeroHomology →ₐ[k] T) (χ₂ : E.total.zeroHomology →ₐ[k] T)
    (h : ∀ s, χ₂ (mapZeroHomology E.incl s) = χ₁ (mapZeroHomology φ s)) :
    ∃ Ψ : (E.push φ).total.zeroHomology →ₐ[k] T,
      (∀ a, Ψ (mapZeroHomology (E.push φ).incl a) = χ₁ a) ∧
        ∀ b, Ψ (mapZeroHomology (E.pushHom φ) b) = χ₂ b := by
  have hcomm : E.incl ≫ GA.toOfAlgebra χ₂ = φ ≫ GR'.toOfAlgebra χ₁ :=
    ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext fun r => by
      show χ₂ (GA.classZero (E.incl.hom.toAlgHom r)) = χ₁ (GR'.classZero (φ.hom.toAlgHom r))
      rw [classZero_map GA GR, classZero_map GR' GR]
      exact h _))
  let G := E.pushDesc φ (GR'.toOfAlgebra χ₁) (GA.toOfAlgebra χ₂) hcomm
  refine ⟨Ideal.Quotient.liftₐ _
    (G.hom.toAlgHom.comp (E.push φ).total.zeroCycles.val) fun z hz => ?_, fun a => ?_, fun b => ?_⟩
  · obtain ⟨y, -, hyz⟩ := hz
    show G.hom.toAlgHom z.1 = 0
    rw [show z.1 = (E.push φ).total.obj.d y from hyz.symm, G.hom.map_d]
    rfl
  · obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective (I := R'.zeroBoundaries) a
    refine (congrArg (fun F : R' ⟶ ofAlgebra k T => F.hom.toAlgHom r.1)
      (E.incl_pushDesc φ (GR'.toOfAlgebra χ₁) (GA.toOfAlgebra χ₂) hcomm)).trans ?_
    exact congrArg χ₁
      (congrArg R'.toZeroHomology (Subtype.ext (DirectSum.decompose_of_mem_same _ r.2.1)))
  · obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective (I := E.total.zeroBoundaries) b
    exact (congrArg (fun F : E.total ⟶ ofAlgebra k T => F.hom.toAlgHom x.1)
      (E.pushHom_pushDesc φ (GR'.toOfAlgebra χ₁) (GA.toOfAlgebra χ₂) hcomm)).trans
        (congrArg χ₂ (classZero_val GA x))

/-- The square of maps on `H₀` of a cobase change commutes. -/
theorem mapZeroHomology_pushHom (GR : FreeGenerators R) (GR' : FreeGenerators R')
    (GA : FreeGenerators E.total) (GA' : FreeGenerators (E.push φ).total) (s : R.zeroHomology) :
    mapZeroHomology (E.pushHom φ) (mapZeroHomology E.incl s) =
      mapZeroHomology (E.push φ).incl (mapZeroHomology φ s) := by
  obtain ⟨r, -, rfl⟩ := GR.exists_classZero_eq s
  have h := congrArg GA'.classZero
    (congrArg (fun F : R ⟶ (E.push φ).total => F.hom.toAlgHom r) (E.incl_pushHom φ))
  exact ((congrArg (mapZeroHomology (E.pushHom φ)) (classZero_map GA GR E.incl r).symm).trans
    (classZero_map GA' GA (E.pushHom φ) (E.incl.hom.toAlgHom r)).symm).trans (h.trans
      ((classZero_map GA' GR' (E.push φ).incl (φ.hom.toAlgHom r)).trans
        (congrArg (mapZeroHomology (E.push φ).incl) (classZero_map GR' GR φ r))))

/-- **A property stable under base change passes to the cobase change on `H₀`**: that of the
cobase change is the base change. -/
theorem mapZeroHomology_push_of_stableUnderBaseChange
    {P : ∀ {A B : Type u} [CommRing A] [CommRing B], (A →+* B) → Prop}
    (hP : RingHom.IsStableUnderBaseChange P) (hP' : RingHom.RespectsIso P)
    (GR : FreeGenerators R) (GR' : FreeGenerators R')
    (GA : FreeGenerators E.total) (GA' : FreeGenerators (E.push φ).total)
    (hs : P (mapZeroHomology E.incl).toRingHom) :
    P (mapZeroHomology (E.push φ).incl).toRingHom := by
  algebraize [(mapZeroHomology φ).toRingHom, (mapZeroHomology E.incl).toRingHom]
  have : SMulCommClass R.zeroHomology k R'.zeroHomology := ⟨fun s c a => by
    simp only [Algebra.smul_def]; ring⟩
  let T := R'.zeroHomology ⊗[R.zeroHomology] E.total.zeroHomology
  let ι₂ : E.total.zeroHomology →ₐ[R.zeroHomology] T := Algebra.TensorProduct.includeRight
  let χ₁ : R'.zeroHomology →ₐ[k] T := Algebra.TensorProduct.includeLeft
  let χ₂ : E.total.zeroHomology →ₐ[k] T :=
    { toRingHom := ι₂.toRingHom
      commutes' := fun c => by
        rw [← (mapZeroHomology E.incl).commutes c, ← χ₁.commutes c,
          ← (mapZeroHomology φ).commutes c]
        exact ι₂.commutes _ }
  obtain ⟨Ψ, hΨ₁, hΨ₂⟩ := exists_zeroHomology_push_desc φ GR GR' GA χ₁ χ₂ fun s => ι₂.commutes s
  let : Algebra R.zeroHomology (E.push φ).total.zeroHomology :=
    ((mapZeroHomology (E.push φ).incl).comp (mapZeroHomology φ)).toRingHom.toAlgebra
  let a₁ : R'.zeroHomology →ₐ[R.zeroHomology] (E.push φ).total.zeroHomology :=
    { toRingHom := (mapZeroHomology (E.push φ).incl).toRingHom, commutes' := fun _ => rfl }
  let a₂ : E.total.zeroHomology →ₐ[R.zeroHomology] (E.push φ).total.zeroHomology :=
    { toRingHom := (mapZeroHomology (E.pushHom φ)).toRingHom
      commutes' := mapZeroHomology_pushHom φ GR GR' GA GA' }
  let Φ₀ : T →ₐ[R.zeroHomology] (E.push φ).total.zeroHomology :=
    Algebra.TensorProduct.lift a₁ a₂ fun _ _ => Commute.all _ _
  have hΦ₁ : ∀ a, Φ₀ (χ₁ a) = mapZeroHomology (E.push φ).incl a := fun a =>
    AlgHom.congr_fun (Algebra.TensorProduct.lift_comp_includeLeft a₁ a₂ fun _ _ => Commute.all _ _) a
  have hΦ₂ : ∀ b, Φ₀ (χ₂ b) = mapZeroHomology (E.pushHom φ) b := fun b =>
    AlgHom.congr_fun (Algebra.TensorProduct.lift_comp_includeRight a₁ a₂ fun _ _ => Commute.all _ _) b
  let Φ : T →ₐ[k] (E.push φ).total.zeroHomology :=
    { toRingHom := Φ₀.toRingHom
      commutes' := fun c => by
        rw [← χ₁.commutes c, ← (mapZeroHomology (E.push φ).incl).commutes c]
        exact hΦ₁ _ }
  have right : Φ.comp Ψ = AlgHom.id k _ := zeroHomology_push_hom_ext φ GR' GA GA'
    (fun a => (congrArg Φ (hΨ₁ a)).trans (hΦ₁ a)) fun b => (congrArg Φ (hΨ₂ b)).trans (hΦ₂ b)
  have left : ∀ t, Ψ (Φ t) = t := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | tmul a b =>
      have hab : a ⊗ₜ b = χ₁ a * χ₂ b := by
        show _ = (a ⊗ₜ (1 : E.total.zeroHomology) : T) * ((1 : R'.zeroHomology) ⊗ₜ b)
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      rw [hab, map_mul, map_mul]
      exact congrArg₂ (· * ·) ((congrArg Ψ (hΦ₁ a)).trans (hΨ₁ a))
        ((congrArg Ψ (hΦ₂ b)).trans (hΨ₂ b))
  let e : T ≃+* (E.push φ).total.zeroHomology :=
    RingEquiv.ofBijective Φ ⟨Function.LeftInverse.injective left,
      fun t => ⟨Ψ t, AlgHom.congr_fun right t⟩⟩
  rw [show (mapZeroHomology (E.push φ).incl).toRingHom =
      e.toRingHom.comp (algebraMap R'.zeroHomology T) from RingHom.ext fun a => (hΦ₁ a).symm]
  let := Algebra.TensorProduct.rightAlgebra (R := R.zeroHomology) (A := R'.zeroHomology)
    (B := E.total.zeroHomology)
  exact hP'.1 _ e (hP R.zeroHomology E.total.zeroHomology R'.zeroHomology T hs)

/-- **Smoothness on `H₀` passes to the cobase change**, whose `H₀` is the base change. -/
theorem smooth_mapZeroHomology_push (GR : FreeGenerators R) (GR' : FreeGenerators R')
    (GA : FreeGenerators E.total) (GA' : FreeGenerators (E.push φ).total)
    (hs : (mapZeroHomology E.incl).toRingHom.Smooth) :
    (mapZeroHomology (E.push φ).incl).toRingHom.Smooth :=
  mapZeroHomology_push_of_stableUnderBaseChange φ RingHom.Smooth.isStableUnderBaseChange
    RingHom.Smooth.respectsIso GR GR' GA GA' hs

/-- **Cobase changes of flat extensions that are smooth on `H₀` are of the same kind.** -/
theorem isFlatMap_and_smooth_push (hR : IsSemifree R) (hR' : IsSemifree R')
    (hflat : IsFlatMap E.incl) (hs : (mapZeroHomology E.incl).toRingHom.Smooth) :
    IsFlatMap (E.push φ).incl ∧ (mapZeroHomology (E.push φ).incl).toRingHom.Smooth := by
  obtain ⟨GR⟩ := FreeGenerators.nonempty_of_isSemifree hR
  obtain ⟨GR'⟩ := FreeGenerators.nonempty_of_isSemifree hR'
  obtain ⟨GA⟩ := FreeGenerators.nonempty_of_isSemifree (isSemifree_total E hR)
  obtain ⟨GA'⟩ := FreeGenerators.nonempty_of_isSemifree (isSemifree_total (E.push φ) hR')
  have hs' := smooth_mapZeroHomology_push φ GR GR' GA GA' hs
  exact ⟨isFlatMap_of_nullTests_of_smooth GA' hR' hs' fun j hj =>
    nullTests_push φ GA GA' (nullTests_of_isFlatMap_of_smooth GA hR hflat hs hj), hs'⟩

end CellExtension

end DerivedGeometry
