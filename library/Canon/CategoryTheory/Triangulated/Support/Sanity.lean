import Canon.CategoryTheory.Triangulated.Support
import Canon.CategoryTheory.Triangulated.Singularity.Sanity
import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
import Mathlib.Algebra.Category.ModuleCat.Projective

universe u

open CategoryTheory

namespace AlgebraicGeometry

namespace SpecSym

variable (K : Type u) [Field K] (N : Type u) [AddCommGroup N] [Module K N]

/-- The `K`-points of `A(N)` are the linear forms on `N`: distinct `g : N → K` give distinct points
(the kernels of `Sym N → K`).
Catalogue: rt-not-spec-sym. -/
theorem exists_injective_dual :
    ∃ P : Module.Dual K N → SpecSym K N, Function.Injective P := by
  refine ⟨fun g => (⟨RingHom.ker (SymmetricAlgebra.lift g), RingHom.ker_isPrime _⟩ :
    PrimeSpectrum (SymmetricAlgebra K N)), fun g g' h => LinearMap.ext fun x => ?_⟩
  have h' : RingHom.ker (SymmetricAlgebra.lift g) = RingHom.ker (SymmetricAlgebra.lift g') :=
    congrArg PrimeSpectrum.asIdeal h
  have hx : SymmetricAlgebra.ι K N x - algebraMap K _ (g x) ∈
      RingHom.ker (SymmetricAlgebra.lift g) := by
    simp [RingHom.mem_ker]
  rw [h', RingHom.mem_ker] at hx
  simp only [map_sub, SymmetricAlgebra.lift_ι_apply, AlgHom.commutes, Algebra.algebraMap_self_apply,
    sub_eq_zero] at hx
  exact hx.symm

/-- `A(K) = 𝔸¹_K` has two distinct points, unlike `Spec K`.
Catalogue: rt-not-spec-sym. -/
theorem nontrivial_self : Nontrivial (SpecSym K K) := by
  obtain ⟨P, hP⟩ := exists_injective_dual K K
  exact ⟨⟨P 0, P LinearMap.id, fun h => by
    simpa using congrArg (fun g : Module.Dual K K => g 1) (hP h)⟩⟩

/-- `A(0) = Spec A`: for a zero module `M`, `Sym M = A`.
Catalogue: rt-not-spec-sym. -/
theorem nonempty_iso_spec_of_subsingleton (A M : Type u) [CommRing A] [AddCommGroup M]
    [Module A M] [Subsingleton M] : Nonempty (SpecSym A M ≅ Spec (.of A)) := by
  have hsurj : Function.Surjective (algebraMap A (SymmetricAlgebra A M)) := by
    intro a
    induction a using SymmetricAlgebra.induction with
    | algebraMap r => exact ⟨r, rfl⟩
    | ι x => exact ⟨0, by rw [map_zero, Subsingleton.elim x 0, map_zero]⟩
    | mul a b ha hb =>
      obtain ⟨r, rfl⟩ := ha
      obtain ⟨s, rfl⟩ := hb
      exact ⟨r * s, map_mul _ _ _⟩
    | add a b ha hb =>
      obtain ⟨r, rfl⟩ := ha
      obtain ⟨s, rfl⟩ := hb
      exact ⟨r + s, map_add _ _ _⟩
  let e : A ≃+* SymmetricAlgebra A M := RingEquiv.ofBijective (algebraMap A (SymmetricAlgebra A M))
    ⟨(SymmetricAlgebra.algebraMap_leftInverse M).injective, hsurj⟩
  exact ⟨Scheme.Spec.mapIso (RingEquiv.toCommRingCatIso e).op⟩

end SpecSym

namespace PointHochschildCohomology

variable (k V : Type u) [CommRing k] [AddCommGroup V] [Module k V]

/-- `HH^1(pt/V) = 0`: `V` sits in degree `2`, and there is no odd cohomology.
Catalogue: rt-con-classical-hochschild-cohomology-algebra-hh. -/
theorem grade_one : grade k V 1 = ⊥ := by
  simp [grade]

/-- `HH^{-2}(pt/V) = 0`: no negative cohomology.
Catalogue: rt-con-classical-hochschild-cohomology-algebra-hh. -/
theorem grade_neg_two : grade k V (-2) = ⊥ := by
  simp [grade]

/-- Each `v ∈ V` lies in `HH^2(pt/V)`.
Catalogue: rt-con-classical-hochschild-cohomology-algebra-hh. -/
theorem tmul_mem_grade_two (v : V) :
    (SymmetricAlgebra.ι k V v ⊗ₜ[k] (1 : k) : PointHochschildCohomology k V) ∈ grade k V 2 := by
  rw [grade, if_pos ⟨by norm_num, even_two⟩, show ((2 : ℤ) / 2).toNat = 1 from rfl,
    HochschildActingAlgebra.grading, Submodule.pow_one,
    ← mul_one (SymmetricAlgebra.ι k V v ⊗ₜ[k] (1 : k))]
  exact Submodule.mul_mem_mul (Submodule.mem_map_of_mem (LinearMap.mem_range_self _ v))
    (Subalgebra.one_mem _)

/-- `Spec HH•(pt/V) = V^*` on `k`-points: the `k`-algebra maps `HH•(pt/V) → k` are the
linear forms on `V`.
Catalogue: rt-con-classical-hochschild-cohomology-algebra-hh. -/
theorem nonempty_algHom_equiv_dual :
    Nonempty ((PointHochschildCohomology k V →ₐ[k] k) ≃ Module.Dual k V) :=
  ⟨(AlgEquiv.arrowCongr (Algebra.TensorProduct.rid k k (SymmetricAlgebra k V))
    AlgEquiv.refl).trans SymmetricAlgebra.lift.symm⟩

end PointHochschildCohomology

end AlgebraicGeometry

namespace CategoryTheory.Abelian

variable (K : Type) [Field K]

/-- `h^1(pt, F) = 0`: a point has no higher cohomology (`𝒪_pt = K` is projective).
Catalogue: rt-not-h-i-notation. -/
theorem cohomologyDim_point_one (F : ModuleCat.{0} K) :
    cohomologyDim K (ModuleCat.of K K) F 1 = 0 := by
  have : Projective (ModuleCat.of K K) :=
    ModuleCat.projective_of_free (Module.Basis.singleton Unit K)
  have : Subsingleton (Ext (ModuleCat.of K K) F 1) :=
    ⟨fun a b => (Ext.eq_zero_of_projective (n := 0) a).trans
      (Ext.eq_zero_of_projective (n := 0) b).symm⟩
  exact Module.finrank_zero_of_subsingleton

/-- `h^0(pt, F) = dim F`: the global sections of a sheaf on a point.
Catalogue: rt-not-h-i-notation. -/
theorem cohomologyDim_point_zero (F : ModuleCat.{0} K) :
    cohomologyDim K (ModuleCat.of K K) F 0 = Module.finrank K F := by
  have hb : Function.Bijective fun v : F => ModuleCat.ofHom (LinearMap.toSpanSingleton K F v) :=
    ⟨fun v w h => by simpa using congrArg (fun g => g.hom 1) h,
      fun g => ⟨g.hom 1, by ext; simp⟩⟩
  let e : F ≃ₗ[K] Ext (ModuleCat.of K K) F 0 := LinearEquiv.ofBijective
    { toFun := fun v => Ext.mk₀ (ModuleCat.ofHom (LinearMap.toSpanSingleton K F v))
      map_add' := fun v w => by
        rw [← Ext.mk₀_add]
        congr 1
        ext
        simp
      map_smul' := fun r v => by
        rw [RingHom.id_apply, Ext.smul_eq_comp_mk₀, Ext.mk₀_comp_mk₀]
        congr 1
        ext
        simp }
    (by
      refine ⟨fun v w h => hb.1 ((Ext.mk₀_bijective _ _).1 h), fun x => ?_⟩
      obtain ⟨g, rfl⟩ := (Ext.mk₀_bijective _ _).2 x
      obtain ⟨v, rfl⟩ := hb.2 g
      exact ⟨v, rfl⟩)
  exact e.finrank_eq.symm

end CategoryTheory.Abelian

namespace SymmetricAlgebra

variable {k : Type u} [CommRing k] {V : Type u} [AddCommGroup V] [Module k V]

/-- The cone of the identity of `M`, `d(a, b) = (b, 0)` on `M ⊕ M[1]`, is acyclic: empty support.
Catalogue: rt-def-support-graded-module. -/
theorem cohomologySupport_cone (M : Type u) [AddCommGroup M] [Module (SymmetricAlgebra k V) M] :
    cohomologySupport (LinearMap.inl (SymmetricAlgebra k V) M M ∘ₗ
      LinearMap.snd (SymmetricAlgebra k V) M M) = ∅ := by
  rw [cohomologySupport, Module.support_eq_empty_iff, Submodule.Quotient.subsingleton_iff,
    eq_top_iff]
  rintro ⟨⟨a, b⟩, hx⟩ -
  have hb : b = 0 := by simpa using hx
  subst hb
  exact Submodule.mem_comap.2 ⟨(0, a), by simp⟩

/-- `Sym V` itself, with `d = 0`, has support all of `Spec Sym V`.
Catalogue: rt-def-support-graded-module. -/
theorem cohomologySupport_zero_self :
    cohomologySupport (0 : SymmetricAlgebra k V →ₗ[SymmetricAlgebra k V] SymmetricAlgebra k V) =
      Set.univ := by
  let e := (Submodule.quotEquivOfEqBot ((LinearMap.range
    (0 : SymmetricAlgebra k V →ₗ[SymmetricAlgebra k V] SymmetricAlgebra k V)).comap
      (LinearMap.ker (0 : SymmetricAlgebra k V →ₗ[SymmetricAlgebra k V]
        SymmetricAlgebra k V)).subtype) (by simp)).trans
    (LinearEquiv.ofTop _ LinearMap.ker_zero)
  rw [cohomologySupport, e.support_eq, Module.support_of_algebra]
  simp [(RingHom.injective_iff_ker_eq_bot (RingHom.id (SymmetricAlgebra k V))).1 fun _ _ h => h]

/-- The support of a DG `Sym(V[-2])`-module `A` is the classical support of its cohomology
`A.cohomology`, the library's `H•(A)`.
Catalogue: rt-def-support-graded-module. -/
theorem DGModule.support_eq_support_cohomology {N : Type u} [AddCommGroup N]
    [Module (SymmetricAlgebra k V) N] [Module k N] [IsScalarTower k (SymmetricAlgebra k V) N]
    (A : DGModule k V N) : A.support = Module.support (SymmetricAlgebra k V) A.cohomology :=
  rfl

end SymmetricAlgebra

namespace CategoryTheory.Pretriangulated.EvenGradedAction

variable {T : Type*} [Category* T] [Preadditive T] [HasShift T ℤ]
  {A : Type*} [CommRing A] {𝒜 : ℕ → AddSubgroup A} [GradedRing 𝒜] (ρ : EvenGradedAction T 𝒜)

/-- `supp_A(0) = ∅`.
Catalogue: rt-def-support-object-triangulated-category. -/
theorem support_of_isZero {t : T} (ht : Limits.IsZero t) : ρ.support t = ∅ :=
  PrimeSpectrum.zeroLocus_empty_of_one_mem
    ⟨0, ⟨1, SetLike.GradedOne.one_mem⟩, rfl, fun _ _ _ => ht.eq_of_src _ _⟩

/-- `supp_A(t)` is contained in every conical Zariski-closed `Y` with `t ∈ T_Y` (the minimality
of Definition 3.3.4, easy half).
Catalogue: rt-def-support-object-triangulated-category. -/
theorem support_subset_of_supportedOn {Y : Set (PrimeSpectrum A)}
    (hY : PrimeSpectrum.IsConicalClosed 𝒜 Y) {t : T} (ht : ρ.supportedOn Y t) :
    ρ.support t ⊆ Y := by
  obtain ⟨s, hs, rfl⟩ := hY
  refine PrimeSpectrum.zeroLocus_anti_mono fun a ha => ?_
  obtain ⟨n, hn⟩ := hs a ha
  exact ⟨n, ⟨a, hn⟩, rfl, ht n ⟨a, hn⟩
    (PrimeSpectrum.zeroLocus_anti_mono (Set.singleton_subset_iff.2 ha))⟩

/-- `supp_A(t)` is conical Zariski-closed.
Catalogue: rt-def-support-object-triangulated-category. -/
theorem isConicalClosed_support (t : T) : PrimeSpectrum.IsConicalClosed 𝒜 (ρ.support t) :=
  ⟨{a | ∃ (n : ℕ) (b : 𝒜 n), (b : A) = a ∧ ρ.torsion b t}, fun _ ⟨n, b, hb, _⟩ => ⟨n, hb ▸ b.2⟩,
    rfl⟩

/-- If `η_a` vanishes on `X`, then `X` lies in `T_{Y_a}`. -/
theorem torsion_of_act_app_eq_zero {n : ℕ} (a : 𝒜 n) {X : T} (h : (ρ.act n a).app X = 0) :
    ρ.torsion a X := by
  intro Y f hY
  have : IsIso ((ρ.act n a).app Y) := hY
  have hnat := (ρ.act n a).naturality f
  dsimp at hnat
  rw [h, Limits.zero_comp] at hnat
  exact (cancel_mono ((ρ.act n a).app Y)).1 (hnat.trans Limits.zero_comp.symm)

end CategoryTheory.Pretriangulated.EvenGradedAction

namespace CategoryTheory.Pretriangulated.EvenGradedAction

/-- `η_b` of `intOnK` on `X` is `b • 𝟙 X`, up to the isomorphism `X ≅ X⟦0⟧`. -/
theorem intOnK_act_zero_app (b : intGrading 0)
    (X : HomotopyCategory (ModuleCat.{0} ℤ) (ComplexShape.up ℤ)) :
    (intOnK.act 0 b).app X =
      ((b : ℤ) • 𝟙 X) ≫ (shiftFunctorZero' _ (2 * ((0 : ℕ) : ℤ)) (by simp)).inv.app X := by
  rw [Preadditive.zsmul_comp, Category.id_comp]
  rfl

/-- `X` is `b`-local for `intOnK` iff `b • 𝟙 X` is an isomorphism. -/
theorem intOnK_isLocal_iff (b : intGrading 0)
    (X : HomotopyCategory (ModuleCat.{0} ℤ) (ComplexShape.up ℤ)) :
    intOnK.IsLocal b X ↔ IsIso ((b : ℤ) • 𝟙 X) := by
  change IsIso ((intOnK.act 0 b).app X) ↔ _
  rw [intOnK_act_zero_app, isIso_comp_right_iff]

/-- Complexes concentrated in degree `0` embed faithfully into `K(ℤ-Mod)` (`H⁰`
recovers the module). -/
instance faithful_singleFunctor_comp_quotient :
    (CochainComplex.singleFunctor (ModuleCat.{0} ℤ) 0 ⋙
      HomotopyCategory.quotient (ModuleCat.{0} ℤ) (ComplexShape.up ℤ)).Faithful :=
  Functor.Faithful.of_comp_iso (G := HomotopyCategory.homologyFunctor _ _ 0)
    (Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (HomotopyCategory.homologyFunctorFactors _ _ 0) ≪≫
      HomologicalComplex.homologyFunctorSingleIso _ _ _)

/-- On a complex in degree `0`, `n • 𝟙` is the image of `n • 𝟙` on the module. -/
theorem zsmul_id_singleFunctor_quotient (M : ModuleCat.{0} ℤ) (n : ℤ) :
    n • 𝟙 ((HomotopyCategory.quotient (ModuleCat.{0} ℤ) (ComplexShape.up ℤ)).obj
      ((CochainComplex.singleFunctor (ModuleCat.{0} ℤ) 0).obj M)) =
    (CochainComplex.singleFunctor (ModuleCat.{0} ℤ) 0 ⋙
      HomotopyCategory.quotient (ModuleCat.{0} ℤ) (ComplexShape.up ℤ)).map (n • 𝟙 M) := by
  rw [Functor.map_zsmul, Functor.map_id]
  rfl

/-- At the witness `intOnK` (`ℤ` in degree `0` acting on `K(ℤ-Mod)`), `supp(ℤ/2) = V(2)`:
`ℤ/2` in degree `0` is `b`-torsion for `b = 2`, and for odd `b` it is itself `b`-local with a
non-zero identity.
Catalogue: rt-def-support-object-triangulated-category. -/
theorem intOnK_support_single_zmod_two :
    intOnK.support ((HomotopyCategory.quotient (ModuleCat.{0} ℤ) (ComplexShape.up ℤ)).obj
      ((CochainComplex.singleFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ (ZMod 2)))) =
    PrimeSpectrum.zeroLocus {(2 : ℤ)} := by
  let F := CochainComplex.singleFunctor (ModuleCat.{0} ℤ) 0 ⋙
    HomotopyCategory.quotient (ModuleCat.{0} ℤ) (ComplexShape.up ℤ)
  have h2 : (2 : ℤ) • 𝟙 (ModuleCat.of ℤ (ZMod 2)) = 0 := by
    ext x
    fin_cases x <;> rfl
  have hodd : ∀ b : ℤ, Odd b → b • 𝟙 (ModuleCat.of ℤ (ZMod 2)) = 𝟙 _ := by
    rintro b ⟨c, rfl⟩
    rw [add_smul, one_smul, mul_comm, mul_smul, h2, smul_zero, zero_add]
  refine Set.Subset.antisymm (PrimeSpectrum.zeroLocus_anti_mono (Set.singleton_subset_iff.2
    ⟨0, ⟨2, AddSubgroup.mem_top _⟩, rfl, torsion_of_act_app_eq_zero _ _ ?_⟩)) ?_
  · rw [intOnK_act_zero_app, zsmul_id_singleFunctor_quotient, h2, Functor.map_zero,
      Limits.zero_comp]
  intro p hp
  rw [PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff] at hp
  rintro a ⟨_ | n, b, rfl, ht⟩
  · rcases Int.even_or_odd (b : ℤ) with hb | hb
    · obtain ⟨c, hc⟩ := even_iff_two_dvd.1 hb
      rw [hc]
      exact p.asIdeal.mul_mem_right c hp
    · have hloc : intOnK.IsLocal b (F.obj (ModuleCat.of ℤ (ZMod 2))) := by
        rw [intOnK_isLocal_iff, ← Functor.map_id, ← Functor.map_zsmul, hodd _ hb,
          Functor.map_id]
        infer_instance
      have h1 : F.map (𝟙 (ModuleCat.of ℤ (ZMod 2))) = F.map 0 := by
        rw [Functor.map_id, Functor.map_zero]
        exact ht _ hloc
      have := congrArg (fun g => g.hom (1 : ZMod 2)) (F.map_injective h1)
      exact absurd this (by decide)
  · rw [eq_zero_of_mem_intGrading_succ b.2]
    exact zero_mem _

/-- At the witness `intOnK`, `supp(ℤ) = Spec ℤ`: for `b ≠ 0`, `ℚ` in degree `0` is `b`-local
and receives the non-zero map `ℤ → ℚ`, so only `b = 0` makes `ℤ` torsion.
Catalogue: rt-def-support-object-triangulated-category. -/
theorem intOnK_support_single_int :
    intOnK.support ((HomotopyCategory.quotient (ModuleCat.{0} ℤ) (ComplexShape.up ℤ)).obj
      ((CochainComplex.singleFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ ℤ))) =
    Set.univ := by
  let F := CochainComplex.singleFunctor (ModuleCat.{0} ℤ) 0 ⋙
    HomotopyCategory.quotient (ModuleCat.{0} ℤ) (ComplexShape.up ℤ)
  refine Set.eq_univ_of_forall fun p => ?_
  rintro a ⟨_ | n, b, rfl, ht⟩
  · by_cases hb : (b : ℤ) = 0
    · rw [hb]
      exact zero_mem _
    · have hiso : IsIso ((b : ℤ) • 𝟙 (ModuleCat.of ℤ ℚ)) := by
        rw [ConcreteCategory.isIso_iff_bijective]
        refine ⟨fun x y h => ?_, fun y => ⟨((b : ℤ) : ℚ)⁻¹ * y, ?_⟩⟩
        · simpa [hb] using h
        · simp [hb]
      have hloc : intOnK.IsLocal b (F.obj (ModuleCat.of ℤ ℚ)) := by
        rw [intOnK_isLocal_iff, ← Functor.map_id, ← Functor.map_zsmul]
        infer_instance
      let f : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℚ := ModuleCat.ofHom (Algebra.linearMap ℤ ℚ)
      have h1 : F.map f = F.map 0 := by
        rw [Functor.map_zero]
        exact ht _ hloc
      have := congrArg (fun g => g.hom (1 : ℤ)) (F.map_injective h1)
      simp [f] at this
  · rw [eq_zero_of_mem_intGrading_succ b.2]
    exact zero_mem _

end CategoryTheory.Pretriangulated.EvenGradedAction

namespace AlgebraicGeometry.QuasiSmooth

open MvPolynomial

/-- `Z = pt ×_{𝔸¹} pt` (no variables, `f = 0`): `H¹(T_z Z) = k ≠ 0`, `Sing(Z)_z = 𝔸¹`.
Catalogue: rt-def-support-cohomology-t-z-1-module-sym. -/
theorem nontrivial_tangentH1_selfIntersection :
    Nontrivial (TangentH1 (fun _ : Unit => (0 : MvPolynomial Empty ℚ)) Empty.elim) := by
  rw [Submodule.Quotient.nontrivial_iff, Set.range_eq_empty, Submodule.span_empty]
  exact bot_ne_top

/-- `Z = {x² = 1}` is smooth at `z = 1`: `H¹(T_z Z) = 0`, `Sing(Z)_z` is a point.
Catalogue: rt-def-support-cohomology-t-z-1-module-sym. -/
theorem subsingleton_tangentH1_smooth :
    Subsingleton (TangentH1 (fun _ : Unit => (X () ^ 2 - 1 : MvPolynomial Unit ℚ))
      fun _ => 1) := by
  rw [Submodule.Quotient.subsingleton_iff, eq_top_iff]
  intro v _
  have hcol : (fun _ : Unit => (2 : ℚ)) ∈ Submodule.span ℚ (Set.range fun i : Unit =>
      fun j : Unit => aeval (fun _ => (1 : ℚ)) (pderiv i (X () ^ 2 - 1 : MvPolynomial Unit ℚ))) :=
    Submodule.subset_span ⟨(), by ext; simp⟩
  convert Submodule.smul_mem _ (v () / 2) hcol using 1
  ext u
  simp

/-- `Z = {(x - 1)² = 0}` is singular at `z = 1`: `H¹(T_z Z) ≠ 0`.
Catalogue: rt-def-support-cohomology-t-z-1-module-sym. -/
theorem nontrivial_tangentH1_doublePoint :
    Nontrivial (TangentH1 (fun _ : Unit => ((X () - 1) ^ 2 : MvPolynomial Unit ℚ))
      fun _ => 1) := by
  rw [Submodule.Quotient.nontrivial_iff, ne_eq, Submodule.span_eq_bot.2 ?_]
  · exact bot_ne_top
  · rintro _ ⟨i, rfl⟩
    ext
    simp

variable {k : Type u} [CommRing k] {σ τ : Type u} [Fintype τ] [DecidableEq τ]
  (f : τ → MvPolynomial σ k) (z : σ → k) (hz : ∀ j, aeval z (f j) = 0)

/-- The fibre map sends the coordinate `y_j` of `Sing(Z)` to the class of `e_j` in `H¹(T_z Z)`.
Catalogue: rt-def-support-cohomology-t-z-1-module-sym. -/
theorem singFiberMap_y (j : τ) :
    singFiberMap f z hz (Ideal.Quotient.mk _ (X (Sum.inr j))) =
      SymmetricAlgebra.ι k (TangentH1 f z) (Submodule.mkQ _ (Pi.single j 1)) := by
  show (aeval (Sum.elim (algebraMap k _ ∘ z) fun j =>
    SymmetricAlgebra.ι k (TangentH1 f z) (Submodule.mkQ _ (Pi.single j 1)))) (X (Sum.inr j)) = _
  simp

/-- Every point of `Spec Sym H¹(T_z Z)` lands over `z`: `x_i - z_i` vanishes there.
Catalogue: rt-def-support-cohomology-t-z-1-module-sym. -/
theorem mem_singFiberInclusion (p : PrimeSpectrum (SymmetricAlgebra k (TangentH1 f z))) (i : σ) :
    Ideal.Quotient.mk _ (X (Sum.inl i) - C (z i)) ∈ (singFiberInclusion f z hz p).asIdeal := by
  show (aeval (Sum.elim (algebraMap k _ ∘ z) fun j =>
    SymmetricAlgebra.ι k (TangentH1 f z) (Submodule.mkQ _ (Pi.single j 1))))
      (X (Sum.inl i) - C (z i)) ∈ p.asIdeal
  simp

/-- The fibre map `𝒪(Sing Z) → Sym H¹(T_z Z)` is onto: `Sing(Z)_z` is a closed subscheme of
`Sing(Z)`.
Catalogue: rt-def-support-cohomology-t-z-1-module-sym. -/
theorem singFiberMap_surjective : Function.Surjective (singFiberMap f z hz) := by
  intro a
  induction a using SymmetricAlgebra.induction with
  | algebraMap r => exact ⟨algebraMap k _ r, AlgHom.commutes _ r⟩
  | ι x =>
    obtain ⟨c, rfl⟩ := Submodule.mkQ_surjective _ x
    refine ⟨Ideal.Quotient.mk _ (∑ j, C (c j) * X (Sum.inr j)), ?_⟩
    rw [map_sum, map_sum]
    conv_rhs => rw [← Finset.univ_sum_single c, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_mul, singFiberMap_y, ← algebraMap_eq, Ideal.Quotient.mk_algebraMap,
      AlgHom.commutes, ← Algebra.smul_def, ← LinearMap.map_smul, ← LinearMap.map_smul,
      ← Pi.single_smul', smul_eq_mul, mul_one]
  | mul a b ha hb =>
    obtain ⟨x, rfl⟩ := ha
    obtain ⟨y, rfl⟩ := hb
    exact ⟨x * y, map_mul _ _ _⟩
  | add a b ha hb =>
    obtain ⟨x, rfl⟩ := ha
    obtain ⟨y, rfl⟩ := hb
    exact ⟨x + y, map_add _ _ _⟩

/-- `Spec Sym H¹(T_z Z) → Sing(Z)` is injective on points.
Catalogue: rt-def-support-cohomology-t-z-1-module-sym. -/
theorem singFiberInclusion_injective : Function.Injective (singFiberInclusion f z hz) :=
  PrimeSpectrum.comap_injective_of_surjective _ (singFiberMap_surjective f z hz)

/-- The support of `H•(M) = 0` is empty.
Catalogue: rt-def-support-cohomology-t-z-1-module-sym. -/
theorem singFiberSupport_of_subsingleton (H : Type u) [AddCommGroup H]
    [Module (SymmetricAlgebra k (TangentH1 f z)) H] [Subsingleton H] :
    singFiberSupport f z hz H = ∅ := by
  rw [singFiberSupport, Module.support_eq_empty, Set.image_empty]

/-- The free module `Sym H¹(T_z Z)` has support the whole fibre `Sing(Z)_z`.
Catalogue: rt-def-support-cohomology-t-z-1-module-sym. -/
theorem singFiberSupport_self :
    singFiberSupport f z hz (SymmetricAlgebra k (TangentH1 f z)) =
      Set.range (singFiberInclusion f z hz) := by
  simp [singFiberSupport, Module.support_of_algebra, Set.image_univ,
    (RingHom.injective_iff_ker_eq_bot (RingHom.id (SymmetricAlgebra k (TangentH1 f z)))).1
      fun _ _ h => h]

end AlgebraicGeometry.QuasiSmooth

namespace Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ} {U : TopologicalSpace.Opens M}

/-- `supp(ω)` is closed in `M`.
Catalogue: rt-def-support-differential-form. -/
theorem isClosed_formSupport (ω : ∀ x : U, TangentSpace I (x : M) [⋀^Fin n]→L[𝕜] 𝕜) :
    IsClosed (formSupport ω) :=
  isClosed_closure

/-- `ω` vanishes at the points of `U` off `supp(ω)`.
Catalogue: rt-def-support-differential-form. -/
theorem eq_zero_of_notMem_formSupport (ω : ∀ x : U, TangentSpace I (x : M) [⋀^Fin n]→L[𝕜] 𝕜)
    (x : U) (hx : (x : M) ∉ formSupport ω) : ω x = 0 := by
  by_contra h
  exact hx (subset_closure ⟨x, h, rfl⟩)

/-- `supp(ω)` is contained in every closed `C ⊆ M` off which `ω` vanishes.
Catalogue: rt-def-support-differential-form. -/
theorem formSupport_subset (ω : ∀ x : U, TangentSpace I (x : M) [⋀^Fin n]→L[𝕜] 𝕜) {C : Set M}
    (hC : IsClosed C) (h : ∀ x : U, (x : M) ∉ C → ω x = 0) : formSupport ω ⊆ C :=
  closure_minimal (by rintro _ ⟨x, hx, rfl⟩; by_contra hxC; exact hx (h x hxC)) hC

/-- `U = (0, ∞) ⊆ ℝ`. -/
def posReals : TopologicalSpace.Opens ℝ := ⟨Set.Ioi 0, isOpen_Ioi⟩

/-- The constant `0`-form `1` on `(0, ∞)`. -/
noncomputable def constOneForm :
    ∀ x : posReals, TangentSpace 𝓘(ℝ, ℝ) (x : ℝ) [⋀^Fin 0]→L[ℝ] ℝ :=
  fun _ => ContinuousAlternatingMap.constOfIsEmpty ℝ _ (Fin 0) 1

/-- The constant function `1` on `(0, ∞)` has support `[0, ∞)` in `ℝ`: the closure is taken in
`ℝ`, so `0 ∈ supp`.
Catalogue: rt-def-support-differential-form. -/
theorem zero_mem_formSupport_constOneForm : (0 : ℝ) ∈ formSupport constOneForm := by
  have hsub : Set.Ioi (0 : ℝ) ⊆ Subtype.val '' {x : posReals | constOneForm x ≠ 0} :=
    fun x hx => ⟨⟨x, hx⟩, fun h => by
      simpa [constOneForm] using DFunLike.congr_fun h ![], rfl⟩
  exact closure_mono hsub (by rw [closure_Ioi]; exact Set.mem_Ici.2 le_rfl)

end Manifold
