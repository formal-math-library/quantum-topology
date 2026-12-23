import Canon.AlgebraicTopology.Quasicategory.DGAlgebra.Sanity
import Canon.DerivedGeometry.DG.FaithfullyFlat
import Canon.DerivedGeometry.DG.Homology
import Canon.Lemmas.ClassicalLanglands.PerfectComplex.QuasiIso
import Canon.Lemmas.DerivedGeometry.DGExamples.DerivationForms
import Canon.Lemmas.DerivedGeometry.DGExamples.FlatPolynomials
import Canon.Lemmas.FurtherTheory.DGExamples.KoszulAlgebra
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra

/-!
# Tests for flat and faithfully flat maps of commutative dg algebras

* `H₀(A)` inside the homology algebra is `zeroHomology A` (`exists_zeroHomology_equiv`).  For the
  polynomials over a ring `P` in a generator of degree one with differential `f` it is `P/(f)`
  (`nonempty_homologyZero_koszulAlgebra`), and for the functions and one-forms of a derivation it
  is the ring of constants (`exists_homologyZero_derivationForms`).
* In degree `0` the base change condition always holds (`isHomologyBaseChange_zero`).
* A quasi-isomorphism is bijective on `H₀` and on every `Hₙ` (`bijective_homologyModuleMap`), so it
  is faithfully flat (`isFaithfullyFlatMap_of_isQuasiIso`).
* Between algebras concentrated in degree `0` the notions are those of commutative algebra
  (`isFlatMap_degreeZero_iff`, `isFaithfullyFlatMap_degreeZero_iff`), so `ℚ → 0` is flat and not
  faithfully flat.
* The unit `ℚ → ℚ[ε]`, `|ε| = 1`, `dε = 0`, is bijective on `H₀` and is not flat
  (`faithfullyFlat_homologyZeroMap_unitOdd`, `not_isFlatMap_unitOdd`): the condition on `H₀` alone
  does not give flatness, nor faithful flatness.
* Over an algebra with homology in degree `0` only, the target of a flat map has no other homology
  either (`isFlatMap_iff_of_subsingleton`).
* A composite of flat maps is flat (`isFlatMap_comp`).  The polynomials over any dg algebra are
  faithfully flat (`isFaithfullyFlatMap_polynomials`), and have more homology in every degree in
  which it has some (`exists_isFaithfullyFlatMap_and_not_surjective`).
-/

namespace CommDGAlgCat.Sanity

universe v u

open CategoryTheory TensorProduct DualNumber TrivSqZeroExt

section BaseChangeAlong

variable {S T M N : Type*} [CommRing S] [CommRing T] {φ : S →+* T} [AddCommGroup M] [Module S M]
  [AddCommGroup N] [Module T N]

/-- A bijective map over a bijective ring map is a base change. -/
theorem isBaseChangeAlong_of_bijective (hφ : Function.Bijective φ) (g : M →ₛₗ[φ] N)
    (hg : Function.Bijective g) : g.IsSemilinearBaseChange := by
  let := φ.toAlgebra
  let := Module.compHom N φ
  have : IsScalarTower S T N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let e : S ≃ₗ[S] T := LinearEquiv.ofBijective (Algebra.linearMap S T) hφ
  let g' : M →ₗ[S] N :=
    { toFun := g, map_add' := map_add g, map_smul' := fun a x => g.map_smulₛₗ a x }
  show Function.Bijective (TensorProduct.lift _)
  refine (?_ : TensorProduct.lift _ = g' ∘ₗ (TensorProduct.lid S M).toLinearMap ∘ₗ
      (LinearEquiv.rTensor M e.symm).toLinearMap) ▸
    hg.comp ((TensorProduct.lid S M).bijective.comp (LinearEquiv.rTensor M e.symm).bijective)
  refine TensorProduct.ext' fun t m => ?_
  obtain ⟨r, rfl⟩ := e.surjective t
  simp [g', e]
  rfl

/-- A base change of nothing is nothing. -/
theorem subsingleton_of_isBaseChangeAlong [Subsingleton M] (g : M →ₛₗ[φ] N)
    (h : g.IsSemilinearBaseChange) : Subsingleton N := by
  let := φ.toAlgebra
  let := Module.compHom N φ
  have : IsScalarTower S T N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  exact (IsBaseChange.equiv h).symm.toEquiv.subsingleton

/-- Between trivial modules every map is a base change. -/
theorem isBaseChangeAlong_of_subsingleton [Subsingleton M] [Subsingleton N] (g : M →ₛₗ[φ] N) :
    g.IsSemilinearBaseChange := by
  let := φ.toAlgebra
  let := Module.compHom N φ
  have : IsScalarTower S T N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun n => ⟨0, Subsingleton.elim _ _⟩⟩

/-- A map that is the ring map itself in disguise is a base change. -/
theorem isBaseChangeAlong_of_ring (eM : S ≃ₗ[S] M) (eN : T ≃ₗ[T] N) (g : M →ₛₗ[φ] N)
    (h : ∀ r, g (eM r) = eN (φ r)) : g.IsSemilinearBaseChange := by
  let := φ.toAlgebra
  let := Module.compHom N φ
  have : IsScalarTower S T N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  exact (IsBaseChange.iff_of_equiv_comm eM eN (LinearMap.ext h)).1 (IsBaseChange.linearMap S T)

end BaseChangeAlong

variable {R : Type u} [CommRing R] {A B : CommDGAlgCat.{v} R}

/-- `H₀(A)` as the module of degree `0` over itself. -/
noncomputable def zeroEquiv (A : CommDGAlgCat.{v} R) :
    A.homologyZero ≃ₗ[A.homologyZero] A.homologyModule 0 where
  toFun x := ⟨x.1, x.2⟩
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- In degree `0` the homology of the target is always the base change. -/
theorem isHomologyBaseChange_zero (f : A ⟶ B) : (homologyModuleMap f 0).IsSemilinearBaseChange :=
  isBaseChangeAlong_of_ring (zeroEquiv A) (zeroEquiv B) _ fun _ => rfl

/-- A boundary of degree `n` is the differential of an element of degree `n + 1`. -/
theorem mem_boundaries_iff {n : ℤ} {x : A.obj.carrier} (hx : x ∈ A.obj.deg n) :
    x ∈ A.obj.boundaries ↔ ∃ y ∈ A.obj.deg (n + 1), A.obj.d y = x := by
  refine ⟨fun h => ?_, fun ⟨y, hy, e⟩ => Submodule.mem_iSup_of_mem (n + 1) ⟨y, hy, e⟩⟩
  obtain ⟨f, hf, hsum⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1 h
  choose y hy hd using hf
  refine ⟨DirectSum.decompose A.obj.deg (f.sum fun n _ => y n) (n + 1), SetLike.coe_mem _, ?_⟩
  have hp : ∀ z : A.obj.carrier, A.obj.d (DirectSum.decompose A.obj.deg z (n + 1)) =
      DirectSum.decompose A.obj.deg (A.obj.d z) n := fun z => by
    induction z using DirectSum.Decomposition.inductionOn A.obj.deg with
    | zero => simp
    | @homogeneous m z =>
      obtain rfl | hm := eq_or_ne m (n + 1)
      · rw [DirectSum.decompose_of_mem_same A.obj.deg z.2,
          DirectSum.decompose_of_mem_same A.obj.deg (by simpa using A.obj.d_mem z.2)]
      · rw [DirectSum.decompose_of_mem_ne A.obj.deg z.2 hm, map_zero,
          DirectSum.decompose_of_mem_ne A.obj.deg (A.obj.d_mem z.2) (by omega)]
    | add a b ha hb => simp [ha, hb]
  rw [hp, map_finsuppSum]
  exact (congrArg (fun z => ((DirectSum.decompose A.obj.deg z n : A.obj.deg n) : A.obj.carrier))
    ((Finset.sum_congr rfl fun n _ => hd n).trans hsum)).trans
      (DirectSum.decompose_of_mem_same A.obj.deg hx)

/-- `H₀(A)` inside the homology algebra is the algebra of cycles of degree `0` modulo boundaries. -/
theorem exists_zeroHomology_equiv (A : CommDGAlgCat.{v} R) :
    ∃ e : A.zeroHomology ≃ₐ[R] A.homologyZero, ∀ x : zeroCycles A,
      (e (A.toZeroHomology x)).1 = RingCon.mkₐ R A.obj.homologyIdeal.ringCon
        ⟨x.1, Submodule.mem_iSup_of_mem 0 ⟨x.2.1, x.2.2⟩⟩ := by
  let ι : zeroCycles A →ₐ[R] A.obj.cycles :=
    (zeroCycles A).val.codRestrict A.obj.cycles
      fun x => Submodule.mem_iSup_of_mem 0 ⟨x.2.1, x.2.2⟩
  let g : zeroCycles A →ₐ[R] A.homologyZero :=
    ((RingCon.mkₐ R A.obj.homologyIdeal.ringCon).comp ι).codRestrict A.homologyZero
      fun x => ⟨ι x, x.2.1, rfl⟩
  have hker : ∀ x : zeroCycles A, g x = 0 ↔ x ∈ zeroBoundaries A := fun x => by
    rw [← Subtype.coe_inj]
    refine Iff.trans (Iff.trans (Iff.of_eq rfl) (RingCon.eq _ (a := ι x) (b := 0))) ?_
    change x.1 - 0 ∈ A.obj.boundaries ↔ _
    rw [sub_zero]
    exact mem_boundaries_iff x.2.1
  let g' : A.zeroHomology →ₐ[R] A.homologyZero :=
    Ideal.Quotient.liftₐ (zeroBoundaries A) g fun x hx => (hker x).2 hx
  refine ⟨AlgEquiv.ofBijective g' ⟨(injective_iff_map_eq_zero g').2 fun z hz => ?_, ?_⟩,
    fun x => rfl⟩
  · obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact Ideal.Quotient.eq_zero_iff_mem.2 ((hker x).1 hz)
  · rintro ⟨z, w, hw, rfl⟩
    have hd : A.obj.d w.1 = 0 :=
      LinearMap.mem_ker.1
        ((iSup_le fun n => inf_le_right :
          (⨆ n, A.obj.deg n ⊓ LinearMap.ker A.obj.d) ≤ LinearMap.ker A.obj.d) w.2)
    exact ⟨A.toZeroHomology ⟨w.1, hw, hd⟩, Subtype.ext rfl⟩

/-- A map that is bijective on homology in every degree is faithfully flat. -/
theorem isFaithfullyFlatMap_of_bijective (f : A ⟶ B)
    (h : ∀ n, Function.Bijective (homologyModuleMap f n)) : IsFaithfullyFlatMap f := by
  have h₀ : Function.Bijective (homologyZeroMap f) :=
    ((zeroEquiv B).symm.bijective.comp (h 0)).comp (zeroEquiv A).bijective
  exact ⟨.of_bijective h₀, fun n => isBaseChangeAlong_of_bijective h₀ _ (h n)⟩

/-- The differential of the underlying complex, on elements. -/
theorem coe_toChainComplex_d (A : DGAlgCat.{v} R) {i j : ℤ} (h : j + 1 = i) (x : A.deg i) :
    ((A.toChainComplex.d i j).hom x : A.deg j).1 = A.d x.1 := by
  subst h
  simp only [DGAlgCat.toChainComplex, ChainComplex.of_d]
  rfl

/-- A quasi-isomorphism is bijective on homology in every degree. -/
theorem bijective_homologyModuleMap {f : A ⟶ B} (h : DGAlgCat.IsQuasiIso f.hom) (n : ℤ) :
    Function.Bijective (homologyModuleMap f n) := by
  obtain ⟨hs, hi⟩ := (HomologicalComplex.moduleCat_quasiIsoAt_iff (DGAlgCat.Hom.toChainMap f.hom)
    (n + 1) n (n - 1) (ChainComplex.prev ℤ n) (ChainComplex.next ℤ n)).1 (h.quasiIsoAt n)
  have hc : ∀ {C : CommDGAlgCat.{v} R} (x : C.homologyModule n), ∃ z : C.obj.cycles,
      z.1 ∈ C.obj.deg n ∧ C.obj.d z.1 = 0 ∧ RingCon.mkₐ R _ z = x.1 := fun ⟨_, z, hz, e⟩ =>
    ⟨z, hz, LinearMap.mem_ker.1 ((iSup_le fun n => inf_le_right :
      (⨆ n, _ ⊓ LinearMap.ker _) ≤ LinearMap.ker _) z.2), e⟩
  have h0 : ∀ {C : CommDGAlgCat.{v} R} {z : C.obj.cycles}, z.1 ∈ C.obj.deg n →
      (RingCon.mkₐ R C.obj.homologyIdeal.ringCon z = 0 ↔
        ∃ y ∈ C.obj.deg (n + 1), C.obj.d y = z.1) := fun {C z} hz => by
    rw [← mem_boundaries_iff hz]
    refine Iff.trans (RingCon.eq _ (a := z) (b := 0)) ?_
    change z.1 - 0 ∈ C.obj.boundaries ↔ _
    rw [sub_zero]
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun y => ?_⟩
  · obtain ⟨z, hz, hdz, e⟩ := hc x
    have hx' : DGAlgCat.homologyMap f.hom x.1 = 0 := congrArg Subtype.val hx
    rw [← e] at hx'
    obtain ⟨w, hw, hdw⟩ := (h0 (f.hom.map_mem hz)).1 hx'
    obtain ⟨y, hy⟩ := hi (⟨z.1, hz⟩ : A.obj.deg n) (⟨w, hw⟩ : B.obj.deg (n + 1))
      (Subtype.ext ((coe_toChainComplex_d A.obj (sub_add_cancel n 1) _).trans hdz))
      (Subtype.ext (hdw.symm.trans (coe_toChainComplex_d B.obj rfl ⟨w, hw⟩).symm))
    refine Subtype.ext (e.symm.trans ((h0 hz).2 ⟨(show A.obj.deg (n + 1) from y).1,
      (show A.obj.deg (n + 1) from y).2, ?_⟩))
    exact (coe_toChainComplex_d A.obj rfl _).symm.trans (congrArg Subtype.val hy).symm
  · obtain ⟨z, hz, hdz, e⟩ := hc y
    obtain ⟨x, w, hx, hxw⟩ := hs (⟨z.1, hz⟩ : B.obj.deg n)
      (Subtype.ext ((coe_toChainComplex_d B.obj (sub_add_cancel n 1) _).trans hdz))
    have hdx : A.obj.d (show A.obj.deg n from x).1 = 0 :=
      (coe_toChainComplex_d A.obj (sub_add_cancel n 1) _).symm.trans (congrArg Subtype.val hx)
    let x' : A.obj.cycles := ⟨(show A.obj.deg n from x).1,
      Submodule.mem_iSup_of_mem n ⟨(show A.obj.deg n from x).2, hdx⟩⟩
    refine ⟨⟨RingCon.mkₐ R _ x', x', (show A.obj.deg n from x).2, rfl⟩, Subtype.ext ?_⟩
    refine Eq.trans ?_ e
    refine (RingCon.eq _).2 ?_
    have hz' : z.1 = f.hom.toAlgHom x'.1 + B.obj.d (show B.obj.deg (n + 1) from w).1 :=
      (congrArg Subtype.val hxw).trans (congrArg (_ + ·) (coe_toChainComplex_d B.obj rfl _))
    show f.hom.toAlgHom x'.1 - z.1 ∈ B.obj.boundaries
    rw [hz', sub_add_cancel_left]
    exact neg_mem (Submodule.mem_iSup_of_mem (n + 1) ⟨_, (show B.obj.deg (n + 1) from w).2, rfl⟩)

/-- A quasi-isomorphism is faithfully flat. -/
theorem isFaithfullyFlatMap_of_isQuasiIso {f : A ⟶ B} (h : DGAlgCat.IsQuasiIso f.hom) :
    IsFaithfullyFlatMap f :=
  isFaithfullyFlatMap_of_bijective f (bijective_homologyModuleMap h)

/-- With a generator `ε` of degree one and `dε = f`, an algebra `P` has `H₀ = P/(f)`. -/
theorem nonempty_homologyZero_koszulAlgebra {P : Type v} [CommRing P] [Algebra R P] (f : P) :
    Nonempty ((P ⧸ Ideal.span {f}) ≃ₐ[R] (FurtherTheory.koszulAlgebra R f).homologyZero) :=
  ⟨(FurtherTheory.KoszulAlgebra.zeroHomologyEquiv R f).trans (exists_zeroHomology_equiv _).choose⟩

open DerivedGeometry.DGExamples in
/-- With `d p = D p ε` for a derivation `D` of `P`, where `ε` has degree `-1`, the ring `H₀` is that
of the constants of `D`. -/
theorem exists_homologyZero_derivationForms {P : Type v} [CommRing P] [Algebra R P]
    (D : Derivation R P P) :
    ∃ e : (derivationForms D).homologyZero →ₐ[R] P, Function.Injective e ∧
      ∀ p, p ∈ e.range ↔ D p = 0 := by
  obtain ⟨e, he, h⟩ := exists_zeroHomology_derivationForms D
  obtain ⟨e', -⟩ := exists_zeroHomology_equiv (derivationForms D)
  refine ⟨e.comp e'.symm.toAlgHom, he.comp e'.symm.injective, fun p => Iff.trans ?_ (h p)⟩
  exact ⟨fun ⟨x, hx⟩ => ⟨e'.symm x, hx⟩, fun ⟨x, hx⟩ =>
    ⟨e' x, (congrArg e (e'.symm_apply_apply x)).trans hx⟩⟩

/-- The identity is faithfully flat. -/
theorem isFaithfullyFlatMap_id : IsFaithfullyFlatMap (𝟙 A) := by
  refine isFaithfullyFlatMap_of_bijective _ fun n => ?_
  suffices h : ∀ x, homologyModuleMap (𝟙 A) n x = x by
    rw [show ⇑(homologyModuleMap (𝟙 A) n) = _root_.id from funext h]
    exact Function.bijective_id
  exact fun x => Subtype.ext (congrArg (fun φ => φ x.1) (DGAlgCat.Sanity.homologyMap_id A.obj))

/-- A faithfully flat map is flat. -/
theorem IsFaithfullyFlatMap.isFlatMap {f : A ⟶ B} (h : IsFaithfullyFlatMap f) : IsFlatMap f :=
  ⟨h.1.flat, h.2⟩

section DegreeZero

variable {P Q : Type v} [CommRing P] [Algebra R P] [CommRing Q] [Algebra R Q]

variable (R P) in
/-- A commutative algebra as a commutative dg algebra in degree `0`. -/
noncomputable def degreeZero : CommDGAlgCat.{v} R :=
  ⟨DGAlgCat.Sanity.ofAlgebra R P,
    (DGAlgCat.Sanity.isGradedCommutative_ofAlgebra_iff R P).2 mul_comm⟩

/-- An algebra map as a map of dg algebras in degree `0`. -/
noncomputable def degreeZeroMap (g : P →ₐ[R] Q) : degreeZero R P ⟶ degreeZero R Q :=
  ObjectProperty.homMk ((DGAlgCat.Sanity.bijective_toAlgHom_ofAlgebra R P Q).2 g).choose

theorem degreeZeroMap_apply (g : P →ₐ[R] Q) : (degreeZeroMap g).hom.toAlgHom = g :=
  ((DGAlgCat.Sanity.bijective_toAlgHom_ofAlgebra R P Q).2 g).choose_spec

theorem mem_cycles_degreeZero (x : P) : x ∈ (DGAlgCat.Sanity.ofAlgebra R P).cycles :=
  Submodule.mem_iSup_of_mem (0 : ℤ)
    (Submodule.mem_inf.2 ⟨by simp [DGAlgCat.Sanity.degZero], by simp⟩)

variable (R P) in
/-- The class of an element in the homology of the algebra in degree `0`. -/
noncomputable def classAlg : P →ₐ[R] (degreeZero R P).obj.homology :=
  (RingCon.mkₐ R (DGAlgCat.Sanity.ofAlgebra R P).homologyIdeal.ringCon).comp
    ((AlgHom.id R P).codRestrict (DGAlgCat.Sanity.ofAlgebra R P).cycles mem_cycles_degreeZero)

theorem classAlg_mem (x : P) : classAlg R P x ∈ (degreeZero R P).homologyZero :=
  ⟨⟨x, mem_cycles_degreeZero x⟩,
    show x ∈ DGAlgCat.Sanity.degZero R P 0 by simp [DGAlgCat.Sanity.degZero], rfl⟩

variable (R P) in
/-- The class of an element in `H₀` of the algebra in degree `0`. -/
noncomputable def classMap : P →+* (degreeZero R P).homologyZero :=
  RingHom.codRestrict (classAlg R P).toRingHom _ classAlg_mem

theorem classMap_val (x : P) : (classMap R P x).1 = classAlg R P x :=
  rfl

theorem bijective_classMap : Function.Bijective (classMap R P) := by
  refine ⟨fun x y h => ?_, fun z => ?_⟩
  · have h₁ : classAlg R P x = classAlg R P y := congrArg Subtype.val h
    have h' := (RingCon.eq _).1 h₁
    change x - y ∈ (DGAlgCat.Sanity.ofAlgebra R P).boundaries at h'
    have hB : (DGAlgCat.Sanity.ofAlgebra R P).boundaries = ⊥ :=
      iSup_eq_bot.2 fun n => eq_bot_iff.2 fun y hy => by
        obtain ⟨z, -, rfl⟩ := hy
        simp
    rw [hB, Submodule.mem_bot] at h'
    exact sub_eq_zero.1 h'
  · obtain ⟨w, hw⟩ := RingCon.mk'_surjective _ z.1
    refine ⟨(w.1 : P), Subtype.ext ?_⟩
    refine (classMap_val (R := R) (P := P) w.1).trans (Eq.trans ?_ hw)
    exact congrArg (RingCon.mkₐ R (DGAlgCat.Sanity.ofAlgebra R P).homologyIdeal.ringCon)
      (Subtype.ext rfl : (_ : (DGAlgCat.Sanity.ofAlgebra R P).cycles) = w)

theorem homologyZeroMap_comp_classMap (g : P →ₐ[R] Q) (x : P) :
    homologyZeroMap (degreeZeroMap g) (classMap R P x) = classMap R Q (g x) := by
  refine Subtype.ext ?_
  show DGAlgCat.homologyMap (degreeZeroMap g).hom (classAlg R P x) = classAlg R Q (g x)
  refine congrArg (RingCon.mkₐ R (DGAlgCat.Sanity.ofAlgebra R Q).homologyIdeal.ringCon)
    (Subtype.ext ?_ :
      (_ : (DGAlgCat.Sanity.ofAlgebra R Q).cycles) = _)
  exact congrArg (fun φ => φ x) (degreeZeroMap_apply g)

theorem flat_iff_aux {P₀ Q₀ : Type v} [CommRing P₀] [CommRing Q₀] {Φ : P₀ →+* Q₀}
    {p : P →+* P₀} {q : Q →+* Q₀} (hp : Function.Bijective p) (hq : Function.Bijective q)
    (g : P →+* Q) (h : ∀ x, Φ (p x) = q (g x)) :
    (Φ.Flat ↔ g.Flat) ∧ (Φ.FaithfullyFlat ↔ g.FaithfullyFlat) := by
  let ep := RingEquiv.ofBijective p hp
  let eq := RingEquiv.ofBijective q hq
  have h₁ : g = (eq.symm.toRingHom.comp Φ).comp ep.toRingHom := by
    ext x
    exact (eq.symm_apply_apply (g x)).symm.trans (congrArg eq.symm (h x).symm)
  have h₂ : Φ = (eq.toRingHom.comp g).comp ep.symm.toRingHom := by
    ext y
    obtain ⟨x, rfl⟩ := ep.surjective y
    exact (h x).trans (congrArg (fun z => eq (g z)) (ep.symm_apply_apply x).symm)
  refine ⟨⟨fun hf => ?_, fun hf => ?_⟩, ⟨fun hf => ?_, fun hf => ?_⟩⟩
  · exact h₁ ▸ RingHom.Flat.respectsIso.2 _ ep (RingHom.Flat.respectsIso.1 _ eq.symm hf)
  · exact h₂ ▸ RingHom.Flat.respectsIso.2 _ ep.symm (RingHom.Flat.respectsIso.1 _ eq hf)
  · exact h₁ ▸ RingHom.FaithfullyFlat.respectsIso.2 _ ep
      (RingHom.FaithfullyFlat.respectsIso.1 _ eq.symm hf)
  · exact h₂ ▸ RingHom.FaithfullyFlat.respectsIso.2 _ ep.symm
      (RingHom.FaithfullyFlat.respectsIso.1 _ eq hf)

theorem subsingleton_homologyModule_degreeZero {n : ℤ} (hn : n ≠ 0) :
    Subsingleton ((degreeZero R P).homologyModule n) :=
  ⟨fun a b => Subtype.ext
    (((Submodule.mem_bot R).1
      ((DGAlgCat.Sanity.homologyDeg_ofAlgebra_of_ne_zero R P hn).le a.2)).trans
      ((Submodule.mem_bot R).1
        ((DGAlgCat.Sanity.homologyDeg_ofAlgebra_of_ne_zero R P hn).le b.2)).symm)⟩

theorem isHomologyBaseChange_degreeZero (g : P →ₐ[R] Q) :
    IsHomologyBaseChange (degreeZeroMap g) := by
  intro n
  obtain rfl | hn := eq_or_ne n 0
  · exact isHomologyBaseChange_zero _
  · have := subsingleton_homologyModule_degreeZero (R := R) (P := P) hn
    have := subsingleton_homologyModule_degreeZero (R := R) (P := Q) hn
    exact isBaseChangeAlong_of_subsingleton _

/-- Between algebras in degree `0`, flatness is flatness of the algebra map. -/
theorem isFlatMap_degreeZero_iff (g : P →ₐ[R] Q) :
    IsFlatMap (degreeZeroMap g) ↔ g.toRingHom.Flat := by
  have e := flat_iff_aux (P₀ := (degreeZero R P).homologyZero)
    (Q₀ := (degreeZero R Q).homologyZero) (Φ := homologyZeroMap (degreeZeroMap g))
    (p := classMap R P) (q := classMap R Q) bijective_classMap bijective_classMap g.toRingHom
    fun x => homologyZeroMap_comp_classMap g x
  rw [IsFlatMap, and_iff_left (isHomologyBaseChange_degreeZero g)]
  exact e.1

/-- Between algebras in degree `0`, faithful flatness is that of the algebra map. -/
theorem isFaithfullyFlatMap_degreeZero_iff (g : P →ₐ[R] Q) :
    IsFaithfullyFlatMap (degreeZeroMap g) ↔ g.toRingHom.FaithfullyFlat := by
  have e := flat_iff_aux (P₀ := (degreeZero R P).homologyZero)
    (Q₀ := (degreeZero R Q).homologyZero) (Φ := homologyZeroMap (degreeZeroMap g))
    (p := classMap R P) (q := classMap R Q) bijective_classMap bijective_classMap g.toRingHom
    fun x => homologyZeroMap_comp_classMap g x
  rw [IsFaithfullyFlatMap, and_iff_left (isHomologyBaseChange_degreeZero g)]
  exact e.2

/-- `ℚ → 0` is flat and is not faithfully flat. -/
theorem isFlatMap_toZero_and_not_isFaithfullyFlatMap :
    IsFlatMap (degreeZeroMap (Algebra.ofId ℚ PUnit.{1})) ∧
      ¬ IsFaithfullyFlatMap (degreeZeroMap (Algebra.ofId ℚ PUnit.{1})) := by
  constructor
  · rw [isFlatMap_degreeZero_iff]
    show (algebraMap ℚ PUnit.{1}).Flat
    rw [RingHom.flat_algebraMap_iff]
    infer_instance
  · rw [isFaithfullyFlatMap_degreeZero_iff]
    exact fun h => zero_ne_one (h.injective (Subsingleton.elim _ _) : (0 : ℚ) = 1)

/-- Flat maps need not be faithfully flat. -/
theorem exists_isFlatMap_and_not_isFaithfullyFlatMap :
    ∃ (A B : CommDGAlgCat.{0} ℚ) (f : A ⟶ B), IsFlatMap f ∧ ¬ IsFaithfullyFlatMap f :=
  ⟨_, _, _, isFlatMap_toZero_and_not_isFaithfullyFlatMap⟩

end DegreeZero

section OddClass

open DGAlgCat.Sanity

/-- The dual numbers with `|ε| = 1` and zero differential. -/
noncomputable def odd : CommDGAlgCat.{0} ℚ :=
  ⟨{ carrier := DualNumber ℚ
     deg := dualDeg
     gradedAlgebra := { (inferInstance : SetLike.GradedMonoid dualDeg) with
       toDecomposition := isInternal_dualDeg.chooseDecomposition }
     d := 0
     d_mem := fun _ => zero_mem _
     d_d := fun _ => rfl
     d_mul := fun _ _ => by simp }, by
    intro m n x y hx hy
    rcases mem_dualDeg hx with ⟨rfl, r, rfl⟩ | ⟨rfl, r, rfl⟩ | rfl
    · simp [Int.negOnePow_zero, mul_comm]
    · rcases mem_dualDeg hy with ⟨rfl, s, rfl⟩ | ⟨rfl, s, rfl⟩ | rfl
      · simp [Int.negOnePow_zero, mul_comm]
      · simp [eps_mul_eps]
      · simp
    · simp⟩

/-- The unit of `odd`, as a map of dg algebras. -/
noncomputable def unitOddHom : DGAlgCat.Hom (DGAlgCat.Sanity.ofAlgebra ℚ ℚ) odd.obj :=
  { toAlgHom := unitDual.toAlgHom
    map_mem := unitDual.map_mem
    map_d := fun _ => map_zero unitDual.toAlgHom }

/-- The unit of `odd`. -/
noncomputable def unitOdd : degreeZero ℚ ℚ ⟶ odd :=
  ObjectProperty.homMk unitOddHom

/-- The class of `ε` is not zero and has degree `1`. -/
theorem nontrivial_homologyModule_odd : Nontrivial (odd.homologyModule 1) := by
  have hz : (ε : DualNumber ℚ) ∈ odd.obj.cycles :=
    Submodule.mem_iSup_of_mem 1 ⟨eps_mem_dualDeg, rfl⟩
  refine ⟨⟨⟨RingCon.mkₐ ℚ _ ⟨ε, hz⟩, ⟨⟨ε, hz⟩, eps_mem_dualDeg, rfl⟩⟩, 0, fun h => ?_⟩⟩
  have h' := (RingCon.eq _).1 ((congrArg Subtype.val h).trans (map_zero (RingCon.mkₐ ℚ _)).symm)
  change (ε : DualNumber ℚ) - 0 ∈ odd.obj.boundaries at h'
  have hB : odd.obj.boundaries = ⊥ :=
    iSup_eq_bot.2 fun n => eq_bot_iff.2 fun y hy => by
      obtain ⟨z, -, rfl⟩ := hy
      exact zero_mem _
  rw [hB] at h'
  have h'' : (ε : DualNumber ℚ) - 0 = 0 := (Submodule.mem_bot ℚ).1 h'
  simpa using congrArg TrivSqZeroExt.snd h''

/-- The unit `ℚ → ℚ[ε]`, `|ε| = 1`, `dε = 0`, is not flat: `H₁` is not the base change of
`H₁(ℚ) = 0`. -/
theorem not_isFlatMap_unitOdd : ¬ IsFlatMap unitOdd := by
  intro h
  have := subsingleton_homologyModule_degreeZero (R := ℚ) (P := ℚ) one_ne_zero
  have := subsingleton_of_isBaseChangeAlong _ (h.2 1)
  have := nontrivial_homologyModule_odd
  exact false_of_nontrivial_of_subsingleton (odd.homologyModule 1)

/-- The unit `ℚ → ℚ[ε]` is bijective, so faithfully flat, on `H₀`. -/
theorem faithfullyFlat_homologyZeroMap_unitOdd : (homologyZeroMap unitOdd).FaithfullyFlat := by
  let ψ : ℚ →+* odd.homologyZero := (homologyZeroMap unitOdd).comp (classMap ℚ ℚ)
  have : Nontrivial odd.homologyZero := ⟨⟨1, 0, fun h => by
    have h' := (RingCon.eq _).1 (congrArg Subtype.val h :
      (RingCon.mkₐ ℚ odd.obj.homologyIdeal.ringCon) 1 = (RingCon.mkₐ ℚ _) 0)
    change (1 : DualNumber ℚ) - 0 ∈ odd.obj.boundaries at h'
    rw [show odd.obj.boundaries = ⊥ from iSup_eq_bot.2 fun n => eq_bot_iff.2 fun y hy => by
      obtain ⟨z, -, rfl⟩ := hy
      exact zero_mem _] at h'
    have h'' : (1 : DualNumber ℚ) - 0 = 0 := (Submodule.mem_bot ℚ).1 h'
    exact one_ne_zero ((sub_zero (1 : DualNumber ℚ)).symm.trans h'')⟩⟩
  have hψ : Function.Bijective ψ := by
    refine ⟨ψ.injective, ?_⟩
    rintro ⟨z, w, hw, rfl⟩
    rcases mem_dualDeg (n := 0) hw with ⟨-, r, hr⟩ | ⟨h₀, -⟩ | h₀
    · refine ⟨r, Subtype.ext (congrArg (RingCon.mkₐ ℚ _) (Subtype.ext ?_ :
        (_ : odd.obj.cycles) = _))⟩
      exact (Algebra.algebraMap_eq_smul_one r).trans hr
    · exact absurd h₀ zero_ne_one
    · refine ⟨0, (map_zero ψ).trans (Subtype.ext ?_)⟩
      exact (map_zero (RingCon.mkₐ ℚ odd.obj.homologyIdeal.ringCon)).symm.trans
        (congrArg _ (Subtype.ext h₀.symm))
  exact .of_bijective ((Function.Bijective.of_comp_iff _ bijective_classMap).1 hψ)

/-- Faithful flatness on `H₀` does not give flatness or faithful flatness: the higher homology
must be the base change. -/
theorem exists_faithfullyFlat_homologyZeroMap_and_not_isFlatMap :
    ∃ (A B : CommDGAlgCat.{0} ℚ) (f : A ⟶ B), (homologyZeroMap f).FaithfullyFlat ∧
      ¬ IsFlatMap f ∧ ¬ IsFaithfullyFlatMap f :=
  ⟨_, _, unitOdd, faithfullyFlat_homologyZeroMap_unitOdd, not_isFlatMap_unitOdd,
    fun h => not_isFlatMap_unitOdd ⟨h.1.flat, h.2⟩⟩

end OddClass

/-- Over an algebra with homology in degree `0` only, the flat maps are those into such algebras
which are flat on `H₀`. -/
theorem isFlatMap_iff_of_subsingleton (f : A ⟶ B)
    (hA : ∀ n, n ≠ 0 → Subsingleton (A.homologyModule n)) :
    IsFlatMap f ↔
      (homologyZeroMap f).Flat ∧ ∀ n, n ≠ 0 → Subsingleton (B.homologyModule n) := by
  refine ⟨fun h => ⟨h.1, fun n hn => ?_⟩, fun h => ⟨h.1, fun n => ?_⟩⟩
  · have := hA n hn
    exact subsingleton_of_isBaseChangeAlong _ (h.2 n)
  · obtain rfl | hn := eq_or_ne n 0
    · exact isHomologyBaseChange_zero f
    · have := hA n hn
      have := h.2 n hn
      exact isBaseChangeAlong_of_subsingleton _

/-- A composite of flat maps is flat. -/
theorem isFlatMap_comp {A B C : CommDGAlgCat.{u} R} {f : A ⟶ B} {g : B ⟶ C} (hf : IsFlatMap f)
    (hg : IsFlatMap g) : IsFlatMap (f ≫ g) :=
  hf.comp hg

/-- The polynomials over a commutative dg algebra, in variables of degree zero, are faithfully flat
over it. -/
theorem isFaithfullyFlatMap_polynomials (A : CommDGAlgCat.{u} R) (σ : Type) :
    IsFaithfullyFlatMap (toAdjoinVariables A σ) :=
  isFaithfullyFlatMap_toAdjoinVariables A σ

/-- A faithfully flat map need not be bijective on the homology of positive degree: the polynomials
over `ℚ[ε]`, `|ε| = 1`, have the new classes `xⁿ ε`. -/
theorem exists_isFaithfullyFlatMap_and_not_surjective :
    ∃ (A B : CommDGAlgCat.{0} ℚ) (f : A ⟶ B), IsFaithfullyFlatMap f ∧
      ¬ Function.Surjective (homologyModuleMap f 1) :=
  have := nontrivial_homologyModule_odd
  ⟨_, _, _, isFaithfullyFlatMap_toAdjoinVariables odd Unit,
    not_surjective_homologyModuleMap_toAdjoinVariables 1⟩

end CommDGAlgCat.Sanity
