import Canon.DerivedGeometry.Etale.Sanity
import Canon.DerivedGeometry.UnderAlgebras.Sanity
import Canon.Lemmas.DerivedGeometry.EtaleAlgebras
import Canon.Lemmas.DerivedGeometry.EtaleLift.AnimatedLift
import Canon.Lemmas.DerivedGeometry.EtaleLift.UnderPiZero
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.DiscretePiZero
import Canon.Lemmas.InfinityCat.CoCartesianSliceEquivalence
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.Equivalence
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.CategoryTheory.FintypeCat
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.RingTheory.Etale.Finite
import Mathlib.RingTheory.Smooth.Fiber

/-!
# Tests of étale algebras over an animated algebra

* The étale algebras over a ring are Mathlib's: the finitely presented flat algebras `B` whose
  multiplication map `B ⊗ B → B` is the projection onto a factor; it is the localisation at an
  idempotent, and the differentials vanish.
* Localisations at an element are étale algebras, base change preserves étale algebras, and every
  map between two of them is étale.
* Over a separably closed field étale algebras are dual to finite sets, and the complex numbers are
  an étale algebra over the real numbers with two endomorphisms.
* None of the three conditions can be left out: the rationals over the integers are not finitely
  presented, the field with two elements is not flat, and polynomials have differentials.
* Over a discrete animated algebra every localisation at one element is an étale algebra, the
  zero algebra among them, and adjoining a variable is not.
* An algebra with the same `π₀` as its base need not be étale.
* The étale algebras form a full subcategory, and `π₀` on them is `π₀` on all algebras.
* Over a ring that contains the rational numbers `π₀` is an equivalence from the étale algebras over
  any animated algebra `A` to those over `π₀ A`; so `A` has a localisation at every element of
  `π₀ A`.
-/

noncomputable section

namespace DerivedGeometry.EtaleAlgebrasSanity

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
open scoped TensorProduct
open animatedAlgebras UnderAlgebrasSanity EtaleSanity

/-- The definition of the source: an étale algebra is a finitely presented flat algebra `B` whose
multiplication map `B ⊗ B → B` is the projection onto a factor. -/
theorem isEtaleAlgebra_iff (R B : Type u) [CommRing R] [CommRing B] [Algebra R B] :
    isEtaleAlgebra R (CommAlgCat.of R B) ↔ Algebra.FinitePresentation R B ∧ Module.Flat R B ∧
      ∃ (S : Type u) (_ : CommRing S) (q : B ⊗[R] B →+* S), Function.Bijective
        ((Algebra.TensorProduct.lmul' R : B ⊗[R] B →ₐ[R] B).toRingHom.prod q) :=
  EtaleAlgebras.isEtaleAlgebra_iff R (CommAlgCat.of R B)

/-- The étale algebras over a ring are those of Mathlib. -/
theorem isEtaleAlgebra_eq (R : Type u) [CommRing R] : isEtaleAlgebra R = CommAlgCat.etale R := rfl

/-- The category of étale algebras is the full subcategory on those of Mathlib. -/
theorem etaleAlgebraCat_eq (R : Type u) [CommRing R] :
    etaleAlgebraCat R = (CommAlgCat.etale.{u} R).FullSubcategory := rfl

/-- There is an étale algebra over every ring; over the zero ring it is the zero algebra. -/
theorem nonempty_etaleAlgebraCat (R : Type u) [CommRing R] : Nonempty (etaleAlgebraCat R) :=
  ⟨⟨CommAlgCat.of R R, inferInstance⟩⟩

section

variable {R : Type u} [CommRing R] (B : etaleAlgebraCat R)

/-- For an étale algebra `B` the map `B ⊗ B → B` is the localisation at an idempotent: its kernel
is what the idempotent annihilates. -/
theorem exists_isIdempotentElem :
    ∃ e : B.obj ⊗[R] B.obj, IsIdempotentElem e ∧
      ∀ x, Algebra.TensorProduct.lmul' R x = 0 ↔ x * e = 0 := by
  have : Algebra.Etale R B.obj := B.property
  obtain ⟨t, ht, h₁⟩ := (Algebra.FormallyUnramified.iff_exists_tensorProduct (R := R)
    (S := B.obj)).1 inferInstance
  have key (x : B.obj ⊗[R] B.obj) : x * t = Algebra.TensorProduct.lmul' R x ⊗ₜ 1 * t := by
    induction x with
    | zero => simp
    | add x y hx hy => rw [add_mul, hx, hy, map_add, TensorProduct.add_tmul, add_mul]
    | tmul a b =>
      have hb := ht b
      rw [sub_mul, sub_eq_zero] at hb
      calc a ⊗ₜ b * t = a ⊗ₜ 1 * (1 ⊗ₜ b * t) := by rw [← mul_assoc]; simp
        _ = _ := by rw [hb, ← mul_assoc]; simp
  refine ⟨t, ?_, fun x => ⟨fun h => ?_, fun h => ?_⟩⟩
  · rw [IsIdempotentElem, key, h₁]
    exact one_mul t
  · rw [key, h, TensorProduct.zero_tmul, zero_mul]
  · simpa [h₁] using congrArg (Algebra.TensorProduct.lmul' R) h

/-- The differentials of an étale algebra vanish. -/
theorem subsingleton_kaehlerDifferential : Subsingleton Ω[B.obj⁄R] :=
  EtaleAlgebras.subsingleton_kaehlerDifferential B.property

/-- The base change of an étale algebra is an étale algebra. -/
theorem isEtaleAlgebra_baseChange (S : Type u) [CommRing S] [Algebra R S] :
    isEtaleAlgebra S (CommAlgCat.of S (S ⊗[R] B.obj)) :=
  EtaleAlgebras.baseChange B.property S

/-- Every map between étale algebras is étale. -/
theorem etale_hom {B C : etaleAlgebraCat R} (f : B ⟶ C) : f.hom.hom.toRingHom.Etale := by
  have : Algebra.Etale R B.obj := B.property
  have : Algebra.Etale R C.obj := C.property
  let := f.hom.hom.toRingHom.toAlgebra
  have : IsScalarTower R B.obj C.obj := .of_algebraMap_eq' f.hom.hom.comp_algebraMap.symm
  exact RingHom.etale_algebraMap.2 (Algebra.Etale.of_restrictScalars R B.obj C.obj)

/-- The localisation at an element is an étale algebra. -/
theorem isEtaleAlgebra_localization (r : R) :
    isEtaleAlgebra R (CommAlgCat.of R (Localization.Away r)) :=
  Algebra.Etale.of_isLocalizationAway r

end

/-- The complex numbers are an étale algebra over the real numbers, with two endomorphisms. -/
theorem exists_card_hom_eq_two :
    ∃ B : etaleAlgebraCat ℝ, B.obj = CommAlgCat.of ℝ ℂ ∧ Nat.card (B ⟶ B) = 2 := by
  let B : etaleAlgebraCat ℝ := ⟨CommAlgCat.of ℝ ℂ, EtaleAlgebras.complex_mem⟩
  let e : (B ⟶ B) ≃ (ℂ →ₐ[ℝ] ℂ) := (isEtaleAlgebra ℝ).fullyFaithfulι.homEquiv.trans
    { toFun := fun f => f.hom
      invFun := fun f => CommAlgCat.ofHom f
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine ⟨B, rfl, ?_⟩
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, AlgHom.card, Complex.finrank_real_complex]

/-- The algebra of functions on a finite set with values in a field. -/
def functions (K : Type u) [Field K] : FintypeCat.{u}ᵒᵖ ⥤ etaleAlgebraCat K where
  obj X := ⟨CommAlgCat.of K (X.unop → K), (Algebra.Etale.iff_exists_algEquiv_prod K _).2
    ⟨X.unop, inferInstance, fun _ => K, inferInstance, inferInstance, .refl,
      fun _ => ⟨inferInstance, inferInstance⟩⟩⟩
  map f := ⟨CommAlgCat.ofHom (AlgHom.pi fun y => Pi.evalAlgHom K _ (f.unop y))⟩

theorem exists_eq_apply {K X : Type*} [Field K] [Finite X] (φ : (X → K) →ₐ[K] K) :
    ∃ x, ∀ f, φ f = f x := by
  classical
  have := Fintype.ofFinite X
  obtain ⟨x, hx⟩ : ∃ x, φ (Pi.single x 1) ≠ 0 := by
    by_contra! h
    have h₁ : φ (∑ x, Pi.single x 1) = 0 := by
      rw [map_sum]
      exact Finset.sum_eq_zero fun x _ => h x
    have h₂ : ∑ x, Pi.single x 1 = (1 : X → K) := Finset.univ_sum_single 1
    rw [h₂, map_one] at h₁
    exact one_ne_zero h₁
  refine ⟨x, fun f => mul_right_cancel₀ hx ?_⟩
  have : f * Pi.single x 1 = f x • Pi.single x 1 := by
    ext y
    by_cases h : y = x
    · subst h
      simp
    · simp [h]
  rw [← map_mul, this, map_smul, smul_eq_mul]

/-- Over a separably closed field the étale algebras are dual to the finite sets. -/
theorem isEquivalence_functions (K : Type u) [Field K] [IsSepClosed K] :
    (functions K).IsEquivalence := by
  refine { faithful := ⟨fun {X Y f g} h => ?_⟩, full := ⟨fun {X Y} g => ?_⟩,
           essSurj := ⟨fun B => ?_⟩ }
  · refine Quiver.Hom.unop_inj (FintypeCat.hom_ext _ _ fun y => ?_)
    classical
    let t : X.unop → K := Pi.single (f.unop y) 1
    have h' : t (f.unop y) = t (g.unop y) :=
      congrArg (fun φ : (functions K).obj X ⟶ (functions K).obj Y =>
        (φ.hom.hom t : Y.unop → K) y) h
    by_contra hne
    exact one_ne_zero ((Pi.single_eq_same _ _).symm.trans (h'.trans
      (Pi.single_eq_of_ne (Ne.symm hne) _)))
  · choose x hx using fun y => exists_eq_apply ((Pi.evalAlgHom K (fun _ : Y.unop => K) y).comp
      (g.hom.hom : (X.unop → K) →ₐ[K] (Y.unop → K)))
    refine ⟨(FintypeCat.homMk x).op, ?_⟩
    refine ObjectProperty.hom_ext _ (CommAlgCat.hom_ext (AlgHom.ext fun t => funext fun y => ?_))
    exact (hx y t).symm
  · have : Algebra.Etale K B.obj := B.property
    have := Algebra.FormallyUnramified.finite_of_free K B.obj
    have : IsArtinianRing B.obj := isArtinian_of_tower K inferInstance
    exact ⟨op (FintypeCat.of (PrimeSpectrum B.obj)), ⟨(isEtaleAlgebra K).isoMk
      (CommAlgCat.isoMk (Algebra.FormallyEtale.equivPiOfIsSepClosed K B.obj).symm)⟩⟩

/-- The field with two elements is a finitely presented unramified algebra over the integers and
not an étale algebra: flatness counts. -/
theorem zmod_two_unramified_and_not_mem :
    Algebra.FinitePresentation ℤ (ZMod 2) ∧ Algebra.FormallyUnramified ℤ (ZMod 2) ∧
      ¬ ∃ B : etaleAlgebraCat ℤ, B.obj = CommAlgCat.of ℤ (ZMod 2) := by
  obtain ⟨h₁, h₂, h₃⟩ := EtaleAlgebras.zmod_two_not_mem
  refine ⟨h₁, h₂, ?_⟩
  rintro ⟨B, hB⟩
  exact h₃ (hB ▸ B.property)

/-- A ring of polynomials is not an étale algebra over a non-zero ring. -/
theorem polynomial_not_mem (R : Type u) [CommRing R] [Nontrivial R] :
    ¬ ∃ B : etaleAlgebraCat R, B.obj = CommAlgCat.of R (Polynomial R) := by
  rintro ⟨⟨B, hB⟩, rfl : B = _⟩
  have he : Algebra.Etale R (Polynomial R) := hB
  have : Subsingleton Ω[Polynomial R⁄R] :=
    Algebra.FormallyUnramified.subsingleton_kaehlerDifferential
  have : Subsingleton (Polynomial R) :=
    (KaehlerDifferential.polynomialEquiv R).symm.injective.subsingleton
  exact not_subsingleton (Polynomial R) this

/-- The rationals are formally étale over the integers and are not an étale algebra: finite
presentation counts. -/
theorem rat_formallyEtale_and_not_mem :
    Algebra.FormallyEtale ℤ ℚ ∧ ¬ ∃ B : etaleAlgebraCat ℤ, B.obj = CommAlgCat.of ℤ ℚ := by
  refine ⟨Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors ℤ), ?_⟩
  rintro ⟨⟨B, hB⟩, rfl : B = _⟩
  have he : Algebra.Etale ℤ ℚ := hB
  have : Algebra.FiniteType ℤ ℚ := inferInstance
  obtain ⟨T, hT⟩ := this.out
  let N : ℕ := ∏ t ∈ T, t.den
  have hN : N ≠ 0 := Finset.prod_ne_zero_iff.2 fun t _ => t.den_nz
  have key : ∀ x ∈ Algebra.adjoin ℤ (T : Set ℚ), ∃ n : ℕ, ∃ m : ℤ, x * (N : ℚ) ^ n = m := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem t ht =>
      obtain ⟨c, hc⟩ : t.den ∣ N := Finset.dvd_prod_of_mem _ ht
      refine ⟨1, t.num * c, ?_⟩
      rw [pow_one, hc, Nat.cast_mul, ← mul_assoc, Rat.mul_den_eq_num, Int.cast_mul,
        Int.cast_natCast]
    | algebraMap r => exact ⟨0, r, by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨n, p, hp⟩ := ha
      obtain ⟨l, q, hq⟩ := hb
      refine ⟨n + l, p * N ^ l + q * N ^ n, ?_⟩
      push_cast
      rw [← hp, ← hq]
      ring
    | mul a b _ _ ha hb =>
      obtain ⟨n, p, hp⟩ := ha
      obtain ⟨l, q, hq⟩ := hb
      refine ⟨n + l, p * q, ?_⟩
      push_cast
      rw [← hp, ← hq]
      ring
  obtain ⟨p, hle, hp⟩ := Nat.exists_infinite_primes (N + 1)
  obtain ⟨n, m, hm⟩ := key ((p : ℚ)⁻¹) (hT ▸ Algebra.mem_top)
  have h' : ((N ^ n : ℕ) : ℤ) = p * m := by
    have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
    have : ((N : ℚ)) ^ n = p * m := by rw [← hm, mul_inv_cancel_left₀ hp0]
    exact_mod_cast this
  have hdvd : p ∣ N ^ n := Int.natCast_dvd_natCast.1 ⟨m, h'⟩
  have := Nat.le_of_dvd (Nat.pos_of_ne_zero hN) (hp.dvd_of_dvd_pow hdvd)
  omega

variable {k : Type u} [CommRing k]

/-- The discrete animated algebra of an algebra. -/
abbrev discreteVertex (C : CommAlgCat.{u} k) : (animatedAlgebras k) _⦋0⦌ :=
  (ofAlgebraFunctor k).app (op ⦋0⦌) (nerveEquiv.symm C)

/-- The edge of discrete animated algebras of a map of algebras, between its two ends. -/
abbrev discreteMap {C D : CommAlgCat.{u} k} (f : C ⟶ D) :
    Edge (discreteVertex C) (discreteVertex D) :=
  (nerve.edgeMk f).map (ofAlgebraFunctor k)

/-- The map of an edge as an algebra over its source is that edge. -/
theorem structureEdge_vertexOfEdge {A B : (animatedAlgebras k) _⦋0⦌} (e : Edge A B) :
    structureEdge A (vertexOfEdge e) = e.edge :=
  underCylinder_vertexOfEdge e

/-- An edge is an étale algebra over its source exactly when it is étale. -/
theorem vertexOfEdge_mem_iff {A B : (animatedAlgebras k) _⦋0⦌} (e : Edge A B) :
    (∃ t : (etaleAlgebrasUnder A : SSet.{u + 1}) _⦋0⦌, t.1 = vertexOfEdge e) ↔
      IsEtale e.edge := by
  rw [← structureEdge_vertexOfEdge e]
  refine ⟨?_, fun h => ⟨⟨vertexOfEdge e, fun v => ?_⟩, rfl⟩⟩
  · rintro ⟨⟨x, hx⟩, rfl⟩
    have := hx (𝟙 _)
    rw [op_id, CategoryTheory.Functor.map_id_apply] at this
    exact this
  · obtain rfl : v = 𝟙 _ := Subsingleton.elim _ _
    rw [op_id, CategoryTheory.Functor.map_id_apply]
    exact h

/-- The localisation map at an element. -/
abbrev localisation (r : k) :
    CommAlgCat.of k k ⟶ CommAlgCat.of k (Localization.Away r) :=
  CommAlgCat.ofHom (Algebra.ofId k (Localization.Away r))

/-- Localisation at an element is an étale map of discrete animated algebras. -/
theorem isEtale_localisation (r : k) : IsEtale (discreteMap (localisation r)).edge := by
  refine (isEtale_discreteEdge (localisation r)).2 ?_
  have := Algebra.Etale.of_isLocalizationAway (A := Localization.Away r) r
  exact RingHom.etale_algebraMap.2 this

/-- Every localisation at one element is an étale algebra over a discrete animated algebra. -/
theorem exists_mem_localisation (r : k) :
    ∃ t : (etaleAlgebrasUnder (discreteVertex (CommAlgCat.of k k)) : SSet.{u + 1}) _⦋0⦌,
      structureEdge _ t.1 = (discreteMap (localisation r)).edge := by
  obtain ⟨t, ht⟩ := (vertexOfEdge_mem_iff (discreteMap (localisation r))).2
    (isEtale_localisation r)
  exact ⟨t, (congrArg (structureEdge _) ht).trans (structureEdge_vertexOfEdge _)⟩

/-- Adjoining a variable gives an algebra that is not étale. -/
theorem not_mem_adjoinVariable [Nontrivial k] :
    ¬ ∃ t : (etaleAlgebrasUnder (discreteVertex (CommAlgCat.of k k)) : SSet.{u + 1}) _⦋0⦌,
      t.1 = vertexOfEdge (discreteMap (adjoinVariable (k := k))) := fun h =>
  not_isEtale_adjoinVariable ((vertexOfEdge_mem_iff (discreteMap (adjoinVariable (k := k)))).1 h)

/-- An algebra whose `π₀` is that of its base need not be étale: the higher homotopy counts. -/
theorem exists_bijective_piZeroMap_and_not_mem :
    ∃ (A : (animatedAlgebras ℚ) _⦋0⦌) (s : (algebrasUnder A) _⦋0⦌),
      Function.Bijective (piZeroMap (structureEdge A s)) ∧
        ¬ ∃ t : (etaleAlgebrasUnder A : SSet.{1}) _⦋0⦌, t.1 = s := by
  let e := Edge.mk DGExamples.collapseEdge rfl rfl
  refine ⟨_, vertexOfEdge e, ?_, fun h =>
    bijective_piZeroMap_and_not_isFlat.2 ((vertexOfEdge_mem_iff e).1 h).1⟩
  rw [structureEdge_vertexOfEdge e]
  exact bijective_piZeroMap_and_not_isFlat.1

/-- Étale algebras form a full subcategory: a map of algebras between two of them is a map of
étale algebras. -/
theorem edge_mem {A : (animatedAlgebras k) _⦋0⦌}
    (s t : (etaleAlgebrasUnder A : SSet.{u + 1}) _⦋0⦌) (e : Edge s.1 t.1) :
    ∃ e' : (etaleAlgebrasUnder A : SSet.{u + 1}) _⦋1⦌, e'.1 = e.edge := by
  refine ⟨⟨e.edge, fun v => ?_⟩, rfl⟩
  have hs := s.2 (𝟙 _)
  have ht := t.2 (𝟙 _)
  rw [op_id, CategoryTheory.Functor.map_id_apply] at hs ht
  rw [show v = SimplexCategory.const ⦋0⦌ ⦋1⦌ (v.toOrderHom 0) from
    SimplexCategory.Hom.ext_zero_left _ _]
  generalize v.toOrderHom 0 = l
  fin_cases l
  · have : (algebrasUnder A).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op e.edge = s.1 := by
      rw [← SimplexCategory.δ_one_eq_const]
      exact e.src_eq
    exact this.symm ▸ hs
  · have : (algebrasUnder A).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op e.edge = t.1 := by
      rw [← SimplexCategory.δ_zero_eq_const]
      exact e.tgt_eq
    exact this.symm ▸ ht

/-- On étale algebras `π₀` is the functor `π₀` on all algebras over `A`. -/
theorem piZeroEtale_forget (A : (animatedAlgebras k) _⦋0⦌) :
    piZeroEtale A ≫ nerveMap (ObjectProperty.ι _) = SSet.Subcomplex.ι _ ≫ piZeroUnder A :=
  toNerveFull_ι _ _ _

/-- Over a discrete animated algebra some étale algebra goes to the zero algebra. -/
theorem exists_piZeroEtale_subsingleton :
    ∃ s : (etaleAlgebrasUnder (discreteVertex (CommAlgCat.of k k)) : SSet.{u + 1}) _⦋0⦌,
      Subsingleton (nerveEquiv ((piZeroEtale _).app (op ⦋0⦌) s)).obj := by
  let e := discreteMap (localisation (0 : k))
  obtain ⟨t, ht⟩ := (vertexOfEdge_mem_iff e).2 (isEtale_localisation 0)
  refine ⟨t, ?_⟩
  obtain ⟨E⟩ := nonempty_piZero_ofAlgebraFunctor_equiv
    (CommAlgCat.of k (Localization.Away (0 : k)))
  have : Subsingleton (Localization.Away (0 : k)) :=
    IsLocalization.subsingleton (R := k) (M := Submonoid.powers (0 : k)) ⟨1, pow_one _⟩
  have hT := (coe_piZeroUnder t.1).trans (by rw [ht, forget_vertexOfEdge] :
    _ = ((piZeroChain (discreteVertex (CommAlgCat.of k (Localization.Away (0 : k))))).obj
      (0 : Fin 1) : Type u))
  exact ((Equiv.cast hT).trans E).subsingleton (β := Localization.Away (0 : k))

/-- **Étale algebras lift from `π₀`**: over a ring that contains the rational numbers `B ↦ π₀ B` is
an equivalence from the étale algebras over any animated algebra `A` to the étale algebras over
`π₀ A`. -/
theorem isEquivalence_piZeroEtale [Algebra ℚ k] (A : (animatedAlgebras k) _⦋0⦌) :
    InfinityCat.IsEquivalence (piZeroEtale A) := by
  have := animatedAlgebras.quasicategory k
  have hT := SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k
  rw [piZeroEtale_eq]
  refine (altSlice.isEquivalence_of_exists_iso (fun s hs => ?_) _ (etaleUnderForget _)
    (etaleUnderHom _) (piZeroEtaleUnder_cylinder A) fun X => ?_).comp
      (isEquivalence_nerveMap_of_isEquivalence _)
  · exact isCoCartesianEdge_of_isEtale hT (e := (homotopyEdge (altSlice.pointCylinder A) s).ofEq
      (by rw [altSlice.ι₀_pointCylinder, const_app_zero]) rfl) hs
  · obtain ⟨B, e, i, he, -, hi⟩ := exists_etale_edge hT A (B₀ := X.obj.right) X.obj.hom
      (by
        let := X.obj.hom.hom.toRingHom.toAlgebra
        exact RingHom.etale_algebraMap.2 X.property)
    obtain ⟨t, ht⟩ := (vertexOfEdge_mem_iff e).2 he
    refine ⟨t, ⟨ObjectProperty.isoMk _ ?_⟩⟩
    refine eqToIso (Eq.trans ?_ (underObj_vertexOfEdge e)) ≪≫
      Under.isoMk (f := Under.mk (piZeroEdge e)) i hi
    rw [← ht]
    refine Eq.trans ?_ ((congrArg nerveEquiv (nerveLift_app_zero.{u, u + 1}
      (E := Under ((piZeroChain A).obj (0 : Fin 1))) (underObj A) (underMap A) (underMap_id A)
      (underMap_comp A) t.1)).trans (Equiv.apply_symm_apply _ _))
    rfl

theorem exists_iso_of_isEquivalence {S : SSet.{u + 1}} {E : Type (u + 1)} [Category.{u} E]
    {F : S ⟶ nerve E} (hF : InfinityCat.IsEquivalence F) (X : E) :
    ∃ s : S _⦋0⦌, Nonempty (nerveEquiv (F.app _ s) ≅ X) := by
  obtain ⟨-, -, G, -, H, h₀, h₁, hH⟩ := hF
  let x : (nerve E : SSet.{u + 1}) _⦋0⦌ := nerveEquiv.symm X
  have h := (isInvertibleEdge_iff_isIso_homEquiv
    (componentEdge H (q₀ := G ≫ F) (q₁ := 𝟙 _) h₀ h₁ x)).1
    (isInvertibleEdge_of_edge_eq (f := Edge.mk' (SSet.yonedaEquiv
      (CartesianMonoidalCategory.lift (SSet.const x) (𝟙 Δ[1]) ≫ H)))
      (component_eq_app_σ H x) (hH x))
  exact ⟨_, ⟨@asIso _ _ _ _ _ h⟩⟩

/-- **The localisation `A[x⁻¹]`**: for every element `x` of `π₀ A` some étale algebra over `A` goes
to the localisation of `π₀ A` at `x`. -/
theorem exists_isLocalization_piZeroEtale [Algebra ℚ k] (A : (animatedAlgebras k) _⦋0⦌)
    (x : (piZeroChain A).obj (0 : Fin 1)) :
    ∃ s : (etaleAlgebrasUnder A : SSet.{u + 1}) _⦋0⦌,
      IsLocalization.Away x (nerveEquiv ((piZeroEtale A).app _ s)).obj := by
  obtain ⟨s, ⟨i⟩⟩ := exists_iso_of_isEquivalence (isEquivalence_piZeroEtale A)
    ⟨CommAlgCat.of _ (Localization.Away x), Algebra.Etale.of_isLocalizationAway x⟩
  have : IsLocalization.Away x (Localization.Away x) := inferInstance
  exact ⟨s, IsLocalization.isLocalization_of_algEquiv (S := Localization.Away x) _
    (CommAlgCat.algEquivOfIso ((isEtaleAlgebra _).ι.mapIso i)).symm⟩

end DerivedGeometry.EtaleAlgebrasSanity

end
