/-
`SL₂` over an algebraically closed field has no non-trivial central cover by a smooth connected
group.
-/
import Canon.AlgebraicGeometry.Group.Reductive.Semisimple
import Canon.Lemmas.AlgebraicGroup.SL2
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Spectrum.Prime.Chevalley
import Mathlib.RingTheory.Localization.AsSubring
import Mathlib.RingTheory.Artinian.Algebra
import Mathlib.RingTheory.Jacobson.Artinian

/-!
# `SL₂` is simply connected

Let `φ : H ⟶ SL₂` be a central isogeny over an algebraically closed field `K`, with `H` smooth and
connected. A commutator in `H` depends only on the images of its two entries, so commutators of
`SL(2, F)` lift to `H(F)` for every field extension `F` (descent from an algebraic closure); as
`SL(2, F)` is perfect, every point lifts. The lift of the generic point extends, by translations,
to a section over the whole of `SL₂`, and the finite kernel of the connected group `H` is then
trivial.

* `AlgebraicGroup.SL2.surjective_app_of_isCentralIsogeny`: every `F`-point lifts.
* `AlgebraicGroup.SL2.isIso_of_isCentralIsogeny`: such a `φ` is an isomorphism.
-/

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AffineGroupScheme
  AlgebraicGeometry.FunctorOfPoints TensorProduct
open scoped commutatorElement

noncomputable section

namespace AlgebraicGroup.SL2

variable {K : Type u} [Field K]

section Descent

/-- An element `x` of a field extension `L / F` with `x ⊗ 1 = 1 ⊗ x` lies in `F`. -/
theorem exists_algebraMap_eq_of_tmul_one_eq {F L : Type*} [Field F] [Field L] [Algebra F L]
    {x : L} (h : x ⊗ₜ[F] (1 : L) = (1 : L) ⊗ₜ[F] x) : ∃ y, algebraMap F L y = x := by
  obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap F L)
    (LinearMap.ker_eq_bot.2 (algebraMap F L).injective)
  have hr1 : r 1 = 1 := by simpa using LinearMap.congr_fun hr 1
  refine ⟨r x, ?_⟩
  have h' := congrArg (fun z => TensorProduct.rid F L (LinearMap.lTensor L r z)) h
  simpa [hr1, Algebra.smul_def] using h'.symm

end Descent

/-- A maximal ideal of an algebra of finite type over a field is killed by some point with values
in an algebraically closed extension. -/
theorem exists_algHom_apply_eq_zero {k : Type*} [Field k] {C : Type*} [CommRing C] [Algebra k C]
    [Algebra.FiniteType k C] (L : Type*) [Field L] [Algebra k L] [IsAlgClosed L] (m : Ideal C)
    [m.IsMaximal] : ∃ p : C →ₐ[k] L, ∀ c ∈ m, p c = 0 := by
  let _ := Ideal.Quotient.field m
  have : Algebra.FiniteType k (C ⧸ m) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k m) Ideal.Quotient.mk_surjective
  have : Module.Finite k (C ⧸ m) := finite_of_finite_type_of_isJacobsonRing k _
  have : Algebra.IsAlgebraic k (C ⧸ m) := Algebra.IsAlgebraic.of_finite k _
  let q : C ⧸ m →ₐ[k] L := IsAlgClosed.lift
  exact ⟨q.comp (Ideal.Quotient.mkₐ k m), fun c hc => by
    simp [Ideal.Quotient.eq_zero_iff_mem.2 hc]⟩

variable {H : CommAlgCat.{u} K ⥤ GrpCat.{u}} [(H ⋙ forget GrpCat).IsCorepresentable]

/-- The point of `H` given by a map of its ring of functions. -/
def pointOf {R : CommAlgCat.{u} K}
    (f : ringOfFunctions (C := CommAlgCat.{u} K) (H ⋙ forget GrpCat) ⟶ R) : H.obj R :=
  (H ⋙ forget GrpCat).corepresentableBy.homEquiv f

/-- Every point is given by a map of the ring of functions. -/
theorem exists_pointOf {R : CommAlgCat.{u} K} (x : H.obj R) :
    ∃ f : ringOfFunctions (C := CommAlgCat.{u} K) (H ⋙ forget GrpCat) ⟶ R, pointOf f = x :=
  ⟨_, (H ⋙ forget GrpCat).corepresentableBy.homEquiv.apply_symm_apply x⟩

/-- The map of the ring of functions giving a point is unique. -/
theorem pointOf_injective {R : CommAlgCat.{u} K} :
    Function.Injective (pointOf (H := H) (R := R)) :=
  (H ⋙ forget GrpCat).corepresentableBy.homEquiv.injective

/-- `pointOf` commutes with maps of algebras. -/
theorem map_pointOf {R S : CommAlgCat.{u} K} (g : R ⟶ S)
    (f : ringOfFunctions (C := CommAlgCat.{u} K) (H ⋙ forget GrpCat) ⟶ R) :
    (H.map g).hom (pointOf f) = pointOf (f ≫ g) :=
  ((H ⋙ forget GrpCat).corepresentableBy.homEquiv_comp g f).symm

/-- An injective map of algebras is injective on points. -/
theorem map_injective {R S : CommAlgCat.{u} K} (g : R ⟶ S) (hg : Function.Injective g.hom) :
    Function.Injective (H.map g).hom := by
  intro x y hxy
  obtain ⟨a, rfl⟩ := exists_pointOf x
  obtain ⟨b, rfl⟩ := exists_pointOf y
  rw [map_pointOf, map_pointOf] at hxy
  have h := congrArg CommAlgCat.Hom.hom (pointOf_injective hxy)
  exact congrArg pointOf (CommAlgCat.hom_ext (AlgHom.ext fun c => hg (DFunLike.congr_fun h c)))

variable (φ : H ⟶ functor K)

omit [(H ⋙ forget GrpCat).IsCorepresentable] in
/-- `φ` commutes with maps of algebras. -/
theorem app_map {R S : CommAlgCat.{u} K} (g : R ⟶ S) (x : H.obj R) :
    (φ.app S).hom ((H.map g).hom x) = ((functor K).map g).hom ((φ.app R).hom x) :=
  congrArg (fun ψ : H.obj R ⟶ (functor K).obj S => ψ.hom x) (φ.naturality g)

/-- The generic point of `SL₂`. -/
def generic : (functor K).obj (.of K (CoordRing K)) :=
  (corep K).homEquiv (𝟙 _)

/-- The map of coordinate rings given by `φ`. -/
def comorphism :
    CommAlgCat.of K (CoordRing K) ⟶ ringOfFunctions (C := CommAlgCat.{u} K) (H ⋙ forget GrpCat) :=
  (corep K).homEquiv.symm ((φ.app _).hom (pointOf (𝟙 _)))

/-- `φ` on points is composition with `comorphism φ`. -/
theorem app_pointOf {R : CommAlgCat.{u} K}
    (f : ringOfFunctions (C := CommAlgCat.{u} K) (H ⋙ forget GrpCat) ⟶ R) :
    (φ.app R).hom (pointOf f) = (corep K).homEquiv (comorphism φ ≫ f) := by
  rw [(corep K).homEquiv_comp, comorphism, Equiv.apply_symm_apply]
  change _ = ((functor K).map f).hom _
  rw [← app_map, map_pointOf, Category.id_comp]

variable {φ}

omit [(H ⋙ forget GrpCat).IsCorepresentable] in
/-- A commutator depends only on the images in `SL₂`, the kernel being central. -/
theorem commutatorElement_congr (hφ : IsCentralIsogeny φ) {R : CommAlgCat.{u} K}
    {x x' y y' : H.obj R} (hx : (φ.app R).hom x = (φ.app R).hom x')
    (hy : (φ.app R).hom y = (φ.app R).hom y') : ⁅x, y⁆ = ⁅x', y'⁆ := by
  have hc : ∀ n ∈ (φ.app R).hom.ker, ∀ z : H.obj R, Commute n z := fun n hn z => by
    simpa using (hφ.2.2 R hn).2 R (𝟙 R) z trivial
  obtain ⟨m, hm, rfl⟩ : ∃ m ∈ (φ.app R).hom.ker, x' * m = x :=
    ⟨x'⁻¹ * x, by rw [MonoidHom.mem_ker, map_mul, map_inv, hx, inv_mul_cancel], by group⟩
  obtain ⟨n, hn, rfl⟩ : ∃ n ∈ (φ.app R).hom.ker, y' * n = y :=
    ⟨y'⁻¹ * y, by rw [MonoidHom.mem_ker, map_mul, map_inv, hy, inv_mul_cancel], by group⟩
  rw [commutatorElement_def, commutatorElement_def]
  have hm' := hc m hm
  have hn' := hc n hn
  calc x' * m * (y' * n) * (x' * m)⁻¹ * (y' * n)⁻¹
      = x' * ((m * y') * n) * m⁻¹ * x'⁻¹ * n⁻¹ * y'⁻¹ := by group
    _ = x' * ((y' * m) * n) * m⁻¹ * x'⁻¹ * n⁻¹ * y'⁻¹ := by rw [(hm' y').eq]
    _ = x' * y' * (m * n * m⁻¹) * x'⁻¹ * n⁻¹ * y'⁻¹ := by group
    _ = x' * y' * (n * x'⁻¹) * n⁻¹ * y'⁻¹ := by rw [(hm' n).eq]; group
    _ = x' * y' * (x'⁻¹ * n) * n⁻¹ * y'⁻¹ := by rw [(hn' x'⁻¹).eq]
    _ = x' * y' * x'⁻¹ * y'⁻¹ := by group

section Closed

variable [IsAlgClosed K]

omit [(H ⋙ forget GrpCat).IsCorepresentable] in
/-- Every point over the algebraically closed ground field lifts. -/
theorem surjective_app_ground (hφ : IsCentralIsogeny φ) :
    Function.Surjective (φ.app (.of K K)).hom := by
  let e : AlgebraicClosure K ≃ₐ[K] K :=
    (AlgEquiv.ofBijective (Algebra.ofId K (AlgebraicClosure K))
      IsAlgClosed.algebraMap_bijective_of_isIntegral).symm
  intro g
  obtain ⟨x, hx⟩ := hφ.1 (((functor K).map (CommAlgCat.ofHom e.symm.toAlgHom)).hom g)
  refine ⟨(H.map (CommAlgCat.ofHom e.toAlgHom)).hom x, ?_⟩
  rw [app_map, hx]
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  exact e.apply_symm_apply _

omit [IsAlgClosed K] in
/-- The kernel has finitely many points over the algebraically closed ground field. -/
theorem finite_ker_ground (hφ : IsCentralIsogeny φ) : Finite (φ.app (.of K K)).hom.ker := by
  have := hφ.2.1
  let i : CommAlgCat.of K K ⟶ CommAlgCat.of K (AlgebraicClosure K) :=
    CommAlgCat.ofHom (Algebra.ofId K (AlgebraicClosure K))
  refine Finite.of_injective
    (fun x : (φ.app (.of K K)).hom.ker => (⟨(H.map i).hom x.1, ?_⟩ :
      (φ.app (CommAlgCat.of K (AlgebraicClosure K))).hom.ker)) ?_
  · rw [MonoidHom.mem_ker, app_map, x.2]
    exact map_one _
  · intro x y h
    exact Subtype.ext (map_injective i (algebraMap K (AlgebraicClosure K)).injective
      (congrArg Subtype.val h))

/-- A nonempty constructible set of prime ideals of a Noetherian Jacobson ring contains a
maximal ideal. -/
theorem exists_isMaximal_mem_of_isConstructible {A : Type*} [CommRing A] [IsNoetherianRing A]
    [IsJacobsonRing A] {Z : Set (PrimeSpectrum A)} (hZ : Topology.IsConstructible Z)
    (hne : Z.Nonempty) : ∃ m ∈ Z, m.asIdeal.IsMaximal := by
  suffices h : Z.Nonempty → (Z ∩ closedPoints (PrimeSpectrum A)).Nonempty by
    obtain ⟨m, hm, hm'⟩ := h hne
    exact ⟨m, hm, (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mp hm'⟩
  clear hne
  induction Z, hZ using Topology.IsConstructible.induction_of_isTopologicalBasis
      (fun f : A => (PrimeSpectrum.basicOpen f : Set (PrimeSpectrum A))) with
  | basis => exact PrimeSpectrum.isTopologicalBasis_basic_opens
  | isCompact_basis f => exact PrimeSpectrum.isCompact_basicOpen f
  | sdiff f s hs =>
    intro h
    refine nonempty_inter_closedPoints h ?_
    exact (PrimeSpectrum.basicOpen f).2.isLocallyClosed.inter
      (isOpen_biUnion fun j _ => (PrimeSpectrum.basicOpen j).2).isClosed_compl.isLocallyClosed
  | union s _ t _ hs ht =>
    rintro ⟨z, hz | hz⟩
    · exact (hs ⟨z, hz⟩).mono (Set.inter_subset_inter_left _ Set.subset_union_left)
    · exact (ht ⟨z, hz⟩).mono (Set.inter_subset_inter_left _ Set.subset_union_right)

/-- Every point over an algebraically closed extension lifts: the image of `H` is a constructible
set containing every closed point. -/
theorem surjective_app_of_isAlgClosed (hφ : IsCentralIsogeny φ) (hH : IsSmooth H)
    (L : Type u) [Field L] [Algebra K L] [IsAlgClosed L] :
    Function.Surjective (φ.app (.of K L)).hom := by
  intro g
  let B := ringOfFunctions (C := CommAlgCat.{u} K) (H ⋙ forget GrpCat)
  have : Algebra.FiniteType K B := hH.1
  let _ : Algebra (CoordRing K) B := (comorphism φ).hom.toRingHom.toAlgebra
  have : IsScalarTower K (CoordRing K) B :=
    IsScalarTower.of_algebraMap_eq fun x => ((comorphism φ).hom.commutes x).symm
  have : Algebra.FiniteType (CoordRing K) B :=
    Algebra.FiniteType.of_restrictScalars_finiteType K _ _
  have : IsNoetherianRing (CoordRing K) := Algebra.FiniteType.isNoetherianRing K _
  have : IsJacobsonRing (CoordRing K) := isJacobsonRing_of_finiteType (A := K)
  have hsurj : Set.range (PrimeSpectrum.comap (algebraMap (CoordRing K) B)) = Set.univ := by
    by_contra hne
    obtain ⟨m, hm, hmax⟩ := exists_isMaximal_mem_of_isConstructible
      (PrimeSpectrum.isConstructible_range_comap (RingHom.finitePresentation_algebraMap.mpr
        (Algebra.FinitePresentation.of_finiteType.mp ‹_›))).compl
      (Set.nonempty_compl.mpr hne)
    obtain ⟨χ, hχ⟩ := exists_algHom_apply_eq_zero (k := K) K m.asIdeal
    obtain ⟨x, hx⟩ := surjective_app_ground hφ ((corep K).homEquiv (CommAlgCat.ofHom χ))
    obtain ⟨f, rfl⟩ := exists_pointOf x
    rw [app_pointOf] at hx
    have hf := congrArg CommAlgCat.Hom.hom ((corep K).homEquiv.injective hx)
    refine hm ⟨⟨RingHom.ker f.hom, RingHom.ker_isPrime _⟩, PrimeSpectrum.ext ?_⟩
    have := RingHom.ker_isPrime f.hom.toRingHom
    refine (hmax.eq_of_le (Ideal.IsPrime.ne_top inferInstance) fun a ha => ?_).symm
    change f.hom ((comorphism φ).hom a) = 0
    refine (DFunLike.congr_fun hf a).trans ?_
    exact hχ a ha
  obtain ⟨ψ, rfl⟩ := (corep K).homEquiv.surjective g
  let _ : Algebra (CoordRing K) L := ψ.hom.toRingHom.toAlgebra
  let p : PrimeSpectrum (CoordRing K) := ⟨RingHom.ker ψ.hom, RingHom.ker_isPrime _⟩
  have : p.asIdeal.IsPrime := p.isPrime
  have hT := (PrimeSpectrum.nontrivial_iff_mem_rangeComap (S := B) p).2
    (hsurj ▸ Set.mem_univ p)
  let T := p.asIdeal.ResidueField ⊗[CoordRing K] B
  let j : p.asIdeal.ResidueField →ₐ[CoordRing K] L :=
    Ideal.ResidueField.liftₐ p.asIdeal (Algebra.ofId (CoordRing K) L) le_rfl
      (fun a ha => IsUnit.mk0 _ ha)
  obtain ⟨m, hm⟩ := Ideal.exists_maximal T
  let _ : Algebra p.asIdeal.ResidueField L := j.toRingHom.toAlgebra
  obtain ⟨q, -⟩ := exists_algHom_apply_eq_zero (k := p.asIdeal.ResidueField) L m
  let β : B →+* L := q.toRingHom.comp
    (Algebra.TensorProduct.includeRight (R := CoordRing K) (A := p.asIdeal.ResidueField)
      (B := B)).toRingHom
  have hβ : ∀ a, β (algebraMap (CoordRing K) B a) = ψ.hom a := fun a => by
    change q ((1 : p.asIdeal.ResidueField) ⊗ₜ algebraMap _ B a) = _
    rw [← Algebra.TensorProduct.includeRight_apply, AlgHom.commutes,
      IsScalarTower.algebraMap_apply (CoordRing K) p.asIdeal.ResidueField T]
    exact (q.commutes (algebraMap (CoordRing K) p.asIdeal.ResidueField a)).trans (j.commutes a)
  refine ⟨pointOf (CommAlgCat.ofHom { β with
    commutes' := fun r => ?_ }), ?_⟩
  · exact ((congrArg β (IsScalarTower.algebraMap_apply K (CoordRing K) B r)).trans (hβ _)).trans
      (ψ.hom.commutes r)
  · exact (app_pointOf φ _).trans (congrArg _ (CommAlgCat.hom_ext (AlgHom.ext hβ)))

/-- Every point over a field extension lifts. -/
theorem surjective_app_of_isCentralIsogeny (hφ : IsCentralIsogeny φ) (hH : IsSmooth H)
    (F : Type u) [Field F] [Algebra K F] [Infinite F] :
    Function.Surjective (φ.app (.of K F)).hom := by
  classical
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset ({0, 1, -1} : Finset F)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
  have hperf : commutator (Matrix.SpecialLinearGroup (Fin 2) F) = ⊤ :=
    Matrix.SL2.commutator_eq_top ha.1 fun h => (sq_eq_one_iff.1 h).elim ha.2.1 ha.2.2
  rw [← MonoidHom.range_eq_top, eq_top_iff]
  change (⊤ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) F)) ≤ _
  rw [← hperf, commutator_eq_closure]
  refine (Subgroup.closure_le _).2 ?_
  suffices hmain : ∀ g₁ g₂ : (functor K).obj (.of K F),
      ∃ x, (φ.app (.of K F)).hom x = ⁅g₁, g₂⁆ by
    rintro _ ⟨g₁, g₂, rfl⟩
    exact hmain g₁ g₂
  intro g₁ g₂
  let L := AlgebraicClosure F
  let i : CommAlgCat.of K F ⟶ .of K L := CommAlgCat.ofHom (IsScalarTower.toAlgHom K F L)
  obtain ⟨x₁, h₁⟩ := surjective_app_of_isAlgClosed hφ hH L (((functor K).map i).hom g₁)
  obtain ⟨x₂, h₂⟩ := surjective_app_of_isAlgClosed hφ hH L (((functor K).map i).hom g₂)
  obtain ⟨f, hf⟩ := exists_pointOf ⁅x₁, x₂⁆
  let l : CommAlgCat.of K L ⟶ .of K (L ⊗[F] L) :=
    CommAlgCat.ofHom (Algebra.TensorProduct.includeLeft (R := F) (S := K) (A := L) (B := L))
  let r : CommAlgCat.of K L ⟶ .of K (L ⊗[F] L) :=
    CommAlgCat.ofHom
      ((Algebra.TensorProduct.includeRight (R := F) (A := L) (B := L)).restrictScalars K)
  have hlr : i ≫ l = i ≫ r := CommAlgCat.hom_ext (AlgHom.ext fun c => by
    change algebraMap F L c ⊗ₜ[F] (1 : L) = (1 : L) ⊗ₜ[F] algebraMap F L c
    rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul])
  have key : ∀ (g : (functor K).obj (.of K F)) (x : H.obj (.of K L)),
      (φ.app _).hom x = ((functor K).map i).hom g →
      (φ.app _).hom ((H.map l).hom x) = (φ.app _).hom ((H.map r).hom x) := fun g x hx => by
    rw [app_map, app_map, hx]
    exact congrArg (fun t : CommAlgCat.of K F ⟶ _ => ((functor K).map t).hom g) hlr
  have hc : (H.map l).hom ⁅x₁, x₂⁆ = (H.map r).hom ⁅x₁, x₂⁆ := by
    rw [map_commutatorElement, map_commutatorElement]
    exact commutatorElement_congr hφ (key _ _ h₁) (key _ _ h₂)
  rw [← hf, map_pointOf, map_pointOf] at hc
  have hc' := congrArg CommAlgCat.Hom.hom (pointOf_injective hc)
  have hmem : ∀ b, f.hom b ∈ (IsScalarTower.toAlgHom K F L).range := fun b => by
    obtain ⟨y, hy⟩ := exists_algebraMap_eq_of_tmul_one_eq (DFunLike.congr_fun hc' b)
    exact ⟨y, hy⟩
  let f' : ringOfFunctions (C := CommAlgCat.{u} K) (H ⋙ forget GrpCat) ⟶ .of K F :=
    CommAlgCat.ofHom ((AlgEquiv.ofInjective (IsScalarTower.toAlgHom K F L)
      (algebraMap F L).injective).symm.toAlgHom.comp (f.hom.codRestrict _ hmem))
  have hf' : f' ≫ i = f := CommAlgCat.hom_ext (AlgHom.ext fun b =>
    congrArg Subtype.val ((AlgEquiv.ofInjective (IsScalarTower.toAlgHom K F L)
      (algebraMap F L).injective).apply_symm_apply ⟨f.hom b, hmem b⟩))
  refine ⟨pointOf f', ?_⟩
  have h : ((functor K).map i).hom ((φ.app _).hom (pointOf f')) =
      ((functor K).map i).hom
        ⁅g₁, g₂⁆ := by
    rw [← app_map, map_pointOf, hf', hf, map_commutatorElement, map_commutatorElement, h₁, h₂]
  apply Matrix.SpecialLinearGroup.ext
  intro s t
  exact (algebraMap F L).injective
    (congrArg (fun m : Matrix.SpecialLinearGroup (Fin 2) L => m s t) h)

/-- A connected reduced finite-dimensional algebra over an algebraically closed field is the
field. -/
theorem surjective_algebraMap_of_finite {D : Type u} [CommRing D] [Algebra K D] [Nontrivial D]
    [Module.Finite K D] [_root_.IsReduced D] [PreconnectedSpace (PrimeSpectrum D)] :
    Function.Surjective (algebraMap K D) := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal D
  obtain ⟨e, -⟩ := exists_algHom_apply_eq_zero (k := K) K m
  have : IsArtinianRing D := IsArtinianRing.of_finite K D
  have : Subsingleton (PrimeSpectrum D) :=
    ⟨fun a b => isPreconnected_univ.subsingleton trivial trivial⟩
  intro a
  refine ⟨e a, ?_⟩
  have h : IsNilpotent (a - algebraMap K D (e a)) := nilpotent_iff_mem_prime.mpr fun J hJ => by
    have hJe : (⟨J, hJ⟩ : PrimeSpectrum D) = ⟨RingHom.ker e, RingHom.ker_isPrime e⟩ :=
      Subsingleton.elim _ _
    rw [show J = RingHom.ker e from congrArg PrimeSpectrum.asIdeal hJe, RingHom.mem_ker, map_sub,
      AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
  exact (sub_eq_zero.1 h.eq_zero).symm

/-- The points of the kernel over a connected reduced algebra come from the ground field. -/
theorem exists_ker_eq (hφ : IsCentralIsogeny φ) (hH : IsSmooth H) (R : CommAlgCat.{u} K)
    [_root_.IsReduced R] [ConnectedSpace (PrimeSpectrum R)] (x : H.obj R)
    (hx : (φ.app R).hom x = 1) :
    ∃ n₀ ∈ (φ.app (.of K K)).hom.ker,
      (H.map (CommAlgCat.ofHom (Algebra.ofId K R))).hom n₀ = x := by
  let B := ringOfFunctions (C := CommAlgCat.{u} K) (H ⋙ forget GrpCat)
  have : Algebra.FiniteType K B := hH.1
  have : Nontrivial R := (PrimeSpectrum.nonempty_iff_nontrivial).mp inferInstance
  let e : CoordRing K →ₐ[K] K := evalHom K 1
  let I : Ideal B := (RingHom.ker e).map (comorphism φ).hom
  let C := B ⧸ I
  have : Algebra.FiniteType K C :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ K I) Ideal.Quotient.mk_surjective
  have hker : ∀ (S : CommAlgCat.{u} K) (h : B →ₐ[K] S), (∀ y ∈ I, h y = 0) →
      (φ.app S).hom (pointOf (CommAlgCat.ofHom h)) = 1 := fun S h hI => by
    refine (app_pointOf φ _).trans ?_
    have he : comorphism φ ≫ CommAlgCat.ofHom h =
        CommAlgCat.ofHom ((Algebra.ofId K S).comp e) := CommAlgCat.hom_ext (AlgHom.ext fun a => by
      have hmem : (comorphism φ).hom (a - algebraMap K _ (e a)) ∈ I :=
        Ideal.mem_map_of_mem _ (by
          rw [RingHom.mem_ker, map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply,
            sub_self])
      have h0 := hI _ hmem
      rw [map_sub, map_sub, AlgHom.commutes, AlgHom.commutes, sub_eq_zero] at h0
      exact h0)
    rw [he, show CommAlgCat.ofHom ((Algebra.ofId K S).comp e) =
      (corep K).homEquiv.symm (1 : (functor K).obj (.of K K)) ≫
        CommAlgCat.ofHom (Algebra.ofId K S) from rfl, (corep K).homEquiv_comp,
      Equiv.apply_symm_apply]
    exact map_one ((functor K).map (CommAlgCat.ofHom (Algebra.ofId K S))).hom
  obtain ⟨f, rfl⟩ := exists_pointOf x
  have hfI : ∀ y ∈ I, f.hom y = 0 := by
    rw [app_pointOf] at hx
    have he : comorphism φ ≫ f = CommAlgCat.ofHom ((Algebra.ofId K R).comp e) := by
      apply (corep K).homEquiv.injective
      rw [hx]
      exact (map_one ((functor K).map (CommAlgCat.ofHom (Algebra.ofId K R))).hom).symm.trans
        (((corep K).homEquiv_comp (CommAlgCat.ofHom (Algebra.ofId K R))
          ((corep K).homEquiv.symm (1 : (functor K).obj (.of K K)))).trans
            (by rw [Equiv.apply_symm_apply]; rfl)).symm
    intro y hy
    refine (Ideal.map_le_iff_le_comap.2 fun a ha => ?_ : I ≤ RingHom.ker f.hom) hy
    rw [Ideal.mem_comap, RingHom.mem_ker]
    refine (DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom he) a).trans ?_
    change algebraMap K R (e a) = 0
    rw [RingHom.mem_ker.1 ha, map_zero]
  have : Finite (C →ₐ[K] K) := by
    have := finite_ker_ground hφ
    refine Finite.of_injective (fun h => (⟨pointOf (CommAlgCat.ofHom
      (h.comp (Ideal.Quotient.mkₐ K I))), MonoidHom.mem_ker.2 (hker (.of K K) _ fun y hy => by
        change h (Ideal.Quotient.mk I y) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem.2 hy, map_zero])⟩ :
      (φ.app (.of K K)).hom.ker)) ?_
    intro h h' hh
    exact Ideal.Quotient.algHom_ext _
      (congrArg CommAlgCat.Hom.hom (pointOf_injective (congrArg Subtype.val hh)))
  have : Module.Finite K C := by
    have : IsJacobsonRing C := isJacobsonRing_of_finiteType (A := K)
    have : IsNoetherianRing C := Algebra.FiniteType.isNoetherianRing K C
    choose pt hpt using fun p : ↥(closedPoints (PrimeSpectrum C)) =>
      @exists_algHom_apply_eq_zero K _ C _ _ _ K _ _ _ p.1.asIdeal
        ((PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mp p.2)
    have : Finite ↥(closedPoints (PrimeSpectrum C)) := Finite.of_injective pt fun p q hpq => by
      have hp := (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mp p.2
      have hq := (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mp q.2
      refine Subtype.ext (PrimeSpectrum.ext ?_)
      exact (hp.eq_of_le (RingHom.ker_ne_top _) (hpt p)).trans
        (hpq ▸ (hq.eq_of_le (RingHom.ker_ne_top _) (hpt q)).symm)
    have := JacobsonSpace.discreteTopology (Set.toFinite (closedPoints (PrimeSpectrum C)))
    have : IsArtinianRing C := by
      rw [isArtinianRing_iff_isNoetherianRing_krullDimLE_zero]
      refine ⟨inferInstance, Ring.KrullDimLE.mk₀ fun J hJ => ?_⟩
      exact (PrimeSpectrum.isClosed_singleton_iff_isMaximal ⟨J, hJ⟩).mp (isClosed_discrete _)
    exact (Module.finite_iff_isArtinianRing (R := K) (A := C)).mpr this
  let g : C →ₐ[K] R := Ideal.Quotient.liftₐ I f.hom hfI
  let D := g.range
  have : Module.Finite K D := Module.Finite.of_surjective g.rangeRestrict.toLinearMap
    g.rangeRestrict_surjective
  have : _root_.IsReduced D := isReduced_of_injective D.val Subtype.val_injective
  have : PreconnectedSpace (PrimeSpectrum D) :=
    DenseRange.preconnectedSpace (f := PrimeSpectrum.comap D.val.toRingHom)
      ((PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).2 (by
        rw [(RingHom.injective_iff_ker_eq_bot _).1 Subtype.val_injective]; exact bot_le))
      (PrimeSpectrum.continuous_comap _)
  have hD : Function.Surjective (algebraMap K D) := surjective_algebraMap_of_finite
  let d : B →ₐ[K] K := (AlgEquiv.ofBijective (Algebra.ofId K D)
    ⟨(algebraMap K D).injective, hD⟩).symm.toAlgHom.comp
      (g.rangeRestrict.comp (Ideal.Quotient.mkₐ K I))
  have hd : ∀ y, algebraMap K R (d y) = f.hom y := fun y =>
    congrArg Subtype.val ((AlgEquiv.ofBijective (Algebra.ofId K D)
      ⟨(algebraMap K D).injective, hD⟩).apply_symm_apply (g.rangeRestrict (Ideal.Quotient.mk I y)))
  refine ⟨pointOf (CommAlgCat.ofHom d), hker (.of K K) d fun y hy => ?_, ?_⟩
  · apply (algebraMap K R).injective
    rw [hd, hfI y hy, map_zero]
  · exact (map_pointOf _ _).trans (congrArg pointOf (CommAlgCat.hom_ext (AlgHom.ext hd)))

section Section

/-- The function field of `SL₂`. -/
abbrev FunctionField (K : Type u) [Field K] : Type u := FractionRing (CoordRing K)

/-- The elements of the function field of `SL₂` regular at the point `e`. -/
def regularAt (e : CoordRing K →ₐ[K] K) : Subalgebra K (FunctionField K) where
  carrier := {y | ∃ a s : CoordRing K, e s ≠ 0 ∧
    algebraMap (CoordRing K) (FunctionField K) s * y =
    algebraMap _ _ a}
  mul_mem' := by
    rintro y y' ⟨a, s, hs, h⟩ ⟨a', s', hs', h'⟩
    exact ⟨a * a', s * s', by simp [hs, hs'], by rw [map_mul, map_mul, ← h, ← h']; ring⟩
  add_mem' := by
    rintro y y' ⟨a, s, hs, h⟩ ⟨a', s', hs', h'⟩
    exact ⟨a * s' + s * a', s * s', by simp [hs, hs'], by
      rw [map_mul, map_add, map_mul, map_mul, ← h, ← h']; ring⟩
  algebraMap_mem' c := ⟨algebraMap K (CoordRing K) c, 1, by simp,
    (congrArg (· * algebraMap K (FunctionField K) c)
      (map_one (algebraMap (CoordRing K) (FunctionField K)))).trans
      ((one_mul _).trans (IsScalarTower.algebraMap_apply K (CoordRing K) (FunctionField K) c))⟩

/-- An element regular at every point is a function on `SL₂`. -/
theorem mem_range_of_forall_regularAt {y : FunctionField K}
    (h : ∀ e : CoordRing K →ₐ[K] K, y ∈ regularAt e) :
    y ∈ (IsScalarTower.toAlgHom K (CoordRing K) (FunctionField K)).range := by
  let I : Ideal (CoordRing K) :=
    { carrier := {s | ∃ a : CoordRing K,
        algebraMap (CoordRing K) (FunctionField K) s * y = algebraMap _ _ a}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := by
        rintro s s' ⟨a, ha⟩ ⟨a', ha'⟩
        exact ⟨a + a', by rw [map_add, map_add, add_mul, ha, ha']⟩
      smul_mem' := by
        rintro c t ⟨a, ha⟩
        exact ⟨c * a, by rw [smul_eq_mul, map_mul, map_mul, mul_assoc, ha]⟩ }
  by_cases hI : I = ⊤
  · obtain ⟨a, ha⟩ : (1 : CoordRing K) ∈ I := hI ▸ Submodule.mem_top
    exact ⟨a, by simpa using ha.symm⟩
  · obtain ⟨m, hm, hIm⟩ := Ideal.exists_le_maximal I hI
    obtain ⟨p, hp⟩ := exists_algHom_apply_eq_zero (k := K) K m
    obtain ⟨a, s, hs, hsa⟩ := h p
    exact absurd (hIm ⟨a, hsa⟩) fun hsm => hs (hp s hsm)
/-- The translation of the functions on `SL₂` by a `K`-point. -/
def translate (g : (functor K).obj (.of K K)) : CoordRing K →ₐ[K] CoordRing K :=
  evalHom K (((functor K).map (CommAlgCat.ofHom (Algebra.ofId K (CoordRing K)))).hom g * generic)

omit [IsAlgClosed K] in
/-- The matrix of the translated functions. -/
theorem map_translate_generic (g : (functor K).obj (.of K K)) :
    ((functor K).map (CommAlgCat.ofHom (translate g))).hom generic =
      ((functor K).map (CommAlgCat.ofHom (Algebra.ofId K (CoordRing K)))).hom g * generic := by
  change ((functor K).map (CommAlgCat.ofHom (translate g))).hom ((corep K).homEquiv (𝟙 _)) = _
  refine ((corep K).homEquiv_comp _ _).symm.trans ?_
  rw [Category.id_comp]
  exact (points K (CoordRing K)).right_inv _

omit [IsAlgClosed K] in
/-- Two maps out of the ring of `SL₂` agree when they have the same generic matrix. -/
theorem hom_ext_generic {R : CommAlgCat.{u} K} {f f' : CommAlgCat.of K (CoordRing K) ⟶ R}
    (h : ((functor K).map f).hom generic = ((functor K).map f').hom generic) : f = f' := by
  apply (corep K).homEquiv.injective
  rw [← Category.id_comp f, ← Category.id_comp f', (corep K).homEquiv_comp,
    (corep K).homEquiv_comp]
  exact h

omit [IsAlgClosed K] in
/-- Evaluation after translation is evaluation at the product. -/
theorem comp_translate (g h : (functor K).obj (.of K K)) :
    (evalHom K h).comp (translate g) = evalHom K (g * h) := by
  have e := hom_ext_generic (R := .of K K)
    (f := CommAlgCat.ofHom (translate g) ≫ CommAlgCat.ofHom (evalHom K h))
    (f' := CommAlgCat.ofHom (evalHom K (g * h))) ?_
  · exact congrArg CommAlgCat.Hom.hom e
  have hgen : ∀ k : (functor K).obj (.of K K),
      ((functor K).map (CommAlgCat.ofHom (evalHom K k))).hom generic = k := fun k =>
    ((corep K).homEquiv_comp _ (𝟙 _)).symm.trans ((points K K).right_inv k)
  rw [Functor.map_comp, GrpCat.hom_comp, MonoidHom.comp_apply, map_translate_generic, map_mul,
    hgen, hgen]
  congr 1
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  exact (evalHom K h).commutes _

omit [IsAlgClosed K] in
/-- A translation is injective. -/
theorem translate_injective (g : (functor K).obj (.of K K)) :
    Function.Injective (translate g) := by
  have h : (translate g⁻¹).comp (translate g) = AlgHom.id K _ := by
    have e := hom_ext_generic (f := CommAlgCat.ofHom (translate g) ≫
      CommAlgCat.ofHom (translate g⁻¹)) (f' := 𝟙 _) ?_
    · exact congrArg CommAlgCat.Hom.hom e
    rw [Functor.map_comp, GrpCat.hom_comp, MonoidHom.comp_apply, map_translate_generic, map_mul,
      map_translate_generic, ← mul_assoc]
    have hc : ((functor K).map (CommAlgCat.ofHom (translate g⁻¹))).hom
        (((functor K).map (CommAlgCat.ofHom (Algebra.ofId K (CoordRing K)))).hom g) =
        ((functor K).map (CommAlgCat.ofHom (Algebra.ofId K (CoordRing K)))).hom g := by
      apply Matrix.SpecialLinearGroup.ext
      intro i j
      exact (translate g⁻¹).commutes _
    rw [hc, ← map_mul, mul_inv_cancel, map_one, one_mul]
    exact (congrArg (fun ψ => ψ.hom generic) ((functor K).map_id _)).symm
  exact Function.LeftInverse.injective fun a => DFunLike.congr_fun h a

/-- `φ` has a section on points: the generic point of `SL₂` lifts over its coordinate ring. -/
theorem exists_lift_generic (hφ : IsCentralIsogeny φ) (hH : IsSmooth H) :
    ∃ s : H.obj (.of K (CoordRing K)), (φ.app _).hom s = generic := by
  classical
  let B := ringOfFunctions (C := CommAlgCat.{u} K) (H ⋙ forget GrpCat)
  have : Algebra.FiniteType K B := hH.1
  let ι : CoordRing K →ₐ[K] FunctionField K := IsScalarTower.toAlgHom K _ _
  let i : CommAlgCat.of K (CoordRing K) ⟶ .of K (FunctionField K) := CommAlgCat.ofHom ι
  let cK : (R : CommAlgCat.{u} K) → (CommAlgCat.of K K ⟶ R) :=
    fun R => CommAlgCat.ofHom (Algebra.ofId K R)
  have : Infinite (FunctionField K) :=
    Infinite.of_injective _ (algebraMap K (FunctionField K)).injective
  obtain ⟨η, hη⟩ :=
    surjective_app_of_isCentralIsogeny hφ hH (FunctionField K) (((functor K).map i).hom generic)
  obtain ⟨f, rfl⟩ := exists_pointOf η
  suffices hreg : ∀ b, f.hom b ∈ ι.range by
    let eι := AlgEquiv.ofInjective ι (IsFractionRing.injective (CoordRing K) (FunctionField K))
    refine ⟨pointOf (CommAlgCat.ofHom (eι.symm.toAlgHom.comp (f.hom.codRestrict _ hreg))), ?_⟩
    have hi : (H.map i).hom (pointOf (CommAlgCat.ofHom
        (eι.symm.toAlgHom.comp (f.hom.codRestrict _ hreg)))) = pointOf f := by
      exact (map_pointOf _ _).trans (congrArg pointOf (CommAlgCat.hom_ext (AlgHom.ext fun b =>
        congrArg Subtype.val (eι.apply_symm_apply ⟨f.hom b, hreg b⟩))))
    rw [← hi, app_map] at hη
    apply Matrix.SpecialLinearGroup.ext
    intro s t
    exact IsFractionRing.injective (CoordRing K) (FunctionField K)
      (congrArg (fun m : Matrix.SpecialLinearGroup (Fin 2) (FunctionField K) => m s t) hη)
  intro b
  refine mem_range_of_forall_regularAt fun e => ?_
  obtain ⟨gens, hgens⟩ := ‹Algebra.FiniteType K B›.out
  choose num hden using fun c : B =>
    IsLocalization.surj (M := nonZeroDivisors (CoordRing K)) (S := FunctionField K) (f.hom c)
  have hd0 : (∏ c ∈ gens, (num c).2.1) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun c _ => nonZeroDivisors.ne_zero (num c).2.2
  obtain ⟨p, hp⟩ := exists_algHom_apply_ne_zero (K := K) K hd0
  rw [map_prod, Finset.prod_ne_zero_iff] at hp
  let g₁ : (functor K).obj (.of K K) := matrixOfHom K p
  let g₂ : (functor K).obj (.of K K) := matrixOfHom K e
  have hp' : evalHom K g₁ = p := (points K K).left_inv p
  have he' : evalHom K g₂ = e := (points K K).left_inv e
  have hf : ∀ c, f.hom c ∈ regularAt p := by
    have hle : Algebra.adjoin K (gens : Set B) ≤ (regularAt p).comap f.hom :=
      Algebra.adjoin_le fun c hc => ⟨_, (num c).2.1, hp c hc, by rw [mul_comm]; exact hden c⟩
    exact fun c => hle (hgens ▸ Algebra.mem_top)
  let g₀ : (functor K).obj (.of K K) := g₁ * g₂⁻¹
  obtain ⟨x₀, hx₀⟩ := surjective_app_ground hφ g₀
  let τ : FunctionField K →ₐ[K] FunctionField K :=
    IsFractionRing.liftAlgHom (g := ι.comp (translate g₀))
      ((IsFractionRing.injective (CoordRing K) (FunctionField K)).comp (translate_injective g₀))
  have hτ : ∀ a, τ (ι a) = ι (translate g₀ a) := fun a => IsLocalization.lift_eq _ _
  have hτreg : ∀ y ∈ regularAt p, τ y ∈ regularAt e := by
    rintro y ⟨a, s, hs, hsa⟩
    refine ⟨translate g₀ a, translate g₀ s, ?_, ?_⟩
    · rw [← he']
      intro h0
      refine hs ?_
      rw [← hp', ← show g₀ * g₂ = g₁ from inv_mul_cancel_right g₁ g₂]
      exact (DFunLike.congr_fun (comp_translate g₀ g₂) s).symm.trans h0
    · change ι _ * τ y = ι _
      rw [← hτ, ← hτ, ← map_mul]
      exact congrArg τ hsa
  let tt : CommAlgCat.of K (FunctionField K) ⟶ .of K (FunctionField K) := CommAlgCat.ofHom τ
  let η' := ((H.map (cK _)).hom x₀)⁻¹ * (H.map tt).hom (pointOf f)
  have hη' : (φ.app _).hom η' = ((functor K).map i).hom generic := by
    simp only [η', map_mul, map_inv, app_map, hx₀, hη]
    rw [inv_mul_eq_iff_eq_mul]
    have h1 : i ≫ tt = CommAlgCat.ofHom (translate g₀) ≫ i := CommAlgCat.hom_ext (AlgHom.ext hτ)
    refine (congrArg (fun ψ => ψ.hom generic) ((functor K).map_comp i tt)).symm.trans
      ((congrArg (fun t : CommAlgCat.of K (CoordRing K) ⟶ .of K (FunctionField K) =>
        ((functor K).map t).hom generic) h1).trans ?_)
    · rw [Functor.map_comp, GrpCat.hom_comp, MonoidHom.comp_apply, map_translate_generic, map_mul]
      congr 1
  obtain ⟨n₀, -, hn⟩ := exists_ker_eq hφ hH (.of K (FunctionField K)) (η'⁻¹ * pointOf f)
    (by rw [map_mul, map_inv, hη', hη, inv_mul_cancel])
  let S := (H.map (CommAlgCat.ofHom (regularAt e).val)).hom.range
  have hsub : ∀ f' : ringOfFunctions (C := CommAlgCat.{u} K) (H ⋙ forget GrpCat) ⟶
      .of K (FunctionField K), (∀ c, f'.hom c ∈ regularAt e) → pointOf f' ∈ S := fun f' h' =>
    ⟨pointOf (CommAlgCat.ofHom (f'.hom.codRestrict _ h')), (map_pointOf _ _).trans
      (congrArg pointOf (CommAlgCat.hom_ext (AlgHom.ext fun _ => rfl)))⟩
  have hconst : ∀ x : H.obj (.of K K), (H.map (cK _)).hom x ∈ S := fun x => by
    obtain ⟨f', rfl⟩ := exists_pointOf x
    rw [map_pointOf]
    exact hsub _ fun c => (regularAt e).algebraMap_mem _
  have hmem : pointOf f ∈ S := by
    have h1 : (H.map tt).hom (pointOf f) ∈ S := by
      rw [map_pointOf]
      exact hsub _ fun c => hτreg _ (hf c)
    have h2 : pointOf f = η' * (H.map (cK _)).hom n₀ := by rw [hn, mul_inv_cancel_left]
    rw [h2]
    exact mul_mem (mul_mem (inv_mem (hconst x₀)) h1) (hconst n₀)
  obtain ⟨y, hy⟩ := hmem
  obtain ⟨f', rfl⟩ := exists_pointOf y
  rw [map_pointOf] at hy
  rw [← pointOf_injective hy]
  exact (f'.hom b).2

end Section

/-- A central isogeny from a smooth connected group onto `SL₂` is an isomorphism. -/
theorem isIso_of_isCentralIsogeny (hφ : IsCentralIsogeny φ) (hH : IsSmooth H)
    (hc : AffineGroupScheme.IsConnected H) : IsIso φ := by
  let B := ringOfFunctions (C := CommAlgCat.{u} K) (H ⋙ forget GrpCat)
  have : Algebra.IsGeometricallyReduced K B := hH.2
  have : _root_.IsReduced B := Algebra.isReduced_of_isGeometricallyReduced K
  have : ConnectedSpace (PrimeSpectrum B) := hc
  obtain ⟨s, hs⟩ := exists_lift_generic hφ hH
  let cK : (R : CommAlgCat.{u} K) → (CommAlgCat.of K K ⟶ R) :=
    fun R => CommAlgCat.ofHom (Algebra.ofId K R)
  let e₁ : CommAlgCat.of K (CoordRing K) ⟶ .of K K :=
    (corep K).homEquiv.symm (1 : (functor K).obj (.of K K))
  let s₁ := (H.map e₁).hom s
  have hs₁ : (φ.app _).hom s₁ = 1 := by
    rw [app_map, hs]
    exact ((corep K).homEquiv_comp e₁ (𝟙 _)).symm.trans
      (by rw [Category.id_comp]; exact Equiv.apply_symm_apply _ _)
  let sec : ∀ R, (functor K).obj R → H.obj R := fun R g =>
    (H.map ((corep K).homEquiv.symm g)).hom s * ((H.map (cK R)).hom s₁)⁻¹
  have hsec : ∀ R g, (φ.app R).hom (sec R g) = g := fun R g => by
    simp only [sec, map_mul, map_inv, app_map, hs, hs₁, map_one, inv_one, mul_one]
    exact ((corep K).homEquiv_comp _ (𝟙 _)).symm.trans
      (by rw [Category.id_comp]; exact Equiv.apply_symm_apply _ _)
  have hnat : ∀ {R S : CommAlgCat.{u} K} (t : R ⟶ S) (g : (functor K).obj R),
      (H.map t).hom (sec R g) = sec S (((functor K).map t).hom g) := fun {R S} t g => by
    simp only [sec, map_mul, map_inv]
    congr 1
    · refine (congrArg (fun ψ => ψ.hom s) (H.map_comp _ t)).symm.trans ?_
      refine congrArg (fun a => (H.map a).hom s) ?_
      apply (corep K).homEquiv.injective
      rw [(corep K).homEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      rfl
    · refine congrArg (·⁻¹) ?_
      refine (congrArg (fun ψ => ψ.hom s₁) (H.map_comp (cK R) t)).symm.trans ?_
      exact congrArg (fun a => (H.map a).hom s₁)
        (CommAlgCat.hom_ext (Algebra.ext_id _ _ _))
  let x : H.obj B := pointOf (𝟙 _)
  obtain ⟨n₀, -, hn⟩ := exists_ker_eq hφ hH B ((sec B ((φ.app B).hom x))⁻¹ * x)
    (by rw [map_mul, map_inv, hsec, inv_mul_cancel])
  obtain ⟨u₁, hu⟩ := exists_pointOf (1 : H.obj (.of K K))
  have hn₀ : n₀ = 1 := by
    have h := congrArg (H.map u₁).hom hn
    rw [map_mul, map_inv, hnat, ← app_map, map_pointOf, Category.id_comp, hu, map_one,
      mul_one] at h
    have hsec1 : sec (.of K K) 1 = 1 := by
      change (H.map e₁).hom s * _ = _
      rw [show cK (.of K K) = 𝟙 _ from CommAlgCat.hom_ext (Algebra.ext_id _ _ _), H.map_id]
      exact mul_inv_cancel _
    rw [hsec1, inv_one] at h
    refine Eq.trans ?_ h
    refine Eq.trans ?_ (congrArg (fun ψ : H.obj (.of K K) ⟶ _ => ψ.hom n₀)
      (H.map_comp (cK B) u₁))
    rw [show cK B ≫ u₁ = 𝟙 _ from CommAlgCat.hom_ext (Algebra.ext_id _ _ _), H.map_id]
    rfl
  rw [hn₀, map_one, eq_comm, inv_mul_eq_one] at hn
  have hx : ∀ R (y : H.obj R), sec R ((φ.app R).hom y) = y := fun R y => by
    obtain ⟨f, rfl⟩ := exists_pointOf y
    have h := congrArg (H.map f).hom hn
    rwa [hnat, ← app_map, map_pointOf, Category.id_comp] at h
  have : ∀ R, IsIso (φ.app R) := fun R => by
    have : IsIso ((forget GrpCat).map (φ.app R)) := (isIso_iff_bijective _).mpr
      ⟨fun a b h => (hx R a).symm.trans ((congrArg (sec R) h).trans (hx R b)),
        fun g => ⟨sec R g, hsec R g⟩⟩
    exact isIso_of_reflects_iso _ (forget GrpCat)
  exact NatIso.isIso_of_isIso_app φ

end Closed

end AlgebraicGroup.SL2
