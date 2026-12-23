import Canon.FurtherNotions.GeometricCanonicalBasis.Perverse
import Canon.Lemmas.CategoryTheory.KrullSchmidt.LocalEnd
import Canon.Lemmas.GeometricCanonicalBasis.ConstantEnd
import Canon.Lemmas.GeometricCanonicalBasis.GenericallyLisse
import Canon.Lemmas.GeometricCanonicalBasis.HomologyLift
import Canon.Lemmas.GeometricCanonicalBasis.LisseConnected
import Canon.Lemmas.GeometricCanonicalBasis.LocallyFree
import Canon.Lemmas.GeometricCanonicalBasis.NormalCurve
import Canon.Lemmas.GeometricCanonicalBasis.Recollement.ExtendByZero
import Canon.Lemmas.GeometricCanonicalBasis.SimpleClosed
import Canon.Lemmas.GeometricCanonicalBasis.SmoothPerverse
import Mathlib.CategoryTheory.Simple
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial

/-!
# Tests for perverse sheaves

On an irreducible scheme of dimension at most one, a shift of the constant sheaf is perverse if and
only if it is the shift by the dimension. On a normal curve, such as the affine line over a field,
it is then a simple perverse sheaf. The constant sheaf on a normal surface is perverse in degree
`-2`, but no shift of the constant sheaf on the union of two planes that meet in a point is
perverse. On an irreducible curve, a lisse sheaf is perverse in degree `-1`. A constructible sheaf
with finite support, placed in degree zero, is perverse. On a point over an algebraically closed
field, the perverse sheaves are the finite sums of copies of the constant sheaf, and only the
constant sheaf is simple. On a smooth scheme of dimension `d` over such a field, with `ℓ`
invertible, every lisse sheaf is perverse in degree `-d`, and the constant sheaf is simple if the
scheme is irreducible.

Every perverse sheaf on a variety of dimension `d` is a lisse sheaf in degree `-d` on a nonempty
open part. There are no morphisms of negative degree between perverse sheaves, and a simple object
of the category of perverse sheaves is a simple perverse sheaf; on a curve, the converse also holds.
On a scheme of finite type over a field, perverse sheaves are described by the dimensions of the
points at which the cohomology sheaves do not vanish. If the complexes `i^! K` are constructible for
the closed immersions `i`, the dual condition for `K` is a condition on their stalks. On a curve,
perverse sheaves are described by their two cohomology sheaves.

Perverse sheaves restrict to open subschemes, and a complex on a closed subscheme is perverse, or
simple, if and only if its direct image is. On a curve, the extension by zero of a perverse sheaf on
an open subscheme is perverse. For the constant sheaf on the complement of a point of the affine
line, it is indecomposable, but not simple.
-/

namespace ComparisonTheorems.GeometricCanonicalBasis

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry Pretriangulated DerivedCategory
  TopologicalSpace

attribute [local instance] HasDerivedCategory.standard

variable {ℓ : ℕ} [Fact ℓ.Prime] {X : Scheme.{u}}

section Constant

/-- If a shift of the constant sheaf is perverse, then it is the shift by the dimension of the
scheme. -/
theorem eq_krullDim_of_isPerverse {d : ℕ} (hd : topologicalKrullDim X = d) {n : ℤ}
    (h : AdicComplex.IsPerverse ((AdicComplex.constant ℓ X)⟦n⟧)) : n = d := by
  have h₁ := (supportLE_constant_iff hd).1 h.supportLE
  by_contra h₂
  have : Nonempty X := by
    by_contra h
    have := not_nonempty_iff.1 h
    exact absurd (hd.symm.trans topologicalKrullDim_of_isEmpty) (by simp)
  exact not_isZero_constant_shift (ℓ := ℓ) (X := X) n ((IsZero.iff_id_eq_zero _).2
    (h.eq_zero _ (𝟙 _) (isConstructible_constant_shift n)
      ((supportLE_constant_iff hd).2 (by lia))))

/-- On an irreducible scheme of dimension `d ≤ 1`, the constant sheaf placed in degree `-d` is
perverse. -/
theorem isPerverse_constant_shift [IrreducibleSpace X] {d : ℕ} (hd : topologicalKrullDim X = d)
    (hd' : d ≤ 1) : AdicComplex.IsPerverse ((AdicComplex.constant ℓ X)⟦(d : ℤ)⟧) :=
  isPerverse_constant_curve hd hd'

/-- On the affine line over a field the constant sheaf is perverse in degree `-1` only. -/
theorem isPerverse_constant_affineLine_iff (k : Type u) [Field k] {n : ℤ} :
    AdicComplex.IsPerverse ((AdicComplex.constant ℓ (Spec (.of (Polynomial k))))⟦n⟧) ↔ n = 1 := by
  have hd : topologicalKrullDim (Spec (.of (Polynomial k))) = (1 : ℕ) := by
    refine (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _).trans ?_
    rw [Polynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add]
    rfl
  exact ⟨fun h ↦ eq_krullDim_of_isPerverse hd h, fun h ↦ h ▸ isPerverse_constant_shift hd le_rfl⟩

/-- On a normal affine curve the constant sheaf, placed in degree `-1`, is a simple perverse
sheaf. -/
theorem isSimplePerverse_constant_shift (A : Type u) [CommRing A] [IsDomain A] [IsNoetherianRing A]
    [IsIntegrallyClosed A] (hA : ringKrullDim A = 1) :
    AdicComplex.IsSimplePerverse ((AdicComplex.constant ℓ (Spec (.of A)))⟦(1 : ℤ)⟧) :=
  isSimplePerverse_constant_curve A hA

/-- On the affine line over a field the constant sheaf is a simple perverse sheaf in degree `-1`
only. -/
theorem isSimplePerverse_constant_affineLine_iff (k : Type u) [Field k] {n : ℤ} :
    AdicComplex.IsSimplePerverse ((AdicComplex.constant ℓ (Spec (.of (Polynomial k))))⟦n⟧) ↔
      n = 1 := by
  refine ⟨fun h ↦ (isPerverse_constant_affineLine_iff k).1 h.isPerverse, fun h ↦ ?_⟩
  subst h
  refine isSimplePerverse_constant_shift _ ?_
  rw [Polynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add]

/-- On the spectrum of a field the constant sheaf is perverse in degree `0` only. -/
theorem isPerverse_constant_point_iff (k : Type u) [Field k] {n : ℤ} :
    AdicComplex.IsPerverse ((AdicComplex.constant ℓ (Spec (.of k)))⟦n⟧) ↔ n = 0 := by
  have hd : topologicalKrullDim (Spec (.of k)) = (0 : ℕ) :=
    (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _).trans (ringKrullDim_eq_zero_of_field k)
  exact ⟨fun h ↦ eq_krullDim_of_isPerverse hd h,
    fun h ↦ h ▸ isPerverse_constant_shift hd zero_le_one⟩

end Constant

section Surface

/-- On a normal affine surface the constant sheaf, placed in degree `-2`, is perverse. -/
theorem isPerverse_constant_surface (A : Type u) [CommRing A] [IsDomain A] [IsNoetherianRing A]
    [IsIntegrallyClosed A] (hA : ringKrullDim A = 2) :
    AdicComplex.IsPerverse ((AdicComplex.constant ℓ (Spec (.of A)))⟦(2 : ℤ)⟧) := by
  let X := Spec (.of A)
  let P := (AdicComplex.constant ℓ X)⟦(2 : ℤ)⟧
  have hd : topologicalKrullDim X = (2 : ℕ) :=
    (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _).trans hA
  refine ⟨isConstructible_constant_shift _, (supportLE_constant_iff hd).2 (by lia),
    fun L f hL hL' ↦ ?_⟩
  have := (isIntegrallyClosed_iff_isIntegrallyClosedIn (FractionRing A)).1 ‹_›
  have := isIso_unit_app_unit (ℓ := ℓ) A (FractionRing A)
  let η : Spec (.of (FractionRing A)) ⟶ X :=
    Spec.map (CommRingCat.ofHom (algebraMap A (FractionRing A)))
  have hη : η default = genericPoint X := by
    rw [genericPoint_eq_bot_of_affine]
    exact PrimeSpectrum.ext (Ideal.comap_bot_of_injective _ (IsFractionRing.injective A _))
  have : P.IsGE (-2) := Plus.TStructure.t.isGE_shift ((Plus.singleFunctor _ 0).obj _) 0 2 (-2)
  have : P.IsLE (-2) := Plus.TStructure.t.isLE_shift ((Plus.singleFunctor _ 0).obj _) 0 2 (-2)
  have : L.IsLE (-2 + 1) := isLE_of_supportLE hL'
  have : IsIso ((AdicSheaf.pullbackPushforwardAdjunction ℓ η).unit.app
      ((Plus.homologyFunctor _ (-2)).obj P)) :=
    (NatTrans.isIso_app_iff_of_iso _ (homologyConstantIso 2)).2 ‹_›
  refine eq_zero_of_map_eq_zero (AdicSheaf.pullbackPushforwardAdjunction ℓ η)
    (AdicComplex.pullbackHomologyIso ℓ η) (-2) ?_
  have h₁ : ((AdicComplex.pullback ℓ η).obj P).IsGE (-2) :=
    isGE_obj_of_homologyIso (AdicComplex.pullbackHomologyIso ℓ η) P (-2)
  have h₂ : ((AdicComplex.pullback ℓ η).obj L).IsLE (-3) := (plus_isLE_iff _ _).2 fun i hi ↦ by
    refine IsZero.of_iso ((isZero_pullback_iff_support_ne_univ hη (hL.2 i)).2 fun h ↦ ?_)
      ((AdicComplex.pullbackHomologyIso ℓ η i).app L)
    have := hL' i 2 (by
      rw [h, ← hd]
      exact (IsHomeomorph.topologicalKrullDim_eq _ (Homeomorph.Set.univ X).isHomeomorph).ge)
    lia
  exact Plus.TStructure.t.zero _ (-3) (-2) (by lia)

/-- On the affine plane over a field the constant sheaf is perverse in degree `-2` only. -/
theorem isPerverse_constant_affinePlane_iff (k : Type u) [Field k] {n : ℤ} :
    AdicComplex.IsPerverse
      ((AdicComplex.constant ℓ (Spec (.of (MvPolynomial (Fin 2) k))))⟦n⟧) ↔ n = 2 := by
  have h : ringKrullDim (MvPolynomial (Fin 2) k) = 2 := by
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field,
      Nat.card_eq_fintype_card, Fintype.card_fin, zero_add]
    rfl
  exact ⟨fun h' ↦ eq_krullDim_of_isPerverse (d := 2)
    ((PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _).trans h) h',
      fun h' ↦ h' ▸ isPerverse_constant_surface _ h⟩

end Surface

section Connected

section Complement

variable {Z U : Scheme.{u}} {k : Type u} [Field k] (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s]
  [NoetherianSpace X] (i : Z ⟶ X) (j : U ⟶ X) [IsClosedImmersion i] [IsOpenImmersion j]
  (h : IsCompl (Set.range i) (Set.range j))
include s h

/-- If the constant sheaf on a connected scheme, placed in degree `-n`, is perverse, then the
complement of a closed subscheme of dimension at most `n - 2` is connected. -/
theorem preconnectedSpace_of_isPerverse_constant [ConnectedSpace X] {n : ℤ}
    (hX : AdicComplex.IsPerverse ((AdicComplex.constant ℓ X)⟦n⟧)) {d : ℕ}
    (hd : topologicalKrullDim Z ≤ d) (hn : d + 2 ≤ n) : PreconnectedSpace U := by
  let C := AdicComplex.constant ℓ X
  have : NoetherianSpace U := j.isOpenEmbedding.isInducing.noetherianSpace
  have := quasiCompact_of_noetherianSpace_source j
  obtain ⟨δ, hT⟩ := AdicComplex.exists_triangle_extendByZero h C
  have hB (g : ((AdicComplex.pushforward ℓ i).obj
      ((AdicComplex.pullback ℓ i).obj C))⟦(-1 : ℤ)⟧ ⟶ C) : g = 0 := by
    let e := (AdicComplex.pullbackConstantIso ℓ i).symm
    have h₁ := isConstructible_complex_of_iso e
      (isConstructible_single (isConstructible_of_iso unitIsoFree.symm (isConstructible_free _)) 0)
    have h₂ : AdicComplex.SupportLE (AdicComplex.constant ℓ Z) (-1 + n + -1) :=
      supportLE_single_iff.2 fun d' hd' ↦ by
        have : d' ≤ d := by
          exact_mod_cast (hd'.trans (topologicalKrullDim_subspace_le _ _)).trans hd
        lia
    exact (shiftFunctor _ n).map_injective ((hX.eq_zero _ _ (isConstructible_shift
      (isConstructible_shift (isConstructible_pushforward_of_isClosedImmersion i h₁) _) _)
      (supportLE_shift_iff.2 (supportLE_shift_iff.2 (supportLE_pushforward_of_isClosedImmersion i h₁
        s (supportLE_of_iso e h₂))))).trans (Functor.map_zero _ _ _).symm)
  refine preconnectedSpace_of_forall_idempotent (AdicComplex.pullbackConstantIso ℓ j) fun e he ↦ ?_
  obtain ⟨e', rfl⟩ : ∃ e' : C ⟶ C, (AdicComplex.pullback ℓ j).map e' = e := by
    let adj := AdicComplex.extendByZeroAdjunction ℓ j
    obtain ⟨e', he'⟩ := Triangle.yoneda_exact₂ _ (inv_rot_of_distTriang _ hT)
      ((adj.homEquiv _ _).symm e) (hB _)
    refine ⟨e', (adj.homEquiv _ _).symm.injective ?_⟩
    rw [he', Adjunction.homEquiv_counit]
    exact adj.counit.naturality e'
  obtain hu | hu := IsLocalRing.isUnit_or_isUnit_of_add_one (add_sub_cancel (show End C from e') 1)
  · have := (isUnit_iff_isIso e').1 hu
    exact .inr ((cancel_epi ((AdicComplex.pullback ℓ j).map e')).1
      (he.trans (Category.comp_id _).symm))
  · have : IsIso (𝟙 C - e') := (isUnit_iff_isIso _).1 hu
    refine .inl ((cancel_epi ((AdicComplex.pullback ℓ j).map (𝟙 C - e'))).1 ?_)
    rw [Functor.map_sub, CategoryTheory.Functor.map_id, Preadditive.sub_comp, Category.id_comp, he,
      sub_self, comp_zero]

end Complement

/-- Two planes, with the coordinates `X (true, i)` and `X (false, i)`, that meet in one point: no
shift of the constant sheaf on their union is perverse. -/
theorem not_isPerverse_constant_planes (k : Type u) [Field k] (n : ℤ) :
    ¬ AdicComplex.IsPerverse ((AdicComplex.constant ℓ (Spec (.of (MvPolynomial (Bool × Fin 2) k ⧸
      Ideal.span (Set.range fun p : Fin 2 × Fin 2 ↦
        (MvPolynomial.X (true, p.1) * MvPolynomial.X (false, p.2) :
          MvPolynomial (Bool × Fin 2) k))))))⟦n⟧) := fun h ↦ by
  let A := MvPolynomial (Bool × Fin 2) k ⧸ Ideal.span (Set.range fun p : Fin 2 × Fin 2 ↦
    (MvPolynomial.X (true, p.1) * MvPolynomial.X (false, p.2) : MvPolynomial (Bool × Fin 2) k))
  let x (v : Bool × Fin 2) : A := Ideal.Quotient.mk _ (MvPolynomial.X v)
  have hx (i j : Fin 2) : x (true, i) * x (false, j) = 0 :=
    (map_mul (Ideal.Quotient.mk _) _ _).symm.trans
      (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨(i, j), rfl⟩))
  -- the coordinate rings of the two planes
  let ψ (b : Bool) : A →ₐ[k] MvPolynomial (Fin 2) k := Ideal.Quotient.liftₐ _
    (MvPolynomial.aeval fun v ↦ if v.1 = b then MvPolynomial.X v.2 else 0) fun a ha ↦ by
      refine (Ideal.span_le (I := RingHom.ker _)).2 ?_ ha
      rintro _ ⟨p, rfl⟩
      cases b <;> simp
  have hψ (b : Bool) (v) : ψ b (x v) = if v.1 = b then MvPolynomial.X v.2 else 0 :=
    MvPolynomial.aeval_X _ v
  -- a prime ideal lies on the image of a closed subscheme if it contains the equations
  have hr {B : Type u} [CommRing B] [Algebra k B] (f : A →ₐ[k] B) (hf : Function.Surjective f)
      {p : PrimeSpectrum A} (g : B →ₐ[k] A ⧸ p.asIdeal)
      (h : ∀ v, g (f (x v)) = Ideal.Quotient.mk _ (x v)) :
      p ∈ Set.range (PrimeSpectrum.comap f.toRingHom) := by
    rw [range_comap_of_surjective _ _ hf]
    intro a ha
    have h' : g.comp f = Ideal.Quotient.mkₐ k p.asIdeal :=
      Ideal.Quotient.algHom_ext _ (MvPolynomial.algHom_ext h)
    have h₁ : g (f a) = Ideal.Quotient.mk _ a := DFunLike.congr_fun h' a
    have h₂ : f a = 0 := ha
    rw [h₂, map_zero] at h₁
    exact Ideal.Quotient.eq_zero_iff_mem.1 h₁.symm
  have hs (b : Bool) : Function.Surjective (ψ b) := fun y ↦ by
    have h : (ψ b).comp (MvPolynomial.aeval fun i ↦ x (b, i)) = AlgHom.id k _ :=
      MvPolynomial.algHom_ext fun i ↦ by simp [hψ]
    exact ⟨_, DFunLike.congr_fun h y⟩
  let T (b : Bool) : Set (PrimeSpectrum A) := Set.range (PrimeSpectrum.comap (ψ b).toRingHom)
  have hT (b : Bool) (p : PrimeSpectrum A) : p ∈ T b ↔ ∀ i, x (!b, i) ∈ p.asIdeal := by
    refine ⟨?_, fun h ↦ hr (ψ b) (hs b)
      (MvPolynomial.aeval fun i ↦ Ideal.Quotient.mk _ (x (b, i))) fun v ↦ ?_⟩
    · rintro ⟨q, rfl⟩ i
      change ψ b (x (!b, i)) ∈ q.asIdeal
      simp [hψ]
    · obtain ⟨c, i⟩ := v
      obtain rfl | rfl : c = b ∨ c = !b := by cases b <;> cases c <;> simp
      · simp [hψ]
      · simpa [hψ] using (Ideal.Quotient.eq_zero_iff_mem.2 (h i)).symm
  let ε : A →ₐ[k] k := (MvPolynomial.aeval 0).comp (ψ true)
  have hε : Function.Surjective ε := fun c ↦ ⟨algebraMap k A c, ε.commutes c⟩
  have hε' (v) : ε (x v) = 0 := by
    change MvPolynomial.aeval 0 (ψ true (x v)) = 0
    rw [hψ]
    split_ifs <;> simp
  have hT₁ : T true ∩ T false ⊆ Set.range (PrimeSpectrum.comap ε.toRingHom) := fun p hp ↦ by
    refine hr ε hε (Algebra.ofId k _) fun v ↦ ?_
    rw [hε', map_zero]
    refine (Ideal.Quotient.eq_zero_iff_mem.2 ?_).symm
    obtain ⟨_ | _, i⟩ := v
    exacts [(hT true p).1 hp.1 i, (hT false p).1 hp.2 i]
  have hT₂ : T true ∪ T false = Set.univ := Set.eq_univ_of_forall fun p ↦ by
    by_contra h
    simp only [Set.mem_union, hT, not_or, not_forall] at h
    obtain ⟨⟨i, hi⟩, j, hj⟩ := h
    exact (p.isPrime.mem_or_mem (hx j i ▸ zero_mem p.asIdeal)).elim hj hi
  have hT₃ (b : Bool) : IsClosed (T b) :=
    PrimeSpectrum.isClosed_range_comap_of_surjective _ _ (hs b)
  have hT₄ (b : Bool) : _root_.IsPreconnected (T b) :=
    isPreconnected_range (PrimeSpectrum.continuous_comap _)
  let X' := Spec (.of A)
  let i : Spec (.of k) ⟶ X' := Spec.map (CommRingCat.ofHom ε.toRingHom)
  have : IsClosedImmersion i := IsClosedImmersion.spec_of_surjective _ hε
  let s : X' ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k A))
  have : LocallyOfFiniteType s := (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).2
    (RingHom.finiteType_algebraMap.2 inferInstance)
  obtain ⟨U, hU⟩ := exists_isCompl_range_ι i
  have hi (b : Bool) : i default ∈ T b := (hT b _).2 fun j ↦ by
    change ε _ ∈ (default : Spec (.of k)).asIdeal
    rw [hε']
    exact zero_mem _
  have : ConnectedSpace X' :=
    { isPreconnected_univ := hT₂ ▸ (hT₄ true).union _ (hi true) (hi false) (hT₄ false)
      toNonempty := ⟨i default⟩ }
  have hn : 2 ≤ n := by
    have h₁ : (2 : ℕ) ≤ ringKrullDim A := by
      have := ringKrullDim_le_of_surjective (ψ true).toRingHom (hs true)
      rwa [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field,
        Nat.card_eq_fintype_card, Fintype.card_fin, zero_add] at this
    have h₂ := h.supportLE (-n) 2
    rw [support_eq_of_iso (homologyConstantIso n), support_unit] at h₂
    simpa using h₂ (h₁.trans ((PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim A).ge.trans
      (IsHomeomorph.topologicalKrullDim_eq _ (Homeomorph.Set.univ X').isHomeomorph).ge))
  have : PreconnectedSpace U := preconnectedSpace_of_isPerverse_constant s i U.ι hU h (d := 0)
    (by simpa using topologicalKrullDim_zero_of_discreteTopology (Spec (.of k))) (by simpa using hn)
  have hU' (b : Bool) : (Set.range U.ι ∩ T b).Nonempty := by
    refine ⟨PrimeSpectrum.comap (ψ b).toRingHom ⊥, ?_, ⟨_, rfl⟩⟩
    refine hU.compl_eq.subset fun ⟨z, hz⟩ ↦ ?_
    have h₁ : x (b, 0) ∈ (i z).asIdeal := by
      change ε _ ∈ z.asIdeal
      rw [hε']
      exact zero_mem _
    rw [hz] at h₁
    have h₂ : ψ b (x (b, 0)) = 0 := h₁
    simp [hψ] at h₂
  obtain ⟨p, hp, hp'⟩ := isPreconnected_closed_iff.1 (isPreconnected_range U.ι.continuous) _ _
    (hT₃ true) (hT₃ false) (hT₂ ▸ Set.subset_univ _) (hU' true) (hU' false)
  exact hU.disjoint.le_bot ⟨hT₁ hp', hp⟩

end Connected

section Sheaf

/-- A constructible sheaf whose support has dimension zero, placed in degree zero, is perverse. -/
theorem isPerverse_single {F : AdicSheaf ℓ X} (h : F.IsConstructible)
    (h' : topologicalKrullDim F.support ≤ 0) :
    AdicComplex.IsPerverse ((Plus.singleFunctor _ 0).obj F) where
  isConstructible := isConstructible_single h 0
  supportLE := supportLE_single_iff.2 fun d hd ↦ by simpa using hd.trans h'
  eq_zero L f _ hL := by
    have := isLE_of_supportLE hL
    exact Plus.TStructure.t.zero f (-1) 0 (by lia)

/-- On an irreducible scheme of dimension `d ≤ 1`, a lisse sheaf, that is, a locally free sheaf of
finite rank, is perverse in degree `-d`. -/
theorem isPerverse_locallyFree_curve [IrreducibleSpace X] {d : ℕ} (hd : topologicalKrullDim X = d)
    (hd' : d ≤ 1) {F : AdicSheaf ℓ X} (q : SheafOfModules.LocalGeneratorsData.{u + 1} F)
    [q.IsLocallyFreeData] [q.IsFiniteType] :
    AdicComplex.IsPerverse ((Plus.singleFunctor _ (-d)).obj F) := by
  have hF : F.IsLisse := isLisse_iff_exists_isLocallyFreeData.2 ⟨q, ‹_›, ‹_›⟩
  refine ⟨isConstructible_single (isConstructible_of_isLisse hF) _,
    supportLE_single_iff.2 fun d' hd' ↦ ?_, fun L f hL hL' ↦ ?_⟩
  · have : d' ≤ d := by exact_mod_cast (hd'.trans (topologicalKrullDim_subspace_le _ _)).trans hd.le
    lia
  · have := isLE_of_supportLE hL'
    have : L.IsLE (-d) := Plus.TStructure.t.isLE_of_le L (-1) (-d) (by lia)
    refine plus_eq_zero_of_homologyMap_eq_zero (-d) f ?_
    rw [← cancel_mono (homologySingleIso F (-d)).hom, zero_comp]
    refine eq_zero_of_isLisse hF (fun h ↦ ?_) _
    have h' := hL' (-d) d (by
      rw [h, ← hd]
      exact (IsHomeomorph.topologicalKrullDim_eq _ (Homeomorph.Set.univ X).isHomeomorph).ge)
    lia

/-- A sum of copies of the constant sheaf on a nonempty scheme is perverse only if it is finite. -/
theorem finite_of_isPerverse_free [Nonempty X] {I : Type (u + 1)} {n : ℤ}
    (h : AdicComplex.IsPerverse
      ((Plus.singleFunctor (AdicSheaf ℓ X) n).obj (SheafOfModules.free I))) : Finite I :=
  finite_of_isConstructible_free
    (isConstructible_of_iso (homologySingleIso _ n) (h.isConstructible.2 n))

end Sheaf

section Smooth

variable {k : Type u} [Field k] [IsAlgClosed k] (hℓ : (ℓ : k) ≠ 0) {d : ℕ} (s : X ⟶ Spec (.of k))
  [SmoothOfRelativeDimension d s] [CompactSpace X]

include hℓ s

/-- On a smooth scheme of dimension `d` over an algebraically closed field in which `ℓ` is
invertible, a lisse sheaf, that is, a locally free sheaf of finite rank, is perverse in degree
`-d`. -/
theorem isPerverse_locallyFree_smooth {F : AdicSheaf ℓ X}
    (q : SheafOfModules.LocalGeneratorsData.{u + 1} F) [q.IsLocallyFreeData] [q.IsFiniteType] :
    AdicComplex.IsPerverse ((Plus.singleFunctor _ (-d)).obj F) :=
  isPerverse_of_iso (((Plus.singleFunctors _).shiftIso (d : ℤ) (-d) 0 (by lia)).app F)
    (isPerverse_of_isLisse hℓ s (isLisse_iff_exists_isLocallyFreeData.2 ⟨q, ‹_›, ‹_›⟩))

/-- On an irreducible smooth scheme of dimension `d` over an algebraically closed field in which `ℓ`
is invertible, the constant sheaf is a simple perverse sheaf in degree `-d` only. -/
theorem isSimplePerverse_constant_smooth_iff [IrreducibleSpace X] {n : ℤ} :
    AdicComplex.IsSimplePerverse ((AdicComplex.constant ℓ X)⟦n⟧) ↔ n = d :=
  ⟨fun h ↦ eq_krullDim_of_isPerverse (topologicalKrullDim_of_smoothOfRelativeDimension s d)
    h.isPerverse, fun h ↦ h ▸ isSimplePerverse_constant_smooth hℓ s⟩

end Smooth

section Degrees

variable {K : AdicComplex ℓ X}

/-- A perverse sheaf on a scheme of dimension at most `d` has cohomology in the degrees from `-d` to
`0` only. -/
theorem isZero_homology_of_isPerverse {d : ℕ} (hd : topologicalKrullDim X ≤ d) (h : K.IsPerverse)
    {i : ℤ} (hi : i < -d ∨ 0 < i) : IsZero ((Plus.homologyFunctor _ i).obj K) :=
  hi.elim ((plus_isGE_iff K _).1 (isGE_of_isPerverse hd h) i)
    ((plus_isLE_iff K 0).1 (isLE_of_supportLE h.supportLE) i)

/-- On a nonempty open part of a variety of dimension `d`, every perverse sheaf is a lisse sheaf,
that is, a locally free sheaf of finite rank, in degree `-d`. -/
theorem exists_locallyFree_of_isPerverse [IsIntegral X] {d : ℕ} (hd : topologicalKrullDim X = d)
    (hK : K.IsPerverse) : ∃ U : X.Opens, genericPoint X ∈ U ∧ ∃ F : AdicSheaf ℓ U,
      (∃ q : SheafOfModules.LocalGeneratorsData.{u + 1} F,
        q.IsLocallyFreeData ∧ q.IsFiniteType) ∧
      Nonempty ((AdicComplex.pullback ℓ U.ι).obj K ≅ (Plus.singleFunctor _ (-d)).obj F) := by
  obtain ⟨U, hU, h⟩ := hK.isConstructible.exists_isLisse_pullback
  let L := (AdicComplex.pullback ℓ U.ι).obj K
  have : Nonempty U := ⟨⟨_, hU⟩⟩
  have : IsIntegral U := isIntegral_of_isOpenImmersion U.ι
  have : L.IsGE (-d) := (plus_isGE_iff _ _).2 fun i hi ↦ (Functor.map_isZero _
    (isZero_homology_of_isPerverse hd.le hK (.inl hi))).of_iso
      ((AdicComplex.pullbackHomologyIso ℓ U.ι i).app K)
  have : L.IsLE (-d) := (plus_isLE_iff _ _).2 fun i hi ↦ by
    refine (IsZero.iff_id_eq_zero _).2 (eq_zero_of_isLisse (h.2 i) (fun hs ↦ ?_) _)
    have hg : genericPoint X ∈ AdicSheaf.support ((Plus.homologyFunctor _ i).obj K) :=
      support_pullback_subset U.ι ((support_eq_of_iso
        ((AdicComplex.pullbackHomologyIso ℓ U.ι i).app K)).subset (hs.ge (Set.mem_univ ⟨_, hU⟩)))
    have h' := hK.supportLE i d (by
      rw [Set.eq_univ_of_forall fun x ↦ (genericPoint_specializes x).mem_closed isClosed_support hg,
        ← hd]
      exact (IsHomeomorph.topologicalKrullDim_eq _ (Homeomorph.Set.univ X).isHomeomorph).ge)
    lia
  obtain ⟨F, ⟨e⟩⟩ := exists_iso_plusSingleFunctor_obj L (-d)
  exact ⟨U, hU, F, isLisse_iff_exists_isLocallyFreeData.1 (isLisse_of_iso
    ((Plus.homologyFunctor _ _).mapIso e ≪≫ homologySingleIso F (-d)) (h.2 (-d))), ⟨e⟩⟩

/-- The description of perverse sheaves by points, for schemes of finite type over a field: the
`i`-th cohomology sheaf of `K` is zero at the points of dimension larger than `-i`, and there are no
morphisms to `K` from the constructible complexes `L` whose `i`-th cohomology sheaf is zero at the
points of dimension at least `-i`. -/
theorem isPerverse_iff_forall_pointDim {k : Type u} [Field k] (f : X ⟶ Spec (.of k))
    [LocallyOfFiniteType f] [NoetherianSpace X] :
    K.IsPerverse ↔ K.IsConstructible ∧
      (∀ (i : ℤ) (x : X), -i < pointDim x → IsZero ((AdicSheaf.pullback ℓ
        (X.fromSpecResidueField x)).obj ((Plus.homologyFunctor _ i).obj K))) ∧
      ∀ (L : AdicComplex ℓ X) (g : L ⟶ K), L.IsConstructible →
        (∀ (i : ℤ) (x : X), -i ≤ pointDim x → IsZero ((AdicSheaf.pullback ℓ
          (X.fromSpecResidueField x)).obj ((Plus.homologyFunctor _ i).obj L))) → g = 0 := by
  have h₀ {L : AdicComplex ℓ X} (hL : L.IsConstructible) := supportLE_iff_forall f hL (n := 0)
  have h₁ {L : AdicComplex ℓ X} (hL : L.IsConstructible) := supportLE_iff_forall f hL (n := -1)
  refine ⟨fun h ↦ ⟨h.1, fun i x hx ↦ (h₀ h.1).1 h.2 i x (by lia), fun L g hL hL' ↦
    h.3 L g hL ((h₁ hL).2 fun i x hx ↦ hL' i x (by lia))⟩, fun h ↦
      ⟨h.1, (h₀ h.1).2 fun i x hx ↦ h.2.1 i x (by lia), fun L g hL hL' ↦
        h.2.2 L g hL fun i x hx ↦ (h₁ hL).1 hL' i x (by lia)⟩⟩

/-- The two conditions at the points `x` of a scheme of finite type over a field: `i_x^* K` lies in
degrees at most `-dim x`, and `i_x^! K` in degrees at least `-dim x`. The second complex is the
stalk of `i^! K` at the generic point, where `i` is the inclusion of the closure of `x`. The
complexes `i^! K` are assumed to be constructible. -/
theorem isPerverse_iff_forall_upperShriek {k : Type u} [Field k] (f : X ⟶ Spec (.of k))
    [LocallyOfFiniteType f] [IsNoetherian X] (hK : K.IsConstructible)
    (h : ∀ {Z : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i] [IsIntegral Z],
      ((AdicComplex.upperShriek ℓ i).obj K).IsConstructible) :
    K.IsPerverse ↔
      (∀ (x : X) (n : ℤ), -pointDim x < n → IsZero ((AdicSheaf.pullback ℓ
        (X.fromSpecResidueField x)).obj ((Plus.homologyFunctor _ n).obj K))) ∧
      ∀ {Z : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i] [IsIntegral Z] (n : ℤ),
        n < -pointDim (genericPoint Z) → IsZero ((AdicSheaf.pullback ℓ
          (Z.fromSpecResidueField (genericPoint Z))).obj
            ((Plus.homologyFunctor _ n).obj ((AdicComplex.upperShriek ℓ i).obj K))) := by
  have h₀ := supportLE_iff_forall f hK (n := 0)
  refine ⟨fun h' ↦ ⟨fun x n hn ↦ h₀.1 h'.supportLE n x (by lia), fun {Z} i _ _ n hn ↦ ?_⟩,
    fun h' ↦ isPerverse_of_isCostalkGE f hK (h₀.2 fun n x hn ↦ h'.1 x n (by lia)) fun x ↦ ?_⟩
  · exact Functor.map_isZero _ ((plus_isGE_iff _ _).1 (h'.isGE_upperShriek f i
      (natCast_pointDim_eq (i ≫ f) genericPoint_specializes).ge (h i)) n hn)
  · obtain ⟨Z, i, _, _, hi⟩ := Scheme.exists_isClosedImmersion_range_eq_closure x
    obtain rfl : i (genericPoint Z) = x := ((genericPoint_spec Z).image i.continuous).eq (by
      rw [Set.image_univ, hi, closure_closure]
      exact isGenericPoint_closure)
    rw [pointDim_apply_eq f]
    exact isCostalkGE_of_isConstructible i (h i) (h'.2 i)

/-- A dimension is at most `0` if all natural numbers below it are. -/
theorem krullDim_le_zero_of_forall {D : WithBot ℕ∞} (h : ∀ d : ℕ, d ≤ D → (d : ℤ) ≤ 0) : D ≤ 0 :=
  (ENat.WithBot.lt_add_one_iff (m := 0)).1 (lt_of_not_ge fun h' ↦ by
    simpa using h 1 (by simpa using h'))

open Plus.TStructure in
/-- On a curve, a constructible complex is perverse if and only if its cohomology is in the degrees
`-1` and `0`, the cohomology sheaf in degree `0` has finite support, and that in degree `-1` has no
nonzero subsheaf with finite support. -/
theorem isPerverse_curve_iff (hd : topologicalKrullDim X ≤ (1 : ℕ)) (hK : K.IsConstructible) :
    K.IsPerverse ↔ (∀ i, i < -1 ∨ 0 < i → IsZero ((Plus.homologyFunctor _ i).obj K)) ∧
      topologicalKrullDim (AdicSheaf.support ((Plus.homologyFunctor _ 0).obj K)) ≤ 0 ∧
      ∀ (G : AdicSheaf ℓ X) (f : G ⟶ (Plus.homologyFunctor _ (-1)).obj K), G.IsConstructible →
        topologicalKrullDim G.support ≤ 0 → f = 0 := by
  refine ⟨fun h ↦ ⟨fun i hi ↦ isZero_homology_of_isPerverse hd h (by simpa using hi),
    krullDim_le_zero_of_forall fun d hd' ↦ by simpa using h.supportLE 0 d hd', fun G f hG hG' ↦ ?_⟩,
    fun ⟨h₁, h₂, h₃⟩ ↦ ⟨hK, fun i d hi ↦ ?_, fun L f hL hL' ↦ ?_⟩⟩
  · have : K.IsGE (-1) := isGE_of_isPerverse hd h
    have : ((t.truncLT 0).obj K).IsLE (-1) := t.isLE_truncLT_obj K 0 (-1) (by decide)
    let H := Plus.homologyFunctor (AdicSheaf ℓ X) (-1)
    let ι := (t.truncLTι 0).app K
    have hι : IsIso (H.map ι) := isIso_homologyMap_truncLTι K (by decide)
    let S := (Plus.singleFunctor (AdicSheaf ℓ X) (-1)).obj G
    let e : H.obj S ≅ G := homologySingleIso G (-1)
    obtain ⟨g, hg⟩ := exists_homologyMap_eq (K := S) (L := (t.truncLT 0).obj K) (-1)
      (e.hom ≫ f ≫ inv (H.map ι))
    have h₁ : H.map (g ≫ ι) = 0 := by
      rw [h.eq_zero _ (g ≫ ι) (isConstructible_single hG (-1)) (supportLE_single_iff.2 fun d hd ↦ by
        have : d ≤ 0 := by exact_mod_cast hd.trans hG'
        simpa using this), H.map_zero]
    have h₂ : H.map (g ≫ ι) = e.hom ≫ f := by rw [H.map_comp, hg]; simp
    exact (cancel_epi e.hom).1 ((h₂.symm.trans h₁).trans comp_zero.symm)
  · have hi' : ¬ (i < -1 ∨ 0 < i) := fun hi' ↦ by
      have := Set.isEmpty_coe_sort.2 (support_eq_empty_iff.2 (h₁ i hi'))
      rw [topologicalKrullDim_of_isEmpty] at hi
      simp at hi
    obtain rfl | rfl : i = -1 ∨ i = 0 := by lia
    · have : d ≤ 1 := by exact_mod_cast (hi.trans (topologicalKrullDim_subspace_le _ _)).trans hd
      lia
    · have : d ≤ 0 := by exact_mod_cast hi.trans h₂
      lia
  · have : K.IsGE (-1) := (plus_isGE_iff K _).2 fun i hi ↦ h₁ i (.inl hi)
    have : L.IsLE (-1) := isLE_of_supportLE hL'
    exact plus_eq_zero_of_homologyMap_eq_zero (-1) f (h₃ _ _ (hL.2 _)
      (krullDim_le_zero_of_forall fun d hd' ↦ by simpa using hL' (-1) d hd'))

end Degrees

section Point

variable {k : Type u} [Field k]

/-- A constructible complex on a point is perverse if and only if its cohomology is in degree
zero. -/
theorem isPerverse_point_iff_forall {K : AdicComplex ℓ (Spec (.of k))} (hK : K.IsConstructible) :
    K.IsPerverse ↔ ∀ i ≠ 0, IsZero ((Plus.homologyFunctor _ i).obj K) := by
  rw [isPerverse_point_iff, plus_isLE_iff, plus_isGE_iff]
  exact ⟨fun h i hi ↦ hi.lt_or_gt.elim (h.2.2 i) (h.2.1 i), fun h ↦
    ⟨hK, fun i hi ↦ h i hi.ne', fun i hi ↦ h i hi.ne⟩⟩

/-- Over an algebraically closed field, the perverse sheaves on a point are the finite sums of
copies of the constant sheaf, and only the constant sheaf is simple. -/
theorem isPerverse_and_isSimplePerverse_point_iff [IsAlgClosed k]
    {K : AdicComplex ℓ (Spec (.of k))} :
    (K.IsPerverse ↔ ∃ (I : Type (u + 1)) (_ : Finite I),
      Nonempty (K ≅ (Plus.singleFunctor (AdicSheaf ℓ _) 0).obj (SheafOfModules.free I))) ∧
    (K.IsSimplePerverse ↔ Nonempty (K ≅ AdicComplex.constant ℓ _)) :=
  ⟨isPerverse_point_iff_exists_iso_free, isSimplePerverse_point_iff⟩

end Point

section Hom

variable {P Q : AdicComplex ℓ X}

/-- There are no morphisms of negative degree between perverse sheaves. -/
theorem eq_zero_of_isPerverse (hP : P.IsPerverse) (hQ : Q.IsPerverse) {n : ℤ} (hn : 0 < n)
    (f : P⟦n⟧ ⟶ Q) : f = 0 :=
  hQ.eq_zero _ f (isConstructible_shift hP.isConstructible n)
    (supportLE_shift_iff.2 (supportLE_mono (by lia) hP.supportLE))

/-- A nonzero perverse sheaf has no other perverse shift. -/
theorem eq_zero_of_isPerverse_shift (hP : P.IsPerverse) (hP' : ¬ IsZero P) {n : ℤ}
    (h : AdicComplex.IsPerverse (P⟦n⟧)) : n = 0 :=
  eq_of_isPerverse_shift hP' h (isPerverse_of_iso ((shiftFunctorZero _ ℤ).symm.app P) hP)

/-- In a short exact sequence of perverse sheaves the first morphism is a monomorphism. -/
theorem eq_zero_of_comp_eq_zero {A B C : AdicComplex ℓ X} {f : A ⟶ P} {g : P ⟶ B}
    {h : B ⟶ A⟦(1 : ℤ)⟧} (hT : Triangle.mk f g h ∈ distTriang (AdicComplex ℓ X))
    (hB : B.IsPerverse) (hC : C.IsPerverse) (c : C ⟶ A) (hc : c ≫ f = 0) : c = 0 := by
  obtain ⟨d, hd⟩ := Triangle.coyoneda_exact₁ _ hT ((shiftFunctor _ (1 : ℤ)).map c)
    ((Functor.map_comp _ _ _).symm.trans ((congrArg _ hc).trans (Functor.map_zero _ _ _)))
  have hd' : d = 0 := eq_zero_of_isPerverse hC hB one_pos d
  subst hd'
  exact (shiftFunctor _ (1 : ℤ)).map_injective
    (hd.trans (zero_comp.trans (Functor.map_zero _ _ _).symm))

/-- A simple object of the category of perverse sheaves is a simple perverse sheaf. -/
theorem isSimplePerverse_of_simple
    (P : ObjectProperty.FullSubcategory (AdicComplex.IsPerverse (ℓ := ℓ) (X := X))) [Simple P] :
    P.obj.IsSimplePerverse where
  isPerverse := P.property
  not_isZero h := Simple.not_isZero P
    ((IsZero.iff_id_eq_zero P).2 (ObjectProperty.hom_ext _ (h.eq_of_src _ _)))
  isZero_or_isZero {A B} f g h hT hA hB := by
    let A' : ObjectProperty.FullSubcategory (AdicComplex.IsPerverse (ℓ := ℓ) (X := X)) := ⟨A, hA⟩
    let f' : A' ⟶ P := ObjectProperty.homMk f
    have : Mono f' := Preadditive.mono_of_cancel_zero _ fun {C} c hc ↦
      ObjectProperty.hom_ext _ (eq_zero_of_comp_eq_zero hT hB C.property c.hom
        (congrArg InducedCategory.Hom.hom hc))
    by_cases hf : f' = 0
    · have : 𝟙 A' = 0 := by rw [← cancel_mono f', hf, comp_zero, comp_zero]
      exact .inl ((IsZero.iff_id_eq_zero _).2 (congrArg InducedCategory.Hom.hom this))
    · have := isIso_of_mono_of_nonzero hf
      exact .inr ((Triangle.isZero₃_iff_isIso₁ _ hT).2
        (inferInstanceAs (IsIso ((ObjectProperty.ι _).map f'))))

end Hom

section Simple

variable {P Q : AdicComplex ℓ X}

/-- There are no simple perverse sheaves on the empty scheme. -/
theorem nonempty_of_isSimplePerverse (h : P.IsSimplePerverse) : Nonempty X := by
  by_contra hX
  have := not_nonempty_iff.1 hX
  exact h.not_isZero ((plus_isZero_iff P).2 fun n ↦
    support_eq_empty_iff.1 (Set.eq_empty_of_isEmpty _))

/-- If a shift of the constant sheaf is a simple perverse sheaf, then it is the shift by the
dimension of the scheme. -/
theorem eq_krullDim_of_isSimplePerverse {d : ℕ} (hd : topologicalKrullDim X = d) {n : ℤ}
    (h : AdicComplex.IsSimplePerverse ((AdicComplex.constant ℓ X)⟦n⟧)) : n = d :=
  eq_krullDim_of_isPerverse hd h.isPerverse

/-- A simple perverse sheaf is not a direct sum of two nonzero perverse sheaves. -/
theorem isZero_or_isZero_of_biprod (hP : P.IsPerverse) (hQ : Q.IsPerverse)
    (h : AdicComplex.IsSimplePerverse (P ⊞ Q)) : IsZero P ∨ IsZero Q :=
  h.isZero_or_isZero _ _ _ (binaryBiproductTriangle_distinguished P Q) hP hQ

/-- A sum of several copies of the constant sheaf on a nonempty scheme is not simple. -/
theorem subsingleton_of_isSimplePerverse_free [Nonempty X] {I : Type (u + 1)} {n : ℤ}
    (h : AdicComplex.IsSimplePerverse
      ((Plus.singleFunctor (AdicSheaf ℓ X) n).obj (SheafOfModules.free I))) : Subsingleton I := by
  classical
  have := finite_of_isPerverse_free h.isPerverse
  refine ⟨fun i j ↦ ?_⟩
  by_contra hij
  let S : Set I := {i}
  let T : Type (u + 1) := S
  let T' : Type (u + 1) := (Sᶜ : Set I)
  have : Nonempty T := ⟨⟨i, rfl⟩⟩
  have : Nonempty T' := ⟨⟨j, fun h ↦ hij h.symm⟩⟩
  let F := Plus.singleFunctor (AdicSheaf ℓ X) n
  have := preservesBinaryBiproducts_of_preservesBiproducts F
  have e : F.obj (SheafOfModules.free I) ≅
      F.obj (SheafOfModules.free T) ⊞ F.obj (SheafOfModules.free T') :=
    F.mapIso (SheafOfModules.freeFunctor.mapIso (Equiv.Set.sumCompl S).symm.toIso ≪≫
      (SheafOfModules.freeSumIso T T').symm ≪≫ (biprod.isoCoprod _ _).symm) ≪≫ F.mapBiprod _ _
  have h₁ := isSimplePerverse_of_iso e h
  have h₂ : AdicComplex.IsPerverse (F.obj (SheafOfModules.free T)) :=
    isPerverse_of_retract h₁.isPerverse (isConstructible_single (isConstructible_free T) n)
      ⟨biprod.inl, biprod.fst, biprod.inl_fst⟩
  have h₃ : AdicComplex.IsPerverse (F.obj (SheafOfModules.free T')) :=
    isPerverse_of_retract h₁.isPerverse (isConstructible_single (isConstructible_free T') n)
      ⟨biprod.inr, biprod.snd, biprod.inr_snd⟩
  exact (isZero_or_isZero_of_biprod h₂ h₃ h₁).elim (not_isZero_free n) (not_isZero_free n)

end Simple

section Curve

variable [NoetherianSpace X] (hd : topologicalKrullDim X ≤ (1 : ℕ))
include hd

/-- On a curve, the cone of a monomorphism of perverse sheaves is perverse. -/
theorem isPerverse_of_forall_eq_zero {A P C : AdicComplex ℓ X} {f : A ⟶ P} {g : P ⟶ C}
    {h : C ⟶ A⟦(1 : ℤ)⟧} (hT : Triangle.mk f g h ∈ distTriang (AdicComplex ℓ X))
    (hA : A.IsPerverse) (hP : P.IsPerverse)
    (hf : ∀ (Q : AdicComplex ℓ X) (m : Q ⟶ A), Q.IsPerverse → m ≫ f = 0 → m = 0) :
    C.IsPerverse := by
  let H (i : ℤ) := Plus.homologyFunctor (AdicSheaf ℓ X) i
  have hA₁ : A.IsGE (-1) := isGE_of_isPerverse hd hA
  have hP₁ : P.IsGE (-1) := isGE_of_isPerverse hd hP
  have hA₂ := (isPerverse_curve_iff hd hA.isConstructible).1 hA
  have hP₂ := (isPerverse_curve_iff hd hP.isConstructible).1 hP
  have h₁ : Mono ((H (-1)).map f) := by
    let N := kernel ((H (-1)).map f)
    have hN : N.IsConstructible := .kernel _ (hA.isConstructible.2 (-1)) (hP.isConstructible.2 (-1))
    have hN' : AdicComplex.IsPerverse ((Plus.singleFunctor _ (-1)).obj N) := by
      refine (isPerverse_curve_iff hd (isConstructible_single hN (-1))).2
        ⟨fun i hi ↦ isZero_homology_single _ (by lia), ?_, fun G t hG hG' ↦ ?_⟩
      · rw [support_eq_empty_iff.2 (isZero_homology_single N (by decide)),
          topologicalKrullDim_of_isEmpty]
        exact bot_le
      · rw [← cancel_mono ((homologySingleIso N (-1)).hom ≫ kernel.ι ((H (-1)).map f)), zero_comp]
        exact hA₂.2.2 G _ hG hG'
    let e := homologySingleIso N (-1)
    obtain ⟨m, hm⟩ := exists_homologyMap_eq_of_isGE (L := A) (-1)
      (e.hom ≫ kernel.ι ((H (-1)).map f))
    have hm' : m = 0 := hf _ m hN' (plus_eq_zero_of_homologyMap_eq_zero (-1) _ (by
      rw [Functor.map_comp, hm, Category.assoc, kernel.condition, comp_zero]))
    rw [hm', Functor.map_zero] at hm
    exact Preadditive.mono_of_kernel_zero ((cancel_epi e.hom).1 (hm.symm.trans comp_zero.symm))
  have hC : C.IsConstructible :=
    ObjectProperty.ext_of_isTriangulatedClosed₃ _ _ hT hA.isConstructible hP.isConstructible
  have h₂ {i : ℤ} (hi : i ≠ -1) : Epi ((H i).map g) := by
    refine ((H 0).homologySequence_epi_shift_map_mor₂_iff _ hT i (i + 1) rfl).2
      (((H 0).homologySequence_mono_shift_map_mor₁_iff _ hT i (i + 1) rfl).1 ?_)
    by_cases hi' : i + 1 = -1
    · exact (congrArg (fun i ↦ Mono ((H i).map f)) hi').mpr h₁
    · exact ⟨fun _ _ _ ↦ (hA₂.1 (i + 1) (by lia)).eq_of_tgt _ _⟩
  have h₃ (i : ℤ) (hi : i < -1 ∨ 0 < i) : IsZero ((H i).obj C) :=
    have := h₂ (i := i) (by lia)
    IsZero.of_epi ((H i).map g) (hP₂.1 i hi)
  refine (isPerverse_curve_iff hd hC).2 ⟨h₃, ?_, fun T t hT₀ hT₁ ↦ ?_⟩
  · refine (Topology.IsEmbedding.inclusion fun x hx ↦ ?_).isInducing.topologicalKrullDim_le.trans
      hP₂.2.1
    obtain hx | hx := support_subset_of_exact ((H 0).homologySequence_exact₃ _ hT 0 1 (by lia)) hx
    exacts [hx, ((support_eq_empty_iff.2 (hA₂.1 1 (by lia))).subset hx).elim]
  · have hC₁ : C.IsGE (-1) := (plus_isGE_iff C _).2 fun i hi ↦ h₃ i (.inl hi)
    let e := homologySingleIso T (-1)
    obtain ⟨m, hm⟩ := exists_homologyMap_eq_of_isGE (L := C) (-1) (e.hom ≫ t)
    let S : AdicComplex ℓ X := (Plus.singleFunctor _ (-1)).obj T
    have hS : S.IsConstructible := isConstructible_single hT₀ (-1)
    have hS' : S.SupportLE (-1) := supportLE_single_iff.2 fun d hd ↦ by
      have : d ≤ 0 := by exact_mod_cast hd.trans hT₁
      lia
    let b : (S⟦(-1 : ℤ)⟧)⟦(1 : ℤ)⟧ ≅ S := (shiftFunctorCompIsoId _ (-1) 1 (by lia)).app S
    obtain ⟨m', hm'⟩ := (shiftFunctor _ (1 : ℤ)).map_surjective (b.hom ≫ m ≫ h)
    have h₄ : m' = 0 := by
      refine hf _ m' ⟨isConstructible_shift hS _, supportLE_shift_iff.2 hS', fun L u _ hL ↦ ?_⟩ ?_
      · have : L.IsLE (-1) := isLE_of_supportLE hL
        have : Plus.IsGE (S⟦(-1 : ℤ)⟧) 0 := Plus.TStructure.t.isGE_shift S (-1) (-1) 0
        exact Plus.TStructure.t.zero u (-1) 0 (by lia)
      · refine (shiftFunctor _ (1 : ℤ)).map_injective ?_
        rw [Functor.map_comp, hm', Category.assoc, Category.assoc, Functor.map_zero]
        exact (congrArg (b.hom ≫ m ≫ ·) (comp_distTriang_mor_zero₃₁ _ hT)).trans
          ((congrArg (b.hom ≫ ·) comp_zero).trans comp_zero)
    have h₅ : m ≫ h = 0 := (cancel_epi b.hom).1
      (hm'.symm.trans (by rw [h₄, Functor.map_zero, comp_zero]))
    obtain ⟨m'', hm''⟩ : ∃ m'' : S ⟶ P, m = m'' ≫ g := Triangle.coyoneda_exact₃ _ hT m h₅
    rw [hm'', hP.eq_zero S m'' hS hS', zero_comp, Functor.map_zero] at hm
    exact (cancel_epi e.hom).1 (hm.symm.trans comp_zero.symm)

/-- On a curve, the simple perverse sheaves are the simple objects of the category of perverse
sheaves. -/
theorem isSimplePerverse_iff_simple
    (P : ObjectProperty.FullSubcategory (AdicComplex.IsPerverse (ℓ := ℓ) (X := X))) :
    P.obj.IsSimplePerverse ↔ Simple P := by
  refine ⟨fun h ↦ ⟨fun {A} f hf ↦ ⟨fun hf₀ hf₁ ↦ ?_, fun hf' ↦ ?_⟩⟩,
    fun _ ↦ isSimplePerverse_of_simple P⟩
  · have : 𝟙 P = 0 := (IsIso.inv_hom_id f).symm.trans ((congrArg _ hf₁).trans comp_zero)
    exact h.not_isZero ((IsZero.iff_id_eq_zero _).2 (congrArg InducedCategory.Hom.hom this))
  · obtain ⟨C, g, h', hT⟩ := distinguished_cocone_triangle f.hom
    have hC := isPerverse_of_forall_eq_zero hd hT A.property P.property fun Q m hQ hm ↦ by
      let Q' : ObjectProperty.FullSubcategory (AdicComplex.IsPerverse (ℓ := ℓ) (X := X)) := ⟨Q, hQ⟩
      let m' : Q' ⟶ A := ObjectProperty.homMk m
      have : m' = 0 := (cancel_mono f).1 ((ObjectProperty.hom_ext _ hm).trans zero_comp.symm)
      exact congrArg InducedCategory.Hom.hom this
    obtain hz | hz := h.isZero_or_isZero _ _ _ hT A.property hC
    · exact absurd (ObjectProperty.hom_ext _ (hz.eq_of_src _ _)) hf'
    · have : IsIso ((ObjectProperty.ι _).map f) := (Triangle.isZero₃_iff_isIso₁ _ hT).1 hz
      exact isIso_of_reflects_iso f (ObjectProperty.ι _)

end Curve

section Subschemes

variable {Y : Scheme.{u}} {k : Type u} [Field k] (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s]
  [NoetherianSpace X]
include s

/-- Extensions of perverse sheaves are perverse. -/
theorem isTriangulatedClosed₂_isPerverse :
    ObjectProperty.IsTriangulatedClosed₂ (AdicComplex.IsPerverse (ℓ := ℓ) (X := X)) :=
  ⟨fun _ hT hA hB ↦ ObjectProperty.le_isoClosure _ _ (isPerverse_of_distTriang s hT hA hB)⟩

/-- Perverse sheaves restrict to perverse sheaves on open subschemes. -/
theorem isPerverse_pullback_opens {K : AdicComplex ℓ X} (hK : K.IsPerverse) (U : X.Opens) :
    AdicComplex.IsPerverse ((AdicComplex.pullback ℓ U.ι).obj K) :=
  have : NoetherianSpace U := U.ι.isOpenEmbedding.isInducing.noetherianSpace
  have := quasiCompact_of_noetherianSpace_source U.ι
  hK.pullback_of_isOpenImmersion s U.ι

/-- A complex on a closed subscheme is perverse, or a simple perverse sheaf, if and only if its
direct image is. -/
theorem isPerverse_and_isSimplePerverse_pushforward_iff (i : Y ⟶ X) [IsClosedImmersion i]
    {K : AdicComplex ℓ Y} :
    (AdicComplex.IsPerverse ((AdicComplex.pushforward ℓ i).obj K) ↔ K.IsPerverse) ∧
      (AdicComplex.IsSimplePerverse ((AdicComplex.pushforward ℓ i).obj K) ↔ K.IsSimplePerverse) :=
  ⟨isPerverse_pushforward_iff s i, isSimplePerverse_pushforward_iff s i⟩

/-- The extension by zero of a perverse sheaf on an open part of a curve is perverse. -/
theorem isPerverse_extendByZero_curve (hd : topologicalKrullDim X ≤ (1 : ℕ)) (j : Y ⟶ X)
    [IsOpenImmersion j] [QuasiCompact j] {K : AdicComplex ℓ Y} (hK : K.IsPerverse) :
    AdicComplex.IsPerverse ((AdicComplex.extendByZero ℓ j).obj K) where
  isConstructible := isConstructible_extendByZero j hK.isConstructible
  supportLE := supportLE_extendByZero j hK.isConstructible s hK.supportLE
  eq_zero L f hL hL' := by
    let E := (AdicComplex.extendByZero ℓ j).obj K
    let H := (Plus.homologyFunctor _ (-1)).obj E
    let adj := AdicSheaf.pullbackPushforwardAdjunction ℓ j
    have : K.IsGE (-1) := isGE_of_isPerverse
      ((j.isOpenEmbedding.isInducing.topologicalKrullDim_le).trans hd) hK
    have : L.IsLE (-1) := isLE_of_supportLE hL'
    obtain ⟨Z, i, _, h⟩ := exists_isCompl_range j
    have h₁ : (AdicComplex.pullback ℓ j).map f = 0 := by
      let e := (asIso (AdicComplex.extendByZeroAdjunction ℓ j).unit).app K
      exact (isPerverse_of_iso e hK).eq_zero _ ((AdicComplex.pullback ℓ j).map f) (hL.pullback j)
        (supportLE_pullback_of_isImmersion s j hL')
    have h₂ : Mono (adj.unit.app H) := by
      refine Preadditive.mono_of_isZero_kernel _ (isZero_of_isCompl h ?_ ?_)
      · refine IsZero.of_mono ((AdicSheaf.pullback ℓ i).map (kernel.ι (adj.unit.app H))) ?_
        exact ((Plus.homologyFunctor _ (-1)).map_isZero ((isRecollement h).isZero_obj_leftAdjoint
          (AdicComplex.extendByZeroAdjunction ℓ j) K)).of_iso
            ((AdicComplex.pullbackHomologyIso ℓ i (-1)).symm.app E)
      · refine IsZero.of_mono_eq_zero ((AdicSheaf.pullback ℓ j).map (kernel.ι (adj.unit.app H))) ?_
        have : Mono ((AdicSheaf.pullback ℓ j).map (adj.unit.app H)) :=
          mono_of_mono_fac (adj.left_triangle_components H)
        rw [← cancel_mono ((AdicSheaf.pullback ℓ j).map (adj.unit.app H)), ← Functor.map_comp,
          kernel.condition, Functor.map_zero, zero_comp]
    exact plus_eq_zero_of_homologyMap_eq_zero (-1) f (homologyMap_eq_zero_of_map_eq_zero adj
      (AdicComplex.pullbackHomologyIso ℓ j) (by rw [h₁, Functor.map_zero]))

/-- The constant sheaf at a closed point with algebraically closed residue field is a simple
perverse sheaf. -/
theorem isSimplePerverse_pushforward_constant [IsAlgClosed k] (x : Spec (.of k) ⟶ X)
    [IsClosedImmersion x] : AdicComplex.IsSimplePerverse
      ((AdicComplex.pushforward ℓ x).obj (AdicComplex.constant ℓ _)) :=
  (isSimplePerverse_pushforward_iff s x).2 isSimplePerverse_constant

end Subschemes

/-- On the affine line there are indecomposable perverse sheaves that are not simple, such as the
extension by zero of the constant sheaf from the complement of a point. -/
theorem exists_indecomposable_not_isSimplePerverse (k : Type u) [Field k] :
    ∃ P : AdicComplex ℓ (Spec (.of (Polynomial k))),
      P.IsPerverse ∧ Indecomposable P ∧ ¬ P.IsSimplePerverse := by
  let X := Spec (.of (Polynomial k))
  let s : X ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom Polynomial.C)
  have : LocallyOfFiniteType s := (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).2
    (RingHom.finiteType_algebraMap.2 (inferInstanceAs (Algebra.FiniteType k (Polynomial k))))
  let i : Spec (.of k) ⟶ X := Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom 0))
  have : IsClosedImmersion i := IsClosedImmersion.spec_of_surjective _ fun a ↦
    ⟨Polynomial.C a, Polynomial.eval_C⟩
  obtain ⟨U, hU⟩ := exists_isCompl_range_ι i
  have : Nonempty U := by
    have h : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum (Polynomial k)) ∈ Set.range U.ι :=
      hU.compl_eq.subset fun ⟨z, hz⟩ ↦ Polynomial.X_ne_zero (R := k) <| by
        have : Polynomial.X ∈ (i z).asIdeal :=
          show Polynomial.evalRingHom (0 : k) Polynomial.X ∈ z.asIdeal by simp
        rwa [hz] at this
    exact ⟨h.choose⟩
  let C := AdicComplex.constant ℓ X
  obtain ⟨δ, hT⟩ := AdicComplex.exists_triangle_extendByZero hU C
  have hT' := rot_of_distTriang _ (rot_of_distTriang _ hT)
  have hX := (isPerverse_constant_affineLine_iff (ℓ := ℓ) k).2 rfl
  let a := (shiftFunctorZero _ ℤ).app _ ≪≫ (AdicComplex.pullbackConstantIso ℓ i).symm
  have hi := (isPerverse_of_iso a ((isPerverse_constant_point_iff k).2 rfl)).pushforward s i
  let F := AdicComplex.extendByZero ℓ U.ι ⋙ shiftFunctor _ (1 : ℤ)
  refine ⟨F.obj ((AdicComplex.pullback ℓ U.ι).obj C), isPerverse_of_distTriang s hT' hi hX, ?_,
    fun h ↦ ?_⟩
  · let e := F.mapIso (AdicComplex.pullbackConstantIso ℓ U.ι)
    have h : IsLocalRing (End (F.obj (AdicComplex.constant ℓ U))) :=
      (F.isLocalRing_end_obj_iff _).2 inferInstance
    refine ⟨fun h' ↦ not_isZero_of_isLocalRing_end h (h'.of_iso e.symm), fun A B e' ↦
      or_iff_not_imp_left.2 fun hA ↦ ?_⟩
    have := isIso_of_comp_eq_id_of_isLocalRing h hA (biprod.inl ≫ e'.inv ≫ e.hom)
      (e.inv ≫ e'.hom ≫ biprod.fst) (by simp)
    exact (Biprod.isIso_inl_iff_isZero A B).1 (IsIso.of_isIso_comp_right _ (e'.inv ≫ e.hom))
  · obtain h | h := h.isZero_or_isZero _ _ _ hT' hi hX
    · exact not_isZero_constant_shift 0 ((((AdicComplex.pullback ℓ i).map_isZero h).of_iso
        ((asIso (AdicComplex.pullbackPushforwardAdjunction ℓ i).counit).symm.app _)).of_iso a)
    · exact not_isZero_constant_shift 1 h

end ComparisonTheorems.GeometricCanonicalBasis
