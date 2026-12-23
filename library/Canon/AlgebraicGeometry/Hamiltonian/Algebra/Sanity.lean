import Canon.AlgebraicGeometry.Hamiltonian.Algebra
import Canon.AlgebraicGeometry.Hamiltonian.Cotangent
import Canon.Lemmas.ComplementaryLemmas.Hamiltonian.CrossingSwap
import Canon.Lemmas.ComplementaryLemmas.Hamiltonian.ReductiveQuotient
import Canon.Lemmas.ComplementaryLemmas.Hamiltonian.SymplecticComposites
import Canon.Lemmas.Hamiltonian.Constructions
import Canon.Lemmas.Hamiltonian.Plane
import Canon.Lemmas.Hamiltonian.Point
import Canon.Lemmas.Hamiltonian.SemisimpleMoment
import Canon.Lemmas.Hopf.CartierReduced
import Canon.Lemmas.FurtherTheorems.MooreTachikawa.CotangentScaling
import Canon.Lemmas.FurtherTheorems.MooreTachikawa.CrossingPlanes
import Canon.Lemmas.FurtherTheorems.MooreTachikawa.FiniteSet
import Canon.Lemmas.FurtherTheorems.MooreTachikawa.HamiltonianVariety
import Canon.Lemmas.FurtherTheorems.MooreTachikawa.PlaneScaling
import Canon.Lemmas.FurtherTheorems.MooreTachikawa.SlTwo.Trinion
import Canon.Lemmas.FurtherTheorems.MooreTachikawa.Smooth
import Canon.Lemmas.RingTheory.RegularLocal.Smooth

/-!
# Tests for Hamiltonian algebras

Symplectic Hamiltonian algebras of semisimple groups are the morphisms of Moore and Tachikawa: their
moment maps and the laws about them come for free.  Smooth ones that share a reductive group can be
composed.  The symplectic plane with a torus and `ℂ² ⊗ ℂ² ⊗ ℂ²` with `SL₂³` are such varieties, and
the weights of their scalings tell them apart where the underlying algebras agree.  Products are
tensor products, unique up to isomorphism, with all groups and the scaling acting.
-/

noncomputable section

namespace HamiltonianAlgebraSanity

open TensorProduct HopfAlgebra MvPolynomial HamiltonianWitness HamiltonianAlgebra
open FurtherTheorems.MooreTachikawa ComplexAlgebraicGroup
open GarsideBaxter.MooreTachikawa (IsHolonomic)
open LaurentPolynomial (T)

variable {ι κ : Type} {G : ι → ComplexAlgebraicGroup} {symplectic : Prop}

/-! ### The morphisms of Moore and Tachikawa -/

/-- **The morphisms of Moore and Tachikawa**: a holomorphic symplectic variety with commuting
Hamiltonian actions of semisimple groups and a scaling that commutes with them is a symplectic
Hamiltonian algebra: nothing more is asked. -/
theorem exists_of_isSemisimple [∀ i, LieAlgebra.IsSemisimple ℂ (G i).LieAlg] {A : Type} [CommRing A]
    [Algebra ℂ A] {P : PoissonAlgebra ℂ A} (hP : P.IsHolomorphicSymplecticVariety)
    (a : ∀ i, HamiltonianAction P (G i))
    (ha : ∀ i j, i ≠ j → ∀ g h x, (a i).act g ((a j).act h x) = (a j).act h ((a i).act g x))
    (s : Scaling P) (hs : ∀ i t g x, s.act t ((a i).act g x) = (a i).act g (s.act t x)) :
    ∃ (X : HamiltonianAlgebra G True) (e : A ≃ₐ[ℂ] X.carrier),
      (∀ x y, e (P.bracket x y) = X.poisson.bracket (e x) (e y)) ∧
      (∀ i g x, e ((a i).act g x) = (X.action i).act g (e x)) ∧
      (∀ i ξ, e ((a i).comoment ξ) = (X.action i).comoment ξ) ∧
      ∀ t x, e (s.act t x) = (X.scaling ⟨⟩).act t (e x) := by
  refine ⟨{
    carrier := A
    poisson := P
    action := a
    act_comm := ha
    act_comoment := fun i j hij g ξ ↦ ?_
    isSymplectic := fun _ ↦ hP
    scaling := fun _ ↦ s
    scale_act := fun _ i t g x ↦ hs i t g x
    scale_comoment := fun _ i t ξ ↦ ?_ }, AlgEquiv.refl, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl,
      fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  · have hb : ∀ x y, (1 : ℂ) • (a i).act g (P.bracket x y) =
        P.bracket ((a i).act g x) ((a i).act g y) := fun x y ↦ by
      rw [one_smul, HamiltonianAction.act_apply, HamiltonianAction.act_apply,
        HamiltonianAction.act_apply, (a i).act_bracket]
    refine (HamiltonianAction.map_comoment_eq_smul (a := a j) (b := a j)
      (L := ((a i).act g).toLinearMap) ?_ one_ne_zero hb (fun h x ↦ ha i j hij g h x) ξ).trans
      (one_smul _ _)
    exact fun x ↦ ⟨(a i).act (pointInv g) x, (a i).act_act_pointInv g x⟩
  · have ht : t (T 2) ≠ 0 := fun h ↦ one_ne_zero (α := ℂ) (by
      rw [← map_one t, ← LaurentPolynomial.T_zero, show (0 : ℤ) = 2 + -2 from rfl,
        LaurentPolynomial.T_add, map_mul, h, zero_mul])
    exact HamiltonianAction.map_comoment_eq_smul (a := a i) (b := a i)
      (L := (s.act t).toLinearMap) (s.surjective_act t) ht (s.act_bracket t) (hs i t) ξ

/-- **Morphisms compose**: two smooth symplectic varieties that share a reductive group have a
composite, the symplectic quotient of their product. -/
theorem exists_composite {G H K : ComplexAlgebraicGroup} (hH : IsReductive ℂ H.functions)
    (X : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G) fun _ : Unit ↦ H) True)
    (Y : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ H) fun _ : Unit ↦ K) True)
    [Algebra.Smooth ℂ X.carrier] [Algebra.Smooth ℂ Y.carrier] :
    ∃ Z : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G) fun _ : Unit ↦ K) True,
      IsSymplecticComposite X Y Z := by
  have hol {A : Type} [CommRing A] [Algebra ℂ A] [Algebra.Smooth ℂ A] {P : PoissonAlgebra ℂ A}
      (hP : P.IsHolomorphicSymplecticVariety) : IsHolonomic P :=
    isHolonomic_of_isNondegenerateAt fun m _ ↦ hP.nondegenerate m
      (Algebra.isRegularLocalRing_of_mem_smoothLocus ℂ ⟨m, inferInstance⟩
        (Algebra.smoothLocus_eq_univ.ge trivial))
  obtain ⟨Z, -, hZ⟩ := ComplementaryLemmas.Hamiltonian.exists_isSymplecticComposite hH X Y
    (hol (X.isSymplectic ⟨⟩)) (hol (Y.isSymplectic ⟨⟩))
  exact ⟨Z, hZ⟩

/-- The composite with the point: when there are finitely many symplectic leaves, the functions that a
reductive group with zero moment map fixes are those on a holomorphic symplectic variety. -/
theorem isHolomorphicSymplecticVariety_quotient {H : ComplexAlgebraicGroup}
    (hH : IsReductive ℂ H.functions) (X : HamiltonianAlgebra (fun _ : Unit ↦ H) True)
    (hX : IsHolonomic X.poisson) (h0 : (X.action ()).comoment = 0) {B : Type} [CommRing B]
    [Algebra ℂ B] {Q : PoissonAlgebra ℂ B} {f : B →ₐ[ℂ] X.carrier} (hf : Function.Injective f)
    (hfix : ∀ x, x ∈ f.range ↔ ∀ g, (X.action ()).act g x = x)
    (hb : ∀ a b, f (Q.bracket a b) = X.poisson.bracket (f a) (f b)) :
    Q.IsHolomorphicSymplecticVariety :=
  have := (X.isSymplectic ⟨⟩).finiteType
  have := (X.isSymplectic ⟨⟩).isReduced
  ComplementaryLemmas.Hamiltonian.isHolomorphicSymplecticVariety_quotient hH hX (X.action ()) h0 hf hfix hb

/-- Two symplectic planes that cross in a line of points are a symplectic algebra: only the smooth
points count. -/
theorem exists_crossingPlanes :
    ∃ (X : HamiltonianAlgebra G True) (e : X.carrier ≃ₐ[ℂ] CrossingPlanes),
      ∀ a b, e (X.poisson.bracket a b) = crossingBracket.bracket (e a) (e b) :=
  ⟨{ HamiltonianWitness.trivial G crossingBracket with
    isSymplectic := fun _ ↦ isHolomorphicSymplecticVariety_crossingPlanes
    scaling := fun _ ↦ ComplementaryLemmas.Hamiltonian.crossingScaling
    scale_act := fun _ _ _ g x ↦ (congrArg _ (act_trivialAction crossingBracket _ g x)).trans
      (act_trivialAction crossingBracket _ g _).symm
    scale_comoment := fun _ _ _ _ ↦ (map_zero _).trans (smul_zero _).symm }, AlgEquiv.refl,
    fun _ _ ↦ rfl⟩

/-- Two symplectic varieties of semisimple groups are identified when an isomorphism respects the
symplectic forms and commutes with the groups and with the scalings. -/
theorem isomorphic_iff_of_isSemisimple [∀ i, LieAlgebra.IsSemisimple ℂ (G i).LieAlg]
    {X Y : HamiltonianAlgebra G True} :
    X.Isomorphic Y ↔ ∃ e : X.carrier ≃ₐ[ℂ] Y.carrier,
      (∀ a b, e (X.poisson.bracket a b) = Y.poisson.bracket (e a) (e b)) ∧
      (∀ i g a, e ((X.action i).act g a) = (Y.action i).act g (e a)) ∧
      ∀ t a, e ((X.scaling ⟨⟩).act t a) = (Y.scaling ⟨⟩).act t (e a) := by
  refine exists_congr fun e ↦ ⟨fun ⟨hb, ha, _, hs⟩ ↦ ⟨hb, ha, hs ⟨⟩⟩, fun ⟨hb, ha, hs⟩ ↦
    ⟨hb, ha, fun i ξ ↦ ?_, fun _ ↦ hs⟩⟩
  refine (HamiltonianAction.map_comoment_eq_smul (L := e.toLinearMap) e.surjective one_ne_zero
    (fun x y ↦ ?_) (ha i) ξ).trans (one_smul _ _)
  rw [one_smul]
  exact hb x y

/-- The underlying algebra of a symplectic one is the coordinate ring of a holomorphic symplectic
variety, so it is reduced and of finite type. -/
theorem finiteType_and_isReduced (X : HamiltonianAlgebra G True) :
    Algebra.FiniteType ℂ X.carrier ∧ IsReduced X.carrier :=
  ⟨(X.isSymplectic ⟨⟩).finiteType, (X.isSymplectic ⟨⟩).isReduced⟩

/-- The trinion `ℂ² ⊗ ℂ² ⊗ ℂ²` of `SL₂` is a symplectic variety on which `SL₂³` acts and `ℂ^×`
multiplies the eight coordinates. -/
theorem exists_trinion :
    ∃ (X : HamiltonianAlgebra (fun _ : Fin 3 ↦ specialLinear 2) True)
      (e : X.carrier ≃ₐ[ℂ] MvPolynomial (Fin 3 → Fin 2) ℂ),
      ∀ t u, (X.scaling ⟨⟩).act t (e.symm (.X u)) = t (T 1) • e.symm (.X u) :=
  ⟨trinionVariety, AlgEquiv.refl, fun t u ↦ SlTwoTrinion.scaling_act t (SlTwoTrinion.var_mem u)⟩

/-- An isomorphism of symplectic algebras commutes with the scalings: the planes scaled with weights
`(1, 1)` and `(2, 0)` have one underlying algebra and are not isomorphic. -/
theorem scalings_distinguished :
    (planeVariety 1 1 rfl).underlying.Isomorphic (planeVariety 2 0 rfl).underlying ∧
      ¬ (planeVariety 1 1 rfl).Isomorphic (planeVariety 2 0 rfl) :=
  ⟨isomorphic_iff.2 ⟨AlgEquiv.refl, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ ↦ rfl⟩,
    not_isomorphic_planeVariety⟩

/-- A plane whose bracket vanishes at the origin is no symplectic algebra, whatever groups act.  The
bracket with `{x, y} = y` is one of these, and it is symplectic away from a line. -/
theorem not_exists_vanishingBracket :
    ¬ ∃ (X : HamiltonianAlgebra G True) (e : X.carrier ≃ₐ[ℂ] PoissonPlane.Plane ℂ),
      ∀ a b, eval 0 (e (X.poisson.bracket a b)) = 0 := by
  rintro ⟨V, e, h0⟩
  let m : Ideal V.carrier := (vanishingIdeal ℂ {(0 : Fin 2 → ℂ)}).comap e.toRingEquiv
  have hmem : ∀ a, a ∈ m ↔ eval 0 (e a) = 0 := fun a ↦ mem_vanishingIdeal_singleton_iff _ _
  have := origin_isMaximal
  have hm : m.IsMaximal := Ideal.comap_isMaximal_of_surjective _ e.surjective
  have hreg : IsRegularLocalRing (Localization.AtPrime m) := by
    have h := (plane_localRing (vanishingIdeal ℂ {(0 : Fin 2 → ℂ)})).2.2
    exact IsRegularLocalRing.of_ringEquiv
      (Localization.localRingEquiv m (vanishingIdeal ℂ {(0 : Fin 2 → ℂ)}) e.toRingEquiv rfl).symm
  have hs := (V.isSymplectic ⟨⟩).nondegenerate m hreg (e.symm (X 0)) ((hmem _).2 (by simp))
    fun b ↦ (hmem _).2 (h0 _ b)
  refine X_zero_notMem_sq ?_
  have h2 := Ideal.mem_map_of_mem (e.toRingEquiv : V.carrier →+* PoissonPlane.Plane ℂ) hs
  rw [Ideal.map_pow] at h2
  have hle : m.map (e.toRingEquiv : V.carrier →+* PoissonPlane.Plane ℂ) ≤
      vanishingIdeal ℂ {(0 : Fin 2 → ℂ)} := Ideal.map_comap_le
  have h3 := Ideal.pow_right_mono hle 2 h2
  simpa using h3

/-- A plane with zero bracket is no symplectic algebra. -/
theorem not_exists_zeroBracket :
    ¬ ∃ (X : HamiltonianAlgebra G True) (_ : X.carrier ≃ₐ[ℂ] PoissonPlane.Plane ℂ),
      ∀ a b, X.poisson.bracket a b = 0 := fun ⟨X, e, h⟩ ↦
  not_exists_vanishingBracket ⟨X, e, fun a b ↦ by rw [h, map_zero, map_zero]⟩

/-- Two coordinates of weight `-1` do not pair to one: the form would be scaled by `t²`. -/
theorem subsingleton_of_weight_neg_one {X : HamiltonianAlgebra G True} {a b : X.carrier}
    (ha : ∀ t, (X.scaling ⟨⟩).act t a = t (T (-1)) • a)
    (hb : ∀ t, (X.scaling ⟨⟩).act t b = t (T (-1)) • b) (h : X.poisson.bracket a b = 1) :
    Subsingleton X.carrier := by
  let t := scalingPoint (Units.mk0 2 two_ne_zero)
  have h2 := (X.scaling ⟨⟩).act_bracket t a b
  rw [h, map_one, ha, hb, map_smul, map_smul, LinearMap.smul_apply, h, smul_smul, ← sub_eq_zero,
    ← sub_smul, scalingPoint_T, scalingPoint_T] at h2
  exact subsingleton_of_zero_eq_one ((smul_eq_zero.1 h2).resolve_left (by norm_num)).symm

/-- The symplectic plane with moment map `x y` is a symplectic algebra. -/
theorem exists_plane :
    ∃ (X : HamiltonianAlgebra (fun _ : Unit ↦ multiplicativeGroup) True)
      (e : X.carrier ≃ₐ[ℂ] PoissonPlane.Plane ℂ),
      (∀ a b, e (X.poisson.bracket a b) = planePoisson.bracket (e a) (e b)) ∧
        e ((X.action ()).comoment (tangent 1)) = .X 0 * .X 1 :=
  ⟨planeVariety 1 1 rfl, AlgEquiv.refl, fun _ _ ↦ rfl,
    (planeComoment_apply _).trans (by rw [toForm_tangent, one_smul])⟩

/-- A moment map that `ℂ^×` fixes is zero. -/
theorem comoment_eq_zero {X : HamiltonianAlgebra G True} {i : ι} {ξ : (G i).LieAlg}
    (h : ∀ t, (X.scaling ⟨⟩).act t ((X.action i).comoment ξ) = (X.action i).comoment ξ) :
    (X.action i).comoment ξ = 0 := by
  have h2 := X.scale_comoment ⟨⟩ i (scalingPoint (Units.mk0 2 two_ne_zero)) ξ
  rw [h, scalingPoint_T] at h2
  have h3 : ((Units.mk0 2 two_ne_zero : ℂˣ) ^ (2 : ℤ) - 1 : ℂ) • (X.action i).comoment ξ = 0 := by
    rw [sub_smul, one_smul, ← h2, sub_self]
  exact (smul_eq_zero.1 h3).resolve_left (by norm_num)

/-- The functions that a point of `ℂ^×` fixes are permuted by the groups. -/
theorem act_mem_fixed {X : HamiltonianAlgebra G True} {t : LaurentPolynomial ℂ →ₐ[ℂ] ℂ}
    {a : X.carrier} (ha : (X.scaling ⟨⟩).act t a = a) (i : ι) (g : (G i).Point) :
    (X.scaling ⟨⟩).act t ((X.action i).act g a) = (X.action i).act g a := by
  rw [X.scale_act, ha]

/-! ### Hamiltonian algebras -/

/-- The comoment maps of two factors Poisson commute, so that their sum is a homomorphism of Lie
algebras. -/
theorem comoments_commute (X : HamiltonianAlgebra G symplectic) {i j : ι} (h : i ≠ j)
    (ξ : (G i).LieAlg) (η : (G j).LieAlg) :
    X.poisson.bracket ((X.action i).comoment ξ) ((X.action j).comoment η) = 0 := by
  rw [(X.action i).bracket_comoment]
  have hfix : (X.action i).coaction.coact ((X.action j).comoment η) =
      (X.action j).comoment η ⊗ₜ[ℂ] 1 := by
    refine HopfAlgebra.tensor_ext_of_points fun g ↦ ?_
    refine ((HamiltonianAction.act_apply (X.action i) g _).symm.trans
      (X.act_comoment i j h g η)).trans ?_
    rw [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, AlgHom.toLinearMap_apply, map_one, one_smul]
  rw [RightComodule.formAction_apply, hfix, LinearMap.lTensor_tmul, TensorProduct.rid_tmul,
    PointDerivation.toForm_one, zero_smul]

/-- The reflections `x ↦ -x` and `x ↦ 1 - x` of the line do not commute, so no two groups of
order two act by them on one Hamiltonian algebra of the product of the groups. -/
theorem no_noncommuting_reflections :
    ¬ ∃ (U : HamiltonianAlgebra fun _ : Bool ↦
          ({ functions := AddMonoidAlgebra ℂ (ZMod 2) } : ComplexAlgebraicGroup))
        (e : U.carrier ≃ₐ[ℂ] Polynomial ℂ) (g : AddMonoidAlgebra ℂ (ZMod 2) →ₐ[ℂ] ℂ),
      e ((U.action false).act g (e.symm Polynomial.X)) = -Polynomial.X ∧
        e ((U.action true).act g (e.symm Polynomial.X)) = 1 - Polynomial.X := by
  rintro ⟨U, e, g, h0, h1⟩
  have h0' : (U.action false).act g (e.symm Polynomial.X) = -e.symm Polynomial.X := by
    rw [← map_neg]
    exact e.injective (by rw [h0, AlgEquiv.apply_symm_apply])
  have h1' : (U.action true).act g (e.symm Polynomial.X) = 1 - e.symm Polynomial.X := by
    rw [← map_one e.symm, ← map_sub]
    exact e.injective (by rw [h1, AlgEquiv.apply_symm_apply])
  have h := congrArg e (U.act_comm false true Bool.false_ne_true g g (e.symm Polynomial.X))
  rw [h1', h0', map_sub, map_neg, map_one, h0', h1'] at h
  simp only [map_sub, map_one, AlgEquiv.apply_symm_apply, sub_neg_eq_add, neg_sub] at h
  have h' := congrArg (Polynomial.eval (0 : ℂ)) h
  norm_num at h'

/-- The cotangent bundle of every group, on which the group acts by left and right translations and
`ℂ^×` on the fibres, is a symplectic algebra. -/
theorem exists_cotangent (H : ComplexAlgebraicGroup) :
    ∃ X : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ H) fun _ : Unit ↦ H) True,
      X.underlying.IsCotangent := by
  obtain ⟨C, e, h⟩ := Correspondence.exists_isCotangent H
  exact ⟨C.toVariety, e, h.bracket_base, h.bracket_fibre_base, h.bracket_fibre, h.source_base,
    h.source_fibre, h.target_base, h.target_fibre, h.source_comoment, h.target_comoment⟩

/-- The comoment map of one factor is invariant under the others: two points that a group exchanges
carry no torus whose comoment map is the indicator of one of them. -/
theorem no_moved_comoment :
    ¬ ∃ (X : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ constantGroup (Equiv.Perm (Fin 2)))
          fun _ : Unit ↦ multiplicativeGroup))
        (e : X.carrier ≃ₐ[ℂ] (Fin 2 → ℂ)),
      (∀ g x, e ((X.action (.inl ())).act g x) = (permAction (MonoidHom.id _)).act g (e x)) ∧
        e ((X.action (.inr ())).comoment (tangent 1)) = Pi.single 0 1 := by
  rintro ⟨X, e, ha, hc⟩
  let σ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have h := (congrArg ((permAction (MonoidHom.id _)).act (constantPoint σ)) hc).symm.trans
    ((ha _ _).symm.trans ((congrArg e (X.act_comoment (.inl ()) (.inr ()) Sum.inl_ne_inr _ _)).trans
      hc))
  have h0 := (permAction_act (MonoidHom.id _) σ _ 0).symm.trans (congrFun h (0 : Fin 2))
  simp [σ] at h0

/-! ### Isomorphisms -/

/-- Isomorphism is reflexive, symmetric and transitive. -/
theorem isomorphic_equivalence (X Y W : HamiltonianAlgebra G symplectic) :
    X.Isomorphic X ∧ (X.Isomorphic Y → Y.Isomorphic X) ∧
      (X.Isomorphic Y → Y.Isomorphic W → X.Isomorphic W) := by
  refine ⟨⟨AlgEquiv.refl, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩, ?_, ?_⟩
  · rintro ⟨e, hb, ha, hc, hs⟩
    exact ⟨e.symm, fun a b ↦ e.injective (by simp [hb]), fun i g a ↦ e.injective (by simp [ha]),
      fun i ξ ↦ e.injective (by simp [hc]), fun h t a ↦ e.injective (by simp [hs])⟩
  · rintro ⟨e, hb, ha, hc, hs⟩ ⟨f, hb', ha', hc', hs'⟩
    exact ⟨e.trans f, fun a b ↦ by simp [hb, hb'], fun i g a ↦ by simp [ha, ha'],
      fun i ξ ↦ by simp [hc, hc'], fun h t a ↦ by simp [hs, hs']⟩

/-- Isomorphic symplectic algebras have isomorphic underlying algebras. -/
theorem isomorphic_underlying {X Y : HamiltonianAlgebra G symplectic} (h : X.Isomorphic Y) :
    X.underlying.Isomorphic Y.underlying :=
  isomorphic_iff.2 (h.imp fun _ ⟨hb, ha, hc, _⟩ ↦ ⟨hb, ha, hc⟩)

/-- An isomorphism respects the brackets: brackets vanish together. -/
theorem isomorphic_bracket_zero {X Y : HamiltonianAlgebra G symplectic} (h : X.Isomorphic Y)
    (hX : ∀ a b, X.poisson.bracket a b = 0) (a b : Y.carrier) : Y.poisson.bracket a b = 0 := by
  obtain ⟨e, hb, -⟩ := h
  obtain ⟨a, rfl⟩ := e.surjective a
  obtain ⟨b, rfl⟩ := e.surjective b
  rw [← hb, hX, map_zero]

/-- An isomorphism commutes with the groups: functions are moved or fixed together. -/
theorem isomorphic_act_eq {X Y : HamiltonianAlgebra G symplectic} (h : X.Isomorphic Y) {i : ι}
    {g : (G i).Point} (hX : ∀ a, (X.action i).act g a = a) (a : Y.carrier) :
    (Y.action i).act g a = a := by
  obtain ⟨e, -, ha, -⟩ := h
  obtain ⟨a, rfl⟩ := e.surjective a
  rw [← ha, hX]

/-- An isomorphism respects the comoment maps: they vanish together. -/
theorem isomorphic_comoment_zero {X Y : HamiltonianAlgebra G symplectic} (h : X.Isomorphic Y)
    {i : ι} (hX : (X.action i).comoment = 0) : (Y.action i).comoment = 0 := by
  obtain ⟨e, -, -, hc, -⟩ := h
  exact LinearMap.ext fun ξ ↦ by rw [← hc, hX, LinearMap.zero_apply, map_zero, LinearMap.zero_apply]

/-- An isomorphism of symplectic algebras commutes with `ℂ^×`: functions are moved or fixed
together. -/
theorem isomorphic_scaling_eq {X Y : HamiltonianAlgebra G True} (h : X.Isomorphic Y)
    {t : LaurentPolynomial ℂ →ₐ[ℂ] ℂ} (hX : ∀ a, (X.scaling ⟨⟩).act t a = a) (a : Y.carrier) :
    (Y.scaling ⟨⟩).act t a = a := by
  obtain ⟨e, -, -, -, hs⟩ := h
  obtain ⟨a, rfl⟩ := e.surjective a
  rw [← hs, hX]

/-- The plane with the torus is not the plane with the trivial action. -/
theorem plane_not_isomorphic_trivial :
    ¬ plane.Isomorphic (HamiltonianWitness.trivial (fun _ : Unit ↦ multiplicativeGroup)
      planePoisson) := fun h ↦ by
  have h0 := isomorphic_comoment_zero ((isomorphic_equivalence _ _ plane).2.1 h) (i := ()) rfl
  have h1 : planeComoment (tangent 1) = 0 := LinearMap.congr_fun h0 (tangent 1)
  rw [planeComoment_apply, toForm_tangent, one_smul] at h1
  exact mul_ne_zero (X_ne_zero (R := ℂ) (0 : Fin 2)) (X_ne_zero (1 : Fin 2)) h1

/-! ### Products -/

section Product

variable {α : Type} {K : α → ComplexAlgebraicGroup} {p : ι → α} {q : κ → α}
  {U : HamiltonianAlgebra (fun i ↦ K (p i)) symplectic}
  {V : HamiltonianAlgebra (fun j ↦ K (q j)) symplectic} {W W' : HamiltonianAlgebra K symplectic}

/-- The constructed product is a product. -/
theorem isProduct_prod {H : κ → ComplexAlgebraicGroup} (U : HamiltonianAlgebra G symplectic)
    (V : HamiltonianAlgebra H symplectic) :
    IsProduct (K := Sum.elim G H) (p := Sum.inl) (q := Sum.inr) U V (U.prod V) := by
  refine ⟨?_, AlgEquiv.refl, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl,
    fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩
  rw [show Sum.elim (Sum.inl : ι → ι ⊕ κ) Sum.inr = id from Sum.elim_inl_inr]
  exact Function.bijective_id

/-- In a product each group acts on its own tensor factor, with its own comoment map, and `ℂ^×` acts
on both factors. -/
theorem prod_values {H : κ → ComplexAlgebraicGroup} (U : HamiltonianAlgebra G symplectic)
    (V : HamiltonianAlgebra H symplectic) (a : U.carrier) (b : V.carrier) :
    (∀ i g, ((U.prod V).action (.inl i)).act g (a ⊗ₜ[ℂ] b) = (U.action i).act g a ⊗ₜ[ℂ] b) ∧
      (∀ j g, ((U.prod V).action (.inr j)).act g (a ⊗ₜ[ℂ] b) = a ⊗ₜ[ℂ] (V.action j).act g b) ∧
      (∀ i ξ, ((U.prod V).action (.inl i)).comoment ξ = (U.action i).comoment ξ ⊗ₜ[ℂ] 1) ∧
      (∀ j ξ, ((U.prod V).action (.inr j)).comoment ξ = 1 ⊗ₜ[ℂ] (V.action j).comoment ξ) ∧
      ∀ h t, ((U.prod V).scaling h).act t (a ⊗ₜ[ℂ] b) =
        (U.scaling h).act t a ⊗ₜ[ℂ] (V.scaling h).act t b :=
  ⟨fun _ g ↦ HamiltonianAction.act_extendLeft _ g a b,
    fun _ g ↦ HamiltonianAction.act_extendRight _ g a b, fun _ _ ↦ rfl, fun _ _ ↦ rfl,
    fun h t ↦ DFunLike.congr_fun (Scaling.prod_act (U.scaling h) (V.scaling h) t) (a ⊗ₜ b)⟩

/-- Products of two algebras along the same places are isomorphic. -/
theorem isProduct_unique (h : U.IsProduct V W) (h' : U.IsProduct V W') : W.Isomorphic W' := by
  obtain ⟨hpq, e, hb, hl, hr, hμl, hμr, hs⟩ := h
  obtain ⟨-, f, hb', hl', hr', hμl', hμr', hs'⟩ := h'
  have key : ∀ u, f (e.symm (e u)) = f u := fun u ↦ congrArg f (e.symm_apply_apply u)
  refine ⟨e.symm.trans f, fun a b ↦ ?_, fun i g a ↦ ?_, fun i ξ ↦ ?_, fun h t a ↦ ?_⟩
  · obtain ⟨a, rfl⟩ := e.surjective a
    obtain ⟨b, rfl⟩ := e.surjective b
    simp [← hb, hb']
  · obtain ⟨a, rfl⟩ := e.surjective a
    obtain ⟨s | s, rfl⟩ := hpq.2 i
    · exact (congrArg (e.symm.trans f) (hl s g a).symm).trans ((key _).trans ((hl' s g a).trans
        (congrArg ((W'.action (p s)).act g) (key a).symm)))
    · exact (congrArg (e.symm.trans f) (hr s g a).symm).trans ((key _).trans ((hr' s g a).trans
        (congrArg ((W'.action (q s)).act g) (key a).symm)))
  · obtain ⟨s | s, rfl⟩ := hpq.2 i
    · exact (congrArg (e.symm.trans f) (hμl s ξ).symm).trans ((key _).trans (hμl' s ξ))
    · exact (congrArg (e.symm.trans f) (hμr s ξ).symm).trans ((key _).trans (hμr' s ξ))
  · obtain ⟨a, rfl⟩ := e.surjective a
    exact (congrArg (e.symm.trans f) (hs h t a).symm).trans ((key _).trans ((hs' h t a).trans
      (congrArg ((W'.scaling h).act t) (key a).symm)))

/-- The product is symmetric. -/
theorem isProduct_symm (h : U.IsProduct V W) : V.IsProduct U W := by
  obtain ⟨hpq, e, hb, hl, hr, hμl, hμr, hs⟩ := h
  let c : V.carrier ⊗[ℂ] U.carrier ≃ₐ[ℂ] U.carrier ⊗[ℂ] V.carrier := Algebra.TensorProduct.comm ℂ _ _
  have hc : ∀ b a, c (b ⊗ₜ a) = a ⊗ₜ b := fun _ _ ↦ rfl
  have hc' : ∀ (φ : V.carrier ⊗[ℂ] U.carrier →ₐ[ℂ] V.carrier ⊗[ℂ] U.carrier)
      (ψ : U.carrier ⊗[ℂ] V.carrier →ₐ[ℂ] U.carrier ⊗[ℂ] V.carrier),
      (∀ a b, c (φ (b ⊗ₜ a)) = ψ (a ⊗ₜ b)) → ∀ u, c (φ u) = ψ (c u) := fun φ ψ h u ↦ by
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul b a => exact h a b
  have hbr : ∀ u v, c (PoissonAlgebra.tensorProductBracket V.poisson U.poisson u v) =
      PoissonAlgebra.tensorProductBracket U.poisson V.poisson (c u) (c v) := fun u v ↦ by
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add u w hu hw => simp only [map_add, LinearMap.add_apply, hu, hw]
    | tmul b a =>
      induction v using TensorProduct.induction_on with
      | zero => simp
      | add v w hv hw => simp only [map_add, hv, hw]
      | tmul b' a' =>
        simp only [PoissonAlgebra.tensorProductBracket_tmul, map_add, hc]
        exact add_comm _ _
  refine ⟨?_, c.trans e, fun u v ↦ (congrArg e (hbr u v)).trans (hb _ _),
    fun j g u ↦ (congrArg e (hc' _ _ (fun a b ↦ ?_) u)).trans (hr j g (c u)),
    fun i g u ↦ (congrArg e (hc' _ _ (fun a b ↦ ?_) u)).trans (hl i g (c u)),
    fun j ξ ↦ hμr j ξ, fun i ξ ↦ hμl i ξ,
    fun h t u ↦ (congrArg e (hc' _ _ (fun a b ↦ ?_) u)).trans (hs h t (c u))⟩
  · rw [show Sum.elim q p = Sum.elim p q ∘ Equiv.sumComm κ ι from
      funext fun | .inl _ => rfl | .inr _ => rfl]
    exact hpq.comp (Equiv.bijective _)
  · exact (congrArg c ((prod_values V U b a).1 j g)).trans ((prod_values U V a b).2.1 j g).symm
  · exact (congrArg c ((prod_values V U b a).2.1 i g)).trans ((prod_values U V a b).1 i g).symm
  · exact (congrArg c ((prod_values V U b a).2.2.2.2 h t)).trans
      ((prod_values U V a b).2.2.2.2 h t).symm

/-- A product carries the brackets of its factors. -/
theorem isProduct_bracket_zero (h : U.IsProduct V W) (hW : ∀ a b, W.poisson.bracket a b = 0)
    (a b : U.carrier) : U.poisson.bracket a b ⊗ₜ[ℂ] (1 : V.carrier) = 0 := by
  obtain ⟨-, e, hb, -⟩ := h
  have h1 := (hb (a ⊗ₜ 1) (b ⊗ₜ 1)).trans (hW _ _)
  have h2 : (U.prod V).poisson.bracket (a ⊗ₜ 1) (b ⊗ₜ 1) = U.poisson.bracket a b ⊗ₜ[ℂ] 1 :=
    (PoissonAlgebra.tensorProductBracket_tmul _ _ _ _ _ _).trans (by
      rw [V.poisson.bracket_self, tmul_zero, add_zero, mul_one])
  exact h2.symm.trans (e.injective (h1.trans (map_zero e).symm))

/-- In a product the groups of the first factor act as they do there. -/
theorem isProduct_act_eq (h : U.IsProduct V W) {i : ι} {g : (K (p i)).Point}
    (hW : ∀ c, (W.action (p i)).act g c = c) (a : U.carrier) :
    (U.action i).act g a ⊗ₜ[ℂ] (1 : V.carrier) = a ⊗ₜ 1 := by
  obtain ⟨-, e, -, hl, -⟩ := h
  exact ((prod_values U V a 1).1 i g).symm.trans (e.injective ((hl i g (a ⊗ₜ 1)).trans (hW _)))

/-- In a product the comoment maps of the first factor are those of its groups. -/
theorem isProduct_comoment_zero (h : U.IsProduct V W) {i : ι} {ξ : (K (p i)).LieAlg}
    (hW : (W.action (p i)).comoment ξ = 0) :
    (U.action i).comoment ξ ⊗ₜ[ℂ] (1 : V.carrier) = 0 := by
  obtain ⟨-, e, -, -, -, hμ, -⟩ := h
  exact e.injective ((hμ i ξ).trans (hW.trans (map_zero e).symm))

/-- In a product of symplectic algebras `ℂ^×` acts on each factor as it does there. -/
theorem isProduct_scaling_eq {U : HamiltonianAlgebra (fun i ↦ K (p i)) True}
    {V : HamiltonianAlgebra (fun j ↦ K (q j)) True} {W : HamiltonianAlgebra K True}
    (h : U.IsProduct V W) {t : LaurentPolynomial ℂ →ₐ[ℂ] ℂ} (hW : ∀ c, (W.scaling ⟨⟩).act t c = c)
    (a : U.carrier) : (U.scaling ⟨⟩).act t a ⊗ₜ[ℂ] (1 : V.carrier) = a ⊗ₜ 1 := by
  obtain ⟨-, e, -, -, -, -, -, hs⟩ := h
  have h1 := ((prod_values U V a 1).2.2.2.2 ⟨⟩ t).symm.trans
    (e.injective ((hs ⟨⟩ t (a ⊗ₜ 1)).trans (hW _)))
  rwa [map_one] at h1

/-- The point is a unit: its product with another algebra is the other algebra. -/
theorem isProduct_point (X : HamiltonianAlgebra (fun i : Empty ↦ G i.elim) symplectic)
    (hX : Function.Bijective (algebraMap ℂ X.carrier)) (Y : HamiltonianAlgebra G symplectic) :
    IsProduct (K := G) (p := fun i : Empty ↦ i.elim) (q := id) X Y Y := by
  let f : X.carrier ≃ₐ[ℂ] ℂ := (AlgEquiv.ofBijective (Algebra.ofId ℂ _) hX).symm
  have hf : ∀ x, algebraMap ℂ _ (f x) = x := f.symm_apply_apply
  let e : X.carrier ⊗[ℂ] Y.carrier ≃ₐ[ℂ] Y.carrier :=
    (Algebra.TensorProduct.congr f AlgEquiv.refl).trans (Algebra.TensorProduct.lid ℂ Y.carrier)
  have he : ∀ a b, e (a ⊗ₜ b) = f a • b := fun a b ↦ by simp [e]
  have key : ∀ (φ : X.carrier ⊗[ℂ] Y.carrier →ₐ[ℂ] X.carrier ⊗[ℂ] Y.carrier)
      (ψ : Y.carrier →ₐ[ℂ] Y.carrier), (∀ b, φ (1 ⊗ₜ b) = 1 ⊗ₜ ψ b) →
      ∀ u, e (φ u) = ψ (e u) := fun φ ψ h u ↦ by
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul a b =>
      rw [← hf a, Algebra.algebraMap_eq_smul_one, ← smul_tmul', map_smul, map_smul, h, map_smul,
        map_smul, he, he, map_one, one_smul, one_smul]
  have hbr : ∀ u v, e (PoissonAlgebra.tensorProductBracket X.poisson Y.poisson u v) =
      Y.poisson.bracket (e u) (e v) := fun u v ↦ by
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add u w hu hw => simp only [map_add, LinearMap.add_apply, hu, hw]
    | tmul a b =>
      induction v using TensorProduct.induction_on with
      | zero => simp
      | add v w hv hw => simp only [map_add, hv, hw]
      | tmul a' b' =>
        have h0 : X.poisson.bracket a a' = 0 := by
          rw [← hf a, Algebra.algebraMap_eq_smul_one, map_smul, LinearMap.smul_apply,
            (HamiltonianAction.bracket_one _ _).1, smul_zero]
        rw [PoissonAlgebra.tensorProductBracket_tmul, h0, zero_tmul, zero_add, he, he, he, map_mul,
          map_smul, map_smul, LinearMap.smul_apply, smul_smul, mul_comm]
  refine ⟨?_, e, hbr, fun i ↦ i.elim, fun j g ↦ key _ _ fun b ↦ ?_, fun i ↦ i.elim,
    fun j ξ ↦ (he 1 _).trans (by rw [map_one, one_smul]; rfl), fun h t ↦ key _ _ fun b ↦ ?_⟩
  · exact ⟨fun | .inr _, .inr _, h => congrArg _ h, fun i ↦ ⟨.inr i, rfl⟩⟩
  · exact (prod_values X Y 1 b).2.1 j g
  · exact ((prod_values X Y 1 b).2.2.2.2 h t).trans (by rw [map_one])

end Product

/-- The point is not the product of two planes. -/
theorem not_isProduct_onePoint :
    ¬ IsProduct (K := Sum.elim (fun _ : Unit ↦ multiplicativeGroup) fun _ : Unit ↦ multiplicativeGroup)
      (p := Sum.inl) (q := Sum.inr) plane plane (onePoint _) := fun h ↦ by
  have h0 : planeComoment (tangent 1) ⊗ₜ[ℂ] (1 : PoissonPlane.Plane ℂ) = 0 :=
    isProduct_comoment_zero h (i := ()) rfl
  have h1 := congrArg (Algebra.TensorProduct.lift (AlgHom.id ℂ (PoissonPlane.Plane ℂ))
    (AlgHom.id ℂ _) fun _ _ ↦ Commute.all _ _) h0
  rw [Algebra.TensorProduct.lift_tmul, map_zero, map_one, mul_one, planeComoment_apply,
    toForm_tangent, one_smul] at h1
  exact mul_ne_zero (X_ne_zero (R := ℂ) (0 : Fin 2)) (X_ne_zero (1 : Fin 2)) h1

/-- A product keeps the groups of its factors apart: an algebra with one torus is never its own
product with itself along that torus. -/
theorem not_isProduct_sameTorus :
    ¬ ∃ X : HamiltonianAlgebra fun _ : Unit ↦ multiplicativeGroup,
      IsProduct (K := fun _ : Unit ↦ multiplicativeGroup) (p := id) (q := id) X X X := fun ⟨_, h⟩ ↦
  Sum.inl_ne_inr (h.1.1 (rfl : Sum.elim id id (.inl ()) = Sum.elim id id (.inr ())))

end HamiltonianAlgebraSanity

namespace Supplements.HamiltonianAlgebraSanity

open LaurentPolynomial (T)
open FurtherTheorems.MooreTachikawa (Scaling)

variable {ι : Type} {G : ι → ComplexAlgebraicGroup}

/-- **The page's varieties among the Hamiltonian Poisson schemes**: a Hamiltonian algebra underlies
a symplectic one exactly when it is the coordinate ring of a holomorphic symplectic variety with a
scaling that commutes with the groups and gives the comoment maps the weight of the form. -/
theorem exists_underlying_eq_iff (X : HamiltonianAlgebra G) :
    (∃ Y : HamiltonianAlgebra G True, Y.underlying = X) ↔
      X.poisson.IsHolomorphicSymplecticVariety ∧ ∃ s : Scaling X.poisson,
        (∀ i t g x, s.act t ((X.action i).act g x) = (X.action i).act g (s.act t x)) ∧
          ∀ i t ξ, s.act t ((X.action i).comoment ξ) = t (T 2) • (X.action i).comoment ξ := by
  constructor
  · rintro ⟨Y, rfl⟩
    exact ⟨Y.isSymplectic ⟨⟩, Y.scaling ⟨⟩, Y.scale_act ⟨⟩, Y.scale_comoment ⟨⟩⟩
  · rintro ⟨hX, s, hs, hs'⟩
    refine ⟨{ X with
      isSymplectic := fun _ ↦ hX
      scaling := fun _ ↦ s
      scale_act := fun _ ↦ hs
      scale_comoment := fun _ ↦ hs' }, ?_⟩
    obtain ⟨A, P, a, h1, h2, h3, t, h4, h5⟩ := X
    obtain rfl : t = False.elim := funext fun h ↦ h.elim
    rfl

/-- The flag has no third value: an algebra is symplectic or it is the wider notion. -/
theorem eq_true_or_eq_false (symplectic : Prop) :
    HamiltonianAlgebra G symplectic = HamiltonianAlgebra G True ∨
      HamiltonianAlgebra G symplectic = HamiltonianAlgebra G :=
  (Classical.em symplectic).imp (fun h ↦ by rw [eq_true h]) fun h ↦ by rw [eq_false h]

end Supplements.HamiltonianAlgebraSanity

end
