import Canon.AlgebraicGeometry.Group.Torus.Induced
import Mathlib.Algebra.Category.Grp.Limits
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.CategoryTheory.CofilteredSystem
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Flat.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TensorProduct

noncomputable section

namespace AlgebraicTorus.Sanity

/-- The multiplicative group `𝔾_m`, `A ↦ Aˣ`. -/
def gm (k : Type) [Field k] : CommAlgCat.{0} k ⥤ CommGrpCat.{0} where
  obj A := CommGrpCat.of Aˣ
  map f := CommGrpCat.ofHom (Units.map (f.hom : _ →* _))
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The additive group `𝔾_a` over `ℚ`, `A ↦ (A, +)`. -/
def ga : CommAlgCat.{0} ℚ ⥤ CommGrpCat.{0} where
  obj A := CommGrpCat.of (Multiplicative A)
  map f := CommGrpCat.ofHom (AddMonoidHom.toMultiplicative (f.hom : _ →+ _))
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `𝔾_m` is corepresented by the Laurent polynomials `k[T, T⁻¹]`. -/
def gmCorep (k : Type) [Field k] :
    (gm k ⋙ forget CommGrpCat).CorepresentableBy (CommAlgCat.of k (LaurentPolynomial k)) where
  homEquiv {Y} :=
    { toFun := fun f => (⟨f.hom (LaurentPolynomial.T 1), f.hom (LaurentPolynomial.T (-1)),
        by rw [← map_mul, ← LaurentPolynomial.T_add]; simp,
        by rw [← map_mul, ← LaurentPolynomial.T_add]; simp⟩ : Yˣ)
      invFun := fun u => CommAlgCat.ofHom (AddMonoidAlgebra.lift k Y ℤ
        ((Units.coeHom Y).comp (zpowersHom Yˣ u)))
      left_inv := fun f => by
        apply CommAlgCat.hom_ext
        rw [CommAlgCat.hom_ofHom]
        conv_rhs => rw [← (AddMonoidAlgebra.lift k Y ℤ).apply_symm_apply f.hom]
        congr 1
        apply MonoidHom.ext_mint
        simp [AddMonoidAlgebra.lift_symm_apply]
      right_inv := fun u => by
        apply Units.ext
        show (AddMonoidAlgebra.lift k Y ℤ ((Units.coeHom Y).comp (zpowersHom Yˣ u)))
          (AddMonoidAlgebra.single 1 1) = Units.val (α := ↑Y) u
        have hz : zpowersHom Yˣ u (Multiplicative.ofAdd 1) = u := zpow_one (u : Yˣ)
        rw [AddMonoidAlgebra.lift_single, one_smul, MonoidHom.comp_apply, hz]
        rfl }
  homEquiv_comp g f := by apply Units.ext; rfl

/-- The squaring endomorphism of `𝔾_m`. -/
def gmSq (k : Type) [Field k] : gm k ⟶ gm k where
  app _ := CommGrpCat.ofHom (powMonoidHom 2)
  naturality _ _ f := CommGrpCat.hom_ext (MonoidHom.ext fun x =>
    (map_pow ((gm k).map f).hom x 2).symm)

/-- The tower `⋯ → 𝔾_m →(·)² 𝔾_m →(·)² 𝔾_m`. -/
def gmTower (k : Type) [Field k] : ℕᵒᵖ ⥤ (CommAlgCat.{0} k ⥤ CommGrpCat.{0}) :=
  Functor.ofOpSequence (X := fun _ => gm k) fun _ => gmSq k

/-- The trivial character `t ↦ 1`. -/
def trivialCharacter {F L : Type} [Field F] [Field L] [Algebra F L]
    (T : CommAlgCat.{0} F ⥤ CommGrpCat.{0}) : T ⟶ weilRestrictionGm L where
  app _ := CommGrpCat.ofHom 1
  naturality _ _ f := CommGrpCat.hom_ext (MonoidHom.ext fun _ =>
    (map_one ((weilRestrictionGm L).map f).hom).symm)

/-- The trivial group functor. -/
def trivialGroup (k : Type) [Field k] : CommAlgCat.{0} k ⥤ CommGrpCat.{0} :=
  (Functor.const _).obj (CommGrpCat.of PUnit)

/-- The constant group functor `A ↦ ℤ`. -/
def constZ (k : Type) [Field k] : CommAlgCat.{0} k ⥤ CommGrpCat.{0} :=
  (Functor.const _).obj (CommGrpCat.of (Multiplicative ℤ))

/-- `μ₂`, the kernel of squaring on `𝔾_m`, `A ↦ {u ∈ Aˣ | u² = 1}`. -/
def mu2 (k : Type) [Field k] : CommAlgCat.{0} k ⥤ CommGrpCat.{0} where
  obj A := CommGrpCat.of (powMonoidHom (α := (A : Type)ˣ) 2).ker
  map {A B} f := CommGrpCat.ofHom
    (((Units.map (f.hom : (A : Type) →* B)).comp
      (powMonoidHom (α := (A : Type)ˣ) 2).ker.subtype).codRestrict
        (powMonoidHom (α := (B : Type)ˣ) 2).ker fun x => by
          rw [MonoidHom.mem_ker, MonoidHom.comp_apply, powMonoidHom_apply, ← map_pow]
          exact (congrArg _ x.2).trans (map_one _))
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The canonical character of `𝔾_m = Res_{F/F} 𝔾_m`, `(F ⊗ A)ˣ → (L ⊗ A)ˣ`. -/
def gmCharacter (F L : Type) [Field F] [Field L] [Algebra F L] :
    weilRestrictionGm (F := F) F ⟶ weilRestrictionGm L :=
  weilRestrictionGmMap (Algebra.ofId F L)

/-- `(F ⊗_F L)ˣ ≃ Lˣ`. -/
def unitsLid (F L : Type) [Field F] [Field L] [Algebra F L] : (F ⊗[F] L)ˣ ≃* Lˣ :=
  Units.mapEquiv (Algebra.TensorProduct.lid F L).toRingEquiv.toMulEquiv

/-- `{u ∈ kˣ | u² = a}` is finite. -/
theorem finite_sqrt {k : Type} [Field k] (a : kˣ) : Finite {u : kˣ // u ^ 2 = a} := by
  classical
  refine Finite.of_injective (β := (Polynomial.nthRoots 2 (a : k)).toFinset)
    (fun u => ⟨(u.1 : k), Multiset.mem_toFinset.mpr ((Polynomial.mem_nthRoots two_pos).mpr
      (by rw [← Units.val_pow_eq_pow_val, u.2]))⟩) fun u v h => ?_
  exact Subtype.ext (Units.ext (Subtype.mk.inj h))

/-- Over an algebraically closed `k`, each `k`-point of a torus has a nonempty finite
set of square roots. -/
theorem isTorus_sqrt {k : Type} [Field k] [IsAlgClosed k]
    {T : CommAlgCat.{0} k ⥤ CommGrpCat.{0}} (hT : IsTorus T) (x : T.obj (CommAlgCat.of k k)) :
    Finite {y : T.obj (CommAlgCat.of k k) // y ^ 2 = x} ∧
      Nonempty {y : T.obj (CommAlgCat.of k k) // y ^ 2 = x} := by
  obtain ⟨-, L, _, _, n, _, _, e, -⟩ := hT
  have : Algebra.IsAlgebraic k L := Algebra.IsAlgebraic.of_finite k L
  let : Algebra L k := (IsAlgClosed.lift : L →ₐ[k] k).toRingHom.toAlgebra
  have : IsScalarTower k L k := IsScalarTower.of_algebraMap_eq fun r =>
    ((IsAlgClosed.lift : L →ₐ[k] k).commutes r).symm
  let m := e k
  constructor
  · have : ∀ i, Finite {u : kˣ // u ^ 2 = m x i} := fun i => finite_sqrt _
    refine Finite.of_injective (β := ∀ i, {u : kˣ // u ^ 2 = m x i})
      (fun y i => ⟨m y.1 i, ?_⟩) fun y z h => Subtype.ext (m.injective (funext fun i =>
        congrArg Subtype.val (congrFun h i)))
    rw [← Pi.pow_apply, ← map_pow, y.2]
  · have hs (i : Fin n) : ∃ u : kˣ, u ^ 2 = m x i := by
      obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (m x i : k) two_pos
      have hz0 : z ≠ 0 := fun h => (m x i).ne_zero (by rw [← hz, h, zero_pow two_ne_zero])
      exact ⟨Units.mk0 z hz0, Units.ext hz⟩
    choose u hu using hs
    refine ⟨⟨m.symm u, m.injective ?_⟩⟩
    rw [map_pow, MulEquiv.apply_symm_apply]
    exact funext hu

/-- Over an algebraically closed `k`, the `k`-points of a protorus are 2-divisible
(König's lemma for the cofiltered system of square roots,
`nonempty_sections_of_finite_cofiltered_system`). -/
theorem exists_sq_eq_of_isProtorus {k : Type} [Field k] [IsAlgClosed k]
    {T : CommAlgCat.{0} k ⥤ CommGrpCat.{0}} (hT : IsProtorus T)
    (x : T.obj (CommAlgCat.of k k)) : ∃ y, y ^ 2 = x := by
  obtain ⟨J, _, hJ, D, π, hD, ⟨hl⟩⟩ := hT
  let K := CommAlgCat.of k k
  let c := Cone.mk T π
  have hl' : IsLimit (((evaluation _ _).obj K).mapCone c) :=
    isLimitOfPreserves ((evaluation _ _).obj K) hl
  let xj (j : J) : (D.obj j).obj K := ((π.app j).app K).hom x
  have hxj {i j : J} (f : i ⟶ j) : ((D.map f).app K).hom (xj i) = xj j := by
    have h := congrArg (fun φ => (φ.app K).hom x) (π.naturality f)
    simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp] at h
    exact h.symm
  let S : J ⥤ Type := {
    obj j := {y : (D.obj j).obj K // y ^ 2 = xj j}
    map {i j} f := TypeCat.ofHom fun y =>
      ⟨((D.map f).app K).hom y.1, by rw [← map_pow, y.2, hxj f]⟩
    map_id j := by
      ext y
      exact congrArg (fun φ => (φ.app K).hom y.1) (D.map_id j)
    map_comp f g := by
      ext y
      exact congrArg (fun φ => (φ.app K).hom y.1) (D.map_comp f g) }
  have : ∀ j, Finite (S.obj j) := fun j => (isTorus_sqrt (hD j) (xj j)).1
  have : ∀ j, Nonempty (S.obj j) := fun j => (isTorus_sqrt (hD j) (xj j)).2
  obtain ⟨s, hs⟩ := nonempty_sections_of_finite_cofiltered_system S
  let E := Types.isLimitEquivSections (isLimitOfPreserves (forget CommGrpCat) hl')
  let y : T.obj K := E.symm ⟨fun j => (s j).1, fun {i j} f => congrArg Subtype.val (hs f)⟩
  have hy (j : J) : ((π.app j).app K).hom y = (s j).1 :=
    Types.isLimitEquivSections_symm_apply (isLimitOfPreserves (forget CommGrpCat) hl') _ j
  refine ⟨y, Concrete.isLimit_ext _ hl' _ _ fun j => ?_⟩
  change ((π.app j).app K).hom (y ^ 2) = ((π.app j).app K).hom x
  rw [map_pow, hy]
  exact (s j).2

/-- Frobenius reciprocity along a subgroup that is everything is bijective on
bijective maps. -/
theorem bijective_resCoindToHom {G : Type} [Group G] (S : Subgroup G) (hS : ∀ g, g ∈ S)
    (B : Rep ℤ G) (A : Rep ℤ S) (f : Rep.res S.subtype B ⟶ A)
    (hf : Function.Bijective f.hom) :
    Function.Bijective (Rep.resCoindToHom S.subtype B A f).hom := by
  refine ⟨fun x y hxy => hf.1 ?_, fun z => ?_⟩
  · have h := congrArg (fun z => z.1 1) hxy
    simpa using h
  · obtain ⟨c, hc⟩ := hf.2 (z.1 1)
    refine ⟨c, Subtype.ext (funext fun h => ?_)⟩
    have h1 := z.2 ⟨h, hS h⟩ 1
    have h2 := Rep.hom_comm_apply f ⟨h, hS h⟩ c
    simp only [Subgroup.coe_subtype, mul_one] at h1
    rw [Rep.resCoindToHom_hom_apply_coe]
    exact h2.trans ((congrArg _ hc).trans h1.symm)

/-- `𝔾_m` is a torus (split over `k` itself, corepresented by `k[T, T⁻¹]`). -/
theorem isTorus_gm (k : Type) [Field k] : IsTorus (gm k) :=
  ⟨(gmCorep k).isCorepresentable, k, inferInstance, inferInstance, 1, inferInstance,
    inferInstance, fun R _ _ _ _ => (MulEquiv.funUnique (Fin 1) Rˣ).symm,
    fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl⟩

/-- `𝔾_m` is a (trivial) protorus. -/
theorem isProtorus_gm (k : Type) [Field k] : IsProtorus (gm k) := by
  refine ⟨ℕᵒᵖ, inferInstance, inferInstance, (Functor.const ℕᵒᵖ).obj (gm k), 𝟙 _,
    fun _ => isTorus_gm k, ⟨?_⟩⟩
  exact
    { lift := fun s => s.π.app (op 0)
      fac := fun s j => by
        have h := s.π.naturality (homOfLE (Nat.zero_le (unop j))).op
        simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp,
          Category.comp_id] at h
        simpa using h
      uniq := fun s m h => by simpa using h (op 0) }

/-- A genuinely infinite protorus: the limit of the squaring tower of `𝔾_m` is a protorus. -/
theorem isProtorus_limit_gmTower (k : Type) [Field k] : IsProtorus (limit (gmTower k)) :=
  ⟨ℕᵒᵖ, inferInstance, inferInstance, gmTower k, (limit.cone (gmTower k)).π,
    fun _ => isTorus_gm k, ⟨limit.isLimit _⟩⟩

/-- Every torus is a protorus (constant diagram over a point). -/
theorem isProtorus_of_isTorus {k : Type} [Field k] {T : CommAlgCat.{0} k ⥤ CommGrpCat.{0}}
    (hT : IsTorus T) : IsProtorus T :=
  ⟨Discrete PUnit, inferInstance, inferInstance, (Functor.const _).obj T,
    (Limits.constCone _ T).π, fun _ => hT, ⟨Limits.isLimitConstCone _ T⟩⟩

/-- Degenerate case: the trivial group functor is a torus (`n = 0`). -/
theorem isTorus_trivialGroup (k : Type) [Field k] : IsTorus (trivialGroup k) := by
  refine ⟨⟨CommAlgCat.of k k, ⟨{ homEquiv := ?_, homEquiv_comp := ?_ }⟩⟩, k, inferInstance,
    inferInstance, 0, inferInstance, inferInstance, fun R _ _ _ _ =>
      { toFun := fun _ => 1, invFun := fun _ => 1, left_inv := fun _ => rfl,
        right_inv := fun _ => funext fun i => i.elim0,
        map_mul' := fun _ _ => funext fun i => i.elim0 },
    fun _ _ _ _ _ _ _ _ _ _ _ _ => Subsingleton.elim _ _⟩
  · exact
      { toFun := fun _ => (1 : PUnit)
        invFun := fun _ => CommAlgCat.ofHom (Algebra.ofId k _)
        left_inv := fun f => CommAlgCat.hom_ext (Subsingleton.elim _ _)
        right_inv := fun _ => rfl }
  · intros
    rfl

/-- Degenerate case: the trivial group functor is a protorus. -/
theorem isProtorus_trivialGroup (k : Type) [Field k] : IsProtorus (trivialGroup k) :=
  isProtorus_of_isTorus (isTorus_trivialGroup k)

/-- Non-instance: the constant functor `ℤ` is not a torus (a torus is trivial on the zero
algebra). -/
theorem not_isTorus_constZ (k : Type) [Field k] : ¬ IsTorus (constZ k) := by
  rintro ⟨_, L, _, _, n, _, _, e, _⟩
  let a : (constZ k).obj (CommAlgCat.of k PUnit) := Multiplicative.ofAdd (1 : ℤ)
  have h : a = 1 := (e PUnit).injective (Subsingleton.elim _ _)
  exact one_ne_zero (Multiplicative.ofAdd.injective h)

/-- Non-instance: the constant functor `ℤ` is not a protorus (a limit of tori is trivial on
the zero algebra). -/
theorem not_isProtorus_constZ (k : Type) [Field k] : ¬ IsProtorus (constZ k) := by
  rintro ⟨J, _, _, D, π, hD, ⟨hl⟩⟩
  let A : CommAlgCat k := CommAlgCat.of k PUnit
  have hsub : ∀ j, Subsingleton ((D.obj j).obj A) := fun j => by
    obtain ⟨_, L, _, _, n, _, _, e, _⟩ := hD j
    exact (e PUnit).injective.subsingleton
  have hl' := Limits.isLimitOfPreserves ((evaluation _ _).obj A) hl
  have h := hl'.hom_ext (f := 𝟙 _)
    (f' := CommGrpCat.ofHom (1 : Multiplicative ℤ →* Multiplicative ℤ))
    (fun j => by ext x; exact (hsub j).elim _ _)
  have h1 := congrArg (fun f => f.hom (Multiplicative.ofAdd (1 : ℤ))) h
  exact one_ne_zero (Multiplicative.ofAdd.injective h1)

theorem not_isProtorus_mu2 (k : Type) [Field k] [IsAlgClosed k] (h2 : (2 : k) ≠ 0) :
    ¬ IsProtorus (mu2 k) := by
  intro hT
  let x : (mu2 k).obj (CommAlgCat.of k k) :=
    ⟨-1, by rw [MonoidHom.mem_ker, powMonoidHom_apply, neg_one_sq]⟩
  obtain ⟨y, hy⟩ := exists_sq_eq_of_isProtorus hT x
  have h1 : y ^ 2 = 1 := Subtype.ext y.2
  have h3 := congrArg (fun z : (mu2 k).obj (CommAlgCat.of k k) => ((z.1 : kˣ) : k))
    (h1.symm.trans hy)
  have h4 : (1 : k) = -1 := h3
  exact h2 (by linear_combination h4)

/-- `Res_{E/F} 𝔾_m` is an induced torus for every finite separable `E/F`. -/
theorem isInducedTorus_weilRestrictionGm (F E : Type) [Field F] [Field E] [Algebra F E]
    [Module.Finite F E] [Algebra.IsSeparable F E] : IsInducedTorus (weilRestrictionGm (F := F) E) :=
  ⟨PUnit, inferInstance, fun _ => E, fun _ => inferInstance, fun _ => inferInstance,
    fun _ => ⟨inferInstance, inferInstance⟩,
    ⟨NatIso.ofComponents (fun A => MulEquiv.toCommGrpIso (X := (weilRestrictionGm E).obj A)
      (Y := (inducedTorus fun _ : PUnit => E).obj A)
      (MulEquiv.piUnique fun _ : PUnit => (E ⊗[F] A)ˣ).symm) (fun f => by ext; rfl)⟩⟩

/-- Degenerate case: the trivial group functor is induced (the empty product). -/
theorem isInducedTorus_trivialGroup (k : Type) [Field k] : IsInducedTorus (trivialGroup k) := by
  refine ⟨PEmpty, inferInstance, PEmpty.elim, fun i => PEmpty.elim i, fun i => PEmpty.elim i,
    fun i => PEmpty.elim i, ⟨NatIso.ofComponents (fun A => MulEquiv.toCommGrpIso
      { toFun := fun _ i => PEmpty.elim i
        invFun := fun _ => PUnit.unit
        left_inv := fun _ => rfl
        right_inv := fun _ => funext fun i => PEmpty.elim i
        map_mul' := fun _ _ => funext fun i => PEmpty.elim i }) ?_⟩⟩
  intro _ _ _
  exact CommGrpCat.hom_ext (MonoidHom.ext fun _ => funext fun i => PEmpty.elim i)

/-- Non-instance: the additive group `𝔾_a` over `ℚ` is not an induced torus. -/
theorem not_isInducedTorus_ga : ¬ IsInducedTorus ga := by
  classical
  rintro ⟨ι, _, E, _, _, -, ⟨e⟩⟩
  let m : Multiplicative ℚ ≃* (∀ j, (E j ⊗[ℚ] ℚ)ˣ) :=
    (e.app (CommAlgCat.of ℚ ℚ)).commGroupIsoToMulEquiv
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i⟩⟩
  · have hs : Subsingleton (Multiplicative ℚ) := m.toEquiv.subsingleton
    exact zero_ne_one (Multiplicative.ofAdd.injective
      (Subsingleton.elim (Multiplicative.ofAdd (0 : ℚ)) (Multiplicative.ofAdd 1)))
  · have : Nontrivial (E i ⊗[ℚ] ℚ) := (Algebra.TensorProduct.rid ℚ ℚ (E i)).toEquiv.nontrivial
    have : CharZero (E i ⊗[ℚ] ℚ) :=
      charZero_of_injective_algebraMap (algebraMap ℚ (E i ⊗[ℚ] ℚ)).injective
    have hx : (Pi.mulSingle i (-1) : ∀ j, (E j ⊗[ℚ] ℚ)ˣ) ≠ 1 := by
      intro h
      have h1 := congrArg (fun y : ∀ j, (E j ⊗[ℚ] ℚ)ˣ => ((y i : (E i ⊗[ℚ] ℚ)ˣ) : E i ⊗[ℚ] ℚ)) h
      simp only [Pi.mulSingle_eq_same, Units.val_neg, Units.val_one, Pi.one_apply] at h1
      have h2 : (2 : E i ⊗[ℚ] ℚ) = 0 := by linear_combination -h1
      exact two_ne_zero h2
    have hx2 : (Pi.mulSingle i (-1) : ∀ j, (E j ⊗[ℚ] ℚ)ˣ) * Pi.mulSingle i (-1) = 1 := by
      rw [← Pi.mulSingle_mul, show ((-1 : (E i ⊗[ℚ] ℚ)ˣ) * -1) = 1 from Units.ext (by simp),
        Pi.mulSingle_one]
    have hy : m.symm (Pi.mulSingle i (-1)) * m.symm (Pi.mulSingle i (-1)) = 1 := by
      rw [← map_mul, hx2, map_one]
    have hy0 : m.symm (Pi.mulSingle i (-1)) = 1 := by
      have h' : Multiplicative.toAdd (m.symm (Pi.mulSingle i (-1))) +
          Multiplicative.toAdd (m.symm (Pi.mulSingle i (-1))) = 0 :=
        congrArg Multiplicative.toAdd hy
      have h0 : Multiplicative.toAdd (m.symm (Pi.mulSingle i (-1))) = 0 := by linarith
      exact congrArg Multiplicative.ofAdd h0
    exact hx (by simpa using congrArg m hy0)

/-- Non-instance: an empty `F`-scheme is not unirational (`U` must be nonempty). -/
theorem not_isUnirational_of_isEmpty (F : Type) [Field F] (X : Scheme.{0})
    [X.Over (Spec (CommRingCat.of F))] [IsEmpty X] : ¬ IsUnirational (F := F) X := by
  rintro ⟨n, U, f, ⟨x, hx⟩, -, -⟩
  exact @IsEmpty.false _ ‹IsEmpty X› (f.base (⟨x, hx⟩ : U))

/-- Degenerate case: the point `Spec F` is unirational over `F` (`n = 0`). -/
theorem isUnirational_spec (F : Type) [Field F] :
    letI : (Spec (CommRingCat.of F)).Over (Spec (CommRingCat.of F)) := ⟨𝟙 _⟩
    IsUnirational (F := F) (Spec (CommRingCat.of F)) := by
  have hs : Function.Surjective
      (𝔸(ULift.{0} (Fin 0); Spec (CommRingCat.of F)) ↘ Spec (CommRingCat.of F)) :=
    Surjective.surj
  obtain ⟨y, -⟩ := hs (IsLocalRing.closedPoint F)
  refine ⟨0, ⊤, (⊤ : (𝔸(ULift.{0} (Fin 0); Spec (CommRingCat.of F))).Opens).ι ≫
    (𝔸(ULift.{0} (Fin 0); Spec (CommRingCat.of F)) ↘ Spec (CommRingCat.of F)), ⟨y, trivial⟩,
    Category.comp_id _, ⟨Function.Surjective.denseRange fun x => ?_⟩⟩
  obtain ⟨z, rfl⟩ := hs x
  have hz : z ∈ Set.range (⊤ : (𝔸(ULift.{0} (Fin 0); Spec (CommRingCat.of F))).Opens).ι := by
    rw [Scheme.Opens.range_ι]
    trivial
  obtain ⟨w, rfl⟩ := hz
  exact ⟨w, rfl⟩

/-- The trivial character has stabilizer all of `Gal(L/F)` (so `F(χ) = F`). -/
theorem characterStabilizer_trivialCharacter {F L : Type} [Field F] [Field L] [Algebra F L]
    (T : CommAlgCat.{0} F ⥤ CommGrpCat.{0}) :
    characterStabilizer (trivialCharacter (L := L) T) = ⊤ :=
  eq_top_iff.mpr fun σ _ A _ => map_one (Algebra.TensorProduct.map σ.toAlgHom (AlgHom.id F A))

/-- The tautological character of `Res_{L/F} 𝔾_m` has trivial stabilizer (so `F(χ) = L`). -/
theorem characterStabilizer_id {F L : Type} [Field F] [Field L] [Algebra F L] :
    characterStabilizer (𝟙 (weilRestrictionGm (F := F) L)) = ⊥ := by
  refine eq_bot_iff.mpr fun σ hσ => (Subgroup.mem_bot).mpr (AlgEquiv.ext fun a => ?_)
  by_cases ha : a = 0
  · simp [ha]
  have h := hσ (CommAlgCat.of F F) (Units.map
    (Algebra.TensorProduct.includeLeft : L →ₐ[F] L ⊗[F] F).toRingHom.toMonoidHom (Units.mk0 a ha))
  have h' : (Algebra.TensorProduct.includeLeft : L →ₐ[F] L ⊗[F] F) (σ a) =
      Algebra.TensorProduct.includeLeft a := h
  exact Algebra.TensorProduct.includeLeft_injective (R := F) (S := F)
    (algebraMap F F).injective h'

/-- The tautological character evaluates on `L`-points as `a ⊗ 1 ↦ a`. -/
theorem characterOnPoints_id {F L : Type} [Field F] [Field L] [Algebra F L] (a : Lˣ) :
    characterOnPoints (𝟙 (weilRestrictionGm (F := F) L)) (Units.map
      (Algebra.TensorProduct.includeLeft : L →ₐ[F] L ⊗[F] L).toRingHom.toMonoidHom a) = a := by
  apply Units.ext
  show Algebra.TensorProduct.lmul' F ((a : L) ⊗ₜ[F] (1 : L)) = a
  simp

/-- The canonical character of `𝔾_m` is fixed by all of `Aut_F(L)` (so `F(χ) = F`). -/
theorem characterStabilizer_gmCharacter (F L : Type) [Field F] [Field L] [Algebra F L] :
    characterStabilizer (gmCharacter F L) = ⊤ := by
  refine eq_top_iff.mpr fun σ _ A t => ?_
  have h : (Algebra.TensorProduct.map σ.toAlgHom (AlgHom.id F A)).comp
      (Algebra.TensorProduct.map (Algebra.ofId F L) (AlgHom.id F A)) =
      Algebra.TensorProduct.map (Algebra.ofId F L) (AlgHom.id F A) := by
    refine Algebra.TensorProduct.ext (AlgHom.ext fun a => ?_) (AlgHom.ext fun a => ?_)
    · simp only [AlgHom.coe_comp, Function.comp_apply, Algebra.TensorProduct.includeLeft_apply,
        Algebra.TensorProduct.map_tmul, Algebra.ofId_apply, AlgHom.coe_id, id_eq, AlgHom.commutes]
    · simp only [AlgHom.coe_comp, AlgHom.coe_restrictScalars', Function.comp_apply,
        Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.map_tmul,
        map_one, AlgHom.coe_id, id_eq]
  exact DFunLike.congr_fun h (Units.val (α := F ⊗[F] A) t)

/-- The Galois action on the `L`-points of `𝔾_m = Res_{F/F} 𝔾_m` is the usual action of
`Aut_F(L)` on `Lˣ`, under `(F ⊗_F L)ˣ ≃ Lˣ`. -/
theorem unitsLid_galoisAction (F L : Type) [Field F] [Field L] [Algebra F L] (σ : L ≃ₐ[F] L)
    (c : (weilRestrictionGm (F := F) F).obj (CommAlgCat.of F L)) :
    unitsLid F L ((galoisAction L (weilRestrictionGm F)).smul σ c) = σ • unitsLid F L c := by
  apply Units.ext
  change Algebra.TensorProduct.lid F L (Algebra.TensorProduct.map (AlgHom.id F F) σ.toAlgHom
    (Units.val (α := F ⊗[F] L) c)) =
      σ (Algebra.TensorProduct.lid F L (Units.val (α := F ⊗[F] L) c))
  induction (Units.val (α := F ⊗[F] L) c) using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul a b =>
    simp only [Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq, AlgEquiv.coe_toAlgHom,
      Algebra.TensorProduct.lid_tmul, map_smul]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The canonical character of `𝔾_m` on `L`-points is `(F ⊗_F L)ˣ ≃ Lˣ`. -/
theorem characterOnPoints_gmCharacter (F L : Type) [Field F] [Field L] [Algebra F L]
    (c : (weilRestrictionGm (F := F) F).obj (CommAlgCat.of F L)) :
    characterOnPoints (gmCharacter F L) c = unitsLid F L c := by
  apply Units.ext
  change Algebra.TensorProduct.lmul' F (Algebra.TensorProduct.map (Algebra.ofId F L)
    (AlgHom.id F L) (Units.val (α := F ⊗[F] L) c)) =
      Algebra.TensorProduct.lid F L (Units.val (α := F ⊗[F] L) c)
  induction (Units.val (α := F ⊗[F] L) c) using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul a b =>
    simp only [Algebra.TensorProduct.map_tmul, Algebra.ofId_apply, AlgHom.coe_id, id_eq,
      Algebra.TensorProduct.lmul'_apply_tmul, Algebra.TensorProduct.lid_tmul, Algebra.smul_def]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- For the canonical character of `𝔾_m`, `characterRes` (the `Γ(χ)`-map `T(L) → Lˣ`) is
bijective. -/
theorem bijective_characterRes_gmCharacter (F L : Type) [Field F] [Field L] [Algebra F L] :
    Function.Bijective (characterRes (gmCharacter F L)).hom := by
  have hχ : Function.Bijective (characterOnPoints (gmCharacter F L)) := by
    have h : ⇑(characterOnPoints (gmCharacter F L)) = unitsLid F L :=
      funext (characterOnPoints_gmCharacter F L)
    rw [h]
    exact (unitsLid F L).bijective
  exact (Additive.ofMul.bijective.comp hχ).comp Additive.toMul.bijective

/-- For `T = 𝔾_m` and its canonical character (`Γ(χ)` everything, `F(χ) = F`), the map
`H²(Gal(L/F), Lˣ) → H²(Gal(L/F), Lˣ)` (the `L/F` layer of `H²(F, 𝔾_m) → Br(F)`) is an
isomorphism. -/
theorem isIso_brauerMap_gmCharacter (F L : Type) [Field F] [Field L] [Algebra F L]
    [FiniteDimensional F L] [IsGalois F L] : IsIso (brauerMap (gmCharacter F L)) := by
  have hS (g : L ≃ₐ[F] L) : g ∈ characterStabilizer (gmCharacter F L) := by
    rw [characterStabilizer_gmCharacter]
    exact Subgroup.mem_top g
  have hb := bijective_resCoindToHom _ hS _ _ _ (bijective_characterRes_gmCharacter F L)
  have : IsIso (Rep.resCoindToHom (characterStabilizer (gmCharacter F L)).subtype _ _
      (characterRes (gmCharacter F L))) :=
    (Rep.mkIso ((Rep.Hom.hom _).ofBijective hb)).isIso_hom
  exact IsIso.comp_isIso' (Functor.map_isIso (groupCohomology.functor ℤ (L ≃ₐ[F] L) 2) _)
    (Iso.isIso_hom _)

/-- Degenerate case: the trivial character gives the zero map `T(L) → Lˣ` of `Γ(χ)`-modules. -/
theorem characterRes_trivialCharacter {F L : Type} [Field F] [Field L] [Algebra F L]
    (T : CommAlgCat.{0} F ⥤ CommGrpCat.{0}) :
    characterRes (trivialCharacter (L := L) T) = 0 := by
  have h : characterOnPoints (trivialCharacter (L := L) T) = 1 :=
    MonoidHom.ext fun _ => map_one (Units.map
      (Algebra.TensorProduct.lmul' (S := L) F).toRingHom.toMonoidHom)
  ext x
  simp only [characterRes, h]
  rfl

/-- Degenerate case: the trivial character gives the zero map `H²(Gal(L/F), T(L)) → Br(L/F(χ))`. -/
theorem brauerMap_trivialCharacter {F L : Type} [Field F] [Field L] [Algebra F L]
    [FiniteDimensional F L] [IsGalois F L] (T : CommAlgCat.{0} F ⥤ CommGrpCat.{0}) :
    brauerMap (trivialCharacter (L := L) T) = 0 := by
  have h0 : Rep.resCoindToHom (characterStabilizer (trivialCharacter (L := L) T)).subtype _ _
      (characterRes (trivialCharacter (L := L) T)) = 0 := by
    rw [characterRes_trivialCharacter]
    ext x
    rfl
  unfold brauerMap
  rw [h0, Functor.map_zero]
  exact Limits.zero_comp

/-- Specification of (66): `characterHom ψ` followed by `Res_{F(χ)/F} 𝔾_m ⟶ Res_{L/F} 𝔾_m` is
`ψ`, i.e. `characterHom ψ` is a descent of `ψ` to `F(χ)`. -/
theorem characterHom_comp {F L : Type} [Field F] [Field L] [Algebra F L]
    {T : CommAlgCat.{0} F ⥤ CommGrpCat.{0}} (ψ : T ⟶ weilRestrictionGm L) :
    characterHom ψ ≫ weilRestrictionGmMap (characterField ψ).val = ψ := by
  have hinj (A : CommAlgCat.{0} F) :
      Function.Injective (Algebra.TensorProduct.map (characterField ψ).val (AlgHom.id F A)) :=
    Module.Flat.rTensor_preserves_injective_linearMap (M := A) (characterField ψ).val.toLinearMap
      (characterField ψ).val.toRingHom.injective
  refine NatTrans.ext (funext fun A => CommGrpCat.hom_ext (MonoidHom.ext fun t => ?_))
  exact congrArg Subtype.val
    ((MonoidHom.ofInjective (Units.map_injective (hinj A))).apply_symm_apply
      ((ψ.app A).hom.codRestrict _ _ t))

/-- Degenerate case: the trivial character descends to the trivial morphism
`T ⟶ Res_{F(χ)/F} 𝔾_m`. -/
theorem characterHom_trivialCharacter {F L : Type} [Field F] [Field L] [Algebra F L]
    (T : CommAlgCat.{0} F ⥤ CommGrpCat.{0}) :
    characterHom (trivialCharacter (L := L) T) = trivialCharacter T := by
  let g := (characterField (trivialCharacter (L := L) T)).val
  have hinj (A : CommAlgCat.{0} F) :
      Function.Injective (Algebra.TensorProduct.map g (AlgHom.id F A)) :=
    Module.Flat.rTensor_preserves_injective_linearMap (M := A) g.toLinearMap g.toRingHom.injective
  refine NatTrans.ext (funext fun A => CommGrpCat.hom_ext (MonoidHom.ext fun t =>
    Units.map_injective (hinj A) ?_))
  have h := congrArg (fun φ => (φ.app A).hom t) (characterHom_comp (trivialCharacter (L := L) T))
  refine h.trans ?_
  show (1 : (L ⊗[F] A)ˣ) = Units.map _ (1 : (characterField (trivialCharacter (L := L) T) ⊗[F] A)ˣ)
  exact (map_one _).symm

/-- For the tautological character of `Res_{L/F} 𝔾_m`, `F(χ) = L`. -/
theorem characterField_id {F L : Type} [Field F] [Field L] [Algebra F L] :
    characterField (𝟙 (weilRestrictionGm (F := F) L)) = ⊤ := by
  rw [characterField, characterStabilizer_id, IntermediateField.fixedField_bot]

/-- Degenerate case: for `L/F` finite Galois, a character fixed by all of `Gal(L/F)` has
`F(χ) = F`. -/
theorem characterField_eq_bot {F L : Type} [Field F] [Field L] [Algebra F L]
    [FiniteDimensional F L] [IsGalois F L] {T : CommAlgCat.{0} F ⥤ CommGrpCat.{0}}
    (ψ : T ⟶ weilRestrictionGm L) (h : characterStabilizer ψ = ⊤) : characterField ψ = ⊥ := by
  rw [characterField, h, IsGalois.fixedField_top]

end AlgebraicTorus.Sanity
