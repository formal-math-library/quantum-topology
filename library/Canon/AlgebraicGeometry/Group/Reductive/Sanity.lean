import Canon.AlgebraicGeometry.Group.Reductive
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.Topology.Algebra.Constructions

universe u

open CategoryTheory TensorProduct

noncomputable section

namespace AlgebraicGeometry.Scheme

/-- A connected group scheme is its own identity component (`(GL_n)° = GL_n`). -/
theorem identityComponent_eq_univ {K : Type u} [Field K] (G : Over (Spec (.of K))) [GrpObj G]
    [ConnectedSpace G.left] : identityComponent G = Set.univ :=
  PreconnectedSpace.connectedComponent_eq_univ _

/-- The identity component `G°` is connected. -/
theorem isConnected_identityComponent {K : Type u} [Field K] (G : Over (Spec (.of K)))
    [GrpObj G] : _root_.IsConnected (identityComponent G) :=
  isConnected_connectedComponent

/-- `(GL₁)° = GL₁`: `GL₁ = 𝔾_m = Spec K[T, T⁻¹]` (Mathlib's Hopf-algebra group scheme)
is connected, so its identity component is all of it. -/
theorem identityComponent_gl_one (K : Type u) [Field K] :
    identityComponent ((Spec (.of (LaurentPolynomial K))).asOver (Spec (.of K))) = Set.univ :=
  haveI : ConnectedSpace ((Spec (.of (LaurentPolynomial K))).asOver (Spec (.of K))).left :=
    (inferInstance : ConnectedSpace (PrimeSpectrum (LaurentPolynomial K)))
  identityComponent_eq_univ _

/-- `(O₁)° = SO₁ = 1 ≠ O₁`: for `2 ≠ 0` in `K`, `O₁ = μ₂ = Spec K[ℤ/2]` is two points
(`K[ℤ/2] ≅ K × K`, split by the idempotent `(1 + x)/2`), so `G°` is not all of `G`. -/
theorem identityComponent_mu_two_ne_univ (K : Type u) [Field K] (h2 : (2 : K) ≠ 0) :
    identityComponent ((Spec (.of (AddMonoidAlgebra K (ZMod 2)))).asOver (Spec (.of K))) ≠
      Set.univ := by
  intro h
  have hc : ConnectedSpace (PrimeSpectrum (AddMonoidAlgebra K (ZMod 2))) :=
    connectedSpace_iff_univ.mpr (h ▸ isConnected_identityComponent _)
  let e : AddMonoidAlgebra K (ZMod 2) :=
    AddMonoidAlgebra.single 0 (2⁻¹ : K) + AddMonoidAlgebra.single 1 (2⁻¹ : K)
  have he : IsIdempotentElem e := by
    have h11 : (1 + 1 : ZMod 2) = 0 := rfl
    have h4 : (2⁻¹ : K) * 2⁻¹ + 2⁻¹ * 2⁻¹ = 2⁻¹ := by field_simp; norm_num
    show e * e = e
    simp only [e, add_mul, mul_add, AddMonoidAlgebra.single_mul_single, zero_add, add_zero, h11]
    rw [add_comm (AddMonoidAlgebra.single 1 _) (AddMonoidAlgebra.single 0 _),
      add_add_add_comm, ← AddMonoidAlgebra.single_add, ← AddMonoidAlgebra.single_add, h4]
  have hcoeff : ∀ f : AddMonoidAlgebra K (ZMod 2), f = e → f.coeff 1 = 2⁻¹ := by
    rintro _ rfl
    simp [e]
  rcases isClopen_iff.mp (PrimeSpectrum.isClopen_iff.mpr ⟨e, he, rfl⟩) with h0 | h1
  · have := hcoeff 0 (he.eq_zero_of_isNilpotent ((PrimeSpectrum.basicOpen_eq_bot_iff e).mp
      (TopologicalSpace.Opens.ext h0))).symm
    simp at this
    exact h2 this.symm
  · have h1' : PrimeSpectrum.basicOpen (1 - e) = ⊥ := by
      refine TopologicalSpace.Opens.ext ?_
      rw [← PrimeSpectrum.zeroLocus_eq_basicOpen_of_isIdempotentElem e he]
      rw [← compl_compl (PrimeSpectrum.zeroLocus {e}),
        ← PrimeSpectrum.basicOpen_eq_zeroLocus_compl, h1]
      simp
    have := hcoeff 1 (sub_eq_zero.mp (he.one_sub.eq_zero_of_isNilpotent
      ((PrimeSpectrum.basicOpen_eq_bot_iff _).mp h1')))
    rw [AddMonoidAlgebra.one_def] at this
    simp at this
    exact h2 this.symm

end AlgebraicGeometry.Scheme

/-- `GL₁(ℝ)^+ = {x > 0}`: the identity component of `ℝˣ` is the positive reals. -/
theorem connectedComponentOfOne_units_real :
    (Subgroup.connectedComponentOfOne ℝˣ : Set ℝˣ) = {u : ℝˣ | 0 < (u : ℝ)} := by
  have hS : IsClopen {u : ℝˣ | 0 < (u : ℝ)} := by
    refine ⟨?_, isOpen_lt continuous_const Units.continuous_val⟩
    have : {u : ℝˣ | 0 < (u : ℝ)} = {u : ℝˣ | 0 ≤ (u : ℝ)} := by
      ext u; show 0 < (u : ℝ) ↔ 0 ≤ (u : ℝ)
      exact ⟨le_of_lt, fun h => lt_of_le_of_ne h (Ne.symm u.ne_zero)⟩
    rw [this]; exact isClosed_le continuous_const Units.continuous_val
  have hC : _root_.IsPreconnected {u : ℝˣ | 0 < (u : ℝ)} := by
    let g : ℝ → ℝˣ := fun x => ⟨Real.exp x, Real.exp (-x),
      by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero],
      by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]⟩
    have hg : Continuous g :=
      Units.continuous_iff.mpr ⟨Real.continuous_exp, Real.continuous_exp.comp continuous_neg⟩
    have hr : Set.range g = {u : ℝˣ | 0 < (u : ℝ)} := by
      ext u; constructor
      · rintro ⟨x, rfl⟩; exact Real.exp_pos x
      · intro hu; exact ⟨Real.log u, Units.ext (Real.exp_log hu)⟩
    rw [← hr]; exact isPreconnected_range hg
  show connectedComponent (1 : ℝˣ) = _
  exact Set.Subset.antisymm (hS.connectedComponent_subset (by simp))
    (hC.subset_connectedComponent (by simp))

/-- `GL₁(ℚ)^+ = GL₁(ℚ) ∩ GL₁(ℝ)^+` is the group of positive rationals. -/
theorem mem_comapConnectedComponentOfOne_rat (q : ℚˣ) :
    q ∈ Subgroup.comapConnectedComponentOfOne (Units.map (Rat.castHom ℝ).toMonoidHom) ↔
      0 < (q : ℚ) := by
  rw [Subgroup.comapConnectedComponentOfOne, Subgroup.mem_comap, ← SetLike.mem_coe,
    connectedComponentOfOne_units_real]
  simp

/-- If `H` is connected then `Γ^+ = Γ` for every `i : Γ → H`. -/
theorem comapConnectedComponentOfOne_eq_top {Γ H : Type*} [Group Γ] [Group H]
    [TopologicalSpace H] [IsTopologicalGroup H] [ConnectedSpace H] (i : Γ →* H) :
    Subgroup.comapConnectedComponentOfOne i = ⊤ := by
  refine eq_top_iff.mpr fun x _ => ?_
  show i x ∈ connectedComponent (1 : H)
  rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial

namespace AlgebraicGroup

/-- The group `Rˣ ⋉ R` of affine maps `x ↦ a x + b` of `R`. -/
@[ext] structure Aff (R : Type u) [CommRing R] where
  /-- The linear part. -/
  a : Rˣ
  /-- The translation part. -/
  b : R

namespace Aff

variable {R : Type u} [CommRing R]

instance : Mul (Aff R) := ⟨fun x y => ⟨x.a * y.a, x.b + x.a * y.b⟩⟩
instance : One (Aff R) := ⟨⟨1, 0⟩⟩
instance : Inv (Aff R) := ⟨fun x => ⟨x.a⁻¹, -(↑x.a⁻¹ * x.b)⟩⟩

@[simp] theorem mul_a (x y : Aff R) : (x * y).a = x.a * y.a := rfl
@[simp] theorem mul_b (x y : Aff R) : (x * y).b = x.b + x.a * y.b := rfl
@[simp] theorem one_a : (1 : Aff R).a = 1 := rfl
@[simp] theorem one_b : (1 : Aff R).b = 0 := rfl
@[simp] theorem inv_a (x : Aff R) : x⁻¹.a = x.a⁻¹ := rfl
@[simp] theorem inv_b (x : Aff R) : x⁻¹.b = -(↑x.a⁻¹ * x.b) := rfl

instance : Group (Aff R) := Group.ofLeftAxioms
  (fun x y z => Aff.ext (mul_assoc _ _ _) (by simp only [mul_b, mul_a, Units.val_mul]; ring))
  (fun x => Aff.ext (one_mul _) (by simp))
  (fun x => Aff.ext (inv_mul_cancel _) (by simp))

end Aff

/-- The group functor `R ↦ Rˣ ⋉ R` (`𝔾_m ⋉ 𝔾_a`) over `k`. -/
def affFunctor (k : Type u) [CommRing k] : CommAlgCat.{u} k ⥤ GrpCat.{u} where
  obj R := GrpCat.of (Aff R)
  map f := GrpCat.ofHom
    { toFun := fun x => ⟨Units.map f.hom.toRingHom.toMonoidHom x.a, f.hom x.b⟩
      map_one' := Aff.ext (map_one _) (map_zero f.hom)
      map_mul' := fun x y => Aff.ext (map_mul _ _ _) (by simp) }
  map_id _ := GrpCat.hom_ext (MonoidHom.ext fun _ => rfl)
  map_comp _ _ := GrpCat.hom_ext (MonoidHom.ext fun _ => rfl)

/-- The trivial morphism `A → B` of group functors. -/
def trivialHom {C : Type*} [Category C] (A B : C ⥤ GrpCat.{u}) : A ⟶ B where
  app _ := GrpCat.ofHom 1
  naturality _ _ f := GrpCat.hom_ext (MonoidHom.ext fun _ => (map_one (B.map f).hom).symm)

/-- The trivial morphism `A → B` of commutative group functors. -/
def trivialCommHom {C : Type*} [Category C] (A B : C ⥤ CommGrpCat.{u}) : A ⟶ B where
  app _ := CommGrpCat.ofHom 1
  naturality _ _ f := CommGrpCat.hom_ext (MonoidHom.ext fun _ => (map_one (B.map f).hom).symm)

/-- The commutative group functor `𝔾_m : R ↦ Rˣ` over `k`. -/
def unitsFunctor (k : Type u) [CommRing k] : CommAlgCat.{u} k ⥤ CommGrpCat.{u} where
  obj R := CommGrpCat.of Rˣ
  map f := CommGrpCat.ofHom (Units.map f.hom.toRingHom.toMonoidHom)
  map_id _ := CommGrpCat.hom_ext (MonoidHom.ext fun _ => rfl)
  map_comp _ _ := CommGrpCat.hom_ext (MonoidHom.ext fun _ => rfl)

/-- The linear-part projection `𝔾_m ⋉ 𝔾_a → 𝔾_m`, `x ↦ a x + b` to `a`. Its kernel
`G^der = 𝔾_a` is commutative. -/
def affLinearPart (k : Type u) [CommRing k] :
    affFunctor k ⟶ unitsFunctor k ⋙ forget₂ CommGrpCat GrpCat where
  app R := GrpCat.ofHom ({ toFun := fun x => x.a, map_one' := rfl, map_mul' := fun _ _ => rfl } :
    Aff R →* Rˣ)
  naturality _ _ _ := GrpCat.hom_ext (MonoidHom.ext fun _ => rfl)

section Centre

variable {k : Type u} [CommRing k] (G : CommAlgCat.{u} k ⥤ GrpCat.{u})

/-- The centre of the trivial subgroup functor is trivial (not the centraliser `G`). -/
theorem centerOf_bot (R : CommAlgCat.{u} k) : centerOf G (fun _ => ⊥) R = ⊥ :=
  eq_bot_iff.mpr fun _ hg => hg.1

/-- A commutative group functor is its own centre. -/
theorem center_eq_top (T : CommAlgCat.{u} k ⥤ CommGrpCat.{u}) (R : CommAlgCat.{u} k) :
    center (T ⋙ forget₂ CommGrpCat GrpCat) R = ⊤ :=
  eq_top_iff.mpr fun _ _ => ⟨trivial, fun S _ _ _ => mul_comm (G := T.obj S) _ _⟩

/-- `Z(G)` is scheme-theoretic: for `G = 𝔾_m ⋉ 𝔾_a` over `𝔽₂`, `x ↦ x + 1` is central in the
abstract group `G(𝔽₂)` but does not lie in `Z(G)(𝔽₂)` (it fails to commute in `G(𝔽₂[t^±])`). -/
theorem exists_mem_center_notMem_center :
    ∃ (R : CommAlgCat.{0} (ZMod 2)) (g : (affFunctor (ZMod 2)).obj R),
      g ∈ Subgroup.center ((affFunctor (ZMod 2)).obj R) ∧ g ∉ center (affFunctor (ZMod 2)) R := by
  refine ⟨.of (ZMod 2) (ZMod 2), (⟨1, 1⟩ : Aff (ZMod 2)), ?_, ?_⟩
  · refine Subgroup.mem_center_iff.mpr fun h => ?_
    have key : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
    have ha : (h : Aff (ZMod 2)).a = 1 := Units.ext (key _ (Units.ne_zero _))
    refine Aff.ext (show h.a * 1 = 1 * h.a by rw [mul_one, one_mul]) ?_
    show h.b + ↑h.a * 1 = 1 + ↑(1 : (ZMod 2)ˣ) * h.b
    rw [ha, Units.val_one, one_mul, one_mul]; exact add_comm _ _
  · rintro ⟨-, hc⟩
    obtain ⟨u, hu⟩ := LaurentPolynomial.isUnit_T (R := ZMod 2) 1
    let φ := Algebra.ofId (ZMod 2) (LaurentPolynomial (ZMod 2))
    have h1 : φ 1 + ↑(Units.map φ.toRingHom.toMonoidHom 1) * 0 = 0 + ↑u * φ 1 :=
      congrArg Aff.b (hc (.of (ZMod 2) (LaurentPolynomial (ZMod 2))) (CommAlgCat.ofHom φ)
        (⟨u, 0⟩ : Aff _) trivial)
    have h2 : (1 : LaurentPolynomial (ZMod 2)) = u := by simpa using h1
    have hT : (LaurentPolynomial.T 1 : LaurentPolynomial (ZMod 2)) ≠ 1 := by
      rw [← LaurentPolynomial.T_zero]; intro h
      have := congrArg AddMonoidAlgebra.coeff h
      exact one_ne_zero ((Finsupp.single_left_inj one_ne_zero).mp this)
    exact hT (hu ▸ h2.symm)

/-- The derived group of a torus is trivial, hence so is its centre `Z₀`. -/
theorem derivedCenter_id {D : CommAlgCat.{u} k ⥤ CommGrpCat.{u}} (R : CommAlgCat.{u} k) :
    derivedCenter (𝟙 (D ⋙ forget₂ CommGrpCat GrpCat)) R = ⊥ :=
  eq_bot_iff.mpr fun _ hg => Subgroup.mem_bot.mpr (MonoidHom.mem_ker.mp hg.1)

/-- `Z₀ ⊆ G^der = ker (G → D)`. -/
theorem derivedCenter_le_ker {D : CommAlgCat.{u} k ⥤ CommGrpCat.{u}}
    (π : G ⟶ D ⋙ forget₂ CommGrpCat GrpCat) (R : CommAlgCat.{u} k) :
    derivedCenter π R ≤ (π.app R).hom.ker :=
  fun _ hg => hg.1

/-- `Z(G) ∩ G^der ⊆ Z₀ = Z(G^der)`: an element central in `G` is central in `G^der`. -/
theorem center_inf_ker_le_derivedCenter {D : CommAlgCat.{u} k ⥤ CommGrpCat.{u}}
    (π : G ⟶ D ⋙ forget₂ CommGrpCat GrpCat) (R : CommAlgCat.{u} k) :
    center G R ⊓ (π.app R).hom.ker ≤ derivedCenter π R := fun _ hg =>
  ⟨(Subgroup.mem_inf.mp hg).2, fun S f h _ => (Subgroup.mem_inf.mp hg).1.2 S f h trivial⟩

/-- For `G = 𝔾_m ⋉ 𝔾_a`, `G^der = 𝔾_a` (kernel of the linear part) is commutative, so
`Z₀ = Z(G^der)` is all of `G^der`. -/
theorem derivedCenter_affLinearPart (R : CommAlgCat.{u} k) :
    derivedCenter (affLinearPart k) R = ((affLinearPart k).app R).hom.ker := by
  refine le_antisymm (fun _ hg => hg.1) fun g hg => ⟨hg, fun S f h hh => ?_⟩
  have key : ∀ x y : Aff S, x.a = 1 → y.a = 1 → x * y = y * x := fun x y hx hy =>
    Aff.ext (by rw [Aff.mul_a, Aff.mul_a, hx, hy]) (by
      rw [Aff.mul_b, Aff.mul_b, hx, hy, Units.val_one, one_mul, one_mul, add_comm])
  have hga : Aff.a (R := R) g = 1 := MonoidHom.mem_ker.mp hg
  exact key _ _ (show Units.map f.hom.toRingHom.toMonoidHom (Aff.a (R := R) g) = 1 by
    rw [hga, map_one]) (MonoidHom.mem_ker.mp hh)

/-- `Z₀ = Z(G^der)` is not `Z(G) ∩ G^der`: for `G = 𝔾_m ⋉ 𝔾_a` over a nontrivial `k`, the
translation `x ↦ x + 1` lies in `Z(G^der)(k)` but not in `Z(G)(k)` (it fails to commute with
`x ↦ t x` in `G(k[t^±])`). -/
theorem center_inf_ker_lt_derivedCenter_affLinearPart [Nontrivial k] :
    center (affFunctor k) (.of k k) ⊓ ((affLinearPart k).app (.of k k)).hom.ker <
      derivedCenter (affLinearPart k) (.of k k) := by
  refine SetLike.lt_iff_le_and_exists.mpr ⟨center_inf_ker_le_derivedCenter _ _ _,
    (⟨1, 1⟩ : Aff k), ?_, ?_⟩
  · rw [derivedCenter_affLinearPart]
    exact MonoidHom.mem_ker.mpr rfl
  · intro hg
    have hc := (Subgroup.mem_inf.mp hg).1.2
    obtain ⟨u, hu⟩ := LaurentPolynomial.isUnit_T (R := k) 1
    let φ := Algebra.ofId k (LaurentPolynomial k)
    have h1 : φ 1 + ↑(Units.map φ.toRingHom.toMonoidHom 1) * 0 = 0 + ↑u * φ 1 :=
      congrArg Aff.b (hc (.of k (LaurentPolynomial k)) (CommAlgCat.ofHom φ)
        (⟨u, 0⟩ : Aff _) trivial)
    have h2 : (1 : LaurentPolynomial k) = u := by simpa using h1
    have hT : (LaurentPolynomial.T 1 : LaurentPolynomial k) ≠ 1 := by
      rw [← LaurentPolynomial.T_zero]; intro h
      have := congrArg AddMonoidAlgebra.coeff h
      exact one_ne_zero ((Finsupp.single_left_inj one_ne_zero).mp this)
    exact hT (hu ▸ h2.symm)

/-- If `G` is its own adjoint group (`π = id`), its centre is trivial. -/
theorem center_eq_bot_of_isAdjointQuotient_id (h : IsAdjointQuotient (𝟙 G))
    (R : CommAlgCat.{u} k) : center G R = ⊥ := by
  rw [← h.ker_eq_center R]
  exact eq_bot_iff.mpr fun _ hg => Subgroup.mem_bot.mpr (MonoidHom.mem_ker.mp hg)

/-- A nontrivial commutative group functor is not its own adjoint group (`G^ad = G/G = 1`). -/
theorem not_isAdjointQuotient_id (T : CommAlgCat.{u} k ⥤ CommGrpCat.{u}) (R : CommAlgCat.{u} k)
    (x : (T ⋙ forget₂ CommGrpCat GrpCat).obj R) (hx : x ≠ 1) :
    ¬ IsAdjointQuotient (𝟙 (T ⋙ forget₂ CommGrpCat GrpCat)) := fun h => by
  have h1 := center_eq_bot_of_isAdjointQuotient_id _ h R
  rw [center_eq_top] at h1
  have hx1 : x ∈ (⊤ : Subgroup ((T ⋙ forget₂ CommGrpCat GrpCat).obj R)) := Subgroup.mem_top x
  rw [h1] at hx1
  exact hx (Subgroup.mem_bot.mp hx1)

/-- `G^ad = 1` for commutative `G`: the map `T → 1` to the constant one-point functor is an adjoint
quotient (`1` is corepresented by `k`, `ker = T = Z(T)`, and points lift with `S = R`). -/
theorem isAdjointQuotient_trivialHom (T : CommAlgCat.{u} k ⥤ CommGrpCat.{u}) :
    IsAdjointQuotient (trivialHom (T ⋙ forget₂ CommGrpCat GrpCat)
      ((Functor.const (CommAlgCat.{u} k)).obj (GrpCat.of PUnit.{u + 1}))) where
  corepresentable := Functor.CorepresentableBy.isCorepresentable
    { homEquiv {R} :=
        { toFun := fun _ => PUnit.unit
          invFun := fun _ => CommAlgCat.ofHom (Algebra.ofId k R)
          left_inv := fun _ => CommAlgCat.hom_ext (Subsingleton.elim _ _)
          right_inv := fun _ => rfl }
      homEquiv_comp := fun _ _ => rfl }
  ker_eq_center R := by
    rw [center_eq_top]
    exact MonoidHom.ker_one
  locally_surjective R _ := ⟨R, 𝟙 R, RingHom.FaithfullyFlat.of_bijective Function.bijective_id,
    RingHom.FinitePresentation.id R, 1, rfl⟩

end Centre

section Derived

variable {F : Type u} [Field F] {D : CommAlgCat.{u} F ⥤ CommGrpCat.{u}}

/-- An affine commutative group, for instance the additive group or a torus, is its own quotient by
its (trivial) derived group. -/
theorem isQuotientByDerivedGroup_id (hD : (D ⋙ forget CommGrpCat).IsCorepresentable) :
    IsQuotientByDerivedGroup (𝟙 (D ⋙ forget₂ CommGrpCat GrpCat)) := by
  refine ⟨hD, fun T _ φ => ⟨{ app R := CommGrpCat.ofHom (φ.app R).hom
                              naturality := fun R S f => CommGrpCat.hom_ext (MonoidHom.ext
                                fun x => congrArg (fun m => m.hom x) (φ.naturality f)) },
    NatTrans.ext (funext fun R => GrpCat.hom_ext (MonoidHom.ext fun x => rfl)),
    fun ψ hψ => NatTrans.ext (funext fun R => CommGrpCat.hom_ext (MonoidHom.ext fun x =>
      congrArg (fun α : D ⋙ forget₂ CommGrpCat GrpCat ⟶ T ⋙ forget₂ CommGrpCat GrpCat =>
        (α.app R).hom x) hψ))⟩⟩

/-- An affine commutative group over `ℚ` is its own quotient by its derived group, also when it is
no torus. Catches the universal map to a torus, which for the additive group is the map to `1`. -/
theorem isQuotientByDerivedGroup_id_rat :
    ∀ D : CommAlgCat.{0} ℚ ⥤ CommGrpCat.{0}, (D ⋙ forget CommGrpCat).IsCorepresentable →
      IsQuotientByDerivedGroup (𝟙 (D ⋙ forget₂ CommGrpCat GrpCat)) :=
  fun _ hD => isQuotientByDerivedGroup_id hD

/-- The kernel of `G → G/G^der` is the least one: it lies in the kernel of every homomorphism from
`G` to an affine commutative group. -/
theorem ker_le_ker_of_isQuotientByDerivedGroup {G : CommAlgCat.{u} F ⥤ GrpCat.{u}}
    {π : G ⟶ D ⋙ forget₂ CommGrpCat GrpCat} (hπ : IsQuotientByDerivedGroup π)
    {A : CommAlgCat.{u} F ⥤ CommGrpCat.{u}} (hA : (A ⋙ forget CommGrpCat).IsCorepresentable)
    (φ : G ⟶ A ⋙ forget₂ CommGrpCat GrpCat) (R : CommAlgCat.{u} F) :
    (π.app R).hom.ker ≤ (φ.app R).hom.ker := by
  intro g hg
  obtain ⟨ψ, rfl, -⟩ := hπ.2 A hA φ
  change (ψ.app R).hom ((π.app R).hom g) = 1
  rw [MonoidHom.mem_ker.mp hg, map_one]

/-- The commutators of the points lie in the kernel of `G → G/G^der`. -/
theorem commutator_le_ker_of_isQuotientByDerivedGroup {G : CommAlgCat.{u} F ⥤ GrpCat.{u}}
    (π : G ⟶ D ⋙ forget₂ CommGrpCat GrpCat) (R : CommAlgCat.{u} F) :
    commutator (G.obj R) ≤ (π.app R).hom.ker :=
  Abelianization.commutator_subset_ker (A := D.obj R) (π.app R).hom

/-- A map from an affine commutative group that kills a point `x ≠ 1` does not exhibit `G/G^der`:
the map from the additive group to `1` does not. -/
theorem not_isQuotientByDerivedGroup_of_mem_ker (hD : (D ⋙ forget CommGrpCat).IsCorepresentable)
    {E : CommAlgCat.{u} F ⥤ CommGrpCat.{u}}
    (π : D ⋙ forget₂ CommGrpCat GrpCat ⟶ E ⋙ forget₂ CommGrpCat GrpCat)
    {R : CommAlgCat.{u} F} (x : D.obj R) (hx : x ≠ 1) (hπx : (π.app R).hom x = 1) :
    ¬ IsQuotientByDerivedGroup π := fun h =>
  hx (ker_le_ker_of_isQuotientByDerivedGroup h hD (𝟙 _) R hπx)

/-- The trivial map from a nontrivial affine commutative group to itself does not exhibit
`G/G^der`. -/
theorem not_isQuotientByDerivedGroup_trivial (hD : (D ⋙ forget CommGrpCat).IsCorepresentable)
    {R : CommAlgCat.{u} F} (x : D.obj R) (hx : x ≠ 1) :
    ¬ IsQuotientByDerivedGroup
      (trivialHom (D ⋙ forget₂ CommGrpCat GrpCat) (D ⋙ forget₂ CommGrpCat GrpCat)) :=
  not_isQuotientByDerivedGroup_of_mem_ker hD _ x hx rfl

/-- Uniqueness matters: the map from the trivial group to a nontrivial affine commutative group `D`
is not `G → G/G^der` (both `id_D` and the trivial endomorphism of `D` extend the trivial map). -/
theorem not_isQuotientByDerivedGroup_of_trivial (hD : (D ⋙ forget CommGrpCat).IsCorepresentable)
    {R : CommAlgCat.{u} F} (x : D.obj R) (hx : x ≠ 1) :
    ¬ IsQuotientByDerivedGroup (trivialHom ((Functor.const (CommAlgCat.{u} F)).obj
      (GrpCat.of PUnit.{u + 1})) (D ⋙ forget₂ CommGrpCat GrpCat)) := by
  rintro ⟨-, h⟩
  obtain ⟨ψ, -, huniq⟩ := h D hD (trivialHom _ _)
  have h1 := huniq (𝟙 D) (NatTrans.ext (funext fun R => GrpCat.hom_ext
    (MonoidHom.ext fun y => rfl)))
  have h2 := huniq (trivialCommHom D D) (NatTrans.ext (funext fun R => GrpCat.hom_ext
    (MonoidHom.ext fun y => rfl)))
  exact hx (congrArg (fun α : D ⟶ D => (α.app R).hom x) (h1.trans h2.symm))

end Derived

end AlgebraicGroup

namespace AlgebraicTorus.SplitTorusRep

section General

variable {k X V : Type*} [Field k] [AddCommGroup X] [AddCommGroup V] [Module k V]

/-- `v ∈ V_χ` iff `ρ(v) = χ ⊗ v`. -/
theorem mem_weightSpace_iff (ρ : SplitTorusRep k X V) (χ : X) (v : V) :
    v ∈ ρ.weightSpace χ ↔ ρ.coaction v = AddMonoidAlgebra.single χ 1 ⊗ₜ v := by
  rw [weightSpace, LinearMap.mem_ker, LinearMap.sub_apply, TensorProduct.mk_apply, sub_eq_zero]

/-- The coefficient at `χ`, `k[X] → k`. -/
def coeffAt (χ : X) : AddMonoidAlgebra k X →ₗ[k] k :=
  Finsupp.lapply χ ∘ₗ (AddMonoidAlgebra.coeffLinearEquiv k).toLinearMap

omit [AddCommGroup X] in
theorem coeffAt_single (χ x : X) :
    coeffAt χ (AddMonoidAlgebra.single x (1 : k)) = Finsupp.single x (1 : k) χ := rfl

/-- Weight spaces for distinct characters meet in `0`. -/
theorem disjoint_weightSpace (ρ : SplitTorusRep k X V) {χ χ' : X} (h : χ ≠ χ') :
    Disjoint (ρ.weightSpace χ) (ρ.weightSpace χ') := by
  rw [Submodule.disjoint_def]
  intro v hv hv'
  rw [mem_weightSpace_iff] at hv hv'
  have e := congrArg ((TensorProduct.lid k V).toLinearMap ∘ₗ (coeffAt χ).rTensor V)
    (hv.symm.trans hv')
  simpa [coeffAt_single, Finsupp.single_apply, h.symm] using e

/-- The counit law forces the coaction to be injective (`ρ(1) = id`). -/
theorem coaction_injective (ρ : SplitTorusRep k X V) : Function.Injective ρ.coaction :=
  fun v v' h => by
    have e1 := LinearMap.congr_fun ρ.counit_comp v
    have e2 := LinearMap.congr_fun ρ.counit_comp v'
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at e1 e2
    rw [← e1, ← e2, h]

end General

section Diagonal

variable {k X : Type*} [Field k] [AddCommGroup X] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The coaction of the diagonal representation on `k^ι` with weights `w`. -/
def diagCoaction (w : ι → X) : (ι → k) →ₗ[k] AddMonoidAlgebra k X ⊗[k] (ι → k) :=
  ∑ i, TensorProduct.mk k _ _ (AddMonoidAlgebra.single (w i) 1) ∘ₗ
    LinearMap.single k (fun _ => k) i ∘ₗ LinearMap.proj i

omit [AddCommGroup X] in
theorem diagCoaction_single (w : ι → X) (i : ι) (x : k) :
    diagCoaction w (Pi.single i x) = AddMonoidAlgebra.single (w i) 1 ⊗ₜ Pi.single i x := by
  rw [diagCoaction, LinearMap.sum_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · intro h; exact absurd (Finset.mem_univ i) h

omit [AddCommGroup X] in
theorem diagCoaction_counit (w : ι → X) :
    (TensorProduct.lid k (ι → k)).toLinearMap ∘ₗ
      (Coalgebra.counit (R := k) (A := AddMonoidAlgebra k X)).rTensor (ι → k) ∘ₗ
        diagCoaction w = LinearMap.id :=
  LinearMap.pi_ext fun i x => by
    simp [diagCoaction_single, AddMonoidAlgebra.counit_single, CommSemiring.counit_apply]

omit [AddCommGroup X] in
theorem diagCoaction_coassoc (w : ι → X) :
    (TensorProduct.assoc k _ _ (ι → k)).toLinearMap ∘ₗ
      (Coalgebra.comul (R := k) (A := AddMonoidAlgebra k X)).rTensor (ι → k) ∘ₗ diagCoaction w =
        (diagCoaction w).lTensor _ ∘ₗ diagCoaction w :=
  LinearMap.pi_ext fun i x => by
    simp only [LinearMap.comp_apply, diagCoaction_single, LinearMap.rTensor_tmul,
      LinearMap.lTensor_tmul, AddMonoidAlgebra.comul_single, CommSemiring.comul_apply,
      TensorProduct.map_tmul, LinearEquiv.coe_coe, TensorProduct.assoc_tmul]
    rfl

/-- The diagonal representation of `Spec k[X]` on `k^ι`, `e_i` of weight `w i`. -/
def diagRep (w : ι → X) : SplitTorusRep k X (ι → k) where
  coaction := diagCoaction w
  counit_comp := diagCoaction_counit w
  coassoc := diagCoaction_coassoc w

/-- The characters occurring in the diagonal representation are exactly its weights. -/
theorem occurs_diagRep_iff (w : ι → X) (χ : X) :
    (diagRep (k := k) w).Occurs χ ↔ ∃ i, w i = χ := by
  constructor
  · intro h
    obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).mp h
    rw [mem_weightSpace_iff] at hv
    change diagCoaction w v = _ at hv
    obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
      by_contra! H; exact hv0 (funext H)
    refine ⟨i, by_contra fun hne => hi ?_⟩
    let E : AddMonoidAlgebra k X ⊗[k] (ι → k) →ₗ[k] k := LinearMap.proj i ∘ₗ
      (TensorProduct.lid k (ι → k)).toLinearMap ∘ₗ (coeffAt χ).rTensor (ι → k)
    have h2 : E (AddMonoidAlgebra.single χ 1 ⊗ₜ v) = v i := by simp [E, coeffAt_single]
    have h3 : E (diagCoaction w v) = 0 := by
      conv_lhs => rw [← Finset.univ_sum_single v]
      simp only [map_sum, diagCoaction_single]
      rw [Finset.sum_eq_single i]
      · simp [E, coeffAt_single, hne]
      · intro j _ hj; simp [E, Ne.symm hj]
      · simp
    rw [hv] at h3
    exact h2.symm.trans h3
  · rintro ⟨i, rfl⟩
    exact (Submodule.ne_bot_iff _).mpr ⟨Pi.single i 1,
      (mem_weightSpace_iff _ _ _).mpr (diagCoaction_single w i 1), by simp⟩

/-- Test (`U₁` on `ℝ²` by rotation through `nθ`, diagonalised over `ℂ`: weights `n`, `-n`):
`z^n` and `z^{-n}` occur, the trivial character does not. -/
theorem occurs_rotation {n : ℤ} (hn : n ≠ 0) :
    (diagRep (k := k) ![n, -n]).Occurs n ∧ (diagRep (k := k) ![n, -n]).Occurs (-n) ∧
      ¬ (diagRep (k := k) ![n, -n]).Occurs 0 := by
  refine ⟨(occurs_diagRep_iff _ _).mpr ⟨0, rfl⟩, (occurs_diagRep_iff _ _).mpr ⟨1, rfl⟩,
    fun h => ?_⟩
  obtain ⟨i, hi⟩ := (occurs_diagRep_iff _ _).mp h
  fin_cases i <;> simp at hi <;> exact hn hi

/-- Sign convention: on the weight-`1` line, `z` occurs and `z⁻¹` does not. -/
theorem occurs_weight_one :
    (diagRep (k := k) ![(1 : ℤ)]).Occurs 1 ∧ ¬ (diagRep (k := k) ![(1 : ℤ)]).Occurs (-1) := by
  refine ⟨(occurs_diagRep_iff _ _).mpr ⟨0, rfl⟩, fun h => ?_⟩
  obtain ⟨i, hi⟩ := (occurs_diagRep_iff _ _).mp h
  fin_cases i; simp at hi

/-- `λ(z) = diag(z, 1)` in `PGL₂`: `Ad ∘ λ` on `𝔰𝔩₂` has weights `1, 0, -1`, so it is minuscule. -/
theorem isMinuscule_pgl2 : (diagRep (k := k) ![(1 : ℤ), 0, -1]).IsMinuscule := by
  intro n hn
  obtain ⟨i, rfl⟩ := (occurs_diagRep_iff _ _).mp hn
  fin_cases i <;> simp

/-- `λ(z) = diag(z, z⁻¹)` (the coroot of `SL₂`, in `PGL₂`): weights `2, 0, -2`; not minuscule. -/
theorem not_isMinuscule_two : ¬ (diagRep (k := k) ![(2 : ℤ), 0, -2]).IsMinuscule := by
  intro h
  rcases h 2 ((occurs_diagRep_iff _ _).mpr ⟨0, rfl⟩) with h | h | h <;> norm_num at h

/-- `Lie G = 0` (a finite group): the empty representation is minuscule. -/
theorem isMinuscule_zero : (diagRep (k := k) (X := ℤ) (Fin.elim0 : Fin 0 → ℤ)).IsMinuscule := by
  intro n hn
  obtain ⟨i, -⟩ := (occurs_diagRep_iff _ _).mp hn
  exact i.elim0

end Diagonal

end AlgebraicTorus.SplitTorusRep

namespace AlgebraicTorus

variable {F K : Type u} [Field F] [Field K] [Algebra F K]

/-- The diagonal cocharacter `a ↦ 1 ⊗ a` (the norm element `Σ σ ∈ ℤ[Gal(K/F)]`; helper). -/
def diagCocharacter (F K : Type u) [Field F] [Field K] [Algebra F K] :
    ∀ (A : Type u) [CommRing A] [Algebra F A] [Algebra K A] [IsScalarTower F K A],
      Aˣ →* (K ⊗[F] A)ˣ :=
  fun A _ _ _ _ => Units.map
    (Algebra.TensorProduct.includeRight : A →ₐ[F] K ⊗[F] A).toRingHom.toMonoidHom

/-- For `K = F` (finite Galois of degree `1`), `μ_univ` is the identity cocharacter `a ↦ 1 ⊗ a`
of `𝔾_m`. -/
theorem isUniversalCocharacter_self : IsUniversalCocharacter (diagCocharacter F F) := by
  intro A _ _ _ _ a
  refine ⟨by simp [diagCocharacter], fun σ hσ => (hσ (AlgEquiv.ext fun x => ?_)).elim⟩
  simpa using σ.commutes x

/-- For `σ ≠ 1` in `Gal(K/F)`, the norm cocharacter `a ↦ 1 ⊗ a` is not `μ_univ`. -/
theorem not_isUniversalCocharacter_diag [FiniteDimensional F K] [IsGalois F K] {σ : K ≃ₐ[F] K}
    (hσ : σ ≠ 1) {a : Kˣ} (ha : a ≠ 1) : ¬ IsUniversalCocharacter (diagCocharacter F K) :=
  fun h => by
    have h2 : (a : K) = 1 := by simpa [diagCocharacter] using (h K a).2 σ hσ
    exact ha (Units.ext h2)

/-- The trivial cocharacter is not `μ_univ` (when `Kˣ ≠ 1`). -/
theorem not_isUniversalCocharacter_one [FiniteDimensional F K] [IsGalois F K] {a : Kˣ}
    (ha : a ≠ 1) :
    ¬ IsUniversalCocharacter (F := F) (K := K) (fun _ _ _ _ _ => 1) := fun h => by
  have h2 : (a : K) = 1 := by simpa using ((h K a).1).symm
  exact ha (Units.ext h2)

end AlgebraicTorus

namespace RootPairing.Base

variable {ι R M N : Type*} [CommRing R] [CharZero R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {P : RootPairing ι R M N} (b : P.Base)

/-- At a special node `j`, every root has coefficient `≤ 1` on `α_j`. -/
theorem coeff_le_one_of_isSpecialNode {j : b.support} (hj : b.IsSpecialNode j) (i : ι) :
    b.toWeightBasisInt.repr (P.rootSpanMem ℤ i) j ≤ 1 := by
  obtain ⟨h, hh, h1⟩ := hj
  rw [← h1]; exact hh i j

/-- A simple root dominating every root (type `A₁`: `α̃ = α`) gives a special node. -/
theorem isSpecialNode_of_mem_support {h : ι} (hh : h ∈ b.support)
    (hdom : ∀ (i : ι) (l : b.support), b.toWeightBasisInt.repr (P.rootSpanMem ℤ i) l ≤
      b.toWeightBasisInt.repr (P.rootSpanMem ℤ h) l) : b.IsSpecialNode ⟨h, hh⟩ := by
  refine ⟨h, hdom, ?_⟩
  have e : P.rootSpanMem ℤ h = b.toWeightBasisInt ⟨h, hh⟩ :=
    Subtype.ext (b.coe_toWeightBasisInt_apply ⟨h, hh⟩).symm
  rw [e, Module.Basis.repr_self, Finsupp.single_eq_same]

/-- A node where the highest root has coefficient `2` (e.g. in `B₂`, `G₂`) is not special. -/
theorem not_isSpecialNode_of_coeff_eq_two {h : ι}
    (hdom : ∀ (i : ι) (l : b.support), b.toWeightBasisInt.repr (P.rootSpanMem ℤ i) l ≤
      b.toWeightBasisInt.repr (P.rootSpanMem ℤ h) l) {j : b.support}
    (h2 : b.toWeightBasisInt.repr (P.rootSpanMem ℤ h) j = 2) : ¬ b.IsSpecialNode j := by
  rintro ⟨h', hh', h1⟩
  have := le_antisymm (hh' h j) (hdom h' j)
  omega

end RootPairing.Base

namespace AlgebraicGroup.SO3Prep

open Matrix

section SO3

variable (R : Type*) [CommRing R]

/-- `SO₃(R) = {g ∈ GL₃(R) | gᵀ g = 1, det g = 1}`. -/
def so3 : Subgroup (GL (Fin 3) R) where
  carrier := {g | (g : Matrix (Fin 3) (Fin 3) R)ᵀ * g = 1 ∧
    (g : Matrix (Fin 3) (Fin 3) R).det = 1}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    refine ⟨?_, ?_⟩
    · rw [Units.val_mul, Matrix.transpose_mul, Matrix.mul_assoc,
        ← Matrix.mul_assoc (a : Matrix (Fin 3) (Fin 3) R)ᵀ, ha.1, Matrix.one_mul, hb.1]
    · rw [Units.val_mul, Matrix.det_mul, ha.2, hb.2, one_mul]
  inv_mem' {a} ha := by
    have hinv : (↑a⁻¹ : Matrix (Fin 3) (Fin 3) R) = (a : Matrix (Fin 3) (Fin 3) R)ᵀ :=
      Units.inv_eq_of_mul_eq_one_left ha.1
    refine ⟨?_, ?_⟩
    · rw [hinv, Matrix.transpose_transpose]; exact mul_eq_one_comm.mp ha.1
    · rw [hinv, Matrix.det_transpose, ha.2]

variable {R}

/-- The element of `SO₃(R)` given by a matrix `M` with `MᵀM = 1`, `det M = 1`. -/
def so3Mk (M : Matrix (Fin 3) (Fin 3) R) (h : Mᵀ * M = 1) (hd : M.det = 1) : so3 R :=
  ⟨⟨M, Mᵀ, mul_eq_one_comm.mp h, h⟩, h, hd⟩

/-- The matrix of an element of `SO₃(R)`. -/
abbrev mat (g : so3 R) : Matrix (Fin 3) (Fin 3) R := ((g : GL (Fin 3) R) : Matrix _ _ R)

theorem mat_transpose_mul (g : so3 R) : (mat g)ᵀ * mat g = 1 := g.2.1

theorem det_mat (g : so3 R) : (mat g).det = 1 := g.2.2

theorem so3_ext {g h : so3 R} (e : mat g = mat h) : g = h := Subtype.ext (Units.ext e)

/-- `SO₃(R) → SO₃(S)` induced by a ring map. -/
def so3Map {S : Type*} [CommRing S] (f : R →+* S) : so3 R →* so3 S :=
  ((Matrix.GeneralLinearGroup.map f).comp (so3 R).subtype).codRestrict (so3 S) fun g => by
    refine ⟨?_, ?_⟩
    · change (f.mapMatrix (mat g))ᵀ * f.mapMatrix (mat g) = 1
      rw [RingHom.mapMatrix_apply, ← Matrix.transpose_map, ← RingHom.mapMatrix_apply,
        ← RingHom.mapMatrix_apply, ← map_mul, mat_transpose_mul, map_one]
    · change (f.mapMatrix (mat g)).det = 1
      rw [← RingHom.map_det, det_mat, map_one]

end SO3

/-- The group scheme `SO₃` over `ℚ`, as a group functor. -/
def so3Functor : CommAlgCat.{0} ℚ ⥤ GrpCat.{0} where
  obj R := GrpCat.of (so3 R)
  map f := GrpCat.ofHom (so3Map f.hom.toRingHom)
  map_id _ := GrpCat.hom_ext (MonoidHom.ext fun _ => so3_ext rfl)
  map_comp _ _ := GrpCat.hom_ext (MonoidHom.ext fun _ => so3_ext rfl)

section Corep

open MvPolynomial

/-- The generic matrix `X = (x_ij)` over `ℚ[x_ij]`. -/
def genMat : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3 × Fin 3) ℚ) :=
  Matrix.of fun i j => X (i, j)

/-- The ideal `(XᵀX - 1, det X - 1)` of `ℚ[x_ij]`. -/
def so3Ideal : Ideal (MvPolynomial (Fin 3 × Fin 3) ℚ) :=
  Ideal.span (Set.range (fun p : Fin 3 × Fin 3 => (genMatᵀ * genMat - 1) p.1 p.2) ∪
    {genMat.det - 1})

/-- The coordinate ring `ℚ[x_ij] / (XᵀX - 1, det X - 1)` of `SO₃`. -/
abbrev so3Ring : Type := MvPolynomial (Fin 3 × Fin 3) ℚ ⧸ so3Ideal

variable {A : Type} [CommRing A] [Algebra ℚ A]

theorem map_genMat_relations (φ : MvPolynomial (Fin 3 × Fin 3) ℚ →ₐ[ℚ] A) :
    (genMatᵀ * genMat - 1).map φ = (genMat.map φ)ᵀ * genMat.map φ - 1 := by
  have := map_sub φ.toRingHom.mapMatrix (genMatᵀ * genMat) 1
  rw [map_mul, map_one] at this
  simpa [RingHom.mapMatrix_apply, Matrix.transpose_map] using this

theorem so3Ideal_le_ker_iff (φ : MvPolynomial (Fin 3 × Fin 3) ℚ →ₐ[ℚ] A) :
    so3Ideal ≤ RingHom.ker φ ↔
      (genMat.map φ)ᵀ * genMat.map φ = 1 ∧ (genMat.map φ).det = 1 := by
  have hd : φ (genMat.det - 1) = (genMat.map φ).det - 1 := by
    rw [map_sub, map_one]; exact congrArg (· - 1) (RingHom.map_det φ.toRingHom genMat)
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · rw [← sub_eq_zero, ← map_genMat_relations]
      ext i j
      exact h (Ideal.subset_span (Or.inl ⟨(i, j), rfl⟩))
    · rw [← sub_eq_zero, ← hd]
      exact h (Ideal.subset_span (Or.inr rfl))
  · rintro ⟨h1, h2⟩
    refine Ideal.span_le.mpr ?_
    rintro x (⟨p, rfl⟩ | hx)
    · change φ _ = 0
      have := congrFun (congrFun (map_genMat_relations φ) p.1) p.2
      rw [Matrix.map_apply, h1, sub_self] at this
      exact this
    · rw [Set.mem_singleton_iff.mp hx]
      change φ _ = 0
      rw [hd, h2, sub_self]

theorem so3Ideal_le_ker_comp (q : so3Ring →ₐ[ℚ] A) :
    so3Ideal ≤ RingHom.ker (q.comp (Ideal.Quotient.mkₐ ℚ so3Ideal)) := fun x hx => by
  rw [RingHom.mem_ker, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
    Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]

/-- The point of `SO₃(A)` given by `q : ℚ[x_ij] / (XᵀX - 1, det X - 1) → A`. -/
def toSO3 (q : so3Ring →ₐ[ℚ] A) : so3 A :=
  so3Mk (genMat.map (q.comp (Ideal.Quotient.mkₐ ℚ so3Ideal)))
    ((so3Ideal_le_ker_iff _).mp (so3Ideal_le_ker_comp q)).1
    ((so3Ideal_le_ker_iff _).mp (so3Ideal_le_ker_comp q)).2

theorem mat_toSO3 (q : so3Ring →ₐ[ℚ] A) (i j : Fin 3) :
    mat (toSO3 q) i j = q (Ideal.Quotient.mk so3Ideal (X (i, j))) := rfl

theorem genMat_map_aeval (g : so3 A) :
    genMat.map (aeval fun p : Fin 3 × Fin 3 => mat g p.1 p.2) = mat g := by
  ext i j; simp [genMat]

/-- The map `ℚ[x_ij] / (XᵀX - 1, det X - 1) → A`, `x_ij ↦ g_ij`, of `g ∈ SO₃(A)`. -/
def ofSO3 (g : so3 A) : so3Ring →ₐ[ℚ] A :=
  Ideal.Quotient.liftₐ so3Ideal (aeval fun p => mat g p.1 p.2) fun _ hx =>
    (so3Ideal_le_ker_iff _).mpr (by rw [genMat_map_aeval]; exact ⟨mat_transpose_mul g, det_mat g⟩)
      hx

theorem ofSO3_mk (g : so3 A) (p : Fin 3 × Fin 3) :
    ofSO3 g (Ideal.Quotient.mk so3Ideal (X p)) = mat g p.1 p.2 :=
  aeval_X (fun p : Fin 3 × Fin 3 => mat g p.1 p.2) p

theorem ofSO3_toSO3 (q : so3Ring →ₐ[ℚ] A) : ofSO3 (toSO3 q) = q :=
  Ideal.Quotient.algHom_ext ℚ (MvPolynomial.algHom_ext fun p => by
    simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, ofSO3_mk, mat_toSO3])

theorem toSO3_ofSO3 (g : so3 A) : toSO3 (ofSO3 g) = g :=
  so3_ext (by ext i j; rw [mat_toSO3, ofSO3_mk])

end Corep

/-- `SO₃` is affine: it is corepresented by `ℚ[x_ij] / (XᵀX - 1, det X - 1)`. -/
def so3CorepresentableBy :
    (so3Functor ⋙ forget GrpCat).CorepresentableBy (CommAlgCat.of ℚ so3Ring) where
  homEquiv :=
    { toFun := fun q => toSO3 q.hom
      invFun := fun g => CommAlgCat.ofHom (ofSO3 g)
      left_inv := fun q => CommAlgCat.hom_ext (ofSO3_toSO3 q.hom)
      right_inv := fun g => toSO3_ofSO3 g }
  homEquiv_comp _ _ := so3_ext rfl

/-- A `ℚ`-algebra `R` has `2` invertible: `x + x = 0 → x = 0`. -/
theorem eq_zero_of_add_self {R : Type*} [CommRing R] [Algebra ℚ R] {x : R} (h : x + x = 0) :
    x = 0 := by
  have h2 : algebraMap ℚ R (1 / 2) * 2 = 1 := by
    rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul]; norm_num
  rw [← one_mul x, ← h2, mul_assoc, two_mul, h, mul_zero]

/-- `SO₃(R)` has trivial centre for a `ℚ`-algebra `R`: an element commuting with
`diag(1, -1, -1)`, `diag(-1, 1, -1)` and the cyclic permutation matrix is `1`. -/
theorem so3_eq_one_of_commute {R : Type*} [CommRing R] [Algebra ℚ R] (g : so3 R)
    (hg : ∀ h : so3 R, Commute g h) : g = 1 := by
  let D₁ : Matrix (Fin 3) (Fin 3) R := !![1, 0, 0; 0, -1, 0; 0, 0, -1]
  let D₂ : Matrix (Fin 3) (Fin 3) R := !![-1, 0, 0; 0, 1, 0; 0, 0, -1]
  let P : Matrix (Fin 3) (Fin 3) R := !![0, 0, 1; 1, 0, 0; 0, 1, 0]
  have hD₁ : D₁ᵀ * D₁ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [D₁, Matrix.mul_apply, Fin.sum_univ_three]
  have hD₂ : D₂ᵀ * D₂ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [D₂, Matrix.mul_apply, Fin.sum_univ_three]
  have hP : Pᵀ * P = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [P, Matrix.mul_apply, Fin.sum_univ_three]
  have dD₁ : D₁.det = 1 := by simp [D₁, Matrix.det_fin_three]
  have dD₂ : D₂.det = 1 := by simp [D₂, Matrix.det_fin_three]
  have dP : P.det = 1 := by simp [P, Matrix.det_fin_three]
  have key : ∀ (M : Matrix (Fin 3) (Fin 3) R) (hM : Mᵀ * M = 1) (hd : M.det = 1),
      mat g * M = M * mat g := fun M hM hd =>
    congrArg mat (hg (so3Mk M hM hd)).eq
  have e₁ := key D₁ hD₁ dD₁
  have e₂ := key D₂ hD₂ dD₂
  have e₃ := key P hP dP
  set a := mat g with ha
  have o := mat_transpose_mul g
  have d := det_mat g
  rw [← ha] at o d
  have t1 := congrFun (congrFun e₁ 0) 1
  have t2 := congrFun (congrFun e₁ 0) 2
  have t3 := congrFun (congrFun e₁ 1) 0
  have t4 := congrFun (congrFun e₁ 2) 0
  have t5 := congrFun (congrFun e₂ 1) 2
  have t6 := congrFun (congrFun e₂ 2) 1
  have t7 := congrFun (congrFun e₃ 1) 0
  have t8 := congrFun (congrFun e₃ 2) 1
  have t9 := congrFun (congrFun o 0) 0
  simp [D₁, D₂, P, Matrix.mul_apply, Fin.sum_univ_three] at t1 t2 t3 t4 t5 t6 t7 t8 t9
  rw [Matrix.det_fin_three] at d
  have z01 : a 0 1 = 0 := eq_zero_of_add_self (by linear_combination -t1)
  have z02 : a 0 2 = 0 := eq_zero_of_add_self (by linear_combination -t2)
  have z10 : a 1 0 = 0 := eq_zero_of_add_self (by linear_combination t3)
  have z20 : a 2 0 = 0 := eq_zero_of_add_self (by linear_combination t4)
  have z12 : a 1 2 = 0 := eq_zero_of_add_self (by linear_combination -t5)
  have z21 : a 2 1 = 0 := eq_zero_of_add_self (by linear_combination t6)
  simp only [z01, z02, z10, z20, z12, z21, mul_zero, zero_mul, sub_zero, add_zero] at d t9
  rw [t8, t7] at d
  have h00 : a 0 0 = 1 := by linear_combination d - a 0 0 * t9
  have h11 : a 1 1 = 1 := t7.trans h00
  have h22 : a 2 2 = 1 := t8.trans h11
  refine so3_ext ?_
  change a = 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [z01, z02, z10, z20, z12, z21, h00, h11, h22]

/-- The reductive group `𝔾_m × SO₃` over `ℚ` (`≅ GO₃`, orthogonal similitudes of
`x² + y² + z²`, via `(t, g) ↦ t g`), as a group functor `R ↦ Rˣ × SO₃(R)`. -/
def gmSO3Functor : CommAlgCat.{0} ℚ ⥤ GrpCat.{0} where
  obj R := GrpCat.of (Rˣ × so3 R)
  map f := GrpCat.ofHom
    ((Units.map f.hom.toRingHom.toMonoidHom).prodMap (so3Map f.hom.toRingHom))
  map_id _ := GrpCat.hom_ext (MonoidHom.ext fun _ => Prod.ext (Units.ext rfl) (so3_ext rfl))
  map_comp _ _ := GrpCat.hom_ext (MonoidHom.ext fun _ => Prod.ext (Units.ext rfl) (so3_ext rfl))

/-- The projection `π : 𝔾_m × SO₃ → SO₃`, `(t, g) ↦ g`. -/
def gmSO3Proj : gmSO3Functor ⟶ so3Functor where
  app R := GrpCat.ofHom (MonoidHom.snd _ _)

end AlgebraicGroup.SO3Prep

namespace AlgebraicGroup.QuotientPrep

/-- `𝔾_m` is corepresented by the Laurent polynomials `F[T, T⁻¹]`. -/
def unitsCorep (F : Type u) [Field F] :
    (unitsFunctor F ⋙ forget CommGrpCat).CorepresentableBy
      (CommAlgCat.of F (LaurentPolynomial F)) where
  homEquiv {Y} :=
    { toFun := fun f => (⟨f.hom (LaurentPolynomial.T 1), f.hom (LaurentPolynomial.T (-1)),
        by rw [← map_mul, ← LaurentPolynomial.T_add]; simp only [add_neg_cancel,
          LaurentPolynomial.T_zero, map_one],
        by rw [← map_mul, ← LaurentPolynomial.T_add]; simp only [neg_add_cancel,
          LaurentPolynomial.T_zero, map_one]⟩ : Yˣ)
      invFun := fun u => CommAlgCat.ofHom (AddMonoidAlgebra.lift F Y ℤ
        ((Units.coeHom Y).comp (zpowersHom Yˣ u)))
      left_inv := fun f => by
        apply CommAlgCat.hom_ext
        rw [CommAlgCat.hom_ofHom]
        conv_rhs => rw [← (AddMonoidAlgebra.lift F Y ℤ).apply_symm_apply f.hom]
        congr 1
        apply MonoidHom.ext_mint
        simp only [MonoidHom.coe_comp, Units.coeHom_apply, Function.comp_apply,
          zpowersHom_apply, toAdd_ofAdd, zpow_one, AddMonoidAlgebra.lift_symm_apply]
        rfl
      right_inv := fun u => by
        apply Units.ext
        show (AddMonoidAlgebra.lift F Y ℤ ((Units.coeHom Y).comp (zpowersHom Yˣ u)))
          (AddMonoidAlgebra.single 1 1) = Units.val (α := ↑Y) u
        have hz : zpowersHom Yˣ u (Multiplicative.ofAdd 1) = u := zpow_one (u : Yˣ)
        rw [AddMonoidAlgebra.lift_single, one_smul, MonoidHom.comp_apply, hz]
        rfl }
  homEquiv_comp g f := by apply Units.ext; rfl

/-- `𝔾_m` is a torus, split over `F` itself. -/
theorem isTorus_unitsFunctor (F : Type u) [Field F] : AlgebraicTorus.IsTorus (unitsFunctor F) :=
  ⟨(unitsCorep F).isCorepresentable, F, inferInstance, inferInstance, 1, inferInstance,
    inferInstance, fun R _ _ _ _ => (MulEquiv.funUnique (Fin 1) Rˣ).symm,
    fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl⟩

end AlgebraicGroup.QuotientPrep

namespace AlgebraicGroup

open QuotientPrep

/-- Probe: on `G = 𝔾_m` over `ℚ` (a torus, so `G^der = 1`), every `π : 𝔾_m → D` exhibiting
`D = G/G^der` gives `Z₀ = 1`: `id` factors as `ψ ∘ π`, so `ker π = 1`. A free `π` does not:
for `𝔾_m → 1`, the centre of `ker π` is all of `𝔾_m`. -/
theorem derivedCenter_units_eq_bot :
    ∀ (D : CommAlgCat.{0} ℚ ⥤ CommGrpCat.{0})
      (π : ({ obj := fun R => CommGrpCat.of (R : Type)ˣ
              map := fun f => CommGrpCat.ofHom (Units.map f.hom.toRingHom.toMonoidHom)
              map_id := fun _ => rfl
              map_comp := fun _ _ => rfl } : CommAlgCat.{0} ℚ ⥤ CommGrpCat.{0}) ⋙
            forget₂ CommGrpCat GrpCat ⟶ D ⋙ forget₂ CommGrpCat GrpCat),
      IsQuotientByDerivedGroup π → ∀ R : CommAlgCat.{0} ℚ, derivedCenter π R = ⊥ := by
  intro D π hπ R
  obtain ⟨ψ, hψ, -⟩ := hπ.2 (unitsFunctor ℚ) (isTorus_unitsFunctor ℚ).1 (𝟙 _)
  refine eq_bot_iff.mpr fun g hg => Subgroup.mem_bot.mpr ?_
  have h1 : (ψ.app R).hom ((π.app R).hom g) = g := congrArg (fun α : unitsFunctor ℚ ⋙
    forget₂ CommGrpCat GrpCat ⟶ unitsFunctor ℚ ⋙ forget₂ CommGrpCat GrpCat => (α.app R).hom g) hψ
  rw [MonoidHom.mem_ker.mp hg.1, map_one] at h1
  exact h1.symm

/-- The premise of `derivedCenter_units_eq_bot` holds on `𝔾_m` over `ℚ`: `id` exhibits
`𝔾_m = 𝔾_m/𝔾_m^der`. -/
theorem isQuotientByDerivedGroup_units_id :
    IsQuotientByDerivedGroup (𝟙 (unitsFunctor ℚ ⋙ forget₂ CommGrpCat GrpCat)) :=
  isQuotientByDerivedGroup_id (isTorus_unitsFunctor ℚ).1

/-- Near miss: the trivial map `𝔾_m → 1` over `ℚ` does not exhibit `𝔾_m/𝔾_m^der` (`id : 𝔾_m → 𝔾_m`
would factor through `1`, but `2 ≠ 1` in `ℚˣ`). -/
theorem not_isQuotientByDerivedGroup_units_trivial :
    ¬ IsQuotientByDerivedGroup (trivialHom (unitsFunctor ℚ ⋙ forget₂ CommGrpCat GrpCat)
      ((Functor.const (CommAlgCat.{0} ℚ)).obj (CommGrpCat.of PUnit.{1}) ⋙
        forget₂ CommGrpCat GrpCat)) := by
  rintro ⟨-, h⟩
  obtain ⟨ψ, hψ, -⟩ := h (unitsFunctor ℚ) (isTorus_unitsFunctor ℚ).1 (𝟙 _)
  have h1 : (ψ.app (.of ℚ ℚ)).hom 1 = Units.mk0 (2 : ℚ) two_ne_zero :=
    congrArg (fun α : unitsFunctor ℚ ⋙ forget₂ CommGrpCat GrpCat ⟶
      unitsFunctor ℚ ⋙ forget₂ CommGrpCat GrpCat =>
        (α.app (.of ℚ ℚ)).hom (Units.mk0 (2 : ℚ) two_ne_zero)) hψ
  rw [map_one] at h1
  have h2 : ((1 : ℚˣ) : ℚ) = 2 := congrArg Units.val h1
  norm_num at h2

end AlgebraicGroup

namespace AlgebraicGroup

open SO3Prep

/-- Inhabitant of `IsAdjointQuotient`: `(𝔾_m × SO₃)^ad = SO₃` (`GO₃^ad = PGO₃ = SO₃ ≅ PGL₂`)
over `ℚ`. `π : 𝔾_m × SO₃ → SO₃` has kernel `𝔾_m × 1`, which is the centre (`SO₃` has trivial
centre in characteristic `≠ 2`); `SO₃` is affine (`so3CorepresentableBy`); `π` is split
surjective. Both the kernel `𝔾_m` and the quotient `SO₃` are nontrivial.
Catalogue: nt-not-notation-g-ad-g-z. -/
theorem isAdjointQuotient_gmSO3_prepWitness : IsAdjointQuotient gmSO3Proj where
  corepresentable := so3CorepresentableBy.isCorepresentable
  ker_eq_center R := by
    ext x
    change x.2 = 1 ↔ _
    constructor
    · intro hx
      refine ⟨trivial, fun S f h _ => ?_⟩
      have e : (gmSO3Functor.map f).hom x = (Units.map f.hom.toRingHom.toMonoidHom x.1, 1) :=
        Prod.ext rfl (by change so3Map _ x.2 = 1; rw [hx, map_one])
      rw [e]
      exact Prod.ext (mul_comm _ _)
        (by change (1 : so3 S) * h.2 = h.2 * 1; rw [one_mul, mul_one])
    · rintro ⟨-, hc⟩
      refine so3_eq_one_of_commute x.2 fun h => ?_
      have e := congrArg Prod.snd (hc R (𝟙 R) (1, h) trivial).eq
      have hid : so3Map (CommAlgCat.Hom.hom (𝟙 R)).toRingHom x.2 = x.2 := so3_ext rfl
      change so3Map (CommAlgCat.Hom.hom (𝟙 R)).toRingHom x.2 * h =
        h * so3Map (CommAlgCat.Hom.hom (𝟙 R)).toRingHom x.2 at e
      rwa [hid] at e
  locally_surjective R g' := ⟨R, 𝟙 R, RingHom.FaithfullyFlat.of_bijective Function.bijective_id,
    RingHom.FinitePresentation.id R, (1, g'), rfl⟩

end AlgebraicGroup

namespace AlgebraicTorus.SplitTorusRep

/-- Inhabitant of `SplitTorusRep`: `U₁` acting on `ℝ²` by rotation through
`θ`, diagonalised over `ℂ` — the split torus `𝔾_m = Spec ℂ[ℤ]` acting on `ℂ²` by
`z ↦ diag(z, z⁻¹)`, the `ℂ[z^±]`-comodule with `e₁ ↦ z ⊗ e₁`, `e₂ ↦ z⁻¹ ⊗ e₂`.
Catalogue: nt-def-a-character-occurs-in-a-representation-of-a-split-torus. -/
def rotationRep_prepWitness : SplitTorusRep ℂ ℤ (Fin 2 → ℂ) :=
  diagRep ![1, -1]

/-- In `rotationRep_prepWitness`, `z` and `z⁻¹` occur and the trivial character does not.
Catalogue: nt-def-a-character-occurs-in-a-representation-of-a-split-torus. -/
theorem rotationRep_prepWitness_occurs :
    rotationRep_prepWitness.Occurs 1 ∧ rotationRep_prepWitness.Occurs (-1) ∧
      ¬ rotationRep_prepWitness.Occurs 0 :=
  occurs_rotation one_ne_zero

end AlgebraicTorus.SplitTorusRep

