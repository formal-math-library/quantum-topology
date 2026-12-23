import Canon.AlgebraicGeometry.Group.Representation
import Canon.CharacterStack.Points
import Canon.Lemmas.AlgebraicGroup.Borel
import Canon.Lemmas.Checks.ReductivePoints.HopfAlgebra
import Canon.Lemmas.Hopf.FunctionGroup
import Canon.RingTheory.HopfAlgebra.Radical.Sanity
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.GroupTheory.Finiteness
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.RingTheory.MatrixAlgebra
import Mathlib.RingTheory.PolynomialAlgebra
import Mathlib.RingTheory.TensorProduct.MonoidAlgebra
import Mathlib.RingTheory.TensorProduct.Pi

universe u

open CategoryTheory TensorProduct AlgebraicGeometry.AffineGroupScheme.Representation

noncomputable section

namespace AlgebraicGroup.GroupRepresentationSanity

variable (K : Type u) [Field K]

local notation "K̄" => CommAlgCat.of K (AlgebraicClosure K)

/-- The trivial group functor `R ↦ 1`. -/
def trivG : CommAlgCat.{u} K ⥤ GrpCat.{u} :=
  (Functor.const _).obj (GrpCat.of PUnit)

/-- The trivial group is corepresented by `K`. -/
def trivCorep : (trivG K ⋙ forget GrpCat).CorepresentableBy (CommAlgCat.of K K) where
  homEquiv {Y} :=
    { toFun := fun _ => PUnit.unit
      invFun := fun _ => CommAlgCat.ofHom (Algebra.ofId K Y)
      left_inv := fun f => CommAlgCat.hom_ext (AlgHom.ext fun x => (f.hom.commutes x).symm)
      right_inv := fun _ => rfl }
  homEquiv_comp _ _ := rfl

instance : (trivG K ⋙ forget GrpCat).IsCorepresentable := (trivCorep K).isCorepresentable

/-- The multiplicative group `𝔾_m = GL₁`, `R ↦ Rˣ`. -/
def gm : CommAlgCat.{u} K ⥤ GrpCat.{u} where
  obj A := GrpCat.of Aˣ
  map f := GrpCat.ofHom (Units.map (f.hom : _ →* _))
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `𝔾_m` is corepresented by the Laurent polynomials `K[T, T⁻¹]`. -/
def gmCorep :
    (gm K ⋙ forget GrpCat).CorepresentableBy (CommAlgCat.of K (LaurentPolynomial K)) where
  homEquiv {Y} :=
    { toFun := fun f => (⟨f.hom (LaurentPolynomial.T 1), f.hom (LaurentPolynomial.T (-1)),
        by rw [← map_mul, ← LaurentPolynomial.T_add]; simp,
        by rw [← map_mul, ← LaurentPolynomial.T_add]; simp⟩ : Yˣ)
      invFun := fun u => CommAlgCat.ofHom (AddMonoidAlgebra.lift K Y ℤ
        ((Units.coeHom Y).comp (zpowersHom Yˣ u)))
      left_inv := fun f => by
        apply CommAlgCat.hom_ext
        rw [CommAlgCat.hom_ofHom]
        conv_rhs => rw [← (AddMonoidAlgebra.lift K Y ℤ).apply_symm_apply f.hom]
        congr 1
        apply MonoidHom.ext_mint
        simp [AddMonoidAlgebra.lift_symm_apply]
      right_inv := fun u => by
        apply Units.ext
        show (AddMonoidAlgebra.lift K Y ℤ ((Units.coeHom Y).comp (zpowersHom Yˣ u)))
          (AddMonoidAlgebra.single 1 1) = Units.val (α := ↑Y) u
        have hz : zpowersHom Yˣ u (Multiplicative.ofAdd 1) = u := zpow_one (u : Yˣ)
        rw [AddMonoidAlgebra.lift_single, one_smul, MonoidHom.comp_apply, hz]
        rfl }
  homEquiv_comp g f := by apply Units.ext; rfl

instance : (gm K ⋙ forget GrpCat).IsCorepresentable := (gmCorep K).isCorepresentable

/-- The standard representation of `𝔾_m` on `K`, `t ↦ (multiplication by t)`. -/
def gmStd : AlgebraicGeometry.AffineGroupScheme.Representation (gm K) K where
  app R := GrpCat.ofHom (Units.map (algebraMap R (Module.End R (R ⊗[K] K))).toMonoidHom)
  naturality {R S} f := by
    refine GrpCat.hom_ext <| MonoidHom.ext fun g => Units.ext <| LinearMap.ext fun x => ?_
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul s v =>
      change f.hom (Units.val (α := R) g) • (s ⊗ₜ[K] v) =
        Module.End.baseChangeAlgHom f.hom (algebraMap R (Module.End R (R ⊗[K] K))
          (Units.val (α := R) g)) (s ⊗ₜ v)
      simp [Module.End.baseChangeAlgHom, smul_tmul', mul_comm]
    | add x y hx hy => simp only [map_add, hx, hy]

/-- The variety conditions may be checked on any corepresenting algebra. -/
theorem variety_of_corep {G : CommAlgCat.{u} K ⥤ GrpCat.{u}}
    [(G ⋙ forget GrpCat).IsCorepresentable] {A : CommAlgCat.{u} K}
    (e : (G ⋙ forget GrpCat).CorepresentableBy A) (h1 : Algebra.FiniteType K A)
    (h2 : Algebra.IsGeometricallyReduced K A) :
    Algebra.FiniteType K (G ⋙ forget GrpCat).coreprX ∧
      Algebra.IsGeometricallyReduced K (G ⋙ forget GrpCat).coreprX := by
  have := h2
  exact ⟨h1.equiv (CommAlgCat.algEquivOfIso e.isoCoreprX),
    Algebra.IsGeometricallyReduced.of_injective
      ((CommAlgCat.algEquivOfIso e.isoCoreprX).symm : _ →ₐ[K] A)
      (CommAlgCat.algEquivOfIso e.isoCoreprX).symm.injective⟩

/-- `K` is geometrically reduced over itself. -/
theorem geomReduced_self : Algebra.IsGeometricallyReduced K K :=
  (Algebra.isGeometricallyReduced_field_iff K K).mpr
    (isReduced_of_injective (Algebra.TensorProduct.rid K K (AlgebraicClosure K))
      (Algebra.TensorProduct.rid K K (AlgebraicClosure K)).injective)

/-- `K[T, T⁻¹]` is geometrically reduced (`K̄ ⊗ K[T, T⁻¹] ≅ K̄[T, T⁻¹]`, a
domain). -/
theorem geomReduced_laurent : Algebra.IsGeometricallyReduced K (LaurentPolynomial K) := by
  let e : AlgebraicClosure K ⊗[K] AddMonoidAlgebra K ℤ ≃ₐ[AlgebraicClosure K]
      AddMonoidAlgebra (AlgebraicClosure K) ℤ :=
    AddMonoidAlgebra.scalarTensorEquiv K (AlgebraicClosure K)
  exact (Algebra.isGeometricallyReduced_field_iff K _).mpr
    (isReduced_of_injective e e.injective)

/-- A unipotent `K̄`-point of `𝔾_m` (for the standard representation) is `1`. -/
theorem gm_unipotent_eq_one (h : (AlgebraicClosure K)ˣ)
    (hn : IsNilpotent ((((gmStd K).app K̄).hom h).1 - 1)) : h = 1 := by
  have : Nontrivial (AlgebraicClosure K ⊗[K] K) :=
    (Algebra.TensorProduct.rid K K (AlgebraicClosure K)).toEquiv.nontrivial
  have hn' : IsNilpotent (algebraMap (AlgebraicClosure K)
      (Module.End (AlgebraicClosure K) (AlgebraicClosure K ⊗[K] K))
      ((h : AlgebraicClosure K) - 1)) := by
    rw [map_sub, map_one]; exact hn
  have hinj := (algebraMap (AlgebraicClosure K)
    (Module.End (AlgebraicClosure K) (AlgebraicClosure K ⊗[K] K))).injective
  exact Units.ext (sub_eq_zero.mp ((IsNilpotent.map_iff hinj).mp hn').eq_zero)

/-- `t ∈ K̄ˣ` sends `1 ⊗ 1 ∈ K̄ ⊗_K K ≅ K̄` to `t`. -/
theorem gmStd_act_one (g : (AlgebraicClosure K)ˣ) :
    Algebra.TensorProduct.rid K K (AlgebraicClosure K)
      ((((gmStd K).app K̄).hom g).1 (1 ⊗ₜ 1)) = g := by
  change Algebra.TensorProduct.rid K K (AlgebraicClosure K)
    ((g : AlgebraicClosure K) • ((1 : AlgebraicClosure K) ⊗ₜ[K] (1 : K))) = g
  rw [smul_tmul', smul_eq_mul, mul_one, Algebra.TensorProduct.rid_tmul, one_smul]

/-- Functoriality of the kernel: if `g ∈ G(R)` acts trivially on `R ⊗_K V`, its image in `G(S)`
acts trivially on `S ⊗_K V`, for every `K`-algebra map `R → S`.
Catalogue: nt-def-representation-of-an-algebraic-group. -/
theorem act_map_eq_one {G : CommAlgCat.{u} K ⥤ GrpCat.{u}} {V : Type u} [AddCommGroup V]
    [Module K V] (ρ : AlgebraicGeometry.AffineGroupScheme.Representation G V)
    {R S : CommAlgCat.{u} K} (f : R ⟶ S) (g : G.obj R) (hg : (ρ.app R).hom g = 1) :
    (ρ.app S).hom ((G.map f).hom g) = 1 := by
  have h := congrArg (fun φ => φ.hom g) (ρ.naturality f)
  refine h.trans ?_
  change (Units.map (Module.End.baseChangeAlgHom f.hom)) ((ρ.app R).hom g) = 1
  rw [hg]
  exact map_one (Units.map (Module.End.baseChangeAlgHom f.hom))

/-- A representation on the zero space is trivial.
Catalogue: nt-def-representation-of-an-algebraic-group. -/
theorem act_eq_one_of_subsingleton {G : CommAlgCat.{u} K ⥤ GrpCat.{u}} {V : Type u}
    [AddCommGroup V] [Module K V] [Subsingleton V]
    (ρ : AlgebraicGeometry.AffineGroupScheme.Representation G V) (R : CommAlgCat.{u} K)
    (g : G.obj R) : (ρ.app R).hom g = 1 := by
  have hx : ∀ x : R ⊗[K] V, x = 0 := fun x => by
    induction x using TensorProduct.induction_on with
    | zero => rfl
    | tmul r v => rw [Subsingleton.elim v 0, tmul_zero]
    | add x y hx hy => rw [hx, hy, add_zero]
  exact Units.ext (LinearMap.ext fun x => (hx _).trans (hx _).symm)

/-- The trivial group is reductive.
Catalogue: nt-def-reductive-algebraic-group. -/
theorem trivG_isReductive [PerfectField K] : IsReductive (trivG K) := by
  obtain ⟨h1, h2⟩ := variety_of_corep K (trivCorep K) (inferInstance : Algebra.FiniteType K K)
    (geomReduced_self K)
  exact ⟨h1, h2, fun _ H _ _ _ _ _ => eq_bot_iff.mpr fun _ _ => Subgroup.mem_bot.mpr rfl⟩

/-- `𝔾_m = GL₁` is reductive (the case `n = 1` of ⸢`GLₙ` is reductive⸣; a torus): its
unipotent `K̄`-points are trivial, although `𝔾_m` is itself a nontrivial closed normal connected
subgroup.
Catalogue: nt-def-reductive-algebraic-group. -/
theorem gm_isReductive [PerfectField K] : IsReductive (gm K) := by
  obtain ⟨h1, h2⟩ := variety_of_corep K (gmCorep K)
    (AddMonoidAlgebra.finiteType_iff_group_fg.mpr inferInstance) (geomReduced_laurent K)
  refine ⟨h1, h2, fun I H _ _ _ _ hu => eq_bot_iff.mpr fun h hh => Subgroup.mem_bot.mpr ?_⟩
  exact gm_unipotent_eq_one K h (hu h hh K (gmStd K))

/-- The orbit of `1 ∈ 𝔸¹` under `𝔾_m` acting by scaling is `𝔸¹(K̄) ∖ {0}` (all of
`K̄ˣ`, not only the `K`-points).
Catalogue: nt-def-orbit-of-an-algebraic-group-action. -/
theorem orbit_gmStd_one : (gmStd K).orbit 1 = {w | w ≠ 0} := by
  ext w
  simp only [orbit, Set.mem_range, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨g, rfl⟩ h0
    exact Units.ne_zero g ((gmStd_act_one K g).symm.trans ((congrArg _ h0).trans (map_zero _)))
  · intro hw
    have hc : Algebra.TensorProduct.rid K K (AlgebraicClosure K) w ≠ 0 := fun h =>
      hw ((Algebra.TensorProduct.rid K K (AlgebraicClosure K)).injective
        (h.trans (map_zero _).symm))
    exact ⟨Units.mk0 _ hc,
      (Algebra.TensorProduct.rid K K (AlgebraicClosure K)).injective
        ((gmStd_act_one K _).trans rfl)⟩

/-- The orbit of `0` is the point `{0}`.
Catalogue: nt-def-orbit-of-an-algebraic-group-action. -/
theorem orbit_zero {G : CommAlgCat.{u} K ⥤ GrpCat.{u}} {V : Type u} [AddCommGroup V]
    [Module K V] (ρ : AlgebraicGeometry.AffineGroupScheme.Representation G V) :
    ρ.orbit 0 = {0} := by
  ext w
  constructor
  · rintro ⟨g, rfl⟩
    simp
  · intro h
    rw [Set.mem_singleton_iff] at h
    exact ⟨1, by simp [h]⟩

/-- The orbit of `0` is closed: it is the common zero set of all linear forms.
Catalogue: nt-def-orbit-of-an-algebraic-group-action. -/
theorem isClosedOrbit_zero {G : CommAlgCat.{u} K ⥤ GrpCat.{u}} {V : Type u} [AddCommGroup V]
    [Module K V] [FiniteDimensional K V]
    (ρ : AlgebraicGeometry.AffineGroupScheme.Representation G V) : ρ.IsClosedOrbit 0 := by
  refine ⟨Set.range fun f : Module.Dual (AlgebraicClosure K) (AlgebraicClosure K ⊗[K] V) =>
    ⇑f, Algebra.subset_adjoin, ?_⟩
  rw [orbit_zero]
  ext w
  refine ⟨fun hw p hp => ?_, fun hw => ?_⟩
  · obtain ⟨f, rfl⟩ := hp
    rw [Set.mem_singleton_iff] at hw
    subst hw
    exact map_zero f
  · exact Set.mem_singleton_iff.mpr
      ((Module.forall_dual_apply_eq_zero_iff _ w).mp fun f => hw _ ⟨f, rfl⟩)

/-- A polynomial function on `K̄ ⊗_K V` restricts to a polynomial on each line
`K̄ w₀`. -/
theorem exists_poly_line {V : Type u} [AddCommGroup V] [Module K V]
    (w₀ : AlgebraicClosure K ⊗[K] V) (p : AlgebraicClosure K ⊗[K] V → AlgebraicClosure K)
    (hp : p ∈ Algebra.adjoin (AlgebraicClosure K) (Set.range fun f :
      Module.Dual (AlgebraicClosure K) (AlgebraicClosure K ⊗[K] V) => ⇑f)) :
    ∃ q : Polynomial (AlgebraicClosure K), ∀ t, p (t • w₀) = q.eval t := by
  induction hp using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨f, rfl⟩ := hx
    refine ⟨Polynomial.C (f w₀) * Polynomial.X, fun t => ?_⟩
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, map_smul, smul_eq_mul]
    exact mul_comm _ _
  | algebraMap r => exact ⟨Polynomial.C r, fun t => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨q₁, h₁⟩ := hx
    obtain ⟨q₂, h₂⟩ := hy
    exact ⟨q₁ + q₂, fun t => by simp [h₁, h₂]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨q₁, h₁⟩ := hx
    obtain ⟨q₂, h₂⟩ := hy
    exact ⟨q₁ * q₂, fun t => by simp [h₁, h₂]⟩

/-- The `𝔾_m`-orbit `𝔸¹ ∖ {0}` of `1` is not closed: a polynomial vanishing on it vanishes
at `0`.
Catalogue: nt-def-orbit-of-an-algebraic-group-action. -/
theorem not_isClosedOrbit_gmStd_one : ¬ (gmStd K).IsClosedOrbit 1 := by
  rintro ⟨S, hS, heq⟩
  have h0 : (0 : AlgebraicClosure K ⊗[K] K) ∉ (gmStd K).orbit 1 := by
    rw [orbit_gmStd_one]; exact fun h => h rfl
  apply h0
  rw [heq, Set.mem_ofPred_eq]
  intro p hp
  obtain ⟨q, hq⟩ := exists_poly_line K (1 ⊗ₜ 1) p (hS hp)
  have hroots : q = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine (Set.infinite_univ.sdiff (Set.finite_singleton 0)).mono fun t ht => ?_
    have htne : t ≠ 0 := fun h => ht.2 h
    have hmem :
        t • (1 ⊗ₜ[K] (1 : K) : AlgebraicClosure K ⊗[K] K) ∈ (gmStd K).orbit 1 := by
      rw [orbit_gmStd_one, Set.mem_ofPred_eq]
      intro h
      apply htne
      have := congrArg (Algebra.TensorProduct.rid K K (AlgebraicClosure K)) h
      rwa [smul_tmul', smul_eq_mul, mul_one, Algebra.TensorProduct.rid_tmul, one_smul,
        map_zero] at this
    rw [heq] at hmem
    exact (hq t).symm.trans (hmem p hp)
  have := hq 0
  rw [zero_smul, hroots, Polynomial.eval_zero] at this
  exact this

/-- `𝔾_a` is not reductive: it is itself a nontrivial closed normal connected subgroup variety
consisting of unipotent elements.
Catalogue: nt-def-reductive-algebraic-group. -/
theorem not_isReductive_ga [PerfectField K] : ¬ IsReductive (Ga.functor K) := by
  rintro ⟨-, -, hred⟩
  set A := (Ga.functor K ⋙ forget GrpCat).coreprX
  let e : A →ₐ[K] Polynomial K :=
    ((CommAlgCat.algEquivOfIso (Ga.corep K).isoCoreprX).symm : A →ₐ[K] Polynomial K)
  have he : Function.Injective e :=
    (CommAlgCat.algEquivOfIso (Ga.corep K).isoCoreprX).symm.injective
  let f : A ⧸ (⊥ : Ideal A) →ₐ[K] Polynomial K :=
    Ideal.Quotient.liftₐ ⊥ e fun a ha => by
      rw [Ideal.mem_bot] at ha; rw [ha, map_zero]
  have hf : Function.Injective f := by
    intro x y hxy
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact congrArg _ (he hxy)
  have : IsDomain (A ⧸ (⊥ : Ideal A)) := hf.isDomain f.toRingHom
  have : Algebra.IsGeometricallyReduced K (Polynomial K) := Ga.isGeometricallyReduced_polynomial K
  have hconn : ConnectedSpace (PrimeSpectrum (A ⧸ (⊥ : Ideal A))) :=
    connectedSpace_iff_univ.mpr (IrreducibleSpace.isIrreducible_univ _).isConnected
  have hbot := hred ⊥ (fun _ => ⊤) (fun _ _ => by simp) (fun _ => Subgroup.normal_top) hconn
    (Algebra.IsGeometricallyReduced.of_injective f hf) (by
      intro h _ V _ _ _ ρ
      exact Ga.isNilpotent_sub_one K ρ h)
  let x : (Ga.functor K).obj K̄ := Multiplicative.ofAdd (1 : AlgebraicClosure K)
  have hmem : x ∈ (⊤ : Subgroup ((Ga.functor K).obj K̄)) := Subgroup.mem_top x
  rw [hbot, Subgroup.mem_bot] at hmem
  exact one_ne_zero (congrArg (Multiplicative.toAdd (α := AlgebraicClosure K)) hmem)

section Properties

variable {K}

/-- The conditions of a reductive group, read on the coordinate ring `A₀` of a
corepresentation `r` of the group. -/
def ReductiveOn {G : CommAlgCat.{u} K ⥤ GrpCat.{u}} {A₀ : CommAlgCat.{u} K}
    (r : (G ⋙ forget GrpCat).CorepresentableBy A₀) : Prop :=
  Algebra.FiniteType K A₀ ∧ Algebra.IsGeometricallyReduced K A₀ ∧
    ∀ (I : Ideal A₀) (H : ∀ R : CommAlgCat.{u} K, Subgroup (G.obj R)),
      (∀ (R : CommAlgCat.{u} K) (g : G.obj R), g ∈ H R ↔
        I ≤ RingHom.ker (r.homEquiv.symm g).hom) →
      (∀ R, (H R).Normal) →
      ConnectedSpace (PrimeSpectrum (A₀ ⧸ I)) →
      Algebra.IsGeometricallyReduced K (A₀ ⧸ I) →
      (∀ h ∈ H K̄, ∀ (V : Type u) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
        (ρ : AlgebraicGeometry.AffineGroupScheme.Representation G V),
          IsNilpotent (((ρ.app K̄).hom h).1 - 1)) →
      H K̄ = ⊥

/-- The conditions of a reductive group pass from one coordinate ring to another. -/
theorem ReductiveOn.of_corepresentableBy {G : CommAlgCat.{u} K ⥤ GrpCat.{u}}
    {A₁ A₂ : CommAlgCat.{u} K} {r₁ : (G ⋙ forget GrpCat).CorepresentableBy A₁}
    (h : ReductiveOn r₁) (r₂ : (G ⋙ forget GrpCat).CorepresentableBy A₂) : ReductiveOn r₂ := by
  obtain ⟨hft, hgr, hred⟩ := h
  let j : A₁ ≅ A₂ := r₁.uniqueUpToIso r₂
  let e : A₁ ≃ₐ[K] A₂ := CommAlgCat.algEquivOfIso j
  have key : ∀ (R : CommAlgCat.{u} K) (g : G.obj R),
      r₂.homEquiv.symm g = j.inv ≫ r₁.homEquiv.symm g := by
    intro R g
    apply r₂.homEquiv.injective
    rw [Equiv.apply_symm_apply, Functor.CorepresentableBy.homEquiv_comp]
    have h' : r₂.homEquiv j.inv = r₁.homEquiv (𝟙 A₁) := r₂.homEquiv.apply_symm_apply _
    rw [h', ← Functor.CorepresentableBy.homEquiv_eq, Equiv.apply_symm_apply]
  refine ⟨hft.equiv e, Algebra.IsGeometricallyReduced.of_injective e.symm.toAlgHom
    e.symm.injective, fun I₂ H hH hN hconn hgr₂ hU => ?_⟩
  have hmap : I₂ = (I₂.comap (e : A₁ →+* A₂)).map (e : A₁ →+* A₂) :=
    (Ideal.map_comap_of_surjective _ e.surjective I₂).symm
  let q : (A₁ ⧸ I₂.comap (e : A₁ →+* A₂)) ≃ₐ[K] A₂ ⧸ I₂ := Ideal.quotientEquivAlg _ _ e hmap
  refine hred (I₂.comap (e : A₁ →+* A₂)) H (fun R g => ?_) hN ?_ ?_ hU
  · rw [hH R g, key R g]
    constructor
    · intro h' x hx
      have h1 := h' (show e x ∈ I₂ from hx)
      change (r₁.homEquiv.symm g).hom (e.symm (e x)) = 0 at h1
      rwa [e.symm_apply_apply] at h1
    · intro h' y hy
      exact h' (show e (e.symm y) ∈ I₂ by rwa [e.apply_symm_apply])
  · exact (PrimeSpectrum.homeomorphOfRingEquiv q.toRingEquiv).symm.surjective.connectedSpace
      (PrimeSpectrum.homeomorphOfRingEquiv q.toRingEquiv).symm.continuous
  · exact Algebra.IsGeometricallyReduced.of_injective q.toAlgHom q.injective

/-- Reductivity may be read on any coordinate ring of the group: if `r` corepresents `G` by
the algebra `A₀`, then `G` is reductive exactly when `A₀` is of finite type and geometrically
reduced and every closed normal connected subgroup variety of `G`, given by an ideal of `A₀`,
all of whose points are unipotent is trivial.  So the coordinate ring that the definition
chooses does not matter.
Catalogue: nt-def-reductive-algebraic-group. -/
theorem isReductive_iff_of_corepresentableBy [PerfectField K]
    {G : CommAlgCat.{u} K ⥤ GrpCat.{u}} [(G ⋙ forget GrpCat).IsCorepresentable]
    {A₀ : CommAlgCat.{u} K} (r : (G ⋙ forget GrpCat).CorepresentableBy A₀) :
    IsReductive G ↔
      Algebra.FiniteType K A₀ ∧ Algebra.IsGeometricallyReduced K A₀ ∧
        ∀ (I : Ideal A₀) (H : ∀ R : CommAlgCat.{u} K, Subgroup (G.obj R)),
          (∀ (R : CommAlgCat.{u} K) (g : G.obj R), g ∈ H R ↔
            I ≤ RingHom.ker (r.homEquiv.symm g).hom) →
          (∀ R, (H R).Normal) →
          ConnectedSpace (PrimeSpectrum (A₀ ⧸ I)) →
          Algebra.IsGeometricallyReduced K (A₀ ⧸ I) →
          (∀ h ∈ H K̄, ∀ (V : Type u) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
            (ρ : AlgebraicGeometry.AffineGroupScheme.Representation G V),
              IsNilpotent (((ρ.app K̄).hom h).1 - 1)) →
          H K̄ = ⊥ :=
  ⟨fun h => ReductiveOn.of_corepresentableBy (r₁ := (G ⋙ forget GrpCat).corepresentableBy) h r,
    fun h => ReductiveOn.of_corepresentableBy (r₁ := r) h _⟩

/-- A group functor isomorphic to a reductive group is a reductive group.
Catalogue: nt-def-reductive-algebraic-group. -/
theorem isReductive_of_iso [PerfectField K] {G G' : CommAlgCat.{u} K ⥤ GrpCat.{u}}
    [(G ⋙ forget GrpCat).IsCorepresentable] [(G' ⋙ forget GrpCat).IsCorepresentable]
    (e : G ≅ G') (hG : IsReductive G) : IsReductive G' := by
  obtain ⟨hft, hgr, hred⟩ := hG
  let r' : (G' ⋙ forget GrpCat).CorepresentableBy (G ⋙ forget GrpCat).coreprX :=
    (G ⋙ forget GrpCat).corepresentableBy.ofIso (Functor.isoWhiskerRight e (forget GrpCat))
  refine (isReductive_iff_of_corepresentableBy r').2
    ⟨hft, hgr, fun I H' hH' hN' hconn hgr' hU' => ?_⟩
  have hinv : ∀ (R : CommAlgCat.{u} K) (x : G.obj R),
      (e.inv.app R).hom ((e.hom.app R).hom x) = x := fun R x =>
    congrArg (fun φ : G.obj R ⟶ G.obj R => φ.hom x) (e.hom_inv_id_app R)
  have hinv' : ∀ (R : CommAlgCat.{u} K) (x : G'.obj R),
      (e.hom.app R).hom ((e.inv.app R).hom x) = x := fun R x =>
    congrArg (fun φ : G'.obj R ⟶ G'.obj R => φ.hom x) (e.inv_hom_id_app R)
  have hbot := hred I (fun R => (H' R).comap (e.hom.app R).hom)
    (fun R g => (hH' R ((e.hom.app R).hom g)).trans (by
      rw [show r'.homEquiv.symm ((e.hom.app R).hom g) =
        (G ⋙ forget GrpCat).corepresentableBy.homEquiv.symm g from
          (Equiv.symm_apply_eq _).2 (by
            change _ = ((Functor.isoWhiskerRight e (forget GrpCat)).app R).toEquiv
              ((G ⋙ forget GrpCat).corepresentableBy.homEquiv
                ((G ⋙ forget GrpCat).corepresentableBy.homEquiv.symm g))
            rw [Equiv.apply_symm_apply]
            rfl)]))
    (fun R => (hN' R).comap _) hconn hgr' (fun h hh V _ _ _ ρ => by
      have h1 := hU' ((e.hom.app K̄).hom h) hh V (e.inv ≫ ρ)
      change IsNilpotent (((ρ.app K̄).hom ((e.inv.app K̄).hom ((e.hom.app K̄).hom h))).1 - 1) at h1
      rwa [hinv] at h1)
  rw [eq_bot_iff]
  intro x hx
  have h2 : (e.inv.app K̄).hom x ∈ (H' K̄).comap (e.hom.app K̄).hom := by
    change (e.hom.app K̄).hom ((e.inv.app K̄).hom x) ∈ H' K̄
    rwa [hinv']
  rw [hbot, Subgroup.mem_bot] at h2
  rw [Subgroup.mem_bot, ← hinv' K̄ x, h2, map_one]

end Properties

/-- `GL₂`, `R ↦ GL₂(R) = M₂(R)ˣ`. -/
def gl2 : CommAlgCat.{u} K ⥤ GrpCat.{u} where
  obj A := GrpCat.of (Matrix (Fin 2) (Fin 2) A)ˣ
  map f := GrpCat.ofHom (Units.map (f.hom.mapMatrix : Matrix (Fin 2) (Fin 2) _ →ₐ[K] _))
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Conjugation by a unit `u` of an `R`-algebra `A`, as an `R`-linear automorphism. -/
def conjUnit (R : Type*) [CommRing R] {A : Type*} [Ring A] [Algebra R A] :
    Aˣ →* LinearMap.GeneralLinearGroup R A where
  toFun u :=
    { val := LinearMap.mulLeft R (u : A) ∘ₗ LinearMap.mulRight R (↑u⁻¹ : A)
      inv := LinearMap.mulLeft R (↑u⁻¹ : A) ∘ₗ LinearMap.mulRight R (u : A)
      val_inv := LinearMap.ext fun x => by simp [mul_assoc]
      inv_val := LinearMap.ext fun x => by simp [mul_assoc] }
  map_one' := Units.ext (LinearMap.ext fun x => by simp)
  map_mul' u v := Units.ext (LinearMap.ext fun x => by simp [mul_assoc])

/-- `GL₂` acting on `M₂(K)` by conjugation, `g · X = g X g⁻¹` on
`R ⊗_K M₂(K) ≅ M₂(R)`. -/
def conjRep : AlgebraicGeometry.AffineGroupScheme.Representation (gl2 K)
    (Matrix (Fin 2) (Fin 2) K) where
  app R := GrpCat.ofHom ((conjUnit R).comp
    (Units.map (matrixEquivTensor (Fin 2) K R : Matrix (Fin 2) (Fin 2) R →* _)))
  naturality {R S} f := by
    refine GrpCat.hom_ext <| MonoidHom.ext fun g => Units.ext <| LinearMap.ext fun x => ?_
    have hT : ∀ y : R ⊗[K] Matrix (Fin 2) (Fin 2) K, f.hom.toLinearMap.rTensor _ y =
        Algebra.TensorProduct.map f.hom (AlgHom.id K _) y := by
      intro y
      induction y using TensorProduct.induction_on with
      | zero => simp
      | tmul r m => simp
      | add y z hy hz => simp only [map_add, hy, hz]
    have hΦ : ∀ M : Matrix (Fin 2) (Fin 2) R,
        Algebra.TensorProduct.map f.hom (AlgHom.id K _) (matrixEquivTensor (Fin 2) K R M) =
          matrixEquivTensor (Fin 2) K S (M.map f.hom) := by
      intro M
      simp [matrixEquivTensor_apply, map_sum]
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul s v =>
      change _ = Module.End.baseChangeAlgHom f.hom _ (s ⊗ₜ v)
      simp only [Module.End.baseChangeAlgHom, MonoidHom.coe_mk, OneHom.coe_mk,
        LinearMap.liftBaseChange_tmul, LinearMap.coe_comp, Function.comp_apply,
        TensorProduct.mk_apply, LinearMap.coe_restrictScalars]
      rw [hT]
      let g' : (Matrix (Fin 2) (Fin 2) R)ˣ := g
      change matrixEquivTensor (Fin 2) K S ((g' : Matrix (Fin 2) (Fin 2) R).map f.hom) *
          ((s ⊗ₜ v) *
            matrixEquivTensor (Fin 2) K S ((↑g'⁻¹ : Matrix (Fin 2) (Fin 2) R).map f.hom)) =
        s • Algebra.TensorProduct.map f.hom (AlgHom.id K _)
          (matrixEquivTensor (Fin 2) K R (g' : Matrix (Fin 2) (Fin 2) R) * ((1 ⊗ₜ v) *
            matrixEquivTensor (Fin 2) K R (↑g'⁻¹ : Matrix (Fin 2) (Fin 2) R)))
      rw [map_mul, map_mul, hΦ, hΦ, Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply]
      have e : (s ⊗ₜ[K] v : S ⊗[K] Matrix (Fin 2) (Fin 2) K) = s • (1 ⊗ₜ v) := by
        rw [smul_tmul', smul_eq_mul, mul_one]
      rw [e, smul_mul_assoc, mul_smul_comm]
    | add x y hx hy => simp only [map_add, hx, hy]

/-- The idempotent `diag(1, 0)`. -/
def diagE (F : Type*) [Field F] : Matrix (Fin 2) (Fin 2) F := !![1, 0; 0, 0]

/-- Over a field, a `2 × 2` matrix is conjugate to `diag(1, 0)` iff it is an idempotent
of trace `1`. -/
theorem exists_conj_diagE_iff {F : Type*} [Field F] (P : Matrix (Fin 2) (Fin 2) F) :
    (∃ g : (Matrix (Fin 2) (Fin 2) F)ˣ,
      P = (g : Matrix (Fin 2) (Fin 2) F) * diagE F * (↑g⁻¹ : Matrix (Fin 2) (Fin 2) F)) ↔
      P * P = P ∧ P.trace = 1 := by
  have hE : diagE F * diagE F = diagE F := by
    rw [diagE, Matrix.mul_fin_two]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  constructor
  · rintro ⟨g, rfl⟩
    refine ⟨?_, ?_⟩
    · calc (g : Matrix (Fin 2) (Fin 2) F) * diagE F * ↑g⁻¹ * (↑g * diagE F * ↑g⁻¹)
          = ↑g * (diagE F * ((↑g⁻¹ * ↑g) * diagE F)) * ↑g⁻¹ := by
            simp only [mul_assoc]
        _ = ↑g * diagE F * ↑g⁻¹ := by
            rw [Units.inv_mul, one_mul, hE, mul_assoc]
    · rw [Matrix.trace_mul_cycle, Units.inv_mul, one_mul]
      simp [diagE, Matrix.trace_fin_two]
  · rintro ⟨hP, htr⟩
    obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d : F, P = !![a, b; c, d] :=
      ⟨P 0 0, P 0 1, P 1 0, P 1 1, Matrix.eta_fin_two P⟩
    rw [Matrix.mul_fin_two] at hP
    have e00 : a * a + b * c = a := by simpa using congrFun (congrFun hP 0) 0
    have e01 : a * b + b * d = b := by simpa using congrFun (congrFun hP 0) 1
    have e10 : c * a + d * c = c := by simpa using congrFun (congrFun hP 1) 0
    have e11 : c * b + d * d = d := by simpa using congrFun (congrFun hP 1) 1
    have tr : a + d = 1 := by simpa [Matrix.trace_fin_two] using htr
    have key : ∀ g₀ : Matrix (Fin 2) (Fin 2) F, g₀.det ≠ 0 →
        g₀ * diagE F = !![a, b; c, d] * g₀ →
        ∃ g : (Matrix (Fin 2) (Fin 2) F)ˣ, !![a, b; c, d] =
          (g : Matrix (Fin 2) (Fin 2) F) * diagE F * (↑g⁻¹ : Matrix (Fin 2) (Fin 2) F) := by
      intro g₀ hdet hg
      refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero g₀ hdet, ?_⟩
      set g := Matrix.GeneralLinearGroup.mkOfDetNeZero g₀ hdet
      have hgv : (g : Matrix (Fin 2) (Fin 2) F) = g₀ := rfl
      rw [hgv, hg, mul_assoc, ← hgv, Units.mul_inv, mul_one]
    by_cases ha : a = 0
    · subst ha
      have hd : d = 1 := by simpa using tr
      subst hd
      have hbc : b * c = 0 := by simpa using e00
      refine key !![b, 1; 1, -c] ?_ ?_
      · rw [Matrix.det_fin_two_of, show b * -c - 1 * 1 = -(b * c) - 1 by ring, hbc]; simp
      · rw [diagE, Matrix.mul_fin_two, Matrix.mul_fin_two]
        ext i j; fin_cases i <;> fin_cases j <;> simp
        all_goals first
          | exact mul_eq_zero.mp hbc | exact (mul_eq_zero.mp hbc).symm
    · refine key !![a, -b; c, a] ?_ ?_
      · rw [Matrix.det_fin_two_of, show a * a - -b * c = a by linear_combination e00]
        exact ha
      · rw [diagE, Matrix.mul_fin_two, Matrix.mul_fin_two]
        ext i j; fin_cases i <;> fin_cases j <;> simp
        all_goals first
          | linear_combination (-1 : F) * e00 | linear_combination (-1 : F) * e10
          | linear_combination e00 - a * tr | linear_combination (0 : F) * e00

/-- `M₂(K̄) ≅ K̄ ⊗_K M₂(K)` is `K̄`-linear. -/
theorem matrixEquivTensor_symm_smul (c : AlgebraicClosure K)
    (x : AlgebraicClosure K ⊗[K] Matrix (Fin 2) (Fin 2) K) :
    (matrixEquivTensor (Fin 2) K (AlgebraicClosure K)).symm (c • x) =
      c • (matrixEquivTensor (Fin 2) K (AlgebraicClosure K)).symm x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a m => rw [smul_tmul', matrixEquivTensor_apply_symm, matrixEquivTensor_apply_symm,
      smul_eq_mul, mul_smul]
  | add x y hx hy => rw [smul_add, map_add, map_add, hx, hy, smul_add]

/-- The matrix entry `(i, j)` as a `K̄`-linear form on
`K̄ ⊗_K M₂(K) ≅ M₂(K̄)`. -/
def coord (i j : Fin 2) :
    Module.Dual (AlgebraicClosure K) (AlgebraicClosure K ⊗[K] Matrix (Fin 2) (Fin 2) K) where
  toFun x := (matrixEquivTensor (Fin 2) K (AlgebraicClosure K)).symm x i j
  map_add' x y := by simp
  map_smul' c x := by simp [matrixEquivTensor_symm_smul]

/-- Test (`n = 2`, `r = 1`): under `GL₂` acting on `M₂(K)` by conjugation, the orbit of the
idempotent `diag(1, 0)` is closed; over `K̄` it is the set of idempotents of trace `1`, the zero
set of the entries of `M² - M` and of `tr M - 1`.
Catalogue: nt-def-orbit-of-an-algebraic-group-action. -/
theorem isClosedOrbit_conjRep_diagE : (conjRep K).IsClosedOrbit (diagE K) := by
  set Φ := matrixEquivTensor (Fin 2) K (AlgebraicClosure K)
  have hE : Φ.symm (1 ⊗ₜ diagE K) = diagE (AlgebraicClosure K) := by
    rw [matrixEquivTensor_apply_symm, one_smul]
    ext i j; fin_cases i <;> fin_cases j <;> simp [diagE]
  have horbit : ∀ w, w ∈ (conjRep K).orbit (diagE K) ↔
      ∃ g : (Matrix (Fin 2) (Fin 2) (AlgebraicClosure K))ˣ,
        Φ.symm w = (g : Matrix (Fin 2) (Fin 2) (AlgebraicClosure K)) *
          diagE (AlgebraicClosure K) *
            (↑g⁻¹ : Matrix (Fin 2) (Fin 2) (AlgebraicClosure K)) := by
    intro w
    constructor
    · rintro ⟨g, rfl⟩
      let g' : (Matrix (Fin 2) (Fin 2) (AlgebraicClosure K))ˣ := g
      refine ⟨g', ?_⟩
      change Φ.symm (Φ (g' : Matrix (Fin 2) (Fin 2) (AlgebraicClosure K)) * ((1 ⊗ₜ diagE K) *
        Φ (↑g'⁻¹ : Matrix (Fin 2) (Fin 2) (AlgebraicClosure K)))) = _
      rw [map_mul, map_mul, hE, Φ.symm_apply_apply, Φ.symm_apply_apply, mul_assoc]
    · rintro ⟨g, hg⟩
      refine ⟨g, ?_⟩
      change Φ (g : Matrix (Fin 2) (Fin 2) (AlgebraicClosure K)) * ((1 ⊗ₜ diagE K) *
        Φ (↑g⁻¹ : Matrix (Fin 2) (Fin 2) (AlgebraicClosure K))) = w
      apply Φ.symm.injective
      rw [map_mul, map_mul, hE, Φ.symm_apply_apply, Φ.symm_apply_apply, hg, mul_assoc]
  have hc : ∀ i j, (fun x => Φ.symm x i j) ∈ Algebra.adjoin (AlgebraicClosure K)
      (Set.range fun f : Module.Dual (AlgebraicClosure K)
        (AlgebraicClosure K ⊗[K] Matrix (Fin 2) (Fin 2) K) => ⇑f) :=
    fun i j => Algebra.subset_adjoin ⟨coord K i j, rfl⟩
  refine ⟨insert (fun x => (Φ.symm x).trace - 1)
    (Set.range fun ij : Fin 2 × Fin 2 => fun x => (Φ.symm x * Φ.symm x - Φ.symm x) ij.1 ij.2),
    ?_, ?_⟩
  · rintro p (rfl | ⟨⟨i, j⟩, rfl⟩)
    · have : (fun x => (Φ.symm x).trace - 1) =
          (fun x => Φ.symm x 0 0) + (fun x => Φ.symm x 1 1) - 1 := by
        funext x; simp [Matrix.trace_fin_two]
      rw [this]
      exact Subalgebra.sub_mem _ (Subalgebra.add_mem _ (hc 0 0) (hc 1 1)) (Subalgebra.one_mem _)
    · have : (fun x => (Φ.symm x * Φ.symm x - Φ.symm x) i j) =
          ∑ k, (fun x => Φ.symm x i k) * (fun x => Φ.symm x k j) -
            (fun x => Φ.symm x i j) := by
        funext x; simp [Matrix.mul_apply]
      change (fun x => (Φ.symm x * Φ.symm x - Φ.symm x) i j) ∈
        Algebra.adjoin (AlgebraicClosure K) _
      rw [this]
      exact Subalgebra.sub_mem _
        (Subalgebra.sum_mem _ fun k _ => Subalgebra.mul_mem _ (hc i k) (hc k j)) (hc i j)
  · ext w
    rw [horbit, exists_conj_diagE_iff]
    simp only [Set.mem_ofPred_eq, Set.forall_mem_insert, Set.forall_mem_range]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by rw [h2, sub_self], fun ij => by rw [h1, sub_self]; rfl⟩
    · rintro ⟨h1, h2⟩
      refine ⟨?_, sub_eq_zero.mp h1⟩
      ext i j
      exact sub_eq_zero.mp (h2 (i, j))

/-- `𝔾_m = GL₁` over `ℚ`, written out, is reductive (the case `n = 1` of `GLₙ` being reductive).
Catches a unipotence test by SOME representation instead of every one: the trivial
representation makes every point unipotent, and `𝔾_m` is its own closed normal connected
subgroup.
Catalogue: nt-def-reductive-algebraic-group. -/
theorem isReductive_gm_rat (G : CommAlgCat.{0} ℚ ⥤ GrpCat.{0})
    (hG : G =
      { obj := fun A => GrpCat.of Aˣ
        map := fun f => GrpCat.ofHom (Units.map (f.hom : _ →* _))
        map_id := fun _ => rfl
        map_comp := fun _ _ => rfl })
    [(G ⋙ forget GrpCat).IsCorepresentable] : IsReductive G := by
  subst hG
  exact gm_isReductive ℚ

/-- `𝔾_a` over `ℚ`, written out, is not reductive. Catches a definition that drops the
unipotent-subgroup clause and keeps only ⸢affine group variety⸣.
Catalogue: nt-def-reductive-algebraic-group. -/
theorem not_isReductive_ga_rat (G : CommAlgCat.{0} ℚ ⥤ GrpCat.{0})
    (hG : G =
      { obj := fun A => GrpCat.of (Multiplicative A)
        map := fun f =>
          GrpCat.ofHom (AddMonoidHom.toMultiplicative f.hom.toRingHom.toAddMonoidHom)
        map_id := fun _ => rfl
        map_comp := fun _ _ => rfl })
    [(G ⋙ forget GrpCat).IsCorepresentable] : ¬ IsReductive G := by
  subst hG
  exact not_isReductive_ga ℚ

/-- `GL₂` over every perfect field is reductive, in every characteristic.  This group is not
commutative, and its group of `K̄`-points has non-trivial subgroups of unipotent matrices, such as
the upper unitriangular ones; none of them is normal: a normal subgroup of `GL₂(K̄)` whose elements
act unipotently in the standard representation is trivial
(`AlgebraicGroup.GL2.eq_bot_of_normal_of_isNilpotent`), and normality is the only hypothesis on the
subgroup that the proof uses besides unipotence.  The coordinate ring is
`K[x₀₀, x₀₁, x₁₀, x₁₁][1/det]`.

Over a field of positive characteristic not every representation of `GL₂` is a sum of simple ones,
so reductive does not mean linearly reductive.
Catalogue: nt-def-reductive-algebraic-group. -/
theorem isReductive_gl2 (K : Type) [Field K] [PerfectField K] :
    IsReductive (Module.generalLinearGroupFunctor K (Fin 2 → K)) := by
  refine ⟨GL2.finiteType_coreprX K, GL2.isGeometricallyReduced_coreprX K, ?_⟩
  intro I H _ hN _ _ hU
  let Hbar : Subgroup (Module.End (AlgebraicClosure K)
      (AlgebraicClosure K ⊗[K] (Fin 2 → K)))ˣ := H (CommAlgCat.of K (AlgebraicClosure K))
  have hNbar : Hbar.Normal := hN _
  have hS := GL2.eq_bot_of_normal_of_isNilpotent
    (Hbar.map (GL2.matEquiv K (AlgebraicClosure K)).toMonoidHom)
    (hNbar.map _ (GL2.matEquiv K (AlgebraicClosure K)).surjective) (by
      rintro _ ⟨h, hh, rfl⟩
      exact (GL2.isNilpotent_sub_one_iff K (AlgebraicClosure K) h).mp
        (hU h hh (Fin 2 → K) (𝟙 _)))
  exact (Subgroup.map_eq_bot_iff_of_injective _ (GL2.matEquiv K _).injective).mp hS

/-- `GL₂` over `ℚ` is reductive.
Catalogue: nt-def-reductive-algebraic-group. -/
theorem isReductive_gl2_rat :
    IsReductive (Module.generalLinearGroupFunctor ℚ (Fin 2 → ℚ)) :=
  isReductive_gl2 ℚ

/-- The group `B` of invertible upper triangular `2 × 2` matrices over `ℚ` is an affine group
variety, with coordinate ring `ℚ[a, b, d][1/(a d)]`, and it is not reductive: the matrices
`(1 x; 0 1)` form a closed normal connected subgroup variety, the image of `𝔾_a`, which is a
proper subgroup, is not trivial, and all of whose points are unipotent.  This is the source's
own example of a group that is not reductive.
Catalogue: nt-def-reductive-algebraic-group. -/
theorem not_isReductive_upperTriangular_rat :
    Algebra.FiniteType ℚ (Borel.functor ℚ ⋙ forget GrpCat).coreprX ∧
      Algebra.IsGeometricallyReduced ℚ (Borel.functor ℚ ⋙ forget GrpCat).coreprX ∧
        ¬ IsReductive (Borel.functor ℚ) := by
  refine ⟨Borel.finiteType_coreprX ℚ, Borel.isGeometricallyReduced_coreprX ℚ, ?_⟩
  rintro ⟨-, -, hred⟩
  obtain ⟨I, hI, hconn, hgr⟩ := Ga.exists_ideal_of_hom (Borel.corep ℚ) (Borel.shearHom ℚ)
    (Borel.shearComap ℚ) (Borel.mem_range_shearHom_iff ℚ)
  have hbot := hred I (fun R => ((Borel.shearHom ℚ).app R).hom.range) hI
    (fun R => by
      change ((Borel.shear R).range).Normal
      rw [Borel.range_shear]
      infer_instance)
    hconn hgr fun h hh V _ _ _ ρ => Ga.isNilpotent_sub_one_of_mem_range (Borel.shearHom ℚ) hh V ρ
  have hmem : Borel.shear (AlgebraicClosure ℚ) (Multiplicative.ofAdd 1) ∈
      (Borel.shear (AlgebraicClosure ℚ)).range := ⟨_, rfl⟩
  have h1 : Borel.shear (AlgebraicClosure ℚ) (Multiplicative.ofAdd 1) = 1 :=
    (Subgroup.mem_bot).1 (hbot ▸ hmem)
  have h2 := congrArg (fun g : Borel.upperTriangular (AlgebraicClosure ℚ) =>
    (g.1 : Matrix (Fin 2) (Fin 2) (AlgebraicClosure ℚ)) 0 1) h1
  simp [Borel.shear] at h2

/-- The `𝔾_m`-orbit of `1 ∈ 𝔸¹` over `ℚ`, for the scaling representation written out by its
values, is all of `𝔸¹(ℚ̄) ∖ {0}`. Catches an orbit taken over the `ℚ`-points only.
Catalogue: nt-def-orbit-of-an-algebraic-group-action. -/
theorem orbit_gm_rat_one
    (ρ : AlgebraicGeometry.AffineGroupScheme.Representation
      ({ obj := fun A => GrpCat.of Aˣ
         map := fun f => GrpCat.ofHom (Units.map (f.hom : _ →* _))
         map_id := fun _ => rfl
         map_comp := fun _ _ => rfl } : CommAlgCat.{0} ℚ ⥤ GrpCat.{0}) ℚ)
    (hρ : ∀ (R : CommAlgCat.{0} ℚ) (g : Rˣ),
      ((ρ.app R).hom g).1 = algebraMap R (Module.End R (R ⊗[ℚ] ℚ)) g) :
    ρ.orbit 1 = {w | w ≠ 0} := by
  obtain rfl : ρ = gmStd ℚ :=
    NatTrans.ext (funext fun R => GrpCat.hom_ext (MonoidHom.ext fun g => Units.ext (hρ R g)))
  exact orbit_gmStd_one ℚ

/-- The `𝔾_m`-orbit `𝔸¹ ∖ {0}` of `1` over `ℚ`, for the scaling representation written out by
its values, is not closed. Catches ⸢closed⸣ read as the zero set of arbitrary functions.
Catalogue: nt-def-orbit-of-an-algebraic-group-action. -/
theorem not_isClosedOrbit_gm_rat_one
    (ρ : AlgebraicGeometry.AffineGroupScheme.Representation
      ({ obj := fun A => GrpCat.of Aˣ
         map := fun f => GrpCat.ofHom (Units.map (f.hom : _ →* _))
         map_id := fun _ => rfl
         map_comp := fun _ _ => rfl } : CommAlgCat.{0} ℚ ⥤ GrpCat.{0}) ℚ)
    (hρ : ∀ (R : CommAlgCat.{0} ℚ) (g : Rˣ),
      ((ρ.app R).hom g).1 = algebraMap R (Module.End R (R ⊗[ℚ] ℚ)) g) :
    ¬ ρ.IsClosedOrbit 1 := by
  obtain rfl : ρ = gmStd ℚ :=
    NatTrans.ext (funext fun R => GrpCat.hom_ext (MonoidHom.ext fun g => Units.ext (hρ R g)))
  exact not_isClosedOrbit_gmStd_one ℚ

section Constant

variable (Γ : Type u) [Group Γ] [Fintype Γ] [DecidableEq Γ]

attribute [local instance] Hadic.FunctionMonoid.hopfAlgebra

/-- In a commutative ring with connected spectrum an idempotent is `0` or `1`. -/
theorem eq_zero_or_eq_one_of_isIdempotentElem {R : Type*} [CommRing R]
    [ConnectedSpace (PrimeSpectrum R)] {e : R} (he : IsIdempotentElem e) : e = 0 ∨ e = 1 := by
  have h := PrimeSpectrum.isClopen_basicOpen_of_mul_add e (1 - e)
    (by rw [mul_sub, mul_one, he.eq, sub_self]) (by ring)
  rcases isClopen_iff.1 h with h0 | h1
  · left
    refine PrimeSpectrum.basicOpen_injOn_isIdempotentElem he IsIdempotentElem.zero
      (TopologicalSpace.Opens.ext ?_)
    rw [h0]
    simp
  · right
    refine PrimeSpectrum.basicOpen_injOn_isIdempotentElem he IsIdempotentElem.one
      (TopologicalSpace.Opens.ext ?_)
    rw [h1]
    simp

omit [Group Γ] in
/-- The algebra of functions on a finite set is geometrically reduced. -/
theorem geomReduced_pi : Algebra.IsGeometricallyReduced K (Γ → K) :=
  (Algebra.isGeometricallyReduced_field_iff K _).mpr
    (isReduced_of_injective
      (Algebra.TensorProduct.piScalarRight K (AlgebraicClosure K) (AlgebraicClosure K) Γ)
      (AlgEquiv.injective _))

/-- A finite constant group over a perfect field, with coordinate ring the functions on the
group, is reductive, in every characteristic: its only closed connected subgroup is the trivial
one.  The group itself is a closed normal subgroup variety, and for a group of order `p` in
characteristic `p` all its points are unipotent; it is not connected.
Catalogue: nt-def-reductive-algebraic-group. -/
theorem isReductive_points_constant [PerfectField K] :
    IsReductive (AffineGroup.points K (Γ → K)) := by
  refine (isReductive_iff_of_corepresentableBy
    (AffineGroup.pointsCorepresentableBy K (Γ → K))).2
      ⟨inferInstance, geomReduced_pi K Γ, fun I H hH _ hconn _ _ => ?_⟩
  have hker : ∀ g : AffineGroup.Points K (Γ → K) (AlgebraicClosure K), g ∈ H K̄ ↔
      I ≤ RingHom.ker (AffineGroup.Points.hom g) := hH K̄
  have hone : ∀ f : Γ → K, (1 : AffineGroup.Points K (Γ → K) (AlgebraicClosure K)).hom f =
      algebraMap K (AlgebraicClosure K) (f 1) := fun f => rfl
  have hidem : IsIdempotentElem (Pi.single 1 1 : Γ → K) := by
    change (Pi.single 1 1 : Γ → K) * Pi.single 1 1 = Pi.single 1 1
    rw [← Pi.single_mul, mul_one]
  have hnot : (Pi.single 1 1 : Γ → K) ∉ I := fun hmem => by
    have h1 := (hker 1).1 (H K̄).one_mem hmem
    rw [RingHom.mem_ker, hone, Pi.single_eq_same, map_one] at h1
    exact one_ne_zero h1
  have hmem : 1 - (Pi.single 1 1 : Γ → K) ∈ I := by
    rcases eq_zero_or_eq_one_of_isIdempotentElem (hidem.map (Ideal.Quotient.mk I)) with h0 | h1
    · exact absurd (Ideal.Quotient.eq_zero_iff_mem.1 h0) hnot
    · rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, h1, sub_self]
  have key : ∀ h : AffineGroup.Points K (Γ → K) (AlgebraicClosure K), h ∈ H K̄ → h = 1 := by
    intro h hh
    have h1 : h.hom (Pi.single 1 1) = 1 := by
      have h2 := (hker h).1 hh hmem
      rw [RingHom.mem_ker, map_sub, map_one, sub_eq_zero] at h2
      exact h2.symm
    refine AffineGroup.Points.ext fun f => ?_
    have h3 : f * Pi.single 1 1 = f 1 • (Pi.single 1 1 : Γ → K) := by
      ext b
      by_cases hb : b = 1
      · subst hb
        simp
      · simp [Pi.single_eq_of_ne hb]
    calc h.hom f = h.hom (f * Pi.single 1 1) := by rw [map_mul, h1, mul_one]
      _ = algebraMap K (AlgebraicClosure K) (f 1) := by
          rw [h3, map_smul, h1, Algebra.algebraMap_eq_smul_one]
      _ = (1 : AffineGroup.Points K (Γ → K) (AlgebraicClosure K)).hom f := (hone f).symm
  exact eq_bot_iff.2 fun h hh => Subgroup.mem_bot.2 (key h hh)

end Constant

section GroupVariety

/-- The variety conditions read on a coordinate Hopf algebra. -/
theorem variety_points {A : Type u} [CommRing A] [HopfAlgebra K A] [PerfectField K]
    (h : IsReductive (AffineGroup.points K A)) :
    Algebra.FiniteType K A ∧ Algebra.IsGeometricallyReduced K A := by
  let e := CommAlgCat.algEquivOfIso (AffineGroup.pointsCorepresentableBy K A).isoCoreprX
  have := h.2.1
  exact ⟨h.1.equiv e.symm, Algebra.IsGeometricallyReduced.of_injective e.toAlgHom e.injective⟩

/-- The additive group of `ℚ` is not finitely generated. -/
theorem not_fg_rat : ¬ AddGroup.FG ℚ := by
  rintro ⟨S, hS⟩
  set N : ℕ := ∏ q ∈ S, q.den
  have hN : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun q _ => q.den_nz)
  have hle : (⊤ : AddSubgroup ℚ) ≤ AddSubgroup.zmultiples ((N : ℚ)⁻¹) := by
    rw [← hS, AddSubgroup.closure_le]
    intro q hq
    obtain ⟨c, hc⟩ : q.den ∣ N := Finset.dvd_prod_of_mem _ (Finset.mem_coe.1 hq)
    refine ⟨q.num * c, ?_⟩
    have hc0 : (c : ℚ) ≠ 0 := fun h => hN (by rw [hc, Nat.cast_mul, h, mul_zero])
    conv_rhs => rw [← q.num_div_den]
    simp only [zsmul_eq_mul, Int.cast_mul, Int.cast_natCast, hc, Nat.cast_mul]
    field_simp
  obtain ⟨k, hk⟩ := hle (AddSubgroup.mem_top ((2 * N : ℚ)⁻¹))
  simp only [zsmul_eq_mul] at hk
  field_simp at hk
  have h2 : (k * 2 : ℤ) = 1 := by exact_mod_cast hk
  omega

/-- `μ₂` in characteristic two has only one point over an algebraically closed field, but it is
not reduced, so it is not a reductive group: reductive groups are group varieties.
Catalogue: nt-def-reductive-algebraic-group. -/
theorem not_isReductive_mu_two : ¬ 
    IsReductive (AffineGroup.points (ZMod 2) (AddMonoidAlgebra (ZMod 2) (ZMod 2))) := by
  intro h
  have := (variety_points _ h).2
  have hred : IsReduced (AddMonoidAlgebra (ZMod 2) (ZMod 2)) :=
    Algebra.isReduced_of_isGeometricallyReduced (k := ZMod 2)
  let x : AddMonoidAlgebra (ZMod 2) (ZMod 2) :=
    AddMonoidAlgebra.single 1 1 + AddMonoidAlgebra.single 0 1
  have hx : IsNilpotent x := ⟨2, by
    simp only [x, pow_two, add_mul, mul_add, AddMonoidAlgebra.single_mul_single, add_zero,
      zero_add, mul_one, show (1 : ZMod 2) + 1 = 0 from rfl]
    rw [add_comm (AddMonoidAlgebra.single (1 : ZMod 2) (1 : ZMod 2)), add_add_add_comm,
      ← AddMonoidAlgebra.single_add, ← AddMonoidAlgebra.single_add]
    simp [show (1 : ZMod 2) + 1 = 0 from rfl]⟩
  have h1 := congrArg (fun f => AddMonoidAlgebra.coeff f (0 : ZMod 2)) (hred.eq_zero x hx)
  simp [x] at h1

/-- The diagonalisable group of the additive group of `ℚ`, the limit of the tori under the power
maps, is not reductive: its coordinate ring `ℚ[ℚ]` is not of finite type.
Catalogue: nt-def-reductive-algebraic-group. -/
theorem not_isReductive_diag_rat : ¬ 
    IsReductive (AffineGroup.points ℚ (AddMonoidAlgebra ℚ ℚ)) := fun h =>
  not_fg_rat (AddMonoidAlgebra.finiteType_iff_group_fg.mp (variety_points _ h).1)

end GroupVariety

/-- **Reductive Hopf algebras.**  The functor of points of a smooth commutative Hopf algebra over
the complex numbers is reductive exactly when the Hopf algebra is: when the unipotent radical of its
base change to an algebraic closure is trivial. -/
theorem isReductive_points_iff_hopfAlgebra {H : Type} [CommRing H] [HopfAlgebra ℂ H]
    [Algebra.Smooth ℂ H] :
    IsReductive (AffineGroup.points ℂ H) ↔ HopfAlgebra.IsReductive ℂ H := by
  refine ⟨fun h => ⟨‹_›, ⟨HopfAlgebra.RadicalSanity.isSmoothConnectedNormal_ker_counit _ _,
    fun _ => HopfAlgebra.RadicalSanity.isUnipotentPoint_of_forall_mem_ker_counit⟩, fun _ hJ =>
      Checks.ReductivePoints.ker_counit_le_of_isReductive_points h hJ.1 hJ.2⟩, fun h => ?_⟩
  obtain ⟨n, c, hc⟩ := HopfPoint.exists_isPointMatrix (H := H)
  exact (Checks.ReductivePoints.isReductive_points_iff hc).2 (hc.isReductive_pointGroup h)

end AlgebraicGroup.GroupRepresentationSanity
