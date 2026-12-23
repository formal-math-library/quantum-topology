import Canon.AlgebraicGeometry.Group.Affine.Basic
import Canon.AlgebraicGeometry.Group.Affine.FaithfulRepresentation
import Canon.Lemmas.AlgebraicGroup.Borel
import Canon.Lemmas.AlgebraicGroup.InjectiveNotClosed
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Topology.Connected.Clopen
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Prod
import Mathlib.RingTheory.Finiteness.Cardinality
import Canon.Lemmas.AffineGroupScheme.Smoothness
import Canon.Lemmas.AffineGroupScheme.Connected
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.MvPolynomial
import Mathlib.RingTheory.Localization.Away.Basic

universe u

open CategoryTheory TensorProduct AlgebraicGeometry.FunctorOfPoints

namespace AlgebraicGeometry.AffineGroupScheme.Example

variable (k : Type u) [CommRing k]

/-- The trivial group functor `R ↦ 1` over `k`. -/
def trivialGroup : CommAlgCat.{u} k ⥤ GrpCat.{u} :=
  (Functor.const _).obj (GrpCat.of PUnit.{u + 1})

/-- `Spec k` corepresents the trivial group: `Hom_k(k, R)` is a point. -/
def trivialGroupCorep :
    (trivialGroup k ⋙ forget GrpCat).CorepresentableBy (CommAlgCat.of k k) where
  homEquiv {Y} :=
    { toFun := fun _ => (PUnit.unit : PUnit.{u + 1})
      invFun := fun _ => CommAlgCat.ofHom (Algebra.ofId k Y)
      left_inv := fun _ => CommAlgCat.hom_ext (Subsingleton.elim _ _)
      right_inv := fun _ => rfl }
  homEquiv_comp _ _ := rfl

instance : (trivialGroup k ⋙ forget GrpCat).IsCorepresentable :=
  (trivialGroupCorep k).isCorepresentable

/-- The unit morphism `1 → G`. -/
def unitHom (G : CommAlgCat.{u} k ⥤ GrpCat.{u}) : trivialGroup k ⟶ G where
  app R := GrpCat.ofHom 1
  naturality _ _ _ := by ext; simp [trivialGroup]

/-- Every `k`-algebra map into `O(1) ≅ k` is surjective. -/
theorem surjective_hom_ringOfFunctions_trivialGroup {A : CommAlgCat.{u} k}
    (f : A ⟶ ringOfFunctions (trivialGroup k ⋙ forget GrpCat)) : Function.Surjective f.hom := by
  intro b
  let e := (trivialGroupCorep k).isoCoreprX
  refine ⟨algebraMap k A (e.inv.hom b), ?_⟩
  rw [AlgHom.commutes]
  conv_rhs => rw [← CommAlgCat.hom_inv_apply e b]
  exact (e.hom.hom.commutes _).symm

/-- The additive group `𝔾_a(R) = R` (written multiplicatively) over `k`. -/
def additiveGroup : CommAlgCat.{u} k ⥤ GrpCat.{u} where
  obj R := GrpCat.of (Multiplicative R)
  map φ := GrpCat.ofHom (AddMonoidHom.toMultiplicative φ.hom.toRingHom.toAddMonoidHom)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `Spec k[X]` corepresents `𝔾_a`: `Hom_k(k[X], R) ≃ R`, `f ↦ f(X)`. -/
noncomputable def additiveGroupCorep :
    (additiveGroup k ⋙ forget GrpCat).CorepresentableBy (CommAlgCat.of k (Polynomial k)) where
  homEquiv {Y} :=
    { toFun := fun f => (Multiplicative.ofAdd (f.hom Polynomial.X) : Multiplicative Y)
      invFun := fun y =>
        CommAlgCat.ofHom (Polynomial.aeval (Multiplicative.toAdd (y : Multiplicative Y)))
      left_inv := fun f => CommAlgCat.hom_ext (Polynomial.algHom_ext (by simp))
      right_inv := fun y => by simp; rfl }
  homEquiv_comp _ _ := rfl

instance : (additiveGroup k ⋙ forget GrpCat).IsCorepresentable :=
  (additiveGroupCorep k).isCorepresentable

/-- Degenerate case `V = 0`: `GL_0(R) = Aut_R(R ⊗_k 0)` is the trivial group for every `R`.
Catalogue: nt-def-general-linear-group-of-a-module. -/
theorem subsingleton_generalLinearGroupFunctor_punit (R : CommAlgCat.{u} k) :
    Subsingleton ((Module.generalLinearGroupFunctor k PUnit.{u + 1}).obj R) := by
  change Subsingleton (LinearMap.GeneralLinearGroup R (R ⊗[k] PUnit.{u + 1}))
  have h0 : ∀ z : R ⊗[k] PUnit.{u + 1}, z = 0 := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => rfl
    | tmul r p => rw [Subsingleton.elim p 0, tmul_zero]
    | add a b ha hb => rw [ha, hb, add_zero]
  exact ⟨fun f g => Units.ext (LinearMap.ext fun z => (h0 _).trans (h0 _).symm)⟩

/-- `GL_1 ⊇ 𝔾_m`: for `V = k` the scalars `u ↦ u · id` give injective group maps
`Rˣ → GL_k(R)`, natural in the `k`-algebra `R` (so `GL_V(R)` is not `Aut_k(V)`, and the
functoriality is base change).
Catalogue: nt-def-general-linear-group-of-a-module. -/
theorem exists_units_hom_generalLinearGroupFunctor_self :
    ∃ ι : ∀ R : CommAlgCat.{u} k, Rˣ →* (Module.generalLinearGroupFunctor k k).obj R,
      (∀ R, Function.Injective (ι R)) ∧
      ∀ {R S : CommAlgCat.{u} k} (φ : R ⟶ S) (x : Rˣ),
        ((Module.generalLinearGroupFunctor k k).map φ).hom (ι R x) =
          ι S (Units.map φ.hom.toRingHom.toMonoidHom x) := by
  refine ⟨fun R => Units.map (algebraMap R (Module.End R (R ⊗[k] k))).toMonoidHom,
    fun R u v h => Units.ext ?_, fun {R S} φ x => Units.ext (LinearMap.ext fun y => ?_)⟩
  · have h1 : algebraMap R (Module.End R (R ⊗[k] k)) (u : R) (1 ⊗ₜ 1) =
        algebraMap R (Module.End R (R ⊗[k] k)) (v : R) (1 ⊗ₜ 1) :=
      congrArg (fun f : (Module.End R (R ⊗[k] k))ˣ => (f : Module.End R (R ⊗[k] k)) (1 ⊗ₜ 1)) h
    rw [Module.algebraMap_end_apply, Module.algebraMap_end_apply, smul_tmul', smul_tmul',
      smul_eq_mul, smul_eq_mul, mul_one, mul_one] at h1
    simpa using congrArg (TensorProduct.rid k R) h1
  · induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul s c =>
      change LinearMap.liftBaseChange S (φ.hom.toLinearMap.rTensor k ∘ₗ
          (algebraMap R (Module.End R (R ⊗[k] k)) (x : R)).restrictScalars k ∘ₗ
            TensorProduct.mk k R k 1) (s ⊗ₜ c) =
        algebraMap S (Module.End S (S ⊗[k] k)) (φ.hom (x : R)) (s ⊗ₜ c)
      simp [smul_tmul', mul_comm]
    | add y z hy hz => rw [map_add, map_add, hy, hz]

/-- `Spec k` corepresents `GL_0`. -/
noncomputable def glZeroCorep :
    (Module.generalLinearGroupFunctor k PUnit.{u + 1} ⋙ forget GrpCat).CorepresentableBy
      (CommAlgCat.of k k) where
  homEquiv {Y} :=
    { toFun := fun _ => (1 : (Module.generalLinearGroupFunctor k PUnit.{u + 1}).obj Y)
      invFun := fun _ => CommAlgCat.ofHom (Algebra.ofId k Y)
      left_inv := fun _ => CommAlgCat.hom_ext (Subsingleton.elim _ _)
      right_inv := fun _ => (subsingleton_generalLinearGroupFunctor_punit k Y).allEq _ _ }
  homEquiv_comp _ _ := (subsingleton_generalLinearGroupFunctor_punit k _).allEq _ _

instance : (Module.generalLinearGroupFunctor k PUnit.{u + 1} ⋙ forget GrpCat).IsCorepresentable :=
  (glZeroCorep k).isCorepresentable

/-- The unit `1 → G` of every affine group scheme is a closed embedding: `O(G) → O(1) = k` (the
counit) is surjective, although it is not injective (e.g. for `𝔾_a`), and `1(R) → G(R)` is not
surjective on points.
Catalogue: nt-def-closed-embedding-of-affine-group-schemes. -/
theorem isClosedEmbedding_unitHom (G : CommAlgCat.{u} k ⥤ GrpCat.{u})
    [(G ⋙ forget GrpCat).IsCorepresentable] : IsClosedEmbedding (unitHom k G) :=
  surjective_hom_ringOfFunctions_trivialGroup k _

/-- The identity of an affine group scheme is a closed embedding.
Catalogue: nt-def-closed-embedding-of-affine-group-schemes. -/
theorem isClosedEmbedding_id (G : CommAlgCat.{u} k ⥤ GrpCat.{u})
    [(G ⋙ forget GrpCat).IsCorepresentable] : IsClosedEmbedding (𝟙 G) := by
  have h : comorphism (Functor.whiskerRight (𝟙 G) (forget GrpCat)) = 𝟙 _ := by
    exact (G ⋙ forget GrpCat).corepresentableBy.homEquiv.symm_apply_apply (𝟙 _)
  intro b
  exact ⟨b, by rw [h]; rfl⟩

/-- Every representation `1 → GL_V` of the trivial group (with `GL_V` affine) is faithful.
Catalogue: nt-def-representation-of-an-affine-group-scheme. -/
theorem isFaithful_of_trivialGroup {V : Type u} [AddCommGroup V] [Module k V]
    [(Module.generalLinearGroupFunctor k V ⋙ forget GrpCat).IsCorepresentable]
    (ρ : Representation (trivialGroup k) V) : ρ.IsFaithful :=
  surjective_hom_ringOfFunctions_trivialGroup k _

/-- The standard representation `GL_V → GL_V` (with `GL_V` affine) is faithful.
Catalogue: nt-def-representation-of-an-affine-group-scheme. -/
theorem isFaithful_id {V : Type u} [AddCommGroup V] [Module k V]
    [(Module.generalLinearGroupFunctor k V ⋙ forget GrpCat).IsCorepresentable] :
    Representation.IsFaithful (G := Module.generalLinearGroupFunctor k V) (V := V) (𝟙 _) :=
  isClosedEmbedding_id k _

/-- Degenerate case: over every commutative ring `k`, including the zero ring, the trivial group
is linear, via the zero module (`GL_0 = 1`).
Catalogue: nt-def-linear-algebraic-group-2. -/
theorem isLinear_trivialGroup : IsLinear (trivialGroup k) :=
  ⟨PUnit.{u + 1}, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    unitHom k _, isClosedEmbedding_unitHom k _⟩

/-- For `V` finite free with `GL_V` affine, `GL_V` is linear, via its standard representation.
Catalogue: nt-def-linear-algebraic-group-2. -/
theorem isLinear_generalLinearGroupFunctor (V : Type u) [AddCommGroup V] [Module k V]
    [Module.Free k V] [Module.Finite k V]
    [(Module.generalLinearGroupFunctor k V ⋙ forget GrpCat).IsCorepresentable] :
    IsLinear (Module.generalLinearGroupFunctor k V) :=
  ⟨V, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, 𝟙 _,
    isFaithful_id k⟩

variable (K : Type u) [Field K]

/-- The trivial group `Spec K` is an algebraic group.
Catalogue: nt-def-algebraic-group-2. -/
theorem isAlgebraicGroup_trivialGroup : IsAlgebraicGroup (trivialGroup K) :=
  Algebra.FiniteType.equiv (inferInstanceAs (Algebra.FiniteType K K))
    (CommAlgCat.algEquivOfIso (trivialGroupCorep K).isoCoreprX)

/-- `𝔾_a = Spec K[X]` is an algebraic group, although `K[X]` is not a finite `K`-module.
Catalogue: nt-def-algebraic-group-2. -/
theorem isAlgebraicGroup_additiveGroup : IsAlgebraicGroup (additiveGroup K) :=
  Algebra.FiniteType.equiv (inferInstanceAs (Algebra.FiniteType K (Polynomial K)))
    (CommAlgCat.algEquivOfIso (additiveGroupCorep K).isoCoreprX)

/-- A linear group over a field is algebraic, provided `O(GL_V)` is of finite type for every
finite free `V` with `GL_V` affine: `O(G)` is a quotient of some `O(GL_V)` by faithfulness.
Catalogue: nt-def-linear-algebraic-group-2. -/
theorem isAlgebraicGroup_of_isLinear
    (hGL : ∀ (V : Type u) [AddCommGroup V] [Module K V] [Module.Free K V] [Module.Finite K V]
      [(Module.generalLinearGroupFunctor K V ⋙ forget GrpCat).IsCorepresentable],
      Algebra.FiniteType K (ringOfFunctions (C := CommAlgCat.{u} K)
        (Module.generalLinearGroupFunctor K V ⋙ forget GrpCat)))
    (G : CommAlgCat.{u} K ⥤ GrpCat.{u}) [(G ⋙ forget GrpCat).IsCorepresentable]
    (h : IsLinear G) : IsAlgebraicGroup G := by
  obtain ⟨V, _, _, _, _, _, ρ, hρ⟩ := h
  have := hGL V
  exact Algebra.FiniteType.of_surjective _ hρ

/-- A smooth algebraic group has reduced ring of functions (no nonzero nilpotents in `O(G)`).
Catalogue: nt-def-smooth-algebraic-group. -/
theorem isReduced_of_isSmooth (G : CommAlgCat.{u} K ⥤ GrpCat.{u})
    [(G ⋙ forget GrpCat).IsCorepresentable] (h : IsSmooth G) :
    IsReduced (ringOfFunctions (C := CommAlgCat.{u} K) (G ⋙ forget GrpCat)) :=
  haveI := h.2
  Algebra.isReduced_of_isGeometricallyReduced K

/-- The trivial group over a field is smooth.
Catalogue: nt-def-smooth-algebraic-group. -/
theorem isSmooth_trivialGroup : IsSmooth (trivialGroup K) := by
  refine ⟨isAlgebraicGroup_trivialGroup K, ?_⟩
  have : Algebra.IsGeometricallyReduced K K := by
    rw [Algebra.isGeometricallyReduced_field_iff]
    exact isReduced_of_injective (Algebra.TensorProduct.rid K K (AlgebraicClosure K))
      (Algebra.TensorProduct.rid K K (AlgebraicClosure K)).injective
  let e := CommAlgCat.algEquivOfIso (trivialGroupCorep K).isoCoreprX
  exact Algebra.IsGeometricallyReduced.of_injective e.symm.toAlgHom e.symm.injective

/-- The trivial group over a field is connected (`Spec K` is a point).
Catalogue: nt-def-connected-group-scheme. -/
theorem isConnected_trivialGroup : IsConnected (trivialGroup K) := by
  let e := PrimeSpectrum.homeomorphOfRingEquiv
    (CommAlgCat.algEquivOfIso (trivialGroupCorep K).isoCoreprX).toRingEquiv
  have : ConnectedSpace (PrimeSpectrum K) := by
    rw [connectedSpace_iff_clopen]
    refine ⟨inferInstance, fun s _ => ?_⟩
    rcases s.eq_empty_or_nonempty with hs | ⟨x, hx⟩
    · exact Or.inl hs
    · exact Or.inr (Set.eq_univ_of_forall fun y => Subsingleton.elim x y ▸ hx)
  exact e.connectedSpace_iff.mp this

/-- Degenerate case: over the zero ring the trivial group `Spec 0 = ∅` is not connected, although
`0 = 1` is its only idempotent.
Catalogue: nt-def-connected-group-scheme. -/
theorem not_isConnected_trivialGroup_of_subsingleton [Subsingleton k] :
    ¬ IsConnected (trivialGroup k) := by
  intro h
  have hs :
      Subsingleton (ringOfFunctions (C := CommAlgCat.{u} k) (trivialGroup k ⋙ forget GrpCat)) :=
    (CommAlgCat.algEquivOfIso (trivialGroupCorep k).isoCoreprX).symm.injective.subsingleton
  have h' : ConnectedSpace (PrimeSpectrum
      (ringOfFunctions (C := CommAlgCat.{u} k) (trivialGroup k ⋙ forget GrpCat))) := h
  obtain ⟨x⟩ := h'.toNonempty
  exact (PrimeSpectrum.isEmpty_iff_subsingleton.mpr hs).false x

/-- A closed embedding is injective on `R`-points (a monomorphism of functors): this fails for a
comorphism asked to be injective rather than surjective.
Catalogue: nt-def-closed-embedding-of-affine-group-schemes. -/
theorem injective_app_of_isClosedEmbedding {H G : CommAlgCat.{u} k ⥤ GrpCat.{u}}
    [(H ⋙ forget GrpCat).IsCorepresentable] [(G ⋙ forget GrpCat).IsCorepresentable]
    {f : H ⟶ G} (hf : IsClosedEmbedding f) (R : CommAlgCat.{u} k) :
    Function.Injective (f.app R).hom := by
  have key : ∀ α : ringOfFunctions (H ⋙ forget GrpCat) ⟶ R,
      (G ⋙ forget GrpCat).corepresentableBy.homEquiv
          (comorphism (Functor.whiskerRight f (forget GrpCat)) ≫ α) =
        (f.app R).hom ((H ⋙ forget GrpCat).corepresentableBy.homEquiv α) := by
    intro α
    rw [Functor.CorepresentableBy.homEquiv_comp, comorphism, Equiv.apply_symm_apply,
      Functor.coreprx, ← Category.id_comp α, Functor.CorepresentableBy.homEquiv_comp,
      Category.id_comp]
    exact (NatTrans.naturality_apply (Functor.whiskerRight f (forget GrpCat)) α _).symm
  intro x y hxy
  obtain ⟨α, rfl⟩ := (H ⋙ forget GrpCat).corepresentableBy.homEquiv.surjective x
  obtain ⟨β, rfl⟩ := (H ⋙ forget GrpCat).corepresentableBy.homEquiv.surjective y
  have h : comorphism (Functor.whiskerRight f (forget GrpCat)) ≫ α =
      comorphism (Functor.whiskerRight f (forget GrpCat)) ≫ β :=
    (G ⋙ forget GrpCat).corepresentableBy.homEquiv.injective (by rw [key, key]; exact hxy)
  congr 1
  ext a
  obtain ⟨b, rfl⟩ := hf a
  exact congrArg (fun g => g.hom b) h

/-- `𝔾_a → 1` over `ℚ` is not a closed embedding (it is not injective on `ℚ`-points), although
its comorphism `O(1) → O(𝔾_a)` is injective.
Catalogue: nt-def-closed-embedding-of-affine-group-schemes. -/
theorem not_isClosedEmbedding_additive_rat_to_const_punit
    [(({ obj := fun R => GrpCat.of (Multiplicative R)
         map := fun φ => GrpCat.ofHom
           (AddMonoidHom.toMultiplicative φ.hom.toRingHom.toAddMonoidHom)
         map_id := fun _ => rfl
         map_comp := fun _ _ => rfl } : CommAlgCat.{0} ℚ ⥤ GrpCat.{0}) ⋙
      forget GrpCat).IsCorepresentable]
    [((Functor.const (CommAlgCat.{0} ℚ)).obj (GrpCat.of PUnit.{1}) ⋙
      forget GrpCat).IsCorepresentable]
    (f : ({ obj := fun R => GrpCat.of (Multiplicative R)
            map := fun φ => GrpCat.ofHom
              (AddMonoidHom.toMultiplicative φ.hom.toRingHom.toAddMonoidHom)
            map_id := fun _ => rfl
            map_comp := fun _ _ => rfl } : CommAlgCat.{0} ℚ ⥤ GrpCat.{0}) ⟶
      (Functor.const (CommAlgCat.{0} ℚ)).obj (GrpCat.of PUnit.{1})) :
    ¬ IsClosedEmbedding f := fun hf =>
  zero_ne_one (Multiplicative.ofAdd.injective
    (injective_app_of_isClosedEmbedding ℚ hf (CommAlgCat.of ℚ ℚ)
      (Subsingleton.elim (α := PUnit.{1}) _ _) : Multiplicative.ofAdd (0 : ℚ) = .ofAdd 1))

/-- `GL_1 ⊇ 𝔾_m` over `ℚ`: the scalars give injective group maps `Rˣ → GL_ℚ(R)`, natural in `R`
(so `GL_V(R)` is not the constant group `Aut_ℚ(V)`).
Catalogue: nt-def-general-linear-group-of-a-module. -/
theorem exists_units_hom_generalLinearGroupFunctor_rat :
    ∃ ι : ∀ R : CommAlgCat.{0} ℚ, Rˣ →* (Module.generalLinearGroupFunctor ℚ ℚ).obj R,
      (∀ R, Function.Injective (ι R)) ∧
      ∀ {R S : CommAlgCat.{0} ℚ} (φ : R ⟶ S) (x : Rˣ),
        ((Module.generalLinearGroupFunctor ℚ ℚ).map φ).hom (ι R x) =
          ι S (Units.map φ.hom.toRingHom.toMonoidHom x) :=
  exists_units_hom_generalLinearGroupFunctor_self ℚ

/-- No representation `𝔾_a → GL_0` over `ℚ` is faithful (`GL_0` is trivial, `𝔾_a(ℚ)` is not);
this fails if a representation is a morphism `GL_V → G`.
Catalogue: nt-def-representation-of-an-affine-group-scheme. -/
theorem not_isFaithful_additive_rat_punit
    [(({ obj := fun R => GrpCat.of (Multiplicative R)
         map := fun φ => GrpCat.ofHom
           (AddMonoidHom.toMultiplicative φ.hom.toRingHom.toAddMonoidHom)
         map_id := fun _ => rfl
         map_comp := fun _ _ => rfl } : CommAlgCat.{0} ℚ ⥤ GrpCat.{0}) ⋙
      forget GrpCat).IsCorepresentable]
    [(Module.generalLinearGroupFunctor ℚ PUnit.{1} ⋙ forget GrpCat).IsCorepresentable]
    (ρ : Representation
      ({ obj := fun R => GrpCat.of (Multiplicative R)
         map := fun φ => GrpCat.ofHom
           (AddMonoidHom.toMultiplicative φ.hom.toRingHom.toAddMonoidHom)
         map_id := fun _ => rfl
         map_comp := fun _ _ => rfl } : CommAlgCat.{0} ℚ ⥤ GrpCat.{0}) PUnit.{1}) :
    ¬ ρ.IsFaithful := fun hρ =>
  zero_ne_one (Multiplicative.ofAdd.injective
    (injective_app_of_isClosedEmbedding ℚ hρ (CommAlgCat.of ℚ ℚ)
      ((subsingleton_generalLinearGroupFunctor_punit ℚ _).allEq _ _) :
      Multiplicative.ofAdd (0 : ℚ) = .ofAdd 1))

/-- `𝔾_a = Spec ℚ[X]` is an algebraic group, although `ℚ[X]` is not a finite `ℚ`-module.
Catalogue: nt-def-algebraic-group-2. -/
theorem isAlgebraicGroup_additive_rat
    [(({ obj := fun R => GrpCat.of (Multiplicative R)
         map := fun φ => GrpCat.ofHom
           (AddMonoidHom.toMultiplicative φ.hom.toRingHom.toAddMonoidHom)
         map_id := fun _ => rfl
         map_comp := fun _ _ => rfl } : CommAlgCat.{0} ℚ ⥤ GrpCat.{0}) ⋙
      forget GrpCat).IsCorepresentable] :
    IsAlgebraicGroup
      ({ obj := fun R => GrpCat.of (Multiplicative R)
         map := fun φ => GrpCat.ofHom
           (AddMonoidHom.toMultiplicative φ.hom.toRingHom.toAddMonoidHom)
         map_id := fun _ => rfl
         map_comp := fun _ _ => rfl } : CommAlgCat.{0} ℚ ⥤ GrpCat.{0}) :=
  isAlgebraicGroup_additiveGroup ℚ

/-- Degenerate case: over the zero ring `PUnit` the trivial group is linear (via `V = 0`, the
only module there is).
Catalogue: nt-def-linear-algebraic-group-2. -/
theorem isLinear_const_punit_over_punit
    [((Functor.const (CommAlgCat.{0} PUnit.{1})).obj (GrpCat.of PUnit.{1}) ⋙
      forget GrpCat).IsCorepresentable] :
    IsLinear ((Functor.const (CommAlgCat.{0} PUnit.{1})).obj (GrpCat.of PUnit.{1})) :=
  isLinear_trivialGroup PUnit.{1}

/-- Over `𝔽_2`, the group `R ↦ R^ℕ` (`Spec 𝔽_2[X_0, X_1, …]`) is not linear: a faithful
representation is injective on `𝔽_2`-points, and `GL_V(𝔽_2)` is finite.
Catalogue: nt-def-linear-algebraic-group-2. -/
theorem not_isLinear_seq_zmod_two
    [(({ obj := fun R => GrpCat.of (Multiplicative (ℕ → R))
         map := fun φ => GrpCat.ofHom (AddMonoidHom.toMultiplicative
           (φ.hom.toRingHom.toAddMonoidHom.compLeft ℕ))
         map_id := fun _ => rfl
         map_comp := fun _ _ => rfl } : CommAlgCat.{0} (ZMod 2) ⥤ GrpCat.{0}) ⋙
      forget GrpCat).IsCorepresentable] :
    ¬ IsLinear
      ({ obj := fun R => GrpCat.of (Multiplicative (ℕ → R))
         map := fun φ => GrpCat.ofHom (AddMonoidHom.toMultiplicative
           (φ.hom.toRingHom.toAddMonoidHom.compLeft ℕ))
         map_id := fun _ => rfl
         map_comp := fun _ _ => rfl } : CommAlgCat.{0} (ZMod 2) ⥤ GrpCat.{0}) := by
  rintro ⟨V, _, _, _, _, _, ρ, hρ⟩
  have hinj := injective_app_of_isClosedEmbedding (ZMod 2) hρ (CommAlgCat.of (ZMod 2) (ZMod 2))
  have : Finite (ZMod 2 ⊗[ZMod 2] V) := Module.finite_of_finite (ZMod 2)
  have : Finite (Module.End (ZMod 2) (ZMod 2 ⊗[ZMod 2] V)) :=
    Finite.of_injective _ DFunLike.coe_injective
  have : Finite (LinearMap.GeneralLinearGroup (ZMod 2) (ZMod 2 ⊗[ZMod 2] V)) :=
    Finite.of_injective _ Units.val_injective
  have : Finite (ℕ → ZMod 2) := Finite.of_injective (β := LinearMap.GeneralLinearGroup (ZMod 2)
    (ZMod 2 ⊗[ZMod 2] V)) (ρ.app (CommAlgCat.of (ZMod 2) (ZMod 2))).hom hinj
  exact not_finite (ℕ → ZMod 2)

/-- Over `𝔽_2`, the ring of functions of a smooth group is reduced (this fails for `μ_2`, which is
algebraic but not smooth, when smoothness is dropped).
Catalogue: nt-def-smooth-algebraic-group. -/
theorem isReduced_of_isSmooth_zmod_two (G : CommAlgCat.{0} (ZMod 2) ⥤ GrpCat.{0})
    [(G ⋙ forget GrpCat).IsCorepresentable] (h : IsSmooth (K := ZMod 2) G) :
    IsReduced (ringOfFunctions (C := CommAlgCat.{0} (ZMod 2)) (G ⋙ forget GrpCat)) :=
  isReduced_of_isSmooth (ZMod 2) G h

/-- Degenerate case: over the zero ring `PUnit` the trivial group `Spec 0 = ∅` is not connected.
Catalogue: nt-def-connected-group-scheme. -/
theorem not_isConnected_const_punit_over_punit
    [((Functor.const (CommAlgCat.{0} PUnit.{1})).obj (GrpCat.of PUnit.{1}) ⋙
      forget GrpCat).IsCorepresentable] :
    ¬ IsConnected ((Functor.const (CommAlgCat.{0} PUnit.{1})).obj (GrpCat.of PUnit.{1})) :=
  not_isConnected_trivialGroup_of_subsingleton PUnit.{1}

/-! ### Smooth groups: examples, groups that are not smooth, and the role of the closure -/

namespace SmoothGroup

variable (K : Type u) [Field K]

/-- The definition in the words of the source, for any coordinate ring: if the `K`-algebra `A`
corepresents `G`, then `G` is smooth exactly when `A` is finitely generated and `K̄ ⊗_K A` has
no nilpotent element other than `0`.  The algebra that `ringOfFunctions` chooses plays no role. -/
theorem isSmooth_iff_of_corepresentableBy {G : CommAlgCat.{u} K ⥤ GrpCat.{u}}
    [(G ⋙ forget GrpCat).IsCorepresentable] {A : CommAlgCat.{u} K}
    (e : (G ⋙ forget GrpCat).CorepresentableBy A) :
    IsSmooth G ↔ Algebra.FiniteType K A ∧
      ∀ x : AlgebraicClosure K ⊗[K] A, IsNilpotent x → x = 0 := by
  rw [← isReduced_iff]
  exact and_congr (SmoothnessExample.finiteType_ringOfFunctions_iff e)
    (SmoothnessExample.isGeometricallyReduced_ringOfFunctions_iff e)

/-- The additive group over any field is smooth: `K̄ ⊗_K K[X]` is a polynomial ring. -/
theorem isSmooth_additiveGroup : IsSmooth (additiveGroup K) :=
  (isSmooth_iff_of_corepresentableBy K (additiveGroupCorep K)).2
    ⟨inferInstanceAs (Algebra.FiniteType K (Polynomial K)),
      (isReduced_iff _).1 (SmoothnessExample.isReduced_tensor_polynomial K)⟩

/-- The multiplicative group `𝔾_m(R) = Rˣ` over `K`. -/
def multiplicativeGroup : CommAlgCat.{u} K ⥤ GrpCat.{u} where
  obj R := GrpCat.of Rˣ
  map φ := GrpCat.ofHom (Units.map (φ.hom : _ →* _))

instance : (multiplicativeGroup K ⋙ forget GrpCat).IsCorepresentable :=
  (PointsExample.unitsGroupCorep K).isCorepresentable

/-- The multiplicative group over any field is smooth: `K̄ ⊗_K K[T, T⁻¹]` is a ring of Laurent
polynomials. -/
theorem isSmooth_multiplicativeGroup : IsSmooth (multiplicativeGroup K) :=
  (isSmooth_iff_of_corepresentableBy K (PointsExample.unitsGroupCorep K)).2
    ⟨SmoothnessExample.finiteType_laurentPolynomial K,
      (isReduced_iff _).1 (SmoothnessExample.isReduced_tensor_laurentPolynomial K)⟩

/-- The group `μ_n` of `n`-th roots of unity over `K`: `μ_n(R) = {x ∈ Rˣ : x ^ n = 1}`. -/
def rootsOfUnityGroup (n : ℕ) : CommAlgCat.{u} K ⥤ GrpCat.{u} where
  obj R := GrpCat.of (rootsOfUnity n R)
  map φ := GrpCat.ofHom (restrictRootsOfUnity φ.hom n)
  map_id _ := rfl
  map_comp _ _ := rfl

instance (n : ℕ) [NeZero n] : (rootsOfUnityGroup K n ⋙ forget GrpCat).IsCorepresentable :=
  (SmoothnessExample.rootsOfUnityGroupCorep K n).isCorepresentable

/-- `μ_n` is an algebraic group over every field: its coordinate ring is `K[X] / (X ^ n - 1)`. -/
theorem isAlgebraicGroup_rootsOfUnityGroup (n : ℕ) [NeZero n] :
    IsAlgebraicGroup (rootsOfUnityGroup K n) :=
  (SmoothnessExample.finiteType_ringOfFunctions_iff
    (SmoothnessExample.rootsOfUnityGroupCorep K n)).2
    (SmoothnessExample.finiteType_adjoinRoot_X_pow_sub_one K n)

/-- In characteristic `p` the algebraic group `μ_p` is not smooth: in `K[X] / (X ^ p - 1)` the
class of `X - 1` is a nilpotent that is not zero. -/
theorem not_isSmooth_rootsOfUnityGroup (p : ℕ) [Fact p.Prime] [CharP K p] :
    ¬ IsSmooth (rootsOfUnityGroup K p) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  intro h
  have hred := isReduced_of_isSmooth K _ h
  exact SmoothnessExample.not_isReduced_adjoinRoot_X_pow_sub_one K p
    ((SmoothnessExample.isReduced_ringOfFunctions_iff
      (SmoothnessExample.rootsOfUnityGroupCorep K p)).1 hred)

/-- `μ_2` is smooth exactly when `2` is not zero in `K`.  Then its coordinate ring
`K[X] / (X ^ 2 - 1)` is `K × K`: a smooth group need not have a domain for coordinate ring. -/
theorem isSmooth_rootsOfUnityGroup_two_iff : IsSmooth (rootsOfUnityGroup K 2) ↔ (2 : K) ≠ 0 := by
  constructor
  · intro h h2
    have : CharP K 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero h2
    exact not_isSmooth_rootsOfUnityGroup K 2 h
  · intro h2
    exact (isSmooth_iff_of_corepresentableBy K (SmoothnessExample.rootsOfUnityGroupCorep K 2)).2
      ⟨SmoothnessExample.finiteType_adjoinRoot_X_pow_sub_one K 2,
        (isReduced_iff _).1 (SmoothnessExample.isReduced_tensor_adjoinRoot_X_sq_sub_one K h2)⟩

/-- The pairs `(x, y)` of elements of a `K`-algebra `R` with `x ^ 2 = t * y ^ 2`, a subgroup of
`R × R` when `K` has characteristic `2`. -/
def conicPoints [CharP K 2] (t : K) (R : Type u) [CommRing R] [Algebra K R] :
    AddSubgroup (R × R) where
  carrier := {p | p.1 ^ 2 = algebraMap K R t * p.2 ^ 2}
  zero_mem' := (SmoothnessExample.conicPoints K t R).zero_mem'
  add_mem' := (SmoothnessExample.conicPoints K t R).add_mem'
  neg_mem' := (SmoothnessExample.conicPoints K t R).neg_mem'

/-- The group `G_t` of pairs `(x, y)` with `x ^ 2 = t * y ^ 2` under addition, over a field `K`
of characteristic `2`: a subgroup of `𝔾_a × 𝔾_a`, with coordinate ring
`K[x, y] / (x ^ 2 - t * y ^ 2)`. -/
def conicGroup [CharP K 2] (t : K) : CommAlgCat.{u} K ⥤ GrpCat.{u} where
  obj R := GrpCat.of (Multiplicative (conicPoints K t R))
  map φ := GrpCat.ofHom (AddMonoidHom.toMultiplicative
    { toFun := fun p => ⟨(φ.hom p.1.1, φ.hom p.1.2),
        (SmoothnessExample.conicPointsMap K t φ.hom p).2⟩
      map_zero' := Subtype.ext (by simp)
      map_add' := fun p q => Subtype.ext (by simp) })
  map_id _ := rfl
  map_comp _ _ := rfl

instance [CharP K 2] (t : K) : (conicGroup K t ⋙ forget GrpCat).IsCorepresentable :=
  (SmoothnessExample.conicGroupCorep K t).isCorepresentable

/-- The group `G_t` is an algebraic group. -/
theorem isAlgebraicGroup_conicGroup [CharP K 2] (t : K) : IsAlgebraicGroup (conicGroup K t) :=
  (SmoothnessExample.finiteType_ringOfFunctions_iff (SmoothnessExample.conicGroupCorep K t)).2
    (SmoothnessExample.finiteType_adjoinRoot_conicPolynomial K t)

/-- If `t` is not a square in `K`, the coordinate ring of `G_t` has no nilpotent element other
than `0`. -/
theorem isReduced_ringOfFunctions_conicGroup [CharP K 2] (t : K) (ht : ¬ IsSquare t) :
    IsReduced (ringOfFunctions (C := CommAlgCat.{u} K) (conicGroup K t ⋙ forget GrpCat)) :=
  (SmoothnessExample.isReduced_ringOfFunctions_iff (SmoothnessExample.conicGroupCorep K t)).2
    (SmoothnessExample.isReduced_adjoinRoot_conicPolynomial K t ht)

/-- The group `G_t` is never smooth: over an algebraic closure `t` has a square root `s`, and
`x + s * y` is a nilpotent that is not zero.  So smoothness is decided over the closure, not
over `K`. -/
theorem not_isSmooth_conicGroup [CharP K 2] (t : K) : ¬ IsSmooth (conicGroup K t) := fun h =>
  SmoothnessExample.not_isReduced_tensor_adjoinRoot_conicPolynomial K t
    ((isReduced_iff _).2 ((isSmooth_iff_of_corepresentableBy K
      (SmoothnessExample.conicGroupCorep K t)).1 h).2)

/-- An algebraic group with a reduced coordinate ring that is not smooth: over the field
`𝔽_2(X)` of rational functions, the group of pairs `(x, y)` with `x ^ 2 = X * y ^ 2`. -/
theorem isReduced_and_not_isSmooth_conicGroup_ratFunc :
    IsAlgebraicGroup (conicGroup (RatFunc (ZMod 2))
        (algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)) Polynomial.X)) ∧
      IsReduced (ringOfFunctions (C := CommAlgCat.{0} (RatFunc (ZMod 2)))
        (conicGroup (RatFunc (ZMod 2))
          (algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)) Polynomial.X) ⋙ forget GrpCat)) ∧
      ¬ IsSmooth (conicGroup (RatFunc (ZMod 2))
        (algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)) Polynomial.X)) :=
  ⟨isAlgebraicGroup_conicGroup _ _,
    isReduced_ringOfFunctions_conicGroup _ _ (SmoothnessExample.not_isSquare_ratFunc_X _),
    not_isSmooth_conicGroup _ _⟩

/-- The group of sequences `R ↦ (ℕ → R, +)` over `K`, with coordinate ring the polynomial ring
`K[x_0, x_1, …]` in countably many variables. -/
def seqGroup : CommAlgCat.{u} K ⥤ GrpCat.{u} where
  obj R := GrpCat.of (Multiplicative (ℕ → R))
  map φ := GrpCat.ofHom
    (AddMonoidHom.toMultiplicative (φ.hom.toRingHom.toAddMonoidHom.compLeft ℕ))
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (seqGroup K ⋙ forget GrpCat).IsCorepresentable :=
  (SmoothnessExample.seqGroupCorep K).isCorepresentable

/-- The coordinate ring of the group of sequences stays reduced over an algebraic closure. -/
theorem isGeometricallyReduced_ringOfFunctions_seqGroup :
    Algebra.IsGeometricallyReduced K
      (ringOfFunctions (C := CommAlgCat.{u} K) (seqGroup K ⋙ forget GrpCat)) :=
  (SmoothnessExample.isGeometricallyReduced_ringOfFunctions_iff
    (SmoothnessExample.seqGroupCorep K)).2 (SmoothnessExample.isReduced_tensor_mvPolynomial_nat K)

/-- Outside the source's setting of algebraic groups: the group of sequences is not an algebraic
group, and it is not smooth, although its coordinate ring stays reduced over the closure. -/
theorem not_isSmooth_seqGroup : ¬ IsSmooth (seqGroup K) := fun h =>
  SmoothnessExample.not_finiteType_mvPolynomial_nat K
    ((isSmooth_iff_of_corepresentableBy K (SmoothnessExample.seqGroupCorep K)).1 h).1

/-- `𝔾_a = Spec ℚ[X]` is smooth, although `ℚ[X]` is not a finite `ℚ`-module: the coordinate ring
of a smooth group is finitely generated as an algebra, not as a module. -/
theorem isSmooth_additive_rat
    [(({ obj := fun R => GrpCat.of (Multiplicative R)
         map := fun φ => GrpCat.ofHom
           (AddMonoidHom.toMultiplicative φ.hom.toRingHom.toAddMonoidHom)
         map_id := fun _ => rfl
         map_comp := fun _ _ => rfl } : CommAlgCat.{0} ℚ ⥤ GrpCat.{0}) ⋙
      forget GrpCat).IsCorepresentable] :
    IsSmooth
      ({ obj := fun R => GrpCat.of (Multiplicative R)
         map := fun φ => GrpCat.ofHom
           (AddMonoidHom.toMultiplicative φ.hom.toRingHom.toAddMonoidHom)
         map_id := fun _ => rfl
         map_comp := fun _ _ => rfl } : CommAlgCat.{0} ℚ ⥤ GrpCat.{0}) :=
  isSmooth_additiveGroup ℚ

end SmoothGroup

end AlgebraicGeometry.AffineGroupScheme.Example

/-! ### Closed embeddings: any coordinate rings, `μ_n` in `𝔾_m`, and maps that are not embeddings -/

namespace AlgebraicGeometry.AffineGroupScheme.ClosedEmbeddingExample

open CategoryTheory AlgebraicGeometry.FunctorOfPoints Polynomial

section Transport

variable {k : Type u} [CommRing k] {H G : CommAlgCat.{u} k ⥤ GrpCat.{u}}
  [(H ⋙ forget GrpCat).IsCorepresentable] [(G ⋙ forget GrpCat).IsCorepresentable]
  {A B : CommAlgCat.{u} k}

/-- If `A` corepresents `H` and `B` corepresents `G`, the algebra map `B → A` that corresponds
to the image in `G(A)` of the universal point of `H` is the comorphism `O(G) → O(H)`, read
through the isomorphisms of `A` and `B` with the chosen coordinate rings. -/
theorem comorphism_comp_isoCoreprX (eH : (H ⋙ forget GrpCat).CorepresentableBy A)
    (eG : (G ⋙ forget GrpCat).CorepresentableBy B) (f : H ⟶ G) :
    eG.homEquiv.symm ((f.app A).hom (eH.homEquiv (𝟙 A))) ≫ eH.isoCoreprX.hom =
      eG.isoCoreprX.hom ≫ comorphism (Functor.whiskerRight f (forget GrpCat)) := by
  apply eG.homEquiv.injective
  rw [eG.homEquiv_comp, Equiv.apply_symm_apply, eG.homEquiv_comp]
  have h1 : eH.homEquiv eH.isoCoreprX.hom = (H ⋙ forget GrpCat).coreprx :=
    eH.homEquiv.apply_symm_apply _
  have h2 : eG.homEquiv eG.isoCoreprX.hom = (G ⋙ forget GrpCat).coreprx :=
    eG.homEquiv.apply_symm_apply _
  rw [h2]
  have h3 : (G ⋙ forget GrpCat).map (comorphism (Functor.whiskerRight f (forget GrpCat)))
      (G ⋙ forget GrpCat).coreprx =
        (f.app _).hom (H ⋙ forget GrpCat).coreprx := by
    rw [Functor.coreprx, ← Functor.CorepresentableBy.homEquiv_comp, Category.id_comp, comorphism,
      Equiv.apply_symm_apply]
    rfl
  rw [h3, ← h1, eH.homEquiv_eq eH.isoCoreprX.hom]
  exact (NatTrans.naturality_apply (Functor.whiskerRight f (forget GrpCat)) _ _).symm

/-- The definition in the words of the source, for any coordinate rings: if the `k`-algebra `A`
corepresents `H` and `B` corepresents `G`, then `f : H → G` is a closed embedding exactly when
the algebra map `f* : B → A` is surjective.  The algebras that `ringOfFunctions` chooses play
no role. -/
theorem isClosedEmbedding_iff_of_corepresentableBy
    (eH : (H ⋙ forget GrpCat).CorepresentableBy A)
    (eG : (G ⋙ forget GrpCat).CorepresentableBy B) (f : H ⟶ G) :
    IsClosedEmbedding f ↔
      Function.Surjective (eG.homEquiv.symm ((f.app A).hom (eH.homEquiv (𝟙 A)))).hom := by
  have h := congrArg (fun g => (g.hom : B → _)) (comorphism_comp_isoCoreprX eH eG f)
  simp only [CommAlgCat.hom_comp, AlgHom.coe_comp] at h
  have hH : Function.Bijective eH.isoCoreprX.hom.hom :=
    (CommAlgCat.algEquivOfIso eH.isoCoreprX).bijective
  have hG : Function.Bijective eG.isoCoreprX.hom.hom :=
    (CommAlgCat.algEquivOfIso eG.isoCoreprX).bijective
  unfold IsClosedEmbedding
  rw [← hG.surjective.of_comp_iff, ← h, Function.Surjective.of_comp_iff' hH]

/-- The concrete form of the source: for a closed embedding `f : H → G`, the coordinate ring of
`H` is the quotient of the coordinate ring of `G` by an ideal, the kernel of the comorphism. -/
theorem nonempty_quotient_ker_algEquiv {f : H ⟶ G} (hf : IsClosedEmbedding f) :
    Nonempty ((ringOfFunctions (C := CommAlgCat.{u} k) (G ⋙ forget GrpCat) ⧸
        RingHom.ker (comorphism (Functor.whiskerRight f (forget GrpCat))).hom) ≃ₐ[k]
      ringOfFunctions (C := CommAlgCat.{u} k) (H ⋙ forget GrpCat)) :=
  ⟨Ideal.quotientKerAlgEquivOfSurjective hf⟩

end Transport

section RootsOfUnity

variable (K : Type u) [Field K] (n : ℕ)

/-- The inclusion `μ_n → 𝔾_m` of the `n`-th roots of unity into the units. -/
def rootsOfUnityHom :
    SmoothnessExample.rootsOfUnityGroup K n ⟶ PointsExample.unitsGroup K where
  app R := GrpCat.ofHom (rootsOfUnity n R).subtype
  naturality _ _ _ := rfl

/-- On points, the inclusion `μ_n → 𝔾_m` sends a root of unity to itself. -/
theorem rootsOfUnityHom_app (R : CommAlgCat.{u} K) (ζ : rootsOfUnity n R) :
    ((rootsOfUnityHom K n).app R).hom ζ = (ζ : Rˣ) :=
  rfl

/-- `μ_n ⊂ 𝔾_m` is a closed embedding: its comorphism `K[T, T⁻¹] → K[X] / (X ^ n - 1)` sends
`T` to the class of `X`, and every class is a polynomial in that class. -/
theorem isClosedEmbedding_rootsOfUnityHom [NeZero n] :
    IsClosedEmbedding (rootsOfUnityHom K n) := by
  rw [isClosedEmbedding_iff_of_corepresentableBy (SmoothnessExample.rootsOfUnityGroupCorep K n)
    (PointsExample.unitsGroupCorep K)]
  intro y
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective y
  refine ⟨Polynomial.toLaurent p, ?_⟩
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | monomial m a =>
    rw [Polynomial.toLaurent_C_mul_T, ← LaurentPolynomial.single_eq_C_mul_T]
    change AddMonoidAlgebra.lift K _ ℤ _ (AddMonoidAlgebra.single (m : ℤ) a) = _
    rw [AddMonoidAlgebra.lift_single, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
      AdjoinRoot.mk_C, AdjoinRoot.mk_X, Algebra.smul_def]
    simp only [MonoidHom.comp_apply, Units.coeHom_apply]
    rfl

/-- Over `ℚ`, the inclusion of `μ_2 = {±1}` into `𝔾_m` is a closed embedding. -/
theorem exists_isClosedEmbedding_rootsOfUnity_two :
    ∃ f : SmoothnessExample.rootsOfUnityGroup ℚ 2 ⟶ PointsExample.unitsGroup ℚ,
      (∀ (R : CommAlgCat.{0} ℚ) (ζ : rootsOfUnity 2 R), (f.app R).hom ζ = (ζ : Rˣ)) ∧
        IsClosedEmbedding f :=
  ⟨rootsOfUnityHom ℚ 2, rootsOfUnityHom_app ℚ 2, isClosedEmbedding_rootsOfUnityHom ℚ 2⟩

/-- `μ_n ⊂ 𝔾_m` is a proper subgroup: the comorphism of the inclusion is not injective, since
`μ_2(ℚ) = {±1}` is not all of `ℚˣ`.  So a closed embedding need not be an isomorphism. -/
theorem not_surjective_rootsOfUnityHom_app :
    ¬ Function.Surjective ((rootsOfUnityHom ℚ 2).app (CommAlgCat.of ℚ ℚ)).hom := by
  intro h
  obtain ⟨ζ, hζ⟩ : ∃ ζ : rootsOfUnity 2 ℚ, (ζ : ℚˣ) = Units.mk0 (2 : ℚ) two_ne_zero :=
    h (Units.mk0 (2 : ℚ) two_ne_zero)
  have h2 := congrArg Units.val ((mem_rootsOfUnity 2 _).1 (hζ ▸ ζ.2))
  norm_num at h2

end RootsOfUnity

section NonExamples

/-- `𝔾_a → 1` over `ℚ` is not a closed embedding, with `𝔾_a` corepresented by `ℚ[X]` and the
trivial group by `ℚ`: the map is not injective on `ℚ`-points. -/
theorem not_isClosedEmbedding_additiveGroup_trivialGroup
    (f : Example.additiveGroup ℚ ⟶ Example.trivialGroup ℚ) : ¬ IsClosedEmbedding f := fun hf =>
  zero_ne_one (Multiplicative.ofAdd.injective
    (Example.injective_app_of_isClosedEmbedding ℚ hf (CommAlgCat.of ℚ ℚ)
      (Subsingleton.elim (α := PUnit.{1}) _ _) : Multiplicative.ofAdd (0 : ℚ) = .ofAdd 1))

/-- The `n`-th power map `𝔾_m → 𝔾_m`, `x ↦ x ^ n`. -/
def powHom (k : Type u) [CommRing k] (n : ℕ) :
    PointsExample.unitsGroup k ⟶ PointsExample.unitsGroup k where
  app R := GrpCat.ofHom (powMonoidHom n)
  naturality R S φ := by
    ext x
    exact (map_pow ((PointsExample.unitsGroup k).map φ).hom x n).symm

/-- The squaring map `𝔾_m → 𝔾_m` over `ℚ` is not a closed embedding: `-1` and `1` have the same
square. -/
theorem not_isClosedEmbedding_powHom_two : ¬ IsClosedEmbedding (powHom ℚ 2) := fun hf => by
  have h := Example.injective_app_of_isClosedEmbedding ℚ hf (CommAlgCat.of ℚ ℚ)
    (show ((powHom ℚ 2).app (CommAlgCat.of ℚ ℚ)).hom (-1 : ℚˣ) =
      ((powHom ℚ 2).app (CommAlgCat.of ℚ ℚ)).hom (1 : ℚˣ) from by
        change (-1 : ℚˣ) ^ 2 = (1 : ℚˣ) ^ 2
        rw [neg_one_sq, one_pow])
  have h2 := congrArg Units.val h
  norm_num at h2

/-- A homomorphism of affine group schemes that is injective on the points over every algebra need
not be a closed embedding. An example over `ℤ` is `y ↦ 1 - 4y`, from the group of the solutions of
`2y² = y` to the multiplicative group: its image contains the unit `-1` of `ℤ` over `ℚ` and not
over `ℤ`. -/
theorem exists_injective_app_not_isClosedEmbedding :
    ∃ (H G : CommAlgCat.{0} ℤ ⥤ GrpCat.{0}) (_ : (H ⋙ forget GrpCat).IsCorepresentable)
      (_ : (G ⋙ forget GrpCat).IsCorepresentable) (f : H ⟶ G),
      (∀ R : CommAlgCat.{0} ℤ, Function.Injective (f.app R).hom) ∧ ¬ IsClosedEmbedding f :=
  ⟨_, _, inferInstance, inferInstance, AlgebraicGroup.PuncturedMuTwo.toUnitsHom,
    AlgebraicGroup.PuncturedMuTwo.not_isClosedEmbedding_toUnitsHom⟩

end NonExamples

end AlgebraicGeometry.AffineGroupScheme.ClosedEmbeddingExample

namespace AlgebraicGeometry.AffineGroupScheme.GeneralLinearExample

open CategoryTheory TensorProduct Matrix

variable (k : Type u) [CommRing k] {V : Type u} [AddCommGroup V] [Module k V]

/-- Base change of scalars acts on coordinates in the basis `1 ⊗ b` by the ring map. -/
theorem baseChange_repr_rTensor {n : ℕ} (b : Module.Basis (Fin n) k V) {R S : Type u} [CommRing R]
    [Algebra k R] [CommRing S] [Algebra k S] (φ : R →ₐ[k] S) (y : R ⊗[k] V) (i : Fin n) :
    (b.baseChange S).repr (φ.toLinearMap.rTensor V y) i = φ ((b.baseChange R).repr y i) := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul r v =>
    rw [LinearMap.rTensor_tmul, Module.Basis.baseChange_repr_tmul,
      Module.Basis.baseChange_repr_tmul, AlgHom.toLinearMap_apply, map_smul]
  | add y z hy hz => simp only [map_add, Finsupp.coe_add, Pi.add_apply, hy, hz]

/-- The standard general linear group `GL_n` of Example 2.4: a `k`-algebra `R` goes to the group
of invertible `n × n` matrices with entries in `R`, and a map of `k`-algebras acts on the
entries. -/
def matrixGL (n : ℕ) : CommAlgCat.{u} k ⥤ GrpCat.{u} where
  obj R := GrpCat.of (GL (Fin n) R)
  map φ := GrpCat.ofHom (Matrix.GeneralLinearGroup.map φ.hom.toRingHom)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The matrix of an automorphism of `R ⊗_k V` in the basis `1 ⊗ b`, as an isomorphism of groups
`GL_V(R) ≃ GL_n(R)`. -/
noncomputable def toMatrixGL {n : ℕ} (b : Module.Basis (Fin n) k V) (R : CommAlgCat.{u} k) :
    (Module.generalLinearGroupFunctor k V).obj R ≃* GL (Fin n) R :=
  Units.mapEquiv (LinearMap.toMatrixAlgEquiv (b.baseChange R)).toMulEquiv

/-- The entries of the matrix: column `j` holds the coordinates of `g (1 ⊗ b j)`. -/
theorem toMatrixGL_apply {n : ℕ} (b : Module.Basis (Fin n) k V) (R : CommAlgCat.{u} k)
    (g : (Module.generalLinearGroupFunctor k V).obj R) (i j : Fin n) :
    (toMatrixGL k b R g : Matrix (Fin n) (Fin n) R) i j =
      (b.baseChange R).repr ((Units.val (α := Module.End R (R ⊗[k] V)) g) (1 ⊗ₜ[k] b j)) i := by
  change LinearMap.toMatrixAlgEquiv (b.baseChange R)
    (Units.val (α := Module.End R (R ⊗[k] V)) g) i j = _
  rw [LinearMap.toMatrixAlgEquiv_apply, Module.Basis.baseChange_apply]

/-- Taking matrices is compatible with every map `φ : R → S` of `k`-algebras: the matrix of the
base change of `g` is the matrix of `g` with `φ` applied to its entries. -/
theorem toMatrixGL_map {n : ℕ} (b : Module.Basis (Fin n) k V) {R S : CommAlgCat.{u} k}
    (φ : R ⟶ S) (g : (Module.generalLinearGroupFunctor k V).obj R) :
    toMatrixGL k b S (((Module.generalLinearGroupFunctor k V).map φ).hom g) =
      Matrix.GeneralLinearGroup.map φ.hom.toRingHom (toMatrixGL k b R g) := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  change LinearMap.toMatrixAlgEquiv (b.baseChange S)
      (Module.End.baseChangeAlgHom φ.hom (Units.val (α := Module.End R (R ⊗[k] V)) g)) i j =
    φ.hom (LinearMap.toMatrixAlgEquiv (b.baseChange R)
      (Units.val (α := Module.End R (R ⊗[k] V)) g) i j)
  rw [LinearMap.toMatrixAlgEquiv_apply, LinearMap.toMatrixAlgEquiv_apply,
    Module.Basis.baseChange_apply, Module.Basis.baseChange_apply,
    ← baseChange_repr_rTensor k b φ.hom]
  simp [Module.End.baseChangeAlgHom]

/-- A basis of `V` with `n` elements induces an isomorphism `GL_V ≅ GL_n` of group functors (the
last sentence of Example 2.5). -/
noncomputable def isoMatrixGL {n : ℕ} (b : Module.Basis (Fin n) k V) :
    Module.generalLinearGroupFunctor k V ≅ matrixGL k n :=
  NatIso.ofComponents (fun R => (toMatrixGL k b R).toGrpIso) <| by
    intro R S φ
    ext g
    exact toMatrixGL_map k b φ g

/-- The homothety `u · id` of `R ⊗_k V`, for a unit `u` of `R`, as a point of `GL_V(R)`. -/
noncomputable def homothety (V : Type u) [AddCommGroup V] [Module k V] (R : CommAlgCat.{u} k) :
    Rˣ →* (Module.generalLinearGroupFunctor k V).obj R :=
  Units.map (algebraMap R (Module.End R (R ⊗[k] V))).toMonoidHom

/-- The homothety by `u` multiplies every vector by `u`. -/
theorem homothety_apply (R : CommAlgCat.{u} k) (u : Rˣ) (x : R ⊗[k] V) :
    (Units.val (α := Module.End R (R ⊗[k] V)) (homothety k V R u)) x = (u : R) • x :=
  rfl

/-- In any basis the matrix of the homothety by `u` is the scalar matrix `u · 1`. -/
theorem toMatrixGL_homothety {n : ℕ} (b : Module.Basis (Fin n) k V) (R : CommAlgCat.{u} k)
    (u : Rˣ) :
    toMatrixGL k b R (homothety k V R u) = Units.map (Matrix.scalar (Fin n)).toMonoidHom u := by
  refine Units.ext ?_
  change LinearMap.toMatrixAlgEquiv (b.baseChange R)
    (algebraMap R (Module.End R (R ⊗[k] V)) (u : R)) = Matrix.scalar (Fin n) (u : R)
  rw [AlgEquiv.commutes]
  rfl

/-- Base change along `φ : R → S` takes the homothety by `u` to the homothety by `φ u`: the
functor is not constant in `R`. -/
theorem map_homothety {n : ℕ} (b : Module.Basis (Fin n) k V) {R S : CommAlgCat.{u} k} (φ : R ⟶ S)
    (u : Rˣ) :
    ((Module.generalLinearGroupFunctor k V).map φ).hom (homothety k V R u) =
      homothety k V S (Units.map φ.hom.toRingHom.toMonoidHom u) := by
  apply (toMatrixGL k b S).injective
  rw [toMatrixGL_map, toMatrixGL_homothety, toMatrixGL_homothety]
  refine Units.ext (Matrix.ext fun i j => ?_)
  by_cases h : i = j <;>
    simp [Matrix.GeneralLinearGroup.map, Matrix.scalar_apply, h]

/-- `GL_1 = 𝔾_m` (Example 2.4): for `V = k` every point of `GL_V(R)` is the homothety by exactly
one unit of `R`. -/
theorem existsUnique_homothety_self (R : CommAlgCat.{u} k)
    (g : (Module.generalLinearGroupFunctor k k).obj R) : ∃! u : Rˣ, homothety k k R u = g := by
  have hinj : ∀ u v : Rˣ, homothety k k R u = homothety k k R v → u = v := by
    intro u v h
    have h1 := congrArg (fun M : GL (Fin 1) R => (M : Matrix (Fin 1) (Fin 1) R) 0 0)
      (congrArg (toMatrixGL k (Module.Basis.singleton (Fin 1) k) R) h)
    simp only [toMatrixGL_homothety] at h1
    exact Units.ext (by simpa using h1)
  have key : homothety k k R (Matrix.GeneralLinearGroup.det
      (toMatrixGL k (Module.Basis.singleton (Fin 1) k) R g)) = g := by
    apply (toMatrixGL k (Module.Basis.singleton (Fin 1) k) R).injective
    rw [toMatrixGL_homothety]
    refine Units.ext (Matrix.ext fun i j => ?_)
    fin_cases i
    fin_cases j
    simp
  exact ⟨_, key, fun v hv => hinj _ _ (hv.trans key.symm)⟩

/-- The coordinate ring `k[X_ij][1 / det]` of `GL_n` (Example 2.4). -/
abbrev MatrixGLRing (n : ℕ) : Type u :=
  Localization.Away (det (mvPolynomialX (Fin n) (Fin n) k))

/-- The universal invertible matrix `(X_ij)`, with entries in `k[X_ij][1 / det]`. -/
noncomputable def universalMatrix (n : ℕ) : GL (Fin n) (MatrixGLRing k n) :=
  Matrix.GeneralLinearGroup.mk''
    ((algebraMap (MvPolynomial (Fin n × Fin n) k) (MatrixGLRing k n)).mapMatrix
      (mvPolynomialX (Fin n) (Fin n) k))
    (by
      rw [← RingHom.map_det]
      exact IsLocalization.Away.algebraMap_isUnit (det (mvPolynomialX (Fin n) (Fin n) k)))

/-- The entries of the universal matrix are the variables. -/
theorem universalMatrix_apply (n : ℕ) (i j : Fin n) :
    (universalMatrix k n : Matrix (Fin n) (Fin n) (MatrixGLRing k n)) i j =
      algebraMap (MvPolynomial (Fin n × Fin n) k) (MatrixGLRing k n) (MvPolynomial.X (i, j)) :=
  rfl

/-- The map of `k`-algebras `k[X_ij][1 / det] → R` with `X_ij ↦ M_ij`, for an invertible matrix
`M` over `R`. -/
noncomputable def evalMatrix {n : ℕ} {R : Type u} [CommRing R] [Algebra k R] (M : GL (Fin n) R) :
    MatrixGLRing k n →ₐ[k] R :=
  IsLocalization.Away.liftAlgHom (S := MatrixGLRing k n) (det (mvPolynomialX (Fin n) (Fin n) k))
    (f := MvPolynomial.aeval fun p : Fin n × Fin n => (M : Matrix (Fin n) (Fin n) R) p.1 p.2) <| by
      rw [AlgHom.map_det, mvPolynomialX_mapMatrix_aeval]
      exact (Matrix.isUnit_iff_isUnit_det _).1 (Units.isUnit M)

/-- `evalMatrix M` sends the variable `X_ij` to the entry `M_ij`. -/
theorem evalMatrix_X {n : ℕ} {R : Type u} [CommRing R] [Algebra k R] (M : GL (Fin n) R)
    (i j : Fin n) :
    evalMatrix k M (algebraMap (MvPolynomial (Fin n × Fin n) k) (MatrixGLRing k n)
      (MvPolynomial.X (i, j))) = (M : Matrix (Fin n) (Fin n) R) i j := by
  rw [evalMatrix, IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
  exact MvPolynomial.aeval_X _ _

/-- `GL_n` is affine, with coordinate ring `k[X_ij][1 / det]` (Example 2.4): a map of `k`-algebras
`k[X_ij][1 / det] → R` is the same as an invertible matrix over `R`, the image of the universal
matrix. -/
noncomputable def matrixGLCorep (n : ℕ) :
    (matrixGL k n ⋙ forget GrpCat).CorepresentableBy (CommAlgCat.of k (MatrixGLRing k n)) where
  homEquiv {R} :=
    { toFun := fun φ => Matrix.GeneralLinearGroup.map φ.hom.toRingHom (universalMatrix k n)
      invFun := fun (M : GL (Fin n) R) => CommAlgCat.ofHom (evalMatrix k M)
      left_inv := fun φ => by
        apply CommAlgCat.hom_ext
        apply IsLocalization.algHom_ext (Submonoid.powers (det (mvPolynomialX (Fin n) (Fin n) k)))
        apply MvPolynomial.algHom_ext
        rintro ⟨i, j⟩
        exact evalMatrix_X k _ i j
      right_inv := fun (M : GL (Fin n) R) =>
        Units.ext (Matrix.ext fun i j => evalMatrix_X k M i j) }
  homEquiv_comp g f := rfl

/-- `GL_V` is affine for every free `k`-module `V` of finite rank: a basis identifies it with
`GL_n`, whose coordinate ring is `k[X_ij][1 / det]`. -/
theorem isCorepresentable_generalLinearGroupFunctor (V : Type u) [AddCommGroup V] [Module k V]
    [Module.Free k V] [Module.Finite k V] :
    (Module.generalLinearGroupFunctor k V ⋙ forget GrpCat).IsCorepresentable :=
  ((matrixGLCorep k _).ofIso (Functor.isoWhiskerRight
    (isoMatrixGL k ((Module.Free.chooseBasis k V).reindex (Fintype.equivFin _))).symm
    (forget GrpCat))).isCorepresentable

/-- Over `ℤ` with `V = ℤ`, the group `GL_V(ℤ)` has exactly two points, `± id`. -/
theorem natCard_generalLinearGroupFunctor_int :
    Nat.card ((Module.generalLinearGroupFunctor ℤ ℤ).obj (CommAlgCat.of ℤ ℤ)) = 2 := by
  rw [← Nat.card_congr (Equiv.ofBijective _ ((Function.bijective_iff_existsUnique _).2
    (existsUnique_homothety_self ℤ (CommAlgCat.of ℤ ℤ)))), Nat.card_eq_fintype_card]
  rfl

/-- Multiplication by `2` on `ℤ ⊗ ℤ` is not a point of `GL_V(ℤ)` for `V = ℤ`: it is an
endomorphism without inverse. Over `ℚ` it is the homothety by the unit `2`. -/
theorem not_exists_generalLinearGroupFunctor_int_eq_two_smul :
    ¬ ∃ g : (Module.generalLinearGroupFunctor ℤ ℤ).obj (CommAlgCat.of ℤ ℤ),
      ∀ x : ℤ ⊗[ℤ] ℤ, (Units.val (α := Module.End ℤ (ℤ ⊗[ℤ] ℤ)) g) x = (2 : ℤ) • x := by
  rintro ⟨g, hg⟩
  obtain ⟨u, rfl, -⟩ := existsUnique_homothety_self ℤ (CommAlgCat.of ℤ ℤ) g
  have h : (2 : ℤ) • (1 ⊗ₜ[ℤ] 1 : ℤ ⊗[ℤ] ℤ) = ((u : ℤˣ) : ℤ) • (1 ⊗ₜ[ℤ] 1 : ℤ ⊗[ℤ] ℤ) :=
    (hg (1 ⊗ₜ 1)).symm.trans (homothety_apply ℤ (CommAlgCat.of ℤ ℤ) u (1 ⊗ₜ 1))
  rw [smul_tmul', smul_tmul', smul_eq_mul, smul_eq_mul, mul_one, mul_one] at h
  have h2 : (2 : ℤ) = ((u : ℤˣ) : ℤ) := by simpa using congrArg (TensorProduct.rid ℤ ℤ) h
  have h1 : IsUnit (2 : ℤ) := h2 ▸ (u : ℤˣ).isUnit
  exact absurd (Int.isUnit_iff.1 h1) (by decide)

/-- `GL_V` is a linear group for every free `k`-module `V` of finite rank, by its standard
representation on `V`. -/
theorem isLinear_generalLinearGroupFunctor_of_free_of_finite (V : Type u) [AddCommGroup V]
    [Module k V] [Module.Free k V] [Module.Finite k V] :
    @IsLinear k _ (Module.generalLinearGroupFunctor k V)
      (isCorepresentable_generalLinearGroupFunctor k V) := by
  have := isCorepresentable_generalLinearGroupFunctor k V
  exact Example.isLinear_generalLinearGroupFunctor k V


/-- `GL_V` is not commutative in rank two: over `ℚ` the automorphisms of `ℚ²` with the matrices
`(1 1; 0 1)` and `(1 0; 1 1)` do not commute. -/
theorem exists_mul_ne_mul_generalLinearGroupFunctor_two :
    ∃ g h : (Module.generalLinearGroupFunctor ℚ (Fin 2 → ℚ)).obj (CommAlgCat.of ℚ ℚ),
      g * h ≠ h * g := by
  let e := toMatrixGL ℚ (Pi.basisFun ℚ (Fin 2)) (CommAlgCat.of ℚ ℚ)
  let A : GL (Fin 2) ℚ := ⟨!![1, 1; 0, 1], !![1, -1; 0, 1],
    by simp [Matrix.one_fin_two], by simp [Matrix.one_fin_two]⟩
  let B : GL (Fin 2) ℚ := ⟨!![1, 0; 1, 1], !![1, 0; -1, 1],
    by simp [Matrix.one_fin_two], by simp [Matrix.one_fin_two]⟩
  refine ⟨e.symm A, e.symm B, fun h => ?_⟩
  have h1 : A * B = B * A := by
    have h0 : e (e.symm A * e.symm B) = e (e.symm B * e.symm A) := congrArg e h
    rwa [map_mul, map_mul, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply] at h0
  have h2 := congrArg (fun U : GL (Fin 2) ℚ => (U : Matrix (Fin 2) (Fin 2) ℚ) 0 0) h1
  simp [A, B] at h2

/-- The definition outside the free case: for the `ℤ`-module `V = ℤ/3` the group `GL_V(ℤ)` is
not trivial, since `-1` is an automorphism of `ℤ/3` other than the identity.  (The dual of `ℤ/3`
is zero, so this tells `GL_V` from the automorphisms of the covectors.) -/
theorem nontrivial_generalLinearGroupFunctor_zmod_three :
    Nontrivial ((Module.generalLinearGroupFunctor ℤ (ZMod 3)).obj (CommAlgCat.of ℤ ℤ)) := by
  refine ⟨⟨homothety ℤ (ZMod 3) (CommAlgCat.of ℤ ℤ) (-1), 1, fun h => ?_⟩⟩
  have h1 : ((-1 : ℤˣ) : ℤ) • ((1 : ℤ) ⊗ₜ[ℤ] (1 : ZMod 3)) = (1 : ℤ) ⊗ₜ[ℤ] (1 : ZMod 3) :=
    congrArg (fun g => (Units.val (α := Module.End ℤ (ℤ ⊗[ℤ] ZMod 3)) g)
      ((1 : ℤ) ⊗ₜ[ℤ] (1 : ZMod 3))) h
  have h2 : (-1 : ZMod 3) = 1 := by
    simpa using congrArg (TensorProduct.lid ℤ (ZMod 3)) h1
  exact absurd h2 (by decide)

/-- For every module `V`, base change sends the extension of scalars to `R` of an automorphism
of `V` to its extension of scalars to `S`. -/
theorem map_baseChange_units {R S : CommAlgCat.{u} k} (φ : R ⟶ S) (f : (Module.End k V)ˣ) :
    ((Module.generalLinearGroupFunctor k V).map φ).hom
        (Units.map (Module.End.baseChangeHom k R V).toMonoidHom f) =
      Units.map (Module.End.baseChangeHom k S V).toMonoidHom f := by
  refine Units.ext (LinearMap.ext fun x => ?_)
  change Module.End.baseChangeAlgHom φ.hom ((f : Module.End k V).baseChange R) x =
    (f : Module.End k V).baseChange S x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul s v => simp [Module.End.baseChangeAlgHom, smul_tmul']
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- For every module `V`, the map of endomorphisms along `φ : R → S` is extension of scalars:
the square with the map `R ⊗ V → S ⊗ V` induced by `φ` commutes, and it determines the image. -/
theorem baseChangeAlgHom_eq_iff {R S : CommAlgCat.{u} k} (φ : R ⟶ S)
    (f : Module.End R (R ⊗[k] V)) (g : Module.End S (S ⊗[k] V)) :
    g = Module.End.baseChangeAlgHom φ.hom f ↔
      ∀ x, g (φ.hom.toLinearMap.rTensor V x) = φ.hom.toLinearMap.rTensor V (f x) := by
  have hsmul : ∀ (r : R) (y : R ⊗[k] V),
      φ.hom.toLinearMap.rTensor V (r • y) = φ.hom r • φ.hom.toLinearMap.rTensor V y := by
    intro r y
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul a w => simp [smul_tmul']
    | add y z hy hz => rw [smul_add, map_add, map_add, hy, hz, smul_add]
  constructor
  · rintro rfl x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul r v =>
      have e : (r ⊗ₜ[k] v : R ⊗[k] V) = r • (1 ⊗ₜ v) := by rw [smul_tmul', smul_eq_mul, mul_one]
      rw [e, hsmul, map_smul f, map_smul, hsmul]
      simp [Module.End.baseChangeAlgHom]
    | add x y hx hy => simp only [map_add, hx, hy]
  · intro h
    refine LinearMap.ext fun x => ?_
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul s v =>
      have e : (s ⊗ₜ[k] v : S ⊗[k] V) = s • φ.hom.toLinearMap.rTensor V (1 ⊗ₜ v) := by
        simp [smul_tmul']
      conv_lhs => rw [e, map_smul, h]
      simp [Module.End.baseChangeAlgHom]
    | add x y hx hy => rw [map_add, map_add, hx, hy]

end AlgebraicGeometry.AffineGroupScheme.GeneralLinearExample

/-! ### Connected groups: the idempotent test, examples, and groups that are not connected -/

namespace AlgebraicGeometry.AffineGroupScheme.ConnectedGroupExample

open AlgebraicGeometry.AffineGroupScheme.Example Polynomial

section Criterion

variable {k : Type u} [CommRing k] {G : CommAlgCat.{u} k ⥤ GrpCat.{u}}
  [(G ⋙ forget GrpCat).IsCorepresentable] {A : CommAlgCat.{u} k}

/-- The algebra that `ringOfFunctions` chooses plays no role: if the `k`-algebra `A`
corepresents `G`, then `G` is connected exactly when `Spec A` is a connected space. -/
theorem isConnected_iff_of_corepresentableBy (e : (G ⋙ forget GrpCat).CorepresentableBy A) :
    IsConnected G ↔ ConnectedSpace (PrimeSpectrum A) :=
  (ConnectedExample.spectrumHomeomorph e).connectedSpace_iff.symm

/-- The test of the source, for any coordinate ring: if the `k`-algebra `A` corepresents `G`, then
`G` is connected exactly when `A` is not the zero ring and `0` and `1` are its only idempotents.
Catalogue: nt-def-connected-group-scheme. -/
theorem isConnected_iff_isIdempotentElem (e : (G ⋙ forget GrpCat).CorepresentableBy A) :
    IsConnected G ↔ Nontrivial A ∧ ∀ a : A, IsIdempotentElem a → a = 0 ∨ a = 1 :=
  (isConnected_iff_of_corepresentableBy e).trans
    (ConnectedExample.connectedSpace_primeSpectrum_iff A)

/-- Over a field, and more generally over any nonzero ring, connectedness is exactly the condition
that `0` and `1` are the only idempotents: the unit section makes the coordinate ring nonzero. -/
theorem isConnected_iff_idempotents_of_nontrivial [Nontrivial k]
    (e : (G ⋙ forget GrpCat).CorepresentableBy A) :
    IsConnected G ↔ ∀ a : A, a * a = a → a = 0 ∨ a = 1 :=
  (isConnected_iff_isIdempotentElem e).trans
    (and_iff_right ((e.homEquiv.symm (1 : G.obj (CommAlgCat.of k k))).hom.toRingHom.domain_nontrivial))

end Criterion

section Examples

/-- The additive group over a domain is connected: its coordinate ring `k[X]` is a domain. -/
theorem isConnected_additiveGroup (k : Type u) [CommRing k] [IsDomain k] :
    IsConnected (additiveGroup k) :=
  (isConnected_iff_of_corepresentableBy (additiveGroupCorep k)).2
    (inferInstanceAs (ConnectedSpace (PrimeSpectrum k[X])))

/-- The trivial group over `k` is connected exactly when `k` is not zero and has no idempotent
other than `0` and `1`, that is when `Spec k` is connected. -/
theorem isConnected_trivialGroup_iff (k : Type u) [CommRing k] :
    IsConnected (trivialGroup k) ↔
      Nontrivial k ∧ ∀ a : k, IsIdempotentElem a → a = 0 ∨ a = 1 :=
  isConnected_iff_isIdempotentElem (trivialGroupCorep k)

/-- Over the product ring `ℚ × ℚ` the trivial group is two points: it is not empty and it is
not connected.
Catalogue: nt-def-connected-group-scheme. -/
theorem not_isConnected_const_punit_over_prod
    [((Functor.const (CommAlgCat.{0} (ℚ × ℚ))).obj (GrpCat.of PUnit.{1}) ⋙
      forget GrpCat).IsCorepresentable] :
    ¬ IsConnected ((Functor.const (CommAlgCat.{0} (ℚ × ℚ))).obj (GrpCat.of PUnit.{1})) :=
  fun h => by
    rcases ((isConnected_iff_isIdempotentElem (ConnectedExample.pointCorep (ℚ × ℚ))).1 h).2
      (1, 0) (by simp [IsIdempotentElem]) with h0 | h1
    · simp [Prod.ext_iff] at h0
    · simp [Prod.ext_iff] at h1

/-- Over the ring of the pairs of integers of the same parity the trivial group is connected:
the pairs `(1, 0)` and `(0, 1)` are not in this ring.
Catalogue: nt-def-connected-group-scheme. -/
theorem isConnected_const_punit_over_parityPairs
    [((Functor.const (CommAlgCat.{0} ConnectedExample.ParityPairs)).obj (GrpCat.of PUnit.{1}) ⋙
      forget GrpCat).IsCorepresentable] :
    IsConnected
      ((Functor.const (CommAlgCat.{0} ConnectedExample.ParityPairs)).obj (GrpCat.of PUnit.{1})) :=
  (isConnected_iff_of_corepresentableBy
    (ConnectedExample.pointCorep ConnectedExample.ParityPairs)).2
    ConnectedExample.connectedSpace_primeSpectrum_parityPairs

/-- A connected group need not have an irreducible spectrum when `k` is not a field: over the
ring of the pairs of integers of the same parity, the spectrum of the coordinate ring of the
trivial group is two copies of `Spec ℤ` that meet at the prime `2`. -/
theorem not_irreducibleSpace_ringOfFunctions_const_punit_over_parityPairs
    [((Functor.const (CommAlgCat.{0} ConnectedExample.ParityPairs)).obj (GrpCat.of PUnit.{1}) ⋙
      forget GrpCat).IsCorepresentable] :
    ¬ IrreducibleSpace (PrimeSpectrum
      (ringOfFunctions (C := CommAlgCat.{0} ConnectedExample.ParityPairs)
        ((Functor.const (CommAlgCat.{0} ConnectedExample.ParityPairs)).obj (GrpCat.of PUnit.{1}) ⋙
          forget GrpCat))) := fun h =>
  ConnectedExample.not_irreducibleSpace_primeSpectrum_parityPairs
    ((ConnectedExample.spectrumHomeomorph
      (ConnectedExample.pointCorep ConnectedExample.ParityPairs)).irreducibleSpace_iff.2 h)

variable (K : Type u) [Field K]

/-- The multiplicative group over a field is connected: its coordinate ring `K[T, T⁻¹]` is a
domain. -/
theorem isConnected_multiplicativeGroup : IsConnected (SmoothGroup.multiplicativeGroup K) :=
  (isConnected_iff_of_corepresentableBy (PointsExample.unitsGroupCorep K)).2
    (inferInstanceAs (ConnectedSpace (PrimeSpectrum (LaurentPolynomial K))))

/-- Where `2` is invertible, `μ_2` is not connected: `(1 + x) / 2` is an idempotent of
`K[X] / (X ^ 2 - 1)` other than `0` and `1`. -/
theorem not_isConnected_rootsOfUnityGroup_two (h2 : (2 : K) ≠ 0) :
    ¬ IsConnected (SmoothGroup.rootsOfUnityGroup K 2) := fun h => by
  have hr : AdjoinRoot.root (X ^ 2 - C 1 : K[X]) ^ 2 = 1 :=
    SmoothnessExample.root_pow_eq_one K 2
  have hc : 2 * AdjoinRoot.of (X ^ 2 - C 1 : K[X]) 2⁻¹ = 1 := by
    rw [← map_ofNat (AdjoinRoot.of (X ^ 2 - C 1 : K[X])) 2, ← map_mul, mul_inv_cancel₀ h2]
    exact map_one _
  have hidem : IsIdempotentElem
      (AdjoinRoot.of (X ^ 2 - C 1 : K[X]) 2⁻¹ * (1 + AdjoinRoot.root (X ^ 2 - C 1 : K[X]))) := by
    unfold IsIdempotentElem
    linear_combination (AdjoinRoot.of (X ^ 2 - C 1 : K[X]) 2⁻¹ ^ 2) * hr +
      (AdjoinRoot.of (X ^ 2 - C 1 : K[X]) 2⁻¹ *
        (1 + AdjoinRoot.root (X ^ 2 - C 1 : K[X]))) * hc
  have hp : eval₂ (RingHom.id K) (1 : K) (X ^ 2 - C 1 : K[X]) = 0 := by simp
  have hm : eval₂ (RingHom.id K) (-1 : K) (X ^ 2 - C 1 : K[X]) = 0 := by simp
  rcases ((isConnected_iff_isIdempotentElem
    (SmoothnessExample.rootsOfUnityGroupCorep K 2)).1 h).2 _ hidem with h0 | h1
  · have h3 := congrArg (AdjoinRoot.lift (RingHom.id K) 1 hp) h0
    simp only [map_mul, map_add, map_one, AdjoinRoot.lift_root, AdjoinRoot.lift_of, map_zero,
      RingHom.id_apply, one_add_one_eq_two, inv_mul_cancel₀ h2] at h3
    exact one_ne_zero h3
  · have h3 := congrArg (AdjoinRoot.lift (RingHom.id K) (-1) hm) h1
    simp only [map_mul, map_add, map_one, AdjoinRoot.lift_root, AdjoinRoot.lift_of,
      add_neg_cancel, mul_zero] at h3
    exact zero_ne_one h3

/-- In characteristic `2` the group `μ_2` is connected: its coordinate ring is
`K[X] / (X - 1) ^ 2`, in which every idempotent is `0` or `1`. -/
theorem isConnected_rootsOfUnityGroup_two [CharP K 2] :
    IsConnected (SmoothGroup.rootsOfUnityGroup K 2) := by
  have hp : eval₂ (RingHom.id K) (1 : K) (X ^ 2 - C 1 : K[X]) = 0 := by simp
  have hnil : ∀ a : AdjoinRoot (X ^ 2 - C 1 : K[X]),
      AdjoinRoot.lift (RingHom.id K) 1 hp a = 0 → IsNilpotent a := by
    intro a ha
    obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective a
    rw [AdjoinRoot.lift_mk, eval₂_id] at ha
    obtain ⟨g, rfl⟩ := dvd_iff_isRoot.2 ha
    refine ⟨2, ?_⟩
    rw [← map_pow, AdjoinRoot.mk_eq_zero]
    refine ⟨g ^ 2, ?_⟩
    rw [mul_pow]
    congr 1
    have h2 : (2 : K[X]) = 0 := CharTwo.two_eq_zero
    rw [C_1]
    linear_combination (1 - X) * h2
  refine (isConnected_iff_isIdempotentElem (SmoothnessExample.rootsOfUnityGroupCorep K 2)).2
    ⟨(AdjoinRoot.lift (RingHom.id K) 1 hp).domain_nontrivial, fun a ha => ?_⟩
  rcases IsIdempotentElem.iff_eq_zero_or_one.1 (ha.map (AdjoinRoot.lift (RingHom.id K) 1 hp))
    with h0 | h1
  · exact Or.inl (ha.eq_zero_of_isNilpotent (hnil a h0))
  · refine Or.inr (sub_eq_zero.1 (ha.one_sub.eq_zero_of_isNilpotent (hnil _ ?_))).symm
    rw [map_sub, map_one, h1, sub_self]

/-- `μ_2` is connected exactly in characteristic `2`: connectedness is not invariant under a
change of the base field's characteristic, and a smooth group (`μ_2` with `2 ≠ 0`) need not be
connected.
Catalogue: nt-def-connected-group-scheme. -/
theorem isConnected_rootsOfUnityGroup_two_iff :
    IsConnected (SmoothGroup.rootsOfUnityGroup K 2) ↔ (2 : K) = 0 :=
  ⟨fun h => by_contra fun h2 => not_isConnected_rootsOfUnityGroup_two K h2 h, fun h2 =>
    haveI : CharP K 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero h2
    isConnected_rootsOfUnityGroup_two K⟩

end Examples

end AlgebraicGeometry.AffineGroupScheme.ConnectedGroupExample

/-! ### Faithful representations on free modules of finite rank -/

namespace AlgebraicGeometry.AffineGroupScheme.Example

open LaurentPolynomial Module.GeneralLinearBasis AlgebraicGeometry.AffineGroupScheme.PointsExample

/-- Link. On a free module `V` of finite rank, for which `GL_V` is affine,
`Representation.IsFaithful` is the notion `IsFaithfulRepresentation`.
Catalogue: nt-def-representation-of-an-affine-group-scheme. -/
theorem isFaithful_iff_isFaithfulRepresentation {k : Type u} [CommRing k]
    {G : CommAlgCat.{u} k ⥤ GrpCat.{u}} [(G ⋙ forget GrpCat).IsCorepresentable] {V : Type u}
    [AddCommGroup V] [Module k V] [Module.Free k V] [Module.Finite k V]
    (ρ : Representation G V) : ρ.IsFaithful ↔ IsFaithfulRepresentation ρ :=
  Iff.rfl

/-- A faithful representation is injective on the points over every algebra.
Catalogue: nt-def-representation-of-an-affine-group-scheme. -/
theorem injective_app_of_isFaithful {k : Type u} [CommRing k]
    {G : CommAlgCat.{u} k ⥤ GrpCat.{u}} [(G ⋙ forget GrpCat).IsCorepresentable] {V : Type u}
    [AddCommGroup V] [Module k V]
    [(Module.generalLinearGroupFunctor k V ⋙ forget GrpCat).IsCorepresentable]
    {ρ : Representation G V} (h : ρ.IsFaithful) (R : CommAlgCat.{u} k) :
    Function.Injective (ρ.app R).hom :=
  injective_app_of_isClosedEmbedding k h R

/-- Example. Over every commutative ring `k` the multiplicative group has a faithful
representation on the free module `k` of rank one: the one in which a unit `u` of a `k`-algebra
`R` multiplies every vector of `R ⊗ k` by `u`. On coordinate rings it sends the entries of the
generic `1 × 1` matrix and of its inverse to `T` and `T⁻¹`, which generate `k[T, T⁻¹]`.
Catalogue: nt-def-representation-of-an-affine-group-scheme. -/
theorem exists_isFaithful_unitsGroup (k : Type) [CommRing k] :
    ∃ ρ : Representation (unitsGroup k) k, ρ.IsFaithful ∧
      ∀ (R : CommAlgCat.{0} k) (u : Rˣ) (x : R ⊗[k] k),
        (Units.val (α := Module.End R (R ⊗[k] k)) ((ρ.app R).hom u)) x = (u : R) • x := by
  refine ⟨weightHom k k 1, ?_, fun R u x => by rw [weightHom_app_apply, pow_one]⟩
  refine (ClosedEmbeddingExample.isClosedEmbedding_iff_of_corepresentableBy (unitsGroupCorep k)
    (corep (Module.Basis.singleton (Fin 1) k)) (weightHom k k 1)).mpr ?_
  have hA : (unitsGroupCorep k).homEquiv (𝟙 (CommAlgCat.of k k[T;T⁻¹])) = laurentUnit k :=
    Units.ext rfl
  have hB : ((weightHom k k 1).app (CommAlgCat.of k k[T;T⁻¹])).hom (laurentUnit k) =
      homothety k k[T;T⁻¹] (laurentUnit k) :=
    congrArg (homothety k k[T;T⁻¹]) (pow_one (laurentUnit k))
  have hC : (corep (Module.Basis.singleton (Fin 1) k)).homEquiv.symm
      (homothety k k[T;T⁻¹] (laurentUnit k)) =
      CommAlgCat.ofHom ((points k 1 k[T;T⁻¹]).symm
        (matEquiv (Module.Basis.singleton (Fin 1) k) k[T;T⁻¹]
          (homothety k k[T;T⁻¹] (laurentUnit k)))) := rfl
  rw [hA, hB, hC, CommAlgCat.hom_ofHom]
  have hT : ∀ c : Bool, (points k 1 k[T;T⁻¹]).symm
      (matEquiv (Module.Basis.singleton (Fin 1) k) k[T;T⁻¹]
        (homothety k k[T;T⁻¹] (laurentUnit k)))
      (Ideal.Quotient.mk _ (MvPolynomial.X (c, 0, 0))) = if c then T (-1) else T 1 := by
    intro c
    cases c
    · exact (points_symm_matEquiv_homothety_false _ _ _ 0 0).trans (by simp [laurentUnit])
    · exact (points_symm_matEquiv_homothety_true _ _ _ 0 0).trans (by simp [laurentUnit])
  intro p
  rw [← AlgHom.mem_range]
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => exact add_mem hp hq
  | C_mul_T m a =>
    rw [C_eq_algebraMap]
    refine mul_mem (Subalgebra.algebraMap_mem _ a) ?_
    obtain ⟨d, rfl | rfl⟩ := m.eq_nat_or_neg
    · rw [← mul_one (d : ℤ), ← T_pow]
      exact pow_mem ((AlgHom.mem_range _).mpr ⟨_, hT false⟩) d
    · rw [← mul_neg_one, ← T_pow]
      exact pow_mem ((AlgHom.mem_range _).mpr ⟨_, hT true⟩) d

/-- Non-example of rank one. The multiplicative group over `ℚ` has a representation on `ℚ` in
which a unit `u` multiplies every vector by `u ^ 2`, and no such representation is faithful: `-1`
acts as the identity.
Catalogue: nt-def-representation-of-an-affine-group-scheme. -/
theorem not_isFaithful_unitsGroup_sq :
    (∃ ρ : Representation (unitsGroup ℚ) ℚ, ∀ (R : CommAlgCat.{0} ℚ) (u : Rˣ) (x : R ⊗[ℚ] ℚ),
        (Units.val (α := Module.End R (R ⊗[ℚ] ℚ)) ((ρ.app R).hom u)) x = (u : R) ^ 2 • x) ∧
      ∀ ρ : Representation (unitsGroup ℚ) ℚ,
        (∀ (R : CommAlgCat.{0} ℚ) (u : Rˣ) (x : R ⊗[ℚ] ℚ),
          (Units.val (α := Module.End R (R ⊗[ℚ] ℚ)) ((ρ.app R).hom u)) x = (u : R) ^ 2 • x) →
        ¬ ρ.IsFaithful := by
  refine ⟨⟨weightHom ℚ ℚ 2, fun R u x => weightHom_app_apply 2 R u x⟩, fun ρ h hρ => ?_⟩
  have h2 : (-1 : ℚˣ) = 1 := injective_app_of_isFaithful hρ (CommAlgCat.of ℚ ℚ)
    (Units.ext (LinearMap.ext fun x => by
      rw [h, h]
      norm_num))
  exact absurd (congrArg Units.val h2) (by norm_num)

/-- Non-example. A representation of the multiplicative group over `ℚ` on `ℚ` in which every
unit acts as the identity is not faithful.
Catalogue: nt-def-representation-of-an-affine-group-scheme. -/
theorem not_isFaithful_unitsGroup_trivial (ρ : Representation (unitsGroup ℚ) ℚ)
    (h : ∀ (R : CommAlgCat.{0} ℚ) (u : Rˣ) (x : R ⊗[ℚ] ℚ),
      (Units.val (α := Module.End R (R ⊗[ℚ] ℚ)) ((ρ.app R).hom u)) x = x) :
    ¬ ρ.IsFaithful := fun hρ => by
  have h2 : (Units.mk0 (2 : ℚ) two_ne_zero : ℚˣ) = 1 :=
    injective_app_of_isFaithful hρ (CommAlgCat.of ℚ ℚ)
      (Units.ext (LinearMap.ext fun x => by rw [h, h]))
  exact absurd (congrArg Units.val h2) (by norm_num)

/-- Non-example. A representation on `ℤ` that is injective on the points over every ring need not
be faithful: the group of the solutions of `2y² = y` acts on `ℤ` through the units `1 - 4y`.
Catalogue: nt-def-representation-of-an-affine-group-scheme. -/
theorem exists_injective_app_not_isFaithful :
    ∃ (G : CommAlgCat.{0} ℤ ⥤ GrpCat.{0}) (_ : (G ⋙ forget GrpCat).IsCorepresentable)
      (_ : (Module.generalLinearGroupFunctor ℤ ℤ ⋙ forget GrpCat).IsCorepresentable)
      (ρ : Representation G ℤ),
      (∀ R : CommAlgCat.{0} ℤ, Function.Injective (ρ.app R).hom) ∧ ¬ ρ.IsFaithful :=
  ⟨_, inferInstance, inferInstance, AlgebraicGroup.PuncturedMuTwo.scalarHom,
    AlgebraicGroup.PuncturedMuTwo.not_isFaithful_scalarHom⟩

/-- Example of rank two. The representation `x ↦ (1 x; 0 1)` of the additive group on the plane
over a field is faithful: on coordinate rings it is the surjection `K[x_ij][1 / det] → K[T]`
that sends the generic matrix to `(1 T; 0 1)`.
Catalogue: nt-def-representation-of-an-affine-group-scheme. -/
theorem isFaithful_rootHom (K : Type) [Field K] :
    Representation.IsFaithful (AlgebraicGroup.Borel.rootHom K) := by
  rw [Representation.IsFaithful, ClosedEmbeddingExample.isClosedEmbedding_iff_of_corepresentableBy
    (AlgebraicGroup.Ga.corep K) (AlgebraicGroup.GL2.corep K),
    AlgebraicGroup.Borel.homEquiv_symm_rootHom]
  exact AlgebraicGroup.Borel.rootComap_surjective K

end AlgebraicGeometry.AffineGroupScheme.Example
