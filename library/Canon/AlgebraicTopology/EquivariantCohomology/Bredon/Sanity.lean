import Canon.AlgebraicTopology.EquivariantCohomology.Bredon
import Mathlib.Algebra.Category.Grp.Adjunctions
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Data.ZMod.Defs
import Mathlib.Topology.Homotopy.TopCat.ZerothHomotopy
import Mathlib.Topology.UnitInterval

section
open CategoryTheory Limits Opposite TensorProduct CategoryTheory.OrbitCategory Simplicial

universe u

namespace BredonSanity

/-- The cyclic group of order two, written multiplicatively. -/
abbrev C₂ : Type := Multiplicative (ZMod 2)

/-- The discrete topology on `C₂`, which acts on itself by left multiplication. -/
local instance c₂Topology : TopologicalSpace C₂ := ⊥

/-- The representable coefficient system `G/H ↦ ℤ[hO(G/H, G/K)]`. -/
noncomputable def representable {G : Type u} [Group G] (K : OrbitCategory G) :
    (OrbitCategory G)ᵒᵖ ⥤ AddCommGrpCat.{u} :=
  yoneda.obj K ⋙ AddCommGrpCat.free

/-- A tensor product over `ℤ` with a trivial left factor is trivial. -/
theorem tensor_subsingleton_left (A B : Type u) [AddCommGroup A] [AddCommGroup B]
    [Subsingleton A] : Subsingleton (A ⊗[ℤ] B) := by
  have h : ∀ z : A ⊗[ℤ] B, z = 0 := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => rfl
    | tmul a b => rw [Subsingleton.elim a 0, TensorProduct.zero_tmul]
    | add x y hx hy => rw [hx, hy, add_zero]
  exact ⟨fun x y => (h x).trans (h y).symm⟩

/-- A map `f` acts on the first factor: `(f ⊗ B)(a ⊗ b) = f a ⊗ b`. -/
theorem curriedTensor_map_app_tmul {A A' : AddCommGrpCat.{u}} (f : A ⟶ A') (B : AddCommGrpCat.{u})
    (a : A) (b : B) : (AddCommGrpCat.curriedTensor.map f).app B (a ⊗ₜ[ℤ] b) = f a ⊗ₜ[ℤ] b := by
  show LinearMap.rTensor B f.hom.toIntLinearMap (a ⊗ₜ[ℤ] b) = _
  simp only [LinearMap.rTensor_tmul, AddMonoidHom.coe_toIntLinearMap]

/-- A map `g` acts on the second factor: `(A ⊗ g)(a ⊗ b) = a ⊗ g b`. -/
theorem curriedTensor_obj_map_tmul (A : AddCommGrpCat.{u}) {B B' : AddCommGrpCat.{u}}
    (g : B ⟶ B') (a : A) (b : B) :
    (AddCommGrpCat.curriedTensor.obj A).map g (a ⊗ₜ[ℤ] b) = a ⊗ₜ[ℤ] g b := by
  show LinearMap.lTensor A g.hom.toIntLinearMap (a ⊗ₜ[ℤ] b) = _
  simp only [LinearMap.lTensor_tmul, AddMonoidHom.coe_toIntLinearMap]

section

variable {G : Type u} [Group G]

/-- The representable coefficient system takes `G/H` to the free abelian group on the `G`-maps
`G/H → G/K`: a coefficient system is contravariant. -/
theorem coefficientSystem_representable_obj (K H : OrbitCategory G) :
    (representable K).obj (op H) = AddCommGrpCat.of (FreeAbelianGroup (H ⟶ K)) :=
  rfl

/-- A `G`-map `φ : G/H' → G/H` acts on the representable coefficient system by precomposition. -/
theorem coefficientSystem_representable_map {H H' K : OrbitCategory G} (φ : H' ⟶ H)
    (f : H ⟶ K) :
    (representable K).map φ.op (FreeAbelianGroup.of f) = FreeAbelianGroup.of (φ ≫ f) := by
  rfl

variable {X : Type u} [TopologicalSpace X] [MulAction G X]

/-- Evaluation at `eH` sends a point of `p^H` (a `G`-map `G/H → p`) to an `H`-fixed point of
`p`. -/
theorem orbitFixedPoints_eval_mem (p : SubMulAction G X) (H : Subgroup G)
    (f : (SubMulAction.orbitFixedPoints.obj p).obj (op (OrbitCategory.of H))) :
    f.1 (QuotientGroup.mk 1) ∈ MulAction.fixedPoints H X ∧ f.1 (QuotientGroup.mk 1) ∈ p := by
  refine ⟨fun h => ?_, f.2.2 _⟩
  have e : (h : G) • (QuotientGroup.mk 1 : G ⧸ H) = QuotientGroup.mk 1 := by
    rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one, QuotientGroup.eq]
    simp only [mul_one, inv_mem_iff, SetLike.coe_mem]
  exact (f.2.1 h _).symm.trans (congrArg f.1 e)

/-- The singular chains of a diagram of spaces, evaluated at `G/H`, are Mathlib's integral
singular chains of the space at `G/H`. -/
theorem singularChains_X_obj (F : (OrbitCategory G)ᵒᵖ ⥤ TopCat.{u}) (k : ℕ)
    (H : (OrbitCategory G)ᵒᵖ) :
    ((singularChains.obj F).X k).obj H = ((((AlgebraicTopology.singularChainComplexFunctor
      AddCommGrpCat.{u}).obj (AddCommGrpCat.of (ULift.{u} ℤ))).obj (F.obj H)).X k) :=
  rfl

/-- The differential of the singular chains of a diagram, at `G/H`, is Mathlib's singular
differential. -/
theorem singularChains_d_app (F : (OrbitCategory G)ᵒᵖ ⥤ TopCat.{u}) (k l : ℕ)
    (H : (OrbitCategory G)ᵒᵖ) :
    ((singularChains.obj F).d k l).app H = ((((AlgebraicTopology.singularChainComplexFunctor
      AddCommGrpCat.{u}).obj (AddCommGrpCat.of (ULift.{u} ℤ))).obj (F.obj H)).d k l) :=
  rfl

/-- Relative chains of a pair `(q, p)` with `p = q` have zero homology. -/
theorem isZero_homology_cokernel_of_le {a b : SubMulAction G X} (h : a ≤ b) (h' : b ≤ a)
    (n : ℕ) : IsZero ((cokernel (singularChains.map
      (SubMulAction.orbitFixedPoints.map (homOfLE h)))).homology n) := by
  have : IsIso (homOfLE h) := ⟨homOfLE h', Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  exact ShortComplex.isZero_homology_of_isZero_X₂ (S := HomologicalComplex.sc _ n)
    ((HomologicalComplex.eval _ _ n).map_isZero (isZero_cokernel_of_epi _))

/-- The pair `(X, X)`: every cellular chain coefficient system `Cₙ(X, X)` vanishes. -/
theorem bredonCellularChains_self_isZero (skel : ℕ →o SubMulAction G X) (n : ℕ) :
    IsZero (((⊤ : SubMulAction G X).bredonCellularChains skel).X n) := by
  cases n with
  | zero => exact isZero_homology_cokernel_of_le _ le_top 0
  | succ k => exact isZero_homology_cokernel_of_le _ (le_top.trans le_sup_right) (k + 1)

/-- In degree zero, `C₀(X, A) = H₀((X⁰ ∪ A)^•, A^•)`. -/
theorem bredonCellularChains_X_zero (A : SubMulAction G X) (skel : ℕ →o SubMulAction G X) :
    (A.bredonCellularChains skel).X 0 = (cokernel (singularChains.map
      (SubMulAction.orbitFixedPoints.map (homOfLE (le_sup_right : A ≤ skel 0 ⊔ A))))).homology 0 :=
  rfl

/-- The coend `C ⊗_{hO} N` is functorial in `C` through `f ⊗ N(G/H)` on the summand at `G/H`. -/
theorem tensorOver_ι_map (N : OrbitCategory G ⥤ AddCommGrpCat.{u})
    {C C' : (OrbitCategory G)ᵒᵖ ⥤ AddCommGrpCat.{u}} (f : C ⟶ C') (j : OrbitCategory G) :
    coend.ι (((Functor.whiskeringRight _ _ _).obj
        (AddCommGrpCat.curriedTensor ⋙ (Functor.whiskeringLeft _ _ _).obj N)).obj C) j ≫
      (tensorOver N).map f =
    (AddCommGrpCat.curriedTensor.map (f.app (op j))).app (N.obj j) ≫
      coend.ι (((Functor.whiskeringRight _ _ _).obj
        (AddCommGrpCat.curriedTensor ⋙ (Functor.whiskeringLeft _ _ _).obj N)).obj C') j :=
  coend.ι_map _ j

/-- `C ⊗_{hO} N` is the coend of `(G/H, G/K) ↦ C(G/H) ⊗ N(G/K)`. -/
theorem tensorOver_obj (N : OrbitCategory G ⥤ AddCommGrpCat.{u})
    (C : (OrbitCategory G)ᵒᵖ ⥤ AddCommGrpCat.{u}) :
    (tensorOver N).obj C = coend (((Functor.whiskeringRight _ _ _).obj
      (AddCommGrpCat.curriedTensor ⋙ (Functor.whiskeringLeft _ _ _).obj N)).obj C) :=
  rfl

/-- The Bredon chain complex in degree `n` is `Cₙ ⊗_{hO} N`. -/
theorem bredonChainComplex_X (C : ChainComplex ((OrbitCategory G)ᵒᵖ ⥤ AddCommGrpCat.{u}) ℕ)
    (N : OrbitCategory G ⥤ AddCommGrpCat.{u}) (n : ℕ) :
    (bredonChainComplex C N).X n = (tensorOver N).obj (C.X n) :=
  rfl

/-- The Bredon chain differential is `d ⊗ N` on each summand of the coend. -/
theorem bredonChainComplex_ι_d (C : ChainComplex ((OrbitCategory G)ᵒᵖ ⥤ AddCommGrpCat.{u}) ℕ)
    (N : OrbitCategory G ⥤ AddCommGrpCat.{u}) (n : ℕ) (j : OrbitCategory G) :
    coend.ι (((Functor.whiskeringRight _ _ _).obj
        (AddCommGrpCat.curriedTensor ⋙ (Functor.whiskeringLeft _ _ _).obj N)).obj
          (C.X (n + 1))) j ≫ (bredonChainComplex C N).d (n + 1) n =
    (AddCommGrpCat.curriedTensor.map ((C.d (n + 1) n).app (op j))).app (N.obj j) ≫
      coend.ι (((Functor.whiskeringRight _ _ _).obj
        (AddCommGrpCat.curriedTensor ⋙ (Functor.whiskeringLeft _ _ _).obj N)).obj (C.X n)) j :=
  tensorOver_ι_map N (C.d (n + 1) n) j

/-- A vanishing chain coefficient system in degree `n` gives vanishing Bredon homology there. -/
theorem bredonChainComplex_isZero_homology
    (C : ChainComplex ((OrbitCategory G)ᵒᵖ ⥤ AddCommGrpCat.{u}) ℕ)
    (N : OrbitCategory G ⥤ AddCommGrpCat.{u}) (n : ℕ) (hC : IsZero (C.X n)) :
    IsZero ((bredonChainComplex C N).homology n) := by
  refine ShortComplex.isZero_homology_of_isZero_X₂ (S := (bredonChainComplex C N).sc n) ?_
  refine (IsZero.iff_id_eq_zero _).2 ?_
  show 𝟙 (coend (((Functor.whiskeringRight _ _ _).obj
    (AddCommGrpCat.curriedTensor ⋙ (Functor.whiskeringLeft _ _ _).obj N)).obj (C.X n))) = 0
  refine coend.hom_ext fun j => ?_
  have := AddCommGrpCat.subsingleton_of_isZero (hC.obj (op j))
  have := tensor_subsingleton_left ((C.X n).obj (op j)) (N.obj j)
  exact (AddCommGrpCat.isZero_of_subsingleton
    (AddCommGrpCat.of (TensorProduct ℤ ((C.X n).obj (op j)) (N.obj j)))).eq_of_src _ _

/-- The Bredon cochain complex in degree `n` is `Hom_{hO}(Cₙ, M)`. -/
theorem bredonCochainComplex_X (C : ChainComplex ((OrbitCategory G)ᵒᵖ ⥤ AddCommGrpCat.{u}) ℕ)
    (M : (OrbitCategory G)ᵒᵖ ⥤ AddCommGrpCat.{u}) (n : ℕ) :
    (bredonCochainComplex C M).X n = (preadditiveYoneda.obj M).obj (op (C.X n)) :=
  rfl

/-- The Bredon cochain differential is `Hom_{hO}(d, M)`. -/
theorem bredonCochainComplex_d (C : ChainComplex ((OrbitCategory G)ᵒᵖ ⥤ AddCommGrpCat.{u}) ℕ)
    (M : (OrbitCategory G)ᵒᵖ ⥤ AddCommGrpCat.{u}) (n : ℕ) :
    (bredonCochainComplex C M).d n (n + 1) = (preadditiveYoneda.obj M).map (C.d (n + 1) n).op :=
  rfl

/-- The Bredon cochain differential sends `f : Cₙ ⟶ M` to `f ∘ dₙ₊₁`, with no sign. -/
theorem bredonCochainComplex_d_apply (C : ChainComplex ((OrbitCategory G)ᵒᵖ ⥤ AddCommGrpCat.{u}) ℕ)
    (M : (OrbitCategory G)ᵒᵖ ⥤ AddCommGrpCat.{u}) (n : ℕ) (f : C.X n ⟶ M) :
    (bredonCochainComplex C M).d n (n + 1) f = C.d (n + 1) n ≫ f :=
  rfl

/-- A vanishing chain coefficient system in degree `n` gives vanishing Bredon cohomology there. -/
theorem bredonCochainComplex_isZero_homology
    (C : ChainComplex ((OrbitCategory G)ᵒᵖ ⥤ AddCommGrpCat.{u}) ℕ)
    (M : (OrbitCategory G)ᵒᵖ ⥤ AddCommGrpCat.{u}) (n : ℕ) (hC : IsZero (C.X n)) :
    IsZero ((bredonCochainComplex C M).homology n) := by
  refine ShortComplex.isZero_homology_of_isZero_X₂ (S := (bredonCochainComplex C M).sc n) ?_
  have : Subsingleton (C.X n ⟶ M) := ⟨fun f g => hC.eq_of_src f g⟩
  exact AddCommGrpCat.isZero_of_subsingleton (AddCommGrpCat.of (C.X n ⟶ M))

/-- Bredon homology of the pair `(X, X)` vanishes in every degree. -/
theorem bredonHomology_self_isZero (skel : ℕ →o SubMulAction G X)
    (N : OrbitCategory G ⥤ AddCommGrpCat.{u}) (n : ℕ) :
    IsZero ((⊤ : SubMulAction G X).bredonHomology skel N n) :=
  bredonChainComplex_isZero_homology _ N n (bredonCellularChains_self_isZero skel n)

/-- Bredon homology is the homology of `C_*(X, A) ⊗_{hO} N`. -/
theorem bredonHomology_eq (A : SubMulAction G X) (skel : ℕ →o SubMulAction G X)
    (N : OrbitCategory G ⥤ AddCommGrpCat.{u}) (n : ℕ) :
    A.bredonHomology skel N n = (bredonChainComplex (A.bredonCellularChains skel) N).homology n :=
  rfl

/-- Bredon cohomology of the pair `(X, X)` vanishes in every degree. -/
theorem bredonCohomology_self_isZero (skel : ℕ →o SubMulAction G X)
    (M : (OrbitCategory G)ᵒᵖ ⥤ AddCommGrpCat.{u}) (n : ℕ) :
    IsZero ((⊤ : SubMulAction G X).bredonCohomology skel M n) :=
  bredonCochainComplex_isZero_homology _ M n (bredonCellularChains_self_isZero skel n)

/-- Bredon cohomology is the cohomology of `Hom_{hO}(C_*(X, A), M)`. -/
theorem bredonCohomology_eq (A : SubMulAction G X) (skel : ℕ →o SubMulAction G X)
    (M : (OrbitCategory G)ᵒᵖ ⥤ AddCommGrpCat.{u}) (n : ℕ) :
    A.bredonCohomology skel M n =
      (bredonCochainComplex (A.bredonCellularChains skel) M).homology n :=
  rfl

end

/-- The free `C₂`-space `C₂` has no `C₂`-fixed points: `Map_{C₂}(C₂/C₂, C₂)` is empty. -/
theorem orbitFixedPoints_free_isEmpty :
    IsEmpty ((SubMulAction.orbitFixedPoints.obj (⊤ : SubMulAction C₂ C₂)).obj
      (op (OrbitCategory.of (⊤ : Subgroup C₂)))) := by
  refine ⟨fun f => ?_⟩
  have h := (orbitFixedPoints_eval_mem _ _ f).1 ⟨Multiplicative.ofAdd 1, Subgroup.mem_top _⟩
  have h2 : Multiplicative.ofAdd (1 : ZMod 2) * f.1 (QuotientGroup.mk 1) =
      1 * f.1 (QuotientGroup.mk 1) := h.trans (one_mul _).symm
  exact absurd (ofAdd_eq_one.mp (mul_right_cancel h2)) (by decide)

section FixedPoints

variable {G : Type u} [Group G] {X : Type u} [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X]

/-- For a continuous action, evaluation at `eH` is a homeomorphism from the model `p^H` (the
`G`-maps `G/H → p`, pointwise topology) onto Mathlib's fixed points `MulAction.fixedPoints H p`
(subspace topology). -/
def orbitFixedPointsHomeomorph (p : SubMulAction G X) (H : Subgroup G) :
    (SubMulAction.orbitFixedPoints.obj p).obj (op (OrbitCategory.of H)) ≃ₜ
      MulAction.fixedPoints H p where
  toFun f := ⟨⟨f.1 (QuotientGroup.mk 1), f.2.2 _⟩,
    fun h => Subtype.ext ((orbitFixedPoints_eval_mem p H f).1 h)⟩
  invFun x := ⟨fun q => Quotient.liftOn' q (fun g => g • (x.1 : X)) (fun a b hab => by
      have hab' : a⁻¹ * b ∈ H := QuotientGroup.leftRel_apply.mp hab
      have h1 : (a⁻¹ * b) • (x.1 : X) = x.1 := congrArg Subtype.val (x.2 ⟨a⁻¹ * b, hab'⟩)
      calc a • (x.1 : X) = a • ((a⁻¹ * b) • (x.1 : X)) := by rw [h1]
        _ = b • (x.1 : X) := by rw [smul_smul, mul_inv_cancel_left]),
    fun g q => QuotientGroup.induction_on q fun a => by
      show (g * a) • (x.1 : X) = g • a • (x.1 : X)
      rw [mul_smul],
    fun q => QuotientGroup.induction_on q fun a => p.smul_mem a x.1.2⟩
  left_inv f := by
    apply Subtype.ext
    funext q
    refine QuotientGroup.induction_on q fun a => ?_
    have e := f.2.1 a (QuotientGroup.mk 1)
    rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one] at e
    exact e.symm
  right_inv x := Subtype.ext (Subtype.ext (one_smul G (x.1 : X)))
  continuous_toFun := ((continuous_apply _).comp continuous_subtype_val).subtype_mk _
    |>.subtype_mk _
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_pi fun q => ?_) _
    refine QuotientGroup.induction_on q fun g => ?_
    exact (continuous_const_smul g).comp (continuous_subtype_val.comp continuous_subtype_val)

/-- The homeomorphism is natural in `G/H`: a `G`-map `φ : G/K → G/H` with `φ(eK) = aH` acts on
`p^H` by precomposition and on fixed points by `x ↦ a • x` (Canon's `fixedPointsMap`). -/
theorem orbitFixedPointsHomeomorph_naturality (p : SubMulAction G X) {H K : Subgroup G}
    (φ : OrbitCategory.of K ⟶ OrbitCategory.of H) (a : G)
    (ha : φ.hom.hom (QuotientGroup.mk 1) = (QuotientGroup.mk a : G ⧸ H))
    (f : (SubMulAction.orbitFixedPoints.obj p).obj (op (OrbitCategory.of H))) :
    ((orbitFixedPointsHomeomorph p K ((SubMulAction.orbitFixedPoints.obj p).map φ.op f) : p) :
      X) = a • ((orbitFixedPointsHomeomorph p H f : p) : X) := by
  show f.1 (φ.hom.hom (QuotientGroup.mk 1)) = a • f.1 (QuotientGroup.mk 1)
  rw [ha, ← f.2.1 a, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]
  rfl

end FixedPoints

section Functoriality

variable {G : Type u} [Group G] {X : Type u} [TopologicalSpace X] [MulAction G X]

/-- The map of fixed-point diagrams induced by a `G`-map is postcomposition. -/
theorem orbitFixedPointsMap_app_val {Y : Type u} [TopologicalSpace Y] [MulAction G Y]
    {p : SubMulAction G X} {q : SubMulAction G Y} (φ : C(X, Y))
    (hφ : ∀ (g : G) (x : X), φ (g • x) = g • φ x) (hpq : ∀ x ∈ p, φ x ∈ q)
    (H : (OrbitCategory G)ᵒᵖ) (f : (SubMulAction.orbitFixedPoints.obj p).obj H) :
    ((SubMulAction.orbitFixedPointsMap φ hφ hpq).app H f).1 = φ ∘ f.1 :=
  rfl

/-- The identity map of `X` induces the identity of `p^H`. -/
theorem orbitFixedPointsMap_id (p : SubMulAction G X) (h₁ : ∀ (g : G) (x : X),
    ContinuousMap.id X (g • x) = g • ContinuousMap.id X x)
    (h₂ : ∀ x ∈ p, ContinuousMap.id X x ∈ p) :
    SubMulAction.orbitFixedPointsMap (ContinuousMap.id X) h₁ h₂ = 𝟙 _ :=
  NatTrans.ext (funext fun _ => TopCat.ext fun _ => rfl)

/-- The identity map of `X` induces the identity chain map of `C_*(X, A)`. -/
theorem bredonCellularChainsMap_id (A : SubMulAction G X) (skel : ℕ →o SubMulAction G X) :
    SubMulAction.bredonCellularChainsMap (A := A) (skel := skel) (ContinuousMap.id X)
      (fun _ _ => rfl) (fun _ h => h) (fun _ _ h => h) = 𝟙 _ := by
  refine HomologicalComplex.hom_ext _ _ fun n => ?_
  rw [HomologicalComplex.id_f]
  refine (congrArg (HomologicalComplex.homologyMap · n) (coequalizer.hom_ext ?_)).trans
    (HomologicalComplex.homologyMap_id _ n)
  simp only [cokernel.map, cokernel.π_desc]
  exact (eq_whisker ((congrArg singularChains.map (orbitFixedPointsMap_id _ _ _)).trans
    (singularChains.map_id _)) _).trans (Category.id_comp _)

/-- The identity map of `X` induces the identity of `H_n^G(X, A; N)`. -/
theorem bredonHomologyMap_id (A : SubMulAction G X) (skel : ℕ →o SubMulAction G X)
    (N : OrbitCategory G ⥤ AddCommGrpCat.{u}) (n : ℕ) :
    SubMulAction.bredonHomologyMap (A := A) (skel := skel) (ContinuousMap.id X)
      (fun _ _ => rfl) (fun _ h => h) (fun _ _ h => h) N n = 𝟙 _ := by
  simp only [SubMulAction.bredonHomologyMap, bredonCellularChainsMap_id,
    CategoryTheory.Functor.map_id, HomologicalComplex.homologyMap_id]
  rfl

/-- The identity map of `X` induces the identity of `H^n_G(X, A; M)`. -/
theorem bredonCohomologyMap_id (A : SubMulAction G X) (skel : ℕ →o SubMulAction G X)
    (M : (OrbitCategory G)ᵒᵖ ⥤ AddCommGrpCat.{u}) (n : ℕ) :
    SubMulAction.bredonCohomologyMap (A := A) (skel := skel) (ContinuousMap.id X)
      (fun _ _ => rfl) (fun _ h => h) (fun _ _ h => h) M n = 𝟙 _ := by
  simp only [SubMulAction.bredonCohomologyMap, bredonCellularChainsMap_id, op_id,
    CategoryTheory.Functor.map_id, HomologicalComplex.homologyMap_id]
  rfl

/-- A coefficient map `α` acts on the summand at `G/H` of the coend as `C(G/H) ⊗ α`. -/
theorem tensorOverMap_ι {N N' : OrbitCategory G ⥤ AddCommGrpCat.{u}} (α : N ⟶ N')
    (C : (OrbitCategory G)ᵒᵖ ⥤ AddCommGrpCat.{u}) (j : OrbitCategory G) :
    coend.ι (((Functor.whiskeringRight _ _ _).obj
        (AddCommGrpCat.curriedTensor ⋙ (Functor.whiskeringLeft _ _ _).obj N)).obj C) j ≫
      (tensorOverMap α).app C =
    (AddCommGrpCat.curriedTensor.obj (C.obj (op j))).map (α.app j) ≫
      coend.ι (((Functor.whiskeringRight _ _ _).obj
        (AddCommGrpCat.curriedTensor ⋙ (Functor.whiskeringLeft _ _ _).obj N')).obj C) j :=
  coend.ι_map _ j

/-- The identity of `N` induces the identity of `H_n^G(X, A; N)`. -/
theorem bredonHomologyCoeffMap_id (A : SubMulAction G X) (skel : ℕ →o SubMulAction G X)
    (N : OrbitCategory G ⥤ AddCommGrpCat.{u}) (n : ℕ) :
    A.bredonHomologyCoeffMap skel (𝟙 N) n = 𝟙 _ := by
  have : tensorOverMap (𝟙 N) = 𝟙 _ := by
    ext C : 2
    exact coend.hom_ext fun j => (tensorOverMap_ι (𝟙 N) C j).trans
      (by
        simp only [Functor.whiskeringRight_obj_obj, Functor.comp_obj,
          Functor.whiskeringLeft_obj_obj, NatTrans.id_app, CategoryTheory.Functor.map_id,
          Category.id_comp]
        rfl)
  simp only [SubMulAction.bredonHomologyCoeffMap, this, NatTrans.mapHomologicalComplex_id,
    NatTrans.id_app, HomologicalComplex.homologyMap_id]
  rfl

/-- The identity of `M` induces the identity of `H^n_G(X, A; M)`. -/
theorem bredonCohomologyCoeffMap_id (A : SubMulAction G X) (skel : ℕ →o SubMulAction G X)
    (M : (OrbitCategory G)ᵒᵖ ⥤ AddCommGrpCat.{u}) (n : ℕ) :
    A.bredonCohomologyCoeffMap skel (𝟙 M) n = 𝟙 _ := by
  simp only [SubMulAction.bredonCohomologyCoeffMap, CategoryTheory.Functor.map_id,
    NatTrans.mapHomologicalComplex_id, NatTrans.id_app, HomologicalComplex.homologyMap_id]
  rfl

/-- `tensorOverMap α` is Mathlib's whiskering of `α` through the coend functor. -/
theorem tensorOverMap_eq_whiskerRight {N N' : OrbitCategory G ⥤ AddCommGrpCat.{u}}
    (α : N ⟶ N') : tensorOverMap α = Functor.whiskerRight ((Functor.whiskeringRight _ _ _).map
      (Functor.whiskerLeft AddCommGrpCat.curriedTensor ((Functor.whiskeringLeft _ _ _).map α)))
        (coendFunctor (OrbitCategory G) AddCommGrpCat.{u}) :=
  rfl

/-- The induced map of Bredon homology is Mathlib's `homologyMap` of the induced chain map. -/
theorem bredonHomologyMap_eq {Y : Type u} [TopologicalSpace Y] [MulAction G Y]
    {A : SubMulAction G X} {skel : ℕ →o SubMulAction G X} {B : SubMulAction G Y}
    {skel' : ℕ →o SubMulAction G Y} (φ : C(X, Y)) (hφ : ∀ (g : G) (x : X), φ (g • x) = g • φ x)
    (hA : ∀ x ∈ A, φ x ∈ B) (hskel : ∀ n, ∀ x ∈ skel n, φ x ∈ skel' n)
    (N : OrbitCategory G ⥤ AddCommGrpCat.{u}) (n : ℕ) :
    SubMulAction.bredonHomologyMap φ hφ hA hskel N n = HomologicalComplex.homologyMap
      (((tensorOver N).mapHomologicalComplex _).map
        (SubMulAction.bredonCellularChainsMap φ hφ hA hskel)) n :=
  rfl

/-- The coefficient map of Bredon homology is Mathlib's `homologyMap` of `C_* ⊗ α`. -/
theorem bredonHomologyCoeffMap_eq (A : SubMulAction G X) (skel : ℕ →o SubMulAction G X)
    {N N' : OrbitCategory G ⥤ AddCommGrpCat.{u}} (α : N ⟶ N') (n : ℕ) :
    A.bredonHomologyCoeffMap skel α n = HomologicalComplex.homologyMap
      ((NatTrans.mapHomologicalComplex (tensorOverMap α) _).app (A.bredonCellularChains skel)) n :=
  rfl

/-- The induced map of Bredon cohomology is Mathlib's `homologyMap` of precomposition. -/
theorem bredonCohomologyMap_eq {Y : Type u} [TopologicalSpace Y] [MulAction G Y]
    {A : SubMulAction G X} {skel : ℕ →o SubMulAction G X} {B : SubMulAction G Y}
    {skel' : ℕ →o SubMulAction G Y} (φ : C(X, Y)) (hφ : ∀ (g : G) (x : X), φ (g • x) = g • φ x)
    (hA : ∀ x ∈ A, φ x ∈ B) (hskel : ∀ n, ∀ x ∈ skel n, φ x ∈ skel' n)
    (M : (OrbitCategory G)ᵒᵖ ⥤ AddCommGrpCat.{u}) (n : ℕ) :
    SubMulAction.bredonCohomologyMap φ hφ hA hskel M n = HomologicalComplex.homologyMap
      (((preadditiveYoneda.obj M).mapHomologicalComplex _).map ((HomologicalComplex.opFunctor _
        _).map (SubMulAction.bredonCellularChainsMap φ hφ hA hskel).op)) n :=
  rfl

/-- The coefficient map of Bredon cohomology is Mathlib's `homologyMap` of `f ↦ f ≫ β`. -/
theorem bredonCohomologyCoeffMap_eq (A : SubMulAction G X) (skel : ℕ →o SubMulAction G X)
    {M M' : (OrbitCategory G)ᵒᵖ ⥤ AddCommGrpCat.{u}} (β : M ⟶ M') (n : ℕ) :
    A.bredonCohomologyCoeffMap skel β n = HomologicalComplex.homologyMap
      ((NatTrans.mapHomologicalComplex (preadditiveYoneda.map β) _).app
        (A.bredonCellularChains skel).op) n :=
  rfl

end Functoriality

/-- A coproduct of copies of `ℤ` indexed by `S` is the free abelian group on `S`. -/
noncomputable def sigmaConstIsoFree (S : Type u) :
    (∐ fun _ : S => AddCommGrpCat.of (ULift.{u} ℤ)) ≅ AddCommGrpCat.of (FreeAbelianGroup S) where
  hom := Sigma.desc fun s => AddCommGrpCat.ofHom
    ((zmultiplesHom _ (FreeAbelianGroup.of s)).comp AddEquiv.ulift.toAddMonoidHom)
  inv := AddCommGrpCat.ofHom (FreeAbelianGroup.lift fun s =>
    (Sigma.ι (fun _ : S => AddCommGrpCat.of (ULift.{u} ℤ)) s) (ULift.up 1))
  hom_inv_id := by
    refine Sigma.hom_ext _ _ fun s => ?_
    rw [Sigma.ι_desc_assoc, Category.comp_id]
    ext ⟨n⟩
    simp only [AddCommGrpCat.hom_comp, AddCommGrpCat.hom_ofHom, AddMonoidHom.coe_comp,
      Function.comp_apply, AddEquiv.toAddMonoidHom_eq_coe, AddEquiv.coe_toAddMonoidHom,
      zmultiplesHom_apply, map_zsmul, FreeAbelianGroup.lift_apply_of, AddCommGrpCat.id_apply]
    rw [← map_zsmul]
    exact congrArg _ (ULift.ext _ _ (by
      simp only [AddMonoidHom.coe_coe, zsmul_eq_mul, ULift.mul_down, ULift.down_intCast,
        Int.cast_eq, mul_one]
      rfl))
  inv_hom_id := by
    ext s
    simp only [colimit.cocone_x, AddEquiv.toAddMonoidHom_eq_coe, AddCommGrpCat.hom_comp,
      ConcreteCategory.hom_ofHom, AddMonoidHom.coe_comp, Function.comp_apply,
      FreeAbelianGroup.lift_apply_of, ← ConcreteCategory.comp_apply, colimit.ι_desc, Cofan.mk_pt,
      Cofan.mk_ι_app, AddMonoidHom.coe_coe, zmultiplesHom_apply, AddCommGrpCat.hom_id,
      AddMonoidHom.id_apply]
    exact one_smul ℤ _

/-- The coproduct of copies of `ℤ` indexed by a type is the free abelian group on it, naturally. -/
noncomputable def sigmaConstFreeIso :
    sigmaConst.obj (AddCommGrpCat.of (ULift.{u} ℤ)) ≅ AddCommGrpCat.free.{u} :=
  NatIso.ofComponents sigmaConstIsoFree fun {S T} f => by
    refine Sigma.hom_ext _ _ fun s => ?_
    dsimp only [sigmaConst_obj_map, sigmaConstIsoFree]
    erw [Sigma.ι_comp_map'_assoc, Category.id_comp, Sigma.ι_desc, Sigma.ι_desc_assoc]
    ext ⟨n⟩
    change n • FreeAbelianGroup.of (f s) = FreeAbelianGroup.map f (n • FreeAbelianGroup.of s)
    rw [map_zsmul, FreeAbelianGroup.map_of_apply]

/-- A map of simplicial sets into a connected one, which identifies two `0`-simplices lying in
different components, is not injective on `H₀`. -/
theorem homologyMap_zero_not_mono {X Y : SSet.{u}} (f : X ⟶ Y) [Y.IsConnected]
    (x y : X _⦋0⦌) (hxy : SSet.π₀.mk x ≠ SSet.π₀.mk y) :
    ¬ Mono (SSet.homologyMap f (AddCommGrpCat.of (ULift.{u} ℤ)) 0) := by
  classical
  intro hm
  let R := AddCommGrpCat.of (ULift.{u} ℤ)
  let v : ∀ {Z : SSet.{u}}, Z _⦋0⦌ → (R ⟶ Z.homology R 0) := fun {Z} z =>
    (Z.chainComplex R).liftCycles (Z.ιChainComplex z) 0 (by simp only [ChainComplex.next_nat_zero])
      (by simp only [ComplexShape.down_Rel, zero_add, one_ne_zero, not_false_eq_true,
        HomologicalComplex.shape, comp_zero]) ≫
      (Z.chainComplex R).homologyπ 0
  have key : ∀ z, v z ≫ SSet.homologyMap f R 0 = v (f.app _ z) := by
    intro z
    simp only [v, SSet.homologyMap, Category.assoc, HomologicalComplex.homologyπ_naturality,
      HomologicalComplex.liftCycles_comp_cyclesMap_assoc, SSet.ι_chainComplexMap_f]
  have hY : ∀ z w : Y _⦋0⦌, v z = v w := fun z w => by
    rw [← cancel_mono (Y.homology₀ε R)]
    simp only [v, Category.assoc, SSet.liftCycles_ιChainComplex_homologyπ_homology₀ε]
  have huv : v x = v y :=
    (cancel_mono (SSet.homologyMap f R 0)).1 ((key x).trans ((hY _ _).trans (key y).symm))
  have h1 := congrArg (· ≫ (X.homology₀Iso R).hom) huv
  simp only [v, Category.assoc, SSet.liftCycles_ιChainComplex_homologyπ_homology₀Iso_hom] at h1
  have h2 := congrArg (· ≫ Sigma.desc (fun c => if c = SSet.π₀.mk x then 𝟙 R else 0)) h1
  simp only [Sigma.ι_desc, if_pos, if_neg (Ne.symm hxy)] at h2
  have h3 := congrArg (fun g => (g.hom (ULift.up 1)).down) h2
  simp only [AddCommGrpCat.hom_id, AddMonoidHom.id_apply, AddCommGrpCat.hom_zero,
    AddMonoidHom.zero_apply, ULift.zero_down, one_ne_zero] at h3

section Yoneda

variable {G : Type u} [Group G]

/-- Yoneda for coefficient systems, as an isomorphism of abelian groups:
`Hom_{hO}(ℤ[hO(-, G/K)], M) ≅ M(G/K)`, `τ ↦ τ(id)`. -/
noncomputable def representableHomIso (K : OrbitCategory G)
    (M : (OrbitCategory G)ᵒᵖ ⥤ AddCommGrpCat.{u}) :
    AddCommGrpCat.of (representable K ⟶ M) ≅ M.obj (op K) :=
  AddEquiv.toAddCommGrpIso
  { toFun τ := τ.app (op K) (FreeAbelianGroup.of (𝟙 K))
    invFun m :=
      { app j := AddCommGrpCat.ofHom (FreeAbelianGroup.lift fun ψ : j.unop ⟶ K => M.map ψ.op m)
        naturality j j' φ := by
          ext a
          change FreeAbelianGroup.lift (fun ψ : j'.unop ⟶ K => M.map ψ.op m)
              (FreeAbelianGroup.map (fun ψ : j.unop ⟶ K => φ.unop ≫ ψ) a) =
            M.map φ (FreeAbelianGroup.lift (fun ψ : j.unop ⟶ K => M.map ψ.op m) a)
          induction a using FreeAbelianGroup.induction_on with
          | zero => simp only [map_zero]
          | of ψ =>
            simp only [op_unop, yoneda_obj_obj, FreeAbelianGroup.map_of_apply,
              FreeAbelianGroup.lift_apply_of, op_comp, Quiver.Hom.op_unop, Functor.map_comp,
              AddCommGrpCat.hom_comp, AddMonoidHom.coe_comp, Function.comp_apply]
          | neg a ha => simp only [map_neg, ha]
          | add a b ha hb => simp only [map_add, ha, hb] }
    left_inv τ := by
      refine NatTrans.ext (funext fun j => ?_)
      ext a
      change FreeAbelianGroup.lift (fun ψ : j.unop ⟶ K => M.map ψ.op (τ.app (op K)
        (FreeAbelianGroup.of (𝟙 K)))) a = τ.app j a
      induction a using FreeAbelianGroup.induction_on with
      | zero => exact (map_zero _).trans (map_zero (τ.app j).hom).symm
      | of ψ =>
        rw [FreeAbelianGroup.lift_apply_of]
        exact (congrArg (fun f => f (FreeAbelianGroup.of (𝟙 K))) (τ.naturality ψ.op)).symm
      | neg a ha =>
        exact (map_neg _ _).trans ((congrArg Neg.neg ha).trans (map_neg (τ.app j).hom _).symm)
      | add a b ha hb =>
        exact (map_add _ a b).trans ((congrArg₂ (· + ·) ha hb).trans
          (map_add (τ.app j).hom a b).symm)
    right_inv m := by
      change FreeAbelianGroup.lift (fun ψ : K ⟶ K => M.map ψ.op m) (FreeAbelianGroup.of (𝟙 K)) = m
      rw [FreeAbelianGroup.lift_apply_of, op_id, M.map_id]
      rfl
    map_add' τ σ := rfl }

/-- The bilinear evaluation `ℤ[hO(G/J, G/K)] × N(G/J) → N(G/K)`, `(ψ, x) ↦ N(ψ) x`. -/
noncomputable def coYonedaBil (K : OrbitCategory G) (N : OrbitCategory G ⥤ AddCommGrpCat.{u})
    (j : OrbitCategory G) : FreeAbelianGroup (j ⟶ K) →ₗ[ℤ] N.obj j →ₗ[ℤ] N.obj K :=
  (FreeAbelianGroup.lift fun ψ : j ⟶ K => (N.map ψ).hom.toIntLinearMap).toIntLinearMap

/-- `ψ ⊗ x ↦ N(ψ) x` on generators. -/
theorem coYonedaBil_of (K : OrbitCategory G) (N : OrbitCategory G ⥤ AddCommGrpCat.{u})
    {j : OrbitCategory G} (ψ : j ⟶ K) (x : N.obj j) :
    coYonedaBil K N j (FreeAbelianGroup.of ψ) x = N.map ψ x := by
  simp only [coYonedaBil, AddMonoidHom.coe_toIntLinearMap, FreeAbelianGroup.lift_apply_of]

/-- Co-Yoneda for the coend: `ℤ[hO(-, G/K)] ⊗_{hO} N ≅ N(G/K)`, `ψ ⊗ x ↦ N(ψ) x`. -/
noncomputable def tensorOverRepresentableIso (K : OrbitCategory G)
    (N : OrbitCategory G ⥤ AddCommGrpCat.{u}) :
    (tensorOver N).obj (representable K) ≅ N.obj K where
  hom := coend.desc
    (fun j => AddCommGrpCat.ofHom (TensorProduct.lift (coYonedaBil K N j)).toAddMonoidHom)
    fun i j φ => by
      refine AddCommGrpCat.ext fun (z : FreeAbelianGroup (j ⟶ K) ⊗[ℤ] N.obj i) => ?_
      change TensorProduct.lift (coYonedaBil K N i) (LinearMap.rTensor (N.obj i)
          (FreeAbelianGroup.map fun ψ : j ⟶ K => φ ≫ ψ).toIntLinearMap z) =
        TensorProduct.lift (coYonedaBil K N j) (LinearMap.lTensor (FreeAbelianGroup (j ⟶ K))
          (N.map φ).hom.toIntLinearMap z)
      induction z using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | tmul a x =>
        simp only [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.lift.tmul,
          AddMonoidHom.coe_toIntLinearMap]
        induction a using FreeAbelianGroup.induction_on with
        | zero => simp only [map_zero, LinearMap.zero_apply]
        | of ψ =>
          rw [FreeAbelianGroup.map_of_apply, coYonedaBil_of, coYonedaBil_of, Functor.map_comp,
            ConcreteCategory.comp_apply]
        | neg a ha => simp only [map_neg, LinearMap.neg_apply, ha]
        | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
      | add a b ha hb => simp only [map_add, ha, hb]
  inv := AddCommGrpCat.ofHom ((TensorProduct.mk ℤ (FreeAbelianGroup (K ⟶ K)) (N.obj K))
      (FreeAbelianGroup.of (𝟙 K))).toAddMonoidHom ≫
    (coend.ι (((Functor.whiskeringRight _ _ _).obj
      (AddCommGrpCat.curriedTensor ⋙ (Functor.whiskeringLeft _ _ _).obj N)).obj
        (representable K)) K : AddCommGrpCat.of (FreeAbelianGroup (K ⟶ K) ⊗[ℤ] N.obj K) ⟶ _)
  hom_inv_id := by
    refine coend.hom_ext fun j => ?_
    erw [coend.ι_desc_assoc, Category.comp_id]
    refine AddCommGrpCat.ext fun (z : FreeAbelianGroup (j ⟶ K) ⊗[ℤ] N.obj j) => ?_
    change (coend.ι (((Functor.whiskeringRight _ _ _).obj
      (AddCommGrpCat.curriedTensor ⋙ (Functor.whiskeringLeft _ _ _).obj N)).obj
        (representable K)) K).hom (FreeAbelianGroup.of (𝟙 K) ⊗ₜ[ℤ]
          TensorProduct.lift (coYonedaBil K N j) z) =
      (coend.ι (((Functor.whiskeringRight _ _ _).obj
      (AddCommGrpCat.curriedTensor ⋙ (Functor.whiskeringLeft _ _ _).obj N)).obj
        (representable K)) j).hom z
    induction z using TensorProduct.induction_on with
    | zero =>
      rw [map_zero]
      erw [TensorProduct.tmul_zero]
      exact (AddMonoidHom.map_zero _).trans (AddMonoidHom.map_zero _).symm
    | tmul a x =>
      rw [TensorProduct.lift.tmul]
      induction a using FreeAbelianGroup.induction_on with
      | zero =>
        rw [map_zero, LinearMap.zero_apply]
        erw [TensorProduct.tmul_zero, TensorProduct.zero_tmul]
        exact (AddMonoidHom.map_zero _).trans (AddMonoidHom.map_zero _).symm
      | of ψ =>
        have h := congrArg (fun f => f.hom (FreeAbelianGroup.of (𝟙 K) ⊗ₜ[ℤ] x))
          (coend.condition (((Functor.whiskeringRight _ _ _).obj
            (AddCommGrpCat.curriedTensor ⋙ (Functor.whiskeringLeft _ _ _).obj N)).obj
              (representable K)) ψ)
        change (coend.ι (((Functor.whiskeringRight _ _ _).obj
            (AddCommGrpCat.curriedTensor ⋙ (Functor.whiskeringLeft _ _ _).obj N)).obj
              (representable K)) j).hom (LinearMap.rTensor (N.obj j)
                (FreeAbelianGroup.map fun χ : K ⟶ K => ψ ≫ χ).toIntLinearMap
                  (FreeAbelianGroup.of (𝟙 K) ⊗ₜ[ℤ] x)) =
          (coend.ι (((Functor.whiskeringRight _ _ _).obj
            (AddCommGrpCat.curriedTensor ⋙ (Functor.whiskeringLeft _ _ _).obj N)).obj
              (representable K)) K).hom (LinearMap.lTensor (FreeAbelianGroup (K ⟶ K))
                (N.map ψ).hom.toIntLinearMap (FreeAbelianGroup.of (𝟙 K) ⊗ₜ[ℤ] x)) at h
        rw [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, AddMonoidHom.coe_toIntLinearMap,
          AddMonoidHom.coe_toIntLinearMap, FreeAbelianGroup.map_of_apply, Category.comp_id] at h
        rw [coYonedaBil_of]
        exact h.symm
      | neg a ha =>
        rw [map_neg, LinearMap.neg_apply]
        erw [TensorProduct.tmul_neg, TensorProduct.neg_tmul]
        exact (AddMonoidHom.map_neg _ _).trans ((congrArg Neg.neg ha).trans
          (AddMonoidHom.map_neg _ _).symm)
      | add a b ha hb =>
        rw [map_add, LinearMap.add_apply]
        erw [TensorProduct.tmul_add, TensorProduct.add_tmul]
        exact (AddMonoidHom.map_add _ _ _).trans ((congrArg₂ (· + ·) ha hb).trans
          (AddMonoidHom.map_add _ _ _).symm)
    | add a b ha hb =>
      rw [map_add]
      erw [TensorProduct.tmul_add]
      exact (AddMonoidHom.map_add _ _ _).trans ((congrArg₂ (· + ·) ha hb).trans
        (AddMonoidHom.map_add _ _ _).symm)
  inv_hom_id := by
    erw [Category.assoc, coend.ι_desc]
    ext x
    change TensorProduct.lift (coYonedaBil K N K) (FreeAbelianGroup.of (𝟙 K) ⊗ₜ[ℤ] x) = x
    rw [TensorProduct.lift.tmul, coYonedaBil_of, N.map_id]
    rfl

end Yoneda

section Orbit

variable {G : Type u} [Group G]

/-- The fixed points of the empty `G`-subspace are empty at every orbit, so their singular chains
vanish. -/
theorem singularChains_orbitFixedPoints_bot_isZero {X : Type u} [TopologicalSpace X]
    [MulAction G X] :
    IsZero (singularChains.obj (SubMulAction.orbitFixedPoints.obj (⊥ : SubMulAction G X))) := by
  refine (IsZero.iff_id_eq_zero _).2
    (HomologicalComplex.hom_ext _ _ fun k => NatTrans.ext (funext fun j => ?_))
  refine SSet.chainComplex_hom_ext (X := TopCat.toSSet.obj _)
    (R := AddCommGrpCat.of (ULift.{u} ℤ)) fun x => ?_
  exfalso
  have y := TopCat.toSSetObj₀Equiv
    ((TopCat.toSSet.obj _).map
      (SimplexCategory.const (SimplexCategory.mk 0) (SimplexCategory.mk k) 0).op x)
  exact y.2.2 (QuotientGroup.mk 1)

variable (H : Subgroup G) [TopologicalSpace (G ⧸ H)] [DiscreteTopology (G ⧸ H)]

/-- The fixed-point model of any `G`-invariant subset of a discrete orbit is discrete. -/
instance (p : SubMulAction G (G ⧸ H)) (j : (OrbitCategory G)ᵒᵖ) :
    DiscreteTopology ((SubMulAction.orbitFixedPoints.obj p).obj j) := by
  refine DiscreteTopology.of_continuous_injective
    (f := fun f : (SubMulAction.orbitFixedPoints.obj p).obj j => f.1 (QuotientGroup.mk 1))
    ((show Continuous fun f : G ⧸ j.unop.subgroup → G ⧸ H => f (QuotientGroup.mk 1) from
      continuous_apply _).comp continuous_subtype_val :)
    fun a b e => Subtype.ext (funext fun q => ?_)
  refine QuotientGroup.induction_on q fun g => ?_
  have ha := a.2.1 g (QuotientGroup.mk 1)
  have hb := b.2.1 g (QuotientGroup.mk 1)
  rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one] at ha hb
  exact ha.trans ((congrArg (g • ·) e).trans hb.symm)

/-- The fixed-point model of `G/H` at `G/K` is the set of `G`-maps `G/K → G/H`. -/
def orbitFixedPointsOrbitEquiv (K : Subgroup G) :
    (SubMulAction.orbitFixedPoints.obj (⊤ ⊔ ⊥ : SubMulAction G (G ⧸ H))).obj
      (op (OrbitCategory.of K)) ≃ (OrbitCategory.of K ⟶ OrbitCategory.of H) where
  toFun f := InducedCategory.homMk (Action.Hom.mk (TypeCat.ofHom f.1) fun g => by
    ext q; exact f.2.1 g q)
  invFun φ := ⟨fun q => φ.hom.hom q, fun g q => (ConcreteCategory.congr_hom (φ.hom.comm g) q :),
    fun _ => Or.inl trivial⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- `C₀` of the `0`-dimensional structure on `G/H`, at `G/K`, is `ℤ[hO(G/K, G/H)]`. -/
theorem bredonCellularChains_orbit_X_zero (K : Subgroup G) :
    Nonempty ((((⊥ : SubMulAction G (G ⧸ H)).bredonCellularChains (OrderHom.const ℕ ⊤)).X 0).obj
      (op (OrbitCategory.of K)) ≅
      AddCommGrpCat.of (FreeAbelianGroup (OrbitCategory.of K ⟶ OrbitCategory.of H))) := by
  let i₀ := singularChains.map (SubMulAction.orbitFixedPoints.map
    (homOfLE (le_sup_right : (⊥ : SubMulAction G (G ⧸ H)) ≤ (OrderHom.const ℕ ⊤) 0 ⊔ ⊥)))
  let Kc := singularChains.obj (SubMulAction.orbitFixedPoints.obj
    ((OrderHom.const ℕ ⊤) 0 ⊔ (⊥ : SubMulAction G (G ⧸ H))))
  have : IsIso (cokernel.π i₀) :=
    cokernel.π_of_zero (singularChains_orbitFixedPoints_bot_isZero.eq_of_src _ _)
  have hd : Kc.d 1 0 = 0 := NatTrans.ext (funext fun j => by
    let e := AlgebraicTopology.singularChainComplexFunctorIsoOfTotallyDisconnectedSpace
      AddCommGrpCat.{u} (AddCommGrpCat.of (ULift.{u} ℤ))
      ((SubMulAction.orbitFixedPoints.obj ((OrderHom.const ℕ ⊤) 0 ⊔
        (⊥ : SubMulAction G (G ⧸ H)))).obj j)
    have h1 := e.hom.comm 1 0
    have h0 : (ChainComplex.alternatingConst.obj
        (∐ fun _ : (((SubMulAction.orbitFixedPoints.obj ((OrderHom.const ℕ ⊤) 0 ⊔
          (⊥ : SubMulAction G (G ⧸ H)))).obj j) : Type u) => AddCommGrpCat.of (ULift.{u} ℤ))).d
          1 0 = 0 := by
      simp only [ChainComplex.alternatingConst, HomologicalComplex.alternatingConst,
        ComplexShape.down_Rel, dite_eq_ite, zero_add, ↓reduceIte, Nat.not_even_one]
      rfl
    rw [h0, comp_zero] at h1
    exact (cancel_mono ((HomologicalComplex.eval _ _ 0).mapIso e).hom).1
      ((h1.symm.trans zero_comp.symm)))
  let e₁ := (HomologicalComplex.homologyFunctor _ _ 0).mapIso (asIso (cokernel.π i₀)).symm
  let e₂ := (Kc.isoHomologyπ 1 0 (by simp only [ChainComplex.prev, zero_add]) hd).symm ≪≫
    Kc.iCyclesIso 0 0 (by simp only [ChainComplex.next_nat_zero])
    (Kc.shape _ _ (by simp only [ComplexShape.down_Rel, zero_add, one_ne_zero, not_false_eq_true]))
  exact ⟨(e₁ ≪≫ e₂).app (op (OrbitCategory.of K)) ≪≫
    (sigmaConst.obj (AddCommGrpCat.of (ULift.{u} ℤ))).mapIso
      (TopCat.toSSetObj₀Equiv.trans (orbitFixedPointsOrbitEquiv H K)).toIso ≪≫
    sigmaConstIsoFree _⟩

/-- The fixed-point model of `G/H` at any object `G/K` of `hO` is the set of `G`-maps
`G/K → G/H`. -/
def orbitFixedPointsOrbitEquivApp (j : (OrbitCategory G)ᵒᵖ) :
    (SubMulAction.orbitFixedPoints.obj (⊤ ⊔ ⊥ : SubMulAction G (G ⧸ H))).obj j ≃
      (j.unop ⟶ OrbitCategory.of H) where
  toFun f := InducedCategory.homMk (Action.Hom.mk (TypeCat.ofHom f.1) fun g => by
    ext q; exact f.2.1 g q)
  invFun φ := ⟨fun q => φ.hom.hom q, fun g q => (ConcreteCategory.congr_hom (φ.hom.comm g) q :),
    fun _ => Or.inl trivial⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The `0`-simplices of the fixed-point diagram of `G/H` form the representable presheaf
`hO(-, G/H)`. -/
noncomputable def orbitFixedPointsZeroSimplexIso :
    SubMulAction.orbitFixedPoints.obj (⊤ ⊔ ⊥ : SubMulAction G (G ⧸ H)) ⋙ TopCat.toSSet ⋙
      (evaluation _ _).obj (op ⦋0⦌) ≅ yoneda.obj (OrbitCategory.of H) :=
  NatIso.ofComponents (fun j => (TopCat.toSSetObj₀Equiv.trans
    (orbitFixedPointsOrbitEquivApp H j)).toIso) fun _ => rfl

/-- `C₀` of the `0`-dimensional structure on `G/H` is `ℤ[hO(-, G/H)]`, naturally in `G/K`. -/
noncomputable def bredonCellularChainsOrbitZeroIso :
    ((⊥ : SubMulAction G (G ⧸ H)).bredonCellularChains (OrderHom.const ℕ ⊤)).X 0 ≅
      representable (OrbitCategory.of H) := by
  let i₀ := singularChains.map (SubMulAction.orbitFixedPoints.map
    (homOfLE (le_sup_right : (⊥ : SubMulAction G (G ⧸ H)) ≤ (OrderHom.const ℕ ⊤) 0 ⊔ ⊥)))
  let Kc := singularChains.obj (SubMulAction.orbitFixedPoints.obj
    ((OrderHom.const ℕ ⊤) 0 ⊔ (⊥ : SubMulAction G (G ⧸ H))))
  have : IsIso (cokernel.π i₀) :=
    cokernel.π_of_zero (singularChains_orbitFixedPoints_bot_isZero.eq_of_src _ _)
  have hd : Kc.d 1 0 = 0 := NatTrans.ext (funext fun j => by
    let e := AlgebraicTopology.singularChainComplexFunctorIsoOfTotallyDisconnectedSpace
      AddCommGrpCat.{u} (AddCommGrpCat.of (ULift.{u} ℤ))
      ((SubMulAction.orbitFixedPoints.obj ((OrderHom.const ℕ ⊤) 0 ⊔
        (⊥ : SubMulAction G (G ⧸ H)))).obj j)
    have h1 := e.hom.comm 1 0
    have h0 : (ChainComplex.alternatingConst.obj
        (∐ fun _ : (((SubMulAction.orbitFixedPoints.obj ((OrderHom.const ℕ ⊤) 0 ⊔
          (⊥ : SubMulAction G (G ⧸ H)))).obj j) : Type u) => AddCommGrpCat.of (ULift.{u} ℤ))).d
          1 0 = 0 := by
      simp only [ChainComplex.alternatingConst, HomologicalComplex.alternatingConst]
      rfl
    rw [h0, comp_zero] at h1
    exact (cancel_mono ((HomologicalComplex.eval _ _ 0).mapIso e).hom).1
      ((h1.symm.trans zero_comp.symm)))
  exact (HomologicalComplex.homologyFunctor _ _ 0).mapIso (asIso (cokernel.π i₀)).symm ≪≫
    (Kc.isoHomologyπ 1 0 (by simp only [ChainComplex.prev, zero_add]) hd).symm ≪≫
    Kc.iCyclesIso 0 0 (by simp only [ChainComplex.next_nat_zero]) (Kc.shape _ _
      (by simp only [ComplexShape.down_Rel, zero_add, one_ne_zero, not_false_eq_true])) ≪≫
    Functor.isoWhiskerRight (orbitFixedPointsZeroSimplexIso H)
      (sigmaConst.obj (AddCommGrpCat.of (ULift.{u} ℤ))) ≪≫
    Functor.isoWhiskerLeft (yoneda.obj (OrbitCategory.of H)) sigmaConstFreeIso

/-- Dimension statement for Bredon cohomology in degree `0`: `H^0_G(G/H; M) ≅ M(G/H)`, with the
`0`-dimensional structure on `G/H` (`A = ∅`, every skeleton `G/H`). -/
theorem bredonCohomology_orbit_zero (M : (OrbitCategory G)ᵒᵖ ⥤ AddCommGrpCat.{u}) :
    Nonempty ((⊥ : SubMulAction G (G ⧸ H)).bredonCohomology (OrderHom.const ℕ ⊤) M 0 ≅
      M.obj (op (OrbitCategory.of H))) := by
  let C := (⊥ : SubMulAction G (G ⧸ H)).bredonCellularChains (OrderHom.const ℕ ⊤)
  let K := bredonCochainComplex C M
  have hC : IsZero (C.X 1) := isZero_homology_cokernel_of_le _ le_rfl 1
  have : Subsingleton (C.X 1 ⟶ M) := ⟨fun f g => hC.eq_of_src f g⟩
  have hK : IsZero (K.X 1) := AddCommGrpCat.isZero_of_subsingleton (AddCommGrpCat.of (C.X 1 ⟶ M))
  exact ⟨(K.isoHomologyπ 0 0 (by simp only [CochainComplex.prev_nat_zero]) (K.shape _ _
      (by simp only [ComplexShape.up_Rel, zero_add, one_ne_zero, not_false_eq_true]))).symm ≪≫
    K.iCyclesIso 0 1 (by simp only [CochainComplex.next, zero_add]) (hK.eq_of_tgt _ _) ≪≫
    (preadditiveYoneda.obj M).mapIso (bredonCellularChainsOrbitZeroIso H).symm.op ≪≫
    representableHomIso _ M⟩

/-- Dimension statement for Bredon homology in degree `0`: `H_0^G(G/H; N) ≅ N(G/H)`, with the
`0`-dimensional structure on `G/H` (`A = ∅`, every skeleton `G/H`). -/
theorem bredonHomology_orbit_zero (N : OrbitCategory G ⥤ AddCommGrpCat.{u}) :
    Nonempty ((⊥ : SubMulAction G (G ⧸ H)).bredonHomology (OrderHom.const ℕ ⊤) N 0 ≅
      N.obj (OrbitCategory.of H)) := by
  let C := (⊥ : SubMulAction G (G ⧸ H)).bredonCellularChains (OrderHom.const ℕ ⊤)
  let K := bredonChainComplex C N
  have hC : IsZero (C.X 1) := isZero_homology_cokernel_of_le _ le_rfl 1
  have hK : IsZero (K.X 1) := by
    refine (IsZero.iff_id_eq_zero _).2 ?_
    show 𝟙 (coend (((Functor.whiskeringRight _ _ _).obj
      (AddCommGrpCat.curriedTensor ⋙ (Functor.whiskeringLeft _ _ _).obj N)).obj (C.X 1))) = 0
    refine coend.hom_ext fun j => ?_
    have := AddCommGrpCat.subsingleton_of_isZero (hC.obj (op j))
    have := tensor_subsingleton_left ((C.X 1).obj (op j)) (N.obj j)
    exact (AddCommGrpCat.isZero_of_subsingleton
      (AddCommGrpCat.of (TensorProduct ℤ ((C.X 1).obj (op j)) (N.obj j)))).eq_of_src _ _
  exact ⟨(K.isoHomologyπ 1 0 (by simp only [ChainComplex.prev, zero_add])
      (hK.eq_of_src _ _)).symm ≪≫
    K.iCyclesIso 0 0 (by simp only [ChainComplex.next_nat_zero]) (K.shape _ _
      (by simp only [ComplexShape.down_Rel, zero_add, one_ne_zero, not_false_eq_true])) ≪≫
    (tensorOver N).mapIso (bredonCellularChainsOrbitZeroIso H) ≪≫
    tensorOverRepresentableIso _ N⟩

end Orbit

section Interval

/-- The trivial action of the trivial group on the unit interval. -/
local instance punitMulActionUnitInterval : MulAction PUnit.{1} unitInterval where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- The CW filtration of `I` with `skel 0 = {0, 1}` and `skel (k+1) = I`. -/
def intervalSkel : ℕ →o SubMulAction PUnit.{1} unitInterval where
  toFun n := Nat.casesOn n ⟨{0, 1}, fun _ _ h => h⟩ fun _ => ⊤
  monotone' a b h := by
    cases a with
    | zero => cases b with
      | zero => exact le_rfl
      | succ _ => exact le_top
    | succ a => cases b with
      | zero => omega
      | succ _ => exact le_rfl

/-- The cellular differential is not zero: for `I` with `skel 0 = {0, 1}`, `skel (k+1) = I` and the
trivial group, `d₁ : C₁(I) → C₀(I)` is non-zero (it sends the `1`-cell to `[1] − [0]`). A zero
`d₁` would make `H₀({0, 1}) → H₀(I)` injective, but `0` and `1` lie in different path components
of `{0, 1}` and in the same one of `I`. -/
theorem bredonCellularChains_interval_d_ne_zero :
    ((⊥ : SubMulAction PUnit.{1} unitInterval).bredonCellularChains intervalSkel).d 1 0 ≠ 0 := by
  intro hd
  have hle0 : (⊥ : SubMulAction PUnit.{1} unitInterval) ≤ intervalSkel 0 ⊔ ⊥ := le_sup_right
  have hle1 : intervalSkel 0 ⊔ ⊥ ≤ intervalSkel 1 ⊔ (⊥ : SubMulAction PUnit.{1} unitInterval) :=
    sup_le_sup_right (intervalSkel.monotone (Nat.zero_le 1)) ⊥
  let i0 := singularChains.map (SubMulAction.orbitFixedPoints.map (homOfLE hle0))
  let i1 := singularChains.map (SubMulAction.orbitFixedPoints.map (homOfLE hle1))
  have hS1 : (ShortComplex.cokernelSequence i1).ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.cokernelSequence_exact _)
      (HomologicalComplex.mono_of_mono_f _ fun k => (NatTrans.mono_iff_mono_app _).2 fun H => by
        have : Mono ((SubMulAction.orbitFixedPoints.map (homOfLE hle1)).app H) :=
          (TopCat.mono_iff_injective _).2 fun a b e => by
            exact Subtype.ext (congrArg (·.1) e :)
        change Mono ((((AlgebraicTopology.singularChainComplexFunctor _).obj _).map _).f k)
        infer_instance) inferInstance
  have e : ((⊥ : SubMulAction PUnit.{1} unitInterval).bredonCellularChains intervalSkel).d 1 0 =
      hS1.δ 1 0 rfl ≫ HomologicalComplex.homologyMap (ShortComplex.cokernelSequence i0).g 0 :=
    by simp only [SubMulAction.bredonCellularChains]; rfl
  have hi0 : i0 = 0 := BredonSanity.singularChains_orbitFixedPoints_bot_isZero.eq_of_src _ _
  have : IsIso (ShortComplex.cokernelSequence i0).g := cokernel.π_of_zero hi0
  have : IsIso ((HomologicalComplex.homologyFunctor _ (ComplexShape.down ℕ) 0).map
      (ShortComplex.cokernelSequence i0).g) :=
    (HomologicalComplex.homologyFunctor _ _ 0).map_isIso _
  have hδ : hS1.δ 1 0 rfl = 0 := by
    rw [e] at hd
    exact (cancel_mono ((HomologicalComplex.homologyFunctor _ (ComplexShape.down ℕ) 0).map
      (ShortComplex.cokernelSequence i0).g)).1 (hd.trans zero_comp.symm)
  have hm : Mono (HomologicalComplex.homologyMap i1 0) :=
    (hS1.homology_exact₁ 1 0 rfl).mono_g hδ
  let j : (OrbitCategory PUnit.{1})ᵒᵖ := op (OrbitCategory.of ⊤)
  have hmj : Mono ((HomologicalComplex.homologyMap i1 0).app j) :=
    (NatTrans.mono_iff_mono_app _).1 hm j
  let E := (evaluation (OrbitCategory PUnit.{1})ᵒᵖ AddCommGrpCat.{0}).obj j
  let φ := (HomologicalComplex.shortComplexFunctor _ (ComplexShape.down ℕ) 0).map i1
  have hn := ShortComplex.mapHomologyIso_hom_naturality φ E
  have hm' : Mono (ShortComplex.homologyMap (E.mapShortComplex.map φ)) := by
    have : Mono (E.map (ShortComplex.homologyMap φ)) := hmj
    have h2 : Mono ((((HomologicalComplex.shortComplexFunctor _ _ 0).obj _).mapHomologyIso E).hom ≫
        E.map (ShortComplex.homologyMap φ)) := inferInstance
    rw [← hn] at h2
    exact @mono_of_mono _ _ _ _ _ _ _ h2
  let g := (SubMulAction.orbitFixedPoints.map (homOfLE hle1)).app j
  change Mono (SSet.homologyMap (TopCat.toSSet.map g) (AddCommGrpCat.of (ULift.{0} ℤ)) 0) at hm'
  let X1 := (SubMulAction.orbitFixedPoints.obj (intervalSkel 0 ⊔ ⊥)).obj j
  let X2 := (SubMulAction.orbitFixedPoints.obj (intervalSkel 1 ⊔ ⊥)).obj j
  have : PathConnectedSpace unitInterval :=
    isPathConnected_iff_pathConnectedSpace.mp ((convex_Icc 0 1).isPathConnected
      ⟨0, by simp only [Set.mem_Icc, Std.le_refl, zero_le_one, and_self]⟩)
  have : PathConnectedSpace X2 := by
    refine Function.Surjective.pathConnectedSpace (X := unitInterval)
      (f := fun t => (⟨fun _ => t, fun _ _ => rfl, fun _ => Or.inl trivial⟩ : X2)) ?_ ?_
    · intro f
      exact ⟨f.1 (QuotientGroup.mk 1), Subtype.ext (funext fun q =>
        QuotientGroup.induction_on q fun _ => rfl)⟩
    · exact Continuous.subtype_mk (continuous_pi fun _ => continuous_id) _
  let a : X1 := ⟨fun _ => 0, fun _ _ => rfl, fun _ => Or.inl (Or.inl rfl)⟩
  let b : X1 := ⟨fun _ => 1, fun _ _ => rfl, fun _ => Or.inl (Or.inr rfl)⟩
  refine homologyMap_zero_not_mono (TopCat.toSSet.map g) (TopCat.toSSetObj₀Equiv.symm a)
    (TopCat.toSSetObj₀Equiv.symm b) (fun h => ?_) hm'
  have h' := congrArg TopCat.zerothHomotopyEquiv.symm h
  simp only [TopCat.zerothHomotopyEquiv_symm_mk, Equiv.apply_symm_apply] at h'
  obtain ⟨γ⟩ : Joined (X := X1) a b := Quotient.exact h'
  let q₀ : PUnit.{1} ⧸ (unop j).subgroup := QuotientGroup.mk 1
  have hc : Continuous fun t => (((γ t).1 q₀ : unitInterval) : ℝ) :=
    continuous_subtype_val.comp ((continuous_apply q₀).comp
      (continuous_subtype_val.comp γ.continuous))
  have h0 : (((γ 0).1 q₀ : unitInterval) : ℝ) = 0 := by rw [γ.source]; rfl
  have h1 : (((γ 1).1 q₀ : unitInterval) : ℝ) = 1 := by rw [γ.target]; rfl
  obtain ⟨t, ht⟩ := intermediate_value_univ 0 1 hc
    (show (1 / 2 : ℝ) ∈ Set.Icc _ _ by rw [h0, h1]; constructor <;> norm_num)
  rcases (γ t).2.2 q₀ with (hx | hx) | hx
  · simp only [hx] at ht; norm_num at ht
  · simp only [Set.mem_singleton_iff] at hx; simp only [hx] at ht; norm_num at ht
  · exact hx

end Interval

end BredonSanity

namespace BredonSanity

section Triple

variable {C : Type*} [Category C] [Abelian C] {A B D : C} (a : A ⟶ B) (b : B ⟶ D)

/-- The short complex `B/A → D/A → D/B` of two composable maps `a : A ⟶ B`, `b : B ⟶ D`: for
monomorphisms, the relative chains of a triple. -/
noncomputable abbrev tripleSc : ShortComplex C :=
  ShortComplex.mk (cokernel.map a (a ≫ b) (𝟙 A) b (Category.id_comp _).symm)
    (cokernel.map (a ≫ b) b a (𝟙 D) (Category.comp_id _))
    (coequalizer.hom_ext (by
      simp only [coequalizer_as_cokernel, cokernel.π_desc_assoc, Category.assoc, cokernel.π_desc,
        Category.id_comp, cokernel.condition, comp_zero]))

/-- The first map of the triple is induced by `b`. -/
theorem tripleSc_π_f : cokernel.π a ≫ (tripleSc a b).f = b ≫ cokernel.π (a ≫ b) := by
  simp only [tripleSc, cokernel.map, cokernel.π_desc]

/-- The second map of the triple is the quotient map `D/A → D/B`. -/
theorem tripleSc_π_g : cokernel.π (a ≫ b) ≫ (tripleSc a b).g = cokernel.π b := by
  simp only [tripleSc, cokernel.map, Category.id_comp, cokernel.π_desc]

/-- `B/A → D/A → D/B` is exact: `D/B` is the cokernel of `B/A → D/A`. -/
theorem tripleSc_exact : (tripleSc a b).Exact := by
  refine ShortComplex.exact_of_g_is_cokernel _ (CokernelCofork.IsColimit.ofπ _ _
    (fun t ht => cokernel.desc b (cokernel.π (a ≫ b) ≫ t) ?_) ?_ ?_)
  · rw [← Category.assoc, ← tripleSc_π_f, Category.assoc, ht, comp_zero]
  · intro T t ht
    refine coequalizer.hom_ext ?_
    rw [← Category.assoc, tripleSc_π_g]
    exact cokernel.π_desc _ _ _
  · intro T t ht m hm
    refine coequalizer.hom_ext ?_
    change cokernel.π b ≫ m = cokernel.π b ≫ _
    rw [cokernel.π_desc, ← hm, ← Category.assoc, tripleSc_π_g]

/-- For monomorphisms `a`, `b`, the map `B/A → D/A` is a monomorphism. -/
theorem tripleSc_mono_f [Mono a] [Mono b] : Mono (tripleSc a b).f := by
  rw [Preadditive.mono_iff_cancel_zero]
  intro Z z hz
  have he : Epi (pullback.fst z (cokernel.π a)) := inferInstance
  have hy : (pullback.snd z (cokernel.π a) ≫ b) ≫ cokernel.π (a ≫ b) = 0 := by
    rw [Category.assoc, ← tripleSc_π_f, ← Category.assoc, ← pullback.condition, Category.assoc,
      hz, comp_zero]
  have : Mono (ShortComplex.cokernelSequence (a ≫ b)).f := mono_comp a b
  have hex := ShortComplex.cokernelSequence_exact (a ≫ b)
  obtain ⟨x, hx⟩ : ∃ x, x ≫ (a ≫ b) = pullback.snd z (cokernel.π a) ≫ b :=
    ⟨hex.lift _ hy, hex.lift_f _ hy⟩
  have hxa : x ≫ a = pullback.snd z (cokernel.π a) := by
    rw [← cancel_mono b, Category.assoc, hx]
  rw [← cancel_epi (pullback.fst z (cokernel.π a)), comp_zero, pullback.condition, ← hxa,
    Category.assoc, cokernel.condition, comp_zero]

/-- The map `D/A → D/B` is an epimorphism. -/
theorem tripleSc_epi_g : Epi (tripleSc a b).g :=
  have : Epi (cokernel.π b) := coequalizer.π_epi
  epi_of_epi_fac (tripleSc_π_g a b)

/-- For monomorphisms `a`, `b`, `0 → B/A → D/A → D/B → 0` is short exact. -/
theorem tripleSc_shortExact [Mono a] [Mono b] : (tripleSc a b).ShortExact :=
  have := tripleSc_mono_f a b
  have := tripleSc_epi_g a b
  ShortComplex.ShortExact.mk' (tripleSc_exact a b) inferInstance inferInstance

end Triple

section CellularTriple

variable {G : Type u} [Group G] {X : Type u} [TopologicalSpace X] [MulAction G X]

/-- Evaluation at `G/H` commutes with homology: `Cₙ(X, A)(G/H)` is isomorphic (a `Nonempty`
isomorphism is stated) to the relative singular homology
`Hₙ((Xⁿ ∪ A)^H, (X^{n-1} ∪ A)^H; ℤ)` of the pair of spaces at `G/H` (`X^{-1} = ∅`), computed as
the homology of the cokernel of Mathlib's singular chains of the inclusion. -/
theorem bredonCellularChains_X_obj_iso (A : SubMulAction G X) (skel : ℕ →o SubMulAction G X)
    (n : ℕ) (h : (Nat.casesOn n A fun k => skel k ⊔ A : SubMulAction G X) ≤ skel n ⊔ A)
    (H : (OrbitCategory G)ᵒᵖ) :
    Nonempty (((A.bredonCellularChains skel).X n).obj H ≅
      (cokernel (((AlgebraicTopology.singularChainComplexFunctor AddCommGrpCat.{u}).obj
        (AddCommGrpCat.of (ULift.{u} ℤ))).map
          ((SubMulAction.orbitFixedPoints.map (homOfLE h)).app H))).homology n) := by
  let E := (evaluation (OrbitCategory G)ᵒᵖ AddCommGrpCat.{u}).obj H
  let i := singularChains.map (SubMulAction.orbitFixedPoints.map (homOfLE h))
  let EC := E.mapHomologicalComplex (ComplexShape.down ℕ)
  let e₁ : ((A.bredonCellularChains skel).X n).obj H ≅ ((EC.obj (cokernel i)).sc n).homology :=
    (((cokernel i).sc n).mapHomologyIso E).symm
  let e₂ : EC.obj (cokernel i) ≅ cokernel (EC.map i) := PreservesCokernel.iso EC i
  exact ⟨e₁ ≪≫ (HomologicalComplex.homologyFunctor _ _ n).mapIso e₂⟩

/-- The relative chains of the triple `(Xⁿ⁺¹ ∪ A, Xⁿ ∪ A, X^{n-1} ∪ A)` of fixed-point diagrams
form a short exact sequence `0 → C(L₁, L₀) → C(L₂, L₀) → C(L₂, L₁) → 0`. -/
theorem bredonCellularChains_triple_shortExact (A : SubMulAction G X)
    (skel : ℕ →o SubMulAction G X) (n : ℕ)
    (h₀ : (Nat.casesOn n A fun k => skel k ⊔ A : SubMulAction G X) ≤ skel n ⊔ A)
    (h₁ : skel n ⊔ A ≤ skel (n + 1) ⊔ A) :
    (tripleSc (singularChains.map (SubMulAction.orbitFixedPoints.map (homOfLE h₀)))
      (singularChains.map (SubMulAction.orbitFixedPoints.map (homOfLE h₁)))).ShortExact := by
  have hm : ∀ {a b : SubMulAction G X} (h : a ≤ b),
      Mono (singularChains.map (SubMulAction.orbitFixedPoints.map (homOfLE h))) := fun h =>
    HomologicalComplex.mono_of_mono_f _ fun k => (NatTrans.mono_iff_mono_app _).2 fun H => by
      have : Mono ((SubMulAction.orbitFixedPoints.map (homOfLE h)).app H) :=
        (TopCat.mono_iff_injective _).2 fun a b e => by
          exact Subtype.ext (congrArg (·.1) e :)
      change Mono ((((AlgebraicTopology.singularChainComplexFunctor _).obj _).map _).f k)
      infer_instance
  have := hm h₀
  have := hm h₁
  exact tripleSc_shortExact _ _

/-- The differential `dₙ₊₁` of `C_*(X, A)`, the boundary `δ` of the pair `(L₂, L₁)` followed by
the quotient `Hₙ(L₁) → Hₙ(L₁, L₀)`, is the connecting map of the short exact sequence of the
triple `(L₂, L₁, L₀) = (Xⁿ⁺¹ ∪ A, Xⁿ ∪ A, X^{n-1} ∪ A)`. -/
theorem bredonCellularChains_d_eq_triple_δ (A : SubMulAction G X)
    (skel : ℕ →o SubMulAction G X) (n : ℕ)
    (h₀ : (Nat.casesOn n A fun k => skel k ⊔ A : SubMulAction G X) ≤ skel n ⊔ A)
    (h₁ : skel n ⊔ A ≤ skel (n + 1) ⊔ A)
    (hT : (tripleSc (singularChains.map (SubMulAction.orbitFixedPoints.map (homOfLE h₀)))
      (singularChains.map (SubMulAction.orbitFixedPoints.map (homOfLE h₁)))).ShortExact) :
    (A.bredonCellularChains skel).d (n + 1) n = hT.δ (n + 1) n rfl := by
  let a := singularChains.map (SubMulAction.orbitFixedPoints.map (homOfLE h₀))
  let b := singularChains.map (SubMulAction.orbitFixedPoints.map (homOfLE h₁))
  have hS : (ShortComplex.cokernelSequence b).ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.cokernelSequence_exact _)
      (HomologicalComplex.mono_of_mono_f _ fun k => (NatTrans.mono_iff_mono_app _).2 fun H => by
        have : Mono ((SubMulAction.orbitFixedPoints.map (homOfLE h₁)).app H) :=
          (TopCat.mono_iff_injective _).2 fun a b e => by
            exact Subtype.ext (congrArg (·.1) e :)
        change Mono ((((AlgebraicTopology.singularChainComplexFunctor _).obj _).map _).f k)
        infer_instance) inferInstance
  let ψ : ShortComplex.cokernelSequence b ⟶ tripleSc a b :=
    { τ₁ := cokernel.π a
      τ₂ := cokernel.π (a ≫ b)
      τ₃ := 𝟙 _
      comm₁₂ := tripleSc_π_f a b
      comm₂₃ := (tripleSc_π_g a b).trans (Category.comp_id _).symm }
  have e := HomologicalComplex.HomologySequence.δ_naturality ψ hS hT (n + 1) n rfl
  have e' : hS.δ (n + 1) n rfl ≫ HomologicalComplex.homologyMap (cokernel.π a) n =
      hT.δ (n + 1) n rfl := by
    refine e.trans ?_
    erw [HomologicalComplex.homologyMap_id]
    exact Category.id_comp _
  refine Eq.trans ?_ e'
  simp only [SubMulAction.bredonCellularChains, ChainComplex.of_d]
  rfl

end CellularTriple

end BredonSanity

end
