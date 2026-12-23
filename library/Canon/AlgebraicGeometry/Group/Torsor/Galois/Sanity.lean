import Canon.AlgebraicGeometry.Group.Torsor.Galois
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.CategoryTheory.Sites.LocallyBijective
import Mathlib.CategoryTheory.Sites.SubcanonicalOver
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Opposite AlgebraicGeometry
open scoped MonObj

noncomputable section

/-- A group is a right torsor under itself, acting by right multiplication `x ↦ x g`.
Catalogue: nt-def-torsor-principal-homogeneous-space. -/
theorem MulAction.isRightTorsor_self (G : Type*) [Group G] : MulAction.IsRightTorsor G G :=
  ⟨⟨1⟩, fun x y => ⟨x⁻¹ * y, by simp only [op_smul_eq_mul, mul_inv_cancel_left],
    fun g hg => by simp only [op_smul_eq_mul] at hg; rw [← hg, inv_mul_cancel_left]⟩⟩

/-- Degenerate case: the empty set is not a torsor (torsors are nonempty).
Catalogue: nt-def-torsor-principal-homogeneous-space. -/
theorem MulAction.not_isRightTorsor_of_isEmpty (G X : Type*) [Group G] [MulAction Gᵐᵒᵖ X]
    [IsEmpty X] : ¬ MulAction.IsRightTorsor G X :=
  fun h => h.1.elim isEmptyElim

/-- Non-instance: a point acted on by a nontrivial group is a homogeneous space but not a torsor
(the action is transitive, not free).
Catalogue: nt-def-torsor-principal-homogeneous-space. -/
theorem MulAction.not_isRightTorsor_of_subsingleton (G X : Type*) [Group G] [Nontrivial G]
    [MulAction Gᵐᵒᵖ X] [Subsingleton X] : ¬ MulAction.IsRightTorsor G X := by
  rintro ⟨⟨x⟩, h⟩
  obtain ⟨g, -, hg⟩ := h x x
  obtain ⟨a, b, hab⟩ := exists_pair_ne G
  exact hab ((hg a (Subsingleton.elim _ _)).trans (hg b (Subsingleton.elim _ _)).symm)

attribute [local instance] RightActObj.regular

namespace CategoryTheory

variable {C : Type*} [Category C] [CartesianMonoidalCategory C]

/-- The trivial right action `x g = x`. -/
abbrev RightActObj.trivial (M X : C) [MonObj M] : RightActObj M X where
  act := fst X M
  act_one x := lift_fst _ _
  act_mul x g h := by simp only [lift_fst]

/-- The inverse of the inverse torsor is the torsor: `(T⁻¹)⁻¹` has the right action of `T`.
Catalogue: nt-con-inverse-torsor-2. -/
theorem ModObj.toRightActObjInv_toModObjInv_act {G T : C} [GrpObj G] [RightActObj G T] :
    (letI := RightActObj.toModObjInv (G := G) (T := T);
      ModObj.toRightActObjInv (G := G) (T := T)).act = RightActObj.act (M := G) (X := T) := by
  change lift (snd T G)⁻¹ (fst T G) ≫ lift (snd G T) (fst G T)⁻¹ ≫ RightActObj.act = _
  rw [comp_lift_assoc, lift_snd, GrpObj.comp_inv, lift_fst, inv_inv, lift_fst_snd,
    Category.id_comp]

/-- The action of the trivial torsor on points is multiplication. -/
theorem RightActObj.regular_act {M T : C} [MonObj M] (x g : T ⟶ M) :
    lift x g ≫ RightActObj.act (M := M) (X := M) = x * g :=
  rfl

/-- The left action `g · t = t g⁻¹` of the inverse of the trivial torsor sends `1` to `g⁻¹`.
Catalogue: nt-con-inverse-torsor-2. -/
theorem RightActObj.toModObjInv_regular_smul_one {G Z : C} [GrpObj G] (g : Z ⟶ G) :
    letI := RightActObj.toModObjInv (G := G) (T := G)
    lift g (1 : Z ⟶ G) ≫ γ[G, G] = g⁻¹ := by
  change lift g 1 ≫ lift (snd G G) (fst G G)⁻¹ ≫ RightActObj.act = g⁻¹
  rw [comp_lift_assoc, lift_snd, GrpObj.comp_inv, lift_fst, RightActObj.regular_act, one_mul]

/-- The right action `t · g = g⁻¹ t` of the inverse of the left-regular torsor sends `1` to `g⁻¹`.
Catalogue: nt-con-inverse-torsor-2. -/
theorem ModObj.toRightActObjInv_regular_one_act {G Z : C} [GrpObj G] (g : Z ⟶ G) :
    letI := ModObj.regular G
    lift (1 : Z ⟶ G) g ≫ (ModObj.toRightActObjInv (G := G) (T := G)).act = g⁻¹ := by
  change lift 1 g ≫ lift (snd G G)⁻¹ (fst G G) ≫ μ = g⁻¹
  rw [comp_lift_assoc, GrpObj.comp_inv, lift_snd, lift_fst, ← Hom.mul_def, mul_one]

end CategoryTheory

namespace AlgebraicGeometry

section GaloisAct

variable {k L : Type u} [CommRing k] [CommRing L] [Algebra k L]

/-- The Galois action on `L`-points is a left action: `Spec(σ τ) = Spec(σ) ≫ Spec(τ)`, so that
`(σ τ) x = σ (τ x)` for `σ x = Spec(σ) ≫ x`.
Catalogue: nt-con-cocycle-associated-to-a-torsor. -/
theorem galoisAct_mul (σ τ : L ≃ₐ[k] L) :
    galoisAct (σ * τ) = galoisAct σ ≫ galoisAct τ := by
  ext1
  change Spec.map _ = Spec.map _ ≫ Spec.map _
  rw [← Spec.map_comp]
  rfl

/-- The Galois action on `L`-points is faithful: `σ ↦ Spec(σ)` is injective, so `galoisAct σ` is
not the identity for `σ ≠ 1`.
Catalogue: nt-con-cocycle-associated-to-a-torsor. -/
theorem galoisAct_injective : Function.Injective (galoisAct (k := k) (L := L)) := by
  intro σ τ e
  have e₁ := Spec.map_injective (congrArg CommaMorphism.left e)
  ext a
  exact congrArg (fun f => f a) (congrArg CommRingCat.Hom.hom e₁)

end GaloisAct

/-- `Spec` of a `k`-algebra map `L →ₐ[k] L'`, a morphism `Spec L' ⟶ Spec L` over `k`. -/
def specOverHom {k L L' : Type u} [CommRing k] [CommRing L] [CommRing L'] [Algebra k L]
    [Algebra k L'] (f : L →ₐ[k] L') : specOver k L' ⟶ specOver k L :=
  Over.homMk (Spec.map (CommRingCat.ofHom f.toRingHom)) <| (Spec.map_comp _ _).symm.trans <|
    congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun x => f.commutes x))

namespace Scheme

variable {S : Scheme.{u}}

/-- The shear of the trivial torsor followed by `(x, y) ↦ (x, x⁻¹ y)` is the identity. -/
theorem shear_regular_hom_inv (G : Over S) [GrpObj G] :
    lift (fst G G) (RightActObj.act (M := G) (X := G)) ≫
      lift (fst G G) ((fst G G)⁻¹ * snd G G) = 𝟙 (G ⊗ G) := by
  rw [show RightActObj.act (M := G) (X := G) = fst G G * snd G G from MonObj.mul_eq_mul G]
  ext <;> simp only [Over.tensorObj_left, comp_lift, lift_fst, lift_snd, MonObj.comp_mul,
    GrpObj.comp_inv, inv_mul_cancel_left, lift_fst_snd, Category.id_comp, Over.fst_left,
    Over.snd_left]

/-- `(x, y) ↦ (x, x⁻¹ y)` followed by the shear of the trivial torsor is the identity. -/
theorem shear_regular_inv_hom (G : Over S) [GrpObj G] :
    lift (fst G G) ((fst G G)⁻¹ * snd G G) ≫
      lift (fst G G) (RightActObj.act (M := G) (X := G)) = 𝟙 (G ⊗ G) := by
  rw [show RightActObj.act (M := G) (X := G) = fst G G * snd G G from MonObj.mul_eq_mul G]
  ext <;> simp only [Over.tensorObj_left, comp_lift, lift_fst, lift_snd, MonObj.comp_mul,
    mul_inv_cancel_left, lift_fst_snd, Category.id_comp, Over.fst_left, Over.snd_left]

/-- The trivial torsor `G`, with right translation, is a `G`-torsor.
Catalogue: nt-con-trivial-torsor. -/
theorem isTorsor_regular (G : Over S) [GrpObj G] : IsTorsor G G where
  isIso_shear := ⟨⟨_, shear_regular_hom_inv G, shear_regular_inv_hom G⟩⟩
  generate_mem_fpqcTopology := by
    have : IsSplitEpi G.hom := IsSplitEpi.mk' ⟨η[G].left, Over.w η[G]⟩
    rw [Sieve.generate_of_singleton_isSplitEpi]
    exact fpqcTopology.top_mem S

/-- In the trivial torsor the point `x⁻¹ y` carries `x` to `y`: `x (x⁻¹ y) = y`.
Catalogue: nt-con-trivial-torsor. -/
theorem regular_act_inv_mul (G T : Over S) [GrpObj G] (x y : T ⟶ G) :
    lift x (x⁻¹ * y) ≫ RightActObj.act (M := G) (X := G) = y := by
  rw [RightActObj.regular_act, mul_inv_cancel_left]

variable {k : Type u} [Field k]

/-- The trivial torsor `G` over `k` is a homogeneous space of `G` (at the point `1` the
orbit map is the identity of `G_{k_s}`).
Catalogue: nt-def-homogeneous-space-2. -/
theorem isHomogeneousSpace_regular (G : Over (Spec (.of k))) [GrpObj G] :
    IsHomogeneousSpace G G := by
  refine ⟨1, ?_⟩
  rw [RightActObj.regular_act, MonObj.comp_one, one_mul, lift_fst_snd, Over.id_left]
  infer_instance

/-- The point `Spec k` with the trivial action of any `G` is a homogeneous space: the orbit map
`G_{k_s} → Spec k_s` has a section, though it is an isomorphism only for trivial `G`.
Catalogue: nt-def-homogeneous-space-2. -/
theorem isHomogeneousSpace_point (G : Over (Spec (.of k))) [GrpObj G] :
    letI := RightActObj.trivial G (𝟙_ (Over (Spec (.of k))))
    IsHomogeneousSpace G (𝟙_ _) := by
  let := RightActObj.trivial G (𝟙_ (Over (Spec (.of k))))
  refine ⟨toUnit _, ?_⟩
  set K := specOver k (SeparableClosure k)
  set f := lift (lift (snd G K ≫ toUnit _) (fst G K) ≫ RightActObj.act) (snd G K)
  have hs : lift (toUnit _ ≫ η[G]) (snd (𝟙_ _) K) ≫ f = 𝟙 _ := by
    apply CartesianMonoidalCategory.hom_ext
    · exact toUnit_unique _ _
    · simp only [f, comp_toUnit, comp_lift, lift_snd, Category.id_comp]
  have : Surjective (lift (toUnit _ ≫ η[G]) (snd (𝟙_ _) K) ≫ f).left := by
    rw [hs, Over.id_left]; infer_instance
  rw [Over.comp_left] at this
  exact Surjective.of_comp (lift (toUnit _ ≫ η[G]) (snd (𝟙_ _) K)).left f.left

/-- Degenerate case: an empty scheme is not a homogeneous space, whatever the action (it has no
`k_s`-point).
Catalogue: nt-def-homogeneous-space-2. -/
theorem not_isHomogeneousSpace_of_isEmpty (G X : Over (Spec (.of k))) [GrpObj G]
    [RightActObj G X] [IsEmpty X.left] : ¬ IsHomogeneousSpace G X := by
  rintro ⟨x, -⟩
  have : Nonempty (Spec (.of (SeparableClosure k))) := inferInstance
  exact isEmptyElim (x.left this.some)

/-- Non-instance: the trivial group acting trivially on `X = Spec (k × k)` is not a homogeneous
space, though `X` has `k_s`-points: the orbit map at `x ∈ X(k_s)` is the section
`Spec k_s → X_{k_s}` of `x`, which misses one of the two points of `X_{k_s}` above `Spec k_s`.
Catalogue: nt-def-homogeneous-space-2. -/
theorem not_isHomogeneousSpace_unit_specProd :
    letI := RightActObj.trivial (𝟙_ (Over (Spec (.of k)))) (specOver k (k × k))
    ¬ IsHomogeneousSpace (𝟙_ (Over (Spec (.of k)))) (specOver k (k × k)) := by
  let := RightActObj.trivial (𝟙_ (Over (Spec (.of k)))) (specOver k (k × k))
  rintro ⟨x, hx⟩
  have : Subsingleton (specOver k (SeparableClosure k)).left :=
    inferInstanceAs (Subsingleton (Spec (.of (SeparableClosure k))))
  have hy (f : k × k →ₐ[k] SeparableClosure k) (q : (specOver k (SeparableClosure k)).left) :
      (specOverHom f).left q = x.left q := by
    obtain ⟨r, hr⟩ := hx.surj ((lift (specOverHom f) (𝟙 _)).left q)
    have e := congrArg (fst (specOver k (k × k)) (specOver k (SeparableClosure k))).left hr
    rw [← Scheme.Hom.comp_apply, ← Over.comp_left, lift_fst, ← Scheme.Hom.comp_apply,
      ← Over.comp_left, lift_fst] at e
    rw [← e, show (RightActObj.act : specOver k (k × k) ⊗ 𝟙_ (Over (Spec (.of k))) ⟶ _) =
      fst _ _ from rfl, lift_fst, Over.comp_left, Scheme.Hom.comp_apply, Subsingleton.elim
      ((snd (𝟙_ (Over (Spec (.of k)))) (specOver k (SeparableClosure k))).left r) q]
  let f₁ := (Algebra.ofId k (SeparableClosure k)).comp (AlgHom.fst k k k)
  let f₂ := (Algebra.ofId k (SeparableClosure k)).comp (AlgHom.snd k k k)
  let q : (specOver k (SeparableClosure k)).left :=
    (inferInstance : Nonempty (Spec (.of (SeparableClosure k)))).some
  have e : PrimeSpectrum.comap f₁.toRingHom q = PrimeSpectrum.comap f₂.toRingHom q :=
    (hy f₁ q).trans (hy f₂ q).symm
  have h₁ : ((1, 0) : k × k) ∉ (PrimeSpectrum.comap f₁.toRingHom q).asIdeal := by
    change f₁ (1, 0) ∉ q.asIdeal
    simp only [f₁, AlgHom.comp_apply, AlgHom.fst_apply, map_one]
    exact (Ideal.ne_top_iff_one _).1 q.isPrime.ne_top
  have h₂ : ((1, 0) : k × k) ∈ (PrimeSpectrum.comap f₂.toRingHom q).asIdeal := by
    change f₂ (1, 0) ∈ q.asIdeal
    simp only [f₂, AlgHom.comp_apply, AlgHom.snd_apply, map_zero, Ideal.zero_mem]
  exact h₁ (e ▸ h₂)

/-- A torsor with a `k_s`-point `x` is a homogeneous space: the orbit map at `x` is an isomorphism,
the base change of the shear `(y, g) ↦ (y, y g)` along `x`.
Catalogue: nt-def-homogeneous-space-2. -/
theorem isHomogeneousSpace_of_isTorsor_of_point (G X : Over (Spec (.of k))) [GrpObj G]
    [RightActObj G X] [IsTorsor G X] (x : specOver k (SeparableClosure k) ⟶ X) :
    IsHomogeneousSpace G X := by
  have := IsTorsor.isIso_shear (Λ := G) (P := X)
  set K := specOver k (SeparableClosure k)
  set sh := lift (fst X G) (RightActObj.act (M := G) (X := X))
  have h₁ : inv sh ≫ fst X G = fst X X := by rw [IsIso.inv_comp_eq, lift_fst]
  have h₂ : inv sh ≫ RightActObj.act (M := G) (X := X) = snd X X := by
    rw [IsIso.inv_comp_eq, lift_snd]
  refine ⟨x, ?_⟩
  set o := lift (lift (snd G K ≫ x) (fst G K) ≫ RightActObj.act (M := G) (X := X)) (snd G K)
  let i : X ⊗ K ⟶ G ⊗ K := lift (lift (snd X K ≫ x) (fst X K) ≫ inv sh ≫ snd X G) (snd X K)
  have hoi : o ≫ i = 𝟙 _ := by
    have e : o ≫ lift (snd X K ≫ x) (fst X K) = lift (snd G K ≫ x) (fst G K) ≫ sh := by
      simp only [o, sh, comp_lift, lift_snd_assoc, lift_fst]
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, ← Category.assoc, e, Category.assoc, IsIso.hom_inv_id_assoc,
        lift_snd, Category.id_comp]
    · rw [Category.assoc, lift_snd, lift_snd, Category.id_comp]
  have hio : i ≫ o = 𝟙 _ := by
    have e : lift (snd X K ≫ x) (i ≫ fst G K) =
        lift (snd X K ≫ x) (fst X K) ≫ inv sh := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [lift_fst, Category.assoc, h₁, lift_fst]
      · rw [lift_snd, lift_fst, Category.assoc]
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, comp_lift_assoc, ← Category.assoc i, lift_snd, e,
        Category.assoc, h₂, lift_snd, Category.id_comp]
    · rw [Category.assoc, lift_snd, lift_snd, Category.id_comp]
  have : IsIso o := ⟨⟨i, hoi, hio⟩⟩
  have : IsIso o.left := inferInstanceAs (IsIso ((Over.forget _).map o))
  infer_instance

attribute [local instance] isTorsor_regular

/-- The cocycle of the trivial torsor at `x ∈ G(L)` is the coboundary `σ ↦ x⁻¹ σ(x)`.
Catalogue: nt-con-cocycle-associated-to-a-torsor. -/
theorem IsTorsor.cocycle_regular {L : Type u} [CommRing L] [Algebra k L]
    (G : Over (Spec (.of k))) [GrpObj G] (x : specOver k L ⟶ G) (σ : L ≃ₐ[k] L) :
    IsTorsor.cocycle G x σ = x⁻¹ * (galoisAct σ ≫ x) := by
  have : IsIso (lift (fst G G) (RightActObj.act : G ⊗ G ⟶ G)) := (isTorsor_regular G).isIso_shear
  show lift x (galoisAct σ ≫ x) ≫ inv (lift (fst G G) RightActObj.act) ≫ snd G G = _
  rw [IsIso.inv_eq_of_hom_inv_id (shear_regular_hom_inv G), lift_snd, MonObj.comp_mul,
    GrpObj.comp_inv, lift_fst, lift_snd]

/-- Degenerate case: the cocycle of the trivial torsor at its rational point `1` is trivial.
Catalogue: nt-con-cocycle-associated-to-a-torsor. -/
theorem IsTorsor.cocycle_regular_one {L : Type u} [CommRing L] [Algebra k L]
    (G : Over (Spec (.of k))) [GrpObj G] (σ : L ≃ₐ[k] L) :
    IsTorsor.cocycle G (1 : specOver k L ⟶ G) σ = 1 := by
  rw [IsTorsor.cocycle_regular, MonObj.comp_one, inv_one, one_mul]

section CocycleMul

variable {R L : Type u} [CommRing R] [CommRing L] [Algebra R L] {G P : Over (Spec (.of R))}
  [GrpObj G] [RightActObj G P] [IsTorsor G P]

/-- In a torsor, `y g = y h` forces `g = h`. -/
theorem IsTorsor.act_cancel {U : Over (Spec (.of R))} (y : U ⟶ P) {g h : U ⟶ G}
    (e : lift y g ≫ RightActObj.act = lift y h ≫ RightActObj.act) : g = h := by
  have := IsTorsor.isIso_shear (Λ := G) (P := P)
  have : lift y g ≫ lift (fst P G) RightActObj.act = lift y h ≫ lift (fst P G) RightActObj.act := by
    rw [comp_lift, comp_lift, lift_fst, lift_fst, e]
  simpa only [lift_snd] using congrArg (· ≫ snd P G) ((cancel_mono _).1 this)

/-- The cocycle satisfies `σ x = x g_σ`. -/
theorem IsTorsor.cocycle_spec (x : specOver R L ⟶ P) (σ : L ≃ₐ[R] L) :
    lift x (IsTorsor.cocycle G x σ) ≫ RightActObj.act = galoisAct σ ≫ x := by
  have := IsTorsor.isIso_shear (Λ := G) (P := P)
  set sh := lift (fst P G) (RightActObj.act (M := G) (X := P))
  have h₁ : inv sh ≫ fst P G = fst P P := by rw [IsIso.inv_comp_eq, lift_fst]
  have h₂ : inv sh ≫ RightActObj.act (M := G) (X := P) = snd P P := by
    rw [IsIso.inv_comp_eq, lift_snd]
  have e : lift x (IsTorsor.cocycle G x σ) = lift x (galoisAct σ ≫ x) ≫ inv sh := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [lift_fst, Category.assoc, h₁, lift_fst]
    · rw [lift_snd, Category.assoc]; rfl
  rw [e, Category.assoc, h₂, lift_snd]

/-- The cocycle condition `g_{στ} = g_σ σ(g_τ)`, with `σ(g) = Spec(σ) ≫ g`: `σ ↦ g_σ` is a
1-cocycle for the left Galois action on points.
Catalogue: nt-con-cocycle-associated-to-a-torsor. -/
theorem IsTorsor.cocycle_mul (x : specOver R L ⟶ P) (σ τ : L ≃ₐ[R] L) :
    IsTorsor.cocycle G x (σ * τ) =
      IsTorsor.cocycle G x σ * (galoisAct σ ≫ IsTorsor.cocycle G x τ) := by
  apply IsTorsor.act_cancel x
  rw [IsTorsor.cocycle_spec, RightActObj.act_mul, IsTorsor.cocycle_spec, galoisAct_mul,
    Category.assoc, ← IsTorsor.cocycle_spec (G := G) x τ, ← Category.assoc, comp_lift]

end CocycleMul

attribute [local instance] ModObj.regular in
/-- The trivial torsor `G` is a `G`-`G`-bitorsor, with `G` acting on itself on the left
and on the right by multiplication.
Catalogue: nt-def-bitorsor. -/
theorem isBitorsor_regular (G : Over S) [GrpObj G] : IsBitorsor G G G where
  smul_act g t h := by
    change lift (g * t) h ≫ μ = g * (t * h)
    rw [← Hom.mul_def, mul_assoc]
  isIso_leftSMul := ModObj.isIso_leftSMul_iff.2 fun _ x y =>
    ⟨y * x⁻¹, show y * x⁻¹ * x = y from inv_mul_cancel_right y x, fun m hm => by
      rw [← show m * x = y from hm, mul_inv_cancel_right]⟩
  isTorsor := isTorsor_regular G

/-- The left action of a bitorsor is free: if `G` acts trivially on a `G`-`H`-bitorsor `T`, then
every `g ∈ G(Z)` is `1` as soon as `T(Z)` is nonempty.
Catalogue: nt-def-bitorsor. -/
theorem IsBitorsor.eq_one_of_trivialAction (G H T : Over S) [GrpObj G] [GrpObj H]
    [RightActObj H T] :
    letI := ModObj.trivialAction G T
    IsBitorsor G H T → ∀ {Z : Over S} (g : Z ⟶ G) (_ : Z ⟶ T), g = 1 := by
  let := ModObj.trivialAction G T
  intro hb Z g t
  obtain ⟨m, -, hm⟩ := ModObj.isIso_leftSMul_iff.1 hb.isIso_leftSMul Z t t
  exact (hm g (lift_snd g t)).trans (hm 1 (lift_snd 1 t)).symm

/-- The class of `(x g, t)` in `X ×^G P` is that of `(x, g t)`.
Catalogue: nt-con-contracted-product. -/
theorem contractedProductPresheaf_mk_act (G X P : Over S) [GrpObj G] [RightActObj G X]
    [ModObj G P] {U : Over S} (x : U ⟶ X) (g : U ⟶ G) (t : U ⟶ P) :
    (Quot.mk _ (lift x g ≫ RightActObj.act (M := G) (X := X), t) :
      (contractedProductPresheaf G X P).obj (op U)) = Quot.mk _ (x, g • t) :=
  Eq.symm (Quot.sound ⟨g, rfl, rfl⟩)

section Regular

attribute [local instance] ModObj.regular

/-- The quotient map `[x, g] ↦ x g` of `X ×^G G` to `X`, for the trivial left torsor `G`. -/
def contractedProductRegularπ (G X : Over S) [GrpObj G] [RightActObj G X] :
    contractedProductPresheaf G X G ⟶ yoneda.obj X where
  app U := TypeCat.ofHom <| Quot.lift
    (fun p => lift p.1 p.2 ≫ RightActObj.act (M := G) (X := X)) fun p q ⟨g, h₁, h₂⟩ => by
      change lift p.1 p.2 ≫ RightActObj.act (M := G) (X := X) =
        lift q.1 q.2 ≫ RightActObj.act (M := G) (X := X)
      rw [h₁, h₂]; exact RightActObj.act_mul p.1 g q.2
  naturality U V f := ConcreteCategory.hom_ext _ _ fun y => by
    obtain ⟨x⟩ := y
    change lift (f.unop ≫ x.1) (f.unop ≫ x.2) ≫ RightActObj.act (M := G) (X := X) =
      f.unop ≫ lift x.1 x.2 ≫ RightActObj.act (M := G) (X := X)
    rw [comp_lift_assoc]

/-- The quotient map `[x, g] ↦ x g` of `X ×^G G` is bijective on every `U`. -/
theorem contractedProductRegularπ_bijective (G X : Over S) [GrpObj G] [RightActObj G X]
    (U : (Over S)ᵒᵖ) : Function.Bijective ((contractedProductRegularπ G X).app U) := by
  have hmk (a : U.unop ⟶ X) (b : U.unop ⟶ G) :
      (Quot.mk _ (a, b) : (contractedProductPresheaf G X G).obj U) =
        Quot.mk _ (lift a b ≫ RightActObj.act (M := G) (X := X), 1) :=
    Quot.sound ⟨b, rfl, (mul_one b).symm⟩
  refine ⟨?_, fun x => ⟨Quot.mk _ (x, 1), RightActObj.act_one x⟩⟩
  rintro ⟨⟨a, b⟩⟩ ⟨⟨c, d⟩⟩ h
  change lift a b ≫ RightActObj.act (M := G) (X := X) =
    lift c d ≫ RightActObj.act (M := G) (X := X) at h
  rw [hmk a b, hmk c d, h]

/-- Agreement: `X ×^G G ≅ X`, `[x, g] ↦ x g`, for the trivial left torsor `G`.
Catalogue: nt-con-contracted-product. -/
theorem exists_contractedProduct_regular (G X : Over S) [GrpObj G] [RightActObj G X] :
    ∃ c : ContractedProduct G X G, c.obj = X :=
  ⟨⟨X, contractedProductRegularπ G X,
    Presheaf.isLocallyInjective_of_injective _ _ fun U =>
      (contractedProductRegularπ_bijective G X U).1,
    Presheaf.isLocallySurjective_of_surjective _ _ fun U =>
      (contractedProductRegularπ_bijective G X U).2⟩, rfl⟩

/-- Uniqueness: every contracted product `X ×^G G` of the trivial left torsor `G` is `X`. Its
quotient map is locally bijective between fppf sheaves (the fppf topology is subcanonical), hence
an isomorphism.
Catalogue: nt-con-contracted-product. -/
theorem ContractedProduct.nonempty_iso_regular (G X : Over S) [GrpObj G] [RightActObj G X]
    (c : ContractedProduct G X G) : Nonempty (c.obj ≅ X) := by
  have : IsIso (contractedProductRegularπ G X) := by
    rw [NatTrans.isIso_iff_isIso_app]
    exact fun U => (isIso_iff_bijective _).2 (contractedProductRegularπ_bijective G X U)
  let e := asIso (contractedProductRegularπ G X)
  have hP : Presheaf.IsSheaf (fppfTopology.over S) (contractedProductPresheaf G X G) :=
    (Presheaf.isSheaf_of_iso_iff e).2 ((fppfTopology.over S).yoneda.obj X).property
  let φ : (⟨_, hP⟩ : Sheaf (fppfTopology.over S) (Type u)) ⟶
      (fppfTopology.over S).yoneda.obj c.obj :=
    ⟨c.π⟩
  have : Sheaf.IsLocallyInjective φ := c.isLocallyInjective
  have : Sheaf.IsLocallySurjective φ := c.isLocallySurjective
  have : IsIso φ := (Sheaf.isLocallyBijective_iff_isIso φ).1 ⟨inferInstance, inferInstance⟩
  have : IsIso c.π := inferInstanceAs (IsIso ((sheafToPresheaf _ _).map φ))
  exact ⟨Yoneda.fullyFaithful.preimageIso ((asIso c.π).symm ≪≫ e)⟩

end Regular

/-- Degenerate case: for the trivial group `1`, `X ×^1 P = X ×_S P`, `[x, t] ↦ (x, t)`.
Catalogue: nt-con-contracted-product. -/
theorem exists_contractedProduct_unit (X P : Over S) [ModObj (𝟙_ (Over S)) P] :
    letI := RightActObj.trivial (𝟙_ (Over S)) X
    ∃ c : ContractedProduct (𝟙_ (Over S)) X P, c.obj = X ⊗ P := by
  let := RightActObj.trivial (𝟙_ (Over S)) X
  have hs {Z : Over S} (g : Z ⟶ 𝟙_ (Over S)) (t : Z ⟶ P) : g • t = t := by
    rw [Subsingleton.elim g 1, one_smul]
  let π : contractedProductPresheaf (𝟙_ (Over S)) X P ⟶ yoneda.obj (X ⊗ P) :=
    { app U := TypeCat.ofHom <| Quot.lift (fun p => lift p.1 p.2) fun p q ⟨g, h₁, h₂⟩ => by
        change lift p.1 p.2 = lift q.1 q.2
        rw [h₁, h₂, hs]
        exact congrArg (lift · q.2) (lift_fst p.1 g).symm
      naturality U V f := ConcreteCategory.hom_ext _ _ fun y => by
        obtain ⟨x⟩ := y
        change lift (f.unop ≫ x.1) (f.unop ≫ x.2) = f.unop ≫ lift x.1 x.2
        rw [comp_lift] }
  refine ⟨⟨X ⊗ P, π, Presheaf.isLocallyInjective_of_injective _ _ fun U => ?_,
    Presheaf.isLocallySurjective_of_surjective _ _ fun U y =>
      ⟨Quot.mk _ (y ≫ fst X P, y ≫ snd X P), lift_comp_fst_snd y⟩⟩, rfl⟩
  rintro ⟨⟨a, b⟩⟩ ⟨⟨c, d⟩⟩ h
  change lift a b = lift c d at h
  have e₁ := congrArg (· ≫ fst X P) h
  have e₂ := congrArg (· ≫ snd X P) h
  simp only [lift_fst, lift_snd] at e₁ e₂
  rw [e₁, e₂]

/-- The multiplicative group `𝔾_m = Spec ℤ[T, T⁻¹]` over `Spec ℤ`, a group object through the
Hopf algebra structure of the Laurent polynomials. -/
abbrev Gm : Over (Spec (.of ℤ)) := (Spec (.of (LaurentPolynomial ℤ))).asOver (Spec (.of ℤ))

attribute [local instance] ModObj.regular in
/-- The trivial `𝔾_m`-`𝔾_m`-bitorsor `𝔾_m` over `Spec ℤ`, by left and right translation.
Original citation: Poonen, Rational Points on Varieties, §5.12.5.1.
See more: Tonini, Stacks of ramified Galois covers, arXiv:1307.1116, §2.3, Definition 2.3.1.
Catalogue: nt-def-bitorsor. -/
theorem isBitorsor_Gm : IsBitorsor Gm Gm Gm :=
  isBitorsor_regular Gm

attribute [local instance] ModObj.regular in
/-- The contracted product `𝔾_m ×^{𝔾_m} 𝔾_m = 𝔾_m` over `Spec ℤ`, `[x, g] ↦ x g`, of the
right and left regular actions.
Original citation: Poonen, Rational Points on Varieties, §6.5.6.3.
See more: Calmès, Fasel, Groupes classiques, arXiv:1401.1992, Définition 2.2.2.9 and Lemme 2.2.2.10;
Gille, Introduction to reductive group schemes over rings.
Catalogue: nt-con-contracted-product. -/
def contractedProduct_Gm : ContractedProduct Gm Gm Gm :=
  (exists_contractedProduct_regular Gm Gm).choose

attribute [local instance] ModObj.regular in
/-- The contracted product `𝔾_m ×^{𝔾_m} 𝔾_m` is `𝔾_m` itself.
Catalogue: nt-con-contracted-product. -/
theorem contractedProduct_Gm_obj : contractedProduct_Gm.obj = Gm :=
  (exists_contractedProduct_regular Gm Gm).choose_spec

/-- Left multiplication `(t, u) ↦ h(u) t` by `h ∈ G(U)`, an equivariant endomorphism of
the trivial torsor. -/
def leftMulEnd (G : Over S) [GrpObj G] {U : Over S} (h : U ⟶ G) : EquivariantEnd G G U :=
  ⟨(snd G U ≫ h) * fst G U, fun t u g => by
    simp only [RightActObj.regular_act, MonObj.comp_mul, lift_fst, lift_snd_assoc, mul_assoc]⟩

/-- For the trivial torsor, `h ↦ (left multiplication by h)` is multiplicative,
`h₁ h₂ ↦ ψ_{h₁} ∘ ψ_{h₂}`: `G^τ` acts on the left of `T`.
Catalogue: nt-con-inner-twist. -/
theorem leftMulEnd_mul (G : Over S) [GrpObj G] {U : Over S} (h₁ h₂ : U ⟶ G) :
    leftMulEnd G (h₁ * h₂) = leftMulEnd G h₁ * leftMulEnd G h₂ := Subtype.ext (by
  change (snd G U ≫ (h₁ * h₂)) * fst G U =
    lift ((snd G U ≫ h₂) * fst G U) (snd G U) ≫ ((snd G U ≫ h₁) * fst G U)
  simp only [MonObj.comp_mul, lift_fst, lift_snd_assoc, mul_assoc])

/-- For the trivial torsor every element of `G^τ(U)` is left multiplication by its value at `1`:
`ψ(t, u) = ψ(1, u) t`, so `G^τ = G`.
Catalogue: nt-con-inner-twist. -/
theorem EquivariantEnd.eq_leftMulEnd (G : Over S) [GrpObj G] {U : Over S}
    (ψ : EquivariantEnd G G U) : ψ = leftMulEnd G (lift 1 (𝟙 U) ≫ ψ.1) := Subtype.ext (by
  have h := ψ.2 (V := G ⊗ U) 1 (snd G U) (fst G U)
  rw [RightActObj.regular_act, RightActObj.regular_act, one_mul, lift_fst_snd,
    Category.id_comp] at h
  change ψ.1 = (snd G U ≫ lift 1 (𝟙 U) ≫ ψ.1) * fst G U
  rw [← Category.assoc, comp_lift, MonObj.comp_one, Category.comp_id]
  exact h)

/-- `G(U) ≃ Aut_G(G_U)`, `h ↦ (left multiplication by h)`, for the trivial torsor. -/
def leftMulEquiv (G : Over S) [GrpObj G] (U : Over S) : (U ⟶ G) ≃* (EquivariantEnd G G U)ˣ := by
  let φ : (U ⟶ G) →* EquivariantEnd G G U :=
    { toFun := leftMulEnd G
      map_one' := Subtype.ext (by
        change (snd G U ≫ 1) * fst G U = fst G U
        rw [MonObj.comp_one, one_mul])
      map_mul' := leftMulEnd_mul G }
  have hφ (h : U ⟶ G) : lift 1 (𝟙 U) ≫ (φ h).1 = h := by
    change lift 1 (𝟙 U) ≫ ((snd G U ≫ h) * fst G U) = h
    rw [MonObj.comp_mul, lift_snd_assoc, lift_fst, Category.id_comp, mul_one]
  refine MulEquiv.ofBijective ((Units.map φ).comp (toUnits (G := U ⟶ G)).toMonoidHom)
    ⟨fun a b e => ?_, fun ψ => ⟨lift 1 (𝟙 U) ≫ ψ.1.1, Units.ext ?_⟩⟩
  · rw [← hφ a, ← hφ b]
    exact congrArg (fun u : (EquivariantEnd G G U)ˣ => lift 1 (𝟙 U) ≫ u.1.1) e
  · exact (EquivariantEnd.eq_leftMulEnd G ψ.1).symm

/-- The functor of points of `G` is `innerTwist G G`, as presheaves of groups. -/
def innerTwistRegularIso (G : Over S) [GrpObj G] : yonedaGrpObj G ≅ innerTwist G G :=
  NatIso.ofComponents (fun U => (leftMulEquiv G U.unop).toGrpIso) fun {U V} f =>
    GrpCat.hom_ext <| MonoidHom.ext fun (h : U.unop ⟶ G) => Units.ext <| Subtype.ext (by
      change (snd G V.unop ≫ (f.unop ≫ h)) * fst G V.unop =
        G ◁ f.unop ≫ ((snd G U.unop ≫ h) * fst G U.unop)
      rw [MonObj.comp_mul, whiskerLeft_snd_assoc, whiskerLeft_fst])

/-- For the trivial torsor, `G^τ ≅ G`: `G` with its own group structure is an inner twist of `G`
by the trivial torsor.
Catalogue: nt-con-inner-twist. -/
theorem exists_innerTwist_regular (G : Over S) [GrpObj G] :
    ∃ c : InnerTwist G G, c.obj = G :=
  ⟨⟨G, innerTwistRegularIso G⟩, rfl⟩

/-- Uniqueness: two group schemes representing `innerTwist G T` are isomorphic.
Catalogue: nt-con-inner-twist. -/
theorem InnerTwist.nonempty_iso (G T : Over S) [GrpObj G] [RightActObj G T]
    (c₁ c₂ : InnerTwist G T) : Nonempty (c₁.obj ≅ c₂.obj) :=
  ⟨Yoneda.fullyFaithful.preimageIso ((yonedaGrpObjRepresentableBy c₁.obj).toIso.symm ≪≫
    Functor.isoWhiskerRight (c₁.iso ≪≫ c₂.iso.symm) (CategoryTheory.forget GrpCat) ≪≫
      (yonedaGrpObjRepresentableBy c₂.obj).toIso)⟩

/-- The inner twist of `𝔾_m` by the trivial torsor `𝔾_m` over `Spec ℤ`: `𝔾_m` itself, every
automorphism of the trivial `𝔾_m`-torsor `𝔾_m` being left multiplication by a unit.
Original citation: Poonen, Rational Points on Varieties, §6.5.6.1.
See more: Česnavičius, Problems about torsors over regular rings, arXiv:2201.06424, §1.2.1; Conrad,
Finiteness theorems for algebraic groups over function fields; Freed, Differential geometry (lecture
notes), Definition 8.2.
Catalogue: nt-con-inner-twist. -/
def innerTwist_Gm : InnerTwist Gm Gm :=
  ⟨Gm, innerTwistRegularIso Gm⟩

/-- `g ∈ G^τ(U)` acts on `t ∈ T(U)` by its automorphism `ψ_g` of `T_U`, `g · t = ψ_g(t)`. -/
theorem InnerTwist.lift_smul {G T : Over S} [GrpObj G] [RightActObj G T] (c : InnerTwist G T)
    {U : Over S} (g : U ⟶ c.obj) (t : U ⟶ T) :
    lift g t ≫ (InnerTwist.modObj c).smul =
      lift t (𝟙 U) ≫ ((c.iso.hom.app (op U)).hom (g : (yonedaGrpObj c.obj).obj (op U))).1.1 := by
  have h := congrArg
    (fun f => (GrpCat.Hom.hom f) (𝟙 c.obj : (yonedaGrpObj c.obj).obj (op c.obj)))
    (c.iso.hom.naturality g.op)
  simp only [GrpCat.hom_comp, MonoidHom.coe_comp] at h
  change lift g t ≫ (β_ c.obj T).hom ≫ _ = _
  rw [show ((c.iso.hom.app (op U)).hom (g : (yonedaGrpObj c.obj).obj (op U))).1.1 = T ◁ g ≫ _
    from congrArg (fun u : (EquivariantEnd G T U)ˣ => u.1.1) h, lift_whiskerLeft_assoc,
    Category.id_comp, lift_braiding_hom_assoc]

/-- For the trivial torsor, `G^τ = G` acts on `T = G` by left multiplication, `g · t = g t`.
Catalogue: nt-con-inner-twist. -/
theorem InnerTwist.modObj_regular_smul (G : Over S) [GrpObj G] :
    (InnerTwist.modObj (⟨G, innerTwistRegularIso G⟩ : InnerTwist G G)).smul = μ := by
  change (β_ G G).hom ≫ ((snd G G ≫ 𝟙 G) * fst G G) = μ
  rw [Category.comp_id, MonObj.comp_mul, braiding_hom_snd, braiding_hom_fst, ← MonObj.mul_eq_mul]

/-- For the trivial torsor the tautological action of `G^τ = G` is `ModObj.regular`. -/
theorem InnerTwist.modObj_regular (G : Over S) [GrpObj G] :
    InnerTwist.modObj (⟨G, innerTwistRegularIso G⟩ : InnerTwist G G) = ModObj.regular G := by
  have h := InnerTwist.modObj_regular_smul G
  revert h
  generalize InnerTwist.modObj (⟨G, innerTwistRegularIso G⟩ : InnerTwist G G) = a
  rintro h
  cases a
  cases h
  rfl

/-- The trivial torsor `G` is a `G^τ`-`G`-bitorsor for the tautological left action of its inner
twist `G^τ = G`: this is the special case `T = G`.
Catalogue: nt-con-inner-twist. -/
theorem isBitorsor_innerTwist_regular (G : Over S) [GrpObj G] :
    letI := InnerTwist.modObj (⟨G, innerTwistRegularIso G⟩ : InnerTwist G G)
    IsBitorsor G G G := by
  rw [InnerTwist.modObj_regular]
  let := ModObj.regular G
  exact isBitorsor_regular G

/-- Degenerate case: the trivial group `1` over `S` is its own inner twist by the trivial torsor.
Catalogue: nt-con-inner-twist. -/
def innerTwist_unit : InnerTwist (𝟙_ (Over S)) (𝟙_ (Over S)) :=
  ⟨𝟙_ _, innerTwistRegularIso _⟩

end Scheme

end AlgebraicGeometry
