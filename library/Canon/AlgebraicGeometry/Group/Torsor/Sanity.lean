import Canon.AlgebraicGeometry.Group.Torsor
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.CategoryTheory.Monoidal.Internal.Types.Grp
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.RingTheory.Coalgebra.MonoidAlgebra

universe v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Opposite
open scoped MonObj

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]

/-- The right regular action `x g = x * g` of a monoid object on itself. -/
abbrev RightActObj.rightRegular (M : C) [MonObj M] : RightActObj M M where
  act := μ
  act_one x := mul_one x
  act_mul x g h := (mul_assoc x g h).symm

attribute [local instance] RightActObj.rightRegular

section Action

variable {M X : C} [MonObj M] [RightActObj M X]

/-- The pointwise unit law gives Goerss's unit diagram: `X ⊗ 𝟙 ⟶ X ⊗ M ⟶ X` is the unitor. -/
theorem RightActObj.whiskerLeft_one_act : X ◁ η[M] ≫ RightActObj.act = (ρ_ X).hom := by
  have h : X ◁ η[M] = lift (fst X (𝟙_ C)) 1 := by
    ext
    · simp
    · simp [Hom.one_def, toUnit_unique (snd X (𝟙_ C)) (toUnit _)]
  rw [h, RightActObj.act_one, rightUnitor_hom]

/-- The pointwise associativity law gives Goerss's associativity diagram
`x (g h) = (x g) h` as morphisms `X ⊗ (M ⊗ M) ⟶ X`. -/
theorem RightActObj.whiskerLeft_mul_act :
    X ◁ μ[M] ≫ RightActObj.act = (α_ X M M).inv ≫ RightActObj.act ▷ M ≫ RightActObj.act := by
  have hμ : X ◁ μ[M] = lift (fst X (M ⊗ M))
      ((snd X (M ⊗ M) ≫ fst M M) * (snd X (M ⊗ M) ≫ snd M M)) := by
    ext <;> simp [Hom.mul_def]
  have hα : (α_ X M M).inv =
      lift (lift (fst X (M ⊗ M)) (snd X (M ⊗ M) ≫ fst M M)) (snd X (M ⊗ M) ≫ snd M M) := by
    ext <;> simp
  rw [hμ, hα, RightActObj.act_mul, ← Category.assoc, lift_whiskerRight]

/-- Degenerate case: restricting along `𝟙 M` gives back the action. -/
theorem RightActObj.comap_id_act :
    (RightActObj.comap (𝟙 M) (X := X)).act = RightActObj.act (M := M) (X := X) := by
  change lift (fst X M) (snd X M ≫ 𝟙 M) ≫ RightActObj.act = RightActObj.act
  rw [Category.comp_id, lift_fst_snd, Category.id_comp]

end Action

/-- Degenerate case: a right action of the trivial monoid `𝟙_ C` on `X` is the right unitor
`X ⊗ 𝟙_ C ⟶ X`; there is exactly one. -/
theorem RightActObj.act_eq_rightUnitor {X : C} [RightActObj (𝟙_ C) X] :
    RightActObj.act (M := 𝟙_ C) (X := X) = (ρ_ X).hom := by
  have h : (1 : X ⊗ 𝟙_ C ⟶ 𝟙_ C) = snd X (𝟙_ C) := toUnit_unique _ _
  rw [rightUnitor_hom, ← RightActObj.act_one (M := 𝟙_ C) (fst X (𝟙_ C)), h, lift_fst_snd,
    Category.id_comp]

section Semidirect

open RightMulDistribModObj

variable {H N : C} [GrpObj H] [GrpObj N] [RightMulDistribModObj H N]

/-- `1^u = 1` for an action by automorphisms. -/
theorem RightMulDistribModObj.one_act' {T : C} (u : T ⟶ H) :
    lift (1 : T ⟶ N) u ≫ RightActObj.act = 1 := by
  have h := RightMulDistribModObj.mul_act (1 : T ⟶ N) 1 u
  rwa [mul_one, eq_comm, mul_eq_left] at h

/-- A `T`-point of `Λ₀ ⋉ H` as an element of `Λ₀(T) ⋊ H(T)`. -/
def toSDP {T : C} (p : T ⟶ (semidirectProduct H N).X) : (T ⟶ N) ⋊[toMulAut H N T] (T ⟶ H) :=
  (semidirectProductRepresentableBy H N).homEquiv p

/-- The group of `T`-points of `Λ₀ ⋉ H` is Mathlib's semidirect product `Λ₀(T) ⋊ H(T)`. -/
theorem toSDP_mul {T : C} (p q : T ⟶ (semidirectProduct H N).X) :
    toSDP (p * q) = toSDP p * toSDP q :=
  ((yonedaGrpObjIsoOfRepresentableBy _ _ (semidirectProductRepresentableBy H N)).hom.app
    (op T)).hom.map_mul p q

/-- Inverses of `T`-points of `Λ₀ ⋉ H` are inverses in `Λ₀(T) ⋊ H(T)`. -/
theorem toSDP_inv {T : C} (p : T ⟶ (semidirectProduct H N).X) : toSDP p⁻¹ = (toSDP p)⁻¹ :=
  ((yonedaGrpObjIsoOfRepresentableBy _ _ (semidirectProductRepresentableBy H N)).hom.app
    (op T)).hom.map_inv p

/-- The `T`-point `(a, b)` of `Λ₀ ⋉ H`. -/
def pt {T : C} (a : T ⟶ N) (b : T ⟶ H) : T ⟶ (semidirectProduct H N).X := lift a b

theorem toSDP_pt {T : C} (a : T ⟶ N) (b : T ⟶ H) : toSDP (pt a b) = ⟨a, b⟩ :=
  SemidirectProduct.ext (lift_fst a b) (lift_snd a b)

/-- In `Λ = Λ₀ ⋉ H`, conjugation by `u ∈ H(T)` realises the right action:
`u⁻¹ g u = g^u` for `g ∈ Λ₀(T)`. -/
theorem semidirectProduct_conj {T : C} (g : T ⟶ N) (u : T ⟶ H) :
    (pt 1 u)⁻¹ * pt g 1 * pt 1 u = pt (lift g u ≫ RightActObj.act) (1 : T ⟶ H) := by
  apply (semidirectProductRepresentableBy H N).homEquiv.injective
  change toSDP _ = toSDP _
  rw [toSDP_mul, toSDP_mul, toSDP_inv, toSDP_pt, toSDP_pt, toSDP_pt]
  ext
  · change (toMulAut H N T u⁻¹ 1⁻¹ * toMulAut H N T u⁻¹ g) * toMulAut H N T (u⁻¹ * 1) 1 = _
    rw [inv_one, map_one, map_one, one_mul, mul_one]
    change lift g u⁻¹⁻¹ ≫ RightActObj.act = _
    rw [inv_inv]
  · simp

/-- In `Λ₀ ⋉ H`, `u g = g^{u⁻¹} u` for `g ∈ Λ₀(T)` and `u ∈ H(T)`, read through `inl` and `inr`;
it fails for the opposite convention `u ↦ (g ↦ g^u)`. -/
theorem RightMulDistribModObj.inr_mul_inl {T : C} (u : T ⟶ H) (g : T ⟶ N) :
    u ≫ (inr H N).hom.hom * g ≫ (inl H N).hom.hom =
      (lift g u⁻¹ ≫ RightActObj.act) ≫ (inl H N).hom.hom * u ≫ (inr H N).hom.hom := by
  apply (semidirectProductRepresentableBy H N).homEquiv.injective
  change toSDP _ = toSDP _
  rw [toSDP_mul, toSDP_mul]
  refine SemidirectProduct.ext ?_ ?_
  · change (u ≫ lift 1 (𝟙 H)) ≫ fst N H * (toMulAut H N T ((u ≫ lift 1 (𝟙 H)) ≫ snd N H))
        ((g ≫ lift (𝟙 N) 1) ≫ fst N H) =
      ((lift g u⁻¹ ≫ RightActObj.act) ≫ lift (𝟙 N) 1) ≫ fst N H *
        (toMulAut H N T (((lift g u⁻¹ ≫ RightActObj.act) ≫ lift (𝟙 N) 1) ≫ snd N H))
          ((u ≫ lift 1 (𝟙 H)) ≫ fst N H)
    simp only [Category.assoc, lift_fst, lift_snd, Category.comp_id, MonObj.comp_one, one_mul,
      map_one, mul_one]
    rfl
  · change (u ≫ lift 1 (𝟙 H)) ≫ snd N H * (g ≫ lift (𝟙 N) 1) ≫ snd N H =
      ((lift g u⁻¹ ≫ RightActObj.act) ≫ lift (𝟙 N) 1) ≫ snd N H * (u ≫ lift 1 (𝟙 H)) ≫ snd N H
    simp only [Category.assoc, lift_snd, Category.comp_id, MonObj.comp_one, one_mul, mul_one]

/-- `u ↦ (1, u)` splits the projection: `H ⟶ Λ₀ ⋉ H ⟶ H` is the identity. -/
theorem RightMulDistribModObj.inr_comp_rightHom : inr H N ≫ rightHom H N = 𝟙 _ :=
  Grp.hom_ext _ _ (by
    change lift 1 (𝟙 H) ≫ 𝟙 _ ≫ snd N H = 𝟙 H
    rw [Category.id_comp, lift_snd])

/-- `Λ₀` lies in the kernel of the projection: `Λ₀ ⟶ Λ₀ ⋉ H ⟶ H`, `g ↦ (g, 1) ↦ 1`. -/
theorem RightMulDistribModObj.inl_comp_rightHom : (inl H N ≫ rightHom H N).hom.hom = 1 := by
  change lift (𝟙 N) 1 ≫ 𝟙 _ ≫ snd N H = 1
  rw [Category.id_comp, lift_snd]

end Semidirect

section Twist

variable {Λ₀ H P : C} [GrpObj Λ₀] [GrpObj H] [RightMulDistribModObj H Λ₀] [RightActObj Λ₀ P]

theorem RightActObj.twist_act (u : 𝟙_ C ⟶ H) :
    (RightActObj.twist (Λ₀ := Λ₀) (P := P) u).act =
      lift (fst P Λ₀) (lift (snd P Λ₀) (toUnit _ ≫ u) ≫ RightActObj.act) ≫ RightActObj.act :=
  rfl

/-- Degenerate case: twisting by `u = 1` gives back the original action, `P^1 = P`. -/
theorem RightActObj.twist_one :
    (RightActObj.twist (Λ₀ := Λ₀) (P := P) (1 : 𝟙_ C ⟶ H)).act =
      RightActObj.act (M := Λ₀) (X := P) := by
  rw [RightActObj.twist_act]
  simp [RightActObj.act_one]

/-- Twisting twice: `(P^u)^v = P^{v u}`. -/
theorem RightActObj.twist_twist (u v : 𝟙_ C ⟶ H) :
    (letI := RightActObj.twist (Λ₀ := Λ₀) (P := P) u;
      RightActObj.twist (Λ₀ := Λ₀) (P := P) v).act =
      (RightActObj.twist (Λ₀ := Λ₀) (P := P) (v * u)).act := by
  show lift (fst P Λ₀) (lift (snd P Λ₀) (toUnit _ ≫ v) ≫ RightActObj.act) ≫
      lift (fst P Λ₀) (lift (snd P Λ₀) (toUnit _ ≫ u) ≫ RightActObj.act) ≫ RightActObj.act =
    lift (fst P Λ₀) (lift (snd P Λ₀) (toUnit _ ≫ (v * u)) ≫ RightActObj.act) ≫ RightActObj.act
  simp only [comp_lift_assoc, lift_fst, lift_snd, comp_toUnit_assoc,
    MonObj.comp_mul, RightActObj.act_mul]

/-- The trivial torsor twisted by `u` is trivial again: `g ↦ g^{u⁻¹}` is an equivariant map
from `Λ₀` with the action `x * g = x g^u` to `Λ₀` with its right regular action. -/
theorem RightActObj.twist_rightRegular (u : 𝟙_ C ⟶ H) {T : C} (x g : T ⟶ Λ₀) :
    (lift x g ≫ (RightActObj.twist (P := Λ₀) u).act) ≫
        lift (𝟙 Λ₀) (toUnit Λ₀ ≫ u⁻¹) ≫ RightActObj.act =
      (lift x (toUnit T ≫ u⁻¹) ≫ RightActObj.act) * g := by
  have e (a b : T ⟶ Λ₀) : lift a b ≫ RightActObj.act (M := Λ₀) (X := Λ₀) = a * b := rfl
  rw [RightActObj.twist_act]
  simp only [comp_lift_assoc, lift_fst, lift_snd, comp_toUnit_assoc, Category.comp_id]
  rw [e, RightMulDistribModObj.mul_act, ← RightActObj.act_mul, GrpObj.comp_inv, mul_inv_cancel,
    RightActObj.act_one]

omit [RightActObj Λ₀ P] in
/-- Degenerate case: `α^1 = α`. -/
theorem RightActObj.twistHom_one {X : C}
    [RightActObj (RightMulDistribModObj.semidirectProduct H Λ₀).X X] (α : P ⟶ X) :
    RightActObj.twistHom (Λ₀ := Λ₀) α (1 : 𝟙_ C ⟶ H) = α := by
  change lift α (toUnit P ≫ 1⁻¹) ≫ lift (fst X H)
      (snd X H ≫ (RightMulDistribModObj.inr H Λ₀).hom.hom) ≫ RightActObj.act = α
  rw [comp_lift_assoc, lift_fst, lift_snd_assoc, inv_one, MonObj.comp_one, MonObj.one_comp,
    RightActObj.act_one]

/-- `α^u` is a map of right `Λ₀`-objects `P^u ⟶ X` whenever `α` is one `P ⟶ X`, with `Λ₀`
acting on `X` by restriction along `inl`: `α^u (x * g) = α^u(x) g`. This pins the sign `u⁻¹`. -/
theorem RightActObj.twistHom_equivariant {X : C}
    [RightActObj (RightMulDistribModObj.semidirectProduct H Λ₀).X X] (α : P ⟶ X)
    (u : 𝟙_ C ⟶ H)
    (hα : ∀ {T : C} (x : T ⟶ P) (g : T ⟶ Λ₀), (lift x g ≫ RightActObj.act) ≫ α =
      lift (x ≫ α) g ≫
        (RightActObj.comap (RightMulDistribModObj.inl H Λ₀).hom.hom (X := X)).act)
    {T : C} (x : T ⟶ P) (g : T ⟶ Λ₀) :
    (lift x g ≫ (RightActObj.twist (P := P) u).act) ≫ RightActObj.twistHom (Λ₀ := Λ₀) α u =
      lift (x ≫ RightActObj.twistHom (Λ₀ := Λ₀) α u) g ≫
        (RightActObj.comap (RightMulDistribModObj.inl H Λ₀).hom.hom (X := X)).act := by
  have hι (y : T ⟶ X) (k : T ⟶ Λ₀) :
      lift y k ≫ (RightActObj.comap (RightMulDistribModObj.inl H Λ₀).hom.hom (X := X)).act =
        lift y (k ≫ (RightMulDistribModObj.inl H Λ₀).hom.hom) ≫ RightActObj.act := by
    change lift y k ≫ lift (fst X Λ₀) (snd X Λ₀ ≫ _) ≫ RightActObj.act = _
    rw [comp_lift_assoc, lift_fst, lift_snd_assoc]
  have hρ (z : T ⟶ P) :
      z ≫ RightActObj.twistHom (Λ₀ := Λ₀) α u = lift (z ≫ α)
        ((toUnit T ≫ u)⁻¹ ≫ (RightMulDistribModObj.inr H Λ₀).hom.hom) ≫ RightActObj.act := by
    change z ≫ lift α (toUnit P ≫ u⁻¹) ≫ lift (fst X H) (snd X H ≫ _) ≫ RightActObj.act = _
    rw [comp_lift_assoc, comp_lift_assoc, lift_fst, lift_snd_assoc, comp_toUnit_assoc,
      GrpObj.comp_inv]
  rw [hρ, hρ, hι, RightActObj.twist_act]
  simp only [comp_lift_assoc, lift_fst, lift_snd, comp_toUnit_assoc]
  rw [hα, hι, ← RightActObj.act_mul, ← RightActObj.act_mul, RightMulDistribModObj.inr_mul_inl,
    inv_inv]

end Twist

/-- The shear map `(x, g) ↦ (x, x g)` is an isomorphism iff every `G(T)` acts simply transitively
on `X(T)` (where nonempty). -/
theorem RightActObj.isIso_shear_iff {M X : C} [GrpObj M] [RightActObj M X] :
    IsIso (lift (fst X M) (RightActObj.act (M := M) (X := X))) ↔
      ∀ (T : C) (x y : T ⟶ X), ∃! g : T ⟶ M, lift x g ≫ RightActObj.act = y := by
  set s := lift (fst X M) (RightActObj.act (M := M) (X := X)) with hs
  have hs' {T : C} (x : T ⟶ X) (g : T ⟶ M) :
      lift x g ≫ s = lift x (lift x g ≫ RightActObj.act) := by
    rw [hs, comp_lift, lift_fst]
  constructor
  · intro _ T x y
    have hp : (lift x y ≫ inv s) ≫ s = lift x y := by
      rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    have hfst : (lift x y ≫ inv s) ≫ fst X M = x := by
      rw [← lift_fst (fst X M) (RightActObj.act (M := M) (X := X)), ← hs, ← Category.assoc, hp,
        lift_fst]
    have hsnd : (lift x y ≫ inv s) ≫ RightActObj.act = y := by
      rw [← lift_snd (fst X M) (RightActObj.act (M := M) (X := X)), ← hs, ← Category.assoc, hp,
        lift_snd]
    have hpl : lift x ((lift x y ≫ inv s) ≫ snd X M) = lift x y ≫ inv s := by
      ext
      · rw [lift_fst, hfst]
      · rw [lift_snd]
    refine ⟨(lift x y ≫ inv s) ≫ snd X M, ?_, fun g (hg : lift x g ≫ RightActObj.act = y) => ?_⟩
    · show lift x _ ≫ RightActObj.act = y
      rw [hpl, hsnd]
    have h1 : lift x g ≫ s = lift x y := by rw [hs', hg]
    have h2 : lift x g = lift x y ≫ inv s := by
      rw [← h1, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
    rw [← h2, lift_snd]
  · intro h
    rw [isIso_iff_yoneda_map_bijective]
    intro T
    constructor
    · intro p q hpq
      change p ≫ s = q ≫ s at hpq
      have hf : p ≫ fst X M = q ≫ fst X M := by
        have := congrArg (· ≫ fst X X) hpq
        simpa [hs] using this
      have ha : p ≫ RightActObj.act = q ≫ RightActObj.act := by
        have := congrArg (· ≫ snd X X) hpq
        simpa [hs] using this
      obtain ⟨g, -, hg⟩ := h T (p ≫ fst X M) (p ≫ RightActObj.act)
      have e1 := hg (p ≫ snd X M)
        (show lift (p ≫ fst X M) (p ≫ snd X M) ≫ RightActObj.act = p ≫ RightActObj.act by
          rw [lift_comp_fst_snd])
      have e2 := hg (q ≫ snd X M)
        (show lift (p ≫ fst X M) (q ≫ snd X M) ≫ RightActObj.act = p ≫ RightActObj.act by
          rw [hf, lift_comp_fst_snd, ha])
      ext
      · exact hf
      · rw [e1, e2]
    · intro r
      obtain ⟨g, hg, -⟩ := h T (r ≫ fst X X) (r ≫ snd X X)
      have hg : lift (r ≫ fst X X) g ≫ RightActObj.act = r ≫ snd X X := hg
      refine ⟨lift (r ≫ fst X X) g, ?_⟩
      change lift (r ≫ fst X X) g ≫ s = r
      rw [hs', hg, lift_comp_fst_snd]

end CategoryTheory

namespace AlgebraicGeometry.Scheme

attribute [local instance] CategoryTheory.RightActObj.rightRegular

section Affine

/-- `Spec Γ` of a Hopf algebra `Γ` over `A` is an affine group scheme over `Spec A`. -/
theorem isAffineGroupScheme_spec {R A : CommRingCat.{u}} [HopfAlgebra R A] :
    IsAffineGroupScheme ((Spec A).asOver (Spec R)) :=
  ⟨by change IsAffineHom (Spec A ↘ Spec R); infer_instance⟩

/-- Test (converse): an affine group scheme over `Spec R` is `Spec` of an `R`-Hopf algebra,
i.e. lies in the essential image of Mathlib's `hopfSpec`. -/
theorem essImage_hopfSpec_of_isAffineGroupScheme {R : CommRingCat.{u}} (G : Over (Spec R))
    [GrpObj G] [h : IsAffineGroupScheme G] : (hopfSpec R).essImage (Grp.mk G) := by
  have := h.isAffineHom
  exact essImage_hopfSpec.2 (isAffine_of_isAffineHom G.hom)

/-- Degenerate case: the trivial group scheme `S → S` is affine over any base `S`, affine or
not (affineness is relative to `S`). -/
theorem isAffineGroupScheme_tensorUnit (S : Scheme.{u}) : IsAffineGroupScheme (𝟙_ (Over S)) :=
  ⟨by change IsAffineHom (𝟙 S); infer_instance⟩

end Affine

variable {S : Scheme.{u}}

section Torsor

/-- `Λ` with its right translation action is a `Λ`-torsor (the identity cover). -/
theorem isTorsor_self (Λ : Over S) [GrpObj Λ] : IsTorsor Λ Λ where
  isIso_shear := RightActObj.isIso_shear_iff.2 fun _ x y =>
    ⟨x⁻¹ * y, mul_inv_cancel_left x y, fun g hg => by
      rw [← hg]; exact (inv_mul_cancel_left x g).symm⟩
  generate_mem_fpqcTopology := by
    have : IsSplitEpi Λ.hom := IsSplitEpi.mk' ⟨η[Λ].left, Over.w η[Λ]⟩
    rw [Sieve.generate_of_singleton_isSplitEpi]
    exact fpqcTopology.top_mem S

/-- For a torsor `P` and every `T`, `Λ(T)` acts simply transitively on `P(T)`. -/
theorem existsUnique_act_of_isTorsor {Λ P : Over S} [GrpObj Λ] [RightActObj Λ P]
    [h : IsTorsor Λ P] {T : Over S} (x y : T ⟶ P) :
    ∃! g : T ⟶ Λ, lift x g ≫ RightActObj.act = y :=
  RightActObj.isIso_shear_iff.1 h.isIso_shear T x y

/-- Non-instance: over a nonempty base the empty scheme is not a torsor (it has no sections
fpqc-locally), whatever the group and action. -/
theorem not_isTorsor_of_isEmpty {Λ P : Over S} [GrpObj Λ] [RightActObj Λ P] [IsEmpty P.left]
    [Nonempty S] : ¬ IsTorsor Λ P := by
  intro h
  have hs := h.generate_mem_fpqcTopology
  rw [Precoverage.mem_toGrothendieck_iff_of_isStableUnderComposition] at hs
  obtain ⟨R, hR, hle⟩ := hs
  obtain ⟨I, Y, f, rfl⟩ := R.exists_eq_ofArrows
  have hR' := propQCPrecoverage_le_precoverage (P := @Flat) S hR
  have hcov : ∀ x : S, ∃ i, x ∈ Set.range (f i) :=
    ((ofArrows_mem_precoverage_iff (P := @Flat)).1 hR').1
  obtain ⟨i, y, -⟩ := hcov (Classical.arbitrary S)
  have hmem : (Sieve.generate (Presieve.singleton P.hom)).arrows (f i) :=
    hle _ _ (Presieve.ofArrows.mk i)
  obtain ⟨Z, g, k, ⟨⟩, -⟩ := hmem
  exact IsEmpty.false (α := P.left) (g.base y)

end Torsor

section Induced

variable {Λ₁ Λ₂ : Over S} [GrpObj Λ₁] [GrpObj Λ₂] (φ : Λ₁ ⟶ Λ₂) [IsMonHom φ]
  (P : Over S) [RightActObj Λ₁ P]

omit [IsMonHom φ] in
/-- Right multiplication by `a' ∈ Λ₂(T)` descends to the quotient: `Λ₂` acts on the right of
`(P × Λ₂)/Λ₁`, `[x, a] a' = [x, a a']`. -/
theorem inducedPresheaf_exists_mul_right {T : Over S} (a' : T ⟶ Λ₂) :
    ∃ m : (inducedPresheaf φ P).obj (op T) → (inducedPresheaf φ P).obj (op T),
      ∀ (x : T ⟶ P) (a : T ⟶ Λ₂), m (Quot.mk _ (x, a)) = Quot.mk _ (x, a * a') :=
  ⟨Quot.map (fun p => (p.1, p.2 * a')) fun p q ⟨b, h₁, h₂⟩ =>
    ⟨b, h₁, by simp only [h₂, mul_assoc]⟩, fun _ _ => rfl⟩

/-- Along `𝟙 : Λ ⟶ Λ`, `[x, a] ↦ x a` is well defined on the quotient: `P ×^Λ Λ → P`. -/
theorem inducedPresheaf_id_exists_act (Λ : Over S) [GrpObj Λ] [RightActObj Λ P] {T : Over S} :
    ∃ m : (inducedPresheaf (𝟙 Λ) P).obj (op T) → (T ⟶ P),
      ∀ (x : T ⟶ P) (a : T ⟶ Λ), m (Quot.mk _ (x, a)) = lift x a ≫ RightActObj.act :=
  ⟨Quot.lift (fun p => lift p.1 p.2 ≫ RightActObj.act) fun p q ⟨b, h₁, h₂⟩ => by
    change lift p.1 p.2 ≫ _ = lift q.1 q.2 ≫ _
    rw [h₁, h₂, Category.comp_id, RightActObj.act_mul], fun _ _ => rfl⟩

/-- Degenerate case: along `𝟙 : Λ ⟶ Λ`, a `Λ`-torsor `P` is its own induced torsor. -/
theorem nonempty_inducedTorsor_id (Λ : Over S) [GrpObj Λ] [RightActObj Λ P] [IsTorsor Λ P] :
    Nonempty (InducedTorsor (𝟙 Λ) P) :=
  ⟨{ obj := P, isTorsor := inferInstance, incl := 𝟙 P, act_comp := fun x b => by simp }⟩

omit [IsMonHom φ] in
/-- The total space of an induced torsor is simply transitive under `Λ₂(T)`. -/
theorem InducedTorsor.existsUnique_act [IsTorsor Λ₁ P] (Q : InducedTorsor φ P) {T : Over S}
    (x y : T ⟶ Q.obj) : ∃! a : T ⟶ Λ₂, lift x a ≫ RightActObj.act = y :=
  haveI := Q.isTorsor
  existsUnique_act_of_isTorsor x y

omit [IsMonHom φ] in
/-- The comparison map sends `[x, a]` to `(incl x) a`. -/
theorem InducedTorsor.fromInducedPresheaf_mk [IsTorsor Λ₁ P] (Q : InducedTorsor φ P)
    {T : Over S} (x : T ⟶ P) (a : T ⟶ Λ₂) :
    Q.fromInducedPresheaf.app (op T) (inducedPresheaf.mk φ P x a) =
      lift (x ≫ Q.incl) a ≫ RightActObj.act :=
  rfl

end Induced

section Twist

open RightMulDistribModObj

variable {Λ₀ H : Over S} [GrpObj Λ₀] [GrpObj H] [RightMulDistribModObj H Λ₀] (P : Over S)
  [RightActObj Λ₀ P] (u : 𝟙_ (Over S) ⟶ H)

/-- `φ_u [x, λ] = [x, u λ]`, with `u` read as the `T`-point `(1, u)` of `Λ₀ ⋉ H`. -/
theorem inducedPresheafTwistIso_hom_mk {T : Over S} (x : T ⟶ P)
    (l : T ⟶ (semidirectProduct H Λ₀).X) :
    (inducedPresheafTwistIso P u).hom.app (op T) (inducedPresheaf.mk _ P x l) =
      letI := RightActObj.twist (Λ₀ := Λ₀) (P := P) u
      inducedPresheaf.mk _ P x ((toUnit T ≫ u) ≫ (inr H Λ₀).hom.hom * l) :=
  rfl

end Twist

end AlgebraicGeometry.Scheme

noncomputable section

namespace CategoryTheory

/-- The right action of a group object on itself by conjugation, `g^u = u⁻¹ g u`, by group
automorphisms. Catalogue: ht-con-semidirect-product-of-groups. -/
@[instance_reducible]
def conjAct_prepWitness {C : Type*} [Category C] [CartesianMonoidalCategory C] (G : C)
    [GrpObj G] : RightMulDistribModObj G G where
  act := (snd G G)⁻¹ * fst G G * snd G G
  act_one x := by
    simp only [MonObj.comp_mul, GrpObj.comp_inv, lift_fst, lift_snd, inv_one, one_mul, mul_one]
  act_mul x g h := by
    simp only [MonObj.comp_mul, GrpObj.comp_inv, lift_fst, lift_snd, mul_inv_rev, mul_assoc]
  mul_act g g' u := by
    simp only [MonObj.comp_mul, GrpObj.comp_inv, lift_fst, lift_snd, mul_assoc,
      mul_inv_cancel_left]

/-- The symmetric group `S₃ = Perm (Fin 3)` as a group object in `Type`. -/
abbrev s3Prep : Grp (Type) := GrpTypeEquivalenceGrp.inverse.obj (GrpCat.of (Equiv.Perm (Fin 3)))

/-- `S₃` acting on itself by conjugation `g^u = u⁻¹ g u`, by group automorphisms: a non-trivial
action (see `s3ConjAct_prepWitness_ne_trivial`), so `S₃ ⋉ S₃` is not a direct product.
Catalogue: ht-con-semidirect-product-of-groups. -/
@[instance_reducible]
def s3ConjAct_prepWitness : RightMulDistribModObj s3Prep.X s3Prep.X := conjAct_prepWitness s3Prep.X

/-- The conjugation action on `S₃` is not trivial: `(0 1)` conjugated by `(1 2)` is `(0 2)`.
Catalogue: ht-con-semidirect-product-of-groups. -/
theorem s3ConjAct_prepWitness_ne_trivial :
    ∃ g u : s3Prep.X, (s3ConjAct_prepWitness.act : s3Prep.X ⊗ s3Prep.X ⟶ s3Prep.X) (g, u) ≠ g :=
  ⟨Equiv.swap 0 1, Equiv.swap 1 2, by
    change (Equiv.swap 1 2)⁻¹ * Equiv.swap 0 1 * Equiv.swap 1 2 ≠
      (Equiv.swap 0 1 : Equiv.Perm (Fin 3))
    decide⟩

/-- Conjugation `g^u = u⁻¹ g u` of a group object on itself is a right action by automorphisms,
with action morphism `(g, u) ↦ u⁻¹ g u`. It is non-trivial for non-commutative `G` (on `S₃` it
moves `(0 1)`), so this catches a `RightMulDistribModObj` forcing `H` to act trivially (`Λ₀ ⋉ H`
collapsing to a direct product). Catalogue: ht-con-semidirect-product-of-groups. -/
theorem conj_act_eq {C : Type*} [Category C] [CartesianMonoidalCategory C] (G : C) [GrpObj G] :
    (({ act := (snd G G)⁻¹ * fst G G * snd G G
        act_one := fun x => by
          simp only [MonObj.comp_mul, GrpObj.comp_inv, lift_fst, lift_snd, inv_one, one_mul,
            mul_one]
        act_mul := fun x g h => by
          simp only [MonObj.comp_mul, GrpObj.comp_inv, lift_fst, lift_snd, mul_inv_rev,
            mul_assoc]
        mul_act := fun g g' u => by
          simp only [MonObj.comp_mul, GrpObj.comp_inv, lift_fst, lift_snd, mul_assoc,
            mul_inv_cancel_left] } : RightMulDistribModObj G G).act) =
      (snd G G)⁻¹ * fst G G * snd G G :=
  rfl

end CategoryTheory

namespace AlgebraicGeometry.Scheme

attribute [local instance] CategoryTheory.RightActObj.rightRegular

/-- The multiplicative group scheme `𝔾_m = Spec ℤ[T, T⁻¹]` over `Spec ℤ`. -/
abbrev gmPrep : Over (Spec (CommRingCat.of ℤ)) :=
  (Spec (CommRingCat.of (LaurentPolynomial ℤ))).asOver (Spec (CommRingCat.of ℤ))

/-- `𝔾_m` over `Spec ℤ` with its right translation action on itself, `x g = x g`: a free and
transitive action of a non-trivial group scheme. Catalogue: ht-def-group-scheme-action. -/
@[instance_reducible]
def gmRightAct_prepWitness : RightActObj gmPrep gmPrep := RightActObj.rightRegular gmPrep

/-- `𝔾_m = Spec ℤ[T, T⁻¹]` is an affine group scheme over `Spec ℤ`.
Catalogue: ht-def-affine-group-scheme. -/
theorem isAffine_gm_prepWitness : IsAffineGroupScheme gmPrep :=
  isAffineGroupScheme_spec

/-- The trivial `𝔾_m`-torsor over `Spec ℤ`: `𝔾_m` with its right translation action.
Catalogue: ht-def-torsor-for-a-group-scheme. -/
theorem isTorsor_gm_prepWitness : IsTorsor gmPrep gmPrep :=
  isTorsor_self gmPrep

attribute [local instance] isTorsor_gm_prepWitness

/-- The trivial `𝔾_m`-torsor induced along the inversion automorphism `ι : 𝔾_m ⟶ 𝔾_m`: the
total space is `𝔾_m`, with `x ↦ x⁻¹` as the `ι`-equivariant map, `(x b)⁻¹ = x⁻¹ b⁻¹`.
Catalogue: ht-con-induced-torsor-extension-of-structure-group. -/
def inducedTorsorGmInv_prepWitness : InducedTorsor ι[gmPrep] gmPrep where
  obj := gmPrep
  isTorsor := isTorsor_gm_prepWitness
  incl := ι[gmPrep]
  act_comp x b := by
    change (x * b) ≫ ι[gmPrep] = (x ≫ ι[gmPrep]) * (b ≫ ι[gmPrep])
    rw [MonObj.mul_comp]

section Killers

variable {S : Scheme.{u}}

attribute [local instance] IsTorsor.isIso_shear

attribute [local instance] InducedTorsor.isTorsor

/-- On a torsor, the inverse of the shear gives division: `x (x \ y) = y`, where
`x \ y = (x, y) ≫ shear⁻¹ ≫ snd`. Catches an `IsTorsor` without the shear isomorphism.
Catalogue: ht-def-torsor-for-a-group-scheme. -/
theorem isTorsor_lift_div_act {Λ P : Over S} [GrpObj Λ] [RightActObj Λ P] [IsTorsor Λ P]
    {T : Over S} (x y : T ⟶ P) :
    lift x (lift x y ≫ inv (lift (fst P Λ) (RightActObj.act (M := Λ) (X := P))) ≫ snd P Λ) ≫
      RightActObj.act = y := by
  have hf : inv (lift (fst P Λ) (RightActObj.act (M := Λ) (X := P))) ≫ fst P Λ = fst P P := by
    rw [IsIso.inv_comp_eq, lift_fst]
  have ha : inv (lift (fst P Λ) (RightActObj.act (M := Λ) (X := P))) ≫
      RightActObj.act (M := Λ) (X := P) = snd P P := by
    rw [IsIso.inv_comp_eq, lift_snd]
  have hl : lift x (lift x y ≫ inv (lift (fst P Λ) (RightActObj.act (M := Λ) (X := P))) ≫
      snd P Λ) = lift x y ≫ inv (lift (fst P Λ) (RightActObj.act (M := Λ) (X := P))) := by
    ext
    · rw [lift_fst, Category.assoc, hf, lift_fst]
    · rw [lift_snd, Category.assoc]
  rw [hl, Category.assoc, ha, lift_snd]

/-- The total space of an induced torsor is a `Λ₂`-torsor, so it has division.
Catches an `InducedTorsor` whose total space need not be a torsor.
Catalogue: ht-con-induced-torsor-extension-of-structure-group. -/
theorem inducedTorsor_lift_div_act {Λ₁ Λ₂ : Over S} [GrpObj Λ₁] [GrpObj Λ₂] {φ : Λ₁ ⟶ Λ₂}
    [IsMonHom φ] {P : Over S} [RightActObj Λ₁ P] [IsTorsor Λ₁ P] (Q : InducedTorsor φ P)
    {T : Over S} (x y : T ⟶ Q.obj) :
    lift x (lift x y ≫ inv (lift (fst Q.obj Λ₂) (RightActObj.act (M := Λ₂) (X := Q.obj))) ≫
      snd Q.obj Λ₂) ≫ RightActObj.act = y :=
  isTorsor_lift_div_act x y

/-- Goerss writes `F|U` for `F(U)`, Mathlib's `Functor.obj`: for the functor of points of `X`
over `S`, `X|U` is the set of `U`-points `U ⟶ X`. Catalogue: ht-not-f-u-notation-for-f-u. -/
theorem functorObj_agreement (X U : Over S) : (yoneda.obj X).obj (op U) = (U ⟶ X) :=
  rfl

/-- For the functor of points `F` of an empty scheme `X` over `S`, `F|U` is empty at every
nonempty `U`: a `U`-point `U ⟶ X` would send a point of `U` into the empty space of `X`.
Catalogue: ht-not-f-u-notation-for-f-u. -/
theorem functorObj_isEmpty_of_isEmpty {X U : Over S} [IsEmpty X.left] [Nonempty U.left] :
    IsEmpty ((yoneda.obj X).obj (op U)) :=
  ⟨fun (f : U ⟶ X) => IsEmpty.false (α := X.left) (f.left.base (Classical.arbitrary U.left))⟩

/-- For the functor of points `F` of any `X` over `S`, `F|U` is inhabited at an empty `U`: the
empty scheme is initial, so there is a `U`-point `U ⟶ X`.
Catalogue: ht-not-f-u-notation-for-f-u. -/
theorem functorObj_nonempty_of_isEmpty {X U : Over S} [IsEmpty U.left] :
    Nonempty ((yoneda.obj X).obj (op U)) :=
  ⟨(Over.homMk (isInitialOfIsEmpty.to X.left) (isInitialOfIsEmpty.hom_ext _ _) : U ⟶ X)⟩

end Killers

end AlgebraicGeometry.Scheme

end

