import Canon.AlgebraicGeometry.RanSpace.Basic
import Mathlib.AlgebraicTopology.SimplicialObject.Basic

universe u

open CategoryTheory Limits Opposite MonoidalCategory Simplicial

noncomputable section

namespace AlgebraicGeometry.Prestack

open AffineScheme

variable {X B : Scheme.{u}} (p : X ⟶ B)

/-- The *disjoint locus* `(Ran × Ran)_disj ⊆ Ran × Ran`: the pairs `(x, y)` such that no
field-valued point `g` of `S_red` has `g ≫ a = g ≫ b` for `a ∈ x`, `b ∈ y`.
See more: GLC II (Kac–Moody localization and the FLE), B.1.6, p. 257.
See more: Zhu, An introduction to affine Grassmannians and the geometric Satake equivalence,
Definition 3.2.6, p. 45.
Catalogue: rt-def-factorization-space. -/
def ranDisjoint : Subfunctor (ran p ⊗ ran p) where
  obj S := {q | ∀ a ∈ q.1.1, ∀ b ∈ q.2.1, ∀ (K : Type u) [Field K]
    (g : Spec (CommRingCat.of K) ⟶ forgetToScheme.obj (reduction.obj S.unop.left)),
    g ≫ a.1 ≠ g ≫ b.1}
  map i q hq := by
    intro a' ha' b' hb' K _ g hg
    obtain ⟨a, ha, rfl⟩ := ha'
    obtain ⟨b, hb, rfl⟩ := hb'
    exact hq a ha b hb K (g ≫ forgetToScheme.map (reduction.map i.unop.left))
      (by rw [Category.assoc, Category.assoc]; exact hg)

/-- Two `S`-points `x`, `y` of `Ran X` are *disjoint*: `(x, y) ∈ (Ran × Ran)_disj`.
See more: GLC II (Kac–Moody localization and the FLE), B.1.6, p. 257.
See more: Zhu, An introduction to affine Grassmannians and the geometric Satake equivalence,
Definition 3.2.6, p. 45.
Catalogue: rt-def-factorization-space. -/
abbrev RanDisjoint {S : (AffineOver B)ᵒᵖ} (x y : (ran p).obj S) : Prop :=
  ((x, y) : (ran p ⊗ ran p).obj S) ∈ (ranDisjoint p).obj S

/-- A *factorization structure* on `π : T → Ran X`: a map `(T × T)_disj → T` over `union`,
bijective onto `T ×_{Ran, union} (Ran × Ran)_disj`, natural, commutative and associative.
See more: GLC II (Kac–Moody localization and the FLE), B.1.6, p. 257.
See more: Zhu, An introduction to affine Grassmannians and the geometric Satake equivalence,
Definition 3.2.6, p. 45.
Catalogue: rt-def-factorization-space. -/
structure FactorizationStructure {T : (AffineOver B)ᵒᵖ ⥤ Type u} (π : T ⟶ ran p) where
  /-- The factorization map `(t₁, t₂) ↦ t₁ · t₂` over the disjoint locus. -/
  mul {S : (AffineOver B)ᵒᵖ} (t₁ t₂ : T.obj S) : RanDisjoint p (π.app S t₁) (π.app S t₂) → T.obj S
  π_mul {S : (AffineOver B)ᵒᵖ} (t₁ t₂ : T.obj S) (h) :
    π.app S (mul t₁ t₂ h) = (ranUnion p).app S (π.app S t₁, π.app S t₂)
  mul_surjective {S : (AffineOver B)ᵒᵖ} (t : T.obj S) (x y : (ran p).obj S) (_ : RanDisjoint p x y)
    (_ : π.app S t = (ranUnion p).app S (x, y)) :
    ∃ t₁ t₂ h, π.app S t₁ = x ∧ π.app S t₂ = y ∧ mul t₁ t₂ h = t
  mul_injective {S : (AffineOver B)ᵒᵖ} {t₁ t₂ t₁' t₂' : T.obj S} (h h')
    (_ : π.app S t₁ = π.app S t₁') (_ : π.app S t₂ = π.app S t₂')
    (_ : mul t₁ t₂ h = mul t₁' t₂' h') : t₁ = t₁' ∧ t₂ = t₂'
  map_mul {S S' : (AffineOver B)ᵒᵖ} (g : S ⟶ S') (t₁ t₂ : T.obj S) (h h') :
    T.map g (mul t₁ t₂ h) = mul (T.map g t₁) (T.map g t₂) h'
  mul_comm {S : (AffineOver B)ᵒᵖ} (t₁ t₂ : T.obj S) (h h') : mul t₁ t₂ h = mul t₂ t₁ h'
  mul_assoc {S : (AffineOver B)ᵒᵖ} (t₁ t₂ t₃ : T.obj S) (h₁₂ h h₂₃ h') :
    mul (mul t₁ t₂ h₁₂) t₃ h = mul t₁ (mul t₂ t₃ h₂₃) h'

/-- A *factorization space* over `X`: a prestack `T_Ran → Ran X` with a factorization structure.
See more: GLC II (Kac–Moody localization and the FLE), B.1.6, p. 257.
See more: Zhu, An introduction to affine Grassmannians and the geometric Satake equivalence,
Definition 3.2.6, p. 45.
Catalogue: rt-def-factorization-space. -/
structure FactorizationSpace where
  /-- The prestack `T_Ran`. -/
  space : (AffineOver B)ᵒᵖ ⥤ Type u
  /-- The structure map `T_Ran → Ran`. -/
  toRan : space ⟶ ran p
  /-- The factorization structure. -/
  fact : FactorizationStructure p toRan

variable {p}

/-- The *restriction* `T_Z = Z ×_{Ran} T_Ran` of a factorization space along `f : Z → Ran`.
See more: GLC II (Kac–Moody localization and the FLE), B.1.7, p. 257.
Catalogue: rt-not-restriction-t-z-fiber-t-x-factorization-space. -/
def FactorizationSpace.restrict (T : FactorizationSpace p) {Z : (AffineOver B)ᵒᵖ ⥤ Type u}
    (f : Z ⟶ ran p) : (AffineOver B)ᵒᵖ ⥤ Type u :=
  (Subfunctor.mk (F := Z ⊗ T.space) (fun S => {q | f.app S q.1 = T.toRan.app S q.2})
    (fun i q hq => by
      change f.app _ (Z.map i q.1) = T.toRan.app _ (T.space.map i q.2)
      rw [NatTrans.naturality_apply, NatTrans.naturality_apply]
      exact congrArg _ hq)).toFunctor

/-- The base-change projection `T_Z → Z`, `(z, t) ↦ z`.
See more: GLC II (Kac–Moody localization and the FLE), B.1.7, p. 257.
Catalogue: rt-not-restriction-t-z-fiber-t-x-factorization-space. -/
def FactorizationSpace.restrictFst (T : FactorizationSpace p) {Z : (AffineOver B)ᵒᵖ ⥤ Type u}
    (f : Z ⟶ ran p) : T.restrict f ⟶ Z where
  app _ := TypeCat.ofHom fun q => q.1.1
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ => rfl

/-- The base-change projection `T_Z → T_Ran`, `(z, t) ↦ t`.
See more: GLC II (Kac–Moody localization and the FLE), B.1.7, p. 257.
Catalogue: rt-not-restriction-t-z-fiber-t-x-factorization-space. -/
def FactorizationSpace.restrictSnd (T : FactorizationSpace p) {Z : (AffineOver B)ᵒᵖ ⥤ Type u}
    (f : Z ⟶ ran p) : T.restrict f ⟶ T.space where
  app _ := TypeCat.ofHom fun q => q.1.2
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ => rfl

/-- The *fibre* `T_x` of a factorization space at a point `x : pt → Ran`: `T_{pt}`.
See more: GLC II (Kac–Moody localization and the FLE), B.1.7, p. 257.
Catalogue: rt-not-restriction-t-z-fiber-t-x-factorization-space. -/
def FactorizationSpace.fiber (T : FactorizationSpace p)
    (x : 𝟙_ ((AffineOver B)ᵒᵖ ⥤ Type u) ⟶ ran p) : (AffineOver B)ᵒᵖ ⥤ Type u :=
  T.restrict x

variable (p) in
/-- `Z^⊆ = Z ×_{Ran} Ran^⊆`: pairs `(z, y)` with `f(z) ⊆ y`.
See more: GLC II (Kac–Moody localization and the FLE), B.2.4, p. 258.
Catalogue: rt-def-factorization-module. -/
def ranSubsetPairOver {Z : (AffineOver B)ᵒᵖ ⥤ Type u} (f : Z ⟶ ran p) : Subfunctor (Z ⊗ ran p) where
  obj S := {q | (f.app S q.1).1 ⊆ q.2.1}
  map i q hq := by
    change (f.app _ (Z.map i q.1)).1 ⊆ ((ran p).map i q.2).1
    rw [NatTrans.naturality_apply]
    exact Set.image_mono hq

/-- A *factorization module space* `T^m` over `T` at `f : Z → Ran`: a prestack `T^m → Z^⊆` with
an action `T_Ran × T^m → T^m` over the union `Ran × Z^⊆ → Z^⊆` on `(Ran × Z^⊆)_disj`, bijective
onto `T^m ×_{Z^⊆} (Ran × Z^⊆)_disj`, natural, and associative against `T`.
See more: GLC II (Kac–Moody localization and the FLE), B.2.4, p. 258.
Catalogue: rt-def-factorization-module. -/
structure FactorizationModule (T : FactorizationSpace p) {Z : (AffineOver B)ᵒᵖ ⥤ Type u}
    (f : Z ⟶ ran p) where
  /-- The prestack `(T^m)_{Z^⊆}`. -/
  space : (AffineOver B)ᵒᵖ ⥤ Type u
  /-- The structure map `(T^m)_{Z^⊆} → Z^⊆`. -/
  toBase : space ⟶ (ranSubsetPairOver p f).toFunctor
  /-- The action `(t, m) ↦ t · m` over the disjoint locus. -/
  act {S : (AffineOver B)ᵒᵖ} (t : T.space.obj S) (m : space.obj S) :
    RanDisjoint p (T.toRan.app S t) (toBase.app S m).1.2 → space.obj S
  toBase_act {S : (AffineOver B)ᵒᵖ} (t : T.space.obj S) (m : space.obj S) (h) :
    (toBase.app S (act t m h)).1 =
      ((toBase.app S m).1.1, (ranUnion p).app S (T.toRan.app S t, (toBase.app S m).1.2))
  act_surjective {S : (AffineOver B)ᵒᵖ} (m : space.obj S) (x : (ran p).obj S)
    (w : (ranSubsetPairOver p f).toFunctor.obj S) (_ : RanDisjoint p x w.1.2)
    (_ : (toBase.app S m).1 = (w.1.1, (ranUnion p).app S (x, w.1.2))) :
    ∃ t m' h, T.toRan.app S t = x ∧ toBase.app S m' = w ∧ act t m' h = m
  act_injective {S : (AffineOver B)ᵒᵖ} {t t' : T.space.obj S} {m m' : space.obj S} (h h')
    (_ : T.toRan.app S t = T.toRan.app S t') (_ : toBase.app S m = toBase.app S m')
    (_ : act t m h = act t' m' h') : t = t' ∧ m = m'
  map_act {S S' : (AffineOver B)ᵒᵖ} (g : S ⟶ S') (t : T.space.obj S) (m : space.obj S) (h h') :
    space.map g (act t m h) = act (T.space.map g t) (space.map g m) h'
  mul_act {S : (AffineOver B)ᵒᵖ} (t₁ t₂ : T.space.obj S) (m : space.obj S) (h₁₂ h h₂ h₁) :
    act (T.fact.mul t₁ t₂ h₁₂) m h = act t₁ (act t₂ m h₂) h₁

variable (p) in
/-- The *simplicial prestack of chains* `Ran^{⊆,•}`: `[n] ↦` chains `x₀ ⊆ ⋯ ⊆ xₙ` in `Ran`,
with simplicial maps by precomposition; `Ran^{⊆,[0]} = Ran`, `Ran^{⊆,[1]} = Ran^⊆`.
See more: GLC II (Kac–Moody localization and the FLE), §I.4.1, p. 433.
Catalogue: rt-con-simplicial-prestack-chains-ran. -/
def ranChains : SimplicialObject ((AffineOver B)ᵒᵖ ⥤ Type u) where
  obj n :=
    { obj S := {c : Fin (n.unop.len + 1) → (ran p).obj S // Monotone fun i => (c i).1}
      map g := TypeCat.ofHom fun c =>
        ⟨fun i => (ran p).map g (c.1 i), fun _ _ hij => Set.image_mono (c.2 hij)⟩
      map_id _ := ConcreteCategory.hom_ext _ _ fun c =>
        Subtype.ext (funext fun i => (ran p).map_id_apply _ (c.1 i))
      map_comp f g := ConcreteCategory.hom_ext _ _ fun c =>
        Subtype.ext (funext fun i => (ran p).map_comp_apply f g (c.1 i)) }
  map θ :=
    { app _ := TypeCat.ofHom fun c => ⟨c.1 ∘ θ.unop.toOrderHom, c.2.comp θ.unop.toOrderHom.monotone⟩
      naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ => rfl }
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

end AlgebraicGeometry.Prestack

end
