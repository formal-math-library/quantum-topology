import Canon.AlgebraicGeometry.Curve.Pfaffian
import Canon.LinearAlgebra.TateVectorSpace.TateLagrangian

universe u

open CategoryTheory Opposite Module TensorProduct MonoidalCategory Pointwise

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{u}}

/-- An `ω`-orthogonal bundle in the sense of 4.2.16 (no assumption on `2`): a vector bundle `Q`
with a quadratic form `q : Q → ω_{X/R}` on sections, natural in the open, whose polar
`q(x + y) - q x - q y` is the pairing `Q ⊗ Q → ω`, perfect on affine opens (so in characteristic
`2` the rank of `Q` is even).
See more: beilinson-drinfeld-hitchin, 4.2.16, unnumbered (p.148).
Catalogue: rt-def-lagrangian-triple-omega-orthogonal-bundle-field-characterist. -/
structure QuadraticOmegaOrthogonalBundle {R : CommRingCat.{u}} (f : X ⟶ Spec R) where
  /-- The underlying `O_X`-module `Q`. -/
  bundle : X.Modules
  quasicoherent : SheafOfModules.isQuasicoherent X.ringCatSheaf bundle
  finite : ∀ U : X.Opens, IsAffineOpen U →
    Module.Finite ((X.presheaf ⋙ forget₂ CommRingCat RingCat).obj (op U))
      (bundle.toCommPresheaf.obj (op U))
  projective : ∀ U : X.Opens, IsAffineOpen U →
    Module.Projective ((X.presheaf ⋙ forget₂ CommRingCat RingCat).obj (op U))
      (bundle.toCommPresheaf.obj (op U))
  /-- The polar pairing `Q ⊗ Q → ω_X`. -/
  pairing : bundle.toCommPresheaf ⊗ bundle.toCommPresheaf ⟶
    (relativeDifferentials f).toCommPresheaf
  /-- The quadratic form `q : Q(U) → ω(U)`. -/
  quad : ∀ U : X.Opens, QuadraticMap (X.presheaf.obj (op U)) (bundle.toCommPresheaf.obj (op U))
    ((relativeDifferentials f).toCommPresheaf.obj (op U))
  polar_eq : ∀ (U : X.Opens) (x y), QuadraticMap.polar (quad U) x y =
    Modules.sectionPairing pairing U x y
  natural : ∀ {U V : X.Opens} (i : V ⟶ U) (x), quad V (bundle.toCommPresheaf.map i.op x) =
    (relativeDifferentials f).toCommPresheaf.map i.op (quad U x)
  perfect : ∀ U : X.Opens, IsAffineOpen U →
    (Modules.sectionPairing pairing U).IsSymmetricPerfectPairing

end AlgebraicGeometry.Scheme

namespace Submodule

variable {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M] (P : Submodule A M) (t : A)

/-- The Tate module `V = lim_m colim_n H⁰(Q(nD)/Q(-mD)) = lim_m M/t^m P` of a lattice `P = Q(U)`
in `M = Q(U ∖ D)`, `D = V(t)`: the compatible families in `∏_m M/t^m P`.
See more: beilinson-drinfeld-hitchin, 4.2.14, Example (p.146).
Catalogue: rt-con-family-tate-lagrangian-triple-attached-relative-cartier-divi. -/
def cartierTateSpace : Submodule A (∀ m : ℕ, M ⧸ t ^ m • P) where
  carrier := {x | ∀ m n (h : m ≤ n), factor (show t ^ n • P ≤ t ^ m • P by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    intro y hy
    obtain ⟨b, hb, rfl⟩ := (mem_smul_pointwise_iff_exists _ _ _).1 hy
    exact (mem_smul_pointwise_iff_exists _ _ _).2
      ⟨t ^ d • b, P.smul_mem _ hb, by rw [pow_add, mul_smul]⟩) (x n) = x m}
  add_mem' hx hy m n h := by simp only [Pi.add_apply, map_add, hx m n h, hy m n h]
  zero_mem' _ _ _ := by simp only [Pi.zero_apply, map_zero]
  smul_mem' c _ hx m n h := by simp only [Pi.smul_apply, map_smul, hx m n h]

/-- The limit topology on `V`, induced from `∏_m M/t^m P` with discrete factors: the
`lim_m t^k P/t^m P` are a base of neighbourhoods of `0` (the topology of the Tate module).
A `def`, not an instance: when `M` is topological, the subspace topology of `∀ m, M ⧸ t^m • P`
is another (different) topology on the same subtype; use it via `attribute [local instance]`.
See more: beilinson-drinfeld-hitchin, 4.2.14, Example (p.146).
Catalogue: rt-con-family-tate-lagrangian-triple-attached-relative-cartier-divi. -/
@[instance_reducible]
def cartierTateTopology : TopologicalSpace (P.cartierTateSpace t) :=
  TopologicalSpace.induced Subtype.val (@Pi.topologicalSpace ℕ _ fun _ => ⊥)

/-- The c-lattice `L₊ = lim_m H⁰(Q/Q(-mD)) = lim_m P/t^m P ⊆ V`.
See more: beilinson-drinfeld-hitchin, 4.2.14, Example (p.146).
Catalogue: rt-con-family-tate-lagrangian-triple-attached-relative-cartier-divi. -/
def cartierTatePlus : Submodule A (P.cartierTateSpace t) :=
  (Submodule.pi Set.univ fun m => P.map (t ^ m • P).mkQ).comap (P.cartierTateSpace t).subtype

/-- The map `M → V`, `x ↦ (x mod t^m P)_m`: sections on `U ∖ D` to the formal punctured
neighbourhood of `D`.
See more: beilinson-drinfeld-hitchin, 4.2.14, Example (p.146).
Catalogue: rt-con-family-tate-lagrangian-triple-attached-relative-cartier-divi. -/
def cartierTateDiag : M →ₗ[A] P.cartierTateSpace t :=
  LinearMap.codRestrict _ (LinearMap.pi fun m => (t ^ m • P).mkQ) fun x _ _ _ => factor_mk _ x

/-- The d-lattice `L₋ = H⁰(X_R ∖ D, Q) ⊆ V`, the image of the `R`-module `Γ ⊆ M`.
See more: beilinson-drinfeld-hitchin, 4.2.14, Example (p.146).
Catalogue: rt-con-family-tate-lagrangian-triple-attached-relative-cartier-divi. -/
def cartierTateMinus {R : Type*} [CommRing R] [Algebra R A] [Module R M] [IsScalarTower R A M]
    (Γ : Submodule R M) : Submodule R (P.cartierTateSpace t) :=
  Γ.map ((P.cartierTateDiag t).restrictScalars R)

variable {k : Type*} [Field k] [Algebra k A] [Module k M] [IsScalarTower k A M]

/-- The space `V = H⁰(X, Q₀^⊥/Q₀) = Q₀^⊥(U)/Q₀(U)` of the triple of `Q₀ ⊆ Q ⊆ Q₀^⊥` (4.2.2), for
the lattices `P₀ = Q₀(U) ≤ P₀' = Q₀^⊥(U)` of `M`.
See more: beilinson-drinfeld-hitchin, 4.2.10, unnumbered.
Catalogue: rt-con-pf-q0-pfaffian-q-computed-relative-subsheaf-q0. -/
abbrev SubsheafTripleSpace (P₀ P₀' : Submodule A M) : Type _ :=
  ↥P₀' ⧸ P₀.comap P₀'.subtype

/-- `L₊ = H⁰(X, Q/Q₀) = Q(U)/Q₀(U) ⊆ V`, for the lattice `P = Q(U)`.
See more: beilinson-drinfeld-hitchin, 4.2.10, unnumbered.
Catalogue: rt-con-pf-q0-pfaffian-q-computed-relative-subsheaf-q0. -/
def subsheafTriplePlus (P₀ P P₀' : Submodule A M) : Submodule A (SubsheafTripleSpace P₀ P₀') :=
  (P.comap P₀'.subtype).map (mkQ _)

/-- `L₋ = H⁰(X, Q₀^⊥) → V`: the classes of the sections `Γ = Q(X ∖ S)` lying in `Q₀^⊥(U)`.
See more: beilinson-drinfeld-hitchin, 4.2.10, unnumbered.
Catalogue: rt-con-pf-q0-pfaffian-q-computed-relative-subsheaf-q0. -/
def subsheafTripleMinus (P₀ P₀' : Submodule A M) (Γ : Submodule k M) :
    Submodule k (SubsheafTripleSpace P₀ P₀') :=
  (Γ.comap (P₀'.subtype.restrictScalars k)).map ((mkQ _).restrictScalars k)

/-- `Pf_{Q₀}(Q) = Pf(V; L₊, L₋) = det(L₊ ∩ L₋)` for the triple of `Q₀` (as
`LinearMap.BilinForm.LagrangianTriple.pfaffian`; the residue form is not needed for the line).
See more: beilinson-drinfeld-hitchin, 4.2.10, unnumbered.
Catalogue: rt-con-pf-q0-pfaffian-q-computed-relative-subsheaf-q0. -/
abbrev subsheafPfaffian (P₀ P P₀' : Submodule A M) (Γ : Submodule k M) : Type _ :=
  detLine k ↥((subsheafTriplePlus P₀ P P₀').restrictScalars k ⊓ subsheafTripleMinus P₀ P₀' Γ)

/-- For `Q₀ ⊆ Q̃₀` (`P₀ = Q₀(U) ≤ P₁ = Q̃₀(U)`, `P₁' = Q̃₀^⊥(U) ≤ P₀' = Q₀^⊥(U)`, and
`Q₀ ⊆ Q ⊆ Q̃₀^⊥`): the map `L₊ ∩ L₋ → L̃₊ ∩ L̃₋` of the subquotient `(Ṽ; L̃₊, L̃₋)` of
`(V; L₊, L₋)` by `Λ = H⁰(X, Q̃₀/Q₀)` (4.2.11). `Λ^⊥ ⊆ V` is the image of `P₁'`, and the map
`Λ^⊥ → Λ^⊥/Λ = Ṽ = P₁'/P₁` sends the class of `x ∈ P₁'` mod `P₀` to its class mod `P₁`;
`L₊ ∩ L₋ ⊆ Λ^⊥` since `Q ⊆ Q̃₀^⊥`.
See more: beilinson-drinfeld-hitchin, 4.2.10, unnumbered, and 4.2.11, equation (178).
Catalogue: rt-def-pfaffian-line-bundle. -/
noncomputable def subsheafTripleInfMap {P₀ P P₀' P₁ P₁' : Submodule A M} (Γ : Submodule k M)
    (h₀ : P₀ ≤ P₁) (h₀' : P₁' ≤ P₀') (hP : P ≤ P₁') (hP₀ : P₀ ≤ P) :
    ↥((subsheafTriplePlus P₀ P P₀').restrictScalars k ⊓ subsheafTripleMinus P₀ P₀' Γ) →ₗ[k]
      ↥((subsheafTriplePlus P₁ P P₁').restrictScalars k ⊓ subsheafTripleMinus P₁ P₁' Γ) :=
  let g := (P₀.comap P₀'.subtype).mkQ ∘ₗ inclusion h₀'
  let f := (factor (p := LinearMap.ker g) (p' := P₁.comap P₁'.subtype) fun z hz => by
    have h : inclusion h₀' z ∈ P₀.comap P₀'.subtype := (Quotient.mk_eq_zero _).1 hz
    exact h₀ h) ∘ₗ g.quotKerEquivRange.symm.toLinearMap
  have hf : ∀ (x : P₀') (hx : x.1 ∈ P₁') (h : mkQ _ x ∈ LinearMap.range g),
      f ⟨mkQ _ x, h⟩ = mkQ _ ⟨x.1, hx⟩ := fun x hx h => by
    have e : g.quotKerEquivRange.symm ⟨mkQ _ x, h⟩ = (LinearMap.ker g).mkQ ⟨x.1, hx⟩ :=
      (LinearEquiv.symm_apply_eq _).2 (Subtype.ext rfl)
    simp only [f, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply]
    rw [e]
    rfl
  have hP' : ∀ x : P₀', x.1 ∈ P → mkQ _ x ∈ LinearMap.range g := fun x hxP =>
    ⟨⟨x.1, hP hxP⟩, rfl⟩
  have hL : ∀ y ∈ (subsheafTriplePlus P₀ P P₀').restrictScalars k ⊓ subsheafTripleMinus P₀ P₀' Γ,
      y ∈ LinearMap.range g := fun y hy => by
    obtain ⟨x, hxP, rfl⟩ := mem_map.1 ((restrictScalars_mem _ _ _).1 (mem_inf.1 hy).1)
    exact hP' x hxP
  { toFun := fun y => ⟨f ⟨y.1, hL y.1 y.2⟩, by
      obtain ⟨hyp, hym⟩ := mem_inf.1 y.2
      obtain ⟨x, hxP, hx⟩ := mem_map.1 ((restrictScalars_mem _ _ _).1 hyp)
      obtain ⟨γ, hγ, hγx⟩ := mem_map.1 hym
      have hxP' : x.1 ∈ P := hxP
      have hd : x.1 - γ.1 ∈ P₀ := (Quotient.eq (P₀.comap P₀'.subtype)).1 (hx.trans hγx.symm)
      have hγ' : γ.1 ∈ P₁' := by
        have h := P₁'.sub_mem (hP hxP') (hP (hP₀ hd))
        rwa [sub_sub_cancel] at h
      rw [show (⟨y.1, hL y.1 y.2⟩ : LinearMap.range g) = ⟨mkQ _ x, hP' x hxP⟩ from
        Subtype.ext hx.symm, hf x (hP hxP)]
      refine mem_inf.2 ⟨(restrictScalars_mem _ _ _).2 (mem_map_of_mem hxP), ?_⟩
      rw [show mkQ (P₁.comap P₁'.subtype) ⟨x.1, hP hxP⟩ = mkQ _ ⟨γ.1, hγ'⟩ from
        (Quotient.eq _).2 (h₀ hd)]
      exact mem_map_of_mem (f := (mkQ _).restrictScalars k) hγ⟩
    map_add' := fun y z => Subtype.ext (by
      change f ⟨(y + z).1, hL _ (y + z).2⟩ = f ⟨y.1, hL _ y.2⟩ + f ⟨z.1, hL _ z.2⟩
      rw [← map_add]
      exact congrArg f (Subtype.ext rfl))
    map_smul' := fun c y => Subtype.ext (by
      change f ⟨(c • y).1, hL _ (c • y).2⟩ = c • f ⟨y.1, hL _ y.2⟩
      rw [show (⟨(c • y).1, hL _ (c • y).2⟩ : LinearMap.range g) =
          algebraMap k A c • ⟨y.1, hL _ y.2⟩ from Subtype.ext (algebra_compatible_smul A c y.1),
        map_smul, ← algebra_compatible_smul]) }

/-- The comparison `Pf_{Q₀}(Q) → Pf_{Q̃₀}(Q)` of 4.2.10–4.2.11 for `Q₀ ⊆ Q̃₀`: the determinant of
the subquotient map `L₊ ∩ L₋ → L̃₊ ∩ L̃₋` (`subsheafTripleInfMap`), when both have the same
dimension (as they do in 4.2.11, where the map is bijective), and `0` otherwise.
The compatibility with `Pf_{Q₀}(Q) ⊗ Pf_{Q₀}(Q⁻) → det RΓ(X, Q)` is not stated (no residue form).
See more: beilinson-drinfeld-hitchin, 4.2.10, unnumbered, and 4.2.11, equation (178).
Catalogue: rt-def-pfaffian-line-bundle. -/
noncomputable def subsheafPfaffianMap {P₀ P P₀' P₁ P₁' : Submodule A M} (Γ : Submodule k M)
    (h₀ : P₀ ≤ P₁) (h₀' : P₁' ≤ P₀') (hP : P ≤ P₁') (hP₀ : P₀ ≤ P) :
    subsheafPfaffian P₀ P P₀' Γ →ₗ[k] subsheafPfaffian P₁ P P₁' Γ :=
  if h : finrank k ↥((subsheafTriplePlus P₀ P P₀').restrictScalars k ⊓
      subsheafTripleMinus P₀ P₀' Γ) = finrank k ↥((subsheafTriplePlus P₁ P P₁').restrictScalars k ⊓
        subsheafTripleMinus P₁ P₁' Γ) then
    (LinearEquiv.ofEq _ _ (by rw [h])).toLinearMap ∘ₗ
      exteriorPower.map _ (subsheafTripleInfMap Γ h₀ h₀' hP hP₀)
  else 0

end Submodule

namespace LinearMap.BilinForm.LagrangianTriple

variable {k V : Type*} [Field k] [Invertible (2 : k)] [AddCommGroup V] [Module k V]

/-- The triple `(V; L₊, L₋)` with the opposite form `-( , )`: the model of `Q⁻`, the bundle `Q`
with the opposite pairing, so `Pf⁻(Q) = Pf(Q⁻)` is `T.neg.pfaffian`.
See more: beilinson-drinfeld-hitchin, 4.2.1, unnumbered (p.133).
Catalogue: rt-con-pfaffian-line-bundle. -/
abbrev neg (T : LagrangianTriple k V) : LagrangianTriple k V where
  form := -T.form
  isSymm := ⟨fun x y => by simp only [LinearMap.neg_apply, T.isSymm.eq x y]⟩
  nondegenerate := ⟨fun x hx => T.nondegenerate.1 x fun y => by
      have h := hx y
      simp only [LinearMap.neg_apply, neg_eq_zero] at h
      exact h,
    fun y hy => T.nondegenerate.2 y fun x => by
      have h := hy x
      simp only [LinearMap.neg_apply, neg_eq_zero] at h
      exact h⟩
  plus := T.plus
  minus := T.minus
  orthogonal_plus := Eq.trans (by
    ext
    simp only [mem_orthogonal_iff, LinearMap.neg_apply, neg_eq_zero]) T.orthogonal_plus
  orthogonal_minus := Eq.trans (by
    ext
    simp only [mem_orthogonal_iff, LinearMap.neg_apply, neg_eq_zero]) T.orthogonal_minus

/-- `f_i : Pf(Q) ≅ Pf(Q⁻)`, `(φ_i)_*` for the isometry `φ_i = i · id : Q → Q⁻` (`i² = -1`), acting
on `Pf = det(L₊ ∩ L₋)` through the determinant; an isomorphism, with inverse `(φ_{-i})_*`
(`i · (-i) = -i² = 1`, so `i` is a unit).
See more: beilinson-drinfeld-hitchin, 4.2.1, unnumbered (p.133).
Catalogue: rt-con-pfaffian-line-bundle. -/
noncomputable def pfaffianToNeg (T : LagrangianTriple k V) (i : k) (hi : i ^ 2 = -1) :
    T.pfaffian ≃ₗ[k] T.neg.pfaffian :=
  have h : ∀ a b : k, a * b = 1 →
      exteriorPower.map _ (a • LinearMap.id) ∘ₗ exteriorPower.map _ (b • LinearMap.id) =
        (LinearMap.id : T.pfaffian →ₗ[k] T.pfaffian) := fun a b hab => by
    rw [← exteriorPower.map_comp, LinearMap.smul_comp, LinearMap.comp_smul, LinearMap.id_comp,
      smul_smul, hab, one_smul, exteriorPower.map_id]
    rfl
  LinearEquiv.ofLinearMap (exteriorPower.map _ (i • LinearMap.id))
    (exteriorPower.map _ ((-i) • LinearMap.id)) (h _ _ (by linear_combination -hi))
    (h _ _ (by linear_combination -hi))

/-- `c_i : Pf(Q)^{⊗2} ≅ det RΓ(X, Q)`: `id ⊗ f_i` followed by an isomorphism
`c : Pf(Q) ⊗ Pf⁻(Q) ≅ det RΓ(X, Q)` (that of 4.2.9, not constructed in the library).
See more: beilinson-drinfeld-hitchin, 4.2.1, unnumbered (p.133).
Catalogue: rt-con-pfaffian-line-bundle. -/
noncomputable def pfaffianSqToDet (T : LagrangianTriple k V)
    (c : T.pfaffian ⊗[k] T.neg.pfaffian ≃ₗ[k] detTriple T.plus T.minus) (i : k)
    (hi : i ^ 2 = -1) : T.pfaffian ⊗[k] T.pfaffian ≃ₗ[k] detTriple T.plus T.minus :=
  (TensorProduct.congr (LinearEquiv.refl k T.pfaffian) (T.pfaffianToNeg i hi)).trans c

end LinearMap.BilinForm.LagrangianTriple
