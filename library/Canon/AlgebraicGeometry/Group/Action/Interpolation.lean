import Canon.AlgebraicGeometry.Group.Action.Hyperbolic
import Canon.AlgebraicGeometry.Perverse.SixFunctor
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.Ideal.Quotient.Operations

universe w u v₁ v₂ u₁ u₂

open CategoryTheory Limits

noncomputable section

namespace AlgebraicGeometry

variable {k : Type u} [CommRing k]

/-- The family of hyperbolas `X = 𝔸² = Spec k[τ₁, τ₂]`, `R ↦ R × R`, over `𝔸¹` by
`hyperbolaFamilyProj`.
See more: drinfeld-gaitsgory-braden, §2.1.1, equation (2.1).
Catalogue: rt-con-family-hyperbolas-x-1. -/
abbrev hyperbolaFamily : CommAlgCat.{u} k ⥤ Type u where
  obj R := R × R
  map f := ↾fun τ => (f τ.1, f τ.2)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The structure map `X → 𝔸¹`, `(τ₁, τ₂) ↦ τ₁τ₂`.
See more: drinfeld-gaitsgory-braden, §2.1.1, equation (2.1).
Catalogue: rt-con-family-hyperbolas-x-1. -/
def hyperbolaFamilyProj : hyperbolaFamily (k := k) ⟶ forget (CommAlgCat.{u} k) where
  app _ := ↾fun τ => τ.1 * τ.2
  naturality _ _ f := ConcreteCategory.hom_ext _ _ fun τ => (map_mul f.hom τ.1 τ.2).symm

/-- The fibre `X_t` of `X` over a `k`-point `t` of `𝔸¹`: a hyperbola for `t ≠ 0`, the coordinate
cross `τ₁τ₂ = 0` for `t = 0`.
See more: drinfeld-gaitsgory-braden, §2.1.1, equation (2.1).
Catalogue: rt-con-family-hyperbolas-x-1. -/
def hyperbolaFiber (t : k) : Subfunctor (hyperbolaFamily (k := k)) where
  obj R := {τ | hyperbolaFamilyProj.app R τ = algebraMap k R t}
  map {_ R'} f τ h := show hyperbolaFamilyProj.app R' (hyperbolaFamily.map f τ) = _ from
    (ConcreteCategory.congr_hom (hyperbolaFamilyProj.naturality f) τ).trans
      ((congrArg f.hom h).trans (f.hom.commutes t))

/-- The branch `X₀⁺ = {τ₂ = 0}` of the coordinate cross `X₀`.
See more: drinfeld-gaitsgory-braden, §2.1.1, equation (2.1).
Catalogue: rt-con-family-hyperbolas-x-1. -/
def hyperbolaFiberPos : Subfunctor (hyperbolaFamily (k := k)) where
  obj _ := {τ | τ.2 = 0}
  map f τ (h : τ.2 = 0) := show f τ.2 = 0 by rw [h, map_zero]

/-- The branch `X₀⁻ = {τ₁ = 0}` of the coordinate cross `X₀`.
See more: drinfeld-gaitsgory-braden, §2.1.1, equation (2.1).
Catalogue: rt-con-family-hyperbolas-x-1. -/
def hyperbolaFiberNeg : Subfunctor (hyperbolaFamily (k := k)) where
  obj _ := {τ | τ.1 = 0}
  map f τ (h : τ.1 = 0) := show f τ.1 = 0 by rw [h, map_zero]

/-- The tautological action of the monoid `𝔸¹ × 𝔸¹` on `X`, `(λ₁, λ₂) · (τ₁, τ₂) = (λ₁τ₁, λ₂τ₂)`:
Mathlib's regular action `l • τ = l * τ` of the monoid `R × R` on itself, covering `λ₁λ₂ ·` on
`𝔸¹`; on units it is the action of `𝔾ₘ × 𝔾ₘ` (`(R × R)ˣ ≃* Rˣ × Rˣ`, `MulEquiv.prodUnits`).
See more: drinfeld-gaitsgory-braden, §2.1.3(ii)-(iii), unnumbered.
Catalogue: rt-con-tautological-1-1-action-hyperbola-family-x. -/
def hyperbolaSmul {R : CommAlgCat.{u} k} (l : R × R) (τ : hyperbolaFamily.obj R) :
    hyperbolaFamily.obj R :=
  l • τ

/-- The anti-diagonal `𝔾ₘ`-action on `X`, `t · (τ₁, τ₂) = (tτ₁, t⁻¹τ₂)`: the `𝔾ₘ × 𝔾ₘ`-action
restricted along `t ↦ (t, t⁻¹)`. It preserves the fibres `X_t`.
See more: drinfeld-gaitsgory-braden, §2.1.3(ii)-(iii), §2.1.4, unnumbered.
Catalogue: rt-con-tautological-1-1-action-hyperbola-family-x, rt-con-anti-diagonal-gm-action-x-s. -/
def hyperbolaAntidiagonalAction : GmAction (hyperbolaFamily (k := k)) where
  smul t τ := hyperbolaSmul ((t : _), ((t⁻¹ : _ˣ) : _)) τ
  one_smul τ := by simp only [hyperbolaSmul, inv_one, Units.val_one, Prod.mk_one_one, one_smul]
  mul_smul s t τ := by
    simp only [hyperbolaSmul, smul_smul, Prod.mk_mul_mk, mul_inv, Units.val_mul]
  map_smul f t τ := Prod.ext (map_mul f.hom _ _) (map_mul f.hom _ _)

/-- The anti-diagonal `𝔾ₘ`-action on the fibre `X_t`, `s · (τ₁, τ₂) = (sτ₁, s⁻¹τ₂)`: the
restriction of `hyperbolaAntidiagonalAction`, which preserves `τ₁τ₂`.
See more: drinfeld-gaitsgory-braden, §2.1.4, §2.2.1, unnumbered.
Catalogue: rt-con-tautological-1-1-action-hyperbola-family-x, rt-con-anti-diagonal-gm-action-x-s. -/
def hyperbolaFiberAction (t : k) : GmAction (hyperbolaFiber t).toFunctor where
  smul s τ := ⟨hyperbolaAntidiagonalAction.smul s τ.1,
    show (s : _) * τ.1.1 * (((s⁻¹ : _ˣ) : _) * τ.1.2) = _ by
      rw [mul_mul_mul_comm, Units.mul_inv, one_mul]; exact τ.2⟩
  one_smul τ := Subtype.ext (hyperbolaAntidiagonalAction.one_smul τ.1)
  mul_smul s s' τ := Subtype.ext (hyperbolaAntidiagonalAction.mul_smul s s' τ.1)
  map_smul f s τ := Subtype.ext (hyperbolaAntidiagonalAction.map_smul f s τ.1)

/-- `R[τ₁, τ₂]/(τ₁τ₂ − t)`, the coordinate ring of the fibre `X_t = Spec R ×_{𝔸¹} X`
over `t ∈ 𝔸¹(R)`.
See more: drinfeld-gaitsgory-braden, §2.2.1, unnumbered.
Catalogue: rt-def-interpolation-space-z-attached-gm-space-z. -/
abbrev hyperbolaRing (R : CommAlgCat.{u} k) (t : R) : CommAlgCat.{u} k :=
  .of k (MvPolynomial (Fin 2) R ⧸
    Ideal.span {MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.C t})

namespace hyperbolaRing

variable {R S : CommAlgCat.{u} k}

/-- The structure map `R → R[τ₁, τ₂]/(τ₁τ₂ − t)`.
See more: drinfeld-gaitsgory-braden, §2.2.1, unnumbered.
Catalogue: rt-def-interpolation-space-z-attached-gm-space-z. -/
abbrev ι (R : CommAlgCat.{u} k) (t : R) : R ⟶ hyperbolaRing R t :=
  CommAlgCat.ofHom ((Ideal.Quotient.mkₐ k _).comp (IsScalarTower.toAlgHom k R _))

/-- The coordinates `τ₁` (`i = 0`) and `τ₂` (`i = 1`) on `X_t`.
See more: drinfeld-gaitsgory-braden, §2.2.1, unnumbered.
Catalogue: rt-def-interpolation-space-z-attached-gm-space-z. -/
abbrev τ (R : CommAlgCat.{u} k) (t : R) (i : Fin 2) : hyperbolaRing R t :=
  Ideal.Quotient.mk _ (MvPolynomial.X i)

/-- The map `R[τ₁, τ₂]/(τ₁τ₂ − t) → S` extending `f : R → S` by `τ₁ ↦ x`, `τ₂ ↦ y` for
`xy = f(t)`, i.e. the `S`-point `(x, y)` of `X_t`.
See more: drinfeld-gaitsgory-braden, §2.2.1, unnumbered.
Catalogue: rt-def-interpolation-space-z-attached-gm-space-z. -/
def lift {t : R} (f : R ⟶ S) (x y : S) (h : x * y = f.hom t) : hyperbolaRing R t ⟶ S :=
  CommAlgCat.ofHom <| Ideal.Quotient.liftₐ _ (((MvPolynomial.aeval ![x, y]).restrictScalars k).comp
    (MvPolynomial.mapAlgHom f.hom)) fun p hp => by
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hp
      simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, AlgHom.coe_comp,
        AlgHom.coe_restrictScalars', MvPolynomial.aeval_eq_eval, Function.comp_apply,
        MvPolynomial.mapAlgHom_apply, map_mul, map_sub, MvPolynomial.map_X, MvPolynomial.map_C,
        RingHom.coe_coe, MvPolynomial.eval_map, MvPolynomial.eval_X, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, h, MvPolynomial.eval_C, sub_self, mul_zero]

/-- `lift f x y h` on the class of `p ∈ R[τ₁, τ₂]` is `p(x, y)` with coefficients pushed along `f`.
See more: drinfeld-gaitsgory-braden, §2.2.1, unnumbered.
Catalogue: rt-def-interpolation-space-z-attached-gm-space-z. -/
@[simp] lemma lift_mk {t : R} (f : R ⟶ S) (x y : S) (h : x * y = f.hom t)
    (p : MvPolynomial (Fin 2) R) : (lift f x y h).hom (Ideal.Quotient.mk _ p) =
      MvPolynomial.aeval ![x, y] (MvPolynomial.map (f.hom : R →+* S) p) := rfl

/-- The base change `X_{t'} → X_t` along `φ : R → S` with `φ(t) = t'`, on coordinate rings.
See more: drinfeld-gaitsgory-braden, §2.2.1, unnumbered.
Catalogue: rt-def-interpolation-space-z-attached-gm-space-z. -/
def map' (φ : R ⟶ S) (t : R) (t' : S) (h : φ.hom t = t') : hyperbolaRing R t ⟶ hyperbolaRing S t' :=
  lift (φ ≫ ι S t') (τ S t' 0) (τ S t' 1) (by
    subst h
    rw [← map_mul]
    exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton_self
      (MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.C (φ.hom t) : MvPolynomial (Fin 2) S)))

/-- The base change `X_{φ(t)} → X_t` along `φ : R → S`, on coordinate rings.
See more: drinfeld-gaitsgory-braden, §2.2.1, unnumbered.
Catalogue: rt-def-interpolation-space-z-attached-gm-space-z. -/
abbrev map (φ : R ⟶ S) (t : R) : hyperbolaRing R t ⟶ hyperbolaRing S (φ.hom t) := map' φ t _ rfl

/-- The anti-diagonal action of `s ∈ 𝔾ₘ(R)` on `X_t`, `τ₁ ↦ sτ₁`, `τ₂ ↦ s⁻¹τ₂`.
See more: drinfeld-gaitsgory-braden, §2.2.1, unnumbered.
Catalogue: rt-def-interpolation-space-z-attached-gm-space-z. -/
def scale (s : Rˣ) (t : R) : hyperbolaRing R t ⟶ hyperbolaRing R t :=
  lift (ι R t) ((ι R t).hom s * τ R t 0) ((ι R t).hom ↑s⁻¹ * τ R t 1) (by
    rw [mul_mul_mul_comm, ← map_mul (ι R t).hom, Units.mul_inv, map_one, one_mul, ← map_mul]
    exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton_self
      (MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.C t : MvPolynomial (Fin 2) R)))

/-- Evaluation at `σ₁(t) = (1, t)`.
See more: drinfeld-gaitsgory-braden, §2.2.2, unnumbered.
Catalogue: rt-con-structure-morphisms-1-2-p-interpolation-space. -/
def evalSection₁ (t : R) : hyperbolaRing R t ⟶ R :=
  lift (𝟙 R) 1 t (by rw [CommAlgCat.hom_id, AlgHom.id_apply, one_mul])

/-- Evaluation at `σ₂(t) = (t, 1)`.
See more: drinfeld-gaitsgory-braden, §2.2.2, unnumbered.
Catalogue: rt-con-structure-morphisms-1-2-p-interpolation-space. -/
def evalSection₂ (t : R) : hyperbolaRing R t ⟶ R :=
  lift (𝟙 R) t 1 (by rw [CommAlgCat.hom_id, AlgHom.id_apply, mul_one])

/-- For `t = 0`, restriction along `𝔸¹ ≅ X₀⁺ ⊆ X₀`, `s ↦ (s, 0)`.
See more: drinfeld-gaitsgory-braden, §2.2.7, equation (2.9).
Catalogue: rt-con-canonical-morphism-degenerate-fiber-attractor-repeller-fiber. -/
def restrictPos {t : R} (h : t = 0) : hyperbolaRing R t ⟶ GmAction.polyFunctor.obj R :=
  lift (GmAction.polyC R) Polynomial.X 0 (by
    rw [h, map_zero]; exact mul_zero (Polynomial.X : Polynomial R))

/-- For `t = 0`, restriction along `𝔸¹₋ ≅ X₀⁻ ⊆ X₀`, `s ↦ (0, s)`.
See more: drinfeld-gaitsgory-braden, §2.2.7, equation (2.9).
Catalogue: rt-con-canonical-morphism-degenerate-fiber-attractor-repeller-fiber. -/
def restrictNeg {t : R} (h : t = 0) : hyperbolaRing R t ⟶ GmAction.polyFunctor.obj R :=
  lift (GmAction.polyC R) 0 Polynomial.X (by
    rw [h, map_zero]; exact zero_mul (Polynomial.X : Polynomial R))

end hyperbolaRing

/-- Helper tactic: normalises the values of maps out of `R[τ₁, τ₂]/(τ₁τ₂ − t)` (coefficients,
`![x, y]`, the maps of `𝔸¹ = Spec R[X]`).
See more: drinfeld-gaitsgory-braden, §2.2.1, unnumbered.
Catalogue: rt-def-interpolation-space-z-attached-gm-space-z. -/
local macro "hyperbola_norm" : tactic => `(tactic|
  simp only [GmAction.polyFunctor, Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue,
    Fin.zero_eta, Fin.mk_one, Int.reduceNeg, AlgHom.coe_comp, AlgHom.coe_restrictScalars',
    AlgHom.coe_id, AlgHom.id_toRingHom, id_eq, Function.comp_apply, MvPolynomial.aeval_eq_eval,
    MvPolynomial.eval_map, MvPolynomial.eval_X, MvPolynomial.eval_C, MvPolynomial.mapAlgHom_apply,
    MvPolynomial.map_X, MvPolynomial.map_C, MvPolynomial.algebraMap_eq, map_mul, map_one,
    RingHom.coe_coe, RingHom.id_apply, RingHomCompTriple.comp_apply, Matrix.cons_val,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, CommAlgCat.hom_id,
    CommAlgCat.hom_comp, CommAlgCat.ofHom_comp, Category.id_comp, Category.assoc,
    ConcreteCategory.hom_ofHom, Algebra.algebraMap_self, Ideal.Quotient.mkₐ_eq_mk,
    IsScalarTower.coe_toAlgHom', Polynomial.CAlgHom_apply, zpow_ofNat, zpow_neg, pow_one])

/-- Helper tactic: evaluates maps out of `R[τ₁, τ₂]/(τ₁τ₂ − t)` on `R`, `τ₁`, `τ₂`.
See more: drinfeld-gaitsgory-braden, §2.2.1, unnumbered.
Catalogue: rt-def-interpolation-space-z-attached-gm-space-z. -/
local macro "hyperbola_simp" : tactic => `(tactic| (
  try unfold hyperbolaRing.map
  try unfold hyperbolaRing.map'
  try unfold hyperbolaRing.scale
  try unfold hyperbolaRing.evalSection₁
  try unfold hyperbolaRing.evalSection₂
  try unfold hyperbolaRing.restrictPos
  try unfold hyperbolaRing.restrictNeg
  try simp only [CommAlgCat.hom_comp, CommAlgCat.hom_ofHom, AlgHom.comp_apply,
    Ideal.Quotient.mkₐ_eq_mk, IsScalarTower.coe_toAlgHom', MvPolynomial.algebraMap_eq]
  repeat (
    first | rw [hyperbolaRing.lift_mk] | erw [hyperbolaRing.lift_mk]
    try rw [MvPolynomial.map_C, MvPolynomial.aeval_C]
    try rw [MvPolynomial.map_X, MvPolynomial.aeval_X]
    try hyperbola_norm)
  try hyperbola_norm
  try erw [AlgHom.restrictScalars_apply]
  try erw [Polynomial.aeval_C]
  try erw [Polynomial.aeval_X]
  try erw [Polynomial.aeval_zero, mul_zero]
  try first
    | exact Polynomial.map_C _
    | exact Polynomial.map_X _
    | exact Polynomial.map_zero _
    | exact Polynomial.aeval_zero _
    | exact (Polynomial.aeval_zero _).symm
  try rfl))

/-- Helper tactic: two maps out of `R[τ₁, τ₂]/(τ₁τ₂ − t)` agree if they agree on `R`, `τ₁`, `τ₂`.
See more: drinfeld-gaitsgory-braden, §2.2.1, unnumbered.
Catalogue: rt-def-interpolation-space-z-attached-gm-space-z. -/
local macro "hyperbola_ext" : tactic => `(tactic| (
  refine CommAlgCat.hom_ext ?_
  refine Ideal.Quotient.algHom_ext _
    (MvPolynomial.algHom_ext' (AlgHom.ext fun r => ?_) fun i => ?_)
  · hyperbola_simp
  · fin_cases i <;> hyperbola_simp))

namespace GmAction

variable {Z : CommAlgCat.{u} k ⥤ Type (max u w)}

/-- The interpolation space `Z̃` over `𝔸¹`: an `R`-point is `t ∈ 𝔸¹(R)` and a `𝔾ₘ`-equivariant
map `X_t → Z`, `X_t` with the anti-diagonal action, i.e. `Maps_{𝔸¹}(S, Z̃) = Maps(X_S, Z)^{𝔾ₘ}`.
See more: drinfeld-gaitsgory-braden, §2.2.1, unnumbered.
Catalogue: rt-def-interpolation-space-z-attached-gm-space-z. -/
def interpolationSpace (a : GmAction Z) : CommAlgCat.{u} k ⥤ Type (max u w) where
  obj R := {x : Σ t : R, Z.obj (hyperbolaRing R t) // ∀ (R' : CommAlgCat.{u} k) (φ : R ⟶ R')
    (t' : R') (h : φ.hom x.1 = t') (s : R'ˣ),
      Z.map (hyperbolaRing.scale s t') (Z.map (hyperbolaRing.map' φ x.1 t' h) x.2) =
        a.smul (Units.map ((hyperbolaRing.ι R' t').hom : R' →* _) s)
          (Z.map (hyperbolaRing.map' φ x.1 t' h) x.2)}
  map {R R'} g := ↾fun x => ⟨⟨g.hom x.1.1, Z.map (hyperbolaRing.map g x.1.1) x.1.2⟩,
    fun R'' φ t'' h s => by
      have e : ∀ (t : R) (h : φ.hom (g.hom t) = t'') (h' : (g ≫ φ).hom t = t''),
          hyperbolaRing.map g t ≫ hyperbolaRing.map' φ (g.hom t) t'' h =
            hyperbolaRing.map' (g ≫ φ) t t'' h' := fun _ _ _ => by hyperbola_ext
      simpa only [← Functor.map_comp_apply, e x.1.1 h ((comp_apply g φ x.1.1).trans h)] using
        x.2 R'' (g ≫ φ) t'' ((comp_apply g φ x.1.1).trans h) s⟩
  map_id R := ConcreteCategory.hom_ext _ _ fun x => by
    refine Subtype.ext <| Sigma.ext rfl <| heq_of_eq ?_
    have e : ∀ t : R, hyperbolaRing.map (𝟙 R) t = 𝟙 _ := fun _ => by hyperbola_ext
    exact (congrArg (fun f => Z.map f x.1.2) (e x.1.1)).trans (Z.map_id_apply _ _)
  map_comp {R R' R''} f g := ConcreteCategory.hom_ext _ _ fun x => Subtype.ext <| by
    obtain ⟨⟨t, z⟩, hz⟩ := x
    have H : ∀ (b : R'') (hb : (f ≫ g).hom t = b), HEq (Z.map (hyperbolaRing.map (f ≫ g) t) z)
        (Z.map (hyperbolaRing.map' (f ≫ g) t b hb) z) := by rintro b rfl; rfl
    have e : hyperbolaRing.map' (f ≫ g) t (g.hom (f.hom t)) (comp_apply f g t) =
        hyperbolaRing.map f t ≫ hyperbolaRing.map g (f.hom t) := by hyperbola_ext
    refine Sigma.ext (comp_apply f g t) ((H (g.hom (f.hom t)) (comp_apply f g t)).trans
      (heq_of_eq ?_))
    change Z.map _ z = Z.map (hyperbolaRing.map g (f.hom t)) (Z.map (hyperbolaRing.map f t) z)
    rw [e, Functor.map_comp_apply]

/-- The fibre `Z̃_t = Maps_{𝔾ₘ}(X_t, Z)` of `Z̃` over a `k`-point `t` of `𝔸¹`.
See more: drinfeld-gaitsgory-braden, §2.2.1, equation (2.5).
Catalogue: rt-def-interpolation-space-z-attached-gm-space-z. -/
def interpolationFiber (a : GmAction Z) (t : k) : Subfunctor a.interpolationSpace where
  obj R := {x | x.1.1 = algebraMap k R t}
  map g x (h : x.1.1 = _) := show g.hom x.1.1 = _ by rw [h]; exact g.hom.commutes t

/-- The tautological projection `Z̃ → 𝔸¹`, `(t, z) ↦ t`.
See more: drinfeld-gaitsgory-braden, §2.2.2, equation (2.6).
Catalogue: rt-con-structure-morphisms-1-2-p-interpolation-space. -/
def interpolationToLine (a : GmAction Z) :
    a.interpolationSpace ⟶ forget (CommAlgCat.{u} k) ⋙ uliftFunctor.{w} where
  app _ := ↾fun x => ULift.up x.1.1
  naturality _ _ _ := rfl

/-- `π₁ : Z̃ → Z`, restriction along the section `σ₁(t) = (1, t)`: `(t, z) ↦ z(1, t)`.
See more: drinfeld-gaitsgory-braden, §2.2.2, unnumbered.
Catalogue: rt-con-structure-morphisms-1-2-p-interpolation-space. -/
def interpolationProj₁ (a : GmAction Z) : a.interpolationSpace ⟶ Z where
  app R := ↾fun x => Z.map (hyperbolaRing.evalSection₁ x.1.1) x.1.2
  naturality R R' g := ConcreteCategory.hom_ext _ _ fun x => by
    have e : ∀ t : R, hyperbolaRing.map g t ≫ hyperbolaRing.evalSection₁ (g.hom t) =
        hyperbolaRing.evalSection₁ t ≫ g := fun _ => by hyperbola_ext
    change Z.map (hyperbolaRing.evalSection₁ (g.hom x.1.1))
        (Z.map (hyperbolaRing.map g x.1.1) x.1.2) =
      Z.map g (Z.map (hyperbolaRing.evalSection₁ x.1.1) x.1.2)
    rw [← Functor.map_comp_apply, e x.1.1, Functor.map_comp_apply]

/-- `π₂ : Z̃ → Z`, restriction along the section `σ₂(t) = (t, 1)`: `(t, z) ↦ z(t, 1)`.
See more: drinfeld-gaitsgory-braden, §2.2.2, unnumbered.
Catalogue: rt-con-structure-morphisms-1-2-p-interpolation-space. -/
def interpolationProj₂ (a : GmAction Z) : a.interpolationSpace ⟶ Z where
  app R := ↾fun x => Z.map (hyperbolaRing.evalSection₂ x.1.1) x.1.2
  naturality R R' g := ConcreteCategory.hom_ext _ _ fun x => by
    have e : ∀ t : R, hyperbolaRing.map g t ≫ hyperbolaRing.evalSection₂ (g.hom t) =
        hyperbolaRing.evalSection₂ t ≫ g := fun _ => by hyperbola_ext
    change Z.map (hyperbolaRing.evalSection₂ (g.hom x.1.1))
        (Z.map (hyperbolaRing.map g x.1.1) x.1.2) =
      Z.map g (Z.map (hyperbolaRing.evalSection₂ x.1.1) x.1.2)
    rw [← Functor.map_comp_apply, e x.1.1, Functor.map_comp_apply]

/-- `p̃ = (p, π₁, π₂) : Z̃ → 𝔸¹ × Z × Z` (2.6).
See more: drinfeld-gaitsgory-braden, §2.2.2, equation (2.6).
Catalogue: rt-con-structure-morphisms-1-2-p-interpolation-space. -/
def interpolationStructureMap (a : GmAction Z) :
    a.interpolationSpace ⟶ (forget (CommAlgCat.{u} k) ⋙ uliftFunctor.{w}) ⨯ (Z ⨯ Z) :=
  prod.lift a.interpolationToLine (prod.lift a.interpolationProj₁ a.interpolationProj₂)

/-- See more: drinfeld-gaitsgory-braden, §2.2.7, equation (2.8).
Catalogue: rt-con-canonical-morphism-degenerate-fiber-attractor-repeller-fiber. -/
def interpolationZeroRestrict (a : GmAction Z) (n : ℤ)
    (ρ : ∀ {R : CommAlgCat.{u} k} {t : R}, t = 0 → (hyperbolaRing R t ⟶ polyFunctor.obj R))
    (hmap : ∀ {R R' : CommAlgCat.{u} k} (φ : R ⟶ R') {t : R} (h : t = 0) (h' : φ.hom t = 0),
      ρ h ≫ polyFunctor.map φ = hyperbolaRing.map φ t ≫ ρ h')
    (hscale : ∀ {R : CommAlgCat.{u} k} (s : Rˣ) {t : R} (h : t = 0),
      ρ h ≫ polyScale ((s ^ n : Rˣ) : R) = hyperbolaRing.scale s t ≫ ρ h)
    (hunit : ∀ {R : CommAlgCat.{u} k} {t : R} (h : t = 0) (r : R),
      (ρ h).hom ((hyperbolaRing.ι R t).hom r) = Polynomial.C r) :
    (a.interpolationFiber 0).toFunctor ⟶ (a.weightedAttractor n).toFunctor where
  app R := ↾fun x => ⟨Z.map (ρ (x.2.trans (map_zero _))) x.1.1.2, fun R' φ s => by
    have h' : φ.hom x.1.1.1 = 0 := by rw [x.2.trans (map_zero _), map_zero]
    change Z.map _ (Z.map _ (Z.map _ _)) = a.smul _ (Z.map _ (Z.map _ _))
    simp only [← Functor.map_comp_apply, hmap φ _ h']
    rw [Category.assoc, hscale, ← Category.assoc, Functor.map_comp_apply, Functor.map_comp_apply,
      x.1.2 R' φ _ rfl s, a.map_smul, Functor.map_comp_apply]
    exact congrArg (fun u => a.smul u _) (Units.ext (hunit h' s))⟩
  naturality R R' g := ConcreteCategory.hom_ext _ _ fun x => Subtype.ext <| by
    have h' : g.hom x.1.1.1 = 0 := by rw [x.2.trans (map_zero _), map_zero]
    change Z.map _ (Z.map _ _) = Z.map _ (Z.map _ _)
    rw [← Functor.map_comp_apply, hmap g _ h', Functor.map_comp_apply]
    rfl

/-- The `Z⁺` leg of (2.8), `Z̃₀ → Maps_{𝔾ₘ}(X₀⁺, Z) ≅ Maps_{𝔾ₘ}(𝔸¹, Z) = Z⁺`: restriction of
`z : X₀ → Z` along `𝔸¹ ≅ X₀⁺`, `s ↦ (s, 0)` (weight `1`).
See more: drinfeld-gaitsgory-braden, §2.2.7, equations (2.8), (2.9).
Catalogue: rt-con-canonical-morphism-degenerate-fiber-attractor-repeller-fiber. -/
def interpolationZeroToAttractor (a : GmAction Z) :
    (a.interpolationFiber 0).toFunctor ⟶ (a.weightedAttractor 1).toFunctor :=
  a.interpolationZeroRestrict 1 hyperbolaRing.restrictPos (fun _ _ _ _ => by hyperbola_ext)
    (fun _ _ _ => by hyperbola_ext) fun _ _ => by hyperbola_simp

/-- The `Z⁻` leg of (2.8), `Z̃₀ → Maps_{𝔾ₘ}(X₀⁻, Z) ≅ Maps_{𝔾ₘ}(𝔸¹₋, Z) = Z⁻`: restriction of
`z : X₀ → Z` along `𝔸¹₋ ≅ X₀⁻`, `s ↦ (0, s)` (weight `-1`).
See more: drinfeld-gaitsgory-braden, §2.2.7, equations (2.8), (2.9).
Catalogue: rt-con-canonical-morphism-degenerate-fiber-attractor-repeller-fiber. -/
def interpolationZeroToRepeller (a : GmAction Z) :
    (a.interpolationFiber 0).toFunctor ⟶ (a.weightedAttractor (-1)).toFunctor :=
  a.interpolationZeroRestrict (-1) hyperbolaRing.restrictNeg (fun _ _ _ _ => by hyperbola_ext)
    (fun _ _ _ => by hyperbola_ext) fun _ _ => by hyperbola_simp

/-- The canonical morphism (2.8) `Z̃₀ → Z⁺ ×_{Z⁰} Z⁻`: restriction of `z : X₀ → Z` to
`X₀⁺ ≅ 𝔸¹` and `X₀⁻ ≅ 𝔸¹₋`, which agree at `(0, 0)`.
See more: drinfeld-gaitsgory-braden, §2.2.7, equation (2.8).
Catalogue: rt-con-canonical-morphism-degenerate-fiber-attractor-repeller-fiber. -/
def interpolationZeroToAttractorRepeller (a : GmAction Z) :
    (a.interpolationFiber 0).toFunctor ⟶ pullback (a.contraction 1) (a.contraction (-1)) :=
  have e {R : CommAlgCat.{u} k} {t : R} (h : t = 0) :
      hyperbolaRing.restrictPos h ≫ polyEval 0 = hyperbolaRing.restrictNeg h ≫ polyEval 0 := by
    hyperbola_ext
  pullback.lift a.interpolationZeroToAttractor a.interpolationZeroToRepeller
    (NatTrans.ext (funext fun R => ConcreteCategory.hom_ext _ _ fun x => Subtype.ext <| by
      change Z.map _ (Z.map _ _) = Z.map _ (Z.map _ _)
      rw [← Functor.map_comp_apply, ← Functor.map_comp_apply]
      congr 3
      exact e _))

end GmAction

end AlgebraicGeometry

namespace CategoryTheory.Triangulated.FourFunctorFormalism

variable {C : Type u₁} [Category.{v₁} C] {D : C → Type u₂} [∀ X, Category.{v₂} (D X)]
  [∀ X, Preadditive (D X)] [∀ X, HasZeroObject (D X)] [∀ X, HasShift (D X) ℤ]
  [∀ X (n : ℤ), (shiftFunctor (D X) n).Additive] [∀ X, Pretriangulated (D X)]
  (F : FourFunctorFormalism C D) [HasTerminal C]

/-- The dualizing object `ω_Y = π_Y^! e` of `Y`, `π_Y : Y → pt`, `e ∈ D(pt)` the unit.
See more: drinfeld-gaitsgory-braden, §4.3.1-4.3.2, unnumbered.
Catalogue: rt-con-target-functor-kernels-q0-q1-unit-braden-adjunction. -/
def dualizingObject (e : D (⊤_ C)) (Y : C) : D Y := (F.pullbackShriek (terminal.from Y)).obj e

variable {Z Z₀ Zp Zm : C} (pPlus : Zp ⟶ Z) (qPlus : Zp ⟶ Z₀) (pMinus : Zm ⟶ Z) (qMinus : Zm ⟶ Z₀)

/-- The target functor (4.5) of the unit of the Braden adjunction,
`(p⁻)_• ∘ (q⁻)^! ∘ (q⁺)_• ∘ (p⁺)^! : D(Z) → D(Z)`, for correspondences `Z ← Z^± → Z⁰`.
See more: drinfeld-gaitsgory-braden, §4.3.1-4.3.2, unnumbered.
Catalogue: rt-con-target-functor-kernels-q0-q1-unit-braden-adjunction. -/
def bradenUnitTarget : D Z ⥤ D Z :=
  F.pullbackShriek pPlus ⋙ F.pushforward qPlus ⋙ F.pullbackShriek qMinus ⋙ F.pushforward pMinus

/-- The kernel `Q₀ = (p⁺ × p⁻)_•(ω_{Z⁺ ×_{Z⁰} Z⁻}) ∈ D(Z × Z)`.
See more: drinfeld-gaitsgory-braden, §4.3.1-4.3.2, unnumbered.
Catalogue: rt-con-target-functor-kernels-q0-q1-unit-braden-adjunction. -/
def bradenKernel [HasBinaryProducts C] [HasPullbacks C] (e : D (⊤_ C)) : D (Z ⨯ Z) :=
  (F.pushforward (prod.lift (pullback.fst qPlus qMinus ≫ pPlus)
    (pullback.snd qPlus qMinus ≫ pMinus))).obj (F.dualizingObject e _)

/-- The kernel `Q₁ = (Δ_Z)_•(ω_Z) ∈ D(Z × Z)` of the identity functor.
See more: drinfeld-gaitsgory-braden, §4.3.1-4.3.2, unnumbered.
Catalogue: rt-con-target-functor-kernels-q0-q1-unit-braden-adjunction. -/
def diagonalKernel [HasBinaryProducts C] (e : D (⊤_ C)) (Z : C) : D (Z ⨯ Z) :=
  (F.pushforward (diag Z)).obj (F.dualizingObject e Z)

end CategoryTheory.Triangulated.FourFunctorFormalism
