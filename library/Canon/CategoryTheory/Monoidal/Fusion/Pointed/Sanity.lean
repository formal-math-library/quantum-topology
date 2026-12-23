import Canon.CategoryTheory.Monoidal.Fusion.Pointed
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.CategoryTheory.Action.Monoidal
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.RepresentationTheory.FDRep
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

noncomputable section

universe u

open CategoryTheory MonoidalCategory

namespace CategoryTheory

/-- Test for `Rep(G)` (Mathlib's `FDRep`): for the trivial group the forgetful functor
`Rep(1) ⥤ Vect_ℂ` is a braided monoidal equivalence.
Catalogue: qt-def-representation-category-rep-g-of-a-finite-group-as-a-symmetr. -/
theorem fdRep_unit_forget_isEquivalence :
    (Action.forget (FGModuleCat.{0} ℂ) Unit).IsEquivalence ∧
      Nonempty (Action.forget (FGModuleCat.{0} ℂ) Unit).Braided := by
  refine ⟨?_, ⟨inferInstance⟩⟩
  have : (Action.forget (FGModuleCat.{0} ℂ) Unit).Full :=
    ⟨fun {X Y} f => ⟨⟨f, fun _ => by
      change X.ρ 1 ≫ f = f ≫ Y.ρ 1
      rw [Action.ρ_one, Action.ρ_one]
      exact (Category.id_comp f).trans (Category.comp_id f).symm⟩, rfl⟩⟩
  have : (Action.forget (FGModuleCat.{0} ℂ) Unit).EssSurj :=
    ⟨fun Y => ⟨Action.trivial Unit Y, ⟨Iso.refl _⟩⟩⟩
  exact {}

/-- `Rep(G)` carries the trivial (symmetric) braiding: `β_{V,W}` is the swap `v ⊗ w ↦ w ⊗ v`.
Catalogue: qt-def-representation-category-rep-g-of-a-finite-group-as-a-symmetr. -/
theorem fdRep_braiding_hom_tmul {k G : Type u} [Field k] [Group G] (V W : FDRep k G) (v : V)
    (w : W) : (β_ V W).hom.hom.hom.hom (v ⊗ₜ w) = w ⊗ₜ v := rfl

/-- The nontrivial `U(1)`-valued 3-cocycle on `ℤ/2`: `-1` exactly on `(g, g, g)`.
Catalogue: qt-con-dijkgraaf-witten-twist-of-a-pointed-fusion-category-by-a-3-c. -/
def zmodTwoCocycle (x y z : Multiplicative (ZMod 2)) : Circle :=
  if x ≠ 1 ∧ y ≠ 1 ∧ z ≠ 1 then -1 else 1

/-- `zmodTwoCocycle` satisfies Kitaev's cocycle equation (183).
Catalogue: qt-con-dijkgraaf-witten-twist-of-a-pointed-fusion-category-by-a-3-c. -/
instance zmodTwoCocycle_fact : Fact (∀ x y z w : Multiplicative (ZMod 2),
    zmodTwoCocycle (x * y) z w * zmodTwoCocycle x y (z * w) =
      zmodTwoCocycle x y z * zmodTwoCocycle x (y * z) w * zmodTwoCocycle y z w) := by
  have h : ∀ x : Multiplicative (ZMod 2), x = 1 ∨ x = Multiplicative.ofAdd 1 := by decide
  refine ⟨fun x y z w => ?_⟩
  rcases h x with rfl | rfl <;> rcases h y with rfl | rfl <;> rcases h z with rfl | rfl <;>
    rcases h w with rfl | rfl <;> apply Circle.ext <;>
    simp (config := { decide := true }) [zmodTwoCocycle]

namespace TwistedGroupCategory

/-- Eq. (182): the `F`-move `(xy)z → x(yz)` of `Vec_M^f` is the scalar `f(x, y, z)`.
Catalogue: qt-con-dijkgraaf-witten-twist-of-a-pointed-fusion-category-by-a-3-c. -/
theorem associator_hom_val {M : Type u} [Group M] {ω : M → M → M → Circle}
    [Fact (∀ x y z w : M,
      ω (x * y) z w * ω x y (z * w) = ω x y z * ω x (y * z) w * ω y z w)]
    (X Y Z : TwistedGroupCategory M ω) :
    Subtype.val (α_ X Y Z).hom = (ω X.label Y.label Z.label : ℂ) := rfl

/-- For the nontrivial cocycle on `ℤ/2` the associator `α_{g,g,g}` is not the identity:
`Vec_{ℤ/2}^f` is not strict.
Catalogue: qt-con-dijkgraaf-witten-twist-of-a-pointed-fusion-category-by-a-3-c. -/
theorem associator_ne_id_zmodTwo :
    (α_ (⟨Multiplicative.ofAdd 1⟩ :
        TwistedGroupCategory (Multiplicative (ZMod 2)) zmodTwoCocycle)
      ⟨Multiplicative.ofAdd 1⟩ ⟨Multiplicative.ofAdd 1⟩).hom ≠ 𝟙 _ := by
  intro h
  have h' := Subtype.ext_iff.mp h
  change ((zmodTwoCocycle (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1)
    (Multiplicative.ofAdd 1) : Circle) : ℂ) = 1 at h'
  simp (config := { decide := true }) [zmodTwoCocycle] at h'
  norm_num at h'

/-- `Vec_M^f` on labels is `ℂ`-linear with `End x = ℂ · 𝟙_x` and `Hom(x, y) = 0` for `x ≠ y`.
Catalogue: qt-con-dijkgraaf-witten-twist-of-a-pointed-fusion-category-by-a-3-c. -/
theorem hom_eq_smul_id_and_eq_zero {M : Type u} [Group M] {ω : M → M → M → Circle}
    (x y : TwistedGroupCategory M ω) :
    (∀ f : x ⟶ x, f = Subtype.val f • 𝟙 x) ∧ (x.label ≠ y.label → ∀ f : x ⟶ y, f = 0) :=
  ⟨fun f => Subtype.ext (mul_one f.1).symm,
    fun h f => Subtype.ext (Classical.byContradiction fun h0 => h (f.2 h0))⟩

/-- The trivial cocycle `ω ≡ 1`, giving the untwisted group category (Kitaev's Example 1).
Catalogue: qt-con-dijkgraaf-witten-twist-of-a-pointed-fusion-category-by-a-3-c. -/
def trivialCocycle (M : Type u) (_ _ _ : M) : Circle := 1

/-- The trivial cocycle satisfies the cocycle equation (183).
Catalogue: qt-con-dijkgraaf-witten-twist-of-a-pointed-fusion-category-by-a-3-c. -/
instance trivialCocycle_fact {M : Type u} [Group M] : Fact (∀ x y z w : M,
    trivialCocycle M (x * y) z w * trivialCocycle M x y (z * w) =
      trivialCocycle M x y z * trivialCocycle M x (y * z) w * trivialCocycle M y z w) :=
  ⟨fun _ _ _ _ => by simp only [trivialCocycle, mul_one]⟩

/-- Degenerate case `ω ≡ 1` (Example 1): the associator and both unitors are the identity scalar.
Catalogue: qt-con-dijkgraaf-witten-twist-of-a-pointed-fusion-category-by-a-3-c. -/
theorem trivialCocycle_associator_unitors {M : Type u} [Group M]
    (X Y Z : TwistedGroupCategory M (trivialCocycle M)) :
    Subtype.val (α_ X Y Z).hom = 1 ∧ Subtype.val (λ_ X).hom = 1 ∧
      Subtype.val (ρ_ X).hom = 1 := by
  refine ⟨Circle.coe_one, ?_, Circle.coe_one⟩
  change (((1 : Circle)⁻¹ : Circle) : ℂ) = 1
  rw [inv_one, Circle.coe_one]

end TwistedGroupCategory

end CategoryTheory

namespace ConjEquivariantBundle

/-- Fluxes multiply in order: `v ∈ V_a`, `w ∈ W_b` give `v ⊗ w ∈ (V ⊗ W)_{ab}`.
Catalogue: qt-con-representation-category-of-the-drinfeld-double-d-g-of-a-fini. -/
theorem tensor_proj_mul {k : Type u} [Field k] {G : Type*} [Group G] [Fintype G]
    [DecidableEq G]
    (V W : DrinfeldDoubleRep k G) (a b : G) (v : V.carrier) (w : W.carrier) :
    (V ⊗ W).proj (a * b) (V.proj a v ⊗ₜ W.proj b w) = V.proj a v ⊗ₜ W.proj b w := by
  have hV : V.proj a (V.proj a v) = V.proj a v := LinearMap.congr_fun (V.proj_mul_self a) v
  have hW : W.proj b (W.proj b w) = W.proj b w := LinearMap.congr_fun (W.proj_mul_self b) w
  have hV0 (c : G) (hc : c ≠ a) : V.proj c (V.proj a v) = 0 :=
    LinearMap.congr_fun (V.proj_mul_proj_of_ne c a hc) v
  change (∑ c, TensorProduct.map (V.proj c) (W.proj (c⁻¹ * (a * b))))
    (V.proj a v ⊗ₜ W.proj b w) = _
  rw [LinearMap.sum_apply, Finset.sum_eq_single a (fun c _ hc => by simp [hV0 c hc]) (by simp)]
  simp [hV, hW]

/-- Degenerate case: for the trivial group every linear map is `D(1)`-linear, i.e.
`D(1)-mod ⥤ Vect` is full.
Catalogue: qt-con-representation-category-of-the-drinfeld-double-d-g-of-a-fini. -/
theorem forget_full_unit {k : Type u} [Field k] :
    (forget (k := k) (G := Unit)).Full where
  map_surjective {V W} f := by
    have hρ (X : DrinfeldDoubleRep k Unit) (g : Unit) : X.ρ g = 1 := by
      rw [Subsingleton.elim g 1, map_one]
    have hp (X : DrinfeldDoubleRep k Unit) (g : Unit) : X.proj g = 1 := by
      cases g
      simpa only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton] using
        X.sum_proj
    exact ⟨⟨f.hom, fun g => by rw [hρ V, hρ W]; rfl, fun g => by rw [hp V, hp W]; rfl⟩, rfl⟩

/-- The braiding of `D(G)-mod`: `c_{V,W}(v ⊗ w) = g · w ⊗ v` for `v ∈ V_g`.
Catalogue: qt-con-representation-category-of-the-drinfeld-double-d-g-of-a-fini. -/
theorem braiding_hom_proj_tmul {k : Type u} [Field k] {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] (V W : DrinfeldDoubleRep k G) (g : G) (v : V.carrier) (w : W.carrier) :
    (β_ V W).hom.toLinearMap (V.proj g v ⊗ₜ w) = W.ρ g w ⊗ₜ V.proj g v := by
  have h0 (h : G) (hne : h ≠ g) : V.proj h (V.proj g v) = 0 :=
    LinearMap.congr_fun (V.proj_mul_proj_of_ne h g hne) v
  have h1 : V.proj g (V.proj g v) = V.proj g v := LinearMap.congr_fun (V.proj_mul_self g) v
  change braidingLinearMap V W (V.proj g v ⊗ₜ w) = _
  simp only [braidingLinearMap, LinearMap.comp_apply, LinearMap.sum_apply, LinearEquiv.coe_coe,
    TensorProduct.map_tmul, map_sum, TensorProduct.comm_tmul]
  rw [Finset.sum_eq_single g (fun h _ hne => by rw [h0 h hne, TensorProduct.tmul_zero])
    (fun hg => absurd (Finset.mem_univ g) hg), h1]

section OfCentral

variable {k : Type u} [Field k] {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- The grading of `ofCentral g hg χ`: `k` in degree `g`.
Catalogue: qt-con-quantum-double-category-d-g-mod-for-g-finite-abelian. -/
@[simp] theorem ofCentral_proj (g : G) (hg : ∀ h, h * g = g * h) (χ : G →* kˣ) (h : G) :
    (ofCentral g hg χ).proj h = if h = g then 1 else 0 := rfl

/-- The action on `ofCentral g hg χ`: `h` acts by `χ(h)`.
Catalogue: qt-con-quantum-double-category-d-g-mod-for-g-finite-abelian. -/
@[simp] theorem ofCentral_ρ (g : G) (hg : ∀ h, h * g = g * h) (χ : G →* kˣ) (h : G) :
    (ofCentral g hg χ).ρ h = ((χ h : kˣ) : k) • LinearMap.id := rfl

end OfCentral

/-- The kernel of a morphism of `D(G)`-modules, as a `D(G)`-module (auxiliary for `Simple`).
Catalogue: qt-con-quantum-double-category-d-g-mod-for-g-finite-abelian. -/
def kerObj {k : Type u} [Field k] {G : Type*} [Group G] [Fintype G]
    {V W : ConjEquivariantBundle.{u} k G} (f : V ⟶ W) : ConjEquivariantBundle.{u} k G where
  carrier := LinearMap.ker f.toLinearMap
  ρ := { toFun := fun g => (V.ρ g).restrict fun v hv => by
           rw [LinearMap.mem_ker] at hv ⊢
           rw [← LinearMap.comp_apply, f.comm_ρ, LinearMap.comp_apply, hv, map_zero]
         map_one' := LinearMap.ext fun v => Subtype.ext (LinearMap.congr_fun (map_one V.ρ) v.1)
         map_mul' := fun a b => LinearMap.ext fun v =>
           Subtype.ext (LinearMap.congr_fun (map_mul V.ρ a b) v.1) }
  proj g := (V.proj g).restrict fun v hv => by
    rw [LinearMap.mem_ker] at hv ⊢
    rw [← LinearMap.comp_apply, f.comm_proj, LinearMap.comp_apply, hv, map_zero]
  proj_mul_self g := LinearMap.ext fun v =>
    Subtype.ext (LinearMap.congr_fun (V.proj_mul_self g) v.1)
  proj_mul_proj_of_ne g h hne := LinearMap.ext fun v =>
    Subtype.ext (LinearMap.congr_fun (V.proj_mul_proj_of_ne g h hne) v.1)
  sum_proj := LinearMap.ext fun v => Subtype.ext <| by
    rw [LinearMap.sum_apply, Submodule.coe_sum]
    exact (LinearMap.sum_apply Finset.univ V.proj v.1).symm.trans
      (LinearMap.congr_fun V.sum_proj v.1)
  ρ_mul_proj g h := LinearMap.ext fun v =>
    Subtype.ext (LinearMap.congr_fun (V.ρ_mul_proj g h) v.1)

end ConjEquivariantBundle

section Charge

variable {k : Type u} [Field k] {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]

/-- The grading of `toRep (g, χ)`: `k` in degree `g`.
Catalogue: qt-con-quantum-double-category-d-g-mod-for-g-finite-abelian. -/
@[simp] theorem DrinfeldDoubleCharge.toRep_proj (γ : DrinfeldDoubleCharge k G) (g : G) :
    γ.toRep.proj g = if g = γ.1 then 1 else 0 := rfl

/-- The action on `toRep (g, χ)`: `h` acts by `χ(h)`.
Catalogue: qt-con-quantum-double-category-d-g-mod-for-g-finite-abelian. -/
@[simp] theorem DrinfeldDoubleCharge.toRep_ρ (γ : DrinfeldDoubleCharge k G) (h : G) :
    γ.toRep.ρ h = ((γ.2 h : kˣ) : k) • LinearMap.id := rfl

/-- Degenerate case: the trivial label `(1, 1)` is the tensor unit of `D(G)-mod`.
Catalogue: qt-con-quantum-double-category-d-g-mod-for-g-finite-abelian. -/
theorem DrinfeldDoubleCharge.toRep_one :
    (1 : DrinfeldDoubleCharge k G).toRep = 𝟙_ (DrinfeldDoubleRep k G) := rfl

/-- Each `toRep γ` is a simple object of `D(G)-mod`.
Catalogue: qt-con-quantum-double-category-d-g-mod-for-g-finite-abelian. -/
theorem DrinfeldDoubleCharge.simple_toRep (γ : DrinfeldDoubleCharge k G) : Simple γ.toRep where
  mono_isIso_iff_nonzero {Y} f _ := by
    constructor
    · intro _ h0
      have h1 : 𝟙 γ.toRep = 0 := (IsIso.inv_hom_id f).symm.trans
        ((congrArg (inv f ≫ ·) h0).trans Limits.comp_zero)
      exact one_ne_zero (α := k)
        (LinearMap.congr_fun (congrArg ConjEquivariantBundle.Hom.toLinearMap h1) (1 : k))
    · intro hf
      have hinj : Function.Injective f.toLinearMap := by
        refine LinearMap.ker_eq_bot.mp (eq_bot_iff.mpr fun v hv => ?_)
        let i : ConjEquivariantBundle.kerObj f ⟶ Y :=
          ⟨(LinearMap.ker f.toLinearMap).subtype, fun _ => rfl, fun _ => rfl⟩
        have hi : i ≫ f = 0 ≫ f := (ConjEquivariantBundle.homEquiv _ _).injective
          (Subtype.ext (LinearMap.ext fun w =>
            (LinearMap.mem_ker.mp w.2).trans (map_zero f.toLinearMap).symm))
        have h0 := LinearMap.congr_fun
          (congrArg ConjEquivariantBundle.Hom.toLinearMap ((cancel_mono f).mp hi)) ⟨v, hv⟩
        exact (Submodule.mem_bot k).mpr h0
      have hsurj : Function.Surjective f.toLinearMap := by
        obtain ⟨y, hy⟩ : ∃ y, f.toLinearMap y ≠ 0 := by
          by_contra! h
          exact hf ((ConjEquivariantBundle.homEquiv _ _).injective
            (Subtype.ext (LinearMap.ext h)))
        intro (t : k)
        refine ⟨(t / (@id k (f.toLinearMap y))) • y, ?_⟩
        rw [map_smul]
        exact div_mul_cancel₀ t hy
      let e := LinearEquiv.ofBijective f.toLinearMap ⟨hinj, hsurj⟩
      have he : (ConjEquivariantBundle.isoMk e
          (fun g => LinearMap.ext fun v => LinearMap.congr_fun (f.comm_ρ g) v)
          (fun g => LinearMap.ext fun v => LinearMap.congr_fun (f.comm_proj g) v)).hom = f :=
        (ConjEquivariantBundle.homEquiv _ _).injective (Subtype.ext (LinearMap.ext fun _ => rfl))
      rw [← he]
      infer_instance

end Charge

/-- For `G = ℤ/2` (over `ℂ`), `Γ(C) = G × Ĝ` has order `4`.
Catalogue: qt-con-quantum-double-category-d-g-mod-for-g-finite-abelian. -/
theorem DrinfeldDoubleCharge.card_zmodTwo :
    Nat.card (DrinfeldDoubleCharge ℂ (Multiplicative (ZMod 2))) = 4 := by
  have : NeZero (Monoid.exponent (Multiplicative (ZMod 2)) : ℂ) :=
    ⟨Nat.cast_ne_zero.mpr Monoid.exponent_ne_zero_of_finite⟩
  rw [Nat.card_prod, CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity]
  simp

/-- Distinct labels give non-isomorphic objects: `toRep γ ≅ toRep γ'` forces `γ = γ'` (both
the flux and the charge are seen by `D(G)-mod`).
Catalogue: qt-con-quantum-double-category-d-g-mod-for-g-finite-abelian. -/
theorem DrinfeldDoubleCharge.eq_of_iso {G : Type} [CommGroup G] [Fintype G] [DecidableEq G]
    {γ γ' : DrinfeldDoubleCharge ℂ G} (e : γ.toRep ≅ γ'.toRep) : γ = γ' := by
  obtain ⟨g, χ⟩ := γ
  obtain ⟨g', χ'⟩ := γ'
  let φ : ℂ →ₗ[ℂ] ℂ := e.hom.toLinearMap
  let ψ : ℂ →ₗ[ℂ] ℂ := e.inv.toLinearMap
  have hinv : ψ (φ 1) = 1 :=
    LinearMap.congr_fun (congrArg ConjEquivariantBundle.Hom.toLinearMap e.hom_inv_id) (1 : ℂ)
  have hf : φ 1 ≠ 0 := fun h0 => by
    rw [h0, map_zero] at hinv
    exact zero_ne_one hinv
  have hg : g = g' := by
    by_contra hne
    apply hf
    have hp : φ ((if g = g then 1 else 0 : Module.End ℂ ℂ) 1) =
        (if g = g' then 1 else 0 : Module.End ℂ ℂ) (φ 1) :=
      LinearMap.congr_fun (e.hom.comm_proj g) (1 : ℂ)
    rwa [if_pos rfl, if_neg hne, Module.End.one_apply, LinearMap.zero_apply] at hp
  subst hg
  have hχ : χ = χ' := by
    ext h
    have hr : φ (((χ h : ℂˣ) : ℂ) • (1 : ℂ)) = ((χ' h : ℂˣ) : ℂ) • φ 1 :=
      LinearMap.congr_fun (e.hom.comm_ρ h) (1 : ℂ)
    rw [map_smul, smul_eq_mul, smul_eq_mul] at hr
    exact mul_right_cancel₀ hf hr
  rw [hχ]

namespace CategoryTheory.FusionPointedSanity

open TwistedGroupCategory

/-- The semion `a`: the non-unit simple object of Kitaev's `Vec_{ℤ/2}^f` with the nontrivial
cocycle `zmodTwoCocycle` (`f(a, a, a) = -1`). Kitaev, §E.1.3, Example 2, concrete example,
printed p. 72–73. -/
def semionGen : TwistedGroupCategory (Multiplicative (ZMod 2)) zmodTwoCocycle :=
  ⟨Multiplicative.ofAdd 1⟩

/-- The tensor unit `1` of the semion category `Vec_{ℤ/2}^f`. -/
def semionUnit : TwistedGroupCategory (Multiplicative (ZMod 2)) zmodTwoCocycle := ⟨1⟩

/-- Example 1 on `M = ℤ/2`: the non-unit simple object `a` of the untwisted group category
`Vec_{ℤ/2}` (`ω ≡ 1`). -/
def vecZmodTwoGen :
    TwistedGroupCategory (Multiplicative (ZMod 2)) (trivialCocycle (Multiplicative (ZMod 2))) :=
  ⟨Multiplicative.ofAdd 1⟩

/-- The twist is visible — the cocycle takes the value `-1` at `(a, a, a)`. -/
theorem zmodTwoCocycle_gen_gen_gen :
    zmodTwoCocycle (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) =
      -1 := by
  have h : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 := by decide
  rw [zmodTwoCocycle, if_pos ⟨h, h, h⟩]

/-- The associator `α_{a,a,a}` of the semion category is the scalar `-1` (Eq. 182 with
`f(a, a, a) = -1`). -/
theorem associator_semionGen_val :
    Subtype.val (α_ semionGen semionGen semionGen).hom = -1 := by
  change ((zmodTwoCocycle (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1)
    (Multiplicative.ofAdd 1) : Circle) : ℂ) = -1
  rw [zmodTwoCocycle_gen_gen_gen, Circle.coe_neg, Circle.coe_one]

/-- `a` is not isomorphic to `1` — `Hom(1, a) = 0`, so the semion category has two
non-isomorphic simple objects (rank 2). -/
theorem isEmpty_iso_semionUnit_semionGen : IsEmpty (semionUnit ≅ semionGen) :=
  ⟨fun e => by
    have h := Subtype.ext_iff.mp e.hom_inv_id
    change Subtype.val e.hom * Subtype.val e.inv = 1 at h
    have hz : Subtype.val e.hom = 0 := by
      by_contra h0
      have h1 : (1 : Multiplicative (ZMod 2)) = Multiplicative.ofAdd 1 := e.hom.2 h0
      exact absurd h1 (by decide)
    rw [hz, zero_mul] at h
    exact zero_ne_one h⟩

theorem vecZmodTwoGen_rank_two :
    IsEmpty ((⟨1⟩ : TwistedGroupCategory (Multiplicative (ZMod 2))
        (trivialCocycle (Multiplicative (ZMod 2)))) ≅ vecZmodTwoGen) ∧
      Subtype.val (α_ vecZmodTwoGen vecZmodTwoGen vecZmodTwoGen).hom = 1 :=
  ⟨⟨fun e => by
    have h := Subtype.ext_iff.mp e.hom_inv_id
    change Subtype.val e.hom * Subtype.val e.inv = 1 at h
    have hz : Subtype.val e.hom = 0 := by
      by_contra h0
      have h1 : (1 : Multiplicative (ZMod 2)) = Multiplicative.ofAdd 1 := e.hom.2 h0
      exact absurd h1 (by decide)
    rw [hz, zero_mul] at h
    exact zero_ne_one h⟩,
    (trivialCocycle_associator_unitors vecZmodTwoGen vecZmodTwoGen vecZmodTwoGen).1⟩

end CategoryTheory.FusionPointedSanity

namespace CategoryTheory

/-- Agreement of Mathlib's `FDRep` with Kitaev's `Rep(G)` (§E.1.3, Example 3): a linear map
`f : V → W` is a morphism of `FDRep k G` exactly when it is an intertwiner (commutes with the
action of every `g ∈ G`), so `Hom(c, a ⊗ b)` is the space of intertwiners `V_c^{ab}`; and the
braiding is the trivial one, `v ⊗ w ↦ w ⊗ v`.
Catalogue: qt-def-representation-category-rep-g-of-a-finite-group-as-a-symmetr. -/
theorem fdRep_mathlib_agreement {k G : Type u} [Field k] [Group G] (V W : FDRep k G) :
    (∀ f : V →ₗ[k] W,
      (∃ φ : V ⟶ W, φ.hom.hom.hom = f) ↔ ∀ g : G, f ∘ₗ V.ρ g = W.ρ g ∘ₗ f) ∧
      ∀ (v : V) (w : W), (β_ V W).hom.hom.hom.hom (v ⊗ₜ w) = w ⊗ₜ v := by
  refine ⟨fun f => ⟨?_, fun h => ?_⟩, fun v w => rfl⟩
  · rintro ⟨φ, rfl⟩ g
    exact congrArg (fun ψ => ψ.hom.hom) (φ.comm g)
  · refine ⟨⟨ObjectProperty.homMk (ModuleCat.ofHom f), fun g => ?_⟩, rfl⟩
    ext v
    exact LinearMap.congr_fun (h g) v

/-- `D(G)-mod` exists for the non-abelian group `S₃` (Kitaev's Example 4 imposes no
commutativity on the finite group `G`): the unit object of `D(S₃)-mod` sits in flux `1`.
A definition of `DrinfeldDoubleRep` restricted to abelian groups fails this statement.
Catalogue: qt-con-representation-category-of-the-drinfeld-double-d-g-of-a-fini. -/
theorem drinfeldDoubleRep_perm_three_unit_proj :
    (𝟙_ (DrinfeldDoubleRep ℂ (Equiv.Perm (Fin 3)))).proj 1 = 1 :=
  (ConjEquivariantBundle.ofCentral_proj (k := ℂ) (1 : Equiv.Perm (Fin 3))
    (fun h => by rw [mul_one, one_mul]) 1 1).trans (if_pos rfl)

end CategoryTheory
