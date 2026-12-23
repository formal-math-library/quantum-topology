import Canon.AlgebraicTopology.Spectrum.Global.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.RingTheory.Localization.BaseChange

open CategoryTheory
universe u

/-- An orthogonal ring spectrum is *ultra-commutative*: `μ_{n,m}(x, y) = χ · μ_{m,n}(y, x)`, `χ` the
block swap `ℝᵐ ⊕ ℝⁿ ≅ ℝⁿ ⊕ ℝᵐ` in `O(n + m)`.
See more: Schwede, Global homotopy theory, Definition 5.1.1.
Catalogue: ht-def-ultra-commutative-ring-spectrum. -/
def OrthogonalRingSpectrum.IsUltraCommutative : ObjectProperty OrthogonalRingSpectrum.{u} :=
  fun R => ∀ n m k (h : n + m = k) (h' : m + n = k) x y,
    R.μ n m k h x y = R.act k (OrthogonalSpectrum.blockSwap n m k h) (R.μ m n k h' y x)

/-- `ucom`: the full subcategory of ultra-commutative orthogonal ring spectra.
See more: Schwede, Global homotopy theory, Definition 5.1.1.
Catalogue: ht-def-ultra-commutative-ring-spectrum. -/
abbrev UltraCommutativeRingSpectrum := OrthogonalRingSpectrum.IsUltraCommutative.{u}.FullSubcategory

/-- `≀[m] G` is the wreath product `Σ_m ≀ G`, iterates read right: `≀[k] ≀[m] G = Σ_k ≀ (Σ_m ≀ G)`.
See more: Schwede, Global homotopy theory, p. 494, prose.
Catalogue: ht-not-shorthand-for-iterated-wreath-products. -/
scoped[Wreath] notation:35 "≀[" m "] " G:35 => (Fin m → G) ⋊[mulAutArrow] Equiv.Perm (Fin m)
open scoped Wreath

/-- A semidirect product of finite groups is finite (so `≀[m] G` is finite for `G` finite).
See more: Schwede, Global homotopy theory, Definition 5.1.6.
Catalogue: ht-def-global-power-functor. -/
instance SemidirectProduct.finite {N H : Type*} [Group N] [Group H] {φ : H →* MulAut N} [Finite N]
    [Finite H] : Finite (N ⋊[φ] H) :=
  Finite.of_equiv _ SemidirectProduct.equivProd.symm

namespace Equiv.Perm
/-- `Σ_m ≀ α : Σ_m ≀ K → Σ_m ≀ G`, `(f, σ) ↦ (α ∘ f, σ)`.
See more: Schwede, Global homotopy theory, Definition 5.1.6 (iii).
Catalogue: ht-def-global-power-functor. -/
def wreathMap (m : ℕ) {K G : Type} [Group K] [Group G] (α : K →* G) : ≀[m] K →* ≀[m] G :=
  SemidirectProduct.map (α.compLeft _) (MonoidHom.id _) fun _ => MonoidHom.ext fun _ => rfl

/-- The identification `G ≅ Σ_1 ≀ G`, `g ↦ (1; g)`.
See more: Schwede, Global homotopy theory, Definition 5.1.6 (ii).
Catalogue: ht-def-global-power-functor. -/
def wreathUnit (G : Type) [Group G] : G →* ≀[1] G where
  toFun g := ⟨fun _ => g, 1⟩
  map_one' := rfl
  map_mul' _ _ := by
    ext <;> simp only [SemidirectProduct.mk_eq_inl_mul_inr, map_one, mul_one,
      SemidirectProduct.mul_left, SemidirectProduct.left_inl, SemidirectProduct.right_inl,
      MulAut.one_apply, Pi.mul_apply, coe_one, id_eq, Fin.val_eq_zero, SemidirectProduct.mul_right]

/-- `Φ_{k,l} : (Σ_k ≀ G) × (Σ_l ≀ G) → Σ_m ≀ G` (`k + l = m`) of (5.1.4): block sum of the
permutations along `Fin k ⊕ Fin l ≅ Fin m`, concatenation of the `G`-coordinates.
See more: Schwede, Global homotopy theory, Definition 5.1.6 (v).
Catalogue: ht-def-global-power-functor. -/
def wreathSum {k l m : ℕ} (h : k + l = m) (G : Type) [Group G] : (≀[k] G) × (≀[l] G) →* ≀[m] G where
  toFun a := ⟨fun i => Sum.elim a.1.left a.2.left ((finSumFinEquiv.trans (finCongr h)).symm i),
    (finSumFinEquiv.trans (finCongr h)).permCongr (Equiv.Perm.sumCongr a.1.right a.2.right)⟩
  map_one' := SemidirectProduct.ext (funext fun _ => by
      simp only [Prod.fst_one, SemidirectProduct.one_left, Prod.snd_one, symm_trans,
        finCongr_symm, trans_apply, finCongr_apply, Sum.elim_one_one, Pi.one_apply])
    (Equiv.ext fun _ => by
      simp only [Prod.fst_one, SemidirectProduct.one_right, Prod.snd_one, sumCongr_one,
        permCongr_apply, symm_trans, finCongr_symm, trans_apply, finCongr_apply, coe_one, id_eq,
        apply_symm_apply, Fin.cast_cast, Fin.cast_eq_self])
  map_mul' a b := by
    generalize finSumFinEquiv.trans (finCongr h) = e
    refine SemidirectProduct.ext (funext fun i => ?_) (Equiv.ext fun i => ?_)
    · have hinv : (e.permCongr (a.1.right.sumCongr a.2.right))⁻¹ =
          e.permCongr (a.1.right.sumCongr a.2.right)⁻¹ := (map_inv e.permCongrHom _).symm
      obtain ⟨j | j, rfl⟩ := e.surjective i <;>
        simp only [Prod.fst_mul, SemidirectProduct.mul_left, Prod.snd_mul, symm_apply_apply,
          Sum.elim_inl, Sum.elim_inr, Pi.mul_apply, mulAutArrow_apply_apply,
          SemidirectProduct.mk_eq_inl_mul_inr, SemidirectProduct.left_inl,
          SemidirectProduct.right_inl, map_one, SemidirectProduct.left_inr,
          mul_one, SemidirectProduct.mul_right, SemidirectProduct.right_inr, one_mul,
          mul_right_inj] <;>
        change _ = Sum.elim b.1.left b.2.left (e.symm ((e.permCongr _)⁻¹ • _)) <;>
        rw [hinv] <;>
        simp only [sumCongr_inv, Perm.smul_def, permCongr_apply, symm_apply_apply,
          Equiv.sumCongr_apply, coe_inv, Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr] <;>
        rfl
    · simp only [Prod.fst_mul, SemidirectProduct.mul_right, Prod.snd_mul, ← sumCongr_mul,
        permCongr_mul, coe_mul, Function.comp_apply, permCongr_apply, Equiv.sumCongr_apply,
        symm_apply_apply, Sum.map_map, SemidirectProduct.mk_eq_inl_mul_inr,
        SemidirectProduct.right_inl, SemidirectProduct.right_inr, one_mul]

/-- `Ψ_{k,m} : Σ_k ≀ Σ_m ≀ G → Σ_{km} ≀ G` of (5.1.5), along `Fin k × Fin m ≅ Fin (k m)` (block `i`
is `i m, …, i m + m - 1`): `(F, σ) ↦ ((i, j) ↦ (F i).left j, (i, j) ↦ (σ i, (F (σ i)).right j))`,
Schwede's `(σ; (τ_i; h^i)_i) ↦ (σ ♮ (τ_1, …, τ_k); h^1 + ⋯ + h^k)` in Mathlib's convention.
See more: Schwede, Global homotopy theory, Definition 5.1.6 (vi); (2.2.6).
Catalogue: ht-con-embedding-psi-k-m-of-an-iterated-wreath-product-into-a-bigge. -/
def wreathProd (k m : ℕ) (G : Type) [Group G] : ≀[k] ≀[m] G →* ≀[k * m] G where
  toFun a := ⟨fun p => (a.left (finProdFinEquiv.symm p).1).left (finProdFinEquiv.symm p).2,
    finProdFinEquiv.permCongr (Equiv.prodShear a.right fun i => (a.left (a.right i)).right)⟩
  map_one' := SemidirectProduct.ext rfl (Equiv.ext fun p => by
    obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective p
    simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply, Equiv.prodShear_apply,
      SemidirectProduct.one_left, SemidirectProduct.one_right, Pi.one_apply, Equiv.Perm.one_apply])
  map_mul' a b := by
    have hl : ∀ {n : ℕ} {X : Type} [Group X] (x y : ≀[n] X) (i : Fin n),
        (x * y).left i = x.left i * y.left (x.right⁻¹ i) := fun _ _ _ => rfl
    have hinv : ∀ (c : ≀[k] ≀[m] G) (i : Fin k) (j : Fin m),
        (finProdFinEquiv.permCongr (Equiv.prodShear c.right fun i => (c.left (c.right i)).right))⁻¹
          (finProdFinEquiv (i, j)) = finProdFinEquiv (c.right⁻¹ i, (c.left i).right⁻¹ j) := by
      intro c i j
      rw [Equiv.Perm.inv_eq_iff_eq]
      simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply, Equiv.prodShear_apply,
        Equiv.Perm.inv_def, Equiv.apply_symm_apply]
    refine SemidirectProduct.ext (funext fun p => ?_) (Equiv.ext fun p => ?_)
    · obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective p
      simp only [hl, hinv, Equiv.symm_apply_apply]
    · obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective p
      simp only [SemidirectProduct.mul_right, Equiv.Perm.mul_apply, Equiv.permCongr_apply,
        Equiv.symm_apply_apply, Equiv.prodShear_apply, hl, Equiv.Perm.inv_def]
end Equiv.Perm

/-- For `K, H ≤ G` and `g ∈ G`, the homomorphism `K ∩ gHg⁻¹ → H`, `l ↦ g⁻¹ l g`: the composite
`res^H_{K^g ∩ H}`, `c_g^*` of the double coset formula reads as restriction along it.
See more: Schwede, Global homotopy theory, Definition 4.2.2 (double coset formula).
Catalogue: ht-def-green-functor-2. -/
def Subgroup.conjInfHom {G : Type} [Group G] (K H : Subgroup G) (g : G) :
    (H.map (MulAut.conj g).toMonoidHom).subgroupOf K →* H where
  toFun l := ⟨g⁻¹ * l * g, by
    obtain ⟨h, hh, he⟩ := Subgroup.mem_subgroupOf.1 l.2
    rw [← he]
    simpa only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe, MulAut.conj_apply, mul_assoc,
      inv_mul_cancel_left, inv_mul_cancel, mul_one, SetLike.mem_coe] using hh⟩
  map_one' := Subtype.ext (by
    simp only [MulEquiv.toMonoidHom_eq_coe, OneMemClass.coe_one, mul_one, inv_mul_cancel])
  map_mul' x y := Subtype.ext (by
    change g⁻¹ * (((x : K) : G) * ((y : K) : G)) * g =
      g⁻¹ * (x : K) * g * (g⁻¹ * (y : K) * g)
    group)
/-- A global Green functor on finite groups, form (a) after Def. 4.2.19: rings `R(G)`, ring maps
`α^*` (functorial, inner automorphisms trivial), additive transfers with `tr_G^G = id`,
transitivity, compatibility with inflations (restriction along surjections), the double coset
formula (for every system `g` of `K`-`H` double coset representatives) and reciprocity. With
`res_conj`, inflation along `c_g` makes inner automorphisms act trivially on transfers too.
See more: Schwede, Global homotopy theory, Definition 5.1.3.
See more: Schwede, Global homotopy theory, Definition 4.2.2.
Catalogue: ht-def-green-functor-2. -/
structure GlobalGreenFunctor where
  /-- The value `R(G)` at a finite group `G`. -/
  obj (G : Type) [Group G] [Finite G] : Type u
  /-- The commutative ring structure on each value `R(G)`. -/
  [commRing : ∀ (G : Type) [Group G] [Finite G], CommRing (obj G)]
  /-- The restriction `α^* : R(G) → R(K)` along a homomorphism `α : K → G`. -/
  res {G K : Type} [Group G] [Finite G] [Group K] [Finite K] (α : K →* G) : obj G →+* obj K
  res_id {G : Type} [Group G] [Finite G] (x : obj G) : res (MonoidHom.id G) x = x
  res_comp {G K L : Type} [Group G] [Finite G] [Group K] [Finite K] [Group L] [Finite L]
    (α : K →* G) (β : L →* K) (x : obj G) : res (α.comp β) x = res β (res α x)
  res_conj {G : Type} [Group G] [Finite G] (g : G) (x : obj G) :
    res (MulAut.conj g).toMonoidHom x = x
  /-- The transfer `tr_H^G : R(H) → R(G)` along a subgroup `H ≤ G`. -/
  tr {G : Type} [Group G] [Finite G] (H : Subgroup G) : obj H →+ obj G
  tr_top {G : Type} [Group G] [Finite G] (x : obj (⊤ : Subgroup G)) :
    tr ⊤ x = res (Subgroup.topEquiv.symm : G ≃* (⊤ : Subgroup G)).toMonoidHom x
  tr_tr {G : Type} [Group G] [Finite G] (H : Subgroup G) (L : Subgroup H) (x : obj L) :
    tr H (tr L x) = tr (L.map H.subtype)
      (res (L.equivMapOfInjective H.subtype H.subtype_injective).symm.toMonoidHom x)
  res_tr_of_surjective {G K : Type} [Group G] [Finite G] [Group K] [Finite K] (α : K →* G)
    (hα : Function.Surjective α) (H : Subgroup G) (x : obj H) :
    res α (tr H x) = tr (H.comap α) (res (α.subgroupComap H) x)
  res_tr {G : Type} [Group G] [Finite G] (K H : Subgroup G) (n : ℕ) (g : Fin n → G)
    (hg : ∀ γ : G, ∃! i, ∃ k ∈ K, ∃ h ∈ H, k * g i * h = γ) (x : obj H) :
    res K.subtype (tr H x) = ∑ i, tr _ (res (K.conjInfHom H (g i)) x)
  tr_mul_res {G : Type} [Group G] [Finite G] (H : Subgroup G) (x : obj H) (y : obj G) :
    tr H (x * res H.subtype y) = tr H x * y
attribute [instance] GlobalGreenFunctor.commRing
namespace GlobalGreenFunctor
/-- A morphism of global Green functors: ring maps commuting with restrictions and transfers.
See more: Schwede, Global homotopy theory, Definition 5.1.3.
Catalogue: ht-def-green-functor-2. -/
structure Hom (R S : GlobalGreenFunctor.{u}) where
  /-- The component `R(G) → S(G)` at a finite group `G`. -/
  app (G : Type) [Group G] [Finite G] : R.obj G →+* S.obj G
  app_res {G K : Type} [Group G] [Finite G] [Group K] [Finite K] (α : K →* G) (x : R.obj G) :
    app K (R.res α x) = S.res α (app G x)
  app_tr {G : Type} [Group G] [Finite G] (H : Subgroup G) (x : R.obj H) :
    app G (R.tr H x) = S.tr H (app H x)

/-- `GlGre`, the category of global Green functors.
See more: Schwede, Global homotopy theory, Definition 5.1.3.
Catalogue: ht-def-green-functor-2. -/
instance category : Category GlobalGreenFunctor.{u} where
  Hom := Hom
  id _ := ⟨fun _ _ _ => RingHom.id _, fun _ _ => rfl, fun _ _ => rfl⟩
  comp φ ψ := ⟨fun G _ _ => (ψ.app G).comp (φ.app G),
    fun α x => by simp only [RingHom.comp_apply, φ.app_res, ψ.app_res],
    fun H x => by simp only [RingHom.comp_apply, φ.app_tr, ψ.app_tr]⟩
variable (R : GlobalGreenFunctor.{u}) {G K : Type} [Group G] [Finite G] [Group K] [Finite K]

/-- The external product `x × y = p₁^*(x) · p₂^*(y) ∈ R(G × K)` (form (b) after Def. 4.2.19).
See more: Schwede, Global homotopy theory, Definition 5.1.3.
Catalogue: ht-def-green-functor-2. -/
def extProd (x : R.obj G) (y : R.obj K) : R.obj (G × K) :=
  R.res (MonoidHom.fst G K) x * R.res (MonoidHom.snd G K) y

/-- The transfer `tr_α = tr^G_{α(K)} ∘ (α⁻¹)^*` along an injective homomorphism `α : K → G`.
See more: Schwede, Global homotopy theory, Definition 5.1.6 (vii).
Catalogue: ht-def-global-power-functor. -/
noncomputable def trAlong (α : K →* G) (hα : Function.Injective α) : R.obj K →+ R.obj G :=
  (R.tr α.range).comp (R.res (MonoidHom.ofInjective hα).symm.toMonoidHom).toAddMonoidHom

/-- `(x ⊕ y)_m = ∑_{k=0}^m tr_{k,m-k}(x_k × y_{m-k})` for sequences `x_m, y_m ∈ R(Σ_m ≀ G)`.
See more: Schwede, Global homotopy theory, Construction 5.2.1.
Catalogue: ht-con-ring-of-exponential-sequences-exp-r-g. -/
noncomputable def expAdd (x y : ∀ m : ℕ, R.obj (≀[m] G)) (m : ℕ) : R.obj (≀[m] G) :=
  ∑ k : Fin (m + 1), R.trAlong (Equiv.Perm.wreathSum (Nat.add_sub_of_le (Nat.lt_succ_iff.1 k.2)) G)
    (fun a b hab => by
      set e := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le (Nat.lt_succ_iff.1 k.2)))
      have hl : ∀ s, Sum.elim a.1.left a.2.left s = Sum.elim b.1.left b.2.left s := fun s => by
        have h1 : Sum.elim a.1.left a.2.left (e.symm (e s)) =
          Sum.elim b.1.left b.2.left (e.symm (e s)) :=
            congrFun (congrArg SemidirectProduct.left hab) (e s)
        rwa [Equiv.symm_apply_apply] at h1
      have h2 : e.permCongr (a.1.right.sumCongr a.2.right) =
          e.permCongr (b.1.right.sumCongr b.2.right) :=
        congrArg SemidirectProduct.right hab
      have hr := @Equiv.Perm.sumCongrHom_injective _ _ (a.1.right, a.2.right) (b.1.right, b.2.right)
        (e.permCongr.injective h2)
      exact Prod.ext (SemidirectProduct.ext (funext fun i => hl (.inl i)) (congrArg Prod.fst hr))
        (SemidirectProduct.ext (funext fun i => hl (.inr i)) (congrArg Prod.snd hr)))
    (R.extProd (x k) (y (m - k)))

/-- `exp(R; G)`: `x_m ∈ R(Σ_m ≀ G)`, `x₀ = 1`, `Φ_{k,l}^*(x_{k+l}) = x_k × x_l` (`k, l > 0`).
See more: Schwede, Global homotopy theory, Construction 5.2.1.
Catalogue: ht-con-ring-of-exponential-sequences-exp-r-g. -/
def expSeq (G : Type) [Group G] [Finite G] : Set (∀ m : ℕ, R.obj (≀[m] G)) :=
  {x | x 0 = 1 ∧ ∀ k l : ℕ, 0 < k → 0 < l →
    R.res (Equiv.Perm.wreathSum rfl G) (x (k + l)) = R.extProd (x k) (x l)}

/-- `exp(φ; G)`, `(x_m)_m ↦ (φ(x_m))_m`, for a morphism `φ : R → S` of global Green functors.
See more: Schwede, Global homotopy theory, p. 485, prose.
Catalogue: ht-con-covariant-functoriality-of-exponential-sequences-in-the-glob. -/
def expMap {R S : GlobalGreenFunctor.{u}} (φ : R ⟶ S) (x : ∀ m : ℕ, R.obj (≀[m] G)) :
    ∀ m : ℕ, S.obj (≀[m] G) := fun m => Hom.app φ _ (x m)

/-- The counit `η(x) = x₁ ∈ R(Σ_1 ≀ G) ≅ R(G)`, restricted along `g ↦ (1; g)`.
See more: Schwede, Global homotopy theory, p. 494, prose.
Catalogue: ht-con-counit-of-the-exponential-sequence-endofunctor-on-global-gre. -/
def expCounit (x : ∀ m : ℕ, R.obj (≀[m] G)) : R.obj G := R.res (Equiv.Perm.wreathUnit G) (x 1)

/-- The comultiplication `κ`: `(κ(x)_m)_k = Ψ_{k,m}^*(x_{km}) ∈ R(Σ_k ≀ Σ_m ≀ G)`, on sequences.
See more: Schwede, Global homotopy theory, p. 494, prose.
Catalogue: ht-con-comultiplication-of-the-exponential-sequence-endofunctor-on. -/
def expComul (x : ∀ n : ℕ, R.obj (≀[n] G)) (m : ℕ) : ∀ k : ℕ, R.obj (≀[k] ≀[m] G) :=
  fun k => R.res (Equiv.Perm.wreathProd k m G) (x (k * m))

/-- The monoid ring `R[M]`, `R[M](G) = R(G)[M]`, restrictions and transfers coefficientwise.
See more: Schwede, Global homotopy theory, Example 5.3.5, p. 512, prose.
Catalogue: ht-con-monoid-ring. -/
noncomputable def monoidRing (M : Type u) [CommMonoid M] : GlobalGreenFunctor.{u} where
  obj G _ _ := MonoidAlgebra (R.obj G) M
  commRing _ _ _ := inferInstance
  res α := MonoidAlgebra.mapRingHom M (R.res α)
  res_id x := by ext; simp only [MonoidAlgebra.coeff_mapRingHom, R.res_id]
  res_comp α β x := by ext; simp only [MonoidAlgebra.coeff_mapRingHom, R.res_comp]
  res_conj g x := by
    ext
    simpa only [MulEquiv.toMonoidHom_eq_coe, MonoidAlgebra.coeff_mapRingHom] using R.res_conj g _
  tr H := AddMonoidHom.mk' (MonoidAlgebra.map (R.tr H)) (MonoidAlgebra.map_add _)
  tr_top x := by
    ext
    simp only [AddMonoidHom.mk'_apply, MonoidAlgebra.coeff_map, Finsupp.mapRange_apply, R.tr_top,
      MulEquiv.toMonoidHom_eq_coe, MonoidAlgebra.coeff_mapRingHom]
  tr_tr H L x := by
    ext
    simp only [AddMonoidHom.mk'_apply, MonoidAlgebra.map_map, MonoidAlgebra.coeff_map,
      AddMonoidHom.coe_comp, Finsupp.mapRange_apply, Function.comp_apply, R.tr_tr,
      MulEquiv.toMonoidHom_eq_coe, MonoidAlgebra.coeff_mapRingHom]
  res_tr_of_surjective α hα H x := by
    ext
    simp only [AddMonoidHom.mk'_apply, MonoidAlgebra.coeff_mapRingHom, MonoidAlgebra.coeff_map,
      Finsupp.mapRange_apply, R.res_tr_of_surjective α hα]
  res_tr K H n g hg x := by
    ext
    simp only [MonoidAlgebra.coeff_mapRingHom, AddMonoidHom.mk'_apply, MonoidAlgebra.coeff_map,
      Finsupp.mapRange_apply, R.res_tr K H n g hg, MonoidAlgebra.coeff_sum,
      Finsupp.finsetSum_apply]
  tr_mul_res H x y := by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp only [zero_mul, AddMonoidHom.mk'_apply, MonoidAlgebra.map_zero]
    | add x x' hx hx' => simp only [add_mul, map_add, hx, hx']
    | single a r =>
      induction y using MonoidAlgebra.induction_linear with
      | zero =>
        simp only [map_zero, mul_zero, AddMonoidHom.mk'_apply, MonoidAlgebra.map_single]
      | add y y' hy hy' => simp only [mul_add, map_add, hy, hy']
      | single b s =>
        simp only [MonoidAlgebra.mapRingHom_single, MonoidAlgebra.single_mul_single,
          AddMonoidHom.mk'_apply, MonoidAlgebra.map_single, R.tr_mul_res]

open TensorProduct in
/-- The localization `R[S⁻¹]` at a multiplicative subset `S ⊆ R(e)`, as the base change
`R[S⁻¹](G) = R(e)[S⁻¹] ⊗_{R(e)} R(G)` along `p_G^* : R(e) → R(G)` (by the universal property, the
localization `R(G)[p_G^*(S)⁻¹]`): restrictions `id ⊗ α^*`, transfers `id ⊗ tr_H^G`, which is
`R(e)`-linear by reciprocity.
See more: Schwede, Global homotopy theory, Example 5.2.16.
Catalogue: ht-con-localization-of-a-global-green-functor-at-a-multiplicative-s. -/
noncomputable def localization (S : Submonoid (R.obj Unit)) : GlobalGreenFunctor.{u} where
  obj G _ _ := letI := (R.res (1 : G →* Unit)).toAlgebra; Localization S ⊗[R.obj Unit] R.obj G
  commRing G _ _ := letI := (R.res (1 : G →* Unit)).toAlgebra; inferInstance
  res {G K} _ _ _ _ α :=
    letI := (R.res (1 : G →* Unit)).toAlgebra
    letI := (R.res (1 : K →* Unit)).toAlgebra
    (Algebra.TensorProduct.map (AlgHom.id (R.obj Unit) (Localization S))
      { toRingHom := R.res α, commutes' := fun r => (R.res_comp 1 α r).symm }).toRingHom
  res_id x := by
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul a b =>
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Algebra.TensorProduct.map_tmul,
        AlgHom.coe_id, id_eq, AlgHom.coe_mk, R.res_id]
    | add x y hx hy => simp only [map_add, hx, hy]
  res_comp α β x := by
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul a b =>
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Algebra.TensorProduct.map_tmul,
        AlgHom.coe_id, id_eq, AlgHom.coe_mk, R.res_comp]
    | add x y hx hy => simp only [map_add, hx, hy]
  res_conj g x := by
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul a b =>
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Algebra.TensorProduct.map_tmul,
        AlgHom.coe_id, id_eq, AlgHom.coe_mk, R.res_conj]
    | add x y hx hy => simp only [map_add, hx, hy]
  tr {G} _ _ H :=
    letI := (R.res (1 : G →* Unit)).toAlgebra
    letI := (R.res (1 : H →* Unit)).toAlgebra
    (LinearMap.lTensor (Localization S) (show R.obj H →ₗ[R.obj Unit] R.obj G from
      { toAddHom := (R.tr H).toAddHom, map_smul' := fun r x => by
          change R.tr H (R.res 1 r * x) = R.res 1 r * R.tr H x
          rw [mul_comm, show (1 : H →* Unit) = (1 : G →* Unit).comp H.subtype from rfl,
            R.res_comp, R.tr_mul_res, mul_comm] })).toAddMonoidHom
  tr_top x := by
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul a b =>
      simp only [LinearMap.toAddMonoidHom_coe, LinearMap.lTensor_tmul, LinearMap.coe_mk,
        AddHom.coe_mk, ZeroHom.toFun_eq_coe, AddMonoidHom.toZeroHom_coe, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq, AlgHom.coe_mk,
        R.tr_top]
    | add x y hx hy => simp only [map_add, hx, hy]
  tr_tr H L x := by
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul a b =>
      simp only [LinearMap.toAddMonoidHom_coe, LinearMap.lTensor_tmul, LinearMap.coe_mk,
        AddHom.coe_mk, ZeroHom.toFun_eq_coe, AddMonoidHom.toZeroHom_coe, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq, AlgHom.coe_mk,
        R.tr_tr]
    | add x y hx hy => simp only [map_add, hx, hy]
  res_tr_of_surjective α hα H x := by
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul a b =>
      simp only [LinearMap.toAddMonoidHom_coe, LinearMap.lTensor_tmul, LinearMap.coe_mk,
        AddHom.coe_mk, ZeroHom.toFun_eq_coe, AddMonoidHom.toZeroHom_coe, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq, AlgHom.coe_mk,
        R.res_tr_of_surjective α hα]
    | add x y hx hy => simp only [map_add, hx, hy]
  res_tr K H n g hg x := by
    induction x using TensorProduct.induction_on with
    | zero => exact (map_zero _).trans (Finset.sum_eq_zero fun i _ => by simp only [map_zero]).symm
    | tmul a b =>
      simp only [AlgHom.toRingHom_eq_coe, LinearMap.toAddMonoidHom_coe, LinearMap.lTensor_tmul,
        LinearMap.coe_mk, AddHom.coe_mk, ZeroHom.toFun_eq_coe, AddMonoidHom.toZeroHom_coe,
        RingHom.coe_coe, Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq, AlgHom.coe_mk,
        R.res_tr K H n g hg, tmul_sum]
    | add x y hx hy =>
      rw [map_add, map_add, hx, hy, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by simp only [map_add]
  tr_mul_res H x y := by
    induction x using TensorProduct.induction_on with
    | zero => simp only [zero_mul, map_zero]
    | tmul a b =>
      induction y using TensorProduct.induction_on with
      | zero => simp only [map_zero, mul_zero]
      | tmul c d =>
        simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Algebra.TensorProduct.map_tmul,
          AlgHom.coe_id, id_eq, AlgHom.coe_mk, Algebra.TensorProduct.tmul_mul_tmul,
          LinearMap.toAddMonoidHom_coe, LinearMap.lTensor_tmul, LinearMap.coe_mk, AddHom.coe_mk,
          ZeroHom.toFun_eq_coe, AddMonoidHom.toZeroHom_coe, R.tr_mul_res]
      | add y y' hy hy' => simp only [map_add, mul_add, hy, hy']
    | add x x' hx hx' => simp only [add_mul, map_add, hx, hx']

open TensorProduct in
/-- The localization morphism `i : R → R[S⁻¹]`, `x ↦ 1 ⊗ x` (the localization map at each `G`).
See more: Schwede, Global homotopy theory, Example 5.2.16.
Catalogue: ht-con-localization-of-a-global-green-functor-at-a-multiplicative-s. -/
noncomputable def toLocalization (S : Submonoid (R.obj Unit)) : Hom R (R.localization S) where
  app G _ _ :=
    letI := (R.res (1 : G →* Unit)).toAlgebra
    (Algebra.TensorProduct.includeRight :
      R.obj G →ₐ[R.obj Unit] Localization S ⊗[R.obj Unit] R.obj G).toRingHom
  app_res _ _ := rfl
  app_tr _ _ := rfl

/-- Power operations making `R` a global power functor: `P^m : R(G) → R(Σ_m ≀ G)` (`P⁰ = 1`),
axioms (i)–(viii).
See more: Schwede, Global homotopy theory, Definition 5.1.6.
Catalogue: ht-def-global-power-functor. -/
structure PowerOperations where
  /-- The power operation `P^m : R(G) → R(Σ_m ≀ G)`. -/
  pow {G : Type} [Group G] [Finite G] (m : ℕ) : R.obj G → R.obj (≀[m] G)
  pow_zero {G : Type} [Group G] [Finite G] (x : R.obj G) : pow 0 x = 1
  pow_one_eq {G : Type} [Group G] [Finite G] (m : ℕ) : pow m (1 : R.obj G) = 1
  res_pow_one {G : Type} [Group G] [Finite G] (x : R.obj G) :
    R.res (Equiv.Perm.wreathUnit G) (pow 1 x) = x
  pow_res {G K : Type} [Group G] [Finite G] [Group K] [Finite K] (α : K →* G) (m : ℕ)
    (x : R.obj G) : pow m (R.res α x) = R.res (Equiv.Perm.wreathMap m α) (pow m x)
  pow_mul {G : Type} [Group G] [Finite G] (m : ℕ) (x y : R.obj G) :
    pow m (x * y) = pow m x * pow m y
  res_pow_add {G : Type} [Group G] [Finite G] (k l : ℕ) (hk : 0 < k) (hl : 0 < l) (x : R.obj G) :
    R.res (Equiv.Perm.wreathSum rfl G) (pow (k + l) x) = R.extProd (pow k x) (pow l x)
  res_pow_mul {G : Type} [Group G] [Finite G] (k m : ℕ) (hk : 0 < k) (hm : 0 < m) (x : R.obj G) :
    R.res (Equiv.Perm.wreathProd k m G) (pow (k * m) x) = pow k (pow m x)
  pow_add {G : Type} [Group G] [Finite G] (m : ℕ) (x y : R.obj G) :
    pow m (x + y) = R.expAdd (fun k => pow k x) (fun k => pow k y) m
  pow_tr {G : Type} [Group G] [Finite G] (H : Subgroup G) (m : ℕ) (x : R.obj H) :
    pow m (R.tr H x) = R.trAlong (Equiv.Perm.wreathMap m H.subtype) (fun _ _ h =>
      SemidirectProduct.ext (funext fun i => Subtype.ext
        (congrFun (congrArg SemidirectProduct.left h) i)) (congrArg SemidirectProduct.right h :))
      (pow m x)
namespace PowerOperations
variable {R} (P : R.PowerOperations)
/-- The norm `N_H^G = Ψ^* ∘ P^m : R(H) → R(G)`, `g` an `H`-basis of `G` (`G = ⊔ g_i H`), `Ψ` its
classifying homomorphism: `γ g_i = g_{σ i} h_{σ i}` for `Ψ γ = (h, σ)`.
See more: Schwede, Global homotopy theory, Remark 5.1.7, p. 465.
Catalogue: ht-con-norm-map-8. -/
def norm {H : Subgroup G} {m : ℕ} (g : Fin m → G)
    (_hg : ∀ γ : G, ∃! p : Fin m × H, g p.1 * p.2 = γ) (Ψ : G →* ≀[m] H)
    (_hΨ : ∀ γ i, γ * g i = g ((Ψ γ).right i) * (Ψ γ).left ((Ψ γ).right i))
    (x : R.obj H) : R.obj G :=
  R.res Ψ (P.pow m x)

/-- `Mon(S)`: the submonoid of monoid-like elements `x ∈ S(e)`, `P^m(x) = p_{Σ_m}^*(x^m)` for all
`m ≥ 1`, where `p_{Σ_m} : Σ_m → e`.
See more: Schwede, Global homotopy theory, Example 5.3.5, p. 512, prose.
Convention: the book prints `P^m(x) = p_{Σ_m}^*(x)`, without the exponent; that forces `x² = x` and excludes the `a ∈ M` in `R[M]`, where `P^m(a) = a^m`, which the book then maps to `Mon(S)`.
Catalogue: ht-con-global-power-functor-structure-on-the-monoid-ring-r-m-and-mo. -/
def monoidLike : Submonoid (R.obj Unit) where
  carrier := {x | ∀ m : ℕ, 0 < m → P.pow m x = R.res (1 : ≀[m] Unit →* Unit) (x ^ m)}
  one_mem' m _ := by rw [P.pow_one_eq, one_pow, map_one]
  mul_mem' hx hy m hm := by rw [P.pow_mul, hx m hm, hy m hm, mul_pow, map_mul]
end PowerOperations
end GlobalGreenFunctor

/-- A global power functor: a global Green functor with power operations.
See more: Schwede, Global homotopy theory, Definition 5.1.6.
Catalogue: ht-def-global-power-functor. -/
structure GlobalPowerFunctor where
  /-- The underlying global Green functor. -/
  toGlobalGreenFunctor : GlobalGreenFunctor.{u}
  /-- The power operations on the underlying global Green functor. -/
  P : toGlobalGreenFunctor.PowerOperations
namespace GlobalPowerFunctor
/-- A morphism of global power functors: a morphism of global Green functors with
`φ(P^m x) = P^m(φ x)`.
See more: Schwede, Global homotopy theory, Definition 5.1.6.
Catalogue: ht-def-global-power-functor. -/
structure Hom (R S : GlobalPowerFunctor.{u}) extends
    GlobalGreenFunctor.Hom R.toGlobalGreenFunctor S.toGlobalGreenFunctor where
  app_pow {G : Type} [Group G] [Finite G] (m : ℕ) (x : R.toGlobalGreenFunctor.obj G) :
    app (≀[m] G) (R.P.pow m x) = S.P.pow m (app G x)

/-- `GlPow`, the category of global power functors.
See more: Schwede, Global homotopy theory, Definition 5.1.6.
Catalogue: ht-def-global-power-functor. -/
instance category : Category GlobalPowerFunctor.{u} where
  Hom := Hom
  id R := ⟨𝟙 R.toGlobalGreenFunctor, fun _ _ => rfl⟩
  comp {R _ T} φ ψ := ⟨(φ.toHom ≫ ψ.toHom : R.toGlobalGreenFunctor ⟶ T.toGlobalGreenFunctor),
    fun {G} _ _ m x => (congrArg (ψ.app (≀[m] G)) (φ.app_pow m x)).trans (ψ.app_pow m (φ.app G x))⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl
end GlobalPowerFunctor

/-- A morphism of ultra-commutative ring spectra is a global equivalence (for the class `F` and
the equivariant homotopy groups `π`, parameters as in `OrthogonalSpectrum.globalFEquivalence`)
when its underlying morphism of orthogonal spectra is one.
See more: Schwede, Global homotopy theory, p. 528, prose (preceding Theorem 5.4.3).
Catalogue: ht-def-global-equivalence-and-positive-global-fibration-of-ultra-co. -/
def UltraCommutativeRingSpectrum.globalEquivalence
    (F : ∀ (K : Type u) [Group K] [TopologicalSpace K], Prop)
    (π : ∀ (K : Type u) [Group K] [TopologicalSpace K], ℤ →
      OrthogonalSpectrum.{u} ⥤ AddCommGrpCat.{u}) :
    MorphismProperty UltraCommutativeRingSpectrum.{u} := fun _ _ f =>
  OrthogonalSpectrum.globalFEquivalence F π f.hom.toHom
