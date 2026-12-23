import Canon.AlgebraicTopology.Spectrum.HInfinity.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.AlgebraicTopology.SingularSet
import Mathlib.CategoryTheory.SingleObj
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.LinearAlgebra.LeftExact
import Mathlib.Topology.Instances.AddCircle.Defs

universe u v w

open CategoryTheory
noncomputable section

/-- The *wreath product* `T ≀ X = T ⋉ X^Z` of a group `X` by a group `T` acting on a set `Z`: the
semidirect product `(Z → X) ⋊ T`, `T` permuting the factors, `(t • f)(z) = f(t⁻¹ • z)`. A subgroup
`T ⊆ Σ_Z` acts through `Σ_Z`; `Σ_n ≀ X` is `T = Σ_{Fin n}`; a group `Z` acting on itself gives
Mathlib's regular wreath product `X ≀ᵣ Z`. `T` is any group acting on `Z`; the source's case is a
subgroup `T ≤ Equiv.Perm Z`. The order is swapped and `f` is read through `t⁻¹`: the source's pair
`(t, f)`, read by p. 53's square, is `inr t * inl f = ⟨t • f, t⟩`, and under it the product is
`(t₁, f₁)(t₂, f₂) = (t₁t₂, (t₂⁻¹ • f₁) f₂)`, `(t₂⁻¹ • f₁)(z) = f₁(t₂ • z)`.
See more: Ando–Hopkins–Strickland, The sigma orientation is an H∞ map, p. 52, unnumbered.
Catalogue: ht-def-wreath-product. -/
abbrev WreathProduct (T : Type*) [Group T] (Z : Type*) [MulAction T Z] (X : Type*) [Group X] :=
  (Z → X) ⋊[mulAutArrow] T

/-- The action of `T ≀ Σ_X` on `Z × X` by permutations, `⟨τ, σ⟩(z, x) = (σ • z, τ(σ • z)(x))`;
in the source's pairs, `(σ, τ)(z, x) = (σ • z, τ z x)`: the print's `τ ∈ Σ_X` is `τ ∈ Σ_X^Z`.
See more: Ando–Hopkins–Strickland, The sigma orientation is an H∞ map, p. 53, unnumbered.
Catalogue: ht-con-homomorphism-of-symmetric-group-wreath-products-determined-b. -/
def WreathProduct.toPerm {T Z X : Type*} [Group T] [MulAction T Z] :
    WreathProduct T Z (Equiv.Perm X) →* Equiv.Perm (Z × X) where
  toFun w :=
    { toFun := fun p => (w.right • p.1, w.left (w.right • p.1) p.2)
      invFun := fun p => (w.right⁻¹ • p.1, (w.left p.1)⁻¹ p.2)
      left_inv := fun p => by
        simp only [inv_smul_smul, Equiv.Perm.coe_inv, Equiv.symm_apply_apply, Prod.mk.eta]
      right_inv := fun p => by
        simp only [smul_inv_smul, Equiv.Perm.coe_inv, Equiv.apply_symm_apply, Prod.mk.eta] }
  map_one' := Equiv.ext fun p => by
    simp only [SemidirectProduct.one_right, one_smul, SemidirectProduct.one_left, Pi.one_apply,
      Equiv.Perm.coe_one, id_eq, Prod.mk.eta, inv_one, Equiv.coe_fn_mk]
  map_mul' w₁ w₂ := Equiv.ext fun p => Prod.ext (mul_smul _ _ _) (by
    show (w₁.left ((w₁.right * w₂.right) • p.1) *
        w₂.left (w₁.right⁻¹ • (w₁.right * w₂.right) • p.1)) p.2 =
      w₁.left (w₁.right • w₂.right • p.1) (w₂.left (w₂.right • p.1) p.2)
    rw [mul_smul, inv_smul_smul]
    rfl)

namespace Function.Exact

variable {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z] {i : X →+ Y}
  {π : Y →+ Z}

/-- The preimage `i⁻¹(y) ∈ X` of an element `y ∈ ker π = im i` (unique for `i` injective).
See more: Ando–Hopkins–Strickland, The sigma orientation is an H∞ map, p. 52, unnumbered (equation
B.5 and the formula for g).
Catalogue: ht-con-homomorphism-to-a-wreath-product-determined-by-a-set-theoret. -/
def preimage (hex : Function.Exact i π) (y : Y) (hy : π y = 0) : X :=
  ((hex y).1 hy).choose

/-- The cocycle `c_y(z) = i⁻¹(y + s(z - πy) - s z)` of a set-theoretic splitting `s`; the source's
`f_y(z') = y + s(z') - s(πy + z')` at `z' = z - πy`.
See more: Ando–Hopkins–Strickland, The sigma orientation is an H∞ map, p. 52, unnumbered (equation
B.5 and the formula for g).
Catalogue: ht-con-homomorphism-to-a-wreath-product-determined-by-a-set-theoret. -/
def splittingCocycle (hex : Function.Exact i π) (s : Z → Y) (hs : ∀ z, π (s z) = z) (y : Y)
    (z : Z) : X :=
  hex.preimage (y + s (z - π y) - s z) (by rw [map_sub, map_add, hs, hs]; abel)

/-- `g : Y → Z ≀ X`, `g(y) = (πy, f_y)`, of a splitting `s : Z → Y` (`π ∘ s = id`) of the sets of a
short exact sequence `X → Y → Z` of abelian groups: right part `πy`, left part `z ↦ f_y(z - πy)`.
The source prints no law for `T ⋉ X^Z`; `g` is a homomorphism for the law
`(t₁, f₁)(t₂, f₂) = (t₁t₂, (t₂⁻¹ • f₁) f₂)` that `(t, f) ↦ inr t * inl f` carries to Mathlib's.
Not used here: the source's `Z` finite; the user `bgPlus` carries `[Finite A]`.
See more: Ando–Hopkins–Strickland, The sigma orientation is an H∞ map, p. 52, unnumbered (equation
B.5 and the formula for g).
Catalogue: ht-con-homomorphism-to-a-wreath-product-determined-by-a-set-theoret. -/
def toWreathProduct (hex : Function.Exact i π) (hi : Function.Injective i) (s : Z → Y)
    (hs : ∀ z, π (s z) = z) :
    Multiplicative Y →* WreathProduct (Multiplicative Z) Z (Multiplicative X) where
  toFun y := ⟨fun z => .ofAdd (hex.splittingCocycle s hs y.toAdd z), .ofAdd (π y.toAdd)⟩
  map_one' := by
    have key : ∀ y hy, i (hex.preimage y hy) = y := fun y hy => ((hex y).1 hy).choose_spec
    refine SemidirectProduct.ext (funext fun z => hi ?_) (congrArg Multiplicative.ofAdd π.map_zero)
    show i (hex.splittingCocycle s hs 0 z) = i 0
    simp only [splittingCocycle]
    rw [key, map_zero, map_zero, sub_zero, zero_add, sub_self]
  map_mul' y₁ y₂ := by
    have key : ∀ y hy, i (hex.preimage y hy) = y := fun y hy => ((hex y).1 hy).choose_spec
    refine SemidirectProduct.ext (funext fun z => hi ?_)
      (congrArg Multiplicative.ofAdd (map_add π _ _))
    show i (hex.splittingCocycle s hs (y₁.toAdd + y₂.toAdd) z) = i (hex.splittingCocycle s hs
      y₁.toAdd z + hex.splittingCocycle s hs y₂.toAdd (-π y₁.toAdd + z))
    simp only [splittingCocycle]
    rw [map_add i, key, key, key, map_add π,
      show -π y₁.toAdd + z - π y₂.toAdd = z - (π y₁.toAdd + π y₂.toAdd) by abel,
      show -π y₁.toAdd + z = z - π y₁.toAdd by abel]
    abel

/-- The bijection `Y ≃ Z × X` of a set-theoretic splitting `s`, `s z + i x ↤ (z, x)`, so
`y ↦ (πy, i⁻¹(y - s(πy)))`.
See more: Ando–Hopkins–Strickland, The sigma orientation is an H∞ map, p. 53, unnumbered.
Catalogue: ht-con-homomorphism-of-symmetric-group-wreath-products-determined-b. -/
def splittingEquiv (hex : Function.Exact i π) (hi : Function.Injective i) (s : Z → Y)
    (hs : ∀ z, π (s z) = z) : Y ≃ Z × X where
  toFun y := (π y, hex.preimage (y - s (π y)) (by rw [map_sub, hs, sub_self]))
  invFun p := s p.1 + i p.2
  left_inv y := by
    have key : ∀ y hy, i (hex.preimage y hy) = y := fun y hy => ((hex y).1 hy).choose_spec
    dsimp only
    rw [key]; abel
  right_inv p := by
    have key : ∀ y hy, i (hex.preimage y hy) = y := fun y hy => ((hex y).1 hy).choose_spec
    have h₁ : π (s p.1 + i p.2) = p.1 := by rw [map_add, hs, (hex _).2 ⟨p.2, rfl⟩, add_zero]
    refine Prod.ext h₁ (hi ?_)
    dsimp only
    rw [key, h₁]; abel

/-- `h : Σ_Z ≀ Σ_X → Σ_Y`, `h(σ, τ)(s(z) + x) = s(σz) + τ(x)`, of a set splitting `s : Z → Y`
of a short exact sequence `X → Y → Z` of abelian groups: `⟨τ, σ⟩` sends `s z + i x` to
`s(σz) + i(τ(σz)x)`, `τ` read at the target coordinate. The print's `τ ∈ Σ_X` is `τ ∈ Σ_X^Z`:
in the source's pairs, `(σ, τ)(s z + i x) = s(σz) + i(τ z x)`, `τ` read at `z`.
Not used here: the source's `Z`, `X` finite; `bhPlus` carries `[Finite A]`.
See more: Ando–Hopkins–Strickland, The sigma orientation is an H∞ map, p. 53, unnumbered.
Catalogue: ht-con-homomorphism-of-symmetric-group-wreath-products-determined-b. -/
def toPermOfSplitting (hex : Function.Exact i π) (hi : Function.Injective i) (s : Z → Y)
    (hs : ∀ z, π (s z) = z) : WreathProduct (Equiv.Perm Z) Z (Equiv.Perm X) →* Equiv.Perm Y :=
  (hex.splittingEquiv hi s hs).symm.permCongrHom.toMonoidHom.comp WreathProduct.toPerm

end Function.Exact

namespace CoordinateFree

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

set_option hygiene false in
local notation "𝕌" => (IndexingSet.univ : IndexingSet U)

/-- `BG₊ = BG ⊔ *`, `BG = |N(G)|` the geometric realisation of the nerve of `G` as a one-object
category, based at the added point.
See more: Ando–Hopkins–Strickland, The sigma orientation is an H∞ map, §B, unnumbered, prose (p. 53).
Catalogue: ht-con-maps-bg-and-bh-between-extended-powers-of-the-sphere-associa. -/
abbrev ClassifyingSpacePlus (G : Type w) [Group G] : Type w :=
  SSet.toTop.obj (nerve (SingleObj G)) ⊕ Unit

/-- `Σ^∞(Bφ)₊ : Σ^∞BG₊ → Σ^∞BH₊` of a homomorphism `φ : G → H`: the unique map extending
`η ∘ (1 ∧ (Bφ)₊)`, `Bφ = |N(φ)|`.
See more: Ando–Hopkins–Strickland, The sigma orientation is an H∞ map, §B, unnumbered, prose (p. 53).
Catalogue: ht-con-maps-bg-and-bh-between-extended-powers-of-the-sphere-associa. -/
def SuspensionSpectrum.classifyingMap {G H : Type w} [Group G] [Group H] (φ : G →* H)
    (E : SuspensionSpectrum.{u, w, v} 𝕌 (Sum.inr () : ClassifyingSpacePlus G))
    (F : SuspensionSpectrum.{u, w, v} 𝕌 (Sum.inr () : ClassifyingSpacePlus H)) :
    E.spectrum ⟶ F.spectrum :=
  (E.universal F.spectrum
    { map := fun V => (F.unit.map V).comp ((ContinuousMap.id _).prodMap
        ⟨Sum.map (SSet.toTop.map (nerveMap (SingleObj.mapHom G H φ))).hom id,
          (SSet.toTop.map (nerveMap (SingleObj.mapHom G H φ))).hom.continuous.sumMap
            continuous_id⟩)
      map_infty := fun V _ => F.unit.map_infty V _
      map_base := fun V p => F.unit.map_base V p
      map_structureMap := fun V W h p a _ => F.unit.map_structureMap V W h p a _ }).exists.choose

local notation "ℚ/ℤ" => AddCircle (1 : ℚ)

/-- `Bg₊ : D_A S⁰ = Σ^∞BA*₊ → Σ^∞B(B* ≀ C*)₊ = D_B D_C S⁰` of a short exact sequence
`B → A → C` together with a splitting `s` of the sets of its dual `C* → A* → B*`
(`A* = Hom_ℤ(A, ℚ/ℤ)`, the restriction `A* → B*` surjective): `Σ^∞(Bg)₊`, `g : A* → B* ≀ C*` of `s`.
See more: Ando–Hopkins–Strickland, The sigma orientation is an H∞ map, §B, unnumbered, prose (p. 53).
Catalogue: ht-con-maps-bg-and-bh-between-extended-powers-of-the-sphere-associa. -/
def bgPlus {A B C : Type w} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [Finite A]
    {ι : B →ₗ[ℤ] A} {π : A →ₗ[ℤ] C} (hex : Function.Exact ι π) (hπ : Function.Surjective π)
    (s : (B →ₗ[ℤ] ℚ/ℤ) → (A →ₗ[ℤ] ℚ/ℤ)) (hs : ∀ χ, LinearMap.lcomp ℤ ℚ/ℤ ι (s χ) = χ)
    (E : SuspensionSpectrum.{u, w, v} 𝕌
      (Sum.inr () : ClassifyingSpacePlus (Multiplicative (A →ₗ[ℤ] ℚ/ℤ))))
    (F : SuspensionSpectrum.{u, w, v} 𝕌 (Sum.inr () : ClassifyingSpacePlus (WreathProduct
      (Multiplicative (B →ₗ[ℤ] ℚ/ℤ)) (B →ₗ[ℤ] ℚ/ℤ) (Multiplicative (C →ₗ[ℤ] ℚ/ℤ))))) :
    E.spectrum ⟶ F.spectrum :=
  SuspensionSpectrum.classifyingMap (Function.Exact.toWreathProduct
    (i := (LinearMap.lcomp ℤ ℚ/ℤ π).toAddMonoidHom) (π := (LinearMap.lcomp ℤ ℚ/ℤ ι).toAddMonoidHom)
    (LinearMap.exact_lcomp_of_exact_of_surjective ℚ/ℤ hex hπ)
    (LinearMap.lcomp_injective_of_surjective π hπ) s hs) E F

/-- `Bh₊ : D_{|B|} D_{|C|} S⁰ = Σ^∞B(Σ_{B*} ≀ Σ_{C*})₊ → Σ^∞BΣ_{A*}₊ = D_{|A|} S⁰` of a short
exact sequence `B → A → C` together with a splitting `s` of the sets of its dual
`C* → A* → B*`: `Σ^∞(Bh)₊` for `h : Σ_{B*} ≀ Σ_{C*} → Σ_{A*}` of `s`.
See more: Ando–Hopkins–Strickland, The sigma orientation is an H∞ map, §B, unnumbered, prose (p. 53).
Catalogue: ht-con-maps-bg-and-bh-between-extended-powers-of-the-sphere-associa. -/
def bhPlus {A B C : Type w} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [Finite A]
    {ι : B →ₗ[ℤ] A} {π : A →ₗ[ℤ] C} (hex : Function.Exact ι π) (hπ : Function.Surjective π)
    (s : (B →ₗ[ℤ] ℚ/ℤ) → (A →ₗ[ℤ] ℚ/ℤ)) (hs : ∀ χ, LinearMap.lcomp ℤ ℚ/ℤ ι (s χ) = χ)
    (E : SuspensionSpectrum.{u, w, v} 𝕌 (Sum.inr () : ClassifyingSpacePlus (WreathProduct
      (Equiv.Perm (B →ₗ[ℤ] ℚ/ℤ)) (B →ₗ[ℤ] ℚ/ℤ) (Equiv.Perm (C →ₗ[ℤ] ℚ/ℤ)))))
    (F : SuspensionSpectrum.{u, w, v} 𝕌
      (Sum.inr () : ClassifyingSpacePlus (Equiv.Perm (A →ₗ[ℤ] ℚ/ℤ)))) :
    E.spectrum ⟶ F.spectrum :=
  SuspensionSpectrum.classifyingMap (Function.Exact.toPermOfSplitting
    (i := (LinearMap.lcomp ℤ ℚ/ℤ π).toAddMonoidHom) (π := (LinearMap.lcomp ℤ ℚ/ℤ ι).toAddMonoidHom)
    (LinearMap.exact_lcomp_of_exact_of_surjective ℚ/ℤ hex hπ)
    (LinearMap.lcomp_injective_of_surjective π hπ) s hs) E F

end CoordinateFree
