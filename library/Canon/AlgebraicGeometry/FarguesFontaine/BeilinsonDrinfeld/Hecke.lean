import Canon.AlgebraicGeometry.FarguesFontaine.BeilinsonDrinfeld.Divisor
import Canon.AlgebraicGeometry.FarguesFontaine.AffineGrassmannian.Schubert
import Canon.RingTheory.AdicCompletion.Map
import Mathlib.Algebra.Category.Grp.Adjunctions
import Mathlib.CategoryTheory.Action

universe u v w
open CategoryTheory Opposite PeriodSheaf

noncomputable section

/-- `𝔾_m` over a ring `O`, the group functor `R ↦ Rˣ` on commutative `O`-algebras. -/
local notation "𝔾ₘ[" O "]" => forget₂ (CommAlgCat O) CommRingCat ⋙
  forget₂ CommRingCat CommMonCat ⋙ forget₂ CommMonCat MonCat ⋙ MonCat.units

/-- `B⁺_{Div^d}(S) → B_{Div^d}(S)` along `(ξ)`, as a morphism of `O`-algebras. -/
local notation "ι⁺" O:max ξ:max =>
  CommAlgCat.ofHom (IsScalarTower.toAlgHom O (BDivPlus (Ideal.span {ξ})) (BDiv ξ))

/-- `B⁺_{Div^I}(S)[1/ξ_{I_j}]`, `ξ_{I_j} = ∏_{c i = j} ξᵢ`. -/
local notation "B⁺[" ξ "][1/" c "," j "]" => Localization.Away
  (algebraMap _ (BDivPlus (Ideal.span {∏ i, ξ i})) (∏ i ∈ Finset.univ.filter (c · = j), ξ i))

namespace AlgebraicGroup

variable {O : Type u} [CommRing O] (G : CommAlgCat.{u} O ⥤ GrpCat.{u}) {A : Type u} [CommRing A]
  [Algebra O A]

/-- The Beilinson–Drinfeld Grassmannian `Gr_{G,Div^d} = LG / L⁺G` over `Div^d_Y` at `S`, over the
`S`-point with divisor `(ξ)`: `G(B_{Div^d}(S)) / G(B⁺_{Div^d}(S))`.
See more: fargues-scholze-geometrization, §VI (chapter introduction), unnumbered.
Catalogue: nt-def-beilinson-drinfeld-grassmannian. -/
abbrev BeilinsonDrinfeldGrassmannianDiv (ξ : A) : Type u :=
  G.obj (CommAlgCat.of O (BDiv ξ)) ⧸ (G.map (ι⁺ O ξ)).hom.range

/-- The action `(h₁, h₂) • g = h₁ g h₂⁻¹` of `L⁺G × L⁺G` on `LG` at `S`, with quotient `Hck`.
See more: fargues-scholze-geometrization, §VI (chapter introduction), unnumbered.
Catalogue: nt-def-local-hecke-stack-2. -/
abbrev heckeAction (ξ : A) : MulAction (G.obj (CommAlgCat.of O (BDivPlus (Ideal.span {ξ}))) ×
    G.obj (CommAlgCat.of O (BDivPlus (Ideal.span {ξ})))) (G.obj (CommAlgCat.of O (BDiv ξ))) where
  smul h g := (G.map (ι⁺ O ξ)).hom h.1 * g * ((G.map (ι⁺ O ξ)).hom h.2)⁻¹
  one_smul g := show (G.map _).hom (1 : _ × _).1 * g * ((G.map _).hom (1 : _ × _).2)⁻¹ = g by
    simp only [Prod.fst_one, map_one, one_mul, Prod.snd_one, inv_one, mul_one]
  mul_smul h h' g := show (G.map _).hom (h * h').1 * g * ((G.map _).hom (h * h').2)⁻¹ =
    (G.map _).hom h.1 * ((G.map _).hom h'.1 * g * ((G.map _).hom h'.2)⁻¹) *
      ((G.map _).hom h.2)⁻¹ by
    simp only [Prod.fst_mul, map_mul, mul_assoc, Prod.snd_mul, mul_inv_rev]

attribute [local instance] heckeAction

/-- The local Hecke stack `Hck_{G,Div^d} = [L⁺G \ LG / L⁺G]` over `Div^d_Y` at `S`: the action
groupoid of `L⁺G(S) × L⁺G(S)` on `LG(S)` (`heckeAction`), equivalently `L⁺G \ Gr_{G,Div^d}`.
See more: fargues-scholze-geometrization, §VI (chapter introduction), unnumbered.
Catalogue: nt-def-local-hecke-stack-2. -/
abbrev LocalHeckeStackDiv (ξ : A) : Type u :=
  ActionCategory (G.obj (CommAlgCat.of O (BDivPlus (Ideal.span {ξ}))) ×
    G.obj (CommAlgCat.of O (BDivPlus (Ideal.span {ξ})))) (G.obj (CommAlgCat.of O (BDiv ξ)))

variable {I : Type*} [Fintype I]

/-- `Gr^I_G = Gr_{G,Div^d} ×_{Div^d} (Div¹)^I`, `d = |I|`, at the `S`-point `(ξᵢ)_{i ∈ I}` of
`(Div¹)^I`: `Gr_{G,Div^d}` at the divisor `∑ᵢ (ξᵢ) = (∏ᵢ ξᵢ)`.
See more: fargues-scholze-geometrization, §VI.9, unnumbered.
Catalogue: nt-def-local-hecke-stack-and-affine-grassmannian-indexed-by-a-finit. -/
abbrev BeilinsonDrinfeldGrassmannianFin (ξ : I → A) : Type u :=
  BeilinsonDrinfeldGrassmannianDiv G (∏ i, ξ i)

/-- `Hck^I_G = Hck_{G,Div^d} ×_{Div^d} (Div¹)^I`, `d = |I|`, at the `S`-point `(ξᵢ)_{i ∈ I}`:
`Hck_{G,Div^d}` at the divisor `(∏ᵢ ξᵢ)`.
See more: fargues-scholze-geometrization, §VI.9, unnumbered.
Catalogue: nt-def-local-hecke-stack-and-affine-grassmannian-indexed-by-a-finit. -/
abbrev LocalHeckeStackFin (ξ : I → A) : Type u :=
  LocalHeckeStackDiv G (∏ i, ξ i)

variable {k : ℕ} (c : I → Fin k) (ξ : I → A)

/-- Trivialised `E₀, …, E_k` on `B⁺_{Div^I}(S)`, `g_j : E_j ≅ E_{j-1}` over `B⁺[1/ξ_{I_j}]`,
`I_j = c⁻¹(j)`; `(h_j) ∈ L⁺G(S)^{k+1}` re-trivialises: `g_j ↦ h_{j-1} g_j h_j⁻¹`.
See more: fargues-scholze-geometrization, proof of Definition/Proposition VI.9.4, unnumbered.
Catalogue: nt-def-convolution-local-hecke-stack-of-a-chain-of-g-bundles. -/
abbrev convolutionHeckeAction :
    MulAction (Fin (k + 1) → G.obj (CommAlgCat.of O (BDivPlus (Ideal.span {∏ i, ξ i}))))
      (∀ j : Fin k, G.obj (CommAlgCat.of O (B⁺[ξ][1/c, j]))) where
  smul h g j := (G.map (CommAlgCat.ofHom (IsScalarTower.toAlgHom O _ _))).hom (h j.castSucc) *
    g j * ((G.map (CommAlgCat.ofHom (IsScalarTower.toAlgHom O _ _))).hom (h j.succ))⁻¹
  one_smul g := funext fun j => show (G.map _).hom ((1 : Fin (k + 1) → _) j.castSucc) * g j *
    ((G.map _).hom ((1 : Fin (k + 1) → _) j.succ))⁻¹ = g j by
    simp only [Pi.one_apply, map_one, one_mul, inv_one, mul_one]
  mul_smul h h' g := funext fun j => show (G.map _).hom ((h * h') j.castSucc) * g j *
      ((G.map _).hom ((h * h') j.succ))⁻¹ = (G.map _).hom (h j.castSucc) *
      ((G.map _).hom (h' j.castSucc) * g j * ((G.map _).hom (h' j.succ))⁻¹) *
        ((G.map _).hom (h j.succ))⁻¹ by
    simp only [Pi.mul_apply, map_mul, mul_assoc, mul_inv_rev]

attribute [local instance] convolutionHeckeAction

/-- The convolution local Hecke stack `Hck^{I;I₁,…,I_k}_G` over `(Div¹)^I` at `S`: the action
groupoid of `L⁺G(S)^{k+1}` on chains `(g_j)`, `g_j ∈ G(B⁺[1/ξ_{I_j}])` (`convolutionHeckeAction`).
See more: fargues-scholze-geometrization, proof of Definition/Proposition VI.9.4, unnumbered.
Catalogue: nt-def-convolution-local-hecke-stack-of-a-chain-of-g-bundles. -/
abbrev ConvolutionLocalHeckeStack : Type u :=
  ActionCategory (Fin (k + 1) → G.obj (CommAlgCat.of O (BDivPlus (Ideal.span {∏ i, ξ i}))))
    (∀ j : Fin k, G.obj (CommAlgCat.of O (B⁺[ξ][1/c, j])))

/-- `B⁺[1/ξ_{I_j}] → B⁺[1/ξ_I] = B_{Div^I}(S)`, defined as `ξ_{I_j}` divides `ξ_I = ∏ ξᵢ`.
See more: fargues-scholze-geometrization, proof of Definition/Proposition VI.9.4, unnumbered.
Catalogue: nt-def-convolution-local-hecke-stack-of-a-chain-of-g-bundles. -/
def convolutionLocalizationMap (j : Fin k) : B⁺[ξ][1/c, j] →ₐ[O] BDiv (∏ i, ξ i) :=
  IsLocalization.Away.liftAlgHom (algebraMap A (BDivPlus (Ideal.span {∏ i, ξ i}))
    (∏ i ∈ Finset.univ.filter (c · = j), ξ i)) (f := IsScalarTower.toAlgHom O _ (BDiv (∏ i, ξ i)))
    (isUnit_of_dvd_unit (map_dvd _ (map_dvd _ (Finset.prod_dvd_prod_of_subset _ _ ξ
      (Finset.filter_subset _ _)))) (IsLocalization.Away.algebraMap_isUnit _))

/-- The map `m : Hck^{I;I₁,…,I_k}_G → Hck^I_G` remembering `(E₀, E_k)` on objects: the composite
`g₁ ⋯ g_k ∈ LG(S)` of the chain over `B = B⁺[1/ξ_I]`.
See more: fargues-scholze-geometrization, proof of Definition/Proposition VI.9.4, unnumbered.
Catalogue: nt-def-convolution-local-hecke-stack-of-a-chain-of-g-bundles. -/
def convolutionHeckeMul (g : ∀ j : Fin k, G.obj (CommAlgCat.of O (B⁺[ξ][1/c, j]))) :
    G.obj (CommAlgCat.of O (BDiv (∏ i, ξ i))) :=
  (List.ofFn fun j => (G.map (CommAlgCat.ofHom (convolutionLocalizationMap c ξ j))).hom (g j)).prod

/-- `B⁺ = A^∧_I → A^∧_J` for ideals `I ≤ J` (through `A / Iⁿ → A / Jⁿ`); for `I = (ξ_I)`,
`J = (ξ_{I_j})`, `ξ_{I_j} ∣ ξ_I`, the map `B⁺_{Div^I}(S) → B⁺_{Div^{I_j}}(S)` used by `p_j`. It is
the library's `AdicCompletion.mapAlgHom` of the identity of `A`.
See more: fargues-scholze-geometrization, proof of Definition/Proposition VI.9.4, unnumbered.
Catalogue: nt-def-convolution-local-hecke-stack-of-a-chain-of-g-bundles. -/
def bDivPlusMapOfLE {I' J' : Ideal A} (h : I' ≤ J') : BDivPlus I' →ₐ[A] BDivPlus J' :=
  AdicCompletion.mapAlgHom (AlgHom.id A A) fun n => ⟨n, Ideal.pow_right_mono h n⟩

/-- `(ξ_I) ⊆ (ξ_{I_j})`, as `ξ_{I_j} = ∏_{c i = j} ξᵢ` divides `ξ_I = ∏ ξᵢ`. -/
local notation "hI[" ξ "," c "," j "]" => Iff.mpr Ideal.span_singleton_le_span_singleton
  (Finset.prod_dvd_prod_of_subset _ Finset.univ ξ (Finset.filter_subset (c · = j) _))

/-- `B⁺_{Div^I}(S)[1/ξ_{I_j}] → B_{Div^{I_j}}(S) = B⁺_{Div^{I_j}}(S)[1/ξ_{I_j}]`: `bDivPlusMapOfLE`
along `(ξ_I) ⊆ (ξ_{I_j})`, localised at `ξ_{I_j}`.
See more: fargues-scholze-geometrization, proof of Definition/Proposition VI.9.4, unnumbered.
Catalogue: nt-def-convolution-local-hecke-stack-of-a-chain-of-g-bundles. -/
def convolutionProjectionMap (j : Fin k) :
    B⁺[ξ][1/c, j] →ₐ[O] BDiv (∏ i ∈ Finset.univ.filter (c · = j), ξ i) :=
  IsLocalization.Away.liftAlgHom (algebraMap A (BDivPlus (Ideal.span {∏ i, ξ i}))
    (∏ i ∈ Finset.univ.filter (c · = j), ξ i))
    (f := (IsScalarTower.toAlgHom O _ (BDiv (∏ i ∈ Finset.univ.filter (c · = j), ξ i))).comp
      ((bDivPlusMapOfLE hI[ξ, c, j]).restrictScalars O))
    (by
      rw [AlgHom.comp_apply, AlgHom.restrictScalars_apply, AlgHom.commutes,
        IsScalarTower.coe_toAlgHom']
      exact IsLocalization.Away.algebraMap_isUnit _)

/-- The projection `p_j : Hck^{I;I₁,…,I_k}_G → Hck^{I_j}_G` (`j` counted from `0`) remembering the
`j`-th step of the chain: on objects `g_j ∈ G(B⁺_I[1/ξ_{I_j}])` pushed to `LG_{I_j}(S)` along
`convolutionProjectionMap`; on morphisms `(h_j) ↦ (h_j, h_{j+1})` pushed to `L⁺G_{I_j}(S)` along
`bDivPlusMapOfLE`. The target is `Hck_{G,Div}` at `ξ_{I_j} = ∏_{c i = j} ξᵢ`, i.e. `Hck^{I_j}_G` at
`(ξᵢ)_{i ∈ I_j}`.
See more: fargues-scholze-geometrization, proof of Definition/Proposition VI.9.4, unnumbered.
Catalogue: nt-def-convolution-local-hecke-stack-of-a-chain-of-g-bundles. -/
def convolutionHeckeProj (j : Fin k) : ConvolutionLocalHeckeStack G c ξ ⥤
    LocalHeckeStackDiv G (∏ i ∈ Finset.univ.filter (c · = j), ξ i) where
  obj x := ActionCategory.objEquiv _ _
    ((G.map (CommAlgCat.ofHom (convolutionProjectionMap c ξ j))).hom (x.back j))
  map {x y} m := ⟨((G.map (CommAlgCat.ofHom ((bDivPlusMapOfLE hI[ξ, c, j]).restrictScalars O))).hom
      (m.1 j.castSucc), (G.map (CommAlgCat.ofHom ((bDivPlusMapOfLE hI[ξ, c, j]).restrictScalars
        O))).hom (m.1 j.succ)), by
    have hsq : CommAlgCat.ofHom (IsScalarTower.toAlgHom O (BDivPlus (Ideal.span {∏ i, ξ i}))
        (B⁺[ξ][1/c, j])) ≫ CommAlgCat.ofHom (convolutionProjectionMap c ξ j) =
        CommAlgCat.ofHom ((bDivPlusMapOfLE hI[ξ, c, j]).restrictScalars O) ≫
          ι⁺ O (∏ i ∈ Finset.univ.filter (c · = j), ξ i) := by
      ext z
      change convolutionProjectionMap c ξ j (algebraMap _ _ z) = _
      rw [convolutionProjectionMap, IsLocalization.Away.liftAlgHom_apply,
        IsLocalization.Away.lift_eq]
      rfl
    have hG (z) : (G.map (CommAlgCat.ofHom (convolutionProjectionMap c ξ j))).hom
        ((G.map (CommAlgCat.ofHom (IsScalarTower.toAlgHom O _ _))).hom z) =
        (G.map (ι⁺ O (∏ i ∈ Finset.univ.filter (c · = j), ξ i))).hom
          ((G.map (CommAlgCat.ofHom ((bDivPlusMapOfLE hI[ξ, c, j]).restrictScalars O))).hom z) := by
      rw [← GrpCat.comp_apply, ← G.map_comp, hsq, G.map_comp, GrpCat.comp_apply]
    have hm : (show Fin (k + 1) → G.obj (CommAlgCat.of O (BDivPlus (Ideal.span {∏ i, ξ i})))
      from m.1) • x.back = y.back := m.2
    change _ * _ * _ = (G.map (CommAlgCat.ofHom (convolutionProjectionMap c ξ j))).hom (y.back j)
    rw [← hm]
    change _ = (G.map (CommAlgCat.ofHom (convolutionProjectionMap c ξ j))).hom
      ((G.map (CommAlgCat.ofHom (IsScalarTower.toAlgHom O _ _))).hom (m.1 j.castSucc) * x.back j *
        ((G.map (CommAlgCat.ofHom (IsScalarTower.toAlgHom O _ _))).hom (m.1 j.succ))⁻¹)
    rw [map_mul, map_mul, map_inv, hG, hG]
    rfl⟩
  map_id _ := Subtype.ext (Prod.ext (map_one _) (map_one _))
  map_comp _ _ := Subtype.ext (Prod.ext (map_mul _ _ _) (map_mul _ _ _))

/-- The map `m : Hck^{I;I₁,…,I_k}_G → Hck^I_G` remembering `(E₀, E_k)`, as a map of groupoids: on
objects the composite `g₁ ⋯ g_k` (`convolutionHeckeMul`), on morphisms `(h_j) ↦ (h₀, h_k)`; the
inner re-trivialisations `h₁, …, h_{k-1}` cancel in the composite.
See more: fargues-scholze-geometrization, proof of Definition/Proposition VI.9.4, unnumbered.
Catalogue: nt-def-convolution-local-hecke-stack-of-a-chain-of-g-bundles. -/
def convolutionHeckeMulFunctor : ConvolutionLocalHeckeStack G c ξ ⥤ LocalHeckeStackFin G ξ where
  obj x := ActionCategory.objEquiv _ _ (convolutionHeckeMul G c ξ x.back)
  map {x y} m := ⟨(m.1 0, m.1 (Fin.last k)), by
    have hsq (j : Fin k) : CommAlgCat.ofHom (IsScalarTower.toAlgHom O
        (BDivPlus (Ideal.span {∏ i, ξ i})) (B⁺[ξ][1/c, j])) ≫
        CommAlgCat.ofHom (convolutionLocalizationMap c ξ j) = ι⁺ O (∏ i, ξ i) := by
      ext z
      change convolutionLocalizationMap c ξ j (algebraMap _ _ z) = _
      rw [convolutionLocalizationMap, IsLocalization.Away.liftAlgHom_apply,
        IsLocalization.Away.lift_eq]
      rfl
    have hG (j : Fin k) (z) : (G.map (CommAlgCat.ofHom (convolutionLocalizationMap c ξ j))).hom
        ((G.map (CommAlgCat.ofHom (IsScalarTower.toAlgHom O _ (B⁺[ξ][1/c, j])))).hom z) =
        (G.map (ι⁺ O (∏ i, ξ i))).hom z := by
      rw [← GrpCat.comp_apply, ← G.map_comp, hsq]
    have hconj : ∀ {n : ℕ} (a : Fin (n + 1) → G.obj (CommAlgCat.of O (BDiv (∏ i, ξ i))))
        (b : Fin n → G.obj (CommAlgCat.of O (BDiv (∏ i, ξ i)))),
        (List.ofFn fun j => a j.castSucc * b j * (a j.succ)⁻¹).prod =
          a 0 * (List.ofFn b).prod * (a (Fin.last n))⁻¹ := by
      intro n
      induction n with
      | zero =>
        intro a b
        simp only [List.ofFn_zero, List.prod_nil, mul_one, Fin.last_zero, mul_inv_cancel]
      | succ n ih =>
        intro a b
        rw [List.ofFn_succ', List.ofFn_succ' b, List.concat_eq_append, List.concat_eq_append,
          List.prod_append, List.prod_append, List.prod_singleton, List.prod_singleton]
        simp only [Fin.succ_castSucc, Fin.succ_last]
        rw [ih (fun j => a j.castSucc) (fun j => b j.castSucc)]
        simp only [Fin.castSucc_zero, mul_assoc, inv_mul_cancel_left]
    have hm : (show Fin (k + 1) → G.obj (CommAlgCat.of O (BDivPlus (Ideal.span {∏ i, ξ i})))
      from m.1) • x.back = y.back := m.2
    change _ = convolutionHeckeMul G c ξ y.back
    rw [← hm]
    change _ = (List.ofFn fun j => (G.map (CommAlgCat.ofHom (convolutionLocalizationMap c ξ j))).hom
      ((G.map (CommAlgCat.ofHom (IsScalarTower.toAlgHom O _ _))).hom (m.1 j.castSucc) * x.back j *
        ((G.map (CommAlgCat.ofHom (IsScalarTower.toAlgHom O _ _))).hom (m.1 j.succ))⁻¹)).prod
    simp only [map_mul, map_inv, hG]
    exact (hconj (fun j => (G.map (ι⁺ O (∏ i, ξ i))).hom (m.1 j)) _).symm⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `B_{Div^d}(S) → B_{Div^d}(S')` induced by `f : B⁺_{Div^d}(S) → B⁺_{Div^d}(S')` with
`f(ξ) = ξ'` (for `S'` a point `x` of `S`), as `bdRMap` for `B_dR`.
See more: fargues-scholze-geometrization, §VI.9, unnumbered.
Catalogue: nt-def-even-odd-decomposition-of-the-local-hecke-stack-by-parity-of. -/
def bDivMap {A' : Type u} [CommRing A'] [Algebra O A'] {ξ : A} {ξ' : A'}
    (f : BDivPlus (Ideal.span {ξ}) →ₐ[O] BDivPlus (Ideal.span {ξ'}))
    (hf : f (algebraMap A _ ξ) = algebraMap A' _ ξ') : BDiv ξ →ₐ[O] BDiv ξ' :=
  haveI : IsLocalization.Away (f (algebraMap A _ ξ)) (BDiv ξ') := by
    rw [hf]; infer_instance
  IsLocalization.Away.mapₐ (BDiv ξ) (BDiv ξ') f (algebraMap A _ ξ)

/-- The part of `Hck^I_G`, `I = Fin n`, of parity `p` of `d_{µ•} = ∑ᵢ ⟨2ρ, µᵢ⟩`: the `g ∈ LG(S)`
which at every point `x` of `S` (given by `f x : B⁺_{Div^I}(S) → B⁺_{Div^I}(C(x))`,
`f x (ξᵢ) = ξx x i`) lie in a stratum `L⁺G (µ₁(ξ₁) ⋯ µ_n(ξ_n))⁻¹ L⁺G` with `∑ᵢ ⟨2ρ, µᵢ⟩ ≡ p mod 2`
(`ι µ : 𝔾_m → G` the cocharacter `µ`, `twoRho = ⟨2ρ, ·⟩`); `µ` may vary with `x`, as in
`schubertVariety`. `p = 0`, `p = 1` give `(Hck^I_G)_even`, `(Hck^I_G)_odd`.
See more: fargues-scholze-geometrization, §VI.9, unnumbered.
Catalogue: nt-def-even-odd-decomposition-of-the-local-hecke-stack-by-parity-of. -/
def heckeParityLocus {Λ : Type*} [AddCommGroup Λ] (ι : Λ → (𝔾ₘ[O] ⟶ G)) (twoRho : Λ →+ ℤ)
    {n : ℕ} (ξ : Fin n → A) {X : Type*} {Ax : X → Type u} [∀ x, CommRing (Ax x)]
    [∀ x, Algebra O (Ax x)] {ξx : ∀ x, Fin n → Ax x}
    (f : ∀ x, BDivPlus (Ideal.span {∏ i, ξ i}) →ₐ[O] BDivPlus (Ideal.span {∏ i, ξx x i}))
    (hf : ∀ x i, f x (algebraMap A _ (ξ i)) = algebraMap (Ax x) _ (ξx x i)) (p : ZMod 2) :
    Set (G.obj (CommAlgCat.of O (BDiv (∏ i, ξ i)))) :=
  {g | ∀ x, ∃ μ : Fin n → Λ, ∑ i, (twoRho (μ i) : ZMod 2) = p ∧
    ∃ h₁ h₂ : G.obj (CommAlgCat.of O (BDivPlus (Ideal.span {∏ i, ξx x i}))),
      (G.map (CommAlgCat.ofHom (bDivMap (f x) (by simp only [map_prod, hf])))).hom g =
        (G.map (ι⁺ O (∏ i, ξx x i))).hom h₁ * (List.ofFn fun i =>
          ((ι (μ i)).app (CommAlgCat.of O (BDiv (∏ i, ξx x i)))).hom
            (isUnit_of_dvd_unit (map_dvd (algebraMap _ (BDiv (∏ i, ξx x i)))
              (map_dvd (algebraMap (Ax x) (BDivPlus (Ideal.span {∏ i, ξx x i})))
                (Finset.dvd_prod_of_mem (ξx x) (Finset.mem_univ i))))
              (IsLocalization.Away.algebraMap_isUnit _)).unit).prod⁻¹ *
          (G.map (ι⁺ O (∏ i, ξx x i))).hom h₂}

/-- The Koszul sign of the fusion product: `-1` exactly when two sheaves on the odd part are
commuted in an exterior product.
See more: fargues-scholze-geometrization, §VI.9, unnumbered.
Catalogue: nt-def-even-odd-decomposition-of-the-local-hecke-stack-by-parity-of. -/
def koszulSign (a b : ZMod 2) : ℤˣ := (-1) ^ (a.val * b.val)

variable {M : Type*} [CommGroup M]

/-- `x ↦ λ([x])`: the Teichmüller map `[·] : 𝔾_m(S) = M → L⁺_{Div^d} 𝔾_m(S)` (given by
`τ : M →* A`, e.g. `WittVector.teichmuller` on `Rˣ`) followed by `L⁺ λ` for `λ : 𝔾_m → G`.
See more: fargues-scholze-geometrization, p. 201, prose.
Catalogue: nt-con-gm-action-on-the-affine-grassmannian-via-the-teichm-ller-lif. -/
def teichmullerCocharacter (lam : 𝔾ₘ[O] ⟶ G) (τ : M →* A) (ξ : A) :
    M →* G.obj (CommAlgCat.of O (BDivPlus (Ideal.span {ξ}))) :=
  (lam.app (CommAlgCat.of O (BDivPlus (Ideal.span {ξ})))).hom.comp
    ((Units.map (algebraMap A (BDivPlus (Ideal.span {ξ}))).toMonoidHom).comp τ.toHomUnits)

/-- The `𝔾_m`-action `x • [g] = [λ([x]) g]` on `Gr_{G,Div^d_Y}` through the `L⁺G`-action.
See more: fargues-scholze-geometrization, p. 201, prose.
Catalogue: nt-con-gm-action-on-the-affine-grassmannian-via-the-teichm-ller-lif. -/
abbrev teichmullerAction (lam : 𝔾ₘ[O] ⟶ G) (τ : M →* A) (ξ : A) :
    MulAction M (BeilinsonDrinfeldGrassmannianDiv G ξ) :=
  MulAction.compHom _ ((G.map (ι⁺ O ξ)).hom.comp (teichmullerCocharacter G lam τ ξ))

end AlgebraicGroup

namespace CategoryTheory.PresheafOfGroups

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (𝒢 : Cᵒᵖ ⥤ GrpCat.{w}) (U : C)

/-- A point of `Gr_{G,Div^d}` (Definition VI.1.8): a `G`-bundle on `Spec B⁺_{Div^d}(S)` (a
`𝒢 = G(𝒪)`-torsor `Q` on its site) with a trivialisation (section) over `U = Spec B_{Div^d}(S)`.
See more: fargues-scholze-geometrization, Definition VI.1.8.
Catalogue: nt-def-beilinson-drinfeld-grassmannian-3. -/
structure TrivializedTorsor where
  /-- The bundle `E`. -/
  torsor : SheafTorsor J 𝒢
  /-- The trivialisation of `E` over `B`. -/
  trivialization : torsor.obj.obj (op U)

/-- A point of `Hck_{G,Div^d}` (Definition VI.1.6): `G`-bundles (`𝒢`-torsors) `E₁`, `E₂` on
`Spec B⁺_{Div^d}(S)` with `E₁ ≅ E₂` over `U = Spec B_{Div^d}(S)` (natural, `𝒢`-equivariant).
See more: fargues-scholze-geometrization, Definition VI.1.6.
Catalogue: nt-def-local-hecke-stack-3. -/
structure TorsorModification where
  /-- The bundle `E₁`. -/
  source : SheafTorsor J 𝒢
  /-- The bundle `E₂`. -/
  target : SheafTorsor J 𝒢
  /-- The isomorphism `E₁ ≅ E₂` over `U`. -/
  iso : (Over.forget U).op ⋙ source.obj ≅ (Over.forget U).op ⋙ target.obj
  iso_smul (V : Over U) (g : 𝒢.obj (op V.left)) (q : source.obj.obj (op V.left)) :
    iso.hom.app (op V) (g • q) = g • show target.obj.obj (op V.left) from iso.hom.app (op V) q

variable {J 𝒢}

/-- An isomorphism of `𝒢`-torsors `E ≅ E'` (of `G`-bundles): a natural isomorphism of the
underlying sheaves commuting with the `𝒢`-actions. The morphisms of the groupoids
`TrivializedTorsor` and `TorsorModification` are built from these.
See more: fargues-scholze-geometrization, Definition VI.1.8.
Catalogue: nt-def-beilinson-drinfeld-grassmannian-3. -/
@[ext]
structure SheafTorsor.Iso (E E' : SheafTorsor J 𝒢) where
  /-- The isomorphism of the underlying sheaves. -/
  iso : E.obj ≅ E'.obj
  hom_smul (V : Cᵒᵖ) (g : 𝒢.obj V) (q : E.obj.obj V) :
    iso.hom.app V (g • q) = g • iso.hom.app V q

/-- The identity isomorphism of a `𝒢`-torsor.
See more: fargues-scholze-geometrization, Definition VI.1.8.
Catalogue: nt-def-beilinson-drinfeld-grassmannian-3. -/
def SheafTorsor.Iso.refl (E : SheafTorsor J 𝒢) : SheafTorsor.Iso E E :=
  ⟨CategoryTheory.Iso.refl _, fun _ _ _ => rfl⟩

/-- The composite of two isomorphisms of `𝒢`-torsors.
See more: fargues-scholze-geometrization, Definition VI.1.8.
Catalogue: nt-def-beilinson-drinfeld-grassmannian-3. -/
def SheafTorsor.Iso.trans {E E' E'' : SheafTorsor J 𝒢} (e : SheafTorsor.Iso E E')
    (e' : SheafTorsor.Iso E' E'') : SheafTorsor.Iso E E'' :=
  ⟨e.iso ≪≫ e'.iso, fun V g q => by
    change e'.iso.hom.app V (e.iso.hom.app V (g • q)) = g • e'.iso.hom.app V (e.iso.hom.app V q)
    rw [e.hom_smul, e'.hom_smul]⟩

/-- The inverse of an isomorphism of `𝒢`-torsors.
See more: fargues-scholze-geometrization, Definition VI.1.8.
Catalogue: nt-def-beilinson-drinfeld-grassmannian-3. -/
def SheafTorsor.Iso.symm {E E' : SheafTorsor J 𝒢} (e : SheafTorsor.Iso E E') :
    SheafTorsor.Iso E' E :=
  ⟨e.iso.symm, fun V g q => by
    change e.iso.inv.app V (g • q) = g • e.iso.inv.app V q
    have h := e.hom_smul V g (e.iso.inv.app V q)
    rw [CategoryTheory.Iso.inv_hom_id_app_apply] at h
    rw [← h, CategoryTheory.Iso.hom_inv_id_app_apply]⟩

variable {U}

/-- Definition VI.1.8 as a groupoid: a morphism `(E, t) ⟶ (E', t')` of points of `Gr_{G,Div^d}` is
an isomorphism of torsors `E ≅ E'` sending `t` to `t'` over `U`.
See more: fargues-scholze-geometrization, Definition VI.1.8.
Catalogue: nt-def-beilinson-drinfeld-grassmannian-3. -/
instance TrivializedTorsor.instGroupoid : Groupoid (TrivializedTorsor J 𝒢 U) where
  Hom P P' := {e : SheafTorsor.Iso P.torsor P'.torsor //
    e.iso.hom.app (op U) P.trivialization = P'.trivialization}
  id P := ⟨SheafTorsor.Iso.refl _, rfl⟩
  comp e e' := ⟨e.1.trans e'.1, by
    change e'.1.iso.hom.app _ (e.1.iso.hom.app _ _) = _
    rw [e.2, e'.2]⟩
  inv e := ⟨e.1.symm, (congrArg (fun t => e.1.iso.inv.app (op U) t) e.2).symm.trans
    (CategoryTheory.Iso.hom_inv_id_app_apply _ _ _)⟩
  id_comp _ := Subtype.ext (SheafTorsor.Iso.ext (CategoryTheory.Iso.refl_trans _))
  comp_id _ := Subtype.ext (SheafTorsor.Iso.ext (CategoryTheory.Iso.trans_refl _))
  assoc _ _ _ := Subtype.ext (SheafTorsor.Iso.ext (CategoryTheory.Iso.trans_assoc _ _ _))
  inv_comp e := Subtype.ext (SheafTorsor.Iso.ext (CategoryTheory.Iso.symm_self_id e.1.iso))
  comp_inv e := Subtype.ext (SheafTorsor.Iso.ext (CategoryTheory.Iso.self_symm_id e.1.iso))

/-- Definition VI.1.6 as a groupoid: a morphism `(E₁, E₂, φ) ⟶ (E₁', E₂', φ')` of points of
`Hck_{G,Div^d}` is a pair of torsor isomorphisms `α₁ : E₁ ≅ E₁'`, `α₂ : E₂ ≅ E₂'` with
`φ' ∘ α₁ = α₂ ∘ φ` over `U`.
See more: fargues-scholze-geometrization, Definition VI.1.6.
Catalogue: nt-def-local-hecke-stack-3. -/
instance TorsorModification.instGroupoid : Groupoid (TorsorModification J 𝒢 U) where
  Hom P P' := {e : SheafTorsor.Iso P.source P'.source × SheafTorsor.Iso P.target P'.target //
    ∀ (V : Over U) (q : P.source.obj.obj (op V.left)),
      P'.iso.hom.app (op V) (e.1.iso.hom.app (op V.left) q) =
        e.2.iso.hom.app (op V.left) (P.iso.hom.app (op V) q)}
  id P := ⟨(SheafTorsor.Iso.refl _, SheafTorsor.Iso.refl _), fun _ _ => rfl⟩
  comp e e' := ⟨(e.1.1.trans e'.1.1, e.1.2.trans e'.1.2), fun V q =>
    (e'.2 V _).trans (congrArg (fun t => e'.1.2.iso.hom.app (op V.left) t) (e.2 V q))⟩
  inv e := ⟨(e.1.1.symm, e.1.2.symm), fun V q => by
    have h := e.2 V (e.1.1.iso.inv.app _ q)
    rw [CategoryTheory.Iso.inv_hom_id_app_apply] at h
    exact (CategoryTheory.Iso.hom_inv_id_app_apply e.1.2.iso (op V.left) _).symm.trans
      (congrArg (fun t => e.1.2.iso.inv.app (op V.left) t) h.symm)⟩
  id_comp _ := Subtype.ext (Prod.ext (SheafTorsor.Iso.ext (CategoryTheory.Iso.refl_trans _))
    (SheafTorsor.Iso.ext (CategoryTheory.Iso.refl_trans _)))
  comp_id _ := Subtype.ext (Prod.ext (SheafTorsor.Iso.ext (CategoryTheory.Iso.trans_refl _))
    (SheafTorsor.Iso.ext (CategoryTheory.Iso.trans_refl _)))
  assoc _ _ _ := Subtype.ext (Prod.ext (SheafTorsor.Iso.ext (CategoryTheory.Iso.trans_assoc _ _ _))
    (SheafTorsor.Iso.ext (CategoryTheory.Iso.trans_assoc _ _ _)))
  inv_comp e := Subtype.ext (Prod.ext (SheafTorsor.Iso.ext (CategoryTheory.Iso.symm_self_id _))
    (SheafTorsor.Iso.ext (CategoryTheory.Iso.symm_self_id _)))
  comp_inv e := Subtype.ext (Prod.ext (SheafTorsor.Iso.ext (CategoryTheory.Iso.self_symm_id _))
    (SheafTorsor.Iso.ext (CategoryTheory.Iso.self_symm_id _)))

end CategoryTheory.PresheafOfGroups
