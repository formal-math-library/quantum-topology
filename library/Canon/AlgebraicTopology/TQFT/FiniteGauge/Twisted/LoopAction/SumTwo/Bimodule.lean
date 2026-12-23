import Canon.AlgebraicTopology.TQFT.FiniteGauge.Twisted.LoopAction.Balanced

noncomputable section

namespace HomotopyGaugeTheory

open TensorProduct

variable {C X Y : Type*} [TopologicalSpace C] [TopologicalSpace X] [TopologicalSpace Y]

section Actions

variable (K : Type*) [CommRing K]

/-- The left action on the balanced product is additive in the acting element.

See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem balancedLeft_add (c : C(C, X × Y)) (p : X × Y) (x : C) (γ : Path (c x) p)
    (a b : MonoidAlgebra K (FundamentalGroup X p.1)) :
    balancedLeft K c p x γ (a + b) = balancedLeft K c p x γ a + balancedLeft K c p x γ b :=
  Submodule.linearMap_qext _ (TensorProduct.ext' fun u v => by
    change balancedMk K c p x γ ((a + b) * u) v =
      balancedMk K c p x γ (a * u) v + balancedMk K c p x γ (b * u) v
    rw [add_mul, map_add, LinearMap.add_apply])

/-- The left action on the balanced product is `K`-linear in the acting element.

See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem balancedLeft_smul (c : C(C, X × Y)) (p : X × Y) (x : C) (γ : Path (c x) p) (s : K)
    (a : MonoidAlgebra K (FundamentalGroup X p.1)) :
    balancedLeft K c p x γ (s • a) = s • balancedLeft K c p x γ a :=
  Submodule.linearMap_qext _ (TensorProduct.ext' fun u v => by
    change balancedMk K c p x γ ((s • a) * u) v = s • balancedMk K c p x γ (a * u) v
    rw [smul_mul_assoc, map_smul, LinearMap.smul_apply])

/-- The unit of `K[π₁ X]` acts on the balanced product as the identity.

See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem balancedLeft_one (c : C(C, X × Y)) (p : X × Y) (x : C) (γ : Path (c x) p) :
    balancedLeft K c p x γ 1 = 1 :=
  Submodule.linearMap_qext _ (TensorProduct.ext' fun u v => by
    change balancedMk K c p x γ (1 * u) v = balancedMk K c p x γ u v
    rw [one_mul])

/-- The left action on the balanced product is multiplicative: `(a b) · w = a · (b · w)`.

See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem balancedLeft_mul (c : C(C, X × Y)) (p : X × Y) (x : C) (γ : Path (c x) p)
    (a b : MonoidAlgebra K (FundamentalGroup X p.1)) :
    balancedLeft K c p x γ (a * b) = balancedLeft K c p x γ a * balancedLeft K c p x γ b :=
  Submodule.linearMap_qext _ (TensorProduct.ext' fun u v => by
    change balancedMk K c p x γ ((a * b) * u) v = balancedMk K c p x γ (a * (b * u)) v
    rw [mul_assoc])

/-- The right action on the balanced product is additive in the acting element.

See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem balancedRight_add (c : C(C, X × Y)) (p : X × Y) (x : C) (γ : Path (c x) p)
    (a b : MonoidAlgebra K (FundamentalGroup Y p.2)) :
    balancedRight K c p x γ (a + b) = balancedRight K c p x γ a + balancedRight K c p x γ b :=
  Submodule.linearMap_qext _ (TensorProduct.ext' fun u v => by
    change balancedMk K c p x γ u (v * (a + b)) =
      balancedMk K c p x γ u (v * a) + balancedMk K c p x γ u (v * b)
    rw [mul_add, map_add])

/-- The right action on the balanced product is `K`-linear in the acting element.

See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem balancedRight_smul (c : C(C, X × Y)) (p : X × Y) (x : C) (γ : Path (c x) p) (s : K)
    (a : MonoidAlgebra K (FundamentalGroup Y p.2)) :
    balancedRight K c p x γ (s • a) = s • balancedRight K c p x γ a :=
  Submodule.linearMap_qext _ (TensorProduct.ext' fun u v => by
    change balancedMk K c p x γ u (v * (s • a)) = s • balancedMk K c p x γ u (v * a)
    rw [mul_smul_comm, map_smul])

/-- The unit of `K[π₁ Y]` acts on the balanced product as the identity.

See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem balancedRight_one (c : C(C, X × Y)) (p : X × Y) (x : C) (γ : Path (c x) p) :
    balancedRight K c p x γ 1 = 1 :=
  Submodule.linearMap_qext _ (TensorProduct.ext' fun u v => by
    change balancedMk K c p x γ u (v * 1) = balancedMk K c p x γ u v
    rw [mul_one])

/-- The right action on the balanced product reverses products: `w · (b b') = (w · b) · b'`.

See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem balancedRight_mul (c : C(C, X × Y)) (p : X × Y) (x : C) (γ : Path (c x) p)
    (b b' : MonoidAlgebra K (FundamentalGroup Y p.2)) :
    balancedRight K c p x γ (b * b') = balancedRight K c p x γ b' * balancedRight K c p x γ b :=
  Submodule.linearMap_qext _ (TensorProduct.ext' fun u v => by
    change balancedMk K c p x γ u (v * (b * b')) = balancedMk K c p x γ u ((v * b) * b')
    rw [mul_assoc])

/-- The left action of `R_1(X) = K[π₁ X]` on the balanced product `K[π₁ X] ⊗_{K[π₁ C]} K[π₁ Y]`, as
a map of `K`-algebras into its `K`-linear endomorphisms: `a' ↦ (a ⊗ b ↦ a'a ⊗ b)`.

See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
def balancedLeftAlgHom (c : C(C, X × Y)) (p : X × Y) (x : C) (γ : Path (c x) p) :
    MonoidAlgebra K (FundamentalGroup X p.1) →ₐ[K] Module.End K (BalancedTensor K c p x γ) :=
  AlgHom.ofLinearMap
    { toFun := balancedLeft K c p x γ
      map_add' := balancedLeft_add K c p x γ
      map_smul' := balancedLeft_smul K c p x γ }
    (balancedLeft_one K c p x γ) (balancedLeft_mul K c p x γ)

/-- The right action of `R_1(Y) = K[π₁ Y]` on the balanced product, as a map of `K`-algebras out
of the opposite ring into its `K`-linear endomorphisms: `op b' ↦ (a ⊗ b ↦ a ⊗ bb')`.

See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
def balancedRightAlgHom (c : C(C, X × Y)) (p : X × Y) (x : C) (γ : Path (c x) p) :
    (MonoidAlgebra K (FundamentalGroup Y p.2))ᵐᵒᵖ →ₐ[K]
      Module.End K (BalancedTensor K c p x γ) :=
  AlgHom.ofLinearMap
    { toFun := fun b => balancedRight K c p x γ b.unop
      map_add' := fun b b' => balancedRight_add K c p x γ b.unop b'.unop
      map_smul' := fun s b => balancedRight_smul K c p x γ s b.unop }
    (balancedRight_one K c p x γ) (fun b b' => balancedRight_mul K c p x γ b'.unop b.unop)

end Actions

section Row

variable (K : Type*) [CommRing K]

/-- `Sum_2(C)`: to a correspondence `c : C → X × Y` of path-connected spaces FHLT assign the
`(R_1(X), R_1(Y))`-bimodule `Sum_2(C) := R_1(X) ⊗_{R_1(C)} R_1(Y) = R_0(F)`, `F` the homotopy fibre
of `c`. Here it is the balanced product `K[π₁(X, px)] ⊗_{K[π₁(C, x)]} K[π₁(Y, py)]`, read at a
point `(px, py)` of `X × Y` and a point `(γ, x, *)` of the fibre over it; its bimodule structure is
the pair of instances below.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
def SumTwo [PathConnectedSpace C] [PathConnectedSpace X] [PathConnectedSpace Y]
    (c : C(C, X × Y)) (px : X) (py : Y) (x : C) (γ : Path (c x) (px, py)) : Type _ :=
  BalancedTensor K c (px, py) x γ

namespace SumTwo

variable [PathConnectedSpace C] [PathConnectedSpace X] [PathConnectedSpace Y]
  (c : C(C, X × Y)) (px : X) (py : Y) (x : C) (γ : Path (c x) (px, py))

/-- The additive group of `Sum_2(C)`, that of the balanced product.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
instance instAddCommGroup : AddCommGroup (SumTwo K c px py x γ) :=
  inferInstanceAs (AddCommGroup (BalancedTensor K c (px, py) x γ))

/-- The `K`-module structure of `Sum_2(C)`, that of the balanced product. At `n = 2` the printed
`(n-2)`-algebra is a 0-algebra, which FHLT take to be the underlying vector space.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33; §8.2, pdf p. 31.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
instance instModule : Module K (SumTwo K c px py x γ) :=
  inferInstanceAs (Module K (BalancedTensor K c (px, py) x γ))

/-- The left `R_1(X)`-module structure of `Sum_2(C)`: `a' • (a ⊗ b) = a'a ⊗ b`.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
instance instModuleLeft :
    Module (MonoidAlgebra K (FundamentalGroup X px)) (SumTwo K c px py x γ) :=
  Module.compHom (BalancedTensor K c (px, py) x γ)
    (balancedLeftAlgHom K c (px, py) x γ).toRingHom

/-- The right `R_1(Y)`-module structure of `Sum_2(C)`, as a left module over the opposite ring:
`op b' • (a ⊗ b) = a ⊗ bb'`.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
instance instModuleRight :
    Module (MonoidAlgebra K (FundamentalGroup Y py))ᵐᵒᵖ (SumTwo K c px py x γ) :=
  Module.compHom (BalancedTensor K c (px, py) x γ)
    (balancedRightAlgHom K c (px, py) x γ).toRingHom

/-- The left and right actions on `Sum_2(C)` commute: it is an `(R_1(X), R_1(Y))`-bimodule.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
instance instSMulCommClass : SMulCommClass (MonoidAlgebra K (FundamentalGroup X px))
    (MonoidAlgebra K (FundamentalGroup Y py))ᵐᵒᵖ (SumTwo K c px py x γ) where
  smul_comm r s v :=
    LinearMap.congr_fun (balancedLeft_comp_balancedRight K c (px, py) x γ r s.unop) v

/-- The left action on `Sum_2(C)` is `K`-bilinear: `(k • r) • v = k • (r • v)`.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
instance instIsScalarTowerLeft :
    IsScalarTower K (MonoidAlgebra K (FundamentalGroup X px)) (SumTwo K c px py x γ) where
  smul_assoc k r v := by
    change balancedLeft K c (px, py) x γ (k • r) v = k • balancedLeft K c (px, py) x γ r v
    rw [balancedLeft_smul]
    rfl

/-- The right action on `Sum_2(C)` is `K`-bilinear: `(k • s) • v = k • (s • v)`.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
instance instIsScalarTowerRight :
    IsScalarTower K (MonoidAlgebra K (FundamentalGroup Y py))ᵐᵒᵖ (SumTwo K c px py x γ) where
  smul_assoc k s v := by
    change balancedRight K c (px, py) x γ (k • s.unop) v =
      k • balancedRight K c (px, py) x γ s.unop v
    rw [balancedRight_smul]
    rfl

/-- The class `a ⊗ b` in `Sum_2(C)`, bilinear in `a ∈ R_1(X)` and `b ∈ R_1(Y)`.

See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
def tmul : MonoidAlgebra K (FundamentalGroup X px) →ₗ[K]
    MonoidAlgebra K (FundamentalGroup Y py) →ₗ[K] SumTwo K c px py x γ :=
  balancedMk K c (px, py) x γ

/-- The left action on a class: `a' • (a ⊗ b) = a'a ⊗ b`.

See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem smul_tmul (a' a : MonoidAlgebra K (FundamentalGroup X px))
    (b : MonoidAlgebra K (FundamentalGroup Y py)) :
    a' • tmul K c px py x γ a b = tmul K c px py x γ (a' * a) b :=
  rfl

/-- The right action on a class: `op b' • (a ⊗ b) = a ⊗ bb'`.

See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem op_smul_tmul (a : MonoidAlgebra K (FundamentalGroup X px))
    (b b' : MonoidAlgebra K (FundamentalGroup Y py)) :
    MulOpposite.op b' • tmul K c px py x γ a b = tmul K c px py x γ a (b * b') :=
  rfl

/-- The balancing over `R_1(C) = K[π₁(C, x)]`: `(a · r) ⊗ b = a ⊗ (r · b)`, `r` acting on
`K[π₁ X]` through `apexLeft` and on `K[π₁ Y]` through `apexRight`.

See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem tmul_balanced (a : MonoidAlgebra K (FundamentalGroup X px))
    (r : MonoidAlgebra K (FundamentalGroup C x)) (b : MonoidAlgebra K (FundamentalGroup Y py)) :
    tmul K c px py x γ (a * MonoidAlgebra.mapDomainAlgHom K K (apexLeft c (px, py) x γ) r) b =
      tmul K c px py x γ a (MonoidAlgebra.mapDomainAlgHom K K (apexRight c (px, py) x γ) r * b) :=
  balancedMk_balanced K c (px, py) x γ a r b

/-- The printed `Sum_2(C) = R_0(F)`, with `R_0(F) = K[π₀ F]`, the finitely supported functions on
`π₀ F` (FHLT's underlying vector space of `R_m`, ⸤finitely supported⸥): the class of `a ⊗ b` (loop
classes) goes to the basis element of the component `(a, b⁻¹) · (γ, x, *)` of the homotopy fibre.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33; §8.2, pdf p. 31.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
def componentsEquiv :
    SumTwo K c px py x γ ≃ₗ[K] MonoidAlgebra K (ZerothHomotopy (hofib c (px, py))) :=
  balancedComponentsEquiv K c (px, py) x γ

/-- `componentsEquiv` on the class of `a ⊗ b` (loop classes): the component `(a, b⁻¹) · (γ, x, *)`.

See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem componentsEquiv_tmul (a : FundamentalGroup X px) (b : FundamentalGroup Y py) :
    componentsEquiv K c px py x γ
        (tmul K c px py x γ (MonoidAlgebra.single a 1) (MonoidAlgebra.single b 1)) =
      MonoidAlgebra.single ((hofibComponentAction c (px, py)).smul
        ((fundamentalGroupProdEquiv (px, py)).symm (a, b⁻¹)) ⟦hofibMk c (px, py) x γ⟧) 1 :=
  balancedComponentsEquiv_mk K c (px, py) x γ a b

/-- The geometric `ΩX` action on `F` induces the left `R_1(X)`-module structure: `componentsEquiv`
carries `r • v` to `hofibFinsuppLeft r` (a loop `ℓ` acting as `(ℓ, 1)` on `π₀ F`), for every
`r ∈ K[π₁ X]`.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem componentsEquiv_smul (r : MonoidAlgebra K (FundamentalGroup X px))
    (v : SumTwo K c px py x γ) :
    componentsEquiv K c px py x γ (r • v) =
      hofibFinsuppLeft K c (px, py) r (componentsEquiv K c px py x γ v) := by
  induction r using MonoidAlgebra.induction_on with
  | of g => exact balancedComponentsEquiv_left K c (px, py) x γ g v
  | add r r' hr hr' => rw [add_smul, map_add, hr, hr', map_add, LinearMap.add_apply]
  | smul s r hr => rw [smul_assoc, map_smul, hr, map_smul, LinearMap.smul_apply]

/-- The geometric `ΩY` action on `F` induces the right `R_1(Y)`-module structure:
`componentsEquiv` carries `op s • v` to `hofibFinsuppRight s` (a loop `m` acting as `(1, m)⁻¹` on
`π₀ F`), for every `s ∈ K[π₁ Y]`.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem componentsEquiv_op_smul (s : MonoidAlgebra K (FundamentalGroup Y py))
    (v : SumTwo K c px py x γ) :
    componentsEquiv K c px py x γ (MulOpposite.op s • v) =
      (hofibFinsuppRight K c (px, py) s).unop (componentsEquiv K c px py x γ v) := by
  induction s using MonoidAlgebra.induction_on with
  | of m => exact balancedComponentsEquiv_right K c (px, py) x γ m v
  | add s s' hs hs' =>
    rw [MulOpposite.op_add, add_smul, map_add, hs, hs', map_add, MulOpposite.unop_add,
      LinearMap.add_apply]
  | smul k s hs =>
    rw [MulOpposite.op_smul, smul_assoc, map_smul, hs, map_smul, MulOpposite.unop_smul,
      LinearMap.smul_apply]

/-- `Sum_2(C)` does not depend on the point `(γ, x, *)` of the fibre at which it is read: for two
such points over the same `(px, py)`, the `K`-linear isomorphism through `R_0(F) = K[π₀ F]`. It
commutes with both actions (`changeEquiv_smul`, `changeEquiv_op_smul`), so it is an isomorphism
of `(R_1(X), R_1(Y))`-bimodules.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
def changeEquiv (x' : C) (γ' : Path (c x') (px, py)) :
    SumTwo K c px py x γ ≃ₗ[K] SumTwo K c px py x' γ' :=
  (componentsEquiv K c px py x γ).trans (componentsEquiv K c px py x' γ').symm

/-- The change of the point of the fibre commutes with the left `R_1(X)`-action.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem changeEquiv_smul (x' : C) (γ' : Path (c x') (px, py))
    (r : MonoidAlgebra K (FundamentalGroup X px)) (v : SumTwo K c px py x γ) :
    changeEquiv K c px py x γ x' γ' (r • v) = r • changeEquiv K c px py x γ x' γ' v := by
  apply (componentsEquiv K c px py x' γ').injective
  simp only [changeEquiv, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
    componentsEquiv_smul]

/-- The change of the point of the fibre commutes with the right `R_1(Y)`-action.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem changeEquiv_op_smul (x' : C) (γ' : Path (c x') (px, py))
    (s : MonoidAlgebra K (FundamentalGroup Y py)) (v : SumTwo K c px py x γ) :
    changeEquiv K c px py x γ x' γ' (MulOpposite.op s • v) =
      MulOpposite.op s • changeEquiv K c px py x γ x' γ' v := by
  apply (componentsEquiv K c px py x' γ').injective
  simp only [changeEquiv, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
    componentsEquiv_op_smul]

end SumTwo

end Row

end HomotopyGaugeTheory
