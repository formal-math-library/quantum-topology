import Canon.LinearAlgebra.ExteriorPower.DetLine
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.CategoryTheory.Groupoid
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.LinearAlgebra.RootSystem.Defs
import Mathlib.LinearAlgebra.SesquilinearForm.Basic

noncomputable section

open CategoryTheory

namespace AlgebraicGeometry.BeilinsonDrinfeldGrassmannian

/-- A line bundle on `Gr_{X^I}` (`I = {1}, {1, 2}`) with the isomorphisms of Proposition 3.1.16:
`L_X` (an object of the category `C₁` of line bundles on `Gr_X`), `L_{X²}` (on `Gr_{X²}`, in `C₂`),
`Δ^* L_{X²} ≅ L_X` and `L_{X²}|_{X²-Δ} ≅ c^*(L_X ⊠ L_X)|_{X²-Δ}` in the category `C₂'` of line
bundles on `Gr_{X²}|_{X²-Δ}`. The functors `diag = Δ^*`, `restr = j^*` and
`boxSq : L ↦ c^*(L ⊠ L)|_{X²-Δ}` are inputs: Mathlib has no line bundles on ind-schemes.
See more: zhu-intro-affine-grassmannians, §3.1, p. 41, prose.
Catalogue: rt-con-line-bundles-gr-g-x-i-representation-via-pullback-determinan. -/
structure FactorizationLineBundle {C₁ C₂ C₂' : Type*} [Category C₁] [Category C₂] [Category C₂']
    (diag : C₂ ⥤ C₁) (restr : C₂ ⥤ C₂') (boxSq : C₁ ⥤ C₂') where
  /-- The line bundle `L_X` on `Gr_X`. -/
  lineX : C₁
  /-- The line bundle `L_{X²}` on `Gr_{X²}`. -/
  lineXX : C₂
  /-- The isomorphism `Δ^* L_{X²} ≅ L_X`. -/
  diagIso : diag.obj lineXX ≅ lineX
  /-- The factorization isomorphism `L_{X²}|_{X²-Δ} ≅ c^*(L_X ⊠ L_X)|_{X²-Δ}`. -/
  offDiagIso : restr.obj lineXX ≅ boxSq.obj lineX

namespace FactorizationLineBundle

variable {D₁ D₂ D₂' C₁ C₂ C₂' : Type*} [Category D₁] [Category D₂] [Category D₂'] [Category C₁]
  [Category C₂] [Category C₂'] {diagD : D₂ ⥤ D₁} {restrD : D₂ ⥤ D₂'} {boxSqD : D₁ ⥤ D₂'}
  {diagC : C₂ ⥤ C₁} {restrC : C₂ ⥤ C₂'} {boxSqC : C₁ ⥤ C₂'}

variable (diagD restrD boxSqD diagC restrC boxSqC) in
/-- The pullback `f_ρ^*` along `f_ρ : Gr_{G,X^I} → Gr_{GL_n,X^I}` on line bundles (`D` for
`GL_n`, `C` for `G`), at `I = {1}`, `{1, 2}` and on `X² - Δ`, with its compatibilities with `Δ^*`,
`j^*` and `L ↦ c^*(L ⊠ L)` (`f_ρ` commutes with `Δ`, `j` and `c`).
See more: zhu-intro-affine-grassmannians, §3.1, p. 41, prose.
Catalogue: rt-con-line-bundles-gr-g-x-i-representation-via-pullback-determinan. -/
structure PullbackData where
  /-- `f_ρ^*` on line bundles on `Gr_X`. -/
  f₁ : D₁ ⥤ C₁
  /-- `f_ρ^*` on line bundles on `Gr_{X²}`. -/
  f₂ : D₂ ⥤ C₂
  /-- `f_ρ^*` on line bundles on `Gr_{X²}|_{X²-Δ}`. -/
  f₂' : D₂' ⥤ C₂'
  /-- `Δ^* f_ρ^* ≅ f_ρ^* Δ^*`. -/
  diagComm : diagD ⋙ f₁ ≅ f₂ ⋙ diagC
  /-- `j^* f_ρ^* ≅ f_ρ^* j^*`. -/
  restrComm : restrD ⋙ f₂' ≅ f₂ ⋙ restrC
  /-- `f_ρ^* c^*(L ⊠ L) ≅ c^*(f_ρ^* L ⊠ f_ρ^* L)`. -/
  boxSqComm : boxSqD ⋙ f₂' ≅ f₁ ⋙ boxSqC

/-- The line bundles `f_ρ^* L_{det,X}`, `f_ρ^* L_{det,X²}` on `Gr_{G,X^I}` with the isomorphisms
of Proposition 3.1.16 pulled back from those of `L_{det,X^I}` (Proposition 3.1.17):
`Δ^* f^* L ≅ f^* Δ^* L ≅ f^* L_X` and
`j^* f^* L ≅ f^* j^* L ≅ f^* c^*(L_X ⊠ L_X) ≅ c^*(f^* L_X ⊠ f^* L_X)`.
See more: zhu-intro-affine-grassmannians, §3.1, p. 41, prose.
Catalogue: rt-con-line-bundles-gr-g-x-i-representation-via-pullback-determinan. -/
def pullback (φ : PullbackData diagD restrD boxSqD diagC restrC boxSqC)
    (L : FactorizationLineBundle diagD restrD boxSqD) :
    FactorizationLineBundle diagC restrC boxSqC where
  lineX := φ.f₁.obj L.lineX
  lineXX := φ.f₂.obj L.lineXX
  diagIso := (φ.diagComm.app L.lineXX).symm ≪≫ φ.f₁.mapIso L.diagIso
  offDiagIso :=
    (φ.restrComm.app L.lineXX).symm ≪≫ φ.f₂'.mapIso L.offDiagIso ≪≫ φ.boxSqComm.app L.lineX

variable (diagC restrC boxSqC) in
/-- The identity pullback data (`f = id`, for `ρ = id` on `G`): identity functors, with the
unitors as compatibilities.
See more: zhu-intro-affine-grassmannians, §3.1, p. 41, prose.
Catalogue: rt-con-line-bundles-gr-g-x-i-representation-via-pullback-determinan. -/
def PullbackData.id : PullbackData diagC restrC boxSqC diagC restrC boxSqC where
  f₁ := 𝟭 C₁
  f₂ := 𝟭 C₂
  f₂' := 𝟭 C₂'
  diagComm := diagC.rightUnitor ≪≫ diagC.leftUnitor.symm
  restrComm := restrC.rightUnitor ≪≫ restrC.leftUnitor.symm
  boxSqComm := boxSqC.rightUnitor ≪≫ boxSqC.leftUnitor.symm

variable {E₁ E₂ E₂' : Type*} [Category E₁] [Category E₂] [Category E₂'] {diagE : E₂ ⥤ E₁}
  {restrE : E₂ ⥤ E₂'} {boxSqE : E₁ ⥤ E₂'}

/-- The composite pullback data: `φ` (from `D` to `C`) followed by `ψ` (from `C` to `E`), the
pullback `f_{ρ∘σ}^* = f_σ^* f_ρ^*` along `G → H → GL_n` (`f_{ρ∘σ} = f_ρ ∘ f_σ`), with the pasted
compatibilities.
See more: zhu-intro-affine-grassmannians, §3.1, p. 41, prose.
Catalogue: rt-con-line-bundles-gr-g-x-i-representation-via-pullback-determinan. -/
def PullbackData.comp (φ : PullbackData diagD restrD boxSqD diagC restrC boxSqC)
    (ψ : PullbackData diagC restrC boxSqC diagE restrE boxSqE) :
    PullbackData diagD restrD boxSqD diagE restrE boxSqE where
  f₁ := φ.f₁ ⋙ ψ.f₁
  f₂ := φ.f₂ ⋙ ψ.f₂
  f₂' := φ.f₂' ⋙ ψ.f₂'
  diagComm := (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight φ.diagComm ψ.f₁ ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft φ.f₂ ψ.diagComm ≪≫
    (Functor.associator _ _ _).symm
  restrComm := (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight φ.restrComm ψ.f₂' ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft φ.f₂ ψ.restrComm ≪≫
    (Functor.associator _ _ _).symm
  boxSqComm := (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight φ.boxSqComm ψ.f₂' ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft φ.f₁ ψ.boxSqComm ≪≫
    (Functor.associator _ _ _).symm

variable {diag : C₂ ⥤ C₁} {restr : C₂ ⥤ C₂'} {boxSq : C₁ ⥤ C₂'}

/-- A morphism of factorization line bundles `L → L'`: morphisms `L_X → L'_X` on `Gr_X` and
`L_{X²} → L'_{X²}` on `Gr_{X²}` commuting with the isomorphisms `Δ^* L_{X²} ≅ L_X` and
`L_{X²}|_{X²-Δ} ≅ c^*(L_X ⊠ L_X)|_{X²-Δ}`.
See more: zhu-intro-affine-grassmannians, §3.1, p. 41, prose.
Catalogue: rt-con-line-bundles-gr-g-x-i-representation-via-pullback-determinan. -/
@[ext]
structure Hom (L L' : FactorizationLineBundle diag restr boxSq) where
  /-- The morphism `L_X → L'_X`. -/
  homX : L.lineX ⟶ L'.lineX
  /-- The morphism `L_{X²} → L'_{X²}`. -/
  homXX : L.lineXX ⟶ L'.lineXX
  /-- Compatibility with `Δ^* L_{X²} ≅ L_X`. -/
  diag_comm : diag.map homXX ≫ L'.diagIso.hom = L.diagIso.hom ≫ homX := by cat_disch
  /-- Compatibility with `L_{X²}|_{X²-Δ} ≅ c^*(L_X ⊠ L_X)|_{X²-Δ}`. -/
  offDiag_comm : restr.map homXX ≫ L'.offDiagIso.hom = L.offDiagIso.hom ≫ boxSq.map homX := by
    cat_disch

attribute [reassoc] Hom.diag_comm Hom.offDiag_comm

/-- Factorization line bundles form a category, with the morphisms `FactorizationLineBundle.Hom`
composed componentwise.
See more: zhu-intro-affine-grassmannians, §3.1, p. 41, prose.
Catalogue: rt-con-line-bundles-gr-g-x-i-representation-via-pullback-determinan. -/
instance : Category (FactorizationLineBundle diag restr boxSq) where
  Hom := Hom
  id L := { homX := 𝟙 L.lineX, homXX := 𝟙 L.lineXX }
  comp f g :=
    { homX := f.homX ≫ g.homX
      homXX := f.homXX ≫ g.homXX
      diag_comm := by
        rw [Functor.map_comp, Category.assoc, g.diag_comm, f.diag_comm_assoc]
      offDiag_comm := by
        rw [Functor.map_comp, Category.assoc, g.offDiag_comm, f.offDiag_comm_assoc,
          Functor.map_comp] }

/-- Two morphisms of factorization line bundles with the same components are equal.
See more: zhu-intro-affine-grassmannians, §3.1, p. 41, prose.
Catalogue: rt-con-line-bundles-gr-g-x-i-representation-via-pullback-determinan. -/
@[ext]
lemma hom_ext {L L' : FactorizationLineBundle diag restr boxSq} {f g : L ⟶ L'}
    (hX : f.homX = g.homX) (hXX : f.homXX = g.homXX) : f = g :=
  Hom.ext hX hXX

/-- The component `L_X → L'_X` of a composite is the composite of the components.
See more: zhu-intro-affine-grassmannians, §3.1, p. 41, prose.
Catalogue: rt-con-line-bundles-gr-g-x-i-representation-via-pullback-determinan. -/
@[simp]
lemma comp_homX {L L' L'' : FactorizationLineBundle diag restr boxSq} (f : L ⟶ L')
    (g : L' ⟶ L'') : (f ≫ g).homX = f.homX ≫ g.homX := rfl

/-- The component `L_{X²} → L'_{X²}` of a composite is the composite of the components.
See more: zhu-intro-affine-grassmannians, §3.1, p. 41, prose.
Catalogue: rt-con-line-bundles-gr-g-x-i-representation-via-pullback-determinan. -/
@[simp]
lemma comp_homXX {L L' L'' : FactorizationLineBundle diag restr boxSq} (f : L ⟶ L')
    (g : L' ⟶ L'') : (f ≫ g).homXX = f.homXX ≫ g.homXX := rfl

/-- The components of the identity are identities.
See more: zhu-intro-affine-grassmannians, §3.1, p. 41, prose.
Catalogue: rt-con-line-bundles-gr-g-x-i-representation-via-pullback-determinan. -/
@[simp]
lemma id_homX (L : FactorizationLineBundle diag restr boxSq) : (𝟙 L : L ⟶ L).homX = 𝟙 L.lineX :=
  rfl

/-- The components of the identity are identities.
See more: zhu-intro-affine-grassmannians, §3.1, p. 41, prose.
Catalogue: rt-con-line-bundles-gr-g-x-i-representation-via-pullback-determinan. -/
@[simp]
lemma id_homXX (L : FactorizationLineBundle diag restr boxSq) :
    (𝟙 L : L ⟶ L).homXX = 𝟙 L.lineXX :=
  rfl

end FactorizationLineBundle

namespace FactorizationLineBundle

variable {C₁ C₂ C₂' : Type*} [Groupoid C₁] [Groupoid C₂] [Category C₂'] {diag : C₂ ⥤ C₁}
  {restr : C₂ ⥤ C₂'} {boxSq : C₁ ⥤ C₂'}

/-- When line bundles on `Gr_X` and on `Gr_{X²}` are taken with their isomorphisms only (Picard
groupoids), factorization line bundles form a groupoid: the inverse of a morphism has the inverse
components.
See more: zhu-intro-affine-grassmannians, §3.1, p. 41, prose.
Catalogue: rt-con-line-bundles-gr-g-x-i-representation-via-pullback-determinan. -/
instance : Groupoid (FactorizationLineBundle diag restr boxSq) where
  inv f :=
    { homX := Groupoid.inv f.homX
      homXX := Groupoid.inv f.homXX
      diag_comm := by
        rw [← cancel_epi (diag.map f.homXX), ← Functor.map_comp_assoc, f.diag_comm_assoc]
        simp only [Groupoid.inv_eq_inv, IsIso.hom_inv_id, CategoryTheory.Functor.map_id,
          Category.id_comp, Category.comp_id]
      offDiag_comm := by
        rw [← cancel_epi (restr.map f.homXX), ← Functor.map_comp_assoc, f.offDiag_comm_assoc,
          ← Functor.map_comp]
        simp only [Groupoid.inv_eq_inv, IsIso.hom_inv_id, CategoryTheory.Functor.map_id,
          Category.id_comp, Category.comp_id] }
  inv_comp f := hom_ext (Groupoid.inv_comp f.homX) (Groupoid.inv_comp f.homXX)
  comp_inv f := hom_ext (Groupoid.comp_inv f.homX) (Groupoid.comp_inv f.homXX)

end FactorizationLineBundle

end AlgebraicGeometry.BeilinsonDrinfeldGrassmannian

namespace RootPairing

/-- The Dynkin index `d_ρ` of a representation `ρ` of `G` (simple, simply connected), with root
datum `P = (X^*(T), Φ, X_*(T), Φ^∨)`, read on `ρ|_T`, given by its weight spaces `V μ`
(`μ ∈ X^*(T)`, finitely many nonzero, finite-dimensional over `k`):
`d_ρ = ½ min_α Σ_μ dim V_μ ⟨μ, α^∨⟩²`, the value at the short coroots `θ^∨` (of the long roots) of
the quadratic form `Σ_μ dim V_μ ⟨μ, ·⟩²`, which is `d_ρ` times the basic form (the value `2d_ρ`
at the short coroots `θ^∨`). Zhu defines `d_ρ` by `f_ρ^* L_det ≅ O(d_ρ)`; this formula is his
reference [44, Lemma 5.2]. The trivial
representation has index `0`; a torus (no roots) gets `0`.
See more: zhu-intro-affine-grassmannians, Remark 2.4.3.
Catalogue: rt-def-dynkin-index. -/
def dynkinIndex {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] (P : RootDatum ι M N)
    (k : Type*) [Field k] (V : M → Type*) [∀ μ, AddCommGroup (V μ)] [∀ μ, Module k (V μ)] : ℤ :=
  (⨅ i, ∑ᶠ μ, (Module.finrank k (V μ) : ℤ) * P.toLinearMap μ (P.coroot i) ^ 2) / 2

end RootPairing

namespace LinearMap.BilinForm

variable {R W : Type*} [CommRing R] [AddCommGroup W] [Module R W] (B : LinearMap.BilinForm R W)

/-- The special orthogonal group `SO(W, B)`: the isometries `g` of `B` (Mathlib's
`LinearMap.IsOrthogonal`) with `det g = 1`.
See more: beilinson-drinfeld-hitchin, 4.3.1, unnumbered (p.148).
Catalogue: rt-con-rank-n-bundle-wf-associated-son-torsor-f-canonical-determina. -/
def specialOrthogonalGroup : Subgroup (W ≃ₗ[R] W) where
  carrier := {g | B.IsOrthogonal g ∧ LinearEquiv.det g = 1}
  mul_mem' {g h} hg hh := ⟨fun x y => (hg.1 _ _).trans (hh.1 x y), by
    rw [map_mul, hg.2, hh.2, one_mul]⟩
  one_mem' := ⟨fun _ _ => rfl, map_one _⟩
  inv_mem' {g} hg := ⟨fun x y => by
    rw [← hg.1 (g⁻¹ x) (g⁻¹ y), LinearEquiv.coe_inv, LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply], by rw [map_inv, hg.2, inv_one]⟩

variable (F : Type*) [MulAction (specialOrthogonalGroup B) F]

/-- The fibre `W_F = F ×^{SO(W)} W` of the rank-`n` vector bundle associated to an `SO(W)`-torsor
`F` (left action) through the standard representation, as the module of equivariant maps
`s : F → W`, `s(g f) = g s(f)`.
See more: beilinson-drinfeld-hitchin, 4.3.1, unnumbered (p.148).
Catalogue: rt-con-rank-n-bundle-wf-associated-son-torsor-f-canonical-determina. -/
def associatedModule : Submodule R (F → W) where
  carrier := {s | ∀ (g : specialOrthogonalGroup B) (f : F), s (g • f) = (g : W ≃ₗ[R] W) (s f)}
  add_mem' hs ht g f := by simp only [Pi.add_apply, hs g f, ht g f, map_add]
  zero_mem' _ _ := (map_zero _).symm
  smul_mem' c s hs g f := by simp only [Pi.smul_apply, hs g f, map_smul]

/-- The evaluation `W_F → W`, `s ↦ s(f)`, at a point `f` of `F` (an isomorphism for a torsor).
See more: beilinson-drinfeld-hitchin, 4.3.1, unnumbered (p.148).
Catalogue: rt-con-rank-n-bundle-wf-associated-son-torsor-f-canonical-determina. -/
def associatedEval (f : F) : associatedModule B F →ₗ[R] W :=
  (LinearMap.proj f).comp (associatedModule B F).subtype

/-- The form `( )_F` on `W_F` induced by `B`: `(s, s')_F = B(s(f), s'(f))`, at any point `f` of
the torsor `F` (independent of `f`, `SO(W)` preserving `B`).
See more: beilinson-drinfeld-hitchin, 4.3.1, unnumbered (p.148).
Catalogue: rt-con-rank-n-bundle-wf-associated-son-torsor-f-canonical-determina. -/
def associatedForm [Nonempty F] : LinearMap.BilinForm R (associatedModule B F) :=
  B.compl₁₂ (associatedEval B F (Classical.arbitrary F))
    (associatedEval B F (Classical.arbitrary F))

/-- The canonical isomorphism `det W_F ≅ O ⊗ det W = det W` at a point: `⋀ⁿ` of the evaluation at
any point of the torsor `F` (`n = rk W = rk W_F`; independent of the point, `SO(W)` acting
trivially on `det W`).
See more: beilinson-drinfeld-hitchin, 4.3.1, unnumbered (p.148).
Catalogue: rt-con-rank-n-bundle-wf-associated-son-torsor-f-canonical-determina. -/
def associatedDet [Nonempty F] :
    ⋀[R]^(Module.finrank R W) (associatedModule B F) →ₗ[R] Module.detLine R W :=
  exteriorPower.map _ (associatedEval B F (Classical.arbitrary F))

end LinearMap.BilinForm
