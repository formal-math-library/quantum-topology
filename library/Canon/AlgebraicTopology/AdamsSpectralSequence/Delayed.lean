import Canon.AlgebraicTopology.AdamsSpectralSequence.Basic
import Mathlib.AlgebraicTopology.ModelCategory.CategoryWithCofibrations
import Mathlib.AlgebraicTopology.ModelCategory.IsCofibrant
import Mathlib.CategoryTheory.Functor.KanExtension.Pointwise
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

universe v u v' u'

open CategoryTheory Limits Opposite MonoidalCategory Pretriangulated

noncomputable section

namespace CategoryTheory
variable {V : Type u} [Category.{v} V]

namespace MonoidalCategory
/-- Addition `ℕᵒᵖ × ℕᵒᵖ ⥤ ℕᵒᵖ`, `(s₁, s₂) ↦ s₁ + s₂`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, §11.1.2, unnumbered (p. 406).
Catalogue: ht-con-convolution-product-adams-resolution-of-y-y-orthogonal-spect. -/
def towerAdd : ℕᵒᵖ × ℕᵒᵖ ⥤ ℕᵒᵖ where
  obj q := op (unop q.1 + unop q.2)
  map f := (homOfLE (Nat.add_le_add (leOfHom f.1.unop) (leOfHom f.2.unop))).op
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `ℕ × ℕᵒᵖ ⥤ ℤᵒᵖ`, `(k, s) ↦ s - k` (`k` the skeletal, `s` the Adams filtration).
See more: Bruner–Rognes, The Adams spectral sequence for tmf, Definition 11.8.
Catalogue: ht-def-balanced-convolution-product-d2-y-bullet-of-the-skeletal-and. -/
def towerDiff : ℕ × ℕᵒᵖ ⥤ ℤᵒᵖ where
  obj q := op (((unop q.2 : ℕ) : ℤ) - q.1)
  map f := (homOfLE (by have := leOfHom f.1; have := leOfHom f.2.unop; omega)).op
  map_id _ := rfl
  map_comp _ _ := rfl

variable [MonoidalCategory V] [HasColimitsOfSize.{0, 0} V]

/-- The *convolution product* of towers: `(Y ∧ Z)_s = colim_{s₁+s₂ ≥ s} Y_{s₁} ∧ Z_{s₂}`, the
pointwise left Kan extension of `(s₁, s₂) ↦ Y_{s₁} ⊗ Z_{s₂}` along `+` (Day convolution on
`(ℕ, +, ≥)`). For towers of q-cofibrations of q-cofibrant orthogonal spectra, `(Y ∧ Y)_•` is an
Adams resolution of `Y ∧ Y` with `(Y ∧ Y)_{s,1} ≃ ⋁_{s₁+s₂=s} Y_{s₁,1} ∧ Y_{s₂,1}`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, §11.1.2, unnumbered (p. 406).
Catalogue: ht-con-convolution-product-adams-resolution-of-y-y-orthogonal-spect. -/
def towerConvolution (Y Z : ℕᵒᵖ ⥤ V) : ℕᵒᵖ ⥤ V :=
  towerAdd.pointwiseLeftKanExtension (Y.prod Z ⋙ tensor V)

/-- The *balanced convolution product* of a bifiltration `Z_{k,s}` (increasing in `k`, decreasing in
`s`; for `D₂(Y)`, `Z_{k,s} = S^k_+ ∧_{Σ₂} (Y ∧ Y)_s`, the maps `b`, `c` commuting):
`D_ℓ = colim_{s-k ≥ ℓ} Z_{k,s}`, `ℓ ∈ ℤ`, the pointwise left Kan extension along `(k, s) ↦ s - k`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, Definition 11.8.
Catalogue: ht-def-balanced-convolution-product-d2-y-bullet-of-the-skeletal-and. -/
def balancedConvolution (Z : ℕ × ℕᵒᵖ ⥤ V) : ℤᵒᵖ ⥤ V :=
  towerDiff.pointwiseLeftKanExtension Z

end MonoidalCategory
namespace Pretriangulated
variable {C : Type u'} [Category.{v'} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

namespace TriangleTower
variable (T : TriangleTower C)
/-- The composite `aʳ : Y_t → Y_s` (`s + r = t`) of the maps of a tower.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, equation (11.1) and text, p. 405.
Catalogue: ht-not-adams-resolution-degree-and-cocycle-conventions-y-s-r-f-s-to. -/
def iterA : ∀ (r : ℕ) (s t : ℤ), s + r = t → (T.Y t ⟶ T.Y s)
  | 0, _, _, _ => eqToHom (congrArg T.Y (by omega))
  | r + 1, s, t, _ => iterA r (s + 1) t (by omega) ≫ T.a s (s + 1) rfl

/-- A chosen cofibre sequence `Y_{s+r} → Y_s → Y_{s,r} → ΣY_{s+r}` of `aʳ`; its third object is
`Y_{s,r} = cof(Y_{s+r} → Y_s)` (11.1), unique up to isomorphism (`Y_{s,1} ≅ K_s`, `Y_{s,0} = 0`).
See more: Bruner–Rognes, The Adams spectral sequence for tmf, equation (11.1) and text, p. 405.
Catalogue: ht-not-adams-resolution-degree-and-cocycle-conventions-y-s-r-f-s-to. -/
def cofiberTriangle (r : ℕ) (s : ℤ) : Triangle C :=
  have h := distinguished_cocone_triangle (T.iterA r s (s + r) rfl)
  Triangle.mk (T.iterA r s (s + r) rfl) h.choose_spec.choose h.choose_spec.choose_spec.choose
end TriangleTower

variable [MonoidalCategory C] {p : ℕ} [Fact p.Prime] {H : C}

/-- `F_s = H*(Σ^s Y_{s,1})` in internal degree `t`: `[Σ^s K_s, Σ^t H] = [K_s, H[t-s]]`, the `s`-th
term of the free resolution of `H*(X)` (boundary `resolutionBoundary`, `A`-action
`resolutionAction`); zero for `s < 0`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, equation (11.1) and text, p. 405.
Catalogue: ht-not-adams-resolution-degree-and-cocycle-conventions-y-s-r-f-s-to. -/
def AdamsResolution.resolutionTerm {X : C} (A : AdamsResolution p H X) (s t : ℤ) :
    AddCommGrpCat.{v'} :=
  AddCommGrpCat.of (A.K s ⟶ H⟦t - s⟧)

/-- The boundary `∂ : F_{s+1} → F_s` (internal degree `t`) of the free resolution: precomposition
with `K_s → ΣY_{s+1} → ΣK_{s+1}` (`c` then `Σb`), followed by `H[t-s-1][1] ≅ H[t-s]`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, equation (11.1) and text, p. 405.
Catalogue: ht-not-adams-resolution-degree-and-cocycle-conventions-y-s-r-f-s-to. -/
def AdamsResolution.resolutionBoundary {X : C} (A : AdamsResolution p H X) (s t : ℤ) :
    A.resolutionTerm (s + 1) t ⟶ A.resolutionTerm s t :=
  AddCommGrpCat.ofHom <| AddMonoidHom.mk' (fun x : A.K (s + 1) ⟶ H⟦t - (s + 1)⟧ =>
    A.c s (s + 1) rfl ≫ (A.b (s + 1))⟦(1 : ℤ)⟧' ≫ x⟦(1 : ℤ)⟧' ≫
      (shiftFunctorAdd' C (t - (s + 1)) 1 (t - s) (by omega)).inv.app H)
    fun x y => by simp [Functor.map_add]

/-- The action of the Steenrod algebra `A^n = [H, H[n]]` on `F_s`: `θ` acts by postcomposition,
`F_s^t → F_s^{t+n}`, `x ↦ Σ^{t-s}θ ∘ x` followed by `H[n][t-s] ≅ H[t+n-s]`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, equation (11.1) and text, p. 405.
Catalogue: ht-not-adams-resolution-degree-and-cocycle-conventions-y-s-r-f-s-to. -/
def AdamsResolution.resolutionAction {X : C} (A : AdamsResolution p H X) (s t n : ℤ)
    (θ : H ⟶ H⟦n⟧) : A.resolutionTerm s t ⟶ A.resolutionTerm s (t + n) :=
  AddCommGrpCat.ofHom <| AddMonoidHom.mk' (fun x : A.K s ⟶ H⟦t - s⟧ =>
    x ≫ θ⟦t - s⟧' ≫ (shiftFunctorAdd' C n (t - s) (t + n - s) (by omega)).inv.app H)
    fun x y => by simp

/-- An Adams resolution `(Y ∧ Y)_•` of `Y ∧ Y` *realising the tensor square* `F_* ⊗ F_*`:
`(Y ∧ Y)_{s,1} = ∐_{s₁+s₂=s} Y_{s₁,1} ∧ Y_{s₂,1}` compatibly with the differentials
(`d = c ≫ Σb`; on a cell, `d ∧ 1 + (-1)^{s₁} 1 ∧ d`, through the commutation of `∧` with `Σ`),
and weak maps of Adams resolutions (commuting with the `a`'s) lifting the product `φ` and the
twist `τ`, the latter inducing on `(Y ∧ Y)_{s,1}` the swap of cells with the sign
`(-1)^{s₁ s₂}` (`τ² = 1` is not required). `φ` is any map and `C` only braided.
This is right for `p = 2` only, where the signs do not matter, because `2` is zero on every
`Y_{s,1}`. For odd `p` the two signs are counted twice: the two ways of taking both suspensions out
of `ΣX ∧ ΣY` already differ by `-1`, so that `d ∧ 1` and `1 ∧ d` anticommute by themselves. The
boundary written here then does not square to zero, and there is no such structure for the sphere;
the formulas without signs would be the right ones.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, Remark 11.4.
Catalogue: ht-con-adams-resolution-of-y-y-realizing-the-tensor-square-resoluti. -/
structure AdamsResolution.SmashSquare [BraidedCategory C] [∀ X : C, (tensorLeft X).CommShift ℤ]
    [∀ X : C, (tensorRight X).CommShift ℤ] {Y : C} (A : AdamsResolution p H Y)
    (φ : Y ⊗ Y ⟶ Y) where
  /-- `(Y ∧ Y)_•`. -/ res : AdamsResolution p H (Y ⊗ Y)
  /-- `Y_{s₁,1} ∧ Y_{s₂,1} → (Y ∧ Y)_{s,1}`. -/
  cell : ∀ (s : ℤ) (q : {q : ℕ × ℕ // (q.1 + q.2 : ℤ) = s}), A.K q.1.1 ⊗ A.K q.1.2 ⟶ res.K s
  isCoproduct : ∀ s, IsColimit (Cofan.mk (res.K s) (cell s))
  cell_d : ∀ (s : ℤ) (q : {q : ℕ × ℕ // (q.1 + q.2 : ℤ) = s}),
    cell s q ≫ res.c s (s + 1) rfl ≫ (res.b (s + 1))⟦(1 : ℤ)⟧' =
      (A.c q.1.1 (q.1.1 + 1 : ℕ) (by omega) ≫ (A.b (q.1.1 + 1 : ℕ))⟦(1 : ℤ)⟧') ▷ A.K q.1.2 ≫
        ((tensorRight (A.K q.1.2)).commShiftIso (1 : ℤ)).hom.app (A.K (q.1.1 + 1 : ℕ)) ≫
        (cell (s + 1) ⟨(q.1.1 + 1, q.1.2), by have := q.2; push_cast; omega⟩)⟦(1 : ℤ)⟧' +
      ((-1 : ℤ) ^ q.1.1) • (A.K q.1.1 ◁ (A.c q.1.2 (q.1.2 + 1 : ℕ) (by omega) ≫
        (A.b (q.1.2 + 1 : ℕ))⟦(1 : ℤ)⟧') ≫
        ((tensorLeft (A.K q.1.1)).commShiftIso (1 : ℤ)).hom.app (A.K (q.1.2 + 1 : ℕ)) ≫
        (cell (s + 1) ⟨(q.1.1, q.1.2 + 1), by have := q.2; push_cast; omega⟩)⟦(1 : ℤ)⟧')
  /-- The lift `(Y ∧ Y)_s → Y_s` of `φ`. -/ mul : ∀ s, res.Y s ⟶ A.Y s
  mul_comm : ∀ s₀ s₁ h, res.a s₀ s₁ h ≫ mul s₀ = mul s₁ ≫ A.a s₀ s₁ h
  mul_base : res.base.inv ≫ mul 0 ≫ A.base.hom = φ
  /-- The lift `(Y ∧ Y)_s → (Y ∧ Y)_s` of `τ`. -/ twist : ∀ s, res.Y s ⟶ res.Y s
  twist_comm : ∀ s₀ s₁ h, res.a s₀ s₁ h ≫ twist s₀ = twist s₁ ≫ res.a s₀ s₁ h
  twist_base : res.base.inv ≫ twist 0 ≫ res.base.hom = (β_ Y Y).hom
  /-- The map `(Y ∧ Y)_{s,1} → (Y ∧ Y)_{s,1}` induced by the twist. -/
  twistK : ∀ s, res.K s ⟶ res.K s
  twistK_b : ∀ s, res.b s ≫ twistK s = twist s ≫ res.b s
  twistK_c : ∀ s₀ s₁ h, twistK s₀ ≫ res.c s₀ s₁ h = res.c s₀ s₁ h ≫ (twist s₁)⟦(1 : ℤ)⟧'
  cell_twistK : ∀ (s : ℤ) (q : {q : ℕ × ℕ // (q.1 + q.2 : ℤ) = s}), cell s q ≫ twistK s =
    ((-1 : ℤ) ^ (q.1.1 * q.1.2)) •
      ((β_ _ _).hom ≫ cell s ⟨(q.1.2, q.1.1), by have := q.2; push_cast; omega⟩)

/-- A tower of distinguished triangles ending at the cofibre `Cf` of `f : A → B` (fixed
cofibre sequence `A → B → Cf → ΣA`; `Y_0 ≅ Cf`, constant below `0`), with its spectral sequence
`page`. The common part of the hastened tower; it is not by itself a modified Adams tower (every
tower ending at `Cf` qualifies, e.g. the constant one).
See more: Bruner–Rognes, The Adams spectral sequence for tmf, Definition 12.31.
Catalogue: ht-def-hastened-adams-resolution-and-hastened-adams-spectral-sequen. -/
structure CofiberTower {A B Cf : C} (f : A ⟶ B) (i : B ⟶ Cf) (δ : Cf ⟶ A⟦(1 : ℤ)⟧)
    extends TriangleTower C where
  cofiber_dist : Triangle.mk f i δ ∈ distTriang C
  /-- `Y_0 ≅ Cf`. -/ base : Y 0 ≅ Cf
  isIso_of_neg : ∀ s₀ s₁ h, s₀ < 0 → IsIso (a s₀ s₁ h)

/-- The spectral sequence `E_r^{s,t}` of a tower ending at `Cf`: `π_*` on the tower.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, Definition 12.31.
Catalogue: ht-def-hastened-adams-resolution-and-hastened-adams-spectral-sequen. -/
def CofiberTower.page {A B Cf : C} {f : A ⟶ B} {i : B ⟶ Cf} {δ : Cf ⟶ A⟦(1 : ℤ)⟧}
    (M : CofiberTower f i δ) (r : ℕ+) (s t : ℤ) : AddCommGrpCat.{v'} :=
  (M.exactCouple (preadditiveCoyoneda.obj (op (𝟙_ C)))).page r s (s - t)

/-- The *hastened Adams resolution* `W_•` of `Cf`: `S_•` an Adams resolution of `𝕊` (any one; the
source uses the canonical one), `f = αᵉ g` for `g : A → S_e ∧ B` with `βg : A → H ∧ S_e ∧ B`
essential and `f` not of the form `α^{e+1} g'` (`e = σ(f)`, the Adams filtration);
`W_s = C(α^{e-s} g)` (a triangle `A → S_s ∧ B → W_s → ΣA`) for `s ≤ e`, with `W_{s+1} → W_s`
the map of cofibre sequences over `a ∧ B` (`s < e`) and `S_0 ∧ B → W_0` the map `B → Cf`; and
`W_s ≅ S_{s-e} ∧ W_e` (`W_e = Cg`) with `W_{s+1} → W_s` the map `a ∧ Cg` for `s ≥ e`. Its
spectral sequence is `CofiberTower.page`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, Definition 12.31.
Catalogue: ht-def-hastened-adams-resolution-and-hastened-adams-spectral-sequen. -/
structure HastenedAdamsTower {A B Cf : C} (f : A ⟶ B) (i : B ⟶ Cf) (δ : Cf ⟶ A⟦(1 : ℤ)⟧)
    (S : AdamsResolution p H (𝟙_ C)) extends CofiberTower f i δ where
  /-- `e = σ(f)`. -/ e : ℕ
  /-- `g : A → S_e ∧ B`. -/ lift : A ⟶ S.Y e ⊗ B
  fac : lift ≫ S.iterA e 0 e (zero_add _) ▷ B ≫ S.base.hom ▷ B ≫ (λ_ B).hom = f
  essential : lift ≫ (λ_ _).inv ≫ S.unitH ▷ (S.Y e ⊗ B) ≠ 0
  maximal : ¬ ∃ g' : A ⟶ S.Y (e + 1 : ℕ) ⊗ B,
    g' ≫ S.iterA (e + 1) 0 (e + 1 : ℕ) (by omega) ▷ B ≫ S.base.hom ▷ B ≫ (λ_ B).hom = f
  /-- `S_s ∧ B → W_s`. -/ upper₂ : ∀ s : ℕ, s ≤ e → (S.Y s ⊗ B ⟶ Y s)
  /-- `W_s → ΣA`. -/ upper₃ : ∀ s : ℕ, s ≤ e → (Y s ⟶ A⟦(1 : ℤ)⟧)
  upper_dist : ∀ (s : ℕ) (hs : s ≤ e), Triangle.mk (lift ≫ S.iterA (e - s) s e (by omega) ▷ B)
    (upper₂ s hs) (upper₃ s hs) ∈ distTriang C
  upper₂_comm : ∀ (s : ℕ) (hs : s + 1 ≤ e), upper₂ (s + 1) hs ≫ a s (s + 1 : ℕ) (by omega) =
    S.a s (s + 1 : ℕ) (by omega) ▷ B ≫ upper₂ s (by omega)
  upper₃_comm : ∀ (s : ℕ) (hs : s + 1 ≤ e),
    upper₃ (s + 1) hs = a s (s + 1 : ℕ) (by omega) ≫ upper₃ s (by omega)
  upper₂_base : upper₂ 0 (Nat.zero_le _) ≫ base.hom = S.base.hom ▷ B ≫ (λ_ B).hom ≫ i
  /-- `W_s ≅ S_{s-e} ∧ W_e`. -/ lower : ∀ s : ℕ, e ≤ s → (Y s ≅ S.Y (s - e : ℕ) ⊗ Y e)
  lower_comm : ∀ (s : ℕ) (hs : e ≤ s), a s (s + 1 : ℕ) (by omega) ≫ (lower s hs).hom =
    (lower (s + 1) (by omega)).hom ≫ S.a (s - e : ℕ) (s + 1 - e : ℕ) (by omega) ▷ Y e

variable [MonoidalCategory V] [HasColimitsOfSize.{0, 0} V]
  [HomotopicalAlgebra.CategoryWithCofibrations V]
  [HomotopicalAlgebra.CategoryWithWeakEquivalences V]
/-- The tower of the *delayed mod `p` Adams spectral sequence* of a tower `Z_•`: `γ` is a
localisation at the weak equivalences, monoidal on the `S_i ⊗ Z_j` (naturally in `i`, `j`);
`S_•` realises a mod `p` Adams resolution of `𝕊` by connective `S_i`; `S_•` and `Z_•` are towers
of cofibrations between cofibrant objects; and the tower of triangles is `(S ∧ Z)_k` (`k ≥ 0`)
in the homotopy category (through `γ`), constant below `0`. The source's finite type of
`H*(S_i)` is not imposed.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, Definition 11.10.
Catalogue: ht-def-delayed-adams-spectral-sequence. -/
structure DelayedAdamsTower (γ : V ⥤ C) (p : ℕ) [Fact p.Prime] (H : C) (S Z : ℕᵒᵖ ⥤ V)
    extends TriangleTower C where
  isLocalization : γ.IsLocalization (HomotopicalAlgebra.weakEquivalences V)
  /-- `γ(S_i ⊗ Z_j) ≅ γS_i ⊗ γZ_j`. -/
  tensorIso : ∀ i j : ℕ,
    γ.obj (S.obj (op i) ⊗ Z.obj (op j)) ≅ γ.obj (S.obj (op i)) ⊗ γ.obj (Z.obj (op j))
  tensorIso_left : ∀ i j : ℕ,
    γ.map (S.map (homOfLE (Nat.le_succ i)).op ▷ Z.obj (op j)) ≫ (tensorIso i j).hom =
      (tensorIso (i + 1) j).hom ≫ γ.map (S.map (homOfLE (Nat.le_succ i)).op) ▷ γ.obj (Z.obj (op j))
  tensorIso_right : ∀ i j : ℕ,
    γ.map (S.obj (op i) ◁ Z.map (homOfLE (Nat.le_succ j)).op) ≫ (tensorIso i j).hom =
      (tensorIso i (j + 1)).hom ≫ γ.obj (S.obj (op i)) ◁ γ.map (Z.map (homOfLE (Nat.le_succ j)).op)
  /-- The Adams resolution of `𝕊` realised by `S_•`. -/ sphere : AdamsResolution p H (𝟙_ C)
  sphereIso : ∀ k : ℕ, sphere.Y k ≅ γ.obj (S.obj (op k))
  sphereIso_comm : ∀ k : ℕ, sphere.a k (k + 1 : ℕ) (by omega) ≫ (sphereIso k).hom =
    (sphereIso (k + 1)).hom ≫ γ.map (S.map (homOfLE (Nat.le_succ k)).op)
  connective : ∀ (k : ℕ) (n : ℤ), n < 0 → ∀ f : (𝟙_ C)⟦n⟧ ⟶ sphere.Y k, f = 0
  cofibrant : ∀ k : ℕ, HomotopicalAlgebra.IsCofibrant (S.obj (op k)) ∧
    HomotopicalAlgebra.IsCofibrant (Z.obj (op k))
  cofibration : ∀ k : ℕ, HomotopicalAlgebra.cofibrations V (S.map (homOfLE (Nat.le_succ k)).op) ∧
    HomotopicalAlgebra.cofibrations V (Z.map (homOfLE (Nat.le_succ k)).op)
  /-- `Y_k ≅ (S ∧ Z)_k`. -/ iso : ∀ k : ℕ, Y k ≅ γ.obj ((towerConvolution S Z).obj (op k))
  iso_comm : ∀ k : ℕ, a k (k + 1 : ℕ) (by omega) ≫ (iso k).hom =
    (iso (k + 1)).hom ≫ γ.map ((towerConvolution S Z).map (homOfLE (Nat.le_succ k)).op)
  isIso_of_neg : ∀ s₀ s₁ h, s₀ < 0 → IsIso (a s₀ s₁ h)

/-- The *delayed Adams spectral sequence* `E_r^{s,t}(Z_•)`, `E_1^{s,t} = π_{t-s}((S ∧ Z)_{s,1})`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, Definition 11.10.
Catalogue: ht-def-delayed-adams-spectral-sequence. -/
def DelayedAdamsTower.page {γ : V ⥤ C} {S Z : ℕᵒᵖ ⥤ V} (D : DelayedAdamsTower γ p H S Z)
    (r : ℕ+) (s t : ℤ) : AddCommGrpCat.{v'} :=
  (D.exactCouple (preadditiveCoyoneda.obj (op (𝟙_ C)))).page r s (s - t)

end Pretriangulated
end CategoryTheory
