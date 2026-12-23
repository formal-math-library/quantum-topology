import Canon.AlgebraicTopology.Spectrum.Orthogonal.Basic
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.CategoryTheory.Action.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Topology.UnitInterval
/-!
# Orthogonal spectra with a group action

Balanced products, the description of an orthogonal spectrum by its spaces with actions of
orthogonal groups, orthogonal spectra with an action of a group, and their equivariant homotopy
group in degree zero.
-/

open CategoryTheory OnePoint unitInterval
open scoped Matrix

universe u

local notation "O(" n ")" => Matrix.orthogonalGroup (Fin n) ℝ
local notation "𝕊" n:max => OnePoint (Fin n → ℝ)

namespace Subgroup
variable {G : Type*} [Group G] (H : Subgroup G) (A : Type*) [MulAction H A] (a₀ : A)

/-- The relation generating `G ⋉_H A = (G₊ ∧ A)/∼` on `G × A`: `(g, a₀) ∼ (g', a₀)` (smashing with
`G₊` collapses `G × {a₀}`) and `(gh, a) ∼ (g, ha)` for `h ∈ H`.
See more: Schwede, Global homotopy theory, Construction 3.1.1, p. 229–230, unnumbered.
Catalogue: ht-not-balanced-product. -/
def BalancedRel (p q : G × A) : Prop :=
  (p.2 = a₀ ∧ q.2 = a₀) ∨ ∃ (g : G) (h : H) (a : A), p = (g * h, a) ∧ q = (g, h • a)

/-- The balanced product `G ⋉_H A = (G₊ ∧ A)/(gh ∧ a ∼ g ∧ ha)` of a based `H`-space `(A, a₀)`,
the quotient of `G × A` by `BalancedRel`, based at the class of `(1, a₀)`.
The source's regime is not assumed: there `H` is a closed subgroup of `G` and `A` a based `G`-space
(a continuous action, the basepoint `a₀` fixed by `H`); here `H` is any subgroup, `A` any `H`-set
and `a₀` any point, and users carry the regime. When `H` fixes `a₀`, `[g, a] = [g', a']` iff
`a = a' = a₀` or `g = g' h` and `a' = h • a` for some `h ∈ H`. Off the regime classes merge beyond
the source's: always `[g, a₀] = [g, h • a₀]`, so for `a₀` not `H`-fixed `a ↦ [1, a]` need not be
injective.
The source asks for a based `G`-space, while its own example `O(W) ⋉_{O(W − φ(V))} S^{W − φ(V)}`
carries only the action of the subgroup. Not claimed: no declaration here names the basepoint
`[1, a₀]` or the left `G`-action `g' · [g, a] = [g' g, a]`.
See more: Schwede, Global homotopy theory, Construction 3.1.1, p. 229–230, unnumbered.
Catalogue: ht-not-balanced-product. -/
def BalancedProduct : Type _ := Quot (H.BalancedRel A a₀)

/-- `G ⋉_H A` carries the quotient topology of `G × A`.
It assumes neither a closed `H`, nor a continuous action, nor an `H`-fixed `a₀`: users carry the
source's regime. The topology on `G × A` is the plain product one, not a compactly generated one.
See more: Schwede, Global homotopy theory, Construction 3.1.1, p. 229–230, unnumbered.
Catalogue: ht-not-balanced-product. -/
instance [TopologicalSpace G] [TopologicalSpace A] : TopologicalSpace (H.BalancedProduct A a₀) :=
  inferInstanceAs (TopologicalSpace (Quot _))

end Subgroup

namespace OrthogonalSpectrum

/-- The block swap `ℝⁿ ⊕ ℝᵐ ≅ ℝᵐ ⊕ ℝⁿ`, `(x, v) ↦ (v, x)`, in `O(k)` (`m + n = k`): the
permutation matrix of `finAddFlip`, so `blockSwap *ᵥ (x, v) = (v, x)`.
See more: Schwede, Global homotopy theory, (3.1.4)–(3.1.5).
Catalogue: ht-con-structure-map-of-a-spectrum. -/
def blockSwap (m n k : ℕ) (h : m + n = k) : O(k) :=
  ⟨Equiv.Perm.permMatrix ℝ ((finCongr h).symm.trans
    (finAddFlip.trans (finCongr (show n + m = k by omega))) : Equiv.Perm (Fin k)), by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_permMatrix,
      ← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one]⟩

/-- The structure map `σ_{m,n} : Sᵐ ∧ X n → X (m + n)`, `v ∧ x ↦ X(τ)(σ^op(x ∧ v))`, `τ` the block
swap `ℝⁿ ⊕ ℝᵐ ≅ ℝᵐ ⊕ ℝⁿ`; the opposite structure map `σ^op_{n,m}` is `MatrixGroupSpectrum.σ`.
See more: Schwede, Global homotopy theory, (3.1.4)–(3.1.5).
Catalogue: ht-con-structure-map-of-a-spectrum. -/
def blockStructureMap (X : OrthogonalSpectrum.{u}) (m n k : ℕ) (h : m + n = k) (v : 𝕊 m)
    (x : X.X n) : X.X k :=
  X.act k (blockSwap m n k h) (X.σ n m k (by omega) x v)

/-- The iterate `Sᵐ ∧ X n → X (m + n)` of `σ₁ : S¹ ∧ X n → X (1 + n)`, the composite of
`S^{m-1} ∧ σ₁, …, σ₁` (the last coordinate of `Sᵐ` meets `X n` first); `∞ ↦ ∗`.
See more: Schwede, Global homotopy theory, Remark 3.1.6.
Catalogue: ht-def-coordinatized-description-of-an-orthogonal-spectrum. -/
def iterateStructureMap {X : ℕ → Type u} (base : ∀ n, X n)
    (σ₁ : ∀ n k, 1 + n = k → 𝕊 1 → X n → X k) : ∀ m n k, m + n = k → 𝕊 m → X n → X k
  | 0, n, k, h, v, x => v.elim (base k) fun _ => cast (congrArg X (by omega)) x
  | m + 1, n, k, _, v, x => v.elim (base k) fun w =>
      σ₁ (m + n) k (by omega) ((fun _ => w 0 : Fin 1 → ℝ) : 𝕊 1)
        (iterateStructureMap base σ₁ m n (m + n) rfl ((Fin.tail w : Fin m → ℝ) : 𝕊 m) x)

/-- The coordinatized description of an orthogonal spectrum: based spaces `X n` with based
continuous `O(n)`-actions and based continuous `σ₁ : S¹ ∧ X n → X (1 + n)` whose iterates
`Sᵐ ∧ X n → X (m + n)` are `O(m) × O(n)`-equivariant, `(A, B)` acting on `X (m + n)` by `A ⊕ B`.
See more: Schwede, Global homotopy theory, Remark 3.1.6.
Catalogue: ht-def-coordinatized-description-of-an-orthogonal-spectrum. -/
structure Coordinatized where
  X : ℕ → Type u
  [top : ∀ n, TopologicalSpace (X n)]
  base : ∀ n, X n
  act : ∀ n, O(n) → X n → X n
  σ₁ : ∀ n k, 1 + n = k → 𝕊 1 → X n → X k
  act_one : ∀ n x, act n 1 x = x
  act_mul : ∀ n (A B : O(n)) x, act n (A * B) x = act n A (act n B x)
  act_base : ∀ n A, act n A (base n) = base n
  continuous_act : ∀ n, Continuous fun p : O(n) × X n => act n p.1 p.2
  continuous_σ₁ : ∀ n k (h : 1 + n = k), Continuous fun p : 𝕊 1 × X n => σ₁ n k h p.1 p.2
  σ₁_base : ∀ n k h t, σ₁ n k h t (base n) = base k
  σ₁_infty : ∀ n k h x, σ₁ n k h ∞ x = base k
  iterate_equivariant : ∀ m n k (h : m + n = k) (A : O(m)) (B : O(n)) (C : O(k)),
    (C : Matrix (Fin k) (Fin k) ℝ) = Matrix.reindex (finSumFinEquiv.trans (finCongr h))
      (finSumFinEquiv.trans (finCongr h)) (Matrix.fromBlocks A.1 0 0 B.1) → ∀ v x,
    iterateStructureMap base σ₁ m n k h (OnePoint.map (A : Matrix (Fin m) (Fin m) ℝ).mulVec v)
      (act n B x) = act k C (iterateStructureMap base σ₁ m n k h v x)

attribute [instance] Coordinatized.top

/-- The stabilization `C_* f : Sᵏ → X k` of `f : Sⁿ → X n` along `C ∈ O(k)`, `m + n = k`:
`w ↦ X(C)(σ_{m,n}(a ∧ f(b)))` where `C⁻¹w = (a, b) ∈ ℝᵐ ⊕ ℝⁿ`, `∞ ↦ ∗`. It is `φ_* f` for the
isometric embedding `φ = C ∘ ι₂ : ℝⁿ → ℝᵏ`, the first `m` columns of `C` a frame of `ℝᵏ - φ(ℝⁿ)`.
See more: Schwede, Global homotopy theory, (3.1.9).
Catalogue: ht-con-stabilization-map-f-of-based-maps-into-the-values-of-an-orth. -/
def stabilization (X : OrthogonalSpectrum.{u}) {m n k : ℕ} (h : m + n = k) (C : O(k))
    (f : 𝕊 n → X.X n) : 𝕊 k → X.X k := fun w =>
  w.elim (X.base k) fun u =>
    let u' := ((C⁻¹ : O(k)) : Matrix (Fin k) (Fin k) ℝ) *ᵥ u
    X.act k C (blockStructureMap X m n k h ((fun i => u' (Fin.cast h (Fin.castAdd n i)) : Fin m → ℝ))
      (f ((fun j => u' (Fin.cast h (Fin.natAdd m j)) : Fin n → ℝ) : 𝕊 n)))

end OrthogonalSpectrum

/-- An orthogonal `G`-spectrum: an orthogonal spectrum with an action of `G` through morphisms of
orthogonal spectra (an object of `Action OrthogonalSpectrum G`) that is continuous on each
`G × X n`. Morphisms are the `G`-equivariant morphisms: this is the category `GSp`.
See more: Schwede, Global homotopy theory, Definition 3.1.7.
See more: Hill–Hopkins–Ravenel, On the nonexistence of elements of Kervaire invariant one, §2.2.2.
See more: Nikolaus–Scholze, On topological cyclic homology, Definition II.2.2.
See more: Hill–Hopkins–Ravenel, On the nonexistence of elements of Kervaire invariant one,
Definition A.13.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition 2.6.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition 2.6 (Chapter II).
Original citation: Riehl, Categorical Homotopy Theory, Example 3.5.7.
See more: Schwede, Global homotopy theory, arXiv:1802.09382, Definition 3.1.7 and the paragraph after
it; Guillou, Equivariant homotopy and cohomology, Definition 2.2.8; Rognes, Spectral Sequences,
Definition 9.6.1.
Catalogue: ht-def-orthogonal-g-spectrum-3. -/
abbrev OrthogonalGSpectrum (G : Type) [Group G] [TopologicalSpace G] :=
  ObjectProperty.FullSubcategory fun Y : Action OrthogonalSpectrum.{u} G =>
    ∀ n, Continuous fun p : G × Y.V.X n => (Y.ρ p.1).f n p.2

namespace OrthogonalGSpectrum
variable {G : Type} [Group G] [TopologicalSpace G]

/-- The diagonal action on the value `X(ρ) = X n` at a representation `ρ : G →* O(n)`:
`g · x = ρ(g) · (g · x)`, the internal action through `O(n)` after the external one.
See more: Schwede, Global homotopy theory, p. 232, prose (before (3.1.10)).
Catalogue: ht-def-equivariant-stable-homotopy-group. -/
def diagonalAct (X : OrthogonalGSpectrum.{u} G) {n : ℕ} (ρ : G →* O(n)) (g : G)
    (x : X.obj.V.X n) : X.obj.V.X n :=
  X.obj.V.act n (ρ g) ((X.obj.ρ g).f n x)

variable (U : Type) [NormedAddCommGroup U] [InnerProductSpace ℝ U] (ρU : G →* (U ≃ₗᵢ[ℝ] U))

/-- A framed finite-dimensional `G`-subrepresentation `V ∈ s(U)` of the universe `U`: an
orthonormal frame `v : Fin n → U` of `V` and `ρ : G →* O(n)` with `Σ (ρ(g) y)ᵢ vᵢ = g · Σ yᵢ vᵢ`.
See more: Schwede, Global homotopy theory, p. 232, prose (before (3.1.10)).
Catalogue: ht-def-equivariant-stable-homotopy-group. -/
structure Frame where
  n : ℕ
  v : Fin n → U
  orthonormal : Orthonormal ℝ v
  ρ : G →* O(n)
  frame_equivariant : ∀ g (y : Fin n → ℝ),
    ∑ i, ((ρ g : Matrix (Fin n) (Fin n) ℝ) *ᵥ y) i • v i = ρU g (∑ i, y i • v i)

/-- A based `G`-map `S^ρ → X(ρ)`: continuous, `∞ ↦ ∗`, and equivariant for `ρ` on `Sⁿ` and the
diagonal action on `X n`.
See more: Schwede, Global homotopy theory, p. 232, prose (before (3.1.10)).
Catalogue: ht-def-equivariant-stable-homotopy-group. -/
structure GMap (X : OrthogonalGSpectrum.{u} G) {n : ℕ} (ρ : G →* O(n)) where
  toFun : 𝕊 n → X.obj.V.X n
  continuous_toFun : Continuous toFun
  map_infty : toFun ∞ = X.obj.V.base n
  equivariant : ∀ g u,
    toFun (OnePoint.map (ρ g : Matrix (Fin n) (Fin n) ℝ).mulVec u) = X.diagonalAct ρ g (toFun u)

/-- Based `G`-homotopy of `G`-maps: `H : [0, 1] × Sⁿ → X n`, each `H t` a based `G`-map.
See more: Schwede, Global homotopy theory, p. 232, prose (before (3.1.10)).
Catalogue: ht-def-equivariant-stable-homotopy-group. -/
def GMap.Homotopic {X : OrthogonalGSpectrum.{u} G} {n : ℕ} {ρ : G →* O(n)} (f f' : GMap X ρ) :
    Prop :=
  ∃ H : I × 𝕊 n → X.obj.V.X n, Continuous H ∧ (∀ t, H (t, ∞) = X.obj.V.base n) ∧
    (∀ t g u, H (t, OnePoint.map (ρ g : Matrix (Fin n) (Fin n) ℝ).mulVec u) =
      X.diagonalAct ρ g (H (t, u))) ∧ (∀ u, H (0, u) = f.toFun u) ∧ ∀ u, H (1, u) = f'.toFun u

/-- The relation presenting `colim_{V ∈ s(U)} [S^V, X(V)]_G` on framed `G`-maps: `G`-homotopy at
a frame, and `(V, f) ∼ (W, C_* f)` when `C ∈ O(k)` carries the last `n` coordinates of `ℝᵏ` onto
the frame of `V` inside the frame of `W` (for `m = 0`, a change of frame).
See more: Schwede, Global homotopy theory, p. 232, prose (before (3.1.10)).
Catalogue: ht-def-equivariant-stable-homotopy-group. -/
inductive StableRel (X : OrthogonalGSpectrum.{u} G) :
    (Σ F : Frame U ρU, GMap X F.ρ) → (Σ F : Frame U ρU, GMap X F.ρ) → Prop
  | homotopy (F : Frame U ρU) (f f' : GMap X F.ρ) : f.Homotopic f' → StableRel X ⟨F, f⟩ ⟨F, f'⟩
  | stabilization (F F' : Frame U ρU) (m : ℕ) (h : m + F.n = F'.n) (C : O(F'.n))
      (f : GMap X F.ρ) (f' : GMap X F'.ρ)
      (hC : ∀ y : Fin F.n → ℝ, ∑ i, ((C : Matrix (Fin F'.n) (Fin F'.n) ℝ) *ᵥ
        (Fin.append (0 : Fin m → ℝ) y ∘ Fin.cast h.symm)) i • F'.v i = ∑ i, y i • F.v i)
      (hf : f'.toFun = OrthogonalSpectrum.stabilization X.obj.V h C f.toFun) :
      StableRel X ⟨F, f⟩ ⟨F', f'⟩

/-- Auxiliary: the universe-indexed `π₀^{G,U}(X) = colim_{V ∈ s(U)} [S^V, X(V)]_G`, the colimit
over the finite-dimensional `G`-subrepresentations of an arbitrary universe `(U, ρU)` along the
stabilization maps. The source's `π₀^G` takes for `U` the chosen complete `G`-universe `U_G`:
`stableHomotopyGroupZeroComplete` (in `OrthogonalGSpectrum.CompleteUniverse`).
See more: Schwede, Global homotopy theory, p. 232, prose (before (3.1.10)) (auxiliary; the printed
notion is π₀^G at the chosen complete G-universe U_G).
Catalogue: ht-def-equivariant-stable-homotopy-group. -/
def stableHomotopyGroupZero (X : OrthogonalGSpectrum.{u} G) : Type u := Quot (StableRel U ρU X)

end OrthogonalGSpectrum
