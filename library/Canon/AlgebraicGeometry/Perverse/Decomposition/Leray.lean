import Canon.AlgebraicGeometry.Perverse.Decomposition
import Canon.Topology.Sheaves.Constructible
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.CategoryTheory.Triangulated.Yoneda
import Mathlib.Topology.Sets.Closeds

universe w u

open CategoryTheory Limits Opposite TopologicalSpace

namespace CategoryTheory.Triangulated.TStructure

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] (t : TStructure C)
  {A : Type*} [Category* A] [Abelian A] (H : C ⥤ A) [H.ShiftSequence ℤ]
  {DX : Type*} [Category* DX] (fStar : DX ⥤ C) (ICX : DX)

/-- The perverse Leray filtration on intersection cohomology for `f : X → Y` proper: `P_p` is the
image of `H^j(Y, pτ≤p f_*IC_X) → H^j(Y, f_*IC_X)`, i.e. of the summands `pH^{i'}[-i']`, `i' ≤ p`,
of the decomposition theorem; it is increasing in `p`. Here `fStar` is `f_*`, `ICX` is `IC_X`,
`t` is the perverse t-structure and `H` is `H^*(Y, -)` (`IH^*(X)`), or `H_c^*(Y, -)` (`IH_c^*(X)`).
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
algebraic maps*, §1.9, unnumbered (p.17).
Catalogue: rt-con-perverse-leray-filtration-2. -/
noncomputable def perverseLerayFiltrationIH (p j : ℤ) :
    Subobject ((H.shift j).obj (fStar.obj ICX)) :=
  t.perverseFiltration H (fStar.obj ICX) (-p) j

/-- The perverse cohomology group: the graded piece `P_p / P_{p-1}` of the perverse Leray
filtration on `H^j(Y, f_*IC_X)` (the cokernel of `P_{p-1} ↪ P_p`), which is
`H^{j-p}(Y, pH^p(f_*IC_X))`.
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
algebraic maps*, §1.9, item 3 (p.18).
Catalogue: rt-def-perverse-cohomology-groups. -/
noncomputable def perverseCohomologyGroup (p j : ℤ) : A :=
  cokernel (Subobject.ofLE _ _ (show t.perverseLerayFiltrationIH H fStar ICX (p - 1) j ≤
      t.perverseLerayFiltrationIH H fStar ICX p j by
    have key (q : ℤ) : t.perverseFiltration H (fStar.obj ICX) (q + 1) j ≤
        t.perverseFiltration H (fStar.obj ICX) q j := by
      have e := t.natTransTruncLEOfLE_ι_app (-(q + 1)) (-q) (by omega) (fStar.obj ICX)
      simp only [perverseFiltration, ← e, Functor.map_comp]
      exact imageSubobject_comp_le _ _
    unfold perverseLerayFiltrationIH
    refine le_trans (le_of_eq ?_) (key _)
    exact congrArg (fun q => t.perverseFiltration H (fStar.obj ICX) q j) (by omega)))

end CategoryTheory.Triangulated.TStructure

namespace TopCat.Sheaf

variable {X Y : TopCat.{u}} (R : Type u) [Ring R]
  [HasDerivedCategory.{w} (X.Sheaf (ModuleCat.{u} R))]
  [HasDerivedCategory.{w} (Y.Sheaf (ModuleCat.{u} R))]

/-- The Leray spectral sequence `E_2^{p,q} = H^p(Y, R^q f_* F) ⇒ H^{p+q}(Y, Rf_*F) = H^{p+q}(X, F)`
of a continuous map `f : X ⟶ Y` and a bounded-below complex `F` of sheaves of `R`-modules on `X`:
the spectral sequence of the standard t-structure on `D(Y)` (`R^q f_* F = H^q(Rf_*F)`) for
`H^n(Y, -) = Hom(R_Y, -[n])`. For a fibre bundle with fibre `S`, `R^q f_* R_X` is the local
system with stalks `H^q(S)`.
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
algebraic maps*, §1.2, equation (1), p. 6.
See more: Deligne, *La conjecture de Weil. II*, §3.1.1, formula (3.1.1.5).
See more: Ginzburg, *Perverse sheaves on a loop group and Langlands' duality*, §8.3, formula (8.3.1).
Catalogue: rt-con-leray-spectral-sequence. -/
noncomputable def leraySpectralSequence (f : X ⟶ Y)
    (F : DerivedCategory.Plus (X.Sheaf (ModuleCat.{u} R))) :
    E₂CohomologicalSpectralSequence AddCommGrpCat.{w} :=
  (DerivedCategory.TStructure.t (C := Y.Sheaf (ModuleCat.{u} R))).perverseSpectralSequence
    (preadditiveCoyoneda.obj (op ((DerivedCategory.singleFunctor (Y.Sheaf (ModuleCat.{u} R)) 0).obj
      ((constantSheaf (Opens.grothendieckTopology Y) (ModuleCat.{u} R)).obj (ModuleCat.of R R)))))
    (DerivedCategory.Plus.ι.obj ((derivedPushforward f).obj F))

end TopCat.Sheaf

namespace TopologicalSpace

/-- An `n`-flag `Y ⊇ Y_{-1} ⊇ ⋯ ⊇ Y_{-n}` of closed subsets of `Y`, indexed by `ℤ` with
`Y_p = Y` for `p ≥ 0` and `Y_p = ∅` for `p < -n`.
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
algebraic maps*, §2.4, unnumbered.
Catalogue: rt-con-n-flags-flag-filtration-cohomology. -/
structure ClosedFlag (Y : Type*) [TopologicalSpace Y] (n : ℕ) where
  /-- The closed subset `Y_p`. -/
  toFun : ℤ → Closeds Y
  monotone' : Monotone toFun
  eq_top_of_nonneg : ∀ p, 0 ≤ p → toFun p = ⊤
  eq_bot_of_lt : ∀ p, p < -(n : ℤ) → toFun p = ⊥

/-- The flag filtration `F^p H(Y, K) = Ker{H(Y, K) → H(Y_{p-1}, K|_{Y_{p-1}})}`, for `R` the
cohomology `Z ↦ H^j(Z, K|_Z)` of closed subsets with its restriction maps.
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
algebraic maps*, §2.4, unnumbered.
Catalogue: rt-con-n-flags-flag-filtration-cohomology. -/
noncomputable def ClosedFlag.filtration {Y : Type*} [TopologicalSpace Y] {n : ℕ}
    {A : Type*} [Category* A] [Abelian A] (F : ClosedFlag Y n) (R : (Closeds Y)ᵒᵖ ⥤ A)
    (p : ℤ) : Subobject (R.obj (op ⊤)) :=
  kernelSubobject (R.map (homOfLE (le_top : F.toFun (p - 1) ≤ ⊤)).op)

end TopologicalSpace

/-- A bigraded module with two operators: the perverse cohomology groups `H^a_b(X)` of `f : X → Y`
as the pieces of a bigrading of `M = ⊕ H^a_b(X)`, with the cup products `η` (relatively ample on
`X`) and `L` (ample pulled back from `Y`) of bidegrees `(2, 2)` and `(2, 0)`. The structure holds
the data alone: what is known of the two cup products is `BigradedLefschetzModule.HardLefschetz`.
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
algebraic maps*, Theorem 3.3.1.(7), display.
Catalogue: rt-def-generalized-primitive-subspaces-p-j-i. -/
structure BigradedLefschetzModule (k M : Type*) [CommRing k] [AddCommGroup M] [Module k M] where
  /-- The piece `H^a_b(X)`. -/
  piece : ℤ → ℤ → Submodule k M
  isInternal : DirectSum.IsInternal fun ab : ℤ × ℤ => piece ab.1 ab.2
  /-- Cup product with `η`. -/
  eta : Module.End k M
  /-- Cup product with `L`. -/
  lef : Module.End k M
  map_eta_le : ∀ a b, (piece a b).map eta ≤ piece (a + 2) (b + 2)
  map_lef_le : ∀ a b, (piece a b).map lef ≤ piece (a + 2) b

namespace BigradedLefschetzModule

variable {k M : Type*} [CommRing k] [AddCommGroup M] [Module k M]

/-- The hard Lefschetz theorems for the perverse cohomology groups, `n = dim X`: the cup products
`η` and `L` commute, and `η^i : H^a_{-i} → H^{a+2i}_i` and `L^j : H^{n+b-j}_b → H^{n+b+j}_b` are
isomorphisms for `i, j ≥ 0`. As `H^a_b(X)` is the cohomology of `pH^b(f_*ℚ_X[n])` in degree
`a - n - b`, the second map is `L^j : H^{-j}(Y, pH^b(f_*ℚ_X[n])) → H^j(Y, pH^b(f_*ℚ_X[n]))`.
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
algebraic maps*, Theorem 3.3.1.(5).
Catalogue: rt-def-generalized-primitive-subspaces-p-j-i. -/
structure HardLefschetz (D : BigradedLefschetzModule k M) (n : ℕ) : Prop where
  commute : Commute D.eta D.lef
  bijOn_eta (i : ℕ) (a : ℤ) : Set.BijOn ⇑(D.eta ^ i) (D.piece a (-i)) (D.piece (a + 2 * i) i)
  bijOn_lef (j : ℕ) (b : ℤ) :
    Set.BijOn ⇑(D.lef ^ j) (D.piece (n + b - j) b) (D.piece (n + b + j) b)

/-- The generalized primitive subspace `P^{-j}_{-i} = Ker η^{i+1} ∩ Ker L^{j+1} ⊆ H^{n-i-j}_{-i}(X)`
for `i, j ≥ 0`, and `0` otherwise (`n = dim X`), where the hard Lefschetz theorems hold.
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
algebraic maps*, Theorem 3.3.1.(7), display.
Catalogue: rt-def-generalized-primitive-subspaces-p-j-i. -/
def generalizedPrimitive {D : BigradedLefschetzModule k M} {n : ℕ} (_h : D.HardLefschetz n)
    (i j : ℤ) : Submodule k M :=
  if 0 ≤ i ∧ 0 ≤ j then
    D.piece (n - i - j) (-i) ⊓ LinearMap.ker (D.eta ^ (i.toNat + 1)) ⊓
      LinearMap.ker (D.lef ^ (j.toNat + 1))
  else ⊥

end BigradedLefschetzModule

/-- The Lefschetz form `S^H(a, b) = ∫_X c₁(H)^i ∪ a ∪ b` on `H^{n-i}(X)`, `X` of dimension `n`,
for `𝒜 d = H^d(X)` in the cohomology ring `A`, `integral = deg([X] ∩ -)` and `h = c₁(H)`.
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
algebraic maps*, §1.1, unnumbered, p. 5.
Catalogue: rt-con-lefschetz-bilinear-form-s-h. -/
def LinearMap.BilinForm.lefschetz {k A : Type*} [CommRing k] [Ring A] [Algebra k A]
    (𝒜 : ℕ → Submodule k A) (integral : A →ₗ[k] k) (h : A) (n i : ℕ) :
    LinearMap.BilinForm k (𝒜 (n - i)) :=
  ((LinearMap.mul k A).compl₁₂ (LinearMap.mulLeft k (h ^ i) ∘ₗ (𝒜 (n - i)).subtype)
    (𝒜 (n - i)).subtype).compr₂ integral
