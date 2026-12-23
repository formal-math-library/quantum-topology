import Canon.AlgebraicTopology.Spectrum.Symmetric.GradedHom
import Canon.AlgebraicTopology.Spectrum.Symmetric.NaiveHomotopyGroups
import Canon.AlgebraicTopology.Spectrum.Symmetric.SuspensionSpectrum
import Mathlib.Algebra.DirectSum.Ring
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.Topology.Homotopy.HomotopyGroup

open CategoryTheory MonoidalCategory OnePoint Topology

noncomputable section

universe w v v' u u'

namespace SymmetricSpectrum.SymmetricSpherePairingData

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] [MonoidalCategory D]
  {S : HomotopySetting.{w} C} {L : C ⥤ D} [L.IsLocalization S.stableEquivalence]
  [SymmetricCategory D] (P : SymmetricSpherePairingData S L)

/-- The graded coefficient group `[S, E]_n = SHC(Sⁿ ∧^L 𝕊, E)` of a homotopy ring spectrum.
See more: Schwede, Symmetric spectra, §4.1, unnumbered, p. 254.
Catalogue: ht-con-coefficient-ring-of-a-ring-spectrum. -/
abbrev coefficientRing (_P : SymmetricSpherePairingData S L) (E : D) (n : ℤ) : Type v' :=
  S.gradedHom L n (𝟙_ D) E

/-- The product `[S, E]_m × [S, E]_n → [S, E]_{m+n}`, `x · y = µ ∘ (x ∧ y)`, `∧` the graded smash
pairing (4.7) and `𝕊 ≅ 𝕊 ∧^L 𝕊`.
See more: Schwede, Symmetric spectra, §4.1, unnumbered, p. 254.
Catalogue: ht-con-coefficient-ring-of-a-ring-spectrum. -/
def coeffMul (E : D) [MonObj E] {m n : ℤ} (x : P.coefficientRing E m)
    (y : P.coefficientRing E n) : P.coefficientRing E (m + n) :=
  (S.sphereObj L (m + n) ◁ (λ_ (𝟙_ D)).inv) ≫ P.gradedSmash x y ≫ MonObj.mul

/-- The unit `ι ∈ [S, E]_0`: `S⁰ ∧^L 𝕊 = γ𝕊 ∧^L 𝕊 ≅ 𝕊 → E`.
See more: Schwede, Symmetric spectra, §4.1, unnumbered, p. 254.
Catalogue: ht-con-coefficient-ring-of-a-ring-spectrum. -/
instance coefficientRingGOne (E : D) [MonObj E] : GradedMonoid.GOne (P.coefficientRing E) where
  one := (P.unitIso.hom ▷ 𝟙_ D) ≫ (λ_ (𝟙_ D)).hom ≫ MonObj.one

/-- The graded multiplication of `[S, E]_*` is `coeffMul`.
See more: Schwede, Symmetric spectra, §4.1, unnumbered, p. 254.
Catalogue: ht-con-coefficient-ring-of-a-ring-spectrum. -/
instance coefficientRingGMul (E : D) [MonObj E] : GradedMonoid.GMul (P.coefficientRing E) where
  mul := fun x y => P.coeffMul E x y

variable [Preadditive D] [MonoidalPreadditive D]

/-- The summand `π_{2n}(A) ≅ [S, A]_{2n}` of the even homotopy ring.
See more: Lurie, Elliptic cohomology II, §4, prose, p. 162.
Catalogue: ht-def-even-homotopy-ring-of-a-ring-spectrum. -/
abbrev evenPart (A : D) (n : ℤ) : Type v' := P.coefficientRing A (2 * n)

/-- The product `π_{2m} A × π_{2n} A → π_{2(m+n)} A` induced by the ring structure.
See more: Lurie, Elliptic cohomology II, §4, prose, p. 162.
Catalogue: ht-def-even-homotopy-ring-of-a-ring-spectrum. -/
def evenMul (A : D) [MonObj A] {m n : ℤ} (x : P.evenPart A m) (y : P.evenPart A n) :
    P.evenPart A (m + n) :=
  (eqToHom (congrArg (S.sphereObj L) (mul_add 2 m n)) ▷ 𝟙_ D) ≫ P.coeffMul A x y

/-- The unit of `πev(A)` in `π_0 A`.
See more: Lurie, Elliptic cohomology II, §4, prose, p. 162.
Catalogue: ht-def-even-homotopy-ring-of-a-ring-spectrum. -/
instance evenPartGOne (A : D) [MonObj A] : GradedMonoid.GOne (P.evenPart A) where
  one := (eqToHom (congrArg (S.sphereObj L) (mul_zero 2)) ▷ 𝟙_ D) ≫
    (GradedMonoid.GOne.one : P.coefficientRing A 0)

/-- See more: Lurie, Elliptic cohomology II, §4, prose, p. 162.
Catalogue: ht-def-even-homotopy-ring-of-a-ring-spectrum. -/
instance evenPartSemiring (A : D) [MonObj A] :
    DirectSum.GNonUnitalNonAssocSemiring (P.evenPart A) where
  mul := fun x y => P.evenMul A x y
  mul_zero _ := by
    simp only [evenMul, whiskerRight_id, coeffMul, gradedSmash, whiskerRight_tensor,
      Category.assoc, MonoidalPreadditive.tensor_zero, Limits.comp_zero, Limits.zero_comp]
  zero_mul _ := by
    simp only [evenMul, whiskerRight_id, coeffMul, gradedSmash, whiskerRight_tensor,
      Category.assoc, MonoidalPreadditive.zero_tensor, Limits.comp_zero, Limits.zero_comp]
  mul_add _ _ _ := by
    simp only [evenMul, whiskerRight_id, coeffMul, gradedSmash, whiskerRight_tensor,
      Category.assoc, MonoidalPreadditive.tensor_add, Preadditive.comp_add, Preadditive.add_comp,
      triangle_assoc_comp_left_inv_assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc]
  add_mul _ _ _ := by
    simp only [evenMul, whiskerRight_id, coeffMul, gradedSmash, whiskerRight_tensor,
      Category.assoc, MonoidalPreadditive.add_tensor, Preadditive.comp_add, Preadditive.add_comp,
      triangle_assoc_comp_left_inv_assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc]

/-- The even homotopy ring `πev(A) = ⨁_{n ∈ ℤ} π_{2n}(A)` of a homotopy commutative ring spectrum,
with the multiplication induced by that of `A`.
See more: Lurie, Elliptic cohomology II, §4, prose, p. 162.
Catalogue: ht-def-even-homotopy-ring-of-a-ring-spectrum. -/
abbrev evenHomotopyRing (A : D) [MonObj A] [IsCommMonObj A] : Type v' :=
  DirectSum ℤ (P.evenPart A)

end SymmetricSpectrum.SymmetricSpherePairingData

namespace SymmetricSpectrum

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The input of the pentagon obstruction: a point-set multiplication `µ̄ : E ∧ E → E` (lifting `µ`
for `E` flat and a flat fibrant Ω-spectrum) and a homotopy `H : I₊ ∧ E ∧ E ∧ E → E` from
`µ̄ ∘ (µ̄ ∧ E)` to `µ̄ ∘ (E ∧ µ̄)`. `I₊ ∧ X` is `cyl ⊗ X` for a cylinder object of the unit
relative to a class `W` of weak equivalences: ends `i₀, i₁ : 𝕊 → cyl` and a projection
`p : cyl → 𝕊` in `W` with `p ∘ i₀ = 1 = p ∘ i₁` (`Σ^∞I₊ → 𝕊`, `W` the stable equivalences).
See more: Schwede, Symmetric spectra, Remark 4.14, p. 254.
Catalogue: ht-con-pentagon-obstruction-to-rigidifying-a-homotopy-ring-spectrum. -/
structure PentagonInput (W : MorphismProperty C) (E : C) where
  /-- The cylinder `Σ^∞I₊`. -/
  cyl : C
  /-- The end `0` of the cylinder. -/
  i₀ : 𝟙_ C ⟶ cyl
  /-- The end `1` of the cylinder. -/
  i₁ : 𝟙_ C ⟶ cyl
  /-- The projection `p : Σ^∞I₊ → 𝕊` collapsing the interval. -/
  proj : cyl ⟶ 𝟙_ C
  /-- The end `0` is a section of the projection. -/
  i₀_proj : i₀ ≫ proj = 𝟙 _
  /-- The end `1` is a section of the projection. -/
  i₁_proj : i₁ ≫ proj = 𝟙 _
  /-- The projection is a weak equivalence. -/
  proj_mem : W proj
  /-- The point-set multiplication `µ̄`. -/
  mul : E ⊗ E ⟶ E
  /-- The associativity homotopy `H`. -/
  homotopy : cyl ⊗ ((E ⊗ E) ⊗ E) ⟶ E
  /-- `H` starts at `µ̄ ∘ (µ̄ ∧ E)`. -/
  homotopy_zero : (i₀ ▷ _) ≫ homotopy = (λ_ _).hom ≫ (mul ▷ E) ≫ mul
  /-- `H` ends at `µ̄ ∘ (E ∧ µ̄)`. -/
  homotopy_one : (i₁ ▷ _) ≫ homotopy = (λ_ _).hom ≫ (α_ E E E).hom ≫ (E ◁ mul) ≫ mul

/-- The pentagon map `Ω : P₊ ∧ E^{∧4} → E` as its five edges `I₊ ∧ E^{∧4} → E`:
`((ab)c)d → (a(bc))d → a((bc)d) → a(b(cd))` and `((ab)c)d → (ab)(cd) → a(b(cd))`. Its class,
up to the source's unspecified indeterminacy, is the first obstruction to rigidifying `E`.
See more: Schwede, Symmetric spectra, Remark 4.14, p. 254.
Catalogue: ht-con-pentagon-obstruction-to-rigidifying-a-homotopy-ring-spectrum. -/
def pentagonObstruction {W : MorphismProperty C} {E : C} (A : PentagonInput W E) :
    Fin 5 → (A.cyl ⊗ (((E ⊗ E) ⊗ E) ⊗ E) ⟶ E) :=
  ![(α_ _ _ _).inv ≫ (A.homotopy ▷ E) ≫ A.mul,
    (A.cyl ◁ ((α_ E E E).hom ▷ E ≫ (E ◁ A.mul) ▷ E)) ≫ A.homotopy,
    (A.cyl ◁ ((α_ E E E).hom ▷ E ≫ (α_ E (E ⊗ E) E).hom)) ≫ (α_ _ _ _).inv ≫ ((β_ _ _).hom ▷ _) ≫
      (α_ _ _ _).hom ≫ (E ◁ A.homotopy) ≫ A.mul,
    (A.cyl ◁ ((A.mul ▷ E) ▷ E)) ≫ A.homotopy,
    (A.cyl ◁ ((α_ (E ⊗ E) E E).hom ≫ ((E ⊗ E) ◁ A.mul))) ≫ A.homotopy]

end SymmetricSpectrum

namespace SymmetricSpectrum.LevelSetting

variable {C : Type u} [Category.{v} C] {S : HomotopySetting.{w} C} (P : LevelSetting S)

/-- The `M`-fixed classes `(π̂_k X)^{(0)} = {x ∈ π̂_k X | f · x = x for all f ∈ M}`.
See more: Schwede, Symmetric spectra, Exercise E.I.67, p. 213.
Catalogue: ht-con-graded-ring-of-m-fixed-naive-homotopy-classes-of-a-symmetric. -/
def mFixed (k : ℤ) (X : C) : Submodule ℤ (P.homotopy k X).naive :=
  ⨅ f, LinearMap.ker ((P.action k X).ρ f - LinearMap.id)

end SymmetricSpectrum.LevelSetting

namespace SymmetricSpectrum

/-- The intertwining isomorphism `τ_{m,n}[f] = (−1)^{mn} [Ωⁿ(χ_{n,m}) ∘ f]` on
`π_{k+m}(Ωⁿ X_{n+m}) = π_{d+2}(X_{n+m}) = π_{k+n}(Ωᵐ X_{m+n})`, `k + m + n = d + 2`.
See more: Schwede, Symmetric spectra, p. 67, unnumbered (before Proposition 4.20).
Catalogue: ht-con-intertwining-isomorphism-m-n. -/
def intertwining (X : SymmetricSpectrum.{u}) (n m d : ℕ)
    (x : HomotopyGroup (Fin (d + 2)) (X.X (n + m)) (X.base (n + m))) :
    HomotopyGroup (Fin (d + 2)) (X.X (n + m)) (X.base (n + m)) :=
  let e := X.act (n + m) (Equiv.Perm.blockShuffle n m)
  let y : HomotopyGroup (Fin (d + 2)) (X.X (n + m)) (X.base (n + m)) :=
    Quotient.map (fun p : GenLoop (Fin (d + 2)) (X.X (n + m)) (X.base (n + m)) =>
      (⟨(ContinuousMap.mk e e.continuous).comp p.1, fun t ht =>
        (congrArg e (p.2 t ht)).trans (X.act_base _ _)⟩ :
          GenLoop (Fin (d + 2)) (X.X (n + m)) (X.base (n + m))))
      (fun _ _ h => ContinuousMap.HomotopicRel.comp_continuousMap h _) x
  y ^ ((-1 : ℤ) ^ (m * n))

end SymmetricSpectrum

namespace CategoryTheory

/-- A T-category: objects `ob`, compactly generated weak Hausdorff based spaces `J(i, j)`, based
composition `J(i, j) ∧ J(j, k) → J(i, k)` given as a map on the product (continuous on the
k-ified product, the basepoint absorbing), associative with two-sided units.
See more: Schwede, Symmetric spectra, Definition 7.39, p. 169.
Catalogue: ht-def-topologically-enriched-category-2. -/
structure BasedTopCategory where
  /-- The objects. -/
  ob : Type u
  /-- The morphism spaces `J(i, j)`. -/
  Hom : ob → ob → Type u
  /-- The topology of `J(i, j)`. -/
  [top : ∀ i j, TopologicalSpace (Hom i j)]
  /-- `J(i, j)` is compactly generated. -/
  cg : ∀ i j, CompactlyGeneratedSpace (Hom i j)
  /-- `J(i, j)` is weak Hausdorff: images of compact Hausdorff spaces are closed. -/
  wh : ∀ i j (K : CompHaus.{u}) (f : C(K, Hom i j)), IsClosed (Set.range f)
  /-- The basepoint of `J(i, j)`. -/
  base : ∀ i j, Hom i j
  /-- Composition `J(i, j) ∧ J(j, k) → J(i, k)` of the based topologically enriched category. -/
  comp : ∀ {i j k}, Hom i j → Hom j k → Hom i k
  /-- Composition is continuous on the k-ified product. -/
  kcont_comp : ∀ i j k, KContinuous.{u} fun p : Hom i j × Hom j k => comp p.1 p.2
  /-- The basepoint absorbs in the first variable. -/
  base_comp : ∀ {i j k} (g : Hom j k), comp (base i j) g = base i k
  /-- The basepoint absorbs in the second variable. -/
  comp_base : ∀ {i j k} (f : Hom i j), comp f (base j k) = base i k
  /-- The identity `S⁰ → J(i, i)`. -/
  id : ∀ i, Hom i i
  /-- Left unit law. -/
  id_comp : ∀ {i j} (f : Hom i j), comp (id i) f = f
  /-- Right unit law. -/
  comp_id : ∀ {i j} (f : Hom i j), comp f (id j) = f
  /-- Associativity. -/
  assoc : ∀ {i j k l} (f : Hom i j) (g : Hom j k) (h : Hom k l),
    comp (comp f g) h = comp f (comp g h)

attribute [instance] BasedTopCategory.top

end CategoryTheory

namespace SymmetricRingSpectrum

variable (R : SymmetricRingSpectrum.{u})

/-- The relation presenting `ΣR(n, m) = Σₘ⁺ ∧_{1×Σ_{m−n}} R_{m−n}` (a point if `m < n`) on
`∐_{τ ∈ Σₘ} R_{m−n}`: `τ(1 × σ) ∧ y ~ τ ∧ σy`, `τ ∧ * ~ τ' ∧ *`, and all points if `m < n`.
See more: Schwede, Symmetric spectra, Exercise E.IV.1, p. 409.
Catalogue: ht-con-based-topological-category-r-of-a-symmetric-ring-spectrum. -/
inductive SigmaRel (n m : ℕ) : (Σ _ : Equiv.Perm (Fin m), R.R (m - n)) →
    (Σ _ : Equiv.Perm (Fin m), R.R (m - n)) → Prop
  /-- Balancing over `1 × Σ_{m−n}`: `τ(1 × σ) ∧ y ~ τ ∧ σy`. -/
  | balance (h : n + (m - n) = m) (τ : Equiv.Perm (Fin m)) (σ : Equiv.Perm (Fin (m - n)))
      (y : R.R (m - n)) : SigmaRel n m
        ⟨τ * (finCongr h).permCongr (Equiv.Perm.blockSum n (m - n) (1, σ)), y⟩ ⟨τ, R.act _ σ y⟩
  /-- The smash collapses `Σₘ⁺ ∧ ∗`: `τ ∧ ∗ ~ τ' ∧ ∗`. -/
  | base (τ τ' : Equiv.Perm (Fin m)) : SigmaRel n m ⟨τ, R.base _⟩ ⟨τ', R.base _⟩
  /-- `ΣR(n, m)` is a one-point space if `m < n`: all points are identified. -/
  | point (h : m < n) (x x') : SigmaRel n m x x'

/-- The based space `ΣR(n, m)` (quotient topology), based at the class of `∗`.
See more: Schwede, Symmetric spectra, Exercise E.IV.1, p. 409.
Catalogue: ht-con-based-topological-category-r-of-a-symmetric-ring-spectrum. -/
def sigmaHom (n m : ℕ) : Type u := Quot (R.SigmaRel n m)

/-- The quotient topology on `ΣR(n, m)`.
See more: Schwede, Symmetric spectra, Exercise E.IV.1, p. 409.
Catalogue: ht-con-based-topological-category-r-of-a-symmetric-ring-spectrum. -/
instance (n m : ℕ) : TopologicalSpace (R.sigmaHom n m) :=
  inferInstanceAs (TopologicalSpace (Quot _))

/-- The basepoint `[1 ∧ ∗]` of `ΣR(n, m)`.
See more: Schwede, Symmetric spectra, Exercise E.IV.1, p. 409.
Catalogue: ht-con-based-topological-category-r-of-a-symmetric-ring-spectrum. -/
def sigmaBase (n m : ℕ) : R.sigmaHom n m := Quot.mk _ ⟨1, R.base _⟩

/-- The identity `[1 ∧ 1] ∈ ΣR(n, n) = Σₙ⁺ ∧ R₀`, `1 = ι₀(0)` the unit of `R₀`.
See more: Schwede, Symmetric spectra, Exercise E.IV.1, p. 409.
Catalogue: ht-con-based-topological-category-r-of-a-symmetric-ring-spectrum. -/
def sigmaId (n : ℕ) : R.sigmaHom n n :=
  Quot.mk _ ⟨1, cast (congrArg R.R (Nat.sub_self n).symm) (R.ι₀ ((0 : Fin 0 → ℝ) : sphere 0))⟩

/-- Composition on representatives: `[γ ∧ y] ∈ ΣR(n, m)`, `[τ ∧ z] ∈ ΣR(m, k)` give
`[τ(γ × 1) ∧ µ(y ∧ z)] ∈ ΣR(n, k)` (the basepoint unless `n ≤ m ≤ k`).
See more: Schwede, Symmetric spectra, Exercise E.IV.1, p. 409.
Catalogue: ht-con-based-topological-category-r-of-a-symmetric-ring-spectrum. -/
def sigmaCompRep {n m k : ℕ} (x : Σ _ : Equiv.Perm (Fin m), R.R (m - n))
    (z : Σ _ : Equiv.Perm (Fin k), R.R (k - m)) : R.sigmaHom n k :=
  if h : n ≤ m ∧ m ≤ k then Quot.mk _
    ⟨z.1 * (finCongr (by omega : m + (k - m) = k)).permCongr
        (Equiv.Perm.blockSum m (k - m) (x.1, 1)),
      R.μ (m - n) (k - m) (k - n) (by omega) x.2 z.2⟩
  else R.sigmaBase n k

/-- The composition `ΣR(n, m) × ΣR(m, k) → ΣR(n, k)`, defined by applying `sigmaCompRep` to
chosen representatives of the two classes; independence of the choice is Exercise E.IV.1.
See more: Schwede, Symmetric spectra, Exercise E.IV.1, p. 409.
Catalogue: ht-con-based-topological-category-r-of-a-symmetric-ring-spectrum. -/
def sigmaComp {n m k : ℕ} (x : R.sigmaHom n m) (z : R.sigmaHom m k) : R.sigmaHom n k :=
  R.sigmaCompRep (Quot.out x) (Quot.out z)

end SymmetricRingSpectrum
