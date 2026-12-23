import Canon.AlgebraicTopology.Operad.Bimodule

universe u

open CategoryTheory Opposite Simplicial
open scoped BigOperators

namespace SigmaObject

/-- The right-nested composition power `A^{∘s} ∘ N = A ∘ (A ∘ (⋯ ∘ (A ∘ N)))`, `s` factors `A`.
See more: Rezk, Notes on the Hopkins–Miller theorem, §23.4, unnumbered.
Catalogue: ht-con-bar-construction-7. -/
def iterComposition (A N : SigmaObject.{u}) : ℕ → SigmaObject.{u} := fun s ↦
  match s with
  | 0 => N
  | s + 1 => A.composition (iterComposition A N s)

/-- `φ` is the face `j + 1` of `P ∘ A^{∘(s+1)} ∘ N → P ∘ A^{∘s} ∘ N`: for `s = 0` it is `P ∘ ℓ_N`;
otherwise `P ∘ ψ`, `ψ` the face `j` of `A ∘ A^{∘s} ∘ N` (face `0` the contraction by `μ`).
See more: Rezk, Notes on the Hopkins–Miller theorem, §23.4, unnumbered.
Catalogue: ht-con-bar-construction-7. -/
def IsBarFaceSucc {A N : SigmaObject.{u}} (μ : A.composition A ⟶ A) (ℓN : A.composition N ⟶ N) :
    ∀ (P : SigmaObject.{u}) (s : ℕ) (_j : Fin (s + 1)),
      (P.composition (iterComposition A N (s + 1)) ⟶ P.composition (iterComposition A N s)) →
        Prop := fun P s j φ ↦
  match P, s, j, φ with
  | _, 0, _, φ => φ = compositionMap (𝟙 _) ℓN
  | _, s + 1, j, φ => ∃ ψ : A.composition (iterComposition A N (s + 1)) ⟶
      A.composition (iterComposition A N s), φ = compositionMap (𝟙 _) ψ ∧
      Fin.cases (AssocLaw (R := iterComposition A N s) μ (𝟙 _) (𝟙 _) ψ)
        (fun j' ↦ IsBarFaceSucc μ ℓN A s j' ψ) j

/-- `φ` is the face `i` of `P ∘ A^{∘(s+1)} ∘ N → P ∘ A^{∘s} ∘ N` for `ρ : P ∘ A → P`: for `i = 0`
it contracts `P ∘ A` by `ρ` (`[[p; a]; t] = [p; [aᵢ; tᵢ]]` up to block reindexing, `AssocLaw`);
otherwise it is `IsBarFaceSucc` (`μ` in the middle, `ℓ_N` last).
See more: Rezk, Notes on the Hopkins–Miller theorem, §23.4, unnumbered.
Catalogue: ht-con-bar-construction-7. -/
def IsBarFace {A N : SigmaObject.{u}} (μ : A.composition A ⟶ A) (ℓN : A.composition N ⟶ N)
    (P : SigmaObject.{u}) (ρ : P.composition A ⟶ P) (s : ℕ) (i : Fin (s + 2))
    (φ : P.composition (iterComposition A N (s + 1)) ⟶ P.composition (iterComposition A N s)) :
    Prop :=
  Fin.cases (AssocLaw (R := iterComposition A N s) ρ (𝟙 _) (𝟙 _) φ)
    (fun j ↦ IsBarFaceSucc μ ℓN P s j φ) i

/-- `φ : P ∘ A^{∘s} ∘ N → P ∘ A^{∘(s+1)} ∘ N` inserts the unit `η` after `P`:
`[p; t₁, …, tₖ] ↦ [p; [η; t₁], …, [η; tₖ]]` on generators.
See more: Rezk, Notes on the Hopkins–Miller theorem, §23.4, unnumbered.
Catalogue: ht-con-bar-construction-7. -/
def IsUnitInsertion {A N : SigmaObject.{u}} (η : unit ⟶ A) (P : SigmaObject.{u}) (s : ℕ)
    (φ : P.composition (iterComposition A N s) ⟶ P.composition (iterComposition A N (s + 1))) :
    Prop :=
  ∀ {k : ℕ} (js : Fin k → ℕ) (p : P.obj k) (t : ∀ i, (iterComposition A N s).obj (js i)),
    φ.app _ (compositionMk js p t (.refl _)) =
      compositionMk (D := A.composition (iterComposition A N s)) js p (fun i ↦
        compositionMk (fun _ : Fin 1 ↦ js i) (η.app 1 ⟨⟨⟩, rfl⟩) (fun _ ↦ t i)
          ((Equiv.uniqueSigma fun _ : Fin 1 ↦ Fin (js i)).symm.trans finSigmaFinEquiv).symm)
        (.refl _)

/-- `φ` is the degeneracy `j + 1` of `P ∘ A^{∘s} ∘ N → P ∘ A^{∘(s+1)} ∘ N`: `P ∘ ψ`, `ψ` the
degeneracy `j` of `A ∘ A^{∘(s-1)} ∘ N` (degeneracy `0` the unit insertion).
See more: Rezk, Notes on the Hopkins–Miller theorem, §23.4, unnumbered.
Catalogue: ht-con-bar-construction-7. -/
def IsBarDegeneracySucc {A N : SigmaObject.{u}} (η : unit ⟶ A) :
    ∀ (P : SigmaObject.{u}) (s : ℕ) (_j : Fin s),
      (P.composition (iterComposition A N s) ⟶ P.composition (iterComposition A N (s + 1))) →
        Prop := fun P s j φ ↦
  match P, s, j, φ with
  | _, 0, j, _ => j.elim0
  | _, s + 1, j, φ => ∃ ψ : A.composition (iterComposition A N s) ⟶
      A.composition (iterComposition A N (s + 1)), φ = compositionMap (𝟙 _) ψ ∧
      Fin.cases (IsUnitInsertion η A s ψ) (fun j' ↦ IsBarDegeneracySucc η A s j' ψ) j

/-- `φ` is the degeneracy `i` of `P ∘ A^{∘s} ∘ N → P ∘ A^{∘(s+1)} ∘ N`: the unit insertion after
`P` for `i = 0`, otherwise `IsBarDegeneracySucc`.
See more: Rezk, Notes on the Hopkins–Miller theorem, §23.4, unnumbered.
Catalogue: ht-con-bar-construction-7. -/
def IsBarDegeneracy {A N : SigmaObject.{u}} (η : unit ⟶ A) (P : SigmaObject.{u}) (s : ℕ)
    (i : Fin (s + 1))
    (φ : P.composition (iterComposition A N s) ⟶ P.composition (iterComposition A N (s + 1))) :
    Prop :=
  Fin.cases (IsUnitInsertion η P s φ) (fun j ↦ IsBarDegeneracySucc η P s j φ) i

/-- The *bar construction* `B(M, A, N)` of a right `A`-module `M` and a left `A`-module `N` (here
`A`-bimodules): a simplicial Σ-object with `B_s ≅ M ∘ A^{∘s} ∘ N`, face `0` the right action of
`A` on `M`, the middle faces `μ`, the last face the left action on `N`, degeneracies the unit `η`;
each `B_s` an `A`-bimodule, `A` acting on `M` on the left and on `N` (through `rightT`) on the
right.
See more: Rezk, Notes on the Hopkins–Miller theorem, §23.4, unnumbered.
Catalogue: ht-con-bar-construction-7. -/
structure BarConstruction {A M N : SigmaObject.{u}} {hA : A.CompMonoid} (BM : hA.Bimodule M)
    (BN : hA.Bimodule N) where
  /-- The simplicial Σ-object `B(M, A, N)`. -/
  X : SimplicialObject SigmaObject.{u}
  /-- The identification `B_s ≅ M ∘ A^{∘s} ∘ N` of each level. -/
  iso : ∀ s : ℕ, X _⦋s⦌ ≅ M.composition (iterComposition A N s)
  face : ∀ (s : ℕ) (i : Fin (s + 2)),
    IsBarFace hA.mul BN.left M BM.right s i ((iso (s + 1)).inv ≫ X.δ i ≫ (iso s).hom)
  degeneracy : ∀ (s : ℕ) (i : Fin (s + 1)),
    IsBarDegeneracy hA.one M s i ((iso s).inv ≫ X.σ i ≫ (iso (s + 1)).hom)
  /-- The `A`-bimodule structure of the level `B_s`. -/
  bimod : ∀ s : ℕ, hA.Bimodule (X _⦋s⦌)
  /-- The right action `(A^{∘s} ∘ N) ∘ A → A^{∘s} ∘ N`, `r_N` pushed inward. -/
  rightT : ∀ s : ℕ, (iterComposition A N s).composition A ⟶ iterComposition A N s
  rightT_zero : rightT 0 = BN.right
  rightT_succ : ∀ s : ℕ,
    AssocLaw (P := A) (Q := iterComposition A N s) (𝟙 _) (rightT (s + 1)) (rightT s) (𝟙 _)
  left_spec : ∀ s : ℕ, AssocLaw (R := iterComposition A N s) BM.left (𝟙 _) (𝟙 _)
    (compositionMap (𝟙 A) (iso s).inv ≫ (bimod s).left ≫ (iso s).hom)
  right_spec : ∀ s : ℕ, AssocLaw (P := M) (𝟙 _)
    (compositionMap (iso s).inv (𝟙 A) ≫ (bimod s).right ≫ (iso s).hom) (rightT s) (𝟙 _)

namespace CompMonoid

variable {A : SigmaObject.{u}}

/-- The operad `A` as an `A`-bimodule, both actions the multiplication `μ`.
See more: Rezk, Notes on the Hopkins–Miller theorem, §23.4, unnumbered.
Catalogue: ht-con-bar-construction-7. -/
def regularBimodule (hA : A.CompMonoid) : hA.Bimodule A where
  left := hA.mul
  right := hA.mul
  left_one := hA.one_mul
  right_one := hA.mul_one
  left_assoc := hA.mul_assoc
  right_assoc := hA.mul_assoc
  left_right := hA.mul_assoc

/-- The *bar resolution* `B(A, A, A) → A`: the bar construction of the regular bimodule with its
augmentation `ε`, equal to `μ : A ∘ A → A` on `B₀`.
See more: Rezk, Notes on the Hopkins–Miller theorem, §23.4, unnumbered.
Catalogue: ht-con-bar-construction-7. -/
structure BarResolution (hA : A.CompMonoid) extends
    BarConstruction hA.regularBimodule hA.regularBimodule where
  /-- The augmentation `B(A, A, A) → A`. -/
  ε : X ⟶ (SimplicialObject.const _).obj A
  ε_zero : (iso 0).inv ≫ ε.app (op ⦋0⦌) = hA.mul

/-- A *map of operads* `A → B` from a `∘`-monoid to an operad in `Top`: a map of Σ-objects sending
`η` to `1` and `μ[a; b₁, …, bₖ]` to `a{b₁, …, bₖ}`.
See more: Rezk, Notes on the Hopkins–Miller theorem, §23.4, unnumbered.
Catalogue: ht-def-hochschild-cohomology-3. -/
structure OperadHom (hA : A.CompMonoid) (B : UnreducedOperad.{u}) where
  /-- The underlying map of Σ-objects `A → B`. -/
  toHom : A ⟶ B.toSigmaObject
  map_one : toHom.app 1 (hA.one.app 1 ⟨⟨⟩, rfl⟩) = B.one
  map_mul : ∀ {k : ℕ} (js : Fin k → ℕ) (a : A.obj k) (b : ∀ i, A.obj (js i)),
    toHom.app _ (hA.mul.app _ (compositionMk js a b (.refl _))) =
      B.comp js (toHom.app k a) fun i ↦ toHom.app _ (b i)

/-- A *Hochschild cochain* on an `A`-bimodule `X` over `B` (structure map `f ∘ ε`) with values in
a coefficient system `p : N → B`: a map of Σ-objects `g : X → N` over `B` that is a map of
`A`-bimodules, `N` acting through `z ∘ f` (`z` the zero section): `g ℓ[a; x] = (z f a){g xᵢ}` and
`g r[x; a] = (g x){z f aᵢ}`.
See more: Rezk, Notes on the Hopkins–Miller theorem, §23.4, unnumbered.
Catalogue: ht-def-hochschild-cohomology-3. -/
@[ext]
structure HochschildCochain {hA : A.CompMonoid} {X : SigmaObject.{u}} (bX : hA.Bimodule X)
    (ε : X ⟶ A) {B : UnreducedOperad.{u}} (f : hA.OperadHom B) (N : B.CoefficientSystem) where
  /-- The underlying map of Σ-objects `X → N`. -/
  hom : X ⟶ N.N.toSigmaObject
  over : ∀ n x, N.p.app n (hom.app n x) = f.toHom.app n (ε.app n x)
  left_hom : ∀ {k : ℕ} (js : Fin k → ℕ) (a : A.obj k) (x : ∀ i, X.obj (js i)),
    hom.app _ (bX.left.app _ (compositionMk js a x (.refl _))) =
      N.N.comp js (N.zero.app k (f.toHom.app k a)) fun i ↦ hom.app _ (x i)
  right_hom : ∀ {k : ℕ} (js : Fin k → ℕ) (x : X.obj k) (a : ∀ i, A.obj (js i)),
    hom.app _ (bX.right.app _ (compositionMk js x a (.refl _))) =
      N.N.comp js (hom.app k x) fun i ↦ N.zero.app _ (f.toHom.app _ (a i))

/-- The *Hochschild cochain complex*: a cosimplicial abelian group `Cˢ ≃ Hom_{A-bimod/B}(B_s, N)`,
`B_• = B(A, A, A)`, whose addition is the fibrewise addition of `N` and whose cofaces and
codegeneracies are precomposition with the faces and degeneracies of `B_•`.
See more: Rezk, Notes on the Hopkins–Miller theorem, §23.4, unnumbered.
Catalogue: ht-def-hochschild-cohomology-3. -/
structure HochschildComplex {hA : A.CompMonoid} (R : hA.BarResolution) {B : UnreducedOperad.{u}}
    (f : hA.OperadHom B) (N : B.CoefficientSystem) where
  /-- The cosimplicial abelian group `C^•`. -/
  C : CosimplicialObject AddCommGrpCat.{u}
  /-- The identification of `Cˢ` with the Hochschild cochains on `B_s`. -/
  cochain : ∀ s : ℕ, C.obj ⦋s⦌ ≃ HochschildCochain (R.bimod s) (R.ε.app (op ⦋s⦌)) f N
  cochain_add : ∀ (s : ℕ) (g h : C.obj ⦋s⦌) n x, (cochain s (g + h)).hom.app n x =
    N.add ((cochain s g).hom.app n x) ((cochain s h).hom.app n x)
  cochain_map : ∀ {s t : ℕ} (θ : ⦋s⦌ ⟶ ⦋t⦌) (g : C.obj ⦋s⦌),
    (cochain t ((C.map θ).hom g)).hom = R.X.map θ.op ≫ (cochain s g).hom

/-- *Hochschild cohomology* `HHˢ(A, N) = Hˢ(Hom_{A-bimod/B}(B(A, A, A), N))` of an operad `A → B`
with coefficients in a coefficient system `N → B`, via the alternating coface complex.
See more: Rezk, Notes on the Hopkins–Miller theorem, §23.4, unnumbered.
Catalogue: ht-def-hochschild-cohomology-3. -/
noncomputable def hochschildCohomology {hA : A.CompMonoid} {R : hA.BarResolution}
    {B : UnreducedOperad.{u}} {f : hA.OperadHom B} {N : B.CoefficientSystem}
    (K : HochschildComplex R f N) (s : ℕ) : AddCommGrpCat.{u} :=
  ((AlgebraicTopology.alternatingCofaceMapComplex AddCommGrpCat.{u}).obj K.C).homology s

end CompMonoid

end SigmaObject
