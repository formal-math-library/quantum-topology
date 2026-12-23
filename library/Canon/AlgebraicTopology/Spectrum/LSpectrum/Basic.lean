import Canon.AlgebraicTopology.Spectrum.EInfinityRing.OperadAlgebra
import Mathlib.CategoryTheory.Adjunction.Mates
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
import Canon.AlgebraicTopology.Spectrum.EInfinityRing.OperadOverL

universe u v

open CategoryTheory Limits Opposite Topology
noncomputable section

namespace CoordinateFree

variable (U : Type u) [NormedAddCommGroup U] [InnerProductSpace ℝ U]

set_option hygiene false in
local notation "ℒ(" n ")" => LinearIsometrySpace (PiLp 2 fun _ : Fin n => U) U

set_option hygiene false in
local notation "𝕌" => (IndexingSet.univ : IndexingSet U)

variable {U}

/-- A map `C(j) ⋉ X^(j) → Y` is invariant if it takes the same value at `(c σ; x ∘ σ)` and at
`(c; x)` for every permutation `σ`, that is if it is defined on the orbits of `Σⱼ`. -/
def _root_.ComplementaryLemmas.SmashFamily.IsInvariant {C : SigmaObjectOverL.{u, u} U} {j : ℕ}
    {X Y : Prespectrum.{u, v} 𝕌} (θ : ComplementaryLemmas.SmashFamily (C.aug j) (fun _ => X) Y) : Prop :=
  ∀ (c : C.ops j) (σ : Equiv.Perm (Fin j)) (V : Fin j → 𝕌) W h h' (x : ∀ i, X.space (V i)),
    θ.map (C.act c σ) (fun i => V (σ i)) W h' (fun i => x (σ i)) = θ.map c V W h x

/-- A map `X₁ ∧ ⋯ ∧ Xₙ → Y` over one linear isometry `f : Uⁿ → U`, by its maps
`X₁(V₁) × ⋯ × Xₙ(Vₙ) → Y(W)`, where `W` is the image of `V₁ ⊕ ⋯ ⊕ Vₙ` under `f`. -/
structure _root_.ComplementaryLemmas.SmashMap {n : ℕ} (f : ℒ(n)) (X : Fin n → Prespectrum.{u, v} 𝕌)
    (Y : Prespectrum.{u, v} 𝕌) where
  /-- The map `X₁(V₁) × ⋯ × Xₙ(Vₙ) → Y(W)`. -/
  map : ∀ (V : Fin n → 𝕌) (W : 𝕌), W.1 = (IndexingSet.imageLevel f V).1 →
    (∀ i, (X i).space (V i)) → Y.space W

/-- The map `X₁ ∧ ⋯ ∧ Xₙ → Y` of a parameter `t` in a family `T ⋉ (X₁ ∧ ⋯ ∧ Xₙ) → Y`. -/
def _root_.ComplementaryLemmas.SmashFamily.hom {T : Type*} [TopologicalSpace T] {n : ℕ} {ξ : C(T, ℒ(n))}
    {X : Fin n → Prespectrum.{u, v} 𝕌} {Y : Prespectrum.{u, v} 𝕌}
    (θ : ComplementaryLemmas.SmashFamily ξ X Y) (t : T) : ComplementaryLemmas.SmashMap (ξ t) X Y :=
  ⟨θ.map t⟩

/-- The structure on `𝕃`-spectra (algebras over a monad `𝕃` on a class `𝒮` of spectra) used by
EKMM II: `M ∧_𝕃 N` with natural `α`, `τ` satisfying the pentagon and the hexagon; the sphere `S` and
the natural unit map `λ : S ∧_𝕃 M → M` with `λ_{M∧N} ∘ α = λ_M ∧ 1`; `F_𝕃(N, −)` right adjoint to
`− ∧_𝕃 N`; powers `Mʲ` with a right `Σⱼ`-action permuting the factors; and `λ_S` separates two
points of `S ∧_𝕃 S`. The usual smash product is an instance, for the class `𝒮` of the
spectra that are tested by compact Hausdorff spaces: `ComplementaryLemmas.LinearSmash.smashStructure`.

For the usual smash product the unit map `λ_S` is an isomorphism, so that `S` is an
S-module. Here it is only asked not to be zero; what needs more assumes `L.IsSModule L.sphere`.

See more: standard textbooks
Original citation: Elmendorf, Kriz, Mandell, May (1997), Rings, modules, and algebras in stable homotopy theory, p.51.
See more: Lind, Diagram spaces, diagram spectra, and spectra of units, arXiv:0908.1092, §7; May, What
precisely are E∞ ring spaces and E∞ ring spectra?, arXiv:0903.2813, §11
Convention: wider than the standard definition: any monad on a class of spectra and any weakly unital, coherently associative and commutative smash product on its algebras with non-zero unit map S ∧ S → S; powers and function spectra are recorded with it.
Convention: the standard case is the linear isometries monad with the operadic smash product, on the spectra tested by compact Hausdorff spaces; over all spectra on the arbitrary topological spaces of the library it lacks function spectra. -/
structure LSmashStructure {𝒮 : ObjectProperty (Prespectrum.{u, v} 𝕌)}
    (𝕃 : Monad 𝒮.FullSubcategory) where
  /-- The members of the class `𝒮` are spectra. -/
  isSpectrum : 𝒮 ≤ Prespectrum.IsSpectrum := by exact le_rfl
  /-- `M ∧_𝕃 N`. -/
  smash : 𝕃.Algebra ⥤ 𝕃.Algebra ⥤ 𝕃.Algebra
  /-- `α : (M ∧_𝕃 N) ∧_𝕃 P ≅ M ∧_𝕃 (N ∧_𝕃 P)`. -/
  assoc : ∀ M N P, (smash.obj ((smash.obj M).obj N)).obj P ≅
    (smash.obj M).obj ((smash.obj N).obj P)
  /-- `α` is natural in `M`. -/
  assoc_naturality_left : ∀ {M M'} (f : M ⟶ M') N P,
    (smash.map ((smash.map f).app N)).app P ≫ (assoc M' N P).hom =
      (assoc M N P).hom ≫ (smash.map f).app ((smash.obj N).obj P)
  /-- `α` is natural in `N`. -/
  assoc_naturality_middle : ∀ M {N N'} (g : N ⟶ N') P,
    (smash.map ((smash.obj M).map g)).app P ≫ (assoc M N' P).hom =
      (assoc M N P).hom ≫ (smash.obj M).map ((smash.map g).app P)
  /-- `α` is natural in `P`. -/
  assoc_naturality_right : ∀ M N {P P'} (h : P ⟶ P'),
    (smash.obj ((smash.obj M).obj N)).map h ≫ (assoc M N P').hom =
      (assoc M N P).hom ≫ (smash.obj M).map ((smash.obj N).map h)
  /-- The pentagon: `(1 ∧ α) ∘ α ∘ (α ∧ 1) = α ∘ α` on `((M ∧_𝕃 N) ∧_𝕃 P) ∧_𝕃 Q`. -/
  pentagon : ∀ M N P Q, (smash.map (assoc M N P).hom).app Q ≫
      (assoc M ((smash.obj N).obj P) Q).hom ≫ (smash.obj M).map (assoc N P Q).hom =
    (assoc ((smash.obj M).obj N) P Q).hom ≫ (assoc M N ((smash.obj P).obj Q)).hom
  /-- `τ : M ∧_𝕃 N ≅ N ∧_𝕃 M`. -/
  braid : ∀ M N, (smash.obj M).obj N ≅ (smash.obj N).obj M
  /-- `τ` is natural in `M`. -/
  braid_naturality_left : ∀ {M M'} (f : M ⟶ M') N,
    (smash.map f).app N ≫ (braid M' N).hom = (braid M N).hom ≫ (smash.obj N).map f
  /-- `τ` is natural in `N`. -/
  braid_naturality_right : ∀ M {N N'} (g : N ⟶ N'),
    (smash.obj M).map g ≫ (braid M N').hom = (braid M N).hom ≫ (smash.map g).app M
  /-- The hexagon: `α ∘ τ ∘ α = (1 ∧ τ) ∘ α ∘ (τ ∧ 1)` on `(M ∧_𝕃 N) ∧_𝕃 P`. -/
  hexagon : ∀ M N P, (assoc M N P).hom ≫ (braid M ((smash.obj N).obj P)).hom ≫
      (assoc N P M).hom =
    (smash.map (braid M N).hom).app P ≫ (assoc N M P).hom ≫ (smash.obj N).map (braid M P).hom
  /-- The sphere `S`. -/
  sphere : 𝕃.Algebra
  /-- `λ : S ∧_𝕃 M → M`. -/
  unitMap : smash.obj sphere ⟶ 𝟭 _
  /-- `λ_{M ∧ N} ∘ α_{S,M,N} = λ_M ∧ 1_N`. -/
  unitMap_assoc : ∀ M N, (assoc sphere M N).hom ≫ unitMap.app ((smash.obj M).obj N) =
    (smash.map (unitMap.app M)).app N
  /-- `λ : S ∧_𝕃 S → S`, an isomorphism in the source, separates two points of `S ∧_𝕃 S` at some
  subspace: neither `S`, nor `S ∧_𝕃 S`, nor `λ` is zero. -/
  smash_sphere_nontrivial : ∃ (V : 𝕌) (x y : ((smash.obj sphere).obj sphere).A.obj.space V),
    (unitMap.app sphere).f.hom.map V x ≠ (unitMap.app sphere).f.hom.map V y
  /-- `F_𝕃(N, P)`. -/
  function : 𝕃.Algebraᵒᵖ ⥤ 𝕃.Algebra ⥤ 𝕃.Algebra
  /-- `(− ∧_𝕃 N) ⊣ F_𝕃(N, −)`. -/
  adj : ∀ N, smash.flip.obj N ⊣ function.obj (op N)
  /-- `F_𝕃(f, 1) : F_𝕃(N', −) → F_𝕃(N, −)` is the conjugate of `− ∧_𝕃 f : − ∧_𝕃 N → − ∧_𝕃 N'`
  under the adjunctions `(− ∧_𝕃 N) ⊣ F_𝕃(N, −)`. -/
  conjugateEquiv_flip_map : ∀ {N N'} (f : N ⟶ N'),
    conjugateEquiv (adj N') (adj N) (smash.flip.map f) = function.map f.op
  /-- The power `Mʲ`. -/
  power : ℕ → 𝕃.Algebra ⥤ 𝕃.Algebra
  /-- `σ ∈ Σⱼ` permuting the factors of `Mʲ`. -/
  powerAct : ∀ j, Equiv.Perm (Fin j) → (power j ⟶ power j)
  powerAct_one : ∀ j, powerAct j 1 = 𝟙 _
  powerAct_mul : ∀ j σ τ, powerAct j (σ * τ) = powerAct j σ ≫ powerAct j τ
  /-- `M⁰ = S`. -/
  powerZero : power 0 ≅ (Functor.const _).obj sphere
  /-- `M¹ = M`. -/
  powerOne : power 1 ≅ 𝟭 _
  /-- `M^{j+2} ≅ M^{j+1} ∧_𝕃 M`. -/
  powerSucc : ∀ j M, (power (j + 2)).obj M ≅ (smash.obj ((power (j + 1)).obj M)).obj M
  /-- `M^{j+2} ≅ M^{j+1} ∧_𝕃 M` is natural in `M`: the power `f^{j+2}` of a map is `f^{j+1} ∧ f`. -/
  powerSucc_naturality : ∀ j {M M'} (f : M ⟶ M'),
    (power (j + 2)).map f ≫ (powerSucc j M').hom =
      (powerSucc j M).hom ≫ (smash.map ((power (j + 1)).map f)).app M ≫
        (smash.obj ((power (j + 1)).obj M')).map f
  /-- `σ ∈ Σⱼ₊₁`, extended by fixing the last factor, acts on `M^{j+2} ≅ M^{j+1} ∧_𝕃 M` as
  `σ ∧ 1`. -/
  powerAct_castSucc : ∀ j (σ : Equiv.Perm (Fin (j + 1))) M,
    (powerAct (j + 2) (finSuccEquivLast.symm.permCongr σ.optionCongr)).app M ≫
        (powerSucc j M).hom =
      (powerSucc j M).hom ≫ (smash.map ((powerAct (j + 1) σ).app M)).app M
  /-- `(0 1)` acts on `M² ≅ M¹ ∧_𝕃 M ≅ M ∧_𝕃 M` as `τ_{M,M}`. -/
  powerAct_swap_zero : ∀ M, (powerAct 2 (Equiv.swap 0 1)).app M ≫ (powerSucc 0 M).hom ≫
      (smash.map (powerOne.hom.app M)).app M =
    ((powerSucc 0 M).hom ≫ (smash.map (powerOne.hom.app M)).app M) ≫ (braid M M).hom
  /-- The transposition of the last two factors acts on
  `M^{j+3} ≅ (M^{j+1} ∧_𝕃 M) ∧_𝕃 M ≅ M^{j+1} ∧_𝕃 (M ∧_𝕃 M)` as `1 ∧ τ_{M,M}`. -/
  powerAct_swap_succ : ∀ j M,
    (powerAct (j + 3) (Equiv.swap (Fin.last (j + 1)).castSucc (Fin.last (j + 2)))).app M ≫
        (powerSucc (j + 1) M).hom ≫ (smash.map (powerSucc j M).hom).app M ≫
          (assoc ((power (j + 1)).obj M) M M).hom =
      ((powerSucc (j + 1) M).hom ≫ (smash.map (powerSucc j M).hom).app M ≫
          (assoc ((power (j + 1)).obj M) M M).hom) ≫
        (smash.obj ((power (j + 1)).obj M)).map (braid M M).hom

/-- The sum `j₀ + ⋯ + j_{k-1}`, bracketed to the left, `0` for `k = 0`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory; Warner, Topics
in Topology and Homotopy Theory, arXiv:2007.02467.
Catalogue: ht-con-free-a-and-e-monads-t-and-p-on-l-spectra. -/
def finSumLeft : (k : ℕ) → (Fin k → ℕ) → ℕ
  | 0, _ => 0
  | 1, j => j 0
  | k + 2, j => finSumLeft (k + 1) (fun r => j r.castSucc) + j (Fin.last _)

variable {𝒮 : ObjectProperty (Prespectrum.{u, v} 𝕌)} {𝕃 : Monad 𝒮.FullSubcategory}
  (L : LSmashStructure 𝕃)

/-- The smash `A₀ ∧_𝕃 ⋯ ∧_𝕃 A_{k-1}` of a family, bracketed to the left, with `S` for `k = 0`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory; Warner, Topics
in Topology and Homotopy Theory, arXiv:2007.02467.
Catalogue: ht-con-free-a-and-e-monads-t-and-p-on-l-spectra. -/
def LSmashStructure.smashFamily : (k : ℕ) → (Fin k → 𝕃.Algebra) → 𝕃.Algebra
  | 0, _ => L.sphere
  | 1, A => A 0
  | k + 2, A =>
    (L.smash.obj (LSmashStructure.smashFamily (k + 1) (Fin.init A))).obj (A (Fin.last _))

/-- The smash `f₀ ∧_𝕃 ⋯ ∧_𝕃 f_{k-1} : A₀ ∧_𝕃 ⋯ ∧_𝕃 A_{k-1} → Nᵏ` of maps `fᵣ : Aᵣ → N`, through
`N⁰ = S`, `N¹ = N` and `N^{k+2} ≅ N^{k+1} ∧_𝕃 N`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory; Warner, Topics
in Topology and Homotopy Theory, arXiv:2007.02467.
Catalogue: ht-con-free-a-and-e-monads-t-and-p-on-l-spectra. -/
def LSmashStructure.smashFamilyToPower {N : 𝕃.Algebra} :
    (k : ℕ) → {A : Fin k → 𝕃.Algebra} → (∀ r, A r ⟶ N) → (L.smashFamily k A ⟶ (L.power k).obj N)
  | 0, _, _ => L.powerZero.inv.app N
  | 1, _, f => f 0 ≫ L.powerOne.inv.app N
  | k + 2, _, f =>
    (L.smash.map (LSmashStructure.smashFamilyToPower (k + 1) (fun r => f r.castSucc))).app _ ≫
      (L.smash.obj _).map (f (Fin.last _)) ≫ (L.powerSucc k N).inv

/-- The identification `Mᵃ ∧_𝕃 Mᵇ → M^{a+b}`: through `M^{j+2} ≅ M^{j+1} ∧_𝕃 M`, `M¹ = M` and `α`
for `a, b ≥ 1`; by `λ : S ∧_𝕃 M¹ → M¹` on the first factor for `a = 0`, `b ≥ 1`,
by `τ` then `λ` for `b = 0`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory; Warner, Topics
in Topology and Homotopy Theory, arXiv:2007.02467.
Catalogue: ht-con-free-a-and-e-monads-t-and-p-on-l-spectra. -/
def LSmashStructure.concatPair (M : 𝕃.Algebra) :
    (a b : ℕ) → ((L.smash.obj ((L.power a).obj M)).obj ((L.power b).obj M) ⟶
      (L.power (a + b)).obj M)
  | _, 0 => (L.smash.obj _).map (L.powerZero.hom.app M) ≫ (L.braid _ _).hom ≫ L.unitMap.app _
  | 0, 1 => (L.smash.map (L.powerZero.hom.app M)).app _ ≫ L.unitMap.app _
  | a + 1, 1 => (L.smash.obj _).map (L.powerOne.hom.app M) ≫ (L.powerSucc a M).inv
  | a, b + 2 => (L.smash.obj _).map (L.powerSucc b M).hom ≫ (L.assoc _ _ _).inv ≫
      (L.smash.map (LSmashStructure.concatPair M a (b + 1))).app M ≫ (L.powerSucc (a + b) M).inv

/-- The identification `M^{j₁} ∧_𝕃 ⋯ ∧_𝕃 M^{jₖ} → M^{j₁+⋯+jₖ}`: by `concatPair` from the left,
`M⁰ = S` for `k = 0`; it uses `λ` exactly where some `jᵣ = 0`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory; Warner, Topics
in Topology and Homotopy Theory, arXiv:2007.02467.
Catalogue: ht-con-free-a-and-e-monads-t-and-p-on-l-spectra. -/
def LSmashStructure.concat (M : 𝕃.Algebra) :
    (k : ℕ) → (j : Fin k → ℕ) →
      (L.smashFamily k (fun r => (L.power (j r)).obj M) ⟶ (L.power (finSumLeft k j)).obj M)
  | 0, _ => L.powerZero.inv.app M
  | 1, _ => 𝟙 _
  | k + 2, j => (L.smash.map (LSmashStructure.concat M (k + 1) (fun r => j r.castSucc))).app _ ≫
      L.concatPair M _ _

/-- A monad on `𝕃`-spectra with `TM = ⋁_{j≥0} Mʲ/Gⱼ`, `Gⱼ ≤ Σⱼ`: `Gⱼ`-invariant natural
`ιⱼ : Mʲ → TM`, universal among `Gⱼ`-invariant families; unit `M = M¹ → TM`; product `μ` given
on each summand `M^{j₁} ∧_𝕃 ⋯ ∧_𝕃 M^{jₖ}` of `(TM)ᵏ` by the identification `concat` into
`M^{j₁+⋯+jₖ}`, then `ι_{j₁+⋯+jₖ}`.
Not claimed: that `TTM` is the wedge of these summands (`∧_𝕃` distributing over wedges is not
recorded), so `μ` is pinned on the summands only.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory; Warner, Topics
in Topology and Homotopy Theory, arXiv:2007.02467.
Catalogue: ht-con-free-a-and-e-monads-t-and-p-on-l-spectra. -/
structure PowerSumMonad (G : ∀ j, Subgroup (Equiv.Perm (Fin j))) where
  /-- The monad. -/
  toMonad : Monad 𝕃.Algebra
  /-- `ιⱼ : Mʲ → TM`. -/
  summand : ∀ j, L.power j ⟶ (toMonad : 𝕃.Algebra ⥤ 𝕃.Algebra)
  summand_invariant : ∀ j, ∀ σ ∈ G j, L.powerAct j σ ≫ summand j = summand j
  /-- Every `Gⱼ`-invariant family `gⱼ : Mʲ → Y` factors uniquely through the `ιⱼ`. -/
  universal : ∀ (M Y : 𝕃.Algebra) (g : ∀ j, (L.power j).obj M ⟶ Y),
    (∀ j, ∀ σ ∈ G j, (L.powerAct j σ).app M ≫ g j = g j) →
    ∃! φ : toMonad.obj M ⟶ Y, ∀ j, (summand j).app M ≫ φ = g j
  unit_eq : ∀ M, toMonad.η.app M = L.powerOne.inv.app M ≫ (summand 1).app M
  /-- `μ` on `M^{j₁} ∧_𝕃 ⋯ ∧_𝕃 M^{jₖ} → (TM)ᵏ → TTM` is `concat`, then `ι_{j₁+⋯+jₖ}`. -/
  mu_summand : ∀ M (k : ℕ) (j : Fin k → ℕ),
    L.smashFamilyToPower k (fun r => (summand (j r)).app M) ≫ (summand k).app (toMonad.obj M) ≫
        toMonad.μ.app M =
      L.concat M k j ≫ (summand (finSumLeft k j)).app M

/-- The *free `A∞` monad* `T` on `𝕃`-spectra, `TM = ⋁_{j≥0} Mʲ` (no orbits).
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory; Warner, Topics
in Topology and Homotopy Theory, arXiv:2007.02467.
Catalogue: ht-con-free-a-and-e-monads-t-and-p-on-l-spectra. -/
abbrev TensorAlgebraMonad := PowerSumMonad L fun _ => ⊥

/-- The *free `E∞` monad* `P` on `𝕃`-spectra, `PM = ⋁_{j≥0} Mʲ/Σⱼ`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory; Warner, Topics
in Topology and Homotopy Theory, arXiv:2007.02467.
Catalogue: ht-con-free-a-and-e-monads-t-and-p-on-l-spectra. -/
abbrev SymmetricAlgebraMonad := PowerSumMonad L fun _ => ⊤

variable {R : 𝕃.Algebra} (η : L.sphere ⟶ R)

/-- A *module* over `R` (unit `η : S → R`, product `φ : R ∧_𝕃 R → R`): an `𝕃`-spectrum `M` with
`μ : R ∧_𝕃 M → M`, `μ ∘ (φ ∧ 1) = μ ∘ (1 ∧ μ) ∘ α` and `μ ∘ (η ∧ 1) = λ`. For an S-algebra `R` and
an S-module `X` the module `R ∧ X` is free on `X`: every map from `X` to a module `M` extends to
exactly one map of modules
(`CoordinateFree.LSmashStructure.ModuleSpectrum.existsUnique_hom_of_isSModule`).

See more: standard textbooks
Original citation: Elmendorf, Kriz, Mandell, May (1997), Rings, modules, and algebras in stable homotopy theory, p.51.
See more: Lind, Diagram spaces, diagram spectra, and spectra of units, arXiv:0908.1092, §7; May, What
precisely are E∞ ring spaces and E∞ ring spectra?, arXiv:0903.2813, §11
Convention: wider than the standard definition: stated for any smash structure `L` and any `η`, `φ`, with no law asked of them; the standard case is an `A∞` or `E∞` ring spectrum under the operadic smash product. -/
structure LSmashStructure.ModuleSpectrum (φ : (L.smash.obj R).obj R ⟶ R) where
  /-- The `𝕃`-spectrum `M`. -/
  carrier : 𝕃.Algebra
  /-- `μ : R ∧_𝕃 M → M`. -/
  act : (L.smash.obj R).obj carrier ⟶ carrier
  act_assoc : (L.smash.map φ).app carrier ≫ act =
    (L.assoc R R carrier).hom ≫ (L.smash.obj R).map act ≫ act
  act_unit : (L.smash.map η).app carrier ≫ act = L.unitMap.app carrier

section ModuleHom

variable {η} {φ : (L.smash.obj R).obj R ⟶ R}

/-- A *map of `R`-modules* `f : M → N`: a map of `𝕃`-spectra with `f ∘ μ_M = μ_N ∘ (1 ∧ f)`.

See more: Lind, Diagram spaces, diagram spectra, and spectra of units, arXiv:0908.1092, §7; May, What
precisely are E∞ ring spaces and E∞ ring spectra?, arXiv:0903.2813, §11.
Original citation: Elmendorf, Kriz, Mandell, May (1997), Rings, modules, and algebras in stable homotopy theory, p.50.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory, Definition 6.3
Original citation: Elmendorf, Kriz, Mandell, May (1997), Rings, modules, and algebras in stable homotopy theory, p.51.
See more: Lind, Diagram spaces, diagram spectra, and spectra of units, arXiv:0908.1092, §7; May, What
precisely are E∞ ring spaces and E∞ ring spectra?, arXiv:0903.2813, §11
Convention: as for `LSmashStructure.ModuleSpectrum`, stated for any smash structure `L`, the standard case being the linear isometries monad with the operadic smash product. -/
@[ext]
structure LSmashStructure.ModuleSpectrum.Hom (A B : L.ModuleSpectrum η φ) where
  /-- The map of `𝕃`-spectra `f`. -/
  hom : A.carrier ⟶ B.carrier
  comm : (L.smash.obj R).map hom ≫ B.act = A.act ≫ hom

/-- The category of `R`-modules.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Definition 3.3.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory, Definition
6.3; May, Sigurdsson, Parametrized Homotopy Theory, arXiv:math/0411656, Definition 14.1.1;
Malkiewich, Spectra and stable homotopy theory.
Catalogue: ht-def-module-spectrum. -/
instance : Category (L.ModuleSpectrum η φ) where
  Hom := LSmashStructure.ModuleSpectrum.Hom L
  id A := ⟨𝟙 A.carrier, by rw [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]⟩
  comp f g := ⟨f.hom ≫ g.hom, by
    rw [CategoryTheory.Functor.map_comp, Category.assoc, g.comm, ← Category.assoc, f.comm,
      Category.assoc]⟩
  id_comp f := LSmashStructure.ModuleSpectrum.Hom.ext (Category.id_comp f.hom)
  comp_id f := LSmashStructure.ModuleSpectrum.Hom.ext (Category.comp_id f.hom)
  assoc f g h := LSmashStructure.ModuleSpectrum.Hom.ext (Category.assoc f.hom g.hom h.hom)

/-- The forgetful functor from `R`-modules to `𝕃`-spectra, `(M, μ) ↦ M`.

See more: Lind, Diagram spaces, diagram spectra, and spectra of units, arXiv:0908.1092, §7; May, What
precisely are E∞ ring spaces and E∞ ring spectra?, arXiv:0903.2813, §11.
Original citation: Elmendorf, Kriz, Mandell, May (1997), Rings, modules, and algebras in stable homotopy theory, p.50.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory, Definition 6.3
Original citation: Elmendorf, Kriz, Mandell, May (1997), Rings, modules, and algebras in stable homotopy theory, p.51.
See more: Lind, Diagram spaces, diagram spectra, and spectra of units, arXiv:0908.1092, §7; May, What
precisely are E∞ ring spaces and E∞ ring spectra?, arXiv:0903.2813, §11.
Convention: as for `LSmashStructure.ModuleSpectrum`, stated for any smash structure `L`, the standard case being the linear isometries monad with the operadic smash product. -/
def LSmashStructure.ModuleSpectrum.forget : L.ModuleSpectrum η φ ⥤ 𝕃.Algebra where
  obj A := A.carrier
  map f := LSmashStructure.ModuleSpectrum.Hom.hom f

end ModuleHom

variable [HasPushouts 𝕃.Algebra] [HasPullbacks 𝕃.Algebra] (M : 𝕃.Algebra)

/-- The *free module* `R⟨M⟩`: the pushout of `R ∧_𝕃 M ← S ∧_𝕃 M → M` (`η ∧ 1` and `λ`).
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Definition 5.3.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory; Warner, Topics
in Topology and Homotopy Theory, arXiv:2007.02467.
Catalogue: ht-def-free-module-r-m-and-cofree-module-r-m-generated-by-an-l-spec. -/
def LSmashStructure.freeModule : 𝕃.Algebra := pushout ((L.smash.map η).app M) (L.unitMap.app M)

/-- `π : R ∧_𝕃 M → R⟨M⟩`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Definition 5.3.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory; Warner, Topics
in Topology and Homotopy Theory, arXiv:2007.02467.
Catalogue: ht-def-free-module-r-m-and-cofree-module-r-m-generated-by-an-l-spec. -/
def LSmashStructure.freeModuleπ : (L.smash.obj R).obj M ⟶ L.freeModule η M := pushout.inl _ _

/-- `ι : M → R⟨M⟩`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Definition 5.3.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory; Warner, Topics
in Topology and Homotopy Theory, arXiv:2007.02467.
Catalogue: ht-def-free-module-r-m-and-cofree-module-r-m-generated-by-an-l-spec. -/
def LSmashStructure.freeModuleι : M ⟶ L.freeModule η M := pushout.inr _ _

/-- The map `N → F_𝕃(S, N)` adjoint to `N ∧_𝕃 S ≅ S ∧_𝕃 N → N` (`τ`, then `λ`).
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Definition 1.17.
See more: Hovey, Shipley, Smith, Symmetric spectra, arXiv:math/9801077, Corollary 2.2.11.
Catalogue: ht-def-mixed-function-l-spectrum-over-s. -/
def LSmashStructure.unitAdjoint (N : 𝕃.Algebra) : N ⟶ (L.function.obj (op L.sphere)).obj N :=
  (L.adj L.sphere).homEquiv N N ((L.braid N L.sphere).hom ≫ L.unitMap.app N)

variable {M} (u : L.sphere ⟶ M) (N : 𝕃.Algebra)

/-- The *mixed function `𝕃`-spectrum* `F▷(M, N)` of `u : S → M`: the pullback of
`F_𝕃(M, N) → F_𝕃(S, N) ← N` (`F_𝕃(u, 1)` and `unitAdjoint`).
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Definition 1.17.
See more: Hovey, Shipley, Smith, Symmetric spectra, arXiv:math/9801077, Corollary 2.2.11.
Catalogue: ht-def-mixed-function-l-spectrum-over-s. -/
def LSmashStructure.mixedFunction : 𝕃.Algebra :=
  pullback ((L.function.map u.op).app N) (L.unitAdjoint N)

/-- The projection `F▷(M, N) → F_𝕃(M, N)`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Definition 1.17.
See more: Hovey, Shipley, Smith, Symmetric spectra, arXiv:math/9801077, Corollary 2.2.11.
Catalogue: ht-def-mixed-function-l-spectrum-over-s. -/
def LSmashStructure.mixedFunctionFst : L.mixedFunction u N ⟶ (L.function.obj (op M)).obj N :=
  pullback.fst _ _

/-- The projection `F▷(M, N) → N`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Definition 1.17.
See more: Hovey, Shipley, Smith, Symmetric spectra, arXiv:math/9801077, Corollary 2.2.11.
Catalogue: ht-def-mixed-function-l-spectrum-over-s. -/
def LSmashStructure.mixedFunctionSnd : L.mixedFunction u N ⟶ N := pullback.snd _ _

/-- The *cofree module* `R#N = F▷(R, N)` along `η`: the pullback of `F_𝕃(R, N) → F_𝕃(S, N) ← N`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Definition 5.3.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory; Warner, Topics
in Topology and Homotopy Theory, arXiv:2007.02467.
Catalogue: ht-def-free-module-r-m-and-cofree-module-r-m-generated-by-an-l-spec. -/
abbrev LSmashStructure.cofreeModule : 𝕃.Algebra := L.mixedFunction η N

end CoordinateFree
