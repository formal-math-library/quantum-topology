import Canon.AlgebraicTopology.Quasicategory.Algebra.Cut
import Mathlib.AlgebraicTopology.SimplexCategory.SemiSimplexCategory
import Mathlib.AlgebraicTopology.SimplicialSet.Degenerate
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.CategoryTheory.Enriched.Basic
import Mathlib.Data.Finset.Sort

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

noncomputable section

namespace SSet

/-- The simplicial cube `2ⁿ = N(P({1,…,n}))`, the nerve of the power set of `Fin n` under `⊆`.
See more: Lurie, Higher Algebra, Notation 4.1.5.1.
Catalogue: ht-not-simplicial-cube-and-its-boundary. -/
abbrev simplicialCube (n : ℕ) : SSet.{0} := nerve (Finset (Fin n))

/-- The boundary `∂(2ⁿ)`: the simplices not containing both the vertex `∅` and the vertex `[n]`.
See more: Lurie, Higher Algebra, Notation 4.1.5.1.
Catalogue: ht-not-simplicial-cube-and-its-boundary. -/
def cubeBoundary (n : ℕ) : (simplicialCube n).Subcomplex where
  obj _ := {σ | (∃ i, σ.obj i = ∅) → ∀ i, σ.obj i ≠ Finset.univ}
  map _ _ hσ := fun ⟨_, hi⟩ _ hj => hσ ⟨_, hi⟩ _ hj

end SSet

namespace Finset

/-- For `A ⊆ B` with `#A = a`, `#B = b`: the order embedding `Fin a ↪o Fin b` sending the rank of
an element in `A` to its rank in `B`.
See more: Lurie, Higher Algebra, Construction 4.1.5.2.
Catalogue: ht-con-fundamental-n-cube-map. -/
def finCardEmbOfSubset {α : Type*} [LinearOrder α] {A B : Finset α} (h : A ⊆ B) {a b : ℕ}
    (ha : A.card = a) (hb : B.card = b) : Fin a ↪o Fin b :=
  OrderEmbedding.ofStrictMono
    (fun i => (B.orderIsoOfFin hb).symm ⟨A.orderEmbOfFin ha i, h (A.orderEmbOfFin_mem ha i)⟩)
    fun _ _ hij => (B.orderIsoOfFin hb).symm.strictMono
      (Subtype.mk_lt_mk.2 ((A.orderEmbOfFin ha).strictMono hij))

end Finset

namespace SSet

/-- `Ĵ = {0} ∪ (J + 1) ∪ {n + 1} ⊆ [n + 1]` for `J ⊆ {1,…,n}`, with `#Ĵ = #J + 2`: the
vertices `0 < j₁ < ⋯ < j_{b-1} < b` of `F(J) = [#J + 1]` placed in `[n + 1]`.
See more: Lurie, Higher Algebra, Construction 4.1.5.2.
Catalogue: ht-con-fundamental-n-cube-map. -/
def cubeVertexChain {n : ℕ} (J : Finset (Fin n)) :
    {s : Finset (Fin (n + 2)) // s.card = J.card + 1 + 1} :=
  ⟨insert 0 (insert (Fin.last _) (J.image fun j => j.castSucc.succ)), by
    have hinj : Function.Injective fun j : Fin n => j.castSucc.succ :=
      fun a b h => Fin.castSucc_injective _ (Fin.succ_injective _ h)
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_image_of_injective _ hinj]
    all_goals simp only [Finset.mem_insert, Finset.mem_image, not_or, not_exists, not_and,
      Fin.ext_iff, Fin.val_succ, Fin.val_castSucc, Fin.val_last, Fin.val_zero]
    all_goals first | omega | (exact fun x _ => by omega) | (exact ⟨by omega, fun x _ => by omega⟩)⟩

/-- The functor `F : P({1,…,n}) → Δ_s`, `J ↦ [#J + 1]`, `(I ⊆ J) ↦` the injection fixing `0` and
the last vertex and sending `m` to `m''` where `i_m = j_{m''}`.
See more: Lurie, Higher Algebra, Construction 4.1.5.2.
Catalogue: ht-con-fundamental-n-cube-map. -/
def fundamentalCubeFunctor (n : ℕ) : Finset (Fin n) ⥤ SemiSimplexCategory where
  obj J := ⦋J.card + 1⦌ₛ
  map {I J} f := SemiSimplexCategory.homEquiv.symm
    (Finset.finCardEmbOfSubset (A := (cubeVertexChain I).1) (B := (cubeVertexChain J).1)
      (Finset.insert_subset_insert _ (Finset.insert_subset_insert _
        (Finset.image_subset_image (leOfHom f)))) (cubeVertexChain I).2 (cubeVertexChain J).2)
  map_id J := by
    ext i : 2
    simp only [Finset.finCardEmbOfSubset, ← Finset.coe_orderIsoOfFin_apply, Subtype.coe_eta,
      OrderIso.symm_apply_apply, Equiv.apply_symm_apply, OrderEmbedding.coe_ofStrictMono,
      SemiSimplexCategory.homEquiv_id, RelEmbedding.refl_apply]
  map_comp f g := by
    ext i : 2
    simp only [Finset.finCardEmbOfSubset, ← Finset.coe_orderIsoOfFin_apply, Equiv.apply_symm_apply,
      OrderEmbedding.coe_ofStrictMono, SemiSimplexCategory.homEquiv_comp, RelEmbedding.coe_trans,
      Function.comp_apply, OrderIso.apply_symm_apply]

end SSet

namespace SemiSimplexCategory

/-- `T_n ⊆ N(Δ_s)` for finite `n`: the full simplicial subset on the objects `[m]`, `1 ≤ m ≤ n`;
the case `n : ℕ` of `truncNerveENat`.
See more: Lurie, Higher Algebra, Notation 4.1.4.1 (auxiliary; the printed notion is
`truncNerveENat`).
Catalogue: ht-not-the-subcategory-t-n-of-n-s. -/
def truncNerve (n : ℕ) : (nerve SemiSimplexCategory).Subcomplex where
  obj _ := {σ | ∀ i, 1 ≤ (σ.obj i).len ∧ (σ.obj i).len ≤ n}
  map _ _ hσ _ := hσ _

/-- `T_n ⊆ N(Δ_s)` for `0 ≤ n ≤ ∞` (`n : ℕ∞`): the full simplicial subset on the objects `[m]`,
`1 ≤ m ≤ n`. `T_∞` is `truncNerveENat ⊤`, spanned by all `[m]` with `m > 0`.
See more: Lurie, Higher Algebra, Notation 4.1.4.1.
Catalogue: ht-not-the-subcategory-t-n-of-n-s. -/
def truncNerveENat (n : ℕ∞) : (nerve SemiSimplexCategory).Subcomplex where
  obj _ := {σ | ∀ i, 1 ≤ (σ.obj i).len ∧ ((σ.obj i).len : ℕ∞) ≤ n}
  map _ _ hσ _ := hσ _

/-- `f : a ⟶ b` is the edge `e : [1] → [n]`, `e(0) = 0`, `e(1) = n`.
See more: Lurie, Higher Algebra, Construction 4.1.5.3.
Catalogue: ht-con-the-simplicial-subset-t-circ-n. -/
def IsLongEdge (n : ℕ) {a b : SemiSimplexCategory} (f : a ⟶ b) : Prop :=
  a.len = 1 ∧ b.len = n ∧ ∀ x, (homEquiv f x).val = x.val * n

/-- `T°ₙ`: the largest simplicial subset of `T_n` not containing the edge `e : [1] → [n]`.
See more: Lurie, Higher Algebra, Construction 4.1.5.3.
Catalogue: ht-con-the-simplicial-subset-t-circ-n. -/
def truncNerveCirc (n : ℕ) : (nerve SemiSimplexCategory).Subcomplex where
  obj U := {σ | σ ∈ (truncNerve n).obj U ∧ ∀ i j (g : i ⟶ j), ¬ IsLongEdge n (σ.map g)}
  map f _ hσ := ⟨(truncNerve n).map f hσ.1, fun _ _ _ => hσ.2 _ _ _⟩

end SemiSimplexCategory

namespace SSet

/-- The fundamental `n`-cube `γ : 2ⁿ → T_{n+1}`, the nerve of `F`.
See more: Lurie, Higher Algebra, Construction 4.1.5.2.
Catalogue: ht-con-fundamental-n-cube-map. -/
def fundamentalCube (n : ℕ) :
    simplicialCube n ⟶ (SemiSimplexCategory.truncNerve (n + 1) : SSet.{0}) :=
  Subcomplex.lift (nerveMap (fundamentalCubeFunctor n)) (by
    rintro U _ ⟨σ, rfl⟩ i
    have h := Finset.card_le_univ (σ.obj i)
    rw [Fintype.card_fin] at h
    refine ⟨?_, ?_⟩
    · show _ ≤ (σ.obj i).card + 1
      omega
    · show (σ.obj i).card + 1 ≤ _
      omega)

end SSet

namespace SimplexCategory

/-- `S ⊆ [n]` is convex: `S = {i, i + 1, …, j}` for some `i ≤ j` (so `S` is nonempty).
See more: Lurie, Higher Algebra, p. 476, prose (proof of Proposition 4.1.5.8).
See more: Lurie, Higher Algebra, Proposition 4.1.5.8, proof.
Catalogue: ht-def-convex-subset-of-n. -/
def IsConvexSubset (n : ℕ) (S : Finset (Fin (n + 1))) : Prop :=
  ∃ i j, i ≤ j ∧ S = Finset.Icc i j

/-- The convex hull `Sʰ`, the smallest convex subset of `[n]` containing a nonempty `S`
(`∅ʰ = ∅`).
See more: Lurie, Higher Algebra, p. 476, prose (proof of Proposition 4.1.5.8).
Catalogue: ht-con-convex-hull. -/
def convexSubsetHull {n : ℕ} (S : Finset (Fin (n + 1))) : Finset (Fin (n + 1)) :=
  Finset.univ.filter fun y => ∃ a ∈ S, ∃ b ∈ S, a ≤ y ∧ y ≤ b

end SimplexCategory

namespace SemiSimplexCategory

open SimplexCategory

/-- `S_i(σ) ⊆ [n]`: the image of `[m_i] → [m_k]` for `σ = ([m_0] → ⋯ → [m_k])` (values `≤ n`).
See more: Lurie, Higher Algebra, p. 476, prose (proof of Proposition 4.1.5.8).
See more: Lurie, Higher Algebra, Proposition 4.1.5.8, proof.
Catalogue: ht-def-decomposable-simplex-of-t-circ-n. -/
def chainImage (n : ℕ) {k : ℕ} (σ : (nerve SemiSimplexCategory) _⦋k⦌) (i : Fin (k + 1)) :
    Finset (Fin (n + 1)) :=
  Finset.univ.filter fun y => ∃ x, y.val = (homEquiv (σ.map (homOfLE (Fin.le_last i))) x).val

/-- Case (b): `S₀` has two elements and `d` is the index of `σ`: `S₀ʰ = ⋯ = S_{d-1}ʰ ≠ S_dʰ` and
`S_{d-1} ⊊ S_{d-1}ʰ ∩ S_d`. Dictionary: the Lean `d : Fin k` is the printed index `d + 1` in
`{1,…,k}`; printed `S_d` is `S d.succ`, printed `S_{d-1}` is `S d.castSucc`.
See more: Lurie, Higher Algebra, p. 476, prose (proof of Proposition 4.1.5.8).
See more: Lurie, Higher Algebra, Proposition 4.1.5.8, proof.
Catalogue: ht-def-decomposable-simplex-of-t-circ-n. -/
def IsDecomposableIndex (n : ℕ) {k : ℕ} (σ : (nerve SemiSimplexCategory) _⦋k⦌) (d : Fin k) :
    Prop :=
  (chainImage n σ 0).card = 2 ∧ (∀ i : Fin (k + 1), i ≤ d.castSucc →
      convexSubsetHull (chainImage n σ i) = convexSubsetHull (chainImage n σ 0)) ∧
    convexSubsetHull (chainImage n σ d.castSucc) ≠ convexSubsetHull (chainImage n σ d.succ) ∧
    chainImage n σ d.castSucc ⊂ convexSubsetHull (chainImage n σ d.castSucc) ∩ chainImage n σ d.succ

/-- `σ` is a decomposable simplex of `T°ₙ`: nondegenerate, not in `T_{n-1}`, and `#S₀ > 2` or
(`#S₀ = 2` and `σ` has an index).
See more: Lurie, Higher Algebra, p. 476, prose (proof of Proposition 4.1.5.8).
See more: Lurie, Higher Algebra, Proposition 4.1.5.8, proof.
Catalogue: ht-def-decomposable-simplex-of-t-circ-n. -/
def IsDecomposable (n : ℕ) {k : ℕ} (σ : (nerve SemiSimplexCategory) _⦋k⦌) : Prop :=
  σ ∈ (truncNerveCirc n).obj _ ∧ σ ∈ (nerve SemiSimplexCategory).nonDegenerate k ∧
    σ ∉ (truncNerve (n - 1)).obj _ ∧ (2 < (chainImage n σ 0).card ∨
      (chainImage n σ 0).card = 2 ∧ ∃ d, IsDecomposableIndex n σ d)

/-- `τ ∈ T°ₙ` is a satellite of the decomposable `σ`: (a′) `S₀(σ) = {a₀ < ⋯ < a_m}`, `m ≥ 2`,
`S₀(τ) = {a_{j-1}, a_j}`, `S_{i+1}(τ) = S_i(σ)`; or (b′) `σ` has index `d` and `S_i(τ) = S_i(σ)`
for `i < d`, `S_d(τ) = S_{d-1}(σ)ʰ ∩ S_d(σ)`, `S_{i+1}(τ) = S_i(σ)` for `i ≥ d`.
See more: Lurie, Higher Algebra, p. 476, prose (proof of Proposition 4.1.5.8).
See more: Lurie, Higher Algebra, Proposition 4.1.5.8, proof.
Catalogue: ht-def-satellite-of-a-decomposable-simplex. -/
def IsSatellite (n : ℕ) {k : ℕ} (σ : (nerve SemiSimplexCategory) _⦋k⦌)
    (τ : (nerve SemiSimplexCategory) _⦋k + 1⦌) : Prop :=
  IsDecomposable n σ ∧ τ ∈ (truncNerveCirc n).obj _ ∧
    ((2 < (chainImage n σ 0).card ∧ (∃ a ∈ chainImage n σ 0, ∃ b ∈ chainImage n σ 0, a < b ∧
        (∀ c ∈ chainImage n σ 0, ¬ (a < c ∧ c < b)) ∧ chainImage n τ 0 = {a, b}) ∧
        ∀ i : Fin (k + 1), chainImage n τ i.succ = chainImage n σ i) ∨
      ((chainImage n σ 0).card = 2 ∧ ∃ d : Fin k, IsDecomposableIndex n σ d ∧
        (∀ i : Fin (k + 1), i ≤ d.castSucc → chainImage n τ i.castSucc = chainImage n σ i) ∧
        chainImage n τ d.succ.castSucc =
          convexSubsetHull (chainImage n σ d.castSucc) ∩ chainImage n σ d.succ ∧
        ∀ i : Fin (k + 1), d.succ ≤ i → chainImage n τ i.succ = chainImage n σ i))

/-- The decomposable `k`-simplices of `T°ₙ`.
See more: Lurie, Higher Algebra, p. 477, prose (proof of Proposition 4.1.5.8).
See more: Lurie, Higher Algebra, Proposition 4.1.5.8, proof.
Catalogue: ht-def-same-width-and-narrower-for-decomposable-simplices. -/
abbrev DecomposableSimplex (n k : ℕ) : Type :=
  {σ : (nerve SemiSimplexCategory) _⦋k⦌ // IsDecomposable n σ}

/-- `σ, σ'` have the same width: `S_i(σ)ʰ = S_i(σ')ʰ` for all `i`.
See more: Lurie, Higher Algebra, p. 477, prose (proof of Proposition 4.1.5.8).
See more: Lurie, Higher Algebra, Proposition 4.1.5.8, proof.
Catalogue: ht-def-same-width-and-narrower-for-decomposable-simplices. -/
def SameWidth {n k : ℕ} (σ σ' : DecomposableSimplex n k) : Prop :=
  ∀ i, convexSubsetHull (chainImage n σ.1 i) = convexSubsetHull (chainImage n σ'.1 i)

/-- `σ` is narrower than `σ'`: not the same width, and `S_i(σ)ʰ ⊆ S_i(σ')ʰ` for all `i`.
See more: Lurie, Higher Algebra, p. 477, prose (proof of Proposition 4.1.5.8).
See more: Lurie, Higher Algebra, Proposition 4.1.5.8, proof.
Catalogue: ht-def-same-width-and-narrower-for-decomposable-simplices. -/
def Narrower {n k : ℕ} (σ σ' : DecomposableSimplex n k) : Prop :=
  ¬ SameWidth σ σ' ∧
    ∀ i, convexSubsetHull (chainImage n σ.1 i) ⊆ convexSubsetHull (chainImage n σ'.1 i)

end SemiSimplexCategory

namespace CategoryTheory.PosetThickening

/-- A vertex of `Map_{ℭ[N P]}(x, y)`: a finite chain of the poset `P` from `x` to `y`.
See more: Lurie, Higher Algebra, Definition 4.1.6.1.
Catalogue: ht-def-stasheff-associahedron. -/
@[ext]
structure Path {P : Type u} [PartialOrder P] (x y : P) where
  /-- The underlying set. -/
  I : Set P
  left : x ∈ I
  right : y ∈ I
  left_le (z : P) : z ∈ I → x ≤ z
  le_right (z : P) : z ∈ I → z ≤ y
  finite : I.Finite
  isChain : IsChain (· ≤ ·) I

/-- Chains are ordered by inclusion.
See more: Lurie, Higher Algebra, Definition 4.1.6.1.
Catalogue: ht-def-stasheff-associahedron. -/
instance {P : Type u} [PartialOrder P] (x y : P) : PartialOrder (Path x y) :=
  PartialOrder.lift Path.I fun _ _ => Path.ext

end CategoryTheory.PosetThickening

namespace SSet

/-- `Map_{ℭ[2ᵐ]}(x, y)`, the nerve of the poset of chains from `x` to `y` in `P({1,…,m})`.
See more: Lurie, Higher Algebra, Definition 4.1.6.1.
Catalogue: ht-def-stasheff-associahedron. -/
abbrev cubeMappingSpace (m : ℕ) (x y : Finset (Fin m)) : SSet.{0} :=
  nerve (PosetThickening.Path x y)

/-- The Stasheff associahedron `Kₙ = Map_{ℭ[2ⁿ⁻¹]}(∅, {1,…,n-1})`.
See more: Lurie, Higher Algebra, Definition 4.1.6.1.
Catalogue: ht-def-stasheff-associahedron. -/
abbrev stasheffAssociahedron (n : ℕ) : SSet.{0} :=
  cubeMappingSpace (n - 1) ∅ Finset.univ

/-- The image of `Map_{ℭ[∂2ᵐ]}(x, y)` in `Map_{ℭ[2ᵐ]}(x, y)`: for `(x, y) = (∅, [m])`, the chains
of chains whose least chain is not `{∅, [m]}`; everything otherwise.
See more: Lurie, Higher Algebra, Remark 4.1.6.3.
See more: Lurie, Higher Algebra, Definition 4.1.6.4.
See more: Lurie, Higher Algebra, Remark 4.1.6.3, item (i).
Catalogue: ht-con-comparison-maps-rho-x-y-and-the-boundary-of-the-associahedro. -/
def cubeBoundaryMappingSpace (m : ℕ) (x y : Finset (Fin m)) :
    (cubeMappingSpace m x y).Subcomplex where
  obj _ := {σ | x = ∅ → y = Finset.univ → ¬ (σ.obj 0).I ⊆ {∅, Finset.univ}}
  map _ σ hσ hx hy h :=
    hσ hx hy fun _ hc => h (leOfHom (σ.map (homOfLE (Fin.zero_le _))) hc)

/-- `ρ_{x,y} : Map_{ℭ[∂2ᵐ]}(x, y) → Map_{ℭ[2ᵐ]}(x, y)`.
See more: Lurie, Higher Algebra, Remark 4.1.6.3.
See more: Lurie, Higher Algebra, Definition 4.1.6.4.
See more: Lurie, Higher Algebra, Remark 4.1.6.3, item (i).
Catalogue: ht-con-comparison-maps-rho-x-y-and-the-boundary-of-the-associahedro. -/
abbrev cubeMappingSpaceComparison (m : ℕ) (x y : Finset (Fin m)) :
    (cubeBoundaryMappingSpace m x y : SSet.{0}) ⟶ cubeMappingSpace m x y :=
  (cubeBoundaryMappingSpace m x y).ι

/-- The boundary `∂Kₙ ⊆ Kₙ`, the image of `ρ_{∅,[n-1]}`.
See more: Lurie, Higher Algebra, Remark 4.1.6.3.
See more: Lurie, Higher Algebra, Definition 4.1.6.4.
See more: Lurie, Higher Algebra, Remark 4.1.6.3, item (i).
Catalogue: ht-con-comparison-maps-rho-x-y-and-the-boundary-of-the-associahedro. -/
abbrev stasheffAssociahedronBoundary (n : ℕ) : (stasheffAssociahedron n).Subcomplex :=
  cubeBoundaryMappingSpace (n - 1) ∅ Finset.univ

/-- The objects `x = false`, `y = true` of `E_X`.
See more: Lurie, Higher Algebra, Remark 4.1.6.6.
Catalogue: ht-con-the-simplicially-enriched-category-e-x-associated-to-a-simpl. -/
def EnrichedArrow (_X : SSet.{u}) : Type := Bool

/-- `Map_{E_X}`: `Map(x, x) = Map(y, y) = Δ⁰`, `Map(x, y) = X`, `Map(y, x) = ∅`.
See more: Lurie, Higher Algebra, Remark 4.1.6.6.
Catalogue: ht-con-the-simplicially-enriched-category-e-x-associated-to-a-simpl. -/
def EnrichedArrow.hom (X : SSet.{u}) (a b : Bool) : SSet.{u} :=
  match a, b with
  | false, true => X
  | true, false => ((⊥ : X.Subcomplex) : SSet.{u})
  | _, _ => 𝟙_ SSet.{u}

/-- Composition in `E_X`: unitors, and the unique map out of anything with an empty factor.
See more: Lurie, Higher Algebra, Remark 4.1.6.6.
Catalogue: ht-con-the-simplicially-enriched-category-e-x-associated-to-a-simpl. -/
def EnrichedArrow.comp (X : SSet.{u}) (a b c : Bool) : hom X a b ⊗ hom X b c ⟶ hom X a c :=
  match a, b, c with
  | false, false, false => (λ_ _).hom
  | false, false, true => (λ_ _).hom
  | false, true, true => (ρ_ _).hom
  | true, true, true => (λ_ _).hom
  | true, false, _ => fst _ _ ≫ (Subcomplex.isInitialBot (X := X)).to _
  | false, true, false => snd _ _ ≫ (Subcomplex.isInitialBot (X := X)).to _
  | true, true, false => snd _ _ ≫ (Subcomplex.isInitialBot (X := X)).to _

/-- `E_X` as a simplicially enriched category.
See more: Lurie, Higher Algebra, Remark 4.1.6.6.
Catalogue: ht-con-the-simplicially-enriched-category-e-x-associated-to-a-simpl. -/
instance (X : SSet.{u}) : EnrichedCategory SSet.{u} (EnrichedArrow X) where
  Hom := EnrichedArrow.hom X
  id a := match (a : Bool) with
    | false => 𝟙 (𝟙_ SSet.{u})
    | true => 𝟙 (𝟙_ SSet.{u})
  comp := EnrichedArrow.comp X
  id_comp a b := by
    cases a <;> cases b <;> ext n x <;> first | rfl | (obtain ⟨_, h⟩ := x; tauto)
  comp_id a b := by
    cases a <;> cases b <;> ext n x <;> first | rfl | (obtain ⟨_, h⟩ := x; tauto)
  assoc a b c d := by
    cases a <;> cases b <;> cases c <;> cases d <;> ext n x <;>
      first | rfl | (obtain ⟨_, _⟩ := x.1) | (obtain ⟨_, h⟩ := x.2.1; tauto)

end SSet
