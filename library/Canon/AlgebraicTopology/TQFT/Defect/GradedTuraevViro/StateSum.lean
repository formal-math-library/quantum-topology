import Canon.AlgebraicTopology.TQFT.Defect.GradedTuraevViro.Labelling
import Canon.AlgebraicTopology.TQFT.Defect.Functor
import Canon.AlgebraicTopology.TQFT.Defect.Stratification
import Canon.Topology.ThreeManifold.TuraevViro.StateSum
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Basis

open CategoryTheory MonoidalCategory PivotalCategory
open scoped TensorProduct DirectSum

noncomputable section

local notation "𝔼" n:max => EuclideanSpace ℝ (Fin n)
local notation "𝓡" n:max => modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n))
local notation "𝓑" n:max =>
  ModelWithCorners.prod (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n)))
    (modelWithCornersEuclideanHalfSpace 1)

namespace GradedTuraevViro

variable {k : Type*} [Field k] {C : Type*} [Category C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [LeftRigidCategory C] [PivotalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [IsSphericalFusion C k] {G : Type*} [Group G] {ι : Type*} [Finite ι]
  (A : SphericalFusionGrading k C G ι) {R : Type*}

/-- The objects `x_{c(r₁)}^{ε₁}, …, x_{c(r_m)}^{ε_m}` of a signed word (`x^+ = x`, `x^- = ᘁx`).
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs, p. 50, eq. (4.8).
Catalogue: qt-con-edge-vector-space-hc-e-of-a-colouring. -/
def wordObj (c : R → ι) (w : List (R × Bool)) : List C :=
  w.map fun a => SphericalGraph.signedObj (A.obj (c a.1)) a.2

/-- The edge space `H_c(e)`: the projective limit of `Hom(1, x_{c(r_{σ1})}^{ε_{σ1}} ⊗ ⋯)` over the
rotations `σ ∈ C_m` (indexed by `n ∈ ℕ`, periodic mod `m`, `m := 1` for the empty word), along the
cyclic isomorphisms `z` of the pivotal structure.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs, p. 50, eq. (4.8).
Catalogue: qt-con-edge-vector-space-hc-e-of-a-colouring. -/
def edgeSpace (c : R → ι) (w : List (R × Bool)) :
    Submodule k (∀ n : ℕ, MultiplicitySpace (wordObj A c (w.rotate n))) where
  carrier := {v | (∀ n m (h : wordObj A c (w.rotate n) = wordObj A c (w.rotate m)),
      n ≡ m [MOD max w.length 1] → v n ≫ eqToHom (congrArg tensorList h) = v m) ∧
    ∀ n l B (h : wordObj A c (w.rotate (n + 1)) = l ++ [B])
      (h' : wordObj A c (w.rotate n) = B :: l),
      rotateMultiplicity k l B (pivot B) (v (n + 1) ≫ eqToHom (congrArg tensorList h)) =
        v n ≫ eqToHom (congrArg tensorList h')}
  add_mem' ha hb := ⟨fun n m h hnm => by
      simp only [Pi.add_apply, Preadditive.add_comp, ha.1 n m h hnm, hb.1 n m h hnm],
    fun n l B h h' => by
      simp only [Pi.add_apply, Preadditive.add_comp, map_add, ha.2 n l B h h', hb.2 n l B h h']⟩
  zero_mem' := ⟨fun _ _ _ _ => by simp only [Pi.zero_apply, Limits.zero_comp],
    fun _ _ _ _ _ => by simp only [Pi.zero_apply, Limits.zero_comp, map_zero]⟩
  smul_mem' a v hv := ⟨fun n m h hnm => by
      simp only [Pi.smul_apply, Linear.smul_comp, hv.1 n m h hnm],
    fun n l B h h' => by simp only [Pi.smul_apply, Linear.smul_comp, map_smul, hv.2 n l B h h']⟩

/-- The transport `H_c(w) → H_{c'}(w')` between the edge spaces of two signed words with the same
objects, `(vₙ) ↦ (vₙ ≫ eqToHom)` (the letters may be strata of different spaces).
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs, §4.3.1, eqs. (4.12)-(4.13).
Catalogue: qt-con-the-defect-tqft-ztriv-a. -/
def edgeSpaceMap {R' : Type*} {c : R → ι} {c' : R' → ι} {w : List (R × Bool)}
    {w' : List (R' × Bool)} (h : wordObj A c w = wordObj A c' w') :
    edgeSpace A c w →ₗ[k] edgeSpace A c' w' :=
  have hn : ∀ n, wordObj A c (w.rotate n) = wordObj A c' (w'.rotate n) := fun n => by
    simp only [wordObj, List.map_rotate] at h ⊢; rw [h]
  have hl : w.length = w'.length := by
    simpa only [wordObj, List.length_map] using congrArg List.length h
  { toFun := fun v => ⟨fun n => v.1 n ≫ eqToHom (congrArg tensorList (hn n)),
      fun n m e hnm => by
        dsimp only
        rw [← v.2.1 n m ((hn n).trans (e.trans (hn m).symm)) (hl ▸ hnm), Category.assoc,
          Category.assoc, eqToHom_trans, eqToHom_trans],
      fun n l B e e' => by
        dsimp only
        rw [Category.assoc, Category.assoc, eqToHom_trans, eqToHom_trans]
        exact v.2.2 n l B ((hn _).trans e) ((hn n).trans e')⟩
    map_add' := fun _ _ => Subtype.ext (funext fun _ => Preadditive.add_comp _ _ _ _ _ _)
    map_smul' := fun _ _ => Subtype.ext (funext fun _ => Linear.smul_comp _ _ _ _ _ _) }

/-- `edgeSpaceMap` as an isomorphism `H_c(w) ≅ H_{c'}(w')`.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs, §4.3.1, eqs. (4.12)-(4.13).
Catalogue: qt-con-the-defect-tqft-ztriv-a. -/
def edgeSpaceEquiv {R' : Type*} {c : R → ι} {c' : R' → ι} {w : List (R × Bool)}
    {w' : List (R' × Bool)} (h : wordObj A c w = wordObj A c' w') :
    edgeSpace A c w ≃ₗ[k] edgeSpace A c' w' :=
  { edgeSpaceMap A h with
    invFun := edgeSpaceMap A h.symm
    left_inv := fun v => Subtype.ext (funext fun n => by
      show (v.1 n ≫ eqToHom _) ≫ eqToHom _ = v.1 n
      rw [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id])
    right_inv := fun v => Subtype.ext (funext fun n => by
      show (v.1 n ≫ eqToHom _) ≫ eqToHom _ = v.1 n
      rw [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]) }

/-- The nested caps `⟨w⟩ ⊗ ⟨w̄⟩ → 𝟙` closing a word against its reversed word, innermost first.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs, p. 50, eq. (4.9).
Catalogue: qt-con-pairing-ev-e-and-copairing-coev-e-for-an-edge. -/
def wordCap (c : R → ι) : (w : List (R × Bool)) →
    (tensorList (wordObj A c w) ⊗ tensorList (wordObj A c (FreeGroup.invRev w)) ⟶ 𝟙_ C)
  | [] => (λ_ (𝟙_ C)).hom
  | a :: w => ((tensorListAppendIso [SphericalGraph.signedObj (A.obj (c a.1)) a.2]
        (wordObj A c w)).hom ⊗ₘ (eqToHom (congrArg tensorList
          ((congrArg (List.map _) FreeGroup.invRev_cons).trans (List.map_append ..))) ≫
        (tensorListAppendIso (wordObj A c (FreeGroup.invRev w))
          [SphericalGraph.signedObj (A.obj (c a.1)) (!a.2)]).hom)) ≫
      (α_ _ _ _).hom ≫ SphericalGraph.signedObj (A.obj (c a.1)) a.2 ◁ (α_ _ _ _).inv ≫
      SphericalGraph.signedObj (A.obj (c a.1)) a.2 ◁ (wordCap c w ▷ _) ≫
      SphericalGraph.signedObj (A.obj (c a.1)) a.2 ◁ (λ_ _).hom ≫
      SphericalGraph.legCap (fun X => pivot X) (A.obj (c a.1)) a.2

/-- The component `v ↦ v₀ ∈ Hom(1, x_{c(r₁)}^{ε₁} ⊗ ⋯)` of the unrotated word.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs, p. 50, eq. (4.9).
Catalogue: qt-con-pairing-ev-e-and-copairing-coev-e-for-an-edge. -/
def edgeComponent (c : R → ι) (w : List (R × Bool)) :
    edgeSpace A c w →ₗ[k] MultiplicitySpace (wordObj A c w) :=
  Linear.rightComp k (𝟙_ C) (eqToHom (congrArg (fun l => tensorList (wordObj A c l))
    (List.rotate_zero w))) ∘ₗ LinearMap.proj 0 ∘ₗ (edgeSpace A c w).subtype

/-- The pairing `ev(e) : H_c(e) ⊗ H_c(ē) → k`, `(φ, ψ) ↦ caps ∘ (φ₀ ⊗ ψ₀)`, `ē` the reversed word.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs, p. 50, eq. (4.9).
Catalogue: qt-con-pairing-ev-e-and-copairing-coev-e-for-an-edge. -/
def edgePairing (c : R → ι) (w : List (R × Bool)) :
    edgeSpace A c w →ₗ[k] edgeSpace A c (FreeGroup.invRev w) →ₗ[k] k :=
  (LinearMap.mk₂ k (fun (φ : MultiplicitySpace (wordObj A c w))
      (ψ : MultiplicitySpace (wordObj A c (FreeGroup.invRev w))) =>
        unitScalar C k ((λ_ (𝟙_ C)).inv ≫ (φ ⊗ₘ ψ) ≫ wordCap A c w))
    (by intros; simp only [MonoidalCategory.tensorHom_def, MonoidalPreadditive.add_whiskerRight,
      Preadditive.add_comp, Category.assoc, Preadditive.comp_add, map_add])
    (by intros; simp only [MonoidalCategory.tensorHom_def, MonoidalLinear.smul_whiskerRight,
      Linear.smul_comp, Category.assoc, Linear.comp_smul, map_smul, smul_eq_mul])
    (by intros; simp only [MonoidalCategory.tensorHom_def, MonoidalPreadditive.whiskerLeft_add,
      Preadditive.comp_add, Preadditive.add_comp, Category.assoc, map_add])
    (by intros; simp only [MonoidalCategory.tensorHom_def, MonoidalLinear.whiskerLeft_smul,
      Linear.comp_smul, Linear.smul_comp, Category.assoc, map_smul, smul_eq_mul])).compl₁₂
    (edgeComponent A c w) (edgeComponent A c (FreeGroup.invRev w))

/-- The copairing `coev(e) ∈ H_c(ē) ⊗ H_c(e)`: the element `ω` with `(ev(e)(φ, -) ⊗ 1)(ω) = φ` for
all `φ` (unique when `ev(e)` is non-degenerate; an arbitrary choice otherwise).
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs, p. 50, eq. (4.9).
Catalogue: qt-con-pairing-ev-e-and-copairing-coev-e-for-an-edge. -/
def edgeCopairing (c : R → ι) (w : List (R × Bool)) :
    edgeSpace A c (FreeGroup.invRev w) ⊗[k] edgeSpace A c w :=
  @Classical.epsilon _ ⟨0⟩ fun ω => ∀ φ,
    TensorProduct.lift ((LinearMap.lsmul k (edgeSpace A c w)).comp (edgePairing A c w φ)) ω = φ

open scoped Classical in
/-- Dual bases of `H_c(e)` and `H_c(ē)` for `ev(e)`; `coev(e) = ∑ᵢ dualᵢ ⊗ basisᵢ`.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs, p. 50, eq. (4.9).
Catalogue: qt-con-pairing-ev-e-and-copairing-coev-e-for-an-edge. -/
structure EdgeDualBases [IsSphericalFusion C k] (c : R → ι) (w : List (R × Bool)) where
  /-- The index set. -/
  index : Type
  /-- The basis of `H_c(e)`. -/
  basis : Module.Basis index k (edgeSpace A c w)
  /-- The dual basis of `H_c(ē)`. -/
  dual : Module.Basis index k (edgeSpace A c (FreeGroup.invRev w))
  /-- The two bases are dual for `ev(e)`: `ev(basisᵢ, dualⱼ) = δᵢⱼ`. -/
  pairing : ∀ i j, edgePairing A c w (basis i) (dual j) = if i = j then 1 else 0

/-- The signed word read around the vertex of the dart `h` of a graph on `S²`: the region of each
leg (read at its outgoing dart) and its orientation, clockwise from `h`.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs, §4.3, item (iii), eq. (4.11).
Catalogue: qt-con-canonical-vector-fa-assigned-to-an-interior-vertex. -/
def dartWord {H : Type} [Finite H] (Γ : SphericalGraph H) (region : H → R) (h : H) :
    List (R × Bool) :=
  (List.range (Function.minimalPeriod Γ.rotation h)).map fun n =>
    (cond (Γ.isOut ((Γ.rotation ^ n) h)) (region ((Γ.rotation ^ n) h))
      (region (Γ.edgeInv ((Γ.rotation ^ n) h))), Γ.isOut ((Γ.rotation ^ n) h))

/-- The edge of a graph on `S²` through the dart `h`, named by its outgoing dart.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs, §4.3, item (iii), eq. (4.11).
Catalogue: qt-con-turaev-viro-state-sum. -/
def outDart {H : Type} [Finite H] (Γ : SphericalGraph H) (h : H) : {h // Γ.isOut h} :=
  if hh : Γ.isOut h then ⟨h, hh⟩ else ⟨Γ.edgeInv h, by
    rw [Γ.isOut_edgeInv]
    cases hb : Γ.isOut h
    · rfl
    · exact absurd hb hh⟩

variable {A} in
/-- The vertex vector `F_A(Γ_ν)`: the Reshetikhin–Turaev evaluation of the coloured graph `Γ_ν`
on `∂B_ν ≅ S²`, as a scalar, on the coupons at its vertices (one per edge at `ν`).
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs, §4.3, item (iii), eq. (4.11).
Catalogue: qt-con-canonical-vector-fa-assigned-to-an-interior-vertex. -/
def vertexVector (E : RTEvaluation C k fun X => pivot X) {H : Type} [Finite H]
    (Γ : SphericalGraph H) (col : Γ.Coloring C) (φ : Γ.Coupons col) : k :=
  unitScalar C k (E.eval Γ col φ)

/-- A stratified surface, combinatorially: its `1`-strata with `D^G`-labels, its vertices with the
signed words of small positive loops around them, and the number of its `2`-strata.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs, §4.3, eq. (4.10).
Catalogue: qt-con-vector-space-hc-assigned-to-a-boundary-component-from-its-ve. -/
structure SurfaceSkeleton (G : Type*) where
  /-- The `1`-strata. -/
  Line : Type
  /-- The `0`-strata. -/
  Vertex : Type
  [finiteLine : Finite Line]
  [finiteVertex : Finite Vertex]
  /-- The number of `2`-strata. -/
  faces : ℕ
  /-- The `D^G`-label of the `2`-stratum of the bordism ending on each line. -/
  label : Line → G
  /-- The loop word around each vertex. -/
  word : Vertex → List (Line × Bool)

attribute [instance] SurfaceSkeleton.finiteLine SurfaceSkeleton.finiteVertex

/-- The reversed surface `Σ^rev`: every loop word reversed.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs, §4.3.2, item (iii), eq. (4.17).
Catalogue: qt-con-vector-space-hc-assigned-to-a-boundary-component-from-its-ve. -/
abbrev SurfaceSkeleton.reverse (S : SurfaceSkeleton G) : SurfaceSkeleton G :=
  { S with word := fun ν => FreeGroup.invRev (S.word ν) }

/-- `H_c(Σ) = ⊗_ν H_c(Σ, ν)`, each `H_c(Σ, ν)` the edge space of the loop word around `ν`.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs, §4.3, eq. (4.10).
Catalogue: qt-con-vector-space-hc-assigned-to-a-boundary-component-from-its-ve. -/
abbrev boundarySpace (S : SurfaceSkeleton G) (c : S.Line → ι) : Type _ :=
  ⨂[k] ν : S.Vertex, edgeSpace A c (S.word ν)

open Classical in
/-- The decorated surface `Y` has the skeleton `S`: its `1`-strata are the lines of `S`, with their
labels, its `0`-strata are the vertices of `S`, with their loop words, and it has as many `2`-strata
as `S` has faces.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs, §4.3, eq. (4.10).
Catalogue: qt-con-vector-space-hc-assigned-to-a-boundary-component-from-its-ve. -/
structure SurfaceSkeleton.Realisation {G : Type*} [Group G] {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (𝔼 2) Y] (S : SurfaceSkeleton G)
    (s : OrientedStratification (fun j => (DefectData₃.ofGroup G).labels (j + 1)) (𝔼 2) Y) where
  /-- The `1`-stratum of each line. -/
  line : S.Line ≃ s.strataOfDim 1
  /-- The `0`-stratum of each vertex. -/
  vertex : S.Vertex ≃ s.strataOfDim 0
  /-- `faces` is the number of `2`-strata. -/
  faces_eq : S.faces = Nat.card (s.strataOfDim 2)
  /-- The label of a line is the label of its `1`-stratum. -/
  label_eq : ∀ e, ∀ y ∈ (line e : Set Y), s.label y = ⟨1, S.label e⟩
  /-- The loop word of each vertex, read in `Y`'s orientation, is the folding word of its line in
  `Y × ℝ` at a vertex that is not negative, and the reverse of that folding word at a negative
  vertex. -/
  word_isFolding : ∀ β, ∀ y ∈ (vertex β : Set Y),
    (OrientedStratification.prodReal (L := fun _ => Set Y) s.byStrata).IsFolding
      ((𝓡 2).prod (modelWithCornersSelf ℝ ℝ)) (y, 0) (.inr (((if ∃ c : ℝ, c < 0 ∧
        s.orient y = c • 1 then FreeGroup.invRev (S.word β) else S.word β).map fun a =>
        ((⟨2, (line a.1 : Set Y)⟩ : Σ _ : ℕ, Set Y), cond a.2 (1 : ℤˣ) (-1)) : List _) : Cycle _))

/-- The colourings of `D^G`-labels `ℓ`: `c(r) ∈ I_{ℓ(r)}`.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs, §4.3.2, item (i).
Catalogue: qt-con-total-pre-projection-vector-space-h-m. -/
abbrev labelColoring (ℓ : R → G) : Type _ := {c : R → ι // ∀ r, A.deg (c r) = ℓ r}

/-- The pre-projection space `H(Σ) = ⊕_c H_c(Σ)` over the colourings of `Σ` (`Σ = ∂M`).
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs, §4.3.2, item (i).
Catalogue: qt-con-total-pre-projection-vector-space-h-m. -/
abbrev preStateSpace (S : SurfaceSkeleton G) : Type _ :=
  ⨁ c : labelColoring A S.label, boundarySpace A S c.1

/-- The spherical dimension `dim x = tr(1_x) ∈ k`.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs, §4.3.2, eq. (4.16).
Catalogue: qt-con-turaev-viro-state-sum. -/
def sphericalDim (x : C) : k := unitScalar C k (leftDim x)

/-- `dim A₁ = ∑_{i ∈ I₁} dim(x_i)²`, the dimension of the trivial component.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs, §4.3.2, eq. (4.16).
Catalogue: qt-con-turaev-viro-state-sum. -/
def globalDimOne : k := ∑ᶠ i : {i // A.deg i = 1}, sphericalDim (A.obj i.1) ^ 2

/-- A state-sum datum for a fine refined `D^G`-bordism `M : Σ₀ → Σ₁` with `2`-strata `R`: labels,
Euler characteristics, `|M₃|`, the ends' `1`-strata as boundaries of `2`-strata, the interior
vertices `ν` with graphs `Γ_ν` (darts coloured by the region of their edge), and the matching of the
coupons of the `Γ_ν` with the two ends of each interior edge and with the vertices of `Σ₀`, `Σ₁`
(loop words: edges oriented into `ν`; `Σ₀` with its orientation, `Σ₁` reversed). `M` is compact:
finitely many regions, vertices and edges.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs, §4.3.2, eq. (4.16).
Catalogue: qt-con-turaev-viro-state-sum. -/
structure StateSumDatum (S₀ S₁ : SurfaceSkeleton G) (R : Type) [Finite R] where
  /-- The `D^G`-label of each `2`-stratum. -/
  label : R → G
  /-- The Euler characteristic `χ(r)` of each `2`-stratum. -/
  euler : R → ℤ
  /-- `|M₃|`. -/
  bulk : ℕ
  /-- The `2`-stratum ending on each line of `Σ₀`. -/
  bd₀ : S₀.Line → R
  /-- The `2`-stratum ending on each line of `Σ₁`. -/
  bd₁ : S₁.Line → R
  /-- The labels of `Σ₀` are those of `M`. -/
  label_bd₀ : ∀ e, label (bd₀ e) = S₀.label e
  /-- The labels of `Σ₁` are those of `M`. -/
  label_bd₁ : ∀ e, label (bd₁ e) = S₁.label e
  /-- The interior vertices `ν`. -/
  Vert : Type
  [finiteVert : Finite Vert]
  /-- The darts of `Γ_ν`. -/
  Dart : Vert → Type
  [finiteDart : ∀ ν, Finite (Dart ν)]
  /-- The graph `Γ_ν` on the small sphere `∂B_ν`. -/
  graph : ∀ ν, SphericalGraph (Dart ν)
  /-- The `2`-stratum of the edge of each dart. -/
  region : ∀ ν, Dart ν → R
  /-- The start dart of each coupon. -/
  isStart : ∀ ν, Dart ν → Bool
  /-- Every vertex of `Γ_ν` has a start dart. -/
  exists_start : ∀ ν h, ∃ s, isStart ν s ∧ (graph ν).rotation.SameCycle h s
  /-- Every vertex of `Γ_ν` has one start dart. -/
  start_unique : ∀ ν s t, isStart ν s → isStart ν t → (graph ν).rotation.SameCycle s t → s = t
  /-- The interior edges. -/
  IEdge : Type
  [finiteIEdge : Finite IEdge]
  /-- The coupon site of each end of an interior edge and of each boundary vertex. -/
  site : IEdge × Bool ⊕ S₀.Vertex ⊕ S₁.Vertex ≃ Σ ν, {d // isStart ν d}
  /-- The two ends of an interior edge read mutually reversed words. -/
  word_edge : ∀ e, dartWord (graph (site (.inl (e, false))).1) (region _)
      (site (.inl (e, false))).2.1 = FreeGroup.invRev (dartWord (graph (site (.inl (e, true))).1)
        (region _) (site (.inl (e, true))).2.1)
  /-- The site of a vertex of `Σ₀` reads its loop word. -/
  word_in : ∀ β, dartWord (graph (site (.inr (.inl β))).1) (region _) (site (.inr (.inl β))).2.1 =
    (S₀.word β).map (Prod.map bd₀ id)
  /-- The site of a vertex of `Σ₁` reads its reversed loop word. -/
  word_out : ∀ β, dartWord (graph (site (.inr (.inr β))).1) (region _)
    (site (.inr (.inr β))).2.1 = (FreeGroup.invRev (S₁.word β)).map (Prod.map bd₁ id)

attribute [instance] StateSumDatum.finiteVert StateSumDatum.finiteIEdge
attribute [instance] StateSumDatum.finiteDart

namespace StateSumDatum

variable {S₀ S₁ : SurfaceSkeleton G} {R : Type} [Finite R] (D : StateSumDatum S₀ S₁ R)

/-- The colouring of `Γ_ν` by a colouring `c` of `M`: each dart by `x_{c(region)}`.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs, §4.3, item (iii), eq. (4.11).
Catalogue: qt-con-canonical-vector-fa-assigned-to-an-interior-vertex. -/
def coloring (c : R → ι) (ν : D.Vert) : (D.graph ν).Coloring C :=
  ⟨fun h => A.obj (c (D.region ν h)), D.isStart ν, D.exists_start ν, D.start_unique ν⟩

/-- A vector of a word equal to the loop word at the dart `d` of `Γ_ν` as a coupon there.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs, §4.3, item (iii), eq. (4.11).
Catalogue: qt-con-canonical-vector-fa-assigned-to-an-interior-vertex. -/
def dartCoupon (c : R → ι) (ν : D.Vert) (d : D.Dart ν) {l : List C}
    (h : l = wordObj A c (dartWord (D.graph ν) (D.region ν) d)) (φ : 𝟙_ C ⟶ tensorList l) :
    MultiplicitySpace ((D.graph ν).signedColors (D.coloring A c ν).color d) :=
  φ ≫ eqToHom (congrArg tensorList (h.trans (by
    simp only [SphericalGraph.signedColors, dartWord, wordObj, List.map_map]
    congr 1; funext n
    simp only [Function.comp_apply, SphericalGraph.edgeColor, coloring]
    cases (D.graph ν).isOut (((D.graph ν).rotation ^ n) d) <;> rfl)))

/-- A vector of a word equal to the loop word at the site `x` as a coupon of `Γ_ν` there.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs, §4.3.2, eq. (4.16).
Catalogue: qt-con-turaev-viro-state-sum. -/
def toCoupon (c : R → ι) (x : D.IEdge × Bool ⊕ S₀.Vertex ⊕ S₁.Vertex) {l : List C}
    (h : l = wordObj A c (dartWord (D.graph (D.site x).1) (D.region _) (D.site x).2.1))
    (φ : 𝟙_ C ⟶ tensorList l) : MultiplicitySpace
      ((D.graph (D.site x).1).signedColors (D.coloring A c (D.site x).1).color (D.site x).2.1) :=
  D.dartCoupon A c (D.site x).1 (D.site x).2.1 h φ

/-- The vertex vector `F_A(Γ_ν) ∈ H_c(∂B_ν)* = (⊗_d H_c(d))*`, `d` the coupons of `Γ_ν` and
`H_c(d)` the edge space of the loop word read at `d`: on a product of basis vectors, the evaluation
`vertexVector` of `Γ_ν` with those vectors as coupons, extended linearly.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs, §4.3, item (iii), eq. (4.11).
Catalogue: qt-con-canonical-vector-fa-assigned-to-an-interior-vertex. -/
def vertexFunctional (E : RTEvaluation C k fun X => pivot X) (c : R → ι) (ν : D.Vert)
    {κ : {d // D.isStart ν d} → Type}
    (b : ∀ d, Module.Basis (κ d) k (edgeSpace A c (dartWord (D.graph ν) (D.region ν) d.1))) :
    Module.Dual k (⨂[k] d : {d // D.isStart ν d},
      edgeSpace A c (dartWord (D.graph ν) (D.region ν) d.1)) :=
  (Basis.piTensorProduct b).constr k fun α => vertexVector E (D.graph ν) (D.coloring A c ν)
    fun d hd => D.dartCoupon A c ν d (by rw [List.rotate_zero]) ((b ⟨d, hd⟩ (α ⟨d, hd⟩)).1 0)

/-- The loop word of the interior edge `e`, read at its `true` end.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs, §4.3.2, eq. (4.16).
Catalogue: qt-con-turaev-viro-state-sum. -/
abbrev edgeWord (e : D.IEdge) : List (R × Bool) :=
  dartWord (D.graph (D.site (.inl (e, true))).1) (D.region _) (D.site (.inl (e, true))).2.1

/-- The link skeleton of the vertex `ν`: `Γ_ν` as a stratified sphere `∂B_ν`, its lines the edges of
`Γ_ν` (named by their outgoing darts, labelled by their regions), its vertices the coupons, each
with the signed word of the edges around it, its faces those of `Γ_ν`.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs, §4.3, item (iii), eq. (4.11).
Catalogue: qt-con-turaev-viro-state-sum. -/
def linkSkeleton (ν : D.Vert) : SurfaceSkeleton G where
  Line := {h // (D.graph ν).isOut h}
  Vertex := {d // D.isStart ν d}
  faces := SphericalGraph.orbitCount
    (Subgroup.zpowers ((D.graph ν).rotation * (D.graph ν).edgeInv))
  label h := D.label (D.region ν h.1)
  word d := (List.range (Function.minimalPeriod (D.graph ν).rotation d.1)).map fun n =>
    (outDart (D.graph ν) (((D.graph ν).rotation ^ n) d.1),
      (D.graph ν).isOut (((D.graph ν).rotation ^ n) d.1))

/-- The coupons: dual bases at the two ends of each interior edge, boundary basis vectors.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs, §4.3.2, eq. (4.16).
Catalogue: qt-con-turaev-viro-state-sum. -/
def coupon (c : R → ι) {c₀ : S₀.Line → ι} {c₁ : S₁.Line → ι} (h₀ : c ∘ D.bd₀ = c₀)
    (h₁ : c ∘ D.bd₁ = c₁) (db : ∀ e, EdgeDualBases A c (D.edgeWord e))
    (d₀ : ∀ β, EdgeDualBases A c₀ (S₀.word β)) (d₁ : ∀ β, EdgeDualBases A c₁ (S₁.word β))
    (α : ∀ e, (db e).index) (α₀ : ∀ β, (d₀ β).index) (α₁ : ∀ β, (d₁ β).index) :
    ∀ x, MultiplicitySpace ((D.graph (D.site x).1).signedColors
      (D.coloring A c (D.site x).1).color (D.site x).2.1)
  | .inl (e, true) => D.toCoupon A c _ (by rw [List.rotate_zero]) (((db e).basis (α e)).1 0)
  | .inl (e, false) => D.toCoupon A c _ (by rw [List.rotate_zero, D.word_edge])
      (((db e).dual (α e)).1 0)
  | .inr (.inl β) => D.toCoupon A c _ (by
      rw [List.rotate_zero, D.word_in, ← h₀]; simp only [wordObj, List.map_map]; rfl)
      (((d₀ β).basis (α₀ β)).1 0)
  | .inr (.inr β) => D.toCoupon A c _ (by
      rw [List.rotate_zero, D.word_out, ← h₁]; simp only [wordObj, List.map_map]; rfl)
      (((d₁ β).dual (α₁ β)).1 0)

/-- The contracted vertex vectors `ev(⊗_ν F_A(Γ_ν))` on boundary basis vectors, `ev` expanded in
dual bases of the interior edges.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs, §4.3.2, eq. (4.16).
Catalogue: qt-con-turaev-viro-state-sum. -/
def amplitude (E : RTEvaluation C k fun X => pivot X) (c : R → ι) {c₀ : S₀.Line → ι}
    {c₁ : S₁.Line → ι} (h₀ : c ∘ D.bd₀ = c₀) (h₁ : c ∘ D.bd₁ = c₁)
    (db : ∀ e, EdgeDualBases A c (D.edgeWord e)) (d₀ : ∀ β, EdgeDualBases A c₀ (S₀.word β))
    (d₁ : ∀ β, EdgeDualBases A c₁ (S₁.word β)) (α₀ : ∀ β, (d₀ β).index)
    (α₁ : ∀ β, (d₁ β).index) : k :=
  ∑ᶠ α : (∀ e, (db e).index), ∏ᶠ ν, vertexVector E (D.graph ν) (D.coloring A c ν) fun d hd =>
    cast (congrArg (fun s : (Σ ν, {d // D.isStart ν d}) => MultiplicitySpace
        ((D.graph s.1).signedColors (D.coloring A c s.1).color s.2.1))
      (D.site.apply_symm_apply ⟨ν, d, hd⟩))
      (D.coupon A c h₀ h₁ db d₀ d₁ α α₀ α₁ (D.site.symm ⟨ν, d, hd⟩))

/-- The state sum `|M, c| = (dim A₁)^{-|M₃|} ∑_{c̃} (∏_r dim(c̃ r)^{χ(r)}) ev(⊗_ν F_A(Γ_ν))`, a
functional on `H_c(Σ₀) ⊗ H_c(Σ₁^rev)`, the sum over the colourings `c̃` of `M` extending
the boundary colouring `c = (c₀, c₁)`.
Convention: `Σ₀` keeps its orientation and `Σ₁` is reversed; `Υ` then maps `H_c(Σ₀)` to `H_c(Σ₁)`.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs, §4.3.2, eq. (4.16).
Catalogue: qt-con-turaev-viro-state-sum. -/
def stateSum (E : RTEvaluation C k fun X => pivot X) (c₀ : labelColoring A S₀.label)
    (c₁ : labelColoring A S₁.label) (db : ∀ c : R → ι, ∀ e, EdgeDualBases A c (D.edgeWord e))
    (d₀ : ∀ β, EdgeDualBases A c₀.1 (S₀.word β)) (d₁ : ∀ β, EdgeDualBases A c₁.1 (S₁.word β)) :
    Module.Dual k (boundarySpace A S₀ c₀.1 ⊗[k] boundarySpace A S₁.reverse c₁.1) :=
  (((Basis.piTensorProduct fun β => (d₀ β).basis).tensorProduct
    (Basis.piTensorProduct fun β => (d₁ β).dual) : Module.Basis ((∀ β, (d₀ β).index) ×
      ∀ β, (d₁ β).index) k (boundarySpace A S₀ c₀.1 ⊗[k] boundarySpace A S₁.reverse c₁.1))).constr
        (M' := k) k fun α =>
      globalDimOne A ^ (-(D.bulk : ℤ)) * ∑ᶠ c : {c : R → ι // (∀ r, A.deg (c r) = D.label r) ∧
        c ∘ D.bd₀ = c₀.1 ∧ c ∘ D.bd₁ = c₁.1}, (∏ᶠ r, sphericalDim (A.obj (c.1 r)) ^ D.euler r) *
          D.amplitude A E c.1 c.2.2.1 c.2.2.2 (db c.1) d₀ d₁ α.1 α.2

/-- `Z^A_c(M) = (dim A₁^{|π₀(Σ₁²)|} / ∏_{e ∈ π₀(Σ₁¹)} dim c(e)) Υ(|M, c|) : H_c(Σ₀) → H_c(Σ₁)`, `Υ`
through `H_c(Σ₁^rev)* ≅ H_c(Σ₁)` (dual bases for `ev`).
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs, §4.3.2, item (iii), eq. (4.17).
Catalogue: qt-con-linear-map-z-a-m-for-a-bordism-with-split-boundary. -/
def coloredMap (E : RTEvaluation C k fun X => pivot X) (c₀ : labelColoring A S₀.label)
    (c₁ : labelColoring A S₁.label) (db : ∀ c : R → ι, ∀ e, EdgeDualBases A c (D.edgeWord e))
    (d₀ : ∀ β, EdgeDualBases A c₀.1 (S₀.word β)) (d₁ : ∀ β, EdgeDualBases A c₁.1 (S₁.word β)) :
    boundarySpace A S₀ c₀.1 →ₗ[k] boundarySpace A S₁ c₁.1 :=
  (Basis.piTensorProduct fun β => (d₀ β).basis).constr k fun α₀ =>
    (globalDimOne A ^ S₁.faces / ∏ᶠ e, sphericalDim (A.obj (c₁.1 e))) • ∑ᶠ α₁ : (∀ β, (d₁ β).index),
      D.stateSum A E c₀ c₁ db d₀ d₁ ((⨂ₜ[k] β, (d₀ β).basis (α₀ β)) ⊗ₜ
        (⨂ₜ[k] β, (d₁ β).dual (α₁ β))) • ⨂ₜ[k] β, (d₁ β).basis (α₁ β)

open scoped Classical in
/-- `Z^A(M) = ∑_c Z^A_c(M) : H(Σ₀) → H(Σ₁)`, the sum over the boundary colourings `c = (c₀, c₁)`.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs, §4.3.2, item (iii), eq. (4.17).
Catalogue: qt-con-linear-map-z-a-m-for-a-bordism-with-split-boundary. -/
def linearMap (E : RTEvaluation C k fun X => pivot X)
    (db : ∀ c : R → ι, ∀ e, EdgeDualBases A c (D.edgeWord e))
    (d₀ : ∀ c : labelColoring A S₀.label, ∀ β, EdgeDualBases A c.1 (S₀.word β))
    (d₁ : ∀ c : labelColoring A S₁.label, ∀ β, EdgeDualBases A c.1 (S₁.word β)) :
    preStateSpace A S₀ →ₗ[k] preStateSpace A S₁ :=
  ∑ᶠ c : labelColoring A S₀.label × labelColoring A S₁.label,
    DirectSum.lof k _ (fun c : labelColoring A S₁.label => boundarySpace A S₁ c.1) c.2 ∘ₗ
      D.coloredMap A E c.1 c.2 db (d₀ c.1) (d₁ c.2) ∘ₗ
      DirectSum.component k _ (fun c : labelColoring A S₀.label => boundarySpace A S₀ c.1) c.1

end StateSumDatum

/-- If permutations preserve a function `f`, and their group carries each point `x` to a chosen
representative of `f x`, then the group has one orbit for each value of `f`. -/
theorem orbitCount_closure_eq_card {H κ : Type} {S : Set (Equiv.Perm H)} (f : H → κ) (r : κ → H)
    (hf : ∀ i, f (r i) = i) (hS : ∀ σ ∈ S, ∀ x, f (σ x) = f x)
    (hr : ∀ x, ∃ g ∈ Subgroup.closure S, g x = r (f x)) :
    SphericalGraph.orbitCount (Subgroup.closure S) = Nat.card κ := by
  have hinv : ∀ g ∈ Subgroup.closure S, ∀ x, f (g x) = f x := fun g hg => by
    induction hg using Subgroup.closure_induction with
    | mem σ hσ => exact hS σ hσ
    | one => exact fun _ => rfl
    | mul g h _ _ ihg ihh => exact fun x => (ihg (h x)).trans (ihh x)
    | inv g _ ih => exact fun x => (ih (g.symm x)).symm.trans (congrArg f (g.apply_symm_apply x))
  refine Nat.card_congr (Equiv.ofBijective (Quotient.lift f ?_) ⟨?_, ?_⟩)
  · rintro a b ⟨⟨g, hg⟩, rfl⟩
    exact hinv g hg b
  · intro a b
    induction a using Quotient.inductionOn with | h x => ?_
    induction b using Quotient.inductionOn with | h y => ?_
    intro hxy
    obtain ⟨g, hg, hgx⟩ := hr x
    obtain ⟨g', hg', hgy⟩ := hr y
    refine Quotient.sound ⟨⟨g⁻¹ * g', mul_mem (inv_mem hg) hg'⟩, ?_⟩
    change g.symm (g' y) = x
    rw [hgy, ← show f x = f y from hxy, ← hgx, g.symm_apply_apply]
  · exact fun i => ⟨Quotient.mk _ (r i), hf i⟩

/-- The darts of the graph `Γ_ν` of a vertex `ν` on the middle level `Σ × {1/2}` of a cylinder, over
a vertex of `Σ` on which `m` lines end. The small sphere around `ν` meets the vertical edges in two
poles and the lines of the middle level in `m` points of the equator. The dart `(i, h, b)` is an end
of the arc cut out by a sheet below (`h = -1`), on (`h = 0`) or above (`h = 1`) the middle level: for
`h = ±1` the arc over the `i`-th line from a pole (`b = false`) to the `i`-th point of the equator
(`b = true`), for `h = 0` the arc from the `i`-th point (`b = false`) to the next (`b = true`), named
at either end by the point there. -/
abbrev CylinderDart (m : ℕ) : Type := Fin m × SignType × Bool

/-- The other end of an arc. -/
def cylinderInv (m : ℕ) [NeZero m] : Equiv.Perm (CylinderDart m) :=
  Function.Involutive.toPerm (fun
    | (i, .neg, b) => (i, .neg, !b)
    | (i, .pos, b) => (i, .pos, !b)
    | (i, .zero, false) => (i + 1, .zero, true)
    | (i, .zero, true) => (i - 1, .zero, false)) (by
      rintro ⟨i, _ | _ | _, _ | _⟩ <;>
        simp only [add_sub_cancel_right, sub_add_cancel, Bool.not_true, Bool.not_false])

/-- The next dart, clockwise, around a pole or a point of the equator. -/
def cylinderRotation (m : ℕ) [NeZero m] : Equiv.Perm (CylinderDart m) where
  toFun
    | (i, .neg, false) => (i + 1, .neg, false)
    | (i, .pos, false) => (i - 1, .pos, false)
    | (i, .neg, true) => (i, .zero, true)
    | (i, .zero, true) => (i, .pos, true)
    | (i, .pos, true) => (i, .zero, false)
    | (i, .zero, false) => (i, .neg, true)
  invFun
    | (i, .neg, false) => (i - 1, .neg, false)
    | (i, .pos, false) => (i + 1, .pos, false)
    | (i, .neg, true) => (i, .zero, false)
    | (i, .zero, true) => (i, .neg, true)
    | (i, .pos, true) => (i, .zero, true)
    | (i, .zero, false) => (i, .pos, true)
  left_inv := by
    rintro ⟨i, _ | _ | _, _ | _⟩ <;> simp only [add_sub_cancel_right, sub_add_cancel]
  right_inv := by
    rintro ⟨i, _ | _ | _, _ | _⟩ <;> simp only [add_sub_cancel_right, sub_add_cancel]

/-- The pole or the point of the equator at a dart. -/
def cylinderPoint {m : ℕ} : CylinderDart m → Fin m ⊕ Bool
  | (_, .neg, false) => .inr false
  | (_, .pos, false) => .inr true
  | (i, _) => .inl i

theorem cylinderPoint_rotation {m : ℕ} [NeZero m] (x : CylinderDart m) :
    cylinderPoint (cylinderRotation m x) = cylinderPoint x := by
  obtain ⟨i, _ | _ | _, _ | _⟩ := x <;> rfl

section

open Fin.NatCast

variable {m : ℕ} [NeZero m]

theorem cylinderRotation_pow_neg (n : ℕ) (i : Fin m) :
    (cylinderRotation m ^ n) (i, .neg, false) = (i + (n : Fin m), .neg, false) := by
  induction n with
  | zero => rw [Nat.cast_zero, add_zero, pow_zero, Equiv.Perm.one_apply]
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, Nat.cast_succ, ← add_assoc]
    rfl

theorem cylinderRotation_pow_pos (n : ℕ) (i : Fin m) :
    (cylinderRotation m ^ n) (i, .pos, false) = (i - (n : Fin m), .pos, false) := by
  induction n with
  | zero => rw [Nat.cast_zero, sub_zero, pow_zero, Equiv.Perm.one_apply]
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, Nat.cast_succ, ← sub_sub]
    rfl

theorem minimalPeriod_cylinderRotation_neg (i : Fin m) :
    Function.minimalPeriod (cylinderRotation m) (i, .neg, false) = m := by
  refine Nat.dvd_antisymm (Function.IsPeriodicPt.minimalPeriod_dvd ?_) ?_
  · rw [Function.IsPeriodicPt, Function.IsFixedPt, Equiv.Perm.iterate_eq_pow,
      cylinderRotation_pow_neg, Fin.natCast_self, add_zero]
  · have h := Function.isPeriodicPt_minimalPeriod (cylinderRotation m) (i, .neg, false)
    rw [Function.IsPeriodicPt, Function.IsFixedPt, Equiv.Perm.iterate_eq_pow,
      cylinderRotation_pow_neg] at h
    exact Fin.natCast_eq_zero.mp (add_eq_left.mp (congrArg Prod.fst h))

theorem minimalPeriod_cylinderRotation_pos (i : Fin m) :
    Function.minimalPeriod (cylinderRotation m) (i, .pos, false) = m := by
  refine Nat.dvd_antisymm (Function.IsPeriodicPt.minimalPeriod_dvd ?_) ?_
  · rw [Function.IsPeriodicPt, Function.IsFixedPt, Equiv.Perm.iterate_eq_pow,
      cylinderRotation_pow_pos, Fin.natCast_self, sub_zero]
  · have h := Function.isPeriodicPt_minimalPeriod (cylinderRotation m) (i, .pos, false)
    rw [Function.IsPeriodicPt, Function.IsFixedPt, Equiv.Perm.iterate_eq_pow,
      cylinderRotation_pow_pos] at h
    exact Fin.natCast_eq_zero.mp (sub_eq_self.mp (congrArg Prod.fst h))

variable (m) in
/-- The graph `Γ_ν` of a vertex `ν` on the middle level of a cylinder, over a vertex of `Σ` with a
loop word of length `m ≥ 1` whose `i`-th letter has the sign `o i`. The sheets over the lines keep
the orientation of the lines, and the arcs of the equator run in the order of the loop word.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs, §4.3.2, item (iv).
Catalogue: qt-con-state-space-z-a-as-the-image-of-the-cylinder-projector. -/
def cylinderGraph (o : Fin m → Bool) : SphericalGraph (CylinderDart m) where
  edgeInv := cylinderInv m
  edgeInv_edgeInv := (cylinderInv m).left_inv
  edgeInv_ne := by
    rintro ⟨i, _ | _ | _, _ | _⟩ h <;>
      exact Bool.noConfusion (congrArg (fun x : CylinderDart m => x.2.2) h)
  rotation := cylinderRotation m
  isOut
    | (i, .neg, b) => b != o i
    | (i, .pos, b) => b == o i
    | (_, .zero, b) => !b
  isOut_edgeInv := by
    rintro ⟨i, _ | _ | _, _ | _⟩ <;> first | rfl | (cases h : o i <;> simp [h, cylinderInv])
  euler := by
    have hb : ∀ i : Fin m, (cylinderRotation m ^ ((-i : Fin m) : ℕ)) (i, .neg, false) =
        (0, .neg, false) :=
      fun i => by rw [cylinderRotation_pow_neg, Fin.cast_val_eq_self, add_neg_cancel]
    have hV : SphericalGraph.orbitCount (Subgroup.zpowers (cylinderRotation m)) = m + 2 := by
      rw [Subgroup.zpowers_eq_closure]
      have hn := fun n => Subgroup.pow_mem _ (Subgroup.mem_closure_singleton_self
        (cylinderRotation m)) n
      refine (orbitCount_closure_eq_card cylinderPoint (fun
        | .inl i => (i, .neg, true)
        | .inr false => (0, .neg, false)
        | .inr true => (0, .pos, false)) ?_ ?_ ?_).trans ?_
      · rintro (i | _ | _) <;> rfl
      · rintro _ rfl
        exact cylinderPoint_rotation
      · rintro ⟨i, _ | _ | _, _ | _⟩
        exacts [⟨_, hn 1, rfl⟩, ⟨_, hn 3, rfl⟩, ⟨_, hn _, hb i⟩, ⟨_, hn 0, rfl⟩, ⟨_, hn i, by
          rw [cylinderRotation_pow_pos, Fin.cast_val_eq_self, sub_self]; rfl⟩, ⟨_, hn 2, rfl⟩]
      · simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin, Fintype.card_bool]
    have hF : SphericalGraph.orbitCount (Subgroup.zpowers (cylinderRotation m * cylinderInv m)) =
        m * 2 := by
      rw [Subgroup.zpowers_eq_closure]
      have hn := fun n => Subgroup.pow_mem _ (Subgroup.mem_closure_singleton_self
        (cylinderRotation m * cylinderInv m)) n
      refine (orbitCount_closure_eq_card (κ := Fin m × Bool) (fun
        | (i, .neg, false) => (i, false)
        | (i, .zero, true) => (i, false)
        | (i, .neg, true) => (i + 1, false)
        | (i, .pos, false) => (i, true)
        | (i, .zero, false) => (i, true)
        | (i, .pos, true) => (i - 1, true)) (fun
        | (i, false) => (i, .neg, false)
        | (i, true) => (i, .pos, false)) ?_ ?_ ?_).trans ?_
      · rintro ⟨i, _ | _⟩ <;> rfl
      · rintro _ rfl ⟨i, _ | _ | _, _ | _⟩
        exacts [congrArg (·, true) (add_sub_cancel_right i 1),
          congrArg (·, false) (sub_add_cancel i 1), rfl, rfl, rfl, rfl]
      · rintro ⟨i, _ | _ | _, _ | _⟩
        exacts [⟨_, hn 2, congrArg (·, SignType.pos, false) (add_sub_cancel_right i 1)⟩,
          ⟨_, hn 2, congrArg (·, SignType.neg, false) (sub_add_cancel i 1)⟩,
          ⟨_, hn 0, rfl⟩, ⟨_, hn 1, rfl⟩, ⟨_, hn 0, rfl⟩, ⟨_, hn 1, rfl⟩]
      · simp only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin,
          Fintype.card_bool]
    have hK : SphericalGraph.orbitCount (Subgroup.closure {cylinderInv m, cylinderRotation m}) =
        1 := by
      have h₁ : cylinderInv m ∈ Subgroup.closure {cylinderInv m, cylinderRotation m} :=
        Subgroup.subset_closure (Set.mem_insert _ _)
      have h₂ := fun n : ℕ => Subgroup.pow_mem _ (Subgroup.subset_closure
        (Set.mem_insert_of_mem (cylinderInv m) (Set.mem_singleton (cylinderRotation m)))) n
      refine (orbitCount_closure_eq_card (κ := Unit) (fun _ => ()) (fun _ => (0, .neg, false))
        (fun _ => rfl) (fun _ _ _ => rfl) fun x => ?_).trans (Nat.card_eq_fintype_card.trans rfl)
      obtain ⟨i, _ | _ | _, _ | _⟩ := x
      exacts [⟨_, mul_mem (h₂ _) (mul_mem h₁ (h₂ 1)), hb i⟩,
        ⟨_, mul_mem (h₂ _) (mul_mem h₁ (h₂ 3)), hb i⟩, ⟨_, h₂ _, hb i⟩,
        ⟨_, mul_mem (h₂ _) h₁, hb i⟩,
        ⟨_, mul_mem (h₂ _) (mul_mem h₁ (mul_mem (h₂ 2) h₁)), hb i⟩,
        ⟨_, mul_mem (h₂ _) (mul_mem h₁ (h₂ 2)), hb i⟩]
    rw [hV, hF, hK, Nat.card_prod, Nat.card_prod, Nat.card_fin, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card, Fintype.card_bool, show Fintype.card SignType = 3 from rfl]
    ring

end

namespace SurfaceSkeleton

variable {L : Type*} (S : SurfaceSkeleton L)

/-- The ends of the lines of a surface, one for each letter of a loop word. -/
abbrev LineEnd : Type := Σ ν, Fin (S.word ν).length

/-- The letter at an end of a line: the line with its sign in the loop word. -/
def letter (x : S.LineEnd) : S.Line × Bool := (S.word x.1)[x.2]

/-- The circuits along the lines of a surface. A line has a side for each sign: `(e, true)` is the
side which the loop around a vertex enters where it crosses `e` with the sign `+`. Two sides lie on
one circuit if a loop enters the one, crossing a line, and leaves the other, crossing the next
line. If the surface is cut into discs, these are the boundaries of its `2`-strata. -/
def Face : Type :=
  Quot fun a b : S.Line × Bool => ∃ x : S.LineEnd, S.letter x = a ∧
    S.letter ⟨x.1, finRotate _ x.2⟩ = (b.1, !b.2)

instance : Finite S.Face := inferInstanceAs (Finite (Quot _))

/-- The circuit along a side of a line. -/
def face (a : S.Line × Bool) : S.Face := Quot.mk _ a

/-- A surface is cut into discs by its lines: each line runs from a vertex to a vertex, and is
crossed there once with either sign, and there is one `2`-stratum for each circuit along the lines.
The genus of the `2`-strata does not appear in a skeleton. -/
def IsFine : Prop := Function.Bijective S.letter ∧ S.faces = Nat.card S.Face

variable {S} in
/-- The end of a line with a given letter. -/
def IsFine.lineEnd (hS : S.IsFine) (a : S.Line × Bool) : S.LineEnd :=
  (Equiv.ofBijective S.letter hS.1).symm a

variable {S} in
theorem IsFine.letter_lineEnd (hS : S.IsFine) (a : S.Line × Bool) : S.letter (hS.lineEnd a) = a :=
  Equiv.ofBijective_apply_symm_apply _ _ a

variable {S} in
theorem IsFine.lineEnd_letter (hS : S.IsFine) (x : S.LineEnd) : hS.lineEnd (S.letter x) = x :=
  Equiv.ofBijective_symm_apply_apply _ _ x

/-- The `2`-strata of the cylinder `Σ × [0, 1]`: below and above the middle level one over each line
of `Σ`, and on the middle level one for each `2`-stratum of `Σ`. -/
abbrev CylinderSheet : Type := S.Line × Bool ⊕ S.Face

/-- The sheet over a line below (`false`) or above (`true`) the middle level. -/
def wall (e : S.Line) (b : Bool) : S.CylinderSheet := .inl (e, b)

variable [∀ ν, NeZero (S.word ν).length]

/-- The graph `Γ_ν` of the vertex of the middle level over the vertex `ν` of `Σ`. -/
abbrev cylinderLink (ν : S.Vertex) : SphericalGraph (CylinderDart (S.word ν).length) :=
  cylinderGraph _ fun i => (S.letter ⟨ν, i⟩).2

/-- The sheet at each dart of `cylinderLink`. -/
def cylinderRegion (ν : S.Vertex) : CylinderDart (S.word ν).length → S.CylinderSheet
  | (i, .neg, _) => S.wall (S.letter ⟨ν, i⟩).1 false
  | (i, .pos, _) => S.wall (S.letter ⟨ν, i⟩).1 true
  | (i, .zero, false) => .inr (S.face (S.letter ⟨ν, i⟩))
  | (i, .zero, true) => .inr (S.face ((S.letter ⟨ν, i⟩).1, !(S.letter ⟨ν, i⟩).2))

/-- The start darts of `cylinderLink`: the first letter of the loop word at the pole towards `Σ₀`,
the last letter at the pole towards `Σ₁`. -/
def cylinderStart (ν : S.Vertex) : CylinderDart (S.word ν).length → Bool
  | (i, .neg, false) => i == 0
  | (i, .pos, false) => i == -1
  | (i, .neg, true) => (S.letter ⟨ν, i⟩).2
  | (i, .zero, true) => !(S.letter ⟨ν, i⟩).2
  | _ => false

theorem face_letter_sub_one (ν : S.Vertex) (i : Fin (S.word ν).length) :
    S.face (S.letter ⟨ν, i - 1⟩) = S.face ((S.letter ⟨ν, i⟩).1, !(S.letter ⟨ν, i⟩).2) :=
  Quot.sound ⟨⟨ν, i - 1⟩, rfl, by rw [finRotate_apply, sub_add_cancel, Bool.not_not]⟩

theorem dartWord_pole_neg (ν : S.Vertex) :
    dartWord (S.cylinderLink ν) (S.cylinderRegion ν) (0, .neg, false) =
      (S.word ν).map (Prod.map (S.wall · false) id) := by
  refine List.ext_getElem ?_ fun n h₁ h₂ => ?_
  · rw [dartWord, List.length_map, List.length_range, List.length_map]
    exact minimalPeriod_cylinderRotation_neg 0
  · have hn : n < (S.word ν).length := by rwa [List.length_map] at h₂
    have h : ((S.cylinderLink ν).rotation ^ n) (0, .neg, false) = (⟨n, hn⟩, .neg, false) :=
      (cylinderRotation_pow_neg n 0).trans
        (congrArg (·, SignType.neg, false) ((zero_add _).trans (Fin.natCast_eq_mk hn)))
    simp only [dartWord, List.getElem_map, List.getElem_range, h]
    change (cond _ (S.wall (S.word ν)[n].1 false) (S.wall (S.word ν)[n].1 false), _ != _) = _
    rw [Bool.cond_self, Bool.false_bne]
    rfl

open Fin.NatCast in
theorem dartWord_pole_pos (ν : S.Vertex) :
    dartWord (S.cylinderLink ν) (S.cylinderRegion ν) (-1, .pos, false) =
      (FreeGroup.invRev (S.word ν)).map (Prod.map (S.wall · true) id) := by
  refine List.ext_getElem ?_ fun n h₁ h₂ => ?_
  · rw [dartWord, List.length_map, List.length_range, List.length_map, FreeGroup.invRev_length]
    exact minimalPeriod_cylinderRotation_pos (-1)
  · have hn : n < (S.word ν).length := by rwa [List.length_map, FreeGroup.invRev_length] at h₂
    have hn' : (S.word ν).length - 1 - n < (S.word ν).length := by omega
    have h : ((S.cylinderLink ν).rotation ^ n) (-1, .pos, false) =
        (⟨(S.word ν).length - 1 - n, hn'⟩, .pos, false) := by
      refine (cylinderRotation_pow_pos n _).trans (congrArg (·, SignType.pos, false) ?_)
      rw [← Fin.natCast_eq_mk, sub_eq_iff_eq_add, neg_eq_iff_add_eq_zero, ← Nat.cast_add,
        Nat.sub_add_cancel (by omega), ← Nat.cast_one, ← Nat.cast_add,
        Nat.add_sub_cancel' (by omega), Fin.natCast_self]
    simp only [dartWord, List.getElem_map, List.getElem_range, h, FreeGroup.invRev,
      List.getElem_reverse, List.length_map]
    change (cond _ (S.wall (S.word ν)[(S.word ν).length - 1 - n].1 true)
      (S.wall (S.word ν)[(S.word ν).length - 1 - n].1 true), _ == _) = _
    rw [Bool.cond_self, Bool.false_beq]
    rfl

variable {S}

theorem dartWord_equator_neg {x : S.LineEnd} {e : S.Line} (h : S.letter x = (e, true)) :
    dartWord (S.cylinderLink x.1) (S.cylinderRegion x.1) (x.2, .neg, true) =
      [(S.wall e false, false), (.inr (S.face (e, false)), false), (S.wall e true, true),
        (.inr (S.face (e, true)), true)] := by
  have hf := S.face_letter_sub_one x.1 x.2
  rw [h] at hf
  rw [dartWord, show Function.minimalPeriod (S.cylinderLink x.1).rotation (x.2, .neg, true) = 4 from
    Function.minimalPeriod_eq_prime_pow (p := 2) (k := 1) (fun h => SignType.noConfusion
      (congrArg (fun x : CylinderDart (S.word _).length => x.2.1) h)) rfl]
  change [(cond (true != (S.letter x).2) _ (S.wall (S.letter x).1 false), true != (S.letter x).2),
    (Sum.inr (S.face (S.letter ⟨x.1, x.2 - 1⟩)), _),
    (cond (true == (S.letter x).2) (S.wall (S.letter x).1 true) _, true == (S.letter x).2),
    (Sum.inr (S.face (S.letter x)), _)] = _
  rw [h, hf]
  rfl

theorem dartWord_equator_zero {x : S.LineEnd} {e : S.Line} (h : S.letter x = (e, false)) :
    dartWord (S.cylinderLink x.1) (S.cylinderRegion x.1) (x.2, .zero, true) =
      [(.inr (S.face (e, true)), false), (S.wall e true, false), (.inr (S.face (e, false)), true),
        (S.wall e false, true)] := by
  have hf := S.face_letter_sub_one x.1 x.2
  rw [h] at hf
  rw [dartWord, show Function.minimalPeriod (S.cylinderLink x.1).rotation (x.2, .zero, true) = 4
    from Function.minimalPeriod_eq_prime_pow (p := 2) (k := 1) (fun h => Bool.noConfusion
      (congrArg (fun x : CylinderDart (S.word _).length => x.2.2) h)) rfl]
  change [(Sum.inr (S.face (S.letter ⟨x.1, x.2 - 1⟩)), _),
    (cond (true == (S.letter x).2) _ (S.wall (S.letter x).1 true), true == (S.letter x).2),
    (Sum.inr (S.face (S.letter x)), _),
    (cond (true != (S.letter x).2) (S.wall (S.letter x).1 false) _, true != (S.letter x).2)] = _
  rw [h, hf]
  rfl

variable (S) in
theorem exists_cylinderStart (ν : S.Vertex) (h : CylinderDart (S.word ν).length) :
    ∃ s, S.cylinderStart ν s ∧ (S.cylinderLink ν).rotation.SameCycle h s := by
  obtain ⟨i, d⟩ := h
  have h : ∀ (s : CylinderDart (S.word ν).length) (n : ℕ), S.cylinderStart ν s →
      (cylinderRotation (S.word ν).length ^ n) (i, d) = s → ∃ s, S.cylinderStart ν s ∧
        (S.cylinderLink ν).rotation.SameCycle (i, d) s :=
    fun s n hs hn => ⟨s, hs, n,
      (DFunLike.congr_fun (zpow_natCast (cylinderRotation _) n) (i, d)).trans hn⟩
  have h₁ : ∀ n n', (cylinderRotation _ ^ n) (i, d) = (i, .neg, true) →
      (cylinderRotation _ ^ n') (i, d) = (i, .zero, true) → ∃ s, S.cylinderStart ν s ∧
        (S.cylinderLink ν).rotation.SameCycle (i, d) s := fun n n' hn hn' => by
    by_cases hi : (S.letter ⟨ν, i⟩).2 = true
    · exact h (i, .neg, true) n hi hn
    · exact h (i, .zero, true) n'
        ((Bool.not_eq_true' _).mpr (Bool.eq_false_of_not_eq_true hi)) hn'
  obtain ⟨_ | _ | _, _ | _⟩ := d
  · exact h₁ 1 2 rfl rfl
  · exact h₁ 3 0 rfl rfl
  · exact h (0, .neg, false) ((-i : Fin _) : ℕ) (beq_self_eq_true _) (by
      rw [cylinderRotation_pow_neg, Fin.cast_val_eq_self, add_neg_cancel])
  · exact h₁ 0 1 rfl rfl
  · exact h (-1, .pos, false) ((i + 1 : Fin _) : ℕ) (beq_self_eq_true _) (by
      rw [cylinderRotation_pow_pos, Fin.cast_val_eq_self, sub_add_cancel_left])
  · exact h₁ 2 3 rfl rfl

theorem cylinderStart_unique {ν : S.Vertex} {s t : CylinderDart (S.word ν).length}
    (hs : S.cylinderStart ν s) (ht : S.cylinderStart ν t)
    (hst : (S.cylinderLink ν).rotation.SameCycle s t) : s = t := by
  have hv : ∀ n : ℕ, cylinderPoint ((cylinderRotation (S.word ν).length ^ n) s) =
      cylinderPoint s := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, cylinderPoint_rotation, ih]
  obtain ⟨n, hn⟩ := hst.exists_nat_pow_eq
  have h := (congrArg cylinderPoint hn).symm.trans (hv n)
  obtain ⟨i, _ | _ | _, _ | _⟩ := s <;> obtain ⟨j, _ | _ | _, _ | _⟩ := t <;>
    simp_all [cylinderStart, cylinderPoint]

/-- The cylinder `Σ × [0, 1] : Σ → Σ` over a surface `Σ` cut into discs, with a copy of `Σ` as its
middle level. It has one vertex on the middle level for each vertex of `Σ`, one interior edge for
each line, and two `3`-strata for each `2`-stratum. The middle level separates the two ends, so that
every ball of the cylinder meets the boundary in one disc and the ends are coloured independently.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs, §4.3.2, item (iv).
Catalogue: qt-con-state-space-z-a-as-the-image-of-the-cylinder-projector. -/
def cylinder (S : SurfaceSkeleton G) [∀ ν, NeZero (S.word ν).length] (hS : S.IsFine) :
    StateSumDatum S S S.CylinderSheet where
  label := Sum.elim (fun a => S.label a.1) fun _ => 1
  euler _ := 1
  bulk := 2 * S.faces
  bd₀ e := S.wall e false
  bd₁ e := S.wall e true
  label_bd₀ _ := rfl
  label_bd₁ _ := rfl
  Vert := S.Vertex
  Dart ν := CylinderDart (S.word ν).length
  graph := S.cylinderLink
  region := S.cylinderRegion
  isStart := S.cylinderStart
  exists_start := S.exists_cylinderStart
  start_unique _ _ _ := cylinderStart_unique
  IEdge := S.Line
  site :=
    { toFun := fun
        | .inl a => ⟨(hS.lineEnd a).1, ((hS.lineEnd a).2, cond a.2 .neg .zero, true), by
          have h := congrArg Prod.snd (hS.letter_lineEnd a)
          obtain ⟨e, _ | _⟩ := a
          · exact congrArg (!·) h
          · exact h⟩
        | .inr (.inl ν) => ⟨ν, (0, .neg, false), beq_self_eq_true _⟩
        | .inr (.inr ν) => ⟨ν, (-1, .pos, false), beq_self_eq_true _⟩
      invFun := fun
        | ⟨ν, (_, .neg, false), _⟩ => .inr (.inl ν)
        | ⟨ν, (_, .pos, false), _⟩ => .inr (.inr ν)
        | ⟨ν, (i, _), _⟩ => .inl (S.letter ⟨ν, i⟩)
      left_inv := by
        rintro (⟨e, _ | _⟩ | _ | _)
        exacts [congrArg Sum.inl (hS.letter_lineEnd _), congrArg Sum.inl (hS.letter_lineEnd _),
          rfl, rfl]
      right_inv := by
        have h : ∀ (x y : S.LineEnd) (d d' : SignType × Bool) (hx : S.cylinderStart x.1 (x.2, d))
            (hy : S.cylinderStart y.1 (y.2, d')), x = y → d = d' →
            (⟨x.1, (x.2, d), hx⟩ : Σ ν, {d // S.cylinderStart ν d}) = ⟨y.1, (y.2, d'), hy⟩ := by
          rintro x _ d _ hx hy rfl rfl
          rfl
        rintro ⟨ν, ⟨i, _ | _ | _, _ | _⟩, hi⟩
        · exact absurd hi Bool.false_ne_true
        · exact h _ ⟨ν, i⟩ _ _ _ _ (hS.lineEnd_letter _)
            (congrArg (cond · SignType.neg SignType.zero, true) ((Bool.not_eq_true' _).mp hi))
        · obtain rfl := eq_of_beq hi
          rfl
        · exact h _ ⟨ν, i⟩ _ _ _ _ (hS.lineEnd_letter _)
            (congrArg (cond · SignType.neg SignType.zero, true) hi)
        · obtain rfl := eq_of_beq hi
          rfl
        · exact absurd hi Bool.false_ne_true }
  word_edge e := (dartWord_equator_zero (hS.letter_lineEnd (e, false))).trans
    (congrArg FreeGroup.invRev (dartWord_equator_neg (hS.letter_lineEnd (e, true)))).symm
  word_in := S.dartWord_pole_neg
  word_out := S.dartWord_pole_pos

end SurfaceSkeleton

/-- The state space `Z^A(Σ) = Im Z^A(Σ × [0, 1]) ⊆ H(Σ)` of a surface cut into discs, for dual bases
`db` of the spaces of the interior edges of the cylinder and `d` of those of the vertices of `Σ`.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs, §4.3.2, item (iv).
Catalogue: qt-con-state-space-z-a-as-the-image-of-the-cylinder-projector. -/
def stateSpace (S : SurfaceSkeleton G) [∀ ν, NeZero (S.word ν).length] (hS : S.IsFine)
    (E : RTEvaluation C k fun X => pivot X)
    (db : ∀ c : S.CylinderSheet → ι, ∀ e, EdgeDualBases A c ((S.cylinder hS).edgeWord e))
    (d : ∀ c : labelColoring A S.label, ∀ β, EdgeDualBases A c.1 (S.word β)) :
    Submodule k (preStateSpace A S) :=
  LinearMap.range ((S.cylinder hS).linearMap A E db d d)

/-- A `D^G`-bordism for `Z^triv_A` (no fine stratification), `M` compact: finitely many `2`-strata
`R`, the `2`-strata `Bd` meeting `∂M`, the `1`-strata of `∂M` (each on the `2`-stratum of `M`
ending on it), open `1`-strata with loop words in `Bd` (oriented from their `false` end to their
`true` end on `∂M`), the loop words of `∂M` at the two ends of each, in the `1`-strata of `∂M`
(read through the `2`-strata: `w_e` at `true`, `w̄_e` at `false`), closed `1`-strata, all words
satisfying the `D^G` condition (4.7) `ℓ(r₁)^{ε₁} ⋯ ℓ(r_m)^{ε_m} = 1`, `m ≥ 1`
(`DefectData₃.groupWords`), and the side (`Σ₀` or `Σ₁`) of each end of an open `1`-stratum.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs, §4.3.1, eqs. (4.12)-(4.13).
Catalogue: qt-con-the-defect-tqft-ztriv-a. -/
structure TrivDatum (G : Type*) [Group G] (R : Type) [Finite R] where
  /-- The `D^G`-label of each `2`-stratum. -/
  label : R → G
  /-- The `2`-strata meeting `∂M`. -/
  Bd : Type
  /-- Their inclusion. -/
  bd : Bd ↪ R
  /-- The `1`-strata of `∂M`. -/
  BdLine : Type
  [finiteBdLine : Finite BdLine]
  /-- The `2`-stratum of `M` ending on each `1`-stratum of `∂M`. -/
  bdLine : BdLine → Bd
  /-- Every `2`-stratum meeting `∂M` ends on a `1`-stratum of `∂M`. -/
  bdLine_surjective : Function.Surjective bdLine
  /-- The open `1`-strata (both ends on `∂M`). -/
  OpenEdge : Type
  /-- The closed `1`-strata (loops). -/
  ClosedEdge : Type
  [finiteOpen : Finite OpenEdge]
  [finiteClosed : Finite ClosedEdge]
  /-- The loop word of each open `1`-stratum. -/
  word : OpenEdge → List (Bd × Bool)
  /-- The loop word of `∂M` at the end `(e, b)` of an open `1`-stratum. -/
  endWord : OpenEdge × Bool → List (BdLine × Bool)
  /-- At the `true` end it reads `w_e`. -/
  endWord_true : ∀ e, (endWord (e, true)).map (Prod.map bdLine id) = word e
  /-- At the `false` end it reads `w̄_e`. -/
  endWord_false : ∀ e, (endWord (e, false)).map (Prod.map bdLine id) = FreeGroup.invRev (word e)
  /-- The loop word of each closed `1`-stratum. -/
  loopWord : ClosedEdge → List (R × Bool)
  /-- Condition (4.7) on the open `1`-strata. -/
  word_mem : ∀ e, (((word e).map fun a => (label (bd a.1), cond a.2 (1 : ℤˣ) (-1)) : List _) :
    Cycle _) ∈ DefectData₃.groupWords G
  /-- Condition (4.7) on the closed `1`-strata. -/
  loopWord_mem : ∀ f, (((loopWord f).map fun a => (label a.1, cond a.2 (1 : ℤˣ) (-1)) :
    List _) : Cycle _) ∈ DefectData₃.groupWords G
  /-- The split `∂M = Σ₀^rev ⊔ Σ₁` of the bordism `M : Σ₀ → Σ₁` at the ends of the open
  `1`-strata: `side p = true` iff the end `p` lies on `Σ₀`. -/
  side : OpenEdge × Bool → Bool

attribute [instance] TrivDatum.finiteBdLine TrivDatum.finiteOpen TrivDatum.finiteClosed

namespace TrivDatum

variable {R : Type} [Finite R] (T : TrivDatum G R)

/-- The colouring `c̃|_{Bd}` of the `2`-strata meeting `∂M` by a colouring `c̃` of `M`.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs, §4.3.1, eqs. (4.12)-(4.13).
Catalogue: qt-con-the-defect-tqft-ztriv-a. -/
def restrict (c : labelColoring A T.label) : labelColoring A (T.label ∘ T.bd) :=
  ⟨c.1 ∘ T.bd, fun b => c.2 (T.bd b)⟩

/-- The boundary colouring of `∂M` by a colouring of the `2`-strata meeting it: each `1`-stratum of
`∂M` by its `2`-stratum.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs, §4.3.1, eqs. (4.12)-(4.13).
Catalogue: qt-con-the-defect-tqft-ztriv-a. -/
def restrictLine (c : labelColoring A (T.label ∘ T.bd)) :
    labelColoring A (T.label ∘ T.bd ∘ T.bdLine) :=
  ⟨c.1 ∘ T.bdLine, fun l => c.2 (T.bdLine l)⟩

/-- `Z^triv_A(∂M) = ⊕_c H_c(∂M)`, `H_c(∂M) = ⊗_{open e} H_c(ē) ⊗ H_c(e)`, `c` the colourings of
the `1`-strata of `∂M` compatible with their labels.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs, §4.3.1, eqs. (4.12)-(4.13).
Catalogue: qt-con-the-defect-tqft-ztriv-a. -/
abbrev stateSpace : Type _ :=
  ⨁ c : labelColoring A (T.label ∘ T.bd ∘ T.bdLine), ⨂[k] p : T.OpenEdge × Bool,
    edgeSpace A c.1 (T.endWord p)

/-- The dual basis vectors at the two ends of each open edge, carried to the words of `∂M` there.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs, §4.3.1, eqs. (4.12)-(4.13).
Catalogue: qt-con-the-defect-tqft-ztriv-a. -/
def endVector {c : labelColoring A (T.label ∘ T.bd)} (db : ∀ e, EdgeDualBases A c.1 (T.word e))
    (α : ∀ e, (db e).index) : ∀ p, edgeSpace A (T.restrictLine A c).1 (T.endWord p)
  | (e, true) => edgeSpaceEquiv A (by
      rw [← T.endWord_true e]; simp only [wordObj, List.map_map]; rfl) ((db e).basis (α e))
  | (e, false) => edgeSpaceEquiv A (by
      rw [← T.endWord_false e]; simp only [wordObj, List.map_map]; rfl) ((db e).dual (α e))

/-- The basis of `H_c` at each end: the basis at `true` ends, the dual basis at `false` ends.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs, §4.3.1, eqs. (4.12)-(4.13).
Catalogue: qt-con-the-defect-tqft-ztriv-a. -/
def endBasis {c : labelColoring A (T.label ∘ T.bd)} (db : ∀ e, EdgeDualBases A c.1 (T.word e)) :
    ∀ p, Module.Basis (db p.1).index k (edgeSpace A (T.restrictLine A c).1 (T.endWord p))
  | (e, true) => (db e).basis.map (edgeSpaceEquiv A (by
      rw [← T.endWord_true e]; simp only [wordObj, List.map_map]; rfl))
  | (e, false) => (db e).dual.map (edgeSpaceEquiv A (by
      rw [← T.endWord_false e]; simp only [wordObj, List.map_map]; rfl))

open scoped Classical in
/-- `Z^triv_A(M) = ∑_c̃ (∏_{closed f} dim H_c̃(f)) ⊗_{open e} coev(e) ∈ Z^triv_A(∂M)`, the sum over
the colourings `c̃` of `M`, each term in the summand of its boundary colouring `c̃|_{∂M}`.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs, §4.3.1, eqs. (4.12)-(4.13).
Catalogue: qt-con-the-defect-tqft-ztriv-a. -/
def vector (db : ∀ c : labelColoring A (T.label ∘ T.bd), ∀ e, EdgeDualBases A c.1 (T.word e)) :
    T.stateSpace A :=
  ∑ᶠ c : labelColoring A T.label, DirectSum.lof k _
    (fun c : labelColoring A (T.label ∘ T.bd ∘ T.bdLine) =>
      ⨂[k] p : T.OpenEdge × Bool, edgeSpace A c.1 (T.endWord p))
    (T.restrictLine A (T.restrict A c))
    ((∏ᶠ f, (Module.finrank k (edgeSpace A c.1 (T.loopWord f)) : k)) •
      ∑ᶠ α : (∀ e, (db (T.restrict A c) e).index), ⨂ₜ[k] p, T.endVector A (db _) α p)

open scoped Classical in
/-- The linear map `Z^triv_A(M)_c : H_c(Σ₀) → H_c(Σ₁)` extracted from `Z^triv_A(M)` along the
bordism's own split `∂M = Σ₀^rev ⊔ Σ₁` (`T.side p`: the end `p` lies on `Σ₀`, whose loop word there
is the reverse of that of `∂M`), in the summand of the boundary colouring induced by `c`, through
`H_c(∂M) ≅ H_c(Σ₀)* ⊗ H_c(Σ₁)` (`Υ`, via `ev` in the end bases): a basis vector `b_{α₀}` goes to
`∑_α ⟨Z, α⟩ ∏_{p ∈ Σ₀} ev(end_{α p}, b_{α₀ p}) ⊗_{p ∈ Σ₁} end_{α p}`.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs, §4.3.1, eqs. (4.12)-(4.13).
Catalogue: qt-con-the-defect-tqft-ztriv-a. -/
def coloredMap (db : ∀ c : labelColoring A (T.label ∘ T.bd), ∀ e, EdgeDualBases A c.1 (T.word e))
    (c : labelColoring A (T.label ∘ T.bd)) {κ : {p // T.side p = true} → Type}
    (b₀ : ∀ p, Module.Basis (κ p) k
      (edgeSpace A (T.restrictLine A c).1 (FreeGroup.invRev (T.endWord p.1)))) :
    (⨂[k] p : {p // T.side p = true},
      edgeSpace A (T.restrictLine A c).1 (FreeGroup.invRev (T.endWord p.1))) →ₗ[k]
      ⨂[k] p : {p // T.side p = false}, edgeSpace A (T.restrictLine A c).1 (T.endWord p.1) :=
  (Basis.piTensorProduct b₀).constr k fun α₀ => ∑ᶠ α : (∀ e, (db c e).index),
    ((Basis.piTensorProduct (T.endBasis A (db c))).repr
      (DirectSum.component k _ (fun c : labelColoring A (T.label ∘ T.bd ∘ T.bdLine) =>
        ⨂[k] p : T.OpenEdge × Bool, edgeSpace A c.1 (T.endWord p)) (T.restrictLine A c)
          (T.vector A db))
      (fun p => α p.1) * ∏ᶠ p : {p // T.side p = true}, edgePairing A (T.restrictLine A c).1
        (T.endWord p.1) (T.endBasis A (db c) p.1 (α p.1.1)) (b₀ p (α₀ p))) •
      ⨂ₜ[k] p : {p // T.side p = false}, T.endBasis A (db c) p.1 (α p.1.1)

end TrivDatum

end GradedTuraevViro
