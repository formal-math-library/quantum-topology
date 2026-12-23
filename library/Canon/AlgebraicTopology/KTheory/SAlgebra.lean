import Canon.AlgebraicTopology.Spectrum.SModule.RModule
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.GroupTheory.IsPerfect

universe u v

open CategoryTheory Limits

noncomputable section

/-- `f ∈ H_n^m`: a pointed `G`-map with a pointed `G`-map `k` and based `G`-homotopies `kf ≃ 1`,
`fk ≃ 1` (homotopies through pointed `G`-maps), for a continuous action of the group `G` on `Y`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Definition VI.8.1.
See more: Guillou, Equivariant homotopy and cohomology, Definition 2.1.23.
Catalogue: ht-con-the-comparison-functor-l-n-m-h-n-m-m-nr. -/
def ContinuousMap.IsEquivariantHomotopyEquiv (G : Type*) [Group G] [TopologicalSpace G]
    {Y : Type*} [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y] (y₀ : Y)
    (f : C(Y, Y)) : Prop :=
  let Equiv (a : C(Y, Y)) : Prop := ∃ F : ContinuousMap.Homotopy a (.id Y),
    ∀ t, F (t, y₀) = y₀ ∧ ∀ (g : G) y, F (t, g • y) = g • F (t, y)
  f y₀ = y₀ ∧ (∀ (g : G) y, f (g • y) = g • f y) ∧ ∃ k : C(Y, Y), k y₀ = y₀ ∧
    (∀ (g : G) y, k (g • y) = g • k y) ∧ Equiv (k.comp f) ∧ Equiv (f.comp k)

/-- `q : B → P` is Quillen's plus construction at a perfect subgroup `H` of `π₁(B, b₀)`: it kills
`H`, it is an isomorphism on integral homology, and every map killing `H` factors through `q`,
uniquely up to homotopy.
Original citation: Hatcher, Algebraic Topology, §4.2.
See more: Warner, Topics in Topology and Homotopy Theory, arXiv:2007.02467, §5, Plus Construction and
the note after it; Lawson, An introduction to Bousfield localization, arXiv:2002.03888, Example 9.5;
Weibel, The K-book, Chapter IV.
Catalogue: ht-con-quillen-plus-construction. -/
def ContinuousMap.IsPlusConstruction {B P : Type v} [TopologicalSpace B] [TopologicalSpace P]
    (b₀ : B) (H : Subgroup (FundamentalGroup B b₀)) (q : C(B, P)) : Prop :=
  Group.IsPerfect H ∧ (∀ γ ∈ H, FundamentalGroup.map q b₀ γ = 1) ∧
    (∀ n, IsIso (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{v} ℤ) n).obj
      (ModuleCat.of ℤ (ULift.{v} ℤ))).map (TopCat.ofHom q))) ∧
    ∀ (Z : Type v) [TopologicalSpace Z] (f : C(B, Z)),
      (∀ γ ∈ H, FundamentalGroup.map f b₀ γ = 1) →
        ∃ g : C(P, Z), (g.comp q).Homotopic f ∧
          ∀ g' : C(P, Z), (g'.comp q).Homotopic f → g'.Homotopic g

namespace CoordinateFree

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

set_option hygiene false in
local notation "𝕌" => (IndexingSet.univ : IndexingSet U)

/-- `Σ^∞f : Σ^∞Y → Σ^∞Y` of a based map `f`: the unique map extending `η ∘ (1 ∧ f)`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §VI.8.
See more: Guillou, Equivariant homotopy and cohomology, Example 2.2.2; Schwede, Global homotopy
theory, arXiv:1802.09382, Example 3.1.42.
Catalogue: ht-con-the-comparison-functor-l-n-m-h-n-m-m-nr. -/
def SuspensionSpectrum.map {Y : Type v} [TopologicalSpace Y] {y₀ : Y}
    (E : SuspensionSpectrum.{u, v, v} 𝕌 y₀) (f : C(Y, Y)) (hf : f y₀ = y₀) :
    E.spectrum ⟶ E.spectrum :=
  (E.universal E.spectrum
    { map := fun V => (E.unit.map V).comp ((ContinuousMap.id _).prodMap f)
      map_infty := fun V y => E.unit.map_infty V (f y)
      map_base := fun V p => by
        change E.unit.map V (p, f y₀) = _
        rw [hf]
        exact E.unit.map_base V p
      map_structureMap := fun V W h p a y => E.unit.map_structureMap V W h p a (f y) }
    ).exists.choose

variable {𝕃 : Monad (Spectrum.{u, v} 𝕌)} (L : LSmashStructure 𝕃) {R : L.SAlgebra}

/-- The topology on `𝓜_R(M, N)`: the subspace topology from the spectrum maps.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §VI.7.
See more: Elmendorf–Kriz–Mandell–May, Modern foundations for stable homotopy theory; Warner, Topics in
Topology and Homotopy Theory, arXiv:2007.02467.
Catalogue: ht-def-the-topological-endomorphism-space-m-nr. -/
instance LSmashStructure.SAlgebra.Mod.instTopologicalSpaceHom (M N : R.Mod) :
    TopologicalSpace (M ⟶ N) :=
  .induced (fun f => f.hom.hom.f) inferInstance

/-- `W^m`: `R`-modules weakly equivalent to a finite wedge of copies of `Sm = S^m_R`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §VI.6.
See more: Elmendorf–Kriz–Mandell–May, Modern foundations for stable homotopy theory; Warner, Topics in
Topology and Homotopy Theory, arXiv:2007.02467.
Catalogue: ht-con-the-system-of-spectra-k-w-m-built-from-finite-wedges-of-m-sp. -/
def LSmashStructure.wedgeSphereClass (Sm : R.Mod) : ObjectProperty R.Mod :=
  fun M => ∃ (n : ℕ) (w : ColimitCocone (Discrete.functor fun _ : Fin n => Sm)),
    Nonempty ((LSmashStructure.SAlgebra.Mod.weakEquivalences R).Q.obj M ≅
      (LSmashStructure.SAlgebra.Mod.weakEquivalences R).Q.obj w.cocone.pt)

/-- `L_n^m : H_n^m → 𝓜(S ∧_𝕃 𝕃Σ^∞Y, S ∧_𝕃 𝕃Σ^∞Y)`, `f ↦ S ∧_𝕃 𝕃Σ^∞f`, for `Y` standing for
`⋁_n Σ^m G₊` and `H_n^m` with the subspace topology of `C(Y, Y)`; `R`-linearity and continuity are
`IsRLinearComparison` and `IsContinuousComparison`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §VI.8.
See more: Guillou, Equivariant homotopy and cohomology, Example 2.2.2; Schwede, Global homotopy
theory, arXiv:1802.09382, Example 3.1.42.
Catalogue: ht-con-the-comparison-functor-l-n-m-h-n-m-m-nr. -/
def LSmashStructure.comparisonMap (G : Type*) [Group G] [TopologicalSpace G] {Y : Type v}
    [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y] {y₀ : Y}
    (E : SuspensionSpectrum.{u, v, v} 𝕌 y₀)
    (f : {f : C(Y, Y) // f.IsEquivariantHomotopyEquiv G y₀}) :
    L.freeSModule E.spectrum ⟶ L.freeSModule E.spectrum :=
  (L.smash.obj L.sphere).map (𝕃.free.map (E.map f.1 f.2.1))

/-- `L_n^m` is `R`-linear for the `R`-module structure `M ≅ S ∧_𝕃 𝕃Σ^∞Y`: each `L f`, conjugated by
the iso, is an `R`-map `M → M`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §VI.8.
See more: Guillou, Equivariant homotopy and cohomology, Example 2.2.2; Schwede, Global homotopy
theory, arXiv:1802.09382, Example 3.1.42.
Catalogue: ht-con-the-comparison-functor-l-n-m-h-n-m-m-nr. -/
def LSmashStructure.IsRLinearComparison (G : Type*) [Group G] [TopologicalSpace G] {Y : Type v}
    [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y] {y₀ : Y}
    (E : SuspensionSpectrum.{u, v, v} 𝕌 y₀) (M : R.Mod)
    (e : M.obj.carrier ≅ L.freeSModule E.spectrum) : Prop :=
  ∀ f, ∃ φ : M ⟶ M, φ.hom.hom = e.hom ≫ L.comparisonMap G E f ≫ e.inv

/-- `L_n^m` is continuous, into the spectrum maps of `S ∧_𝕃 𝕃Σ^∞Y`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §VI.8.
See more: Guillou, Equivariant homotopy and cohomology, Example 2.2.2; Schwede, Global homotopy
theory, arXiv:1802.09382, Example 3.1.42.
Catalogue: ht-con-the-comparison-functor-l-n-m-h-n-m-m-nr. -/
def LSmashStructure.IsContinuousComparison (G : Type*) [Group G] [TopologicalSpace G]
    {Y : Type v} [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y] {y₀ : Y}
    (E : SuspensionSpectrum.{u, v, v} 𝕌 y₀) : Prop :=
  Continuous fun f => (L.comparisonMap G E f).f

section Wedge

variable (R)

/-- A wedge `∨_n S_R`: a chosen coproduct of `n` copies of `S_R` in `𝓜_R`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §VI.7.
See more: Elmendorf–Kriz–Mandell–May, Modern foundations for stable homotopy theory; Warner, Topics in
Topology and Homotopy Theory, arXiv:2007.02467.
Catalogue: ht-def-the-topological-endomorphism-space-m-nr. -/
abbrev LSmashStructure.SphereWedge (n : ℕ) : Type _ :=
  ColimitCocone (Discrete.functor fun _ : Fin n => L.sphereRModule R)

/-- `M_nR = 𝓜_R(∨_n S_R, ∨_n S_R)`, a monoid under composition (`f * g = g ≫ f`).
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §VI.7.
See more: Elmendorf–Kriz–Mandell–May, Modern foundations for stable homotopy theory; Warner, Topics in
Topology and Homotopy Theory, arXiv:2007.02467.
Catalogue: ht-def-the-topological-endomorphism-space-m-nr. -/
abbrev LSmashStructure.matrixSpace {n : ℕ} (w : L.SphereWedge R n) : Type _ :=
  End w.cocone.pt

/-- The topology of `M_nR`, that of `𝓜_R(∨_n S_R, ∨_n S_R)`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §VI.7.
See more: Elmendorf–Kriz–Mandell–May, Modern foundations for stable homotopy theory; Warner, Topics in
Topology and Homotopy Theory, arXiv:2007.02467.
Catalogue: ht-def-the-topological-endomorphism-space-m-nr. -/
instance {n : ℕ} (w : L.SphereWedge R n) : TopologicalSpace (L.matrixSpace R w) :=
  inferInstanceAs (TopologicalSpace (w.cocone.pt ⟶ w.cocone.pt))

/-- The topological category `W`: objects the chosen wedges `∨_n S_R`, indexed by `n`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §VI.7.
See more: Elmendorf–Kriz–Mandell–May, Modern foundations for stable homotopy theory; Warner, Topics in
Topology and Homotopy Theory, arXiv:2007.02467.
Catalogue: ht-con-the-topological-category-w-of-wedges-of-s-r-and-its-group-co. -/
structure LSmashStructure.WedgeCategory (w : ∀ n, L.SphereWedge R n) where
  /-- The number `n` of wedge summands. -/
  rank : ℕ

variable {L R} {w : ∀ n, L.SphereWedge R n}

/-- `W(∨_m S_R, ∨_n S_R)`: the `R`-maps that are weak (hence homotopy) equivalences.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §VI.7.
See more: Elmendorf–Kriz–Mandell–May, Modern foundations for stable homotopy theory; Warner, Topics in
Topology and Homotopy Theory, arXiv:2007.02467.
Catalogue: ht-con-the-topological-category-w-of-wedges-of-s-r-and-its-group-co. -/
instance : Category (L.WedgeCategory R w) where
  Hom a b := {f : (w a.rank).cocone.pt ⟶ (w b.rank).cocone.pt //
    LSmashStructure.SAlgebra.Mod.weakEquivalences R f}
  id _ := ⟨𝟙 _, by
    intro V k x
    refine ⟨fun a b hab => ?_, fun b => ⟨b, ?_⟩⟩
    · induction a using Quotient.inductionOn'
      induction b using Quotient.inductionOn'
      exact hab
    · induction b using Quotient.inductionOn'
      rfl⟩
  comp f g := ⟨f.1 ≫ g.1, by
    change Spectrum.IsWeakEquivalence (f.1.hom.hom.f ≫ g.1.hom.hom.f)
    intro V k x
    convert (g.2 V k _).comp (f.2 V k x) using 1
    all_goals first
      | rfl
      | (funext q; exact Quotient.inductionOn q fun _ => rfl)⟩

/-- The morphism spaces of `W`, subspaces of `𝓜_R(∨_m S_R, ∨_n S_R)`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §VI.7.
See more: Elmendorf–Kriz–Mandell–May, Modern foundations for stable homotopy theory; Warner, Topics in
Topology and Homotopy Theory, arXiv:2007.02467.
Catalogue: ht-con-the-topological-category-w-of-wedges-of-s-r-and-its-group-co. -/
instance (a b : L.WedgeCategory R w) : TopologicalSpace (a ⟶ b) :=
  inferInstanceAs (TopologicalSpace {f : (w a.rank).cocone.pt ⟶ (w b.rank).cocone.pt //
    LSmashStructure.SAlgebra.Mod.weakEquivalences R f})

variable (L R) in
/-- A monomial map `∨_m S_R → ∨_n S_R`: maps `gᵢ : S_R → S_R` then a bijection `σ` of summands.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Remark VI.7.6.
See more: Elmendorf–Kriz–Mandell–May, Modern foundations for stable homotopy theory; Warner, Topics in
Topology and Homotopy Theory, arXiv:2007.02467.
Catalogue: ht-def-monomial-matrix. -/
def LSmashStructure.IsMonomial {m n : ℕ} (a : L.SphereWedge R m)
    (b : L.SphereWedge R n) (f : a.cocone.pt ⟶ b.cocone.pt) : Prop :=
  ∃ (σ : Fin m ≃ Fin n) (g : Fin m → (L.sphereRModule R ⟶ L.sphereRModule R)),
    ∀ i, a.cocone.ι.app ⟨i⟩ ≫ f = g i ≫ b.cocone.ι.app ⟨σ i⟩

/-- The monomial-matrix subcategory `V ⊆ W`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Remark VI.7.6.
See more: Elmendorf–Kriz–Mandell–May, Modern foundations for stable homotopy theory; Warner, Topics in
Topology and Homotopy Theory, arXiv:2007.02467.
Catalogue: ht-def-monomial-matrix. -/
def LSmashStructure.WedgeCategory.monomial : MorphismProperty (L.WedgeCategory R w) :=
  fun a b f => L.IsMonomial R (w a.rank) (w b.rank) f.1

variable (L R) in
/-- `R^× = W(S_R, S_R)`: the self-maps of `S_R` that are weak (homotopy) equivalences.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Remark VI.7.6.
See more: Elmendorf–Kriz–Mandell–May, Modern foundations for stable homotopy theory; Warner, Topics in
Topology and Homotopy Theory, arXiv:2007.02467.
Catalogue: ht-def-monomial-matrix. -/
def LSmashStructure.sphereUnits : Submonoid (End (L.sphereRModule R)) where
  carrier := {f | LSmashStructure.SAlgebra.Mod.weakEquivalences R f}
  one_mem' := show LSmashStructure.SAlgebra.Mod.weakEquivalences R (𝟙 _) by
    intro V k x
    refine ⟨fun a b hab => ?_, fun b => ⟨b, ?_⟩⟩
    · induction a using Quotient.inductionOn'
      induction b using Quotient.inductionOn'
      exact hab
    · induction b using Quotient.inductionOn'
      rfl
  mul_mem' {f g} hf hg := show LSmashStructure.SAlgebra.Mod.weakEquivalences R (g ≫ f) by
    change Spectrum.IsWeakEquivalence (g.hom.hom.f ≫ f.hom.hom.f)
    intro V k x
    convert (hf V k _).comp (hg V k x) using 1
    all_goals first
      | rfl
      | (funext q; exact Quotient.inductionOn q fun _ => rfl)

variable (L R) in
/-- The topology of `R^×`: the subspace topology of `𝓜_R(S_R, S_R)` (that of `W(S_R, S_R)`), so
that `R^×` is the usual topological monoid (joint continuity of composition is not claimed).
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Remark VI.7.6.
See more: Elmendorf–Kriz–Mandell–May, Modern foundations for stable homotopy theory; Warner, Topics in
Topology and Homotopy Theory, arXiv:2007.02467.
Catalogue: ht-def-monomial-matrix. -/
instance LSmashStructure.instTopologicalSpaceSphereUnits :
    TopologicalSpace (L.sphereUnits R) :=
  inferInstanceAs (TopologicalSpace {f : L.sphereRModule R ⟶ L.sphereRModule R //
    f ∈ L.sphereUnits R})

end Wedge

end CoordinateFree
