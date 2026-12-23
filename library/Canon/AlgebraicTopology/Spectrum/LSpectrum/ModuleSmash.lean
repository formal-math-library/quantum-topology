import Canon.AlgebraicTopology.Spectrum.SModule.Algebra

universe u v

open CategoryTheory Limits Opposite

noncomputable section

namespace CoordinateFree

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

set_option hygiene false in
local notation "𝕌" => (IndexingSet.univ : IndexingSet U)

variable {𝕃 : Monad (Spectrum.{u, v} 𝕌)} (L : LSmashStructure 𝕃) {R : 𝕃.Algebra}
  (η : L.sphere ⟶ R) (φ : (L.smash.obj R).obj R ⟶ R)

/-- A *right module* over `R` (unit `η`, product `φ`): an `𝕃`-spectrum `M` with
`μ : M ∧_𝕃 R → M`, `μ ∘ (1 ∧ φ) = μ ∘ (μ ∧ 1) ∘ α⁻¹` and `μ ∘ (1 ∧ η) = λ ∘ τ`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Chapter XIII.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory; Warner, Topics
in Topology and Homotopy Theory, arXiv:2007.02467.
Catalogue: ht-def-smash-product-over-an-a-infinity-ring-spectrum-r. -/
structure LSmashStructure.RightModuleSpectrum where
  carrier : 𝕃.Algebra
  act : (L.smash.obj carrier).obj R ⟶ carrier
  act_assoc : (L.smash.obj carrier).map φ ≫ act =
    (L.assoc carrier R R).inv ≫ (L.smash.map act).app R ≫ act
  act_unit : (L.smash.obj carrier).map η ≫ act =
    (L.braid carrier L.sphere).hom ≫ L.unitMap.app carrier

/-- A *left `R`-module under `R`*: a left `R`-module `N` with a map of left `R`-modules
`η_N : R → N`, that is `η_N ∘ φ = ν ∘ (1 ∧ η_N)`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Chapter XIII.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory; Warner, Topics
in Topology and Homotopy Theory, arXiv:2007.02467.
Catalogue: ht-def-mixed-smash-product-over-r-m-r-n-and-m-r-n. -/
structure LSmashStructure.ModuleUnder extends L.ModuleSpectrum η φ where
  unit : R ⟶ carrier
  unit_act : φ ≫ unit = (L.smash.obj R).map unit ≫ act

/-- A *right `R`-module under `R`*: a right `R`-module `M` with a map of right `R`-modules
`η_M : R → M`, that is `η_M ∘ φ = μ ∘ (η_M ∧ 1)`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Chapter XIII.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory; Warner, Topics
in Topology and Homotopy Theory, arXiv:2007.02467.
Catalogue: ht-def-mixed-smash-product-over-r-m-r-n-and-m-r-n. -/
structure LSmashStructure.RightModuleUnder extends L.RightModuleSpectrum η φ where
  unit : R ⟶ carrier
  unit_act : φ ≫ unit = (L.smash.map unit).app R ≫ act

variable {η φ} [HasCoequalizers 𝕃.Algebra] [HasPushouts 𝕃.Algebra] [HasEqualizers 𝕃.Algebra]
  [HasPullbacks 𝕃.Algebra] {M M' N N' : 𝕃.Algebra}

/-- The *smash product over `R`*, `M ∧_R N`, of a right `R`-module `(M, μ)` and a left
`R`-module `(N, ν)`: the coequalizer of `μ ∧ 1` and `(1 ∧ ν) ∘ α` from `(M ∧_𝕃 R) ∧_𝕃 N` to
`M ∧_𝕃 N`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Chapter XIII.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory; Warner, Topics
in Topology and Homotopy Theory, arXiv:2007.02467.
Catalogue: ht-def-smash-product-over-an-a-infinity-ring-spectrum-r. -/
abbrev LSmashStructure.relSmash (μ : (L.smash.obj M).obj R ⟶ M) (ν : (L.smash.obj R).obj N ⟶ N) :
    𝕃.Algebra :=
  coequalizer ((L.smash.map μ).app N) ((L.assoc M R N).hom ≫ (L.smash.obj M).map ν)

/-- `f ∧_R 1 : M ∧_R N → M' ∧_R N` for a map of right `R`-modules `f`, `f ∘ μ = μ' ∘ (f ∧ 1)`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Chapter XIII.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory; Warner, Topics
in Topology and Homotopy Theory, arXiv:2007.02467.
Catalogue: ht-def-smash-product-over-an-a-infinity-ring-spectrum-r. -/
def LSmashStructure.relSmashMapLeft {μ : (L.smash.obj M).obj R ⟶ M}
    {μ' : (L.smash.obj M').obj R ⟶ M'} (f : M ⟶ M') (hf : μ ≫ f = (L.smash.map f).app R ≫ μ')
    (ν : (L.smash.obj R).obj N ⟶ N) : L.relSmash μ ν ⟶ L.relSmash μ' ν :=
  coequalizer.desc ((L.smash.map f).app N ≫ coequalizer.π _ _) (by
    have h : (L.smash.map μ).app N ≫ (L.smash.map f).app N =
        (L.smash.map ((L.smash.map f).app R)).app N ≫ (L.smash.map μ').app N := by
      rw [← NatTrans.comp_app, ← Functor.map_comp, hf, Functor.map_comp, NatTrans.comp_app]
    rw [reassoc_of% h, coequalizer.condition]
    simp only [Category.assoc]
    rw [reassoc_of% (L.assoc_naturality_left f R N), NatTrans.naturality_assoc])

/-- `1 ∧_R g : M ∧_R N → M ∧_R N'` for a map of left `R`-modules `g`, `g ∘ ν = ν' ∘ (1 ∧ g)`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Chapter XIII.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory; Warner, Topics
in Topology and Homotopy Theory, arXiv:2007.02467.
Catalogue: ht-def-smash-product-over-an-a-infinity-ring-spectrum-r. -/
def LSmashStructure.relSmashMapRight {ν : (L.smash.obj R).obj N ⟶ N}
    {ν' : (L.smash.obj R).obj N' ⟶ N'} (g : N ⟶ N') (hg : ν ≫ g = (L.smash.obj R).map g ≫ ν')
    (μ : (L.smash.obj M).obj R ⟶ M) : L.relSmash μ ν ⟶ L.relSmash μ ν' :=
  coequalizer.desc ((L.smash.obj M).map g ≫ coequalizer.π _ _) (by
    rw [← NatTrans.naturality_assoc, coequalizer.condition]
    simp only [Category.assoc]
    rw [reassoc_of% (L.assoc_naturality_right M R g), ← Functor.map_comp_assoc,
      ← Functor.map_comp_assoc, hg])

variable {L} in
/-- The action `M ∧_R R → M` of a right `R`-module, induced by `μ`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Chapter XIII.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory; Warner, Topics
in Topology and Homotopy Theory, arXiv:2007.02467.
Catalogue: ht-def-smash-product-over-an-a-infinity-ring-spectrum-r. -/
def LSmashStructure.RightModuleSpectrum.relSmashAct (M : L.RightModuleSpectrum η φ) :
    L.relSmash M.act φ ⟶ M.carrier :=
  coequalizer.desc M.act (by rw [Category.assoc, M.act_assoc, Iso.hom_inv_id_assoc])

variable {L} in
/-- The action `R ∧_R N → N` of a left `R`-module, induced by `ν`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Chapter XIII.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory; Warner, Topics
in Topology and Homotopy Theory, arXiv:2007.02467.
Catalogue: ht-def-smash-product-over-an-a-infinity-ring-spectrum-r. -/
def LSmashStructure.ModuleSpectrum.relSmashAct (N : L.ModuleSpectrum η φ) :
    L.relSmash φ N.act ⟶ N.carrier :=
  coequalizer.desc N.act (by rw [N.act_assoc, Category.assoc])

/-- The *mixed smash product* `M ◁_R N` of a right `R`-module `M` under `R` and a left `R`-module
`N`: the pushout of `M ∧_R N ← R ∧_R N → N` (`η_M ∧_R 1` and the action of `N`).
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Chapter XIII.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory; Warner, Topics
in Topology and Homotopy Theory, arXiv:2007.02467.
Catalogue: ht-def-mixed-smash-product-over-r-m-r-n-and-m-r-n. -/
def LSmashStructure.mixedSmashLeft (M : L.RightModuleUnder η φ) (N : L.ModuleSpectrum η φ) :
    𝕃.Algebra :=
  pushout (L.relSmashMapLeft M.unit M.unit_act N.act) N.relSmashAct

/-- The *mixed smash product* of a right `R`-module `M` and a left `R`-module `N` under `R`:
the pushout of `M ∧_R N ← M ∧_R R → M` (`1 ∧_R η_N` and the action of `M`).
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Chapter XIII.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory; Warner, Topics
in Topology and Homotopy Theory, arXiv:2007.02467.
Catalogue: ht-def-mixed-smash-product-over-r-m-r-n-and-m-r-n. -/
def LSmashStructure.mixedSmashRight (M : L.RightModuleSpectrum η φ) (N : L.ModuleUnder η φ) :
    𝕃.Algebra :=
  pushout (L.relSmashMapRight N.unit N.unit_act M.act) M.relSmashAct

/-- `Δ : (M ∧_R R) ∪_{R ∧_R R} (R ∧_R N) → M ∪_R N`, the actions of `M` and `N`. The source is the
pushout along `η_M ∧_R 1` and `1 ∧_R η_N`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Chapter XIII.
See more: Blumberg, Cohen, Schlichtkrull, Topological Hochschild homology of Thom spectra and the free
loop space, arXiv:0811.0553, §4 (space-level analogue).
Catalogue: ht-def-unital-smash-product-over-r-m-r-n. -/
def LSmashStructure.unitalSmashDelta (M : L.RightModuleUnder η φ) (N : L.ModuleUnder η φ) :
    pushout (L.relSmashMapLeft M.unit M.unit_act φ) (L.relSmashMapRight N.unit N.unit_act φ) ⟶
      pushout M.unit N.unit :=
  pushout.desc (M.relSmashAct ≫ pushout.inl _ _) (N.relSmashAct ≫ pushout.inr _ _) (by
    refine coequalizer.hom_ext ?_
    simp only [LSmashStructure.relSmashMapLeft, LSmashStructure.relSmashMapRight,
      LSmashStructure.RightModuleSpectrum.relSmashAct,
      LSmashStructure.ModuleSpectrum.relSmashAct, coequalizer.π_desc_assoc, Category.assoc]
    rw [← reassoc_of% M.unit_act, ← reassoc_of% N.unit_act, pushout.condition])

/-- `θ : (M ∧_R R) ∪_{R ∧_R R} (R ∧_R N) → M ∧_R N`, namely `1 ∧_R η_N` and `η_M ∧_R 1`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Chapter XIII.
See more: Blumberg, Cohen, Schlichtkrull, Topological Hochschild homology of Thom spectra and the free
loop space, arXiv:0811.0553, §4 (space-level analogue).
Catalogue: ht-def-unital-smash-product-over-r-m-r-n. -/
def LSmashStructure.unitalSmashTheta (M : L.RightModuleUnder η φ) (N : L.ModuleUnder η φ) :
    pushout (L.relSmashMapLeft M.unit M.unit_act φ) (L.relSmashMapRight N.unit N.unit_act φ) ⟶
      L.relSmash M.act N.act :=
  pushout.desc (L.relSmashMapRight N.unit N.unit_act M.act)
    (L.relSmashMapLeft M.unit M.unit_act N.act) (by
    refine coequalizer.hom_ext ?_
    simp only [LSmashStructure.relSmashMapLeft, LSmashStructure.relSmashMapRight,
      coequalizer.π_desc_assoc, coequalizer.π_desc, Category.assoc]
    rw [NatTrans.naturality_assoc])

/-- The *unital smash product* `M *_R N` of `R`-modules under `R`: the pushout of
`M ∪_R N ← (M ∧_R R) ∪_{R ∧_R R} (R ∧_R N) → M ∧_R N` (`Δ` and `θ`).
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Chapter XIII.
See more: Blumberg, Cohen, Schlichtkrull, Topological Hochschild homology of Thom spectra and the free
loop space, arXiv:0811.0553, §4 (space-level analogue).
Catalogue: ht-def-unital-smash-product-over-r-m-r-n. -/
def LSmashStructure.unitalSmash (M : L.RightModuleUnder η φ) (N : L.ModuleUnder η φ) :
    𝕃.Algebra :=
  pushout (L.unitalSmashDelta M N) (L.unitalSmashTheta M N)

/-- The function `𝕃`-spectrum `F_R(M, N)` of left `R`-modules `(M, ν_M)`, `(N, ν_N)`: the equalizer
of `f ↦ f ∘ ν_M` and `f ↦ ν_N ∘ (1 ∧ f)` from `F_𝕃(M, N)` to `F_𝕃(R ∧_𝕃 M, N)`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Chapter XIII.
See more: Hovey, Shipley, Smith, Symmetric spectra, arXiv:math/9801077, Definition 2.2.9.
Catalogue: ht-def-mixed-function-spectrum-over-r-f-r-m-n. -/
def LSmashStructure.relFunction (νM : (L.smash.obj R).obj M ⟶ M)
    (νN : (L.smash.obj R).obj N ⟶ N) : 𝕃.Algebra :=
  equalizer ((L.function.map νM.op).app N) ((L.adj ((L.smash.obj R).obj M)).homEquiv _ _
    (L.shuffle _ R M ≫ (L.smash.obj R).map ((L.adj M).counit.app N) ≫ νN))

/-- The map `N → F_𝕃(R, N)` adjoint to `N ∧_𝕃 R ≅ R ∧_𝕃 N → N` (`τ`, then `ν`).
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Chapter XIII.
See more: Hovey, Shipley, Smith, Symmetric spectra, arXiv:math/9801077, Definition 2.2.9.
Catalogue: ht-def-mixed-function-spectrum-over-r-f-r-m-n. -/
def LSmashStructure.relUnitAdjoint (ν : (L.smash.obj R).obj N ⟶ N) :
    N ⟶ (L.function.obj (op R)).obj N :=
  (L.adj R).homEquiv N N ((L.braid N R).hom ≫ ν)

/-- The *mixed function spectrum* `F▷_R(M, N)` of a left `R`-module `M` under `R` and a left
`R`-module `N`: the pullback of `F_R(M, N) → F_𝕃(R, N) ← N` (`F_𝕃(η_M, 1)`, `relUnitAdjoint`).
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Chapter XIII.
See more: Hovey, Shipley, Smith, Symmetric spectra, arXiv:math/9801077, Definition 2.2.9.
Catalogue: ht-def-mixed-function-spectrum-over-r-f-r-m-n. -/
def LSmashStructure.relMixedFunction (M : L.ModuleUnder η φ) (N : L.ModuleSpectrum η φ) :
    𝕃.Algebra :=
  pullback ((equalizer.ι _ _ : L.relFunction M.act N.act ⟶ _) ≫
    (L.function.map M.unit.op).app N.carrier) (L.relUnitAdjoint N.act)

end CoordinateFree
