import Canon.AlgebraicTopology.Spectrum.LSpectrum.OperadicSmash
import Mathlib.CategoryTheory.Monad.Products

universe u v

open CategoryTheory Limits Opposite

noncomputable section

namespace CoordinateFree

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

set_option hygiene false in
local notation "𝕌" => (IndexingSet.univ : IndexingSet U)

variable {𝕃 : Monad (Spectrum.{u, v} 𝕌)} (L : LSmashStructure 𝕃)

section Pushouts

variable [HasPushouts 𝕃.Algebra]

/-- The *mixed smash product* `M ◁ N` of an `𝕃`-spectrum `M` under `S` (unit `η : S → M`) and an
`𝕃`-spectrum `N`: the pushout of `M ∧_𝕃 N ← S ∧_𝕃 N → N` (`η ∧ 1` and `λ`).
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Definition XIII.1.1.
See more: Elmendorf–Kriz–Mandell–May, Modern foundations for stable homotopy theory; Warner, Topics in
Topology and Homotopy Theory, arXiv:2007.02467.
Catalogue: ht-def-mixed-smash-products-of-l-spectra-under-s. -/
def LSmashStructure.sphereMixedSmashLeft (M : Under L.sphere) (N : 𝕃.Algebra) : 𝕃.Algebra :=
  pushout ((L.smash.map M.hom).app N) (L.unitMap.app N)

/-- The *mixed smash product* `N ▷ M` of an `𝕃`-spectrum `N` and an `𝕃`-spectrum `M` under `S`:
the pushout of `N ∧_𝕃 M ← N ∧_𝕃 S → N` (`1 ∧ η` and the right unit `λ ∘ τ`).
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Definition XIII.1.1.
See more: Elmendorf–Kriz–Mandell–May, Modern foundations for stable homotopy theory; Warner, Topics in
Topology and Homotopy Theory, arXiv:2007.02467.
Catalogue: ht-def-mixed-smash-products-of-l-spectra-under-s. -/
def LSmashStructure.sphereMixedSmashRight (N : 𝕃.Algebra) (M : Under L.sphere) : 𝕃.Algebra :=
  pushout ((L.smash.obj N).map M.hom) ((L.braid N L.sphere).hom ≫ L.unitMap.app N)

variable {L}
  (hS : (L.braid L.sphere L.sphere).hom ≫ L.unitMap.app L.sphere = L.unitMap.app L.sphere)

include hS in
/-- The map `Δ : (M ∧_𝕃 S) ∪_{S ∧_𝕃 S} (S ∧_𝕃 N) → M ∪_S N` given by the unit maps, `λ ∘ τ` on
`M ∧_𝕃 S` and `λ` on `S ∧_𝕃 N`; it is well defined because `λ ∘ τ = λ` on `S ∧_𝕃 S` (`hS`).
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Definition XIII.1.8.
See more: Blumberg–Cohen–Schlichtkrull, Topological Hochschild homology of Thom spectra and the free
loop space, arXiv:0811.0553, §4 (space-level analogue).
Catalogue: ht-def-unital-operadic-smash-product-of-l-spectra-under-s. -/
def LSmashStructure.unitalSmashΔ (M N : Under L.sphere) :
    pushout ((L.smash.map M.hom).app L.sphere) ((L.smash.obj L.sphere).map N.hom) ⟶
      pushout M.hom N.hom :=
  pushout.desc ((L.braid M.right L.sphere).hom ≫ L.unitMap.app M.right ≫ pushout.inl _ _)
    (L.unitMap.app N.right ≫ pushout.inr _ _) (by
      have hu : (L.smash.obj L.sphere).map M.hom ≫ L.unitMap.app M.right =
          L.unitMap.app L.sphere ≫ M.hom := L.unitMap.naturality M.hom
      have hv : (L.smash.obj L.sphere).map N.hom ≫ L.unitMap.app N.right =
          L.unitMap.app L.sphere ≫ N.hom := L.unitMap.naturality N.hom
      rw [reassoc_of% (L.braid_naturality_left M.hom L.sphere), reassoc_of% hu, reassoc_of% hS,
        reassoc_of% hv, pushout.condition])

variable (L) in
/-- The map `θ : (M ∧_𝕃 S) ∪_{S ∧_𝕃 S} (S ∧_𝕃 N) → M ∧_𝕃 N` given by `1 ∧ η : M ∧_𝕃 S → M ∧_𝕃 N`
and `η ∧ 1 : S ∧_𝕃 N → M ∧_𝕃 N`, which agree on `S ∧_𝕃 S`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Definition XIII.1.8.
See more: Blumberg–Cohen–Schlichtkrull, Topological Hochschild homology of Thom spectra and the free
loop space, arXiv:0811.0553, §4 (space-level analogue).
Catalogue: ht-def-unital-operadic-smash-product-of-l-spectra-under-s. -/
def LSmashStructure.unitalSmashθ (M N : Under L.sphere) :
    pushout ((L.smash.map M.hom).app L.sphere) ((L.smash.obj L.sphere).map N.hom) ⟶
      (L.smash.obj M.right).obj N.right :=
  pushout.desc ((L.smash.obj M.right).map N.hom) ((L.smash.map M.hom).app N.right)
    ((L.smash.map M.hom).naturality N.hom).symm

include hS in
/-- The *unital operadic smash product* `M ⋆_𝕃 N` of `𝕃`-spectra `M`, `N` under `S`: the pushout of
`M ∪_S N ← (M ∧_𝕃 S) ∪_{S ∧_𝕃 S} (S ∧_𝕃 N) → M ∧_𝕃 N` (`Δ` and `θ`), under `S` by the composite
`S → M ∪_S N → M ⋆_𝕃 N`. It does not use `S ∧_𝕃 S ≅ S`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Definition XIII.1.8.
See more: Blumberg–Cohen–Schlichtkrull, Topological Hochschild homology of Thom spectra and the free
loop space, arXiv:0811.0553, §4 (space-level analogue).
Catalogue: ht-def-unital-operadic-smash-product-of-l-spectra-under-s. -/
def LSmashStructure.sphereUnitalSmash (M N : Under L.sphere) : Under L.sphere :=
  Under.mk (M.hom ≫ pushout.inl M.hom N.hom ≫
    pushout.inl (LSmashStructure.unitalSmashΔ hS M N) (L.unitalSmashθ M N))

end Pushouts

/-- An `𝕃`-spectrum `N` is *counital* if the natural map `λ : N → F_𝕃(S, N)` (adjoint to
`λ ∘ τ : N ∧_𝕃 S → N`) is an isomorphism.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Definition II.2.1.
See more: May, What precisely are E∞ ring spaces and E∞ ring spectra?, arXiv:0903.2813, §11 (mirror
image category).
Catalogue: ht-def-counital-l-spectrum-and-the-mirror-category-s. -/
def LSmashStructure.IsCounital : ObjectProperty 𝕃.Algebra := fun N => IsIso (L.unitAdjoint N)

/-- The *mirror category* `𝓜^S`: the full subcategory of `𝕃`-spectra on the counital ones.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Definition II.2.1.
See more: May, What precisely are E∞ ring spaces and E∞ ring spectra?, arXiv:0903.2813, §11 (mirror
image category).
Catalogue: ht-def-counital-l-spectrum-and-the-mirror-category-s. -/
abbrev LSmashStructure.CounitalLSpectrum := L.IsCounital.FullSubcategory

end CoordinateFree
