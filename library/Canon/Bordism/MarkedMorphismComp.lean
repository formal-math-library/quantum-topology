/-
Composition of morphisms of marked surfaces.
-/
import Canon.Bordism.MarkedMorphism
import Canon.LinearAlgebra.WallTripleIndex
import Canon.Lemmas.Bordism.ComponentCup
import Canon.Lemmas.Bordism.IntersectionFormDiffeomorph
import Canon.Lemmas.Bordism.MarkedDiffeo
import Canon.Lemmas.LinearAlgebra.LagrangianBaseChange
import Canon.Lemmas.SingularCohomology.Chains

/-!
# Composition of morphisms of marked surfaces

A morphism of marked surfaces, in the sense of Walker and of Andersen and Ueno, is an isotopy
class of diffeomorphisms of marked surfaces together with an integer.  When two morphisms are
composed the classes are composed, but the integers do not simply add up: the composite receives
a correction term, Wall's triple index of three Lagrangian subspaces of the first real homology
of the last surface, namely the images of the Lagrangian subgroups of the first two surfaces and
the Lagrangian subgroup of the last one.  This correction is what resolves the framing anomaly.

The marked surfaces are those of `BordismB.MarkedSurface`, whose Lagrangian subgroup is given by
the Poincaré dual subgroup of the first integral cohomology.  So the image `f_* L` of a subgroup
under a diffeomorphism `f` is met as the subgroup of the classes whose pull-back along `f` lies
in `L`, the intersection pairing is the cup product pairing, and the first real homology is the
real vector space `ℝ ⊗ H¹(Σ; ℤ)` with the real-bilinear extension of the cup product pairing.

## Main definitions

* `BordismB.MarkedSurface.Morphism.comp g f`: the composite of two morphisms of marked surfaces.
* `BordismB.MarkedSurface.Morphism.MarkedDiffeo.trans f g`: the composite of two diffeomorphisms
  of marked surfaces; `BordismB.MarkedSurface.Morphism.compClass d c`: the composite of two
  isotopy classes; `BordismB.MarkedSurface.Morphism.push c L`: the subgroup onto which an
  isotopy class carries a subgroup of the first cohomology.
* `BordismB.MarkedSurface.cupForm S`: the cup product pairing of a marked surface,
  `BordismB.MarkedSurface.realForm S`: its real-bilinear extension, and
  `BordismB.MarkedSurface.wallIndex S A B C`: Wall's triple index of the real spans of three
  subgroups.
-/

open scoped Manifold ContDiff TensorProduct
open AlgebraicTopology

noncomputable section

namespace BordismB

namespace MarkedSurface

variable {S₁ S₂ S₃ : MarkedSurface}

/-- The composite of two diffeomorphisms of marked surfaces: `f` followed by `g`. -/
def Morphism.MarkedDiffeo.trans (f : Morphism.MarkedDiffeo S₁ S₂)
    (g : Morphism.MarkedDiffeo S₂ S₃) : Morphism.MarkedDiffeo S₁ S₃ :=
  ⟨f.1.trans g.1, f.2.trans g.2⟩

/-- An isotopy of diffeomorphisms of marked surfaces composed, stage by stage, with a
diffeomorphism of marked surfaces after it. -/
theorem Morphism.Isotopic.trans_right {f f' : Morphism.MarkedDiffeo S₁ S₂}
    (h : Morphism.Isotopic f f') (g : Morphism.MarkedDiffeo S₂ S₃) :
    Morphism.Isotopic (f.trans g) (f'.trans g) := by
  obtain ⟨F, hF, rfl, rfl⟩ := h
  exact ⟨fun t => (F t).trans g, g.1.contMDiff.comp hF, rfl, rfl⟩

/-- An isotopy of diffeomorphisms of marked surfaces composed, stage by stage, with a
diffeomorphism of marked surfaces before it. -/
theorem Morphism.Isotopic.trans_left {g g' : Morphism.MarkedDiffeo S₂ S₃}
    (h : Morphism.Isotopic g g') (f : Morphism.MarkedDiffeo S₁ S₂) :
    Morphism.Isotopic (f.trans g) (f.trans g') := by
  obtain ⟨G, hG, rfl, rfl⟩ := h
  exact ⟨fun t => f.trans (G t),
    hG.comp (contMDiff_fst.prodMk (f.1.contMDiff.comp contMDiff_snd)), rfl, rfl⟩

/-- The composite `d ∘ c` of two isotopy classes of diffeomorphisms of marked surfaces: the
class of a diffeomorphism of `c` followed by a diffeomorphism of `d`. -/
def Morphism.compClass (d : Quot (Morphism.Isotopic (S₁ := S₂) (S₂ := S₃)))
    (c : Quot (Morphism.Isotopic (S₁ := S₁) (S₂ := S₂))) :
    Quot (Morphism.Isotopic (S₁ := S₁) (S₂ := S₃)) :=
  Quot.liftOn₂ d c (fun g f => Quot.mk _ (f.trans g))
    (fun g _ _ h => Quot.sound (h.trans_right g)) (fun _ _ f h => Quot.sound (h.trans_left f))

/-- The subgroup of the first integral cohomology of `S₂` onto which the isotopy class `c` of
diffeomorphisms of marked surfaces from `S₁` to `S₂` carries a subgroup `L` of the first
integral cohomology of `S₁`: the classes of `S₂` whose pull-back along a diffeomorphism of `c`
lies in `L`.  In terms of the Poincaré dual homology classes this is the image `c_* L` of `L`
under the map that `c` induces on the first homology. -/
def Morphism.push (c : Quot (Morphism.Isotopic (S₁ := S₁) (S₂ := S₂)))
    (L : Submodule ℤ (singularCohomologyB ℤ S₁.surface.carrier ℤ 1)) :
    Submodule ℤ (singularCohomologyB ℤ S₂.surface.carrier ℤ 1) :=
  Quot.liftOn c
    (fun f => L.comap (singularCohomologyB.map ℤ ℤ 1
      (⟨f.1, f.1.continuous⟩ : C(S₁.surface.carrier, S₂.surface.carrier))))
    fun _ _ h => by rw [singularCohomologyB.map_eq_of_homotopic ℤ ℤ 1 h.homotopic]

/-- **The surface of a marked surface has exactly one cup product pairing** on its first
integral cohomology: it has one, for which its Lagrangian subgroup is Lagrangian, and two cup
product pairings of a closed oriented surface are equal, because two fundamental cycles differ
by a boundary. -/
theorem existsUnique_isCupPairing (S : MarkedSurface) :
    ∃! β, S.surface.IsCupPairing (p := 1) (q := 1) ℤ β :=
  ⟨_, S.isIntegralLagrangian.choose_spec.1, fun _ h =>
    ClosedOrientedManifold.IsCupPairing.eq (k := 1) h S.isIntegralLagrangian.choose_spec.1⟩

/-- The *cup product pairing* of a marked surface: the pairing `(a, b) ↦ ⟨a ∪ b, [Σ]⟩` on the
first integral cohomology of its surface `Σ`, which is Poincaré dual to the intersection pairing
of the first integral homology.  It is the one bilinear form which is a cup product pairing of
the surface, by `BordismB.MarkedSurface.existsUnique_isCupPairing`. -/
def cupForm (S : MarkedSurface) :
    LinearMap.BilinForm ℤ (singularCohomologyB ℤ S.surface.carrier ℤ 1) :=
  Classical.choose S.existsUnique_isCupPairing

/-- The cup product pairing of a marked surface is a cup product pairing of its surface. -/
theorem isCupPairing_cupForm (S : MarkedSurface) :
    S.surface.IsCupPairing (p := 1) (q := 1) ℤ S.cupForm :=
  (Classical.choose_spec S.existsUnique_isCupPairing).1

/-- The cup product pairing of a marked surface vanishes on its Lagrangian subgroup. -/
theorem cupForm_apply_eq_zero (S : MarkedSurface) :
    ∀ a ∈ S.lagrangian, ∀ b ∈ S.lagrangian, S.cupForm a b = 0 :=
  S.isIntegralLagrangian.apply_eq_zero S.isCupPairing_cupForm

/-- The cup product pairing of a marked surface `S'` vanishes on the subgroup onto which an
isotopy class carries the Lagrangian subgroup of a marked surface `S`: a diffeomorphism which
preserves orientation preserves the cup product pairings. -/
theorem cupForm_push_apply_eq_zero (S' : MarkedSurface) {S : MarkedSurface}
    (c : Quot (Morphism.Isotopic (S₁ := S) (S₂ := S'))) :
    ∀ a ∈ Morphism.push c S.lagrangian, ∀ b ∈ Morphism.push c S.lagrangian,
      S'.cupForm a b = 0 := by
  induction c using Quot.ind with
  | mk f =>
    intro a ha b hb
    rw [← ClosedOrientedManifold.IsCupPairing.apply_map_map (k := 1)
      S.isCupPairing_cupForm S'.isCupPairing_cupForm f.1 f.2.1 a b]
    exact S.cupForm_apply_eq_zero _ ha _ hb

/-- The *real intersection form* of a marked surface: the real-bilinear extension of its cup
product pairing to the real vector space `ℝ ⊗ H¹(Σ; ℤ)`, which stands for the first real
homology of the surface `Σ` with its intersection form. -/
def realForm (S : MarkedSurface) :
    LinearMap.BilinForm ℝ (ℝ ⊗[ℤ] singularCohomologyB ℤ S.surface.carrier ℤ 1) :=
  S.cupForm.baseChange ℝ

/-- The real intersection form of a marked surface vanishes on the real span of a subgroup on
which the cup product pairing vanishes. -/
theorem realForm_apply_eq_zero (S : MarkedSurface)
    {L : Submodule ℤ (singularCohomologyB ℤ S.surface.carrier ℤ 1)}
    (h : ∀ a ∈ L, ∀ b ∈ L, S.cupForm a b = 0) :
    ∀ a ∈ L.baseChange ℝ, ∀ b ∈ L.baseChange ℝ, S.realForm a b = 0 :=
  LinearMap.BilinForm.baseChange_real_apply_eq_zero S.cupForm h

/-- *Wall's triple index* `σ(A, B, C)` of three subgroups `A`, `B`, `C` of the first integral
cohomology of a marked surface on which its cup product pairing vanishes: Wall's triple index,
for the real intersection form, of their real spans in `ℝ ⊗ H¹(Σ; ℤ)`. -/
def wallIndex (S : MarkedSurface)
    (A B C : Submodule ℤ (singularCohomologyB ℤ S.surface.carrier ℤ 1))
    (hA : ∀ a ∈ A, ∀ b ∈ A, S.cupForm a b = 0) (hB : ∀ a ∈ B, ∀ b ∈ B, S.cupForm a b = 0)
    (hC : ∀ a ∈ C, ∀ b ∈ C, S.cupForm a b = 0) : ℤ :=
  S.realForm.wallTripleIndex (S.realForm_apply_eq_zero hA) (S.realForm_apply_eq_zero hB)
    (S.realForm_apply_eq_zero hC)

/-- The **composite of two morphisms of marked surfaces** `(f₁, s₁) : Σ₁ → Σ₂` and
`(f₂, s₂) : Σ₂ → Σ₃`, for marked surfaces `Σ_i = (Σ_i, P_i, V_i, L_i)`: the morphism of marked
surfaces from `Σ₁` to `Σ₃` whose isotopy class is the class of the composed diffeomorphism
`f₂ ∘ f₁` and whose integer is

`s₂ + s₁ - σ((f₂ ∘ f₁)_* L₁, (f₂)_* L₂, L₃)`,

where `σ` is Wall's triple index, for the real intersection form of `Σ₃`, of the real spans of
three subgroups of the first cohomology of `Σ₃`: the Lagrangian subgroup of `Σ₁` carried by
`f₂ ∘ f₁`, the Lagrangian subgroup of `Σ₂` carried by `f₂`, and the Lagrangian subgroup of `Σ₃`.

See more: andersen-ueno-rt-from-cft p.5
See more: andersen-ueno-rt-from-cft p.5
Convention: `g` is `(f₂, s₂)`, `f` is `(f₁, s₁)`. As in `MarkedSurface`, homology is met by Poincaré dual cohomology: `c_* L` is the classes whose pull-back along `c` lies in `L`, the intersection form is the surface's one cup product pairing, and the Lagrangian subspaces are the real spans in `ℝ ⊗ H¹(Σ₃; ℤ)`. -/
def Morphism.comp (g : Morphism S₂ S₃) (f : Morphism S₁ S₂) : Morphism S₁ S₃ where
  isotopyClass := Morphism.compClass g.isotopyClass f.isotopyClass
  weight := g.weight + f.weight - S₃.wallIndex
    (Morphism.push (Morphism.compClass g.isotopyClass f.isotopyClass) S₁.lagrangian)
    (Morphism.push g.isotopyClass S₂.lagrangian) S₃.lagrangian
    (S₃.cupForm_push_apply_eq_zero (Morphism.compClass g.isotopyClass f.isotopyClass))
    (S₃.cupForm_push_apply_eq_zero g.isotopyClass) S₃.cupForm_apply_eq_zero

end MarkedSurface

end BordismB
