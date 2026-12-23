import Canon.AlgebraicTopology.Spectrum.SpaceAction
import Mathlib.CategoryTheory.Quotient

universe u v

open CategoryTheory OnePoint Topology

namespace CoordinateFree

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U] {A : IndexingSet U}

/-- A *homotopy* `H : f ≃ g` of maps of prespectra `f g : X → Y`: a map `X ∧ I₊ → Y`, i.e. based
maps `H_V : I × X_V → Y_V` with `H_W(t, i_{V,W}(x, a)) = i_{V,W}(H_V(t, x), a)`,
`H_V(0, -) = f_V` and `H_V(1, -) = g_V`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §1.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory, §1, after
Proposition 1.2; Rezk, Notes on the Hopkins–Miller theorem.
See more: Rezk, Notes on the Hopkins–Miller theorem, §8.3, unnumbered.
See more: Rezk, Notes on the Hopkins–Miller theorem, p. 18, unnumbered
(homotopies of spectrum maps).
Catalogue: ht-def-homotopy-category-of-spectra. -/
structure Prespectrum.Homotopy {X Y : Prespectrum.{u, v} A} (f g : X ⟶ Y) extends
    TensorHom unitInterval X Y where
  /-- `H_V(0, x) = f_V(x)`. -/
  map_zero : ∀ V x, map V (0, x) = f.map V x
  /-- `H_V(1, x) = g_V(x)`. -/
  map_one : ∀ V x, map V (1, x) = g.map V x

/-- The *homotopy relation* on maps of spectra: `f ≃ g` if there is a homotopy `E ∧ I₊ → E'`
from `f` to `g`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §1.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory, §1, after
Proposition 1.2; Rezk, Notes on the Hopkins–Miller theorem.
See more: Rezk, Notes on the Hopkins–Miller theorem, §8.3, unnumbered.
See more: Rezk, Notes on the Hopkins–Miller theorem, p. 18, unnumbered
(homotopies of spectrum maps).
Catalogue: ht-def-homotopy-category-of-spectra. -/
def Spectrum.homotopic (A : IndexingSet U) : HomRel (Spectrum.{u, v} A) :=
  fun _ _ f g => Nonempty (Prespectrum.Homotopy f.hom g.hom)

/-- The *homotopy category* `hSA` of spectra on `A`: spectra, and maps of spectra modulo homotopy.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §1.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory, §1, after
Proposition 1.2; Rezk, Notes on the Hopkins–Miller theorem.
See more: Rezk, Notes on the Hopkins–Miller theorem, §8.3, unnumbered.
See more: Rezk, Notes on the Hopkins–Miller theorem, p. 18, unnumbered
(homotopies of spectrum maps).
Catalogue: ht-def-homotopy-category-of-spectra. -/
def Spectrum.HomotopyCategory (A : IndexingSet U) : Type _ :=
  CategoryTheory.Quotient (Spectrum.homotopic.{u, v} A)

/-- The category structure on `hSA`: composition of homotopy classes.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §1.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory, §1, after
Proposition 1.2; Rezk, Notes on the Hopkins–Miller theorem.
See more: Rezk, Notes on the Hopkins–Miller theorem, §8.3, unnumbered.
See more: Rezk, Notes on the Hopkins–Miller theorem, p. 18, unnumbered
(homotopies of spectrum maps).
Catalogue: ht-def-homotopy-category-of-spectra. -/
instance (A : IndexingSet U) : Category (Spectrum.HomotopyCategory.{u, v} A) :=
  inferInstanceAs (Category (CategoryTheory.Quotient _))

/-- The functor `SA → hSA` sending a map of spectra to its homotopy class.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §1.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory, §1, after
Proposition 1.2; Rezk, Notes on the Hopkins–Miller theorem.
See more: Rezk, Notes on the Hopkins–Miller theorem, §8.3, unnumbered.
See more: Rezk, Notes on the Hopkins–Miller theorem, p. 18, unnumbered
(homotopies of spectrum maps).
Catalogue: ht-def-homotopy-category-of-spectra. -/
def Spectrum.toHomotopyCategory (A : IndexingSet U) :
    Spectrum.{u, v} A ⥤ Spectrum.HomotopyCategory.{u, v} A :=
  CategoryTheory.Quotient.functor _

/-- The *cofibre* (mapping cone) `Cf = E' ∪_f CE` of a map of spectra `f : E → E'`, `CE = E ∧ I`
with `I` based at `1`: a spectrum with `i : E' → Cf` and a null-homotopy `c : i ∘ f ≃ *` (the
map `CE → Cf`) such that every pair of `g : E' → Y` and a null-homotopy `H : g ∘ f ≃ *` is
`(φ ∘ i, φ ∘ c)` for a unique `φ : Cf → Y`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §1.
See more: Malkiewich, Spectra and stable homotopy theory (draft, 8 Aug 2023), Definition 2.4.6.
See more: Lewis–May–Steinberger, Equivariant stable homotopy theory, p. 488, unnumbered
(paragraph preceding Lemma 3.6).
Catalogue: ht-def-mapping-cone-cofibration-for-spectra. -/
structure Spectrum.MappingCone {E E' : Spectrum.{u, v} A} (f : E ⟶ E') where
  /-- The spectrum `Cf`. -/
  spectrum : Spectrum.{u, v} A
  /-- The inclusion `i : E' → Cf`. -/
  inl : E' ⟶ spectrum
  /-- The map `CE → Cf`, a null-homotopy of `i ∘ f`. -/
  cone : Prespectrum.Homotopy (f ≫ inl).hom (Prespectrum.constHom E.obj spectrum.obj)
  /-- `Cf` is the pushout `E' ∪_f CE`. -/
  universal : ∀ (Y : Spectrum.{u, v} A) (g : E' ⟶ Y)
    (H : Prespectrum.Homotopy (f ≫ g).hom (Prespectrum.constHom E.obj Y.obj)),
    ∃! φ : spectrum ⟶ Y, inl ≫ φ = g ∧ ∀ V t x, φ.hom.map V (cone.map V (t, x)) = H.map V (t, x)

/-- A map of spectra `i : E → E'` is a *cofibration* if it has the homotopy extension property:
every homotopy `h : f ∘ i ≃ g` (`f : E' → F`) is the restriction along `i` of a homotopy of `f`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §1.
See more: Malkiewich, Spectra and stable homotopy theory (draft, 8 Aug 2023), Definition 2.4.6.
See more: Lewis–May–Steinberger, Equivariant stable homotopy theory, p. 488, unnumbered
(paragraph preceding Lemma 3.6).
Catalogue: ht-def-mapping-cone-cofibration-for-spectra. -/
def Spectrum.IsCofibration {E E' : Spectrum.{u, v} A} (i : E ⟶ E') : Prop :=
  ∀ (F : Spectrum.{u, v} A) (f : E' ⟶ F) (g : E ⟶ F)
    (h : Prespectrum.Homotopy (i ≫ f).hom g.hom),
    ∃ (f' : E' ⟶ F) (h' : Prespectrum.Homotopy f.hom f'.hom),
      ∀ V t x, h'.map V (t, i.hom.map V x) = h.map V (t, x)

/-- The *fibre* `Ff = X ×_f PY` of a map of prespectra `f : X → Y`, `PY = F(I, Y)` with `I` based
at `1`: `(Ff)_V = {(x, γ) ∈ X_V × map(I, Y_V) | γ(0) = f_V(x), γ(1) = *}`, structure maps
`(x, γ, a) ↦ (i_{V,W}(x, a), i_{V,W}(γ(-), a))`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §1.
See more: Malkiewich, Spectra and stable homotopy theory (draft, 8 Aug 2023), Definition 2.4.6.
Catalogue: ht-def-fiber-fibration-for-spectra. -/
def Prespectrum.fiber {X Y : Prespectrum.{u, v} A} (f : X ⟶ Y) : Prespectrum.{u, v} A where
  space V :=
    {p : X.space V × C(unitInterval, Y.space V) // p.2 0 = f.map V p.1 ∧ p.2 1 = Y.base V}
  base V := ⟨(X.base V, .const _ (Y.base V)), (f.map_base V).symm, rfl⟩
  structureMap V W h :=
    let c : C(C(unitInterval, Y.space V) × OnePoint ↥(W.1 ⊓ V.1ᗮ), C(unitInterval, Y.space W)) :=
      (Y.cotensor unitInterval).structureMap V W h
    { toFun := fun q => ⟨(X.structureMap V W h (q.1.1.1, q.2), c (q.1.1.2, q.2)),
        by
          show Y.structureMap V W h (q.1.1.2 0, q.2) =
            f.map W (X.structureMap V W h (q.1.1.1, q.2))
          rw [q.1.2.1, f.map_structureMap],
        by
          show Y.structureMap V W h (q.1.1.2 1, q.2) = Y.base W
          rw [q.1.2.2, Y.structureMap_base]⟩
      continuous_toFun := by
        refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
        · exact (X.structureMap V W h).continuous.comp
            ((continuous_fst.comp (continuous_subtype_val.comp continuous_fst)).prodMk
              continuous_snd)
        · exact c.continuous.comp
            ((continuous_snd.comp (continuous_subtype_val.comp continuous_fst)).prodMk
              continuous_snd) }
  structureMap_base V W h a :=
    Subtype.ext (Prod.ext (X.structureMap_base V W h a)
      ((Y.cotensor unitInterval).structureMap_base V W h a))
  structureMap_infty V W h q :=
    Subtype.ext (Prod.ext (X.structureMap_infty V W h q.1.1)
      ((Y.cotensor unitInterval).structureMap_infty V W h q.1.2))
  structureMap_self V q :=
    Subtype.ext (Prod.ext (X.structureMap_self V q.1.1)
      ((Y.cotensor unitInterval).structureMap_self V q.1.2))
  structureMap_trans V₁ V₂ V₃ h₁₂ h₂₃ q a b :=
    Subtype.ext (Prod.ext (X.structureMap_trans V₁ V₂ V₃ h₁₂ h₂₃ q.1.1 a b)
      ((Y.cotensor unitInterval).structureMap_trans V₁ V₂ V₃ h₁₂ h₂₃ q.1.2 a b))

/-- The projection `Ff → X`, `(x, γ) ↦ x`, of the fibre of `f : X → Y`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §1.
See more: Malkiewich, Spectra and stable homotopy theory (draft, 8 Aug 2023), Definition 2.4.6.
Catalogue: ht-def-fiber-fibration-for-spectra. -/
def Prespectrum.fiberι {X Y : Prespectrum.{u, v} A} (f : X ⟶ Y) : fiber f ⟶ X where
  map _ := ⟨fun q => q.1.1, continuous_fst.comp continuous_subtype_val⟩
  map_base _ := rfl
  map_structureMap _ _ _ _ := rfl

/-- A map of spectra `p : E → E'` is a *fibration* if it has the covering homotopy property:
every homotopy `h : p ∘ f ≃ g` (`f : F → E`) is `p ∘ h̃` for a homotopy `h̃` of `f`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §1.
See more: Malkiewich, Spectra and stable homotopy theory (draft, 8 Aug 2023), Definition 2.4.6.
Catalogue: ht-def-fiber-fibration-for-spectra. -/
def Spectrum.IsFibration {E E' : Spectrum.{u, v} A} (p : E ⟶ E') : Prop :=
  ∀ (F : Spectrum.{u, v} A) (f : F ⟶ E) (g : F ⟶ E')
    (h : Prespectrum.Homotopy (f ≫ p).hom g.hom),
    ∃ (f' : F ⟶ E) (h' : Prespectrum.Homotopy f.hom f'.hom),
      ∀ V t x, p.hom.map V (h'.map V (t, x)) = h.map V (t, x)

end CoordinateFree
