import Canon.AlgebraicTopology.Spectrum.ChangeOfUniverse
import Canon.AlgebraicTopology.Spectrum.HomotopyCategory
import Canon.AlgebraicTopology.Spectrum.Spectrification
import Canon.Topology.Constructions.SmashProduct
import Canon.Topology.Homotopy.HCofibration

/-!
# Tame spectra and families of spectra

The file defines cofibrant prespectra and spectra, the tame spectra, which are homotopy equivalent
to cofibrant ones, and the category of families of spectra over one universe that are indexed by the
finite-dimensional subspaces of another, with the families that come from linear isometries and from
spaces.
-/

universe u u' v

open CategoryTheory OnePoint Topology

namespace CoordinateFree

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {U' : Type u'} [NormedAddCommGroup U'] [InnerProductSpace ℝ U'] {A : IndexingSet U}

open IndexingSet (mapIsometry)

/-- A prespectrum `D` is *Σ-cofibrant* if every structure map `i_{V,W} : D_V ∧ S^{W-V} → D_W`
(`V ⊆ W`) is a based cofibration: for a pointed space `(T, t₀)`, a based `f : D_W → T` and a based
homotopy `H` of `D_V ∧ S^{W-V}` (a homotopy of `D_V × S^{W-V}` sending the wedge to `t₀` at each
time) starting at `f ∘ i_{V,W}`, there is a based homotopy of `D_W` starting at `f` and
extending `H`.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, Units of ring spectra and Thom spectra, Definition 5.15.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Definition 2.4.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory, Definition
1.6; Ando, Blumberg, Gepner, Hopkins, Rezk, Units of ring spectra and Thom spectra, arXiv:0810.4535,
Definition 3.15.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory, Definition 1.6
(recall); Ando, Blumberg, Gepner, Hopkins, Rezk, Units of ring spectra and Thom spectra,
arXiv:0810.4535, Definition 3.15; Warner, Topics in Topology and Homotopy Theory, arXiv:2007.02467.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory, Definition 1.6
(Σ-cofibrant); Ando, Blumberg, Gepner, Hopkins, Rezk, Units of ring spectra and Thom spectra,
arXiv:0810.4535, Definition 3.15.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, p. 238.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory, Definition 1.6
(tame).
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §X.4.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory, Definition
1.6; Ando, Blumberg, Gepner, Hopkins, Rezk, Units of ring spectra and Thom spectra, arXiv:0810.4535,
Definition 3.15.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Definition X.4.1(i).
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory, Definition
1.6(i); Warner, Topics in Topology and Homotopy Theory, arXiv:2007.02467.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Definition X.4.1.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory, Definition
1.6, last sentence; Ando, Blumberg, Gepner, Hopkins, Rezk, Units of ring spectra and Thom spectra,
arXiv:0810.4535, Definition 3.15; Warner, Topics in Topology and Homotopy Theory, arXiv:2007.02467.
Catalogue: ht-def-cofibrant-spectrum. -/
def Prespectrum.IsSigmaCofibrant (D : Prespectrum.{u, v} A) : Prop :=
  ∀ (V W : A) (h : V.1 ≤ W.1) (T : Type v) [TopologicalSpace T] (t₀ : T)
    (f : C(D.space W, T)) (H : C((D.space V × OnePoint ↥(W.1 ⊓ V.1ᗮ)) × unitInterval, T)),
    f (D.base W) = t₀ →
    (∀ p t, (p.1 = D.base V ∨ p.2 = ∞) → H (p, t) = t₀) →
    (∀ p, H (p, 0) = f (D.structureMap V W h p)) →
    ∃ H' : C(D.space W × unitInterval, T), (∀ y, H' (y, 0) = f y) ∧
      (∀ t, H' (D.base W, t) = t₀) ∧ ∀ p t, H' (D.structureMap V W h p, t) = H (p, t)

/-- A spectrum `Z` is *Σ-cofibrant* if `Z ≅ LD` for a Σ-cofibrant prespectrum `D`: there is a map
`η : D → Z` through which every map from `D` to a spectrum factors uniquely.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, Units of ring spectra and Thom spectra, Definition 5.15.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Definition 2.4.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory, Definition
1.6; Ando, Blumberg, Gepner, Hopkins, Rezk, Units of ring spectra and Thom spectra, arXiv:0810.4535,
Definition 3.15.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory, Definition 1.6
(recall); Ando, Blumberg, Gepner, Hopkins, Rezk, Units of ring spectra and Thom spectra,
arXiv:0810.4535, Definition 3.15; Warner, Topics in Topology and Homotopy Theory, arXiv:2007.02467.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory, Definition 1.6
(Σ-cofibrant); Ando, Blumberg, Gepner, Hopkins, Rezk, Units of ring spectra and Thom spectra,
arXiv:0810.4535, Definition 3.15.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, p. 238.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory, Definition 1.6
(tame).
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §X.4.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory, Definition
1.6; Ando, Blumberg, Gepner, Hopkins, Rezk, Units of ring spectra and Thom spectra, arXiv:0810.4535,
Definition 3.15.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Definition X.4.1(i).
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory, Definition
1.6(i); Warner, Topics in Topology and Homotopy Theory, arXiv:2007.02467.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Definition X.4.1.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory, Definition
1.6, last sentence; Ando, Blumberg, Gepner, Hopkins, Rezk, Units of ring spectra and Thom spectra,
arXiv:0810.4535, Definition 3.15; Warner, Topics in Topology and Homotopy Theory, arXiv:2007.02467.
Catalogue: ht-def-cofibrant-spectrum. -/
def Spectrum.IsSigmaCofibrant (Z : Spectrum.{u, v} A) : Prop :=
  ∃ (D : Prespectrum.{u, v} A) (η : D ⟶ Z.obj), D.IsSigmaCofibrant ∧
    ∀ (Y : Spectrum.{u, v} A) (g : D ⟶ Y.obj), ∃! f : Z ⟶ Y, η ≫ f.hom = g

/-- The spectrum `Z` is *tame*: it is homotopy equivalent to a `Σ`-cofibrant spectrum.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, Units of ring spectra and Thom spectra, Definition 5.15.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Definition 2.4.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory, Definition
1.6; Ando, Blumberg, Gepner, Hopkins, Rezk, Units of ring spectra and Thom spectra, arXiv:0810.4535,
Definition 3.15.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory, Definition 1.6
(recall); Ando, Blumberg, Gepner, Hopkins, Rezk, Units of ring spectra and Thom spectra,
arXiv:0810.4535, Definition 3.15; Warner, Topics in Topology and Homotopy Theory, arXiv:2007.02467.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory, Definition 1.6
(Σ-cofibrant); Ando, Blumberg, Gepner, Hopkins, Rezk, Units of ring spectra and Thom spectra,
arXiv:0810.4535, Definition 3.15.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, p. 238.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory, Definition 1.6
(tame).
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §X.4.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory, Definition
1.6; Ando, Blumberg, Gepner, Hopkins, Rezk, Units of ring spectra and Thom spectra, arXiv:0810.4535,
Definition 3.15.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Definition X.4.1(i).
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory, Definition
1.6(i); Warner, Topics in Topology and Homotopy Theory, arXiv:2007.02467.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Definition X.4.1.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory, Definition
1.6, last sentence; Ando, Blumberg, Gepner, Hopkins, Rezk, Units of ring spectra and Thom spectra,
arXiv:0810.4535, Definition 3.15; Warner, Topics in Topology and Homotopy Theory, arXiv:2007.02467.
Catalogue: ht-def-cofibrant-spectrum. -/
def Spectrum.IsTame (Z : Spectrum.{u, v} A) : Prop :=
  ∃ (Z' : Spectrum.{u, v} A) (f : Z ⟶ Z') (g : Z' ⟶ Z), Z'.IsSigmaCofibrant ∧
    Spectrum.homotopic A (f ≫ g) (𝟙 Z) ∧ Spectrum.homotopic A (g ≫ f) (𝟙 Z')

variable (U' U) in
/-- An object of `S(U'; U)`: spectra `E_V` over `U'` (`V ⊆ U` finite-dimensional) with
isomorphisms `ρ_{V,W} : Σ^{W-V} E_W → E_V` (`V ⊆ W`, `W - V` in `U`), `ρ_{V,V} = id`, transitive.
`S(U'; U)` is written `SpectrumFamily U U'`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §2.
See more: Rezk, Notes on the Hopkins–Miller theorem, Sections 8-10.
Catalogue: ht-def-the-category-s-u-u-of-u-indexed-families-of-spectra. -/
structure SpectrumFamily where
  /-- The spectrum `E_V` over `U'`. -/
  spectrum : IndexingSet.univ (U := U) → Spectrum.{u', v} (IndexingSet.univ (U := U'))
  /-- `ρ_{V,W}`, as a map `(E_W ∧ S^{W-V})_pre → E_V`. -/
  rho : ∀ V W : IndexingSet.univ (U := U), V.1 ≤ W.1 →
    SpacePairingHom (spectrum W).obj (∞ : OnePoint ↥(W.1 ⊓ V.1ᗮ)) (spectrum V).obj
  /-- `ρ_{V,W}` is an isomorphism `E_W ∧ S^{W-V} ≅ E_V`. -/
  rho_universal : ∀ V W h (Y : Spectrum.{u', v} (IndexingSet.univ (U := U')))
    (g : SpacePairingHom (spectrum W).obj (∞ : OnePoint ↥(W.1 ⊓ V.1ᗮ)) Y.obj),
    ∃! f : spectrum V ⟶ Y, ∀ Z, (f.hom.map Z).comp ((rho V W h).map Z) = g.map Z
  /-- `ρ_{V,V}(e, 0) = e`. -/
  rho_self : ∀ V Z e, (rho V V le_rfl).map Z (e, OnePoint.some 0) = e
  /-- Transitivity: `ρ_{V₁,V₂}(ρ_{V₂,V₃}(e, b), a) = ρ_{V₁,V₃}(e, a + b)`. -/
  rho_trans : ∀ (V₁ V₂ V₃ : IndexingSet.univ (U := U)) (h₁₂ : V₁.1 ≤ V₂.1) (h₂₃ : V₂.1 ≤ V₃.1)
    Z e    (a : ↥(V₂.1 ⊓ V₁.1ᗮ)) (b : ↥(V₃.1 ⊓ V₂.1ᗮ)),
    (rho V₁ V₂ h₁₂).map Z ((rho V₂ V₃ h₂₃).map Z (e, OnePoint.some b), OnePoint.some a) =
      (rho V₁ V₃ (h₁₂.trans h₂₃)).map Z (e, OnePoint.some ⟨a + b,
        add_mem (h₂₃ a.2.1) b.2.1, add_mem a.2.2 (Submodule.orthogonal_le h₁₂ b.2.2)⟩)

namespace SpectrumFamily

/-- A map `E → E'` in `S(U'; U)`: maps `E_V → E'_V` commuting with the `ρ_{V,W}`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §2.
See more: Rezk, Notes on the Hopkins–Miller theorem, Sections 8-10.
Catalogue: ht-def-the-category-s-u-u-of-u-indexed-families-of-spectra. -/
@[ext]
structure Hom (E E' : SpectrumFamily.{u, u', v} U U') where
  /-- The map `E_V → E'_V`. -/
  app : ∀ V, E.spectrum V ⟶ E'.spectrum V
  /-- `app_V ∘ ρ_{V,W} = ρ'_{V,W} ∘ (app_W ∧ 1)`. -/
  app_rho : ∀ V W h Z p, (app V).hom.map Z ((E.rho V W h).map Z p) =
    (E'.rho V W h).map Z ((app W).hom.map Z p.1, p.2)

/-- The category `S(U'; U)`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §2.
See more: Rezk, Notes on the Hopkins–Miller theorem, Sections 8-10.
Catalogue: ht-def-the-category-s-u-u-of-u-indexed-families-of-spectra. -/
instance : Category (SpectrumFamily.{u, u', v} U U') where
  Hom := Hom
  id _ := ⟨fun _ => 𝟙 _, fun _ _ _ _ _ => rfl⟩
  comp f g := ⟨fun V => f.app V ≫ g.app V, fun V W h Z p =>
    (congrArg ((g.app V).hom.map Z) (f.app_rho V W h Z p)).trans (g.app_rho V W h Z _)⟩
  id_comp _ := Hom.ext (funext fun _ => Category.id_comp _)
  comp_id _ := Hom.ext (funext fun _ => Category.comp_id _)
  assoc _ _ _ := Hom.ext (funext fun _ => Category.assoc _ _ _)

/-- The object `E_f(X)` of `S(U'; U)` of a linear isometry `f : U → U'` and a based space
`(X, x₀)` (`SpectrumFamily U U'` is `S(U'; U)`): an object with `E_f(X)_V = Σ^∞_{fV} X`
(units `η_V`) and `ρ_{V,W}` the composite canonical isomorphism,
`ρ_{V,W}(η_W(p, x), a) = η_V(p + f a, x)`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Example 2.2.
See more: Rezk, Notes on the Hopkins–Miller theorem, Section 10.1.
Catalogue: ht-con-the-s-u-u-object-associated-to-a-linear-isometry-and-a-space. -/
structure OfIsometry (f : U →ₗᵢ[ℝ] U') {X : Type v} [TopologicalSpace X] (x₀ : X) extends
    SpectrumFamily.{u, u', v} U U' where
  /-- The unit `η_V : (Σ^∞_{fV} X)_pre → E_V`. -/
  unit : ∀ V, ShiftDesuspensionHom (mapIsometry f V) x₀ (spectrum V).obj
  /-- `η_V` exhibits `E_V` as `Σ^∞_{fV} X`. -/
  unit_universal : ∀ V (Y : Spectrum.{u', v} (IndexingSet.univ (U := U')))
    (g : ShiftDesuspensionHom (mapIsometry f V) x₀ Y.obj),
    ∃! φ : spectrum V ⟶ Y, ∀ Z h, (φ.hom.map Z).comp ((unit V).map Z h) = g.map Z h
  /-- `ρ_{V,W}(η_W(p, x), a) = η_V(q, x)` whenever `q = p + f a`. -/
  rho_unit : ∀ V W (hVW : V.1 ≤ W.1) Z (hWZ : (mapIsometry f W).1 ≤ Z.1)
    (p : ↥(Z.1 ⊓ (mapIsometry f W).1ᗮ)) (a : ↥(W.1 ⊓ V.1ᗮ)) (q : ↥(Z.1 ⊓ (mapIsometry f V).1ᗮ)) x,
    (q : U') = p + f a → (rho V W hVW).map Z ((unit W).map Z hWZ (OnePoint.some p, x),
      OnePoint.some a) = (unit V).map Z ((Submodule.map_mono hVW).trans hWZ) (OnePoint.some q, x)

/-- The object `E(X)` of `S(U; U)` of a based space `(X, x₀)`: `E(X)_V = Σ^∞_V X` (units `η_V`),
`ρ_{V,W}` the canonical isomorphism `Σ^{W-V} Σ^∞_W X ≅ Σ^∞_V X`, `ρ(η_W(p, x), a) = η_V(p + a, x)`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Example 2.1.
See more: Rezk, Notes on the Hopkins–Miller theorem, Section 8.
Catalogue: ht-con-the-s-u-u-object-associated-to-a-space. -/
structure OfSpace {X : Type v} [TopologicalSpace X] (x₀ : X) extends
    SpectrumFamily.{u, u, v} U U where
  /-- The unit `η_V : (Σ^∞_V X)_pre → E_V`. -/
  unit : ∀ V, ShiftDesuspensionHom V x₀ (spectrum V).obj
  /-- `η_V` exhibits `E_V` as `Σ^∞_V X`. -/
  unit_universal : ∀ V (Y : Spectrum.{u, v} (IndexingSet.univ (U := U)))
    (g : ShiftDesuspensionHom V x₀ Y.obj),
    ∃! φ : spectrum V ⟶ Y, ∀ Z h, (φ.hom.map Z).comp ((unit V).map Z h) = g.map Z h
  /-- `ρ_{V,W}(η_W(p, x), a) = η_V(q, x)` whenever `q = p + a`. -/
  rho_unit : ∀ (V W : IndexingSet.univ (U := U)) (hVW : V.1 ≤ W.1) (Z : IndexingSet.univ (U := U))
    (hWZ : W.1 ≤ Z.1) (p : ↥(Z.1 ⊓ W.1ᗮ))
    (a : ↥(W.1 ⊓ V.1ᗮ)) (q : ↥(Z.1 ⊓ V.1ᗮ)) (x : X), (q : U) = p + a →
    (rho V W hVW).map Z ((unit W).map Z hWZ (OnePoint.some p, x), OnePoint.some a) =
      (unit V).map Z (hVW.trans hWZ) (OnePoint.some q, x)

/-- The prespectrum of the maps from `E ∈ S(U'; U)` to a spectrum `E'` over `U'`: its `V`-th space is
`S_{U'}(E_V, E')`, and its structure maps are `i_{V,W}(g, a) = g ∘ ρ_{V,W}(-, a)`. -/
def functionPrespectrum (E : SpectrumFamily.{u, u', v} U U')
    (E' : Spectrum.{u', v} (IndexingSet.univ (U := U'))) :
    Prespectrum.{u, max u' v} (IndexingSet.univ (U := U)) where
  space V := E.spectrum V ⟶ E'
  base V := ObjectProperty.homMk (Prespectrum.constHom _ _)
  structureMap V W h :=
    { toFun := fun p => ObjectProperty.homMk ⟨fun Z => ⟨fun e => p.1.hom.map Z
          ((E.rho V W h).map Z (e, p.2)), (p.1.hom.map Z).continuous.comp
          (((E.rho V W h).map Z).continuous.comp (continuous_id.prodMk continuous_const))⟩,
        fun Z => by simp only [ContinuousMap.coe_mk, SpacePairingHom.map_base_left,
          Prespectrum.Hom.map_base],
        fun Z Z' hZ q => by simp only [ContinuousMap.coe_mk, SpacePairingHom.map_structureMap,
          Prespectrum.Hom.map_structureMap]⟩
      continuous_toFun := by
        refine continuous_induced_rng.2 (continuous_induced_rng.2 (continuous_pi fun Z => ?_))
        have : FiniteDimensional ℝ W.1 := W.2
        refine ContinuousMap.continuous_compactOpen.2 fun K hK O hO =>
          isOpen_iff_forall_mem_open.2 ?_
        rintro ⟨g, a⟩ hga
        obtain ⟨s, t, -, ht, hKs, hat, hst⟩ := generalized_tube_lemma hK isCompact_singleton
          (hO.preimage ((g.hom.map Z).continuous.comp ((E.rho V W h).map Z).continuous))
          (by rintro ⟨e, _⟩ ⟨he, rfl⟩; exact hga he)
        obtain ⟨N, hN, hNt, hNc⟩ := local_compact_nhds (ht.mem_nhds (hat rfl))
        refine ⟨{g' : E.spectrum V ⟶ E' | Set.MapsTo (g'.hom.map Z)
          ((E.rho V W h).map Z '' K ×ˢ N) O} ×ˢ interior N, ?_, ?_, ?_⟩
        · rintro ⟨g', a'⟩ ⟨hg', ha'⟩ e he
          exact hg' ⟨(e, a'), ⟨he, interior_subset ha'⟩, rfl⟩
        · have h₁ : Continuous fun g' : E.spectrum V ⟶ E' => g'.hom := continuous_induced_dom
          have h₂ : Continuous fun g' : (E.spectrum V).obj ⟶ E'.obj => fun Z => g'.map Z :=
            continuous_induced_dom
          exact ((ContinuousMap.isOpen_setOfPred_mapsTo ((hK.prod hNc).image
            ((E.rho V W h).map Z).continuous) hO).preimage ((continuous_apply Z).comp
            (h₂.comp h₁))).prod isOpen_interior
        · exact ⟨fun _ ⟨q, hq, hqe⟩ => hqe ▸ hst ⟨hKs hq.1, hNt hq.2⟩,
            mem_interior_iff_mem_nhds.2 hN⟩ }
  structureMap_base V W h a := ObjectProperty.hom_ext _ (Prespectrum.Hom.ext (funext fun Z =>
    ContinuousMap.ext fun _ => rfl))
  structureMap_infty V W h g := ObjectProperty.hom_ext _ (Prespectrum.Hom.ext (funext fun Z =>
    ContinuousMap.ext fun e => (congrArg (g.hom.map Z) (SpacePairingHom.map_base_right _ _ _)).trans
      (g.hom.map_base Z)))
  structureMap_self V g := ObjectProperty.hom_ext _ (Prespectrum.Hom.ext (funext fun Z =>
    ContinuousMap.ext fun e => (congrArg (g.hom.map Z) (E.rho_self V Z e)).trans rfl))
  structureMap_trans V₁ V₂ V₃ h₁₂ h₂₃ g a b := ObjectProperty.hom_ext _ (Prespectrum.Hom.ext
    (funext fun Z => ContinuousMap.ext fun e =>
      (congrArg (g.hom.map Z) (E.rho_trans V₁ V₂ V₃ h₁₂ h₂₃ Z e a b)).trans rfl))

/-- The *function spectrum* `F(E, E')` over `U` of `E ∈ S(U'; U)` and a spectrum `E'` over `U'`, with
`F(E, E')_V = S_{U'}(E_V, E')` and the structure maps `S_{U'}(E_V, E') ≅ S_{U'}(Σ^{W-V} E_W, E') ≅
Ω^{W-V} S_{U'}(E_W, E')`: the spectrification of the prespectrum of these spaces and maps.
Convention: in the standard treatment all spaces are compactly generated, and this prespectrum is a spectrum. Ours are arbitrary, with the compact-open topology on spaces of maps, for which the second map need not be onto. So the prespectrum is made a spectrum by the functor `L`, which changes nothing where it is one.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Definition 3.2.
See more: Rezk, Notes on the Hopkins–Miller theorem, Sections 9.3 and 10.1.
Catalogue: ht-def-function-spectrum-f-e-e-for-an-s-u-u-object-e. -/
noncomputable def function {U' : Type u} [NormedAddCommGroup U'] [InnerProductSpace ℝ U']
    (E : SpectrumFamily.{u, u, u} U U') (E' : Spectrum.{u, u} (IndexingSet.univ (U := U'))) :
    Spectrum.{u, u} (IndexingSet.univ (U := U)) :=
  (spectrificationFunctor _).obj (E.functionPrespectrum E')

end SpectrumFamily

end CoordinateFree
