import Canon.AlgebraicTopology.Spectrum.ChangeOfUniverse.Untwisting

/-!
# Universes and equivariant spectra

`G`-universes, `G`-prespectra and `G`-spectra indexed on them, and the equivariant twisted
half-smash product and function spectrum.

The sources take `G` to be a compact Lie group throughout. Here `G` is any group with a topology:
the definitions make sense there, and results of the sources that use compactness, such as the
existence of a complete universe, are not available for every such `G`.
-/

universe w u u' v

open CategoryTheory OnePoint Topology

noncomputable section

namespace CoordinateFree

variable (G : Type w) [Group G] [TopologicalSpace G]
  (U : Type u) [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {U' : Type u'} [NormedAddCommGroup U'] [InnerProductSpace ℝ U']

/-- A *`G`-universe*: a countably infinite-dimensional inner-product space `U` with a continuous
action of `G` by linear isometries, the union of its finite-dimensional sub-representations,
containing a trivial representation and each finite-dimensional sub-representation infinitely
often (an equivariant copy orthogonal to any given finite-dimensional subspace). The group `G`
is any group with a topology, not only a compact Lie group as in the sources.
See more: Lewis–May–Steinberger, Equivariant stable homotopy theory, §II.1, unnumbered (prose).
See more: Gepner–Meier, On equivariant topological modular forms, p. 45, prose.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Ch. II, Definition 1.1; Schwede,
Global homotopy theory, arXiv:1802.09382, Definition 1.1.12; Nikolaus–Scholze, On topological cyclic
homology, arXiv:1707.01799, Definition II.2.9.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition II.1.1.
See more: Schwede, Global homotopy theory, Definition 1.1.12.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, p. 241.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Ch. II, Definition 1.1
(complete).
See more: Greenlees–May, Equivariant stable homotopy theory, §2, unnumbered (complete universe).
See more: Greenlees–May, Equivariant stable homotopy theory, §2, unnumbered (G-universe).
See more: Nikolaus–Scholze, On topological cyclic homology, Definition II.2.9.
See more: Schwede, Global homotopy theory, Definition 1.1.12 (G-universe).
Catalogue: ht-def-g-universe. -/
structure GUniverse where
  /-- The action `g ↦ (u ↦ g u)`. -/
  act : G →* (U ≃ₗᵢ[ℝ] U)
  /-- `g ↦ g u` is continuous. -/
  continuous_act : ∀ u, Continuous fun g => act g u
  /-- `U` has countably infinite dimension. -/
  isUniverse : IsUniverse U
  /-- Every finite-dimensional subspace lies in a finite-dimensional invariant one. -/
  exists_invariant_le : ∀ W : Submodule ℝ U, FiniteDimensional ℝ W →
    ∃ V : Submodule ℝ U, FiniteDimensional ℝ V ∧ (∀ g, ∀ v ∈ V, act g v ∈ V) ∧ W ≤ V
  /-- `U` contains a trivial representation. -/
  exists_fixed : ∃ u : U, u ≠ 0 ∧ ∀ g, act g u = u
  /-- A finite-dimensional sub-representation `V` has an equivariant copy `⊥ W`. -/
  exists_copy : ∀ V W : Submodule ℝ U, FiniteDimensional ℝ V → FiniteDimensional ℝ W →
    (∀ g, ∀ v ∈ V, act g v ∈ V) → ∃ f : V →ₗᵢ[ℝ] U,
      (∀ g (v v' : V), (v' : U) = act g v → f v' = act g (f v)) ∧ ∀ v, f v ∈ Wᗮ

variable {G U}

namespace GUniverse

variable (𝒰 : GUniverse G U) (𝒰' : GUniverse G U')

/-- A `G`-universe is *trivial* when every element of `G` fixes every vector: `g u = u`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, p. 241.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Ch. II, Definition 1.1 (universe,
complete, trivial); Definition 1.2 (G-prespectrum).
See more: Greenlees–May, Equivariant stable homotopy theory, §2, unnumbered.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, §II.3, unnumbered (p. 96).
Catalogue: ht-def-trivial-g-universe. -/
def IsTrivial : Prop := ∀ g u, 𝒰.act g u = u

/-- A `G`-universe is *complete* if every finite-dimensional orthogonal representation `V` of `G`
(equivalently, every irreducible one) embeds in it by an equivariant linear isometry.
See more: Lewis–May–Steinberger, Equivariant stable homotopy theory, §II.1, unnumbered (prose).
See more: Gepner–Meier, On equivariant topological modular forms, p. 45, prose.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, p. 241.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Ch. II, Definition 1.1 (universe,
complete, trivial); Definition 1.2 (G-prespectrum).
See more: Schwede, Global homotopy theory, Definition 1.1.12.
See more: Greenlees–May, Equivariant stable homotopy theory, §2, unnumbered.
Catalogue: ht-def-g-universe. -/
def IsComplete : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (ρ : G →* (V ≃ₗᵢ[ℝ] V)), (∀ v, Continuous fun g => ρ g v) →
    ∃ f : V →ₗᵢ[ℝ] U, ∀ g v, f (ρ g v) = 𝒰.act g (f v)

/-- The *indexing spaces* of `U`, the finite-dimensional `G`-invariant subspaces.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition II.1.1.
See more: Greenlees–May, Equivariant stable homotopy theory, §2, unnumbered.
Catalogue: ht-def-indexing-space-in-a-g-universe. -/
def indexingSet : IndexingSet U where
  carrier := {V | FiniteDimensional ℝ V ∧ ∀ g, ∀ v ∈ V, 𝒰.act g v ∈ V}
  finiteDimensional_of_mem _ h := h.1
  exists_le W hW := let ⟨V, h₁, h₂, h₃⟩ := 𝒰.exists_invariant_le W hW; ⟨V, ⟨h₁, h₂⟩, h₃⟩

/-- The *conjugation action* on `J(U, U')`: `(g f)(u) = g f(g⁻¹ u)`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, p. 242.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Ch. II, Definition 4.1 (linear
isometries); Ch. II §1 and Definition 1.2 (arrows).
Catalogue: ht-def-conjugation-g-action-on-the-space-of-linear-isometries-u-u. -/
def conj (g : G) (f : LinearIsometrySpace U U') : LinearIsometrySpace U U' :=
  ⟨(𝒰'.act g).toLinearIsometry.comp (f.toLinearIsometry.comp (𝒰.act g⁻¹).toLinearIsometry)⟩

/-- `J(U, U')` as a `G`-set under conjugation.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, p. 242.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Ch. II, Definition 4.1 (linear
isometries); Ch. II §1 and Definition 1.2 (arrows).
Catalogue: ht-def-conjugation-g-action-on-the-space-of-linear-isometries-u-u. -/
@[instance_reducible]
def conjMulAction : MulAction G (LinearIsometrySpace U U') where
  smul := 𝒰.conj 𝒰'
  one_smul f := congrArg LinearIsometrySpace.mk (LinearIsometry.ext fun u => by
    simp only [map_one, inv_one, LinearIsometry.coe_comp,
      LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.coe_one, CompTriple.comp_eq,
      Function.comp_apply, id_eq])
  mul_smul g h f := show 𝒰.conj 𝒰' (g * h) f = 𝒰.conj 𝒰' g (𝒰.conj 𝒰' h f) from
    congrArg LinearIsometrySpace.mk (LinearIsometry.ext fun u => by
      simp only [conj, map_mul, mul_inv_rev, map_inv, LinearIsometry.coe_comp,
        LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.coe_mul,
        LinearIsometryEquiv.coe_inv, Function.comp_apply])

end GUniverse

variable (𝒰 : GUniverse G U) (𝒰' : GUniverse G U')

/-- A *`G`-prespectrum* on `U`: a prespectrum on the indexing spaces whose spaces are based
`G`-spaces and whose structure maps `E_V ∧ S^{W-V} → E_W` are `G`-maps (diagonal action). As for
universes, `G` is any group with a topology; the sources assume it compact Lie.
See more: Greenlees–May, Equivariant stable homotopy theory, §2, unnumbered, prose.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, p. 241.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Ch. II, Definition 1.1 (universe,
complete, trivial); Definition 1.2 (G-prespectrum).
See more: Lewis–May–Steinberger, Equivariant stable homotopy theory, §II.2 (after Definition 2.1).
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition II.1.2.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Remark II.2.6, p. 63.
Catalogue: ht-def-g-spectrum-indexed-on-a-universe. -/
structure GPrespectrum extends Prespectrum.{u, v} 𝒰.indexingSet where
  /-- The action `G × E_V → E_V`. -/
  act : ∀ V, G → space V → space V
  continuous_act : ∀ V, Continuous fun p : G × space V => act V p.1 p.2
  act_one : ∀ V x, act V 1 x = x
  act_mul : ∀ V g h x, act V (g * h) x = act V g (act V h x)
  act_base : ∀ V g, act V g (base V) = base V
  /-- `σ(g x, g a) = g σ(x, a)`. -/
  structureMap_act : ∀ (V W : 𝒰.indexingSet) h g x (a b : ↥(W.1 ⊓ V.1ᗮ)), (b : U) = 𝒰.act g a →
    structureMap V W h (act V g x, .some b) = act W g (structureMap V W h (x, .some a))

namespace GPrespectrum

variable {𝒰 𝒰'}

/-- A map of `G`-prespectra: a map of prespectra by based `G`-maps.
See more: Greenlees–May, Equivariant stable homotopy theory, §2, unnumbered, prose.
Catalogue: ht-def-g-spectrum-indexed-on-a-universe. -/
@[ext]
structure Hom (X Y : GPrespectrum.{w, u, v} 𝒰) where
  /-- The underlying map of prespectra. -/
  toHom : X.toPrespectrum ⟶ Y.toPrespectrum
  map_act : ∀ V g x, toHom.map V (X.act V g x) = Y.act V g (toHom.map V x)

/-- The category `GP_U` of `G`-prespectra.
See more: Greenlees–May, Equivariant stable homotopy theory, §2, unnumbered, prose.
Catalogue: ht-def-g-spectrum-indexed-on-a-universe. -/
instance : Category (GPrespectrum.{w, u, v} 𝒰) where
  Hom := Hom
  id X := ⟨𝟙 X.toPrespectrum, fun _ _ _ => rfl⟩
  comp f g := ⟨f.toHom ≫ g.toHom, fun V k x =>
    (congrArg (g.toHom.map V) (f.map_act V k x)).trans (g.map_act V k _)⟩

/-- A `G`-prespectrum is a *`G`-spectrum* when the underlying prespectrum is a spectrum, that
is, every adjoint structure map is a homeomorphism; it is then equivariant.
See more: Greenlees–May, Equivariant stable homotopy theory, §2, unnumbered, prose.
Catalogue: ht-def-g-spectrum-indexed-on-a-universe. -/
def IsSpectrum : ObjectProperty (GPrespectrum.{w, u, v} 𝒰) := fun X =>
  Prespectrum.IsSpectrum X.toPrespectrum

/-- The conjugate `g f g⁻¹` of a nonequivariant map `f : X → Y` of `G`-prespectra.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, p. 242.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Ch. II, Definition 4.1 (linear
isometries); Ch. II §1 and Definition 1.2 (arrows).
Catalogue: ht-def-equivariant-twisted-function-spectrum-mapping-space. -/
def conjHom (X Y : GPrespectrum.{w, u', v} 𝒰') (g : G) (f : X.toPrespectrum ⟶ Y.toPrespectrum) :
    X.toPrespectrum ⟶ Y.toPrespectrum where
  map V := ⟨fun x => Y.act V g (f.map V (X.act V g⁻¹ x)), (Y.continuous_act V).comp
    (continuous_const.prodMk ((f.map V).continuous.comp
      ((X.continuous_act V).comp (continuous_const.prodMk continuous_id))))⟩
  map_base V := show Y.act V g (f.map V _) = _ by rw [X.act_base, f.map_base, Y.act_base]
  map_structureMap V W h p := by
    obtain ⟨x, a⟩ := p
    show Y.act W g (f.map W (X.act W g⁻¹ _)) = Y.structureMap V W h (Y.act V g _, a)
    induction a using OnePoint.rec with
    | infty => rw [X.structureMap_infty, X.act_base, f.map_base, Y.act_base, Y.structureMap_infty]
    | coe a =>
      have hb : 𝒰'.act g⁻¹ a ∈ W.1 ⊓ V.1ᗮ := ⟨W.2.2 _ _ a.2.1,
        (Submodule.mem_orthogonal V.1 _).2 fun v hv => by
          have e : v = 𝒰'.act g⁻¹ (𝒰'.act g v) := by
            simp only [map_inv, LinearIsometryEquiv.coe_inv, LinearIsometryEquiv.symm_apply_apply]
          rw [e, LinearIsometryEquiv.inner_map_map]
          exact Submodule.inner_right_of_mem_orthogonal (V.2.2 g v hv) a.2.2⟩
      rw [← X.structureMap_act V W h g⁻¹ x a ⟨_, hb⟩ rfl, f.map_structureMap]
      exact (Y.structureMap_act V W h g _ ⟨_, hb⟩ a (by simp only [map_inv,
        LinearIsometryEquiv.coe_inv, LinearIsometryEquiv.apply_symm_apply])).symm

/-- The conjugation action of `G` on the space of nonequivariant maps `X → Y`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, p. 242.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Ch. II, Definition 4.1 (linear
isometries); Ch. II §1 and Definition 1.2 (arrows).
Catalogue: ht-def-equivariant-twisted-function-spectrum-mapping-space. -/
@[instance_reducible]
def conjMulAction (X Y : GPrespectrum.{w, u', v} 𝒰') :
    MulAction G (X.toPrespectrum ⟶ Y.toPrespectrum) where
  smul := conjHom X Y
  one_smul f := show conjHom X Y 1 f = f from Prespectrum.Hom.ext (funext fun V =>
    ContinuousMap.ext fun x => by simp only [conjHom, inv_one, act_one, ContinuousMap.coe_mk])
  mul_smul g h f := show conjHom X Y (g * h) f = conjHom X Y g (conjHom X Y h f) from
    Prespectrum.Hom.ext (funext fun V =>
      ContinuousMap.ext fun x => by simp only [conjHom, mul_inv_rev, act_mul, ContinuousMap.coe_mk])

end GPrespectrum

/-- The category `GS_U` of `G`-spectra indexed on `U`, for any group `G` with a topology; the
sources assume `G` compact Lie.
See more: Greenlees–May, Equivariant stable homotopy theory, §2, unnumbered, prose.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, p. 241.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Ch. II, Definition 1.1 (universe,
complete, trivial); Definition 1.2 (G-prespectrum).
See more: Lewis–May–Steinberger, Equivariant stable homotopy theory, §II.2 (after Definition 2.1).
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition II.1.2.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Remark II.2.6, p. 63.
Catalogue: ht-def-g-spectrum-indexed-on-a-universe. -/
abbrev GSpectrum := (GPrespectrum.IsSpectrum (𝒰 := 𝒰)).FullSubcategory

variable (G U) in
/-- A *naive `G`-spectrum*: a `G`-spectrum indexed on a `G`-trivial universe (e.g. naive
`S¹`-spectra, `G = S¹`, `G` acting compatibly with all the structure).
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §IX.3.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Ch. II §1, after Definition 1.2.
Catalogue: ht-def-naive-equivariant-spectrum. -/
structure NaiveGSpectrum where
  /-- The universe. -/
  indexUniverse : GUniverse G U
  isTrivial : indexUniverse.IsTrivial
  /-- The `G`-spectrum. -/
  spectrum : GSpectrum.{w, u, v} indexUniverse

/-- An object of `G𝒮(U'; U)`: `G`-spectra `E_V` on `U'` (`V` an indexing space of `U`) with
`G`-isomorphisms `ρ : E_W ∧ S^{W-V} ≅ E_V`, unital and transitive.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, p. 242.
See more: May–Sigurdsson, Parametrized Homotopy Theory, arXiv:math/0411656, §14.2.
Catalogue: ht-con-equivariant-category-g-u-u. -/
structure GSpectrumFamily where
  /-- The `G`-spectrum `E_V`. -/
  spectrum : 𝒰.indexingSet → GSpectrum.{w, u', v} 𝒰'
  /-- `ρ_{V,W}`, as a map `(E_W ∧ S^{W-V})_pre → E_V`. -/
  rho : ∀ V W : 𝒰.indexingSet, V.1 ≤ W.1 → SpacePairingHom (spectrum W).obj.toPrespectrum
    (∞ : OnePoint ↥(W.1 ⊓ V.1ᗮ)) (spectrum V).obj.toPrespectrum
  rho_act : ∀ (V W : 𝒰.indexingSet) h Z g e (a b : ↥(W.1 ⊓ V.1ᗮ)), (b : U) = 𝒰.act g a →
    (rho V W h).map Z ((spectrum W).obj.act Z g e, .some b) =
      (spectrum V).obj.act Z g ((rho V W h).map Z (e, .some a))
  rho_universal : ∀ (V W : 𝒰.indexingSet) h (Y : Spectrum.{u', v} 𝒰'.indexingSet) (k : SpacePairingHom
    (spectrum W).obj.toPrespectrum (∞ : OnePoint ↥(W.1 ⊓ V.1ᗮ)) Y.obj),
    ∃! f : (spectrum V).obj.toPrespectrum ⟶ Y.obj, ∀ Z, (f.map Z).comp ((rho V W h).map Z) = k.map Z
  rho_self : ∀ V Z e, (rho V V le_rfl).map Z (e, .some 0) = e
  rho_trans : ∀ (V₁ V₂ V₃ : 𝒰.indexingSet) (h₁₂ : V₁.1 ≤ V₂.1) (h₂₃ : V₂.1 ≤ V₃.1) Z e
    (a : ↥(V₂.1 ⊓ V₁.1ᗮ)) (b : ↥(V₃.1 ⊓ V₂.1ᗮ)),
    (rho V₁ V₂ h₁₂).map Z ((rho V₂ V₃ h₂₃).map Z (e, .some b), .some a) =
      (rho V₁ V₃ (h₁₂.trans h₂₃)).map Z (e, .some ⟨a + b,
        add_mem (h₂₃ a.2.1) b.2.1, add_mem a.2.2 (Submodule.orthogonal_le h₁₂ b.2.2)⟩)

namespace GSpectrumFamily

variable {𝒰 𝒰'}

/-- A map of `G𝒮(U'; U)`: `G`-maps `E_V → E'_V` commuting with every `ρ_{V,W}`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, p. 242.
See more: May–Sigurdsson, Parametrized Homotopy Theory, arXiv:math/0411656, §14.2.
Catalogue: ht-con-equivariant-category-g-u-u. -/
@[ext]
structure Hom (ξ ξ' : GSpectrumFamily.{w, u, u', v} 𝒰 𝒰') where
  /-- The `G`-map `E_V → E'_V`. -/
  app : ∀ V, ξ.spectrum V ⟶ ξ'.spectrum V
  /-- `app_V ∘ ρ_{V,W} = ρ'_{V,W} ∘ (app_W ∧ 1)`. -/
  app_rho : ∀ V W h Z p, (app V).hom.toHom.map Z ((ξ.rho V W h).map Z p) =
    (ξ'.rho V W h).map Z ((app W).hom.toHom.map Z p.1, p.2)

/-- The category `G𝒮(U'; U)`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, p. 242.
See more: May–Sigurdsson, Parametrized Homotopy Theory, arXiv:math/0411656, §14.2.
Catalogue: ht-con-equivariant-category-g-u-u. -/
instance : Category (GSpectrumFamily.{w, u, u', v} 𝒰 𝒰') where
  Hom := Hom
  id _ := ⟨fun _ => 𝟙 _, by intros; rfl⟩
  comp f g := ⟨fun V => f.app V ≫ g.app V, by
    intros; exact (congrArg ((g.app _).hom.toHom.map _) (f.app_rho ..)).trans (g.app_rho ..)⟩
  id_comp _ := Hom.ext (funext fun _ => Category.id_comp _)
  comp_id _ := Hom.ext (funext fun _ => Category.comp_id _)
  assoc _ _ _ := Hom.ext (funext fun _ => Category.assoc _ _ _)

end GSpectrumFamily

variable {𝒰 𝒰'} in
/-- The space `F(ξ, E')(V) = S_{U'}(ξV, E')` of all nonequivariant maps, with `G` acting by
conjugation (`GPrespectrum.conjMulAction`).
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, p. 242.
See more: Lenz, G-global homotopy theory and algebraic K-theory, arXiv:2012.12676, 3.1.5.
Catalogue: ht-def-equivariant-twisted-function-spectrum-mapping-space. -/
abbrev GSpectrumFamily.mapSpace (ξ : GSpectrumFamily.{w, u, u', v} 𝒰 𝒰')
    (E' : GSpectrum.{w, u', v} 𝒰') (V : 𝒰.indexingSet) : Type _ :=
  (ξ.spectrum V).obj.toPrespectrum ⟶ E'.obj.toPrespectrum

variable {A : Type*} [TopologicalSpace A] [MulAction G A] (α : C(A, LinearIsometrySpace U U'))

/-- `α(t)V ⊆ U'` for `α : A → J(U, U')`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, p. 242.
See more: May–Sigurdsson, Parametrized Homotopy Theory, arXiv:math/0411656, §14.2.
Catalogue: ht-con-equivariant-twisted-half-smash-product. -/
abbrev twistImage (t : A) (V : Submodule ℝ U) : Submodule ℝ U' :=
  V.map (α t).toLinearIsometry.toLinearMap

/-- A `G`-map `α ⋉ X → Y` (`α` a `G`-map): based maps `k_t : X_V ∧ S^{W-α(t)V} → Y_W` for
`t ∈ A` and `α(t)V ⊆ W`, compatible with the structure maps of `X` and `Y`, with `k_{gt}(g x, g a) =
g k_t(x, a)`, and continuous on the Thom spaces `K^{W-α(V)} ∧ X_V` of compacta `K ⊆ A`.
See more: Lewis–May–Steinberger, Equivariant stable homotopy theory, Definition VI.2.13.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, p. 242.
See more: May–Sigurdsson, Parametrized Homotopy Theory, arXiv:math/0411656, §14.2.
See more: Lewis–May–Steinberger, Equivariant stable homotopy theory, §VI.1 (before Theorem 1.1).
See more: Greenlees–May, Equivariant stable homotopy theory, §2, unnumbered, prose.
Catalogue: ht-con-equivariant-twisted-half-smash-product. -/
structure GTwistedHom [ContinuousSMul G A] (X : GPrespectrum.{w, u, v} 𝒰)
    (Y : GPrespectrum.{w, u', v} 𝒰') where
  /-- `k_{t,V,W}`. -/
  map : ∀ (t : A) (V : 𝒰.indexingSet) (W : 𝒰'.indexingSet), twistImage α t V.1 ≤ W.1 →
    C(X.space V × OnePoint ↥(W.1 ⊓ (twistImage α t V.1)ᗮ), Y.space W)
  map_base : ∀ t V W h a, map t V W h (X.base V, a) = Y.base W
  map_infty : ∀ t V W h x, map t V W h (x, ∞) = Y.base W
  /-- `i_{W,W'}(k(x, a), b) = k(x, a + b)`. -/
  map_right : ∀ t (V : 𝒰.indexingSet) (W W' : 𝒰'.indexingSet) h (hW : W.1 ≤ W'.1) x
    (a : ↥(W.1 ⊓ (twistImage α t V.1)ᗮ)) (b : ↥(W'.1 ⊓ W.1ᗮ))
    (c : ↥(W'.1 ⊓ (twistImage α t V.1)ᗮ)), (c : U') = a + b →
    Y.structureMap W W' hW (map t V W h (x, .some a), .some b) =
      map t V W' (h.trans hW) (x, .some c)
  /-- `k_{V'}(i_{V,V'}(x, c), a) = k_V(x, α(t)c + a)`. -/
  map_left : ∀ t (V V' : 𝒰.indexingSet) (W : 𝒰'.indexingSet) (hV : V.1 ≤ V'.1) h' x
    (c : ↥(V'.1 ⊓ V.1ᗮ)) (a : ↥(W.1 ⊓ (twistImage α t V'.1)ᗮ))
    (b : ↥(W.1 ⊓ (twistImage α t V.1)ᗮ)), (b : U') = α t c + a →
    map t V' W h' (X.structureMap V V' hV (x, .some c), .some a) =
      map t V W ((Submodule.map_mono hV).trans h') (x, .some b)
  map_act : ∀ (g : G) t (V : 𝒰.indexingSet) (W : 𝒰'.indexingSet) h h' x
    (a : ↥(W.1 ⊓ (twistImage α t V.1)ᗮ)) (b : ↥(W.1 ⊓ (twistImage α (g • t) V.1)ᗮ)),
    (b : U') = 𝒰'.act g a →
    map (g • t) V W h' (X.act V g x, .some b) = Y.act W g (map t V W h (x, .some a))
  continuous_thom : ∀ K : Set A, IsCompact K → ∀ (V : 𝒰.indexingSet) (W : 𝒰'.indexingSet)
    (hK : ∀ t ∈ K, twistImage α t V.1 ≤ W.1),
    Continuous fun q : OnePoint {p : A × W.1 // p.1 ∈ K ∧ (p.2 : U') ∈ (twistImage α p.1 V.1)ᗮ}
      × X.space V => q.1.elim (Y.base W) fun p => map p.1.1 V W (hK _ p.2.1)
        (q.2, .some ⟨p.1.2, p.1.2.2, p.2.2⟩)

/-- The *equivariant twisted half-smash product* `α ⋉ E` of a `G`-map `α : A → J(U, U')`: a
`G`-spectrum on `U'` with a `G`-map `η : E → α ⋉ E` out of `E`, twisted by `α` (a `GTwistedHom`
from `E` to `α ⋉ E`), through which every such `G`-map from `E` to a `G`-spectrum factors
uniquely.
See more: Lewis–May–Steinberger, Equivariant stable homotopy theory, Definition VI.2.13.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, p. 242.
See more: May–Sigurdsson, Parametrized Homotopy Theory, arXiv:math/0411656, §14.2.
See more: Lewis–May–Steinberger, Equivariant stable homotopy theory, §VI.1 (before Theorem 1.1).
See more: Greenlees–May, Equivariant stable homotopy theory, §2, unnumbered, prose.
Catalogue: ht-con-equivariant-twisted-half-smash-product. -/
structure GTwistedHalfSmash [ContinuousSMul G A] (hα : ∀ g t, α (g • t) = 𝒰.conj 𝒰' g (α t))
    (E : GSpectrum.{w, u, v} 𝒰) where
  /-- The `G`-spectrum `α ⋉ E`. -/
  spectrum : GSpectrum.{w, u', v} 𝒰'
  unit : GTwistedHom 𝒰 𝒰' α E.obj spectrum.obj
  universal : ∀ (Y : GSpectrum.{w, u', v} 𝒰') (k : GTwistedHom 𝒰 𝒰' α E.obj Y.obj),
    ∃! φ : spectrum ⟶ Y, ∀ t V W h p, φ.hom.toHom.map W (unit.map t V W h p) = k.map t V W h p

/-- The *equivariant twisted function spectrum* `F[α, E')` of a `G`-map `α : A → J(U, U')`: a
`G`-spectrum on `U` with `ε : α ⋉ F[α, E') → E'` such that every `G`-map `k : α ⋉ X → E'` is
`ε ∘ (α ⋉ f)` for a unique `G`-map `f : X → F[α, E')`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, p. 242.
See more: May–Sigurdsson, Parametrized Homotopy Theory, arXiv:math/0411656, §14.2.
Catalogue: ht-con-equivariant-twisted-function-spectrum. -/
structure GTwistedFunction [ContinuousSMul G A] (hα : ∀ g t, α (g • t) = 𝒰.conj 𝒰' g (α t))
    (E' : GSpectrum.{w, u', v} 𝒰') where
  /-- The `G`-spectrum `F[α, E')`. -/
  spectrum : GSpectrum.{w, u, v} 𝒰
  counit : GTwistedHom 𝒰 𝒰' α spectrum.obj E'.obj
  universal : ∀ (X : GSpectrum.{w, u, v} 𝒰) (k : GTwistedHom 𝒰 𝒰' α X.obj E'.obj),
    ∃! f : X ⟶ spectrum, ∀ t V W h p,
      counit.map t V W h (f.hom.toHom.map V p.1, p.2) = k.map t V W h p

end CoordinateFree
