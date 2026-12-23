import Canon.AlgebraicTopology.Spectrum.IndexingSetEquivalence
import Canon.AlgebraicTopology.Spectrum.Spectrification
import Canon.Topology.Category.CompactlyGenerated.Equivariant
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.CategoryTheory.Products.Basic

/-!
# The external smash product of spectra

For spectra `X` over `U` and `Y` over `U'`, the smash products `X V ∧ Y W` form a prespectrum on
the indexing set of the subspaces `V × W` of `U × U'`. Its spectrification, extended to all finite
dimensional subspaces of `U × U'`, is the external smash product.

## Main definitions

* `CoordinateFree.IndexingSet.prod`: the indexing set of products.
* `CoordinateFree.Prespectrum.externalSmashFunctor`: the prespectrum `V × W ↦ X V ∧ Y W`.
* `CoordinateFree.externalSmashFunctor`: the external smash product of spectra.
-/

universe u

open CategoryTheory OnePoint Topology WithLp

noncomputable section

namespace CoordinateFree

variable {U U' : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [NormedAddCommGroup U']
  [InnerProductSpace ℝ U']

namespace IndexingSet

/-- The subspaces `V × W` of `U × U'`, with the orthogonal sum inner product, for `V` in `A` and
`W` in `A'`. -/
def prod (A : IndexingSet U) (A' : IndexingSet U') : IndexingSet (WithLp 2 (U × U')) where
  carrier := {P | ∃ V ∈ A.carrier, ∃ W ∈ A'.carrier,
    P = (V.prod W).comap (WithLp.linearEquiv 2 ℝ (U × U') : WithLp 2 (U × U') →ₗ[ℝ] U × U')}
  finiteDimensional_of_mem := by
    rintro _ ⟨V, hV, W, hW, rfl⟩
    have := A.finiteDimensional_of_mem V hV
    have := A'.finiteDimensional_of_mem W hW
    rw [Submodule.comap_equiv_eq_map_symm, LinearMap.prod_eq_sup_map]
    infer_instance
  exists_le P _ := by
    obtain ⟨V, hV, hPV⟩ := A.exists_le (P.map (fstₗ 2 ℝ U U')) inferInstance
    obtain ⟨W, hW, hPW⟩ := A'.exists_le (P.map (sndₗ 2 ℝ U U')) inferInstance
    exact ⟨_, ⟨V, hV, W, hW, rfl⟩, fun x hx => ⟨hPV ⟨x, hx, rfl⟩, hPW ⟨x, hx, rfl⟩⟩⟩

/-- The member `V × W` of the product indexing set. -/
def prodMk {A : IndexingSet U} {A' : IndexingSet U'} (V : A) (W : A') : A.prod A' :=
  ⟨_, V.1, V.2, W.1, W.2, rfl⟩

/-- The indexing set `{V × W}` of all products of finite dimensional subspaces. -/
abbrev rectangles (U U' : Type u) [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup U'] [InnerProductSpace ℝ U'] : IndexingSet (WithLp 2 (U × U')) :=
  (univ : IndexingSet U).prod (univ : IndexingSet U')

/-- The factor `V` of `V × W`. -/
def left (P : rectangles U U') : (univ : IndexingSet U) :=
  ⟨P.1.map (fstₗ 2 ℝ U U'), show FiniteDimensional ℝ _ from inferInstance⟩

/-- The factor `W` of `V × W`. -/
def right (P : rectangles U U') : (univ : IndexingSet U') :=
  ⟨P.1.map (sndₗ 2 ℝ U U'), show FiniteDimensional ℝ _ from inferInstance⟩

theorem left_mono {P P' : rectangles U U'} (h : P.1 ≤ P'.1) : (left P).1 ≤ (left P').1 :=
  Submodule.map_mono h

theorem right_mono {P P' : rectangles U U'} (h : P.1 ≤ P'.1) : (right P).1 ≤ (right P').1 :=
  Submodule.map_mono h

theorem mem_rectangle_iff (P : rectangles U U') (z : WithLp 2 (U × U')) :
    z ∈ P.1 ↔ z.fst ∈ (left P).1 ∧ z.snd ∈ (right P).1 := by
  refine ⟨fun hz => ⟨⟨z, hz, rfl⟩, ⟨z, hz, rfl⟩⟩, fun ⟨h₁, h₂⟩ => ?_⟩
  obtain ⟨P, V, hV, W, hW, rfl⟩ := P
  obtain ⟨x, hx, hx'⟩ := h₁
  obtain ⟨y, hy, hy'⟩ := h₂
  refine ⟨show z.fst ∈ V from ?_, show z.snd ∈ W from ?_⟩
  exacts [(show x.fst = z.fst from hx') ▸ hx.1, (show y.snd = z.snd from hy') ▸ hy.2]

theorem mem_orthogonal_rectangle_iff (P : rectangles U U') (z : WithLp 2 (U × U')) :
    z ∈ P.1ᗮ ↔ z.fst ∈ (left P).1ᗮ ∧ z.snd ∈ (right P).1ᗮ := by
  simp only [Submodule.mem_orthogonal]
  refine ⟨fun hz => ⟨fun v hv => ?_, fun w hw => ?_⟩, fun ⟨h₁, h₂⟩ p hp => ?_⟩
  · simpa using hz (toLp 2 (v, 0)) ((mem_rectangle_iff P _).2 ⟨hv, zero_mem _⟩)
  · simpa using hz (toLp 2 (0, w)) ((mem_rectangle_iff P _).2 ⟨zero_mem _, hw⟩)
  · obtain ⟨hp₁, hp₂⟩ := (mem_rectangle_iff P p).1 hp
    simp [h₁ _ hp₁, h₂ _ hp₂]

/-- The orthogonal complement of `V × W` in `V' × W'` is `(V' − V) × (W' − W)`. -/
def complementProd (P P' : rectangles U U') :
    (↥((left P').1 ⊓ (left P).1ᗮ) × ↥((right P').1 ⊓ (right P).1ᗮ)) ≃ₜ ↥(P'.1 ⊓ P.1ᗮ) where
  toFun z := ⟨toLp 2 (z.1.1, z.2.1), (mem_rectangle_iff P' _).2 ⟨z.1.2.1, z.2.2.1⟩,
    (mem_orthogonal_rectangle_iff P _).2 ⟨z.1.2.2, z.2.2.2⟩⟩
  invFun x := (⟨x.1.fst, ((mem_rectangle_iff P' _).1 x.2.1).1,
      ((mem_orthogonal_rectangle_iff P _).1 x.2.2).1⟩,
    ⟨x.1.snd, ((mem_rectangle_iff P' _).1 x.2.1).2,
      ((mem_orthogonal_rectangle_iff P _).1 x.2.2).2⟩)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

end IndexingSet

namespace Prespectrum

open IndexingSet TopCat

section CompactlyGeneratedSmash

variable {X Y K : Type u} {Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [TopologicalSpace K]

/-- The smash product of based spaces formed in compactly generated spaces. -/
abbrev Smash (x₀ : X) (y₀ : Y) : Type u :=
  (kSmash.{u} (X := TopCat.of X) (Y := TopCat.of Y) x₀ y₀).right.toTop

/-- The class of a pair. -/
abbrev smashMk (x₀ : X) (y₀ : Y) (x : X) (y : Y) : Smash x₀ y₀ :=
  kSmash.mk.{u} (X := TopCat.of X) (Y := TopCat.of Y) x₀ y₀ (x, y)

theorem smashMk_eq_base {x₀ : X} {y₀ : Y} {x : X} {y : Y} (h : x = x₀ ∨ y = y₀) :
    smashMk x₀ y₀ x y = smashMk x₀ y₀ x₀ y₀ :=
  Quotient.sound (Or.inr ⟨h, Or.inl rfl⟩)

theorem continuous_smashMk_comp (x₀ : X) (y₀ : Y) {S : Type u} [TopologicalSpace S]
    [CompactSpace S] [T2Space S] {f : S → X} {g : S → Y} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun s => smashMk x₀ y₀ (f s) (g s) := by
  refine (kSmash.mk.{u} (X := TopCat.of X) (Y := TopCat.of Y) x₀ y₀).continuous.comp
    (continuous_def.2 fun O hO => ?_)
  exact isOpen_sigma_iff.1 hO ⟨CompHaus.of S, ⟨fun s => (f s, g s), hf.prodMk hg⟩⟩

/-- A map out of the product of a smash product with a locally compact space is continuous when it
is continuous on compact Hausdorff spaces. -/
theorem continuous_smash_prod [LocallyCompactSpace K] (x₀ : X) (y₀ : Y)
    (F : Smash x₀ y₀ × K → Z)
    (h : ∀ (S : CompHaus.{u}) (f : C(S, X)) (g : C(S, Y)),
      Continuous fun p : S × K => F (smashMk x₀ y₀ (f p.1) (g p.1), p.2)) :
    Continuous F := by
  have hmk : IsQuotientMap (kSmash.mk.{u} (X := TopCat.of X) (Y := TopCat.of Y) x₀ y₀) :=
    isQuotientMap_quotient_mk'
  refine hmk.continuous_lift_prod_left ?_
  have hσ : @IsQuotientMap (Σ i : (S : CompHaus.{u}) × C(S, X × Y), i.1)
      (kProd.{u} (TopCat.of X) (TopCat.of Y)).toTop _ _ fun x => x.1.2 x.2 :=
    ⟨⟨rfl⟩, fun z => ⟨⟨⟨CompHaus.of PUnit, ContinuousMap.const _ z⟩, PUnit.unit⟩, rfl⟩⟩
  refine hσ.continuous_lift_prod_left ?_
  exact (continuous_sigma (f := fun p : Σ i : (S : CompHaus.{u}) × C(S, X × Y), i.1 × K =>
      F (smashMk x₀ y₀ (p.1.2 p.2.1).1 (p.1.2 p.2.1).2, p.2.2)) fun i => h i.1 ⟨fun s => (i.2 s).1, continuous_fst.comp i.2.continuous⟩
    ⟨fun s => (i.2 s).2, continuous_snd.comp i.2.continuous⟩).comp
      Homeomorph.sigmaProdDistrib.continuous

end CompactlyGeneratedSmash

variable (X : Prespectrum.{u, u} (univ : IndexingSet U))
  (Y : Prespectrum.{u, u} (univ : IndexingSet U'))

/-- The pair of sphere coordinates of a point of the sphere of `(V' × W') − (V × W)`. -/
def splitSphere (P P' : rectangles U U') (c : OnePoint ↥(P'.1 ⊓ P.1ᗮ)) :
    OnePoint ↥((left P').1 ⊓ (left P).1ᗮ) × OnePoint ↥((right P').1 ⊓ (right P).1ᗮ) :=
  c.elim (∞, ∞) fun z =>
    (((complementProd P P').symm z).1, ((complementProd P P').symm z).2)

/-- The structure map on representatives: the structure maps of `X` and of `Y`, smashed. -/
def smashPair (P P' : rectangles U U') (h : P.1 ≤ P'.1)
    (xy : X.space (left P) × Y.space (right P)) (c : OnePoint ↥(P'.1 ⊓ P.1ᗮ)) :
    Smash (X.base (left P')) (Y.base (right P')) :=
  smashMk _ _ (X.structureMap (left P) (left P') (left_mono h) (xy.1, (splitSphere P P' c).1))
    (Y.structureMap (right P) (right P') (right_mono h) (xy.2, (splitSphere P P' c).2))

theorem smashPair_join (P P' : rectangles U U') (h : P.1 ≤ P'.1)
    (xy : X.space (left P) × Y.space (right P))
    (a : OnePoint ↥((left P').1 ⊓ (left P).1ᗮ)) (b : OnePoint ↥((right P').1 ⊓ (right P).1ᗮ)) :
    smashPair X Y P P' h xy (join (complementProd P P') (a, b)) =
      smashMk _ _ (X.structureMap (left P) (left P') (left_mono h) (xy.1, a))
        (Y.structureMap (right P) (right P') (right_mono h) (xy.2, b)) := by
  induction a using OnePoint.rec with
  | infty =>
    rw [join_infty_left]
    exact (smashMk_eq_base (Or.inl (X.structureMap_infty _ _ _ _))).trans
      (smashMk_eq_base (Or.inl (X.structureMap_infty _ _ _ _))).symm
  | coe a =>
    induction b using OnePoint.rec with
    | infty =>
      rw [join_infty_right]
      exact (smashMk_eq_base (Or.inr (Y.structureMap_infty _ _ _ _))).trans
        (smashMk_eq_base (Or.inr (Y.structureMap_infty _ _ _ _))).symm
    | coe b => rfl

theorem smashPair_of_wedge (P P' : rectangles U U') (h : P.1 ≤ P'.1)
    {xy : X.space (left P) × Y.space (right P)}
    (hxy : xy.1 = X.base (left P) ∨ xy.2 = Y.base (right P)) (c : OnePoint ↥(P'.1 ⊓ P.1ᗮ)) :
    smashPair X Y P P' h xy c = smashMk _ _ (X.base (left P')) (Y.base (right P')) := by
  refine smashMk_eq_base ?_
  rcases hxy with hx | hy
  · exact Or.inl (by rw [hx, X.structureMap_base])
  · exact Or.inr (by rw [hy, Y.structureMap_base])

/-- The structure map of the smash product prespectrum. -/
def smashStructureMap (P P' : rectangles U U') (h : P.1 ≤ P'.1) :
    C(Smash (X.base (left P)) (Y.base (right P)) × OnePoint ↥(P'.1 ⊓ P.1ᗮ),
      Smash (X.base (left P')) (Y.base (right P'))) where
  toFun p := Quotient.lift (fun xy => smashPair X Y P P' h xy p.2) (fun z z' hz => by
    rcases hz with rfl | ⟨hz, hz'⟩
    · rfl
    · exact (smashPair_of_wedge X Y P P' h hz _).trans
        (smashPair_of_wedge X Y P P' h hz' _).symm) p.1
  continuous_toFun := continuous_smash_prod _ _ _ fun S f g => by
    refine ((isProperMap_id.prodMap
      (join (complementProd P P')).continuous.isProperMap).isClosedMap.isQuotientMap
        (continuous_id.prodMap (join (complementProd P P')).continuous)
        (Function.surjective_id.prodMap (join_surjective _))).continuous_iff.2 ?_
    refine (continuous_smashMk_comp _ _
      ((X.structureMap (left P) (left P') (left_mono h)).continuous.comp
        ((f.continuous.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd)))
      ((Y.structureMap (right P) (right P') (right_mono h)).continuous.comp
        ((g.continuous.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd)))).congr
      fun p => ?_
    exact (smashPair_join X Y P P' h (f p.1, g p.1) p.2.1 p.2.2).symm

/-- The prespectrum `(X ∧ Y)ᵖʳᵉ` on the subspaces `V × W` of `U × U'`: its space at `V × W` is
`X V ∧ Y W`, formed in compactly generated spaces, and the structure maps smash those of `X` and `Y`
along `(V' × W') − (V × W) = (V' − V) × (W' − W)`. -/
def smash : Prespectrum.{u, u} (rectangles U U') where
  space P := Smash (X.base (left P)) (Y.base (right P))
  base P := smashMk _ _ (X.base (left P)) (Y.base (right P))
  structureMap P P' h := smashStructureMap X Y P P' h
  structureMap_base P P' h c := smashPair_of_wedge X Y P P' h (by simp) c
  structureMap_infty P P' h q := by
    induction q using Quotient.inductionOn with
    | h xy => exact smashMk_eq_base (Or.inl (X.structureMap_infty _ _ _ _))
  structureMap_self P q := by
    induction q using Quotient.inductionOn with
    | h xy =>
      exact congrArg₂ (smashMk (X.base (left P)) (Y.base (right P))) (X.structureMap_self _ xy.1)
        (Y.structureMap_self _ xy.2)
  structureMap_trans P₁ P₂ P₃ h₁₂ h₂₃ q a b := by
    induction q using Quotient.inductionOn with
    | h xy =>
      exact congrArg₂ (smashMk (X.base (left P₃)) (Y.base (right P₃)))
        (X.structureMap_trans _ _ _ (left_mono h₁₂) (left_mono h₂₃) xy.1 _ _)
        (Y.structureMap_trans _ _ _ (right_mono h₁₂) (right_mono h₂₃) xy.2 _ _)

variable {X Y}

variable {X' : Prespectrum.{u, u} (univ : IndexingSet U)}
  {Y' : Prespectrum.{u, u} (univ : IndexingSet U')}

/-- The map induced on smash products by maps of prespectra. -/
def smashMapFun (f : X ⟶ X') (g : Y ⟶ Y') (P : rectangles U U') :
    Smash (X.base (left P)) (Y.base (right P)) → Smash (X'.base (left P)) (Y'.base (right P)) :=
  Quotient.map (Prod.map (f.map (left P)) (g.map (right P))) fun z z' hz => by
    rcases hz with rfl | ⟨hz, hz'⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨hz.imp (fun h => (congrArg (f.map (left P)) h).trans (f.map_base _))
        (fun h => (congrArg (g.map (right P)) h).trans (g.map_base _)),
        hz'.imp (fun h => (congrArg (f.map (left P)) h).trans (f.map_base _))
        (fun h => (congrArg (g.map (right P)) h).trans (g.map_base _))⟩

/-- The map of smash product prespectra induced by maps of the factors. -/
def smashMap (f : X ⟶ X') (g : Y ⟶ Y') : smash X Y ⟶ smash X' Y' where
  map P := ⟨smashMapFun f g P,
    (continuous_smash_prod (K := PUnit.{u + 1}) _ _ (fun p => smashMapFun f g P p.1)
      fun S φ ψ => continuous_smashMk_comp (X'.base (left P)) (Y'.base (right P))
        ((f.map (left P)).continuous.comp (φ.continuous.comp continuous_fst))
        ((g.map (right P)).continuous.comp (ψ.continuous.comp continuous_fst))).comp
      (continuous_id.prodMk (continuous_const (y := PUnit.unit)))⟩
  map_base P := congrArg₂ (smashMk (X'.base (left P)) (Y'.base (right P))) (f.map_base _)
    (g.map_base _)
  map_structureMap P P' h p := by
    obtain ⟨q, c⟩ := p
    induction q using Quotient.inductionOn with
    | h xy =>
      exact congrArg₂ (smashMk (X'.base (left P')) (Y'.base (right P')))
        (f.map_structureMap _ _ (left_mono h) (xy.1, _))
        (g.map_structureMap _ _ (right_mono h) (xy.2, _))

variable (U U') in
/-- The prespectrum level external smash product `(X, Y) ↦ (X ∧ Y)ᵖʳᵉ`. -/
def externalSmashFunctor :
    Prespectrum.{u, u} (univ : IndexingSet U) × Prespectrum.{u, u} (univ : IndexingSet U') ⥤
      Prespectrum.{u, u} (rectangles U U') where
  obj p := smash p.1 p.2
  map f := smashMap f.1 f.2
  map_id _ := Hom.ext <| funext fun _ => ContinuousMap.ext fun q =>
    Quotient.inductionOn q fun _ => rfl
  map_comp _ _ := Hom.ext <| funext fun _ => ContinuousMap.ext fun q =>
    Quotient.inductionOn q fun _ => rfl

end Prespectrum

variable (U U')

/-- The external smash product `− ∧ − : SU × SU' ⥤ S(U × U')`: form the prespectrum
`V × W ↦ X V ∧ Y W` on the subspaces `V × W`, spectrify it, and pass along the equivalence of the
spectra on this indexing set with the spectra over `U × U'`.
See more: rezk-hopkins-miller-notes p.19
Original citation: Elmendorf, Kriz, Mandell, May (1997), Rings, modules, and algebras in stable homotopy theory, p.24.
See more: Warner, Topics in Topology and Homotopy Theory, arXiv:2007.02467, §16, external smash product,
before Proposition 25; rezk-hopkins-miller-notes p.19; May, Operadic tensor products and smash
products
Convention: `U` and `U'` are arbitrary real inner product spaces and the spaces of `X`, `Y` are arbitrary; the smash products are always formed in compactly generated spaces. -/
def externalSmashFunctor :
    Spectrum.{u, u} (IndexingSet.univ : IndexingSet U) ×
        Spectrum.{u, u} (IndexingSet.univ : IndexingSet U') ⥤
      Spectrum.{u, u} (IndexingSet.univ : IndexingSet (WithLp 2 (U × U'))) :=
  (Prespectrum.IsSpectrum.{u, u} (A := IndexingSet.univ)).ι.prod
      (Prespectrum.IsSpectrum.{u, u} (A := IndexingSet.univ)).ι ⋙
    Prespectrum.externalSmashFunctor U U' ⋙
    spectrificationFunctor (IndexingSet.rectangles U U') ⋙
    (Spectrum.restrictIndexingSetEquivalence (IndexingSet.rectangles U U')).inverse

/-- The product of two universes, with the orthogonal sum inner product, is a universe. -/
instance isUniverse_prod [IsUniverse U] [IsUniverse U'] : IsUniverse (WithLp 2 (U × U')) :=
  ⟨by
    rw [(WithLp.linearEquiv 2 ℝ (U × U')).rank_eq, rank_prod', IsUniverse.rank_eq_aleph0,
      IsUniverse.rank_eq_aleph0, Cardinal.aleph0_add_aleph0]⟩

end CoordinateFree
