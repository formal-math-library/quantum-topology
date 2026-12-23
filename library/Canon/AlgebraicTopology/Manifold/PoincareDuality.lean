import Canon.AlgebraicTopology.SingularHomology.Cochain
import Canon.AlgebraicTopology.CellularHomology.Basic
import Mathlib.Topology.Sets.Compacts
/-!
# Orientations and cohomology with compact supports

Relative singular homology and cohomology of pairs of spaces, fundamental classes and orientations
of a manifold with coefficients in a ring, and singular cohomology with compact supports.
-/

open CategoryTheory Limits Opposite TopologicalSpace

universe u

namespace TopCat

variable (R : Type u) [CommRing R]

/-- The normalized singular chain functor `X ↦ C_*(X; R)`; its value at `X` is
`normalizedSingularChains R X`, and a map acts on nondegenerate simplices by composition.
The complex of all singular chains maps onto it, naturally and by homotopy equivalences
(`TopCat.exists_homotopyEquivalences_normalizedSingularChainFunctor`).
It is the chain functor of the singular cohomology `H^q(X, A; π)` of a pair: the cohomology of
`Hom(C_*(X; R)/C_*(A; R), π)`, formed in `relativeSingularCohomologyFunctor`.
See more: standard textbooks
Convention: singular homology and cohomology with coefficients are taken from the normalized singular chains (nondegenerate simplices), indexed by `ℤ` and zero in negative degrees; they are homotopy equivalent to all singular chains.
See more: May, A Concise Course in Algebraic Topology, §5, unnumbered, prose (p. 160).
Catalogue: ht-def-cohomology-with-compact-supports. -/
noncomputable def normalizedSingularChainFunctor :
    TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} R) ℤ :=
  toSSet ⋙ SSet.normalizedChainComplexFunctorObj (ModuleCat.of R R) ⋙
    ComplexShape.embeddingDownNatToInt.extendFunctor (ModuleCat.{u} R)

/-- The pair `(X, A)` of a space and a subspace, as the inclusion `A ↪ X`.
See more: May, A Concise Course in Algebraic Topology, §5, unnumbered, prose (p. 160).
Catalogue: ht-def-cohomology-with-compact-supports. -/
def pair (X : TopCat.{u}) (A : Set X) : Arrow TopCat.{u} :=
  Arrow.mk (ofHom ⟨Subtype.val, continuous_subtype_val⟩ : of A ⟶ X)

/-- The inclusion of pairs `(X, A) → (X, B)` for `A ⊆ B`: the identity of `X`, which fixes the map
`A → B` on the subspaces as well.
See more: standard textbooks
See more: May, A Concise Course in Algebraic Topology, §5, unnumbered, prose (p. 160).
Catalogue: ht-def-cohomology-with-compact-supports. -/
def pairRestrict (X : TopCat.{u}) {A B : Set X} (h : A ⊆ B) : pair X A ⟶ pair X B :=
  Arrow.homMk (ofHom ⟨Set.inclusion h, continuous_inclusion h⟩) (𝟙 X) rfl
/-- The `Hom(-, π)` functor on chain complexes, `C ↦ Hom(C, π)` with a sign: the
differential from degree `p` sends `f` to `x ↦ (−1)^p f(d x)`.
Sign convention: May §3 (p. 133), not p. 160.
See more: May, A Concise Course in Algebraic Topology, §3, unnumbered (p. 133).
Catalogue: ht-def-cohomology-with-compact-supports. -/
noncomputable def homCochainFunctor (π : ModuleCat.{u} R) :
    (ChainComplex (ModuleCat.{u} R) ℤ)ᵒᵖ ⥤ CochainComplex (ModuleCat.{u} R) ℤ where
  obj C := C.unop.homCochainComplex π
  map φ := ChainComplex.homCochainComplexPrecomp φ.unop π
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl
/-- Relative singular chains `C_*(X, A; R) = C_*(X; R)/C_*(A; R)` of a pair: the imported
`ChainComplex.relativeChains` of the chain map `C_*(A; R) → C_*(X; R)`.
See more: standard textbooks
Convention: a pair `(X, A)` is the subspace inclusion `A ↪ X` (`TopCat.pair`) and a map of pairs a commuting square (`TopCat.pairRestrict`): carried exactly, with the usual relative chain complex. Any other map gets the same cokernel, a default outside that domain, not relative chain complex of the map.
See more: May, A Concise Course in Algebraic Topology, §5, unnumbered, prose (p. 160).
Catalogue: ht-def-cohomology-with-compact-supports. -/
noncomputable abbrev relativeSingularChains (P : Arrow TopCat.{u}) :
    ChainComplex (ModuleCat.{u} R) ℤ :=
  ChainComplex.relativeChains ((normalizedSingularChainFunctor R).map P.hom)

/-- Relative singular homology `H_n(X, A; R) = H_n(C_*(X; R)/C_*(A; R))` as a functor of pairs.
See more: standard textbooks
Convention: a pair `(X, A)` is the subspace inclusion `A ↪ X` (`TopCat.pair`) and a map of pairs a commuting square (`TopCat.pairRestrict`): carried exactly, with the usual relative homology. Any other map gets the same cokernel, a default outside that domain, not relative homology of the map.
See more: May, A Concise Course in Algebraic Topology, §3, Definition (continued), unnumbered
(p. 156).
Catalogue: ht-def-orientation-of-a-manifold-3. -/
noncomputable def relativeSingularHomologyFunctor (n : ℤ) :
    Arrow TopCat.{u} ⥤ ModuleCat.{u} R :=
  (normalizedSingularChainFunctor R).mapArrow ⋙ coker _ ⋙
    HomologicalComplex.homologyFunctor _ _ n

/-- Relative singular cohomology `H^q(X, A; π) = H^q(Hom(C_*(X)/C_*(A), π))`, contravariant in
pairs.
See more: standard textbooks
Convention: a pair `(X, A)` is the subspace inclusion `A ↪ X` (`TopCat.pair`) and a map of pairs a commuting square (`TopCat.pairRestrict`): carried exactly, with the usual relative cohomology. Any other map gets the same cokernel, a default outside that domain, not relative cohomology of the map.
See more: May, A Concise Course in Algebraic Topology, §5, unnumbered, prose (p. 160).
Catalogue: ht-def-cohomology-with-compact-supports. -/
noncomputable def relativeSingularCohomologyFunctor (π : ModuleCat.{u} R) (q : ℤ) :
    (Arrow TopCat.{u})ᵒᵖ ⥤ ModuleCat.{u} R :=
  (normalizedSingularChainFunctor R).mapArrow.op ⋙ (coker _).op ⋙ homCochainFunctor R π ⋙
    HomologicalComplex.homologyFunctor _ _ q

/-- An `R`-fundamental class of `M` at `X` in dimension `n`: a class `z ∈ H_n(M, M - X; R)` whose
image in `H_n(M, M - x; R)` is a free generator (`r ↦ r • z_x` bijective) for every `x ∈ X`.
See more: May, A Concise Course in Algebraic Topology, §3, Definition (continued), unnumbered
(p. 156).
Catalogue: ht-def-orientation-of-a-manifold-3. -/
def IsFundamentalClassAt (M : TopCat.{u}) (n : ℕ) (X : Set M)
    (z : (relativeSingularHomologyFunctor R n).obj (pair M Xᶜ)) : Prop :=
  ∀ x (hx : x ∈ X), Function.Bijective (LinearMap.toSpanSingleton R _
    (((relativeSingularHomologyFunctor R n).map
      (pairRestrict M (Set.compl_subset_compl.2 (Set.singleton_subset_iff.2 hx)))).hom z))

/-- An `R`-orientation of `M` in dimension `n`: an open cover `{U}` with `R`-fundamental classes
`z_U` at `U` such that `z_U, z_V` have the same image in `H_n(M, M - U ∩ V; R)` when
`U ∩ V ≠ ∅`.
See more: May, A Concise Course in Algebraic Topology, §3, Definition (continued), unnumbered
(p. 156).
Catalogue: ht-def-orientation-of-a-manifold-3. -/
structure ROrientation (M : TopCat.{u}) (n : ℕ) where
  /-- The open cover. -/
  cover : Set (Opens M)
  /-- The sets of the cover cover `M`. -/
  isCover : ∀ x : M, ∃ U ∈ cover, x ∈ U
  /-- The local fundamental classes `z_U ∈ H_n(M, M - U; R)`. -/
  cls : ∀ U ∈ cover, (relativeSingularHomologyFunctor R n).obj (pair M (U : Set M)ᶜ)
  /-- Each `z_U` is an `R`-fundamental class at `U`. -/
  isFundamental : ∀ U (hU : U ∈ cover), IsFundamentalClassAt R M n U (cls U hU)
  /-- `z_U` and `z_V` agree in `H_n(M, M - U ∩ V; R)` when `U ∩ V ≠ ∅`. -/
  compat : ∀ U V (hU : U ∈ cover) (hV : V ∈ cover), ((U : Set M) ∩ V).Nonempty →
    ((relativeSingularHomologyFunctor R n).map (pairRestrict M
      (Set.compl_subset_compl.2 Set.inter_subset_left))).hom (cls U hU) =
    ((relativeSingularHomologyFunctor R n).map (pairRestrict M
      (Set.compl_subset_compl.2 Set.inter_subset_right))).hom (cls V hV)

/-- The `R`-orientation cover of `M`: pairs `(x, g)` with `g` a free generator of
`H_n(M, M - x; R)` (on which the units `Rˣ` act simply transitively: `±1` for `R = ℤ`),
topologised by the sets `U(μ_B) = {(x, μ_B|x) : x ∈ B}` for `B` open and
`μ_B ∈ H_n(M, M - B; R)`.
See more: May, A Concise Course in Algebraic Topology, §6, unnumbered, prose (p. 164).
Catalogue: ht-con-orientation-cover. -/
def OrientationCover (M : TopCat.{u}) (n : ℕ) : Type u :=
  Σ x : M, {g : (relativeSingularHomologyFunctor R n).obj (pair M {x}ᶜ) //
    Function.Bijective (LinearMap.toSpanSingleton R _ g)}

/-- The topology of the orientation cover, generated by the sets `U(μ_B)`.
See more: May, A Concise Course in Algebraic Topology, §6, unnumbered, prose (p. 164).
Catalogue: ht-con-orientation-cover. -/
instance (M : TopCat.{u}) (n : ℕ) : TopologicalSpace (OrientationCover R M n) :=
  generateFrom {S | ∃ (B : Opens M) (μ : (relativeSingularHomologyFunctor R n).obj
    (pair M (B : Set M)ᶜ)), S = {e | ∃ h : e.1 ∈ B, e.2.1 =
      (((relativeSingularHomologyFunctor R n).map (pairRestrict M
        (Set.compl_subset_compl.2 (Set.singleton_subset_iff.2 h)))).hom μ)}}

/-- The projection `(x, g) ↦ x` of the orientation cover.
See more: May, A Concise Course in Algebraic Topology, §6, unnumbered, prose (p. 164).
Catalogue: ht-con-orientation-cover. -/
def OrientationCover.proj (M : TopCat.{u}) (n : ℕ) : OrientationCover R M n → M := Sigma.fst
/-- The directed system `K ↦ (M, M - K)` over compact subsets `K ⊆ M` (arrows reversed).
See more: May, A Concise Course in Algebraic Topology, §5, unnumbered, prose (p. 160).
Catalogue: ht-def-cohomology-with-compact-supports. -/
def compactComplementPairs (M : TopCat.{u}) : Compacts M ⥤ (Arrow TopCat.{u})ᵒᵖ where
  obj K := op (pair M (K : Set M)ᶜ)
  map h := (pairRestrict M (Set.compl_subset_compl.2 h.le)).op
/-- Cohomology with compact supports `H_c^q(M; π) = colim_K H^q(M, M - K; π)`, `K` compact.
See more: May, A Concise Course in Algebraic Topology, §5, unnumbered, prose (p. 160).
See more: May, A Concise Course in Algebraic Topology, Chapter 20, §5; Manning and Wang, Cohomology
and the Bowditch boundary, arXiv:1806.07074.
Original citation: Milnor, Stasheff, Characteristic Classes, p. 271.
See more: May, A Concise Course in Algebraic Topology, Chapter 20 §5; Manning and Wang, Cohomology and
the Bowditch boundary, arXiv:1806.07074.
See more: May, A Concise Course in Algebraic Topology, Chapter 20, §5 (also Friedl Prop. 77.4).
Catalogue: ht-def-cohomology-with-compact-supports. -/
noncomputable def compactlySupportedSingularCohomology (M : TopCat.{u}) (π : ModuleCat.{u} R)
    (q : ℤ) : ModuleCat.{u} R :=
  colimit (compactComplementPairs M ⋙ relativeSingularCohomologyFunctor R π q)

/-- The map of pairs `(M, M - f⁻¹ L) → (N, N - L)` induced by `f : M → N`.
Auxiliary: a step towards the map `f^*` of the source.
See more: May, A Concise Course in Algebraic Topology, §5, unnumbered, prose (p. 161).
Catalogue: ht-def-proper-map. -/
def preimagePairMap {M N : TopCat.{u}} (f : M ⟶ N) (L : Set N) :
    pair M (f ⁻¹' L)ᶜ ⟶ pair N Lᶜ :=
  Arrow.homMk (ofHom ⟨fun x => ⟨f x.1, x.2⟩,
    (f.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩) f rfl

/-- The maps `H^q(N, N - L; π) → H^q(M, M - f⁻¹ L; π)` for a proper `f : M → N`, natural in
compact `L ⊆ N` (`f⁻¹ L` is compact since `f` is proper).
Auxiliary: the levelwise transformation whose colimit is the map on `H_c`, not the
printed f^*; `hf` is Mathlib's `IsProperMap` (`isProperMap_iff_isCompact_preimage`).
See more: May, A Concise Course in Algebraic Topology, §5, unnumbered, prose (p. 161).
Catalogue: ht-def-proper-map. -/
noncomputable def preimageTrans {M N : TopCat.{u}} (f : M ⟶ N) (hf : IsProperMap f)
    (π : ModuleCat.{u} R) (q : ℤ) :
    compactComplementPairs N ⋙ relativeSingularCohomologyFunctor R π q ⟶
      (Monotone.functor (f := fun L : Compacts N =>
          ({ carrier := f ⁻¹' L, isCompact' := hf.isCompact_preimage L.isCompact } : Compacts M))
        fun _ _ h =>
          Set.preimage_mono (f := f) (SetLike.coe_subset_coe.2 h : (_ : Set N) ⊆ _)) ⋙
      compactComplementPairs M ⋙ relativeSingularCohomologyFunctor R π q where
  app L := (relativeSingularCohomologyFunctor R π q).map (preimagePairMap f L).op
  naturality _ _ _ := ((relativeSingularCohomologyFunctor R π q).map_comp _ _).symm.trans
    ((congrArg (relativeSingularCohomologyFunctor R π q).map (Quiver.Hom.unop_inj
      (Arrow.hom_ext _ _ (by ext; rfl) (by ext; rfl)))).trans
      ((relativeSingularCohomologyFunctor R π q).map_comp _ _))

variable {M : TopCat.{u}} (U : Opens M)

/-- The excision map of pairs `(U, U - K) → (M, M - K)` for `K ⊆ U` compact.
See more: May, A Concise Course in Algebraic Topology, §5, unnumbered, prose (p. 161).
Catalogue: ht-con-covariant-map-on-compactly-supported-cohomology-induced-by-a. -/
def excisionPairMap (K : Compacts (of U)) :
    pair (of U) (K : Set (of U))ᶜ ⟶ pair M (K.map _ continuous_subtype_val : Set M)ᶜ :=
  Arrow.homMk (ofHom ⟨fun x => ⟨x.1.1, fun ⟨_, hy, hyx⟩ => x.2 (Subtype.ext hyx ▸ hy)⟩,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩)
    (ofHom ⟨Subtype.val, continuous_subtype_val⟩) rfl
/-- The excision maps `H^q(M, M - K; π) → H^q(U, U - K; π)`, natural in compact `K ⊆ U`.
See more: May, A Concise Course in Algebraic Topology, §5, unnumbered, prose (p. 161).
Catalogue: ht-con-covariant-map-on-compactly-supported-cohomology-induced-by-a. -/
noncomputable def excisionTrans (π : ModuleCat.{u} R) (q : ℤ) :
    (Monotone.functor (f := fun K : Compacts (of U) => K.map _ continuous_subtype_val)
        fun _ _ h => Set.image_mono h) ⋙
      compactComplementPairs M ⋙ relativeSingularCohomologyFunctor R π q ⟶
      compactComplementPairs (of U) ⋙ relativeSingularCohomologyFunctor R π q where
  app K := (relativeSingularCohomologyFunctor R π q).map (excisionPairMap U K).op
  naturality K L h := ((relativeSingularCohomologyFunctor R π q).map_comp
      ((compactComplementPairs M).map (homOfLE (Set.image_mono h.le)))
        (excisionPairMap U L).op).symm.trans
    ((congrArg (relativeSingularCohomologyFunctor R π q).map (Quiver.Hom.unop_inj
      (Arrow.hom_ext _ _ (by ext; rfl) (by ext; rfl)))).trans
      ((relativeSingularCohomologyFunctor R π q).map_comp (excisionPairMap U K).op
        ((compactComplementPairs (of U)).map h)))
/-- For `U ⊆ M` open, `H_c^q(U; π) → H_c^q(M; π)` (as the defining colimits): over `K ⊆ U`,
the inverses of the excision isomorphisms `H^q(M, M - K) → H^q(U, U - K)` (the instance
argument).
See more: May, A Concise Course in Algebraic Topology, §5, unnumbered, prose (p. 161).
Catalogue: ht-con-covariant-map-on-compactly-supported-cohomology-induced-by-a. -/
noncomputable def compactlySupportedCohomologyOpenMap (π : ModuleCat.{u} R) (q : ℤ)
    [IsIso (excisionTrans R U π q)] :
    colimit (compactComplementPairs (of U) ⋙ relativeSingularCohomologyFunctor R π q) ⟶
      colimit (compactComplementPairs M ⋙ relativeSingularCohomologyFunctor R π q) :=
  colimMap (inv (excisionTrans R U π q)) ≫ colimit.pre _ _

/-- The class `z ∈ H_n(M, M - K; R)` is a class that the `R`-orientation `o` determines at `K`
(uniqueness not claimed for a general space `M`):
for every `x ∈ K` and every set `U` of the cover with `x ∈ U`, the images of `z` and of the
local class `z_U` in `H_n(M, M - x; R)` agree. Such a `z` is an `R`-fundamental class at `K`
(`IsOrientationClassAt.isFundamentalClassAt`).
See more: May, A Concise Course in Algebraic Topology, §5, unnumbered, prose (p. 161).
Catalogue: ht-con-poincar-duality-homomorphism. -/
def IsOrientationClassAt {M : TopCat.{u}} {n : ℕ} (o : ROrientation R M n) (K : Set M)
    (z : (relativeSingularHomologyFunctor R n).obj (pair M Kᶜ)) : Prop :=
  ∀ x (hx : x ∈ K) (U : Opens M) (hU : U ∈ o.cover) (hxU : x ∈ (U : Set M)),
    ((relativeSingularHomologyFunctor R n).map (pairRestrict M
      (Set.compl_subset_compl.2 (Set.singleton_subset_iff.2 hx)))).hom z =
    ((relativeSingularHomologyFunctor R n).map (pairRestrict M
      (Set.compl_subset_compl.2 (Set.singleton_subset_iff.2 hxU)))).hom (o.cls U hU)

end TopCat
