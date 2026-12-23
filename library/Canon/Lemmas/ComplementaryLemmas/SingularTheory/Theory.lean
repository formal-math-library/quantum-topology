import Canon.AlgebraicTopology.GeneralizedCohomology.Theory
import Canon.Lemmas.ComplementaryLemmas.SingularTheory.EmbeddingSequence
import Canon.Lemmas.ComplementaryLemmas.SingularTheory.WeakEquivalence
import Canon.Lemmas.RelativeCohomology.DisjointUnion
import Canon.Lemmas.RelativeCohomology.Excision
import Canon.Lemmas.RelativeCohomology.ForgetEmpty

/-!
# The axioms of a cohomology theory for singular cohomology

Let `R` be a commutative ring. Relative singular cohomology with coefficients in `R` is a functor on
pairs of spaces, in every degree. It has natural connecting homomorphisms and exact sequences, and
satisfies homotopy invariance, excision and additivity.

## Main definitions

* `ComplementaryLemmas.SingularTheory.group R n`: the functor of degree `n`.
* `ComplementaryLemmas.SingularTheory.boundary R n`: the connecting homomorphisms.
-/

universe u

open CategoryTheory Opposite TopPair AlgebraicTopology

namespace ComplementaryLemmas.SingularTheory

variable (R : Type u) [CommRing R]

section Spaces

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- A weak homotopy equivalence induces isomorphisms of the groups relative to empty subsets. -/
theorem bijective_map_of_eq_empty {f : C(X, Y)} (hf : f.IsWeakHomotopyEquiv) {S : Set X} {T : Set Y}
    (hS : S = ∅) (hT : T = ∅) (n : ℕ) (h : Set.MapsTo f S T) :
    Function.Bijective (relativeCohomology.map R R n f h) := by
  have e : relativeCohomology.forget R X R S n ∘ relativeCohomology.map R R n f h =
      singularCohomologyB.map R R n f ∘ relativeCohomology.forget R Y R T n := by
    funext c
    obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    rfl
  refine (Function.Bijective.of_comp_iff'
    (relativeCohomology.forget_empty_bijective R R hS n) _).1 ?_
  rw [e]
  exact (bijective_map_of_isWeakHomotopyEquiv R R hf n).comp
    (relativeCohomology.forget_empty_bijective R R hT n)

/-- Removing a set whose closure lies in the interior of the subspace changes nothing. -/
theorem bijective_map_compl (B U : Set X) (hU : closure U ⊆ interior B) {S : Set (Uᶜ : Set X)}
    {T : Set X} (hS : S = Subtype.val ⁻¹' B) (hT : T = B) (n : ℕ)
    (h : Set.MapsTo (⟨Subtype.val, continuous_subtype_val⟩ : C((Uᶜ : Set X), X)) S T) :
    Function.Bijective (relativeCohomology.map R R n _ h) := by
  subst hS hT
  refine relativeCohomology.bijective_map_excision R R _ Topology.IsEmbedding.subtypeVal T ?_ n h
  refine Set.eq_univ_of_forall fun x => (em (x ∈ closure U)).symm.imp (fun hx => ?_) fun hx => hU hx
  change x ∈ interior (Set.range Subtype.val)
  rw [Subtype.range_coe, interior_compl]
  exact hx

/-- The cohomology of a disjoint union is the product of the groups of its summands. -/
theorem bijective_map_sigmaMk {ι : Type u} {Z : ι → Type u} [∀ a, TopologicalSpace (Z a)]
    {T : Set (Σ a, Z a)} (hT : T = ∅) {S : ∀ a, Set (Z a)} (hS : ∀ a, S a = ∅) (n : ℕ)
    (h : ∀ a, Set.MapsTo (ContinuousMap.sigmaMk a : C(Z a, Σ a, Z a)) (S a) T) :
    Function.Bijective fun (c : relativeCohomology R (Σ a, Z a) R T n) (a : ι) =>
      relativeCohomology.map R R n (ContinuousMap.sigmaMk a) (h a) c := by
  obtain rfl : S = fun a => Sigma.mk a ⁻¹' T := funext fun a => by rw [hS, hT, Set.preimage_empty]
  refine ⟨fun c d hcd => sub_eq_zero.1 ?_, fun c => ?_⟩
  · refine relativeCohomology.eq_zero_of_forall_map_sigmaMk_eq_zero fun a => ?_
    rw [map_sub, sub_eq_zero]
    exact congrFun hcd a
  · choose φ hφ using fun a => Submodule.Quotient.mk_surjective _ (c a)
    obtain ⟨η, hη⟩ := exists_forall_singularCochainMap_sigmaMk_eq (R := R) fun a =>
      (φ a : singularCochain (Z a) R n)
    have hη' : η ∈ relativeCocycles R (Σ a, Z a) R T n := by
      refine mem_relativeCocycles_iff.2 ⟨mem_relativeCochains_iff_forall.2 fun σ hσ =>
        absurd (hσ (stdSimplex.vertex 0)) (by rw [hT]; exact Set.notMem_empty _), ?_⟩
      refine singularCochain_ext_sigmaMk (R := R) fun a => ?_
      rw [singularCochainMap_singularCoboundary, hη, map_zero]
      exact (φ a).2.2
    refine ⟨Submodule.Quotient.mk ⟨η, hη'⟩, funext fun a => ?_⟩
    rw [← hφ a]
    exact congrArg Submodule.Quotient.mk (Subtype.ext (hη a))

end Spaces

/-- The image of the subspace of a pair. -/
abbrev im (P : TopPair.{u}) : Set P.fst := Set.range P.map.hom

/-- A map of pairs respects the images of the subspaces. -/
theorem mapsTo_im {P Q : TopPair.{u}} (f : P ⟶ Q) :
    Set.MapsTo (Hom.fst f).hom (im P) (im Q) := by
  rintro _ ⟨a, rfl⟩
  exact ⟨Hom.snd f a, congrArg (fun g => g a) (Hom.w f)⟩

/-- Relative singular cohomology of degree `n` with coefficients in `R`, as a functor on pairs. -/
noncomputable def group (n : ℕ) : TopPair.{u}ᵒᵖ ⥤ AddCommGrpCat.{u} where
  obj P := .of (relativeCohomology R P.unop.fst R (im P.unop) n)
  map f := AddCommGrpCat.ofHom
    (relativeCohomology.map R R n (Hom.fst f.unop).hom (mapsTo_im f.unop)).toAddMonoidHom
  map_id P := by
    ext c
    exact congrArg (fun k => k c)
      (relativeCohomology.map_id R R (im P.unop) n (mapsTo_im (𝟙 P.unop)))
  map_comp {P Q W} f g := by
    ext c
    exact (relativeCohomology.map_map R R n _ _ _ _ c (mapsTo_im (g.unop ≫ f.unop))).symm

/-- There are no points in the subspace of an absolute pair. -/
theorem im_incl (X : TopCat.{u}) : im (incl.obj X) = ∅ :=
  Set.range_eq_empty_iff.2 (inferInstanceAs (IsEmpty PEmpty))

/-- The connecting homomorphisms of pairs are natural. -/
noncomputable def boundary (n : ℕ) : proj₂.op ⋙ incl.op ⋙ group R n ⟶ group R (n + 1) where
  app P := AddCommGrpCat.ofHom (connecting R R P.unop.map.hom P.unop.isEmbedding_map
    (im (incl.obj P.unop.snd)) n).toAddMonoidHom
  naturality P Q f := by
    ext c
    exact (map_connecting R R _ Q.unop.isEmbedding_map _ P.unop.isEmbedding_map (Hom.fst f.unop).hom
      (Hom.snd f.unop).hom (congrArg TopCat.Hom.hom (Hom.w f.unop)).symm (mapsTo_im f.unop)
      (mapsTo_im (incl.map (Hom.snd f.unop))) n c).symm

/-- Homotopic maps of pairs induce equal homomorphisms. -/
theorem map_eq_of_homotopic (n : ℕ) {P Q : TopPair.{u}} {f g : P ⟶ Q} (h : TopPair.Homotopic f g) :
    (group R n).map f.op = (group R n).map g.op := by
  obtain ⟨H⟩ := h
  ext c
  refine congrArg (fun k => k c) (relativeCohomology.map_eq_of_homotopy R R n (mapsTo_im f)
    (mapsTo_im g) H.fst.toContinuousMap H.fst.map_zero_left H.fst.map_one_left ?_)
  rintro t _ ⟨a, rfl⟩
  exact ⟨H.snd (t, a), (H.w_apply' a t).symm⟩

/-- Exactness at the group of the whole space. -/
theorem exact_left (n : ℕ) (P : TopPair.{u}) :
    Function.Exact ((group R n).map (j P).op).hom ((group R n).map (incl.map P.map).op).hom :=
  exact_map_id_map R R P.map.hom P.isEmbedding_map (im_incl _) (im_incl _) n (mapsTo_im (j P))
    (mapsTo_im (incl.map P.map))

/-- Exactness at the group of the subspace. -/
theorem exact_mid (n : ℕ) (P : TopPair.{u}) :
    Function.Exact ((group R n).map (incl.map P.map).op).hom ((boundary R n).app (op P)).hom :=
  exact_map_connecting R R P.map.hom P.isEmbedding_map (im_incl _) (im_incl _) n
    (mapsTo_im (incl.map P.map))

/-- Exactness at the group of the pair. -/
theorem exact_right (n : ℕ) (P : TopPair.{u}) :
    Function.Exact ((boundary R n).app (op P)).hom ((group R (n + 1)).map (j P).op).hom :=
  exact_connecting_map_id R R P.map.hom P.isEmbedding_map (im_incl _) (im_incl _) n
    (mapsTo_im (j P))

/-- The group of degree zero of a pair injects into that of the whole space. -/
theorem injective_map_j_zero (P : TopPair.{u}) :
    Function.Injective ((group R 0).map (j P).op).hom :=
  relativeCohomology.map_id_zero_injective R R (mapsTo_im (j P))

/-- A weak homotopy equivalence induces isomorphisms of absolute groups. -/
theorem isIso_map_of_isWeakHomotopyEquivalence (n : ℕ) {S T : TopCat.{u}} (f : S ⟶ T)
    (hf : f.hom.IsWeakHomotopyEquiv) : IsIso ((group R n).map (incl.map f).op) :=
  (ConcreteCategory.isIso_iff_bijective _).2
    (bijective_map_of_eq_empty R hf (im_incl S) (im_incl T) n (mapsTo_im (incl.map f)))

/-- Excision. -/
theorem isIso_map_excisionMap (n : ℕ) (S : TopCat.{u}) (B U : Set S)
    (h : closure U ⊆ interior B) :
    IsIso ((group R n).map (GeneralizedCohomologyTheory.excisionMap S B U).op) := by
  exact (ConcreteCategory.isIso_iff_bijective _).2 (bijective_map_compl R B U h Subtype.range_coe
    Subtype.range_coe n (mapsTo_im (GeneralizedCohomologyTheory.excisionMap S B U)))

/-- Additivity. -/
theorem bijective_map_sigmaι (n : ℕ) (ι : Type u) (S : ι → TopCat.{u}) :
    Function.Bijective fun a : (group R n).obj (op (incl.obj (TopCat.of (Σ i, S i)))) =>
      fun i => ((group R n).map (incl.map (TopCat.sigmaι.{u, u} S i)).op).hom a :=
  bijective_map_sigmaMk R (im_incl _) (fun i => im_incl (S i)) n fun i =>
    mapsTo_im (incl.map (TopCat.sigmaι.{u, u} S i))

end ComplementaryLemmas.SingularTheory
