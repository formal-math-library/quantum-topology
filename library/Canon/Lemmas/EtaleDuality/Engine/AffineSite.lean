import Canon.Lemmas.EtaleDuality.Basic
import Canon.Lemmas.StatementNotions.EtaleCohomology.Cartan.Acyclic
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Etale.TensorPrime
import Mathlib.CategoryTheory.Sites.EpiMono

/-!
# The affine étale site in terms of rings

The affine étale schemes over a scheme `Z` are given by rings. We describe covers, base change and
enough finite covers for them.

## Main definitions

* `EtaleDuality.AffineEtale.ring`: the ring of functions of an affine étale scheme.
* `EtaleDuality.AffineEtale.baseChange`: base change along a morphism of affine étale schemes.
* `EtaleDuality.AffineEtale.etaleCovers`: the finite covers.

## Main results

* `EtaleDuality.AffineEtale.mem_topology_iff`: a sieve is a cover if it meets every point.
* `EtaleDuality.AffineEtale.enoughCovers_etaleCovers`: there are enough finite covers.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme TensorProduct
open StatementNotions.EtaleCohomology

noncomputable section

namespace EtaleDuality

variable {Z : Scheme.{u}}

namespace AffineEtale

/-- The ring of functions of an affine étale scheme. -/
abbrev ring (U : Z.AffineEtale) : CommRingCat.{u} := U.left.unop

/-- The restriction of functions. -/
abbrev ringMap {U V : Z.AffineEtale} (f : U ⟶ V) : ring V ⟶ ring U := f.left.unop

instance (U : Z.AffineEtale) : Etale U.hom := U.prop

instance etale_specMap {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] [Algebra.Etale R S] :
    Etale (Spec.map (CommRingCat.ofHom (algebraMap R S))) := by
  rw [HasRingHomProperty.Spec_iff (P := @Etale)]
  simpa [RingHom.etale_algebraMap] using ‹Algebra.Etale R S›

/-- A morphism of affine étale schemes from a map of rings. -/
def homMk {U V : Z.AffineEtale} (f : ring V ⟶ ring U) (h : Spec.map f ≫ V.hom = U.hom) : U ⟶ V :=
  MorphismProperty.CostructuredArrow.homMk f.op trivial h

lemma hom_ext {U V : Z.AffineEtale} {f g : U ⟶ V} (h : ringMap f = ringMap g) : f = g :=
  MorphismProperty.CostructuredArrow.Hom.ext (Quiver.Hom.unop_inj h)

lemma specMap_ringMap {U V : Z.AffineEtale} (f : U ⟶ V) : Spec.map (ringMap f) ≫ V.hom = U.hom := by
  simpa using f.w

set_option backward.isDefEq.respectTransparency.types false in
/-- A sieve on an affine étale scheme is a cover if its members meet every point. -/
theorem mem_topology_iff {U : Z.AffineEtale} {S : Sieve U} :
    S ∈ Scheme.AffineEtale.topology Z U ↔ ∀ p : PrimeSpectrum (ring U),
      ∃ (V : Z.AffineEtale) (f : V ⟶ U), S f ∧
        p ∈ Set.range (PrimeSpectrum.comap (ringMap f).hom) := by
  rw [Scheme.AffineEtale.topology, Functor.mem_inducedTopology_iff_of_isCoverDense]
  constructor
  · intro h p
    obtain ⟨𝒰, _, _, h𝒰⟩ := (mem_smallGrothendieckTopology _ _).1 h
    obtain ⟨i, y, hy⟩ := 𝒰.exists_eq p
    obtain ⟨V, f, g, hf, hg⟩ := h𝒰 _ _ ⟨i⟩
    refine ⟨V, f, hf, g.left y, ?_⟩
    have h₁ : g.left ≫ ((Scheme.AffineEtale.Spec Z).map f).left = 𝒰.f i :=
      congr(($hg).left).symm
    refine Eq.trans ?_ hy
    rw [← h₁]
    rfl
  · intro h
    choose V f hf hp using h
    refine GrothendieckTopology.superset_covering _ ?_
      ((ofArrows_mem_smallEtaleTopology_iff fun p ↦ (Scheme.AffineEtale.Spec Z).map (f p)).2 ?_)
    · rw [Sieve.ofArrows, Sieve.generate_le_iff]
      rintro _ _ ⟨p⟩
      exact Sieve.image_mem_functorPushforward _ _ (hf p)
    · exact Set.eq_univ_of_forall fun p ↦ Set.mem_iUnion.2 ⟨p, hp p⟩

/-- The functions on a scheme over `U` are an algebra over the functions on `U`. -/
abbrev overAlgebra {U : Z.AffineEtale} (E : Over U) : Algebra (ring U) (ring E.left) :=
  (ringMap E.hom).hom.toAlgebra

attribute [local instance] overAlgebra

instance {U : Z.AffineEtale} (E : Over U) : Algebra.Etale (ring U) (ring E.left) := by
  have : Etale (Spec.map (ringMap E.hom) ≫ U.hom) := by
    rw [specMap_ringMap]
    infer_instance
  have : Etale (Spec.map (ringMap E.hom)) := .of_comp _ U.hom
  exact (HasRingHomProperty.Spec_iff (P := @Etale)).1 this

section BaseChange

lemma specMap_comp_eq {A B C D : CommRingCat.{u}} {a : A ⟶ B} {b : B ⟶ D} {c : A ⟶ C} {d : C ⟶ D}
    (h : a ≫ b = c ≫ d) {g : Spec A ⟶ Z} {g' : Spec C ⟶ Z} (hg : Spec.map c ≫ g = g') :
    Spec.map b ≫ Spec.map a ≫ g = Spec.map d ≫ g' := by
  rw [← hg, ← Spec.map_comp_assoc, h, Spec.map_comp_assoc]

variable {U : Z.AffineEtale} (V : Over U)

/-- The base change of an affine étale scheme over `U`. -/
def baseChangeObj (E : Over U) : Z.AffineEtale :=
  .mk (Spec.map (CommRingCat.ofHom (algebraMap (ring E.left) (ring E.left ⊗[ring U] ring V.left))) ≫
    E.left.hom)

/-- The map of algebras for a morphism over `U`. -/
def algHom {E E' : Over U} (f : E ⟶ E') : ring E'.left →ₐ[ring U] ring E.left :=
  { (ringMap f.left).hom with commutes' := fun r ↦ congr(ringMap $(Over.w f) r) }

/-- The projection of a base change. -/
def baseChangeFst (E : Over U) : baseChangeObj V E ⟶ E.left :=
  homMk (CommRingCat.ofHom (algebraMap _ _)) rfl

/-- The base change as a functor. -/
def baseChange : Over U ⥤ Z.AffineEtale where
  obj E := baseChangeObj V E
  map {E E'} f := homMk (CommRingCat.ofHom
    (Algebra.TensorProduct.map (algHom f) (AlgHom.id _ (ring V.left))).toRingHom) (by
      refine specMap_comp_eq ?_ (specMap_ringMap f.left)
      ext x
      exact (Algebra.TensorProduct.map_tmul _ _ _ _).trans (congrArg _ (map_one _)))
  map_id E := hom_ext (CommRingCat.hom_ext (congrArg AlgHom.toRingHom
    (Algebra.TensorProduct.map_id (R := ring U) (S := ring U) (A := ring E.left)
      (B := ring V.left))))
  map_comp f g := hom_ext (CommRingCat.hom_ext (congrArg AlgHom.toRingHom
    (Algebra.TensorProduct.map_comp (S := ring U) (algHom f) (algHom g) (.id _ _) (.id _ _))))

lemma baseChange_comp_fst {E E' : Over U} (f : E ⟶ E') :
    (baseChange V).map f ≫ baseChangeFst V E' = baseChangeFst V E ≫ f.left :=
  hom_ext (CommRingCat.hom_ext (RingHom.ext fun _ ↦
    (Algebra.TensorProduct.map_tmul _ _ _ _).trans (congrArg _ (map_one _))))

end BaseChange

variable {U : Z.AffineEtale}

/-- The base changes of a family of affine étale schemes over `U`. -/
def etaleCover {ι : Type u} (V : ι → Over U) : CoverFunctor U where
  ι := ι
  functor i := baseChange (V i)
  hom i := { app := baseChangeFst (V i), naturality _ _ := baseChange_comp_fst (V i) }

variable (U) in
/-- The finite étale covers. -/
def etaleCovers : Set (CoverFunctor U) :=
  {T | ∃ (ι : Type u) (_ : Finite ι) (V : ι → Over U), (∀ p, ∃ i, p ∈ Set.range
      (PrimeSpectrum.comap (algebraMap (ring U) (ring (V i).left)))) ∧ T = etaleCover V}

/-- A covering sieve contains a finite cover. -/
theorem exists_finite_cover {S : Sieve U} (hS : S ∈ Scheme.AffineEtale.topology Z U) :
    ∃ (ι : Type u) (_ : Finite ι) (V : ι → Over U), (∀ i, S (V i).hom) ∧ ∀ p, ∃ i, p ∈ Set.range
      (PrimeSpectrum.comap (algebraMap (ring U) (ring (V i).left))) := by
  choose V f hf hp using mem_topology_iff.1 hS
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun p ↦ Set.range (PrimeSpectrum.comap (algebraMap (ring U) (ring (Over.mk (f p)).left))))
    (fun p ↦ PrimeSpectrum.isOpenMap_comap_of_hasGoingDown_of_finitePresentation.isOpen_range)
    fun p _ ↦ Set.mem_iUnion.2 ⟨p, hp p⟩
  refine ⟨t, inferInstance, fun i ↦ Over.mk (f i), fun i ↦ hf i, fun p ↦ ?_⟩
  obtain ⟨i, hi, hp⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ p))
  exact ⟨⟨i, hi⟩, hp⟩

/-- A covering sieve contains one of the finite étale covers. -/
theorem exists_etaleCovers_mem {S : Sieve U} (hS : S ∈ Scheme.AffineEtale.topology Z U) :
    ∃ T ∈ etaleCovers U, ∀ a, S (T.π a (Over.mk (𝟙 U))) := by
  obtain ⟨ι, _, V, hS, hV⟩ := exists_finite_cover hS
  refine ⟨etaleCover V, ⟨ι, ‹_›, V, hV, rfl⟩, fun i ↦ ?_⟩
  let a : baseChangeObj (V i) (Over.mk (𝟙 U)) ⟶ (V i).left :=
    homMk (CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := ring U)).toRingHom) (by
      rw [← specMap_ringMap (V i).hom]
      refine specMap_comp_eq (d := CommRingCat.ofHom (algebraMap _ _)) (c := 𝟙 _) ?_ ?_
      · ext x
        exact (Algebra.TensorProduct.tmul_one_eq_one_tmul x).symm
      · simp)
  have h : baseChangeFst (V i) (Over.mk (𝟙 U)) = a ≫ (V i).hom :=
    hom_ext (CommRingCat.hom_ext (RingHom.ext fun x ↦
      Algebra.TensorProduct.tmul_one_eq_one_tmul x))
  change S (baseChangeFst (V i) (Over.mk (𝟙 U)))
  rw [h]
  exact S.downward_closed (hS i) _

variable (Z) in
/-- There are enough étale covers. -/
theorem enoughCovers_etaleCovers (R : Type u) [Ring R] :
    EnoughCovers (Scheme.AffineEtale.topology Z) R etaleCovers where
  generate_mem {U T} hT E := by
    obtain ⟨ι, _, V, hV, rfl⟩ := hT
    refine mem_topology_iff.2 fun p ↦ ?_
    obtain ⟨i, q, hq⟩ := hV (PrimeSpectrum.comap (algebraMap (ring U) (ring E.left)) p)
    obtain ⟨t, ht, -⟩ := WebsterWilliamson.exists_primeSpectrum_tensorProduct p q hq.symm
    exact ⟨_, baseChangeFst (V i) E, ⟨_, 𝟙 _, _, ⟨i⟩, Category.id_comp _⟩, t, ht⟩
  exists_lift g _ _ s := by
    have : Sheaf.IsLocallySurjective g := (Sheaf.isLocallySurjective_iff_epi' _ g).2 inferInstance
    exact exists_etaleCovers_mem
      (Presheaf.imageSieve_mem (Scheme.AffineEtale.topology Z) g.hom s)

section OfEtale

variable (U) (S : Type u) [CommRing S] [Algebra (ring U) S] [Algebra.Etale (ring U) S]

/-- The spectrum of an étale algebra over the functions on `U`. -/
def ofEtale : Z.AffineEtale := .mk (Spec.map (CommRingCat.ofHom (algebraMap (ring U) S)) ≫ U.hom)

/-- The structure morphism of the spectrum of an étale algebra. -/
def ofEtaleMap : ofEtale U S ⟶ U := homMk (CommRingCat.ofHom (algebraMap (ring U) S)) rfl

end OfEtale

end AffineEtale
end EtaleDuality
