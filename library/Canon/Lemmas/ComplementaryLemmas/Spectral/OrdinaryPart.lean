import Canon.Lemmas.ComplementaryLemmas.Spectral.FamilyPoints

/-!
# The ordinary p-divisible group of a p-divisible group over a ring spectrum, as a functor

A p-divisible group over a ring spectrum `R` has an ordinary p-divisible group over `π₀R`, whose
torsion is described by the path components of the functions. It is unique up to a unique
isomorphism, so it is a functor. Only equivalences become isomorphisms.

## Main definitions and results

* `ComplementaryLemmas.ordinaryPart`: the functor to ordinary p-divisible groups.
* `ComplementaryLemmas.isIso_map_ordinaryPart_iff`: it detects equivalences.
* `ComplementaryLemmas.torsionFunctions`: the functions on the torsion of an ordinary p-divisible group.
-/

universe u

open CategoryTheory EInfinityRingSpace Opposite

noncomputable section

namespace ComplementaryLemmas

variable {P : Operad.EInfinityPair.{u}} {R : EInfinityRingSpace P} (R₀ : R.Pi0Ring) (p : ℕ)
  [Fact p.Prime]

/-- The torsion points of ordinary p-divisible groups. -/
def torsionPoints : PDivisibleGroupCat R₀ p ⥤
    CommAlgCat.{u} R₀.ring ⥤ (AddCommGrpCat.FinitePrimaryGroup.{u} ⟨p, Fact.out⟩)ᵒᵖ ⥤ Type u :=
  ObjectProperty.ι _ ⋙ (Functor.whiskeringRight _ _ _).obj (finiteHoms p)

/-- Maps of ordinary p-divisible groups are maps of the torsion points. -/
def fullyFaithfulTorsionPoints : (torsionPoints R₀ p).FullyFaithful where
  preimage {G _} θ := ObjectProperty.homMk (existsUnique_natTrans G.property.1 θ).choose
  map_preimage {G _} θ := (existsUnique_natTrans G.property.1 θ).choose_spec.1
  preimage_map {G _} f := ObjectProperty.hom_ext _
    ((existsUnique_natTrans G.property.1 _).choose_spec.2 f.hom rfl).symm

/-- The ordinary p-divisible group over `π₀R` of a p-divisible group over `R`. -/
def ordinaryPart : (ObjectProperty.FullSubcategory (IsPDivisibleGroup R₀ p))ᵒᵖ ⥤
    PDivisibleGroupCat R₀ p :=
  haveI := (fullyFaithfulTorsionPoints R₀ p).full
  haveI := (fullyFaithfulTorsionPoints R₀ p).faithful
  Functor.essImage.liftFunctor ((ObjectProperty.ι _).op ⋙ familyPoints R₀ p) (torsionPoints R₀ p)
    fun F => F.unop.property.exists_iso

/-- The torsion points of the ordinary p-divisible group. -/
def ordinaryPartIso : ordinaryPart R₀ p ⋙ torsionPoints R₀ p ≅
    (ObjectProperty.ι (IsPDivisibleGroup R₀ p)).op ⋙ familyPoints R₀ p :=
  haveI := (fullyFaithfulTorsionPoints R₀ p).full
  haveI := (fullyFaithfulTorsionPoints R₀ p).faithful
  Functor.essImage.liftFunctorCompIso _ _ _

/-- A map of p-divisible groups over `R` is an equivalence if and only if it is an isomorphism of
the ordinary p-divisible groups over `π₀R`. -/
theorem isIso_map_ordinaryPart_iff
    {F F' : (ObjectProperty.FullSubcategory (IsPDivisibleGroup R₀ p))ᵒᵖ} (f : F ⟶ F') :
    IsIso ((ordinaryPart R₀ p).map f) ↔ pDivisibleGroupEquivalences R₀ p f := by
  have h := NatIso.isIso_map_iff (ordinaryPartIso R₀ p) f
  refine ⟨fun _ => ?_, fun hf => ?_⟩
  · have : IsIso ((familyPoints R₀ p).map f.unop.hom.op) :=
      h.1 (inferInstanceAs (IsIso ((torsionPoints R₀ p).map ((ordinaryPart R₀ p).map f))))
    exact isEquivalence_of_isIso_familyPoints (R₀ := R₀) f.unop.hom F'.unop.property.isFlat
      F.unop.property.isFlat
  · have : IsIso ((torsionPoints R₀ p).map ((ordinaryPart R₀ p).map f)) :=
      h.2 (isInvertedBy_familyPoints R₀ p f hf)
    exact (fullyFaithfulTorsionPoints R₀ p).isIso_of_isIso_map _

/-- The functions on the torsion subgroup schemes of an ordinary p-divisible group. -/
def torsionFunctions : PDivisibleGroupCat R₀ p ⥤
    (AddCommGrpCat.FinitePrimaryGroup.{u} ⟨p, Fact.out⟩ ⥤ CommAlgCat.{u} R₀.ring)ᵒᵖ :=
  Functor.essImage.liftFunctor (torsionPoints R₀ p) (mapsOutOf _ _) fun G => by
    obtain ⟨O, -, ⟨e⟩⟩ := exists_torsionAlgebras R₀ G
    exact ⟨op O, ⟨e.symm⟩⟩

/-- The torsion points from the functions. -/
def torsionFunctionsIso : torsionFunctions R₀ p ⋙ mapsOutOf _ _ ≅ torsionPoints R₀ p :=
  Functor.essImage.liftFunctorCompIso _ _ _

/-- The functions on the torsion of the ordinary p-divisible group are the path components. -/
def ordinaryPartFunctionsIso : ordinaryPart R₀ p ⋙ torsionFunctions R₀ p ≅
    (ObjectProperty.ι (IsPDivisibleGroup R₀ p)).op ⋙
      ((Functor.whiskeringRight _ _ _).obj (pathComponentsFunctor R₀)).op :=
  Functor.fullyFaithfulCancelRight (mapsOutOf _ _)
    (Functor.isoWhiskerLeft (ordinaryPart R₀ p) (torsionFunctionsIso R₀ p) ≪≫ ordinaryPartIso R₀ p)

end ComplementaryLemmas
