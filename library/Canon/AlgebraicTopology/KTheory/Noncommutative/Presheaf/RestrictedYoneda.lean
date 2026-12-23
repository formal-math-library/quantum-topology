import Canon.AlgebraicTopology.KTheory.Noncommutative.Presheaf.ExactFunctors

/-!
# Presheaves on small stable ∞-categories

The restricted Yoneda embeddings of `Cat^perf`, and the presheaves of K-theory.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial

noncomputable section

namespace ComplementaryLemmas

open SSet Opposite

variable (P : (catPerf.{u} : SSet.{u + 1}) _⦋0⦌ → Prop)

/-- The objects of `PerfCat` that satisfy `P` as objects of `Cat^perf`. -/
abbrev PerfCatOn : Type (u + 1) :=
  ObjectProperty.FullSubcategory fun B : PerfCat.{u} => P (toCatPerf.app (op ⦋0⦌) (.mk₀ B))

/-- Chains of exact functors between objects that satisfy `P`, in the full subcategory of `Cat^perf`
on these. -/
def toCatPerfOn : nerve (PerfCatOn P) ⟶ (fullSubcomplex (catPerf.{u} : SSet.{u + 1}) P) :=
  Subcomplex.lift (nerveMap (ObjectProperty.ι _) ≫ toCatPerf) <|
    InfinityCat.range_le_fullSubcomplex (P := {B | P B}) _ fun c => by
      let c' : ComposableArrows (PerfCatOn P) 0 := c
      have h : (nerveMap (ObjectProperty.ι _)).app (op ⦋0⦌) c = .mk₀ (c'.obj 0).obj :=
        ComposableArrows.ext₀ rfl
      exact (congrArg (fun x => P (toCatPerf.app (op ⦋0⦌) x)) h).mpr (c'.obj 0).property

variable {P}

/-- The restriction of a presheaf of spaces on objects of `Cat^perf` to the ordinary category of
exact functors between them. -/
def exactRestriction (F : (fullSubcomplex (catPerf.{u} : SSet.{u + 1}) P : SSet.{u + 1}).op ⟶
    kanComplexNerve.{u}) : nerve (PerfCatOn P)ᵒᵖ ⟶ kanComplexNerve.{u} :=
  (nerveOppositeIso _).hom ≫ opFunctor.map (toCatPerfOn P) ≫ F

/-- The presheaf of spaces `F` restricts to the functor `K` of exact functors, up to natural
equivalence. -/
def RestrictsTo (F : (fullSubcomplex (catPerf.{u} : SSet.{u + 1}) P : SSet.{u + 1}).op ⟶
      kanComplexNerve.{u})
    (K : PerfCat.{u}ᵒᵖ ⥤ ObjectProperty.FullSubcategory fun Y : SSet.{u} => KanComplex Y) : Prop :=
  InfinityCat.AreNaturallyEquivalent (exactRestriction F)
    (nerveMap ((ObjectProperty.ι _).op ⋙ K) ≫ CoherentNerve.ofNerve _)

end ComplementaryLemmas

namespace SSet

/-- The functor `Cat^perf ⟶ Pre(D)_*` to the pointed presheaves on a part `D` of `Cat^perf`: the
Yoneda embedding, restricted to `D`, with a base point in each of its values. -/
structure PointedRestrictedYoneda (D : (catPerf.{u} : SSet.{u + 1}).Subcomplex) where
  /-- The Yoneda embedding of `Cat^perf`. -/
  yoneda : YonedaEmbedding.{u} (catPerf.{u} : SSet.{u + 1})
  /-- The functor to pointed presheaves. -/
  toPointed : (catPerf.{u} : SSet.{u + 1}) ⟶ pointedPresheaves (D : SSet.{u + 1})
  /-- Without the base points it is the restricted Yoneda embedding. -/
  forget_toPointed : toPointed ≫ pointedPresheaves.forget _ =
    yoneda.yo ≫ (pre (opFunctor.map D.ι)).app kanComplexNerve.{u}

/-- The functor from `Cat^perf` to the pointed presheaves on its compact objects. -/
abbrev CompactPerfYoneda := PointedRestrictedYoneda catPerfCompact.{u}

/-- The functor from `Cat^perf` to the presheaves of spectra on a part `D` of it.  It takes the
suspension spectra of the pointed presheaves, which are spectrum objects of `Pre(D)_*`, and these
are compared with presheaves of spectra. -/
structure SpectralRestrictedYoneda (D : (catPerf.{u} : SSet.{u + 1}).Subcomplex) extends
    PointedRestrictedYoneda D where
  /-- The pointed presheaves form an ∞-category. -/
  quasicategory : (pointedPresheaves (D : SSet.{u + 1})).Quasicategory
  /-- Their spectrum objects form an ∞-category. -/
  quasicategory_stabilization :
    (stabilization (pointedPresheaves (D : SSet.{u + 1})) : SSet.{u + 1}).Quasicategory
  /-- The suspension spectra of pointed presheaves. -/
  sigma : @StabilizationAdjunction _ quasicategory quasicategory_stabilization
  /-- The comparison of the spectrum objects with the presheaves of spectra. -/
  comparison : (stabilization (pointedPresheaves (D : SSet.{u + 1})) : SSet.{u + 1}) ⟶
    spectralPresheaves (D : SSet.{u + 1})
  /-- The comparison is an equivalence. -/
  isWeakCategoricalEquivalence : IsWeakCategoricalEquivalence comparison
  /-- The comparison exchanges the arguments: the spaces of the spectrum at `B` are the values there
  of the presheaves in the spectrum object. -/
  comparison_map_ι : comparison ≫ (ihom _).map
      ((stabilization infinityCategoryOfPointedSpaces.{u}).ι ≫
        (ihom _).map (pointedObjectCategory.forget _)) = (stabilization _).ι ≫
    (ihom _).map (pointedPresheaves.forget _) ≫
      ihomSwap _ (D : SSet.{u + 1}).op kanComplexNerve.{u}

/-- The functor from `Cat^perf` to the presheaves of spectra on `D`. -/
def SpectralRestrictedYoneda.toSpectral {D : (catPerf.{u} : SSet.{u + 1}).Subcomplex}
    (ψ : SpectralRestrictedYoneda D) :
    (catPerf.{u} : SSet.{u + 1}) ⟶ spectralPresheaves (D : SSet.{u + 1}) :=
  ψ.toPointed ≫ (@StabilizationAdjunction.sigmaInftyPlus _ ψ.quasicategory
    ψ.quasicategory_stabilization ψ.sigma).hom ≫ ψ.comparison

/-- The functor from `Cat^perf` to the presheaves of spectra on its `κ`-compact objects. -/
abbrev CardinalPerfSpectralYoneda (κ : Cardinal.{u}) :=
  SpectralRestrictedYoneda (catPerfCardinalCompact κ)

/-- The presheaf `B ↦ |(S_•^∞ Fun^ex(B, Idem A))^iso|` of pointed spaces on the compact idempotent
complete small stable ∞-categories, for a small ∞-category `A` whose idempotent completion is
stable.  In the source `A` is stable, and then so is its idempotent completion (not proved here).

An exact functor `B' ⟶ B` acts by precomposition.  So the presheaf is compared, as a functor, with
the one that these spaces form on the ordinary category of exact functors.  The ∞-category of these
`B` is the localization of that ordinary category at the equivalences, so the comparison determines
the presheaf up to equivalence (not proved here either). -/
structure WaldhausenKTheoryPresheaf {A : SSet.{u}} (I : IdempotentCompletion A) where
  /-- The idempotent completion is stable. -/
  isStableCategory : IsStableCategory I.carrier
  /-- The presheaf of pointed spaces. -/
  obj : compactPerfPointedPresheaves.{u} _⦋0⦌
  /-- Its restriction to exact functors. -/
  restrictsTo : ComplementaryLemmas.RestrictsTo
    (homOfVertex ((pointedPresheaves.forget (catPerfCompact.{u} : SSet.{u + 1})).app _ obj))
    (ComplementaryLemmas.waldhausenSpaces isStableCategory)

/-- The presheaf `B ↦ K(Fun^ex(B, Idem A))` of spectra on the compact idempotent complete small
stable ∞-categories, for a small ∞-category `A` whose idempotent completion is stable.

The spaces of the K-theory spectrum are the realizations of the iterated `S`-constructions, and each
of them is compared as a functor of `B`.  They are connected, so the spectra are connective.  And
finite products of these `B` are also coproducts, so a presheaf of connective spectra that takes
them to products is determined by its presheaf of infinite loop spaces alone, without their
structure maps (not proved here). -/
structure KTheoryPresheaf {A : SSet.{u}} (I : IdempotentCompletion A) where
  /-- The idempotent completion is stable. -/
  isStableCategory : IsStableCategory I.carrier
  /-- The presheaf of spectra. -/
  obj : (spectralPresheaves (catPerfCompact.{u} : SSet.{u + 1})) _⦋0⦌
  /-- The presheaves of its spaces, restricted to exact functors. -/
  restrictsTo (q : ℕ) : ComplementaryLemmas.RestrictsTo
    (homOfVertex obj ≫ stabilizationEval infinityCategoryOfPointedSpaces.{u} (q + 1) ≫
      pointedObjectCategory.forget infinityCategoryOfSpaces.{u})
    (ComplementaryLemmas.deloopedSpaces isStableCategory (q + 1))

end SSet
