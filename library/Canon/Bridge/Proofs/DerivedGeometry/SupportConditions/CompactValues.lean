import Canon.Bridge.Proofs.DerivedGeometry.SupportConditions.SupportedHomTransport
import Canon.Bridge.Proofs.DerivedGeometry.SupportConditions.ThetaExact
import Canon.Bridge.Proofs.InfinityCat.FreeSections.CompactRestriction
import Canon.Lemmas.DerivedGeometry.StructureSheaf
import Canon.Lemmas.InfinityCat.Stable.StableIso

/-!
# Compact values of the restriction of supported coherent sheaves

Let restriction of coCartesian sections of a fibrewise Ind-completion of the supported coherent
modules along a semisimplicial diagram of levels be fully faithful, the rings of the levels
forming an admissible nerve.  Then the restriction of every supported coherent sheaf is compact:
its values are compact, and the maps from them to those of any section are cartesian modules over
the nerve.

See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, Section 7.2 and Proposition 9.2.6.

## Main results

* `DerivedGeometry.Prestack.isCardinalCompact_of_supportedLevels`
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
open CategoryTheory.Limits (pullback)
open SSet.Truncated (HomotopyCategory)
open InfinityCat.SegalFibration (mapHo)
open InfinityCat.FreeSections
open DerivedGeometry.SupportConditions (sectionMap IsAdmissible NerveModule)
open scoped Cardinal

noncomputable section

namespace InfinityCat

variable {S Z : SSet.{u}} {q : Z ⟶ S}

/-- A coCartesian section over a point is a section. -/
theorem homVertexEquiv_symm_comp_eq_id
    (x : (coCartesianSections q (fst S (Δ[0] : SSet.{u})) : SSet.{u}) _⦋0⦌) :
    (homVertexEquiv S Z).symm x.1.1 ≫ q = 𝟙 S := by
  refine (homVertexEquiv_symm_map_app q x.1.1).symm.trans ?_
  refine (congrArg (homVertexEquiv S S).symm x.2.1).trans ?_
  refine (homVertexEquiv_symm_app_eq_lift_comp_uncurry
    (MonoidalClosed.curry (fst S (Δ[0] : SSet.{u}))) x.1.2).trans ?_
  rw [MonoidalClosed.uncurry_curry, lift_fst]

/-- The restriction of a coCartesian section to a diagram lies over it. -/
theorem comp_homVertexEquiv_symm_comp_eq {K : SSet.{u}} (j : K ⟶ S)
    (x : (coCartesianSections q (fst S (Δ[0] : SSet.{u})) : SSet.{u}) _⦋0⦌) :
    (j ≫ (homVertexEquiv S Z).symm x.1.1) ≫ q = j := by
  rw [Category.assoc, homVertexEquiv_symm_comp_eq_id, Category.comp_id]

end InfinityCat

namespace DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k] {Y : Prestack k} {N : SupportCondition Y}
  {D : Type (u + 1)} [Category.{u + 1} D] {j : nerve D ⟶ (smoothPoints Y : SSet.{u + 1})}
  (hN : IsConicalSupportCondition Y N)
  (hnoeth : ∀ y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌, IsNoetherianRing
    (CommDGAlgCat.zeroHomology (algebraOf ((smoothPoints.algebra Y).app _ y)).1))
  (hfin : ∀ (y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌) (m : ℤ),
    (DGModule.self (algebraOf ((smoothPoints.algebra Y).app _ y)).1.obj).HasFiniteHomology m)
  (hrel : ∀ (y y' : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌) (f : SSet.Edge y y')
    (φ : (algebraOf ((smoothPoints.algebra Y).app _ y)).1 ⟶
      (algebraOf ((smoothPoints.algebra Y).app _ y')).1),
    (algebraEdge φ).edge = (smoothPoints.algebra Y).app _ f.edge →
      Function.Bijective (DG.tangentClassMap φ))
  {Z : SSet.{u + 1}} {q : Z ⟶ (smoothPoints Y : SSet.{u + 1})}
  {i : (supportedModules Y N : SSet.{u + 1}) ⟶ Z}
  (hi : IsFibrewiseIndCompletion.{u} (supportedModulesProj Y N) q i)
  [Quasicategory (smoothPoints Y : SSet.{u + 1})]
  {U : FintypeCat.{0} ⥤ CommRingCat.{u}} {m : ℕ} (hU : IsAdmissible U m)
  {pt : ∀ (S : FintypeCat.{0}) [Nonempty S], D}
  {arr : ∀ {S T : FintypeCat.{0}} [Nonempty S] [Nonempty T] (g : S ⟶ T),
    Function.Injective g → (pt S ⟶ pt T)}
  (harr : ∀ {S T R : FintypeCat.{0}} [Nonempty S] [Nonempty T] [Nonempty R] (g : S ⟶ T)
    (g' : T ⟶ R) (hg : Function.Injective g) (hg' : Function.Injective g')
    (h : Function.Injective (g ≫ g')), arr (g ≫ g') h = arr g hg ≫ arr g' hg')
  (ρ : ∀ (S : FintypeCat.{0}) [Nonempty S],
    U.obj S ≃+* CommDGAlgCat.zeroHomology (levelAlgebra j (pt S)).1)
  (hρ : ∀ {S T : FintypeCat.{0}} [Nonempty S] [Nonempty T] (g : S ⟶ T)
    (hg : Function.Injective g) (φ : (levelAlgebra j (pt S)).1 ⟶ (levelAlgebra j (pt T)).1),
    (algebraEdge φ).edge =
        (smoothPoints.algebra Y).app _ (j.app _ (nerve.edgeMk (arr g hg)).edge) →
      ∀ r, ρ T (U.map g r) = (CommDGAlgCat.zeroHomologyMap φ).toRingHom (ρ S r))
  {B : Type (u + 1)} [Category.{0} B] {φ : (nerve B : SSet.{u + 1}) ⟶ nerve D} {e : B ⥤ D}
  (hφ₀ : ∀ b, φ.app (op ⦋0⦌) (nerveEquiv.symm b) = nerveEquiv.symm (e.obj b))
  (hφ₁ : ∀ {c d : B} (θ : c ⟶ d),
    φ.app (op ⦋1⦌) (nerve.edgeMk θ).edge = (nerve.edgeMk (e.map θ)).edge)
  [Quasicategory (coCartesianSections q (fst (smoothPoints Y : SSet.{u + 1}) Δ[0]) :
    SSet.{u + 1})]
  [Quasicategory (coCartesianSections q
    ((φ ≫ j) ▷ Δ[0] ≫ fst (smoothPoints Y : SSet.{u + 1}) Δ[0]) : SSet.{u + 1})]

include hN hnoeth hfin hrel hi hU harr hρ hφ₀ hφ₁ in
/-- **The restriction of a supported coherent sheaf is compact.** -/
theorem isCardinalCompact_of_supportedLevels
    {Θ : (supportedCoherent Y N : SSet.{u + 1}) ⟶
      (coCartesianSections q (fst (smoothPoints Y : SSet.{u + 1}) Δ[0]) : SSet.{u + 1})}
    (hΘ : Θ ≫ (coCartesianSections q (fst (smoothPoints Y : SSet.{u + 1}) Δ[0])).ι ≫ fst _ _ =
      MonoidalClosed.curry (supportedRestriction Y N ≫ i))
    (hres : Quasicategory.IsFullyFaithful
      (coCartesianSectionsRestrict q (fst (smoothPoints Y : SSet.{u + 1}) Δ[0]) (φ ≫ j)))
    (Δ' : SemiSimplexCategory ⥤ B) [Δ'.Full] [Δ'.Faithful]
    (hΔ : ∀ b, ∃ n : ℕ, Δ'.obj ⦋n⦌ₛ = b) (hfinB : ∀ (n : ℕ) d, Finite (Δ'.obj ⦋n⦌ₛ ⟶ d))
    (hb : ∀ n : ℕ, e.obj (Δ'.obj ⦋n⦌ₛ) = pt (FintypeCat.ofSimplex.obj ⦋n⦌))
    (hcoface : ∀ (n : ℕ) (i : Fin (n + 2)), e.map (Δ'.map (SemiSimplexCategory.semiFace i)) =
      eqToHom (hb n) ≫ arr (FintypeCat.ofSimplex.map (SimplexCategory.δ i))
        (injective_ofSimplex_δ i) ≫ eqToHom (hb (n + 1)).symm)
    (a : (supportedCoherent Y N : SSet.{u + 1}) _⦋0⦌) :
    SSet.IsCardinalCompact.{u} ℵ₀ (Θ.app _ a) := by
  have hst : ∀ y, IsStableCategory
      (InfinityCat.fibre (supportedModulesProj Y N) y : SSet.{u + 1}) :=
    fun y => have := hnoeth y; isStableCategory_supportedModulesFibre
  have hsmall := exists_small_equivalence_supportedModules Y N
  have hex : ∀ {s t : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌} (f : SSet.Edge s t), ∃ F,
      IsAssociatedFunctor (supportedModulesProj Y N) f F ∧ SSet.IsRightExact F := fun f =>
    let ⟨F, hF⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hi.1 f
    ⟨F, hF, isRightExact_supportedModulesTransport hN hnoeth hfin hrel hF⟩
  have hq := hi.2.1
  have := hq.1
  have sq := IsPullback.of_hasPullback q (φ ≫ j)
  have hp : IsCoCartesianFibration (pullback.snd q (φ ≫ j)) := hq.of_isPullback sq
  have := hp.1
  have : Quasicategory (sectionsIn (pullback.snd q (φ ≫ j)) Set.univ : SSet.{u + 1}) :=
    quasicategory_fullSections_of_quasicategory
  have hq' : ∀ y, IsStableCategory (InfinityCat.fibre q y : SSet.{u + 1}) := fun y =>
    (hi.isStableCategory_isPresentable_fibre hst hsmall y).1
  have hp' : ∀ b, IsStableCategory
      (InfinityCat.fibre (pullback.snd q (φ ≫ j)) (nerveEquiv.symm b) : SSet.{u + 1}) :=
    fun b => isStableCategory_of_iso (levelFibreIso hφ₀ b).symm (hq' _)
  let : ∀ d : D, Preadditive ((truncation 2).obj (InfinityCat.fibre q
      (j.app _ (nerveEquiv.symm d)) : SSet.{u + 1})).HomotopyCategory :=
    fun _ => indFibrePreadditive hnoeth hi _
  let : ∀ b : B, Preadditive ((truncation 2).obj (InfinityCat.fibre (pullback.snd q (φ ≫ j))
      (nerveEquiv.symm b) : SSet.{u + 1})).HomotopyCategory :=
    fun b => hoPreadditive (hp' b)
  have hadd : ∀ b : B, (mapHo (levelFibreIso (q := q) (j := j) hφ₀ b).hom).Additive := fun b => by
    obtain ⟨-, _, hps⟩ :=
      hi.isStableCategory_isPresentable_fibre hst hsmall (j.app _ (nerveEquiv.symm (e.obj b)))
    have := (hp' b).quasicategory
    exact additive_mapHo_of_preservesDiscrete.{u} (hp' b) (hq' _)
      ((isEquivalence_of_isIso_map (levelFibreIso hφ₀ b).hom).isPresentable_iff.2 hps).1
      fun S _ => preservesColimitsOfShape_of_isIso (levelFibreIso hφ₀ b).hom
  obtain ⟨v, hv, hval, hcoc, hsec⟩ := exists_restriction_sectionsIn hq (φ ≫ j) hres
  -- the values
  have hvals : ∀ y, ∃ b : (InfinityCat.fibre (supportedModulesProj Y N) y : SSet.{u + 1}) _⦋0⦌,
      (coCartesianSectionsEval q (fst (smoothPoints Y : SSet.{u + 1}) Δ[0]) y).app _
        (Θ.app _ a) = i.app _ b.1 := fun y =>
    ⟨(supportedRestrictionAt N y).app _ a,
      congrArg (fun ψ : (supportedCoherent Y N : SSet.{u + 1}) ⟶ Z => ψ.app _ a)
        (coCartesianSectionsEval_of_restriction_eq N y hΘ)⟩
  let x := Θ.app (op ⦋0⦌) a
  let σ : ((coCartesianSections q (fst (smoothPoints Y : SSet.{u + 1}) Δ[0]) :
      SSet.{u + 1}) _⦋0⦌) → (nerve D ⟶ Z) := fun y =>
    j ≫ (homVertexEquiv (smoothPoints Y : SSet.{u + 1}) Z).symm y.1.1
  have hσ : ∀ y, σ y ≫ q = j := fun y => comp_homVertexEquiv_symm_comp_eq j y
  have hσc : ∀ y {d d' : D} (l : d ⟶ d'),
      IsCoCartesianEdge q ((σ y).app _ (nerve.edgeMk l).edge) := fun y _ _ l =>
    (vertex_mem_fullSubcomplex_iff _).1 y.2.2 (j.app _ (nerve.edgeMk l).edge)
  have hx : ∀ d, ∃ b, Nonempty (nerveSectionObj (σ x) (hσ x) d ≅
      HomotopyCategory.mk ((fibreMap i hi.2.2.2.1.choose _).app (op ⦋0⦌) b)) := fun d => by
    obtain ⟨b, hb'⟩ := hvals (j.app _ (nerveEquiv.symm d))
    refine ⟨b, ⟨eqToIso (congrArg (HomotopyCategory.mk (V := (truncation 2).obj
      (InfinityCat.fibre q (j.app _ (nerveEquiv.symm d)) : SSet.{u + 1}))) (Subtype.ext ?_))⟩⟩
    exact (coCartesianSectionsEval_app_vertex _ _ _ x).symm.trans hb'
  refine isCardinalCompact_of_restriction hq (φ ≫ j)
    (fun s => (hi.isStableCategory_isPresentable_fibre hst hsmall s).2)
    (fun s t f T hT => hi.preservesSmallColimits_transport hst hsmall hex hT) hq'
    (hi.isStableCategory_coCartesianSections hst hsmall hex (Category.comp_id _).symm)
    Δ' hΔ hfinB hv hval (hcoc x) (fun n c hc => ?_) hU fun y => ?_
  · obtain ⟨b, hb'⟩ := hvals ((φ ≫ j).app _ (nerveEquiv.symm (Δ'.obj ⦋n⦌ₛ)))
    obtain ⟨-, -, -, ⟨h, hind⟩, -⟩ := id hi
    obtain ⟨_, _, -, -, hcpt, -⟩ := hind ((φ ≫ j).app _ (nerveEquiv.symm (Δ'.obj ⦋n⦌ₛ)))
    have hcb : c = (fibreMap i h _).app _ b := Subtype.ext (hc.trans hb')
    exact hcb ▸ hcpt b
  · obtain ⟨eH, heH⟩ := exists_addEquiv_supportedHomSystem hN hnoeth hfin hrel hi (hσ x) (hσ y)
      (hσc x) (hσc y) hx U harr ρ hρ
    obtain ⟨M, hM, E, hE⟩ := exists_nerveModule_transportMap hφ₀ hadd hφ₁ (hσ x) (hσ y) (hσc x)
      (x := v.app _ x) (y := v.app _ y) ((hsec x).trans (Category.assoc _ _ _))
      ((hsec y).trans (Category.assoc _ _ _))
      (fun θ => isStronglyCocartesian_valueArrows _ Set.univ
        (fun {_ _} θ => hcoc x (nerve.edgeMk θ).edge) θ)
      _ eH heH (fun n : ℕ => Δ'.obj ⦋n⦌ₛ) hb (fun n i => Δ'.map (SemiSimplexCategory.semiFace i))
      hcoface
    refine ⟨M, hM, E, fun n z => ?_⟩
    let W : FintypeCat.{0} ⥤ AddCommGrpCat.{u} := (NerveModule.underlying U).obj M
    let ev : (W.obj (FintypeCat.ofSimplex.obj ⦋n⦌) ⟶ W.obj (FintypeCat.ofSimplex.obj ⦋n + 1⦌)) →+
        _ := AddMonoidHom.mk' (fun f => E (n + 1) (f.hom z)) fun f g => map_add _ _ _
    refine (congrArg ev (FintypeCat.cochains_obj_d W n)).trans ((map_sum ev _ _).trans ?_)
    exact Finset.sum_congr rfl fun i _ => (map_zsmul ev _ _).trans (congrArg _ (hE n i z))

end DerivedGeometry.Prestack
