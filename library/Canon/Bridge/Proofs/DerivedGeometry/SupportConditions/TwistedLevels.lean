import Canon.Bridge.Proofs.DerivedGeometry.SupportConditions.CompactValues
import Canon.Bridge.Proofs.DerivedGeometry.SupportConditions.OrthogonalModules
import Canon.Bridge.Proofs.DerivedGeometry.SupportConditions.TwistModules
import Canon.Bridge.Proofs.DerivedGeometry.SupportConditions.TwistSources
import Canon.Bridge.Proofs.InfinityCat.FreeSections.CompactRestriction
import Canon.Bridge.Proofs.InfinityCat.FreeSections.TwistVanishing
import Canon.Lemmas.DerivedGeometry.ArtinStack.QuasiSmooth

/-!
# Orthogonality from twists along the levels of an atlas

Along the levels of the semisimplices of an atlas let twists of a supported coherent sheaf by a
system exhausting the functions pushed forward from the point come with evaluations and forms.
A section receiving nothing from the supported coherent sheaves is then orthogonal to the value of
the sheaf at level `0`: the modules of maps of values are those of the levels and the vanishing
in all degrees comes from exactness.

See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, Proposition 9.2.6.

## Main results

* `DerivedGeometry.Prestack.isOrthogonalModule_of_twisted_values`
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
open SSet.Truncated (HomotopyCategory)
open InfinityCat.SegalFibration (mapHo)
open InfinityCat.FreeSections
open InfinityFoundations
open DerivedGeometry.tuplePower
open DerivedGeometry.SupportConditions (IsAdmissible NerveModule)
open DerivedGeometry.SupportConditions.NerveModule (eval transition)
open FintypeCat (appendRight inlHom ofSimplex)

attribute [local instance] uliftCategory

noncomputable section

namespace InfinityCat

/-- The functor of an isomorphism of simplicial sets is full. -/
theorem full_mapHo_of_iso {A B : SSet.{u}} (e : A ≅ B) : (mapHo e.hom).Full := by
  have hid : ∀ {A B : SSet.{u}} (f : A ⟶ B) (g : B ⟶ A), f ≫ g = 𝟙 A →
      mapHo f ⋙ mapHo g = 𝟭 _ := fun f g h => by
    rw [← InfinityCat.SegalFibration.mapHo_comp, h]
    exact HomotopyCategory.functor_ext (fun _ => rfl) fun _ _ _ =>
      ((Category.id_comp _).trans (Category.comp_id _)).symm
  exact (CategoryTheory.Equivalence.mk (mapHo e.hom) (mapHo e.inv)
    (eqToIso (hid _ _ e.hom_inv_id).symm) (eqToIso (hid _ _ e.inv_hom_id))).full_functor

end InfinityCat

namespace DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k] {Y : Prestack k} {N : SupportCondition Y}
  (hY : IsQuasiSmoothStack Y) (hN : IsConicalSupportCondition Y N) {Z : SSet.{u + 1}}
  {q : Z ⟶ (smoothPoints Y : SSet.{u + 1})} [InnerFibration q]
  {i : (supportedModules Y N : SSet.{u + 1}) ⟶ Z}
  (hi : IsFibrewiseIndCompletion.{u} (supportedModulesProj Y N) q i)
  [Quasicategory (smoothPoints Y : SSet.{u + 1})]
  [Quasicategory (supportedCoherent Y N : SSet.{u + 1})]
  [Quasicategory (coCartesianSections q (fst (smoothPoints Y : SSet.{u + 1}) Δ[0]) :
    SSet.{u + 1})]
  (j : (nerve InjectiveIndex.{u} : SSet.{u + 1}) ⟶ (smoothPoints Y : SSet.{u + 1}))
  [InnerFibration (Limits.pullback.snd q (semiLevels.{u} ≫ j))]
  [Quasicategory (sectionsIn (Limits.pullback.snd q (semiLevels.{u} ≫ j)) Set.univ :
    SSet.{u + 1})]
  [∀ b : ULift.{u + 1} SemiSimplexCategory, Preadditive ((truncation 2).obj
    (InfinityCat.fibre (Limits.pullback.snd q (semiLevels.{u} ≫ j)) (nerveEquiv.symm b) :
      SSet.{u + 1})).HomotopyCategory]
  (hadd : letI : ∀ d, Preadditive ((truncation 2).obj (InfinityCat.fibre q
        (j.app _ (nerveEquiv.symm d)) : SSet.{u + 1})).HomotopyCategory :=
      fun _ => indFibrePreadditive (fun y => (noetherian_isCoherent_smoothPoints hY y).1) hi _
    ∀ b : ULift.{u + 1} SemiSimplexCategory,
      (mapHo (levelFibreIso (q := q) (j := j) semiLevels_app_vertex b).hom).Additive)
  {Θ : (supportedCoherent Y N : SSet.{u + 1}) ⟶
    (coCartesianSections q (fst (smoothPoints Y : SSet.{u + 1}) Δ[0]) : SSet.{u + 1})}
  (hΘ : Θ ≫ (coCartesianSections q (fst (smoothPoints Y : SSet.{u + 1}) Δ[0])).ι ≫ fst _ _ =
    MonoidalClosed.curry (supportedRestriction Y N ≫ i))
  {v : (coCartesianSections q (fst (smoothPoints Y : SSet.{u + 1}) Δ[0]) : SSet.{u + 1}) ⟶
    sectionsIn (Limits.pullback.snd q (semiLevels.{u} ≫ j)) Set.univ}
  (hv : Quasicategory.IsFullyFaithful v)
  (hval : ∀ b : ULift.{u + 1} SemiSimplexCategory,
    v ≫ value (Limits.pullback.snd q (semiLevels.{u} ≫ j)) Set.univ b ≫
      (fibreIsoOfIsPullback (IsPullback.of_hasPullback q (semiLevels.{u} ≫ j))
        (nerveEquiv.symm b)).hom ≫
        (InfinityCat.fibre q ((semiLevels.{u} ≫ j).app _ (nerveEquiv.symm b))).ι =
    coCartesianSectionsEval q (fst (smoothPoints Y : SSet.{u + 1}) Δ[0])
      ((semiLevels.{u} ≫ j).app _ (nerveEquiv.symm b)))
  (hcoc : ∀ (w : (coCartesianSections q (fst (smoothPoints Y : SSet.{u + 1}) Δ[0]) :
      SSet.{u + 1}) _⦋0⦌) (θ : (nerve (ULift.{u + 1} SemiSimplexCategory)) _⦋1⦌),
    IsCoCartesianEdge (Limits.pullback.snd q (semiLevels.{u} ≫ j))
      (((homVertexEquiv _ (Limits.pullback q (semiLevels.{u} ≫ j))).symm
        (v.app _ w).1).app _ θ))
  (hsec : ∀ w : (coCartesianSections q (fst (smoothPoints Y : SSet.{u + 1}) Δ[0]) :
      SSet.{u + 1}) _⦋0⦌,
    (homVertexEquiv _ (Limits.pullback q (semiLevels.{u} ≫ j))).symm (v.app _ w).1 ≫
        Limits.pullback.fst q (semiLevels.{u} ≫ j) =
      (semiLevels.{u} ≫ j) ≫ (homVertexEquiv (smoothPoints Y : SSet.{u + 1}) Z).symm w.1.1)
  {R : FintypeCat.{0} ⥤ CommRingCat.{u}}
  (ρ : ∀ (S : FintypeCat.{0}) [Nonempty S],
    R.obj S ≃+* CommDGAlgCat.zeroHomology (levelAlgebra j (pointIndex S)).1)
  (hρ : ∀ {S T : FintypeCat.{0}} [Nonempty S] [Nonempty T] (g : S ⟶ T)
    (hg : Function.Injective g)
    (φ : (levelAlgebra j (pointIndex S)).1 ⟶ (levelAlgebra j (pointIndex T)).1),
    (algebraEdge φ).edge =
        (smoothPoints.algebra Y).app _ (j.app _ (nerve.edgeMk (pointIndexHom g hg)).edge) →
      ∀ c, ρ T (R.map g c) = CommDGAlgCat.zeroHomologyMap φ (ρ S c))
  {U : FintypeCat.{0} ⥤ CommRingCat.{u}} {d₀ : ℕ} (hU : IsAdmissible U d₀)
  (τ : ∀ (S : FintypeCat.{0}) [Nonempty S], U.obj S →+* R.obj S)
  (hτ : ∀ {S T : FintypeCat.{0}} [Nonempty S] [Nonempty T] (g : S ⟶ T), Function.Injective g →
    IsPushout (U.map g) (CommRingCat.ofHom (τ S)) (CommRingCat.ofHom (τ T)) (R.map g))

set_option maxHeartbeats 600000 in -- the long statement over the pulled back family
include hY hN hi hadd hΘ hv hval hcoc hsec hρ hU hτ in
/-- **Orthogonality to the values from twists along the levels.** -/
theorem isOrthogonalModule_of_twisted_values {ι : Type u} [Preorder ι] [IsDirectedOrder ι]
    [Nonempty ι] (V : ι ⥤ NerveModule U)
    (hV : ∀ a (S : FintypeCat.{0}), S →
      Module.FinitePresentation (U.obj S) ((eval U S).obj (V.obj a)))
    (p : ∀ a (S : FintypeCat.{0}),
      (eval U S).obj (V.obj a) →+ U.obj ((appendRight FintypeCat.point).obj S))
    (hp : ∀ a S (r : U.obj S) t, p a S (r • t) = U.map (inlHom S FintypeCat.point) r * p a S t)
    (hpθ : ∀ a {S S' : FintypeCat.{0}} (f : S ⟶ S') t,
      p a S' (transition (V.obj a) f t) = U.map ((appendRight FintypeCat.point).map f) (p a S t))
    (hpt : ∀ {a b} (h : a ≤ b) S t, p b S ((eval U S).map (V.map (homOfLE h)) t) = p a S t)
    (hinj : ∀ a S, Function.Injective (p a S))
    (hunion : ∀ (S : FintypeCat.{0}), S → ∀ c, ∃ a t, p a S t = c)
    (x : (supportedCoherent Y N : SSet.{u + 1}) _⦋0⦌)
    (z : ι → (supportedCoherent Y N : SSet.{u + 1}) _⦋0⦌)
    (zmap : ∀ {a b : ι}, a ≤ b → (hoObj (z b) ⟶ hoObj (z a)))
    (hzid : ∀ a, zmap (le_refl a) = 𝟙 _)
    (hzcomp : ∀ {a b c} (h : a ≤ b) (h' : b ≤ c), zmap h' ≫ zmap h = zmap (h.trans h'))
    (σ : ∀ n : ℕ, U.obj (ofSimplex.obj ⦋n⦌) →
      End ((mapHo (value (Limits.pullback.snd q (semiLevels.{u} ≫ j)) Set.univ
        (ULift.up ⦋n⦌ₛ : ULift.{u + 1} SemiSimplexCategory))).obj
          (HomotopyCategory.mk (v.app _ (Θ.app _ x)))))
    (hσ : letI : ∀ d, Preadditive ((truncation 2).obj (InfinityCat.fibre q
          (j.app _ (nerveEquiv.symm d)) : SSet.{u + 1})).HomotopyCategory :=
        fun _ => indFibrePreadditive (fun y => (noetherian_isCoherent_smoothPoints hY y).1) hi _
      ∀ (n : ℕ) (M : SemifreeModule
          (levelAlgebra j (pointIndex (ofSimplex.obj ⦋n⦌))).1.obj)
        (hM : IsSupportedPair j N (pointIndex (ofSimplex.obj ⦋n⦌)) ⟨_, M⟩)
        (c : nerveSectionObj (j ≫ (homVertexEquiv (smoothPoints Y : SSet.{u + 1}) Z).symm
            (Θ.app _ x).1.1) (comp_homVertexEquiv_symm_comp_eq j _)
            (pointIndex (ofSimplex.obj ⦋n⦌)) ≅
          pairValue hi.2.2.2.1.choose hM) (r : U.obj (ofSimplex.obj ⦋n⦌)),
        eqToHom (congrArg hoObj (levelFibreIso_value semiLevels_app_vertex
            (comp_homVertexEquiv_symm_comp_eq j _)
            ((hsec (Θ.app _ x)).trans (Category.assoc _ _ _)) (ULift.up ⦋n⦌ₛ))).symm ≫
          (mapHo (levelFibreIso (q := q) (j := j) semiLevels_app_vertex
            (ULift.up ⦋n⦌ₛ : ULift.{u + 1} SemiSimplexCategory)).hom).map (σ n r) ≫
          eqToHom (congrArg hoObj (levelFibreIso_value semiLevels_app_vertex
            (comp_homVertexEquiv_symm_comp_eq j _)
            ((hsec (Θ.app _ x)).trans (Category.assoc _ _ _)) (ULift.up ⦋n⦌ₛ))) =
        c.conjScalars (pairScalars hi.2.2.2.1.choose hM hi.2.2.2.1.choose_spec) (ρ _ (τ _ r)))
    (κ : ∀ a (n : ℕ), (eval U (ofSimplex.obj ⦋n⦌)).obj (V.obj a) →+
      ((mapHo (value (Limits.pullback.snd q (semiLevels.{u} ≫ j)) Set.univ
          (ULift.up ⦋n⦌ₛ : ULift.{u + 1} SemiSimplexCategory))).obj
            (HomotopyCategory.mk (v.app _ (Θ.app _ (z a)))) ⟶
        (mapHo (value (Limits.pullback.snd q (semiLevels.{u} ≫ j)) Set.univ
          (ULift.up ⦋n⦌ₛ : ULift.{u + 1} SemiSimplexCategory))).obj
            (HomotopyCategory.mk (v.app _ (Θ.app _ x)))))
    (hκσ : ∀ a n (r : U.obj (ofSimplex.obj ⦋n⦌)) t, κ a n (r • t) = κ a n t ≫ σ n r)
    (hκT : ∀ {a b} (h : a ≤ b) n t,
      (mapHo (value (Limits.pullback.snd q (semiLevels.{u} ≫ j)) Set.univ
          (ULift.up ⦋n⦌ₛ : ULift.{u + 1} SemiSimplexCategory))).map
            ((mapHo v).map ((mapHo Θ).map (zmap h))) ≫ κ a n t =
        κ b n ((eval U _).map (V.map (homOfLE h)) t))
    (hκθ : ∀ a n (l : Fin (n + 2)) t,
      (valueArrows (Limits.pullback.snd q (semiLevels.{u} ≫ j)) Set.univ).transportMap
          (isFibreModel_fibreι _)
          (fun θ => isStronglyCocartesian_valueArrows _ Set.univ
            (fun {_ _} θ => hcoc (Θ.app _ (z a)) (nerve.edgeMk θ).edge) θ)
          ((ULift.upFunctor : SemiSimplexCategory ⥤ ULift.{u + 1} SemiSimplexCategory).map
            (SemiSimplexCategory.semiFace l)) _ (κ a n t) =
        κ a (n + 1) (transition (V.obj a) (ofSimplex.map (SimplexCategory.δ l)) t))
    (φ : ∀ a (n : ℕ), ((eval U (ofSimplex.obj ⦋n⦌)).obj (V.obj a) →ₗ[U.obj (ofSimplex.obj ⦋n⦌)]
        U.obj (ofSimplex.obj ⦋n⦌)) →
      ((mapHo (value (Limits.pullback.snd q (semiLevels.{u} ≫ j)) Set.univ
          (ULift.up ⦋n⦌ₛ : ULift.{u + 1} SemiSimplexCategory))).obj
            (HomotopyCategory.mk (v.app _ (Θ.app _ x))) ⟶
        (mapHo (value (Limits.pullback.snd q (semiLevels.{u} ≫ j)) Set.univ
          (ULift.up ⦋n⦌ₛ : ULift.{u + 1} SemiSimplexCategory))).obj
            (HomotopyCategory.mk (v.app _ (Θ.app _ (z a))))))
    (hφ : ∀ a n f t, φ a n f ≫ κ a n t = σ n (f t))
    (hφsum : ∀ {a b} (h : a ≤ b) (n m : ℕ)
      (f : Fin m → ((eval U (ofSimplex.obj ⦋n⦌)).obj (V.obj a) →ₗ[U.obj (ofSimplex.obj ⦋n⦌)]
        U.obj (ofSimplex.obj ⦋n⦌)))
      (g : Fin m → (eval U (ofSimplex.obj ⦋n⦌)).obj (V.obj b)),
      (∀ t, (eval U _).map (V.map (homOfLE h)) t = ∑ l, f l t • g l) →
        (mapHo (value (Limits.pullback.snd q (semiLevels.{u} ≫ j)) Set.univ
            (ULift.up ⦋n⦌ₛ : ULift.{u + 1} SemiSimplexCategory))).map
              ((mapHo v).map ((mapHo Θ).map (zmap h))) =
          ∑ l, κ b n (g l) ≫ φ a n (f l))
    (G : (coCartesianSections q (fst (smoothPoints Y : SSet.{u + 1}) Δ[0]) : SSet.{u + 1}) _⦋0⦌)
    (hG : ∀ a, Subsingleton (hoObj (Θ.app (op ⦋0⦌) a) ⟶ hoObj G))
    (y₀ : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌)
    (hy₀ : (semiLevels.{u} ≫ j).app (op ⦋0⦌) (nerveEquiv.symm
      (ULift.up ⦋0⦌ₛ : ULift.{u + 1} SemiSimplexCategory)) = y₀)
    (x₀ : (InfinityCat.fibre q y₀ : SSet.{u + 1}) _⦋0⦌)
    (hx₀ : x₀.1 = (coCartesianSectionsEval q (fst (smoothPoints Y : SSet.{u + 1}) Δ[0])
      y₀).app _ G)
    (M : SemifreeModule (algebraOf ((smoothPoints.algebra Y).app _ y₀)).1.obj)
    (hM : sectionValue Y x.1 y₀.1 = tupleVertex (oneTuple _ M)) :
    IsOrthogonalModule hi y₀ x₀ M := by
  -- the standing facts
  have hnoeth := fun y => (noetherian_isCoherent_smoothPoints hY y).1
  have hfin := fun y => (noetherian_isCoherent_smoothPoints hY y).2.2
  have hrel : ∀ (y y' : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌) (f : SSet.Edge y y')
      (φ : (algebraOf ((smoothPoints.algebra Y).app _ y)).1 ⟶
        (algebraOf ((smoothPoints.algebra Y).app _ y')).1),
      (algebraEdge φ).edge = (smoothPoints.algebra Y).app _ f.edge →
        Function.Bijective (DG.tangentClassMap φ) := fun _ _ f φ hφ =>
    tangentClassMap_bijective_of_smoothPoints Y
      (finiteType_zeroHomology_smoothPoints hY.2.1) hY.isQuasiSmoothAlgebra f φ hφ
  have hst : ∀ y, IsStableCategory
      (InfinityCat.fibre (supportedModulesProj Y N) y : SSet.{u + 1}) :=
    fun y => have := hnoeth y; isStableCategory_supportedModulesFibre
  have hsmall := exists_small_equivalence_supportedModules Y N
  have hex : ∀ {s t : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌} (f : SSet.Edge s t), ∃ F,
      IsAssociatedFunctor (supportedModulesProj Y N) f F ∧ SSet.IsRightExact F := fun f =>
    let ⟨F, hF⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hi.1 f
    ⟨F, hF, isRightExact_supportedModulesTransport hN hnoeth hfin hrel hF⟩
  have hq := hi.2.1
  have hq' : ∀ y, IsStableCategory (InfinityCat.fibre q y : SSet.{u + 1}) := fun y =>
    (hi.isStableCategory_isPresentable_fibre hst hsmall y).1
  have hfib : ∀ y, ∃ _ : (InfinityCat.fibre q y : SSet.{u + 1}).Quasicategory,
      InfinityCat.IsPresentable.{u} (InfinityCat.fibre q y : SSet.{u + 1}) := fun y =>
    (hi.isStableCategory_isPresentable_fibre hst hsmall y).2
  have hF : ∀ (s t : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌) (f : SSet.Edge s t)
      (T : (InfinityCat.fibre q s : SSet.{u + 1}) ⟶ InfinityCat.fibre q t),
      IsAssociatedFunctor q f T → SSet.PreservesSmallColimits.{u} T :=
    fun s t f T hT => hi.preservesSmallColimits_transport hst hsmall hex hT
  have hA := hi.isStableCategory_coCartesianSections hst hsmall hex (Category.comp_id _).symm
  have hcA : HasColimitsOfShape (Λ[2, 0] : SSet.{u + 1})
      (coCartesianSections q (fst (smoothPoints Y : SSet.{u + 1}) Δ[0]) : SSet.{u + 1}) :=
    hasColimitsOfShape_of_hasFiniteColimits (hasFiniteColimits_of_stable hA) _
  have hpc : IsCoCartesianFibration (Limits.pullback.snd q (semiLevels.{u} ≫ j)) :=
    hq.of_isPullback (IsPullback.of_hasPullback q (semiLevels.{u} ≫ j))
  let : ∀ d, Preadditive ((truncation 2).obj (InfinityCat.fibre q
      (j.app _ (nerveEquiv.symm d)) : SSet.{u + 1})).HomotopyCategory :=
    fun _ => indFibrePreadditive hnoeth hi _
  let p' := Limits.pullback.snd q (semiLevels.{u} ≫ j)
  -- the restrictions of supported sheaves
  let σx : (coCartesianSections q (fst (smoothPoints Y : SSet.{u + 1}) Δ[0]) :
      SSet.{u + 1}) _⦋0⦌ → (nerve InjectiveIndex.{u} ⟶ Z) := fun w =>
    j ≫ (homVertexEquiv (smoothPoints Y : SSet.{u + 1}) Z).symm w.1.1
  have hσc : ∀ w {d d' : InjectiveIndex.{u}} (l : d ⟶ d'),
      IsCoCartesianEdge q ((σx w).app _ (nerve.edgeMk l).edge) := fun w _ _ l =>
    (vertex_mem_fullSubcomplex_iff _).1 w.2.2 (j.app _ (nerve.edgeMk l).edge)
  have hsupp : ∀ (w : (supportedCoherent Y N : SSet.{u + 1}) _⦋0⦌) (d : InjectiveIndex.{u}),
      ∃ b, Nonempty (nerveSectionObj (σx (Θ.app _ w)) (comp_homVertexEquiv_symm_comp_eq j _) d ≅
        HomotopyCategory.mk ((fibreMap i hi.2.2.2.1.choose _).app (op ⦋0⦌) b)) := fun w d => by
    refine ⟨(supportedRestrictionAt N (j.app _ (nerveEquiv.symm d))).app _ w,
      ⟨eqToIso (congrArg (HomotopyCategory.mk (V := (truncation 2).obj
        (InfinityCat.fibre q (j.app _ (nerveEquiv.symm d)) : SSet.{u + 1}))) (Subtype.ext ?_))⟩⟩
    exact (InfinityCat.coCartesianSectionsEval_app_vertex q _ _ (Θ.app _ w)).symm.trans
      (congrArg (fun ψ : (supportedCoherent Y N : SSet.{u + 1}) ⟶ Z => ψ.app _ w)
        (coCartesianSectionsEval_of_restriction_eq N _ hΘ))
  have hxp : ∀ w {c d : ULift.{u + 1} SemiSimplexCategory} (θ : c ⟶ d),
      (indexFunctor p').IsStronglyCocartesian θ
        (((valueArrows p' Set.univ).arrow θ).app (HomotopyCategory.mk (v.app _ w))) :=
    fun w _ _ θ =>
    isStronglyCocartesian_valueArrows _ Set.univ
      (fun {_ _} θ => hcoc w (nerve.edgeMk θ).edge) θ
  -- vanishing of maps of the values
  have key := subsingleton_value_of_twisted_sections hpc
    (exists_isPresentable_fibre_pullback hq hfib (semiLevels.{u} ≫ j))
    (preservesSmallColimits_transport_pullback hq hfib hF (semiLevels.{u} ≫ j)) v
    (fun b => preservesSmallColimits_value_of_eval hq (semiLevels.{u} ≫ j) hfib hF
      (M := 𝟙 (smoothPoints Y : SSet.{u + 1})) (Category.comp_id _).symm b _ rfl (hval b))
    (isStableCategory_fibre_pullback (semiLevels.{u} ≫ j) hq')
    (ULift.equivalence.functor : SemiSimplexCategory ⥤ ULift.{u + 1} SemiSimplexCategory)
    (fun b => ⟨b.down.len, rfl⟩)
    (fun n d => Finite.of_injective (fun θ => ⇑(SemiSimplexCategory.homEquiv
      (θ : ⦋n⦌ₛ ⟶ d.down)))
      fun θ θ' h => SemiSimplexCategory.homEquiv.injective (DFunLike.coe_injective h))
    hA hcA hv (x := Θ.app _ x) (fun θ => hcoc _ (nerve.edgeMk θ).edge) hU V hV p hp hpθ hpt hinj
    hunion (fun a => Θ.app _ (z a)) (fun a {_ _} θ => hcoc _ (nerve.edgeMk θ).edge)
    (fun {a b} h => (mapHo Θ).map (zmap h))
    (fun a => (congrArg (mapHo Θ).map (hzid a)).trans ((mapHo Θ).map_id _))
    (fun {a b c} h h' => ((mapHo Θ).map_comp _ _).symm.trans
      (congrArg (mapHo Θ).map (hzcomp h h')))
    σ κ hκσ hκT hκθ φ hφ hφsum
    (fun a y => by
      obtain ⟨σ', hσ'⟩ := exists_semiLevelScalars hnoeth hi j
        (comp_homVertexEquiv_symm_comp_eq j _) (hσc _) (hsupp (z a))
        ((hsec (Θ.app _ (z a))).trans (Category.assoc _ _ _)) (hxp _) ρ τ hadd
      obtain ⟨M', hM', E, -, hE⟩ := exists_nerveModule_semiLevelScalars hN hnoeth hfin hrel hi j
        (comp_homVertexEquiv_symm_comp_eq j _) (hσc _) (hsupp (z a))
        ((hsec (Θ.app _ (z a))).trans (Category.assoc _ _ _)) (hxp _) ρ τ hadd hρ hτ σ' hσ'
        (comp_homVertexEquiv_symm_comp_eq j y) (hσc y)
        ((hsec y).trans (Category.assoc _ _ _))
      exact ⟨M', hM', E, hE⟩)
    (fun y => exists_nerveModule_semiLevelScalars hN hnoeth hfin hrel hi j
      (comp_homVertexEquiv_symm_comp_eq j _) (hσc _) (hsupp x)
      ((hsec (Θ.app _ x)).trans (Category.assoc _ _ _)) (hxp _) ρ τ hadd hρ hτ σ hσ
      (comp_homVertexEquiv_symm_comp_eq j y) (hσc y)
      ((hsec y).trans (Category.assoc _ _ _)))
    G (fun a n => subsingleton_shift_of_orthogonal hnoeth hex hi hΘ hA hG (z a) n)
  -- the value at level zero
  subst hy₀
  let b₀ : ULift.{u + 1} SemiSimplexCategory := ULift.up ⦋0⦌ₛ
  let y₀ := (semiLevels.{u} ≫ j).app (op ⦋0⦌) (nerveEquiv.symm b₀)
  let I := fibreIsoOfIsPullback (IsPullback.of_hasPullback q (semiLevels.{u} ≫ j))
    (nerveEquiv.symm b₀)
  let ev := (v ≫ value p' Set.univ b₀) ≫ I.hom
  have hev : ∀ w, (ev.app (op ⦋0⦌) w).1 = (coCartesianSectionsEval q
      (fst (smoothPoints Y : SSet.{u + 1}) Δ[0]) y₀).app _ w := fun w =>
    congrArg (fun ψ : (coCartesianSections q (fst (smoothPoints Y : SSet.{u + 1}) Δ[0]) :
      SSet.{u + 1}) ⟶ Z => ψ.app _ w) (hval b₀)
  have hE := hq' y₀
  have := hE.quasicategory
  have := hA.quasicategory
  let := suspensionHasShift hA
  let := suspensionHasShift hE
  let : Preadditive (hoFunctor.obj
      (coCartesianSections q (fst (smoothPoints Y : SSet.{u + 1}) Δ[0]) : SSet.{u + 1})) :=
    hoPreadditive hA
  let : Preadditive (hoFunctor.obj (InfinityCat.fibre q y₀ : SSet.{u + 1})) := hoPreadditive hE
  have := hasZeroObject_hoFunctor hA.exists_zero
  have := hasZeroObject_hoFunctor hE.exists_zero
  have := additive_shiftFunctor_hoFunctor hA
  have := additive_shiftFunctor_hoFunctor hE
  let := cofiberPretriangulated hA (suspensionShiftIso hA)
  let := cofiberPretriangulated hE (suspensionShiftIso hE)
  obtain ⟨hs, -⟩ := exists_isTriangulated_of_preservesSmallColimits
    (preservesSmallColimits_of_coCartesianSectionsEval hq hfib hF
      (M := 𝟙 (smoothPoints Y : SSet.{u + 1})) (Category.comp_id _).symm y₀ (s := y₀) rfl ev
      (((Category.assoc _ _ _).trans (Category.assoc _ _ _)).trans (hval b₀)))
    hE.exists_zero (suspensionShiftIso hA) (suspensionShiftIso hE) hA.exists_zero hcA
    (fun _ => Iff.rfl) fun _ => Iff.rfl
  let F₀ : hoFunctor.obj
      (coCartesianSections q (fst (smoothPoints Y : SSet.{u + 1}) Δ[0]) : SSet.{u + 1}) ⥤
      hoFunctor.obj (InfinityCat.fibre q y₀ : SSet.{u + 1}) := (hoFunctor.map ev).toFunctor
  let : F₀.CommShift ℤ := hs
  have := isIso_supportedFibreMap Y N y₀
  let a' := (inv (supportedFibreMap Y N y₀)).app (op ⦋0⦌)
    ((supportedRestrictionAt N y₀).app _ x)
  have ha'' : (supportedFibreMap Y N y₀).app _ a' = (supportedRestrictionAt N y₀).app _ x := by
    rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, IsIso.inv_hom_id]
    rfl
  have ha' : a'.1 = moduleObject _ M := by
    refine Subtype.ext (Subtype.ext ?_)
    refine ((congrArg (fun w : (InfinityCat.fibre (supportedModulesProj Y N) y₀ :
      SSet.{u + 1}) _⦋0⦌ => w.1.1.1.2) ha'').trans (Eq.trans ?_ hM))
    rw [sectionValue_eq_underlyingEvaluation]
    change (supportedRestrictionAt N y₀ ≫ (InfinityCat.fibre (supportedModulesProj Y N) y₀).ι ≫
        (supportedModules Y N).ι ≫ modulesOverPoints.module Y).app (op ⦋0⦌) x =
      (((supportedCoherent Y N).ι ≫ underlyingEvaluation Y y₀.1) ≫ (underlying _).ι ≫
        (Mod _).ι).app (op ⦋0⦌) x
    rw [supportedRestrictionAt_module]
  have hax : hoObj ((pointValues hi y₀).app _ a') = F₀.obj (hoObj (Θ.app _ x)) := by
    refine congrArg hoObj (Subtype.ext (Eq.trans ?_ (hev _).symm))
    refine Eq.trans (congrArg (fun w : (InfinityCat.fibre (supportedModulesProj Y N) y₀ :
      SSet.{u + 1}) _⦋0⦌ => i.app _ w.1) ha'') ?_
    exact (congrArg (fun ψ : (supportedCoherent Y N : SSet.{u + 1}) ⟶ Z => ψ.app _ x)
      (coCartesianSectionsEval_of_restriction_eq N y₀ hΘ)).symm
  have hxG : hoObj x₀ = F₀.obj (hoObj G) :=
    congrArg hoObj (Subtype.ext (hx₀.trans (hev G).symm))
  refine isOrthogonalModule_of_forall_shift hE (suspensionShiftIso hE) (a := a') ha' fun n f => ?_
  obtain ⟨w, hw⟩ := Truncated.HomotopyCategory.mk_surjective
    (V := (truncation 2).obj
      (coCartesianSections q (fst (smoothPoints Y : SSet.{u + 1}) Δ[0]) : SSet.{u + 1}))
    ((shiftFunctor (hoFunctor.obj (coCartesianSections q (fst (smoothPoints Y : SSet.{u + 1})
      Δ[0]) : SSet.{u + 1})) n).obj (hoObj G))
  have hsub := key n w hw
  let e : (hoObj x₀)⟦n⟧ ≅ F₀.obj (hoObj w) :=
    (shiftFunctor _ n).mapIso (eqToIso hxG) ≪≫ ((F₀.commShiftIso n).app (hoObj G)).symm ≪≫
      F₀.mapIso (eqToIso hw.symm)
  have := InfinityCat.full_mapHo_of_iso I
  have hzero : ∀ m : F₀.obj (hoObj (Θ.app _ x)) ⟶ F₀.obj (hoObj w), m = 0 := fun m => by
    obtain ⟨g, rfl⟩ := (mapHo I.hom).map_surjective
      (X := (mapHo (value p' Set.univ b₀)).obj (HomotopyCategory.mk (v.app _ (Θ.app _ x))))
      (Y := (mapHo (value p' Set.univ b₀)).obj (HomotopyCategory.mk (v.app _ w))) m
    obtain ⟨g₀, hg₀⟩ := (mapHo I.hom).map_surjective
      (X := (mapHo (value p' Set.univ b₀)).obj (HomotopyCategory.mk (v.app _ (Θ.app _ x))))
      (Y := (mapHo (value p' Set.univ b₀)).obj (HomotopyCategory.mk (v.app _ w)))
      (0 : F₀.obj (hoObj (Θ.app _ x)) ⟶ F₀.obj (hoObj w))
    exact (congrArg (mapHo I.hom).map (hsub.elim g g₀)).trans hg₀
  exact (cancel_mono e.hom).1 ((cancel_epi (eqToHom hax.symm)).1
    ((hzero (eqToHom hax.symm ≫ f ≫ e.hom)).trans
      (Limits.comp_zero.symm.trans (congrArg (eqToHom hax.symm ≫ ·) Limits.zero_comp.symm))))

end DerivedGeometry.Prestack

end
