import Canon.DerivedGeometry.SurfaceTFT.Proofs.ChangeAlgebra
import Canon.DerivedGeometry.SurfaceTFT.Proofs.CircleValue.Circle
import Canon.HigherCat.ClosedValue
import Canon.InfinityCat.ClassifyingArrows
import Canon.Lemmas.Bordism.Higher.ClosedMorphismFaces
import Canon.Lemmas.InfinityCat.GammaDiagonalEdgeValue

/-!
# The field theory over any algebra that classifies the sheaves on the base

A map from the diagonal bordisms to modules over the sheaves on `S` gives a symmetric monoidal
functor to modules over every algebra with the same classified infinity-category, by transport
along the comparison of the algebras.  Its values at circles and at closed surfaces are the
transports of the values of the map.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, Section 6.

## Main results

* `FieldTheoryResults.SurfaceTFT.actsAs_conjugate`
* `FieldTheoryResults.SurfaceTFT.exists_transportedTheory`
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat InfinityCat.PointedTuple Bundle
open MonoidalCategory CartesianMonoidalCategory
open CobordismGeneral.FirstVertex CobordismGeneral.Localisation InfinityCat.SpanDescent
open HigherCat HigherCat.NUpleSimplicialSpace HigherBord
open DerivedGeometry DerivedGeometry.Prestack DerivedGeometry.SurfaceTFT
open SSet.Truncated.HomotopyCategory (homMk)

noncomputable section

namespace FieldTheoryResults.SurfaceTFT

/-- An endomorphism conjugate to one that acts as `x ↦ y` does so too. -/
theorem actsAs_conjugate [IsSymmetricMonoidal PrLTensor.proj.{u, u + 1}]
    {A : (InfinityCat.operadAlgebras (𝟙 NFin.{u + 2}) PrLTensor.proj.{u, u + 1} :
      SSet.{u + 2}) _⦋0⦌}
    {m m' : (InfinityCat.underlying (commutativeModulesOver.proj PrLTensor.proj.{u, u + 1} A) :
      SSet.{u + 2}) _⦋0⦌}
    {e : SSet.Edge m m} {e' : SSet.Edge m' m'} (g : SSet.Edge m m')
    (hg : InfinityCat.IsInvertibleEdge g)
    (h : homMk g.toTruncated ≫ homMk e'.toTruncated = homMk e.toTruncated ≫ homMk g.toTruncated)
    {x y : (PrLTensor.moduleCategory A (regularModule PrLTensor.proj.{u, u + 1} A)) _⦋0⦌}
    (he : PrLTensor.ActsAs A e x y) : PrLTensor.ActsAs A e' x y := by
  have := quasicategory_algebras.{u, u + 1}
  have := commutativeModules.quasicategory_underlying (q := PrLTensor.proj.{u, u + 1}) (A := A)
  have : ∀ v : CatInfty.{u + 1} _⦋0⦌, Quasicategory (CatInfty.obj v).obj :=
    fun v => (CatInfty.obj v).property
  obtain ⟨i, hi, hxy⟩ := he
  let U : SSet.{u + 2} :=
    InfinityCat.underlying (commutativeModulesOver.proj PrLTensor.proj.{u, u + 1} A)
  obtain ⟨j, hj⟩ := TwoCells.exists_homMk_eq
    (homMk (V := (SSet.truncation 2).obj U) i.toTruncated ≫
      homMk (V := (SSet.truncation 2).obj U) g.toTruncated)
  obtain ⟨σ⟩ := (TwoCells.nonempty_compStruct_iff i g j).2 hj.symm
  obtain ⟨d, hd⟩ := TwoCells.exists_homMk_eq
    (homMk (V := (SSet.truncation 2).obj U) g.toTruncated ≫
      homMk (V := (SSet.truncation 2).obj U) e'.toTruncated)
  obtain ⟨τ₁⟩ := (TwoCells.nonempty_compStruct_iff g e' d).2 hd.symm
  obtain ⟨τ₂⟩ := (TwoCells.nonempty_compStruct_iff e g d).2 (h.symm.trans hd.symm)
  have hg' := (isInvertibleEdge_iff_isIso_class g).1 hg
  have hi' := (isInvertibleEdge_iff_isIso_class i).1 hi
  refine ⟨j, (isInvertibleEdge_iff_isIso_class j).2 (hj ▸ inferInstance), ?_⟩
  have s : ∀ z, SSet.VertexIso (PrLTensor.moduleCategory A m')
      ((PrLTensor.moduleFunctor g).app _ ((PrLTensor.moduleFunctor i).app _ z))
      ((PrLTensor.moduleFunctor j).app _ z) := fun z =>
    vertexIso_swap (vertexIso_app_of_areNaturallyEquivalent
      (CatTransfer.areNaturallyEquivalent_functor_compStruct
        (σ.map (PrLTensor.forgetModule A))) z)
  have t : ∀ z, SSet.VertexIso (PrLTensor.moduleCategory A m')
      ((PrLTensor.moduleFunctor g).app _ ((PrLTensor.moduleFunctor e).app _ z))
      ((PrLTensor.moduleFunctor e').app _ ((PrLTensor.moduleFunctor g).app _ z)) := fun z =>
    vertexIso_chain
      (vertexIso_swap (vertexIso_app_of_areNaturallyEquivalent
        (CatTransfer.areNaturallyEquivalent_functor_compStruct
          (τ₂.map (PrLTensor.forgetModule A))) z))
      (vertexIso_app_of_areNaturallyEquivalent
        (CatTransfer.areNaturallyEquivalent_functor_compStruct
          (τ₁.map (PrLTensor.forgetModule A))) z)
      ⟨Iso.refl _⟩
  exact vertexIso_chain
    (vertexIso_map_app (PrLTensor.moduleFunctor e') (vertexIso_swap (s x)))
    (vertexIso_swap (t ((PrLTensor.moduleFunctor i).app _ x)))
    (vertexIso_chain (vertexIso_map_app (PrLTensor.moduleFunctor g) hxy) (s y) ⟨Iso.refl _⟩)

/-- Composing keeps the invertibility of the edges of paths. -/
theorem sendsPathsToInvertible_comp {F : SegalGamma ⥤ NUpleSimplicialSpace.{u} (0 + 1)}
    {C D : SSet.{u}} {H : gammaDiagonal F ⟶ C} (hH : gammaDiagonal.SendsPathsToInvertible F H)
    (G : C ⟶ D) : gammaDiagonal.SendsPathsToInvertible F (H ≫ G) := fun a y =>
  LocalizationExistence.isInvertibleEdge_app G (hH a y)

/-- Composing with a symmetric monoidal functor keeps coCartesian pushes. -/
theorem sendsPushesToCoCartesian_comp {F : SegalGamma ⥤ NUpleSimplicialSpace.{u} (0 + 1)}
    {C D : SSet.{u}} {p : C ⟶ NFin.{u}} {q : D ⟶ NFin.{u}} {H : gammaDiagonal F ⟶ C}
    (hH : gammaDiagonal.SendsPushesToCoCartesian F p H) {G : C ⟶ D} (hG : IsSymMonFunctor p q G) :
    gammaDiagonal.SendsPushesToCoCartesian F q (H ≫ G) := fun c z => hG.2 _ (hH c z)

variable {k : Type u} [CommRing k] {S : Prestack k} (hS : IsPerfectQC S)
  (Φ : correspondences S ⟶ PrLTensor.{u, u + 1})
  (hΦ : Φ ≫ PrLTensor.proj = correspondencesProj S)
  (hpure : ∀ e : (correspondences S) _⦋1⦌,
    NFin.IsInertEdge ((correspondencesProj S).app _ e) →
    (∀ {x y : SpanShape.{u + 1} 1} (h : x ≤ y), x.last = y.last →
      IsIso (e.1.1.1.map (homOfLE h))) →
    (∀ {x y : SpanShape.{u + 1} 1} (h : x ≤ y) (i : Fin (e.1.1.1.obj x).index.card)
      (j : Fin (e.1.1.1.obj y).index.card) (hij : (e.1.1.1.map (homOfLE h)).index i = some j),
      IsIso ((e.1.1.1.map (homOfLE h)).map i j hij)) →
    IsCoCartesianEdge PrLTensor.proj.{u, u + 1} (Φ.app _ e))
  {Φ₀ : correspondences S ⟶ CatInfty.{u + 1}}
  (hΦ₀ : NatEquiv (firstVertex (correspondences S) ≫ Φ₀)
    (diagram (spanDiagramsOver.sectionsFunctor (sheaves S) PointedTuple.toFinPtd)
      fun _ => spanDiagrams.quasicategory_sectionsFunctor quasicategory_sheaves _))
  (hΦF : AreNaturallyEquivalent (Φ ≫ PrLTensor.inclusion ≫ CatInftyTimes.product) Φ₀)
  (htr : commutativeModules.HasTransports PrLTensor.proj.{u, u + 1})
  {X : Prestack k} (f : X ⟶ S) (hX : IsPerfectQC X)
  {T : Type} [TopologicalSpace T] (E : T → Type)
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]

include hΦ₀ hΦF htr in
/-- **The field theory over an algebra that classifies the sheaves on the base.**  If the values
of a descended map at closed surfaces act as tensoring with global functions, then so do those
of its transport, and the value at a circle is sheaves on the loop stack. -/
theorem exists_transportedTheory
    {H : diagonalBordisms.{u} E ⟶
      (commutativeModulesOver PrLTensor.proj.{u, u + 1} (baseAlgebra hS Φ hΦ hpure) :
        SSet.{u + 2})}
    {η : nerve (diagonalBordisms.{u} E).Elements ⊗ Δ[1] ⟶
      (commutativeModulesOver PrLTensor.proj.{u, u + 1} (baseAlgebra hS Φ hΦ hpure) :
        SSet.{u + 2})}
    (η₀ : ι₀ ≫ η = firstVertex _ ≫ H)
    (η₁ : ι₁ ≫ η = chainMap hS f hX E ≫ moduleMap hS Φ hΦ hpure)
    (hH : H ≫ baseProj hS Φ hΦ hpure = diagonalBordisms.base.{u} E)
    (ηq : η ≫ baseProj hS Φ hΦ hpure = fst _ _ ≫ firstVertex _ ≫ diagonalBordisms.base.{u} E)
    (hη : IsInvertibleTransformation η)
    (hcc : gammaDiagonal.SendsPushesToCoCartesian (bordisms.{u} E) (baseProj hS Φ hΦ hpure) H)
    (hinv : gammaDiagonal.SendsPathsToInvertible (bordisms.{u} E) H)
    {c₀ : catElements (PrLTensor.algebraDiagram (baseAlgebra hS Φ hΦ hpure)) ⟶
      (QCTensor S : SSet.{u + 1})}
    (hA₀ : IsClassifyingEquivalence (PrLTensor.algebraDiagram (baseAlgebra hS Φ hΦ hpure))
      (qcProj S) c₀)
    (hc₀ : ∀ Y : PerfectOver S,
      ∃ c : catElements (PrLTensor.algebraDiagram (forwardAlgebra Φ hΦ hpure Y)) ⟶
          (QCTensor (stackOf Y) : SSet.{u + 1}),
        IsClassifyingEquivalence (PrLTensor.algebraDiagram (forwardAlgebra Φ hΦ hpure Y))
            (qcProj (stackOf Y)) c ∧
          AreNaturallyEquivalentOver (qcProj (stackOf Y))
            (PrLTensor.algebraFunctor (forwardEdge hS Φ hΦ hpure Y) ≫
              PrLTensor.regularComparison (forwardAlgebra Φ hΦ hpure Y) c)
            (PrLTensor.regularComparison (baseAlgebra hS Φ hΦ hpure) c₀ ≫
              qcPullback (Y.obj.hom : stackOf Y ⟶ S)))
    (hclosed : ∀ p : PBordStrGamma.Morphism (1 + 1) (EuclideanSpace ℝ (Fin 2)) E,
      PBordStrGamma.IsClosedMorphism p →
      ∀ (m x y : (InfinityCat.underlying (baseProj hS Φ hΦ hpure) : SSet.{u + 2}) _⦋0⦌)
        (e : SSet.Edge m m) (a a₀ : SSet.Edge x y) (l : SSet.Edge x m) (r : SSet.Edge y m),
      a.edge.1 = H.app (op ⦋1⦌) (valueCell E
        (K := op (loopIndex 1 (zeroIndex 0))) (ULift.up p)) →
      a₀.edge.1 = H.app (op ⦋1⦌) (valueCell E (K := op (loopIndex 1 (zeroIndex 0)))
        ((((bordisms.{u} E).map (SegalGamma.unitHom (1 : ℕ))).app
          (op (loopIndex 1 (zeroIndex 0)))).app (op ⦋0⦌)
            (closedCells.unitCell (bordisms.{u} E) (loopIndex 1 (zeroIndex 0)) (ULift.up p)))) →
      (InfinityCat.underlying (baseProj hS Φ hΦ hpure) : SSet.{u + 2}).IsInvertibleEdge l.edge →
      (InfinityCat.underlying (baseProj hS Φ hΦ hpure) : SSet.{u + 2}).IsInvertibleEdge r.edge →
      homMk a.toTruncated ≫ homMk r.toTruncated = homMk l.toTruncated ≫ homMk e.toTruncated →
      homMk a₀.toTruncated ≫ homMk r.toTruncated = homMk l.toTruncated →
      ∃ s : (QC S : SSet.{u + 1}) _⦋0⦌,
        IsUnitAdjointValue
          (qcPullback (mappingStackOver.proj (SSet.uliftFunctor.{u + 1, 0}.obj
            (TopCat.toSSet.obj (PBordStrGamma.morphismSpace p))) f))
          (qcPullback_proj _) s ∧
        ∃ x' y' : (PrLTensor.moduleCategory (baseAlgebra hS Φ hΦ hpure)
            (regularModule PrLTensor.proj.{u, u + 1} (baseAlgebra hS Φ hΦ hpure))) _⦋0⦌,
          IsUnitVertex (qcProj S)
              ((PrLTensor.regularComparison (baseAlgebra hS Φ hΦ hpure) c₀).app _ x') ∧
            PrLTensor.ActsAs (baseAlgebra hS Φ hΦ hpure) e x' y' ∧
            SSet.VertexIso (QCTensor S : SSet.{u + 1})
              ((PrLTensor.regularComparison (baseAlgebra hS Φ hΦ hpure) c₀).app _ y') s.1)
    (A : (InfinityCat.operadAlgebras (𝟙 NFin.{u + 2}) PrLTensor.proj.{u, u + 1} :
      SSet.{u + 2}) _⦋0⦌)
    (c : catElements (PrLTensor.algebraDiagram A) ⟶ (QCTensor S : SSet.{u + 1}))
    (hA : IsClassifyingEquivalence (PrLTensor.algebraDiagram A) (qcProj S) c) :
    let q := commutativeModulesOver.proj PrLTensor.proj.{u, u + 1} A
    let φ := gammaClassifyingDiagram.toUnderlying q
    ∃ Z : (symmMonoidalFun (bordisms.{u} E) (gammaClassifyingDiagram q)).Obj,
      (∀ p : NUpleSimplicialSpace.Obj
          ((PBordStrGamma (EuclideanSpace ℝ (Fin 2)) E (1 + 1) (0 + 1)).obj (1 : ℕ)),
        IsCircleObject p →
        ∃ (A' : (InfinityCat.operadAlgebras (𝟙 NFin.{u + 2}) PrLTensor.proj.{u, u + 1} :
              SSet.{u + 2}) _⦋0⦌)
          (c' : catElements (PrLTensor.algebraDiagram A') ⟶
              (QCTensor (loopStackOver f) : SSet.{u + 1}))
          (h : SSet.Edge A A')
          (R : (InfinityCat.underlying (commutativeModulesOver.proj
                PrLTensor.proj.{u, u + 1} A') : SSet.{u + 2}) ⟶ InfinityCat.underlying q),
          IsClassifyingEquivalence (PrLTensor.algebraDiagram A') (qcProj (loopStackOver f)) c' ∧
            AreNaturallyEquivalentOver (qcProj (loopStackOver f))
              (PrLTensor.algebraFunctor h ≫ PrLTensor.regularComparison A' c')
              (PrLTensor.regularComparison A c ≫ qcPullback (loopStackOver.proj f)) ∧
            IsModuleRestriction PrLTensor.proj.{u, u + 1} h R ∧
            SSet.VertexIso (InfinityCat.underlying q : SSet.{u + 2})
              (classifyingSegalSpace.vertexOf φ
                ((symmMonoidalFun.evalObj (gammaClassifyingDiagram q)
                  (ULift.up.{u + 2} (α := NUpleSimplicialSpace.Obj
                    ((PBordStrGamma (EuclideanSpace ℝ (Fin 2)) E (1 + 1) (0 + 1)).obj
                      (1 : ℕ))) p)).app (op ⦋0⦌) Z))
              (R.app _ (regularModule PrLTensor.proj.{u, u + 1} A'))) ∧
      ∀ p : PBordStrGamma.Morphism (1 + 1) (EuclideanSpace ℝ (Fin 2)) E,
        PBordStrGamma.IsClosedMorphism p →
        ∀ o : NUpleSimplicialSpace.Obj ((gammaClassifyingDiagram q).obj (0 : ℕ)),
          ∃ (m : (InfinityCat.underlying q : SSet.{u + 2}) _⦋0⦌) (e : SSet.Edge m m),
            classifyingSegalSpace.IsEdgeValue φ Z
              (ULift.up.{u + 2} (α := PBordStrGamma.Morphism (1 + 1)
                (EuclideanSpace ℝ (Fin 2)) E) p) o e ∧
                ∃ s : (QC S : SSet.{u + 1}) _⦋0⦌,
                  IsUnitAdjointValue
                    (qcPullback (mappingStackOver.proj (SSet.uliftFunctor.{u + 1, 0}.obj
                      (TopCat.toSSet.obj (PBordStrGamma.morphismSpace p))) f))
                    (qcPullback_proj _) s ∧
                  ∃ x y : (PrLTensor.moduleCategory A
                      (regularModule PrLTensor.proj.{u, u + 1} A)) _⦋0⦌,
                    IsUnitVertex (qcProj S) ((PrLTensor.regularComparison A c).app _ x) ∧
                      PrLTensor.ActsAs A e x y ∧
                      SSet.VertexIso (QCTensor S : SSet.{u + 1})
                        ((PrLTensor.regularComparison A c).app _ y) s.1 := by
  intro q φ
  have : IsSymmetricMonoidal PrLTensor.proj.{u, u + 1} :=
    PrLTensor.isSymmetricMonoidal_proj hasUniversalBilinearMaps.{u, u + 1} hasUniversalObject.{u}
  have hq₀ := isSymmetricMonoidal_baseProj hS Φ hΦ hpure htr
  have hq : IsSymmetricMonoidal q := commutativeModulesOver.isSymmetricMonoidal_proj _ _
    (commutativeModules.isCoCartesianFibration_proj_of_transports htr)
  have := hq₀.isCoCartesianFibration.1
  have := hq.isCoCartesianFibration.1
  have := commutativeModules.quasicategory_underlying (q := PrLTensor.proj.{u, u + 1}) (A := A)
  obtain ⟨j, G, hj, hjc, hT, hG⟩ := exists_algebraTransport hA₀ hA
  let T₁ := InfinityCat.fibreMap G hT.comp_proj (NFin.pt.{u + 2} 1)
  have hH' : (H ≫ G) ≫ q = diagonalBordisms.base.{u} E := by
    rw [Category.assoc, hG.1, hH]
  have hcc' := sendsPushesToCoCartesian_comp hcc hG
  have hinv' := sendsPathsToInvertible_comp hinv G
  refine ⟨symmMonoidalFun.ofNatTrans (gammaDiagonal.toGammaClassifying hH' hcc' hinv'),
    fun p hp => ?_, fun p hp o => ?_⟩
  · let Z₀ := symmMonoidalFun.ofNatTrans (gammaDiagonal.toGammaClassifying hH hcc hinv)
    let m₀ := classifyingSegalSpace.vertexOf
      (gammaClassifyingDiagram.toUnderlying (baseProj hS Φ hΦ hpure))
      ((symmMonoidalFun.evalObj (gammaClassifyingDiagram (baseProj hS Φ hΦ hpure))
        (ULift.up.{u + 2} p)).app (op ⦋0⦌) Z₀)
    have hm₀ := gammaDiagonal.vertexOf_evalObj hH hcc hinv (ULift.up.{u + 2} p)
    obtain ⟨A', c', h₀, R₀, hA', hh₀, hR₀, hv⟩ := exists_circleValue hS Φ hΦ hpure hΦ₀ hΦF f hX
      E p η₀ η₁ ηq hη hc₀ hp m₀ hm₀
    obtain ⟨h, R, hh, hR, hiso⟩ := exists_restriction_transfer hA hj hjc hT hA'
      (g := qcPullback (loopStackOver.proj f)) (qcPullback_proj _) hh₀ hR₀
    refine ⟨A', c', h, R, hA', hh, hR, ?_⟩
    refine cast (congrArg (fun v => SSet.VertexIso _ v _) (Subtype.ext ?_)) (hiso m₀ hv)
    refine Eq.trans ?_ (gammaDiagonal.vertexOf_evalObj hH' hcc' hinv' (ULift.up.{u + 2} p)).symm
    exact congrArg (G.app _) hm₀
  · have hp' := hp.hasUnitFaces_liftGamma.{u + 2}
    obtain ⟨m, e, x, y, a, a₀, l, r, he, ha, ha₀, hl, hr, heq, heq₀⟩ :=
      gammaDiagonal.exists_isEdgeValue hH' hcc' hinv' hq (ULift.up.{u + 2} p) hp' o
    let o₀ := (((gammaDiagonal.toGammaClassifying hH hcc hinv).app (0 : ℕ)).app
      (op (zeroIndex 1))).app (op ⦋0⦌)
        ((((bordisms.{u} E).obj (0 : ℕ)).map
          (Quiver.Hom.op (fun _ => SimplexCategory.const ⦋0⦌ _ 0 :
            zeroIndex 1 ⟶ loopIndex 1 (zeroIndex 0)))).app (op ⦋0⦌)
          (closedCells.unitCell (bordisms.{u} E) (loopIndex 1 (zeroIndex 0))
            (ULift.up.{u + 2} p)))
    obtain ⟨m', e', x', y', a', a₀', l', r', -, ha', ha₀', hl', hr', heq', heq₀'⟩ :=
      gammaDiagonal.exists_isEdgeValue hH hcc hinv hq₀ (ULift.up.{u + 2} p) hp' o₀
    obtain ⟨s, hs, x₀, y₀, hx₀, hact, hy₀⟩ :=
      hclosed p hp m' x' y' e' a' a₀' l' r' ha' ha₀' hl' hr' heq' heq₀'
    obtain ⟨x₁, y₁, hx₁, hact₁, hy₁⟩ := exists_actsAs_transfer hA₀ hA hj hjc hT e' hx₀ hact hy₀
    refine ⟨m, e, he, s, hs, x₁, y₁, hx₁, ?_, hy₁⟩
    -- both endomorphisms are conjugates of the edge of the morphism
    have hab : a.edge = (a'.map T₁).edge := Subtype.ext (ha.trans (congrArg (G.app _) ha').symm)
    have hab₀ : a₀.edge = (a₀'.map T₁).edge :=
      Subtype.ext (ha₀.trans (congrArg (G.app _) ha₀').symm)
    obtain rfl : x = T₁.app _ x' := a.src_eq.symm.trans
      ((congrArg _ hab).trans (a'.map T₁).src_eq)
    obtain rfl : y = T₁.app _ y' := a.tgt_eq.symm.trans
      ((congrArg _ hab).trans (a'.map T₁).tgt_eq)
    obtain rfl : a = a'.map T₁ := SSet.Edge.ext hab
    obtain rfl : a₀ = a₀'.map T₁ := SSet.Edge.ext hab₀
    obtain ⟨g, ⟨τ⟩, hg⟩ := exists_compStruct_of_isInvertibleEdge (l'.map T₁)
      ((isInvertibleEdge_iff_edge _).2 (LocalizationExistence.isInvertibleEdge_app T₁ hl')) l
    refine actsAs_conjugate g (hg ((isInvertibleEdge_iff_edge _).2 hl)) ?_ hact₁
    have e₁ := (Functor.map_comp _ _ _).symm.trans
      ((congrArg ((hoFunctor.map T₁).toFunctor.map) heq').trans (Functor.map_comp _ _ _))
    have e₂ := (Functor.map_comp _ _ _).symm.trans
      (congrArg ((hoFunctor.map T₁).toFunctor.map) heq₀')
    change homMk (a'.map T₁).toTruncated ≫ homMk (r'.map T₁).toTruncated =
      homMk (l'.map T₁).toTruncated ≫ homMk (e'.map T₁).toTruncated at e₁
    change homMk (a₀'.map T₁).toTruncated ≫ homMk (r'.map T₁).toTruncated =
      homMk (l'.map T₁).toTruncated at e₂
    have hgl := (TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨τ⟩
    have : IsIso (homMk (l'.map T₁).toTruncated) := (isInvertibleEdge_iff_isIso_class _).1
      ((isInvertibleEdge_iff_edge _).2 (LocalizationExistence.isInvertibleEdge_app T₁ hl'))
    have : IsIso (homMk (r'.map T₁).toTruncated) := (isInvertibleEdge_iff_isIso_class _).1
      ((isInvertibleEdge_iff_edge _).2 (LocalizationExistence.isInvertibleEdge_app T₁ hr'))
    have hl₁ : IsIso (homMk l.toTruncated) := (isInvertibleEdge_iff_isIso_class _).1
      ((isInvertibleEdge_iff_edge _).2 hl)
    have : IsIso (homMk (a₀'.map T₁).toTruncated ≫ homMk r.toTruncated) := heq₀.symm ▸ hl₁
    have : IsIso (homMk (a₀'.map T₁).toTruncated) := by
      have : IsIso (homMk r.toTruncated) := (isInvertibleEdge_iff_isIso_class _).1
        ((isInvertibleEdge_iff_edge _).2 hr)
      exact IsIso.of_isIso_comp_right _ (homMk r.toTruncated)
    have hrg : homMk (r'.map T₁).toTruncated ≫ homMk g.toTruncated = homMk r.toTruncated := by
      rw [← cancel_epi (homMk (a₀'.map T₁).toTruncated), ← Category.assoc, e₂, hgl, heq₀]
    rw [← cancel_epi (homMk (l'.map T₁).toTruncated), ← Category.assoc, hgl, ← Category.assoc,
      ← e₁, Category.assoc, hrg, heq]

end FieldTheoryResults.SurfaceTFT

end
