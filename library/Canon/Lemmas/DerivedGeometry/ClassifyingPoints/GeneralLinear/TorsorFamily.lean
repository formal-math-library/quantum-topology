import Canon.DerivedGeometry.ClassifyingStack
import Canon.Lemmas.DerivedGeometry.AnimatedDG.ResolvedLifts
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.GeneralLinear.FrameMatrices
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.GeneralLinear.FrameTorsors
import Canon.Lemmas.InfinityCat.LeftFibrationTransport

/-!
# The vertices, edges and algebras of the family of free modules of trivial torsors

The family of free modules of the trivial torsors of a group of matrices has the free modules over
the resolutions as its vertices, the matrices of the maps of torsors on its edges, and lies, up to
natural equivalence, over the algebras of the torsors.

## Main results

* `DerivedGeometry.Frame.app_torsor_eq_freeVertex`: the vertices of the family.
* `DerivedGeometry.Frame.edgeMatrix_torsorFamily`: its edges.
* `DerivedGeometry.Frame.areNaturallyEquivalent_torsorFamily`: its algebras.
* `DerivedGeometry.Frame.exists_eq_hom_of_areNaturallyEquivalent`: moving a map to a left
  fibration over a naturally equivalent base.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory MonoidalCategory
  CartesianMonoidalCategory SSet InfinityCat

noncomputable section

namespace DerivedGeometry.Frame

/-- **A map to a left fibration moves over a natural equivalence of its base map.** -/
theorem exists_eq_hom_of_areNaturallyEquivalent {P Y B : SSet.{u}} [Quasicategory B] {q : Y ⟶ B}
    (hq : leftFibrations q) (w : P ⟶ Y) {f : P ⟶ B} (h : AreNaturallyEquivalent f (w ≫ q)) :
    ∃ w' : P ⟶ Y, w' ≫ q = f ∧ AreNaturallyEquivalent w' w := by
  obtain ⟨G, hG₀, hG₁, hG⟩ := h
  obtain ⟨L, hL₁, hL⟩ := hq.exists_lift_from_one G hG w hG₁.symm
  have := hq.innerFibration
  have : Quasicategory Y := quasicategory_of_innerFibration q
  refine ⟨ι₀ ≫ L, by rw [Category.assoc, hL, hG₀], L, rfl, hL₁, fun x => ?_⟩
  refine (InfinityCat.isInvertibleEdge_iff_edge _).2 (hq.isInvertibleEdge_of_map ?_)
  have e : SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ G) =
      q.app (op ⦋1⦌) (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ L)) := by
    rw [← hL, ← Category.assoc, SSet.yonedaEquiv_comp]
  exact (congrArg B.IsInvertibleEdge e).mp ((InfinityCat.isInvertibleEdge_iff_edge _).1 (hG x))

variable {k : Type u} [CommRing k]

/-- The quasicategory of families of single modules. -/
theorem quasicategory_singleModuleFamilies [Algebra ℚ k] :
    Quasicategory (singleModuleFamilies k) := by
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have : Quasicategory (DGAlgebra k ⊗ NFin.{u + 1}) := quasicategory_tensorObj _ _
  have := (leftFibrations_markedFamiliesProj (isCoCartesianFibration_moduleFamilyProj k)
    (singlePosition k) Δ[0]).innerFibration
  exact quasicategory_of_innerFibration (markedFamiliesProj _ _ _)

variable [Algebra ℚ k] {ι : Type u} [Fintype ι] [DecidableEq ι]

/-- The algebra of the homology of a free module is that of its semifree algebra. -/
theorem toAlgebras_dgAlgebraPiZero :
    CoherentNerve.mapOfEnriched (toAlgebras k ι) ≫ dgAlgebraPiZero k =
      toMatrices k ι ≫ nerveMap (MatrixAlgebra.forget k ι) := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun S => ?_)
  refine Functor.hext (fun _ => rfl) fun i j f => heq_of_eq ?_
  exact congrArg (semifreeZeroHomology k).map
    (CoherentNerve.underlying_comp_map _ (toAlgebras k ι) _)

variable {H : Type u} [CommRing H] [HopfAlgebra k H]
  (ρ : ∀ R : CommAlgCat.{u} k, (affineGroupFunctor k H).obj R →* (Matrix ι ι R)ˣ)
  (hρ : IsNaturalAction ρ)

/-- The algebra of the resolved homology of a trivial torsor is its algebra. -/
def torsorMatricesForgetIso :
    torsorMatrices ρ hρ ⋙ inducedFunctor (resolvedMatrices k ι).obj ⋙ MatrixAlgebra.forget k ι ≅
      ActedFunctor.QuotientPoint.forget (ActedFunctor.point (affineGroupFunctor k H)) :=
  NatIso.ofComponents (fun a => zeroClassIso a.base) fun {a b} f =>
    (Category.assoc _ _ _).trans (congrArg ((zeroClassIso a.base).hom ≫ ·)
      ((Category.assoc _ _ _).trans ((congrArg (f.base ≫ ·)
        (zeroClassIso b.base).inv_hom_id).trans (Category.comp_id _))))

variable {L : nerve (TrivialTorsors k H) ⟶ SimplicialNerve (resolvedFrames k ι).Obj}
  (hL : L ≫ toResolvedArrows k ι = nerveMap (torsorMatrices ρ hρ))
  {F : nerve (TrivialTorsors k H) ⟶ singleModuleFamilies k}
  (hF : F ≫ moduleValue k =
    (L ≫ CoherentNerve.mapOfEnriched (resolvedInclusion k ι)) ≫ toFamily k ι)

include hL hF

/-- The vertices of the family are the free families over the resolutions. -/
theorem app_torsor_eq_freeVertex (R : TrivialTorsors k H) :
    F.app (op ⦋0⦌) (nerveEquiv.symm R) = freeVertex (frameObj ι (resolvedObj k R.base)) := by
  refine eq_of_moduleValue_eq ?_
  rw [moduleValue_freeVertex]
  refine (app_eq_of_comp_eq hF (d := op ⦋0⦌) (nerveEquiv.symm R)).symm.trans
    (congrArg ((toFamily k ι).app _) ?_)
  obtain ⟨C, hC⟩ := CoherentNerve.exists_eq_vertexOf (L.app (op ⦋0⦌) (nerveEquiv.symm R))
  have h : (toResolvedArrows k ι).app (op ⦋0⦌) (L.app _ (nerveEquiv.symm R)) =
      (nerveMap (torsorMatrices ρ hρ)).app (op ⦋0⦌) (nerveEquiv.symm R) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hL (op ⦋0⦌)) (nerveEquiv.symm R)
  rw [hC] at h
  obtain rfl : C = R.base := congrArg (fun X => X.obj 0) h
  exact (congrArg ((CoherentNerve.mapOfEnriched (resolvedInclusion k ι)).app (op ⦋0⦌)) hC).trans
    (CoherentNerve.vertexOf_mapOfEnriched _ _)

/-- **The edges of the family have the matrices of the maps of torsors.** -/
theorem edgeMatrix_torsorFamily {a b : TrivialTorsors k H} (g : a ⟶ b)
    (e : SSet.Edge (freeVertex (frameObj ι (resolvedObj k a.base)))
      (freeVertex (frameObj ι (resolvedObj k b.base))))
    (he : e.edge = F.app (op ⦋1⦌) (ComposableArrows.mk₁ g)) :
    edgeMatrix e = torsorMatrix ρ g := by
  obtain ⟨f, hf⟩ := exists_hom_of_edge e
  rw [edgeMatrix_eq e f hf]
  refine mk₁_injective ((toMatrices_edge f).symm.trans
    (Eq.trans ?_ (toMatrices_edge_of_comp_eq ρ hρ hL g)))
  exact congrArg ((toMatrices k ι).app _) (toFamily_injective _ (hf.symm.trans
    ((congrArg ((moduleValue k).app _) he).trans
      (app_eq_of_comp_eq hF (d := op ⦋1⦌) (ComposableArrows.mk₁ g)).symm)))

/-- **The family lies over the algebras of the torsors**, up to natural equivalence. -/
theorem areNaturallyEquivalent_torsorFamily :
    AreNaturallyEquivalent
      ((F ≫ markedFamiliesProj (moduleFamilyProj k) (singlePosition k) Δ[0]) ≫ toAnimated k)
      (classifyingPoints k H).hom := by
  let p := markedFamiliesProj (moduleFamilyProj k) (singlePosition k) Δ[0]
  let L' := L ≫ CoherentNerve.mapOfEnriched (resolvedInclusion k ι)
  have hG : F ≫ p = L' ≫ CoherentNerve.mapOfEnriched (toAlgebras k ι) := by
    refine ((lift_fst (F ≫ p) (SSet.const (NFin.pt.{u + 1} 1))).symm.trans
      (congrArg (· ≫ fst _ _) (comp_moduleValue_proj F).symm)).trans ?_
    refine (congrArg (· ≫ fst _ _) ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ moduleFamilyProj k) hF))).trans ?_
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (lift_fst _ _)).trans
      (Category.assoc _ _ _))
  refine areNaturallyEquivalent_toAnimated_of_resolved (fun v => ?_) ?_
  · obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective v
    refine ⟨a.base, ?_⟩
    rw [show (F ≫ p).app (op ⦋0⦌) (nerveEquiv.symm a) = dgVertex (resolvedObj k a.base) from
      (congrArg (p.app _) (app_torsor_eq_freeVertex ρ hρ hL hF a)).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app (freeFamilies_proj (k := k) (ι := ι))
          (op ⦋0⦌)) (dgVertex (resolvedObj k a.base)))]
    rfl
  · refine ((congrArg (· ≫ dgAlgebraPiZero k) hG).trans ((Category.assoc L' _ _).trans
      ((congrArg (L' ≫ ·) toAlgebras_dgAlgebraPiZero).trans ((Category.assoc L' _ _).symm.trans
        (congrArg (· ≫ nerveMap (MatrixAlgebra.forget k ι)) ((Category.assoc L _ _).trans
          ((congrArg (L ≫ ·) resolvedInclusion_toMatrices).trans
            ((Category.assoc L _ _).symm.trans (congrArg (· ≫ nerveMap _) hL))))))))) ▸ ?_
    exact CoherentNerve.areNaturallyEquivalent_nerveMap (torsorMatricesForgetIso ρ hρ)

end DerivedGeometry.Frame

end
