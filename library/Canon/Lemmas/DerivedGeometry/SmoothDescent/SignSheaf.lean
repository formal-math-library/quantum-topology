import Canon.Lemmas.DerivedGeometry.DG.PairEdgeHomology
import Canon.Lemmas.DerivedGeometry.DGModule.NegationEdge
import Canon.Lemmas.DerivedGeometry.SmoothDescent.DegreeZeroPullbackUnique
import Canon.Lemmas.DerivedGeometry.SmoothDescent.ModuleAtPoint
import Canon.Lemmas.DerivedGeometry.SmoothDescent.SignTwistedDatum
import Canon.Lemmas.LanglandsTheory.HalfTwist.SignTwist

/-!
# Sheaves of rank one with signs

A sheaf with free modules of rank one, whose maps are those of the structure sheaf up to signs, has
the rings glued by signs as its degree-zero pullback.  On the constant prestack of the classifying
space of the signs the non-trivial character gives such a sheaf: every map of points acts with its
own sign.

## Main definitions and results

* `DerivedGeometry.Prestack.isDegreeZeroPullback_signedDatum`: the pullback of a sheaf with signs;
* `DerivedGeometry.signSheaf k`: the sheaf of the non-trivial character of the signs;
* `DerivedGeometry.homologyMapAlong_signSheaf`: its maps on homology.
-/

universe u

open CategoryTheory Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory
  InfinityCat
open LanglandsTheory.SignTwist (twist signHom)

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

section Signs

/-- A map of tuples is determined by its edge. -/
theorem eq_of_ofNerve_mk₁_eq {X Y : (moduleTuples k).Obj} {f g : X ⟶ Y}
    (h : (CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋1⦌) (ComposableArrows.mk₁ f) =
      (CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋1⦌) (ComposableArrows.mk₁ g)) :
    f = g :=
  Arrow.mk_injective _ _ (congrArg (fun F : ComposableArrows (moduleTuples k).Obj 1 =>
    Arrow.mk (F.map (homOfLE (Fin.zero_le (1 : Fin 2)))))
      (CoherentNerve.ofNerve_app_injective _ (op ⦋1⦌) h))

open SemifreePair

/-- Minus the identity of a module is negation of its tuple. -/
theorem map_ofHom_neg_id {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (M : SemifreeModule R.1.obj) :
    (toTuples k ⋙ tupleConstantForms k).map (ofHom (-𝟙 M.toDGModule)) =
      SemifreeTuple.negHom ⟨R, FinPtd.of 1, fun _ => M⟩ :=
  eq_of_ofNerve_mk₁_eq ((edge_eq_ofNerve _).symm.trans ((edge_ofHom _).trans
    (negEdge_eq_chainMapEdge R M).symm))

/-- Maps of pairs that differ by a sign differ by that sign on homology. -/
theorem homologyMapAlong_of_map_eq {P Q : SemifreePair k} (f g : P ⟶ Q) (ε : ℤˣ)
    (h : (toTuples k ⋙ tupleConstantForms k).map f =
      (toTuples k ⋙ tupleConstantForms k).map g ≫ signHom _ ε) (n : ℤ)
    (c : P.module.toDGModule.homology n) :
    DGModule.homologyMapAlong (algMap f) (DGModuleOver.Hom.map f) n c =
      (ε : ℤ) • DGModule.homologyMapAlong (algMap g) (DGModuleOver.Hom.map g) n c := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · rw [LanglandsTheory.SignTwist.signHom_one, Category.comp_id] at h
    rw [map_injective h, Units.val_one, one_smul]
  · rw [LanglandsTheory.SignTwist.signHom_neg_one] at h
    obtain rfl := map_injective (h.trans
      ((congrArg (_ ≫ ·) (map_ofHom_neg_id Q.module).symm).trans (Functor.map_comp _ g _).symm))
    obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective c
    rw [Units.val_neg, Units.val_one, neg_one_smul]
    rfl

end Signs

/-- The gluing of the datum of a family of signs. -/
theorem signedDatum_iso {B Y : SSet.{u + 1}} (π : B ⟶ nerve (CommAlgCat.{u} k)) (q : Y ⟶ B)
    {ι : Type (u + 1)} (v : ι → Y _⦋0⦌) [Fact (leftFibrations q)]
    (s : ∀ (i : ι) (z : Y _⦋0⦌), PointOver v i z → ℤˣ) (hs) (i j : ι) (z : Y _⦋0⦌)
    (x : PointOver v i z) (y : PointOver v j z) :
    (signedDatum π q v s hs).iso i j z x y =
      signedIso (projectionMap π q v x) (projectionMap π q v y) (s i z x * s j z y) :=
  rfl

/-- A further sign multiplies the signed identification of the extension of a ring. -/
theorem extendUnitSign_mul {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) (δ ε : ℤˣ)
    (m : (ModuleCat.extendScalars f).obj (ModuleCat.of R R)) :
    (extendUnitIso f ≪≫ signIso S (δ * ε)).toLinearEquiv m =
      (δ : ℤ) • (extendUnitIso f ≪≫ signIso S ε).toLinearEquiv m := by
  change (((δ * ε : ℤˣ) : ℤ) : S) * extendUnitHom f m =
    (δ : ℤ) • (((ε : ℤ) : S) * extendUnitHom f m)
  rw [Units.val_mul, Int.cast_mul, mul_assoc, zsmul_eq_mul]

variable [Algebra ℚ k]

namespace Prestack

variable {Y : Prestack k} {ι : Type (u + 1)} {v : ι → Y.points _⦋0⦌}

/-- A further sign multiplies the identification at a dg point. -/
theorem signedEquiv_mul {i : ι} (w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌)
    (x : PointOver v i ((dgPoints.point Y).app _ w)) (δ ε : ℤˣ) (m) :
    signedEquiv Y v w x (δ * ε) m = (δ : ℤ) • signedEquiv Y v w x ε m := by
  rw [signedEquiv, signedEquiv, transportEquiv_apply, transportEquiv_apply, extendUnitSign_mul,
    map_zsmul, map_zsmul]

/-- The identifications commute with the maps of the structure sheaf times the change of their
signs. -/
theorem signedEquiv_natural_mul {i : ι} {w w' : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    (E : SSet.Edge w w') (x : PointOver v i ((dgPoints.point Y).app _ w))
    (x' : PointOver v i ((dgPoints.point Y).app _ w')) (e : SSet.Edge x.1 x'.1)
    (he : (e.map (atlasMap v i)).edge = (E.map (dgPoints.point Y)).edge) {δ ε ε' : ℤˣ}
    (hδ : ε' = δ * ε)
    {f g : (⟨algebraOf ((dgPoints.algebra Y).app _ w), SemifreeModule.unit _⟩ : SemifreePair k) ⟶
      ⟨algebraOf ((dgPoints.algebra Y).app _ w'), SemifreeModule.unit _⟩}
    (hg : IsMapAlong Y (freeSheaf Y 0) E g)
    (h : ∀ c, DGModule.homologyMapAlong (SemifreePair.algMap f) (DGModuleOver.Hom.map f) 0 c =
      (δ : ℤ) • DGModule.homologyMapAlong (SemifreePair.algMap g) (DGModuleOver.Hom.map g) 0 c)
    (r : pointRing (animatedAlgebras.piZero k) Y.proj (v i)) :
    signedEquiv Y v w' x' ε' (ModuleCat.oneTmul
        (projectionMap (animatedAlgebras.piZero k) Y.proj v x')
        (ModuleCat.of _ (pointRing (animatedAlgebras.piZero k) Y.proj (v i))) r) =
      DGModule.homologyMapAlong (SemifreePair.algMap f) (DGModuleOver.Hom.map f) 0
        (signedEquiv Y v w x ε (ModuleCat.oneTmul
          (projectionMap (animatedAlgebras.piZero k) Y.proj v x)
          (ModuleCat.of _ (pointRing (animatedAlgebras.piZero k) Y.proj (v i))) r)) := by
  rw [hδ, signedEquiv_mul, h, signedEquiv_natural Y v E x x' e he ε g hg]

variable (s : ∀ (i : ι) (z : Y.points _⦋0⦌), PointOver v i z → ℤˣ) (hs)

/-- The identifications with the signs of the legs commute with the gluing of the datum. -/
theorem signedEquiv_signedDatum_iso {i j : ι} (w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌)
    (x : PointOver v i ((dgPoints.point Y).app _ w))
    (y : PointOver v j ((dgPoints.point Y).app _ w)) (m) :
    signedEquiv Y v w y (s j _ y)
        (((signedDatum (animatedAlgebras.piZero k) Y.proj v s hs).iso i j _ x y).hom m) =
      signedEquiv Y v w x (s i _ x) m := by
  rw [signedDatum_iso]
  exact signedEquiv_signedIso Y v w x y _ _ m

/-- **The pullback of a sheaf with signs.**  If the modules of a sheaf are free of rank one, and
along maps of legs its maps are those of the structure sheaf times the change of the signs of the
legs, then the rings glued by these signs are its degree-zero pullback. -/
theorem isDegreeZeroPullback_signedDatum {F : (QCoh Y : SSet.{u + 1}) _⦋0⦌}
    (hF : ∀ w, valueTuple Y F w =
      oneTuple (algebraOf ((dgPoints.algebra Y).app _ w)) (SemifreeModule.unit _))
    (h : ∀ (i : ι) (w w' : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) (E : SSet.Edge w w')
      (x : PointOver v i ((dgPoints.point Y).app _ w))
      (x' : PointOver v i ((dgPoints.point Y).app _ w')) (e : SSet.Edge x.1 x'.1),
      (e.map (atlasMap v i)).edge = (E.map (dgPoints.point Y)).edge →
        ∀ (P Q : SemifreePair k) (f g : P ⟶ Q), IsMapAlong Y F E f →
          IsMapAlong Y (freeSheaf Y 0) E g → ∃ δ : ℤˣ, s i _ x' = δ * s i _ x ∧ ∀ c,
            DGModule.homologyMapAlong (SemifreePair.algMap f) (DGModuleOver.Hom.map f) 0 c =
              (δ : ℤ) • DGModule.homologyMapAlong (SemifreePair.algMap g)
                (DGModuleOver.Hom.map g) 0 c) :
    IsDegreeZeroPullback Y v F (signedDatum (animatedAlgebras.piZero k) Y.proj v s hs) := by
  have hM := fun w => (underlyingEvaluation_eq_iff Y _ w _).2 (hF w)
  have hO := fun w => (underlyingEvaluation_eq_iff Y _ w _).2 (valueTuple_freeSheaf Y 0 w)
  choose f hf using fun w w' E => exists_isMapAlong E (hM w) (hM w')
  refine ⟨fun w => SemifreeModule.unit _, f, fun i w x => signedEquiv Y v w x (s i _ x), hM, hf,
    fun i w x r m => ?_, fun i j w x y m => (AddEquiv.eq_symm_apply _).2
      (signedEquiv_signedDatum_iso s hs w x y m), fun i w w' E x x' e he m => ?_⟩
  · rw [← dgPoints.pointRingEquiv_toZeroHomology]
    exact signedEquiv_smul Y v w x _ _ m
  · obtain ⟨g, hg⟩ := exists_isMapAlong E (hO w) (hO w')
    obtain ⟨δ, hδ, hc⟩ := h i w w' E x x' e he _ _ _ _ (hf w w' E) hg
    exact signedEquiv_natural_mul E x x' e he hδ hg hc m

end Prestack

variable (k)

open Prestack

omit [Algebra ℚ k] in
/-- The free modules of rank one at the dg points, with maps that have the signs in addition. -/
def signSection : (dgPoints (signSpace k) : SSet.{u + 1}) ⟶ moduleFamily k :=
  twist (dgPoints.algebra (signSpace k) ≫ freeSection fun _ : PUnit.{u + 1} => (0 : ℤ))
    (by rw [Category.assoc, freeSection_toNFin, SSet.comp_const])
    ((dgPoints (signSpace k)).ι ≫ fst _ _ ≫ snd _ _)

theorem signFamily_mem :
    ((homVertexEquiv _ _ (signSection k), NFin.pt.{u + 1} 1) :
      ((ihom (dgPoints (signSpace k) : SSet.{u + 1})).obj (moduleFamily k) ⊗ NFin.{u + 1}) _⦋0⦌) ∈
        (QCohTensor (signSpace k)).obj (op ⦋0⦌) :=
  vertex_mem_QCohTensor _ _ _
    ((LanglandsTheory.SignTwist.twist_comp_algebra _ _ _).trans
      (by rw [Category.assoc, freeSection_toAlgebra, Category.comp_id]))
    (LanglandsTheory.SignTwist.twist_comp_nFin _ _ _)
    (fun _ => LanglandsTheory.SignTwist.isCoCartesianEdge_twist _ _ _ _
      (isCoCartesianEdge_freeSection _ _))

/-- The sheaf of the non-trivial character of the signs: free of rank one at every dg point, with
every map of points acting by its sign. -/
def signSheaf : (QCoh (signSpace k) : SSet.{u + 1}) _⦋0⦌ :=
  ⟨⟨_, signFamily_mem k⟩, (vertex_mem_fibre_iff _ _ _).2 rfl⟩

theorem sectionMap_signSheaf : sectionMap (signSpace k) (signSheaf k) = signSection k :=
  (homVertexEquiv _ _).symm_apply_apply _

/-- The module of the sheaf at a dg point is free on one generator of degree zero. -/
theorem valueTuple_signSheaf (w : (dgPoints (signSpace k) : SSet.{u + 1}) _⦋0⦌) :
    valueTuple (signSpace k) (signSheaf k) w =
      oneTuple (algebraOf ((dgPoints.algebra (signSpace k)).app _ w)) (SemifreeModule.unit _) :=
  congrArg tupleOf ((evaluation_eq_section _ w (signSheaf k).1).trans
    ((congrArg (fun φ : (dgPoints (signSpace k) : SSet.{u + 1}) ⟶ moduleFamily k => φ.app _ w)
      (sectionMap_signSheaf k)).trans (LanglandsTheory.SignTwist.twist_app_zero _ _ _ w)))

variable {k} in
/-- **Along a map of dg points the sheaf acts as the structure sheaf times the sign.** -/
theorem homologyMapAlong_signSheaf {w w' : (dgPoints (signSpace k) : SSet.{u + 1}) _⦋0⦌}
    (E : SSet.Edge w w') {P Q : SemifreePair k} {f g : P ⟶ Q}
    (hf : IsMapAlong (signSpace k) (signSheaf k) E f)
    (hg : IsMapAlong (signSpace k) (freeSheaf (signSpace k) 0) E g) (n : ℤ)
    (c : P.module.toDGModule.homology n) :
    DGModule.homologyMapAlong (SemifreePair.algMap f) (DGModuleOver.Hom.map f) n c =
      (edgeSign k (E.map (dgPoints.point (signSpace k))).edge : ℤ) •
        DGModule.homologyMapAlong (SemifreePair.algMap g) (DGModuleOver.Hom.map g) n c := by
  refine homologyMapAlong_of_map_eq f g _ (eq_of_ofNerve_mk₁_eq ?_) n c
  refine (SemifreePair.edge_eq_ofNerve f).symm.trans (hf.trans ?_)
  rw [sectionMap_signSheaf]
  refine (LanglandsTheory.SignTwist.twist_app_mk₁ _ _ _ E.edge _ ?_).trans rfl
  refine Eq.trans ?_ (hg.symm.trans (SemifreePair.edge_eq_ofNerve g))
  exact congrArg (fun φ : (dgPoints (signSpace k) : SSet.{u + 1}) ⟶ moduleFamily k =>
    φ.app _ E.edge) ((homVertexEquiv _ _).symm_apply_apply _).symm

end DerivedGeometry
