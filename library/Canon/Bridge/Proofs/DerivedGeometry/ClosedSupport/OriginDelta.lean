import Canon.Bridge.Proofs.DerivedGeometry.ClosedSupport.OriginAssembly
import Canon.Bridge.Proofs.DerivedGeometry.ClosedSupport.OriginPoints
import Canon.Bridge.Proofs.DerivedGeometry.ClosedSupport.TorsionValues
import Canon.Lemmas.DerivedGeometry.ClosedSupport.DeltaConnection
import Canon.Lemmas.DerivedGeometry.ClosedSupport.Sections
import Canon.Lemmas.DerivedGeometry.DeRhamLine.PointClause
import Canon.Lemmas.DerivedGeometry.QCohPullbackColimits
import Canon.Lemmas.DerivedGeometry.ToDeRham
import Canon.Lemmas.DerivedGeometry.UnitSheaf
import Canon.Lemmas.InfinityCat.AdjunctionIdRetract
import Canon.Lemmas.InfinityCat.LocalizationBridgeConverse
import Canon.Lemmas.InfinityCat.UnitVertexObject
import Canon.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence
import Canon.Bridge.Proofs.DerivedGeometry.IndProper.QCohExact

/-!
# The delta module is supported at the origin with fibre the unit

Let the D-modules on the line receive the connections and the complexes over the Weyl algebra,
compatibly with the forgetful functor.  The value at the identity point of the image of the delta
module in degree `-1` is a module torsion at the coordinate with fibre `k` at the origin.  So the
complement of the origin kills the image, and its pullback to the origin is a unit object.

## Main results

* `DerivedGeometry.exists_deltaValue`: the value at the identity point.
* `DerivedGeometry.exists_mem_dmodKilledBy`: the vanishing on a complement.
* `DerivedGeometry.exists_isUnitObject_fibre`: the fibre at the origin.
* `DerivedGeometry.deltaObject_killed_and_fibre`: both, for the image of the delta module.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  InfinityCat.MarkedPair

noncomputable section

namespace InfinityCat

/-- The values of maps equivalent over a base are joined by an invertible edge of their fibre. -/
theorem AreNaturallyEquivalentOver.exists_fibre_edge {C D S : SSet.{u}} {q : D ⟶ S} {G H : C ⟶ D}
    (h : AreNaturallyEquivalentOver q G H) (a : C _⦋0⦌) {s : S _⦋0⦌}
    (hs : (G ≫ q).app _ a = s) :
    ∃ (x y : (fibre q s : SSet.{u}) _⦋0⦌), x.1 = G.app _ a ∧ y.1 = H.app _ a ∧
      ∃ e : Edge x y, IsInvertibleEdge e := by
  subst hs
  obtain ⟨-, K, h₀, h₁, -, hcomp⟩ := h
  obtain ⟨e, heq, he⟩ := hcomp a
  refine ⟨_, _, ?_, ?_, Edge.mk' e, he⟩
  · change D.δ 1 e.1 = _
    rw [heq, ← yonedaEquiv_symm_app_zero, Equiv.symm_apply_apply, ← h₀]
    exact congrArg (K.app _) (Prod.ext (const_app_zero (X := Δ[1]) a _) rfl)
  · change D.δ 0 e.1 = _
    rw [heq, ← yonedaEquiv_symm_app_one, Equiv.symm_apply_apply, ← h₁]
    exact congrArg (K.app _) (Prod.ext (const_app_zero (X := Δ[1]) a _) rfl)

/-- The ends of an invertible edge are isomorphic in the homotopy category. -/
theorem IsInvertibleEdge.nonempty_hoObj_iso {C : SSet.{u}} [Quasicategory C] {x y : C _⦋0⦌}
    {e : Edge x y} (he : IsInvertibleEdge e) : Nonempty (hoObj x ≅ hoObj y) := by
  have := (isInvertibleEdge_iff_isIso_class e).1 he
  exact ⟨@asIso _ _ _ _ _ this⟩

/-- A map keeps isomorphism in the homotopy category. -/
theorem nonempty_hoObj_iso_app {A B : SSet.{u}} (F : A ⟶ B) {x y : A _⦋0⦌}
    (i : Nonempty (hoObj x ≅ hoObj y)) : Nonempty (hoObj (F.app _ x) ≅ hoObj (F.app _ y)) := by
  obtain ⟨i⟩ := i
  exact ⟨(SSet.hoFunctor.map F).toFunctor.mapIso i⟩

/-- An isomorphism reflects isomorphism in the homotopy category. -/
theorem nonempty_hoObj_iso_of_inv {A B : SSet.{u}} (φ : A ≅ B) {x y : B _⦋0⦌}
    (i : Nonempty (hoObj (φ.inv.app _ x) ≅ hoObj (φ.inv.app _ y))) :
    Nonempty (hoObj x ≅ hoObj y) := by
  have h := nonempty_hoObj_iso_app φ.hom i
  rwa [Iso.inv_hom_id_app_apply, Iso.inv_hom_id_app_apply] at h

/-- An equivalence reflects isomorphism in the homotopy category. -/
theorem IsEquivalence.nonempty_hoObj_iso {X Y : SSet.{u}} {F : X ⟶ Y} (hF : IsEquivalence F)
    {x x' : X _⦋0⦌} (i : Nonempty (hoObj (F.app _ x) ≅ hoObj (F.app _ x'))) :
    Nonempty (hoObj x ≅ hoObj x') := by
  obtain ⟨hX, hY, G, h, -⟩ := hF
  obtain ⟨i⟩ := i
  obtain ⟨j⟩ := nonempty_hoObj_iso_of_areNaturallyEquivalent h x
  obtain ⟨j'⟩ := nonempty_hoObj_iso_of_areNaturallyEquivalent h x'
  exact ⟨j ≪≫ (SSet.hoFunctor.map G).toFunctor.mapIso i ≪≫ j'.symm⟩

/-- Along an edge of the base a section changes by transport. -/
theorem exists_sectionsOver_transport {K S X : SSet.{u}} [Quasicategory S] {q : X ⟶ S}
    (hq : IsCoCartesianFibration q) {v : K ⟶ S} (x : (sectionsOver q v) _⦋0⦌) {y y' : K _⦋0⦌}
    (e : Edge y y') {s t : S _⦋0⦌} (f : Edge s t) (he : v.app _ e.edge = f.edge)
    (w : (fibre q s : SSet.{u}) _⦋0⦌)
    (hw : w.1 = (MarkedPair.sectionFamily q (fst K (Δ[0] : SSet.{u}) ≫ v)
      (stdSimplex.obj₀Equiv.symm 0)).app _ (y, x)) :
    ∃ w' : (fibre q t : SSet.{u}) _⦋0⦌,
      w'.1 = (MarkedPair.sectionFamily q (fst K (Δ[0] : SSet.{u}) ≫ v)
        (stdSimplex.obj₀Equiv.symm 0)).app _ (y', x) ∧
      ∀ F : (fibre q s : SSet.{u}) ⟶ fibre q t, IsAssociatedFunctor q f F →
        Nonempty (hoObj (F.app _ w) ≅ hoObj w') := by
  let Φ := MarkedPair.sectionFamily q (fst K (Δ[0] : SSet.{u}) ≫ v) (stdSimplex.obj₀Equiv.symm 0)
  let p := (e.edge, (sectionsOver q v).σ 0 x)
  let E := Φ.app (op ⦋1⦌) p
  have hqE : q.app _ E = f.edge := by
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app (MarkedPair.sectionFamily_comp (q := q)
      (g := fst K (Δ[0] : SSet.{u}) ≫ v) (t := stdSimplex.obj₀Equiv.symm 0)) (op ⦋1⦌))
        p
    rw [baseAt_fst] at h
    exact h.trans he
  have h₁ : X.δ 1 E = w.1 := by
    rw [hw]
    exact (δ_naturality_apply Φ 1 _).symm.trans (congrArg (fun z => Φ.app _ z)
      (Prod.ext e.src_eq (δ_comp_σ_succ_apply (i := (0 : Fin 1)) x)))
  have h₀ : X.δ 0 E = Φ.app _ (y', x) :=
    (δ_naturality_apply Φ 0 _).symm.trans (congrArg (fun z => Φ.app _ z)
      (Prod.ext e.tgt_eq (δ_comp_σ_self_apply (i := (0 : Fin 1)) x)))
  have hE := MarkedPair.isCoCartesianEdge_sectionFamily (q := q) (g := fst K (Δ[0] : SSet.{u}) ≫ v)
    (t := stdSimplex.obj₀Equiv.symm 0) e.edge x
  let w' : (fibre q t : SSet.{u}) _⦋0⦌ := ⟨X.δ 0 E, (vertex_mem_fibre_iff _ _ _).2
    ((δ_naturality_apply q 0 E).trans ((congrArg (S.δ 0) hqE).trans f.tgt_eq))⟩
  refine ⟨w', h₀, fun F hF => ?_⟩
  exact hF.nonempty_hoObj_iso hq w (e := E) hE hqE h₁ (y := w') rfl

end InfinityCat

namespace DerivedGeometry

open DeRhamLine (linePrestack)

open Prestack ClosedSupport CommDGAlgCat

variable {k : Type u} [Field k] [CharZero k]

/-- The value of the sections of a D-module at a dg point is its evaluation. -/
theorem fibre_value_eq {Y : Prestack k} (M : (QCoh Y : SSet.{u + 1}) _⦋0⦌)
    (y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) :
    ((moduleFibreIso ((dgPoints.algebra Y).app _ y)).inv.app _
        ((underlyingEvaluation Y y).app _ M)).1 =
      (pointsSectionFamily Y).app _
        (y, (sectionsIso (isCoCartesianFibration_moduleFamilyProj k) Y).inv.app _ M) := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app
    (sectionsIso_hom_comp_underlyingEvaluation
    (isCoCartesianFibration_moduleFamilyProj k) Y y) (op ⦋0⦌))
      ((sectionsIso (isCoCartesianFibration_moduleFamilyProj k) Y).inv.app _ M)
  simp only [NatTrans.comp_app_apply, Iso.inv_hom_id_app_apply] at h
  refine h.trans (congrArg (fun z => (pointsSectionFamily Y).app _ z) (Prod.ext ?_ rfl))
  exact const_app_zero (X := sectionsOver (moduleOneProj k) (dgPoints.algebra Y)) y _

/-- The sections of a pullback are the restriction of the sections. -/
theorem sectionsIso_inv_underlyingPullback {X Y : Prestack k} (f : X ⟶ Y)
    (M : (QCoh Y : SSet.{u + 1}) _⦋0⦌) :
    (sectionsIso (isCoCartesianFibration_moduleFamilyProj k) X).inv.app _
        ((underlyingPullback f).app _ M) =
      (restriction (moduleOneProj k) (dgPointsMap f) (dgPointsMap_algebra f)).app _
        ((sectionsIso (isCoCartesianFibration_moduleFamilyProj k) Y).inv.app _ M) := by
  rw [underlyingPullback_eq_restriction (isCoCartesianFibration_moduleFamilyProj k) f]
  exact Iso.hom_inv_id_app_apply (sectionsIso (isCoCartesianFibration_moduleFamilyProj k) X) _ _

omit [CharZero k] in
/-- The values of a restricted section. -/
theorem pointsSectionFamily_restriction [Algebra ℚ k] {X Y : Prestack k} (f : X ⟶ Y)
    (x : (sectionsOver (moduleOneProj k) (dgPoints.algebra Y)) _⦋0⦌)
    (y : (dgPoints X : SSet.{u + 1}) _⦋0⦌) :
    (pointsSectionFamily X).app _
        (y, (restriction (moduleOneProj k) (dgPointsMap f) (dgPointsMap_algebra f)).app _ x) =
      (pointsSectionFamily Y).app _ ((dgPointsMap f).app _ y, x) :=
  congrArg (fun m => m.app (op ⦋0⦌) (y, x))
    (restriction_family (q := moduleOneProj k) (dgPointsMap f) (dgPointsMap_algebra f))

/-- The polynomial coordinate as a cycle of degree zero. -/
abbrev coordinateCycle : zeroCycles (polynomialDGAlgebra k 1).1 :=
  polynomialCycleHom (MvPolynomial.X 0)

variable (k) in
/-- The delta module in degree `-1`. -/
abbrev deltaComplex : ChainComplex (ModuleCat.{u} (WeylAlgebra k (Fin 1))) ℤ :=
  (HomologicalComplex.single _ (ComplexShape.down ℤ) (-1)).obj (WeylAlgebra.principalParts k)

variable {q : linePrestack k ⟶ deRham (linePrestack k)}
  {Λ : nerve (ConnectionTuples (lineDerivation k)) ⟶ DModTensor (linePrestack k)}
  {F : nerve (ChainComplex (ModuleCat.{u} (WeylAlgebra k (Fin 1))) ℤ) ⟶ DMod (linePrestack k)}
  (hΛ : AreNaturallyEquivalentOver (modProj _)
    (Λ ≫ Prestack.pullback q ≫
      evaluation (linePrestack k) (Spec.dgIdentityPoint (algebraVertex (polynomialDGAlgebra k 1))))
    (nerveMap (ConnectionTuples.forget (lineDerivation k)) ≫
      constantForms (polynomialDGAlgebra k 1)))
  (hF : IsLocalization F {e | QuasiIso (show ComposableArrows
    (ChainComplex (ModuleCat.{u} (WeylAlgebra k (Fin 1))) ℤ) 1 from e).hom})
  (hFΛ : AreNaturallyEquivalentOver (qcohProj (deRham (linePrestack k)))
    (nerveMap (toWeylComplex k) ≫ F ≫ (DMod (linePrestack k)).ι)
    (nerveMap (ConnectionModule.single (lineDerivation k)) ≫ Λ))

/-- The image of the delta module. -/
abbrev deltaObject (F : nerve (ChainComplex (ModuleCat.{u} (WeylAlgebra k (Fin 1))) ℤ) ⟶
    DMod (linePrestack k)) : (DMod (linePrestack k) : SSet.{u + 1}) _⦋0⦌ :=
  F.app _ (ComposableArrows.mk₀ (deltaComplex k))

include hΛ hF hFΛ in
/-- **The value at the identity point.**  A connection whose complex resolves the delta module
gives its value. -/
theorem exists_deltaValue (M : ConnectionModule (lineDerivation k))
    (g : (toWeylComplex k).obj M ⟶ deltaComplex k) (hg : QuasiIso g) :
    Nonempty (SSet.hoObj ((underlyingEvaluation (deRham (linePrestack k)) (lineImagePoint q)).app _
        (deltaObject F)) ≅
      SSet.hoObj (moduleObject (polynomialDGAlgebra k 1) M.toSemifree)) := by
  have := quasicategory_dgAlgebra k
  have : Quasicategory (DMod (linePrestack k) : SSet.{u + 1}) := hF.1
  have : Quasicategory (InfinityCat.underlying (modProj ((dgPoints.algebra (linePrestack k)).app _
      (Spec.dgIdentityPoint (algebraVertex (polynomialDGAlgebra k 1))))) : SSet.{u + 1}) :=
    quasicategory_moduleCategory (polynomialDGAlgebra k 1)
  -- the localisation inverts the resolution
  have hinv := (isLocalizationAt_mem_of_isLocalization hF).1 (ComposableArrows.mk₁ g) hg
  let ef : SSet.Edge (F.app _ (ComposableArrows.mk₀ ((toWeylComplex k).obj M))) (deltaObject F) :=
    (nerve.edgeMk g).map F
  have hef : IsInvertibleEdge ef :=
    (isInvertibleEdge_iff_isIso_class ef).2 ((SSet.isInvertibleEdge_iff_isIso_homMk ef).1 hinv)
  obtain ⟨i₁⟩ := hef.nonempty_hoObj_iso
  -- the complex of a connection and the connection
  let a : (nerve (ConnectionModule (lineDerivation k))) _⦋0⦌ := ComposableArrows.mk₀ M
  obtain ⟨x, y, hx, hy, e, he⟩ := hFΛ.exists_fibre_edge a (s := NFin.pt.{u + 1} 1)
    ((congrArg (fun z => (qcohProj (deRham (linePrestack k))).app _ z)
      (congrArg Subtype.val (rfl : F.app _ ((nerveMap (toWeylComplex k)).app _ a) = _))).trans
      ((vertex_mem_fibre_iff _ _ _).1 (F.app _ ((nerveMap (toWeylComplex k)).app _ a)).2))
  obtain rfl : x = F.app _ ((nerveMap (toWeylComplex k)).app _ a) := Subtype.ext hx
  obtain ⟨i₂⟩ := he.nonempty_hoObj_iso
  -- forgetting
  let a' : (nerve (ConnectionTuples (lineDerivation k))) _⦋0⦌ :=
    (nerveMap (ConnectionModule.single (lineDerivation k))).app _ a
  let ev := underlyingEvaluation (deRham (linePrestack k)) (lineImagePoint q)
  have hxev : ((Λ ≫ Prestack.pullback q ≫ evaluation (linePrestack k)
      (Spec.dgIdentityPoint (algebraVertex (polynomialDGAlgebra k 1)))).app _ a') =
      (ev.app _ y).1 := by
    refine Subtype.ext ?_
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app
      (pullback_evaluation_ι q (Spec.dgIdentityPoint (algebraVertex (polynomialDGAlgebra k 1))))
        (op ⦋0⦌)) (Λ.app _ a')
    exact h.trans (congrArg (fun z => ((evaluation (deRham (linePrestack k))
      (lineImagePoint q)).app _ z).1) hy.symm)
  obtain ⟨x', y', hx', hy', e', he'⟩ := hΛ.exists_fibre_edge a' (s := NFin.pt.{u + 1} 1)
    ((congrArg ((modProj _).app _) hxev).trans
      ((vertex_mem_fibre_iff _ _ _).1 (ev.app _ y).2))
  obtain ⟨i₃⟩ := he'.nonempty_hoObj_iso
  obtain rfl : x' = ev.app _ y := Subtype.ext (hx'.trans hxev)
  obtain rfl : y' = moduleObject (polynomialDGAlgebra k 1) M.toSemifree := Subtype.ext
    (hy'.trans (Subtype.ext (congrArg ((CoherentNerve.ofNerve (moduleTuples k).Obj).app _)
      (ComposableArrows.ext₀ (F := _) (G := _) rfl))))
  have ha : ComposableArrows.mk₀ ((toWeylComplex k).obj M) = (nerveMap (toWeylComplex k)).app _ a :=
    ComposableArrows.ext₀ rfl
  rw [← ha] at i₂
  obtain ⟨j⟩ := nonempty_hoObj_iso_app ev ⟨i₁.symm ≪≫ i₂⟩
  exact ⟨j.trans i₃⟩

variable {ε : (polynomialDGAlgebra k 1).1 ⟶ groundAlgebra k}
  (hε : ∀ p : MvPolynomial (Fin 1) k, ε.hom.toAlgHom p = MvPolynomial.constantCoeff p)
  (hq : IsToDeRham q)
  {o : Spec ((toAnimated k).app _ (algebraVertex (groundSemifree k))) ⟶ linePrestack k}
  (ho : IsMapOfAlgebraEdge ((algebraEdge (R := polynomialDGAlgebra k 1)
    (S := groundSemifree k) ε).map (toAnimated k)) o)
  {M : (DMod (linePrestack k) : SSet.{u + 1}) _⦋0⦌}
  {N : SemifreeModule (polynomialDGAlgebra k 1).1.obj}
  (hM : Nonempty (SSet.hoObj ((underlyingEvaluation (deRham (linePrestack k))
      (lineImagePoint q)).app _ M) ≅ SSet.hoObj (moduleObject (polynomialDGAlgebra k 1) N)))

include hM in
/-- The value at the identity point, in the family of modules. -/
theorem nonempty_iso_fibreObject :
    Nonempty (SSet.hoObj ((moduleFibreIso (algebraVertex (polynomialDGAlgebra k 1))).inv.app _
        ((underlyingEvaluation (deRham (linePrestack k)) (lineImagePoint q)).app _ M)) ≅
      SSet.hoObj (fibreObject N)) :=
  nonempty_hoObj_iso_app (moduleFibreIso (algebraVertex (polynomialDGAlgebra k 1))).inv hM

include hε hq ho hM in
/-- **A D-module on the line torsion at the coordinate is killed on some complement of the
origin.** -/
theorem exists_mem_dmodKilledBy
    (hN : N.toDGModule.IsTorsionAt (MvPolynomial.X 0 : MvPolynomial (Fin 1) k)) :
    ∃ (U : Prestack k) (j : U ⟶ linePrestack k), IsClosedImmersionWithComplement o j ∧
      M ∈ (dmodKilledBy j).obj (op ⦋0⦌) := by
  have := quasicategory_dgAlgebra k
  obtain ⟨U, j, hj, x, hx, hu⟩ := exists_isClosedImmersionWithComplement_line_function k o
  refine ⟨U, j, hj, ?_⟩
  have hfam := isCoCartesianFibration_moduleFamilyProj k
  have hq₁ : IsCoCartesianFibration (moduleOneProj k) :=
    hfam.of_isPullback isPullback_moduleOneProj
  obtain ⟨hfib, hzero⟩ := zero_modules hfam exists_isPresentable_moduleCategory
    (fun R => isStableCategory_moduleCategory R) exists_adjunction_baseChange
  rw [← Iso.inv_hom_id_app_apply (sectionsIso hfam (deRham (linePrestack k))) (op ⦋0⦌) M]
  refine (mem_dmodKilledBy_iff_values hfam hfib hzero _).2 fun b => ?_
  obtain ⟨R, hb⟩ := exists_algebraVertex_eq ((dgPoints.algebra (deRham U)).app _ b)
  obtain ⟨g, hg, e, he⟩ := exists_edge_complement (q := q) (j := j) hε ho hq
    ((congrArg (fun m => m.app _ (Spec.identityPoint _)) (Hom.points_proj o)).trans
      (Spec.proj_identityPoint _)) (x := x) hx (fun p => by with_reducible exact hu p) b hb.symm
  obtain ⟨v', hv', hiso⟩ := exists_sectionsOver_transport hq₁
    ((sectionsIso hfam (deRham (linePrestack k))).inv.app _ M) e (algebraEdge g) he
    ((moduleFibreIso (algebraVertex (polynomialDGAlgebra k 1))).inv.app _
      ((underlyingEvaluation (deRham (linePrestack k)) (lineImagePoint q)).app _ M))
    (fibre_value_eq M (lineImagePoint q))
  obtain ⟨T, hT⟩ := hq₁.exists_isAssociatedFunctor (algebraEdge g)
  obtain ⟨i⟩ := nonempty_iso_fibreObject hM
  obtain ⟨i'⟩ := hiso T hT
  have htor : (fibreModule ((moduleFibreIso (algebraVertex (polynomialDGAlgebra k 1))).inv.app _
      ((underlyingEvaluation (deRham (linePrestack k)) (lineImagePoint q)).app _
        M))).toDGModule.IsTorsionAt
        (coordinateCycle (k := k)).1 :=
    isTorsionAt_fibreModule_of_iso i.symm (by rw [fibreModule_fibreObject]; exact hN)
  refine ⟨_, v', isZeroVertex_of_isTorsionAt (c := fun _ : Unit => zeroCyclesMap g coordinateCycle)
    (Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨(), rfl⟩) hg) (fun _ => ?_), hv'⟩
  exact isTorsionAt_fibreModule_of_iso i' (isTorsionAt_transport rfl hT coordinateCycle htor)

include hε hq ho hM in
/-- **A D-module on the line with fibre `k` at the origin pulls back to a unit object.** -/
theorem exists_isUnitObject_fibre
    (hN : ∃ f : (SemifreeModule.unit (groundAlgebra k).obj).toDGModule ⟶
        (N.baseChange ε.hom).toDGModule, DGModule.quasiIsomorphisms (groundAlgebra k).obj f) :
    ∃ h, SymmetricMonoidalInfinityCategory.IsUnitObject
      ⟨_, qcohProj (deRham (Spec ((toAnimated k).app _ (algebraVertex (groundSemifree k))))), h⟩
        ((underlyingPullback (deRhamMap o)).app _ M) := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  let P := Spec ((toAnimated k).app _ (algebraVertex (groundSemifree k)))
  have hfam := isCoCartesianFibration_moduleFamilyProj k
  have hq₁ : IsCoCartesianFibration (moduleOneProj k) :=
    hfam.of_isPullback isPullback_moduleOneProj
  obtain ⟨η, -⟩ := exists_isToDeRham P
  let y : (dgPoints (deRham P) : SSet.{u + 1}) _⦋0⦌ :=
    (dgPointsMap η).app _ (Spec.dgIdentityPoint (algebraVertex (groundSemifree k)))
  have hy : InfinityCat.IsStronglyInitial y :=
    (isStronglyInitial_dgPoint_iff _ (trivialFibrations_deRham _
      (trivialFibrations_spec_ground (isEquivalence_toAnimated k))) y).1
        (isStronglyInitial_groundSemifree k)
  have hP := quasicategory_qcoh (deRham P)
  have := quasicategory_moduleCategory (groundSemifree k)
  -- evaluation is an equivalence
  have hev : InfinityCat.IsEquivalence (underlyingEvaluation (deRham P) y) := by
    have : Quasicategory (InfinityCat.underlying
        (modProj ((dgPoints.algebra (deRham P)).app _ y)) : SSet.{u + 1}) :=
      quasicategory_moduleCategory (groundSemifree k)
    obtain ⟨e, he, hc⟩ := exists_isEquivalence_of_isStronglyInitial hfam (deRham P) hy
    suffices h : underlyingEvaluation (deRham P) y = e by rwa [h]
    exact (cancel_mono (InfinityCat.underlying (modProj _)).ι).1
      ((Subcomplex.lift_ι _ _).trans hc.symm)
  -- the value of the pullback
  obtain ⟨e, he⟩ := exists_edge_origin (q := q) hε ho hq y rfl
  obtain ⟨v', hv', hiso⟩ := exists_sectionsOver_transport hq₁
    ((sectionsIso hfam (deRham (linePrestack k))).inv.app _ M) e
    (algebraEdge (R := polynomialDGAlgebra k 1) (S := groundSemifree k) ε) he
    ((moduleFibreIso (algebraVertex (polynomialDGAlgebra k 1))).inv.app _
      ((underlyingEvaluation (deRham (linePrestack k)) (lineImagePoint q)).app _ M))
    (fibre_value_eq M (lineImagePoint q))
  let G := (underlyingPullback (deRhamMap o)).app _ M
  obtain rfl : v' = (moduleFibreIso (algebraVertex (groundSemifree k))).inv.app _
      ((underlyingEvaluation (deRham P) y).app _ G) := by
    refine Subtype.ext (hv'.trans ((fibre_value_eq G y).trans ?_).symm)
    rw [sectionsIso_inv_underlyingPullback (deRhamMap o) M]
    exact pointsSectionFamily_restriction (deRhamMap o) _ y
  obtain ⟨T, hT⟩ := hq₁.exists_isAssociatedFunctor
    (algebraEdge (R := polynomialDGAlgebra k 1) (S := groundSemifree k) ε)
  obtain ⟨i⟩ := nonempty_iso_fibreObject hM
  obtain ⟨i'⟩ := hiso T hT
  obtain ⟨i''⟩ := nonempty_hoObj_iso_transport rfl hT (fibreObject N)
  rw [fibreModule_fibreObject] at i''
  obtain ⟨f, hf⟩ := hN
  obtain ⟨j⟩ := nonempty_hoObj_iso_of_quasiIso (R := groundSemifree k)
    (M := SemifreeModule.unit (groundAlgebra k).obj) hf
  obtain ⟨i₁⟩ := nonempty_hoObj_iso_app T ⟨i⟩
  obtain ⟨k₁⟩ := nonempty_hoObj_iso_of_inv (moduleFibreIso (algebraVertex (groundSemifree k)))
    (y := moduleObject (groundSemifree k) (N.baseChange ε.hom)) ⟨i'.symm ≪≫ i₁ ≪≫ i''⟩
  have key : Nonempty (SSet.hoObj ((underlyingEvaluation (deRham P) y).app _ G) ≅
      SSet.hoObj (moduleObject (groundSemifree k) (SemifreeModule.unit (groundAlgebra k).obj))) :=
    ⟨k₁ ≪≫ j.symm⟩
  have hO : (underlyingEvaluation (deRham P) y).app _ (structureSheaf (deRham P)) =
      moduleObject (groundSemifree k) (SemifreeModule.unit (groundAlgebra k).obj) :=
    Subtype.ext (Subtype.ext ((evaluation_structureSheaf (deRham P) y).trans
      (unitSection_algebraVertex (groundSemifree k))))
  rw [← hO] at key
  obtain ⟨i₀⟩ := hev.nonempty_hoObj_iso key
  obtain ⟨a, ha⟩ := TwoCells.exists_homMk_eq i₀.hom
  have ha' : IsInvertibleEdge a :=
    (isInvertibleEdge_iff_isIso_class a).2 (ha ▸ i₀.isIso_hom)
  exact ⟨isSymmetricMonoidal_qcohProj (isCoCartesianFamily_moduleFamilyProj k) (deRham P),
    IsUnitVertex.isUnitObject _ (IsUnitVertex.of_isInvertibleEdge
      (isSymmetricMonoidal_qcohProj (isCoCartesianFamily_moduleFamilyProj k)
        (deRham P)).isCoCartesianFibration.1 (isUnitVertex_structureSheaf (deRham P)) ha')⟩

include hΛ hF hFΛ hε hq ho in
/-- **The image of the delta module is killed on every complement of the origin and has a unit
object as fibre there.** -/
theorem deltaObject_killed_and_fibre
    (hclosed : ∀ (X Z U : Prestack k) (i : Z ⟶ X) (j : U ⟶ X),
      IsClosedImmersionWithComplement i j →
        ∃ L : (DMod Z : SSet.{u + 1}) ⟶ DMod X,
          IsLeftAdjoint L (underlyingPullback (deRhamMap i)) ∧ InfinityCat.IsFullyFaithful L ∧
            essentialImage L = dmodKilledBy j) :
    (∀ (U : Prestack k) (j : U ⟶ linePrestack k), IsClosedImmersionWithComplement o j →
      deltaObject F ∈ (dmodKilledBy j).obj (op ⦋0⦌)) ∧
    ∃ h, SymmetricMonoidalInfinityCategory.IsUnitObject
      ⟨_, qcohProj (deRham (Spec ((toAnimated k).app _ (algebraVertex (groundSemifree k))))), h⟩
        ((underlyingPullback (deRhamMap o)).app _ (deltaObject F)) := by
  obtain ⟨M, g, hg, htor, hf⟩ := exists_deltaConnection k hε
  have hM := exists_deltaValue hΛ hF hFΛ M g hg
  refine ⟨fun U j hj => ?_, exists_isUnitObject_fibre hε hq ho hM hf⟩
  obtain ⟨U₀, j₀, hj₀, hmem⟩ := exists_mem_dmodKilledBy hε hq ho hM htor
  obtain ⟨L₀, hL₀, hff₀, himg₀⟩ := hclosed _ _ _ o j₀ hj₀
  obtain ⟨L, hL, -, himg⟩ := hclosed _ _ _ o j hj
  have := quasicategory_dgAlgebra k
  have := quasicategory_qcoh
    (deRham (Spec ((toAnimated k).app _ (algebraVertex (groundSemifree k)))))
  have := quasicategory_qcoh (deRham (linePrestack k))
  obtain ⟨e, he⟩ := hL.exists_edge_app_of_mem_essentialImage hL₀ hff₀ (himg₀.symm ▸ hmem)
    ⟨Iso.refl _⟩
  rw [← himg]
  exact (vertex_mem_fullSubcomplex_iff _).2 ⟨_, e, he⟩

end DerivedGeometry

end
