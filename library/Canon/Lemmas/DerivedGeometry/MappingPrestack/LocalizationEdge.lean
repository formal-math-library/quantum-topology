import Canon.Lemmas.DerivedGeometry.HomotopyGroups.CycleMaps
import Canon.Lemmas.DerivedGeometry.MappingPrestack.CoverDescent
import Canon.Lemmas.DerivedGeometry.MappingPrestack.FibreProductMaps
import Canon.Lemmas.DerivedGeometry.MappingPrestack.SliceInitial
import Canon.Lemmas.DerivedGeometry.MappingPrestack.SliceNerve
import Canon.Lemmas.DerivedGeometry.MappingPrestack.TrivialCells
import Canon.Lemmas.DerivedGeometry.EtaleLift.SquareCoCartesian
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Localisation.ZeroHomology
import Canon.Lemmas.InfinityCat.CoCartesianQuasicategoryBase
import Canon.Lemmas.InfinityCat.NerveFibration
import Canon.Lemmas.InfinityCat.NerveInnerFibration

/-!
# Localisations as coCartesian edges of semifree algebras

The map of a semifree algebra to its localisation at a cycle of degree zero gives an edge that is
coCartesian over `H₀`, and so does its composite with the extension by contractible pairs of
cells.  A coCartesian edge along which a class becomes invertible, universally on `H₀`, is
strongly initial among the arrows that invert the class.

## Main results

* `DerivedGeometry.InvertsUniversally`: universal inversion of an element.
* `DerivedGeometry.dgEdge`: the edge of a map of semifree algebras.
* `DerivedGeometry.Localisation.isCoCartesianEdge_incl`: localisations.
* `DerivedGeometry.exists_isStronglyInitial_unitArrows`: initiality.
-/

universe u

open CategoryTheory Simplicial Opposite SimplicialCategory InfinityCat InfinityCat.LeftLocalization
open CommDGAlgCat (zeroCycles zeroBoundaries zeroCyclesMap toZeroHomology zeroHomologyMap)

noncomputable section

namespace DerivedGeometry

/-- The element `r` becomes invertible under `F`, and `F` is universal with this property. -/
def InvertsUniversally {k : Type u} [CommRing k] {P Q : CommAlgCat.{u} k} (F : P ⟶ Q) (r : P) :
    Prop :=
  IsUnit (F.hom r) ∧ ∀ (T : CommAlgCat.{u} k) (g : P ⟶ T), IsUnit (g.hom r) → ∃! h, F ≫ h = g

/-- A map isomorphic to a localisation at an element inverts it universally. -/
theorem existsUnique_of_isLocalization_away {k : Type u} [CommRing k] {R' E' : Type u}
    [CommRing R'] [Algebra k R'] [CommRing E'] [Algebra k E'] (φ : R' →ₐ[k] E') {x : R'}
    (hloc : letI := φ.toRingHom.toAlgebra; IsLocalization.Away x E')
    {A B : CommAlgCat.{u} k} (κ : CommAlgCat.of k R' ⟶ A) (κ' : CommAlgCat.of k E' ⟶ B)
    (F : A ⟶ B) [IsIso κ] [IsIso κ'] (hsq : κ ≫ F = CommAlgCat.ofHom φ ≫ κ') :
    IsUnit (F.hom (κ.hom x)) ∧
      ∀ (T : CommAlgCat.{u} k) (g : A ⟶ T), IsUnit (g.hom (κ.hom x)) → ∃! h, F ≫ h = g := by
  let := φ.toRingHom.toAlgebra
  refine ⟨(congrArg (fun G : CommAlgCat.of k R' ⟶ B => G.hom x) hsq :
      F.hom (κ.hom x) = κ'.hom (φ x)) ▸
    (IsLocalization.Away.algebraMap_isUnit (S := E') x).map κ'.hom, fun T g hg => ?_⟩
  let g' : R' →ₐ[k] T := (κ ≫ g).hom
  let l : E' →ₐ[k] T :=
    { IsLocalization.Away.lift (S := E') x (g := g'.toRingHom) hg with
      commutes' := fun c => by
        show IsLocalization.Away.lift (S := E') x (g := g'.toRingHom) hg (algebraMap k E' c) = _
        rw [← φ.commutes c]
        exact (IsLocalization.Away.lift_eq (S := E') x hg _).trans (g'.commutes c) }
  refine ⟨inv κ' ≫ CommAlgCat.ofHom l, ?_, fun h hh => ?_⟩
  · simp only [← cancel_epi κ, reassoc_of% hsq, IsIso.hom_inv_id_assoc]
    exact CommAlgCat.hom_ext (AlgHom.ext fun y => IsLocalization.Away.lift_eq (S := E') x hg y)
  · rw [← cancel_epi κ', IsIso.hom_inv_id_assoc]
    refine CommAlgCat.hom_ext (AlgHom.coe_ringHom_injective ?_)
    refine IsLocalization.ringHom_ext (Submonoid.powers x)
      (RingHom.ext fun y => Eq.trans ?_ (IsLocalization.Away.lift_eq (S := E') x hg y).symm)
    show (CommAlgCat.ofHom φ ≫ κ' ≫ h).hom y = (κ ≫ g).hom y
    rw [← hh, reassoc_of% hsq]

section Initial

variable {k : Type u} [CommRing k] {B : SSet.{u + 1}} (π : B ⟶ nerve (CommAlgCat.{u} k))

/-- Unique factorisation through the morphism of an edge of a nerve depends only on its
simplex. -/
theorem existsUnique_comp_homEquiv_congr {D : Type*} [Category D] {x y y' : (nerve D) _⦋0⦌}
    (e : SSet.Edge x y) (e' : SSet.Edge x y') (h : e.edge = e'.edge) {T : D}
    (g : nerveEquiv x ⟶ T) (H : ∃! f, nerve.homEquiv e ≫ f = g) :
    ∃! f, nerve.homEquiv e' ≫ f = g := by
  obtain rfl : y = y' := e.tgt_eq.symm.trans ((congrArg ((nerve D).δ 0) h).trans e'.tgt_eq)
  rwa [← SSet.Edge.ext h]

/-- **Universal inversion gives initiality.** A coCartesian edge on whose image a class becomes
invertible, universally, is strongly initial among the arrows that invert the class. -/
theorem exists_isStronglyInitial_unitArrows [SSet.InnerFibration π] {s t : B _⦋0⦌}
    (e : SSet.Edge s t) (he : IsCoCartesianEdge π e.edge) (r : pointRing π (𝟙 B) s)
    (hr : IsUnit ((edgeMap π e).hom r))
    (huniv : ∀ (T : CommAlgCat.{u} k) (g : pointRing π (𝟙 B) s ⟶ T), IsUnit (g.hom r) →
      ∃! f, edgeMap π e ≫ f = g) :
    ∃ (c : (slice s) _⦋0⦌) (hc : c ∈ unitArrows π ![r]),
      (sliceEdge c).edge = e.edge ∧
        IsStronglyInitial (X := (fullSubcomplex (slice s) (unitArrows π ![r]) : SSet.{u + 1}))
          ⟨c, (vertex_mem_fullSubcomplex_iff _).2 hc⟩ := by
  obtain ⟨c, hct, hce⟩ := exists_sliceEdge_eq e
  have hc : c ∈ unitArrows π ![r] := ⟨0, (isUnit_edgeMap_congr π _ _ hce r).2 hr⟩
  refine ⟨c, hc, hce, ?_⟩
  let r' : pointRing (𝟙 (nerve (CommAlgCat.{u} k))) (𝟙 _) (π.app _ s) := r
  let P : Set ((slice (π.app _ s)) _⦋0⦌) :=
    {a | IsUnit ((edgeMap (𝟙 (nerve (CommAlgCat.{u} k))) (sliceEdge a)).hom r')}
  have key : ∀ a : (slice s) _⦋0⦌, (sliceEdge ((sliceMap π s).app _ a)).edge =
      ((sliceEdge a).map π).edge := fun a => (map_sliceEdge_edge π s a).symm
  have hunit : ∀ a : (slice s) _⦋0⦌, (sliceMap π s).app _ a ∈ P ↔ a ∈ unitArrows π ![r] :=
    fun a => by
      refine Iff.trans (isUnit_edgeMap_congr (𝟙 (nerve (CommAlgCat.{u} k))) _ _ (key a) r') ?_
      exact ⟨fun h => ⟨0, h⟩, fun ⟨i, h⟩ => by fin_cases i; exact h⟩
  have hset : unitArrows π ![r] = {a | (sliceMap π s).app _ a ∈ P} :=
    Set.ext fun a => (hunit a).symm
  have hcP : (sliceMap π s).app _ c ∈ P := (hunit c).2 hc
  have hmain := isStronglyInitial_preimage_sliceMap π c (by rw [hce]; exact he) P hcP
    (isStronglyInitial_fullSubcomplex_slice_nerve (D := CommAlgCat.{u} k) (P := P)
      (fun {a b} ε ha => by
        show IsUnit ((edgeMap (𝟙 (nerve (CommAlgCat.{u} k))) (sliceEdge b)).hom r')
        rw [← edgeMap_sliceEdge_comp (𝟙 (nerve (CommAlgCat.{u} k))) ε]
        exact ha.map (edgeMap (𝟙 (nerve (CommAlgCat.{u} k))) (ε.map (sliceEnd _))).hom)
      ((sliceMap π s).app _ c) hcP fun a ha =>
        existsUnique_comp_homEquiv_congr (e.map π) _
          ((congrArg (π.app _) hce).symm.trans (key c).symm) _
          (huniv _ (nerve.homEquiv (sliceEdge a)) ha))
  revert hmain
  revert hc
  rw [hset]
  exact fun _ h => h

end Initial

variable {k : Type u} [CommRing k] {X Y Z : (semifreeAlgebras k).Obj}

/-- The vertex of a semifree algebra. -/
abbrev dgVertex (X : (semifreeAlgebras k).Obj) : (DGAlgebra k) _⦋0⦌ :=
  (CoherentNerve.ofNerve _).app _ (nerveEquiv.symm X)

/-- The edge of a map of semifree algebras. -/
def dgEdge (f : X.1 ⟶ Y.1) : SSet.Edge (dgVertex X) (dgVertex Y) :=
  (nerve.edgeMk (homOfMap f : X ⟶ Y)).map (CoherentNerve.ofNerve _)

/-- The comparison of `H₀` of an algebra with the value of `H₀` on semifree algebras. -/
def constantsClass (X : (semifreeAlgebras k).Obj) :
    CommAlgCat.of k X.1.zeroHomology ⟶ (semifreeZeroHomology k).obj X :=
  CommAlgCat.ofHom (zeroHomologyMap (constants X.1 (op ⦋0⦌)))

/-- The comparison is natural. -/
theorem constantsClass_naturality (f : X.1 ⟶ Y.1) :
    constantsClass X ≫ (semifreeZeroHomology k).map (homOfMap f) =
      CommAlgCat.ofHom (zeroHomologyMap f) ≫ constantsClass Y := by
  refine CommAlgCat.hom_ext ((CommDGAlgCat.zeroHomologyMap_comp (constants X.1 (op ⦋0⦌))
    ((tensorFormsHom f).app (op ⦋0⦌))).symm.trans ?_)
  exact (congrArg zeroHomologyMap (constants_tensorFormsHom f (op ⦋0⦌))).trans
    (CommDGAlgCat.zeroHomologyMap_comp f _)

/-- The comparison is an isomorphism. -/
theorem isIso_constantsClass (X : (semifreeAlgebras k).Obj) : IsIso (constantsClass X) := by
  have := isIso_of_bijective_toAlgHom _ (bijective_constants_zero X.1)
  refine ⟨CommAlgCat.ofHom (zeroHomologyMap (inv (constants X.1 (op ⦋0⦌)))), ?_, ?_⟩ <;>
    refine CommAlgCat.hom_ext ((CommDGAlgCat.zeroHomologyMap_comp _ _).symm.trans ?_)
  · rw [IsIso.hom_inv_id, CommDGAlgCat.zeroHomologyMap_id]
    rfl
  · rw [IsIso.inv_hom_id, CommDGAlgCat.zeroHomologyMap_id]
    rfl

variable [Algebra ℚ k]

/-- The inner fibration of `H₀`. -/
theorem innerFibration_dgAlgebraPiZero : SSet.InnerFibration (dgAlgebraPiZero k) :=
  have := quasicategory_dgAlgebra (k := k)
  innerFibration_of_quasicategory_nerve _

/-- The algebra of the vertex of a semifree algebra. -/
theorem pointRing_dgVertex (X : (semifreeAlgebras k).Obj) :
    pointRing (dgAlgebraPiZero k) (𝟙 _) (dgVertex X) = (semifreeZeroHomology k).obj X :=
  congrArg (fun c : ComposableArrows (CommAlgCat.{u} k) 0 => c.obj 0)
    (CoherentNerve.toNerveApp_ofOrderFunctor isConstantOnEdges_semifreeZeroHomology 0
      (ComposableArrows.mk₀ X))

/-- The map of algebras of the edge of a map. -/
theorem edgeMap_dgEdge (f : X.1 ⟶ Y.1) :
    edgeMap (dgAlgebraPiZero k) (dgEdge f) = eqToHom (pointRing_dgVertex X) ≫
      (semifreeZeroHomology k).map (homOfMap f : X ⟶ Y) ≫ eqToHom (pointRing_dgVertex Y).symm := by
  have h : ((dgEdge f).map (𝟙 (DGAlgebra k) ≫ dgAlgebraPiZero k)).edge =
      ComposableArrows.mk₁ ((semifreeZeroHomology k).map (homOfMap f : X ⟶ Y)) :=
    (CoherentNerve.toNerveApp_ofOrderFunctor isConstantOnEdges_semifreeZeroHomology 1
      (ComposableArrows.mk₁ (homOfMap f : X ⟶ Y))).trans (nerveMap_app_mk₁ _ _)
  obtain ⟨_, _, h'⟩ := (InfinityCat.mk₁_eq_mk₁_iff _ _).1 ((nerve.mk₁_homEquiv_apply
    ((dgEdge f).map (𝟙 (DGAlgebra k) ≫ dgAlgebraPiZero k))).trans
      ((ComposableArrows.mk₁_hom _).trans h))
  exact h'

/-- A composite of coCartesian edges of maps is coCartesian. -/
theorem isCoCartesianEdge_dgEdge_comp (f : X.1 ⟶ Y.1) (g : Y.1 ⟶ Z.1)
    (hf : IsCoCartesianEdge (dgAlgebraPiZero k) (dgEdge f).edge)
    (hg : IsCoCartesianEdge (dgAlgebraPiZero k) (dgEdge g).edge) :
    IsCoCartesianEdge (dgAlgebraPiZero k) (dgEdge (f ≫ g)).edge := by
  let t := (CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app (op ⦋2⦌)
    (ComposableArrows.mk₂ (homOfMap f : X ⟶ Y) (homOfMap g : Y ⟶ Z))
  have h := IsCoCartesianEdge.long_of_triangle (p := dgAlgebraPiZero k)
    innerFibration_dgAlgebraPiZero t
    (by
      refine Eq.subst ?_ hf
      exact ((SSet.δ_naturality_apply (CoherentNerve.ofNerve _) 2 _).symm.trans
        (congrArg ((CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app (op ⦋1⦌))
          (nerve.δ₂_mk₂_eq _ _))).symm)
    (by
      refine Eq.subst ?_ hg
      exact ((SSet.δ_naturality_apply (CoherentNerve.ofNerve _) 0 _).symm.trans
        (congrArg ((CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app (op ⦋1⦌))
          (nerve.δ₀_mk₂_eq _ _))).symm)
  refine Eq.subst ?_ h
  exact (SSet.δ_naturality_apply (CoherentNerve.ofNerve _) 1 _).symm.trans
    (congrArg ((CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app (op ⦋1⦌))
      ((nerve.δ₁_mk₂_eq _ _).trans (congrArg ComposableArrows.mk₁ (homOfMap_comp f g).symm)))

/-- The extension by contractible pairs of cells gives an invertible edge. -/
theorem TrivialCells.isInvertibleEdge_dgEdge (R : (semifreeAlgebras k).Obj) {ι : Type u}
    (n : ι → ℕ) :
    (DGAlgebra k).IsInvertibleEdge
      (dgEdge (X := R) (Y := TrivialCells.extensionObj R n) (TrivialCells.incl R.1 n)).edge := by
  obtain ⟨e, he, ⟨I⟩⟩ := TrivialCells.exists_invStruct R n
  exact ⟨I.ofEq he⟩

/-- The extension by contractible pairs of cells gives a coCartesian edge. -/
theorem TrivialCells.isCoCartesianEdge_dgEdge (R : (semifreeAlgebras k).Obj) {ι : Type u}
    (n : ι → ℕ) :
    IsCoCartesianEdge (dgAlgebraPiZero k)
      (dgEdge (X := R) (Y := TrivialCells.extensionObj R n) (TrivialCells.incl R.1 n)).edge :=
  have := quasicategory_dgAlgebra (k := k)
  isCoCartesianEdge_of_isInvertibleEdge innerFibration_dgAlgebraPiZero _
    (TrivialCells.isInvertibleEdge_dgEdge R n)

namespace Localisation

variable {A : CommDGAlgCat.{u} k} (a : A.zeroCycles)

/-- The localisation of a semifree algebra, as a semifree algebra. -/
abbrev obj (R : (semifreeAlgebras k).Obj) (a : R.1.zeroCycles) : (semifreeAlgebras k).Obj :=
  ⟨algebra a, (inverterCells a).isSemifree_total ((inverseCells R.1).isSemifree_total R.2)⟩

/-- The localisation is an extension by one square of cells. -/
theorem nonempty_squareExtension :
    Nonempty (SquareExtension (incl a)
      fun _ : Fin 1 => MvPolynomial.C a * MvPolynomial.X 0 - 1) := by
  have heval : ∀ {T : CommDGAlgCat.{u} k} (g : A ⟶ T) (v : Fin 1 → T.zeroCycles),
      MvPolynomial.eval₂ (zeroCyclesMap g).toRingHom v
          (MvPolynomial.C a * MvPolynomial.X 0 - 1) = zeroCyclesMap g a * v 0 - 1 :=
    fun g v => by
      simp only [← MvPolynomial.coe_eval₂Hom, map_sub, map_mul, map_one,
        MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X']
      rfl
  refine ⟨{ x := fun _ => inverse a
            y := fun _ => ⟨(inverterCells a).gen PUnit.unit,
              (inverterCells a).gen_mem PUnit.unit⟩
            d_y := fun _ => ?_
            exists_desc := fun {T} g v b h => ?_
            hom_ext := fun {T h h'} h₁ h₂ h₃ => ?_ }⟩
  · rw [heval]
    refine (CellExtension.ofCycles_d_gen _ _ _ _ PUnit.unit).trans ?_
    show (inverterCells a).incl.hom.toAlgHom
        ((inverseCells A).incl.hom.toAlgHom a.1 * (inverseCycle A).1 - 1) = _
    rw [map_sub, map_mul, map_one]
    rfl
  · have hb := h 0
    rw [heval] at hb
    let g₁ : (inverseCells A).total ⟶ T :=
      CellExtension.liftCycles (ι := PUnit.{u + 1}) (fun _ => 0) (fun _ => 0)
        (fun _ => zero_mem _) (fun _ => map_zero A.obj.d) g (y := fun _ => (v 0).1)
        (fun _ => (v 0).2.1) fun _ => (v 0).2.2.trans (map_zero g.hom.toAlgHom).symm
    have h₁ : (inverseCells A).incl ≫ g₁ = g :=
      ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext
        (CellExtension.extend_coeff (E := inverseCells A) g (y := fun _ => (v 0).1)
          fun _ => (v 0).2.1)))
    have hv : g₁.hom.toAlgHom (inverseCycle A).1 = (v 0).1 :=
      CellExtension.extend_gen (E := inverseCells A) g (y := fun _ => (v 0).1)
        (fun _ => (v 0).2.1) PUnit.unit
    have hrel : g₁.hom.toAlgHom (relation a).1 = T.obj.d (b 0).1 := by
      refine Eq.trans ?_ hb.symm
      show g₁.hom.toAlgHom ((inverseCells A).incl.hom.toAlgHom a.1 * (inverseCycle A).1 - 1) = _
      rw [map_sub, map_mul, map_one, hv,
        show g₁.hom.toAlgHom ((inverseCells A).incl.hom.toAlgHom a.1) = g.hom.toAlgHom a.1 from
          DFunLike.congr_fun (congrArg (fun F : A ⟶ T => F.hom.toAlgHom) h₁) a.1]
      rfl
    let g₂ : algebra a ⟶ T :=
      CellExtension.liftCycles (ι := PUnit.{u + 1}) (fun _ => 1) (fun _ => (relation a).1)
        (fun _ => by simpa using (relation a).2.1) (fun _ => (relation a).2.2) g₁
        (y := fun _ => (b 0).1) (fun _ => (b 0).2) fun _ => hrel.symm
    have h₂ : (inverterCells a).incl ≫ g₂ = g₁ :=
      ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext
        (CellExtension.extend_coeff (E := inverterCells a) g₁ (y := fun _ => (b 0).1)
          fun _ => (b 0).2)))
    refine ⟨g₂, (Category.assoc _ _ _).trans ((congrArg ((inverseCells A).incl ≫ ·) h₂).trans h₁),
      fun i => Subtype.ext ?_, fun i => ?_⟩
    · rw [Subsingleton.elim i 0]
      exact (DFunLike.congr_fun (congrArg
        (fun F : (inverseCells A).total ⟶ T => F.hom.toAlgHom) h₂) (inverseCycle A).1).trans hv
    · rw [Subsingleton.elim i 0]
      exact CellExtension.extend_gen (E := inverterCells a) g₁ (y := fun _ => (b 0).1)
        (fun _ => (b 0).2) PUnit.unit
  · refine CellExtension.hom_ext (E := inverterCells a) ?_ fun _ => h₃ 0
    refine CellExtension.hom_ext (E := inverseCells A) ?_ fun _ => congrArg Subtype.val (h₂ 0)
    exact (Category.assoc _ _ _).symm.trans (h₁.trans (Category.assoc _ _ _))

/-- **Localisations give coCartesian edges.** -/
theorem isCoCartesianEdge_incl (R : (semifreeAlgebras k).Obj) (a : R.1.zeroCycles) :
    IsCoCartesianEdge (dgAlgebraPiZero k) (dgEdge (X := R) (Y := obj R a) (incl a)).edge := by
  obtain ⟨P⟩ := nonempty_squareExtension a
  refine P.isCoCartesianEdge (R := R) (E := obj R a) (t := P.x 0) ?_
  have hj : P.jacobian = zeroCyclesMap (incl a) a := by
    simp [SquareExtension.jacobian, jacobianAt]
  rw [hj, mul_comm]
  exact ⟨(P.y 0).1, (P.y 0).2, (P.d_y 0).trans (congrArg Subtype.val (by
    simp only [← MvPolynomial.coe_eval₂Hom, map_sub, map_mul, map_one,
      MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X']
    rfl))⟩

/-- On `H₀` the edge of the localisation, or of an extension of it, inverts the class
universally. -/
theorem existsUnique_of_isUnit (R : (semifreeAlgebras k).Obj) (a : R.1.zeroCycles)
    {E : (semifreeAlgebras k).Obj} (f : R.1 ⟶ E.1)
    (hloc : letI := (zeroHomologyMap f).toRingHom.toAlgebra
      IsLocalization.Away (toZeroHomology R.1 a) E.1.zeroHomology) :
    let r := (constantsClass R ≫ eqToHom (pointRing_dgVertex R).symm).hom (toZeroHomology R.1 a)
    IsUnit ((edgeMap (dgAlgebraPiZero k) (dgEdge f)).hom r) ∧
      ∀ (T : CommAlgCat.{u} k) (g : pointRing (dgAlgebraPiZero k) (𝟙 _) (dgVertex R) ⟶ T),
        IsUnit (g.hom r) → ∃! h, edgeMap (dgAlgebraPiZero k) (dgEdge f) ≫ h = g := by
  have : IsIso (constantsClass R ≫ eqToHom (pointRing_dgVertex R).symm) :=
    @IsIso.comp_isIso _ _ _ _ _ _ _ (isIso_constantsClass R) inferInstance
  have : IsIso (constantsClass E ≫ eqToHom (pointRing_dgVertex E).symm) :=
    @IsIso.comp_isIso _ _ _ _ _ _ _ (isIso_constantsClass E) inferInstance
  refine existsUnique_of_isLocalization_away _ hloc
    (constantsClass R ≫ eqToHom (pointRing_dgVertex R).symm)
    (constantsClass E ≫ eqToHom (pointRing_dgVertex E).symm) _ ?_
  rw [edgeMap_dgEdge, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    ← Category.assoc, constantsClass_naturality, Category.assoc]

end Localisation

end DerivedGeometry

end
