import Canon.DerivedGeometry.AmpleSheaf
import Canon.DerivedGeometry.DG.ModuleObjects.Sanity
import Canon.Lemmas.DerivedGeometry.AffineZariskiOpens
import Canon.Lemmas.DerivedGeometry.AnimatedDG.GroundInitial
import Canon.Lemmas.DerivedGeometry.ClassicalInitial
import Canon.Lemmas.DerivedGeometry.DGModule.UnitScalars
import Canon.Lemmas.DerivedGeometry.EtaleLift.EtaleEdges
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.ToAnimatedHomology
import Canon.Lemmas.DerivedGeometry.QCohPointValues
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Charts.Algebra
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Charts.Homotopy
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.DiscreteAlgebras
import Canon.Lemmas.InfinityCat.CoCartesianDegenerate
import Canon.Lemmas.InfinityCat.LeftFibrationInvertible
import Canon.Lemmas.InfinityCat.Operators.TensorIso
import Canon.Lemmas.LanglandsTheory.RankOne.CyclicPicard.Example
import Canon.Lemmas.FurtherNotions.DerivedSchemes.OpenSubscheme

/-!
# Sections of line bundles on the spectrum of a ring

For the tests of ampleness: a line bundle on the spectrum of a ring has, near each prime, sections
that are invertible exactly where a given function is, and on an open subscheme the classical points
at which a function is invertible form an affine part.

## Main results

* `DerivedGeometry.AmpleSheafSanity.exists_edges_isInvertibleEdge_iff`: the sections.
* `DerivedGeometry.AmpleSheafSanity.isAffineSubprestack_classical_openLocus`: the affine parts.
-/

namespace DerivedGeometry.AmpleSheafSanity

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat MonoidalCategory
  CartesianMonoidalCategory Prestack DGModule

noncomputable section

section Powers

/-- The first power of an object is itself. -/
theorem isPowerOf_one {V : SSet.{u}} {p : V ⟶ NFin.{u}} (hp : InnerFibration p)
    (x : (underlying p : SSet.{u}) _⦋0⦌) : InfinityCat.IsPowerOf p 1 x.1 x.1 := by
  have hx : p.app _ (V.σ 0 x.1) = NFin.σ 0 (NFin.pt.{u} 1) :=
    (SSet.σ_naturality_apply p 0 x.1).trans (congrArg _ ((vertex_mem_fibre_iff p _ _).1 x.2))
  refine ⟨x.1, fun i => ⟨SSet.Edge.id x.1, isCoCartesianEdge_σ_zero hp x.1, hx.trans ?_⟩,
    SSet.Edge.id x.1, isCoCartesianEdge_σ_zero hp x.1, hx.trans ?_⟩
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    refine ComposableArrows.ext₁ rfl rfl ?_
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    exact funext fun (j : Fin 1) => by
      obtain rfl : j = 0 := Subsingleton.elim _ _
      rfl
  · refine ComposableArrows.ext₁ rfl rfl ?_
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    exact funext fun (j : Fin 1) => by
      obtain rfl : j = 0 := Subsingleton.elim _ _
      rfl

/-- A coCartesian edge to an object over `⟨1⟩` followed by an equivalence is coCartesian over the
same map. -/
theorem exists_edge_comp {V : SSet.{u}} {p : V ⟶ NFin.{u}} (hp : InnerFibration p)
    {w : V _⦋0⦌} {x y : (underlying p : SSet.{u}) _⦋0⦌} {e : SSet.Edge w x.1}
    (hc : IsCoCartesianEdge p e.edge) {g₀ : SSet.Edge x y} (hg₀ : IsInvertibleEdge g₀) :
    ∃ e' : SSet.Edge w y.1, IsCoCartesianEdge p e'.edge ∧
      p.app _ e'.edge = p.app _ e.edge := by
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have : Quasicategory (underlying p : SSet.{u}) := inferInstance
  let g : SSet.Edge x.1 y.1 := g₀.map (underlying p).ι
  have hg : p.app _ g.edge = NFin.{u}.σ 0 (NFin.pt.{u} 1) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (fibre_ι_comp p (NFin.pt.{u} 1)) _)
      g₀.edge).trans (InfinityCat.const_app_one _ _)
  have hx : NFin.{u}.δ 0 (p.app _ e.edge) = NFin.pt.{u} 1 :=
    (SSet.δ_naturality_apply p 0 _).symm.trans ((congrArg _ e.tgt_eq).trans
      ((vertex_mem_fibre_iff p _ _).1 x.2))
  obtain ⟨σ, hσ₂, hσ₀, hσp⟩ := exists_triangle_over (q := p) e.edge g.edge
    (e.tgt_eq.trans g.src_eq.symm) (NFin.{u}.σ 1 (p.app _ e.edge))
    (δ_comp_σ_succ_apply (1 : Fin 2) _)
    (by
      refine Eq.trans ?_ hg.symm
      exact (ConcreteCategory.congr_hom
        (SimplicialObject.δ_comp_σ_of_le NFin.{u} (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl)
          _).trans (congrArg (NFin.{u}.σ 0) hx))
  refine ⟨SSet.Edge.mk (V.δ 1 σ) ?_ ?_, IsCoCartesianEdge.long_of_triangle hp σ (by rwa [hσ₂]) ?_,
    ?_⟩
  · exact (ConcreteCategory.congr_hom
      (SimplicialObject.δ_comp_δ V (i := (1 : Fin 2)) (j := (1 : Fin 2)) le_rfl) σ).symm.trans
        (((congrArg (fun b => V.δ 1 b) hσ₂).trans e.src_eq))
  · exact (ConcreteCategory.congr_hom
      (SimplicialObject.δ_comp_δ V (i := (0 : Fin 2)) (j := (0 : Fin 2)) le_rfl) σ).trans
        (((congrArg (fun b => V.δ 0 b) hσ₀).trans g.tgt_eq))
  · rw [hσ₀]
    obtain ⟨I⟩ := hg₀.nonempty_invStruct
    exact isCoCartesianEdge_of_isInvertibleEdge hp g ⟨(I.map (underlying p).ι).ofEq rfl⟩
  · exact (SSet.δ_naturality_apply p 1 σ).trans ((congrArg (NFin.{u}.δ 1) hσp).trans
      (δ_comp_σ_self_apply (1 : Fin 2) _))

/-- The tensor products of a family depend only on its members up to equivalence. -/
theorem isTensorOf_of_edges {V : SSet.{u}} {p : V ⟶ NFin.{u}} (hp : InnerFibration p)
    {n : ℕ} {x y : Fin n → (underlying p : SSet.{u}) _⦋0⦌} {t : V _⦋0⦌}
    (h : InfinityCat.IsTensorOf p (fun i => (x i).1) t) (g : ∀ i, SSet.Edge (x i) (y i))
    (hg : ∀ i, IsInvertibleEdge (g i)) : InfinityCat.IsTensorOf p (fun i => (y i).1) t := by
  obtain ⟨w, hw, he⟩ := h
  refine ⟨w, fun i => ?_, he⟩
  obtain ⟨e, hc, hp'⟩ := hw i
  obtain ⟨e', hc', he'⟩ := exists_edge_comp hp hc (hg i)
  exact ⟨e', hc', he'.trans hp'⟩

end Powers

variable {k : Type u} [CommRing k] [Algebra ℚ k]

section Scalars

variable {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}}

/-- Multiplication by a product is the composite. -/
theorem scalarEnd_mul (r r' : CommDGAlgCat.zeroHomology R.1)
    (X : SSet.hoFunctor.obj (moduleCategory R)) :
    scalarEnd (r * r') X = scalarEnd r X ≫ scalarEnd r' X := by
  obtain ⟨P, rfl⟩ := exists_hoObj_eq X
  refine (scalarEnd_moduleObject (r * r')).trans ?_
  rw [mul_comm, mul_smul, smul_eq_homComp r', hoClass_homComp]
  exact (congrArg₂ (· ≫ ·) (scalarEnd_moduleObject r) (scalarEnd_moduleObject r')).symm

/-- Multiplication by one is the identity. -/
theorem scalarEnd_one (X : SSet.hoFunctor.obj (moduleCategory R)) : scalarEnd 1 X = 𝟙 X := by
  obtain ⟨P, rfl⟩ := exists_hoObj_eq X
  exact (scalarEnd_moduleObject 1).trans ((congrArg hoClass (one_smul _ _)).trans hoClass_homId)

/-- Multiplication by a unit is invertible. -/
theorem isIso_scalarEnd {r : CommDGAlgCat.zeroHomology R.1} (hr : IsUnit r)
    (X : SSet.hoFunctor.obj (moduleCategory R)) : IsIso (scalarEnd r X) := by
  obtain ⟨r', h⟩ := hr.exists_right_inv
  exact ⟨scalarEnd r' X, by rw [← scalarEnd_mul, h, scalarEnd_one],
    by rw [← scalarEnd_mul, mul_comm, h, scalarEnd_one]⟩

/-- Let `f` and `g` be maps between the algebra and a module whose composites are multiplication by
`a`.  After base change a multiple of `f` by a multiple `b` of `a` is invertible exactly if `b`
becomes a unit. -/
theorem isIso_baseChange_iff (φ : R.1 ⟶ S.1) {X : SSet.hoFunctor.obj (moduleCategory R)}
    {a c : CommDGAlgCat.zeroHomology R.1} {f : SSet.hoObj (unitObject R) ⟶ X}
    {g : X ⟶ SSet.hoObj (unitObject R)} (h : f ≫ g = scalarEnd a _) (h' : g ≫ f = scalarEnd a X) :
    IsIso ((SSet.hoFunctor.map (moduleCategoryBaseChange φ)).toFunctor.map
      (scalarEnd (a * c) _ ≫ f)) ↔ IsUnit (CommDGAlgCat.zeroHomologyMap φ (a * c)) := by
  let F := (SSet.hoFunctor.map (moduleCategoryBaseChange φ)).toFunctor
  have hF : F.map (scalarEnd (a * c) _ ≫ f) =
      scalarEnd (CommDGAlgCat.zeroHomologyMap φ (a * c)) _ ≫ F.map f := by
    rw [Functor.map_comp]
    exact congrArg (· ≫ _) (map_baseChange_scalarEnd φ _ _)
  let i : F.obj (SSet.hoObj (unitObject R)) ≅ SSet.hoObj (unitObject S) := eqToIso (congrArg
    SSet.hoObj ((moduleCategoryBaseChange_moduleObject φ (SemifreeModule.unit R.1.obj)).trans
      (congrArg (moduleObject S) (ModuleObjectsSanity.baseChange_unit φ.hom))))
  change IsIso (F.map _) ↔ _
  rw [hF]
  constructor
  · intro hi
    let b := CommDGAlgCat.zeroHomologyMap φ (a * c)
    have h₁ : IsIso (scalarEnd b (SSet.hoObj (unitObject S))) := by
      have : IsIso (scalarEnd b (F.obj (SSet.hoObj (unitObject R)))) := by
        refine ⟨F.map f ≫ inv (scalarEnd b _ ≫ F.map f), by
          rw [← Category.assoc, IsIso.hom_inv_id], ?_⟩
        rw [scalarEnd_naturality, ← Category.assoc, IsIso.hom_inv_id]
      rw [← i.inv_hom_id_assoc (scalarEnd b _), scalarEnd_naturality]
      infer_instance
    obtain ⟨r, hr⟩ := bijective_scalarEnd_unitObject.2 (inv (scalarEnd b _))
    refine IsUnit.of_mul_eq_one r (bijective_scalarEnd_unitObject.1 ?_)
    simp only
    rw [scalarEnd_mul, scalarEnd_one]
    exact (congrArg (_ ≫ ·) hr).trans (IsIso.hom_inv_id _)
  · intro hu
    have h₀ := isIso_scalarEnd hu (F.obj (SSet.hoObj (unitObject R)))
    rw [map_mul] at hu
    have h₁ : F.map f ≫ F.map g = scalarEnd (CommDGAlgCat.zeroHomologyMap φ a) _ := by
      rw [← F.map_comp, h]
      exact map_baseChange_scalarEnd φ _ _
    have h₂ : F.map g ≫ F.map f = scalarEnd (CommDGAlgCat.zeroHomologyMap φ a) _ := by
      rw [← F.map_comp, h']
      exact map_baseChange_scalarEnd φ _ _
    have h₃ := isIso_scalarEnd (isUnit_of_mul_isUnit_left hu)
    have : IsIso (F.map f) := by
      have : IsIso (F.map f ≫ F.map g) := h₁ ▸ h₃ _
      have : IsIso (F.map g ≫ F.map f) := h₂ ▸ h₃ _
      have : IsSplitMono (F.map f) :=
        ⟨⟨⟨F.map g ≫ inv (F.map f ≫ F.map g), by rw [← Category.assoc, IsIso.hom_inv_id]⟩⟩⟩
      have : IsSplitEpi (F.map f) :=
        ⟨⟨⟨inv (F.map g ≫ F.map f) ≫ F.map g, by rw [Category.assoc, IsIso.inv_hom_id]⟩⟩⟩
      exact isIso_of_epi_of_isSplitMono _
    infer_instance

open LanglandsTheory.RankOne.CyclicPicard in
/-- Near each prime a locally trivial module has maps from and to the algebra whose composites are
multiplication by a function outside the prime. -/
theorem exists_comp_eq_scalarEnd {P : SemifreeModule R.1.obj} (hP : IsLocallyUnit P)
    (p : Ideal R.1.zeroHomology) (hp : p.IsPrime) :
    ∃ a ∉ p, ∃ (f : SSet.hoObj (unitObject R) ⟶ SSet.hoObj (moduleObject R P))
      (g : SSet.hoObj (moduleObject R P) ⟶ SSet.hoObj (unitObject R)),
      f ≫ g = scalarEnd a _ ∧ g ≫ f = scalarEnd a _ := by
  obtain ⟨a, f, g, ha, hfg, hgf⟩ := hP p hp
  obtain ⟨f, rfl⟩ := exists_chainColourHom_eq f
  obtain ⟨g, rfl⟩ := exists_chainColourHom_eq g
  have key : ∀ {M N : SemifreeModule R.1.obj} (f : M.toDGModule ⟶ N.toDGModule)
      (g : N.toDGModule ⟶ M.toDGModule), chainColourHom f ≫ chainColourHom g = scalar M a →
      hoClass (homClass (homCycleOfHom f)) ≫ hoClass (homClass (homCycleOfHom g)) =
        scalarEnd (CommDGAlgCat.toZeroHomology R.1 a) (SSet.hoObj (moduleObject R M)) :=
    fun {M N} f g h => by
    rw [← chainColourHom_comp] at h
    rw [← hoClass_homComp, scalarEnd_moduleObject]
    refine congrArg hoClass (Eq.trans ?_ (((chainColourHom_eq_iff _ _).1 h).trans ?_))
    · exact congrArg homClass (Subtype.ext rfl)
    · exact congrArg homClass (Subtype.ext rfl)
  exact ⟨_, ha, _, _, key f g hfg, key g f hgf⟩

end Scalars

variable {Y : Prestack k} {S : {R : CommDGAlgCat.{u} k // IsSemifree R}}

/-- The value at a dg point is the evaluation there. -/
theorem pointValue_incl_eq {y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    (hy : (dgPoints.algebra Y).app _ y = algebraVertex S) :
    Prestack.pointValue hy ≫ moduleCategoryIncl S = (QCoh Y).ι ≫ evaluation Y y ≫ (Mod _).ι := by
  rw [pointValue_incl]
  refine Eq.symm ((congrArg ((QCoh Y).ι ≫ ·) (Subcomplex.lift_ι _ _)).trans ?_)
  ext d z
  rfl

/-- Evaluation at a dg point, as a module over its algebra. -/
theorem isInvertibleEdge_underlyingEvaluation_iff {y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    (hy : (dgPoints.algebra Y).app _ y = algebraVertex S)
    {L M : (QCoh Y : SSet.{u + 1}) _⦋0⦌} (g : SSet.Edge L M) :
    IsInvertibleEdge (g.map (underlyingEvaluation Y y)) ↔
      IsIso ((hoFunctor.map (Prestack.pointValue hy)).toFunctor.map
        (Truncated.HomotopyCategory.homMk g.toTruncated)) := by
  have := quasicategory_dgAlgebra k
  have : Quasicategory (moduleCategory S) := quasicategory_moduleCategory S
  have key : ∀ (v : (DGAlgebra k) _⦋0⦌) (_ : v = algebraVertex S)
      (e : (QCoh Y : SSet.{u + 1}) ⟶ underlying (modProj v)),
      e ≫ (underlying (modProj v)).ι ≫ (Mod v).ι = Prestack.pointValue hy ≫ moduleCategoryIncl S →
        (IsInvertibleEdge (g.map e) ↔ IsInvertibleEdge (g.map (Prestack.pointValue hy))) := by
    rintro v rfl e he
    rw [(cancel_mono (moduleCategoryIncl S)).1 he]
  refine (key _ hy (underlyingEvaluation Y y) ?_).trans ?_
  · have h : underlyingEvaluation Y y ≫ (underlying (modProj _)).ι = (QCoh Y).ι ≫ evaluation Y y :=
      Subcomplex.lift_ι _ _
    rw [pointValue_incl_eq, reassoc_of% h]
  · refine (isInvertibleEdge_iff_edge _).trans ((isInvertibleEdge_iff_isIso_homMk _).trans ?_)
    exact Iff.rfl

omit [Algebra ℚ k] in
/-- Modules that agree in the family of all tuples of modules agree. -/
theorem eq_of_moduleCategoryIncl_eq {M N : (moduleCategory S) _⦋0⦌}
    (h : (moduleCategoryIncl S).app _ M = N.1.1) : M = N :=
  Subtype.ext (Subtype.ext h)

/-- The module of a sheaf at a dg point is its value there. -/
theorem pointValue_incl_app {y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    (hy : (dgPoints.algebra Y).app _ y = algebraVertex S) (L : (QCoh Y : SSet.{u + 1}) _⦋0⦌) :
    (moduleCategoryIncl S).app _ ((Prestack.pointValue hy).app _ L) =
      (evaluation Y y ≫ (Mod _).ι).app _ L.1 := by
  rw [← NatTrans.comp_app_apply, pointValue_incl_eq]
  exact NatTrans.comp_app_apply _ _ _ _

/-- The structure sheaf has the algebra as its module at a dg point. -/
theorem pointValue_structureSheaf {y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    (hy : (dgPoints.algebra Y).app _ y = algebraVertex S) :
    (Prestack.pointValue hy).app _ (structureSheaf Y) = unitObject S :=
  eq_of_moduleCategoryIncl_eq ((pointValue_incl_app hy _).trans
    ((evaluation_structureSheaf Y y).trans ((congrArg ((unitSection k).app _) hy).trans
      (unitSection_algebraVertex S))))

/-- A functor inverts an image exactly if it inverts what is isomorphic to it. -/
theorem isIso_map_map_iff {C D E : Type*} [Category C] [Category D] [Category E] (F : C ⥤ D)
    (G : D ⥤ E) {x y : C} {x' y' : D} (i : F.obj x ≅ x') (j : F.obj y ≅ y') {f : x' ⟶ y'}
    {g : x ⟶ y} (h : F.map g = i.hom ≫ f ≫ j.inv) :
    IsIso (G.map (F.map g)) ↔ IsIso (G.map f) := by
  rw [h, G.map_comp, G.map_comp, isIso_comp_left_iff, isIso_comp_right_iff]

/-- A composite inverts a map of the homotopy category exactly if its second part inverts the image
under the first. -/
theorem isIso_hoFunctor_comp_iff {X Y Z : SSet.{u + 1}} (F : X ⟶ Y) (G : Y ⟶ Z)
    {x y : hoFunctor.obj X} (f : x ⟶ y) :
    IsIso ((hoFunctor.map (F ≫ G)).toFunctor.map f) ↔
      IsIso ((hoFunctor.map G).toFunctor.map ((hoFunctor.map F).toFunctor.map f)) := by
  rw [Functor.map_comp]
  rfl

open LanglandsTheory.RankOne.CyclicPicard Operators in
/-- Near each prime of the ground ring a line bundle on the point has sections that are invertible
exactly where a given function is. -/
theorem exists_edge_isInvertibleEdge_iff {L : (QCoh (Prestack.point k) : SSet.{u + 1}) _⦋0⦌}
    (hL : IsLineBundle (Prestack.point k) L) {p : Ideal k} (hp : p.IsPrime) :
    ∃ a ∉ p, ∀ c : k, ∃ g : SSet.Edge (structureSheaf (Prestack.point k)) L,
      ∀ y : (dgPoints (Prestack.point k) : SSet.{u + 1}) _⦋0⦌,
        IsInvertibleEdge (g.map (underlyingEvaluation _ y)) ↔
          IsUnit (algebraMap k
            (algebraOf ((dgPoints.algebra _).app _ y)).1.zeroHomology (a * c)) := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_qcoh (Prestack.point k)
  let R := groundSemifree k
  have hy₀ : (dgPoints.algebra _).app _ (groundPoint k) = algebraVertex R := rfl
  obtain ⟨c, P, ⟨i⟩, hP, -⟩ := exists_hasClass_of_isLineBundle k hL
  let e : k ≃+* R.1.zeroHomology := LanglandsTheory.RankOne.CyclicPicard.groundHomologyEquiv k
  obtain ⟨a, ha, f, g, hfg, hgf⟩ := exists_comp_eq_scalarEnd hP (p.comap e.symm) inferInstance
  obtain ⟨a, rfl⟩ := e.surjective a
  refine ⟨a, fun h => ha (by simpa using h), fun c => ?_⟩
  let V := (hoFunctor.map (Prestack.pointValue hy₀)).toFunctor
  have : V.IsEquivalence := isEquivalence_hoFunctor_map (isEquivalence_pointValue
    (isCoCartesianFibration_moduleFamilyProj k) hy₀
      ((isStronglyInitial_dgPoint_iff (Prestack.point k) trivialFibrations_point
        (groundPoint k)).1 (isStronglyInitial_groundSemifree k)))
  have hV : groundValueMap = Prestack.pointValue hy₀ := by
    have h : groundValueMap (k := k) ≫ (underlying (modProj _)).ι =
      (QCoh _).ι ≫ evaluation _ (groundPoint k) := Subcomplex.lift_ι _ _
    rw [← cancel_mono (moduleCategoryIncl R), pointValue_incl_eq]
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ (Mod _).ι) h).trans (Category.assoc _ _ _))
  have := isEquivalence_underlyingToColours (modTensorCategory R)
  let j : V.obj (hoObj L) ≅ hoObj (moduleObject R P) :=
    eqToIso (congrArg (fun z : (QCoh (Prestack.point k) : SSet.{u + 1}) ⟶ moduleCategory R =>
      hoObj (z.app (op ⦋0⦌) L)) hV.symm) ≪≫
    (underlyingToColours (modTensorCategory R)).preimageIso
      (i ≪≫ eqToIso (colour_moduleObject P).symm)
  let u : V.obj (hoObj (structureSheaf _)) ≅ hoObj (unitObject R) :=
    eqToIso (congrArg hoObj (pointValue_structureSheaf hy₀))
  obtain ⟨s, hs⟩ := TwoCells.exists_homMk_eq (E := (QCoh (Prestack.point k) : SSet.{u + 1}))
    (V.preimage (u.hom ≫ (scalarEnd (e a * e c) _ ≫ f) ≫ j.inv))
  refine ⟨s, fun y => ?_⟩
  -- the map from the ground ring to the point
  let S := algebraOf ((dgPoints.algebra (Prestack.point k)).app _ y)
  have hy : (dgPoints.algebra (Prestack.point k)).app _ y = algebraVertex S :=
    CoherentNerve.eq_ofNerve_zero _
  let φ : R.1 ⟶ S.1 := fromGround S.1
  obtain ⟨z, d, hd⟩ := exists_dgPoints_edge (Y := Prestack.point k) hy₀ φ
  obtain rfl : z = y := by
    have hz : z.1.2 = algebraVertex S := by
      have h := (d.map (dgPoints.algebra (Prestack.point k))).tgt_eq
      rw [show (d.map (dgPoints.algebra (Prestack.point k))).edge =
        (algebraEdge φ).edge from hd] at h
      exact h.symm.trans (algebraEdge φ).tgt_eq
    exact Subtype.ext (Prod.ext
      (z.2.trans ((congrArg ((toAnimated k).app _) (hz.trans hy.symm)).trans y.2.symm))
      (hz.trans hy.symm))
  have : Quasicategory (moduleCategory S) := quasicategory_moduleCategory S
  obtain ⟨E⟩ := (areNaturallyEquivalent_pointValue φ hy₀ hy d hd).nonempty_iso_hoFunctor
  let B := (hoFunctor.map (moduleCategoryBaseChange φ)).toFunctor
  refine (isInvertibleEdge_underlyingEvaluation_iff hy s).trans ?_
  refine (NatIso.isIso_map_iff E _).trans ?_
  refine (isIso_hoFunctor_comp_iff _ _ _).trans ?_
  refine (isIso_map_map_iff V B u j ((congrArg (fun m => V.map m) hs).trans
    (V.map_preimage _))).trans ?_
  refine (isIso_baseChange_iff φ hfg hgf).trans ?_
  have h₂ : ∀ b, CommDGAlgCat.zeroHomologyMap φ (e b) = algebraMap k S.1.zeroHomology b := by
    intro b
    exact (CommDGAlgCat.zeroHomologyMap φ).commutes b
  rw [← map_mul, h₂]

/-- A map of sheaves is invertible at a point after pullback exactly if it is at its image. -/
theorem isInvertibleEdge_pullback_iff {X : Prestack k} (f : X ⟶ Y)
    (x : (dgPoints X : SSet.{u + 1}) _⦋0⦌) {L M : (QCoh Y : SSet.{u + 1}) _⦋0⦌}
    (g : SSet.Edge L M) :
    IsInvertibleEdge ((g.map (underlyingPullback f)).map (underlyingEvaluation X x)) ↔
      IsInvertibleEdge (g.map (underlyingEvaluation Y ((dgPointsMap f).app _ x))) := by
  have hx : (dgPoints.algebra X).app _ x =
      algebraVertex (algebraOf ((dgPoints.algebra X).app _ x)) := CoherentNerve.eq_ofNerve_zero _
  have hy : (dgPoints.algebra Y).app _ ((dgPointsMap f).app _ x) =
      algebraVertex (algebraOf ((dgPoints.algebra X).app _ x)) := hx
  refine (isInvertibleEdge_underlyingEvaluation_iff hx _).trans
    (Iff.trans ?_ (isInvertibleEdge_underlyingEvaluation_iff hy g).symm)
  rw [← underlyingPullback_comp_pointValue f hx rfl hy]
  exact (isIso_hoFunctor_comp_iff (underlyingPullback f) (Prestack.pointValue hx)
    (Truncated.HomotopyCategory.homMk g.toTruncated)).symm

/-- A section of a sheaf pulls back to one that is invertible at the points whose images it is
invertible at. -/
theorem exists_edge_pullback {X : Prestack k} (f : X ⟶ Y) {L : (QCoh Y : SSet.{u + 1}) _⦋0⦌}
    (g : SSet.Edge (structureSheaf Y) L) :
    ∃ s : SSet.Edge (structureSheaf X) ((underlyingPullback f).app _ L),
      ∀ x : (dgPoints X : SSet.{u + 1}) _⦋0⦌, IsInvertibleEdge (s.map (underlyingEvaluation X x)) ↔
        IsInvertibleEdge (g.map (underlyingEvaluation Y ((dgPointsMap f).app _ x))) := by
  have key : ∀ {M N M' : (QCoh X : SSet.{u + 1}) _⦋0⦌} (d : SSet.Edge M N), M = M' →
      ∃ s : SSet.Edge M' N, ∀ x : (dgPoints X : SSet.{u + 1}) _⦋0⦌,
        IsInvertibleEdge (s.map (underlyingEvaluation X x)) ↔
          IsInvertibleEdge (d.map (underlyingEvaluation X x)) := by
    rintro M N _ d rfl
    exact ⟨d, fun _ => Iff.rfl⟩
  obtain ⟨s, hs⟩ := key (g.map (underlyingPullback f)) (Subtype.ext (pullback_structureSheaf f) :
    (underlyingPullback f).app _ (structureSheaf Y) = structureSheaf X)
  exact ⟨s, fun x => (hs x).trans (isInvertibleEdge_pullback_iff f x g)⟩

/-- **Sections of a line bundle on the spectrum of a ring.**  There are finitely many functions
without a common zero such that each multiple of one of them is invertible exactly where some
section of the line bundle is. -/
theorem exists_edges_isInvertibleEdge_iff {L : (QCoh (Prestack.point k) : SSet.{u + 1}) _⦋0⦌}
    (hL : IsLineBundle (Prestack.point k) L) :
    ∃ (m : ℕ) (a : Fin m → k), Ideal.span (Set.range a) = ⊤ ∧
      ∀ (i : Fin m) (c : k), ∃ g : SSet.Edge (structureSheaf (Prestack.point k)) L,
        ∀ y : (dgPoints (Prestack.point k) : SSet.{u + 1}) _⦋0⦌,
          IsInvertibleEdge (g.map (underlyingEvaluation _ y)) ↔
            IsUnit (algebraMap k
              (algebraOf ((dgPoints.algebra _).app _ y)).1.zeroHomology (a i * c)) := by
  let T : Set k := {a | ∀ c : k, ∃ g : SSet.Edge (structureSheaf (Prestack.point k)) L,
    ∀ y : (dgPoints (Prestack.point k) : SSet.{u + 1}) _⦋0⦌,
      IsInvertibleEdge (g.map (underlyingEvaluation _ y)) ↔
        IsUnit (algebraMap k (algebraOf ((dgPoints.algebra _).app _ y)).1.zeroHomology (a * c))}
  have hT : Ideal.span T = ⊤ := by
    by_contra h
    obtain ⟨p, hp, hTp⟩ := Ideal.exists_le_maximal _ h
    obtain ⟨a, ha, hs⟩ := exists_edge_isInvertibleEdge_iff hL hp.isPrime
    exact ha (hTp (Ideal.subset_span hs))
  obtain ⟨t, htT, ht⟩ := (Ideal.span_eq_top_iff_finite T).1 hT
  refine ⟨t.card, fun i => t.equivFin.symm i, ?_, fun i => htT (t.equivFin.symm i).2⟩
  rw [← ht]
  congr 1
  exact (t.equivFin.symm.surjective.range_comp Subtype.val).trans Subtype.range_coe

/-- An element of the ground ring is a unit in the homology in degree zero of the algebra of a dg
point exactly if it is in `π₀` of its animated algebra. -/
theorem isUnit_zeroHomology_iff {Y : Prestack k} (y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) (f : k) :
    IsUnit (algebraMap k (algebraOf ((dgPoints.algebra Y).app _ y)).1.zeroHomology f) ↔
      IsUnit (algebraMap k (pointRing (animatedAlgebras.piZero k) Y.proj y.1.1) f) := by
  let e := zeroHomologyEquiv y.1.2 0
  refine (MulEquiv.isUnit_map e).symm.trans ((congrArg IsUnit (e.commutes f)).to_iff.trans ?_)
  exact (congrArg (fun A : (animatedAlgebras k) _⦋0⦌ =>
    IsUnit (algebraMap k ((animatedAlgebras.piZeroChain A).obj 0) f)) y.2.symm).to_iff

/-- The classical points in an affine open over an ordinary algebra form an affine part of the
classical truncation. -/
theorem isAffineSubprestack_classical_of_open {P : Set (Y.points _⦋0⦌)}
    (hP : IsZariskiOpen (animatedAlgebras.piZero k) Y.proj P)
    {x : (InfinityCat.fullSubcomplex Y.points P : SSet.{u + 1}) _⦋0⦌} (hx : IsStronglyInitial x)
    (hd : animatedAlgebras.IsTruncated 0 (Y.proj.app _ x.1)) :
    IsAffineSubprestack {y : (classicalDGPoints Y : SSet.{u + 1}) _⦋0⦌ | y.1.1.1 ∈ P} := by
  have := animatedAlgebras.quasicategory k
  have : Quasicategory Y.points := quasicategory_of_leftFibrations Y.2
  have hT := SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k
  obtain ⟨G, ε, hε, -⟩ := animatedAlgebras.exists_edge_toAnimated hT
  let R := G.app _ (Y.proj.app _ x.1)
  obtain ⟨I⟩ := (hε (Y.proj.app _ x.1)).nonempty_invStruct
  obtain ⟨e₁, h₁, hpe⟩ := Y.property.exists_lift_edge x.1 I.inv.edge I.inv.src_eq
  let e : SSet.Edge x.1 (Y.points.δ 0 e₁) := SSet.Edge.mk e₁ h₁ rfl
  have hR : Y.proj.app _ (Y.points.δ 0 e₁) = (toAnimated k).app _ R := by
    rw [SSet.δ_naturality_apply Y.proj 0 e₁]
    exact (congrArg _ hpe).trans I.inv.tgt_eq
  let y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌ := ⟨(Y.points.δ 0 e₁, R), hR⟩
  have hy : y.1.1 ∈ P := hP.mem_of_edge e ((vertex_mem_fullSubcomplex_iff _).1 x.2)
  have hi : IsInvertibleEdge (e.map Y.proj) :=
    isInvertibleEdge_of_edge_eq (f := I.inv) hpe.symm ⟨_, _, ⟨I.invHomId⟩, ⟨I.homInvId⟩⟩
  have hinit : IsStronglyInitial (X := (InfinityCat.fullSubcomplex Y.points P : SSet.{u + 1}))
      ⟨y.1.1, (vertex_mem_fullSubcomplex_iff _).2 hy⟩ := by
    have hι := InfinityCat.leftFibrations_fullSubcomplex_ι P fun _ _ e => hP.mem_of_edge e
    have : Quasicategory (InfinityCat.fullSubcomplex Y.points P : SSet.{u + 1}) :=
      quasicategory_of_leftFibrations (q := (InfinityCat.fullSubcomplex Y.points P).ι ≫ Y.proj)
        (MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _ hι Y.2)
    obtain ⟨e', he'⟩ := exists_edge_fullSubcomplex (x := x)
      (y := ⟨y.1.1, (vertex_mem_fullSubcomplex_iff _).2 hy⟩) e
    rw [← he'] at hi
    obtain ⟨J⟩ := ((isInvertibleEdge_iff_edge e').2 (hι.isInvertibleEdge_of_map
      (Y.2.isInvertibleEdge_of_map ((isInvertibleEdge_iff_edge _).1 hi)))).nonempty_invStruct
    exact hx.of_invStruct J
  let c : AffineChart Y := ⟨y, P, hP, (vertex_mem_fullSubcomplex_iff _).2 hy, hinit⟩
  have hc := (AffineChart.isTruncated_zero_iff c).1
    ((animatedAlgebras.isTruncated_iff_of_isInvertibleEdge (e.map Y.proj) hi).1 hd)
  obtain ⟨h, hyi⟩ := isStronglyInitial_dgPoints_of_open hT hP
    ((vertex_mem_fullSubcomplex_iff _).2 hy) hinit
  refine ⟨⟨⟨y, (vertex_mem_fullSubcomplex_iff _).2 hc⟩, (vertex_mem_fullSubcomplex_iff _).2 hy⟩,
    fun n σ hσ => ?_⟩
  obtain ⟨τ, hτ⟩ := hyi n (Subcomplex.lift (σ ≫ Subcomplex.ι _ ≫ (classicalDGPoints Y).ι)
    (range_le_fullSubcomplex _ fun v => (vertex_mem_fullSubcomplex_iff _).1 (σ.app _ v).2))
      (Subtype.ext (congrArg (fun v => v.1.1) hσ))
  obtain ⟨τ₁, hτ₁⟩ := AffineOpens.exists_extension_of_mem (σ ≫ Subcomplex.ι _)
    (τ ≫ Subcomplex.ι _)
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hτ).trans (Subcomplex.lift_ι _ _)))
  exact AffineOpens.exists_extension_of_mem σ τ₁ hτ₁

/-- The animated algebras over which an element of the ground ring is invertible form an open part
of the spectrum, and one of them is initial and an ordinary algebra. -/
theorem exists_isStronglyInitial_isUnit (f : k) :
    ∃ P : Set ((Prestack.point k).points _⦋0⦌),
      IsZariskiOpen (animatedAlgebras.piZero k) (Prestack.point k).proj P ∧
        (∀ A, A ∈ P ↔ IsUnit (algebraMap k (pointRing (animatedAlgebras.piZero k)
          (Prestack.point k).proj A) f)) ∧
        ∃ x : (InfinityCat.fullSubcomplex (Prestack.point k).points P : SSet.{u + 1}) _⦋0⦌,
          IsStronglyInitial x ∧
            animatedAlgebras.IsTruncated 0 ((Prestack.point k).proj.app _ x.1) := by
  have h₀ := isStronglyInitial_ofAlgebraFunctor_ground k
  obtain ⟨P, hZ, hP, x, e, hx, he⟩ := exists_isEtale_basicOpen (Y := Prestack.point k) h₀
    (algebraMap k _ f)
  refine ⟨P, hZ, fun A => ?_, x, hx,
    isTruncated_of_isFlat e he.1 (isTruncated_discreteVertex (CommAlgCat.of k k))⟩
  obtain ⟨d⟩ := h₀.nonempty_edge A
  exact (hP A d).trans (congrArg IsUnit ((pointMap (animatedAlgebras.piZero k)
    (Prestack.point k).proj d).hom.commutes f)).to_iff

/-- The classical points of the spectrum of the ground ring at which an element is invertible form
an affine part. -/
theorem isAffineSubprestack_classical_isUnit (f : k) :
    IsAffineSubprestack {y : (classicalDGPoints (Prestack.point k) : SSet.{u + 1}) _⦋0⦌ |
      IsUnit (algebraMap k
        (algebraOf ((classicalDGPoints.algebra _).app _ y)).1.zeroHomology f)} := by
  obtain ⟨P, hZ, hP, x, hx, hd⟩ := exists_isStronglyInitial_isUnit f
  refine (congrArg IsAffineSubprestack (Set.ext fun y => ?_)).mp
    (isAffineSubprestack_classical_of_open hZ hx hd)
  exact (hP _).trans (isUnit_zeroHomology_iff y.1 f).symm

/-- So do those of an open subscheme that has all primes at which the element does not vanish. -/
theorem isAffineSubprestack_classical_openLocus {U : TopologicalSpace.Opens (PrimeSpectrum k)}
    {f : k} (hf : PrimeSpectrum.basicOpen f ≤ U) :
    IsAffineSubprestack {y : (classicalDGPoints (FurtherNotions.openLocus U) : SSet.{u + 1}) _⦋0⦌ |
      IsUnit (algebraMap k
        (algebraOf ((classicalDGPoints.algebra _).app _ y)).1.zeroHomology f)} := by
  obtain ⟨P, -, hP, x, hx, hd⟩ := exists_isStronglyInitial_isUnit f
  obtain ⟨v, hv, hi⟩ := isStronglyInitial_fullSubcomplex_of_subset
    (P := algebraLocusSet fun R : CommAlgCat.{u} k =>
      Set.range (PrimeSpectrum.comap (algebraMap k R)) ⊆ U)
    (Q := P) (fun A hA => (FurtherNotions.range_comap_algebraMap_subset_basicOpen_iff.2
      ((hP A).1 hA)).trans hf)
    (R := FurtherNotions.openChart U f) (fun z => (hP z.1).symm) hx
  refine (congrArg IsAffineSubprestack (Set.ext fun y => ?_)).mp
    (isAffineSubprestack_classical_of_open (FurtherNotions.isZariskiOpen_openChart U f) hi
      ((congrArg (animatedAlgebras.IsTruncated 0) hv).mpr hd))
  exact (isUnit_zeroHomology_iff y.1 f).symm

end

end DerivedGeometry.AmpleSheafSanity
