import Canon.Lemmas.DerivedGeometry.DG.AlgebraEdgeMap
import Canon.Lemmas.DerivedGeometry.DG.AlgebraEdges
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.ToAnimatedSmooth
import Canon.Lemmas.DerivedGeometry.QCohModel
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Charts.Homotopy
import Canon.Lemmas.DerivedGeometry.SingularSupport.SectionClasses
import Canon.Lemmas.DerivedGeometry.SmoothDescent.SmoothPointInvariance
import Canon.Lemmas.DerivedGeometry.SmoothPoints.CommonRefinement
import Canon.Lemmas.DerivedGeometry.SmoothPointsInitial

/-!
# Related classes along all maps between smooth points

Let `Y` have quasi-smooth smooth points of finite type. An edge between two of them, smooth or
not, factors up to homotopy through a refinement smooth over both, as a smooth map followed by a
section of a smooth map. So every class of degree two of its source has a related class of its
target.

## Main results

* `DerivedGeometry.exists_path_of_compStruct`: triangles of algebras give paths of maps.
* `DerivedGeometry.Prestack.exists_path_of_triangle`: triangles of dg points, too.
* `DerivedGeometry.Prestack.exists_isRelatedClass_of_isSmoothPoint`: related classes exist.
-/

universe u

open CategoryTheory SSet Simplicial Opposite CommDGAlgCat MonoidalCategory
  CartesianMonoidalCategory
open InfinityCat (IsInvertibleEdge IsEquivalence)
open SSet.Truncated.HomotopyCategory (homMk)

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- **Triangles of algebras give paths of maps.** -/
theorem exists_path_of_compStruct [Algebra ℚ k] {R S T : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    {f : R.1 ⟶ S.1} {g : S.1 ⟶ T.1} {h : R.1 ⟶ T.1}
    (c : Edge.CompStruct (algebraEdge f) (algebraEdge g) (algebraEdge h)) :
    ∃ H : R.1 ⟶ PathForms.obj T.1,
      H ≫ PathForms.eval T.1 0 = f ≫ g ∧ H ≫ PathForms.eval T.1 1 = h := by
  have := quasicategory_dgAlgebra k
  obtain ⟨c₀⟩ := (nerve.nonempty_compStruct_iff (algebraMapHom f) (algebraMapHom g)
    (algebraMapHom (f ≫ g))).2 (homOfMap_comp f g).symm
  have c₀' : Edge.CompStruct (algebraEdge f) (algebraEdge g) (algebraEdge (f ≫ g)) :=
    c₀.map (CoherentNerve.ofNerve (semifreeAlgebras k).Obj)
  have heq := ((InfinityCat.TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨c⟩).symm.trans
    ((InfinityCat.TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨c₀'⟩)
  obtain ⟨t⟩ := (InfinityCat.TwoCells.nonempty_compStruct_iff (algebraEdge h)
    (Edge.id (algebraVertex T)) (algebraEdge (f ≫ g))).2
    (((congrArg (_ ≫ ·) (Truncated.HomotopyCategory.homMk_id _)).trans (Category.comp_id _)).trans
      heq)
  have hid : (DGAlgebra k).σ 0 (algebraVertex T) =
      (CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (𝟙 (show (semifreeAlgebras k).Obj from T))) :=
    (SSet.σ_naturality_apply _ (0 : Fin 1) _).symm.trans
      (congrArg _ (nerve.σ_zero_nerveEquiv_symm _))
  obtain ⟨r, hr₁, hr₀⟩ := (CoherentNerve.exists_two_simplex_iff
    (X := show (semifreeAlgebras k).Obj from R) (Y := T)
    (homOfMap (f ≫ g)) (homOfMap h)).1 ⟨t.simplex, t.d₀.trans hid, t.d₁, t.d₂⟩
  refine ⟨mapsUnderFormsEquiv R.1 T.1 (op ⦋1⦌) r, ?_, ?_⟩
  · refine PathForms.comp_eval_eq_of_comp_map 1 ?_
    refine (mapsUnderFormsEquiv_map _ r).symm.trans ?_
    exact (congrArg _ hr₁).trans (mapsUnderFormsEquiv_homOfMap (f ≫ g))
  · refine PathForms.comp_eval_eq_of_comp_map 0 ?_
    refine (mapsUnderFormsEquiv_map _ r).symm.trans ?_
    exact (congrArg _ hr₀).trans (mapsUnderFormsEquiv_homOfMap h)

/-- The identity map gives the identity edge. -/
theorem algebraEdge_id_edge_eq (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) [Algebra ℚ k] :
    (algebraEdge (𝟙 R.1)).edge = (Edge.id (algebraVertex R)).edge := by
  have h : algebraMapHom (R := R) (S := R) (𝟙 R.1) =
      𝟙 (show (semifreeAlgebras k).Obj from R) := homOfMap_id
  rw [algebraEdge, h]
  let R' : (semifreeAlgebras k).Obj := R
  exact congrArg SSet.Edge.edge ((congrArg
    (fun e : SSet.Edge (nerveEquiv.symm R') (nerveEquiv.symm R') =>
      e.map (CoherentNerve.ofNerve (semifreeAlgebras k).Obj))
    (nerve.edgeMk_id R')).trans (SSet.Edge.map_id _ _))

namespace Prestack

/-- **A triangle of dg points gives a path of maps of algebras.** -/
theorem exists_path_of_triangle [Algebra ℚ k] {Y : Prestack k}
    {x y z : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} {a : Edge x y} {b : Edge y z} {c : Edge x z}
    (t : Edge.CompStruct a b c)
    {f : (algebraOf ((dgPoints.algebra Y).app _ x)).1 ⟶
      (algebraOf ((dgPoints.algebra Y).app _ y)).1}
    {g : (algebraOf ((dgPoints.algebra Y).app _ y)).1 ⟶
      (algebraOf ((dgPoints.algebra Y).app _ z)).1}
    {h : (algebraOf ((dgPoints.algebra Y).app _ x)).1 ⟶
      (algebraOf ((dgPoints.algebra Y).app _ z)).1}
    (hf : (algebraEdge f).edge = (dgPoints.algebra Y).app _ a.edge)
    (hg : (algebraEdge g).edge = (dgPoints.algebra Y).app _ b.edge)
    (hh : (algebraEdge h).edge = (dgPoints.algebra Y).app _ c.edge) :
    ∃ H : (algebraOf ((dgPoints.algebra Y).app _ x)).1 ⟶
        PathForms.obj (algebraOf ((dgPoints.algebra Y).app _ z)).1,
      H ≫ PathForms.eval _ 0 = f ≫ g ∧ H ≫ PathForms.eval _ 1 = h :=
  exists_path_of_compStruct (Edge.CompStruct.mk ((dgPoints.algebra Y).app _ t.simplex)
    (((t.map (dgPoints.algebra Y)).d₂).trans hf.symm)
    (((t.map (dgPoints.algebra Y)).d₀).trans hg.symm)
    (((t.map (dgPoints.algebra Y)).d₁).trans hh.symm))

variable [Algebra ℚ k] [IsNoetherianRing k] (hT : IsEquivalence (toAnimated k)) {Y : Prestack k}
  (hft : ∀ y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌, Algebra.FiniteType k
    (CommDGAlgCat.zeroHomology (algebraOf ((smoothPoints.algebra Y).app _ y)).1))
  (hqs : ∀ y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌,
    DG.IsQuasiSmoothAlgebra (algebraOf ((smoothPoints.algebra Y).app _ y)))

omit [IsNoetherianRing k] in
/-- A map of dg points with a smooth edge of points has a flat map of algebras, smooth on
`H₀`. -/
theorem isFlatMap_and_smooth_of_edge {x y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} (e : Edge x y)
    {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}} {φ : R.1 ⟶ S.1}
    (hφ : (algebraEdge φ).edge = (dgPoints.algebra Y).app _ e.edge)
    (h : animatedAlgebras.IsSmooth (Y.proj.app _ ((dgPoints.point Y).app _ e.edge))) :
    IsFlatMap φ ∧ (zeroHomologyMap φ).toRingHom.Smooth := by
  have h' : animatedAlgebras.IsSmooth ((toAnimated k).app _ (algebraEdge φ).edge) := by
    rw [hφ]
    exact e.edge.2 ▸ h
  refine ⟨isFlatMap_of_isFlat φ h'.1, ?_⟩
  have h₀ := ((isSmooth_toAnimated_iff (algebraEdge φ).edge).1 h').2
  rw [← mapZeroHomology_eq_zeroHomologyMap, ← smooth_homologyZeroMap_iff]
  have key : ∀ ψ : R.1 ⟶ S.1, ψ = φ → (homologyZeroMap ψ).Smooth →
      (homologyZeroMap φ).Smooth := fun _ hψ => hψ ▸ id
  exact key _ (simplexMap_algebraEdge φ) h₀

include hT hft hqs in
/-- **Related classes exist along every map of algebras between two smooth points.** -/
theorem exists_isRelatedClass_of_isSmoothPoint {w₁ w₂ : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    (h₁ : IsSmoothPoint Y w₁.1.1) (h₂ : IsSmoothPoint Y w₂.1.1) (e : Edge w₁ w₂)
    (φ : (algebraOf ((dgPoints.algebra Y).app _ w₁)).1 ⟶
      (algebraOf ((dgPoints.algebra Y).app _ w₂)).1)
    (hφ : (algebraEdge φ).edge = (dgPoints.algebra Y).app _ e.edge)
    (ξ : DG.DegreeTwoClass (algebraOf ((dgPoints.algebra Y).app _ w₁)).1) :
    ∃ ξ', DG.IsRelatedClass φ ξ ξ' := by
  obtain ⟨hdq, hYq, -⟩ := id (isEquivalence_dgPoints_fst hT Y)
  have := animatedAlgebras.quasicategory k
  have := quasicategory_dgAlgebra k
  have := InfinityCat.isEquivalence_hoFunctor_map (isEquivalence_dgPoints_fst hT Y)
  let P := (hoFunctor.map (dgPoints.point Y)).toFunctor
  obtain ⟨c, α, β, σ, hc, hα, hβ, ⟨tα⟩, ⟨tβ⟩⟩ :=
    exists_refinement_of_edge h₁ h₂ (e.map (dgPoints.point Y))
  -- a dg point over the refinement
  obtain ⟨w, j, hj⟩ := (isEquivalence_dgPoints_fst hT Y).exists_invertible_edge_to c
  have hji : IsIso (homMk (V := (truncation 2).obj Y.points) j.toTruncated) :=
    (SSet.isInvertibleEdge_iff_isIso_homMk _).1 ((InfinityCat.isInvertibleEdge_iff_edge _).1 hj)
  obtain ⟨j', hj'⟩ := InfinityCat.TwoCells.exists_homMk_eq (E := Y.points)
    (inv (homMk (V := (truncation 2).obj Y.points) j.toTruncated))
  have hj'i : IsInvertibleEdge j' := by
    refine (InfinityCat.isInvertibleEdge_iff_edge _).2
      ((SSet.isInvertibleEdge_iff_isIso_homMk _).2 ?_)
    rw [hj']
    infer_instance
  have hw : IsSmoothPoint Y w.1.1 := hc.of_isInvertibleEdge j' hj'i
  -- the three morphisms
  have lift : ∀ {x y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
      (m : hoObj ((dgPoints.point Y).app _ x) ⟶ hoObj ((dgPoints.point Y).app _ y)),
      ∃ f : Edge x y,
        homMk (V := (truncation 2).obj Y.points) (f.map (dgPoints.point Y)).toTruncated = m :=
    fun {x y} m => by
      obtain ⟨f, hf⟩ := InfinityCat.TwoCells.exists_homMk_eq
        (E := (dgPoints Y : SSet.{u + 1})) (x := x) (y := y)
        (P.preimage (X := hoObj x) (Y := hoObj y) m)
      exact ⟨f, (congrArg P.map hf).trans (P.map_preimage (X := hoObj x) (Y := hoObj y) m)⟩
  obtain ⟨ea, hea⟩ := lift (homMk (V := (truncation 2).obj Y.points) α.toTruncated ≫
    homMk (V := (truncation 2).obj Y.points) j'.toTruncated)
  obtain ⟨eb, heb⟩ := lift (homMk (V := (truncation 2).obj Y.points) β.toTruncated ≫
    homMk (V := (truncation 2).obj Y.points) j'.toTruncated)
  obtain ⟨es, hes⟩ := lift (homMk (V := (truncation 2).obj Y.points) j.toTruncated ≫
    homMk (V := (truncation 2).obj Y.points) σ.toTruncated)
  have hsmooth : ∀ {x : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
      {γ : Edge ((dgPoints.point Y).app _ x) c} {f : Edge x w},
      animatedAlgebras.IsSmooth (Y.proj.app _ γ.edge) →
      homMk (V := (truncation 2).obj Y.points) (f.map (dgPoints.point Y)).toTruncated =
        homMk (V := (truncation 2).obj Y.points) γ.toTruncated ≫
          homMk (V := (truncation 2).obj Y.points) j'.toTruncated →
      animatedAlgebras.IsSmooth (Y.proj.app _ ((dgPoints.point Y).app _ f.edge)) :=
    fun {x γ f} hγ h => by
      obtain ⟨t⟩ := (InfinityCat.TwoCells.nonempty_compStruct_iff γ j'
        (f.map (dgPoints.point Y))).2 h.symm
      let t' := t.map Y.proj
      have h' := isSmooth_δ_one t'.simplex (by rw [t'.d₂]; exact hγ) (by
        rw [t'.d₀]
        exact animatedAlgebras.isSmooth_of_isInvertibleEdge _ (hj'i.map Y.proj))
      rw [t'.d₁] at h'
      exact h'
  -- the triangles of dg points
  have tri : ∀ {x : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
      {γ : Edge ((dgPoints.point Y).app _ x) c} {f : Edge x w} {g : Edge x w₂},
      homMk (V := (truncation 2).obj Y.points) (f.map (dgPoints.point Y)).toTruncated =
        homMk (V := (truncation 2).obj Y.points) γ.toTruncated ≫
          homMk (V := (truncation 2).obj Y.points) j'.toTruncated →
      homMk (V := (truncation 2).obj Y.points) γ.toTruncated ≫
          homMk (V := (truncation 2).obj Y.points) σ.toTruncated =
        homMk (V := (truncation 2).obj Y.points) (g.map (dgPoints.point Y)).toTruncated →
      Nonempty (Edge.CompStruct f es g) := fun {x γ f g} hf hg => by
    refine (InfinityCat.TwoCells.nonempty_compStruct_iff f es g).2 (P.map_injective ?_)
    refine (P.map_comp (X := hoObj x) (Y := hoObj w) (Z := hoObj w₂) _ _).trans ?_
    refine (congrArg₂ (· ≫ ·) hf hes).trans (Eq.trans ?_ hg)
    rw [hj']
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (IsIso.inv_hom_id_assoc _ _))
  obtain ⟨ta⟩ := tri hea ((InfinityCat.TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨tα⟩)
  obtain ⟨tb⟩ := tri (g := Edge.id w₂) heb
    (((InfinityCat.TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨tβ⟩).trans
      (by rw [Edge.map_id]; rfl))
  -- the maps of algebras
  let alg := dgPoints.algebra Y
  have hv : ∀ x : (dgPoints Y : SSet.{u + 1}) _⦋0⦌,
      alg.app _ x = algebraVertex (algebraOf (alg.app _ x)) :=
    fun x => (algebraVertex_algebraOf _).symm
  obtain ⟨a, ha⟩ := exists_algebraEdge_eq ((ea.map alg).ofEq (hv _) (hv _))
  obtain ⟨b, hb⟩ := exists_algebraEdge_eq ((eb.map alg).ofEq (hv _) (hv _))
  obtain ⟨s, hs⟩ := exists_algebraEdge_eq ((es.map alg).ofEq (hv _) (hv _))
  obtain ⟨haf, has⟩ := isFlatMap_and_smooth_of_edge ea ha (hsmooth hα hea)
  obtain ⟨hbf, hbs⟩ := isFlatMap_and_smooth_of_edge eb hb (hsmooth hβ heb)
  obtain ⟨K, hK₀, hK₁⟩ := exists_path_of_compStruct (f := a) (g := s) (h := φ)
    (Edge.CompStruct.mk (alg.app _ ta.simplex)
      (((ta.map alg).d₂).trans ha.symm) (((ta.map alg).d₀).trans hs.symm)
      (((ta.map alg).d₁).trans hφ.symm))
  obtain ⟨H, hH₀, hH₁⟩ := exists_path_of_compStruct (f := b) (g := s) (h := 𝟙 _)
    (Edge.CompStruct.mk (alg.app _ tb.simplex)
      (((tb.map alg).d₂).trans hb.symm) (((tb.map alg).d₀).trans hs.symm)
      (((tb.map alg).d₁).trans (by
        rw [algebraEdge_id_edge_eq, Edge.map_id, ← hv])))
  have := hft ⟨w₁, mem_smoothPoints_of_isSmoothPoint h₁⟩
  have := hft ⟨w₂, mem_smoothPoints_of_isSmoothPoint h₂⟩
  have := hft ⟨w, mem_smoothPoints_of_isSmoothPoint hw⟩
  exact exists_isRelatedClass_of_section (algebraOf _).2 (algebraOf _).2 (algebraOf _).2
    (hqs ⟨w₁, mem_smoothPoints_of_isSmoothPoint h₁⟩)
    (hqs ⟨w₂, mem_smoothPoints_of_isSmoothPoint h₂⟩)
    (hqs ⟨w, mem_smoothPoints_of_isSmoothPoint hw⟩)
    haf has hbf hbs hH₀ hH₁ hK₀ hK₁ ξ

end Prestack

end DerivedGeometry

end
