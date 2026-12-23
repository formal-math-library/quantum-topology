import Canon.DerivedGeometry.QuasiSmooth.Sing
import Canon.Lemmas.DerivedGeometry.AffineOpens
import Canon.Lemmas.DerivedGeometry.AffineSheaves.InitialPoint
import Canon.Lemmas.DerivedGeometry.AnimatedDG.ResolutionComparison
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Charts.Lifting
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.PathForms
import Canon.Lemmas.InfinityCat.LocalizationRestriction
import Canon.Lemmas.InfinityCat.CoherentVertices
import Canon.Lemmas.InfinityCat.UpwardClosed

/-!
# Maps of charts are unique up to homotopy

The dg points in an affine open have the point of that open as a strongly initial one, when dg
algebras model animated algebras.  So two maps of charts with the same ends bound a triangle of
dg points with an identity, and their maps of algebras are the ends of a path of maps.

* `DerivedGeometry.Prestack.isStronglyInitial_dgPoints_of_open`: the initial dg point;
* `DerivedGeometry.Prestack.exists_path_of_edges`, `DerivedGeometry.Prestack.IsChartMap.exists_path`:
  the homotopy of two maps out of the initial point, in particular of two maps of charts.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  CommDGAlgCat

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

namespace PolynomialForm

variable {n m : ℕ}

/-- The value at a vertex of a pullback of forms is the value at its image. -/
theorem vertexValue_pullback (θ : Fin (n + 1) → Fin (m + 1)) (v : Fin (n + 1))
    (w : PolynomialForm k m) :
    vertexValue v (pullback θ w) = vertexValue (θ v) w := by
  induction w using induction' with
  | hmap q =>
    have hq : ∀ {l : ℕ} (v : Fin (l + 1)) (q : MvPolynomial (Fin l) k),
        vertexValue v (algebraMap _ (PolynomialForm k l) q) =
          MvPolynomial.aeval (fun i => if i.succ = v then (1 : k) else 0) q := fun v q => by
      simp [vertexValue, ExteriorAlgebra.algebraMapInv]
    have hv : ∀ j : Fin (n + 1), MvPolynomial.aeval (fun i : Fin n => if i.succ = v then (1 : k) else 0)
        (vertexCoordinate (k := k) j) = if j = v then 1 else 0 := by
      intro j
      cases j using Fin.cases with
      | zero =>
        cases v using Fin.cases with
        | zero => simp [vertexCoordinate, Fin.succ_ne_zero]
        | succ v => simp [vertexCoordinate, (Fin.succ_ne_zero v).symm]
      | succ j => rw [vertexCoordinate_succ, MvPolynomial.aeval_X]
    rw [pullback_algebraMap, hq, hq, ← AlgHom.comp_apply]
    refine congrArg (fun φ : MvPolynomial (Fin m) k →ₐ[k] k => φ q)
      (MvPolynomial.algHom_ext fun i => ?_)
    rw [AlgHom.comp_apply, coordinateMap, MvPolynomial.aeval_X, map_sum, MvPolynomial.aeval_X]
    rw [Finset.sum_congr rfl fun j _ => hv j, Finset.sum_ite_eq']
    simp [eq_comm]
  | hdt i => rw [pullback_dt, vertexValue_d, dt_eq_d, vertexValue_d]
  | hmul a b ha hb => simp only [map_mul, ha, hb]
  | hadd a b ha hb => simp only [map_add, ha, hb]

end PolynomialForm

namespace PathForms

variable {R S : CommDGAlgCat.{u} k}

/-- A path that restricts to a constant at a face has that value at the vertex of the face. -/
theorem comp_eval_eq_of_comp_map (i : Fin 2) {H : R ⟶ (tensorForms S).obj (op ⦋1⦌)} {f : R ⟶ S}
    (h : H ≫ (tensorForms S).map (SimplexCategory.δ i).op = f ≫ constants S (op ⦋0⦌)) :
    H ≫ eval S ((SimplexCategory.δ i).toOrderHom 0) = f := by
  let v : Fin 2 := (SimplexCategory.δ i).toOrderHom 0
  let g : (polynomialForms k).obj (op ⦋0⦌) ⟶ S :=
    (polynomialForms k).map (SimplexCategory.σ (0 : Fin 1)).op ≫ vertexHom S v
  have hg : (polynomialForms k).map (SimplexCategory.δ i).op ≫ g = vertexHom S v := by
    refine ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext fun w => ?_))
    show algebraMap k S.obj.carrier (PolynomialForm.vertexValue v
        (PolynomialForm.pullback (k := k) (n := 1) (m := 0) (SimplexCategory.σ 0).toOrderHom
          (PolynomialForm.pullback (k := k) (n := 0) (m := 1) (SimplexCategory.δ i).toOrderHom
            w))) = algebraMap k S.obj.carrier (PolynomialForm.vertexValue v w)
    refine congrArg (algebraMap k S.obj.carrier) ((PolynomialForm.vertexValue_pullback _ v _).trans
      ((PolynomialForm.vertexValue_pullback _ _ _).trans ?_))
    exact congrArg (fun j => PolynomialForm.vertexValue j (w : PolynomialForm k 1))
      (congrArg (SimplexCategory.δ i).toOrderHom
        (Subsingleton.elim (α := Fin 1) ((SimplexCategory.σ (0 : Fin 1)).toOrderHom v) 0))
  have he : (tensorForms S).map (SimplexCategory.δ i).op ≫ descForms (𝟙 S) g =
      eval S v := by
    refine tensorForms_hom_ext ?_ ?_
    · rw [constants_map_assoc, constants_descForms]
      exact (tensorLeft_tensorDesc _ _).symm
    · rw [← Category.assoc, ← (formsIncl S).naturality, Category.assoc, formsIncl_descForms]
      exact hg.trans (tensorRight_tensorDesc _ _).symm
  rw [← he, ← Category.assoc, h, Category.assoc, constants_descForms, Category.comp_id]

end PathForms

namespace Prestack

variable {Y : Prestack k}

/-- When dg algebras model animated algebras, the dg points in an affine open have those over its
point as strongly initial ones. -/
theorem isStronglyInitial_dgPoints_of_open (hT : InfinityCat.IsEquivalence (toAnimated k))
    {P : Set (Y.points _⦋0⦌)} (hP : IsZariskiOpen (animatedAlgebras.piZero k) Y.proj P)
    {y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    (hy : y.1.1 ∈ (InfinityCat.fullSubcomplex Y.points P).obj (op ⦋0⦌))
    (hinit : InfinityCat.IsStronglyInitial
      (X := (InfinityCat.fullSubcomplex Y.points P : SSet.{u + 1})) ⟨y.1.1, hy⟩) :
    ∃ h : y ∈ (InfinityCat.fullSubcomplex (dgPoints Y : SSet.{u + 1})
        {z | z.1.1 ∈ P}).obj (op ⦋0⦌),
      InfinityCat.IsStronglyInitial (X := (InfinityCat.fullSubcomplex (dgPoints Y : SSet.{u + 1})
        {z | z.1.1 ∈ P} : SSet.{u + 1})) ⟨y, h⟩ := by
  let Q : Set ((dgPoints Y : SSet.{u + 1}) _⦋0⦌) := {z | z.1.1 ∈ P}
  let Z : Prestack k := ⟨Over.mk ((InfinityCat.fullSubcomplex Y.points P).ι ≫ Y.proj),
    leftHornInclusions.{u + 1}.rlp.comp_mem _ _
      (InfinityCat.leftFibrations_fullSubcomplex_ι P fun _ _ e => hP.mem_of_edge e) Y.2⟩
  refine ⟨(InfinityCat.vertex_mem_fullSubcomplex_iff _).2
    ((InfinityCat.vertex_mem_fullSubcomplex_iff _).1 hy), fun n σ hσ => ?_⟩
  let toZ : (InfinityCat.fullSubcomplex (dgPoints Y : SSet.{u + 1}) Q : SSet.{u + 1}) ⟶
      dgPoints Z :=
    { app := fun d => ↾fun x => ⟨(⟨x.1.1.1, x.2⟩, x.1.1.2), x.1.2⟩ }
  let ofZ : (dgPoints Z : SSet.{u + 1}) ⟶ dgPoints Y :=
    { app := fun d => ↾fun x => ⟨(x.1.1.1, x.1.2), x.2⟩ }
  let z : (dgPoints Z : SSet.{u + 1}) _⦋0⦌ := ⟨(⟨y.1.1, hy⟩, y.1.2), y.2⟩
  have hz : InfinityCat.IsStronglyInitial z := isStronglyInitial_dgPoint_of_point hT Z hinit
  obtain ⟨τ, hτ⟩ := hz n (σ ≫ toZ) (congrArg (toZ.app _) hσ)
  exact AffineOpens.exists_extension_of_mem σ (τ ≫ ofZ)
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ ofZ) hτ))

/-- Two edges out of a strongly initial dg point of a Zariski open with the same ends have
homotopic maps of dg algebras. -/
theorem exists_path_of_edges {P : Set (Y.points _⦋0⦌)}
    (hP : IsZariskiOpen (animatedAlgebras.piZero k) Y.proj P)
    {y y' : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    {hyQ : y ∈ (InfinityCat.fullSubcomplex (dgPoints Y : SSet.{u + 1})
      {z | z.1.1 ∈ P}).obj (op ⦋0⦌)}
    (hQ : InfinityCat.IsStronglyInitial (X := (InfinityCat.fullSubcomplex
      (dgPoints Y : SSet.{u + 1}) {z | z.1.1 ∈ P} : SSet.{u + 1})) ⟨y, hyQ⟩)
    {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}} {f g : R.1 ⟶ S.1} (ef eg : Edge y y')
    (hef : (dgPoints.algebra Y).app _ ef.edge = (algebraEdge f).edge)
    (heg : (dgPoints.algebra Y).app _ eg.edge = (algebraEdge g).edge) :
    ∃ H : R.1 ⟶ PathForms.obj S.1,
      H ≫ PathForms.eval S.1 0 = f ∧ H ≫ PathForms.eval S.1 1 = g := by
  have hy' : (dgPoints.algebra Y).app _ y' = algebraVertex S := by
    rw [← ef.tgt_eq]
    exact (SSet.δ_naturality_apply (dgPoints.algebra Y) (0 : Fin 2) ef.edge).trans
      ((congrArg _ hef).trans (algebraEdge f).tgt_eq)
  let Q : Set ((dgPoints Y : SSet.{u + 1}) _⦋0⦌) := {z | z.1.1 ∈ P}
  have hyP : y ∈ Q := (InfinityCat.vertex_mem_fullSubcomplex_iff _).1 hyQ
  have hy'P : y' ∈ Q := hP.mem_of_edge (ef.map ((dgPoints Y).ι ≫ fst _ _)) hyP
  let a : (InfinityCat.fullSubcomplex (dgPoints Y : SSet.{u + 1}) Q : SSet.{u + 1}) _⦋0⦌ :=
    ⟨y, hyQ⟩
  let b : (InfinityCat.fullSubcomplex (dgPoints Y : SSet.{u + 1}) Q : SSet.{u + 1}) _⦋0⦌ :=
    ⟨y', (InfinityCat.vertex_mem_fullSubcomplex_iff _).2 hy'P⟩
  let Ef : Edge a b := Edge.mk ⟨ef.edge, InfinityCat.mem_fullSubcomplex_of_edge ef hyP hy'P⟩
    (Subtype.ext ef.src_eq) (Subtype.ext ef.tgt_eq)
  let Eg : Edge a b := Edge.mk ⟨eg.edge, InfinityCat.mem_fullSubcomplex_of_edge eg hyP hy'P⟩
    (Subtype.ext eg.src_eq) (Subtype.ext eg.tgt_eq)
  obtain ⟨σ, hσ, hiff⟩ := InfinityCat.exists_boundary_two Eg (Edge.id b) Ef
  obtain ⟨c⟩ := hiff.1 (hQ 1 σ hσ)
  let τ : (DGAlgebra k) _⦋2⦌ := (dgPoints.algebra Y).app _ c.simplex.1
  have hd₁ : (DGAlgebra k).δ 1 τ = (algebraEdge f).edge :=
    (SSet.δ_naturality_apply (dgPoints.algebra Y) (1 : Fin 3) c.simplex.1).symm.trans
      ((congrArg ((dgPoints.algebra Y).app _) (congrArg Subtype.val c.d₁)).trans hef)
  have hd₂ : (DGAlgebra k).δ 2 τ = (algebraEdge g).edge :=
    (SSet.δ_naturality_apply (dgPoints.algebra Y) (2 : Fin 3) c.simplex.1).symm.trans
      ((congrArg ((dgPoints.algebra Y).app _) (congrArg Subtype.val c.d₂)).trans heg)
  have hd₀ : (DGAlgebra k).δ 0 τ = (DGAlgebra k).σ 0 ((dgPoints.algebra Y).app _ y') :=
    (SSet.δ_naturality_apply (dgPoints.algebra Y) (0 : Fin 3) c.simplex.1).symm.trans
      ((congrArg ((dgPoints.algebra Y).app _) (congrArg Subtype.val c.d₀)).trans
        (SSet.σ_naturality_apply (dgPoints.algebra Y) (0 : Fin 1) y'))
  have hid : (DGAlgebra k).σ 0 ((dgPoints.algebra Y).app _ y') =
      (CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (𝟙 (show (semifreeAlgebras k).Obj from S))) :=
    Eq.trans (congrArg ((DGAlgebra k).σ 0) hy')
      ((SSet.σ_naturality_apply _ (0 : Fin 1) _).symm.trans
        (congrArg _ (nerve.σ_zero_nerveEquiv_symm _)))
  obtain ⟨r, hr₁, hr₀⟩ := (CoherentNerve.exists_two_simplex_iff
    (X := show (semifreeAlgebras k).Obj from R) (Y := S)
    (homOfMap f) (homOfMap g)).1 ⟨τ, hd₀.trans hid, hd₁, hd₂⟩
  refine ⟨mapsUnderFormsEquiv R.1 S.1 (op ⦋1⦌) r, ?_, ?_⟩
  · refine PathForms.comp_eval_eq_of_comp_map 1 ?_
    refine (mapsUnderFormsEquiv_map _ r).symm.trans ?_
    exact (congrArg _ hr₁).trans (mapsUnderFormsEquiv_homOfMap f)
  · refine PathForms.comp_eval_eq_of_comp_map 0 ?_
    refine (mapsUnderFormsEquiv_map _ r).symm.trans ?_
    exact (congrArg _ hr₀).trans (mapsUnderFormsEquiv_homOfMap g)

/-- When dg algebras model animated algebras, two maps of charts with the same ends are homotopic
as maps of dg algebras. -/
theorem IsChartMap.exists_path (hT : InfinityCat.IsEquivalence (toAnimated k))
    {y y' : AffineChart Y} {f g : y.algebra.1 ⟶ y'.algebra.1} (hf : IsChartMap y y' f)
    (hg : IsChartMap y y' g) :
    ∃ H : y.algebra.1 ⟶ PathForms.obj y'.algebra.1,
      H ≫ PathForms.eval y'.algebra.1 0 = f ∧ H ≫ PathForms.eval y'.algebra.1 1 = g := by
  obtain ⟨P, hP, hy, hinit⟩ := y.2
  obtain ⟨hyQ, hQ⟩ := isStronglyInitial_dgPoints_of_open hT hP hy hinit
  obtain ⟨ef, hef⟩ := hf
  obtain ⟨eg, heg⟩ := hg
  exact exists_path_of_edges hP hQ ef eg hef heg

end Prestack

end DerivedGeometry
