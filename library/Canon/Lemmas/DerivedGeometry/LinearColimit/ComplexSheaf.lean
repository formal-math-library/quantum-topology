import Canon.Lemmas.DerivedGeometry.DGModule.MappingHomotopy
import Canon.Lemmas.DerivedGeometry.LinearColimit.DiagramShape
import Canon.Lemmas.InfinityCat.CatColimits.CylinderSheaf
import Canon.Lemmas.InfinityCat.CatLimits.SimplexSheafOver

/-!
# Maps out of the complexes of shapes are glued on simplices

A map out of the complex of a diagram is a value at each nondegenerate simplex and basis element,
commuting with the differential, so compatible maps out of the complexes over the simplices of a
shape come from one map out of the complex of the shape.

## Main results

* `DerivedGeometry.existsUnique_levelHom`: maps out of the complexes of simplices glue.
* `DerivedGeometry.isSheafOnSimplicesOver_diagramMapsFunctor`: the gluing, for simplices of maps.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialObject

noncomputable section

namespace DerivedGeometry

open DGModule (LevelHom levelMod levelHom toLevel)

variable {𝔄 : Type} [Category.{u} 𝔄] {L : SSet.{u}} (q : L ⟶ nerve 𝔄) {k : Type u}
  [Field k] (W : 𝔄 ⥤ ModuleCat.{u} k) {T : SemifreeModule (groundAlgebra k).obj}
  {d : SimplexCategoryᵒᵖ}

/-- The value of a combination of the values on the generators at a generator. -/
theorem extend_toLevel_gen (v : (diagramComplex q W).basis → (levelMod T d).toDGModule.carrier)
    (i : (diagramComplex q W).basis) :
    (levelMod (diagramComplex q W) d).extend (levelMod T d).toDGModule v
      (toLevel (diagramComplex q W) d ((diagramComplex q W).gen i).val) = v i := by
  refine (congrArg _ (DGModule.toLevel_gen (M := diagramComplex q W) (d := d) i)).trans ?_
  exact (Finsupp.linearCombination_single _ _ _).trans (one_smul _ _)

section Glue

variable {r : ∀ n : ℕ, ((Δ[n] : SSet.{u}) ⟶ L) → ((Δ[n] : SSet.{u}) ⟶ nerve 𝔄)}
  (hr : ∀ n t, t ≫ q = r n t)
  (x : ∀ (n : ℕ) (t : (Δ[n] : SSet.{u}) ⟶ L), LevelHom (diagramComplex (r n t) W) T d)

/-- The top simplex and a basis element over a basis element of the diagram. -/
theorem exists_topBasis {n : ℕ} (b : DiagramBasis q W (op ⦋n⦌)) :
    ∃ i : DiagramBasis (r n (SSet.yonedaEquiv.symm b.1)) W (op ⦋n⦌),
      i.1 = SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{u})) ∧
        diagramPushBasisOf q W (SSet.yonedaEquiv.symm b.1) (hr n _) _ i = b :=
  exists_diagramPushBasisOf q W _ _ _ b (SSet.app_top b.1).symm

/-- The glued value at a simplex and a basis element. -/
def gluedValue {n : ℕ} (b : DiagramBasis q W (op ⦋n⦌)) :
    (levelMod T d).toDGModule.carrier :=
  (x n (SSet.yonedaEquiv.symm b.1)).toLinearMap
    (toLevel _ d (diagramElement (r n (SSet.yonedaEquiv.symm b.1)) W
      (exists_topBasis q W hr b).choose))

variable (hx : ∀ (m n : ℕ) (θ : (Δ[m] : SSet.{u}) ⟶ Δ[n]) (t : Δ[n] ⟶ L)
  (e : θ ≫ r n t = r m (θ ≫ t)),
  levelHom (diagramComplexMapOf (r n t) W θ e) d ≫ x n t = x m (θ ≫ t))

include hx

/-- The glued values restrict to the values on each simplex. -/
theorem gluedValue_push {m l : ℕ} (t : (Δ[m] : SSet.{u}) ⟶ L)
    (i : DiagramBasis (r m t) W (op ⦋l⦌)) :
    gluedValue q W hr x (diagramPushBasisOf q W t (hr m t) _ i) =
      (x m t).toLinearMap (toLevel _ d (diagramElement (r m t) W i)) := by
  let b := diagramPushBasisOf q W t (hr m t) _ i
  let θ : (Δ[l] : SSet.{u}) ⟶ Δ[m] := SSet.yonedaEquiv.symm i.1
  have hθ : θ ≫ t = SSet.yonedaEquiv.symm b.1 :=
    SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_comp _ t).trans
      (((congrArg (t.app _) (Equiv.apply_symm_apply _ i.1)).trans
        (diagramPushBasisOf_fst q W t (hr m t) i).symm).trans
          (Equiv.apply_symm_apply SSet.yonedaEquiv b.1).symm))
  have key : ∀ (t' : (Δ[l] : SSet.{u}) ⟶ L), θ ≫ t = t' →
      ∀ j : DiagramBasis (r l t') W (op ⦋l⦌), j.1 = SSet.yonedaEquiv (𝟙 (Δ[l] : SSet.{u})) →
      diagramPushBasisOf q W t' (hr l t') _ j = b →
      (x l t').toLinearMap (toLevel _ d (diagramElement (r l t') W j)) =
        (x m t).toLinearMap (toLevel _ d (diagramElement (r m t) W i)) := by
    rintro _ rfl j h₁ h₂
    have e : θ ≫ r m t = r l (θ ≫ t) := by rw [← hr, ← hr, Category.assoc]
    have hj : diagramPushBasisOf (r m t) W θ e _ j = i := by
      refine diagramPushBasisOf_injective q W t (hr m t) ?_ ?_
      · rw [diagramPushBasisOf_fst, h₁]
        exact SSet.app_top i.1
      · exact (diagramPushBasisOf_comp q W t (hr m t) θ e j).trans h₂
    rw [← hx l m θ t e, DGModule.comp_apply, DGModule.levelHom_toLevel,
      diagramComplexMapOf_element, hj]
  exact key _ hθ _ (exists_topBasis q W hr b).choose_spec.1
    (exists_topBasis q W hr b).choose_spec.2

/-- The glued values vanish at degenerate simplices. -/
theorem gluedValue_eq_zero {n : ℕ} {b : DiagramBasis q W (op ⦋n⦌)}
    (h : b.1 ∈ L.degenerate n) : gluedValue q W hr x b = 0 := by
  obtain ⟨m, hm, f, y, hy⟩ := h
  obtain ⟨i, hi, rfl⟩ := exists_diagramPushBasisOf q W (SSet.yonedaEquiv.symm y) (hr m _)
    ((Δ[m] : SSet.{u}).map f.op (SSet.yonedaEquiv (𝟙 (Δ[m] : SSet.{u})))) b
    (hy.symm.trans ((congrArg (L.map f.op) (SSet.app_top y)).symm.trans
      (NatTrans.naturality_apply (SSet.yonedaEquiv.symm y) f.op _).symm))
  rw [gluedValue_push q W hr x hx _ i, diagramElement_eq_zero _ _
    (show i.1 ∈ (Δ[m] : SSet.{u}).degenerate n from hi ▸ ⟨m, hm, f, _, rfl⟩), map_zero, map_zero]

/-- The combination of the glued values at the generators has the glued value at each element. -/
theorem extend_gluedValue {n : ℕ} (b : DiagramBasis q W (op ⦋n⦌)) :
    (levelMod (diagramComplex q W) d).extend (levelMod T d).toDGModule
        (fun c : DiagramGenerator q W => gluedValue q W hr x c.2.1) (toLevel (diagramComplex q W) d
          (diagramElement q W b)) = gluedValue q W hr x b := by
  by_cases h : b.1 ∈ L.degenerate n
  · rw [diagramElement_eq_zero q W h, gluedValue_eq_zero q W hr x hx h]
    exact (congrArg _ (map_zero _)).trans (map_zero _)
  · exact (congrArg _ (congrArg (toLevel _ d) (diagramElement_val q W ⟨b, h⟩))).trans
      (extend_toLevel_gen q W (fun c : DiagramGenerator q W => gluedValue q W hr x c.2.1)
        ⟨n, ⟨b, h⟩⟩)

/-- The combination of the glued values restricts to each given map. -/
theorem extend_gluedValue_comp {m : ℕ} (t : (Δ[m] : SSet.{u}) ⟶ L)
    (y : (levelMod (diagramComplex (r m t) W) d).toDGModule.carrier) :
    (levelMod (diagramComplex q W) d).extend (levelMod T d).toDGModule
        (fun c : DiagramGenerator q W => gluedValue q W hr x c.2.1)
        ((levelHom (diagramComplexMapOf q W t (hr m t)) d).toLinearMap y) =
      (x m t).toLinearMap y := by
  suffices h : ((levelMod (diagramComplex q W) d).extend (levelMod T d).toDGModule
        (fun c : DiagramGenerator q W => gluedValue q W hr x c.2.1)).comp
          (levelHom (diagramComplexMapOf q W t (hr m t)) d).toLinearMap =
      (x m t).toLinearMap from LinearMap.congr_fun h y
  refine Finsupp.lhom_ext' fun c => LinearMap.ext_ring ?_
  obtain ⟨l, c⟩ := c
  show (levelMod (diagramComplex q W) d).extend _ _
      ((levelHom (diagramComplexMapOf q W t (hr m t)) d).toLinearMap
        ((levelMod (diagramComplex (r m t) W) d).gen ⟨l, c⟩).val) =
    (x m t).toLinearMap ((levelMod (diagramComplex (r m t) W) d).gen ⟨l, c⟩).val
  have hc : toLevel (diagramComplex (r m t) W) d (diagramElement (r m t) W c.1) =
      ((levelMod (diagramComplex (r m t) W) d).gen ⟨l, c⟩).val :=
    (congrArg (toLevel _ d) (diagramElement_val (r m t) W c)).trans
      (DGModule.toLevel_gen (M := diagramComplex (r m t) W) _)
  rw [← hc, DGModule.levelHom_toLevel, diagramComplexMapOf_element,
    extend_gluedValue q W hr x hx, gluedValue_push q W hr x hx]

/-- Compatible maps out of the complexes of the simplices of a shape come from a unique map out
of the complex of the shape. -/
theorem existsUnique_levelHom :
    ∃! a : LevelHom (diagramComplex q W) T d,
      ∀ (n : ℕ) (t : (Δ[n] : SSet.{u}) ⟶ L),
        levelHom (diagramComplexMapOf q W t (hr n t)) d ≫ a = x n t := by
  let v : (levelMod (diagramComplex q W) d).basis → (levelMod T d).toDGModule.carrier :=
    fun c : DiagramGenerator q W => gluedValue q W hr x c.2.1
  have hmem : ∀ i, v i ∈
      (levelMod T d).toDGModule.deg ((levelMod (diagramComplex q W) d).degree i) :=
    fun ⟨n, c⟩ => (x n _).map_mem (DGModule.toLevel_mem (diagramComplexIncl_mem _ W n _))
  have hd : ∀ i, (levelMod T d).toDGModule.d (v i) =
      (levelMod (diagramComplex q W) d).extend _ v
        ((levelMod (diagramComplex q W) d).differential i) := by
    rintro ⟨n, c⟩
    let t : (Δ[n] : SSet.{u}) ⟶ L := SSet.yonedaEquiv.symm c.1.1
    let g := toLevel _ d (diagramElement (r n t) W (exists_topBasis q W hr c.1).choose)
    let φ := levelHom (diagramComplexMapOf q W t (hr n t)) d
    have hg : φ.toLinearMap g = ((levelMod (diagramComplex q W) d).gen ⟨n, c⟩).val := by
      show (levelHom (diagramComplexMapOf q W t (hr n t)) d).toLinearMap g = _
      rw [DGModule.levelHom_toLevel, diagramComplexMapOf_element,
        (exists_topBasis q W hr c.1).choose_spec.2, diagramElement_val]
      exact DGModule.toLevel_gen (M := diagramComplex q W) _
    refine ((x n t).map_d g).symm.trans ((extend_gluedValue_comp q W hr x hx t _).symm.trans ?_)
    refine congrArg _ ((φ.map_d g).trans ?_)
    rw [hg]
    exact (levelMod (diagramComplex q W) d).d_gen ⟨n, c⟩
  refine ⟨(levelMod (diagramComplex q W) d).lift v hmem hd, fun n t => ?_, fun a ha => ?_⟩
  · exact DGModule.hom_ext fun y => extend_gluedValue_comp q W hr x hx t y
  · refine SemifreeModule.hom_ext (M := levelMod (diagramComplex q W) d) fun i => ?_
    refine Eq.trans ?_ ((levelMod (diagramComplex q W) d).lift_gen v hmem hd i).symm
    obtain ⟨n, c⟩ := i
    show _ = gluedValue q W hr x c.1
    rw [gluedValue, ← ha, DGModule.comp_apply, DGModule.levelHom_toLevel,
      diagramComplexMapOf_element, (exists_topBasis q W hr c.1).choose_spec.2,
      diagramElement_val]
    exact (congrArg a.toLinearMap (DGModule.toLevel_gen (M := diagramComplex q W) _)).symm

end Glue

variable {K : SSet.{u}} (p : K ⟶ nerve 𝔄) (T)

/-- Maps into the lifted spaces of maps out of the complexes are glued on simplices. -/
theorem isSheafOnSimplicesOver_diagramMapsFunctor (V : SSet.{u + 1}) :
    SSet.IsSheafOnSimplicesOver
      ((diagramMapsFunctor p W T ⋙ SSet.uliftFunctor.{u + 1, u}) ⋙ coyoneda.obj (op V)) := by
  intro C f hf
  let fam (d : SimplexCategoryᵒᵖ) (w : V.obj d) (n : ℕ) (t : (Δ[n] : SSet.{u}) ⟶ C.left) :
      LevelHom (diagramComplex ((t ≫ C.hom) ≫ p) W) T d :=
    ((f n t).app d w).down
  have hq : ∀ (n : ℕ) (t : (Δ[n] : SSet.{u}) ⟶ C.left), t ≫ C.hom ≫ p = (t ≫ C.hom) ≫ p :=
    fun _ _ => (Category.assoc _ _ _).symm
  have hfam : ∀ d w (m n : ℕ) (θ : (Δ[m] : SSet.{u}) ⟶ Δ[n]) (t : Δ[n] ⟶ C.left)
      (e : θ ≫ (t ≫ C.hom) ≫ p = ((θ ≫ t) ≫ C.hom) ≫ p),
      levelHom (diagramComplexMapOf ((t ≫ C.hom) ≫ p) W θ e) d ≫ fam d w n t =
        fam d w m (θ ≫ t) := fun d w m n θ t e =>
    congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app (hf m n θ t) d) w)
  choose g hg hg' using fun d w =>
    existsUnique_levelHom (C.hom ≫ p) W hq (fam d w) (hfam d w)
  let G : V ⟶ SSet.uliftFunctor.{u + 1, u}.obj ((diagramMapsFunctor p W T).obj (op C)) :=
    { app := fun d => ↾fun (w : V.obj d) => (ULift.up.{u + 1} (g d w) :
        (SSet.uliftFunctor.{u + 1, u}.obj ((diagramMapsFunctor p W T).obj (op C))).obj d)
      naturality := fun d d' φ => by
        apply ConcreteCategory.hom_ext
        intro (w : V.obj d)
        apply ULift.ext
        refine (hg' d' (V.map φ w) (DGModule.pullbackMap φ (g d w)) fun n t => ?_).symm
        rw [DGModule.levelHom_comp_pullbackMap, hg]
        have e : fam d' (V.map φ w) n t =
            (((diagramMapsFunctor p W T).obj (op (Over.mk (t ≫ C.hom)))).map φ) (fam d w n t) :=
          congrArg ULift.down (NatTrans.naturality_apply (f n t) φ w)
        exact e.symm }
  refine ⟨G, fun n t => ?_, fun G' hG' => ?_⟩
  · apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro (w : V.obj d)
    apply ULift.ext
    exact hg d w n t
  · apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro (w : V.obj d)
    apply ULift.ext
    exact hg' d w _ fun n t =>
      congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app (hG' n t) d) w)

end DerivedGeometry
