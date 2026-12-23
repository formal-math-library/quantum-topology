import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.EdgePath
import Canon.FusionFieldTheory.Proofs.RotationSphere.PathMorphisms
import Canon.Lemmas.HigherCat.HoCatSegalSpace

/-!
# Morphisms of paths and of arrows at the vertices of the levels

In the homotopy category of a Segal space the vertices of the level `0` give objects, its edges
morphisms and the vertices of the level `1` morphisms between the objects at their ends. The
morphisms of arrows are natural along the edges of the level `1`, and every morphism is, up to
paths at its ends, that of an arrow.

## Main definitions

* `HigherFusion.Ribbon.objAt`, `pathAt`, `arrowAt`: the objects and morphisms.

## Main results

* `HigherFusion.Ribbon.arrowAt_natural`: naturality along edges.
* `HigherFusion.Ribbon.exists_pathAt_comp_eq`: the morphisms of arrows and paths are all.
-/

open CategoryTheory Simplicial Opposite HigherCat SSet HigherCat.NUpleSimplicialSpace

noncomputable section

namespace HigherFusion.Ribbon

variable {Y : NUpleSimplicialSpace.{0} (0 + 1)}

/-- The map from the zero index to the index of objects. -/
def fromZero : zeroIndex (0 + 1) ⟶ (consFunctor 0).obj (⦋0⦌, zeroIndex 0) :=
  fun i => Fin.cases (𝟙 _) (fun _ => 𝟙 _) i

/-- The map from the zero index is a retraction of that to it, at the levels. -/
theorem map_fromZero_comp_map_toZero (Y : NUpleSimplicialSpace.{0} (0 + 1)) :
    Y.map fromZero.op ≫ Y.map (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))).op = 𝟙 _ := by
  rw [← Y.map_comp, ← op_comp]
  exact (congrArg (fun u => Y.map (Quiver.Hom.op u)) (funext (Fin.cases
    (Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _)
    fun j => j.elim0) :
      toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0)) ≫ fromZero = 𝟙 _)).trans (Y.map_id _)

/-- The objects are the vertices of the level `0`. -/
theorem objZero_bijective (Y : NUpleSimplicialSpace.{0} (0 + 1)) :
    Function.Bijective Y.objZero := by
  let g := fromZero
  let t := toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))
  have h₁ : Y.map g.op ≫ Y.map t.op = 𝟙 _ := map_fromZero_comp_map_toZero Y
  have h₂ : Y.map t.op ≫ Y.map g.op = 𝟙 _ := by
    rw [← Y.map_comp, ← op_comp]
    exact (congrArg (fun u => Y.map (Quiver.Hom.op u)) (funext
      fun _ => Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _ : g ≫ t = 𝟙 _)).trans (Y.map_id _)
  refine ⟨fun a b h => ?_, fun v => ⟨(Y.map g.op).app (op ⦋0⦌) v, ?_⟩⟩
  · exact (congrArg (fun φ => φ.app (op ⦋0⦌) a) h₂).symm.trans
      ((congrArg ((Y.map g.op).app (op ⦋0⦌)) h).trans (congrArg (fun φ => φ.app (op ⦋0⦌) b) h₂))
  · exact congrArg (fun φ => φ.app (op ⦋0⦌) v) h₁

/-- The object at a vertex of the level `0`. -/
def objAt (v : (Y.zeroSlice _⦋0⦌) _⦋0⦌) : Y.Obj :=
  (Equiv.ofBijective _ (objZero_bijective Y)).symm v

/-- The vertex of the object at a vertex is the vertex. -/
theorem objZero_objAt (v : (Y.zeroSlice _⦋0⦌) _⦋0⦌) : Y.objZero (objAt v) = v :=
  Equiv.ofBijective_apply_symm_apply _ _ v

/-- The object at the vertex of an object is the object. -/
theorem objAt_objZero (c : Y.Obj) : objAt (Y.objZero c) = c :=
  (Equiv.ofBijective _ (objZero_bijective Y)).symm_apply_apply c

/-- The start of the path of an edge of objects. -/
theorem edgePath_zero_objAt {v w : (Y.zeroSlice _⦋0⦌) _⦋0⦌} (g : Edge v w) :
    intervalVertex 0 ≫ SSet.yonedaEquiv.symm g.edge = SSet.const (Y.objZero (objAt v)) := by
  rw [objZero_objAt, intervalVertex, ← stdSimplex.δ_one_eq_const]
  apply SSet.yonedaEquiv.injective
  rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const, g.src_eq]

/-- The end of the path of an edge of objects. -/
theorem edgePath_one_objAt {v w : (Y.zeroSlice _⦋0⦌) _⦋0⦌} (g : Edge v w) :
    intervalVertex 1 ≫ SSet.yonedaEquiv.symm g.edge = SSet.const (Y.objZero (objAt w)) := by
  rw [objZero_objAt, intervalVertex, ← stdSimplex.δ_zero_eq_const]
  apply SSet.yonedaEquiv.injective
  rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const, g.tgt_eq]

/-- The morphism at an edge of the level `0`. -/
def pathAt {v w : (Y.zeroSlice _⦋0⦌) _⦋0⦌} (g : Edge v w) :
    hoCat.mk (objAt v) ⟶ hoCat.mk (objAt w) :=
  hoCat.homOfPath (SSet.yonedaEquiv.symm g.edge) (edgePath_zero_objAt g) (edgePath_one_objAt g)

/-- The morphism at a vertex of the level `1`. -/
def arrowAt {v w : (Y.zeroSlice _⦋0⦌) _⦋0⦌} (a : (Y.zeroSlice _⦋1⦌) _⦋0⦌)
    (hs : edgeSource Y.zeroSlice a = v) (ht : edgeTarget Y.zeroSlice a = w) :
    hoCat.mk (objAt v) ⟶ hoCat.mk (objAt w) :=
  hoCat.homOfEdge a (hs.trans (objZero_objAt v).symm) (ht.trans (objZero_objAt w).symm)

/-- A degenerate edge gives an identity. -/
theorem pathAt_id (v : (Y.zeroSlice _⦋0⦌) _⦋0⦌) : pathAt (Edge.id v) = 𝟙 _ := by
  have key : ∀ q (_ : q = SSet.const (Y.objZero (objAt v))) h₀ h₁,
      hoCat.homOfPath q h₀ h₁ = 𝟙 (hoCat.mk (objAt v)) := by
    intro q hq h₀ h₁
    subst hq
    exact FusionFieldTheory.RotationSphere.homOfPath_const_eq h₀ h₁
  refine key _ ?_ _ _
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, objZero_objAt]
  exact (Edge.id_edge v).trans
    (congrArg (fun f => (Y.zeroSlice _⦋0⦌).map (Quiver.Hom.op f) v)
      (Subsingleton.elim (α := ⦋1⦌ ⟶ ⦋0⦌) _ _))

/-- The morphisms at the edges of a triangle compose. -/
theorem pathAt_comp {u v w : (Y.zeroSlice _⦋0⦌) _⦋0⦌} {e : Edge u v} {e' : Edge v w}
    {e'' : Edge u w} (h : Edge.CompStruct e e' e'') : pathAt e ≫ pathAt e' = pathAt e'' := by
  refine FusionFieldTheory.RotationSphere.homOfPath_triangle (SSet.yonedaEquiv.symm h.simplex)
    ?_ ?_ ?_ _ _ _ _ _ _
  all_goals
    apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exacts [h.d₂, h.d₀, h.d₁]

/-- Over a Kan complex of objects the morphism at an edge is an isomorphism. -/
def pathAtIso [SSet.KanComplex (Y.zeroSlice _⦋0⦌)] {v w : (Y.zeroSlice _⦋0⦌) _⦋0⦌}
    (g : Edge v w) : hoCat.mk (objAt v) ≅ hoCat.mk (objAt w) :=
  @asIso _ _ _ _ (pathAt g) (FusionFieldTheory.RotationSphere.isIso_homOfPath_of_kan _ _ _)

/-- Over a Kan complex of objects a composite of morphisms at edges is one. -/
theorem exists_pathAt_eq_comp [SSet.KanComplex (Y.zeroSlice _⦋0⦌)]
    {u v w : (Y.zeroSlice _⦋0⦌) _⦋0⦌} (e : Edge u v) (e' : Edge v w) :
    ∃ e'' : Edge u w, pathAt e ≫ pathAt e' = pathAt e'' := by
  let K := Y.zeroSlice _⦋0⦌
  let f : ∀ (j : Fin 3) (_ : j ≠ 1), Δ[1] ⟶ K := fun j _ =>
    if j = 0 then SSet.yonedaEquiv.symm e'.edge else SSet.yonedaEquiv.symm e.edge
  have hf : SSet.horn.IsCompatible f := by
    rw [SSet.horn.isCompatible_iff]
    intro j k hj hk hjk
    fin_cases j <;> fin_cases k <;> simp at hj hk hjk
    apply SSet.yonedaEquiv.injective
    simp [f, stdSimplex.yonedaEquiv_δ_comp]
  obtain ⟨φ, hφ⟩ := hf.exists_lift_of_kanComplex
  let σ := SSet.yonedaEquiv φ
  have h₀ : K.δ 0 σ = e'.edge := by
    rw [← stdSimplex.yonedaEquiv_δ_comp]
    exact (congrArg SSet.yonedaEquiv (hφ 0 (by decide))).trans (Equiv.apply_symm_apply _ _)
  have h₂ : K.δ 2 σ = e.edge := by
    rw [← stdSimplex.yonedaEquiv_δ_comp]
    exact (congrArg SSet.yonedaEquiv (hφ 2 (by decide))).trans (Equiv.apply_symm_apply _ _)
  refine ⟨Edge.mk (K.δ 1 σ) ?_ ?_, pathAt_comp (Edge.CompStruct.mk σ h₂ h₀ rfl)⟩
  · exact (δ_comp_δ_self_apply (i := 1) σ).trans ((congrArg (K.δ 1) h₂).trans e.src_eq)
  · exact (δ_comp_δ_self_apply (i := 0) σ).symm.trans ((congrArg (K.δ 0) h₀).trans e'.tgt_eq)

/-- The morphisms at vertices of the level `1` are natural along its edges. -/
theorem arrowAt_natural {a a' : (Y.zeroSlice _⦋1⦌) _⦋0⦌} (ε : Edge a a')
    {v w v' w' : (Y.zeroSlice _⦋0⦌) _⦋0⦌} (hs : edgeSource Y.zeroSlice a = v)
    (ht : edgeTarget Y.zeroSlice a = w) (hs' : edgeSource Y.zeroSlice a' = v')
    (ht' : edgeTarget Y.zeroSlice a' = w') (ev : Edge v v') (ew : Edge w w')
    (hv : ev.edge = (Y.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op ⦋1⦌) ε.edge)
    (hw : ew.edge = (Y.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op ⦋1⦌) ε.edge) :
    arrowAt a hs ht ≫ pathAt ew = pathAt ev ≫ arrowAt a' hs' ht' := by
  let g := fromZero
  let t := toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))
  have h₁ : Y.map g.op ≫ Y.map t.op = 𝟙 _ := map_fromZero_comp_map_toZero Y
  let γ : Δ[1] ⟶ Y.zeroSlice _⦋1⦌ := SSet.yonedaEquiv.symm ε.edge
  have hr : ∀ {r r' : (Y.zeroSlice _⦋0⦌) _⦋0⦌} (f : Edge r r'),
      SSet.yonedaEquiv.symm f.edge = (SSet.yonedaEquiv.symm f.edge ≫ Y.map g.op) ≫ Y.map t.op :=
    fun f => ((Category.assoc _ _ _).trans
      ((congrArg (SSet.yonedaEquiv.symm f.edge ≫ ·) h₁).trans (Category.comp_id _))).symm
  have hr₀ : ∀ {r r' : (Y.zeroSlice _⦋0⦌) _⦋0⦌} (f : Edge r r'),
      intervalVertex 0 ≫ SSet.yonedaEquiv.symm f.edge ≫ Y.map g.op = SSet.const (objAt r) :=
    fun {r r'} f => (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ Y.map g.op) (edgePath_zero_objAt f)).trans ((SSet.const_comp _ _).trans
        (congrArg SSet.const ((objZero_bijective Y).1
          (congrArg (fun φ => φ.app (op ⦋0⦌) (Y.objZero (objAt r))) h₁)))))
  have hr₁ : ∀ {r r' : (Y.zeroSlice _⦋0⦌) _⦋0⦌} (f : Edge r r'),
      intervalVertex 1 ≫ SSet.yonedaEquiv.symm f.edge ≫ Y.map g.op = SSet.const (objAt r') :=
    fun {r r'} f => (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ Y.map g.op) (edgePath_one_objAt f)).trans ((SSet.const_comp _ _).trans
        (congrArg SSet.const ((objZero_bijective Y).1
          (congrArg (fun φ => φ.app (op ⦋0⦌) (Y.objZero (objAt r'))) h₁)))))
  have k := FusionFieldTheory.homOfEdge_comp_pathHom (X := Y) (x := objAt v) (y := objAt w)
    (x' := objAt v') (y' := objAt w') γ
    (by
      rw [intervalVertex, ← stdSimplex.δ_one_eq_const]
      apply SSet.yonedaEquiv.injective
      rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
      exact ε.src_eq)
    (by
      rw [intervalVertex, ← stdSimplex.δ_zero_eq_const]
      apply SSet.yonedaEquiv.injective
      rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
      exact ε.tgt_eq)
    _ _ (hr₀ ev) (hr₁ ev) (hr₀ ew) (hr₁ ew)
    (((SSet.yonedaEquiv_symm_comp _ _).trans (congrArg SSet.yonedaEquiv.symm hv.symm)).trans
      (hr ev))
    (((SSet.yonedaEquiv_symm_comp _ _).trans (congrArg SSet.yonedaEquiv.symm hw.symm)).trans
      (hr ew))
    (hs.trans (objZero_objAt v).symm) (ht.trans (objZero_objAt w).symm)
    (hs'.trans (objZero_objAt v').symm) (ht'.trans (objZero_objAt w').symm)
  have key : ∀ {r r' : (Y.zeroSlice _⦋0⦌) _⦋0⦌} (f : Edge r r'),
      FusionFieldTheory.pathHom (SSet.yonedaEquiv.symm f.edge ≫ Y.map g.op) (hr₀ f) (hr₁ f) =
        pathAt f := fun {r r'} f => by
    have e : ∀ q (_ : q = SSet.yonedaEquiv.symm f.edge) h₀ h₁,
        hoCat.homOfPath (x := objAt r) (y := objAt r') q h₀ h₁ = pathAt f := by
      intro q hq h₀ h₁
      subst hq
      rfl
    exact e ((SSet.yonedaEquiv.symm f.edge ≫ Y.map g.op) ≫ Y.map t.op) (hr f).symm
      ((congrArg (intervalVertex 0 ≫ ·) (hr f).symm).trans (edgePath_zero_objAt f))
      ((congrArg (intervalVertex 1 ≫ ·) (hr f).symm).trans (edgePath_one_objAt f))
  rw [key ev, key ew] at k
  exact k

/-- An arrow with paths at both ends, after the path at its source, is the arrow with the path
at its target. -/
theorem homOfPath_comp_homMk_pathPoint {x y x' y' : Y.Obj} (b : (Y.zeroSlice _⦋1⦌) _⦋0⦌)
    (hs : edgeSource Y.zeroSlice b = Y.objZero x) (ht : edgeTarget Y.zeroSlice b = Y.objZero y)
    (p q : Δ[1] ⟶ Y.zeroSlice _⦋0⦌) (hp₀ : intervalVertex 0 ≫ p = SSet.const (Y.objZero x))
    (hp₁ : intervalVertex 1 ≫ p = SSet.const (Y.objZero x'))
    (hq₀ : intervalVertex 0 ≫ q = SSet.const (Y.objZero y))
    (hq₁ : intervalVertex 1 ≫ q = SSet.const (Y.objZero y')) :
    hoCat.homOfPath p hp₀ hp₁ ≫ hoCat.homMk (x := x') (y := y')
      (SSet.yonedaEquiv (mapSpace.pathPoint Y.zeroSlice
        (x := Y.objZero x') (y := Y.objZero y') b p q
        (hp₀.trans (congrArg SSet.const hs.symm)) hp₁
        (hq₀.trans (congrArg SSet.const ht.symm)) hq₁)) =
      hoCat.homMk (x := x) (y := y')
        (SSet.yonedaEquiv (mapSpace.pathPoint Y.zeroSlice (x := Y.objZero x) (y := Y.objZero y') b
        (SSet.const (Y.objZero x)) q
        ((SSet.comp_const _ _).trans (congrArg SSet.const hs.symm)) (SSet.comp_const _ _)
        (hq₀.trans (congrArg SSet.const ht.symm)) hq₁)) := by
  have hv : ∀ (i : Fin 2) (j : Fin 3),
      triangleVertex Y.zeroSlice ((Y.zeroSlice.σ i).app (op ⦋0⦌) b) j =
        (Y.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ (i.predAbove j)).op).app (op ⦋0⦌) b :=
    FusionFieldTheory.triangleVertex_σ b
  have k := hoCat.homMk_comp (FusionFieldTheory.pathWitness (X := Y) (a := x) (b := x') (c := y')
    ((Y.zeroSlice.σ 0).app (op ⦋0⦌) b) (SSet.const (Y.objZero x)) p q
    ((SSet.comp_const _ _).trans (congrArg SSet.const ((hv 0 0).trans hs).symm))
    (SSet.comp_const _ _)
    (hp₀.trans (congrArg SSet.const ((hv 0 1).trans hs).symm)) hp₁
    (hq₀.trans (congrArg SSet.const ((hv 0 2).trans ht).symm)) hq₁)
  rw [FusionFieldTheory.compFirst_pathWitness, FusionFieldTheory.compSecond_pathWitness,
    FusionFieldTheory.compComposite_pathWitness] at k
  refine (congrArg₂ (· ≫ ·) ?_ ?_).trans (k.trans ?_)
  · exact congrArg hoCat.homMk (congrArg SSet.yonedaEquiv (mapSpace.pathPoint_congr Y.zeroSlice
      ((congrArg ((Y.zeroSlice.σ 0).app (op ⦋0⦌)) hs.symm).trans
        (FusionFieldTheory.δ_σ_eq_σ b).2.symm) _ _ _ _ _ _ _ _))
  · exact congrArg hoCat.homMk (congrArg SSet.yonedaEquiv (mapSpace.pathPoint_congr Y.zeroSlice
      (FusionFieldTheory.δ_σ_eq_self b 0 0 (Or.inl rfl)).symm _ _ _ _ _ _ _ _))
  · exact congrArg hoCat.homMk (congrArg SSet.yonedaEquiv (mapSpace.pathPoint_congr Y.zeroSlice
      (FusionFieldTheory.δ_σ_eq_self b 0 1 (Or.inr rfl)) _ _ _ _ _ _ _ _))

/-- An arrow followed by a path is the arrow with the path at its target. -/
theorem homOfEdge_comp_homOfPath {x y y' : Y.Obj} (b : (Y.zeroSlice _⦋1⦌) _⦋0⦌)
    (hs : edgeSource Y.zeroSlice b = Y.objZero x) (ht : edgeTarget Y.zeroSlice b = Y.objZero y)
    (q : Δ[1] ⟶ Y.zeroSlice _⦋0⦌) (hq₀ : intervalVertex 0 ≫ q = SSet.const (Y.objZero y))
    (hq₁ : intervalVertex 1 ≫ q = SSet.const (Y.objZero y')) :
    hoCat.homOfEdge b hs ht ≫ hoCat.homOfPath q hq₀ hq₁ =
      hoCat.homMk (x := x) (y := y')
        (SSet.yonedaEquiv (mapSpace.pathPoint Y.zeroSlice (x := Y.objZero x) (y := Y.objZero y') b
        (SSet.const (Y.objZero x)) q
        ((SSet.comp_const _ _).trans (congrArg SSet.const hs.symm)) (SSet.comp_const _ _)
        (hq₀.trans (congrArg SSet.const ht.symm)) hq₁)) := by
  have hv : ∀ (i : Fin 2) (j : Fin 3),
      triangleVertex Y.zeroSlice ((Y.zeroSlice.σ i).app (op ⦋0⦌) b) j =
        (Y.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ (i.predAbove j)).op).app (op ⦋0⦌) b :=
    FusionFieldTheory.triangleVertex_σ b
  have k := hoCat.homMk_comp (FusionFieldTheory.pathWitness (X := Y) (a := x) (b := y) (c := y')
    ((Y.zeroSlice.σ 1).app (op ⦋0⦌) b) (SSet.const (Y.objZero x)) (SSet.const (Y.objZero y)) q
    ((SSet.comp_const _ _).trans (congrArg SSet.const ((hv 1 0).trans hs).symm))
    (SSet.comp_const _ _)
    ((SSet.comp_const _ _).trans (congrArg SSet.const ((hv 1 1).trans ht).symm))
    (SSet.comp_const _ _)
    (hq₀.trans (congrArg SSet.const ((hv 1 2).trans ht).symm)) hq₁)
  rw [FusionFieldTheory.compFirst_pathWitness, FusionFieldTheory.compSecond_pathWitness,
    FusionFieldTheory.compComposite_pathWitness] at k
  refine (congrArg₂ (· ≫ ·) ?_ ?_).trans (k.trans ?_)
  · exact congrArg hoCat.homMk ((mapSpace.yonedaEquiv_pathPoint_const
      Y.zeroSlice b hs ht).symm.trans
      (congrArg SSet.yonedaEquiv (mapSpace.pathPoint_congr Y.zeroSlice
        (FusionFieldTheory.δ_σ_eq_self b 1 2 (Or.inr rfl)).symm _ _ _ _ _ _ _ _)))
  · exact congrArg hoCat.homMk (congrArg SSet.yonedaEquiv (mapSpace.pathPoint_congr Y.zeroSlice
      ((congrArg ((Y.zeroSlice.σ 0).app (op ⦋0⦌)) ht.symm).trans
        (FusionFieldTheory.δ_σ_eq_σ b).1.symm) _ _ _ _ _ _ _ _))
  · exact congrArg hoCat.homMk (congrArg SSet.yonedaEquiv (mapSpace.pathPoint_congr Y.zeroSlice
      (FusionFieldTheory.δ_σ_eq_self b 1 1 (Or.inl rfl)) _ _ _ _ _ _ _ _))

/-- Every morphism between objects at vertices is, after a path at its source, an arrow followed
by a path. -/
theorem exists_pathAt_comp_eq (hY : IsSegalSpace Y.zeroSlice)
    {v w : (Y.zeroSlice _⦋0⦌) _⦋0⦌} (u : hoCat.mk (objAt v) ⟶ hoCat.mk (objAt w)) :
    ∃ (b : (Y.zeroSlice _⦋1⦌) _⦋0⦌) (p : Edge (edgeSource Y.zeroSlice b) v)
      (q : Edge (edgeTarget Y.zeroSlice b) w),
      pathAt p ≫ u = arrowAt b rfl rfl ≫ pathAt q := by
  obtain ⟨a, rfl⟩ := hoCat.exists_homMk_eq hY u
  obtain ⟨b, p, q, hp₀, hp₁, hq₀, hq₁, h⟩ :=
    mapSpace.exists_eq_pathPoint Y.zeroSlice (SSet.yonedaEquiv.symm a)
  obtain rfl : a = SSet.yonedaEquiv
      (mapSpace.pathPoint Y.zeroSlice b p q hp₀ hp₁ hq₀ hq₁) := by
    exact (Equiv.apply_symm_apply _ a).symm.trans (congrArg SSet.yonedaEquiv h)
  let mk : ∀ {x y : (Y.zeroSlice _⦋0⦌) _⦋0⦌} (r : Δ[1] ⟶ Y.zeroSlice _⦋0⦌),
      intervalVertex 0 ≫ r = SSet.const x → intervalVertex 1 ≫ r = SSet.const y → Edge x y :=
    fun r h₀ h₁ => Edge.mk (SSet.yonedaEquiv r)
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const, ← intervalVertex, h₀,
        SSet.yonedaEquiv_const])
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const, ← intervalVertex, h₁,
        SSet.yonedaEquiv_const])
  refine ⟨b, mk p hp₀ (hp₁.trans (congrArg SSet.const (objZero_objAt v))),
    mk q hq₀ (hq₁.trans (congrArg SSet.const (objZero_objAt w))), ?_⟩
  unfold pathAt arrowAt
  simp only [mk, Edge.mk_edge, Equiv.symm_apply_apply]
  exact (homOfPath_comp_homMk_pathPoint b (objZero_objAt _).symm (objZero_objAt _).symm p q
    _ hp₁ (hq₀.trans (congrArg SSet.const (objZero_objAt _).symm)) hq₁).trans
    (homOfEdge_comp_homOfPath b (objZero_objAt _).symm (objZero_objAt _).symm q _ hq₁).symm

end HigherFusion.Ribbon
