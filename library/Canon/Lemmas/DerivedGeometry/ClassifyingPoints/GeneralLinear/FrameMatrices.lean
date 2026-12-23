import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.GeneralLinear.FrameDiscrete
import Canon.Lemmas.InfinityCat.CoherentVertices
import Canon.Lemmas.InfinityCat.InvertibleEdge

/-!
# Matrices of the edges between free families

An edge of single-module families between free families comes from a map of free modules, so it has
a map of algebras with a matrix in homology in degree zero; this respects composition in the
homotopy category.  An arrow between free families whose matrix is universal, up to an invertible
map of the target algebra, is a universal arrow for the section of free families.

## Main definitions and results

* `DerivedGeometry.MatrixAlgebra.Hom.IsUniversal.of_iso`: universality along an isomorphism.
* `DerivedGeometry.Frame.edgeMatrix`, `DerivedGeometry.Frame.edgeMatrix_comp`: the matrices.
* `DerivedGeometry.Frame.isUniversalArrow_of_edgeMatrix`: universal matrices give universal arrows.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory MonoidalCategory CartesianMonoidalCategory
  SSet InfinityCat
open SSet.Truncated.HomotopyCategory (homMk)

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {ι : Type u} [Fintype ι] [DecidableEq ι]

/-- A universal matrix stays universal along an invertible map of the target algebra. -/
theorem MatrixAlgebra.Hom.IsUniversal.of_iso {X Y Y' : MatrixAlgebra k ι} {g : X ⟶ Y}
    (hg : MatrixAlgebra.Hom.IsUniversal g) {g' : X ⟶ Y'} (ψ : Y.base ⟶ Y'.base) [IsIso ψ]
    (hb : g'.base = g.base ≫ ψ) (he : g'.entries = g.entries.map ψ.hom) :
    MatrixAlgebra.Hom.IsUniversal g' := by
  refine ⟨he ▸ hg.1.map ψ.hom.toRingHom.mapMatrix, fun B β N hN => ?_⟩
  obtain ⟨h, ⟨h₁, h₂⟩, huniq⟩ := hg.2 B β N hN
  refine ⟨inv ψ ≫ h, ⟨?_, ?_⟩, fun h' hh' => ?_⟩
  · rw [hb, Category.assoc, IsIso.hom_inv_id_assoc, h₁]
  · rw [he, Matrix.map_map, ← h₂]
    exact congrArg (fun f => g.entries.map f)
      (congrArg (fun f : Y.base ⟶ B => ⇑f.hom) (IsIso.hom_inv_id_assoc ψ h))
  rw [IsIso.eq_inv_comp]
  obtain ⟨h₁', h₂'⟩ := hh'
  refine huniq _ ⟨?_, ?_⟩
  · rw [← Category.assoc, ← hb, h₁']
  · rw [he, Matrix.map_map] at h₂'
    exact h₂'

namespace Frame

variable [Algebra ℚ k]

omit [Fintype ι] [DecidableEq ι] [Algebra ℚ k] in
/-- Families with one module are equal, simplex by simplex. -/
theorem eq_of_moduleValue_eq {d : SimplexCategoryᵒᵖ} {x y : (singleModuleFamilies k).obj d}
    (h : (moduleValue k).app d x = (moduleValue k).app d y) : x = y :=
  SSet.yonedaEquiv.symm.injective (hom_ext_moduleValue
    ((SSet.yonedaEquiv_symm_comp (n := d.unop) x (moduleValue k)).trans
      ((congrArg SSet.yonedaEquiv.symm h).trans
        (SSet.yonedaEquiv_symm_comp (n := d.unop) y (moduleValue k)).symm)))

/-- A map of an edge from the nerve has the source and the target of the edge. -/
theorem eq_of_ofNerve_edge {C : Type (u + 1)} [Category.{u} C] [SimplicialCategory C] {X Y R S : C}
    {f : X ⟶ Y} (h₁ : (SimplicialNerve C).δ 1 ((CoherentNerve.ofNerve C).app (op ⦋1⦌)
      (ComposableArrows.mk₁ f)) = CoherentNerve.vertexOf R)
    (h₀ : (SimplicialNerve C).δ 0 ((CoherentNerve.ofNerve C).app (op ⦋1⦌)
      (ComposableArrows.mk₁ f)) = CoherentNerve.vertexOf S) : X = R ∧ Y = S :=
  ⟨congrArg (fun F : (SimplicialNerve C) _⦋0⦌ => F.obj ⟨⟨0⟩⟩)
      ((SSet.δ_naturality_apply (CoherentNerve.ofNerve C) 1 _).trans h₁),
    congrArg (fun F : (SimplicialNerve C) _⦋0⦌ => F.obj ⟨⟨0⟩⟩)
      ((SSet.δ_naturality_apply (CoherentNerve.ofNerve C) 0 _).trans h₀)⟩

/-- A constant composite, read on simplices. -/
theorem app_eq_const_app {A B N : SSet.{u}} (f : A ⟶ B) (g : B ⟶ N) {p : N _⦋0⦌}
    (h : f ≫ g = SSet.const p) {d : SimplexCategoryᵒᵖ} (x : A.obj d) :
    g.app d (f.app d x) = (SSet.const p : B ⟶ N).app d (f.app d x) :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app (h.trans (SSet.comp_const f p).symm) d) x)

omit [Fintype ι] [DecidableEq ι] [Algebra ℚ k] in
/-- The modules of the families lie over the set with one element. -/
theorem moduleValue_toNFin :
    moduleValue k ≫ moduleFamilyToNFin k = SSet.const (NFin.pt.{u + 1} 1) := by
  have h := congrArg (· ≫ snd _ _) (comp_moduleValue_proj (𝟙 (singleModuleFamilies k)))
  simp only [Category.assoc, moduleFamilyProj, lift_snd, Category.id_comp] at h
  exact h

/-- An edge between free families is that of a map of free modules. -/
theorem exists_hom_of_edge {R S : (frameModules k ι).Obj}
    (e : SSet.Edge (freeVertex (k := k) R) (freeVertex S)) :
    ∃ f : R ⟶ S, (moduleValue k).app _ e.edge = (toFamily k ι).app _
      ((CoherentNerve.ofNerve _).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) := by
  have h₁ : (moduleFamily k).δ 1 ((moduleValue k).app _ e.edge) =
      (toFamily k ι).app _ (CoherentNerve.vertexOf R) :=
    (SSet.δ_naturality_apply _ 1 e.edge).symm.trans
      ((congrArg _ e.src_eq).trans (moduleValue_freeVertex R))
  have h₀ : (moduleFamily k).δ 0 ((moduleValue k).app _ e.edge) =
      (toFamily k ι).app _ (CoherentNerve.vertexOf S) :=
    (SSet.δ_naturality_apply _ 0 e.edge).symm.trans
      ((congrArg _ e.tgt_eq).trans (moduleValue_freeVertex S))
  obtain ⟨T, hT⟩ := exists_toFamily_eq (ι := ι) ((moduleValue k).app (op ⦋1⦌) e.edge)
    (fun l => by
      fin_cases l
      · exact ⟨_, h₁.symm.trans (congrArg (fun φ : ⦋0⦌ ⟶ ⦋1⦌ => (moduleFamily k).map φ.op _)
          (SimplexCategory.δ_one_eq_const))⟩
      · exact ⟨_, h₀.symm.trans (congrArg (fun φ : ⦋0⦌ ⟶ ⦋1⦌ => (moduleFamily k).map φ.op _)
          (SimplexCategory.δ_zero_eq_const))⟩)
    (app_eq_const_app _ _ moduleValue_toNFin e.edge)
  obtain ⟨X, Y, f, rfl⟩ := exists_ofNerve_eq T
  obtain ⟨rfl, rfl⟩ := eq_of_ofNerve_edge (f := f)
    (toFamily_injective _ ((SSet.δ_naturality_apply _ 1 _).trans ((congrArg _ hT).trans h₁)))
    (toFamily_injective _ ((SSet.δ_naturality_apply _ 0 _).trans ((congrArg _ hT).trans h₀)))
  exact ⟨f, hT.symm⟩

/-- The map of algebras with matrix of an edge between free families. -/
def edgeMatrix {R S : (frameModules k ι).Obj} (e : SSet.Edge (freeVertex (k := k) R) (freeVertex S)) :
    (zeroHomology k ι).obj R ⟶ (zeroHomology k ι).obj S :=
  (zeroHomology k ι).map (exists_hom_of_edge e).choose

/-- It is that of any map of free modules with the same edge. -/
theorem edgeMatrix_eq {R S : (frameModules k ι).Obj}
    (e : SSet.Edge (freeVertex (k := k) R) (freeVertex S)) (f : R ⟶ S)
    (h : (moduleValue k).app _ e.edge = (toFamily k ι).app _
      ((CoherentNerve.ofNerve _).app (op ⦋1⦌) (ComposableArrows.mk₁ f))) :
    edgeMatrix e = (zeroHomology k ι).map f := by
  refine mk₁_injective ((toMatrices_edge _).symm.trans (Eq.trans ?_ (toMatrices_edge f)))
  exact congrArg _ (toFamily_injective _ ((exists_hom_of_edge e).choose_spec.symm.trans h))

/-- **The matrices respect composition.** -/
theorem edgeMatrix_comp {R S T : (frameModules k ι).Obj}
    [Quasicategory (singleModuleFamilies k)]
    (e₁ : SSet.Edge (freeVertex (k := k) R) (freeVertex S))
    (e₂ : SSet.Edge (freeVertex (k := k) S) (freeVertex T))
    (e₃ : SSet.Edge (freeVertex (k := k) R) (freeVertex T))
    (h : homMk e₁.toTruncated ≫ homMk e₂.toTruncated = homMk e₃.toTruncated) :
    edgeMatrix e₁ ≫ edgeMatrix e₂ = edgeMatrix e₃ := by
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff e₁ e₂ e₃).2 h
  let τ := (moduleValue k).app (op ⦋2⦌) s.simplex
  have hv : ∀ (i : Fin 3) {e : (singleModuleFamilies k) _⦋1⦌},
      (singleModuleFamilies k).δ i s.simplex = e →
        (moduleFamily k).δ i τ = (moduleValue k).app _ e := fun i e he =>
    (SSet.δ_naturality_apply _ i _).symm.trans (congrArg _ he)
  obtain ⟨f₁, hf₁⟩ := exists_hom_of_edge e₁
  obtain ⟨f₂, hf₂⟩ := exists_hom_of_edge e₂
  obtain ⟨f₃, hf₃⟩ := exists_hom_of_edge e₃
  have c₂ := (hv 2 s.d₂).trans hf₁
  have c₀ := (hv 0 s.d₀).trans hf₂
  have c₁ := (hv 1 s.d₁).trans hf₃
  have hlast : ∀ (l : Fin 3) (i : Fin 3) (j : Fin 2),
      SimplexCategory.δ j ≫ SimplexCategory.δ i = SimplexCategory.const ⦋0⦌ ⦋2⦌ l →
      (∃ w, (moduleFamily k).δ i τ = (toFamily k ι).app (op ⦋1⦌) w) →
      ∃ v, (toFamily k ι).app (op ⦋0⦌) v =
        (moduleFamily k).map (SimplexCategory.const ⦋0⦌ ⦋2⦌ l).op τ := fun l i j hlij ⟨w, hw⟩ =>
    ⟨(SimplicialNerve (frameModules k ι).Obj).δ j w, (SSet.δ_naturality_apply _ j w).trans
      ((congrArg ((moduleFamily k).δ j) hw.symm).trans (by
        rw [← hlij, op_comp, Functor.map_comp_apply]; rfl))⟩
  obtain ⟨U, hU⟩ := exists_toFamily_eq (ι := ι) τ (fun l => by
      fin_cases l
      · exact hlast 0 2 1 (by ext i; fin_cases i; rfl) ⟨_, c₂⟩
      · exact hlast 1 2 0 (by ext i; fin_cases i; rfl) ⟨_, c₂⟩
      · exact hlast 2 0 0 (by ext i; fin_cases i; rfl) ⟨_, c₀⟩)
    (app_eq_const_app _ _ moduleValue_toNFin s.simplex)
  have hface : ∀ (i : Fin 3) {X Y : (frameModules k ι).Obj} (f : X ⟶ Y),
      (moduleFamily k).δ i τ = (toFamily k ι).app _
        ((CoherentNerve.ofNerve _).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) →
      (nerve (MatrixAlgebra k ι)).δ i ((toMatrices k ι).app _ U) =
        ComposableArrows.mk₁ ((zeroHomology k ι).map f) := fun i X Y f hf => by
    rw [← SSet.δ_naturality_apply]
    refine (congrArg ((toMatrices k ι).app (op ⦋1⦌)) (toFamily_injective _ ?_)).trans
      (toMatrices_edge f)
    exact (SSet.δ_naturality_apply _ i U).trans ((congrArg _ hU).trans hf)
  have d₂ := hface 2 f₁ c₂
  have d₀ := hface 0 f₂ c₀
  have d₁ := hface 1 f₃ c₁
  rw [edgeMatrix_eq e₁ f₁ hf₁, edgeMatrix_eq e₂ f₂ hf₂, edgeMatrix_eq e₃ f₃ hf₃]
  revert d₂ d₀ d₁
  generalize (toMatrices k ι).app _ U = C
  intro d₂ d₀ d₁
  obtain ⟨A, B, D, p, q, rfl⟩ := ComposableArrows.mk₂_surjective C
  rw [nerve.δ₂_mk₂_eq] at d₂
  rw [nerve.δ₀_mk₂_eq] at d₀
  rw [nerve.δ₁_mk₂_eq] at d₁
  obtain rfl : A = (zeroHomology k ι).obj R := congrArg (fun X => X.obj 0) d₂
  obtain rfl : B = (zeroHomology k ι).obj S := congrArg (fun X => X.obj 1) d₂
  obtain rfl : D = (zeroHomology k ι).obj T := congrArg (fun X => X.obj 1) d₁
  rw [← mk₁_injective d₂, ← mk₁_injective d₀, ← mk₁_injective d₁]

/-- The matrix of the identity. -/
theorem edgeMatrix_id (R : (frameModules k ι).Obj) :
    edgeMatrix (SSet.Edge.id (freeVertex (k := k) R)) = 𝟙 _ := by
  refine (edgeMatrix_eq _ (𝟙 R) ?_).trans ((zeroHomology k ι).map_id R)
  refine (SSet.σ_naturality_apply (moduleValue k) 0 _).trans ?_
  rw [moduleValue_freeVertex, ← SSet.σ_naturality_apply (toFamily k ι) 0]
  refine congrArg ((toFamily k ι).app _) ?_
  exact (SSet.σ_naturality_apply (CoherentNerve.ofNerve (frameModules k ι).Obj) 0
    (nerveEquiv.symm R)).symm.trans
      (congrArg _ (nerve.σ_zero_nerveEquiv_symm (C := (frameModules k ι).Obj) R))

/-- The matrix of an invertible edge has invertible base. -/
theorem isIso_base_edgeMatrix [Quasicategory (singleModuleFamilies k)]
    {R S : (frameModules k ι).Obj} {e : SSet.Edge (freeVertex (k := k) R) (freeVertex S)}
    (he : IsInvertibleEdge e) : IsIso (edgeMatrix e).base := by
  obtain ⟨I⟩ := he.nonempty_invStruct
  have h₁ := edgeMatrix_comp e I.inv (SSet.Edge.id _)
    (Truncated.HomotopyCategory.homMk_comp_homMk I.homInvId.toTruncated)
  have h₂ := edgeMatrix_comp I.inv e (SSet.Edge.id _)
    (Truncated.HomotopyCategory.homMk_comp_homMk I.invHomId.toTruncated)
  rw [edgeMatrix_id] at h₁ h₂
  exact ⟨(edgeMatrix I.inv).base, congrArg MatrixAlgebra.Hom.base h₁,
    congrArg MatrixAlgebra.Hom.base h₂⟩

/-- The edge of a map of algebras in the free families has the unit matrix. -/
theorem entries_edgeMatrix_free {R S : (frameModules k ι).Obj}
    (ε : SSet.Edge (CoherentNerve.vertexOf (C := (semifreeAlgebras k).Obj) R)
      (CoherentNerve.vertexOf (C := (semifreeAlgebras k).Obj) S)) :
    (edgeMatrix (ε.map (freeFamilies k ι))).entries = 1 := by
  obtain ⟨X, Y, a, ha⟩ := exists_ofNerve_eq ε.edge
  obtain ⟨rfl, rfl⟩ := eq_of_ofNerve_edge (f := a)
    ((congrArg _ ha).trans ε.src_eq) ((congrArg _ ha).trans ε.tgt_eq)
  rw [edgeMatrix_eq _ (freeMor (ι := ι) a)]
  · show classMatrix (homEquiv' _ _ (freeMor a)) = 1
    exact (congrArg (fun M => Matrix.map M _) (simplexMatrix_freeMor a)).trans
      (Matrix.map_one _ (map_zero _) (map_one _))
  · refine ((app_eq_of_comp_eq (freeFamilies_moduleValue (k := k) (ι := ι)) ε.edge).symm).trans ?_
    exact congrArg ((toFamily k ι).app _)
      ((congrArg ((CoherentNerve.mapOfEnriched (functor k ι)).app _) ha.symm).trans (functor_edge a))

/-- **A universal matrix between free families over resolutions gives a universal arrow.** -/
theorem isUniversalArrow_of_edgeMatrix {A C : CommAlgCat.{u} k}
    (e : SSet.Edge (freeVertex (k := k) (frameObj ι (resolvedObj k A)))
      (freeVertex (frameObj ι (resolvedObj k C))))
    (he : MatrixAlgebra.Hom.IsUniversal (edgeMatrix e)) :
    IsUniversalArrow (freeFamilies k ι) (d := dgVertex (resolvedObj k C)) e := by
  obtain ⟨f, hf⟩ := exists_hom_of_edge e
  exact isUniversalArrow_of_isUniversal f ((edgeMatrix_eq e f hf) ▸ he) e hf

end Frame

end DerivedGeometry

end
