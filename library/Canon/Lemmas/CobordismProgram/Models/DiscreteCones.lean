import Canon.AlgebraicTopology.Quasicategory.Limit
import Canon.Lemmas.SSet.CoconeSpaceNerve
import Canon.Lemmas.SSet.FunctorComplexVertex

/-!
# Maps into the cones over a discrete diagram

A map into the complex of cones over a discrete diagram is a map to the underlying simplicial set
with one cylinder for each value.

## Main results

* `CobordismGeneral.Localisation.exists_lift_coneSpace_discrete`: maps into the complex of cones.
* `CobordismGeneral.Localisation.coneSpace_discrete_hom_ext`: their equality.
* `CobordismGeneral.Localisation.exists_cone`: a cone with given edges.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
  Opposite SSet

noncomputable section

namespace CobordismGeneral.Localisation

variable {X Y K T T' : SSet.{u}} {ι : Type u}

/-- The sum of a point for each index. -/
abbrev points (ι : Type u) : SSet.{u} :=
  ∐ fun _ : ι => (Δ[0] : SSet.{u})

/-- The vertex of a sum of points at an index. -/
abbrev point (i : ι) : (points ι) _⦋0⦌ :=
  (Sigma.ι (fun _ : ι => (Δ[0] : SSet.{u})) i).app _ (stdSimplex.obj₀Equiv.symm 0)

/-- A map followed by evaluation at a vertex is the uncurried map at that vertex. -/
theorem comp_evalAt (f : T ⟶ (ihom K).obj Y) (k : K _⦋0⦌) :
    f ≫ evalAt Y k = lift (SSet.const k) (𝟙 T) ≫ uncurry f := by
  rw [evalAt, uncurry_eq, ← Category.assoc, ← Category.assoc]
  congr 1

/-- Evaluation at a vertex is natural. -/
theorem map_comp_evalAt {Y' : SSet.{u}} (f : Y ⟶ Y') (k : K _⦋0⦌) :
    (ihom K).map f ≫ evalAt Y' k = evalAt Y k ≫ f := by
  rw [comp_evalAt, uncurry_eq, ihom.ev_naturality, evalAt, Category.assoc]

/-- The inclusion of a point at an index names the vertex. -/
theorem ι_eq_const_point (i : ι) :
    Sigma.ι (fun _ : ι => (Δ[0] : SSet.{u})) i = SSet.const (point i) := by
  apply yonedaEquiv.injective
  rw [yonedaEquiv_const]
  refine congrArg ((Sigma.ι (fun _ : ι => (Δ[0] : SSet.{u})) i).app (op ⦋0⦌)) ?_
  exact stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)

/-- The map into the complex of maps from a sum of points with given components. -/
def sumMap (L : ι → (T ⟶ Y)) : T ⟶ (ihom (points ι)).obj Y :=
  curry ((β_ _ T).hom ≫ uncurry (Sigma.desc fun i => curry (fst T Δ[0] ≫ L i)))

/-- The components of the map with given components. -/
theorem sumMap_evalAt (L : ι → (T ⟶ Y)) (i : ι) : sumMap L ≫ evalAt Y (point i) = L i := by
  rw [comp_evalAt, sumMap, uncurry_curry, ← Category.assoc]
  have h : lift (SSet.const (point i)) (𝟙 T) ≫ (β_ (points ι) T).hom =
      lift (𝟙 T) (stdSimplex.isTerminalObj₀.from T) ≫
        T ◁ Sigma.ι (fun _ : ι => (Δ[0] : SSet.{u})) i := by
    rw [ι_eq_const_point]
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp [SSet.comp_const]
  rw [h, Category.assoc, ← uncurry_natural_left, Sigma.ι_desc, uncurry_curry, ← Category.assoc,
    lift_fst, Category.id_comp]

/-- Maps into the complex of maps from a sum of points are equal when their components are. -/
theorem points_hom_ext {f g : T ⟶ (ihom (points ι)).obj Y}
    (h : ∀ i, f ≫ evalAt Y (point i) = g ≫ evalAt Y (point i)) : f = g := by
  have e : ∀ (f : T ⟶ (ihom (points ι)).obj Y) (i : ι),
      T ◁ Sigma.ι (fun _ : ι => (Δ[0] : SSet.{u})) i ≫ (β_ T (points ι)).hom ≫ uncurry f =
        fst T Δ[0] ≫ f ≫ evalAt Y (point i) := by
    intro f i
    rw [comp_evalAt, ι_eq_const_point, ← Category.assoc, ← Category.assoc]
    congr 1
  apply uncurry_injective
  rw [← cancel_epi (β_ T (points ι)).hom]
  apply curry_injective
  refine Sigma.hom_ext _ _ fun i => uncurry_injective ?_
  rw [uncurry_natural_left, uncurry_curry, uncurry_natural_left, uncurry_curry, e, e, h]

/-- A map to the paths followed by evaluation at an end is that end of the uncurried map. -/
theorem comp_evVertex (f : T ⟶ (ihom Δ[1]).obj X) (i : Fin 2) :
    f ≫ X.evVertex i =
      (lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 T) ≫ uncurry f) ≫
        X.toEHomStdSimplexZero := by
  obtain ⟨h, rfl⟩ : ∃ h : Δ[1] ⊗ T ⟶ X, curry h = f := ⟨uncurry f, curry_uncurry f⟩
  rw [uncurry_curry, SSet.comp_toEHomStdSimplexZero]
  refine (SSet.curry_comp_eHomWhiskerRight _ h).trans (congrArg curry ?_)
  rw [← Category.assoc]
  congr 1

/-- The map to the complex of maps from the point is injective on maps. -/
theorem toEHomStdSimplexZero_cancel {f g : T ⟶ X}
    (h : f ≫ X.toEHomStdSimplexZero = g ≫ X.toEHomStdSimplexZero) : f = g := by
  rw [SSet.comp_toEHomStdSimplexZero, SSet.comp_toEHomStdSimplexZero] at h
  have h' := congrArg (fun t => lift (stdSimplex.isTerminalObj₀.from T) (𝟙 T) ≫ t)
    (curry_injective h)
  simpa using h'

/-- The cylinder at a vertex of a map into the complex of cones. -/
def coneLeg {p : K ⟶ X} (φ : T ⟶ coneSpace p) (k : K _⦋0⦌) : Δ[1] ⊗ T ⟶ X :=
  uncurry (φ ≫ pullback.fst _ _ ≫ evalAt ((ihom Δ[1]).obj X) k)

/-- The cylinder of a composite. -/
theorem coneLeg_comp {p : K ⟶ X} (j : T' ⟶ T) (φ : T ⟶ coneSpace p) (k : K _⦋0⦌) :
    coneLeg (j ≫ φ) k = Δ[1] ◁ j ≫ coneLeg φ k := by
  rw [coneLeg, Category.assoc, uncurry_natural_left, coneLeg]

/-- The constant diagram followed by evaluation at a vertex. -/
theorem curry_snd_comp_evalAt (t : T ⟶ Y) (k : K _⦋0⦌) :
    curry (snd K T ≫ t) ≫ evalAt Y k = t := by
  rw [comp_evalAt, uncurry_curry, ← Category.assoc, lift_snd, Category.id_comp]

/-- The cylinders of a map into cones start at the apex. -/
theorem coneLeg_zero {p : K ⟶ X} (φ : T ⟶ coneSpace p) (k : K _⦋0⦌) :
    lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 T) ≫ coneLeg φ k =
      φ ≫ pullback.snd _ _ := by
  have h := congrArg (· ≫ fst _ _) (φ ≫= pullback.condition
    (f := lift ((ihom K).map (X.evVertex 0)) ((ihom K).map (X.evVertex 1)))
    (g := lift (curry (snd K X ≫ X.toEHomStdSimplexZero))
      (SSet.const (diagramVertex (p ≫ X.toEHomStdSimplexZero)))))
  simp only [Category.assoc, lift_fst] at h
  apply toEHomStdSimplexZero_cancel
  calc _ = (φ ≫ pullback.fst _ _ ≫ evalAt ((ihom Δ[1]).obj X) k) ≫ X.evVertex 0 :=
        (comp_evVertex _ 0).symm
    _ = φ ≫ pullback.fst _ _ ≫ (ihom K).map (X.evVertex 0) ≫ evalAt _ k := by
        refine (Category.assoc _ _ _).trans (congrArg (φ ≫ ·) ((Category.assoc _ _ _).trans ?_))
        exact congrArg (pullback.fst _ _ ≫ ·) (map_comp_evalAt (X.evVertex 0) k).symm
    _ = (φ ≫ pullback.snd _ _) ≫ curry (snd K X ≫ X.toEHomStdSimplexZero) ≫ evalAt _ k := by
        have h' := congrArg (· ≫ evalAt _ k) h
        simp only [Category.assoc] at h'
        exact h'.trans (Category.assoc _ _ _).symm
    _ = _ := congrArg ((φ ≫ pullback.snd _ _) ≫ ·) (curry_snd_comp_evalAt _ k)

/-- The cylinders of a map into cones end at the diagram. -/
theorem coneLeg_one {p : K ⟶ X} (φ : T ⟶ coneSpace p) (k : K _⦋0⦌) :
    lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 T) ≫ coneLeg φ k =
      SSet.const (p.app _ k) := by
  have h := congrArg (· ≫ snd _ _) (φ ≫= pullback.condition
    (f := lift ((ihom K).map (X.evVertex 0)) ((ihom K).map (X.evVertex 1)))
    (g := lift (curry (snd K X ≫ X.toEHomStdSimplexZero))
      (SSet.const (diagramVertex (p ≫ X.toEHomStdSimplexZero)))))
  simp only [Category.assoc, lift_snd] at h
  apply toEHomStdSimplexZero_cancel
  calc _ = (φ ≫ pullback.fst _ _ ≫ evalAt ((ihom Δ[1]).obj X) k) ≫ X.evVertex 1 :=
        (comp_evVertex _ 1).symm
    _ = φ ≫ pullback.fst _ _ ≫ (ihom K).map (X.evVertex 1) ≫ evalAt _ k := by
        refine (Category.assoc _ _ _).trans (congrArg (φ ≫ ·) ((Category.assoc _ _ _).trans ?_))
        exact congrArg (pullback.fst _ _ ≫ ·) (map_comp_evalAt (X.evVertex 1) k).symm
    _ = φ ≫ pullback.snd _ _ ≫ SSet.const (diagramVertex (p ≫ X.toEHomStdSimplexZero)) ≫
          evalAt _ k := by
        have h' := congrArg (· ≫ evalAt _ k) h
        simp only [Category.assoc] at h'
        exact h'
    _ = _ := by
        rw [SSet.const_comp, SSet.const_comp, SSet.comp_const, SSet.comp_const]
        exact congrArg SSet.const (evalAt_app_diagramVertex _ k)

variable {x : ι → X _⦋0⦌}

/-- The value of a discrete diagram at an index. -/
theorem discreteDiagram_app_point (x : ι → X _⦋0⦌) (i : ι) :
    (discreteDiagram x).app _ (point i) = x i := by
  refine (congrArg (fun f : (Δ[0] : SSet.{u}) ⟶ X => f.app _ (stdSimplex.obj₀Equiv.symm 0))
    (Sigma.ι_desc (fun i => yonedaEquiv.symm (x i)) i)).trans ?_
  rw [yonedaEquiv_symm_zero]
  exact InitialVertex.const_app_zero _ _

/-- A map to `X` with cylinders to the values of a discrete diagram gives a map into cones. -/
theorem exists_lift_coneSpace_discrete (g : T ⟶ X) (h : ι → (Δ[1] ⊗ T ⟶ X))
    (h₀ : ∀ i, lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 T) ≫ h i = g)
    (h₁ : ∀ i, lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 T) ≫ h i = SSet.const (x i)) :
    ∃ φ : T ⟶ coneSpace (discreteDiagram x),
      φ ≫ pullback.snd _ _ = g ∧ ∀ i, coneLeg φ (point i) = h i := by
  refine ⟨pullback.lift (sumMap (Y := (ihom Δ[1]).obj X) fun i => curry (h i)) g ?_,
    pullback.lift_snd _ _ _, fun i => ?_⟩
  · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · refine ((Category.assoc _ _ _).trans (congrArg (sumMap _ ≫ ·) (lift_fst _ _))).trans
        (Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (g ≫ ·) (lift_fst _ _))).symm)
      refine points_hom_ext fun i => ?_
      refine ((Category.assoc _ _ _).trans (congrArg (sumMap _ ≫ ·)
        (map_comp_evalAt (X.evVertex 0) _))).trans ((Category.assoc _ _ _).symm.trans ?_)
      refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (g ≫ ·)
        (curry_snd_comp_evalAt _ _))).symm
      refine (congrArg (· ≫ X.evVertex 0)
        (sumMap_evalAt (Y := (ihom Δ[1]).obj X) (fun i => curry (h i)) i)).trans ?_
      rw [← h₀ i]
      exact (comp_evVertex _ 0).trans (by rw [uncurry_curry])
    · refine ((Category.assoc _ _ _).trans (congrArg (sumMap _ ≫ ·) (lift_snd _ _))).trans
        (Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (g ≫ ·) (lift_snd _ _))).symm)
      refine points_hom_ext fun i => ?_
      refine ((Category.assoc _ _ _).trans (congrArg (sumMap _ ≫ ·)
        (map_comp_evalAt (X.evVertex 1) _))).trans ((Category.assoc _ _ _).symm.trans ?_)
      refine Eq.trans ?_ ((Category.assoc _ _ _).trans ((congrArg (g ≫ ·)
        ((SSet.const_comp _ _).trans (congrArg SSet.const
          (evalAt_app_diagramVertex _ _)))).trans (SSet.comp_const _ _))).symm
      refine (congrArg (· ≫ X.evVertex 1)
        (sumMap_evalAt (Y := (ihom Δ[1]).obj X) (fun i => curry (h i)) i)).trans ?_
      refine (comp_evVertex _ 1).trans ?_
      rw [uncurry_curry, h₁, SSet.const_comp]
      exact congrArg SSet.const (congrArg (X.toEHomStdSimplexZero.app _)
        (discreteDiagram_app_point x i).symm)
  · refine (congrArg uncurry ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ evalAt ((ihom Δ[1]).obj X) (point i)) (pullback.lift_fst _ _ _)).trans
        (sumMap_evalAt (Y := (ihom Δ[1]).obj X) (fun i => curry (h i)) i)))).trans ?_
    exact uncurry_curry _

/-- Maps into cones over a discrete diagram are equal when their apexes and cylinders are. -/
theorem coneSpace_discrete_hom_ext {φ φ' : T ⟶ coneSpace (discreteDiagram x)}
    (hs : φ ≫ pullback.snd _ _ = φ' ≫ pullback.snd _ _)
    (hl : ∀ i, coneLeg φ (point i) = coneLeg φ' (point i)) : φ = φ' := by
  refine pullback.hom_ext (points_hom_ext fun i => ?_) hs
  apply uncurry_injective
  rw [Category.assoc, Category.assoc]
  exact hl i

/-- The collapse of the square onto a triangle that squeezes the last end of the first factor. -/
def foldSquare : Δ[1] ⊗ Δ[1] ⟶ (Δ[2] : SSet.{u}) where
  app _ := ↾fun a => stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    ⟨fun i => if stdSimplex.asOrderHom a.1 i = 0 then (stdSimplex.asOrderHom a.2 i).castSucc else 2,
      fun i j h => by
        have h₁ := (stdSimplex.asOrderHom a.1).monotone h
        have h₂ := (stdSimplex.asOrderHom a.2).monotone h
        dsimp only
        split_ifs with hi hj
        · exact Fin.castSucc_le_castSucc_iff.2 h₂
        · exact Fin.le_last _
        · rename_i hi hj
          exact absurd (Fin.le_zero_iff.1 (hj ▸ h₁)) hi
        · exact le_rfl⟩)
  naturality _ _ _ := rfl

/-- A cone with given edges. -/
theorem exists_cone (b : X _⦋0⦌) (e : ∀ i, Edge b (x i)) :
    ∃ v : (coneSpace (discreteDiagram x)) _⦋0⦌, coneApex v = b ∧
      ∀ i, coneLeg (yonedaEquiv.symm v) (point i) = fst _ _ ≫ yonedaEquiv.symm (e i).edge := by
  obtain ⟨φ, hφ, hl⟩ := exists_lift_coneSpace_discrete (T := Δ[0]) (x := x) (SSet.const b)
    (fun i => fst _ _ ≫ yonedaEquiv.symm (e i).edge)
    (fun i => by rw [← Category.assoc, lift_fst, ← stdSimplex.δ_one_eq_const,
      stdSimplex.δ_comp_yonedaEquiv_symm, (e i).src_eq, yonedaEquiv_symm_zero])
    (fun i => by rw [← Category.assoc, lift_fst, ← stdSimplex.δ_zero_eq_const,
      stdSimplex.δ_comp_yonedaEquiv_symm, (e i).tgt_eq, yonedaEquiv_symm_zero])
  refine ⟨yonedaEquiv φ, ?_, fun i => by rw [Equiv.symm_apply_apply]; exact hl i⟩
  rw [coneApex, ← yonedaEquiv_comp, hφ, yonedaEquiv_const]

end CobordismGeneral.Localisation

end
