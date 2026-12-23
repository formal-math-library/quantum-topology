import Canon.Bridge.Proofs.Export.Higher.Cofinal
import Canon.Bridge.Proofs.InfinityCat.CatLimits.ConeFibre
import Canon.Bridge.Proofs.InfinityCat.MappingSpaces.SlimFatFibre
import Canon.Bridge.Proofs.InfinityCat.VertexFibre
import Canon.Lemmas.InfinityCat.MappingSpaces.FatSliceFibre

/-!
# Cones over a single vertex of a coherent nerve

The cones over a diagram with one vertex `b` form the fat slice over `b`, and under this
identification the map of the constant strict cone is the comparison of the slice with the fat
slice.  So a strict cone over one vertex gives weak equivalences from the spaces of maps to the
cones with a given apex as soon as composition with its morphism does so on the spaces of maps.

## Main definitions and results

* `CoherentNerve.StrictCone.constant`: the constant strict cone over a single vertex.
* `CoherentNerve.StrictCone.eq_precomp_constant`: every strict cone over a single vertex is the
  constant one composed with its morphism.
* `CoherentNerve.StrictCone.isWeakEquivalence_toConeFibre_constant`,
  `CoherentNerve.StrictCone.isWeakEquivalence_toConeFibre_of_point`: the weak equivalences.

See more: Lurie, *Higher topos theory*, Corollary 4.2.1.8.
-/

universe v u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory CartesianMonoidalCategory
  Opposite SSet Limits
open SSet.coneSlice (point homSpace)

namespace SSet

/-- The fibre over a vertex, as a base change along the constant map. -/
theorem isPullback_vertexFibre_const {E B : SSet.{u}} (q : E ⟶ B) (x : B _⦋0⦌) :
    IsPullback (vertexFibre q (yonedaEquiv.symm x)).ι (stdSimplex.isTerminalObj₀.from _) q
      (const x) := by
  have hx : (yonedaEquiv.symm x : Δ[0] ⟶ B) = const x :=
    (Equiv.symm_apply_eq _).2 (yonedaEquiv_const x).symm
  have h := isPullback_vertexFibre q (yonedaEquiv.symm x)
  rw [stdSimplex.isTerminalObj₀.hom_ext (toPt_o _) (stdSimplex.isTerminalObj₀.from _)] at h
  exact hx ▸ h

end SSet

namespace CoherentNerve.StrictCone

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- Simplices of mapping objects that are equal with their ends are equal. -/
theorem eq_of_sigma_eq {A B : C} {d : SimplexCategoryᵒᵖ} {w w' : (sHom A B).obj d}
    (h : (⟨A, B, w⟩ : Σ X Y : C, (sHom X Y).obj d) = ⟨A, B, w'⟩) : w = w' :=
  eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj h).2)).2

/-- The vertex of the point. -/
abbrev pointVertex : (Δ[0] : SSet.{v}) _⦋0⦌ :=
  stdSimplex.obj₀Equiv.symm 0

variable (p : SSet.uliftFunctor.{max u v, v}.obj (Δ[0] : SSet.{v}) ⟶ SimplicialNerve C)

/-- The value of a diagram on the point at every simplex is degenerate. -/
theorem app_eq_degenerate {e : SimplexCategoryᵒᵖ} (σ : (Δ[0] : SSet.{v}).obj e) :
    p.app e ⟨σ⟩ = (SimplicialNerve C).map (SimplexCategory.const e.unop ⦋0⦌ 0).op
      (p.app (op ⦋0⦌) ⟨pointVertex⟩) := by
  rw [eq_of_stdSimplex_zero σ
    ((Δ[0] : SSet.{v}).map (SimplexCategory.const e.unop ⦋0⦌ 0).op pointVertex)]
  exact NatTrans.naturality_apply p (SimplexCategory.const e.unop ⦋0⦌ 0).op ⟨pointVertex⟩

/-- The objects of a diagram on the point. -/
theorem obj_eq_point {e : SimplexCategoryᵒᵖ} (σ : (Δ[0] : SSet.{v}).obj e)
    (j : ULift.{v} (Fin (e.unop.len + 1))) :
    (p.app e ⟨σ⟩).obj ⟨j⟩ = (p.app (op ⦋0⦌) ⟨pointVertex⟩).obj ⟨⟨0⟩⟩ :=
  (congrArg (fun F : EnrichedFunctor SSet.{v}
    (SimplicialThickening (ULift.{v} (Fin (e.unop.len + 1)))) C => F.obj ⟨j⟩)
      (app_eq_degenerate p σ)).trans (congrArg (fun k => (p.app (op ⦋0⦌) ⟨pointVertex⟩).obj ⟨k⟩)
        (ULift.ext _ _ (@Subsingleton.elim (Fin 1) _ _ _)))

/-- A diagram on the point takes identities on all chains. -/
theorem map_sigma_point {e : SimplexCategoryᵒᵖ} (σ : (Δ[0] : SSet.{v}).obj e)
    {i j : ULift.{v} (Fin (e.unop.len + 1))} {d : SimplexCategoryᵒᵖ} (w : (Chains i j).obj d) :
    (⟨(p.app e ⟨σ⟩).obj ⟨i⟩, (p.app e ⟨σ⟩).obj ⟨j⟩, ((p.app e ⟨σ⟩).map ⟨i⟩ ⟨j⟩).app d w⟩ :
      Σ X Y : C, (sHom X Y).obj d) = ⟨_, _, sId ((p.app (op ⦋0⦌) ⟨pointVertex⟩).obj ⟨⟨0⟩⟩) d⟩ := by
  have : Subsingleton (ULift.{v} (Fin ((op ⦋0⦌ : SimplexCategoryᵒᵖ).unop.len + 1))) :=
    ⟨fun x y => ULift.ext _ _ (@Subsingleton.elim (Fin 1) _ x.down y.down)⟩
  let b : EnrichedFunctor SSet.{v}
      (SimplicialThickening (ULift.{v} (Fin ((op ⦋0⦌ : SimplexCategoryᵒᵖ).unop.len + 1)))) C :=
    p.app (op ⦋0⦌) ⟨pointVertex⟩
  refine (congrArg (fun F : EnrichedFunctor SSet.{v}
    (SimplicialThickening (ULift.{v} (Fin (e.unop.len + 1)))) C =>
      (⟨F.obj ⟨i⟩, F.obj ⟨j⟩, (F.map ⟨i⟩ ⟨j⟩).app d w⟩ : Σ X Y : C, (sHom X Y).obj d))
    (app_eq_degenerate p σ)).trans ?_
  let o : ULift.{v} (Fin ((op ⦋0⦌ : SimplexCategoryᵒᵖ).unop.len + 1)) := ⟨0⟩
  refine (map_app_sigma_congr b (Chains.id o d)
    (Chains.push (SimplexCategory.const e.unop ⦋0⦌ 0).toOrderHom.uliftMap w)
    (Subsingleton.elim _ _) (Subsingleton.elim _ _) fun k => Set.ext fun y =>
      ⟨fun _ => Subsingleton.elim _ y ▸ ((Chains.id o d).obj k).left,
        fun _ => Subsingleton.elim _ y ▸
          ((Chains.push (SimplexCategory.const e.unop ⦋0⦌ 0).toOrderHom.uliftMap w).obj k).left⟩
    ).trans ?_
  exact congrArg (fun z => (⟨_, _, z⟩ : Σ X Y : C, (sHom X Y).obj d)) (map_app_id b _ d)

/-- The constant strict cone over a single vertex. -/
noncomputable def constant : StrictCone p ((p.app (op ⦋0⦌) ⟨pointVertex⟩).obj ⟨⟨0⟩⟩) where
  app {_} σ j {d} _ := castTarget (obj_eq_point p σ j).symm (sId _ d)
  app_map {_} σ j {d d'} θ _ := by
    rw [← castTarget_map, ← constSimplex_id, ← constSimplex_id, map_constSimplex]
  app_comp {_} σ i j {d} _ w := by
    refine eq_of_sigma_eq ?_
    refine (sigma_castTarget _ _).trans ?_
    refine Eq.trans ?_ (sigma_sComp_congr (sigma_castTarget _ _) (map_sigma_point p σ w)).symm
    rw [sId_comp]
  app_push {_ _} φ σ j {d} _ := by
    let b₀ : C := (p.app (op ⦋0⦌) ⟨pointVertex⟩).obj ⟨⟨0⟩⟩
    exact eq_of_heq (Sigma.mk.inj ((sigma_castTarget _ _).trans (sigma_castTarget _ _).symm :
      (⟨b₀, _, castTarget (obj_eq_point p _ j).symm (sId b₀ d)⟩ : Σ X Y : C, (sHom X Y).obj d) =
        ⟨b₀, _, castTarget (obj_eq_point p σ (_ : ULift.{v} (Fin _))).symm (sId b₀ d)⟩)).2

/-- A strict cone over a single vertex is the constant one composed with its morphism. -/
theorem eq_precomp_constant {c : C} (U : StrictCone p c) :
    U = (constant p).precomp ((homEquiv' _ _).symm (U.app (e := op ⦋0⦌) pointVertex ⟨0⟩
      (Chains.edge (⊥ : WithBot (ULift.{v} (Fin 1))) ↑(⟨0⟩ : ULift.{v} (Fin 1)) bot_le
        (op ⦋0⦌)))) := by
  refine StrictCone.ext ?_
  funext e σ j d s
  have : Subsingleton (ULift.{v} (Fin ((op ⦋0⦌ : SimplexCategoryᵒᵖ).unop.len + 1))) :=
    ⟨fun x y => ULift.ext _ _ (@Subsingleton.elim (Fin 1) _ x.down y.down)⟩
  refine eq_of_sigma_eq ?_
  refine Eq.trans ?_ (sigma_sComp_congr rfl (sigma_castTarget (obj_eq_point p σ j).symm _)).symm
  rw [sComp_id]
  unfold constSimplex
  rw [Equiv.apply_symm_apply, ← U.app_map]
  refine Eq.trans ?_ (congrArg (fun w : Σ b : C, (sHom c b).obj d =>
      (⟨c, w.1, w.2⟩ : Σ X Y : C, (sHom X Y).obj d))
    (congrArg (fun t => (⟨_, U.app (e := op ⦋0⦌) pointVertex ⟨0⟩ t⟩ : Σ b : C, (sHom c b).obj d))
      (Chains.eq_edge bot_le (fun x hx => by
        induction x with
        | bot => exact absurd hx (lt_irrefl _)
        | coe x => exact (Subsingleton.elim _ x) ▸ le_rfl) _).symm))
  refine congrArg (fun w : Σ b : C, (sHom c b).obj d =>
    (⟨c, w.1, w.2⟩ : Σ X Y : C, (sHom X Y).obj d)) (a₁ := ⟨_, U.app σ j s⟩) ?_
  have hσ : σ = (Δ[0] : SSet.{v}).map (SimplexCategory.const e.unop ⦋0⦌ 0).op pointVertex :=
    eq_of_stdSimplex_zero _ _
  subst hσ
  refine (U.app_push (SimplexCategory.const e.unop ⦋0⦌ 0).op pointVertex j s).trans ?_
  have : ∀ (k : ULift.{v} (Fin ((op ⦋0⦌ : SimplexCategoryᵒᵖ).unop.len + 1)))
      (t : (Chains (⊥ : WithBot (ULift.{v} (Fin ((op ⦋0⦌ : SimplexCategoryᵒᵖ).unop.len + 1)))) ↑k).obj d),
      (⟨_, U.app (e := op ⦋0⦌) pointVertex k t⟩ : Σ b : C, (sHom c b).obj d) =
        ⟨_, U.app (e := op ⦋0⦌) pointVertex ⟨0⟩ (Chains.edge _ _ bot_le d)⟩ := by
    intro k t
    obtain rfl : k = ⟨0⟩ := Subsingleton.elim _ _
    rw [Chains.eq_edge bot_le (fun x hx => by
      induction x with
      | bot => exact absurd hx (lt_irrefl _)
      | coe x => exact (Subsingleton.elim _ x) ▸ le_rfl) t]
  exact this _ _

/-- The map of the big point to the small one. -/
noncomputable abbrev toShape :
    (Δ[0] : SSet.{max u v}) ⟶ SSet.uliftFunctor.{max u v, v}.obj (Δ[0] : SSet.{v}) :=
  yonedaEquiv.symm ⟨pointVertex⟩

theorem toShape_comp :
    toShape.{v, u} ≫ p = yonedaEquiv.symm (p.app (op ⦋0⦌) ⟨pointVertex⟩) :=
  yonedaEquiv_symm_comp _ _

theorem from_toShape :
    stdSimplex.isTerminalObj₀.from _ ≫ toShape.{v, u} = 𝟙 _ := by
  ext m z
  exact ULift.ext _ _ (stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _))

/-- The space of cones over a single vertex, to the fat slice over it. -/
noncomputable def toFatSlice :
    coneSpace p ⟶ InfinityCat.altSliceOver (yonedaEquiv.symm (p.app (op ⦋0⦌) ⟨pointVertex⟩)) :=
  InfinityCat.altSliceOver.lift ((_ ◁ toShape.{v, u}) ▷ Δ[1] ≫ coneSpaceCylinder (𝟙 _))
    (pullback.snd _ _)
    (by rw [ι₀_comp_assoc, ι₀_coneSpaceCylinder, Category.id_comp, whiskerLeft_fst_assoc])
    (by rw [ι₁_comp_assoc, ι₁_coneSpaceCylinder, whiskerLeft_snd_assoc, toShape_comp])

theorem toFatSlice_forget :
    toFatSlice p ≫ InfinityCat.altSliceOver.forget _ = pullback.snd _ _ :=
  InfinityCat.altSliceOver.lift_forget _ _ _ _

theorem toFatSlice_eval {Z : SSet.{max u v}} (f : Z ⟶ coneSpace p) :
    ((f ≫ toFatSlice p) ▷ _) ▷ Δ[1] ≫ InfinityCat.altSliceOver.eval _ =
      (Z ◁ toShape.{v, u}) ▷ Δ[1] ≫ coneSpaceCylinder f := by
  rw [comp_whiskerRight, comp_whiskerRight, Category.assoc, toFatSlice,
    InfinityCat.altSliceOver.lift_eval, ← comp_whiskerRight_assoc, ← whisker_exchange,
    comp_whiskerRight_assoc, ← coneSpaceCylinder_comp, Category.comp_id]

/-- The space of cones over a single vertex is the fat slice over it. -/
theorem isIso_toFatSlice : IsIso (toFatSlice p) := by
  let t := InfinityCat.altSliceOver (yonedaEquiv.symm (p.app (op ⦋0⦌) ⟨pointVertex⟩))
  obtain ⟨g, hg, hgv⟩ := exists_coneSpaceCylinder_eq (p := p)
    ((t ◁ stdSimplex.isTerminalObj₀.from _) ▷ Δ[1] ≫ InfinityCat.altSliceOver.eval _)
    (InfinityCat.altSliceOver.forget _)
    (by rw [ι₀_comp_assoc, InfinityCat.altSliceOver.ι₀_eval, whiskerLeft_fst_assoc])
    (by rw [ι₁_comp_assoc, InfinityCat.altSliceOver.ι₁_eval, whiskerLeft_snd_assoc,
      ← toShape_comp, reassoc_of% from_toShape.{v, u}])
  have e : ∀ (Z : SSet.{max u v}) (h : (Z ⊗ SSet.uliftFunctor.{max u v, v}.obj (Δ[0] : SSet.{v})) ⊗
      Δ[1] ⟶ SimplicialNerve C), (Z ◁ stdSimplex.isTerminalObj₀.from _) ▷ Δ[1] ≫
        (Z ◁ toShape.{v, u}) ▷ Δ[1] ≫ h = h := fun Z h => by
    rw [← comp_whiskerRight_assoc, ← MonoidalCategory.whiskerLeft_comp, from_toShape,
      MonoidalCategory.whiskerLeft_id, id_whiskerRight, Category.id_comp]
  refine ⟨g, coneSpace_hom_ext_cylinder ?_ ?_, InfinityCat.altSliceOver.hom_ext ?_ ?_⟩
  · rw [coneSpaceCylinder_comp, hg, ← comp_whiskerRight_assoc, ← whisker_exchange,
      comp_whiskerRight_assoc]
    refine Eq.trans (congrArg (_ ≫ ·) ?_) (e _ _)
    exact (congrArg (fun f => f ▷ _ ▷ Δ[1] ≫ InfinityCat.altSliceOver.eval _)
      (Category.id_comp (toFatSlice p))).symm.trans (toFatSlice_eval p (𝟙 _))
  · rw [Category.assoc, hgv, toFatSlice_forget, Category.id_comp]
  · rw [toFatSlice_eval, hg, ← comp_whiskerRight_assoc, ← MonoidalCategory.whiskerLeft_comp,
      stdSimplex.isTerminalObj₀.hom_ext (toShape ≫ stdSimplex.isTerminalObj₀.from _) (𝟙 _),
      MonoidalCategory.whiskerLeft_id, id_whiskerRight, Category.id_comp, id_whiskerRight,
      id_whiskerRight, Category.id_comp]
  · rw [Category.assoc, toFatSlice_forget, hgv, Category.id_comp]

/-- The map of the constant strict cone is the comparison of the slice with the fat slice. -/
theorem coneMap_constant_toFatSlice :
    (constant p).coneMap ≫ toFatSlice p = InfinityCat.altSliceOver.ofSlim _ := by
  refine InfinityCat.altSliceOver.hom_ext ?_ ?_
  · rw [toFatSlice_eval, coneSpaceCylinder_coneMap, InfinityCat.altSliceOver.ofSlim,
      InfinityCat.altSliceOver.lift_eval]
    ext e ⟨⟨z, t⟩, τ⟩
    refine enrichedFunctor_ext_of_sigma fun ⟨i⟩ ⟨j⟩ d s => ?_
    let D := (constant p).joinData ((z, ⟨((toShape.{v, u}).app e t).down⟩), τ)
    let φ : ULift.{v} (Fin (e.unop.len + 1)) →o ULift.{v} (Fin (e.unop.len + 2)) :=
      ((overVertex.initialFace e.unop) ≫
        overVertex.collapseExtend (stdSimplex.objEquiv τ)).toOrderHom.uliftMap
    have hφ₀ : ∀ k, D.cut k = 0 → φ k = D.incl k := fun k hk => ULift.ext _ _
      ((overVertex.collapseExtend_castSucc _ k.down).trans (if_pos hk))
    have hφ₁ : ∀ k, D.cut k = 1 → φ k = D.top := fun k hk => ULift.ext _ _
      ((overVertex.collapseExtend_castSucc _ k.down).trans
        (if_neg fun h => absurd (hk.symm.trans h) (by decide)))
    let φ₁ : ULift.{v} (Fin (e.unop.len + 1)) →o ULift.{v} (Fin (e.unop.len + 2)) :=
      (overVertex.initialFace e.unop).toOrderHom.uliftMap
    let φ₂ : ULift.{v} (Fin (e.unop.len + 2)) →o ULift.{v} (Fin (e.unop.len + 2)) :=
      (overVertex.collapseExtend (stdSimplex.objEquiv τ)).toOrderHom.uliftMap
    suffices h : (⟨D.functor.obj ⟨i⟩, D.functor.obj ⟨j⟩, (D.functor.map ⟨i⟩ ⟨j⟩).app d s⟩ :
        Σ X Y : C, (sHom X Y).obj d) =
      ⟨D.src.obj ⟨φ i⟩, D.src.obj ⟨φ j⟩, (D.src.map ⟨φ i⟩ ⟨φ j⟩).app d (Chains.push φ s)⟩ by
      exact h.trans (map_app_sigma_congr D.src (Chains.push φ₂ (Chains.push φ₁ s))
        (Chains.push φ s) rfl rfl fun k => by
          simp only [Chains.push_obj, Set.image_image]
          rfl)
    have hle : D.cut i ≤ D.cut j := D.cut.monotone (Chains.le_of_chain s)
    rcases Fin.exists_fin_two.1 ⟨D.cut i, rfl⟩ with hi | hi <;>
      rcases Fin.exists_fin_two.1 ⟨D.cut j, rfl⟩ with hj | hj
    · refine (D.functor_sigma i j le_rfl hi hj s).trans ?_
      refine map_app_sigma_congr D.src _ _ (hφ₀ i hi).symm (hφ₀ j hj).symm fun k => ?_
      rw [Chains.push_obj, Chains.push_obj]
      refine Set.image_congr fun x hx => (hφ₀ x (le_antisymm ?_ (Fin.zero_le _))).symm
      exact hj ▸ D.cut.monotone ((s.obj k).le_right x hx)
    · refine (D.functor_sigma i j (Fin.zero_le _) hi hj s).trans ?_
      refine (sigma_sComp_congr (sigma_castTarget _ _)
        ((sigma_castTarget _ _).trans ?_)).trans ((congrArg
          (fun w => (⟨_, _, w⟩ : Σ X Y : C, (sHom X Y).obj d)) (sComp_id _)).trans ?_)
      · exact (congrArg (fun X : C => (⟨X, X, sId X d⟩ : Σ X Y : C, (sHom X Y).obj d))
          D.apex_eq).symm
      refine map_app_sigma_congr D.src _ _ (hφ₀ i hi).symm (hφ₁ j hj).symm fun k => ?_
      rw [ConeJoin.lowerPart_obj, Chains.push_obj]
      refine Set.ext fun y => ⟨?_, ?_⟩
      · rintro (⟨x, ⟨hx, hx0⟩, rfl⟩ | rfl)
        · exact ⟨x, hx, hφ₀ x hx0⟩
        · exact ⟨j, (s.obj k).right, hφ₁ j hj⟩
      · rintro ⟨x, hx, rfl⟩
        rcases Fin.exists_fin_two.1 ⟨D.cut x, rfl⟩ with h | h
        · exact Or.inl ⟨x, ⟨hx, h⟩, (hφ₀ x h).symm⟩
        · exact Or.inr (hφ₁ x h)
    · exact absurd hle (by rw [hi, hj]; decide)
    · refine (D.functor_sigma i j le_rfl hi hj s).trans ((map_sigma_point p _ s).trans ?_)
      refine Eq.trans ?_ (map_app_sigma_congr D.src (Chains.id D.top d) _ (hφ₁ i hi)
        (hφ₁ j hj) fun k => ?_).symm
      · rw [map_app_id]
        exact (congrArg (fun X : C => (⟨X, X, sId X d⟩ : Σ X Y : C, (sHom X Y).obj d))
          D.apex_eq).symm
      · rw [Chains.push_obj, Chains.id_obj]
        refine Set.ext fun y => ⟨?_, ?_⟩
        · rintro ⟨x, hx, rfl⟩
          exact hφ₁ x (le_antisymm (Fin.le_last _) (hi ▸ D.cut.monotone ((s.obj k).left_le x hx)))
        · rintro rfl
          exact ⟨i, (s.obj k).left, hφ₁ i hi⟩
  · rw [Category.assoc, toFatSlice_forget, coneMap_snd, InfinityCat.altSliceOver.ofSlim_forget]

variable [Quasicategory (SimplicialNerve C)]

/-- The constant strict cone gives weak equivalences from the spaces of maps into the vertex to
the cones with a given apex. -/
theorem isWeakEquivalence_toConeFibre_constant (x : (SimplicialNerve C) _⦋0⦌)
    [KanComplex (homSpace x (p.app (op ⦋0⦌) ⟨pointVertex⟩))] :
    Canon.IsWeakEquivalence ((constant p).toConeFibre x) := by
  let b := p.app (op ⦋0⦌) ⟨pointVertex⟩
  let R := vertexFibre (overVertex.forget b) (yonedaEquiv.symm x)
  let M := vertexFibre (InfinityCat.altSliceOver.forget (yonedaEquiv.symm b)) (yonedaEquiv.symm x)
  let V := vertexFibre (pullback.snd _ _ : coneSpace p ⟶ SimplicialNerve C) (yonedaEquiv.symm x)
  have := isIso_toFatSlice p
  have hinv : inv (toFatSlice p) ≫ pullback.snd _ _ = InfinityCat.altSliceOver.forget _ := by
    rw [IsIso.inv_comp_eq, toFatSlice_forget]
  let k : (V : SSet.{max u v}) ⟶ (M : SSet.{max u v}) :=
    Subcomplex.lift (V.ι ≫ toFatSlice p) (by
      rintro m - ⟨z, rfl⟩
      obtain ⟨t, ht⟩ := z.2
      exact ⟨t, ht.trans (ConcreteCategory.congr_hom
        (NatTrans.congr_app (toFatSlice_forget p) m) _).symm⟩)
  let k' : (M : SSet.{max u v}) ⟶ (V : SSet.{max u v}) :=
    Subcomplex.lift (M.ι ≫ inv (toFatSlice p)) (by
      rintro m - ⟨z, rfl⟩
      obtain ⟨t, ht⟩ := z.2
      exact ⟨t, ht.trans (ConcreteCategory.congr_hom (NatTrans.congr_app hinv m) _).symm⟩)
  have hk : k ≫ M.ι = V.ι ≫ toFatSlice p := Subcomplex.lift_ι _ _
  have hk' : k' ≫ V.ι = M.ι ≫ inv (toFatSlice p) := Subcomplex.lift_ι _ _
  have : IsIso k := ⟨k', (cancel_mono V.ι).1 ((Category.assoc _ _ _).trans ((congrArg (k ≫ ·) hk').trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ inv (toFatSlice p)) hk).trans
        ((Category.assoc _ _ _).trans ((congrArg (V.ι ≫ ·) (IsIso.hom_inv_id _)).trans
          ((Category.comp_id _).trans (Category.id_comp _).symm))))))),
    (cancel_mono M.ι).1 ((Category.assoc _ _ _).trans ((congrArg (k' ≫ ·) hk).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ toFatSlice p) hk').trans
        ((Category.assoc _ _ _).trans ((congrArg (M.ι ≫ ·) (IsIso.inv_hom_id _)).trans
          ((Category.comp_id _).trans (Category.id_comp _).symm)))))))⟩
  let φ : (R : SSet.{max u v}) ⟶ (M : SSet.{max u v}) :=
    Subcomplex.lift (R.ι ≫ InfinityCat.altSliceOver.ofSlim b) (by
      rintro m - ⟨z, rfl⟩
      obtain ⟨t, ht⟩ := z.2
      exact ⟨t, ht.trans (ConcreteCategory.congr_hom
        (NatTrans.congr_app (InfinityCat.altSliceOver.ofSlim_forget b) m) _).symm⟩)
  have hM := isPullback_vertexFibre_const (InfinityCat.altSliceOver.forget (yonedaEquiv.symm b)) x
  have : KanComplex (M : SSet.{max u v}) := InfinityCat.altSliceOver.kanComplex_fibre hM
  have hφ : Canon.IsWeakEquivalence φ := (HigherCat.Bridge.isWeakEquivalence_iff _).2
    (Export.isWeakEquivalence_of_isHomotopyEquivalence
      (InfinityCat.altSliceOver.isHomotopyEquivalence_fibre_ofSlim
        (isPullback_vertexFibre_const (overVertex.forget b) x) hM φ (Subcomplex.lift_ι _ _)))
  have e : (constant p).toConeFibre x ≫ k = fibreUnit x b ≫ φ := by
    refine (cancel_mono M.ι).1 ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hk).trans ?_))
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ toFatSlice p)
      (toConeFibre_ι (constant p) x)).trans ?_)
    simp only [Category.assoc, coneMap_constant_toFatSlice]
    exact congrArg (fibreUnit x b ≫ ·) (Subcomplex.lift_ι _ _).symm
  exact (Canon.IsWeakEquivalence.comp_iff_left (.of_isIso k)).1
    (e ▸ (isWeakEquivalence_fibreUnit x b).comp hφ)

/-- A strict cone over a single vertex gives a weak equivalence to the cones with apex `x` if
composition with its morphism is one on the maps out of `x`. -/
theorem isWeakEquivalence_toConeFibre_of_point {a : (SimplicialNerve C) _⦋0⦌}
    (U : StrictCone p (a.obj ⟨⟨0⟩⟩)) (x : (SimplicialNerve C) _⦋0⦌)
    [KanComplex (homSpace x (p.app (op ⦋0⦌) ⟨pointVertex⟩))]
    (f : sHom (point x) (point a) ⟶ sHom (point x) (point (p.app (op ⦋0⦌) ⟨pointVertex⟩)))
    (hf : ∀ (d : SimplexCategoryᵒᵖ) (w : (sHom (point x) (point a)).obj d),
      f.app d w = sComp w (constSimplex ((homEquiv' _ _).symm (U.app (e := op ⦋0⦌) pointVertex ⟨0⟩
        (Chains.edge (⊥ : WithBot (ULift.{v} (Fin 1))) ↑(⟨0⟩ : ULift.{v} (Fin 1)) bot_le
          (op ⦋0⦌)))) d))
    (hw : Canon.IsWeakEquivalence (SSet.uliftFunctor.{u, v}.map f)) :
    Canon.IsWeakEquivalence (U.toConeFibre x) := by
  rw [eq_precomp_constant p U, toConeFibre_precomp _ x _ f hf]
  exact hw.comp (isWeakEquivalence_toConeFibre_constant p x)

end CoherentNerve.StrictCone
