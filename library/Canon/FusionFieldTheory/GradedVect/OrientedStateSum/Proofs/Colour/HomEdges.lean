/-
The arrows between two objects as edges of a weakly equivalent bisimplicial space.
-/
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.Full
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.HomBridge
import Canon.FusionFieldTheory.Proofs.LaxCoslice.ComponentEquivalence
import Canon.Lemmas.HigherCat.CospanInvariance
import Canon.Lemmas.HigherCat.HoPullbackOfIso
import Canon.Lemmas.HigherCat.VertexPower

/-!
# Arrows as edges of a model

Along a map of the cells of a fold Segal space which is levelwise a weak homotopy equivalence, the
space of arrows between two objects is carried by a component equivalence onto all pinned edges of
the target with the marks of a given edge in the component of the image of an arrow.

## Main results

* `FusionFieldTheory.Dualizable.exists_weakEquivalence_hoPullback_const`: change of the point.
* `FusionFieldTheory.Dualizable.exists_componentEquivalence_homEdges`: **the statement.**
-/

open CategoryTheory Simplicial Opposite MonoidalCategory
open HigherCat HigherCat.NUpleSimplicialSpace
open HigherCat.Bridge (levelPoint mapPoint vertexLeg markLeg vertexLeg_naturality markLeg_naturality
  pointsSpaceMap vertexRows vertexRowsMap)
open CobordismLow.DualLink
open CobordismLow.DimensionTwo.DualPart (symm_comp_eq_const)

noncomputable section

namespace FusionFieldTheory.Dualizable

/-- Two points of homotopy fibres of one map, over one component of its source, correspond
under a weak equivalence of the fibres. -/
theorem exists_weakEquivalence_hoPullback_const {A Z : SSet.{0}} [SSet.KanComplex A]
    [SSet.KanComplex Z] (f : A ⟶ Z) {c c' : Z _⦋0⦌}
    (z : Δ[0] ⟶ hoPullback f (SSet.const c : Δ[0] ⟶ Z))
    (z' : Δ[0] ⟶ hoPullback f (SSet.const c' : Δ[0] ⟶ Z))
    (h : SSet.π₀.mk (SSet.yonedaEquiv (z ≫ hoPullback.fst f (SSet.const c : Δ[0] ⟶ Z))) =
      SSet.π₀.mk (SSet.yonedaEquiv (z' ≫ hoPullback.fst f (SSet.const c' : Δ[0] ⟶ Z)))) :
    ∃ w : hoPullback f (SSet.const c : Δ[0] ⟶ Z) ⟶ hoPullback f (SSet.const c' : Δ[0] ⟶ Z),
      IsWeakEquivalence w ∧
        SSet.π₀.mk (SSet.yonedaEquiv (z ≫ w)) = SSet.π₀.mk (SSet.yonedaEquiv z') := by
  have : SSet.KanComplex (hoPullback f (𝟙 Z)) := kanComplex_hoPullback _ _
  -- the two points in the mapping path space
  let i₀ := hoPullback.map (f := f) (g := (SSet.const c : Δ[0] ⟶ Z)) (f' := f) (g' := 𝟙 Z)
    (𝟙 A) (SSet.const c) (𝟙 Z) (by simp) rfl
  let i₁ := hoPullback.map (f := f) (g := (SSet.const c' : Δ[0] ⟶ Z)) (f' := f) (g' := 𝟙 Z)
    (𝟙 A) (SSet.const c') (𝟙 Z) (by simp) rfl
  obtain ⟨E⟩ := HigherCat.nonempty_edge_of_π₀_mk_eq (K := hoPullback f (𝟙 Z))
    ((isWeakEquivalence_hoPullback_fst_of_isIso f (𝟙 Z)).bijective_mapπ₀.1
      (a₁ := SSet.π₀.mk (SSet.yonedaEquiv (z ≫ i₀)))
      (a₂ := SSet.π₀.mk (SSet.yonedaEquiv (z' ≫ i₁))) (by
        simp only [SSet.mapπ₀_mk, ← SSet.yonedaEquiv_comp, Category.assoc, i₀, i₁,
          hoPullback.map_fst, Category.comp_id]
        exact h))
  let π : Δ[1] ⟶ hoPullback f (𝟙 Z) := SSet.yonedaEquiv.symm E.edge
  let P : Δ[1] ⟶ Z := π ≫ hoPullback.snd f (𝟙 Z)
  have hπ₀ : intervalVertex 0 ≫ π = z ≫ i₀ := by
    rw [intervalVertex_zero_comp_edge, ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  have hπ₁ : intervalVertex 1 ≫ π = z' ≫ i₁ := by
    rw [intervalVertex_one_comp_edge, ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  have h₀ : (SSet.const c : Δ[0] ⟶ Z) ≫ 𝟙 Z = intervalVertex 0 ≫ P := by
    rw [Category.comp_id, ← Category.assoc, hπ₀, Category.assoc, hoPullback.map_snd,
      SSet.comp_const, SSet.comp_const]
  have h₁ : (SSet.const c' : Δ[0] ⟶ Z) ≫ 𝟙 Z = intervalVertex 1 ≫ P := by
    rw [Category.comp_id, ← Category.assoc, hπ₁, Category.assoc, hoPullback.map_snd,
      SSet.comp_const, SSet.comp_const]
  have : SSet.KanComplex (Δ[0] : SSet.{0}) := kanComplex_stdSimplex_zero
  have : SSet.KanComplex (hoPullback f (SSet.const c : Δ[0] ⟶ Z)) := kanComplex_hoPullback _ _
  have : SSet.KanComplex (hoPullback f (SSet.const c' : Δ[0] ⟶ Z)) := kanComplex_hoPullback _ _
  have w₀ := isWeakEquivalence_hoPullback_map_const f P 0 h₀
  have w₁ := isWeakEquivalence_hoPullback_map_const f P 1 h₁
  let F₀ := hoPullback.map (f := f) (g := (SSet.const c : Δ[0] ⟶ Z)) (f' := f) (g' := P)
    (𝟙 A) (intervalVertex 0) (𝟙 Z) (by simp) h₀
  let F₁ := hoPullback.map (f := f) (g := (SSet.const c' : Δ[0] ⟶ Z)) (f' := f) (g' := P)
    (𝟙 A) (intervalVertex 1) (𝟙 Z) (by simp) h₁
  -- a retraction of the fibre products over the path onto the second one
  obtain ⟨r, hr⟩ := (w₁ (hoPullback f (SSet.const c' : Δ[0] ⟶ Z))).2 (HomotopyClass.mk (𝟙 _))
  induction r using Quot.ind with | _ r
  change HomotopyClass.mk (F₁ ≫ r) = HomotopyClass.mk (𝟙 _) at hr
  have hrw : IsWeakEquivalence r :=
    IsWeakEquivalence.of_comp_left w₁ ((isWeakEquivalence_id _).of_homotopyClass_eq hr.symm)
  let L : Δ[1] ⟶ hoPullback f P := hoPullback.mk (π ≫ hoPullback.fst f (𝟙 Z)) (𝟙 _)
    (π ≫ hoPullback.path f (𝟙 Z))
    (by rw [Category.assoc, hoPullback.condition₀, Category.assoc])
    (by rw [Category.assoc, ← hoPullback.condition₁, Category.comp_id, Category.id_comp])
  have hL₀ : intervalVertex 0 ≫ L = z ≫ F₀ := by
    refine hoPullback.hom_ext ?_ ?_ ?_
    · simp only [L, F₀, Category.assoc, hoPullback.mk_fst, hoPullback.map_fst, reassoc_of% hπ₀,
        i₀]
    · rw [Category.assoc, hoPullback.mk_snd, Category.comp_id, Category.assoc, hoPullback.map_snd,
        ← Category.assoc, SSet.stdSimplex.isTerminalObj₀.hom_ext
          (z ≫ hoPullback.snd f (SSet.const c : Δ[0] ⟶ Z)) (𝟙 _), Category.id_comp]
    · simp only [L, F₀, Category.assoc, hoPullback.mk_path, hoPullback.map_path, reassoc_of% hπ₀,
        i₀]
  have hL₁ : intervalVertex 1 ≫ L = z' ≫ F₁ := by
    refine hoPullback.hom_ext ?_ ?_ ?_
    · simp only [L, F₁, Category.assoc, hoPullback.mk_fst, hoPullback.map_fst, reassoc_of% hπ₁,
        i₁]
    · rw [Category.assoc, hoPullback.mk_snd, Category.comp_id, Category.assoc, hoPullback.map_snd,
        ← Category.assoc, SSet.stdSimplex.isTerminalObj₀.hom_ext
          (z' ≫ hoPullback.snd f (SSet.const c' : Δ[0] ⟶ Z)) (𝟙 _), Category.id_comp]
    · simp only [L, F₁, Category.assoc, hoPullback.mk_path, hoPullback.map_path, reassoc_of% hπ₁,
        i₁]
  refine ⟨F₀ ≫ r, IsWeakEquivalence.comp w₀ hrw, ?_⟩
  obtain ⟨H⟩ := nonempty_homotopy_of_mk_eq hr
  refine Eq.trans ?_ ((congrArg SSet.π₀.mk (SSet.yonedaEquiv_comp z' (F₁ ≫ r))).trans
    (((Canon.IsHomotopic.of_homotopy H.h H.h₀ H.h₁).π₀_mk_eq (SSet.yonedaEquiv z')).trans rfl))
  rw [← Category.assoc, ← hL₀, ← Category.assoc z', ← hL₁]
  simp only [Category.assoc, SSet.yonedaEquiv_comp]
  exact HigherCat.Bridge.π₀_mk_app_eq (L ≫ r) (Subsingleton.elim _ _)

variable {n : ℕ} {X : NUpleSimplicialSpace.{0} (n + 2)}
  {Y : SimplicialObject (SimplicialObject SSet.{0})} {ψ : X.cells 1 ⟶ Y}

/-- **Arrows as edges of a model.** When a pinned edge of the target lies in the component of
the image of an arrow between two objects, the space of the arrows is carried by a component
equivalence onto all pinned edges with the marks of this edge, sending the component of the arrow
to that of the edge. -/
theorem exists_componentEquivalence_homEdges (hX : ∀ K, SSet.KanComplex (X.obj K))
    (hY : ∀ a b, SSet.KanComplex ((Y.obj a).obj b))
    (hψ : ∀ a b, IsWeakEquivalence ((ψ.app a).app b)) {x y : X.Obj}
    (t : ((X.homSpace x y).zeroSlice _⦋0⦌) _⦋0⦌)
    (e : levelPoint (HigherCat.Bridge.pinned Y) 1)
    (h : SSet.π₀.mk (mapPoint (HigherCat.Bridge.pinnedι Y) e) = SSet.π₀.mk (mapPoint ψ
      (mapPoint (HigherCat.Bridge.pinnedι (X.cells 1))
        (((pairPins X x y).app (op ⦋0⦌)).app (op ⦋0⦌) t)))) :
    ∃ J : (X.homSpace x y).zeroSlice _⦋0⦌ ⟶ ((HigherCat.Bridge.pinned Y).obj (op ⦋1⦌)) _⦋0⦌,
      IsComponentEquivalence J ∧
        SSet.π₀.mk (J.app (op ⦋0⦌) t) = SSet.π₀.mk e := by
  have := isIso_endsInv X (op ⦋0⦌)
  let f' := ((vertexLeg Y).app (op ⦋1⦌)).app (op ⦋0⦌)
  let mk' : (Fin 2 → levelPoint Y 0) → (((vertexRows (Y _⦋0⦌)).obj (op ⦋1⦌)).obj (op ⦋0⦌)) _⦋0⦌ :=
    fun l ↦ (((markLeg Y).app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) l
  let m : Fin 2 → levelPoint Y 0 := HigherCat.Bridge.marksOf e
  let m₀ : Fin 2 → levelPoint Y 0 := fun v ↦ mapPoint ψ (![objMark X x, objMark X y] v)
  have : SSet.KanComplex ((Y _⦋1⦌) _⦋0⦌) := hY _ _
  have : SSet.KanComplex ((Y _⦋0⦌) _⦋0⦌) := hY _ _
  have : SSet.KanComplex ((X.cells 1 _⦋0⦌) _⦋0⦌) := hX _
  have : SSet.KanComplex ((X.cells 1 _⦋1⦌) _⦋0⦌) := hX _
  have : SSet.KanComplex (((vertexRows (Y _⦋0⦌)).obj (op ⦋1⦌)).obj (op ⦋0⦌)) :=
    kanComplex_vertexPower _ _
  -- the arrows over the images of the two objects
  have hf : (arrowEnds X).app (op ⦋0⦌) ≫
      (endsInv X).app (op ⦋0⦌) ≫ ((vertexRowsMap (ψ.app (op ⦋0⦌))).app (op ⦋1⦌)).app (op ⦋0⦌) =
      ((placeInv X (op ⦋1⦌)).app (op ⦋0⦌) ≫ (ψ.app (op ⦋1⦌)).app (op ⦋0⦌)) ≫ f' :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (congrArg (fun t => t.app (op ⦋0⦌)) (ends_comp_endsInv X))).trans
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
          (congrArg (fun k => (k.app (op ⦋1⦌)).app (op ⦋0⦌)) (vertexLeg_naturality ψ))).trans
            (Category.assoc _ _ _).symm)))
  have hg : (objPair X x y).app (op ⦋0⦌) ≫
      (endsInv X).app (op ⦋0⦌) ≫ ((vertexRowsMap (ψ.app (op ⦋0⦌))).app (op ⦋1⦌)).app (op ⦋0⦌) =
      𝟙 _ ≫ (SSet.const (mk' m₀) : Δ[0] ⟶ _) := by
    refine ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (congrArg (fun t => t.app (op ⦋0⦌)) (objPoints_comp_endsInv X x y))).trans
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
          (congrArg (fun k => (k.app (op ⦋1⦌)).app (op ⦋0⦌)) (markLeg_naturality ψ))).trans
            (SSet.const_comp _ _))))).trans ?_
    exact (congrArg SSet.const rfl).trans (Category.id_comp _).symm
  have : SSet.KanComplex (Δ[0] : SSet.{0}) := kanComplex_stdSimplex_zero
  have : SSet.KanComplex ((X.curry.obj (op ⦋0⦌)).obj
      ((HigherCat.Bridge.onePlace n).op.obj (op ⦋0⦌))) := hX _
  have : SSet.KanComplex (((HigherCat.Bridge.onePlace n).op ⋙ (X.curry.obj (op ⦋0⦌) ⊗
      X.curry.obj (op ⦋0⦌))).obj (op ⦋0⦌)) :=
    kanComplex_tensor ((X.curry.obj (op ⦋0⦌)).obj ((HigherCat.Bridge.onePlace n).op.obj (op ⦋0⦌)))
      ((X.curry.obj (op ⦋0⦌)).obj ((HigherCat.Bridge.onePlace n).op.obj (op ⦋0⦌)))
  have : SSet.KanComplex ((X.curry.obj (op ⦋1⦌)).obj
      ((HigherCat.Bridge.onePlace n).op.obj (op ⦋0⦌))) := hX _
  have : SSet.KanComplex (((HigherCat.Bridge.onePlace n).op ⋙ X.curry.obj (op ⦋1⦌)).obj
      (op ⦋0⦌)) := hX _
  have : SSet.KanComplex (((HigherCat.Bridge.onePlace n).op ⋙
      (Functor.const (Fin (n + 1) → SimplexCategory)ᵒᵖ).obj (Δ[0] : SSet.{0})).obj (op ⦋0⦌)) :=
    kanComplex_stdSimplex_zero
  have hu := isWeakEquivalence_hoPullback_map_of_isWeakEquivalence
    (α := (placeInv X (op ⦋1⦌)).app (op ⦋0⦌) ≫ (ψ.app (op ⦋1⦌)).app (op ⦋0⦌))
    (β := 𝟙 (Δ[0] : SSet.{0}))
    (γ := (endsInv X).app (op ⦋0⦌) ≫
      ((vertexRowsMap (ψ.app (op ⦋0⦌))).app (op ⦋1⦌)).app (op ⦋0⦌))
    ((isWeakEquivalence_of_isIso _).comp (hψ _ _)) (isWeakEquivalence_id _)
    ((isWeakEquivalence_of_isIso _).comp ((hψ _ _).vertexPower_map _)) hf hg
  let β : (Δ[0] : SSet.{0}) ⟶ discrete.obj (Fin 2 → levelPoint Y 0) := SSet.const m
  have h₁ : f' ≫ 𝟙 _ = 𝟙 _ ≫ f' := by rw [Category.id_comp, Category.comp_id]
  have h₂ : (SSet.const (mk' m) : Δ[0] ⟶ _) ≫ 𝟙 _ =
      β ≫ ((markLeg Y).app (op ⦋1⦌)).app (op ⦋0⦌) := by
    rw [Category.comp_id]
    exact (SSet.const_comp _ _).symm
  let j := hoPullback.map (f := f') (g := (SSet.const (mk' m) : Δ[0] ⟶ _))
    (f' := ((vertexLeg Y).app (op ⦋1⦌)).app (op ⦋0⦌))
    (g' := ((markLeg Y).app (op ⦋1⦌)).app (op ⦋0⦌)) (𝟙 _) β (𝟙 _) h₁ h₂
  have hj : IsComponentInclusion j := IsComponentInclusion.hoPullback_map (.of_isIso _)
    (isComponentInclusion_const_discrete _) (.of_isIso _) h₁ h₂
  obtain ⟨z, hz⟩ := IsComponentInclusion.exists_lift_hoPullback
    (f := ((vertexLeg Y).app (op ⦋1⦌)).app (op ⦋0⦌))
    (g := ((markLeg Y).app (op ⦋1⦌)).app (op ⦋0⦌)) (f' := f')
    (g' := (SSet.const (mk' m) : Δ[0] ⟶ _)) (.of_isIso (𝟙 _))
    (isComponentInclusion_const_discrete m) (.of_isIso (𝟙 _)) h₁ h₂
    (SSet.yonedaEquiv.symm (show (hoPullback _ _) _⦋0⦌ from e)) (fun t => ⟨_, rfl⟩)
    (fun t => ⟨t, ((congrArg (fun k => k.app (op ⦋0⦌) t) (symm_comp_eq_const
      (show (hoPullback (((vertexLeg Y).app (op ⦋1⦌)).app (op ⦋0⦌))
        (((markLeg Y).app (op ⦋1⦌)).app (op ⦋0⦌))) _⦋0⦌ from e)
      (hoPullback.snd _ _))).trans (const_app_vertex _ t)).symm.trans rfl⟩)
  let a := hoPullback.map _ _ _ hf hg
  obtain ⟨w, hw, hwz⟩ := exists_weakEquivalence_hoPullback_const f'
    (SSet.yonedaEquiv.symm (a.app (op ⦋0⦌) t)) z (by
      refine Eq.trans ?_ (h.symm.trans (congrArg SSet.π₀.mk ?_))
      · refine congrArg SSet.π₀.mk ((SSet.yonedaEquiv_comp _ _).trans ?_)
        rw [Equiv.apply_symm_apply]
        refine (congrArg (fun k => k.app (op ⦋0⦌) t) (hoPullback.map_fst _ _ _ hf hg)).trans ?_
        exact congrArg (((ψ.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌))
          (congrArg (fun k => k.app (op ⦋0⦌) t) (pinnedι_pairPins X x y (op ⦋0⦌))).symm
      · refine Eq.trans ?_ (SSet.yonedaEquiv_comp _ _).symm
        refine Eq.trans ?_ (congrArg (fun k => k.app (op ⦋0⦌) (SSet.yonedaEquiv z))
          ((hoPullback.map_fst _ _ _ h₁ h₂).trans (Category.comp_id _)))
        exact congrArg ((hoPullback.fst (((vertexLeg Y).app (op ⦋1⦌)).app (op ⦋0⦌))
            (((markLeg Y).app (op ⦋1⦌)).app (op ⦋0⦌))).app (op ⦋0⦌))
          (((congrArg SSet.yonedaEquiv hz).trans (Equiv.apply_symm_apply _ _)).symm.trans
            (SSet.yonedaEquiv_comp z j)))
  refine ⟨(a ≫ w) ≫ j, ⟨_, _, j, hu.comp hw, hj, rfl⟩, ?_⟩
  refine (HigherCat.Bridge.π₀_mk_app_eq j ?_).trans (congrArg SSet.π₀.mk
    ((SSet.yonedaEquiv_comp z j).symm.trans ((congrArg SSet.yonedaEquiv hz).trans
      (Equiv.apply_symm_apply _ _))))
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at hwz
  exact hwz

end FusionFieldTheory.Dualizable
