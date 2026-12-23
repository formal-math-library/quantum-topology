/-
Arrows of triangles with squares on their long sides in the décalage at a mark.
-/
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.CarriedArrows
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.Configuration
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.EdgePaths
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.StrictPins
import Canon.FusionFieldTheory.Proofs.Extension.TriangleValue
import Canon.FusionFieldTheory.Proofs.LaxCoslice.CosliceRealisation

/-!
# Arrows of boxes

An object of the décalage at a mark over an edge out of it is the object of that edge, by one
isomorphism over the identity cell. A point over a triangle and an arrow over a square on its
long side are, moved along these isomorphisms, the image of the lax triangle of the box.

## Main results

* `FusionFieldTheory.MarkedDecalage.pointIso`: the isomorphism over the identity.
* `FusionFieldTheory.MarkedDecalage.exists_pointArrow`: points over one simplex are joined.
* `FusionFieldTheory.MarkedDecalage.horizontalArrow_comp_edgeHom`: **the arrow of a box.**
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

open HomotopicalAlgebra SSet.modelCategoryQuillen
open HigherCat HigherCat.Bridge CobordismLow.DimensionTwo.DualPart FusionFieldTheory.Extension

noncomputable section

namespace HigherCat

/-- Over a base with only constant paths, maps into the homotopy fibre product are told by their
two projections. -/
theorem hoPullback_hom_ext_of_hasConstantPaths {K X Y Z : SSet.{0}} (hZ : HasConstantPaths Z)
    {f : X ⟶ Z} {g : Y ⟶ Z} {a b : K ⟶ hoPullback f g}
    (h₁ : a ≫ hoPullback.fst f g = b ≫ hoPullback.fst f g)
    (h₂ : a ≫ hoPullback.snd f g = b ≫ hoPullback.snd f g) : a = b := by
  rw [← cancel_mono (pullbackIsoHoPullback hZ f g).inv]
  apply Limits.pullback.hom_ext
  · rw [Category.assoc, Category.assoc, pullbackIsoHoPullback, Limits.pullback.lift_fst]
    exact h₁
  · rw [Category.assoc, Category.assoc, pullbackIsoHoPullback, Limits.pullback.lift_snd]
    exact h₂

end HigherCat

namespace FusionFieldTheory.MarkedDecalage

variable {W : SimplicialObject (SimplicialObject SSet.{0})} {S : Type}
  {σ : W _⦋0⦌ ⟶ discreteSpace S} (h : IsMarked σ) {s : S}

/-- The two halves of a box, moved along morphisms over identities. -/
theorem map_box_eq {C D : Type*} [Category C] [Category D] (V : C ⥤ D)
    {p₀ q r a f b g G : C} {H : V.obj p₀ ⟶ V.obj q} {T : V.obj a ⟶ V.obj b}
    {K : V.obj f ⟶ V.obj g} {br : V.obj b ⟶ V.obj g} {cA : V.obj g ⟶ V.obj G}
    {R : V.obj f ⟶ V.obj G} {e : q ⟶ r} {jG : r ⟶ G} {i₁ : q ⟶ b} {l₁ : b ⟶ G}
    {jF : p₀ ⟶ f} {i₀ : p₀ ⟶ a} {l₀ : a ⟶ f}
    (square : e ≫ jG = i₁ ≫ l₁) (start : jF = i₀ ≫ l₀)
    (triangle : V.map i₀ ≫ T = H ≫ V.map i₁) (key : V.map l₀ ≫ K = T ≫ br)
    (hbr : br ≫ cA = V.map l₁) (hR : R = K ≫ cA) :
    H ≫ V.map e ≫ V.map jG = V.map jF ≫ R := by
  rw [hR, start, Functor.map_comp, Category.assoc, reassoc_of% key, hbr, ← Functor.map_comp,
    square, Functor.map_comp, reassoc_of% triangle]

/-- An exchange, moved along identifications of the ends. -/
theorem map_ends_eq {C D : Type*} [Category C] [Category D] (V : C ⥤ D) {p₀ q₀ a p₁ q₁ b : C}
    {m₀ : p₀ ⟶ q₀} (ea : q₀ = a) {m₁ : p₁ ⟶ q₁} (eb : q₁ = b) {Hp : V.obj p₀ ⟶ V.obj p₁}
    {Hq : V.obj q₀ ⟶ V.obj q₁} (ex : V.map m₀ ≫ Hq = Hp ≫ V.map m₁) {i₀ : p₀ ⟶ a}
    {i₁ : p₁ ⟶ b} (e₀ : m₀ ≫ eqToHom ea = i₀) (e₁ : m₁ ≫ eqToHom eb = i₁) :
    V.map i₀ ≫ eqToHom (congrArg V.obj ea.symm) ≫ Hq ≫ eqToHom (congrArg V.obj eb) =
      (eqToHom rfl ≫ Hp ≫ eqToHom rfl) ≫ V.map i₁ := by
  subst ea eb e₀ e₁
  simpa using ex

/-- The identity arrow of a point goes to that of its image. -/
theorem id_map_arrow {Z Z' : SimplicialObject SSet.{0}} {hZ : IsSegalSpace Z}
    (hZ' : IsSegalSpace Z') (φ : Z ⟶ Z') (p : HoPoint hZ) :
    (HoPoint.arrow (𝟙 p)).map φ = HoPoint.arrow (𝟙 ((HoPoint.map (hZ' := hZ') φ).obj p)) :=
  (HoPoint.arrow_map φ (𝟙 p)).symm.trans
    (congrArg HoPoint.arrow ((HoPoint.map φ).map_id p))

include h in
/-- **Points over one simplex are joined** by an arrow over the identity cell. -/
theorem exists_pointArrow {a : ℕ} (t : levelPoint (space σ s) a) {ω : levelPoint W (a + 1)}
    (hω : markOf σ (levelMap (SimplexCategory.const ⦋0⦌ ⦋a + 1⦌ 0) ω) = s)
    (ht : (((forget σ s).app (op ⦋a⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) t = ω) :
    ∃ m : (⟨t⟩ : HoPoint (isSegalSpace_space h s (op ⦋a⦌))) ⟶ ⟨point ω hω⟩,
      (HoPoint.arrow m).map ((forget σ s).app (op ⦋a⦌)) = HoArrow.id ω := by
  let fstMap := (hoPullbackRows.fst (firstMark σ) ((Functor.const SimplexCategoryᵒᵖ).map
    (markPoint s))).app (op ⦋a⦌)
  let q := ((hoPullbackRows.fst (hoPullbackRows.fst (firstMark σ)
      ((Functor.const SimplexCategoryᵒᵖ).map (markPoint s)) ≫ outerFace W) (lowerMap W)).app
        (op ⦋a⦌)).app (op ⦋0⦌)
  have hP : ∀ x y : levelPoint (pointed σ s) a, (fstMap.app (op ⦋0⦌)).app (op ⦋0⦌) x =
      (fstMap.app (op ⦋0⦌)).app (op ⦋0⦌) y → x = y := fun x y e ↦ by
    refine (SSet.yonedaEquiv.apply_symm_apply x).symm.trans
      (Eq.trans (congrArg SSet.yonedaEquiv ?_) (SSet.yonedaEquiv.apply_symm_apply y))
    refine hoPullback_hom_ext_of_hasConstantPaths (hasConstantPaths_discrete S) ?_
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    apply SSet.yonedaEquiv.injective
    exact (SSet.yonedaEquiv_comp _ _).trans ((congrArg (fun z ↦ ((fstMap.app (op ⦋0⦌)).app
      (op ⦋0⦌)) z) (SSet.yonedaEquiv.apply_symm_apply x)).trans (e.trans ((congrArg
        (fun z ↦ ((fstMap.app (op ⦋0⦌)).app (op ⦋0⦌)) z)
        (SSet.yonedaEquiv.apply_symm_apply y)).symm.trans (SSet.yonedaEquiv_comp _ _).symm)))
  have hq : ∀ x : levelPoint (space σ s) a,
      (((forget σ s).app (op ⦋a⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) x = ω →
        q.app (op ⦋0⦌) x = pointedPoint ω hω := fun x e ↦
    hP _ _ (Eq.trans e (fst_pointedPoint ω hω).symm)
  have := (isSegalSpace_pointed h s (op ⦋a⦌)).kanComplex_obj (op ⦋0⦌)
  have := (h.row (op ⦋a⦌)).kanComplex_obj (op ⦋0⦌)
  have : SSet.KanComplex (((lowerRows W).obj (op ⦋a⦌)).obj (op ⦋0⦌)) :=
    (h.row (op ⦋a⦌)).kanComplex_obj (op ⦋0⦌)
  have hid : HigherCat.IsWeakEquivalence (((lowerMap W).app (op ⦋a⦌)).app (op ⦋0⦌)) := by
    change HigherCat.IsWeakEquivalence
      ((W _⦋a⦌).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op)
    rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from Subsingleton.elim _ _, op_id,
      CategoryTheory.Functor.map_id]
    exact isWeakEquivalence_id _
  have : Fibration q := fibration_hoPullback_fst _ _
  have hw : HigherCat.IsWeakEquivalence q := isWeakEquivalence_hoPullback_fst_of_right _ hid
  have hc : ∀ x : levelPoint (space σ s) a, q.app (op ⦋0⦌) x = pointedPoint ω hω →
      ∀ i : Fin 2, SSet.stdSimplex.δ i ≫ (SSet.const (pointedPoint ω hω) : Δ[1] ⟶ _) =
        SSet.const x ≫ q := fun x e i ↦
    (SSet.comp_const _ _).trans ((congrArg SSet.const e.symm).trans (SSet.const_comp x q).symm)
  obtain ⟨P, h₀, h₁, hPq⟩ := exists_path_of_rlp ((Bridge.isWeakEquivalence_iff _).2 hw
      |>.rlp_of_fibration) (SSet.const t) (SSet.const (point ω hω))
    (SSet.const (pointedPoint ω hω)) (hc t (hq t ht) 1)
    (hc _ (hq _ (forget_point ω hω)) 0)
  have hv₀ : intervalVertex 0 ≫ P = SSet.const t := by
    rw [show intervalVertex 0 = SSet.stdSimplex.δ (1 : Fin 2) from
      SSet.stdSimplex.δ_one_eq_const.symm]
    exact h₀
  have hv₁ : intervalVertex 1 ≫ P = SSet.const (point ω hω) := by
    rw [show intervalVertex 1 = SSet.stdSimplex.δ (0 : Fin 2) from
      SSet.stdSimplex.δ_zero_eq_const.symm]
    exact h₁
  have hend : ∀ {i : Fin 2} {c}, intervalVertex i ≫ P = SSet.const c → pathEnd P i = c :=
    fun {i c} e ↦ (congrArg SSet.yonedaEquiv e).trans (SSet.yonedaEquiv_const _)
  obtain ⟨m, hm⟩ := HoPoint.exists_arrow_eq (hZ := isSegalSpace_space h s (op ⦋a⦌))
    ((pathArrow P).map (constMap ((space σ s).obj (op ⦋a⦌))))
    (p := ⟨t⟩) (q := ⟨point ω hω⟩)
    ((constMap_app_zero_apply _ _).trans (hend hv₀))
    ((constMap_app_zero_apply _ _).trans (hend hv₁))
  refine ⟨m, ?_⟩
  rw [hm]
  refine (HoArrow.map_map _ _ _).trans ((congrArg (fun f ↦ (pathArrow P).map f)
    (constMap_naturality ((forget σ s).app (op ⦋a⦌))).symm).trans ?_)
  refine (HoArrow.map_map _ _ _).symm.trans ?_
  refine (congrArg (HoArrow.map _) (pathArrow_map _ P)).trans ?_
  have e : P ≫ ((forget σ s).app (op ⦋a⦌)).app (op ⦋0⦌) = SSet.const ω :=
    (congrArg (· ≫ fstMap.app (op ⦋0⦌)) hPq).trans
      ((SSet.const_comp _ _).trans (congrArg SSet.const (fst_pointedPoint ω hω)))
  have := (h.row (op ⦋a + 1⦌)).kanComplex_obj (op ⦋0⦌)
  refine (congrArg (HoArrow.map _) ((congrArg pathArrow e).trans (pathArrow_const _))).trans ?_
  exact (id_map_arrow (hZ := isSegalSpace_const ((W _⦋a + 1⦌) _⦋0⦌))
    (show IsSegalSpace ((shifted W).obj (op ⦋a⦌)) from h.row _)
    (constMap ((shifted W).obj (op ⦋a⦌))) ⟨ω⟩).trans
      (congrArg HoArrow.id (constMap_app_zero_apply _ ω))

/-- The isomorphism from an object over an edge to the object of the edge, over the identity. -/
def pointIso (p : HoPoint (isSegalSpace_space h s (op ⦋0⦌))) {e : levelPoint W 1}
    (he : markAt σ e 0 = s) (hp : (forgetFunctor h s).obj p = ⟨e⟩) : p ≅ edgePoint h e he :=
  have : (forgetFunctor h s).Faithful :=
    ⟨fun {x y} _ _ w ↦ (bijective_forgetFunctor_map s h x y).1 w⟩
  have : (forgetFunctor h s).Full := ⟨fun {x y} ↦ (bijective_forgetFunctor_map s h x y).2⟩
  (forgetFunctor h s).preimageIso (eqToIso (hp.trans (forgetFunctor_edgePoint h e he).symm))

/-- It lies over the identity. -/
theorem forgetFunctor_map_pointIso (p : HoPoint (isSegalSpace_space h s (op ⦋0⦌)))
    {e : levelPoint W 1} (he : markAt σ e 0 = s) (hp : (forgetFunctor h s).obj p = ⟨e⟩) :
    (forgetFunctor h s).map (pointIso h p he hp).hom =
      eqToHom (hp.trans (forgetFunctor_edgePoint h e he).symm) :=
  have : (forgetFunctor h s).Full := ⟨fun {x y} ↦ (bijective_forgetFunctor_map s h x y).2⟩
  Functor.map_preimage _ _

/-- It is the only morphism over the identity arrow. -/
theorem eq_pointIso {p : HoPoint (isSegalSpace_space h s (op ⦋0⦌))} {e : levelPoint W 1}
    {he : markAt σ e 0 = s} (hp : (forgetFunctor h s).obj p = ⟨e⟩) (w : p ⟶ edgePoint h e he)
    (hw : (HoPoint.arrow w).map ((forget σ s).app (op ⦋0⦌)) = HoArrow.id e) :
    w = (pointIso h p he hp).hom := by
  refine (bijective_forgetFunctor_map s h _ _).1 (HoPoint.arrow_injective ?_)
  rw [forgetFunctor_map_pointIso, HoPoint.arrow_eqToHom]
  exact (HoPoint.arrow_map (hZ' := h.isPinned.segal 1) _ w).trans
    (hw.trans (congrArg (fun z : HoPoint (h.isPinned.segal 1) ↦ HoArrow.id z.point) hp).symm)

variable {o b c : MarkedBicat h} {L : SimplicialObject SSet.{0}} (hL : IsSegalSpace L)
  (φ : diagonalSpace (space σ s) ⟶ L)
  (hpath : ∀ {x y : levelPoint W 1} (c : h.isPinned.Cell x y) [IsIso c], HoPoint.IsPath c)
  (ho : o.mark = s) (t : levelPoint (space σ s) 1)
  (x : (((space σ s) _⦋0⦌) _⦋1⦌) _⦋0⦌)
  (hx : edgeSource ((space σ s) _⦋0⦌) x = levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) t)
  {θ : levelPoint W 2} (hθ : (((forget σ s).app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) t = θ)
  {k : ((W _⦋1⦌) _⦋1⦌) _⦋0⦌}
  (hk : (((forget σ s).app (op ⦋0⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) x = k)
  {F : o ⟶ b} {g : b ⟶ c} {G : o ⟶ c}
  (e₀₁ : edgeOf W θ 0 1 = F.edge) (e₁₂ : edgeOf W θ 1 2 = g.edge)
  (hs : edgeSource (W _⦋1⦌) k = edgeOf W θ 0 2) (ht : edgeTarget (W _⦋1⦌) k = G.edge)

/-- Adjoining a first vertex to an end gives an edge out of it. -/
theorem shiftHom_const_eq (v : Fin 2) : shiftHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) =
    SimplexCategory.mkOfLe (0 : Fin 3) (0 ⊔ ![1, 2] v) le_sup_left := by
  revert v
  decide

include hθ in
/-- The edge under an end of a point over a triangle. -/
theorem forget_levelMap_eq (v : Fin 2) :
    (((forget σ s).app (op ⦋0⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)
        (levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) t) =
      edgeOf W θ 0 (![1, 2] v) := by
  rw [← hθ]
  refine Eq.trans ?_ (congrArg (levelMap · _) (shiftHom_const_eq v))
  exact (levelMap_mapPoint (forget σ s) _ t).symm

include hθ e₀₁ in
/-- The object under the start of a point over a triangle. -/
theorem forgetFunctor_start :
    (forgetFunctor h s).obj ⟨levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) t⟩ = ⟨F.edge⟩ :=
  congrArg HoPoint.mk ((forget_levelMap_eq (s := s) t hθ 0).trans e₀₁)

include hk ht in
/-- The object under the end of an edge over a square. -/
theorem forgetFunctor_end :
    (forgetFunctor h s).obj ⟨edgeTarget ((space σ s) _⦋0⦌) x⟩ = ⟨G.edge⟩ := by
  refine congrArg HoPoint.mk (Eq.trans ?_ ht)
  rw [← hk]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app
    (((forget σ s).app (op ⦋0⦌)).naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) (op ⦋0⦌)) x

variable (hi : markAt σ θ 0 = s)
  (hp₀ : (forgetFunctor h s).obj ⟨levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) t⟩ =
    ⟨edgeOf W θ 0 1⟩)
  (hp₁ : (forgetFunctor h s).obj ⟨levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) t⟩ =
    ⟨edgeOf W θ 0 2⟩)

include hθ in
/-- The horizontal arrow of a point over a triangle is that of the triangle. -/
theorem horizontalArrowOf_comp_pointIso :
    (verticalFunctor φ (isSegalSpace_space h s (op ⦋0⦌)) hL).map
          (pointIso h _ (markAt_edgeOf (by decide : (0 : Fin 3) ≤ 1) hi) hp₀).hom ≫
        triangleArrow h hL φ (by decide : (0 : Fin 3) ≤ 1) (by decide : (1 : Fin 3) ≤ 2) hi =
      horizontalArrowOf (φ := φ) hL (⟨t⟩ : HoPoint (isSegalSpace_space h s (op ⦋1⦌)))
          (a := ⟨levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) t⟩)
          (b := ⟨levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) t⟩) rfl rfl ≫
        (verticalFunctor φ (isSegalSpace_space h s (op ⦋0⦌)) hL).map
          (pointIso h _ (markAt_edgeOf (by decide : (0 : Fin 3) ≤ 2) hi) hp₁).hom := by
  have h01 : (0 : Fin 3) ≤ 1 := by decide
  have h12 : (1 : Fin 3) ≤ 2 := by decide
  obtain ⟨m, hm⟩ := exists_pointArrow h t (markAt_triangleOf hi (j := 1) (k := 2))
    (hθ.trans (triangleOf_self θ).symm)
  have hend : ∀ (v : Fin 2) {e : levelPoint W 1} {he : markAt σ e 0 = s}
      (_ : edgeOf W θ 0 (![1, 2] v) = e)
      (py : (endFunctor (isSegalSpace_space h s (op ⦋0⦌)) (isSegalSpace_space h s (op ⦋1⦌)) v).obj
        (trianglePoint h (j := 1) (k := 2) hi) = edgePoint h e he)
      (hp : (forgetFunctor h s).obj ⟨levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) t⟩ = ⟨e⟩),
      (endFunctor (isSegalSpace_space h s (op ⦋0⦌)) (isSegalSpace_space h s (op ⦋1⦌)) v).map m ≫
        eqToHom py = (pointIso h _ he hp).hom := by
    intro v e he hv py hp
    refine eq_pointIso h hp _ ?_
    refine (congrArg (HoArrow.map _) (HoPoint.arrow_comp_eqToHom _ _)).trans ?_
    refine (congrArg (HoArrow.map _) (HoPoint.arrow_map _ m)).trans ?_
    refine (HoArrow.map_map _ _ _).trans ((congrArg (fun f => (HoPoint.arrow m).map f)
      ((forget σ s).naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op)).trans ?_)
    refine (HoArrow.map_map _ _ _).symm.trans ((congrArg (HoArrow.map _) hm).trans ?_)
    refine (id_map_arrow (hZ := h.row (op ⦋2⦌)) (h.isPinned.segal 1) _ ⟨_⟩).trans ?_
    refine congrArg HoArrow.id (Eq.trans ?_ hv)
    exact (congrArg (fun z ↦ levelMap (shiftHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ v)) z)
      (triangleOf_self θ)).trans (congrArg (levelMap · θ) (shiftHom_const_eq v))
  exact map_ends_eq (verticalFunctor φ (isSegalSpace_space h s (op ⦋0⦌)) hL)
    (endFunctor_trianglePoint_zero h h01 hi) (endFunctor_trianglePoint_one h h01 h12 hi)
    (vertical_comp_horizontal (hY₀ := isSegalSpace_space h s (op ⦋0⦌)) (hL := hL) φ m)
    (hend 0 rfl (endFunctor_trianglePoint_zero h h01 hi) hp₀)
    (hend 1 rfl (endFunctor_trianglePoint_one h h01 h12 hi) hp₁)

include hk in
/-- The arrow over a square is that of its cell. -/
theorem edgeHom_comp_pointIso :
    HoPoint.edgeHom (q := ⟨edgeTarget ((space σ s) _⦋0⦌) x⟩) x hx rfl ≫
        (pointIso h _ (markAt_start h ho G) (forgetFunctor_end h x hk ht)).hom =
      (pointIso h _ (markAt_edgeOf (by decide : (0 : Fin 3) ≤ 2) hi) hp₁).hom ≫
        cellLift h _ (markAt_start h ho G) (HoPoint.edgeHom (p := ⟨_⟩) (q := ⟨_⟩) k hs ht) := by
  refine (bijective_forgetFunctor_map s h _ _).1 (HoPoint.arrow_injective ?_)
  rw [Functor.map_comp, Functor.map_comp, forgetFunctor_map_pointIso,
    forgetFunctor_map_pointIso, forgetFunctor_map_cellLift, eqToHom_trans_assoc,
    HoPoint.arrow_eqToHom_comp_comp_eqToHom, HoPoint.arrow_edgeHom]
  rw [HoPoint.arrow_comp_eqToHom]
  refine (HoPoint.arrow_map (hZ' := h.isPinned.segal 1) _ _).trans ?_
  refine (congrArg (HoArrow.map _) (HoPoint.arrow_edgeHom _ _ _)).trans ?_
  exact (HoArrow.map_ofEdge _ _).trans (congrArg HoArrow.ofEdge hk)

/-- The object over the first side is that of the 1-morphism. -/
theorem pointIso_comp_cellLift :
    (pointIso h _ (markAt_start h ho F) (forgetFunctor_start h t hθ e₀₁)).hom =
      (pointIso h _ (markAt_edgeOf (by decide : (0 : Fin 3) ≤ 1) hi) hp₀).hom ≫
        cellLift h _ (markAt_start h ho F) (eqToHom (congrArg HoPoint.mk e₀₁)) := by
  refine (bijective_forgetFunctor_map s h _ _).1 ?_
  rw [Functor.map_comp, forgetFunctor_map_pointIso, forgetFunctor_map_pointIso,
    forgetFunctor_map_cellLift]
  simp

include hpath in
/-- **The arrow of a box.** The horizontal arrow of a point over a triangle followed by the
vertical one of an edge over a square on its long side is, moved along the isomorphisms over the
identities, the image of the lax triangle of the box (in the form of `realise_map_homMk`). -/
theorem horizontalArrow_comp_edgeHom :
    horizontalArrowOf (φ := φ) hL (⟨t⟩ : HoPoint (isSegalSpace_space h s (op ⦋1⦌)))
          (a := ⟨levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) t⟩)
          (b := ⟨levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) t⟩) rfl rfl ≫
        (verticalFunctor φ (isSegalSpace_space h s (op ⦋0⦌)) hL).map
          (HoPoint.edgeHom (q := ⟨edgeTarget ((space σ s) _⦋0⦌) x⟩) x hx rfl) ≫
        (verticalFunctor φ (isSegalSpace_space h s (op ⦋0⦌)) hL).map
          (pointIso h _ (markAt_start h ho G) (forgetFunctor_end h x hk ht)).hom =
      (verticalFunctor φ (isSegalSpace_space h s (op ⦋0⦌)) hL).map
          (pointIso h _ (markAt_start h ho F) (forgetFunctor_start h t hθ e₀₁)).hom ≫
        composeArrow h hL φ ho F g ≫
          cellArrow h hL φ (markAt_start h ho (compArr F g)) (markAt_start h ho G)
            (triangleValue (h := h) (ω := θ) (i := 0) (j := 1) (k := 2) (by decide) (by decide)
              (eqToHom (congrArg HoPoint.mk e₀₁)) (eqToHom (congrArg HoPoint.mk e₁₂))
              (HoPoint.edgeHom (p := ⟨_⟩) (q := ⟨_⟩) k hs ht)) := by
  have h01 : (0 : Fin 3) ≤ 1 := by decide
  have h12 : (1 : Fin 3) ≤ 2 := by decide
  have hi : markAt σ θ 0 = s :=
    (markAt_eq_of_cell h01 (eqToHom (congrArg HoPoint.mk e₀₁))).1.trans ho
  have hp₀ : (forgetFunctor h s).obj ⟨levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) t⟩ =
      ⟨edgeOf W θ 0 1⟩ := congrArg HoPoint.mk (forget_levelMap_eq (s := s) t hθ 0)
  have hp₁ : (forgetFunctor h s).obj ⟨levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) t⟩ =
      ⟨edgeOf W θ 0 2⟩ := congrArg HoPoint.mk (forget_levelMap_eq (s := s) t hθ 1)
  have hb := bracket_comp_triangleValue (F := F) (g := g) (F' := G) (ω := θ) h01 h12
    (eqToHom (congrArg HoPoint.mk e₀₁)) (eqToHom (congrArg HoPoint.mk e₁₂))
    (HoPoint.edgeHom (p := ⟨_⟩) (q := ⟨_⟩) k hs ht)
  exact map_box_eq _ (edgeHom_comp_pointIso h ho t x hx hk hs ht hi hp₁)
    (pointIso_comp_cellLift h ho t hθ e₀₁ hi hp₀)
    (horizontalArrowOf_comp_pointIso h hL φ t hθ hi hp₀ hp₁)
    (cellArrow_comp_composeArrow h hL φ hpath ho (f := F) (g := g) h01 h12 hi
      (eqToHom (congrArg HoPoint.mk e₀₁)) (eqToHom (congrArg HoPoint.mk e₁₂)))
    ((cellArrow_comp h hL φ _ _ _ _ _).trans (congrArg (cellArrow h hL φ _ _) hb))
    rfl

end FusionFieldTheory.MarkedDecalage
