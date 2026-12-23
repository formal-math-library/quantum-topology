import Canon.CobordismGeneral.DualPart.Proofs.CellsLevels
import Canon.CobordismGeneral.Values.Proofs.CapGood.HoPullbackFibration
import Canon.Lemmas.HigherCat.HoPullbackPi
import Canon.Lemmas.HigherCat.KanEdge
import Canon.Other.Proofs.Lemmas.HigherCategory.KanExtensionProperty
import Canon.Lemmas.HigherCat.SegalInverse
import Canon.TensorCat.TC.Presentation

/-!
# Lifting cells to spaces of arrows over a given lift of a face

In a complete fold Segal space the levels of a space of arrows are the homotopy pullbacks of
those of all arrows along any face: a cell of arrows whose face lies in the component of an arrow
between two given objects lifts to that space over this arrow, and a cell there whose image is
degenerate up to a path is degenerate up to a path.

## Main results

* `HigherFusion.exists_homSpace_point_over`: lifts over a given lift of a face.
* `HigherFusion.π₀_mk_eq_degenerate`: degeneracy is reflected.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HomotopicalAlgebra SSet.modelCategoryQuillen
open HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace TensorCat

noncomputable section

namespace HigherFusion

section Cospan

variable {A B C A' C' : SSet.{u}} {f : A ⟶ C} {g : B ⟶ C} {f' : A' ⟶ C'} {g' : B ⟶ C'}
  {α : A ⟶ A'} {γ : C ⟶ C'} {hf : f ≫ γ = α ≫ f'} {hg : g ≫ γ = 𝟙 B ≫ g'}

/-- A point over a point of the pulled back factor, when changing only the base is bijective on
components. -/
theorem exists_hoPullback_point_over (e : A _⦋0⦌) (a : (hoPullback f' g') _⦋0⦌)
    (h : (hoPullback.fst f' g').app (op ⦋0⦌) a = α.app (op ⦋0⦌) e)
    (hb : Function.Surjective (SSet.mapπ₀ (hoPullback.map (f' := f ≫ γ) (g' := g') (𝟙 A) (𝟙 B) γ
      (Category.id_comp _).symm hg))) :
    ∃ t : (hoPullback f g) _⦋0⦌,
      SSet.π₀.mk ((hoPullback.fst f g).app (op ⦋0⦌) t) = SSet.π₀.mk e ∧
        SSet.π₀.mk ((hoPullback.map α (𝟙 B) γ hf hg).app (op ⦋0⦌) t) = SSet.π₀.mk a := by
  let φ : Δ[0] ⟶ hoPullback f' g' := SSet.const a
  have hfst : φ ≫ hoPullback.fst f' g' = SSet.const e ≫ α :=
    ((SSet.const_comp _ _).trans (congrArg SSet.const h)).trans (SSet.const_comp _ _).symm
  let P : Δ[0] ⟶ hoPullback (f ≫ γ) g' :=
    hoPullback.mk (SSet.const e) (φ ≫ hoPullback.snd f' g') (φ ≫ hoPullback.path f' g')
      (by rw [Category.assoc, ← hoPullback.condition₀, reassoc_of% hfst, hf])
      (by rw [Category.assoc, Category.assoc, ← hoPullback.condition₁])
  let T : hoPullback (f ≫ γ) g' ⟶ hoPullback f' g' :=
    hoPullback.map α (𝟙 B) (𝟙 C') (by rw [Category.comp_id, hf]) (by simp)
  have hP : P ≫ T = φ := by
    refine hoPullback.hom_ext ?_ ?_ ?_
    · simp [P, T, hfst]
    · simp [P, T]
    · simp [P, T]
  obtain ⟨c, hc⟩ := hb (SSet.π₀.mk (SSet.yonedaEquiv P))
  obtain ⟨t, rfl⟩ := SSet.π₀.mk_surjective c
  have hc' := (SSet.mapπ₀_mk _ _).symm.trans hc
  refine ⟨t, ?_, ?_⟩
  · have := π₀_mk_app_eq (hoPullback.fst (f ≫ γ) g') hc'
    rw [← SSet.yonedaEquiv_comp, hoPullback.mk_fst, SSet.yonedaEquiv_const] at this
    refine Eq.trans ?_ this
    refine congrArg SSet.π₀.mk ?_
    have hm : hoPullback.map (f' := f ≫ γ) (g' := g') (𝟙 A) (𝟙 B) γ (Category.id_comp _).symm hg ≫
        hoPullback.fst _ _ = hoPullback.fst f g :=
      (hoPullback.map_fst _ _ _ _ _).trans (Category.comp_id _)
    rw [← hm]
    rfl
  · have := π₀_mk_app_eq T hc'
    rw [← SSet.yonedaEquiv_comp, hP, SSet.yonedaEquiv_const] at this
    refine Eq.trans ?_ this
    refine congrArg SSet.π₀.mk ?_
    have hm : hoPullback.map (f' := f ≫ γ) (g' := g') (𝟙 A) (𝟙 B) γ (Category.id_comp _).symm hg ≫
        T = hoPullback.map α (𝟙 B) γ hf hg := by
      refine (hoPullback.map_comp _ _ _ _ _ _ _ _ _ _).trans ?_
      simp
    rw [← hm]
    rfl

/-- A point over a point in the image of a section is the image of its projection under it, when
changing only the base is injective on components. -/
theorem π₀_mk_eq_section (σ : A' ⟶ A) (δ : C' ⟶ C) (hσ : σ ≫ α = 𝟙 A') (hδ : δ ≫ γ = 𝟙 C')
    (hf' : f' ≫ δ = σ ≫ f) (hg' : g' ≫ δ = 𝟙 B ≫ g) (t : (hoPullback f g) _⦋0⦌) (w : A' _⦋0⦌)
    (h : (hoPullback.fst f g).app (op ⦋0⦌) t = σ.app (op ⦋0⦌) w)
    (hb : Function.Injective (SSet.mapπ₀ (hoPullback.map (f' := f ≫ γ) (g' := g') (𝟙 A) (𝟙 B) γ
      (Category.id_comp _).symm hg))) :
    SSet.π₀.mk t = SSet.π₀.mk ((hoPullback.map σ (𝟙 B) δ hf' hg').app (op ⦋0⦌)
      ((hoPullback.map α (𝟙 B) γ hf hg).app (op ⦋0⦌) t)) := by
  let ψ : Δ[0] ⟶ hoPullback f g := SSet.const t
  have hfst : ψ ≫ hoPullback.fst f g = SSet.const w ≫ σ :=
    ((SSet.const_comp _ _).trans (congrArg SSet.const h)).trans (SSet.const_comp _ _).symm
  let T : hoPullback f g ⟶ hoPullback (f ≫ γ) g' :=
    hoPullback.map (𝟙 A) (𝟙 B) γ (Category.id_comp _).symm hg
  have hT : ψ ≫ T =
      (ψ ≫ hoPullback.map α (𝟙 B) γ hf hg ≫ hoPullback.map σ (𝟙 B) δ hf' hg') ≫ T := by
    refine hoPullback.hom_ext ?_ ?_ ?_
    · simp [T, reassoc_of% hfst, hfst, reassoc_of% hσ]
    · simp [T]
    · simp only [T, Category.assoc, hoPullback.map_path, hoPullback.map_path_assoc,
        ← Functor.map_comp, hδ, Category.comp_id]
  refine hb ((SSet.mapπ₀_mk _ _).trans (Eq.trans ?_ (SSet.mapπ₀_mk _ _).symm))
  refine congrArg SSet.π₀.mk ?_
  have := congrArg SSet.yonedaEquiv hT
  simp only [SSet.yonedaEquiv_comp, ψ, SSet.yonedaEquiv_const] at this
  exact this

end Cospan

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 1)} (hX : IsCompleteNFoldSegal X)
  {x y : X.Obj} {K K' : Fin n → SimplexCategory}

/-- The ends of the objects are natural. -/
theorem lift_objPoint_comp_map (v : K' ⟶ K) :
    (lift (X.objPoint x) (X.objPoint y)).app (op K) ≫
        (X.curry _⦋0⦌ ⊗ X.curry _⦋0⦌).map v.op =
      𝟙 _ ≫ (lift (X.objPoint x) (X.objPoint y)).app (op K') :=
  ((lift (X.objPoint x) (X.objPoint y)).naturality v.op).symm

include hX in
/-- Changing only the base along a map of indices is bijective on components. -/
theorem bijective_baseChange (v : K' ⟶ K) :
    Function.Bijective (SSet.mapπ₀ (hoPullback.map
      (f := (lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
        (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).app (op K))
      (g := (lift (X.objPoint x) (X.objPoint y)).app (op K))
      (f' := (lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
        (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).app (op K) ≫
          (X.curry _⦋0⦌ ⊗ X.curry _⦋0⦌).map v.op)
      (g' := (lift (X.objPoint x) (X.objPoint y)).app (op K'))
      (𝟙 _) (𝟙 _) ((X.curry _⦋0⦌ ⊗ X.curry _⦋0⦌).map v.op) (Category.id_comp _).symm
      (lift_objPoint_comp_map v))) := by
  have hK₁ : SSet.KanComplex ((X.curry _⦋1⦌).obj (op K)) := hX.2.1 _
  have hK₀ : ∀ J : Fin n → SimplexCategory, SSet.KanComplex ((X.curry _⦋0⦌).obj (op J)) :=
    fun _ => hX.2.1 _
  have hK : ∀ J : Fin n → SimplexCategory,
      SSet.KanComplex ((X.curry _⦋0⦌ ⊗ X.curry _⦋0⦌).obj (op J)) := fun J =>
    have := hK₀ J
    kanComplex_tensor ((X.curry _⦋0⦌).obj (op J)) ((X.curry _⦋0⦌).obj (op J))
  have := hK K
  have := hK K'
  have : SSet.KanComplex ((X.curry _⦋0⦌).obj (op K) ⊗ (X.curry _⦋0⦌).obj (op K)) := hK K
  have : SSet.KanComplex ((X.curry _⦋0⦌).obj (op K') ⊗ (X.curry _⦋0⦌).obj (op K')) := hK K'
  have := hK₀ K
  have := hK₀ K'
  have : SSet.KanComplex (((Functor.const (Fin n → SimplexCategory)ᵒᵖ).obj
      (Δ[0] : SSet.{u})).obj (op K)) := kanComplex_stdSimplex_zero
  have : SSet.KanComplex (((Functor.const (Fin n → SimplexCategory)ᵒᵖ).obj
      (Δ[0] : SSet.{u})).obj (op K')) := kanComplex_stdSimplex_zero
  have he : IsWeakEquivalence ((X.curry _⦋0⦌).map v.op) :=
    CobordismGeneral.DualPart.isWeakEquivalence_map_of_globular (hX.1.2 0)
      ((consFunctor n).map ((𝟙 ⦋0⦌, v) : (⦋0⦌, K') ⟶ (⦋0⦌, K)))
      (fun m hm => absurd hm (Fin.not_lt_zero m)) rfl rfl
  exact (isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (isWeakEquivalence_id _)
    (isWeakEquivalence_id _) (isWeakEquivalence_tensorHom_of_kanComplex he he)
    _ _).bijective_mapπ₀

include hX in
/-- A point of a space of arrows moves to one over any point in the component of its image. -/
theorem exists_π₀_mk_eq_over (t : ((X.homSpace x y).obj (op K)) _⦋0⦌)
    {e : ((X.curry _⦋1⦌).obj (op K)) _⦋0⦌}
    (h : SSet.π₀.mk (((TCPresentation.homSpaceArrow X x y).app (op K)).app (op ⦋0⦌) t) =
      SSet.π₀.mk e) :
    ∃ t' : ((X.homSpace x y).obj (op K)) _⦋0⦌,
      ((TCPresentation.homSpaceArrow X x y).app (op K)).app (op ⦋0⦌) t' = e ∧
        SSet.π₀.mk t = SSet.π₀.mk t' := by
  have : SSet.KanComplex ((X.curry _⦋0⦌).obj (op K)) := hX.2.1 _
  have : SSet.KanComplex ((X.curry _⦋0⦌ ⊗ X.curry _⦋0⦌).obj (op K)) :=
    kanComplex_tensor ((X.curry _⦋0⦌).obj (op K)) ((X.curry _⦋0⦌).obj (op K))
  have : SSet.KanComplex (((Functor.const (Fin n → SimplexCategory)ᵒᵖ).obj
      (Δ[0] : SSet.{u})).obj (op K)) := kanComplex_stdSimplex_zero
  have : Fibration ((TCPresentation.homSpaceArrow X x y).app (op K)) :=
    fibration_hoPullback_fst _ _
  have : SSet.KanComplex ((X.curry _⦋1⦌).obj (op K)) := hX.2.1 _
  obtain ⟨γ⟩ := nonempty_edge_of_π₀_mk_eq _ h
  obtain ⟨l, hl, hlγ⟩ :=
    Canon.exists_lift_edge ((TCPresentation.homSpaceArrow X x y).app (op K)) t 1 γ.edge γ.src_eq
  refine ⟨((X.homSpace x y).obj (op K)).δ 0 l, ?_, ?_⟩
  · exact (SSet.δ_naturality_apply _ 0 l).trans ((congrArg _ hlγ).trans γ.tgt_eq)
  · exact SSet.π₀.sound (SSet.Edge.mk (X := (X.homSpace x y).obj (op K)) l hl rfl)

include hX in
/-- **A cell of arrows lifts over a given lift of a face.** -/
theorem exists_homSpace_point_over (v : K' ⟶ K) (e : ((X.curry _⦋1⦌).obj (op K)) _⦋0⦌)
    (a : ((X.homSpace x y).obj (op K')) _⦋0⦌)
    (h : SSet.π₀.mk (((TCPresentation.homSpaceArrow X x y).app (op K')).app (op ⦋0⦌) a) =
      SSet.π₀.mk (((X.curry _⦋1⦌).map v.op).app (op ⦋0⦌) e)) :
    ∃ t : ((X.homSpace x y).obj (op K)) _⦋0⦌,
      SSet.π₀.mk (((TCPresentation.homSpaceArrow X x y).app (op K)).app (op ⦋0⦌) t) =
          SSet.π₀.mk e ∧
        SSet.π₀.mk (((X.homSpace x y).map v.op).app (op ⦋0⦌) t) = SSet.π₀.mk a := by
  obtain ⟨a', ha', haa'⟩ := exists_π₀_mk_eq_over hX a h
  obtain ⟨t, h₁, h₂⟩ := exists_hoPullback_point_over (α := (X.curry _⦋1⦌).map v.op)
    (hf := ((lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
      (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).naturality v.op).symm) e a' ha'
    (bijective_baseChange hX v).2
  exact ⟨t, h₁, h₂.trans haa'.symm⟩

include hX in
/-- **Degeneracy is reflected.** A cell of a space of arrows whose image among all arrows is, up
to a path, pulled back along a retraction of a face is the pullback of that face up to a path. -/
theorem π₀_mk_eq_degenerate (v : K' ⟶ K) (r : K ⟶ K') (hvr : v ≫ r = 𝟙 K')
    (t : ((X.homSpace x y).obj (op K)) _⦋0⦌) (w : ((X.curry _⦋1⦌).obj (op K')) _⦋0⦌)
    (h : SSet.π₀.mk (((TCPresentation.homSpaceArrow X x y).app (op K)).app (op ⦋0⦌) t) =
      SSet.π₀.mk (((X.curry _⦋1⦌).map r.op).app (op ⦋0⦌) w)) :
    SSet.π₀.mk t = SSet.π₀.mk (((X.homSpace x y).map r.op).app (op ⦋0⦌)
      (((X.homSpace x y).map v.op).app (op ⦋0⦌) t)) := by
  obtain ⟨t', ht', htt'⟩ := exists_π₀_mk_eq_over hX t h
  refine htt'.trans (Eq.trans ?_ (π₀_mk_app_eq ((X.homSpace x y).map r.op)
    (π₀_mk_app_eq ((X.homSpace x y).map v.op) htt'.symm)))
  have hid : ∀ Z : (Fin n → SimplexCategory)ᵒᵖ ⥤ SSet.{u}, Z.map r.op ≫ Z.map v.op = 𝟙 _ :=
    fun Z => by rw [← Z.map_comp, ← op_comp, hvr, op_id, Z.map_id]
  have hnat : ∀ {J J' : Fin n → SimplexCategory} (u : J ⟶ J'), _ = _ := fun u =>
    ((lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
      (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).naturality u.op).symm
  exact π₀_mk_eq_section (hf := hnat v) ((X.curry _⦋1⦌).map r.op)
    ((X.curry _⦋0⦌ ⊗ X.curry _⦋0⦌).map r.op) (hid _) (hid _) (hnat r) (lift_objPoint_comp_map r)
    t' w ht' (bijective_baseChange hX v).1

end HigherFusion
