/-
The circle at the lower end of an annulus sees all states on the bounding circle.
-/
import Canon.Lemmas.CircleCore.States.SpaceSpans
import Canon.Lemmas.CircleCore.States.StateRecovery
import Canon.Lemmas.CircleCore.Uniqueness.PlanarStates

/-!
# States below annuli

A planar surface with one hole need not be regular, so that states below it may differ from those on
the bounding circle. But below it there is another surface such that both together are an identity
up to a path. So functors of states on the bounding circle that agree on states below an annulus
agree.

## Main definitions and results

* `AdditionalLemmas.CircleCore.HasUnitPaths`: paths of surfaces with the unit at both sides.
* `AdditionalLemmas.CircleCore.exists_edge_trans`: they can be composed.
* `AdditionalLemmas.CircleCore.nonempty_iso_of_isOver`: annuli see all states.
-/

open CategoryTheory Simplicial Opposite HigherBord HigherCat HigherCat.NUpleSimplicialSpace
  HigherFusion
open Published3 (IsInjectivelyFibrant)
open scoped Prod

noncomputable section

namespace AdditionalLemmas.CircleCore

open SpaceSpan (hoSquare)

section Paths

universe u

variable {n : ℕ} {R : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)} {m : SegalGamma} {a : ℕ}
  {s s' s'' : ((grids R).obj (m, op ⦋1⦌, op ⦋a⦌)).Obj}

/-- The path `γ` of surfaces has the unit at both sides. -/
def HasUnitPaths (γ : SSet.Edge s s') : Prop :=
  ∀ i : Fin 2, ((gridsMap (𝟙 m) (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) (𝟙 _)).app _).app _ γ.edge ∈
    (unitCells R _ _).obj _

/-- **Paths with the unit at both sides can be composed.** -/
theorem exists_edge_trans (h₀ : ∀ K L, Nonempty (Unique (((R.obj (0 : ℕ)).obj K).obj L)))
    (hR : IsInjectivelyFibrant (Functor.uncurry.obj R)) (hs : HasUnitSides h₀ s)
    (hs' : HasUnitSides h₀ s') (hs'' : HasUnitSides h₀ s'') {γ : SSet.Edge s s'}
    {γ' : SSet.Edge s' s''} (hγ : HasUnitPaths γ) (hγ' : HasUnitPaths γ') :
    ∃ γ'' : SSet.Edge s s'', HasUnitPaths γ'' := by
  have : SSet.KanComplex (((loopCells R m).curry.obj (op ⦋a⦌)).obj (op (zeroIndex n))) :=
    kanComplex_obj (isInjectivelyFibrant_loopLevel h₀ hR _) (op ⦋a⦌)
  let key {s s' : ((grids R).obj (m, op ⦋1⦌, op ⦋a⦌)).Obj} (hs : HasUnitSides h₀ s)
      (hs' : HasUnitSides h₀ s') {γ : SSet.Edge s s'} (hγ : HasUnitPaths γ) :
      SSet.Edge (loopObj h₀ hs) (loopObj h₀ hs') :=
    SSet.Edge.mk ⟨γ.edge, fun i => (hasUnitEnd_iff_mem γ.edge i).2 (hγ i)⟩
      (Subtype.ext γ.src_eq) (Subtype.ext γ.tgt_eq)
  obtain ⟨e⟩ := SSet.KanHomotopy.exists_edge_trans (key hs hs' hγ) (key hs' hs'' hγ')
  exact ⟨SSet.Edge.mk e.edge.1 (congrArg Subtype.val e.src_eq) (congrArg Subtype.val e.tgt_eq),
    fun i => (hasUnitEnd_iff_mem e.edge.1 i).1 (e.edge.2 i)⟩

end Paths

variable {R : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}

section Tower

variable {k : ((grids R).obj ((1 : ℕ), op ⦋1⦌, op ⦋2⦌)).Obj}
  {s s' : ((grids R).obj ((1 : ℕ), op ⦋1⦌, op ⦋1⦌)).Obj}
  {c : ((grids R).obj ((1 : ℕ), op ⦋1⦌, op ⦋0⦌)).Obj}

/-- Two levels may be forgotten in any order. -/
theorem fillingsFace_comp {i i' : Fin 3} {j j' : Fin 2}
    (h : objMap (gridsMap (𝟙 _) (𝟙 _) (SimplexCategory.δ i)) k = s)
    (h' : objMap (gridsMap (𝟙 _) (𝟙 _) (SimplexCategory.δ i')) k = s')
    (e : objMap (gridsMap (𝟙 _) (𝟙 _) (SimplexCategory.δ j)) s = c)
    (e' : objMap (gridsMap (𝟙 _) (𝟙 _) (SimplexCategory.δ j')) s' = c)
    (g : rowFace 1 1 (SimplexCategory.δ i.succ).op ≫ rowFace 1 1 (SimplexCategory.δ j.succ).op =
      rowFace 1 1 (SimplexCategory.δ i'.succ).op ≫ rowFace 1 1 (SimplexCategory.δ j'.succ).op :=
        by exact gridObj_hom_ext) :
    fillingsFace i h ≫ fillingsFace j e = fillingsFace i' h' ≫ fillingsFace j' e' := by
  rw [← cancel_mono (fillingsι c)]
  exact congrArg (fillingsι k ≫ ·) (((grids R).map_comp _ _).symm.trans
    ((congrArg (grids R).map g).trans ((grids R).map_comp _ _)))

variable (h₀ : ∀ K L, Nonempty (Unique (((R.obj (0 : ℕ)).obj K).obj L))) (hR : IsStrictTarget R)
  (hk : HasUnitSides h₀ k)
  (h : objMap (gridsMap (𝟙 _) (𝟙 _) (SimplexCategory.δ 0)) k = s)
  (h' : objMap (gridsMap (𝟙 _) (𝟙 _) (SimplexCategory.δ 1)) k = s')
  (e : objMap (gridsMap (𝟙 _) (𝟙 _) (SimplexCategory.δ 0)) s = c)
  (e' : objMap (gridsMap (𝟙 _) (𝟙 _) (SimplexCategory.δ 0)) s' = c)

include hR hk in
/-- States below two surfaces are states below both of them, taken as one. -/
theorem isEquivalence_face_one : (hoCat.map (fillingsFace 1 h')).IsEquivalence := by
  let t := objMap (gridsMap (𝟙 _) (𝟙 _) (SimplexCategory.δ 2)) k
  have ht : objMap (gridsMap (𝟙 _) (𝟙 _) (SimplexCategory.δ 1)) t =
      objMap (gridsMap (𝟙 _) (𝟙 _) (SimplexCategory.δ 1)) s' := by
    rw [← h']
    exact objMap_map_eq k gridObj_hom_ext
  have i₁ : (hoCat.map (fillingsFace 2 (rfl : _ = t))).IsEquivalence :=
    isEquivalence_face_last h₀ hR hk rfl
  have i₂ : (hoCat.map (fillingsFace 1 ht)).IsEquivalence :=
    isEquivalence_face_last h₀ hR (hk.map h₀ (𝟙 _) (SimplexCategory.δ 2)) ht
  have i₃ : (hoCat.map (fillingsFace 1 (rfl : objMap _ s' = _))).IsEquivalence :=
    isEquivalence_face_last h₀ hR (h' ▸ hk.map h₀ (𝟙 _) (SimplexCategory.δ 1)) rfl
  have : (hoCat.map (fillingsFace 1 h') ⋙ hoCat.map (fillingsFace 1 rfl)).IsEquivalence :=
    Functor.isEquivalence_of_iso (hoSquare (fillingsFace_comp h' rfl rfl ht)).symm
  exact Functor.isEquivalence_of_comp_right _ (hoCat.map (fillingsFace 1 rfl))

include hR hk h h' in
/-- **Functors of the states on the upper end** of a surface agree if they do so on states below the
surface, provided the surface together with one below it does not change the states. -/
theorem nonempty_iso_of_tower [(hoCat.map (fillingsFace 0 e')).IsEquivalence] {D : Type*}
    [Category* D] {X Y : hoCat (Fillings c) ⥤ D}
    (i : hoCat.map (fillingsFace 0 e) ⋙ X ≅ hoCat.map (fillingsFace 0 e) ⋙ Y) :
    Nonempty (X ≅ Y) := by
  have := isEquivalence_face_one h₀ hR hk h'
  have j := hoSquare (fillingsFace_comp h' h e' e)
  exact ⟨((Functor.whiskeringLeft _ _ _).obj (hoCat.map (fillingsFace 1 h') ⋙
    hoCat.map (fillingsFace 0 e'))).preimageIso (Functor.isoWhiskerRight j X ≪≫
      Functor.isoWhiskerLeft (hoCat.map (fillingsFace 0 h)) i ≪≫ Functor.isoWhiskerRight j.symm Y)⟩

end Tower

section Annulus

open Discs DiscFamily

/-- Inside a disc there is a smaller one. -/
theorem exists_isInside {G : DiscFamily 1} {d : (ℝ × ℝ) × ℝ × ℝ} (hG : G.discs 0 = {d}) :
    ∃ (F : DiscFamily 1) (d' : (ℝ × ℝ) × ℝ × ℝ), F.discs 0 = {d'} ∧
      IsInside (F.discs 0) (G.discs 0) := by
  have hd : d ∈ G.discs 0 := hG ▸ Finset.mem_singleton_self d
  let d' : (ℝ × ℝ) × ℝ × ℝ := ((16 * d.1.1, 16 * d.1.2), d.2)
  have h (q) (hq : discHeight d' q < 7 / 4) : discHeight d q ≤ -1 / 8 := by
    have : discHeight d' q = 16 * discHeight d q + 15 / 2 := by
      simp only [discHeight, d']
      ring
    linarith
  refine ⟨⟨fun _ => {d'}, fun {β e} he => ?_, fun {β β' e e'} he he' hne => ?_,
    fun {β e} he q hq => ?_⟩, d', rfl, fun e he => ⟨d, hd, ?_⟩⟩
  · obtain rfl := Finset.mem_singleton.1 he
    exact ⟨mul_pos (by norm_num) (G.pos hd).1, mul_pos (by norm_num) (G.pos hd).2⟩
  · exact (hne (Subsingleton.elim _ _) ((Finset.mem_singleton.1 he).trans
      (Finset.mem_singleton.1 he').symm)).elim
  · obtain rfl := Finset.mem_singleton.1 he
    exact G.inside hd q ((h q hq).trans_lt (by norm_num))
  · obtain rfl := Finset.mem_singleton.1 he
    exact h

variable (f : PBordFrGamma 3 3 ⟶ R)

/-- Strict functors keep paths with the unit at both sides. -/
theorem hasUnitPaths_map {z z' : (Bord 1 1).Obj} (γ : SSet.Edge z z')
    (hγ : ∀ i : Fin 2, ((gridsMap (𝟙 _) (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) (𝟙 _)).app _).app _
      γ.edge ∈ (unitCells (PBordFrGamma 3 3) _ _).obj _) :
    HasUnitPaths (γ.map (((gridsHom f).app ((1 : ℕ), op ⦋1⦌, op ⦋1⦌)).app (op (zeroIndex 1)))) :=
  fun i => Set.mem_of_eq_of_mem (congrArg (fun t => (t.app (op (zeroIndex 1))).app _ γ.edge)
    ((gridsHom f).naturality (𝟙 _ ×ₘ (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op ×ₘ 𝟙 (op ⦋1⦌)))).symm
      (unitCells_le_gridsHom f _ _ _ (hγ i))

variable (h₀ : ∀ K L, Nonempty (Unique (((R.obj (0 : ℕ)).obj K).obj L))) (hR : IsStrictTarget R)
  (hS : ∀ m, IsNFoldSegal (R.obj m))

/-- The faces of values. -/
theorem face_gridsHom {a : ℕ} {u : (Bord 1 (a + 1)).Obj} {i : Fin (a + 2)} {c : (Bord 1 a).Obj}
    (h : objMap (gridsMap (𝟙 _) (𝟙 _) (SimplexCategory.δ i)) u = c) :
    objMap (gridsMap (𝟙 _) (𝟙 _) (SimplexCategory.δ i)) (objMap ((gridsHom f).app _) u) =
      objMap ((gridsHom f).app _) c :=
  (objMap_gridsHom_comm f _ u).symm.trans (congrArg _ h)

include h₀ hR hS in
/-- **The circle at the lower end of an annulus sees all states** on the bounding circle. -/
theorem nonempty_iso_of_isOver {G : DiscFamily 1} {d : (ℝ × ℝ) × ℝ × ℝ} (hG : G.discs 0 = {d})
    {b : ℝ} {Z : SurfaceFamily 0} (hZ : IsOver Z G b) {D : Type*} [Category* D]
    {X Y : hoCat (Fill f circle) ⥤ D}
    (i : hoCat.map (Fill.face f 0 Z.face_zero) ⋙ X ≅ hoCat.map (Fill.face f 0 Z.face_zero) ⋙ Y) :
    Nonempty (X ≅ Y) := by
  obtain ⟨F, d', hF, hFG⟩ := exists_isInside hG
  obtain ⟨A, hA⟩ := exists_isOver_slide hF
  obtain ⟨Z₁, hZ₁, γ, hγ⟩ := hA _ (min_le_left A (b - 7 / 4))
  obtain ⟨k, Z', hZ', -, h₁, h, hk⟩ := exists_tower hZ hFG
    (by linarith [min_le_right A (b - 7 / 4)] : min A (b - 7 / 4) + 7 / 4 ≤ b)
  obtain ⟨-, γ', -, -, -, hγ'⟩ := SurfaceFamily.exists_edge hZ'.region
    (hZ₁.discs.trans hZ'.discs.symm) (hZ₁.level.trans hZ'.level.symm)
  have hs {Z : SurfaceFamily 0} {F : DiscFamily 1} {a : ℝ} (h : IsOver Z F a) :
      HasUnitSides h₀ (objMap ((gridsHom f).app _) Z.bordism) := hasUnitSides_gridsHom h₀ f h.isLoop
  have hc : HasUnitSides h₀ (objMap ((gridsHom f).app _) circle) := by
    rw [← face_gridsHom f Z.face_zero]
    exact (hs hZ).map h₀ (𝟙 _) (SimplexCategory.δ 0)
  have hc' := hc.map h₀ (𝟙 _) (SimplexCategory.σ (0 : Fin 1))
  rw [← objMap_gridsHom_comm] at hc'
  obtain ⟨e, he⟩ := exists_edge_trans h₀ hR.fibrant (hs hZ') (hs hZ₁) hc'
    (hasUnitPaths_map f γ' fun i => (hγ' i).2) (hasUnitPaths_map f γ hγ)
  have hF {a : ℕ} {s : (Bord 1 a).Obj} (hs : HasUnitSides h₀ (objMap ((gridsHom f).app _) s)) :=
    kanComplex_obj (isInjectivelyFibrant_fillings_of_hasUnitSides h₀ hR.fibrant hS hs)
  have : (hoCat.map (fillingsFace 0 (face_gridsHom f Z'.face_zero))).IsEquivalence :=
    isEquivalence_hoCat_map_of_target _ (isWeakEquivalence_fillingsFace_zero h₀ hR.fibrant (hS _)
      (hs hZ') hc _ (SSet.Edge.mk e.edge e.src_eq (e.tgt_eq.trans (objMap_gridsHom_comm f _ _))) he)
      (hF (hs hZ')) (hF hc) (isSegalSpace_fillings h₀ hR.fibrant hS hc)
  exact nonempty_iso_of_tower h₀ hR (hasUnitSides_gridsHom h₀ f hk) (face_gridsHom f h)
    (face_gridsHom f h₁) (face_gridsHom f Z.face_zero) (face_gridsHom f Z'.face_zero) i

end Annulus

end AdditionalLemmas.CircleCore

end
