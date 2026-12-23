import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.HomBridge
import Canon.FusionFieldTheory.Proofs.Converse.PinnedInclusion
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.FillerClasses
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.Rows

/-!
# Homotopy fibres over the rows of one element

A space over some vertices, as the arrows between given objects are, maps into the fillers over
the rows of an element with these vertices, naturally and carrying points to values.

## Main definitions

* `HigherFusion.fillersAt i μ w ι π`: the map into the fillers at an element.

## Main results

* `HigherFusion.fillersAt_naturality`, `fillersAt_point`, `exists_fillersAt_eq`
* `HigherFusion.isComponentInclusion_fillersAt`, `isComponentInclusion_familyLift`,
  `isComponentInclusion_pairs`, `isComponentInclusion_triples`
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat CobordismLow.DualLink

noncomputable section

namespace HigherFusion

variable {n : ℕ} (i : Fin n) {W : NUpleSimplicialSpace.{0} n}
  {S : (Fin n → SimplexCategory)ᵒᵖ ⥤ Type} (μ : S ⋙ discrete ⟶ W)
  {K K' : Fin n → SimplexCategory} {L L' C C' : SSet.{0}} (w : S.obj (op K))
  {ι : L ⟶ W.obj (op K)} {f : L ⟶ C} {g : Δ[0] ⟶ C}
  {π : Fin ((K i).len + 1) → (C ⟶ W.obj (op ((rowIndex i).obj K)))}
  (hf : ∀ v, f ≫ π v = ι ≫ W.map (rowVertex i K v).op)
  (hg : ∀ v, g ≫ π v = SSet.const ((W.map (rowVertex i K v).op).app (op ⦋0⦌)
    ((μ.app (op K)).app (op ⦋0⦌) w)))

/-- The map from a space over the vertices into the fillers at an element. -/
def fillersAt : hoPullback f g ⟶ (fillers (rowsMap i W) μ).obj (op K) :=
  hoPullback.map ι (SSet.const (X := Δ[0]) (Y := (S ⋙ discrete).obj (op K)) w)
    (vertexPower.lift (op (K i)) π)
    (vertexPower.hom_ext (a := op (K i)) fun v => hf v)
    (vertexPower.hom_ext (a := op (K i)) fun v =>
      (hg v).trans (((congrArg (· ≫ W.map (rowVertex i K v).op)
        (SSet.const_comp (Z := W.obj (op K)) _ (μ.app (op K)))).trans
          (SSet.const_comp _ _)).symm))

/-- **The map is natural in the element.** -/
theorem fillersAt_naturality (u : K' ⟶ K) {ι' : L' ⟶ W.obj (op K')} {f' : L' ⟶ C'}
    {g' : Δ[0] ⟶ C'} {π' : Fin ((K' i).len + 1) → (C' ⟶ W.obj (op ((rowIndex i).obj K')))}
    (w' : S.obj (op K')) (hw : S.map u.op w = w')
    (hf' : ∀ v, f' ≫ π' v = ι' ≫ W.map (rowVertex i K' v).op)
    (hg' : ∀ v, g' ≫ π' v = SSet.const ((W.map (rowVertex i K' v).op).app (op ⦋0⦌)
      ((μ.app (op K')).app (op ⦋0⦌) w')))
    (α : L ⟶ L') (γ : C ⟶ C') (hα : α ≫ ι' = ι ≫ W.map u.op)
    (hγ : ∀ v, γ ≫ π' v = π ((u i).toOrderHom v) ≫ W.map ((rowIndex i).map u).op)
    (hα' : f ≫ γ = α ≫ f') (hγ' : g ≫ γ = 𝟙 _ ≫ g') :
    hoPullback.map α (𝟙 _) γ hα' hγ' ≫ fillersAt i μ w' hf' hg' =
      fillersAt i μ w hf hg ≫ (fillers (rowsMap i W) μ).map u.op := by
  subst hw
  refine (hoPullback.map_comp _ _ _ _ _ _ _ _ _ _).trans (Eq.trans ?_
    (hoPullback.map_comp _ _ _ _ _ _ _ _
      (NatTrans.naturality (rowsMap i W) u.op).symm
      (NatTrans.naturality (μ ≫ rowsMap i W) u.op).symm).symm)
  refine hoPullback.hom_ext ?_ ?_ ?_
  · rw [hoPullback.map_fst, hoPullback.map_fst]
    exact congrArg (hoPullback.fst f g ≫ ·) hα
  · rw [hoPullback.map_snd, hoPullback.map_snd]
    exact congrArg (hoPullback.snd f g ≫ ·) ((Category.id_comp _).trans
      (SSet.const_comp (Y := (S ⋙ discrete).obj (op K)) w ((S ⋙ discrete).map u.op)).symm)
  · rw [hoPullback.map_path, hoPullback.map_path]
    exact congrArg (fun t => hoPullback.path f g ≫ (ihom Δ[1]).map t)
      (vertexPower.hom_ext (a := op (K' i)) fun v => hγ v)

/-- A point over the vertices of an element goes to the value of a map with the same rows. -/
theorem fillersAt_point (ν : S ⋙ discrete ⟶ W) (hν : μ ≫ rowsMap i W = ν ≫ rowsMap i W)
    (x : L _⦋0⦌) (hx : ι.app (op ⦋0⦌) x = (ν.app (op K)).app (op ⦋0⦌) w)
    (e : (SSet.const x : Δ[0] ⟶ L) ≫ f = 𝟙 _ ≫ g) :
    (fillersAt i μ w hf hg).app (op ⦋0⦌) (SSet.yonedaEquiv (hoPullback.lift e)) =
      ((fillerLift (rowsMap i W) μ ν hν).app (op K)).app (op ⦋0⦌) w := by
  refine (SSet.yonedaEquiv_comp _ _).symm.trans ((congrArg SSet.yonedaEquiv
    (hoPullback.lift_map e _ _ _ _ _)).trans ?_)
  refine Eq.trans (congrArg SSet.yonedaEquiv ?_) (SSet.yonedaEquiv_const _)
  have h : ν.app (op K) ≫ (rowsMap i W).app (op K) =
      𝟙 _ ≫ (μ ≫ rowsMap i W).app (op K) := by
    rw [Category.id_comp, ← NatTrans.comp_app, hν]
  refine Eq.trans ?_ (SSet.const_comp (Y := (S ⋙ discrete).obj (op K)) w
    ((fillerLift (rowsMap i W) μ ν hν).app (op K)))
  refine Eq.trans ?_ (hoPullback.comp_lift h (SSet.const (Y := (S ⋙ discrete).obj (op K)) w)).symm
  refine hoPullback.lift_congr _ ?_ ?_
  · exact (SSet.const_comp _ _).trans
      ((congrArg SSet.const hx).trans (SSet.const_comp _ _).symm)
  · exact (Category.id_comp _).trans (Category.comp_id _).symm

/-- A value with the same rows comes from a space over the vertices, if from the space itself. -/
theorem exists_fillersAt_eq (hπ : IsComponentInclusion (vertexPower.lift (op (K i)) π))
    (ν : S ⋙ discrete ⟶ W) (hν : μ ≫ rowsMap i W = ν ≫ rowsMap i W)
    (hx : (ν.app (op K)).app (op ⦋0⦌) w ∈ Set.range (ι.app (op ⦋0⦌))) :
    ∃ v, (fillersAt i μ w hf hg).app (op ⦋0⦌) v =
      ((fillerLift (rowsMap i W) μ ν hν).app (op K)).app (op ⦋0⦌) w := by
  obtain ⟨x, hx⟩ := hx
  have := hπ.mono
  refine ⟨_, fillersAt_point i μ w hf hg ν hν x hx ?_⟩
  rw [← cancel_mono (vertexPower.lift (op (K i)) π)]
  refine vertexPower.hom_ext (a := op (K i)) fun v => ?_
  refine Eq.trans ?_ ((congrArg (𝟙 (Δ[0] : SSet.{0}) ≫ ·) (hg v)).trans
    (Category.id_comp _)).symm
  refine ((congrArg ((SSet.const x : Δ[0] ⟶ L) ≫ ·) (hf v)).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ W.map (rowVertex i K v).op)
    (SSet.const_comp _ _)).trans ((SSet.const_comp _ _).trans (congrArg SSet.const ?_)))
  rw [hx]
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app
    (congrArg (· ≫ vertexPower.π (op (K i)) _ v) (NatTrans.congr_app hν (op K))) (op ⦋0⦌)) w).symm

/-- The map is onto a union of components if its parts are. -/
theorem isComponentInclusion_fillersAt (hι : IsComponentInclusion ι)
    (hπ : IsComponentInclusion (vertexPower.lift (op (K i)) π)) :
    IsComponentInclusion (fillersAt i μ w hf hg) :=
  IsComponentInclusion.hoPullback_map hι
    (FusionFieldTheory.Dualizable.isComponentInclusion_const_discrete w) hπ _ _

/-- Unions of components in the places of a family form one in the family. -/
theorem isComponentInclusion_familyLift {a : ℕ} {C A Z : SSet.{0}} {pr : Fin (a + 1) → (C ⟶ A)}
    (hC : IsComponentInclusion (vertexPower.lift (op ⦋a⦌) pr)) {k : Fin (a + 1) → (A ⟶ Z)}
    (hk : ∀ v, IsComponentInclusion (k v)) :
    IsComponentInclusion (vertexPower.lift (op ⦋a⦌) fun v => pr v ≫ k v) where
  injective l := fun _ _ h =>
    hC.injective l (funext fun v : Fin (a + 1) => (hk v).injective l (congrFun h v))
  mem_range := by
    rintro m s v ⟨r, hr⟩
    choose t ht using fun j : Fin (a + 1) =>
      (hk j).mem_range (s j) v ⟨(pr j).app _ r, congrFun hr j⟩
    have hr' : (vertexPower.lift (op ⦋a⦌) pr).app _ r =
        ((vertexPower.obj (op ⦋a⦌)).obj A).map v.op t := by
      refine funext fun j : Fin (a + 1) => (hk j).injective _ ?_
      refine ((congrFun hr j :)).trans ?_
      exact (congrArg (fun z => Z.map v.op z) (ht j).symm).trans
        (ConcreteCategory.congr_hom ((k j).naturality _) (t j)).symm
    obtain ⟨q, hq⟩ := hC.mem_range t v ⟨r, hr'⟩
    exact ⟨q, funext fun j : Fin (a + 1) =>
      (congrArg ((k j).app _) (congrFun hq j :)).trans (ht j)⟩

/-- The pairs are the families of two. -/
theorem isComponentInclusion_pairs (A : SSet.{0}) :
    IsComponentInclusion (vertexPower.lift (op ⦋1⦌)
      (![fst A A, snd A A] : Fin 2 → (A ⊗ A ⟶ A))) where
  injective l := fun x y h => Prod.ext (congrFun h (0 : Fin 2)) (congrFun h (1 : Fin 2))
  mem_range := fun {m} s _ _ =>
    ⟨(s (0 : Fin 2), s (1 : Fin 2)), funext fun j : Fin 2 => by fin_cases j <;> rfl⟩

/-- The triples are the families of three. -/
theorem isComponentInclusion_triples (A : SSet.{0}) :
    IsComponentInclusion (vertexPower.lift (op ⦋2⦌)
      (![fst A (A ⊗ A), snd A (A ⊗ A) ≫ fst A A, snd A (A ⊗ A) ≫ snd A A] :
        Fin 3 → (A ⊗ (A ⊗ A) ⟶ A))) where
  injective l := fun x y h => Prod.ext (congrFun h (0 : Fin 3))
    (Prod.ext (congrFun h (1 : Fin 3)) (congrFun h (2 : Fin 3)))
  mem_range := fun {m} s _ _ =>
    ⟨(s (0 : Fin 3), s (1 : Fin 3), s (2 : Fin 3)),
      funext fun j : Fin 3 => by fin_cases j <;> rfl⟩

end HigherFusion
