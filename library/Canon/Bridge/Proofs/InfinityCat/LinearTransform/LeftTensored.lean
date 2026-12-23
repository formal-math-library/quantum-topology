import Canon.Bridge.Proofs.InfinityCat.ExteriorProduct.Pairs
import Canon.Bridge.Proofs.InfinityCat.SelfModule.Segal
import Canon.InfinityCat.LeftTensored
import Canon.Lemmas.InfinityCat.TransportCalculus

/-!
# A monoidal infinity-category as left tensored along a monoidal functor

For monoidal infinity-categories `A` and `B` and a monoidal functor `f : A ⟶ B`, the
infinity-category `B`, as tensored over `A`, is left tensored over `A`: on the fibre over `[n]` the
family of `A` and the last entry of the marked source form an equivalence, and that last entry is
what a functor associated to the last vertex leaves.

## Main results

* `InfinityCat.IsMonoidalFunctor.isLeftTensored_module`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

namespace InfinityCat

/-- The last vertex of `[n]`, with a marked vertex added, is the interval of the last two
vertices of `[n + 1]`. -/
theorem NDelta.addMarked_lastVertexEdge (n : ℕ) :
    NDelta.addMarked.{u}.app _ (NDelta.lastVertexEdge n).edge =
      (NDelta.edgeOfHom.{u} (SimplexCategory.mkOfSucc (Fin.last n))).edge := by
  refine ComposableArrows.ext₁ rfl rfl ?_
  refine Eq.trans ?_ ((Category.id_comp _).symm.trans (congrArg _ (Category.comp_id _).symm))
  refine congrArg Quiver.Hom.op (funext fun k => ?_)
  ext i : 3
  fin_cases i <;> rfl

variable {A B : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {q : B ⟶ NDelta.{u} 1} {f : A ⟶ B}

/-- The fibre of a monoidal infinity-category over `[0]` is a unit for products. -/
theorem IsDeltaMonoidal.isCategoricalEquivalence_snd_pt_zero (hp : IsDeltaMonoidal 1 p)
    (Y : SSet.{u}) [Quasicategory Y] :
    IsCategoricalEquivalence_o
      (snd (fibre p (NDelta.pt fun _ => ⦋0⦌) : SSet.{u}) Y) := by
  have hc := hp.isCoCartesianFibration
  have := hc.1
  have := quasicategory_fibre p (NDelta.pt fun _ : Fin 1 => ⦋0⦌)
  have := quasicategory_fibre p (NDelta.corolla.{u} 1)
  obtain ⟨F, -, hE⟩ := hp.segal fun _ => ⦋0⦌
  have := quasicategory_piConst (DeltaN.Cell fun _ : Fin 1 => ⦋0⦌)
    (fibre p (NDelta.corolla.{u} 1) : SSet.{u})
  have hE' := (isEquivalence_iff_isCategoricalEquivalence _).1 hE
  have : IsEmpty (DeltaN.Cell fun _ : Fin 1 => ⦋0⦌) := ⟨fun c => (c 0).elim0⟩
  obtain ⟨G, -⟩ := hE'
  let a : Y ⟶ (fibre p (NDelta.pt fun _ => ⦋0⦌) : SSet.{u}) := Pi.lift isEmptyElim ≫ G
  have := quasicategory_tensor
    (X := (fibre p (NDelta.pt fun _ => ⦋0⦌) : SSet.{u})) (Y := Y)
  refine isCategoricalEquivalence_of_areEquivalentMaps (lift a (𝟙 Y))
    (SatakeTheory.QuasicategoryFacts.areEquivalentMaps_prod ?_ ?_)
    (.of_eq (lift_snd _ _))
  · exact .of_postcomp ((isEquivalence_iff_isCategoricalEquivalence _).1 hE)
      (.of_eq (Pi.hom_ext _ _ isEmptyElim))
  · exact .of_eq (by simp)

namespace leftModuleOfFunctor

/-- The marked source lies over adding a marked vertex. -/
theorem source_comp (hf : f ≫ q = p) :
    source q f ≫ q = (toAlgebra q f ≫ p) ≫ NDelta.addMarked := by
  rw [source, Category.assoc, selfTensored.source_comp, ← Category.assoc]
  refine congrArg (· ≫ _) ?_
  rw [selfTensored.toBase, ← Category.assoc, ← pullback.condition, Category.assoc, hf]
  rfl

/-- The map to the self-tensored infinity-category lies over the base. -/
theorem snd_toBase (hf : f ≫ q = p) :
    (pullback.snd _ _ : leftModuleOfFunctor q f ⟶ _) ≫ selfTensored.toBase q =
      toAlgebra q f ≫ p := by
  rw [selfTensored.toBase, ← Category.assoc, ← pullback.condition, Category.assoc, hf]
  rfl

/-- The marked source on the fibre over `[n]`. -/
noncomputable abbrev fibreSource (hf : f ≫ q = p) (n : ℕ) :
    (fibre (toAlgebra q f ≫ p) (NDelta.pt fun _ => ⦋n⦌) : SSet.{u}) ⟶
      fibre q (NDelta.pt fun _ => ⦋n + 1⦌) :=
  fibreMapTo (source q f) (source_comp hf) (NDelta.addMarked_pt n)

/-- The marked source carries a functor associated to an edge to one associated to the edge with
the marked vertex added. -/
theorem areEquivalentMaps_comp_fibreSource (hp : IsCoCartesianFibration p)
    (hq : IsCoCartesianFibration q) (hf : IsMonoidalFunctor p q f) {n m : ℕ}
    {e : Edge (NDelta.pt.{u} fun _ : Fin 1 => ⦋n⦌) (NDelta.pt fun _ : Fin 1 => ⦋m⦌)}
    {e' : Edge (NDelta.pt.{u} fun _ : Fin 1 => ⦋n + 1⦌) (NDelta.pt fun _ : Fin 1 => ⦋m + 1⦌)}
    (he : NDelta.addMarked.app _ e.edge = e'.edge)
    {F : (fibre (toAlgebra q f ≫ p) (NDelta.pt fun _ => ⦋n⦌) : SSet.{u}) ⟶
      fibre (toAlgebra q f ≫ p) (NDelta.pt fun _ => ⦋m⦌)}
    (hF : IsAssociatedFunctor (toAlgebra q f ≫ p) e F)
    {G : (fibre q (NDelta.pt fun _ => ⦋n + 1⦌) : SSet.{u}) ⟶ fibre q (NDelta.pt fun _ => ⦋m + 1⦌)}
    (hG : IsAssociatedFunctor q e' G) :
    AreEquivalentMaps (F ≫ fibreSource hf.1 m) (fibreSource hf.1 n ≫ G) := by
  obtain ⟨h, ⟨hh, hhc⟩, h₀, h₁⟩ := hF
  refine hG.areEquivalentMaps_of_transformation hq (G := h ≫ source q f) ⟨?_, fun k => ?_⟩ ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (h ≫ ·) (source_comp hf.1)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ NDelta.addMarked.{u}) hh).trans
        ((Category.assoc _ _ _).trans (congrArg (snd _ _ ≫ ·) ?_)))))
    rw [SSet.yonedaEquiv_symm_comp]
    exact congrArg SSet.yonedaEquiv.symm he
  · rw [← Category.assoc, SSet.yonedaEquiv_comp]
    exact ((hf.isCoCartesianEdge_module_iff hp hq _).1 (hhc k)).2
  · exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ source q f) h₀).trans (fibreMapTo_ι _ _ _).symm)
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ source q f) h₁).trans
      ((Category.assoc _ _ _).trans ((congrArg (F ≫ ·)
        (fibreMapTo_ι _ _ (NDelta.addMarked_pt.{u} m)).symm).trans (Category.assoc _ _ _).symm)))

/-- On the fibre over `[n]` the family of `A` and the last entry of the marked source form an
equivalence. -/
theorem isCategoricalEquivalence_fibreSource (hp : IsCoCartesianFibration p)
    (hq : IsDeltaMonoidal 1 q) (hf : IsMonoidalFunctor p q f) (n : ℕ)
    {G : (fibre q (NDelta.pt fun _ => ⦋n + 1⦌) : SSet.{u}) ⟶ fibre q (NDelta.corolla 1)}
    (hG : IsAssociatedFunctor q (NDelta.edgeOfHom (SimplexCategory.mkOfSucc (Fin.last n))) G) :
    IsCategoricalEquivalence_o
      (lift (fibreMap (toAlgebra q f) rfl (NDelta.pt fun _ => ⦋n⦌)) (fibreSource hf.1 n ≫ G)) := by
  have hc := hq.isCoCartesianFibration
  have := hp.1
  have := hc.1
  have := (hf.isCoCartesianFibration_module hp hc).1
  have := fun t => quasicategory_fibre q t
  have := quasicategory_fibre p (NDelta.pt fun _ : Fin 1 => ⦋n⦌)
  have := quasicategory_fibre (toAlgebra q f ≫ p) (NDelta.pt fun _ : Fin 1 => ⦋n⦌)
  have e : fibreMap (pullback.snd f (selfTensored.toOperad q)) (snd_toBase hf.1)
      (NDelta.pt fun _ => ⦋n⦌) ≫ selfTensored.fibreSource q n = fibreSource hf.1 n := by
    rw [← cancel_mono (fibre q _).ι, Category.assoc, fibreMapTo_ι, fibreMapTo_ι,
      ← Category.assoc, fibreMap, Subcomplex.lift_ι, Category.assoc]
    rfl
  have : Quasicategory
      (fibre (selfTensored.toOperad q ≫ q) (NDelta.pt fun _ => ⦋n⦌) : SSet.{u}) :=
    have := (selfTensored.isCoCartesianFibration_toBase hc).1
    quasicategory_fibre (selfTensored.toBase q) _
  rw [← e, Category.assoc]
  exact (selfTensored.isIsofibration_fibreMap_toOperad hc
      (NDelta.pt fun _ => ⦋n⦌)).isCategoricalEquivalence_lift_of_isPullback
    (selfTensored.isCategoricalEquivalence_toOperad_last hq n hG)
    (isPullback_fibreMap (IsPullback.of_hasPullback f (selfTensored.toOperad q)) rfl
      (snd_toBase hf.1) hf.1 rfl _)

/-- On the fibre over `[0]` the marked source is an equivalence with the underlying
infinity-category. -/
theorem isCategoricalEquivalence_fibreSource_zero (hp : IsDeltaMonoidal 1 p)
    (hq : IsDeltaMonoidal 1 q) (hf : IsMonoidalFunctor p q f) :
    IsCategoricalEquivalence_o
      (fibreSource hf.1 0 : (tensoredUnderlying p (toAlgebra q f) : SSet.{u}) ⟶
        fibre q (NDelta.corolla 1)) := by
  have hA := hp.isCoCartesianFibration
  have hB := hq.isCoCartesianFibration
  have := hA.1
  have := hB.1
  have := (hf.isCoCartesianFibration_module hA hB).1
  have := fun t => quasicategory_fibre p t
  have := fun t => quasicategory_fibre q t
  have := fun t => quasicategory_fibre (toAlgebra q f ≫ p) t
  have hid : IsAssociatedFunctor q (NDelta.edgeOfHom.{u} (SimplexCategory.mkOfSucc (Fin.last 0)))
      (𝟙 (fibre q (NDelta.corolla 1) : SSet.{u})) := by
    have e : (NDelta.edgeOfHom.{u} (SimplexCategory.mkOfSucc (Fin.last 0))) =
        Edge.id (NDelta.corolla.{u} 1) := by
      refine (congrArg NDelta.edgeOfHom (?_ : _ = 𝟙 ⦋1⦌)).trans ?_
      · ext i : 3
        fin_cases i <;> rfl
      · exact nerve.edgeMk_id _
    rw [e]
    exact isAssociatedFunctor_id hB _
  have h0 := isCategoricalEquivalence_fibreSource hA hq hf 0 hid
  have := quasicategory_tensor (X := (fibre p (NDelta.pt fun _ => ⦋0⦌) : SSet.{u}))
    (Y := (fibre q (NDelta.corolla 1) : SSet.{u}))
  have h₁ := h0.comp (hp.isCategoricalEquivalence_snd_pt_zero _)
  erw [lift_snd, Category.comp_id] at h₁
  exact h₁

end leftModuleOfFunctor

open leftModuleOfFunctor in
/-- **`B`, as tensored over `A` through a monoidal functor, is left tensored over `A`.** -/
theorem IsMonoidalFunctor.isLeftTensored_module (hp : IsDeltaMonoidal 1 p)
    (hq : IsDeltaMonoidal 1 q) (hf : IsMonoidalFunctor p q f) :
    IsLeftTensored p (leftModuleOfFunctor.toAlgebra q f) := by
  have hA := hp.isCoCartesianFibration
  have hB := hq.isCoCartesianFibration
  have hM := hf.isCoCartesianFibration_module hA hB
  refine ⟨hp, isIsofibration_toAlgebra hA hB, hM,
    fun e he => ((hf.isCoCartesianEdge_module_iff hA hB e).1 he).1, fun n => ?_⟩
  have := hA.1
  have := hB.1
  have := hM.1
  have := fun t => quasicategory_fibre p t
  have := fun t => quasicategory_fibre q t
  have := fun t => quasicategory_fibre (toAlgebra q f ≫ p) t
  obtain ⟨F, hF⟩ := hM.exists_isAssociatedFunctor (NDelta.lastVertexEdge n)
  obtain ⟨G, hG⟩ := hB.exists_isAssociatedFunctor
    (NDelta.edgeOfHom.{u} (SimplexCategory.mkOfSucc (Fin.last n)))
  refine ⟨F, hF, ?_⟩
  let S₀ : (tensoredUnderlying p (toAlgebra q f) : SSet.{u}) ⟶ fibre q (NDelta.corolla 1) :=
    fibreSource hf.1 0
  have hFS : AreEquivalentMaps (F ≫ S₀) (fibreSource hf.1 n ≫ G) :=
    areEquivalentMaps_comp_fibreSource hA hB hf (NDelta.addMarked_lastVertexEdge n) hF hG
  have := quasicategory_tensor (X := (fibre p (NDelta.pt fun _ => ⦋n⦌) : SSet.{u}))
    (Y := (tensoredUnderlying p (toAlgebra q f) : SSet.{u}))
  have := quasicategory_tensor (X := (fibre p (NDelta.pt fun _ => ⦋n⦌) : SSet.{u}))
    (Y := (fibre q (NDelta.corolla 1) : SSet.{u}))
  have hS₀ : IsCategoricalEquivalence_o S₀ :=
    isCategoricalEquivalence_fibreSource_zero hp hq hf
  rw [isEquivalence_iff_isCategoricalEquivalence]
  refine (isCategoricalEquivalence_whiskerLeft _ hS₀).of_comp ?_
  refine (isCategoricalEquivalence_fibreSource hA hq hf n hG).congr_areEquivalentMaps ?_
  rw [lift_whiskerLeft]
  refine SatakeTheory.QuasicategoryFacts.areEquivalentMaps_prod ?_ ?_
  · rw [lift_fst, lift_fst]
    exact .refl _
  · rw [lift_snd, lift_snd]
    exact hFS.symm

end InfinityCat
