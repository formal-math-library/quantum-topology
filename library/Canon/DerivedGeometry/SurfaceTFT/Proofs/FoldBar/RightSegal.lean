import Canon.Bridge.Proofs.InfinityCat.ExteriorProduct.Ends
import Canon.Bridge.Proofs.InfinityCat.LinearTransform.ModuleAction

/-!
# The Segal condition of an action from the right

For a monoidal infinity-category the functors associated to leaving out the first cell and to
keeping it alone split the fibre over `[n + 1]`.  So, for a monoidal functor `f : A ⟶ B`, the
fibre over `[n]` of `B`, as right tensored over `A`, is the product of the one of `A` and of the
underlying infinity-category of `B`, the second projection being the first entry of the marked
source.

See more: Lurie, *Higher Algebra*, Sections 4.1 and 4.2.2.

## Main results

* `InfinityCat.IsDeltaMonoidal.isCategoricalEquivalence_splitFirst`
* `InfinityCat.rightSelfTensored.isCategoricalEquivalence_toOperad_first`
* `InfinityCat.rightModuleOfFunctor.isCategoricalEquivalence_fibreSource`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

namespace InfinityCat

variable {A B : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {q : B ⟶ NDelta.{u} 1} {f : A ⟶ B}

/-- The functors associated to forgetting the first cell of `[m + 1]` and to keeping it alone form
an equivalence. -/
theorem IsDeltaMonoidal.isCategoricalEquivalence_splitFirst (hq : IsDeltaMonoidal 1 q) (m : ℕ)
    {F : (fibre q (NDelta.pt fun _ => ⦋m + 1⦌) : SSet.{u}) ⟶ fibre q (NDelta.pt fun _ => ⦋m⦌)}
    {G : (fibre q (NDelta.pt fun _ => ⦋m + 1⦌) : SSet.{u}) ⟶ fibre q (NDelta.corolla 1)}
    (hF : IsAssociatedFunctor q
      (NDelta.edgeOfHom (SimplexCategory.δ (0 : Fin (m + 2)) : ⦋m⦌ ⟶ ⦋m + 1⦌)) F)
    (hG : IsAssociatedFunctor q
      (NDelta.edgeOfHom (SimplexCategory.mkOfSucc (0 : Fin (m + 1)))) G) :
    IsCategoricalEquivalence_o (lift F G) := by
  have hc := hq.isCoCartesianFibration
  have := hc.1
  have := fun I => quasicategory_fibre q (NDelta.pt I)
  let Y : SSet.{u} := fibre q (NDelta.corolla 1)
  have : Quasicategory Y := quasicategory_fibre q _
  obtain ⟨Fm, hFm, hEm⟩ := hq.segal fun _ => ⦋m⦌
  obtain ⟨Fn, hFn, hEn⟩ := hq.segal fun _ => ⦋m + 1⦌
  rw [isEquivalence_iff_isCategoricalEquivalence
    (X := ∏ᶜ fun _ : DeltaN.Cell fun _ : Fin 1 => ⦋m⦌ => Y)] at hEm
  rw [isEquivalence_iff_isCategoricalEquivalence
    (X := ∏ᶜ fun _ : DeltaN.Cell fun _ : Fin 1 => ⦋m + 1⦌ => Y)] at hEn
  let e : (DeltaN.Cell fun _ : Fin 1 => ⦋m⦌) ⊕ PUnit.{1} ≃ DeltaN.Cell fun _ : Fin 1 => ⦋m + 1⦌ :=
    { toFun := Sum.elim (fun c k => (c k).succ) fun _ _ => (0 : Fin (m + 1))
      invFun := fun c => if h : c 0 = 0 then .inr ⟨⟩ else .inl fun _ => (c 0).pred h
      left_inv := by
        rintro (c | ⟨⟩)
        · simp only [Sum.elim_inl]
          exact (dif_neg (Fin.succ_ne_zero _)).trans (congrArg Sum.inl (funext fun k => by
            obtain rfl : k = 0 := Subsingleton.elim _ _
            exact Fin.pred_succ _))
        · simp
      right_inv := fun c => by
        funext k
        obtain rfl : k = 0 := Subsingleton.elim _ _
        by_cases h : c 0 = 0
        · simp [h]
        · simp only [h, dif_neg, not_false_iff, Sum.elim_inl]
          exact Fin.succ_pred _ h }
  let w : (fibre q (NDelta.pt fun _ => ⦋m⦌) : SSet.{u}) ⊗ Y ⟶
      (fibre q (NDelta.pt fun _ => ⦋m⦌) : SSet.{u}) ⊗ ∏ᶜ fun _ : PUnit.{1} => Y :=
    _ ◁ Pi.lift fun _ => 𝟙 Y
  have : IsIso w := by
    have : IsIso (Pi.lift fun _ : PUnit.{1} => 𝟙 Y) :=
      ⟨Pi.π _ ⟨⟩, by simp, Pi.hom_ext _ _ fun _ => by simp⟩
    infer_instance
  have := quasicategory_piConst ((DeltaN.Cell fun _ : Fin 1 => ⦋m⦌) ⊕ PUnit.{1}) Y
  have hrhs : IsCategoricalEquivalence_o (w ≫ sumLift (κ' := PUnit.{1}) Fm) :=
    (isCategoricalEquivalence_of_isIso w).comp (isCategoricalEquivalence_sumLift hEm)
  refine hrhs.of_comp ?_
  refine (hEn.lift_reindex e fun _ => Iso.refl Y).congr_areEquivalentMaps (.pi fun k => ?_)
  rcases k with c | ⟨⟩
  · have hcell : DeltaN.cellHom.{u} (fun _ : Fin 1 => ⦋m + 1⦌) (e (.inl c)) =
        DeltaN.cellHom.{u} (fun _ => ⦋m⦌) c ≫
          DeltaN.ofHom.{u} (SimplexCategory.δ (0 : Fin (m + 2)) : ⦋m⦌ ⟶ ⦋m + 1⦌) := by
      funext k
      refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun l => ?_))
      change (SimplexCategory.mkOfSucc (c k).succ).toOrderHom l =
        (0 : Fin (m + 2)).succAbove ((SimplexCategory.mkOfSucc (c k)).toOrderHom l)
      rw [Fin.succAbove_zero]
      fin_cases l <;> rfl
    have hn := hFn (e (.inl c))
    rw [show NDelta.cellEdge.{u} (fun _ : Fin 1 => ⦋m + 1⦌) (e (.inl c)) =
        nerve.edgeMk ((DeltaN.ofHom (SimplexCategory.δ (0 : Fin (m + 2)) : ⦋m⦌ ⟶ ⦋m + 1⦌)).op ≫
          (DeltaN.cellHom (fun _ => ⦋m⦌) c).op) from
      congrArg (fun g : DeltaN.corolla.{u} 1 ⟶ DeltaN.of (fun _ : Fin 1 => ⦋m + 1⦌) =>
        nerve.edgeMk g.op) hcell] at hn
    have := IsAssociatedFunctor.areEquivalentMaps_comp hc hF (hFm c) hn
    simp [w, sumLift]
    erw [Category.comp_id]
    exact this.symm
  · obtain ⟨h, hh, h₀, h₁⟩ := hFn (e (.inr ⟨⟩))
    have := hG.areEquivalentMaps_of_transformation hc hh
      (a := 𝟙 _) (h₀.trans (Category.id_comp _).symm) h₁
    simp [w, sumLift]
    erw [Category.comp_id, Category.comp_id]
    exact (Category.id_comp G) ▸ this

namespace rightSelfTensored

/-- On a fibre forgetting the marked entry is, up to equivalence, leaving out the first vertex. -/
theorem areEquivalentMaps_toOperad (hq : IsCoCartesianFibration q) (n : ℕ)
    {F : (fibre q (NDelta.pt fun _ => ⦋n + 1⦌) : SSet.{u}) ⟶ fibre q (NDelta.pt fun _ => ⦋n⦌)}
    (hF : IsAssociatedFunctor q
      (NDelta.edgeOfHom (SimplexCategory.δ (0 : Fin (n + 2)) : ⦋n⦌ ⟶ ⦋n + 1⦌)) F) :
    AreEquivalentMaps (fibreMap (toOperad q) (rfl : toOperad q ≫ q = toBase q)
      (NDelta.pt fun _ => ⦋n⦌)) (fibreSource q n ≫ F) := by
  obtain ⟨G, hG, h₀, h₁⟩ := exists_transformation q
    ((fibre (toBase q) (NDelta.pt fun _ => ⦋n⦌)).ι ≫ (rightSelfTensored q).ι) _
    (NDelta.ihomEdge_markedFirstArrow n)
    (by rw [Category.assoc, ι_map, ← Category.assoc, fibre_ι_comp, const_comp])
    fun y => isCoCartesianEdge_vertex y.1
  refine hF.areEquivalentMaps_of_transformation hq hG ?_ ?_
  · exact h₀.trans ((Category.assoc _ _ _).trans (fibreMapTo_ι _ _ _).symm)
  · exact h₁.trans ((Category.assoc _ _ _).trans (Subcomplex.lift_ι _ _).symm)

/-- On a fibre the entries left after forgetting the marked one and the marked one form an
equivalence. -/
theorem isCategoricalEquivalence_toOperad_first (hq : IsDeltaMonoidal 1 q) (n : ℕ)
    {G : (fibre q (NDelta.pt fun _ => ⦋n + 1⦌) : SSet.{u}) ⟶ fibre q (NDelta.corolla 1)}
    (hG : IsAssociatedFunctor q
      (NDelta.edgeOfHom (SimplexCategory.mkOfSucc (0 : Fin (n + 1)))) G) :
    IsCategoricalEquivalence_o
      (lift (fibreMap (toOperad q) (rfl : toOperad q ≫ q = toBase q) (NDelta.pt fun _ => ⦋n⦌))
        (fibreSource q n ≫ G)) := by
  have hc := hq.isCoCartesianFibration
  obtain ⟨F, hF⟩ := hc.exists_isAssociatedFunctor
    (NDelta.edgeOfHom (SimplexCategory.δ (0 : Fin (n + 2)) : ⦋n⦌ ⟶ ⦋n + 1⦌))
  have := hc.1
  have := fun t => quasicategory_fibre q t
  have := (isCoCartesianFibration_toBase hc).1
  have := quasicategory_fibre (toBase q) (NDelta.pt fun _ => ⦋n⦌)
  have := quasicategory_tensor (X := (fibre q (NDelta.pt fun _ => ⦋n⦌) : SSet.{u}))
    (Y := (fibre q (NDelta.corolla 1) : SSet.{u}))
  refine ((isCategoricalEquivalence_of_rlp (rlp_fibreSource hc n)).comp
    (hq.isCategoricalEquivalence_splitFirst n hF hG)).congr_areEquivalentMaps
      (SatakeTheory.QuasicategoryFacts.areEquivalentMaps_prod ?_ ?_)
  · rw [Category.assoc, lift_fst]
    exact ((areEquivalentMaps_toOperad hc n hF).symm).trans (.of_eq (lift_fst _ _).symm)
  · rw [Category.assoc, lift_snd]
    exact .of_eq (lift_snd _ _).symm

end rightSelfTensored

namespace rightModuleOfFunctor

/-- The marked source on the fibre over `[n]`. -/
noncomputable abbrev fibreSource (hf : f ≫ q = p) (n : ℕ) :
    (fibre (toAlgebra q f ≫ p) (NDelta.pt fun _ => ⦋n⦌) : SSet.{u}) ⟶
      fibre q (NDelta.pt fun _ => ⦋n + 1⦌) :=
  fibreMapTo (source q f) (source_comp hf) (NDelta.addMarkedFirst_pt n)

/-- On the fibre over `[n]` the family of `A` and the first entry of the marked source form an
equivalence. -/
theorem isCategoricalEquivalence_fibreSource (hp : IsCoCartesianFibration p)
    (hq : IsDeltaMonoidal 1 q) (hf : IsMonoidalFunctor p q f) (n : ℕ)
    {G : (fibre q (NDelta.pt fun _ => ⦋n + 1⦌) : SSet.{u}) ⟶ fibre q (NDelta.corolla 1)}
    (hG : IsAssociatedFunctor q
      (NDelta.edgeOfHom (SimplexCategory.mkOfSucc (0 : Fin (n + 1)))) G) :
    IsCategoricalEquivalence_o
      (lift (fibreMap (toAlgebra q f) rfl (NDelta.pt fun _ => ⦋n⦌)) (fibreSource hf.1 n ≫ G)) := by
  have hc := hq.isCoCartesianFibration
  have := hp.1
  have := hc.1
  have := (hf.isCoCartesianFibration_rightModule hp hc).1
  have := fun t => quasicategory_fibre q t
  have := quasicategory_fibre p (NDelta.pt fun _ : Fin 1 => ⦋n⦌)
  have := quasicategory_fibre (toAlgebra q f ≫ p) (NDelta.pt fun _ : Fin 1 => ⦋n⦌)
  have : Quasicategory
      (fibre (rightSelfTensored.toOperad q ≫ q) (NDelta.pt fun _ => ⦋n⦌) : SSet.{u}) :=
    have := (rightSelfTensored.isCoCartesianFibration_toBase hc).1
    quasicategory_fibre (rightSelfTensored.toBase q) _
  have e : fibreMap (pullback.snd f (rightSelfTensored.toOperad q)) (snd_toBase hf.1)
      (NDelta.pt fun _ => ⦋n⦌) ≫ rightSelfTensored.fibreSource q n = fibreSource hf.1 n := by
    rw [← cancel_mono (fibre q _).ι, Category.assoc, fibreMapTo_ι, fibreMapTo_ι,
      ← Category.assoc, fibreMap, Subcomplex.lift_ι, Category.assoc]
    rfl
  rw [← e, Category.assoc]
  exact (rightSelfTensored.isIsofibration_fibreMap_toOperad hc
      (NDelta.pt fun _ => ⦋n⦌)).isCategoricalEquivalence_lift_of_isPullback
    (rightSelfTensored.isCategoricalEquivalence_toOperad_first hq n hG)
    (isPullback_fibreMap (IsPullback.of_hasPullback f (rightSelfTensored.toOperad q)) rfl
      (snd_toBase hf.1) hf.1 rfl _)

end rightModuleOfFunctor

end InfinityCat
