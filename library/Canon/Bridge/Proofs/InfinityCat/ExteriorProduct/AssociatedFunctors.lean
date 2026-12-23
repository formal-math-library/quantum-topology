import Canon.Bridge.Proofs.InfinityCat.Directions.Cells
import Canon.Bridge.Proofs.InfinityCat.Rectification.Diagram
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.DiagonalOverBase

/-!
# Functors associated to edges, composites and the splitting off of the last cell

Over the nerve of a category the functors associated to the sides of a triangle compose up to
equivalence.  For a monoidal infinity-category the functors associated to forgetting the last cell
and to keeping it alone therefore split the fibre over `[m + 1]` as a product of the fibre over
`[m]` and the underlying infinity-category.

## Main results

* `InfinityCat.IsAssociatedFunctor.areEquivalentMaps_of_transformation`
* `InfinityCat.IsAssociatedFunctor.areEquivalentMaps_comp`
* `InfinityCat.IsDeltaMonoidal.isCategoricalEquivalence_splitLast`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

namespace InfinityCat

variable {D : Type u} [Category.{0} D] {C : SSet.{u}} {p : C ⟶ nerve D}

/-- The end of a coCartesian transformation over an edge is, up to equivalence, its start followed
by a functor associated to the edge. -/
theorem IsAssociatedFunctor.areEquivalentMaps_of_transformation (hp : IsCoCartesianFibration p)
    {s t : (nerve D) _⦋0⦌} {f : Edge s t} {A : (fibre p s : SSet.{u}) ⟶ fibre p t}
    (hA : IsAssociatedFunctor p f A) {K : SSet.{u}} {G : K ⊗ Δ[1] ⟶ C}
    (hG : IsCoCartesianTransformation p f.edge G) {a : K ⟶ (fibre p s : SSet.{u})}
    {F : K ⟶ (fibre p t : SSet.{u})} (h₀ : ι₀ ≫ G = a ≫ (fibre p s).ι)
    (h₁ : ι₁ ≫ G = F ≫ (fibre p t).ι) : AreEquivalentMaps F (a ≫ A) := by
  have := hp.1
  have := quasicategory_fibre p t
  obtain ⟨h, hh, hh₀, hh₁⟩ := hA
  have hn := hp.areNaturallyEquivalent_of_transformations f.tgt_eq (G := G)
    (G' := a ▷ Δ[1] ≫ h) hG
    ⟨by rw [Category.assoc, hh.1, whiskerRight_snd_assoc],
      fun k => by rw [← Category.assoc, lift_whiskerRight, const_comp]; exact hh.2 _⟩
    (by rw [ι₀_comp_assoc, hh₀, h₀]) h₁
    (by rw [ι₁_comp_assoc, hh₁, Category.assoc])
  obtain ⟨H, hH⟩ := areNaturallyEquivalent_iff.1 hn
  exact AreEquivalentMaps.of_homotopy H hH

/-- A functor associated to a composite is, up to equivalence, the composite of associated
functors. -/
theorem IsAssociatedFunctor.areEquivalentMaps_comp (hp : IsCoCartesianFibration p)
    {i j k : D} {g : i ⟶ j} {h : j ⟶ k}
    {F : (fibre p (nerveEquiv.symm i) : SSet.{u}) ⟶ fibre p (nerveEquiv.symm j)}
    {G : (fibre p (nerveEquiv.symm j) : SSet.{u}) ⟶ fibre p (nerveEquiv.symm k)}
    {H : (fibre p (nerveEquiv.symm i) : SSet.{u}) ⟶ fibre p (nerveEquiv.symm k)}
    (hF : IsAssociatedFunctor p (nerve.edgeMk g) F) (hG : IsAssociatedFunctor p (nerve.edgeMk h) G)
    (hH : IsAssociatedFunctor p (nerve.edgeMk (g ≫ h)) H) : AreEquivalentMaps (F ≫ G) H := by
  have := hp.1
  have := fun l => Rectification.quasicategory_straightenObj hp l
  have := fun l : D => quasicategory_fibre p (nerveEquiv.symm l)
  have key : ∀ {l l' : D} {g : l ⟶ l'}
      {F : (fibre p (nerveEquiv.symm l) : SSet.{u}) ⟶ fibre p (nerveEquiv.symm l')},
      IsAssociatedFunctor p (nerve.edgeMk g) F →
        AreEquivalentMaps ((Rectification.straighten p).map g ≫ Rectification.evalFibre p l')
          (Rectification.evalFibre p l ≫ F) := fun hF => by
    obtain ⟨K, hK⟩ := areNaturallyEquivalent_iff.1
      (Rectification.areNaturallyEquivalent_map_evalFibre hp _ hF)
    exact AreEquivalentMaps.of_homotopy K hK
  refine (isCategoricalEquivalence_of_rlp
    (Rectification.rlp_evalFibre hp i)).areEquivalentMaps_of_precomp ?_
  have h₁ := ((key hF).postcomp G).symm
  have h₂ := ((key hG).precomp ((Rectification.straighten p).map g)).symm
  replace h₁ := Eq.mp (congrArg₂ AreEquivalentMaps (Category.assoc _ _ _) (Category.assoc _ _ _)) h₁
  refine h₁.trans (h₂.trans ?_)
  exact (congrArg (AreEquivalentMaps · _) ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ Rectification.evalFibre p k)
      ((Rectification.straighten p).map_comp g h).symm))).mpr (key hH)

variable {E : SSet.{u}} {q : E ⟶ NDelta.{u} 1}

/-- The morphism of `Δ¹` given by a morphism of the simplex category. -/
def DeltaN.ofHom {a b : SimplexCategory} (φ : a ⟶ b) :
    DeltaN.of.{u} (fun _ : Fin 1 => a) ⟶ DeltaN.of fun _ => b :=
  fun _ => φ

/-- The edge of `N(Δᵒᵖ)` given by a morphism of the simplex category. -/
def NDelta.edgeOfHom {a b : SimplexCategory} (φ : a ⟶ b) :
    Edge (NDelta.pt.{u} fun _ : Fin 1 => b) (NDelta.pt fun _ : Fin 1 => a) :=
  nerve.edgeMk (DeltaN.ofHom.{u} φ).op

/-- The functors associated to forgetting the last cell of `[m + 1]` and to keeping it alone form
an equivalence. -/
theorem IsDeltaMonoidal.isCategoricalEquivalence_splitLast (hq : IsDeltaMonoidal 1 q) (m : ℕ)
    {F : (fibre q (NDelta.pt fun _ => ⦋m + 1⦌) : SSet.{u}) ⟶ fibre q (NDelta.pt fun _ => ⦋m⦌)}
    {G : (fibre q (NDelta.pt fun _ => ⦋m + 1⦌) : SSet.{u}) ⟶ fibre q (NDelta.corolla 1)}
    (hF : IsAssociatedFunctor q
      (NDelta.edgeOfHom (SimplexCategory.δ (Fin.last (m + 1)) : ⦋m⦌ ⟶ ⦋m + 1⦌)) F)
    (hG : IsAssociatedFunctor q
      (NDelta.edgeOfHom (SimplexCategory.mkOfSucc (Fin.last m))) G) :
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
    { toFun := Sum.elim (fun c k => (c k).castSucc) fun _ _ => Fin.last m
      invFun := fun c => if h : c 0 = Fin.last m then .inr ⟨⟩
        else .inl fun _ => (c 0).castPred h
      left_inv := by
        rintro (c | ⟨⟩)
        · simp only [Sum.elim_inl]
          exact (dif_neg (Fin.castSucc_lt_last _).ne).trans (congrArg Sum.inl (funext fun k => by
            obtain rfl : k = 0 := Subsingleton.elim _ _
            exact Fin.castPred_castSucc))
        · simp
      right_inv := fun c => by
        funext k
        obtain rfl : k = 0 := Subsingleton.elim _ _
        by_cases h : c 0 = Fin.last m
        · simp [h]
        · simp only [h, dif_neg, not_false_iff, Sum.elim_inl]
          exact Fin.castSucc_castPred _ _ }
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
  have hlhs := hEn.lift_reindex e fun _ => Iso.refl Y
  refine hlhs.congr_areEquivalentMaps (.pi fun k => ?_)
  rcases k with c | ⟨⟩
  · have hcell : DeltaN.cellHom.{u} (fun _ : Fin 1 => ⦋m + 1⦌) (e (.inl c)) =
        DeltaN.cellHom.{u} (fun _ => ⦋m⦌) c ≫
          DeltaN.ofHom.{u} (SimplexCategory.δ (Fin.last (m + 1)) : ⦋m⦌ ⟶ ⦋m + 1⦌) := by
      funext k
      refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun l => ?_))
      change (SimplexCategory.mkOfSucc (c k).castSucc).toOrderHom l =
        (Fin.last (m + 1)).succAbove ((SimplexCategory.mkOfSucc (c k)).toOrderHom l)
      rw [Fin.succAbove_last]
      fin_cases l <;> rfl
    have hn := hFn (e (.inl c))
    rw [show NDelta.cellEdge.{u} (fun _ : Fin 1 => ⦋m + 1⦌) (e (.inl c)) =
        nerve.edgeMk ((DeltaN.ofHom (SimplexCategory.δ (Fin.last (m + 1)) : ⦋m⦌ ⟶ ⦋m + 1⦌)).op ≫
          (DeltaN.cellHom (fun _ => ⦋m⦌) c).op) from
      congrArg (fun g : DeltaN.corolla.{u} 1 ⟶ DeltaN.of (fun _ : Fin 1 => ⦋m + 1⦌) =>
        nerve.edgeMk g.op) hcell] at hn
    have := IsAssociatedFunctor.areEquivalentMaps_comp hc hF (hFm c) hn
    simp [w, sumLift]
    erw [Category.comp_id]
    exact this.symm
  · have hcell : NDelta.cellEdge.{u} (fun _ : Fin 1 => ⦋m + 1⦌) (e (.inr ⟨⟩)) =
        NDelta.edgeOfHom (SimplexCategory.mkOfSucc (Fin.last m)) := rfl
    have hn := hFn (e (.inr ⟨⟩))
    rw [hcell] at hn
    obtain ⟨h, hh, h₀, h₁⟩ := hn
    have := hG.areEquivalentMaps_of_transformation hc hh
      (a := 𝟙 _) (h₀.trans (Category.id_comp _).symm) h₁
    simp [w, sumLift]
    erw [Category.comp_id, Category.comp_id]
    exact (Category.id_comp G) ▸ this

end InfinityCat
