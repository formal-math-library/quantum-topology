import Canon.Lemmas.ComparisonTheorems.TCPresentation.StrongArrows.Colimits
import Canon.Lemmas.ComparisonTheorems.TCPresentation.StrongArrows.Families
import Canon.Lemmas.InfinityCat.LinearConservative
import Canon.Lemmas.InfinityCat.Proofs.MapsToPowers
import Canon.Lemmas.FurtherNotions.ModuleUnit.SectionEquivalences

/-!
# The values of algebras of strong maps are jointly conservative

A map between composite algebras of strong maps from `K` to `B` is invertible as soon as its values
at the vertices of `K` are.

## Main results

* `ComparisonTheorems.TCPresentation.StrongArrows.isInvertibleEdge_of_values`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Opposite Limits
open CartesianMonoidalCategory (fst snd lift)
open SSet
open InfinityCat HigherCat

namespace ComparisonTheorems.TCPresentation.StrongArrows

/-- The value of a map of two variables at a vertex. -/
theorem ihomTensorIso_comp_evalAt {A O V : SSet.{u}} (b : (A ⊗ O : SSet.{u}) _⦋0⦌) :
    (ihomTensorIso A O).hom.app V ≫ SSet.evalAt V b = SSet.evalAt _ b.2 ≫ SSet.evalAt V b.1 := by
  refine (comp_evalAt _ b).trans ?_
  rw [uncurry_ihomTensorIso]
  rfl

/-- The value at a vertex of the map of two variables that belongs to a map to a power. -/
theorem deltaPowerValues_comp_evalAt {O V V' : SSet.{u}} (q : V ⟶ NFin.{u}) (n : ℕ) (k : SegalGamma)
    (f : V ⟶ V') (b : (gammaUnder.{u}.obj (op k) ⊗ O : SSet.{u}) _⦋0⦌) :
    deltaPowerValues n O q k ≫ SSet.evalAt V b ≫ f = (ihom O).map (deltaPower q n k).ι ≫
      (ihom O).map ((ihom (gammaUnder.{u}.obj (op k))).map f ▷ NDelta.{u} n) ≫
        SSet.evalAt _ b.2 ≫ fst _ _ ≫ SSet.evalAt V' b.1 := by
  have h (X Y : SSet.{u}) (g : X ⟶ Y) : (ihom O).map g ≫ SSet.evalAt Y b.2 =
      SSet.evalAt X b.2 ≫ g := map_evalVertex g b.2
  have h' : (ihom (gammaUnder.{u}.obj (op k))).map f ≫ SSet.evalAt V' b.1 =
      SSet.evalAt V b.1 ≫ f := map_evalVertex f b.1
  rw [deltaPowerValues, Category.assoc, reassoc_of% ihomTensorIso_comp_evalAt, reassoc_of% h,
    reassoc_of% h, reassoc_of% h, CartesianMonoidalCategory.whiskerRight_fst_assoc, h']
  simp only [Category.assoc]

variable {A B K : SSet.{u}} {d : A ⟶ B} [Mono d] {p : B ⟶ NFin.{u}} {n : ℕ} {k : SegalGamma}
  {I : Fin n → SimplexCategory}
  (hA : IsCoCartesianFibration (d ≫ p)) (hB : IsCoCartesianFibration p)
  (hd : ∀ e, IsCoCartesianEdge (d ≫ p) e → IsCoCartesianEdge p (d.app _ e)) (v₀ : K _⦋0⦌)
include hA hB hd

/-- An edge of strong maps over a degenerate edge is invertible if its values are. -/
theorem isInvertibleEdge_of_eval {s : NFin.{u} _⦋0⦌} {w : (strongMaps d p K : SSet.{u}) _⦋1⦌}
    (hw : w ∈ (fibre (strongMaps.proj d p v₀) s).obj _)
    (h : ∀ v : K _⦋0⦌, A.IsInvertibleEdge ((strongMaps.eval d p v).app _ w)) :
    (strongMaps d p K : SSet.{u}).IsInvertibleEdge w := by
  have := hA.1
  have := strongMaps.innerFibration_proj hA.1 hB.1 v₀
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve _))
  have := quasicategory_of_innerFibration (d ≫ p)
  have := quasicategory_of_innerFibration (strongMaps.proj d p v₀)
  have := quasicategory_fibre (strongMaps.proj d p v₀) s
  let L := Edge.mk' (X := (fibre (strongMaps.proj d p v₀) s : SSet.{u})) ⟨w, hw⟩
  refine LocalizationExistence.isInvertibleEdge_app (fibre (strongMaps.proj d p v₀) s).ι
    ((isInvertibleEdge_iff_edge L).1 ?_)
  refine strongMaps.isInvertibleEdge_of_fibreEval v₀ hA hB hd s L fun v => ?_
  refine isInvertibleEdge_subcomplex (d ≫ p) (fibre (d ≫ p) s) _ (s := s) ?_
    (fun a ha _ => (Subcomplex.mem_ofSimplex_obj_iff s _).2 ⟨_, ha.symm⟩)
    ((isInvertibleEdge_iff_edge _).2 (h v))
  exact (congrArg (fun φ : (fibre (d ≫ p) s : SSet.{u}) ⟶ _ => φ.app (op ⦋1⦌)
    ((strongMaps.fibreEval v₀ s v).app _ L.edge)) (fibre_ι_comp (d ≫ p) s)).trans
      (const_app_one s _)

/-- **A map of composite algebras of strong maps is invertible if it is so at every vertex.** -/
theorem isInvertibleEdge_of_values
    {x y : (compositeAlg (deltaPower.proj (strongMaps.proj d p v₀) n k) I : SSet.{u}) _⦋0⦌}
    (e : Edge x y) (h : ∀ v : K _⦋0⦌, IsInvertibleEdge (e.map (powerMaps
      (compositeAlg (deltaPower.proj (strongMaps.proj d p v₀) n k) I) ≫
        (ihom (NDelta.over.{u} I)).map ((ihom (gammaUnder.{u}.obj (op k))).map
          (strongMaps.eval d p v) ▷ NDelta.{u} n)))) : IsInvertibleEdge e := by
  let q := strongMaps.proj d p v₀
  let t := NDelta.overProj.{u} I
  have : InnerFibration q := strongMaps.innerFibration_proj hA.1 hB.1 v₀
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory (strongMaps d p K : SSet.{u}) := quasicategory_of_innerFibration q
  have := hA.1
  have := quasicategory_of_innerFibration (d ≫ p)
  refine isInvertibleEdge_of_edge_eq (f := Edge.mk' e.edge) rfl
    (isInvertibleEdge_inf_fullSubcomplex e.edge (isInvertibleEdge_inf_fullSubcomplex _ ?_))
  have := isIso_deltaPowerHom q k t
  let e₁ := Edge.mk' (X := (HigherCat.Bridge.overHom t (deltaPower.proj q n k) : SSet.{u}))
    ⟨e.edge.1, e.edge.2.1.1⟩
  suffices H : IsInvertibleEdge (e₁.map (deltaPowerHom q k t)) by
    refine isInvertibleEdge_of_edge_eq ?_ (H.map (inv (deltaPowerHom q k t)))
    exact congrArg (fun φ => φ.app _ e₁.edge) (IsIso.hom_inv_id (deltaPowerHom q k t))
  refine isInvertibleEdge_sections_inf_fullSubcomplex _ ?_
  refine (isInvertibleEdge_iff_edge _).2 (isInvertibleEdge_of_components _ fun b => ?_)
  refine isInvertibleEdge_of_eval hA hB hd v₀ (evalAt_mem_fibre (u := deltaPowerBase k t) ?_ b)
    fun v => ?_
  · exact (congrArg (fun φ : (InfinityCat.sections q (deltaPowerBase k t) : SSet.{u}) ⟶ _ =>
      φ.app (op ⦋1⦌) ⟨_, ((deltaPowerHom q k t).app _ e₁.edge).2.1⟩)
        (fibre_ι_comp ((ihom _).map q) _)).trans (const_app_one _ _)
  · have h₁ := (h v).map (SSet.evalAt _ b.2 ≫ fst _ _ ≫ SSet.evalAt A b.1)
    have h₂ := congrArg (fun φ => φ.app (op ⦋1⦌) e.edge.1)
      (deltaPowerValues_comp_evalAt q n k (strongMaps.eval d p v) b)
    have h₃ := (isInvertibleEdge_iff_edge _).1 h₁
    exact h₂.symm ▸ h₃

end ComparisonTheorems.TCPresentation.StrongArrows
