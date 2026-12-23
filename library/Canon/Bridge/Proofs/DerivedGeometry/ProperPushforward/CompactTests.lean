import Canon.InfinityCat.IndCompletionPredicate
import Canon.Lemmas.InfinityCat.CompactTriangulated
import Canon.Lemmas.InfinityCat.IndCompletionRetract
import Canon.Lemmas.InfinityCat.Proofs.IndCompletionTStructure
import Canon.Lemmas.InfinityCat.Stable.Additive.ZeroObject
import Canon.Lemmas.InfinityCat.Stable.PretriangulatedStructure
import Canon.Lemmas.InfinityCat.Stable.SuspensionShift

/-!
# Isomorphisms tested on the values of an Ind-completion

In a stable cocomplete Ind-completion a morphism of the homotopy category is an isomorphism as
soon as composition with it is bijective on morphisms out of the values of the completion: the
compact objects are retracts of values and closed under shifts, so its cofibre receives no maps
from compact objects (Lurie, *Higher algebra*, 1.4.4.1).

## Main results

* `InfinityCat.IsIndCompletion.isIso_of_bijective_comp`: the criterion.
-/

universe w

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated SSet Simplicial
  InfinityFoundations

noncomputable section

namespace InfinityCat

/-- **The criterion.** A morphism in the homotopy category of a stable cocomplete Ind-completion
is an isomorphism when composition with it is bijective on morphisms out of every value. -/
theorem IsIndCompletion.isIso_of_bijective_comp {A C : SSet.{w + 1}} {j : A ⟶ C}
    (hj : IsIndCompletion.{w} j) (hC : IsStableCategory C) (hcC : SSet.IsCocomplete.{w} C)
    (a₀ : A _⦋0⦌) {x y : C _⦋0⦌} (u : hoObj x ⟶ hoObj y)
    (h : ∀ a, Function.Bijective fun f : hoObj (j.app _ a) ⟶ hoObj x => f ≫ u) : IsIso u := by
  have := hC.quasicategory
  let _ : HasShift (hoFunctor.obj C) ℤ := suspensionHasShift hC
  let _ : Preadditive (hoFunctor.obj C) := hoPreadditive hC
  have : HasZeroObject (hoFunctor.obj C) := hasZeroObject_hoFunctor hC.exists_zero
  have : ∀ n : ℤ, (shiftFunctor (hoFunctor.obj C) n).Additive :=
    additive_shiftFunctor_hoFunctor hC
  let φ := suspensionShiftIso hC
  let _ : Pretriangulated (hoFunctor.obj C) := cofiberPretriangulated hC φ
  obtain ⟨_, _, -, -, hval, -⟩ := id hj
  let K : ObjectProperty (hoFunctor.obj C) := fun X : hoFunctor.obj C =>
    SSet.IsCardinalCompact.{w} Cardinal.aleph0 X.as.as
  obtain ⟨hKiso, hKtri⟩ := isTriangulated_of_iff_isCardinalCompact φ (fun _ => Iff.rfl) hC
    (hasColimitsOfShape_of_isCocomplete hcC fun _ => inferInstance) ⟨_, hval a₀⟩ K fun _ => Iff.rfl
  -- composition is bijective on maps out of every compact object
  have hK : ∀ X, K X → Function.Bijective fun f : X ⟶ hoObj x => f ≫ u := fun X hX => by
    obtain ⟨a, ⟨r'⟩⟩ := hj.exists_retract (x := X.as.as) hX
    let r : Retract X (hoObj (j.app _ a)) := r'
    refine ⟨fun f g e => ?_, fun f => ?_⟩
    · have e' : r.r ≫ f = r.r ≫ g := (h a).1 ((Category.assoc r.r f u).trans
        ((congrArg (r.r ≫ ·) e).trans (Category.assoc r.r g u).symm))
      exact (r.retract_assoc f).symm.trans ((congrArg (r.i ≫ ·) e').trans (r.retract_assoc g))
    · obtain ⟨g, hg⟩ := (h a).2 (r.r ≫ f)
      exact ⟨r.i ≫ g, (Category.assoc r.i g u).trans
        ((congrArg (r.i ≫ ·) hg).trans (r.retract_assoc f))⟩
  obtain ⟨Z, m, δ, hT⟩ := distinguished_cocone_triangle u
  obtain ⟨z, hz⟩ := hC.exists_zero
  have hzK : K (hoObj z) := K.prop_of_isZero (isZero_hoObj_of_isZeroVertex hz)
  refine (Triangle.isZero₃_iff_isIso₁ _ hT).1 (isZero_of_compact_homs (u := Z.as.as) hj hcC hz hzK
    fun s hs f => ?_)
  let f' : hoObj s ⟶ Z := f
  have hδ : f' ≫ δ = 0 := by
    -- the shifts back of the test object are compact
    let i := (shiftFunctorCompIsoId (hoFunctor.obj C) (-1 : ℤ) 1 (by omega)).app (hoObj s)
    obtain ⟨g, hg⟩ := (shiftFunctor (hoFunctor.obj C) (1 : ℤ)).map_surjective (i.hom ≫ f' ≫ δ)
    have hg0 : g = 0 := (hK _ (K.le_shift (-1) (hoObj s) hs)).1 <|
      (shiftFunctor (hoFunctor.obj C) (1 : ℤ)).map_injective (by
        rw [Functor.map_comp, Functor.map_comp, hg, Functor.map_zero, zero_comp, Category.assoc,
          Category.assoc, show δ ≫ u⟦(1 : ℤ)⟧' = 0 from comp_distTriang_mor_zero₃₁ _ hT,
          comp_zero, comp_zero])
    rw [← cancel_epi i.hom, ← hg, hg0, Functor.map_zero, comp_zero]
  obtain ⟨q, hq⟩ := Triangle.coyoneda_exact₃ _ hT f' hδ
  obtain ⟨p, hp⟩ := (hK (hoObj s) hs).2 q
  have hp' : p ≫ u = q := hp
  exact hq.trans ((congrArg (· ≫ m) hp'.symm).trans ((Category.assoc p u m).trans
    ((congrArg (p ≫ ·) (comp_distTriang_mor_zero₁₂ _ hT : u ≫ m = 0)).trans comp_zero)))

end InfinityCat

end
