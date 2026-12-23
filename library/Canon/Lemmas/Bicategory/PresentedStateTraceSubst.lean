/-
The graded trace of a state model, carried along a substitution of generators.
-/
import Canon.Lemmas.Bicategory.PresentedStateTrace
import Canon.Lemmas.Bicategory.PresentedSubst

/-!
# The graded trace of a state model along a substitution of generators

Let two graded 2-categories be presented on the same objects and letters, and let `θ` assign
to every generating 2-morphism of the first a homogeneous span of diagrams of the second, of
the same degree and between the same words, so that relations go to relations. A state model
of the second presentation (`Canon.Lemmas.Bicategory.PresentedStateTrace`) then gives graded
traces on the first 2-category as well: a 2-endomorphism is sent by the substitution functor
`PresentedBicategory.substFunctor` to the second 2-category and traced there.

* `PresentedBicategory.exists_stateTrace_subst`: for every integer `c` there is an additive map
  on the morphisms of the split Grothendieck category of the shifted 1-morphisms of the first
  2-category that sends the class `[f{t}, e]` to the trace of the image of `e` on the states of
  degree `c - t` of `f`.
* `PresentedBicategory.exists_stateCount_subst`: in particular it sends the class `[f{t}]` to
  the number of the states of degree `c - t` of the word of `f`.
-/

universe u₁ u₂ u₃ u₃' u₄ u₅

open CategoryTheory Bicategory

namespace PresentedBicategory

variable {X : Type u₁} {L : Type u₂} {G : Type u₃} {G' : Type u₃'} {Λ : Type u₅}
  {k : Type u₄} [CommRing k] [Finite Λ]
  {act : L → X → X} {ok : X → Λ → Prop} {ldeg : Λ → ℤ}
  {reg : G → X} {dom cod : G → List L} {reg' : G' → X} {dom' cod' : G' → List L}
  {R : X → List L → List L → Set (PreCell k L G)}
  {R' : X → List L → List L → Set (PreCell k L G')}
  {gdeg : G → ℤ} {gdeg' : G' → ℤ} {loc : G' → List Λ → (List Λ →₀ k)}
  (θ : G → PreCell k L G')
  (hθ : ∀ g, θ g ∈ cells k act reg' dom' cod' (reg g) (dom g) (cod g))
  (hθR : ∀ a x y ρ, ρ ∈ R a x y → ρ ∈ cells k act reg dom cod a x y →
    subst θ ρ ∈ ideal k act reg' dom' cod' R' a x y)
  (hh : ∀ a x y ρ, ρ ∈ R a x y → ρ ∈ cells k act reg dom cod a x y →
    ∃ n, ρ ∈ PreCell.homogeneousPart k gdeg n)
  (hθdeg : ∀ g, θ g ∈ PreCell.homogeneousPart k gdeg' (gdeg g))
  (hloc : ∀ g t, IsState act ok (reg' g) (dom' g) t →
    loc g t ∈ Finsupp.supported k k {t' | IsState act ok (reg' g) (cod' g) t'})
  (hexch : ∀ g g' t, reg' g = wordAct act (dom' g') (reg' g') →
    wordAct act (dom' g') (reg' g') = wordAct act (cod' g') (reg' g') →
    IsState act ok (reg' g') (dom' g ++ dom' g') t →
    labelOp loc (cod' g).length 0 g' (labelOp loc 0 (dom' g').length g (Finsupp.single t 1)) =
      labelOp loc 0 (cod' g').length g (labelOp loc (dom' g).length 0 g' (Finsupp.single t 1)))
  (hR : ∀ b x y ρ, ρ ∈ R' b x y → ρ ∈ cells k act reg' dom' cod' b x y →
    ∀ s, IsState act ok b x s → stateOp loc ρ (Finsupp.single s 1) = 0)
  (hdeg : ∀ g t, IsState act ok (reg' g) (dom' g) t →
    loc g t ∈ Finsupp.supported k k {t' | labelsDeg ldeg t' = labelsDeg ldeg t + gdeg' g})
  (hhom : ∀ a x y ρ, ρ ∈ R' a x y → ρ ∈ cells k act reg' dom' cod' a x y →
    ∃ n, ρ ∈ PreCell.homogeneousPart k gdeg' n)

include hθdeg hdeg hhom in
/-- The graded trace of a state model, carried along a substitution of generators. Let `θ`
replace the generators of a first presentation by homogeneous spans of diagrams of a second
one, of the same degrees and between the same words, so that relations go to relations, and
let the second presentation have a state model whose local operators send states to
combinations of states, satisfy the interchange law and the relations, and raise the degree of
a state by the degree of the generator. Then for every integer `c` there is an additive map on
the morphisms from `a` to `b` of the split Grothendieck category of the shifted 1-morphisms of
the first 2-category that sends the class `[f{t}, e]` to the trace, on the states of degree
`c - t` of `f`, of the image of `e` under the substitution functor. -/
theorem exists_stateTrace_subst (a b : X) (c : ℤ) :
    letI := grading gdeg hh
    ∃ χ : ((SplitGrothendieck.mk (Shifted.mk (mk a : PresentedBicategory k act reg dom cod R)) :
          SplitGrothendieck (Shifted (PresentedBicategory k act reg dom cod R))) ⟶
        SplitGrothendieck.mk (Shifted.mk (mk b))) →+ k,
      ∀ (f : (mk a : PresentedBicategory k act reg dom cod R) ⟶ mk b) (t : ℤ) (e : f ⟶ f)
        (he : e ≫ e = e) (hdeg0 : e ∈ Grading.deg f f 0),
        χ (SplitGrothendieck.classOfShiftedIdem f t e he hdeg0) =
          stateTrace ldeg hloc hexch hR ((substFunctor θ hθ hθR).map f) (c - t)
            ((substFunctor θ hθ hθR).map₂ e) := by
  let _ := grading gdeg hh
  have hΨ : ∀ {f g : (mk a : PresentedBicategory k act reg dom cod R) ⟶ mk b} {n : ℤ}
      {η : f ⟶ g}, η ∈ (grading gdeg hh).deg f g n →
      (substFunctor θ hθ hθR).map₂ η ∈ (grading gdeg' hhom).deg
        ((substFunctor θ hθ hθR).map f) ((substFunctor θ hθ hθR).map g) n :=
    fun hη => substFunctor_map₂_mem_deg θ hθ hθR hh hhom hθdeg hη
  obtain ⟨χ, hχ⟩ := SplitGrothendieck.exists_trace
    (B := Shifted (PresentedBicategory k act reg dom cod R))
    (a := Shifted.mk (mk a)) (b := Shifted.mk (mk b))
    (fun F : Shifted.Hom (Shifted.mk (mk a : PresentedBicategory k act reg dom cod R))
        (Shifted.mk (mk b)) =>
      (((stateTrace ldeg hloc hexch hR ((substFunctor θ hθ hθR).map F.hom)
          (c - F.shift)).toAddMonoidHom).comp
        (Hom₂.substMap θ hθ hθR a F.hom.1 F.hom.1).toAddMonoidHom).comp
        (AddSubgroup.subtype _))
    (fun {F F'} η θ' => by
      show stateTrace ldeg hloc hexch hR ((substFunctor θ hθ hθR).map F.hom) (c - F.shift)
          ((substFunctor θ hθ hθR).map₂ (η.1 ≫ θ'.1)) =
        stateTrace ldeg hloc hexch hR ((substFunctor θ hθ hθR).map F'.hom) (c - F'.shift)
          ((substFunctor θ hθ hθR).map₂ (θ'.1 ≫ η.1))
      rw [PrelaxFunctor.map₂_comp, PrelaxFunctor.map₂_comp]
      have hθ' : (substFunctor θ hθ hθR).map₂ θ'.1 ∈ (grading gdeg' hhom).deg
          ((substFunctor θ hθ hθR).map F'.hom) ((substFunctor θ hθ hθR).map F.hom)
          (-(F.shift - F'.shift)) := by
        rw [neg_sub]
        exact hΨ θ'.2
      rw [stateTrace_comp_comm hloc hexch hR hdeg hhom (hΨ η.2) hθ' (c - F.shift)]
      congr 2
      ring)
  exact ⟨χ, fun f t e he hdeg0 => hχ _ _ _⟩

include hθ hθR hθdeg hloc hexch hR hdeg hhom in
/-- The numbers of states of a state model, carried along a substitution of generators: in the
situation of `PresentedBicategory.exists_stateTrace_subst`, for every integer `c` there is an
additive map on the morphisms from `a` to `b` of the split Grothendieck category of the shifted
1-morphisms of the first 2-category that sends the class `[f{t}]` to the number of the states
of degree `c - t` of the word of `f`. -/
theorem exists_stateCount_subst (a b : X) (c : ℤ) :
    letI := grading gdeg hh
    ∃ χ : ((SplitGrothendieck.mk (Shifted.mk (mk a : PresentedBicategory k act reg dom cod R)) :
          SplitGrothendieck (Shifted (PresentedBicategory k act reg dom cod R))) ⟶
        SplitGrothendieck.mk (Shifted.mk (mk b))) →+ k,
      ∀ (f : (mk a : PresentedBicategory k act reg dom cod R) ⟶ mk b) (t : ℤ),
        χ (SplitGrothendieck.classOfShiftedIdem f t (𝟙 f) (Category.id_comp _)
            (Grading.id_mem _)) =
          ((statesOfDeg act ok ldeg a f.1 (c - t)).card : k) := by
  let _ := grading gdeg hh
  obtain ⟨χ, hχ⟩ := exists_stateTrace_subst θ hθ hθR hh hθdeg hloc hexch hR hdeg hhom a b c
  refine ⟨χ, fun f t => (hχ f t (𝟙 f) _ _).trans ?_⟩
  have h1 : (substFunctor θ hθ hθR).map₂ (𝟙 f) = 𝟙 ((substFunctor θ hθ hθR).map f) :=
    PrelaxFunctor.map₂_id _ f
  exact (congrArg _ h1).trans (stateTrace_id hloc hexch hR _ _)

end PresentedBicategory
