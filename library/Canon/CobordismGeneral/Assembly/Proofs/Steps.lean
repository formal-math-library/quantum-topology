import Canon.CobordismLow.DimensionTwo.Proofs.Assembly.Steps

/-!
# Evaluation along a filtration of any length

A diagram filtered by subdiagrams: the first step attaches a cell with chosen components, the
second extends maps over the components so chosen and every map out of it lies over them, and
each later step does not change the maps into the target. Then evaluation at a vertex of the
bottom is a weak equivalence on the maps out of the top as soon as it is one on the pairs of a map
out of the bottom and a chosen cell. For framed functions the first step is the cap, the second
the cancelling pairs of indices zero and one, and the later ones those of higher indices, where
the components are forced by the exchange principle.

## Main results

* `CobordismGeneral.Assembly.isWeakEquivalence_precomp_of_pairs`: a step of pairs into which
  every map puts chosen components does not change maps into the target.
* `CobordismGeneral.Assembly.isWeakEquivalence_precomp_of_steps`
* `CobordismGeneral.Assembly.isWeakEquivalence_evalAt_of_filtration`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HigherCat HomotopicalAlgebra
  CobordismLow CobordismLow.Local
open Canon (mapSpace componentsSubcomplex componentsLift)

namespace CobordismGeneral.Assembly

variable {N : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} N}

/-- The inclusion of all components is an isomorphism. -/
theorem isIso_componentsSubcomplex_ι (K : SSet.{0}) {S : Set (SSet.π₀ K)} (h : S = Set.univ) :
    IsIso (componentsSubcomplex K S).ι := by
  subst h
  exact ⟨componentsLift Set.univ (𝟙 _) fun _ ↦ Set.mem_univ _,
    (cancel_mono (componentsSubcomplex _ Set.univ).ι).1 rfl, Canon.componentsLift_ι _ _ _⟩

/-- A map along which maps extend over all components restricts to a weak equivalence. -/
theorem isWeakEquivalence_precomp_of_extendsOver (hC : IsTarget C) {X Y : Diagram N} {α : X ⟶ Y}
    [Mono α] (h : ExtendsOver C Set.univ α) :
    Canon.IsWeakEquivalence (mapSpace.precomp α (model C)) := by
  have := isIso_componentsSubcomplex_ι (mapSpace X (model C)) (S := Set.univ) rfl
  have h' := h.isWeakEquivalence_eval_of_forall hC (e := 𝟙 _) Set.preimage_univ
    (by rw [Category.comp_id]; exact .of_isIso _)
  rwa [Category.comp_id] at h'

/-- **A step of pairs with forced components.** If maps extend along a configuration over `T₀`,
`inc` attaches families of it along `w`, and every map puts the members of these families in
`T₀`, restriction along `inc` is a weak equivalence of the maps into the target. -/
theorem isWeakEquivalence_precomp_of_pairs (hC : IsTarget C) {O L B X Y : Diagram N}
    {l : O ⟶ L} {b : L ⟶ B} [Mono b] {S : SSet.{0}} {w : O ⋙ tensorRight S ⟶ X} {inc : X ⟶ Y}
    [Mono inc] (hw : IsPairAttached w (Functor.whiskerRight l (tensorRight S))
      (Functor.whiskerRight b (tensorRight S)) inc)
    {T₀ : Set (SSet.π₀ (mapSpace O (model C)))} (hb : ExtendsOver C (classesOver l T₀) b)
    (hforced : ∀ y : (mapSpace X (model C)) _⦋0⦌,
      SSet.π₀.mk y ∈ classesOver w (pointClasses T₀ S)) :
    Canon.IsWeakEquivalence (mapSpace.precomp inc (model C)) := by
  have := mono_whiskerRight b S
  refine isWeakEquivalence_precomp_of_extendsOver hC (hw.extendsOver_family hC hb fun c _ ↦ ?_)
  obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective c
  exact hforced y

variable {D : Diagram N} {F : ℕ → Sub D}

/-- Steps which do not change maps into a target compose. -/
theorem isWeakEquivalence_precomp_of_steps (hF : Monotone F) {a b : ℕ} (hab : a ≤ b)
    (h : ∀ k, a ≤ k → k < b →
      Canon.IsWeakEquivalence (mapSpace.precomp (Sub.homOfLE (hF k.le_succ)) (model C))) :
    Canon.IsWeakEquivalence (mapSpace.precomp (Sub.homOfLE (hF hab)) (model C)) := by
  induction b, hab using Nat.le_induction with
  | base =>
    rw [show Sub.homOfLE (hF (le_refl a)) = 𝟙 _ from rfl, Canon.mapSpace.precomp_id]
    exact .of_isIso _
  | succ b hab ih =>
    rw [show Sub.homOfLE (hF (hab.trans b.le_succ)) =
      Sub.homOfLE (hF hab) ≫ Sub.homOfLE (hF b.le_succ) from rfl, Canon.mapSpace.precomp_comp]
    exact (h b hab b.lt_succ_self).comp (ih fun k hk hkb ↦ h k hk (hkb.trans b.lt_succ_self))

/-- **Evaluation along a filtration.** Let `F 1` be, up to a local map, `F 0` with a cell
attached, let maps extend to `F 2` over the components `U` of the cell and every map out of `F 2`
lie over them, and let the later steps not change maps into `C`. If evaluation at the vertex `x`
is a weak equivalence on the pairs of a map out of `F 0` and a cell in `U`, it is one on the maps
out of `F top`. -/
theorem isWeakEquivalence_evalAt_of_filtration (hC : IsTarget C) (hF : Monotone F) {top : ℕ}
    (htop : 2 ≤ top) {O B : Diagram N} {v : O ⟶ (F 0).toDiagram} {i : O ⟶ B} [Mono i]
    {cap : B ⟶ (F 1).toDiagram}
    (hattach : ∃ (P : Diagram N) (a : (F 0).toDiagram ⟶ P) (c : B ⟶ P)
      (e : P ⟶ (F 1).toDiagram), IsPushout v i a c ∧ IsLocal e ∧
        a ≫ e = Sub.homOfLE (hF (Nat.zero_le 1)) ∧ c ≫ e = cap)
    (U : Set (SSet.π₀ (mapSpace B (model C))))
    {d : Index N} (x : ((F 0).toDiagram.obj d) _⦋0⦌)
    (hbase : Canon.IsWeakEquivalence
      ((componentsSubcomplex (pullback (mapSpace.precomp v (model C))
        (mapSpace.precomp i (model C))) (SSet.mapπ₀ (pullback.snd _ _) ⁻¹' U)).ι ≫
        pullback.fst _ _ ≫ mapSpace.precomp (Slices.elementMap x) (model C)))
    (hone : ExtendsOver C (classesOver cap U) (Sub.homOfLE (hF (Nat.le_succ 1))))
    (hforced : ∀ y : (mapSpace (F 2).toDiagram (model C)) _⦋0⦌,
      SSet.π₀.mk y ∈ classesOver (cap ≫ Sub.homOfLE (hF (Nat.le_succ 1))) U)
    (hstep : ∀ k, 2 ≤ k → k < top →
      Canon.IsWeakEquivalence (mapSpace.precomp (Sub.homOfLE (hF k.le_succ)) (model C))) :
    IsWeakEquivalence (coherentNat.evalAt (F := (F top).toDiagram)
      (G := Functor.uncurry.obj C) d
      (((Sub.homOfLE (hF (Nat.zero_le top))).app d).app (op ⦋0⦌) x)) := by
  obtain ⟨P, a, c, e, sq, he, hae, rfl⟩ := hattach
  have h₁ := isWeakEquivalence_eval_of_attached hC sq he U hbase
  rw [hae, ← Canon.mapSpace.precomp_comp, Local.elementMap_comp] at h₁
  have h₂ := hone.isWeakEquivalence_eval_of_forall hC (Set.eq_univ_of_forall fun y ↦ by
    obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective y
    rw [← classesOver_comp]
    exact hforced y) h₁
  have h₃ := (isWeakEquivalence_precomp_of_steps hF htop hstep).comp h₂
  rw [← Canon.mapSpace.precomp_comp, ← Canon.mapSpace.precomp_comp, Local.elementMap_comp,
    Local.elementMap_comp] at h₃
  rw [← Slices.elementMap_app_id
    (((Sub.homOfLE (hF (Nat.zero_le top))).app d).app (op ⦋0⦌) x), isWeakEquivalence_evalAt_iff]
  exact h₃

end CobordismGeneral.Assembly
