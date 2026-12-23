import Canon.AlgebraicTopology.Quasicategory.Comma.WeakHomotopyPullback
import Canon.Lemmas.FoundationalLemmas.WeakHomotopyPullback.FullAtPoint
import Canon.Lemmas.FoundationalLemmas.WeakHomotopyPullback.NonConservative
import Canon.Lemmas.FoundationalLemmas.WeakHomotopyPullback.NonFull
import Canon.Lemmas.FoundationalLemmas.WeakPullback.NotFaithful
import Canon.Lemmas.FoundationalLemmas.WeakPullback.Wide
import Canon.Lemmas.SSet.IsofibrationExamples
import Canon.Lemmas.SSet.MappingSpacePoint
import Canon.Lemmas.SSet.MappingSpaceVertex
import Canon.Models.WeakHomotopyPullbackOverBase
import Mathlib.AlgebraicTopology.SimplicialSet.Horn

/-!
# Tests for weak homotopy pullbacks of quasi-categories

* Examples: the strict pullback of quasi-categories along an isofibration is a weak homotopy
  pullback. So for a cospan with an identity leg the other leg is one; over the point the product of
  two nerves is one; over a base `B` the product `E × F` is one for the cospan `E ⟶ B ⟵ B × F`,
  whose right leg is the projection. In an example over a Kan fibration the comparison functor is
  not faithful, so that full cannot be sharpened to fully faithful.
* The cospan: the empty simplicial set is not a weak homotopy pullback of the two points of the
  coherent isomorphism, which are equivalent: their inclusions are no isofibrations. Nor is it one
  when the left leg starts at the horn `Λ[2, 1]`, which is not a quasi-category. In some strict
  pullbacks of quasi-categories along other maps that are no isofibrations the comparison functor
  is not full, not full away from the point, or not conservative.
* Non-examples over the point, with a bijection on objects: the diagonal of the nerve of `[1]`, the
  empty simplicial set and the coherent isomorphism, which fail on vertices.
* Non-examples over the point, with a surjection on objects: the empty simplicial set; the cocycles
  of degree two, for which the comparison functor is full at the point and not at every `A`; and the
  nerve of the monoid `ℕ`, for which it is full for every `A` and not conservative.
* Consequences of the definition: a weak homotopy pullback is the same as a strict pullback along
  an isofibration with a quasi-category as the source of the left leg. So the vertices are the
  compatible pairs of vertices, and two weak homotopy pullbacks of one cospan are isomorphic over
  its legs; in the form with a surjection they are equivalent over its legs. Inner horns in a weak
  homotopy pullback have fillers, the definition is symmetric in two legs that are isofibrations,
  and the form with a bijection on objects implies the form with a surjection.
-/

namespace SSet

namespace WeakHomotopyPullbackSanity

universe u

open CategoryTheory SimplicialCategory MonoidalCategory CartesianMonoidalCategory Limits
  Simplicial Opposite

variable {E F B P : SSet.{u}}

/-- Post-composition with an identity induces the identity functor on homotopy categories. -/
theorem hoEHomMap_id (A X : SSet.{u}) : hoEHomMap A (𝟙 X) = 𝟭 _ := by
  simp only [hoEHomMap, eHomWhiskerLeft_id, CategoryTheory.Functor.map_id, Cat.Hom.id_toFunctor]

/-- The cospan `B = B ← F`: for an isofibration `q : F ⟶ B`, the object `F` itself with `q` and the
identity is a weak homotopy pullback of `𝟙 B` and `q`. -/
theorem isWeakHomotopyPullback_id_left {q : F ⟶ B} (hq : InfinityCat.IsIsofibration q) :
    IsWeakHomotopyPullback (𝟙 B) q q (𝟙 F) := by
  refine ⟨hq.2.1, hq, hq.1, by simp only [Category.id_comp, Category.comp_id],
    fun A x y h ↦ ?_, fun A z z' ↦ ?_, fun A z z' w ↦ ?_⟩
  · rw [hoEHomMap_id] at h
    rw [hoEHomMap_id]
    exact ⟨y, ⟨h.symm, rfl⟩, fun _ hz ↦ hz.2⟩
  · rw [hoEHomMap_id, hoEHomMap_id]
    intro u v h
    exact ⟨v, ((Arrow.mk_inj _ _).1 h).symm, rfl⟩
  · rw [hoEHomMap_id]
    exact fun _ hv ↦ hv

/-- Weak homotopy pullbacks are symmetric in the two legs of the cospan when the left leg is an
isofibration too. -/
theorem isWeakHomotopyPullback_symm {p : E ⟶ B} {q : F ⟶ B} {fst : P ⟶ E} {snd : P ⟶ F}
    (hp : InfinityCat.IsIsofibration p) (h : IsWeakHomotopyPullback p q fst snd) :
    IsWeakHomotopyPullback q p snd fst := by
  refine ⟨h.isofibration.1, hp, h.quasicategory, h.w.symm, fun A y x hxy ↦ ?_,
    fun A z z' v u huv ↦ ?_, fun A z z' w hv hu ↦ h.reflectsIso A w hu hv⟩
  · obtain ⟨z, hz, huniq⟩ := h.bijective_obj A x y hxy.symm
    exact ⟨z, ⟨hz.2, hz.1⟩, fun z' hz' ↦ huniq z' ⟨hz'.2, hz'.1⟩⟩
  · obtain ⟨w, hw₁, hw₂⟩ := h.full A u v huv.symm
    exact ⟨w, hw₂, hw₁⟩

/-- For quasi-categories `E` and `B` and any `p : E ⟶ B`, the cospan `E ⟶ B = B`, whose right leg
`𝟙 B` is an isofibration, has the weak homotopy pullback `E` with projections `𝟙 E` and `p`. -/
theorem isWeakHomotopyPullback_id_right [E.Quasicategory] [B.Quasicategory] (p : E ⟶ B) :
    IsWeakHomotopyPullback p (𝟙 B) (𝟙 E) p :=
  FoundationalLemmas.WeakPullback.isWeakHomotopyPullback_of_isPullback
    (InfinityCat.isIsofibration_isoMap _) (IsPullback.of_horiz_isIso ⟨by simp⟩)

/-- The form with a comparison functor bijective on objects implies the form with a comparison
functor surjective on objects. -/
theorem isWideWeakHomotopyPullback_of_isWeakHomotopyPullback {p : E ⟶ B} {q : F ⟶ B}
    {fst : P ⟶ E} {snd : P ⟶ F} (h : IsWeakHomotopyPullback p q fst snd) :
    IsWideWeakHomotopyPullback p q fst snd :=
  ⟨h.quasicategory_left, h.isofibration, h.quasicategory, h.w,
    fun A x y hxy ↦ (h.bijective_obj A x y hxy).exists, h.full, h.reflectsIso⟩

/-- Over the point: the product of the nerves of two categories, with its two projections, is a
weak homotopy pullback of the cospan `N C ⟶ * ⟵ N D`. -/
theorem isWeakHomotopyPullback_nerve_tensor (C D : Type) [Category.{0} C] [Category.{0} D] :
    IsWeakHomotopyPullback (toUnit (nerve C)) (toUnit (nerve D)) (fst (nerve C) (nerve D))
      (snd (nerve C) (nerve D)) :=
  ⟨inferInstance, ComplementaryLemmas.WeakPullback.isIsofibration_toUnit _,
    ProductOverPoint.quasicategory_nerve_tensor C D, toUnit_unique _ _,
    ProductOverPoint.bijective_obj _ _, ProductOverPoint.full _ _,
    ProductOverPoint.reflectsIso _ _⟩

/-- Over a base: for quasi-categories `E`, `B`, `F`, a map `p : E ⟶ B` and the projection
`B × F ⟶ B`, the product `E × F` with the projection to `E` and the map `p × F` is a weak homotopy
pullback. -/
theorem isWeakHomotopyPullback_whiskerRight {E B : SSet.{0}} (F : SSet.{0}) (p : E ⟶ B)
    [E.Quasicategory] [B.Quasicategory] [F.Quasicategory] :
    IsWeakHomotopyPullback p (fst B F) (fst E F) (p ▷ F) :=
  ⟨inferInstance, ComplementaryLemmas.WeakPullback.isIsofibration_fst B F,
    InfinityCat.quasicategory_tensorObj _ _, (whiskerRight_fst p F).symm,
    ProductOverBase.bijective_obj F p, ProductOverBase.full F p, ProductOverBase.reflectsIso F p⟩

/-- The example of the source's kind: the cospan `[2] ⟶ [1] ⟵ [1] × [1]` of nerves of finite
chains, with left leg the collapse of `1` and `2` and right leg the projection, which is an
isofibration, has the weak homotopy pullback `[2] × [1]`. -/
theorem isWeakHomotopyPullback_collapseNerve :
    IsWeakHomotopyPullback ProductOverBase.collapseNerve (fst (nerve (Fin 2)) (nerve (Fin 2)))
      (fst (nerve (Fin 3)) (nerve (Fin 2))) (ProductOverBase.collapseNerve ▷ nerve (Fin 2)) :=
  isWeakHomotopyPullback_whiskerRight _ _

/-- Non-instance: over the point, the nerve of `[1]` with both projections the identity is not a
weak homotopy pullback of two copies of itself: the pair of vertices `(0, 1)` has no preimage. -/
theorem not_isWeakHomotopyPullback_diagonal :
    ¬ IsWeakHomotopyPullback (toUnit (nerve (Fin 2))) (toUnit (nerve (Fin 2)))
      (𝟙 (nerve (Fin 2))) (𝟙 (nerve (Fin 2))) :=
  fun h ↦ ProductOverPoint.not_bijective_obj_diagonal h.bijective_obj

/-- The two composites to the base agree on vertices. -/
theorem app_fst_eq_app_snd {p : E ⟶ B} {q : F ⟶ B} {fst : P ⟶ E} {snd : P ⟶ F}
    (h : IsWeakHomotopyPullback p q fst snd) (z : P _⦋0⦌) :
    p.app _ (fst.app _ z) = q.app _ (snd.app _ z) :=
  congrArg (fun g : P ⟶ B ↦ g.app (op ⦋0⦌) z) h.w

/-- Every inner horn `Λ[2, 1]` in a weak homotopy pullback has a filler: two composable arrows
have a composite. -/
theorem exists_comp_ι_eq {p : E ⟶ B} {q : F ⟶ B} {fst : P ⟶ E} {snd : P ⟶ F}
    (h : IsWeakHomotopyPullback p q fst snd) (σ₀ : (Λ[2, 1] : SSet.{u}) ⟶ P) :
    ∃ σ : Δ[2] ⟶ P, σ₀ = Λ[2, 1].ι ≫ σ :=
  have := h.quasicategory
  Quasicategory.hornFilling (by decide) (by decide) σ₀

/-- On objects, the functor induced by `f` composes a map `A ⟶ X` with `f`. -/
theorem hoEHomMap_obj_hoEHomObj {A X Y : SSet.{u}} (g : A ⟶ X) (f : X ⟶ Y) :
    (hoEHomMap A f).obj (hoEHomObj A X g) = hoEHomObj A Y (g ≫ f) := by
  rw [hoEHomObj, hoEHomObj, ← eHomWhiskerLeft_app_homEquiv']
  rfl

/-- On vertices a weak homotopy pullback is the pullback: every pair of a vertex `e` of `E` and
a vertex `f` of `F` with `p e = q f` comes from exactly one vertex of `P` (the comparison functor
at `A = Δ[0]`, read on objects). -/
theorem existsUnique_vertex {p : E ⟶ B} {q : F ⟶ B} {fst : P ⟶ E} {snd : P ⟶ F}
    (h : IsWeakHomotopyPullback p q fst snd) (e : E _⦋0⦌) (f : F _⦋0⦌)
    (hef : p.app _ e = q.app _ f) :
    ∃! z : P _⦋0⦌, fst.app _ z = e ∧ snd.app _ z = f := by
  have v₀ : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  have hc : (const e : Δ[0] ⟶ E) ≫ p = (const f : Δ[0] ⟶ F) ≫ q := by
    rw [const_comp, const_comp, hef]
  obtain ⟨z, ⟨hz₁, hz₂⟩, huniq⟩ := h.bijective_obj Δ[0] (hoEHomObj _ _ (const e))
    (hoEHomObj _ _ (const f)) (by rw [hoEHomMap_obj_hoEHomObj, hoEHomMap_obj_hoEHomObj, hc])
  obtain ⟨φ, rfl⟩ := hoEHomObj_surjective _ _ z
  rw [hoEHomMap_obj_hoEHomObj] at hz₁ hz₂
  refine ⟨φ.app _ v₀, ⟨?_, ?_⟩, fun z' hz' ↦ ?_⟩
  · rw [← const_app_vertex e v₀, ← hoEHomObj_injective _ _ hz₁]
    rfl
  · rw [← const_app_vertex f v₀, ← hoEHomObj_injective _ _ hz₂]
    rfl
  · have h' := huniq (hoEHomObj _ _ (const z')) ⟨by rw [hoEHomMap_obj_hoEHomObj, const_comp, hz'.1],
      by rw [hoEHomMap_obj_hoEHomObj, const_comp, hz'.2]⟩
    rw [← hoEHomObj_injective _ _ h', const_app_vertex]

/-- Non-instance: for the cospan `Δ[0] = Δ[0] = Δ[0]` the empty simplicial set is not a weak
homotopy pullback, since the one compatible pair of vertices has no preimage. -/
theorem not_isWeakHomotopyPullback_bot :
    ¬ IsWeakHomotopyPullback (𝟙 (Δ[0] : SSet.{u})) (𝟙 Δ[0])
      (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι := fun h ↦ by
  obtain ⟨z, -, -⟩ := existsUnique_vertex h (stdSimplex.obj₀Equiv.symm 0)
    (stdSimplex.obj₀Equiv.symm 0) rfl
  exact z.2.elim

/-- Non-instance equivalent to the strict pullback: over the point, the coherent isomorphism is
equivalent to `Δ[0]`, but its two vertices map to the same pair, so the comparison functor is
surjective and not bijective on objects. -/
theorem not_isWeakHomotopyPullback_coherentIso :
    ¬ IsWeakHomotopyPullback (𝟙 (Δ[0] : SSet.{u})) (𝟙 Δ[0])
      (stdSimplex.isTerminalObj₀.from coherentIso) (stdSimplex.isTerminalObj₀.from coherentIso) :=
  fun h ↦ by
    obtain ⟨z, -, huniq⟩ := existsUnique_vertex h (stdSimplex.obj₀Equiv.symm 0)
      (stdSimplex.obj₀Equiv.symm 0) rfl
    have e : (coherentIso.x₀ : coherentIso.{u} _⦋0⦌) = coherentIso.x₁ :=
      (huniq _ ⟨stdSimplex.obj₀Equiv.injective (Fin.fin_one_eq_zero _ |>.trans
            (Fin.fin_one_eq_zero _).symm),
          stdSimplex.obj₀Equiv.injective (Fin.fin_one_eq_zero _ |>.trans
            (Fin.fin_one_eq_zero _).symm)⟩).trans
        (huniq _ ⟨stdSimplex.obj₀Equiv.injective (Fin.fin_one_eq_zero _ |>.trans
            (Fin.fin_one_eq_zero _).symm),
          stdSimplex.obj₀Equiv.injective (Fin.fin_one_eq_zero _ |>.trans
            (Fin.fin_one_eq_zero _).symm)⟩).symm
    have e' : WalkingIso.zero.{u} = WalkingIso.one :=
      congrArg (fun c : ComposableArrows WalkingIso.{u} 0 ↦ c.obj 0) e
    exact Bool.false_ne_true (congrArg (fun c : WalkingIso.{u} ↦ c.as.down) e')

/-- A weak homotopy pullback has the universal property of the pullback for maps out of every
simplicial set `A`: a pair of maps `x : A ⟶ E` and `y : A ⟶ F` with `x ≫ p = y ≫ q` factors
through `P` in exactly one way (the comparison functor at `A`, read on objects). -/
theorem existsUnique_lift {p : E ⟶ B} {q : F ⟶ B} {fst : P ⟶ E} {snd : P ⟶ F}
    (h : IsWeakHomotopyPullback p q fst snd) {A : SSet.{u}} (x : A ⟶ E) (y : A ⟶ F)
    (hxy : x ≫ p = y ≫ q) : ∃! z : A ⟶ P, z ≫ fst = x ∧ z ≫ snd = y := by
  obtain ⟨z, ⟨hz₁, hz₂⟩, huniq⟩ := h.bijective_obj A (hoEHomObj _ _ x) (hoEHomObj _ _ y)
    (by rw [hoEHomMap_obj_hoEHomObj, hoEHomMap_obj_hoEHomObj, hxy])
  obtain ⟨φ, rfl⟩ := hoEHomObj_surjective _ _ z
  rw [hoEHomMap_obj_hoEHomObj] at hz₁ hz₂
  refine ⟨φ, ⟨hoEHomObj_injective _ _ hz₁, hoEHomObj_injective _ _ hz₂⟩, fun ψ hψ ↦ ?_⟩
  exact hoEHomObj_injective _ _ (huniq (hoEHomObj _ _ ψ)
    ⟨by rw [hoEHomMap_obj_hoEHomObj, hψ.1], by rw [hoEHomMap_obj_hoEHomObj, hψ.2]⟩)

/-- A weak homotopy pullback square is a pullback square of simplicial sets. -/
theorem isPullback_of_isWeakHomotopyPullback {p : E ⟶ B} {q : F ⟶ B} {fst : P ⟶ E}
    {snd : P ⟶ F} (h : IsWeakHomotopyPullback p q fst snd) : IsPullback fst snd p q := by
  refine ⟨⟨h.w⟩, ⟨PullbackCone.IsLimit.mk _ (fun s ↦ (existsUnique_lift h s.fst s.snd
    s.condition).exists.choose) (fun s ↦ ?_) (fun s ↦ ?_) (fun s m hm₁ hm₂ ↦ ?_)⟩⟩
  · exact (existsUnique_lift h s.fst s.snd s.condition).exists.choose_spec.1
  · exact (existsUnique_lift h s.fst s.snd s.condition).exists.choose_spec.2
  · exact (existsUnique_lift h s.fst s.snd s.condition).unique ⟨hm₁, hm₂⟩
      (existsUnique_lift h s.fst s.snd s.condition).exists.choose_spec

/-- In every pullback square of simplicial sets, over any cospan, the comparison functor is
bijective on objects for every `A`. -/
theorem existsUnique_obj_of_isPullback {p : E ⟶ B} {q : F ⟶ B} {fst : P ⟶ E} {snd : P ⟶ F}
    (h : IsPullback fst snd p q) (A : SSet.{u}) (x : hoFunctor.obj (sHom A E))
    (y : hoFunctor.obj (sHom A F)) (hxy : (hoEHomMap A p).obj x = (hoEHomMap A q).obj y) :
    ∃! z, (hoEHomMap A fst).obj z = x ∧ (hoEHomMap A snd).obj z = y :=
  ComplementaryLemmas.WeakPullback.existsUnique_obj h A x y hxy

/-- Two copies of the coherent isomorphism glued along the edge `zero ⟶ one` meet in the nerve of
`[1]`: for this square the comparison functor is bijective on objects for every `A`. -/
theorem existsUnique_obj_walkingIsoEdge (A : SSet.{0})
    (x y : hoFunctor.obj (sHom A (nerve WalkingIso.{0})))
    (hxy : (hoEHomMap A (pushout.inl (nerveMap walkingIsoEdge) (nerveMap walkingIsoEdge))).obj x =
      (hoEHomMap A (pushout.inr (nerveMap walkingIsoEdge) (nerveMap walkingIsoEdge))).obj y) :
    ∃! z, (hoEHomMap A (nerveMap walkingIsoEdge)).obj z = x ∧
      (hoEHomMap A (nerveMap walkingIsoEdge)).obj z = y :=
  existsUnique_obj_of_isPullback isPullback_walkingIsoEdge A x y hxy

/-- Non-instance among the pullback squares whose right leg is no isofibration: glue two copies of
the coherent isomorphism along the edge `zero ⟶ one`. The two copies meet in the nerve of `[1]`, a
quasi-category, and the comparison functor is bijective on objects for every `A`
(`existsUnique_obj_walkingIsoEdge`); but it is not conservative at `A = Δ[0]`: the arrow `0 ⟶ 1` of
`[1]` is not invertible, while its images in the two copies are. -/
theorem not_isWeakHomotopyPullback_walkingIsoEdge :
    ¬ IsWeakHomotopyPullback (pushout.inl (nerveMap walkingIsoEdge) (nerveMap walkingIsoEdge))
      (pushout.inr (nerveMap walkingIsoEdge) (nerveMap walkingIsoEdge))
      (nerveMap walkingIsoEdge) (nerveMap walkingIsoEdge) := fun h ↦ by
  obtain ⟨z, z', w, hw⟩ := exists_not_isIso_hoSHomStdSimplexZeroNerve (C := Fin 2)
    (homOfLE (Fin.zero_le 1)) ⟨fun f ↦ absurd (leOfHom f) (by decide)⟩
  exact hw (h.reflectsIso Δ[0] w
    (isIso_of_hoSHomStdSimplexZeroNerve (fun f ↦ ⟨⟨(Codiscrete.iso _ _).hom, rfl, rfl⟩⟩) _)
    (isIso_of_hoSHomStdSimplexZeroNerve (fun f ↦ ⟨⟨(Codiscrete.iso _ _).hom, rfl, rfl⟩⟩) _))

/-- Non-instance among the pullback squares of quasi-categories whose right leg is no isofibration:
the nerve of the monoid `ℕ` maps to the quasi-category of labellings of pairs, whose homotopy
category has one morphism between two vertices. The strict fibre over the unmarked labelling is the
point (`FoundationalLemmas.NonFull.isPullback_mark`), while the endomorphism `2` of the monoid agrees
with the identity in the homotopy category of the base: it has no preimage at `A = Δ[0]`, and the
comparison functor is not full. -/
theorem not_isWeakHomotopyPullback_mark :
    ¬ IsWeakHomotopyPullback FoundationalLemmas.NonFull.mark FoundationalLemmas.NonFull.unmarked
      FoundationalLemmas.NonFull.base (𝟙 (Δ[0] : SSet.{0})) :=
  fun h ↦ FoundationalLemmas.NonFull.not_full (h.full Δ[0])

/-- The base of that square, the simplicial set of labellings of pairs, is a quasi-category, so
the failure of fullness is not caused by the base. -/
theorem quasicategory_markedPairs : FoundationalLemmas.NonFull.markedPairs.Quasicategory :=
  FoundationalLemmas.NonFull.quasicategory_markedPairs

/-- A weak homotopy pullback whose comparison functor at `A = Δ[0]` is not faithful: the strict
pullback of a Kan fibration of simplicial sets along itself, with a nontrivial loop that becomes
trivial in both projections. -/
theorem exists_isWeakHomotopyPullback_not_faithful :
    ∃ (P E B : SSet.{0}) (q : E ⟶ B) (fst snd : P ⟶ E), IsWeakHomotopyPullback q q fst snd ∧
      ∃ (z : hoFunctor.obj (sHom Δ[0] P)) (w : z ⟶ z), w ≠ 𝟙 z ∧
        (hoEHomMap Δ[0] fst).map w = 𝟙 _ ∧ (hoEHomMap Δ[0] snd).map w = 𝟙 _ :=
  FoundationalLemmas.WeakPullback.exists_not_faithful

/-- Non-instance among the pullback squares whose right leg is no isofibration: two copies of the
simplicial set of labellings of edges glued along the nerve of the monoid `ℕ` meet in that nerve
(`FoundationalLemmas.NonConservative.isPullback_label`), and the comparison functor is full for
every `A` (`FoundationalLemmas.NonConservative.full_square`); but the endomorphism `0` is not
invertible, while all morphisms of the two copies are. -/
theorem not_isWeakHomotopyPullback_label :
    ¬ IsWeakHomotopyPullback
      (pushout.inl FoundationalLemmas.NonConservative.label FoundationalLemmas.NonConservative.label)
      (pushout.inr FoundationalLemmas.NonConservative.label FoundationalLemmas.NonConservative.label)
      FoundationalLemmas.NonConservative.label FoundationalLemmas.NonConservative.label :=
  fun h ↦ FoundationalLemmas.NonConservative.not_reflectsIso (h.reflectsIso Δ[0])

/-- Non-instance among the pullback squares of quasi-categories whose right leg is no isofibration:
the two-cocycles are the strict fibre of the coboundary of cochains over zero. The comparison
functor is full at `A = Δ[0]` (`FoundationalLemmas.FullAtPoint.full_point`); at the boundary of the
tetrahedron two cocycles need not be joined by an arrow. -/
theorem not_isWeakHomotopyPullback_cocycles :
    ¬ IsWeakHomotopyPullback FoundationalLemmas.FullAtPoint.coboundaryMap
      FoundationalLemmas.FullAtPoint.zeroPoint FoundationalLemmas.FullAtPoint.cornerToCochains
      FoundationalLemmas.FullAtPoint.cornerToPoint :=
  fun h ↦ FoundationalLemmas.FullAtPoint.not_full_boundary (h.full _)

/-- Two weak homotopy pullbacks of one cospan are isomorphic over its two legs in exactly one
way. -/
theorem existsUnique_iso {p : E ⟶ B} {q : F ⟶ B} {fst : P ⟶ E} {snd : P ⟶ F} {P' : SSet.{u}}
    {fst' : P' ⟶ E} {snd' : P' ⟶ F} (h : IsWeakHomotopyPullback p q fst snd)
    (h' : IsWeakHomotopyPullback p q fst' snd') :
    ∃! e : P ≅ P', e.hom ≫ fst' = fst ∧ e.hom ≫ snd' = snd :=
  have hP := isPullback_of_isWeakHomotopyPullback h
  have hP' := isPullback_of_isWeakHomotopyPullback h'
  ⟨hP.isoIsPullback _ _ hP', ⟨hP.isoIsPullback_hom_fst _ _ hP', hP.isoIsPullback_hom_snd _ _ hP'⟩,
    fun e he ↦ Iso.ext (hP'.hom_ext (by rw [he.1, hP.isoIsPullback_hom_fst])
      (by rw [he.2, hP.isoIsPullback_hom_snd]))⟩

/-- The form with a surjection on objects is strictly wider: over the point, the coherent
isomorphism is a weak homotopy pullback of two points in that sense, and it is not one in the
sense with a bijection on objects. -/
theorem isWideWeakHomotopyPullback_coherentIso_and_not :
    IsWideWeakHomotopyPullback (𝟙 (Δ[0] : SSet.{0})) (𝟙 Δ[0])
      (stdSimplex.isTerminalObj₀.from coherentIso) (stdSimplex.isTerminalObj₀.from coherentIso) ∧
    ¬ IsWeakHomotopyPullback (𝟙 (Δ[0] : SSet.{0})) (𝟙 Δ[0])
      (stdSimplex.isTerminalObj₀.from coherentIso) (stdSimplex.isTerminalObj₀.from coherentIso) :=
  ⟨FoundationalLemmas.WeakPullback.isWideWeakHomotopyPullback_coherentIso,
    not_isWeakHomotopyPullback_coherentIso⟩

end WeakHomotopyPullbackSanity

end SSet

namespace ComplementaryLemmas.WeakHomotopyPullback

universe u

open CategoryTheory SimplicialCategory MonoidalCategory CartesianMonoidalCategory Limits
  Simplicial Opposite SSet SSet.WeakHomotopyPullbackSanity

variable {E F B P : SSet.{u}}

/-- The source's existence lemma, with its converse: a weak homotopy pullback is the same as a
strict pullback of quasi-categories along an isofibration. -/
theorem isWeakHomotopyPullback_iff {p : E ⟶ B} {q : F ⟶ B} {fst : P ⟶ E} {snd : P ⟶ F} :
    IsWeakHomotopyPullback p q fst snd ↔
      E.Quasicategory ∧ InfinityCat.IsIsofibration q ∧ IsPullback fst snd p q :=
  ⟨fun h ↦ ⟨h.quasicategory_left, h.isofibration, isPullback_of_isWeakHomotopyPullback h⟩,
    fun ⟨_, hq, sq⟩ ↦ FoundationalLemmas.WeakPullback.isWeakHomotopyPullback_of_isPullback hq sq⟩

/-- The inclusion of a point of the coherent isomorphism is not an isofibration: the isomorphism to
the other point starts there and does not lift. -/
theorem not_isIsofibration_const_coherentIso :
    ¬ InfinityCat.IsIsofibration (const coherentIso.x₀ : (Δ[0] : SSet.{u}) ⟶ coherentIso) :=
  fun ⟨_, _, _, h⟩ ↦ by
    obtain ⟨x, e, -, he⟩ := h (stdSimplex.obj₀Equiv.symm 0) _ coherentIso.hom
      ⟨coherentIso.invStructHom⟩
    have h₁ := coherentIso.hom.tgt_eq.symm.trans ((congrArg (coherentIso.δ 0) he.symm).trans
      (δ_naturality_apply (const coherentIso.x₀) 0 e.edge).symm)
    have h₂ : WalkingIso.one.{u} = WalkingIso.zero :=
      congrArg (fun c : ComposableArrows WalkingIso.{u} 0 ↦ c.obj 0) h₁
    exact Bool.false_ne_true (congrArg (fun c : WalkingIso.{u} ↦ c.as.down) h₂.symm)

/-- Non-instance for want of an isofibration alone: the two points of the coherent isomorphism are
equivalent, and the strict pullback of their inclusions is the empty simplicial set, which is not a
weak homotopy pullback. -/
theorem not_isWideWeakHomotopyPullback_bot_coherentIso :
    ¬ IsWideWeakHomotopyPullback (const coherentIso.x₁ : (Δ[0] : SSet.{u}) ⟶ coherentIso)
      (const coherentIso.x₀) (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι
      (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι :=
  fun h ↦ not_isIsofibration_const_coherentIso h.isofibration

/-- The same non-instance for the form with a bijection on objects. -/
theorem not_isWeakHomotopyPullback_bot_coherentIso :
    ¬ IsWeakHomotopyPullback (const coherentIso.x₁ : (Δ[0] : SSet.{u}) ⟶ coherentIso)
      (const coherentIso.x₀) (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι
      (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι :=
  fun h ↦ not_isIsofibration_const_coherentIso h.isofibration

/-- The inner horn `Λ[2, 1]` is not a quasi-category: its identity does not extend to `Δ[2]`, since
the image of the top simplex would have all three vertices, which no simplex of the horn has. -/
theorem not_quasicategory_horn : ¬ (Λ[2, 1] : SSet.{u}).Quasicategory := fun _ ↦ by
  obtain ⟨σ, hσ⟩ := Quasicategory.hornFilling (S := (Λ[2, 1] : SSet.{u})) (n := 2) (i := 1)
    (by decide) (by decide) (𝟙 _)
  let id₂ : Δ[2] _⦋2⦌ := stdSimplex.objEquiv.symm (𝟙 _)
  have hv (k : Fin 3) : ((σ.app _ id₂).1 : Δ[2] _⦋2⦌) k = k := by
    let f := (SimplexCategory.const ⦋0⦌ ⦋2⦌ k).op
    have hm : Δ[2].map f id₂ ∈ (Λ[2, 1] : Δ[2].Subcomplex).obj _ := by
      rw [horn_obj_zero]
      trivial
    have h1 : σ.app _ (Δ[2].map f id₂) = ⟨_, hm⟩ :=
      (congr_arg (fun t ↦ t.app _ (⟨_, hm⟩ : (Λ[2, 1] : SSet.{u}) _⦋0⦌)) hσ).symm
    exact congr_arg (fun t : (Λ[2, 1] : SSet.{u}) _⦋0⦌ ↦ (t.1 : Δ[2] _⦋0⦌) 0)
      ((NatTrans.naturality_apply σ f id₂).symm.trans h1)
  exact (σ.app _ id₂).2 (Set.eq_univ_of_forall fun j ↦ Or.inl ⟨j, hv j⟩)

/-- Non-instance for want of a quasi-category on the left alone: the strict pullback of the horn
`Λ[2, 1]` and the empty simplicial set over the point. -/
theorem not_isWideWeakHomotopyPullback_horn :
    ¬ IsWideWeakHomotopyPullback (stdSimplex.isTerminalObj₀.from (Λ[2, 1] : SSet.{u}))
      (stdSimplex.isTerminalObj₀.from _) (⊥ : (Λ[2, 1] : SSet.{u}).Subcomplex).ι (𝟙 _) :=
  fun h ↦ not_quasicategory_horn h.quasicategory_left

/-- Two maps into a weak homotopy pullback, in the sense with a surjection on objects, with the same
projections are naturally equivalent. -/
theorem areNaturallyEquivalent_of_comp_eq {p : E ⟶ B} {q : F ⟶ B} {fst : P ⟶ E} {snd : P ⟶ F}
    (h : IsWideWeakHomotopyPullback p q fst snd) {A : SSet.{u}} {a b : A ⟶ P}
    (h₁ : a ≫ fst = b ≫ fst) (h₂ : a ≫ snd = b ≫ snd) :
    InfinityCat.AreNaturallyEquivalent a b := by
  have e₁ : (hoEHomMap A fst).obj (hoEHomObj A P a) = (hoEHomMap A fst).obj (hoEHomObj A P b) := by
    rw [hoEHomMap_obj_hoEHomObj, hoEHomMap_obj_hoEHomObj, h₁]
  have e₂ : (hoEHomMap A snd).obj (hoEHomObj A P a) = (hoEHomMap A snd).obj (hoEHomObj A P b) := by
    rw [hoEHomMap_obj_hoEHomObj, hoEHomMap_obj_hoEHomObj, h₂]
  have e₃ (z : hoFunctor.obj (sHom A P)) : (hoEHomMap A p).obj ((hoEHomMap A fst).obj z) =
      (hoEHomMap A q).obj ((hoEHomMap A snd).obj z) := by
    obtain ⟨c, rfl⟩ := hoEHomObj_surjective A P z
    simp only [hoEHomMap_obj_hoEHomObj, Category.assoc, h.w]
  obtain ⟨w, hw₁, hw₂⟩ := h.full A (eqToHom e₁) (eqToHom e₂) (by
    rw [eqToHom_map, eqToHom_map]
    exact (Arrow.mk_eq_mk_iff _ _).2 ⟨e₃ _, e₃ _, by simp⟩)
  have hw : IsIso w := h.reflectsIso A w (hw₁ ▸ inferInstance) (hw₂ ▸ inferInstance)
  have := h.quasicategory
  exact InfinityCat.areNaturallyEquivalent_of_iso (@asIso _ _ _ _ w hw)

/-- Two weak homotopy pullbacks of one cospan, in the sense with a surjection on objects, are
equivalent over its two legs. -/
theorem exists_isEquivalence {p : E ⟶ B} {q : F ⟶ B} {fst : P ⟶ E} {snd : P ⟶ F} {P' : SSet.{u}}
    {fst' : P' ⟶ E} {snd' : P' ⟶ F} (h : IsWideWeakHomotopyPullback p q fst snd)
    (h' : IsWideWeakHomotopyPullback p q fst' snd') :
    ∃ f : P ⟶ P', InfinityCat.IsEquivalence f ∧ f ≫ fst' = fst ∧ f ≫ snd' = snd := by
  have lift {P P' : SSet.{u}} {fst : P ⟶ E} {snd : P ⟶ F} {fst' : P' ⟶ E} {snd' : P' ⟶ F}
      (h : IsWideWeakHomotopyPullback p q fst snd)
      (h' : IsWideWeakHomotopyPullback p q fst' snd') :
      ∃ f : P ⟶ P', f ≫ fst' = fst ∧ f ≫ snd' = snd := by
    obtain ⟨z, hz₁, hz₂⟩ := h'.surjective_obj P (hoEHomObj _ _ fst) (hoEHomObj _ _ snd)
      (by rw [hoEHomMap_obj_hoEHomObj, hoEHomMap_obj_hoEHomObj, h.w])
    obtain ⟨f, rfl⟩ := hoEHomObj_surjective _ _ z
    rw [hoEHomMap_obj_hoEHomObj] at hz₁ hz₂
    exact ⟨f, hoEHomObj_injective _ _ hz₁, hoEHomObj_injective _ _ hz₂⟩
  obtain ⟨f, hf₁, hf₂⟩ := lift h h'
  obtain ⟨g, hg₁, hg₂⟩ := lift h' h
  exact ⟨f, ⟨h.quasicategory, h'.quasicategory, g,
    areNaturallyEquivalent_of_comp_eq h (by simp [hf₁, hg₁]) (by simp [hf₂, hg₂]),
    areNaturallyEquivalent_of_comp_eq h' (by simp [hf₁, hg₁]) (by simp [hf₂, hg₂])⟩, hf₁, hf₂⟩

/-- The category of maps into the point has invertible arrows only. -/
theorem isIso_hoPoint {A : SSet.{0}} {z z' : hoFunctor.obj (sHom A (Δ[0] : SSet.{0}))}
    (w : z ⟶ z') : IsIso w := by
  obtain ⟨hz⟩ := FoundationalLemmas.FullAtPoint.nonempty_unique_hom_point A z z
  obtain ⟨hz'⟩ := FoundationalLemmas.FullAtPoint.nonempty_unique_hom_point A z' z'
  obtain ⟨hi⟩ := FoundationalLemmas.FullAtPoint.nonempty_unique_hom_point A z' z
  exact ⟨hi.default, (hz.uniq _).trans (hz.uniq _).symm, (hz'.uniq _).trans (hz'.uniq _).symm⟩

/-- Non-instance failing the surjection on objects alone: the empty simplicial set over the
point. -/
theorem not_isWideWeakHomotopyPullback_bot :
    ¬ IsWideWeakHomotopyPullback (𝟙 (Δ[0] : SSet.{u})) (𝟙 Δ[0])
      (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι := fun h ↦ by
  obtain ⟨z, -, -⟩ := h.surjective_obj Δ[0] (hoEHomObj _ _ (𝟙 _)) (hoEHomObj _ _ (𝟙 _)) rfl
  obtain ⟨f, -⟩ := hoEHomObj_surjective _ _ z
  exact (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)).2.elim

/-- Non-instance failing fullness alone, and not at the point: over the point, the simplicial set of
cocycles of degree two. It has one vertex up to edges, while two maps from the boundary of the
tetrahedron to it need not be joined by an arrow. -/
theorem not_isWideWeakHomotopyPullback_cocycles :
    ¬ IsWideWeakHomotopyPullback (𝟙 (Δ[0] : SSet.{0})) (𝟙 Δ[0])
      FoundationalLemmas.FullAtPoint.cornerToPoint FoundationalLemmas.FullAtPoint.cornerToPoint :=
  fun h ↦ FoundationalLemmas.FullAtPoint.not_full_boundary fun u v _ ↦ by
    obtain ⟨w, -, hw⟩ := h.full _ v v rfl
    obtain ⟨hu⟩ := FoundationalLemmas.FullAtPoint.nonempty_unique_hom_cochains _ _ _ _
    exact ⟨w, (hu.uniq _).trans (hu.uniq u).symm, hw⟩

/-- Non-instance failing conservativity alone: over the point, the nerve of the monoid `ℕ`. Any two
maps into it are joined by an arrow, through the absorbing element `0`, which is not invertible. -/
theorem not_isWideWeakHomotopyPullback_nat :
    ¬ IsWideWeakHomotopyPullback (𝟙 (Δ[0] : SSet.{0})) (𝟙 Δ[0])
      (stdSimplex.isTerminalObj₀.from (nerve (SingleObj ℕ)))
      (stdSimplex.isTerminalObj₀.from (nerve (SingleObj ℕ))) :=
  fun h ↦ FoundationalLemmas.NonConservative.not_reflectsIso fun w _ _ ↦
    h.reflectsIso Δ[0] w (isIso_hoPoint _) (isIso_hoPoint _)

end ComplementaryLemmas.WeakHomotopyPullback
