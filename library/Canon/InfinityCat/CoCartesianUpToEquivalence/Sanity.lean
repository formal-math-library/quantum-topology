import Canon.InfinityCat.CoCartesianUpToEquivalence
import Canon.InfinityCat.CoCartesian.Sanity
import Canon.InfinityCat.CoCartesianMorphism
import Canon.InfinityCat.Equivalence.Sanity
import Canon.InfinityCat.FinPointed
import Canon.Lemmas.FoundationalLemmas.CoCartesianExamples.ArrowTarget
import Canon.Lemmas.FoundationalLemmas.CoCartesianUpToEquivalence.EquivalenceInvariance
import Canon.Lemmas.FoundationalLemmas.CoCartesianUpToEquivalence.Invariance
import Canon.Lemmas.FoundationalLemmas.CoCartesianUpToEquivalence.LocallyCoCartesian
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.EdgeColouringsPoint
import Canon.Lemmas.InfinityCat.NerveEdges
import Mathlib.AlgebraicTopology.SimplicialSet.CoherentIso

/-!
# Tests for coCartesian fibrations with lifts up to equivalence

* CoCartesian morphisms of a map. A coCartesian edge of an inner fibration of a quasicategory
  is coCartesian for it as a map; every morphism is coCartesian for an equivalence.  For a
  monotone map of preordered sets, whatever the factorisation, the morphism `x ≤ y` is
  coCartesian exactly when `y` is below every `z` above `x` whose image is above the image of
  `y`: this is the horn-filling condition.
* Independence of the factorisation. A morphism of quasicategories is coCartesian for a map
  exactly when it is so after every factorisation; for an inner fibration these are its
  coCartesian edges, and an isofibration is a coCartesian fibration up to equivalence exactly
  when it is a coCartesian fibration of Higher Topos Theory.
* General properties. A coCartesian fibration with lifts up to equivalence is a map of
  quasicategories, so the inclusion of the empty part of the horn `Λ[2, 1]` is not one.  A
  coCartesian fibration of Higher Topos Theory between quasicategories, whose lifts lie over the
  given morphisms, is one; so are every equivalence and the composite of an equivalence followed
  by one.
* A map that is not an inner fibration. The inclusion of a vertex in the Kan complex of
  colourings of edges is an equivalence and a coCartesian fibration with lifts up to
  equivalence, and it is not an inner fibration.
* Ordinary categories. The map of nerves induced by a functor `P` is a coCartesian fibration
  with lifts up to equivalence as soon as every morphism out of `P x` is, up to an isomorphism
  at its target, the image of a morphism out of `x` that is coCartesian in the sense of
  ordinary category theory.
* Partial orders. For a monotone map to a partial order the condition is that every `p` above
  the image of `x` is the image of a least element above `x` whose image is above `p`.  The
  inclusion of the end point in the order `false < true` is an example, the inclusion of the
  starting point is not, and neither is nonemptiness of the subsets of a two-element set.
* Locally coCartesian lifts are not enough: the square of subsets of a two-element set over
  `0 < 1 < 2` has above every element a least one over each larger point and is no example.
* Arrows of a category. The target functor is a coCartesian fibration with lifts up to
  equivalence, a morphism being coCartesian for it exactly when its side at the sources is
  invertible; in particular not every morphism has to be coCartesian, as for `false < true` over
  a point.
* Uniqueness. Two coCartesian lifts of a morphism for an inner fibration differ by an invertible
  morphism.
* Lifts up to equivalence. The inclusion of one of the two objects of the category with two
  isomorphic objects is a coCartesian fibration with lifts up to equivalence, but the
  isomorphism to the other object has no lift lying over it.  The category with two isomorphic
  objects over a point shows that lifts need not be unique on the nose.  The inclusion of the
  object in the category of the multiplicative monoid of natural numbers is not one: matching
  the target of a morphism up to equivalence is not enough.  Nor is an inverse on one side: the
  inclusion of `⟨0⟩` in pointed finite sets is not one.
-/

namespace InfinityCat.CoCartesianUpToEquivalenceSanity

universe v u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

variable {C D : SSet.{u}}

/-! ### CoCartesian morphisms of a map -/

/-- A coCartesian edge of an inner fibration out of a quasicategory is coCartesian for it as a
map: the map factors through itself by the identity. -/
theorem isCoCartesianEdgeOfFunctor_of_isCoCartesianEdge [Quasicategory C] {p : C ⟶ D}
    [InnerFibration p] {f : C _⦋1⦌} (h : IsCoCartesianEdge p f) :
    IsCoCartesianEdgeOfFunctor p f :=
  ⟨C, 𝟙 C, p, EquivalenceSanity.isEquivalence_id C, Category.id_comp p, inferInstance, h⟩

/-- A `p`-coCartesian morphism of a quasicategory, for an inner fibration `p`, is coCartesian
for `p` as a map. -/
theorem isCoCartesianEdgeOfFunctor_of_isCoCartesianMorphism [Quasicategory C] {p : C ⟶ D}
    {f : C _⦋1⦌} (h : IsCoCartesianMorphism p f) : IsCoCartesianEdgeOfFunctor p f :=
  ⟨C, 𝟙 C, p, EquivalenceSanity.isEquivalence_id C, Category.id_comp p, h.1, h.2⟩

/-- Every morphism is coCartesian for an equivalence: the equivalence factors through the
identity of its target, for which every edge is coCartesian. -/
theorem isCoCartesianEdgeOfFunctor_of_isEquivalence {π : C ⟶ D} (h : IsEquivalence π)
    (f : C _⦋1⦌) : IsCoCartesianEdgeOfFunctor π f :=
  ⟨D, π, 𝟙 D, h, Category.comp_id π, inferInstance, isCoCartesianEdge_id _⟩

/-- A map with a coCartesian morphism has a quasicategory as its source. -/
theorem quasicategory_of_isCoCartesianEdgeOfFunctor {π : C ⟶ D} {f : C _⦋1⦌}
    (h : IsCoCartesianEdgeOfFunctor π f) : Quasicategory C := by
  obtain ⟨C', j, p, hj, -⟩ := h
  exact hj.1

/-- The factorisation does not matter: between quasicategories a morphism is coCartesian for a map
exactly when its image is a coCartesian edge for every inner fibration through which the map
factors by an equivalence. -/
theorem isCoCartesianEdgeOfFunctor_iff_forall [Quasicategory C] [Quasicategory D] {π : C ⟶ D}
    (f : C _⦋1⦌) :
    IsCoCartesianEdgeOfFunctor π f ↔ ∀ (C' : SSet.{u}) (j : C ⟶ C') (p : C' ⟶ D),
      IsEquivalence j → j ≫ p = π → InnerFibration p → IsCoCartesianEdge p (j.app _ f) :=
  FoundationalLemmas.isCoCartesianEdgeOfFunctor_iff_forall f

/-- For an inner fibration of quasicategories the coCartesian morphisms of the map are exactly
its coCartesian edges. -/
theorem isCoCartesianEdgeOfFunctor_iff_isCoCartesianEdge [Quasicategory C] [Quasicategory D]
    {π : C ⟶ D} [InnerFibration π] (f : C _⦋1⦌) :
    IsCoCartesianEdgeOfFunctor π f ↔ IsCoCartesianEdge π f :=
  FoundationalLemmas.isCoCartesianEdgeOfFunctor_iff_isCoCartesianEdge f

section Preorder

variable {P Q : Type u} [Preorder P] [Preorder Q]

/-- For a monotone map `f : Q → P` of preordered sets, a morphism from `x` to `y` is
coCartesian for the map of nerves exactly when `y` is below every `z` above `x` whose image is
above the image of `y`.  The condition does not mention the factorisation of the map. -/
theorem isCoCartesianEdgeOfFunctor_nerveMap_monotone_iff (f : Q → P) (hf : Monotone f)
    {a b : ComposableArrows Q 0} (e : (nerve Q).Edge a b) :
    IsCoCartesianEdgeOfFunctor (nerveMap hf.functor) e.edge ↔
      ∀ z : Q, nerveEquiv a ≤ z → f (nerveEquiv b) ≤ f z → nerveEquiv b ≤ z := by
  constructor
  · rintro ⟨C', j, p, hj, hjp, hp, hc⟩ z hxz hyz
    obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective a
    obtain ⟨y, rfl⟩ := nerveEquiv.symm.surjective b
    obtain ⟨f', rfl⟩ := nerve.edgeMk_surjective e
    obtain ⟨-, -, G, hη, -⟩ := hj
    have key : ∀ {n : SimplexCategoryᵒᵖ} (s : (nerve Q).obj n),
        p.app _ (j.app _ s) = (nerveMap hf.functor).app _ s := fun s => by rw [← hjp]; rfl
    have hxz' : x ≤ z := hxz
    have hyz' : f y ≤ f z := hyz
    obtain ⟨σ, h2, h1, -⟩ := hc.exists_two_simplex
      (j.app _ (ComposableArrows.mk₁ (homOfLE hxz')))
      ((δ_naturality_apply j 1 _).symm.trans ((congrArg (j.app _)
        (show (nerve Q).δ 1 (ComposableArrows.mk₁ (homOfLE hxz')) =
          (nerve Q).δ 1 (nerve.edgeMk f').edge from ComposableArrows.ext₀ rfl)).trans
        (δ_naturality_apply j 1 _)))
      (ComposableArrows.mk₂ (hf.functor.map f') (homOfLE hyz'))
      ((nerve.δ₂_mk₂_eq _ _).trans ((nerveMap_app_mk₁ _ _).symm.trans (key _).symm))
      ((nerve.δ₁_mk₂_eq _ _).trans ((congrArg ComposableArrows.mk₁
        (Subsingleton.elim _ _)).trans ((nerveMap_app_mk₁ _ _).symm.trans (key _).symm)))
    have ks : (nerve Q).δ 1 (G.app _ (C'.δ 0 σ)) =
        (j ≫ G).app (op ⦋0⦌) (nerveEquiv.symm y) :=
      (δ_naturality_apply G 1 _).symm.trans (congrArg (G.app _)
        (((δ_comp_δ_apply (S := C') (i := 0) (j := 1) (by decide) σ).symm.trans
          (congrArg (C'.δ 0) h2)).trans ((δ_naturality_apply j 0 _).symm.trans
            (congrArg (j.app _) (show (nerve Q).δ 0 (nerve.edgeMk f').edge =
              nerveEquiv.symm y from ComposableArrows.ext₀ rfl)))))
    have kt : (nerve Q).δ 0 (G.app _ (C'.δ 0 σ)) =
        (j ≫ G).app (op ⦋0⦌) (nerveEquiv.symm z) :=
      (δ_naturality_apply G 0 _).symm.trans (congrArg (G.app _)
        (((δ_comp_δ_self_apply (S := C') (i := 0) σ).trans
          (congrArg (C'.δ 0) h1)).trans ((δ_naturality_apply j 0 _).symm.trans
            (congrArg (j.app _) (show (nerve Q).δ 0 (ComposableArrows.mk₁ (homOfLE hxz')) =
              nerveEquiv.symm z from ComposableArrows.ext₀ rfl)))))
    obtain ⟨ey, -⟩ := EquivalenceSanity.exists_invertible_edge_of_areNaturallyEquivalent hη
      (nerveEquiv.symm y)
    obtain ⟨ez, hez⟩ := EquivalenceSanity.exists_invertible_edge_of_areNaturallyEquivalent hη
      (nerveEquiv.symm z)
    have l1 := leOfHom (nerve.homEquiv ey)
    have l2 := leOfHom (nerve.homEquiv (Edge.mk _ ks kt))
    have l3 := EquivalenceSanity.le_of_isInvertibleEdge hez
    exact le_trans l1 (le_trans l2 l3)
  · intro H
    refine ⟨nerve Q, 𝟙 _, nerveMap hf.functor, EquivalenceSanity.isEquivalence_id _,
      Category.id_comp _, innerFibration_nerveMap _,
      (isCoCartesianEdge_nerveMap_edge_iff hf.functor e).2 fun z g w _ => ?_⟩
    exact ⟨homOfLE (H z (leOfHom g) (leOfHom w)), ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩,
      fun _ _ => Subsingleton.elim _ _⟩

/-- For a monotone map of preordered sets, which is an inner fibration on nerves, the
coCartesian morphisms of the map are its coCartesian edges, those with the horn-filling
property: here the notion does not depend on the factorisation. -/
theorem isCoCartesianEdgeOfFunctor_nerveMap_monotone_iff_isCoCartesianEdge (f : Q → P)
    (hf : Monotone f) {a b : ComposableArrows Q 0} (e : (nerve Q).Edge a b) :
    IsCoCartesianEdgeOfFunctor (nerveMap hf.functor) e.edge ↔
      IsCoCartesianEdge (nerveMap hf.functor) e.edge := by
  refine (isCoCartesianEdgeOfFunctor_nerveMap_monotone_iff f hf e).trans
    (Iff.trans ?_ (isCoCartesianEdge_nerveMap_edge_iff hf.functor e).symm)
  constructor
  · intro H z g w _
    exact ⟨homOfLE (H z (leOfHom g) (leOfHom w)), ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩,
      fun _ _ => Subsingleton.elim _ _⟩
  · intro H z hxz hyz
    obtain ⟨h, -, -⟩ := H (homOfLE hxz) (homOfLE hyz) (Subsingleton.elim _ _)
    exact leOfHom h

end Preorder

/-! ### General properties -/

/-- A coCartesian fibration with lifts up to equivalence is a map of quasicategories. -/
theorem quasicategory_of_isCoCartesianFibrationUpToEquivalence {π : C ⟶ D}
    (h : IsCoCartesianFibrationUpToEquivalence π) : Quasicategory C ∧ Quasicategory D :=
  ⟨h.1, h.2.1⟩

/-- The inclusion of the empty part of the horn `Λ[2, 1]` is not a coCartesian fibration with lifts
up to equivalence: it has nothing to lift, but its target is not an infinity-category. -/
theorem not_isCoCartesianFibrationUpToEquivalence_bot_horn :
    ¬ IsCoCartesianFibrationUpToEquivalence (⊥ : (Λ[2, 1] : SSet.{0}).Subcomplex).ι :=
  fun h => EquivalenceSanity.not_quasicategory_horn_two_one h.2.1

/-- A coCartesian fibration between quasicategories in the sense of Higher Topos Theory, in
which a coCartesian lift lies over the given morphism, is a coCartesian fibration with lifts
up to equivalence: the invertible morphism is a degenerate edge. -/
theorem of_isCoCartesianFibration [hC : Quasicategory C] [hD : Quasicategory D] {π : C ⟶ D}
    (h : IsCoCartesianFibration π) : IsCoCartesianFibrationUpToEquivalence π := by
  have := h.1
  refine ⟨hC, hD, fun x d f => ?_⟩
  obtain ⟨e, he, hπe, hc⟩ := h.2 x f.edge f.src_eq
  have hy : π.app _ (C.δ 0 e) = d := by rw [δ_naturality_apply, hπe, f.tgt_eq]
  refine ⟨C.δ 0 e, Edge.mk e he rfl, Edge.mk (D.σ 0 d) ?_ ?_,
    isCoCartesianEdgeOfFunctor_of_isCoCartesianEdge hc, ?_, ?_⟩
  · exact (SSet.δ_comp_σ_succ_apply (n := 0) (i := 0) d).trans hy.symm
  · exact SSet.δ_comp_σ_self_apply (n := 0) (i := 0) d
  · exact EquivalenceSanity.isInvertibleEdge_of_edge_eq (f := Edge.id d) rfl
      (EquivalenceSanity.isInvertibleEdge_id d)
  · refine ⟨Edge.CompStruct.mk (D.σ 1 f.edge) ?_ ?_ ?_⟩
    · exact (SSet.δ_comp_σ_succ_apply (n := 1) (i := 1) f.edge).trans hπe.symm
    · refine (SSet.δ_comp_σ_of_le_apply (n := 0) (i := 0) (j := 0) le_rfl f.edge).trans ?_
      exact congrArg (D.σ 0) f.tgt_eq
    · exact SSet.δ_comp_σ_self_apply (n := 1) (i := 1) f.edge

/-- An equivalence is a coCartesian fibration with lifts up to equivalence, whatever its target: a
morphism out of the image of `x` is the image of a morphism out of `x` followed by an invertible
morphism. -/
theorem of_isEquivalence {π : C ⟶ D} (h : IsEquivalence π) :
    IsCoCartesianFibrationUpToEquivalence π :=
  FoundationalLemmas.isCoCartesianFibrationUpToEquivalence_of_isEquivalence h

/-- The notion is invariant under equivalences of the source: an equivalence followed by a
coCartesian fibration with lifts up to equivalence is one, inner fibration or not. -/
theorem isEquivalence_comp {E : SSet.{u}} {π : C ⟶ D} {i : E ⟶ C} (hi : IsEquivalence i)
    (h : IsCoCartesianFibrationUpToEquivalence π) :
    IsCoCartesianFibrationUpToEquivalence (i ≫ π) :=
  FoundationalLemmas.isCoCartesianFibrationUpToEquivalence_comp h hi

/-- For an inner fibration of quasicategories the coCartesian morphisms in the definition are
`π`-coCartesian edges: `π` is a coCartesian fibration with lifts up to equivalence exactly when
every morphism out of the image of an object is the image of a `π`-coCartesian edge out of it
followed by an invertible morphism. -/
theorem iff_forall_isCoCartesianEdge [hC : Quasicategory C] [hD : Quasicategory D] {π : C ⟶ D}
    [InnerFibration π] : IsCoCartesianFibrationUpToEquivalence π ↔
      ∀ (x : C _⦋0⦌) (d : D _⦋0⦌) (f : Edge (π.app _ x) d),
        ∃ (y : C _⦋0⦌) (f' : Edge x y) (e : Edge (π.app _ y) d),
          IsCoCartesianEdge π f'.edge ∧ IsInvertibleEdge e ∧
            Nonempty (Edge.CompStruct (f'.map π) e f) := by
  constructor
  · intro H x d f
    obtain ⟨y, f', e, hc, h⟩ := H.2.2 x d f
    exact ⟨y, f', e, (isCoCartesianEdgeOfFunctor_iff_isCoCartesianEdge _).1 hc, h⟩
  · intro H
    refine ⟨hC, hD, fun x d f => ?_⟩
    obtain ⟨y, f', e, hc, h⟩ := H x d f
    exact ⟨y, f', e, (isCoCartesianEdgeOfFunctor_iff_isCoCartesianEdge _).2 hc, h⟩

/-- An isofibration of quasicategories is a coCartesian fibration with lifts up to equivalence
exactly when it is a coCartesian fibration in the sense of Higher Topos Theory. -/
theorem iff_isCoCartesianFibration_of_isIsofibration {π : C ⟶ D} (hπ : IsIsofibration π) :
    IsCoCartesianFibrationUpToEquivalence π ↔ IsCoCartesianFibration π :=
  ⟨FoundationalLemmas.isCoCartesianFibration_of_upToEquivalence hπ,
    fun h => @of_isCoCartesianFibration _ _ hπ.1 hπ.2.1 π h⟩

/-! ### A map that is not an inner fibration -/

/-- The inclusion of a vertex in the simplicial set of colourings of edges is an equivalence:
giving the colour `false` to the edges of the cylinder that do not lie over the vertex `1` of
`Δ[1]` contracts the simplicial set onto the vertex. -/
theorem isEquivalence_const_edgeColourings :
    IsEquivalence (SSet.const edgeColourings.base : (Δ[0] : SSet.{0}) ⟶ edgeColourings) := by
  have hq : Quasicategory (Δ[0] : SSet.{0}) :=
    ⟨fun _ _ _ _ _ => ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩⟩
  refine ⟨hq, inferInstance, stdSimplex.isTerminalObj₀.from _, ?_, ?_⟩
  · rw [stdSimplex.isTerminalObj₀.hom_ext
      (SSet.const edgeColourings.base ≫ stdSimplex.isTerminalObj₀.from _) (𝟙 _)]
    exact EquivalenceSanity.areNaturallyEquivalent_refl _
  · refine ⟨ofColouring fun q => if q.2 0 = 1 then q.1 (𝟙 ⦋1⦌) else false, ?_, ?_,
      fun k => EquivalenceSanity.isInvertibleEdge_of_kanComplex _⟩
    · ext n x
      funext e
      have hn := NatTrans.naturality_apply (ι₀ : edgeColourings ⟶ edgeColourings ⊗ Δ[1]) e.op x
      change (if ((edgeColourings ⊗ Δ[1]).map e.op (ι₀.app n x)).2 0 = 1 then
        ((edgeColourings ⊗ Δ[1]).map e.op (ι₀.app n x)).1 (𝟙 ⦋1⦌) else false) = false
      rw [← hn]
      exact if_neg fun h => absurd (h : (0 : Fin 2) = 1) (by decide)
    · ext n x
      funext e
      have hn := NatTrans.naturality_apply (ι₁ : edgeColourings ⟶ edgeColourings ⊗ Δ[1]) e.op x
      change (if ((edgeColourings ⊗ Δ[1]).map e.op (ι₁.app n x)).2 0 = 1 then
        ((edgeColourings ⊗ Δ[1]).map e.op (ι₁.app n x)).1 (𝟙 ⦋1⦌) else false) = x e
      rw [← hn]
      refine (if_pos rfl).trans ?_
      change x (𝟙 ⦋1⦌ ≫ e) = x e
      rw [Category.id_comp]

/-- The inclusion of a vertex in the simplicial set of colourings of edges is a coCartesian
fibration with lifts up to equivalence. -/
theorem isCoCartesianFibrationUpToEquivalence_const_edgeColourings :
    IsCoCartesianFibrationUpToEquivalence
      (SSet.const edgeColourings.base : (Δ[0] : SSet.{0}) ⟶ edgeColourings) :=
  of_isEquivalence isEquivalence_const_edgeColourings

/-- The same inclusion is not an inner fibration, so it is not a coCartesian fibration in the
sense of Higher Topos Theory. -/
theorem not_isCoCartesianFibration_const_edgeColourings :
    ¬ IsCoCartesianFibration
      (SSet.const edgeColourings.base : (Δ[0] : SSet.{0}) ⟶ edgeColourings) :=
  fun h => not_innerFibration_const_edgeColourings h.1

/-! ### Ordinary categories -/

section Nerve

variable {E B : Type u} [Category.{v} E] [Category.{v} B]

/-- The map of nerves induced by a functor `P : E ⥤ B` is a coCartesian fibration with lifts
up to equivalence as soon as, for every object `x` of `E`, every morphism `f` from `P x` to an
object `d` of `B` is `P f' ≫ e` for a morphism `f'` from `x` to some `y` and an isomorphism
`e` from `P y` to `d`, where `f'` is coCartesian in the sense of ordinary category theory:
every `g` out of `x` whose image factors as `P f' ≫ w` factors uniquely as `f' ≫ h` with
`P h = w`. -/
theorem isCoCartesianFibrationUpToEquivalence_nerveMap (P : E ⥤ B)
    (H : ∀ (x : E) (d : B) (f : P.obj x ⟶ d),
      ∃ (y : E) (f' : x ⟶ y) (e : P.obj y ⟶ d), IsIso e ∧ P.map f' ≫ e = f ∧
        ∀ ⦃z : E⦄ (g : x ⟶ z) (w : P.obj y ⟶ P.obj z), P.map f' ≫ w = P.map g →
          ∃! h : y ⟶ z, P.map h = w ∧ f' ≫ h = g) :
    IsCoCartesianFibrationUpToEquivalence (nerveMap P) := by
  have := innerFibration_nerveMap P
  refine ⟨inferInstance, inferInstance, fun x d f => ?_⟩
  obtain ⟨y, f', e, hi, hcomp, hc⟩ := H (nerveEquiv x) (nerveEquiv d) (nerve.homEquiv f)
  obtain ⟨f', rfl⟩ := (nerve.homEquiv (x := x) (y := nerveEquiv.symm y)).surjective f'
  obtain ⟨e, rfl⟩ := (nerve.homEquiv
    (x := (nerveMap P).app (op ⦋0⦌) (nerveEquiv.symm y : (nerve E) _⦋0⦌)) (y := d)).surjective e
  exact ⟨nerveEquiv.symm y, f', e,
    isCoCartesianEdgeOfFunctor_of_isCoCartesianEdge
      ((isCoCartesianEdge_nerveMap_edge_iff P f').2 hc),
    (isInvertibleEdge_iff_isIso_homEquiv e).2 hi,
    (nonempty_compStruct_iff_homEquiv _ _ _).2
      ((congrArg (· ≫ nerve.homEquiv e) (homEquiv_map_nerveMap P f')).trans hcomp)⟩

/-- For the map of nerves of a functor `P` the notion is exactly that of ordinary category
theory, taken up to isomorphism: every morphism out of `P x` is the image of a coCartesian
morphism out of `x` followed by an isomorphism. -/
theorem isCoCartesianFibrationUpToEquivalence_nerveMap_iff (P : E ⥤ B) :
    IsCoCartesianFibrationUpToEquivalence (nerveMap P) ↔
      ∀ (x : E) (d : B) (f : P.obj x ⟶ d),
        ∃ (y : E) (f' : x ⟶ y) (e : P.obj y ⟶ d), IsIso e ∧ P.map f' ≫ e = f ∧
          ∀ ⦃z : E⦄ (g : x ⟶ z) (w : P.obj y ⟶ P.obj z), P.map f' ≫ w = P.map g →
            ∃! h : y ⟶ z, P.map h = w ∧ f' ≫ h = g := by
  refine ⟨fun H x d f => ?_, isCoCartesianFibrationUpToEquivalence_nerveMap P⟩
  have := innerFibration_nerveMap P
  obtain ⟨y, f', e, hc, hi, hcomp⟩ := H.2.2 (nerveEquiv.symm x) (nerveEquiv.symm d)
    (nerve.homEquiv.symm f)
  refine ⟨nerveEquiv y, nerve.homEquiv f', nerve.homEquiv e,
    (isInvertibleEdge_iff_isIso_homEquiv e).1 hi, ?_,
    (isCoCartesianEdge_nerveMap_edge_iff P f').1
      ((isCoCartesianEdgeOfFunctor_iff_isCoCartesianEdge _).1 hc)⟩
  exact ((congrArg (· ≫ nerve.homEquiv e) (homEquiv_map_nerveMap P f')).symm.trans
    ((nonempty_compStruct_iff_homEquiv _ _ _).1 hcomp)).trans (Equiv.apply_symm_apply _ _)

end Nerve

/-! ### Partial orders -/

section PartialOrder

variable {P Q : Type u} [PartialOrder P] [Preorder Q]

/-- For a monotone map `f : Q → P` to a partial order, the map of nerves is a coCartesian
fibration with lifts up to equivalence exactly when every `p` above `f x` is the image of a
least element `y` above `x` whose image is above `p`. -/
theorem isCoCartesianFibrationUpToEquivalence_nerveMap_monotone_iff (f : Q → P)
    (hf : Monotone f) :
    IsCoCartesianFibrationUpToEquivalence (nerveMap hf.functor) ↔
      ∀ x p, f x ≤ p → ∃ y, x ≤ y ∧ f y = p ∧ ∀ z, x ≤ z → p ≤ f z → y ≤ z := by
  constructor
  · rintro ⟨-, -, H⟩ x p hxp
    obtain ⟨y, f', e, hc, hi, -⟩ := H (nerveEquiv.symm x) (nerveEquiv.symm p)
      (nerve.homEquiv.symm (homOfLE hxp))
    have h1 : f (nerveEquiv y) ≤ p := leOfHom (nerve.homEquiv e)
    have h2 : p ≤ f (nerveEquiv y) := EquivalenceSanity.le_of_isInvertibleEdge hi
    exact ⟨nerveEquiv y, leOfHom (nerve.homEquiv f'), le_antisymm h1 h2, fun z hxz hpz =>
      (isCoCartesianEdgeOfFunctor_nerveMap_monotone_iff f hf f').1 hc z hxz (h1.trans hpz)⟩
  · intro H
    refine ⟨inferInstance, inferInstance, fun x d g => ?_⟩
    obtain ⟨y, hxy, hy, hz⟩ := H (nerveEquiv x) (nerveEquiv d) (leOfHom (nerve.homEquiv g))
    obtain ⟨f', -⟩ := (nerve.homEquiv (x := x) (y := nerveEquiv.symm y)).surjective
      (homOfLE hxy)
    obtain ⟨e, he⟩ := (nerve.homEquiv
      (x := (nerveMap hf.functor).app (op ⦋0⦌) (nerveEquiv.symm y : (nerve Q) _⦋0⦌))
      (y := d)).surjective (eqToHom hy)
    refine ⟨nerveEquiv.symm y, f', e,
      (isCoCartesianEdgeOfFunctor_nerveMap_monotone_iff f hf f').2
        fun z hxz hyz => hz z hxz (hy ▸ hyz),
      (isInvertibleEdge_iff_isIso_homEquiv e).2 ?_,
      (nonempty_compStruct_iff_homEquiv _ _ _).2 (Subsingleton.elim _ _)⟩
    exact ⟨⟨(homOfLE (le_of_eq hy.symm) : nerveEquiv d ⟶ f y),
      Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩

/-- For a monotone map to a partial order, where the only invertible morphisms are the
identities, lifts up to equivalence are lifts: the condition is that of Higher Topos
Theory. -/
theorem isCoCartesianFibrationUpToEquivalence_nerveMap_monotone_iff_isCoCartesianFibration
    (f : Q → P) (hf : Monotone f) :
    IsCoCartesianFibrationUpToEquivalence (nerveMap hf.functor) ↔
      IsCoCartesianFibration (nerveMap hf.functor) := by
  rw [isCoCartesianFibrationUpToEquivalence_nerveMap_monotone_iff,
    CoCartesianSanity.isCoCartesianFibration_nerveMap_monotone_iff]

end PartialOrder

/-- The inclusion of the end point `true` in the order `false < true` is a coCartesian fibration
with lifts up to equivalence: the only morphism out of `true` is its identity. -/
theorem isCoCartesianFibrationUpToEquivalence_const_true :
    IsCoCartesianFibrationUpToEquivalence
      (nerveMap (OrderHom.const (Fin 1) true).toFunctor) := by
  rw [isCoCartesianFibrationUpToEquivalence_nerveMap_monotone_iff]
  intro x p hp
  exact ⟨x, le_rfl, le_antisymm hp (Bool.le_true p), fun z hz _ => hz⟩

/-- The inclusion of the starting point `false` in the order `false < true` is not a coCartesian
fibration with lifts up to equivalence: the morphism from `false` to `true` has no lift, as
`true` is not isomorphic to `false`. -/
theorem not_isCoCartesianFibrationUpToEquivalence_const_false :
    ¬ IsCoCartesianFibrationUpToEquivalence
      (nerveMap (OrderHom.const (Fin 1) false).toFunctor) := by
  rw [isCoCartesianFibrationUpToEquivalence_nerveMap_monotone_iff]
  intro H
  obtain ⟨y, -, h, -⟩ := H 0 true (Bool.false_le true)
  exact Bool.noConfusion h

/-- Nonemptiness of the subsets of a set with two elements, a monotone map to the truth
values, is not a coCartesian fibration with lifts up to equivalence: the morphism from `False`
to `True` has lifts out of the empty subset, but none of them is coCartesian, as there is no
least nonempty subset. -/
theorem not_isCoCartesianFibrationUpToEquivalence_nonempty :
    ¬ IsCoCartesianFibrationUpToEquivalence (nerveMap
      (⟨fun s : Set Bool => s.Nonempty, monotone_setNonempty Bool⟩ :
        Set Bool →o Prop).toFunctor) := by
  rw [isCoCartesianFibrationUpToEquivalence_nerveMap_monotone_iff]
  intro H
  obtain ⟨y, -, hy, hz⟩ := H ∅ True (fun h => absurd h Set.not_nonempty_empty)
  obtain ⟨b, hb⟩ : y.Nonempty := of_eq_true hy
  have h1 : b = true := hz {true} (Set.empty_subset _) (fun _ => Set.singleton_nonempty _) hb
  have h2 : b = false := hz {false} (Set.empty_subset _) (fun _ => Set.singleton_nonempty _) hb
  exact absurd (h1.symm.trans h2) (by decide)

/-- Locally coCartesian lifts are not enough: the subsets of a two-element set over `0 < 1 < 2`,
with the empty set over `0`, `{true}` over `1` and the others over `2`, have above every element a
least one over each larger point, but `{true}` is not below `{false}`. -/
theorem not_isCoCartesianFibrationUpToEquivalence_squareOverChain :
    ¬ IsCoCartesianFibrationUpToEquivalence
      (nerveMap FoundationalLemmas.squareOverChain.monotone.functor) := by
  rw [isCoCartesianFibrationUpToEquivalence_nerveMap_monotone_iff]
  intro H
  exact FoundationalLemmas.not_exists_least_above_squareOverChain (H ∅ 1 (by decide))

/-- The map from `false < true` to a point is a coCartesian fibration with lifts up to
equivalence, although the morphism from `false` to `true` is not coCartesian. -/
theorem isCoCartesianFibrationUpToEquivalence_bool_point :
    IsCoCartesianFibrationUpToEquivalence
      (nerveMap (OrderHom.const Bool (0 : Fin 1)).toFunctor) :=
  (isCoCartesianFibrationUpToEquivalence_nerveMap_monotone_iff _ _).2 fun x _ _ =>
    ⟨x, le_rfl, Subsingleton.elim _ _, fun _ h _ => h⟩

/-- The factorisation in the coCartesian morphisms does not matter: between quasicategories a map is
a coCartesian fibration with lifts up to equivalence exactly when every morphism out of an image
has a lift, up to equivalence, that is a coCartesian edge in every factorisation of the map as
an equivalence followed by an inner fibration. -/
theorem iff_forall_factorisation [hC : Quasicategory C] [hD : Quasicategory D] {π : C ⟶ D} :
    IsCoCartesianFibrationUpToEquivalence π ↔
      ∀ (x : C _⦋0⦌) (d : D _⦋0⦌) (f : Edge (π.app _ x) d),
        ∃ (y : C _⦋0⦌) (f' : Edge x y) (e : Edge (π.app _ y) d),
          (∀ (C' : SSet.{u}) (j : C ⟶ C') (p : C' ⟶ D), IsEquivalence j → j ≫ p = π →
            InnerFibration p → IsCoCartesianEdge p (j.app _ f'.edge)) ∧
          IsInvertibleEdge e ∧ Nonempty (Edge.CompStruct (f'.map π) e f) := by
  refine ⟨fun H x d f => ?_, fun H => ⟨hC, hD, fun x d f => ?_⟩⟩
  · obtain ⟨y, f', e, hc, h⟩ := H.2.2 x d f
    exact ⟨y, f', e, (isCoCartesianEdgeOfFunctor_iff_forall _).1 hc, h⟩
  · obtain ⟨y, f', e, hc, h⟩ := H x d f
    exact ⟨y, f', e, (isCoCartesianEdgeOfFunctor_iff_forall _).2 hc, h⟩

/-! ### The target functor of a category of arrows -/

/-- The target functor from the arrows of a category to the category is a coCartesian fibration
with lifts up to equivalence: arrows are pushed forward by composing. -/
theorem isCoCartesianFibrationUpToEquivalence_arrowTarget (B : Type u) [SmallCategory B] :
    IsCoCartesianFibrationUpToEquivalence (nerveMap (Arrow.rightFunc : Arrow B ⥤ B)) :=
  FoundationalLemmas.CoCartesianExamples.isCoCartesianFibrationUpToEquivalence_rightFunc

/-- For the target functor a morphism is coCartesian exactly when its side at the sources is an
isomorphism; neither all morphisms nor only isomorphisms are. -/
theorem isCoCartesianEdgeOfFunctor_arrowTarget_iff {B : Type u} [SmallCategory B] {a b : Arrow B}
    (f : a ⟶ b) :
    IsCoCartesianEdgeOfFunctor (nerveMap (Arrow.rightFunc : Arrow B ⥤ B))
      (ComposableArrows.mk₁ f) ↔ IsIso f.left :=
  haveI := innerFibration_nerveMap (Arrow.rightFunc : Arrow B ⥤ B)
  (isCoCartesianEdgeOfFunctor_iff_isCoCartesianEdge _).trans
    (FoundationalLemmas.CoCartesianExamples.isCoCartesianEdge_rightFunc_iff f)

/-- The lifts are unique up to equivalence: for an inner fibration of quasicategories, two
morphisms out of the same object that are coCartesian for it and have the same image differ by
an invertible morphism. -/
theorem exists_isInvertibleEdge_of_lifts [Quasicategory C] [Quasicategory D] {π : C ⟶ D}
    [InnerFibration π] {x y y' : C _⦋0⦌} (e : Edge x y) (e' : Edge x y')
    (he : IsCoCartesianEdgeOfFunctor π e.edge) (he' : IsCoCartesianEdgeOfFunctor π e'.edge)
    (h : π.app _ e.edge = π.app _ e'.edge) :
    ∃ r : Edge y y', IsInvertibleEdge r ∧ Nonempty (Edge.CompStruct e r e') :=
  FoundationalLemmas.CoCartesianExamples.exists_invertible_comparison inferInstance e e'
    ((isCoCartesianEdgeOfFunctor_iff_isCoCartesianEdge _).1 he)
    ((isCoCartesianEdgeOfFunctor_iff_isCoCartesianEdge _).1 he') h

/-! ### Lifts up to equivalence -/

/-- The inclusion of one of the two objects of the category with two isomorphic objects is a
coCartesian fibration with lifts up to equivalence: a morphism out of the object is an
isomorphism, and it is the image of the identity up to itself. -/
theorem isCoCartesianFibrationUpToEquivalence_const_walkingIso :
    IsCoCartesianFibrationUpToEquivalence
      (nerveMap ((Functor.const (Fin 1)).obj WalkingIso.zero.{0})) := by
  refine isCoCartesianFibrationUpToEquivalence_nerveMap _ fun x d f => ?_
  refine ⟨x, 𝟙 x, f, (Codiscrete.iso _ _).isIso_hom, rfl, fun z g w _ => ?_⟩
  exact ⟨g, ⟨rfl, Category.id_comp g⟩, fun _ _ => Subsingleton.elim _ _⟩

/-- The same inclusion is not a coCartesian fibration in the sense of Higher Topos Theory:
the isomorphism to the other object has no lift lying over it. -/
theorem not_isCoCartesianFibration_const_walkingIso :
    ¬ IsCoCartesianFibration (nerveMap ((Functor.const (Fin 1)).obj WalkingIso.zero.{0})) := by
  rintro ⟨-, H⟩
  obtain ⟨e, -, he, -⟩ := H (nerveEquiv.symm (0 : Fin 1))
    (ComposableArrows.mk₁ WalkingIso.iso.{0}.hom) (ComposableArrows.ext₀ rfl)
  have h : WalkingIso.zero.{0} = WalkingIso.one :=
    congrArg (fun s : ComposableArrows WalkingIso.{0} 1 => s.obj 1) he
  exact absurd (congrArg (fun a : WalkingIso.{0} => a.as.down) h) (by decide)

/-- The map from the category with two isomorphic objects to a point is a coCartesian fibration
with lifts up to equivalence. Both objects are targets of lifts of the identity out of either: lifts
are unique only up to equivalence. -/
theorem isCoCartesianFibrationUpToEquivalence_walkingIso_point :
    IsCoCartesianFibrationUpToEquivalence
      (nerveMap ((Functor.const WalkingIso.{0}).obj (0 : Fin 1))) :=
  isCoCartesianFibrationUpToEquivalence_nerveMap _ fun x _ f =>
    ⟨x, 𝟙 x, f, ⟨eqToHom (Subsingleton.elim (α := Fin 1) _ _), Subsingleton.elim _ _,
      Subsingleton.elim _ _⟩, Subsingleton.elim _ _, fun _ g _ _ =>
        ⟨g, ⟨Subsingleton.elim _ _, Category.id_comp g⟩, fun _ _ => Subsingleton.elim _ _⟩⟩

/-- The inclusion of the object in the category with one object and the natural numbers under
multiplication as its morphisms is not a coCartesian fibration with lifts up to equivalence: the
only lift is the identity, and `0` is not invertible. That the image of the lift composes with
the invertible morphism to the given one is essential here, as all objects are equal. -/
theorem not_isCoCartesianFibrationUpToEquivalence_const_singleObj :
    ¬ IsCoCartesianFibrationUpToEquivalence
      (nerveMap ((Functor.const (Fin 1)).obj (SingleObj.star ℕ))) := by
  rw [isCoCartesianFibrationUpToEquivalence_nerveMap_iff]
  intro H
  obtain ⟨y, f', e, hi, hc, -⟩ := H 0 (SingleObj.star ℕ) (0 : ℕ)
  have he : @Eq ℕ e (0 : ℕ) := (Category.id_comp e).symm.trans hc
  have h : @Eq ℕ (@HMul.hMul ℕ ℕ ℕ _ (inv e) e) (1 : ℕ) := IsIso.hom_inv_id e
  generalize (inv e : ℕ) = k at h
  rw [he, Nat.mul_zero] at h
  exact Nat.zero_ne_one h

/-- The inclusion of the object `⟨0⟩` in the category of pointed finite sets is not a coCartesian
fibration with lifts up to equivalence: the morphism from `⟨0⟩` to `⟨1⟩` is a split monomorphism
and no isomorphism. An inverse on one side is not enough. -/
theorem not_isCoCartesianFibrationUpToEquivalence_const_finPtd :
    ¬ IsCoCartesianFibrationUpToEquivalence
      (nerveMap ((Functor.const (Fin 1)).obj (FinPtd.of.{0} 0))) := by
  rw [isCoCartesianFibrationUpToEquivalence_nerveMap_iff]
  intro H
  obtain ⟨y, f', e, hi, -, -⟩ := H 0 (FinPtd.of 1) (fun i => i.elim0)
  have h : (fun i => ((inv e : FinPtd.of.{0} 1 ⟶ _) i).bind e) = (some : Fin 1 → _) :=
    IsIso.inv_hom_id e
  have h' := congrFun h 0
  obtain ⟨a, ha, -⟩ := Option.bind_eq_some_iff.1 h'
  exact Fin.elim0 (a : Fin 0)

end InfinityCat.CoCartesianUpToEquivalenceSanity
