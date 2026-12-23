import Canon.AlgebraicTopology.SimplicialSet.Marked
import Canon.InfinityCat.CartesianOperad
import Canon.Lemmas.InfinityCat.CatInftyTimes.CoCartesian
import Canon.Lemmas.InfinityCat.PointwiseInvertible

/-!
# Functors of infinity-categories as maps of marked simplicial sets

An infinity-category is a marked simplicial set, its equivalences being marked.  Lurie's simplicial
category of infinity-categories has as mapping spaces those of marked simplicial sets: a simplex of
dimension `n` is a map `X × Δⁿ ⟶ Y` that takes every pair of an equivalence of `X` and an edge of
the simplex to an equivalence of `Y`.  By Joyal's theorem on natural equivalences this is the core
of the infinity-category of functors.

## Main results

* `Checks.NaturalMarking.mapSharpIso`: the mapping space of marked simplicial sets is the core.
* `Checks.NaturalMarking.existsUnique_vertex_over_zero`: the one family with no member.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed SimplicialCategory
  Simplicial Opposite SSet InfinityCat

namespace Checks.NaturalMarking

/-- A simplicial set with its equivalences marked. -/
def natural (X : SSet.{u}) : Marked.{u} where
  toSSet := X
  marked := {e | IsInvertibleEdge (Edge.mk' e)}
  degenerate_subset := by
    rintro _ ⟨m, hm, f, y, rfl⟩
    obtain rfl : m = 0 := by lia
    have hf : f = SimplexCategory.σ 0 := Subsingleton.elim _ _
    subst hf
    exact isInvertibleEdge_of_edge_eq (f := Edge.id y) rfl (isInvertibleEdge_id _)

variable {X Y : SSet.{u}}

/-- Maps out of a product with a simplex are simplices of the complex of maps. -/
noncomputable def simplexEquiv (n : SimplexCategory) :
    (X ⊗ SSet.stdSimplex.obj n ⟶ Y) ≃ (sHom X Y).obj (op n) :=
  ((ihom.adjunction X).homEquiv _ _).trans yonedaEquiv

/-- The simplex of a map out of a product is the one that its transpose classifies. -/
theorem simplexEquiv_apply {n : SimplexCategory} (h : X ⊗ SSet.stdSimplex.obj n ⟶ Y) :
    simplexEquiv n h = yonedaEquiv (curry h) :=
  rfl

/-- Faces and degeneracies of such a simplex. -/
theorem map_simplexEquiv {m n : SimplexCategory} (f : m ⟶ n)
    (h : X ⊗ SSet.stdSimplex.obj n ⟶ Y) :
    (sHom X Y).map f.op (simplexEquiv n h) =
      simplexEquiv m (X ◁ SSet.stdSimplex.map f ≫ h) := by
  rw [simplexEquiv_apply, simplexEquiv_apply, curry_natural_left]
  exact yonedaEquiv_naturality f (curry h)

/-- The edges of such a simplex are the values of the transposed map. -/
theorem map_simplexEquiv_eq_app {n : SimplexCategory} (h : X ⊗ SSet.stdSimplex.obj n ⟶ Y)
    (f : ⦋1⦌ ⟶ n) :
    (sHom X Y).map f.op (simplexEquiv n h) =
      (curry h).app (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm f) := by
  refine (NatTrans.naturality_apply (curry h) f.op _).symm.trans (congrArg _ ?_)
  exact SSet.stdSimplex.objEquiv.injective (Category.comp_id f)

/-- A map out of a product with a simplex is the evaluation of its transpose. -/
theorem ev_app_curry {n : SimplexCategory} (h : X ⊗ SSet.stdSimplex.obj n ⟶ Y)
    (e : (X ⊗ SSet.stdSimplex.obj n : SSet.{u}) _⦋1⦌) :
    ((ihom.ev X).app Y).app (op ⦋1⦌) (e.1, (curry h).app (op ⦋1⦌) e.2) = h.app (op ⦋1⦌) e :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (whiskerLeft_curry_ihom_ev_app X _ h) (op ⦋1⦌)) e

/-- **Joyal's theorem in terms of markings**: a simplex lies in the core of the complex of maps to
an infinity-category exactly when it takes equivalences, paired with any edges of the simplex, to
equivalences. -/
theorem simplexEquiv_mem_core_iff [Quasicategory Y] {n : SimplexCategory}
    (h : X ⊗ SSet.stdSimplex.obj n ⟶ Y) :
    simplexEquiv n h ∈ (core (sHom X Y)).obj (op n) ↔
      ∀ e : (X ⊗ SSet.stdSimplex.obj n : SSet.{u}) _⦋1⦌, IsInvertibleEdge (Edge.mk' e.1) →
        IsInvertibleEdge (Edge.mk' (h.app (op ⦋1⦌) e)) := by
  refine ⟨fun hc e he => ?_, fun hm f => ?_⟩
  · have hf := hc (SSet.stdSimplex.objEquiv e.2)
    rw [map_simplexEquiv_eq_app, Equiv.symm_apply_apply] at hf
    have hp := (IsInvertibleEdge.of_prod
      (e := Edge.mk' (X := (X ⊗ (ihom X).obj Y : SSet.{u})) (e.1, (curry h).app (op ⦋1⦌) e.2))
      (isInvertibleEdge_of_edge_eq rfl he) (isInvertibleEdge_of_edge_eq rfl hf)).map
        ((ihom.ev X).app Y)
    refine isInvertibleEdge_of_edge_eq ?_ hp
    exact ev_app_curry h e
  · rw [map_simplexEquiv]
    obtain ⟨I⟩ := isInvertibleEdge_curry_of_components (X ◁ SSet.stdSimplex.map f ≫ h) fun k => by
      have hk := hm (X.σ 0 k, SSet.stdSimplex.objEquiv.symm f)
        (isInvertibleEdge_of_edge_eq (f := Edge.id k) rfl (isInvertibleEdge_id _))
      obtain ⟨J⟩ := hk.nonempty_invStruct
      refine ⟨J.ofEq (congrArg (h.app (op ⦋1⦌)) (Prod.ext ?_ ?_))⟩
      · exact congrArg (fun θ : ⦋1⦌ ⟶ ⦋0⦌ => X.map θ.op k) (Subsingleton.elim _ _)
      · exact (yonedaEquiv_map f).symm
    exact isInvertibleEdge_of_edge_eq (f := Edge.mk' _) rfl
      ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩

/-- A map of marked simplicial sets out of a product with a simplex, whose edges are all marked, is
a simplex of the core. -/
theorem simplexEquiv_mem_core [Quasicategory Y] {n : SimplexCategoryᵒᵖ}
    (σ : (Marked.mapSharp (natural X) (natural Y)).obj n) :
    simplexEquiv n.unop σ.1.hom ∈ (core (sHom X Y)).obj n := by
  refine (simplexEquiv_mem_core_iff _).2 fun e he => ?_
  have h : IsInvertibleEdge (Edge.mk' (σ.1.hom.app (op ⦋1⦌)
      (e.1, (SSet.stdSimplex.map (SSet.stdSimplex.objEquiv e.2)).app (op ⦋1⦌)
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))))) :=
    σ.2 (SSet.stdSimplex.objEquiv e.2) (e.1, SSet.stdSimplex.objEquiv.symm (𝟙 _)) he
  have he₂ : (SSet.stdSimplex.map (SSet.stdSimplex.objEquiv e.2)).app (op ⦋1⦌)
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) = e.2 :=
    SSet.stdSimplex.objEquiv.injective (Category.id_comp (SSet.stdSimplex.objEquiv e.2))
  rwa [he₂] at h

/-- A simplex of the core takes equivalences, paired with edges of the simplex, to equivalences. -/
theorem value_marked [Quasicategory Y] {n : SimplexCategoryᵒᵖ} {τ : (sHom X Y).obj n}
    (hτ : τ ∈ (core (sHom X Y)).obj n) (e : (X ⊗ SSet.stdSimplex.obj n.unop : SSet.{u}) _⦋1⦌)
    (he : e.1 ∈ (natural X).marked) :
    ((simplexEquiv n.unop).symm τ).app (op ⦋1⦌) e ∈ (natural Y).marked :=
  (simplexEquiv_mem_core_iff _).1 (((simplexEquiv n.unop).apply_symm_apply τ).symm ▸ hτ) e he

/-- **The spaces of functors of the source**: maps of infinity-categories that are marked at their
equivalences form the core of the infinity-category of functors. -/
noncomputable def mapSharpIso (X Y : SSet.{u}) [Quasicategory Y] :
    Marked.mapSharp (natural X) (natural Y) ≅ (core (sHom X Y) : SSet.{u}) :=
  NatIso.ofComponents (fun n => Equiv.toIso
    { toFun := fun σ => ⟨simplexEquiv n.unop σ.1.hom, simplexEquiv_mem_core σ⟩
      invFun := fun τ => ⟨⟨(simplexEquiv n.unop).symm τ.1, fun e he => value_marked τ.2 e he.1⟩,
        fun _ e he => value_marked τ.2 _ he⟩
      left_inv := fun σ => Subtype.ext (Marked.Hom.ext ((simplexEquiv _).symm_apply_apply _))
      right_inv := fun τ => Subtype.ext ((simplexEquiv _).apply_symm_apply _) }) fun f => by
    ext σ
    exact Subtype.ext (map_simplexEquiv f.unop σ.1.hom).symm

/-- The vertex of a family of infinity-categories lies over the pointed set of its members. -/
theorem proj_app_vertex (F : CatFamily.{u}) :
    CatInftyTimes.proj.app (op ⦋0⦌)
        ((CoherentNerve.ofNerve CatFamily.{u}).app (op ⦋0⦌) (nerveEquiv.symm F)) =
      NFin.pt.{u + 1} F.card :=
  (CoherentNerve.toNerveApp_ofOrderFunctor CatFamily.isConstantOnEdges_indexFunctor 0 _).trans
    (ComposableArrows.ext₀ rfl)

/-- **A family with no member is the one object over the pointed set with only the base point.** -/
theorem existsUnique_vertex_over_zero :
    ∃! x : CatInftyTimes.{u} _⦋0⦌, CatInftyTimes.proj.app (op ⦋0⦌) x = NFin.pt 0 := by
  refine ⟨_, proj_app_vertex ⟨0, Fin.elim0⟩, fun x hx => ?_⟩
  obtain ⟨⟨n, F⟩, rfl⟩ : ∃ F : CatFamily.{u},
      (CoherentNerve.ofNerve CatFamily.{u}).app (op ⦋0⦌) (nerveEquiv.symm F) = x :=
    ⟨x.obj ⟨⟨0⟩⟩, CoherentNerve.vertex_ext rfl⟩
  obtain rfl : n = 0 := congrArg FinPtd.card (nerveEquiv.symm.injective
    ((proj_app_vertex ⟨n, F⟩).symm.trans hx))
  rw [Subsingleton.elim F Fin.elim0]

end Checks.NaturalMarking
