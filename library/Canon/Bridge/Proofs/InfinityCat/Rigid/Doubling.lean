import Canon.Bridge.Proofs.InfinityCat.Rigid.DiagramFibrations
import Canon.Bridge.Proofs.InfinityCat.Rigid.OperatorEdges
import Canon.Bridge.Proofs.InfinityCat.Rigid.SurjectiveLifts
import Canon.Lemmas.InfinityCat.CatInftyTimes.AlgebraDiagram
import Canon.Lemmas.InfinityCat.NFinDouble
import Canon.Lemmas.InfinityCat.SectionPushforward
import Canon.Lemmas.InfinityCat.TwoTriangles

/-!
# Doubling a section of operators

A section `s` of the operators over pointed finite sets, transported from two copies along the
fold, gives a section `t` with two maps from `s` and a map back which composed with either is
constant.  The two triangles form one diagram over pointed finite sets times two triangles with a
common side: this is the shape `A ⟶ A ⊗ A ⟵ A` with the multiplication back to `A`.

See more: Lurie, *Higher algebra*, Proposition 3.2.4.7.

## Main definitions

* `InfinityCat.ProductOperators.Doubling s`: the sections, homotopies and prisms.
* `InfinityCat.ProductOperators.Doubling.diagram`: the diagram of quasicategories.

## Main results

* `InfinityCat.ProductOperators.nonempty_doubling`: doublings exist.
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SimplicialCategory Simplicial
  Opposite SSet

noncomputable section

namespace InfinityCat

namespace ProductOperators

/-- The nerve of pointed finite sets in the universe of the operators. -/
abbrev NFinUp : SSet.{u + 1} :=
  SSet.uliftFunctor.{u + 1, u}.obj NFin.{u}

/-- A section of operators transported from two copies along the fold, with the inclusions of
the copies, the map back and the prisms between them. -/
structure Doubling (s : NFinUp.{u} ⟶ SimplicialNerve ProductOperators.{w, u}) where
  /-- The transported section. -/
  target : NFinUp.{u} ⟶ SimplicialNerve ProductOperators.{w, u}
  /-- The transport from two copies. -/
  transport : NFinUp.{u} ⊗ Δ[1] ⟶ SimplicialNerve ProductOperators.{w, u}
  /-- The two maps into the transported section. -/
  incl : Fin 2 → (NFinUp.{u} ⊗ Δ[1] ⟶ SimplicialNerve ProductOperators.{w, u})
  /-- The map back. -/
  back : NFinUp.{u} ⊗ Δ[1] ⟶ SimplicialNerve ProductOperators.{w, u}
  /-- The prisms of the inclusions of the copies and the transport. -/
  inclPrism : Fin 2 → (NFinUp.{u} ⊗ Δ[2] ⟶ SimplicialNerve ProductOperators.{w, u})
  /-- The prisms by which the map back splits the inclusions. -/
  splitPrism : Fin 2 → (NFinUp.{u} ⊗ Δ[2] ⟶ SimplicialNerve ProductOperators.{w, u})
  target_proj : target ≫ proj = NFin.ofULift
  ι₀_transport : ι₀ ≫ transport = ι₀ ≫ Ulift.prismUp.{u + 1} NFin.foldHomotopy ≫ s
  ι₁_transport : ι₁ ≫ transport = target
  isCoCartesianEdge_transport : ∀ k, IsCoCartesianEdge proj.{w, u}
    (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ transport))
  transport_proj : transport ≫ proj = Ulift.prismUp.{u + 1} NFin.foldHomotopy ≫ NFin.ofULift
  back_proj : back ≫ proj = fst _ _ ≫ NFin.ofULift
  ι₀_back : ι₀ ≫ back = target
  ι₁_back : ι₁ ≫ back = s
  ι₀_incl : ∀ k, ι₀ ≫ incl k = s
  ι₁_incl : ∀ k, ι₁ ≫ incl k = target
  δ_two_inclPrism : ∀ k, NFinUp.{u} ◁ stdSimplex.δ 2 ≫ inclPrism k =
    Ulift.prismUp.{u + 1} (NFin.copyHomotopy k) ≫ s
  δ_zero_inclPrism : ∀ k, NFinUp.{u} ◁ stdSimplex.δ 0 ≫ inclPrism k = transport
  δ_one_inclPrism : ∀ k, NFinUp.{u} ◁ stdSimplex.δ 1 ≫ inclPrism k = incl k
  δ_two_splitPrism : ∀ k, NFinUp.{u} ◁ stdSimplex.δ 2 ≫ splitPrism k = incl k
  δ_zero_splitPrism : ∀ k, NFinUp.{u} ◁ stdSimplex.δ 0 ≫ splitPrism k = back
  δ_one_splitPrism : ∀ k, NFinUp.{u} ◁ stdSimplex.δ 1 ≫ splitPrism k = fst _ _ ≫ s

/-- The component of the fold in the larger universe. -/
theorem component_foldHomotopy_ofULift (n : FinPtd.{u}) :
    SSet.yonedaEquiv (lift (SSet.const (ULift.up (nerveEquiv.symm n) : NFinUp.{u} _⦋0⦌)) (𝟙 Δ[1]) ≫
        Ulift.prismUp.{u + 1} NFin.foldHomotopy ≫ NFin.ofULift) =
      ComposableArrows.mk₁ (FinPtd.changeUniverse.map (FinPtd.fold₂.app n)) := by
  have h := component_nerveHomotopy FinPtd.fold₂ n
  refine Eq.trans (b := (SSet.yonedaEquiv (lift (SSet.const (nerveEquiv.symm n)) (𝟙 Δ[1]) ≫
    NFin.foldHomotopy)) ⋙ FinPtd.changeUniverse) rfl ?_
  refine (congrArg (fun z => z ⋙ FinPtd.changeUniverse) h).trans ?_
  exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- **Every section of the operators has a doubling, once pairs of presentable quasicategories
have universal bilinear maps.** -/
theorem nonempty_doubling (hB : HasUniversalBilinearMaps.{w, u})
    {s : NFinUp.{u} ⟶ SimplicialNerve ProductOperators.{w, u}} (hs : s ≫ proj = NFin.ofULift) :
    Nonempty (Doubling s) := by
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have := innerFibration_proj.{w, u}
  have hν : ι₁ ≫ Ulift.prismUp.{u + 1} NFin.foldHomotopy = 𝟙 NFinUp.{u} := by
    rw [Ulift.ι₁_prismUp, NFin.ι₁_foldHomotopy, CategoryTheory.Functor.map_id]
  obtain ⟨t, H, m, τ, ht, hH₀, hH₁, hHp, hHc, hm₀, hm₁, hmp, hτ₂, hτ₁, hτ₀, hτp⟩ :=
    exists_sectionPushforward_of_lifts (p := proj.{w, u}) s
      (Ulift.prismUp.{u + 1} NFin.foldHomotopy) hν fun k => by
    obtain ⟨n, rfl⟩ : ∃ n : FinPtd.{u}, (ULift.up (nerveEquiv.symm n) : NFinUp.{u} _⦋0⦌) = k :=
      ⟨nerveEquiv k.down, congrArg ULift.up (nerveEquiv.symm_apply_apply _)⟩
    obtain ⟨⟨m, C⟩, hX⟩ := exists_object_eq
      ((ι₀ ≫ Ulift.prismUp.{u + 1} NFin.foldHomotopy ≫ s).app _
        (ULift.up (nerveEquiv.symm n) : NFinUp.{u} _⦋0⦌))
    obtain rfl : m = 2 * n.card := by
      have h := congrArg (proj.{w, u}.app _) hX
      replace h := h.trans (congrArg (fun g : _ ⟶ NFin.{u + 1} => (ι₀ ≫
        Ulift.prismUp.{u + 1} NFin.foldHomotopy ≫ g).app (op ⦋0⦌)
          (ULift.up (nerveEquiv.symm n))) hs)
      exact congrArg (fun z : ComposableArrows FinPtd.{u + 1} 0 => (z.obj 0).card) h
    rw [← hX, hs, component_foldHomotopy_ofULift]
    exact exists_isCoCartesianEdge_of_surjective hB ⟨2 * n.card, C⟩
      (FinPtd.changeUniverse.map (FinPtd.fold₂.app n))
      fun j => ⟨FinPtd.block 0 j, FinPtd.fold₂_app_block 0 j⟩
  choose i ρ σ hi₀ hi₁ _ hρ₂ hρ₀ hρ₁ _ hσ₂ hσ₀ hσ₁ _ using fun k : Fin 2 =>
    exists_sectionPushforward_inclusion (p := proj.{w, u}) hH₀ hH₁ hHp hτ₂ hτ₁ hτ₀ hτp
      (T := Ulift.prismUp.{u + 1} (NFin.copyTriangle k))
      (ι := Ulift.prismUp.{u + 1} (NFin.copyHomotopy k))
      ((Ulift.whiskerLeft_map_prismUp _ _).trans (congrArg _ (NFin.δ_two_copyTriangle k)))
      ((Ulift.whiskerLeft_map_prismUp _ _).trans (congrArg _ (NFin.δ_zero_copyTriangle k)))
      ((Ulift.whiskerLeft_map_prismUp _ _).trans
        ((congrArg _ (NFin.δ_one_copyTriangle k)).trans Ulift.prismUp_fst))
  exact ⟨⟨t, H, i, m, ρ, σ, ht.trans hs, hH₀, hH₁, hHc,
    hHp.trans (congrArg _ hs), hmp.trans (congrArg _ hs), hm₀, hm₁, hi₀, hi₁, hρ₂, hρ₀, hρ₁, hσ₂,
    hσ₀, hσ₁⟩⟩

namespace Doubling

variable {s : NFinUp.{u} ⟶ SimplicialNerve ProductOperators.{w, u}} (E : Doubling s)

/-- The diagram of quasicategories over pointed finite sets and two triangles. -/
def diagram : SSet.uliftFunctor.{u + 1, u}.obj (NFin.{u} ⊗ twoTriangles) ⟶ CatInfty.{u} :=
  twoTriangles.desc E.splitPrism
    ((E.δ_zero_splitPrism 0).trans (E.δ_zero_splitPrism 1).symm) ≫ forget

/-- The vertices of a triangle as faces of its sides. -/
theorem lift_const_eq (K : SSet.{u + 1}) (j : Fin 3) :
    lift (𝟙 K) (SSet.const ((stdSimplex.obj₀Equiv (n := 2)).symm j)) =
      ![ι₀ ≫ K ◁ stdSimplex.δ 2, ι₁ ≫ K ◁ stdSimplex.δ 2, ι₁ ≫ K ◁ stdSimplex.δ 0] j := by
  fin_cases j <;> refine CartesianMonoidalCategory.hom_ext _ _ (by ext d x; rfl) ?_ <;>
    (ext d x; obtain ⟨⟨n⟩⟩ := d; exact SSet.stdSimplex.ext _ _ fun _ => rfl)

/-- The diagram at the middle is the transported section. -/
theorem map_slice_middle_diagram :
    SSet.uliftFunctor.{u + 1, u}.map (productSlice NFin.{u} (twoTriangles.corner 0 1)) ≫
      E.diagram = E.target ≫ forget :=
  (Category.assoc _ _ _).symm.trans (congrArg (· ≫ forget)
    ((twoTriangles.map_slice_desc 0 _ _ 1).trans
      ((congrArg (· ≫ E.splitPrism 0) (lift_const_eq _ 1)).trans
        ((Category.assoc _ _ _).trans
          ((congrArg (ι₁ ≫ ·) (E.δ_two_splitPrism 0)).trans (E.ι₁_incl 0))))))

/-- The diagram at the end is the section. -/
theorem map_slice_end_diagram :
    SSet.uliftFunctor.{u + 1, u}.map (productSlice NFin.{u} (twoTriangles.corner 0 2)) ≫
      E.diagram = s ≫ forget :=
  (Category.assoc _ _ _).symm.trans (congrArg (· ≫ forget)
    ((twoTriangles.map_slice_desc 0 _ _ 2).trans
      ((congrArg (· ≫ E.splitPrism 0) (lift_const_eq _ 2)).trans
        ((Category.assoc _ _ _).trans
          ((congrArg (ι₁ ≫ ·) (E.δ_zero_splitPrism 0)).trans E.ι₁_back)))))

/-- The sides of a triangle as faces. -/
theorem yonedaEquiv_symm_edge :
    SSet.yonedaEquiv.symm (stdSimplex.edge.{u} 2 0 1 (by decide)) = stdSimplex.δ 2 ∧
      SSet.yonedaEquiv.symm (stdSimplex.edge.{u} 2 1 2 (by decide)) = stdSimplex.δ 0 ∧
      SSet.yonedaEquiv.symm (stdSimplex.edge.{u} 2 0 2 (by decide)) = stdSimplex.δ 1 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    exact SSet.yonedaEquiv.symm_apply_eq.2 (SSet.stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl)

/-- The diagram along a first side is the inclusion. -/
theorem diagram_app_leg (x : NFin.{u} _⦋0⦌) (k : Fin 2) :
    ((liftedEdge (productSliceEdge x (twoTriangles.leg k))).map E.diagram).edge =
      forget.app _
        (SSet.yonedaEquiv (lift (SSet.const (ULift.up x : NFinUp.{u} _⦋0⦌)) (𝟙 Δ[1]) ≫ E.incl k)) :=
  congrArg (forget.app _)
    ((twoTriangles.desc_app_edge k _ _ x (show (0 : Fin 3) ≤ 1 by decide)).trans
    (by rw [yonedaEquiv_symm_edge.1, E.δ_two_splitPrism]))

/-- The diagram along the common side is the map back. -/
theorem diagram_app_base (x : NFin.{u} _⦋0⦌) :
    ((liftedEdge (productSliceEdge x twoTriangles.base)).map E.diagram).edge =
      forget.app _
        (SSet.yonedaEquiv (lift (SSet.const (ULift.up x : NFinUp.{u} _⦋0⦌)) (𝟙 Δ[1]) ≫ E.back)) :=
  congrArg (forget.app _)
    ((twoTriangles.desc_app_edge 0 _ _ x (show (1 : Fin 3) ≤ 2 by decide)).trans
    (by rw [yonedaEquiv_symm_edge.2.1, E.δ_zero_splitPrism]))

/-- The diagram along a long side is constant. -/
theorem diagram_app_long (x : NFin.{u} _⦋0⦌) (k : Fin 2) :
    ((liftedEdge (productSliceEdge x (twoTriangles.long k))).map E.diagram).edge =
      CatInfty.{u}.σ 0 ((s ≫ forget).app _ (ULift.up x)) :=
  (congrArg (forget.app _)
    ((twoTriangles.desc_app_edge k _ _ x (show (0 : Fin 3) ≤ 2 by decide)).trans
    (by rw [yonedaEquiv_symm_edge.2.2, E.δ_one_splitPrism]; exact component_fst_comp s _))).trans
    (SSet.σ_naturality_apply forget 0 _)

end Doubling

end ProductOperators

end InfinityCat
