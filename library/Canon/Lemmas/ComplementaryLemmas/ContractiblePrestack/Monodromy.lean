import Canon.Lemmas.ComplementaryLemmas.ContractiblePrestack.Components
import Canon.Lemmas.InfinityCat.CoherentStrictSquare
import Canon.Lemmas.InfinityCat.ConstantFamilyCoproducts
import Canon.Lemmas.InfinityCat.Stable.CompactGeneratorDetects
import Canon.Lemmas.InfinityCat.Stable.FunctorStable
import Canon.Lemmas.InfinityCat.Stable.HomotopyEvaluation
import Canon.Lemmas.InfinityCat.Stable.SuspensionFamily
import Canon.Lemmas.SatakeTheory.Existence.Strata.RightExact
import Canon.Lemmas.SSet.FunctorComplexHo

/-!
# Extensions of constant maps

Let the constant maps from a space to a stable infinity-category be fully faithful.  They are closed
under shifts, so every extension of two of them is constant up to equivalence.  A group that acts on
a commutative square gives a family of squares over the nerve of the group.  If the square is exact
and the action on its ends trivial, then the action on the corner between them is trivial up to
homotopy.

## Main definitions and results

* `ComplementaryLemmas.ContractiblePrestack.exists_iso_const_of_isPullbackSquare`
* `ComplementaryLemmas.ContractiblePrestack.squareFamily`
* `ComplementaryLemmas.ContractiblePrestack.homMk_nerveEdge_eq_id`: the monodromy of an extension.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open CategoryTheory.Pretriangulated
open SatakeTheory (StableHomotopy)
open FoundationalLemmas.FullyFaithful (isFullyFaithful_iff_infinityCat)
open CoherentNerve (ofNerve squareVertices strictSquare vertexOf nerveEdge)

attribute [local instance 2000] Preorder.smallCategory

noncomputable section

namespace ComplementaryLemmas.ContractiblePrestack

section Constant

variable {K D : SSet.{u}}

/-- Constant maps are right exact. -/
theorem isRightExact_constFunctor [Quasicategory D] : SSet.IsRightExact (constFunctor K D) :=
  (isRightExact_iff_isColimitCocone _).2 fun L _ h x hh => by
    rw [constFunctor_app_vertex]
    exact hh.comp_constFunctor K

/-- **An extension of constant maps is constant** if constant maps are fully faithful. -/
theorem exists_iso_const_of_isPullbackSquare (hD : IsStableCategory D)
    (h : InfinityCat.IsFullyFaithful (constFunctor K D))
    (w : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (ihom K).obj D)
    (hz : IsZeroVertex _ (w.app _ (unitSquareVertex 0 1)))
    (hw : IsPullbackSquare ((unitSquareTriangle 0 1).map w) ((unitSquareTriangle 1 0).map w))
    {x y : D _⦋0⦌} (h₀ : w.app _ (unitSquareVertex 0 0) = (constFunctor K D).app _ x)
    (h₁ : w.app _ (unitSquareVertex 1 1) = (constFunctor K D).app _ y) :
    ∃ m : D _⦋0⦌, Nonempty (hoObj ((constFunctor K D).app _ m) ≅
      hoObj (w.app _ (unitSquareVertex 1 0))) := by
  have := hD.quasicategory
  have hKD := isStableCategory_ihom K hD
  have := hKD.quasicategory
  obtain ⟨_, hF⟩ := StableHomotopy.exists_isTriangulated_of_isRightExact hD hKD
    (isRightExact_constFunctor (K := K))
  let F := StableHomotopy.map hD hKD (constFunctor K D)
  have : F.Full :=
    full_mapHomotopyCategory_of_isFullyFaithful ((isFullyFaithful_iff_infinityCat _).2 h)
  let H : ((ihom K).obj D) _⦋0⦌ → StableHomotopy hKD := hoObj
  obtain ⟨p, q, r, hT⟩ : ∃ (p : H (w.app _ (unitSquareVertex 0 0)) ⟶
      H (w.app _ (unitSquareVertex 1 0))) (q : _ ⟶ H (w.app _ (unitSquareVertex 1 1)))
      (r : _ ⟶ _), Triangle.mk p q r ∈ distTriang (StableHomotopy hKD) := by
    let := hoPreadditive hKD
    let := suspensionHasShift hKD
    have := hasZeroObject_hoFunctor hKD.exists_zero
    have := additive_shiftFunctor_hoFunctor hKD
    let := cofiberPretriangulated hKD (suspensionShiftIso hKD)
    exact exists_distTriang_of_isPullbackSquare (φ := suspensionShiftIso hKD) hKD
      (fun _ => Iff.rfl) _ _ hz hw
  obtain ⟨m, ⟨e⟩⟩ := ObjectProperty.ext_of_isTriangulatedClosed₂ F.essImage _ hT
    ⟨hoObj x, ⟨eqToIso (congrArg hoObj h₀.symm)⟩⟩ ⟨hoObj y, ⟨eqToIso (congrArg hoObj h₁.symm)⟩⟩
  exact ⟨m.as.as, ⟨e⟩⟩

/-- A diagram that is equivalent to a constant one sends the loops of the shape to identities. -/
theorem homMk_eq_id_of_iso_const [Quasicategory D] {v : ((ihom K).obj D) _⦋0⦌} {m : D _⦋0⦌}
    (i : hoObj ((constFunctor K D).app _ m) ≅ hoObj v) {a : K _⦋0⦌} (g : Edge a a) {b : D _⦋0⦌}
    (e : Edge b b) (he : SSet.yonedaEquiv (lift (SSet.const v) (𝟙 _) ≫
      evalHomotopy D (SSet.yonedaEquiv.symm g.edge)) = e.edge) :
    Truncated.HomotopyCategory.homMk e.toTruncated = 𝟙 _ := by
  let γ : (ihom K).obj D ⊗ Δ[1] ⟶ D := evalHomotopy D (SSet.yonedaEquiv.symm g.edge)
  have γ₀ : ι₀ ≫ γ = evalAt D a := by rw [ι₀_evalHomotopy, Edge.yonedaEquiv_symm_app_zero]
  have γ₁ : ι₁ ≫ γ = evalAt D a := by rw [ι₁_evalHomotopy, Edge.yonedaEquiv_symm_app_one]
  have h₁ := (hoNatTrans γ γ₀ γ₁).naturality i.hom
  have h₂ : (hoNatTrans γ γ₀ γ₁).app (hoObj ((constFunctor K D).app _ m)) = 𝟙 _ := by
    have hγ : lift (SSet.const ((constFunctor K D).app _ m)) (𝟙 _) ≫ γ = SSet.const m := by
      rw [← SSet.const_comp]
      simp only [γ, evalHomotopy]
      rw [comp_lift_assoc, lift_snd_assoc, lift_fst, Category.id_comp, ← lift_whiskerLeft_assoc,
        ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry, lift_snd]
    have hv : (evalAt D a).app _ ((constFunctor K D).app _ m) = m :=
      congrArg (fun φ : D ⟶ D => φ.app _ m) (show constFunctor K D ≫ evalAt D a = 𝟙 D by
        rw [comp_evalAt, MonoidalClosed.uncurry_curry, lift_snd])
    have hc : MapEdge.component γ γ₀ γ₁ ((constFunctor K D).app _ m) = Edge.id _ := Edge.ext
      ((congrArg SSet.yonedaEquiv (hγ.trans (by rw [Category.comp_id, lift_fst]))).trans
        ((component_fst_comp (𝟙 D) m).trans (congrArg (fun z => (Edge.id z).edge) hv.symm)))
    exact (congrArg (fun d : Edge _ _ => Truncated.HomotopyCategory.homMk d.toTruncated) hc).trans
      (Truncated.HomotopyCategory.homMk_id (V := (truncation 2).obj D) _)
  have h₃ : (hoNatTrans γ γ₀ γ₁).app (hoObj v) = 𝟙 _ := by
    rw [h₂, Category.id_comp] at h₁
    exact (cancel_epi ((hoFunctor.map (evalAt D a)).toFunctor.map i.hom)).1
      (h₁.trans (Category.comp_id _).symm)
  obtain rfl : (evalAt D a).app _ v = b := (MapEdge.component γ γ₀ γ₁ v).src_eq.symm.trans
    ((congrArg (D.δ 1) he).trans e.src_eq)
  obtain rfl : MapEdge.component γ γ₀ γ₁ v = e := Edge.ext he
  exact h₃

end Constant

variable {C : Type (u + 1)} [Category.{u} C] [SimplicialCategory C] {G : Type (u + 1)} [Group G]
  (T : SingleObj G ⥤ Fin 2 × Fin 2 ⥤ C)

/-- The family of squares of the coherent nerve that an action of a group on a commutative square
gives. -/
def squareFamily : nerve (SingleObj G) ⊗ ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1]) ⟶ SimplicialNerve C where
  app d := ↾fun x => (ofNerve C).app d
    (Functor.prod' x.1 (squareVertices x.2).monotone.functor ⋙ Functor.uncurry.obj T)
  naturality d d' θ := by
    ext x
    exact NatTrans.naturality_apply (ofNerve C) θ
      (Functor.prod' x.1 (squareVertices x.2).monotone.functor ⋙ Functor.uncurry.obj T)

/-- The squares of the family. -/
theorem curry_squareFamily_comp_evalAt (a : (nerve (SingleObj G)) _⦋0⦌) :
    MonoidalClosed.curry (squareFamily T) ≫ evalAt (SimplicialNerve C) a =
      strictSquare (T.obj (SingleObj.star G)) := by
  rw [comp_evalAt, MonoidalClosed.uncurry_curry]
  ext d x
  refine congrArg ((ofNerve C).app d) (CategoryTheory.Functor.ext (fun i => rfl) fun i j f => ?_)
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  exact (congrArg (fun t : SingleObj.star G ⟶ SingleObj.star G =>
    (T.map t).app (squareVertices x i) ≫ (T.obj (SingleObj.star G)).map
      ((squareVertices x).monotone.functor.map f)) (a.map_id 0)).trans
        ((congrArg (· ≫ _) (NatTrans.congr_app (T.map_id _) _)).trans (Category.id_comp _))

/-- A corner of the family on which the group acts trivially is constant. -/
theorem curry_squareFamily_app (i j : Fin 2)
    (h : ∀ g : SingleObj.star G ⟶ SingleObj.star G, (T.map g).app (i, j) = 𝟙 _) :
    (MonoidalClosed.curry (squareFamily T)).app _ (unitSquareVertex i j) =
      (constFunctor _ (SimplicialNerve C)).app _
        (vertexOf ((T.obj (SingleObj.star G)).obj (i, j))) := by
  rw [InfinityCat.curry_app_vertex, curry_snd_app_eq_diagramVertex_const]
  refine congrArg diagramVertex ?_
  ext d x
  refine Eq.trans (congrArg ((ofNerve C).app d) ?_) (NatTrans.naturality_apply (ofNerve C) _ _)
  refine CategoryTheory.Functor.ext (fun i => rfl) fun a b f => ?_
  refine Eq.trans (b := 𝟙 ((T.obj (SingleObj.star G)).obj (i, j))) ?_
    ((Category.id_comp _).trans (Category.comp_id _)).symm
  have e : ∀ t, (T.obj (SingleObj.star G)).map (X := (i, j)) (Y := (i, j)) t = 𝟙 _ := fun t =>
    (congrArg _ (Subsingleton.elim _ _)).trans ((T.obj (SingleObj.star G)).map_id (i, j))
  exact (congrArg (· ≫ _) (h (x.map f))).trans ((Category.id_comp _).trans (e _))

/-- **The monodromy of an extension of constant maps is trivial** if constant maps are fully
faithful. -/
theorem homMk_nerveEdge_eq_id (hC : IsStableCategory (SimplicialNerve C))
    (hff : InfinityCat.IsFullyFaithful (constFunctor (nerve (SingleObj G)) (SimplicialNerve C)))
    (hz : IsZeroVertex (SimplicialNerve C)
      ((strictSquare (T.obj (SingleObj.star G))).app _ (unitSquareVertex 0 1)))
    (hT : IsPullbackSquare ((unitSquareTriangle 0 1).map (strictSquare (T.obj (SingleObj.star G))))
      ((unitSquareTriangle 1 0).map (strictSquare (T.obj (SingleObj.star G)))))
    (h₀ : ∀ g : SingleObj.star G ⟶ SingleObj.star G, (T.map g).app (0, 0) = 𝟙 _)
    (h₁ : ∀ g : SingleObj.star G ⟶ SingleObj.star G, (T.map g).app (1, 1) = 𝟙 _)
    (g : SingleObj.star G ⟶ SingleObj.star G) :
    Truncated.HomotopyCategory.homMk (nerveEdge ((T.map g).app (1, 0))).toTruncated = 𝟙 _ := by
  have := hC.quasicategory
  have := (isStableCategory_ihom (nerve (SingleObj G)) hC).quasicategory
  let w := MonoidalClosed.curry (squareFamily T)
  have hw : ∀ a, w ≫ evalAt (SimplicialNerve C) a = strictSquare (T.obj (SingleObj.star G)) :=
    curry_squareFamily_comp_evalAt T
  have hz' : ∀ a, IsZeroVertex (SimplicialNerve C)
      ((evalAt (SimplicialNerve C) a).app _ (w.app _ (unitSquareVertex 0 1))) := fun a => by
    rwa [← hw a] at hz
  obtain ⟨m, ⟨i⟩⟩ := exists_iso_const_of_isPullbackSquare hC hff w (isZeroVertex_of_evalAt hz')
    ((isPullbackSquare_iff_evalAt hC w hz').2 fun a => by rwa [hw])
    (curry_squareFamily_app T 0 0 h₀) (curry_squareFamily_app T 1 1 h₁)
  refine homMk_eq_id_of_iso_const i (nerve.edgeMk g) _ ?_
  have e : lift (SSet.const (w.app _ (unitSquareVertex 1 0))) (𝟙 _) ≫
      evalHomotopy (SimplicialNerve C) (SSet.yonedaEquiv.symm (nerve.edgeMk g).edge) =
        lift (SSet.yonedaEquiv.symm (nerve.edgeMk g).edge) (SSet.const (unitSquareVertex 1 0)) ≫
          squareFamily T := by
    rw [← SSet.const_comp, evalHomotopy, comp_lift_assoc, lift_snd_assoc, lift_fst,
      Category.id_comp, ← lift_whiskerLeft_assoc, ← MonoidalClosed.uncurry_eq,
      MonoidalClosed.uncurry_curry]
  rw [e, SSet.yonedaEquiv_comp]
  refine congrArg ((ofNerve C).app (op ⦋1⦌)) (ComposableArrows.ext₁ rfl rfl ?_)
  have e₁ : ∀ t, (T.obj (SingleObj.star G)).map (X := (1, 0)) (Y := (1, 0)) t = 𝟙 _ := fun t =>
    (congrArg _ (Subsingleton.elim _ _)).trans ((T.obj (SingleObj.star G)).map_id (1, 0))
  refine Eq.trans (b := (T.map g).app (1, 0)) ?_
    ((Category.id_comp _).trans (Category.comp_id _)).symm
  exact (congrArg (_ ≫ ·) (e₁ _)).trans (Category.comp_id _)

end ComplementaryLemmas.ContractiblePrestack

end
