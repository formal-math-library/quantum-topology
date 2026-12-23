import Canon.Bridge.Proofs.InfinityCat.CatLimits.StrictSpan
import Canon.Lemmas.InfinityCat.LocalizationNerve
import Canon.Lemmas.InfinityCat.PointwiseInvertible

/-!
# Transformations of strict squares

A transformation of commutative squares in the category underlying a simplicial category gives an
edge between their squares in the coherent nerve, invertible when its components are.

## Main results

* `CoherentNerve.exists_invertibleEdge_strictSquare`.
-/

universe w v u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory CartesianMonoidalCategory
  Opposite SSet InfinityCat

namespace CoherentNerve

attribute [local instance 2000] Preorder.smallCategory

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- A transformation of squares with invertible components gives an invertible edge of squares. -/
theorem exists_invertibleEdge_strictSquare [Quasicategory (SimplicialNerve C)]
    {S S' : Fin 2 × Fin 2 ⥤ C} (α : S ⟶ S')
    (hα : ∀ c, InvertsEdge (ofNerve C) (ComposableArrows.mk₁ (α.app c))) :
    ∃ b : Edge (homVertexEquiv ((Δ[1] : SSet.{max u v}) ⊗ Δ[1]) (SimplicialNerve C)
        (strictSquare S))
        (homVertexEquiv ((Δ[1] : SSet.{max u v}) ⊗ Δ[1]) (SimplicialNerve C) (strictSquare S')),
      ((ihom ((Δ[1] : SSet.{max u v}) ⊗ Δ[1])).obj (SimplicialNerve C)).IsInvertibleEdge
        b.edge := by
  let G : ComposableArrows (Fin 2 × Fin 2 ⥤ C) 1 := ComposableArrows.mk₁ α
  let F : Fin 2 × (Fin 2 × Fin 2) ⥤ C :=
    { obj := fun x => (G.obj x.1).obj x.2
      map := fun {x y} h => (G.map (homOfLE (leOfHom h).1)).app x.2 ≫
        (G.obj y.1).map (homOfLE (leOfHom h).2)
      map_id := fun x => by
        have e : (G.obj x.1).map (homOfLE (le_refl x.2)) = 𝟙 _ :=
          (congrArg (G.obj x.1).map (Subsingleton.elim _ _)).trans ((G.obj x.1).map_id x.2)
        show (G.map (homOfLE (le_refl x.1))).app x.2 ≫ (G.obj x.1).map (homOfLE (le_refl x.2)) = _
        rw [e, Category.comp_id, Subsingleton.elim (homOfLE _ : x.1 ⟶ x.1) (𝟙 x.1),
          CategoryTheory.Functor.map_id]
        rfl
      map_comp := fun {x y z} h h' => by
        have e₁ : G.map (homOfLE ((leOfHom h).1.trans (leOfHom h').1)) =
            G.map (homOfLE (leOfHom h).1) ≫ G.map (homOfLE (leOfHom h').1) :=
          (congrArg G.map (Subsingleton.elim _ _)).trans (G.map_comp _ _)
        have e₂ : (G.obj z.1).map (homOfLE ((leOfHom h).2.trans (leOfHom h').2)) =
            (G.obj z.1).map (homOfLE (leOfHom h).2) ≫ (G.obj z.1).map (homOfLE (leOfHom h').2) :=
          (congrArg (G.obj z.1).map (Subsingleton.elim _ _)).trans ((G.obj z.1).map_comp _ _)
        rw [e₁, e₂]
        simp only [NatTrans.comp_app, Category.assoc, NatTrans.naturality_assoc] }
  let V : ∀ {d : SimplexCategoryᵒᵖ},
      (((Δ[1] : SSet.{max u v}) ⊗ Δ[1]) ⊗ Δ[1] : SSet.{max u v}).obj d →
        (Fin (d.unop.len + 1) →o Fin 2 × (Fin 2 × Fin 2)) :=
    fun x => (stdSimplex.asOrderHom x.2).prod (squareVertices x.1)
  let H : (((Δ[1] : SSet.{max u v}) ⊗ Δ[1]) ⊗ Δ[1] : SSet.{max u v}) ⟶ SimplicialNerve C :=
    { app := fun d => ↾fun x => (ofNerve C).app d ((V x).monotone.functor ⋙ F)
      naturality := fun d d' θ => by
        ext x
        exact NatTrans.naturality_apply (ofNerve C) θ ((V x).monotone.functor ⋙ F) }
  have hend : ∀ (i : Fin 2) (T : Fin 2 × Fin 2 ⥤ C),
      (ComposableArrows.mk₁ α).obj i = T →
      ∀ {d : SimplexCategoryᵒᵖ} (x : (((Δ[1] : SSet.{max u v}) ⊗ Δ[1]) ⊗ Δ[1] :
        SSet.{max u v}).obj d), (∀ l, stdSimplex.asOrderHom x.2 l = i) →
        (V x).monotone.functor ⋙ F = (squareVertices x.1).monotone.functor ⋙ T := by
    rintro i T rfl d x hx
    refine CategoryTheory.Functor.hext (fun l => ?_) fun l l' e => ?_
    · show (G.obj (stdSimplex.asOrderHom x.2 l)).obj (squareVertices x.1 l) = _
      rw [hx l]
      rfl
    · have key : ∀ (a a' : Fin 2) (ha : a = i) (ha' : a' = i) (c c' : Fin 2 × Fin 2)
          (p : ((a, c) : Fin 2 × (Fin 2 × Fin 2)) ⟶ (a', c')) (p' : c ⟶ c'),
          HEq (F.map p) ((G.obj i).map p') := by
        intro a a' ha ha' c c' p p'
        subst a; subst a'
        refine heq_of_eq ?_
        show (G.map (homOfLE (leOfHom p).1)).app c ≫ (G.obj i).map (homOfLE (leOfHom p).2) = _
        rw [Subsingleton.elim (homOfLE _ : i ⟶ i) (𝟙 i), CategoryTheory.Functor.map_id,
          NatTrans.id_app, Category.id_comp, Subsingleton.elim (homOfLE _ : c ⟶ c') p']
      exact key _ _ (hx l) (hx l') _ _ ((V x).monotone.functor.map e)
        ((squareVertices x.1).monotone.functor.map e)
  have h₀ : ι₀ ≫ H = strictSquare S := by
    ext d x
    exact congrArg ((ofNerve C).app d) (hend 0 S rfl _ fun _ => rfl)
  have h₁ : ι₁ ≫ H = strictSquare S' := by
    ext d x
    exact congrArg ((ofNerve C).app d) (hend 1 S' rfl _ fun _ => rfl)
  obtain ⟨b, hb⟩ := exists_edge_of_homotopy H h₀ h₁
  refine ⟨b, isInvertibleEdge_of_components b fun k => ?_⟩
  let c := squareVertices k 0
  have hk : SSet.yonedaEquiv (CartesianMonoidalCategory.lift (SSet.const k)
      (𝟙 (Δ[1] : SSet.{max u v})) ≫ H) =
        (ofNerve C).app (op ⦋1⦌) (ComposableArrows.mk₁ (α.app c)) := by
    rw [SSet.yonedaEquiv_comp]
    refine congrArg ((ofNerve C).app _) (ComposableArrows.ext₁ rfl rfl ?_)
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    show (G.map (homOfLE (by decide : (0 : Fin 2) ≤ 1))).app c ≫
      (G.obj 1).map (homOfLE (le_refl c)) = α.app c
    have e : (G.obj 1).map (homOfLE (le_refl c)) = 𝟙 _ :=
      (congrArg (G.obj 1).map (Subsingleton.elim _ _)).trans ((G.obj 1).map_id c)
    rw [e, Category.comp_id]
    rfl
  rw [hb k, hk]
  obtain ⟨I⟩ := (hα c).nonempty_invStruct
  exact ⟨I.ofEq rfl⟩

end CoherentNerve
