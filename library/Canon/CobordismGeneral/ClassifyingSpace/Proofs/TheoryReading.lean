import Canon.CobordismGeneral.ClassifyingSpace.Proofs.TheoryEdges
import Canon.Lemmas.CobordismGeneral.ClassifyingSpace.NerveValued

/-!
# Reading the theory of a map of diagonals in categories

When the values of `G` are nerves of categories, the theory of a map `β` of diagonals gives back
the morphisms of `β`: at an edge of the diagonal, the value over `(1, …, 1)` followed by the
passage to the last vertices is the morphism of `β` at that edge.

## Main results

* `CobordismGeneral.transport_diagonalFamily_heq`
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet

namespace CobordismGeneral

open HigherCat NerveFamily

/-- The morphisms on the sides of a triangle of a nerve compose, up to their endpoints. -/
theorem homEquiv_comp_heq {C : Type} [SmallCategory C] {x y y' z x' z' : ComposableArrows C 0}
    (a : (nerve C).Edge x y) (b : (nerve C).Edge y' z) (c : (nerve C).Edge x' z')
    (s : ComposableArrows C 2) (h₂ : (nerve C).δ 2 s = a.edge) (h₀ : (nerve C).δ 0 s = b.edge)
    (h₁ : (nerve C).δ 1 s = c.edge) (hy : nerveEquiv y = nerveEquiv y') :
    HEq (nerve.homEquiv a ≫ eqToHom hy ≫ nerve.homEquiv b) (nerve.homEquiv c) := by
  obtain rfl := nerveEquiv.injective hy
  obtain rfl : x = x' := by
    have e := congrArg (fun g => g s) (congrArg ConcreteCategory.hom
      ((nerve C).δ_comp_δ (n := 0) (i := (1 : Fin 2)) (j := 1) le_rfl))
    exact (a.src_eq.symm.trans ((congrArg ((nerve C).δ 1) h₂.symm).trans e)).trans
      ((congrArg ((nerve C).δ 1) h₁).trans c.src_eq)
  obtain rfl : z = z' := by
    have e := congrArg (fun g => g s) (congrArg ConcreteCategory.hom
      ((nerve C).δ_comp_δ_self (n := 0) (i := (0 : Fin 2))))
    exact (b.tgt_eq.symm.trans ((congrArg ((nerve C).δ 0) h₀.symm).trans e)).trans
      ((congrArg ((nerve C).δ 0) h₁).trans c.tgt_eq)
  rw [eqToHom_refl, Category.id_comp]
  exact heq_of_eq (nerve.homEquiv_comp (Edge.CompStruct.mk s h₂ h₀ h₁))

/-- A morphism under the identity functor followed by a conjugate morphism is their composite,
up to endpoints. -/
theorem map_comp_conj_heq {C : Type} [SmallCategory C] (Q : C ⥤ C) (hQ : Q = 𝟭 C)
    {a b b' c c' : C} (u : a ⟶ b) (h : Q.obj b = b') (t : b' ⟶ c) (h' : c = c') (hb : b = b') :
    HEq (Q.map u ≫ eqToHom h ≫ t ≫ eqToHom h') (u ≫ eqToHom hb ≫ t) := by
  subst hQ hb h'
  simp

variable {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} n} {P : SegalGamma ⥤ Cat.{0, 0}}
  (β : A ⋙ classifyingDiagonalFunctor n ⟶ P ⋙ nerveFunctor) {K : SSet.{0}}

/-- The theory of a map of diagonals as a family with values in nerves. -/
abbrev diagonalNerveFamily (K : SSet.{0}) :
    CoherentFamily (Functor.uncurry.obj A)
      ((CategoryTheory.Prod.fst SegalGamma (Fin n → SimplexCategory)ᵒᵖ ⋙ P) ⋙ nerveFunctor) K :=
  diagonalFamily β K

/-- It is coherent. -/
theorem diagonalNerveFamily_isCoherent : (diagonalNerveFamily β K).IsCoherent :=
  diagonalFamily_isCoherent β K

/-- At an edge of the diagonal the value over `(1, …, 1)`, then the passage to the last vertices,
is the morphism of `β` at that edge. -/
theorem transport_diagonalFamily_heq (j : SegalGamma)
    (e : ((A.obj j).obj (op fun _ : Fin n => ⦋1⦌)) _⦋1⦌) {κ κ' : K _⦋0⦌} (k : Edge κ κ') :
    let d : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ := (j, op fun _ => ⦋1⦌)
    let d' : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ := (j, op (zeroIndex n))
    let f : d ⟶ d' := (𝟙 j, Quiver.Hom.op fun _ => SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)
    let F := Functor.uncurry.obj A
    ∀ {y : (F.obj d') _⦋0⦌} (hy : (F.map f).app _ ((F.obj d).δ 0 e) = y),
      HEq (((CategoryTheory.Prod.fst SegalGamma _ ⋙ P).map f).toFunctor.map
          (valueHom (componentMap (diagonalNerveFamily β K) d)
            (prodEdge (Edge.mk' (X := F.obj d) e) k)) ≫
          transport (diagonalNerveFamily_isCoherent β) f hy κ')
        (valueHom (β.app j)
          (Edge.mk' (X := (A ⋙ classifyingDiagonalFunctor n).obj j) e)) := by
  intro d d' f F y hy
  obtain ⟨s, h₂, h₀, h₁⟩ := exists_triangle_diagonalFamily β j e k.edge
  have hv : valueObj (componentMap (diagonalNerveFamily β K) d) ((F.obj d).δ 0 e, κ') =
      valueObj (diagonalNerveFamily β K 1 (ComposableArrows.mk₁ f))
        ((F.obj d).δ 0 e, chainVertex 1 0, κ') :=
    ((transport_src (diagonalNerveFamily_isCoherent β) f _ κ').trans
      (Functor.congr_obj (congrArg Cat.Hom.toFunctor (P.map_id j)) _)).symm
  refine (map_comp_conj_heq (P.map (𝟙 j)).toFunctor (congrArg Cat.Hom.toFunctor (P.map_id j))
    _ _ _ _ hv).trans ?_
  refine homEquiv_comp_heq
    ((prodEdge (Edge.mk' (X := F.obj d) e) k).map (componentMap (diagonalNerveFamily β K) d))
    ((chainEdge ((F.obj d).δ 0 e) κ' (Fin.zero_le (1 : Fin 2))).map
      (diagonalNerveFamily β K 1 (ComposableArrows.mk₁ f)))
    ((Edge.mk' (X := (A ⋙ classifyingDiagonalFunctor n).obj j) e).map (β.app j)) s ?_ ?_ h₁ hv
  · refine h₂.trans ?_
    exact (diagonalFamily_app_mk₀ β d e _ _).trans (diagonalFamily_app_mk₀ β d e _ _).symm
  · refine h₀.trans ?_
    let B := (A.obj j).obj (op fun _ : Fin n => ⦋1⦌)
    refine Eq.trans (b := (diagonalFamily β K 1 (ComposableArrows.mk₁ f)).app _
      (B.σ 0 (B.δ 0 e), SSet.stdSimplex.objEquiv.symm (𝟙 _), (Edge.id κ').edge)) rfl ?_
    refine congrArg (fun t => (diagonalFamily β K 1 (ComposableArrows.mk₁ f)).app _ t)
      (Prod.ext rfl (Prod.ext ?_ rfl))
    ext l
    fin_cases l <;> rfl

end CobordismGeneral
