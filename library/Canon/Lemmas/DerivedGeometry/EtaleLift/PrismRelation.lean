import Canon.Lemmas.DerivedGeometry.Cotangent.Formal.Prism
import Canon.Lemmas.InfinityCat.HomotopyCategoryAdjunction
import Canon.Lemmas.InfinityCat.InvertibleEdge
import Canon.Lemmas.InfinityCat.LocalizationExistence
import Canon.Lemmas.InfinityCat.MapEdges
import Canon.Lemmas.InfinityCat.PointwiseInvertible

/-!
# When the section of a prism is the trivial one

A diagram `G` on the prism in a quasicategory gives a diagram of arrows out of its first vertex
`a`, with vertices the `a ⟶ G(c, r)`.  For the diagram of a derivation the derivation is
`D : (1,0) ⟶ (1,1)` and the zero section is `s : (0,1) ⟶ (1,1)`; they agree when `D` is the
composite of a comparison with `s`, in the homotopy category of arrows.  This holds when the
projection `(1,1) ⟶ (2,1)` is invertible, and it passes forward along a transformation of diagrams
that is invertible at the top row.

## Main definitions and results

* `DerivedGeometry.Prism.arrows G`: the diagram of arrows out of the first vertex.
* `DerivedGeometry.Prism.SectionsAgree G`, with `sectionsAgree_of_isIso_projection`,
  `SectionsAgree.of_transformation` and `SectionsAgree.eq_zeroSection`.
-/

universe v

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  SSet InfinityCat

noncomputable section

namespace DerivedGeometry.Prism

variable {C : SSet.{v}}

/-- The vertex of the prism in a column and a row. -/
abbrev point (c : Fin 3) (r : Fin 2) : prism.{v} _⦋0⦌ :=
  (SSet.stdSimplex.obj₀Equiv.symm c, SSet.stdSimplex.obj₀Equiv.symm r)

/-- The edge of the prism between two comparable vertices. -/
def pointEdge {c c' : Fin 3} {r r' : Fin 2} (hc : c ≤ c') (hr : r ≤ r') :
    Edge (point.{v} c r) (point c' r') :=
  Edge.mk (SSet.stdSimplex.edge 2 c c' hc, SSet.stdSimplex.edge 1 r r' hr)
    (Prod.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl)
      (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl))
    (Prod.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl)
      (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl))

/-- The triangle of the prism on three comparable vertices. -/
def pointTriangle {c c' c'' : Fin 3} {r r' r'' : Fin 2} (hc : c ≤ c') (hc' : c' ≤ c'')
    (hr : r ≤ r') (hr' : r' ≤ r'') :
    Edge.CompStruct (pointEdge.{v} hc hr) (pointEdge hc' hr')
      (pointEdge (hc.trans hc') (hr.trans hr')) :=
  Edge.CompStruct.mk
    (SSet.stdSimplex.triangle c c' c'' hc hc', SSet.stdSimplex.triangle r r' r'' hr hr')
    (Prod.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
      (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl))
    (Prod.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
      (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl))
    (Prod.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
      (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl))

/-- The contraction of the prism to its first vertex. -/
def cone : prism.{v} ⊗ (Δ[1] : SSet.{v}) ⟶ prism where
  app d := ↾fun x =>
    (SSet.stdSimplex.objMk ⟨fun l => if SSet.stdSimplex.asOrderHom x.2 l = 0 then (0 : Fin 3)
        else SSet.stdSimplex.asOrderHom x.1.1 l, fun a b h => by
          have h₁ := (SSet.stdSimplex.asOrderHom x.2).monotone h
          have h₂ := (SSet.stdSimplex.asOrderHom x.1.1).monotone h
          have key : ∀ (i j : Fin 3) (s t : Fin 2), i ≤ j → s ≤ t →
              (if s = 0 then (0 : Fin 3) else i) ≤ (if t = 0 then 0 else j) := by decide
          exact key _ _ _ _ h₂ h₁⟩,
     SSet.stdSimplex.objMk ⟨fun l => if SSet.stdSimplex.asOrderHom x.2 l = 0 then (0 : Fin 2)
        else SSet.stdSimplex.asOrderHom x.1.2 l, fun a b h => by
          have h₁ := (SSet.stdSimplex.asOrderHom x.2).monotone h
          have h₂ := (SSet.stdSimplex.asOrderHom x.1.2).monotone h
          have key : ∀ (i j : Fin 2) (s t : Fin 2), i ≤ j → s ≤ t →
              (if s = 0 then (0 : Fin 2) else i) ≤ (if t = 0 then 0 else j) := by decide
          exact key _ _ _ _ h₂ h₁⟩)
  naturality _ _ _ := rfl

/-- The diagram of arrows out of the first vertex. -/
def arrows (G : prism ⟶ C) : prism ⟶ (ihom (Δ[1] : SSet.{v})).obj C :=
  curry ((β_ (Δ[1] : SSet.{v}) prism).hom ≫ cone ≫ G)

/-- A transformation of diagrams, on the arrows out of the first vertex. -/
def arrowsHom (H : prism ⊗ (Δ[1] : SSet.{v}) ⟶ C) :
    prism ⊗ (Δ[1] : SSet.{v}) ⟶ (ihom (Δ[1] : SSet.{v})).obj C :=
  curry ((α_ _ _ _).inv ≫ ((β_ (Δ[1] : SSet.{v}) prism).hom ≫ cone) ▷ Δ[1] ≫ H)

theorem ι₀_arrowsHom (H : prism ⊗ (Δ[1] : SSet.{v}) ⟶ C) :
    ι₀ ≫ arrowsHom H = arrows (ι₀ ≫ H) := by
  rw [arrowsHom, ← curry_natural_left, arrows]
  rfl

theorem ι₁_arrowsHom (H : prism ⊗ (Δ[1] : SSet.{v}) ⟶ C) :
    ι₁ ≫ arrowsHom H = arrows (ι₁ ≫ H) := by
  rw [arrowsHom, ← curry_natural_left, arrows]
  rfl

variable (C) in
/-- The homotopy category of arrows. -/
abbrev ArrowsHo : Type v :=
  ((truncation 2).obj ((ihom (Δ[1] : SSet.{v})).obj C)).HomotopyCategory

/-- The arrow at a vertex of the prism, in the homotopy category. -/
abbrev node (G : prism ⟶ C) (c : Fin 3) (r : Fin 2) : ArrowsHo C :=
  Truncated.HomotopyCategory.mk ((arrows G).app _ (point c r))

/-- The map of arrows along an edge of the prism, in the homotopy category. -/
def link (G : prism ⟶ C) {c c' : Fin 3} {r r' : Fin 2} (hc : c ≤ c') (hr : r ≤ r') :
    node G c r ⟶ node G c' r' :=
  Truncated.HomotopyCategory.homMk ((pointEdge hc hr).map (arrows G)).toTruncated

theorem link_comp (G : prism ⟶ C) {c c' c'' : Fin 3} {r r' r'' : Fin 2} (hc : c ≤ c')
    (hc' : c' ≤ c'') (hr : r ≤ r') (hr' : r' ≤ r'') :
    link G hc hr ≫ link G hc' hr' = link G (hc.trans hc') (hr.trans hr') :=
  Truncated.HomotopyCategory.homMk_comp_homMk
    ((pointTriangle hc hc' hr hr').map (arrows G)).toTruncated

/-- The derivation of a diagram is the comparison followed by its zero section. -/
def SectionsAgree (G : prism ⟶ C) : Prop :=
  ∃ x : node G 1 0 ⟶ node G 0 1,
    x ≫ link G (c := 0) (c' := 2) (r := 1) (r' := 1) (Fin.zero_le 2) le_rfl =
        link G (c := 1) (c' := 2) (r := 0) (r' := 1) (by decide) (Fin.zero_le 1) ∧
      x ≫ link G (c := 0) (c' := 1) (r := 1) (r' := 1) (Fin.zero_le 1) le_rfl =
        link G (c := 1) (c' := 1) (r := 0) (r' := 1) le_rfl (Fin.zero_le 1)

/-- If the projection and the long edge of the second row are invertible, the sections agree. -/
theorem sectionsAgree_of_isIso_projection (G : prism ⟶ C)
    (hp : IsIso (link G (c := 1) (c' := 2) (r := 1) (r' := 1) (by decide) le_rfl))
    (hj : IsIso (link G (c := 0) (c' := 2) (r := 1) (r' := 1) (Fin.zero_le 2) le_rfl)) :
    SectionsAgree G := by
  refine ⟨link G (c := 1) (c' := 2) (r := 0) (r' := 1) (by decide) (Fin.zero_le 1) ≫ inv
    (link G (c := 0) (c' := 2) (r := 1) (r' := 1) (Fin.zero_le 2) le_rfl), by simp, ?_⟩
  rw [← cancel_mono (link G (c := 1) (c' := 2) (r := 1) (r' := 1) (by decide) le_rfl)]
  simp only [Category.assoc, link_comp, IsIso.inv_hom_id, Category.comp_id]

/-- If the comparison and the long edge are equal and invertible, agreeing sections are equal
up to the identification of their sources. -/
theorem SectionsAgree.eq_zeroSection {G : prism ⟶ C} (h : SectionsAgree G)
    (hj : IsIso (link G (c := 0) (c' := 2) (r := 1) (r' := 1) (Fin.zero_le 2) le_rfl)) :
    link G (c := 1) (c' := 1) (r := 0) (r' := 1) le_rfl (Fin.zero_le 1) =
      link G (c := 1) (c' := 2) (r := 0) (r' := 1) (by decide) (Fin.zero_le 1) ≫
        inv (link G (c := 0) (c' := 2) (r := 1) (r' := 1) (Fin.zero_le 2) le_rfl) ≫
          link G (c := 0) (c' := 1) (r := 1) (r' := 1) (Fin.zero_le 1) le_rfl := by
  obtain ⟨x, hx, hx'⟩ := h
  rw [← hx', ← hx]
  simp

variable [Quasicategory C]

/-- The map of arrows along an edge of the prism is invertible if the edge is. -/
theorem isIso_link (G : prism ⟶ C) {c c' : Fin 3} {r r' : Fin 2} (hc : c ≤ c') (hr : r ≤ r')
    (h : C.IsInvertibleEdge (G.app _ (pointEdge hc hr).edge)) : IsIso (link G hc hr) := by
  refine (isInvertibleEdge_iff_isIso_homMk _).1 ?_
  let e : (Δ[1] : SSet.{v}) ⟶ prism := SSet.yonedaEquiv.symm (pointEdge hc hr).edge
  have he : (arrows G).app _ (pointEdge hc hr).edge =
      SSet.yonedaEquiv (curry ((Δ[1] : SSet.{v}) ◁ e ≫ (β_ _ _).hom ≫ cone ≫ G)) := by
    rw [curry_natural_left, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl
  change IsInvertibleEdge ((ihom (Δ[1] : SSet.{v})).obj C) ((arrows G).app _ (pointEdge hc hr).edge)
  rw [he]
  refine isInvertibleEdge_curry_of_components _ fun i => ?_
  obtain ⟨i, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective i
  fin_cases i
  · refine cast (congrArg C.IsInvertibleEdge (?_ : C.σ 0 (G.app _ (point 0 0)) = _))
      ⟨(SSet.Edge.InvStruct.invStructId _).ofEq (SSet.Edge.id_edge _)⟩
    rw [← SSet.σ_naturality_apply]
    exact congrArg (G.app _) (Prod.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
      (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl))
  · refine cast (congrArg C.IsInvertibleEdge (?_ : G.app _ (pointEdge hc hr).edge = _)) h
    exact congrArg (G.app _) (Prod.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
      (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl))

/-- The component of a transformation of diagrams at a vertex. -/
def transition (H : prism ⊗ (Δ[1] : SSet.{v}) ⟶ C) {G G' : prism ⟶ C} (h₀ : ι₀ ≫ H = G)
    (h₁ : ι₁ ≫ H = G') (c : Fin 3) (r : Fin 2) : node G c r ⟶ node G' c r :=
  Truncated.HomotopyCategory.homMk
    (MapEdge.component (arrowsHom H) (by rw [ι₀_arrowsHom, h₀]) (by rw [ι₁_arrowsHom, h₁])
      (point c r)).toTruncated

/-- The components commute with the maps of arrows. -/
theorem link_transition (H : prism ⊗ (Δ[1] : SSet.{v}) ⟶ C) {G G' : prism ⟶ C} (h₀ : ι₀ ≫ H = G)
    (h₁ : ι₁ ≫ H = G') {c c' : Fin 3} {r r' : Fin 2} (hc : c ≤ c') (hr : r ≤ r') :
    link G hc hr ≫ transition H h₀ h₁ c' r' = transition H h₀ h₁ c r ≫ link G' hc hr := by
  subst h₀ h₁
  let q : Edge (X := (Δ[1] : SSet.{v})) (SSet.stdSimplex.obj₀Equiv.symm 0) (SSet.stdSimplex.obj₀Equiv.symm 1) :=
    Edge.mk (yonedaEquiv (𝟙 _)) (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl)
      (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl)
  refine HoCat.square_congr (LocalizationExistence.homMk_square (arrowsHom H)
    (pointEdge.{v} hc hr) q) ?_ ?_ ?_ ?_
  · conv_rhs => rw [← ι₀_arrowsHom]
    exact congrArg ((arrowsHom H).app _) (Prod.ext rfl (SSet.stdSimplex.ext _ _ fun l => by
      fin_cases l <;> rfl))
  · exact congrArg ((arrowsHom H).app _) (Prod.ext
      (congrArg (fun θ : ⦋1⦌ ⟶ ⦋0⦌ => prism.map θ.op _) (Subsingleton.elim _ _)) rfl)
  · exact congrArg ((arrowsHom H).app _) (Prod.ext
      (congrArg (fun θ : ⦋1⦌ ⟶ ⦋0⦌ => prism.map θ.op _) (Subsingleton.elim _ _)) rfl)
  · conv_rhs => rw [← ι₁_arrowsHom]
    exact congrArg ((arrowsHom H).app _) (Prod.ext rfl (SSet.stdSimplex.ext _ _ fun l => by
      fin_cases l <;> rfl))

/-- A component is invertible if it is invertible at both ends of the arrow. -/
theorem isIso_transition (H : prism ⊗ (Δ[1] : SSet.{v}) ⟶ C) {G G' : prism ⟶ C}
    (h₀ : ι₀ ≫ H = G) (h₁ : ι₁ ≫ H = G') (c : Fin 3) (r : Fin 2)
    (h : C.IsInvertibleEdge (yonedaEquiv (lift (SSet.const (point 0 0)) (𝟙 Δ[1]) ≫ H)))
    (h' : C.IsInvertibleEdge (yonedaEquiv (lift (SSet.const (point c r)) (𝟙 Δ[1]) ≫ H))) :
    IsIso (transition H h₀ h₁ c r) := by
  refine (isInvertibleEdge_iff_isIso_homMk _).1 ?_
  change IsInvertibleEdge ((ihom (Δ[1] : SSet.{v})).obj C) (yonedaEquiv _)
  rw [arrowsHom, ← curry_natural_left]
  refine isInvertibleEdge_curry_of_components _ fun i => ?_
  obtain ⟨i, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective i
  fin_cases i
  · convert h using 2
    simp only [← Category.assoc]
    refine congrArg (· ≫ H) (NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun t => ?_))
    exact Prod.ext (Prod.ext (SSet.stdSimplex.ext _ _ fun l => rfl)
      (SSet.stdSimplex.ext _ _ fun l => rfl)) rfl
  · convert h' using 2
    simp only [← Category.assoc]
    refine congrArg (· ≫ H) (NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun t => ?_))
    exact Prod.ext (Prod.ext (SSet.stdSimplex.ext _ _ fun l => rfl)
      (SSet.stdSimplex.ext _ _ fun l => rfl)) rfl

/-- Agreement of the sections passes forward along a transformation that is invertible at the
copy of the algebra on the top row. -/
theorem SectionsAgree.of_transformation {G G' : prism ⟶ C} (hG : SectionsAgree G)
    (H : prism ⊗ (Δ[1] : SSet.{v}) ⟶ C) (h₀ : ι₀ ≫ H = G) (h₁ : ι₁ ≫ H = G')
    (h : C.IsInvertibleEdge (yonedaEquiv (lift (SSet.const (point 0 0)) (𝟙 Δ[1]) ≫ H)))
    (h' : C.IsInvertibleEdge (yonedaEquiv (lift (SSet.const (point 1 0)) (𝟙 Δ[1]) ≫ H))) :
    SectionsAgree G' := by
  obtain ⟨x, hx, hx'⟩ := hG
  have := isIso_transition H h₀ h₁ 1 0 h h'
  refine ⟨inv (transition H h₀ h₁ 1 0) ≫ x ≫ transition H h₀ h₁ 0 1, ?_, ?_⟩
  · rw [Category.assoc, Category.assoc, ← link_transition H h₀ h₁, ← Category.assoc x, hx,
      link_transition H h₀ h₁, IsIso.inv_hom_id_assoc]
  · rw [Category.assoc, Category.assoc, ← link_transition H h₀ h₁, ← Category.assoc x, hx',
      link_transition H h₀ h₁, IsIso.inv_hom_id_assoc]

end DerivedGeometry.Prism

end
