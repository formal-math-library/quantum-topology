import Canon.AlgebraicTopology.Quasicategory.Ambidexterity.BeckChevalley
import Canon.Lemmas.ComplementaryLemmas.Ambidexterity.CartesianCells
import Canon.Lemmas.Quasicategory.ArrowEval

/-!
# Full inclusions and 2-cells

A monomorphism `j : A ⟶ B` of simplicial sets is a full inclusion if it contains every simplex of
`B` with vertices in its image.  Whiskering with a full inclusion of quasicategories is bijective on
2-cells of the homotopy 2-category.  The fibres over the two ends of an edge are full inclusions in
the part of the fibration over the edge.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace ComplementaryLemmas.CartesianCells

open InfinityCat InfinityCat.TwoCells

variable {A B C X K : SSet.{u}}

/-- A monomorphism is a *full inclusion* if every map whose vertices are in its image factors
through it. -/
structure IsFullInclusion (j : A ⟶ B) : Prop where
  mono : Mono j
  exists_lift : ∀ ⦃K : SSet.{u}⦄ (f : K ⟶ B), (∀ k : K _⦋0⦌, ∃ a, j.app _ a = f.app _ k) →
    ∃ g, g ≫ j = f

/-- The standard simplices are thin. -/
theorem isThin_stdSimplex (n : ℕ) : IsThin (Δ[n] : SSet.{u}) :=
  fun _ _ _ h => stdSimplex.hom_ext_of_vertices h

/-- The value of a map out of `K ⊗ Δ[n]` at a vertex is the value of its restriction to a vertex of
`Δ[n]`. -/
theorem app_vertex_eq_of_restrict {n : ℕ} {f : K ⊗ Δ[n] ⟶ B} {c : K ⟶ B}
    (t : (Δ[n] : SSet.{u}) _⦋0⦌) (hc : lift (𝟙 K) (SSet.const t) ≫ f = c) (k : K _⦋0⦌) :
    f.app _ (k, t) = c.app _ k := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app hc (op ⦋0⦌)) k
  have ht : (SSet.const t : K ⟶ Δ[n]).app (op ⦋0⦌) k = t := const_app_zero _ _
  have e : (lift (𝟙 K) (SSet.const t)).app (op ⦋0⦌) k = (k, t) := Prod.ext rfl ht
  exact (congrArg (f.app _) e.symm).trans h

/-- The vertices of a homotopy between maps that factor through `j` are in the image of `j`. -/
theorem exists_app_eq_of_ends {j : A ⟶ B} {f : K ⊗ Δ[1] ⟶ B} {a b : K ⟶ A}
    (h₀ : ι₀ ≫ f = a ≫ j) (h₁ : ι₁ ≫ f = b ≫ j) (v : (K ⊗ Δ[1] : SSet.{u}) _⦋0⦌) :
    ∃ x, j.app _ x = f.app _ v := by
  obtain ⟨k, t⟩ := v
  obtain ⟨l, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
  have two : ∀ l : Fin 2, l = 0 ∨ l = 1 := by decide
  rcases two l with rfl | rfl
  · exact ⟨a.app _ k, (app_vertex_eq_of_restrict _ h₀ k).symm⟩
  · exact ⟨b.app _ k, (app_vertex_eq_of_restrict _ h₁ k).symm⟩

/-- The vertices of a prism with two sides that factor through `j` are in the image of `j`. -/
theorem exists_app_eq_of_sides {j : A ⟶ B} {f : K ⊗ Δ[2] ⟶ B} {a b : K ⊗ Δ[1] ⟶ A}
    (h₂ : K ◁ stdSimplex.δ 2 ≫ f = a ≫ j) (h₁ : K ◁ stdSimplex.δ 1 ≫ f = b ≫ j)
    (v : (K ⊗ Δ[2] : SSet.{u}) _⦋0⦌) : ∃ x, j.app _ x = f.app _ v := by
  obtain ⟨k, t⟩ := v
  have key (l : Fin 3) (c : K ⊗ Δ[1] ⟶ A) (hc : K ◁ stdSimplex.δ l ≫ f = c ≫ j) (r : Fin 2)
      (hr : l.succAbove r = stdSimplex.obj₀Equiv t) : ∃ x, j.app _ x = f.app _ (k, t) := by
    have e : (stdSimplex.δ l : (Δ[1] : SSet.{u}) ⟶ Δ[2]).app _ (stdSimplex.obj₀Equiv.symm r) = t :=
      stdSimplex.obj₀Equiv.injective hr
    subst e
    exact ⟨_, (ConcreteCategory.congr_hom (NatTrans.congr_app hc (op ⦋0⦌))
      ((k, stdSimplex.obj₀Equiv.symm r) : (K ⊗ Δ[1] : SSet.{u}) _⦋0⦌)).symm⟩
  obtain ⟨r, hr⟩ | ⟨r, hr⟩ := (by decide : ∀ s : Fin 3, (∃ r : Fin 2, (2 : Fin 3).succAbove r = s) ∨
    ∃ r : Fin 2, (1 : Fin 3).succAbove r = s) (stdSimplex.obj₀Equiv t)
  · exact key 2 a h₂ r hr
  · exact key 1 b h₁ r hr

attribute [local instance] homCategoryQCat

/-- Two homotopies with the same ends have the same 2-cell exactly when a prism with a constant
last side joins them. -/
theorem twoCell_eq_twoCell_iff {D E : SSet.QCat.{u}} {f g : D ⟶ E} (a b : D.obj ⊗ Δ[1] ⟶ E.obj)
    (a₀ : ι₀ ≫ a = f.hom) (a₁ : ι₁ ≫ a = g.hom) (b₀ : ι₀ ≫ b = f.hom) (b₁ : ι₁ ≫ b = g.hom) :
    twoCell a a₀ a₁ = twoCell b b₀ b₁ ↔
      ∃ σ : D.obj ⊗ Δ[2] ⟶ E.obj, D.obj ◁ stdSimplex.δ 2 ≫ σ = a ∧
        D.obj ◁ stdSimplex.δ 0 ≫ σ = fst D.obj Δ[1] ≫ g.hom ∧ D.obj ◁ stdSimplex.δ 1 ≫ σ = b := by
  rw [← twoCell_comp_twoCell_iff a (fst D.obj Δ[1] ≫ g.hom) b a₀ a₁ (ι₀_fst_assoc _ _)
    (ι₁_fst_assoc _ _) b₀ b₁, twoCell_fst, Category.comp_id]

/-- Whiskering with a full inclusion is bijective on 2-cells. -/
theorem IsFullInclusion.bijective_whiskerRight {D E F : SSet.QCat.{u}} {J : E ⟶ F}
    (hJ : IsFullInclusion J.hom) (f g : D ⟶ E) :
    Function.Bijective fun m : f ⟶ g => Bicategory.whiskerRight m J := by
  have := hJ.mono
  constructor
  · intro m m' h
    obtain ⟨a, a₀, a₁, rfl⟩ := exists_twoCell_eq m
    obtain ⟨b, b₀, b₁, rfl⟩ := exists_twoCell_eq m'
    have e := twoCell_whiskerRight a a₀ a₁ J (by rw [reassoc_of% a₀]; rfl)
      (by rw [reassoc_of% a₁]; rfl)
    have e' := twoCell_whiskerRight b b₀ b₁ J (by rw [reassoc_of% b₀]; rfl)
      (by rw [reassoc_of% b₁]; rfl)
    obtain ⟨σ, hσ₂, hσ₀, hσ₁⟩ := (twoCell_eq_twoCell_iff _ _ _ _ _ _).1
      (e.symm.trans (h.trans e'))
    obtain ⟨τ, rfl⟩ := hJ.exists_lift σ (exists_app_eq_of_sides (hσ₂.trans rfl) hσ₁)
    exact (twoCell_eq_twoCell_iff _ _ _ _ _ _).2 ⟨τ,
      (cancel_mono J.hom).1 ((Category.assoc _ _ _).trans hσ₂),
      (cancel_mono J.hom).1 ((Category.assoc _ _ _).trans (hσ₀.trans (Category.assoc _ _ _).symm)),
      (cancel_mono J.hom).1 ((Category.assoc _ _ _).trans hσ₁)⟩
  · intro m
    obtain ⟨a, a₀, a₁, rfl⟩ := exists_twoCell_eq m
    obtain ⟨b, rfl⟩ := hJ.exists_lift a (exists_app_eq_of_ends a₀ a₁)
    exact ⟨twoCell b ((cancel_mono J.hom).1 ((Category.assoc _ _ _).trans a₀))
      ((cancel_mono J.hom).1 ((Category.assoc _ _ _).trans a₁)), twoCell_whiskerRight _ _ _ _ _ _⟩

/-- The fibre over an end of an edge is a full inclusion in the part over the edge. -/
theorem isFullInclusion_of_fst {q : C ⟶ X} {x y z : X _⦋0⦌} {f : SSet.Edge x y}
    {j : fiber q z ⟶ overEdge q f} {t : (Δ[1] : SSet.{u}) _⦋0⦌}
    (h₁ : j ≫ pullback.fst _ _ = pullback.fst _ _) (h₂ : j ≫ pullback.snd _ _ = SSet.const t)
    (ht : (SSet.yonedaEquiv.symm f.edge).app _ t = z) : IsFullInclusion j where
  mono := ⟨fun a b h => pullback.hom_ext (by rw [← h₁, reassoc_of% h])
    (stdSimplex.isTerminalObj₀.hom_ext _ _)⟩
  exists_lift K g hg := by
    have hs : g ≫ pullback.snd _ _ = SSet.const t := isThin_stdSimplex 1 fun k => by
      obtain ⟨a, ha⟩ := hg k
      have e := ConcreteCategory.congr_hom (NatTrans.congr_app h₂ (op ⦋0⦌)) a
      refine (congrArg ((pullback.snd q (SSet.yonedaEquiv.symm f.edge)).app _) ha).symm.trans
        (e.trans ?_)
      rw [const_app_zero, const_app_zero]
    refine ⟨pullback.lift (g ≫ pullback.fst _ _) (stdSimplex.isTerminalObj₀.from K) ?_,
      pullback.hom_ext ?_ ?_⟩
    · rw [Category.assoc, pullback.condition, reassoc_of% hs, const_comp, comp_const, ht]
    · rw [Category.assoc, h₁, pullback.lift_fst]
    · rw [Category.assoc, h₂, comp_const, hs]

/-- The fibre over the start of an edge is a full inclusion. -/
theorem isFullInclusion_overEdgeSrc (q : C ⟶ X) {x y : X _⦋0⦌} (f : SSet.Edge x y) :
    IsFullInclusion (overEdgeSrc q f) :=
  isFullInclusion_of_fst (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _) (by
    change X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op f.edge = x
    rw [show SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = SimplexCategory.δ 1 by decide]
    exact f.src_eq)

/-- The fibre over the end of an edge is a full inclusion. -/
theorem isFullInclusion_overEdgeTgt (q : C ⟶ X) {x y : X _⦋0⦌} (f : SSet.Edge x y) :
    IsFullInclusion (overEdgeTgt q f) :=
  isFullInclusion_of_fst (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _) (by
    change X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op f.edge = y
    rw [show SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 = SimplexCategory.δ 0 by decide]
    exact f.tgt_eq)

end ComplementaryLemmas.CartesianCells
