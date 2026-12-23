/-
The edges of morphisms over an object and the triangles between them.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Localisation.SliceSimplices

/-!
# Edges of morphisms over an object

A morphism `a : N ⟶ N'` and a path from `f` to `a ≫ f'` give an edge from the vertex of `f` to
that of `f'` in the part over `M` of a full simplicial subset; four compatible paths give a
triangle of such edges.

* `prismSimplex_eq_overVertex`: the vertices of prisms.
* `lowerEdge`, `exists_compStruct_lowerEdge`: the edges and their triangles.
-/

universe w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

noncomputable section

namespace FactorizationHomology.Bridge

open OperadicNerve

variable {C : Type (w + 2)} [Category.{w + 1} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {U : C ⥤ Type (w + 1)} {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}
  (hinj : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), Function.Injective (U.map f))

/-- The projection of the prism on one vertex to its interval. -/
def edgeShape : Fin 1 × Fin 2 →o Fin 2 :=
  ⟨fun x => x.2, fun _ _ h => h.2⟩

theorem prismMap_edgeShape :
    (prismMap edgeShape : (Δ[0] ⊗ Δ[1] : SSet.{w}) ⟶ Δ[1]) = snd _ _ := by
  ext d x
  exact SSet.stdSimplex.objEquiv.injective
    (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ => rfl)))

/-- The vertex of the nerve of an object in the underlying ∞-category. -/
abbrev underPoint (N : C) : (underlying (proj U hC) : SSet.{w + 2}) _⦋0⦌ :=
  (ofNerveUnderlying hinj).app (op ⦋0⦌) (nerveEquiv.symm N)

theorem underPoint_eq {m : (underlying (proj U hC) : SSet.{w + 2}) _⦋0⦌} {M : C}
    (hm : m.1 = pt U hC M) : underPoint hinj M = m :=
  Subtype.ext hm.symm

/-- The edge of an identity is degenerate. -/
theorem ofNerveUnderlying_mk₁_id (N : C) :
    (ofNerveUnderlying (U := U) (hC := hC) hinj).app (op ⦋1⦌) (ComposableArrows.mk₁ (𝟙 N)) =
      (underlying (proj U hC) : SSet.{w + 2}).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
        (underPoint hinj N) :=
  (congrArg ((ofNerveUnderlying (U := U) (hC := hC) hinj).app (op ⦋1⦌))
    (show ComposableArrows.mk₁ (𝟙 N) =
      (nerve C).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (nerveEquiv.symm N) from
        ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)).trans
    (NatTrans.naturality_apply (ofNerveUnderlying (U := U) (hC := hC) hinj)
      (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (nerveEquiv.symm N))

theorem map_zero_mk₁ {N N' : C} (g : N ⟶ N') :
    (underlying (proj U hC) : SSet.{w + 2}).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op
      ((ofNerveUnderlying hinj).app (op ⦋1⦌) (ComposableArrows.mk₁ g)) = underPoint hinj N :=
  (map_op_congr _ (show SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = SimplexCategory.δ 1 from
    SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => by fin_cases i; rfl)))).trans
      (δ_one_ofNerveUnderlying_app_mk₁ hinj g)

theorem map_one_mk₁ {N N' : C} (g : N ⟶ N') :
    (underlying (proj U hC) : SSet.{w + 2}).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op
      ((ofNerveUnderlying hinj).app (op ⦋1⦌) (ComposableArrows.mk₁ g)) = underPoint hinj N' :=
  (map_op_congr _ (show SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 = SimplexCategory.δ 0 from
    SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => by fin_cases i; rfl)))).trans
      (δ_zero_ofNerveUnderlying_app_mk₁ hinj g)

/-- The ends of an edge of a simplex. -/
theorem map_const_of_edge {W : SSet.{w + 2}} {l : ℕ} (τ : W _⦋l⦌) {x y : Fin (l + 1)} (h : x ≤ y)
    {ε : W _⦋1⦌} (e : W.map (SimplexCategory.mkOfLe x y h).op τ = ε) :
    W.map (SimplexCategory.const ⦋0⦌ ⦋l⦌ x).op τ =
        W.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op ε ∧
      W.map (SimplexCategory.const ⦋0⦌ ⦋l⦌ y).op τ =
        W.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op ε := by
  subst e
  constructor <;>
  · rw [← Functor.map_comp_apply, ← op_comp]
    exact map_op_congr _
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => by fin_cases i; rfl)))

/-- The vertices of a triangle of morphisms. -/
theorem vertex_underTriangle {N₀ N₁ N₂ : C} (f : N₀ ⟶ N₁) (g : N₁ ⟶ N₂) {h : N₀ ⟶ N₂}
    (γ : Path h (f ≫ g)) :
    (underlying (proj U hC) : SSet.{w + 2}).map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op
        (underTriangle hinj f g γ) = underPoint hinj N₀ ∧
      (underlying (proj U hC) : SSet.{w + 2}).map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1).op
        (underTriangle hinj f g γ) = underPoint hinj N₁ ∧
      (underlying (proj U hC) : SSet.{w + 2}).map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2).op
        (underTriangle hinj f g γ) = underPoint hinj N₂ :=
  have h₀₁ := map_const_of_edge _ _ (edgeAt_underTriangle hinj f g γ).1
  have h₁₂ := map_const_of_edge _ _ (edgeAt_underTriangle hinj f g γ).2.1
  ⟨h₀₁.1.trans (map_zero_mk₁ hinj f), h₀₁.2.trans (map_one_mk₁ hinj f),
    h₁₂.2.trans (map_one_mk₁ hinj g)⟩

variable {Q : Set ((OperadicNerve U hC) _⦋0⦌)}
  {m : (underlying (proj U hC) : SSet.{w + 2}) _⦋0⦌} {M : C} (hm : m.1 = pt U hC M)

/-- The vertex over `M` of a morphism from an object of `Q`. -/
abbrev fullVertex {N : C} (g : N ⟶ M) (hN : pt U hC N ∈ Q) : fullOver Q m _⦋0⦌ :=
  overVertex hinj _ m hm g fun v => by
    obtain rfl : v = 𝟙 _ := Subsingleton.elim _ _
    rw [op_id, CategoryTheory.Functor.map_id]
    exact hN

/-- A prism on one vertex whose edge is that of a morphism is the vertex of the morphism. -/
theorem prismSimplex_eq_overVertex {l : ℕ} {f : Fin 1 × Fin 2 →o Fin (l + 1)}
    {τ : (underlying (proj U hC) : SSet.{w + 2}) _⦋l⦌} {htop : _} {hbot : _} {N : C} (g : N ⟶ M)
    (hN : pt U hC N ∈ Q)
    (h : (underlying (proj U hC) : SSet.{w + 2}).map (SimplexCategory.mkOfLe (f (0, 0)) (f (0, 1))
      (f.monotone ⟨le_rfl, Fin.zero_le 1⟩)).op τ =
        (ofNerveUnderlying hinj).app (op ⦋1⦌) (ComposableArrows.mk₁ g)) :
    prismSimplex (Q := Q) m f τ htop hbot = fullVertex hinj hm g hN := by
  have key : prismMap f ≫ SSet.yonedaEquiv.symm τ = snd _ _ ≫
      (SSet.yonedaEquiv.symm ((ofNerveUnderlying hinj).app (op ⦋1⦌) (ComposableArrows.mk₁ g)) :
        Δ[1] ⟶ _) := by
    rw [← prismMap_edgeShape, ← h, ← map_comp_yonedaEquiv_symm, ← Category.assoc, prismMap_comp]
    refine congrArg (fun F => prismMap F ≫ SSet.yonedaEquiv.symm τ) ?_
    refine OrderHom.ext _ _ (funext fun x => ?_)
    obtain ⟨i, ε⟩ := x
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    fin_cases ε <;> rfl
  exact Subtype.ext ((sliceSimplex_congr m _ (ι₁_prism htop) (hG' := key ▸ ι₁_prism htop) key).trans
    (coneVertex_eq_sliceSimplex m _ (δ_zero_ofNerveUnderlying_app_mk₁_eq hinj m hm g)
      (key ▸ ι₁_prism htop)).symm)

variable {N N' : C} (a : N ⟶ N') (f' : N' ⟶ M) {f : N ⟶ M} (γ : Path f (a ≫ f'))

include hm in
theorem lower_top :
    (underlying (proj U hC) : SSet.{w + 2}).map (endShape lowerShape 1).op
        (underTriangle hinj a f' γ) =
      (underlying (proj U hC) : SSet.{w + 2}).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op m := by
  rw [← underPoint_eq hinj hm, ← (vertex_underTriangle hinj a f' γ).2.2, ← Functor.map_comp_apply,
    ← op_comp]
  exact map_op_congr _
    (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => by fin_cases i <;> rfl)))

theorem lower_bot (hN : pt U hC N ∈ Q) (hN' : pt U hC N' ∈ Q) (i : Fin 2) :
    ((underlying (proj U hC) : SSet.{w + 2}).map
      (SimplexCategory.const ⦋0⦌ ⦋2⦌ (lowerShape (i, 0))).op (underTriangle hinj a f' γ)).1 ∈ Q := by
  fin_cases i
  · exact Set.mem_of_eq_of_mem (congrArg Subtype.val (vertex_underTriangle hinj a f' γ).1) hN
  · exact Set.mem_of_eq_of_mem (congrArg Subtype.val (vertex_underTriangle hinj a f' γ).2.1) hN'

variable (hN : pt U hC N ∈ Q) (hN' : pt U hC N' ∈ Q)

/-- The edge over `M` of a morphism and a path. -/
def lowerEdge : SSet.Edge (fullVertex hinj hm f hN) (fullVertex hinj hm f' hN') := by
  refine SSet.Edge.mk (prismSimplex m lowerShape (underTriangle hinj a f' γ)
    (lower_top hinj hm a f' γ) (lower_bot hinj a f' γ hN hN')) ?_ ?_
  · exact (map_prismSimplex (SimplexCategory.δ 1) lowerShape _
      (htop' := ι₁_top_face (lower_top hinj hm a f' γ) (SimplexCategory.δ 1))
      (hbot' := fun i => lower_bot hinj a f' γ hN hN' _)).trans
      (prismSimplex_eq_overVertex hinj hm f hN ((edgeAt_underTriangle hinj a f' γ).2.2))
  · exact (map_prismSimplex (SimplexCategory.δ 0) lowerShape _
      (htop' := ι₁_top_face (lower_top hinj hm a f' γ) (SimplexCategory.δ 0))
      (hbot' := fun i => lower_bot hinj a f' γ hN hN' _)).trans
      (prismSimplex_eq_overVertex hinj hm f' hN' ((edgeAt_underTriangle hinj a f' γ).2.1))

include hm in
theorem cone_top {s : (underlying (proj U hC) : SSet.{w + 2}) _⦋3⦌} {K : C} {b : N' ⟶ K}
    {g : K ⟶ M} {β : Path f' (b ≫ g)}
    (h₀ : (underlying (proj U hC) : SSet.{w + 2}).δ 0 s = underTriangle hinj b g β) :
    (underlying (proj U hC) : SSet.{w + 2}).map (endShape coneShape 1).op s =
      (underlying (proj U hC) : SSet.{w + 2}).map (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0).op m := by
  rw [← underPoint_eq hinj hm, ← (vertex_underTriangle hinj b g β).2.2, ← h₀]
  change _ = (underlying (proj U hC) : SSet.{w + 2}).map _
    ((underlying (proj U hC) : SSet.{w + 2}).map _
      ((underlying (proj U hC) : SSet.{w + 2}).map (SimplexCategory.δ 0).op s))
  rw [← Functor.map_comp_apply, ← op_comp, ← Functor.map_comp_apply, ← op_comp]
  exact map_op_congr _
    (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => by fin_cases i <;> rfl)))

/-- Four compatible paths give a triangle over `M` above the triangle of the first three
morphisms. -/
theorem exists_compStruct_lowerEdge {K : C} (hK : pt U hC K ∈ Q) (b : N' ⟶ K) {c : N ⟶ K}
    (g : K ⟶ M) (α : Path c (a ≫ b)) (β : Path f' (b ≫ g)) (δ : Path f (c ≫ g))
    (hh : (γ.trans (β.map (f := fun q => a ≫ q)
        ((hC N N' M).comp (continuous_const.prodMk continuous_id)))).Homotopic
      ((δ.trans (α.map (f := fun q => q ≫ g)
        ((hC N K M).comp (continuous_id.prodMk continuous_const)))).cast rfl
          (Category.assoc a b g).symm)) :
    ∃ t : SSet.Edge.CompStruct (lowerEdge hinj hm a f' γ hN hN')
        (lowerEdge hinj hm b g β hN' hK) (lowerEdge hinj hm c g δ hN hK),
      ∃ (s : (underlying (proj U hC) : SSet.{w + 2}) _⦋3⦌) (htop : _) (hbot : _),
        (underlying (proj U hC) : SSet.{w + 2}).δ 3 s = underTriangle hinj a b α ∧
          t.simplex = prismSimplex m coneShape s htop hbot := by
  obtain ⟨s, h₃, h₀, h₂, h₁⟩ := exists_underTetrahedron hinj α β γ δ hh
  have hbot : ∀ i, ((underlying (proj U hC) : SSet.{w + 2}).map
      (SimplexCategory.const ⦋0⦌ ⦋3⦌ (coneShape (i, 0))).op s).1 ∈ Q := fun i => by
    have e : (underlying (proj U hC) : SSet.{w + 2}).map
        (SimplexCategory.const ⦋0⦌ ⦋3⦌ (coneShape (i, 0))).op s =
        (underlying (proj U hC) : SSet.{w + 2}).map (SimplexCategory.const ⦋0⦌ ⦋2⦌ i).op
          (underTriangle hinj a b α) := by
      rw [← h₃]
      change _ = (underlying (proj U hC) : SSet.{w + 2}).map _
        ((underlying (proj U hC) : SSet.{w + 2}).map _ s)
      rw [← Functor.map_comp_apply, ← op_comp]
      refine map_op_congr _ (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j => ?_)))
      fin_cases i <;> rfl
    refine Set.mem_of_eq_of_mem (congrArg Subtype.val e) ?_
    fin_cases i
    · exact Set.mem_of_eq_of_mem (congrArg Subtype.val (vertex_underTriangle hinj a b α).1) hN
    · exact Set.mem_of_eq_of_mem (congrArg Subtype.val (vertex_underTriangle hinj a b α).2.1) hN'
    · exact Set.mem_of_eq_of_mem (congrArg Subtype.val (vertex_underTriangle hinj a b α).2.2) hK
  refine ⟨SSet.Edge.CompStruct.mk (prismSimplex m coneShape s (cone_top hinj hm f' h₀) hbot)
    ?_ ?_ ?_, s, cone_top hinj hm f' h₀, hbot, h₃, rfl⟩
  · exact δ_prismSimplex_eq coneShape s 2 lowerShape (SimplexCategory.δ 2) (by decide) h₂
      (htop' := lower_top hinj hm a f' γ) (hbot' := lower_bot hinj a f' γ hN hN')
  · exact δ_prismSimplex_eq coneShape s 0 lowerShape (SimplexCategory.δ 0) (by decide) h₀
      (htop' := lower_top hinj hm b g β) (hbot' := lower_bot hinj b g β hN' hK)
  · exact δ_prismSimplex_eq coneShape s 1 lowerShape (SimplexCategory.δ 1) (by decide) h₁
      (htop' := lower_top hinj hm c g δ) (hbot' := lower_bot hinj c g δ hN hK)

end FactorizationHomology.Bridge

end
