import Canon.AlgebraicTopology.Quasicategory.LimitOfDiagram
import Canon.Lemmas.CobordismProgram.Models.DiscreteCones
import Canon.Lemmas.InfinityCat.LocalizationEquivalence
import Canon.Lemmas.Quasicategory.ArrowEval
import Canon.Lemmas.SSet.HomSpaceEdge
import Canon.Lemmas.SSet.HomSpaceEdgeHomotopy
import Canon.Lemmas.SSet.HomotopyEdge

/-!
# Products in a quasicategory are products in its homotopy category

In a quasicategory the legs of a limit cone over a discrete diagram exhibit the apex as a product
in the homotopy category.

## Main results

* `CobordismGeneral.Localisation.exists_edge_coneSpace`: triangles on the legs give an edge of
  cones.
* `CobordismGeneral.Localisation.bijective_comp_legs`: a limit cone over a discrete diagram gives
  a product in the homotopy category.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite SSet

noncomputable section

namespace CobordismGeneral.Localisation

variable {X K T : SSet.{u}} {ι : Type u} {x : ι → X _⦋0⦌}

/-- The standard edge of the interval. -/
def intervalEdge : Edge (X := (Δ[1] : SSet.{u})) (stdSimplex.obj₀Equiv.symm 0)
    (stdSimplex.obj₀Equiv.symm 1) :=
  Edge.mk (yonedaEquiv (𝟙 _))
    (DFunLike.ext _ _ fun a => by fin_cases a; rfl)
    (DFunLike.ext _ _ fun a => by fin_cases a; rfl)

/-- An edge of cones over a discrete diagram is a triangle on each leg. -/
theorem comp_eq_of_edge_coneSpace [Quasicategory X] {v w : (coneSpace (discreteDiagram x)) _⦋0⦌}
    (E : Edge v w) (i : ι) {a b : X _⦋0⦌} (g : Edge b a) (p : Edge a (x i)) (e : Edge b (x i))
    (hg : ((pullback.snd _ _ : coneSpace (discreteDiagram x) ⟶ X)).app _ E.edge = g.edge)
    (hv : coneLeg (yonedaEquiv.symm v) (point i) = fst _ _ ≫ yonedaEquiv.symm e.edge)
    (hw : coneLeg (yonedaEquiv.symm w) (point i) = fst _ _ ≫ yonedaEquiv.symm p.edge) :
    Truncated.HomotopyCategory.homMk g.toTruncated ≫
        Truncated.HomotopyCategory.homMk p.toTruncated =
      Truncated.HomotopyCategory.homMk e.toTruncated := by
  let H : Δ[1] ⊗ Δ[1] ⟶ X := coneLeg (yonedaEquiv.symm E.edge) (point i)
  have hH : ∀ (f : Δ[1] ⟶ Δ[1] ⊗ (Δ[1] : SSet.{u})), H.app _ (yonedaEquiv f) =
      yonedaEquiv (f ≫ H) := fun f => (yonedaEquiv_comp f H).symm
  have e₀ : H.app _ (yonedaEquiv (lift (𝟙 (Δ[1] : SSet.{u}))
      (SSet.const (stdSimplex.obj₀Equiv.symm 0)))) = e.edge := by
    rw [hH]
    have hc : lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) =
        lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _) ≫ Δ[1] ◁ stdSimplex.δ 1 := by
      rw [stdSimplex.δ_one_eq_const]
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp
    rw [hc, Category.assoc, ← coneLeg_comp, stdSimplex.δ_comp_yonedaEquiv_symm, E.src_eq, hv,
      ← Category.assoc, lift_fst, Category.id_comp, Equiv.apply_symm_apply]
  have e₁ : H.app _ (yonedaEquiv (lift (𝟙 (Δ[1] : SSet.{u}))
      (SSet.const (stdSimplex.obj₀Equiv.symm 1)))) = p.edge := by
    rw [hH]
    have hc : lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) =
        lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _) ≫ Δ[1] ◁ stdSimplex.δ 0 := by
      rw [stdSimplex.δ_zero_eq_const]
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp
    rw [hc, Category.assoc, ← coneLeg_comp, stdSimplex.δ_comp_yonedaEquiv_symm, E.tgt_eq, hw,
      ← Category.assoc, lift_fst, Category.id_comp, Equiv.apply_symm_apply]
  have s₀ : H.app _ (yonedaEquiv (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0))
      (𝟙 (Δ[1] : SSet.{u})))) = g.edge := by
    rw [hH, coneLeg_zero, yonedaEquiv_comp, Equiv.apply_symm_apply, hg]
  have s₁ : H.app _ (yonedaEquiv (lift (SSet.const (stdSimplex.obj₀Equiv.symm 1))
      (𝟙 (Δ[1] : SSet.{u})))) = (Edge.id (x i)).edge := by
    rw [hH, coneLeg_one, yonedaEquiv_const_one, discreteDiagram_app_point, Edge.id_edge]
  have hd : ∀ j : Fin 2, yonedaEquiv
      (SSet.const (stdSimplex.obj₀Equiv.symm j) : Δ[1] ⟶ (Δ[1] : SSet.{u})) =
        (Edge.id (stdSimplex.obj₀Equiv.symm j)).edge := fun j => by
    rw [yonedaEquiv_const_one, Edge.id_edge]
  have hi := InfinityCat.LocalizationExistence.homMk_square H intervalEdge intervalEdge
  refine Eq.trans ?_ (Eq.trans (InfinityCat.LocalizationExistence.comp_eq_of_edge_eq
    (p := g) (q := p) (r := e) (s := Edge.id (x i)) ?_ ?_ ?_ ?_ hi.symm) ?_)
  · rfl
  · exact s₀.symm.trans (congrArg (H.app _) (Prod.ext (hd 0) rfl))
  · exact e₁.symm.trans (congrArg (H.app _) (Prod.ext rfl (hd 1)))
  · exact e₀.symm.trans (congrArg (H.app _) (Prod.ext rfl (hd 0)))
  · exact s₁.symm.trans (congrArg (H.app _) (Prod.ext (hd 1) rfl))
  · exact (congrArg (_ ≫ ·) (Truncated.HomotopyCategory.homMk_id
      (V := (truncation 2).obj X) (x i))).trans (Category.comp_id _)

/-- Triangles on the legs give an edge of cones. -/
theorem exists_edge_coneSpace {v w : (coneSpace (discreteDiagram x)) _⦋0⦌} {a b : X _⦋0⦌}
    (hv : coneApex v = b) (hw : coneApex w = a) (g : Edge b a) (p : ∀ i, Edge a (x i))
    (e : ∀ i, Edge b (x i)) (τ : ∀ i, Edge.CompStruct g (p i) (e i))
    (lv : ∀ i, coneLeg (yonedaEquiv.symm v) (point i) = fst _ _ ≫ yonedaEquiv.symm (e i).edge)
    (lw : ∀ i, coneLeg (yonedaEquiv.symm w) (point i) = fst _ _ ≫ yonedaEquiv.symm (p i).edge) :
    ∃ E : Edge v w, (pullback.snd _ _ : coneSpace (discreteDiagram x) ⟶ X).app _ E.edge =
      g.edge := by
  have hf : ∀ (f : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1]) (s : Fin 3),
      f ≫ foldSquare = stdSimplex.δ s → ∀ i,
      f ≫ foldSquare ≫ yonedaEquiv.symm (τ i).simplex =
        yonedaEquiv.symm (X.δ s (τ i).simplex) := fun f s h i => by
    rw [← Category.assoc, h, stdSimplex.δ_comp_yonedaEquiv_symm]
  have hext : ∀ (f : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1]) (s : Fin 3),
      (∀ j, stdSimplex.asOrderHom ((f ≫ foldSquare).app (op ⦋1⦌) (yonedaEquiv (𝟙 _))) j =
        s.succAbove j) → f ≫ foldSquare = stdSimplex.δ s := fun f s h => by
    apply yonedaEquiv.injective
    exact DFunLike.ext _ _ h
  have k₀ : ∀ i, lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[1] : SSet.{u})) ≫
      foldSquare ≫ yonedaEquiv.symm (τ i).simplex = yonedaEquiv.symm g.edge := fun i => by
    rw [hf _ 2 (hext _ 2 fun j => by fin_cases j <;> rfl) i, (τ i).d₂]
  have k₁ : ∀ i, lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u})) ≫
      foldSquare ≫ yonedaEquiv.symm (τ i).simplex = SSet.const (x i) := fun i => by
    have h : lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u})) ≫ foldSquare =
        SSet.const (stdSimplex.obj₀Equiv.symm 2) := by
      apply SSet.yonedaEquiv.injective
      refine DFunLike.ext _ _ fun j => ?_
      fin_cases j <;> rfl
    rw [← Category.assoc, h, SSet.const_comp]
    refine congrArg SSet.const ?_
    refine Eq.trans ?_ (p i).tgt_eq
    rw [← (τ i).d₀]
    refine Eq.trans ?_ (congrArg (fun t => X.δ 0 (X.δ 0 t))
      (yonedaEquiv_symm_app_id (τ i).simplex))
    rw [← SSet.δ_naturality_apply, ← SSet.δ_naturality_apply]
    refine congrArg ((yonedaEquiv.symm (τ i).simplex).app (op ⦋0⦌)) ?_
    refine DFunLike.ext _ _ fun j => ?_
    fin_cases j
    rfl
  obtain ⟨φ, hφ, hl⟩ := exists_lift_coneSpace_discrete (T := Δ[1]) (x := x)
    (yonedaEquiv.symm g.edge) (fun i => foldSquare ≫ yonedaEquiv.symm (τ i).simplex) k₀ k₁
  have hs : ∀ (j : Fin 2) (u : (coneSpace (discreteDiagram x)) _⦋0⦌) (c : X _⦋0⦌)
      (q : ∀ i, Edge c (x i)) (s : Fin 3), coneApex u = c → X.δ j g.edge = c →
      (∀ i, coneLeg (yonedaEquiv.symm u) (point i) = fst _ _ ≫ yonedaEquiv.symm (q i).edge) →
      (∀ i, X.δ s (τ i).simplex = (q i).edge) →
      lift (𝟙 (Δ[1] : SSet.{u})) (stdSimplex.isTerminalObj₀.from _) ≫ Δ[1] ◁ stdSimplex.δ j ≫
        foldSquare = stdSimplex.δ s →
      (coneSpace (discreteDiagram x)).δ j (yonedaEquiv φ) = u := by
    intro j u c q s hu hc lu hq hsq
    refine yonedaEquiv.symm.injective ?_
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply]
    refine coneSpace_discrete_hom_ext ?_ fun i => ?_
    · rw [Category.assoc, hφ, stdSimplex.δ_comp_yonedaEquiv_symm, hc, ← hu, coneApex]
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    · rw [coneLeg_comp, hl, lu, ← hq, ← hf (lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _) ≫
        Δ[1] ◁ stdSimplex.δ j) s (by rw [Category.assoc]; exact hsq) i]
      simp only [← Category.assoc]
      congr 2
      rw [fst_comp_lift_id_from, Category.id_comp]
  refine ⟨Edge.mk (yonedaEquiv φ) (hs 1 v b e 1 hv g.src_eq lv (fun i => (τ i).d₁) ?_)
    (hs 0 w a p 0 hw g.tgt_eq lw (fun i => (τ i).d₀) ?_), ?_⟩
  · rw [← Category.assoc]
    exact hext _ 1 fun j => by fin_cases j <;> rfl
  · rw [← Category.assoc]
    exact hext _ 0 fun j => by fin_cases j <;> rfl
  · change (pullback.snd _ _ : coneSpace (discreteDiagram x) ⟶ X).app _ (yonedaEquiv φ) = g.edge
    rw [← SSet.yonedaEquiv_comp, hφ, Equiv.apply_symm_apply]

/-- Any two edges into a terminal vertex with one source have one class. -/
theorem homMk_eq_of_isHomTerminal {Q : SSet.{u}} {v w : Q _⦋0⦌} (hw : IsHomTerminal Q w)
    (E E' : Edge v w) :
    Truncated.HomotopyCategory.homMk E.toTruncated =
      Truncated.HomotopyCategory.homMk E'.toTruncated := by
  obtain ⟨D, ⟨s₁⟩, ⟨s₂⟩⟩ := exists_compStruct_of_trivialFibrations_toUnit_homSpace (hw v) E E'
  have h₁ := Truncated.HomotopyCategory.homMk_comp_homMk s₁.toTruncated
  have h₂ := Truncated.HomotopyCategory.homMk_comp_homMk s₂.toTruncated
  have hi : ∀ z : Q _⦋0⦌, Truncated.HomotopyCategory.homMk (Edge.id z).toTruncated = 𝟙 _ :=
    fun z => Truncated.HomotopyCategory.homMk_id (V := (truncation 2).obj Q) z
  rw [hi, Category.id_comp] at h₁
  rw [hi, Category.comp_id] at h₂
  exact h₂.trans h₁.symm

/-- **Products in a quasicategory are products in its homotopy category**: composition with the
legs of a limit cone over a discrete diagram is a bijection. -/
theorem bijective_comp_legs [Quasicategory X] (c : ConeOver (discreteDiagram x))
    (hc : IsLimitOfDiagram _ c) {a : X _⦋0⦌} (ha : coneApex c = a) (p : ∀ i, Edge a (x i))
    (hp : ∀ i, edgeOfArrowVertex
      ((evalAt ((ihom Δ[1]).obj X) (point i)).app _ (coneLegs c)) = (p i).edge)
    (b : X _⦋0⦌) :
    Function.Bijective fun (g : Truncated.HomotopyCategory.mk (V := (truncation 2).obj X) b ⟶
      Truncated.HomotopyCategory.mk a) => fun i =>
        g ≫ Truncated.HomotopyCategory.homMk (p i).toTruncated := by
  have lc : ∀ i, coneLeg (yonedaEquiv.symm c) (point i) =
      fst _ _ ≫ yonedaEquiv.symm (p i).edge := fun i => by
    have hL : yonedaEquiv.symm ((evalAt ((ihom Δ[1]).obj X) (point i)).app _ (coneLegs c)) =
        yonedaEquiv.symm c ≫ pullback.fst _ _ ≫ evalAt ((ihom Δ[1]).obj X) (point i) := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, yonedaEquiv_comp, Equiv.apply_symm_apply]
      rfl
    rw [← hp, edgeOfArrowVertex, Equiv.symm_apply_apply, hL, ← Category.assoc,
      fst_comp_lift_id_from, Category.id_comp, coneLeg]
  refine ⟨fun g g' hgg' => ?_, fun m => ?_⟩
  · obtain ⟨g, rfl⟩ := InfinityCat.TwoCells.exists_homMk_eq g
    obtain ⟨g', rfl⟩ := InfinityCat.TwoCells.exists_homMk_eq g'
    choose e he using fun i => InfinityCat.TwoCells.exists_homMk_eq
      (Truncated.HomotopyCategory.homMk g.toTruncated ≫
        Truncated.HomotopyCategory.homMk (p i).toTruncated)
    obtain ⟨v, hv, lv⟩ := exists_cone b e
    have hE : ∀ f : Edge b a, (∀ i, Truncated.HomotopyCategory.homMk f.toTruncated ≫
        Truncated.HomotopyCategory.homMk (p i).toTruncated =
          Truncated.HomotopyCategory.homMk (e i).toTruncated) → ∃ E : Edge v c,
        (pullback.snd _ _ : coneSpace (discreteDiagram x) ⟶ X).app _ E.edge = f.edge :=
      fun f hf => exists_edge_coneSpace hv ha f p e
        (fun i => ((InfinityCat.TwoCells.nonempty_compStruct_iff f (p i) (e i)).2 (hf i)).some)
        lv lc
    obtain ⟨E, hgE⟩ := hE g fun i => (he i).symm
    obtain ⟨E', hgE'⟩ := hE g' fun i => (congrFun hgg' i).symm.trans (he i).symm
    let P : coneSpace (discreteDiagram x) ⟶ X := pullback.snd _ _
    have hm : Truncated.HomotopyCategory.homMk (E.map P).toTruncated =
        Truncated.HomotopyCategory.homMk (E'.map P).toTruncated :=
      congrArg (Truncated.mapHomotopyCategory ((truncation 2).map P)).map
        (homMk_eq_of_isHomTerminal hc E E')
    subst hv ha
    obtain rfl : g = E.map P := Edge.ext hgE.symm
    obtain rfl : g' = E'.map P := Edge.ext hgE'.symm
    exact hm
  · choose e he using fun i => InfinityCat.TwoCells.exists_homMk_eq (m i)
    obtain ⟨v, hv, lv⟩ := exists_cone b e
    obtain ⟨k⟩ := nonempty_hom_of_trivialFibrations_toUnit (hc v)
    let P : coneSpace (discreteDiagram x) ⟶ X := pullback.snd _ _
    let E : Edge v c := homSpaceEdge (yonedaEquiv k)
    let g : Edge b a := (E.map P).ofEq hv ha
    exact ⟨Truncated.HomotopyCategory.homMk g.toTruncated, funext fun i =>
      (comp_eq_of_edge_coneSpace E i g (p i) (e i) rfl (lv i) (lc i)).trans (he i)⟩

end CobordismGeneral.Localisation

end
