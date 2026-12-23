import Canon.Lemmas.DerivedGeometry.Cotangent.Formal.PairIndex
import Canon.Lemmas.DerivedGeometry.Cotangent.Formal.PrismOuter
import Canon.Lemmas.DerivedGeometry.Cotangent.Formal.Sweep

/-!
# Deforming families to rigid ones

A family under the triangle of a map that is rigid over a simplicial subset with all the vertices
agrees there with a rigid family on the whole.  The sweep of the tetrahedron and the side moves
the algebra of the pair; restriction of pairs to algebras and of diagrams to the outer part of the
prism are inner fibrations, along which the rest follows.

## Main results

* `DerivedGeometry.Cotangent.exists_rigid_diagram_extension`,
  `DerivedGeometry.Cotangent.exists_rigid_extension`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite

noncomputable section

namespace DerivedGeometry.Cotangent

open Prism InfinityCat

attribute [local instance] SSet.quasicategory_infinityCategoryOfSpaces

variable {k : Type u} [CommRing k] {f : (animatedAlgebraMaps k) _⦋0⦌} {T C : SSet.{u + 1}}

/-- A tetrahedron, a triangle and a family of pairs that agree form a diagram on the outer part of
the prism. -/
theorem exists_outerFamily (τ : (Δ[3] : SSet.{u + 1}) ⟶ (ihom C).obj (algebraPresheaves k))
    (ρ : (Δ[2] : SSet.{u + 1}) ⟶ (ihom C).obj (algebraPresheaves k)) (M : C ⟶ animatedModules k)
    (hτρ : SSet.stdSimplex.δ 1 ≫ ρ = SSet.stdSimplex.δ 1 ≫ SSet.stdSimplex.δ 1 ≫ τ)
    (hρ : SSet.stdSimplex.δ 0 ≫ ρ = SSet.const (τ.app _ (SSet.stdSimplex.obj₀Equiv.symm 3)))
    (hM : τ.app _ (SSet.stdSimplex.obj₀Equiv.symm 3) =
      SSet.diagramVertex (M ≫ animatedModules.toAlgebra k ≫ animatedAlgebras.ι k)) :
    ∃ W : (outer : SSet.{u + 1}) ⟶ (ihom C).obj (algebraPresheaves k),
      topOuter ≫ W = τ ∧ sideOuter ≫ W = ρ ∧ rowOuter ≫ W = flipHom (M ≫ squareZeroTriangle k) :=
  exists_outer_desc τ ρ _ hτρ (hρ.trans ((congrArg SSet.const hM).trans
    (δ_one_flipHom_triangle M).symm)) (hM.trans (flipHom_triangle_app_two M).symm)

/-- The last edge of the tetrahedron is sent to the last vertex of the top row. -/
theorem δ_zero_δ_zero_σ_two : SSet.stdSimplex.δ (0 : Fin 3) ≫ SSet.stdSimplex.δ (0 : Fin 4) ≫
    SSet.stdSimplex.σ (2 : Fin 3) =
      (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 2) : (Δ[1] : SSet.{u + 1}) ⟶ Δ[2]) := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun y => ?_)
  refine SSet.stdSimplex.ext _ _ fun i => ?_
  have key : ∀ a : Fin 2, Fin.predAbove (2 : Fin 3) (Fin.succAbove 0 (Fin.succAbove 0 a)) = 2 := by
    decide
  exact key _

variable {S : T.Subcomplex}

/-- **Rigid extension of diagrams.**  A pair and a diagram on the prism that is rigid on a
simplicial subset with all the vertices agree there with a pair and a rigid diagram with the same
top row. -/
theorem exists_rigid_diagram_extension (m : T ⟶ animatedModules k)
    (D : prism ⟶ (ihom T).obj (algebraPresheaves k))
    (top : (Δ[2] : SSet.{u + 1}) ⟶ (ihom T).obj (algebraPresheaves k))
    (hrow₀ : row 0 ≫ D = top) (hrow₁ : row 1 ≫ D = flipHom (m ≫ squareZeroTriangle k))
    (htop : ∃ z, SSet.stdSimplex.δ (0 : Fin 3) ≫ top = SSet.const z)
    (hT : ∀ v : T _⦋0⦌, v ∈ S.obj (op ⦋0⦌))
    (hStop : topSimplex ≫ D ≫ (pre S.ι).app _ = (SSet.stdSimplex.σ 2 ≫ top) ≫ (pre S.ι).app _)
    (hSside : Prism.side ≫ D ≫ (pre S.ι).app _ = top ≫ (pre S.ι).app _) :
    ∃ (m' : T ⟶ animatedModules k) (D' : prism ⟶ (ihom T).obj (algebraPresheaves k)),
      row 1 ≫ D' = flipHom (m' ≫ squareZeroTriangle k) ∧
        topSimplex ≫ D' = SSet.stdSimplex.σ 2 ≫ top ∧ Prism.side ≫ D' = top ∧
        S.ι ≫ m' = S.ι ≫ m ∧ D' ≫ (pre S.ι).app _ = D ≫ (pre S.ι).app _ := by
  -- the comparison is invertible, being degenerate at the vertices
  have hβ : ((ihom T).obj (algebraPresheaves k)).IsInvertibleEdge
      (SSet.yonedaEquiv (comparisonEdge ≫ D)) := by
    refine isInvertibleEdge_of_components (SSet.Edge.mk' _) fun v => ?_
    obtain ⟨v, rfl⟩ : ∃ v', S.ι.app _ v' = v := ⟨⟨v, hT v⟩, rfl⟩
    rw [← SSet.pre_app_comp_evalAt, NatTrans.comp_app_apply]
    refine LocalizationExistence.isInvertibleEdge_app (SSet.evalAt _ _) ?_
    rw [SSet.Edge.mk'_edge, ← SSet.yonedaEquiv_comp, Category.assoc]
    simp only [comparisonEdge, Category.assoc, hStop, reassoc_of% δ_zero_δ_zero_σ_two,
      SSet.const_comp, SSet.yonedaEquiv_const_one]
    exact ⟨(SSet.Edge.InvStruct.invStructId _).ofEq (SSet.Edge.id_edge _)⟩
  obtain ⟨τ, ρ, ⟨hτ₀, hρ₀⟩, ⟨hτ₁, hρ₁⟩, ⟨hτS, hρS⟩, -, hτρ, hρ, -⟩ :=
    exists_sweep_of_diagram (S := S) D top hrow₀
      ⟨SSet.diagramVertex (m ≫ animatedModules.toAlgebra k ≫ animatedAlgebras.ι k), by
        rw [reassoc_of% δ_zero_side, hrow₁, δ_one_flipHom_triangle]⟩ htop hStop hSside hβ
  -- the algebras along the sweep
  let x := SSet.homOfVertex (τ.app _ (SSet.stdSimplex.obj₀Equiv.symm 3))
  let xE := m ≫ animatedModules.toAlgebra k ≫ animatedAlgebras.ι k
  let b := SSet.homOfVertex (top.app _ (SSet.stdSimplex.obj₀Equiv.symm 2))
  have hx₀ : HomInitial.endMap 0 T ≫ x = xE := by
    rw [← SSet.homOfVertex_pre_app_vertex, ← NatTrans.comp_app_apply, hτ₀,
      show ((topSimplex ≫ D).app _ (SSet.stdSimplex.obj₀Equiv.symm 3)) =
        (row 1 ≫ D).app _ (SSet.stdSimplex.obj₀Equiv.symm 2) from
        congrArg (D.app _) (Prod.ext (SSet.stdSimplex.ext _ _ fun _ => rfl)
          (SSet.stdSimplex.ext _ _ fun _ => rfl)),
      hrow₁, flipHom_triangle_app_two, SSet.homOfVertex_diagramVertex_eq]
  have hxS : (Δ[1] ◁ S.ι) ≫ x = snd _ _ ≫ S.ι ≫ b := by
    rw [← SSet.homOfVertex_pre_app_vertex, ← NatTrans.comp_app_apply, hτS,
      NatTrans.comp_app_apply, SSet.homOfVertex_pre_app_vertex, Category.assoc]
    rfl
  have hxES : S.ι ≫ xE = S.ι ≫ b := by
    rw [← hx₀, ← Category.assoc]
    change (HomInitial.endMap 0 (S : SSet.{u + 1}) ≫ Δ[1] ◁ S.ι) ≫ x = _
    rw [Category.assoc, hxS, lift_snd_assoc, Category.id_comp]
  -- the pairs along the sweep
  let zero := opIndexMap (PolynomialModuleCat.zeroModule k)
  have : Mono zero := mono_opIndexMap_zeroModule k
  let p := (pre zero).app SSet.infinityCategoryOfSpaces.{u}
  have hp : ∀ {Z : SSet.{u + 1}} (g : Z ⟶ animatedModules k),
      g ≫ animatedModules.ι k ≫ p = g ≫ animatedModules.toAlgebra k ≫ animatedAlgebras.ι k :=
    fun g => congrArg (g ≫ ·) (SSet.Subcomplex.lift_ι _ _).symm
  let w := m ≫ animatedModules.ι k
  let g := snd Δ[1] (S : SSet.{u + 1}) ≫ S.ι ≫ w
  obtain ⟨l, hl, hl₀, hlp⟩ := exists_lift_homotopy_zero (p := p) S hT g w x
    (by rw [lift_snd_assoc, Category.id_comp])
    (by
      have hxES' := hxES
      simp only [xE] at hxES'
      simp only [g, w, Category.assoc, hp, hxES']
      exact hxS.symm)
    (by
      simp only [w, Category.assoc, hp]
      exact hx₀.symm)
    (fun n c _ _ => by
      rw [lift_snd_assoc]
      refine (congrArg (fun φ => IsCoCartesianEdge _ (SSet.yonedaEquiv φ))
        (SSet.const_comp _ _)).mpr ?_
      rw [SSet.yonedaEquiv_const_one]
      exact isCoCartesianEdge_σ inferInstance _)
  have hlM : SSet.Subcomplex.range l ≤ InfinityCat.fullSubcomplex _
      {F | IsProductPreservingModule k (SSet.homOfVertex F)} :=
    range_le_fullSubcomplex l fun c => by
      have h : l.app _ c = g.app _ (c.1, ⟨c.2, hT c.2⟩) :=
        congrArg (fun φ : Δ[1] ⊗ (S : SSet.{u + 1}) ⟶ _ => φ.app _ (c.1, ⟨c.2, hT c.2⟩)) hl
      rw [h]
      exact (vertex_mem_fullSubcomplex_iff _).1 (m.app _ c.2).2
  let M : Δ[1] ⊗ T ⟶ animatedModules k := SSet.Subcomplex.lift l hlM
  have hMι : M ≫ animatedModules.ι k = l := SSet.Subcomplex.lift_ι _ _
  have hM₀ : HomInitial.endMap 0 T ≫ M = m := by
    rw [← cancel_mono (InfinityCat.fullSubcomplex _ _).ι]
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hMι).trans hl₀)
  have hMS : Δ[1] ◁ S.ι ≫ M = snd _ _ ≫ S.ι ≫ m := by
    rw [← cancel_mono (InfinityCat.fullSubcomplex _ _).ι]
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hMι).trans (hl.trans rfl))
  obtain ⟨W, hW₃, hW₂, hW₁⟩ := exists_outerFamily τ ρ M hτρ hρ (by
    rw [← hp, ← Category.assoc, hMι, hlp]
    exact (SSet.diagramVertex_homOfVertex_eq _).symm)
  -- the diagram along the sweep
  let r := (pre outer.ι).app (algebraPresheaves k)
  let w' := flipHom D
  let g' := snd Δ[1] (S : SSet.{u + 1}) ≫ S.ι ≫ w'
  obtain ⟨G, hG, hG₀, hGr⟩ := exists_lift_homotopy_zero (p := r) S hT g' w' (flipHom W)
    (by rw [lift_snd_assoc, Category.id_comp])
    (by
      refine flipHom_injective ?_
      simp only [g', r, w']
      rw [flipHom_comp_pre, comp_flipHom, comp_flipHom, flipHom_flipHom, comp_flipHom,
        flipHom_flipHom]
      refine outer_hom_ext ?_ ?_ ?_
      · simp only [Category.assoc, reassoc_of% topOuter_ι, reassoc_of% hStop,
          reassoc_of% hW₃, hτS, pre_map, NatTrans.comp_app]
      · simp only [Category.assoc, reassoc_of% sideOuter_ι, reassoc_of% hSside,
          reassoc_of% hW₂, hρS, pre_map, NatTrans.comp_app]
      · simp only [Category.assoc, reassoc_of% rowOuter_ι, reassoc_of% hrow₁, reassoc_of% hW₁]
        rw [← Category.assoc, ← comp_flipHom, ← comp_flipHom, ← comp_flipHom, reassoc_of% hMS])
    (by
      refine flipHom_injective ?_
      simp only [r, w']
      rw [flipHom_comp_pre, flipHom_flipHom, comp_flipHom, flipHom_flipHom]
      refine outer_hom_ext ?_ ?_ ?_
      · rw [reassoc_of% topOuter_ι, reassoc_of% hW₃, hτ₀]
      · rw [reassoc_of% sideOuter_ι, reassoc_of% hW₂, hρ₀]
      · rw [reassoc_of% rowOuter_ι, hrow₁, reassoc_of% hW₁, ← comp_flipHom,
          reassoc_of% hM₀])
    (fun n c _ _ => by
      rw [lift_snd_assoc]
      refine (congrArg (fun φ => IsCoCartesianEdge _ (SSet.yonedaEquiv φ))
        (SSet.const_comp _ _)).mpr ?_
      rw [SSet.yonedaEquiv_const_one]
      exact isCoCartesianEdge_σ inferInstance _)
  -- the end
  have hend : outer.ι ≫ flipHom (HomInitial.endMap 1 T ≫ G) =
      W ≫ (pre (HomInitial.endMap 1 T)).app _ := by
    refine flipHom_injective ?_
    rw [← flipHom_comp_pre, flipHom_flipHom, Category.assoc, hGr]
    refine flipHom_injective ?_
    rw [comp_flipHom, flipHom_flipHom, flipHom_flipHom]
  refine ⟨HomInitial.endMap 1 T ≫ M, flipHom (HomInitial.endMap 1 T ≫ G), ?_, ?_, ?_, ?_, ?_⟩
  · rw [← rowOuter_ι, Category.assoc, hend, reassoc_of% hW₁, ← comp_flipHom]
    simp only [Category.assoc]
  · rw [← topOuter_ι, Category.assoc, hend, reassoc_of% hW₃, hτ₁]
  · rw [← sideOuter_ι, Category.assoc, hend, reassoc_of% hW₂, hρ₁]
  · rw [show S.ι ≫ HomInitial.endMap 1 T ≫ M =
      HomInitial.endMap 1 (S : SSet.{u + 1}) ≫ Δ[1] ◁ S.ι ≫ M from rfl, hMS, lift_snd_assoc,
      Category.id_comp]
  · refine flipHom_injective ?_
    rw [flipHom_comp_pre, flipHom_comp_pre, flipHom_flipHom,
      show S.ι ≫ HomInitial.endMap 1 T ≫ G =
        HomInitial.endMap 1 (S : SSet.{u + 1}) ≫ Δ[1] ◁ S.ι ≫ G from rfl, hG, lift_snd_assoc,
      Category.id_comp]

/-- **Rigid extension.**  A family that is rigid on a simplicial subset with all the vertices
agrees there with a rigid family. -/
theorem exists_rigid_extension (E : T ⟶ trianglesUnder f)
    (hT : ∀ v : T _⦋0⦌, v ∈ S.obj (op ⦋0⦌)) (hS : IsRigid (S.ι ≫ E)) :
    ∃ E' : T ⟶ trianglesUnder f, IsRigid E' ∧ S.ι ≫ E' = S.ι ≫ E := by
  rw [isRigid_iff_prismDiagram, prismDiagram_comp] at hS
  obtain ⟨m', D', h₁, h₃, h₂, hm, hD⟩ := exists_rigid_diagram_extension (pairOf E)
    (prismDiagram E) _ (row_zero_prismDiagram E) (row_one_prismDiagram E)
    ⟨(constFamilies T).app _ ((mapHom f).app _ (SSet.stdSimplex.obj₀Equiv.symm 1)), by
      rw [topTriangle, Category.assoc, reassoc_of% δ_zero_σ_one, SSet.const_comp]
      rfl⟩ hT
    (by rw [hS.1]; simp only [Category.assoc, constFamilies_pre])
    (by rw [hS.2]; simp only [Category.assoc, constFamilies_pre])
  obtain ⟨E', rfl, rfl⟩ := exists_family_of_prismDiagram (f := f) m' D' (by
    rw [← δ_three_topSimplex, Category.assoc, h₃]
    simp only [reassoc_of% δ_three_σ_two]) h₁
  refine ⟨E', (isRigid_iff_prismDiagram E').2 ⟨by rw [h₃]; simp only [Category.assoc], h₂⟩,
    prismDiagram_ext ?_ ?_⟩
  · rw [pairOf, pairOf, Category.assoc, Category.assoc]
    exact hm
  · rw [prismDiagram_comp, prismDiagram_comp, hD]

end DerivedGeometry.Cotangent
