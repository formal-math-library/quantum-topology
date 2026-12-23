import Canon.DerivedGeometry.ProjectiveModule
import Canon.Lemmas.DerivedGeometry.Cotangent.Formal.Existence
import Canon.Lemmas.DerivedGeometry.EtaleLift.PrismRelation
import Canon.Lemmas.DerivedGeometry.EtaleLift.ZeroModuleProjection
import Canon.Lemmas.InfinityCat.ColimitInterchange
import Canon.Lemmas.InfinityCat.ColimitSkeleta.Gluing

/-!
# With a zero cotangent complex every derivation is the zero section

If a map `f` of animated algebras has a cotangent complex with zero module, then in the prism of
every derivation of every map equivalent to `f` the derivation and the zero section agree in the
homotopy category of arrows: this holds for the universal derivation, as its projection is
invertible, and passes along maps of families under the triangle of the map.

## Main results

* `DerivedGeometry.Cotangent.sectionsAgree_of_isZero`: for derivations of `f`.
* `DerivedGeometry.Cotangent.sectionsAgree_of_rigid`: a condition on the derivations of `f` with
  an equivalent pair gives the agreement for a derivation of an equivalent map.
* `DerivedGeometry.Cotangent.sectionsAgree_of_equivalence`: for derivations of an equivalent map.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  SSet

noncomputable section

namespace DerivedGeometry.Cotangent

open Prism InfinityCat

attribute [local instance] SSet.quasicategory_infinityCategoryOfSpaces

variable {k : Type u} [CommRing k] {f f' : (animatedAlgebraMaps k) _⦋0⦌}

/-- The diagram on the prism of a single object under the triangle. -/
def diagramAt (e : (Δ[0] : SSet.{u + 1}) ⟶ trianglesUnder f) : prism ⟶ algebraPresheaves k :=
  lift (𝟙 _) (SSet.stdSimplex.isTerminalObj₀.from _) ≫ prismFamily e

/-- The top row of the diagram at a column. -/
theorem row_zero_diagramAt (e : (Δ[0] : SSet.{u + 1}) ⟶ trianglesUnder f) :
    row 0 ≫ diagramAt e = topTriangle f := by
  have h := congrArg (lift (𝟙 _) (SSet.stdSimplex.isTerminalObj₀.from _) ≫ ·)
    (row_zero_prismFamily e)
  simp only [lift_fst_assoc, Category.id_comp] at h
  rw [← h, diagramAt, ← Category.assoc, ← Category.assoc]
  rfl

/-- The second row of the diagram is the triangle of the pair. -/
theorem row_one_diagramAt (e : (Δ[0] : SSet.{u + 1}) ⟶ trianglesUnder f) :
    row 1 ≫ diagramAt e =
      SSet.homOfVertex ((squareZeroTriangle k).app _ (SSet.yonedaEquiv (pairOf e))) := by
  have h := congrArg (lift (𝟙 _) (SSet.stdSimplex.isTerminalObj₀.from _) ≫ ·)
    (row_one_prismFamily e)
  refine Eq.trans ?_ (h.trans ?_)
  · rw [diagramAt, ← Category.assoc, ← Category.assoc]
    rfl
  · rw [SSet.homOfVertex, ← SSet.yonedaEquiv_comp, Equiv.symm_apply_apply]

/-- The long edge on the second row is invertible, as the zero section of a square-zero extension
followed by its projection is the identity. -/
theorem isInvertibleEdge_long (e : (Δ[0] : SSet.{u + 1}) ⟶ trianglesUnder f) :
    (algebraPresheaves k).IsInvertibleEdge ((diagramAt e).app _
      (pointEdge (c := 0) (c' := 2) (r := 1) (r' := 1) (Fin.zero_le 2) le_rfl).edge) := by
  let X := SSet.yonedaEquiv (pairOf e)
  let A := (animatedModules.toAlgebra k ≫ animatedAlgebras.ι k).app _ X
  have hp : (pointEdge (c := 0) (c' := 2) (r := 1) (r' := 1) (Fin.zero_le 2) le_rfl).edge =
      (row 1).app _ (SSet.yonedaEquiv (SSet.stdSimplex.δ (1 : Fin 3))) :=
    Prod.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
      (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
  rw [hp, ← NatTrans.comp_app_apply, row_one_diagramAt, ← SSet.yonedaEquiv_comp,
    ← SSet.homOfVertex_pre_app_vertex, ← NatTrans.comp_app_apply, squareZeroTriangle_edge,
    ← Category.assoc, NatTrans.comp_app_apply]
  have h : SSet.homOfVertex ((curry (snd _ _) : algebraPresheaves k ⟶
      (ihom (Δ[1] : SSet.{u + 1})).obj (algebraPresheaves k)).app _ A) = SSet.const A := by
    rw [SSet.homOfVertex, SSet.yonedaEquiv_symm_zero, ← SSet.const_comp, uncurry_natural_left,
      uncurry_curry]
    simp
  rw [h, SSet.yonedaEquiv_const_one]
  exact ⟨(SSet.Edge.InvStruct.invStructId _).ofEq (SSet.Edge.id_edge _)⟩

/-- If the module of an object under the triangle is zero, its sections agree. -/
theorem sectionsAgree_of_pair_isZero (e : (Δ[0] : SSet.{u + 1}) ⟶ trianglesUnder f)
    (hz : animatedModules.IsZero (SSet.yonedaEquiv (pairOf e))) :
    SectionsAgree (diagramAt e) := by
  refine sectionsAgree_of_isIso_projection _ (isIso_link _ _ _ ?_)
    (isIso_link _ _ _ (isInvertibleEdge_long e))
  have hp : (pointEdge (c := 1) (c' := 2) (r := 1) (r' := 1) (by decide) le_rfl).edge =
      (row 1).app _ (SSet.stdSimplex.edge.{u + 1} 2 1 2 (by decide)) :=
    Prod.ext rfl (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
  rw [hp, ← NatTrans.comp_app_apply, row_one_diagramAt]
  exact isInvertibleEdge_squareZeroTriangle_projection hz

/-- The top row of a family over the interval is constant. -/
theorem isInvertibleEdge_top (E : (Δ[1] : SSet.{u + 1}) ⟶ trianglesUnder f) (c : Fin 3) :
    (algebraPresheaves k).IsInvertibleEdge
      (SSet.yonedaEquiv (lift (SSet.const (point c 0)) (𝟙 Δ[1]) ≫ prismFamily E)) := by
  have h : lift (SSet.const (point c 0)) (𝟙 Δ[1]) ≫ prismFamily E =
      SSet.const ((topTriangle f).app _ (SSet.stdSimplex.obj₀Equiv.symm c)) := by
    have := congrArg (lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm c)) (𝟙 Δ[1]) ≫ ·)
      (row_zero_prismFamily E)
    simp only [lift_fst_assoc, SSet.const_comp] at this
    rw [← this, ← Category.assoc]
    congr 1
  rw [h, SSet.yonedaEquiv_const_one]
  exact ⟨(SSet.Edge.InvStruct.invStructId _).ofEq (SSet.Edge.id_edge _)⟩

/-- Agreement of sections passes forward along maps of families under the triangle. -/
theorem sectionsAgree_of_edge (E : (Δ[1] : SSet.{u + 1}) ⟶ trianglesUnder f)
    (h : SectionsAgree (diagramAt (SSet.stdSimplex.δ 1 ≫ E))) :
    SectionsAgree (diagramAt (SSet.stdSimplex.δ 0 ≫ E)) := by
  have hends : ∀ i : Fin 2, diagramAt (SSet.stdSimplex.δ i.rev ≫ E) =
      lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫ prismFamily E := fun i => by
    rw [diagramAt, prismFamily_comp, lift_whiskerLeft_assoc]
    refine congrArg (fun φ : prism ⟶ (Δ[1] : SSet.{u + 1}) => lift (𝟙 _) φ ≫ prismFamily E) ?_
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun y => ?_)
    refine SSet.stdSimplex.ext _ _ fun j => ?_
    have key : ∀ (i : Fin 2) (a : Fin 1), Fin.succAbove i.rev a = i := by decide
    exact key _ _
  exact h.of_transformation (prismFamily E) (hends 0).symm (hends 1).symm
    (isInvertibleEdge_top E 0) (isInvertibleEdge_top E 1)

/-- A cotangent complex gives a family from its derivation to every rigid object under the
triangle. -/
theorem exists_edge_to_rigid {d : (derivationsOf f) _⦋0⦌} (hd : IsCotangentComplex f d)
    (r : (Δ[0] : SSet.{u + 1}) ⟶ trianglesUnder f) (hr : IsRigid r) :
    ∃ E : (Δ[1] : SSet.{u + 1}) ⟶ trianglesUnder f, SSet.stdSimplex.δ 0 ≫ E = r ∧
      SSet.yonedaEquiv (pairOf (SSet.stdSimplex.δ 1 ≫ E)) = derivationsOf.pair d := by
  obtain ⟨g₀, hg₀p, hg₀d⟩ := exists_derivation_of_rigid r hr
  obtain ⟨σ, σ₀, σ₁⟩ := exists_boundary_one d (SSet.yonedaEquiv g₀)
  obtain ⟨τ, hτ⟩ := hd 0 σ σ₀
  obtain ⟨E, hE, hEp, hEd⟩ := exists_rigid_of_derivation τ
  have hpair : ∀ i : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1], pairOf (i ≫ E) = fibrePair (i ≫ τ) :=
    fun i => by
      simp only [pairOf, fibrePair, Category.assoc]
      exact congrArg (i ≫ ·) hEp
  have hdiag : ∀ i : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1],
      prismFamily (i ≫ E) = collapse ▷ Δ[0] ≫ fibreDiagram (i ≫ τ) := fun i => by
    rw [prismFamily_comp, hEd, fibreDiagram_comp, ← whisker_exchange_assoc]
  have h₀ : SSet.yonedaEquiv (SSet.stdSimplex.δ 1 ≫ τ) = d := by
    rw [← σ₀, ← hτ, SSet.yonedaEquiv_comp]
    refine congrArg (τ.app _) (SSet.stdSimplex.ext _ _ fun j => ?_)
    obtain rfl := Subsingleton.elim (α := Fin 1) j 0
    rfl
  have h₁ : SSet.stdSimplex.δ 0 ≫ τ = g₀ := by
    refine SSet.yonedaEquiv.injective ?_
    rw [← σ₁, ← hτ, SSet.yonedaEquiv_comp]
    refine congrArg (τ.app _) (SSet.stdSimplex.ext _ _ fun j => ?_)
    obtain rfl := Subsingleton.elim (α := Fin 1) j 0
    rfl
  have hend : SSet.stdSimplex.δ 0 ≫ E = r :=
    eq_of_rigid hr (g := g₀) hg₀p hg₀d (h₁ ▸ hpair _) (h₁ ▸ hdiag _)
  refine ⟨E, hend, ?_⟩
  rw [hpair, ← h₀]
  rfl

/-- If a map has a cotangent complex with zero module, the sections of every rigid object under
its triangle agree. -/
theorem sectionsAgree_of_isZero {d : (derivationsOf f) _⦋0⦌} (hd : IsCotangentComplex f d)
    (hz : animatedModules.IsZero (derivationsOf.pair d))
    (r : (Δ[0] : SSet.{u + 1}) ⟶ trianglesUnder f) (hr : IsRigid r) :
    SectionsAgree (diagramAt r) := by
  obtain ⟨E, rfl, hE⟩ := exists_edge_to_rigid hd r hr
  exact sectionsAgree_of_edge E (sectionsAgree_of_pair_isZero _ (hE ▸ hz))

/-- The sections agree in a family with invertible comparison if they agree in every rigid
object with an equivalent pair. -/
theorem sectionsAgree_of_comparison (W : (Δ[0] : SSet.{u + 1}) ⟶ trianglesUnder f)
    (hW : ((ihom (Δ[0] : SSet.{u + 1})).obj (algebraPresheaves k)).IsInvertibleEdge
      (SSet.yonedaEquiv (comparisonEdge ≫ prismDiagram W)))
    (H : ∀ r : (Δ[0] : SSet.{u + 1}) ⟶ trianglesUnder f, IsRigid r →
      ∀ ε : SSet.Edge (SSet.yonedaEquiv (pairOf W)) (SSet.yonedaEquiv (pairOf r)),
        (animatedModules k).IsInvertibleEdge ε.edge → SectionsAgree (diagramAt r)) :
    SectionsAgree (diagramAt W) := by
  obtain ⟨r, E, hr, h₀, h₁, ⟨K⟩⟩ := exists_rigid_edge W hW
  have hagree : SectionsAgree (diagramAt r) :=
    H r hr (((SSet.Edge.mk E h₀ h₁).map (InfinityCat.underObjects.base _ _)).ofEq
      (SSet.yonedaEquiv_comp _ _).symm (SSet.yonedaEquiv_comp _ _).symm)
      ⟨(K.map (InfinityCat.underObjects.base _ _)).ofEq rfl⟩
  let E' : SSet.Edge ((trianglesUnder f).δ 0 E) ((trianglesUnder f).δ 1 E) := K.inv
  have he : ∀ i : Fin 2, SSet.stdSimplex.δ i ≫ SSet.yonedaEquiv.symm E'.edge =
      SSet.yonedaEquiv.symm ((trianglesUnder f).δ i E'.edge) := fun i =>
    SSet.δ_comp_yonedaEquiv_symm i _
  have h := sectionsAgree_of_edge (SSet.yonedaEquiv.symm E'.edge) (by
    rw [he, E'.src_eq, h₁, Equiv.symm_apply_apply]
    exact hagree)
  rwa [he, E'.tgt_eq, h₀, Equiv.symm_apply_apply] at h

/-- Two stages of triangles, on the prism: the first on the top row, the last on the second. -/
def stageMap : prism ⊗ (Δ[1] : SSet.{u + 1}) ⟶ (Δ[2] : SSet.{u + 1}) ⊗ Δ[2] where
  app n := ↾fun x => (x.1.1, SSet.stdSimplex.objMk
    ⟨fun l => if SSet.stdSimplex.asOrderHom x.1.2 l = 0 then
        Fin.castSucc (SSet.stdSimplex.asOrderHom x.2 l) else 2,
      fun a b h => by
        have key : ∀ (r r' t t' : Fin 2), r ≤ r' → t ≤ t' →
            (if r = 0 then Fin.castSucc t else 2)
                ≤ (if r' = 0 then Fin.castSucc t' else (2 : Fin 3)) :=
          by decide
        exact key _ _ _ _ ((SSet.stdSimplex.asOrderHom x.1.2).monotone h)
          ((SSet.stdSimplex.asOrderHom x.2).monotone h)⟩)
  naturality _ _ _ := rfl

/-- The edge of triangles of a single object under the triangle. -/
def edgeOfObject (e : (Δ[0] : SSet.{u + 1}) ⟶ trianglesUnder f) :
    (Δ[1] : SSet.{u + 1}) ⟶ (ihom (Δ[2] : SSet.{u + 1})).obj (algebraPresheaves k) :=
  lift (SSet.stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫ InfinityCat.underObjects.homotopy e

/-- The diagram of an object is its edge of triangles. -/
theorem diagramAt_eq_uncurry (e : (Δ[0] : SSet.{u + 1}) ⟶ trianglesUnder f) :
    diagramAt e = MonoidalClosed.uncurry (edgeOfObject e) := by
  rw [edgeOfObject, uncurry_natural_left, diagramAt, prismFamily, ← Category.assoc]
  rfl

/-- An edge of triangles starts at a triangle when its diagram does on the top row. -/
theorem δ_one_edgeOfObject (e : (Δ[0] : SSet.{u + 1}) ⟶ trianglesUnder f) :
    SSet.stdSimplex.δ 1 ≫ edgeOfObject e = SSet.const (SSet.diagramVertex (topTriangle f)) := by
  rw [edgeOfObject, ← Category.assoc]
  refine (congrArg (· ≫ _) (?_ : _ = (ι₀ : (Δ[0] : SSet.{u + 1}) ⟶ Δ[0] ⊗ Δ[1]))).trans
    (InfinityCat.underObjects.homotopy_ends e).1
  refine CartesianMonoidalCategory.hom_ext _ _ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
  refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun y => ?_)
  refine SSet.stdSimplex.ext _ _ fun j => ?_
  have key : ∀ a : Fin 1, Fin.succAbove (1 : Fin 2) a = 0 := by decide
  exact key _

/-- A diagram on two stages with an invertible comparison at both stages has an invertible
comparison on the long edge. -/
theorem isInvertibleEdge_comparison_of_stages
    (G : (Δ[2] : SSet.{u + 1}) ⊗ Δ[2] ⟶ algebraPresheaves k)
    (h₂ : (algebraPresheaves k).IsInvertibleEdge (SSet.yonedaEquiv
      (lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 2)) (SSet.stdSimplex.δ 2) ≫ G)))
    (h₀ : (algebraPresheaves k).IsInvertibleEdge
      (SSet.yonedaEquiv (comparisonEdge ≫ (Δ[2] : SSet.{u + 1}) ◁ SSet.stdSimplex.δ 0 ≫ G))) :
    (algebraPresheaves k).IsInvertibleEdge
      (SSet.yonedaEquiv (comparisonEdge ≫ (Δ[2] : SSet.{u + 1}) ◁ SSet.stdSimplex.δ 1 ≫ G)) := by
  have he : ∀ i : Fin 3, comparisonEdge ≫ (Δ[2] : SSet.{u + 1}) ◁ SSet.stdSimplex.δ i =
      SSet.stdSimplex.δ i ≫
        lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 2)) (𝟙 (Δ[2] : SSet.{u + 1}))
            := fun i => by
    refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun y => ?_)
    refine Prod.ext (SSet.stdSimplex.ext _ _ fun j => ?_) (SSet.stdSimplex.ext _ _ fun j => ?_)
    · have key : ∀ a : Fin 2,
          (![0, 1, 2, 2] : Fin 4 → Fin 3) (Fin.succAbove 0 (Fin.succAbove (0 : Fin 3) a)) = 2 := by
        decide
      exact key _
    · have key : ∀ (i : Fin 3) (a : Fin 2), Fin.succAbove i
          ((![0, 0, 0, 1] : Fin 4 → Fin 2) (Fin.succAbove 0 (Fin.succAbove (0 : Fin 3) a))) =
            Fin.succAbove i a := by
        decide
      exact key _ _
  let t := SSet.yonedaEquiv (lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 2))
    (𝟙 (Δ[2] : SSet.{u + 1})) ≫ G)
  have ht : ∀ i : Fin 3, SSet.yonedaEquiv
      (comparisonEdge ≫ (Δ[2] : SSet.{u + 1}) ◁ SSet.stdSimplex.δ i ≫ G) =
        (algebraPresheaves k).δ i t := fun i => by
    rw [reassoc_of% he, SSet.stdSimplex.yonedaEquiv_δ_comp]
  have h₂' : (algebraPresheaves k).IsInvertibleEdge ((algebraPresheaves k).δ 2 t) := by
    rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, comp_lift, SSet.comp_const,
      Category.comp_id]
    exact h₂
  rw [ht] at h₀ ⊢
  clear_value t
  obtain ⟨_, _, _, a, b, c, h, rfl⟩ := SSet.Edge.CompStruct.exists_of_simplex t
  rw [h.d₂, SSet.isInvertibleEdge_iff_isIso_homMk] at h₂'
  rw [h.d₀, SSet.isInvertibleEdge_iff_isIso_homMk] at h₀
  rw [h.d₁, SSet.isInvertibleEdge_iff_isIso_homMk,
    ← SSet.Truncated.HomotopyCategory.homMk_comp_homMk h.toTruncated]
  infer_instance

/-- An object under the triangle of `f` out of a rigid one and a transformation of triangles. -/
theorem exists_stages (α : (Δ[1] : SSet.{u + 1})
    ⟶ (ihom (Δ[2] : SSet.{u + 1})).obj (algebraPresheaves k))
    (hα₁ : SSet.stdSimplex.δ 0 ≫ α = SSet.const (SSet.diagramVertex (topTriangle f')))
    (e : (Δ[0] : SSet.{u + 1}) ⟶ trianglesUnder f') :
    ∃ G : (Δ[2] : SSet.{u + 1}) ⊗ Δ[2] ⟶ algebraPresheaves k,
      (Δ[2] : SSet.{u + 1}) ◁ SSet.stdSimplex.δ 0 ≫ G = diagramAt e ∧
        (Δ[2] : SSet.{u + 1}) ◁ SSet.stdSimplex.δ 2 ≫ G = MonoidalClosed.uncurry α := by
  have w : SSet.stdSimplex.δ (0 : Fin 2) ≫ α = SSet.stdSimplex.δ (1 : Fin 2) ≫ edgeOfObject e :=
    hα₁.trans (δ_one_edgeOfObject e).symm
  obtain ⟨ψ, hψ⟩ := SSet.Quasicategory.hornFilling (n := 2) (i := 1) (by decide) (by decide)
    (SSet.horn₂₁.isPushout.desc α (edgeOfObject e) w)
  refine ⟨MonoidalClosed.uncurry ψ, ?_, ?_⟩
  · rw [← uncurry_natural_left, diagramAt_eq_uncurry, ← SSet.horn.ι_ι (1 : Fin 3) 0 (by decide),
      Category.assoc, ← hψ, IsPushout.inr_desc]
  · rw [← uncurry_natural_left, ← SSet.horn.ι_ι (1 : Fin 3) 2 (by decide), Category.assoc, ← hψ,
      IsPushout.inl_desc]

/-- The family under the first triangle of the long edge of two stages. -/
theorem exists_family_of_stages (α : (Δ[1] : SSet.{u + 1}) ⟶ (ihom (Δ[2] : SSet.{u + 1})).obj
      (algebraPresheaves k))
    (hα₀ : SSet.stdSimplex.δ 1 ≫ α = SSet.const (SSet.diagramVertex (topTriangle f)))
    (e : (Δ[0] : SSet.{u + 1}) ⟶ trianglesUnder f')
    (G : (Δ[2] : SSet.{u + 1}) ⊗ Δ[2] ⟶ algebraPresheaves k)
    (hG₀ : (Δ[2] : SSet.{u + 1}) ◁ SSet.stdSimplex.δ 0 ≫ G = diagramAt e)
    (hG₂ : (Δ[2] : SSet.{u + 1}) ◁ SSet.stdSimplex.δ 2 ≫ G = MonoidalClosed.uncurry α) :
    ∃ W : (Δ[0] : SSet.{u + 1}) ⟶ trianglesUnder f, pairOf W = pairOf e ∧
      diagramAt W = (Δ[2] : SSet.{u + 1}) ◁ SSet.stdSimplex.δ 1 ≫ G := by
  let GW : prism ⟶ algebraPresheaves k := (Δ[2] : SSet.{u + 1}) ◁ SSet.stdSimplex.δ 1 ≫ G
  have hrow₀ : row 0 ≫ GW = topTriangle f := by
    have h : row 0 ≫ GW = row 0 ≫ MonoidalClosed.uncurry α := by
      rw [← hG₂]
      simp only [GW, ← Category.assoc]
      refine congrArg (· ≫ G) (NatTrans.ext (funext fun n =>
          ConcreteCategory.hom_ext _ _ fun y => ?_))
      refine Prod.ext (Eq.trans (b := y) rfl rfl) (SSet.stdSimplex.ext _ _ fun j => ?_)
      rfl
    rw [h, ← SSet.homOfVertex_diagramVertex_eq (topTriangle f), SSet.homOfVertex,
      SSet.yonedaEquiv_symm_zero, ← hα₀, uncurry_natural_left]
    simp only [← Category.assoc]
    refine congrArg (· ≫ MonoidalClosed.uncurry α)
      (NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun y => ?_))
    refine Prod.ext (Eq.trans (b := y) rfl rfl) (SSet.stdSimplex.ext _ _ fun j => ?_)
    have key : ∀ a : Fin 1, (0 : Fin 2) = Fin.succAbove (1 : Fin 2) a := by decide
    exact key (SSet.stdSimplex.asOrderHom
      ((SSet.stdSimplex.isTerminalObj₀.from (Δ[2] : SSet.{u + 1})).app n y) j)
  have hrow₁ : row 1 ≫ GW = row 1 ≫ diagramAt e := by
    rw [← hG₀]
    simp only [GW, ← Category.assoc]
    refine congrArg (· ≫ G) (NatTrans.ext (funext fun n =>
        ConcreteCategory.hom_ext _ _ fun y => ?_))
    refine Prod.ext (Eq.trans (b := y) rfl rfl) (SSet.stdSimplex.ext _ _ fun j => ?_)
    rfl
  refine ⟨ofPrism (pairOf e) (fst _ _ ≫ GW) (by rw [whiskerRight_fst_assoc, hrow₀]) ?_,
    pairOf_ofPrism _ _ _ _, ?_⟩
  · rw [whiskerRight_fst_assoc, hrow₁, row_one_diagramAt, SSet.homOfVertex,
      ← SSet.yonedaEquiv_comp, Equiv.symm_apply_apply, ← Category.assoc, comp_lift,
      Category.comp_id]
    refine (congrArg (· ≫ MonoidalClosed.uncurry (pairOf e ≫ squareZeroTriangle k)) ?_).trans
      (Category.id_comp _)
    exact CartesianMonoidalCategory.hom_ext _ _ (lift_fst _ _)
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  · rw [diagramAt, prismFamily_ofPrism, lift_fst_assoc, Category.id_comp]

/-- The sections agree in a rigid object under the end of a transformation of triangles that
starts at the triangle of `f` and is invertible in each column. -/
theorem sectionsAgree_of_triangles
    (α : (Δ[1] : SSet.{u + 1}) ⟶ (ihom (Δ[2] : SSet.{u + 1})).obj (algebraPresheaves k))
    (hα₀ : SSet.stdSimplex.δ 1 ≫ α = SSet.const (SSet.diagramVertex (topTriangle f)))
    (hα₁ : SSet.stdSimplex.δ 0 ≫ α = SSet.const (SSet.diagramVertex (topTriangle f')))
    (hα : ∀ c : Fin 3, (algebraPresheaves k).IsInvertibleEdge (SSet.yonedaEquiv
      (lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm c)) (𝟙 Δ[1]) ≫ MonoidalClosed.uncurry α)))
    (e : (Δ[0] : SSet.{u + 1}) ⟶ trianglesUnder f') (he : IsRigid e)
    (H : ∀ r : (Δ[0] : SSet.{u + 1}) ⟶ trianglesUnder f, IsRigid r →
      ∀ ε : SSet.Edge (SSet.yonedaEquiv (pairOf e)) (SSet.yonedaEquiv (pairOf r)),
        (animatedModules k).IsInvertibleEdge ε.edge → SectionsAgree (diagramAt r)) :
    SectionsAgree (diagramAt e) := by
  obtain ⟨G, hG₀, hG₂⟩ := exists_stages α hα₁ e
  obtain ⟨W, hWe, hW⟩ := exists_family_of_stages α hα₀ e G hG₀ hG₂
  have hcomp : (algebraPresheaves k).IsInvertibleEdge
      (SSet.yonedaEquiv (comparisonEdge ≫ diagramAt W)) := by
    rw [hW]
    refine isInvertibleEdge_comparison_of_stages G ?_ ?_
    · convert hα 2 using 2
      rw [← hG₂, lift_whiskerLeft_assoc, Category.id_comp]
    · have h := congrArg (lift (𝟙 _) (SSet.stdSimplex.isTerminalObj₀.from _) ≫ ·) he.top
      simp only [lift_fst_assoc, Category.id_comp] at h
      have h' : topSimplex ≫ diagramAt e = SSet.stdSimplex.σ 2 ≫ topTriangle f' := by
        rw [← h, diagramAt, ← Category.assoc, ← Category.assoc]
        rfl
      rw [hG₀, comparisonEdge, Category.assoc, Category.assoc, h',
        reassoc_of% δ_zero_δ_zero_σ_two, SSet.const_comp, SSet.yonedaEquiv_const_one]
      exact ⟨(SSet.Edge.InvStruct.invStructId _).ofEq (SSet.Edge.id_edge _)⟩
  have hβ : ((ihom (Δ[0] : SSet.{u + 1})).obj (algebraPresheaves k)).IsInvertibleEdge
      (SSet.yonedaEquiv (comparisonEdge ≫ prismDiagram W)) := by
    refine isInvertibleEdge_of_components (SSet.Edge.mk' _) fun v => ?_
    rw [SSet.Edge.mk'_edge, ← SSet.yonedaEquiv_comp, Category.assoc, prismDiagram,
      SSet.curry_comp_evalAt]
    convert hcomp using 2
    rw [diagramAt]
    simp only [← Category.assoc]
    refine congrArg (· ≫ prismFamily W) ?_
    exact CartesianMonoidalCategory.hom_ext _ _ rfl
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  have hW' := sectionsAgree_of_comparison W hβ (by rw [hWe]; exact H)
  rw [hW] at hW'
  refine hW'.of_transformation (stageMap ≫ G) ?_ ?_ ?_ ?_
  · simp only [← Category.assoc]
    refine congrArg (· ≫ G) (NatTrans.ext (funext fun n =>
        ConcreteCategory.hom_ext _ _ fun y => ?_))
    refine Prod.ext rfl (SSet.stdSimplex.ext _ _ fun j => ?_)
    have key : ∀ a : Fin 2,
        (if a = 0 then Fin.castSucc (0 : Fin 2) else 2) = Fin.succAbove (1 : Fin 3) a := by decide
    exact key _
  · rw [← hG₀, ← Category.assoc]
    refine congrArg (· ≫ G) (NatTrans.ext (funext fun n =>
        ConcreteCategory.hom_ext _ _ fun y => ?_))
    refine Prod.ext rfl (SSet.stdSimplex.ext _ _ fun j => ?_)
    have key : ∀ a : Fin 2,
        (if a = 0 then Fin.castSucc (1 : Fin 2) else 2) = Fin.succAbove (0 : Fin 3) a := by decide
    exact key _
  all_goals
    first
    | (convert hα 0 using 2
       rw [← hG₂]
       simp only [← Category.assoc]
       refine congrArg (· ≫ G)
         (NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun y => ?_))
       refine Prod.ext rfl (SSet.stdSimplex.ext _ _ fun j => ?_)
       have key : ∀ a : Fin 2,
           (if (0 : Fin 2) = 0 then Fin.castSucc a else 2) = Fin.succAbove (2 : Fin 3) a
               := by decide
       exact key _)
    | (convert hα 1 using 2
       rw [← hG₂]
       simp only [← Category.assoc]
       refine congrArg (· ≫ G)
         (NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun y => ?_))
       refine Prod.ext rfl (SSet.stdSimplex.ext _ _ fun j => ?_)
       have key : ∀ a : Fin 2,
           (if (0 : Fin 2) = 0 then Fin.castSucc a else 2) = Fin.succAbove (2 : Fin 3) a
               := by decide
       exact key _)

/-- The sections agree in a rigid object under the triangle of an equivalent map if they agree
in every rigid object under the triangle of the map with an equivalent pair. -/
theorem sectionsAgree_of_rigid (s : SSet.Edge f f')
    (hs : (animatedAlgebraMaps k).IsInvertibleEdge s.edge)
    (e : (Δ[0] : SSet.{u + 1}) ⟶ trianglesUnder f') (he : IsRigid e)
    (H : ∀ r : (Δ[0] : SSet.{u + 1}) ⟶ trianglesUnder f, IsRigid r →
      ∀ ε : SSet.Edge (SSet.yonedaEquiv (pairOf e)) (SSet.yonedaEquiv (pairOf r)),
        (animatedModules k).IsInvertibleEdge ε.edge → SectionsAgree (diagramAt r)) :
    SectionsAgree (diagramAt e) := by
  let F : animatedAlgebraMaps k ⟶ (ihom (Δ[2] : SSet.{u + 1})).obj (algebraPresheaves k) :=
    (ihom (Δ[1] : SSet.{u + 1})).map (animatedAlgebras.ι k) ≫ (pre (SSet.stdSimplex.σ 1)).app _
  have hF : ∀ g : (animatedAlgebraMaps k) _⦋0⦌, F.app _ g = SSet.diagramVertex (topTriangle g) :=
    fun g => by
      rw [topTriangle, ← SSet.pre_app_diagramVertex, mapHom, SSet.diagramVertex_homOfVertex_eq]
      rfl
  refine sectionsAgree_of_triangles (SSet.yonedaEquiv.symm (F.app _ s.edge)) ?_ ?_
    (fun c => ?_) e he H
  · rw [SSet.δ_comp_yonedaEquiv_symm, ← SSet.δ_naturality_apply, s.src_eq, hF,
      SSet.yonedaEquiv_symm_zero]
  · rw [SSet.δ_comp_yonedaEquiv_symm, ← SSet.δ_naturality_apply, s.tgt_eq, hF,
      SSet.yonedaEquiv_symm_zero]
  · rw [← InfinityCat.comp_evalAt, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact LocalizationExistence.isInvertibleEdge_app _
      (LocalizationExistence.isInvertibleEdge_app _ hs)

/-- If a map has a cotangent complex with zero module, then in every rigid object under the
triangle of an equivalent map the sections agree. -/
theorem sectionsAgree_of_equivalence {d : (derivationsOf f) _⦋0⦌} (hd : IsCotangentComplex f d)
    (hz : animatedModules.IsZero (derivationsOf.pair d)) (s : SSet.Edge f f')
    (hs : (animatedAlgebraMaps k).IsInvertibleEdge s.edge)
    (e : (Δ[0] : SSet.{u + 1}) ⟶ trianglesUnder f') (he : IsRigid e) :
    SectionsAgree (diagramAt e) :=
  sectionsAgree_of_rigid s hs e he fun r hr _ _ => sectionsAgree_of_isZero hd hz r hr

end DerivedGeometry.Cotangent

end
