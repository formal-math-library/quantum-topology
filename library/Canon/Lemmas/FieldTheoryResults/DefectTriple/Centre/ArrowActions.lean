/-
Final pointed actions on arrows from final ones on the slices.
-/
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.PointedActions
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.StartEdges

/-!
# Final pointed actions on arrows

Let pointed actions on each slice under a vertex have final members, whose pullbacks along edges
of starts over inert edges are final again.  Then the pointed actions on all arrows, inert where
starts and targets are and pushed along the edges with invertible starts, have a final member that
restricts to these (compare Lurie, *Higher topos theory*, 4.3.2.15).

## Main results

* `FieldTheoryResults.DefectTriple.isPointedAction_cellArrows`.
* `FieldTheoryResults.DefectTriple.exists_final_pointedActions`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite InfinityCat ChainFactorization

noncomputable section

namespace FieldTheoryResults.DefectTriple

open Squares (classSections cells cellArrows cellsMap vertexMap)

variable {E D V : SSet.{u}} {p : E ⟶ NFin.{u}} {q : V ⟶ NFin.{u}} {t₀ : D ⟶ E}

/-- The edges of arrows with inert starts and inert targets. -/
abbrev inertArrows (p : E ⟶ NFin.{u}) (t₀ : D ⟶ E) : Set ((arrowsFrom (𝟙 D)) _⦋1⦌) :=
  inertOver p (arrowsFrom.base (𝟙 D) ≫ t₀) ∩ inertOver p (arrowsFrom.π (𝟙 D) ≫ t₀)

/-- The edges of arrows with invertible starts. -/
abbrev invertibleStarts (D : SSet.{u}) : Set ((arrowsFrom (𝟙 D)) _⦋1⦌) :=
  {l | D.IsInvertibleEdge ((arrowsFrom.base (𝟙 D)).app _ l)}

/-- At the module colour the smash product is the projection. -/
theorem smallModule_comp_smashProj (p : E ⟶ NFin.{u}) :
    lift (SSet.const (nerveEquiv.symm smallModule.{u})) (𝟙 E) ≫ smashProj smallEnvelope p = p := by
  refine Eq.trans ?_ (moduleInclusion_comp_smashProj p)
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun _ => ?_
  rfl

/-- **The values at an edge of arrows are coCartesian** when those at its change of target are, and
the changes of start give invertible ones. -/
theorem isCoCartesianEdge_app_of_start (hq : InnerFibration q)
    (g : nerve SmallFamily.{u} ⊗ arrowsFrom (𝟙 D) ⟶ V) (e : (nerve SmallFamily.{u}) _⦋1⦌)
    (l : (Δ[1] : SSet.{u}) ⟶ arrowsFrom (𝟙 D))
    (hc : ∀ c : (Δ[1] : SSet.{u}) ⟶ cells (𝟙 D) (vertexMap 0 ≫ l ≫ arrowsFrom.base _),
      c ≫ altSlice.forget _ = l ≫ arrowsFrom.π _ →
      IsCoCartesianEdge q (g.app _ (e, (cellArrows (𝟙 D) _).app _ (SSet.yonedaEquiv c))))
    (hs : ∀ (x : (nerve SmallFamily.{u}) _⦋0⦌)
      (y : (Δ[0] : SSet.{u}) ⟶ cells (𝟙 D) (l ≫ arrowsFrom.base _)),
      V.IsInvertibleEdge (SSet.yonedaEquiv (lift (SSet.const x)
        (lift (𝟙 _) (SSet.stdSimplex.isTerminalObj₀.from _ ≫ y) ≫ Squares.cell _ ≫
          Squares.diag (𝟙 D)) ≫ g))) :
    IsCoCartesianEdge q (g.app _ (e, SSet.yonedaEquiv l)) := by
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  obtain ⟨z, hz₁, hz₀b, hz₀π, hz₂π, hz₂b⟩ := Squares.exists_start_triangle l
  let P := nerve SmallFamily.{u}
  let s : (Δ[2] : SSet.{u}) ⟶ P ⊗ arrowsFrom (𝟙 D) :=
    lift (SSet.stdSimplex.map (SimplexCategory.σ (1 : Fin 2)) ≫ SSet.yonedaEquiv.symm e) z
  let T := SSet.yonedaEquiv (s ≫ g)
  have hface : ∀ i : Fin 3, V.δ i T = SSet.yonedaEquiv
      (SSet.stdSimplex.map (SimplexCategory.δ i) ≫ s ≫ g) := fun i =>
    SSet.yonedaEquiv_naturality (SimplexCategory.δ i) (s ≫ g)
  have hpair : ∀ {n : ℕ} (a : (Δ[n] : SSet.{u}) ⟶ P) (b : (Δ[n] : SSet.{u}) ⟶ arrowsFrom (𝟙 D)),
      SSet.yonedaEquiv (lift a b ≫ g) = g.app _ (SSet.yonedaEquiv a, SSet.yonedaEquiv b) :=
    fun a b => SSet.yonedaEquiv_comp _ _
  have hσδ : ∀ i : Fin 3, (∀ a, (SimplexCategory.σ (1 : Fin 2)).toOrderHom
      ((SimplexCategory.δ i).toOrderHom a) = a) →
      SSet.stdSimplex.{u}.map (SimplexCategory.δ i) ≫
        SSet.stdSimplex.map (SimplexCategory.σ (1 : Fin 2)) = 𝟙 _ := fun i h => by
    rw [Squares.map_comp_map]
    exact (congrArg _ (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext h)))).trans
      (SSet.stdSimplex.map_id _)
  suffices h : IsCoCartesianEdge q (V.δ 1 T) by
    refine (congrArg (IsCoCartesianEdge q) ((hface 1).trans ?_)).mp h
    rw [comp_lift_assoc, reassoc_of% hσδ 1 (by decide), hz₁, hpair, Equiv.apply_symm_apply]
  refine IsCoCartesianEdge.long_of_triangle hq T ?_ ?_
  · obtain ⟨c, hc'⟩ := Squares.exists_cells_of_base
      (SSet.stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) ≫ z)
      (vertexMap 0 ≫ l ≫ arrowsFrom.base _) ((Category.assoc _ _ _).trans hz₂b)
    refine (congrArg (IsCoCartesianEdge q) ((hface 2).trans ?_)).mpr (hc c ?_)
    · rw [comp_lift_assoc, reassoc_of% hσδ 2 (by decide), hpair, Equiv.apply_symm_apply, ← hc',
        SSet.yonedaEquiv_comp]
    · rw [← Squares.cellArrows_π, reassoc_of% hc', hz₂π]
  · let l₀ := SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) ≫ z
    obtain ⟨y, hy⟩ := Squares.exists_cell_vertex l₀ (vertexMap 1 ≫ l ≫ arrowsFrom.π _)
      ((Category.assoc _ _ _).trans hz₀π)
    let x : P _⦋0⦌ := (SSet.yonedaEquiv.symm e).app _ (stdSimplex.obj₀Equiv.symm 1)
    have hx : SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) ≫
        SSet.stdSimplex.map (SimplexCategory.σ (1 : Fin 2)) ≫ SSet.yonedaEquiv.symm e =
          SSet.const x := by
      rw [← Category.assoc, ← const_comp (stdSimplex.obj₀Equiv.symm (1 : Fin 2))
        (SSet.yonedaEquiv.symm e)]
      refine congrArg (· ≫ _) ?_
      refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun a => ?_
      refine SSet.stdSimplex.ext _ _ fun i => ?_
      exact (by decide : ∀ b : Fin 2, (SimplexCategory.σ (1 : Fin 2)).toOrderHom
        ((SimplexCategory.δ (0 : Fin 3)).toOrderHom b) = 1) _
    have hi : V.IsInvertibleEdge (SSet.yonedaEquiv (lift (SSet.const x) l₀ ≫ g)) := by
      have key : ∀ (τ : (Δ[1] : SSet.{u}) ⟶ D) (y : (Δ[0] : SSet.{u}) ⟶ cells (𝟙 D) τ),
          τ = l ≫ arrowsFrom.base _ → V.IsInvertibleEdge (SSet.yonedaEquiv (lift (SSet.const x)
            (lift (𝟙 _) (SSet.stdSimplex.isTerminalObj₀.from _ ≫ y) ≫ Squares.cell τ ≫
              Squares.diag (𝟙 D)) ≫ g)) := fun τ y hτ => by
        subst hτ
        exact hs x y
      have h := key _ y ((Category.assoc _ _ _).trans hz₀b)
      rwa [hy] at h
    refine (congrArg (IsCoCartesianEdge q) ((hface 0).trans ?_)).mpr
      (isCoCartesianEdge_of_isInvertibleEdge hq (Edge.mk' _) hi)
    rw [comp_lift_assoc, hx]
    rfl

/-- Pointed actions pull back along maps that keep the edges. -/
theorem IsPointedAction.comp {L L' : SSet.{u}} {N M : Set (L _⦋1⦌)} {N' M' : Set (L' _⦋1⦌)}
    {g : nerve SmallFamily.{u} ⊗ L ⟶ V} (hg : IsPointedAction q N M g) (f : L' ⟶ L)
    (hN : ∀ l ∈ N', f.app _ l ∈ N) (hM : ∀ l ∈ M', f.app _ l ∈ M) :
    IsPointedAction q N' M' (nerve SmallFamily.{u} ◁ f ≫ g) :=
  ⟨fun a l hl ha => hg.1 a (f.app _ l) (hN l hl) ha,
    fun x hx l hl => hg.2 x hx (f.app _ l) (hM l hl)⟩

/-- Invertible edges lie over inert ones. -/
theorem isCoCartesianEdge_app_of_isInvertibleEdge [Quasicategory E] (hp : InnerFibration p)
    (t₀ : D ⟶ E) {a : D _⦋1⦌} (ha : D.IsInvertibleEdge a) : IsCoCartesianEdge p (t₀.app _ a) :=
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  isCoCartesianEdge_of_isInvertibleEdge hp (Edge.mk' _)
    (InfinityCat.LocalizationExistence.isInvertibleEdge_app t₀ ha)

/-- **A pointed action on arrows is one on the slice under each object.** -/
theorem isPointedAction_cellArrows [Quasicategory E] (hp : InnerFibration p)
    (σ : (Δ[0] : SSet.{u}) ⟶ D) {g : nerve SmallFamily.{u} ⊗ arrowsFrom (𝟙 D) ⟶ V}
    (hg : IsPointedAction q (inertArrows p t₀) (invertibleStarts D) g) :
    IsPointedAction q (inertOver p (altSlice.forget (σ ≫ 𝟙 D) ≫ t₀)) Set.univ
      (nerve SmallFamily.{u} ◁ cellArrows (𝟙 D) σ ≫ g) := by
  have hdeg : ∀ l : (cells (𝟙 D) σ) _⦋1⦌,
      D.IsInvertibleEdge ((cellArrows (𝟙 D) σ ≫ arrowsFrom.base (𝟙 D)).app _ l) := fun l => by
    rw [Squares.cellArrows_base]
    exact InfinityCat.LocalizationExistence.isInvertibleEdge_app σ
      ⟨(Edge.InvStruct.invStructId (stdSimplex.obj₀Equiv.symm (0 : Fin 1))).ofEq
        (SSet.stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _)⟩
  refine hg.comp _ (fun l hl => ⟨isCoCartesianEdge_app_of_isInvertibleEdge hp t₀ (hdeg l), ?_⟩)
    fun l _ => hdeg l
  refine (congrArg (IsCoCartesianEdge p) ?_).mpr hl
  rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, ← Category.assoc, Squares.cellArrows_π]

/-- Pointed actions over a composite, as a class of families. -/
theorem pointedActions_comp {L : SSet.{u}} (t : L ⟶ D) (N M : Set (L _⦋1⦌)) (B : E ⟶ V) :
    pointedActions p q (t ≫ t₀) N M B =
      classSections (nerve SmallFamily.{u} ◁ t₀ ≫ smashProj smallEnvelope p) q
        (nerveEquiv.symm smallModule.{u}) (t₀ ≫ B) t (IsPointedAction q N M) := by
  simp only [pointedActions, classSections, MonoidalCategory.whiskerLeft_comp, Category.assoc]

/-- **A final pointed action on arrows from final ones on the slices.** -/
theorem exists_final_pointedActions [Quasicategory D] (hp : InnerFibration p)
    (hq : InnerFibration q) (B : E ⟶ V) (hB : B ≫ q = p)
    (z : ∀ σ : (Δ[0] : SSet.{u}) ⟶ D,
      (classSections (nerve SmallFamily.{u} ◁ t₀ ≫ smashProj smallEnvelope p) q
        (nerveEquiv.symm smallModule.{u}) (t₀ ≫ B) (altSlice.forget (σ ≫ 𝟙 D))
        (IsPointedAction q (inertOver p (altSlice.forget (σ ≫ 𝟙 D) ≫ t₀)) Set.univ) :
          SSet.{u}) _⦋0⦌)
    (hz : ∀ σ, IsStronglyFinal (z σ))
    (hpull : ∀ τ : (Δ[1] : SSet.{u}) ⟶ D, IsCoCartesianEdge p (SSet.yonedaEquiv (τ ≫ t₀)) →
      ∀ r : cells (𝟙 D) (vertexMap 1 ≫ τ) ⟶ cells (𝟙 D) τ,
      r ≫ cellsMap (𝟙 D) (vertexMap 1) rfl = 𝟙 _ →
      ∀ w : (classSections (nerve SmallFamily.{u} ◁ t₀ ≫ smashProj smallEnvelope p) q
          (nerveEquiv.symm smallModule.{u}) (t₀ ≫ B)
          (altSlice.forget ((vertexMap 1 ≫ τ) ≫ 𝟙 D))
          (IsPointedAction q (inertOver p (altSlice.forget ((vertexMap 1 ≫ τ) ≫ 𝟙 D) ≫ t₀))
            Set.univ) : SSet.{u}) _⦋0⦌,
        lift (𝟙 _) (SSet.const w) ≫ uncurry (Subcomplex.ι _) =
          nerve SmallFamily.{u} ◁ (r ≫ cellsMap (𝟙 D) (vertexMap 0) rfl) ≫
            lift (𝟙 _) (SSet.const (z (vertexMap 0 ≫ τ))) ≫ uncurry (Subcomplex.ι _) →
        IsStronglyFinal w) :
    ∃ y : (pointedActions p q (arrowsFrom.π (𝟙 D) ≫ t₀) (inertArrows p t₀) (invertibleStarts D)
        B : SSet.{u}) _⦋0⦌, IsStronglyFinal y ∧
      ∀ σ, nerve SmallFamily.{u} ◁ cellArrows (𝟙 D) σ ≫
          lift (𝟙 _) (SSet.const y) ≫ uncurry (Subcomplex.ι _) =
        lift (𝟙 _) (SSet.const (z σ)) ≫ uncurry (Subcomplex.ι _) := by
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have : Quasicategory E := quasicategory_of_innerFibration p
  have := hq
  rw [pointedActions_comp]
  let P := nerve SmallFamily.{u}
  have hB' : (t₀ ≫ B) ≫ q = lift (SSet.const (nerveEquiv.symm smallModule.{u})) (𝟙 D) ≫
      P ◁ t₀ ≫ smashProj smallEnvelope p := by
    rw [Category.assoc, hB, lift_whiskerLeft_assoc, Category.id_comp]
    conv_lhs => rw [← smallModule_comp_smashProj p]
    rw [comp_lift_assoc, Category.comp_id]
    refine congrArg (fun a => lift a t₀ ≫ smashProj smallEnvelope p) ?_
    exact comp_const _ _
  have htr : ∀ (σ σ' : (Δ[0] : SSet.{u}) ⟶ D) (e : cells (𝟙 D) σ ⟶ cells (𝟙 D) σ')
      (g : P ⊗ cells (𝟙 D) σ' ⟶ V),
      e ≫ altSlice.forget _ = altSlice.forget _ →
      g ≫ q = P ◁ altSlice.forget _ ≫ P ◁ t₀ ≫ smashProj smallEnvelope p →
      IsPointedAction q (inertOver p (altSlice.forget (σ' ≫ 𝟙 D) ≫ t₀)) Set.univ g →
      IsPointedAction q (inertOver p (altSlice.forget (σ ≫ 𝟙 D) ≫ t₀)) Set.univ (P ◁ e ≫ g) :=
    fun σ σ' e g he _ hg => hg.comp e (fun l hl => by
      refine (congrArg (IsCoCartesianEdge p) ?_).mpr hl
      rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, reassoc_of% he])
      fun _ _ => trivial
  exact Squares.exists_final_arrows (Pσ := fun (σ : (Δ[0] : SSet.{u}) ⟶ D) =>
      IsPointedAction q (inertOver p (altSlice.forget (σ ≫ 𝟙 D) ≫ t₀)) Set.univ)
    hB' htr (fun σ _ _ hg => isPointedAction_cellArrows hp σ hg) z hz fun g hgq hgm hgσ => by
      have hstart : ∀ l : (Δ[1] : SSet.{u}) ⟶ arrowsFrom (𝟙 D),
          IsCoCartesianEdge p (SSet.yonedaEquiv ((l ≫ arrowsFrom.base _) ≫ t₀)) → ∀ x y,
          V.IsInvertibleEdge (SSet.yonedaEquiv (lift (SSet.const x)
            (lift (𝟙 _) (SSet.stdSimplex.isTerminalObj₀.from _ ≫ y) ≫ Squares.cell _ ≫
              Squares.diag (𝟙 D)) ≫ g)) := fun l hl x y =>
        Squares.isInvertibleEdge_start _ htr z hz g hgq hgm hgσ (l ≫ arrowsFrom.base _)
          (hpull _ hl) x y
      have hcell : ∀ σ (a : P _⦋1⦌) (l : (cells (𝟙 D) σ) _⦋1⦌),
          g.app _ (a, (cellArrows (𝟙 D) σ).app _ l) =
            (lift (𝟙 _) (SSet.const (z σ)) ≫ uncurry (Subcomplex.ι _)).app _ (a, l) :=
        fun σ a l => (ConcreteCategory.congr_hom (NatTrans.congr_app (hgσ σ) _)
          ((a, l) : (P ⊗ cells (𝟙 D) σ) _⦋1⦌) :)
      refine ⟨fun a l hl ha => ?_, fun x hx l hl => ?_⟩
      · obtain ⟨l, rfl⟩ := SSet.yonedaEquiv.surjective l
        refine isCoCartesianEdge_app_of_start hq g a l (fun c hc => ?_) (hstart l ?_)
        · refine (congrArg (IsCoCartesianEdge q) (hcell _ a _)).mpr
            ((relativeSections_vertex (z _)).1.1 a _ ?_ ha)
          refine (congrArg (IsCoCartesianEdge p) ?_).mp hl.2
          change _ = (altSlice.forget _ ≫ t₀).app _ _
          rw [← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp, reassoc_of% hc]
        · refine (congrArg (IsCoCartesianEdge p) ?_).mp hl.1
          rw [← SSet.yonedaEquiv_comp, Category.assoc]
      · obtain ⟨l, rfl⟩ := SSet.yonedaEquiv.surjective l
        refine isCoCartesianEdge_app_of_start hq g _ l (fun c _ => ?_) (hstart l ?_)
        · exact (congrArg (IsCoCartesianEdge q) (hcell _ _ _)).mpr
            ((relativeSections_vertex (z _)).1.2 x hx _ trivial)
        · refine (congrArg (IsCoCartesianEdge p) ?_).mp
            (isCoCartesianEdge_app_of_isInvertibleEdge hp t₀ hl)
          rw [← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp]

end FieldTheoryResults.DefectTriple

end
