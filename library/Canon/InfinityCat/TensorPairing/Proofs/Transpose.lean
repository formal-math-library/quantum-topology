import Canon.InfinityCat.TensorPairing.Proofs.UniversalArrows
import Canon.Lemmas.InfinityCat.SectionEdges
import Canon.Lemmas.InfinityCat.UniversalArrowEdges
import Canon.Lemmas.InfinityCat.UniversalArrowIso

/-!
# Transposing transformations over a base along an adjunction

Let `F ⊣ G` be an adjunction over a base and `κ : f ⟶ g ≫ G` a transformation over it.  Then
there is a transformation `ψ : f ≫ F ⟶ g` over the base whose composite with the unit is `κ`,
and it is invertible as soon as the components of `κ` are universal arrows to `G`.

## Main results

* `InfinityCat.Adjunction.IsOver.exists_transposeEdge`: the transpose of any transformation.
* `InfinityCat.Adjunction.IsOver.exists_universal_comp_transpose`: its components.
* `InfinityCat.Adjunction.IsOver.exists_transpose`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite

namespace InfinityCat

open SSet.Truncated (HomotopyCategory)

variable {B Z : SSet.{u}} {M₀ N₀ : SSet.QCat.{u}} {m₀ : M₀.obj ⟶ B} {n₀ : N₀.obj ⟶ B}
  {F : M₀ ⟶ N₀} {G : N₀ ⟶ M₀} {adj : Adjunction F G} {mZ : Z ⟶ B}

/-- The transpose of a transformation over the base along an adjunction over it: a transformation
whose composite with the unit is the given one. -/
theorem Adjunction.IsOver.exists_transposeEdge [InnerFibration m₀] [InnerFibration n₀]
    [Quasicategory B] (hadj : adj.IsOver m₀ n₀)
    {x : (sectionsWith m₀ mZ (fun _ => True) : SSet.{u}) _⦋0⦌}
    {y : (sectionsWith n₀ mZ (fun _ => True) : SSet.{u}) _⦋0⦌}
    (κ : Edge x ((sectionsPostcomposition (Q := fun _ => True) hadj.2.1
      (fun _ _ _ => trivial)).app _ y)) :
    ∃ (n : Edge x ((sectionsPostcomposition (Q := fun _ => True) hadj.2.1
          (fun _ _ _ => trivial)).app _ ((sectionsPostcomposition (Q := fun _ => True) hadj.1
            (fun _ _ _ => trivial)).app _ x)))
      (ψ : Edge ((sectionsPostcomposition (Q := fun _ => True) hadj.1
          (fun _ _ _ => trivial)).app _ x) y),
      edgeFamily n = ((homVertexEquiv Z M₀.obj).symm x.1 ▷ Δ[1]) ≫ adj.unit ∧
      HomotopyCategory.homMk n.toTruncated ≫
          HomotopyCategory.homMk (ψ.map (sectionsPostcomposition (Q := fun _ => True) hadj.2.1
            (fun _ _ _ => trivial))).toTruncated =
        HomotopyCategory.homMk κ.toTruncated := by
  have : Quasicategory M₀.obj := M₀.property
  have : Quasicategory N₀.obj := N₀.property
  obtain ⟨hFb, hGb, hηb, hεb, -, τ, hτb, hτ₂, hτ₀, hτ₁⟩ := id hadj
  let postF : (sectionsWith m₀ mZ (fun _ => True) : SSet.{u}) ⟶
      (sectionsWith n₀ mZ (fun _ => True) : SSet.{u}) :=
    sectionsPostcomposition (Q := fun _ => True) hadj.1 fun _ _ _ => trivial
  let postG : (sectionsWith n₀ mZ (fun _ => True) : SSet.{u}) ⟶
      (sectionsWith m₀ mZ (fun _ => True) : SSet.{u}) :=
    sectionsPostcomposition (Q := fun _ => True) hadj.2.1 fun _ _ _ => trivial
  let f := (homVertexEquiv Z M₀.obj).symm x.1
  let g := (homVertexEquiv Z N₀.obj).symm y.1
  have hf : f ≫ m₀ = mZ := (sectionsWith_vertex x).1
  have hg : g ≫ n₀ = mZ := (sectionsWith_vertex y).1
  have hF : ∀ v, (homVertexEquiv Z N₀.obj).symm (postF.app _ v).1 =
      (homVertexEquiv Z M₀.obj).symm v.1 ≫ F.hom :=
    homVertexEquiv_symm_sectionsPostcomposition hadj.1 _
  have hG : ∀ v, (homVertexEquiv Z M₀.obj).symm (postG.app _ v).1 =
      (homVertexEquiv Z N₀.obj).symm v.1 ≫ G.hom :=
    homVertexEquiv_symm_sectionsPostcomposition hadj.2.1 _
  obtain ⟨n, hn⟩ := exists_sectionEdge (x := x) (y := postG.app _ (postF.app _ x))
    ((f ▷ Δ[1]) ≫ adj.unit) (by rw [Category.assoc, hηb, whiskerRight_fst_assoc, hf])
    (by rw [ι₀_comp_assoc, adj.ι₀_unit, Category.comp_id])
    (by rw [ι₁_comp_assoc, adj.ι₁_unit, hG, hF, Category.assoc])
  obtain ⟨ε, hε⟩ := exists_sectionEdge (x := postF.app _ (postG.app _ y)) (y := y)
    ((g ▷ Δ[1]) ≫ adj.counit) (by rw [Category.assoc, hεb, whiskerRight_fst_assoc, hg])
    (by rw [ι₀_comp_assoc, adj.ι₀_counit, hF, hG, Category.assoc])
    (by rw [ι₁_comp_assoc, adj.ι₁_counit, Category.comp_id])
  obtain ⟨n', hn'⟩ := exists_sectionEdge (x := postG.app _ y)
    (y := postG.app _ (postF.app _ (postG.app _ y)))
    (((g ≫ G.hom) ▷ Δ[1]) ≫ adj.unit)
    (by rw [Category.assoc, hηb, whiskerRight_fst_assoc, Category.assoc, hGb, hg])
    (by rw [ι₀_comp_assoc, adj.ι₀_unit, Category.comp_id, hG])
    (by rw [ι₁_comp_assoc, adj.ι₁_unit, hG, hF, hG, Category.assoc, Category.assoc,
      Category.assoc])
  let DN : SSet.{u} := sectionsWith n₀ mZ fun _ => True
  have : Quasicategory DN := inferInstanceAs (Quasicategory (sectionsWith n₀ mZ _ : SSet.{u}))
  let a := HomotopyCategory.homMk (κ.map postF).toTruncated
  let b := HomotopyCategory.homMk ε.toTruncated
  obtain ⟨ψ, hψ⟩ := TwoCells.exists_homMk_eq (a ≫ b)
  -- the square of `κ` and the unit
  have hsq : HomotopyCategory.homMk κ.toTruncated ≫ HomotopyCategory.homMk n'.toTruncated =
      HomotopyCategory.homMk n.toTruncated ≫
        HomotopyCategory.homMk ((κ.map postF).map postG).toTruncated := by
    refine homMk_comp_eq_of_transformation hηb κ ?_ ?_ hn ?_
    · rw [adj.ι₀_unit, Category.comp_id]
    · rw [edgeFamily_map_sectionsPostcomposition, edgeFamily_map_sectionsPostcomposition,
        adj.ι₁_unit, Category.assoc]
    · rw [hn', hG]
  -- a triangle identity
  have htri : HomotopyCategory.homMk n'.toTruncated ≫
      HomotopyCategory.homMk (ε.map postG).toTruncated =
        HomotopyCategory.homMk (Edge.id (postG.app _ y)).toTruncated := by
    refine homMk_comp_eq_of_prism ((g ▷ Δ[2]) ≫ τ)
      (by rw [Category.assoc, hτb, whiskerRight_fst_assoc, hg]) ?_ ?_ ?_
    · rw [whisker_exchange_assoc, hτ₂, hn', comp_whiskerRight, Category.assoc]
    · rw [whisker_exchange_assoc, hτ₀, edgeFamily_map_sectionsPostcomposition, hε, Category.assoc]
    · rw [whisker_exchange_assoc, hτ₁, edgeFamily_id, hG, whiskerRight_fst_assoc]
  have hmap : HomotopyCategory.homMk ((κ.map postF).map postG).toTruncated ≫
      HomotopyCategory.homMk (ε.map postG).toTruncated =
        HomotopyCategory.homMk (ψ.map postG).toTruncated := by
    obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff (κ.map postF) ε ψ).2 hψ.symm
    exact (TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨s.map postG⟩
  have heq : HomotopyCategory.homMk n.toTruncated ≫
      HomotopyCategory.homMk (ψ.map postG).toTruncated =
        HomotopyCategory.homMk κ.toTruncated := by
    rw [← hmap, ← Category.assoc, ← hsq, Category.assoc, htri]
    exact (congrArg (_ ≫ ·) (HomotopyCategory.homMk_id _)).trans (Category.comp_id _)
  exact ⟨n, ψ, hn, heq⟩

/-- At a vertex the transformation is the composite of a universal arrow, the component of the
unit, with the image of the component of the transpose. -/
theorem Adjunction.IsOver.exists_universal_comp_transpose [InnerFibration m₀] [InnerFibration n₀]
    (hadj : adj.IsOver m₀ n₀)
    {x : (sectionsWith m₀ mZ (fun _ => True) : SSet.{u}) _⦋0⦌}
    {y : (sectionsWith n₀ mZ (fun _ => True) : SSet.{u}) _⦋0⦌}
    {κ : Edge x ((sectionsPostcomposition (Q := fun _ => True) hadj.2.1
      (fun _ _ _ => trivial)).app _ y)}
    {n : Edge x ((sectionsPostcomposition (Q := fun _ => True) hadj.2.1
      (fun _ _ _ => trivial)).app _ ((sectionsPostcomposition (Q := fun _ => True) hadj.1
        (fun _ _ _ => trivial)).app _ x))}
    {ψ : Edge ((sectionsPostcomposition (Q := fun _ => True) hadj.1
      (fun _ _ _ => trivial)).app _ x) y}
    (hn : edgeFamily n = ((homVertexEquiv Z M₀.obj).symm x.1 ▷ Δ[1]) ≫ adj.unit)
    (heq : HomotopyCategory.homMk n.toTruncated ≫
        HomotopyCategory.homMk (ψ.map (sectionsPostcomposition (Q := fun _ => True) hadj.2.1
          (fun _ _ _ => trivial))).toTruncated =
      HomotopyCategory.homMk κ.toTruncated)
    (z : Z _⦋0⦌) (e : Edge (((homVertexEquiv Z M₀.obj).symm x.1).app _ z)
      (G.hom.app _ (((homVertexEquiv Z N₀.obj).symm y.1).app _ z)))
    (he : e.edge = (edgeComponent κ z).edge) :
    ∃ (u : Edge (((homVertexEquiv Z M₀.obj).symm x.1).app _ z)
        (G.hom.app _ (F.hom.app _ (((homVertexEquiv Z M₀.obj).symm x.1).app _ z))))
      (p : Edge (F.hom.app _ (((homVertexEquiv Z M₀.obj).symm x.1).app _ z))
        (((homVertexEquiv Z N₀.obj).symm y.1).app _ z)),
      IsUniversalArrow G.hom u ∧ p.edge = (edgeComponent ψ z).edge ∧
        HomotopyCategory.homMk u.toTruncated ≫ HomotopyCategory.homMk (p.map G.hom).toTruncated =
          HomotopyCategory.homMk e.toTruncated := by
  have : Quasicategory M₀.obj := M₀.property
  let postF : (sectionsWith m₀ mZ (fun _ => True) : SSet.{u}) ⟶
      (sectionsWith n₀ mZ (fun _ => True) : SSet.{u}) :=
    sectionsPostcomposition (Q := fun _ => True) hadj.1 fun _ _ _ => trivial
  let postG : (sectionsWith n₀ mZ (fun _ => True) : SSet.{u}) ⟶
      (sectionsWith m₀ mZ (fun _ => True) : SSet.{u}) :=
    sectionsPostcomposition (Q := fun _ => True) hadj.2.1 fun _ _ _ => trivial
  let f := (homVertexEquiv Z M₀.obj).symm x.1
  let g := (homVertexEquiv Z N₀.obj).symm y.1
  have hF : ∀ v, (homVertexEquiv Z N₀.obj).symm (postF.app _ v).1 =
      (homVertexEquiv Z M₀.obj).symm v.1 ≫ F.hom :=
    homVertexEquiv_symm_sectionsPostcomposition hadj.1 _
  have hG : ∀ v, (homVertexEquiv Z M₀.obj).symm (postG.app _ v).1 =
      (homVertexEquiv Z N₀.obj).symm v.1 ≫ G.hom :=
    homVertexEquiv_symm_sectionsPostcomposition hadj.2.1 _
  obtain ⟨u, hu, huniv⟩ := adj.isUnitTransformation.2.2 (f.app _ z)
  let p : Edge (F.hom.app _ (f.app _ z)) (g.app _ z) :=
    Edge.mk (edgeComponent ψ z).edge
      ((edgeComponent ψ z).src_eq.trans (congrArg (fun φ => φ.app (Opposite.op ⦋0⦌) z) (hF x)))
      (edgeComponent ψ z).tgt_eq
  have hp : (p.map G.hom).edge = (edgeComponent (ψ.map postG) z).edge := by
    change G.hom.app _ (SSet.yonedaEquiv _) = SSet.yonedaEquiv _
    rw [← SSet.yonedaEquiv_comp, edgeFamily_map_sectionsPostcomposition, Category.assoc]
  have hue : (edgeComponent n z).edge = u.edge := by
    rw [hu]
    change SSet.yonedaEquiv _ = _
    rw [hn, ← Category.assoc]
    refine congrArg (fun φ => SSet.yonedaEquiv (φ ≫ adj.unit))
      (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) <;> simp [f]
  have hc := homMk_edgeComponent_comp heq z
  have hcomp : HomotopyCategory.homMk u.toTruncated ≫
      HomotopyCategory.homMk (p.map G.hom).toTruncated = HomotopyCategory.homMk e.toTruncated := by
    refine ((homMk_comp_eq_of_edge_eq (a₁ := u) (b₁ := p.map G.hom) (c₁ := e)
      (d₁ := Edge.id (G.hom.app _ (g.app _ z)))
      (c := edgeComponent κ z) (d := Edge.id _) ?_ hue.symm hp he ?_)).trans ?_
    · rw [hc]
      exact ((congrArg (_ ≫ ·) (HomotopyCategory.homMk_id _)).trans (Category.comp_id _)).symm
    · rw [Edge.id_edge, Edge.id_edge]
      exact congrArg (M₀.obj.σ 0) (congrArg (fun φ => φ.app (Opposite.op ⦋0⦌) z) (hG y)).symm
    · exact (congrArg (_ ≫ ·) (HomotopyCategory.homMk_id _)).trans (Category.comp_id _)
  exact ⟨u, p, huniv, rfl, hcomp⟩

/-- **The transpose** of a transformation over the base along an adjunction over it, invertible
when the components of the transformation are universal arrows to the right adjoint. -/
theorem Adjunction.IsOver.exists_transpose [InnerFibration m₀] [InnerFibration n₀]
    [Quasicategory B] (hadj : adj.IsOver m₀ n₀)
    {x : (sectionsWith m₀ mZ (fun _ => True) : SSet.{u}) _⦋0⦌}
    {y : (sectionsWith n₀ mZ (fun _ => True) : SSet.{u}) _⦋0⦌}
    (κ : Edge x ((sectionsPostcomposition (Q := fun _ => True) hadj.2.1
      (fun _ _ _ => trivial)).app _ y))
    (hκ : ∀ (z : Z _⦋0⦌) (e : Edge (((homVertexEquiv Z M₀.obj).symm x.1).app _ z)
        (G.hom.app _ (((homVertexEquiv Z N₀.obj).symm y.1).app _ z))),
      e.edge = (edgeComponent κ z).edge → IsUniversalArrow G.hom e) :
    ∃ (n : Edge x ((sectionsPostcomposition (Q := fun _ => True) hadj.2.1
          (fun _ _ _ => trivial)).app _ ((sectionsPostcomposition (Q := fun _ => True) hadj.1
            (fun _ _ _ => trivial)).app _ x)))
      (ψ : Edge ((sectionsPostcomposition (Q := fun _ => True) hadj.1
          (fun _ _ _ => trivial)).app _ x) y),
      edgeFamily n = ((homVertexEquiv Z M₀.obj).symm x.1 ▷ Δ[1]) ≫ adj.unit ∧
      IsInvertibleTransformation (edgeFamily ψ) ∧
      HomotopyCategory.homMk n.toTruncated ≫
          HomotopyCategory.homMk (ψ.map (sectionsPostcomposition (Q := fun _ => True) hadj.2.1
            (fun _ _ _ => trivial))).toTruncated =
        HomotopyCategory.homMk κ.toTruncated := by
  have : Quasicategory M₀.obj := M₀.property
  have : Quasicategory N₀.obj := N₀.property
  obtain ⟨n, ψ, hn, heq⟩ := hadj.exists_transposeEdge κ
  refine ⟨n, ψ, hn, fun z => ?_, heq⟩
  -- at a vertex both the unit and `κ` are universal
  let e : Edge (((homVertexEquiv Z M₀.obj).symm x.1).app _ z)
      (G.hom.app _ (((homVertexEquiv Z N₀.obj).symm y.1).app _ z)) :=
    Edge.mk (edgeComponent κ z).edge (edgeComponent κ z).src_eq
      ((edgeComponent κ z).tgt_eq.trans (congrArg (fun φ => φ.app (Opposite.op ⦋0⦌) z)
        (homVertexEquiv_symm_sectionsPostcomposition hadj.2.1 _ y)))
  obtain ⟨u, p, huniv, hp, hcomp⟩ := hadj.exists_universal_comp_transpose hn heq z e rfl
  obtain ⟨γ, hγ, hγe⟩ := IsUniversalArrow.exists_iso huniv (hκ z e rfl)
  have hpγ := IsUniversalArrow.homotopic huniv (g₁ := p) (g₂ := γ) (f := e)
    ((TwoCells.nonempty_compStruct_iff _ _ _).2 hcomp)
    ((TwoCells.nonempty_compStruct_iff _ _ _).2 hγe)
  refine isInvertibleEdge_of_edge_eq (f := p) hp ((isInvertibleEdge_iff_isIso_class p).2 ?_)
  rw [hpγ]
  exact hγ

end InfinityCat
