/-
A parallel strand inserted beside a projective strand of a filling.
-/
import Canon.DGGPR.Proofs.Local.StrandCube
import Canon.DGGPR.Proofs.Local.VariationExistence
import Canon.DGGPR.Proofs.Local.VectorLinearity
import Canon.DGGPR.Proofs.Spanning.StrandAt

/-!
# Inserting a strand

A projective strand `A` of a filling is replaced in a cube by two coupons `A → A ⊗ G → A` whose
composite is the identity.  The value in every closing and so the vector stay the same, and the
component has then a strand of colour `G`.

## Main results

* `DGGPR.Spanning.exists_vector_eq_hasStrandAt`.
-/

open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory RibbonGraphB DGGPR.Universal Canon.SpinTQFT Set

noncomputable section

universe w v u

namespace DGGPR.Spanning

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The strand of colour `A` split by `f` into strands `A` and `G` and joined again by `g`. -/
def splitStrand {A G : C} (f : A ⟶ A ⊗ G) (g : A ⊗ G ⟶ A) :
    RibbonDiagramB C (.of (A, true)) (.of (A, true)) :=
  (RibbonDiagramB.coupon (.of (A, true))
      ((FreeMonoidalCategory.of (A, true)).tensor (.of (G, true))) f).comp
    (RibbonDiagramB.coupon ((FreeMonoidalCategory.of (A, true)).tensor (.of (G, true)))
      (.of (A, true)) g)

/-- The split strand has a point of colour `G` in the slab of the column. -/
theorem exists_mem_columnFigure_splitStrand {A G : C} (f : A ⟶ A ⊗ G) (g : A ⊗ G ⟶ A) :
    ∃ z ∈ (columnFigure (splitStrand f g)).1, z.2.2.2 = G := by
  set m : Block := Block.rHalf.comp Block.one
  set q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C :=
    (RibbonDiagramB.leg false (m.app (1 / 2, 1 / 2)).2 0,
      (1 * outward true) • deriv (RibbonDiagramB.leg false (m.app (1 / 2, 1 / 2)).2) 0,
      (1 : ℝ) • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) +
        (0 : ℝ) • deriv (RibbonDiagramB.leg false (m.app (1 / 2, 1 / 2)).2) 0, G)
  refine ⟨(squeeze true q.1, fderiv ℝ (squeeze true) q.1 q.2.1,
    fderiv ℝ (squeeze true) q.1 q.2.2.1, G), ⟨?_, ?_⟩, rfl⟩
  · refine Or.inl (Or.inr (Or.inr (mem_image_of_mem _ (?_ : q ∈ _))))
    simp only [RibbonDiagramB.figure, RibbonDiagramB.places, RibbonDiagramB.ends]
    refine Or.inl (Or.inl ?_)
    simp only [Prod.fst_iSup, iSup_eq_iUnion, mem_iUnion]
    exact ⟨(m, (G, true)), by simp [m], 0, left_mem_Icc.2 zero_le_one, 1, one_pos, 1, one_pos, 0,
      rfl⟩
  · simp [q, m, squeeze, RibbonDiagramB.leg, columnSlab, unitSquare, level, Block.rHalf,
      Block.rect, Block.app]
    rw [smoothStep_of_le (by norm_num) (by norm_num)]
    norm_num

variable [BraidedCategory C] {L : CobordismLaws C} {k : Type w} [Field k] (θ : 𝟭 C ≅ 𝟭 C)
  {Z : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
    DecoratedSurface.empty → k}
  (hcongr : ∀ X X' : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
    DecoratedSurface.empty, X.IsAdmissible → X'.IsAdmissible → X.IsDiffeomorphic X' → Z X = Z X')

/-- **Inserting a strand.** When every projective object splits off from its product with `G`
and the values of closed families see only the evaluations, every filling has the vector of one
with a strand of colour `G` in a given component. -/
theorem exists_vector_eq_hasStrandAt {G : C}
    (hsplit : ∀ A : C, Projective A → ∃ (f : A ⟶ A ⊗ G) (g : A ⊗ G ⟶ A), f ≫ g = 𝟙 A)
    (hclosed : ∀ (A : C), Projective A → ∀ (E : Fin 2 → RibbonDiagramB C (.of (A, true))
      (.of (A, true))), RibbonDiagramB.eval θ (E 0) = RibbonDiagramB.eval θ (E 1) →
      ∀ V : Fin 2 → DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
        DecoratedSurface.empty, IsCubeFamily V E → (∀ i, (V i).IsAdmissible) →
          Z (V 0) = Z (V 1))
    (T : Cob L) (W : DecoratedCobordism DecoratedSurface.empty T.surface) (hW : W.IsAdmissible)
    (y : T.surface.surface.carrier) :
    ∃ (W' : DecoratedCobordism DecoratedSurface.empty T.surface) (hW' : W'.IsAdmissible)
      (a : k), Space.vector (value hcongr) (Cob.homMk (S := 𝟙_ (Cob L)) W hW) =
        a • Space.vector (value hcongr) (Cob.homMk (S := 𝟙_ (Cob L)) W' hW') ∧
      W'.HasStrandAt G y := by
  obtain ⟨P, hP, h, ρ, s, hs, hy, rfl⟩ := DecoratedCobordism.exists_hasStrandAt hW y
  obtain ⟨f, g, hfg⟩ := hsplit _ hP
  obtain ⟨χ, U, rest, hcube, hcol⟩ := exists_isCubeFamilyIn_strand W h ρ hs
  obtain ⟨V, hV, hVa⟩ :=
    exists_isCubeFamilyIn_of_id hcube fun _ : Unit => splitStrand f g
  have hfam : IsCubeFamilyIn (fun i : Fin 2 => (![none, some ()] i).elim W V)
      (fun i : Fin 2 => (![none, some ()] i).elim (RibbonDiagramB.id _) fun _ => splitStrand f g)
      W.toBordismB χ U rest W.weight :=
    ⟨hV.isOpen, hV.column_subset, hV.contMDiffOn, hV.injOn, hV.preservesAt, hV.rest_ribbons,
      hV.rest_coupons, fun i => hV.member _⟩
  refine ⟨V (), hVa () hW, 1, ?_, ?_⟩
  · rw [one_smul]
    exact IsCubeFamily.vector_eq hcongr ⟨_, χ, U, rest, _, hfam⟩ (fun i => by
      fin_cases i
      exacts [hW, hVa () hW]) (hclosed _ hP _ hfg.symm)
  have hm : IsCubeFamilyIn (fun _ : Unit => V ()) (fun _ => splitStrand f g) W.toBordismB χ U rest
      W.weight :=
    ⟨hV.isOpen, hV.column_subset, hV.contMDiffOn, hV.injOn, hV.preservesAt, hV.rest_ribbons,
      hV.rest_coupons, fun _ => hV.member (some ())⟩
  obtain ⟨ψ, hψ, -, hfig⟩ := hm.member ()
  obtain ⟨z, hz, hzG⟩ := exists_mem_columnFigure_splitStrand f g
  have hzin : pushPoint χ z ∈ ((V ()).graph.figure.map ψ).1 :=
    hfig.ge.1 (Or.inr (mem_image_of_mem _ hz))
  obtain ⟨w, hw, hwz⟩ := hzin
  obtain ⟨h', ρ', s', hs', hmem, hG⟩ := (V ()).graph.exists_strand_of_mem_figure hw
  refine ⟨h', ρ', s', hs', ?_, hG.trans ((congrArg (fun z => z.2.2.2) hwz).trans hzG)⟩
  have hpt : ψ w.1 = χ z.1 := congrArg Sigma.fst hwz
  have hcolcc : χ '' column ⊆ connectedComponent (W.toBordismB.outEnd y) := by
    obtain ⟨p, hp, hpe⟩ := hcol
    rw [connectedComponent_eq (hpe ▸ hy), hpe]
    refine (isPreconnected_column.image χ
      (hV.contMDiffOn.continuousOn.mono hV.column_subset)).subset_connectedComponent ?_
    exact ⟨p, hp, hpe⟩
  have hwy : w.1 ∈ connectedComponent ((V ()).toBordismB.outEnd y) := by
    have hz1 : χ z.1 ∈ connectedComponent (ψ ((V ()).toBordismB.outEnd y)) := by
      rw [hψ.apply_outEnd]
      exact hcolcc (mem_image_of_mem χ (columnSlab_subset_column hz.2))
    have := ψ.symm.continuous.image_connectedComponent_subset _ (mem_image_of_mem _ hz1)
    rwa [← hpt, ψ.symm_apply_apply, ψ.symm_apply_apply] at this
  rwa [connectedComponent_eq hwy]

end DGGPR.Spanning

end
