import Canon.Lemmas.DefectTQFT.VectorTheory.PlacedNetworks
import Canon.Lemmas.FurtherTheory.UnitColours.ConnectedValue
import Canon.Lemmas.TensorCat.FusionCoeffValues
import Canon.Lemmas.TensorCat.VecRibbon

/-!
# The Reshetikhin–Turaev numbers of vector spaces

The invariant of a connected closed 3-manifold with a ribbon graph coloured by vector spaces is the
contraction of the coupons of the graph: the manifold plays no role.

## Main results

* `RibbonGraphB.Diagram.IsPresentedBy.value_eq_contraction`: the value of a closed ribbon diagram.
* `DefectTQFT.eq_contraction_of_isGraphInvariant`: the invariant of a closed manifold.

This file contains auxiliary lemmas only.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB
open ReshetikhinTuraev (IsGraphInvariant surgeryFactor anomalyFactor)
open RibbonDiagramB.VectorSpaces CGP.ReversedRibbons
open scoped Manifold ContDiff

universe u

noncomputable section

variable {k : Type u} [Field k]

namespace RibbonDiagramB.VectorSpaces

theorem matrix_smul_id {X : Row k} (c : k) (a : Index X) : matrix (c • 𝟙 (obj X)) a a = c := by
  have h : matrix (c • 𝟙 (obj X)) = c • matrix (𝟙 (obj X)) :=
    map_smul (LinearMap.toMatrix (basis X) (basis X)) c (𝟙 (obj X) : obj X ⟶ obj X).hom.hom
  rw [h, matrix_id, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]

end RibbonDiagramB.VectorSpaces

namespace RibbonGraphB.Diagram

variable {Λ Λ' : Diagram (Boundary.empty : Boundary (FGModuleCat.{u} k)) Boundary.empty}

/-- **The value of a closed ribbon diagram** coloured by vector spaces is the contraction of its
coupons. -/
theorem IsPresentedBy.value_eq_contraction
    {E : RibbonDiagramB (FGModuleCat.{u} k) FreeMonoidalCategory.unit FreeMonoidalCategory.unit}
    (h : Λ.IsPresentedBy E) : value E () () = Λ.contraction := by
  obtain ⟨D, hD, hdef⟩ := h
  refine (drawnValue_eq_value E (D := D) hD () ()).symm.trans (.trans ?_ hdef.contraction_eq)
  rw [← value_network]
  exact congrArg _ (funext fun c => propext (iff_of_true ⟨rfl, rfl⟩ trivial))

variable {n : ℕ} {κ : Fin n → Fin Λ.graph.ribbons} {V : Fin n → FGModuleCat.{u} k}

/-- The points outside some annuli of a diagram. -/
theorem compl_annuli_eq (hκ : ∀ i, Λ.graph.annular (κ i) = true) :
    {p | ∀ i s, p ≠ Λ.strand (κ i) s} = (⋃ i, Λ.strand (κ i) '' Icc 0 1)ᶜ := by
  ext p
  simp only [mem_ofPred_eq, mem_compl_iff, mem_iUnion, not_exists]
  refine ⟨fun h i ⟨s, _, e⟩ => h i s e.symm, fun h i s e => h i ⟨Int.fract s,
    ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, ?_⟩⟩
  rw [e]
  simpa using (Λ.annular_periodic (κ i) (hκ i)).1.sub_zsmul_eq (x := s) ⌊s⌋

theorem IsRecolouring.image_fst_points (h : Λ.IsRecolouring κ V Λ') :
    Prod.fst '' Λ'.network.points = ⋃ r, Λ.strand r '' Icc 0 1 := by
  rw [← image_fst_points_network]
  simp only [network, image_image]
  rw [h.2]
  ext p
  constructor
  · rintro ⟨z, ⟨X, hX, -⟩, rfl⟩
    exact ⟨_, hX, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    by_cases hn : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, z.1 ≠ Λ.strand (κ i) s
    · exact ⟨z, ⟨_, hz, .inl ⟨hn, rfl⟩⟩, rfl⟩
    · push Not at hn
      obtain ⟨i, s, hs, e⟩ := hn
      exact ⟨(z.1, z.2.1, z.2.2.1, V i), ⟨_, hz, .inr ⟨i, s, hs, e, rfl⟩⟩, rfl⟩

theorem IsRecolouring.partFigure_eq (h : Λ.IsRecolouring κ V Λ') :
    partFigure Λ' {p | ∀ i s, p ≠ Λ.strand (κ i) s} =
      partFigure Λ {p | ∀ i s, p ≠ Λ.strand (κ i) s} := by
  refine Prod.ext (Set.ext fun z => ?_) h.1
  refine and_congr_left fun hn => ?_
  rw [h.2]
  constructor
  · rintro ⟨X, hX, ⟨-, rfl⟩ | ⟨i, s, -, e, -⟩⟩
    · exact hX
    · exact (hn i s e).elim
  · exact fun hz => ⟨_, hz, .inl ⟨fun i s _ => hn i s, rfl⟩⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ψ : ℝ × ℝ × ℝ → M}

theorem IsRecolouring.isPlacement (h : Λ.IsRecolouring κ V Λ') {N : Set (ℝ × ℝ × ℝ)}
    (hψ : IsPlacement I Λ N ψ) : IsPlacement I Λ' N ψ where
  plaque_mem c' q hq := by
    obtain ⟨c, hc⟩ : (unitSquare.domRestrict (Λ'.plaque c'), Arrow.mk (Λ'.colouring.coupon c')) ∈
        Λ.figure.2 := h.1 ▸ ⟨c', rfl⟩
    have e : Λ.plaque c q = Λ'.plaque c' q := congrFun (congrArg Prod.fst hc) ⟨q, hq⟩
    exact e ▸ hψ.plaque_mem c q hq
  injOn := hψ.injOn
  mdifferentiableAt := hψ.mdifferentiableAt
  injective_mfderiv := hψ.injective_mfderiv

/-- **Annuli coloured by lines do not count**: the contraction of the coupons is the value of the
network off these annuli. -/
theorem IsRecolouring.value_map_restrict [T2Space M] (h : Λ.IsRecolouring κ V Λ')
    (hκ : ∀ i, Λ.graph.annular (κ i) = true) (hV : ∀ i, Module.finrank k (V i) = 1)
    (hψ : IsPlacement I Λ {p | ∀ i s, p ≠ Λ.strand (κ i) s} ψ) :
    ((Λ'.network.restrict {p | ∀ i s, p ≠ Λ.strand (κ i) s}).map ψ).value (fun _ => True) =
      Λ'.contraction := by
  have hpts := h.image_fst_points
  have hsep : ∀ A : Set (ℝ × ℝ × ℝ), Prod.fst '' {z ∈ Λ'.network.points | z.1 ∈ A} =
      (⋃ r, Λ.strand r '' Icc 0 1) ∩ A := fun A => by
    rw [← hpts]
    exact image_inter_preimage Prod.fst _ A
  refine Λ'.value_map_restrict (h.isPlacement hψ) ?_ ?_ ?_
  · rw [hsep, compl_annuli_eq hκ]
    have : (⋃ r, Λ.strand r '' Icc 0 1) ∩ (⋃ i, Λ.strand (κ i) '' Icc 0 1)ᶜ =
        ⋃ r ∈ (range κ)ᶜ, Λ.strand r '' Icc 0 1 := by
      ext p
      simp only [mem_inter_iff, mem_iUnion, mem_compl_iff, exists_prop]
      refine ⟨fun ⟨⟨r, hr⟩, hn⟩ => ⟨r, fun ⟨i, e⟩ => hn ⟨i, e ▸ hr⟩, hr⟩,
        fun ⟨r, hr, hp⟩ => ⟨⟨r, hp⟩, fun ⟨i, hi⟩ => ?_⟩⟩
      exact disjoint_left.1 (Λ.disjoint_image_strand fun e => hr ⟨i, e.symm⟩) hp hi
    rw [this]
    exact (toFinite _).isClosed_biUnion fun r _ => Λ.isClosed_image_strand r
  · rw [show {z ∈ Λ'.network.points | z.1 ∉ {p | ∀ i s, p ≠ Λ.strand (κ i) s}} =
      {z ∈ Λ'.network.points | z.1 ∈ ({p | ∀ i s, p ≠ Λ.strand (κ i) s} : Set _)ᶜ} from rfl, hsep,
      compl_annuli_eq hκ, compl_compl]
    exact (isClosed_iUnion_of_finite fun r => Λ.isClosed_image_strand r).inter
      (isClosed_iUnion_of_finite fun i => Λ.isClosed_image_strand (κ i))
  · rintro _ ⟨z, hz, rfl⟩ hn
    rw [h.2] at hz
    obtain ⟨X, hX, ⟨hn', -⟩ | ⟨i, s, -, -, e⟩⟩ := hz
    · rw [compl_annuli_eq hκ] at hn
      refine (hn fun hp => ?_).elim
      obtain ⟨i, s, hs, e⟩ := mem_iUnion.1 hp
      exact hn' i s hs e.symm
    · exact (congrArg (fun V : FGModuleCat k => Module.finrank k V) e).trans (hV i)

end RibbonGraphB.Diagram

namespace DefectTQFT

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M}

/-- A drawing of a ribbon graph in a manifold has the same contraction as its network there. -/
theorem value_map_restrict_drawing [T2Space M]
    (P : InManifold.Drawing (FGModuleCat.{u} k) o) :
    ((P.diagram.network.restrict P.nhd).map P.chart).value (fun _ => True) =
      P.diagram.contraction := by
  have h : ∀ z ∈ P.diagram.network.points, z.1 ∈ P.nhd := by
    intro z hz
    refine P.support_subset_nhd (Or.inl ?_)
    rw [← Diagram.image_fst_points_network]
    exact mem_image_of_mem _ hz
  have h₀ : {z ∈ P.diagram.network.points | z.1 ∉ P.nhd} = ∅ :=
    eq_empty_of_forall_notMem fun z hz => hz.2 (h z hz.1)
  refine P.diagram.value_map_restrict (isPlacement_drawing P) ?_ ?_
    fun z hz hn => (hn (h z hz)).elim
  · rw [sep_eq_self_iff_mem_true.2 h, Diagram.image_fst_points_network]
    exact isClosed_iUnion_of_finite fun r => P.diagram.isClosed_image_strand r
  · rw [h₀, image_empty]
    exact isClosed_empty

/-- **The invariant of a connected closed manifold with a ribbon graph coloured by vector spaces**
is the contraction of the coupons of the graph. -/
theorem eq_contraction_of_isGraphInvariant [T2Space M]
    (P : InManifold.Drawing (FGModuleCat.{u} k) o) {n : ℤ} {z : k}
    (hz : IsGraphInvariant k (Iso.refl (𝟭 (FGModuleCat.{u} k))) 1 P.graph n z) :
    z = P.diagram.contraction := by
  obtain ⟨⟨hmod, -⟩, -, hfin, m, L, Tb, φ, Λ, κ, F, hP, hF, rfl⟩ := hz
  have hp := hmod.1
  have hκ := fun i => (hP.2.2.1 i).1
  have hval : ∀ col, F col = P.diagram.contraction := fun col => by
    obtain ⟨Λ', G, hre, hG, he⟩ := hF col
    have h₁ : F col = value G () () := by
      rw [value, he]
      exact (matrix_smul_id (X := .unit) (F col) ()).symm
    rw [h₁, hG.value_eq_contraction, ← value_map_restrict_drawing, ← hre.value_map_restrict hκ
      (fun i => TensorCat.fgModuleCat_finrank_simpleClass_out k _)
      (isPlacement_isSurgeryPresentation hP)]
    refine congrArg (fun N : Network k M => N.value fun _ => True) ?_
    exact Diagram.map_network_congr (hre.isPlacement (isPlacement_isSurgeryPresentation hP))
      (isPlacement_drawing P) ((congrArg _ hre.partFigure_eq).trans
        (hP.2.2.2.symm.trans (figure_graph_eq P)))
  have hC : ∀ X : FGModuleCat.{u} k, Simple X → Nonempty (X ≅ 𝟙_ (FGModuleCat.{u} k)) :=
    fun X _ => TensorCat.fgModuleCat_simple_iso_unit k X
  let _ := TensorCat.fgModuleCatSimpleClassUnique k
  have hsum : ∑ col : Fin m → TensorCat.SimpleClass (FGModuleCat.{u} k),
      (∏ j, TensorCat.ribbonScalarDim k (Iso.refl (𝟭 (FGModuleCat.{u} k))) (col j).out) * F col =
        P.diagram.contraction := by
    rw [Fintype.sum_unique, hval, Finset.prod_eq_one fun j _ =>
      FurtherTheory.UnitColours.ribbonScalarDim_out hp hC _, one_mul]
  rw [hsum]
  simp [anomalyFactor, surgeryFactor, FurtherTheory.UnitColours.gaussSum_eq_one hp hC]

end DefectTQFT

end
