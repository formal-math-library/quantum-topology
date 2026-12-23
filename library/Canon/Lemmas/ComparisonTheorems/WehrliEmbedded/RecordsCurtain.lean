/-
The curtain over a curve is recorded by the identity.
-/
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.SurfacePieces
import Canon.Lemmas.Surface.CircleCap
import Canon.Lemmas.Surface.PlanarType

/-!
# The record of a curtain

The curtain over a curve in the disc is the product of the curve with the interval.  Its components
are discs over the arcs of the curve and annuli over its circles.

## Main results

* `ComparisonTheorems.WehrliEmbedded.records_curtain`: the curtain is recorded by the identity.
-/

open Set Metric Topology Jordan BarNatan BarNatan.CylinderCobordism BarNatan.EmbeddedCob3 FurtherNotions

namespace ComparisonTheorems.WehrliEmbedded

/-- The square is a disc. -/
theorem isOfType_square : Surface.IsOfType ↥(Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) 0 1 0 := by
  let L : (ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) := ContinuousLinearEquiv.ofFinrankEq (by simp)
  refine (Surface.isOfType_of_convex (K := L '' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (((convex_Icc 0 1).prod (convex_Icc 0 1)).linear_image L.toLinearMap)
    ((isCompact_Icc.prod isCompact_Icc).image L.continuous) ?_).of_homeomorph
    (L.toHomeomorph.image _).symm
  have h := (L.toHomeomorph.image_interior (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)).symm
  refine h ▸ Set.Nonempty.image _ ⟨(1 / 2, 1 / 2), ?_⟩
  rw [interior_prod_eq, interior_Icc]
  norm_num

/-- The product of an arc with the interval is a disc. -/
theorem isOfType_prod_of_isArc {A : Set ℂ} {a b : ℂ} (hA : IsArc A a b) :
    Surface.IsOfType ↥(A ×ˢ Icc (0 : ℝ) 1) 0 1 0 := by
  obtain ⟨f, hf, hfi, rfl, -, -⟩ := hA
  have he : IsEmbedding fun t : Icc (0 : ℝ) 1 => f t :=
    (Continuous.isClosedEmbedding (continuousOn_iff_continuous_domRestrict.1 hf) fun s t h =>
      Subtype.ext (hfi s.2 t.2 h)).isEmbedding
  let e : Icc (0 : ℝ) 1 ≃ₜ ↥(f '' Icc 0 1) := he.toHomeomorph.trans
    (Homeomorph.setCongr (by ext z; simp))
  exact isOfType_square.of_homeomorph (((Homeomorph.Set.prod _ _).trans
    (e.prodCongr (Homeomorph.refl _))).trans (Homeomorph.Set.prod _ _).symm)

/-- The product of a Jordan curve with the interval is an annulus. -/
theorem isOfType_prod_of_isJordanCurve {A : Set ℂ} (hA : IsJordanCurve A) :
    Surface.IsOfType ↥(A ×ˢ Icc (0 : ℝ) 1) 0 2 0 := by
  obtain ⟨f, hf, hfi, rfl⟩ := hA
  exact Surface.isOfType_cylinder.of_homeomorph
    (((hf.isClosedEmbedding hfi).isEmbedding.toHomeomorph.prodCongr (Homeomorph.refl _)).trans
      (Homeomorph.Set.prod _ _).symm)

/-- The components of a curtain are the curtains over the components of the curve. -/
theorem connectedComponentIn_curtain {T : Set ℂ} {z : ℂ} {t : ℝ} (hz : z ∈ T)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    connectedComponentIn (curtain T) (z, t) = connectedComponentIn T z ×ˢ Icc 0 1 := by
  refine Subset.antisymm (fun q hq => ?_) ?_
  · have h := connectedComponentIn_subset _ _ hq
    have h1 : z ∈ Prod.fst '' connectedComponentIn (curtain T) (z, t) :=
      ⟨(z, t), mem_connectedComponentIn (show _ ∈ curtain T from ⟨hz, ht⟩), rfl⟩
    refine ⟨(isPreconnected_connectedComponentIn.image Prod.fst
      continuous_fst.continuousOn).subset_connectedComponentIn h1 ?_ (mem_image_of_mem _ hq), h.2⟩
    rintro _ ⟨r, hr, rfl⟩
    exact (connectedComponentIn_subset _ _ hr).1
  · exact (isPreconnected_connectedComponentIn.prod isPreconnected_Icc).subset_connectedComponentIn
      ⟨mem_connectedComponentIn hz, ht⟩ (prod_mono (connectedComponentIn_subset _ _) Subset.rfl)

variable {k : ℕ} {p : Fin k → ℂ} {X : Smoothing k} {T : Set ℂ} {γ : X.Loop → Set ℂ}

/-- The component of a recorded curve that a port of the curtain stands on. -/
def curtainPiece (p : Fin k → ℂ) (T : Set ℂ) (γ : X.Loop → Set ℂ) : Port X X → Set ℂ
  | .inl i => connectedComponentIn T (p i)
  | .inr (.inl l) => γ l
  | .inr (.inr l) => γ l

/-- The ports of the curtain stand on components of the curve. -/
theorem curtainPiece_mem (hT : IsSmoothing (range p) T) (hX : RecordsCurve p T X γ)
    (x : Port X X) : curtainPiece p T γ x ∈ pieces T := by
  obtain i | l | l := x
  · exact mem_image_of_mem _ (hT.2.2.2.2.ge (mem_range_self i)).1
  · exact (hX.2.2.mapsTo (mem_univ l)).1
  · exact (hX.2.2.mapsTo (mem_univ l)).1

/-- Ports of the curtain stand on one component of the curve when the identity relates them. -/
theorem curtainPiece_eq_iff (hinj : Function.Injective p) (hT : IsSmoothing (range p) T)
    (hX : RecordsCurve p T X γ) (x y : Port X X) :
    curtainPiece p T γ x = curtainPiece p T γ y ↔
      Cobordism.idLabel X x = Cobordism.idLabel X y := by
  have hp : ∀ i, p i ∈ T ∧ p i ∈ sphere (0 : ℂ) 1 := fun i => hT.2.2.2.2.ge (mem_range_self i)
  have h1 : ∀ i l, connectedComponentIn T (p i) ≠ γ l := fun i l h => by
    have := (hX.2.2.mapsTo (mem_univ l)).2 (h ▸ mem_connectedComponentIn (hp i).1)
    exact (mem_ball_zero_iff.1 this).ne (mem_sphere_zero_iff_norm.1 (hp i).2)
  have h2 : ∀ l l', γ l = γ l' ↔ l = l' := fun l l' =>
    hX.2.2.injOn.eq_iff (mem_univ l) (mem_univ l')
  obtain i | l | l := x <;> obtain j | l' | l' := y <;>
    simp only [curtainPiece, Cobordism.idLabel, h1, h2, (h1 _ _).symm, reduceCtorEq, Sum.inl.injEq,
      Sum.inr.injEq]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h3 : p j ∈ connectedComponentIn T (p i) ∩ sphere 0 1 :=
      ⟨h ▸ mem_connectedComponentIn (hp j).1, (hp j).2⟩
    rw [(isArc_of_pair hinj hT hX.2.1 i).2] at h3
    rcases h3 with h3 | h3
    · rw [hinj h3]
    · rw [hinj h3, X.pair_pair, min_comm]
  · have h3 : j = i ∨ j = X.pair i := by
      rcases min_choice i (X.pair i) with h3 | h3 <;>
        rcases min_choice j (X.pair j) with h4 | h4 <;> rw [h3, h4] at h
      · exact Or.inl h.symm
      · exact Or.inr (by rw [h, X.pair_pair])
      · exact Or.inr h.symm
      · exact Or.inl (by rw [← X.pair_pair i, h, X.pair_pair])
    rcases h3 with rfl | rfl
    exacts [rfl, connectedComponentIn_eq (hX.2.1 i)]

/-- The curtain over a curve is recorded by the identity. -/
theorem records_curtain (hinj : Function.Injective p) (hT : IsSmoothing (range p) T)
    (hX : RecordsCurve p T X γ) :
    Records p γ γ (curtain T) ∅ (DottedCobordism.id X) := by
  have hp : ∀ i, p i ∈ T ∧ p i ∈ sphere (0 : ℂ) 1 := fun i => hT.2.2.2.2.ge (mem_range_self i)
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hpc : ∀ K, K ∈ connectedComponentIn (curtain T) '' curtain T ↔
      ∃ L ∈ pieces T, L ×ˢ Icc 0 1 = K := fun K => by
    constructor
    · rintro ⟨⟨z, t⟩, ⟨hz, ht⟩, rfl⟩
      exact ⟨_, mem_image_of_mem _ hz, (connectedComponentIn_curtain hz ht).symm⟩
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨(z, 0), ⟨hz, h0⟩, connectedComponentIn_curtain hz h0⟩
  refine ⟨fun x => ⟨curtainPiece p T γ x ×ˢ Icc 0 1, (hpc _).2 ⟨_, curtainPiece_mem hT hX x, rfl⟩,
    ⟨?_, by simp; rfl⟩, fun y => ?_⟩, fun g d => ?_⟩
  · rcases isArc_or_isJordanCurve_of_mem_pieces hT.2.1 hT.2.2.2.1 hT.2.2.1
      (curtainPiece_mem hT hX x) with ⟨a, b, hab, -⟩ | ⟨hJ, -⟩
    exacts [⟨1, isOfType_prod_of_isArc hab⟩, ⟨2, isOfType_prod_of_isJordanCurve hJ⟩]
  · have hy : portSet p γ γ y ⊆ curtainPiece p T γ y ×ˢ Icc 0 1 := by
      obtain i | l | l := y
      · exact prod_mono (singleton_subset_iff.2 (mem_connectedComponentIn (hp i).1)) Subset.rfl
      · exact prod_mono Subset.rfl (singleton_subset_iff.2 ⟨le_rfl, zero_le_one⟩)
      · exact prod_mono Subset.rfl (singleton_subset_iff.2 ⟨zero_le_one, le_rfl⟩)
    refine (curtainPiece_eq_iff hinj hT hX x y).symm.trans ⟨fun h => h ▸ hy, fun h => ?_⟩
    obtain ⟨q, hq⟩ := (isConnected_portSet hX hX y).nonempty
    obtain ⟨a, ha, hxa⟩ := curtainPiece_mem hT hX x
    obtain ⟨b, hb, hyb⟩ := curtainPiece_mem hT hX y
    have h1 := (h hq).1
    have h2 := (hy hq).1
    rw [← hxa] at h1 ⊢
    rw [← hyb] at h2 ⊢
    exact (connectedComponentIn_eq h1).trans (connectedComponentIn_eq h2).symm
  · have h1 : {K ∈ connectedComponentIn (curtain T) '' curtain T | K ⊆ ball 0 1 ×ˢ Ioo 0 1 ∧
        HasGenusAndDots ∅ K g d} = ∅ := by
      refine eq_empty_of_forall_notMem fun K hK => ?_
      obtain ⟨L, hL, rfl⟩ := (hpc K).1 hK.1
      obtain ⟨z, hz⟩ := nonempty_of_mem_pieces hL
      exact (hK.2.1 (show (z, (0 : ℝ)) ∈ L ×ˢ Icc 0 1 from ⟨hz, h0⟩)).2.1.false
    rw [h1, encard_empty]
    rfl

end ComparisonTheorems.WehrliEmbedded
