/-
A sphere with three punctures bordered by sides has a chart by the standard pair of pants.
-/
import Canon.Lemmas.BordismPresentation.Markings.Complete.PunctureEnds
import Canon.Lemmas.BordismPresentation.Markings.Components
import Canon.Lemmas.BordismPresentation.GenusZero.ChartOrientation
import Canon.Lemmas.Surface.PantsType
import Canon.Lemmas.Surface.TypeNormalForm
import Canon.Surface.LegoGraph

/-!
# Charts of pairs of pants with given points

Let a piece `W` of a surface cut along curves be a sphere with three punctures bordered by sides,
half-open annuli in `W` whose ends are circles of the cut or of the boundary.  Then the sides are
three, one at each puncture, and the normal form of the standard pair of pants gives an embedding
onto the piece less the halves of the sides next to the circles, parametrised along them as the
sides are; stretching the sides gives a chart of `W` which takes the lowest points to the
distinguished points of the sides.

## Main results

* `BordismPresentation.Markings.exists_pieceChart_of_sides`
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Metric Filter Topology

noncomputable section

namespace BordismPresentation.Markings

open Surface

/-- A map is continuous on a compact image when its composite is. -/
theorem continuousOn_image_of_comp {A Y Z : Type*} [TopologicalSpace A] [TopologicalSpace Y]
    [T2Space Y] [TopologicalSpace Z] {c : A → Y} {g : Y → Z} {K : Set A} (hK : IsCompact K)
    (hc : ContinuousOn c K) (hg : ContinuousOn (g ∘ c) K) : ContinuousOn g (c '' K) := by
  rw [continuousOn_iff_isClosed]
  intro t ht
  obtain ⟨u, hu, he⟩ := continuousOn_iff_isClosed.1 hg t ht
  refine ⟨c '' (K ∩ u), ((hK.inter_right hu).image_of_continuousOn
    (hc.mono inter_subset_left)).isClosed, ?_⟩
  ext y
  constructor
  · rintro ⟨hy, a, ha, rfl⟩
    exact ⟨⟨a, ⟨ha, ((Set.ext_iff.1 he a).1 ⟨hy, ha⟩).1⟩, rfl⟩, mem_image_of_mem c ha⟩
  · rintro ⟨⟨a, ha, rfl⟩, -⟩
    exact ⟨((Set.ext_iff.1 he a).2 ⟨ha.2, ha.1⟩).1, mem_image_of_mem c ha.1⟩

/-- Reflection is an involution. -/
theorem mirror_mirror (z : ℂ) : Planar.mirror (Planar.mirror z) = z := by simp [Planar.mirror]

/-- Reflection is continuous. -/
theorem continuous_mirror : Continuous Planar.mirror := Complex.continuous_conj.neg

/-- Reflection keeps distances, reflecting the centre. -/
theorem dist_mirror (z w : ℂ) : dist (Planar.mirror z) w = dist z (Planar.mirror w) := by
  rw [dist_eq_norm, dist_eq_norm, ← norm_neg,
    show -(Planar.mirror z - w) = conj (z - Planar.mirror w) by simp [Planar.mirror]; ring,
    Complex.norm_conj]

/-- Reflection keeps the closed model, its open part, its circles and their lowest points. -/
theorem mirror_pants :
    MapsTo Planar.mirror (Planar.holedDisc 2 Planar.pantsHoles)
      (Planar.holedDisc 2 Planar.pantsHoles) ∧
    Planar.mirror '' Planar.openHoledDisc 2 Planar.pantsHoles =
      Planar.openHoledDisc 2 Planar.pantsHoles ∧
    (∀ C ∈ Planar.circles 2 Planar.pantsHoles,
      Planar.mirror '' C ∈ Planar.circles 2 Planar.pantsHoles) ∧
    MapsTo Planar.mirror (Planar.vertices 2 Planar.pantsHoles)
      (Planar.vertices 2 Planar.pantsHoles) := by
  have hs : ∀ a r, Planar.mirror ⁻¹' sphere a r = sphere (Planar.mirror a) r := fun a r =>
    Set.ext fun z => by simp only [mem_preimage, mem_sphere, dist_mirror]
  have h1 : Planar.mirror 1 = -1 := by simp [Planar.mirror]
  have h2 : Planar.mirror (-1) = 1 := by simp [Planar.mirror]
  have h0 : Planar.mirror 0 = 0 := by simp [Planar.mirror]
  have himg : ∀ A : Set ℂ, Planar.mirror '' A = Planar.mirror ⁻¹' A := fun A => by
    ext z
    exact ⟨by rintro ⟨w, hw, rfl⟩; simpa [mirror_mirror] using hw,
      fun hz => ⟨_, hz, mirror_mirror z⟩⟩
  refine ⟨fun z hz => ?_, ?_, fun C hC => ?_, fun z hz => ?_⟩
  · simp only [Planar.holedDisc, Planar.pantsHoles, Set.mem_sdiff, mem_iUnion, Finset.mem_insert,
      Finset.mem_singleton, exists_prop, exists_eq_or_imp, exists_eq_left, mem_closedBall,
      mem_ball, dist_mirror, h0, h1, h2] at hz ⊢
    tauto
  · rw [himg]
    ext z
    simp only [Planar.openHoledDisc, Planar.pantsHoles, mem_preimage, Set.mem_sdiff, mem_iUnion,
      Finset.mem_insert, Finset.mem_singleton, exists_prop, exists_eq_or_imp, exists_eq_left,
      mem_closedBall, mem_ball, dist_mirror, h0, h1, h2]
    tauto
  · simp only [Planar.circles, Planar.pantsHoles, mem_insert_iff, mem_image, Finset.coe_insert,
      Finset.coe_singleton, mem_singleton_iff, exists_eq_or_imp, exists_eq_left] at hC ⊢
    rcases hC with rfl | rfl | rfl
    · exact Or.inl (by rw [himg, hs, h0])
    · exact Or.inr (Or.inr (by rw [himg, hs, h2]))
    · exact Or.inr (Or.inl (by rw [himg, hs, h1]))
  · rw [PantsModel.vertices_eq] at hz ⊢
    rcases hz with rfl | rfl | rfl <;>
      norm_num [Planar.mirror, Planar.outerPoint, Planar.leftPoint, Planar.rightPoint, map_ofNat,
        Complex.ext_iff]

/-- The standard parametrisation of a circle of the standard pair of pants from its lowest
point. -/
def pantsLoop (k : Fin 3) (z : Circle) : PantsModel.Pants :=
  PantsModel.lift (PantsModel.pants.centre k + PantsModel.pants.radius k * (-Complex.I) * z)

/-- The standard parametrisation runs in the circle. -/
theorem val_pantsLoop (k : Fin 3) (z : Circle) :
    (pantsLoop k z : ℂ) = PantsModel.pants.centre k +
        PantsModel.pants.radius k * (-Complex.I) * z ∧
      (pantsLoop k z : ℂ) ∈ sphere (PantsModel.pants.centre k) (PantsModel.pants.radius k) := by
  have h : PantsModel.pants.centre k + PantsModel.pants.radius k * (-Complex.I) * (z : ℂ) ∈
      sphere (PantsModel.pants.centre k) (PantsModel.pants.radius k) := by
    simp [Circle.norm_coe, abs_of_pos (PantsModel.pants.radius_pos k)]
  have e : (pantsLoop k z : ℂ) = _ := PantsModel.val_lift
    (PantsModel.pants.sphere_subset_carrier k h)
  exact ⟨e, e ▸ h⟩

/-- Every point of a circle is reached, the lowest one at `1`. -/
theorem exists_pantsLoop_eq {k : Fin 3} {v : ℂ}
    (hv : v ∈ sphere (PantsModel.pants.centre k) (PantsModel.pants.radius k)) :
    ∃ z, pantsLoop k z = PantsModel.lift v := by
  have hr := PantsModel.pants.radius_pos k
  have hne : (PantsModel.pants.radius k : ℂ) * -Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') (neg_ne_zero.2 Complex.I_ne_zero)
  refine ⟨⟨(v - PantsModel.pants.centre k) / (PantsModel.pants.radius k * -Complex.I), ?_⟩, ?_⟩
  · rw [mem_sphere, dist_eq_norm] at hv
    simp [Submonoid.unitSphere, hv, abs_of_pos hr, hr.ne']
  · simp only [pantsLoop]
    rw [mul_div_cancel₀ _ hne, add_sub_cancel]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S]

/-- **Charts of pairs of pants with given points.** -/
theorem exists_pieceChart_of_sides (X : ESurface I S) {D : Set (Set S)} {V W : Set S}
    (hW : IsCutComponent I D W) (hWt : IsOfType W 0 0 3) {ι : Type*} [Finite ι]
    {c : ι → Circle × ℝ → S} (hc : ∀ j, ContinuousOn (c j) (univ ×ˢ Icc 0 1))
    (hi : ∀ j, InjOn (c j) (univ ×ˢ Icc 0 1)) (hin : ∀ j, MapsTo (c j) (univ ×ˢ Ioc 0 1) W)
    (hd : Pairwise fun i j => Disjoint (c i '' (univ ×ˢ Ioc 0 1)) (c j '' (univ ×ˢ Ioc 0 1)))
    (hcirc : ∀ j, c j '' (univ ×ˢ {0}) ∈ D ∨ IsBoundaryCircle I (c j '' (univ ×ˢ {0})))
    (hpt : ∀ j, c j (1, 0) ∈ V)
    (hcore : ∀ δ ∈ Ioc (0 : ℝ) 1, IsCompact (W \ ⋃ j, c j '' (univ ×ˢ Ioo 0 δ))) :
    ∃ φ : ℂ → S, IsPieceChart X D V 2 Planar.pantsHoles φ ∧
      φ '' Planar.openHoledDisc 2 Planar.pantsHoles = W := by
  classical
  have := X.t2Space
  -- the circles at the ends are outside the piece
  have hout : ∀ j z, c j (z, 0) ∉ W := by
    intro j z hzW
    have hz : c j (z, 0) ∈ c j '' (univ ×ˢ {0}) := mem_image_of_mem _ ⟨mem_univ _, rfl⟩
    rcases hcirc j with h | ⟨x, -, h⟩
    · exact (mem_region.1 (subset_region hW hzW)).2 _ h hz
    · exact (mem_region.1 (subset_region hW hzW)).1 (connectedComponentIn_subset _ _ (h ▸ hz))
  obtain ⟨D₀, P, -, -, -, hcard, ⟨e₀⟩⟩ := hWt
  have hU : (⋃ j : Fin 0, D₀ j '' ball 0 1) ∪ (P : Set (standard 0)) = (P : Set (standard 0)) := by
    simp
  set e : W ≃ₜ ↥((P : Set (standard 0))ᶜ) :=
    e₀.trans (Homeomorph.setCongr (congrArg compl hU))
  have hM : ∀ x : standard 0, IsPlanarAt x := fun x => StandardModel.exists_chart 0 x
  have : CompactSpace (standard 0) := isCompact_iff_compactSpace.1 (isCompact_standard 0)
  obtain ⟨w₀, hw₀⟩ := (isConnected_of_isCutComponent hW).nonempty
  set g : S → standard 0 := fun x =>
    if h : x ∈ W then (e ⟨x, h⟩ : standard 0) else (e ⟨w₀, hw₀⟩ : standard 0)
  have hgW : ∀ {x} (h : x ∈ W), g x = e ⟨x, h⟩ := fun {x} h => dif_pos h
  have hgc : ContinuousOn g W := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp e.continuous).congr fun x => (hgW x.2).symm
  have hgi : InjOn g W := fun x hx y hy h => by
    rw [hgW hx, hgW hy] at h
    exact congrArg Subtype.val (e.injective (Subtype.val_injective h))
  have hgP : ∀ x ∈ W, g x ∉ P := fun x hx h => (e ⟨x, hx⟩).2 (hgW hx ▸ h)
  have hsub : ∀ {a b : ℝ}, 0 ≤ a → b ≤ 1 →
      (univ : Set Circle) ×ˢ Ioo a b ⊆ univ ×ˢ Ioc 0 1 := fun ha hb q hq =>
    ⟨hq.1, ha.trans_lt hq.2.1, hq.2.2.le.trans hb⟩
  -- the ends of the sides in the sphere
  obtain ⟨Ed, hEd, hEinj, hErange, hEeq⟩ := exists_endDiscs hM (P := P)
    (c := fun j q => g (c j q))
    (fun j => hgc.comp ((hc j).mono (prod_mono_right Ioo_subset_Icc_self))
      fun q hq => hin j (hsub le_rfl le_rfl hq))
    (fun j q hq q' hq' h => hi j ⟨hq.1, Ioo_subset_Icc_self hq.2⟩ ⟨hq'.1, Ioo_subset_Icc_self hq'.2⟩
      (hgi (hin j (hsub le_rfl le_rfl hq)) (hin j (hsub le_rfl le_rfl hq')) h))
    (fun j q hq => hgP _ (hin j (hsub le_rfl le_rfl hq)))
    (fun i j hij => by
      refine disjoint_left.2 ?_
      rintro _ ⟨q, hq, rfl⟩ ⟨q', hq', h⟩
      exact disjoint_left.1 (hd hij) (mem_image_of_mem _ (hsub le_rfl le_rfl hq))
        ((hgi (hin j (hsub le_rfl le_rfl hq')) (hin i (hsub le_rfl le_rfl hq)) h) ▸
          mem_image_of_mem _ (hsub le_rfl le_rfl hq')))
    (fun j L hL hLP => by
      set K : Set S := W ∩ g ⁻¹' L
      have hK : IsCompact K := by
        have h1 : IsCompact (Subtype.val ⁻¹' L : Set ↥((P : Set (standard 0))ᶜ)) :=
          IsInducing.subtypeVal.isCompact_preimage' hL (by
            rw [Subtype.range_coe_subtype]
            exact fun x hx hxP => disjoint_left.1 hLP hx hxP)
        convert ((h1.image e.symm.continuous).image continuous_subtype_val) using 1
        ext x
        constructor
        · exact fun hx => ⟨⟨x, hx.1⟩, ⟨e ⟨x, hx.1⟩, (hgW hx.1).subst (motive := (· ∈ L)) hx.2,
            e.symm_apply_apply _⟩, rfl⟩
        · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
          exact ⟨(e.symm y).2, by rw [mem_preimage, hgW (e.symm y).2, e.apply_symm_apply]; exact hy⟩
      have hT : IsCompact (Prod.snd '' ((univ ×ˢ Icc (0 : ℝ) 1) ∩ c j ⁻¹' K)) := by
        refine IsCompact.image ?_ continuous_snd
        have hI : IsCompact ((univ : Set Circle) ×ˢ Icc (0 : ℝ) 1) :=
          isCompact_univ.prod isCompact_Icc
        exact hI.of_isClosed_subset ((hc j).preimage_isClosed_of_isClosed hI.isClosed hK.isClosed)
          inter_subset_left
      obtain ⟨δ, hδ, hδT⟩ := Metric.isOpen_iff.1 hT.isClosed.isOpen_compl 0 (by
        rintro ⟨⟨z, t⟩, ⟨-, ht⟩, rfl⟩
        exact hout j z ht.1)
      refine ⟨δ, hδ, fun z t ht ht1 h => hδT (show t ∈ ball (0 : ℝ) δ by
        rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos ht.1]; exact ht.2)
        ⟨(z, t), ⟨⟨mem_univ _, ht.1.le, ht1.le⟩, hin j ⟨mem_univ _, ht.1, ht1.le⟩, h⟩, rfl⟩⟩)
    (fun δ hδ => by
      have himg : g '' (W \ ⋃ j, c j '' (univ ×ˢ Ioo 0 δ)) =
          (P : Set (standard 0))ᶜ \ ⋃ j, (fun q => g (c j q)) '' (univ ×ˢ Ioo 0 δ) := by
        ext y
        constructor
        · rintro ⟨x, ⟨hxW, hxc⟩, rfl⟩
          refine ⟨hgP x hxW, fun h => hxc ?_⟩
          obtain ⟨j, q, hq, e'⟩ := mem_iUnion.1 h
          exact mem_iUnion.2 ⟨j, q, hq, hgi (hin j (hsub le_rfl hδ.2 hq)) hxW e'⟩
        · rintro ⟨hyP, hyc⟩
          refine ⟨_, ⟨(e.symm ⟨y, hyP⟩).2, fun h => hyc ?_⟩, by
            rw [hgW (e.symm ⟨y, hyP⟩).2, e.apply_symm_apply]⟩
          obtain ⟨j, q, hq, e'⟩ := mem_iUnion.1 h
          refine mem_iUnion.2 ⟨j, q, hq, ?_⟩
          show g (c j q) = y
          rw [e', hgW (e.symm ⟨y, hyP⟩).2, e.apply_symm_apply]
      rw [← himg]
      exact (hcore δ hδ).image_of_continuousOn (hgc.mono sdiff_subset))
  -- the sides are three
  have hι : Nat.card ι = 3 := by
    rw [← Nat.card_range_of_injective hEinj, hErange]
    simpa using hcard
  obtain ⟨σ⟩ : Nonempty (Fin 3 ≃ ι) := ⟨((Finite.equivFin ι).trans (finCongr hι)).symm⟩
  set L := Complex.orthonormalBasisOneI.repr.toHomeomorph
  have hcp : ∀ z : Circle, circlePlane z = L z := fun z => by
    ext i
    fin_cases i <;> simp [L, circlePlane, Complex.orthonormalBasisOneI_repr_apply]
  have hball : ∀ (r : ℝ), L.symm '' closedBall 0 r = closedBall 0 r ∧
      L.symm '' ball 0 r = ball 0 r := fun r =>
    ⟨by simp [L], by simp [L]⟩
  set E' : Fin 3 → EuclideanSpace ℝ (Fin 2) → standard 0 := fun k => Ed (σ k) ∘ L.symm
  -- the discs of radius one
  have hdisc : ∀ j y, y ∈ Ed j '' closedBall 0 1 ↔
      y = Ed j 0 ∨ ∃ q ∈ univ ×ˢ Ioc (0 : ℝ) (1 / 2), g (c j q) = y := by
    intro j y
    constructor
    · rintro ⟨v, hv, rfl⟩
      rcases eq_or_ne v 0 with rfl | hv0
      · exact Or.inl rfl
      refine Or.inr ⟨(Jordan.dir v, height v), ⟨mem_univ _, (height_mem hv0).1, ?_⟩,
        (hEeq j v hv0).symm⟩
      rw [mem_closedBall_zero_iff] at hv
      rw [height, div_le_iff₀ (by positivity)]
      linarith
    · rintro (rfl | ⟨⟨z, t⟩, ⟨-, ht⟩, rfl⟩)
      · exact mem_image_of_mem _ (mem_closedBall_self zero_le_one)
      have ht1 : 0 < 1 - t := by linarith [ht.2]
      refine ⟨(t / (1 - t) : ℝ) * (z : ℂ), ?_, ?_⟩
      · simp only [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Circle.norm_coe, mul_one,
          Real.norm_eq_abs, abs_of_pos (div_pos ht.1 ht1)]
        rw [div_le_one ht1]
        linarith [ht.2]
      · have hr := div_pos ht.1 ht1
        rw [hEeq j _ (mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') (by simp)),
          Jordan.dir_ofReal_mul hr]
        congr
        rw [height, norm_mul, Complex.norm_real, Circle.norm_coe, mul_one, Real.norm_eq_abs,
          abs_of_pos hr]
        field_simp
        ring
  have hball' : ∀ j y, y ∈ Ed j '' ball 0 1 ↔
      y = Ed j 0 ∨ ∃ q ∈ univ ×ˢ Ioo (0 : ℝ) (1 / 2), g (c j q) = y := by
    intro j y
    constructor
    · rintro ⟨v, hv, rfl⟩
      rcases eq_or_ne v 0 with rfl | hv0
      · exact Or.inl rfl
      refine Or.inr ⟨(Jordan.dir v, height v), ⟨mem_univ _, (height_mem hv0).1, ?_⟩,
        (hEeq j v hv0).symm⟩
      rw [mem_ball_zero_iff] at hv
      rw [height, div_lt_iff₀ (by positivity)]
      linarith
    · rintro (rfl | ⟨⟨z, t⟩, ⟨-, ht⟩, rfl⟩)
      · exact mem_image_of_mem _ (mem_ball_self one_pos)
      obtain ⟨v, hv, hve⟩ := ((hdisc j _).2 (Or.inr ⟨(z, t), ⟨mem_univ _, ht.1, ht.2.le⟩, rfl⟩))
      refine ⟨v, ?_, hve⟩
      have hv0 : v ≠ 0 := fun h => by
        rw [h] at hve
        refine hgP _ (hin j ⟨mem_univ _, ht.1, by linarith [ht.2]⟩) ?_
        rw [← hve]
        exact hErange.subset (mem_range_self j)
      rw [hEeq j v hv0] at hve
      have e1 := hi j ⟨mem_univ _, Ioo_subset_Icc_self (height_mem hv0)⟩
        ⟨mem_univ _, ht.1.le, by linarith [ht.2]⟩
        (hgi (hin j ⟨mem_univ _, (height_mem hv0).1, (height_mem hv0).2.le⟩)
          (hin j ⟨mem_univ _, ht.1, by linarith [ht.2]⟩) hve)
      have e2 : height v < 1 / 2 := (congrArg Prod.snd e1).trans_lt ht.2
      rw [height, div_lt_iff₀ (by positivity)] at e2
      rw [mem_ball_zero_iff]
      linarith
  -- the normal form of the standard pair of pants
  have hγinj : ∀ k, Function.Injective (pantsLoop k) := fun k a b h => Circle.ext <| by
    have := congrArg (fun p : PantsModel.Pants => (p : ℂ)) h
    simpa [(val_pantsLoop k _).1, (PantsModel.pants.radius_pos k).ne'] using this
  obtain ⟨Hn, ε, hHn⟩ := PantsModel.isOfType_pantsSurface.exists_homeomorph_compl_discs_of_circles
    (k := 3) (m := 0) (γ := pantsLoop)
    (fun k => PantsModel.continuousOn_lift.comp_continuous (by fun_prop) fun z =>
      PantsModel.pants.sphere_subset_carrier k
        ((val_pantsLoop k z).1 ▸ (val_pantsLoop k z).2))
    hγinj (fun k z => by
      have hb : pantsLoop k z ∈ (𝓡∂ 2).boundary PantsModel.Pants :=
        PantsModel.pants.mem_boundary.2 ⟨k, (val_pantsLoop k z).2⟩
      rw [boundary_eq_setOf_not_isPlanarAt (𝓡∂ 2) finrank_euclideanSpace_fin] at hb
      exact hb)
    (fun i j hij => by
      refine disjoint_left.2 ?_
      rintro _ ⟨z, rfl⟩ ⟨w, hw⟩
      have h1 := (val_pantsLoop i z).2
      have h2 := (val_pantsLoop j w).2
      rw [hw, mem_sphere, dist_eq_norm] at h2
      rw [mem_sphere, dist_eq_norm] at h1
      exact (PantsModel.pants.defining_pos_of_ne hij h1).ne'
        (PantsModel.pants.defining_eq_zero_iff.2 h2))
    (M := standard 0) ⟨Homeomorph.refl _⟩ (E := E')
    (fun k => (hEd (σ k)).comp L.symm.isOpenEmbedding)
    (fun a b hab => by
      refine disjoint_left.2 fun y hy hy' => ?_
      simp only [E', image_comp, (hball 1).1, hdisc] at hy hy'
      have hne : σ a ≠ σ b := fun h => hab (σ.injective h)
      have hp : ∀ j, Ed j 0 ∈ P := fun j => hErange.subset (mem_range_self j)
      rcases hy with rfl | ⟨q, hq, rfl⟩ <;> rcases hy' with hy' | ⟨q', hq', hy'⟩
      · exact hne (hEinj hy')
      · exact hgP _ (hin _ ⟨hq'.1, hq'.2.1, by linarith [hq'.2.2]⟩) (hy' ▸ hp _)
      · exact hgP _ (hin _ ⟨hq.1, hq.2.1, by linarith [hq.2.2]⟩) (hy'.symm ▸ hp _)
      · have hq1 : q ∈ univ ×ˢ Ioc (0 : ℝ) 1 := ⟨hq.1, hq.2.1, by linarith [hq.2.2]⟩
        have hq1' : q' ∈ univ ×ˢ Ioc (0 : ℝ) 1 := ⟨hq'.1, hq'.2.1, by linarith [hq'.2.2]⟩
        exact disjoint_left.1 (hd hne) (mem_image_of_mem _ hq1)
          (hgi (hin _ hq1') (hin _ hq1) hy' ▸ mem_image_of_mem _ hq1'))
  have hHP : ∀ p, (Hn p : standard 0) ∉ P := fun p hp => by
    obtain ⟨j, hj⟩ : ((Hn p : standard 0)) ∈ range fun j => Ed j 0 := hErange.symm ▸ hp
    refine (Hn p).2 (mem_iUnion.2 ⟨σ.symm j, ?_⟩)
    simp only [E', image_comp, (hball 1).2, Equiv.apply_symm_apply]
    exact ⟨0, mem_ball_self one_pos, hj⟩
  set ψ : PantsModel.Pants → S := fun p => (e.symm ⟨Hn p, hHP p⟩ : W)
  have hψW : ∀ p, ψ p ∈ W := fun p => (e.symm _).2
  have hψc : Continuous ψ := continuous_subtype_val.comp
    (e.symm.continuous.comp ((continuous_subtype_val.comp Hn.continuous).subtype_mk _))
  have hgψ : ∀ p, g (ψ p) = Hn p := fun p => by rw [hgW (hψW p), e.apply_symm_apply]
  have hψi : Function.Injective ψ := fun p q h =>
    Hn.injective (Subtype.val_injective (by rw [← hgψ, h, hgψ]))
  have hmid : ∀ k z, ψ (pantsLoop k z) = c (σ k) (z ^ ((ε k : ℤˣ) : ℤ), 1 / 2) := fun k z => by
    have h2 : ((z ^ ((ε k : ℤˣ) : ℤ), (1 / 2 : ℝ)) : Circle × ℝ) ∈ univ ×ˢ Ioc (0 : ℝ) 1 :=
      ⟨mem_univ _, by norm_num⟩
    apply hgi (hψW _) (hin _ h2)
    rw [hgψ, hHn, Fin.castAdd_zero]
    simp only [E', Function.comp_apply, Fin.cast_eq_self, hcp, L.symm_apply_apply]
    rw [hEeq _ _ (Circle.coe_ne_zero _)]
    have d1 : Jordan.dir ((z ^ ((ε k : ℤˣ) : ℤ) : Circle) : ℂ) = z ^ ((ε k : ℤˣ) : ℤ) := by
      simpa only [Complex.ofReal_one, one_mul] using
        Jordan.dir_ofReal_mul one_pos (z ^ ((ε k : ℤˣ) : ℤ))
    rw [d1]
    norm_num [height, Circle.norm_coe]
  -- the stretching of the sides
  have hstrip : ∀ {i j : ι} {q q' : Circle × ℝ}, q.2 ∈ Ioc (0 : ℝ) 1 → q'.2 ∈ Ioc (0 : ℝ) 1 →
      c i q = c j q' → i = j ∧ q = q' := fun {i j q q'} hq hq' h => by
    obtain rfl : i = j := by_contra fun hne => disjoint_left.1 (hd hne)
      (mem_image_of_mem _ ⟨mem_univ _, hq⟩) (h ▸ mem_image_of_mem _ ⟨mem_univ _, hq'⟩)
    exact ⟨rfl, hi i ⟨mem_univ _, hq.1.le, hq.2⟩ ⟨mem_univ _, hq'.1.le, hq'.2⟩ h⟩
  set T' : Set S := ⋃ j, c j '' (univ ×ˢ Icc (1 / 2) (3 / 4))
  set f : S → S := fun x =>
    if h : ∃ r : ι × Circle × ℝ, r.2.2 ∈ Icc (1 / 2 : ℝ) (3 / 4) ∧ c r.1 r.2 = x then
      c h.choose.1 (h.choose.2.1, 3 * h.choose.2.2 - 3 / 2) else x
  have hfs : ∀ j z t, t ∈ Icc (1 / 2 : ℝ) (3 / 4) → f (c j (z, t)) = c j (z, 3 * t - 3 / 2) := by
    intro j z t ht
    have h : ∃ r : ι × Circle × ℝ, r.2.2 ∈ Icc (1 / 2 : ℝ) (3 / 4) ∧ c r.1 r.2 = c j (z, t) :=
      ⟨(j, z, t), ht, rfl⟩
    have hh := h.choose_spec
    obtain ⟨e1, e2⟩ := hstrip (q := h.choose.2) (q' := (z, t))
      ⟨by linarith [hh.1.1], by linarith [hh.1.2]⟩ ⟨by linarith [ht.1], by linarith [ht.2]⟩ hh.2
    simp only [f, dif_pos h]
    rw [e1, e2]
  set K : Set S := W \ ⋃ j, c j '' (univ ×ˢ Ioo 0 (1 / 2))
  set K' : Set S := W \ ⋃ j, c j '' (univ ×ˢ Ioo 0 (3 / 4))
  have hfid : ∀ x ∈ K', f x = x := fun x hx => by
    by_cases h : ∃ r : ι × Circle × ℝ, r.2.2 ∈ Icc (1 / 2 : ℝ) (3 / 4) ∧ c r.1 r.2 = x
    · obtain ⟨⟨j, z, t⟩, ht, rfl⟩ := h
      have h34 : t = 3 / 4 := ht.2.antisymm (not_lt.1 fun hlt => hx.2
        (mem_iUnion.2 ⟨j, (z, t), ⟨mem_univ _, by linarith [ht.1], hlt⟩, rfl⟩))
      subst h34
      rw [hfs j z _ ht]
      norm_num
    · exact dif_neg h
  have hKsub : K ⊆ T' ∪ K' := fun x hx => by
    by_cases h : x ∈ ⋃ j, c j '' (univ ×ˢ Ioo 0 (3 / 4))
    · obtain ⟨j, ⟨z, t⟩, ⟨-, ht⟩, rfl⟩ := mem_iUnion.1 h
      exact Or.inl (mem_iUnion.2 ⟨j, (z, t), ⟨mem_univ _, not_lt.1 fun hlt => hx.2
        (mem_iUnion.2 ⟨j, (z, t), ⟨mem_univ _, ht.1, hlt⟩, rfl⟩), ht.2.le⟩, rfl⟩)
    · exact Or.inr ⟨hx.1, h⟩
  have hIcc : (univ : Set Circle) ×ˢ Icc (1 / 2 : ℝ) (3 / 4) ⊆ univ ×ˢ Icc 0 1 :=
    prod_mono_right (Icc_subset_Icc (by norm_num) (by norm_num))
  have hfT : ∀ j, ContinuousOn f (c j '' (univ ×ˢ Icc (1 / 2) (3 / 4))) := fun j => by
    refine continuousOn_image_of_comp (isCompact_univ.prod isCompact_Icc) ((hc j).mono hIcc) ?_
    refine ((hc j).comp (f := fun q : Circle × ℝ => (q.1, 3 * q.2 - 3 / 2)) (by fun_prop)
      fun q hq => ⟨mem_univ _, by constructor <;> linarith [hq.2.1, hq.2.2]⟩).congr
      fun q hq => hfs j q.1 q.2 hq.2
  have hclK' : IsClosed K' := (hcore _ (by norm_num)).isClosed
  have hTcl : ∀ j, IsClosed (c j '' (univ ×ˢ Icc (1 / 2 : ℝ) (3 / 4))) := fun j =>
    ((isCompact_univ.prod isCompact_Icc).image_of_continuousOn ((hc j).mono hIcc)).isClosed
  have hfc : ContinuousOn f K := ((((locallyFinite_of_finite _).continuousOn_iUnion hTcl
    hfT).union_of_isClosed ((continuousOn_id.congr fun x hx => hfid x hx) : ContinuousOn f K')
      (isClosed_iUnion_of_finite hTcl) hclK')).mono hKsub
  have hψK : ∀ p, ψ p ∈ K := fun p => ⟨hψW p, fun h => by
    obtain ⟨j, q, hq, hqp⟩ := mem_iUnion.1 h
    refine (Hn p).2 (mem_iUnion.2 ⟨σ.symm j, ?_⟩)
    simp only [E', image_comp, (hball 1).2, hball', Equiv.apply_symm_apply]
    exact Or.inr ⟨q, hq, by rw [hqp, hgψ]⟩⟩
  -- the piece less the closed halves of the sides goes onto the piece
  set A : Set S := W \ ⋃ j, c j '' (univ ×ˢ Ioc 0 (1 / 2))
  have hA : BijOn f A W := by
    have hcases : ∀ x ∈ A, (∃ j z t, t ∈ Ioo (1 / 2 : ℝ) (3 / 4) ∧ x = c j (z, t) ∧
        f x = c j (z, 3 * t - 3 / 2)) ∨ x ∈ K' ∧ f x = x := fun x hx => by
      by_cases h : x ∈ ⋃ j, c j '' (univ ×ˢ Ioo 0 (3 / 4))
      · obtain ⟨j, ⟨z, t⟩, ⟨-, ht⟩, rfl⟩ := mem_iUnion.1 h
        have ht' : 1 / 2 < t := not_le.1 fun hle => hx.2
          (mem_iUnion.2 ⟨j, (z, t), ⟨mem_univ _, ht.1, hle⟩, rfl⟩)
        exact Or.inl ⟨j, z, t, ⟨ht', ht.2⟩, rfl, hfs j z t ⟨ht'.le, ht.2.le⟩⟩
      · exact Or.inr ⟨⟨hx.1, h⟩, hfid x ⟨hx.1, h⟩⟩
    refine ⟨fun x hx => ?_, fun x hx y hy h => ?_, fun y hy => ?_⟩
    · rcases hcases x hx with ⟨j, z, t, ht, -, e'⟩ | ⟨-, e'⟩
      · rw [e']
        exact hin j ⟨mem_univ _, by linarith [ht.1], by linarith [ht.2]⟩
      · rw [e']
        exact hx.1
    · rcases hcases x hx with ⟨j, z, t, ht, rfl, e1⟩ | ⟨hx', e1⟩ <;>
        rcases hcases y hy with ⟨i, w, s, hs, rfl, e2⟩ | ⟨hy', e2⟩ <;> rw [e1, e2] at h
      · obtain ⟨rfl, hq⟩ := hstrip (q := (z, 3 * t - 3 / 2)) (q' := (w, 3 * s - 3 / 2))
          ⟨by linarith [ht.1], by linarith [ht.2]⟩ ⟨by linarith [hs.1], by linarith [hs.2]⟩ h
        obtain ⟨rfl, hts⟩ := Prod.ext_iff.1 hq
        simp only at hts
        rw [show t = s by linarith]
      · exact (hy'.2 (mem_iUnion.2 ⟨j, (z, 3 * t - 3 / 2), ⟨mem_univ _,
          by linarith [ht.1], by linarith [ht.2]⟩, h⟩)).elim
      · exact (hx'.2 (mem_iUnion.2 ⟨i, (w, 3 * s - 3 / 2), ⟨mem_univ _,
          by linarith [hs.1], by linarith [hs.2]⟩, h.symm⟩)).elim
      · exact h
    · by_cases h : y ∈ ⋃ j, c j '' (univ ×ˢ Ioo 0 (3 / 4))
      · obtain ⟨j, ⟨z, t⟩, ⟨-, ht⟩, rfl⟩ := mem_iUnion.1 h
        have hs : t / 3 + 1 / 2 ∈ Ioo (1 / 2 : ℝ) (3 / 4) :=
          ⟨by linarith [ht.1], by linarith [ht.2]⟩
        refine ⟨c j (z, t / 3 + 1 / 2), ⟨hin j ⟨mem_univ _, by linarith [hs.1], by linarith [hs.2]⟩,
          fun h' => ?_⟩, by rw [hfs j z _ (Ioo_subset_Icc_self hs)]; congr 2; ring⟩
        obtain ⟨i, ⟨w, s⟩, ⟨-, hs'⟩, e'⟩ := mem_iUnion.1 h'
        obtain ⟨-, hq⟩ := hstrip (q := (w, s)) (q' := (z, t / 3 + 1 / 2))
          ⟨hs'.1, by linarith [hs'.2]⟩ ⟨by linarith [hs.1], by linarith [hs.2]⟩ e'
        have := congrArg Prod.snd hq
        simp only at this
        linarith [hs.1, hs'.2]
      · have hyK : y ∈ K' := ⟨hy, h⟩
        refine ⟨y, ⟨hy, fun h' => h ?_⟩, hfid y hyK⟩
        obtain ⟨j, q, hq, e'⟩ := mem_iUnion.1 h'
        exact mem_iUnion.2 ⟨j, q, ⟨hq.1, hq.2.1, by linarith [hq.2.2]⟩, e'⟩
  -- the chart before orientation
  set φ : ℂ → S := fun v => f (ψ (PantsModel.lift v))
  have hφc : ContinuousOn φ (Planar.holedDisc 2 Planar.pantsHoles) :=
    hfc.comp (hψc.comp_continuousOn (PantsModel.carrier_eq ▸ PantsModel.continuousOn_lift))
      fun v _ => hψK _
  have hcirc' : ∀ k : Fin 3, ∀ z, φ (pantsLoop k z : ℂ) =
      c (σ k) (z ^ ((ε k : ℤˣ) : ℤ), 0) := fun k z => by
    simp only [φ, PantsModel.lift_val, hmid]
    rw [hfs _ _ _ (by norm_num)]
    norm_num
  have hopen : ∀ v ∈ Planar.openHoledDisc 2 Planar.pantsHoles, ψ (PantsModel.lift v) ∈ A := by
    intro v hv
    refine ⟨hψW _, fun h => ?_⟩
    obtain ⟨j, ⟨z, t⟩, ⟨-, ht⟩, e'⟩ := mem_iUnion.1 h
    have ht12 : t = 1 / 2 := ht.2.antisymm (not_lt.1 fun hlt => (hψK _).2
      (mem_iUnion.2 ⟨j, (z, t), ⟨mem_univ _, ht.1, hlt⟩, e'⟩))
    have h2 : ψ (pantsLoop (σ.symm j) (z ^ ((ε (σ.symm j) : ℤˣ) : ℤ))) =
        ψ (PantsModel.lift v) := by
      rw [hmid, Equiv.apply_symm_apply, ← zpow_mul, ← Units.val_mul, Int.units_mul_self,
        Units.val_one, zpow_one, ← e', ht12]
    have h3 := (val_pantsLoop (σ.symm j) (z ^ ((ε (σ.symm j) : ℤˣ) : ℤ))).2
    rw [hψi h2, PantsModel.val_lift (PantsModel.pants.inner_subset_carrier
      (PantsModel.inner_eq ▸ hv)), mem_sphere, dist_eq_norm] at h3
    exact ((PantsModel.inner_eq ▸ hv : v ∈ PantsModel.pants.inner) (σ.symm j)).ne'
      (PantsModel.pants.defining_eq_zero_iff.2 h3)
  have hcar : ∀ v ∈ Planar.openHoledDisc 2 Planar.pantsHoles, v ∈ PantsModel.pants.carrier :=
    fun v hv => PantsModel.pants.inner_subset_carrier (PantsModel.inner_eq ▸ hv)
  have hφinj : InjOn φ (Planar.openHoledDisc 2 Planar.pantsHoles) := fun v hv w hw h =>
    PantsModel.injOn_lift (hcar v hv) (hcar w hw) (hψi (hA.injOn (hopen v hv) (hopen w hw) h))
  have hφimg : φ '' Planar.openHoledDisc 2 Planar.pantsHoles = W := by
    refine Subset.antisymm (by rintro _ ⟨v, hv, rfl⟩; exact hA.mapsTo (hopen v hv)) fun y hy => ?_
    obtain ⟨x, hx, rfl⟩ := hA.surjOn hy
    -- a preimage in the standard pair of pants
    have hxK : g x ∈ (⋃ k, E' k '' ball 0 1)ᶜ := by
      rintro h
      obtain ⟨k, hk⟩ := mem_iUnion.1 h
      simp only [E', image_comp, (hball 1).2, hball'] at hk
      rcases hk with hk | ⟨q, hq, hk⟩
      · exact hgP x hx.1 (hk ▸ hErange.subset (mem_range_self _))
      · have hq1 : q ∈ univ ×ˢ Ioc (0 : ℝ) 1 := ⟨hq.1, hq.2.1, by linarith [hq.2.2]⟩
        exact hx.2 (mem_iUnion.2 ⟨σ k, q, ⟨hq.1, hq.2.1, hq.2.2.le⟩, hgi (hin _ hq1) hx.1 hk⟩)
    obtain ⟨p, hp⟩ := Hn.surjective ⟨g x, hxK⟩
    have hψp : ψ p = x := hgi (hψW p) hx.1 (by rw [hgψ, hp])
    refine ⟨p, ?_, by simp only [φ, PantsModel.lift_val, hψp]⟩
    by_contra hpo
    obtain ⟨k, hk⟩ := PantsModel.pants.mem_sdiff_inner.1
      ⟨p.2, fun h => hpo (PantsModel.inner_eq ▸ h)⟩
    obtain ⟨z, hz⟩ := exists_pantsLoop_eq hk
    rw [PantsModel.lift_val] at hz
    rw [← hψp, ← hz, hmid] at hx
    exact hx.2 (mem_iUnion.2 ⟨σ k, _, ⟨mem_univ _, by norm_num⟩, rfl⟩)
  have hφcirc : ∀ C ∈ Planar.circles 2 Planar.pantsHoles,
      InjOn φ C ∧ (φ '' C ∈ D ∨ IsBoundaryCircle I (φ '' C)) := by
    intro C hC
    rw [PantsModel.circles_eq] at hC
    obtain ⟨k, rfl⟩ := hC
    have hpar : ∀ v ∈ sphere (PantsModel.pants.centre k) (PantsModel.pants.radius k),
        ∃ z, v = (pantsLoop k z : ℂ) := fun v hv => by
      obtain ⟨z, hz⟩ := exists_pantsLoop_eq hv
      exact ⟨z, by rw [hz, PantsModel.val_lift (PantsModel.pants.sphere_subset_carrier k hv)]⟩
    refine ⟨fun v hv w hw h => ?_, ?_⟩
    · obtain ⟨a, rfl⟩ := hpar v hv
      obtain ⟨b, rfl⟩ := hpar w hw
      rw [hcirc', hcirc'] at h
      have e' := congrArg Prod.fst (hi _ ⟨mem_univ _, le_rfl, zero_le_one⟩
        ⟨mem_univ _, le_rfl, zero_le_one⟩ h)
      have e'' := congrArg (fun u : Circle => u ^ ((ε k : ℤˣ) : ℤ)) e'
      simp only [← zpow_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, zpow_one] at e''
      rw [e'']
    · have himg : φ '' sphere (PantsModel.pants.centre k) (PantsModel.pants.radius k) =
          c (σ k) '' (univ ×ˢ {0}) := by
        ext y
        constructor
        · rintro ⟨v, hv, rfl⟩
          obtain ⟨a, rfl⟩ := hpar v hv
          exact ⟨(_, 0), ⟨mem_univ _, rfl⟩, (hcirc' k a).symm⟩
        · rintro ⟨⟨z, t⟩, ⟨-, rfl⟩, rfl⟩
          refine ⟨_, (val_pantsLoop k (z ^ ((ε k : ℤˣ) : ℤ))).2, ?_⟩
          rw [hcirc', ← zpow_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, zpow_one]
      rw [himg]
      exact hcirc (σ k)
  have hφv : MapsTo φ (Planar.vertices 2 Planar.pantsHoles) V := by
    have key : ∀ k, φ (pantsLoop k 1 : ℂ) ∈ V := fun k => by
      rw [hcirc', one_zpow]
      exact hpt _
    intro v hv
    rw [PantsModel.vertices_eq] at hv
    simp only [(val_pantsLoop _ _).1, Circle.coe_one, mul_one] at key
    rcases hv with rfl | rfl | rfl
    · convert key 0 using 2; simp [PantsModel.pants, Planar.outerPoint]
    · convert key 1 using 2
      simp [PantsModel.pants, Planar.leftPoint, div_eq_inv_mul, sub_eq_add_neg]
    · convert key 2 using 2
      simp [PantsModel.pants, Planar.rightPoint, div_eq_inv_mul, sub_eq_add_neg]
  -- orientation
  have hO : IsOpen (Planar.openHoledDisc 2 Planar.pantsHoles) :=
    PantsModel.inner_eq ▸ PantsModel.pants.isOpen_inner
  have hOc : IsPreconnected (Planar.openHoledDisc 2 Planar.pantsHoles) :=
    PantsModel.inner_eq ▸ PantsModel.isPreconnected_inner
  have h0 : (0 : ℂ) ∈ Planar.openHoledDisc 2 Planar.pantsHoles := by
    simp [Planar.openHoledDisc, Planar.pantsHoles]
    norm_num
  have hsub' : Planar.openHoledDisc 2 Planar.pantsHoles ⊆ Planar.holedDisc 2 Planar.pantsHoles :=
    openHoledDisc_subset 2 _
  rcases preservesOrientationAt_or_conj X.finrank_eq_two X.orientation hO (hφc.mono hsub') hφinj h0
    with hpos | hneg
  · exact ⟨φ, ⟨hφc, hφinj, hφimg.symm ▸ hW, fun v hv => preservesOrientationAt_of_isPreconnected
      X.finrank_eq_two hO (hφc.mono hsub') hφinj hOc Subset.rfl h0 hpos hv, hφcirc, hφv⟩, hφimg⟩
  obtain ⟨hm1, hm2, hm3, hm4⟩ := mirror_pants
  have hmi : Function.Injective Planar.mirror := Function.LeftInverse.injective mirror_mirror
  have hmo : MapsTo Planar.mirror (Planar.openHoledDisc 2 Planar.pantsHoles)
      (Planar.openHoledDisc 2 Planar.pantsHoles) := fun v hv => hm2 ▸ mem_image_of_mem _ hv
  have hψ0 : PreservesOrientationAt X.orientation (φ ∘ Planar.mirror) 0 := by
    refine PreservesOrientationAt.comp_right (φ := φ ∘ conj) (g := fun v : ℂ => -v)
      (by simpa using hneg) ?_
    refine isOrientationPreservingAt_of_hasFDerivAt
      (L := -ContinuousLinearMap.id ℝ ℂ) ((hasFDerivAt_id (0 : ℂ)).neg)
      (Eventually.of_forall fun v => continuous_neg.continuousAt) ?_
    show 0 < LinearMap.det (-LinearMap.id : ℂ →ₗ[ℝ] ℂ)
    rw [show (-LinearMap.id : ℂ →ₗ[ℝ] ℂ) = (-1 : ℝ) • LinearMap.id from by simp,
      LinearMap.det_smul, LinearMap.det_id, Complex.finrank_real_complex]
    norm_num
  have hmc : ContinuousOn (φ ∘ Planar.mirror) (Planar.holedDisc 2 Planar.pantsHoles) :=
    hφc.comp continuous_mirror.continuousOn hm1
  have hmiO : InjOn (φ ∘ Planar.mirror) (Planar.openHoledDisc 2 Planar.pantsHoles) :=
    hφinj.comp hmi.injOn hmo
  have himg : (φ ∘ Planar.mirror) '' Planar.openHoledDisc 2 Planar.pantsHoles = W := by
    rw [image_comp, hm2, hφimg]
  refine ⟨φ ∘ Planar.mirror, ⟨hmc, hmiO, himg.symm ▸ hW, fun v hv =>
    preservesOrientationAt_of_isPreconnected X.finrank_eq_two hO (hmc.mono hsub') hmiO hOc
      Subset.rfl h0 hψ0 hv, fun C hC => ⟨(hφcirc _ (hm3 C hC)).1.comp hmi.injOn
        (mapsTo_image _ _), by rw [image_comp]; exact (hφcirc _ (hm3 C hC)).2⟩,
    hφv.comp hm4⟩, himg⟩

end BordismPresentation.Markings
