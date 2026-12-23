/-
Atlases of line bundles between Borel constructions.
-/
import Canon.Lemmas.BorelConstruction.Chart
import Canon.Lemmas.OpenCochains.ThomClass

/-!
# Line bundles between Borel constructions

An atlas of a line bundle `q : W → X` in which a group `G` acts linearly gives an atlas of the
line bundle `EG ×_G W → EG ×_G X`; the fibres of the latter are the maps `z ↦ [e, ι z]` for the
fibres `ι` of the former.

## Main definitions

* `BorelChart.lineAtlas`: the atlas.

## Main results

* `BorelChart.map_lineAtlas_thomClass`: the Thom class restricts to the class of the origin on
  every `z ↦ [e, ι z]`.
-/

open MilnorJoin MulAction Set Topology OpenCochains

namespace BorelChart

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {X W : Type}
  [TopologicalSpace X] [TopologicalSpace W] [MulAction G X] [MulAction G W] [ContinuousSMul G X]
  [ContinuousSMul G W] {q : C(W, X)} {D : Set W}

/-- The action is linear in an atlas. -/
def IsLinear (A : LineAtlas q D) : Prop :=
  ∀ (g : G) (k l : ℕ) (x : ↥(A.U k)) (hl : g • x.1 ∈ A.U l),
    ∃ a : ℂ, a ≠ 0 ∧ ∀ z, g • (A.chart k (x, z)).1 = (A.chart l (⟨g • x.1, hl⟩, a * z)).1

/-- The map `z ↦ [e, ι z]` of a fibre. -/
noncomputable def pairFibre (e : Point G) (ι : C(ℂ, W)) : C(ℂ, borelSpace G W) :=
  ⟨fun z => BorelConstruction.mk e (ι z),
    continuous_mk.comp (continuous_const.prodMk ι.continuous)⟩

variable (A : LineAtlas q D) (hq : ∀ (g : G) w, q (g • w) = g • q w)

/-- The domains of the charts between Borel constructions. -/
def lineDomain (i k : ℕ) : Set (borelSpace G X) :=
  {y | ∃ h : BorelConstruction.proj y ∈ domain G i, fibreCoord i ⟨y, h⟩ ∈ A.U k}

omit [MulAction G W] [ContinuousSMul G W] in
/-- The domains are open. -/
theorem isOpen_lineDomain (i k : ℕ) : IsOpen (lineDomain (G := G) A i k) := by
  have h : IsOpen ((BorelConstruction.proj (G := G) (X := X)) ⁻¹' domain G i) :=
    (isOpen_domain i).preimage continuous_proj
  have e : lineDomain (G := G) A i k = Subtype.val '' (fibreCoord i ⁻¹' A.U k) := by
    ext y
    exact ⟨fun ⟨hy, hk⟩ => ⟨⟨y, hy⟩, hk, rfl⟩, by rintro ⟨⟨y, hy⟩, hk, rfl⟩; exact ⟨hy, hk⟩⟩
  rw [e]
  exact h.isOpenMap_subtype_val _ ((A.isOpen k).preimage (continuous_fibreCoord i))

omit [IsTopologicalGroup G] [MulAction G W] [ContinuousSMul G X] [ContinuousSMul G W] in
/-- The domains cover. -/
theorem iUnion_lineDomain :
    ⋃ n : ℕ, lineDomain (G := G) A n.unpair.1 n.unpair.2 = univ :=
  eq_univ_of_forall fun y => by
    obtain ⟨i, hi⟩ :=
      mem_iUnion.1 (iUnion_domain.symm.subset (mem_univ (BorelConstruction.proj y)))
    obtain ⟨k, hk⟩ := mem_iUnion.1 (A.cover.symm.subset (mem_univ (fibreCoord i ⟨y, hi⟩)))
    exact mem_iUnion.2 ⟨Nat.pair i k, by
      rw [Nat.unpair_pair]
      exact ⟨hi, hk⟩⟩

variable {A}

omit [IsTopologicalGroup G] [ContinuousSMul G X] [ContinuousSMul G W] in
/-- A point over a line domain lies over the domain of the base. -/
theorem proj_mem_of_mapSpace {i k : ℕ} {w : borelSpace G W}
    (hw : mapSpace q hq w ∈ lineDomain A i k) : BorelConstruction.proj w ∈ domain G i :=
  proj_mapSpace q hq w ▸ hw.1

omit [IsTopologicalGroup G] [ContinuousSMul G X] [ContinuousSMul G W] in
/-- The coordinate of the image is the image of the coordinate. -/
theorem proj_fibreCoord {i k : ℕ} {w : borelSpace G W}
    (hw : mapSpace q hq w ∈ lineDomain A i k) :
    q (fibreCoord i ⟨w, proj_mem_of_mapSpace hq hw⟩) ∈ A.U k := by
  obtain ⟨e, x, rfl⟩ := exists_mk w
  have he : e.weight i ≠ 0 := proj_mem_domain_iff.1 (proj_mem_of_mapSpace hq hw)
  obtain ⟨h, hk⟩ := hw
  rw [fibreCoord_mk he x, hq, ← fibreCoord_mk he (q x)]
  exact hk

variable (A)

/-- The chart between Borel constructions. -/
noncomputable def lineChart (i k : ℕ) :
    ↥(lineDomain (G := G) A i k) × ℂ ≃ₜ ↥(mapSpace q hq ⁻¹' lineDomain (G := G) A i k) where
  toFun p := ⟨BorelConstruction.mk (normalRep i ⟨_, p.1.2.1⟩)
      (A.chart k (⟨fibreCoord i ⟨p.1.1, p.1.2.1⟩, p.1.2.2⟩, p.2)).1, by
    rw [mem_preimage, mapSpace_mk, A.proj_chart,
      mk_normalRep_fibreCoord ⟨p.1.1, p.1.2.1⟩]
    exact p.1.2⟩
  invFun w := (⟨mapSpace q hq w.1, w.2⟩,
    ((A.chart k).symm ⟨fibreCoord i ⟨w.1, proj_mem_of_mapSpace hq w.2⟩,
      proj_fibreCoord hq w.2⟩).2)
  left_inv p := by
    obtain ⟨⟨y, hy⟩, z⟩ := p
    refine Prod.ext (Subtype.ext ?_) ?_
    · change mapSpace q hq (BorelConstruction.mk _ _) = y
      rw [mapSpace_mk, A.proj_chart, mk_normalRep_fibreCoord ⟨y, hy.1⟩]
    · change ((A.chart k).symm ⟨fibreCoord i ⟨BorelConstruction.mk _ _, _⟩, _⟩).2 = z
      simp only [fibreCoord_mk_normalRep, Subtype.coe_eta, Homeomorph.symm_apply_apply]
  right_inv w := by
    obtain ⟨w, hw⟩ := w
    refine Subtype.ext ?_
    obtain ⟨e, x, rfl⟩ := exists_mk w
    have he : e.weight i ≠ 0 := proj_mem_domain_iff.1 hw.1
    have h1 : fibreCoord i ⟨BorelConstruction.mk e (q x), hw.1⟩ =
        q (fibreCoord i ⟨BorelConstruction.mk e x, proj_mem_domain_iff.2 he⟩) := by
      rw [fibreCoord_mk he, fibreCoord_mk he, hq]
    have h2 := (A.chart k).apply_symm_apply
      ⟨fibreCoord i ⟨BorelConstruction.mk e x, proj_mem_domain_iff.2 he⟩, proj_fibreCoord hq hw⟩
    have h3 : ((A.chart k).symm ⟨fibreCoord i ⟨BorelConstruction.mk e x,
        proj_mem_domain_iff.2 he⟩, proj_fibreCoord hq hw⟩).1 =
          ⟨fibreCoord i ⟨BorelConstruction.mk e (q x), hw.1⟩, hw.2⟩ := by
      exact Subtype.ext
        (((A.proj_chart k _).symm.trans (congrArg (fun t => q t.1) h2)).trans h1.symm)
    change BorelConstruction.mk (normalRep i ⟨BorelConstruction.proj
        (BorelConstruction.mk e (q x)), _⟩) (A.chart k
      (⟨fibreCoord i ⟨BorelConstruction.mk e (q x), _⟩, _⟩, _)).1 = BorelConstruction.mk e x
    rw [← h3, Prod.mk.eta, h2]
    exact mk_normalRep_fibreCoord (X := W) ⟨BorelConstruction.mk e x, proj_mem_domain_iff.2 he⟩
  continuous_toFun := by
    refine (continuous_mk.comp (Continuous.prodMk ?_ ?_)).subtype_mk _
    · exact (continuous_normalRep i).comp ((continuous_proj.comp
        (continuous_subtype_val.comp continuous_fst)).subtype_mk _)
    · exact continuous_subtype_val.comp ((A.chart k).continuous.comp
        ((((continuous_fibreCoord i).comp ((continuous_subtype_val.comp
          continuous_fst).subtype_mk _)).subtype_mk _).prodMk continuous_snd))
  continuous_invFun := by
    refine (((mapSpace q hq).continuous.comp continuous_subtype_val).subtype_mk _).prodMk ?_
    exact continuous_snd.comp ((A.chart k).symm.continuous.comp
      (((continuous_fibreCoord i).comp (continuous_subtype_val.subtype_mk _)).subtype_mk _))

variable (hD : ∀ (g : G) w, g • w ∈ D ↔ w ∈ D) (hA : IsLinear (G := G) A)

/-- **The atlas between Borel constructions.** -/
noncomputable def lineAtlas : LineAtlas (mapSpace q hq) (subset (G := G) D) where
  U n := lineDomain (G := G) A n.unpair.1 n.unpair.2
  isOpen n := isOpen_lineDomain A _ _
  cover := iUnion_lineDomain A
  chart n := lineChart A hq n.unpair.1 n.unpair.2
  proj_chart n p := congrArg (fun t => t.1.1) ((lineChart A hq _ _).symm_apply_apply p)
  mem_iff n p := (mk_mem_subset_iff hD).trans (A.mem_iff _ _)
  change n m y hn hm := by
    obtain ⟨g, hg, hgx⟩ := mk_eq_mk_iff.1
      ((mk_normalRep_fibreCoord ⟨y, hm.1⟩).trans (mk_normalRep_fibreCoord ⟨y, hn.1⟩).symm)
    obtain ⟨a, ha, hc⟩ := hA g m.unpair.2 n.unpair.2 ⟨_, hm.2⟩ (by rw [hgx]; exact hn.2)
    refine ⟨a, ha, fun z => ?_⟩
    change BorelConstruction.mk _ _ = BorelConstruction.mk _ _
    rw [← mk_smul_smul g, hg, hc z]
    simp only [hgx]

/-- Every `z ↦ [e, ι z]` is a fibre of the atlas between Borel constructions, up to a
non-zero scalar. -/
theorem exists_pairFibre_eq (e : Point G) (k : ℕ) (x : ↥(A.U k)) (g : ℂ) (hg : g ≠ 0) :
    ∃ (n : ℕ) (y : ↥((lineAtlas A hq hD hA).U n)) (a : ℂ), a ≠ 0 ∧
      pairFibre e ((A.fibre k x).comp (scalarMap g)) =
        ((lineAtlas A hq hD hA).fibre n y).comp (scalarMap a) := by
  obtain ⟨i, hi⟩ := exists_weight_ne_zero e
  have hmem : fibreCoord i ⟨BorelConstruction.mk e x.1, proj_mem_domain_iff.2 hi⟩ =
      (e.coord i)⁻¹ • x.1 := fibreCoord_mk hi x.1
  obtain ⟨l, hl⟩ := mem_iUnion.1 (A.cover.symm.subset (mem_univ ((e.coord i)⁻¹ • x.1)))
  obtain ⟨a, ha, hc⟩ := hA (e.coord i)⁻¹ k l x hl
  obtain ⟨n, hn₁, hn₂⟩ : ∃ n : ℕ, n.unpair.1 = i ∧ n.unpair.2 = l :=
    ⟨Nat.pair i l, by rw [Nat.unpair_pair], by rw [Nat.unpair_pair]⟩
  subst hn₁ hn₂
  have hy : BorelConstruction.mk e x.1 ∈ (lineAtlas A hq hD hA).U n :=
    ⟨proj_mem_domain_iff.2 hi, by rw [hmem]; exact hl⟩
  refine ⟨n, ⟨_, hy⟩, a * g, mul_ne_zero ha hg, ?_⟩
  ext z
  change BorelConstruction.mk e (A.chart k (x, g * z)).1 =
    BorelConstruction.mk (normalRep _ ⟨MilnorJoin.proj G e, _⟩) (A.chart _ (⟨fibreCoord _
      ⟨BorelConstruction.mk e x.1, _⟩, _⟩, a * g * z)).1
  rw [normalRep_proj hi, mul_assoc]
  simp only [hmem]
  rw [← hc, mk_smul_smul]

/-- The Thom class restricts to the class of the origin on every `z ↦ [e, ι z]`. -/
theorem map_lineAtlas_thomClass {R : Type} [CommRing R] (e : Point G) (k : ℕ) (x : ↥(A.U k))
    (g : ℂ) (hg : g ≠ 0)
    (h : MapsTo (pairFibre e ((A.fibre k x).comp (scalarMap g))) ({0}ᶜ : Set ℂ) (subset D)) :
    AlgebraicTopology.relativeCohomology.map R R 2
        (pairFibre e ((A.fibre k x).comp (scalarMap g))) h
        ((lineAtlas A hq hD hA).thomClass R) = complexClass R := by
  obtain ⟨n, y, a, ha, key⟩ := exists_pairFibre_eq A hq hD hA e k x g hg
  have h' : MapsTo (((lineAtlas A hq hD hA).fibre n y).comp (scalarMap a))
      ({0}ᶜ : Set ℂ) (subset (G := G) D) :=
    ((lineAtlas A hq hD hA).mapsTo_fibre n y).comp (mapsTo_scalarMap ha)
  rw [AlgebraicTopology.relativeCohomology.map_congr R R 2 h h' key,
    ← AlgebraicTopology.relativeCohomology.map_map R R 2 _ _
      ((lineAtlas A hq hD hA).mapsTo_fibre n y) (mapsTo_scalarMap ha),
    LineAtlas.map_fibre_thomClass, map_mul_complexClass R ha]

end BorelChart
