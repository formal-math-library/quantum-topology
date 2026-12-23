/-
The plane bundle of a two-dimensional representation over a Borel construction.
-/
import Canon.Lemmas.BorelConstruction.Homotopy
import Canon.Lemmas.OpenCochains.QuadAtlas

/-!
# The plane bundle of a representation

An action of `G` on a space `V ≅ ℂ × ℂ` by linear maps gives a plane bundle
`EG ×_G (X × V) → EG ×_G X` with the zero section `[e, x] ↦ [e, (x, 0)]`.

## Main definitions

* `BorelChart.planeAtlas`: the atlas; `BorelChart.planeZero`: the zero section.

## Main results

* `BorelChart.comp_planeZero`, `BorelChart.planeZero_comp_homotopic`.
* `BorelChart.map_pairPlane_thomClass`: the Thom class restricts to the class of the origin on
  every fibre `z ↦ [e, (x, z)]`.
-/

open MilnorJoin MulAction Set Topology OpenCochains AlgebraicTopology

namespace BorelChart

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {X V : Type}
  [TopologicalSpace X] [TopologicalSpace V] [MulAction G X] [MulAction G V] [ContinuousSMul G X]
  [ContinuousSMul G V]

variable (G X) in
/-- The equivariant projection of a product with a representation. -/
def planeProj (V : Type) [TopologicalSpace V] [MulAction G V] :
    C(borelSpace G (X × V), borelSpace G X) :=
  mapSpace ⟨Prod.fst, continuous_fst⟩ fun _ _ => rfl

/-- The classes of the pairs off the zero section. -/
def offPlaneZero (e : ℂ × ℂ ≃ₜ V) : Set (borelSpace G (X × V)) :=
  subset {p | p.2 ≠ e 0}

/-- An action is linear in linear coordinates. -/
def IsLinearPlane (e : ℂ × ℂ ≃ₜ V) : Prop :=
  ∀ g : G, ∃ L : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ), Function.Injective L ∧ ∀ z, g • e z = e (L z)

variable {e : ℂ × ℂ ≃ₜ V} (he : IsLinearPlane (G := G) e)

include he

omit [TopologicalSpace G] [IsTopologicalGroup G] [ContinuousSMul G V] in
/-- The origin is fixed. -/
theorem smul_apply_zero (g : G) : g • e 0 = e 0 := by
  obtain ⟨L, -, hL⟩ := he g
  rw [hL, map_zero]

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X] [ContinuousSMul G X]
  [ContinuousSMul G V] in
/-- The points off the zero section are invariant. -/
theorem smul_mem_iff (g : G) (p : X × V) : (g • p).2 ≠ e 0 ↔ p.2 ≠ e 0 := by
  rw [Prod.smul_snd]
  exact not_congr ⟨fun h => (smul_left_cancel_iff g).1 (h.trans (smul_apply_zero he g).symm),
    fun h => by rw [h, smul_apply_zero he]⟩

omit [ContinuousSMul G X] [ContinuousSMul G V] he in
/-- The part of the base over a domain of `BG` is open. -/
theorem isOpen_planeDomain (i : ℕ) :
    IsOpen ((BorelConstruction.proj (G := G) (X := X)) ⁻¹' domain G i) :=
  (isOpen_domain i).preimage continuous_proj

omit [IsTopologicalGroup G] [ContinuousSMul G X] [ContinuousSMul G V] he in
/-- A point over the part of a domain lies over the domain. -/
theorem proj_mem_of_planeProj {i : ℕ} {w : borelSpace G (X × V)}
    (hw : BorelConstruction.proj (planeProj G X V w) ∈ domain G i) :
    BorelConstruction.proj w ∈ domain G i := by
  obtain ⟨a, p, rfl⟩ := exists_mk w
  exact hw

omit he in
/-- The chart over a domain. -/
noncomputable def planeChart (e : ℂ × ℂ ≃ₜ V) (i : ℕ) :
    ↥((BorelConstruction.proj (G := G) (X := X)) ⁻¹' domain G i) × (ℂ × ℂ) ≃ₜ
      ↥(planeProj G X V ⁻¹' ((BorelConstruction.proj (G := G) (X := X)) ⁻¹' domain G i)) where
  toFun p := ⟨BorelConstruction.mk (normalRep i ⟨_, p.1.2⟩) (fibreCoord i p.1, e p.2), by
    rw [mem_preimage, planeProj, mapSpace_mk]
    change BorelConstruction.mk _ (fibreCoord i p.1) ∈ _
    rw [mk_normalRep_fibreCoord p.1]
    exact p.1.2⟩
  invFun w := (⟨planeProj G X V w.1, w.2⟩,
    e.symm (fibreCoord i ⟨w.1, proj_mem_of_planeProj w.2⟩).2)
  left_inv p := by
    refine Prod.ext (Subtype.ext ?_) ?_
    · change BorelConstruction.mk _ (fibreCoord i p.1) = _
      exact mk_normalRep_fibreCoord p.1
    · simp [fibreCoord_mk_normalRep]
  right_inv w := by
    obtain ⟨w, hw⟩ := w
    refine Subtype.ext ?_
    obtain ⟨a, ⟨x, v⟩, rfl⟩ := exists_mk w
    have ha : a.weight i ≠ 0 := proj_mem_domain_iff.1 hw
    change BorelConstruction.mk (normalRep i ⟨BorelConstruction.proj
      (BorelConstruction.mk a x), _⟩) (fibreCoord i ⟨BorelConstruction.mk a x, _⟩,
        e (e.symm (fibreCoord i ⟨BorelConstruction.mk a (x, v), _⟩).2)) = _
    rw [e.apply_symm_apply, fibreCoord_mk ha, fibreCoord_mk ha]
    exact (congrArg (fun t => BorelConstruction.mk t ((a.coord i)⁻¹ • x, ((a.coord i)⁻¹ • v)))
      (normalRep_proj ha)).trans (mk_smul_smul _ a (x, v))
  continuous_toFun := by
    refine (continuous_mk.comp (Continuous.prodMk ?_ ?_)).subtype_mk _
    · exact (continuous_normalRep i).comp ((continuous_proj.comp
        (continuous_subtype_val.comp continuous_fst)).subtype_mk _)
    · exact ((continuous_fibreCoord i).comp continuous_fst).prodMk
        (e.continuous.comp continuous_snd)
  continuous_invFun := by
    refine (((planeProj G X V).continuous.comp continuous_subtype_val).subtype_mk _).prodMk ?_
    exact e.symm.continuous.comp (continuous_snd.comp
      ((continuous_fibreCoord i).comp (continuous_subtype_val.subtype_mk _)))

variable (X) in
/-- **The atlas of the plane bundle.** -/
noncomputable def planeAtlas : QuadAtlas (planeProj G X V) (offPlaneZero (X := X) e) where
  U i := (BorelConstruction.proj (G := G) (X := X)) ⁻¹' domain G i
  isOpen := isOpen_planeDomain
  cover := by rw [← preimage_iUnion, iUnion_domain, preimage_univ]
  chart := planeChart e
  proj_chart i p := congrArg (fun t => t.1.1) ((planeChart e i).symm_apply_apply p)
  mem_iff i p := (mk_mem_subset_iff fun g q => smul_mem_iff he g q).trans
    (not_congr e.injective.eq_iff)
  change i j y hi hj := by
    obtain ⟨g, hg, hgx⟩ := mk_eq_mk_iff.1
      ((mk_normalRep_fibreCoord ⟨y, hj⟩).trans (mk_normalRep_fibreCoord ⟨y, hi⟩).symm)
    obtain ⟨L, hL, hc⟩ := he g
    refine ⟨L, hL, fun z => ?_⟩
    change BorelConstruction.mk _ _ = BorelConstruction.mk _ _
    rw [← mk_smul_smul g, hg, Prod.smul_mk, hgx, hc]

omit he in
/-- The map `z ↦ [a, (x, z)]` of a fibre. -/
noncomputable def pairPlane (e : ℂ × ℂ ≃ₜ V) (a : Point G) (x : X) :
    C(ℂ × ℂ, borelSpace G (X × V)) :=
  ⟨fun z => BorelConstruction.mk a (x, e z),
    continuous_mk.comp (continuous_const.prodMk (continuous_const.prodMk e.continuous))⟩

/-- The Thom class restricts to the class of the origin on every fibre `z ↦ [a, (x, z)]`. -/
theorem map_pairPlane_thomClass {R : Type} [CommRing R] (a : Point G) (x : X)
    (h : MapsTo (pairPlane e a x) offQuad (offPlaneZero (X := X) e)) :
    relativeCohomology.map R R 4 (pairPlane e a x) h ((planeAtlas X he).thomClass R) =
      quadClass R := by
  obtain ⟨i, hi⟩ := exists_weight_ne_zero a
  have hy : BorelConstruction.mk a x ∈ (planeAtlas X he).U i := proj_mem_domain_iff.2 hi
  obtain ⟨L, hL, hc⟩ := he (a.coord i)⁻¹
  have key : pairPlane e a x =
      ((planeAtlas X he).fibre i ⟨_, hy⟩).comp (L : C(ℂ × ℂ, ℂ × ℂ)) := by
    ext z
    change BorelConstruction.mk a (x, e z) = BorelConstruction.mk
      (normalRep i ⟨MilnorJoin.proj G a, _⟩) (fibreCoord i ⟨BorelConstruction.mk a x, _⟩, e (L z))
    rw [normalRep_proj hi, fibreCoord_mk hi, ← hc, ← Prod.smul_mk, mk_smul_smul]
  have h' : MapsTo (((planeAtlas X he).fibre i ⟨_, hy⟩).comp (L : C(ℂ × ℂ, ℂ × ℂ)))
      offQuad (offPlaneZero (X := X) e) :=
    fun _ hz => (planeAtlas X he).mapsTo_fibre i _ (mapsTo_linear_offQuad hL hz)
  rw [relativeCohomology.map_congr R R 4 h h' key,
    ← relativeCohomology.map_map R R 4 _ _ ((planeAtlas X he).mapsTo_fibre i ⟨_, hy⟩)
      (mapsTo_linear_offQuad hL),
    QuadAtlas.map_fibre_thomClass]
  exact map_linear_quadClass R hL _

variable (X) in
/-- The zero section. -/
noncomputable def planeZero : C(borelSpace G X, borelSpace G (X × V)) :=
  mapSpace ⟨fun x => (x, e 0), by fun_prop⟩ fun g x => by
    change (g • x, e 0) = (g • x, g • e 0)
    rw [smul_apply_zero he]

omit [IsTopologicalGroup G] [ContinuousSMul G X] [ContinuousSMul G V] in
/-- The zero section is a section. -/
theorem comp_planeZero :
    (planeProj G X V).comp (planeZero X he) = ContinuousMap.id (borelSpace G X) := by
  ext y
  obtain ⟨a, x, rfl⟩ := exists_mk y
  rfl

/-- The bundle deforms onto the zero section. -/
theorem planeZero_comp_homotopic :
    ((planeZero X he).comp (planeProj G X V)).Homotopic
      (ContinuousMap.id (borelSpace G (X × V))) := by
  have h0 : ∀ (g : G) (p : X × V), ((g • p).1, e 0) = g • (p.1, e 0) := fun g p => by
    change ((g • p.1 : X), e 0) = ((g • p.1 : X), g • e 0)
    rw [smul_apply_zero he]
  have e₀ : (planeZero X he).comp (planeProj G X V) =
      mapSpace ⟨fun p : X × V => (p.1, e 0), by fun_prop⟩ h0 := by
    ext y
    obtain ⟨a, p, rfl⟩ := exists_mk y
    rfl
  have e₁ : mapSpace (G := G) (ContinuousMap.id (X × V)) (fun _ _ => rfl) =
      ContinuousMap.id (borelSpace G (X × V)) := by
    ext y
    obtain ⟨a, p, rfl⟩ := exists_mk y
    rfl
  rw [e₀, ← e₁]
  refine homotopic_mapSpace
    ⟨fun p => (p.2.1, e (((p.1 : ℝ) : ℂ) • e.symm p.2.2)), by fun_prop⟩ ?_ _ _ (fun p => ?_)
    fun p => ?_
  · rintro g t ⟨x, v⟩
    obtain ⟨L, -, hL⟩ := he g
    change (g • x, e (((t : ℝ) : ℂ) • e.symm (g • v))) =
      (g • x, g • e (((t : ℝ) : ℂ) • e.symm v))
    conv_lhs => rw [← e.apply_symm_apply v, hL, e.symm_apply_apply]
    rw [hL, L.map_smul]
  · simp
  · simp

end BorelChart
