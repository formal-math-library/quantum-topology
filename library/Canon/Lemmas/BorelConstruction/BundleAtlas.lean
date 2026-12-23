/-
Atlases of equivariant line bundles and their Euler classes.
-/
import Canon.AlgebraicTopology.EquivariantEulerClass
import Canon.Lemmas.BorelConstruction.CharacterLine
import Canon.Lemmas.OpenCochains.ComplexOrientation

/-!
# Equivariant line bundles and their atlases

A countable family of linear trivializations of rank one of an equivariant vector bundle gives a
linear atlas, and the Euler class of the bundle is that of the atlas of its Borel construction.

## Main definitions

* `BorelChart.LineCover`; `BorelChart.LineCover.atlas`; `BorelChart.LineCover.borelAtlas`.

## Main results

* `BorelChart.LineCover.isEulerClass_iff`.
-/

open Bundle MilnorJoin MulAction Set Topology OpenCochains AlgebraicTopology

namespace BorelChart

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {X : Type}
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] {E : GVectorBundle.{0, 0, 0} G X}

variable (E) in
/-- A countable cover by linear trivializations of rank one. -/
structure LineCover where
  /-- The trivializations. -/
  triv : ℕ → Trivialization (Fin 1 → ℂ) (π ℂ E.Fiber)
  cover : ⋃ i, (triv i).baseSet = univ
  linear : ∀ i, ∀ y ∈ (triv i).baseSet, IsLinearMap ℂ fun v : E.Fiber y => (triv i ⟨y, v⟩).2

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X] [ContinuousSMul G X] in
/-- A translation is injective on the fibres. -/
theorem injective_linearMap_of_smul {E : X → Type} [∀ x, AddCommGroup (E x)]
    [∀ x, Module ℂ (E x)] [MulAction G (TotalSpace ℂ E)] {g : G} {x : X}
    {L : E x →ₗ[ℂ] E (g • x)} (hL : ∀ v, g • (⟨x, v⟩ : TotalSpace ℂ E) = ⟨g • x, L v⟩) :
    Function.Injective L := fun v w h => by
  have e : g • (⟨x, v⟩ : TotalSpace ℂ E) = g • (⟨x, w⟩ : TotalSpace ℂ E) := by rw [hL, hL, h]
  exact eq_of_heq (TotalSpace.mk.inj ((smul_left_cancel_iff g).1 e)).2

namespace LineCover

variable (C : LineCover E)

/-- The fibre coordinate of a trivialization as a linear map. -/
noncomputable def coord (i : ℕ) (y : ↥(C.triv i).baseSet) : E.Fiber y.1 →ₗ[ℂ] Fin 1 → ℂ :=
  (C.linear i y.1 y.2).mk'

/-- The coordinate inverts the trivialization. -/
theorem symm_apply_coord (i : ℕ) (y : ↥(C.triv i).baseSet) (v : E.Fiber y.1) :
    (C.triv i).toOpenPartialHomeomorph.symm (y.1, C.coord i y v) = ⟨y.1, v⟩ :=
  (C.triv i).symm_apply_mk_proj
    ((C.triv i).mem_source.2 y.2 : (⟨y.1, v⟩ : TotalSpace ℂ E.Fiber) ∈ (C.triv i).source)

/-- A vector is zero when its coordinate is. -/
theorem coord_eq_zero_iff (i : ℕ) (y : ↥(C.triv i).baseSet) (v : E.Fiber y.1) :
    C.coord i y v = 0 ↔ v = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, map_zero]⟩
  have e := (C.symm_apply_coord i y v).symm.trans
    ((congrArg (fun c => (C.triv i).toOpenPartialHomeomorph.symm (y.1, c))
      (h.trans (map_zero (C.coord i y)).symm)).trans (C.symm_apply_coord i y 0))
  exact eq_of_heq (TotalSpace.mk.inj e).2

/-- The chart of a trivialization. -/
noncomputable def chart (i : ℕ) :
    ↥(C.triv i).baseSet × ℂ ≃ₜ ↥(E.projMap ⁻¹' (C.triv i).baseSet) :=
  ((Homeomorph.refl _).prodCongr (Homeomorph.funUnique (Fin 1) ℂ).symm).trans
    ((C.triv i).preimageHomeomorph subset_rfl).symm

/-- A point is the point of the chart at its coordinate. -/
theorem chart_coord (i : ℕ) (y : ↥(C.triv i).baseSet) (v : E.Fiber y.1) :
    (C.chart i (y, C.coord i y v 0)).1 = ⟨y.1, v⟩ := by
  refine (congrArg (fun c => (C.triv i).toOpenPartialHomeomorph.symm (y.1, c))
    ((Homeomorph.funUnique (Fin 1) ℂ).symm_apply_apply (C.coord i y v))).trans ?_
  exact C.symm_apply_coord i y v

/-- Every point of the chart is the point of a vector of that coordinate. -/
theorem exists_chart_eq (i : ℕ) (y : ↥(C.triv i).baseSet) (z : ℂ) :
    ∃ v : E.Fiber y.1, C.coord i y v 0 = z ∧ (C.chart i (y, z)).1 = ⟨y.1, v⟩ := by
  obtain ⟨⟨⟨x, v⟩, hx⟩, hxe⟩ : ∃ w, C.chart i (y, z) = w := ⟨_, rfl⟩
  have h := congrArg (C.chart i).symm hxe
  rw [Homeomorph.symm_apply_apply] at h
  have hy : y = ⟨x, hx⟩ := (congrArg Prod.fst h).trans (Subtype.ext
    ((C.triv i).proj_toFun _ ((C.triv i).mem_source.2 hx)))
  subst hy
  exact ⟨v, (congrArg Prod.snd h).symm, congrArg Subtype.val hxe⟩

/-- A change of coordinates through a linear map is a multiplication. -/
theorem exists_scalar {i j : ℕ} {y : ↥(C.triv i).baseSet} {y' : ↥(C.triv j).baseSet}
    {L : E.Fiber y.1 →ₗ[ℂ] E.Fiber y'.1} (hL : Function.Injective L) :
    ∃ a : ℂ, a ≠ 0 ∧ ∀ v, C.coord j y' (L v) 0 = a * C.coord i y v 0 := by
  obtain ⟨v₁, hv₁, -⟩ := C.exists_chart_eq i y 1
  refine ⟨C.coord j y' (L v₁) 0, fun h => ?_, fun v => ?_⟩
  · have h1 : L v₁ = 0 := (C.coord_eq_zero_iff j y' _).1 (funext fun k => by
      rw [Subsingleton.elim k 0]
      exact h)
    rw [(map_eq_zero_iff L hL).1 h1, map_zero, Pi.zero_apply] at hv₁
    exact zero_ne_one hv₁
  · have hv : v = C.coord i y v 0 • v₁ := by
      rw [← sub_eq_zero, ← C.coord_eq_zero_iff i y]
      funext k
      rw [Subsingleton.elim k 0, map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, hv₁, smul_eq_mul,
        mul_one, sub_self, Pi.zero_apply]
    conv_lhs => rw [hv]
    rw [map_smul, map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

/-- **The atlas of the trivializations.** -/
noncomputable def atlas : LineAtlas E.projMap {z | z.snd ≠ 0} where
  U i := (C.triv i).baseSet
  isOpen i := (C.triv i).open_baseSet
  cover := C.cover
  chart := C.chart
  proj_chart i p := by
    obtain ⟨v, -, hv⟩ := C.exists_chart_eq i p.1 p.2
    rw [hv]
    rfl
  mem_iff i p := by
    obtain ⟨v, hc, hv⟩ := C.exists_chart_eq i p.1 p.2
    rw [hv, ← hc]
    exact not_congr ((C.coord_eq_zero_iff i p.1 v).symm.trans
      ⟨fun h => congrFun h 0, fun h => funext fun k => by rw [Subsingleton.elim k 0]; exact h⟩)
  change i j x hi hj := by
    obtain ⟨a, ha, h⟩ := C.exists_scalar (i := i) (j := j) (y := ⟨x, hi⟩) (y' := ⟨x, hj⟩)
      (L := LinearMap.id) fun _ _ h => h
    refine ⟨a⁻¹, inv_ne_zero ha, fun z => ?_⟩
    obtain ⟨v, hc, hv⟩ := C.exists_chart_eq i ⟨x, hi⟩ (a⁻¹ * z)
    rw [hv, ← C.chart_coord j ⟨x, hj⟩ v]
    have h' : C.coord j ⟨x, hj⟩ v 0 = z := by
      refine (h v).trans ?_
      rw [hc, mul_inv_cancel_left₀ ha]
    rw [h']

/-- The atlas is linear. -/
theorem isLinear_atlas : IsLinear (G := G) C.atlas := fun g k l x hl => by
  obtain ⟨L, hL⟩ := E.exists_linearMap_smul_mk g x.1
  obtain ⟨a, ha, h⟩ := C.exists_scalar (i := k) (j := l) (y := x) (y' := ⟨g • x.1, hl⟩)
    (injective_linearMap_of_smul hL)
  refine ⟨a, ha, fun z => ?_⟩
  obtain ⟨v, hc, hv⟩ := C.exists_chart_eq k x z
  change g • (C.chart k (x, z)).1 = (C.chart l (⟨g • x.1, hl⟩, a * z)).1
  rw [hv, ← hc, ← h, C.chart_coord, hL]

omit C in
/-- The points off the zero section are invariant. -/
theorem smul_mem_iff (g : G) (z : TotalSpace ℂ E.Fiber) :
    g • z ∈ {z : TotalSpace ℂ E.Fiber | z.snd ≠ 0} ↔
      z ∈ {z : TotalSpace ℂ E.Fiber | z.snd ≠ 0} := by
  obtain ⟨x, v⟩ := z
  obtain ⟨L, hL⟩ := E.exists_linearMap_smul_mk g x
  rw [hL]
  exact not_congr (map_eq_zero_iff L (injective_linearMap_of_smul hL))

/-- The atlas of the Borel construction. -/
noncomputable def borelAtlas :
    LineAtlas (mapSpace E.projMap E.projMap_smul) E.borelNonzero :=
  lineAtlas C.atlas E.projMap_smul smul_mem_iff C.isLinear_atlas

end LineCover

namespace LineCover

variable (C : LineCover E)

/-- The coordinate of a fibre, as an equivalence. -/
noncomputable def coordEquiv (i : ℕ) (y : ↥(C.triv i).baseSet) : E.Fiber y.1 ≃ₗ[ℂ] Fin 1 → ℂ :=
  LinearEquiv.ofBijective (C.coord i y)
    ⟨(injective_iff_map_eq_zero _).2 fun v => (C.coord_eq_zero_iff i y v).1, fun c =>
      let ⟨v, hv, _⟩ := C.exists_chart_eq i y (c 0)
      ⟨v, funext fun k => by rw [Subsingleton.elim k 0]; exact hv⟩⟩

include C in
/-- Every fibre has dimension one. -/
theorem finrank_fiber (x : X) : Module.finrank ℂ (E.Fiber x) = 1 := by
  obtain ⟨i, hi⟩ := mem_iUnion.1 (C.cover.symm ▸ mem_univ x : x ∈ ⋃ i, (C.triv i).baseSet)
  rw [(C.coordEquiv i ⟨x, hi⟩).finrank_eq, Module.finrank_fin_fun]

/-- A linear identification with a fibre is a fibre of the atlas in a scaled coordinate. -/
theorem exists_fibre_eq (k : ℕ) (y : ↥(C.triv k).baseSet)
    (φ : (Fin 1 → ℂ) ≃ₗ[ℂ] E.Fiber y.1) :
    ∃ g : ℂ, g ≠ 0 ∧ ∀ v : Fin 1 → ℂ, C.atlas.fibre k y (g * v 0) = ⟨y.1, φ v⟩ := by
  refine ⟨C.coord k y (φ fun _ => 1) 0, fun h => ?_, fun v => ?_⟩
  · have h1 : φ (fun _ => 1) = 0 := (C.coord_eq_zero_iff k y _).1 (funext fun l => by
      rw [Subsingleton.elim l 0]
      exact h)
    exact one_ne_zero (congrFun (φ.map_eq_zero_iff.1 h1) 0)
  · have hv : v = v 0 • fun _ => (1 : ℂ) := funext fun l => by
      rw [Subsingleton.elim l 0]
      simp
    have hc : C.coord k y (φ v) 0 = C.coord k y (φ fun _ => 1) 0 * v 0 := by
      conv_lhs => rw [hv]
      rw [map_smul, map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
    change (C.chart k (y, _)).1 = _
    rw [← hc, C.chart_coord]

/-- The Thom class of the atlas is a Thom class. -/
theorem isThomClass_thomClass : E.IsThomClass 1 (C.borelAtlas.thomClass ℤ) := fun p x φ => by
  obtain ⟨k, hk⟩ := mem_iUnion.1 (C.cover.symm ▸ mem_univ x : x ∈ ⋃ i, (C.triv i).baseSet)
  obtain ⟨g, hg, he⟩ := C.exists_fibre_eq k ⟨x, hk⟩ φ
  let F := pairFibre p ((C.atlas.fibre k ⟨x, hk⟩).comp (scalarMap g))
  have hF : MapsTo F ({0}ᶜ : Set ℂ) E.borelNonzero := fun z hz =>
    ⟨(p, C.atlas.fibre k ⟨x, hk⟩ (g * z)),
      ⟨trivial, C.atlas.mapsTo_fibre k _ (mul_ne_zero hg hz)⟩, rfl⟩
  have h : E.fibreFrame p x φ = F.comp oneCoord :=
    ContinuousMap.ext fun v => congrArg (BorelConstruction.mk p) (he v).symm
  have hm' : MapsTo (F.comp oneCoord) ({0}ᶜ : Set (Fin 1 → ℂ)) E.borelNonzero :=
    fun _ hv => hF (mapsTo_oneCoord hv)
  rw [relativeCohomology.map_congr ℤ ℤ 2 (E.mapsTo_fibreFrame p x φ) hm' h,
    ← relativeCohomology.map_map ℤ ℤ 2 _ _ hF mapsTo_oneCoord,
    show relativeCohomology.map ℤ ℤ 2 F hF (C.borelAtlas.thomClass ℤ) = complexClass ℤ from
      map_lineAtlas_thomClass C.atlas E.projMap_smul smul_mem_iff C.isLinear_atlas p k _ g hg hF]
  exact complexGenerator_one.symm

/-- The multiples of a vector other than zero are a fibre of the atlas in a scaled coordinate. -/
theorem exists_fibre_smul (k : ℕ) (y : ↥(C.triv k).baseSet) {w : E.Fiber y.1} (hw : w ≠ 0) :
    ∃ g : ℂ, g ≠ 0 ∧ ∀ t : ℂ, C.atlas.fibre k y (g * t) = ⟨y.1, t • w⟩ := by
  refine ⟨C.coord k y w 0, fun h => hw ((C.coord_eq_zero_iff k y w).1 (funext fun l => by
    rw [Subsingleton.elim l 0]
    exact h)), fun t => ?_⟩
  change (C.chart k (y, _)).1 = _
  rw [← C.chart_coord k y (t • w), map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

/-- The zero vectors are the zero points of the atlas. -/
theorem fibre_zero (k : ℕ) (y : ↥(C.triv k).baseSet) : C.atlas.fibre k y 0 = ⟨y.1, 0⟩ := by
  have h : C.coord k y 0 0 = 0 := by rw [map_zero]; rfl
  change (C.chart k (y, 0)).1 = _
  rw [← C.chart_coord k y 0, h]

/-- A class of multiples of a vector other than zero is a fibre of the atlas between Borel
constructions. -/
theorem exists_borelFibre_smul (p : Point G) {x : X} {w : E.Fiber x} (hw : w ≠ 0) :
    ∃ (n : ℕ) (y : ↥(C.borelAtlas.U n)) (a : ℂ), a ≠ 0 ∧
      ∀ t : ℂ, BorelConstruction.mk p (⟨x, t • w⟩ : TotalSpace ℂ E.Fiber) =
        C.borelAtlas.fibre n y (a * t) := by
  obtain ⟨k, hk⟩ := mem_iUnion.1 (C.cover.symm ▸ mem_univ x : x ∈ ⋃ i, (C.triv i).baseSet)
  obtain ⟨g, hg, he⟩ := C.exists_fibre_smul k ⟨x, hk⟩ hw
  obtain ⟨n, y, a, ha, h⟩ := exists_pairFibre_eq C.atlas E.projMap_smul smul_mem_iff
    C.isLinear_atlas p k ⟨x, hk⟩ g hg
  exact ⟨n, y, a, ha, fun t => (congrArg (BorelConstruction.mk p) (he t)).symm.trans
    (congrFun (congrArg (fun F : C(ℂ, borelSpace G (TotalSpace ℂ E.Fiber)) => ⇑F) h) t)⟩

/-- The zero section of the Borel construction. -/
theorem zeroSection_mk (p : Point G) (x : X) :
    C.borelAtlas.zeroSection (BorelConstruction.mk p x) =
      BorelConstruction.mk p (⟨x, 0⟩ : TotalSpace ℂ E.Fiber) := by
  obtain ⟨k, hk⟩ := mem_iUnion.1 (C.cover.symm ▸ mem_univ x : x ∈ ⋃ i, (C.triv i).baseSet)
  obtain ⟨n, y, a, -, h⟩ := exists_pairFibre_eq C.atlas E.projMap_smul smul_mem_iff
    C.isLinear_atlas p k ⟨x, hk⟩ 1 one_ne_zero
  have h0 : BorelConstruction.mk p (⟨x, 0⟩ : TotalSpace ℂ E.Fiber) =
      C.borelAtlas.zeroOn n y := by
    have e := congrFun (congrArg
      (fun F : C(ℂ, borelSpace G (TotalSpace ℂ E.Fiber)) => ⇑F) h) 0
    change BorelConstruction.mk p (C.atlas.fibre k ⟨x, hk⟩ (1 * 0)) =
      C.borelAtlas.fibre n y (a * 0) at e
    rw [mul_zero, mul_zero] at e
    exact (congrArg (BorelConstruction.mk p) (C.fibre_zero k ⟨x, hk⟩)).symm.trans e
  have hy : BorelConstruction.mk p x = y.1 :=
    (congrArg (mapSpace E.projMap E.projMap_smul) h0).trans (C.borelAtlas.proj_chart n (y, 0))
  exact (congrArg (⇑C.borelAtlas.zeroSection) hy).trans
    ((C.borelAtlas.zeroSection_apply n y).trans h0.symm)

/-- A Thom class is that of the atlas. -/
theorem eq_thomClass {v : relativeCohomology ℤ (borelSpace G (TotalSpace ℂ E.Fiber)) ℤ
    E.borelNonzero 2} (hv : E.IsThomClass 1 v) : v = C.borelAtlas.thomClass ℤ := by
  refine C.borelAtlas.eq_thomClass fun n y => ?_
  let b : ↥(C.triv n.unpair.2).baseSet := ⟨fibreCoord n.unpair.1 ⟨y.1, y.2.1⟩, y.2.2⟩
  let p : Point G := normalRep n.unpair.1 ⟨_, y.2.1⟩
  let s : C(ℂ, Fin 1 → ℂ) := ⟨fun z _ => z, by fun_prop⟩
  have hs : MapsTo s ({0}ᶜ : Set ℂ) ({0}ᶜ : Set (Fin 1 → ℂ)) :=
    fun _ hz h => hz (congrFun h 0)
  let φ := (C.coordEquiv n.unpair.2 b).symm
  have e : C.borelAtlas.fibre n y = (E.fibreFrame p b.1 φ).comp s := by
    refine ContinuousMap.ext fun z => congrArg (BorelConstruction.mk p) ?_
    have h : C.coord n.unpair.2 b (φ fun _ => z) = fun _ => z :=
      (C.coordEquiv n.unpair.2 b).apply_symm_apply _
    change (C.chart n.unpair.2 (b, z)).1 = ⟨b.1, φ fun _ => z⟩
    rw [← C.chart_coord n.unpair.2 b, h]
  have hm : MapsTo ((E.fibreFrame p b.1 φ).comp s) ({0}ᶜ : Set ℂ) E.borelNonzero :=
    fun _ hz => E.mapsTo_fibreFrame p b.1 φ (hs hz)
  rw [relativeCohomology.map_congr ℤ ℤ 2 (C.borelAtlas.mapsTo_fibre n y) hm e,
    ← relativeCohomology.map_map ℤ ℤ 2 _ _ (E.mapsTo_fibreFrame p b.1 φ) hs]
  refine (congrArg _ ((hv p b.1 φ).trans complexGenerator_one)).trans ?_
  exact relativeCohomology.map_map_of_comp_eq_id ℤ ℤ 2 oneCoord s mapsTo_oneCoord hs rfl _

/-- **The Euler class is that of the atlas.** -/
theorem isEulerClass_iff (c : singularCohomologyB ℤ (borelSpace G X) ℤ 2) :
    E.IsEulerClass 1 c ↔ c = C.borelAtlas.euler ℤ := by
  obtain ⟨η, hη⟩ := Submodule.Quotient.mk_surjective _ (C.borelAtlas.thomClass ℤ)
  have he := C.borelAtlas.eulerClass_zeroSection η hη
  have hf : relativeCohomology.forget ℤ (borelSpace G (TotalSpace ℂ E.Fiber)) ℤ
      E.borelNonzero 2 (C.borelAtlas.thomClass ℤ) = absoluteClass η := by
    rw [← hη]
    rfl
  constructor
  · rintro ⟨-, u, hu, -, hc⟩
    rw [C.eq_thomClass hu] at hc
    rw [← he, eulerClass, ← hf, ← hc]
    exact (map_section_map C.borelAtlas.comp_zeroSection c).symm
  · rintro rfl
    refine ⟨C.finrank_fiber, _, C.isThomClass_thomClass, fun v => C.eq_thomClass, ?_⟩
    rw [← he, eulerClass]
    exact (map_map_section C.borelAtlas.zeroSection_comp_homotopic _).trans hf.symm

end LineCover

end BorelChart
