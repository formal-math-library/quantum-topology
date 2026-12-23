import Canon.Lemmas.Checks.TangentialTypes.GaussMaps
import Canon.Lemmas.CobordismProgram.BaseChange.CubeExtension
import Canon.Lemmas.CobordismProgram.StrictLifts.PlaneExtension

/-!
# Every vector bundle comes from a map to `BO(d)`, up to weak equivalence

The isomorphisms of planes of `ℝ^∞` with the fibres of a vector bundle of rank `d` over `X` form a
space over `X` and over `BO(d)`.  Over it the bundle is that of the map to `BO(d)`.  A map of a cube
to `X` lifts to it, with any given lift of the boundary, so that it is weakly equivalent to `X`.

## Main definitions

* `Checks.TangentialTypes.PlaneSpace ξ`: the space of isomorphisms of planes with fibres.

## Main results

* `Checks.TangentialTypes.hasCubeLifts_base`: maps of cubes to `X` lift.
* `Checks.TangentialTypes.exists_replacement`: every bundle comes from a map to `BO(d)`.
-/

open Bundle Set Topology Filter TopCat CobordismProgram CobordismProgram.Theta unitInterval
open FurtherTheorems.TangentialFibration

noncomputable section

namespace Checks.TangentialTypes

variable {d : ℕ} {X : Type} [TopologicalSpace X] (ξ : VectorBundleOfRank ℝ X d)

/-- The pullback of a bundle along a map. -/
def pulledBack {Y : Type*} [TopologicalSpace Y] (f : C(Y, X)) : VectorBundleOfRank ℝ Y d where
  E := f *ᵖ ξ.E
  addCommGroup y := ξ.addCommGroup (f y)
  module y := ξ.module (f y)
  topologicalSpaceFiber y := ξ.topologicalSpaceFiber (f y)
  fiberBundle := FiberBundle.pullback (F := EuclideanSpace ℝ (Fin d)) f
  vectorBundle := VectorBundle.pullback ℝ f

/-- Maps to the total space of a pullback. -/
theorem continuous_pulledBack_iff {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    {f : C(Y, X)} {g : Z → TotalSpace (EuclideanSpace ℝ (Fin d)) (pulledBack ξ f).E} :
    Continuous g ↔ Continuous (fun z => (g z).proj) ∧ Continuous fun z =>
      (⟨f (g z).proj, (g z).snd⟩ : TotalSpace (EuclideanSpace ℝ (Fin d)) ξ.E) :=
  (inducing_pullbackTotalSpaceEmbedding (EuclideanSpace ℝ (Fin d)) ξ.E f).continuous_iff.trans
    continuous_prodMk

/-- The points of `X` with a plane of `ℝ^∞` and an isomorphism from it to the fibre, recorded by the
images of the projected unit vectors. -/
abbrev PlaneSpace : Type :=
  {y : X × infiniteGrassmannian d × (ℕ → TotalSpace (EuclideanSpace ℝ (Fin d)) ξ.E) //
    ∃ L : y.2.1.1 ≃ₗ[ℝ] ξ.E y.1, ∀ m,
      y.2.2 m = ⟨y.1, L ⟨projColumn y.2.1 m, (projColumn_spec _ m).1⟩⟩}

/-- The plane of a point. -/
def planes : C(PlaneSpace ξ, infiniteGrassmannian d) :=
  ⟨fun y => y.1.2.1, by fun_prop⟩

/-- The point of `X` below a point. -/
def base : C(PlaneSpace ξ, X) :=
  ⟨fun y => y.1.1, by fun_prop⟩

/-- The isomorphism of a point. -/
def toFibre (y : PlaneSpace ξ) : TangentialFibre (planes ξ) y ≃ₗ[ℝ] ξ.E (base ξ y) :=
  y.2.choose

theorem toFibre_projColumn (y : PlaneSpace ξ) (m : ℕ) :
    (⟨base ξ y, toFibre ξ y ⟨projColumn (planes ξ y) m, (projColumn_spec _ m).1⟩⟩ :
      TotalSpace (EuclideanSpace ℝ (Fin d)) ξ.E) = y.1.2.2 m :=
  (y.2.choose_spec m).symm

/-- The isomorphisms of planes with fibres form a map of bundles. -/
theorem continuous_toFibre : Continuous
    fun v : TotalSpace (EuclideanSpace ℝ (Fin d)) (TangentialFibre (planes ξ)) =>
      (⟨v.proj, toFibre ξ v.proj v.snd⟩ :
        TotalSpace (EuclideanSpace ℝ (Fin d)) (pulledBack ξ (base ξ)).E) := by
  have hproj := FiberBundle.continuous_proj (EuclideanSpace ℝ (Fin d)) (TangentialFibre (planes ξ))
  refine (continuous_pulledBack_iff ξ).2 ⟨hproj, continuous_iff_continuousAt.2 fun v₀ => ?_⟩
  rw [FiberBundle.continuousAt_totalSpace]
  refine ⟨((base ξ).continuous.comp hproj).continuousAt, ?_⟩
  set e := trivializationAt (EuclideanSpace ℝ (Fin d)) ξ.E (base ξ v₀.proj) with he
  let U : Set (TotalSpace (EuclideanSpace ℝ (Fin d)) (TangentialFibre (planes ξ))) :=
    {v | base ξ v.proj ∈ e.baseSet}
  have hU : IsOpen U := e.open_baseSet.preimage ((base ξ).continuous.comp hproj)
  have hv₀ : v₀ ∈ U := mem_baseSet_trivializationAt _ _ _
  refine ContinuousOn.continuousAt (s := U) ?_ (hU.mem_nhds hv₀)
  rw [continuousOn_iff_continuous_domRestrict]
  have hp : Continuous fun v : U => planes ξ v.1.proj :=
    (planes ξ).continuous.comp (hproj.comp continuous_subtype_val)
  refine (continuous_map_of_span (fun m n => (continuous_projColumn m n).comp hp)
    (fun v => span_projColumn _) (fun m v => (projColumn_spec _ m).1)
    (fun v => (e.linearEquivAt ℝ _ v.2).toLinearMap ∘ₗ (toFibre ξ v.1.proj).toLinearMap)
    (fun m => ?_) (fun n => (continuous_apply n).comp
      ((TangentialFibre.continuous_vec (planes ξ)).comp continuous_subtype_val))
    fun v => v.1.snd.2).congr fun v => ?_
  · have hm : Continuous fun v : U => v.1.proj.1.2.2 m :=
      (continuous_apply m).comp (continuous_snd.comp (continuous_snd.comp
        (continuous_subtype_val.comp (hproj.comp continuous_subtype_val))))
    refine (continuous_snd.comp (e.continuousOn.comp_continuous hm fun v => ?_)).congr fun v => ?_
    · exact toFibre_projColumn ξ v.1.proj m ▸ e.mem_source.2 v.2
    · exact congrArg (fun z => (e z).2) (toFibre_projColumn ξ v.1.proj m).symm
  · rfl

/-- The vector of the plane of a point that goes to a vector of the fibre. -/
def fromFibre (y : PlaneSpace ξ) (v : TotalSpace (EuclideanSpace ℝ (Fin d)) ξ.E) : ℕ →₀ ℝ :=
  open scoped Classical in
  if h : v.proj = base ξ y then
    TangentialFibre.vec ((toFibre ξ y).symm (h ▸ v.snd)) else 0

/-- The vector of the plane depends continuously on the point and the vector of the fibre. -/
theorem continuous_fromFibre {Z : Type*} [TopologicalSpace Z] {y : Z → PlaneSpace ξ}
    {v : Z → TotalSpace (EuclideanSpace ℝ (Fin d)) ξ.E} (hy : Continuous y) (hv : Continuous v)
    (h : ∀ z, (v z).proj = base ξ (y z)) (n : ℕ) :
    Continuous fun z => fromFibre ξ (y z) (v z) n := by
  have hs := FurtherTheory.VectorBundleCharts.continuous_symm_of_continuous
    (E' := (pulledBack ξ (base ξ)).E) (toFibre ξ) (continuous_toFibre ξ)
  have e : ∀ z, (⟨base ξ (y z), h z ▸ (v z).snd⟩ : TotalSpace (EuclideanSpace ℝ (Fin d)) ξ.E) =
      v z := fun z => TotalSpace.ext (h z).symm (by simp)
  have hg := (continuous_pulledBack_iff ξ (f := base ξ)
    (g := fun z => ⟨y z, (h z ▸ (v z).snd : ξ.E (base ξ (y z)))⟩)).2
      ⟨hy, hv.congr fun z => (e z).symm⟩
  refine ((continuous_apply n).comp ((TangentialFibre.continuous_vec (planes ξ)).comp
    (hs.comp hg))).congr fun z => ?_
  rw [fromFibre, dif_pos (h z)]
  rfl

/-- An isomorphism onto a plane that is the inverse of a point of the space of isomorphisms gives
that point. -/
theorem eq_of_fromFibre (y : PlaneSpace ξ) {V P : infiniteGrassmannian d} {x : X}
    (hx : x = base ξ y) (e : ξ.E x ≃ₗ[ℝ] V.1) (l : V.1 ≃ₗ[ℝ] P.1) (hP : P = planes ξ y)
    (hl : ∀ m, (l ⟨projColumn V m, (projColumn_spec _ m).1⟩ : ℕ →₀ ℝ) =
      fromFibre ξ y ⟨x, e.symm ⟨projColumn V m, (projColumn_spec _ m).1⟩⟩) (m : ℕ) :
    (⟨x, e.symm (l.symm ⟨projColumn P m, (projColumn_spec _ m).1⟩)⟩ :
      TotalSpace (EuclideanSpace ℝ (Fin d)) ξ.E) = y.1.2.2 m := by
  subst hx hP
  have key : l = e.symm.trans (toFibre ξ y).symm := by
    refine LinearEquiv.toLinearMap_injective (LinearMap.ext_on_range (span_projColumn_eq_top V)
      fun m => Subtype.ext ((hl m).trans ?_))
    rw [fromFibre, dif_pos rfl]
    rfl
  subst key
  refine Eq.trans ?_ (toFibre_projColumn ξ y m)
  exact congrArg (TotalSpace.mk _) (e.symm_apply_apply _)

/-- The isomorphism of a plane with the plane of a point, through the fibre. -/
theorem exists_toPlane (y : PlaneSpace ξ) {V P : infiniteGrassmannian d} {x : X}
    (hx : x = base ξ y) (e : ξ.E x ≃ₗ[ℝ] V.1) (hP : P = planes ξ y) :
    ∃ g : V.1 ≃ₗ[ℝ] P.1, ∀ v, (g v : ℕ →₀ ℝ) = fromFibre ξ y ⟨x, e.symm v⟩ := by
  subst hx hP
  exact ⟨e.symm.trans (toFibre ξ y).symm, fun v => by
    rw [fromFibre, dif_pos rfl]
    rfl⟩

/-- Linear maps of the planes of two families that are continuous on the projected unit vectors form
a continuous map. -/
theorem continuous_linear_total {Y : Type} [TopologicalSpace Y] (V P : C(Y, infiniteGrassmannian d))
    (l : ∀ y, TangentialFibre V y ≃ₗ[ℝ] TangentialFibre P y)
    (hl : ∀ m n, Continuous fun y => TangentialFibre.vec
      (l y ⟨projColumn (V y) m, (projColumn_spec _ m).1⟩) n) :
    Continuous fun v : TotalSpace (EuclideanSpace ℝ (Fin d)) (TangentialFibre V) =>
      (⟨v.proj, l v.proj v.snd⟩ : TotalSpace (EuclideanSpace ℝ (Fin d)) (TangentialFibre P)) := by
  have hproj := FiberBundle.continuous_proj (EuclideanSpace ℝ (Fin d)) (TangentialFibre V)
  refine continuous_induced_rng.2 (hproj.prodMk ?_)
  have hp := V.continuous.comp hproj
  exact continuous_map_of_span (fun m n => (continuous_projColumn m n).comp hp)
    (fun v => span_projColumn _) (fun m v => (projColumn_spec _ m).1)
    (fun v => TangentialFibre.coords v.proj ∘ₗ (l v.proj).toLinearMap)
    (fun m => continuous_pi fun n => (hl m n).comp hproj)
    (fun n => (continuous_apply n).comp (TangentialFibre.continuous_vec V)) fun v => v.snd.2

/-- **Cubes lift** to the space of isomorphisms, with any given lift of the boundary. -/
theorem hasCubeLifts_base : BaseChange.HasCubeLifts (base ξ) := fun n F f hf₀ => by
  have hf (z : Cube.boundary (Fin n)) : F z = base ξ (f z) := (hf₀ z).symm
  obtain ⟨V, e, he, he'⟩ := exists_isomorphic (pulledBack ξ F)
  let s : C(Fin n → I, ℝ) := ⟨fun z => ∏ i, (z i * (1 - z i) : ℝ), by fun_prop⟩
  have hs : ∀ z, s z = 0 ↔ z ∈ Cube.boundary (Fin n) := fun z => by
    change ∏ i, (z i * (1 - z i) : ℝ) = 0 ↔ _
    rw [Finset.prod_eq_zero_iff]
    have h (i : Fin n) : (z i * (1 - z i) : ℝ) = 0 ↔ z i = 0 ∨ z i = 1 := by
      rw [mul_eq_zero, sub_eq_zero, eq_comm (a := (1 : ℝ)), Icc.coe_eq_zero, Icc.coe_eq_one]
    simp only [Finset.mem_univ, true_and, h]
    rfl
  classical
  let P₀ (z : Fin n → I) : infiniteGrassmannian d :=
    if hz : z ∈ Cube.boundary (Fin n) then planes ξ (f ⟨z, hz⟩) else V z
  let w (m : ℕ) (z : Fin n → I) : TotalSpace (EuclideanSpace ℝ (Fin d)) ξ.E :=
    ⟨F z, (e z).symm ⟨projColumn (V z) m, (projColumn_spec _ m).1⟩⟩
  let c (z : Fin n → I) (m k : ℕ) : ℝ :=
    if hz : z ∈ Cube.boundary (Fin n) then fromFibre ξ (f ⟨z, hz⟩) (w m z) k else 0
  have hw : ∀ m, Continuous (w m) := fun m => by
    have h : Continuous fun z => (⟨z, ⟨projColumn (V z) m, (projColumn_spec _ m).1⟩⟩ :
        TotalSpace (EuclideanSpace ℝ (Fin d)) (TangentialFibre V)) :=
      continuous_induced_rng.2 (continuous_id.prodMk
        (continuous_pi fun k => (continuous_projColumn m k).comp V.continuous))
    exact ((continuous_pulledBack_iff ξ).1 (he'.comp h)).2
  let b (z : {z | s z = 0}) : Cube.boundary (Fin n) := ⟨z, (hs z).1 z.2⟩
  have hb : Continuous b := continuous_subtype_val.subtype_mk _
  have e₁ (z : {z | s z = 0}) : P₀ z = planes ξ (f (b z)) := dif_pos (b z).2
  have e₂ (z : {z | s z = 0}) (m k : ℕ) : c z m k = fromFibre ξ (f (b z)) (w m z) k :=
    dif_pos (b z).2
  have hP₀ : ContinuousOn P₀ {z | s z = 0} := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact ((planes ξ).continuous.comp (f.continuous.comp hb)).congr fun z => (e₁ z).symm
  have hc : ContinuousOn c {z | s z = 0} := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine continuous_pi fun m => continuous_pi fun k => ?_
    exact (continuous_fromFibre ξ (f.continuous.comp hb) ((hw m).comp continuous_subtype_val)
      (fun z => hf (b z)) k).congr fun z => (e₂ z m k).symm
  have h : ∀ z, s z = 0 → ∃ g : (V z).1 ≃ₗ[ℝ] (P₀ z).1,
      ∀ m, ⇑(g ⟨projColumn (V z) m, (projColumn_spec _ m).1⟩ : ℕ →₀ ℝ) = c z m := fun z hz => by
    obtain ⟨g, hg⟩ := exists_toPlane ξ (f (b ⟨z, hz⟩)) (hf (b ⟨z, hz⟩)) (e z) (e₁ ⟨z, hz⟩)
    exact ⟨g, fun m => funext fun k => (congrArg (· k) (hg _)).trans (e₂ ⟨z, hz⟩ m k).symm⟩
  obtain ⟨P, l, hl, hlc⟩ := StrictLifts.exists_extend_planes V s hP₀ hc h
  have hl' := FurtherTheory.VectorBundleCharts.continuous_symm_of_continuous
    (E := TangentialFibre V) (E' := TangentialFibre P) l (continuous_linear_total V P l hlc)
  let q (m : ℕ) (z : Fin n → I) : TotalSpace (EuclideanSpace ℝ (Fin d)) ξ.E :=
    ⟨F z, (e z).symm ((l z).symm ⟨projColumn (P z) m, (projColumn_spec _ m).1⟩)⟩
  have hq : ∀ m, Continuous (q m) := fun m => by
    have h : Continuous fun z => (⟨z, ⟨projColumn (P z) m, (projColumn_spec _ m).1⟩⟩ :
        TotalSpace (EuclideanSpace ℝ (Fin d)) (TangentialFibre P)) :=
      continuous_induced_rng.2 (continuous_id.prodMk
        (continuous_pi fun k => (continuous_projColumn m k).comp P.continuous))
    exact ((continuous_pulledBack_iff ξ).1 (he'.comp (hl'.comp h))).2
  refine ⟨⟨fun z => ⟨(F z, P z, fun m => q m z), ⟨(l z).symm.trans (e z).symm, fun m => rfl⟩⟩,
    Continuous.subtype_mk (F.continuous.prodMk (P.continuous.prodMk (continuous_pi hq))) _⟩,
    fun z => ?_, fun z => rfl⟩
  have hz : s z = 0 := (hs _).2 z.2
  refine Subtype.ext (Prod.ext (hf z) (Prod.ext ((hl z hz).1.trans (e₁ ⟨z, hz⟩))
    (funext fun m => ?_)))
  exact eq_of_fromFibre ξ (f z) (hf z) (e z) (l z) ((hl z hz).1.trans (e₁ ⟨z, hz⟩))
    (fun m => Finsupp.ext fun k => (congrFun ((hl z hz).2 m) k).trans (e₂ ⟨z, hz⟩ m k)) m

/-- **Every bundle comes from a map to `BO(d)`, up to weak equivalence.** The bundle of a map to
`BO(d)` maps to a given bundle over `X`, isomorphically on the fibres, over a map to `X` to which
cubes lift. -/
theorem exists_replacement : ∃ (Y : Type) (_ : TopologicalSpace Y)
    (θ : C(Y, infiniteGrassmannian d)) (p : C(Y, X)) (h : ∀ y, (ofMap θ).E y ≃ₗ[ℝ] ξ.E (p y)),
    BaseChange.HasCubeLifts p ∧
      Continuous fun v : TotalSpace (EuclideanSpace ℝ (Fin d)) (ofMap θ).E =>
        (⟨p v.proj, h v.proj v.snd⟩ : TotalSpace (EuclideanSpace ℝ (Fin d)) ξ.E) :=
  ⟨PlaneSpace ξ, inferInstance, planes ξ, base ξ, toFibre ξ, hasCubeLifts_base ξ,
    ((continuous_pulledBack_iff ξ).1 (continuous_toFibre ξ)).2⟩

end Checks.TangentialTypes
