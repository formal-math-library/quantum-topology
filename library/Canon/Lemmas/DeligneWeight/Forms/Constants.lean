/-
The smooth forms off a normal crossings divisor as a resolution of the constants.
-/
import Canon.Lemmas.DeligneWeight.Comparison.Resolution
import Canon.Lemmas.DeligneWeight.Forms.Fine
import Canon.Lemmas.DeligneWeight.Forms.Germ
import Canon.Lemmas.Manifold.DifferentialForm.Constant

/-!
# The constants as forms

The constant functions on an open part `U` of a manifold are forms of degree `0`.  By the Poincaré
lemma, on the complement of a normal crossings divisor the smooth forms are a resolution of the
constants.

## Main definitions

* `FurtherNotions.DeligneWeight.openForms.const I U`: the constant functions as forms.
* `FurtherNotions.DeligneWeight.openForms.constHom I U`: the map from the complex of constants.

## Main results

* `FurtherNotions.DeligneWeight.isLocalQuasiIso_constHom`
-/

open Set Filter TopologicalSpace
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherNotions.DeligneWeight

universe u

namespace openForms

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] (U : Opens M)

open Classical in
/-- The **constant functions** on `U`, as forms of degree `0`. -/
def const : ℂ →+ openForms I U := .mk' (fun c => ⟨fun
    | 0 => fun x => if x ∈ U then .constOfIsEmpty ℝ (TangentSpace I x) (Fin 0) c else 0
    | _ + 1 => 0, fun k x => by
      cases k with
      | zero =>
        refine ⟨fun hx => IsSmoothFormAt.congr (η := fun x => .constOfIsEmpty ℝ _ (Fin 0) c) ?_ ?_,
          fun hx => if_neg hx⟩
        · rw [IsSmoothFormAt, Manifold.formInChart_constOfIsEmpty]
          exact contDiffWithinAt_const
        · filter_upwards [U.2.mem_nhds hx] with y hy
          exact (if_pos hy).symm
      | succ k => exact ⟨fun _ => .zero, fun _ => rfl⟩⟩) fun c c' =>
  Subtype.ext <| funext fun k => funext fun x => ContinuousAlternatingMap.ext fun v => by
    cases k with
    | zero =>
      change (if x ∈ U then _ else _ : TangentSpace I x [⋀^Fin 0]→L[ℝ] ℂ) v =
        (if x ∈ U then _ else _ : TangentSpace I x [⋀^Fin 0]→L[ℝ] ℂ) v +
          (if x ∈ U then _ else _ : TangentSpace I x [⋀^Fin 0]→L[ℝ] ℂ) v
      split_ifs <;> simp
    | succ k => exact (add_zero 0).symm

variable {I U} {x : M} {c : ℂ}

theorem const_apply (hx : x ∈ U) :
    (const I U c).1 0 x = .constOfIsEmpty ℝ (TangentSpace I x) (Fin 0) c :=
  if_pos hx

theorem const_mem_ofDegree : const I U c ∈ ofDegree I U 0 := fun k hk => by
  cases k with
  | zero => exact (hk rfl).elim
  | succ k => rfl

/-- Constant functions are closed. -/
theorem deriv_const : deriv U (const I U c) = 0 := by
  refine Subtype.ext <| funext fun k => ?_
  rcases k with _ | _ | k
  · rfl
  · funext x
    by_cases hx : x ∈ U
    · refine (deriv_apply _ hx).trans ((Manifold.extDeriv_congr_of_eventuallyEq ?_).trans
        (congrFun (Manifold.extDeriv_constOfIsEmpty_const c) x))
      filter_upwards [U.2.mem_nhds hx] with y hy
      exact const_apply hy
    · exact ((deriv U _).2 _ x).2 hx
  · exact deriv_apply_eq_zero rfl

variable (I U) in
/-- The **constants as forms** of degree `0` on `U`. -/
abbrev constHom : (LocalComplex.constants (U : Set M) ℂ).Hom ((localComplex I U).restrict U) where
  f := const I U
  f_d c := (map_zero _).trans deriv_const.symm
  f_mem {V n m c} hc := by
    rcases eq_or_ne c 0 with rfl | hc0
    · rw [map_zero]
      exact zero_mem _
    obtain ⟨h, h'⟩ := LocalComplex.mem_constants.1 hc
    obtain rfl : n = 0 := not_not.1 fun hn => hc0 (h hn)
    exact mem_localComplex.2 ⟨const_mem_ofDegree, fun hm k x hx =>
      (hc0 (h' hm (image_nonempty.1 ⟨x, hx⟩))).elim⟩

/-- A form of degree `k` vanishes near a point if its entry of this degree does. -/
theorem mem_vanishing_singleton {k : ℕ} {α : openForms I U} (hα : α ∈ ofDegree I U k) :
    α ∈ vanishing I U {x} ↔ ∀ᶠ y in 𝓝 x, α.1 k y = 0 := by
  refine ⟨fun h => h k x rfl, fun h l y hy => ?_⟩
  rcases eq_or_ne l k with rfl | hl
  · exact hy ▸ h
  · exact Eventually.of_forall (congrFun (hα l (by exact_mod_cast hl)))

/-- The forms of degree `k` on `U` that vanish near the point `x` of `U`. -/
theorem mem_germComplex_restrict {x : (U : Set M)} {k : ℕ} {α : openForms I U} :
    α ∈ (((localComplex I U).restrict U).germComplex x).weight k (-1) ↔
      α ∈ ofDegree I U k ∧ α ∈ vanishing I U {x.1} := by
  refine ⟨fun ⟨N, hN, h⟩ => ?_, fun ⟨h, h'⟩ => ?_⟩
  · obtain ⟨h, h'⟩ := mem_localComplex.1 h
    exact ⟨h, fun l y hy => h' (by decide) l y ⟨x, mem_of_mem_nhds hN, hy.symm⟩⟩
  · refine ⟨_, continuous_subtype_val.continuousAt (eventually_eventually_nhds.2 (h' k x rfl)),
      mem_localComplex.2 ⟨h, fun _ l => ?_⟩⟩
    rintro _ ⟨y, hy, rfl⟩
    exact (mem_vanishing_singleton h).2 hy l y rfl

end openForms

variable {d : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin (2 * d))) M] [IsManifold (𝓡 (2 * d)) ∞ M] [T2Space M]
  {D : Set M}

/-- **The Poincaré lemma off a divisor**: the forms on the complement of a normal crossings divisor
are a resolution of the constants. -/
theorem isLocalQuasiIso_constHom (hD : IsNormalCrossings d D) :
    (openForms.constHom (𝓡 (2 * d)) hD.compl).IsLocalQuasiIso 0 := by
  refine LocalComplex.isLocalQuasiIso_of_constants (fun x c hc => ?_) fun x n α hα => ?_
  · obtain ⟨β, -, h⟩ := FilteredComplex.mem_coboundaries.1 hc
    have h1 : (openForms.const (𝓡 (2 * d)) hD.compl c).1 0 x - 0 = 0 :=
      (((openForms.mem_germComplex_restrict (k := 0)).1 h).2 0 x rfl).self_of_nhds
    rw [openForms.const_apply x.2, sub_zero] at h1
    exact congrArg (fun η => η 0) h1
  · obtain ⟨⟨N, hN, hαN⟩, hdα⟩ := FilteredComplex.mem_cocycles.1 hα
    have hn := (openForms.mem_localComplex.1 hαN).1
    obtain hn' | ⟨q, rfl⟩ : n < 0 ∨ ∃ q : ℕ, n = q :=
      (lt_or_ge n 0).imp_right Int.eq_ofNat_of_zero_le
    · have h0 : α = 0 := Subtype.ext <| funext fun q => hn q (by omega)
      exact ⟨0, fun _ => rfl, by simp [h0, zero_mem]⟩
    obtain ⟨-, h⟩ := (openForms.mem_germComplex_restrict (k := q + 1)).1 hdα
    obtain ⟨e, T, he, hx⟩ := hD x.1
    cases q with
    | zero =>
      obtain ⟨f, hf⟩ := he.exists_eq_constLogForm hx hn h
      have hf0 := sub_mem hn (openForms.const_mem_ofDegree (c := f 0))
      refine ⟨f 0, fun h => (h rfl).elim, FilteredComplex.mem_coboundaries_of_weight
        (openForms.mem_germComplex_restrict.2
          ⟨hf0, (openForms.mem_vanishing_singleton (k := 0) hf0).2 ?_⟩)⟩
      filter_upwards [hf, hD.compl.2.mem_nhds x.2] with y hy hyD
      change α.1 0 y - (openForms.const (𝓡 (2 * d)) hD.compl (f 0)).1 0 y = 0
      rw [hy hyD, openForms.const_apply hyD]
      exact ContinuousAlternatingMap.ext fun v =>
        sub_eq_zero.2 (congrArg f (Subsingleton.elim _ _))
    | succ q =>
      obtain ⟨f, hf, c, hc, hcf, u, hu, h⟩ := he.exists_eq_constLogForm_add hx hn h
      have hf0 : f = 0 := by
        ext v
        rw [← hf]
        exact f.map_coord_zero 0 (funext fun i => (coordinates_apply (v 0) i).trans
          (if_neg fun h => x.2 ((he.mem_iff _ hx).2 ⟨i, Finset.mem_filter.1 h⟩)))
      have hc0 : c ∈ openForms.vanishing (𝓡 (2 * d)) hD.compl {x.1} := by
        refine (openForms.mem_vanishing_singleton (k := q + 1) (by simpa using hc)).2 ?_
        filter_upwards [hcf, hD.compl.2.mem_nhds x.2] with y hy hyD
        rw [hy hyD, hf0]
        rfl
      have hdu := openForms.deriv_mem_ofDegree hu
      refine ⟨0, fun _ => rfl, FilteredComplex.mem_coboundaries.2 ⟨u, ⟨univ, Filter.univ_mem,
        openForms.mem_localComplex.2 ⟨by simpa using hu, fun h => h.false.elim⟩⟩,
        openForms.mem_germComplex_restrict.2
          ⟨sub_mem (by simpa using hn) (by simpa using hdu), ?_⟩⟩⟩
      simpa [sub_add_eq_sub_sub_swap] using add_mem h hc0

end FurtherNotions.DeligneWeight
