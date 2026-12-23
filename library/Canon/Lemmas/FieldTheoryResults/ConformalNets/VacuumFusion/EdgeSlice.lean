/-
The slice of a window of the circle, read on a representation of the window.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.FusionDefectVacuum.FusedAlgebras
import Canon.Lemmas.FieldTheoryResults.ConformalNets.FusionDefectVacuum.MiddleSlice

/-!
# The slice along an edge

A family in an arc `F` of a window that compresses what commutes with two subarcs into the
commutant of `F` does the same on any space with a representation of the window: its image
compresses what commutes with the images of the two subarcs into what commutes with the image
of `F`, faithfully.

## Main results

* `FieldTheoryResults.ConformalNets.exists_compresses_slice`: the compression.
-/

open VonNeumannAlgebra ConformalNet
open scoped InnerProductSpace

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

variable {B : Net} {V : B.CircleRep} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

/-- **A slice of the circle slices every representation of the window.** -/
theorem exists_compresses_slice {Jw : Interval} (hw : Jw.hi - Jw.lo < 4)
    (π : (B.alg Jw).Elements →⋆ₐ[ℂ] (H →L[ℂ] H)) {ι : Type} {T : ι → (H →L[ℂ] V.space)}
    (hT : IsResolution T) (hTπ : ∀ p x v, T p (π x v) = V.act Jw hw x (T p v))
    {F A₀ G : Interval} (hF : F.hi - F.lo < 4) (hA : A₀.hi - A₀.lo < 4) (hG : G.hi - G.lo < 4)
    (iF : Interval.Emb F Jw) (hiF : ∀ t, (iF t : ℝ) = t)
    (iA : Interval.Emb A₀ Jw) (hiA : ∀ t, (iA t : ℝ) = t)
    (iG : Interval.Emb G Jw) (hiG : ∀ t, (iG t : ℝ) = t)
    {κ : Type} (r : κ → (B.alg F).Elements) (hr : IsResolution fun k => V.act F hF (r k))
    (hslice : ∀ g, (∀ a ∈ V.algebra A₀ hA, a * g = g * a) →
      (∀ a ∈ V.algebra G hG, a * g = g * a) →
        (∃ y ∈ (V.algebra F hF).commutant, Compresses (fun k => V.act F hF (r k)) g y) ∧
          ((∀ k, g ∘L V.act F hF (r k) = 0) → g = 0)) :
    (IsResolution fun k => π (B.map iF (r k))) ∧
      ∀ Z : H →L[ℂ] H, (∀ x, π (B.map iA x) * Z = Z * π (B.map iA x)) →
        (∀ x, π (B.map iG x) * Z = Z * π (B.map iG x)) →
          (∃ y, (∀ x, π (B.map iF x) * y = y * π (B.map iF x)) ∧
              Compresses (fun k => π (B.map iF (r k))) Z y) ∧
            ((∀ k, Z ∘L π (B.map iF (r k)) = 0) → Z = 0) := by
  have hlift : ∀ {J : Interval} (hJ : J.hi - J.lo < 4) (i : Interval.Emb J Jw),
      (∀ t, (i t : ℝ) = t) → ∀ x p v, T p (π (B.map i x) v) = V.act J hJ x (T p v) :=
    fun hJ i hi x p v => by rw [hTπ, V.act_incl hJ hw i hi x]
  have hlift' : ∀ {J : Interval} (hJ : J.hi - J.lo < 4) (i : Interval.Emb J Jw),
      (∀ t, (i t : ℝ) = t) → ∀ x p v,
        T p (π (B.map i (star x)) v) = star (V.act J hJ x) (T p v) := fun hJ i hi x p v => by
    rw [hlift hJ i hi, map_star]
  let R : κ → (H →L[ℂ] H) := fun k => π (B.map iF (r k))
  have hadj : ∀ k q v, R k ((T q).adjoint v) = (T q).adjoint (V.act F hF (r k) v) := fun k q v =>
    (hT.adjoint_lift (fun p => hlift hF iF hiF _ p) (fun p => hlift' hF iF hiF _ p) q v).symm
  have hR : IsResolution R := hT.resolution_lift hr fun k p v => hlift hF iF hiF _ p v
  refine ⟨hR, fun Z hZA hZG => ?_⟩
  have hent : ∀ {J : Interval} (hJ : J.hi - J.lo < 4) (i : Interval.Emb J Jw),
      (∀ t, (i t : ℝ) = t) → (∀ x, π (B.map i x) * Z = Z * π (B.map i x)) → ∀ p q,
        ∀ a ∈ V.algebra J hJ, a * (T p ∘L Z ∘L (T q).adjoint) =
          (T p ∘L Z ∘L (T q).adjoint) * a := fun hJ i hi hc p q a ha => by
    obtain ⟨x, rfl⟩ := IsNormalMap.mem_range.1 ha
    exact hT.entries_commute (fun p => hlift hJ i hi x p) (fun p => hlift' hJ i hi x p) (hc x) p q
  have hs := fun p q => hslice _ (hent hA iA hiA hZA p q) (hent hG iG hiG hZG p q)
  obtain ⟨U, hU⟩ := hR.exists_isometry
  let u := U.toContinuousLinearMap
  let y : H →L[ℂ] H := u.adjoint ∘L ampCLM Z ∘L u
  have hy : Compresses R Z y := fun v w => by
    show HasSum _ ⟪w, u.adjoint (ampCLM Z (U v))⟫_ℂ
    rw [ContinuousLinearMap.adjoint_inner_right]
    refine (lp.hasSum_inner (U w) (ampCLM Z (U v))).congr_fun fun k => ?_
    show ⟪R k w, Z (R k v)⟫_ℂ = ⟪U w k, Z (U v k)⟫_ℂ
    rw [hU, hU]
  refine ⟨⟨y, fun x => ?_, hy⟩, fun h => hT.ext_entries fun p q => ?_⟩
  · refine hT.commute_lift (fun p => hlift hF iF hiF x p) (fun p => hlift' hF iF hiF x p)
      fun p q v => ?_
    obtain ⟨⟨y₀, hy₀, hy₀c⟩, -⟩ := hs p q
    have e : T p ∘L y ∘L (T q).adjoint = y₀ := ContinuousLinearMap.ext fun v =>
      ext_inner_left ℂ fun w => by
        show ⟪w, T p (y ((T q).adjoint v))⟫_ℂ = _
        rw [← ContinuousLinearMap.adjoint_inner_left]
        refine (hy _ _).unique ((hy₀c v w).congr_fun fun k => ?_)
        show ⟪R k ((T p).adjoint w), Z (R k ((T q).adjoint v))⟫_ℂ =
          ⟪V.act F hF (r k) w, T p (Z ((T q).adjoint (V.act F hF (r k) v)))⟫_ℂ
        rw [hadj, hadj, ContinuousLinearMap.adjoint_inner_left]
    have hc := DFunLike.congr_fun (mem_commutant_iff.1 hy₀ _ (V.act_mem_algebra F hF x)) v
    rw [← e] at hc
    exact hc
  · have h0 : T p ∘L Z ∘L (T q).adjoint = 0 := (hs p q).2 fun k =>
      ContinuousLinearMap.ext fun v => by
        show T p (Z ((T q).adjoint (V.act F hF (r k) v))) = 0
        rw [← hadj]
        exact (congrArg (T p) (DFunLike.congr_fun (h k) _)).trans (map_zero _)
    rw [h0, ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero]

end FieldTheoryResults.ConformalNets
