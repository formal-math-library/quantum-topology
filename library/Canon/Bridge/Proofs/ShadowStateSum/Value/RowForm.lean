import Canon.Bridge.Proofs.ShadowStateSum.RowSum
import Canon.Bridge.Proofs.ShadowStateSum.RowSurgery.Signature
import Canon.Bridge.Proofs.ShadowStateSum.Rows.Data
import Canon.Bridge.Proofs.ShadowStateSum.Subdivision.Induced
import Canon.Bridge.Proofs.ShadowStateSum.Value.BlockForm
import Canon.Bridge.Proofs.ShadowStateSum.Value.RowFlux

/-!
# The linking form of the row of a shadow on the weights of the regions

The data of the row of a triangulated shadow have no flux through their pairs exactly in the
coordinates of the weights of the regions with flux zero. On these a block gives the squares of
its half turns, so the link has the signature of the framings and half turns, region by region.

## Main results

* `Canon.ShadowRow.flux_ends_rowData`, `Canon.ShadowRow.exists_regionWeight_eq`:
  the coordinates without flux.
* `Canon.ShadowRow.sigmaPos_sub_sigmaNeg_rowData`: the signature.
-/

noncomputable section

open Geometry Geometry.SimplicialComplex Canon.GluingSpines ShadowSignature

namespace Canon.ShadowRow

open SlicedTangle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {T : SimplicialComplex ℝ E} {ε : T.RegionOrientation} {F : T.GermFrame}
  [Nonempty (Triangle T)]

variable (hK : IsSpineComplex T) (n : Triangle T → ℤ)

/-- The bundle of a pair. -/
theorem ends_rowData (c : RowJoint ε F) :
    (rowData ε F hK n).ends c =
      ((List.finRange 4).filter (· ∈ jointSlots ε F c)).map (jointStrand ε F c) :=
  rfl

variable {Q : Type*} {region : Finset E → Q}
  (hbeside : ∀ v y a b, IsRegularEdge T v y → T.IsOrderedFace ![v, y, a] →
    T.IsOrderedFace ![v, y, b] → region {v, y, a} = region {v, y, b})
  (hpair : ∀ c, region ((rowData ε F hK n).doublePair c).1.1 =
    region ((rowData ε F hK n).doublePair c).2.1)
  {hT : T.faces.Finite}

include hbeside hpair in
/-- **No flux through the pairs** in the coordinates of a weight of the regions. -/
theorem flux_ends_rowData {z : Q → ℝ} (hz : z ∈ fluxFree hT ε region) (c : RowJoint ε F) :
    flux (regionWeight region z) ((rowData ε F hK n).ends c) = 0 := by
  classical
  rw [ends_rowData]
  have hthree : ∀ (a : Bool) (f : Fin 3 → Triangle T × Bool),
      ((List.finRange 4).filter (· ∈ threeSlots a)).map (spreadThree a f) = [f 0, f 1, f 2] := by
    intro a f
    cases a
    · rw [show (List.finRange 4).filter (· ∈ threeSlots false) = [0, 1, 2] by decide]; rfl
    · rw [show (List.finRange 4).filter (· ∈ threeSlots true) = [1, 2, 3] by decide]; rfl
  have hsum : ∀ (g : Germ T) (s : GermState), Function.Bijective s.order →
      (∀ i, s.passed i = true → HasSector ε F g.1.1 g.1.2 i) →
      flux (regionWeight region z)
        [legStrand ε F g s 0, legStrand ε F g s 1, legStrand ε F g s 2] = 0 :=
    fun g s ho hs => by
    have h := sum_flux_legStrand ε F hbeside hK hz g ho hs
    simp [Fin.sum_univ_three] at h ⊢
    linarith
  rcases c with (e | ⟨g, j⟩ | ⟨v, second⟩) | c
  · rw [show jointSlots ε F (.inl (.edge e)) = threeSlots false from rfl]
    simp only [jointStrand, hthree]
    exact hsum _ _ Function.bijective_id fun i h => absurd h (by simp)
  · rw [show jointSlots ε F (.inl (.step g j)) = threeSlots (innerFlag F g j) from rfl]
    simp only [jointStrand, hthree]
    obtain ⟨ho, hs⟩ := stateAt_spec ε F g j.2.le
    exact hsum g _ ho hs
  · rw [show jointSlots ε F (.inl (.core v second)) = Finset.univ from rfl,
      show (List.finRange 4).filter (· ∈ (Finset.univ : Finset (Fin 4))) = [0, 1, 2, 3] by
        decide]
    simp only [jointStrand]
    exact sum_flux_core ε F hbeside hK hz v second
  · have h := hpair c
    simp only [RowData.doublePair, rowData] at h
    have hl : jointSlots ε F (.inr c) = {1, 2} := rfl
    rw [hl, show (List.finRange 4).filter (· ∈ ({1, 2} : Finset (Fin 4))) = [1, 2] by decide]
    obtain ⟨l, r, he⟩ : ∃ l r, jointStrand ε F (.inr c) = doubleStrand l r := by
      rcases c with e | ⟨s, i⟩ | ⟨v, i⟩ <;> exact ⟨_, _, rfl⟩
    rw [he] at h ⊢
    simp [doubleStrand, regionWeight] at h ⊢
    rw [h]
    ring

include hbeside in
/-- **Every coordinates without flux** come from a weight of the regions. -/
theorem exists_regionWeight_eq
    (hregion : ∀ Δ Δ' : Triangle T, region Δ.1 = region Δ'.1 →
      Relation.EqvGen (fun a a' => ∃ c, (rowData ε F hK n).doublePair c = (a, a')) Δ Δ')
    {w : Triangle T → ℝ} (hw : ∀ c, flux w ((rowData ε F hK n).ends c) = 0) :
    ∃ z ∈ fluxFree hT ε region, regionWeight region z = w := by
  classical
  have htwo : ∀ c, w ((rowData ε F hK n).doublePair c).1 =
      w ((rowData ε F hK n).doublePair c).2 := fun c => by
    have h := hw (.inr c)
    rw [ends_rowData] at h
    have hl : jointSlots ε F (.inr c) = {1, 2} := rfl
    rw [hl, show (List.finRange 4).filter (· ∈ ({1, 2} : Finset (Fin 4))) = [1, 2] by decide]
      at h
    obtain ⟨l, r, he⟩ : ∃ l r, jointStrand ε F (.inr c) = doubleStrand l r := by
      rcases c with e | ⟨s, i⟩ | ⟨v, i⟩ <;> exact ⟨_, _, rfl⟩
    simp only [RowData.doublePair, rowData, he]
    rw [he] at h
    simp [doubleStrand] at h ⊢
    linarith
  have hjoin : ∀ Δ Δ', Relation.EqvGen
      (fun a a' => ∃ c, (rowData ε F hK n).doublePair c = (a, a')) Δ Δ' →
      w Δ = w Δ' := fun Δ Δ' h => by
    induction h with
    | rel a a' h' =>
      obtain ⟨c, hc⟩ := h'
      simpa [hc] using htwo c
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  have hclass : ∀ Δ Δ' : Triangle T, region Δ.1 = region Δ'.1 → w Δ = w Δ' :=
    fun Δ Δ' h => hjoin Δ Δ' (hregion Δ Δ' h)
  let z : Q → ℝ := fun Y => if h : ∃ Δ : Triangle T, region Δ.1 = Y then w h.choose else 0
  have hzw : regionWeight region z = w := funext fun Δ => by
    have h : ∃ Δ' : Triangle T, region Δ'.1 = region Δ.1 := ⟨Δ, rfl⟩
    simp only [regionWeight, z, dif_pos h]
    exact hclass _ _ h.choose_spec
  refine ⟨z, fun u v => ?_, hzw⟩
  have hzero : (∀ y, ¬T.IsOrderedFace ![y, u, v]) →
      ∑ᶠ y, (ε.toFun ![y, u, v] : ℝ) * z (region {y, u, v}) = 0 := fun h =>
    finsum_eq_zero_of_forall_eq_zero fun y => by simp [ε.toFun_eq_zero _ (h y)]
  by_cases hs : T.IsSingularEdge u v
  · have hfirst : ∀ (p q : E) (hpq : T.IsSingularEdge p q), F.isFirst p q →
        ∑ᶠ y, (ε.toFun ![y, p, q] : ℝ) * z (region {y, p, q}) = 0 := by
      intro p q hpq hf
      refine (finsum_flux_eq_sum_side ε F ⟨(p, q), hpq⟩ z).trans ?_
      have h := hw (.inl (.edge ⟨(p, q), hpq, hf⟩))
      rw [ends_rowData] at h
      rw [show jointSlots ε F (.inl (.edge ⟨(p, q), hpq, hf⟩)) = threeSlots false from rfl,
        show (List.finRange 4).filter (· ∈ threeSlots false) = [0, 1, 2] by decide] at h
      have e := fun i => flux_legStrand ε F hbeside hK z ⟨(p, q), hpq⟩ ⟨id, fun _ => false⟩
        i (fun h => absurd h (by simp))
      rw [hzw] at e
      simp [jointStrand, spreadThree, Fin.sum_univ_three] at h e ⊢
      linarith [e 0, e 1, e 2]
    by_cases hf : F.isFirst u v
    · exact hfirst u v hs hf
    · have h := hfirst v u (isSingularEdge_swap hs)
        (not_not.1 fun c => hf ((F.isFirst_spec u v hs).2 c))
      rw [← neg_eq_zero, ← finsum_neg_distrib, ← h]
      refine finsum_congr fun y => ?_
      rw [ε.toFun_swap_last y v u, Finset.pair_comm v u]
      push_cast
      ring
  by_cases hf : ∃ y, T.IsOrderedFace ![y, u, v]
  · obtain ⟨y₀, hy₀⟩ := hf
    obtain ⟨h₁, h₂, h₃, h₄⟩ := isOrderedFace_triple.1 hy₀
    have hrot : ∀ {y}, T.IsOrderedFace ![y, u, v] ↔ T.IsOrderedFace ![u, v, y] :=
      fun {y} => isOrderedFace_rotate.symm
    have hr := isRegularEdge_of_isOrderedFace (hrot.1 hy₀) hs
    obtain ⟨a, b, hab, hiff⟩ := exists_two_thirds hK hr
    have ha := (hiff a).2 (.inl rfl)
    have hb := (hiff b).2 (.inr rfl)
    rw [finsum_eq_sum_of_support_subset _ (s := {a, b}) fun y hy => ?_, Finset.sum_pair hab,
      ε.opposite a b u v hab hs (hrot.2 ha) (hrot.2 hb)]
    · rw [Finset.insert_comm a u, Finset.pair_comm a v, Finset.insert_comm b u,
        Finset.pair_comm b v, hbeside u v a b hr ha hb]
      push_cast
      ring
    · by_contra hne
      refine hy ?_
      have : ¬T.IsOrderedFace ![y, u, v] := fun h => hne (by simpa using (hiff y).1 (hrot.1 h))
      simp [ε.toFun_eq_zero _ this]
  · exact hzero fun y h => hf ⟨y, h⟩

include hbeside in
/-- The form of a block on weights without flux: the squares of its half turns. -/
theorem wordForm_block_rowData {z : Q → ℝ} (hz : z ∈ fluxFree hT ε region)
    (ξ : RowBlock ε F) :
    wordForm (regionWeight region z) ((rowData ε F hK n).block ξ).slices =
      ∑ j, ((blockShape ε F ξ).halves j : ℝ) / 2 *
        regionWeight region z (arcStrand ε F ξ j).1 ^ 2 := by
  classical
  rw [(rowData ε F hK n).wordForm_block (regionWeight region z) ξ (s := blockShape ε F ξ)
    (b := fun j => (arcStrand ε F ξ j).2) rfl (fun j => by simp [usedArcs_rowData])
    fun i hi => ?_]
  · refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : (j : ℕ) < (blockShape ε F ξ).arcCount
    · rw [arcLabel_rowData ε F hK n ξ hj]
    · have key : ∀ (s : RowShape) (i : Fin 10), ¬(i : ℕ) < s.arcCount → s.halves i = 0 := by
        intro s i
        cases s with
        | cross high a c => revert high a c i; decide
        | shift => revert i; decide
        | _ => intro; rfl
      simp [key _ j hj]
  rw [Finset.sum_congr rfl fun j hj => show flux (regionWeight region z)
    [((rowData ε F hK n).arcLabel ξ j, (arcStrand ε F ξ j).2)] =
      flux (regionWeight region z) [arcStrand ε F ξ j] by
    rw [arcLabel_rowData ε F hK n ξ (Finset.mem_filter.1 hj).2]]
  have h3 : (Finset.univ.filter fun j : Fin 10 => (j : ℕ) < 3) = {0, 1, 2} := by decide
  have h4 : (Finset.univ.filter fun j : Fin 10 => (j : ℕ) < 4) = {0, 1, 2, 3} := by decide
  cases ξ with
  | pairCore v => exact absurd rfl hi
  | sector s n => exact absurd rfl hi
  | disc v n => exact absurd rfl hi
  | trueCore v part =>
    fin_cases part
    · exact absurd rfl hi
    · refine (Finset.sum_congr h4 fun j _ => rfl).trans ?_
      have h := sum_flux_core ε F hbeside hK hz v false
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]
      simp [arcStrand, flipStrand, flux_flipStrand, -flux_cons]
      simp at h ⊢
      linarith
    · exact absurd rfl hi
  | step g n =>
    cases hs : (germSteps ε F g.1.1 g.1.2).get n with
    | theta => exact absurd (by simp only [blockShape, hs]; rfl) hi
    | mid => exact absurd (by simp only [blockShape, hs]; rfl) hi
    | cross high =>
      have hcount : (blockShape ε F (.step g n)).arcCount = 3 := by simp only [blockShape, hs]; rfl
      refine (Finset.sum_congr (by simp only [hcount]; exact h3) fun j _ => rfl).trans ?_
      obtain ⟨ho, hp⟩ := stateAt_spec ε F g n.2.le
      have h := sum_flux_legStrand ε F hbeside hK hz g ho hp
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      rw [Fin.sum_univ_three] at h
      simp [-List.get_eq_getElem, arcStrand, hs] at h ⊢
      linarith

include hbeside hpair in
open Classical in
/-- **The signature of the link of a shadow row**: that of the framings and half turns on the
weights of the regions with flux zero. -/
theorem sigmaPos_sub_sigmaNeg_rowData [Fintype (RowBlock ε F)] [Fintype (RowJoint ε F)]
    [Fintype (Triangle T)] [Finite Q]
    (hregion : ∀ Δ Δ' : Triangle T, region Δ.1 = region Δ'.1 →
      Relation.EqvGen (fun a a' => ∃ c, (rowData ε F hK n).doublePair c = (a, a')) Δ Δ')
    {M : Link} {ec : Triangle T → Fin M.numComponents}
    {dc : RowJoint ε F → Fin M.numComponents} (hb : Function.Bijective (Sum.elim ec dc))
    {φ₀ φ₁ : Fin M.numComponents → ℝ → EuclideanSpace ℝ (Fin 3)}
    {h₀ : ∀ i, IsFraming (M.curve i) (φ₀ i)} {h₁ : ∀ i, IsFraming (M.curve i) (φ₁ i)}
    (hword : IsNumberedDiagram (F := ⟨M, φ₀, h₀⟩) ((rowData ε F hK n).usedWord ec dc))
    (hframing : ∀ e, (⟨M, φ₁, h₁⟩ : SpatialFramedLink).framingNumber (ec e) -
      (⟨M, φ₀, h₀⟩ : SpatialFramedLink).framingNumber (ec e) = n e)
    (hmeridian : ∀ c, (⟨M, φ₁, h₁⟩ : SpatialFramedLink).framingNumber (dc c) =
      (⟨M, φ₀, h₀⟩ : SpatialFramedLink).framingNumber (dc c))
    (q : QuadraticForm ℝ (fluxFree hT ε region))
    (hq : ∀ z, q z = ∑ Δ, ((n Δ : ℝ) + (rowHalves ε F Δ : ℝ) / 2) *
      regionWeight region z.1 Δ ^ 2) :
    ((⟨M, φ₁, h₁⟩ : SpatialFramedLink).sigmaPos : ℤ) -
      (⟨M, φ₁, h₁⟩ : SpatialFramedLink).sigmaNeg = (sigPos q : ℤ) - sigNeg q := by
  let f : fluxFree hT ε region →ₗ[ℝ] (Triangle T → ℝ) :=
    (LinearMap.funLeft ℝ ℝ fun Δ : Triangle T => region Δ.1).comp
      (fluxFree hT ε region).subtype
  have hf : ∀ z, f z = regionWeight region z.1 := fun z => rfl
  have : FiniteDimensional ℝ (fluxFree hT ε region) :=
    FiniteDimensional.finiteDimensional_submodule _
  refine (rowData ε F hK n).sigmaPos_sub_sigmaNeg_usedWord hb hword hframing hmeridian f
    (fun w => ?_) q fun z => ?_
  · constructor
    · rintro ⟨z, rfl⟩ c
      exact flux_ends_rowData hK n hbeside hpair z.2 c
    · intro hw
      obtain ⟨z, hz, rfl⟩ := exists_regionWeight_eq hK n hbeside hregion hw
      exact ⟨⟨z, hz⟩, rfl⟩
  · rw [hq, hf, Finset.sum_congr rfl fun ξ _ => wordForm_block_rowData hK n hbeside z.2 ξ]
    simp only [add_mul, Finset.sum_add_distrib, rowHalves, finsum_eq_sum_of_fintype,
      Int.cast_sum, Finset.sum_div, Finset.sum_mul, apply_ite (Int.cast : ℤ → ℝ),
      Int.cast_zero, ite_div, zero_div, ite_mul, zero_mul]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => by simp

end Canon.ShadowRow

end
