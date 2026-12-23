/-
The values of the paths of a surface in the free product over the compressed surface.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Compress.Anchors

/-!
# The transport of a compression

Off the rim the value of a path is that of its image.  In the band it is the difference of the
values of the radial paths of its ends, the side of the second centre multiplied by a given
element.  The two agree on the overlap, so they make a transport, and on the fundamental group of
the space it is the inclusion.

## Main definitions

* `CyclicSurgery.Compress.bandValue`: the value of a point of the band.
* `CyclicSurgery.Compress.crossValue`: the value of crossing the rim.

## Main results

* `CyclicSurgery.Compress.exists_transport`: the transport.
* `CyclicSurgery.Compress.toM_transport`: it lies over the inclusion.
-/

open Set Metric Topology Function Canon
open scoped Manifold ContDiff unitInterval
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient (mk mk_trans mk_map trans_assoc symm_trans trans_refl)

noncomputable section

namespace CyclicSurgery.Compress

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] {S : Set M}
  {e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2) × ℝ) M} [T2Space M]
  (he : IsCompressionChart S e) [LocallyPathConnectedSpace (compressed S e)]
  {x₀ : M} (P : Pinned (compressed S e) x₀)

/-- The letters of one compression: one when both centres lie in one component, else none. -/
abbrev Crossing : Type :=
  {_u : Unit // (ConnectedComponents.mk (centre he true) : ConnectedComponents (compressed S e)) =
    ConnectedComponents.mk (centre he false)}

open Classical in
/-- The value of a crossing of the rim: the letter, if there is one. -/
def crossValue (b : Bool) : P.Group (Crossing he) :=
  if h : b = false ∧ (ConnectedComponents.mk (centre he true) :
      ConnectedComponents (compressed S e)) = ConnectedComponents.mk (centre he false) then
    Monoid.Coprod.inr (FreeGroup.of ⟨(), h.2⟩)
  else 1

open Classical in
/-- The value of a point of the band. -/
def bandValue (x : S) : P.Group (Crossing he) :=
  if h : x ∈ sideSet S e true then
    crossValue he P true * Monoid.Coprod.inl (P.value (radialPath he true ⟨x, h⟩))
  else if h : x ∈ sideSet S e false then
    crossValue he P false * Monoid.Coprod.inl (P.value (radialPath he false ⟨x, h⟩))
  else 1

/-- The value of a point in a half of the band. -/
theorem bandValue_of_mem {b : Bool} (x : sideSet S e b) :
    bandValue he P x =
      crossValue he P b * Monoid.Coprod.inl (P.value (radialPath he b x)) := by
  cases b
  · rw [bandValue, dif_neg fun h => lt_asymm (by simpa using h.2)
      (show height e (x : M) < 0 by simpa using x.2.2), dif_pos x.2]
  · rw [bandValue, dif_pos x.2]

include he in
omit [LocallyPathConnectedSpace (compressed S e)] in
/-- The rim is closed and lies in the chart. -/
theorem isClosed_rim : IsClosed (compressionRim e) ∧ compressionRim e ⊆ e.target := by
  have hsub : (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×ˢ {(0 : ℝ)}) ⊆ e.source := fun p hp =>
    he.mem_source (by rw [mem_sphere_zero_iff_norm.1 hp.1]; exact one_lt_two)
      (by simp [mem_singleton_iff.1 hp.2])
  exact ⟨(((isCompact_sphere _ _).prod isCompact_singleton).image_of_continuousOn
    (e.continuousOn.mono hsub)).isClosed, (e.mapsTo.mono_left hsub).image_subset⟩

/-- **The transport of a compression.** -/
theorem exists_transport (hS : IsTopologicalManifoldWithBoundary 2 S) :
    ∃ Θ : ∀ ⦃a b : S⦄, Quotient a b → P.Group (Crossing he), IsTransport Θ ∧
      (∀ {a b : restSet S e} (γ : Path a b), Θ (mk (γ.map continuous_subtype_val)) =
        Monoid.Coprod.inl (P.value ((mk γ).map (toComp he)))) ∧
      ∀ {a b : S} (γ : Path a b), (∀ t, (γ t : M) ∈ e.target) →
        Θ (mk γ) = (bandValue he P a)⁻¹ * bandValue he P b := by
  let A : Bool → Set S := fun k => if k then restSet S e else Subtype.val ⁻¹' e.target
  have hA : ∀ k, IsOpen (A k) := fun k => by
    cases k
    · exact e.open_target.preimage continuous_subtype_val
    · exact (isClosed_rim he).1.isOpen_compl.preimage continuous_subtype_val
  let θ : ∀ k ⦃x y : A k⦄, Quotient x y → P.Group (Crossing he) := fun k => match k with
    | true => fun x y q => Monoid.Coprod.inl (P.value (q.map (toComp he)))
    | false => fun x y _ => (bandValue he P x.1)⁻¹ * bandValue he P y.1
  -- on the band off the rim the two rules agree
  have hover : ∀ {a b : restSet S e} (γ : Path a b), (∀ t, (γ t : M) ∈ e.target) →
      Monoid.Coprod.inl (P.value ((mk γ).map (toComp he))) =
        (bandValue he P a.1)⁻¹ * bandValue he P b.1 := by
    intro a b γ hγ
    obtain ⟨s, hs⟩ := exists_forall_mem_sideSet he (γ.map continuous_subtype_val) hγ
      fun t => (γ t).2
    let x : sideSet S e s := ⟨a, γ.source ▸ hs 0⟩
    let y : sideSet S e s := ⟨b, γ.target ▸ hs 1⟩
    let γ' : Path x y :=
      { toFun := fun t => ⟨γ t, hs t⟩
        source' := Subtype.ext (show (γ 0 : S) = (a : S) by rw [γ.source])
        target' := Subtype.ext (show (γ 1 : S) = (b : S) by rw [γ.target]) }
    have h := congrArg (fun q => P.value q) (radialPath_trans_map he γ')
    rw [P.isTransport_value] at h
    have e1 : γ'.map (continuous_inclusion fun _ => sideSet_subset_restSet he s) = γ := Path.ext rfl
    have hx := bandValue_of_mem he P x
    have hy := bandValue_of_mem he P y
    show _ = (bandValue he P (x : S))⁻¹ * bandValue he P (y : S)
    rw [hx, hy]
    refine Eq.trans ?_ (by rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left] :
      (Monoid.Coprod.inl (P.value (radialPath he s x)) : P.Group (Crossing he))⁻¹ *
        Monoid.Coprod.inl (P.value (radialPath he s y)) = _)
    rw [← h, map_mul, ← mul_assoc, inv_mul_cancel, one_mul]
    exact congrArg (fun p => Monoid.Coprod.inl (P.value ((mk p).map (toComp he)))) e1.symm
  obtain ⟨Φ, hΦ, hval⟩ := exists_extension_of_transports hA
    (fun x => by
      by_cases hx : (x : M) ∈ compressionRim e
      · exact ⟨false, (isClosed_rim he).2 hx⟩
      · exact ⟨true, hx⟩)
    (fun x O hO => by
      obtain ⟨U, hUO, hU, hxU, hUs⟩ := hS.exists_isSimplyConnected_nhds x O hO
      exact ⟨U, hU, hxU, hUO, hUs⟩)
    θ
    (fun k => match k with
      | true => fun x y z q r => by
          show Monoid.Coprod.inl (P.value ((q.trans r).map (toComp he))) = _
          rw [map_trans', P.isTransport_value, map_mul]
      | false => fun x y z q r => by
          show (bandValue he P x.1)⁻¹ * bandValue he P z.1 =
            (bandValue he P x.1)⁻¹ * bandValue he P y.1 *
              ((bandValue he P y.1)⁻¹ * bandValue he P z.1)
          group)
    (fun k l => match k, l with
      | true, true => fun a b a' b' γ δ h => by
          obtain rfl : a = a' := Subtype.ext (by simpa using h 0)
          obtain rfl : b = b' := Subtype.ext (by simpa using h 1)
          obtain rfl : γ = δ := Path.ext (funext fun t => Subtype.ext (h t))
          rfl
      | false, false => fun a b a' b' γ δ h => by
          obtain rfl : a = a' := Subtype.ext (by simpa using h 0)
          obtain rfl : b = b' := Subtype.ext (by simpa using h 1)
          rfl
      | true, false => fun a b a' b' γ δ h => by
          have ha : (a : S) = a' := by simpa using h 0
          have hb : (b : S) = b' := by simpa using h 1
          show Monoid.Coprod.inl (P.value ((mk γ).map (toComp he))) =
            (bandValue he P (a' : S))⁻¹ * bandValue he P (b' : S)
          rw [← ha, ← hb]
          exact hover γ fun t => show (((γ t : _) : S) : M) ∈ e.target from h t ▸ (δ t).2
      | false, true => fun a b a' b' γ δ h => by
          have ha : (a' : S) = a := by simpa using (h 0).symm
          have hb : (b' : S) = b := by simpa using (h 1).symm
          show (bandValue he P (a : S))⁻¹ * bandValue he P (b : S) =
            Monoid.Coprod.inl (P.value ((mk δ).map (toComp he)))
          rw [← ha, ← hb]
          exact (hover δ fun t => show (((δ t : _) : S) : M) ∈ e.target from h t ▸ (γ t).2).symm)
  refine ⟨fun a b q => Φ q, fun a b c p q => hΦ p q, fun γ => hval true _ _ γ,
    fun {a b} γ hγ => ?_⟩
  let γ' : Path (⟨a, γ.source ▸ hγ 0⟩ : A false) ⟨b, γ.target ▸ hγ 1⟩ :=
    { toFun := fun t => ⟨γ t, hγ t⟩
      source' := Subtype.ext γ.source
      target' := Subtype.ext γ.target }
  exact (congrArg (fun p => Φ (mk p)) (Path.ext rfl : γ = γ'.map continuous_subtype_val)).trans
    (hval false _ _ γ')

variable (x₀) in
/-- The inclusion on the letters: out to the first centre, across the chart and back from the
second. -/
def crossLetter (_ : Crossing he) : FundamentalGroup M x₀ :=
  conjLoop (P.outTo (centre he true))
    (chartPath he (centre_mem_target he true) (centre_mem_target he false))
    (P.outTo (centre he false))

omit [T2Space M] in
/-- The inclusion on the value of a crossing, when the pinning is across the chart. -/
theorem toM_crossValue
    (hP : (ConnectedComponents.mk (centre he true) : ConnectedComponents (compressed S e)) ≠
        ConnectedComponents.mk (centre he false) →
      P.outTo (centre he false) = (P.outTo (centre he true)).trans
        (chartPath he (centre_mem_target he true) (centre_mem_target he false)))
    (b : Bool) :
    P.toM (crossLetter he x₀ P) (crossValue he P b) = conjLoop (P.outTo (centre he true))
      (chartPath he (centre_mem_target he true) (centre_mem_target he b))
      (P.outTo (centre he b)) := by
  have hone : ∀ {a : M} (p : Quotient x₀ a), conjLoop p (Quotient.refl a) p = 1 := fun p => by
    have h := conjLoop_trans p (Quotient.refl _) p (Quotient.refl _) p
    rwa [trans_refl, left_eq_mul] at h
  have hloop : chartPath he (centre_mem_target he true) (centre_mem_target he true) =
      Quotient.refl _ :=
    (mk_eq_chartPath he (Path.refl _) fun _ => centre_mem_target he true).symm
  cases b
  · by_cases h : (ConnectedComponents.mk (centre he true) :
        ConnectedComponents (compressed S e)) = ConnectedComponents.mk (centre he false)
    · rw [crossValue, dif_pos ⟨rfl, h⟩, P.toM_inr_of]
      rfl
    · rw [crossValue, dif_neg fun h' => h h'.2, map_one, hP h]
      rw [conjLoop, Path.Homotopic.Quotient.trans_symm]
      exact (inv_one (G := FundamentalGroup M x₀)).symm
  · rw [crossValue, dif_neg (by simp), map_one, hloop, hone]

open Classical in
/-- The connecting paths of the surface that go with a pinning of the compressed one. -/
def connect (x : S) : Quotient x₀ (x : M) :=
  if hx : x ∈ restSet S e then (P.outTo (toComp he ⟨x, hx⟩)).trans (slidePath he ⟨x, hx⟩).symm
  else (P.outTo (centre he true)).trans (chartPath he (centre_mem_target he true)
    ((isClosed_rim he).2 (not_not.1 hx)))

/-- **The transport lies over the inclusion.** -/
theorem toM_transport (hP : (ConnectedComponents.mk (centre he true) :
        ConnectedComponents (compressed S e)) ≠ ConnectedComponents.mk (centre he false) →
      P.outTo (centre he false) = (P.outTo (centre he true)).trans
        (chartPath he (centre_mem_target he true) (centre_mem_target he false)))
    {Θ : ∀ ⦃a b : S⦄, Quotient a b → P.Group (Crossing he)} (hΘ : IsTransport Θ)
    (hrest : ∀ {a b : restSet S e} (γ : Path a b), Θ (mk (γ.map continuous_subtype_val)) =
      Monoid.Coprod.inl (P.value ((mk γ).map (toComp he))))
    (hband : ∀ {a b : S} (γ : Path a b), (∀ t, (γ t : M) ∈ e.target) →
      Θ (mk γ) = (bandValue he P a)⁻¹ * bandValue he P b)
    {a b : S} (q : Quotient a b) :
    P.toM (crossLetter he x₀ P) (Θ q) = conjLoop (connect he P a)
      (q.map ⟨Subtype.val, continuous_subtype_val⟩) (connect he P b) := by
  set F := P.toM (crossLetter he x₀ P)
  set k := connect he P
  -- the value of a point of the band runs out to the first centre and across to the point
  have hpt : ∀ (x : S) (hx : (x : M) ∈ e.target), F (bandValue he P x) =
      conjLoop (P.outTo (centre he true)) (chartPath he (centre_mem_target he true) hx) (k x) := by
    intro x hx
    by_cases hr : x ∈ restSet S e
    · obtain ⟨s, hs⟩ := exists_mem_sideSet he hx hr
      let y : sideSet S e s := ⟨x, hs⟩
      have hf := toComp_mem_target he (x := ⟨x, hr⟩) hx
      rw [show bandValue he P x = bandValue he P (y : S) from rfl, bandValue_of_mem he P y,
        map_mul, toM_crossValue he P hP, P.toM_inl,
        P.factorsToM_value, map_radialPath he y hf, ← conjLoop_trans, chartPath_trans]
      show _ = conjLoop _ _ (connect he P x)
      rw [connect, dif_pos hr, slidePath_eq_chartPath he hx hf, conjLoop, conjLoop]
      congr 2
      rw [← chartPath_trans he (centre_mem_target he true) hx hf]
      simp only [symm_trans', symm_symm', trans_assoc]
      rfl
    · rw [bandValue, dif_neg fun h => hr (sideSet_subset_restSet he true h),
        dif_neg fun h => hr (sideSet_subset_restSet he false h), map_one]
      show _ = conjLoop _ _ (connect he P x)
      rw [connect, dif_neg hr, conjLoop, Path.Homotopic.Quotient.trans_symm]
      exact (inv_one (G := FundamentalGroup M x₀)).symm
  refine IsTransport.eq_of_cover (hΘ.comp F)
    (isTransport_conjLoop ⟨Subtype.val, continuous_subtype_val⟩ k)
    (A := fun s : Bool => if s then restSet S e else Subtype.val ⁻¹' e.target)
    (fun s => ?_) (fun x => ?_) (fun s => ?_) q
  · cases s
    · exact e.open_target.preimage continuous_subtype_val
    · exact (isClosed_rim he).1.isOpen_compl.preimage continuous_subtype_val
  · by_cases hx : (x : M) ∈ compressionRim e
    · exact ⟨false, (isClosed_rim he).2 hx⟩
    · exact ⟨true, hx⟩
  · intro a b γ hγ
    cases s
    · have hγ' : ∀ t, (γ t : M) ∈ e.target := fun t => hγ (mem_range_self t)
      have ha : (a : M) ∈ e.target := by simpa using hγ' 0
      have hb : (b : M) ∈ e.target := by simpa using hγ' 1
      show F (Θ (mk γ)) = conjLoop (k a) ((mk γ).map
        (⟨Subtype.val, continuous_subtype_val⟩ : C(S, M))) (k b)
      simp only [hband γ hγ', map_mul, map_inv]
      rw [hpt a ha, hpt b hb, ← mk_map,
        mk_eq_chartPath he (γ.map continuous_subtype_val) hγ', inv_mul_eq_iff_eq_mul,
        ← conjLoop_trans, chartPath_trans]
    · have hγ' : ∀ t, γ t ∈ restSet S e := fun t => hγ (mem_range_self t)
      have ha : a ∈ restSet S e := by simpa using hγ' 0
      have hb : b ∈ restSet S e := by simpa using hγ' 1
      let γ' : Path (⟨a, ha⟩ : restSet S e) ⟨b, hb⟩ :=
        { toFun := fun t => ⟨γ t, hγ' t⟩
          source' := Subtype.ext γ.source
          target' := Subtype.ext γ.target }
      have e1 : γ = γ'.map continuous_subtype_val := Path.ext rfl
      show F (Θ (mk γ)) = conjLoop (k a) ((mk γ).map
        (⟨Subtype.val, continuous_subtype_val⟩ : C(S, M))) (k b)
      rw [e1, hrest γ']
      show P.toM _ (Monoid.Coprod.inl _) = _
      rw [P.toM_inl, P.factorsToM_value, ← mk_map, ← mk_map,
        ← mk_map]
      show _ = conjLoop (connect he P a) _ (connect he P b)
      rw [connect, connect, dif_pos ha, dif_pos hb, conjLoop, conjLoop]
      congr 2
      simp only [symm_trans', symm_symm', trans_assoc]
      congr 1
      have h : (mk ((γ'.map continuous_subtype_val).map continuous_subtype_val)).trans
            (slidePath he ⟨b, hb⟩) =
          (slidePath he ⟨a, ha⟩).trans
            (mk ((γ'.map (toComp he).continuous).map continuous_subtype_val)) :=
        map_trans_slidePath he γ'
      rw [← trans_assoc (mk ((γ'.map continuous_subtype_val).map continuous_subtype_val)), h,
        ← trans_assoc, ← trans_assoc, symm_trans, Path.Homotopic.Quotient.refl_trans]

end CyclicSurgery.Compress

end
