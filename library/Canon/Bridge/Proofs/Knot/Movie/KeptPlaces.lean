import Canon.Bridge.Proofs.Knot.Movie.CircleTracking
import Canon.Bridge.Proofs.Knot.Movie.MovedDrawing
import Canon.Bridge.Proofs.Knot.Movie.MovingDirection
import Canon.Bridge.Proofs.Knot.Movie.SlotTwins

/-!
# Isotopies of the plane that keep the places off a region

Let a motion of space-time that keeps the times and at each time moves space by a member of one
vertical isotopy carry, off a region, the same points into a cobordism at all times of a stretch,
and let an isotopy of the plane over the stretch keep the crossings, which lie off the region.
Seen in the moving coordinates, the isotopy then matches each edge and free circle off the region
with itself.

## Main results

* `Canon.LinkCobordism.IsPlanarIsotopyPiece.meetsOver_iff_of_moved`;
* `Canon.LinkCobordism.IsPlanarIsotopyPiece.range_eq_of_moved`.
-/

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Canon

namespace LinkDiagram.Drawing

variable {D : LinkDiagram} {L : Link}

/-- The places of a drawing pulled back over a region are those over the moved region. -/
theorem meetsOver_movedBy_symm (V : D.Drawing L) (P : VerticalIsotopy) (s : ℝ) (A : Set (ℝ × ℝ))
    (p : (Fin D.numCrossings × Fin 4) ⊕ Fin D.numFreeCircles) :
    (V.movedBy P.symm s).MeetsOver A p ↔ V.MeetsOver (P.plane s '' A) p := by
  have hback : ∀ v, P.plane s (P.symm.plane s v) = v := P.symm.plane_symm_plane s
  refine exists_congr fun q => and_congr (V.liesOn_movedBy P.symm s p q) ?_
  rw [show (L.movedBy P.symm s).shadow q.1 q.2 = P.symm.plane s (L.shadow q.1 q.2) from
    L.shadow_movedBy P.symm s _ _]
  exact ⟨fun h => ⟨_, h, hback _⟩, fun ⟨v, hv, e⟩ => by rwa [← e, P.plane_symm_plane]⟩

end LinkDiagram.Drawing

namespace LinkCobordism

variable {L₀ L₁ L L' : Link} {T : LinkCobordism L₀ L₁} {a b : ℝ} {D D' : LinkDiagram}
  {V : D.Drawing L} {V' : D'.Drawing L'} {M : D.Relabelling D'} {A : Set (ℝ × ℝ)}
  {P : VerticalIsotopy} {Φ : SpaceTime ≃ SpaceTime} {s : ℝ → ℝ}

variable (hA : IsClosed A) (hlt : a < b) (h : T.IsPlanarIsotopyPiece a b V V' M)
  (hL : T.IsSliceAt a L) (hL' : T.IsSliceAt b L')
  (hΦ : ContDiff ℝ ∞ Φ) (hΦ' : Continuous Φ.symm) (hs : ∀ τ x, Φ (x, τ) = (P.toEquiv (s τ) x, τ))
  (hrest : ∀ τ ∈ Icc a b, ∀ x : EuclideanSpace ℝ (Fin 3), (x 0, x 1) ∉ A →
    (Φ (x, τ) ∈ T.carrier ↔ Φ (x, a) ∈ T.carrier))
  (hcross : ∀ c, (V'.movedBy P.symm (s b)).crossingPoint (M.crossing c) =
    (V.movedBy P.symm (s a)).crossingPoint c)
  (hoff : ∀ c, (V.movedBy P.symm (s a)).crossingPoint c ∉ A)

include hlt hL hL' hs hrest in
/-- The pulled back end slices have the same points off the region. -/
theorem pulled_mem_iff {x : EuclideanSpace ℝ (Fin 3)} (hx : (x 0, x 1) ∉ A) :
    x ∈ (L.movedBy P.symm (s a)).image ↔ x ∈ (L'.movedBy P.symm (s b)).image := by
  have key : ∀ {K : Link} {τ : ℝ}, T.IsSliceAt τ K →
      (x ∈ (K.movedBy P.symm (s τ)).image ↔ Φ (x, τ) ∈ T.carrier) := fun {K τ} hK => by
    rw [Link.image_movedBy, hs]
    refine Iff.trans ?_ (Set.ext_iff.1 hK.1 _).symm
    exact ⟨fun ⟨y, hy, e⟩ => by rw [← e]; simpa [VerticalIsotopy.symm] using hy,
      fun hy => ⟨_, hy, (P.toEquiv (s τ)).symm_apply_apply x⟩⟩
  rw [key hL, key hL', hrest b (right_mem_Icc.2 hlt.le) x hx]

include hA hlt hL hL' hs hrest hcross in
/-- The pulled back end drawings agree off the region. -/
theorem pulled_agreesOff :
    (V.movedBy P.symm (s a)).AgreesOff (V'.movedBy P.symm (s b)) A :=
  .of_same hA (fun _ hx => pulled_mem_iff hlt hL hL' hs hrest hx)
    (fun c' => ⟨M.crossing.symm c', by rw [← hcross, Equiv.apply_symm_apply]⟩)
    fun c => ⟨_, hcross c⟩

include hA hlt hL hL' hΦ hs hrest hcross hoff in
/-- The pulled back strands at a kept crossing run the same way. -/
theorem pulled_sameRay (c : Fin D.numCrossings) (β : Bool) :
    SameRay ℝ (deriv ((L.movedBy P.symm (s a)).curve (V.strand (c, β)).1) (V.strand (c, β)).2)
      (deriv ((L'.movedBy P.symm (s b)).curve (V'.strand (M.crossing c, β)).1)
        (V'.strand (M.crossing c, β)).2) := by
  set i := (V.strand (c, β)).1
  set u₀ := (V.strand (c, β)).2
  set j := (V'.strand (M.crossing c, β)).1
  set r := (V'.strand (M.crossing c, β)).2
  have hpt : (L'.movedBy P.symm (s b)).curve j r = (L.movedBy P.symm (s a)).curve i u₀ :=
    (pulled_agreesOff hA hlt hL hL' hs hrest hcross).strand_curve_eq (hcross c) (hoff c) β
  set σ := (L.movedBy P.symm (s a)).curve i
  have hσΦ : ∀ u, Φ (σ u, a) = (L.curve i u, a) := fun u => by
    rw [hs]
    exact Prod.ext ((P.toEquiv (s a)).apply_symm_apply _) rfl
  have hσoff : (σ u₀ 0, σ u₀ 1) ∉ A := by
    refine fun e => hoff c ?_
    have hshadow : (V.movedBy P.symm (s a)).crossingPoint c =
        (L.movedBy P.symm (s a)).shadow i u₀ := by
      cases β
      · exact (V.movedBy P.symm (s a)).meets c
      · rfl
    rw [hshadow]
    exact e
  have hσc : Continuous fun u => (σ u 0, σ u 1) :=
    (by fun_prop : Continuous fun z : EuclideanSpace ℝ (Fin 3) => (z 0, z 1)).comp
      ((L.movedBy P.symm (s a)).smooth i).continuous
  have hmem : ∀ᶠ u in 𝓝 u₀, ∀ τ ∈ Icc a b, Φ (σ u, τ) ∈ T.carrier := by
    filter_upwards [hσc.continuousAt.eventually (hA.isOpen_compl.mem_nhds hσoff)] with u hu τ hτ
    rw [hrest τ hτ _ hu, hσΦ]
    exact hL.1.superset (mem_iUnion.2 ⟨i, u, rfl⟩)
  have hfst : ∀ τ, (fun u => (Φ (σ u, τ)).1) = fun u => P.toEquiv (s τ) (σ u) := fun τ =>
    funext fun u => congrArg Prod.fst (hs τ _)
  have hne : ∀ τ ∈ Icc a b, deriv (fun u => (Φ (σ u, τ)).1) u₀ ≠ 0 := fun τ _ => by
    rw [hfst]
    exact ((L.movedBy P.symm (s a)).movedBy P (s τ)).deriv_ne_zero i u₀
  have hiff := T.sameRay_iff_of_moved_arc hlt hΦ (fun z => by rw [show z = (z.1, z.2) from rfl, hs])
    (((L.movedBy P.symm (s a)).smooth i).differentiable (by simp) u₀) hmem hne hL hL'
    (i := i) (s := u₀) (j := j) (r := r) (congrArg Prod.fst (hσΦ u₀)).symm
    (by
      show L'.curve j r = _
      rw [congrFun (hfst b) u₀, ← hpt]
      exact ((P.toEquiv (s b)).apply_symm_apply _).symm)
  have hb := hiff.1 (by
    rw [show (fun u => (Φ (σ u, a)).1) = L.curve i from funext fun u => congrArg Prod.fst (hσΦ u)])
  rw [hfst] at hb
  -- pull the two velocities back at the time `b`
  have hd : Differentiable ℝ fun x => P.symm.toEquiv (s b) x :=
    (P.symm.smooth.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
  set G := fderiv ℝ (fun x => P.symm.toEquiv (s b) x) (L'.curve j r)
  have e₁ : deriv σ u₀ = G (deriv (fun u => P.toEquiv (s b) (σ u)) u₀) := by
    have hin : P.toEquiv (s b) (σ u₀) = L'.curve j r := by
      rw [← hpt]
      exact (P.toEquiv (s b)).apply_symm_apply _
    have h1 := (hd (L'.curve j r)).hasFDerivAt.comp_hasDerivAt_of_eq u₀
      ((((L.movedBy P.symm (s a)).movedBy P (s b)).smooth i).differentiable (by simp) u₀).hasDerivAt
      hin.symm
    have hid : (fun x => P.symm.toEquiv (s b) x) ∘ ((L.movedBy P.symm (s a)).movedBy P
        (s b)).curve i
        = σ := funext fun u => (P.toEquiv (s b)).symm_apply_apply _
    exact (hid ▸ h1).deriv
  have e₂ : deriv ((L'.movedBy P.symm (s b)).curve j) r = G (deriv (L'.curve j) r) :=
    ((hd (L'.curve j r)).hasFDerivAt.comp_hasDerivAt r
      (((L'.smooth j).differentiable (by simp) r).hasDerivAt)).deriv
  rw [e₁, e₂]
  exact hb.map (G : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))

include hA hlt h hL hL' hΦ' hs hrest hcross in
/-- A free circle that misses the region keeps its points. -/
theorem IsPlanarIsotopyPiece.range_eq_of_moved {k : Fin D.numFreeCircles}
    (hk : ¬ (V.movedBy P.symm (s a)).MeetsOver A (.inr k)) :
    ¬ (V'.movedBy P.symm (s b)).MeetsOver A (.inr (M.circle k)) ∧
    range ((L'.movedBy P.symm (s b)).curve (V'.freeCircle (M.circle k)).1) =
      range ((L.movedBy P.symm (s a)).curve (V.freeCircle k).1) := by
  obtain ⟨γ, W, -, hW⟩ := h
  obtain ⟨-, hfin⟩ := hW k
  set i := (V.freeCircle k).1
  set C : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun q =>
    P.symm.toEquiv (s q.1) ((γ.link q.1).curve (γ.component q.1 i) q.2)
  have hback : ∀ τ y, Φ.symm (y, τ) = (P.symm.toEquiv (s τ) y, τ) := fun τ y => by
    rw [Equiv.symm_apply_eq, hs]
    exact Prod.ext ((P.toEquiv (s τ)).apply_symm_apply y).symm rfl
  -- the map back is continuous, being the inverse of a diffeomorphism of space-time
  have hC : ContinuousOn C (Icc a b ×ˢ univ) := by
    have h1 : ContinuousOn (fun q : ℝ × ℝ =>
        (Φ.symm ((γ.link q.1).curve (γ.component q.1 i) q.2, q.1)).1) (Icc a b ×ˢ univ) :=
      continuous_fst.comp_continuousOn
        (hΦ'.comp_continuousOn ((γ.continuousOn i).prodMk continuousOn_fst))
    simpa only [hback] using h1
  have hi : ∀ t, (L.movedBy P.symm (s a)).shadow i t ∉ A := fun t e => hk ⟨(i, t), rfl, e⟩
  have hmaps : MapsTo C (Icc a b ×ˢ univ) (range ((L.movedBy P.symm (s a)).curve i)) := by
    refine Link.mapsTo_range_of_off hA hi (isPreconnected_Icc.prod isPreconnected_univ) hC
      (fun q hq hqA => ?_) (p₀ := (a, 0)) ⟨left_mem_Icc.2 hlt.le, mem_univ _⟩
      ⟨0, (congrArg (P.symm.toEquiv (s a)) (γ.start_eq i 0)).symm⟩
    have h1 : Φ (C q, q.1) = ((γ.link q.1).curve (γ.component q.1 i) q.2, q.1) := by
      rw [hs]
      exact Prod.ext ((P.toEquiv (s q.1)).apply_symm_apply _) rfl
    have h2 := (hrest q.1 hq.1 _ hqA).1 (by
      rw [h1]
      exact (γ.isSliceAt q.1 hq.1).1.superset (mem_iUnion.2 ⟨_, q.2, rfl⟩))
    rw [hs] at h2
    rw [Link.image_movedBy]
    exact ⟨_, hL.1.subset h2, (P.toEquiv (s a)).symm_apply_apply _⟩
  set K := range ((L'.movedBy P.symm (s b)).curve (V'.freeCircle (M.circle k)).1)
  have hsub : K ⊆ range ((L.movedBy P.symm (s a)).curve i) := by
    rintro _ ⟨t, rfl⟩
    obtain ⟨φ, hφ⟩ := γ.final_eq i
    obtain ⟨u, rfl⟩ := φ.surjective t
    obtain ⟨v, hv⟩ := hmaps (show (b, u) ∈ Icc a b ×ˢ univ from
      ⟨right_mem_Icc.2 hlt.le, mem_univ _⟩)
    refine ⟨v, hv.trans ?_⟩
    show P.symm.toEquiv (s b) ((γ.link b).curve (γ.component b i) u) =
      P.symm.toEquiv (s b) (L'.curve (V'.freeCircle (M.circle k)).1 (φ.toFun u))
    rw [← hφ u, hfin]
  have hag := pulled_agreesOff (V := V) (V' := V') hA hlt hL hL' hs hrest hcross
  have hk' : ¬ (V'.movedBy P.symm (s b)).MeetsOver A (.inr (M.circle k)) := by
    rintro ⟨q, hq, hqA⟩
    obtain ⟨v, hv⟩ := hsub ⟨q.2, congrArg ((L'.movedBy P.symm (s b)).curve · q.2)
      (show q.1 = _ from hq).symm⟩
    refine hi v ?_
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => (x 0, x 1)) hv
    show ((L.movedBy P.symm (s a)).curve i v 0, (L.movedBy P.symm (s a)).curve i v 1) ∈ A
    rw [this]
    exact hqA
  obtain ⟨k₀, -, he⟩ := hag.circle _ hk'
  obtain ⟨v, hv⟩ := he.subset ⟨(0 : ℝ), rfl⟩
  obtain ⟨w, hw⟩ := hsub ⟨(0 : ℝ), rfl⟩
  obtain rfl : k₀ = k := (V.movedBy P.symm (s a)).freeCircle.injective
    (Subtype.ext ((L.movedBy P.symm (s a)).eq_imp _ _ _ _ (hv.trans hw.symm)).1)
  exact ⟨hk', he⟩

include hA hlt h hL hL' hΦ hΦ' hs hrest hcross hoff in
/-- The isotopy keeps the places over the region. -/
theorem IsPlanarIsotopyPiece.meetsOver_iff_of_moved
    (p : (Fin D.numCrossings × Fin 4) ⊕ Fin D.numFreeCircles) :
    (V.movedBy P.symm (s a)).MeetsOver A p ↔
      (V'.movedBy P.symm (s b)).MeetsOver A (M.point p) := by
  have hag := pulled_agreesOff (V := V) (V' := V') hA hlt hL hL' hs hrest hcross
  rcases p with y | k
  · exact hag.meetsOver_inl_iff hA M hoff
      (fun c β => hag.strand_curve_eq (hcross c) (hoff c) β)
      (pulled_sameRay hA hlt hL hL' hΦ hs hrest hcross hoff) y
  · refine ⟨fun hm => by_contra fun hn => ?_, fun hm => by_contra fun hn =>
      (h.range_eq_of_moved hA hlt hL hL' hΦ' hs hrest hcross hn).1 hm⟩
    obtain ⟨k₀, hk₀, he⟩ := hag.circle _ hn
    obtain ⟨-, he'⟩ := h.range_eq_of_moved hA hlt hL hL' hΦ' hs hrest hcross hk₀
    obtain ⟨u, hu⟩ := (he.trans he'.symm).subset ⟨(0 : ℝ), rfl⟩
    obtain rfl : k₀ = k := M.circle.injective ((V'.movedBy P.symm (s b)).freeCircle.injective
      (Subtype.ext ((L'.movedBy P.symm (s b)).eq_imp _ _ _ _ hu).1))
    exact hk₀ hm

end LinkCobordism

end Canon

end
