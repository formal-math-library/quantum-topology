/-
A regular surface of positive genus gives a diagram of its knot with one generator of greatest
level.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Centring.Levels
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Centring.MeridianMap
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Centring.SaddleExists
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Centring.SheetType
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Closing
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.SaddlePattern.Surface
import Canon.KnotFloer.Proofs.Fibred.RegularFlow
import Canon.KnotFloer.Proofs.Fibred.SlabFlow
import Canon.KnotFloer.Proofs.Fibred.StateInjective
import Canon.Lemmas.FloerApplications.Signs.FreeTop.Proofs.Levels
import Canon.Lemmas.FloerAnalysis.Grid.Proofs.KnotDiagramData
import Canon.Lemmas.KnotFloer.GenusDetection.SignedLevels

/-!
# One generator of greatest level

When the angle map of the exterior of a surface of positive genus has no critical point on the
exterior, the flow without zeros on the cut exterior gives, over the slab of the surface and back
along the fingers, a flow of the outside of a tube with one state off the middle fibres.  Read as a
diagram of the knot, that state is the one generator with no point on them, so with levels minus
the number of such points it alone has the greatest level.

## Main results

* `FarFloer.FibredDetection.hasSingleTop_of_lone_state`
* `FarFloer.FibredDetection.exists_hasSingleTop_of_regular`
-/

noncomputable section

open Set Filter Function Topology
open Canon Canon.Sutured HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff

namespace FarFloer.FibredDetection

open SideFlow (mid)

/-- A generator has no point on the fibres `P` exactly when its state misses them. -/
private theorem forall_notMem_fibres_iff {M : Canon.ClosedOrientedManifold 3}
    {K : _root_.Knot.Link (𝓡 3) M.carrier 1} {h s : M.carrier → ℝ}
    {F : SideFlow (Manifold.Orientation.ofOther M.orientation) h s} {G : FilledFlow K F}
    {D : PointedDiagram} {z : Fin D.k → D.Surface} (R : G.Reading D z)
    (P : Fin F.size → Fin F.size → Prop) (hh : Continuous h)
    {σ : D.Generator → Fin D.d → Circle}
    (hσ : ∀ x, SymmetricProductSpace.mk (fun j => D.lower j (σ x j)) =
      (x : SymmetricProductSpace D.Surface D.d)) (t : D.Generator) :
    (∀ j, D.lower j (σ t j) ∉ {p | ∃ a b, P (R.lowIndex a) (R.highIndex b) ∧
        p ∈ range (D.lower a) ∧ p ∈ range (D.upper b)}) ↔
      ∀ i j, P i j → Disjoint (R.stateOf t) (F.connection i j) := by
  refine ⟨fun hn i i' hP => disjoint_left.2 fun q hqt hq => ?_, fun hd j => ?_⟩
  · obtain ⟨hqr, hqp⟩ := hqt
    obtain ⟨j, hj⟩ : ∃ j, D.lower j (σ t j) = R.back q := by
      rwa [← hσ t, SymmetricProductSpace.mem_points_mk] at hqp
    obtain ⟨hlo, hhi⟩ := (G.mem_connection_iff hh).1 hq
    refine hn j ⟨R.lowIndex.symm i, R.highIndex.symm i', ?_, ?_, ?_⟩
    · simpa using hP
    · rw [hj]
      refine (R.back_mem_lower_iff hqr _).2 ?_
      rwa [R.lowIndex.apply_symm_apply]
    · rw [hj]
      refine (R.back_mem_upper_iff hqr _).2 ?_
      rwa [R.highIndex.apply_symm_apply]
  · refine R.notMem_fibres_of_disjoint P hh hd hσ (fun p hp => ?_) j
    simpa [FilledFlow.Reading.stateOf, R.back_collar] using hp

/-- **A side flow with one state off some fibres counted by an angle** gives a diagram of its knot
with one generator of greatest level. -/
theorem hasSingleTop_of_lone_state {L : _root_.Knot.Link (𝓡 3) SphereThree 1}
    {T : _root_.Knot.Tube L} {h s : SphereThree → ℝ}
    (he : IsExteriorSide
      (M := { carrier := SphereThree, orientation := ManifoldOrientation.sphere 3 }) T 1 h s)
    (hT : T.PreservesOrientation slabFlowOrientation) (F' : SideFlow slabFlowOrientation h s)
    (P : Fin F'.size → Fin F'.size → Prop) (hsize : 0 < F'.size)
    (Φ : C(↥(range (L.toCircle 0))ᶜ, Circle)) {b : ℝ → ℝ} (hb : Continuous b)
    (hb₂ : ∀ a, b (a + 2 * Real.pi) = b a - 2 * Real.pi)
    (hnear : ∀ (t : ℝ) (w : ℂ), ‖w‖ < 1 / 2 →
      ∀ (hm : T.toFun 0 (t, w) ∈ (range (L.toCircle 0))ᶜ) (a : ℝ),
        w = (‖w‖ : ℂ) * Complex.exp (a * Complex.I) → Φ ⟨_, hm⟩ = Circle.exp (b a))
    (hl : ∀ i x (hx : x ∈ (range (L.toCircle 0))ᶜ),
      x ∈ unstableIn h F'.field (F'.low i) → (Φ ⟨x, hx⟩ : ℂ) ≠ -Complex.I)
    (hr : ∀ j x (hx : x ∈ (range (L.toCircle 0))ᶜ),
      x ∈ stableIn h F'.field (F'.high j) → (Φ ⟨x, hx⟩ : ℂ) ≠ Complex.I)
    (hP : ∀ i j x (hx : x ∈ (range (L.toCircle 0))ᶜ), x ∈ F'.connection i j →
      ((Φ ⟨x, hx⟩ : ℂ).re < 0 ↔ P i j))
    {x : Set SphereThree} (hx : F'.IsState x)
    (hav : ∀ i j, P i j → Disjoint x (F'.connection i j))
    (hone : ∀ y, F'.IsState y → (∀ i j, P i j → Disjoint y (F'.connection i j)) → y = x) :
    ∃ (D : PointedDiagram) (z : Fin D.k → D.Surface), D.k = 1 ∧
      D.IsKnotDiagramOf (Manifold.sphereOrientation 3) z L ∧ D.IsAdmissible ∧
      Signs.HasSingleTop D (Set.finite_range z).toFinset := by
  classical
  have hh := he.contMDiff_height.continuous
  have : SimplyConnectedSpace SphereThree := simplyConnectedSpace_sphere (by simp)
  obtain ⟨G₀, D, z, hk, hK, ⟨R⟩, -⟩ := exists_filledFlow_reading he F' hsize
  rw [ofOther_sphere] at hK
  choose σ σ' ρ hσ hρ using FloerAnalysis.Grid.exists_parameters (D := D)
  have hlev := R.isLevel_neg_fibreCount P hh hT one_half_pos Φ hb hb₂ hnear
    (fun i x hx _ => hl i x hx) (fun j x hx _ => hr j x hx) (fun i j x hx _ => hP i j x hx) hσ hρ
  refine ⟨D, z, hk, hK, FloerAnalysis.Grid.isAdmissible_of_isKnotDiagramOf_sphere hk hK, _, hlev,
    ?_⟩
  obtain ⟨t₀, rfl⟩ := R.exists_stateOf_eq hh hx
  refine ⟨t₀, fun t ht => ?_⟩
  beta_reduce
  rw [neg_lt_neg_iff, Nat.cast_lt]
  refine lt_of_eq_of_lt (Finset.card_eq_zero.2 ?_) (Finset.card_pos.2 ?_)
  · simp only [Finset.filter_eq_empty_iff]
    exact fun j _ => (forall_notMem_fibres_iff R P hh hσ t₀).2 hav j
  -- another generator has a point on a fibre
  obtain ⟨j, hj⟩ := not_forall.1 fun hn => ht (stateOf_injective R (hone _ (R.isState_stateOf hh t)
    ((forall_notMem_fibres_iff R P hh hσ t).1 hn)))
  simp only [Finset.Nonempty, Finset.mem_filter]
  exact ⟨j, Finset.mem_univ j, not_not.1 hj⟩

variable {k : Canon.Knot} {E : Piece SphereThree} {φ : SphereThree → ℂ}
  {τ : Circle × ℂ → EuclideanSpace ℝ (Fin 3)} {F : SeifertSurface k.1}

/-- **A regular surface has one generator on top.**  If the angle map of the exterior of a surface
of positive genus has no critical point on the exterior, a doubly pointed admissible diagram of
the knot has one generator of greatest level. -/
theorem exists_hasSingleTop_of_regular (hX : IsSurfaceExterior F τ E φ)
    (hreg : ∀ x, 0 ≤ E.height x → mfderiv (𝓡 3) 𝓘(ℝ, ℂ) φ x ≠ 0) {g : ℕ} (hpos : 0 < g)
    (hF : F.HasGenus g) :
    ∃ (L : _root_.Knot.Link (𝓡 3) SphereThree 1) (D : PointedDiagram) (z : Fin D.k → D.Surface),
      L.carrier = k.1.sphereImage ∧ D.k = 1 ∧
      D.IsKnotDiagramOf (Manifold.sphereOrientation 3) z L ∧ D.IsAdmissible ∧
      Signs.HasSingleTop D (Set.finite_range z).toFinset := by
  have : SimplyConnectedSpace SphereThree := simplyConnectedSpace_sphere (by simp)
  obtain ⟨E₁, hh, -, hsign, hbd, hsheet⟩ := hX.exists_meridianExterior
  obtain ⟨ε, hadm, F₁, h0, hiso⟩ :=
    (eventually_exists_regularFlow hX hreg hh hsign hbd slabFlowOrientation).exists
  obtain ⟨S, m, G, F₂, lo, hi, c, f, U, hS, hStr, hf, hav, hone, -, hread, hU, hU0, hU1⟩ :=
    exists_slabFlow_avoiding hX hh hsign hsheet hadm F₁
  -- a saddle, as the surface has genus
  have hφ := hX.isSheet
  obtain ⟨_, hsurf⟩ := hφ.exists_isSheetSurface
  have := hsurf.isManifold
  obtain ⟨o₂⟩ := hsurf.nonempty_orientation hφ slabFlowOrientation
  have hsaddle := G.size_pos_of_genus_pos hφ hsurf hS o₂ (hX.isOfType_sheet hF) hpos
  -- back along the fingers to the outside of a tube
  obtain ⟨L, T, hL, hT, hTeq, hside⟩ := hX.exists_isExteriorSide_rev
  obtain ⟨e, hec, -, he0, -, he1, heside, hesign⟩ :=
    hU.exists_back slabFlowOrientation (s := fun x => E₁.sign x / 2)
      (fun x _ => by rw [hU0]; constructor <;> constructor <;> intro h <;> linarith)
      isClosed_empty (fun x hx => hx.elim)
  rw [hU1] at hesign
  simp only [hh] at heside hesign
  have hout := hh ▸ hside E₁ hh hsign
  have h1 := heside 1 (right_mem_Icc.2 zero_le_one)
  have hinj : Injective (e 1 : SphereThree → SphereThree) := (e 1).injective
  let Fx := F₂.carry (e 1) he1 E.isCompactSide E.isCompactSide hS hout.contMDiff_sign hStr
    (surjective_mfderiv_half_sign hh) (fun x => (h1 x).1) (fun x => (h1 x).2) hesign
  obtain ⟨hd₁, hd₂⟩ := discs_congr (h := E.height ∘ (e 1).symm) (h' := E.height)
    (fun y => by simpa using (h1 ((e 1).symm y)).1.symm) (fieldImage (e 1) F₂.field)
  have hu : ∀ (i : Fin F₂.size) p, e 1 p ∈ unstableIn E.height Fx.field (Fx.low i) ↔
      p ∈ unstableIn E.height F₂.field (F₂.low i) := fun i p => by
    simp only [Fx, SideFlow.carry, SideFlow.ofEdge, SideFlow.map, comp_apply, ← hd₁,
      unstableIn_fieldImage, hinj.mem_set_image]
  have hs : ∀ (j : Fin F₂.size) p, e 1 p ∈ stableIn E.height Fx.field (Fx.high j) ↔
      p ∈ stableIn E.height F₂.field (F₂.high j) := fun j p => by
    simp only [Fx, SideFlow.carry, SideFlow.ofEdge, SideFlow.map, comp_apply, ← hd₂,
      stableIn_fieldImage, hinj.mem_set_image]
  have hconn : ∀ i j : Fin F₂.size, Fx.connection i j = e 1 '' F₂.connection i j := fun i j => by
    ext x
    obtain ⟨p, rfl⟩ : ∃ p, e 1 p = x := (e 1).surjective x
    rw [hinj.mem_set_image]
    exact and_congr (hu i p) (hs j p)
  -- the angle counts the middle fibres
  obtain ⟨Φ, b, hb, hb₂, hnear, hval⟩ :=
    hX.exists_meridianMap hTeq hread.angle_mem e hec he0 heside
  have hv := fun (p : SphereThree) (hx : e 1 p ∈ (range (L.toCircle 0))ᶜ) (hp : 0 < E.height p) =>
    hval _ hx ((h1 p).1.2 hp).le
  have hcarry : IsTransfer F₂ Fx (e 1 '' ·) := (isTransfer_ofEdge _ _ _ _ _ _).comp
    (isTransfer_map F₂ (e 1) he1 _ _)
  let P : Fin Fx.size → Fin Fx.size → Prop := fun i j => ∃ z, i = lo (mid z) ∧ j = hi (mid z)
  obtain ⟨D, z, hk, hK, hA, htop⟩ := hasSingleTop_of_lone_state hout
    (by rw [slabFlowOrientation, ofOther_sphere]; exact hT) Fx P (lo (mid ⟨0, hsaddle⟩)).pos Φ hb
      hb₂ hnear
    (fun i x hx hm => by
      obtain ⟨p, rfl⟩ : ∃ p, e 1 p = x := (e 1).surjective x
      have hp := (hu i p).1 hm
      obtain ⟨γ, -, hpos', rfl, -⟩ := id hp
      have hp0 : 0 < E.height (γ 0) := hpos' 0 self_mem_Iic
      rw [ne_eq, (hv _ hx hp0).1, (e 1).symm_apply_apply]
      exact fun h => hread.notMem_upper _ hp0 h i hp)
    (fun j x hx hm => by
      obtain ⟨p, rfl⟩ : ∃ p, e 1 p = x := (e 1).surjective x
      have hp := (hs j p).1 hm
      obtain ⟨γ, -, hpos', rfl, -⟩ := id hp
      have hp0 : 0 < E.height (γ 0) := hpos' 0 self_mem_Ici
      rw [ne_eq, (hv _ hx hp0).2.1, (e 1).symm_apply_apply]
      exact fun h => hread.notMem_lower _ hp0 h j hp)
    (fun i j x hx hm => by
      rw [show Fx.connection i j = _ from hconn i j] at hm
      obtain ⟨p, hp, rfl⟩ := hm
      obtain ⟨γ, -, hpos', rfl, -⟩ := id hp.1
      rw [(hv _ hx (hpos' 0 self_mem_Iic)).2.2, (e 1).symm_apply_apply]
      exact hread.middle_iff i j _ hp)
    (x := e 1 '' f _) (hcarry.state _ (hf.state _ hiso.1))
    (fun i j ⟨w, hi', hj'⟩ => by
      subst hi' hj'
      rw [show Fx.connection (lo (mid w)) (hi (mid w)) = _ from hconn _ _]
      exact (disjoint_image_iff hinj).2 (hav _ hiso.1 w))
    (fun y hy hy' => by
      obtain ⟨y, rfl⟩ := (e 1).surjective.image_surjective y
      refine congrArg (e 1 '' ·) (hone h0 _ hiso.1 y
        ((SideFlow.isState_map_iff _ _ _ _ _).1 ((SideFlow.isState_ofEdge_iff _ _ _ _ _ _).1 hy))
        fun w => ?_)
      have h := hy' _ _ ⟨w, rfl, rfl⟩
      rw [show Fx.connection (lo (mid w)) (hi (mid w)) = _ from hconn _ _] at h
      exact (disjoint_image_iff hinj).1 h)
  exact ⟨L, D, z, hL, hk, hK, hA, htop⟩

end FarFloer.FibredDetection

end
