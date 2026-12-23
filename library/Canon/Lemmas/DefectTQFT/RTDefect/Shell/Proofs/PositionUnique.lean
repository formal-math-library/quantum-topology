/-
The standard position of the punctures of a decorated sphere is unique up to isotopy.
-/
import Canon.Lemmas.DefectTQFT.RT.MappingCylinder.Isotopy
import Canon.Lemmas.DefectTQFT.RT.MappingCylinder.Operator
import Canon.Lemmas.DefectTQFT.RTDefect.Shell.FrontTracks
import Canon.Lemmas.DefectTQFT.RTDefect.Shell.Proofs.PositionHomotopy
import Canon.Lemmas.DefectTQFT.RTDefect.Shell.Proofs.PunctureVectors
import Canon.Lemmas.Surface.MarkedIsotopy.Proofs.Sphere

/-!
# Uniqueness of the standard position

Two isomorphisms that bring the surface of a decorated sphere in the standard position differ by an
isotopy that keeps the punctures with the directions there.  So they have the same operator.

## Main results

* `DefectTQFT.RTDefect.IsStandardPosition.exists_isotopy`: the isotopy.
* `DefectTQFT.RTDefect.IsStandardPosition.operator_eq`: all standard positions have one operator.
-/

open ComplementaryLemmas.RTDefect BordismB CategoryTheory DGGPR Filter FurtherTheory.RTDefect Set TensorCat
open scoped Manifold ContDiff Topology

noncomputable section

universe v

namespace DefectTQFT.RTDefect

section Front

variable {N : ℕ}

/-- The vectors on the sphere that point to the front of a row of punctures. -/
def frontVector (N : ℕ) (x : (ClosedOrientedManifold.sphere 2).carrier) :
    EuclideanSpace ℝ (Fin 2) :=
  mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (fun z : ℂ => rowChart N z) (((rowChart N).symm x).elim 0 id)
    (-Complex.I / 4 : ℂ)

theorem frontVector_rowChart (z : ℂ) : frontVector N (rowChart N z) =
    (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (fun z : ℂ => rowChart N z) z (-Complex.I / 4 : ℂ) :
      EuclideanSpace ℝ (Fin 2)) := by
  have h : ((rowChart N).symm (rowChart N z)).elim 0 id = z := by
    rw [(rowChart N).symm_apply_apply]
    rfl
  exact congrArg (fun z => (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (fun z : ℂ => rowChart N z) z
    (-Complex.I / 4 : ℂ) : EuclideanSpace ℝ (Fin 2))) h

/-- At the punctures of a row a function grows to the front that is positive on the front alone. -/
theorem exists_front (j : Fin N) :
    ∃ u : (ClosedOrientedManifold.sphere 2).carrier → ℝ,
      ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ∞ u (rowChart N (j : ℂ)) ∧ u (rowChart N (j : ℂ)) = 0 ∧
      (0 : ℝ) < mfderiv (𝓡 2) 𝓘(ℝ, ℝ) u (rowChart N (j : ℂ)) (frontVector N (rowChart N (j : ℂ))) ∧
      ∀ x, 0 < u x → ∀ i, (rowChart N).symm x ∈ slit i := by
  let u (x : (ClosedOrientedManifold.sphere 2).carrier) : ℝ :=
    ((rowChart N).symm x).elim 0 fun z => -z.im
  have hu (z : ℂ) : u (rowChart N z) = -z.im := by
    show ((rowChart N).symm (rowChart N z)).elim 0 (fun z : ℂ => -z.im) = -z.im
    rw [(rowChart N).symm_apply_apply]
    rfl
  have hj : (j : ℂ) ∈ rowDiscs N := mem_iUnion.2 ⟨j, Metric.mem_ball_self (by norm_num)⟩
  have h := isLocalDiffeomorphAt_rowChart hj
  have hs : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ∞ u (rowChart N (j : ℂ)) := by
    refine ContMDiffAt.congr_of_eventuallyEq ((-Complex.imCLM).contDiff.contMDiff.contMDiffAt.comp
      (rowChart N (j : ℂ)) h.localInverse_contMDiffAt) ?_
    filter_upwards [h.localInverse_eventuallyEq_right] with x hx
    exact (congrArg u hx.symm).trans (hu _)
  refine ⟨u, hs, (hu j).trans (by simp), ?_, fun x hx i => ?_⟩
  · have h1 : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) (u ∘ fun z : ℂ => rowChart N z) j : ℂ →L[ℝ] ℝ) =
        -Complex.imCLM := by
      rw [show (u ∘ fun z : ℂ => rowChart N z) = (-Complex.imCLM : ℂ →L[ℝ] ℝ) from funext hu]
      exact (-Complex.imCLM).mfderiv_eq
    rw [frontVector_rowChart]
    refine (show (0 : ℝ) < 1 / 4 by norm_num).trans_eq (((congrArg (fun L : ℂ →L[ℝ] ℝ =>
      L (-Complex.I / 4)) h1).trans (by simp [neg_div])).symm.trans ?_)
    exact mfderiv_comp_apply (j : ℂ) (g := u) (f := fun z : ℂ => rowChart N z)
      (hs.mdifferentiableAt (by simp)) (h.mdifferentiableAt (by simp)) (-Complex.I / 4 : ℂ)
  · obtain ⟨z, rfl⟩ := (rowChart N).surjective x
    rw [(rowChart N).symm_apply_apply]
    induction z using OnePoint.rec with
    | infty =>
      have h1 : u (rowChart N OnePoint.infty) = 0 := by
        show ((rowChart N).symm (rowChart N OnePoint.infty)).elim 0 (fun z : ℂ => -z.im) = 0
        rw [(rowChart N).symm_apply_apply]
        rfl
      exact (hx.ne' h1).elim
    | coe z => exact ⟨z, rfl, fun h => by rw [hu, h, neg_zero] at hx; exact (lt_irrefl _ hx).elim⟩

end Front

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)} {d : SphereDrawing P E}
  {left right : ℕ} {back : ∀ b, Fin (d.marks b).length → ℕ} {h : IsEquator d left right back}
  {τ : d.sphere.Space ≃ₜ d.surface.surface.carrier} {F F' : SurfaceIso d.surface (punctureSphere d)}

variable (d) in
/-- The places of the punctures in the row. -/
def places : Set (ClosedOrientedManifold.sphere 2).carrier :=
  range fun j : Fin (size d.marks) => rowChart (size d.marks) (j : ℂ)

theorem mem_places {x : (ClosedOrientedManifold.sphere 2).carrier} :
    x ∈ places d ↔ ∃ q, (punctureMark d q).pt = x := by
  constructor
  · rintro ⟨j, rfl⟩
    obtain ⟨q, rfl⟩ := surjective_place j
    exact ⟨q, punctureMark_pt d q⟩
  · rintro ⟨q, rfl⟩
    exact ⟨place q, (punctureMark_pt d q).symm⟩

theorem frontVector_punctureMark (q : Puncture d.marks) :
    frontVector (size d.marks) (punctureMark d q).pt = (punctureMark d q).vec := by
  rw [punctureMark_pt, punctureMark_vec]
  exact frontVector_rowChart _

/-- A standard position carries the marked points to their places. -/
theorem IsStandardPosition.map_eq (hF : IsStandardPosition h τ F) {q : Puncture d.marks}
    {x : d.sphere.Space} (hx : d.sphere.support x.1 = {(d.marks q.1)[q.2]})
    {m : MarkedPoint (regionProduct E d.regions).carrier d.surface.surface}
    (hm : m ∈ d.surface.marks) (hmx : τ x = m.pt) :
    MarkedPoint.map F.toDiffeomorph m = punctureMark d q := by
  refine (punctureSphere d).injOn_pt (F.image_marks ▸ mem_image_of_mem _ hm)
    (marks_punctureSphere d ▸ mem_range_self q) ?_
  obtain ⟨c, H, -, -, -, h1, hq⟩ := hF (place q).pos
  show F.toDiffeomorph m.pt = _
  rw [← hmx, ← h1, (hq q x hx).1, punctureMark_pt]

/-- **Two standard positions differ by an isotopy** that keeps the punctures with the directions
there. -/
theorem IsStandardPosition.exists_isotopy (hτ : IsMarkedBy d τ) (hF : IsStandardPosition h τ F)
    (hF' : IsStandardPosition h τ F') :
    ∃ Ψ : ℝ → (ClosedOrientedManifold.sphere 2).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
        (ClosedOrientedManifold.sphere 2).carrier,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞
        (fun z : ℝ × (ClosedOrientedManifold.sphere 2).carrier => Ψ z.1 z.2) ∧
      Ψ 0 = Diffeomorph.refl (𝓡 2) (ClosedOrientedManifold.sphere 2).carrier ∞ ∧
      (∀ y, Ψ 1 (F.toDiffeomorph y) = F'.toDiffeomorph y) ∧
      ∀ t, Surface.KeepsDirections (places d) (frontVector (size d.marks)) (Ψ t) := by
  obtain ⟨m, hmarks, hm⟩ := hτ.exists_marks
  have hmF {F} (hF : IsStandardPosition h τ F) (q) :
      MarkedPoint.map F.toDiffeomorph (m q) = punctureMark d q :=
    hF.map_eq (support_edgePoint_zero _) (hmarks ▸ mem_range_self q) (hm q).2.2.1
  -- the change of the position
  let G : (ClosedOrientedManifold.sphere 2).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
    (ClosedOrientedManifold.sphere 2).carrier := (F.symm.trans F').toDiffeomorph
  have hGF (y) : G (F.toDiffeomorph y) = F'.toDiffeomorph y :=
    congrArg F'.toDiffeomorph (F.toDiffeomorph.symm_apply_apply y)
  have hG : Surface.KeepsDirections (places d) (frontVector (size d.marks)) G := fun p hp => by
    obtain ⟨q, rfl⟩ := mem_places.1 hp
    have h₁ : MarkedPoint.map G (punctureMark d q) = punctureMark d q :=
      (congrArg (MarkedPoint.map G) (hmF hF q)).symm.trans ((MarkedPoint.map_trans F.toDiffeomorph
        (F.symm.trans F').toDiffeomorph (m q)).symm.trans ((congrArg (MarkedPoint.map · (m q))
          (Diffeomorph.ext hGF)).trans (hmF hF' q)))
    refine ⟨congrArg MarkedPoint.pt h₁, 1, one_pos, ?_⟩
    rw [one_smul, frontVector_punctureMark]
    exact congrArg (fun m : MarkedPoint _ _ => (m.vec : EuclideanSpace ℝ (Fin 2))) h₁
  have ho : (ClosedOrientedManifold.sphere 2).orientation.Preserves
    (ClosedOrientedManifold.sphere 2).orientation G := (F.symm.trans F').preserves
  have hv : ∀ p ∈ places d, frontVector (size d.marks) p ≠ 0 := fun p hp h => by
    obtain ⟨q, rfl⟩ := mem_places.1 hp
    exact (punctureMark d q).vec_ne_zero ((frontVector_punctureMark q).symm.trans h)
  rcases le_or_gt (size d.marks) 1 with hN | hN
  · obtain ⟨Ψ, h₁, h₂, h₃, h₄⟩ := Surface.exists_isotopy_sphere_keeping_directions (by
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
      obtain rfl : i = j := Fin.ext (by omega)
      rfl) hv ho hG
    exact ⟨Ψ, h₁, h₂, fun y => h₃ ▸ hGF y, h₄⟩
  -- near the punctures the change of the position is an isotopy `ψ`
  obtain ⟨ψ, hψ, hψ0, hψk, hψ1⟩ := Surface.exists_isotopy_eq_near_points _ (finite_range _) hv ho hG
  have hψs := Manifold.contMDiff_symm_family hψ fun x hx => by
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
    exact hx.elim
  have hφ : ∀ p ∈ places d, ∀ᶠ y in 𝓝 p, (G.trans (ψ 1).symm) y = y := fun p hp => by
    filter_upwards [hψ1 p hp] with y hy
    exact (congrArg (ψ 1).symm hy.symm).trans ((ψ 1).symm_apply_apply y)
  -- the homotopy to the rest of the change
  obtain ⟨K, hK, hKv⟩ := hF.exists_homotopy hN hF'
  let κ := rowChart (size d.marks)
  let e : C((ClosedOrientedManifold.sphere 2).carrier, d.sphere.Space) :=
    ⟨fun y => τ.symm (F.toDiffeomorph.symm y),
      τ.symm.continuous.comp F.toDiffeomorph.symm.continuous⟩
  have he₀ (y) : (positionChart τ F).comp e y = κ.symm y := by
    show κ.symm (F.toDiffeomorph (τ (τ.symm (F.toDiffeomorph.symm y)))) = κ.symm y
    rw [τ.apply_symm_apply]
    exact congrArg κ.symm (F.toDiffeomorph.apply_symm_apply y)
  have he₁ (y) : (positionChart τ F').comp e y = κ.symm (G y) := by
    show κ.symm (F'.toDiffeomorph (τ (τ.symm (F.toDiffeomorph.symm y)))) = _
    rw [τ.apply_symm_apply]
    rfl
  let B : ((positionChart τ F').comp e).Homotopy
      ⟨fun y => κ.symm ((ψ 1).symm (G y)), κ.symm.continuous.comp
        ((ψ 1).symm.continuous.comp G.continuous)⟩ :=
    { toFun := fun z => κ.symm ((ψ z.1).symm (G z.2))
      continuous_toFun := κ.symm.continuous.comp (hψs.continuous.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk (G.continuous.comp continuous_snd)))
      map_zero_left := fun y => by
        rw [he₁]
        show κ.symm ((ψ 0).symm (G y)) = _
        rw [hψ0]
        rfl
      map_one_left := fun y => rfl }
  have hB : KeepsPlaces (size d.marks) B := fun s y j => by
    rw [he₁]
    refine κ.symm_apply_eq.trans (Iff.trans ?_ κ.symm_apply_eq.symm)
    exact (ψ s).toEquiv.symm_apply_eq.trans (Eq.congr_right (hψk s _ (mem_range_self j)).1)
  let L := (K.compContinuousMap e).trans B
  have hL : KeepsPlaces (size d.marks) L := KeepsPlaces.trans (fun s y j => hK s (e y) j) hB
  have hplace (z) : κ z ∈ places d ↔ ∃ j : Fin (size d.marks), z = ((j : ℂ) : OnePoint ℂ) :=
    exists_congr fun j => κ.injective.eq_iff.trans eq_comm
  -- the points of the edges at the punctures have contractible tracks
  have htrack : ∀ p ∈ places d, ∃ᶠ y in 𝓝[≠] p,
      ∃ Γ : C(unitInterval × unitInterval, (ClosedOrientedManifold.sphere 2).carrier),
        (∀ t, Γ (0, t) = κ (L (t, y))) ∧ (∀ t, Γ (1, t) = y) ∧ (∀ s, Γ (s, 0) = y ∧ Γ (s, 1) = y) ∧
          ∀ w, Γ w ∉ places d := by
    rintro _ ⟨j, rfl⟩
    obtain ⟨q, rfl⟩ := surjective_place j
    obtain ⟨u, hu, hu0, hud, hu'⟩ := exists_front (place q)
    obtain ⟨-, -, hm0, hmd⟩ := hm q
    set w := edgePoint (pair_mem_faces_tangent q).2
    have hFw {F} (hF : IsStandardPosition h τ F) :
        F.toDiffeomorph (τ (w 0)) = rowChart (size d.marks) (place q : ℂ) :=
      (congrArg F.toDiffeomorph hm0).trans ((congrArg MarkedPoint.pt (hmF hF q)).trans
        (punctureMark_pt d q))
    have hd : HasMFDerivWithinAt 𝓘(ℝ, ℝ) (𝓡 2) (fun r => F'.toDiffeomorph (τ (w r))) (Icc 0 1) 0
        (ContinuousLinearMap.toSpanSingleton ℝ
          (frontVector (size d.marks) (rowChart (size d.marks) (place q : ℂ)))) := by
      have h1 := HasMFDerivAt.comp_hasMFDerivWithinAt (g := F'.toDiffeomorph)
        (f := fun r => τ (w r)) 0 (F'.toDiffeomorph.mdifferentiable (by simp) _).hasMFDerivAt hmd
      let D (y) : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
        mfderiv (𝓡 2) (𝓡 2) F'.toDiffeomorph y
      have h2 : D (τ (w 0)) (m q).vec =
          frontVector (size d.marks) (rowChart (size d.marks) (place q : ℂ)) := by
        rw [hm0, ← punctureMark_pt, frontVector_punctureMark]
        exact congrArg (fun m : MarkedPoint _ _ => (m.vec : EuclideanSpace ℝ (Fin 2))) (hmF hF' q)
      have h3 := ((D (τ (w 0))).comp_toSpanSingleton ((m q).vec : EuclideanSpace ℝ (Fin 2))).trans
        (congrArg (ContinuousLinearMap.toSpanSingleton ℝ) h2)
      exact (congrArg (fun D : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) => HasMFDerivWithinAt 𝓘(ℝ, ℝ) (𝓡 2)
        (fun r => F'.toDiffeomorph (τ (w r))) (Icc 0 1) 0 D) h3).mp h1
    have hwt : Tendsto w (𝓝[>] 0) (𝓝 (w 0)) :=
      (continuous_edgePoint _).continuousAt.mono_left nhdsWithin_le_nhds
    have hFc : Tendsto (fun r => F.toDiffeomorph (τ (w r))) (𝓝[>] 0)
        (𝓝 (rowChart (size d.marks) (place q : ℂ))) := by
      rw [← hFw hF]
      exact ((F.toDiffeomorph.continuous.comp τ.continuous).tendsto _).comp hwt
    have hy : Tendsto (fun r => F.toDiffeomorph (τ (w r))) (𝓝[>] 0)
        (𝓝[≠] (rowChart (size d.marks) (place q : ℂ))) := by
      refine tendsto_nhdsWithin_iff.2 ⟨hFc, ?_⟩
      filter_upwards [Ioo_mem_nhdsGT one_pos] with r hr h1
      have h2 := τ.injective (F.toDiffeomorph.injective (h1.trans (hFw hF).symm))
      exact hr.1.ne' (injOn_edgePoint _ (pair_mem_faces_tangent q).1 (Ioo_subset_Icc_self hr)
        (left_mem_Icc.2 zero_le_one) h2)
    refine hy.frequently (Eventually.frequently ?_)
    filter_upwards [Manifold.eventually_pos_track hψs BoundarylessManifold.isInteriorPoint
      (fun t => ((hψk t).symm _ (mem_range_self _)).1)
      (fun t _ => ((hψk t).symm _ (mem_range_self _)).2) hu hu0 hud (hFw hF') hd univ_mem,
      hwt.eventually (hKv q (w 0) (support_edgePoint_zero _)),
      hFc.eventually (hφ _ (mem_range_self _)), Ioo_mem_nhdsGT one_pos] with r hur hKr hφr hr
    have her : e (F.toDiffeomorph (τ (w r))) = w r :=
      (congrArg τ.symm (F.toDiffeomorph.symm_apply_apply _)).trans (τ.symm_apply_apply _)
    obtain ⟨b, b', γ, hγ, hγ'⟩ := hKr (support_edgePoint _ (pair_mem_faces_tangent q).1 hr)
    obtain ⟨Γ, hΓ0, hΓ1, hΓe, hΓ⟩ := MovesThrough.exists_contraction (K := L)
      (x := F.toDiffeomorph (τ (w r))) (MovesThrough.trans
        ⟨b, b', γ, fun s => (hγ s).trans (congrArg (fun x => K (s, x)) her.symm), hγ'⟩
        (movesThrough_of_slit fun s => by
          show κ.symm ((ψ s).symm (G (F.toDiffeomorph (τ (w r))))) ∈ slit _
          rw [hGF]
          exact hu' _ (hur s s.2).2 _))
      ((congrArg κ.symm hφr).trans (he₀ _).symm)
    have hr₀ := (congrArg κ (he₀ (F.toDiffeomorph (τ (w r))))).trans (κ.apply_symm_apply _)
    refine ⟨(κ : C(OnePoint ℂ, (ClosedOrientedManifold.sphere 2).carrier)).comp Γ,
      fun t => congrArg κ (hΓ0 t), fun t => (congrArg κ (hΓ1 t)).trans hr₀,
      fun s => ⟨(congrArg κ (hΓe s).1).trans hr₀, (congrArg κ (hΓe s).2).trans hr₀⟩, fun w h => ?_⟩
    obtain ⟨j, hj⟩ := (hplace _).1 h
    exact hΓ w j hj
  obtain ⟨Ψ, hΨ, hΨ0, hΨ1, hΨP⟩ := Surface.exists_isotopy_of_homotopy
    (ClosedOrientedManifold.sphere 2).orientation (finite_range _) hφ (F := fun z => κ (L z))
    (κ.continuous.comp L.continuous)
    (fun y => by rw [L.apply_zero, he₀, κ.apply_symm_apply])
    (fun y => by rw [L.apply_one]; exact κ.apply_symm_apply _)
    (fun t y hy h => hy (by
      obtain ⟨j, hj⟩ := (hplace _).1 h
      exact ⟨j, κ.symm_apply_eq.1 ((he₀ y).symm.trans ((hL t y j).1 hj)) |>.symm⟩)) htrack
  refine ⟨fun t => (Ψ t).trans (ψ t), hψ.comp (contMDiff_fst.prodMk hΨ),
    Diffeomorph.ext fun y => ?_, fun y => ?_, fun t =>
      Surface.KeepsDirections.trans (Surface.keepsDirections_of_eventuallyEq_id fun p hp =>
        (hΨP p hp).mono fun x hx => hx t) (hψk t)⟩
  · show ψ 0 (Ψ 0 y) = y
    rw [hΨ0, hψ0]
    rfl
  · exact (congrArg (ψ 1) (hΨ1 _)).trans (((ψ 1).apply_symm_apply _).trans (hGF y))

/-- A mapping cylinder of one standard position is one of every other. -/
theorem IsStandardPosition.isMappingCylinder (hτ : IsMarkedBy d τ) (hF : IsStandardPosition h τ F)
    (hF' : IsStandardPosition h τ F') {M : DecoratedCobordism d.surface (punctureSphere d)}
    (hM : M.IsMappingCylinder F.toDiffeomorph) : M.IsMappingCylinder F'.toDiffeomorph := by
  obtain ⟨Ψ, hΨ, hΨ0, hΨ1, hΨk⟩ := hF.exists_isotopy hτ hF'
  have h₁ : F.toDiffeomorph.trans (Ψ 1) = F'.toDiffeomorph := Diffeomorph.ext hΨ1
  rw [← h₁]
  refine MappingCylinder.trans_isotopy hM Ψ hΨ (fun x => by rw [hΨ0]; rfl) (fun t m hm => ?_)
    fun t m hm => ?_
  all_goals
    rw [marks_punctureSphere] at hm
    obtain ⟨q, rfl⟩ := hm
    obtain ⟨h₁, c, hc, h₂⟩ := hΨk t _ (mem_places.2 ⟨q, rfl⟩)
  · exact h₁
  · rw [frontVector_punctureMark] at h₂
    exact ⟨c, hc, h₂⟩

/-- **All standard positions have the same operator.** -/
theorem IsStandardPosition.operator_eq [LeftRigidCategory (regionProduct E d.regions).carrier]
    {D : k} (Z : RTTheory k (regionProduct E d.regions).twist D) (hτ : IsMarkedBy d τ)
    (hF : IsStandardPosition h τ F) (hF' : IsStandardPosition h τ F') :
    MappingCylinder.operator Z.isGraphTQFT.1 F = MappingCylinder.operator Z.isGraphTQFT.1 F' := by
  obtain ⟨M, -, hM⟩ := DecoratedCobordism.exists_isMappingCylinder F
  exact Iso.ext ((MappingCylinder.map_eq_operator _ hM).symm.trans
    (MappingCylinder.map_eq_operator _ (hF.isMappingCylinder hτ hF' hM)))

end DefectTQFT.RTDefect

end
