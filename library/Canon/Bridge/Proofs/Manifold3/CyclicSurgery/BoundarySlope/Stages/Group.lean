/-
The fundamental group of a stage.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Setting
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Stages.SolidParam
import Canon.Lemmas.FundamentalGroup.FilledSectors
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FillingGroup

/-!
# The fundamental group of a stage

A stage is the first piece with the solid sectors over some arcs filled in, so its group is a
quotient of the group of the first piece and a homomorphism extends to it when it kills the
circles at the rims of the sectors.  For a split manifold in its standard position the kernel is
the normal closure of the circles at the lower ends of the filled arcs.

## Main results

* `CyclicSurgery.TubedPosition.SolidParam.exists_monoidHom_stage`, `surjective_map_stage`
* `CyclicSurgery.Split.ker_map_stage`, `circleKernel_le_ker_map_stage`
-/

open Set Metric Topology Real
open scoped NNReal
open Path.Homotopic.Quotient renaming mk → qmk

noncomputable section

namespace CyclicSurgery

/-- There are angles outside those of the first piece. -/
theorem negAngles_ne_univ {n : ℕ} (hn : 0 < n) : negAngles n ≠ univ := by
  intro h
  have h' : ((Circle.exp (π / 2 / n) : ℂ) ^ n).im ≤ 0 := h.superset (mem_univ _)
  rw [TubedPosition.im_exp_pow, show (n : ℝ) * (π / 2 / n) = π / 2 by field_simp,
    sin_pi_div_two] at h'
  linarith

namespace TubedPosition.SolidParam

variable {W : Type*} [TopologicalSpace W] {P : TubedPosition W} (E : P.SolidParam) {A : Set Circle}

/-- The solid sectors of a stage. -/
private def sectors (A : Set Circle) : ↥(closedBall (0 : ℂ) 1 ×ˢ A) → E.stage A :=
  fun p => ⟨E.hat p, .inr (mem_image_of_mem _ p.2)⟩

private theorem isClosedEmbedding_sectors [T2Space W] (hA : IsArcs P.num A) :
    IsClosedEmbedding (E.sectors A) := by
  have : CompactSpace ↥(closedBall (0 : ℂ) 1 ×ˢ A) := isCompact_iff_compactSpace.1
    ((isCompact_closedBall _ _).prod hA.isClosed.isCompact)
  exact ((E.isOpenEmbedding_hat.continuous.comp continuous_subtype_val).subtype_mk
    _).isClosedEmbedding fun p q h =>
      Subtype.ext (E.isOpenEmbedding_hat.injective (congrArg Subtype.val h))

private theorem image_interior (hA : IsArcs P.num A) :
    E.sectors A '' {p | ‖p.1.1‖ < 1} = Subtype.val ⁻¹' (E.hat '' (ball 0 1 ×ˢ univ)) := by
  ext y
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p.1, ⟨mem_ball_zero_iff.2 hp, mem_univ _⟩, rfl⟩
  · rintro ⟨x, ⟨hx, -⟩, hy⟩
    rw [mem_ball_zero_iff] at hx
    have h : E.hat x ∈ E.stage A := by rw [hy]; exact y.2
    exact ⟨⟨x, mem_closedBall_zero_iff.2 hx.le,
      ((E.hat_mem_stage x hA.subset).1 h).2.resolve_left hx.not_ge⟩, hx, Subtype.ext hy⟩

private theorem isOpen_interior_sectors (hA : IsArcs P.num A) :
    IsOpen (E.sectors A '' {p | ‖p.1.1‖ < 1}) := by
  rw [E.image_interior hA]
  exact (E.isOpenEmbedding_hat.isOpenMap _ (isOpen_ball.prod isOpen_univ)).preimage
    continuous_subtype_val

private theorem outside_sectors (hA : IsArcs P.num A) :
    FundamentalGroup.Sector.outside (E.sectors A) = Subtype.val ⁻¹' P.pieceOne := by
  rw [FundamentalGroup.Sector.outside, E.image_interior hA]
  ext y
  refine ⟨fun h => y.2.elim id ?_, ?_⟩
  · rintro ⟨x, ⟨hx, hθ⟩, hy⟩
    rw [mem_preimage, ← hy, E.hat_mem_pieceOne]
    exact ⟨not_lt.1 fun hlt => h ⟨x, ⟨mem_ball_zero_iff.2 hlt, mem_univ _⟩, hy⟩, hA.subset hθ⟩
  · rintro h ⟨x, ⟨hx, -⟩, hy⟩
    rw [mem_preimage, ← hy, E.hat_mem_pieceOne] at h
    exact (mem_ball_zero_iff.1 hx).not_ge h.1

variable {Y : Type*} [TopologicalSpace Y] [PathConnectedSpace Y] {j : C(Y, E.stage A)}

/-- The homeomorphism of a copy of the first piece with the stage without the open sectors. -/
private def outsideEquiv (hA : IsArcs P.num A) (hj : IsEmbedding j)
    (hr : range j = Subtype.val ⁻¹' P.pieceOne) :
    Y ≃ₜ FundamentalGroup.Sector.outside (E.sectors A) :=
  hj.toHomeomorph.trans (Homeomorph.setCongr (hr.trans (E.outside_sectors hA).symm))

/-- **Van Kampen for a stage.** A homomorphism of the group of the first piece that kills the
circles at the rims of the filled sectors extends to the group of the stage. -/
theorem exists_monoidHom_stage [T2Space W] (hA : IsArcs P.num A) (hj : IsEmbedding j)
    (hr : range j = Subtype.val ⁻¹' P.pieceOne) (y : Y) {G : Type*} [Group G]
    (f : FundamentalGroup Y y →* G)
    (hf : ∀ θ ∈ A, ∀ g : C(Circle, Y), (∀ u : Circle, (j (g u) : W) = E.hat ((u : ℂ), θ)) →
      Canon.KillsLoopsThrough f g) :
    ∃ φ : FundamentalGroup (E.stage A) (j y) →* G, φ.comp (FundamentalGroup.map j y) = f := by
  let e := E.outsideEquiv hA hj hr
  let e' : C(FundamentalGroup.Sector.outside (E.sectors A), Y) := ⟨e.symm, e.symm.continuous⟩
  have he : e' (e y) = y := e.symm_apply_apply y
  have : PathConnectedSpace (FundamentalGroup.Sector.outside (E.sectors A)) :=
    e.surjective.pathConnectedSpace e.continuous
  have hne : A ≠ univ := fun h =>
    negAngles_ne_univ P.num_pos (univ_subset_iff.1 (h ▸ hA.subset))
  obtain ⟨φ, hφ⟩ := FundamentalGroup.Sector.exists_monoidHom (E.isClosedEmbedding_sectors hA)
    (E.isOpen_interior_sectors hA) (e y) hne
    (f.comp (FundamentalGroup.mapOfEq e' he)) fun θ hθ u c l => by
      rw [MonoidHom.comp_apply, Canon.mapOfEq_conj]
      refine hf θ hθ (e'.comp (FundamentalGroup.Sector.rim (E.isClosedEmbedding_sectors hA) hθ))
        (fun v => ?_) u _ l
      exact congrArg (fun z : FundamentalGroup.Sector.outside (E.sectors A) =>
        ((z : E.stage A) : W))
        (e.apply_symm_apply _)
  refine ⟨φ, MonoidHom.ext fun c => ?_⟩
  induction c using Path.Homotopic.Quotient.ind with | _ l =>
  have h := DFunLike.congr_fun hφ (FundamentalGroup.fromPath (qmk (l.map e.continuous)))
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, FundamentalGroup.mapOfEq_apply] at h
  refine Eq.trans ?_ (h.trans (congrArg (fun q => f (FundamentalGroup.fromPath q))
    (congrArg qmk (Path.ext (funext fun t => e.symm_apply_apply (l t))))))
  rfl

/-- The first piece gives all of the group of a stage. -/
theorem surjective_map_stage [T2Space W] (hA : IsArcs P.num A) (hj : IsEmbedding j)
    (hr : range j = Subtype.val ⁻¹' P.pieceOne) (y : Y) :
    Function.Surjective (FundamentalGroup.map j y) := by
  let e := E.outsideEquiv hA hj hr
  let e₁ : C(Y, FundamentalGroup.Sector.outside (E.sectors A)) := ⟨e, e.continuous⟩
  have : PathConnectedSpace (FundamentalGroup.Sector.outside (E.sectors A)) :=
    e.surjective.pathConnectedSpace e.continuous
  intro g
  obtain ⟨c, hc⟩ := FundamentalGroup.Sector.surjective_map (E.isClosedEmbedding_sectors hA)
    (E.isOpen_interior_sectors hA) (e₁ y) g
  induction c using Path.Homotopic.Quotient.ind with | _ l =>
  let l' : Path y y := (l.map e.symm.continuous).cast (e.symm_apply_apply y).symm
    (e.symm_apply_apply y).symm
  refine ⟨FundamentalGroup.fromPath (qmk l'), Eq.trans ?_ hc⟩
  exact congrArg qmk (Path.ext (funext fun t =>
    congrArg Subtype.val (e.apply_symm_apply (l t))))

end TubedPosition.SolidParam

namespace Split

variable {M W : Type*} [TopologicalSpace M] [TopologicalSpace W] [T2Space W] {S : Split M}
  {P : TubedPosition W} (E : P.SolidParam) {A : Set Circle} {j : M → W}

omit [T2Space W] in
/-- The circles at filled angles die in a stage. -/
theorem circleKernel_le_ker_map_stage (hpos : ∀ q (r : ℝ≥0), P.chart (q, r) = j (S.collar (q, r)))
    {L : Set ℕ} (hlow : ∀ l ∈ L, Circle.exp (π * l / S.num) ∈ A)
    {k : C(S.pieceOne, E.stage A)} (hk : ∀ z, (k z : W) = j z) (x : S.pieceOne) :
    S.circleKernel x L ≤ (FundamentalGroup.map k x).ker := by
  have hrim : ∀ (u θ : Circle), E.hat ((u : ℂ), θ) = j (S.torus (u, θ)) := fun u θ => by
    refine Eq.trans ?_ (hpos (u, θ) 0)
    rw [show ((u : ℂ), θ) = radial ((u, θ), 0) by simp [radial, radius], E.hat_radial]
    rfl
  refine S.circleKernel_le_ker _ fun l hl g hg u c m => ?_
  have hθ := hlow l hl
  have hnull : (k.comp g).Nullhomotopic := by
    refine ⟨⟨E.hat (0, Circle.exp (π * l / S.num)),
      .inr (mem_image_of_mem _ ⟨mem_closedBall_self zero_le_one, hθ⟩)⟩, ⟨?_⟩⟩
    exact
      { toFun := fun q => ⟨E.hat ((1 - (q.1 : ℝ)) • (q.2 : ℂ), Circle.exp (π * l / S.num)),
          .inr (mem_image_of_mem _ ⟨mem_closedBall_zero_iff.2 (by
            rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_eq_abs, abs_le]
            constructor <;> linarith [q.1.2.1, q.1.2.2]), hθ⟩)⟩
        continuous_toFun := (E.isOpenEmbedding_hat.continuous.comp (by fun_prop)).subtype_mk _
        map_zero_left := fun v => Subtype.ext (by
          show _ = (k (g v) : W)
          rw [hk, hg]
          simpa [Split.circle] using hrim v _)
        map_one_left := fun v => Subtype.ext (by simp) }
  have h := Canon.killsLoopsThrough_of_nullhomotopic
    (MonoidHom.id (FundamentalGroup (E.stage A) (k x))) hnull u (c.map k.continuous) m
  refine Eq.trans ?_ h
  refine congrArg qmk ?_
  beta_reduce
  rw [Path.map_trans, Path.map_trans, ← Path.map_symm]
  rfl

/-- **The group of a stage of a split.** The first piece of the split gives all of the group of
the stage, and what it loses is the circle kernel of the numbers of the filled arcs. -/
theorem ker_map_stage (hA : IsArcs P.num A) (hj : IsEmbedding j)
    (hone : P.pieceOne = j '' S.pieceOne)
    (hpos : ∀ q (r : ℝ≥0), P.chart (q, r) = j (S.collar (q, r)))
    [PathConnectedSpace S.pieceOne] {L : Set ℕ} (hodd : ∀ l ∈ L, Odd l)
    (hlow : ∀ l ∈ L, Circle.exp (π * l / S.num) ∈ A)
    (harc : ∀ θ ∈ A, ∃ l ∈ L, ∃ t ∈ Icc (l : ℝ) (l + 1), θ = Circle.exp (π * t / S.num))
    {k : C(S.pieceOne, E.stage A)} (hk : ∀ z, (k z : W) = j z) (x : S.pieceOne) :
    Function.Surjective (FundamentalGroup.map k x) ∧
      (FundamentalGroup.map k x).ker = S.circleKernel x L := by
  have hkemb : IsEmbedding k := by
    refine .of_comp k.continuous continuous_subtype_val ?_
    rw [show Subtype.val ∘ k = j ∘ Subtype.val from funext hk]
    exact hj.comp .subtypeVal
  have hr : range k = Subtype.val ⁻¹' P.pieceOne := by
    ext z
    rw [mem_preimage, hone]
    constructor
    · rintro ⟨m, rfl⟩
      exact ⟨m, m.2, (hk m).symm⟩
    · rintro ⟨m, hm, e⟩
      exact ⟨⟨m, hm⟩, Subtype.ext ((hk _).trans e)⟩
  have hrim : ∀ (u θ : Circle), E.hat ((u : ℂ), θ) = j (S.torus (u, θ)) := fun u θ => by
    refine Eq.trans ?_ (hpos (u, θ) 0)
    rw [show ((u : ℂ), θ) = radial ((u, θ), 0) by simp [radial, radius], E.hat_radial]
    rfl
  refine ⟨E.surjective_map_stage hA hkemb hr x, le_antisymm ?_ ?_⟩
  · obtain ⟨φ, hφ⟩ := E.exists_monoidHom_stage hA hkemb hr x
      (QuotientGroup.mk' (S.circleKernel x L)) fun θ hθ g hg => by
        obtain ⟨l, hl, t, ht, rfl⟩ := harc θ hθ
        have hg' : ∀ u, (g u : M) = S.torus (u, Circle.exp (π * t / S.num)) := fun u =>
          hj.injective ((hk _).symm.trans ((hg u).trans (hrim u _)))
        let g₀ : C(Circle, S.pieceOne) := ⟨fun u => ⟨S.circle l u,
          (S.circle_mem_surface l u).1⟩, (S.circle l).continuous.subtype_mk _⟩
        refine Canon.KillsLoopsThrough.of_homotopic (F' := g₀) (fun u c m => ?_) ⟨?_⟩
        · exact (QuotientGroup.eq_one_iff _).2
            (Subgroup.subset_normalClosure ⟨l, hl, g₀, fun _ => rfl, u, c, m, rfl⟩)
        exact
          { toFun := fun q => ⟨S.torus (q.2,
                Circle.exp (π * ((1 - (q.1 : ℝ)) * t + q.1 * l) / S.num)),
              S.annulus_subset_pieceOne (hodd l hl)
                ⟨(q.2, (1 - (q.1 : ℝ)) * t + q.1 * l), ⟨mem_univ _,
                  (convex_Icc (l : ℝ) (l + 1)) ht (left_mem_Icc.2 (by linarith))
                    (by linarith [q.1.2.2]) q.1.2.1 (by ring)⟩, rfl⟩⟩
            continuous_toFun := (S.torus.continuous.comp (by fun_prop)).subtype_mk _
            map_zero_left := fun u => Subtype.ext (by simp [hg'])
            map_one_left := fun u => Subtype.ext (by simp [g₀, Split.circle]) }
    intro c hc
    rw [← QuotientGroup.ker_mk' (S.circleKernel x L), MonoidHom.mem_ker, ← hφ,
      MonoidHom.comp_apply, MonoidHom.mem_ker.1 hc, map_one]
  · exact S.circleKernel_le_ker_map_stage E hpos hlow hk x

end Split

end CyclicSurgery

end
