import Canon.CobordismSingularities.Structured.OfFramedShape
import Canon.Lemmas.Bordism.Higher.TangentSpace

/-!
# Framed shapes with the frames of each codimension moved by an isometry

In the structured shape of a framed one every bundle is trivial with fibre a Euclidean space.
Reading the fibre of each codimension through a linear isometry of it gives a shape of the same
kind, whose links and bordisms are those of the first shape read in the new frames.

## Main definitions

* `CobordismSingularities.moveFrame`: a vector of a trivial bundle moved by an isometry.
* `CobordismSingularities.framesReversed`: the coordinates of every frame in the reverse order.
* `CobordismSingularities.lastNegated`, `CobordismSingularities.lastFirst`: the last vector of
  the frames of the regular stratum negated, or put first.
* `CobordismSingularities.SingularityShape.relabelledShape`: the shape read in the moved frames.

## Main results

* `CobordismSingularities.SingularityShape.isStratified_relabelled`: bordisms stay bordisms.
* `CobordismSingularities.SingularityShape.isLinkFibre_relabelled`,
  `CobordismSingularities.SingularityShape.isLinkBundle_relabelled`: links stay links.
-/

open CategoryTheory Bundle HigherBord

open scoped ContDiff

namespace CobordismSingularities

variable {n k l m : ℕ}

/-- One linear isometry of the fibres of each rank: it takes what is read in the new frames to the
vector that is read. -/
abbrev FrameMoves (n : ℕ) : Type :=
  ∀ j : ℕ, EuclideanSpace ℝ (Fin (n - j)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n - j))

/-- A vector of a trivial bundle over labels moved by an isometry of the fibre. -/
noncomputable def moveFrame {r : ℕ} {L : Type}
    (e : EuclideanSpace ℝ (Fin r) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin r))
    (t : (StratumBundle.ofLabels r L).Total) : (StratumBundle.ofLabels r L).Total :=
  ⟨t.proj, e t.snd⟩

/-- Moving back and then forth changes nothing. -/
theorem moveFrame_moveFrame_symm {r : ℕ} {L : Type}
    (e : EuclideanSpace ℝ (Fin r) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin r))
    (t : (StratumBundle.ofLabels r L).Total) : moveFrame e (moveFrame e.symm t) = t :=
  TotalSpace.ext rfl (heq_of_eq (e.apply_symm_apply t.snd))

/-- Moving forth and then back changes nothing. -/
theorem moveFrame_symm_moveFrame {r : ℕ} {L : Type}
    (e : EuclideanSpace ℝ (Fin r) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin r))
    (t : (StratumBundle.ofLabels r L).Total) : moveFrame e.symm (moveFrame e t) = t :=
  TotalSpace.ext rfl (heq_of_eq (e.symm_apply_apply t.snd))

/-- Moving is continuous on the total space. -/
theorem continuous_moveFrame {r : ℕ} {L : Type}
    (e : EuclideanSpace ℝ (Fin r) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin r)) :
    Continuous (moveFrame (L := L) e) := by
  let h := Bundle.Trivial.homeomorphProd (WithDiscreteTopology L) (EuclideanSpace ℝ (Fin r))
  exact h.symm.continuous.comp ((continuous_fst.prodMk
    (e.continuous.comp continuous_snd)).comp h.continuous)

/-- The coordinates of the fibres of every rank in the reverse order. -/
noncomputable def framesReversed (n : ℕ) : FrameMoves n := fun _ =>
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ Fin.revPerm

/-- The last coordinate of the fibres of rank `n` with the opposite sign. -/
noncomputable def lastNegated (n : ℕ) : FrameMoves n := fun j =>
  if j = 0 then
    LinearIsometryEquiv.piLpCongrRight 2 fun p : Fin (n - j) =>
      if (p : ℕ) + 1 = n - j then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ
  else LinearIsometryEquiv.refl ℝ _

/-- The fibres of rank `n` read with their last coordinate first: `(a, b, …, c)` is what is read of
the vector `(b, …, c, a)`. -/
noncomputable def lastFirst (n : ℕ) : FrameMoves n := fun j =>
  if j = 0 then LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finRotate (n - j)).symm
  else LinearIsometryEquiv.refl ℝ _

/-- What is read of a vector: its last coordinate, then the others. -/
theorem lastFirst_symm_apply (m : ℕ) (v : EuclideanSpace ℝ (Fin (m + 1))) :
    (lastFirst (m + 1) 0).symm v =
      (WithLp.toLp 2 (Fin.cons (v (Fin.last m)) fun i => v i.castSucc) :
        EuclideanSpace ℝ (Fin (m + 1))) := by
  refine (lastFirst (m + 1) 0).symm_apply_eq.2 ?_
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [lastFirst]

namespace SingularityShape

variable (X : SingularityShape n k) (ψ : FrameMoves n)

/-- The structured shape of a framed one read in moved frames: the value at a vector, moved by `ψ`,
is the value at the moved vector. -/
noncomputable def relabelledShape : StructuredShape n k :=
  ⟨X.toStructured.bundle,
    fun i j => {q | ((q.1.1, (q.1.2.1, moveFrame (ψ i.succ) q.1.2.2)),
        moveFrame (ψ (j.castLE (Nat.succ_le_succ i.isLt.le) : Fin (k + 1))) q.2) ∈
      X.toStructured.link i j},
    X.toStructured.linkWall⟩

/-- A triple of a stratum with its value moved. -/
noncomputable def moveGraph (j : Fin (k + 1)) (z : X.toStructured.Graph j l) :
    X.toStructured.Graph j l :=
  (z.1, moveFrame (ψ j) z.2)

/-- A stratum stays one when it is read in moved frames. -/
theorem isBundleStratum_relabelled {c : ℕ} {K : Fin n → ℕ} {I : ∀ d : Fin n, IntSimplex (K d) l}
    (j : Fin (k + 1)) {G : Fin m → Set (X.toStructured.Graph j l)}
    (h : IsBundleStratum c I G) :
    IsBundleStratum c I fun β => X.moveGraph ψ j ⁻¹' G β := by
  obtain ⟨r, σ, hdisj, hσ⟩ := h
  refine ⟨r, σ, hdisj, fun β => ⟨(hσ β).1, (hσ β).2.1, ?_⟩⟩
  obtain ⟨-, -, F, hF, hlin, hG⟩ := hσ β
  refine ⟨fun q => moveFrame (ψ j).symm (F q), (continuous_moveFrame _).comp hF,
    fun x hx hpos => ?_, ?_⟩
  · obtain ⟨a, e, he⟩ := hlin x hx hpos
    exact ⟨a, e.trans (ψ j).symm.toLinearEquiv, fun q hq =>
      congrArg (moveFrame (ψ j).symm) (he q hq)⟩
  · show X.moveGraph ψ j ⁻¹' G β = _
    rw [hG]
    ext z
    constructor
    · rintro ⟨q, hq⟩
      refine ⟨q, Prod.ext (congrArg Prod.fst hq :) ?_⟩
      exact (congrArg (moveFrame (ψ j).symm) (congrArg Prod.snd hq :)).trans
        (moveFrame_symm_moveFrame (ψ j) z.2)
    · rintro ⟨q, rfl⟩
      exact ⟨q, Prod.ext rfl (moveFrame_moveFrame_symm (ψ j) _).symm⟩

/-- A radial product over moved strata is the moved product. -/
theorem mem_coneGraph_relabelled (i : Fin k) (j : Fin ((i : ℕ) + 1))
    {G : Set (X.toStructured.Graph i.succ l)} {W : Set (WallGraph n l)}
    (z : X.toStructured.Graph (j.castLE (Nat.succ_le_succ i.isLt.le)) l) :
    X.moveGraph ψ _ z ∈ X.toStructured.coneGraph i j G W ↔
      z ∈ (X.relabelledShape ψ).coneGraph i j (X.moveGraph ψ i.succ ⁻¹' G) W := by
  constructor
  · rintro ⟨zS, hS, zE, hE, p, hp, a, b, ha, hv, h1, h2, h3⟩
    refine ⟨(zS.1, moveFrame (ψ i.succ).symm zS.2), ?_,
      ((zE.1.1, (b, moveFrame (ψ i.succ).symm zS.2)),
        moveFrame (ψ (j.castLE (Nat.succ_le_succ i.isLt.le) : Fin (k + 1))).symm zE.2), ?_,
      p, hp, a, b, ha, rfl, h1, h2, ?_⟩
    · show X.moveGraph ψ i.succ (zS.1, moveFrame (ψ i.succ).symm zS.2) ∈ G
      exact Set.mem_of_eq_of_mem (y := zS)
        (Prod.ext rfl (moveFrame_moveFrame_symm (ψ i.succ) zS.2)) hS
    · show ((zE.1.1, (b, moveFrame (ψ i.succ) (moveFrame (ψ i.succ).symm zS.2))),
        moveFrame _ (moveFrame _ zE.2)) ∈ X.toStructured.link i j
      exact Set.mem_of_eq_of_mem (y := zE) (Prod.ext (Prod.ext rfl (hv.trans
        (congrArg (Prod.mk b) (moveFrame_moveFrame_symm (ψ i.succ) zS.2).symm)).symm)
        (moveFrame_moveFrame_symm _ zE.2)) hE
    · exact (moveFrame_symm_moveFrame (ψ (j.castLE (Nat.succ_le_succ i.isLt.le) : Fin (k + 1)))
        z.2).symm.trans (congrArg (moveFrame _) h3)
  · rintro ⟨zS, hS, zE, hE, p, hp, a, b, ha, hv, h1, h2, h3⟩
    exact ⟨X.moveGraph ψ _ zS, hS, _, hE, p, hp, a, b, ha,
      congrArg (fun q : ℝ × _ => (q.1, moveFrame (ψ i.succ) q.2)) hv, h1, h2,
      congrArg (moveFrame _) h3⟩

/-- Collars of moved strata. -/
theorem isCollared_relabelled {i : Fin k} {j : Fin ((i : ℕ) + 1)}
    {ε : (Fin n → ℝ) × ExtSimplex l → ℝ} {G : Set (X.toStructured.Graph i.succ l)}
    {Gj : Set (X.toStructured.Graph (j.castLE (Nat.succ_le_succ i.isLt.le)) l)}
    {W : Set (WallGraph n l)} (h : X.toStructured.IsCollared i j ε G Gj W) :
    (X.relabelledShape ψ).IsCollared i j ε (X.moveGraph ψ i.succ ⁻¹' G) (X.moveGraph ψ _ ⁻¹' Gj)
      W :=
  fun z hz => (h (X.moveGraph ψ _ z) hz).trans (X.mem_coneGraph_relabelled ψ i j z)

/-- Corners of moved strata. -/
theorem isNested_relabelled {i : Fin k} {i' : Fin (i : ℕ)} {j : Fin ((i' : ℕ) + 1)}
    {ε : (Fin n → ℝ) × ExtSimplex l → ℝ} {G : Set (X.toStructured.Graph i.succ l)}
    {Wij Wii' Wi'j : Set (WallGraph n l)}
    (h : X.toStructured.IsNested i i' j ε G Wij Wii' Wi'j) :
    (X.relabelledShape ψ).IsNested i i' j ε (X.moveGraph ψ i.succ ⁻¹' G) Wij Wii' Wi'j :=
  fun zS hS _ heS y e' p p' a a' b b' ha ha1 ha' ha'1 hv hy hp hp' =>
    h (X.moveGraph ψ _ zS) hS _ heS y e' p p' a a' b b' ha ha1 ha' ha'1
      (congrArg (fun q : ℝ × _ => (q.1, moveFrame (ψ i.succ) q.2)) hv) hy hp hp'

/-- The sources of the identifications of walls do not see the frames. -/
theorem wallDomain_relabelled (i : Fin k) (j : Fin ((i : ℕ) + 1))
    (G : Set (X.toStructured.Graph i.succ l)) :
    (X.relabelledShape ψ).wallDomain i j (X.moveGraph ψ i.succ ⁻¹' G) =
      X.toStructured.wallDomain i j G := by
  ext q
  constructor
  · rintro ⟨zS, hS, zE, hE, hx, rfl⟩
    exact ⟨X.moveGraph ψ _ zS, hS, _, hE, hx, rfl⟩
  · rintro ⟨zS, hS, zE, hE, hx, rfl⟩
    refine ⟨(zS.1, moveFrame (ψ i.succ).symm zS.2), ?_,
      ((zE.1.1, (zE.1.2.1, moveFrame (ψ i.succ).symm zE.1.2.2)),
        moveFrame (ψ (j.castLE (Nat.succ_le_succ i.isLt.le) : Fin (k + 1))).symm zE.2), ?_,
      hx, rfl⟩
    · show X.moveGraph ψ i.succ (zS.1, moveFrame (ψ i.succ).symm zS.2) ∈ G
      exact Set.mem_of_eq_of_mem (y := zS)
        (Prod.ext rfl (moveFrame_moveFrame_symm (ψ i.succ) zS.2)) hS
    · show ((zE.1.1, (zE.1.2.1, moveFrame _ (moveFrame _ zE.1.2.2))),
        moveFrame _ (moveFrame _ zE.2)) ∈ X.toStructured.link i j
      exact Set.mem_of_eq_of_mem (y := zE) (Prod.ext (Prod.ext rfl (Prod.ext rfl
        (moveFrame_moveFrame_symm _ zE.1.2.2))) (moveFrame_moveFrame_symm _ zE.2)) hE

/-- The bordisms of the shape with moved frames: the values moved. -/
theorem isStratified_relabelled {K : Fin n → ℕ} {I : ∀ d : Fin n, IntSimplex (K d) l}
    {G : ∀ j : Fin (k + 1), Fin m → Set (X.toStructured.Graph j l)}
    {W : ∀ (i : Fin k) (_ : Fin ((i : ℕ) + 1)), Fin m → Set (WallGraph n l)}
    (h : X.toStructured.IsStratified I G W) :
    (X.relabelledShape ψ).IsStratified I (fun j β => X.moveGraph ψ j ⁻¹' G j β) W := by
  refine ⟨fun j => X.isBundleStratum_relabelled ψ j (h.1 j),
    fun j β z hz => h.2.1 j β (X.moveGraph ψ j z) hz,
    fun i j β => ?_, fun i j β => ?_, fun i i' j β => ?_⟩
  · rw [X.wallDomain_relabelled]
    exact h.2.2.1 i j β
  · obtain ⟨ε, hc, hpos, hcol⟩ := h.2.2.2.1 i j β
    exact ⟨ε, hc, hpos, X.isCollared_relabelled ψ hcol⟩
  · obtain ⟨ε, hc, hpos, hn⟩ := h.2.2.2.2 i i' j β
    exact ⟨ε, hc, hpos, X.isNested_relabelled ψ hn⟩

/-- The moved frame at the same label. -/
noncomputable def movedTopFrame (i : Fin k)
    (α : OrthonormalFrameB (n - ((i : ℕ) + 1)) (X.toStructured.bundle i.succ).Fiber) :
    OrthonormalFrameB (n - ((i : ℕ) + 1)) (X.toStructured.bundle i.succ).Fiber :=
  ⟨α.proj, α.basis.map (ψ ((i : ℕ) + 1))⟩

/-- A link of the moved shape read through a frame is the moved link read through the moved
frame. -/
theorem frameCylinder_relabelled (i : Fin k)
    (α : OrthonormalFrameB (n - ((i : ℕ) + 1)) (X.toStructured.bundle i.succ).Fiber)
    (j : Fin ((i : ℕ) + 1)) :
    (X.relabelledShape ψ).frameCylinder i α j =
      (X.truncate i i.isLt.le).moveGraph ψ j ⁻¹'
        X.toStructured.frameCylinder i (X.movedTopFrame ψ i α) j := by
  ext z
  refine and_congr_right' (and_congr_right' (exists_congr fun b => exists_congr fun v =>
    and_congr_right' ?_))
  exact Iff.rfl

/-- The links of the moved shape, read through every frame, are closed bordisms of it. -/
theorem isLinkFibre_relabelled (i : Fin k)
    (α : OrthonormalFrameB (n - ((i : ℕ) + 1)) (X.toStructured.bundle i.succ).Fiber)
    (h : X.toStructured.IsLinkFibre i (X.movedTopFrame ψ i α)) :
    (X.relabelledShape ψ).IsLinkFibre i α := by
  have h' := (X.truncate i i.isLt.le).isStratified_relabelled ψ h
  show StructuredShape.IsStratified _ _ (fun j _ => (X.relabelledShape ψ).frameCylinder i α j) _
  simp only [frameCylinder_relabelled]
  exact h'

/-- The links of the moved shape form bundles. -/
theorem isLinkBundle_relabelled (i : Fin k) (h : X.toStructured.IsLinkBundle i) :
    (X.relabelledShape ψ).IsLinkBundle i := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨fun j => ?_, h2, h3, fun x₀ => ?_⟩
  · obtain ⟨F, hF, hL⟩ := h1 j
    let eS := ψ ((i.succ : Fin (k + 1)) : ℕ)
    let eJ := ψ ((j.castLE (Nat.succ_le_succ i.isLt.le) : Fin (k + 1)) : ℕ)
    let R : PointVector × (ℝ × (X.toStructured.bundle i.succ).Total) →
        PointVector × (ℝ × (X.toStructured.bundle i.succ).Total) := fun q =>
      (q.1, (q.2.1, moveFrame eS q.2.2))
    have hR : Continuous R := continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
      ((continuous_moveFrame eS).comp (continuous_snd.comp continuous_snd)))
    let S : Set (PointVector × (ℝ × (X.toStructured.bundle i.succ).Total)) :=
      Prod.fst '' (X.relabelledShape ψ).link i j
    have hm : ∀ q : ↥S, R q.1 ∈ Prod.fst '' X.toStructured.link i j :=
      fun ⟨_, z, hz, rfl⟩ => ⟨_, hz, rfl⟩
    refine ⟨fun q : ↥S => moveFrame eJ.symm (F ⟨R q.1, hm q⟩), (continuous_moveFrame _).comp
      (hF.comp (Continuous.subtype_mk (hR.comp continuous_subtype_val) hm)), ?_⟩
    ext z
    constructor
    · intro hz
      obtain ⟨c, hc⟩ := hL.subset (show (R z.1, moveFrame eJ z.2) ∈ X.toStructured.link i j from hz)
      refine ⟨⟨z.1, z, hz, rfl⟩, Prod.ext rfl ?_⟩
      refine Eq.trans ?_ (moveFrame_symm_moveFrame eJ z.2)
      exact congrArg (moveFrame eJ.symm)
        ((congrArg F (Subtype.ext (congrArg Prod.fst hc :).symm)).trans (congrArg Prod.snd hc :))
    · rintro ⟨q, rfl⟩
      let q' : ↥S := q
      show (R q'.1, moveFrame eJ (moveFrame eJ.symm (F ⟨R q'.1, hm q'⟩))) ∈ X.toStructured.link i j
      exact Set.mem_of_eq_of_mem (congrArg (Prod.mk (R q'.1))
        (moveFrame_moveFrame_symm eJ (F ⟨R q'.1, hm q'⟩))) (hL.symm.subset ⟨⟨R q'.1, hm q'⟩, rfl⟩)
  · obtain ⟨U, r, ε, hU, hx, hε, htr, hfr⟩ := h4 x₀
    refine ⟨U, r, ε, hU, hx, hε, fun j => ?_, fun α hα => ?_⟩
    · have e : X.toStructured.linkVectors i j = (X.relabelledShape ψ).linkVectors i j := by
        ext w
        constructor
        · rintro ⟨z, hz, rfl⟩
          refine ⟨((z.1.1, (z.1.2.1, moveFrame (ψ i.succ).symm z.1.2.2)),
            moveFrame (ψ (j.castLE (Nat.succ_le_succ i.isLt.le) : Fin (k + 1))).symm z.2), ?_,
            rfl⟩
          show ((z.1.1, (z.1.2.1, moveFrame _ (moveFrame _ z.1.2.2))),
            moveFrame _ (moveFrame _ z.2)) ∈ X.toStructured.link i j
          exact Set.mem_of_eq_of_mem (y := z) (Prod.ext (Prod.ext rfl (Prod.ext rfl
            (moveFrame_moveFrame_symm _ z.1.2.2))) (moveFrame_moveFrame_symm _ z.2)) hz
        · rintro ⟨z, hz, rfl⟩
          exact ⟨_, hz, rfl⟩
      have htr' := htr j
      unfold StructuredShape.IsTrivialOver at htr' ⊢
      rw [e] at htr'
      exact htr'
    · obtain ⟨hcol, hn⟩ := hfr (X.movedTopFrame ψ i α) hα
      refine ⟨fun i' j => ?_, fun i' i'' j => ?_⟩
      · have e₁ := X.frameCylinder_relabelled ψ i α i'.succ
        have e₂ := X.frameCylinder_relabelled ψ i α (j.castLE (Nat.succ_le_succ i'.isLt.le))
        refine e₁ ▸ e₂ ▸ ?_
        exact (X.truncate i i.isLt.le).isCollared_relabelled ψ (hcol i' j)
      · refine (X.frameCylinder_relabelled ψ i α i'.succ) ▸ ?_
        exact (X.truncate i i.isLt.le).isNested_relabelled ψ (hn i' i'' j)

end SingularityShape

end CobordismSingularities
