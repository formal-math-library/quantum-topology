import Canon.CobordismSingularities.Structured.Proofs.Collar.SmoothingWalls
import Canon.CobordismSingularities.Structured.Proofs.Extend.WallFacts.Translate
import Canon.CobordismSingularities.Structured.Proofs.Smoothing.FibreWidth
import Canon.CobordismSingularities.Structured.Proofs.Smoothing.MovedCylinder
import Canon.CobordismSingularities.Structured.Proofs.Smoothing.SmoothFamilies
import Mathlib.Topology.TietzeExtension

/-!
# The moved walls

The identifications of the walls inside the fibres, moved: the wall of a moved vector of a deeper
stratum and a vector of the link at its label is the moved vector of the wall of their sources.
They are identifications of the walls of the moved fibres.

## Main results

* `CobordismSingularities.StrataSmoothing.mem_linkWall_iff`: walls inside a fibre at a slice.
* `CobordismSingularities.StrataSmoothing.IsSmoothMove.isWallMap_smoothedWalls`
-/

open Set Filter Bundle HigherBord Canon.Bordism
open scoped ContDiff Topology

namespace CobordismSingularities.StrataSmoothing

variable {n k l : ℕ} {X : StructuredSingularityDatum n (k + 1)}

open Extend (wallFun wallSource wallImage mem_walls_iff mem_wallSource_iff
  wallFun_fst_eq injOn_wallImage wallImage_image)
open Collar (fibreTuple linkVectors_of_mem_frameCylinder isRegularLink_below)

section LinkWall

variable {i : Fin k} {j : Fin ((i : ℕ) + 1)} {α : X.TopFrame} {eS e' e : PointVector}

/-- A point and vector of a fibre at the slice, with one of a link. -/
noncomputable def slicePair (n k : ℕ) (eS e' : PointVector) : FamilyVector n 0 × PointVector :=
  (((eS.1, (Collar.sliceTime n k, ExtSimplex.vertex 0)), (eS.2, 0)), e')

/-- The walls inside the fibre at the base point of a frame are those of its slice. -/
theorem mem_linkWall_iff :
    (((α.proj, eS), e'), e) ∈ X.linkWall (Fin.last k) i j ↔
      slicePair n k eS e' ∈ wallSource (fibreTuple α) i j 0 ∧
        wallFun (fibreTuple α) i j 0 (slicePair n k eS e') = e := by
  rw [← mem_walls_iff]
  exact ⟨fun h ↦ ⟨Collar.sliceTime_mem_box _ _, fun d hd ↦ ⟨if_neg hd.ne, rfl⟩, h⟩,
    fun h ↦ h.2.2⟩

/-- A wall inside a fibre is given by a vector of the deeper stratum and is a vector of the
stratum. -/
theorem linkWall_mem (h : (((α.proj, eS), e'), e) ∈ X.linkWall (Fin.last k) i j) :
    (α.proj, eS) ∈ X.toStructuredShape.linkVectors (Fin.last k) i.succ ∧
      (α.proj, e) ∈ X.toStructuredShape.linkVectors (Fin.last k)
        (j.castLE (Nat.succ_le_succ i.isLt.le)) := by
  obtain ⟨hq, rfl⟩ := mem_linkWall_iff.1 h
  obtain ⟨zS, hS, hz, -⟩ := mem_wallSource_iff.1 hq
  obtain ⟨⟨z, hz', hze⟩, -⟩ := (wallImage_image (isRegularLink_below i j)).subset ⟨_, hq, rfl⟩
  have hL := linkVectors_of_mem_frameCylinder hS
  rw [hz] at hL
  have hL' := linkVectors_of_mem_frameCylinder hz'
  rw [hze] at hL'
  exact ⟨hL, hL'⟩

/-- The vector of a wall inside a fibre determines the vector of the link. -/
theorem linkWall_injective {e₂ : PointVector}
    (h : (((α.proj, eS), e'), e) ∈ X.linkWall (Fin.last k) i j)
    (h₂ : (((α.proj, eS), e₂), e) ∈ X.linkWall (Fin.last k) i j) : e' = e₂ := by
  obtain ⟨hq, he⟩ := mem_linkWall_iff.1 h
  obtain ⟨hq₂, he₂⟩ := mem_linkWall_iff.1 h₂
  have hE : wallImage (fibreTuple α) i j 0 (slicePair n k eS e') =
      wallImage (fibreTuple α) i j 0 (slicePair n k eS e₂) := by
    simp only [wallImage]
    rw [he, he₂]
    rfl
  exact congrArg Prod.snd (injOn_wallImage hq hq₂ hE)

/-- The point of a wall inside a fibre depends on the points alone. -/
theorem linkWall_fst_eq {eS₂ e₂' e₂ : PointVector}
    (h : (((α.proj, eS), e'), e) ∈ X.linkWall (Fin.last k) i j)
    (h₂ : (((α.proj, eS₂), e₂'), e₂) ∈ X.linkWall (Fin.last k) i j) (h1 : eS.1 = eS₂.1)
    (h2 : e'.1 = e₂'.1) : e.1 = e₂.1 := by
  obtain ⟨hq, rfl⟩ := mem_linkWall_iff.1 h
  obtain ⟨hq₂, rfl⟩ := mem_linkWall_iff.1 h₂
  exact wallFun_fst_eq hq hq₂ (Prod.ext h1 rfl) h2

/-- Over two points the vector of a wall inside a fibre is linear in the vectors. -/
theorem exists_linear_linkWall (i : Fin k) (j : Fin ((i : ℕ) + 1)) (α : X.TopFrame)
    (a a' : ℕ → ℝ) :
    ∃ L : (ℕ → ℝ) × (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ), ∀ eS e' e : PointVector,
      (((α.proj, eS), e'), e) ∈ X.linkWall (Fin.last k) i j → eS.1 = a → e'.1 = a' →
        e.2 = L (eS.2, e'.2) := by
  obtain ⟨L, hL⟩ := ((fibreTuple α).2.2.2.1 i j 0).choose_spec.2.2.2.2.2.1
    (a, (Collar.sliceTime n k, ExtSimplex.vertex 0)) a'
  let inl : (ℕ → ℝ) × (ℕ → ℝ) →ₗ[ℝ] ((ℕ → ℝ) × (Fin n → ℝ)) × (ℕ → ℝ) :=
    (((LinearMap.fst ℝ _ _).prod 0)).prod (LinearMap.snd ℝ _ _)
  refine ⟨L.comp inl, fun eS e' e h h1 h2 ↦ ?_⟩
  obtain ⟨hq, rfl⟩ := mem_linkWall_iff.1 h
  exact hL _ hq (Prod.ext h1 rfl) h2

end LinkWall

variable {N : ℕ} {σ : Fin (k + 1) → ExtSimplex l → (ℕ → ℝ) → ℕ → ℝ}

section Move

variable {u : ExtSimplex l → X.topBundle.Base} {C : Set (ExtSimplex l)} {s : ExtSimplex l}
  {j : Fin (k + 1)} {q q' y y' : PointVector}

/-- The moved point of a vector is the move of its point. -/
theorem IsMove.fst_eq (h : IsMove X u C N σ) (hs : s ∈ C)
    (hy : ((s, q), y) ∈ moveGraph X u N σ j) : y.1 = σ j s q.1 := by
  obtain ⟨M, Ψ, hw⟩ := h.exists_moveAt hs
  obtain ⟨e, v, rfl, hd, -, -, rfl⟩ := hw.mem_moveGraph_iff.1 hy
  exact (hw.eq j e hd).symm

/-- Vectors moved to one point are vectors at one point. -/
theorem IsMove.fst_source_eq (h : IsMove X u C N σ) (hs : s ∈ C)
    (hy : ((s, q), y) ∈ moveGraph X u N σ j) (hy' : ((s, q'), y') ∈ moveGraph X u N σ j)
    (he : y.1 = y'.1) : q.1 = q'.1 := by
  refine h.injOn j s hs (fst_mem_doublePoints hy.1) (fst_mem_doublePoints hy'.1) ?_
  rw [← h.fst_eq hs hy, ← h.fst_eq hs hy', he]

/-- A vector moved to a zero vector is zero. -/
theorem IsMove.snd_source_eq_zero (h : IsMove X u C N σ) (hs : s ∈ C)
    (hy : ((s, q), y) ∈ moveGraph X u N σ j) (h0 : y.2 = 0) : q.2 = 0 := by
  obtain ⟨M, Ψ, hw⟩ := h.exists_moveAt hs
  obtain ⟨e, v, rfl, hd, -, hv, rfl⟩ := hw.mem_moveGraph_iff.1 hy
  rw [hw.injective j e hd v hv (extendZero_injective N (h0.trans (extendZero_zero_vector N).symm))]
  exact extendZero_zero_vector M

/-- At one parameter the moved vectors of one point, and their sources, are linear in each
other. -/
theorem IsMove.exists_linear (h : IsMove X u C N σ) (hs : s ∈ C) (j : Fin (k + 1)) (a : ℕ → ℝ) :
    ∃ L L' : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ), ∀ q y : PointVector,
      ((s, q), y) ∈ moveGraph X u N σ j → q.1 = a → y.2 = L q.2 ∧ q.2 = L' y.2 := by
  by_cases ha : ∃ q y : PointVector, ((s, q), y) ∈ moveGraph X u N σ j ∧ q.1 = a
  swap
  · exact ⟨0, 0, fun q y hy h1 ↦ absurd ⟨q, y, hy, h1⟩ ha⟩
  obtain ⟨M, Ψ, hw⟩ := h.exists_moveAt hs
  obtain ⟨q₀, y₀, hy₀, rfl⟩ := ha
  obtain ⟨e, v₀, rfl, hd, -, -, -⟩ := hw.mem_moveGraph_iff.1 hy₀
  set D := (fderiv ℝ (Ψ j) e).toLinearMap
  set T := doubleTangent X j (u s) e
  obtain ⟨G, hG⟩ := (D.comp T.subtype).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2
    ((injective_iff_map_eq_zero _).2 fun v hv ↦ Subtype.ext (hw.injective j e hd v v.2 hv)))
  let res : ∀ L : ℕ, (ℕ → ℝ) →ₗ[ℝ] (Fin L → ℝ) := fun L ↦
    LinearMap.pi fun i : Fin L ↦ LinearMap.proj (R := ℝ) (φ := fun _ : ℕ ↦ ℝ) (i : ℕ)
  let ext : ∀ L : ℕ, (Fin L → ℝ) →ₗ[ℝ] (ℕ → ℝ) := fun L ↦
    LinearMap.pi fun p : ℕ ↦ if hp : p < L then LinearMap.proj ⟨p, hp⟩ else 0
  have hext : ∀ (L : ℕ) (f : Fin L → ℝ), ext L f = extendZero L f := fun L f ↦ funext fun p ↦ by
    simp only [ext, LinearMap.pi_apply, extendZero]
    split_ifs <;> rfl
  have hres : ∀ (L : ℕ) (f : Fin L → ℝ), res L (extendZero L f) = f := fun L f ↦
    funext fun i ↦ Generic.extendZero_val f i
  refine ⟨(ext N).comp (D.comp (res M)), (ext M).comp ((T.subtype.comp G).comp (res N)),
    fun q y hy h1 ↦ ?_⟩
  obtain ⟨e', v, rfl, -, -, hv, rfl⟩ := hw.mem_moveGraph_iff.1 hy
  obtain rfl : e' = e := extendZero_injective M h1
  simp only [LinearMap.comp_apply, hext, hres]
  refine ⟨rfl, congrArg (extendZero M) ?_⟩
  exact (congrArg Subtype.val (DFunLike.congr_fun hG ⟨v, hv⟩)).symm

end Move

variable {β : C(ExtSimplex l, X.TopFrame)}

/-- The point of the fibre moved to a point is continuous in it, extended to all points. -/
theorem IsSmoothMove.exists_continuous_source (h : IsSmoothMove X (fun s ↦ (β s).proj) N σ)
    (j : Fin (k + 1)) :
    ∃ g : TotalInf n l → (ℕ → ℝ), Continuous g ∧ ∀ (x : TotalInf n l) (q y : PointVector),
      ((x.2.2, q), y) ∈ moveGraph X (fun s ↦ (β s).proj) N σ j → y.1 = x.1 → g x = q.1 := by
  set u : ExtSimplex l → X.topBundle.Base := fun s ↦ (β s).proj
  have hu : Continuous u := OrthonormalFrameB.continuous_proj.comp β.continuous
  obtain ⟨τ, hτc, hτ⟩ := exists_continuousOn_inverse (β := β) hu (h.toIsMove.isSmoothingMap j)
  let A : Set (ExtSimplex l × (Fin N → ℝ)) := {p | (p.2, ExtSimplex.chart l p.1) ∈
    moveImage X u N σ j ∧ ∀ i : Fin N, (i : ℕ) < k - (j : ℕ) → 0 ≤ p.2 i}
  have hA : IsClosed A := by
    refine IsClosed.inter ((isClosed_of_proper (h.toIsMove.isCompact_moveImage hu)).preimage
      (continuous_snd.prodMk ((ExtSimplex.chart l).continuous.comp continuous_fst))) ?_
    show IsClosed {p : ExtSimplex l × (Fin N → ℝ) | ∀ i : Fin N, _}
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦
      isClosed_le continuous_const ((continuous_apply i).comp continuous_snd)
  have hsrc : ∀ p ∈ A, ∃ q, ((p.1, q), (extendZero N p.2, (0 : ℕ → ℝ))) ∈
      moveGraph X u N σ j := fun p hp ↦ by
    simpa only [extendZero_zero_vector] using h.exists_source hp.1 hp.2 (Submodule.zero_mem _)
  have hext : Continuous (extendZero N) := continuous_pi fun i ↦ by
    unfold extendZero
    split_ifs <;> fun_prop
  have hg₀ : ContinuousOn
      (fun p : ExtSimplex l × (Fin N → ℝ) ↦ (τ (p.1, (extendZero N p.2, 0))).1) A :=
    continuous_fst.comp_continuousOn (hτc.comp (continuous_fst.prodMk
      ((hext.comp continuous_snd).prodMk continuous_const)).continuousOn fun p hp ↦
        ⟨_, (hsrc p hp).choose_spec, rfl⟩)
  obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq hA
    ⟨A.domRestrict fun p ↦ (τ (p.1, (extendZero N p.2, 0))).1,
      continuousOn_iff_continuous_domRestrict.1 hg₀⟩
  refine ⟨fun x ↦ g (x.2.2, fun i ↦ x.1 i), g.continuous.comp (continuous_snd.snd.prodMk
    (continuous_pi fun i : Fin N ↦ (continuous_apply (i : ℕ)).comp continuous_fst)),
    fun x q y hy hx ↦ ?_⟩
  obtain ⟨f, w, hfw, hf, hpos, -⟩ := h.exists_image hy
  obtain ⟨hf1, -⟩ := Prod.mk.inj hfw
  have hfx : (fun i : Fin N ↦ x.1 i) = f := funext fun i ↦ by
    rw [← hx, hf1, Generic.extendZero_val]
  have hmem : (x.2.2, f) ∈ A := ⟨hf, hpos⟩
  show g (x.2.2, fun i : Fin N ↦ x.1 i) = q.1
  rw [hfx]
  have h1 : g (x.2.2, f) = (τ (x.2.2, (extendZero N f, 0))).1 :=
    DFunLike.congr_fun hg ⟨_, hmem⟩
  obtain ⟨q₀, hq₀⟩ := hsrc _ hmem
  rw [h1, hτ _ hq₀]
  exact h.toIsMove.fst_source_eq (mem_univ _) hq₀ hy hf1.symm

variable {i : Fin k} {j : Fin ((i : ℕ) + 1)}

/-- A pair of the domain of a moved wall has sources in the fibre, a wall and its moved
vector. -/
theorem IsMove.exists_wall_sources (h : IsMove X (fun s ↦ (β s).proj) univ N σ)
    {p : FamilyVector n l × PointVector}
    (hp : p ∈ X.below.toStructuredShape.wallDomain i j
      (X.smoothedCylinder β (moveGraph X (fun s ↦ (β s).proj) N σ) i.succ)) :
    p.1.1.2 ∈ boxFamily (StructuredSingularityDatum.linkIntervalsOver n k l) ∧
      (∀ d : Fin n, (d : ℕ) < k → p.1.1.2.1 d = 1 / 2 ∧ p.1.2.2 d = 0) ∧
      ∃ eS e y : PointVector,
        ((p.1.1.2.2, eS), (p.1.1.1, p.1.2.1)) ∈ moveGraph X (fun s ↦ (β s).proj) N σ i.succ ∧
        ((((β p.1.1.2.2).proj, eS), p.2), e) ∈ X.linkWall (Fin.last k) i j ∧
        ((p.1.1.2.2, e), y) ∈ moveGraph X (fun s ↦ (β s).proj) N σ
          (j.castLE (Nat.succ_le_succ i.isLt.le)) := by
  obtain ⟨zS, ⟨hb, hh, eS, hS, b, v, hv, hlink⟩, zE, hE, hproj, rfl⟩ := hp
  refine ⟨hb, fun d hd ↦ ⟨hh d hd, ?_⟩, eS, ?_⟩
  · show zS.1.2.2 d = 0
    rw [hv]
    exact linkDirection_of_lt _ _ _ hd
  obtain ⟨e, he⟩ := Extend.exists_linkWall_of_isLinkFibre (X := X.toStructuredShape)
    (i := Fin.last k) (X.isLink (Fin.last k)) (i' := i) (j := j) _ hlink zE.1.1
    ⟨zE, hE, Prod.ext hproj rfl⟩
  obtain ⟨y, hy, -⟩ := h.existsUnique_image (mem_univ zS.1.1.2.2) (linkWall_mem he).2
  exact ⟨e, y, hS, he, hy⟩

/-- **The moved walls are identifications of walls.** -/
theorem IsSmoothMove.isWallMap_smoothedWalls (h : IsSmoothMove X (fun s ↦ (β s).proj) N σ)
    (i : Fin k) (j : Fin ((i : ℕ) + 1)) :
    IsWallMap k i
      (X.below.toStructuredShape.wallDomain i j
        (X.smoothedCylinder β (moveGraph X (fun s ↦ (β s).proj) N σ) i.succ))
      (X.smoothedWalls β (moveGraph X (fun s ↦ (β s).proj) N σ) i j) := by
  set u : ExtSimplex l → X.topBundle.Base := fun s ↦ (β s).proj
  have hu : Continuous u := OrthonormalFrameB.continuous_proj.comp β.continuous
  set S := moveGraph X u N σ
  set D := X.below.toStructuredShape.wallDomain i j (X.smoothedCylinder β S i.succ)
  set j' := j.castLE (Nat.succ_le_succ i.isLt.le)
  have hji : j' ≤ i.castSucc := Fin.le_def.2 (Nat.lt_succ_iff.1 j.isLt)
  obtain ⟨τ, hτc, hτ⟩ := exists_continuousOn_inverse (β := β) hu (h.toIsMove.isSmoothingMap i.succ)
  obtain ⟨F, hFgraph, hFc⟩ := (X.isLinkBundle (Fin.last k)).2.1 i j
  obtain ⟨μ, hμgraph, hμc, -⟩ := h.toIsMove.isSmoothingMap j'
  let ι : FamilyVector n l × PointVector → PointVector := fun p ↦
    μ (p.1.1.2.2, F ((u p.1.1.2.2, τ (p.1.1.2.2, (p.1.1.1, p.1.2.1))), p.2))
  have hF : ∀ w ∈ X.linkWall (Fin.last k) i j, F w.1 = w.2 := fun w hw ↦ by
    rw [show X.linkWall (Fin.last k) i j = _ from hFgraph] at hw
    obtain ⟨q, -, rfl⟩ := hw
    rfl
  have hμ : ∀ w ∈ S j', μ w.1 = w.2 := fun w hw ↦ by
    rw [show S j' = _ from hμgraph] at hw
    obtain ⟨q, -, rfl⟩ := hw
    rfl
  -- the wall, as a relation, determines the map
  have hval : ∀ {p : FamilyVector n l × PointVector} {eS e y : PointVector},
      ((p.1.1.2.2, eS), (p.1.1.1, p.1.2.1)) ∈ S i.succ →
      (((u p.1.1.2.2, eS), p.2), e) ∈ X.linkWall (Fin.last k) i j →
      ((p.1.1.2.2, e), y) ∈ S j' → ι p = y := by
    intro p eS e y h1 h2 h3
    show μ (_, F ((_, τ _), _)) = y
    rw [hτ _ h1, hF _ h2]
    exact hμ _ h3
  choose hbox hflat eS e y hS hW hy using fun p (hp : p ∈ D) ↦
    h.toIsMove.exists_wall_sources hp
  obtain ⟨ε, -, hεpos, hwidth⟩ := h.toIsMove.exists_width
  -- the moved vector of the wall lies over that of the stratum
  have hover : ∀ p (hp : p ∈ D),
      (stratumCoords k ((i : ℕ) + 1)).indicator (y p hp).1 = p.1.1.1 ∧
      (stratumCoords k ((i : ℕ) + 1)).indicator (y p hp).2 = p.1.2.1 ∧
      (y p hp).1 (radialCoord k i) = 0 ∧ (y p hp).2 (radialCoord k i) = 0 := by
    intro p hp
    obtain ⟨h1, h2, h3, h4⟩ := linkWall_facts (hW p hp)
    obtain ⟨hk1, hk2, hind, -⟩ :=
      (hwidth _ (mem_univ _) i j' hji _ _ (hy p hp)).1 (by rw [h3]; exact hεpos _ (mem_univ _))
    have heS : ((stratumCoords k ((i : ℕ) + 1)).indicator (e p hp).1,
        (stratumCoords k ((i : ℕ) + 1)).indicator (e p hp).2) = eS p hp := Prod.ext h1 h2
    rw [heS] at hind
    obtain ⟨h5, h6⟩ := Prod.mk.inj ((h.toIsMove.existsUnique_image (mem_univ _) hind.1).unique hind
      (hS p hp))
    exact ⟨h5, h6, hk1.trans h3, hk2.trans h4⟩
  refine ⟨ι, Set.ext fun w ↦ ⟨?_, ?_⟩, ?_, fun p hp p' hp' he ↦ ?_, fun p hp ↦ ?_,
    fun p hp p' hp' h1 h2 ↦ ?_, fun x₀ a' ↦ ?_, fun p₀ hp₀ ↦ ?_⟩
  · rintro ⟨hb, hh, eS', e', hS', hW', hy'⟩
    refine ⟨w.1, ?_, Prod.ext rfl (hval hS' hW' hy')⟩
    obtain ⟨hq, -⟩ := (mem_linkWall_iff (α := β w.1.1.1.2.2)).1 hW'
    obtain ⟨zf, hzf, hze, zE, hE, hpe⟩ := mem_wallSource_iff.1 hq
    obtain ⟨b, v, hv⟩ : ∃ b v, w.1.1.2.2 = linkDirection n k b v := by
      obtain ⟨rd, hrd⟩ := exists_readTime (n := n) (k := k) (Nat.lt_of_succ_le X.length_le)
      exact ⟨_, _, hrd _ fun d hd ↦ (hh d hd).2⟩
    obtain ⟨hbf, hhf, bf, vf, hvf, hlink⟩ := hzf
    rw [show zf.1.1.1 = eS'.1 from congrArg (fun y : FamilyVector n 0 ↦ y.1.1) hze,
      show zf.1.2.1 = eS'.2 from congrArg (fun y : FamilyVector n 0 ↦ y.2.1) hze] at hlink
    obtain ⟨val, hval'⟩ := (isRegularLink_last X i.succ).full _ hlink b
      ⟨u w.1.1.1.2.2, (β w.1.1.1.2.2).basis.repr.symm v⟩ rfl
    refine ⟨(w.1.1, val), ⟨hb, fun d hd ↦ (hh d hd).1, eS', hS', b, v, hv, hval'⟩, zE, hE, ?_,
      Prod.ext rfl (congrArg Prod.snd hpe).symm⟩
    exact (congrArg Prod.fst hpe).trans
      ((isRegularLink_last X i.succ).proj_eq _ hlink _ hval' rfl rfl)
  · rintro ⟨p, hp, rfl⟩
    refine ⟨hbox p hp, hflat p hp, eS p hp, e p hp, hS p hp, hW p hp, ?_⟩
    show ((_, e p hp), ι p) ∈ _
    rw [hval (hS p hp) (hW p hp) (hy p hp)]
    exact hy p hp
  · -- continuity
    have hs : Continuous fun p : FamilyVector n l × PointVector ↦ p.1.1.2.2 :=
      continuous_fst.fst.snd.snd
    have hτ' : ContinuousOn (fun p : FamilyVector n l × PointVector ↦
        τ (p.1.1.2.2, (p.1.1.1, p.1.2.1))) D :=
      hτc.comp (hs.prodMk (continuous_fst.fst.fst.prodMk continuous_fst.snd.fst)).continuousOn
        fun p hp ↦ ⟨_, hS p hp, rfl⟩
    refine hμc.comp (hs.continuousOn.prodMk (hFc.comp
      ((((hu.comp hs).continuousOn.prodMk hτ').prodMk continuous_snd.continuousOn))
      fun p hp ↦ ?_)) fun p hp ↦ ?_
    · exact ⟨_, hW p hp, by rw [hτ _ (hS p hp)]⟩
    · show (p.1.1.2.2, F ((_, τ _), _)) ∈ _
      rw [hτ _ (hS p hp), hF _ (hW p hp)]
      exact (hy p hp).1
  · -- injectivity
    obtain ⟨hy1, ht, hv⟩ :
        ι p = ι p' ∧ p.1.1.2 = p'.1.1.2 ∧ p.1.2.2 = p'.1.2.2 := by
      simpa [Prod.ext_iff, and_assoc] using he
    rw [hval (hS p hp) (hW p hp) (hy p hp), hval (hS p' hp') (hW p' hp') (hy p' hp')] at hy1
    obtain ⟨a1, a2, -, -⟩ := hover p hp
    obtain ⟨b1, b2, -, -⟩ := hover p' hp'
    have hp1 : p.1 = p'.1 := Prod.ext
      (Prod.ext (a1.symm.trans ((congrArg (fun y ↦ Set.indicator _ y.1) hy1).trans b1)) ht)
      (Prod.ext (a2.symm.trans ((congrArg (fun y ↦ Set.indicator _ y.2) hy1).trans b2)) hv)
    have hS' := hS p' hp'
    have hW' := hW p' hp'
    have hy' := hy p' hp'
    rw [← hp1] at hS' hW' hy'
    rw [← hy1] at hy'
    rw [h.toIsMove.eq_of_image_eq (mem_univ _) hS' (hS p hp),
      h.toIsMove.eq_of_image_eq (mem_univ _) hy' (hy p hp)] at hW'
    exact Prod.ext hp1 (linkWall_injective (α := β p.1.1.2.2) (hW p hp) hW')
  · rw [hval (hS p hp) (hW p hp) (hy p hp)]
    exact hover p hp
  · -- the point
    rw [hval (hS p hp) (hW p hp) (hy p hp), hval (hS p' hp') (hW p' hp') (hy p' hp'),
      h.toIsMove.fst_eq (mem_univ _) (hy p hp), h.toIsMove.fst_eq (mem_univ _) (hy p' hp'), ← h1]
    have hS' := hS p' hp'
    have hW' := hW p' hp'
    rw [← h1] at hS' hW'
    exact congrArg (σ j' _) (linkWall_fst_eq (α := β p.1.1.2.2) (hW p hp) hW'
      (h.toIsMove.fst_source_eq (mem_univ _) (hS p hp) hS' rfl) h2)
  · -- linearity
    by_cases hex : ∃ p, ∃ _ : p ∈ D, p.1.1 = x₀ ∧ p.2.1 = a'
    swap
    · exact ⟨0, fun p hp h1 h2 ↦ absurd ⟨p, hp, h1, h2⟩ hex⟩
    obtain ⟨p₁, hp₁, hx₀, ha'⟩ := hex
    set s := x₀.2.2
    obtain ⟨Lτ', Lτ, hLτ⟩ := h.toIsMove.exists_linear (mem_univ s) i.succ (eS p₁ hp₁).1
    obtain ⟨Lf, hLf⟩ := exists_linear_linkWall i j (β s) (eS p₁ hp₁).1 a'
    obtain ⟨Lμ, Lμ', hLμ⟩ := h.toIsMove.exists_linear (mem_univ s) j' (e p₁ hp₁).1
    refine ⟨Lμ.comp (Lf.comp (((Lτ.comp (LinearMap.fst ℝ (ℕ → ℝ) (Fin n → ℝ))).comp
      (LinearMap.fst ℝ _ _)).prod (LinearMap.snd ℝ _ _))), fun p hp h1 h2 ↦ ?_⟩
    have hS₁ := hS p₁ hp₁
    have hW₁ := hW p₁ hp₁
    have hSp := hS p hp
    have hWp := hW p hp
    have hyp := hy p hp
    rw [hx₀] at hS₁ hW₁
    rw [h1] at hSp hWp hyp
    have he1 := h.toIsMove.fst_source_eq (mem_univ s) hSp hS₁ rfl
    have he2 := linkWall_fst_eq (α := β s) hWp hW₁ he1 (h2.trans ha'.symm)
    rw [hval (hS p hp) (hW p hp) (hy p hp), (hLμ _ _ hyp he2).1,
      hLf _ _ _ hWp he1 h2, (hLτ _ _ hSp he1).2]
    rfl
  · -- smoothness along the link
    obtain ⟨g, hgc, hg⟩ := h.exists_continuous_source i.succ
    obtain ⟨V, hV, hVmem, r, r', Φ, hΦ, hlink⟩ :=
      (X.isLinkBundle (Fin.last k)).2.2.1 i j _ (hW p₀ hp₀)
    obtain ⟨U, hU, hsU, M, Ψ, -, hΨ, hspec⟩ := h.smooth j' p₀.1.1.2.2 (mem_univ _)
    simp only [inter_univ] at hΨ hspec
    let G : TotalInf n l → X.topBundle.Base × (ℕ → ℝ) := fun x ↦ (u x.2.2, g x)
    have hGc : Continuous G := (hu.comp continuous_snd.snd).prodMk hgc
    let W : Set (TotalInf n l) := (fun x ↦ x.2.2) ⁻¹' U ∩ G ⁻¹' V
    refine ⟨W, (hU.preimage continuous_snd.snd).inter (hV.preimage hGc), ⟨hsU, ?_⟩, r, N,
      fun x a ↦ Ψ x.2.2 (padTo r' M (Φ (G x) a)), ?_, fun p hp hpW h0 ↦ ?_⟩
    · show (_, g p₀.1.1) ∈ V
      rw [hg _ _ _ (hS p₀ hp₀) rfl]
      exact hVmem
    · exact (hΨ.comp_param continuous_snd.snd.continuousOn fun x hx ↦ hx.1).comp
        ((hΦ.comp_param hGc.continuousOn fun x hx ↦ hx.2).comp_left (padTo r' M))
    · have heS0 : (eS p hp).2 = 0 :=
        h.toIsMove.snd_source_eq_zero (mem_univ _) (hS p hp) (congrArg Prod.fst h0)
      have hGp : G p.1.1 = (u p.1.1.2.2, (eS p hp).1) := Prod.ext rfl (hg _ _ _ (hS p hp) rfl)
      have hGV : G p.1.1 ∈ V := hpW.2
      rw [hGp] at hGV
      obtain ⟨a, v, hav, hev⟩ := hlink _ (hW p hp) hGV heS0
      refine ⟨a, v, hav, ?_⟩
      obtain ⟨c, w, hcw, -, hy'⟩ := (mem_moveGraph_iff (hΨ.1 _ hpW.1) (hspec _ hpW.1).1
        fun f hf ↦ ((hspec _ hpW.1).2 f hf).1).1 (hy p hp)
      obtain ⟨hc, hw⟩ : extendZero M c = extendZero r' (Φ (u p.1.1.2.2, (eS p hp).1) a) ∧
          extendZero M w = extendZero r' (fderiv ℝ (Φ (u p.1.1.2.2, (eS p hp).1)) a v) :=
        Prod.mk.inj (hcw.symm.trans hev)
      have hpad : ∀ {f : Fin M → ℝ} {f' : Fin r' → ℝ}, extendZero M f = extendZero r' f' →
          padTo r' M f' = f := fun {f f'} hff ↦ funext fun p ↦ by
        rw [padTo_apply, ← hff, Generic.extendZero_val]
      have hd : HasFDerivAt (fun b ↦ Ψ p.1.1.2.2 (padTo r' M (Φ (G p.1.1) b)))
          ((fderiv ℝ (Ψ p.1.1.2.2) c).comp
            ((padTo r' M).comp (fderiv ℝ (Φ (G p.1.1)) a))) a := by
        have h1 : padTo r' M (Φ (G p.1.1) a) = c := by rw [hGp]; exact hpad hc
        rw [← h1]
        exact ((hΨ.1 _ hpW.1).differentiable (by simp) _).hasFDerivAt.comp a
          ((padTo r' M).hasFDerivAt.comp a
            ((hΦ.1 _ hpW.2).differentiable (by simp) a).hasFDerivAt)
      rw [hval (hS p hp) (hW p hp) (hy p hp), hy', hd.fderiv]
      simp only [ContinuousLinearMap.comp_apply, hGp]
      rw [hpad hc, hpad hw]

end CobordismSingularities.StrataSmoothing
