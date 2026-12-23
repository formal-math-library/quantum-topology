import Canon.Bridge.Proofs.HigherBord.Families.FramedSmooth
import Canon.CobordismSingularities.Structured.Proofs.Excision.Walls
import Canon.Lemmas.Bordism.Higher.FramedFamily
import Canon.Lemmas.CobordismSingularities.Coordinates

/-!
# The identification of a wall read from the walls of representatives

Let every point of the stratum `i + 1` of a family carry a class of representatives, continuously,
with regular walls.  Then the walls give a graph on pairs of a vector at a point of the stratum,
which is a combination of the vectors of a representative, and a vector of the link: the offset is
added to the point and to the spatial part of the vector.  This graph is an identification of the
wall with the pulled back links in the sense of bordisms with structured singularities.

## Main definitions

* `CobordismSingularities.Structured.Excision.decodeWall X i j R`: the graph.
* `CobordismSingularities.Structured.Excision.IsGraphOf X j R G`: the graph of representatives.
* `CobordismSingularities.Structured.Excision.IsWallData X i j G R`: what is used.

## Main results

* `CobordismSingularities.Structured.Excision.IsWallData.mem_decodeWall_iff`: the graph read by
  any representative of the value.
* `CobordismSingularities.Structured.Excision.IsWallData.isWallMap`: it is an identification.
-/

open Set Filter Bundle HigherBord Canon Canon.Bordism
open scoped Topology ContDiff

noncomputable section

namespace CobordismSingularities.Structured.Excision

variable {n c k l : ℕ}

/-- Components in the directions from `c` on, zero before. -/
def highBox (c : ℕ) (b : Fin (n - c) → ℝ) : Fin n → ℝ :=
  fun d ↦ if h : c ≤ (d : ℕ) then b ⟨d - c, by omega⟩ else 0

/-- A combination of the first `n - c` vectors. -/
def frameComb (c : ℕ) (v : Fin n → Ambient n) : (Fin (n - c) → ℝ) →ₗ[ℝ] Ambient n where
  toFun b := ∑ q, b q • v (q.castLE (Nat.sub_le n c))
  map_add' b b' := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' t b := by simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum,
    RingHom.id_apply]

/-- The combination of box vectors with components from `c` on only. -/
theorem boxComb_highBox (v : Fin n → Ambient n) (b : Fin (n - c) → ℝ) :
    boxComb c v (highBox c b) = frameComb c v b := by
  rw [boxComb, sum_eq_sum_low_add_sum_high (c := c),
    Finset.sum_eq_zero fun (d : Fin n) _ ↦ ?_, zero_add]
  · refine Finset.sum_congr rfl fun q _ ↦ ?_
    unfold highBox boxFrame
    rw [dif_pos (Nat.le_add_left c q), if_pos (Nat.le_add_left c q)]
    exact congrArg₂ (fun t d ↦ b t • v d) (Fin.ext (Nat.add_sub_cancel _ _))
      (Fin.ext (Nat.add_sub_cancel _ _))
  · split_ifs with hd
    · rw [highBox, dif_neg (Nat.not_le.2 hd), zero_smul]
    · rfl

/-- Rotated components from `c` on. -/
theorem rotBox_highBox (g : Matrix.orthogonalGroup (Fin (n - c)) ℝ) (b : Fin (n - c) → ℝ) :
    rotBox g (highBox c b) = highBox c (frameSMul g b) := by
  funext d
  unfold rotBox highBox
  split_ifs with hd
  · refine congrArg (fun f ↦ frameSMul g f _) (funext fun q ↦ ?_)
    rw [dif_pos (Nat.le_add_left c q)]
    exact congrArg b (Fin.ext (Nat.add_sub_cancel _ _))
  · rfl

/-- Combinations of rotated vectors. -/
theorem frameComb_padSMul (g : Matrix.orthogonalGroup (Fin (n - c)) ℝ) (v : Fin n → Ambient n)
    (b : Fin (n - c) → ℝ) : frameComb c (padSMul g v) b = frameComb c v (frameSMul g⁻¹ b) := by
  show ∑ q : Fin (n - c), b q • padSMul g v (q.castLE (Nat.sub_le _ _)) =
    ∑ q, frameSMul g⁻¹ b q • v (q.castLE (Nat.sub_le _ _))
  exact (Finset.sum_congr rfl fun q _ ↦ congrArg (b q • ·)
    (dif_pos (show ((q.castLE (Nat.sub_le _ _)) : ℕ) < n - c from q.isLt))).trans
      (sum_smul_frameSMul g b fun q ↦ v (q.castLE (Nat.sub_le _ _)))

variable {X' : ConfigShape n k} {i : Fin k}

/-- At one point of a link the offsets of vectors are given by a linear map. -/
theorem IsWalls.exists_linearMap {β : StratumRep X' i.succ} (hβ : IsWalls i β) (j : ℕ)
    (e : ℕ → ℝ) :
    ∃ L : Ambient n →ₗ[ℝ] (ℕ → ℝ), ∀ U pt V, ((e, U), (pt, V)) ∈ β.walls j → V = L U := by
  by_cases h : ∃ U o, ((e, U), o) ∈ β.walls j
  · obtain ⟨U₀, o₀, h₀⟩ := h
    let S : Submodule ℝ (Ambient n) :=
      { carrier := {U | ∃ o, ((e, U), o) ∈ β.walls j}
        zero_mem' := ⟨_, by simpa using hβ.smul_mem j e U₀ o₀.1 o₀.2 0 h₀⟩
        add_mem' := fun {U U'} ⟨o, ho⟩ ⟨o', ho'⟩ ↦ ⟨_, hβ.add_mem j e U U' o.1 o.2 o'.2 ho
          (by rwa [← hβ.point_eq j e U' U o'.1 o.1 o'.2 o.2 ho' ho])⟩
        smul_mem' := fun b U ⟨o, ho⟩ ↦ ⟨_, hβ.smul_mem j e U o.1 o.2 b ho⟩ }
    have huniq : ∀ (U : S) o, ((e, (U : Ambient n)), o) ∈ β.walls j → U.2.choose = o :=
      fun U o ho ↦ hβ.unique j _ U.2.choose_spec _ ho rfl
    let f : S →ₗ[ℝ] (ℕ → ℝ) :=
      { toFun := fun U ↦ U.2.choose.2
        map_add' := fun U U' ↦ by
          refine congrArg Prod.snd (huniq (U + U') (U.2.choose.1, U.2.choose.2 + U'.2.choose.2) ?_)
          refine hβ.add_mem j e _ _ _ _ _ U.2.choose_spec ?_
          rw [hβ.point_eq j e _ _ U.2.choose.1 U'.2.choose.1 _ _ U.2.choose_spec U'.2.choose_spec]
          exact U'.2.choose_spec
        map_smul' := fun b U ↦ congrArg Prod.snd (huniq (b • U) (U.2.choose.1, b • U.2.choose.2)
          (hβ.smul_mem j e _ _ _ b U.2.choose_spec)) }
    obtain ⟨L, hL⟩ := LinearMap.exists_extend f
    refine ⟨L, fun U pt V hU ↦ ?_⟩
    exact (congrArg Prod.snd (huniq ⟨U, _, hU⟩ _ hU)).symm.trans
      (LinearMap.congr_fun hL ⟨U, _, hU⟩).symm
  · exact ⟨0, fun U pt V hU ↦ absurd ⟨U, _, hU⟩ h⟩

variable (X : StructuredShape n k) (i : Fin k) (j : Fin ((i : ℕ) + 1))

/-- The graph read from the walls: over a representative at a point, to a combination of its
vectors and a vector of the link, the point and the spatial part of the vector moved by the
offset. -/
def decodeWall (R : TotalInf n l → StratumRep (ofShape X) i.succ → Prop) :
    Set (WallGraph n l) :=
  {w | ∃ r, R w.1.1.1 r ∧ ∃ b, frameComb (i.succ : ℕ) r.vec b = w.1.1.2 ∧
    ∃ pt V, ((w.1.2.1, (w.1.2.2, highBox (i.succ : ℕ) b)), (pt, V)) ∈ r.walls j ∧
      w.2 = (w.1.1.1.1 + pt, w.1.1.2.1 + V)}

/-- The label of a representative. -/
abbrev labelOf {j : Fin (k + 1)} (r : StratumRep (ofShape X) j) :
    OrthonormalFrameB (n - (j : ℕ)) (X.bundle j).Fiber :=
  r.frame

/-- `G` is the graph of the combinations of the vectors of the representatives `R`, with the
combinations of their frames. -/
def IsGraphOf (j : Fin (k + 1)) (R : TotalInf n l → StratumRep (ofShape X) j → Prop)
    (G : Set (X.Graph j l)) : Prop :=
  ∀ z : X.Graph j l, z ∈ G ↔ ∃ r, R z.1.1 r ∧ ∃ b, z.1.2 = frameComb (j : ℕ) r.vec b ∧
    z.2 = ⟨(labelOf X r).proj, ∑ q, b q • (labelOf X r).basis q⟩

/-- What the reading of the wall uses: `R` gives every point of the stratum a class of
representatives, continuously and in finitely many coordinates of the stratum, with walls that
are regular and zero on the radial vector, and `G` is the graph of its vectors. -/
structure IsWallData (G : Set (X.Graph i.succ l))
    (R : TotalInf n l → StratumRep (ofShape X) i.succ → Prop) : Prop where
  rep_iff : ∀ s r, R s r → ∀ r', R s r' ↔
    ∃ g : Matrix.orthogonalGroup (Fin (n - (i.succ : ℕ))) ℝ, g • r = r'
  walls : ∀ s r, R s r → IsWalls i r
  linearIndependent : ∀ s r, R s r →
    LinearIndependent ℝ fun q : Fin (n - (i.succ : ℕ)) ↦ r.vec (q.castLE (Nat.sub_le _ _))
  support : ∀ s r, R s r → ∀ q ∉ stratumCoords k ((i : ℕ) + 1),
    s.1 q = 0 ∧ ∀ d, (r.vec d).1 q = 0
  finite : ∃ N : ℕ, ∀ s r, R s r → ∀ q, N ≤ q → s.1 q = 0 ∧ ∀ d, (r.vec d).1 q = 0
  nearby : ∀ s r, R s r → ∀ M ∈ 𝓝 r, ∀ᶠ s' in 𝓝 s, ∀ r', R s' r' →
    ∃ g : Matrix.orthogonalGroup (Fin (n - (i.succ : ℕ))) ℝ, g • r' ∈ M
  regular : IsRegularWalls
    {w : ((TotalInf n l × (ofShape X).Frame i.succ) × ((ℕ → ℝ) × Ambient n)) ×
        ((ℕ → ℝ) × (ℕ → ℝ)) |
      ∃ r, R w.1.1.1 r ∧ r.frame = w.1.1.2 ∧ (w.1.2, w.2) ∈ r.walls j}
  graph : IsGraphOf X i.succ R G
  domain : ∀ (f : OrthonormalFrameB (n - (i.succ : ℕ)) (X.bundle i.succ).Fiber) e u b,
    (∃ r', (e, r') ∈ (ofShape X).link i f j ∧
        ((u, highBox (i.succ : ℕ) b) : Ambient n) ∈ Submodule.span ℝ (range r'.vec)) ↔
      ∃ zE ∈ X.link i j, zE.1.2.2.proj = f.proj ∧ zE.1.1 = (e, u)

namespace IsWallData

variable {X i j} {G : Set (X.Graph i.succ l)}
  {R : TotalInf n l → StratumRep (ofShape X) i.succ → Prop} (h : IsWallData X i j G R)
include h

/-- **The wall is read by any representative of the value.** -/
theorem mem_decodeWall_iff {w : WallGraph n l} {r : StratumRep (ofShape X) i.succ}
    (hr : R w.1.1.1 r) :
    w ∈ decodeWall X i j R ↔ ∃ b, frameComb (i.succ : ℕ) r.vec b = w.1.1.2 ∧
      ∃ pt V, ((w.1.2.1, (w.1.2.2, highBox (i.succ : ℕ) b)), (pt, V)) ∈ r.walls j ∧
        w.2 = (w.1.1.1.1 + pt, w.1.1.2.1 + V) := by
  refine ⟨?_, fun hb ↦ ⟨r, hr, hb⟩⟩
  rintro ⟨r₁, hr₁, b, hb, pt, V, hw, he⟩
  obtain ⟨g, rfl⟩ := (h.rep_iff _ _ hr r₁).1 hr₁
  refine ⟨frameSMul g⁻¹ b, (frameComb_padSMul g r.vec b).symm.trans hb, pt, V, ?_, he⟩
  rw [← rotBox_highBox]
  exact hw

/-- The pairs over which the wall is read. -/
theorem mem_wallDomain_iff {p : FamilyVector n l × PointVector} :
    p ∈ X.wallDomain i j G ↔ ∃ q, (p, q) ∈ decodeWall X i j R := by
  constructor
  · rintro ⟨zS, hS, zE, hE, hproj, rfl⟩
    obtain ⟨r, hr, b, hb, hz⟩ := (h.graph zS).1 hS
    have hp : zE.1.2.2.proj = (labelOf X r).proj :=
      hproj.trans (congrArg TotalSpace.proj hz)
    obtain ⟨o, ho⟩ := ((h.walls _ _ hr).domain j zE.1.1.1
      (zE.1.1.2, highBox (i.succ : ℕ) b)).2
      ((h.domain (labelOf X r) _ _ b).2 ⟨zE, hE, hp, rfl⟩)
    exact ⟨(zS.1.1.1 + o.1, zS.1.2.1 + o.2), r, hr, b, hb.symm, o.1, o.2, ho, rfl⟩
  · rintro ⟨q, r, hr, b, hb, pt, V, hw, -⟩
    obtain ⟨zE, hE, hp, he⟩ := (h.domain (labelOf X r) p.2.1 p.2.2 b).1
      (((h.walls _ _ hr).domain j p.2.1 (p.2.2, highBox (i.succ : ℕ) b)).1 ⟨_, hw⟩)
    exact ⟨(p.1, ⟨(labelOf X r).proj, ∑ q, b q • (labelOf X r).basis q⟩),
      (h.graph _).2 ⟨r, hr, b, hb.symm, rfl⟩, zE, hE, hp, Prod.ext rfl he.symm⟩

/-- The components of a vector of the stratum are unique. -/
theorem injective_frameComb {s : TotalInf n l} {r : StratumRep (ofShape X) i.succ} (hr : R s r) :
    Function.Injective (frameComb (i.succ : ℕ) r.vec) := by
  refine (injective_iff_map_eq_zero _).2 fun b hb ↦ funext ?_
  exact Fintype.linearIndependent_iff.1 (h.linearIndependent s r hr) b hb

/-- The wall is a graph. -/
theorem decodeWall_unique {p : FamilyVector n l × PointVector} {q q' : PointVector}
    (hq : (p, q) ∈ decodeWall X i j R) (hq' : (p, q') ∈ decodeWall X i j R) : q = q' := by
  obtain ⟨r, hr, b, hb, pt, V, hw, he⟩ := hq
  obtain ⟨b', hb', pt', V', hw', he'⟩ := (h.mem_decodeWall_iff (w := (p, q')) hr).1 hq'
  dsimp only at he he' hb hb' hw hw'
  obtain rfl := h.injective_frameComb hr (hb.trans hb'.symm)
  have := (h.walls _ _ hr).unique j _ hw _ hw' rfl
  have e : (pt, V) = (pt', V') := this
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  rw [he, he']

omit h in
/-- A point of the stratum with its vectors, seen in its coordinates. -/
theorem indicator_add_eq {s : ℕ → ℝ} {o : ℕ → ℝ}
    (hs : ∀ q ∉ stratumCoords k ((i : ℕ) + 1), s q = 0)
    (ho : ∀ q ∉ range (linkCoord k i), o q = 0) :
    (stratumCoords k ((i : ℕ) + 1)).indicator (s + o) = s ∧
      (s + o) (radialCoord k i) = 0 := by
  constructor
  · funext q
    by_cases hq : q ∈ stratumCoords k ((i : ℕ) + 1)
    · rw [indicator_of_mem hq, Pi.add_apply, ho q, add_zero]
      rintro ⟨p, rfl⟩
      exact linkCoord_notMem_stratumCoords i.isLt (Nat.lt_succ_self _) p hq
    · rw [indicator_of_notMem hq, hs q hq]
  · have hr : radialCoord k i ∉ stratumCoords k ((i : ℕ) + 1) := by
      have := i.isLt
      unfold radialCoord
      rintro (h' | ⟨h', -⟩) <;> omega
    rw [Pi.add_apply, hs _ hr, ho _ (fun ⟨p, hp⟩ ↦ linkCoord_ne_radialCoord i.isLt p hp), add_zero]

/-- The wall lies over the stratum in the coordinates of the stratum. -/
theorem projection {p : FamilyVector n l × PointVector} {q : PointVector}
    (hq : (p, q) ∈ decodeWall X i j R) :
    (stratumCoords k ((i : ℕ) + 1)).indicator q.1 = p.1.1.1 ∧
      (stratumCoords k ((i : ℕ) + 1)).indicator q.2 = p.1.2.1 ∧
      q.1 (radialCoord k i) = 0 ∧ q.2 (radialCoord k i) = 0 := by
  obtain ⟨r, hr, b, hb, pt, V, hw, he⟩ := hq
  obtain rfl : q = (p.1.1.1 + pt, p.1.2.1 + V) := he
  have hsup := (h.walls _ _ hr).support j _ hw
  have h₁ := indicator_add_eq (fun x hx ↦ (h.support _ _ hr x hx).1) fun x hx ↦ (hsup x hx).1
  have h₂ := indicator_add_eq (i := i) (s := p.1.2.1) (o := V) (fun x hx ↦ by
    rw [← hb]
    show (∑ q, b q • r.vec _).1 x = 0
    simp [Prod.fst_sum, Finset.sum_apply, (h.support _ _ hr x hx).2]) fun x hx ↦ (hsup x hx).2
  exact ⟨h₁.1, h₂.1, h₁.2, h₂.2⟩

/-- The wall with time and time vector is injective. -/
theorem decodeWall_injOn {p p' : FamilyVector n l × PointVector} {q : PointVector}
    (hq : (p, q) ∈ decodeWall X i j R) (hq' : (p', q) ∈ decodeWall X i j R)
    (ht : p.1.1.2 = p'.1.1.2) (hτ : p.1.2.2 = p'.1.2.2) : p = p' := by
  have h1 := h.projection hq
  have h1' := h.projection hq'
  have hp : p.1 = p'.1 := Prod.ext (Prod.ext (h1.1.symm.trans h1'.1) ht)
    (Prod.ext (h1.2.1.symm.trans h1'.2.1) hτ)
  obtain ⟨r, hr, b, hb, pt, V, hw, he⟩ := hq
  obtain ⟨b', hb', pt', V', hw', he'⟩ := (h.mem_decodeWall_iff (hp ▸ hr)).1 hq'
  dsimp only at he he' hb hb'
  rw [← hp] at he' hb'
  obtain rfl := h.injective_frameComb hr (hb.trans hb'.symm)
  have e := he.symm.trans he'
  have hinj := (h.walls _ _ hr).injective j _ hw _ hw'
    (Prod.ext (add_left_cancel (congrArg Prod.fst e :)) (add_left_cancel (congrArg Prod.snd e :)))
    rfl
  exact Prod.ext hp (Prod.ext (congrArg Prod.fst hinj :) (congrArg (fun x ↦ x.2.1) hinj :))

/-- The identification read from the walls. -/
theorem exists_map : ∃ ι : FamilyVector n l × PointVector → PointVector,
    decodeWall X i j R = (fun p ↦ (p, ι p)) '' X.wallDomain i j G ∧
      ∀ p ∈ X.wallDomain i j G, (p, ι p) ∈ decodeWall X i j R := by
  classical
  let ι : FamilyVector n l × PointVector → PointVector :=
    fun p ↦ if hp : ∃ q, (p, q) ∈ decodeWall X i j R then hp.choose else 0
  have hι : ∀ p ∈ X.wallDomain i j G, (p, ι p) ∈ decodeWall X i j R := fun p hp ↦ by
    have hp' := h.mem_wallDomain_iff.1 hp
    rw [show ι p = hp'.choose from dif_pos hp']
    exact hp'.choose_spec
  refine ⟨ι, subset_antisymm (fun w hw ↦ ?_) (image_subset_iff.2 hι), hι⟩
  have hd := h.mem_wallDomain_iff.2 ⟨w.2, hw⟩
  exact ⟨w.1, hd, Prod.ext rfl (h.decodeWall_unique (hι _ hd) hw)⟩

/-- The components of the vectors of the stratum depend continuously on representative and
vector. -/
theorem exists_continuous_components :
    ∃ b : {x : FamilyVector n l × StratumRep (ofShape X) i.succ //
        R x.1.1 x.2 ∧ ∃ b, frameComb (i.succ : ℕ) x.2.vec b = x.1.2} → Fin (n - (i.succ : ℕ)) → ℝ,
      Continuous b ∧ ∀ x, frameComb (i.succ : ℕ) x.1.2.vec (b x) = x.1.1.2 := by
  choose b hb using fun x : {x : FamilyVector n l × StratumRep (ofShape X) i.succ //
    R x.1.1 x.2 ∧ ∃ b, frameComb (i.succ : ℕ) x.2.vec b = x.1.2} ↦ x.2.2
  refine ⟨b, ?_, hb⟩
  obtain ⟨N, hN⟩ := h.finite
  let A : {x : FamilyVector n l × StratumRep (ofShape X) i.succ //
      R x.1.1 x.2 ∧ ∃ b, frameComb (i.succ : ℕ) x.2.vec b = x.1.2} →
      (Fin (n - (i.succ : ℕ)) → ℝ) →L[ℝ] (Fin N → ℝ) × (Fin n → ℝ) :=
    fun x ↦ ∑ q, (ContinuousLinearMap.proj q : (Fin (n - (i.succ : ℕ)) → ℝ) →L[ℝ] ℝ).smulRight
      (projLinear n N (x.1.2.vec (q.castLE (Nat.sub_le _ _))))
  have hA : ∀ x c, A x c = projLinear n N (frameComb (i.succ : ℕ) x.1.2.vec c) := fun x c ↦ by
    show _ = projLinear n N (∑ q, c q • x.1.2.vec _)
    simp [A]
  refine EmbeddedFamily.continuous_of_injective_apply (A := A)
    (u := fun x ↦ projLinear n N x.1.1.2) ?_ ?_ (fun x ↦ ?_) fun x ↦ by rw [hA, hb]
  · refine continuous_finsetSum _ fun q _ ↦ ?_
    exact (ContinuousLinearMap.smulRightL ℝ (Fin (n - (i.succ : ℕ)) → ℝ) ((Fin N → ℝ) × (Fin n → ℝ))
      (ContinuousLinearMap.proj q)).continuous.comp ((projLinear n N).continuous.comp
        ((continuous_apply _).comp (Rep.continuous_frame_vec.snd.comp
          (continuous_snd.comp continuous_subtype_val))))
  · exact (projLinear n N).continuous.comp
      (continuous_snd.comp (continuous_fst.comp continuous_subtype_val))
  · refine (injective_iff_map_eq_zero _).2 fun c hc ↦ h.injective_frameComb x.2.1 ?_
    rw [map_zero]
    rw [hA] at hc
    refine Prod.ext (funext fun q ↦ ?_) ((congrArg Prod.snd hc :) :)
    rcases lt_or_ge q N with hq | hq
    · exact congrFun (congrArg Prod.fst hc) ⟨q, hq⟩
    · show (∑ p, c p • x.1.2.vec _).1 q = 0
      simp [Prod.fst_sum, Finset.sum_apply, (hN _ _ x.2.1 q hq).2]

/-- The identification is continuous. -/
theorem continuousOn_map {ι : FamilyVector n l × PointVector → PointVector}
    (hι : ∀ p ∈ X.wallDomain i j G, (p, ι p) ∈ decodeWall X i j R) :
    ContinuousOn ι (X.wallDomain i j G) := by
  obtain ⟨⟨g, hg, hgw⟩, -⟩ := h.regular
  obtain ⟨cb, hcb, hcbe⟩ := h.exists_continuous_components
  intro p₀ hp₀
  let off : FamilyVector n l × PointVector → (ℕ → ℝ) × (ℕ → ℝ) :=
    fun p ↦ ι p - (p.1.1.1, p.1.2.1)
  suffices hoff : ContinuousWithinAt off (X.wallDomain i j G) p₀ by
    have hbase : Continuous fun p : FamilyVector n l × PointVector ↦
        ((p.1.1.1, p.1.2.1) : PointVector) :=
      (continuous_fst.comp (continuous_fst.comp continuous_fst)).prodMk
        (continuous_fst.comp (continuous_snd.comp continuous_fst))
    refine (hoff.add hbase.continuousWithinAt).congr (fun p _ ↦ ?_) ?_ <;>
      exact (sub_add_cancel _ _).symm
  let S := {x : (FamilyVector n l × PointVector) × StratumRep (ofShape X) i.succ //
    x.1 ∈ X.wallDomain i j G ∧ R x.1.1.1 x.2}
  have hb : ∀ x : S, ∃ b, frameComb (i.succ : ℕ) x.1.2.vec b = x.1.1.1.2 ∧
      ((((x.1.1.1.1, x.1.2.frame), (x.1.1.2.1, (x.1.1.2.2, highBox (i.succ : ℕ) b))), off x.1.1) ∈
        {w : ((TotalInf n l × (ofShape X).Frame i.succ) × ((ℕ → ℝ) × Ambient n)) ×
            ((ℕ → ℝ) × (ℕ → ℝ)) |
          ∃ r, R w.1.1.1 r ∧ r.frame = w.1.1.2 ∧ (w.1.2, w.2) ∈ r.walls j}) := fun x ↦ by
    obtain ⟨b, hb, pt, V, hw, he⟩ := (h.mem_decodeWall_iff x.2.2).1 (hι _ x.2.1)
    refine ⟨b, hb, x.1.2, x.2.2, rfl, ?_⟩
    have : off x.1.1 = (pt, V) := by
      show ι x.1.1 - _ = _
      rw [show ι x.1.1 = _ from he]
      exact Prod.ext (add_sub_cancel_left _ _) (add_sub_cancel_left _ _)
    show ((x.1.1.2.1, (x.1.1.2.2, highBox (i.succ : ℕ) b)), off x.1.1) ∈ x.1.2.walls j
    rw [this]
    exact hw
  let bb : S → Fin (n - (i.succ : ℕ)) → ℝ :=
    fun x ↦ cb ⟨(x.1.1.1, x.1.2), x.2.2, (hb x).imp fun _ h ↦ h.1⟩
  have hbc : Continuous bb := hcb.comp
    (((continuous_fst.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val)).subtype_mk _)
  let arg : S → (TotalInf n l × (ofShape X).Frame i.succ) × ((ℕ → ℝ) × Ambient n) :=
    fun x ↦ ((x.1.1.1.1, x.1.2.frame), (x.1.1.2.1, (x.1.1.2.2, highBox (i.succ : ℕ) (bb x))))
  have harg : ∀ x : S, arg x ∈ Prod.fst '' {w : ((TotalInf n l × (ofShape X).Frame i.succ) ×
      ((ℕ → ℝ) × Ambient n)) × ((ℕ → ℝ) × (ℕ → ℝ)) |
        ∃ r, R w.1.1.1 r ∧ r.frame = w.1.1.2 ∧ (w.1.2, w.2) ∈ r.walls j} ∧
      g (arg x) = off x.1.1 := fun x ↦ by
    obtain ⟨b, hb', hmem⟩ := hb x
    have e : bb x = b := h.injective_frameComb x.2.2 ((hcbe _).trans hb'.symm)
    show (((x.1.1.1.1, x.1.2.frame),
      (x.1.1.2.1, (x.1.1.2.2, highBox (i.succ : ℕ) (bb x)))) :
        (TotalInf n l × (ofShape X).Frame i.succ) × ((ℕ → ℝ) × Ambient n)) ∈ _ ∧ g _ = _
    rw [show arg x = ((x.1.1.1.1, x.1.2.frame),
      (x.1.1.2.1, (x.1.1.2.2, highBox (i.succ : ℕ) b))) by rw [← e], e]
    exact ⟨mem_image_of_mem _ hmem, (hgw _ hmem).symm⟩
  have hargc : Continuous arg := by
    have hhb : Continuous (highBox (n := n) (i.succ : ℕ)) := continuous_pi fun d ↦ by
      unfold highBox
      split_ifs
      · exact continuous_apply _
      · exact continuous_const
    have hp : Continuous fun x : S ↦ x.1.1 := continuous_fst.comp continuous_subtype_val
    exact ((continuous_fst.comp (continuous_fst.comp hp)).prodMk
        (Rep.continuous_frame_vec.fst.comp (continuous_snd.comp continuous_subtype_val))).prodMk
      ((continuous_fst.comp (continuous_snd.comp hp)).prodMk
        ((continuous_snd.comp (continuous_snd.comp hp)).prodMk (hhb.comp hbc)))
  have hgS : Continuous fun x : S ↦ off x.1.1 :=
    (hg.comp_continuous hargc fun x ↦ (harg x).1).congr fun x ↦ (harg x).2
  obtain ⟨q₀, hq₀⟩ := h.mem_wallDomain_iff.1 hp₀
  obtain ⟨r₀, hr₀, -⟩ := hq₀
  intro O hO
  obtain ⟨U, hU, hUO⟩ := (mem_nhds_induced Subtype.val (⟨(p₀, r₀), hp₀, hr₀⟩ : S) _).1
    ((hgS.tendsto (⟨(p₀, r₀), hp₀, hr₀⟩ : S)) hO)
  obtain ⟨U₁, hU₁, M, hM, hUM⟩ := mem_nhds_prod_iff.1 hU
  have hev : ∀ᶠ p in 𝓝[X.wallDomain i j G] p₀, p ∈ X.wallDomain i j G ∧ p ∈ U₁ ∧
      ∀ r', R p.1.1 r' → ∃ g : Matrix.orthogonalGroup (Fin (n - (i.succ : ℕ))) ℝ, g • r' ∈ M := by
    refine Filter.Eventually.and self_mem_nhdsWithin
      (Filter.Eventually.filter_mono nhdsWithin_le_nhds (Filter.Eventually.and hU₁ ?_))
    exact ((continuous_fst.comp continuous_fst).tendsto p₀).eventually (h.nearby _ _ hr₀ M hM)
  refine hev.mono fun p hp ↦ ?_
  obtain ⟨q, hq⟩ := h.mem_wallDomain_iff.1 hp.1
  obtain ⟨r', hr', -⟩ := hq
  obtain ⟨g', hg'⟩ := hp.2.2 r' hr'
  exact hUO (a := ⟨(p, g' • r'), hp.1, (h.rep_iff _ _ hr' _).2 ⟨g', rfl⟩⟩) (hUM ⟨hp.2.1, hg'⟩)

/-- Along the link the identification is a continuous family of smooth maps. -/
theorem smooth_map {ι : FamilyVector n l × PointVector → PointVector}
    (hι : ∀ p ∈ X.wallDomain i j G, (p, ι p) ∈ decodeWall X i j R)
    {p₀ : FamilyVector n l × PointVector} (hp₀ : p₀ ∈ X.wallDomain i j G) :
    ∃ U : Set (TotalInf n l), IsOpen U ∧ p₀.1.1 ∈ U ∧
      ∃ (r r' : ℕ) (Ψ : TotalInf n l → (Fin r → ℝ) → (Fin r' → ℝ)), IsSmoothFamily U Ψ ∧
        ∀ p ∈ X.wallDomain i j G, p.1.1 ∈ U → p.1.2 = 0 → ∃ e u : Fin r → ℝ,
          p.2 = (extendZero r e, extendZero r u) ∧
            ι p = (extendZero r' (Ψ p.1.1 e), extendZero r' (fderiv ℝ (Ψ p.1.1) e u)) := by
  obtain ⟨N, hN⟩ := h.finite
  obtain ⟨r₀, hr₀, b₀, -, pt₀, V₀, hw₀, -⟩ := hι _ hp₀
  obtain ⟨U, hU, hpU, r, r', Ψ, hΨ, hΨr⟩ := h.regular.2
    (((p₀.1.1, r₀.frame), (p₀.2.1, (p₀.2.2, highBox (i.succ : ℕ) b₀))), (pt₀, V₀))
    ⟨r₀, hr₀, rfl, hw₀⟩
  let pad : (Fin r' → ℝ) →L[ℝ] Fin (max N r') → ℝ := ContinuousLinearMap.pi fun q ↦
    if hq : (q : ℕ) < r' then ContinuousLinearMap.proj ⟨q, hq⟩ else 0
  have hpad : ∀ v, extendZero (max N r') (pad v) = extendZero r' v := fun v ↦ funext fun q ↦ by
    simp only [extendZero, pad, ContinuousLinearMap.pi_apply]
    by_cases hq : q < r'
    · simp [hq]
    · by_cases hq' : q < max N r' <;> simp [hq, hq']
  let base : TotalInf n l → Fin (max N r') → ℝ := fun s q ↦ s.1 q
  have hbase : Continuous base :=
    continuous_pi fun q ↦ (continuous_apply (q : ℕ)).comp continuous_fst
  let Φ : TotalInf n l → (Fin r → ℝ) → (Fin (max N r') → ℝ) :=
    fun s e ↦ base s + pad (Ψ s e)
  have hder : ∀ s ∈ U, ∀ e, fderiv ℝ (Φ s) e = pad.comp (fderiv ℝ (Ψ s) e) := fun s hs e ↦
    ((pad.hasFDerivAt.comp e ((hΨ.1 s hs).differentiable (by simp) e).hasFDerivAt).const_add
      (base s)).fderiv
  refine ⟨U, hU, hpU, r, max N r', Φ,
    ⟨fun s hs ↦ contDiff_const.add (pad.contDiff.comp (hΨ.1 s hs)),
    fun q ↦ ?_⟩, fun p hp hpU' h0 ↦ ?_⟩
  · have hfun : ∀ x ∈ U ×ˢ (univ : Set (Fin r → ℝ)), iteratedFDeriv ℝ q (Φ x.1) x.2 =
        iteratedFDeriv ℝ q (fun _ ↦ base x.1) x.2 +
          pad.compContinuousMultilinearMap (iteratedFDeriv ℝ q (Ψ x.1) x.2) := fun x hx ↦ by
      have hq : (q : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := by exact_mod_cast le_top
      show iteratedFDeriv ℝ q ((fun _ ↦ base x.1) + (pad ∘ Ψ x.1)) x.2 = _
      rw [iteratedFDeriv_add_apply contDiff_const.contDiffAt
          ((pad.contDiff.comp (hΨ.1 x.1 hx.1)).of_le hq).contDiffAt,
        pad.iteratedFDeriv_comp_left ((hΨ.1 x.1 hx.1).contDiffAt) hq]
    refine ContinuousOn.congr (ContinuousOn.add ?_ ?_) hfun
    · rcases q with _ | q
      · simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
        exact ((continuousMultilinearCurryFin0 ℝ (Fin r → ℝ)
          (Fin (max N r') → ℝ)).symm.continuous.comp (hbase.comp continuous_fst)).continuousOn
      · simp only [iteratedFDeriv_succ_const, Pi.zero_apply]
        exact continuousOn_const
    · exact (ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin q ↦ Fin r → ℝ)
        (Fin r' → ℝ) (Fin (max N r') → ℝ) pad).continuous.comp_continuousOn (hΨ.2 q)
  · obtain ⟨r₁, hr₁, b, hb, pt, V, hw, he⟩ := hι _ hp
    have hb0 : b = 0 := h.injective_frameComb hr₁ (hb.trans (h0.trans (map_zero _).symm))
    subst hb0
    have hz : highBox (n := n) (i.succ : ℕ) 0 = 0 := funext fun d ↦ by simp [highBox]
    rw [hz] at hw
    obtain ⟨e, u, he', hu', ho⟩ := hΨr (((p.1.1, r₁.frame), (p.2.1, (p.2.2, 0))), (pt, V))
      ⟨r₁, hr₁, rfl, hw⟩ hpU' rfl
    refine ⟨e, u, Prod.ext he' hu', (show ι p = _ from he).trans ?_⟩
    have hpt : pt = extendZero r' (Ψ p.1.1 e) := congrArg Prod.fst ho
    have hV : V = extendZero r' (fderiv ℝ (Ψ p.1.1) e u) := congrArg Prod.snd ho
    refine Prod.ext (funext fun q ↦ ?_) ?_
    · show p.1.1.1 q + pt q = extendZero (max N r') (base p.1.1 + pad (Ψ p.1.1 e)) q
      have hsum : extendZero (max N r') (base p.1.1 + pad (Ψ p.1.1 e)) q =
          extendZero (max N r') (base p.1.1) q + extendZero (max N r') (pad (Ψ p.1.1 e)) q := by
        simp only [extendZero]
        split_ifs <;> simp
      rw [hsum, hpad, ← hpt]
      congr 1
      simp only [extendZero, base]
      split_ifs with hq
      · rfl
      · exact (hN _ _ hr₁ q (le_of_not_gt fun hlt ↦ hq (hlt.trans_le (le_max_left _ _)))).1
    · show p.1.2.1 + V = extendZero (max N r') (fderiv ℝ (Φ p.1.1) e u)
      rw [hder _ hpU', show p.1.2.1 = 0 from congrArg Prod.fst h0, zero_add, hV]
      exact (hpad _).symm

/-- **The walls give an identification of the wall with the pulled back links.** -/
theorem isWallMap : IsWallMap k i (X.wallDomain i j G) (decodeWall X i j R) := by
  obtain ⟨ι, hW, hι⟩ := h.exists_map
  refine ⟨ι, hW, h.continuousOn_map hι, fun p hp p' hp' he ↦ ?_, fun p hp ↦ h.projection (hι p hp),
    fun p hp p' hp' h₁ h₂ ↦ ?_, fun s e ↦ ?_, fun p₀ hp₀ ↦ h.smooth_map hι hp₀⟩
  · have hq := hι p hp
    rw [show ι p = ι p' from congrArg Prod.fst he] at hq
    exact h.decodeWall_injOn hq (hι p' hp') (congrArg (fun x ↦ x.2.1) he)
      (congrArg (fun x ↦ x.2.2) he)
  · obtain ⟨r, hr, b, hb, pt, V, hw, he⟩ := hι p hp
    obtain ⟨b', hb', pt', V', hw', he'⟩ :=
      (h.mem_decodeWall_iff (w := (p', ι p')) (h₁ ▸ hr)).1 (hι p' hp')
    dsimp only at he he' hw hw'
    rw [← h₂] at hw'
    rw [he, he', ← h₁, (h.walls _ _ hr).point_eq j _ _ _ pt pt' V V' hw hw']
  · by_cases hs : ∃ r, R s r
    · obtain ⟨r, hr⟩ := hs
      obtain ⟨L, hL⟩ := (h.walls _ _ hr).exists_linearMap j e
      obtain ⟨P, hP⟩ := (frameComb (i.succ : ℕ) r.vec).exists_leftInverse_of_injective
        (LinearMap.ker_eq_bot.2 (h.injective_frameComb hr))
      let H : (Fin (n - (i.succ : ℕ)) → ℝ) →ₗ[ℝ] Fin n → ℝ :=
        { toFun := highBox (i.succ : ℕ)
          map_add' := fun a b ↦ funext fun d ↦ by
            simp only [highBox, Pi.add_apply]
            split_ifs <;> simp
          map_smul' := fun t b ↦ funext fun d ↦ by
            simp only [highBox, Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
            split_ifs <;> simp }
      refine ⟨(LinearMap.fst ℝ _ _ ∘ₗ LinearMap.fst ℝ ((ℕ → ℝ) × (Fin n → ℝ)) (ℕ → ℝ)) +
        L ∘ₗ (LinearMap.snd ℝ ((ℕ → ℝ) × (Fin n → ℝ)) (ℕ → ℝ)).prod
          (H ∘ₗ P ∘ₗ LinearMap.fst ℝ _ _), fun p hp hps hpe ↦ ?_⟩
      obtain ⟨b, hb, pt, V, hw, he⟩ :=
        (h.mem_decodeWall_iff (w := (p, ι p)) (hps ▸ hr)).1 (hι p hp)
      dsimp only at hb hw he
      have hPb : P p.1.2 = b := by
        rw [← hb]
        exact LinearMap.congr_fun hP b
      rw [hpe] at hw
      show (ι p).2 = p.1.2.1 + L (p.2.2, highBox (i.succ : ℕ) (P p.1.2))
      rw [he, hPb, ← hL _ _ _ hw]
    · refine ⟨0, fun p hp hps _ ↦ absurd ?_ hs⟩
      obtain ⟨r, hr, -⟩ := hι p hp
      exact ⟨r, hps ▸ hr⟩

end IsWallData

end CobordismSingularities.Structured.Excision
