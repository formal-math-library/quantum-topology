/-
The shrunk dual spines of a bipyramid and the shells around them.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.CollarStep
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.Inverse
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.Polyhedra
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.WeightCollar
import Canon.Models.SpineMoveInManifold

/-!
# The two dual spines of a bipyramid shrunk off its boundary

Each of the two triangulations of the bipyramid is a block of weights.  Its dual spine is shrunk
into the interior of the bipyramid, and what is left is a shell on the common graph on the
boundary.  The two shells are piecewise-linearly homeomorphic, fixing the graph and respecting the
shrinkings of it.

## Main definitions and results

* `Canon.GluingSpines.Side`: a triangulation of the bipyramid read as a block, and its spine.
* `Canon.GluingSpines.Side.pull`, `Side.shell`, `Side.transfer`: the shrinking, the shell and the
  map of one shell to the other.
-/

noncomputable section

open Set Geometry Geometry.SimplicialComplex BipyramidSpines

namespace Canon.GluingSpines

section PiecewiseAffine

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E}

/-- A finite sum of real piecewise-affine functions is piecewise affine. -/
theorem isPiecewiseAffineOn_sum {ι : Type*} (t : Finset ι) {f : ι → E → ℝ}
    (h : ∀ i ∈ t, IsPiecewiseAffineOn (f i) s) :
    IsPiecewiseAffineOn (fun x ↦ ∑ i ∈ t, f i x) s := by
  classical
  induction t using Finset.induction with
  | empty => simpa using Ends.isPiecewiseAffineOn_const (0 : ℝ) s
  | insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    exact Ends.isPiecewiseAffineOn_add (h a (Finset.mem_insert_self a t))
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- A coordinate is piecewise affine. -/
theorem isPiecewiseAffineOn_apply {ι : Type*} [Fintype ι] (i : ι) (t : Set (ι → ℝ)) :
    IsPiecewiseAffineOn (fun w : ι → ℝ ↦ w i) t :=
  isPiecewiseAffineOn_continuousAffineMap
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).toContinuousAffineMap t

/-- The combination of the five points is piecewise affine. -/
theorem isPiecewiseAffineOn_combine (t : Set (Fin 5 → ℝ)) : IsPiecewiseAffineOn combine t :=
  (isPiecewiseAffineOn_continuousAffineMap (∑ i, (ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : Fin 5 ↦ ℝ) i).smulRight (pts i)).toContinuousAffineMap t).congr
      fun w _ ↦ by simp [combine]

/-- The shrinking is piecewise affine. -/
theorem isPiecewiseAffineOn_shrink (B : Finset (Fin 5)) (t : Set (Fin 5 → ℝ)) :
    IsPiecewiseAffineOn (shrink B) t := by
  have hd : ∀ i j : Fin 5, IsPiecewiseAffineOn (fun w : Fin 5 → ℝ ↦ max (w i - w j) 0) t :=
    fun i j ↦ (Ends.isPiecewiseAffineOn_sub (isPiecewiseAffineOn_apply i t)
      (isPiecewiseAffineOn_apply j t)).max (Ends.isPiecewiseAffineOn_const 0 t)
  refine isPiecewiseAffineOn_pi fun i ↦ ?_
  simp only [shrink_apply, shift]
  refine Ends.isPiecewiseAffineOn_add (isPiecewiseAffineOn_apply i t)
    (Ends.isPiecewiseAffineOn_const_mul _ (Ends.isPiecewiseAffineOn_sub ?_
      (isPiecewiseAffineOn_sum B fun j _ ↦ hd i j)))
  split_ifs
  exacts [isPiecewiseAffineOn_sum _ fun j _ ↦ hd j i, Ends.isPiecewiseAffineOn_const 0 t]

end PiecewiseAffine

/-- A triangulation of the bipyramid read as a block of weights, with its dual spine. -/
structure Side where
  /-- The corners common to the tetrahedra of the triangulation. -/
  B : Finset (Fin 5)
  /-- The barycentric coordinates. -/
  coord : (Fin 3 → ℝ) → Fin 5 → ℝ
  /-- The dual spine. -/
  spine : Set (Fin 3 → ℝ)
  /-- The coordinates are weights of the block. -/
  coord_mem : ∀ v ∈ model.solid, coord v ∈ blockSet B ∧ combine (coord v) = v
  /-- The weights of the block are coordinates. -/
  coord_combine : ∀ w ∈ blockSet B, coord (combine w) = w
  /-- The coordinates are piecewise affine. -/
  isPiecewiseAffineOn : ∀ t, IsPiecewiseAffineOn coord t
  /-- The boundary of the bipyramid is where a common weight vanishes. -/
  mem_frontier : ∀ v ∈ model.solid, v ∈ frontier model.solid ↔ ∃ k, k ∈ B ∧ coord v k = 0
  /-- The spine is where the largest weight is attained twice. -/
  mem_spine : ∀ v, v ∈ spine ↔ v ∈ model.solid ∧ IsTopTwice (coord v)
  /-- The spine is a compact polyhedron. -/
  isCompactPolyhedron : IsCompactPolyhedron spine

/-- The parameters of an edge of a collar. -/
def rectangle : Set (ℝ × ℝ) :=
  Icc 0 (1 / 3) ×ˢ Icc 0 (1 / 100)

/-- The parameters of an edge of a collar form a compact polyhedron. -/
theorem isCompactPolyhedron_rectangle : IsCompactPolyhedron rectangle := by
  have := isCompactPolyhedron_convexHull
    (Set.toFinite (({0, 1 / 3} : Set ℝ) ×ˢ ({0, 1 / 100} : Set ℝ)))
  rwa [convexHull_prod, convexHull_pair, convexHull_pair, segment_eq_Icc (by norm_num),
    segment_eq_Icc (by norm_num)] at this

/-- Exchanging the two vanishing weights of an edge gives the edge read in the other block. -/
theorem edgePoint_swap (e : Equiv.Perm (Fin 5)) (z : ℝ) :
    edgePoint (e * Equiv.swap 0 1) z = edgePoint e z := by
  funext i
  obtain ⟨n, rfl⟩ := e.surjective i
  have : (e * Equiv.swap 0 1).symm (e n) = Equiv.swap 0 1 n := by
    rw [Equiv.symm_apply_eq]; simp
  rw [edgePoint, edgePoint, this, Equiv.symm_apply_apply]
  fin_cases n <;> simp [Equiv.swap_apply_of_ne_of_ne]

namespace Side

variable (S T : Side) {v : Fin 3 → ℝ} {p : (Fin 5 → ℝ) × ℝ}

/-- The shrinking of the spine. -/
def pull (v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  combine (shrink S.B (S.coord v))

/-- The collar of the rim in the bipyramid. -/
def sleeve (p : (Fin 5 → ℝ) × ℝ) : Fin 3 → ℝ :=
  combine (collar S.B p.1 p.2)

/-- The parameters of the collar. -/
def rimCollar : Set ((Fin 5 → ℝ) × ℝ) :=
  rimSet S.B ×ˢ Icc 0 (1 / 100)

/-- The part of the spine which the shrinking leaves. -/
def shell : Set (Fin 3 → ℝ) :=
  S.sleeve '' S.rimCollar

/-- The map of the shell to that of another triangulation. -/
def transfer (v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  T.sleeve (Function.invFunOn S.sleeve S.rimCollar v)

/-- A combination of weights of the block is on the spine when the largest is attained twice. -/
theorem combine_mem_spine {w : Fin 5 → ℝ} (hw : w ∈ blockSet S.B) (ht : IsTopTwice w) :
    combine w ∈ S.spine :=
  (S.mem_spine _).2 ⟨combine_mem_solid hw.1, by rwa [S.coord_combine w hw]⟩

/-- The coordinates of a point of the spine on the boundary are on the rim. -/
theorem coord_mem_rimSet (hv : v ∈ S.spine) (hf : v ∈ frontier model.solid) :
    S.coord v ∈ rimSet S.B := by
  obtain ⟨hs, ht⟩ := (S.mem_spine v).1 hv
  exact ⟨(S.coord_mem v hs).1, ht, (S.mem_frontier v hs).1 hf⟩

/-- A point of the collar and its weights. -/
theorem collar_mem (hp : p ∈ S.rimCollar) : collar S.B p.1 p.2 ∈ shellSet S.B := by
  obtain ⟨e, he, z, hz, h⟩ := exists_edgePoint_eq hp.1
  exact h ▸ collar_edgePoint_mem he hz hp.2

/-- The collar is injective. -/
theorem injOn_sleeve : InjOn S.sleeve S.rimCollar := fun p hp q hq h ↦ by
  refine collar_injOn S.B hp hq ?_
  have := congrArg S.coord h
  rwa [sleeve, sleeve, S.coord_combine _ (S.collar_mem hp).1,
    S.coord_combine _ (S.collar_mem hq).1] at this

/-- The shell lies in the spine. -/
theorem shell_subset : S.shell ⊆ S.spine := by
  rintro _ ⟨p, hp, rfl⟩
  exact S.combine_mem_spine (S.collar_mem hp).1 (S.collar_mem hp).2.1

/-- The shrinking keeps the spine and moves it off the boundary. -/
theorem pull_mem (hv : v ∈ S.spine) : S.pull v ∈ S.spine \ frontier model.solid := by
  obtain ⟨hs, ht⟩ := (S.mem_spine v).1 hv
  have hb := (S.coord_mem v hs).1
  have hb' := shrink_mem_blockSet hb
  refine ⟨S.combine_mem_spine hb' ((isTopTwice_shrink_iff _ _).2 ht), fun hf ↦ ?_⟩
  obtain ⟨k, hk, h0⟩ := (S.mem_frontier _ (combine_mem_solid hb'.1)).1 hf
  rw [S.coord_combine _ hb'] at h0
  linarith [le_shrink_of_mem hb.1 hk, hb.1.1 k]

/-- The shrinking is injective on the spine. -/
theorem injOn_pull : InjOn S.pull S.spine := fun v hv w hw h ↦ by
  have hv' := S.coord_mem v ((S.mem_spine v).1 hv).1
  have hw' := S.coord_mem w ((S.mem_spine w).1 hw).1
  have := congrArg S.coord h
  rw [pull, pull, S.coord_combine _ (shrink_mem_blockSet hv'.1),
    S.coord_combine _ (shrink_mem_blockSet hw'.1)] at this
  rw [← hv'.2, ← hw'.2, injective_shrink _ this]

/-- The shrinking is piecewise affine. -/
theorem isPiecewiseAffineOn_pull (t : Set (Fin 3 → ℝ)) : IsPiecewiseAffineOn S.pull t :=
  (isPiecewiseAffineOn_combine univ).comp
    ((isPiecewiseAffineOn_shrink S.B univ).comp (S.isPiecewiseAffineOn t) (mapsTo_univ _ _))
    (mapsTo_univ _ _)

/-- A point of the spine on the boundary starts the collar, and its shrinking ends it. -/
theorem sleeve_coord (hv : v ∈ S.spine) (hf : v ∈ frontier model.solid) :
    S.sleeve (S.coord v, 0) = v ∧ S.sleeve (S.coord v, 1 / 100) = S.pull v := by
  have h := S.coord_mem_rimSet hv hf
  exact ⟨by rw [sleeve, collar_zero h, (S.coord_mem v ((S.mem_spine v).1 hv).1).2],
    by rw [sleeve, pull, collar_depth h]⟩

/-- The spine is the shrunk spine and the shell. -/
theorem spine_eq : S.spine = S.pull '' S.spine ∪ S.shell := by
  refine subset_antisymm (fun v hv ↦ ?_)
    (union_subset (by rintro _ ⟨w, hw, rfl⟩; exact (S.pull_mem hw).1) S.shell_subset)
  obtain ⟨hs, ht⟩ := (S.mem_spine v).1 hv
  obtain ⟨hb, hc⟩ := S.coord_mem v hs
  by_cases h : ∀ i ∈ S.B, 1 / 100 ≤ S.coord v i
  · obtain ⟨w, hw, hwv⟩ := exists_shrink_eq hb h
    have ht' : IsTopTwice w := (isTopTwice_shrink_iff S.B w).1 (hwv ▸ ht)
    exact Or.inl ⟨combine w, S.combine_mem_spine hw ht',
      by rw [pull, S.coord_combine _ hw, hwv, hc]⟩
  · push Not at h
    obtain ⟨k, hk, hkt⟩ := h
    obtain ⟨e, he, z, hz, τ, hτ, he'⟩ := exists_collar_eq ⟨hb, ht, k, hk, hkt.le⟩
    exact Or.inr ⟨(edgePoint e z, τ), ⟨edgePoint_mem_rimSet he hz, hτ⟩, by rw [sleeve, he', hc]⟩

/-- The shell meets the boundary in the rim. -/
theorem shell_inter_frontier : S.shell ∩ frontier model.solid = S.spine ∩ frontier model.solid :=
  subset_antisymm (inter_subset_inter_left _ S.shell_subset) fun v hv ↦
    ⟨⟨(S.coord v, 0), ⟨S.coord_mem_rimSet hv.1 hv.2, le_rfl, by norm_num⟩,
      (S.sleeve_coord hv.1 hv.2).1⟩, hv.2⟩

/-- The shrunk spine meets the shell in the shrunk rim. -/
theorem pull_inter_shell :
    S.pull '' S.spine ∩ S.shell = S.pull '' (S.spine ∩ frontier model.solid) := by
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨⟨v, hv, rfl⟩, p, hp, hpv⟩
    have hs := (S.mem_spine v).1 hv
    have hb := (S.coord_mem v hs.1).1
    have hc : collar S.B p.1 p.2 = shrink S.B (S.coord v) := by
      have := congrArg S.coord hpv
      rwa [sleeve, pull, S.coord_combine _ (S.collar_mem hp).1,
        S.coord_combine _ (shrink_mem_blockSet hb)] at this
    obtain ⟨-, -, k, hk, hkt⟩ := S.collar_mem hp
    rw [hc] at hkt
    refine ⟨v, ⟨hv, (S.mem_frontier v hs.1).2 ⟨k, hk, ?_⟩⟩, rfl⟩
    linarith [le_shrink_of_mem hb.1 hk, hb.1.1 k]
  · rintro _ ⟨v, ⟨hv, hf⟩, rfl⟩
    exact ⟨mem_image_of_mem _ hv, ⟨(S.coord v, 1 / 100),
      ⟨S.coord_mem_rimSet hv hf, by norm_num, le_rfl⟩, (S.sleeve_coord hv hf).2⟩⟩

/-- The collar on an edge is piecewise affine. -/
theorem isPiecewiseAffineOn_sleeve_edgePoint {e : Equiv.Perm (Fin 5)} (he : Fits S.B e) :
    IsPiecewiseAffineOn (fun q : ℝ × ℝ ↦ S.sleeve (edgePoint e q.1, q.2)) rectangle := by
  have hz : IsPiecewiseAffineOn (fun q : ℝ × ℝ ↦ q.1) rectangle :=
    isPiecewiseAffineOn_continuousAffineMap
      (ContinuousLinearMap.fst ℝ ℝ ℝ).toContinuousAffineMap _
  have hτ : IsPiecewiseAffineOn (fun q : ℝ × ℝ ↦ q.2) rectangle :=
    isPiecewiseAffineOn_continuousAffineMap
      (ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap _
  have hp : IsPiecewiseAffineOn (fun q : ℝ × ℝ ↦ q.1 + push S.B q.2 (e 2) q.1) rectangle := by
    simp only [push, div_eq_inv_mul]
    refine Ends.isPiecewiseAffineOn_add hz (Ends.isPiecewiseAffineOn_sub ?_
      ((Ends.isPiecewiseAffineOn_const_mul _ hz).min (Ends.isPiecewiseAffineOn_const_mul _ hτ)))
    split_ifs
    exacts [(Ends.isPiecewiseAffineOn_const 0 _).max (Ends.isPiecewiseAffineOn_sub hτ
      (Ends.isPiecewiseAffineOn_const_mul _ hz)), Ends.isPiecewiseAffineOn_const 0 _]
  have htop : IsPiecewiseAffineOn
      (fun q : ℝ × ℝ ↦ (1 - q.2 - (q.1 + push S.B q.2 (e 2) q.1)) / 2) rectangle :=
    (Ends.isPiecewiseAffineOn_const_mul (1 / 2) (Ends.isPiecewiseAffineOn_sub
      (Ends.isPiecewiseAffineOn_sub (Ends.isPiecewiseAffineOn_const (1 : ℝ) _) hτ) hp)).congr
        fun q _ ↦ by ring
  refine (isPiecewiseAffineOn_combine univ).comp ?_ (mapsTo_univ _ _)
  refine isPiecewiseAffineOn_pi fun i ↦ ?_
  obtain ⟨n, rfl⟩ := e.surjective i
  refine IsPiecewiseAffineOn.congr (f := fun q : ℝ × ℝ ↦ ![q.2, 0, q.1 + push S.B q.2 (e 2) q.1,
    (1 - q.2 - (q.1 + push S.B q.2 (e 2) q.1)) / 2,
    (1 - q.2 - (q.1 + push S.B q.2 (e 2) q.1)) / 2] n) ?_
    fun q hq ↦ collar_edgePoint he hq.1 hq.2 n
  fin_cases n
  exacts [hτ, Ends.isPiecewiseAffineOn_const 0 _, hp, htop, htop]

/-- The collar is the union of its edges. -/
theorem shell_eq_iUnion : S.shell = ⋃ e : {e // Fits S.B e},
    (fun q : ℝ × ℝ ↦ S.sleeve (edgePoint e.1 q.1, q.2)) '' rectangle := by
  refine subset_antisymm ?_ (iUnion_subset fun e ↦ ?_)
  · rintro _ ⟨⟨x, τ⟩, ⟨hx, hτ⟩, rfl⟩
    obtain ⟨e, he, z, hz, rfl⟩ := exists_edgePoint_eq hx
    exact mem_iUnion.2 ⟨⟨e, he⟩, (z, τ), ⟨hz, hτ⟩, rfl⟩
  · rintro _ ⟨q, hq, rfl⟩
    exact ⟨_, ⟨edgePoint_mem_rimSet e.2 hq.1, hq.2⟩, rfl⟩

/-- The shell is a compact polyhedron. -/
theorem isCompactPolyhedron_shell : IsCompactPolyhedron S.shell := by
  rw [shell_eq_iUnion]
  exact isCompactPolyhedron_iUnion fun e ↦ isCompactPolyhedron_image
    isCompactPolyhedron_rectangle (S.isPiecewiseAffineOn_sleeve_edgePoint e.2)

variable {S T}

/-- Complementary blocks have one rim. -/
theorem rimSet_compl (B : Finset (Fin 5)) : rimSet Bᶜ = rimSet B := by
  ext w
  simp only [rimSet, blockSet, mem_ofPred_eq, Finset.mem_compl, not_not]
  tauto

/-- The map of shells on the collar. -/
theorem transfer_sleeve (hp : p ∈ S.rimCollar) : S.transfer T (S.sleeve p) = T.sleeve p := by
  rw [transfer, S.injOn_sleeve.leftInvOn_invFunOn hp]

/-- The map of shells is a bijection. -/
theorem bijOn_transfer (h : T.B = S.Bᶜ) : BijOn (S.transfer T) S.shell T.shell := by
  have hc : T.rimCollar = S.rimCollar := by rw [rimCollar, rimCollar, h, rimSet_compl]
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    rw [transfer_sleeve hp]
    exact mem_image_of_mem _ (hc.symm ▸ hp)
  · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ he
    rw [transfer_sleeve hp, transfer_sleeve hq] at he
    rw [T.injOn_sleeve (hc ▸ hp) (hc ▸ hq) he]
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨_, mem_image_of_mem _ (hc ▸ hp), transfer_sleeve (hc ▸ hp)⟩

/-- The map of shells is piecewise affine. -/
theorem isPiecewiseAffineOn_transfer (h : T.B = S.Bᶜ) :
    IsPiecewiseAffineOn (S.transfer T) S.shell := by
  rw [shell_eq_iUnion]
  refine isPiecewiseAffineOn_of_finite_cover (ι := {e // Fits S.B e})
    (fun e ↦ (isCompact_of_isCompactPolyhedron (isCompactPolyhedron_image
      isCompactPolyhedron_rectangle (S.isPiecewiseAffineOn_sleeve_edgePoint e.2))).isClosed)
    subset_rfl fun e ↦ ?_
  refine (isPiecewiseAffineOn_of_comp_polyhedron isCompactPolyhedron_rectangle
    (S.isPiecewiseAffineOn_sleeve_edgePoint e.2)
    (u := fun q ↦ T.sleeve (edgePoint e.1 q.1, q.2)) ?_ fun q hq ↦ ?_).mono inter_subset_right
  · simp only [← edgePoint_swap e.1]
    refine T.isPiecewiseAffineOn_sleeve_edgePoint ⟨?_, ?_⟩
    · simpa [h] using e.2.2
    · simpa [h] using e.2.1
  · exact transfer_sleeve (p := (edgePoint e.1 q.1, q.2))
      ⟨edgePoint_mem_rimSet e.2 hq.1, hq.2⟩

/-- The two spines have one part on the boundary, with the same coordinates. -/
theorem coord_eq_of_mem_frontier (h : T.B = S.Bᶜ) (hv : v ∈ S.spine)
    (hf : v ∈ frontier model.solid) : v ∈ T.spine ∧ T.coord v = S.coord v := by
  have hrim := S.coord_mem_rimSet hv hf
  rw [← rimSet_compl, ← h] at hrim
  have hc := (S.coord_mem v ((S.mem_spine v).1 hv).1).2
  exact ⟨hc ▸ T.combine_mem_spine hrim.1 hrim.2.1, by
    simpa [hc] using T.coord_combine _ hrim.1⟩

/-- The two spines meet the boundary in one set. -/
theorem spine_inter_frontier (h : T.B = S.Bᶜ) :
    T.spine ∩ frontier model.solid = S.spine ∩ frontier model.solid := by
  refine subset_antisymm (fun v hv ↦ ⟨(coord_eq_of_mem_frontier ?_ hv.1 hv.2).1, hv.2⟩)
    fun v hv ↦ ⟨(coord_eq_of_mem_frontier h hv.1 hv.2).1, hv.2⟩
  rw [h, compl_compl]

/-- The map of shells fixes the rim and respects the shrinkings. -/
theorem transfer_of_mem_frontier (h : T.B = S.Bᶜ) (hv : v ∈ S.spine)
    (hf : v ∈ frontier model.solid) :
    S.transfer T v = v ∧ S.transfer T (S.pull v) = T.pull v := by
  obtain ⟨hT, he⟩ := coord_eq_of_mem_frontier h hv hf
  obtain ⟨h₀, h₁⟩ := S.sleeve_coord hv hf
  obtain ⟨h₀', h₁'⟩ := T.sleeve_coord hT hf
  rw [he] at h₀' h₁'
  constructor
  · conv_lhs => rw [← h₀]
    rw [transfer_sleeve (by exact ⟨S.coord_mem_rimSet hv hf, le_rfl, by norm_num⟩), h₀']
  · rw [← h₁, transfer_sleeve (by exact ⟨S.coord_mem_rimSet hv hf, by norm_num, le_rfl⟩), h₁']

end Side

/-- The triangulation by two tetrahedra. -/
def twoSide : Side where
  B := {0, 1, 2}
  coord := twoCoords
  spine := model.dualTwo
  coord_mem v hv := by
    obtain ⟨⟨hw, hz⟩, hc⟩ := isWeight_twoCoords hv
    exact ⟨⟨hw, hz.elim (fun h ↦ ⟨3, by decide, h⟩) fun h ↦ ⟨4, by decide, h⟩⟩, hc⟩
  coord_combine w hw := by
    obtain ⟨hw, j, hj, hj0⟩ := hw
    refine twoCoords_combine ⟨hw, ?_⟩
    fin_cases j <;> simp_all
  isPiecewiseAffineOn t := by
    have habs : IsPiecewiseAffineOn (fun v : Fin 3 → ℝ ↦ |v 2|) t :=
      ((isPiecewiseAffineOn_apply (2 : Fin 3) t).max
        (Ends.isPiecewiseAffineOn_const_mul (-1) (isPiecewiseAffineOn_apply 2 t))).congr
          fun v _ ↦ by simp [abs_eq_max_neg]
    have hm := Ends.isPiecewiseAffineOn_const_mul (1 / 3) (Ends.isPiecewiseAffineOn_sub
      (Ends.isPiecewiseAffineOn_sub (Ends.isPiecewiseAffineOn_sub
        (Ends.isPiecewiseAffineOn_const (1 : ℝ) t) habs) (isPiecewiseAffineOn_apply (0 : Fin 3) t))
      (isPiecewiseAffineOn_apply 1 t))
    have h0 := Ends.isPiecewiseAffineOn_const (0 : ℝ) t
    refine isPiecewiseAffineOn_pi fun i ↦ ?_
    fin_cases i
    exacts [(Ends.isPiecewiseAffineOn_add (isPiecewiseAffineOn_apply 0 t) hm).congr
        fun v _ ↦ by simp [twoCoords]; ring,
      (Ends.isPiecewiseAffineOn_add (isPiecewiseAffineOn_apply 1 t) hm).congr
        fun v _ ↦ by simp [twoCoords]; ring,
      hm.congr fun v _ ↦ by simp [twoCoords]; ring,
      ((isPiecewiseAffineOn_apply 2 t).max h0).congr fun v _ ↦ by simp [twoCoords],
      ((Ends.isPiecewiseAffineOn_const_mul (-1) (isPiecewiseAffineOn_apply 2 t)).max h0).congr
        fun v _ ↦ by simp [twoCoords]]
  mem_frontier v hv := by
    obtain ⟨hw, hc⟩ := isWeight_twoCoords hv
    rw [mem_frontier_solid, ← hc, gauge_combine_of_inTwo hw, hc, InThree, and_iff_right hw.1]
    simp
  mem_spine v := ⟨fun h ↦ ⟨duals_subset_solid.1 h, (mem_dualTwo_iff (duals_subset_solid.1 h)).1 h⟩,
    fun h ↦ (mem_dualTwo_iff h.1).2 h.2⟩
  isCompactPolyhedron :=
    let ⟨_, T, hT, hfin, _⟩ := isPLEmbeddingOn_id injOn_twoFs
    ⟨T, hfin, hT.trans space_two⟩

/-- The triangulation by three tetrahedra. -/
def threeSide : Side where
  B := {3, 4}
  coord := threeCoords
  spine := model.dualThree
  coord_mem v hv := by
    obtain ⟨⟨hw, hz⟩, hc⟩ := isWeight_threeCoords hv
    refine ⟨⟨hw, ?_⟩, hc⟩
    rcases hz with h | h | h
    exacts [⟨0, by decide, h⟩, ⟨1, by decide, h⟩, ⟨2, by decide, h⟩]
  coord_combine w hw := by
    obtain ⟨hw, j, hj, hj0⟩ := hw
    refine threeCoords_combine ⟨hw, ?_⟩
    fin_cases j <;> simp_all
  isPiecewiseAffineOn t := by
    have hn : ∀ i : Fin 3, IsPiecewiseAffineOn (fun v : Fin 3 → ℝ ↦ -v i) t := fun i ↦
      (Ends.isPiecewiseAffineOn_const_mul (-1) (isPiecewiseAffineOn_apply i t)).congr
        fun v _ ↦ by simp
    have hd : IsPiecewiseAffineOn dCoord t :=
      (Ends.isPiecewiseAffineOn_const (0 : ℝ) t).max ((hn 0).max (hn 1))
    have hr := Ends.isPiecewiseAffineOn_sub (Ends.isPiecewiseAffineOn_const (1 : ℝ) t)
      (Ends.isPiecewiseAffineOn_add (Ends.isPiecewiseAffineOn_add (isPiecewiseAffineOn_apply 0 t)
        (isPiecewiseAffineOn_apply 1 t)) (Ends.isPiecewiseAffineOn_const_mul 3 hd))
    refine isPiecewiseAffineOn_pi fun i ↦ ?_
    fin_cases i
    exacts [Ends.isPiecewiseAffineOn_add (isPiecewiseAffineOn_apply 0 t) hd,
      Ends.isPiecewiseAffineOn_add (isPiecewiseAffineOn_apply 1 t) hd, hd,
      (Ends.isPiecewiseAffineOn_const_mul (1 / 2) (Ends.isPiecewiseAffineOn_add hr
        (isPiecewiseAffineOn_apply 2 t))).congr fun v _ ↦ by simp [threeCoords]; ring,
      (Ends.isPiecewiseAffineOn_const_mul (1 / 2) (Ends.isPiecewiseAffineOn_sub hr
        (isPiecewiseAffineOn_apply 2 t))).congr fun v _ ↦ by simp [threeCoords]; ring]
  mem_frontier v hv := by
    obtain ⟨hw, hc⟩ := isWeight_threeCoords hv
    rw [mem_frontier_solid, ← hc, gauge_combine_of_inThree hw, hc, InTwo, and_iff_right hw.1]
    simp
  mem_spine v := ⟨fun h ↦
      ⟨duals_subset_solid.2 h, (mem_dualThree_iff (duals_subset_solid.2 h)).1 h⟩,
    fun h ↦ (mem_dualThree_iff h.1).2 h.2⟩
  isCompactPolyhedron :=
    let ⟨_, T, hT, hfin, _⟩ := isPLEmbeddingOn_id injOn_threeFs
    ⟨T, hfin, hT.trans space_three⟩

/-- The blocks of the two triangulations are complementary. -/
theorem threeSide_B : threeSide.B = twoSide.Bᶜ := by
  ext i; fin_cases i <;> simp [threeSide, twoSide]

/-- The blocks of the two triangulations are complementary. -/
theorem twoSide_B : twoSide.B = threeSide.Bᶜ := by
  ext i; fin_cases i <;> simp [threeSide, twoSide]

end Canon.GluingSpines
