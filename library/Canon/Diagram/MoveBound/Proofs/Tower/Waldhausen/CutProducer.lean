/-
One cut of a ladder from flat discs in a triangulated piece of space.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Pieces
import Canon.Lemmas.LowDimensionalTopology.Tower.CutRetriangulate
import Canon.Lemmas.LowDimensionalTopology.Tower.Polyhedron
import Canon.Lemmas.NormalSurfaces.Conjugacy.Interface
import Canon.Lemmas.LowDimensionalTopology.Tower.CutLadder
import Canon.Lemmas.LowDimensionalTopology.Tower.InversePieces
import Canon.Manifold3.SphereRecognition.Proofs.SpanComplex
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Affine.Convex

/-!
# Cutting a piece of space along flat discs

A piece of space is triangulated by a linear map of weights.  What the open bands about flat discs
leave is again a piece of space, and closing the bands is a map back with boundedly many pieces.
Two points are identified exactly over the discs, and the new frontier is what lies over the discs
and the old frontier.  A map of the new frontier that reads this off gives one cut of a ladder.

## Main results

* `LowDimensionalTopology.Tower.exists_section`: a bounded right inverse of a map linear on simplices.
* `LowDimensionalTopology.Tower.isCompact_placedBand_le`: the closed bands are compact.
* `LowDimensionalTopology.Tower.exists_cut_map`: the map back of a list placed on what the bands leave.
* `LowDimensionalTopology.Tower.exists_cut`: the cut piece and its map back.
* `LowDimensionalTopology.Tower.isCutOver_of_frontier`: a cut from a map back.
-/

open Set Function NormalSurface NormalSurfaces NormalSurfaces.Retriangulate

noncomputable section

namespace LowDimensionalTopology.Tower

/-- A linear map is injective on the hull of at most four points whose image has interior. -/
theorem injOn_convexHull_of_interior {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (R : W →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) {C : Finset W} (hC : C.card ≤ 4)
    (hint : (interior (R '' convexHull ℝ (C : Set W))).Nonempty) :
    InjOn R (convexHull ℝ (C : Set W)) := by
  classical
  obtain ⟨c, hc⟩ : C.Nonempty := by
    by_contra hne
    obtain rfl := Finset.not_nonempty_iff_eq_empty.1 hne
    rw [Finset.coe_empty, convexHull_empty, image_empty, interior_empty] at hint
    exact hint.ne_empty rfl
  rw [R.image_convexHull, interior_convexHull_nonempty_iff_affineSpan_eq_top] at hint
  set D := vectorSpan ℝ (C : Set W) with hD
  have hmap : D.map R = ⊤ := by
    have h := AffineMap.map_vectorSpan R.toAffineMap (s := (C : Set W))
    rw [LinearMap.toAffineMap_linear, LinearMap.coe_toAffineMap] at h
    rw [hD, h, ← direction_affineSpan, hint, AffineSubspace.direction_top]
  have hdim : Module.finrank ℝ D ≤ 3 := by
    have := finrank_vectorSpan_image_finset_le (k := ℝ) (p := id) C (n := C.card - 1)
      (Nat.sub_add_cancel (Finset.card_pos.2 ⟨c, hc⟩)).symm
    rw [Finset.coe_image, image_id] at this
    exact this.trans (by omega)
  have hinj : InjOn R (D : Set W) := by
    have : FiniteDimensional ℝ D :=
      finiteDimensional_vectorSpan_of_finite ℝ C.finite_toSet
    have hrn := (R.domRestrict D).finrank_range_add_finrank_ker
    rw [LinearMap.range_domRestrict, hmap, finrank_top, finrank_euclideanSpace_fin] at hrn
    have hker : LinearMap.ker (R.domRestrict D) = ⊥ := Submodule.finrank_eq_zero.1 (by omega)
    intro a ha b hb hab
    exact congrArg Subtype.val (LinearMap.ker_eq_bot.1 hker
      (show R.domRestrict D ⟨a, ha⟩ = R.domRestrict D ⟨b, hb⟩ from hab))
  intro a ha b hb hab
  have hmem : a - b ∈ D := by
    have := AffineSubspace.vsub_mem_direction (convexHull_subset_affineSpan (C : Set W) ha)
      (convexHull_subset_affineSpan (C : Set W) hb)
    rwa [direction_affineSpan] at this
  exact sub_eq_zero.1 (hinj hmem D.zero_mem (by rw [map_sub, hab, sub_self, map_zero]))

/-- **A bounded section.**  A union of hulls of at most four points is mapped linearly onto a set
that is the closure of its interior.  Then some right inverse, read by a second linear map, has a
piece for each hull. -/
theorem exists_section {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {ι : Type*}
    (T : Finset ι) {C : ι → Finset W} (hC : ∀ i ∈ T, (C i).card ≤ 4)
    (R M : W →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) {X : Set (EuclideanSpace ℝ (Fin 3))}
    (hX : X = R '' ⋃ i ∈ T, convexHull ℝ (C i : Set W)) (hreg : X ⊆ closure (interior X)) :
    ∃ e, HasPiecesOn T.card e X ∧
      ∀ z ∈ X, ∃ y ∈ ⋃ i ∈ T, convexHull ℝ (C i : Set W), R y = z ∧ e z = M y := by
  classical
  have hcl : ∀ i, IsClosed (R '' convexHull ℝ (C i : Set W)) := fun i => by
    rw [R.image_convexHull]
    exact (((C i).finite_toSet.image R).isCompact_convexHull ℝ).isClosed
  set good := T.filter fun i => (interior (R '' convexHull ℝ (C i : Set W))).Nonempty
  have hcover : X ⊆ ⋃ i ∈ good, R '' convexHull ℝ (C i : Set W) := by
    refine hreg.trans (closure_minimal ?_
      (good.finite_toSet.isClosed_biUnion fun i _ => hcl i))
    have hbad : interior (⋃ i ∈ T \ good, R '' convexHull ℝ (C i : Set W)) = ∅ :=
      interior_biUnion_eq_empty _ fun i hi => ⟨hcl i, not_nonempty_iff_eq_empty.1 fun h =>
        (Finset.mem_sdiff.1 hi).2 (Finset.mem_filter.2 ⟨(Finset.mem_sdiff.1 hi).1, h⟩)⟩
    intro z hz
    by_contra hzg
    have hopen : IsOpen (interior X \ ⋃ i ∈ good, R '' convexHull ℝ (C i : Set W)) :=
      isOpen_interior.sdiff (good.finite_toSet.isClosed_biUnion fun i _ => hcl i)
    have hsub : interior X \ ⋃ i ∈ good, R '' convexHull ℝ (C i : Set W) ⊆
        ⋃ i ∈ T \ good, R '' convexHull ℝ (C i : Set W) := fun w hw => by
      have hwX := interior_subset hw.1
      rw [hX, image_iUnion₂] at hwX
      obtain ⟨i, hi, hwi⟩ := mem_iUnion₂.1 hwX
      exact mem_iUnion₂.2 ⟨i, Finset.mem_sdiff.2 ⟨hi, fun hg =>
        hw.2 (mem_iUnion₂.2 ⟨i, hg, hwi⟩)⟩, hwi⟩
    exact (hbad ▸ hopen.subset_interior_iff.2 hsub ⟨hz, hzg⟩ : z ∈ (∅ : Set _)).elim
  have hB : ∀ i, ∃ B : EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] W,
      i ∈ good → LeftInvOn B R (convexHull ℝ (C i : Set W)) := fun i => by
    by_cases hi : i ∈ good
    · obtain ⟨B, hB⟩ := exists_affine_leftInverse (convex_convexHull ℝ _) R.toAffineMap
        (injOn_convexHull_of_interior R (hC i (Finset.mem_filter.1 hi).1)
          (Finset.mem_filter.1 hi).2)
      exact ⟨B, fun _ => hB⟩
    · exact ⟨AffineMap.const ℝ _ 0, fun h => absurd h hi⟩
  choose B hB using hB
  let e : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun z =>
    if h : ∃ i ∈ good, z ∈ R '' convexHull ℝ (C i : Set W) then M (B h.choose z) else 0
  have hspec : ∀ z ∈ X, ∃ i ∈ good, ∃ y ∈ convexHull ℝ (C i : Set W),
      R y = z ∧ B i z = y ∧ e z = M (B i z) := fun z hz => by
    have h : ∃ i ∈ good, z ∈ R '' convexHull ℝ (C i : Set W) := by
      simpa using mem_iUnion₂.1 (hcover hz)
    obtain ⟨hi, y, hy, hyz⟩ := h.choose_spec
    exact ⟨_, hi, y, hy, hyz, hyz ▸ hB _ hi hy, dif_pos h⟩
  refine ⟨e, ⟨fun j => M.toAffineMap.comp (B (T.equivFin.symm j).1), fun z hz => ?_⟩,
    fun z hz => ?_⟩
  · obtain ⟨i, hi, y, -, -, -, he⟩ := hspec z hz
    exact ⟨T.equivFin ⟨i, (Finset.mem_filter.1 hi).1⟩, by simpa using he⟩
  · obtain ⟨i, hi, y, hy, hyz, hBy, he⟩ := hspec z hz
    exact ⟨y, mem_iUnion₂.2 ⟨i, (Finset.mem_filter.1 hi).1, hy⟩, hyz, by rw [he, hBy]⟩

/-- The space of a list is the union of the hulls of its tetrahedra. -/
theorem tetrahedraSpace_eq_biUnion {c : ℕ × List (List ℕ)} :
    Manifold3.tetrahedraSpace c = ⋃ l ∈ (tetraList c).toFinset,
      convexHull ℝ ((({v | (v : ℕ) ∈ l} : Finset (Fin (c.1 + 1))).image
        fun v => Pi.single v (1 : ℝ) : Finset (Fin (c.1 + 1) → ℝ)) : Set (Fin (c.1 + 1) → ℝ)) := by
  classical
  ext y
  simp only [mem_iUnion, Finset.coe_image]
  constructor
  · intro hy
    obtain ⟨k, hk, hy1, hy0⟩ := NormalSurfaces.Conjugacy.mem_tetrahedraSpace.1 hy
    refine ⟨sortLabels c.1 k, List.mem_toFinset.2 (mem_tetraList.2 ⟨k, hk, rfl⟩), ?_⟩
    have hsupp : ∀ v, y v ≠ 0 →
        v ∈ ({v | (v : ℕ) ∈ sortLabels c.1 k} : Finset (Fin (c.1 + 1))) := fun v hv =>
      Finset.mem_filter.2 ⟨Finset.mem_univ v, mem_sortLabels.2
        ⟨Nat.lt_succ_iff.1 v.isLt, by_contra fun hm => hv (hy0 v hm)⟩⟩
    rw [show y = ∑ v ∈ ({v | (v : ℕ) ∈ sortLabels c.1 k} : Finset (Fin (c.1 + 1))),
        y v • (Pi.single v 1 : Fin (c.1 + 1) → ℝ) by
      conv_lhs => rw [pi_eq_sum_univ' y]
      refine (Finset.sum_subset (Finset.subset_univ _) fun v _ hv => ?_).symm
      rw [not_not.1 fun hv' => hv (hsupp v hv'), zero_smul]]
    refine (convex_convexHull ℝ _).sum_mem (fun v _ => hy1.1 v) ?_ fun v hv =>
      subset_convexHull ℝ _ ⟨v, hv, rfl⟩
    rw [← hy1.2]
    exact Finset.sum_subset (Finset.subset_univ _) fun v _ hv => not_not.1 fun hv' =>
      hv (hsupp v hv')
  · rintro ⟨l, hl, hy⟩
    obtain ⟨k, hk, rfl⟩ := mem_tetraList.1 (List.mem_toFinset.1 hl)
    refine NormalSurfaces.Conjugacy.mem_tetrahedraSpace.2 ⟨k, hk, ?_⟩
    have hC : Convex ℝ {z : Fin (c.1 + 1) → ℝ | ∀ v : Fin (c.1 + 1), (v : ℕ) ∉ k → z v = 0} :=
      fun a ha b hb r s _ _ _ v hv => by simp [ha v hv, hb v hv]
    refine convexHull_min ?_ ((convex_stdSimplex ℝ _).inter hC) hy
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨single_mem_stdSimplex ℝ v, fun u hu => Pi.single_eq_of_ne (M := fun _ => ℝ)
      (fun e : u = v => hu (e.symm ▸ (mem_sortLabels.1 (Finset.mem_filter.1 hv).2).2)) _⟩

/-- **A cut from a map back.**  If a map back identifies nothing off a set `D`, the new frontier
lies over `D` and the old one, `G` is one to one there, agrees with `g` on the frontier and puts
exactly the frontier into `B`, and the new map of the frontier followed by the gluing reads `G`
after the map back, this is a cut. -/
theorem isCutOver_of_frontier {W : Type*} {K : ℕ} {X X₁ D : Set (EuclideanSpace ℝ (Fin 3))}
    {q : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hpoly : IsPolyhedronWith K X₁) (hpieces : HasPiecesOn K q X₁) (hc : ContinuousOn q X₁)
    (hmaps : MapsTo q X₁ X)
    (hsec : ∃ e, HasPiecesOn K e X ∧ MapsTo e X X₁ ∧ ∀ z ∈ X, q (e z) = z)
    (hfr : frontier X₁ = X₁ ∩ q ⁻¹' (frontier X ∪ D)) (hinj : InjOn q (X₁ \ q ⁻¹' D))
    {g g₁ G : EuclideanSpace ℝ (Fin 3) → W} {p : W → W} {B : Set W}
    (hG : InjOn G (frontier X ∪ D)) (hGg : EqOn G g (frontier X))
    (hGB : ∀ z ∈ frontier X ∪ D, G z ∈ B ↔ z ∈ frontier X)
    (hg₁ : EqOn (p ∘ g₁) (G ∘ q) (frontier X₁)) : IsCutOver K B p X g X₁ g₁ q := by
  have hmem : ∀ a ∈ frontier X₁, q a ∈ frontier X ∪ D := fun a ha =>
    ((Set.ext_iff.1 hfr a).1 ha).2
  have heq : ∀ a ∈ frontier X₁, p (g₁ a) = G (q a) := fun a ha => hg₁ ha
  have hback : ∀ a ∈ X₁, q a ∈ frontier X ∪ D → a ∈ frontier X₁ :=
    fun a ha hqa => (Set.ext_iff.1 hfr a).2 ⟨ha, hqa⟩
  refine ⟨hpoly, hpieces, hc, hmaps, fun a ha b hb => ⟨fun he => ?_, ?_⟩,
    fun a ha hqa => hback a ha (Or.inl hqa), fun a ha => ?_, fun a ha hqa => ?_, hsec⟩
  · by_cases hU : q a ∈ D
    · have ha' := hback a ha (Or.inr hU)
      have hb' := hback b hb (Or.inr (he ▸ hU))
      exact Or.inr ⟨ha', hb', by rw [heq a ha', heq b hb', he]⟩
    · exact Or.inl (hinj ⟨ha, hU⟩ ⟨hb, show q b ∉ _ from he ▸ hU⟩ he)
  · rintro (rfl | ⟨ha', hb', he⟩)
    · rfl
    · rw [heq a ha', heq b hb'] at he
      exact hG (hmem a ha') (hmem b hb') he
  · rw [heq a ha]
    exact (hGB _ (hmem a ha)).symm
  · rw [heq a ha]
    exact (hGg hqa).symm

variable {τ : Type} {x : τ × Fin 10 → ℕ}

/-- Every disc of the numbers is somewhere. -/
theorem exists_discLevel_eq (hx : IsDiscNumbers x) (t : τ) (k : Fin 7) {a : ℝ} (ha : 0 ≤ a)
    (ha' : a ≤ (x (t, k.castLE (by norm_num)) : ℝ) + 1) :
    ∃ y : stdSimplex ℝ (Fin 4), discLevel x t k y = a := by
  have hs := hx.isFlatCoordinates.isLevelSplit (t, false) k
  obtain ⟨⟨b, hb⟩, c, hc⟩ :=
    (by decide : ∀ k : Fin 7, (∃ b, b ∈ separatedCorners k) ∧ ∃ c, c ∉ separatedCorners k) k
  have hb0 : discWeight x t k b ≤ 0 := hs.nonpos b hb
  have hc0 : (x (t, k.castLE (by norm_num)) : ℝ) + 1 ≤ discWeight x t k c := hs.le c hc
  let γ : unitInterval → stdSimplex ℝ (Fin 4) := fun s =>
    ⟨(1 - (s : ℝ)) • (Pi.single b 1 : Fin 4 → ℝ) + (s : ℝ) • (Pi.single c 1 : Fin 4 → ℝ),
      (convex_stdSimplex ℝ _) (single_mem_stdSimplex ℝ b) (single_mem_stdSimplex ℝ c)
        (sub_nonneg.2 s.2.2) s.2.1 (sub_add_cancel 1 _)⟩
  have hbne : b ≠ c := fun e => hc (e ▸ hb)
  have hval : ∀ s : unitInterval, discLevel x t k (γ s) =
      (1 - (s : ℝ)) * discWeight x t k b + (s : ℝ) * discWeight x t k c := fun s => by
    rw [discLevel_eq_sum]
    change ∑ i, (((1 - (s : ℝ)) • (Pi.single b 1 : Fin 4 → ℝ) +
      (s : ℝ) • (Pi.single c 1 : Fin 4 → ℝ) : Fin 4 → ℝ)) i *
      discWeight x t k i = _
    simp [Pi.single_apply, add_mul, Finset.sum_add_distrib, ite_mul]
  have hd : 0 < discWeight x t k c - discWeight x t k b := by
    have : (0 : ℝ) ≤ x (t, k.castLE (by norm_num)) := Nat.cast_nonneg _
    linarith
  refine ⟨γ ⟨(a - discWeight x t k b) / (discWeight x t k c - discWeight x t k b),
    div_nonneg (by linarith) hd.le, (div_le_one hd).2 (by linarith)⟩, ?_⟩
  rw [hval]
  field_simp
  ring

/-- The closed bands of width one quarter are the closures of the open ones. -/
theorem flatBand_subset_closure (hx : IsDiscNumbers x) (t : τ) :
    flatBand x t {r | |r| ≤ 1 / 4} ⊆ closure (flatBand x t {r | |r| < 1 / 4}) := by
  rintro y ⟨k, j, hj, hr⟩
  obtain ⟨y₀, hy₀⟩ := exists_discLevel_eq hx t k (a := (j : ℝ) + 1) (by positivity)
    (by exact_mod_cast Nat.succ_le_succ hj.le)
  let γ : unitInterval → stdSimplex ℝ (Fin 4) := fun s =>
    ⟨(1 - (s : ℝ)) • (y : Fin 4 → ℝ) + (s : ℝ) • (y₀ : Fin 4 → ℝ),
      (convex_stdSimplex ℝ _) y.2 y₀.2 (sub_nonneg.2 s.2.2) s.2.1 (sub_add_cancel 1 _)⟩
  have hγ : Continuous γ := Continuous.subtype_mk (by fun_prop) _
  have hlev : ∀ s : unitInterval,
      discLevel x t k (γ s) - (j + 1) = (1 - (s : ℝ)) * (discLevel x t k y - (j + 1)) := fun s => by
    have h : discLevel x t k (γ s) =
        (1 - (s : ℝ)) * discLevel x t k y + (s : ℝ) * discLevel x t k y₀ := by
      simp only [discLevel_eq_sum]
      change ∑ i, ((1 - (s : ℝ)) • (y : Fin 4 → ℝ) + (s : ℝ) • (y₀ : Fin 4 → ℝ)) i *
        discWeight x t k i = _
      simp [add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
    rw [h, hy₀]
    ring
  have h0 : y = γ 0 := Subtype.ext (by simp [γ]; rfl)
  rw [h0]
  refine closure_mono ?_ (image_closure_subset_closure_image hγ
    (mem_image_of_mem γ (show (0 : unitInterval) ∈ closure {s : unitInterval | 0 < s} from ?_)))
  · rintro _ ⟨s, hs, rfl⟩
    refine ⟨k, j, hj, ?_⟩
    rw [mem_ofPred_eq, hlev, abs_mul, abs_of_nonneg (sub_nonneg.2 s.2.2)]
    have hs' : (0 : ℝ) < s := hs
    rcases (abs_nonneg (discLevel x t k y - (j + 1))).eq_or_lt with h | h
    · rw [← h]
      norm_num
    · calc (1 - (s : ℝ)) * |discLevel x t k y - (j + 1)| < |discLevel x t k y - (j + 1)| :=
            mul_lt_of_lt_one_left h (by linarith)
        _ ≤ 1 / 4 := hr
  · rw [show {s : unitInterval | 0 < s} = Ioi 0 from rfl, closure_Ioi' ⟨1, zero_lt_one⟩]
    exact self_mem_Ici

section Cut

variable {d : ℕ × List (List ℕ)} {x : Fin (tetraList d).length × Fin 10 → ℕ}
  {V : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1)} {w : ℕ}
  {P : (Fin (d.1 + 1) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)}
  {X : Set (EuclideanSpace ℝ (Fin 3))}

/-- The closed bands of width one quarter are compact. -/
theorem isCompact_placedBand_le : IsCompact (placedBand V x {r | |r| ≤ 1 / 4}) := by
  refine isCompact_iUnion fun t => IsCompact.image ?_
    ((placeMap V t).continuous_of_finiteDimensional.comp continuous_subtype_val)
  refine IsClosed.isCompact ?_
  rw [show flatBand x t {r | |r| ≤ 1 / 4} =
    ⋃ (k : Fin 7) (j : Fin (x (t, k.castLE (by norm_num)))),
      {p : stdSimplex ℝ (Fin 4) | |discLevel x t k p - ((j : ℕ) + 1)| ≤ 1 / 4} from ext fun p =>
    ⟨fun ⟨k, j, hj, hr⟩ => mem_iUnion₂.2 ⟨k, ⟨j, hj⟩, hr⟩, fun hp => by
      obtain ⟨k, j, hr⟩ := mem_iUnion₂.1 hp
      exact ⟨k, j, j.isLt, hr⟩⟩]
  exact isClosed_iUnion_of_finite fun k => isClosed_iUnion_of_finite fun j =>
    isClosed_le (((by simp only [discLevel_eq_sum]; exact continuous_finsetSum _ fun b _ =>
      ((continuous_apply b).comp continuous_subtype_val).mul continuous_const :
      Continuous fun p : stdSimplex ℝ (Fin 4) => discLevel x t k p)).sub continuous_const).abs
      continuous_const

variable
  (hV : ∀ (t : Fin (tetraList d).length) (b : Fin 4), cornerLabel (tetraList d) t b = V t b)
  (h : IsLabelledNumbers V x) (hw : ∀ t, ∑ k : Fin 10, x (t, k) ≤ w)
  (hP : InjOn P (⋃ t, placeMap V t '' stdSimplex ℝ (Fin 4)))
  (hX : P '' (⋃ t, placeMap V t '' stdSimplex ℝ (Fin 4)) = X)
  (hreg : X ⊆ closure (interior X))
  (hfront : ∀ u ∈ ⋃ t, placeMap V t '' stdSimplex ℝ (Fin 4),
    ∀ v ∈ ⋃ t, placeMap V t '' stdSimplex ℝ (Fin 4),
      (∀ i, u i = 0 → v i = 0) → P u ∈ frontier X → P v ∈ frontier X)
include hV h hw hP hX hreg hfront

omit hV hw in
/-- **The cut piece of a list.**  A list placed on what the open bands about discs leave, with a
linear map of weights closing the bands, gives a piece of space and a map back: the map keeps the
old simplices, is two to one over the discs and one to one elsewhere, the new frontier lies over
the discs and the old one, and the piece misses the discs and fills the old one near the other
points. -/
theorem exists_cut_map {K : ℕ} {d' : ℕ × List (List ℕ)}
    {L Q : (Fin (d'.1 + 1) → ℝ) →ₗ[ℝ] (Fin (d.1 + 1) → ℝ)}
    (hd' : Manifold3.IsTetrahedronList d') (hlen : (tetraList d').length ≤ K)
    (hL : InjOn L (Manifold3.tetrahedraSpace d'))
    (himage : L '' Manifold3.tetrahedraSpace d' = cutComplement V x)
    (hQmaps : MapsTo Q (Manifold3.tetrahedraSpace d') (⋃ t, placeMap V t '' stdSimplex ℝ (Fin 4)))
    (hQsurj : SurjOn Q (Manifold3.tetrahedraSpace d') (⋃ t, placeMap V t '' stdSimplex ℝ (Fin 4)))
    (hQinj : InjOn Q (Manifold3.tetrahedraSpace d' \ Q ⁻¹' placedBand V x {0}))
    (hQtwo : ∀ z ∈ placedBand V x {0}, (Manifold3.tetrahedraSpace d' ∩ Q ⁻¹' {z}).ncard = 2)
    (hQzero : ∀ y ∈ Manifold3.tetrahedraSpace d', ∀ i, Q y i = 0 ↔ L y i = 0)
    (hQband : ∀ y ∈ Manifold3.tetrahedraSpace d',
      Q y ∈ placedBand V x {0} ↔ L y ∈ placedBand V x {r | |r| ≤ 1 / 4}) :
    ∃ q : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      (∀ y ∈ Manifold3.tetrahedraSpace d', q (P (L y)) = P (Q y)) ∧
      IsPolyhedronWith K ((P ∘ L) '' Manifold3.tetrahedraSpace d') ∧
      HasPiecesOn K q ((P ∘ L) '' Manifold3.tetrahedraSpace d') ∧
      ContinuousOn q ((P ∘ L) '' Manifold3.tetrahedraSpace d') ∧
      MapsTo q ((P ∘ L) '' Manifold3.tetrahedraSpace d') X ∧
      (∃ e, HasPiecesOn K e X ∧ MapsTo e X ((P ∘ L) '' Manifold3.tetrahedraSpace d') ∧
        ∀ z ∈ X, q (e z) = z) ∧
      frontier ((P ∘ L) '' Manifold3.tetrahedraSpace d') =
        (P ∘ L) '' Manifold3.tetrahedraSpace d' ∩
          q ⁻¹' (frontier X ∪ P '' placedBand V x {0}) ∧
      InjOn q (((P ∘ L) '' Manifold3.tetrahedraSpace d') \ q ⁻¹' (P '' placedBand V x {0})) ∧
      (∀ z ∈ P '' placedBand V x {0},
        ((P ∘ L) '' Manifold3.tetrahedraSpace d' ∩ q ⁻¹' {z}).ncard = 2) ∧
      (∀ a ∈ (P ∘ L) '' Manifold3.tetrahedraSpace d', q a ∉ P '' placedBand V x {0} →
        (P ∘ L) '' Manifold3.tetrahedraSpace d' ∈ nhdsWithin a X) ∧
      Disjoint ((P ∘ L) '' Manifold3.tetrahedraSpace d') (P '' placedBand V x {0}) := by
  classical
  set S := ⋃ t, placeMap V t '' stdSimplex ℝ (Fin 4) with hS
  set R : Set ℝ → Set (Fin (d.1 + 1) → ℝ) := placedBand V x
  have hRS : ∀ A, R A ⊆ S := fun A z hz => by
    obtain ⟨t, y, -, rfl⟩ := mem_iUnion.1 hz
    exact mem_iUnion.2 ⟨t, _, y.2, rfl⟩
  obtain ⟨hneg, hsmall, hneg', hsmall'⟩ := band_symm_small (c := 1 / 4) (by norm_num)
  -- what the open bands leave
  have hcut : ∀ z, z ∈ cutComplement V x ↔ z ∈ S ∧ z ∉ R {r | |r| < 1 / 4} := by
    intro z
    constructor
    · intro hz
      obtain ⟨t, y, hy, rfl⟩ := mem_iUnion.1 hz
      refine ⟨mem_iUnion.2 ⟨t, _, y.2, rfl⟩, fun hb => ?_⟩
      obtain ⟨u, y', hy', he⟩ := mem_iUnion.1 hb
      exact hy ((h.mem_flatBand_iff hneg hsmall (t := u) (u := t) (y := y') (y' := y) he).2 hy')
    · rintro ⟨hz, hb⟩
      obtain ⟨t, y, hy, rfl⟩ := mem_iUnion.1 hz
      exact mem_iUnion.2 ⟨t, ⟨y, hy⟩, fun hy' => hb (mem_iUnion.2 ⟨t, ⟨y, hy⟩, hy', rfl⟩), rfl⟩
  have hcutS : cutComplement V x ⊆ S := fun z hz => ((hcut z).1 hz).1
  have hLimg : ∀ y ∈ Manifold3.tetrahedraSpace d', L y ∈ cutComplement V x :=
    fun y hy => himage ▸ mem_image_of_mem L hy
  have hLinj : InjOn (P ∘ L) (Manifold3.tetrahedraSpace d') := fun y hy y' hy' he =>
    hL hy hy' (hP (hcutS (hLimg y hy)) (hcutS (hLimg y' hy')) he)
  set X₁ := (P ∘ L) '' (Manifold3.tetrahedraSpace d') with hX₁
  have hX₁cut : X₁ = P '' cutComplement V x := by rw [hX₁, image_comp, himage]
  have hX₁X : X₁ ⊆ X := by
    rw [hX₁cut, ← hX]
    exact image_mono hcutS
  -- the inverse of the chart and the map back
  set g := Function.invFunOn (P ∘ L) (Manifold3.tetrahedraSpace d')
  have hg : LeftInvOn g (P ∘ L) (Manifold3.tetrahedraSpace d') := hLinj.leftInvOn_invFunOn
  let q : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun a => P (Q (g a))
  have hq : ∀ y ∈ Manifold3.tetrahedraSpace d', q (P (L y)) = P (Q y) := fun y hy =>
    congrArg (fun y => P (Q y)) (hg hy)
  let T := (tetraList d').toFinset
  let C : List ℕ → Finset (Fin (d'.1 + 1) → ℝ) := fun l =>
    ({v | (v : ℕ) ∈ l} : Finset (Fin (d'.1 + 1))).image fun v => Pi.single v (1 : ℝ)
  have hspace : Manifold3.tetrahedraSpace d' =
      ⋃ l ∈ T, convexHull ℝ (C l : Set (Fin (d'.1 + 1) → ℝ)) :=
    tetrahedraSpace_eq_biUnion
  have hT : T.card ≤ K :=
    (List.toFinset_card_le _).trans hlen
  have hC : ∀ l ∈ T, (C l).Nonempty ∧ (C l).card ≤ 4 := by
    intro l hl
    obtain ⟨k, hk, rfl⟩ := mem_tetraList.1 (List.mem_toFinset.1 hl)
    obtain ⟨hk4, -, hkv⟩ := hd' k hk
    refine ⟨Finset.Nonempty.image ?_ _, Finset.card_image_le.trans ?_⟩
    · obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil k (by rintro rfl; simp at hk4)
      exact ⟨⟨v, Nat.lt_succ_iff.2 (hkv v hv).2⟩, Finset.mem_filter.2
        ⟨Finset.mem_univ _, mem_sortLabels.2 ⟨(hkv v hv).2, hv⟩⟩⟩
    · refine le_trans ?_ hk4.le
      refine (Finset.card_le_card_of_injOn (fun v : Fin (d'.1 + 1) => (v : ℕ)) (fun v hv => ?_)
        Fin.val_injective.injOn).trans k.toFinset_card_le
      exact List.mem_toFinset.2 (mem_sortLabels.1 (Finset.mem_filter.1 hv).2).2
  have hsp : IsCompact (Manifold3.tetrahedraSpace d') := by
    rw [hspace]
    exact T.finite_toSet.isCompact_biUnion fun l _ => (C l).finite_toSet.isCompact_convexHull ℝ
  have hX₁c : IsCompact X₁ :=
    hsp.image ((P.comp L).continuous_of_finiteDimensional)
  have hgpieces : HasPiecesOn T.card g X₁ := by
    have hB : ∀ l : T, ∃ B : EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] (Fin (d'.1 + 1) → ℝ),
        ∀ y ∈ convexHull ℝ (C l.1 : Set (Fin (d'.1 + 1) → ℝ)), B (P (L y)) = y := fun l =>
      exists_affine_leftInverse (convex_convexHull ℝ _) (P.comp L).toAffineMap
        (hLinj.mono (hspace ▸ subset_biUnion_of_mem
          (u := fun l => convexHull ℝ (C l : Set (Fin (d'.1 + 1) → ℝ))) l.2))
    choose B hB using hB
    refine ⟨fun j => B (T.equivFin.symm j), ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨l, hl, hyl⟩ := mem_iUnion₂.1 (hspace.subset hy)
    exact ⟨T.equivFin ⟨l, hl⟩, by
      simp only [Equiv.symm_apply_apply, comp_apply]
      rw [hB ⟨l, hl⟩ y hyl]
      exact hg hy⟩
  have hgc : ContinuousOn g X₁ := by
    rw [continuousOn_iff_isClosed]
    intro A hA
    refine ⟨(P ∘ L) '' ((Manifold3.tetrahedraSpace d') ∩ A), ((hsp.inter_right hA).image
      ((P.comp L).continuous_of_finiteDimensional)).isClosed, ?_⟩
    ext a
    constructor
    · rintro ⟨haA, y, hy, rfl⟩
      exact ⟨⟨y, ⟨hy, by rwa [mem_preimage, hg hy] at haA⟩, rfl⟩, y, hy, rfl⟩
    · rintro ⟨⟨y, ⟨hy, hyA⟩, rfl⟩, ha⟩
      exact ⟨by rw [mem_preimage, hg hy]; exact hyA, ha⟩
  -- the frontier
  have hB0 : ∀ y ∈ Manifold3.tetrahedraSpace d', q (P (L y)) ∈ P '' R {0} ↔
      L y ∈ R {r | |r| ≤ 1 / 4} := fun y hy => by
    rw [hq y hy, hP.mem_image_iff (hRS _) (hQmaps hy)]
    exact hQband y hy
  have hfr : ∀ y ∈ Manifold3.tetrahedraSpace d', P (L y) ∈ frontier X ↔
      P (Q y) ∈ frontier X := fun y hy =>
    ⟨hfront _ (hcutS (hLimg y hy)) _ (hQmaps hy) fun i hi => (hQzero y hy i).2 hi,
      hfront _ (hQmaps hy) _ (hcutS (hLimg y hy)) fun i hi => (hQzero y hy i).1 hi⟩
  have hbandClosed : IsClosed (P '' R {r | |r| ≤ 1 / 4}) :=
    (isCompact_placedBand_le.image P.continuous_of_finiteDimensional).isClosed
  have hfrontier : frontier X₁ = X₁ ∩ q ⁻¹' (frontier X ∪ P '' R {0}) := by
    rw [hX₁c.isClosed.frontier_eq]
    ext a
    refine and_congr_right fun ha => ?_
    obtain ⟨y, hy, rfl⟩ := ha
    rw [mem_preimage, mem_union, comp_apply, hB0 y hy, hq y hy, ← hfr y hy]
    constructor
    · intro hni
      by_contra hcon
      rw [not_or] at hcon
      refine hni (mem_interior.2 ⟨interior X ∩ (P '' R {r | |r| ≤ 1 / 4})ᶜ, ?_,
        isOpen_interior.inter hbandClosed.isOpen_compl, ?_, ?_⟩)
      · rintro b ⟨hb, hbn⟩
        obtain ⟨z, hz, rfl⟩ := hX ▸ interior_subset hb
        rw [hX₁cut]
        refine ⟨z, (hcut z).2 ⟨hz, fun hzb => hbn ⟨z, ?_, rfl⟩⟩, rfl⟩
        obtain ⟨t, y, ⟨k, j, hj, hr⟩, rfl⟩ := mem_iUnion.1 hzb
        exact mem_iUnion.2 ⟨t, y, ⟨k, j, hj, le_of_lt (show |_| < (1 : ℝ) / 4 from hr)⟩, rfl⟩
      · have hmem : P (L y) ∈ X := hX₁X ⟨y, hy, rfl⟩
        exact by_contra fun hni => hcon.1 ⟨subset_closure hmem, hni⟩
      · rintro ⟨z, hz, he⟩
        exact hcon.2 (hP (hRS _ hz) (hcutS (hLimg y hy)) he ▸ hz)
    · rintro (hfr' | hband) hint
      · exact hfr'.2 (interior_mono hX₁X hint)
      · obtain ⟨t, z, hz, he⟩ := mem_iUnion.1 hband
        obtain ⟨O, hOsub, hO, haO⟩ := mem_interior.1 hint
        have hcont : Continuous fun z : stdSimplex ℝ (Fin 4) => P (placeMap V t z) :=
          (P.continuous_of_finiteDimensional.comp
            (placeMap V t).continuous_of_finiteDimensional).comp continuous_subtype_val
        obtain ⟨z', hz'O, hz'⟩ := mem_closure_iff.1 (flatBand_subset_closure h.numbers t hz) _
          (hO.preimage hcont) (by
          show P (placeMap V t z) ∈ O
          simp only at he
          rw [he]
          exact haO)
        have hz'1 := hOsub (mem_preimage.1 hz'O)
        rw [hX₁cut] at hz'1
        obtain ⟨u, hu, hue⟩ := hz'1
        have hS' : placeMap V t z' ∈ S := mem_iUnion.2 ⟨t, _, z'.2, rfl⟩
        rw [hP (hcutS hu) hS' hue] at hu
        exact ((hcut _).1 hu).2 (mem_iUnion.2 ⟨t, z', hz', rfl⟩)
  -- the section
  obtain ⟨e, he, hes⟩ := exists_section T (fun l hl => (hC l hl).2) (P.comp Q) (P.comp L)
    (X := X) (by
      rw [← hspace, ← hX]
      refine subset_antisymm ?_ ?_
      · rintro _ ⟨z, hz, rfl⟩
        obtain ⟨y, hy, rfl⟩ := hQsurj hz
        exact ⟨y, hy, rfl⟩
      · rintro _ ⟨y, hy, rfl⟩
        exact ⟨Q y, hQmaps hy, rfl⟩) hreg
  refine ⟨q, hq, ?_, ?_, ?_, ?_, ⟨e, he.mono hT, ?_, ?_⟩, hfrontier, ?_, ?_, fun a ha hqa => ?_,
    ?_⟩
  · have hf : ∀ l : T, ∃ f : Fin 4 → EuclideanSpace ℝ (Fin 3),
        range f = ((C l.1).image (P.comp L) : Finset _) := fun l =>
      exists_range_eq_of_card_le_four ((hC l.1 l.2).1.image _)
        (Finset.card_image_le.trans (hC l.1 l.2).2)
    choose f hf using hf
    refine ⟨T.card, hT, fun i => f (T.equivFin.symm i), ?_⟩
    simp only [hf, Finset.coe_image, ← LinearMap.image_convexHull]
    rw [hX₁, hspace, image_iUnion₂]
    refine subset_antisymm (iUnion₂_subset fun l hl => ?_) (iUnion_subset fun i =>
      subset_iUnion₂_of_subset _ (T.equivFin.symm i).2 subset_rfl)
    exact subset_iUnion_of_subset (T.equivFin ⟨l, hl⟩) (by simp)
  · exact ((hasPiecesOn_affine (P.comp Q).toAffineMap univ).comp hgpieces
      (mapsTo_univ _ _)).mono (by simpa using hT)
  · exact (P.comp Q).continuous_of_finiteDimensional.comp_continuousOn hgc
  · rintro _ ⟨y, hy, rfl⟩
    rw [comp_apply, hq y hy, ← hX]
    exact ⟨Q y, hQmaps hy, rfl⟩
  · intro z hz
    obtain ⟨y, hy, -, hye⟩ := hes z hz
    exact ⟨y, hspace ▸ hy, hye.symm⟩
  · intro z hz
    obtain ⟨y, hy, hyz, hye⟩ := hes z hz
    rw [hye, LinearMap.comp_apply, hq y (hspace ▸ hy)]
    exact hyz
  · rintro _ ⟨⟨y, hy, rfl⟩, hn⟩ _ ⟨⟨y', hy', rfl⟩, hn'⟩ he
    simp only [comp_apply, mem_preimage, hq y hy, hq y' hy'] at hn hn' he ⊢
    rw [hQinj ⟨hy, fun hb => hn (mem_image_of_mem P hb)⟩
      ⟨hy', fun hb => hn' (mem_image_of_mem P hb)⟩ (hP (hQmaps hy) (hQmaps hy') he)]
  · rintro _ ⟨z, hz, rfl⟩
    rw [← hQtwo z hz, ← InjOn.ncard_image (hLinj.mono inter_subset_left :
      InjOn (P ∘ L) ((Manifold3.tetrahedraSpace d') ∩ Q ⁻¹' {z}))]
    congr 1
    ext a
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, ha⟩
      rw [mem_preimage, mem_singleton_iff, comp_apply, hq y hy] at ha
      exact ⟨y, ⟨hy, hP (hQmaps hy) (hRS _ hz) ha⟩, rfl⟩
    · rintro ⟨y, ⟨hy, hye⟩, rfl⟩
      refine ⟨⟨y, hy, rfl⟩, ?_⟩
      rw [mem_preimage, mem_singleton_iff, comp_apply, hq y hy]
      exact congrArg P hye
  · obtain ⟨y, hy, rfl⟩ := ha
    refine mem_nhdsWithin.2 ⟨(P '' R {r | |r| ≤ 1 / 4})ᶜ, hbandClosed.isOpen_compl, ?_, ?_⟩
    · rintro ⟨z, hz, he'⟩
      exact hqa ((hB0 y hy).2 (hP (hRS _ hz) (hcutS (hLimg y hy)) he' ▸ hz))
    · rintro b ⟨hb, hbX⟩
      obtain ⟨z, hz, rfl⟩ := hX ▸ hbX
      rw [hX₁cut]
      refine ⟨z, (hcut z).2 ⟨hz, fun hzb => hb ⟨z, ?_, rfl⟩⟩, rfl⟩
      obtain ⟨t, y', ⟨k, j, hj, hr⟩, rfl⟩ := mem_iUnion.1 hzb
      exact mem_iUnion.2 ⟨t, y', ⟨k, j, hj, le_of_lt (show |_| < (1 : ℝ) / 4 from hr)⟩, rfl⟩
  · rw [hX₁cut]
    refine disjoint_left.2 ?_
    rintro _ ⟨z, hz, rfl⟩ ⟨u, hu, he'⟩
    refine ((hcut z).1 hz).2 ?_
    obtain ⟨t, y, ⟨k, j, hj, hr⟩, hyz⟩ := mem_iUnion.1 (hP (hRS _ hu) (hcutS hz) he' ▸ hu)
    exact mem_iUnion.2 ⟨t, y, ⟨k, j, hj, show |_| < (1 : ℝ) / 4 by
      rw [mem_singleton_iff.1 hr]; norm_num⟩, hyz⟩

/-- **The cut piece.**  The discs of numbers of weight at most `w` on `t` tetrahedra of a piece of
space leave a piece of at most `1400 t (w + 1) ^ 7` simplices, and a map back with as many pieces
closes the bands.  It keeps the old simplices, is two to one over the discs and one to one
elsewhere, it is one to one near every point, the new frontier lies over the discs and the old
one, and the cut piece misses the discs and fills the old one near the other points. -/
theorem exists_cut :
    ∃ (X₁ : Set (EuclideanSpace ℝ (Fin 3)))
      (q : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
      IsPolyhedronWith (1400 * ((tetraList d).length * (w + 1) ^ 7)) X₁ ∧
      HasPiecesOn (1400 * ((tetraList d).length * (w + 1) ^ 7)) q X₁ ∧
      ContinuousOn q X₁ ∧ MapsTo q X₁ X ∧
      (∃ e, HasPiecesOn (1400 * ((tetraList d).length * (w + 1) ^ 7)) e X ∧ MapsTo e X X₁ ∧
        ∀ z ∈ X, q (e z) = z) ∧
      frontier X₁ = X₁ ∩ q ⁻¹' (frontier X ∪ P '' placedBand V x {0}) ∧
      InjOn q (X₁ \ q ⁻¹' (P '' placedBand V x {0})) ∧
      (∀ z ∈ P '' placedBand V x {0}, (X₁ ∩ q ⁻¹' {z}).ncard = 2) ∧
      (∀ a ∈ X₁, ∃ U, IsOpen U ∧ a ∈ U ∧ InjOn q (U ∩ X₁)) ∧
      (∀ a ∈ X₁, q a ∉ P '' placedBand V x {0} → X₁ ∈ nhdsWithin a X) ∧
      Disjoint X₁ (P '' placedBand V x {0}) ∧
      ∀ a ∈ X₁, ∃ u ∈ ⋃ t, placeMap V t '' stdSimplex ℝ (Fin 4),
        ∃ v ∈ ⋃ t, placeMap V t '' stdSimplex ℝ (Fin 4),
          P u = a ∧ P v = q a ∧ ∀ i, u i = 0 ↔ v i = 0 := by
  classical
  obtain ⟨d', φ, L, Q, hd', hlen, -, hφ, -, -, hQmaps, hQsurj, hQinj, hQtwo, hQzero,
    ⟨ε, hε, hQsep⟩, hQband⟩ :=
    exists_cut_retriangulation hV h hw
  have himage : L '' Manifold3.tetrahedraSpace d' = cutComplement V x := by
    refine subset_antisymm ?_ fun z hz => ⟨_, (φ.symm ⟨z, hz⟩).2, ?_⟩
    · rintro _ ⟨y, hy, rfl⟩
      exact hφ ⟨y, hy⟩ ▸ (φ ⟨y, hy⟩).2
    · rw [← hφ, Homeomorph.apply_symm_apply]
  have hL : InjOn L (Manifold3.tetrahedraSpace d') := fun y hy y' hy' he => congrArg Subtype.val
    (φ.injective (a₁ := ⟨y, hy⟩) (a₂ := ⟨y', hy'⟩) (Subtype.ext (by rw [hφ, hφ]; exact he)))
  have hS : cutComplement V x ⊆ ⋃ t, placeMap V t '' stdSimplex ℝ (Fin 4) :=
    iUnion_mono fun t => by
      rintro _ ⟨y, -, rfl⟩
      exact mem_image_of_mem _ y.2
  have hLS : ∀ y ∈ Manifold3.tetrahedraSpace d', L y ∈ ⋃ t, placeMap V t '' stdSimplex ℝ (Fin 4) :=
    fun y hy => hS (himage ▸ mem_image_of_mem L hy)
  obtain ⟨q, hq, hpoly, hpieces, hc, hmaps, hsec, hfr, hinj, htwo, hnhds, hdisj⟩ :=
    exists_cut_map h hP hX hreg hfront hd' hlen hL himage hQmaps hQsurj hQinj hQtwo
      (fun y hy => hQzero ⟨y, hy⟩) fun y hy => by rw [← hφ ⟨y, hy⟩]; exact (hQband ⟨y, hy⟩).1
  refine ⟨_, q, hpoly, hpieces, hc, hmaps, hsec, hfr, hinj, htwo, ?_, hnhds, hdisj, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    have : CompactSpace (Manifold3.tetrahedraSpace d') := compactSpace_tetrahedraSpace
    refine ⟨(P '' (L '' Manifold3.tetrahedraSpace d' \ Metric.ball (L y) (ε / 2)))ᶜ,
      (((isCompact_iff_compactSpace.2 this).image L.continuous_of_finiteDimensional).diff
        Metric.isOpen_ball |>.image P.continuous_of_finiteDimensional).isClosed.isOpen_compl,
      ?_, ?_⟩
    · rintro ⟨z, ⟨hz, hzb⟩, he⟩
      rw [hP (hS (himage ▸ hz)) (hLS y hy) he] at hzb
      exact hzb (Metric.mem_ball_self (half_pos hε))
    · have hnear : ∀ b ∈ Manifold3.tetrahedraSpace d',
          P (L b) ∉ P '' (L '' Manifold3.tetrahedraSpace d' \ Metric.ball (L y) (ε / 2)) →
            dist (L b) (L y) < ε / 2 := fun b hb h => by
        by_contra hfar
        exact h ⟨_, ⟨mem_image_of_mem L hb, hfar⟩, rfl⟩
      rintro _ ⟨hb, b, hbd, rfl⟩ _ ⟨hc, c, hcd, rfl⟩ he
      simp only [comp_apply, hq b hbd, hq c hcd] at he
      by_contra hne
      have := hQsep b hbd c hcd (hP (hQmaps hbd) (hQmaps hcd) he) fun e => hne (e ▸ rfl)
      linarith [dist_triangle_right (L b) (L c) (L y), hnear b hbd hb, hnear c hcd hc]
  · rintro _ ⟨y, hy, rfl⟩
    exact ⟨L y, hLS y hy, Q y, hQmaps hy, rfl, (hq y hy).symm,
      fun i => ((hQzero ⟨y, hy⟩ i).symm)⟩

end Cut

end LowDimensionalTopology.Tower
