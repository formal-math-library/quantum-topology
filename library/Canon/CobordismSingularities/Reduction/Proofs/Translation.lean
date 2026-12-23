import Canon.CobordismSingularities.Reduction.Proofs.Inclusion

/-!
# Bordisms of the shorter datum up to components

A constant added to a body coordinate that every stratum may use does not change the component of
a bordism.  So a bordism with empty stratum of the greatest codimension lies in the component of
one of the shorter datum, in which the radial coordinate of this codimension, minus any constant,
is the first of these body coordinates.

## Main definitions

* `CobordismSingularities.Reduction.lowerTuple`: a bordism with empty stratum of the greatest
  codimension as one of the shorter datum.

## Main results

* `CobordismSingularities.Reduction.isTuple_translate`: a translated bordism is a bordism.
* `CobordismSingularities.Reduction.π₀_mk_eq_inclusion_lowerTuple`: it lies in the component of
  the bordism of the shorter datum.
-/

open scoped ContDiff
open CategoryTheory Simplicial Opposite Bundle HigherBord HigherCat
open CobordismSingularities.Collar (bulkBody bulkCoord)
open CobordismProgram.Retract (weightTime contDiff_weightTime weightTime_mem_Icc)

noncomputable section

namespace CobordismSingularities.Reduction

variable {n j c m l q : ℕ} {B : Type} {E : B → Type} [∀ b, AddCommGroup (E b)]
  [∀ b, Module ℝ (E b)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin (n - j))) E)]
  {K : Fin n → ℕ} {I : ∀ i : Fin n, IntSimplex (K i) l}
  {G : Fin m → Set (GraphInf (EuclideanSpace ℝ (Fin (n - j))) E n l)}

/-- The triple with `a`, times the time of the weights, added to the coordinate `q`. -/
def translateTriple {X F : Type} {E : X → Type} {d : ℕ} (q : ℕ) (w : Fin (l + 1) → ℝ) (a : ℝ)
    (z : GraphInf F E d l) : GraphInf F E d l :=
  (((Pi.single q (ExtSimplex.stepTime w z.1.1.2.2 * a) + z.1.1.1, z.1.1.2), z.1.2), z.2)

/-- A stratum translated in a coordinate that is no corner coordinate is a stratum. -/
theorem isBundleStratum_translate (h : IsBundleStratum c I G) (hq : c ≤ q) (w : Fin (l + 1) → ℝ)
    (a : ℝ) : IsBundleStratum c I fun β => translateTriple q w a '' G β := by
  obtain ⟨r, σ, hdisj, hσ⟩ := h
  have hr : r ≤ max r (q + 1) := le_max_left _ _
  let b : (Fin (l + 1) → ℝ) → Fin (max r (q + 1)) → ℝ := fun s =>
    Pi.single ⟨q, le_max_right r (q + 1)⟩ (weightTime w s * a)
  have hb : ContDiff ℝ ∞ b := contDiff_pi.2 fun i => by
    by_cases hi : i = ⟨q, le_max_right r (q + 1)⟩
    · subst hi
      simpa [b] using (contDiff_weightTime w).mul contDiff_const
    · simpa [b, Pi.single_eq_of_ne hi] using contDiff_const
  have hsingle : ∀ s : ExtSimplex l, extendZero (max r (q + 1)) (b s.1) =
      Pi.single q (ExtSimplex.stepTime w s * a) := fun s => funext fun i => by
    by_cases hi : i < max r (q + 1)
    · simp only [extendZero, hi, ↓reduceDIte, b, Pi.single_apply, Fin.ext_iff]
      rfl
    · rw [extendZero, dif_neg hi, Pi.single_eq_of_ne (by omega)]
  refine Exists.elim (exists_moved_family (E := E) (c := c) (c' := c) (· < c) σ
    (fun β => (hσ β).1) hdisj (A := fun _ => pad r (max r (q + 1))) (b := b)
    (P := fun s v => Pi.single q (ExtSimplex.stepTime w s * a) + v) (P₀ := fun _ v => v)
    contDiff_const hb (fun _ v v' h => extendZero_injective r ?inj) (fun s v => ?point)
    (fun _ v => extendZero_pad hr v) (fun β => ?bounded) (fun β x hx p hp => ?sym)
    fun β x _ => ?corner) fun τ h => ?main
  case main =>
    obtain ⟨hτd, hτ⟩ := h
    exact ⟨_, τ, hτd, fun β => ⟨(hτ β).1, (hτ β).2.1, (hτ β).2.2.2 _ (hσ β).2.2⟩⟩
  case inj => rw [← extendZero_pad hr, h, extendZero_pad hr]
  case point =>
    rw [← hsingle, ← extendZero_pad hr v]
    funext i
    by_cases hi : i < max r (q + 1)
    · simp only [extendZero, hi, ↓reduceDIte, Pi.add_apply]
      exact add_comm _ _
    · simp only [extendZero, hi, ↓reduceDIte, Pi.add_apply, add_zero]
  case bounded =>
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1
      ((pad r (max r (q + 1))).lipschitz.isBounded_image (σ β).isBounded)
    refine isBounded_iff_forall_norm_le.2 ⟨C + |a|, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    refine norm_add_le_of_le (hC _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩) ?_
    rw [Pi.norm_single, Real.norm_eq_abs, abs_mul]
    obtain ⟨h₀, h₁⟩ := weightTime_mem_Icc w x.2.2.1
    rw [abs_of_nonneg h₀]
    exact mul_le_of_le_one_left (abs_nonneg a) h₁
  case sym =>
    obtain ⟨x', hx', h2, he'⟩ := exists_negated hx fun hpr => (hσ β).2.1 x hx ⟨p, hpr⟩ hp
    refine ⟨x', hx', h2, ?_⟩
    rw [he']
    funext i
    rcases eq_or_ne i p with rfl | hi
    · simp [Pi.single_eq_of_ne (show i ≠ q by omega)]
    · simp [hi]
  case corner =>
    refine (forall_congr' fun p => ?_).trans (forall_nonneg_extendZero_iff x.1 c)
    refine imp_congr_right fun hp => ?_
    rw [Pi.add_apply, Pi.single_eq_of_ne (by omega), zero_add]

section Graph

variable {X F : Type} {E : X → Type} {d l' : ℕ}

/-- At the weights zero nothing moves. -/
theorem translateTriple_zero (a : ℝ) (z : GraphInf F E d l) :
    translateTriple q (fun _ : Fin (l + 1) => (0 : ℝ)) a z = z := by
  simp [translateTriple, ExtSimplex.stepTime_zero]

/-- The preimage of a translated graph under a map of vertices is the translated preimage. -/
theorem preimage_map_translateTriple (f : Fin (l' + 1) → Fin (l + 1)) (w : Fin (l + 1) → ℝ) (a : ℝ)
    (G : Set (GraphInf F E d l)) :
    GraphInf.map f ⁻¹' (translateTriple q w a '' G) =
      translateTriple q (w ∘ f) a '' (GraphInf.map f ⁻¹' G) := by
  ext z
  constructor
  · rintro ⟨y, hy, hyz⟩
    have h2 : y.1.1.2 = (z.1.1.2.1, ExtSimplex.map f z.1.1.2.2) :=
      congrArg (fun q : GraphInf F E d l => q.1.1.2) hyz
    refine ⟨(((y.1.1.1, z.1.1.2), y.1.2), y.2), ?_, Prod.ext (Prod.ext (Prod.ext ?_ rfl) ?_) ?_⟩
    · have hy' : GraphInf.map f (((y.1.1.1, z.1.1.2), y.1.2), y.2) = y :=
        Prod.ext (Prod.ext (Prod.ext rfl h2.symm) rfl) rfl
      exact hy'.symm ▸ hy
    · refine Eq.trans ?_ (congrArg (fun q : GraphInf F E d l => q.1.1.1) hyz)
      show Pi.single q (ExtSimplex.stepTime (w ∘ f) z.1.1.2.2 * a) + y.1.1.1 =
        Pi.single q (ExtSimplex.stepTime w y.1.1.2.2 * a) + y.1.1.1
      rw [h2, ExtSimplex.stepTime_map]
    · exact congrArg (fun q : GraphInf F E d l => q.1.2) hyz
    · exact congrArg (fun q : GraphInf F E d l => q.2) hyz
  · rintro ⟨y, hy, rfl⟩
    refine ⟨GraphInf.map f y, hy, ?_⟩
    simp [translateTriple, GraphInf.map, TotalInf.map, ExtSimplex.stepTime_map]

end Graph

/-- Translating a coordinate commutes with the products with cones. -/
theorem coneGraph_translate {k : ℕ} (Y : SingularityShape n k) (i : Fin k) (j : Fin ((i : ℕ) + 1))
    (w : Fin (l + 1) → ℝ) (a : ℝ) (G : Set (Y.Graph i.succ l)) :
    Y.coneGraph i j (translateTriple q w a '' G) =
      translateTriple q w a '' Y.coneGraph i j G := by
  ext z
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, zE, hE, r, b, hr, h1, h2, h3, h4⟩
    let x : Y.Graph (j.castLE (Nat.succ_le_succ i.isLt.le)) l :=
      (((Pi.single (radialCoord k i) r + linkEmb k i zE.1.1.1 + y.1.1.1, y.1.1.2), z.1.2), z.2)
    refine ⟨x, ⟨y, hy, zE, hE, r, b, hr, rfl, h2, h3, h4⟩, Prod.ext (Prod.ext ?_ rfl) rfl⟩
    refine Eq.trans ?_ h1.symm
    exact Prod.ext (add_left_comm _ _ _) rfl
  · rintro ⟨x, ⟨y, hy, zE, hE, r, b, hr, h1, h2, h3, h4⟩, rfl⟩
    refine ⟨_, ⟨y, hy, rfl⟩, zE, hE, r, b, hr, Prod.ext ?_ ?_, h2, h3, h4⟩
    · show Pi.single q (ExtSimplex.stepTime w x.1.1.2.2 * a) + x.1.1.1 = _
      rw [h1]
      exact add_left_comm _ _ _
    · show x.1.1.2 = y.1.1.2
      rw [h1]

/-- A bordism translated in a body coordinate that every stratum may use is a bordism. -/
theorem isTuple_translate {k : ℕ} {Y : SingularityShape n k} (p : Y.Tuple m K l)
    (w : Fin (l + 1) → ℝ) (a : ℝ) :
    Y.IsTuple p.1.1 fun j β => translateTriple (bulkBody k 0) w a '' p.1.2 j β := by
  refine ⟨fun j => isBundleStratum_translate (p.2.1 j) ?_ w a, ⟨fun j β => ?_, fun i j β => ?_⟩,
    p.2.links, p.2.length_le⟩
  · simp only [bulkBody]
    omega
  · rintro _ ⟨z, hz, rfl⟩ i hi
    refine ⟨?_, (p.2.2.1 j β z hz i hi).2⟩
    have hi0 : i ≠ bulkBody k 0 := fun h =>
      hi (h ▸ bulkBody_mem_stratumCoords (Nat.lt_succ_iff.1 j.isLt) 0)
    show (Pi.single (bulkBody k 0) _ + z.1.1.1 : ℕ → ℝ) i = 0
    rw [Pi.add_apply, Pi.single_eq_of_ne hi0, zero_add, (p.2.2.1 j β z hz i hi).1]
  · obtain ⟨ε, hc, hpos, hε⟩ := p.2.2.2 i j β
    refine ⟨ε, hc, hpos, fun z hz => ?_⟩
    rw [coneGraph_translate]
    refine mem_image_iff_of_small (fun y => y.1.1.1 (radialCoord k (i : ℕ)))
      (fun y => y.1.1.1 (radialCoord k (i : ℕ))) (fun y => ε y.1.1.2) (fun y => ε y.1.1.2)
      (fun y => ?_) (fun _ => rfl) hε hz
    show (Pi.single (bulkBody k 0) _ + y.1.1.1 : ℕ → ℝ) (radialCoord k (i : ℕ)) = _
    rw [Pi.add_apply, Pi.single_eq_of_ne (radialCoord_ne_bulkBody i.isLt 0).symm, zero_add]

/-- The values of a timed family at the weights zero and one lie in one component. -/
theorem π₀_mk_eq_of_timed {X Y : SSet.{0}}
    (T : ∀ L : SimplexCategoryᵒᵖ, (Fin (L.unop.len + 1) → ℝ) → X.obj L → Y.obj L)
    (hT : ∀ {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (w : Fin (L.unop.len + 1) → ℝ) (x : X.obj L),
      Y.map f (T L w x) = T L' (w ∘ f.unop.toOrderHom) (X.map f x)) (x : X _⦋0⦌) :
    SSet.π₀.mk (T (op ⦋0⦌) (fun _ => 0) x) = SSet.π₀.mk (T (op ⦋0⦌) (fun _ => 1) x) := by
  refine SSet.π₀.sound (SSet.Edge.mk (T (op ⦋1⦌) (fun i => ((i : ℕ) : ℝ)) (X.σ 0 x)) ?_ ?_)
  · refine (hT (SimplexCategory.δ (1 : Fin 2)).op _ _).trans
      (congrArg₂ (T (op ⦋0⦌)) (funext fun i => ?_) (SSet.δ_comp_σ_succ_apply (i := (0 : Fin 1)) x))
    obtain rfl : i = 0 := Fin.fin_one_eq_zero i
    exact Nat.cast_zero
  · refine (hT (SimplexCategory.δ (0 : Fin 2)).op _ _).trans
      (congrArg₂ (T (op ⦋0⦌)) (funext fun i => ?_) (SSet.δ_comp_σ_self_apply (i := (0 : Fin 1)) x))
    obtain rfl : i = 0 := Fin.fin_one_eq_zero i
    exact Nat.cast_one

/-! ### Bordisms with empty top stratum -/

/-- The triple of length `k` in which the radial coordinate of codimension `k + 1`, plus `a`, is the
first body coordinate that every stratum may use. -/
def lowerTriple {X F : Type} {E : X → Type} {d : ℕ} (k : ℕ) (a : ℝ) (z : GraphInf F E d l) :
    GraphInf F E d l :=
  (((Pi.single (bulkBody k 0) a + topTail k 1 z.1.1.1, z.1.1.2),
    (topTail k 0 z.1.2.1, z.1.2.2)), z.2)

/-- The retraction, translated. -/
theorem image_translate_topRetract {X F : Type} {E : X → Type} {d k : ℕ} (a : ℝ)
    (A : Set (GraphInf F E d l)) : translateTriple (bulkBody k 0) (fun _ => 1) a ''
      (topRetract k '' A) = lowerTriple k a '' A :=
  (Set.image_image _ _ _).trans (Set.image_congr fun z _ => by
    simp [translateTriple, lowerTriple, topRetract, ExtSimplex.stepTime_one])

variable {k : ℕ} {X : SingularityDatum n (k + 1)}

/-- With empty top stratum the lowered strata are those of a bordism of the shorter datum. -/
theorem isTuple_lower {p : X.toShape.Tuple m K l} (hp : TopEmpty p) (a : ℝ) :
    X.below.toShape.IsTuple p.1.1 fun j β => lowerTriple k a '' p.1.2 (upIndex j) β := by
  have h := isTuple_translate (Y := X.below.toShape)
    ⟨(p.1.1, fun j β => topRetract k '' p.1.2 (upIndex j) β), isTuple_retract hp⟩ (fun _ => 1) a
  have hG : (fun (j : Fin (k + 1)) β => translateTriple (bulkBody k 0) (fun _ => 1) a ''
      (topRetract k '' p.1.2 (upIndex j) β)) =
      fun (j : Fin (k + 1)) β => lowerTriple k a '' p.1.2 (upIndex j) β :=
    funext fun j => funext fun β => image_translate_topRetract a _
  exact hG ▸ h

/-- A bordism with empty top stratum as one of the shorter datum. -/
def lowerTuple {p : X.toShape.Tuple m K l} (hp : TopEmpty p) (a : ℝ) : X.below.toShape.Tuple m K l :=
  ⟨(p.1.1, fun j β => lowerTriple k a '' p.1.2 (upIndex j) β), isTuple_lower hp a⟩

/-- **A bordism with empty top stratum lies in the component of a bordism of the shorter datum.** -/
theorem π₀_mk_eq_inclusion_lowerTuple {m : SegalGamma} {K : (Fin n → SimplexCategory)ᵒᵖ}
    (p : ((X.bord.obj m).obj K) _⦋0⦌) (hp : TopEmpty (X := X.toShape) p) (a : ℝ) :
    SSet.π₀.mk p = SSet.π₀.mk (((X.inclusion.app m).app K).app (op ⦋0⦌) (lowerTuple hp a)) := by
  have h₁ := π₀_mk_eq_of_timed (X := (topEmptyPart X.toShape K m : SSet.{0}))
    (Y := (X.bord.obj m).obj K) (fun L w q => (pathTopEmpty w q).1)
    (fun f w q => level_ext rfl fun j β =>
      preimage_map_enumTriple f.unop.toOrderHom w 1 (q.1.1.2 j β)) ⟨p, hp⟩
  have h₂ := π₀_mk_eq_of_timed (X := (X.below.bord.obj m).obj K) (Y := (X.bord.obj m).obj K)
    (fun L w q => X.toLonger ⟨(q.1.1, fun j β => translateTriple (bulkBody k 0) w a '' q.1.2 j β),
      isTuple_translate q w a⟩)
    (fun f w q => (X.toLonger_spatial f.unop.toOrderHom _).symm.trans
      (congrArg X.toLonger (level_ext rfl fun j β =>
        preimage_map_translateTriple f.unop.toOrderHom w a (q.1.2 j β))))
    ⟨(p.1.1, fun j β => topRetract k '' p.1.2 (upIndex j) β), isTuple_retract hp⟩
  refine Eq.trans ?_ (h₁.trans (Eq.trans ?_ (h₂.trans ?_)))
  · refine congrArg SSet.π₀.mk (level_ext rfl fun j β => ?_)
    exact ((Set.image_congr fun z _ => enumTriple_zero 1 z).trans (Set.image_id _)).symm
  · refine congrArg SSet.π₀.mk (level_ext rfl fun j β => ?_)
    induction j using Fin.lastCases with
    | last =>
      show enumTriple (bulkCoord k) (fun _ => 1) 1 '' p.1.2 (Fin.last (k + 1)) β =
        X.toShape.shiftGraphs _ (Fin.last (k + 1)) β
      rw [show p.1.2 (Fin.last (k + 1)) β = ∅ from hp β, Set.image_empty]
      simp [SingularityShape.shiftGraphs]
    | cast j =>
      show enumTriple (bulkCoord k) (fun _ => 1) 1 '' p.1.2 j.castSucc β =
        X.toShape.shiftGraphs _ j.castSucc β
      simp only [SingularityShape.shiftGraphs, Fin.lastCases_castSucc]
      have h₀ : ∀ A : Set (X.below.toShape.Graph j 0),
          translateTriple (bulkBody k 0) (fun _ => 0) a '' A = A := fun A =>
        (Set.image_congr fun z _ => translateTriple_zero a z).trans (Set.image_id _)
      exact (image_shift_topRetract _).symm.trans (congrArg _ (h₀ _).symm)
  · refine congrArg (fun q => SSet.π₀.mk (X := (X.bord.obj m).obj K) (X.toLonger q))
      (level_ext rfl fun j β => image_translate_topRetract a _)

end CobordismSingularities.Reduction
