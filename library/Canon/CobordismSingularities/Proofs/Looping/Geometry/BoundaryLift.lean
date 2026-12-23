import Canon.CobordismSingularities.Proofs.Looping.Geometry.Boundary
import Canon.CobordismSingularities.Proofs.Looping.Geometry.HalfImage
import Canon.CobordismSingularities.Proofs.Looping.Geometry.Inverse

/-!
# Families with free boundary at the centres of standard gaps

A tuple with free boundary indexed by the pairs of a gap and an index gives one with a new first
direction, the families at the centres of standard gaps.  Folded again it is the tuple shifted
along the coordinates after the first, with constants given by the centres, and the straight
paths to these shifts keep the hyperplane.

## Main definitions

* `CobordismSingularities.Looping.liftFrBdry`: the tuple at the centres.
* `CobordismSingularities.Looping.spreadFrBdry`: a tuple moved along the paths.

## Main results

* `CobordismSingularities.Looping.foldBdryTuple_liftFrBdry`: folding the tuple at the centres.
-/

open HigherBord Bundle CobordismSingularities.Reduction

noncomputable section

namespace CobordismSingularities.Looping

variable {n d l q : ℕ}

/-- The places after the first are not the first. -/
theorem one_add_ne_zero (i : ℕ) : 1 + i ≠ 0 := by omega

section

variable {X : Type} {F : Type} {E : X → Type}

/-- Putting in a first time keeps the hyperplane. -/
theorem keepsWall_liftGraph (c : ℝ) : KeepsWall (liftGraph (F := F) (E := E) (d := d) (l := l) c) :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ _ h => congrArg
      (fun y : TotalInf d l => ((y.1, Fin.cons c y.2.1, y.2.2) : TotalInf (d + 1) l)) h⟩

/-- A time in a gap pulls the cuts back to the other directions. -/
theorem pullsCuts_liftGraph {K : Fin (d + 1) → ℕ} (I₀ : IntSimplex (K 0) l)
    (I : ∀ i : Fin d, IntSimplex (K i.succ) l) {c : ℝ} {a : Fin (K 0)}
    (hc : ∀ s, Gap I₀ a c s) (G : Set (GraphInf F E d l)) :
    PullsCuts I (consIntervals I₀ I) (liftGraph c) G := by
  intro i j z _ h1 h2
  cases i using Fin.cases with
  | zero => exact absurd ⟨h1, h2⟩ ((hc z.1.1.2.2).not_mem j)
  | succ i =>
    refine ⟨i, j, ⟨h1, h2⟩, fun z' _ h i' hi' => ?_⟩
    cases i' using Fin.cases with
    | zero => exact absurd hi' (not_le.2 (Fin.succ_pos i))
    | succ i' => exact h i' (Fin.succ_le_succ_iff.1 hi')

/-- The path along coordinates after the first keeps the hyperplane. -/
theorem keepsWall_enumTriple {e : ℕ → ℕ} (he : ∀ i, e i ≠ 0) (w : Fin (l + 1) → ℝ) (c : ℝ) :
    KeepsWall (enumTriple (F := F) (E := E) (d := d) e w c) :=
  ⟨fun z => enumPath_apply_of_notMem he _ c z.1.1.1,
    fun z => enumPath_apply_of_notMem he _ 0 z.1.2.1, fun _ => rfl,
    fun _ _ h => congrArg
      (fun y : TotalInf d l => (enumPath e (ExtSimplex.stepTime w y.2.2) c y.1, y.2)) h⟩

/-- The path keeps the times and the cuts. -/
theorem pullsCuts_enumTriple {e : ℕ → ℕ} {K : Fin d → ℕ} (I : ∀ i, IntSimplex (K i) l)
    (w : Fin (l + 1) → ℝ) (c : ℝ) (G : Set (GraphInf F E d l)) :
    PullsCuts I I (enumTriple e w c) G :=
  fun i j _ _ h1 h2 => ⟨i, j, ⟨h1, h2⟩, fun _ _ h i' hi' => h i' hi'⟩

variable [TopologicalSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace F E)]
  [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle ℝ F E] {N : ℕ}

/-- The families at the centres form a tuple with free boundary. -/
theorem exists_liftBdry {K : Fin (d + 1) → ℕ}
    (p : StableBdryTuple F E N d (K 0 * q) (fun i => K i.succ) l) :
    ∃ t : StableStrTuple F E N (d + 1) q K l,
      t.1.1 = consIntervals (stdIntervals (K 0) l) p.1.1 ∧
        (∀ β, GraphInf.IsTransverse (consIntervals (stdIntervals (K 0) l) p.1.1) (t.1.2 β)) ∧
          ∀ β, liftSet p.1.2 β = t.1.2 β ∩ GraphInf.halfSpace F E (d + 1) l := by
  obtain ⟨t, hI, htr, hG⟩ := p.2
  refine ⟨liftTuple t, ?_, fun β => GraphInf.IsTransverse.iUnion fun a =>
    isTransverse_image (keepsWall_liftGraph _) (htr _)
      (pullsCuts_liftGraph _ _ (gap_stdIntervals a) _), fun β => ?_⟩
  · show consIntervals _ t.1.1 = _
    rw [hI]
  · show _ = (⋃ a, _) ∩ _
    rw [Set.iUnion_inter]
    refine Set.iUnion_congr fun a => ?_
    rw [hG, (keepsWall_liftGraph _).image_inter_halfSpace]

/-- The entries moved along paths after the first coordinate form a tuple with free boundary. -/
theorem exists_spreadBdry {K : Fin d → ℕ} {e : ℕ → ℕ} (he : StrictMono e) (he₀ : ∀ i, e i ≠ 0)
    (w : Fin (l + 1) → ℝ) (c : Fin q → ℝ) (p : StableBdryTuple F E N d q K l) :
    ∃ t : StableStrTuple F E N d q K l,
      t.1.1 = p.1.1 ∧ (∀ β, GraphInf.IsTransverse p.1.1 (t.1.2 β)) ∧
        ∀ β, enumTriple e w (c β) '' p.1.2 β = t.1.2 β ∩ GraphInf.halfSpace F E d l := by
  obtain ⟨t, hI, htr, hG⟩ := p.2
  refine ⟨spreadTuple he w c t, hI, fun β => isTransverse_image (keepsWall_enumTriple he₀ w _)
    (htr β) (pullsCuts_enumTriple _ w _ _), fun β => ?_⟩
  show _ = enumTriple e w (c β) '' t.1.2 β ∩ _
  rw [hG, (keepsWall_enumTriple he₀ w _).image_inter_halfSpace]

end

/-- The tuple with free boundary with the entries at the centres of standard gaps. -/
def liftFrBdry {K : Fin (d + 1) → ℕ} (p : StableFrBdryTuple n d (K 0 * q) (fun i => K i.succ) l) :
    StableFrBdryTuple n (d + 1) q K l :=
  ⟨⟨(consIntervals (stdIntervals (K 0) l) p.1.1.1, liftSet p.1.1.2), exists_liftBdry p.1⟩,
    fun β z hz h0 => by
      obtain ⟨a, hz⟩ := Set.mem_iUnion.1 hz
      exact isInwardFramed_image (keepsWall_liftGraph _) (p.2 _) z hz h0⟩

/-- A tuple with free boundary moved along paths after the first coordinate. -/
def spreadFrBdry {K : Fin d → ℕ} {e : ℕ → ℕ} (he : StrictMono e) (he₀ : ∀ i, e i ≠ 0)
    (w : Fin (l + 1) → ℝ) (c : Fin q → ℝ) (p : StableFrBdryTuple n d q K l) :
    StableFrBdryTuple n d q K l :=
  ⟨⟨(p.1.1.1, fun β => enumTriple e w (c β) '' p.1.1.2 β), exists_spreadBdry he he₀ w c p.1⟩,
    fun β => isInwardFramed_image (keepsWall_enumTriple he₀ w _) (p.2 β)⟩

/-- Putting at the centres commutes with the maps of parameters. -/
theorem liftFrBdry_spatial {K : Fin (d + 1) → ℕ} {l' : ℕ} (f : Fin (l' + 1) → Fin (l + 1))
    (p : StableFrBdryTuple n d (K 0 * q) (fun i => K i.succ) l) :
    (liftFrBdry p).spatial f = liftFrBdry (p.spatial f) := by
  refine Subtype.ext (Subtype.ext (Prod.ext (consIntervals_spatial _ _ f) (funext fun β => ?_)))
  show GraphInf.map f ⁻¹' (⋃ a, _) = ⋃ a, _
  rw [Set.preimage_iUnion]
  exact Set.iUnion_congr fun a => preimage_map_liftGraph f _ _

/-- Moving commutes with the maps of parameters. -/
theorem spreadFrBdry_spatial {K : Fin d → ℕ} {e : ℕ → ℕ} (he : StrictMono e)
    (he₀ : ∀ i, e i ≠ 0) {l' : ℕ} (f : Fin (l' + 1) → Fin (l + 1)) (w : Fin (l + 1) → ℝ)
    (c : Fin q → ℝ) (p : StableFrBdryTuple n d q K l) :
    (spreadFrBdry he he₀ w c p).spatial f = spreadFrBdry he he₀ (w ∘ f) c (p.spatial f) :=
  Subtype.ext (Subtype.ext (Prod.ext rfl (funext fun β => preimage_map_enumTriple f w (c β) _)))

/-- At the weights zero nothing moves. -/
theorem spreadFrBdry_zero {K : Fin d → ℕ} {e : ℕ → ℕ} (he : StrictMono e)
    (he₀ : ∀ i, e i ≠ 0) (c : Fin q → ℝ) (p : StableFrBdryTuple n d q K l) :
    spreadFrBdry he he₀ (fun _ => 0) c p = p :=
  Subtype.ext (Subtype.ext (Prod.ext rfl (funext fun β =>
    (Set.image_congr fun z _ => enumTriple_zero (c β) z).trans (Set.image_id' _))))

/-- Folding the tuple at the centres gives the shifted tuple. -/
theorem foldBdryTuple_liftFrBdry (h : n + 1 ≤ d) {K : Fin (d + 1) → ℕ}
    (p : StableFrBdryTuple n d (K 0 * q) (fun i => K i.succ) l) :
    foldBdryTuple h (liftFrBdry p) =
      spreadFrBdry (strictMono_add_left 1) one_add_ne_zero (fun _ => 1) centreConst p :=
  Subtype.ext (Subtype.ext (Prod.ext rfl (funext fun γ => foldSets_liftSet 1 p.1.1.1 p.1.1.2 γ)))

end CobordismSingularities.Looping
