import Canon.CobordismSingularities.Proofs.Looping.Geometry.BoundaryLift

/-!
# The looping of framed bordisms with free boundary is an equivalence

The return at the centres of standard gaps is inverse to the looping up to homotopy: one
composite moves along paths after the first coordinate, the other straightens the gaps, and both
keep the hyperplane, transversality inside the cuts and the condition on the frame.

## Main definitions

* `CobordismSingularities.Looping.straightFrBdry`: the straightened tuple with free boundary.

## Main results

* `CobordismSingularities.Looping.straightFrBdry_one`: the end of straightening.
* `CobordismSingularities.Looping.isWeakEquivalence_bdryLoopMap_app`: each component is a weak
  equivalence.
-/

open CategoryTheory Simplicial Opposite HigherBord HigherCat Bundle CobordismLow
open CobordismSingularities.Reduction

noncomputable section

namespace CobordismSingularities.Looping

variable {n d l q : ℕ} {K : Fin (d + 1) → ℕ}

section

variable {X : Type} {F : Type} {E : X → Type}

/-- Straightening behind the first coordinate keeps the hyperplane. -/
theorem keepsWall_straighten (w : Fin (l + 1) → ℝ) {k : ℕ} (I : IntSimplex k l) :
    KeepsWall (straighten (F := F) (E := E) (d := d) 1 w I) :=
  ⟨fun z => enumPath_apply_of_notMem one_add_ne_zero _ _ z.1.1.1,
    fun z => enumPath_apply_of_notMem one_add_ne_zero _ _ z.1.2.1, fun _ => rfl,
    fun z z' h => by simp only [straighten, straightStep, h]⟩

/-- Straightening pulls the cuts back. -/
theorem pullsCuts_straighten {I : ∀ i : Fin (d + 1), IntSimplex (K i) l} (p : ℕ)
    (w : Fin (l + 1) → ℝ) {G : Set (GraphInf F E (d + 1) l)} (hG : Avoids I G) :
    PullsCuts I (straightIntervals w I) (straighten p w (I 0)) G := by
  intro i j z hz h1 h2
  obtain ⟨a, ha⟩ := hG.exists_gap hz
  cases i using Fin.cases with
  | zero =>
    rw [straighten_eq ha] at h1 h2
    exact absurd ⟨h1, h2⟩ ((gap_blendIntervals w ha).not_mem j)
  | succ i =>
    refine ⟨i.succ, j, ⟨h1, h2⟩, fun z' _ h i' hi' => ?_⟩
    cases i' using Fin.cases with
    | zero => exact absurd hi' (not_le.2 (Fin.succ_pos i))
    | succ i' => exact h i'.succ hi'

variable [TopologicalSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace F E)]
  [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle ℝ F E] {N : ℕ}

/-- The straightened tuple is one with free boundary. -/
theorem exists_straightBdry (hN : N ≤ d) (w : Fin (l + 1) → ℝ)
    (p : StableBdryTuple F E N (d + 1) q K l) :
    ∃ t : StableStrTuple F E N (d + 1) q K l,
      t.1.1 = straightIntervals w p.1.1 ∧
        (∀ β, GraphInf.IsTransverse (straightIntervals w p.1.1) (t.1.2 β)) ∧
          ∀ β, straighten 1 w (p.1.1 0) '' p.1.2 β =
            t.1.2 β ∩ GraphInf.halfSpace F E (d + 1) l := by
  obtain ⟨t, hI, htr, hG⟩ := p.2
  refine ⟨straightTuple hN 1 w t, ?_, fun β => ?_, fun β => ?_⟩
  · show straightIntervals w t.1.1 = _
    rw [hI]
  · show GraphInf.IsTransverse _ (straighten 1 w (t.1.1 0) '' t.1.2 β)
    rw [hI]
    exact isTransverse_image (keepsWall_straighten w _) (htr β)
      (pullsCuts_straighten 1 w (hI ▸ avoids_tuple t hN β))
  · show _ = straighten 1 w (t.1.1 0) '' t.1.2 β ∩ _
    rw [hI, hG, (keepsWall_straighten w _).image_inter_halfSpace]

end

/-- A tuple of framed bordisms with free boundary straightened at the time of the weights. -/
def straightFrBdry (h : n + 1 ≤ d) (w : Fin (l + 1) → ℝ)
    (p : StableFrBdryTuple n (d + 1) q K l) : StableFrBdryTuple n (d + 1) q K l :=
  ⟨⟨(straightIntervals w p.1.1.1, fun β => straighten 1 w (p.1.1.1 0) '' p.1.1.2 β),
      exists_straightBdry h w p.1⟩,
    fun β => isInwardFramed_image (keepsWall_straighten w _) (p.2 β)⟩

/-- Straightening commutes with the maps of parameters. -/
theorem straightFrBdry_spatial (h : n + 1 ≤ d) {l' : ℕ} (f : Fin (l' + 1) → Fin (l + 1))
    (w : Fin (l + 1) → ℝ) (p : StableFrBdryTuple n (d + 1) q K l) :
    (straightFrBdry h w p).spatial f = straightFrBdry h (w ∘ f) (p.spatial f) := by
  refine Subtype.ext (Subtype.ext (Prod.ext ?_ (funext fun β => preimage_map_straighten f w _ _)))
  exact (consIntervals_spatial _ _ f).trans
    (congrArg (consIntervals · _) (blendIntervals_spatial f w _))

/-- At the weights zero nothing moves. -/
theorem straightFrBdry_zero (h : n + 1 ≤ d) (p : StableFrBdryTuple n (d + 1) q K l) :
    straightFrBdry h (fun _ => 0) p = p := by
  refine Subtype.ext (Subtype.ext (Prod.ext (funext fun i => ?_) (funext fun β => ?_)))
  · cases i using Fin.cases <;> simp [straightFrBdry, straightIntervals, consIntervals]
  · exact (Set.image_congr fun z _ => straighten_zero 1 _ z).trans (Set.image_id' _)

/-- Straightening ends at the folded tuple returned at the centres. -/
theorem straightFrBdry_one (h : n + 1 ≤ d) (p : StableFrBdryTuple n (d + 1) q K l) :
    straightFrBdry h (fun _ => 1) p = liftFrBdry (foldBdryTuple h p) := by
  refine Subtype.ext (Subtype.ext (Prod.ext ?_ (funext fun β =>
    image_straighten_one 1 (avoids_bdryTuple p.1 h) β)))
  show consIntervals (blendIntervals _ _) _ = consIntervals _ _
  rw [blendIntervals_one]
  rfl

/-- **Looping the framed bordisms with free boundary is an equivalence at every index.** -/
theorem isWeakEquivalence_bdryLoopMap_app (n d : ℕ) (h : n + 1 ≤ d) (x : Local.Index (d + 1)) :
    HigherCat.IsWeakEquivalence ((bdryLoopMap n d h).app x) := by
  let g : (deloopIndex d ⋙ Functor.uncurry.obj (PBordFrBdryGamma n d)).obj x ⟶
      (Functor.uncurry.obj (PBordFrBdryGamma n (d + 1))).obj x :=
    { app := fun L => TypeCat.ofHom fun p => liftFrBdry (K := fun i => (x.2.unop i).len) p
      naturality := fun L L' f => by
        ext p : 3
        exact (liftFrBdry_spatial (K := fun i => (x.2.unop i).len) f.unop.toOrderHom p).symm }
  refine isWeakEquivalence_of_timed ((bdryLoopMap n d h).app x) g
    (fun _ w p => straightFrBdry h w p)
    (fun f w p => straightFrBdry_spatial h f.unop.toOrderHom w p)
    (fun _ p => straightFrBdry_zero h p) (fun _ p => straightFrBdry_one h p)
    (fun _ w p => spreadFrBdry (strictMono_add_left 1) one_add_ne_zero w
      (centreConst (k := (x.2.unop 0).len)) p)
    (fun f w p => spreadFrBdry_spatial _ _ f.unop.toOrderHom w _ p)
    (fun _ p => spreadFrBdry_zero _ _ _ p)
    (fun _ p => (foldBdryTuple_liftFrBdry (K := fun i => (x.2.unop i).len) h p).symm)

end CobordismSingularities.Looping
