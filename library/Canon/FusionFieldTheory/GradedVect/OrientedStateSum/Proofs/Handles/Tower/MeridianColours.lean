/-
The colours of the top level that are loops of meridians along a slab.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.KillLines
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.LevelColours
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.SliceCircles
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.TopSlab

/-!
# The colours of the top level along a slab

Let the points of a level be those of the standard surface.  Every colour `f` of the surface is
homotopic to one whose colour of the level is, over each abscissa of the slab of a hole, with its
margin, the loop of `f` round the meridian at the start of the slab on the circle above the axis,
and that of its mirror on the circle below.  The points over the strips of the faces between the
two cuts are on these circles.

## Main results

* `FusionFieldTheory.Handles.Tower.LevelChains.exists_meridianColour`: **the colour.**
* `FusionFieldTheory.Handles.Tower.LevelChains.exists_meridian_of_mem_cutStrip`: **the circles.**
-/

open Bundle Set Simplicial CategoryTheory HigherBord
open Surface.StandardModel (carrier centre radius)
open scoped Manifold

noncomputable section

namespace FusionFieldTheory.Handles.Tower.LevelChains

open CosliceTwo Stabilise

variable {g : ℕ} {σ : Equiv.Perm (Fin g)} {lam : Fin g → ℝ} {c : Fin (g + 1) → ℝ} {η : ℝ}
  {X X' Q Q' : Type} [TopologicalSpace X] [TopologicalSpace X']
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
  {E' : X' → Type} [∀ x, NormedAddCommGroup (E' x)] [∀ x, InnerProductSpace ℝ (E' x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E')]
  [FiberBundle (EuclideanSpace ℝ (Fin 3)) E'] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E']
  {φ : Q → OrthonormalFrameB 2 E} {φ' : Q' → OrthonormalFrameB 3 E'}
  {Φ : TotalSpace (EuclideanSpace ℝ (Fin 2)) E × ℝ → TotalSpace (EuclideanSpace ℝ (Fin 3)) E'}
  {hΦ : IsStabilisingIso Φ} {M : SlabMargins σ lam c η}

/-- The margin of a level does not reach the ends of a hole. -/
theorem halfWidth_add_lt_radius (T : LevelChains φ φ' hΦ M) (i : Fin g) :
    halfWidth g + T.ε < radius g := by
  by_contra h
  have hR : 0 < radius g := Surface.StandardModel.radius_pos i
  have h0 : height g lam !₂[centre g i - radius g, 0, 0] = 0 := by
    refine (Handles.height_eq_zero_iff (fun j => (M.lam_pos j).le) _).2 ?_
    simp [carrier, Handles.isZeroCircle_hole i (centre g i - radius g) 0 (by ring)]
  have hlt := M.slab i !₂[centre g i - radius g, 0, 0]
    (by simpa [abs_of_pos hR] using (by linarith [T.le_eta] : radius g ≤ halfWidth g + η))
    (h0.le.trans M.eta_pos.le)
  have hw := halfWidth_pos i
  simp at hlt
  linarith

/-- **The colour of the meridians.** See the module's doc. -/
theorem exists_meridianColour (T : LevelChains φ φ' hΦ M) {B : Type} [TopologicalSpace B]
    {l : Fin (g + 1)} (σ₀ : (T.S l).carrier ≃ₜ carrier g)
    (hσ₀ : ∀ z, (σ₀ z : EuclideanSpace ℝ (Fin 3)) = T.Ψ l z) (i : Fin g)
    (hi : |-halfWidth g| ≤ radius g) (f : C(carrier g, B)) :
    ∃ f' : C(carrier g, B), f.Homotopic f' ∧ ∃ C : T.LevelColour B l,
      (∀ z, C.1 (surfacePoints (T.coords l) z) = f' (σ₀ z)) ∧
      ∀ (s : ℝ) (hs : |s| ≤ radius g), |s| ≤ halfWidth g + T.ε → ∀ t,
        f' (meridian i hs t) = f (meridian i hi t) ∧
        f' (carrierConj g (meridian i hs t)) = f (carrierConj g (meridian i hi t)) := by
  have hw := halfWidth_pos i
  obtain ⟨R, hR, hconj, hmer⟩ := exists_slabRetraction i (T.halfWidth_add_lt_radius i)
    (s := -halfWidth g) (by rw [abs_neg, abs_of_pos hw]; linarith [T.pos])
  let P : TotalInf 2 0 → EuclideanSpace ℝ (Fin 3) := fun y =>
    spaceCoords (fun _ => y.1 0, y.2.1)
  have hPc : Continuous P := spaceCoords.continuous.comp
    ((continuous_pi fun _ => (continuous_apply 0).comp continuous_fst).prodMk
      (continuous_fst.comp continuous_snd))
  have hP : ∀ z, P (surfacePoints (T.coords l) z) = σ₀ z := fun z => by
    rw [hσ₀, ← spaceCoords_planeCoords (T.Ψ l z)]
    exact congrArg spaceCoords (Prod.ext (funext fun j => by
      simp [surfacePoints, coords, Total.toInf, extendZero, Fin.fin_one_eq_zero j]) rfl)
  let f' : C(carrier g, B) := f.comp R
  have key : ∀ {y : TotalInf 2 0} {q : carrier g}, P y = q → ∀ h : P y ∈ carrier g,
      f' ⟨P y, h⟩ = f' q := fun e h => congrArg f' (Subtype.ext e)
  classical
  refine ⟨f', (ContinuousMap.Homotopic.refl f).comp hR,
    ⟨fun y => if h : P y ∈ carrier g then f' ⟨P y, h⟩ else f (carrierUp g (outerTop i hi)),
      fun β => ?_⟩, fun z => ?_, fun s hs hsa t => ⟨congrArg f (hmer s hs hsa t), ?_⟩⟩
  · obtain rfl : β = 0 := Subsingleton.elim (α := Fin 1) _ _
    rw [T.support_eq l, continuousOn_iff_continuous_domRestrict]
    have hmem : ∀ y : range (surfacePoints (T.coords l)), P y ∈ carrier g := by
      rintro ⟨_, z, rfl⟩
      exact (hP z).symm ▸ (σ₀ z).2
    exact (f'.continuous.comp ((hPc.comp continuous_subtype_val).subtype_mk hmem)).congr
      fun y => by simp [hmem y]
  · have h : P (surfacePoints (T.coords l) z) ∈ carrier g := (hP z).symm ▸ (σ₀ z).2
    exact (dif_pos h).trans (key (hP z) h)
  · exact congrArg f ((hconj _).trans (congrArg (carrierConj g) (hmer s hs hsa t)))

/-- **The circles over a strip.** A point of the level over the strip of a face between the two
cuts is on a meridian near the slab or on its mirror. -/
theorem exists_meridian_of_mem_cutStrip (T : LevelChains φ φ' hΦ M) {l : Fin (g + 1)}
    (σ₀ : (T.S l).carrier ≃ₜ carrier g)
    (hσ₀ : ∀ z, (σ₀ z : EuclideanSpace ℝ (Fin 3)) = T.Ψ l z) (i : Fin g) {e : SimplexCategory}
    (d : e ⟶ ⦋3⦌) (hd₀ : 1 ≤ d.toOrderHom 0) (hd₁ : d.toOrderHom (Fin.last _) ≤ 2)
    {z : (T.S l).carrier}
    (hz : (planePoint (surfacePoints (T.coords l) z)).re ∈ T.cutStrip i d) :
    ∃ (s : ℝ) (hs : |s| ≤ radius g) (t : unitInterval), |s| ≤ halfWidth g + T.ε ∧
      (σ₀ z = meridian i hs t ∨ σ₀ z = carrierConj g (meridian i hs t)) := by
  obtain ⟨hlo, -, -, -, hhi, -⟩ := hz
  have hlo' := hlo hd₀
  have hhi' := hhi hd₁
  have hx : (planePoint (surfacePoints (T.coords l) z)).re =
      (σ₀ z : EuclideanSpace ℝ (Fin 3)) 0 := by
    rw [hσ₀]
    rfl
  rw [hx] at hlo' hhi'
  have ha : |(σ₀ z : EuclideanSpace ℝ (Fin 3)) 0 - centre g i| ≤ halfWidth g + T.ε :=
    abs_le.2 ⟨by linarith, by linarith⟩
  have hs := ha.trans (T.halfWidth_add_lt_radius i).le
  rcases le_total 0 ((σ₀ z : EuclideanSpace ℝ (Fin 3)) 1) with hy | hy
  · obtain ⟨t, ht⟩ := (range_meridian i hs).ge ⟨by ring, hy⟩
    exact ⟨_, hs, t, ha, Or.inl ht.symm⟩
  · obtain ⟨t, ht⟩ := (range_meridian i hs).ge
      (show carrierConj g (σ₀ z) ∈ _ from ⟨by simp [carrierConj], by simpa [carrierConj] using hy⟩)
    refine ⟨_, hs, t, ha, Or.inr ?_⟩
    rw [ht]
    refine Subtype.ext ?_
    ext j
    fin_cases j <;> simp [carrierConj]

end FusionFieldTheory.Handles.Tower.LevelChains
