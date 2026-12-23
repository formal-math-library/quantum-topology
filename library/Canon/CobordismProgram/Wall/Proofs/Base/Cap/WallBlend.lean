import Canon.CobordismProgram.Wall.Proofs.Models.WallMap

/-!
# Models of the wall with positions moved to their coordinates

A model of the wall has the last coordinate in the first position and the marks of the others.
When its points over the box are bounded, these marks may be moved linearly to the coordinates:
at each weight one coordinate of the wall goes to one position, strictly increasing, so the patches
stay placed, keep the standard collar and the critical data of the model, and give a map of
diagrams which at weight one is that of the model with the positions of the wall.

## Main definitions

* `CobordismProgram.Collar.blendPlace`: the positions at a weight.
* `CobordismProgram.Collar.IsWallModel.blendFamily`: the families.
* `CobordismProgram.Collar.wallBlendMap`: the map of diagrams.

## Main results

* `IsWallModel.hasCollar_blendFamily`, `IsWallModel.hasCriticalPointsIn_blendFamily`.
* `IsWallModel.blendFamily_congr`, `IsWallModel.blendFamily_one`.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Filter Function Canon Canon.Bordism
  HigherCat
open CobordismLow
open CobordismLow.Local (vertexMap)
open CobordismLow.Opens (fieldBord)
open CobordismLow.Patches (markPoint)
open CobordismGeneral (labelType CriticalData IsKernelDetermined HasCriticalPointsIn)
open CobordismGeneral.Sites (labelled labelled_congr_point labelled_comp_map)
open CobordismGeneral.Generation (Coord Rows Forms profileTimes profilePatches IsProfileModel
  colour colour_comp faceGrid)
open CobordismProgram.Transfer (wallMark wallMark_zero contDiff_wallMark wallMark_wallCoords
  IsWallPositions)
open scoped ContDiff Topology unitInterval

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismProgram.Collar

variable {d : ℕ}

/-! ### The positions -/

/-- The marks of the coordinates on the wall moved by a weight to these coordinates. -/
def blendPlace (w : ℝ) (u : Coord (d + 1)) : Fin (d + 1 + 1) → ℝ :=
  w • wallMark u + (1 - w) • Fin.cons 0 (wallCoords u)

/-- The first position is left free. -/
theorem blendPlace_zero_slot (w : ℝ) (u : Coord (d + 1)) : blendPlace w u 0 = 0 := by
  simp [blendPlace, wallMark_zero]

/-- A position. -/
theorem blendPlace_succ (w : ℝ) (u : Coord (d + 1)) (r : Fin (d + 1)) :
    blendPlace w u r.succ = w * Real.arctan (wallCoords u r) + (1 - w) * wallCoords u r := by
  simp [blendPlace, wallMark, markPoint]

/-- At weight one they are the marks. -/
theorem blendPlace_one (u : Coord (d + 1)) : blendPlace 1 u = wallMark u := by
  simp [blendPlace]

/-- At weight zero they are the coordinates. -/
theorem blendPlace_zero (u : Coord (d + 1)) : blendPlace 0 u = Fin.cons 0 (wallCoords u) := by
  simp [blendPlace]

/-- They do not see the last coordinate. -/
theorem blendPlace_wallCoords (w : ℝ) (u : Coord (d + 1)) :
    blendPlace w (wallCoords u) = blendPlace w u := by
  rw [blendPlace, blendPlace, wallMark_wallCoords,
    wallCoords_of_eq_zero (wallCoords_last u)]

/-- They are smooth in the weight and the point. -/
theorem contDiff_blendPlace : ContDiff ℝ ∞ fun z : Coord (d + 1) × ℝ ↦ blendPlace z.2 z.1 := by
  refine (contDiff_snd.smul (contDiff_wallMark.comp contDiff_fst)).add
    ((contDiff_const.sub contDiff_snd).smul (contDiff_pi.2 fun r ↦ ?_))
  induction r using Fin.cases with
  | zero => simpa using contDiff_const
  | succ r =>
    rcases eq_or_ne r (Fin.last d) with rfl | hr
    · simpa [wallCoords_last] using contDiff_const
    · simp only [Fin.cons_succ, wallCoords, ne_eq, hr, not_false_eq_true, Function.update_of_ne]
      exact (contDiff_apply ℝ ℝ r).comp contDiff_fst

variable {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1)
include hw

/-- One position is increasing in its coordinate. -/
theorem strictMono_blendCoord : StrictMono fun x : ℝ ↦ w * Real.arctan x + (1 - w) * x := by
  intro x y hxy
  have ha := Real.arctan_strictMono hxy
  have : 0 < w * (Real.arctan y - Real.arctan x) + (1 - w) * (y - x) := by
    rcases hw.2.lt_or_eq with h | rfl
    · exact add_pos_of_nonneg_of_pos (mul_nonneg hw.1 (sub_nonneg.2 ha.le))
        (mul_pos (sub_pos.2 h) (sub_pos.2 hxy))
    · simpa using sub_pos.2 ha
  change w * Real.arctan x + (1 - w) * x < w * Real.arctan y + (1 - w) * y
  linarith

/-- With the last coordinate they determine the coordinates. -/
theorem eq_of_blendPlace_eq {u u' : Coord (d + 1)} (h : blendPlace w u = blendPlace w u')
    (hN : u (Fin.last d) = u' (Fin.last d)) : u = u' := by
  funext r
  rcases eq_or_ne r (Fin.last d) with rfl | hr
  · exact hN
  · have := congrFun h r.succ
    rw [blendPlace_succ, blendPlace_succ] at this
    simpa [wallCoords, hr] using (strictMono_blendCoord hw).injective this

/-- With it they are immersive. -/
theorem eq_zero_of_fderiv_blendPlace {u v : Coord (d + 1)}
    (h : fderiv ℝ (blendPlace w) u v = 0) (hN : v (Fin.last d) = 0) : v = 0 := by
  have hd : HasFDerivAt (blendPlace w) (fderiv ℝ (blendPlace (d := d) w) u) u :=
    ((contDiff_blendPlace.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp)
      u).hasFDerivAt
  funext r
  rcases eq_or_ne r (Fin.last d) with rfl | hr
  · simpa using hN
  have hproj := hasFDerivAt_pi'.1 hd r.succ
  have hx := hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin (d + 1) ↦ ℝ) r u
  have hexpl := (((Real.hasDerivAt_arctan (u r)).comp_hasFDerivAt u hx).const_mul w).add
    (hx.const_mul (1 - w))
  have e := DFunLike.congr_fun ((hproj.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by
    simp [blendPlace_succ, wallCoords, hr])).unique hexpl) v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, h, Pi.zero_apply,
    _root_.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at e
  have hpos : 0 < w * (1 / (1 + u r ^ 2)) + (1 - w) := by
    rcases hw.2.lt_or_eq with h' | rfl
    · exact add_pos_of_nonneg_of_pos (mul_nonneg hw.1 (by positivity)) (sub_pos.2 h')
    · simp only [sub_self, add_zero, one_mul]
      positivity
  refine (mul_eq_zero.1 ?_).resolve_left hpos.ne'
  rw [add_mul, mul_assoc]
  exact e.symm

omit hw

/-! ### The families -/

variable {m : ℕ} {P : Type} [TopologicalSpace P] {k : Fin (d + 1) → ℕ} {D : MovingGrid P k}
  {L : Rows P d} {μ : Coord d × P → ℝ} {B : Forms P d}
  {F : Coord (d + 1) × P → Fin (d + 1) → Coord (d + 1)} {o : Option (Fin m)}

variable (D L μ B F o) in
/-- The patches of a model at the moved positions. -/
abbrev blendPatches (w : C(P, I)) : Patches P (d + 1) m :=
  Transfer.wallPatches (profilePatches L μ B D F o) (fun _ ↦ 1)
    fun _ q ↦ blendPlace (w q.2 : ℝ) q.1

variable (w : C(P, I)) {R : ℝ}
  (hR : ∀ q, profileTimes L μ B q ∈ D.span q.2 → (1 - (w q.2 : ℝ)) * ‖q.1‖ ≤ R)

include hR in
/-- The positions suit the model. -/
theorem IsWallModel.isWallPositions_blend (hW : IsWallModel D L μ B) :
    IsWallPositions (profilePatches L μ B D F o) (fun _ ↦ 1)
      fun _ q ↦ blendPlace (w q.2 : ℝ) q.1 where
  pos _ := one_pos
  continuous := continuous_const
  apply_zero _ q _ := blendPlace_zero_slot _ q.1
  smooth _ := (IsSmoothAlongFibres.of_contDiff_param (contDiff_blendPlace (d := d))
    (continuous_subtype_val.comp w.continuous) univ).mono (subset_univ _)
  bounded _ := (Metric.isBounded_closedBall (x := (0 : Fin (d + 1 + 1) → ℝ))
      (r := Real.pi + |R|)).subset <| by
    rintro _ ⟨q, hq, rfl⟩
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by positivity)]
    refine fun r ↦ Fin.cases ?_ (fun r ↦ ?_) r
    · simpa [blendPlace_zero_slot] using add_nonneg Real.pi_pos.le (abs_nonneg R)
    · simp only [blendPlace_succ, Real.norm_eq_abs]
      obtain ⟨h₀, h₁⟩ := (w q.2).2
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_nonneg h₀]
        refine (mul_le_of_le_one_left (abs_nonneg _) h₁).trans (abs_le.2 ⟨?_, ?_⟩)
        · linarith [Real.neg_pi_div_two_lt_arctan (wallCoords q.1 r), Real.pi_pos]
        · linarith [Real.arctan_lt_pi_div_two (wallCoords q.1 r), Real.pi_pos]
      · rw [abs_mul, abs_of_nonneg (sub_nonneg.2 h₁)]
        refine le_trans (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.2 h₁))
          ((hR q hq).trans (le_abs_self R))
        rcases eq_or_ne r (Fin.last d) with rfl | hr
        · simp [wallCoords_last]
        · simpa [wallCoords, hr, Real.norm_eq_abs] using norm_le_pi_norm q.1 r
  bounded_last _ := hW.bounded.imp fun _ hR' q hq ↦ by simpa using hR' q hq
  inj _ _ e hN _ :=
    ⟨(CobordismLow.Sites.subsingleton_toList o).elim _ _, eq_of_blendPlace_eq (w _).2 e hN⟩
  immersive _ q _ _ e hN _ := eq_zero_of_fderiv_blendPlace (w q.2).2 e hN

variable [T2Space P] (hW : IsWallModel D L μ B) (h : IsProfileModel D L μ B F o)
  {tag : Coord (d + 1) × P → Fin (d + 1) → Coord (d + 1)}
  (ha : ContinuousOn tag {q | profileTimes L μ B q ∈ D.span q.2}) {a : SimplexCategory}
  (g : C(Canon.TopologicalSimplex a.len, P))

namespace IsWallModel

include hR hW h in
/-- The patches are placed. -/
theorem isPlaced_blend : (blendPatches D L μ B F o w).IsPlaced D :=
  (hW.isWallPositions_blend w hR).isPlaced h.isPlaced

/-- **The labelled family of a model at the moved positions.** -/
def blendFamily : StructuredFamily (fieldStructure (labelType (d + 1))) m k a :=
  labelled (hW.isPlaced_blend w hR h) (tag := fun _ ↦ tag) (fun _ ↦ ha) g

/-- It has a standard collar, with the standard frame. -/
theorem hasCollar_blendFamily (hF : ∀ q j, F q j = Pi.single j 1) :
    HasCollar (hW.blendFamily w hR h ha g) := by
  refine ((hW.isWallPositions_blend w hR).isCollarPatches h.isPlaced (fun i q _ _ ↦
    Eventually.of_forall fun q' ↦ ⟨(blendPlace_wallCoords _ _).symm, ?_⟩) (fun i q _ _ j ↦ ?_)
    fun i q _ _ ↦ ⟨1, one_pos, hF q _⟩).hasCollar_labelled (hW.isPlaced_blend w hR h) _ g
  · show Function.update (profileTimes L μ B q') (Fin.last d)
      (profileTimes L μ B q' (Fin.last d) - (1 * q'.1 (Fin.last d)) ^ 2) =
        profileTimes L μ B (wallCoords q'.1, q'.2)
    rw [hW.profileTimes_eq q']
    simp
  · show F q j.castSucc (Fin.last d) = 0
    rw [hF, Pi.single_apply, if_neg (Fin.castSucc_lt_last j).ne']

/-- **It keeps the classes of critical data of the model.** -/
theorem hasCriticalPointsIn_blendFamily {Q : CriticalData (d + 1) → Prop}
    (hQ : IsKernelDetermined Q) (hσ : HasCriticalPointsIn Q (h.family ha g)) :
    HasCriticalPointsIn Q (hW.blendFamily w hR h ha g) := fun y ↦ by
  obtain ⟨i, u, hu, he⟩ := ((hW.isPlaced_blend w hR h).mem_total_family_iff g y.1).1 y.2
  let x : (h.family ha g).family.total :=
    ⟨((profilePatches L μ B D F o).point i (u, g y.1.2), y.1.2),
      (h.isPlaced.mem_total_family_iff g _).2 ⟨i, u, hu, rfl⟩⟩
  exact (isCriticalIn_reposition_iff h.isPlaced (hW.isPlaced_blend w hR h) (fun _ ↦ ha) g
    (fun l ↦ (CobordismLow.Sites.subsingleton_toList o).elim l i) hu (x := x) rfl he rfl hQ).2
      (hσ x)

/-- **Models with the same intervals, times, frames, labels and weights give one family.** -/
theorem blendFamily_congr {P' : Type} [TopologicalSpace P'] [T2Space P'] {D' : MovingGrid P' k}
    {L' : Rows P' d} {μ' : Coord d × P' → ℝ} {B' : Forms P' d}
    {F' : Coord (d + 1) × P' → Fin (d + 1) → Coord (d + 1)} {o' : Option (Fin m)}
    (w' : C(P', I)) {R' : ℝ}
    (hR' : ∀ q, profileTimes L' μ' B' q ∈ D'.span q.2 → (1 - (w' q.2 : ℝ)) * ‖q.1‖ ≤ R')
    (hW' : IsWallModel D' L' μ' B') (h' : IsProfileModel D' L' μ' B' F' o')
    {tag' : Coord (d + 1) × P' → Fin (d + 1) → Coord (d + 1)}
    (ha' : ContinuousOn tag' {q | profileTimes L' μ' B' q ∈ D'.span q.2})
    (g' : C(Canon.TopologicalSimplex a.len, P')) (ho : o = o') (hI : D.grid g = D'.grid g')
    (hw : ∀ s, w' (g' s) = w (g s))
    (ht : ∀ u s, profileTimes L' μ' B' (u, g' s) = profileTimes L μ B (u, g s))
    (hF : ∀ u s, profileTimes L μ B (u, g s) ∈ D.span (g s) →
      F' (u, g' s) = F (u, g s) ∧ tag' (u, g' s) = tag (u, g s)) :
    hW.blendFamily w hR h ha g = hW'.blendFamily w' hR' h' ha' g' := by
  subst ho
  have hspan : ∀ s, D'.span (g' s) = D.span (g s) := fun s ↦ Set.ext fun t ↦ by
    rw [← D'.mem_box_grid (q := (t, s)) g', ← D.mem_box_grid (q := (t, s)) g, hI]
  refine labelled_congr_point (hW.isPlaced_blend w hR h) (fun _ ↦ ha) g
    (hW'.isPlaced_blend w' hR' h') (fun _ ↦ ha') g' (Equiv.refl _) (fun _ ↦ rfl)
    (fun _ u s ↦ ?_) hI (fun i u s _ ↦ ?_) (fun _ u s hu ↦ (hF u s hu).1)
    fun _ u s hu ↦ (hF u s hu).2
  · change profileTimes L' μ' B' (u, g' s) ∈ D'.span (g' s) ↔
      profileTimes L μ B (u, g s) ∈ D.span (g s)
    rw [hspan, ht]
  · change inclLinear (d + 1) (d + 1 + 1)
        (blendPlace (w' (g' s) : ℝ) u + Pi.single 0 (1 * u (Fin.last d)),
          profileTimes L' μ' B' (u, g' s)) =
      inclLinear (d + 1) (d + 1 + 1)
        (blendPlace (w (g s) : ℝ) u + Pi.single 0 (1 * u (Fin.last d)),
          profileTimes L μ B (u, g s))
    rw [ht, hw]

/-- **At weight one it is the family of the model with the positions of the wall.** -/
theorem blendFamily_one (hw : ∀ s, w (g s) = 1) :
    hW.blendFamily w hR h ha g = hW.family h ha g := by
  refine labelled_congr_point (hW.isPlaced_blend w hR h) (fun _ ↦ ha) g (hW.isPlaced h)
    (fun _ ↦ ha) g (Equiv.refl _) (fun _ ↦ rfl) (fun _ u s ↦ Iff.rfl) rfl (fun i u s _ ↦ ?_)
    (fun _ _ _ _ ↦ rfl) fun _ _ _ _ ↦ rfl
  change inclLinear (d + 1) (d + 1 + 1)
      (wallMark u + Pi.single 0 (1 * u (Fin.last d)), profileTimes L μ B (u, g s)) =
    inclLinear (d + 1) (d + 1 + 1)
      (blendPlace (w (g s) : ℝ) u + Pi.single 0 (1 * u (Fin.last d)),
        profileTimes L μ B (u, g s))
  rw [hw, Icc.coe_one, blendPlace_one]

/-- A family reindexed in colours and vertices is the one of the reindexed model. -/
theorem reindex_blendFamily {k' : Fin (d + 1) → ℕ} {m' : ℕ} (φ : Fin m → Option (Fin m'))
    (θ : ∀ r, Fin (k' r + 1) →o Fin (k r + 1))
    (h' : IsProfileModel (D.reindex θ) L μ B F (o.bind φ)) :
    (hW.blendFamily w hR h ha g).reindex φ θ (𝟙 a) =
      (hW.reindex θ).blendFamily w (fun q hq ↦ hR q (D.span_reindex_subset θ q.2 hq)) h'
        (ha.mono fun q hq ↦ D.span_reindex_subset θ q.2 hq) g := by
  refine reindex_labelled (A := blendPatches D L μ B F o w)
    (A' := blendPatches (D.reindex θ) L μ B F (o.bind φ) w) (hW.isPlaced_blend w hR h)
    (fun _ ↦ ha) (fun _ ↦ ha.mono fun q hq ↦ D.span_reindex_subset θ q.2 hq) g φ θ
    ((hW.reindex θ).isPlaced_blend w (fun q hq ↦ hR q (D.span_reindex_subset θ q.2 hq)) h')
    (fun i' u p hu ↦ ?_) fun i β u p hβ hu ht ↦ ?_
  · obtain ⟨b, hb, hb'⟩ := Option.bind_eq_some_iff.1
      ((CobordismLow.Sites.exists_get_toList_iff _ _).1 ⟨i', rfl⟩)
    obtain ⟨i, hi⟩ := (CobordismLow.Sites.exists_get_toList_iff o b).2 hb
    exact ⟨i, (congrArg φ hi).trans hb', D.span_reindex_subset θ _ hu, rfl, rfl, rfl⟩
  · have hb : o.bind φ = some β := by
      rw [(CobordismLow.Sites.exists_get_toList_iff o _).1 ⟨i, rfl⟩]
      exact hβ
    obtain ⟨i', hi'⟩ := (CobordismLow.Sites.exists_get_toList_iff _ β).2 hb
    exact ⟨i', hi', ht, rfl⟩

end IsWallModel

/-! ### The map of diagrams -/

section Map

variable {k : Fin (d + 1) → SimplexCategory} {D : MovingGrid P fun r ↦ (k r).len}
  {Fc : C(Coord (d + 1) × P, Fin (d + 1) → Coord (d + 1))}
  (tagc : C(Coord (d + 1) × P, Fin (d + 1) → Coord (d + 1))) (hW : IsWallModel D L μ B)
  (w : C(P, I)) {R : ℝ}
  (hR : ∀ q, profileTimes L μ B q ∈ D.span q.2 → (1 - (w q.2 : ℝ)) * ‖q.1‖ ≤ R)
  {X : Local.Diagram (d + 1)} (ρ : X ⟶ Local.corep (Local.Index.mk 1 k))
  (hρ : ∀ {c : Local.Index (d + 1)} {l : SimplexCategoryᵒᵖ} (x : (X.obj c).obj l),
    IsProfileModel (faceGrid (k := k) D ((ρ.app c).app l x : Local.Index.mk 1 k ⟶ c)) L μ B Fc
      (colour (k := k) ((ρ.app c).app l x : Local.Index.mk 1 k ⟶ c)))
  {S : SSet.{0}} (Rd : DimensionOne.SimplexReading S P)

/-- The family at a map out of the index. -/
abbrev faceBlendFamily {c : Local.Index (d + 1)} {z : Local.Index.mk 1 k ⟶ c}
    (h : IsProfileModel (faceGrid D z) L μ B Fc (colour z)) {a : SimplexCategory}
    (g : C(Canon.TopologicalSimplex a.len, P)) :
    StructuredFamily (fieldStructure (labelType (d + 1))) (Bridge.toCanonGamma.obj c.1).card
      (fun r ↦ (c.2.unop r).len) a :=
  (hW.reindex fun r ↦ vertexMap z r).blendFamily w
    (fun q hq ↦ hR q (D.span_reindex_subset _ q.2 hq)) h tagc.continuous.continuousOn g

/-- Equal maps give equal families. -/
theorem faceBlendFamily_congr {c : Local.Index (d + 1)} {z z' : Local.Index.mk 1 k ⟶ c}
    (h : IsProfileModel (faceGrid D z) L μ B Fc (colour z))
    (h' : IsProfileModel (faceGrid D z') L μ B Fc (colour z')) (e : z = z') {a : SimplexCategory}
    (g : C(Canon.TopologicalSimplex a.len, P)) :
    faceBlendFamily tagc hW w hR h g = faceBlendFamily tagc hW w hR h' g := by
  subst e
  rfl

/-- The families of composites are the images of the families. -/
theorem reindex_faceBlendFamily {c c' : Local.Index (d + 1)} (z : Local.Index.mk 1 k ⟶ c)
    (g : c ⟶ c') (h : IsProfileModel (faceGrid D z) L μ B Fc (colour z))
    (h' : IsProfileModel (faceGrid D (z ≫ g)) L μ B Fc (colour (z ≫ g))) {a : SimplexCategory}
    (v : C(Canon.TopologicalSimplex a.len, P)) :
    (faceBlendFamily tagc hW w hR h v).reindex (Bridge.toCanonGamma.map g.1).toFun
        (fun i ↦ (g.2.unop i).toOrderHom) (𝟙 a) =
      faceBlendFamily tagc hW w hR h' v :=
  ((hW.reindex _).reindex_blendFamily w _ h tagc.continuous.continuousOn v _ _
      (colour_comp z g ▸ h')).trans
    (IsWallModel.blendFamily_congr w _ _ _ _ v w _ _ h' _ v (colour_comp z g).symm rfl
      (fun _ ↦ rfl) (fun _ _ ↦ rfl) fun _ _ _ ↦ ⟨rfl, rfl⟩)

/-- **The map of diagrams of a model of the wall at moved positions.** -/
def wallBlendMap : X ⋙ tensorRight S ⟶ fieldBord (labelType (d + 1)) where
  app c :=
    { app := fun l ↦ ↾fun y ↦
        (faceBlendFamily tagc hW w hR (hρ y.1) (Rd.read y.2) (a := l.unop) :)
      naturality := fun l l' f ↦ by
        ext y
        refine Eq.trans ?_ (labelled_comp_map
          ((hW.reindex _).isPlaced_blend w (fun q hq ↦ hR q (D.span_reindex_subset _ q.2 hq))
            (hρ y.1)) (fun _ ↦ tagc.continuous.continuousOn) (Rd.read y.2) f.unop)
        refine (faceBlendFamily_congr tagc hW w hR (hρ ((X.obj c).map f y.1)) (hρ y.1) ?_ _).trans
          ?_
        · exact NatTrans.naturality_apply (ρ.app c) f y.1
        · exact congrArg (fun g ↦ faceBlendFamily tagc hW w hR (hρ y.1) g) (Rd.read_map f y.2) }
  naturality c c' g := by
    ext l y
    refine Eq.trans ?_ (Opens.fieldBord_map_apply g _).symm
    have e : ((ρ.app c').app l ((X.map g).app l y.1) : Local.Index.mk 1 k ⟶ c') =
        ((ρ.app c).app l y.1 : Local.Index.mk 1 k ⟶ c) ≫ g :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (ρ.naturality g) l) y.1
    exact (faceBlendFamily_congr tagc hW w hR (hρ ((X.map g).app l y.1))
      (e ▸ hρ ((X.map g).app l y.1)) e _).trans
        (reindex_faceBlendFamily tagc hW w hR _ g (hρ y.1) _ _).symm

end Map

end CobordismProgram.Collar

end
