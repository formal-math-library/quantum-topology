import Canon.CobordismProgram.Wall.Proofs.Models.WallForms
import Canon.CobordismProgram.Wall.Proofs.Models.WallMap
import Canon.CobordismProgram.Wall.Proofs.Transfer.StarLinks

/-!
# Straightenings of the stars with their fold on the wall

Straight data with framings in the hyperplane of the wall over compact parameters suit the
positions of the wall, so with these positions they give collared families, natural in the
parameters.  A straightening of the stars with their fold on the wall is a chain of deformations
which keep the classes and lead from the inclusion to such families of natural straight data.  A
path of links to such families gives one.

## Main definitions

* `CobordismProgram.Transfer.IsInHyperplane X`: the framings lie in the hyperplane.
* `CobordismProgram.Transfer.wallStraightFamily`: the families on the wall.
* `CobordismProgram.Transfer.IsFoldStraightening H T`: the straightenings.

## Main results

* `CobordismProgram.Transfer.isWallModel_straightData`: the models suit the wall.
* `CobordismProgram.Transfer.hasCollar_wallStraightFamily`: the families are collared.
* `CobordismProgram.Transfer.exists_isFoldStraightening_of_transGen`: paths give straightenings.
-/

open CategoryTheory Simplicial Opposite Set Function Canon Canon.Bordism HigherCat CobordismLow
open CobordismLow.Opens (fieldBord)
open CobordismLow.Sites (Sweep)
open CobordismGeneral (labelType)
open CobordismGeneral.Generation (Coord StraightData FramingSpace profileTimes timedRows modelForm
  foldProfile standardFrame framingLabel lastTwoGrid)
open CobordismProgram.Collar (IsWallModel HasCollar)
open Relation (TransGen)

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismProgram.Transfer

section Data

variable {P P' : Type} [TopologicalSpace P] [TopologicalSpace P'] {j i m : ℕ}
  {k : Fin (j + 2) → ℕ} {X : StraightData P k m i}

/-- The framings of straight data lie in the hyperplane of the wall. -/
def IsInHyperplane (X : StraightData P k m i) : Prop :=
  ∀ s l, (X.framing s).1 l (Fin.last (j + 1)) = 0

/-- So they do along maps of parameters. -/
theorem IsInHyperplane.comap (h : IsInHyperplane X) (φ : C(P', P)) : IsInHyperplane (X.comap φ) :=
  fun s ↦ h (φ s)

/-- So they do during the tilt. -/
theorem IsInHyperplane.tilt (h : IsInHyperplane X) : IsInHyperplane X.tilt :=
  fun s ↦ h s.1

variable [CompactSpace P]

/-- **The models suit the positions of the wall**, the parameters being compact. -/
theorem isWallModel_straightData (h : IsInHyperplane X) :
    IsWallModel X.grid (timedRows X.framing) (foldProfile j X.profile)
      (modelForm X.framing (i - 1)) := by
  obtain ⟨R, hR⟩ := (isCompact_range (f := fun s : P ↦ fun r : Fin (j + 2) ↦
    (X.grid.lo r 0 s, X.grid.hi r (Fin.last _) s)) (by fun_prop)).isBounded.exists_norm_le
  have hb : ∀ r s, |X.grid.lo r 0 s| ≤ R ∧ |X.grid.hi r (Fin.last _) s| ≤ R := fun r s ↦ by
    have h₁ := (norm_le_pi_norm (fun r : Fin (j + 2) ↦
      (X.grid.lo r 0 s, X.grid.hi r (Fin.last _) s)) r).trans (hR _ ⟨s, rfl⟩)
    exact ⟨(le_max_left _ _).trans h₁, (le_max_right _ _).trans h₁⟩
  obtain ⟨R', hR'⟩ := (((isCompact_Icc (a := -R) (b := R)).prod
    (isCompact_univ (X := P))).image_of_continuousOn
      (f := X.profile) (X.straight.fold.smooth.continuousOn.mono
          (subset_univ _))).isBounded.exists_norm_le
  rcases isEmpty_or_nonempty P with hP | ⟨⟨s₀⟩⟩
  · exact ⟨fun s ↦ isEmptyElim s, fun s ↦ isEmptyElim s, 0, fun q ↦ isEmptyElim q.2⟩
  -- independent vectors of the hyperplane are at most as many as its dimension
  have hle : i ≤ j + 1 := by
    have hx : (Pi.single (Fin.last (j + 1)) 1 : Coord (j + 2)) ∉
        Submodule.span ℝ (range (X.framing s₀).1) := fun hm ↦ by
      have hker : Submodule.span ℝ (range (X.framing s₀).1) ≤
          LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin (j + 2) ↦ ℝ)
            (Fin.last (j + 1))) :=
        Submodule.span_le.2 (range_subset_iff.2 fun l ↦ LinearMap.mem_ker.2 (h s₀ l))
      simpa using LinearMap.mem_ker.1 (hker hm)
    have := (linearIndependent_finSnoc.2 ⟨(X.framing s₀).2, hx⟩).fintype_card_le_finrank
    simpa using this
  refine Collar.isWallModel_timedRows h (fun l hl ↦ ?_) ⟨R, hb⟩ ⟨R', fun x s hx ↦ ?_⟩
  · omega
  · have hy := hx (Fin.last j)
    have hmem : (x (Fin.last j), s) ∈ Icc (-R) R ×ˢ (univ : Set P) :=
      ⟨⟨by linarith [(abs_le.1 (hb (Fin.last j).castSucc s).1).1, hy.1],
        by linarith [(abs_le.1 (hb (Fin.last j).castSucc s).2).2, hy.2]⟩, trivial⟩
    exact (abs_le.1 ((Real.norm_eq_abs _).symm.trans_le (hR' _ (mem_image_of_mem _ hmem)))).1

variable [T2Space P] {a : SimplexCategory} (g : C(Canon.TopologicalSimplex a.len, P))

/-- The family of straight data with the positions of the wall. -/
def wallStraightFamily (h : IsInHyperplane X) :
    StructuredFamily (fieldStructure (labelType (j + 2))) m k a :=
  (isWallModel_straightData h).family X.isProfileModel
    (framingLabel X.framing).continuous.continuousOn g

/-- **It is collared.** -/
theorem hasCollar_wallStraightFamily (h : IsInHyperplane X) :
    HasCollar (wallStraightFamily g h) :=
  (isWallModel_straightData h).hasCollar_family X.isProfileModel _ g fun _ _ ↦ rfl

/-- It is natural in the simplices of parameters. -/
theorem wallStraightFamily_comp_map (h : IsInHyperplane X) {b : SimplexCategory} (f : b ⟶ a) :
    wallStraightFamily (g.comp (Canon.TopologicalSimplex.map f)) h =
      (wallStraightFamily g h).reindex some (fun _ ↦ OrderHom.id) f :=
  (isWallModel_straightData h).family_comp_map X.isProfileModel _ g f

/-- Data with the same colour, intervals, fold and framings along two simplices of parameters give
the same family. -/
theorem wallStraightFamily_congr [T2Space P'] [CompactSpace P'] {Y : StraightData P' k m i}
    (g' : C(Canon.TopologicalSimplex a.len, P')) (h : IsInHyperplane X) (h' : IsInHyperplane Y)
    (hc : X.colour = Y.colour) (hI : X.grid.grid g = Y.grid.grid g')
    (hμ : ∀ x s, Y.profile (x, g' s) = X.profile (x, g s))
    (hB : ∀ s, Y.framing (g' s) = X.framing (g s)) :
    wallStraightFamily g h = wallStraightFamily g' h' := by
  refine IsWallModel.family_congr _ _ _ _ _ _ _ _ (congrArg some hc) hI (fun u s ↦ ?_)
    fun u s _ ↦ ⟨rfl, funext fun l ↦ ?_⟩
  · refine funext fun r ↦ ?_
    cases r using Fin.lastCases with
    | last => simp [foldProfile, hμ, hB]
    | cast r => simp [hB]
  · simp [framingLabel, hB]

end Data

variable {j : ℕ} {p : Fin (j + 2)} {d : Local.Index (j + 2)}

/-- **A straightening of the stars with their fold on the wall**: a chain of deformations keeping
the classes, from the inclusion to the families on the wall of natural straight data with framings
in the hyperplane. -/
structure IsFoldStraightening {n : ℕ}
    (H : Fin (n + 1) → Sweep (foldStarPart p d : SSet.{0}) ((fieldBord (labelType (j + 2))).obj d))
    (T : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, (foldStarPart p d : SSet.{0}).obj L →
      StraightData (Canon.TopologicalSimplex L.unop.len) (fun r ↦ (d.2.unop r).len)
        (Bridge.toCanonGamma.obj d.1).card ((p : ℕ) + 1)) : Prop where
  /-- Each deformation keeps the classes. -/
  keeps : ∀ l, KeepsFoldClasses (H l)
  /-- The first starts at the inclusion. -/
  start : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : (foldStarPart p d : SSet.{0}).obj L),
    (H 0).value x (b := L.unop.len) ((ContinuousMap.id _).prodMk (ContinuousMap.const _ 0)) = x.1
  /-- Each starts where the one before ends. -/
  link : ∀ (l : Fin n) ⦃L : SimplexCategoryᵒᵖ⦄ (x : (foldStarPart p d : SSet.{0}).obj L),
    (H l.succ).value x (b := L.unop.len) ((ContinuousMap.id _).prodMk (ContinuousMap.const _ 0)) =
      (H l.castSucc).value x (b := L.unop.len)
        ((ContinuousMap.id _).prodMk (ContinuousMap.const _ 1))
  /-- The framings lie in the hyperplane. -/
  hyperplane : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : (foldStarPart p d : SSet.{0}).obj L),
    IsInHyperplane (T x)
  /-- The last vectors are orthogonal to the others. -/
  orth : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : (foldStarPart p d : SSet.{0}).obj L) (s)
    (b : Fin (p : ℕ)),
      dotProduct (((T x).framing s).1 b.castSucc) (((T x).framing s).1 (Fin.last (p : ℕ))) = 0
  /-- The last ends at the families of the data on the wall. -/
  finish : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : (foldStarPart p d : SSet.{0}).obj L),
    (H (Fin.last n)).value x (b := L.unop.len)
        ((ContinuousMap.id _).prodMk (ContinuousMap.const _ 1)) =
      wallStraightFamily (a := L.unop) (ContinuousMap.id _) (hyperplane x)
  /-- The data agree on faces. -/
  natural : StraightData.IsNatural T

/-- **A path of links to the families of natural straight data on the wall is a straightening.** -/
theorem exists_isFoldStraightening_of_transGen {g : FoldValues p d}
    (h : TransGen FoldLink (fun _ x ↦ x.1 : FoldValues p d) g)
    {T : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, (foldStarPart p d : SSet.{0}).obj L →
      StraightData (Canon.TopologicalSimplex L.unop.len) (fun r ↦ (d.2.unop r).len)
        (Bridge.toCanonGamma.obj d.1).card ((p : ℕ) + 1)}
    (hT : StraightData.IsNatural T)
    (hhyp : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : (foldStarPart p d : SSet.{0}).obj L),
      IsInHyperplane (T x))
    (horth : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : (foldStarPart p d : SSet.{0}).obj L) (s)
      (b : Fin (p : ℕ)),
        dotProduct (((T x).framing s).1 b.castSucc) (((T x).framing s).1 (Fin.last (p : ℕ))) = 0)
    (hg : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : (foldStarPart p d : SSet.{0}).obj L),
      g x = wallStraightFamily (a := L.unop) (ContinuousMap.id _) (hhyp x)) :
    ∃ (n : ℕ) (H : Fin (n + 1) →
        Sweep (foldStarPart p d : SSet.{0}) ((fieldBord (labelType (j + 2))).obj d)),
      IsFoldStraightening H T := by
  obtain ⟨n, H, hk, hs, hl, hf⟩ := exists_chain_of_transGen h
  exact ⟨n, H, hk, hs, hl, hhyp, horth, fun L x ↦ (hf x).trans (hg x), hT⟩

end CobordismProgram.Transfer
