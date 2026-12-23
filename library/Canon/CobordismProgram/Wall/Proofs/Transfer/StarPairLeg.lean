import Canon.CobordismProgram.Wall.Proofs.Transfer.StarPairModel

/-!
# The leg of the pairs of a step of births along the wall

Let a straightening of the stars with their fold on the wall end at straight data on the wall with
orthogonal last vectors.  It keeps the pairs, so these deform to straight data on the wall with two
critical points, whose slots are the sides of their intervals, so to the long boxes at these slots
with their framings.  So the starts of the moving long boxes give the pairs on the wall up to weak
equivalence.

## Main results

* `CobordismProgram.Transfer.isSideMap_wallSlot`: the slot gives the sides.
* `CobordismProgram.Transfer.IsFoldStraightening.exists_isHomotopic_wallPairPart`: the pairs
  straighten inside their part.
* `CobordismProgram.Transfer.IsFoldStraightening.isWeakEquivalence_fromPreimage_wallPairPart`:
  the leg.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Matrix Canon Canon.Bordism HigherCat
open CobordismLow
open CobordismLow.Local (Index Sub part corep boundary vertexMap)
open CobordismLow.Opens (fieldBord)
open CobordismLow.Sites (Sweep HasTwoCriticalPoints slot_eq_one_iff)
open CobordismGeneral (labelType)
open CobordismGeneral.Generation (StraightData cubeIndex IsPairFamilies slotModel slotMap_apply
  slotAt)
open CobordismProgram.Collar (collarSub wallBendFamilies)
open CobordismProgram.Relative (wallPairPart)

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismProgram.Transfer

variable {j k : ℕ} {hk : k + 1 ≤ j + 1} {d : Index (j + 2)}

/-- **The slot of straight data on the wall with two critical points gives the sides** of their
intervals. -/
theorem isSideMap_wallSlot {L : SimplexCategoryᵒᵖ}
    {X : StraightData (Canon.TopologicalSimplex L.unop.len) (fun r ↦ (d.2.unop r).len)
      (Bridge.toCanonGamma.obj d.1).card (k + 1)}
    (hh : IsInHyperplane X) (h2 : HasTwoCriticalPoints X.profile X.left X.right)
    (z : (wallPairPart (⟨k, hk.trans (Nat.le_succ _)⟩ : Fin (j + 2))
      (collarSub (j + 1)) d : SSet.{0}).obj L)
    (e : z.1 = wallStraightFamily (a := L.unop) (ContinuousMap.id _) hh) :
    X.IsSideMap h2 fun r ↦ vertexMap
      ((wallPairSlotReading (⟨k, hk.trans (Nat.le_succ _)⟩ : Fin (j + 2)) d).app L z).1.1 r := by
  obtain ⟨z, hz⟩ := z
  subst e
  set p : Fin (j + 2) := ⟨k, hk.trans (Nat.le_succ _)⟩
  have h := isPairFamilies_wallPairPart p d (collarSub (j + 1))
  let w : (wallPairPart p (collarSub (j + 1)) d : SSet.{0}).obj L := ⟨_, hz⟩
  set t := ((wallPairSlotReading p d).app L w).1
  -- the times of the new point over a parameter
  have key : ∀ s, ∃ time : Fin (j + 2) → ℝ,
      (∀ r c, vertexMap t.1 r c = (1 : Fin 2) ↔ time r < X.grid.lo r c s) ∧
      (∀ r : Fin (j + 2), (r : ℕ) < j → time r = 0) ∧
      time (Fin.last j).castSucc = X.straight.fold.lowerCritical h2 s ∧
      time (Fin.last (j + 1)) = X.profile (X.straight.fold.lowerCritical h2 s, s) := fun s ↦ by
    obtain ⟨hnew, hs⟩ := h.hasOneNewPoint.newSection_spec w s
    set y := h.hasOneNewPoint.newSection w s
    obtain ⟨x, hxs, hxt, hcx, hMx, -, -⟩ := exists_straight_newPoint hk rfl hz y hnew
    obtain ⟨c, -, -, hlow, hpen, hlast⟩ := X.exists_axis_of_isCentre _ x hcx
    have hcrit := X.time_eq_lowerCritical _ x hcx hMx h2
    have hslot : t.1 = slotAt w.1 y :=
      slotMap_apply (h.hasOneNewPoint.isSiteMarking IsPairFamilies.isPointProperty_old) w hnew
    simp only [ContinuousMap.id_apply, hxs, hxt] at hlast hcrit hlow hpen
    simp only [hs] at hlast hcrit
    refine ⟨y.1.1.2, fun r v ↦ ?_, hlow, hcrit, ?_⟩
    · rw [hslot, CobordismGeneral.Generation.vertexMap_slotAt, slot_eq_one_iff]
      change y.1.1.2 r < X.grid.lo r v y.1.2 ↔ _
      rw [hs]
    · rw [hlast, ← hpen, hcrit]
  refine ⟨fun r hr c s ↦ ?_, fun c s ↦ ?_, fun c s ↦ ?_⟩
  · obtain ⟨time, ht, hlow, -, -⟩ := key s
    exact (ht r c).trans (by rw [hlow r hr])
  · obtain ⟨time, ht, -, hpen, -⟩ := key s
    refine (ht _ c).trans ?_
    obtain ⟨hp, hc, hq, -, -⟩ := X.straight.fold.critical_spec h2 s
    rw [hpen]
    exact ⟨fun hlt ↦ (X.straight.fold.first s c).resolve_left fun hle ↦
        (hlt.trans (X.grid.lo_lt_hi (Fin.last j).castSucc c s)).not_ge (hle.trans hp.le),
      fun hle ↦ (hc.trans hq).trans_le hle⟩
  · obtain ⟨time, ht, -, -, hlast⟩ := key s
    exact (ht _ c).trans (by rw [hlast])

namespace IsFoldStraightening

variable {n : ℕ}
  {H : Fin (n + 1) → Sweep (foldStarPart (⟨k, hk.trans (Nat.le_succ _)⟩ : Fin (j + 2)) d :
      SSet.{0}) ((fieldBord (labelType (j + 2))).obj d)}
  {T : ∀ ⦃L : SimplexCategoryᵒᵖ⦄,
      (foldStarPart (⟨k, hk.trans (Nat.le_succ _)⟩ : Fin (j + 2)) d : SSet.{0}).obj L →
    StraightData (Canon.TopologicalSimplex L.unop.len) (fun r ↦ (d.2.unop r).len)
      (Bridge.toCanonGamma.obj d.1).card (k + 1)}
  (h : IsFoldStraightening H T)
include h

/-- **The pairs straighten inside their part.** -/
theorem exists_isHomotopic_wallPairPart :
    ∃ v : (wallPairPart (⟨k, hk.trans (Nat.le_succ _)⟩ : Fin (j + 2))
          (collarSub (j + 1)) d : SSet.{0}) ⟶
        (wallPairPart (⟨k, hk.trans (Nat.le_succ _)⟩ : Fin (j + 2))
          (collarSub (j + 1)) d : SSet.{0}),
      (∀ ⦃L : SimplexCategoryᵒᵖ⦄ x,
        (v.app L x).1 = wallStraightFamily (a := L.unop) (ContinuousMap.id _)
          (h.hyperplane ⟨x.1, wallPairPart_le_foldStarPart _ L x.2⟩)) ∧
      Canon.IsHomotopic (𝟙 _) v := by
  set S := wallPairPart (⟨k, hk.trans (Nat.le_succ _)⟩ : Fin (j + 2)) (collarSub (j + 1)) d
  have hle : S ≤ foldStarPart _ d := wallPairPart_le_foldStarPart _
  let inS : ∀ _ : Fin (n + 1), Sweep (S : SSet.{0}) (S : SSet.{0}) := fun l ↦
    ((H l).comp (SSet.Subcomplex.homOfLE hle)).lift S fun L x _ w ↦ (h.keeps l).pair _ x.2 w
  have hh : ∀ l, Canon.IsHomotopic (𝟙 (S : SSet.{0})) (inS l).finish := fun l ↦ by
    induction l using Fin.induction with
    | zero => exact (inS 0).isHomotopic_finish fun L x ↦ Subtype.ext (h.start _)
    | succ l ih =>
      exact ih.trans ((inS l.succ).isHomotopic_finish fun L x ↦ Subtype.ext (h.link l _))
  exact ⟨_, fun L x ↦ h.finish _, hh (Fin.last n)⟩

/-- **The leg of the pairs along the wall**: after a straightening the starts of the moving long
boxes give the pairs on the wall up to weak equivalence. -/
theorem isWeakEquivalence_fromPreimage_wallPairPart :
    Canon.IsWeakEquivalence (CategoryTheory.Subfunctor.fromPreimage
      (wallPairPart (⟨k, hk.trans (Nat.le_succ _)⟩ : Fin (j + 2)) (collarSub (j + 1)) d)
      ((Local.DiagonalCylinder.start _ ≫ wallBendFamilies j hk).app d)) := by
  let p : Fin (j + 2) := ⟨k, hk.trans (Nat.le_succ _)⟩
  let K : SSet.{0} := (wallPairPart p (collarSub (j + 1)) d : SSet.{0})
  let T' : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, K.obj L → StraightData (Canon.TopologicalSimplex L.unop.len)
      (fun r ↦ (d.2.unop r).len) (Bridge.toCanonGamma.obj d.1).card (k + 1) := fun L x ↦
    T ⟨x.1, wallPairPart_le_foldStarPart p L x.2⟩
  have hT : StraightData.IsNatural T' :=
    ⟨fun _ _ f x ↦ h.natural.colour f ⟨x.1, _⟩, fun _ _ f x ↦ h.natural.grid f ⟨x.1, _⟩,
      fun _ _ f x ↦ h.natural.profile f ⟨x.1, _⟩, fun _ _ f x ↦ h.natural.left f ⟨x.1, _⟩,
      fun _ _ f x ↦ h.natural.right f ⟨x.1, _⟩, fun _ _ f x ↦ h.natural.framing f ⟨x.1, _⟩⟩
  obtain ⟨v, hv, hidv⟩ := exists_isHomotopic_wallPairPart (hk := hk) h
  have hhyp : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : K.obj L), IsInHyperplane (T' x) :=
    fun L x ↦ h.hyperplane _
  have horth : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : K.obj L) (s) (b : Fin k),
      ((T' x).framing s).1 b.castSucc ⬝ᵥ ((T' x).framing s).1 (Fin.last k) = 0 :=
    fun L x ↦ h.orth _
  -- two critical points and the sides
  have h2 : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : K.obj L),
      HasTwoCriticalPoints (T' x).profile (T' x).left (T' x).right := fun L x ↦
    (wallStraightFamily_mem_wallPairPart_iff (p := p) (a := L.unop) (ContinuousMap.id _) (hhyp x)
      fun s ↦ horth x s).1 (hv x ▸ (v.app L x).2)
  let θ : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, K.obj L →
      ∀ r, Fin ((d.2.unop r).len + 1) →o Fin ((cubeIndex (j + 2) r).len + 1) := fun L x r ↦
    vertexMap ((wallPairSlotReading p d).app L (v.app L x)).1.1 r
  have hθ : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : K.obj L), (T' x).IsSideMap (h2 x) (θ x) := fun L x ↦
    isSideMap_wallSlot (hk := hk) (hhyp x) (h2 x) (v.app L x) (hv x)
  refine isWeakEquivalence_fromPreimage_wallBendStart hk ?_
  -- straight data deform to the boxes at their slots and framings
  let m := wallPairSlotReading p d ≫
    slotModel (Local.DiagonalCylinder.start _ ≫ wallBendFamilies j hk)
      fun t u ↦ start_wallBendFamilies_mem_wallPairPart hk t u
  have hbox : Canon.IsHomotopic v (v ≫ m) := by
    refine isHomotopic_wallBoxData hT hθ hhyp (wallPairPart p (collarSub (j + 1)) d)
      (fun {L} x W hW hWT hW2 b w ↦ (wallStraightFamily_mem_wallPairPart_iff (p := p)
        (a := ⦋b⦌) w hW fun s b' ↦ by rw [hWT]; exact horth x _ b').2 fun s ↦ hW2 (w s))
      v (v ≫ m) (fun L x ↦ hv x) fun L x ↦ ?_
    have hmem : wallStraightFamily (a := L.unop) (ContinuousMap.id _) (hhyp x) ∈
        (wallPairPart p (collarSub (j + 1)) d).obj L := hv x ▸ (v.app L x).2
    have e : (v.app L x : K.obj L) = ⟨_, hmem⟩ := Subtype.ext (hv x)
    rw [NatTrans.comp_app, ConcreteCategory.comp_apply, e]
    exact wallPairSlotReading_slotModel hk (ContinuousMap.id _) (hhyp x) (fun s ↦ horth x s) hmem
      (hθ x)
  have hm : Canon.IsHomotopic (v ≫ m) m := by simpa using hidv.symm.postcomp m
  exact ((hidv.trans hbox).trans hm).symm

end IsFoldStraightening

end CobordismProgram.Transfer
