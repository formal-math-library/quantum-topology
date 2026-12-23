import Canon.CobordismGeneral.Generation.Proofs.Legs.PairModel
import Canon.CobordismGeneral.Generation.Proofs.Legs.StarChain
import Canon.CobordismGeneral.Generation.Proofs.Legs.StraightStandardSweep

/-!
# The leg of the pairs of a step of births

Let a straightening of the star part end at straight data whose last vectors are orthogonal to the
others.  Then the new star families of the middle deform to straight data with two critical
points, whose slots are the sides of their intervals, so to the long boxes at these slots with
their framings.  So the starts of the moving long boxes give the new star families up to weak
equivalence.

## Main results

* `CobordismGeneral.Generation.StraightData.isSideMap_slot`: the slot gives the sides.
* `CobordismGeneral.Generation.IsStarStraightening.isWeakEquivalence_fromPreimage_pairPart`: the
  leg.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Matrix Canon Canon.Bordism HigherCat
open CobordismLow
open CobordismLow.Local (Index Sub part corep boundary vertexMap)
open CobordismLow.Opens (fieldBord)
open CobordismLow.Sites (Sweep HasTwoCriticalPoints slot_eq_one_iff)

noncomputable section

namespace CobordismGeneral.Generation

variable {j k : ℕ} {hk : k + 1 ≤ j + 2} {d : Index (j + 2)}

/-- **The slot of straight data with two critical points gives the sides** of their intervals. -/
theorem StraightData.isSideMap_slot {L : SimplexCategoryᵒᵖ}
    (X : StraightData (Canon.TopologicalSimplex L.unop.len) (fun r ↦ (d.2.unop r).len)
      (Bridge.toCanonGamma.obj d.1).card (k + 1))
    (h2 : HasTwoCriticalPoints X.profile X.left X.right)
    (z : (axisPairs hk d : SSet.{0}).obj L)
    (e : z.1 = X.family (a := L.unop) (ContinuousMap.id _)) :
    X.IsSideMap h2 fun r ↦ vertexMap
      ((isPairFamilies_axisPairs hk d).pairReading.app L z).1.1 r := by
  obtain ⟨z, hz⟩ := z
  subst e
  set h := isPairFamilies_axisPairs hk d
  let w : (axisPairs hk d : SSet.{0}).obj L := ⟨_, hz⟩
  set t := (h.pairReading.app L w).1
  -- the times of the new point over a parameter
  have key : ∀ s, ∃ time : Fin (j + 2) → ℝ,
      (∀ r c, vertexMap t.1 r c = (1 : Fin 2) ↔ time r < X.grid.lo r c s) ∧
      (∀ r : Fin (j + 2), (r : ℕ) < j → time r = 0) ∧
      time (Fin.last j).castSucc = X.straight.fold.lowerCritical h2 s ∧
      time (Fin.last (j + 1)) = X.profile (X.straight.fold.lowerCritical h2 s, s) := fun s ↦ by
    obtain ⟨hnew, hs⟩ := h.hasOneNewPoint.newSection_spec w s
    set y := h.hasOneNewPoint.newSection w s
    have hy : IsCentre (X.family (a := L.unop) (ContinuousMap.id _)) y.1.1 y.1.2 :=
      isCentre_of_not_isCriticalIn hnew.2
    have hM := h.isCriticalIn_isMorse y hz hnew
    obtain ⟨c, -, -, hlow, hpen, hlast⟩ := X.exists_axis_of_isCentre _ y hy
    have hcrit := X.time_eq_lowerCritical _ y hy hM h2
    have hslot : t.1 = slotAt w.1 y :=
      slotMap_apply (h.hasOneNewPoint.isSiteMarking IsPairFamilies.isPointProperty_old) w hnew
    simp only [ContinuousMap.id_apply, hs] at hlast hcrit
    refine ⟨y.1.1.2, fun r v ↦ ?_, hlow, hcrit, ?_⟩
    · rw [hslot, Generation.vertexMap_slotAt, slot_eq_one_iff]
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

namespace IsStarStraightening

variable {n : ℕ}
  {H : Fin (n + 1) → Sweep (starPart (⟨k, hk⟩ : Fin (j + 2))
      (fun J : CriticalData (j + 1 + 1) ↦ J.IsAllowed (k + 1) ∧ J.IsAxisSlope k) d : SSet.{0})
    ((fieldBord (labelType (j + 2))).obj d)}
  {T : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, (starPart (⟨k, hk⟩ : Fin (j + 2))
      (fun J : CriticalData (j + 1 + 1) ↦ J.IsAllowed (k + 1) ∧ J.IsAxisSlope k) d :
        SSet.{0}).obj L →
    StraightData (Canon.TopologicalSimplex L.unop.len) (fun r ↦ (d.2.unop r).len)
      (Bridge.toCanonGamma.obj d.1).card (k + 1)}

/-- **The leg of the pairs**: after a straightening to data with orthogonal last vectors the
starts of the moving long boxes give the new star families of the middle up to weak
equivalence. -/
theorem isWeakEquivalence_fromPreimage_pairPart (h : IsStarStraightening H T)
    (horth : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ x s (b : Fin k),
      ((T (L := L) x).framing s).1 b.castSucc ⬝ᵥ ((T x).framing s).1 (Fin.last k) = 0) :
    Canon.IsWeakEquivalence (CategoryTheory.Subfunctor.fromPreimage
      (axisPairs hk d)
      ((Local.DiagonalCylinder.start _ ≫ bendFamilies j k hk).app d)) := by
  have hQ : ∀ J : CriticalData (j + 1 + 1),
      J.IsAllowed (k + 1) ∧ J.IsAxisSlope k → J.IsAllowed (k + 1) := fun _ hJ ↦ hJ.1
  have hP := isPairFamilies_axisPairs hk d
  let K : SSet.{0} := (axisPairs hk d : SSet.{0})
  let T' : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, K.obj L → StraightData (Canon.TopologicalSimplex L.unop.len)
      (fun r ↦ (d.2.unop r).len) (Bridge.toCanonGamma.obj d.1).card (k + 1) := fun L x ↦
    T ⟨x.1, ((mem_pairPart_iff hQ x.1).1 x.2).1⟩
  have hT : StraightData.IsNatural T' :=
    ⟨fun _ _ f x ↦ h.natural.colour f ⟨x.1, _⟩, fun _ _ f x ↦ h.natural.grid f ⟨x.1, _⟩,
      fun _ _ f x ↦ h.natural.profile f ⟨x.1, _⟩, fun _ _ f x ↦ h.natural.left f ⟨x.1, _⟩,
      fun _ _ f x ↦ h.natural.right f ⟨x.1, _⟩, fun _ _ f x ↦ h.natural.framing f ⟨x.1, _⟩⟩
  obtain ⟨v, hv, hidv⟩ := h.exists_isHomotopic_pairPart hQ
  have horth' : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : K.obj L) (s) (b : Fin k),
      ((T' x).framing s).1 b.castSucc ⬝ᵥ ((T' x).framing s).1 (Fin.last k) = 0 :=
    fun L x ↦ horth _
  -- two critical points and the sides
  have h2 : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : K.obj L),
      HasTwoCriticalPoints (T' x).profile (T' x).left (T' x).right := fun L x ↦
    ((T' x).family_mem_pairPart_iff (p := (⟨k, hk⟩ : Fin (j + 2))) (a := L.unop)
      (ContinuousMap.id _) fun s ↦ horth' x s).1 (hv x ▸ (v.app L x).2)
  let θ : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, K.obj L →
      ∀ r, Fin ((d.2.unop r).len + 1) →o Fin ((cubeIndex (j + 2) r).len + 1) := fun L x r ↦
    vertexMap (hP.pairReading.app L (v.app L x)).1.1 r
  have hθ : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : K.obj L), (T' x).IsSideMap (h2 x) (θ x) := fun L x ↦
    (T' x).isSideMap_slot (h2 x) (v.app L x) (hv x)
  refine isWeakEquivalence_fromPreimage_bendStart hk d ?_
  -- straight data deform to the boxes at their slots and framings
  set m := hP.pairReading ≫ slotModel (Local.DiagonalCylinder.start _ ≫ bendFamilies j k hk)
    fun t u ↦ start_bendFamilies_mem_pairPart hk t u
  have hbox : Canon.IsHomotopic v (v ≫ m) := by
    refine StraightData.isHomotopic_boxData hT hθ (axisPairs hk d)
      (fun {L} x W hW _ hW2 b w ↦ (W.family_mem_pairPart_iff (p := (⟨k, hk⟩ : Fin (j + 2)))
        (a := ⦋b⦌) w fun s b' ↦ by rw [hW]; exact horth' x _ b').2 fun s ↦ hW2 (w s))
      v (v ≫ m) (fun L x ↦ hv x) fun L x ↦ ?_
    have hmem : (T' x).family (a := L.unop) (ContinuousMap.id _) ∈
        (axisPairs hk d).obj L := hv x ▸ (v.app L x).2
    refine Eq.trans (congrArg (fun z ↦ (m.app L z).1) (Subtype.ext (hv x) : v.app L x = ⟨_, hmem⟩))
      ((T' x).pairReading_slotModel hk _ (fun s ↦ horth' x s) hmem (hθ x))
  have hm : Canon.IsHomotopic (v ≫ m) m := by simpa using hidv.symm.postcomp m
  exact ((hidv.trans hbox).trans hm).symm

end IsStarStraightening

end CobordismGeneral.Generation
