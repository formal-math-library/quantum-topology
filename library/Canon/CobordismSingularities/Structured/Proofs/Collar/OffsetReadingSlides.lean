import Canon.CobordismSingularities.Structured.Proofs.Collar.OffsetReadingExtend
import Canon.CobordismSingularities.Structured.Proofs.Collar.OffsetReadingWalls

/-!
# Moving the small radial coordinates of the points of links

Within the width of the bands the offset of a point of a link has the small radial coordinates of
the point, and when these coordinates are pushed towards zero the offset moves by the same
amounts.

## Main results

* `IsIdentificationOn.pointWall_point_eq`: one offset for each point.
* `IsIdentificationOn.update_pointWall`: one coordinate moved.
* `IsIdentificationOn.shrink_pointWall`: all small coordinates pushed.
-/

open CategoryTheory Set Canon.Bordism
open CobordismSingularities.Structured.Excision (ConfigShape Walls IsLinkData)
open HigherBord (extendZero)
open scoped Topology

noncomputable section

namespace CobordismSingularities.Collar

open CobordismLow

variable {n k m : ℕ} {K : Fin n → ℕ} {a : SimplexCategory} {X : ConfigShape n (k + 1)}
  {σ : StructuredFamily
    (fieldStructure (classType (pointShape n k) (X.Frame (Fin.last k).succ))) m K a}
  {ω : Point n a.len → X.Frame (Fin.last k).succ → Walls n}
  {Q : Set (Canon.TopologicalSimplex a.len)}
  {x : Point n a.len} {v : Excision.ConfigValue (pointShape n k)}
  {u : X.Frame (Fin.last k).succ} {j : Fin (k + 1)}

/-- At a point the walls move with the small radial coordinates: what a width of the bands
gives. -/
def HasSlides (ω : Point n a.len → X.Frame (Fin.last k).succ → Walls n) (x : Point n a.len)
    (u : X.Frame (Fin.last k).succ) (c : ℝ) : Prop :=
  (∀ (i : Fin k) (j : Fin (k + 1)), j ≤ i.castSucc → ∀ e r,
      (e, r) ∈ X.link (Fin.last k) u j → e (radialCoord k i) < c → InCollar u i j c e) ∧
    ∀ (i : Fin k) (j : Fin (k + 1)), j ≤ i.castSucc → ∀ e U pt V,
      ((e, U), (linkEmb (k + 1) k pt, linkEmb (k + 1) k V)) ∈ pointWalls ω x u j →
      e (radialCoord k i) = 0 → ∀ r b : ℝ, 0 ≤ r → r < c →
        ((Pi.single (radialCoord k i) r + e, (Pi.single (radialCoord k i) b, 0) + U),
          (linkEmb (k + 1) k (Pi.single (radialCoord k i) r + pt),
            linkEmb (k + 1) k (Pi.single (radialCoord k i) b + V))) ∈ pointWalls ω x u j

variable (hω : IsIdentificationOn σ ω Q) (hl : IsLiftOver σ x v u) (hQ : x.2 ∈ Q)
include hω hl hQ

/-- A point of a link has one offset. -/
theorem IsIdentificationOn.pointWall_point_eq {e : ℕ → ℝ} {U U' : Ambient n} {o o'}
    (h : ((e, U), o) ∈ pointWalls ω x u j) (h' : ((e, U'), o') ∈ pointWalls ω x u j) :
    o.1 = o'.1 :=
  (hω.isWalls_pointWalls hl hQ).point_eq j e U U' o.1 o'.1 o.2 o'.2 h h'

/-- **One coordinate moved.** -/
theorem IsIdentificationOn.update_pointWall (hX : IsLinkData X) {c : ℝ}
    (hs : HasSlides ω x u c) {i : Fin k} (hji : j ≤ i.castSucc) {e : ℕ → ℝ} {rep}
    (he : (e, rep) ∈ X.link (Fin.last k) u j) (hec : e (radialCoord k i) < c) {t : ℝ}
    (ht : 0 ≤ t) (htc : t < c) :
    (∃ rep', (Function.update e (radialCoord k i) t, rep') ∈ X.link (Fin.last k) u j) ∧
      ∀ U o, ((e, U), o) ∈ pointWalls ω x u j →
        linkBack k o.1 (radialCoord k i) = e (radialCoord k i) ∧
        ∀ U' o', ((Function.update e (radialCoord k i) t, U'), o') ∈ pointWalls ω x u j →
          linkBack k o'.1 = Function.update (linkBack k o.1) (radialCoord k i) t := by
  have he0 : 0 ≤ e (radialCoord k i) :=
    hX.nonneg he (StrataSmoothing.radialCoord_lt hji)
  have hc := (hs.1 i j hji e rep he hec).slide
  refine ⟨hc t ht htc, fun U o ho ↦ ?_⟩
  obtain ⟨rep₀, he₀⟩ := hc 0 le_rfl (he0.trans_lt hec)
  obtain ⟨pt, V, hw⟩ := hω.exists_pointWall hl hQ he₀ (Submodule.zero_mem _)
  have hpt0 : pt (radialCoord k i) = 0 := by
    have := (hω.pointWall_eq_zero_iff hl hQ hji hw).1 (by simp)
    simpa [linkBack, linkEmb_apply_linkCoord k.le_succ] using this
  have hmove : ∀ s, 0 ≤ s → s < c → ∀ U' o',
      ((Function.update e (radialCoord k i) s, U'), o') ∈ pointWalls ω x u j →
        linkBack k o'.1 = Function.update pt (radialCoord k i) s := by
    intro s hs0 hsc U' o' ho'
    have h := hs.2 i j hji _ _ pt V hw (by simp) s 0 hs0 hsc
    rw [show Pi.single (radialCoord k i) s + Function.update e (radialCoord k i) (0 : ℝ) =
      Function.update e (radialCoord k i) s from funext fun p ↦ by
        by_cases hp : p = radialCoord k i
        · subst hp; simp
        · simp [hp]] at h
    rw [hω.pointWall_point_eq hl hQ ho' h]
    funext p
    show linkEmb (k + 1) k _ (linkCoord (k + 1) k p) = _
    rw [linkEmb_apply_linkCoord k.le_succ]
    by_cases hp : p = radialCoord k i
    · subst hp; simp [hpt0]
    · simp [hp]
  have hb := hmove _ he0 hec U o (by rwa [Function.update_eq_self])
  refine ⟨by rw [hb, Function.update_self], fun U' o' ho' ↦ ?_⟩
  rw [hmove t ht htc U' o' ho', hb, Function.update_idem]

/-- **All small coordinates pushed.** -/
theorem IsIdentificationOn.shrink_pointWall (hX : IsLinkData X) {c : ℝ} (hc : 0 < c)
    (hs : HasSlides ω x u c) {e : ℕ → ℝ} {rep} (he : (e, rep) ∈ X.link (Fin.last k) u j) :
    (∃ rep', ((fun q ↦ if q < k - (j : ℕ) then cornerShrink c (e q) else e q), rep') ∈
        X.link (Fin.last k) u j) ∧
      ∀ U o, ((e, U), o) ∈ pointWalls ω x u j →
        (∀ q < k - (j : ℕ), e q < c → linkBack k o.1 q = e q) ∧
        ∀ U' o', (((fun q ↦ if q < k - (j : ℕ) then cornerShrink c (e q) else e q), U'), o') ∈
            pointWalls ω x u j → ∀ p,
          linkBack k o.1 p - linkBack k o'.1 p =
            e p - if p < k - (j : ℕ) then cornerShrink c (e p) else e p := by
  classical
  let E : Finset (Fin k) → ℕ → ℝ := fun s q ↦
    if ∃ i ∈ s, j ≤ i.castSucc ∧ radialCoord k i = q then cornerShrink c (e q) else e q
  suffices H : ∀ s, (∃ rep', (E s, rep') ∈ X.link (Fin.last k) u j) ∧
      ∀ U o, ((e, U), o) ∈ pointWalls ω x u j → ∀ U' o', ((E s, U'), o') ∈ pointWalls ω x u j →
        ∀ p, linkBack k o.1 p - linkBack k o'.1 p = e p - E s p by
    have huniv : E Finset.univ = fun q ↦ if q < k - (j : ℕ) then cornerShrink c (e q) else e q := by
      funext q
      refine if_congr ⟨?_, fun hq ↦ ?_⟩ rfl rfl
      · rintro ⟨i, -, hji, rfl⟩
        exact StrataSmoothing.radialCoord_lt hji
      · obtain ⟨i, hji, hi⟩ := StrataSmoothing.exists_radialCoord_eq (j := j) hq
        exact ⟨i, Finset.mem_univ i, hji, hi⟩
    refine ⟨huniv ▸ (H Finset.univ).1, fun U o ho ↦ ⟨fun q hq hqc ↦ ?_, ?_⟩⟩
    · obtain ⟨i, hji, rfl⟩ := StrataSmoothing.exists_radialCoord_eq (j := j) hq
      exact ((hω.update_pointWall hl hQ hX hs hji he hqc le_rfl hc).2 U o ho).1
    · have := (H Finset.univ).2 U o ho
      rwa [huniv] at this
  intro s
  induction s using Finset.induction_on with
  | empty =>
    have : E ∅ = e := funext fun q ↦ by simp [E]
    rw [this]
    exact ⟨⟨rep, he⟩, fun U o ho U' o' ho' p ↦ by
      rw [hω.pointWall_point_eq hl hQ ho ho', sub_self, sub_self]⟩
  | insert i s hi ih =>
    obtain ⟨⟨rep', he'⟩, hdiff⟩ := ih
    have hrad : ∀ i' : Fin k, radialCoord k i' = radialCoord k i → i' = i := fun i' h ↦ by
      have h₁ := i'.isLt
      have h₂ := i.isLt
      unfold radialCoord at h
      exact Fin.ext (by omega)
    by_cases hcase : j ≤ i.castSucc ∧ e (radialCoord k i) < c
    · obtain ⟨hji, hec⟩ := hcase
      set t := cornerShrink c (e (radialCoord k i))
      have hEi : E s (radialCoord k i) = e (radialCoord k i) := if_neg <| by
        rintro ⟨i', hi', -, h'⟩
        exact hi (hrad i' h' ▸ hi')
      have hE : E (insert i s) = Function.update (E s) (radialCoord k i) t := by
        funext q
        by_cases hq : q = radialCoord k i
        · subst hq
          rw [Function.update_self]
          exact if_pos ⟨i, Finset.mem_insert_self i s, hji, rfl⟩
        · rw [Function.update_of_ne hq]
          refine if_congr ⟨?_, fun ⟨i', hi', h⟩ ↦ ⟨i', Finset.mem_insert_of_mem hi', h⟩⟩ rfl rfl
          rintro ⟨i', hi', h⟩
          exact ⟨i', (Finset.mem_insert.1 hi').resolve_left fun h' ↦ hq (h' ▸ h.2.symm), h⟩
      have he0 : 0 ≤ e (radialCoord k i) := hX.nonneg he (StrataSmoothing.radialCoord_lt hji)
      obtain ⟨ht0, ht1⟩ := cornerShrink_mem_Icc hc (e (radialCoord k i))
      rw [abs_of_nonneg he0] at ht1
      obtain ⟨hmem, hupd⟩ := hω.update_pointWall hl hQ hX hs hji he' (hEi.symm ▸ hec) ht0
        (ht1.trans_lt hec)
      rw [hE]
      refine ⟨hmem, fun U o ho U' o' ho' p ↦ ?_⟩
      obtain ⟨pt, V, hw⟩ := hω.exists_pointWall hl hQ he' (Submodule.zero_mem _)
      obtain ⟨hrad', hupd'⟩ := hupd _ _ hw
      rw [hupd' U' o' ho']
      have hd := hdiff U o ho _ _ hw p
      by_cases hp : p = radialCoord k i
      · subst hp
        rw [Function.update_self, Function.update_self]
        rw [hrad', hEi] at hd
        linarith
      · rw [Function.update_of_ne hp, Function.update_of_ne hp]
        exact hd
    · have hE : E (insert i s) = E s := by
        funext q
        by_cases hq : j ≤ i.castSucc ∧ radialCoord k i = q
        · obtain ⟨hji, rfl⟩ := hq
          have hge : c ≤ e (radialCoord k i) := not_lt.1 fun h ↦ hcase ⟨hji, h⟩
          have hfix : cornerShrink c (e (radialCoord k i)) = e (radialCoord k i) := by
            rw [cornerShrink_of_le hc (by rw [abs_of_pos (hc.trans_le hge)]; linarith),
              abs_of_pos (hc.trans_le hge)]
          simp only [E, hfix, ite_self]
        · refine if_congr ⟨?_, fun ⟨i', hi', h⟩ ↦ ⟨i', Finset.mem_insert_of_mem hi', h⟩⟩ rfl rfl
          rintro ⟨i', hi', h⟩
          exact ⟨i', (Finset.mem_insert.1 hi').resolve_left fun h' ↦ hq (h' ▸ h), h⟩
      rw [hE]
      exact ⟨⟨rep', he'⟩, hdiff⟩

end CobordismSingularities.Collar
