import Canon.CobordismSingularities.Proofs.Excision.Config
import Canon.CobordismSingularities.Proofs.Excision.ThinNarrow
import Canon.CobordismSingularities.Proofs.Generic.AdaptedPerturbation
import Canon.Lemmas.CobordismSingularities.Coordinates

/-!
# Feature classes of configurations lie in allowed sets

In length `k + 1` the adapted coordinates show whether the top radial is within the narrow width,
and the body coordinates of the top stratum unchanged.  So, in a configuration, points over one
time with equal adapted coordinates are either all off the top stratum with positive radial, or
all within the width over top points with equal coordinates.  These carry one label, so when the
open sets given by the labels contain what lies within the width over them, every class of equal
features lies in one allowed open set.

## Main definitions

* `CobordismSingularities.Excision.LiesBelow q p`: the top point `q` has the time and the top
  coordinates of `p`.

## Main results

* `CobordismSingularities.Excision.exists_liesBelow_of_collar`: within a collar a top point lies
  below.
* `CobordismSingularities.Excision.hasAllowedClasses_of_band`: the allowed classes.
-/

open CategoryTheory Set Canon Canon.Bordism
open CobordismLow.Opens (value)
open CobordismSingularities.Generic (InLevel adapted switch)
open HigherBord (extendZero)
open scoped Simplicial

noncomputable section

namespace CobordismSingularities.Excision

variable {n k : ℕ} {X : SingularityShape n (k + 1)}

/-- The coordinates of a point of a configuration with squared radials, which all its mirror
copies share. -/
def squareCoord (n c : ℕ) (y : ℕ → ℝ) (p : ℕ) : ℝ :=
  if p < c then coordPart n y p ^ 2 else coordPart n y p

/-- The top radial is seen switched. -/
theorem adapted_zero (d e : ℕ → ℝ) (x : ℕ → ℝ) :
    adapted (k + 1) d e x 0 = x 0 * switch (d (k + 1)) (x 0) := by
  unfold adapted
  refine congrArg (x 0 * ·) ?_
  rw [Finset.prod_eq_single (k + 1)]
  · simp [Generic.weight]
  · intro i hi hne
    obtain ⟨hi₁, hik⟩ := Finset.mem_Icc.1 hi
    have hin : InLevel (k + 1) i 0 := Or.inl ⟨k.succ_pos, by omega⟩
    simp [Generic.weight, show 0 ≠ k + 1 - i by omega, hin]
  · exact fun h ↦ absurd (Finset.mem_Icc.2 ⟨by omega, le_rfl⟩) h

/-- The coordinates of the top stratum are seen unchanged. -/
theorem adapted_of_top (d e : ℕ → ℝ) (x : ℕ → ℝ) {p : ℕ} (hp : InLevel (k + 1) (k + 1) p) :
    adapted (k + 1) d e x p = x p := by
  have hp' : k + 1 ≤ p := by rcases hp with ⟨h, h'⟩ | ⟨h, -⟩ <;> omega
  unfold adapted
  rw [Finset.prod_eq_one fun i hi ↦ ?_, mul_one]
  obtain ⟨hi₁, hik⟩ := Finset.mem_Icc.1 hi
  simp [Generic.weight, show p ≠ k + 1 - i by omega, hp.mono hik]

/-- Equal adapted coordinates are within the narrow top width together. -/
theorem le_iff_of_adapted_eq {d e : ℕ → ℝ} (hd : 0 < d (k + 1)) {x x' : ℕ → ℝ}
    (h : adapted (k + 1) d e x = adapted (k + 1) d e x') :
    x 0 ≤ d (k + 1) ↔ x' 0 ≤ d (k + 1) := by
  have key : ∀ y : ℕ → ℝ, adapted (k + 1) d e y 0 = 0 ↔ y 0 ≤ d (k + 1) := fun y ↦ by
    rw [adapted_zero]
    refine ⟨fun h0 ↦ not_lt.1 fun hlt ↦ ?_,
      fun hle ↦ by rw [Generic.switch_of_le hd hle, mul_zero]⟩
    exact (mul_pos (hd.trans hlt) (Generic.switch_pos hd hlt)).ne' h0
  rw [← key, ← key, h]

/-- The adapted coordinates of finitely many positions determine those of all, the others being
zero. -/
theorem adapted_eq_of_evenCoords_eq {N : ℕ} {d e : ℕ → ℝ} {y y' : ℕ → ℝ}
    (hy : ∀ p, N ≤ p → coordPart n y p = 0) (hy' : ∀ p, N ≤ p → coordPart n y' p = 0)
    (h : Generic.evenCoords (k + 1) d e N (fun p ↦ coordPart n y p) =
      Generic.evenCoords (k + 1) d e N (fun p ↦ coordPart n y' p)) :
    adapted (k + 1) d e (squareCoord n (k + 1) y) =
      adapted (k + 1) d e (squareCoord n (k + 1) y') := by
  have key : ∀ z : ℕ → ℝ, (∀ p, N ≤ p → coordPart n z p = 0) →
      extendZero N (Generic.squareFin (k + 1) N fun p ↦ coordPart n z p) =
        squareCoord n (k + 1) z := fun z hz ↦ by
    funext p
    unfold extendZero squareCoord Generic.squareFin
    by_cases hp : p < N
    · rw [dif_pos hp]
    · rw [dif_neg hp, hz p (not_lt.1 hp)]
      simp
  funext p
  by_cases hp : p < N
  · have := congrFun h ⟨p, hp⟩
    simpa only [Generic.evenCoords, Generic.adaptedFin, key y hy, key y' hy'] using this
  · simp [adapted, squareCoord, hy p (not_lt.1 hp), hy' p (not_lt.1 hp)]

variable {m : ℕ} {K : Fin n → ℕ} {a : SimplexCategory}

/-- A point of the top stratum over the time and with the top coordinates of a point. -/
structure LiesBelow (σ : StructuredFamily (fieldStructure (configType X)) m K a)
    (q p : σ.family.total) : Prop where
  codim_eq : codim (value σ q) = k + 1
  timeParam_eq : timeParam q.1 = timeParam p.1
  coord_eq : ∀ r, InLevel (k + 1) (k + 1) r →
    coordPart n q.1.1.1 r = coordPart n p.1.1.1 r

variable {σ : StructuredFamily (fieldStructure (configType X)) m K a}

/-- Within a collar a point lies over a point of the top stratum. -/
theorem exists_liesBelow_of_collar {β : Fin m} {p : σ.family.total} (hp : p.1 ∈ σ.family.part β)
    (hcodim : codim (value σ p) ≤ k) {c : ℝ}
    (hc : ∀ z : Point n a.len × ConfigValue X, timeParam z.1 = timeParam p.1 →
      codim z.2 ≤ k → z.1.1.1 0 < c → z ∈ strata σ β → z ∈ coneSet (Fin.last k) (strata σ β))
    (hr : |coordPart n p.1.1.1 0| < c) : ∃ q, LiesBelow σ q p := by
  have hfold : ∀ r, foldedCoord p.1.1.1 (value σ p) r =
      if r < k + 1 - codim (value σ p) then |coordPart n p.1.1.1 r| else coordPart n p.1.1.1 r :=
    fun _ ↦ rfl
  obtain ⟨zS, ⟨q, hq, rfl⟩, x, hx, j, zE, -, r₀, -, hz, -⟩ :=
    hc (((foldedCoord p.1.1.1 (value σ p), p.1.1.2), p.1.2), value σ p) rfl hcodim
      (by
        show foldedCoord p.1.1.1 (value σ p) 0 < c
        exact ((hfold 0).trans (if_pos (by omega))).trans_lt hr) ⟨p.1, hp, rfl⟩
  have hq' : codim (value σ ⟨q, σ.family.mem_total_of_mem_part hq⟩) = k + 1 := by
    show (((value σ ⟨q, _⟩).1.ofTopology.1 : Fin (k + 2)) : ℕ) = k + 1
    rw [hx]
    simp
  simp only [Prod.ext_iff] at hz
  refine ⟨⟨q, σ.family.mem_total_of_mem_part hq⟩, hq', Prod.ext hz.1.2.symm hz.2.symm,
    fun r hr' ↦ ?_⟩
  have hrk : k + 1 ≤ r := by rcases hr' with ⟨h, h'⟩ | ⟨h, -⟩ <;> omega
  have hlink : linkEmb (k + 1) k zE.1.1.1 r = 0 := by
    refine linkEmb_eq_zero (fun s hs ↦ ?_) _
    rcases hr' with ⟨h, h'⟩ | ⟨-, hdvd⟩
    · omega
    · rcases lt_or_ge s k with hs' | hs'
      · rw [linkCoord_of_lt hs'] at hs
        omega
      · rw [linkCoord_of_le hs'] at hs
        refine not_dvd_linkBody k (s - k) ?_
        rwa [show linkBody k (s - k) + 1 = r - (k + 1) + 1 by omega]
  have h := congrFun hz.1.1 r
  rw [hfold, if_neg (by omega)] at h
  rw [h]
  simp [radialCoord, hlink, Pi.single_eq_of_ne (show r ≠ 0 by omega), foldedCoord, fold, hq']

/-- Top points with the same time and top coordinates have one value. -/
theorem value_eq_of_coord_eq (hσ : IsConfig σ) {q q' : σ.family.total}
    (hq : codim (value σ q) = k + 1) (hq' : codim (value σ q') = k + 1)
    (ht : timeParam q.1 = timeParam q'.1)
    (hcoord : ∀ r, InLevel (k + 1) (k + 1) r →
      coordPart n q.1.1.1 r = coordPart n q'.1.1.1 r) : value σ q = value σ q' := by
  obtain ⟨β, hβ⟩ := mem_iUnion.1 q.2
  obtain ⟨β', hβ'⟩ := mem_iUnion.1 q'.2
  have hall : coordPart n q'.1.1.1 = coordPart n q.1.1.1 := funext fun r ↦ by
    by_cases hr : InLevel (k + 1) (k + 1) r
    · exact (hcoord r hr).symm
    · have hr' : r ∉ stratumCoords (k + 1) (k + 1) := fun h ↦ hr (by
        rcases h with h | h
        · omega
        · exact Or.inr h)
      rw [(hσ β').support q' hβ' r (hq'.symm ▸ hr'), (hσ β).support q hβ r (hq.symm ▸ hr')]
  obtain ⟨h, hv⟩ := (hσ β).invariant q hβ q'.1.1.1
    (by
      have h := (hσ β').standIn q' hβ'
      rwa [hq'.trans hq.symm] at h)
    (by unfold foldedCoord; rw [hall])
  rw [← hv]
  exact congrArg (value σ) (Subtype.ext (Prod.ext (Prod.ext rfl (congrArg Prod.fst ht :))
    (congrArg Prod.snd ht :)))

variable {m' : ℕ} {K' : Fin n → ℕ}

/-- **Allowed classes.** Let the open set `U` contain the points off the top stratum with nonzero
top radial, and the open set of each label the points within the narrow width over a top point
with that label.  When these sets have a property and each point within the width lies over a top
point, the classes of a feature which determines the adapted coordinates lie in open sets with
this property. -/
theorem hasAllowedClasses_of_band {P : Set (Point n 0) → Prop}
    {y : StructuredFamily (fieldStructure (configType X)) m' K' ⦋0⦌} (hy : IsConfig y)
    {E : Type*} {φ : Ambient n → E} {d e : ℕ → ℝ} (hd : 0 < d (k + 1))
    (hφ : ∀ u ∈ halfMember y, ∀ u' ∈ halfMember y, u.2 = u'.2 → φ u = φ u' →
      adapted (k + 1) d e (squareCoord n (k + 1) u.1) =
        adapted (k + 1) d e (squareCoord n (k + 1) u'.1))
    {U : Set (Point n 0)} (hU : IsOpen U) (hPU : P U)
    (hoff : ∀ p : y.family.total, p.1.1 ∈ halfMember y → codim (value y p) ≤ k →
      coordPart n p.1.1.1 0 ≠ 0 → p.1 ∈ U)
    {W : X.Label (Fin.last (k + 1)) → Set (Point n 0)} (hW : ∀ x, IsOpen (W x))
    (hPW : ∀ x, P (W x))
    (hbelow : ∀ p : y.family.total, p.1.1 ∈ halfMember y →
      coordPart n p.1.1.1 0 ^ 2 ≤ d (k + 1) → ∃ q, LiesBelow y q p)
    (hnear : ∀ p q : y.family.total, p.1.1 ∈ halfMember y →
      coordPart n p.1.1.1 0 ^ 2 ≤ d (k + 1) → LiesBelow y q p →
      ∀ x, (value y q).1.ofTopology = ⟨Fin.last (k + 1), x⟩ → p.1 ∈ W x) :
    ∀ u ∈ halfMember y, ∃ V : Set (Point n 0), IsOpen V ∧ P V ∧
      ∀ u' ∈ halfMember y, u'.2 = u.2 → φ u' = φ u → (u', stdSimplex.vertex 0) ∈ V := by
  intro u hu
  have hsq : ∀ v : Ambient n, squareCoord n (k + 1) v.1 0 = coordPart n v.1 0 ^ 2 :=
    fun _ ↦ if_pos k.succ_pos
  let pt : ∀ v ∈ halfMember y, y.family.total := fun v hv ↦ ⟨(v, stdSimplex.vertex 0), hv.1⟩
  by_cases hr : coordPart n u.1 0 ^ 2 ≤ d (k + 1)
  · obtain ⟨q, hq⟩ := hbelow (pt u hu) hu hr
    obtain ⟨⟨j, x⟩, hjx⟩ : ∃ v, (value y q).1.ofTopology = v := ⟨_, rfl⟩
    obtain rfl : j = Fin.last (k + 1) := Fin.ext <| by
      have h := hq.codim_eq
      simp only [codim, hjx] at h
      exact h
    refine ⟨W x, hW x, hPW x, fun v hv ht hφv ↦ ?_⟩
    have hA := hφ v hv u hu ht hφv
    have hrv : coordPart n v.1 0 ^ 2 ≤ d (k + 1) := by
      rw [← hsq, le_iff_of_adapted_eq hd hA, hsq]
      exact hr
    obtain ⟨q', hq'⟩ := hbelow (pt v hv) hv hrv
    refine hnear (pt v hv) q' hv hrv hq' x ?_
    rw [value_eq_of_coord_eq hy hq'.codim_eq hq.codim_eq
      (hq'.timeParam_eq.trans ((Prod.ext ht rfl : timeParam (pt v hv).1 =
        timeParam (pt u hu).1).trans hq.timeParam_eq.symm)) fun r hr' ↦ ?_, hjx]
    have hrk : ¬ r < k + 1 := by rcases hr' with ⟨h, h'⟩ | ⟨h, -⟩ <;> omega
    have h := congrFun hA r
    rw [adapted_of_top d e _ hr', adapted_of_top d e _ hr'] at h
    rw [hq'.coord_eq r hr', hq.coord_eq r hr']
    simpa [squareCoord, hrk] using h
  · refine ⟨U, hU, hPU, fun v hv ht hφv ↦ hoff (pt v hv) hv ?_ ?_⟩
    all_goals
      have hrv : ¬coordPart n v.1 0 ^ 2 ≤ d (k + 1) := by
        rw [← hsq, le_iff_of_adapted_eq hd (hφ v hv u hu ht hφv), hsq]
        exact hr
      have h0 : coordPart n v.1 0 ≠ 0 := fun h ↦ hrv (by rw [h]; simpa using hd.le)
    · by_contra hk
      obtain ⟨β, hβ⟩ := mem_iUnion.1 (pt v hv).2
      refine h0 ((hy β).support (pt v hv) hβ 0 ?_)
      rintro (h | ⟨h, -⟩) <;> omega
    · exact h0

end CobordismSingularities.Excision
