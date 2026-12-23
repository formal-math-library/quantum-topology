/-
The compactified configurations on a knot as a closure in the compactified configurations in `S³`.
-/
import Canon.Lemmas.Checks.Jacobi.SphereBlowup

/-!
# The compactification in the product of the blow-ups

Axelrod and Singer compactify the configurations `M^V₀` of distinct points by their closure in
`M^V × ∏ Bl(M^S, Δ_S)`. Thurston's `C_{A;B}(ℝ³; K)` is the closure of the restricted
configurations in the space that this gives for `S³` and the points `A ∪ {∞}`. It is homeomorphic to
`Jacobi.knotCompactification`, and the homeomorphism extends the map `Jacobi.knotBlowupMap`.

* `Checks.KnotCompactification.compactified`: the compactified configurations in a sphere.
* `Checks.KnotCompactification.restricted`: the restricted configurations in it.
* `Checks.KnotCompactification.exists_homeomorph`: the comparison.
-/

open Set Metric

noncomputable section

namespace Checks.KnotCompactification

open Jacobi Jacobi.Compactification SphereBlowup

section Sphere

variable {V : Type*} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable (V E) in
/-- The product `M^V × ∏ Bl(M^S, Δ_S)` over the sets `S` with at least two elements, for the unit
sphere `M`. -/
abbrev BlowUps : Type _ :=
  (V → sphere (0 : E) 1) × ∀ S : {S : Finset V // 2 ≤ S.card},
    blowup E (Finset.univ : Finset S.1)

/-- The embedding of the configurations of distinct points. -/
def toBlowUps (x : {x : V → sphere (0 : E) 1 // Function.Injective x}) : BlowUps V E :=
  (x.1, fun S => ⟨(fun i => x.1 i, direction Finset.univ fun i : S.1 => (x.1 i : E)), by
    obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.1 S.2
    exact Or.inl ⟨fun _ => norm_eq_of_mem_sphere _, ⟨⟨i, hi⟩, Finset.mem_univ _, ⟨j, hj⟩,
      Finset.mem_univ _, fun h => hij (x.2 (Subtype.ext h))⟩, rfl⟩⟩)

variable (V E) in
/-- The compactified configurations `M[V]` in the unit sphere `M`. -/
def compactified : Set (BlowUps V E) := closure (range toBlowUps)

/-- The blow-ups of a limit lie over its points. -/
theorem blowDown_eq {z : BlowUps V E} (hz : z ∈ compactified V E)
    (S : {S : Finset V // 2 ≤ S.card}) (i : S.1) : (z.2 S).1.1 i = z.1 i := by
  refine closure_minimal (t := {z : BlowUps V E | (z.2 S).1.1 i = z.1 i}) ?_
    (isClosed_eq (by fun_prop) (by fun_prop)) hz
  rintro _ ⟨x, rfl⟩
  rfl

instance [FiniteDimensional ℝ E] (S : Finset V) :
    CompactSpace (blowup E (Finset.univ : Finset S)) := by
  have := FiniteDimensional.proper_real E
  refine isCompact_iff_compactSpace.1 (isCompact_of_isClosed_isBounded (isClosed_blowup _)
    (isBounded_closedBall (x := 0) (r := 1) |>.subset fun z hz => ?_))
  obtain ⟨hx, hu⟩ := isNormalised_of_mem_blowup hz
  rw [mem_closedBall_zero_iff, norm_prod_le_iff, pi_norm_le_iff_of_nonneg zero_le_one,
    pi_norm_le_iff_of_nonneg zero_le_one]
  refine ⟨fun i => (hx i).le, fun i => (sq_le_one_iff₀ (norm_nonneg _)).1 ?_⟩
  rw [← hu.2]
  exact Finset.single_le_sum (f := fun i => ‖z.2 i‖ ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ i)

/-- The coordinates of a point of the product of the blow-ups in a Euclidean space. -/
def coordinates (z : BlowUps V E) : (V → E) × (Finset V → V → E) :=
  open scoped Classical in
  (fun v => z.1 v, fun S v =>
    if h : 2 ≤ S.card ∧ v ∈ S then (z.2 ⟨S, h.1⟩).1.2 ⟨v, h.2⟩ else 0)

/-- The coordinates depend continuously on the point of the product of the blow-ups. -/
theorem continuous_coordinates : Continuous (coordinates : BlowUps V E → _) := by
  refine .prodMk (by fun_prop) (continuous_pi fun S => continuous_pi fun v => ?_)
  by_cases h : 2 ≤ S.card ∧ v ∈ S
  · simp only [dif_pos h]
    fun_prop
  · simp only [dif_neg h]
    exact continuous_const

/-- A compactified configuration is determined by its coordinates. -/
theorem injOn_coordinates : InjOn coordinates (compactified V E) := by
  intro z hz w hw h
  have h1 : z.1 = w.1 := funext fun v => Subtype.ext (congrFun (congrArg Prod.fst h) v)
  refine Prod.ext h1 (funext fun S => Subtype.ext (Prod.ext (funext fun i => ?_)
    (funext fun i => ?_)))
  · rw [blowDown_eq hz, blowDown_eq hw, h1]
  · have := congrFun (congrFun (congrArg Prod.snd h) S.1) i
    simpa [coordinates, S.2] using this

/-- The direction of a configuration restricted to `S` is the direction of its points with labels in
`S`. -/
theorem direction_restrict (S : Finset V) (x : V → E) (i : S) :
    direction Finset.univ (fun i : S => x i) i = direction S x i := by
  have hc (j : S) : centred Finset.univ (fun i : S => x i) j = centred S x j := by
    rw [centred, centred, Finset.card_univ, Fintype.card_coe, Finset.univ_eq_attach,
      Finset.sum_attach S x]
  rw [direction, direction, if_pos (Finset.mem_univ _), if_pos i.2, hc, spread, spread,
    Finset.sum_congr rfl fun j _ => by rw [hc j], Finset.univ_eq_attach,
    Finset.sum_attach S fun j => ‖centred S x j‖ ^ 2]

/-- The coordinates of a configuration of distinct points are its points and their directions over
the sets of labels. -/
theorem coordinates_toBlowUps (x : {x : V → sphere (0 : E) 1 // Function.Injective x}) :
    coordinates (toBlowUps x) =
      (fun v => (x.1 v : E), fun S => direction S fun v => (x.1 v : E)) := by
  refine Prod.ext rfl (funext fun S => funext fun v => ?_)
  by_cases h : 2 ≤ S.card ∧ v ∈ S
  · exact (dif_pos h).trans (direction_restrict S (fun v => (x.1 v : E)) ⟨v, h.2⟩)
  · refine (dif_neg h).trans ?_
    rcases not_and_or.1 h with h | h
    · exact (congrFun (direction_of_card_le_one (by omega) _) v).symm
    · exact (direction_of_not_mem _ h).symm

end Sphere

variable {t s : ℕ} {γ : ℝ → EuclideanSpace ℝ (Fin 3)}

/-- A configuration in `ℝ³` as one in `S³`, with one more point at infinity. -/
def withInfinity {A : Type*} (f : {f : A → EuclideanSpace ℝ (Fin 3) // Function.Injective f}) :
    {x : Option A → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 // Function.Injective x} :=
  ⟨fun v => v.elim ⟨EuclideanSpace.single 3 1, by simp⟩ fun a => Knot.stereoInv (f.1 a), by
    rintro (_ | a) (_ | b) h
    · rfl
    · exact absurd (congrArg Subtype.val h).symm (Knot.stereoInv_ne_pole _)
    · exact absurd (congrArg Subtype.val h) (Knot.stereoInv_ne_pole _)
    · exact congrArg some (f.2 (Knot.stereoInv_injective h))⟩

/-- For a configuration on a knot, completed by the point at infinity, the coordinates are the
values of `Jacobi.knotBlowupMap`. -/
theorem coordinates_withInfinity (c : (Fin s → ℝ) × (Fin t → EuclideanSpace ℝ (Fin 3)))
    (hc : Function.Injective (Diagram.knotPosition γ c)) :
    coordinates (toBlowUps (withInfinity ⟨_, hc⟩)) = knotBlowupMap γ c := by
  have h : (fun v => ((withInfinity ⟨_, hc⟩).1 v : EuclideanSpace ℝ (Fin 4))) =
      spherePosition γ c := by
    funext v
    cases v <;> rfl
  rw [coordinates_toBlowUps, knotBlowupMap_eq, h]

/-- The restricted configurations in the compactified configurations in `S³` of the points and
`∞`: all points are distinct, and the last `s` ones lie on the knot `K`. -/
def restricted (t s : ℕ) (K : Set (EuclideanSpace ℝ (Fin 3))) :
    Set (compactified (Option (Fin t ⊕ Fin s)) (EuclideanSpace ℝ (Fin 4))) :=
  {z | ∃ f, (∀ l, f.1 (Sum.inr l) ∈ K) ∧ z.1 = toBlowUps (withInfinity f)}

/-- The closure of the restricted configurations in the compactified configurations is the
compactification of the library. -/
theorem exists_homeomorph (hγ : Function.Periodic γ (2 * Real.pi)) :
    ∃ Φ : closure (restricted t s (range γ)) ≃ₜ knotCompactification t s γ,
      ∀ z, ∀ c (hc : c ∈ knotTupleDomain γ), z.1.1 = toBlowUps (withInfinity ⟨_, hc.2⟩) →
        (Φ z).1 = knotBlowupMap γ c := by
  have : CompactSpace (compactified (Option (Fin t ⊕ Fin s)) (EuclideanSpace ℝ (Fin 4))) :=
    isCompact_iff_compactSpace.1 isClosed_closure.isCompact
  have hg : Continuous fun z : compactified (Option (Fin t ⊕ Fin s)) (EuclideanSpace ℝ (Fin 4)) =>
      coordinates z.1 := continuous_coordinates.comp continuous_subtype_val
  have he := hg.isClosedEmbedding fun z w h => Subtype.ext (injOn_coordinates z.2 w.2 h)
  have hR : (fun z : compactified (Option (Fin t ⊕ Fin s)) (EuclideanSpace ℝ (Fin 4)) =>
      coordinates z.1) '' restricted t s (range γ) = knotBlowupMap γ '' knotTupleDomain γ := by
    ext z
    constructor
    · rintro ⟨z, ⟨f, hf, hz⟩, rfl⟩
      choose u hu using hf
      choose w hw huw using fun l => hγ.exists_mem_Ico₀ Real.two_pi_pos (u l)
      have hc : Diagram.knotPosition γ (w, fun v => f.1 (Sum.inl v)) = f.1 := by
        funext v
        rcases v with v | l
        · rfl
        · exact (huw l).symm.trans (hu l)
      refine ⟨(w, fun v => f.1 (Sum.inl v)), ⟨hw, hc ▸ f.2⟩, ?_⟩
      rw [← coordinates_withInfinity _ (hc ▸ f.2)]
      simp only [hc, hz]
    · rintro ⟨c, hc, rfl⟩
      exact ⟨⟨toBlowUps (withInfinity ⟨_, hc.2⟩), subset_closure ⟨_, rfl⟩⟩,
        ⟨⟨_, hc.2⟩, fun l => ⟨_, rfl⟩, rfl⟩, coordinates_withInfinity c hc.2⟩
  refine ⟨(he.isEmbedding.homeomorphImage _).trans (.setCongr ?_), fun z c hc hz => ?_⟩
  · rw [image_closure_of_isCompact isClosed_closure.isCompact hg.continuousOn, hR]
    rfl
  · rw [← coordinates_withInfinity c hc.2, ← hz]
    rfl

end Checks.KnotCompactification

end
