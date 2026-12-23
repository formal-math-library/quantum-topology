/-
The terms of the index of a holomorphic current.
-/
import Canon.Lemmas.EmbeddedContact.Adjunction.Chern
import Canon.Lemmas.EmbeddedContact.Adjunction.EndNumbers
import Canon.Lemmas.EmbeddedContact.Adjunction.TranslateCount
import Canon.Lemmas.EmbeddedContact.End

/-!
# The terms of the index of a current

The components of a holomorphic current in a symplectisation are cylinders over closed orbits and
other curves.  The latter have an index, tangencies to the cylinders over the trajectories of the
Reeb field, and ends that wind round the orbits.  These numbers bound the common points of the
components and their translates.

## Main definitions

* `EmbeddedContact.IndexTerms α J ψ n u c`: these numbers for the components `u i`.

## Main results

* `EmbeddedContact.exists_indexTerms`: they exist.
* `EmbeddedContact.IndexTerms.eventually_card_le`: common points of components and translates.
-/

open Filter Manifold3 Set Topology
open FarFloer.Taubes (curveDeriv)
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  {ψ : (x : M) → TangentSpace (𝓡 3) x} {ι : Type*} {u : ι → Parametrisation M}
  {n : Set M → ℕ → ℤ} {c : ι → ℤ}

variable (α J ψ) in
/-- **The terms of the index** of a current with the components `u i`.  The components in `A` have
the indices `ind i`, tangencies of the orders `μ i` at the points of `Z i`, and the winding numbers
`w i` at their ends; the others are the cylinders over the orbits `Γ i`. -/
structure IndexTerms (n : Set M → ℕ → ℤ) (u : ι → Parametrisation M) (c : ι → ℤ) where
  /-- The components that are not cylinders over orbits. -/
  A : Finset ι
  /-- The orbits of the other components. -/
  Γ : ι → Set M
  /-- The signs of the ends. -/
  σ (i : ι) : (u i).Domain → ℤˣ
  /-- The orbits at the ends. -/
  C (i : ι) : (u i).Domain → Set M
  /-- The multiplicities of the ends. -/
  a (i : ι) : (u i).Domain → ℕ
  /-- The winding numbers of the ends. -/
  w (i : ι) : (u i).Domain → ℤ
  /-- The indices of the components. -/
  ind : ι → ℤ
  /-- The tangencies of the components with the cylinders over trajectories. -/
  Z (i : ι) : Finset (u i).Domain
  /-- The orders of the tangencies. -/
  μ (i : ι) : (u i).Domain → ℕ
  isCurve (i : ι) : (u i).IsCurve α J
  isEnd (i : ι) {x : (u i).Domain} (hx : x ∈ (u i).punctures) :
    (u i).IsEnd α x (σ i x) (C i x) (a i x)
  hasOrbitIndex (i : ι) {x : (u i).Domain} (hx : x ∈ (u i).punctures) :
    HasOrbitIndex α J ψ (C i x) (a i x) (n (C i x) (a i x))
  not_isOrbitCylinder {i : ι} (hi : i ∈ A) : ¬ IsOrbitCylinder α (u i)
  mem_reebOrbits {i : ι} (hi : i ∉ A) : Γ i ∈ reebOrbits α
  image_eq {i : ι} (hi : i ∉ A) : (u i).image = univ ×ˢ Γ i
  hasEndWinding {i : ι} (hi : i ∈ A) {x : (u i).Domain} (hx : x ∈ (u i).punctures) :
    HasEndWinding α J ψ (u i) x (w i x)
  hasCurveIndex {i : ι} (hi : i ∈ A) : HasCurveIndex α J (u i) (ind i)
  mem_iff {i : ι} (hi : i ∈ A) {z : (u i).Domain} :
    z ∈ Z i ↔ z ∈ (u i).interior ∧ IsVerticalAt α (u i) z
  hasContactOrder {i : ι} (hi : i ∈ A) {z : (u i).Domain} (hz : z ∈ Z i) :
    HasContactOrder α J (u i) z (μ i z)
  eq_add {i : ι} (hi : i ∈ A) : c i = ind i - ∑ z ∈ Z i, (μ i z : ℤ) +
    ∑ x ∈ (u i).punctures, (w i x - σ i x * n (C i x) (a i x))

section Terms

variable [CompactSpace M] [T2Space M] (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
include hα hJ

/-- The terms of the index exist. -/
theorem exists_indexTerms [Finite ι] (hn : IsNondegenerateReeb α)
    (hψ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, ψ x⟩ : TangentBundle (𝓡 3) M))
    (hψα : ∀ x, α x (fun _ => ψ x) = 0) (hu : ∀ i, (u i).IsCurve α J)
    (hc : ∀ i, HasRelativeChernNumber α ψ (u i) (c i)) {σ : (i : ι) → (u i).Domain → ℤˣ}
    {C : (i : ι) → (u i).Domain → Set M} {a : (i : ι) → (u i).Domain → ℕ}
    (hue : ∀ i, ∀ x ∈ (u i).punctures, (u i).IsEnd α x (σ i x) (C i x) (a i x) ∧
      HasOrbitIndex α J ψ (C i x) (a i x) (n (C i x) (a i x))) :
    ∃ T : IndexTerms α J ψ n u c, T.σ = σ ∧ T.C = C ∧ T.a = a := by
  classical
  have := Fintype.ofFinite ι
  let A : Finset ι := Finset.univ.filter fun i => ¬ IsOrbitCylinder α (u i)
  have hA (i) : i ∈ A ↔ ¬ IsOrbitCylinder α (u i) := by simp [A]
  have hΓ (i) : ∃ Γ, i ∉ A → Γ ∈ reebOrbits α ∧ (u i).image = univ ×ˢ Γ := by
    by_cases hi : i ∈ A
    · exact ⟨∅, fun h => absurd hi h⟩
    · obtain ⟨Γ, h1, h2⟩ := not_not.1 ((hA i).not.1 hi)
      exact ⟨Γ, fun _ => ⟨h1, h2⟩⟩
  choose Γ hΓ using hΓ
  have hw (i) (x : (u i).Domain) : ∃ w, i ∈ A → x ∈ (u i).punctures →
      HasEndWinding α J ψ (u i) x w := by
    by_cases h : i ∈ A ∧ x ∈ (u i).punctures
    · exact (exists_hasEndWinding hα hn hJ hψ hψα (hue i x h.2).2.2.1 (hu i) ((hA i).1 h.1)
        (hue i x h.2).1).imp fun w hw _ _ => hw
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose w hw using hw
  have hind (i) : ∃ (ind : ℤ) (Z : Finset (u i).Domain) (μ : (u i).Domain → ℕ), i ∈ A →
      HasCurveIndex α J (u i) ind ∧ ↑Z = {z ∈ (u i).interior | IsVerticalAt α (u i) z} ∧
        (∀ z ∈ Z, HasContactOrder α J (u i) z (μ z)) ∧ c i = ind - ∑ z ∈ Z, (μ z : ℤ) +
          ∑ x ∈ (u i).punctures, (w i x - σ i x * n (C i x) (a i x)) := by
    by_cases hi : i ∈ A
    · obtain ⟨ind, Z, μ, h⟩ := (hc i).exists_hasCurveIndex hα hJ hψ hψα (hu i) ((hA i).1 hi)
        (hue i) fun x hx => hw i x hi hx
      exact ⟨ind, Z, μ, fun _ => h⟩
    · exact ⟨0, ∅, 0, fun h => absurd h hi⟩
  choose ind Z μ hind using hind
  exact ⟨{ A := A, Γ := Γ, σ := σ, C := C, a := a, w := w, ind := ind, Z := Z, μ := μ
           isCurve := hu
           isEnd := fun i x hx => (hue i x hx).1
           hasOrbitIndex := fun i x hx => (hue i x hx).2
           not_isOrbitCylinder := fun hi => (hA _).1 hi
           mem_reebOrbits := fun hi => (hΓ _ hi).1
           image_eq := fun hi => (hΓ _ hi).2
           hasEndWinding := fun hi _ hx => hw _ _ hi hx
           hasCurveIndex := fun hi => (hind _ hi).1
           mem_iff := fun hi _ => Set.ext_iff.1 (hind _ hi).2.1 _
           hasContactOrder := fun hi z hz => (hind _ hi).2.2.1 z hz
           eq_add := fun hi => (hind _ hi).2.2.2 }, rfl, rfl, rfl⟩

namespace IndexTerms

variable (T : IndexTerms α J ψ n u c) {i j : ι}

omit [CompactSpace M] in
/-- The ends of a component that is a cylinder over an orbit. -/
theorem exists_punctures_eq (hi : i ∉ T.A) : ∃ x y, x ≠ y ∧
    ((u i).punctures : Set (u i).Domain) = {x, y} ∧
      (T.σ i x = 1 ∧ T.C i x = T.Γ i ∧ T.a i x = 1) ∧
      (T.σ i y = -1 ∧ T.C i y = T.Γ i ∧ T.a i y = 1) := by
  obtain ⟨-, x, y, hxy, hS, hx, hy⟩ := (T.isCurve i).exists_punctures_eq hα hJ (T.mem_reebOrbits hi)
    (T.image_eq hi)
  exact ⟨x, y, hxy, hS, (T.isEnd i (Finset.mem_coe.1 (hS ▸ mem_insert x {y}))).unique hx,
    (T.isEnd i (Finset.mem_coe.1 (hS ▸ mem_insert_of_mem x rfl))).unique hy⟩

omit [CompactSpace M] in
theorem orbit_eq (hi : i ∉ T.A) {x : (u i).Domain} (hx : x ∈ (u i).punctures) :
    T.C i x = T.Γ i ∧ T.a i x = 1 := by
  obtain ⟨y, z, -, hS, hy, hz⟩ := T.exists_punctures_eq hα hJ hi
  rcases (hS ▸ Finset.mem_coe.2 hx : x ∈ ({y, z} : Set (u i).Domain)) with rfl | rfl
  · exact hy.2
  · exact hz.2

omit [CompactSpace M] in
theorem isFrameOn (hi : i ∉ T.A) : IsFrameOn α ψ (T.Γ i) := by
  obtain ⟨y, z, -, hS, hy, -⟩ := T.exists_punctures_eq hα hJ hi
  exact hy.2.1 ▸ (T.hasOrbitIndex i (Finset.mem_coe.1 (hS ▸ mem_insert y {z}))).2.1

include T in
omit [CompactSpace M] in
/-- The critical points of a component. -/
theorem finite_critical (i : ι) : {z ∈ (u i).interior | curveDeriv (u i) z = 0}.Finite := by
  by_cases hi : i ∈ T.A
  · exact (T.Z i).finite_toSet.subset fun z hz =>
      (T.mem_iff hi).2 ⟨hz.1, isVerticalAt_of_curveDeriv_eq_zero hz.2⟩
  · exact finite_empty.subset fun z hz => ((T.isCurve i).exists_punctures_eq hα hJ
      (T.mem_reebOrbits hi) (T.image_eq hi)).1 z hz.1 hz.2

section Pairs

variable [DecidableEq ι]

/-- How often an end of `u i` meets one of a pushed translate of `u j`, with the sign changed. -/
def turns (i j : ι) (x : (u i).Domain) (y : (u j).Domain) : ℤ :=
  if i ∈ T.A then if j ∈ T.A then max (T.a j y * T.w i x) (T.a i x * T.w j y) else T.w i x
  else T.w j y

variable (hn : IsNondegenerateReeb α)
  (hψ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, ψ x⟩ : TangentBundle (𝓡 3) M))
  (hψα : ∀ x, α x (fun _ => ψ x) = 0) (hij : i ∈ T.A ∨ j ∈ T.A)
include hn hψ hψα hij

omit [CompactSpace M] in
theorem eventually_hasEndNumber {x : (u i).Domain} (hx : x ∈ (u i).punctures) {y : (u j).Domain}
    (hy : y ∈ (u j).punctures) (hxy : T.σ j y = T.σ i x ∧ T.C j y = T.C i x) :
    ∀ᶠ c in 𝓝[≠] (0 : ℝ), HasEndNumber α ψ (u i) ((u j).shift c) x y (-T.turns i j x y) := by
  have hx' := T.isEnd i hx
  have hy' : (u j).IsEnd α y (T.σ i x) (T.C i x) (T.a j y) := hxy.1 ▸ hxy.2 ▸ T.isEnd j hy
  have hC := (T.hasOrbitIndex i hx).2.1
  by_cases hi : i ∈ T.A
  · by_cases hj : j ∈ T.A
    · simp only [turns, if_pos hi, if_pos hj]
      exact HasEndWinding.eventually_hasEndNumber hα hn hJ hψ hψα hC (T.isCurve i) (T.isCurve j)
        hx' hy' (T.hasEndWinding hi hx) (T.hasEndWinding hj hy)
    · simp only [turns, if_pos hi, if_neg hj]
      rw [(T.orbit_eq hα hJ hj hy).2] at hy'
      refine .of_forall fun c => (HasEndWinding.hasEndNumber hα hn hJ hψ hψα hC (T.isCurve i)
        ((T.isCurve j).shift c) ?_ hx' (Parametrisation.IsEnd.shift hy' c)
          (T.hasEndWinding hi hx)).1
      rw [← hxy.2, (T.orbit_eq hα hJ hj hy).1]
      exact image_shift_eq (T.image_eq hj) c
  · have hj := hij.resolve_left hi
    simp only [turns, if_neg hi]
    rw [(T.orbit_eq hα hJ hi hx).2] at hx'
    refine .of_forall fun c => (HasEndWinding.hasEndNumber hα hn hJ hψ hψα hC
      ((T.isCurve j).shift c) (T.isCurve i) ?_ (Parametrisation.IsEnd.shift hy' c) hx'
        (T.hasEndWinding hj hy)).2
    rw [(T.orbit_eq hα hJ hi hx).1]
    exact T.image_eq hi

/-- The number of common points of a component and translates of another one. -/
theorem eventually_card_le (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {q : ℤ}
    (hq : HasRelativeIntersection α ψ (u i) (u j) q) :
    ∀ᶠ c in 𝓝[≠] (0 : ℝ), ∀ S : Finset ((u i).Domain × (u j).Domain),
      (∀ r ∈ S, r ∈ (u i).interior ×ˢ (u j).interior ∧ (u i).map r.1 = ((u j).shift c).map r.2) →
      (S.card : ℤ) ≤ q + ∑ x ∈ (u i).punctures,
        ∑ y ∈ (u j).punctures with T.σ j y = T.σ i x ∧ T.C j y = T.C i x, T.turns i j x y :=
  hq.eventually_card_le hα hJ he (T.isCurve i) (T.isCurve j) (fun _ hx => T.isEnd i hx)
    (fun _ hy => T.isEnd j hy)
    (fun _ hx _ hy => T.eventually_hasEndNumber hα hJ hn hψ hψα hij hx hy)
    (T.finite_critical hα hJ i) (T.finite_critical hα hJ j)

end Pairs

end IndexTerms

end Terms

end EmbeddedContact
