/-
Lemmas only: generic paths of marked data have the same groups of the levels.
-/
import Canon.Lemmas.FloerApplications.Signs.Counts.UnitTriangular
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.BlockedEnds
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.Transfer
import Canon.Lemmas.FloerAnalysis.CONT.Assembly
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.GenericExists

/-!
# Continuation of the groups of the levels

Let two paths regular for the hat complex of one set of data of an admissible diagram with further
points be joined by a generic family.
The signed count of the solutions of index zero that meet neither kind of
points keeps the levels, commutes with the signed counts of the discs, and is a unit on the
diagonal with no cycle among its other entries.  So it is bijective, and for every system of
orientations the groups of the levels of the two paths agree (Ozsváth and Szabó, *Holomorphic
disks and topological invariants for closed three-manifolds*, Theorem 4.1 and p.52).

## Main results

* `FarFloer.Signs.exists_bijective_continuation`: the map of a generic family.
* `FarFloer.Signs.nonempty_lineGroup_addEquiv_of_paths`: independence of the path.
-/

open Set Function Finsupp HeegaardFloer FloerAnalysis FloerAnalysis.Degeneration
open FloerAnalysis.Continuation (IsPathJoining IsRegularMember)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FarFloer.Signs

/-- Two sums of products of sums agree when they agree over each value of a map of the pairs. -/
theorem sum_mul_finsum_eq_of_fibres {G C : Type*} [Fintype G] {A B A' B' : G → Type*}
    [∀ y, Finite (A y)] [∀ y, Finite (B y)] [∀ y, Finite (A' y)] [∀ y, Finite (B' y)]
    (π : (Σ y, A y × B y) → C) (π' : (Σ y, A' y × B' y) → C)
    {a : ∀ y, A y → ℤ} {b : ∀ y, B y → ℤ} {a' : ∀ y, A' y → ℤ} {b' : ∀ y, B' y → ℤ}
    (h : ∀ c, ∑ᶠ t : {t // π t = c}, a t.1.1 t.1.2.1 * b t.1.1 t.1.2.2 =
      ∑ᶠ t : {t // π' t = c}, a' t.1.1 t.1.2.1 * b' t.1.1 t.1.2.2) :
    ∑ y, (∑ᶠ s, a y s) * ∑ᶠ s, b y s = ∑ y, (∑ᶠ s, a' y s) * ∑ᶠ s, b' y s := by
  classical
  have := fun y => Fintype.ofFinite (A y)
  have := fun y => Fintype.ofFinite (B y)
  have := fun y => Fintype.ofFinite (A' y)
  have := fun y => Fintype.ofFinite (B' y)
  set T := Finset.univ.image π ∪ Finset.univ.image π'
  simp only [finsum_eq_sum_of_fintype, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  rw [← Fintype.sum_sigma' fun y (s : A y × B y) => a y s.1 * b y s.2,
    ← Fintype.sum_sigma' fun y (s : A' y × B' y) => a' y s.1 * b' y s.2,
    ← Finset.sum_fiberwise_of_maps_to (t := T) (g := π) fun t _ => Finset.mem_union_left _
      (Finset.mem_image_of_mem π (Finset.mem_univ t)),
    ← Finset.sum_fiberwise_of_maps_to (t := T) (g := π') fun t _ => Finset.mem_union_right _
      (Finset.mem_image_of_mem π' (Finset.mem_univ t))]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_subtype (p := fun t => π t = c) _ (by simp),
    Finset.sum_subtype (p := fun t => π' t = c) _ (by simp), ← finsum_eq_sum_of_fintype,
    ← finsum_eq_sum_of_fintype]
  exact h c

variable {D : PointedDiagram}

/-- The class meets neither the basepoints nor the further points. -/
private def Avoids (z : Finset D.Surface) {x y : D.Generator} (φ : Cls D.lower D.upper x y) :
    Prop :=
  IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ ∧
    ∀ q ∈ z, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) q φ 0

variable {z : Finset D.Surface}

/-- Avoiding both kinds of points is inherited by juxtaposition and, from it, by non-negative
classes. -/
private theorem avoids_juxtapose_iff
    (hz : ∀ q ∈ z, q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper)) {x y v : D.Generator}
    {φ : Cls D.lower D.upper x y} {ψ : Cls D.lower D.upper y v}
    (hφ : ∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), ∀ n,
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) q φ n → 0 ≤ n)
    (hψ : ∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), ∀ n,
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) q ψ n → 0 ≤ n) :
    Avoids z (juxtapose φ ψ) ↔ Avoids z φ ∧ Avoids z ψ := by
  refine ⟨fun h => ?_, fun h => ⟨((isWFree_juxtapose_iff (fun i => D.w_notMem i) x.2 y.2 v.2 φ
    ψ).1 h.1.1).2 h.2.1, fun q hq => ?_⟩⟩
  · obtain ⟨hw₁, hw₂⟩ := isWFree_of_juxtapose (fun i => hφ _ (D.w_notMem i))
      (fun i => hψ _ (D.w_notMem i)) h.1
    have hzero := fun q hq => isClassMultiplicity_zero_of_juxtapose (hz q hq) (hφ q (hz q hq))
      (hψ q (hz q hq)) (h.2 q hq)
    exact ⟨⟨hw₁, fun q hq => (hzero q hq).1⟩, hw₂, fun q hq => (hzero q hq).2⟩
  · simpa using isClassMultiplicity_juxtapose (hz q hq) x.2 y.2 v.2 (h.1.2 q hq) (h.2.2 q hq)

/-- A blocked class is one of index one that avoids both kinds of points. -/
private theorem isBlockedClass_iff
    (hz : ∀ q ∈ z, q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper)) {x y : D.Generator}
    (φ : Cls D.lower D.upper x y) :
    IsBlockedClass D z x y φ ↔
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 ∧ Avoids z φ := by
  obtain ⟨μ, hμ, huniq⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex
    D.isCurveFamily_lower D.isCurveFamily_upper D.crosses φ
  refine ⟨fun h => ⟨h.1 μ hμ ▸ hμ, h.2.1, fun q hq => (h.2.2 q hq 0).2 rfl⟩,
    fun h => ⟨fun ν hν => (huniq ν hν).trans (huniq 1 h.1).symm, h.2.1, fun q hq n => ?_⟩⟩
  obtain ⟨hqa, hqb⟩ := notMem_of_mem_offCurves (hz q hq)
  exact ⟨fun hn => DiagramClasses.hasClassMultiplicity_unique hqa hqb hn (h.2.2 q hq),
    fun hn => hn ▸ h.2.2 q hq⟩

/-- The signed count of the blocked classes is the sum over the discs that avoid both kinds of
points. -/
private theorem signedCount_isBlockedClass
    (hz : ∀ q ∈ z, q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper))
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
    (o : CoherentOrientation 𝒥 (torus (range ∘ D.lower)) (torus (range ∘ D.upper)))
    (J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))
    (x y : D.Generator) (hfin : Finite {t : Disc D.lower D.upper J x y // Avoids z t.1.1}) :
    o.signedCount J x y (IsBlockedClass D z x y) =
      ∑ᶠ t : {t : Disc D.lower D.upper J x y // Avoids z t.1.1},
        o.diskSign J t.1.1.1 t.1.2.1 := by
  classical
  have := Fintype.ofFinite {t : Disc D.lower D.upper J x y // Avoids z t.1.1}
  set π : {t : Disc D.lower D.upper J x y // Avoids z t.1.1} → Cls D.lower D.upper x y :=
    fun t => t.1.1.1 with hπ
  rw [finsum_eq_sum_of_fintype (α := {t : Disc D.lower D.upper J x y // Avoids z t.1.1}),
    ← Finset.sum_fiberwise_of_maps_to (t := Finset.univ.image π) (g := π)
      fun t _ => Finset.mem_image_of_mem π (Finset.mem_univ t)]
  unfold CoherentOrientation.signedCount
  rw [finsum_eq_sum_of_support_subset (s := Finset.univ.image π)]
  · refine Finset.sum_congr rfl fun φ hφ => ?_
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hφ
    rw [if_pos ((isBlockedClass_iff hz _).2 ⟨t.1.1.2, t.2⟩),
      Finset.sum_subtype (p := fun s => π s = π t) _ (by simp), ← finsum_eq_sum_of_fintype,
      ← finsum_set_coe_eq_finsum_mem]
    let e : ↥(Orbits D.lower D.upper J (π t)) ≃ {s : {t : Disc D.lower D.upper J x y //
        Avoids z t.1.1} // π s = π t} :=
      Equiv.ofBijective (fun O' => ⟨⟨⟨t.1.1, O'⟩, t.2⟩, rfl⟩) ⟨fun O₁ O₂ h =>
          eq_of_heq (Sigma.mk.inj_iff.1 (show (⟨t.1.1, O₁⟩ : Disc D.lower D.upper J x y) =
            ⟨t.1.1, O₂⟩ from congrArg (fun s => s.1.1) h)).2, by
        rintro ⟨⟨⟨⟨φ', hi⟩, O'⟩, ha⟩, h⟩
        obtain ⟨⟨⟨φ, hi'⟩, O⟩, ha'⟩ := t
        obtain rfl : φ' = φ := h
        exact ⟨O', rfl⟩⟩
    rw [← finsum_comp_equiv e]
    exact finsum_congr fun O' => rfl
  · intro φ hne
    rw [Function.mem_support] at hne
    split_ifs at hne with hφ
    · obtain ⟨O, hO, -⟩ := exists_ne_zero_of_finsum_mem_ne_zero hne
      obtain ⟨hi, ha⟩ := (isBlockedClass_iff hz φ).1 hφ
      exact Finset.mem_coe.2 (Finset.mem_image.2
        ⟨⟨⟨⟨φ, hi⟩, O, hO⟩, ha⟩, Finset.mem_univ _, rfl⟩)
    · exact absurd rfl hne

/-- The straight joining of a family of paths of the data. -/
private theorem isStraightJoining_of_isPath (A : AnalyticData D)
    {J₀ J₁ : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (h : IsPathJoining K J₀ J₁ 1) (hK : ∀ t, A.IsPath (K t)) :
    Continuation.IsStraightJoining (TR.lowerTorus D) (TR.upperTorus D) K 1 where
  tamed t := by
    obtain ⟨J, ⟨-, -, -, hdiag, -, hVT, hg⟩, -⟩ := A.exists_isNearlySymmetric
    exact Orientation.isTamedPath_of_isNearlySymmetricPathFor hdiag hg D.isCurveFamily_lower
      D.isCurveFamily_upper D.contMDiff_lower D.contMDiff_upper hVT (hK t)
  eq_bot t ht := (h.eq_bot t ht).trans (h.eq_bot (-1) le_rfl).symm
  eq_top t ht := (h.eq_top t ht).trans (h.eq_top 1 le_rfl).symm
  contDiffOn := h.contDiffOn
  straightα t _ hz := TorusChart.exists_straightening_lower A.toNearlySymmetricData (hK t) hz
  straightβ t _ hz := TorusChart.exists_straightening_upper A.toNearlySymmetricData (hK t) hz

variable (z)

/-- The signed broken pairs between two generators that avoid both kinds of points balance. -/
private theorem sum_entries_eq (A : AnalyticData D) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 2 < p) (hp' : p ≠ ⊤) (hadm : D.IsAdmissible)
    (hz : ∀ q ∈ z, q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper))
    {F : Orientation.FramedTori (d := D.d) (TR.lowerTorus D) (TR.upperTorus D)}
    {J₀ J₁ : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hI : A.IsPath (Orientation.complexPath D.d _)) (hF : F.ExtendsLocally)
    (hS : Continuation.IsStraightJoining (TR.lowerTorus D) (TR.upperTorus D) K 1)
    (hJ₀ : A.IsPath J₀) (hr₀ : D.IsHatRegular p J₀)
    (hJ₁ : A.IsPath J₁) (hr₁ : D.IsHatRegular p J₁)
    (hjoin : IsPathJoining K J₀ J₁ 1) (hK : ∀ t, A.IsPath (K t))
    (hreg : ∀ (a b : D.Generator) (φ : Cls D.lower D.upper a b),
      ∀ u ∈ familyPoints K a b φ, (∃ z z', u z ≠ u z') →
        IsRegularMember p K (TR.lowerTorus D) (TR.upperTorus D) a.1 b.1 u)
    (o : CoherentOrientation {J | A.IsPath J} (TR.lowerTorus D) (TR.upperTorus D))
    [Fintype D.Generator]
    [∀ x y, Finite {t : Point (familyPoints K) x y // Avoids z t.1.1}]
    [∀ x y, Finite {t : Disc D.lower D.upper J₀ x y // Avoids z t.1.1}]
    [∀ x y, Finite {t : Disc D.lower D.upper J₁ x y // Avoids z t.1.1}] (x v : D.Generator) :
    ∑ y, (∑ᶠ t : {t : Disc D.lower D.upper J₀ x y // Avoids z t.1.1},
          o.diskSign (x := x) (y := y) J₀ t.1.1.1 t.1.2.1) *
        (∑ᶠ t : {t : Point (familyPoints K) y v // Avoids z t.1.1},
          memberSign (a := y) (b := v) o K t.1.1.1 t.1.2.1) =
      ∑ y, (∑ᶠ t : {t : Point (familyPoints K) x y // Avoids z t.1.1},
          memberSign (a := x) (b := y) o K t.1.1.1 t.1.2.1) *
        ∑ᶠ t : {t : Disc D.lower D.upper J₁ y v // Avoids z t.1.1},
          o.diskSign (x := y) (y := v) J₁ t.1.1.1 t.1.2.1 := by
  classical
  have hpt : ∀ {x y : D.Generator} (t : Point (familyPoints K) x y),
      ∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), ∀ n,
        IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) q t.1.1 n → 0 ≤ n :=
    fun t _ hq _ hn => nonneg_familyPoints A hK ⟨_, t.2.2⟩ hq hn
  refine sum_mul_finsum_eq_of_fibres
    (fun t => juxtapose t.2.1.1.1.1 t.2.2.1.1.1) (fun t => juxtapose t.2.1.1.1.1 t.2.2.1.1.1)
    fun χ => ?_
  by_cases h : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) χ 1 ∧ Avoids z χ
  · have hs₀ : ∀ {y} (a : Disc D.lower D.upper J₀ x y) (b : Point (familyPoints K) y v),
        juxtapose a.1.1 b.1.1 = χ → Avoids z a.1.1 ∧ Avoids z b.1.1 := fun a b hab =>
      (avoids_juxtapose_iff hz (fun _ hq _ hn => nonneg_disc A hJ₀ a hq hn) (hpt b)).1
        (hab ▸ h.2)
    have hs₁ : ∀ {y} (a : Point (familyPoints K) x y) (b : Disc D.lower D.upper J₁ y v),
        juxtapose a.1.1 b.1.1 = χ → Avoids z a.1.1 ∧ Avoids z b.1.1 := fun a b hab =>
      (avoids_juxtapose_iff hz (hpt a) (fun _ hq _ hn => nonneg_disc A hJ₁ b hq hn)).1
        (hab ▸ h.2)
    let e₀ : {t : Σ y, Disc D.lower D.upper J₀ x y × Point (familyPoints K) y v //
          juxtapose t.2.1.1.1 t.2.2.1.1 = χ} ≃
        {t : Σ y, {a : Disc D.lower D.upper J₀ x y // Avoids z a.1.1} ×
            {b : Point (familyPoints K) y v // Avoids z b.1.1} //
          juxtapose t.2.1.1.1.1 t.2.2.1.1.1 = χ} :=
      { toFun := fun t => ⟨⟨t.1.1, ⟨t.1.2.1, (hs₀ _ _ t.2).1⟩, ⟨t.1.2.2, (hs₀ _ _ t.2).2⟩⟩, t.2⟩
        invFun := fun t => ⟨⟨t.1.1, t.1.2.1.1, t.1.2.2.1⟩, t.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    let e₁ : {t : Σ y, Point (familyPoints K) x y × Disc D.lower D.upper J₁ y v //
          juxtapose t.2.1.1.1 t.2.2.1.1 = χ} ≃
        {t : Σ y, {a : Point (familyPoints K) x y // Avoids z a.1.1} ×
            {b : Disc D.lower D.upper J₁ y v // Avoids z b.1.1} //
          juxtapose t.2.1.1.1.1 t.2.2.1.1.1 = χ} :=
      { toFun := fun t => ⟨⟨t.1.1, ⟨t.1.2.1, (hs₁ _ _ t.2).1⟩, ⟨t.1.2.2, (hs₁ _ _ t.2).2⟩⟩, t.2⟩
        invFun := fun t => ⟨⟨t.1.1, t.1.2.1.1, t.1.2.2.1⟩, t.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have key := finsum_diskSign_memberSign_eq_of_isWFree (o := o) A hp hp' hadm hI hF hS hJ₀ hr₀
      (fun c hc => A.toNearlySymmetricData.isPath_scaledPath hJ₀ hc) hJ₁ hr₁
      (fun c hc => A.toNearlySymmetricData.isPath_scaledPath hJ₁ hc) hjoin hK hreg h.1 h.2.1
    refine Eq.trans (Eq.symm (finsum_eq_of_bijective e₀ e₀.bijective fun t => ?_))
      (key.trans (finsum_eq_of_bijective e₁ e₁.bijective fun t => ?_))
    · rfl
    · rfl
  · have hsum : ∀ {y} (φ : Cls D.lower D.upper x y) (ψ : Cls D.lower D.upper y v) (i j : ℤ),
        i + j = 1 → IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ i →
        IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) ψ j →
        Avoids z (juxtapose φ ψ) → juxtapose φ ψ ≠ χ := by
      intro y φ ψ i j hij hi hj hav he
      subst he
      exact h ⟨(isMaslovIndex_juxtapose D.isCurveFamily_lower D.isCurveFamily_upper D.crosses x.2
        y.2 v.2 hi hj 1).2 hij.symm, hav⟩
    have hempty₀ : IsEmpty {t : Σ y, {a : Disc D.lower D.upper J₀ x y // Avoids z a.1.1} ×
          {b : Point (familyPoints K) y v // Avoids z b.1.1} //
        juxtapose t.2.1.1.1.1 t.2.2.1.1.1 = χ} := ⟨fun t => by
      obtain ⟨⟨y, ⟨a, ha⟩, ⟨b, hb⟩⟩, ht⟩ := t
      exact hsum a.1.1 b.1.1 1 0 rfl a.1.2 b.1.2 ((avoids_juxtapose_iff hz
        (fun _ hq _ hn => nonneg_disc A hJ₀ a hq hn) (hpt b)).2 ⟨ha, hb⟩) ht⟩
    have hempty₁ : IsEmpty {t : Σ y, {a : Point (familyPoints K) x y // Avoids z a.1.1} ×
          {b : Disc D.lower D.upper J₁ y v // Avoids z b.1.1} //
        juxtapose t.2.1.1.1.1 t.2.2.1.1.1 = χ} := ⟨fun t => by
      obtain ⟨⟨y, ⟨a, ha⟩, ⟨b, hb⟩⟩, ht⟩ := t
      exact hsum a.1.1 b.1.1 0 1 rfl a.1.2 b.1.2 ((avoids_juxtapose_iff hz (hpt a)
        (fun _ hq _ hn => nonneg_disc A hJ₁ b hq hn)).2 ⟨ha, hb⟩) ht⟩
    exact (@finsum_of_isEmpty _ _ _ hempty₀ _).trans (@finsum_of_isEmpty _ _ _ hempty₁ _).symm

/-- **The continuation map** of a generic family: its entries come from classes of index zero that
avoid both kinds of points, it commutes with the signed counts and it is bijective. -/
theorem exists_bijective_continuation (A : AnalyticData D) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 2 < p) (hp' : p ≠ ⊤) (hadm : D.IsAdmissible)
    (hz : ∀ q ∈ z, q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper))
    {J₀ J₁ : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hJ₀ : A.IsPath J₀) (hr₀ : D.IsHatRegular p J₀)
    (hJ₁ : A.IsPath J₁) (hr₁ : D.IsHatRegular p J₁)
    (o : CoherentOrientation {J | A.IsPath J} (TR.lowerTorus D) (TR.upperTorus D)) :
    ∃ f : (D.Generator →₀ ℤ) →ₗ[ℤ] (D.Generator →₀ ℤ),
      (∀ x y, f (single x 1) y ≠ 0 → ∃ φ : Cls D.lower D.upper x y,
        IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 0 ∧
          IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ ∧
          ∀ q ∈ z, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) q φ 0) ∧
      f ∘ₗ blockedDifferential z o J₀ = blockedDifferential z o J₁ ∘ₗ f ∧
      Function.Bijective f := by
  classical
  obtain ⟨K, hjoin, hK, hreg⟩ := Continuation.exists_genericFamily A hp hp' hJ₀ hJ₁
  obtain ⟨F₀, hF₀⟩ := Orientation.exists_framedTori D.isCurveFamily_lower D.isCurveFamily_upper
    D.crosses D.contMDiff_lower D.contMDiff_upper
  have hS := isStraightJoining_of_isPath A hjoin hK
  have hI : A.IsPath (Orientation.complexPath D.d _) :=
    Orientation.scaledPath_zero J₀ ▸
      A.toNearlySymmetricData.isPath_scaledPath hJ₀ (left_mem_Icc.2 zero_le_one)
  have := D.finite_generator
  have := Fintype.ofFinite D.Generator
  have hfD : ∀ {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)},
      A.IsPath J → D.IsHatRegular p J → ∀ x y,
        Finite {t : Disc D.lower D.upper J x y // Avoids z t.1.1} := fun hJ hr x y =>
    have := finite_disc_isWFree A hp hp' hadm hJ hr x y
    Finite.of_injective (β := {t : Disc D.lower D.upper _ x y //
        IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w t.1.1})
      (fun t => ⟨t.1, t.2.1⟩) fun a b h => Subtype.ext (congrArg (fun t => t.1) h)
  have := hfD hJ₀ hr₀
  have := hfD hJ₁ hr₁
  have hfP : ∀ x y, Finite {t : Point (familyPoints K) x y // Avoids z t.1.1} := fun x y =>
    have := finite_point_isWFree A hp hp' hadm hJ₀ hr₀ hJ₁ hr₁ hjoin hK hreg x y
    Finite.of_injective (β := {t : Point (familyPoints K) x y //
        IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w t.1.1})
      (fun t => ⟨t.1, t.2.1⟩) fun a b h => Subtype.ext (congrArg (fun t => t.1) h)
  have hdom : ∀ {x y : D.Generator} (t : Point (familyPoints K) x y),
      ∃ f, IsDomain (range ∘ D.lower) (range ∘ D.upper) t.1.1 f ∧
        ∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), 0 ≤ f q :=
    fun t => Continuation.exists_nonneg_isDomain A hK t.2.2
  have hpt : ∀ {x y : D.Generator} (t : Point (familyPoints K) x y),
      ∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), ∀ n,
        IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) q t.1.1 n → 0 ≤ n :=
    fun t _ hq _ hn => nonneg_familyPoints A hK ⟨_, t.2.2⟩ hq hn
  let P : D.Generator → D.Generator → ℤ := fun x y =>
    ∑ᶠ t : {t : Point (familyPoints K) x y // Avoids z t.1.1},
      memberSign (a := x) (b := y) o K t.1.1.1 t.1.2.1
  let f : (D.Generator →₀ ℤ) →ₗ[ℤ] (D.Generator →₀ ℤ) :=
    linearCombination ℤ fun x => ∑ᶠ y, single y (P x y)
  have hf : ∀ x y, f (single x 1) y = P x y := fun x y => by
    simp [f, finsum_eq_sum_of_fintype, Finsupp.finsetSum_apply, single_apply]
  have hwit : ∀ x y, P x y ≠ 0 → ∃ t : Point (familyPoints K) x y, Avoids z t.1.1 := fun x y h => by
    by_contra hne
    have : IsEmpty {t : Point (familyPoints K) x y // Avoids z t.1.1} :=
      ⟨fun t => hne ⟨t.1, t.2⟩⟩
    exact h (finsum_of_isEmpty _)
  refine ⟨f, fun x y hy => ?_, ?_, ?_⟩
  · obtain ⟨t, ht⟩ := hwit x y (hf x y ▸ hy)
    exact ⟨t.1.1, t.1.2, ht⟩
  · refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring (Finsupp.ext fun v => ?_)
    have happ : ∀ (g : (D.Generator →₀ ℤ) →ₗ[ℤ] (D.Generator →₀ ℤ)) (u : D.Generator →₀ ℤ),
        g u v = ∑ y, u y * g (single y 1) v := fun g u => by
      conv_lhs => rw [← Finsupp.univ_sum_single u]
      rw [map_sum, Finsupp.finsetSum_apply]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [show single y (u y) = u y • single y (1 : ℤ) by rw [smul_single, smul_eq_mul, mul_one],
        map_smul, Finsupp.smul_apply, smul_eq_mul]
    simp only [LinearMap.comp_apply, lsingle_apply]
    rw [happ f, happ (blockedDifferential z o J₁)]
    simp only [blockedDifferential_single_apply, hf]
    simp only [signedCount_isBlockedClass hz o J₀ _ _ (hfD hJ₀ hr₀ _ _),
      signedCount_isBlockedClass hz o J₁ _ _ (hfD hJ₁ hr₁ _ _)]
    exact sum_entries_eq z A hp hp' hadm hz hI hF₀ hS hJ₀ hr₀ hJ₁ hr₁ hjoin hK hreg o x v
  have hper : ∀ (x : D.Generator) (φ : Cls D.lower D.upper x x) (g : D.Surface → ℤ),
      IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ →
      IsDomain (range ∘ D.lower) (range ∘ D.upper) φ g →
      ∃ g' : D.Surface → ℤ, Manifold3.IsPeriodicDomain univ (Manifold3.circleSet D.lower)
          (Manifold3.circleSet D.upper) (range D.w) g' ∧
        EqOn g' g (offCurves (range ∘ D.lower) (range ∘ D.upper)) := fun x φ g hφ hg =>
    ⟨g, by
      simpa using D.isPeriodicDomain_sub_const hg (c := 0) fun m =>
        ((hg _ (D.w_notMem m) 0).1 ((hφ m 0).2 rfl)).symm, fun _ _ => rfl⟩
  have hends : ∀ s t, K t s = K (max (-1) (min 1 t)) s :=
    fun s t => congrFun (hjoin.apply_clamp le_rfl zero_le_one t).symm s
  have henergy : ∀ (G : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin D.d → ℂ) ∞ (Fin D.d → ℂ)
        fun q : SymmetricProductSpace D.Surface D.d => TangentSpace 𝓘(ℝ, Fin D.d → ℂ) q)
      (q q' : SymmetricProductSpace D.Surface D.d)
      (ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) q q'),
      ∀ u ∈ Continuation.discs K (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) q q' ψ,
        energy G (Metric.ball 0 1) (diskExtension u) ≠ ⊤ := fun G q q' ψ u hu => by
    obtain ⟨hq, hq'⟩ := ends_mem_tori hu.2.choose
    have h := Continuation.isSmoothUpToBoundary_and_hasExponentialEnds
      (x := ⟨q, hq⟩) (y := ⟨q', hq'⟩) A hjoin hK hu
    exact EN.energy_ball_ne_top h.1 h.2
  obtain ⟨wt, hwt⟩ := PointedDiagram.exists_weight_lt_of_nonneg_domain hadm hper
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨G⟩ := exists_riemannianMetric (M := SymmetricProductSpace D.Surface D.d)
    (E := Fin D.d → ℂ)
  refine bijective_of_isUnit_acyclic (Equiv.refl _) f (fun x => ?_) fun x hcycle => ?_
  · have hone := natCard_continuation_self A.toNearlySymmetricData hadm
      (J := fun s t => K t s) hjoin.isAlmostComplexFamily hK hends henergy x
    rw [← Nat.card_congr (α := {t : Point (familyPoints K) x x // Avoids z t.1.1})
      { toFun := fun t => ⟨⟨t.1.1.1, t.2.1, t.1.1.2⟩, t.1.2⟩
        invFun := fun t => ⟨⟨⟨t.1.1, t.1.2.2⟩, t.2⟩, t.1.2.1, fun q hq => by
          obtain ⟨g, hg, hg0⟩ := hdom (⟨⟨t.1.1, t.1.2.2⟩, t.2⟩ : Point (familyPoints K) x x)
          obtain ⟨g', hg', he⟩ := hper x t.1.1 g t.1.2.1 hg
          exact (hg q (hz q hq) 0).2
            (PointedDiagram.eq_zero_of_nonneg_domain_loop hadm hg' he hg0 q (hz q hq)).symm⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }, Nat.card_eq_one_iff_unique] at hone
    obtain ⟨_, ⟨t⟩⟩ := hone
    have := uniqueOfSubsingleton t
    rw [Equiv.refl_apply, hf, show P x x = _ from finsum_unique _, Int.isUnit_iff]
    exact memberSign_point_eq_one_or hI hF₀ hS hjoin hK hp hp' hreg _
  · have hlt : ∀ a b, a ≠ b ∧ f (single a 1) (Equiv.refl _ b) ≠ 0 → wt b < wt a := by
      rintro a b ⟨hne, h⟩
      obtain ⟨t, ht⟩ := hwit a b (hf a b ▸ h)
      obtain ⟨g, hg, hg0⟩ := hdom t
      refine hwt a b t.1.1 g ht.1 hg hg0 (by_contra fun hall => hne ?_)
      push Not at hall
      exact (Subtype.ext (eq_const_of_continuation A.toNearlySymmetricData G
        (J := fun s t => K t s) hK hends t.2.2 (henergy G _ _ _ _ t.2.2) hg hall).2).symm
    have : ∀ b, Relation.TransGen
        (fun a b => a ≠ b ∧ f (single a 1) (Equiv.refl _ b) ≠ 0) x b → wt b < wt x :=
      fun b hb => by
        induction hb with
        | single h => exact hlt _ _ h
        | tail _ h ih => exact (hlt _ _ h).trans ih
    exact lt_irrefl _ (this x hcycle)

/-- **Independence of the path.**  Two paths of the data regular for the hat complex have isomorphic
groups of the levels, for every system of orientations and every level function. -/
theorem nonempty_lineGroup_addEquiv_of_paths (A : AnalyticData D) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 2 < p) (hp' : p ≠ ⊤) (hadm : D.IsAdmissible)
    (hz : ∀ q ∈ z, q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper))
    {J₀ J₁ : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hJ₀ : A.IsPath J₀) (hr₀ : D.IsHatRegular p J₀)
    (hJ₁ : A.IsPath J₁) (hr₁ : D.IsHatRegular p J₁)
    (o : CoherentOrientation {J | A.IsPath J} (TR.lowerTorus D) (TR.upperTorus D))
    {L : D.Generator → ℤ} (hL : D.IsLevel z L) (b : ℤ) :
    Nonempty (lineGroup D z o J₀ L b ≃+ lineGroup D z o J₁ L b) := by
  obtain ⟨f, hclass, hcomm, hbij⟩ :=
    exists_bijective_continuation z A hp hp' hadm hz hJ₀ hr₀ hJ₁ hr₁ o
  have hlevel : ∀ x, f (single x 1) ∈ supported ℤ ℤ {y | L y = L x} := fun x y hy => by
    obtain ⟨φ, -, hw, hφ⟩ := hclass x y (by rwa [Finset.mem_coe, mem_support_iff] at hy)
    exact (sub_eq_zero.1 (by simpa using hL x y φ 0 0 (fun i => (hw i 0).2 rfl) hφ)).symm
  have hc := LinearMap.congr_fun hcomm
  simp only [LinearMap.comp_apply] at hc
  have h := nonempty_supportedHomology_addEquiv_of_bijective_homology (L := L) (L' := L) (c := 0)
    (blockedDifferential_single_mem o J₀ hL) (blockedDifferential_single_mem o J₁ hL)
    (fun x => by simpa using hlevel x) hcomm
    (fun a _ ⟨w, hw⟩ => by
      obtain ⟨u, rfl⟩ := hbij.2 w
      exact ⟨u, hbij.1 ((hc u).trans hw)⟩)
    (fun b' hb' => by
      obtain ⟨a, rfl⟩ := hbij.2 b'
      exact ⟨a, hbij.1 ((hc a).trans (hb'.trans (map_zero f).symm)), 0, by simp⟩) b
  rw [add_zero] at h
  exact ⟨((nonempty_lineGroup_addEquiv o J₀ hL b).some.symm.trans h.some).trans
    (nonempty_lineGroup_addEquiv o J₁ hL b).some⟩

end FarFloer.Signs

end
