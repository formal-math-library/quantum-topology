/-
Lemmas only: signed counts of a diagram whose nonnegative rigid classes are rectangles of a grid.
-/
import Canon.Lemmas.ComparisonTheorems.HatHomology.DiscClass
import Canon.Lemmas.ComparisonTheorems.HatHomology.FreeSigns
import Canon.Lemmas.FloerApplications.Signs.Grid.Proofs.SignedRectangles
import Canon.Lemmas.FloerApplications.Signs.Nice.Proofs.HatBridge

/-!
# Signed rectangles on a larger diagram

When tubes are added to the torus diagram of a grid, with two new circles on each, a generator of
the larger diagram is a state of the grid with a choice of a common point for each new pair.  Off
the basepoints the nonnegative classes of index one that keep the choices are the rectangles of the
grid without an `O`.  Near the complex structure each of them has one orbit of discs.  So a coherent
system of orientations gives, for every choice of the new points, signs to the rectangles without an
`O` such that the squares without an `O` anticommute, and the signed counts of discs are those of
rectangles (compare Manolescu, Ozsváth and Sarkar, proof of Theorem 1.1, with signs).

## Main definitions

* `ComparisonTheorems.HatHomology.HasGridClasses`: the classes of the larger diagram.

## Main results

* `ComparisonTheorems.HatHomology.HasGridClasses.exists_signs`: the signs and the counts.
-/

noncomputable section

open Set Filter HeegaardFloer FloerAnalysis FarFloer.Signs Equiv
open FarFloer.Based (IsHatClass)
open Grid (EmptyRectB juxt avoidingBoundary avoidingBoundary_single)
open scoped Manifold ContDiff Topology ENNReal

namespace ComparisonTheorems.HatHomology

variable {n : ℕ}

/-- The function `f` is the domain of the class `φ`, is nowhere negative and vanishes at the
basepoints. -/
structure IsFreeDomain {R : PointedDiagram} {x y : R.Generator} (φ : DiscClass R x y)
    (f : R.Surface → ℤ) : Prop where
  isDomain : IsDomain (range ∘ R.lower) (range ∘ R.upper) φ f
  nonneg : ∀ q ∈ offCurves (range ∘ R.lower) (range ∘ R.upper), 0 ≤ f q
  apply_w : ∀ m, f (R.w m) = 0

/-- The nonnegative classes off the basepoints of the diagram `R` are those of the grid diagram `G`:
a generator is a state with an element of `B`, a class does not raise the height of this element,
keeps it if it vanishes at every `X`, and if it is kept and the index is one, the class is a
rectangle without an `O`.  All these rectangles occur. -/
structure HasGridClasses (G : Grid.Diagram n) (R : PointedDiagram) {B : Type} (height : B → ℕ)
    (gen : Perm (Fin n) × B ≃ R.Generator) (cell : Fin n × Fin n → R.Surface) : Prop where
  cell_mem : ∀ p, G.O p.1 ≠ p.2 → cell p ∈ offCurves (range ∘ R.lower) (range ∘ R.upper)
  eq_or_height_lt : ∀ (x y : Perm (Fin n)) (a b : B) (φ : DiscClass R (gen (x, a)) (gen (y, b)))
    (f : R.Surface → ℤ), IsFreeDomain φ f → a = b ∨ height b < height a
  eq_of_apply_X : ∀ (x y : Perm (Fin n)) (a b : B) (φ : DiscClass R (gen (x, a)) (gen (y, b)))
    (f : R.Surface → ℤ), IsFreeDomain φ f → (∀ i, f (cell (i, G.X i)) = 0) → a = b
  exists_rect : ∀ (x y : Perm (Fin n)) (a : B) (φ : DiscClass R (gen (x, a)) (gen (y, a)))
    (f : R.Surface → ℤ), IsFreeDomain φ f →
    IsMaslovIndex (range ∘ R.lower) (range ∘ R.upper) φ 1 →
      ∃ r : EmptyRectB n, r.src = x ∧ r.tgt = y ∧ (∀ i, r.rect.chain (i, G.O i) = 0) ∧
        ∀ p, G.O p.1 ≠ p.2 → f (cell p) = r.rect.chain p
  eq_of_apply_cell : ∀ (x y : Perm (Fin n)) (a : B) (φ ψ : DiscClass R (gen (x, a)) (gen (y, a)))
    (f g : R.Surface → ℤ), IsFreeDomain φ f → IsFreeDomain ψ g →
    (∀ p, G.O p.1 ≠ p.2 → f (cell p) = g (cell p)) → φ = ψ
  exists_class : ∀ r : EmptyRectB n, (∀ i, r.rect.chain (i, G.O i) = 0) → ∀ a : B,
    ∃ (φ : DiscClass R (gen (r.src, a)) (gen (r.tgt, a))) (f : R.Surface → ℤ), IsFreeDomain φ f ∧
      (∀ p, G.O p.1 ≠ p.2 → f (cell p) = r.rect.chain p) ∧
      IsMaslovIndex (range ∘ R.lower) (range ∘ R.upper) φ 1 ∧ Cells.HasNoFlatDomainsBelow R f ∧
      (IsPolygonDomain (range ∘ R.lower) (range ∘ R.upper) 1 (gen (r.src, a)).1
          (gen (r.tgt, a)).1 f ∨
        IsPolygonDomain (range ∘ R.lower) (range ∘ R.upper) 2 (gen (r.src, a)).1
          (gen (r.tgt, a)).1 f)

/-- The signed number of orbits of one class. -/
def orbitCount {R : PointedDiagram}
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin R.d → ℂ) (SymmetricProductSpace R.Surface R.d))}
    (o : CoherentOrientation 𝒥 (torus (range ∘ R.lower)) (torus (range ∘ R.upper)))
    (J : EndomorphismPath 𝓘(ℝ, Fin R.d → ℂ) (SymmetricProductSpace R.Surface R.d))
    {x y : R.Generator} (φ : DiscClass R x y) : ℤ :=
  ∑ᶠ O ∈ unparametrizedModuli 𝓘(ℝ, Fin R.d → ℂ) J (torus (range ∘ R.lower))
    (torus (range ∘ R.upper)) x.1 y.1 φ, o.diskSign (x := x) (y := y) J φ O

variable {G : Grid.Diagram n} {R : PointedDiagram} {B : Type} {height : B → ℕ}
  {gen : Perm (Fin n) × B ≃ R.Generator} {cell : Fin n × Fin n → R.Surface}

/-- **One orbit for every rectangle without an `O`**, near the complex structure. -/
theorem HasGridClasses.eventually_ncard_eq_one (H : HasGridClasses G R height gen cell) [Finite B]
    (A : AnalyticData R) :
    ∀ᶠ (K : EndomorphismPath 𝓘(ℝ, Fin R.d → ℂ) (SymmetricProductSpace R.Surface R.d)) in
      𝓝[{K | A.IsPath K}] complexStructurePath (d := R.d) (SymmetricProductSpace R.Surface R.d),
      ∀ r : EmptyRectB n, (∀ i, r.rect.chain (i, G.O i) = 0) → ∀ (a : B)
        (φ : DiscClass R (gen (r.src, a)) (gen (r.tgt, a))) (f : R.Surface → ℤ),
        IsFreeDomain φ f → (∀ p, G.O p.1 ≠ p.2 → f (cell p) = r.rect.chain p) →
          (unparametrizedModuli 𝓘(ℝ, Fin R.d → ℂ) K (torus (range ∘ R.lower))
            (torus (range ∘ R.upper)) (gen (r.src, a)).1 (gen (r.tgt, a)).1 φ).ncard = 1 := by
  refine eventually_all.2 fun r => ?_
  by_cases hr : ∀ i, r.rect.chain (i, G.O i) = 0
  swap
  · exact Eventually.of_forall fun K h => absurd h hr
  simp only [hr, implies_true, forall_const]
  refine eventually_all.2 fun a => ?_
  obtain ⟨φ₀, f₀, hf₀, hcell, hμ, hflat, hpoly⟩ := H.exists_class r hr a
  have h := FarFloer.SuturedNotTaut.eventually_ncard_eq_one_of_below A (x := gen (r.src, a))
    (y := gen (r.tgt, a)) hf₀.isDomain hf₀.apply_w hμ hflat hpoly
  filter_upwards [h] with K hK φ f hf hval
  obtain rfl : φ = φ₀ := H.eq_of_apply_cell _ _ a φ φ₀ f f₀ hf hf₀ fun p hp =>
    (hval p hp).trans (hcell p hp).symm
  refine Eq.trans (congrArg Set.ncard ?_) hK
  ext O
  refine ⟨fun hO => mem_iUnion₂.2 ⟨φ, hf₀.isDomain, hO⟩, fun hO => ?_⟩
  obtain ⟨ψ, hψ, hO⟩ := mem_iUnion₂.1 hO
  obtain rfl : ψ = φ := H.eq_of_apply_cell _ _ a ψ φ f₀ f₀ ⟨hψ, hf₀.nonneg, hf₀.apply_w⟩ hf₀
    fun _ _ => rfl
  exact hO

/-- A class with orbits of discs has a nonnegative domain. -/
theorem nonneg_of_orbitCount_ne_zero {A : AnalyticData R}
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin R.d → ℂ) (SymmetricProductSpace R.Surface R.d))}
    {o : CoherentOrientation 𝒥 (torus (range ∘ R.lower)) (torus (range ∘ R.upper))}
    {J : EndomorphismPath 𝓘(ℝ, Fin R.d → ℂ) (SymmetricProductSpace R.Surface R.d)}
    (hJ : A.IsPath J) {x y : R.Generator} {φ : DiscClass R x y} (h : orbitCount o J φ ≠ 0)
    {f : R.Surface → ℤ} (hf : IsDomain (range ∘ R.lower) (range ∘ R.upper) φ f) :
    ∀ q ∈ offCurves (range ∘ R.lower) (range ∘ R.upper), 0 ≤ f q := by
  obtain ⟨O, hO⟩ : ∃ O, O ∈ unparametrizedModuli 𝓘(ℝ, Fin R.d → ℂ) J (torus (range ∘ R.lower))
      (torus (range ∘ R.upper)) x.1 y.1 φ := by
    by_contra hno
    push Not at hno
    exact h (finsum_mem_eq_zero_of_forall_eq_zero fun O hO => absurd hO (hno O))
  obtain ⟨u, hu, rfl⟩ := hO
  exact fun q hq => GLUA.isClassMultiplicity_nonneg A.toNearlySymmetricData hJ hu hq
    ((hf _ hq _).2 rfl)

/-- A class counted by the hat differential, by its domain. -/
theorem isHatClass_iff {x y : R.Generator} {φ : DiscClass R x y} {f : R.Surface → ℤ}
    (hf : IsDomain (range ∘ R.lower) (range ∘ R.upper) φ f) :
    IsHatClass (toBasedDiagram R) x y φ ↔
      IsMaslovIndex (range ∘ R.lower) (range ∘ R.upper) φ 1 ∧ ∀ m, f (R.w m) = 0 := by
  refine ⟨fun h => ⟨(h.1 1).2 rfl, fun m => (h.2 m _).1 ((hf _ (R.w_notMem m) _).2 rfl)⟩,
    fun ⟨h1, hw⟩ => ⟨fun ν => ⟨fun hν => (DiagramClasses.existsUnique_hasClassMaslovIndex
      R.isCurveFamily_lower R.isCurveFamily_upper R.crosses φ).unique hν h1, fun e => e ▸ h1⟩,
      fun m ν => (hf _ (R.w_notMem m) _).trans (by rw [show f (R.w m) = 0 from hw m])⟩⟩

/-- A class that the signed hat count of a path sees has a nonnegative domain off the basepoints. -/
theorem exists_isFreeDomain {A : AnalyticData R}
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin R.d → ℂ) (SymmetricProductSpace R.Surface R.d))}
    {o : CoherentOrientation 𝒥 (torus (range ∘ R.lower)) (torus (range ∘ R.upper))}
    {J : EndomorphismPath 𝓘(ℝ, Fin R.d → ℂ) (SymmetricProductSpace R.Surface R.d)}
    (hJ : A.IsPath J) {x y : R.Generator} {φ : DiscClass R x y}
    (hφ : IsHatClass (toBasedDiagram R) x y φ) (h : orbitCount o J φ ≠ 0) :
    ∃ f, IsFreeDomain φ f ∧ IsMaslovIndex (range ∘ R.lower) (range ∘ R.upper) φ 1 := by
  obtain ⟨f, hf⟩ := exists_isDomain φ
  obtain ⟨h1, hw⟩ := (isHatClass_iff hf).1 hφ
  exact ⟨f, ⟨hf, nonneg_of_orbitCount_ne_zero hJ h hf, hw⟩, h1⟩

/-- A non-zero entry of the signed hat differential comes from such a class. -/
theorem exists_isFreeDomain_of_signedCount_ne_zero {A : AnalyticData R}
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin R.d → ℂ) (SymmetricProductSpace R.Surface R.d))}
    {o : CoherentOrientation 𝒥 (torus (range ∘ R.lower)) (torus (range ∘ R.upper))}
    {J : EndomorphismPath 𝓘(ℝ, Fin R.d → ℂ) (SymmetricProductSpace R.Surface R.d)}
    (hJ : A.IsPath J) {x y : R.Generator}
    (h : o.signedCount J x y (IsHatClass (toBasedDiagram R) x y) ≠ 0) :
    ∃ (φ : DiscClass R x y) (f : R.Surface → ℤ), IsFreeDomain φ f ∧
      IsMaslovIndex (range ∘ R.lower) (range ∘ R.upper) φ 1 := by
  classical
  obtain ⟨φ, hφ⟩ := not_forall.1 fun h' => h (finsum_eq_zero_of_forall_eq_zero h')
  obtain ⟨hφP, hne⟩ := ite_ne_right_iff.1 hφ
  exact ⟨φ, exists_isFreeDomain hJ hφP hne⟩

/-- On generic paths every rigid orbit has a sign, and the signed pairs of orbits over each class of
index two off the basepoints cancel. -/
theorem holdsForGenericPath_orbitCount (A : AnalyticData R) :
    A.HoldsForGenericPath fun J =>
      ∀ o : CoherentOrientation {K | A.IsPath K} (torus (range ∘ R.lower))
          (torus (range ∘ R.upper)),
        (∀ (x y : R.Generator) (φ : DiscClass R x y),
          IsMaslovIndex (range ∘ R.lower) (range ∘ R.upper) φ 1 →
          ∀ O ∈ unparametrizedModuli 𝓘(ℝ, Fin R.d → ℂ) J (torus (range ∘ R.lower))
              (torus (range ∘ R.upper)) x.1 y.1 φ,
            o.diskSign (x := x) (y := y) J φ O = 1 ∨ o.diskSign (x := x) (y := y) J φ O = -1) ∧
        ∀ (x z : R.Generator) (χ : DiscClass R x z),
          IsMaslovIndex (range ∘ R.lower) (range ∘ R.upper) χ 2 →
          IsWFree (range ∘ R.lower) (range ∘ R.upper) R.w χ →
          ∑ᶠ t : {t : Σ y : R.Generator, DiscClass R x y × DiscClass R y z //
              IsMaslovIndex (range ∘ R.lower) (range ∘ R.upper) t.2.1 1 ∧
                IsMaslovIndex (range ∘ R.lower) (range ∘ R.upper) t.2.2 1 ∧
                juxtapose t.2.1 t.2.2 = χ},
            orbitCount o J t.1.2.1 * orbitCount o J t.1.2.2 = 0 := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  refine TR.holdsForGenericPath_regularDiscs A hp ENNReal.ofNat_ne_top
    (A.hasDiscIndex hp ENNReal.ofNat_ne_top) fun J hJ o => ⟨fun x y φ hμ O hO => ?_,
      fun x z χ hμ hfree => ?_⟩
  · refine diskSign_eq_one_or_of_isRegularDisc A hp ENNReal.ofNat_ne_top (fun _ h => h) o J.2 hμ
      (fun u hu => ?_) hO
    exact hJ x y u (TR.mem_moduliSpace_iff_isDisc.1 hu).1
      (GLUA.exists_ne_of_isMaslovIndex R.isCurveFamily_lower R.isCurveFamily_upper R.crosses x.2 hμ
        one_ne_zero hu.2.choose hu.2.choose_spec.1)
  · exact finsum_classPairs_eq_zero o J.1
      (finite_brokenPair_of_isWFree (A := A) hp ENNReal.ofNat_ne_top J.2 hJ hfree)
      (finsum_diskSign_mul_eq_zero_of_isWFree A (fun _ h => h) o hp ENNReal.ofNat_ne_top J.2 hJ hμ
        hfree)

/-- The class of a rectangle without an `O`, between states that are equal to its ends. -/
theorem HasGridClasses.exists_class_of_eq (H : HasGridClasses G R height gen cell)
    {r : EmptyRectB n} (hr : ∀ i, r.rect.chain (i, G.O i) = 0) (a : B) {x y : Perm (Fin n)}
    (hs : r.src = x) (ht : r.tgt = y) :
    ∃ (φ : DiscClass R (gen (x, a)) (gen (y, a))) (f : R.Surface → ℤ), IsFreeDomain φ f ∧
      (∀ p, G.O p.1 ≠ p.2 → f (cell p) = r.rect.chain p) ∧
      IsMaslovIndex (range ∘ R.lower) (range ∘ R.upper) φ 1 := by
  subst hs ht
  obtain ⟨φ, f, h1, h2, h3, -⟩ := H.exists_class r hr a
  exact ⟨φ, f, h1, h2, h3⟩

section Counts

variable {A : AnalyticData R}
  {o : CoherentOrientation {K | A.IsPath K} (torus (range ∘ R.lower)) (torus (range ∘ R.upper))}
  {J : EndomorphismPath 𝓘(ℝ, Fin R.d → ℂ) (SymmetricProductSpace R.Surface R.d)}
  {σ : EmptyRectB n → ℤˣ} {a : B}

/-- The counts of the classes off the basepoints are those of the rectangles without an `O`. -/
theorem HasGridClasses.signedCount_eq (H : HasGridClasses G R height gen cell) (hJ : A.IsPath J)
    (hσ : ∀ (r : EmptyRectB n) (x y : Perm (Fin n)), r.src = x → r.tgt = y →
      (∀ i, r.rect.chain (i, G.O i) = 0) → ∀ (φ : DiscClass R (gen (x, a)) (gen (y, a))) f,
        IsFreeDomain φ f → (∀ p, G.O p.1 ≠ p.2 → f (cell p) = r.rect.chain p) →
          orbitCount o J φ = σ r) (x y : Perm (Fin n)) :
    o.signedCount J (gen (x, a)) (gen (y, a)) (IsHatClass (toBasedDiagram R) _ _) =
      avoidingBoundary ℤ σ (oCells G) (Finsupp.single x 1) y := by
  classical
  rw [avoidingBoundary_single, Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply, Int.cast_id]
  rw [← Finset.sum_filter, Finset.filter_filter]
  set T := Finset.univ.filter fun r : EmptyRectB n =>
    (r.src = x ∧ r.rect.Avoids (oCells G)) ∧ r.tgt = y
  have hT : ∀ r : T, r.1.src = x ∧ r.1.tgt = y ∧ ∀ i, r.1.rect.chain (i, G.O i) = 0 := fun r => by
    obtain ⟨⟨h1, h2⟩, h3⟩ := (Finset.mem_filter.1 r.2).2
    exact ⟨h1, h3, (avoids_oCells G).1 h2⟩
  choose cls dom hdom hcls hμ using fun r : T =>
    H.exists_class_of_eq (hT r).2.2 a (hT r).1 (hT r).2.1
  have hinj : Function.Injective cls := fun r r' e => by
    refine Subtype.ext (Grid.EmptyRectB.ext_chain ((hT r).1.trans (hT r').1.symm)
      ((hT r).2.1.trans (hT r').2.1.symm) (funext fun p => ?_))
    by_cases hp : G.O p.1 = p.2
    · obtain ⟨i, l⟩ := p
      obtain rfl : G.O i = l := hp
      rw [(hT r).2.2, (hT r').2.2]
    · rw [← hcls r p hp, ← hcls r' p hp]
      exact (hdom r).isDomain.eqOn (e ▸ (hdom r').isDomain) (H.cell_mem p hp)
  refine (finsum_eq_sum_of_support_subset _ (s := T.attach.image cls) fun φ hφ => ?_).trans ?_
  · obtain ⟨hφP, hne⟩ := ite_ne_right_iff.1 hφ
    obtain ⟨f, hf, hμφ⟩ := exists_isFreeDomain hJ hφP hne
    obtain ⟨r, hs, ht, hO, hD⟩ := H.exists_rect x y a φ f hf hμφ
    have hr : r ∈ T := Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨hs, (avoids_oCells G).2 hO⟩, ht⟩
    refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨⟨r, hr⟩, Finset.mem_attach _ _, ?_⟩)
    exact H.eq_of_apply_cell x y a _ _ _ _ (hdom _) hf fun p hp =>
      (hcls _ p hp).trans (hD p hp).symm
  · rw [Finset.sum_image hinj.injOn, ← Finset.sum_attach T fun r => (σ r : ℤ)]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [if_pos ((isHatClass_iff (hdom r).isDomain).2 ⟨hμ r, (hdom r).apply_w⟩)]
    exact hσ r.1 x y (hT r).1 (hT r).2.1 (hT r).2.2 _ _ (hdom r) (hcls r)

end Counts

/-- **The signs of the rectangles without an `O`.**  Every generic property is shared by a path on
which each coherent orientation gives, for every element of `B`, signs to the empty rectangles such
that the squares without an `O` anticommute and the signed hat counts are those of the rectangles
without an `O`. -/
theorem HasGridClasses.exists_signs (H : HasGridClasses G R height gen cell) [Finite B]
    (A : AnalyticData R)
    {P : EndomorphismPath 𝓘(ℝ, Fin R.d → ℂ) (SymmetricProductSpace R.Surface R.d) → Prop}
    (hP : A.HoldsForGenericPath P) :
    ∃ J, A.IsPath J ∧ P J ∧ ∀ o : CoherentOrientation {K | A.IsPath K}
        (torus (range ∘ R.lower)) (torus (range ∘ R.upper)),
      ∃ σ : B → EmptyRectB n → ℤˣ,
        (∀ (a : B) (r₁ r₂ r₁' r₂' : EmptyRectB n),
          r₁.tgt = r₂.src → r₁'.tgt = r₂'.src → r₁.src = r₁'.src → r₂.tgt = r₂'.tgt →
          juxt r₁ r₂ = juxt r₁' r₂' → (∀ i, juxt r₁ r₂ (i, G.O i) = 0) →
          [r₁, r₂, r₁', r₂'].Nodup → σ a r₁ * σ a r₂ = -(σ a r₁' * σ a r₂')) ∧
        ∀ (a : B) (x y : Perm (Fin n)),
          o.signedCount J (gen (x, a)) (gen (y, a)) (IsHatClass (toBasedDiagram R) _ _) =
            avoidingBoundary ℤ (σ a) (oCells G) (Finsupp.single x 1) y := by
  classical
  obtain ⟨J, hJ, hPJ, hg, hone⟩ := exists_eventually_and_of_holdsForGenericPath
    A.toNearlySymmetricData hP (holdsForGenericPath_orbitCount A) (H.eventually_ncard_eq_one A)
  refine ⟨J, hJ, hPJ, fun o => ?_⟩
  obtain ⟨hsign, hpairs⟩ := hg o
  -- the signs
  have hex : ∀ (a : B) (r : EmptyRectB n), ∃ s : ℤˣ, (∀ i, r.rect.chain (i, G.O i) = 0) →
      ∀ (φ : DiscClass R (gen (r.src, a)) (gen (r.tgt, a))) f, IsFreeDomain φ f →
        (∀ p, G.O p.1 ≠ p.2 → f (cell p) = r.rect.chain p) → orbitCount o J φ = s := by
    intro a r
    by_cases hr : ∀ i, r.rect.chain (i, G.O i) = 0
    swap
    · exact ⟨1, fun h => absurd h hr⟩
    obtain ⟨φ₀, f₀, hf₀, hcell, hμ, -⟩ := H.exists_class r hr a
    have hu : IsUnit (orbitCount o J φ₀) := by
      obtain ⟨O, hO⟩ := Set.ncard_eq_one.1 (hone r hr a φ₀ f₀ hf₀ hcell)
      refine Int.isUnit_iff.2 ?_
      unfold orbitCount
      rw [hO, finsum_mem_singleton]
      exact hsign _ _ φ₀ hμ O (hO.ge (mem_singleton O))
    refine ⟨hu.unit, fun _ φ f hf hval => ?_⟩
    rw [H.eq_of_apply_cell _ _ a φ φ₀ f f₀ hf hf₀ fun p hp => (hval p hp).trans (hcell p hp).symm]
    exact hu.unit_spec.symm
  choose σ hσ₀ using hex
  have hσ : ∀ (a : B) (r : EmptyRectB n) (x y : Perm (Fin n)), r.src = x → r.tgt = y →
      (∀ i, r.rect.chain (i, G.O i) = 0) → ∀ (φ : DiscClass R (gen (x, a)) (gen (y, a))) f,
        IsFreeDomain φ f → (∀ p, G.O p.1 ≠ p.2 → f (cell p) = r.rect.chain p) →
          orbitCount o J φ = σ a r := by
    rintro a r _ _ rfl rfl hr φ f hf hval
    exact hσ₀ a r hr φ f hf hval
  refine ⟨σ, fun a r₁ r₂ r₁' r₂' h1 h2 h3 h4 h5 h6 h7 => ?_, fun a => H.signedCount_eq hJ (hσ a)⟩
  · -- the square of the rectangles, as a class of index two
    have hsplit : ∀ s t : EmptyRectB n, (∀ i, juxt s t (i, G.O i) = 0) →
        (∀ i, s.rect.chain (i, G.O i) = 0) ∧ ∀ i, t.rect.chain (i, G.O i) = 0 := fun s t h =>
      forall_and.1 fun i => (add_eq_zero_iff_of_nonneg (s.rect.chain_nonneg _)
        (t.rect.chain_nonneg _)).1 (h i)
    have hfree := hsplit r₁ r₂ h6
    have hfree' := hsplit r₁' r₂' (h5 ▸ h6)
    have hne : r₁ ≠ r₁' := fun e => by simp [e] at h7
    have hz : r₂.tgt ≠ r₁.src := fun e =>
      hne (_root_.Grid.eq_of_juxt_eq_of_tgt_eq_src h1 h2 h3 e (by rw [← h4, e, h3]) h5)
    set x := r₁.src
    set z := r₂.tgt
    have hflip : _root_.Grid.flipPair (r₁, r₂) = (r₁', r₂') :=
      ((_root_.Grid.eq_flipPair_of_juxt_eq (q := (r₁, r₂)) (q' := (r₁', r₂')) ⟨h1, hz⟩ h2 h3.symm
        h4.symm h5.symm).resolve_left fun e => hne (congrArg Prod.fst e).symm).symm
    have hmid : r₁'.tgt ≠ r₁.tgt := by
      have h := _root_.Grid.flipPair_snd_src_ne (q := (r₁, r₂)) ⟨h1, hz⟩
      rwa [hflip, ← h2, ← h1] at h
    obtain ⟨φ₁, f₁, hf₁, hφ₁, hi₁⟩ := H.exists_class_of_eq hfree.1 a (x := x) (y := r₁.tgt) rfl rfl
    obtain ⟨ψ₁, g₁, hg₁, hψ₁, hj₁⟩ :=
      H.exists_class_of_eq hfree.2 a (x := r₁.tgt) (y := z) h1.symm rfl
    obtain ⟨φ₂, f₂, hf₂, hφ₂, hi₂⟩ :=
      H.exists_class_of_eq hfree'.1 a (x := x) (y := r₁'.tgt) h3.symm rfl
    obtain ⟨ψ₂, g₂, hg₂, hψ₂, hj₂⟩ :=
      H.exists_class_of_eq hfree'.2 a (x := r₁'.tgt) (y := z) h2.symm h4.symm
    have hgen : ∀ w : R.Generator, (w : SymmetricProductSpace R.Surface R.d) ∈
        torus (range ∘ R.lower) ∩ torus (range ∘ R.upper) := fun w => w.2
    have hadd : ∀ {u v w : R.Generator} {φ : DiscClass R u v} {ψ : DiscClass R v w}
        {f g : R.Surface → ℤ}, IsFreeDomain φ f → IsFreeDomain ψ g →
        IsFreeDomain (juxtapose φ ψ : DiscClass R u w) (f + g) := fun hf hg =>
      ⟨isDomain_juxtapose (hgen _) (hgen _) (hgen _) hf.isDomain hg.isDomain,
        fun q hq => add_nonneg (hf.nonneg q hq) (hg.nonneg q hq),
        fun m => by rw [Pi.add_apply, hf.apply_w, hg.apply_w, add_zero]⟩
    have hd₁ := hadd hf₁ hg₁
    have hd₂ := hadd hf₂ hg₂
    set χ : DiscClass R (gen (x, a)) (gen (z, a)) := juxtapose φ₁ ψ₁ with hχdef
    have hχ : juxtapose φ₂ ψ₂ = χ := H.eq_of_apply_cell _ _ a _ _ _ _ hd₂ hd₁ fun p hp => by
      rw [Pi.add_apply, Pi.add_apply, hφ₁ p hp, hψ₁ p hp, hφ₂ p hp, hψ₂ p hp]
      exact (congrFun h5 p).symm
    have h0 := hpairs (gen (x, a)) (gen (z, a)) χ ((isMaslovIndex_juxtapose R.isCurveFamily_lower
      R.isCurveFamily_upper R.crosses (hgen _) (hgen (gen (r₁.tgt, a))) (hgen _) hi₁ hj₁ 2).2
      (by norm_num)) ((hd₁.isDomain.isWFree_iff fun m => R.w_notMem m).2 hd₁.apply_w)
    rw [finsum_eq_sum_of_support_subset _ (s := {⟨⟨gen (r₁.tgt, a), φ₁, ψ₁⟩, hi₁, hj₁, rfl⟩,
        ⟨⟨gen (r₁'.tgt, a), φ₂, ψ₂⟩, hi₂, hj₂, hχ⟩}) ?_,
      Finset.sum_pair (fun e => hmid (congrArg Prod.fst
        (gen.injective (congrArg (fun t => t.1.1) e))).symm)] at h0
    · dsimp only at h0
      rw [hσ a r₁ _ _ rfl rfl hfree.1 φ₁ f₁ hf₁ hφ₁, hσ a r₂ _ _ h1.symm rfl hfree.2 ψ₁ g₁ hg₁ hψ₁,
        hσ a r₁' _ _ h3.symm rfl hfree'.1 φ₂ f₂ hf₂ hφ₂,
        hσ a r₂' _ _ h2.symm h4.symm hfree'.2 ψ₂ g₂ hg₂ hψ₂] at h0
      exact Units.ext (by push_cast; linarith)
    · rintro ⟨⟨y, φ, ψ⟩, hi, hj, hjux⟩ hsupp
      obtain ⟨hc, hc'⟩ := mul_ne_zero_iff.1 (Function.mem_support.1 hsupp)
      dsimp only at φ ψ hi hj hjux hc hc'
      obtain ⟨f, hf⟩ := exists_isDomain φ
      obtain ⟨g, hg⟩ := exists_isDomain ψ
      have hf0 := nonneg_of_orbitCount_ne_zero (o := o) hJ hc hf
      have hg0 := nonneg_of_orbitCount_ne_zero (o := o) hJ hc' hg
      have hd := isDomain_juxtapose (hgen (gen (x, a))) (hgen y) (hgen (gen (z, a))) hf hg
      have heq : EqOn (f + g) (f₁ + g₁) (offCurves (range ∘ R.lower) (range ∘ R.upper)) :=
        (hjux ▸ hd).eqOn hd₁.isDomain
      have hfw : ∀ m, f (R.w m) = 0 ∧ g (R.w m) = 0 := fun m => by
        have h8 := (heq (R.w_notMem m)).trans (hd₁.apply_w m)
        have h9 := hf0 _ (R.w_notMem m)
        have h10 := hg0 _ (R.w_notMem m)
        rw [Pi.add_apply] at h8
        omega
      have hff : IsFreeDomain φ f := ⟨hf, hf0, fun m => (hfw m).1⟩
      have hgg : IsFreeDomain ψ g := ⟨hg, hg0, fun m => (hfw m).2⟩
      obtain ⟨⟨y, b⟩, rfl⟩ := gen.surjective y
      obtain rfl : a = b := by
        rcases H.eq_or_height_lt _ _ _ _ φ f hff with h | h
        · exact h
        · rcases H.eq_or_height_lt _ _ _ _ ψ g hgg with h' | h'
          · exact h'.symm
          · omega
      obtain ⟨s, hss, hst, hsO, hsD⟩ := H.exists_rect x y a φ f hff hi
      obtain ⟨t, hts, htt, htO, htD⟩ := H.exists_rect y z a ψ g hgg hj
      have hjuxt : juxt s t = juxt r₁ r₂ := by
        funext p
        simp only [juxt, Pi.add_apply]
        by_cases hp : G.O p.1 = p.2
        · obtain ⟨i, l⟩ := p
          obtain rfl : G.O i = l := hp
          rw [hsO, htO, hfree.1, hfree.2]
        · rw [← hsD p hp, ← htD p hp, ← hφ₁ p hp, ← hψ₁ p hp]
          exact heq (H.cell_mem p hp)
      simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff]
      have hcase : (y = r₁.tgt ∧ s = r₁ ∧ t = r₂) ∨ (y = r₁'.tgt ∧ s = r₁' ∧ t = r₂') := by
        rcases _root_.Grid.eq_flipPair_of_juxt_eq (q := (r₁, r₂)) (q' := (s, t)) ⟨h1, hz⟩
          (hst.trans hts.symm) hss htt hjuxt with e | e
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
          exact Or.inl ⟨hst.symm, rfl, rfl⟩
        · rw [hflip] at e
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
          exact Or.inr ⟨hst.symm, rfl, rfl⟩
      rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · left
        obtain rfl : φ = φ₁ := H.eq_of_apply_cell _ _ a _ _ _ _ hff hf₁ fun p hp =>
          (hsD p hp).trans (hφ₁ p hp).symm
        obtain rfl : ψ = ψ₁ := H.eq_of_apply_cell _ _ a _ _ _ _ hgg hg₁ fun p hp =>
          (htD p hp).trans (hψ₁ p hp).symm
        rfl
      · right
        obtain rfl : φ = φ₂ := H.eq_of_apply_cell _ _ a _ _ _ _ hff hf₂ fun p hp =>
          (hsD p hp).trans (hφ₂ p hp).symm
        obtain rfl : ψ = ψ₂ := H.eq_of_apply_cell _ _ a _ _ _ _ hgg hg₂ fun p hp =>
          (htD p hp).trans (hψ₂ p hp).symm
        rfl

end ComparisonTheorems.HatHomology

end
