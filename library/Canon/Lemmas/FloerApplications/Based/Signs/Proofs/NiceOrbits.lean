/-
Lemmas only: the orbits of discs of a based realisation of the nice model.
-/
import Canon.Lemmas.FloerApplications.Based.HS.NiceRealisation
import Canon.Lemmas.FloerApplications.Based.Signs.Finger.Proofs.Pair
import Canon.Lemmas.FloerApplications.Based.Signs.Proofs.NiceCounts
import Canon.Lemmas.FloerApplications.Based.TR.DiagramFacts
import Canon.Lemmas.FloerApplications.Signs.Nice.Cycle
import Canon.Lemmas.FloerApplications.Signs.Nice.Decompositions
import Canon.Lemmas.FloerAnalysis.CLS.ClassFromJumps

/-!
# The orbits of discs of a realisation of the nice model

Let a path count the discs of a realisation of the nice model as near the complex structure: one
orbit for every empty bigon and square, none otherwise.  Then every domain of index one of the
model has one class with one orbit, and these are all, so the signed hat count has the entries of
the model with the signs of the orbits.  A domain of index two breaks in at most two ways, so when
the signed broken pairs over every class cancel the two ways are in one class, with opposite signs.

## Main definitions and results

* `FarFloer.Based.NiceOrbits`: classes and orbits of the domains of the model.
* `FarFloer.Based.nonempty_niceOrbits`: they exist at a path with the counts.
* `FarFloer.Based.NiceOrbits.hatSigned_apply`: the entries of the signed hat count.
* `FarFloer.Based.NiceOrbits.mul_eq_neg`: two ways of breaking one domain have opposite signs.
-/

open Set Function HeegaardFloer FloerAnalysis FloerAnalysis.NiceModel
open FarFloer.Signs (eq_or_eq_of_decompositions niceEntry HatOrbit Avoids)
open scoped Manifold ContDiff

noncomputable section

namespace FarFloer.Based

variable {N : BasedDiagram} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- If the values over each value of a map add up to zero, two values over one value that are all
there is over it cancel, one of them being a unit. -/
theorem add_eq_zero_of_fibres {T C : Type*} {κ : T → C} {f : T → ℤ}
    (h : ∀ χ, ∑ᶠ t : {t // κ t = χ}, f t.1 = 0) {a b : T} (hab : a ≠ b) (hu : IsUnit (f a))
    (hall : ∀ t, κ t = κ a → t = a ∨ t = b) : f a + f b = 0 := by
  classical
  by_cases hb : κ b = κ a
  · rw [← h (κ a), finsum_eq_sum_of_support_subset _
      (s := {⟨a, rfl⟩, ⟨b, hb⟩}) fun t _ => ?_,
      Finset.sum_pair fun e => hab (congrArg Subtype.val e)]
    rcases hall t.1 t.2 with e | e
    · exact Finset.mem_insert.2 (.inl (Subtype.ext e))
    · exact Finset.mem_insert.2 (.inr (Finset.mem_singleton.2 (Subtype.ext e)))
  · have h' := h (κ a)
    rw [finsum_eq_single _ ⟨a, rfl⟩ fun t ht => ?_] at h'
    · exact absurd (h' ▸ hu) not_isUnit_zero
    · rcases hall t.1 t.2 with e | e
      exacts [absurd (Subtype.ext e) ht, absurd (e ▸ t.2) hb]

/-- Classes and orbits of hat discs at `J`, one for each domain of index one of the model. -/
structure NiceOrbits (R : NiceRealisation N ι)
    (J : EndomorphismPath 𝓘(ℝ, Fin N.d → ℂ) (SymmetricProductSpace N.Surface N.d)) where
  /-- The class of a domain. -/
  cls : ∀ x y c, IsIndexOne x y c →
    WhitneyClass (torus (range ∘ N.lower)) (torus (range ∘ N.upper))
      ((R.generator x : N.Generator) : SymmetricProductSpace N.Surface N.d) (R.generator y)
  /-- The orbit of a domain. -/
  orbit : ∀ x y c, IsIndexOne (ι := ι) x y c →
    Set C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace N.Surface N.d)
  /-- The class has the domain. -/
  isDomain : ∀ x y c h, IsDomain (range ∘ N.lower) (range ∘ N.upper) (cls x y c h)
    (R.table.spread (ofCoeff c))
  /-- The class is counted. -/
  isHatClass : ∀ x y c h, IsHatClass N (R.generator x) (R.generator y) (cls x y c h)
  /-- The class has the orbit alone. -/
  moduli_eq : ∀ x y c h, unparametrizedModuli 𝓘(ℝ, Fin N.d → ℂ) J (torus (range ∘ N.lower))
    (torus (range ∘ N.upper)) _ _ (cls x y c h) = {orbit x y c h}
  /-- No other class that is counted has discs. -/
  exists_cls_eq : ∀ x y ψ, IsHatClass N (R.generator x) (R.generator y) ψ →
    (unparametrizedModuli 𝓘(ℝ, Fin N.d → ℂ) J (torus (range ∘ N.lower))
      (torus (range ∘ N.upper)) ((R.generator x : N.Generator) :
        SymmetricProductSpace N.Surface N.d) (R.generator y) ψ).Nonempty →
    ∃ c h, cls x y c h = ψ

variable {R : NiceRealisation N ι}
  {J : EndomorphismPath 𝓘(ℝ, Fin N.d → ℂ) (SymmetricProductSpace N.Surface N.d)}

omit [Fintype ι] [DecidableEq ι] in
/-- Two domains of one class agree on the regions. -/
theorem eq_of_mem_region {x y : N.Generator} {φ : WhitneyClass (torus (range ∘ N.lower))
    (torus (range ∘ N.upper)) (x : SymmetricProductSpace N.Surface N.d) y} {f f' : N.Surface → ℤ}
    (hf : IsDomain (range ∘ N.lower) (range ∘ N.upper) φ f)
    (hf' : IsDomain (range ∘ N.lower) (range ∘ N.upper) φ f') {n : RegionName ι} {p : N.Surface}
    (hp : p ∈ R.table.region n) : f p = f' p :=
  have hpo := RegionTable.mem_offCurves (R.table.region_mem n) hp
  (hf' p hpo _).1 ((hf p hpo _).2 rfl)

/-- A domain of index one of the model is an empty bigon or square, and a class that has it is
counted. -/
theorem isPolygonDomain_spread (R : NiceRealisation N ι) {x y : Gen × (ι → Bool)}
    {c : Coeff × (ι → ℤ × ℤ)} (hc : IsIndexOne x y c) :
    (∃ φ : WhitneyClass (torus (range ∘ N.lower)) (torus (range ∘ N.upper))
      ((R.generator x : N.Generator) : SymmetricProductSpace N.Surface N.d) (R.generator y),
      IsDomain (range ∘ N.lower) (range ∘ N.upper) φ (R.table.spread (ofCoeff c))) ∧
    (∀ ψ, IsDomain (range ∘ N.lower) (range ∘ N.upper) ψ (R.table.spread (ofCoeff c)) →
      IsHatClass N (R.generator x) (R.generator y) ψ) ∧
    (IsPolygonDomain (range ∘ N.lower) (range ∘ N.upper) 1 (R.generator x).1 (R.generator y).1
        (R.table.spread (ofCoeff c)) ∨
      IsPolygonDomain (range ∘ N.lower) (range ∘ N.upper) 2 (R.generator x).1 (R.generator y).1
        (R.table.spread (ofCoeff c))) := by
  obtain ⟨hd, hn, ht, hi⟩ := hc
  have hcor := (R.hasCorners_spread_iff (ofCoeff c) x y).2
    ⟨by rw [coeff_ofCoeff]; exact hd, by rw [coeff_ofCoeff]; exact fun l => (ht l).1⟩
  have : ConnectedSpace N.Surface := N.isOfType.connectedSpace
  obtain ⟨φ, hφ⟩ := FloerAnalysis.exists_isDomain_of_hasCorners N.isCurveFamily_lower
    N.isCurveFamily_upper N.crosses R.two_le_d (x := (R.generator x).1) (y := (R.generator y).1)
    (fun p hp q hq => R.table.spread_constant _ p hp q hq) hcor (R.generator x).2
    (R.generator y).2
  have hclass : ∀ ψ, IsDomain (range ∘ N.lower) (range ∘ N.upper) ψ
      (R.table.spread (ofCoeff c)) → IsHatClass N (R.generator x) (R.generator y) ψ := by
    intro ψ hψ
    obtain ⟨μ, hμ, huniq⟩ := TR.existsUnique_isMaslovIndex ψ
    have h4 := R.four_mul_index hψ hμ
    rw [coeff_ofCoeff, hi] at h4
    obtain rfl : μ = 1 := by omega
    refine ⟨fun ν => ⟨huniq ν, fun e => e ▸ hμ⟩, fun m n => ?_⟩
    exact (hψ _ (N.w_notMem m) n).trans (by rw [R.spread_w, eq_comm])
  refine ⟨⟨φ, hφ⟩, hclass, Cells.isEmptyPolygon_of_index_one R.isNiceDiagram hφ (R.spread_w _)
    (fun p _ => ?_) (N.maslovIndex_eq_measures _ _ (((hclass φ hφ).1 1).2 rfl) hφ) rfl⟩
  have hnn := (Realisation.nonneg_iff (ofCoeff c)).2 ⟨by rw [coeff_ofCoeff]; exact hn,
    by rw [coeff_ofCoeff]; exact fun l => (ht l).2⟩
  rw [RegionTable.spread]
  split_ifs
  exacts [hnn _, le_rfl]

/-- **The orbits of the model** at a path that counts the discs as near the complex structure. -/
theorem nonempty_niceOrbits (R : NiceRealisation N ι) (hcounts : HasPolygonCounts N J) :
    Nonempty (NiceOrbits R J) := by
  have hone : ∀ x y c, IsIndexOne x y c → ∃ (φ : WhitneyClass (torus (range ∘ N.lower))
      (torus (range ∘ N.upper))
        ((R.generator x : N.Generator) : SymmetricProductSpace N.Surface N.d)
      (R.generator y)) (O : Set C(Metric.closedBall (0 : ℂ) 1,
        SymmetricProductSpace N.Surface N.d)),
      IsDomain (range ∘ N.lower) (range ∘ N.upper) φ (R.table.spread (ofCoeff c)) ∧
      ∀ ψ, IsDomain (range ∘ N.lower) (range ∘ N.upper) ψ (R.table.spread (ofCoeff c)) →
        ∀ O', O' ∈ unparametrizedModuli 𝓘(ℝ, Fin N.d → ℂ) J (torus (range ∘ N.lower))
            (torus (range ∘ N.upper)) _ _ ψ ↔ ψ = φ ∧ O' = O := by
    intro x y c hc
    obtain ⟨⟨φ₀, hφ₀⟩, hclass, hpoly⟩ := isPolygonDomain_spread R hc
    obtain ⟨O, hO⟩ := ncard_eq_one.1 ((hcounts _ _ φ₀
      ((hφ₀.isWFree_iff N.w_notMem).2 (R.spread_w _)) (((hclass φ₀ hφ₀).1 1).2 rfl)).1 _ hφ₀ hpoly)
    obtain ⟨φ, hφ, hOφ⟩ : ∃ φ, IsDomain (range ∘ N.lower) (range ∘ N.upper) φ
        (R.table.spread (ofCoeff c)) ∧ O ∈ unparametrizedModuli 𝓘(ℝ, Fin N.d → ℂ) J
          (torus (range ∘ N.lower)) (torus (range ∘ N.upper)) _ _ φ := by
      simpa only [mem_iUnion₂, exists_prop] using hO.ge (mem_singleton O)
    refine ⟨φ, O, hφ, fun ψ hψ O' => ⟨fun h => ?_, ?_⟩⟩
    · obtain rfl : O' = O := hO.le (mem_iUnion₂.2 ⟨ψ, hψ, h⟩)
      exact ⟨eq_of_mem_unparametrizedModuli h hOφ, rfl⟩
    · rintro ⟨rfl, rfl⟩
      exact hOφ
  choose cls O hdom hmem using hone
  -- every counted orbit is one of these
  have honly : ∀ x y ψ, IsHatClass N (R.generator x) (R.generator y) ψ →
      (unparametrizedModuli 𝓘(ℝ, Fin N.d → ℂ) J (torus (range ∘ N.lower))
        (torus (range ∘ N.upper)) ((R.generator x : N.Generator) :
          SymmetricProductSpace N.Surface N.d) (R.generator y) ψ).Nonempty →
      ∃ c h, cls x y c h = ψ := by
    intro x y ψ hψ hne
    have hwf : IsWFree (range ∘ N.lower) (range ∘ N.upper) N.w ψ := fun m n => hψ.2 m n
    have hν1 : IsMaslovIndex (range ∘ N.lower) (range ∘ N.upper) ψ 1 := (hψ.1 1).2 rfl
    obtain ⟨f, hf, hpoly⟩ : ∃ f, IsDomain (range ∘ N.lower) (range ∘ N.upper) ψ f ∧
        (IsPolygonDomain (range ∘ N.lower) (range ∘ N.upper) 1 (R.generator x).1 (R.generator y).1
            f ∨
          IsPolygonDomain (range ∘ N.lower) (range ∘ N.upper) 2 (R.generator x).1
            (R.generator y).1 f) := by
      by_contra hno
      exact hne.ne_empty ((hcounts _ _ ψ hwf hν1).2 hno)
    let v := fun n => regionValue f (R.table.region n)
    have heq := R.table.eqOn_spread (fun z hz w hw => hf.eq_of_mem_connectedComponentIn
      (fun k => (N.isClosed_circles k).1) (fun k => (N.isClosed_circles k).2) hz hw)
      (forall_mem_range.2 ((hf.isWFree_iff N.w_notMem).1 hwf))
    have hfv : IsDomain (range ∘ N.lower) (range ∘ N.upper) ψ (R.table.spread v) :=
      fun p hp n => by rw [← heq hp]; exact hf p hp n
    obtain ⟨hd, ht⟩ := (R.hasCorners_spread_iff v x y).1
      (hfv.hasCorners N.isCurveFamily_lower N.isCurveFamily_upper N.crosses)
    obtain ⟨hn, hn'⟩ := (Realisation.nonneg_iff v).1 fun n => by
      obtain ⟨p, hp⟩ := R.table.region_nonempty n
      have hpo := RegionTable.mem_offCurves (R.table.region_mem n) hp
      rw [← R.table.spread_apply v hp, ← heq hpo]
      rcases hpoly with h | h <;> rcases h.2.1 p hpo with h' | h' <;> simp [h']
    have h4 := R.four_mul_index hfv hν1
    have hc : IsIndexOne x y (coeff v) := ⟨hd, hn, fun l => ⟨ht l, hn' l⟩, by omega⟩
    obtain ⟨O', hO'⟩ := hne
    exact ⟨coeff v, hc, (((hmem x y _ hc ψ (by rw [ofCoeff_coeff]; exact hfv)) O').1 hO').1.symm⟩
  exact ⟨⟨cls, O, hdom, fun x y c h => (isPolygonDomain_spread R h).2.1 _ (hdom x y c h),
    fun x y c h => Set.ext fun O' => (hmem x y c h _ (hdom x y c h) O').trans (and_iff_right rfl),
    honly⟩⟩

namespace NiceOrbits

variable (Ω : NiceOrbits R J) {A : AnalyticData N}

omit [DecidableEq ι] in
/-- The classes are distinct. -/
theorem cls_injective {x y : Gen × (ι → Bool)} {c c' : Coeff × (ι → ℤ × ℤ)} {h h'}
    (e : Ω.cls x y c h = Ω.cls x y c' h') : c = c' := by
  rw [← coeff_ofCoeff c, ← coeff_ofCoeff c']
  refine congrArg coeff (funext fun n => ?_)
  obtain ⟨p, hp⟩ := R.table.region_nonempty n
  rw [← R.table.spread_apply (ofCoeff c) hp, ← R.table.spread_apply (ofCoeff c') hp]
  exact eq_of_mem_region (Ω.isDomain x y c h) (e ▸ Ω.isDomain x y c' h') hp

omit [DecidableEq ι] in
/-- **The entries of the signed hat count** are those of the model with the signs of the orbits. -/
theorem hatSigned_apply (o : Systems A)
    {σ : Gen × (ι → Bool) → Gen × (ι → Bool) → Coeff × (ι → ℤ × ℤ) → ℤˣ}
    (hσ : ∀ x y c h, o.diskSign J (Ω.cls x y c h) (Ω.orbit x y c h) = σ x y c)
    (x y : Gen × (ι → Bool)) :
    hatSigned o J (Finsupp.single ⟨R.generator x, mem_univ _⟩ 1) ⟨R.generator y, mem_univ _⟩ =
      niceEntry σ x y := by
  classical
  rw [hatSigned_single_apply, CoherentOrientation.signedCount, ← finsum_mem_univ,
    finsum_mem_inter_support_eq' _ _
      (t := range fun c : {c // IsIndexOne x y c} => Ω.cls x y c.1 c.2) ?_,
    finsum_mem_range fun c c' h => Subtype.ext (Ω.cls_injective h), niceEntry,
    ← finsum_set_coe_eq_finsum_mem]
  · refine finsum_congr fun c => ?_
    rw [if_pos (Ω.isHatClass x y c.1 c.2), Ω.moduli_eq, finsum_mem_singleton]
    exact hσ x y c.1 c.2
  · refine fun ψ hψ => ⟨fun _ => ?_, fun _ => trivial⟩
    simp only [Function.mem_support, ne_eq] at hψ
    obtain ⟨hP, hne⟩ := ite_ne_right_iff.1 hψ
    rcases (unparametrizedModuli 𝓘(ℝ, Fin N.d → ℂ) J (torus (range ∘ N.lower))
      (torus (range ∘ N.upper)) _ _ ψ).eq_empty_or_nonempty with h | h
    · simp [h] at hne
    obtain ⟨c, hc, e⟩ := Ω.exists_cls_eq x y ψ hP h
    exact ⟨⟨c, hc⟩, e⟩

/-- **Two ways of breaking one domain have opposite signs**, when the signed broken pairs over
every class cancel. -/
theorem mul_eq_neg (o : Systems A)
    {σ : Gen × (ι → Bool) → Gen × (ι → Bool) → Coeff × (ι → ℤ × ℤ) → ℤˣ}
    (hσ : ∀ x y c h, o.diskSign J (Ω.cls x y c h) (Ω.orbit x y c h) = σ x y c)
    (hpairs : HasHatPairSums o J) (x m m' z : Gen × (ι → Bool)) (c c' e e' : Coeff × (ι → ℤ × ℤ))
    (hc : IsIndexOne x m c) (hc' : IsIndexOne m z c') (he : IsIndexOne x m' e)
    (he' : IsIndexOne m' z e') (hsum : ofCoeff c + ofCoeff c' = ofCoeff e + ofCoeff e')
    (hne : (m, c) ≠ (m', e)) : σ x m c * σ m z c' = -(σ x m' e * σ m' z e') := by
  have havoid : ∀ {a b : N.Generator} {φ : WhitneyClass (torus (range ∘ N.lower))
      (torus (range ∘ N.upper)) a.1 b.1}, IsHatClass N a b φ → Avoids 1 φ :=
    fun h => ⟨h.2, (h.1 1).2 rfl⟩
  have hclass : ∀ {a b : N.Generator} {φ : WhitneyClass (torus (range ∘ N.lower))
      (torus (range ∘ N.upper)) a.1 b.1}, Avoids 1 φ → IsHatClass N a b φ := fun {a b φ} h => by
    obtain ⟨ν, -, huniq⟩ := TR.existsUnique_isMaslovIndex φ
    exact ⟨fun μ => ⟨fun hμ => (huniq μ hμ).trans (huniq 1 h.2).symm, fun hμ => hμ ▸ h.2⟩, h.1⟩
  let mk : ∀ m c c' (hc : IsIndexOne x m c) (hc' : IsIndexOne m z c'),
      Σ y : N.Generator, HatOrbit J (R.generator x) y × HatOrbit J y (R.generator z) :=
    fun m c c' hc hc' => ⟨R.generator m,
      ⟨⟨Ω.cls x m c hc, havoid (Ω.isHatClass x m c hc)⟩,
        ⟨Ω.orbit x m c hc, by rw [Ω.moduli_eq]; exact mem_singleton _⟩⟩,
      ⟨⟨Ω.cls m z c' hc', havoid (Ω.isHatClass m z c' hc')⟩,
        ⟨Ω.orbit m z c' hc', by rw [Ω.moduli_eq]; exact mem_singleton _⟩⟩⟩
  let χ : WhitneyClass (torus (range ∘ N.lower)) (torus (range ∘ N.upper))
      ((R.generator x : N.Generator) : SymmetricProductSpace N.Surface N.d) (R.generator z) :=
    juxtapose (Ω.cls x m c hc) (Ω.cls m z c' hc')
  have hall : ∀ t, juxtapose t.2.1.1.1 t.2.2.1.1 = χ →
      t = mk m c c' hc hc' ∨ t = mk m' e e' he he' := by
    rintro ⟨y, ⟨⟨φ, hφ⟩, O₁, hO₁⟩, ⟨⟨ψ, hψ⟩, O₂, hO₂⟩⟩ ht
    obtain ⟨q, rfl⟩ := R.bijective_generator.surjective y
    obtain ⟨a, ha, rfl⟩ := Ω.exists_cls_eq x q φ (hclass hφ) ⟨O₁, hO₁⟩
    obtain ⟨b, hb, rfl⟩ := Ω.exists_cls_eq q z ψ (hclass hψ) ⟨O₂, hO₂⟩
    obtain rfl : O₁ = Ω.orbit x q a ha := by rwa [Ω.moduli_eq] at hO₁
    obtain rfl : O₂ = Ω.orbit q z b hb := by rwa [Ω.moduli_eq] at hO₂
    have hdj := fun {q a b} (ha : IsIndexOne x q a) (hb : IsIndexOne q z b) =>
      isDomain_juxtapose (R.generator x).2 (R.generator q).2 (R.generator z).2
        (Ω.isDomain x q a ha) (Ω.isDomain q z b hb)
    have hab : ofCoeff c + ofCoeff c' = ofCoeff a + ofCoeff b := funext fun n => by
      obtain ⟨p, hp⟩ := R.table.region_nonempty n
      have := eq_of_mem_region (hdj hc hc') (show IsDomain _ _ χ _ from ht ▸ hdj ha hb) hp
      simpa [R.table.spread_apply _ hp] using this
    rcases eq_or_eq_of_decompositions hc hc' he he' ha hb hsum hab with h | h | h
    · exact absurd h hne
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      obtain rfl : b = c' := by
        rw [← coeff_ofCoeff b, ← coeff_ofCoeff c', add_left_cancel hab]
      exact .inl rfl
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      obtain rfl : b = e' := by
        rw [← coeff_ofCoeff b, ← coeff_ofCoeff e', add_left_cancel (hsum.symm.trans hab)]
      exact .inr rfl
  have hne' : mk m c c' hc hc' ≠ mk m' e e' he he' := fun h => by
    obtain rfl : m = m' := R.bijective_generator.injective (congrArg Sigma.fst h)
    exact hne (Prod.ext rfl (Ω.cls_injective
      (congrArg (fun t => t.1.1.1) (eq_of_heq (Sigma.mk.inj h).2))))
  have hunit : ∀ x y c h, IsUnit (o.diskSign J (Ω.cls x y c h) (Ω.orbit x y c h)) :=
    fun x y c h => (hσ x y c h).symm ▸ Units.isUnit _
  have h := add_eq_zero_of_fibres (κ := fun t => juxtapose t.2.1.1.1 t.2.2.1.1)
    (f := fun t => o.diskSign J t.2.1.1.1 t.2.1.2.1 * o.diskSign J t.2.2.1.1 t.2.2.2.1)
    (hpairs (R.generator x) (R.generator z)) (a := mk m c c' hc hc')
    (b := mk m' e e' he he') hne' ((hunit x m c hc).mul (hunit m z c' hc')) hall
  change o.diskSign J (Ω.cls x m c hc) (Ω.orbit x m c hc) *
    o.diskSign J (Ω.cls m z c' hc') (Ω.orbit m z c' hc') +
    o.diskSign J (Ω.cls x m' e he) (Ω.orbit x m' e he) *
      o.diskSign J (Ω.cls m' z e' he') (Ω.orbit m' z e' he') = 0 at h
  rw [hσ, hσ, hσ, hσ] at h
  exact Units.ext (by push_cast; linarith)

end NiceOrbits

end FarFloer.Based
