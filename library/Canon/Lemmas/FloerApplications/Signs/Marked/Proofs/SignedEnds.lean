/-
Lemmas only: signed ends of triangles make the blocked triangle map a chain map.
-/
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.Transfer
import Canon.Lemmas.FloerApplications.Signs.Triangle.BlockedCount
import Canon.Lemmas.FloerApplications.Signs.Triangle.ChainMap
import Canon.Lemmas.FloerApplications.Signs.Triangle.SignedConfigurations
import Canon.Lemmas.FloerAnalysis.GLUA.EndsReduction
import Canon.Lemmas.FloerAnalysis.HS.SmallTranslateIso
import Canon.Lemmas.FloerAnalysis.TRI.Assembly
import Canon.Lemmas.FloerAnalysis.TRI.BrokenConfigurations
import Canon.Lemmas.FloerAnalysis.Triangle.Multiplicity

/-!
# Signed ends and the triangle map of a marked triple

A configuration of a disc of index one broken off at a vertex of a rigid triangle has a sign: the
disc times the triangle at the first vertex, carried past the degree of the first corner at the
middle one, and minus the triangle times the disc at the last.  When over each class of index one
these signs add up to zero, the count of the triangles that meet neither the basepoints nor the
further points commutes with the counts of such discs, as multiplicities of holomorphic discs and
triangles are non-negative (Ozsváth and Szabó, Theorem 8.12, with signs).

## Main results

* `FarFloer.Signs.HasSignedBreakings`: the signed ends.
* `FarFloer.Signs.blockedTriangleMap_comp_blockedDifferential`: the chain map.
-/

open Set Function Finsupp HeegaardFloer Manifold3 FloerAnalysis FloerAnalysis.BP
open FloerAnalysis.Isotopy
open FarFloer.ContactIndependence PointedDiagram
open scoped Manifold ContDiff

noncomputable section

namespace FarFloer.Signs

/-- A restricted double sum over finitely many points is the sum over the points. -/
theorem finsum_ite_mem_eq_finsum {α β ι M : Type*} [AddCommMonoid M] [Finite ι] {P : α → Prop}
    [DecidablePred P] {s : α → Set β} (f : α → β → M) (e : ι → α × β) (he : Injective e)
    (hrange : ∀ a b, P a ∧ b ∈ s a ↔ ∃ t, e t = (a, b)) :
    (∑ᶠ a, if P a then ∑ᶠ b ∈ s a, f a b else 0) = ∑ᶠ t, f (e t).1 (e t).2 := by
  classical
  let g : α × β → M := fun p => if p ∈ range e then f p.1 p.2 else 0
  have hg : (Function.support g).Finite :=
    (finite_range e).subset fun p hp => by
      by_contra h
      exact hp (if_neg h)
  have h₁ : ∑ᶠ t, f (e t).1 (e t).2 = ∑ᶠ p, g p := by
    rw [← finsum_mem_range he (f := fun p => f p.1 p.2)]
    exact finsum_congr fun p => finsum_eq_if
  rw [h₁, finsum_curry g hg]
  refine finsum_congr fun a => ?_
  have hmem : ∀ b, (a, b) ∈ range e ↔ P a ∧ b ∈ s a := fun b => (hrange a b).symm
  split_ifs with hP
  · exact finsum_congr fun b => by simp only [g, hmem, hP, true_and, finsum_eq_if]
  · exact (finsum_eq_zero_of_forall_eq_zero fun b => if_neg fun h => hP ((hmem b).1 h).1).symm

/-- Points over subtypes are equal when their values are. -/
theorem sigma_subtype_ext {α β : Type*} {P : α → Prop} {s : {a // P a} → Set β}
    {p q : Σ a : {a // P a}, ↥(s a)} (h₁ : p.1.1 = q.1.1) (h₂ : p.2.1 = q.2.1) : p = q := by
  obtain ⟨a, b⟩ := p
  obtain ⟨a', b'⟩ := q
  obtain rfl := Subtype.ext h₁
  obtain rfl := Subtype.ext h₂
  rfl

variable {n : ℕ} {N : MultiDiagram n} {i j l : Fin n}
  {𝒥ab 𝒥bc 𝒥ac : Set (EndomorphismPath 𝓘(ℝ, Fin N.d → ℂ) (SymmetricProductSpace N.Surface N.d))}
  {oab : CoherentOrientation 𝒥ab (torus (range ∘ N.curve i)) (torus (range ∘ N.curve j))}
  {obc : CoherentOrientation 𝒥bc (torus (range ∘ N.curve j)) (torus (range ∘ N.curve l))}
  {oac : CoherentOrientation 𝒥ac (torus (range ∘ N.curve i)) (torus (range ∘ N.curve l))}
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin N.d → ℂ) (SymmetricProductSpace N.Surface N.d)}
  {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin N.d → ℂ) (SymmetricProductSpace N.Surface N.d))}
  {G : Set ↥(torus (range ∘ N.curve i) ∩ torus (range ∘ N.curve j))}
  (o : TriangleOrientation oab obc oac Jab Jbc Jac 𝒦 G)
  (K : EndomorphismFamily 𝓘(ℝ, Fin N.d → ℂ) (SymmetricProductSpace N.Surface N.d))

/-- The sign of a broken configuration. -/
def breakingSign {x : N.Generator i j} {y : N.Generator j l} {v : N.Generator i l} :
    N.TriangleBreakings Jab Jbc Jac (fun _ _ _ _ => True) 0 (N.ModuliPoints K) x y v → ℤ :=
  configurationSign (fun _ _ O => oab.diskSign Jab O.1.1 O.2.1)
    (fun _ _ O => obc.diskSign Jbc O.1.1 O.2.1) (fun _ _ O => oac.diskSign Jac O.1.1 O.2.1)
    (fun _ _ _ A => o.triangleSign K A.1.1 A.2.1) (fun x => (-1) ^ (o.degree x).val) x y v

/-- **Signed ends**: over each class of index one that is zero at the basepoints the signs of the
broken configurations add up to zero. -/
def HasSignedBreakings : Prop :=
  ∀ (x : N.Generator i j) (y : N.Generator j l) (v : N.Generator i l) (k : N.TriClass x y v),
    IsWFreeTriangle N.w k →
    IsTriangleIndex (range ∘ N.curve i) (range ∘ N.curve j) (range ∘ N.curve l) k 1 →
    ∑ᶠ t : {t // N.breakingClass Jab Jbc Jac (fun _ _ _ _ => True) 0 (N.ModuliPoints K) t = k},
      breakingSign o K t.1 = 0

variable {o K}

/-- The counted discs that avoid the points `z`. -/
abbrev BlockedDiscPoints (z : Finset N.Surface) {a b : Fin n}
    (J : EndomorphismPath 𝓘(ℝ, Fin N.d → ℂ) (SymmetricProductSpace N.Surface N.d))
    (p q : N.Generator a b) : Type :=
  {O : N.DiscPoints J p q // ∀ u ∈ z, ∀ m,
    IsClassMultiplicity (range ∘ N.curve a) (range ∘ N.curve b) u O.1.1 m ↔ m = 0}

/-- The entries of the blocked differential of a pair as sums over the counted discs. -/
theorem blockedDifferential_pair_apply (z : Finset N.Surface) {a b : Fin n} (hab : a ≠ b)
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin N.d → ℂ) (SymmetricProductSpace N.Surface N.d))}
    (os : CoherentOrientation 𝒥 (torus (range ∘ N.curve a)) (torus (range ∘ N.curve b)))
    (J : EndomorphismPath 𝓘(ℝ, Fin N.d → ℂ) (SymmetricProductSpace N.Surface N.d))
    (p q : N.Generator a b) [Finite (N.DiscPoints J p q)] :
    blockedDifferential (D := N.pair a b hab) z os J (single p 1) q =
      ∑ᶠ O : BlockedDiscPoints z J p q, os.diskSign J O.1.1.1 O.1.2.1 := by
  classical
  have huniq := fun φ : N.DiscClass p q => DiagramClasses.existsUnique_hasClassMaslovIndex
    (N.isCurveFamily_curve a) (N.isCurveFamily_curve b) (N.transverse a b hab) φ
  refine (blockedDifferential_single_apply (D := N.pair a b hab) (z := z) os J p q).trans ?_
  unfold CoherentOrientation.signedCount
  refine finsum_ite_mem_eq_finsum (P := IsBlockedClass (N.pair a b hab) z p q) _
    (fun O : BlockedDiscPoints z J p q => (O.1.1.1, O.1.2.1)) ?_ fun φ O => ⟨?_, ?_⟩
  · intro s t he
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj he
    exact Subtype.ext (sigma_subtype_ext e₁ e₂)
  · rintro ⟨⟨hμ, hw, hzφ⟩, hO⟩
    obtain ⟨μ, hμ', -⟩ := huniq φ
    exact ⟨⟨⟨⟨φ, hw, hμ μ hμ' ▸ hμ'⟩, O, hO⟩, hzφ⟩, rfl⟩
  · rintro ⟨t, he⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact ⟨⟨fun μ hμ' => (huniq _).unique hμ' t.1.1.2.2, t.1.1.2.1, t.2⟩, t.1.2.2⟩

variable (Δ : MultiAnalyticData N) (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)

/-- **The chain map.**  If the signs of the ends add up to zero and `θ` is a cycle of the middle
pair, the blocked triangle map through `θ` commutes with the blocked differentials. -/
theorem blockedTriangleMap_comp_blockedDifferential {z : Finset N.Surface}
    (hz : ∀ p ∈ z, p ∉ circleSet (N.curve i) ∧ p ∉ circleSet (N.curve j) ∧
      p ∉ circleSet (N.curve l))
    (hab : (Δ.pairData i j hij).IsPath Jab) (hbc : (Δ.pairData j l hjl).IsPath Jbc)
    (hac : (Δ.pairData i l hil).IsPath Jac) {T : ℝ}
    (hK : IsTriangleFamily (range ∘ N.curve i) (range ∘ N.curve j) (range ∘ N.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T K)
    [∀ x x', Finite (N.DiscPoints Jab (i := i) (j := j) x x')]
    [∀ y y', Finite (N.DiscPoints Jbc (i := j) (j := l) y y')]
    [∀ v v', Finite (N.DiscPoints Jac (i := i) (j := l) v v')]
    [∀ x y v, Finite (N.TrianglePoints (fun _ _ _ _ => True) 0 (N.ModuliPoints K)
      (i := i) (j := j) (l := l) x y v)]
    (h : HasSignedBreakings o K) {θ : N.Generator j l}
    (hθ : blockedDifferential (D := N.pair j l hjl) z obc Jbc (single θ 1) = 0) :
    (blockedTriangleMap (D := N.pair i l hil) (a := N.curve i) (b := N.curve j) (c := N.curve l)
        z o K θ : (N.Generator i j →₀ ℤ) →ₗ[ℤ] (N.Generator i l →₀ ℤ)) ∘ₗ
        blockedDifferential (D := N.pair i j hij) z oab Jab =
      blockedDifferential (D := N.pair i l hil) z oac Jac ∘ₗ
        blockedTriangleMap (D := N.pair i l hil) (a := N.curve i) (b := N.curve j) (c := N.curve l)
          z o K θ := by
  classical
  have : Finite (N.Generator i j) := (N.pair i j hij).finite_generator
  have : Finite (N.Generator j l) := (N.pair j l hjl).finite_generator
  have : Finite (N.Generator i l) := (N.pair i l hil).finite_generator
  have := Fintype.ofFinite (N.Generator i j)
  have := Fintype.ofFinite (N.Generator j l)
  have := Fintype.ofFinite (N.Generator i l)
  have ha := N.isCurveFamily_curve i
  have hb := N.isCurveFamily_curve j
  have hc := N.isCurveFamily_curve l
  have off : ∀ {p : N.Surface} {m : Fin n}, p ∉ circleSet (N.curve m) →
      ∀ k, p ∉ (range ∘ N.curve m) k := fun h k hk => h (mem_iUnion.2 ⟨k, hk⟩)
  have hzi := fun p (hp : p ∈ z) => off (hz p hp).1
  have hzj := fun p (hp : p ∈ z) => off (hz p hp).2.1
  have hzl := fun p (hp : p ∈ z) => off (hz p hp).2.2
  let S : ∀ x y v, N.TriClass (i := i) (j := j) (l := l) x y v → Prop :=
    fun _ _ _ ψ => ∀ p ∈ z, ∀ m, IsTriangleMultiplicity p ψ m ↔ m = 0
  let TP := fun x y v => {A : N.TrianglePoints (fun _ _ _ _ => True) 0 (N.ModuliPoints K)
    (i := i) (j := j) (l := l) x y v // S x y v A.1.1}
  have htri : ∀ x y v, o.signedCount K x y v (IsBlockedTriangle (N.pair i l hil) z (N.curve i)
      (N.curve j) (N.curve l)) = ∑ᶠ A : TP x y v, o.triangleSign K A.1.1.1 A.1.2.1 := by
    intro x y v
    refine finsum_ite_mem_eq_finsum _ (fun A : TP x y v => (A.1.1.1, A.1.2.1)) ?_
      fun ψ u => ⟨?_, ?_⟩
    · intro s t he
      obtain ⟨e₁, e₂⟩ := Prod.mk.inj he
      exact Subtype.ext (sigma_subtype_ext e₁ e₂)
    · rintro ⟨⟨hμ, hw, hzψ⟩, hu⟩
      exact ⟨⟨⟨⟨ψ, hw, (hμ 0).2 rfl, trivial⟩, u, hu⟩, hzψ⟩, rfl⟩
    · rintro ⟨t, he⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      exact ⟨⟨fun μ => ⟨fun hμ' => (Polygon.existsUnique_isTriangleIndex ha hb hc
        (N.transverse i j hij) (N.transverse j l hjl) (N.transverse i l hil) _).unique hμ'
          t.1.1.2.2.1, fun e => e ▸ t.1.1.2.2.1⟩, t.1.1.2.1, t.2⟩, t.1.2.2⟩
  refine (chainMap_of_signed_entries _ (blockedDifferential (D := N.pair j l hjl) z obc Jbc) _
    (fun x y v => ∑ᶠ A : TP x y v, o.triangleSign K A.1.1.1 A.1.2.1)
    (fun x => (-1) ^ (o.degree x).val) ?_ hθ _ fun x w => ?_).symm
  swap
  · rw [blockedTriangleMap_single_apply, htri]
    simp [single_apply]
  intro x y w
  -- the configurations of blocked discs and triangles, among all
  let incl : ((Σ x', BlockedDiscPoints z Jab x x' × TP x' y w) ⊕
      (Σ y', BlockedDiscPoints z Jbc y y' × TP x y' w)) ⊕
      (Σ w', TP x y w' × BlockedDiscPoints z Jac w' w) →
      N.TriangleBreakings Jab Jbc Jac (fun _ _ _ _ => True) 0 (N.ModuliPoints K) x y w :=
    Sum.map (Sum.map (fun t => ⟨t.1, t.2.1.1, t.2.2.1⟩) fun t => ⟨t.1, t.2.1.1, t.2.2.1⟩)
      fun t => ⟨t.1, t.2.1.1, t.2.2.1⟩
  refine signedEntries_of_configurations (dA := blockedDifferential (D := N.pair i j hij) z oab Jab)
    (dC := blockedDifferential (D := N.pair i l hil) z oac Jac)
    (DA := fun x x' => BlockedDiscPoints z Jab x x')
    (DB := fun y y' => BlockedDiscPoints z Jbc y y')
    (DC := fun v v' => BlockedDiscPoints z Jac v v') (N := TP)
    (s := fun _ _ _ A => o.triangleSign K A.1.1.1 A.1.2.1) (fun x => (-1) ^ (o.degree x).val)
    (fun _ _ => blockedDifferential_pair_apply z hij oab Jab _ _)
    (fun _ _ => blockedDifferential_pair_apply z hjl obc Jbc _ _)
    (fun _ _ => blockedDifferential_pair_apply z hil oac Jac _ _) (fun _ _ _ => rfl)
    (fun t => N.breakingClass Jab Jbc Jac (fun _ _ _ _ => True) 0 (N.ModuliPoints K) (incl t))
    fun k => ?_
  rcases isEmpty_or_nonempty {t // N.breakingClass Jab Jbc Jac (fun _ _ _ _ => True) 0
      (N.ModuliPoints K) (incl t) = k} with _ | ⟨⟨t₀, ht₀⟩⟩
  · exact finsum_of_isEmpty _
  -- the class meets neither kind of points
  obtain ⟨hkw, hk, -⟩ := ht₀ ▸ N.selected_breakingClass hij hjl hil N.isSpliceInvariant_true
    (incl t₀)
  have hk0 : ∀ p ∈ z, IsTriangleMultiplicity p k 0 := fun p hp => by
    rcases t₀ with ((⟨x', O, A⟩ | ⟨y', O, A⟩) | ⟨w', A, O⟩) <;> subst ht₀
    · simpa [incl, MultiDiagram.breakingClass] using isTriangleMultiplicity_spliceFirst (hzi p hp)
        (hzj p hp) (hzl p hp) ((O.2 p hp 0).2 rfl) ((A.2 p hp 0).2 rfl)
    · simpa [incl, MultiDiagram.breakingClass] using isTriangleMultiplicity_spliceSecond (hzi p hp)
        (hzj p hp) (hzl p hp) ((O.2 p hp 0).2 rfl) ((A.2 p hp 0).2 rfl)
    · simpa [incl, MultiDiagram.breakingClass] using isTriangleMultiplicity_spliceThird (hzi p hp)
        (hzj p hp) (hzl p hp) ((A.2 p hp 0).2 rfl) ((O.2 p hp 0).2 rfl)
  -- discs and triangles are non-negative, so both parts meet neither kind
  have hdisc : ∀ {a b : Fin n} (hne : a ≠ b)
      {J : EndomorphismPath 𝓘(ℝ, Fin N.d → ℂ) (SymmetricProductSpace N.Surface N.d)},
      (Δ.pairData a b hne).IsPath J → ∀ {p q : N.Generator a b} (O : N.DiscPoints J p q) (s),
        (∀ k, s ∉ (range ∘ N.curve a) k) → (∀ k, s ∉ (range ∘ N.curve b) k) →
        ∃ m, 0 ≤ m ∧ ∀ m', IsClassMultiplicity (range ∘ N.curve a) (range ∘ N.curve b) s O.1.1 m' ↔
          m' = m := fun {a b} hne {J} hJ {p q} O s h₁ h₂ => by
    obtain ⟨f, hf⟩ := exists_isDomain O.1.1
    have hs : s ∈ offCurves (range ∘ N.curve a) (range ∘ N.curve b) := by
      simp only [offCurves, curveUnion, mem_compl_iff, mem_union, mem_iUnion, not_or, not_exists]
      exact ⟨h₁, h₂⟩
    exact ⟨f s, GLUA.isClassMultiplicity_nonneg (Δ.pairData a b hne).toNearlySymmetricData hJ
      (N.discRep_spec O).1 hs ((hf s hs _).2 rfl), hf s hs⟩
  have htr : ∀ {x' : N.Generator i j} {y' : N.Generator j l} {w' : N.Generator i l}
      (A : N.TrianglePoints (fun _ _ _ _ => True) 0 (N.ModuliPoints K) x' y' w'), ∀ p ∈ z,
      ∃ m, 0 ≤ m ∧ ∀ m', IsTriangleMultiplicity p A.1.1 m' ↔ m' = m := fun A p hp => by
    obtain ⟨f, -, hnn, hmult⟩ := HS.exists_nonneg_domain_of_mem_triangleModuli Δ hK A.2.2
    exact ⟨f p, hnn p ⟨⟨mem_univ _, fun h => h.elim (hz p hp).1 (hz p hp).2.1⟩, (hz p hp).2.2⟩,
      hmult p (hz p hp).1 (hz p hp).2.1 (hz p hp).2.2⟩
  have huniq : ∀ p ∈ z, ∀ m, IsTriangleMultiplicity p k m → m = 0 := fun p hp m hm =>
    isTriangleMultiplicity_unique (fun c => ⟨hzi p hp c, hzj p hp c, hzl p hp c⟩) hm (hk0 p hp)
  refine Eq.trans ?_ (h x y w k hkw hk)
  refine finsum_eq_of_bijective (fun t => ⟨incl t.1, t.2⟩) ⟨fun t t' he => ?_, fun t => ?_⟩
    fun t => ?_
  · refine Subtype.ext ((Sum.map_injective.2 ⟨Sum.map_injective.2 ⟨?_, ?_⟩, ?_⟩)
      (congrArg Subtype.val he)) <;>
    · rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ e
      obtain ⟨rfl, e⟩ := Sigma.mk.inj e
      obtain ⟨e₁, e₂⟩ := Prod.mk.inj (eq_of_heq e)
      obtain rfl : b = b' := Subtype.ext e₁
      obtain rfl : c = c' := Subtype.ext e₂
      rfl
  · obtain ⟨((⟨x', O, A⟩ | ⟨y', O, A⟩) | ⟨w', A, O⟩), ht⟩ := t <;> subst ht
    · have key : ∀ p ∈ z, (∀ m, IsClassMultiplicity (range ∘ N.curve i) (range ∘ N.curve j) p
          O.1.1 m ↔ m = 0) ∧ ∀ m, IsTriangleMultiplicity p A.1.1 m ↔ m = 0 := fun p hp => by
        obtain ⟨r, hr, hr'⟩ := hdisc hij hab O p (hzi p hp) (hzj p hp)
        obtain ⟨q, hq, hq'⟩ := htr A p hp
        have := huniq p hp _ (isTriangleMultiplicity_spliceFirst (hzi p hp) (hzj p hp)
          (hzl p hp) ((hr' r).2 rfl) ((hq' q).2 rfl))
        obtain rfl : r = 0 := by omega
        obtain rfl : q = 0 := by omega
        exact ⟨hr', hq'⟩
      exact ⟨⟨.inl (.inl ⟨x', ⟨O, fun p hp => (key p hp).1⟩, ⟨A, fun p hp => (key p hp).2⟩⟩),
        rfl⟩, rfl⟩
    · have key : ∀ p ∈ z, (∀ m, IsClassMultiplicity (range ∘ N.curve j) (range ∘ N.curve l) p
          O.1.1 m ↔ m = 0) ∧ ∀ m, IsTriangleMultiplicity p A.1.1 m ↔ m = 0 := fun p hp => by
        obtain ⟨r, hr, hr'⟩ := hdisc hjl hbc O p (hzj p hp) (hzl p hp)
        obtain ⟨q, hq, hq'⟩ := htr A p hp
        have := huniq p hp _ (isTriangleMultiplicity_spliceSecond (hzi p hp) (hzj p hp)
          (hzl p hp) ((hr' r).2 rfl) ((hq' q).2 rfl))
        obtain rfl : r = 0 := by omega
        obtain rfl : q = 0 := by omega
        exact ⟨hr', hq'⟩
      exact ⟨⟨.inl (.inr ⟨y', ⟨O, fun p hp => (key p hp).1⟩, ⟨A, fun p hp => (key p hp).2⟩⟩),
        rfl⟩, rfl⟩
    · have key : ∀ p ∈ z, (∀ m, IsClassMultiplicity (range ∘ N.curve i) (range ∘ N.curve l) p
          O.1.1 m ↔ m = 0) ∧ ∀ m, IsTriangleMultiplicity p A.1.1 m ↔ m = 0 := fun p hp => by
        obtain ⟨r, hr, hr'⟩ := hdisc hil hac O p (hzi p hp) (hzl p hp)
        obtain ⟨q, hq, hq'⟩ := htr A p hp
        have := huniq p hp _ (isTriangleMultiplicity_spliceThird (hzi p hp) (hzj p hp)
          (hzl p hp) ((hq' q).2 rfl) ((hr' r).2 rfl))
        obtain rfl : r = 0 := by omega
        obtain rfl : q = 0 := by omega
        exact ⟨hr', hq'⟩
      exact ⟨⟨.inr ⟨w', ⟨A, fun p hp => (key p hp).2⟩, ⟨O, fun p hp => (key p hp).1⟩⟩,
        rfl⟩, rfl⟩
  · obtain ⟨((_ | _) | _), _⟩ := t <;> rfl

end FarFloer.Signs

end
