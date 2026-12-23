/-
Functions on the domains of bare maps that converge at all points.
-/
import Canon.Lemmas.BareCurves.NearValues
import Canon.Lemmas.BareCurves.Sheets.MapKernel
import Canon.Lemmas.BareCurves.Sheets.Unordered

/-!
# Maps with the same domain

Nearly holomorphic maps near `u` may have the domain of `u`, with another complex structure.  Then
means with a kernel converge at all points, also where the embeddings of the domain are not given.

## Main definitions

* `BareCurves.IsMatching l P a e`: the homeomorphisms `e k` identify the domains of maps that tend
  to `u` with the domain of `u`.
* `BareCurves.IsFullyStable σ J F`: functions of two points that converge at all points then.

## Main results

* `BareCurves.IsStable.isFullyStable_integral`: integrals have this property.
* `BareCurves.eventually_exists_of_isMatching`: near maps with the same domain.
-/

open AlgebraicTopology Filter Manifold MeasureTheory Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {X : Type} [TopologicalSpace X] {L : Set X} {u : BareMap L}

/-- The homeomorphisms `e k` **match** the domain of `u` with the domains of the maps `a k`, which
tend to `u` off `P`. -/
structure IsMatching {ι : Type*} (l : Filter ι) (P : Finset u.carrier)
    (a : ι → ℝ × Σ v : BareMap L, u.carrier → v.carrier)
    (e : ∀ k, u.carrier → (a k).2.1.carrier) : Prop where
  isHomeomorph : ∀ᶠ k in l, IsHomeomorph (e k)
  eventually_eq : ∀ O, IsOpen O → ↑P ⊆ O → ∀ᶠ k in l, ∀ p ∉ O, e k p = (a k).2.2 p
  eventually_mem : ∀ U : Set (u.carrier × X), IsOpen U → (∀ p, (p, u.toFun p) ∈ U) →
    ∀ᶠ k in l, ∀ p, (p, (a k).2.1.toFun (e k p)) ∈ U

section Converge

variable {ι : Type*} {l : Filter ι} {P : Finset u.carrier}
  {a : ι → ℝ × Σ v : BareMap L, u.carrier → v.carrier}

/-- The functions `f k` on the domains of the maps `a k` **converge off** `P` to `g`. -/
def ConvergesOff (l : Filter ι) (P : Finset u.carrier)
    (a : ι → ℝ × Σ v : BareMap L, u.carrier → v.carrier) (f : ∀ k, (a k).2.1.carrier → ℝ)
    (g : u.carrier → ℝ) : Prop :=
  ∀ O, IsOpen O → ↑P ⊆ O → ∀ ε > 0, ∀ᶠ k in l, ∀ p ∉ O, |f k ((a k).2.2 p) - g p| ≤ ε

variable {f f' : ∀ k, (a k).2.1.carrier → ℝ} {g g' : u.carrier → ℝ}

/-- Such functions converge along points that converge off `P`. -/
theorem ConvergesOff.tendsto (h : ConvergesOff l P a f g) (hg : Continuous g) {O : Set u.carrier}
    (hO : IsOpen O) (hP : ↑P ⊆ O) {p : ι → u.carrier} (hp : ∀ k, p k ∉ O) {p₀ : u.carrier}
    (hp₀ : Tendsto p l (𝓝 p₀)) : Tendsto (fun k => f k ((a k).2.2 (p k))) l (𝓝 (g p₀)) := by
  have h1 : Tendsto (fun k => f k ((a k).2.2 (p k)) - g (p k)) l (𝓝 0) :=
    Metric.tendsto_nhds.2 fun ε hε => (h O hO hP (ε / 2) (half_pos hε)).mono fun k hk => by
      rw [Real.dist_0_eq_abs]
      exact (hk _ (hp k)).trans_lt (half_lt_self hε)
  simpa using h1.add ((hg.tendsto p₀).comp hp₀)

theorem ConvergesOff.mono {l' : Filter ι} (h : ConvergesOff l P a f g) (hl : l' ≤ l) :
    ConvergesOff l' P a f g := fun O hO hP ε hε => (h O hO hP ε hε).filter_mono hl

/-- It is enough that functions converge along points. -/
theorem convergesOff_of_tendsto (hg : Continuous g)
    (h : ∀ l' : Ultrafilter ι, ↑l' ≤ l → ∀ O, IsOpen O → ↑P ⊆ O → ∀ p : ι → u.carrier,
      (∀ k, p k ∉ O) → ∀ p₀, Tendsto p l' (𝓝 p₀) →
        Tendsto (fun k => f k ((a k).2.2 (p k))) l' (𝓝 (g p₀))) : ConvergesOff l P a f g :=
  fun O hO hP ε hε => eventually_forall_abs_sub_le (fun l' hl' p hp p₀ hp₀ => by
    simpa using (h l' hl' O hO hP p hp p₀ hp₀).sub ((hg.tendsto p₀).comp hp₀)) hε

/-- Continuous functions of such functions converge. -/
theorem ConvergesOff.comp₂ (h : ConvergesOff l P a f g) (h' : ConvergesOff l P a f' g')
    (hg : Continuous g) (hg' : Continuous g') {G : ℝ × ℝ → ℝ} (hG : Continuous G) :
    ConvergesOff l P a (fun k x => G (f k x, f' k x)) fun p => G (g p, g' p) :=
  convergesOff_of_tendsto (hG.comp (hg.prodMk hg')) fun _ hl' _ hO hP _ hp p₀ hp₀ =>
    (hG.tendsto (g p₀, g' p₀)).comp (((h.mono hl').tendsto hg hO hP hp hp₀).prodMk_nhds
      ((h'.mono hl').tendsto hg' hO hP hp hp₀))

end Converge

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E X]
  [IsManifold 𝓘(ℝ, E) ∞ X]

/-- The functions `F t v` of two points of the domain of `v` are **fully stable**: they converge at
all points if the domain remains the same. -/
def IsFullyStable (σ : ℝ → SymplecticForm 𝓘(ℝ, E) X) (J : ℝ → EndoField E X)
    (F : ℝ → ∀ v : BareMap L, v.carrier → v.carrier → ℝ) : Prop :=
  ∀ (t : ℝ) (u : BareMap L) (P : Finset u.carrier) {ι : Type 1} {l : Filter ι}
    {a : ι → ℝ × Σ v : BareMap L, u.carrier → v.carrier},
    Tendsto a l (𝓝 t ×ˢ nearly (σ t) (J t) u P) → ∀ e, IsMatching l P a e → ∀ ε > 0, ∀ᶠ k in l,
      ∀ p z, |F (a k).1 (a k).2.1 (e k p) (e k z) - F t u p z| ≤ ε

variable {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {J : ℝ → EndoField E X}
  {F : ℝ → ∀ v : BareMap L, v.carrier → v.carrier → ℝ}

/-- **Integrals are fully stable** if the functions converge where the second point is away from the
nodes. -/
theorem IsStable.isFullyStable_integral {μ : ℝ → ∀ u : BareMap L, Measure u.carrier}
    (hμ : HasLimits σ J μ) (hF : IsStable σ J F)
    (h : ∀ (t : ℝ) (u : BareMap L) (P : Finset u.carrier) {ι : Type 1} {l : Filter ι}
      {a : ι → ℝ × Σ v : BareMap L, u.carrier → v.carrier},
      Tendsto a l (𝓝 t ×ˢ nearly (σ t) (J t) u P) → ∀ e, IsMatching l P a e →
        ∀ O, IsOpen O → ↑P ⊆ O → ∀ ε > 0, ∀ᶠ k in l, ∀ p, ∀ y ∉ O,
          |F (a k).1 (a k).2.1 (e k p) ((a k).2.2 y) - F t u p y| ≤ ε) :
    IsFullyStable σ J fun t v p z => ∫ y, F t v p y * F t v z y ∂μ t v := by
  intro t u P ι l a ha e he ε hε
  have hF' := hF.integral hμ hF (G := fun x y => x * y) continuous_mul
  refine (eventually_forall_abs_sub_le (S := u.carrier × u.carrier) (O := ∅)
    (f := fun k x => ∫ y, F (a k).1 (a k).2.1 (e k x.1) y * F (a k).1 (a k).2.1 (e k x.2) y
      ∂μ (a k).1 (a k).2.1) (g := fun x => ∫ y, F t u x.1 y * F t u x.2 y ∂μ t u)
        (fun l' hl' b _ b₀ hb₀ => ?_) hε).mono fun k hk p z => hk (p, z) (notMem_empty _)
  obtain ⟨B, hB⟩ := hF.exists_abs_le t u P
  have hc (t : ℝ) (v : BareMap L) (p : v.carrier) := (hF.continuous t v).comp (.prodMk_right p)
  have h1 := hμ.tendsto_integral (ha.mono_left hl') (B := |B| * |B|)
    (f := fun k y => F (a k).1 (a k).2.1 (e k (b k).1) y * F (a k).1 (a k).2.1 (e k (b k).2) y)
    (g := fun y => F t u b₀.1 y * F t u b₀.2 y) (fun k => (hc _ _ _).mul (hc _ _ _)) ?_
    ((hc _ _ _).mul (hc _ _ _)) fun O hO hP δ hδ =>
      eventually_forall_abs_sub_le (fun l'' hl'' y hy y₀ hy₀ => ?_) hδ
  · simpa using h1.sub (((hF'.continuous t u).tendsto b₀).comp hb₀)
  · filter_upwards [(ha.mono_left hl').eventually hB] with k hk y
    rw [abs_mul]
    exact mul_le_mul ((hk _ _).trans (le_abs_self B)) ((hk _ _).trans (le_abs_self B))
      (abs_nonneg _) (abs_nonneg _)
  · have h2 {c : ι → u.carrier} {c₀ : u.carrier} (hc : Tendsto c l'' (𝓝 c₀)) :
        Tendsto (fun k => F (a k).1 (a k).2.1 (e k (c k)) ((a k).2.2 (y k))) l''
          (𝓝 (F t u c₀ y₀)) := by
      have h3 : Tendsto (fun k => F (a k).1 (a k).2.1 (e k (c k)) ((a k).2.2 (y k)) -
          F t u (c k) (y k)) l'' (𝓝 0) := Metric.tendsto_nhds.2 fun ε hε => by
        filter_upwards [(h t u P ha e he O hO hP (ε / 2) (half_pos hε)).filter_mono
          (hl''.trans hl')] with k hk
        rw [Real.dist_0_eq_abs]
        exact (hk _ _ (hy k)).trans_lt (half_lt_self hε)
      simpa using h3.add (((hF.continuous t u).tendsto (c₀, y₀)).comp (hc.prodMk_nhds hy₀))
    have hb₁ := (continuous_fst.tendsto b₀).comp (hb₀.mono_left hl'')
    have hb₂ := (continuous_snd.tendsto b₀).comp (hb₀.mono_left hl'')
    simpa using ((h2 hb₁).mul (h2 hb₂)).sub
      ((((hc t u b₀.1).mul (hc t u b₀.2)).tendsto y₀).comp hy₀)

section NearMaps

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X}
  {J : ℝ → EndoField E X} {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {i : M → X} {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {w : X → V}

/-- What holds for all homeomorphisms that match the domain of `u` with those of near maps holds for
one of them, for each near map with the same domain. -/
theorem eventually_exists_of_isMatching (hw : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w)
    (hJ : ∀ t, IsAlmostComplexStructure (J t)) (hσ : ∀ t, (σ t).IsTamed (J t))
    (hi : ∀ t, (σ t).IsLagrangianEmbedding (𝓡 3) i) (hc : IsClosed (range i)) {t : ℝ}
    {u : BareMap (range i)} {P : Finset u.carrier}
    {Q : ∀ q : ℝ × Σ v : BareMap (range i), u.carrier → v.carrier, (u.carrier → q.2.1.carrier) →
      Prop}
    (h : ∀ {ι : Type 1} {l : Filter ι} {a : ι → ℝ × Σ v : BareMap (range i), u.carrier → v.carrier},
      Tendsto a l (𝓝 t ×ˢ nearly (σ t) (J t) u P) → ∀ e, IsMatching l P a e →
        ∀ᶠ k in l, Q (a k) (e k)) :
    ∀ᶠ q in 𝓝 t ×ˢ nearly (σ t) (J t) u P,
      eulerCharacteristic u.carrier ≤ eulerCharacteristic q.2.1.carrier →
        ∃ θ : u.carrier → q.2.1.carrier, IsHomeomorph θ ∧ Q q θ := by
  let ι := Σ q : ℝ × Σ v : BareMap (range i), u.carrier → v.carrier, u.carrier → q.2.1.carrier
  let D : Set (Set u.carrier × Set (u.carrier × X)) :=
    {d | (IsOpen d.1 ∧ ↑P ⊆ d.1) ∧ IsOpen d.2 ∧ ∀ p, (p, u.toFun p) ∈ d.2}
  let A (d : Set u.carrier × Set (u.carrier × X)) : Set ι :=
    {x | IsHomeomorph x.2 ∧ (∀ p ∉ d.1, x.2 p = x.1.2.2 p) ∧
      ∀ p, (p, x.1.2.1.toFun (x.2 p)) ∈ d.2}
  let l : Filter ι := (𝓝 t ×ˢ nearly (σ t) (J t) u P).comap Sigma.fst ⊓ ⨅ d ∈ D, 𝓟 (A d)
  have hA {d} (hd : d ∈ D) : ∀ᶠ x in l, x ∈ A d :=
    mem_inf_of_right (mem_iInf_of_mem d (mem_iInf_of_mem hd (mem_principal_self _)))
  have hl : Tendsto Sigma.fst l (𝓝 t ×ˢ nearly (σ t) (J t) u P) :=
    tendsto_comap.mono_left inf_le_left
  have h1 := h hl (fun x => x.2) ⟨?_, fun O hO hP => ?_, fun U hU hU' => ?_⟩
  · have hdir : DirectedOn ((fun d => A d) ⁻¹'o (· ≥ ·)) D := fun d hd d' hd' =>
      ⟨(d.1 ∩ d'.1, d.2 ∩ d'.2), ⟨⟨hd.1.1.inter hd'.1.1, subset_inter hd.1.2 hd'.1.2⟩,
        hd.2.1.inter hd'.2.1, fun p => ⟨hd.2.2 p, hd'.2.2 p⟩⟩,
        fun x hx => ⟨hx.1, fun p hp => hx.2.1 p fun h => hp h.1, fun p => (hx.2.2 p).1⟩,
        fun x hx => ⟨hx.1, fun p hp => hx.2.1 p fun h => hp h.2, fun p => (hx.2.2 p).2⟩⟩
    obtain ⟨S, hS, B, hB, hSB⟩ := mem_inf_iff_superset.1 h1
    obtain ⟨S', hS', hSS⟩ := mem_comap.1 hS
    obtain ⟨d, hd, hdB⟩ := (hasBasis_biInf_principal hdir
      ⟨(univ, univ), ⟨isOpen_univ, subset_univ _⟩, isOpen_univ, fun p => mem_univ _⟩).mem_iff.1 hB
    filter_upwards [hS', tendsto_snd.eventually (eventually_exists_isHomeomorph hw (hJ t)
      (hσ t) (hi t) hc u P hd.1.1 hd.1.2 hd.2.1 hd.2.2)] with q hq h hχ
    obtain ⟨θ, hθ, h2, h3⟩ := h hχ
    exact ⟨θ, hθ, hSB (a := ⟨q, θ⟩) ⟨hSS hq, hdB ⟨hθ, h2, h3⟩⟩⟩
  · exact (hA (d := (univ, univ)) ⟨⟨isOpen_univ, subset_univ _⟩, isOpen_univ,
      fun p => mem_univ _⟩).mono fun x hx => hx.1
  · exact (hA (d := (O, univ)) ⟨⟨hO, hP⟩, isOpen_univ, fun p => mem_univ _⟩).mono
      fun x hx => hx.2.1
  · exact (hA (d := (univ, U)) ⟨⟨isOpen_univ, subset_univ _⟩, hU, hU'⟩).mono fun x hx => hx.2.2

end NearMaps

end BareCurves
