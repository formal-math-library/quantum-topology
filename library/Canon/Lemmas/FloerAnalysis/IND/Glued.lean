/-
Functions glued from local functions in charts along maps to symmetric products.
-/
import Canon.Lemmas.FloerAnalysis.IND.Sections
import Canon.Lemmas.FloerAnalysis.IND.Winding

/-!
# Functions glued along maps to symmetric products

Let `f`, `g` map a set `K` to symmetric products of a Riemann surface.  Near a point of `K` all
points of the two tuples lie in one chart, and the products of the slopes of two charts over
the pairs of points of the two tuples form a cocycle, the transition of the resultants.  A
function on `K` is glued from local functions with this transition when it is their multiple by
a trivialisation of the cocycle.  On a compact star-shaped set such functions exist, and on the
closed disc their winding depends on the local functions alone.

## Main definitions

* `FloerAnalysis.IND.IsGlued K f g loc F`: `F` is glued from the local functions `loc`.

## Main results

* `FloerAnalysis.IND.exists_isGlued`: existence on compact star-shaped sets.
* `FloerAnalysis.IND.IsGlued.comp`, `FloerAnalysis.IND.IsGlued.hasWinding_iff`: restriction and
  uniqueness of the winding.
* `FloerAnalysis.IND.IsGlued.prod_resultant`, `FloerAnalysis.IND.IsGlued.swap_resultant`: the
  resultant with a fixed tuple, and with the tuples exchanged.
-/

noncomputable section

namespace FloerAnalysis

namespace IND

open Set Filter Metric SymmetricProductSpace HeegaardFloer.ModelDisk
open scoped Manifold ContDiff Topology

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d e : ℕ}
  {E : Type*}

/-- The points at which all points of both tuples lie in the domain of the chart. -/
def chartDomain (f : E → SymmetricProductSpace S d) (g : E → SymmetricProductSpace S e)
    (φ : IsManifold.maximalAtlas 𝓘(ℂ) ω S) : Set E :=
  {a | (∀ x ∈ points (f a), x ∈ φ.1.source) ∧ ∀ x ∈ points (g a), x ∈ φ.1.source}

/-- The transition of the resultants from one chart to another. -/
def pairSlope (f : E → SymmetricProductSpace S d) (g : E → SymmetricProductSpace S e)
    (φ ψ : IsManifold.maximalAtlas 𝓘(ℂ) ω S) (a : E) : ℂ :=
  pairProd (chartSlope φ.1 ψ.1) (f a) (g a)

variable [TopologicalSpace E] in
/-- The function `F` is glued on `K` from the local functions `loc` of the charts: it is their
multiple by continuous functions without zeros that trivialise the transition of the resultants
of `f` and `g`. -/
def IsGlued (K : Set E) (f : E → SymmetricProductSpace S d) (g : E → SymmetricProductSpace S e)
    (loc : IsManifold.maximalAtlas 𝓘(ℂ) ω S → E → ℂ) (F : E → ℂ) : Prop :=
  ∃ s : IsManifold.maximalAtlas 𝓘(ℂ) ω S → E → ℂ,
    (∀ φ, ∀ a ∈ K, a ∈ chartDomain f g φ → ContinuousWithinAt (s φ) K a ∧ s φ a ≠ 0) ∧
    (∀ φ ψ, ∀ a ∈ K, a ∈ chartDomain f g φ → a ∈ chartDomain f g ψ →
      s φ a = s ψ a * pairSlope f g φ ψ a) ∧
    ∀ φ, ∀ a ∈ K, a ∈ chartDomain f g φ → F a = s φ a * loc φ a

variable [RiemannSurface S] [Nonempty S]

/-- The transitions of the resultants form a cocycle. -/
theorem isCocycle_pairSlope [NormedAddCommGroup E] {K : Set E}
    {f : E → SymmetricProductSpace S d} {g : E → SymmetricProductSpace S e}
    (hf : ContinuousOn f K) (hg : ContinuousOn g K) :
    Index.IsCocycle K (chartDomain f g) (pairSlope f g) where
  mem_nhdsWithin φ a ha h := inter_mem
    (hf a ha ((isOpen_setOf_forall_mem φ.1.open_source).mem_nhds h.1))
    (hg a ha ((isOpen_setOf_forall_mem φ.1.open_source).mem_nhds h.2))
  exists_mem a _ := by
    obtain ⟨φ, hφ, h⟩ := exists_chart_two (f a) (g a)
    exact ⟨⟨φ, hφ⟩, h⟩
  continuousWithinAt φ ψ a ha hφ hψ := by
    have hU : IsOpen (φ.1.source ∩ ψ.1.source) := φ.1.open_source.inter ψ.1.open_source
    exact ((continuousOn_pairProd hU hU (continuousOn_chartSlope φ.2 ψ.2)).continuousAt
      (((isOpen_setOf_forall_mem hU).prod (isOpen_setOf_forall_mem hU)).mem_nhds
        (x := (f a, g a))
        ⟨fun x hx => ⟨hφ.1 x hx, hψ.1 x hx⟩, fun x hx => ⟨hφ.2 x hx, hψ.2 x hx⟩⟩)).comp_continuousWithinAt
      (f := fun b => (f b, g b)) ((hf a ha).prodMk (hg a ha))
  ne_zero φ ψ a _ hφ hψ := by
    obtain ⟨p, hp⟩ := mk_surjective (f a)
    obtain ⟨r, hr⟩ := mk_surjective (g a)
    rw [pairSlope, ← hp, ← hr, pairProd_mk]
    have hi : ∀ i, p i ∈ points (f a) := fun i => hp ▸ mem_points_mk.2 ⟨i, rfl⟩
    have hj : ∀ j, r j ∈ points (g a) := fun j => hr ▸ mem_points_mk.2 ⟨j, rfl⟩
    exact Finset.prod_ne_zero_iff.2 fun i _ => Finset.prod_ne_zero_iff.2 fun j _ =>
      chartSlope_ne_zero φ.2 ψ.2 (hφ.1 _ (hi i)) (hψ.1 _ (hi i)) (hφ.2 _ (hj j)) (hψ.2 _ (hj j))
  mul_eq φ ψ χ a _ hφ hψ hχ := by
    obtain ⟨p, hp⟩ := mk_surjective (f a)
    obtain ⟨r, hr⟩ := mk_surjective (g a)
    have hi : ∀ i, p i ∈ points (f a) := fun i => hp ▸ mem_points_mk.2 ⟨i, rfl⟩
    have hj : ∀ j, r j ∈ points (g a) := fun j => hr ▸ mem_points_mk.2 ⟨j, rfl⟩
    simp only [pairSlope, ← hp, ← hr, pairProd_mk, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ =>
      (chartSlope_trans φ.2 ψ.2 χ.2 (hφ.1 _ (hi i)) (hψ.1 _ (hi i)) (hχ.1 _ (hi i))
        (hφ.2 _ (hj j)) (hψ.2 _ (hj j))).symm

/-- On a compact star-shaped set local functions with the transition of the resultants glue to
one continuous function. -/
theorem exists_isGlued [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E} (hK : IsCompact K)
    (hray : ∀ z ∈ K, ∀ t ∈ Icc (0 : ℝ) 1, t • z ∈ K) {f : E → SymmetricProductSpace S d}
    {g : E → SymmetricProductSpace S e} (hf : ContinuousOn f K) (hg : ContinuousOn g K)
    {loc : IsManifold.maximalAtlas 𝓘(ℂ) ω S → E → ℂ}
    (hloc : ∀ φ, ∀ a ∈ K, a ∈ chartDomain f g φ → ContinuousWithinAt (loc φ) K a)
    (hchange : ∀ φ ψ, ∀ a ∈ K, a ∈ chartDomain f g φ → a ∈ chartDomain f g ψ →
      loc ψ a = pairSlope f g φ ψ a * loc φ a) :
    ∃ F, ContinuousOn F K ∧ IsGlued K f g loc F := by
  have hc := isCocycle_pairSlope hf hg
  obtain ⟨s, hs, hsg⟩ := hc.exists_trivialisation hK hray
  have : Nonempty (IsManifold.maximalAtlas 𝓘(ℂ) ω S) :=
    ⟨⟨_, IsManifold.chart_mem_maximalAtlas (Classical.arbitrary S)⟩⟩
  choose! i₀ hi₀ using hc.exists_mem
  have heq : ∀ φ, ∀ a ∈ K, a ∈ chartDomain f g φ →
      s (i₀ a) a * loc (i₀ a) a = s φ a * loc φ a := fun φ a ha hφ => by
    rw [hchange φ (i₀ a) a ha hφ (hi₀ a ha), hsg φ (i₀ a) a ha hφ (hi₀ a ha), mul_assoc]
  refine ⟨fun a => s (i₀ a) a * loc (i₀ a) a, fun a ha => ?_, s, hs, hsg, heq⟩
  refine ((hs _ a ha (hi₀ a ha)).1.mul (hloc _ a ha (hi₀ a ha))).congr_of_eventuallyEq ?_ rfl
  filter_upwards [eventually_mem_nhdsWithin, hc.mem_nhdsWithin _ a ha (hi₀ a ha)] with b hbK hb
  exact heq _ b hbK hb

namespace IsGlued

variable [TopologicalSpace E] {K : Set E} {f : E → SymmetricProductSpace S d}
  {g : E → SymmetricProductSpace S e} {loc : IsManifold.maximalAtlas 𝓘(ℂ) ω S → E → ℂ}
  {F : E → ℂ}

omit [RiemannSurface S] [Nonempty S] in
/-- The restriction along a map is glued from the restricted local functions. -/
theorem comp {E' : Type*} [TopologicalSpace E'] {K' : Set E'} {h : E' → E}
    (hF : IsGlued K f g loc F) (hh : ContinuousOn h K') (hmaps : MapsTo h K' K) :
    IsGlued K' (f ∘ h) (g ∘ h) (fun φ => loc φ ∘ h) (F ∘ h) := by
  obtain ⟨s, hs, hsg, hFs⟩ := hF
  exact ⟨fun φ => s φ ∘ h,
    fun φ a ha hd => ⟨(hs φ _ (hmaps ha) hd).1.comp (hh a ha) hmaps, (hs φ _ (hmaps ha) hd).2⟩,
    fun φ ψ a ha hφ hψ => hsg φ ψ _ (hmaps ha) hφ hψ,
    fun φ a ha hd => hFs φ _ (hmaps ha) hd⟩

omit [RiemannSurface S] [Nonempty S] in
/-- Being glued depends only on the values on the set. -/
theorem congr {f' : E → SymmetricProductSpace S d} {g' : E → SymmetricProductSpace S e}
    {loc' : IsManifold.maximalAtlas 𝓘(ℂ) ω S → E → ℂ} {F' : E → ℂ}
    (hF : IsGlued K f g loc F) (hf : EqOn f' f K) (hg : EqOn g' g K)
    (hloc : ∀ φ, ∀ a ∈ K, a ∈ chartDomain f g φ → loc' φ a = loc φ a) (hFF : EqOn F' F K) :
    IsGlued K f' g' loc' F' := by
  obtain ⟨s, hs, hsg, hFs⟩ := hF
  have hdom : ∀ φ, ∀ a ∈ K, a ∈ chartDomain f' g' φ → a ∈ chartDomain f g φ :=
    fun φ a ha h => ⟨hf ha ▸ h.1, hg ha ▸ h.2⟩
  refine ⟨s, fun φ a ha h => hs φ a ha (hdom φ a ha h), fun φ ψ a ha h h' => ?_,
    fun φ a ha h => ?_⟩
  · rw [pairSlope, hf ha, hg ha]
    exact hsg φ ψ a ha (hdom φ a ha h) (hdom ψ a ha h')
  · rw [hFF ha, hFs φ a ha (hdom φ a ha h), hloc φ a ha (hdom φ a ha h)]

omit [RiemannSurface S] [Nonempty S] in
/-- A factor that is continuous and without zeros may be moved into the trivialisation. -/
theorem smul_loc {u : E → ℂ} {loc' : IsManifold.maximalAtlas 𝓘(ℂ) ω S → E → ℂ}
    (hF : IsGlued K f g loc F) (hu : ContinuousOn u K) (hu0 : ∀ a ∈ K, u a ≠ 0)
    (hloc : ∀ φ, ∀ a ∈ K, a ∈ chartDomain f g φ → loc φ a = u a * loc' φ a) :
    IsGlued K f g loc' F := by
  obtain ⟨s, hs, hsg, hFs⟩ := hF
  refine ⟨fun φ a => s φ a * u a,
    fun φ a ha h => ⟨(hs φ a ha h).1.mul (hu a ha), mul_ne_zero (hs φ a ha h).2 (hu0 a ha)⟩,
    fun φ ψ a ha h h' => ?_, fun φ a ha h => ?_⟩
  · simp only [hsg φ ψ a ha h h']
    ring
  · simp only [hFs φ a ha h, hloc φ a ha h, mul_assoc]

omit [RiemannSurface S] [Nonempty S] in
/-- The glued function vanishes where the local functions do. -/
theorem eq_zero_iff (hF : IsGlued K f g loc F) {φ : IsManifold.maximalAtlas 𝓘(ℂ) ω S} {a : E}
    (ha : a ∈ K) (hφ : a ∈ chartDomain f g φ) : F a = 0 ↔ loc φ a = 0 := by
  obtain ⟨s, hs, -, hFs⟩ := hF
  rw [hFs φ a ha hφ, mul_eq_zero, or_iff_right (hs φ a ha hφ).2]

end IsGlued

omit [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- The resultant with the class of a tuple is the product of the resultants with its entries. -/
theorem resultant_mk_right (φ : OpenPartialHomeomorph S ℂ) (A : SymmetricProductSpace S d)
    (r : Fin e → S) :
    resultant φ A (mk r) = ∏ j, resultant φ A (mk fun _ : Fin 1 => r j) := by
  obtain ⟨p, rfl⟩ := mk_surjective A
  simp only [resultant, pairProd_mk, Finset.univ_unique, Finset.prod_singleton]
  exact Finset.prod_comm

omit [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- Exchanging the tuples changes the resultant by a sign. -/
theorem resultant_comm (φ : OpenPartialHomeomorph S ℂ) (A : SymmetricProductSpace S d)
    (B : SymmetricProductSpace S e) :
    resultant φ B A = (-1) ^ (d * e) * resultant φ A B := by
  obtain ⟨p, rfl⟩ := mk_surjective A
  obtain ⟨r, rfl⟩ := mk_surjective B
  simp only [resultant, pairProd_mk]
  rw [Finset.prod_comm]
  have h : ∀ i j, φ (p i) - φ (r j) = (-1) * (φ (r j) - φ (p i)) := fun i j => by ring
  simp only [h, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← pow_mul, mul_comm d e]

omit [RiemannSurface S] [Nonempty S] in
/-- The resultant is a local function: it changes by the transition. -/
theorem resultant_pairSlope {f : E → SymmetricProductSpace S d}
    {g : E → SymmetricProductSpace S e} {φ ψ : IsManifold.maximalAtlas 𝓘(ℂ) ω S} {a : E}
    (hφ : a ∈ chartDomain f g φ) :
    resultant ψ.1 (f a) (g a) = pairSlope f g φ ψ a * resultant φ.1 (f a) (g a) :=
  resultant_change hφ.1 hφ.2

/-- The resultants of two continuous maps glue on compact star-shaped sets. -/
theorem exists_isGlued_resultant [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E}
    (hK : IsCompact K) (hray : ∀ z ∈ K, ∀ t ∈ Icc (0 : ℝ) 1, t • z ∈ K)
    {f : E → SymmetricProductSpace S d} {g : E → SymmetricProductSpace S e}
    (hf : ContinuousOn f K) (hg : ContinuousOn g K) :
    ∃ F, ContinuousOn F K ∧ IsGlued K f g (fun φ a => resultant φ.1 (f a) (g a)) F := by
  refine exists_isGlued hK hray hf hg (fun φ a ha h => ?_) fun φ ψ a _ hφ _ =>
    resultant_pairSlope hφ
  have hU := isOpen_setOf_forall_mem (d := d) φ.1.open_source
  have hV := isOpen_setOf_forall_mem (d := e) φ.1.open_source
  have hd : ContinuousOn (fun x : S × S => φ.1 x.2 - φ.1 x.1) (φ.1.source ×ˢ φ.1.source) :=
    (φ.1.continuousOn.comp continuous_snd.continuousOn fun _ hx => hx.2).sub
      (φ.1.continuousOn.comp continuous_fst.continuousOn fun _ hx => hx.1)
  exact ((continuousOn_pairProd φ.1.open_source φ.1.open_source hd).continuousAt
    ((hU.prod hV).mem_nhds (x := (f a, g a)) h)).comp_continuousWithinAt
    (f := fun b => (f b, g b)) ((hf a ha).prodMk (hg a ha))

namespace IsGlued

variable [TopologicalSpace E] {K : Set E} {f : E → SymmetricProductSpace S d}

omit [RiemannSurface S] [Nonempty S] in
/-- Functions glued from the resultants with the entries of a fixed tuple multiply to one glued
from the resultant with the tuple. -/
theorem prod_resultant (r : Fin e → S) {F : Fin e → E → ℂ}
    (hF : ∀ j, IsGlued K f (fun _ => mk fun _ : Fin 1 => r j)
      (fun φ a => resultant φ.1 (f a) (mk fun _ : Fin 1 => r j)) (F j)) :
    IsGlued K f (fun _ => mk r) (fun φ a => resultant φ.1 (f a) (mk r))
      (fun a => ∏ j, F j a) := by
  choose s hs hsg hFs using hF
  have hdom : ∀ φ a, a ∈ chartDomain f (fun _ => mk r) φ → ∀ j,
      a ∈ chartDomain f (fun _ => mk fun _ : Fin 1 => r j) φ := fun φ a h j =>
    ⟨h.1, fun x hx => by
      obtain ⟨k, rfl⟩ := mem_points_mk.1 hx
      exact h.2 _ (mem_points_mk.2 ⟨j, rfl⟩)⟩
  refine ⟨fun φ a => ∏ j, s j φ a, fun φ a ha h => ⟨?_, ?_⟩, fun φ ψ a ha h h' => ?_,
    fun φ a ha h => ?_⟩
  · exact tendsto_finsetProd _ fun j _ => (hs j φ a ha (hdom φ a h j)).1
  · exact Finset.prod_ne_zero_iff.2 fun j _ => (hs j φ a ha (hdom φ a h j)).2
  · obtain ⟨p, hp⟩ := mk_surjective (f a)
    simp only [fun j => hsg j φ ψ a ha (hdom φ a h j) (hdom ψ a h' j), pairSlope, ← hp,
      pairProd_mk, Finset.prod_mul_distrib, Finset.univ_unique, Finset.prod_singleton]
    rw [Finset.prod_comm]
  · simp only [resultant_mk_right φ.1 (f a) r, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => hFs j φ a ha (hdom φ a h j)

omit [RiemannSurface S] [Nonempty S] in
/-- A function glued from the resultants of two maps is a sign times one glued from those of the
exchanged maps. -/
theorem swap_resultant {g : E → SymmetricProductSpace S e} {F : E → ℂ}
    (hF : IsGlued K f g (fun φ a => resultant φ.1 (f a) (g a)) F) :
    IsGlued K g f (fun φ a => resultant φ.1 (g a) (f a)) F := by
  obtain ⟨s, hs, hsg, hFs⟩ := hF
  refine ⟨fun φ a => (-1) ^ (d * e) * s φ a, fun φ a ha h => ⟨continuousWithinAt_const.mul
    (hs φ a ha ⟨h.2, h.1⟩).1, mul_ne_zero (pow_ne_zero _ (by norm_num))
      (hs φ a ha ⟨h.2, h.1⟩).2⟩, fun φ ψ a ha h h' => ?_, fun φ a ha h => ?_⟩
  · simp only [hsg φ ψ a ha ⟨h.2, h.1⟩ ⟨h'.2, h'.1⟩, mul_assoc]
    congr 1
    obtain ⟨p, hp⟩ := mk_surjective (f a)
    obtain ⟨r, hr⟩ := mk_surjective (g a)
    simp only [pairSlope, ← hp, ← hr, pairProd_mk]
    congr 1
    rw [Finset.prod_comm]
    exact Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun i _ => chartSlope_comm _ _ _ _
  · simp only [hFs φ a ha ⟨h.2, h.1⟩, resultant_comm φ.1 (f a) (g a)]
    have h1 : ((-1 : ℂ) ^ (d * e)) * (-1) ^ (d * e) = 1 := by rw [← mul_pow]; norm_num
    linear_combination (-(s φ a * resultant φ.1 (f a) (g a))) * h1

end IsGlued

/-- On the closed disc the winding of a glued function depends only on the local functions. -/
theorem IsGlued.hasWinding_iff {f : ℂ → SymmetricProductSpace S d}
    {g : ℂ → SymmetricProductSpace S e} (hf : ContinuousOn f (closedBall 0 1))
    (hg : ContinuousOn g (closedBall 0 1))
    {loc : IsManifold.maximalAtlas 𝓘(ℂ) ω S → ℂ → ℂ} {F F' : ℂ → ℂ}
    (hF : IsGlued (closedBall 0 1) f g loc F) (hF' : IsGlued (closedBall 0 1) f g loc F') {n : ℤ} :
    HasWinding F n ↔ HasWinding F' n := by
  obtain ⟨s, hs, hsg, hFs⟩ := hF
  obtain ⟨s', hs', hsg', hFs'⟩ := hF'
  exact Index.hasWinding_iff_of_glued (isCocycle_pairSlope hf hg) hs hsg hs' hsg' hFs hFs'

end IND

end FloerAnalysis
