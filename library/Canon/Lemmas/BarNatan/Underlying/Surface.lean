/-
The abstract cobordism that underlies a surface in the cylinder.
-/
import Canon.Lemmas.BarNatan.CompAssoc
import Canon.Lemmas.BarNatan.Underlying.Cells
import Canon.Lemmas.BarNatan.Underlying.Smoothing

/-!
# The components of a surface in the cylinder

A surface in the cylinder over the disc meets the boundary of the cylinder in its border, and some
of its components stay off the boundary.

## Main definitions and results

* `BarNatan.Underlying.border C`: the part of `C` on the boundary of the cylinder.
* `BarNatan.Underlying.closedPieces C`: the components of `C` off the boundary of the cylinder.
* `BarNatan.Underlying.pieces_inter_of_mem_pieces`: the components of a part of a set.
* `BarNatan.Underlying.image_connectedComponentIn_of_invOn`: a homeomorphism of two sets maps
  components to components.
-/

open Set Metric Topology Function FurtherNotions AlgebraicTopology

noncomputable section

namespace BarNatan.Underlying

open CylinderCobordism

variable {k : ℕ} {b : Fin k → ℂ} {S S' : Set ℂ} {C : Set (ℂ × ℝ)}
  (hb : StrictMono fun i => (b i).arg) (hS : IsSmoothing (range b) S)
  (hS' : IsSmoothing (range b) S')

/-- The part of the boundary of a surface at a port: the vertical line over a boundary point, a loop
of the upper curve `S` in the top disc, or a loop of the lower curve `S'` in the bottom disc. -/
def edge : Port (smoothing hb hS) (smoothing hb hS') → Set (ℂ × ℝ)
  | Sum.inl i => {b i} ×ˢ Icc 0 1
  | Sum.inr (Sum.inl K) => K.1 ×ˢ {1}
  | Sum.inr (Sum.inr K) => K.1 ×ˢ {0}

/-- The components of a surface off the boundary of the cylinder. -/
def closedPieces (C : Set (ℂ × ℝ)) : Set (Set (ℂ × ℝ)) :=
  {P ∈ pieces C | P ⊆ ball 0 1 ×ˢ Ioo 0 1}

/-- **The abstract cobordism `X` underlies the surface `C`** in the cylinder, with upper curve `S`
and lower curve `S'`: two ports are on one component of `X` exactly if they are on one component of
`C`, the genus of a component `P` is given by its Euler characteristic
`χ(P) = 2 - 2 * genus - number of boundary circles`, and so are the genera of the components without
boundary. -/
structure IsUnderlying (C : Set (ℂ × ℝ))
    (X : Cobordism (smoothing hb hS) (smoothing hb hS')) : Prop where
  rel_iff : ∀ x y, X.rel.r x y ↔
    component C (edge hb hS hS' x) = component C (edge hb hS hS' y)
  euler_eq : ∀ x, eulerCharacteristic ↥(component C (edge hb hS hS' x)) =
    2 - 2 * X.genus x - circleCount (smoothing hb hS) (smoothing hb hS') (X.cls x)
  count_closed : ∀ g : ℕ, X.closed.count g =
    {P ∈ closedPieces C | eulerCharacteristic P = 2 - 2 * (g : ℤ)}.ncard

variable {hb hS hS'} {X Y : Cobordism (smoothing hb hS) (smoothing hb hS')}

/-- **The underlying cobordism is unique.** -/
theorem IsUnderlying.unique (h : IsUnderlying hb hS hS' C X) (h' : IsUnderlying hb hS hS' C Y) :
    X = Y := by
  have hr : ∀ x y, X.rel.r x y ↔ Y.rel.r x y := fun x y =>
    (h.rel_iff x y).trans (h'.rel_iff x y).symm
  refine Cobordism.ext' hr (fun x => ?_)
    (Multiset.ext.2 fun g => (h.count_closed g).trans (h'.count_closed g).symm)
  have hc : X.cls x = Y.cls x := Finset.ext fun y => by
    rw [Cobordism.mem_cls, Cobordism.mem_cls, hr]
  have h1 := h.euler_eq x
  rw [h'.euler_eq x, hc] at h1
  omega

/-! ### The boundary of a surface -/

variable (hb hS)

/-- The component of a curve at a boundary point, or one of its loops. -/
def part : Fin k ⊕ (smoothing hb hS).Loop → Set ℂ
  | Sum.inl i => connectedComponentIn S (b i)
  | Sum.inr K => K.1

/-- The parts of a curve are its components. -/
theorem part_mem_pieces (m : Fin k ⊕ (smoothing hb hS).Loop) : part hb hS m ∈ pieces S := by
  rcases m with i | K
  exacts [⟨b i, (mem_of_isSmoothing hS i).1, rfl⟩, K.2.1]

/-- **Two parts of a curve** are equal exactly if they are one loop or one arc. -/
theorem part_eq_part_iff {m m' : Fin k ⊕ (smoothing hb hS).Loop} :
    part hb hS m = part hb hS m' ↔
      m = m' ∨ ∃ i, m = Sum.inl i ∧ m' = Sum.inl ((smoothing hb hS).pair i) := by
  have hinl : ∀ i : Fin k, b i ∈ part hb hS (Sum.inl i) := fun i =>
    mem_connectedComponentIn (mem_of_isSmoothing hS i).1
  have hne : ∀ (i : Fin k) (K : (smoothing hb hS).Loop),
      part hb hS (Sum.inl i) ≠ part hb hS (Sum.inr K) := fun i K h =>
    disjoint_left.1 K.2.2 (h.subset (hinl i))
      (mem_sphere_zero_iff_norm.2 (mem_of_isSmoothing hS i).2)
  rcases m with i | K <;> rcases m' with j | K'
  · refine Iff.trans ⟨fun h => ?_, fun h => ?_⟩
      ((mem_component_iff (injective_of_strictMono_arg hb) hS (i := i) (j := j)).trans ?_)
    · exact h.symm.subset (hinl j)
    · exact connectedComponentIn_eq h
    · simp [smoothing, eq_comm]
  · simpa using hne i K'
  · simpa using (hne j K).symm
  · have h : K = K' ↔ part hb hS (Sum.inr K) = part hb hS (Sum.inr K') := Subtype.ext_iff
    simpa using h.symm

/-- Every component of a curve is one of its parts. -/
theorem exists_eq_part {K : Set ℂ} (hK : K ∈ pieces S) : ∃ m, K = part hb hS m := by
  by_cases h : Disjoint K (sphere 0 1)
  · exact ⟨Sum.inr ⟨K, hK, h⟩, rfl⟩
  obtain ⟨z, hz, hz1⟩ := not_disjoint_iff.1 h
  obtain ⟨i, rfl⟩ : z ∈ range b := hS.2.2.2.2 ▸ ⟨subset_of_mem_pieces hK hz, hz1⟩
  exact ⟨Sum.inl i, eq_of_mem_pieces hK (part_mem_pieces hb hS (Sum.inl i)) hz
    (mem_connectedComponentIn (mem_of_isSmoothing hS i).1)⟩

variable (hS')

/-- The edges are connected. -/
theorem isConnected_edge (x : Port (smoothing hb hS) (smoothing hb hS')) :
    IsConnected (edge hb hS hS' x) := by
  have h1 : ∀ {S K} (_ : IsSmoothing (range b) S), K ∈ pieces S → IsConnected K := fun hS hK =>
    (isNeatCurve_of_mem_pieces hS hK).2.2.1
  rcases x with i | K | K
  · exact isConnected_singleton.prod (isConnected_Icc zero_le_one)
  · exact (h1 hS K.2.1).prod isConnected_singleton
  · exact (h1 hS' K.2.1).prod isConnected_singleton

variable {hS'} (hC : IsCobordism (range b) S' S C)
include hC

/-- The edges lie on the surface. -/
theorem edge_subset (x : Port (smoothing hb hS) (smoothing hb hS')) : edge hb hS hS' x ⊆ C := by
  obtain ⟨-, -, -, -, -, h0, h1, hw⟩ := hC
  rcases x with i | K | K
  · rintro ⟨z, t⟩ ⟨rfl, ht⟩
    exact (hw _ _ (mem_of_isSmoothing hS i).2).2 ⟨mem_range_self i, ht⟩
  · rintro ⟨z, t⟩ ⟨hz, rfl⟩
    exact (h1 z).2 (subset_of_mem_pieces K.2.1 hz)
  · rintro ⟨z, t⟩ ⟨hz, rfl⟩
    exact (h0 z).2 (subset_of_mem_pieces K.2.1 hz)

/-- A part of the upper curve lies on the component of its port. -/
theorem part_prod_subset_upper (m : Fin k ⊕ (smoothing hb hS).Loop) :
    part hb hS m ×ˢ {1} ⊆ component C (edge hb hS hS' (m.map id Sum.inl)) := by
  have he := edge_subset hb hS (hS' := hS') hC (m.map id Sum.inl)
  rcases m with i | K
  · have hK := (isNeatCurve_of_mem_pieces hS (part_mem_pieces hb hS (Sum.inl i))).2.2.1
    have h1 : ((b i, 1) : ℂ × ℝ) ∈ edge hb hS hS' (Sum.inl i) := ⟨rfl, by simp⟩
    rw [component_eq (isConnected_edge hb hS hS' _).isPreconnected he (p := (b i, 1)) h1]
    refine (hK.prod isConnected_singleton).isPreconnected.subset_connectedComponentIn
      ⟨mem_connectedComponentIn (mem_of_isSmoothing hS i).1, rfl⟩ ?_
    rintro ⟨z, t⟩ ⟨hz, rfl⟩
    exact (hC.2.2.2.2.2.2.1 z).2 (connectedComponentIn_subset _ _ hz)
  · exact subset_component he

/-- A part of the lower curve lies on the component of its port. -/
theorem part_prod_subset_lower (m : Fin k ⊕ (smoothing hb hS').Loop) :
    part hb hS' m ×ˢ {0} ⊆ component C (edge hb hS hS' (m.map id Sum.inr)) := by
  have he := edge_subset hb hS (hS' := hS') hC (m.map id Sum.inr)
  rcases m with i | K
  · have hK := (isNeatCurve_of_mem_pieces hS' (part_mem_pieces hb hS' (Sum.inl i))).2.2.1
    have h1 : ((b i, 0) : ℂ × ℝ) ∈ edge hb hS hS' (Sum.inl i) := ⟨rfl, by simp⟩
    rw [component_eq (isConnected_edge hb hS hS' _).isPreconnected he (p := (b i, 0)) h1]
    refine (hK.prod isConnected_singleton).isPreconnected.subset_connectedComponentIn
      ⟨mem_connectedComponentIn (mem_of_isSmoothing hS' i).1, rfl⟩ ?_
    rintro ⟨z, t⟩ ⟨hz, rfl⟩
    exact (hC.2.2.2.2.2.1 z).2 (connectedComponentIn_subset _ _ hz)
  · exact subset_component he

/-- **A component of a surface** has a port, or it is a closed component. -/
theorem exists_eq_component_edge_or {P : Set (ℂ × ℝ)} (hP : P ∈ pieces C) :
    (∃ x, P = component C (edge hb hS hS' x)) ∨ P ∈ closedPieces C := by
  refine or_iff_not_imp_right.2 fun h => ?_
  obtain ⟨p, hp, hp'⟩ := not_subset.1 fun h' => h ⟨hP, h'⟩
  have hpC := subset_of_mem_pieces hP hp
  have key : ∀ x, p ∈ component C (edge hb hS hS' x) → ∃ x, P = component C (edge hb hS hS' x) :=
    fun x hx => ⟨x, eq_of_mem_pieces hP (component_mem_pieces (isConnected_edge hb hS hS' x)
      (edge_subset hb hS hC x)) hp hx⟩
  obtain ⟨z, t⟩ := p
  obtain ⟨hz, ht⟩ := hC.2.2.2.1 hpC
  have hpart : ∀ {S} (hS : IsSmoothing (range b) S), z ∈ S → ∃ m, z ∈ part hb hS m :=
    fun hS hz => by
      obtain ⟨m, hm⟩ := exists_eq_part hb hS ⟨z, hz, rfl⟩
      exact ⟨m, hm ▸ mem_connectedComponentIn hz⟩
  rcases (mem_closedBall_zero_iff.1 hz).eq_or_lt with h1 | h1
  · obtain ⟨⟨i, rfl⟩, -⟩ := (hC.2.2.2.2.2.2.2 z t h1).1 hpC
    exact key (Sum.inl i) (subset_component (edge_subset hb hS hC _) ⟨rfl, ht⟩)
  rcases ht.1.eq_or_lt with rfl | h2
  · obtain ⟨m, hm⟩ := hpart hS' ((hC.2.2.2.2.2.1 z).1 hpC)
    exact key _ (part_prod_subset_lower hb hS hC m ⟨hm, rfl⟩)
  rcases ht.2.eq_or_lt with rfl | h3
  · obtain ⟨m, hm⟩ := hpart hS ((hC.2.2.2.2.2.2.1 z).1 hpC)
    exact key _ (part_prod_subset_upper hb hS hC m ⟨hm, rfl⟩)
  · exact absurd ⟨mem_ball_zero_iff.2 h1, h2, h3⟩ hp'

/-- The components with a port are not closed components. -/
theorem component_edge_notMem_closedPieces (x : Port (smoothing hb hS) (smoothing hb hS')) :
    component C (edge hb hS hS' x) ∉ closedPieces C := fun h => by
  obtain ⟨p, hp⟩ := (isConnected_edge hb hS hS' x).nonempty
  have h1 := h.2 (subset_component (edge_subset hb hS hC x) hp)
  rcases x with i | K | K
  · have h2 := mem_ball_zero_iff.1 h1.1
    rw [show p.1 = b i from hp.1, (mem_of_isSmoothing hS i).2] at h2
    exact lt_irrefl _ h2
  · exact h1.2.2.ne hp.2
  · exact h1.2.1.ne' hp.2

omit hC

/-! ### Invariance -/

section Homeomorph

variable {E E' : Type} [TopologicalSpace E] [TopologicalSpace E'] {F P : Set E} {F' : Set E'}
  {f : E → E'} {g : E' → E} (hf : ContinuousOn f F) (hg : ContinuousOn g F') (hm : MapsTo f F F')
  (hi : InvOn g f F F')
include hf hg hm hi

/-- A subset is homeomorphic to its image. -/
theorem nonempty_homeomorph_image (hP : P ⊆ F) : Nonempty (P ≃ₜ ↥(f '' P)) := by
  have hP' : f '' P ⊆ F' := image_subset_iff.2 fun x hx => hm (hP hx)
  have hgP : ∀ y : ↥(f '' P), g y ∈ P := fun y => by
    obtain ⟨x, hx, h⟩ := y.2
    rw [← h, hi.1 (hP hx)]
    exact hx
  exact ⟨{
    toFun := fun x => ⟨f x, mem_image_of_mem f x.2⟩
    invFun := fun y => ⟨g y, hgP y⟩
    left_inv := fun x => Subtype.ext (hi.1 (hP x.2))
    right_inv := fun y => Subtype.ext (hi.2 (hP' y.2))
    continuous_toFun := (continuousOn_iff_continuous_domRestrict.1 (hf.mono hP)).subtype_mk _
    continuous_invFun := (continuousOn_iff_continuous_domRestrict.1 (hg.mono hP')).subtype_mk hgP }⟩

/-- A homeomorphism of two sets maps components to components. -/
theorem image_connectedComponentIn_of_invOn (hm' : MapsTo g F' F) {x : E} (hx : x ∈ F) :
    f '' connectedComponentIn F x = connectedComponentIn F' (f x) := by
  have h1 := (isPreconnected_connectedComponentIn (F := F) (x := x)).image f
    (hf.mono (connectedComponentIn_subset F x))
  have h2 := (isPreconnected_connectedComponentIn (F := F') (x := f x)).image g
    (hg.mono (connectedComponentIn_subset F' _))
  refine Subset.antisymm (h1.subset_connectedComponentIn
    (mem_image_of_mem f (mem_connectedComponentIn hx))
    (image_subset_iff.2 fun y hy => hm (connectedComponentIn_subset F x hy))) fun y hy => ?_
  have h3 := h2.subset_connectedComponentIn (x := x)
    ⟨f x, mem_connectedComponentIn (hm hx), hi.1 hx⟩
    (image_subset_iff.2 fun y hy => hm' (connectedComponentIn_subset F' _ hy))
  exact ⟨g y, h3 (mem_image_of_mem g hy), hi.2 (connectedComponentIn_subset F' _ hy)⟩

end Homeomorph

variable {hb hS} {C' : Set (ℂ × ℝ)}

/-- **Invariance under homeomorphisms** that respect the edges and the boundary. -/
theorem IsUnderlying.of_invOn (h : IsUnderlying hb hS hS' C X) (hC : IsCobordism (range b) S' S C)
    (hC' : IsCobordism (range b) S' S C') {f g : ℂ × ℝ → ℂ × ℝ} (hf : ContinuousOn f C)
    (hg : ContinuousOn g C') (hm : MapsTo f C C') (hm' : MapsTo g C' C) (hi : InvOn g f C C')
    (he : ∀ x, ∃ p ∈ edge hb hS hS' x, f p ∈ edge hb hS hS' x)
    (hin : ∀ p ∈ C, f p ∈ ball (0 : ℂ) 1 ×ˢ Ioo (0 : ℝ) 1 ↔ p ∈ ball (0 : ℂ) 1 ×ˢ Ioo (0 : ℝ) 1) :
    IsUnderlying hb hS hS' C' X := by
  have hcomp : ∀ x, component C' (edge hb hS hS' x) = f '' component C (edge hb hS hS' x) := by
    intro x
    obtain ⟨p, hp, hfp⟩ := he x
    have hx := (isConnected_edge hb hS hS' x).isPreconnected
    rw [component_eq hx (edge_subset hb hS hC x) hp, component_eq hx (edge_subset hb hS hC' x) hfp,
      image_connectedComponentIn_of_invOn hf hg hm hi hm' (edge_subset hb hS hC x hp)]
  have hsub : ∀ x, component C (edge hb hS hS' x) ⊆ C := fun x =>
    subset_of_mem_pieces (component_mem_pieces (isConnected_edge hb hS hS' x)
      (edge_subset hb hS hC x))
  have hinj : ∀ {P Q}, P ⊆ C → Q ⊆ C → (f '' P = f '' Q ↔ P = Q) := fun hP hQ =>
    hi.1.injOn.image_eq_image_iff hP hQ
  have hχ : ∀ {P}, P ⊆ C → eulerCharacteristic ↥(f '' P) = eulerCharacteristic P := fun hP => by
    obtain ⟨e⟩ := nonempty_homeomorph_image hf hg hm hi hP
    exact (eulerCharacteristic_eq_of_homeomorph e).symm
  refine ⟨fun x y => ?_, fun x => ?_, fun n => ?_⟩
  · rw [hcomp, hcomp, hinj (hsub x) (hsub y), h.rel_iff]
  · rw [hcomp, hχ (hsub x), h.euler_eq]
  have himg : {P ∈ closedPieces C' | eulerCharacteristic P = 2 - 2 * (n : ℤ)} =
      image f '' {P ∈ closedPieces C | eulerCharacteristic P = 2 - 2 * (n : ℤ)} := by
    ext P
    constructor
    · rintro ⟨⟨⟨y, hy, rfl⟩, hPi⟩, hP⟩
      have h1 := image_connectedComponentIn_of_invOn hf hg hm hi hm' (hm' hy)
      rw [hi.2 hy] at h1
      have h2 := connectedComponentIn_subset C (g y)
      refine ⟨_, ⟨⟨⟨g y, hm' hy, rfl⟩, fun p hp => (hin p (h2 hp)).1 (hPi ?_)⟩, ?_⟩, h1⟩
      · exact h1 ▸ mem_image_of_mem f hp
      · rw [← hχ h2, h1, hP]
    · rintro ⟨_, ⟨⟨⟨x, hx, rfl⟩, hPi⟩, hP⟩, rfl⟩
      have h2 := connectedComponentIn_subset C x
      refine ⟨⟨⟨f x, hm hx, (image_connectedComponentIn_of_invOn hf hg hm hi hm' hx).symm⟩, ?_⟩, ?_⟩
      · rintro _ ⟨p, hp, rfl⟩
        exact (hin p (h2 hp)).2 (hPi hp)
      · rw [hχ h2, hP]
  rw [himg, InjOn.ncard_image fun P hP Q hQ => (hinj (subset_of_mem_pieces hP.1.1)
    (subset_of_mem_pieces hQ.1.1)).1, h.count_closed]

end BarNatan.Underlying

end
