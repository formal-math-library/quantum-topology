import Canon.AlgebraicTopology.Spectrum.Symmetric.CofiberSpectra
import Canon.Topology.Category.CompactlyGenerated.Pointed

/-!
# Reduced mapping cones of weak Hausdorff k-spaces

Quotients of weak Hausdorff k-spaces by collapsed closed sets, and the reduced mapping cone of a map
of weak Hausdorff k-spaces, are weak Hausdorff.
-/

namespace WeakHausdorffSpace

open Topology

universe u

variable {A : Type u} [TopologicalSpace A] [WeakHausdorffSpace.{u} A]

theorem isClosed_singleton' (x : A) : IsClosed ({x} : Set A) := by
  have h := WeakHausdorffSpace.isClosed_range (CompHaus.of PUnit.{u + 1})
    (ContinuousMap.const _ x)
  have e : Set.range (ContinuousMap.const (CompHaus.of PUnit.{u + 1}) x) = {x} := by
    ext y
    exact ⟨fun ⟨_, hy⟩ => hy.symm, fun hy => ⟨PUnit.unit, hy.symm⟩⟩
  rwa [e] at h

theorem isClosedMap_of_compact {N : Type u} [TopologicalSpace N] [CompactSpace N] [T2Space N]
    (w : C(N, A)) : IsClosedMap w := by
  intro F hF
  have : CompactSpace F := isCompact_iff_compactSpace.mp hF.isCompact
  have h := WeakHausdorffSpace.isClosed_range (CompHaus.of F)
    (w.comp ⟨Subtype.val, continuous_subtype_val⟩)
  have e : Set.range (w.comp ⟨Subtype.val, continuous_subtype_val⟩ : F → A) = w '' F := by
    ext y
    simp
  rwa [e] at h

theorem t2Space_range {N : Type u} [TopologicalSpace N] [CompactSpace N] [T2Space N]
    (w : C(N, A)) : T2Space (Set.range w) := by
  refine ⟨fun x y hxy => ?_⟩
  have hdisj : Disjoint (w ⁻¹' {x.1}) (w ⁻¹' {y.1}) := by
    rw [Set.disjoint_left]
    intro n hx hy
    exact hxy (Subtype.ext ((Set.mem_preimage.mp hx).symm.trans (Set.mem_preimage.mp hy)))
  obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := normal_separation
    ((isClosed_singleton' x.1).preimage w.continuous)
    ((isClosed_singleton' y.1).preimage w.continuous) hdisj
  have hcl := isClosedMap_of_compact w
  refine ⟨{c | c.1 ∉ w '' Uᶜ}, {c | c.1 ∉ w '' Vᶜ},
    (hcl _ hU.isClosed_compl).isOpen_compl.preimage continuous_subtype_val,
    (hcl _ hV.isClosed_compl).isOpen_compl.preimage continuous_subtype_val, ?_, ?_, ?_⟩
  · rintro ⟨n, hn, he⟩
    exact hn (hxU (Set.mem_preimage.mpr (he.trans rfl)))
  · rintro ⟨n, hn, he⟩
    exact hn (hyV (Set.mem_preimage.mpr (he.trans rfl)))
  · rw [Set.disjoint_left]
    rintro ⟨c, n, rfl⟩ hcU hcV
    by_cases hn : n ∈ U
    · by_cases hn' : n ∈ V
      · exact Set.disjoint_left.mp hUV hn hn'
      · exact hcV ⟨n, hn', rfl⟩
    · exact hcU ⟨n, hn, rfl⟩

theorem isClosed_eq' {M : Type u} [TopologicalSpace M] [CompactSpace M] [T2Space M]
    (f g : C(M, A)) : IsClosed {m | f m = g m} := by
  let w : C(M ⊕ M, A) := ⟨Sum.elim f g, f.continuous.sumElim g.continuous⟩
  have := t2Space_range w
  let f' : M → Set.range w := fun m => ⟨f m, Sum.inl m, rfl⟩
  let g' : M → Set.range w := fun m => ⟨g m, Sum.inr m, rfl⟩
  have hf' : Continuous f' := f.continuous.subtype_mk _
  have hg' : Continuous g' := g.continuous.subtype_mk _
  have e : {m | f m = g m} = {m | f' m = g' m} := by
    ext m
    exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  rw [e]
  exact isClosed_eq hf' hg'

end WeakHausdorffSpace


namespace CompactlyGeneratedCarriers

open Topology unitInterval

universe u

def testSum (A : Type u) [TopologicalSpace A] :
    (Σ i : (S : CompHaus.{u}) × C(S, A), i.1) → A :=
  fun p => p.1.2 p.2

theorem continuous_testSum (A : Type u) [TopologicalSpace A] : Continuous (testSum A) :=
  continuous_sigma fun i => i.2.continuous

theorem isQuotientMap_testSum (A : Type u) [TopologicalSpace A] [CompactlyGeneratedSpace A] :
    IsQuotientMap (testSum A) := by
  refine ⟨⟨eq_compactlyGenerated⟩, fun a => ?_⟩
  exact ⟨⟨⟨CompHaus.of PUnit.{u + 1}, ⟨fun _ => a, continuous_const⟩⟩, PUnit.unit⟩, rfl⟩

theorem compactlyGeneratedSpace_prod_unitInterval (A : Type u) [TopologicalSpace A]
    [CompactlyGeneratedSpace A] : CompactlyGeneratedSpace (A × I) := by
  refine uCompactlyGeneratedSpace_of_continuous_maps fun {Z} _ f h => ?_
  refine (isQuotientMap_testSum A).continuous_lift_prod_left ?_
  have hc : ∀ i : (S : CompHaus.{u}) × C(S, A), Continuous fun q : i.1 × I => f (i.2 q.1, q.2) :=
    fun i => h (CompHaus.of (i.1 × I)) ⟨fun q => (i.2 q.1, q.2),
      (i.2.continuous.comp continuous_fst).prodMk continuous_snd⟩
  let G : (Σ i : (S : CompHaus.{u}) × C(S, A), i.1) → C(I, Z) := fun p =>
    ⟨fun s => f (testSum A p, s), (hc p.1).comp (continuous_const.prodMk continuous_id)⟩
  have hG : Continuous G :=
    continuous_sigma fun i => (ContinuousMap.curry ⟨_, hc i⟩).continuous
  exact ContinuousMap.continuous_uncurry_of_continuous ⟨G, hG⟩

theorem compactlyGeneratedSpace_unitInterval_prod (A : Type u) [TopologicalSpace A]
    [CompactlyGeneratedSpace A] : CompactlyGeneratedSpace (I × A) := by
  have := compactlyGeneratedSpace_prod_unitInterval A
  exact uCompactlyGeneratedSpace_of_coinduced (X := A × I) continuous_swap
    (Homeomorph.prodComm A I).isQuotientMap.eq_coinduced

theorem compactlyGeneratedSpace_suspCarrier {A : Type u} [TopologicalSpace A]
    [CompactlyGeneratedSpace A] (a₀ : A) :
    CompactlyGeneratedSpace (CofiberSpectra.SuspCarrier a₀) := by
  have := compactlyGeneratedSpace_prod_unitInterval A
  exact uCompactlyGeneratedSpace_of_coinduced continuous_quot_mk rfl

theorem compactlyGeneratedSpace_mappingCone {A B : Type u} [TopologicalSpace A]
    [TopologicalSpace B] [CompactlyGeneratedSpace A] [CompactlyGeneratedSpace B] (f : C(A, B))
    (a₀ : A) : CompactlyGeneratedSpace (ContinuousMap.ReducedCone f a₀) := by
  have := compactlyGeneratedSpace_unitInterval_prod A
  have : CompactlyGeneratedSpace (I × A ⊕ B) := inferInstance
  exact uCompactlyGeneratedSpace_of_coinduced continuous_quot_mk rfl

end CompactlyGeneratedCarriers


namespace CollapseWeakHausdorff

open Topology

universe u

variable {X : Type u} [TopologicalSpace X]

omit [TopologicalSpace X] in
theorem mk_eq_mk_iff (c : X → Prop) (p q : X) :
    Quot.mk (fun p q : X => c p ∧ c q) p = Quot.mk _ q ↔ p = q ∨ (c p ∧ c q) := by
  constructor
  · intro h
    have he := Quot.eqvGen_exact h
    clear h
    induction he with
    | rel x y hxy => exact Or.inr hxy
    | refl x => exact Or.inl rfl
    | symm x y _ ih =>
      rcases ih with rfl | ⟨h1, h2⟩
      exacts [Or.inl rfl, Or.inr ⟨h2, h1⟩]
    | trans x y z _ _ ih1 ih2 =>
      rcases ih1 with rfl | ⟨h1, h2⟩
      · exact ih2
      · rcases ih2 with rfl | ⟨h3, h4⟩
        · exact Or.inr ⟨h1, h2⟩
        · exact Or.inr ⟨h1, h4⟩
  · rintro (rfl | h)
    · rfl
    · exact Quot.sound h

omit [TopologicalSpace X] in
theorem preimage_image_mk (c : X → Prop) {s : Set X} (hs : ∀ x ∈ s, ¬ c x) :
    Quot.mk (fun p q : X => c p ∧ c q) ⁻¹' (Quot.mk _ '' s) = s := by
  ext x
  refine ⟨fun ⟨y, hy, hyx⟩ => ?_, fun hx => ⟨x, hx, rfl⟩⟩
  rcases (mk_eq_mk_iff c y x).1 hyx with rfl | ⟨h, -⟩
  exacts [hy, (hs y hy h).elim]

omit [TopologicalSpace X] in
theorem preimage_image_mk_collapsed (c : X → Prop) :
    Quot.mk (fun p q : X => c p ∧ c q) ⁻¹' (Quot.mk _ '' {p | c p}) = {p | c p} := by
  ext x
  refine ⟨fun ⟨y, hy, hyx⟩ => ?_, fun hx => ⟨x, hx, rfl⟩⟩
  rcases (mk_eq_mk_iff c y x).1 hyx with rfl | ⟨-, h⟩
  exacts [hy, h]

theorem isClosed_image [WeakHausdorffSpace.{u} X] (K : CompHaus.{u}) (g : C(K, X)) {N : Set K}
    (hN : IsClosed N) : IsClosed (g '' N) := by
  have : CompactSpace N := isCompact_iff_compactSpace.mp hN.isCompact
  have h := WeakHausdorffSpace.isClosed_range (CompHaus.of N)
    ⟨fun k => g k.1, g.continuous.comp continuous_subtype_val⟩
  convert h using 1
  ext x
  exact ⟨fun ⟨k, hk, hx⟩ => ⟨⟨k, hk⟩, hx⟩, fun ⟨k, hx⟩ => ⟨k.1, k.2, hx⟩⟩

theorem t1Space [WeakHausdorffSpace.{u} X] : T1Space X := by
  refine ⟨fun x => ?_⟩
  have h := WeakHausdorffSpace.isClosed_range (CompHaus.of PUnit.{u + 1})
    ⟨fun _ => x, continuous_const⟩
  convert h using 1
  ext y
  exact ⟨fun hy => ⟨PUnit.unit, hy.symm⟩, fun ⟨_, hy⟩ => hy.symm⟩

variable (c : X → Prop)

theorem isOpenEmbedding_mk (hC : IsClosed {p | c p}) :
    IsOpenEmbedding (fun x : {p // ¬ c p} => Quot.mk (fun p q : X => c p ∧ c q) x.1) := by
  refine .of_continuous_injective_isOpenMap (continuous_quot_mk.comp continuous_subtype_val)
    (fun x y hxy => ?_) (fun V hV => ?_)
  · rcases (mk_eq_mk_iff c x.1 y.1).1 hxy with h | ⟨h, -⟩
    exacts [Subtype.ext h, (x.2 h).elim]
  · have hV' : IsOpen (Subtype.val '' V) := hC.isOpen_compl.isOpenMap_subtype_val V hV
    rw [← Set.image_image]
    refine isQuotientMap_quot_mk.isOpen_preimage.1 ?_
    rwa [preimage_image_mk c fun x hx => by obtain ⟨y, _, rfl⟩ := hx; exact y.2]

theorem isClosed_preimage_image_of_not_collapsed [WeakHausdorffSpace.{u} X]
    (hC : IsClosed {p | c p}) (K : CompHaus.{u})
    (g : C(K, Quot fun p q : X => c p ∧ c q)) {N : Set K} (hN : IsClosed N)
    (hNC : ∀ k ∈ N, g k ∉ Quot.mk _ '' {p | c p}) :
    IsClosed (Quot.mk (fun p q : X => c p ∧ c q) ⁻¹' (g '' N)) := by
  have hrep : ∀ k : N, ¬ c (Quot.out (g k.1)) := fun k h =>
    hNC k.1 k.2 ⟨_, h, Quot.out_eq _⟩
  let ℓ : N → {p // ¬ c p} := fun k => ⟨Quot.out (g k.1), hrep k⟩
  have hℓ : Continuous ℓ := by
    refine (isOpenEmbedding_mk c hC).isInducing.continuous_iff.2 ?_
    refine (g.continuous.comp continuous_subtype_val).congr fun k => ?_
    exact (Quot.out_eq _).symm
  have : CompactSpace N := isCompact_iff_compactSpace.mp hN.isCompact
  have h := WeakHausdorffSpace.isClosed_range (CompHaus.of N)
    ⟨fun k => (ℓ k).1, continuous_subtype_val.comp hℓ⟩
  convert h using 1
  ext x
  constructor
  · rintro ⟨k, hk, hx⟩
    refine ⟨⟨k, hk⟩, ?_⟩
    have hxc : ¬ c x := fun h => hNC k hk ⟨x, h, hx.symm⟩
    have he : Quot.mk (fun p q : X => c p ∧ c q) (ℓ ⟨k, hk⟩).1 = Quot.mk _ x :=
      (Quot.out_eq _).trans hx
    rcases (mk_eq_mk_iff c _ x).1 he with h | ⟨-, h⟩
    exacts [h, (hxc h).elim]
  · rintro ⟨k, rfl⟩
    exact ⟨k.1, k.2, (Quot.out_eq _).symm⟩

end CollapseWeakHausdorff

namespace CollapseWeakHausdorff

open Topology Filter unitInterval

universe u

variable {X : Type u} [TopologicalSpace X]

/-- In a weak Hausdorff space, the pairs of points of two compact Hausdorff spaces with the same
image form a closed set. -/
theorem isClosed_eq_pairs [WeakHausdorffSpace.{u} X] (K' K : CompHaus.{u}) (v : C(K', X))
    (g : C(K, X)) : IsClosed {x : K' × K | v x.1 = g x.2} := by
  have : T1Space X := t1Space
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  rintro ⟨k', k⟩ hne
  obtain ⟨N, hNnhds, hNclosed, hNsub⟩ := exists_mem_nhds_isClosed_subset
    ((isClosed_singleton.isOpen_compl.preimage g.continuous).mem_nhds
      (fun h : g k = v k' => hne h.symm))
  have hT := isClosed_image K g hNclosed
  have hvk : v k' ∉ g '' N := fun ⟨k₁, hk₁, h⟩ => hNsub hk₁ h
  have hU : v ⁻¹' (g '' N)ᶜ ∈ 𝓝 k' := (hT.isOpen_compl.preimage v.continuous).mem_nhds hvk
  exact Filter.mem_of_superset (prod_mem_nhds hU hNnhds) fun x hx heq => hx.1 ⟨x.2, hx.2, heq.symm⟩

/-- The product of a compactly generated weak Hausdorff space with the unit interval is weak
Hausdorff. -/
theorem weakHausdorffSpace_prod_unitInterval [CompactlyGeneratedSpace X]
    [WeakHausdorffSpace.{u} X] : WeakHausdorffSpace.{u} (X × I) := by
  have := CompactlyGeneratedCarriers.compactlyGeneratedSpace_prod_unitInterval X
  refine ⟨fun K g => CompactlyGeneratedSpace.isClosed' fun K' _ _ _ v hv => ?_⟩
  have h1 := isClosed_eq_pairs (CompHaus.of K') K ⟨fun k => (v k).1, hv.fst⟩
    ⟨fun k => (g k).1, g.continuous.fst⟩
  have h2 : IsClosed {x : K' × K | (v x.1).2 = (g x.2).2} :=
    isClosed_eq (hv.snd.comp continuous_fst) (g.continuous.snd.comp continuous_snd)
  convert isClosedMap_fst_of_compactSpace _ (h1.inter h2) using 1
  ext k'
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨(k', k), ⟨congrArg Prod.fst hk.symm, congrArg Prod.snd hk.symm⟩, rfl⟩
  · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
    exact ⟨x.2, (Prod.ext h1 h2).symm⟩

variable (c : X → Prop)

/-- After collapsing a closed set of a `T1` space, every point is closed. -/
theorem isClosed_singleton_mk [T1Space X] (hC : IsClosed {p | c p}) (y : X) :
    IsClosed ({Quot.mk _ y} : Set (Quot fun p q : X => c p ∧ c q)) := by
  refine isQuotientMap_quot_mk.isClosed_preimage.1 ?_
  by_cases hy : c y
  · convert hC using 1
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, mk_eq_mk_iff]
    exact ⟨fun h => h.elim (fun h => h ▸ hy) And.left, fun h => Or.inr ⟨h, hy⟩⟩
  · convert (isClosed_singleton : IsClosed {y}) using 1
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, mk_eq_mk_iff]
    exact ⟨fun h => h.elim id fun h => (hy h.2).elim, Or.inl⟩

/-- After collapsing a closed set of a weak Hausdorff space, the pairs of points of two compact
Hausdorff spaces, one mapping to the space and one to the quotient, with the same class form a
closed set. -/
theorem isClosed_mk_eq_pairs [WeakHausdorffSpace.{u} X] (hC : IsClosed {p | c p})
    (K' K : CompHaus.{u}) (v : C(K', X)) (g : C(K, Quot fun p q : X => c p ∧ c q)) :
    IsClosed {x : K' × K | Quot.mk _ (v x.1) = g x.2} := by
  have : T1Space X := t1Space
  have hE : IsClosed (Quot.mk (fun p q : X => c p ∧ c q) '' {p | c p}) :=
    isQuotientMap_quot_mk.isClosed_preimage.1 (by rw [preimage_image_mk_collapsed]; exact hC)
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  rintro ⟨k', k⟩ hne
  have hne' : Quot.mk _ (v k') ≠ g k := hne
  by_cases hk : g k ∈ Quot.mk (fun p q : X => c p ∧ c q) '' {p | c p}
  · have hvk : ¬ c (v k') := by
      intro h
      obtain ⟨y, hy, hyk⟩ := hk
      exact hne' (Quot.sound ⟨h, hy⟩ |>.trans hyk)
    obtain ⟨N', hN'nhds, hN'closed, hN'sub⟩ := exists_mem_nhds_isClosed_subset
      ((hC.isOpen_compl.preimage v.continuous).mem_nhds hvk)
    have hT' := isClosed_image K' v hN'closed
    have hT'C : ∀ x ∈ v '' N', ¬ c x := by
      rintro _ ⟨y, hy, rfl⟩
      exact hN'sub hy
    have hπT' : IsClosed (Quot.mk (fun p q : X => c p ∧ c q) '' (v '' N')) :=
      isQuotientMap_quot_mk.isClosed_preimage.1 (by rw [preimage_image_mk c hT'C]; exact hT')
    have hgk : g k ∉ Quot.mk (fun p q : X => c p ∧ c q) '' (v '' N') := by
      rintro ⟨x, hx, hxk⟩
      obtain ⟨y, hy, hyk⟩ := hk
      rcases (mk_eq_mk_iff c x y).1 (hxk.trans hyk.symm) with rfl | ⟨h, -⟩
      exacts [hT'C _ hx hy, hT'C _ hx h]
    have hV : g ⁻¹' (Quot.mk (fun p q : X => c p ∧ c q) '' (v '' N'))ᶜ ∈ 𝓝 k :=
      (hπT'.isOpen_compl.preimage g.continuous).mem_nhds hgk
    exact Filter.mem_of_superset (prod_mem_nhds hN'nhds hV) fun x hx heq =>
      hx.2 ⟨v x.1, ⟨x.1, hx.1, rfl⟩, heq⟩
  · have hO : IsOpen ((Quot.mk (fun p q : X => c p ∧ c q) '' {p | c p})ᶜ ∩
        {Quot.mk _ (v k')}ᶜ) :=
      hE.isOpen_compl.inter (isClosed_singleton_mk c hC _).isOpen_compl
    obtain ⟨N, hNnhds, hNclosed, hNsub⟩ := exists_mem_nhds_isClosed_subset
      ((hO.preimage g.continuous).mem_nhds ⟨hk, fun h : g k = _ => hne' h.symm⟩)
    have hT := isClosed_preimage_image_of_not_collapsed c hC K g hNclosed
      fun k hk => (hNsub hk).1
    have hvk : v k' ∉ Quot.mk (fun p q : X => c p ∧ c q) ⁻¹' (g '' N) := by
      rintro ⟨k₁, hk₁, h⟩
      exact (hNsub hk₁).2 h
    have hU : v ⁻¹' (Quot.mk (fun p q : X => c p ∧ c q) ⁻¹' (g '' N))ᶜ ∈ 𝓝 k' :=
      (hT.isOpen_compl.preimage v.continuous).mem_nhds hvk
    exact Filter.mem_of_superset (prod_mem_nhds hU hNnhds) fun x hx heq =>
      hx.1 ⟨x.2, hx.2, heq.symm⟩

/-- Collapsing a closed set of a compactly generated weak Hausdorff space to a point gives a
weak Hausdorff space. -/
theorem weakHausdorffSpace_collapse [CompactlyGeneratedSpace X] [WeakHausdorffSpace.{u} X]
    (hC : IsClosed {p | c p}) : WeakHausdorffSpace.{u} (Quot fun p q : X => c p ∧ c q) := by
  refine ⟨fun K g => isQuotientMap_quot_mk.isClosed_preimage.1 ?_⟩
  refine CompactlyGeneratedSpace.isClosed' fun K' _ _ _ v hv => ?_
  have hP := isClosed_mk_eq_pairs c hC (CompHaus.of K') K ⟨v, hv⟩ g
  convert isClosedMap_fst_of_compactSpace _ hP using 1
  ext k'
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨(k', k), hk.symm, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x.2, hx.symm⟩

end CollapseWeakHausdorff

namespace SuspensionCarrierCGWH

open Topology unitInterval

universe u

/-- The collapsed set of the suspension is closed in `A × I` when points of `A` are closed. -/
theorem isClosed_suspensionCollapsed {A : Type u} [TopologicalSpace A] [T1Space A] (a₀ : A) :
    IsClosed {p : A × I | PointedTopCat.SuspensionCollapsed a₀ p} :=
  (isClosed_singleton.preimage continuous_fst).union
    ((isClosed_singleton.preimage continuous_snd).union
      (isClosed_singleton.preimage continuous_snd))

/-- The suspension carrier of a compactly generated weak Hausdorff space is weak Hausdorff. -/
theorem weakHausdorffSpace_suspCarrier {A : Type u} [TopologicalSpace A]
    [CompactlyGeneratedSpace A] [WeakHausdorffSpace.{u} A] (a₀ : A) :
    WeakHausdorffSpace.{u} (CofiberSpectra.SuspCarrier a₀) := by
  have : T1Space A := CollapseWeakHausdorff.t1Space
  have := CompactlyGeneratedCarriers.compactlyGeneratedSpace_prod_unitInterval A
  have := CollapseWeakHausdorff.weakHausdorffSpace_prod_unitInterval (X := A)
  exact CollapseWeakHausdorff.weakHausdorffSpace_collapse _ (isClosed_suspensionCollapsed a₀)

/-- The suspension carrier of a compactly generated weak Hausdorff space is compactly generated
and weak Hausdorff. -/
theorem suspCarrier_cgwh {A : Type u} [TopologicalSpace A] [CompactlyGeneratedSpace A]
    [WeakHausdorffSpace.{u} A] (a₀ : A) :
    CompactlyGeneratedSpace (CofiberSpectra.SuspCarrier a₀) ∧
      WeakHausdorffSpace.{u} (CofiberSpectra.SuspCarrier a₀) :=
  ⟨CompactlyGeneratedCarriers.compactlyGeneratedSpace_suspCarrier a₀,
    weakHausdorffSpace_suspCarrier a₀⟩

end SuspensionCarrierCGWH

namespace QuotientWeakHausdorff

open Topology Filter unitInterval

universe u

variable {Y : Type u} [TopologicalSpace Y]

/-- A quotient of a compactly generated space in which the class set of every compact image is
closed is weak Hausdorff. -/
theorem weakHausdorffSpace_quot [CompactlyGeneratedSpace Y] (r : Y → Y → Prop)
    (H : ∀ (K' : CompHaus.{u}) (v : C(K', Y)) (N : Set K'), IsClosed N →
      IsClosed (Quot.mk r ⁻¹' (Quot.mk r '' (v '' N)))) :
    WeakHausdorffSpace.{u} (Quot r) := by
  have hcl : ∀ (K' : CompHaus.{u}) (v : C(K', Y)) (N : Set K'), IsClosed N →
      IsClosed (Quot.mk r '' (v '' N)) := fun K' v N hN =>
    isQuotientMap_quot_mk.isClosed_preimage.1 (H K' v N hN)
  have hpt : ∀ q : Quot r, IsClosed (Quot.mk r ⁻¹' {q}) := by
    intro q
    obtain ⟨y, rfl⟩ := Quot.exists_rep q
    have h := H (CompHaus.of PUnit.{u + 1}) ⟨fun _ => y, continuous_const⟩ Set.univ isClosed_univ
    convert h using 2
    ext q'
    simp
  have hP : ∀ (K' K : CompHaus.{u}) (v : C(K', Y)) (g : C(K, Quot r)),
      IsClosed {x : K' × K | Quot.mk r (v x.1) = g x.2} := by
    intro K' K v g
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    rintro ⟨k', k⟩ hne
    have hne' : Quot.mk r (v k') ≠ g k := hne
    obtain ⟨N', hN'nhds, hN'closed, hN'sub⟩ := exists_mem_nhds_isClosed_subset
      (((hpt (g k)).isOpen_compl.preimage v.continuous).mem_nhds hne')
    have hgk : g k ∉ Quot.mk r '' (v '' N') := by
      rintro ⟨_, ⟨k₁, hk₁, rfl⟩, h⟩
      exact hN'sub hk₁ h
    have hV : g ⁻¹' (Quot.mk r '' (v '' N'))ᶜ ∈ 𝓝 k :=
      ((hcl K' v N' hN'closed).isOpen_compl.preimage g.continuous).mem_nhds hgk
    exact Filter.mem_of_superset (prod_mem_nhds hN'nhds hV) fun x hx heq =>
      hx.2 ⟨v x.1, ⟨x.1, hx.1, rfl⟩, heq⟩
  refine ⟨fun K g => isQuotientMap_quot_mk.isClosed_preimage.1 ?_⟩
  refine CompactlyGeneratedSpace.isClosed' fun K' _ _ _ v hv => ?_
  convert isClosedMap_fst_of_compactSpace _ (hP (CompHaus.of K') K ⟨v, hv⟩ g) using 1
  ext k'
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨(k', k), hk.symm, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x.2, hx.symm⟩

/-- The product of the unit interval with a compactly generated weak Hausdorff space is weak
Hausdorff. -/
theorem weakHausdorffSpace_unitInterval_prod {A : Type u} [TopologicalSpace A]
    [CompactlyGeneratedSpace A] [WeakHausdorffSpace.{u} A] : WeakHausdorffSpace.{u} (I × A) := by
  have := CompactlyGeneratedCarriers.compactlyGeneratedSpace_unitInterval_prod A
  refine ⟨fun K g => CompactlyGeneratedSpace.isClosed' fun K' _ _ _ v hv => ?_⟩
  have h1 := CollapseWeakHausdorff.isClosed_eq_pairs (CompHaus.of K') K
    ⟨fun k => (v k).2, hv.snd⟩ ⟨fun k => (g k).2, g.continuous.snd⟩
  have h2 : IsClosed {x : K' × K | (v x.1).1 = (g x.2).1} :=
    isClosed_eq (hv.fst.comp continuous_fst) (g.continuous.fst.comp continuous_snd)
  convert isClosedMap_fst_of_compactSpace _ (h2.inter h1) using 1
  ext k'
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨(k', k), ⟨congrArg Prod.fst hk.symm, congrArg Prod.snd hk.symm⟩, rfl⟩
  · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
    exact ⟨x.2, (Prod.ext h1 h2).symm⟩

end QuotientWeakHausdorff

namespace MappingConeClasses

open unitInterval

universe u

variable {A B : Type u} [TopologicalSpace A] [TopologicalSpace B]

open Classical in
/-- The normal form of a point of `I × A ⊕ B` in the mapping cone of `f`. -/
noncomputable def normal (f : C(A, B)) (a₀ : A) : I × A ⊕ B → I × A ⊕ B
  | .inl (t, a) => if t = 0 ∨ a = a₀ then .inr (f a₀) else if t = 1 then .inr (f a) else .inl (t, a)
  | .inr b => .inr b

/-- A point has the class of its normal form. -/
theorem mk_normal (f : C(A, B)) (a₀ : A) (y : I × A ⊕ B) :
    (Quot.mk (ContinuousMap.ReducedConeRel f a₀) (normal f a₀ y) : ContinuousMap.ReducedCone f a₀)
      = Quot.mk _ y := by
  rcases y with ⟨t, a⟩ | b
  · simp only [normal]
    split_ifs with h1 h2
    · refine (Quot.sound (r := ContinuousMap.ReducedConeRel f a₀) (a := .inl (t, a))
        (b := .inr (f a₀)) ?_).symm
      exact h1.elim (fun h => Or.inl ⟨h, rfl⟩) fun h => Or.inr (Or.inl ⟨h, rfl⟩)
    · refine (Quot.sound (r := ContinuousMap.ReducedConeRel f a₀) (a := .inl (t, a))
        (b := .inr (f a)) ?_).symm
      exact Or.inr (Or.inr ⟨h2, rfl⟩)
    · rfl
  · rfl

/-- Related points have the same normal form. -/
theorem normal_eq_of_rel (f : C(A, B)) (a₀ : A) (y y' : I × A ⊕ B)
    (h : ContinuousMap.ReducedConeRel f a₀ y y') : normal f a₀ y = normal f a₀ y' := by
  rcases y with ⟨t, a⟩ | b <;> rcases y' with ⟨t', a'⟩ | b'
  all_goals try exact h.elim
  simp only [normal]
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp
  · simp
  · split_ifs with h1 h2
    · rcases h1 with h1 | rfl
      · exact absurd h1 one_ne_zero
      · rfl
    · rfl
    · exact absurd rfl h2

/-- Two points have the same class in the mapping cone exactly when their normal forms
agree. -/
theorem mk_eq_mk_iff (f : C(A, B)) (a₀ : A) (y y' : I × A ⊕ B) :
    (Quot.mk (ContinuousMap.ReducedConeRel f a₀) y : ContinuousMap.ReducedCone f a₀) =
      Quot.mk _ y' ↔ normal f a₀ y = normal f a₀ y' := by
  constructor
  · intro h
    exact congrArg (Quot.lift (normal f a₀) (normal_eq_of_rel f a₀)) h
  · intro h
    rw [← mk_normal f a₀ y, h, mk_normal]

/-- A normal form that is a point `t ∧ a` is the point itself. -/
theorem normal_eq_inl (f : C(A, B)) (a₀ : A) (y : I × A ⊕ B) (p : I × A)
    (h : normal f a₀ y = .inl p) : y = .inl p := by
  rcases y with ⟨t, a⟩ | b
  · simp only [normal] at h
    split_ifs at h
    exact h
  · exact (Sum.inr_ne_inl h).elim

/-- The full preimage of the class set of a set `S` is `S` together with the points whose normal
form lies in `B` and is the normal form of a point of `S`. -/
theorem preimage_image_mk (f : C(A, B)) (a₀ : A) (S : Set (I × A ⊕ B)) :
    Quot.mk (ContinuousMap.ReducedConeRel f a₀) ⁻¹'
        (Quot.mk (ContinuousMap.ReducedConeRel f a₀) '' S) =
      S ∪ normal f a₀ ⁻¹' (Sum.inr '' {b | ∃ s ∈ S, normal f a₀ s = .inr b}) := by
  ext y
  constructor
  · rintro ⟨s, hs, hsy⟩
    rw [mk_eq_mk_iff] at hsy
    rcases hny : normal f a₀ y with p | b
    · rw [hny] at hsy
      rw [normal_eq_inl f a₀ y p hny, ← normal_eq_inl f a₀ s p hsy]
      exact Or.inl hs
    · rw [hny] at hsy
      exact Or.inr ⟨b, ⟨s, hs, hsy⟩, hny.symm⟩
  · rintro (hy | ⟨b, ⟨s, hs, hsb⟩, hyb⟩)
    · exact ⟨y, hy, rfl⟩
    · exact ⟨s, hs, (mk_eq_mk_iff f a₀ s y).2 (hsb.trans hyb)⟩

end MappingConeClasses

namespace MappingConeClasses

open Topology unitInterval

universe u

variable {A B : Type u} [TopologicalSpace A] [TopologicalSpace B]

/-- The image of a closed set under the left inclusion is closed. -/
theorem isClosed_image_inl {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {s : Set X}
    (hs : IsClosed s) : IsClosed (Sum.inl '' s : Set (X ⊕ Y)) := by
  refine isClosed_sum_iff.2 ⟨?_, ?_⟩
  · rwa [Set.preimage_image_eq _ Sum.inl_injective]
  · convert isClosed_empty
    ext y
    simp

/-- The map `I × A ⊕ B → B` sending `t ∧ a` to `f a` and `b` to `b`. -/
def toB (f : C(A, B)) : C(I × A ⊕ B, B) :=
  ⟨Sum.elim (fun p => f p.2) id, (f.continuous.comp continuous_snd).sumElim continuous_id⟩

/-- The map `I × A ⊕ B → I × A` that is the identity on `I × A` and constant at `(0, a₀)` on
`B`. -/
def toIA (a₀ : A) : C(I × A ⊕ B, I × A) :=
  ⟨Sum.elim id fun _ => (0, a₀), continuous_id.sumElim continuous_const⟩

variable [CompactlyGeneratedSpace A] [WeakHausdorffSpace.{u} A] [WeakHausdorffSpace.{u} B]

/-- A compact image in `I × A ⊕ B` is closed. -/
theorem isClosed_image_sum (a₀ : A) (f : C(A, B)) (K' : CompHaus.{u}) (v : C(K', I × A ⊕ B))
    {N : Set K'} (hN : IsClosed N) : IsClosed (v '' N) := by
  have := QuotientWeakHausdorff.weakHausdorffSpace_unitInterval_prod (A := A)
  refine isClosed_sum_iff.2 ⟨?_, ?_⟩
  · have h := CollapseWeakHausdorff.isClosed_image K' ((toIA (B := B) a₀).comp v)
      (hN.inter (isClosed_range_inl.preimage v.continuous))
    convert h using 1
    ext p
    constructor
    · rintro ⟨k, hk, hkp⟩
      exact ⟨k, ⟨hk, p, hkp.symm⟩, by simp [toIA, hkp]⟩
    · rintro ⟨k, ⟨hk, q, hq⟩, rfl⟩
      exact ⟨k, hk, by simp [toIA, ← hq]⟩
  · have h := CollapseWeakHausdorff.isClosed_image K' ((toB f).comp v)
      (hN.inter (isClosed_range_inr.preimage v.continuous))
    convert h using 1
    ext b
    constructor
    · rintro ⟨k, hk, hkb⟩
      exact ⟨k, ⟨hk, b, hkb.symm⟩, by simp [toB, hkb]⟩
    · rintro ⟨k, ⟨hk, q, hq⟩, rfl⟩
      exact ⟨k, hk, by simp [toB, ← hq]⟩

omit [CompactlyGeneratedSpace A] [WeakHausdorffSpace.{u} A] in
/-- The normal forms in `B` of the points of a compact image form a closed set. -/
theorem isClosed_normalB (a₀ : A) (f : C(A, B)) (K' : CompHaus.{u}) (v : C(K', I × A ⊕ B))
    {N : Set K'} (hN : IsClosed N) :
    IsClosed {b | ∃ s ∈ v '' N, normal f a₀ s = .inr b} := by
  have : T1Space B := CollapseWeakHausdorff.t1Space
  have h1 : IsClosed ((toB f).comp v '' (N ∩ v ⁻¹' Set.range Sum.inr)) :=
    CollapseWeakHausdorff.isClosed_image K' _ (hN.inter (isClosed_range_inr.preimage v.continuous))
  have hT1 : IsClosed (Sum.inl '' {p : I × A | p.1 = 1} : Set (I × A ⊕ B)) :=
    isClosed_image_inl (isClosed_eq continuous_fst continuous_const)
  have h2 : IsClosed ((toB f).comp v '' (N ∩ v ⁻¹' (Sum.inl '' {p : I × A | p.1 = 1}))) :=
    CollapseWeakHausdorff.isClosed_image K' _ (hN.inter (hT1.preimage v.continuous))
  have h0 : IsClosed {b | b = f a₀ ∧ ∃ s ∈ v '' N,
      s ∈ (Sum.inl '' {p : I × A | p.1 = 0 ∨ p.2 = a₀} : Set (I × A ⊕ B))} :=
    Set.Subsingleton.isClosed fun b hb b' hb' => hb.1.trans hb'.1.symm
  convert (h1.union h2).union h0 using 1
  ext b
  constructor
  · rintro ⟨s, ⟨k, hk, rfl⟩, hs⟩
    rcases hv : v k with ⟨t, a⟩ | b'
    · rw [hv] at hs
      simp only [normal] at hs
      split_ifs at hs with hc h1'
      · exact Or.inr ⟨(Sum.inr_injective hs).symm, v k, ⟨k, hk, rfl⟩, (t, a), hc, hv.symm⟩
      · refine Or.inl (Or.inr ⟨k, ⟨hk, (t, a), h1', hv.symm⟩, ?_⟩)
        simp [toB, hv, Sum.inr_injective hs]
    · rw [hv] at hs
      refine Or.inl (Or.inl ⟨k, ⟨hk, b', hv.symm⟩, ?_⟩)
      simp [toB, hv, Sum.inr_injective hs]
  · rintro ((⟨k, ⟨hk, b', hb'⟩, rfl⟩ | ⟨k, ⟨hk, ⟨t, a⟩, ht, hta⟩, rfl⟩) |
      ⟨rfl, s, hs, ⟨t, a⟩, hc, rfl⟩)
    · exact ⟨v k, ⟨k, hk, rfl⟩, by simp [toB, ← hb', normal]⟩
    · refine ⟨v k, ⟨k, hk, rfl⟩, ?_⟩
      simp only [Set.mem_ofPred_eq] at ht
      subst ht
      have hvk : ((toB f).comp v) k = f a := by simp [toB, ← hta]
      rw [hvk, ← hta]
      simp only [normal]
      split_ifs with hc
      · rcases hc with hc | rfl
        · exact absurd hc one_ne_zero
        · rfl
      · rfl
    · refine ⟨_, hs, ?_⟩
      simp only [normal]
      rw [if_pos (show t = 0 ∨ a = a₀ from hc)]

omit [CompactlyGeneratedSpace A] [WeakHausdorffSpace.{u} B] in
/-- The points whose normal form is a point of a closed set of `B` form a closed set. -/
theorem isClosed_normal_preimage (a₀ : A) (f : C(A, B)) {C : Set B} (hC : IsClosed C) :
    IsClosed (normal f a₀ ⁻¹' (Sum.inr '' C)) := by
  have : T1Space A := CollapseWeakHausdorff.t1Space
  refine isClosed_sum_iff.2 ⟨?_, ?_⟩
  · have hcl : IsClosed (({p : I × A | p.1 = 0} ∪ {p | p.2 = a₀}) ∩ {_p | f a₀ ∈ C} ∪
        ({p : I × A | p.1 = 1} ∩ (fun p : I × A => f p.2) ⁻¹' C)) :=
      (((isClosed_eq continuous_fst continuous_const).union
        (isClosed_singleton.preimage continuous_snd : IsClosed {p : I × A | p.2 = a₀})).inter
          isClosed_const).union
        ((isClosed_eq continuous_fst continuous_const).inter
          (hC.preimage (f.continuous.comp continuous_snd)))
    convert hcl using 1
    ext ⟨t, a⟩
    simp only [Set.mem_preimage, normal, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
    split_ifs with hc h1
    · rw [Sum.inr_injective.mem_set_image]
      constructor
      · exact fun h => Or.inl ⟨hc, h⟩
      · rintro (⟨-, h⟩ | ⟨rfl, h⟩)
        · exact h
        · rcases hc with hc | rfl
          · exact absurd hc one_ne_zero
          · exact h
    · rw [Sum.inr_injective.mem_set_image]
      constructor
      · exact fun h => Or.inr ⟨h1, h⟩
      · rintro (⟨hc', -⟩ | ⟨-, h⟩)
        · exact absurd hc' hc
        · exact h
    · constructor
      · rintro ⟨_, _, h⟩
        exact (Sum.inr_ne_inl h).elim
      · rintro (⟨hc', -⟩ | ⟨h1', -⟩)
        · exact absurd hc' hc
        · exact absurd h1' h1
  · convert hC using 1
    ext b
    simp [normal]

/-- The mapping cone of a map of compactly generated weak Hausdorff spaces is weak
Hausdorff. -/
theorem weakHausdorffSpace_mappingCone [CompactlyGeneratedSpace B] (f : C(A, B)) (a₀ : A) :
    WeakHausdorffSpace.{u} (ContinuousMap.ReducedCone f a₀) := by
  have := CompactlyGeneratedCarriers.compactlyGeneratedSpace_unitInterval_prod A
  have : CompactlyGeneratedSpace (I × A ⊕ B) := inferInstance
  refine QuotientWeakHausdorff.weakHausdorffSpace_quot _ fun K' v N hN => ?_
  rw [preimage_image_mk]
  exact (isClosed_image_sum a₀ f K' v hN).union
    (isClosed_normal_preimage a₀ f (isClosed_normalB a₀ f K' v hN))

end MappingConeClasses
