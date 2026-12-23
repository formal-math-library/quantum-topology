/-
Tests for the count of isolated solutions over a cobordism, the chain map that it gives and the
map that a cobordism induces on singular instanton homology.
-/
import Canon.InstantonFloer.Cobordism.Sanity
import Canon.InstantonFloer.CobordismMap
import Canon.InstantonFloer.CobordismSign.Sanity
import Canon.InstantonFloer.Natural.Sanity
import Canon.Lemmas.InstantonFloer.ComplexOrientation
import Canon.Lemmas.InstantonFloer.HopfOrthogonal
import Canon.Lemmas.FurtherNotions.HopfInstanton.BaseSigns
import Canon.Lemmas.FurtherNotions.InstantonSigns.EndOrientations
import Canon.Lemmas.FurtherProofs.SingularCobordism.GenericEnds
import Canon.Lemmas.FurtherProofs.SingularDetection.Unknot
import Canon.Lemmas.FurtherProofs.SingularForms.KeptCriticalPoints
import Canon.Lemmas.FurtherProofs.SingularSigns.BaseFramings
import Canon.Lemmas.FurtherProofs.SingularSigns.ChainMap
import Canon.Lemmas.FurtherProofs.SingularSigns.ProductMap
import Canon.Lemmas.InstantonFloer.BumpedModel
import Canon.Lemmas.FurtherProofs.SingularCube.PairOrbifold

/-!
# Tests for `SingularInstanton.cobordismChainMap` and `SingularInstanton.cobordismMap`

* The count: finitely many points that carry a chain give the sum of its images; three points with
  the signs `1, -1, -1` give minus the generator; an image of infinitely many points is left out.
* Induced maps: the class of a cycle goes to the class of its image; the identity induces the
  identity, composites induce composites and chain homotopic homomorphisms induce one map;
  `x ↦ 4 x` on a complex with homology `ℤ/3` induces the identity of a non-zero group, and a
  homomorphism that does not commute with the boundary gives zero.
* Closed components: product cobordisms have none; a closed surface in one slice beside a cylinder
  is the union of the closed components.  Near these there are other bundle data.
* The I-orientation of an almost complex structure: it is one of the two and carries the
  orientation of the incoming base point to that of the outgoing one; with the other orientation of
  a base point it is the other one.  Over the product cobordism of the Hopf link, where the operator
  is invertible, it is the canonical orientation of this operator.
* The chain map: the formula `m = ∑ ∑ ε[A]`; zero without isolated solutions; reversing the
  orientation of one base point reverses it.  It commutes with the differentials when the surface
  has no closed component, the perturbations are tame and the model is flat near the surface.
  So every cobordism of a cube of resolutions induces the map of homology of its chain map.
* The map of a cobordism: when `m` is a chain map it is the one map that carries the class of
  a cycle to the class of its image; chain homotopic chain maps give one map, and a chain homotopy
  from `m` to a composite `m' ∘ m''` gives the composition law.
* The perturbation term of the data is the one of any 2-forms that represent the derivatives of
  the four perturbations, so no choice enters the map.
* The product cobordism of a link with an arc induces the identity or its negative.  On it, for
  auxiliary data without perturbation, a flat model is a solution.
* The Hopf link has auxiliary data whose product cobordism is regular.  Its chain map is not zero,
  and its map is an automorphism of an infinite cyclic group.
-/

noncomputable section

namespace SingularInstanton

namespace CobordismMapSanity

open scoped Quaternion ContDiff Topology
open Metric
open NaturalSanity (OrientedCritical chainOf)

/-! ### The count -/

section Count

variable {P Q X : Type} {R₁ : AddSubgroup (P →₀ ℤ)} {R₀ : AddSubgroup (Q →₀ ℤ)}
  (N : P → Q → X → ℤ → Prop)

/-- The point `x` carries the class `c` to the class `z`: up to one sign of both these are the
classes of `p` and `σ q` for generators between which `x` has the sign `σ`. -/
def Carries (x : X) (c : (P →₀ ℤ) ⧸ R₁) (z : (Q →₀ ℤ) ⧸ R₀) : Prop :=
  ∃ (ε : ℤˣ) (p : P) (q : Q) (σ : ℤ), N p q x σ ∧
    c = (ε : ℤ) • (QuotientAddGroup.mk (Finsupp.single p 1) : (P →₀ ℤ) ⧸ R₁) ∧
    z = ((ε : ℤ) * σ) • (QuotientAddGroup.mk (Finsupp.single q 1) : (Q →₀ ℤ) ⧸ R₀)

/-- **The sum over the points.**  When finitely many points `x i` carry the class `c`, each to one
class `z i`, the sum of its images is `∑ᵢ z i`: equal images are added as often as they occur. -/
theorem signedSum_eq_sum {c : (P →₀ ℤ) ⧸ R₁} {k : ℕ} (x : Fin k → X)
    (z : Fin k → (Q →₀ ℤ) ⧸ R₀) (hx : Function.Injective x)
    (h : ∀ y z', Carries N y c z' ↔ ∃ i, y = x i ∧ z' = z i) : signedSum N c = ∑ i, z i := by
  classical
  have hcount : ∀ w, signedCount N c w = (Finset.univ.filter fun i => z i = w).card := by
    intro w
    rw [signedCount, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    refine (Nat.card_eq_of_bijective (fun i => ⟨x i.1, (h _ _).2 ⟨i.1, rfl, i.2.symm⟩⟩)
      ⟨fun i i' e => Subtype.ext (hx (congrArg Subtype.val e)), ?_⟩).symm
    rintro ⟨y, hy⟩
    obtain ⟨i, rfl, rfl⟩ := (h y w).1 hy
    exact ⟨⟨i, rfl⟩, rfl⟩
  rw [signedSum, finsum_eq_sum_of_support_subset _ (s := Finset.univ.image z) ?_]
  · simp only [hcount]
    rw [← Finset.sum_fiberwise_of_maps_to (g := z) fun i _ => Finset.mem_image_of_mem z
      (Finset.mem_univ i)]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← Finset.sum_const]
    exact Finset.sum_congr rfl fun i hi => ((Finset.mem_filter.1 hi).2).symm
  · intro w hw
    by_contra hne
    refine hw ?_
    change signedCount N c w • w = 0
    rw [hcount, Finset.card_eq_zero.2, zero_nsmul]
    exact Finset.filter_eq_empty_iff.2 fun i _ e =>
      hne (Finset.mem_coe.2 (Finset.mem_image.2 ⟨i, Finset.mem_univ i, e⟩))

/-- Relations that carry a class to the same classes give one sum. -/
theorem signedSum_congr {N' : P → Q → X → ℤ → Prop} {c : (P →₀ ℤ) ⧸ R₁}
    (h : ∀ x (z : (Q →₀ ℤ) ⧸ R₀), Carries N' x c z ↔ Carries N x c z) :
    (signedSum N' c : (Q →₀ ℤ) ⧸ R₀) = signedSum N c :=
  finsum_congr fun z => congrArg (· • z) (Nat.card_congr (Equiv.subtypeEquivRight fun x => h x z))

/-- Relations that carry a class to opposite classes give opposite sums. -/
theorem signedSum_eq_neg {N' : P → Q → X → ℤ → Prop} {c : (P →₀ ℤ) ⧸ R₁}
    (h : ∀ x (z : (Q →₀ ℤ) ⧸ R₀), Carries N' x c (-z) ↔ Carries N x c z) :
    (signedSum N' c : (Q →₀ ℤ) ⧸ R₀) = -signedSum N c := by
  unfold signedSum
  rw [← finsum_neg_distrib]
  refine finsum_eq_of_bijective Neg.neg neg_involutive.bijective fun z => ?_
  have e : signedCount N' c z = signedCount N c (-z) :=
    Nat.card_congr (Equiv.subtypeEquivRight fun x => by have := h x (-z); rwa [neg_neg] at this)
  rw [e, neg_nsmul, neg_neg]

/-- In the free group on one generator only the sign `1` keeps the generator. -/
theorem zsmul_generator_injective (k l : ℤ)
    (h : k • (QuotientAddGroup.mk (Finsupp.single () 1) :
      (Unit →₀ ℤ) ⧸ (⊥ : AddSubgroup (Unit →₀ ℤ))) =
        l • QuotientAddGroup.mk (Finsupp.single () 1)) : k = l := by
  rw [← QuotientAddGroup.mk_zsmul, ← QuotientAddGroup.mk_zsmul] at h
  simpa using congrArg (fun x : Unit →₀ ℤ => x ())
    ((QuotientAddGroup.quotientBot (G := Unit →₀ ℤ)).symm.injective.eq_iff.1 h)

/-- **Signs are counted.**  Three points between two generators of free groups, one with the sign
`1` and two with the sign `-1`: the sum of the images of the generator is minus the generator. -/
theorem signedSum_three_points :
    (signedSum (R₁ := ⊥) (R₀ := ⊥) (fun (_ _ : Unit) (x : Fin 3) σ => σ = ![1, -1, -1] x)
        (QuotientAddGroup.mk (Finsupp.single () 1)) : (Unit →₀ ℤ) ⧸ (⊥ : AddSubgroup (Unit →₀ ℤ))) =
      -QuotientAddGroup.mk (Finsupp.single () 1) := by
  rw [signedSum_eq_sum _ id
    (fun i => ![(1 : ℤ), -1, -1] i • QuotientAddGroup.mk (Finsupp.single () 1))
    Function.injective_id fun y z => ?_]
  · simp [Fin.sum_univ_three]
  · constructor
    · rintro ⟨ε, ⟨⟩, ⟨⟩, σ, rfl, hc, hz⟩
      have hε : (ε : ℤ) = 1 := zsmul_generator_injective _ _ (by rw [one_zsmul]; exact hc.symm)
      exact ⟨y, rfl, by rwa [hε, one_mul] at hz⟩
    · rintro ⟨i, rfl, rfl⟩
      exact ⟨1, (), (), _, rfl, (one_zsmul _).symm, by rw [Units.val_one, one_mul]⟩

/-- An image that infinitely many points give is left out of the sum. -/
theorem signedSum_infinite :
    (signedSum (R₁ := ⊥) (R₀ := ⊥) (fun (_ _ : Unit) (_ : ℕ) σ => σ = 1)
        (QuotientAddGroup.mk (Finsupp.single () 1)) :
      (Unit →₀ ℤ) ⧸ (⊥ : AddSubgroup (Unit →₀ ℤ))) = 0 := by
  refine finsum_eq_zero_of_forall_eq_zero fun z => ?_
  have h : ∀ x : ℕ, Carries (R₁ := ⊥) (R₀ := ⊥) (fun (_ _ : Unit) (_ : ℕ) σ => σ = 1) x
      (QuotientAddGroup.mk (Finsupp.single () 1)) z ↔
        Carries (R₁ := ⊥) (R₀ := ⊥) (fun (_ _ : Unit) (_ : ℕ) σ => σ = 1) 0
          (QuotientAddGroup.mk (Finsupp.single () 1)) z := fun x => Iff.rfl
  change Nat.card {x : ℕ // Carries (R₁ := ⊥) (R₀ := ⊥) (fun (_ _ : Unit) (_ : ℕ) σ => σ = 1) x
    (QuotientAddGroup.mk (Finsupp.single () 1)) z} • z = 0
  simp only [h]
  by_cases hz : Carries (R₁ := ⊥) (R₀ := ⊥) (fun (_ _ : Unit) (_ : ℕ) σ => σ = 1) 0
      (QuotientAddGroup.mk (Finsupp.single () 1)) z <;> simp [hz]

end Count

/-! ### Induced maps -/

section Induced

variable {C₂ C₁ C₀ : Type} [AddCommGroup C₂] [AddCommGroup C₁] [AddCommGroup C₀]
  {D₂ : C₂ →+ C₂} {D₁ : C₁ →+ C₁} {D₀ : C₀ →+ C₀}

/-- The induced map of a chain homomorphism is its map of cycles, passed to the quotient by the
boundaries. -/
theorem inducedHom_eq_lift {m : C₁ →+ C₀} (h : IsChainHom D₁ D₀ m) :
    inducedHom D₁ D₀ m = QuotientAddGroup.lift _ h.cycleHom h.range_le_ker :=
  dif_pos h

/-- An induced map carries the class of a cycle to the class of its image. -/
theorem inducedHom_cycleClass {m : C₁ →+ C₀} (h : IsChainHom D₁ D₀ m) (x : D₁.ker)
    (y : D₀.ker) (hy : (y : C₀) = m x) :
    inducedHom D₁ D₀ m (NaturalSanity.cycleClass D₁ x) = NaturalSanity.cycleClass D₀ y := by
  rw [inducedHom_eq_lift h]
  exact congrArg (QuotientAddGroup.mk' _) (Subtype.ext hy.symm)

/-- A map with the property of the induced map on classes of cycles is the induced map. -/
theorem inducedHom_unique {m : C₁ →+ C₀} (h : IsChainHom D₁ D₀ m)
    {g : homologyOfBoundary D₁ →+ homologyOfBoundary D₀}
    (hg : ∀ (x : D₁.ker) (y : D₀.ker), (y : C₀) = m x →
      g (NaturalSanity.cycleClass D₁ x) = NaturalSanity.cycleClass D₀ y) :
    g = inducedHom D₁ D₀ m := by
  ext z
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective _ z
  exact (hg x ⟨m x, h.map_cycle_mem x⟩ rfl).trans
    (inducedHom_cycleClass h x ⟨m x, h.map_cycle_mem x⟩ rfl).symm

/-- The identity is a chain homomorphism and induces the identity. -/
theorem inducedHom_id : inducedHom D₁ D₁ (AddMonoidHom.id _) = AddMonoidHom.id _ := by
  have h : IsChainHom D₁ D₁ (AddMonoidHom.id C₁) := fun _ => rfl
  refine (inducedHom_unique h fun x y hy => ?_).symm
  exact congrArg (NaturalSanity.cycleClass D₁) (Subtype.ext hy.symm)

/-- Composites of chain homomorphisms induce composites. -/
theorem inducedHom_comp {m : C₂ →+ C₁} {m' : C₁ →+ C₀}
    (h : IsChainHom D₂ D₁ m) (h' : IsChainHom D₁ D₀ m') :
    inducedHom D₂ D₀ (m'.comp m) = (inducedHom D₁ D₀ m').comp (inducedHom D₂ D₁ m) := by
  have hc : IsChainHom D₂ D₀ (m'.comp m) := fun c => by
    rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, h', h]
  refine (inducedHom_unique hc fun x y hy => ?_).symm
  rw [AddMonoidHom.comp_apply, inducedHom_cycleClass h x ⟨m x, h.map_cycle_mem x⟩ rfl,
    inducedHom_cycleClass h' ⟨m x, h.map_cycle_mem x⟩ y hy]

/-- Chain homotopic homomorphisms induce one map: the map of a union of cobordisms, whose chain
map is homotopic to the composite, is the composite of the maps. -/
theorem inducedHom_eq_of_homotopy {m m' : C₁ →+ C₀} (h : IsChainHom D₁ D₀ m)
    (h' : IsChainHom D₁ D₀ m') (H : C₁ →+ C₀) (hH : ∀ x, m x - m' x = H (D₁ x) + D₀ (H x)) :
    inducedHom D₁ D₀ m = inducedHom D₁ D₀ m' := by
  refine inducedHom_unique h' fun x y hy => ?_
  rw [inducedHom_cycleClass h x ⟨m x, h.map_cycle_mem x⟩ rfl, ← sub_eq_zero, ← map_sub]
  refine (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.mem_addSubgroupOf.2 ⟨H x, ?_⟩)
  have h1 := hH x
  rw [show D₁ (x : C₁) = 0 from x.2, map_zero, zero_add, ← hy] at h1
  rw [AddSubgroup.coe_sub, ← h1]

variable (D₂ D₁ D₀) in
/-- Chain homomorphisms `m`, `m'` and `m''` with a chain homotopy from `m` to `m' ∘ m''`. -/
def IsComposite (m : C₂ →+ C₀) (m' : C₁ →+ C₀) (m'' : C₂ →+ C₁) : Prop :=
  IsChainHom D₂ D₀ m ∧ IsChainHom D₁ D₀ m' ∧ IsChainHom D₂ D₁ m'' ∧
    ∃ H : C₂ →+ C₀, ∀ x, m x - m' (m'' x) = H (D₂ x) + D₀ (H x)

/-- The map of a composite up to homotopy is the composite of the maps. -/
theorem IsComposite.inducedHom_eq {m : C₂ →+ C₀} {m' : C₁ →+ C₀} {m'' : C₂ →+ C₁}
    (h : IsComposite D₂ D₁ D₀ m m' m'') :
    inducedHom D₂ D₀ m = (inducedHom D₁ D₀ m').comp (inducedHom D₂ D₁ m'') := by
  obtain ⟨h, h', h'', H, hH⟩ := h
  refine (inducedHom_eq_of_homotopy h (fun x => ?_) H hH).trans (inducedHom_comp h'' h')
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, h', h'']

/-- The opposite homomorphism induces the opposite map. -/
theorem inducedHom_neg (m : C₁ →+ C₀) :
    inducedHom D₁ D₀ (-m) = -inducedHom D₁ D₀ m := by
  have hneg : ∀ m : C₁ →+ C₀, IsChainHom D₁ D₀ m → IsChainHom D₁ D₀ (-m) := fun m h c => by
    rw [AddMonoidHom.neg_apply, AddMonoidHom.neg_apply, map_neg, h]
  by_cases h : IsChainHom D₁ D₀ m
  · refine (inducedHom_unique (hneg m h) fun x y hy => ?_).symm
    rw [AddMonoidHom.neg_apply, inducedHom_cycleClass h x (-y)
      (by rw [AddSubgroup.coe_neg, hy, AddMonoidHom.neg_apply, neg_neg]), map_neg, neg_neg]
  · have e : -(-m) = m := AddMonoidHom.ext fun z => neg_neg _
    have hm : ¬ IsChainHom D₁ D₀ (-m) := fun h' => h (e ▸ hneg _ h')
    have h0 : inducedHom D₁ D₀ m = 0 := dif_neg h
    have h1 : inducedHom D₁ D₀ (-m) = 0 := dif_neg hm
    rw [h1, h0, neg_zero]

/-- Zero induces zero. -/
theorem inducedHom_zero : inducedHom D₁ D₀ (0 : C₁ →+ C₀) = 0 :=
  (inducedHom_unique (fun _ => map_zero D₀) fun _ _ hy =>
    ((congrArg (NaturalSanity.cycleClass D₀) (Subtype.ext hy)).trans (map_zero _)).symm).symm

/-- On pairs of integers with the boundary `(x, y) ↦ (3 y, 0)`, whose homology has three elements,
multiplication by `4` induces the identity. -/
theorem inducedHom_four :
    inducedHom ((AddMonoidHom.inl ℤ ℤ).comp ((3 : ℤ) • AddMonoidHom.snd ℤ ℤ))
      ((AddMonoidHom.inl ℤ ℤ).comp ((3 : ℤ) • AddMonoidHom.snd ℤ ℤ))
      ((4 : ℤ) • AddMonoidHom.id _) = AddMonoidHom.id _ := by
  rw [show (AddMonoidHom.inl ℤ ℤ).comp ((3 : ℤ) • AddMonoidHom.snd ℤ ℤ) = NaturalSanity.shift 3
    from AddMonoidHom.ext fun p => by simp [NaturalSanity.shift_apply, mul_comm]]
  have h : IsChainHom (NaturalSanity.shift 3) (NaturalSanity.shift 3)
      ((4 : ℤ) • AddMonoidHom.id _) := fun c => by
    simp only [AddMonoidHom.smul_apply, AddMonoidHom.id_apply, map_zsmul]
  refine (inducedHom_unique h fun x y hy => ?_).symm
  rw [AddMonoidHom.id_apply, ← sub_eq_zero, ← map_sub]
  refine (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.mem_addSubgroupOf.2
    ⟨(0, -(x : ℤ × ℤ).1), ?_⟩)
  have h1 : (y : ℤ × ℤ) = (4 : ℤ) • (x : ℤ × ℤ) := hy
  have h2 : (x : ℤ × ℤ).2 = 0 := by
    have hx : NaturalSanity.shift 3 (x : ℤ × ℤ) = 0 := x.2
    rw [NaturalSanity.shift_apply] at hx
    have h4 : (x : ℤ × ℤ).2 * 3 = 0 := congrArg Prod.fst hx
    omega
  rw [NaturalSanity.shift_apply, AddSubgroup.coe_sub, h1]
  refine Prod.ext ?_ ?_ <;> simp [h2]
  omega

/-- The exchange of the two coordinates does not commute with the boundary `(x, y) ↦ (2 y, 0)`,
so it gives the value zero. -/
theorem inducedHom_swap_eq_zero :
    inducedHom (NaturalSanity.shift 2) (NaturalSanity.shift 2)
      (AddMonoidHom.prod (AddMonoidHom.snd ℤ ℤ) (AddMonoidHom.fst ℤ ℤ)) = 0 := by
  refine dif_neg fun h => ?_
  simpa [NaturalSanity.shift_apply] using congrArg Prod.snd (h (0, 1))

end Induced

/-! ### Closed components -/

section ClosedComponents

/-- The component of a point on a line of all times is unbounded. -/
theorem not_isBounded_component {S : Set (ℝ × ℍ[ℝ])} {x : ℍ[ℝ]}
    (h : (Set.univ : Set ℝ) ×ˢ ({x} : Set ℍ[ℝ]) ⊆ S) (t : ℝ) :
    ¬Bornology.IsBounded (connectedComponentIn S (t, x)) := fun hb => by
  have hline : (Set.univ : Set ℝ) ×ˢ ({x} : Set ℍ[ℝ]) ⊆ connectedComponentIn S (t, x) :=
    (isPreconnected_univ.prod isPreconnected_singleton).subset_connectedComponentIn
      (Set.mk_mem_prod (Set.mem_univ t) rfl) h
  obtain ⟨r, hr⟩ := (isBounded_iff_subset_closedBall (0 : ℝ × ℍ[ℝ])).1 (hb.subset hline)
  have h1 := hr (Set.mk_mem_prod (Set.mem_univ (|r| + 1)) (Set.mem_singleton x))
  rw [mem_closedBall, dist_zero_right] at h1
  have h2 : |(|r| + 1)| ≤ ‖((|r| + 1 : ℝ), x)‖ := norm_fst_le ((|r| + 1 : ℝ), x)
  linarith [le_abs_self r, le_abs_self (|r| + 1)]

/-- The product cobordism over a link with an arc has no closed component. -/
theorem hasNoClosedComponent_linkCylinder {n : ℕ}
    (Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    HasNoClosedComponent Γ.linkCylinder :=
  (Set.eq_empty_iff_forall_notMem.2 fun p hp => not_isBounded_component
    (fun q hq => by obtain ⟨i, θ, e⟩ := hp.1; exact ⟨i, θ, hq.2.trans e⟩) p.1 hp.2).symm

/-- **Closed components.**  A closed surface `F` in the slice of the time `0`, beside the cylinder
over `K`, is the union of the closed components: the component of a point of `F` stays in `F`. -/
theorem isClosedPart_cylinder_union {K F : Set ℍ[ℝ]} (hK : IsClosed K) (hF : IsCompact F)
    (h : Disjoint K F) :
    IsClosedPart ((Set.univ : Set ℝ) ×ˢ K ∪ {0} ×ˢ F) ({0} ×ˢ F) := by
  have hc : IsCompact (({0} : Set ℝ) ×ˢ F) := isCompact_singleton.prod hF
  have hd : Disjoint ((Set.univ : Set ℝ) ×ˢ K) (({0} : Set ℝ) ×ˢ F) :=
    Set.disjoint_left.2 fun p hp hp' => Set.disjoint_left.1 h hp.2 hp'.2
  refine Set.Subset.antisymm (fun p hp => ⟨Or.inr hp, hc.isBounded.subset ?_⟩) ?_
  · rcases isPreconnected_iff_subset_of_disjoint_closed.1 isPreconnected_connectedComponentIn _ _
      (isClosed_univ.prod hK) hc.isClosed (connectedComponentIn_subset _ p)
      (by rw [hd.inter_eq, Set.inter_empty]) with e | e
    · exact absurd hp (Set.disjoint_left.1 hd (e (mem_connectedComponentIn (Or.inr hp))))
    · exact e
  · rintro ⟨t, x⟩ ⟨hx | hx, hb⟩
    · exact absurd hb (not_isBounded_component
        ((Set.prod_mono le_rfl (Set.singleton_subset_iff.2 hx.2)).trans Set.subset_union_left) t)
    · exact hx

/-- A cylinder together with a point off it has a closed component: the condition is on each
component, not on the whole surface. -/
theorem not_hasNoClosedComponent_line_and_point :
    ¬HasNoClosedComponent ((Set.univ : Set ℝ) ×ˢ ({1} : Set ℍ[ℝ]) ∪ {0} ×ˢ {-1}) := fun h => by
  have h' := isClosedPart_cylinder_union (K := {(1 : ℍ[ℝ])}) (F := {-1}) isClosed_singleton
    isCompact_singleton (by
      rw [Set.disjoint_singleton]
      intro e
      have e1 := congrArg (fun q : ℍ[ℝ] => q.re) e
      norm_num at e1)
  have e : (∅ : Set (ℝ × ℍ[ℝ])) = {0} ×ˢ {-1} := Eq.trans h (Eq.symm h')
  exact Set.notMem_empty ((0, -1) : ℝ × ℍ[ℝ]) (e ▸ ⟨rfl, rfl⟩)

end ClosedComponents

/-! ### The chain map -/

/-- An end of cobordisms: a link with an arc in the 3-sphere, with auxiliary data and a vector field
along the link. -/
structure LinkEnd where
  {n : ℕ}
  {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {M : Form}
  a : AuxData Γ M
  J : TangentField Γ.link

section Map

variable {n₁ n₀ : ℕ}
  {Γ₁ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₁}
  {Γ₀ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₀} {M₁ M₀ : Form}
  {a₁ : AuxData Γ₁ M₁} {a₀ : AuxData Γ₀ M₀} {J₁ : TangentField Γ₁.link}
  {J₀ : TangentField Γ₀.link} {S T : Set (ℝ × ℍ[ℝ])} (c : CobordismData S a₁ a₀)
  (j : AlmostComplexStructure S J₁ J₀)

variable (T) in
/-- The solution `A`, for singular bundle data that differ from those of `c` near `T`, carries the
oriented critical point `p` to `σ` times the oriented critical point `q`, for the I-orientation of
the almost complex structure `j` and the framings of the base points of `p` and `q`. -/
def IsSolution (p : OrientedCritical a₁ J₁) (q : OrientedCritical a₀ J₀) (A : PairPath)
    (σ : ℤ) : Prop :=
  ∃ c' ∈ c.bundles T, ∃ o₁ o₀, IsCobordismSign c' j
    (c'.complexOrientation j c'.baseConnection p.1.2.1 q.1.2.1) p.1.1 q.1.1 o₁ o₀ A σ ∧
      p.1.2 ∈ o₁.1 ×ˢ o₁.2 ∧ q.1.2 ∈ o₀.1 ×ˢ o₀.2

variable (T) in
/-- The framings of the base points and of the connections between them have signs. -/
def HasSigns : Prop :=
  ∃ σ₁ σ₀, (cylinderData Γ₁.complement a₁.metric).HasFramingSigns
      (CobordismSignSanity.limitOperator a₁ J₁ a₁.basepoint) σ₁ ∧
    (cylinderData Γ₀.complement a₀.metric).HasFramingSigns
      (CobordismSignSanity.limitOperator a₀ J₀ a₀.basepoint) σ₀ ∧
    ∀ c' ∈ c.bundles T, ∃ ρ, HasBaseSigns c' j σ₁ σ₀ ρ

/-- **The complex I-orientation** carries the framing of the incoming base point to that of the
outgoing one: the sign `σ` of a solution is that of its limits alone, which transport compares. -/
theorem hasProductSign_of_isSolution (hs : HasSigns T c j) {p : OrientedCritical a₁ J₁}
    {q : OrientedCritical a₀ J₀} {A : PairPath} {σ : ℤ} (h : IsSolution T c j p q A σ) :
    ∃ c' ∈ c.bundles T, ∃ o₁ o₀, p.1.2.2 ∈ o₁ ∧ q.1.2.2 ∈ o₀ ∧
      c'.HasProductSign j A {b | b.m = 0 ∧ b.n = 0} o₁ o₀ σ := by
  obtain ⟨c', hc', o₁, o₀, h, hp, hq⟩ := h
  obtain ⟨σ₁, σ₀, h₁, h₀, hρ⟩ := hs
  obtain ⟨ρ, hρ⟩ := hρ c' hc'
  exact ⟨c', hc', _, _, hp.2, hq.2,
    ((hρ.isCobordismSign_iff h₁ h₀ h.2.2.2.1 h.2.2.2.2.1 hp.1 hq.1).1 h).2.2⟩

variable (hT : IsClosedPart S T) (hreg : ∀ c' ∈ c.bundles T, c'.IsTransverse)
  (τ₁ : baseFramings a₁ J₁) (τ₀ : baseFramings a₀ J₀)

/-- The chain map is the sum over the gauge orbits of solutions between oriented critical points
with the given framings of the base points. -/
theorem cobordismChainMap_mk (p : OrientedCritical a₁ J₁) :
    cobordismChainMap c j hT hreg τ₁ τ₀ (chainOf a₁ J₁ p) =
      signedSum (fun (p : OrientedCritical a₁ J₁) (q : OrientedCritical a₀ J₀) O σ =>
        (p.1.2.1 = τ₁ ∧ q.1.2.1 = τ₀) ∧ ∃ A, O = cobordismGaugeOrbit c.complement A ∧
          IsSolution T c j p q A σ) (chainOf a₁ J₁ p) := by
  refine (countHom_single _ p 1).trans ((one_zsmul _).trans ?_)
  refine congrFun (congrArg signedSum (funext fun p => funext fun q => funext fun O => funext
    fun σ => propext ?_)) _
  have hV {c' : CobordismData S a₁ a₀} (hc : c' ∈ c.bundles T) : c'.complement = c.complement :=
    congrArg (sliceComplement S) hc.1
  constructor
  · rintro ⟨h1, h0, -, c', hc, A, o₁, o₀, hO, hp, hq, h⟩
    rw [← h1, ← h0] at h
    exact ⟨⟨h1, h0⟩, A, hV hc ▸ hO, c', hc, o₁, o₀, h, hp, hq⟩
  · rintro ⟨⟨h1, h0⟩, A, rfl, c', hc, o₁, o₀, h, hp, hq⟩
    refine ⟨h1, h0, Set.mem_biUnion hc ?_, c', hc, A, o₁, o₀, by rw [hV hc], hp, hq,
      by rwa [← h1, ← h0]⟩
    exact hV hc ▸ CobordismSignSanity.isCobordismSign_mem_moduliSpace h

variable (T) in
/-- The solutions `A i` carry the oriented critical point `p` to `σ i` times `q i`, for the given
framings of the base points.  They lie in different gauge orbits, and each solution that carries
plus or minus the chain of `p` lies in one of these orbits and has the same image. -/
def AreSolutions (p : OrientedCritical a₁ J₁) {k : ℕ} (A : Fin k → PairPath)
    (q : Fin k → OrientedCritical a₀ J₀) (σ : Fin k → ℤ) : Prop :=
  p.1.2.1 = τ₁ ∧ (∀ i, (q i).1.2.1 = τ₀ ∧ IsSolution T c j p (q i) (A i) (σ i)) ∧
    (Function.Injective fun i => cobordismGaugeOrbit c.complement (A i)) ∧
    ∀ (ε : ℤˣ) (p' : OrientedCritical a₁ J₁) (q' : OrientedCritical a₀ J₀) A' σ',
      p'.1.2.1 = τ₁ → q'.1.2.1 = τ₀ → IsSolution T c j p' q' A' σ' →
      chainOf a₁ J₁ p = (ε : ℤ) • chainOf a₁ J₁ p' →
        ∃ i, cobordismGaugeOrbit c.complement A' = cobordismGaugeOrbit c.complement (A i) ∧
          ((ε : ℤ) * σ') • chainOf a₀ J₀ q' = σ i • chainOf a₀ J₀ (q i)

/-- **The formula `m = ∑ ∑ ε[A]`.**  If the solutions `A i` are all that carry the chain of the
oriented critical point `p`, each to `σ i` times that of `q i`, the chain map carries `p` to
`∑ᵢ σ i q i`. -/
theorem cobordismChainMap_eq_sum {p : OrientedCritical a₁ J₁} {k : ℕ} {A : Fin k → PairPath}
    {q : Fin k → OrientedCritical a₀ J₀} {σ : Fin k → ℤ}
    (h : AreSolutions T c j τ₁ τ₀ p A q σ) :
    cobordismChainMap c j hT hreg τ₁ τ₀ (chainOf a₁ J₁ p) =
      ∑ i, σ i • chainOf a₀ J₀ (q i) := by
  obtain ⟨hp, hA, hinj, hall⟩ := h
  rw [cobordismChainMap_mk]
  refine signedSum_eq_sum _ _ _ hinj fun O z => ⟨?_, ?_⟩
  · rintro ⟨ε, p', q', σ', ⟨⟨h1, h0⟩, A', rfl, h⟩, hc, rfl⟩
    exact hall ε p' q' A' σ' h1 h0 h hc
  · rintro ⟨i, rfl, rfl⟩
    exact ⟨1, p, q i, σ i, ⟨⟨hp, (hA i).1⟩, A i, rfl, (hA i).2⟩, (one_zsmul _).symm,
      by rw [Units.val_one, one_mul]⟩

/-- Homomorphisms on the chain group that agree on the oriented critical points are equal. -/
theorem chainHom_ext {G : Type} [AddGroup G] {m m' : FloerChain a₁ J₁ →+ G}
    (h : ∀ p, m (chainOf a₁ J₁ p) = m' (chainOf a₁ J₁ p)) : m = m' := by
  refine QuotientAddGroup.addMonoidHom_ext _ (Finsupp.addHom_ext fun p k => ?_)
  have e : (QuotientAddGroup.mk (Finsupp.single p k) : FloerChain a₁ J₁) =
      k • chainOf a₁ J₁ p := by
    rw [← QuotientAddGroup.mk_zsmul, Finsupp.smul_single, smul_eq_mul, mul_one]
  exact (congrArg m e).trans ((map_zsmul m k _).trans ((congrArg (k • ·) (h p)).trans
    ((map_zsmul m' k _).symm.trans (congrArg m' e).symm)))

/-- A chain map that is not zero counts a solution. -/
theorem exists_isSolution (h : cobordismChainMap c j hT hreg τ₁ τ₀ ≠ 0) :
    ∃ p q A σ, IsSolution T c j p q A σ := by
  by_contra! hA
  refine h (chainHom_ext fun p => ?_)
  rw [cobordismChainMap_mk]
  exact signedSum_eq_sum _ Fin.elim0 Fin.elim0 (fun i => i.elim0) fun O z =>
    ⟨fun ⟨_, p, q, σ, ⟨_, A, _, h⟩, _⟩ => absurd h (hA p q A σ), fun ⟨i, _⟩ => i.elim0⟩

/-- Without regular solutions of dimension zero the chain map is zero. -/
theorem cobordismChainMap_eq_zero
    (h : ∀ c' ∈ c.bundles T, ∀ β₁ β₀ A,
      ¬IsIsolatedInstanton c'.complement c'.metric c'.perturbation c'.model M₁ M₀ β₁ β₀ A) :
    cobordismChainMap c j hT hreg τ₁ τ₀ = 0 := by
  by_contra h0
  obtain ⟨p, q, A, σ, c', hc, o₁, o₀, hA, -⟩ := exists_isSolution c j hT hreg τ₁ τ₀ h0
  exact h c' hc _ _ A hA.2.1.2

/-- The framings of the base point are those of its operator. -/
theorem mem_baseFramings_iff {n : ℕ} {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {M : Form} {a : AuxData Γ M} {J : TangentField Γ.link} {b : Border PairPath PairPath} :
    b ∈ baseFramings a J ↔ (cylinderData Γ.complement a.metric).IsFraming
      (endOperator Γ.complement a.metric a.perturbation (unitField a.metric J.toFun)
        a.basepoint) b :=
  Set.ext_iff.1 (CobordismSignSanity.sUnion_endOrientations (.inr fun _ _ _ => rfl)) b

/-- The framing `τ` of a base point with an equation reversed. -/
def reverse {n : ℕ} {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {M : Form}
    {a : AuxData Γ M} {J : TangentField Γ.link} (τ : baseFramings a J)
    (i : Fin (τ : Border PairPath PairPath).n) : baseFramings a J :=
  ⟨(τ : Border PairPath PairPath).negRow i,
    mem_baseFramings_iff.2 ((mem_baseFramings_iff.1 τ.2).negRow i)⟩

variable {c j} in
/-- **The I-orientation of an almost complex structure** carries the orientation of the incoming
base point to that of the outgoing one. -/
theorem hasProductSign_complexOrientation (hs : HasSigns T c j) {c' : CobordismData S a₁ a₀}
    (hc : c' ∈ c.bundles T) {o₁ o₀ : Set (Border PairPath PairPath)}
    (ho₁ : o₁ ∈ endOrientations a₁ J₁ a₁.basepoint)
    (ho₀ : o₀ ∈ endOrientations a₀ J₀ a₀.basepoint) {b₁ b₀ : Border PairPath PairPath}
    (hb₁ : b₁ ∈ o₁) (hb₀ : b₀ ∈ o₀) : c'.HasProductSign j c'.baseConnection
      (c'.complexOrientation j c'.baseConnection b₁ b₀) o₁ o₀ 1 := by
  obtain ⟨σ₁, σ₀, h₁, h₀, h⟩ := hs
  obtain ⟨ρ, h⟩ := h c' hc
  exact h.hasProductSign_complexOrientation h₁ h₀ ho₁ ho₀ hb₁ hb₀

variable {c j} in
/-- **It is one of the two I-orientations**, and reversing the framing of a base point gives the
other one. -/
theorem complexOrientation_mem (hs : HasSigns T c j) {c' : CobordismData S a₁ a₀}
    (hc : c' ∈ c.bundles T) :
    c'.complexOrientation j c'.baseConnection τ₁ τ₀ ∈ c'.orientations ∧
      ∀ i, c'.complexOrientation j c'.baseConnection (reverse τ₁ i) τ₀ =
        ⋃₀ c'.orientations \ c'.complexOrientation j c'.baseConnection τ₁ τ₀ := by
  rw [(CobordismSignSanity.sUnion_orientations _).1]
  obtain ⟨σ₁, σ₀, h₁, h₀, h⟩ := hs
  obtain ⟨ρ, h⟩ := h c' hc
  have k₁ := mem_baseFramings_iff.1 τ₁.2
  have k₀ := mem_baseFramings_iff.1 τ₀.2
  refine ⟨h.complexOrientation_mem h₁ h₀ k₁ k₀, fun i => Set.ext fun b => ?_⟩
  have k := mem_baseFramings_iff.1 (reverse τ₁ i).2
  have h2 : σ₁ (reverse τ₁ i) = -σ₁ τ₁ := by
    have h3 := (h₁.hasRelSign k k₁).unique (k₁.hasRelSign_negRow a₁.isQuadratic_cylinderData
      a₁.isQuadratic_cylinderData (transitionOperator_zero ..) i)
    linear_combination σ₁ τ₁ * h3 - σ₁ (reverse τ₁ i) * Int.isUnit_mul_self (h₁.isUnit k₁)
  rw [h.mem_complexOrientation h₁ h₀ k k₀, Set.mem_sdiff, h.mem_complexOrientation h₁ h₀ k₁ k₀, h2]
  refine and_congr_right fun hb => ?_
  have h4 := (h₁.isUnit k₁).mul (h₀.isUnit k₀)
  rw [neg_mul]
  rcases Int.isUnit_iff.1 (h.isUnit hb) with e | e <;> rcases Int.isUnit_iff.1 h4 with e' | e' <;>
    simp [hb, e, e']

/-- The points that the chain map counts. -/
abbrev Counted (p : OrientedCritical a₁ J₁) (q : OrientedCritical a₀ J₀) (O : Set PairPath)
    (σ : ℤ) : Prop :=
  (p.1.2.1 = τ₁ ∧ q.1.2.1 = τ₀) ∧ ∃ A, O = cobordismGaugeOrbit c.complement A ∧
    IsSolution T c j p q A σ

variable {c j} in
/-- The sign of a solution does not depend on the framings of the base points, as these enter the
complex I-orientation too. -/
theorem IsSolution.change_base (hs : HasSigns T c j) {p p' : OrientedCritical a₁ J₁}
    {q q' : OrientedCritical a₀ J₀} {A : PairPath} {σ : ℤ} (h : IsSolution T c j p q A σ)
    (hp : p'.1.1 = p.1.1 ∧ p'.1.2.2 = p.1.2.2) (hq : q'.1.1 = q.1.1 ∧ q'.1.2.2 = q.1.2.2)
    (h₁ : p'.1.2.1 ∈ baseFramings a₁ J₁) (h₀ : q'.1.2.1 ∈ baseFramings a₀ J₀) :
    IsSolution T c j p' q' A σ := by
  obtain ⟨σ₁, σ₀, k₁, k₀, hρ⟩ := hs
  obtain ⟨c', hc', o₁, o₀, h, ⟨hp1, hp2⟩, ⟨hq1, hq2⟩⟩ := h
  obtain ⟨ρ, hρ⟩ := hρ c' hc'
  obtain ⟨t₁, ht₁, hpt⟩ := h₁
  obtain ⟨t₀, ht₀, hqt⟩ := h₀
  have h1 := (hρ.isCobordismSign_iff k₁ k₀ h.2.2.2.1 h.2.2.2.2.1 hp1 hq1).1 h
  have h2 := (hρ.isCobordismSign_iff (o₁ := (t₁, o₁.2)) (o₀ := (t₀, o₀.2)) k₁ k₀
    ⟨ht₁, h.2.2.2.1.2⟩ ⟨ht₀, h.2.2.2.2.1.2⟩ hpt hqt).2 h1
  exact ⟨c', hc', (t₁, o₁.2), (t₀, o₀.2), by rwa [hp.1, hq.1], ⟨hpt, by rwa [hp.2]⟩,
    hqt, by rwa [hq.2]⟩

variable (hs : HasSigns T c j)
include hs

variable {τ₁ τ₀} in
/-- A solution with an image has the opposite image for the reversed framing of either base
point. -/
theorem carries_reverse {O : Set PairPath} {x : FloerChain a₁ J₁} {z : FloerChain a₀ J₀}
    (h : Carries (Counted (T := T) c j τ₁ τ₀) O x z) :
    (∀ i, Carries (Counted (T := T) c j (reverse τ₁ i) τ₀) O x (-z)) ∧
      ∀ i, Carries (Counted (T := T) c j τ₁ (reverse τ₀ i)) O x (-z) := by
  obtain ⟨τ₁, h₁⟩ := τ₁
  obtain ⟨τ₀, h₀⟩ := τ₀
  obtain ⟨ε, p, q, σ, ⟨⟨rfl, rfl⟩, A, rfl, hA⟩, rfl, rfl⟩ := h
  refine ⟨fun i => ?_, fun i => ?_⟩
  · obtain ⟨p', hp, e⟩ := NaturalSanity.mk_single_negRow_base _ _ _ _ _ _
      a₁.tame.isQuadratic_cylinderData p i
    refine ⟨-ε, p', q, σ, ⟨⟨by rw [hp]; rfl, rfl⟩, A, rfl, ?_⟩, ?_, ?_⟩
    · exact hA.change_base hs (by simp [hp]) ⟨rfl, rfl⟩ (by rw [hp]; exact (reverse ⟨_, h₁⟩ i).2) h₀
    · rw [e, Units.val_neg, neg_zsmul, zsmul_neg, neg_neg]
    · rw [Units.val_neg, neg_mul, neg_zsmul]
  · obtain ⟨q', hq, e⟩ := NaturalSanity.mk_single_negRow_base _ _ _ _ _ _
      a₀.tame.isQuadratic_cylinderData q i
    refine ⟨ε, p, q', σ, ⟨⟨rfl, by rw [hq]; rfl⟩, A, rfl, ?_⟩, rfl, ?_⟩
    · exact hA.change_base hs ⟨rfl, rfl⟩ (by simp [hq]) h₁ (by rw [hq]; exact (reverse ⟨_, h₀⟩ i).2)
    · rw [e, zsmul_neg]

omit hs in
theorem reverse_reverse {n : ℕ} {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {M : Form} {a : AuxData Γ M} {J : TangentField Γ.link} (τ : baseFramings a J)
    (i : Fin (τ : Border PairPath PairPath).n) : reverse (reverse τ i) i = τ :=
  Subtype.ext (Border.negRow_negRow _ i)

omit hs in
/-- An oriented critical point has the same chain with another framing of the base point of the same
orientation. -/
theorem exists_chainOf_eq {n : ℕ} {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {M : Form} {a : AuxData Γ M} {J : TangentField Γ.link}
    (ha : IsTame Γ.complement a.metric M a.perturbation) {σ : Border PairPath PairPath → ℤ}
    (hσ : (cylinderData Γ.complement a.metric).HasFramingSigns
      (CobordismSignSanity.limitOperator a J a.basepoint) σ) {o : Set (Border PairPath PairPath)}
    (ho : o ∈ endOrientations a J a.basepoint) {τ : Border PairPath PairPath} (hτ : τ ∈ o)
    (p : OrientedCritical a J) (hp : p.1.2.1 ∈ o) :
    ∃ q : OrientedCritical a J, q.1 = (p.1.1, τ, p.1.2.2) ∧ chainOf a J p = chainOf a J q := by
  obtain ⟨h1, h2⟩ := hσ.eq_of_mem ho.1 hp hτ
  have h3 := (hσ.eq_of_mem ho.1 hτ hp).1
  have h4 := hσ.hasRelSign h1 h3
  rw [h2, Int.isUnit_mul_self (hσ.isUnit h3)] at h4
  have key (b : AuxData Γ M) (hb : b = a) :
      (cylinderData Γ.complement b.metric).IsFraming
        (CobordismSignSanity.limitOperator b J b.basepoint) τ ∧
      (cylinderData Γ.complement b.metric).HasRelSign
        (CobordismSignSanity.limitOperator b J b.basepoint) p.1.2.1 τ 1 := by
    rw [hb]
    exact ⟨h3, h4⟩
  obtain ⟨h5, h6⟩ := key _ (AuxData.tame_eq ha)
  let q : OrientedCritical a J := ⟨(p.1.1, τ, p.1.2.2), p.2.1, p.2.2.1, h5, p.2.2.2.2⟩
  refine ⟨q, rfl, ?_⟩
  have h7 := NaturalSanity.mk_single_eq_relSign _ _ _ _ _ _ p q rfl (by norm_num) h6
    (NaturalSanity.hasRelSign_endOperator_self _ _ _ _ a.tame.isQuadratic_cylinderData _ p.2.2.2.2)
  rwa [mul_one] at h7

variable {τ₁ τ₀} in
/-- A solution with an image has the same image for other framings of the base points with the same
orientations. -/
theorem carries_congr (ha₁ : IsTame Γ₁.complement a₁.metric M₁ a₁.perturbation)
    (ha₀ : IsTame Γ₀.complement a₀.metric M₀ a₀.perturbation)
    {o₁ o₀ : Set (Border PairPath PairPath)} (ho₁ : o₁ ∈ endOrientations a₁ J₁ a₁.basepoint)
    (ho₀ : o₀ ∈ endOrientations a₀ J₀ a₀.basepoint) {τ₁' : baseFramings a₁ J₁}
    {τ₀' : baseFramings a₀ J₀} (h₁ : ↑τ₁ ∈ o₁ ∧ ↑τ₁' ∈ o₁) (h₀ : ↑τ₀ ∈ o₀ ∧ ↑τ₀' ∈ o₀)
    {O : Set PairPath} {x : FloerChain a₁ J₁} {z : FloerChain a₀ J₀}
    (h : Carries (Counted (T := T) c j τ₁ τ₀) O x z) :
    Carries (Counted (T := T) c j τ₁' τ₀') O x z := by
  obtain ⟨σ₁, σ₀, k₁, k₀, -⟩ := id hs
  obtain ⟨ε, p, q, σ, ⟨⟨hp, hq⟩, A, rfl, hA⟩, rfl, rfl⟩ := h
  obtain ⟨p', hp', ep⟩ := exists_chainOf_eq ha₁ k₁ ho₁ h₁.2 p (hp ▸ h₁.1)
  obtain ⟨q', hq', eq⟩ := exists_chainOf_eq ha₀ k₀ ho₀ h₀.2 q (hq ▸ h₀.1)
  exact ⟨ε, p', q', σ, ⟨⟨by rw [hp'], by rw [hq']⟩, A, rfl, hA.change_base hs (by simp [hp'])
    (by simp [hq']) (by rw [hp']; exact τ₁'.2) (by rw [hq']; exact τ₀'.2)⟩,
    congrArg ((ε : ℤ) • ·) ep, congrArg (((ε : ℤ) * σ) • ·) eq⟩

/-- **Only the orientations of the base points enter**, not their framings. -/
theorem cobordismChainMap_congr (ha₁ : IsTame Γ₁.complement a₁.metric M₁ a₁.perturbation)
    (ha₀ : IsTame Γ₀.complement a₀.metric M₀ a₀.perturbation)
    {o₁ o₀ : Set (Border PairPath PairPath)} (ho₁ : o₁ ∈ endOrientations a₁ J₁ a₁.basepoint)
    (ho₀ : o₀ ∈ endOrientations a₀ J₀ a₀.basepoint) {τ₁' : baseFramings a₁ J₁}
    {τ₀' : baseFramings a₀ J₀} (h₁ : ↑τ₁ ∈ o₁ ∧ ↑τ₁' ∈ o₁) (h₀ : ↑τ₀ ∈ o₀ ∧ ↑τ₀' ∈ o₀) :
    cobordismChainMap c j hT hreg τ₁' τ₀' = cobordismChainMap c j hT hreg τ₁ τ₀ := by
  refine chainHom_ext fun p => ?_
  rw [cobordismChainMap_mk, cobordismChainMap_mk]
  exact signedSum_congr _ fun O z => ⟨carries_congr c j hs ha₁ ha₀ ho₁ ho₀ h₁.symm h₀.symm,
    carries_congr c j hs ha₁ ha₀ ho₁ ho₀ h₁ h₀⟩

/-- **Orientations of the base points.**  Reversing that of one end reverses the chain map. -/
theorem cobordismChainMap_reverse :
    (∀ i, cobordismChainMap c j hT hreg (reverse τ₁ i) τ₀ =
        -cobordismChainMap c j hT hreg τ₁ τ₀) ∧
      ∀ k, cobordismChainMap c j hT hreg τ₁ (reverse τ₀ k) =
        -cobordismChainMap c j hT hreg τ₁ τ₀ := by
  refine ⟨fun i => chainHom_ext fun p => ?_, fun k => chainHom_ext fun p => ?_⟩ <;>
    rw [AddMonoidHom.neg_apply, cobordismChainMap_mk, cobordismChainMap_mk]
  · refine signedSum_eq_neg _ fun O z => ⟨fun h => ?_, fun h => (carries_reverse c j hs h).1 i⟩
    have e := (carries_reverse c j hs h).1 i
    rwa [reverse_reverse, neg_neg] at e
  · refine signedSum_eq_neg _ fun O z => ⟨fun h => ?_, fun h => (carries_reverse c j hs h).2 k⟩
    have e := (carries_reverse c j hs h).2 k
    rwa [reverse_reverse, neg_neg] at e

/-! ### The map of homology -/

omit hs in
/-- **The map is the one that the chain map induces.**  When the chain map commutes with the
differentials, the map of the cobordism carries the class of a cycle to the class of its image, and
it is the only homomorphism that does so. -/
theorem cobordismMap_unique
    (h : IsChainHom (floerDifferential a₁ J₁) (floerDifferential a₀ J₀)
      (cobordismChainMap c j hT hreg τ₁ τ₀))
    (g : homologyOfBoundary (floerDifferential a₁ J₁) →+
      homologyOfBoundary (floerDifferential a₀ J₀)) :
    (∀ (x : (floerDifferential a₁ J₁).ker) (y : (floerDifferential a₀ J₀).ker),
      (y : FloerChain a₀ J₀) = cobordismChainMap c j hT hreg τ₁ τ₀ (x : FloerChain a₁ J₁) →
        g (NaturalSanity.cycleClass (floerDifferential a₁ J₁) x) =
          NaturalSanity.cycleClass (floerDifferential a₀ J₀) y) ↔
      g = cobordismMap c j hT hreg τ₁ τ₀ := by
  refine ⟨fun hg => inducedHom_unique h hg, ?_⟩
  rintro rfl x y hy
  exact inducedHom_cycleClass h x y hy

omit hs in
/-- The four perturbations of the data are tame, the sheet is a surface off `S`, and the model is
flat near both. -/
def IsTameFlat : Prop :=
  (IsTame Γ₁.complement a₁.metric M₁ c.secondary₁ ∧
    IsTame Γ₀.complement a₀.metric M₀ c.secondary₀ ∧
    IsTame Γ₁.complement a₁.metric M₁ a₁.perturbation ∧
    IsTame Γ₀.complement a₀.metric M₀ a₀.perturbation) ∧
  (∀ p ∈ c.sheet \ S, ∃ V ζ, p ∈ V ∧ IsSurfaceFunctionOn c.sheet V ζ) ∧
  ∀ p ∈ S ∪ c.sheet, ∀ᶠ q in 𝓝 p, q.2 ∈ c.complement q.1 → ∀ k,
    curvatureElectric c.model q.1 k q.2 = 0 ∧ curvatureForm (c.model q.1).2 k q.2 = 0

omit hs in
/-- **The chain map commutes with the differentials**, when the surface has no closed component,
the perturbations are tame and the model is flat near the surface and the sheet.  So the map of the
cobordism carries the class of each cycle to the class of its image.  Here `J` is the orthogonal
structure that belongs to `j`. -/
theorem cobordismMap_cycleClass (hc : IsTameFlat c) {J : Gram4} (hJ : j.IsOrthogonalPart c J)
    (hS : HasNoClosedComponent S) (hreg : ∀ c' ∈ c.bundles ∅, c'.IsTransverse) :
    (∀ x, floerDifferential a₀ J₀ (cobordismChainMap c j hS hreg τ₁ τ₀ x) =
        cobordismChainMap c j hS hreg τ₁ τ₀ (floerDifferential a₁ J₁ x)) ∧
      ∀ (x : (floerDifferential a₁ J₁).ker) (y : (floerDifferential a₀ J₀).ker),
        (y : FloerChain a₀ J₀) = cobordismChainMap c j hS hreg τ₁ τ₀ (x : FloerChain a₁ J₁) →
          cobordismMap c j hS hreg τ₁ τ₀ (NaturalSanity.cycleClass (floerDifferential a₁ J₁) x) =
            NaturalSanity.cycleClass (floerDifferential a₀ J₀) y :=
  have ⟨⟨hs₁, hs₀, h₁, h₀⟩, he, hf⟩ := hc
  have h := c.isChainHom_cobordismChainMap hs₁ hs₀ h₁ h₀ he hf j hS hreg hJ τ₁ τ₀
  ⟨h, (cobordismMap_unique c j hS hreg τ₁ τ₀ h _).2 rfl⟩

/-- Reversing the orientation of one base point reverses the map of homology, and reversing both
keeps it: an I-orientation is a pair of them up to reversing both. -/
theorem cobordismMap_reverse :
    (∀ i, cobordismMap c j hT hreg (reverse τ₁ i) τ₀ = -cobordismMap c j hT hreg τ₁ τ₀) ∧
      (∀ k, cobordismMap c j hT hreg τ₁ (reverse τ₀ k) =
        -cobordismMap c j hT hreg τ₁ τ₀) ∧
      ∀ i k, cobordismMap c j hT hreg (reverse τ₁ i) (reverse τ₀ k) =
        cobordismMap c j hT hreg τ₁ τ₀ := by
  have h := fun τ₁ τ₀ => cobordismChainMap_reverse c j hT hreg τ₁ τ₀ hs
  have h1 : ∀ τ₁ τ₀ i, cobordismMap c j hT hreg (reverse τ₁ i) τ₀ =
      -cobordismMap c j hT hreg τ₁ τ₀ := fun τ₁ τ₀ i =>
    (congrArg (inducedHom _ _) ((h τ₁ τ₀).1 i)).trans (inducedHom_neg _)
  have h2 : ∀ k, cobordismMap c j hT hreg τ₁ (reverse τ₀ k) =
      -cobordismMap c j hT hreg τ₁ τ₀ := fun k =>
    (congrArg (inducedHom _ _) ((h τ₁ τ₀).2 k)).trans (inducedHom_neg _)
  exact ⟨h1 τ₁ τ₀, h2, fun i k => (h1 _ _ i).trans ((congrArg Neg.neg (h2 k)).trans
    (AddMonoidHom.ext fun z => neg_neg _))⟩

/-- Framings of the base points with the same orientations give one map of homology: with
`cobordismMap_reverse`, the map depends on the I-orientation that they make of `j`. -/
theorem cobordismMap_congr (ha₁ : IsTame Γ₁.complement a₁.metric M₁ a₁.perturbation)
    (ha₀ : IsTame Γ₀.complement a₀.metric M₀ a₀.perturbation)
    {o₁ o₀ : Set (Border PairPath PairPath)} (ho₁ : o₁ ∈ endOrientations a₁ J₁ a₁.basepoint)
    (ho₀ : o₀ ∈ endOrientations a₀ J₀ a₀.basepoint) {τ₁' : baseFramings a₁ J₁}
    {τ₀' : baseFramings a₀ J₀} (h₁ : ↑τ₁ ∈ o₁ ∧ ↑τ₁' ∈ o₁) (h₀ : ↑τ₀ ∈ o₀ ∧ ↑τ₀' ∈ o₀) :
    cobordismMap c j hT hreg τ₁' τ₀' = cobordismMap c j hT hreg τ₁ τ₀ :=
  congrArg (inducedHom _ _) (cobordismChainMap_congr c j hT hreg τ₁ τ₀ hs ha₁ ha₀ ho₁ ho₀ h₁ h₀)

end Map

/-! ### Functoriality -/

section Functor

/-- A link with an arc in the 3-sphere, with auxiliary data, a unit field along the link and a
framing of the base point. -/
structure FramedLink where
  {n : ℕ}
  {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {M : Form}
  (a : AuxData Γ M)
  (J : TangentField Γ.link)
  (τ : baseFramings a J)

/-- A cobordism from `X` to `Y` with the inputs of its map. -/
structure FramedCobordism (X Y : FramedLink) where
  {S T : Set (ℝ × ℍ[ℝ])}
  (c : CobordismData S X.a Y.a)
  (j : AlmostComplexStructure S X.J Y.J)
  (isClosedPart : IsClosedPart S T)
  (isTransverse : ∀ c' ∈ c.bundles T, c'.IsTransverse)

namespace FramedCobordism

variable {X Y Z : FramedLink}

/-- The chain map of the cobordism. -/
def chainMap (W : FramedCobordism X Y) : FloerChain X.a X.J →+ FloerChain Y.a Y.J :=
  cobordismChainMap W.c W.j W.isClosedPart W.isTransverse X.τ Y.τ

/-- The map of the cobordism on homology. -/
def map (W : FramedCobordism X Y) : homologyOfBoundary (floerDifferential X.a X.J) →+
    homologyOfBoundary (floerDifferential Y.a Y.J) :=
  cobordismMap W.c W.j W.isClosedPart W.isTransverse X.τ Y.τ

/-- **Composition.**  When the chain map of a cobordism is chain homotopic to the composite of those
of two cobordisms, its map of homology is the composite of their maps. -/
theorem map_comp {W : FramedCobordism X Z} {W' : FramedCobordism Y Z} {W'' : FramedCobordism X Y}
    (h : IsComposite (floerDifferential X.a X.J) (floerDifferential Y.a Y.J)
      (floerDifferential Z.a Z.J) W.chainMap W'.chainMap W''.chainMap) :
    W.map = W'.map.comp W''.map :=
  h.inducedHom_eq

/-- **Independence of the secondary data.**  Cobordisms, or two data on one cobordism, whose chain
maps are chain homotopic induce one map of homology. -/
theorem map_eq_of_homotopy {W W' : FramedCobordism X Y}
    (h : IsChainHom (floerDifferential X.a X.J) (floerDifferential Y.a Y.J) W.chainMap)
    (h' : IsChainHom (floerDifferential X.a X.J) (floerDifferential Y.a Y.J) W'.chainMap)
    (H : FloerChain X.a X.J →+ FloerChain Y.a Y.J)
    (hH : ∀ x, W.chainMap x - W'.chainMap x =
      H (floerDifferential X.a X.J x) + floerDifferential Y.a Y.J (H x)) : W.map = W'.map :=
  inducedHom_eq_of_homotopy h h' H hH

end FramedCobordism

end Functor

/-! ### Laws of the two maps with values of the counts and the induced maps -/

section Laws

/-- **Isolated solutions are counted with signs.**  Three points between two generators, one with
the sign `1` and two with the sign `-1`, carry the generator to its negative.  A chain map that is
not zero shows a moduli space of dimension zero that is not empty. -/
theorem cobordismChainMap_counts :
    (signedSum (R₁ := ⊥) (R₀ := ⊥) (fun (_ _ : Unit) (x : Fin 3) σ => σ = ![1, -1, -1] x)
        (QuotientAddGroup.mk (Finsupp.single () 1)) : (Unit →₀ ℤ) ⧸ (⊥ : AddSubgroup (Unit →₀ ℤ))) =
      -QuotientAddGroup.mk (Finsupp.single () 1) ∧
    ∀ {n₁ n₀ : ℕ} {Γ₁ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₁}
      {Γ₀ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₀} {M₁ M₀ : Form}
      {a₁ : AuxData Γ₁ M₁} {a₀ : AuxData Γ₀ M₀} {J₁ : TangentField Γ₁.link}
      {J₀ : TangentField Γ₀.link} {S T : Set (ℝ × ℍ[ℝ])} (c : CobordismData S a₁ a₀)
      (j : AlmostComplexStructure S J₁ J₀) (hT : IsClosedPart S T)
      (hreg : ∀ c' ∈ c.bundles T, c'.IsTransverse) (τ₁ : baseFramings a₁ J₁)
      (τ₀ : baseFramings a₀ J₀), cobordismChainMap c j hT hreg τ₁ τ₀ ≠ 0 →
        ∃ β₁ β₀, (c.fullModuliSpace T β₁ β₀ 0).Nonempty := by
  refine ⟨signedSum_three_points, fun c j hT hreg τ₁ τ₀ h => ?_⟩
  obtain ⟨p, q, A, σ, c', hc, o₁, o₀, hA, -⟩ := exists_isSolution c j hT hreg τ₁ τ₀ h
  exact ⟨_, _, _, Set.mem_biUnion hc (CobordismSignSanity.isCobordismSign_mem_moduliSpace hA)⟩

/-- **The map of homology is induced by the chain map.**  Multiplication by `4` on pairs of integers
with the boundary `(x, y) ↦ (3 y, 0)`, whose homology has three elements, induces the identity.  A
cobordism from a link to itself whose chain map is the identity has the identity as its map. -/
theorem cobordismMap_induced :
    inducedHom ((AddMonoidHom.inl ℤ ℤ).comp ((3 : ℤ) • AddMonoidHom.snd ℤ ℤ))
      ((AddMonoidHom.inl ℤ ℤ).comp ((3 : ℤ) • AddMonoidHom.snd ℤ ℤ))
      ((4 : ℤ) • AddMonoidHom.id _) = AddMonoidHom.id _ ∧
    ∀ {n : ℕ} {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {M : Form}
      {a : AuxData Γ M} {J : TangentField Γ.link} {S T : Set (ℝ × ℍ[ℝ])}
      (c : CobordismData S a a) (j : AlmostComplexStructure S J J) (hT : IsClosedPart S T)
      (hreg : ∀ c' ∈ c.bundles T, c'.IsTransverse) (τ₁ τ₀ : baseFramings a J),
      cobordismChainMap c j hT hreg τ₁ τ₀ = .id _ → cobordismMap c j hT hreg τ₁ τ₀ = .id _ :=
  ⟨inducedHom_four, fun _ _ _ _ _ _ h => (congrArg (inducedHom _ _) h).trans inducedHom_id⟩

end Laws

/-! ### The data of the map -/

section DataChecks

variable {n₁ n₀ : ℕ} {Γ₁ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₁}
  {Γ₀ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₀} {M₁ M₀ : Form}
  {a₁ : AuxData Γ₁ M₁} {a₀ : AuxData Γ₀ M₀} {S : Set (ℝ × ℍ[ℝ])}

/-- **No choice enters the perturbation term.**  For every 2-forms `ν`, `ν'` that represent the
derivatives of the perturbation and of the secondary perturbation of an end at `B`, the term of
the data is `* (φ ν + ψ ν')` there. -/
theorem perturbation_eq_of_isVariation (c : CobordismData S a₁ a₀) (B : Form) {t : ℝ}
    {ν ν' : Form} :
    (t ≤ 0 → IsVariation Γ₁.complement a₁.perturbation B ν →
      IsVariation Γ₁.complement c.secondary₁ B ν' →
      c.perturbation t B = starTwo a₁.metric (endCutoff (-t) • ν + endBump (-t) • ν')) ∧
    (1 ≤ t → IsVariation Γ₀.complement a₀.perturbation B ν →
      IsVariation Γ₀.complement c.secondary₀ B ν' →
      c.perturbation t B =
        starTwo a₀.metric (endCutoff (t - 1) • ν + endBump (t - 1) • ν')) := by
  refine ⟨fun ht h h' => ?_, fun ht h h' => ?_⟩
  · rw [CobordismData.perturbation, endPerturbation, if_pos ht,
      PerturbationSanity.variation_eq Γ₁.isClosed_singularSet.isOpen_compl Γ₁.complement_eq_inter h,
      PerturbationSanity.variation_eq Γ₁.isClosed_singularSet.isOpen_compl Γ₁.complement_eq_inter
        h']
  · rw [CobordismData.perturbation, endPerturbation, if_neg (by linarith), if_pos ht,
      PerturbationSanity.variation_eq Γ₀.isClosed_singularSet.isOpen_compl Γ₀.complement_eq_inter h,
      PerturbationSanity.variation_eq Γ₀.isClosed_singularSet.isOpen_compl Γ₀.complement_eq_inter
        h']

/-- **Other bundle data.**  Let `T` have a neighbourhood that meets the surface only in `T`.  At a
point of it off the surface and the sheet, between the ends, the model connection may be changed:
the data `c'` with a change near this point belong to `c.bundles T`.  For a point `q` off the surface
that is as near to the surface as to the place of the change they do not belong to
`c.bundles {q}`. -/
theorem exists_mem_bundles (c : CobordismData S a₁ a₀) {T : Set (ℝ × ℍ[ℝ])} {r : ℝ}
    (hr : S ∩ thickening r T ⊆ T) {t : ℝ} {x : ℍ[ℝ]} (h₀ : 0 < t) (h₁ : t < 1)
    (hx : x ∈ c.complement t) (hT : (t, x) ∈ thickening r T) :
    ∃ c' ∈ c.bundles T, c' ≠ c ∧
      ∀ q ∉ S, (∃ s ∈ S, dist s q ≤ dist (t, x) q) → c' ∉ c.bundles {q} := by
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 isOpen_thickening _ hT
  obtain ⟨c', h1, h2, h3, h4, hne, h⟩ :=
    c.exists_model_ne (c.isSurface.isClosed.union c.isSheet.1) h₀ h₁ hx hε
  refine ⟨c', ⟨h1, h2, h3, h4, r, hr, fun s y hs => h s y fun h => hs (hb h)⟩,
    fun h => hne (by rw [h]), ?_⟩
  rintro q hq ⟨s, hs, hsq⟩ ⟨-, -, -, -, r', hr', h'⟩
  have h5 : (t, x) ∈ thickening r' {q} := by
    by_contra h5
    exact hne (h' t x h5).1
  rw [thickening_singleton] at hr' h5
  exact hq (hr' ⟨hs, hsq.trans_lt h5⟩ ▸ hs)

/-- **An instanton of a surface cobordism.**  On the product cobordism a flat model connection that
is a critical point of the perturbed functional is, constant in the time, a solution of the
equations of the data from itself to itself; for the Hopf link with its arc the model is flat. -/
theorem isCobordismInstanton_product {n : ℕ}
    {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {M : Form} (a : AuxData Γ M)
    (hM : ∀ k, ∀ x ∈ Γ.complement, curvatureForm M k x = 0)
    (hc : M ∈ criticalSet Γ.complement a.metric M a.perturbation) :
    IsCobordismInstanton a.productCobordism.complement a.productCobordism.metric
      a.productCobordism.perturbation a.productCobordism.model M M M M (fun _ => (0, M)) := by
  refine isCobordismInstanton_const_flat (V := Γ.complement)
    (fun t => Γ.sliceComplement_cylinder t) _ _ (fun _ _ _ => ⟨rfl, fun _ => rfl⟩) hM
    fun t x hx k => ?_
  obtain ⟨r, hr⟩ := FurtherNotions.HopfInstanton.exists_endPerturbation_eq Γ a.metric a.perturbation t
  have h (l : Fin 3) : variation Γ.complement a.perturbation M l x = 0 := by
    simpa [hM l x hx] using hc.2 l x hx
  exact (hr M k x).trans (by simp [starTwo, h])

end DataChecks

/-! ### The product cobordism of the Hopf link -/

section Hopf

open FurtherProofs.Orbifold

theorem isProduct_productCobordism {n : ℕ}
    {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {M : Form} (a : AuxData Γ M) :
    a.productCobordism.IsProduct :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **The identity.**  The product cobordism of a link with an arc, with regular data, induces the
identity of the homology or its negative.  Here `J'` is the orthogonal structure that belongs to
`j`. -/
theorem exists_cobordismMap_productCobordism_eq {n : ℕ}
    {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {M : Form} (a : AuxData Γ M)
    (ha : IsTame Γ.complement a.metric M a.perturbation) {J : TangentField Γ.link}
    (j : AlmostComplexStructure Γ.linkCylinder J J)
    (hreg : ∀ c ∈ a.productCobordism.bundles ∅, c.IsTransverse) {J' : Gram4}
    (hJ : j.IsOrthogonalPart a.productCobordism J') (τ₁ τ₀ : baseFramings a J) :
    ∃ e : ℤˣ, cobordismMap a.productCobordism j (hasNoClosedComponent_linkCylinder Γ)
      hreg τ₁ τ₀ = (e : ℤ) • .id _ :=
  (isProduct_productCobordism a).exists_cobordismMap_eq ha j _ hreg hJ τ₁ τ₀

/-- The Hopf link of two great circles with its arc, with the vector field `e₁`. -/
def hopfEnd (a : AuxData greatHopf hopfModel) : LinkEnd :=
  ⟨a, TangentFieldSanity.hopfField⟩

/-- **An example.**  The Hopf link of two great circles with its arc has auxiliary data whose
product cobordism is regular.  This cobordism and an almost complex structure are inputs of the map.
Its chain map is not zero, so it counts a solution, and its map is the identity of an infinite
cyclic group or its negative. -/
theorem exists_cylinder_inputs : ∃ (a : AuxData greatHopf hopfModel)
    (J : TangentField greatHopf.link) (c : CobordismData greatHopf.linkCylinder a a)
    (j : AlmostComplexStructure greatHopf.linkCylinder J J)
    (hS : HasNoClosedComponent greatHopf.linkCylinder)
    (hreg : ∀ c' ∈ c.bundles ∅, c'.IsTransverse),
    (baseFramings a J).Nonempty ∧ Nonempty (homologyOfBoundary (floerDifferential a J) ≃+ ℤ) ∧
      ∀ τ₁ τ₀ : baseFramings a J, cobordismChainMap c j hS hreg τ₁ τ₀ ≠ 0 ∧
        ∃ e : ℤˣ, cobordismMap c j hS hreg τ₁ τ₀ = (e : ℤ) • .id _ := by
  obtain ⟨⟨G, f, θ, h⟩, rfl, h0, -⟩ := exists_auxData_greatHopf
  have hg := (isProduct_productCobordism ⟨_, f, θ, h⟩).isGeometry
  obtain ⟨f, hf, h1, h2, -⟩ := exists_isTransverse h.2.2.1 isSingularModel_hopfModel hg
    (fun _ : Empty => ⟨_, f, θ, h⟩) (fun _ => h0) fun _ => hg
  let a : AuxData greatHopf hopfModel := ⟨_, f, _, hf⟩
  have hj := TangentField.isOrthogonalPart_hopfJ (a := a) rfl TangentFieldSanity.hopfField_toFun
  have hreg : ∀ c' ∈ a.productCobordism.bundles ∅, c'.IsTransverse := fun c' hc' => by
    obtain rfl := (CobordismData.bundles_empty _).le hc'
    exact h2 _ rfl rfl rfl rfl rfl
  obtain ⟨g⟩ := nonempty_homologyOfBoundary_greatHopf_equiv_int a TangentFieldSanity.hopfField
  refine ⟨a, TangentFieldSanity.hopfField, a.productCobordism,
    TangentFieldSanity.hopfField.cylinderStructure
    a.productCobordism.isSurface, hasNoClosedComponent_linkCylinder greatHopf, hreg,
    a.nonempty_baseFramings h1 _, ⟨g⟩, fun τ₁ τ₀ => ?_⟩
  obtain ⟨e, he⟩ := exists_cobordismMap_productCobordism_eq a h1 _ hreg hj τ₁ τ₀
  refine ⟨fun h => e.ne_zero ?_, e, he⟩
  have h3 : (e : ℤ) • g.symm 1 = 0 := DFunLike.congr_fun
    (he.symm.trans ((congrArg (inducedHom _ _) h).trans inducedHom_zero)) (g.symm 1)
  simpa using congrArg g h3

open FurtherNotions.HopfInstanton

/-- **The complex I-orientation of a product.**  For suitable auxiliary data of the Hopf link with
its arc the base point has two orientations.  An almost complex structure and two framings of the
base point give one of the two I-orientations of the product cobordism: that of the border without
unknowns and equations if the framings have one orientation, and the other one if they have opposite
orientations. -/
theorem exists_complexOrientation_hopf : ∃ (a : AuxData greatHopf hopfModel)
    (J : TangentField greatHopf.link) (c : CobordismData greatHopf.linkCylinder a a)
    (j : AlmostComplexStructure greatHopf.linkCylinder J J),
      (∃ o ∈ endOrientations a J a.basepoint, ∃ o' ∈ endOrientations a J a.basepoint,
        o.Nonempty ∧ o'.Nonempty ∧ o ≠ o') ∧
      ∀ o₁ ∈ endOrientations a J a.basepoint, ∀ o₀ ∈ endOrientations a J a.basepoint,
        ∀ τ₁ ∈ o₁, ∀ τ₀ ∈ o₀, let μ := c.complexOrientation j c.baseConnection τ₁ τ₀
          μ ∈ c.orientations ∧ ((∃ b ∈ μ, b.m = 0 ∧ b.n = 0) ↔ o₁ = o₀) := by
  obtain ⟨a, hG, hθ, ha, -, h0⟩ := exists_isNeutral
  obtain ⟨σ, ρ, hσ, hρ, he⟩ := exists_hasBaseSigns a hθ ha h0 _ _
    (TangentField.isOrthogonalPart_hopfJ hG TangentFieldSanity.hopfField_toFun) fun _ => rfl
  have hs := (a.hasSigns_endOperator ha TangentFieldSanity.hopfField a.isAdmissible.2.2.2.2.2.2).1
  have hne {o : Set (Border PairPath PairPath)}
      (ho : o ∈ endOrientations a TangentFieldSanity.hopfField a.basepoint) : o.Nonempty := by
    obtain ⟨⟨b, hb, rfl⟩, -⟩ := ho
    exact ⟨b, hb, SobolevData.hasRelSign_self hs.isLinear hb⟩
  obtain ⟨o, o', hoo, ho⟩ := Set.ncard_eq_two.1 (a.ncard_endOrientations ha
    TangentFieldSanity.hopfField a.isAdmissible.2.2.2.2.2.2 (.inr fun _ _ _ => rfl))
  have h1 : o ∈ endOrientations a TangentFieldSanity.hopfField a.basepoint := ho.ge (.inl rfl)
  have h2 : o' ∈ endOrientations a TangentFieldSanity.hopfField a.basepoint := ho.ge (.inr rfl)
  refine ⟨a, TangentFieldSanity.hopfField, a.productCobordism,
    TangentFieldSanity.hopfField.cylinderStructure a.productCobordism.isSurface,
    ⟨o, h1, o', h2, hne h1, hne h2, hoo⟩, fun o₁ h₁ o₀ h₀ τ₁ hτ₁ τ₀ hτ₀ => ?_⟩
  have k₁ := (hσ.eq_of_mem h₁.1 hτ₁ hτ₁).1
  have k₀ := (hσ.eq_of_mem h₀.1 hτ₀ hτ₀).1
  intro μ
  refine ⟨hρ.complexOrientation_mem hσ hσ k₁ k₀, ?_⟩
  have h1 : (∃ b ∈ μ, b.m = 0 ∧ b.n = 0) ↔ σ τ₁ * σ τ₀ = 1 := by
    simp only [μ, hρ.mem_complexOrientation hσ hσ k₁ k₀]
    refine ⟨fun ⟨b, ⟨_, hb⟩, hb'⟩ => hb.symm.trans (he b hb').2, fun h => ?_⟩
    obtain ⟨b, hb⟩ := CobordismSignSanity.empty_nonempty
    exact ⟨b, ⟨(he b hb).1, (he b hb).2.trans h.symm⟩, hb⟩
  rw [h1]
  refine ⟨fun h => ?_, ?_⟩
  · have h2 := hσ.hasRelSign k₁ k₀
    rw [h] at h2
    have h3 := (hs.mem_iff h₁.1 hτ₁).2 ⟨k₀, h2⟩
    exact Set.ext fun b => (hs.mem_iff h₁.1 h3).trans (hs.mem_iff h₀.1 hτ₀).symm
  · rintro rfl
    rw [(hσ.eq_of_mem h₁.1 hτ₁ hτ₀).2, Int.isUnit_mul_self (hσ.isUnit k₀)]

/-- For these data the framings of the base points and of the connection between them have signs. -/
theorem exists_hasSigns_hopf : ∃ (a : AuxData greatHopf hopfModel) (J : TangentField greatHopf.link)
    (j : AlmostComplexStructure greatHopf.linkCylinder J J),
      IsTame greatHopf.complement a.metric hopfModel a.perturbation ∧
        HasSigns ∅ a.productCobordism j := by
  obtain ⟨a, hG, hθ, ha, -, h0⟩ := exists_isNeutral
  obtain ⟨σ, ρ, hσ, hρ, -⟩ := exists_hasBaseSigns a hθ ha h0 _ _
    (TangentField.isOrthogonalPart_hopfJ hG TangentFieldSanity.hopfField_toFun) fun _ => rfl
  have h : HasSigns ∅ a.productCobordism
      (TangentFieldSanity.hopfField.cylinderStructure a.productCobordism.isSurface) :=
    ⟨σ, σ, hσ, hσ, fun c hc => ⟨ρ, (CobordismData.bundles_empty _).le hc ▸ hρ⟩⟩
  exact ⟨a, _, _, ha, h⟩

end Hopf

/-! ### Cubes of resolutions -/

section Cube

variable {P : Diagram.PD} {o : P.Orientation} (X : ResolutionCubeData P o)
  {v u : Fin P.numCrossings → Fin 2}

/-- **In a cube of resolutions every `m` is a chain map**, so the map of homology is the induced
one: it takes the class of a cycle of `K_v` to the class of its image. -/
theorem cobordismMap_resolutionCube (h : u < v) :
    let m := cobordismChainMap (X.cobordism v u h.le) (X.complex v u h.le)
      (X.hasNoClosedComponent v u h.le) (X.isRegular v u h.le)
      ⟨X.base v, X.base_isFraming v⟩ ⟨X.base u, X.base_isFraming u⟩
    let F := cobordismMap (X.cobordism v u h.le) (X.complex v u h.le)
      (X.hasNoClosedComponent v u h.le) (X.isRegular v u h.le)
      ⟨X.base v, X.base_isFraming v⟩ ⟨X.base u, X.base_isFraming u⟩
    (∀ x, floerDifferential (X.aux u) (X.field u) (m x) =
        m (floerDifferential (X.aux v) (X.field v) x)) ∧
      ∀ (x : (floerDifferential (X.aux v) (X.field v)).ker)
        (y : (floerDifferential (X.aux u) (X.field u)).ker),
        (y : FloerChain (X.aux u) (X.field u)) = m (x : FloerChain (X.aux v) (X.field v)) →
          F (NaturalSanity.cycleClass (floerDifferential (X.aux v) (X.field v)) x) =
            NaturalSanity.cycleClass (floerDifferential (X.aux u) (X.field u)) y :=
  have hc := X.cobordism_isTame v u h.le
  cobordismMap_cycleClass _ _ _ _ ⟨⟨hc.1, hc.2, X.isTame v, X.isTame u⟩,
    fun p hp => FurtherProofs.SingularCube.exists_isSurfaceFunctionOn_sheet X h 0 (by
      simpa [movedSurface, movedTime] using hp), X.model_flat v u h.le⟩
    (X.complex_isOrthogonal v u h.le).isOrthogonalPart _ _

end Cube

end CobordismMapSanity

end SingularInstanton

end
