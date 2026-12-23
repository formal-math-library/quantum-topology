/-
Tests for Y_k-equivalence of homology cylinders.
-/
import Canon.FiniteTypeFoundations.CylinderLie.YEquivalence
import Canon.Lemmas.FiniteTypeFoundations.CobordismClasses
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.Congruence
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.DiscCylinders
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.SideTwist
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.SurgeryCylinder
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.TwistedProduct
import Canon.Lemmas.FiniteTypeFoundations.Topology.YkSurgeryKernel
import Canon.Lemmas.FurtherTheory.HomologyCylinders.NodeSplit.Descent
import Canon.Lemmas.FurtherTheory.HomologyCylinders.YSurgeryOrder

/-!
# Tests for `Y_k`-equivalence of homology cylinders

* It is the equivalence relation on the homology cylinders that the surgeries along connected
  claspers with `k` nodes generate, and products of equivalent cylinders are equivalent.
* The relations are nested: the one for `l` is contained in that for `k` when `1 ≤ k ≤ l`.
* Surgery along one Y-graph in the product `F_g × [-1, 1]`, for `g ≥ 3`, gives a cylinder which is
  `Y_1`-equivalent to the product, while none of its powers is `Y_k`-equivalent to the product for
  any `k ≥ 2`.  So the number of nodes matters.
* Elements of the Torelli group whose mapping cylinders are `Y_k`-equivalent to the product for no
  `k ≥ 2`, in genus two and more.
* An invariant for `k ≥ 2`: the flat bundles over the boundary, with a structure group of class two,
  that extend to the cylinder.
* Over the disc: surgery on the cube along a Y-graph and along an H-graph with twisted leaves gives
  other cylinders, equivalent to the cube for `k = 1` and for `k = 2`.
* For `k = 0` it is equality.
-/

noncomputable section

open FurtherTheory.HomologyCylinders
open scoped commutatorElement

namespace FiniteTypeFoundations.CylinderLie.YEquivalenceSanity

variable {g : ℕ}

/-- It is an equivalence relation. -/
theorem equivalence (k : ℕ) : Equivalence (YEquivalent (g := g) k) :=
  ⟨fun _ => .refl _, fun h => .symm _ _ h, fun h h' => .trans _ _ _ h h'⟩

/-- One surgery between two homology cylinders gives equivalent classes, in both directions. -/
theorem of_isYkSurgery (k : ℕ) {M N : Cobordism g g} (hM : M.IsHomologyCylinder)
    (hN : N.IsHomologyCylinder) (h : M.IsYkSurgery k N) :
    YEquivalent k (Cylinder.mk M hM) (Cylinder.mk N hN) ∧
      YEquivalent k (Cylinder.mk N hN) (Cylinder.mk M hM) := by
  have h' : YEquivalent k (Cylinder.mk M hM) (Cylinder.mk N hN) :=
    .rel _ _ ⟨M, N, rfl, rfl, h⟩
  exact ⟨h', .symm _ _ h'⟩

/-- Surgery along a Y-graph joins `Y_1`-equivalent homology cylinders. -/
theorem of_isYGraphSurgery {M N : Cobordism g g} (hM : M.IsHomologyCylinder)
    (hN : N.IsHomologyCylinder) (h : M.IsYGraphSurgery N) :
    YEquivalent 1 (Cylinder.mk M hM) (Cylinder.mk N hN) :=
  (of_isYkSurgery 1 hM hN (Cobordism.IsYGraphSurgery.isYkSurgery_one h)).1

/-- There are no surgeries without nodes, so `Y_0`-equivalence is equality. -/
theorem eq_of_zero {x y : Cylinder g} (h : YEquivalent 0 x y) : x = y :=
  Subtype.ext (YkEquivalent.eq_of_zero h)

/-- **Stacking**: products of equivalent homology cylinders are equivalent. -/
theorem mul (k : ℕ+) {x x' y y' : Cylinder g} (hx : YEquivalent k x x')
    (hy : YEquivalent k y y') : YEquivalent k (x * y) (x' * y') :=
  yEquivalent_mul k hx hy

/-- **The relations are nested**, so they filter the monoid: for `1 ≤ k ≤ l` homology cylinders
which are `Y_l`-equivalent are `Y_k`-equivalent. -/
theorem of_le {k l : ℕ} (hk : 1 ≤ k) (hkl : k ≤ l) {x y : Cylinder g} (h : YEquivalent l x y) :
    YEquivalent k x y :=
  ykEquivalent_of_le hk hkl h

/-- **`Y_1` is coarser than all other `Y_k`**: one surgery along a Y-graph in the product over `F_g`
gives, for `g ≥ 3`, a homology cylinder which is `Y_1`-equivalent to the product and has infinite
order modulo `Y_k`-equivalence for every `k ≥ 2`. -/
theorem exists_isYGraphSurgery_infinite_order (hg : 3 ≤ g) :
    ∃ (N : Cobordism g g) (hN : N.IsHomologyCylinder),
      (Cobordism.identity g).IsYGraphSurgery N ∧ YEquivalent 1 (Cylinder.mk N hN) 1 ∧
        ∀ n : ℕ, n ≠ 0 → ∀ k, 2 ≤ k → ¬ YEquivalent k (Cylinder.mk N hN ^ n) 1 := by
  obtain ⟨N, hN, h, h'⟩ := exists_isYGraphSurgery_forall_pow_not_yEquivalent hg
  exact ⟨N, hN, h, .symm _ _ (of_isYGraphSurgery (Cobordism.firstHomologyMap_identity_ends g) hN h),
    h'⟩

/-- **The Torelli group**: in genus two and more the mapping cylinder of some homeomorphism which
fixes the rim and acts trivially on the first homology, a homology cylinder, is `Y_k`-equivalent to
the product for no `k ≥ 2`. -/
theorem exists_torelli_not_yEquivalent (hg : 2 ≤ g) :
    ∃ (φ : standardSurface g ≃ₜ standardSurface g) (hφ : FixesRim φ)
      (h : firstHomologyMap (φ : C(standardSurface g, standardSurface g)) = LinearMap.id),
      ∀ k, 2 ≤ k → ¬ YEquivalent k (Cylinder.mk (Cobordism.mappingCylinder φ hφ)
        (Cobordism.isHomologyCylinder_mappingCylinder hφ h)) 1 := by
  obtain ⟨φ, p, τ, hφ, h1, hp, hx, w, hw⟩ :=
    exists_push_transport hg (⟨1, 0, 0⟩ : HeisenbergInt) ⟨0, 1, 0⟩
  refine ⟨φ, hφ, h1, fun k hk h => ?_⟩
  have h2 := toFun_map_eq_of_extendsTo ((extendsTo_iff_of_yEquivalent (by omega) hk
    commutator_commutator_heisenberg h rfl rfl (productTransport τ)).2 (extendsTo_identity τ)) hp w
  rw [hx, hw] at h2
  simpa [HeisenbergInt.mul_a, HeisenbergInt.mul_c, HeisenbergInt.inv_b, HeisenbergInt.inv_c] using
    congrArg HeisenbergInt.c h2

/-- **An invariant for `k ≥ 2`**: if two homology cylinders are `Y_k`-equivalent, then the same flat
bundles over the boundary, with a given structure group of class two, extend to them. -/
theorem extendsTo_iff (hg : 1 ≤ g) {k : ℕ} (hk : 2 ≤ k) {H : Type} [Group H]
    (hH : ∀ a b c : H, ⁅⁅a, b⁆, c⁆ = 1) {M N : Cobordism g g} (hM : M.IsHomologyCylinder)
    (hN : N.IsHomologyCylinder) (h : YEquivalent k (Cylinder.mk M hM) (Cylinder.mk N hN))
    (θ : PathTransport (modelSurface g g) H) : ExtendsTo θ M ↔ ExtendsTo θ N :=
  extendsTo_iff_of_yEquivalent hg hk hH h rfl rfl θ

/-- **Example over the disc**: surgery on the cube along a Y-graph with twisted leaves gives another
homology cylinder, `Y_1`-equivalent to the product. -/
theorem exists_yEquivalent_one_ne : ∃ y : Cylinder 0, y ≠ 1 ∧ YEquivalent 1 1 y := by
  obtain ⟨M, N, hM, hN, h1, h, hne⟩ := exists_discCylinder_surgery
  have e : Cylinder.mk M hM = 1 := Subtype.ext h1
  exact ⟨.mk N hN, fun h' => hne (congrArg Subtype.val (h'.trans e.symm)),
    e ▸ (of_isYkSurgery 1 hM hN h).1⟩

/-- **Example over the disc**: surgery on the cube along an H-graph, with two nodes and four twisted
leaves, gives another homology cylinder, `Y_2`-equivalent to the product. -/
theorem exists_yEquivalent_two_ne : ∃ y : Cylinder 0, y ≠ 1 ∧ YEquivalent 2 1 y := by
  obtain ⟨M, N, hM, hN, h1, h, hne⟩ := exists_discCylinder_surgery_two
  have e : Cylinder.mk M hM = 1 := Subtype.ext h1
  exact ⟨.mk N hN, fun h' => hne (congrArg Subtype.val (h'.trans e.symm)),
    e ▸ (of_isYkSurgery 2 hM hN h).1⟩

/-- **Non-example**: the product and the product with the side turned once are not
`Y_0`-equivalent. -/
theorem exists_not_yEquivalent_zero (i : Fin g) :
    ∃ x y : Cylinder g, ¬ YEquivalent 0 x y := by
  obtain ⟨N, hN, hne⟩ := exists_sideTurned i
  exact ⟨.mk N hN, .mk _ (Cobordism.firstHomologyMap_identity_ends g),
    fun h => hne (Cobordism.equivalent_of_mk_eq (congrArg Subtype.val (eq_of_zero h)))⟩

/-- **No chain of surgeries leaves the condition on the ends**, for any `k`: on a cobordism joined
to a homology cylinder the two inclusions induce one injective map in first homology. -/
theorem ends_of_ykEquivalent {k : ℕ} (x : Cylinder g) {N : Cobordism g g}
    (h : YkEquivalent k x.1 (Quot.mk _ N)) :
    Function.Injective (firstHomologyMap N.top) ∧
      firstHomologyMap N.top = firstHomologyMap N.bottom := by
  obtain ⟨M, hM, ⟨ht, -⟩, -, he⟩ := x.2
  rw [← hM] at h
  have hd : ∀ (L : Cobordism g g) (a b : SingularHomology.integralH1 (standardSurface g)),
      SingularHomology.integralH1.map L.param (SingularHomology.integralH1.map (modelTop g g) a -
        SingularHomology.integralH1.map (modelBottom g g) b) =
      SingularHomology.integralH1.map L.top a - SingularHomology.integralH1.map L.bottom b :=
    fun L a b => by
    rw [map_sub, ← SingularHomology.integralH1.map_comp_apply,
      ← SingularHomology.integralH1.map_comp_apply]
    rfl
  refine ⟨(injective_iff_map_eq_zero _).2 fun a ha => ht ?_, LinearMap.ext fun a => ?_⟩
  · have h1 := (YkEquivalent.param_eq_zero_iff h _).2 (by
      rw [hd N a 0, map_zero, sub_zero]; exact ha)
    rw [hd M a 0, map_zero, sub_zero] at h1
    rw [map_zero]; exact h1
  · have h1 := (YkEquivalent.param_eq_zero_iff h _).1 (by
      rw [hd M a a]; exact sub_eq_zero.2 (LinearMap.congr_fun he a))
    rw [hd N a a] at h1
    exact sub_eq_zero.1 h1

/-- **Non-example for every `k`**: the twisted product, a cobordism from `F_g` to itself, is
`Y_k`-equivalent to no homology cylinder. -/
theorem exists_not_ykEquivalent (i : Fin g) :
    ∃ c : CobordismClass g g, ∀ (x : Cylinder g) (k : ℕ), ¬ YkEquivalent k x.1 c := by
  obtain ⟨N, -, -, hne⟩ := exists_twistedProduct i
  exact ⟨Quot.mk _ N, fun x k h => hne (ends_of_ykEquivalent x h).2⟩

/-- **The chain stays among the homology cylinders**: what surgeries join to a homology cylinder
is one. -/
theorem isHomologyCylinder_of_ykEquivalent {k : ℕ} (x : Cylinder g) {N : Cobordism g g}
    (h : YkEquivalent k x.1 (Quot.mk _ N)) : N.IsHomologyCylinder := by
  obtain ⟨M, hM, hcyl⟩ := x.2
  rw [← hM] at h
  exact h.isHomologyCylinder hcyl

/-- **The source's relation**: it is the equivalence relation on `C` generated by the surgeries
between homology cylinders. -/
theorem yEquivalent_iff_generated (k : ℕ) (x y : Cylinder g) :
    YEquivalent k x y ↔ Relation.EqvGen (fun a b : Cylinder g => ∃ M N : Cobordism g g,
      ∃ (hM : M.IsHomologyCylinder) (hN : N.IsHomologyCylinder),
        a = Cylinder.mk M hM ∧ b = Cylinder.mk N hN ∧ M.IsYkSurgery k N) x y := by
  constructor
  · intro h
    have hmem : ∀ (c : CobordismClass g g) (z : Cylinder g), YkEquivalent k z.1 c →
        ∃ w : Cylinder g, w.1 = c := by
      rintro ⟨N⟩ z hz
      exact ⟨.mk N (isHomologyCylinder_of_ykEquivalent z hz), rfl⟩
    suffices key : ∀ a b, YkEquivalent k a b → ∀ z w : Cylinder g, z.1 = a → w.1 = b →
        Relation.EqvGen _ z w from key _ _ h x y rfl rfl
    intro a b hab
    induction hab with
    | rel a b hab =>
      intro z w hz hw
      obtain ⟨M, N, hMa, hNb, hMN⟩ := hab
      have hM : M.IsHomologyCylinder := isHomologyCylinder_of_ykEquivalent z (k := k)
        (by rw [hz, ← hMa]; exact .refl _)
      have hN : N.IsHomologyCylinder := isHomologyCylinder_of_ykEquivalent w (k := k)
        (by rw [hw, ← hNb]; exact .refl _)
      exact .rel _ _ ⟨M, N, hM, hN, Subtype.ext (hz.trans hMa.symm),
        Subtype.ext (hw.trans hNb.symm), hMN⟩
    | refl a =>
      intro z w hz hw
      rw [Subtype.ext (hz.trans hw.symm)]
      exact .refl _
    | symm _ _ _ ih => exact fun z w hz hw => .symm _ _ (ih w z hw hz)
    | trans a b c hab hbc ih ih' =>
      intro z w hz hw
      obtain ⟨v, hv⟩ := hmem b z (hz ▸ hab)
      exact .trans _ v _ (ih z v hz hv) (ih' v w hv hw)
  · intro h
    induction h with
    | rel a b hab =>
      obtain ⟨M, N, hM, hN, rfl, rfl, hMN⟩ := hab
      exact (of_isYkSurgery k hM hN hMN).1
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'

end FiniteTypeFoundations.CylinderLie.YEquivalenceSanity

end
