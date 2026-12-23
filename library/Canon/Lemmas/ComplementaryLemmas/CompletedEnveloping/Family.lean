import Canon.Lemmas.ComplementaryLemmas.CompletedEnveloping.Deformation
import Canon.Lemmas.ComplementaryLemmas.CompletedEnveloping.Relation
import Canon.RepresentationTheory.GeometricLanglands.Satake.Normalization

/-!
# The completed enveloping algebras of all levels as a flat deformation

Let `c` and `b` be invariant symmetric bilinear forms on a Lie algebra `𝔤`. The completed enveloping
algebras of `𝔤((t))` of the levels `c + hb` form an algebra in which the parameter `h` is no zero
divisor, and its quotient by `h` is the completed enveloping algebra of level `c`.

* `ComplementaryLemmas.levelDeformation`: this statement.
* `ComplementaryLemmas.nontrivial_completedKacMoody`: the completed enveloping algebras are not zero.
* `ComplementaryLemmas.twistedEnvelopingFamily`: the family for the critical form `c`.
-/

noncomputable section

universe u v

open LieAlgebra LieModule.Cohomology
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace ComplementaryLemmas

section Extension

variable {k L M N : Type*} [CommRing k] [LieRing L] [LieAlgebra k L] [AddCommGroup M] [Module k M]
  [AddCommGroup N] [Module k N] {α : twoCocycle k L (TrivialLieModule k L M)}
  {β : twoCocycle k L (TrivialLieModule k L N)} (φ : M →ₗ[k] N)

/-- A linear map that takes one cocycle to another, as a homomorphism of the central extensions. -/
def extensionMap (h : ∀ x y, TrivialLieModule.equiv k L N (β.1 x y) =
    φ (TrivialLieModule.equiv k L M (α.1 x y))) : ofTwoCocycle α →ₗ⁅k⁆ ofTwoCocycle β where
  toFun e := ofProd β (((ofProd α).symm e).1, (TrivialLieModule.equiv k L N).symm
    (φ (TrivialLieModule.equiv k L M ((ofProd α).symm e).2)))
  map_add' x y := congrArg (ofProd β) (Prod.ext rfl (map_add φ _ _))
  map_smul' c x := congrArg (ofProd β) (Prod.ext rfl (map_smul φ c _))
  map_lie' {x y} := by
    have h1 : ((ofProd α).symm ⁅x, y⁆).2 = α.1 ((ofProd α).symm x).1 ((ofProd α).symm y).1 := by
      rw [bracket_ofTwoCocycle, Equiv.symm_apply_apply, trivial_lie_zero L (TrivialLieModule k L M),
        trivial_lie_zero L (TrivialLieModule k L M), add_zero, sub_zero]
      rfl
    refine congrArg (ofProd β) (Prod.ext rfl ?_)
    simp only [trivial_lie_zero, add_zero, sub_zero, h1]
    exact (h _ _).symm

end Extension

variable {k : Type u} [Field k] {g : Type v} [LieRing g] [LieAlgebra k g]

/-- The subspaces `t^n 𝔤[[t]]` are Lie subalgebras. -/
theorem lie_mem_congruence {n : ℕ} {u w : formalLoopAlgebra k g}
    (hu : u ∈ FormalLoopAlgebra.congruence k g n) (hw : w ∈ FormalLoopAlgebra.congruence k g n) :
    ⁅u, w⁆ ∈ FormalLoopAlgebra.congruence k g n := by
  refine KacMoodyModules.congruence_induction
    (P := fun u => ⁅u, w⁆ ∈ FormalLoopAlgebra.congruence k g n)
    (by rw [loop_zero_lie]; exact zero_mem _)
    (fun u v hu hv => by rw [loop_add_lie]; exact add_mem hu hv) (fun f x hf => ?_) hu
  refine KacMoodyModules.congruence_induction
    (P := fun w => ⁅f ⊗ₜ[k] x, w⁆ ∈ FormalLoopAlgebra.congruence k g n)
    (by rw [loop_lie_zero]; exact zero_mem _)
    (fun u v hu hv => by rw [loop_lie_add]; exact add_mem hu hv) (fun h y hh => ?_) hw
  rw [ExtendScalars.bracket_tmul]
  exact Sugawara.tmul_mem_congruence _ _ fun m hm =>
    KacMoodyModules.coeff_mul_eq_zero hf hh (by omega)

variable [CharZero k] {c b : LinearMap.BilinForm k g} {hc : c.lieInvariant g} {hcs : c.IsSymm}
  {hb : b.lieInvariant g} {hbs : b.IsSymm}

variable (c b hc hcs hb hbs) in
/-- The cocycle of the completed enveloping algebras of the levels `c + hb`. -/
abbrev familyCocycle : twoCocycle k (formalLoopAlgebra k g)
    (TrivialLieModule k (formalLoopAlgebra k g) (k × k)) :=
  cocyclePair (kacMoodyCocycle k g c hc hcs) (kacMoodyCocycle k g b hb hbs)

/-- The cocycle vanishes on `𝔤[[t]]`. -/
theorem familyCocycle_eq_zero {n : ℕ} {u w : formalLoopAlgebra k g}
    (hu : u ∈ FormalLoopAlgebra.congruence k g n) (hw : w ∈ FormalLoopAlgebra.congruence k g n) :
    (familyCocycle c b hc hcs hb hbs).1 u w = 0 :=
  have hu := congruence_antitone k g (Nat.zero_le n) hu
  have hw := congruence_antitone k g (Nat.zero_le n) hw
  Prod.ext (KacMoodyModules.cocycleMap_congruence_zero hu hw)
    (KacMoodyModules.cocycleMap_congruence_zero hu hw)

/-- The subspaces `t^n 𝔤[[t]]` of the central extension are Lie subalgebras. -/
theorem lie_mem_map_congruence {n : ℕ} {x y : ofTwoCocycle (familyCocycle c b hc hcs hb hbs)}
    (hx : x ∈ (FormalLoopAlgebra.congruence k g n).map (sectionMap _))
    (hy : y ∈ (FormalLoopAlgebra.congruence k g n).map (sectionMap _)) :
    ⁅x, y⁆ ∈ (FormalLoopAlgebra.congruence k g n).map (sectionMap _) := by
  obtain ⟨u, hu, rfl⟩ := hx
  obtain ⟨w, hw, rfl⟩ := hy
  rw [lie_sectionMap, familyCocycle_eq_zero hu hw]
  exact add_mem ⟨_, lie_mem_congruence hu hw, rfl⟩ (zero_mem _)

variable (c b hc hcs hb hbs) in
/-- The homomorphism of central extensions that forgets the parameter `h`. -/
abbrev forgetParameter : ofTwoCocycle (familyCocycle c b hc hcs hb hbs) →ₗ⁅k⁆
    FormalAffineKacMoody k g c hc hcs :=
  extensionMap (LinearMap.fst k k k) fun _ _ => rfl

/-- The elements that vanish without the parameter are the multiples of the parameter. -/
theorem forgetParameter_eq_zero_iff {x : ofTwoCocycle (familyCocycle c b hc hcs hb hbs)} :
    forgetParameter c b hc hcs hb hbs x = 0 ↔
      ∃ r : k, x = r • (centralElement (familyCocycle c b hc hcs hb hbs) ((0, 1) : k × k)).1 := by
  obtain ⟨u, r, s⟩ := x
  constructor
  · intro h
    have h1 : (u, r) = ((0, 0) : formalLoopAlgebra k g × k) :=
      congrArg (ofProd (kacMoodyCocycle k g c hc hcs)).symm h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
    exact ⟨s, congrArg (ofProd (familyCocycle c b hc hcs hb hbs))
      (Prod.ext (smul_zero s).symm (Prod.ext (mul_zero s).symm (mul_one s).symm))⟩
  · rintro ⟨a, h⟩
    rw [h, map_smul]
    exact smul_zero a

/-- A combination of the central elements `1` and `h` in terms of its coefficients. -/
theorem smul_centralElement_add (r s : k) :
    r • (centralElement (familyCocycle c b hc hcs hb hbs) ((1, 0) : k × k)).1 +
      s • (centralElement (familyCocycle c b hc hcs hb hbs) ((0, 1) : k × k)).1 =
      (centralElement (familyCocycle c b hc hcs hb hbs) ((r, s) : k × k)).1 := by
  rw [← centralElement_smul_add_smul]
  simp

variable (c b hc hcs hb hbs) in
/-- The completed enveloping algebra of the levels `c + hb` as a deformation of the completed
enveloping algebra of level `c` with the parameter `h`. -/
def levelDeformation : FlatDeformation (CompletedKacMoodyFamily k g c b hc hcs hb hbs)
    (CompletedKacMoody k g c hc hcs) :=
  LieFiltration.deformation (h := centralElement _ ((0, 1) : k × k))
    (f := forgetParameter c b hc hcs hb hbs) rfl
    (fun y => ⟨ofProd _ (((ofProd _).symm y).1, (((ofProd _).symm y).2, 0)), rfl⟩)
    (fun _ => forgetParameter_eq_zero_iff)
    (fun _ => (Submodule.map_comp _ _ _).symm.trans (congrArg (Submodule.map · _) rfl))
    (fun _ _ hx _ hy => lie_mem_map_congruence hx hy)
    (LinearIndependent.pair_iff.mpr fun r s h => by
      rw [smul_centralElement_add] at h
      exact Prod.mk.inj (Prod.mk.inj (congrArg (ofProd _).symm h)).2)
    (Submodule.disjoint_def.mpr fun x hx hx' => by
      obtain ⟨r, s, rfl⟩ := Submodule.mem_span_pair.mp hx
      obtain ⟨u, -, hu⟩ := hx'
      rw [smul_centralElement_add] at hu ⊢
      have h1 := congrArg (ofProd (familyCocycle c b hc hcs hb hbs)).symm hu
      exact congrArg (ofProd (familyCocycle c b hc hcs hb hbs))
        (Prod.ext rfl (congrArg Prod.snd h1).symm))

variable (c hc hcs) in
/-- The completed enveloping algebra of each level is not zero, as the vacuum vector is not zero. -/
theorem nontrivial_completedKacMoody : Nontrivial (CompletedKacMoody k g c hc hcs) := by
  refine ⟨1, 0, fun h => KacMoodyModules.vacuum_ne_zero (κ := c) (hκ := hc) (hκs := hcs) ?_⟩
  let F := loopFiltration k g (kacMoodyCocycle k g c hc hcs) fun w =>
    (exists_lie_mem_congruence k g w 0).imp fun _ h u hu => (h u hu).2 c
  have h1 : (1 : F.TopologicalEnveloping (FormalAffineKacMoody.one k g c hc hcs)) ∈
      F.idealSubgroup (FormalAffineKacMoody.one k g c hc hcs) 0 := by
    rw [← coe_mem_closure_image ((F.hasBasis_idealSubgroup _).mem_of_mem trivial),
      UniformSpace.Completion.coe_one, h]
    exact subset_closure ⟨0, zero_mem _, UniformSpace.Completion.coe_zero⟩
  refine (Submodule.Quotient.mk_eq_zero _).mpr ?_
  have h2 : F.leftIdeal (FormalAffineKacMoody.one k g c hc hcs) 0 =
      Submodule.span (FormalAffineKacMoody.Enveloping k g c hc hcs)
        (FormalAffineKacMoody.loop k g c hc hcs '' FormalLoopAlgebra.congruence k g 0) := by
    rw [LieFiltration.leftIdeal, Ideal.span]
    exact congrArg _ (Set.image_image _ _ _)
  exact h2 ▸ h1

variable (c b hc hcs hb hbs) in
/-- The completed enveloping algebra of the levels `c + hb` is not zero. -/
theorem nontrivial_completedKacMoodyFamily :
    Nontrivial (CompletedKacMoodyFamily k g c b hc hcs hb hbs) :=
  have := nontrivial_completedKacMoody c hc hcs
  (levelDeformation c b hc hcs hb hbs).π_surjective.nontrivial

variable (hb hbs) in
/-- The completed enveloping algebras of the levels `c + hb` for the critical form `c`. -/
def twistedEnvelopingFamily [FiniteDimensional k g] : TwistedEnvelopingFamily k g b
    (CompletedKacMoodyFamily k g (kacMoodyForm k g) b (kacMoodyForm_lieInvariant k g)
      (kacMoodyForm_isSymm k g) hb hbs)
    (CompletedKacMoody k g (kacMoodyForm k g) (kacMoodyForm_lieInvariant k g)
      (kacMoodyForm_isSymm k g)) where
  toFlatDeformation := levelDeformation (kacMoodyForm k g) b _ _ hb hbs
  lieInvariant := hb
  isSymm := hbs
  equiv := AlgEquiv.refl
  equiv_parameter := rfl

end ComplementaryLemmas
