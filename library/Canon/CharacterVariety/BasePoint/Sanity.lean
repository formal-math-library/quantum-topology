/-
Tests for classes of homomorphisms of a fundamental group read at another base point.
-/
import Canon.CharacterVariety.BasePoint
import Canon.AlgebraicGeometry.CharacterVariety.Goldman
import Canon.CharacterVariety.HomVariety.Sanity
import Canon.Lemmas.FundamentalGroup.TorusHomKlein
import Canon.Lemmas.Matrix.UnipotentConj
import Canon.Lemmas.Topology.HomotopyGroupTrivial

/-!
# Tests for the representatives of a class at a point

Properties of the class `[φ]`: two homomorphisms have the same class exactly when one element of
`G` conjugates one into the other; conjugating `φ`, or composing it with an inner automorphism of
`π`, does not change `[φ]`; for commutative `G` the classes are the homomorphisms; a function on
`G` invariant under conjugation gives a function on classes; the quotient agrees with the
library's `CharacterVariety.HomQuotient`.

Properties of the representatives at a point: the explicit condition; the path used does not
matter; at the base point they are the members of the class; they exist exactly when the point is
joined to the base point, and then form exactly one conjugacy class, in bijection with the
classes at the base point; reading a class at `p` and then at `q` is reading it at `q`; values of
invariant functions do not depend on the representative; a loop at `p` changes a representative
by a conjugation; for commutative `G` there is one representative.

Examples on the torus `Circle × Circle`: the homomorphism of a commuting pair `(u, v)` at `p`
represents the class of the homomorphism of `(u, v)` at any other point, and the representatives
are the homomorphisms of the pairs conjugate to `(u, v)` by one element, and send the loop with
winding numbers `(m, n)` to a conjugate of `u ^ m * v ^ n`; for the circle group there is one
representative; two transpositions of three points; the upper unipotent matrix of `SL(2, ℝ)`
and the inverse of the lower one.

Non-examples: a 3-cycle against a transposition; the upper and the lower unipotent matrices of
`SL(2, ℝ)`; two Klein four-groups of permutations of six points whose homomorphisms take
conjugate values on every loop; a point of the other torus in a disjoint union of two tori.
-/

namespace CharacterVariety

namespace HomModConj

open FundamentalGroup
open scoped Manifold

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}

section Classes

variable {π G : Type u} [Group π] [Group G] [TopologicalSpace G] [ChartedSpace H G]

/-- Property: two homomorphisms have the same class `[φ] = [ψ]` exactly when `ψ = g φ g⁻¹` for
one element `g` of `G`. -/
theorem mk_eq_mk_iff {φ ψ : π →* G} : mk I φ = mk I ψ ↔ ∃ g : G, ∀ a, ψ a = g * φ a * g⁻¹ :=
  Quotient.eq

/-- Property: every element of `Hom(π, G)/G` is the class of a homomorphism. -/
theorem mk_surjective : Function.Surjective (mk I : (π →* G) → HomModConj π I G) :=
  Quotient.mk_surjective

/-- Property: conjugating a homomorphism by an element of `G` does not change its class. -/
theorem mk_conj_comp (g : G) (φ : π →* G) : mk I ((MulAut.conj g).toMonoidHom.comp φ) = mk I φ :=
  (mk_eq_mk_iff.2 ⟨g, fun _ => rfl⟩).symm

/-- Property: composing a homomorphism with an inner automorphism of `π` does not change its
class. -/
theorem mk_comp_conj (b : π) (φ : π →* G) : mk I (φ.comp (MulAut.conj b).toMonoidHom) = mk I φ :=
  (mk_eq_mk_iff.2 ⟨φ b, fun a => by
    rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, map_mul, map_mul,
      map_inv]⟩).symm

/-- Value: the trivial homomorphism is alone in its class. -/
theorem mk_eq_mk_one_iff {φ : π →* G} : mk I φ = mk I 1 ↔ φ = 1 := by
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  obtain ⟨g, hg⟩ := mk_eq_mk_iff.1 h
  ext a
  have := hg a
  rw [MonoidHom.one_apply] at this
  rw [MonoidHom.one_apply, ← mul_right_inj g, ← mul_left_inj g⁻¹, ← this, mul_one,
    mul_inv_cancel]

/-- Property: when the target is commutative, distinct homomorphisms have distinct classes. -/
theorem mk_injective_of_commGroup {A : Type u} [CommGroup A] [TopologicalSpace A]
    [ChartedSpace H A] :
    Function.Injective (mk I : (π →* A) → HomModConj π I A) := fun φ ψ h => by
  obtain ⟨g, hg⟩ := mk_eq_mk_iff.1 h
  ext a
  rw [hg a, mul_comm, inv_mul_cancel_left]

/-- Property: a function on `G` that is invariant under conjugation, evaluated on the image of a
fixed element of `π`, takes the same value on all homomorphisms of a class. -/
theorem apply_eq_of_mk_eq {R : Type*} (f : G → R) (hf : ∀ g x, f (g * x * g⁻¹) = f x)
    {φ ψ : π →* G} (h : mk I φ = mk I ψ) (a : π) : f (φ a) = f (ψ a) := by
  obtain ⟨g, hg⟩ := mk_eq_mk_iff.1 h
  rw [hg a, hf]

/-- Link: `Hom(π, G)/G` is the library's `CharacterVariety.HomQuotient π G`, the class `[φ]`
being `CharacterVariety.repClass φ`. -/
theorem exists_equiv_homQuotient :
    ∃ e : HomModConj π I G ≃ HomQuotient π G, ∀ φ, e (mk I φ) = repClass φ :=
  ⟨Quotient.congr (Equiv.refl _) fun _ _ => Iff.rfl, fun _ => rfl⟩

/-- Property: `Hom(π, G)/G` is the quotient space of the variety `Hom(π, G)`. -/
theorem isQuotientMap_mk :
    Topology.IsQuotientMap fun φ : homVariety π I G => mk I (homSpace.toHom φ) :=
  @isQuotientMap_quotient_mk' (homVariety π I G) _ (HomModConj.setoid π G)

/-- Non-example: for the infinite cyclic group and the circle the quotient space is not discrete:
the class of the trivial homomorphism alone is not open. -/
theorem not_isOpen_singleton_mk_one :
    ¬ IsOpen ({mk (𝓡 1) 1} : Set (HomModConj (Multiplicative ℤ) (𝓡 1) Circle)) := by
  intro h
  refine not_isOpen_setOf_apply_eq_one ?_
  refine (congrArg IsOpen (Set.ext fun φ => ?_)).mp
    (h.preimage (isQuotientMap_mk (π := Multiplicative ℤ) (I := 𝓡 1) (G := Circle)).continuous)
  change mk (𝓡 1) (homSpace.toHom φ) = mk (𝓡 1) 1 ↔
    homSpace.toHom φ (Multiplicative.ofAdd 1) = 1
  refine mk_eq_mk_one_iff.trans ⟨fun e => by rw [e, MonoidHom.one_apply], fun e => ?_⟩
  exact MonoidHom.ext_mint (e.trans (MonoidHom.one_apply _).symm)

end Classes

section Representatives

variable {S G : Type u} [TopologicalSpace S] [Group G] [TopologicalSpace G] [ChartedSpace H G]
  {x₀ p : S}

/-- Property: the path does not matter.  For any path `γ` from `x₀` to `p`, a homomorphism `ψ` of
`π₁(S, p)` represents the class `c` at `p` exactly when `ψ`, read at `x₀` along `γ`, is in
`c`. -/
theorem mem_representativesAt_iff_of_path {c : HomModConj (FundamentalGroup S x₀) I G}
    (γ : Path x₀ p) {ψ : FundamentalGroup S p →* G} :
    ψ ∈ c.representativesAt p ↔
      mk I (ψ.comp (fundamentalGroupMulEquivOfPath γ).toMonoidHom) = c := by
  refine ⟨fun ⟨δ, hδ⟩ => ?_, fun h => ⟨γ, h⟩⟩
  rw [← hδ]
  exact mk_eq_mk_iff.2 (exists_forall_apply_mulEquivOfPath_eq_conj γ δ ψ)

/-- Property: the explicit condition along a given path `γ` from `x₀` to `p`.  The homomorphism
`ψ` represents `[φ]` at `p` exactly when some `g` in `G` satisfies `ψ(γ⁻¹ a γ) = g φ(a) g⁻¹` for
all classes of loops `a` at `x₀`. -/
theorem mem_representativesAt_mk_iff_of_path {φ : FundamentalGroup S x₀ →* G} (γ : Path x₀ p)
    {ψ : FundamentalGroup S p →* G} :
    ψ ∈ (mk I φ).representativesAt p ↔
      ∃ g : G, ∀ a, ψ (fundamentalGroupMulEquivOfPath γ a) = g * φ a * g⁻¹ := by
  rw [mem_representativesAt_iff_of_path γ, eq_comm, mk_eq_mk_iff]
  rfl

/-- Property: the explicit condition.  The homomorphism `ψ` represents `[φ]` at `p` exactly when
there are a path `γ` from `x₀` to `p` and `g` in `G` with `ψ(γ⁻¹ a γ) = g φ(a) g⁻¹` for all
classes of loops `a` at `x₀`. -/
theorem mem_representativesAt_mk_iff {φ : FundamentalGroup S x₀ →* G}
    {ψ : FundamentalGroup S p →* G} :
    ψ ∈ (mk I φ).representativesAt p ↔
      ∃ (γ : Path x₀ p) (g : G), ∀ a, ψ (fundamentalGroupMulEquivOfPath γ a) = g * φ a * g⁻¹ :=
  ⟨fun h => let ⟨γ, _⟩ := h; ⟨γ, (mem_representativesAt_mk_iff_of_path γ).1 h⟩,
    fun ⟨γ, h⟩ => (mem_representativesAt_mk_iff_of_path γ).2 h⟩

/-- Value: at the base point itself, the representatives of a class are its members. -/
theorem mem_representativesAt_self_iff {c : HomModConj (FundamentalGroup S x₀) I G}
    {ψ : FundamentalGroup S x₀ →* G} : ψ ∈ c.representativesAt x₀ ↔ mk I ψ = c := by
  rw [mem_representativesAt_iff_of_path (Path.refl x₀)]
  have h : ψ.comp (fundamentalGroupMulEquivOfPath (Path.refl x₀)).toMonoidHom = ψ :=
    MonoidHom.ext fun a => congrArg ψ (fundamentalGroupMulEquivOfPath_refl a)
  rw [h]

/-- Value: at the base point, the representatives of `[φ]` are the conjugates `g φ g⁻¹` of
`φ`. -/
theorem representativesAt_mk_self (φ : FundamentalGroup S x₀ →* G) :
    (mk I φ).representativesAt x₀ = {ψ | ∃ g : G, ∀ a, ψ a = g * φ a * g⁻¹} :=
  Set.ext fun _ => mem_representativesAt_self_iff.trans (eq_comm.trans mk_eq_mk_iff)

/-- Example: `φ` carried to `p` along any path from `x₀` to `p` represents `[φ]` at `p`. -/
theorem comp_symm_mem_representativesAt (φ : FundamentalGroup S x₀ →* G) (γ : Path x₀ p) :
    φ.comp (fundamentalGroupMulEquivOfPath γ).symm.toMonoidHom ∈ (mk I φ).representativesAt p :=
  (mem_representativesAt_mk_iff_of_path γ).2 ⟨1, fun a => by
    rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply, one_mul,
      inv_one, mul_one]⟩

/-- Property: a class has a representative at `p` exactly when `p` is joined to the base point
by a path. -/
theorem representativesAt_nonempty_iff {c : HomModConj (FundamentalGroup S x₀) I G} :
    (c.representativesAt p).Nonempty ↔ Joined x₀ p := by
  refine ⟨fun ⟨_, γ, _⟩ => ⟨γ⟩, fun ⟨γ⟩ => ?_⟩
  obtain ⟨φ, rfl⟩ := mk_surjective c
  exact ⟨_, comp_symm_mem_representativesAt φ γ⟩

/-- Value outside the domain: at a point that no path joins to the base point, a class has no
representative. -/
theorem representativesAt_eq_empty_of_not_joined {c : HomModConj (FundamentalGroup S x₀) I G}
    (h : ¬ Joined x₀ p) : c.representativesAt p = ∅ :=
  Set.not_nonempty_iff_eq_empty.1 fun hne => h (representativesAt_nonempty_iff.1 hne)

/-- Property: the representatives at `p` are closed under conjugation, and any two of them are
conjugate: given one representative `ψ`, the others are the homomorphisms with the class of
`ψ`. -/
theorem mem_representativesAt_iff_mk_eq_of_mem {c : HomModConj (FundamentalGroup S x₀) I G}
    {ψ ψ' : FundamentalGroup S p →* G} (h : ψ ∈ c.representativesAt p) :
    ψ' ∈ c.representativesAt p ↔ mk I ψ' = mk I ψ := by
  obtain ⟨γ, hγ⟩ := h
  rw [mem_representativesAt_iff_of_path γ, ← hγ, mk_eq_mk_iff, mk_eq_mk_iff]
  refine exists_congr fun g => ⟨fun hg b => ?_, fun hg a => hg _⟩
  have h := hg ((fundamentalGroupMulEquivOfPath γ).symm b)
  rwa [MonoidHom.comp_apply, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MulEquiv.apply_symm_apply] at h

/-- Property: when `p` is joined to the base point, the representatives of a class at `p` are
the members of exactly one class of `Hom(π₁(S, p), G)/G`. -/
theorem existsUnique_representativesAt_eq_setOf (c : HomModConj (FundamentalGroup S x₀) I G)
    (hp : Joined x₀ p) :
    ∃! d : HomModConj (FundamentalGroup S p) I G,
      c.representativesAt p = {ψ : FundamentalGroup S p →* G | mk I ψ = d} := by
  obtain ⟨ψ, hψ⟩ := (representativesAt_nonempty_iff (c := c)).2 hp
  refine ⟨mk I ψ, Set.ext fun ψ' => mem_representativesAt_iff_mk_eq_of_mem hψ, fun d hd => ?_⟩
  have h : ψ ∈ {ψ : FundamentalGroup S p →* G | mk I ψ = d} := hd ▸ hψ
  exact h.symm

/-- Property: a representative determines the class: no homomorphism represents two different
classes at `p`. -/
theorem eq_of_mem_representativesAt {c c' : HomModConj (FundamentalGroup S x₀) I G}
    {ψ : FundamentalGroup S p →* G} (h : ψ ∈ c.representativesAt p)
    (h' : ψ ∈ c'.representativesAt p) : c = c' := by
  obtain ⟨γ, hγ⟩ := h
  rw [← hγ, ← (mem_representativesAt_iff_of_path γ).1 h']

/-- Property: when `p` is joined to the base point, reading classes at `p` is a bijection
`Hom(π₁(S, x₀), G)/G ≃ Hom(π₁(S, p), G)/G`: the representatives of `c` at `p` are the members
of the class corresponding to `c`. -/
theorem exists_equiv_forall_mem_representativesAt_iff (hp : Joined x₀ p) :
    ∃ e : HomModConj (FundamentalGroup S x₀) I G ≃ HomModConj (FundamentalGroup S p) I G,
      ∀ (c : HomModConj (FundamentalGroup S x₀) I G) (ψ : FundamentalGroup S p →* G),
        ψ ∈ c.representativesAt p ↔ mk I ψ = e c := by
  obtain ⟨γ⟩ := hp
  let e₀ : (FundamentalGroup S x₀ →* G) ≃ (FundamentalGroup S p →* G) :=
    { toFun := fun φ => φ.comp (fundamentalGroupMulEquivOfPath γ).symm.toMonoidHom
      invFun := fun ψ => ψ.comp (fundamentalGroupMulEquivOfPath γ).toMonoidHom
      left_inv := fun φ => MonoidHom.ext fun a => congrArg φ (MulEquiv.symm_apply_apply _ a)
      right_inv := fun ψ => MonoidHom.ext fun b => congrArg ψ (MulEquiv.apply_symm_apply _ b) }
  refine ⟨Quotient.congr e₀ fun φ φ' => ⟨fun ⟨g, h⟩ => ⟨g, fun b => h _⟩, fun ⟨g, h⟩ =>
    ⟨g, fun a => ?_⟩⟩, fun c ψ => ?_⟩
  · have h' := h (fundamentalGroupMulEquivOfPath γ a)
    change (homSpace.toHom φ')
      ((fundamentalGroupMulEquivOfPath γ).symm (fundamentalGroupMulEquivOfPath γ a)) =
      g * (homSpace.toHom φ) ((fundamentalGroupMulEquivOfPath γ).symm (fundamentalGroupMulEquivOfPath γ a)) *
        g⁻¹ at h'
    rwa [MulEquiv.symm_apply_apply] at h'
  · obtain ⟨φ, rfl⟩ := mk_surjective c
    exact mem_representativesAt_iff_mk_eq_of_mem (comp_symm_mem_representativesAt φ γ)

/-- Property: reading a class at `p` and then reading the result at `q` is reading the class at
`q`. -/
theorem representativesAt_mk_of_mem {c : HomModConj (FundamentalGroup S x₀) I G}
    {ψ : FundamentalGroup S p →* G} (h : ψ ∈ c.representativesAt p) (q : S) :
    (mk I ψ).representativesAt q = c.representativesAt q := by
  obtain ⟨γ, rfl⟩ := h
  ext χ
  constructor
  · rintro ⟨δ, hδ⟩
    obtain ⟨g, hg⟩ := mk_eq_mk_iff.1 hδ
    refine ⟨γ.trans δ, mk_eq_mk_iff.2 ⟨g, fun a => ?_⟩⟩
    rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hg, MonoidHom.comp_apply,
      MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.coe_toMonoidHom,
      fundamentalGroupMulEquivOfPath_trans]
  · rintro ⟨δ, hδ⟩
    obtain ⟨g, hg⟩ := mk_eq_mk_iff.1 hδ
    refine ⟨γ.symm.trans δ, mk_eq_mk_iff.2 ⟨g, fun b => ?_⟩⟩
    obtain ⟨a, rfl⟩ := (fundamentalGroupMulEquivOfPath γ).surjective b
    have h := hg a
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      MulEquiv.coe_toMonoidHom] at h
    rw [h, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, fundamentalGroupMulEquivOfPath_trans,
      fundamentalGroupMulEquivOfPath_symm_apply]

/-- Property: `ψ` represents `[φ]` at `p` exactly when `φ` represents `[ψ]` at the base
point. -/
theorem mem_representativesAt_mk_comm {φ : FundamentalGroup S x₀ →* G}
    {ψ : FundamentalGroup S p →* G} :
    ψ ∈ (mk I φ).representativesAt p ↔ φ ∈ (mk I ψ).representativesAt x₀ := by
  constructor
  · intro h
    rw [representativesAt_mk_of_mem h x₀]
    exact mem_representativesAt_self_iff.2 rfl
  · intro h
    rw [representativesAt_mk_of_mem h p]
    exact mem_representativesAt_self_iff.2 rfl

/-- Property: a function on `G` that is invariant under conjugation takes the same value on
`φ(a)` and on the value of any representative at `p` on the loop `a` carried to `p` along any
path. -/
theorem apply_eq_of_mem_representativesAt {R : Type*} (f : G → R)
    (hf : ∀ g x, f (g * x * g⁻¹) = f x) {φ : FundamentalGroup S x₀ →* G}
    {ψ : FundamentalGroup S p →* G} (h : ψ ∈ (mk I φ).representativesAt p) (γ : Path x₀ p)
    (a : FundamentalGroup S x₀) : f (ψ (fundamentalGroupMulEquivOfPath γ a)) = f (φ a) := by
  obtain ⟨g, hg⟩ := (mem_representativesAt_mk_iff_of_path γ).1 h
  rw [hg, hf]

/-- Value: for a commutative group the class `[φ]` has exactly one representative at `p`, the
homomorphism `φ` carried along any path. -/
theorem representativesAt_mk_of_commGroup {A : Type u} [CommGroup A] [TopologicalSpace A]
    [ChartedSpace H A]
    (φ : FundamentalGroup S x₀ →* A) (γ : Path x₀ p) :
    (mk I φ).representativesAt p = {φ.comp (fundamentalGroupMulEquivOfPath γ).symm.toMonoidHom} :=
  Set.ext fun _ => (mem_representativesAt_iff_mk_eq_of_mem
    (comp_symm_mem_representativesAt φ γ)).trans mk_injective_of_commGroup.eq_iff

/-- Value: the class of the trivial homomorphism has the trivial homomorphism as its only
representative at every point joined to the base point. -/
theorem representativesAt_mk_one (hp : Joined x₀ p) :
    (mk I (1 : FundamentalGroup S x₀ →* G)).representativesAt p = {1} := by
  obtain ⟨γ⟩ := hp
  exact Set.ext fun _ => (mem_representativesAt_iff_mk_eq_of_mem
    (comp_symm_mem_representativesAt 1 γ)).trans mk_eq_mk_one_iff

/-- Property: a homomorphism `f : G → K` carries representatives of `[φ]` to representatives of
`[f ∘ φ]`. -/
theorem comp_mem_representativesAt {K : Type u} [Group K] [TopologicalSpace K]
    [ChartedSpace H K] (f : G →* K)
    {φ : FundamentalGroup S x₀ →* G} {ψ : FundamentalGroup S p →* G}
    (h : ψ ∈ (mk I φ).representativesAt p) : f.comp ψ ∈ (mk I (f.comp φ)).representativesAt p := by
  obtain ⟨γ, g, hg⟩ := mem_representativesAt_mk_iff.1 h
  exact mem_representativesAt_mk_iff.2 ⟨γ, f g, fun a => by
    rw [MonoidHom.comp_apply, hg, map_mul, map_mul, map_inv, MonoidHom.comp_apply]⟩

/-- Property: a representative at `p`, composed with the change of base point along a loop `l`
at `p`, is again a representative at `p`: it is the conjugate of the representative by its value
on the class of `l`. -/
theorem comp_mulEquivOfPath_loop_mem_representativesAt
    {c : HomModConj (FundamentalGroup S x₀) I G} {ψ : FundamentalGroup S p →* G}
    (h : ψ ∈ c.representativesAt p) (l : Path p p) :
    ψ.comp (fundamentalGroupMulEquivOfPath l).toMonoidHom ∈ c.representativesAt p ∧
      ∀ a, ψ (fundamentalGroupMulEquivOfPath l a) =
        ψ (fromPath (Path.Homotopic.Quotient.mk l)) * ψ a *
          (ψ (fromPath (Path.Homotopic.Quotient.mk l)))⁻¹ :=
  ⟨(mem_representativesAt_iff_mk_eq_of_mem h).2
    (mk_eq_mk_iff.2 ⟨_, apply_mulEquivOfPath_loop l ψ⟩).symm, apply_mulEquivOfPath_loop l ψ⟩

/-- Link: in terms of the library's `CharacterVariety.HomQuotient`, the homomorphism `ψ`
represents `[φ]` at `p` exactly when its class is that of `φ` carried
along the change of base point of any path from `x₀` to `p`. -/
theorem mem_representativesAt_mk_iff_repClass_eq {φ : FundamentalGroup S x₀ →* G}
    (γ : Path x₀ p) {ψ : FundamentalGroup S p →* G} :
    ψ ∈ (mk I φ).representativesAt p ↔ repClass ψ =
      repClass (φ.comp (fundamentalGroupMulEquivOfPath γ).symm.toMonoidHom) := by
  rw [mem_representativesAt_iff_mk_eq_of_mem (comp_symm_mem_representativesAt φ γ)]
  exact ⟨fun h => Quotient.sound (Quotient.exact h), fun h => Quotient.sound (Quotient.exact h)⟩

end Representatives

section Torus

open Equiv.Perm Matrix.SpecialLinearGroup

variable {G : Type} [Group G] [TopologicalSpace G] [ChartedSpace H G]

/-- Example on the torus: the homomorphism `π₁(T², p) → G` of a commuting pair `(u', v')`
represents at `p` the class of the homomorphism `π₁(T², x₀) → G` of the pair `(u, v)` exactly
when one element of `G` conjugates `u` to `u'` and `v` to `v'`. -/
theorem torusHom_mem_representativesAt_iff {u v u' v' : G} (h : Commute u v)
    (h' : Commute u' v') (x₀ p : Circle × Circle) :
    torusHom u' v' h' p ∈ (mk I (torusHom u v h x₀)).representativesAt p ↔
      ∃ g : G, u' = g * u * g⁻¹ ∧ v' = g * v * g⁻¹ := by
  have := pathConnectedSpace_torus
  obtain ⟨γ⟩ := PathConnectedSpace.joined x₀ p
  rw [mem_representativesAt_mk_iff_of_path γ, ← exists_torusHom_eq_conj_iff h h' x₀]
  simp only [torusHom_mulEquivOfPath]

/-- Example on the torus: whatever the points `x₀` and `p`, the homomorphism of the pair
`(u, v)` at `p` represents the class of the homomorphism of `(u, v)` at `x₀`. -/
theorem torusHom_mem_representativesAt (u v : G) (h : Commute u v) (x₀ p : Circle × Circle) :
    torusHom u v h p ∈ (mk I (torusHom u v h x₀)).representativesAt p :=
  (torusHom_mem_representativesAt_iff h h x₀ p).2
    ⟨1, by rw [one_mul, inv_one, mul_one], by rw [one_mul, inv_one, mul_one]⟩

/-- Value on the torus: the representatives at `p` of the class of the pair `(u, v)` are the
homomorphisms of the pairs `(g u g⁻¹, g v g⁻¹)`, `g` in `G`. -/
theorem representativesAt_mk_torusHom (u v : G) (h : Commute u v) (x₀ p : Circle × Circle) :
    (mk I (torusHom u v h x₀)).representativesAt p =
      {ψ | ∃ (u' v' : G) (h' : Commute u' v'), ψ = torusHom u' v' h' p ∧
        ∃ g : G, u' = g * u * g⁻¹ ∧ v' = g * v * g⁻¹} := by
  ext ψ
  constructor
  · intro hψ
    obtain ⟨u', v', h', rfl⟩ := exists_eq_torusHom p ψ
    exact ⟨u', v', h', rfl, (torusHom_mem_representativesAt_iff h h' x₀ p).1 hψ⟩
  · rintro ⟨u', v', h', rfl, hg⟩
    exact (torusHom_mem_representativesAt_iff h h' x₀ p).2 hg

/-- Value on the torus, for the circle group `U(1)`: the class of the pair `(u, v)` has one
representative at `p`, the homomorphism of `(u, v)` at `p`. -/
theorem representativesAt_mk_torusHom_circle (u v : Circle) (x₀ p : Circle × Circle) :
    (mk (𝓡 1) (torusHom u v (Commute.all u v) x₀)).representativesAt p =
      {torusHom u v (Commute.all u v) p} :=
  Set.ext fun _ => (mem_representativesAt_iff_mk_eq_of_mem
    (torusHom_mem_representativesAt u v _ x₀ p)).trans mk_injective_of_commGroup.eq_iff

/-- Value on the torus, for the circle group `U(1)`: the homomorphism of a pair `(u', v')`
represents the class of the pair `(u, v)` only when the pairs are equal. -/
theorem torusHom_mem_representativesAt_circle_iff (u v u' v' : Circle) (x₀ p : Circle × Circle) :
    torusHom u' v' (Commute.all u' v') p ∈
        (mk (𝓡 1) (torusHom u v (Commute.all u v) x₀)).representativesAt p ↔ u' = u ∧ v' = v := by
  rw [representativesAt_mk_torusHom_circle, Set.mem_singleton_iff, torusHom_eq_torusHom_iff]

/-- Value on the torus: a representative, at the point `(exp a, exp b)`, of the class of the
pair `(u, v)` sends the loop `t ↦ (exp (a + 2πmt), exp (b + 2πnt))`, which winds `m` times around
the first circle and `n` times around the second, to a conjugate of `u ^ m * v ^ n`. -/
theorem exists_apply_torusLoop_eq_conj_of_mem_representativesAt {u v : G} (h : Commute u v)
    (x₀ : Circle × Circle) (a b : ℝ)
    {ψ : FundamentalGroup (Circle × Circle) (Circle.exp a, Circle.exp b) →* G}
    (hψ : ψ ∈ (mk I (torusHom u v h x₀)).representativesAt (Circle.exp a, Circle.exp b))
    (m n : ℤ) :
    ∃ g : G, ψ (fromPath (Path.Homotopic.Quotient.mk (torusLoop a b m n))) =
      g * (u ^ m * v ^ n) * g⁻¹ := by
  rw [representativesAt_mk_torusHom] at hψ
  obtain ⟨u', v', h', rfl, g, rfl, rfl⟩ := hψ
  exact ⟨g, by rw [torusHom_torusLoop, conj_zpow, conj_zpow, conj_mul]⟩

/-- The symmetric groups are taken discrete, as manifolds of dimension zero. -/
local instance (n : ℕ) : TopologicalSpace (Equiv.Perm (Fin n)) := ⊥

local instance (n : ℕ) : DiscreteTopology (Equiv.Perm (Fin n)) := ⟨rfl⟩

local instance (n : ℕ) : ChartedSpace (Fin 0 → ℝ) (Equiv.Perm (Fin n)) :=
  ChartedSpace.ofDiscreteTopology

/-- Example in the symmetric group on three points: the homomorphism sending the first circle
to the transposition `(1 2)` represents, at every point, the class of the homomorphism sending
it to `(0 1)`. -/
theorem torusHom_swap_mem_representativesAt (x₀ p : Circle × Circle) :
    torusHom (Equiv.swap (1 : Fin 3) 2) 1 (Commute.one_right _) p ∈
      (mk 𝓘(ℝ, Fin 0 → ℝ) (torusHom (Equiv.swap (0 : Fin 3) 1) 1 (Commute.one_right _) x₀)).representativesAt
        p :=
  (torusHom_mem_representativesAt_iff _ _ x₀ p).2
    ⟨Equiv.swap 0 2, by decide, by rw [mul_one, mul_inv_cancel]⟩

/-- Non-example in the symmetric group on three points: the homomorphism sending the first
circle to a 3-cycle does not represent the class of the homomorphism sending it to a
transposition. -/
theorem torusHom_cycle_notMem_representativesAt (x₀ p : Circle × Circle) :
    torusHom (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) 1 (Commute.one_right _) p ∉
      (mk 𝓘(ℝ, Fin 0 → ℝ) (torusHom (Equiv.swap (0 : Fin 3) 1) 1 (Commute.one_right _) x₀)).representativesAt
        p := by
  rw [torusHom_mem_representativesAt_iff]
  rintro ⟨g, hg, -⟩
  exact (by decide : ∀ g : Equiv.Perm (Fin 3),
    Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 ≠ g * Equiv.swap 0 1 * g⁻¹) g hg

/-- Example and non-example in the Lie group `SL(2, ℝ)`: the homomorphism sending the first
circle to the inverse of the lower unipotent matrix `[1, 0; 1, 1]` represents, at every point,
the class of the homomorphism sending it to the upper unipotent matrix `[1, 1; 0, 1]`; the
homomorphism sending it to the lower unipotent matrix itself does not. -/
theorem torusHom_lowerShear_inv_mem_representativesAt
    [TopologicalSpace (Matrix.SpecialLinearGroup (Fin 2) ℝ)]
    [ChartedSpace H (Matrix.SpecialLinearGroup (Fin 2) ℝ)] (x₀ p : Circle × Circle) :
    torusHom lowerShear⁻¹ 1 (Commute.one_right _) p ∈
        (mk I (torusHom upperShear 1 (Commute.one_right _) x₀)).representativesAt p ∧
      torusHom lowerShear 1 (Commute.one_right _) p ∉
        (mk I (torusHom upperShear 1 (Commute.one_right _) x₀)).representativesAt p := by
  rw [torusHom_mem_representativesAt_iff, torusHom_mem_representativesAt_iff]
  refine ⟨?_, ?_⟩
  · obtain ⟨g, hg⟩ := exists_lowerShear_inv_eq_conj
    exact ⟨g, hg, by rw [mul_one, mul_inv_cancel]⟩
  · rintro ⟨g, hg, -⟩
    exact not_exists_lowerShear_eq_conj ⟨g, hg⟩

/-- Non-example: conjugate values on every loop are not enough.  For the pairs
`a = (0 1)(2 3)`, `b = (0 2)(1 3)` and `a`, `b' = (0 1)(4 5)` of permutations of six points, the
homomorphism of `(a, b')` at `p` and the homomorphism of `(a, b)` at `x₀` take conjugate values
on every class of loops, carried along any path, but the first does not represent the class of
the second. -/
theorem torusHom_kleinB'_notMem_representativesAt (x₀ p : Circle × Circle) :
    torusHom kleinA kleinB' commute_kleinA_kleinB' p ∉
        (mk 𝓘(ℝ, Fin 0 → ℝ) (torusHom kleinA kleinB commute_kleinA_kleinB x₀)).representativesAt p ∧
      ∀ (γ : Path x₀ p) (α : FundamentalGroup (Circle × Circle) x₀), ∃ g : Equiv.Perm (Fin 6),
        torusHom kleinA kleinB' commute_kleinA_kleinB' p (fundamentalGroupMulEquivOfPath γ α) =
          g * torusHom kleinA kleinB commute_kleinA_kleinB x₀ α * g⁻¹ := by
  refine ⟨?_, fun γ α => ?_⟩
  · rw [torusHom_mem_representativesAt_iff]
    exact not_exists_kleinA_kleinB'_eq_conj
  · rw [torusHom_mulEquivOfPath]
    exact exists_torusHom_kleinB'_apply_eq_conj x₀ α

/-- Value outside the domain: on the disjoint union of two tori, a class of homomorphisms of the
fundamental group at a point of the first torus has no representative at a point of the second
torus. -/
theorem representativesAt_inr_eq_empty
    (c : HomModConj (FundamentalGroup ((Circle × Circle) ⊕ (Circle × Circle)) (Sum.inl 1)) (𝓡 1) Circle) :
    c.representativesAt (Sum.inr 1) = ∅ :=
  representativesAt_eq_empty_of_not_joined (not_joined_inl_inr _ _)

end Torus

end HomModConj

end CharacterVariety
