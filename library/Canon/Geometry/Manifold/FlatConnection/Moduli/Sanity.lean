import Canon.Geometry.Manifold.FlatConnection.Moduli
import Canon.Lemmas.RiemannSurface.SphereCharts
import Canon.Lemmas.Topology.FiberBundle.PrincipalBundle
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Geometry.Manifold.Complex
import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
import Mathlib.Algebra.Group.Commutator
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.GroupTheory.FreeGroup.Reduce

/-!
# Tests for the moduli of flat bundles with prescribed boundary holonomy

The word of the surface is the reduced word of the ordered product of commutators, with every letter
once.  The holonomy around the boundary circle of a tuple is that product of commutators, the
fibre over a conjugacy class is stable under simultaneous conjugation, and the moduli space is its
orbit space.  Worked instances: commutative groups, and the symmetric group on three letters (a
compact Lie group of dimension zero), in genus one.

The holomorphic principal bundles over a complex curve form a groupoid.  Over the Riemann sphere
the trivial bundle with the group of the non-zero numbers has only constant automorphisms, and the
Hopf bundle is not isomorphic to it.
-/

namespace FlatConnection.Sanity

open scoped commutatorElement
open Equiv

section Holonomy

variable {G : Type*} [Group G]

/-- The boundary holonomy of a tuple `ρ` is the ordered product of the commutators
`⁅ρ (i, 0), ρ (i, 1)⁆ = ρ (i, 0) * ρ (i, 1) * (ρ (i, 0))⁻¹ * (ρ (i, 1))⁻¹`. -/
theorem lift_surfaceWord (g : ℕ) (ρ : Fin g × Fin 2 → G) :
    FreeGroup.lift ρ (FreeGroup.mk (surfaceWord g)) =
      ((List.finRange g).map fun i => ⁅ρ (i, 0), ρ (i, 1)⁆).prod := by
  rw [FreeGroup.lift_mk, surfaceWord]
  induction List.finRange g with
  | nil => rfl
  | cons i l ih => simp [ih, commutatorElement_def, mul_assoc]

/-- Every generator occurs exactly once in the word of the surface, and so does its inverse. -/
theorem count_surfaceWord (g : ℕ) (x : Fin g × Fin 2) (b : Bool) :
    (surfaceWord g).count (x, b) = 1 := by
  obtain ⟨j, e⟩ := x
  have h (i : Fin g) : List.count ((j, e), b)
      [((i, 0), true), ((i, 1), true), ((i, 0), false), ((i, 1), false)] =
        if i = j then 1 else 0 := by
    by_cases hij : i = j
    · fin_cases e <;> cases b <;> simp [hij]
    · simp [hij]
  simp only [surfaceWord, List.count_flatMap, Function.comp_def, h]
  rw [← Fin.sum_univ_def, Finset.sum_ite_eq' Finset.univ j, if_pos (Finset.mem_univ j)]

/-- The word of the surface is the reduced word of the product of the commutators of the
generators: nothing cancels in it. -/
theorem toWord_prod_commutator (g : ℕ) :
    ((List.finRange g).map fun i =>
      ⁅FreeGroup.of (i, (0 : Fin 2)), FreeGroup.of (i, (1 : Fin 2))⁆).prod.toWord =
        surfaceWord g := by
  rw [← lift_surfaceWord g FreeGroup.of, FreeGroup.lift_of_apply, FreeGroup.toWord_mk]
  refine FreeGroup.IsReduced.reduce_eq ?_
  rw [FreeGroup.IsReduced, surfaceWord, List.flatMap, List.isChain_flatten (by simp),
    List.isChain_map]
  exact ⟨by simp, List.Pairwise.isChain (List.pairwise_of_forall fun i j => by simp)⟩

/-- In genus one the boundary holonomy is the single commutator `a * b * a⁻¹ * b⁻¹`. -/
theorem lift_surfaceWord_one (ρ : Fin 1 × Fin 2 → G) :
    FreeGroup.lift ρ (FreeGroup.mk (surfaceWord 1)) =
      ρ (0, 0) * ρ (0, 1) * (ρ (0, 0))⁻¹ * (ρ (0, 1))⁻¹ := by
  rw [lift_surfaceWord]
  simp [List.finRange_succ, commutatorElement_def]

/-- The holonomy map is equivariant: conjugating a tuple conjugates its holonomy. -/
theorem lift_smul {X : Type*} (k : ConjAct G) (ρ : X → G) (w : FreeGroup X) :
    FreeGroup.lift (k • ρ) w =
      ConjAct.ofConjAct k * FreeGroup.lift ρ w * (ConjAct.ofConjAct k)⁻¹ := by
  have h := FreeGroup.lift_unique (f := k • ρ)
    ((MulAut.conj (ConjAct.ofConjAct k)).toMonoidHom.comp (FreeGroup.lift ρ))
    (fun x => by
      simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_comp, MonoidHom.coe_coe,
        Function.comp_apply, FreeGroup.lift_apply_of, MulAut.conj_apply, Pi.smul_apply,
        ConjAct.smul_def]) (x := w)
  rw [← h]
  rfl

/-- In genus two the boundary holonomy is the product of the two commutators, in order. -/
theorem lift_surfaceWord_two (ρ : Fin 2 × Fin 2 → G) :
    FreeGroup.lift ρ (FreeGroup.mk (surfaceWord 2)) =
      ⁅ρ (0, 0), ρ (0, 1)⁆ * ⁅ρ (1, 0), ρ (1, 1)⁆ := by
  rw [lift_surfaceWord]
  simp [List.finRange_succ]

/-- A tuple lies in the fibre over `c` exactly when its product of commutators lies in `c`. -/
theorem mem_wordVariety_surfaceWord (g : ℕ) (c : ConjClasses G) (ρ : Fin g × Fin 2 → G) :
    ρ ∈ wordVariety (FreeGroup.mk (surfaceWord g)) c ↔
      ((List.finRange g).map fun i => ⁅ρ (i, 0), ρ (i, 1)⁆).prod ∈ c.carrier := by
  rw [ConjClasses.mem_carrier_iff_mk_eq, ← lift_surfaceWord]
  rfl

end Holonomy

section Points

variable {G : Type*} [Group G] {g : ℕ} {c : ConjClasses G}

/-- Every point of the moduli space is the class of a tuple in the fibre. -/
theorem exists_mk_eq (x : PrescribedHolonomyModuli g G c) :
    ∃ ρ : wordVariety (FreeGroup.mk (surfaceWord g)) c, Quotient.mk'' ρ = x :=
  Quotient.exists_rep x

/-- Two tuples of the fibre define the same point exactly when they are simultaneously
conjugate. -/
theorem mk_eq_mk_iff (ρ σ : wordVariety (FreeGroup.mk (surfaceWord g)) c) :
    (Quotient.mk'' ρ : PrescribedHolonomyModuli g G c) = Quotient.mk'' σ ↔
      ∃ k : G, ∀ x, ρ.1 x = k * σ.1 x * k⁻¹ := by
  rw [Quotient.eq'']
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨ConjAct.ofConjAct k, fun x => (congrFun (congrArg Subtype.val hk) x).symm⟩
  · rintro ⟨k, hk⟩
    exact ⟨ConjAct.toConjAct k, Subtype.ext (funext fun x => (hk x).symm)⟩

end Points

section Commutative

variable {G : Type*} [CommGroup G]

/-- In a commutative group every boundary holonomy is trivial. -/
theorem lift_surfaceWord_of_comm (g : ℕ) (ρ : Fin g × Fin 2 → G) :
    FreeGroup.lift ρ (FreeGroup.mk (surfaceWord g)) = 1 := by
  rw [lift_surfaceWord]
  apply List.prod_eq_one
  intro x hx
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
  exact commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm _ _)

/-- Non-example: over a commutative group no tuple has boundary holonomy in a class other than
that of the identity. -/
theorem isEmpty_of_comm (g : ℕ) {c : ConjClasses G} (hc : c ≠ ConjClasses.mk 1) :
    IsEmpty (PrescribedHolonomyModuli g G c) := by
  refine ⟨fun x => ?_⟩
  obtain ⟨ρ, -⟩ := exists_mk_eq x
  have h : ConjClasses.mk (FreeGroup.lift ρ.1 (FreeGroup.mk (surfaceWord g))) = c := ρ.2
  rw [lift_surfaceWord_of_comm] at h
  exact hc h.symm

/-- Over a commutative group, conjugation is trivial and the moduli space for the class of the
identity is the whole of `G ^ (2 * g)`. -/
theorem mk_injective_of_comm (g : ℕ) (ρ σ : wordVariety (FreeGroup.mk (surfaceWord g))
    (ConjClasses.mk (1 : G))) (h : (Quotient.mk'' ρ : PrescribedHolonomyModuli g G
    (ConjClasses.mk 1)) = Quotient.mk'' σ) : ρ = σ := by
  obtain ⟨k, hk⟩ := (mk_eq_mk_iff ρ σ).mp h
  exact Subtype.ext (funext fun x => by rw [hk x, mul_comm, inv_mul_cancel_left])

end Commutative

section Symmetric

/-- The commutator of two transpositions of three letters is a three-cycle. -/
theorem commutator_swap_swap :
    (swap 1 2 * swap 0 1 * (swap 1 2)⁻¹ * (swap 0 1)⁻¹ : Perm (Fin 3)) = swap 0 1 * swap 1 2 := by
  decide

/-- Example: in genus one, the pair of transpositions `(1 2), (0 1)` of three letters has boundary
holonomy a three-cycle, so the moduli space for the class of three-cycles has a point. -/
theorem nonempty_perm_three :
    Nonempty (PrescribedHolonomyModuli 1 (Perm (Fin 3))
      (ConjClasses.mk (swap 0 1 * swap 1 2))) := by
  refine ⟨Quotient.mk'' ⟨fun x => if x.2 = 0 then swap 1 2 else swap 0 1, ?_⟩⟩
  show ConjClasses.mk _ = _
  rw [lift_surfaceWord_one]
  exact congrArg ConjClasses.mk commutator_swap_swap

/-- A product of commutators of permutations is even. -/
theorem sign_lift_surfaceWord {n : ℕ} (g : ℕ) (ρ : Fin g × Fin 2 → Perm (Fin n)) :
    Perm.sign (FreeGroup.lift ρ (FreeGroup.mk (surfaceWord g))) = 1 := by
  rw [lift_surfaceWord, map_list_prod, List.map_map]
  apply List.prod_eq_one
  intro x hx
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
  have key : ∀ a b : ℤˣ, a * b * a⁻¹ * b⁻¹ = 1 := by decide
  simp only [Function.comp_apply, commutatorElement_def, map_mul, map_inv, key]

/-- Non-example: a transposition is odd, so it is never a boundary holonomy; the moduli space for
the class of transpositions is empty in every genus. -/
theorem isEmpty_perm_swap (g : ℕ) :
    IsEmpty (PrescribedHolonomyModuli g (Perm (Fin 3)) (ConjClasses.mk (swap 0 1))) := by
  refine ⟨fun x => ?_⟩
  obtain ⟨ρ, -⟩ := exists_mk_eq x
  have h : ConjClasses.mk (FreeGroup.lift ρ.1 (FreeGroup.mk (surfaceWord g))) =
      ConjClasses.mk (swap 0 1) := ρ.2
  obtain ⟨k, hk⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp h)
  have hs := congrArg Perm.sign hk
  rw [map_mul, map_mul, sign_lift_surfaceWord, mul_one, ← map_mul, mul_inv_cancel, map_one,
    Perm.sign_swap (by decide)] at hs
  exact absurd hs (by decide)

/-- The genus-one instance of the last test. -/
theorem isEmpty_perm_swap_one :
    IsEmpty (PrescribedHolonomyModuli 1 (Perm (Fin 3)) (ConjClasses.mk (swap 0 1))) :=
  isEmpty_perm_swap 1

/-- Simultaneously conjugate pairs of permutations give one point of the moduli space. -/
theorem mk_smul_perm (k : ConjAct (Perm (Fin 3)))
    (ρ : wordVariety (FreeGroup.mk (surfaceWord 1))
      (ConjClasses.mk (swap 0 1 * swap 1 2 : Perm (Fin 3)))) :
    (Quotient.mk'' (k • ρ) : PrescribedHolonomyModuli 1 (Perm (Fin 3))
      (ConjClasses.mk (swap 0 1 * swap 1 2))) = Quotient.mk'' ρ :=
  Quotient.sound' ⟨k, rfl⟩

/-- The moduli space is a proper quotient of the fibre: the pair `((1 2), (0 1))` and its
conjugate by `(0 1)` are different tuples with the same class, so the moduli space for the class
of three-cycles has fewer points than the fibre over that class. -/
theorem card_lt_card_fibre_perm :
    Nat.card (PrescribedHolonomyModuli 1 (Perm (Fin 3))
        (ConjClasses.mk (swap 0 1 * swap 1 2))) <
      Nat.card (wordVariety (FreeGroup.mk (surfaceWord 1))
        (ConjClasses.mk (swap 0 1 * swap 1 2 : Perm (Fin 3)))) := by
  classical
  have := Fintype.ofFinite (wordVariety (FreeGroup.mk (surfaceWord 1))
    (ConjClasses.mk (swap 0 1 * swap 1 2 : Perm (Fin 3))))
  have := Fintype.ofFinite (PrescribedHolonomyModuli 1 (Perm (Fin 3))
    (ConjClasses.mk (swap 0 1 * swap 1 2)))
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  refine Fintype.card_lt_of_surjective_not_injective Quotient.mk'' Quotient.mk''_surjective
    fun hinj => ?_
  have hmem : (fun x : Fin 1 × Fin 2 => if x.2 = 0 then swap 1 2 else swap 0 1) ∈
      wordVariety (FreeGroup.mk (surfaceWord 1))
        (ConjClasses.mk (swap 0 1 * swap 1 2 : Perm (Fin 3))) := by
    show ConjClasses.mk _ = _
    rw [lift_surfaceWord_one]
    exact congrArg ConjClasses.mk commutator_swap_swap
  have h := hinj (mk_smul_perm (ConjAct.toConjAct (swap 0 1)) ⟨_, hmem⟩)
  have h0 := congrFun (congrArg Subtype.val h) (0, 0)
  change swap 0 1 * swap 1 2 * (swap 0 1)⁻¹ = swap 1 2 at h0
  exact absurd h0 (by decide)

end Symmetric

end FlatConnection.Sanity

namespace HolomorphicPrincipalBundle.Sanity

open MulOpposite Bundle CategoryTheory
open scoped Manifold ContDiff

noncomputable section

universe u

variable {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℂ EG] {GC : Type*} [Group GC]
  [TopologicalSpace GC] [ChartedSpace EG GC] {S : Type u} [TopologicalSpace S] [ChartedSpace ℂ S]
  [LieGroup 𝓘(ℂ, EG) ω GC] [IsManifold 𝓘(ℂ) ω S] (P : HolomorphicPrincipalBundle EG GC S)

/-- The projection of a holomorphic principal bundle is holomorphic. -/
theorem contMDiff_proj : ContMDiff 𝓘(ℂ, ℂ × EG) 𝓘(ℂ) ω P.proj := by
  intro p
  obtain ⟨e, hs, -, he, -⟩ := P.exists_holomorphic_trivialization (P.proj p)
  have hp : p ∈ e.source := e.mem_source.2 hs
  refine ((he.contMDiffAt (e.open_source.mem_nhds hp)).fst).congr_of_eventuallyEq ?_
  filter_upwards [e.open_source.mem_nhds hp] with q hq using (e.coe_fst hq).symm

/-- The action of the group on the total space is holomorphic. -/
theorem contMDiff_smul : ContMDiff (𝓘(ℂ, ℂ × EG).prod 𝓘(ℂ, EG)) 𝓘(ℂ, ℂ × EG) ω
    fun x : P.E × GC => op x.2 • x.1 := by
  rintro ⟨p, a⟩
  obtain ⟨e, hs, hequiv, he, he'⟩ := P.exists_holomorphic_trivialization (P.proj p)
  have hp : p ∈ e.source := e.mem_source.2 hs
  have hU : ∀ᶠ x : P.E × GC in nhds (p, a), x.1 ∈ e.source :=
    continuousAt_fst.preimage_mem_nhds (e.open_source.mem_nhds hp)
  have he1 : ContMDiffAt (𝓘(ℂ, ℂ × EG).prod 𝓘(ℂ, EG)) (𝓘(ℂ).prod 𝓘(ℂ, EG)) ω
      (fun x : P.E × GC => e x.1) (p, a) :=
    (he.contMDiffAt (e.open_source.mem_nhds hp)).comp (p, a) contMDiffAt_fst
  have hmul : ContMDiffAt (𝓘(ℂ, ℂ × EG).prod 𝓘(ℂ, EG)) (𝓘(ℂ).prod 𝓘(ℂ, EG)) ω
      (fun x : P.E × GC => ((e x.1).1, (e x.1).2 * x.2)) (p, a) :=
    he1.fst.prodMk (he1.snd.mul contMDiffAt_snd)
  have ht : ((e p).1, (e p).2 * a) ∈ e.target := e.mem_target.2 (by rwa [e.coe_fst hp])
  refine ((he'.contMDiffAt (e.open_target.mem_nhds ht)).comp (p, a) hmul).congr_of_eventuallyEq ?_
  filter_upwards [hU] with x hx
  have hx' : op x.2 • x.1 ∈ e.source :=
    e.mem_source.2 (by rw [P.proj_smul]; exact e.mem_source.1 hx)
  have hex : e (op x.2 • x.1) = ((e x.1).1, (e x.1).2 * x.2) :=
    Prod.ext (by rw [e.coe_fst hx', P.proj_smul, e.coe_fst hx]) (hequiv _ hx _)
  exact ((congrArg e.toOpenPartialHomeomorph.symm hex).symm.trans
    (e.toOpenPartialHomeomorph.left_inv hx')).symm

/-- The fibres are the orbits of a free action. -/
theorem proj_eq_iff_existsUnique (p q : P.E) :
    P.proj p = P.proj q ↔ ∃! a : GC, op a • p = q := by
  constructor
  · intro h
    obtain ⟨a, ha⟩ := P.toPrincipalBundle.proj_eq_iff.1 h
    refine ⟨a, ha, fun b (hb : op b • p = q) => ?_⟩
    have h1 : op (b * a⁻¹) • p = p := by
      rw [op_mul, mul_smul, hb, ← ha, ← mul_smul, ← op_mul, mul_inv_cancel, op_one, one_smul]
    exact mul_inv_eq_one.1 (P.toPrincipalBundle.eq_one_of_smul_eq h1)
  · rintro ⟨a, rfl, -⟩
    exact (P.proj_smul _ p).symm

/-- Every point of the base lies below a point of the bundle. -/
theorem surjective_proj : Function.Surjective P.proj := by
  intro s
  obtain ⟨e, hs, -⟩ := P.exists_holomorphic_trivialization s
  exact ⟨e.toOpenPartialHomeomorph.symm (s, 1), e.proj_symm_apply' hs⟩

/-- Non-example: a bundle over the complex line with a holomorphic map from the line lying over
complex conjugation is no holomorphic principal bundle. -/
theorem not_exists_lift_conj (P : HolomorphicPrincipalBundle ℂ ℂˣ ℂ) :
    ¬∃ f : ℂ → P.E, ContMDiff 𝓘(ℂ) 𝓘(ℂ, ℂ × ℂ) ω f ∧
      ∀ z, P.proj (f z) = (starRingEnd ℂ) z := by
  rintro ⟨f, hf, hfz⟩
  have hg : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (fun z => (starRingEnd ℂ) z) :=
    ((contMDiff_proj P).comp hf).congr fun z => (hfz z).symm
  have hd : DifferentiableAt ℂ (fun z => (starRingEnd ℂ) z) 0 :=
    (hg.contDiff.differentiable (by simp)).differentiableAt
  obtain ⟨L, hL⟩ := hd
  have h1 := (hL.restrictScalars ℝ).unique Complex.conjCLE.toContinuousLinearMap.hasFDerivAt
  have e1 := DFunLike.congr_fun h1 1
  have eI := DFunLike.congr_fun h1 Complex.I
  have hI : L Complex.I = Complex.I * L 1 := by
    rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  simp only [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearEquiv.coe_coe,
    Complex.conjCLE_apply, map_one, Complex.conj_I] at e1 eI
  rw [hI, e1, mul_one] at eI
  exact Complex.I_ne_zero (self_eq_neg.1 eI)

/-- Every holomorphic equivariant map of bundles over the curve is an isomorphism: its inverse is
holomorphic too. -/
theorem isIso_hom {P Q : HolomorphicPrincipalBundle EG GC S} (f : P ⟶ Q) : IsIso f := by
  let F : P.E → Q.E := PrincipalBundle.Hom.toFun f.1
  have hF : ContMDiff 𝓘(ℂ, ℂ × EG) 𝓘(ℂ, ℂ × EG) ω F := f.2
  have hproj : ∀ p, Q.proj (F p) = P.proj p := PrincipalBundle.Hom.proj_comp f.1
  have hsmul : ∀ (g : GCᵐᵒᵖ) p, F (g • p) = g • F p := PrincipalBundle.Hom.map_smul f.1
  have hinj : Function.Injective F := by
    intro p q h
    obtain ⟨a, rfl⟩ := P.toPrincipalBundle.exists_smul_eq (p := p) (q := q)
      (by rw [← hproj p, ← hproj q, h])
    have h2 : op a • F p = F p := by rw [← hsmul]; exact h.symm
    rw [Q.toPrincipalBundle.eq_one_of_smul_eq h2, op_one, one_smul]
  have hsurj : Function.Surjective F := by
    intro q
    obtain ⟨p, hp⟩ := P.toPrincipalBundle.surjective_proj (Q.proj q)
    obtain ⟨a, ha⟩ := Q.toPrincipalBundle.exists_smul_eq (p := F p) (q := q) (by rw [hproj, hp])
    exact ⟨op a • p, by rw [hsmul, ha]⟩
  let e := Equiv.ofBijective F ⟨hinj, hsurj⟩
  have he : ∀ r, F (e.symm r) = r := fun r => e.apply_symm_apply r
  have hG : ContMDiff 𝓘(ℂ, ℂ × EG) 𝓘(ℂ, ℂ × EG) ω e.symm := by
    intro q
    obtain ⟨t, ht, hta, -, hts⟩ := P.exists_holomorphic_trivialization (Q.proj q)
    obtain ⟨t', ht', hta', hth', -⟩ := Q.exists_holomorphic_trivialization (Q.proj q)
    have hσ (s : S) (hs : s ∈ t.baseSet) : P.proj (t.toOpenPartialHomeomorph.symm (s, 1)) = s :=
      t.proj_symm_apply' hs
    have hq : q ∈ t'.source := t'.mem_source.2 ht'
    have hFσ : F (t.toOpenPartialHomeomorph.symm (Q.proj q, 1)) ∈ t'.source :=
      t'.mem_source.2 (by rw [hproj, hσ _ ht]; exact ht')
    have h0 : ContMDiffAt 𝓘(ℂ, ℂ × EG) (𝓘(ℂ).prod 𝓘(ℂ, EG)) ω
        (fun r : Q.E => (Q.proj r, (1 : GC))) q :=
      (contMDiff_proj Q q).prodMk contMDiffAt_const
    have h1 : ContMDiffAt 𝓘(ℂ, ℂ × EG) 𝓘(ℂ, ℂ × EG) ω
        (fun r : Q.E => t.toOpenPartialHomeomorph.symm (Q.proj r, 1)) q :=
      (hts.contMDiffAt (t.open_target.mem_nhds (t.mem_target.2 ht))).comp q h0
    have h2 : ContMDiffAt 𝓘(ℂ, ℂ × EG) 𝓘(ℂ, EG) ω
        (fun r : Q.E => (t' (F (t.toOpenPartialHomeomorph.symm (Q.proj r, 1)))).2) q :=
      ((hth'.contMDiffAt (t'.open_source.mem_nhds hFσ)).comp q ((hF _).comp q h1)).snd
    have h3 : ContMDiffAt 𝓘(ℂ, ℂ × EG) 𝓘(ℂ, EG) ω (fun r : Q.E => (t' r).2) q :=
      (hth'.contMDiffAt (t'.open_source.mem_nhds hq)).snd
    have h4 : ContMDiffAt 𝓘(ℂ, ℂ × EG) (𝓘(ℂ).prod 𝓘(ℂ, EG)) ω (fun r : Q.E => (Q.proj r,
        (t' (F (t.toOpenPartialHomeomorph.symm (Q.proj r, 1)))).2⁻¹ * (t' r).2)) q :=
      (contMDiff_proj Q q).prodMk (h2.inv.mul h3)
    refine ((hts.contMDiffAt (t.open_target.mem_nhds (t.mem_target.2 ht))).comp q
      h4).congr_of_eventuallyEq ?_
    filter_upwards [t'.open_source.mem_nhds hq, (contMDiff_proj Q).continuous.continuousAt
      (t.open_baseSet.mem_nhds ht)] with r hr hrt
    refine hinj ?_
    have hrb : Q.proj r ∈ t'.baseSet := t'.mem_source.1 hr
    have hs : F (t.toOpenPartialHomeomorph.symm (Q.proj r, 1)) ∈ t'.source :=
      t'.mem_source.2 (by rw [hproj, hσ _ hrt]; exact hrb)
    rw [he, Function.comp_apply, P.toPrincipalBundle.symm_mk_eq_smul hta hrt, hsmul]
    refine t'.injOn hr (t'.mem_source.2 (by rw [Q.proj_smul]; exact t'.mem_source.1 hs)) ?_
    have hs' := t'.mem_source.2 ((Q.proj_smul (op ((t' (F (t.toOpenPartialHomeomorph.symm
      (Q.proj r, 1)))).2⁻¹ * (t' r).2)) _).symm ▸ t'.mem_source.1 hs)
    refine Prod.ext ?_ ?_
    · exact (t'.coe_fst hr).trans ((t'.coe_fst hs').trans
        (by rw [Q.proj_smul, hproj, hσ _ hrt])).symm
    · exact ((hta' _ hs _).trans (mul_inv_cancel_left _ _)).symm
  refine ⟨⟨⟨⟨⟨e.symm, hG.continuous⟩, fun q => ?_, fun g q => ?_⟩, hG⟩, ?_, ?_⟩⟩
  · exact (hproj _).symm.trans (congrArg Q.proj (he q))
  · exact hinj ((he _).trans ((congrArg (g • ·) (he q)).symm.trans (hsmul g _).symm))
  · exact Subtype.ext (PrincipalBundle.Hom.ext (ContinuousMap.ext fun p => e.symm_apply_apply p))
  · exact Subtype.ext (PrincipalBundle.Hom.ext (ContinuousMap.ext fun q => e.apply_symm_apply q))

end

noncomputable section

universe u

section Trivial

variable (EG : Type*) [NormedAddCommGroup EG] [NormedSpace ℂ EG] (GC : Type u) [Group GC]
  [TopologicalSpace GC] [ChartedSpace EG GC] (S : Type u) [TopologicalSpace S] [ChartedSpace ℂ S]
  [LieGroup 𝓘(ℂ, EG) ω GC] [IsManifold 𝓘(ℂ) ω S]

/-- The trivial bundle over a complex curve `S` with group `GC`: the product `S × GC`. -/
def trivial : HolomorphicPrincipalBundle.{u} EG GC S :=
  haveI := topologicalGroup_of_lieGroup 𝓘(ℂ, EG) ω (G := GC)
  letI := PrincipalBundle.rightMulAction S GC
  letI c : ChartedSpace (ℂ × EG) (S × GC) := prodChartedSpace ℂ S EG GC
  have hM : IsManifold (𝓘(ℂ).prod 𝓘(ℂ, EG)) ω (S × GC) := inferInstance
  have h : ContMDiff 𝓘(ℂ, ℂ × EG) (𝓘(ℂ).prod 𝓘(ℂ, EG)) ω (id : S × GC → S × GC) ∧
      ContMDiff (𝓘(ℂ).prod 𝓘(ℂ, EG)) 𝓘(ℂ, ℂ × EG) ω (id : S × GC → S × GC) := by
    rw [modelWithCornersSelf_prod]; exact ⟨contMDiff_id, contMDiff_id⟩
  { PrincipalBundle.trivial S GC with
    chartedSpace := c
    isManifold := by rwa [modelWithCornersSelf_prod]
    exists_holomorphic_trivialization := fun s =>
      ⟨{ toOpenPartialHomeomorph := (Homeomorph.refl (S × GC)).toOpenPartialHomeomorph
         baseSet := Set.univ
         open_baseSet := isOpen_univ
         source_eq := rfl
         target_eq := by simp
         proj_toFun := fun _ _ => rfl }, Set.mem_univ s, fun _ _ _ => rfl, h.1.contMDiffOn,
        h.2.contMDiffOn⟩ }

/-- Example: the trivial bundle with fibre the non-zero numbers over the complex line. -/
theorem exists_trivial :
    ∃ P : HolomorphicPrincipalBundle.{0} ℂ ℂˣ ℂ, ∃ e : P.E ≃ₜ ℂ × ℂˣ,
      (∀ p, (e p).1 = P.proj p) ∧ (∀ p a, (e (op a • p)).2 = (e p).2 * a) ∧
      ContMDiff 𝓘(ℂ, ℂ × ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) ω e ∧
      ContMDiff (𝓘(ℂ).prod 𝓘(ℂ)) 𝓘(ℂ, ℂ × ℂ) ω e.symm :=
  ⟨trivial ℂ ℂˣ ℂ, Homeomorph.refl (ℂ × ℂˣ), fun _ => rfl, fun _ _ => rfl,
    by rw [modelWithCornersSelf_prod]; exact contMDiff_id,
    by rw [modelWithCornersSelf_prod]; exact contMDiff_id⟩

variable {EG GC S}

/-- A holomorphic map from the curve to the trivial bundle has a holomorphic second component. -/
theorem contMDiff_trivial_snd : ContMDiff 𝓘(ℂ, ℂ × EG) 𝓘(ℂ, EG) ω
    (fun p : (trivial EG GC S).E => (show S × GC from p).2) := by
  have h : ContMDiff (𝓘(ℂ).prod 𝓘(ℂ, EG)) 𝓘(ℂ, EG) ω (Prod.snd : S × GC → GC) := contMDiff_snd
  rwa [← modelWithCornersSelf_prod] at h

theorem contMDiff_trivial_one : ContMDiff 𝓘(ℂ) 𝓘(ℂ, ℂ × EG) ω
    (fun s : S => (show (trivial EG GC S).E from (s, (1 : GC)))) := by
  have h : ContMDiff 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ, EG)) ω (fun s : S => (s, (1 : GC))) :=
    contMDiff_id.prodMk contMDiff_const
  rwa [← modelWithCornersSelf_prod] at h

/-- Over a compact connected curve the endomorphisms of the trivial bundle with the group of the
units of a complex algebra, such as a general linear group, are the multiplications by constants. -/
theorem exists_forall_hom_trivial_eq {R : Type u} [NormedRing R] [NormedAlgebra ℂ R]
    [CompleteSpace R] [CompactSpace S] [PreconnectedSpace S]
    (f : trivial R Rˣ S ⟶ trivial R Rˣ S) :
    ∃ a : Rˣ, ∀ (s : S) (g : Rˣ), PrincipalBundle.Hom.toFun f.1 (s, g) = (s, a * g) := by
  let F : S × Rˣ → S × Rˣ := PrincipalBundle.Hom.toFun f.1
  have h1 : ContMDiff 𝓘(ℂ) 𝓘(ℂ, R) ω fun s : S => ((F (s, 1)).2 : R) :=
    Units.contMDiff_val.comp (contMDiff_trivial_snd.comp (f.2.comp contMDiff_trivial_one))
  have h2 : ∀ s t : S, (F (s, 1)).2 = (F (t, 1)).2 := fun s t =>
    Units.ext ((h1.mdifferentiable (by simp)).apply_eq_of_compactSpace s t)
  have h3 : ∀ (s : S) (g : Rˣ), F (s, g) = (s, (F (s, 1)).2 * g) := fun s g =>
    Prod.ext (PrincipalBundle.Hom.proj_comp f.1 (s, g)) (by
      have h := PrincipalBundle.Hom.map_smul f.1 (op g) (s, 1)
      have h' : F (s, 1 * g) = ((F (s, 1)).1, (F (s, 1)).2 * g) := h
      rw [one_mul] at h'
      exact (Prod.ext_iff.1 h').2)
  obtain hS | ⟨⟨t⟩⟩ := isEmpty_or_nonempty S
  · exact ⟨1, fun s => hS.elim s⟩
  · exact ⟨(F (t, 1)).2, fun s g => (h3 s g).trans (by rw [h2 s t])⟩

end Trivial

/-! ### The Hopf bundle over the Riemann sphere -/

section Hopf

open OnePoint Canon.Models.RiemannSphereOnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold

/-- The pairs of complex numbers that are not both zero. -/
@[ext]
structure NonzeroPair where
  /-- The pair. -/
  val : ℂ × ℂ
  /-- One of the two numbers is not zero. -/
  ne_zero : val ≠ 0

namespace NonzeroPair

instance : TopologicalSpace NonzeroPair := .induced val inferInstance

theorem continuous_val : Continuous val := continuous_induced_dom

theorem isOpenEmbedding_val : Topology.IsOpenEmbedding val where
  eq_induced := rfl
  injective _ _ := NonzeroPair.ext
  isOpen_range := by
    convert isOpen_ne (x := (0 : ℂ × ℂ))
    exact Set.ext fun v => ⟨fun ⟨w, hw⟩ => hw ▸ w.ne_zero, fun h => ⟨⟨v, h⟩, rfl⟩⟩

instance : Nonempty NonzeroPair := ⟨⟨(1, 0), by simp⟩⟩

/-- The chart of the non-zero pairs: the inclusion. -/
instance : ChartedSpace (ℂ × ℂ) NonzeroPair := isOpenEmbedding_val.singletonChartedSpace

instance : IsManifold 𝓘(ℂ, ℂ × ℂ) ω NonzeroPair := isOpenEmbedding_val.isManifold_singleton

theorem contMDiff_val : ContMDiff 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) ω val :=
  contMDiff_isOpenEmbedding isOpenEmbedding_val

/-- The group of the non-zero numbers acts on the non-zero pairs by multiplication. -/
instance : MulAction ℂˣᵐᵒᵖ NonzeroPair where
  smul a v := ⟨a.unop • v.val, (smul_ne_zero_iff_ne a.unop).2 v.ne_zero⟩
  one_smul v := NonzeroPair.ext (one_smul ℂˣ v.val)
  mul_smul a b v := NonzeroPair.ext (by
    change (b.unop * a.unop) • v.val = a.unop • b.unop • v.val
    rw [mul_comm, mul_smul])

instance : ContinuousSMul ℂˣᵐᵒᵖ NonzeroPair :=
  ⟨continuous_induced_rng.2 ((continuous_unop.comp continuous_fst).smul
    (continuous_val.comp continuous_snd))⟩

end NonzeroPair

/-- The point `z / w` of the Riemann sphere that a pair `(z, w)` of numbers gives. -/
def ratio (v : ℂ × ℂ) : OnePoint ℂ := if v.2 = 0 then ∞ else ((v.1 / v.2 : ℂ) : OnePoint ℂ)

theorem ratio_of_snd_ne {v : ℂ × ℂ} (h : v.2 ≠ 0) : ratio v = chartZero.symm (v.1 / v.2) :=
  if_neg h

theorem ratio_of_fst_ne {v : ℂ × ℂ} (h : v.1 ≠ 0) : ratio v = chartInfty.symm (v.2 / v.1) := by
  rw [chartInfty_symm_apply]
  by_cases h2 : v.2 = 0
  · rw [ratio, if_pos h2, h2, zero_div, sphereInv_zero]
  · rw [ratio, if_neg h2, sphereInv_coe_of_ne (div_ne_zero h2 h), inv_div]

theorem ratio_mem_chartZero_source (v : NonzeroPair) :
    ratio v.val ∈ chartZero.source ↔ v.val.2 ≠ 0 := by
  refine ⟨fun h h2 => ?_, fun h => ratio_of_snd_ne h ▸
    chartZero.map_target (by simp [chartZero_target])⟩
  rw [ratio, if_pos h2, chartZero_source] at h
  exact infty_notMem_range_coe h

theorem ratio_mem_chartInfty_source (v : NonzeroPair) :
    ratio v.val ∈ chartInfty.source ↔ v.val.1 ≠ 0 := by
  refine ⟨fun h h1 => ?_, fun h => ratio_of_fst_ne h ▸
    chartInfty.map_target (by simp [chartInfty_target])⟩
  have h2 : v.val.2 ≠ 0 := fun h2 => v.ne_zero (Prod.ext h1 h2)
  rw [ratio, if_neg h2, h1, zero_div, chartInfty_source,
    Set.mem_preimage, sphereInv_zero] at h
  exact infty_notMem_range_coe h

/-- The unit that a non-zero number gives. -/
def toUnit (z : ℂ) : ℂˣ := if h : z = 0 then 1 else Units.mk0 z h

theorem coe_toUnit {z : ℂ} (h : z ≠ 0) : (toUnit z : ℂ) = z := by
  rw [toUnit, dif_neg h, Units.val_mk0]

theorem toUnit_coe (a : ℂˣ) : toUnit a = a := Units.ext (coe_toUnit a.ne_zero)

theorem toUnit_smul (a : ℂˣ) {z : ℂ} (h : z ≠ 0) : toUnit (a • z) = toUnit z * a :=
  Units.ext (by
    rw [coe_toUnit ((smul_ne_zero_iff_ne a).2 h), Units.val_mul, coe_toUnit h, mul_comm]; rfl)

theorem contMDiffOn_toUnit : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω toUnit {z | z ≠ 0} := by
  have h := contMDiffOn_isOpenEmbedding_symm (I := 𝓘(ℂ)) (n := ω)
    (Units.isOpenEmbedding_val (R := ℂ))
  refine (h.mono fun z hz => ⟨toUnit z, coe_toUnit hz⟩).congr fun z hz => ?_
  have h2 := Topology.IsOpenEmbedding.toOpenPartialHomeomorph_left_inv _
    (Units.isOpenEmbedding_val (R := ℂ)) (x := toUnit z)
  rw [coe_toUnit hz] at h2
  exact h2.symm

theorem chartZero_mem : chartZero ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω (OnePoint ℂ) :=
  IsManifold.subset_maximalAtlas (Set.mem_insert _ _)

theorem chartInfty_mem : chartInfty ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω (OnePoint ℂ) :=
  IsManifold.subset_maximalAtlas (Set.mem_insert_of_mem _ rfl)

theorem contMDiffOn_ratio_snd : ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) ω
    (fun v : NonzeroPair => ratio v.val) {v | v.val.2 ≠ 0} := by
  have h1 : ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) ω (fun v : NonzeroPair => v.val.1 / v.val.2)
      {v | v.val.2 ≠ 0} :=
    (contDiffOn_fst.div contDiffOn_snd fun v hv => hv).contMDiffOn.comp
      (t := {v : ℂ × ℂ | v.2 ≠ 0}) NonzeroPair.contMDiff_val.contMDiffOn fun v hv => hv
  exact ((contMDiffOn_symm_of_mem_maximalAtlas chartZero_mem).comp h1
    fun v _ => by simp [chartZero_target]).congr fun v hv => ratio_of_snd_ne hv

theorem contMDiffOn_ratio_fst : ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) ω
    (fun v : NonzeroPair => ratio v.val) {v | v.val.1 ≠ 0} := by
  have h1 : ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) ω (fun v : NonzeroPair => v.val.2 / v.val.1)
      {v | v.val.1 ≠ 0} :=
    (contDiffOn_snd.div contDiffOn_fst fun v hv => hv).contMDiffOn.comp
      (t := {v : ℂ × ℂ | v.1 ≠ 0}) NonzeroPair.contMDiff_val.contMDiffOn fun v hv => hv
  exact ((contMDiffOn_symm_of_mem_maximalAtlas chartInfty_mem).comp h1
    fun v _ => by simp [chartInfty_target]).congr fun v hv => ratio_of_fst_ne hv

/-- A map to the non-zero pairs is holomorphic when its two components are. -/
theorem contMDiffOn_nonzeroPair {f : OnePoint ℂ × ℂˣ → NonzeroPair} {s : Set (OnePoint ℂ × ℂˣ)}
    (h1 : ContMDiffOn (𝓘(ℂ).prod 𝓘(ℂ)) 𝓘(ℂ) ω (fun q => (f q).val.1) s)
    (h2 : ContMDiffOn (𝓘(ℂ).prod 𝓘(ℂ)) 𝓘(ℂ) ω (fun q => (f q).val.2) s) :
    ContMDiffOn (𝓘(ℂ).prod 𝓘(ℂ)) 𝓘(ℂ, ℂ × ℂ) ω f s :=
  ((contMDiffOn_isOpenEmbedding_symm NonzeroPair.isOpenEmbedding_val).comp (h1.prodMk_space h2)
    fun q _ => ⟨f q, rfl⟩).congr fun _ _ =>
      (NonzeroPair.isOpenEmbedding_val.toOpenPartialHomeomorph_left_inv _).symm

theorem contMDiffOn_prodMk_toUnit {f : ℂ × ℂ → ℂ} (hf : ContDiff ℂ ω f)
    (h : ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) ω (fun v : NonzeroPair => ratio v.val) {v | f v.val ≠ 0}) :
    ContMDiffOn 𝓘(ℂ, ℂ × ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) ω
      (fun v : NonzeroPair => (ratio v.val, toUnit (f v.val))) {v | f v.val ≠ 0} :=
  h.prodMk (contMDiffOn_toUnit.comp (hf.contMDiff.comp NonzeroPair.contMDiff_val).contMDiffOn
    fun _ hv => hv)

theorem contMDiffOn_mul_unit {f : OnePoint ℂ → ℂ} {s : Set (OnePoint ℂ)}
    (hf : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω f s) : ContMDiffOn (𝓘(ℂ).prod 𝓘(ℂ)) 𝓘(ℂ) ω
      (fun q : OnePoint ℂ × ℂˣ => f q.1 * q.2) (s ×ˢ Set.univ) :=
  (hf.comp contMDiffOn_fst fun _ hq => hq.1).smul
    (Units.contMDiff_val.comp contMDiff_snd).contMDiffOn

/-- The trivialisation `v ↦ (v.1 / v.2, v.2)` of the Hopf bundle away from `∞`. -/
def hopfZero : Trivialization ℂˣ fun v : NonzeroPair => ratio v.val where
  toFun v := (ratio v.val, toUnit v.val.2)
  invFun q := ⟨(chartZero q.1 * q.2, q.2), fun h => q.2.ne_zero (Prod.ext_iff.1 h).2⟩
  source := {v | v.val.2 ≠ 0}
  target := chartZero.source ×ˢ Set.univ
  map_source' v hv := ⟨(ratio_mem_chartZero_source v).2 hv, Set.mem_univ _⟩
  map_target' q _ := q.2.ne_zero
  left_inv' v hv := by
    have hv' : v.val.2 ≠ 0 := hv
    refine NonzeroPair.ext (Prod.ext ?_ (coe_toUnit hv))
    change chartZero (ratio v.val) * toUnit v.val.2 = v.val.1
    rw [ratio_of_snd_ne hv', chartZero.right_inv (by simp [chartZero_target]), coe_toUnit hv',
      div_mul_cancel₀ _ hv']
  right_inv' q hq := by
    refine Prod.ext ?_ (toUnit_coe q.2)
    change ratio (chartZero q.1 * q.2, q.2) = q.1
    rw [ratio_of_snd_ne q.2.ne_zero, mul_div_cancel_right₀ _ q.2.ne_zero, chartZero.left_inv hq.1]
  open_source := isOpen_ne.preimage (continuous_snd.comp NonzeroPair.continuous_val)
  open_target := chartZero.open_source.prod isOpen_univ
  continuousOn_toFun := (contMDiffOn_prodMk_toUnit contDiff_snd contMDiffOn_ratio_snd).continuousOn
  continuousOn_invFun := (contMDiffOn_nonzeroPair (contMDiffOn_mul_unit
    (contMDiffOn_of_mem_maximalAtlas chartZero_mem))
    (Units.contMDiff_val.comp contMDiff_snd).contMDiffOn).continuousOn
  baseSet := chartZero.source
  open_baseSet := chartZero.open_source
  source_eq := Set.ext fun v => (ratio_mem_chartZero_source v).symm
  target_eq := rfl
  proj_toFun _ _ := rfl

/-- The trivialisation `v ↦ (v.1 / v.2, v.1)` of the Hopf bundle away from `0`. -/
def hopfInfty : Trivialization ℂˣ fun v : NonzeroPair => ratio v.val where
  toFun v := (ratio v.val, toUnit v.val.1)
  invFun q := ⟨(q.2, chartInfty q.1 * q.2), fun h => q.2.ne_zero (Prod.ext_iff.1 h).1⟩
  source := {v | v.val.1 ≠ 0}
  target := chartInfty.source ×ˢ Set.univ
  map_source' v hv := ⟨(ratio_mem_chartInfty_source v).2 hv, Set.mem_univ _⟩
  map_target' q _ := q.2.ne_zero
  left_inv' v hv := by
    have hv' : v.val.1 ≠ 0 := hv
    refine NonzeroPair.ext (Prod.ext (coe_toUnit hv) ?_)
    change chartInfty (ratio v.val) * toUnit v.val.1 = v.val.2
    rw [ratio_of_fst_ne hv', chartInfty.right_inv (by simp [chartInfty_target]), coe_toUnit hv',
      div_mul_cancel₀ _ hv']
  right_inv' q hq := by
    refine Prod.ext ?_ (toUnit_coe q.2)
    change ratio (q.2, chartInfty q.1 * q.2) = q.1
    rw [ratio_of_fst_ne q.2.ne_zero, mul_div_cancel_right₀ _ q.2.ne_zero,
      chartInfty.left_inv hq.1]
  open_source := isOpen_ne.preimage (continuous_fst.comp NonzeroPair.continuous_val)
  open_target := chartInfty.open_source.prod isOpen_univ
  continuousOn_toFun := (contMDiffOn_prodMk_toUnit contDiff_fst contMDiffOn_ratio_fst).continuousOn
  continuousOn_invFun := (contMDiffOn_nonzeroPair
    (Units.contMDiff_val.comp contMDiff_snd).contMDiffOn (contMDiffOn_mul_unit
    (contMDiffOn_of_mem_maximalAtlas chartInfty_mem))).continuousOn
  baseSet := chartInfty.source
  open_baseSet := chartInfty.open_source
  source_eq := Set.ext fun v => (ratio_mem_chartInfty_source v).symm
  target_eq := rfl
  proj_toFun _ _ := rfl

theorem ratio_smul (a : ℂˣ) (v : ℂ × ℂ) : ratio (a • v) = ratio v := by
  by_cases h : v.2 = 0
  · exact (if_pos ((congrArg (a • ·) h).trans (smul_zero a))).trans (if_pos h).symm
  · exact (if_neg ((smul_ne_zero_iff_ne a).2 h)).trans
      ((congrArg _ (mul_div_mul_left _ _ a.ne_zero)).trans (if_neg h).symm)

/-- The Hopf bundle: the non-zero pairs `v` of complex numbers over the Riemann sphere, with the
projection `v ↦ v.1 / v.2`. -/
def hopf : HolomorphicPrincipalBundle.{0} ℂ ℂˣ (OnePoint ℂ) :=
  have h (s : OnePoint ℂ) : ∃ e : Trivialization ℂˣ fun v : NonzeroPair => ratio v.val,
      s ∈ e.baseSet ∧ (∀ v ∈ e.source, ∀ a : ℂˣ, (e (op a • v)).2 = (e v).2 * a) ∧
      ContMDiffOn 𝓘(ℂ, ℂ × ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) ω e e.source ∧
      ContMDiffOn (𝓘(ℂ).prod 𝓘(ℂ)) 𝓘(ℂ, ℂ × ℂ) ω e.toOpenPartialHomeomorph.symm e.target := by
    induction s using OnePoint.rec with
    | infty =>
      have h0 : (∞ : OnePoint ℂ) ∈ chartInfty.source := mem_chart_source ℂ (∞ : OnePoint ℂ)
      exact ⟨hopfInfty, h0, fun v hv a => toUnit_smul a hv,
        contMDiffOn_prodMk_toUnit contDiff_fst contMDiffOn_ratio_fst, contMDiffOn_nonzeroPair
          (Units.contMDiff_val.comp contMDiff_snd).contMDiffOn
          (contMDiffOn_mul_unit (contMDiffOn_of_mem_maximalAtlas chartInfty_mem))⟩
    | coe z =>
      have h0 : (z : OnePoint ℂ) ∈ chartZero.source := mem_chart_source ℂ (z : OnePoint ℂ)
      exact ⟨hopfZero, h0, fun v hv a => toUnit_smul a hv,
        contMDiffOn_prodMk_toUnit contDiff_snd contMDiffOn_ratio_snd, contMDiffOn_nonzeroPair
          (contMDiffOn_mul_unit (contMDiffOn_of_mem_maximalAtlas chartZero_mem))
          (Units.contMDiff_val.comp contMDiff_snd).contMDiffOn⟩
  { E := NonzeroPair
    proj := fun v => ratio v.val
    proj_smul := fun a v => ratio_smul a.unop v.val
    exists_trivialization := fun s => (h s).imp fun _ he => ⟨he.1, he.2.1⟩
    exists_holomorphic_trivialization := h }

/-- There is no map of bundles from the trivial bundle to the Hopf bundle, which has no holomorphic
section. -/
theorem isEmpty_trivial_hom_hopf : IsEmpty (trivial ℂ ℂˣ (OnePoint ℂ) ⟶ hopf) := by
  refine ⟨fun f => ?_⟩
  let σ : OnePoint ℂ → NonzeroPair := fun s => PrincipalBundle.Hom.toFun f.1 (s, (1 : ℂˣ))
  have hσ : ContMDiff 𝓘(ℂ) 𝓘(ℂ, ℂ × ℂ) ω σ := f.2.comp contMDiff_trivial_one
  have h (s : OnePoint ℂ) : ratio (σ s).val = s := PrincipalBundle.Hom.proj_comp f.1 (s, (1 : ℂˣ))
  have h2 : (σ ∞).val = (σ ((0 : ℂ) : OnePoint ℂ)).val :=
    ((NonzeroPair.contMDiff_val.comp hσ).mdifferentiable (by simp)).apply_eq_of_compactSpace _ _
  exact infty_ne_coe (0 : ℂ) ((h _).symm.trans ((congrArg ratio h2).trans (h _)))

end Hopf

end

end HolomorphicPrincipalBundle.Sanity
