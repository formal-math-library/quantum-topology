/-
Tests for supermanifolds with complex functions.
-/
import Canon.FurtherTheory.StolzTeichner.CSManifold
import Canon.Lemmas.FurtherTheory.StolzTeichner.Bump
import Canon.Lemmas.FurtherTheory.StolzTeichner.DomainMap
import Canon.Lemmas.FurtherTheory.StolzTeichner.OrdinaryManifold
import Canon.Lemmas.FurtherTheory.StolzTeichner.Quotient
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Topology.ContinuousMap.Units
import Mathlib.Topology.Instances.RatLemmas

/-!
# Tests for supermanifolds with complex functions

The exterior algebra `Λ[θ₁, …, θ_q]` represents tuples of odd elements, and the superdomain
`ℝ^{p|q}` represents tuples of `p` even functions with real values and `q` odd functions.  Functions
have one value at each point, separate the points and determine the morphisms.  The super Euclidean
line `ℝ^{1|1}` is a group.  The rational numbers and the continuous functions on the real line do
not belong to a supermanifold.  A manifold with its smooth complex functions is a supermanifold, and
the smooth maps to the manifold are the morphisms to this supermanifold.
-/

noncomputable section

section Tests

open TopologicalSpace Set
open scoped Manifold ContDiff

universe u

namespace FurtherTheory.ComplexSuperalgebra.Sanity

/-- An odd element squares to zero. -/
theorem odd_mul_self (A : ComplexSuperalgebra.{u}) {a : A} (ha : A.parity a = -a) : a * a = 0 := by
  have := IsAddTorsionFree.of_isTorsionFree ℂ A
  have h := A.odd_comm a a ha
  rwa [ha, neg_mul, self_eq_neg] at h

/-- A superalgebra with nothing odd is commutative. -/
theorem commute_of_all_even (A : ComplexSuperalgebra.{u}) (h : ∀ a : A, A.parity a = a) (a b : A) :
    a * b = b * a :=
  A.even_comm a b (h a)

/-- Every element is the sum of an even and an odd one. -/
theorem exists_add_eq (A : ComplexSuperalgebra.{u}) (a : A) :
    ∃ b c, A.parity b = b ∧ A.parity c = -c ∧ a = b + c := by
  refine ⟨(2⁻¹ : ℂ) • (a + A.parity a), (2⁻¹ : ℂ) • (a - A.parity a), ?_, ?_, ?_⟩
  · rw [A.parity_smul, map_add, A.parity_parity, add_comm]
  · rw [A.parity_smul, map_sub, A.parity_parity, ← smul_neg, neg_sub]
  · rw [← smul_add, add_add_sub_cancel, ← two_smul ℂ a, smul_smul]
    norm_num

/-- A commutative superalgebra over `ℂ` is a real one with an even square root of `-1`. -/
theorem exists_iff (B : SuperCommAlgebra.{u}) :
    (∃ A : ComplexSuperalgebra.{u}, A.toSuperCommAlgebra = B) ↔
      ∃ i : B, B.parity i = i ∧ i * i = -1 := by
  constructor
  · rintro ⟨A, rfl⟩
    refine ⟨algebraMap ℂ A Complex.I, parity_algebraMap A _, ?_⟩
    rw [← map_mul, Complex.I_mul_I, map_neg, map_one]
  · rintro ⟨i, hi, h⟩
    let l : ℂ →ₐ[ℝ] B := Complex.lift ⟨i, h⟩
    have hl : ∀ z, B.parity (l z) = l z := fun z => by
      simp [l, Complex.liftAux_apply, map_add, map_smul, AlgEquiv.commutes, hi]
    let : Algebra ℂ B := l.toRingHom.toAlgebra' fun z a => B.even_comm (l z) a (hl z)
    refine ⟨{ toSuperCommAlgebra := B, coe_smul := fun r a => ?_, parity_smul := fun z a => ?_ },
      rfl⟩
    · exact (congrArg (· * a) (l.commutes r)).trans (Algebra.smul_def r a).symm
    · exact (map_mul B.parity (l z) a).trans (congrArg (· * B.parity a) (hl z))

/-- The real numbers are not a superalgebra over `ℂ`. -/
theorem isEmpty_algEquiv_real (A : ComplexSuperalgebra.{u}) : IsEmpty (A ≃ₐ[ℝ] ℝ) := by
  refine ⟨fun e => ?_⟩
  have h : e (algebraMap ℂ A Complex.I) * e (algebraMap ℂ A Complex.I) = -1 := by
    rw [← map_mul, ← map_mul, Complex.I_mul_I, map_neg, map_one, map_neg, map_one]
  nlinarith [mul_self_nonneg (e (algebraMap ℂ A Complex.I))]

/-- The exterior algebra `Λ[θ₁, …, θ_q]` over `ℂ` as a superalgebra. -/
def exterior (q : ℕ) : ComplexSuperalgebra.{0} where
  carrier := ExteriorAlgebra ℂ (Fin q → ℂ)
  parity := (AlgEquiv.ofBijective CliffordAlgebra.involute
    CliffordAlgebra.involute_involutive.bijective).restrictScalars ℝ
  parity_parity a := CliffordAlgebra.involute_involutive a
  even_comm _ b h := (ExteriorAlgebra.commute_of_involute_eq_self b h).symm
  odd_comm _ b h :=
    ((ExteriorAlgebra.mul_eq_mul_involute_of_involute_eq_neg (CliffordAlgebra.involute b) h).trans
      (congrArg _ (CliffordAlgebra.involute_involutive b))).symm
  coe_smul _ _ := rfl
  parity_smul c a := map_smul CliffordAlgebra.involute c a

/-- The generators of the exterior algebra. -/
def theta {q : ℕ} (j : Fin q) : exterior q :=
  ExteriorAlgebra.ι ℂ (Pi.single j 1 : Fin q → ℂ)

/-- The exterior algebra on `q` generators has dimension `2 ^ q`. -/
theorem finrank_exterior (q : ℕ) : Module.finrank ℂ (exterior q) = 2 ^ q := by
  refine (Module.finrank_eq_card_basis (grassmannBasis q)).trans ?_
  rw [Fintype.card_finset, Fintype.card_fin]

/-- Homomorphisms from the exterior algebra are tuples of odd elements. -/
theorem existsUnique_hom {q : ℕ} (B : ComplexSuperalgebra.{0}) (b : Fin q → B)
    (hb : ∀ j, B.parity (b j) = -b j) : ∃! f : Hom (exterior q) B, ∀ j, f (theta j) = b j := by
  have hodd : ∀ v, B.parity (Fintype.linearCombination ℂ b v) = -Fintype.linearCombination ℂ b v :=
    fun v => by
      rw [Fintype.linearCombination_apply, map_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [B.parity_smul, hb, smul_neg]
  let F : ExteriorAlgebra ℂ (Fin q → ℂ) →ₐ[ℂ] B :=
    ExteriorAlgebra.lift ℂ ⟨Fintype.linearCombination ℂ b, fun v => odd_mul_self B (hodd v)⟩
  have hF : ∀ v, F (ExteriorAlgebra.ι ℂ v) = Fintype.linearCombination ℂ b v :=
    fun v => ExteriorAlgebra.lift_ι_apply _ _ _ _
  refine ⟨{ toAlgHom := F, map_parity := fun a => ?_ }, fun j => ?_, fun g hg => ?_⟩
  · change F (CliffordAlgebra.involute (a : ExteriorAlgebra ℂ (Fin q → ℂ))) = B.parity (F a)
    induction a using ExteriorAlgebra.induction with
    | algebraMap r => rw [AlgHom.commutes, AlgHom.commutes, parity_algebraMap]
    | ι v => rw [show CliffordAlgebra.involute (ExteriorAlgebra.ι ℂ v) = -ExteriorAlgebra.ι ℂ v from
        CliffordAlgebra.involute_ι v, map_neg, hF, hodd]
    | mul a b ha hb => simp only [map_mul, ha, hb]
    | add a b ha hb => simp only [map_add, ha, hb]
  · refine (hF _).trans ?_
    simp
  · refine Hom.ext (funext (DFunLike.congr_fun (f := g.toAlgHom) (g := F)
      (ExteriorAlgebra.hom_ext (LinearMap.pi_ext' fun j => LinearMap.ext_ring ?_))))
    refine (hg j).trans ((hF _).trans ?_).symm
    simp

theorem theta_mul_theta_ne_zero : (theta 0 * theta 1 : exterior 2) ≠ 0 := fun h => by
  have hc : (Finset.univ : Finset (Fin 2)).card = 2 := by simp
  refine (grassmannBasis 2).ne_zero Finset.univ ?_
  rw [grassmannBasis, ExteriorAlgebra.basis_apply_ofCard _ hc, ExteriorAlgebra.ιMulti_family,
    Set.powersetCard.ofFinEmbEquiv_symm_apply, ExteriorAlgebra.ιMulti_apply]
  have he : ⇑(Finset.univ.orderEmbOfFin hc) = id :=
    (Finset.orderEmbOfFin_unique hc (fun _ => Finset.mem_univ _) strictMono_id).symm
  refine Eq.trans ?_ h
  simp [List.ofFn_succ, he]
  rfl

/-- Odd elements need not commute: there are two with a product that is not zero, and it changes
sign with the order. -/
theorem exists_odd_mul_ne_zero : ∃ (A : ComplexSuperalgebra.{0}) (a b : A),
    A.parity a = -a ∧ A.parity b = -b ∧ a * b ≠ 0 ∧ a * b = -(b * a) :=
  ⟨exterior 2, theta 0, theta 1, CliffordAlgebra.involute_ι _, CliffordAlgebra.involute_ι _,
    theta_mul_theta_ne_zero, ExteriorAlgebra.mul_eq_neg_mul_of_involute_eq_neg
      (CliffordAlgebra.involute_ι _) (CliffordAlgebra.involute_ι _)⟩

/-- The complex numbers, all of them even. -/
def complexNumbers : ComplexSuperalgebra.{0} where
  carrier := ℂ
  parity := AlgEquiv.refl
  parity_parity _ := rfl
  even_comm a b _ := mul_comm a b
  odd_comm a b _ := mul_comm a b
  coe_smul _ _ := rfl
  parity_smul _ _ := rfl

/-- The complex numbers have exactly one homomorphism to each superalgebra.  In particular complex
conjugation is not a homomorphism. -/
theorem nonempty_unique_hom (A : ComplexSuperalgebra.{0}) :
    Nonempty (Unique (Hom complexNumbers A)) :=
  ⟨{ default := ⟨Algebra.ofId ℂ A, fun c => (parity_algebraMap A c).symm⟩
     uniq := fun f => Hom.ext (funext f.toAlgHom.commutes) }⟩

/-- Homomorphisms over the complex numbers are linear over the real ones. -/
theorem hom_real_smul {A B : ComplexSuperalgebra.{u}} (f : Hom A B) (r : ℝ) (a : A) :
    f (r • a) = r • f a := by
  rw [← A.coe_smul, ← B.coe_smul]
  exact map_smul f.toAlgHom (r : ℂ) a

/-- Homomorphisms keep the parity: none sends an odd generator to a product of two. -/
theorem hom_theta_ne (f : Hom (exterior 1) (exterior 2)) : f (theta 0) ≠ theta 0 * theta 1 := by
  intro h
  have := IsAddTorsionFree.of_isTorsionFree ℂ (exterior 2)
  have ho : (exterior 1).parity (theta 0) = -theta 0 := CliffordAlgebra.involute_ι _
  have h₀ : ∀ j, (exterior 2).parity (theta j) = -theta j := fun j => CliffordAlgebra.involute_ι _
  have := f.map_parity (theta 0)
  rw [ho, map_neg, h, map_mul, h₀, h₀, neg_mul_neg, neg_eq_self] at this
  exact theta_mul_theta_ne_zero this

end FurtherTheory.ComplexSuperalgebra.Sanity

namespace FurtherTheory.SuperTrivialization.Sanity

variable {X : Type u} [TopologicalSpace X] {p q : ℕ}

section Odd

variable {functions : Opens X → ComplexSuperalgebra.{u}}
  {restrict : ∀ {U V : Opens X}, U ≤ V → ComplexSuperalgebra.Hom (functions V) (functions U)}
  (t : SuperTrivialization functions restrict p q)

include t

/-- In a trivialisation of positive odd dimension there is an odd function other than zero. -/
theorem exists_odd (hq : 0 < q) {x : X} (hx : x ∈ t.domain) :
    ∃ a : functions (Supermanifold.chartPreimage t.chart t.image),
      (functions _).parity a = -a ∧ a ≠ 0 := by
  let θ : grassmannFunctions p q t.image :=
    ofGrassmann t.image (ExteriorAlgebra.ι ℂ (Pi.single ⟨0, hq⟩ 1))
  refine ⟨(t.triv t.image le_rfl).symm θ, (t.triv t.image le_rfl).injective (Subtype.ext
    (funext fun y => ?_)), fun h => ?_⟩
  · rw [t.triv_parity, map_neg, AlgEquiv.apply_symm_apply]
    exact CliffordAlgebra.involute_ι _
  · have h' := congrArg (t.triv t.image le_rfl) h
    rw [AlgEquiv.apply_symm_apply, map_zero] at h'
    have := congrFun (congrArg Subtype.val h') (t.chart ⟨x, hx⟩)
    change ExteriorAlgebra.ι ℂ (Pi.single (⟨0, hq⟩ : Fin q) (1 : ℂ) : Fin q → ℂ) = 0 at this
    simp [ExteriorAlgebra.ι_eq_zero_iff] at this

/-- A function is determined by its restrictions to the members of a cover. -/
theorem eq_of_restrict_eq {ι : Type*} {V : ι → Opens (EuclideanSpace ℝ (Fin p))}
    (hV : ∀ i, V i ≤ t.image) (hc : t.image ≤ iSup V)
    {a b : functions (Supermanifold.chartPreimage t.chart t.image)}
    (h : ∀ i, restrict (Supermanifold.chartPreimage_mono t.chart (hV i)) a =
      restrict (Supermanifold.chartPreimage_mono t.chart (hV i)) b) : a = b := by
  refine (t.triv t.image le_rfl).injective (Subtype.ext (funext fun x => ?_))
  obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (hc x.2)
  have key := fun a => t.triv_restrict (V i) t.image (hV i) le_rfl a ⟨x.1, hi⟩
  exact (key a).symm.trans ((congrArg (fun a => (t.triv (V i) (hV i) a).1 _) (h i)).trans (key b))

/-- A trivialisation describes the functions as the tensor product of the smooth functions and an
exterior algebra. -/
theorem nonempty_algEquiv_tensor :
    Nonempty (functions (Supermanifold.chartPreimage t.chart t.image) ≃ₐ[ℂ]
      TensorProduct ℂ (smoothFunctions t.image) (ExteriorAlgebra ℂ (Fin q → ℂ))) :=
  ⟨(t.triv t.image le_rfl).trans (tensorEquiv q t.image).symm⟩

end Odd

/-- The continuous complex functions on a topological space, all of them even. -/
def continuousFunctions (X : Type u) [TopologicalSpace X] : ComplexSuperalgebra.{u} where
  carrier := C(X, ℂ)
  parity := AlgEquiv.refl
  parity_parity _ := rfl
  even_comm a b _ := mul_comm a b
  odd_comm a b _ := mul_comm a b
  coe_smul _ _ := rfl
  parity_smul _ _ := rfl

/-- The restriction of continuous functions. -/
def restrictContinuous {U V : Opens X} (h : U ≤ V) :
    ComplexSuperalgebra.Hom (continuousFunctions V) (continuousFunctions U) where
  toFun (f : C(V, ℂ)) := f.comp ⟨Opens.inclusion h, continuous_inclusion h⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl
  map_parity _ := rfl

/-- A trivialisation of the continuous functions would keep their values. -/
theorem algebraMapInv_triv
    (t : SuperTrivialization (fun U : Opens X => continuousFunctions U) restrictContinuous p q)
    (a : C(Supermanifold.chartPreimage t.chart t.image, ℂ)) (y : t.domain) :
    ExteriorAlgebra.algebraMapInv ((t.triv t.image le_rfl a).1 (t.chart y)) =
      a ⟨y.1, y, (t.chart y).2, rfl⟩ := by
  by_contra h
  let ε (V : Opens (EuclideanSpace ℝ (Fin p))) (z : V) : grassmannFunctions p q V →ₐ[ℂ] ℂ :=
    (ExteriorAlgebra.algebraMapInv.comp (Pi.evalAlgHom ℂ (fun _ => _) z)).comp (Subalgebra.val _)
  let d := ε _ (t.chart y) (t.triv t.image le_rfl a)
  have hm : ∀ y : t.domain, y.1 ∈ Supermanifold.chartPreimage t.chart t.image := fun y =>
    ⟨y, (t.chart y).2, rfl⟩
  let b : C(t.image, ℂ) := ⟨fun z => a ⟨_, hm (t.chart.symm z)⟩, a.continuous.comp
    ((continuous_subtype_val.comp t.chart.symm.continuous).subtype_mk _)⟩
  have hb : ∀ w, b (t.chart w) = a ⟨w.1, hm w⟩ := fun w =>
    congrArg (fun w : t.domain => a ⟨w.1, hm w⟩) (t.chart.symm_apply_apply w)
  let V := Supermanifold.openImage ⟨{z | b z ≠ d}, isOpen_ne.preimage b.continuous⟩
  have hV : V ≤ t.image := by
    rintro _ ⟨z, -, rfl⟩
    exact z.2
  have hyV : (t.chart y).1 ∈ V := ⟨t.chart y, (hb y).trans_ne (Ne.symm h), rfl⟩
  have hu : IsUnit (restrictContinuous (Supermanifold.chartPreimage_mono t.chart hV)
      (a - algebraMap ℂ C(_, ℂ) d)) := by
    refine ContinuousMap.isUnit_iff_forall_isUnit _ |>.2 fun x => isUnit_iff_ne_zero.2 ?_
    obtain ⟨_, w, ⟨z, hz, hzw⟩, rfl⟩ := x
    obtain rfl : z = t.chart w := Subtype.ext hzw
    exact sub_ne_zero.2 ((hb w).symm.trans_ne hz)
  refine ((hu.map (t.triv V hV)).map (ε V ⟨_, hyV⟩)).ne_zero ?_
  refine (congrArg ExteriorAlgebra.algebraMapInv
    (t.triv_restrict V _ hV le_rfl (a - algebraMap ℂ C(_, ℂ) d) ⟨_, hyV⟩)).trans ?_
  refine (map_sub ((ε _ (t.chart y)).comp (t.triv t.image le_rfl).toAlgHom) _ _).trans ?_
  exact sub_eq_zero.2 (AlgHom.commutes ((ε _ (t.chart y)).comp (t.triv _ le_rfl).toAlgHom) d).symm

/-- The continuous functions on the real line have no trivialisation. -/
theorem domain_eq_bot (t : SuperTrivialization (fun U : Opens ℝ => continuousFunctions U)
    restrictContinuous p q) : t.domain = ⊥ := by
  by_contra h
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x ∈ t.domain := (Opens.ne_bot_iff_nonempty _).1 h
  obtain ⟨i⟩ : Nonempty (Fin p) := by
    by_contra hp
    have := not_nonempty_iff.1 hp
    have : Subsingleton t.image :=
      ⟨fun a b => Subtype.ext (WithLp.ofLp_injective 2 (funext isEmptyElim))⟩
    have hU : Subsingleton t.domain := t.chart.toEquiv.subsingleton
    refine not_isOpen_singleton x ?_
    have hD : {x} = t.domain.1 := (Set.singleton_subset_iff.2 hx).antisymm
      fun y hy => congrArg Subtype.val (hU.elim ⟨y, hy⟩ ⟨x, hx⟩)
    exact hD ▸ t.domain.2
  let x' := t.chart ⟨x, hx⟩
  let a : C(Supermanifold.chartPreimage t.chart t.image, ℂ) :=
    ⟨fun y => (|(t.chart ⟨y.1, by obtain ⟨_, w, -, rfl⟩ := y; exact w.2⟩).1 i - x'.1 i| : ℝ), by
      fun_prop⟩
  let f : smoothFunctions t.image :=
    applyForm ExteriorAlgebra.algebraMapInv.toLinearMap (t.triv t.image le_rfl a)
  have hf : ∀ v ∈ t.image, extendZero f.1 v = (|v i - x'.1 i| : ℝ) := fun v hv => by
    obtain ⟨y, hy⟩ := t.chart.surjective ⟨v, hv⟩
    have hv' : (t.chart y).1 = v := congrArg Subtype.val hy
    rw [← hv']
    exact (extendZero_apply f.1 (t.chart y)).trans (algebraMapInv_triv t a y)
  have h₁ : DifferentiableAt ℝ
      (fun v : EuclideanSpace ℝ (Fin p) => ((|v i - x'.1 i| : ℝ) : ℂ)) x' :=
    (differentiableAt_extendZero f x').congr_of_eventuallyEq
      (Filter.eventually_of_mem (t.image.2.mem_nhds x'.2) fun v hv => (hf v hv).symm)
  have h₂ : DifferentiableAt ℝ (fun v : EuclideanSpace ℝ (Fin p) => |v i - x'.1 i|) x' :=
    Complex.reCLM.differentiableAt.comp _ h₁
  have h₃ : DifferentiableAt ℝ (fun s : ℝ => x'.1 + s • EuclideanSpace.single i (1 : ℝ)) 0 :=
    (differentiableAt_id.smul_const _).const_add _
  have h₄ : (fun v : EuclideanSpace ℝ (Fin p) => |v i - x'.1 i|) ∘
      (fun s : ℝ => x'.1 + s • EuclideanSpace.single i (1 : ℝ)) = abs := by
    funext s; simp
  exact not_differentiableAt_abs_zero (h₄ ▸ DifferentiableAt.comp 0 (by simpa using h₂) h₃)

end FurtherTheory.SuperTrivialization.Sanity

namespace FurtherTheory.CSManifold.Sanity

open ComplexSuperalgebra.Sanity (exterior theta theta_mul_theta_ne_zero)

/-- The empty set has only one function. -/
theorem subsingleton_functions_bot (M : CSManifold.{u}) : Subsingleton (M.functions ⊥) := by
  have h : iSup (PEmpty.elim : PEmpty.{u + 1} → Opens M.space) = ⊥ := iSup_of_empty _
  rw [← h]
  exact ⟨fun a b => ext_restrict fun i => i.elim⟩

/-- Functions on disjoint open sets can be chosen independently. -/
theorem existsUnique_sup (M : CSManifold.{u}) {U V : Opens M.space} (h : Disjoint U V)
    (a : M.functions U) (b : M.functions V) : ∃! c : M.functions (U ⊔ V),
      M.restrict le_sup_left c = a ∧ M.restrict le_sup_right c = b := by
  let W : ULift.{u} Bool → Opens M.space := fun i => cond i.down U V
  have hW : iSup W = U ⊔ V := le_antisymm
    (iSup_le fun i => by rcases i with ⟨_ | _⟩; exacts [le_sup_right, le_sup_left])
    (sup_le (le_iSup W ⟨true⟩) (le_iSup W ⟨false⟩))
  have hs : ∀ {O : Opens M.space}, O = ⊥ → Subsingleton (M.functions O) := fun hO => by
    rw [hO]
    exact subsingleton_functions_bot M
  obtain ⟨c, hc, hu⟩ := M.glue W (fun i => match i with | ⟨true⟩ => a | ⟨false⟩ => b) fun i j => by
    rcases i with ⟨_ | _⟩ <;> rcases j with ⟨_ | _⟩
    · rfl
    · exact (hs (h.symm.eq_bot)).elim _ _
    · exact (hs h.eq_bot).elim _ _
    · rfl
  refine ⟨M.restrict hW.ge c, ⟨?_, ?_⟩, fun d hd => ?_⟩
  · exact (M.restrict_restrict _ _ _).trans (hc ⟨true⟩)
  · exact (M.restrict_restrict _ _ _).trans (hc ⟨false⟩)
  · rw [← hu (M.restrict hW.le d) fun i => ?_, M.restrict_restrict, M.restrict_refl]
    rcases i with ⟨_ | _⟩
    · exact (M.restrict_restrict _ _ _).trans hd.2
    · exact (M.restrict_restrict _ _ _).trans hd.1

/-- The constants are no sheaf: on the union of two disjoint open sets with functions there is an
idempotent other than `0` and `1`. -/
theorem exists_idempotent (M : CSManifold.{u}) {U V : Opens M.space} (h : Disjoint U V)
    [Nontrivial (M.functions U)] [Nontrivial (M.functions V)] :
    ∃ e : M.functions (U ⊔ V), e * e = e ∧ e ≠ 0 ∧ e ≠ 1 := by
  obtain ⟨e, ⟨h₁, h₀⟩, hu⟩ := existsUnique_sup M h 1 0
  refine ⟨e, hu _ ⟨by rw [map_mul, h₁, one_mul], by rw [map_mul, h₀, zero_mul]⟩, ?_, ?_⟩
  · rintro rfl
    exact zero_ne_one ((map_zero _).symm.trans h₁)
  · rintro rfl
    exact zero_ne_one (h₀.symm.trans (map_one _))

/-- Every function on an open set has exactly one value at each point. -/
theorem existsUnique_hasValue (M : CSManifold.{u}) {U : Opens M.space} {x : M.space} (hx : x ∈ U)
    (a : M.functions U) : ∃! c : ℂ, M.HasValue a x c := by
  obtain ⟨c, hc⟩ := exists_hasValue hx a
  exact ⟨c, hc, fun d hd => hd.unique hx hc⟩

/-- The value of a function can be read off in any trivialisation. -/
theorem hasValue_iff_triv {M : CSManifold.{u}} (t : M.Trivialization M.evenDim M.oddDim)
    {V : Opens (EuclideanSpace ℝ (Fin M.evenDim))} (hV : V ≤ t.image)
    (a : M.functions (Supermanifold.chartPreimage t.chart V)) (z : V) (c : ℂ) :
    M.HasValue a (t.chart.symm ⟨z.1, hV z.2⟩).1 c ↔
      ExteriorAlgebra.algebraMapInv ((t.triv V hV a).1 z) = c := by
  have hz : t.chart (t.chart.symm ⟨z.1, hV z.2⟩) = ⟨z.1, hV z.2⟩ := t.chart.apply_symm_apply _
  have hU : t.coords (Supermanifold.chartPreimage t.chart V) ≤ V := by
    rintro _ ⟨y, ⟨x, hx, hxy⟩, rfl⟩
    obtain rfl : x = t.chart.symm y := Subtype.ext hxy
    rwa [mem_preimage, t.chart.apply_symm_apply] at hx
  have hx := (t.chart.symm ⟨z.1, hV z.2⟩).2
  have hxU : (t.chart.symm ⟨z.1, hV z.2⟩).1 ∈ Supermanifold.chartPreimage t.chart V :=
    ⟨_, by rw [mem_preimage, hz]; exact z.2, rfl⟩
  have h : t.eval hx hxU a = (t.triv V hV a).1 z :=
    (t.triv_restrict _ V hU hV a (t.point hx hxU)).trans (congrArg (t.triv V hV a).1
      (Subtype.ext (show (t.chart _).1 = z.1 from congrArg Subtype.val hz)))
  rw [hasValue_iff t hx hxU, h]

/-- The value of a constant function is the constant. -/
theorem hasValue_algebraMap (M : CSManifold.{u}) {U : Opens M.space} {x : M.space} (hx : x ∈ U)
    (z : ℂ) : M.HasValue (algebraMap ℂ (M.functions U) z) x z := by
  obtain ⟨t, ht⟩ := M.locallyTrivial x
  rw [hasValue_iff t ht hx, AlgHom.commutes, AlgHom.commutes]
  rfl

/-- Values are compatible with sums. -/
theorem hasValue_add (M : CSManifold.{u}) {U : Opens M.space} {x : M.space} (hx : x ∈ U)
    {a b : M.functions U} {c d : ℂ} (ha : M.HasValue a x c) (hb : M.HasValue b x d) :
    M.HasValue (a + b) x (c + d) := by
  obtain ⟨t, ht⟩ := M.locallyTrivial x
  rw [hasValue_iff t ht hx] at ha hb ⊢
  rw [map_add, map_add, ha, hb]

/-- Values are compatible with products. -/
theorem hasValue_mul (M : CSManifold.{u}) {U : Opens M.space} {x : M.space} (hx : x ∈ U)
    {a b : M.functions U} {c d : ℂ} (ha : M.HasValue a x c) (hb : M.HasValue b x d) :
    M.HasValue (a * b) x (c * d) := by
  obtain ⟨t, ht⟩ := M.locallyTrivial x
  rw [hasValue_iff t ht hx] at ha hb ⊢
  rw [map_mul, map_mul, ha, hb]

/-- A function is invertible if and only if it has nowhere the value zero. -/
theorem isUnit_iff (M : CSManifold.{u}) {U : Opens M.space} (a : M.functions U) :
    IsUnit a ↔ ∀ x ∈ U, ¬ M.HasValue a x 0 := by
  refine ⟨fun ha x hx h => h.ne_zero ha hx rfl, fun h => ?_⟩
  have key : ∀ x : U, ∃ (V : Opens M.space) (hV : V ≤ U), x.1 ∈ V ∧ IsUnit (M.restrict hV a) :=
    fun x => by
      obtain ⟨c, hc⟩ := exists_hasValue x.2 a
      exact hc.exists_isUnit fun h₀ => h x.1 x.2 (h₀ ▸ hc)
  choose V hV hx hu using key
  choose b hb hb' using fun x => isUnit_iff_exists.1 (hu x)
  obtain ⟨c, hc, -⟩ := existsUnique_glue hV (fun x hx' => ⟨⟨x, hx'⟩, hx _⟩) b fun x y => by
    refine left_inv_eq_right_inv (a := M.restrict (inf_le_left.trans (hV x)) a) ?_ ?_
    · rw [← M.restrict_restrict inf_le_left (hV x), ← map_mul, hb', map_one]
    · rw [show M.restrict (inf_le_left.trans (hV x)) a = M.restrict inf_le_right
        (M.restrict (hV y) a) from (M.restrict_restrict _ _ _).symm, ← map_mul, hb, map_one]
  refine isUnit_iff_exists.2 ⟨c, eq_of_locally_eq fun x hx' => ⟨_, hV ⟨x, hx'⟩, hx _, ?_⟩,
    eq_of_locally_eq fun x hx' => ⟨_, hV ⟨x, hx'⟩, hx _, ?_⟩⟩
  · rw [map_mul, hc, hb, map_one]
  · rw [map_mul, hc, hb', map_one]

/-- The functions with the value zero at all points are the nilpotent ones. -/
theorem isNilpotent_iff (M : CSManifold.{u}) {U : Opens M.space} (a : M.functions U) :
    IsNilpotent a ↔ ∀ x ∈ U, M.HasValue a x 0 := by
  refine ⟨fun h x hx => ?_, fun h => ⟨M.oddDim + 1, M.ext_eval fun t x hx hxU => ?_⟩⟩
  · obtain ⟨t, ht⟩ := M.locallyTrivial x
    rw [hasValue_iff t ht hx]
    exact ((h.map (t.eval ht hx)).map ExteriorAlgebra.algebraMapInv).eq_zero
  · have := sub_pow_eq_zero ((hasValue_iff t hx hxU).1 (h x hxU))
    rwa [map_zero, sub_zero, ← map_pow, ← map_zero (t.eval hx hxU)] at this

/-- An odd function has the value zero at all points. -/
theorem hasValue_zero_of_odd (M : CSManifold.{u}) {U : Opens M.space} {a : M.functions U}
    (ha : (M.functions U).parity a = -a) {x : M.space} (hx : x ∈ U) : M.HasValue a x 0 :=
  (isNilpotent_iff M a).1 ⟨2, (pow_two a).trans (ComplexSuperalgebra.Sanity.odd_mul_self _ ha)⟩ x hx

/-- Functions separate points. -/
theorem exists_hasValue_ne (M : CSManifold.{u}) {x y : M.space} (h : x ≠ y) :
    ∃ a : M.functions ⊤, M.HasValue a x 1 ∧ M.HasValue a y 0 :=
  M.exists_hasValue_ne h

/-- Superdomains have the expected space, dimensions and functions. -/
theorem superDomain_spec (p q : ℕ) : ∃ M : CSManifold.{0}, M.evenDim = p ∧ M.oddDim = q ∧
    Nonempty (M.space ≃ₜ EuclideanSpace ℝ (Fin p)) ∧ Nonempty (M.functions ⊤ ≃ₐ[ℂ]
      TensorProduct ℂ (smoothFunctions (⊤ : Opens (EuclideanSpace ℝ (Fin p))))
        (ExteriorAlgebra ℂ (Fin q → ℂ))) := by
  have h : ∀ W : Opens (EuclideanSpace ℝ (Fin p)), W = ⊤ → Nonempty (grassmannFunctions p q W ≃ₐ[ℂ]
      TensorProduct ℂ (smoothFunctions (⊤ : Opens (EuclideanSpace ℝ (Fin p))))
        (ExteriorAlgebra ℂ (Fin q → ℂ))) := by
    rintro _ rfl
    exact ⟨(tensorEquiv q ⊤).symm⟩
  exact ⟨superDomain p q ⊤, rfl, rfl, ⟨Homeomorph.Set.univ _⟩,
    h _ (Opens.ext (eq_univ_of_forall fun y => ⟨⟨y, trivial⟩, trivial, rfl⟩))⟩

/-- A supermanifold of dimension `0|q` is a discrete countable set of points. -/
theorem discrete_of_evenDim_eq_zero (M : CSManifold.{u}) (h : M.evenDim = 0) :
    DiscreteTopology M.space ∧ Countable M.space := by
  have hd : DiscreteTopology M.space := by
    rw [discreteTopology_iff_isOpen_singleton]
    intro x
    obtain ⟨t, hx⟩ := M.locallyTrivial x
    have : IsEmpty (Fin M.evenDim) := by rw [h]; infer_instance
    have : Subsingleton t.image :=
      ⟨fun a b => Subtype.ext (WithLp.ofLp_injective 2 (funext isEmptyElim))⟩
    have hU : Subsingleton t.domain := t.chart.toEquiv.subsingleton
    rw [show ({x} : Set M.space) = t.domain from (Set.singleton_subset_iff.2 hx).antisymm
      fun y hy => congrArg Subtype.val (hU.elim ⟨y, hy⟩ ⟨x, hx⟩)]
    exact t.domain.2
  exact ⟨hd, countable_of_Lindelof_of_discrete⟩

/-- On a supermanifold of dimension `p|0` the functions commute. -/
theorem mul_comm_of_oddDim_eq_zero (M : CSManifold.{u}) (h : M.oddDim = 0) {U : Opens M.space}
    (a b : M.functions U) : a * b = b * a := by
  have : IsEmpty (Fin M.oddDim) := by rw [h]; infer_instance
  refine M.ext_eval fun t x hx hxU => ?_
  rw [map_mul, map_mul]
  refine ExteriorAlgebra.commute_of_involute_eq_self _ ?_
  induction (t.eval hx hxU b) using ExteriorAlgebra.induction with
  | algebraMap r => exact AlgHom.commutes _ r
  | ι v => rw [Subsingleton.elim v 0, map_zero, map_zero]
  | mul a b ha hb => rw [map_mul, ha, hb]
  | add a b ha hb => rw [map_add, ha, hb]

/-- The rational numbers are not the space of a supermanifold. -/
theorem isEmpty_homeomorph_rat (M : CSManifold.{0}) : IsEmpty (M.space ≃ₜ ℚ) := by
  refine ⟨fun e => ?_⟩
  obtain ⟨t, hx⟩ := M.locallyTrivial (e.symm 0)
  have : LocallyCompactSpace t.image := t.image.2.locallyCompactSpace
  obtain ⟨K, hK, hn⟩ := exists_compact_mem_nhds (t.chart ⟨_, hx⟩)
  have h₁ : Continuous fun y => e (t.chart.symm y).1 :=
    e.continuous.comp (continuous_subtype_val.comp t.chart.symm.continuous)
  have h₂ : IsOpenMap fun y => e (t.chart.symm y).1 :=
    e.isOpenMap.comp (t.domain.2.isOpenMap_subtype_val.comp t.chart.symm.isOpenMap)
  have h₃ := mem_interior_iff_mem_nhds.2 (h₂.image_mem_nhds hn)
  rw [Rat.interior_compact_eq_empty (hK.image h₁)] at h₃
  exact h₃

/-- The value of a pullback at a point is the value of the function at the image of the point. -/
theorem hasValue_pullback {M N : CSManifold.{u}} (f : Hom M N) {V : Opens N.space}
    (a : N.functions V) {x : M.space} {c : ℂ} (h : N.HasValue a (f x) c) :
    M.HasValue (f.pullback V a) x c :=
  h.pullback f

/-- The pullbacks of global functions compose in the opposite order. -/
theorem comp_onGlobal {L M N : CSManifold.{u}} (g : Hom M N) (f : Hom L M) (a : N.functions ⊤) :
    (g.comp f).onGlobal a = f.onGlobal (g.onGlobal a) :=
  Hom.onGlobal_comp g f a

/-- A morphism is determined by the pullback of global functions. -/
theorem hom_ext {M N : CSManifold.{u}} {f g : Hom M N} (h : ∀ a, f.onGlobal a = g.onGlobal a) :
    f = g :=
  Hom.ext_onGlobal h

/-- Morphisms are the homomorphisms of global functions that are compatible with a map of points. -/
theorem existsUnique_onGlobal {M N : CSManifold.{u}}
    (F : ComplexSuperalgebra.Hom (N.functions ⊤) (M.functions ⊤)) (φ : M.space → N.space)
    (hF : ∀ a x c, N.HasValue a (φ x) c → M.HasValue (F a) x c) :
    ∃! f : Hom M N, ∀ a, f.onGlobal a = F a := by
  obtain ⟨f, -, hf⟩ := exists_onGlobal_eq F φ hF
  exact ⟨f, hf, fun g hg => hom_ext fun a => (hg a).trans (hf a).symm⟩

/-- The morphisms to an open set `W` of `ℝ^p` with `q` odd coordinates are given by `p` even
functions, whose values are the coordinates of points of `W`, and `q` odd functions. -/
theorem existsUnique_hom {p q : ℕ} {W : Opens (EuclideanSpace ℝ (Fin p))} (T : CSManifold.{0})
    (X : Fin p → T.functions ⊤) (Θ : Fin q → T.functions ⊤)
    (hX : ∀ i, (T.functions ⊤).parity (X i) = X i) (hΘ : ∀ j, (T.functions ⊤).parity (Θ j) = -Θ j)
    (hW : ∀ x, ∃ b ∈ W, ∀ i, T.HasValue (X i) x ((b i : ℝ) : ℂ)) :
    ∃! f : Hom T (superDomain p q W), (∀ i, f.onGlobal (evenCoord i) = X i) ∧
      ∀ j, f.onGlobal (oddCoord j) = Θ j :=
  CSManifold.existsUnique_hom T X Θ hX hΘ hW

theorem parity_oddCoord_mul (j k : Fin 2) :
    ((superDomain 0 2 ⊤).functions ⊤).parity (Complex.I • (oddCoord j * oddCoord k)) =
      Complex.I • (oddCoord j * oddCoord k) := by
  rw [((superDomain 0 2 ⊤).functions ⊤).parity_smul, map_mul, parity_oddCoord, parity_oddCoord,
    neg_mul_neg]

/-- Nilpotent parts may be complex: a morphism from `ℝ^{0|2}` to `ℝ^{1|0}` is given by
`x ↦ i θ₀ θ₁`, and it has the same reduced map as the one given by `x ↦ 0`. -/
theorem exists_hom_nilpotent :
    ∃ f g : Hom (superDomain 0 2 ⊤) (superDomain 1 0 ⊤), f.toContinuousMap = g.toContinuousMap ∧
      f.onGlobal (evenCoord 0) = Complex.I • (oddCoord 0 * oddCoord 1) ∧
        g.onGlobal (evenCoord 0) = 0 ∧ f ≠ g := by
  have h₀ : ∀ x, (superDomain 0 2 ⊤).HasValue (Complex.I • (oddCoord 0 * oddCoord 1)) x 0 :=
    fun x => (hasValue_superDomain_iff (V := ⊤) trivial).2 (by
      change ExteriorAlgebra.algebraMapInv (Complex.I •
        (ExteriorAlgebra.ι ℂ (Pi.single (0 : Fin 2) (1 : ℂ) : Fin 2 → ℂ) *
          ExteriorAlgebra.ι ℂ (Pi.single (1 : Fin 2) (1 : ℂ) : Fin 2 → ℂ))) = 0
      simp [ExteriorAlgebra.algebraMapInv])
  have h₁ : ∀ x, (superDomain 0 2 ⊤).HasValue (0 : (superDomain 0 2 ⊤).functions ⊤) x 0 := fun x =>
    map_zero (algebraMap ℂ ((superDomain 0 2 ⊤).functions ⊤)) ▸
      hasValue_algebraMap _ (U := ⊤) trivial 0
  obtain ⟨f, ⟨hf, -⟩, -⟩ := existsUnique_hom (superDomain 0 2 ⊤) (p := 1) (q := 0) (W := ⊤)
    (fun _ => Complex.I • (oddCoord 0 * oddCoord 1)) Fin.elim0 (fun _ => parity_oddCoord_mul 0 1)
    (fun j => j.elim0) fun x => ⟨0, trivial, fun _ => by simpa using h₀ x⟩
  obtain ⟨g, ⟨hg, -⟩, -⟩ := existsUnique_hom (superDomain 0 2 ⊤) (p := 1) (q := 0) (W := ⊤)
    (fun _ => 0) Fin.elim0 (fun _ => map_zero _)
    (fun j => j.elim0) fun x => ⟨0, trivial, fun _ => by simpa using h₁ x⟩
  refine ⟨f, g, ContinuousMap.ext fun x => Subtype.ext (WithLp.ofLp_injective 2
    (funext fun i => ?_)), hf 0, hg 0, ?_⟩
  · have hfx := hasValue_onGlobal f i x
    have hgx := hasValue_onGlobal g i x
    rw [hf] at hfx
    rw [hg] at hgx
    exact Complex.ofReal_injective ((hfx.unique (U := ⊤) trivial (h₀ x)).trans
      (hgx.unique (U := ⊤) trivial (h₁ x)).symm)
  · rintro rfl
    have h := (hf 0).symm.trans (hg 0)
    have h₂ : Complex.I • (theta 0 * theta 1 : exterior 2) = 0 :=
      congrFun (congrArg Subtype.val h) ⟨0, ⟨0, trivial⟩, trivial, rfl⟩
    exact theta_mul_theta_ne_zero ((smul_eq_zero.1 h₂).resolve_left Complex.I_ne_zero)

/-- The coordinates of a superdomain are real functions: no morphism pulls one back to the constant
`i`. -/
theorem onGlobal_ne_I {T : CSManifold.{0}} (x : T.space) (f : Hom T (superDomain 1 0 ⊤)) :
    f.onGlobal (evenCoord 0) ≠ algebraMap ℂ _ Complex.I := by
  intro h
  have h₁ := hasValue_onGlobal f 0 x
  rw [h] at h₁
  have := h₁.unique (U := ⊤) trivial (hasValue_algebraMap T (U := ⊤) trivial _)
  simpa using congrArg Complex.im this

/-- The absolute value underlies no morphism of `ℝ^{1|0}`, though it is continuous. -/
theorem toContinuousMap_ne_abs (f : Hom (superDomain 1 0 ⊤) (superDomain 1 0 ⊤)) :
    ¬ ∀ x : (⊤ : Opens (EuclideanSpace ℝ (Fin 1))), (f.toContinuousMap x).1 0 = |x.1 0| := by
  intro h
  let a : smoothFunctions (Supermanifold.openImage (⊤ : Opens (⊤ : Opens _))) :=
    applyForm (q := 0) ExteriorAlgebra.algebraMapInv.toLinearMap (f.onGlobal (evenCoord 0))
  have ha : ∀ v : EuclideanSpace ℝ (Fin 1), extendZero a.1 v = (|v 0| : ℝ) := fun v => by
    have h₁ := hasValue_onGlobal f 0 ⟨v, trivial⟩
    rw [h] at h₁
    exact (extendZero_apply a.1 ⟨v, ⟨v, trivial⟩, trivial, rfl⟩).trans
      ((hasValue_superDomain_iff (V := ⊤) trivial).1 h₁)
  have h₁ : DifferentiableAt ℝ (extendZero a.1) 0 :=
    differentiableAt_extendZero a ⟨0, ⟨0, trivial⟩, trivial, rfl⟩
  rw [funext ha] at h₁
  have h₂ : DifferentiableAt ℝ (fun v : EuclideanSpace ℝ (Fin 1) => |v 0|) 0 :=
    Complex.reCLM.differentiableAt.comp 0 h₁
  have h₃ : DifferentiableAt ℝ (fun t : ℝ => t • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 :=
    differentiableAt_id.smul_const _
  have h₄ : (fun v : EuclideanSpace ℝ (Fin 1) => |v 0|) ∘
      (fun t : ℝ => t • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) = abs := by
    funext t; simp
  exact not_differentiableAt_abs_zero (h₄ ▸ DifferentiableAt.comp 0 (by simpa using h₂) h₃)

/-- The translations of the super Euclidean line: there is exactly one morphism from `ℝ^{2|2}` to
`ℝ^{1|1}` given by `t ↦ t₀ + t₁ + θ₀ θ₁` and `θ ↦ θ₀ + θ₁`. -/
theorem existsUnique_translation : ∃! f : Hom (superDomain 2 2 ⊤) (superDomain 1 1 ⊤),
    f.onGlobal (evenCoord 0) = evenCoord 0 + evenCoord 1 + oddCoord 0 * oddCoord 1 ∧
      f.onGlobal (oddCoord 0) = oddCoord 0 + oddCoord 1 := by
  have := existsUnique_hom (superDomain 2 2 ⊤) (p := 1) (q := 1) (W := ⊤)
    (fun _ => evenCoord 0 + evenCoord 1 + oddCoord 0 * oddCoord 1)
    (fun _ => oddCoord 0 + oddCoord 1) (fun _ => by
      rw [map_add, map_add, map_mul, parity_evenCoord, parity_evenCoord, parity_oddCoord,
        parity_oddCoord, neg_mul_neg])
    (fun _ => by rw [map_add, parity_oddCoord, parity_oddCoord, neg_add])
    fun x => ⟨EuclideanSpace.single 0 (x.1 0 + x.1 1), trivial, fun i =>
      (hasValue_superDomain_iff (V := ⊤) trivial).2 (by
        change ExteriorAlgebra.algebraMapInv (algebraMap ℂ _ ((x.1 0 : ℝ) : ℂ) +
          algebraMap ℂ _ ((x.1 1 : ℝ) : ℂ) +
            ExteriorAlgebra.ι ℂ (Pi.single (0 : Fin 2) (1 : ℂ) : Fin 2 → ℂ) *
              ExteriorAlgebra.ι ℂ (Pi.single (1 : Fin 2) (1 : ℂ) : Fin 2 → ℂ)) = _
        simp [ExteriorAlgebra.algebraMapInv, Fin.fin_one_eq_zero i])⟩
  simpa only [Fin.forall_fin_one] using this

/-- An even element of the exterior algebra on one generator is a number. -/
theorem eq_algebraMap_of_even {w : ExteriorAlgebra ℂ (Fin 1 → ℂ)}
    (hw : CliffordAlgebra.involute w = w) :
    w = algebraMap ℂ _ (ExteriorAlgebra.algebraMapInv w) := by
  have h : ∃ r v, w = algebraMap ℂ _ r + ExteriorAlgebra.ι ℂ v := by
    clear hw
    induction w using ExteriorAlgebra.induction with
    | algebraMap r => exact ⟨r, 0, by rw [map_zero, add_zero]⟩
    | ι v => exact ⟨0, v, by rw [map_zero, zero_add]⟩
    | mul a b ha hb =>
      obtain ⟨r, v, rfl⟩ := ha
      obtain ⟨s, w, rfl⟩ := hb
      have hu : ∀ u : Fin 1 → ℂ, u = u 0 • Pi.single 0 1 := fun u => by
        funext i
        simp [Fin.fin_one_eq_zero i]
      have hvw : ExteriorAlgebra.ι ℂ v * ExteriorAlgebra.ι ℂ w = 0 := by
        rw [hu v, hu w, map_smul, map_smul, smul_mul_smul_comm, ExteriorAlgebra.ι_sq_zero,
          smul_zero]
      refine ⟨r * s, r • w + s • v, ?_⟩
      rw [add_mul, mul_add, mul_add, hvw, ← Algebra.commutes s (ExteriorAlgebra.ι ℂ v),
        ← Algebra.smul_def, ← Algebra.smul_def, ← Algebra.smul_def, map_add, map_smul, map_smul,
        Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_smul]
      abel
    | add a b ha hb =>
      obtain ⟨r, v, rfl⟩ := ha
      obtain ⟨s, w, rfl⟩ := hb
      exact ⟨r + s, v + w, by rw [map_add, map_add]; abel⟩
  obtain ⟨r, v, rfl⟩ := h
  have := IsAddTorsionFree.of_isTorsionFree ℂ (ExteriorAlgebra ℂ (Fin 1 → ℂ))
  rw [map_add, AlgHom.commutes, show CliffordAlgebra.involute (ExteriorAlgebra.ι ℂ v) = _ from
    CliffordAlgebra.involute_ι v, add_right_inj, neg_eq_self] at hw
  rw [show CliffordAlgebra.ι _ v = ExteriorAlgebra.ι ℂ v from rfl] at hw
  rw [hw, add_zero, AlgHom.commutes]
  rfl

/-- The flip keeps even functions and changes the sign of odd ones. -/
theorem flip_onGlobal (M : CSManifold.{u}) (a : M.functions ⊤) :
    (flip M).onGlobal a = (M.functions ⊤).parity a :=
  M.restrict_refl ⊤ _

/-- The flip is its own inverse. -/
theorem flip_comp_flip (M : CSManifold.{u}) : (flip M).comp (flip M) = Hom.id M :=
  hom_ext fun a => by
    rw [comp_onGlobal, flip_onGlobal, flip_onGlobal, (M.functions ⊤).parity_parity]
    exact (M.restrict_refl ⊤ a).symm

/-- The flip is natural. -/
theorem comp_flip {M N : CSManifold.{u}} (f : Hom M N) : f.comp (flip M) = (flip N).comp f :=
  hom_ext fun a => by
    rw [comp_onGlobal, comp_onGlobal, flip_onGlobal, flip_onGlobal]
    exact (f.onGlobal.map_parity a).symm

/-- The flip of a superdomain with odd coordinates is not the identity. -/
theorem flip_ne_id {p q : ℕ} (j : Fin q) : flip (superDomain p q ⊤) ≠ Hom.id _ := by
  intro h
  have h₁ := flip_onGlobal _ (oddCoord (p := p) (W := ⊤) j)
  rw [h, parity_oddCoord, show (Hom.id (superDomain p q ⊤)).onGlobal (oddCoord j) = oddCoord j from
    (superDomain p q ⊤).restrict_refl ⊤ _] at h₁
  have h₂ := congrFun (congrArg Subtype.val h₁) ⟨0, ⟨0, trivial⟩, trivial, rfl⟩
  have := IsAddTorsionFree.of_isTorsionFree ℂ (ExteriorAlgebra ℂ (Fin q → ℂ))
  simpa using (ExteriorAlgebra.ι_eq_zero_iff _).1 (self_eq_neg.1 h₂)

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X]
  [SecondCountableTopology X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [J.Boundaryless]
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace G Y] [IsManifold J ∞ Y] [T2Space Y]
  [SecondCountableTopology Y] {S T : CSManifold.{u}}

/-- The underlying map of the composite with a morphism of supermanifolds is the composite of the
underlying maps. -/
theorem hasValue_comp (f : SmoothMap S I X) (h : Hom T S) {x : T.space} {y : X}
    (hy : ∀ g, S.HasValue (f.pullback g) (h x) ((g y : ℝ) : ℂ)) (g) :
    T.HasValue ((f.comp h).pullback g) x ((g y : ℝ) : ℂ) :=
  (hasValue_restrict_iff (U' := ⊤) _ trivial).2 ((hy g).pullback h)

/-- The underlying map of the composite with a smooth map of manifolds is the composite of the
underlying maps. -/
theorem hasValue_push (f : SmoothMap S I X) (h : C^∞⟮I, X; J, Y⟯) {x : S.space} {y : X}
    (hy : ∀ g, S.HasValue (f.pullback g) x ((g y : ℝ) : ℂ)) (g) :
    S.HasValue ((f.push h).pullback g) x ((g (h y) : ℝ) : ℂ) :=
  hy (g.comp h)

/-- A smooth map from a supermanifold to a manifold has exactly one underlying map of points. -/
theorem existsUnique_point (f : SmoothMap S I X) (x : S.space) :
    ∃! y : X, ∀ g, S.HasValue (f.pullback g) x ((g y : ℝ) : ℂ) :=
  f.existsUnique_point x

/-- The smooth maps from the superpoint `ℝ^{0|1}` to a manifold are its points. -/
theorem exists_eq_const (f : SmoothMap (superDomain 0 1 ⊤) I X) :
    ∃ y : X, ∀ g, f.pullback g = algebraMap ℂ _ ((g y : ℝ) : ℂ) := by
  obtain ⟨y, hy, -⟩ := f.existsUnique_point ⟨0, trivial⟩
  refine ⟨y, fun g => Subtype.ext (funext fun z => ?_)⟩
  obtain rfl : z = ⟨0, ⟨0, trivial⟩, trivial, rfl⟩ :=
    Subtype.ext (WithLp.ofLp_injective 2 (funext isEmptyElim))
  refine (eq_algebraMap_of_even (congrFun (congrArg Subtype.val (f.parity_pullback g)) _)).trans ?_
  exact congrArg _ ((hasValue_superDomain_iff (V := ⊤) trivial).1 (hy g))

end

/-- The smooth maps from a supermanifold to a manifold are the morphisms to the manifold with its
smooth complex functions. -/
theorem exists_smoothMap_equiv_ofManifold {p : ℕ} {X : Type u} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin p)) X] [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) ∞ X]
    [T2Space X] [SecondCountableTopology X] (S : CSManifold.{u}) :
    ∃ e : SmoothMap S 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) X ≃ Hom S (ofManifold p X),
      ∀ f a, (e f).onGlobal (ofRealHom p X a) = f.pullback a := by
  let e := Equiv.ofBijective _ (Hom.bijective_toSmoothMap (p := p) (X := X) (S := S))
  exact ⟨e.symm, fun f a => congrArg (fun f => f.pullback a) (e.apply_symm_apply f)⟩

/-- The smooth maps from a supermanifold to an open set of `ℝ^p` are the morphisms to the open set
as a superdomain, given by the coordinates. -/
theorem exists_smoothMap_equiv {p : ℕ} (S : CSManifold.{0}) (W : Opens (EuclideanSpace ℝ (Fin p))) :
    ∃ e : SmoothMap S 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) W ≃ Hom S (superDomain p 0 W),
      ∀ f i, (e f).onGlobal (evenCoord i) = f.pullback (realCoord i) :=
  CSManifold.exists_smoothMap_equiv S W

/-- Functions pulled back from a manifold commute with all functions. -/
theorem pullback_mul_comm (S : CSManifold.{0}) (f : SmoothMap S 𝓘(ℝ) ℝ) (g) (b : S.functions ⊤) :
    f.pullback g * b = b * f.pullback g :=
  (S.functions ⊤).even_comm _ b (f.parity_pullback g)

end FurtherTheory.CSManifold.Sanity

namespace Supplements.CSManifoldSanity

open FurtherTheory FurtherTheory.CSManifold FurtherTheory.CSManifold.Sanity

/-- The identity is a chart of `ℝ^{p|q}`: the smooth maps to the exterior algebra of `ℂ^q` on the
open sets of `ℝ^p` have a trivialisation on the whole of `ℝ^p`. -/
theorem exists_superTrivialization (p q : ℕ) :
    ∃ (A : Opens (EuclideanSpace ℝ (Fin p)) → ComplexSuperalgebra.{0})
      (r : ∀ {U V : Opens (EuclideanSpace ℝ (Fin p))}, U ≤ V → ComplexSuperalgebra.Hom (A V) (A U))
      (e : ∀ U, A U ≃ₐ[ℂ] grassmannFunctions p q U),
      (∀ {U V} (h : U ≤ V) a x, (e U (r h a)).1 x = (e V a).1 ⟨x, h x.2⟩) ∧
        ∃ t : SuperTrivialization A r p q, t.domain = ⊤ ∧ ∀ x, (t.chart x).1 = x.1 := by
  have h (V : Opens (EuclideanSpace ℝ (Fin p))) :
      Supermanifold.chartPreimage (Homeomorph.refl (⊤ : Opens (EuclideanSpace ℝ (Fin p)))) V = V :=
    Opens.ext (by ext x; exact ⟨fun ⟨_, hx, h⟩ => h ▸ hx, fun hx => ⟨⟨x, trivial⟩, hx, rfl⟩⟩)
  exact ⟨domainAlgebra p q, domainRestrict, fun _ => AlgEquiv.refl, fun _ _ _ => rfl,
    { domain := ⊤
      image := ⊤
      chart := Homeomorph.refl _
      triv := fun V _ => AlgEquiv.ofAlgHom (domainRestrict (h V).ge).toAlgHom
        (domainRestrict (h V).le).toAlgHom rfl rfl
      triv_parity := fun _ _ _ _ => rfl
      triv_restrict := fun _ _ _ _ _ _ => rfl }, rfl, fun _ => rfl⟩

/-- Some supermanifold has a flip other than the identity. -/
theorem exists_flip_ne_id : ∃ M : CSManifold.{0}, flip M ≠ Hom.id M :=
  ⟨superDomain 0 1 ⊤, flip_ne_id 0⟩

/-- Pairs `(t, θ)` with `θ² = 0` are a group under `(t, θ) (t', θ') = (t + t' + θ θ', θ + θ')`. -/
theorem exists_group_of_pairs {H R : Type*} [Ring R] {t θ : H → R}
    (ext : ∀ {f g}, t f = t g → θ f = θ g → f = g) (hθ : ∀ f, θ f * θ f = 0)
    (mul : ∀ f g, ∃ h, t h = t f + t g + θ f * θ g ∧ θ h = θ f + θ g)
    (one : ∃ h, t h = 0 ∧ θ h = 0) (inv : ∀ f, ∃ h, t h = -t f ∧ θ h = -θ f) :
    ∃ G : Group H, ∀ f g, t (G.mul f g) = t f + t g + θ f * θ g ∧ θ (G.mul f g) = θ f + θ g := by
  choose m hm hm' using mul
  choose i hi hi' using inv
  obtain ⟨u, hu, hu'⟩ := one
  have h₁ (a b c : H) : m (m a b) c = m a (m b c) :=
    ext (by simp only [hm, hm', add_mul, mul_add]; abel) (by simp only [hm', add_assoc])
  have h₂ (a : H) : m u a = a := ext (by simp [hm, hu, hu']) (by simp [hm', hu'])
  have h₃ (a : H) : m (i a) a = u := ext (by simp [hm, hi, hi', hu, hθ]) (by simp [hm', hi', hu'])
  exact ⟨@Group.ofLeftAxioms _ ⟨m⟩ ⟨i⟩ ⟨u⟩ h₁ h₂ h₃, fun f g => ⟨hm f g, hm' f g⟩⟩

/-- The super Euclidean line `ℝ^{1|1}`. -/
abbrev superLine : CSManifold.{0} := superDomain 1 1 ⊤

/-- The super Euclidean line is a group: the morphisms `(t, θ)` from a supermanifold `T` to it are a
group under `(t, θ) (t', θ') = (t + t' + θ θ', θ + θ')`, and morphisms `S → T` give group
homomorphisms. -/
theorem exists_group : ∃ G : ∀ T : CSManifold.{0}, Group (Hom T superLine),
    (∀ T f g, ((G T).mul f g).onGlobal (evenCoord 0) =
          f.onGlobal (evenCoord 0) + g.onGlobal (evenCoord 0) +
            f.onGlobal (oddCoord 0) * g.onGlobal (oddCoord 0) ∧
        ((G T).mul f g).onGlobal (oddCoord 0) =
          f.onGlobal (oddCoord 0) + g.onGlobal (oddCoord 0)) ∧
      ∀ S T (h : Hom S T) f g, ((G T).mul f g).comp h = (G S).mul (f.comp h) (g.comp h) := by
  have hG (T : CSManifold.{0}) : ∃ G : Group (Hom T superLine), ∀ f g,
      (G.mul f g).onGlobal (evenCoord 0) = f.onGlobal (evenCoord 0) + g.onGlobal (evenCoord 0) +
          f.onGlobal (oddCoord 0) * g.onGlobal (oddCoord 0) ∧
        (G.mul f g).onGlobal (oddCoord 0) =
          f.onGlobal (oddCoord 0) + g.onGlobal (oddCoord 0) := by
    have ex (X Θ : T.functions ⊤) (hX : (T.functions ⊤).parity X = X)
        (hΘ : (T.functions ⊤).parity Θ = -Θ) (r : T.space → ℝ) (h : ∀ x, T.HasValue X x (r x)) :
        ∃ f : Hom T superLine,
          f.onGlobal (evenCoord 0) = X ∧ f.onGlobal (oddCoord 0) = Θ := by
      obtain ⟨f, ⟨h₁, h₂⟩, -⟩ := Sanity.existsUnique_hom T (p := 1) (q := 1) (W := ⊤) (fun _ => X)
        (fun _ => Θ) (fun _ => hX) (fun _ => hΘ) fun x =>
          ⟨EuclideanSpace.single 0 (r x), trivial, fun i => by
            simpa [Fin.fin_one_eq_zero i] using h x⟩
      exact ⟨f, h₁ 0, h₂ 0⟩
    have even (f : Hom T superLine) : (T.functions ⊤).parity (f.onGlobal (evenCoord 0)) =
        f.onGlobal (evenCoord 0) := by rw [← f.onGlobal.map_parity, parity_evenCoord]
    have odd (f : Hom T superLine) : (T.functions ⊤).parity (f.onGlobal (oddCoord 0)) =
        -f.onGlobal (oddCoord 0) := by rw [← f.onGlobal.map_parity, parity_oddCoord, map_neg]
    refine exists_group_of_pairs (t := fun f : Hom T superLine => f.onGlobal (evenCoord 0))
      (θ := fun f => f.onGlobal (oddCoord 0))
      (fun h h' => CSManifold.hom_ext (Fin.forall_fin_one.2 h) (Fin.forall_fin_one.2 h'))
      (fun f => ComplexSuperalgebra.Sanity.odd_mul_self _ (odd f)) (fun f g => ?_) ?_ fun f => ?_
    · refine ex _ _ (by rw [map_add, map_add, map_mul, even, even, odd, odd, neg_mul_neg])
        (by rw [map_add, odd, odd, neg_add]) (fun x => (f x).1 0 + (g x).1 0) fun x => ?_
      simpa using hasValue_add T (U := ⊤) trivial
        (hasValue_add T (U := ⊤) trivial (hasValue_onGlobal f 0 x) (hasValue_onGlobal g 0 x))
        (hasValue_mul T (U := ⊤) trivial (hasValue_zero_of_odd T (odd f) trivial)
          (hasValue_zero_of_odd T (odd g) trivial))
    · exact ex 0 0 (map_zero _) (by rw [map_zero, neg_zero]) 0 fun x => by
        simpa using hasValue_algebraMap T (U := ⊤) (x := x) trivial 0
    · refine ex _ _ (by rw [map_neg, even]) (by rw [map_neg, odd]) (fun x => -(f x).1 0) fun x => ?_
      simpa using hasValue_mul T (U := ⊤) trivial (hasValue_algebraMap T (U := ⊤) trivial (-1))
        (hasValue_onGlobal f 0 x)
  choose G hG using hG
  refine ⟨G, hG, fun S T h f g => CSManifold.hom_ext (Fin.forall_fin_one.2 ?_)
    (Fin.forall_fin_one.2 ?_)⟩
  · exact (comp_onGlobal _ h _).trans ((congrArg h.onGlobal.toAlgHom (hG T f g).1).trans (by
      simp only [map_add, map_mul, (hG S _ _).1, comp_onGlobal]))
  · exact (comp_onGlobal _ h _).trans ((congrArg h.onGlobal.toAlgHom (hG T f g).2).trans (by
      simp only [map_add, (hG S _ _).2, comp_onGlobal]))

end Supplements.CSManifoldSanity

end Tests

end
