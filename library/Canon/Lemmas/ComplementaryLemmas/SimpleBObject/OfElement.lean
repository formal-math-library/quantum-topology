/-
Simple B-objects in the category of spaces with a semisimple automorphism.
-/
import Canon.Lemmas.ComplementaryLemmas.CentralSimple
import Canon.Lemmas.ComplementaryLemmas.SimpleBObject.Basic
import Mathlib.Algebra.Central.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# The simple `B`-object of an element

Let `L` be a field, `B` a finite-dimensional `L`-algebra and `K` a field over `L`. A `B`-object in
the category of finite-dimensional spaces with a semisimple automorphism is a `B`-module with a
semisimple `B`-linear automorphism.

* `ComplementaryLemmas.SimpleBObject.isIsotypicObjectOfType_iff`: a simple `B`-object is isotypic of the
  type of `a ∈ Kˣ` exactly if the minimal polynomial of `a` kills its automorphism.
* `ComplementaryLemmas.SimpleBObject.exists_simple_isotypic`: every `a` belongs to a simple `B`-object.
* `ComplementaryLemmas.SimpleBObject.nonempty_iso_iff`: for central simple `B`, the objects that belong to
  `a` and `b` are isomorphic exactly if `a` and `b` have the same minimal polynomial. So the object
  of an element is unique up to isomorphism, and is determined by the conjugacy class of the
  element.
* `ComplementaryLemmas.SimpleBObject.exists_isotypic_of_simple`: over an algebraically closed `K` every
  simple `B`-object belongs to an element.
* `ComplementaryLemmas.SimpleBObject.exists_isEmpty_iso`: for `B` a field over `L` that contains two
  conjugate elements, uniqueness fails, so it cannot be asked without centrality.
-/

open CategoryTheory Polynomial TensorProduct

universe u

namespace ComplementaryLemmas.SimpleBObject

open SemisimpleAutPair

variable {L : Type u} [Field L] {B : Type u} [Ring B] [Algebra L B]

/-- Irreducible polynomials that kill one endomorphism of a nonzero space are associated. -/
theorem associated_of_aeval_eq_zero {V : Type*} [AddCommGroup V] [Module L V] [Nontrivial V]
    {γ : Module.End L V} {q r : L[X]} (hq : Irreducible q) (hr : Irreducible r)
    (hq0 : aeval γ q = 0) (hr0 : aeval γ r = 0) : Associated q r := by
  by_contra hna
  obtain ⟨u, v, huv⟩ := hq.coprime_iff_not_dvd.2 fun h => hna (hq.associated_of_dvd hr h)
  have h1 := congrArg (aeval γ) huv
  rw [map_add, map_mul, map_mul, hq0, hr0, mul_zero, mul_zero, add_zero, map_one] at h1
  exact zero_ne_one h1

/-- Polynomials in the automorphism commute with the action of `B`. -/
theorem aeval_act (X : SemisimpleAutPair.BObject L B) (q : L[X]) (b : B) (x : X.obj.V.obj.V) :
    aeval (aut X.obj.V) q (act X b x) = act X b (aeval (aut X.obj.V) q x) := by
  have h : Commute (aut X.obj.V) (act X b) := LinearMap.ext fun x => (act_aut X b x).symm
  have h' : Commute (aeval (aut X.obj.V) q) (act X b) := by
    rw [aeval_eq_sum_range]
    exact .sum_left _ _ _ fun i _ => (h.pow_left i).smul_left _
  exact LinearMap.congr_fun h' x

/-- The automorphism of a simple `B`-object is killed by an irreducible polynomial. -/
theorem exists_irreducible_of_simple (X : SemisimpleAutPair.BObject L B) [hX : Simple X] :
    ∃ q : L[X], Irreducible q ∧ aeval (aut X.obj.V) q = 0 := by
  obtain ⟨hnt, h⟩ := (simple_iff X).1 hX
  have : Module.Finite L X.obj.V.obj.V := X.obj.V.property.1
  have hint : IsIntegral L (aut X.obj.V) := Algebra.IsIntegral.isIntegral _
  obtain ⟨q, hq, r, hr⟩ := WfDvdMonoid.exists_irreducible_factor
    (minpoly.not_isUnit L (aut X.obj.V)) (minpoly.ne_zero hint)
  refine ⟨q, hq, ?_⟩
  have hk := h (LinearMap.ker (aeval (aut X.obj.V) q))
    (fun x hx => by
      have := congrArg (fun g => aeval (aut X.obj.V) g x) (mul_comm q Polynomial.X)
      rw [LinearMap.mem_ker] at hx ⊢
      simpa [hx] using this)
    (fun b x hx => by rw [LinearMap.mem_ker] at hx ⊢; rw [aeval_act, hx, map_zero])
  refine hk.elim (fun hk => ?_) LinearMap.ker_eq_top.1
  have h0 : aeval (aut X.obj.V) r = 0 := LinearMap.ext fun x => by
    have h1 : aeval (aut X.obj.V) q (aeval (aut X.obj.V) r x) = 0 := by
      rw [← Module.End.mul_apply, ← map_mul, ← hr, minpoly.aeval, LinearMap.zero_apply]
    exact LinearMap.ker_eq_bot'.1 hk _ h1
  exfalso
  have hr0 : r ≠ 0 := by
    rintro rfl
    exact minpoly.ne_zero hint (by rw [hr, mul_zero])
  have hle := minpoly.degree_le_of_ne_zero L (aut X.obj.V) hr0 h0
  rw [hr, degree_mul, degree_eq_natDegree hq.ne_zero, degree_eq_natDegree hr0] at hle
  norm_cast at hle
  have := hq.natDegree_pos
  omega

variable {K : Type u} [Field K] [Algebra L K]

/-- The automorphism of the pair of an element is the multiplication by it. -/
theorem aut_ofElement (a : Kˣ) (ha : IsIntegral L (a : K)) :
    aut (ofElement a ha) =
      (Algebra.lmul L (IntermediateField.adjoin L {(a : K)})
        (IntermediateField.AdjoinSimple.gen L (a : K)) :
          Module.End L (IntermediateField.adjoin L {(a : K)})) := by
  have := IntermediateField.adjoin.finiteDimensional ha
  unfold ofElement
  exact aut_of _ _ _

/-- The minimal polynomial of an element kills the automorphism of its pair. -/
theorem aeval_aut_ofElement (a : Kˣ) (ha : IsIntegral L (a : K)) :
    aeval (aut (ofElement a ha)) (minpoly L (a : K)) = 0 := by
  rw [aut_ofElement]
  have : aeval (Algebra.lmul L (IntermediateField.adjoin L {(a : K)})
      (IntermediateField.AdjoinSimple.gen L (a : K))) (minpoly L (a : K)) = 0 := by
    rw [aeval_algHom_apply, IntermediateField.aeval_gen_minpoly, map_zero]
  exact this

/-- The pair of an element has no proper nonzero stable subspace. -/
theorem eq_bot_or_eq_top_ofElement (a : Kˣ) (ha : IsIntegral L (a : K))
    (N : Submodule L (ofElement a ha).obj.V)
    (hN : ∀ x ∈ N, aut (ofElement a ha) x ∈ N) : N = ⊥ ∨ N = ⊤ := by
  rw [aut_ofElement] at hN
  let g := IntermediateField.AdjoinSimple.gen L (a : K)
  have key (N : Submodule L (IntermediateField.adjoin L {(a : K)}))
      (hg : ∀ x ∈ N, g * x ∈ N) : N = ⊥ ∨ N = ⊤ := by
    have hpow (n : ℕ) (x) (hx : x ∈ N) : g ^ n * x ∈ N := by
      induction n with
      | zero => rwa [pow_zero, one_mul]
      | succ n ih => rw [pow_succ', mul_assoc]; exact hg _ ih
    have hmul (y x) (hx : x ∈ N) : y * x ∈ N := by
      obtain ⟨f, rfl⟩ := (IntermediateField.adjoin.powerBasis ha).exists_eq_aeval' y
      rw [IntermediateField.adjoin.powerBasis_gen, aeval_eq_sum_range, Finset.sum_mul]
      exact sum_mem fun i _ => by
        rw [Algebra.smul_mul_assoc]
        exact N.smul_mem _ (hpow i x hx)
    rw [or_iff_not_imp_left, ← ne_eq, Submodule.ne_bot_iff]
    rintro ⟨x, hx, hx0⟩
    exact eq_top_iff.2 fun y _ => by simpa [hx0] using hmul (y * x⁻¹) x hx
  exact key N hN

/-- **A simple pair killed by the minimal polynomial of an element is the pair of the element.** -/
theorem nonempty_iso_ofElement (S : SemisimpleAutPair L) [Simple S] (a : Kˣ)
    (ha : IsIntegral L (a : K)) (h : aeval (aut S) (minpoly L (a : K)) = 0) :
    Nonempty (S ≅ ofElement a ha) := by
  obtain ⟨hnt, hS⟩ := (pair_simple_iff S).1 ‹_›
  have : Nontrivial (ofElement a ha).obj.V :=
    inferInstanceAs (Nontrivial (IntermediateField.adjoin L {(a : K)}))
  obtain ⟨e, he, -⟩ := CentralSimple.exists_linearEquiv (minpoly.irreducible ha)
    (Algebra.ofId L (Module.End L S.obj.V)) (Algebra.ofId L (Module.End L (ofElement a ha).obj.V))
    h (aeval_aut_ofElement a ha) (fun b => (Algebra.commutes b _).symm)
    (fun b => (Algebra.commutes b _).symm) (fun N hN _ => hS N hN)
    fun N hN _ => eq_bot_or_eq_top_ofElement a ha N hN
  exact ⟨isoOf e he⟩

/-- A nonzero pair has a simple pair inside. -/
theorem exists_simple_hom_ne_zero (X : SemisimpleAutPair L) [Nontrivial X.obj.V] :
    ∃ (S : SemisimpleAutPair L) (_ : Simple S) (f : S ⟶ X), f ≠ 0 := by
  have : Module.Finite L X.obj.V := X.property.1
  obtain ⟨N, ⟨hN, hN0⟩, hmin⟩ := wellFounded_lt.has_min
    {N : Submodule L X.obj.V | (∀ x ∈ N, aut X x ∈ N) ∧ N ≠ ⊥} ⟨⊤, fun _ _ => trivial, top_ne_bot⟩
  obtain ⟨S, e, he⟩ := exists_sub X N hN
  have hnt : Nontrivial N := (Submodule.nontrivial_iff_ne_bot).2 hN0
  refine ⟨S, (pair_simple_iff S).2 ⟨e.toEquiv.nontrivial, fun T hT => ?_⟩,
    homOf (N.subtype ∘ₗ e.toLinearMap) fun y => (he y).symm, fun h0 => ?_⟩
  · have hle : T.map (N.subtype ∘ₗ e.toLinearMap) ≤ N := by
      rintro _ ⟨x, -, rfl⟩
      exact (e x).2
    have hinj : Function.Injective (N.subtype ∘ₗ e.toLinearMap) :=
      Subtype.val_injective.comp e.injective
    refine or_iff_not_imp_left.2 fun hT0 => ?_
    have hmem : T.map (N.subtype ∘ₗ e.toLinearMap) ∈
        {N : Submodule L X.obj.V | (∀ x ∈ N, aut X x ∈ N) ∧ N ≠ ⊥} := by
      refine ⟨?_, fun h => hT0 (eq_bot_iff.2 fun x hx => hinj ?_)⟩
      rotate_left
      · rw [map_zero, ← Submodule.mem_bot L, ← h]
        exact Submodule.mem_map_of_mem hx
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨aut S x, hT x hx, (he x).symm⟩
    have heq := hle.eq_of_not_lt (hmin _ hmem)
    refine eq_top_iff.2 fun x _ => ?_
    obtain ⟨y, hy, hyx⟩ : (e x : X.obj.V) ∈ T.map (N.subtype ∘ₗ e.toLinearMap) := by
      rw [heq]
      exact (e x).2
    exact hinj hyx ▸ hy
  · obtain ⟨x, hx⟩ := exists_ne (0 : N)
    have h1 : (e (e.symm x) : X.obj.V) = 0 :=
      congrArg (fun g : S ⟶ X => g.hom.hom.hom (e.symm x)) h0
    rw [e.apply_symm_apply] at h1
    exact hx (Subtype.ext h1)

/-- **A simple `B`-object is isotypic of the type of an element exactly if the minimal polynomial of
the element kills its automorphism.** -/
theorem isIsotypicObjectOfType_iff (X : SemisimpleAutPair.BObject L B) [hX : Simple X] (a : Kˣ)
    (ha : IsIntegral L (a : K)) :
    IsIsotypicObjectOfType ((BObject.forget L B _).obj X) (ofElement a ha) ↔
      aeval (aut X.obj.V) (minpoly L (a : K)) = 0 := by
  obtain ⟨q, hq, hq0⟩ := exists_irreducible_of_simple X
  have key (S : SemisimpleAutPair L) [hS : Simple S] (f : S ⟶ X.obj.V) (hf : f ≠ 0) (g : L[X])
      (hg : aeval (aut X.obj.V) g = 0) : aeval (aut S) g = 0 := by
    have hker := (((pair_simple_iff S).1 hS).2 (LinearMap.ker f.hom.hom.hom) fun x hx => by
      rw [LinearMap.mem_ker] at hx ⊢
      rw [hom_aut, hx, map_zero]).resolve_right fun h => hf (pair_hom_ext fun x => by
        rw [LinearMap.ker_eq_top.1 h]
        rfl)
    refine LinearMap.ext fun x => LinearMap.ker_eq_bot'.1 hker _ ?_
    rw [hom_aeval, hg, LinearMap.zero_apply]
  refine ⟨fun h => ?_, fun h S _ f hf => nonempty_iso_ofElement S a ha (key S f hf _ h)⟩
  have := ((simple_iff X).1 hX).1
  obtain ⟨S, hS, f, hf⟩ := exists_simple_hom_ne_zero X.obj.V
  obtain ⟨e⟩ := h S f hf
  have hm : aeval (aut S) (minpoly L (a : K)) = 0 := LinearMap.ext fun x => by
    have h1 := hom_aeval e.hom (minpoly L (a : K)) x
    rw [aeval_aut_ofElement, LinearMap.zero_apply] at h1
    have h2 := congrArg (fun g => g.hom.hom.hom (aeval (aut S) (minpoly L (a : K)) x)) e.hom_inv_id
    refine h2.symm.trans ?_
    exact (congrArg e.inv.hom.hom.hom h1).trans (map_zero _)
  have hqS := key S f hf q hq0
  have hnt := ((pair_simple_iff S).1 hS).1
  obtain ⟨u, hu⟩ := associated_of_aeval_eq_zero hq (minpoly.irreducible ha) hqS hm
  rw [← hu, map_mul, hq0, zero_mul]

/-- A nonzero `B`-object has a simple `B`-object inside. -/
theorem exists_simple_subobject (X : SemisimpleAutPair.BObject L B) [Nontrivial X.obj.V.obj.V] :
    ∃ (Y : SemisimpleAutPair.BObject L B) (_ : Simple Y) (i : Y ⟶ X),
      Function.Injective (lin i) := by
  have : Module.Finite L X.obj.V.obj.V := X.obj.V.property.1
  obtain ⟨N, ⟨hN, hB, hN0⟩, hmin⟩ := wellFounded_lt.has_min
    {N : Submodule L X.obj.V.obj.V | (∀ x ∈ N, aut X.obj.V x ∈ N) ∧
      (∀ b, ∀ x ∈ N, act X b x ∈ N) ∧ N ≠ ⊥}
    ⟨⊤, fun _ _ => trivial, fun _ _ _ => trivial, top_ne_bot⟩
  obtain ⟨Y, i, hi, hr⟩ := exists_subobject X N hN hB
  refine ⟨Y, (simple_iff Y).2 ⟨?_, fun T hT hTB => or_iff_not_imp_left.2 fun hT0 => ?_⟩, i, hi⟩
  · by_contra hnt
    rw [not_nontrivial_iff_subsingleton] at hnt
    refine hN0 (hr ▸ LinearMap.range_eq_bot.2 (LinearMap.ext fun x => ?_))
    rw [Subsingleton.elim x 0, map_zero, map_zero]
  · have hle : T.map (lin i) ≤ N := hr ▸ LinearMap.map_le_range
    have hmem : T.map (lin i) ∈ {N : Submodule L X.obj.V.obj.V | (∀ x ∈ N, aut X.obj.V x ∈ N) ∧
        (∀ b, ∀ x ∈ N, act X b x ∈ N) ∧ N ≠ ⊥} := by
      refine ⟨?_, ?_, fun h => hT0 (eq_bot_iff.2 fun x hx => hi ?_)⟩
      · rintro _ ⟨x, hx, rfl⟩
        exact ⟨_, hT x hx, lin_aut i x⟩
      · rintro b _ ⟨x, hx, rfl⟩
        exact ⟨_, hTB b x hx, lin_act i b x⟩
      · rw [map_zero, ← Submodule.mem_bot L, ← h]
        exact Submodule.mem_map_of_mem hx
    have heq := hle.eq_of_not_lt (hmin _ hmem)
    refine eq_top_iff.2 fun x _ => ?_
    obtain ⟨y, hy, hyx⟩ : lin i x ∈ T.map (lin i) := by
      rw [heq, ← hr]
      exact LinearMap.mem_range_self _ x
    exact hi hyx ▸ hy

/-- **Existence.** For every element `a` and every nonzero finite-dimensional algebra `B` there is a
simple `B`-object that is isotypic of the type of `a`. -/
theorem exists_simple_isotypic [Nontrivial B] [FiniteDimensional L B] (a : Kˣ)
    (ha : IsIntegral L (a : K)) : ∃ X : SemisimpleAutPair.BObject L B, Simple X ∧
      IsIsotypicObjectOfType ((BObject.forget L B _).obj X) (ofElement a ha) := by
  have : Fact (Irreducible (minpoly L (a : K))) := ⟨minpoly.irreducible ha⟩
  have : FiniteDimensional L (AdjoinRoot (minpoly L (a : K))) :=
    (AdjoinRoot.powerBasis (minpoly.ne_zero ha)).finite
  let A := AdjoinRoot (minpoly L (a : K)) ⊗[L] B
  have : Nontrivial A := (Algebra.TensorProduct.includeRight_injective
    (A := AdjoinRoot (minpoly L (a : K))) (B := B) (R := L) (algebraMap L _).injective).nontrivial
  -- multiplication by the root on the base change of `B`
  have hroot : AdjoinRoot.root (minpoly L (a : K)) ≠ 0 := fun h => by
    obtain ⟨r, hr⟩ := AdjoinRoot.mk_eq_zero.1 (AdjoinRoot.mk_X.trans h)
    have := congrArg (aeval (a : K)) hr
    rw [aeval_X, map_mul, minpoly.aeval, zero_mul] at this
    exact a.ne_zero this
  let γ : (Module.End L A)ˣ := Units.map
    ((Algebra.lmul L A).comp Algebra.TensorProduct.includeLeft).toMonoidHom (Units.mk0 _ hroot)
  have hγ : aeval (γ : Module.End L A) (minpoly L (a : K)) = 0 := by
    change aeval (((Algebra.lmul L A).comp Algebra.TensorProduct.includeLeft)
      (AdjoinRoot.root (minpoly L (a : K)))) (minpoly L (a : K)) = 0
    rw [aeval_algHom_apply, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, map_zero]
  have hs : (γ : Module.End L A).IsSemisimple :=
    Module.End.isSemisimple_of_squarefree_aeval_eq_zero (minpoly.irreducible ha).squarefree hγ
  let β : B →ₐ[L] Module.End L A := (Algebra.lmul L A).comp Algebra.TensorProduct.includeRight
  have hβ (b : B) (x : A) : β b ((γ : Module.End L A) x) = (γ : Module.End L A) (β b x) := by
    change ((1 ⊗ₜ b : A) * ((AdjoinRoot.root _ ⊗ₜ 1 : A) * x) : A) =
      (AdjoinRoot.root _ ⊗ₜ 1 : A) * ((1 ⊗ₜ b : A) * x)
    rw [← mul_assoc, ← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, one_mul, mul_one]
  let X := ofAct (of A γ hs) β fun b x => by rw [aut_of]; exact hβ b x
  have : Nontrivial X.obj.V.obj.V := ‹Nontrivial A›
  obtain ⟨Y, hY, i, hi⟩ := exists_simple_subobject X
  refine ⟨Y, hY, (isIsotypicObjectOfType_iff Y a ha).2 (LinearMap.ext fun y => hi ?_)⟩
  refine (hom_aeval i.hom.hom (minpoly L (a : K)) y).trans ?_
  have h0 (x : A) : aeval (γ : Module.End L A) (minpoly L (a : K)) x = 0 := by
    rw [hγ, LinearMap.zero_apply]
  change aeval (aut (of A γ hs)) (minpoly L (a : K)) _ = lin i 0
  rw [aut_of]
  exact (h0 _).trans (map_zero (lin i)).symm

/-- **Uniqueness.** Let `B` be central simple. Simple `B`-objects that are isotypic of the types of
`a` and `b` are isomorphic exactly if `a` and `b` are conjugate over `L`. -/
theorem nonempty_iso_iff [IsSimpleRing B] [Algebra.IsCentral L B] [FiniteDimensional L B]
    (X Y : SemisimpleAutPair.BObject L B) [hXs : Simple X] [hYs : Simple Y] (a b : Kˣ)
    (ha : IsIntegral L (a : K)) (hb : IsIntegral L (b : K))
    (hX : IsIsotypicObjectOfType ((BObject.forget L B _).obj X) (ofElement a ha))
    (hY : IsIsotypicObjectOfType ((BObject.forget L B _).obj Y) (ofElement b hb)) :
    Nonempty (X ≅ Y) ↔ minpoly L (a : K) = minpoly L (b : K) := by
  rw [isIsotypicObjectOfType_iff] at hX hY
  obtain ⟨hXn, hXi⟩ := (simple_iff X).1 hXs
  obtain ⟨hYn, hYi⟩ := (simple_iff Y).1 hYs
  constructor
  · rintro ⟨e⟩
    refine eq_of_monic_of_associated (minpoly.monic ha) (minpoly.monic hb)
      (associated_of_aeval_eq_zero (minpoly.irreducible ha) (minpoly.irreducible hb) hX
        (LinearMap.ext fun x => ?_))
    have h1 := hom_aeval e.hom.hom.hom (minpoly L (b : K)) x
    change _ = aeval (aut Y.obj.V) (minpoly L (b : K)) _ at h1
    rw [hY] at h1
    have h2 := congrArg (fun g => lin g (aeval (aut X.obj.V) (minpoly L (b : K)) x)) e.hom_inv_id
    exact h2.symm.trans ((congrArg (lin e.inv) h1).trans (map_zero _))
  · intro h
    rw [← h] at hY
    obtain ⟨e, he, heB⟩ := CentralSimple.exists_linearEquiv (minpoly.irreducible ha) (act X) (act Y)
      hX hY (fun b => LinearMap.ext fun x => (act_aut X b x).symm)
      (fun b => LinearMap.ext fun x => (act_aut Y b x).symm) hXi hYi
    have := isIso_of_bijective (homOfAct e.toLinearMap he heB) e.bijective
    exact ⟨asIso (homOfAct e.toLinearMap he heB)⟩

/-- **Every simple `B`-object belongs to an element** of an algebraically closed field over `L`. -/
theorem exists_isotypic_of_simple [IsAlgClosed K] (X : SemisimpleAutPair.BObject L B) [Simple X] :
    ∃ (a : Kˣ) (ha : IsIntegral L (a : K)),
      IsIsotypicObjectOfType ((BObject.forget L B _).obj X) (ofElement a ha) := by
  obtain ⟨q, hq, hq0⟩ := exists_irreducible_of_simple X
  have hnt := ((simple_iff X).1 ‹_›).1
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_aeval_eq_zero K q hq.degree_pos.ne'
  have hint : IsIntegral L a := IsAlgebraic.isIntegral ⟨q, hq.ne_zero, ha⟩
  obtain ⟨u, hu⟩ := ((minpoly.irreducible hint).associated_of_dvd hq (minpoly.dvd L a ha)).symm
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [minpoly.zero] at hu
    have hX : aut X.obj.V = 0 := by
      rw [← aeval_X (R := L) (aut X.obj.V), ← hu, map_mul, hq0, zero_mul]
    obtain ⟨x, hx⟩ := exists_ne (0 : X.obj.V.obj.V)
    exact hx (aut_injective X.obj.V (by rw [hX, LinearMap.zero_apply, LinearMap.zero_apply]))
  refine ⟨Units.mk0 a ha0, hint, (isIsotypicObjectOfType_iff X _ _).2 ?_⟩
  rw [Units.val_mk0, ← hu, map_mul, hq0, zero_mul]

/-- The field `K` with the multiplication by an element is a simple `K`-object. -/
theorem exists_simple_of_field [FiniteDimensional L K] (a : Kˣ) :
    ∃ X : SemisimpleAutPair.BObject L K, Simple X ∧ (∀ x, aut X.obj.V x = act X (a : K) x) := by
  let γ : (Module.End L K)ˣ := Units.map (Algebra.lmul L K).toMonoidHom a
  have hγ : aeval (γ : Module.End L K) (minpoly L (a : K)) = 0 := by
    change aeval (Algebra.lmul L K (a : K)) (minpoly L (a : K)) = 0
    rw [aeval_algHom_apply, minpoly.aeval, map_zero]
  have hs : (γ : Module.End L K).IsSemisimple := Module.End.isSemisimple_of_squarefree_aeval_eq_zero
    (minpoly.irreducible (Algebra.IsIntegral.isIntegral (a : K))).squarefree hγ
  have hc (b x : K) : Algebra.lmul L K b ((γ : Module.End L K) x) =
      (γ : Module.End L K) (Algebra.lmul L K b x) := mul_left_comm b (a : K) x
  let X := ofAct (of K γ hs) (Algebra.lmul L K) fun b x => by rw [aut_of]; exact hc b x
  have key (N : Submodule L K) (hN : ∀ b, ∀ x ∈ N, b * x ∈ N) : N = ⊥ ∨ N = ⊤ := by
    rw [or_iff_not_imp_left, ← ne_eq, Submodule.ne_bot_iff]
    rintro ⟨x, hx, hx0⟩
    exact eq_top_iff.2 fun y _ => by simpa [hx0] using hN (y * x⁻¹) x hx
  refine ⟨X, (simple_iff X).2 ⟨inferInstanceAs (Nontrivial K), fun N _ hN => key N hN⟩, fun x => ?_⟩
  change aut (of K γ hs) x = Algebra.lmul L K (a : K) x
  rw [aut_of]
  rfl

/-- **Over an algebra that is not central the type does not determine the object.** If `a` has a
conjugate `b ≠ a` in a finite extension `K` of `L`, there are simple `K`-objects that are isotypic
of the type of `a` and not isomorphic. -/
theorem exists_isEmpty_iso [FiniteDimensional L K] (a b : Kˣ) (ha : IsIntegral L (a : K))
    (hab : a ≠ b) (h : minpoly L (a : K) = minpoly L (b : K)) :
    ∃ X Y : SemisimpleAutPair.BObject L K, Simple X ∧ Simple Y ∧
      IsIsotypicObjectOfType ((BObject.forget L K _).obj X) (ofElement a ha) ∧
      IsIsotypicObjectOfType ((BObject.forget L K _).obj Y) (ofElement a ha) ∧
      IsEmpty (X ≅ Y) := by
  have hkill (c : Kˣ) (X : SemisimpleAutPair.BObject L K)
      (hX : ∀ x, aut X.obj.V x = act X (c : K) x) :
      aeval (aut X.obj.V) (minpoly L (c : K)) = 0 := by
    rw [show aut X.obj.V = act X (c : K) from LinearMap.ext hX, aeval_algHom_apply, minpoly.aeval,
      map_zero]
  obtain ⟨X, hXs, hX⟩ := exists_simple_of_field (L := L) a
  obtain ⟨Y, hYs, hY⟩ := exists_simple_of_field (L := L) b
  refine ⟨X, Y, hXs, hYs, (isIsotypicObjectOfType_iff X a ha).2 (hkill a X hX),
    (isIsotypicObjectOfType_iff Y a ha).2 (h ▸ hkill b Y hY), ⟨fun e => ?_⟩⟩
  have hnt := ((simple_iff Y).1 hYs).1
  obtain ⟨y, hy⟩ := exists_ne (0 : Y.obj.V.obj.V)
  have h1 : act Y ((a : K) - b) y = 0 := by
    have h2 : lin e.hom (lin e.inv y) = y := congrArg (fun g => lin g y) e.inv_hom_id
    have h3 := lin_aut e.hom (lin e.inv y)
    rw [hX, lin_act, hY, h2] at h3
    rw [map_sub, LinearMap.sub_apply, h3, sub_self]
  have h4 : act Y ((a : K) - b)⁻¹ (act Y ((a : K) - b) y) = y := by
    rw [← Module.End.mul_apply, ← map_mul,
      inv_mul_cancel₀ (sub_ne_zero.2 fun h => hab (Units.ext h)), map_one, Module.End.one_apply]
  exact hy (h4.symm.trans (by rw [h1, map_zero]))

end ComplementaryLemmas.SimpleBObject
