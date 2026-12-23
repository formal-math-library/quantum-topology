/-
Tests for `C_∞`-equivalence, finite type invariants and the filtrations by forest schemes.
-/
import Canon.FurtherTheorems.LinkFiltration
import Canon.Clasper.ForestClasper.Sanity
import Canon.Clasper.SchemeBracket.Sanity
import Canon.Clasper.TypeInvariant.Sanity
import Canon.Lemmas.FurtherTheorems.LinkFiltration.TwoPairs

/-!
# Tests for the filtrations by forest schemes

* `C_∞`-equivalence is an equivalence relation.  Equivalent links are `C_∞`-equivalent; two pairs of
  loops and the link in which the loops of one pair are clasped are `C_1`-equivalent and not
  `C_∞`-equivalent.
* Constants and sums of finite type invariants are finite type invariants.  For closed links in
  Euclidean `3`-space the finite type invariants are the Vassiliev invariants; the linking number is
  one, and the power of `2` whose exponent is the linking number is not.  No finite type invariant
  tells two links apart exactly when they are `V_k`-equivalent for every `k`.
* The difference of two links lies in `J_{k,1}` exactly when they are `C_k`-equivalent, and in
  `J_{∞,1}` exactly when they are `C_∞`-equivalent.
* The subgroup `J_{k,1}` lies in the term `J_k` of the Vassiliev–Goussarov filtration and contains
  `J_{∞,1}`.
* The coefficients of the elements of `J_{k,l}` add up to `0` for `l ≥ 1`.  The subgroup `J_{k,l}`
  is `0` for `l > k`, and `J_{0,0}` is the term `J_0` of the Vassiliev–Goussarov filtration.
* The bracket of a scheme of two edges, one in each of two pairs of loops, is a nonzero element of
  `J_{2,2}`, and it is the bracket of the edges as a scheme of graph claspers.
-/

namespace FurtherTheorems.LinkFiltration

open Clasper Clasper.Link
open scoped Manifold ContDiff
open Set Module

universe uM

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type uM} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {a c : ℕ} {P : Fin a × Bool → M} {o : Manifold.Orientation I M}

/-! ### `C_∞`-equivalence -/

/-- `C_∞`-equivalence is an equivalence relation. -/
theorem equivalence_cInfinityEquivalent :
    Equivalence (CInfinityEquivalent (P := P) (c := c) o) :=
  ⟨fun γ k => (cEquivalent_equivalence k).refl γ,
    fun h k => (cEquivalent_equivalence k).symm (h k),
    fun h h' k => (cEquivalent_equivalence k).trans (h k) (h' k)⟩

/-- Equivalent links are `C_∞`-equivalent. -/
theorem cInfinityEquivalent_of_equivalent {γ γ' : Link I M P c} (h : γ.Equivalent γ') :
    CInfinityEquivalent o γ γ' :=
  fun _ => h.cEquivalent

/-- Outside dimension three `C_∞`-equivalence is equivalence of links. -/
theorem cInfinityEquivalent_iff_of_finrank_ne (hdim : finrank ℝ E ≠ 3) (γ γ' : Link I M P c) :
    CInfinityEquivalent o γ γ' ↔ γ.Equivalent γ' :=
  ⟨fun h => (cEquivalent_iff_of_finrank_ne hdim γ γ').1 (h 1),
    cInfinityEquivalent_of_equivalent⟩

/-! ### Finite type invariants -/

variable {A : Type*} [AddCommGroup A]

/-- An invariant of type `k` gives a finite type invariant. -/
theorem isFiniteTypeInvariant_of_isTypeInvariant {k : ℕ}
    {f : FreeAbelianGroup (Quot (Equivalent (I := I) (M := M) (P := P) (c := c))) →+ A}
    (hf : IsTypeInvariant o k f) :
    IsFiniteTypeInvariant o fun γ => f (FreeAbelianGroup.of (Quot.mk _ γ)) :=
  ⟨k, f, hf, fun _ => rfl⟩

/-- A finite type invariant takes the same value on equivalent links. -/
theorem IsFiniteTypeInvariant.eq_of_equivalent {v : Link I M P c → A}
    (hv : IsFiniteTypeInvariant o v) {γ γ' : Link I M P c} (h : γ.Equivalent γ') : v γ = v γ' := by
  obtain ⟨k, f, -, hf⟩ := hv
  rw [hf, hf, Quot.sound h]

/-- Outside dimension three every invariant of links is a finite type invariant. -/
theorem isFiniteTypeInvariant_iff_of_finrank_ne (hdim : finrank ℝ E ≠ 3) (v : Link I M P c → A) :
    IsFiniteTypeInvariant o v ↔ ∀ γ γ' : Link I M P c, γ.Equivalent γ' → v γ = v γ' :=
  ⟨fun h _ _ => h.eq_of_equivalent, fun h => ⟨0, FreeAbelianGroup.lift (Quot.lift v h),
    isTypeInvariant_of_finrank_ne o 0 _ hdim, fun _ => (FreeAbelianGroup.lift_apply_of _ _).symm⟩⟩

/-- The constant functions are finite type invariants. -/
theorem isFiniteTypeInvariant_const (o : Manifold.Orientation I M) (x : A) :
    IsFiniteTypeInvariant o fun _ : Link I M P c => x := by
  refine ⟨0, (zmultiplesHom A x).comp (FreeAbelianGroup.lift fun _ => (1 : ℤ)),
    (isTypeInvariant_lift_one o 0).comp _, fun γ => ?_⟩
  rw [AddMonoidHom.comp_apply, FreeAbelianGroup.lift_apply_of, zmultiplesHom_apply, one_zsmul]

/-- The sum of two finite type invariants is a finite type invariant. -/
theorem IsFiniteTypeInvariant.add {v w : Link I M P c → A} (hv : IsFiniteTypeInvariant o v)
    (hw : IsFiniteTypeInvariant o w) : IsFiniteTypeInvariant o fun γ => v γ + w γ := by
  obtain ⟨k, f, hf, hvf⟩ := hv
  obtain ⟨l, g, hg, hwg⟩ := hw
  exact ⟨max k l, f + g, (hf.mono (le_max_left k l)).add (hg.mono (le_max_right k l)),
    fun γ => by simp only [hvf, hwg, AddMonoidHom.add_apply]⟩

/-- No finite type invariant, with values in any abelian group, tells two links apart exactly when
they are `V_k`-equivalent for every `k`. -/
theorem forall_isFiniteTypeInvariant_iff_forall_vEquivalent (o : Manifold.Orientation I M)
    (γ γ' : Link I M P c) :
    (∀ (A : Type uM) [AddCommGroup A] (v : Link I M P c → A), IsFiniteTypeInvariant o v →
      v γ = v γ') ↔ ∀ k, VEquivalent o k γ γ' := by
  constructor
  · intro h k
    exact (vEquivalent_iff_forall_isTypeInvariant o k γ γ').2 fun A _ f hf =>
      h A _ (isFiniteTypeInvariant_of_isTypeInvariant hf)
  · rintro h A _ v ⟨k, f, hf, hvf⟩
    rw [hvf, hvf]
    exact (vEquivalent_iff_forall_isTypeInvariant o k γ γ').1 (h k) A f hf

end General

/-- For closed links in Euclidean `3`-space, a function of the underlying link is a finite type
invariant exactly when it is a Vassiliev invariant of some order. -/
theorem isFiniteTypeInvariant_iff_isVassilievOfOrderLE {c : ℕ} {A : Type*} [AddCommGroup A]
    {P : Fin 0 × Bool → EuclideanSpace ℝ (Fin 3)}
    (v : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) c → A) :
    IsFiniteTypeInvariant (Manifold.Orientation.euclidean 3)
        (fun γ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) P c => v γ.toLink) ↔
      ∃ k, Knot.Link.IsVassilievOfOrderLE k v := by
  constructor
  · rintro ⟨k, f, hf, hvf⟩
    refine ⟨k, (isTypeInvariant_lift_iff_isVassilievOfOrderLE (P := P) k v
      (fun q => f (FreeAbelianGroup.of q)) fun γ => (hvf γ).symm).1 ?_⟩
    have e : FreeAbelianGroup.lift (fun q => f (FreeAbelianGroup.of q)) = f :=
      FreeAbelianGroup.lift_ext _ _ fun q => by rw [FreeAbelianGroup.lift_apply_of]
    rwa [e]
  · rintro ⟨k, hv⟩
    let φ : Quot (Equivalent (I := 𝓡 3) (M := EuclideanSpace ℝ (Fin 3)) (P := P) (c := c)) → A :=
      Quot.lift (fun γ => v γ.toLink) fun _ _ h => hv.1 _ _ h.isotopic_toLink
    exact ⟨k, FreeAbelianGroup.lift φ,
      (isTypeInvariant_lift_iff_isVassilievOfOrderLE (P := P) k v φ fun _ => rfl).2 hv,
      fun γ => by rw [FreeAbelianGroup.lift_apply_of]⟩

/-- The linking number of two circles in Euclidean `3`-space is a finite type invariant. -/
theorem isFiniteTypeInvariant_linkingNumber :
    IsFiniteTypeInvariant (Manifold.Orientation.euclidean 3)
      (fun γ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (fun e : Fin 0 × Bool => e.1.elim0) 2 =>
        γ.toLink.linkingNumber 0 1) :=
  (isFiniteTypeInvariant_iff_isVassilievOfOrderLE fun L => L.linkingNumber 0 1).2
    ⟨1, Knot.Link.isVassilievOfOrderLE_one_linkingNumber 0 1⟩

/-- An invariant of links that is not a finite type invariant: for two circles in Euclidean
`3`-space, the power of `2` whose exponent is the linking number. -/
theorem not_isFiniteTypeInvariant_two_pow_linkingNumber :
    ¬ IsFiniteTypeInvariant (Manifold.Orientation.euclidean 3)
      (fun γ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (fun e : Fin 0 × Bool => e.1.elim0) 2 =>
        (2 : ℚ) ^ γ.toLink.linkingNumber 0 1) := fun h => by
  obtain ⟨k, hk⟩ := (isFiniteTypeInvariant_iff_isVassilievOfOrderLE
    fun L => (2 : ℚ) ^ L.linkingNumber 0 1).1 h
  exact Vassiliev.not_isVassilievOfOrderLE_two_pow_linkingNumber k hk

/-! ### The subgroups `J_{k,l}(γ₀)` -/

section Forest

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type uM} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {a c k l : ℕ} {P : Fin a × Bool → M} {o : Manifold.Orientation I M}

/-- Surgery on a forest clasper without components leaves the link as it is. -/
theorem eq_of_isSurgery_of_range_tree_eq_empty {γ γ' : Link I M P c} {F : ForestClasper o γ.carrier}
    (hF : range F.tree = ∅) (h : γ.IsSurgery F.toGraphClasper γ') : γ' = γ := by
  have h0 : IsEmpty (Fin F.numTrees) := range_eq_empty_iff.1 hF
  have h1 := F.numLeaves_eq_sum
  have h2 := F.numDiskLeaves_eq_sum
  have h3 := F.numNodes_eq_sum
  rw [Finset.univ_eq_empty, Finset.sum_empty] at h1 h2 h3
  have hempty : IsEmpty (Fin F.numLeaves ⊕ Fin F.numDiskLeaves ⊕ Fin F.numNodes) := by
    rw [h1, h2, h3]
    infer_instance
  obtain ⟨f, ⟨N, κ, ν, ⟨ends, twist, χ, -, hN, -⟩, ⟨K, -, hKN, hout⟩, -⟩, harc, hcirc⟩ := h
  have hf : ∀ p, f p = p := fun p => hout p fun hpK => by
    have hpN := hKN hpK
    rw [hN] at hpN
    obtain ⟨c, -⟩ := mem_iUnion.1 hpN
    exact hempty.elim c
  exact Link.ext (fun i t => by rw [harc, hf]) fun j s => by rw [hcirc, hf]

/-- A forest clasper whose one component is the strict tree clasper `T` is a strict tree clasper of
the degree of `T`. -/
theorem isTree_of_range_tree_eq_singleton {γ : Set M} {F : ForestClasper o γ} {T : TreeClasper o γ}
    (hT : T.IsStrict) (h : range F.tree = {T}) :
    F.toGraphClasper.IsTree ∧ F.toGraphClasper.IsStrict ∧ F.toGraphClasper.degree = T.degree := by
  have hF : ∀ i, F.tree i = T := fun i => h.subset (mem_range_self i)
  have h1 : F.numTrees = 1 := by
    obtain ⟨i, -⟩ := h.superset (mem_singleton T)
    have h2 : ∀ j, j = i := fun j => F.carrier_tree_injective (by simp only [hF])
    have := Fintype.card_le_one_iff.2 fun j j' => (h2 j).trans (h2 j').symm
    rw [Fintype.card_fin] at this
    have := i.pos
    omega
  have htree := F.isTree_of_numTrees_eq_one h1
  have hsum : ∀ f : Fin F.numTrees → ℕ, ∀ n, (∀ i, f i = n) → ∑ i, f i = n := fun f n hf => by
    rw [Finset.sum_congr rfl fun i _ => hf i, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      h1, one_smul]
  refine ⟨htree, ⟨?_, ?_⟩, ?_⟩
  · refine (GraphClasper.IsTree.isAdmissible_iff htree).2 ?_
    rw [F.numDiskLeaves_eq_sum, hsum _ _ fun i => by rw [hF i]]
    exact hT.1
  · rw [F.numLeaves_eq_sum, hsum _ _ fun i => by rw [hF i]]
    exact hT.2
  · rw [GraphClasper.degree, F.numNodes_eq_sum, hsum _ _ fun i => by rw [hF i]]
    rfl

/-- The subfamilies of a family with one member. -/
theorem univ_finset_fin_one : (Finset.univ : Finset (Finset (Fin 1))) = {∅, {0}} := by decide

/-- The bracket of a scheme with one member: surgery on the strict tree clasper `S 0` turns the
link `γ` into a link `γ'`, and the bracket is `[γ'] - [γ]`. -/
theorem IsForestBracket.exists_eq_sub {γ : Link I M P c} {S : Fin 1 → TreeClasper o γ.carrier}
    (hS : (S 0).IsStrict)
    {x : FreeAbelianGroup (Quot (Equivalent (I := I) (M := M) (P := P) (c := c)))}
    (h : IsForestBracket γ S x) :
    ∃ γ' : Link I M P c, γ.IsCMove o (S 0).degree γ' ∧
      x = FreeAbelianGroup.of (Quot.mk _ γ') - FreeAbelianGroup.of (Quot.mk _ γ) := by
  obtain ⟨R, hR, rfl⟩ := h
  have hne : (∅ : Finset (Fin 1)) ≠ {0} := by decide
  obtain ⟨F₀, hF₀, h0⟩ := hR ∅
  obtain ⟨F, hF, h1⟩ := hR {0}
  rw [Finset.coe_empty, image_empty] at hF₀
  rw [Finset.coe_singleton, image_singleton] at hF
  obtain ⟨ht, hs, hd⟩ := isTree_of_range_tree_eq_singleton hS hF
  refine ⟨R {0}, ⟨F.toGraphClasper, R {0}, ht, hs, hd, h1, Equivalent.refl _⟩, ?_⟩
  rw [univ_finset_fin_one, Finset.sum_pair hne, eq_of_isSurgery_of_range_tree_eq_empty hF₀ h0]
  simp [sub_eq_neg_add]

/-- Surgery on a strict tree clasper `T` from `γ` with the result `γ'` gives the bracket
`[γ'] - [γ]` of the scheme whose one member is `T`. -/
theorem isForestBracket_of_isSurgery {γ γ' : Link I M P c} {T : TreeClasper o γ.carrier}
    (h : γ.IsSurgery T.toGraphClasper γ') :
    IsForestBracket γ (fun _ : Fin 1 => T)
      (FreeAbelianGroup.of (Quot.mk _ γ') - FreeAbelianGroup.of (Quot.mk _ γ)) := by
  have hne : (∅ : Finset (Fin 1)) ≠ {0} := by decide
  refine ⟨fun s => if s = ∅ then γ else γ', fun s => ?_, ?_⟩
  · have hs : s ∈ (Finset.univ : Finset (Finset (Fin 1))) := Finset.mem_univ s
    rw [univ_finset_fin_one, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · refine ⟨ForestClasper.empty o γ.carrier, ?_, ?_⟩
      · rw [Finset.coe_empty, image_empty]
        exact range_eq_empty_iff.2 Fin.isEmpty'
      · beta_reduce
        rw [if_pos rfl]
        exact (isSurgery_empty_iff o γ γ).2 rfl
    · refine ⟨ForestClasper.ofTree T, ?_, ?_⟩
      · rw [Finset.coe_singleton, image_singleton]
        exact range_const (ι := Fin 1)
      · beta_reduce
        rw [if_neg hne.symm]
        exact h
  · rw [univ_finset_fin_one, Finset.sum_pair hne]
    beta_reduce
    rw [if_pos rfl, if_neg hne.symm]
    simp [sub_eq_neg_add]

/-- For one tree clasper the brackets of schemes of graph claspers are brackets of forest
schemes. -/
theorem isForestBracket_of_isSchemeBracket {γ : Link I M P c} {T : TreeClasper o γ.carrier}
    {x : FreeAbelianGroup (Quot (Equivalent (I := I) (M := M) (P := P) (c := c)))}
    (h : γ.IsSchemeBracket (fun _ : Fin 1 => T.toGraphClasper) x) :
    IsForestBracket γ (fun _ : Fin 1 => T) x := by
  obtain ⟨γ', h1, rfl⟩ := (isSchemeBracket_one_iff γ _ x).1 h
  exact isForestBracket_of_isSurgery h1

/-- The classes of links of a pattern, read as classes for a coarser equivalence relation, on
formal sums. -/
noncomputable def classMap (r : Link I M P c → Link I M P c → Prop)
    (hr : ∀ γ γ', γ.Equivalent γ' → r γ γ') :
    FreeAbelianGroup (Quot (Equivalent (I := I) (M := M) (P := P) (c := c))) →+
      FreeAbelianGroup (Quot r) :=
  FreeAbelianGroup.map (Quot.map id hr)

omit [IsManifold I 1 M] in
/-- The difference of two classes is sent to zero exactly when the two links are related. -/
theorem classMap_sub_eq_zero_iff {r : Link I M P c → Link I M P c → Prop} (h : Equivalence r)
    (hr : ∀ γ γ', γ.Equivalent γ' → r γ γ') (γ γ' : Link I M P c) :
    classMap r hr (FreeAbelianGroup.of (Quot.mk _ γ) - FreeAbelianGroup.of (Quot.mk _ γ')) = 0 ↔
      r γ γ' := by
  rw [map_sub, sub_eq_zero, classMap, FreeAbelianGroup.map_of_apply, FreeAbelianGroup.map_of_apply,
    FreeAbelianGroup.of_injective.eq_iff]
  exact Quot.eq.trans h.eqvGen_iff

section Smooth

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]

/-- `C_k`-equivalent links, `k ≥ 1`, are homotopic. -/
theorem curveHomotopic_of_cEquivalent {γ γ' : Link I M P c} (h : γ.CEquivalent o k γ') :
    CurveHomotopic γ.curves γ'.curves := by
  induction h with
  | rel γ γ' h =>
    rcases h with h | h
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 :=
        Nat.exists_eq_succ_of_ne_zero fun hk => not_isCMove_zero γ γ' (hk ▸ h)
      by_contra hne
      have h1 := homotopyPart_mem_vassilievFiltration o γ (m + 1)
        (AddSubgroup.mem_iSup_of_mem γ h.sub_mem)
      rw [map_sub, homotopyPart_of (equivalent_equivalence.refl γ).curveHomotopic,
        homotopyPart_of_not fun h' => hne h'.symm, sub_zero] at h1
      exact of_notMem_vassilievFiltration_succ o γ γ m h1
    · exact h.curveHomotopic
  | refl γ => exact (equivalent_equivalence.refl γ).curveHomotopic
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- **`J_{k,1}(γ₀)` and `C_k`-equivalence.**  The difference of the classes of a link homotopic to
`γ₀` and of another link lies in `J_{k,1}(γ₀)`, `k ≥ 1`, exactly when the links are
`C_k`-equivalent. -/
theorem sub_mem_forestFiltration_one_iff {γ₀ γ γ' : Link I M P c}
    (hγ : CurveHomotopic γ.curves γ₀.curves) :
    FreeAbelianGroup.of (Quot.mk _ γ) - FreeAbelianGroup.of (Quot.mk _ γ') ∈
      forestFiltration o γ₀ k 1 ↔ γ.CEquivalent o k γ' := by
  constructor
  · intro h
    refine (classMap_sub_eq_zero_iff (cEquivalent_equivalence (o := o) k)
      (fun _ _ => Equivalent.cEquivalent) γ γ').1 (((AddSubgroup.closure_le
        (classMap (CEquivalent o k) fun _ _ => Equivalent.cEquivalent).ker).2 ?_) h)
    rintro x ⟨γ, S, -, -, hS, hk, hx⟩
    obtain ⟨γ₁, h1, rfl⟩ := hx.exists_eq_sub (hS 0)
    rw [Fin.sum_univ_one] at hk
    exact (classMap_sub_eq_zero_iff (cEquivalent_equivalence k) _ _ _).2
      ((cEquivalent_equivalence k).symm (hk ▸ h1.cEquivalent))
  · intro h
    induction h with
    | rel γ γ' h =>
      rcases h with ⟨T, γ₁, hT, hS, hd, hs, he⟩ | h
      · rw [← neg_sub, ← Quot.sound he]
        refine neg_mem (AddSubgroup.subset_closure ⟨γ, fun _ => ⟨T, hT⟩, hγ,
          fun i j hij => (hij (Subsingleton.elim i j)).elim, fun _ =>
            (TreeClasper.isStrict_iff _).2 hS, ?_, isForestBracket_of_isSurgery hs⟩)
        rw [Fin.sum_univ_one]
        exact hd
      · rw [Quot.sound h, sub_self]
        exact zero_mem _
    | refl γ =>
      rw [sub_self]
      exact zero_mem _
    | symm γ γ' h ih =>
      rw [← neg_sub]
      exact neg_mem (ih ((curveHomotopic_of_cEquivalent h).trans hγ))
    | trans γ γ' γ'' h _ ih ih' =>
      have := add_mem (ih hγ) (ih' ((curveHomotopic_of_cEquivalent h).symm.trans hγ))
      rwa [sub_add_sub_cancel] at this

/-- The subgroup `J_{k,1}(γ₀)` lies in the term `J_k(γ₀)` of the Vassiliev–Goussarov filtration. -/
theorem forestFiltration_one_le (o : Manifold.Orientation I M) (γ₀ : Link I M P c) (k : ℕ) :
    forestFiltration o γ₀ k 1 ≤ vassilievFiltration o γ₀ k := by
  refine (AddSubgroup.closure_le _).2 ?_
  rintro x ⟨γ, S, hγ, -, hS, hk, hx⟩
  obtain ⟨γ₁, h1, rfl⟩ := hx.exists_eq_sub (hS 0)
  rw [Fin.sum_univ_one] at hk
  rw [← neg_sub, SetLike.mem_coe, ← vassilievFiltration_congr o hγ]
  exact neg_mem (hk ▸ h1).sub_mem

end Smooth

/-- The coefficients of a bracket of a scheme with `l` members add up to `0` for `l ≥ 1`, and so do
those of every element of `J_{k,l}(γ₀)`. -/
theorem lift_one_of_mem_forestFiltration (hl : l ≠ 0) {γ₀ : Link I M P c}
    {x : FreeAbelianGroup (Quot (Equivalent (I := I) (M := M) (P := P) (c := c)))}
    (hx : x ∈ forestFiltration o γ₀ k l) : FreeAbelianGroup.lift (fun _ => (1 : ℤ)) x = 0 := by
  refine ((AddSubgroup.closure_le (FreeAbelianGroup.lift fun _ => (1 : ℤ)).ker).2 ?_) hx
  rintro _ ⟨γ, S, -, -, -, -, R, -, rfl⟩
  rw [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sum, ← if_neg hl (α := ℤ) (t := 1) (e := 0),
    ← sum_neg_one_pow_sub_card l]
  exact Finset.sum_congr rfl fun s _ => by simp

/-- If there is no forest scheme of size `l` and degree `k`, then `J_{k,l}(γ₀) = 0`. -/
theorem forestFiltration_eq_bot_of_forall (γ₀ : Link I M P c)
    (h : ∀ (γ : Link I M P c) (S : Fin l → TreeClasper o γ.carrier), (∀ i, (S i).IsStrict) →
      ∑ i, (S i).degree ≠ k) : forestFiltration o γ₀ k l = ⊥ := by
  refine AddSubgroup.closure_eq_bot_iff.2 ?_
  rintro x ⟨γ, S, -, -, hS, hk, -⟩
  exact (h γ S hS hk).elim

/-- The source's range: there is no forest scheme whose size exceeds its degree, and
`J_{k,l}(γ₀) = 0` for `l > k`. -/
theorem forestFiltration_eq_bot (o : Manifold.Orientation I M) (γ₀ : Link I M P c) (h : k < l) :
    forestFiltration o γ₀ k l = ⊥ := by
  refine forestFiltration_eq_bot_of_forall γ₀ fun γ S _ hk => ?_
  have h1 : ∑ _i : Fin l, 1 ≤ ∑ i, (S i).degree :=
    Finset.sum_le_sum fun i _ => Nat.succ_le_succ (Nat.zero_le _)
  rw [hk, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h1
  omega

/-- Outside dimension three there are no tree claspers, and `J_{k,l}(γ₀) = 0` for `l ≥ 1`. -/
theorem forestFiltration_eq_bot_of_finrank_ne (o : Manifold.Orientation I M) (γ₀ : Link I M P c)
    (hdim : finrank ℝ E ≠ 3) (hl : l ≠ 0) : forestFiltration o γ₀ k l = ⊥ :=
  forestFiltration_eq_bot_of_forall γ₀ fun _ S _ _ =>
    hdim (S ⟨0, Nat.pos_of_ne_zero hl⟩).finrank_eq_three

/-- The one forest scheme of size `0` is empty, of degree `0`, and its bracket is the class of the
link: `J_{0,0}(γ₀)` is the subgroup `ℤL₁(γ₀) = J_0(γ₀)` generated by the classes of the links
homotopic to `γ₀`, and `J_{k,0}(γ₀) = 0` for `k ≥ 1`. -/
theorem forestFiltration_zero_right (o : Manifold.Orientation I M) (γ₀ : Link I M P c) (k : ℕ) :
    forestFiltration o γ₀ k 0 = if k = 0 then vassilievFiltration o γ₀ 0 else ⊥ := by
  have huniv : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by decide
  split_ifs with h
  · subst h
    rw [vassilievFiltration_zero]
    refine congrArg AddSubgroup.closure ?_
    ext x
    constructor
    · rintro ⟨γ, S, hγ, -, -, -, R, hR, rfl⟩
      obtain ⟨F, hF, h⟩ := hR ∅
      rw [Finset.coe_empty, image_empty] at hF
      refine ⟨γ, hγ, ?_⟩
      rw [huniv, Finset.sum_singleton, eq_of_isSurgery_of_range_tree_eq_empty hF h]
      simp
    · rintro ⟨γ, hγ, rfl⟩
      refine ⟨γ, fun i => i.elim0, hγ, fun i => i.elim0, fun i => i.elim0, rfl, fun _ => γ,
        fun s => ⟨ForestClasper.empty o γ.carrier, ?_, isSurgery_empty o γ⟩, ?_⟩
      · rw [Subsingleton.elim s ∅, Finset.coe_empty, image_empty]
        exact range_eq_empty_iff.2 Fin.isEmpty'
      · rw [huniv, Finset.sum_singleton]
        simp
  · exact forestFiltration_eq_bot_of_forall γ₀ fun _ _ _ hk => h (by
      rw [← hk, Finset.univ_eq_empty, Finset.sum_empty])

/-! ### The subgroup `J_{∞,1}(γ₀)` -/

/-- The difference of the classes of a link homotopic to `γ₀` and of another link lies in
`J_{∞,1}(γ₀)` exactly when the links are `C_∞`-equivalent. -/
theorem sub_mem_cInfinityFiltration_iff {γ₀ γ γ' : Link I M P c}
    (hγ : CurveHomotopic γ.curves γ₀.curves) :
    FreeAbelianGroup.of (Quot.mk _ γ) - FreeAbelianGroup.of (Quot.mk _ γ') ∈
      cInfinityFiltration o γ₀ ↔ CInfinityEquivalent o γ γ' := by
  refine ⟨fun h => ?_, fun h => AddSubgroup.subset_closure ⟨γ, γ', hγ, h, rfl⟩⟩
  refine (classMap_sub_eq_zero_iff equivalence_cInfinityEquivalent
    (fun _ _ => cInfinityEquivalent_of_equivalent) γ γ').1 (((AddSubgroup.closure_le
      (classMap (CInfinityEquivalent o) fun _ _ => cInfinityEquivalent_of_equivalent).ker).2 ?_) h)
  rintro x ⟨γ, γ', -, h, rfl⟩
  exact (classMap_sub_eq_zero_iff equivalence_cInfinityEquivalent _ _ _).2 h

/-- The subgroup `J_{∞,1}(γ₀)` lies in all subgroups `J_{k,1}(γ₀)`, `k ≥ 1`. -/
theorem cInfinityFiltration_le [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]
    (o : Manifold.Orientation I M) (γ₀ : Link I M P c) (hk : 1 ≤ k) :
    cInfinityFiltration o γ₀ ≤ forestFiltration o γ₀ k 1 := by
  refine (AddSubgroup.closure_le _).2 ?_
  rintro x ⟨γ, γ', hγ, h, rfl⟩
  exact (sub_mem_forestFiltration_one_iff hγ).2 (h ⟨k, hk⟩)

/-- Outside dimension three `J_{∞,1}(γ₀) = 0`. -/
theorem cInfinityFiltration_eq_bot (o : Manifold.Orientation I M) (γ₀ : Link I M P c)
    (hdim : finrank ℝ E ≠ 3) : cInfinityFiltration o γ₀ = ⊥ := by
  refine AddSubgroup.closure_eq_bot_iff.2 ?_
  rintro x ⟨γ, γ', -, h, rfl⟩
  rw [mem_singleton_iff, Quot.sound ((cInfinityEquivalent_iff_of_finrank_ne hdim γ γ').1 h),
    sub_self]

end Forest

/-! ### Two pairs of loops -/

/-- Surgery on an edge clasps one of two pairs of loops.  The result is `C_1`-equivalent to the two
pairs of loops and not `C_2`-equivalent to them. -/
theorem not_cEquivalent_claspedPairs : ¬ twoPairs.CEquivalent stdOr 2 (claspedPairs {0}) := by
  intro h
  have h1 := h.modelLinking_eq le_rfl (i := 0) (j := 1) (by decide)
  rw [← claspedPairs_empty, (modelLinking_claspedPairs _).1, (modelLinking_claspedPairs _).1] at h1
  simp [Real.pi_ne_zero] at h1

/-- The two links are not `C_∞`-equivalent. -/
theorem not_cInfinityEquivalent_claspedPairs :
    ¬ CInfinityEquivalent stdOr twoPairs (claspedPairs {0}) := fun h =>
  not_cEquivalent_claspedPairs (h 2)

/-- The difference of the classes of the two links lies in `J_{1,1}`. -/
theorem sub_mem_forestFiltration_claspedPairs :
    FreeAbelianGroup.of (Quot.mk _ twoPairs) - FreeAbelianGroup.of (Quot.mk _ (claspedPairs {0})) ∈
      forestFiltration stdOr twoPairs 1 1 :=
  (sub_mem_forestFiltration_one_iff (curveHomotopic_of_normedSpace _ _)).2
    (isCMove_claspedPairs 0).cEquivalent

/-- The difference of the classes of the two links does not lie in `J_{2,1}`. -/
theorem sub_notMem_forestFiltration_claspedPairs :
    FreeAbelianGroup.of (Quot.mk _ twoPairs) - FreeAbelianGroup.of (Quot.mk _ (claspedPairs {0})) ∉
      forestFiltration stdOr twoPairs 2 1 := fun h =>
  not_cEquivalent_claspedPairs ((sub_mem_forestFiltration_one_iff
    (curveHomotopic_of_normedSpace _ _)).1 h)

/-- The difference of the classes of the two links does not lie in `J_{∞,1}`. -/
theorem sub_notMem_cInfinityFiltration_claspedPairs :
    FreeAbelianGroup.of (Quot.mk _ twoPairs) - FreeAbelianGroup.of (Quot.mk _ (claspedPairs {0})) ∉
      cInfinityFiltration stdOr twoPairs := fun h =>
  not_cInfinityEquivalent_claspedPairs ((sub_mem_cInfinityFiltration_iff
    (curveHomotopic_of_normedSpace _ _)).1 h)

/-- The coefficients of the elements of `J_{1,1}` add up to `0`, for the links of four loops. -/
theorem lift_one_of_mem_forestFiltration_twoPairs :
    ∀ x ∈ forestFiltration stdOr twoPairs 1 1, FreeAbelianGroup.lift (fun _ => (1 : ℤ)) x = 0 :=
  fun _ => lift_one_of_mem_forestFiltration one_ne_zero

/-- The alternating sum of the links in which the loops of some of the pairs are clasped is the
bracket of the scheme of the two edges as a scheme of graph claspers. -/
theorem isSchemeBracket_pairEdge :
    twoPairs.IsSchemeBracket (fun i => (pairEdge i).toGraphClasper)
      (∑ s : Finset (Fin 2), (-1 : ℤ) ^ (2 - s.card) •
        FreeAbelianGroup.of (Quot.mk _ (claspedPairs s))) := by
  classical
  have hN : Pairwise fun i j => Disjoint (pairNhd i) (pairNhd j) := fun i j hij => by
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact disjoint_pairNhd
    · exact disjoint_pairNhd.symm
    · exact (hij rfl).elim
  have hF : ∀ (s : Finset (Fin 2)) (p : ℝ × ℂ), ∃ q, (∀ i ∈ s, p ∈ pairNhd i →
      q = pairSurgery i p) ∧ ((∀ i ∈ s, p ∉ pairNhd i) → q = p) := by
    intro s p
    by_cases h : ∃ i ∈ s, p ∈ pairNhd i
    · obtain ⟨i, hi, hp⟩ := h
      refine ⟨pairSurgery i p, fun j _ hj => ?_, fun h' => (h' i hi hp).elim⟩
      obtain rfl : i = j := by_contra fun hne => disjoint_left.1 (hN hne) hp hj
      rfl
    · exact ⟨p, fun i hi hp => (h ⟨i, hi, hp⟩).elim, fun _ => rfl⟩
  choose F hF1 hF2 using hF
  refine ⟨pairNhd, pairSurgery, F, claspedPairs, hN, fun i => ?_,
    fun s i hi p hp => hF1 s p i hi hp, fun s p h => hF2 s p h,
    fun s => ⟨fun j => j.elim0, fun j t => ?_⟩, rfl⟩
  · obtain ⟨⟨K, hK, hKN, hid⟩, ν, hν⟩ := pairSurgery_spec i
    exact ⟨(isSurgeryTube_pairEdge i).carrier_subset_tube,
      GraphClasper.isSurgeryMap_iff_exists_isTubeExchange.2
        ⟨_, _, ν, isSurgeryTube_pairEdge i, ⟨K, hK, hKN, hid⟩, hν⟩,
      fun p hp => hid p fun hpK => hp (hKN hpK)⟩
  · have hp : ∀ i, twoPairs.toFun j t ∈ pairNhd i → i = pairOf j := by
      rintro i ⟨q, hq, h⟩
      exact (eq_of_shiftMap_eq (abs_fst_lt_five hq) (abs_leafLoops_fst_lt _ _) h).1
    rw [claspedPairs_apply, claspedLoops]
    split_ifs with h
    · rw [← pairSurgery_shiftMap]
      by_cases hj : twoPairs.toFun j t ∈ pairNhd (pairOf j)
      · exact (hF1 s _ _ h hj).symm
      · obtain ⟨⟨K, -, hKN, hid⟩, -⟩ := pairSurgery_spec (pairOf j)
        exact (hid _ fun hK => hj (hKN hK)).trans (hF2 s _ fun i _ hi => hj (hp i hi ▸ hi)).symm
    · exact (hF2 s _ fun i hi hi' => h (hp i hi' ▸ hi)).symm

/-- The edges in the two pairs of loops form a forest scheme of size and degree `2`.  Its bracket,
the alternating sum of the links in which the loops of some of the pairs are clasped, lies in
`J_{2,2}`. -/
theorem sum_claspedPairs_mem_forestFiltration :
    ∑ s : Finset (Fin 2), (-1 : ℤ) ^ (2 - s.card) •
        FreeAbelianGroup.of (Quot.mk _ (claspedPairs s)) ∈
      forestFiltration stdOr twoPairs 2 2 := by
  refine AddSubgroup.subset_closure ⟨twoPairs, pairEdge, curveHomotopic_of_normedSpace _ _,
    fun i j hij => ?_, fun i => (pairEdge_spec i).1, rfl, claspedPairs, isSurgery_claspedPairs, rfl⟩
  have h := apart_pairEdge.disjoint_carrier
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · exact h
  · exact h.symm
  · exact (hij rfl).elim

/-- The subgroup `J_{2,2}` of the formal sums of links of four loops is not zero. -/
theorem forestFiltration_two_two_ne_bot : forestFiltration stdOr twoPairs 2 2 ≠ ⊥ := fun h => by
  have h1 := sum_claspedPairs_mem_forestFiltration
  rw [h, AddSubgroup.mem_bot] at h1
  have h2 := pairProduct_sum
  rw [h1, map_zero] at h2
  exact pow_ne_zero 2 (mul_ne_zero four_ne_zero Real.pi_ne_zero) h2.symm

/-- There is no forest scheme of size `2` and degree `1` for the two pairs of loops. -/
theorem forestFiltration_one_two_twoPairs : forestFiltration stdOr twoPairs 1 2 = ⊥ :=
  forestFiltration_eq_bot _ _ one_lt_two

end FurtherTheorems.LinkFiltration
