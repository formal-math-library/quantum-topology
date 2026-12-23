import Canon.Lemmas.ComparisonTheorems.QuantumAffine.MixedBracket

/-!
# Pairs of top vectors of opposite degrees

In an algebra with the relations of the Chevalley generators and a central unit `c`, let `Z` and
`B` be killed by the lowering adjoint operators and by the mirrored ones, with
`[Z, B] = a (c κ⁻¹ - c⁻¹ κ)` for the torus element `κ` of the weight of `B`.  The commutator of a
vector raised from `Z` and one raised from `B` has no component with the factor `c`, unless its
weight is nonpositive.

## Main definitions

* `ComparisonTheorems.TopPair`.

## Main statements

* `ComparisonTheorems.TopPair.mul_lie_mem`: these commutators.
* `ComparisonTheorems.TopPair.exists_lie_sub_mem`: those of two vectors of weight zero.
-/

open Module QuantumGroup QuantumAffine

namespace ComparisonTheorems

attribute [local instance 100] LieRing.ofAssociativeRing

variable {I : Type} [Fintype I] [DecidableEq I] {A : Type*} [Ring A] [Algebra ℂ A]

/-- Top vectors `Z` and `B` of the weights `-θ` and `θ`, with the commutator of the Chevalley
generators at the node zero. -/
structure TopPair (C : CartanDatum I) (v : I → ℂˣ) (k : I → Aˣ) (e f : I → A) (c κ : Aˣ)
    (θ : I → ℤ) (Z B : A) : Prop where
  /-- The relations of the Chevalley generators. -/
  triples : ChevalleyTriples C v k e f
  /-- The unit `c` is central. -/
  central : ∀ a, Commute (c : A) a
  /-- The weight of `Z`. -/
  left_mem : Z ∈ adWeight C v k (-θ)
  /-- The weight of `B`. -/
  right_mem : B ∈ adWeight C v k θ
  /-- The lowering operators kill `Z`. -/
  left_low : ∀ i, adLower (f i) (k i) Z = 0
  /-- The mirrored lowering operators kill `B`. -/
  right_low : ∀ i, adLower (e i) (k i)⁻¹ B = 0
  /-- The torus element of `θ` is a product of the units. -/
  torus : ∀ w : List I, (∀ i, (w.count i : ℤ) = θ i) → (w.map k).prod = κ
  /-- The torus element of `θ` past the raising generators. -/
  torus_e : ∀ i, (κ : A) * e i = ((v i ^ C.toWeight θ i : ℂˣ) : ℂ) • (e i * κ)
  /-- The torus element of `θ` past the lowering generators. -/
  torus_f : ∀ i, (κ : A) * f i = (((v i ^ C.toWeight θ i)⁻¹ : ℂˣ) : ℂ) • (f i * κ)
  /-- The commutator. -/
  lie : ∃ a : ℂ, ⁅Z, B⁆ = a • ((c : A) * (κ⁻¹ : Aˣ) - (c⁻¹ : Aˣ) * κ)

variable {C : CartanDatum I} {v : I → ℂˣ} {k : I → Aˣ} {e f : I → A}

/-- The mirrored Chevalley generators. -/
theorem chevalleyTriples_mirror (H : ChevalleyTriples C v k e f) :
    ChevalleyTriples C v (fun i => (k i)⁻¹) f e where
  k_comm i j := ((H.k_comm i j).inv_left).inv_right
  e_mem i := mem_adWeight_inv (H.f_mem i)
  f_mem i := mem_adWeight_inv (by simpa using H.e_mem i)
  symm := H.symm
  comm i j := by
    rw [← neg_sub, H.comm j i]
    rcases eq_or_ne i j with rfl | hij
    · rw [if_pos rfl, if_pos rfl, ← smul_neg, neg_sub, inv_inv]
    · rw [if_neg hij, if_neg (Ne.symm hij), neg_zero]

namespace TopPair

variable {c κ : Aˣ} {θ : I → ℤ} {Z B : A} (h : TopPair C v k e f c κ θ Z B)
include h

/-- **The mirrored pair.** -/
theorem mirror : TopPair C v (fun i => (k i)⁻¹) f e c⁻¹ κ⁻¹ θ B Z where
  triples := chevalleyTriples_mirror h.triples
  central a := (h.central a).units_inv_left
  left_mem := mem_adWeight_inv (by simpa using h.right_mem)
  right_mem := mem_adWeight_inv h.left_mem
  left_low := h.right_low
  right_low i := by simpa using h.left_low i
  torus w hw := by
    rw [← h.torus w.reverse (by simpa using hw), List.prod_inv_reverse, List.map_reverse,
      List.map_reverse, List.reverse_reverse, List.map_map]
    rfl
  torus_e i := inv_mul_smul (h.torus_f i) |>.trans (by rw [inv_inv])
  torus_f i := inv_mul_smul (h.torus_e i)
  lie := by
    obtain ⟨a, ha⟩ := h.lie
    refine ⟨a, ?_⟩
    rw [← lie_skew, ha, ← smul_neg, neg_sub, inv_inv, inv_inv]

variable {S : Subalgebra ℂ A}

/-- The elements that `c` multiplies into a subalgebra with the generators. -/
private theorem mul_mem_comap {y : A} (hy : (c : A) * y ∈ S) {x : A} (hx : x ∈ S) :
    (c : A) * (x * y) ∈ S ∧ (c : A) * (y * x) ∈ S :=
  ⟨by rw [← mul_assoc, (h.central x).eq, mul_assoc]; exact mul_mem hx hy,
    by rw [← mul_assoc]; exact mul_mem hy hx⟩

variable (hv : ∀ i, ¬ IsOfFinOrder (v i)) (he : ∀ i, e i ∈ S) (hf : ∀ i, f i ∈ S)
  (hk : ∀ i, (k i : A) ∈ S) (hk' : ∀ i, ((k i)⁻¹ : Aˣ).val ∈ S) (hκ : (κ : A) ∈ S)
include hv he hf hk hk' hκ

/-- The commutators of the vectors raised along two words. -/
private theorem mul_lie_foldr_mem (w w' : List I) :
    (¬ (w : Multiset I) ≤ w' → (c : A) * ⁅w.foldr (fun i => adRaise (e i) (k i)) Z,
      w'.foldr (fun i => adRaise (f i) (k i)⁻¹) B⁆ ∈ S) ∧
    ((w : Multiset I) = w' → ∃ t : ℂ, (c : A) * (⁅w.foldr (fun i => adRaise (e i) (k i)) Z,
      w'.foldr (fun i => adRaise (f i) (k i)⁻¹) B⁆ -
        t • ((c : A) * ((κ⁻¹ : Aˣ) * ((w'.map k).prod : Aˣ)))) ∈ S) := by
  obtain ⟨a, ha⟩ := h.lie
  let R : Submodule ℂ A := (Subalgebra.toSubmodule S).comap (LinearMap.mulLeft ℂ (c : A))
  have hRm : ∀ x ∈ S, ∀ y ∈ R, x * y ∈ R ∧ y * x ∈ R := fun x hx y hy => h.mul_mem_comap hy hx
  have hinv : ∀ y ∈ S, ((c⁻¹ : Aˣ) : A) * y ∈ R := fun y hy => by
    change (c : A) * (_ * y) ∈ S
    rwa [Units.mul_inv_cancel_left]
  have hg : ∀ i, (((v i ^ C.toWeight θ i)⁻¹ : ℂˣ) : ℂ) • (e i * ⁅Z, B⁆) - ⁅Z, B⁆ * e i ∈ R := by
    intro i
    have h1 : ((κ⁻¹ : Aˣ) : A) * e i = (((v i ^ C.toWeight θ i)⁻¹ : ℂˣ) : ℂ) • (e i * (κ⁻¹ : Aˣ)) :=
      inv_mul_smul (h.torus_e i)
    have h2 : (((v i ^ C.toWeight θ i)⁻¹ : ℂˣ) : ℂ) • (e i * ⁅Z, B⁆) - ⁅Z, B⁆ * e i =
        ((c⁻¹ : Aˣ) : A) * (a • ((κ : A) * e i -
          (((v i ^ C.toWeight θ i)⁻¹ : ℂˣ) : ℂ) • (e i * (κ : A)))) := by
      have hc1 : e i * ((c : A) * (κ⁻¹ : Aˣ)) = c * (e i * (κ⁻¹ : Aˣ)) := by
        rw [← mul_assoc, ← (h.central _).eq, mul_assoc]
      have hc2 : e i * (((c⁻¹ : Aˣ) : A) * κ) = (c⁻¹ : Aˣ) * (e i * κ) := by
        rw [← mul_assoc, ← ((h.central _).units_inv_left).eq, mul_assoc]
      rw [ha, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, hc1, hc2, mul_assoc, h1, mul_assoc]
      simp only [mul_sub, mul_smul_comm, smul_sub, smul_smul, mul_comm a]
      abel
    rw [h2]
    exact hinv _ (S.smul_mem (sub_mem (mul_mem hκ (he i)) (S.smul_mem (mul_mem (he i) hκ) _)) _)
  have key := lie_foldr_mem_of_not_le h.triples hv h.left_mem h.left_low h.right_mem h.right_low
    (fun i y hy => hRm _ (he i) y hy) (fun i y hy => hRm _ (hf i) y hy)
    (fun i y hy => ⟨(hRm _ (hk i) y hy).2, (hRm _ (hk' i) y hy).2⟩) hg
  refine ⟨key w w', fun hw => ?_⟩
  let T : List I → Submodule ℂ A := fun w =>
    Submodule.span ℂ {(c : A) * ((κ⁻¹ : Aˣ) * ((w.map k).prod : Aˣ))} ⊔ R
  have := lie_foldr_mem_of_eq h.triples hv h.left_mem h.left_low h.right_mem h.right_low
    (fun i y hy => hRm _ (he i) y hy) (fun i y hy => hRm _ (hf i) y hy)
    (fun i y hy => ⟨(hRm _ (hk i) y hy).2, (hRm _ (hk' i) y hy).2⟩) hg (T := T)
    (fun w => le_sup_right) ?_ ?_ w w' hw
  · obtain ⟨b, hb, d, hd, hbd⟩ := Submodule.mem_sup.1 this
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hb
    exact ⟨t, by rw [← hbd, add_sub_cancel_left]; exact hd⟩
  · rw [ha, smul_sub, sub_eq_add_neg]
    refine Submodule.add_mem_sup (Submodule.smul_mem _ _ ?_) (neg_mem (R.smul_mem _ (hinv _ hκ)))
    simp
  · intro i w y hy
    have hcomm : Commute ((w.map k).prod) (k i) := by
      refine Commute.list_prod_left _ _ fun u hu => ?_
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hu
      exact h.triples.k_comm j i
    obtain ⟨b, hb, d, hd, rfl⟩ := Submodule.mem_sup.1 hy
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hb
    rw [add_mul, smul_mul_assoc]
    refine Submodule.add_mem_sup (Submodule.smul_mem _ _ ?_) (hRm _ (hk i) d hd).2
    rw [List.map_cons, List.prod_cons, ← hcomm.eq, Units.val_mul, ← mul_assoc, ← mul_assoc,
      ← mul_assoc]
    simpa only [mul_assoc] using Submodule.mem_span_singleton_self _

variable (hC : C.IsFiniteType) {a b : A} {α β : I → ℤ}
  (ha : a ∈ Submodule.span ℂ (Set.range fun w : List I =>
    w.foldr (fun i => adRaise (e i) (k i)) Z))
  (haα : a ∈ adWeight C v k α)
  (hb : b ∈ Submodule.span ℂ (Set.range fun w : List I =>
    w.foldr (fun i => adRaise (f i) (k i)⁻¹) B))
  (hbβ : b ∈ adWeight C v k β)
include hC ha haα hb hbβ

omit he hf hk hk' hκ in
/-- A property of the commutators of raised vectors passes to combinations with weights. -/
private theorem lie_mem_of_words {R : Submodule ℂ A} (hR : ∀ w w' : List I,
    (∀ i, (w.count i : ℤ) = θ i + α i) → (∀ i, (w'.count i : ℤ) = θ i - β i) →
      ⁅w.foldr (fun i => adRaise (e i) (k i)) Z,
        w'.foldr (fun i => adRaise (f i) (k i)⁻¹) B⁆ ∈ R) : ⁅a, b⁆ ∈ R := by
  have ha' := mem_span_of_mem_adWeight hC hv h.triples.k_comm
    (foldr_mem_adWeight h.triples h.left_mem) ha haα
  have hb' := mem_span_of_mem_adWeight hC hv h.mirror.triples.k_comm
    (foldr_mem_adWeight h.mirror.triples h.mirror.left_mem) hb
    (mem_adWeight_inv (μ := -β) (by rwa [neg_neg]))
  clear ha haα hb hbβ
  induction ha' using Submodule.span_induction with
  | mem a ha =>
    induction hb' using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨w, hw, rfl⟩ := ha
      obtain ⟨w', hw', rfl⟩ := hb
      refine hR w w' (fun i => ?_) fun i => ?_
      · have := congrFun (show _ = _ from hw) i
        simp only [Pi.add_apply, Pi.neg_apply] at this
        omega
      · have := congrFun (show _ = _ from hw') i
        simp only [Pi.add_apply, Pi.neg_apply] at this
        omega
    | zero => simp
    | add _ _ _ _ h1 h2 => rw [lie_add]; exact add_mem h1 h2
    | smul c _ _ h1 => rw [lie_smul]; exact R.smul_mem c h1
  | zero => simp
  | add _ _ _ _ h1 h2 => rw [add_lie]; exact add_mem h1 h2
  | smul c _ _ h1 => rw [smul_lie]; exact R.smul_mem c h1

/-- **The commutator of two raised vectors** has no component with the factor `c`, unless its
weight is nonpositive. -/
theorem mul_lie_mem (hαβ : ¬ α + β ≤ 0) : (c : A) * ⁅a, b⁆ ∈ S := by
  refine h.lie_mem_of_words hv hC ha haα hb hbβ
    (R := (Subalgebra.toSubmodule S).comap (LinearMap.mulLeft ℂ (c : A))) fun w w' hw hw' =>
      (h.mul_lie_foldr_mem hv he hf hk hk' hκ w w').1 fun hle => hαβ fun i => ?_
  have h1 : w.count i ≤ w'.count i := by simpa using Multiset.le_iff_count.1 hle i
  have h2 := hw i
  have h3 := hw' i
  simp only [Pi.add_apply, Pi.zero_apply]
  omega

/-- **The commutator of two raised vectors of weight zero.** -/
theorem exists_lie_sub_mem (hα : α = 0) (hβ : β = 0) :
    ∃ t : ℂ, (c : A) * (⁅a, b⁆ - t • (c : A)) ∈ S := by
  have := h.lie_mem_of_words hv hC ha haα hb hbβ
    (R := Submodule.span ℂ {(c : A)} ⊔
      (Subalgebra.toSubmodule S).comap (LinearMap.mulLeft ℂ (c : A))) fun w w' hw hw' => ?_
  · obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.1 this
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hx
    exact ⟨t, by rw [← hxy, add_sub_cancel_left]; exact hy⟩
  · obtain ⟨t, ht⟩ := (h.mul_lie_foldr_mem hv he hf hk hk' hκ w w').2 (by
      rw [Multiset.ext]
      intro i
      have h2 := hw i
      have h3 := hw' i
      simp only [hα, hβ, Pi.zero_apply] at h2 h3
      simp only [Multiset.coe_count]
      omega)
    rw [h.torus w' fun i => by simpa [hβ] using hw' i, Units.inv_mul, mul_one] at ht
    rw [← add_sub_cancel (t • (c : A)) ⁅_, _⁆]
    exact Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)) ht

end TopPair

end ComparisonTheorems
