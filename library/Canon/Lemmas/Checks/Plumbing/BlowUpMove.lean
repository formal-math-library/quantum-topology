/-
Blow-ups of plumbing trees: the intersection form and the spinᶜ structures.
-/
import Canon.Lemmas.Checks.Plumbing.SpinCLabels

/-!
# The blow-up of a plumbing tree and its spinᶜ structures

A blow-up adds the form `-1` of `-ℂP²` to the intersection form of the plumbed 4-manifold, and the
blow-ups are the graphs that arise in this way from one vertex or the two ends of an edge.  For the
blow-up of an edge, with linking matrices `M` and `M'`, the spinᶜ structures of the common boundary
correspond by `[K] ↦ [(K, 0) + M' e]`, where `e` is the new vertex, and their labels by
`[ℓ] ↦ [(ℓ, 0)]`.  The two isomorphisms agree under the identification of labels with characteristic
vectors.

## Main results

* `BlowUpMove.isBlowUp_iff`: a blow-up adds the form `-1`.
* `BlowUpMove.labelEquiv`, `BlowUpMove.labelEquiv_mk_eq_mk_iff`: the relation `IsBlowUpLabel` is an
  isomorphism of the labels.
* `BlowUpMove.labelEquiv_blowUpEdge`, `BlowUpMove.labelEquiv_structureEquiv`: its formula for an
  edge, and that for the spinᶜ structures.
* `BlowUpMove.structureEquiv_characteristicVector`: the characteristic vector of a label.
-/

open Matrix Plumbing

namespace Checks.BlowUpMove

variable {s : ℕ} {Γ : Graph s} {Γ' : Graph (s + 1)}

/-- A plumbing graph is determined by its linking matrix. -/
theorem eq_of_linkingMatrix {m : ℕ} {Γ Δ : Graph m} (h : Γ.linkingMatrix = Δ.linkingMatrix) :
    Γ = Δ := by
  classical
  obtain ⟨G, a⟩ := Γ
  obtain ⟨H, b⟩ := Δ
  have hab : a = b := funext fun i ↦ by simpa [Graph.linkingMatrix] using congrFun₂ h i i
  have hGH : G = H := by
    ext i j
    rcases eq_or_ne i j with rfl | hij
    · simp
    · have := congrFun₂ h i j
      simp only [Graph.linkingMatrix, of_apply, hij, if_false] at this
      by_cases h1 : G.Adj i j <;> by_cases h2 : H.Adj i j <;> simp_all
  rw [hab, hGH]

/-- The intersection form of a graph with the linking matrix of a blow-up. -/
theorem form_of_linkingMatrix {χ : Fin s → ℤ}
    (hold : ∀ i j : Fin s,
      Γ'.linkingMatrix i.castSucc j.castSucc = Γ.linkingMatrix i j - χ i * χ j)
    (hcol : ∀ i : Fin s, Γ'.linkingMatrix i.castSucc (Fin.last s) = χ i)
    (hrow : ∀ i : Fin s, Γ'.linkingMatrix (Fin.last s) i.castSucc = χ i)
    (hnew : Γ'.linkingMatrix (Fin.last s) (Fin.last s) = -1) (x y : Fin (s + 1) → ℤ) :
    x ⬝ᵥ Γ'.linkingMatrix *ᵥ y = Fin.init x ⬝ᵥ Γ.linkingMatrix *ᵥ Fin.init y -
      (x (Fin.last s) - χ ⬝ᵥ Fin.init x) * (y (Fin.last s) - χ ⬝ᵥ Fin.init y) := by
  conv_lhs => rw [← Fin.snoc_init_self y, Graph.mulVec_snoc_int hold hcol hrow hnew]
  have h : Fin.init x ⬝ᵥ χ = χ ⬝ᵥ Fin.init x := dotProduct_comm _ _
  simp only [dotProduct, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last] at h ⊢
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
    mul_left_comm _ (y (Fin.last s) - _), ← Finset.mul_sum, Fin.init] at h ⊢
  rw [h]
  ring

/-- **A blow-up adds the form of `-ℂP²`**: if `χ` is the class of one vertex, or of the two ends of
an edge, the sphere of an old vertex `w` in the new graph is the old sphere minus `χ w` times the
exceptional sphere, so that a class `x` has the coefficient `x e - χ x` at the exceptional one. -/
theorem isBlowUp_iff : Γ.IsBlowUp Γ' ↔ ∃ χ : Fin s → ℤ,
    ((∃ v, χ = Pi.single v 1) ∨ ∃ u v, Γ.graph.Adj u v ∧ χ = Pi.single u 1 + Pi.single v 1) ∧
      ∀ x y : Fin (s + 1) → ℤ, x ⬝ᵥ Γ'.linkingMatrix *ᵥ y =
        Fin.init x ⬝ᵥ Γ.linkingMatrix *ᵥ Fin.init y -
          (x (Fin.last s) - χ ⬝ᵥ Fin.init x) * (y (Fin.last s) - χ ⬝ᵥ Fin.init y) := by
  have key {Δ Δ' : Graph (s + 1)} (h : ∀ x y : Fin (s + 1) → ℤ,
      x ⬝ᵥ Δ.linkingMatrix *ᵥ y = x ⬝ᵥ Δ'.linkingMatrix *ᵥ y) : Δ = Δ' :=
    eq_of_linkingMatrix <| by
      ext i j
      simpa using h (Pi.single i 1) (Pi.single j 1)
  refine ⟨?_, ?_⟩
  · rintro (⟨v, rfl⟩ | ⟨u, v, huv, rfl⟩)
    · obtain ⟨h1, h2, h3, h4⟩ := Graph.linkingMatrix_blowUpVertex Γ v
      exact ⟨_, Or.inl ⟨v, rfl⟩, form_of_linkingMatrix h1 h2 h3 h4⟩
    · obtain ⟨h1, h2, h3, h4⟩ := Graph.linkingMatrix_blowUpEdge Γ huv
      exact ⟨_, Or.inr ⟨u, v, huv, rfl⟩, form_of_linkingMatrix h1 h2 h3 h4⟩
  · rintro ⟨_, ⟨v, rfl⟩ | ⟨u, v, huv, rfl⟩, h⟩
    · obtain ⟨h1, h2, h3, h4⟩ := Graph.linkingMatrix_blowUpVertex Γ v
      exact Or.inl ⟨v, key fun x y ↦ (h x y).trans (form_of_linkingMatrix h1 h2 h3 h4 x y).symm⟩
    · obtain ⟨h1, h2, h3, h4⟩ := Graph.linkingMatrix_blowUpEdge Γ huv
      exact Or.inr ⟨u, v, huv,
        key fun x y ↦ (h x y).trans (form_of_linkingMatrix h1 h2 h3 h4 x y).symm⟩

/-- The class of the new vertex. -/
abbrev newVertex (s : ℕ) : Fin (s + 1) → ℤ :=
  Pi.single (Fin.last s) 1

section edge

variable {u v : Fin s} (huv : Γ.graph.Adj u v)
include huv

/-- The linking matrix of the blow-up of an edge at the new vertex. -/
theorem linkingMatrix_mulVec_newVertex : (Γ.blowUpEdge u v).linkingMatrix *ᵥ newVertex s =
    Pi.single u.castSucc 1 - newVertex s + Pi.single v.castSucc 1 := by
  obtain ⟨-, h2, -, h4⟩ := Graph.linkingMatrix_blowUpEdge Γ huv
  ext i
  refine Fin.lastCases ?_ (fun i ↦ ?_) i
  · simp [h4, (Fin.castSucc_ne_last _).symm]
  · simp [h2, Pi.single_apply, Fin.castSucc_ne_last]

/-- The weights of the blow-up of an edge. -/
theorem weight_blowUpEdge : (Γ.blowUpEdge u v).weight = (Fin.snoc Γ.weight 0 : Fin (s + 1) → ℤ) -
    (Γ.blowUpEdge u v).linkingMatrix *ᵥ newVertex s - 2 • newVertex s := by
  rw [linkingMatrix_mulVec_newVertex huv]
  ext i
  refine Fin.lastCases ?_ (fun i ↦ ?_) i
  · simp [Graph.blowUpEdge, (Fin.castSucc_ne_last _).symm]
  · have := huv.ne
    by_cases hu : i = u <;> by_cases hv : i = v <;>
      simp_all [Graph.blowUpEdge, Fin.castSucc_ne_last]

/-- The degrees of the blow-up of an edge: only the new vertex is added, with the degree `2`. -/
theorem degree_blowUpEdge : (fun w ↦ ((Γ.blowUpEdge u v).degree w : ℤ)) =
    (Fin.snoc (fun w ↦ (Γ.degree w : ℤ)) 0 : Fin (s + 1) → ℤ) + 2 • newVertex s := by
  obtain ⟨h1, h2, h3, h4⟩ := Graph.linkingMatrix_blowUpEdge Γ huv
  obtain ⟨h5, h6⟩ := Graph.degree_of_blowUp_edge huv.ne h1 h2 h3 h4
  ext i
  refine Fin.lastCases ?_ (fun i ↦ ?_) i
  · simp [h6]
  · simp [h5, Fin.castSucc_ne_last]

end edge

/-- A label of a blow-up, restricted to the old spheres. -/
noncomputable def restrict (Γ' : Graph (s + 1)) (b : Fin (s + 1) → ℤ) : Fin s → ℤ :=
  fun w ↦ b w.castSucc + Γ'.linkingMatrix w.castSucc (Fin.last s) * b (Fin.last s)

/-- The restriction of a label is a label. -/
theorem isSpinCLabel_restrict (h : Γ.IsBlowUp Γ') {b : Fin (s + 1) → ℤ} (hb : Γ'.IsSpinCLabel b) :
    Γ.IsSpinCLabel (restrict Γ' b) := by
  intro w
  obtain ⟨χ, h1, h2, h3, h4, ⟨v, rfl⟩ | ⟨u, v, huv, rfl⟩⟩ := h.exists_indicator
  · obtain ⟨hd, hdv, hde⟩ := Graph.degree_of_blowUp_leaf h1 h2 h3 h4
    have hw := hb w.castSucc
    have he := hb (Fin.last s)
    rw [hde] at he
    rcases eq_or_ne w v with rfl | hwv
    · rw [hdv] at hw
      simp only [restrict, h2, Pi.single_eq_same, Int.ModEq] at hw he ⊢
      omega
    · rw [hd w hwv] at hw
      simpa [restrict, h2, hwv] using hw
  · obtain ⟨hd, hde⟩ := Graph.degree_of_blowUp_edge huv h1 h2 h3 h4
    have hw := hb w.castSucc
    have he := hb (Fin.last s)
    rw [hde] at he
    rw [hd w] at hw
    obtain ⟨k, hk⟩ : (2 : ℤ) ∣ b (Fin.last s) := by
      rw [Int.ModEq] at he
      omega
    simp only [restrict, hk, Int.ModEq, mul_left_comm _ (2 : ℤ)] at hw ⊢
    omega

/-- Restriction is the relation `IsBlowUpLabel`. -/
theorem isBlowUpLabel_iff (h : Γ.IsBlowUp Γ') {b : Fin s → ℤ} {b' : Fin (s + 1) → ℤ}
    (hb : Γ.IsSpinCLabel b) (hb' : Γ'.IsSpinCLabel b') :
    Γ.IsBlowUpLabel Γ' b b' ↔ Γ.SameSpinCLabel b (restrict Γ' b') := by
  obtain ⟨χ, h1, h2, h3, h4, -⟩ := h.exists_indicator
  have hr : restrict Γ' b' = Fin.init b' + b' (Fin.last s) • χ := by
    ext w
    simp [restrict, h2, Fin.init, mul_comm]
  rw [hr]
  exact ⟨Graph.sameSpinCLabel_of_isBlowUpLabel h1 h2 h3 h4,
    Graph.isBlowUpLabel_of_sameSpinCLabel h1 h2 h3 h4 h hb hb'⟩

/-- Restriction carries labels of one spinᶜ structure to labels of one. -/
theorem sameSpinCLabel_restrict_iff (h : Γ.IsBlowUp Γ') {a b : Fin (s + 1) → ℤ}
    (ha : Γ'.IsSpinCLabel a) (hb : Γ'.IsSpinCLabel b) :
    Γ.SameSpinCLabel (restrict Γ' a) (restrict Γ' b) ↔ Γ'.SameSpinCLabel a b := by
  obtain ⟨χ, h1, h2, h3, h4, -⟩ := h.exists_indicator
  have hr (b : Fin (s + 1) → ℤ) : restrict Γ' b = Fin.init b + b (Fin.last s) • χ := by
    ext w
    simp [restrict, h2, Fin.init, mul_comm]
  refine ⟨fun hab ↦ Graph.sameSpinCLabel_of_restrict h1 h2 h3 h4 ha hb (by rwa [← hr, ← hr]), ?_⟩
  rintro ⟨n, hn⟩
  refine ⟨Fin.init n, funext fun w ↦ ?_⟩
  have h5 := Graph.restrict_mulVec h1 h2 h3 h4 n w
  have h6 := congrFun hn w.castSucc
  have h7 := congrFun hn (Fin.last s)
  simp only [Pi.sub_apply, Pi.smul_apply, restrict, h2, nsmul_eq_mul] at h6 h7 ⊢
  linear_combination h6 + χ w * h7 + 2 * h5

open SpinCLabels in
/-- **The isomorphism of the labels** of the spinᶜ structures of the boundary before and after a
blow-up: the inverse of restriction. -/
noncomputable def labelEquiv (h : Γ.IsBlowUp Γ') :
    Quotient (labelSetoid Γ) ≃ Quotient (labelSetoid Γ') :=
  (Equiv.ofBijective
    (Quotient.map (fun b ↦ ⟨restrict Γ' b.1, isSpinCLabel_restrict h b.2⟩)
      fun a b hab ↦ (sameSpinCLabel_restrict_iff h a.2 b.2).2 hab)
    ⟨fun x y hxy ↦ by
      induction x using Quotient.inductionOn with | h a => ?_
      induction y using Quotient.inductionOn with | h b => ?_
      exact Quotient.sound ((sameSpinCLabel_restrict_iff h a.2 b.2).1 (Quotient.exact hxy)),
    fun x ↦ by
      induction x using Quotient.inductionOn with | h b => ?_
      obtain ⟨b', hb'⟩ := h.exists_isBlowUpLabel b.2
      exact ⟨Quotient.mk _ ⟨b', hb'.2.2.1⟩,
        Quotient.sound ((isBlowUpLabel_iff h b.2 hb'.2.2.1).1 hb').symm⟩⟩).symm

open SpinCLabels in
/-- The relation `IsBlowUpLabel` is the isomorphism of the labels. -/
theorem labelEquiv_mk_eq_mk_iff (h : Γ.IsBlowUp Γ') (b : {b // Γ.IsSpinCLabel b})
    (b' : {b // Γ'.IsSpinCLabel b}) :
    labelEquiv h (Quotient.mk _ b) = Quotient.mk _ b' ↔ Γ.IsBlowUpLabel Γ' b.1 b'.1 := by
  rw [isBlowUpLabel_iff h b.2 b'.2, labelEquiv, Equiv.symm_apply_eq]
  exact Quotient.eq

section edge

open SpinCLabels

variable {u v : Fin s} (huv : Γ.graph.Adj u v)
include huv

/-- The blow-up of an edge is a blow-up. -/
theorem isBlowUp_blowUpEdge : Γ.IsBlowUp (Γ.blowUpEdge u v) :=
  Or.inr ⟨u, v, huv, rfl⟩

/-- A label stays one with the entry `0` at the new vertex of an edge. -/
theorem isSpinCLabel_snoc {b : Fin s → ℤ} (hb : Γ.IsSpinCLabel b) :
    (Γ.blowUpEdge u v).IsSpinCLabel (Fin.snoc b 0) := by
  have hd := degree_blowUpEdge huv
  intro i
  have hi := congrFun hd i
  refine Fin.lastCases (fun hi ↦ ?_) (fun i hi ↦ ?_) i hi
  · simp only [Pi.add_apply, Fin.snoc_last, Pi.smul_apply, Pi.single_eq_same] at hi
    simp [hi, Int.ModEq]
  · have := hb i
    simp_all [Fin.castSucc_ne_last]

/-- **The labels for the blow-up of an edge** correspond by `[ℓ] ↦ [(ℓ, 0)]`. -/
theorem labelEquiv_blowUpEdge (b : {b // Γ.IsSpinCLabel b}) :
    labelEquiv (isBlowUp_blowUpEdge huv) (Quotient.mk _ b) =
      Quotient.mk _ ⟨Fin.snoc b.1 0, isSpinCLabel_snoc huv b.2⟩ := by
  rw [labelEquiv_mk_eq_mk_iff,
    isBlowUpLabel_iff (isBlowUp_blowUpEdge huv) b.2 (isSpinCLabel_snoc huv b.2)]
  exact ⟨0, by ext; simp [restrict]⟩

/-- The vector `(K, 0) + M' e` is characteristic for the blow-up of an edge. -/
theorem isCharacteristic_snoc {K : Fin s → ℤ} (hK : IsCharacteristic Γ K) :
    IsCharacteristic (Γ.blowUpEdge u v)
      (Fin.snoc K 0 + (Γ.blowUpEdge u v).linkingMatrix *ᵥ newVertex s) := by
  rw [isCharacteristic_iff] at hK ⊢
  intro i
  rw [weight_blowUpEdge huv]
  refine Fin.lastCases ?_ (fun i ↦ ?_) i
  · simp [Int.ModEq]
  · have := hK i
    simp [Int.ModEq, Fin.castSucc_ne_last] at this ⊢
    omega

/-- The sums of the rows of the linking matrix, which are the weights plus the degrees. -/
theorem linkingMatrix_mulVec_one_blowUpEdge : (Γ.blowUpEdge u v).linkingMatrix *ᵥ 1 =
    (Fin.snoc (Γ.linkingMatrix *ᵥ 1) 0 : Fin (s + 1) → ℤ) -
      (Γ.blowUpEdge u v).linkingMatrix *ᵥ newVertex s := by
  ext i
  have hd : ((Γ.blowUpEdge u v).degree i : ℤ) = _ := congrFun (degree_blowUpEdge huv) i
  rw [linkingMatrix_mulVec_one, hd, weight_blowUpEdge huv]
  refine Fin.lastCases ?_ (fun i ↦ ?_) i
  · simp
  · simp [linkingMatrix_mulVec_one, Fin.castSucc_ne_last]
    ring

/-- **The spinᶜ structures for the blow-up of an edge** correspond by `[K] ↦ [(K, 0) + M' e]`, and
this is the isomorphism of the labels. -/
theorem labelEquiv_structureEquiv (K : {K // IsCharacteristic Γ K}) :
    labelEquiv (isBlowUp_blowUpEdge huv) (structureEquiv Γ (Quotient.mk _ K)) =
      structureEquiv (Γ.blowUpEdge u v) (Quotient.mk _ ⟨_, isCharacteristic_snoc huv K.2⟩) := by
  refine (labelEquiv_blowUpEdge huv ⟨K.1 - Γ.linkingMatrix *ᵥ 1, _⟩).trans
    (Quotient.sound ⟨newVertex s, ?_⟩)
  change (Fin.snoc K.1 0 : Fin (s + 1) → ℤ) + _ - _ -
    (Fin.snoc (K.1 - Γ.linkingMatrix *ᵥ 1) 0 : Fin (s + 1) → ℤ) = _
  have hsub : (Fin.snoc (K.1 - Γ.linkingMatrix *ᵥ 1) 0 : Fin (s + 1) → ℤ) =
      Fin.snoc K.1 0 - Fin.snoc (Γ.linkingMatrix *ᵥ 1) 0 := by
    ext i
    refine Fin.lastCases ?_ (fun i ↦ ?_) i <;> simp
  rw [linkingMatrix_mulVec_one_blowUpEdge huv, hsub]
  abel

end edge

open SpinCLabels in
/-- **The characteristic vector of a label** is the one that the identification of the spinᶜ
structures with the labels, `[K] ↦ [K - M (1, …, 1)]`, takes to it. -/
theorem structureEquiv_characteristicVector (b : {b // Γ.IsSpinCLabel b}) :
    structureEquiv Γ (Quotient.mk _ ⟨Γ.characteristicVector b.1, (isSpinCLabel_sub_iff Γ _).1 <| by
      simpa [Graph.characteristicVector] using b.2⟩) = Quotient.mk _ b :=
  congrArg (Quotient.mk _) (Subtype.ext (add_sub_cancel_right _ _))

/-- The weights are the characteristic vector of the label with the degrees, taken with the sign
`-1`. -/
theorem characteristicVector_neg_degree :
    Γ.characteristicVector (fun v ↦ -(Γ.degree v : ℤ)) = Γ.weight := by
  ext v
  simp [Graph.characteristicVector, SpinCLabels.linkingMatrix_mulVec_one]

end Checks.BlowUpMove
