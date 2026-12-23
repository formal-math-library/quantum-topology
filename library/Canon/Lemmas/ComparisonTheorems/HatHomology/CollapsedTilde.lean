/-
Lemmas only: the tilde complex of a grid diagram of a link in the total Alexander grading.
-/
import Canon.KnotFloer.HatHomology
import Canon.Lemmas.Grid.SignedTensorV
import Canon.Lemmas.Grid.TileSurface.TildeTop
import Canon.Lemmas.Grid.TotalAlexander

/-!
# The tilde complex of a link in the total Alexander grading

The empty rectangles of a grid diagram that contain no decoration span the tilde complex of its
link.  In one Maslov grading and one total Alexander grading its homology is the sum, over the sets
of columns that are not chosen, of combinatorial hat knot Floer homology groups, moved up by the
size of the set.

## Main definitions

* `ComparisonTheorems.HatHomology.tildeGroup`: the homology of the tilde complex.
* `ComparisonTheorems.HatHomology.hatGroup`: the hat groups, with integral gradings.

## Main results

* `ComparisonTheorems.HatHomology.nonempty_directSum_supportedHomology_addEquiv`: a complex whose
  differential keeps a function is the sum over its values.
* `ComparisonTheorems.HatHomology.nonempty_tildeGroup_addEquiv_pi`: tilde groups as sums of hat groups.
-/

open Finsupp Grid Grid.Diagram
open scoped DirectSum

noncomputable section

namespace ComparisonTheorems.HatHomology

section Split

variable {α k : Type*} [CommRing k] {D : (α →₀ k) →ₗ[k] (α →₀ k)} {κ : Type*} {f : α → κ}

/-- A differential that keeps a function commutes with the projections to its values. -/
theorem supportedPart_comm (hD : ∀ x, D (single x 1) ∈ supported k k {y | f y = f x}) (v : κ)
    (w : α →₀ k) : supportedPart {x | f x = v} (D w) = D (supportedPart {x | f x = v} w) := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single x r =>
    rw [show single x r = r • single x (1 : k) by simp]
    simp only [map_smul]
    congr 1
    by_cases hx : f x = v
    · subst hx
      rw [supportedPart_eq_self (hD x), supportedPart_eq_self
        (single_mem_supported k (1 : k) (show x ∈ {y | f y = f x} from rfl))]
    · have h : Disjoint {y | f y = v} {y | f y = f x} :=
        Set.disjoint_left.2 fun y hy hy' => hx (hy'.symm.trans hy)
      rw [supportedPart_eq_zero h (hD x), supportedPart_eq_zero h
        (single_mem_supported k (1 : k) (show x ∈ {y | f y = f x} from rfl)), map_zero]

/-- The part of a vector on the elements where a function has one value stays in a set. -/
theorem supportedPart_mem_of_mem {s : Set α} {w : α →₀ k} (hw : w ∈ supported k k s) (v : κ) :
    supportedPart {x | f x = v} w ∈ supported k k {x | x ∈ s ∧ f x = v} := by
  classical
  intro x hx
  rw [Finset.mem_coe, mem_support_iff, supportedPart_apply] at hx
  by_cases h : x ∈ {x | f x = v}
  · rw [filter_apply_pos _ _ h] at hx
    exact ⟨hw (mem_support_iff.2 hx), h⟩
  · exact absurd (filter_apply_neg _ _ h) hx

/-- **The sum over the values of a function.**  If the differential keeps the function `f` and all
values of `f` on `s` are among the `φ i`, the homology of `s` is the sum of those of the parts of
`s` where `f` is `φ i`. -/
theorem nonempty_directSum_supportedHomology_addEquiv [Finite α]
    (hD : ∀ x, D (single x 1) ∈ supported k k {y | f y = f x}) {ι : Type*} {φ : ι → κ}
    (hφ : Function.Injective φ) {s : Set α} (hs : ∀ x ∈ s, f x ∈ Set.range φ) (t : Set α) :
    Nonempty ((⨁ i, supportedHomology D {x | x ∈ s ∧ f x = φ i} {x | x ∈ t ∧ f x = φ i}) ≃+
      supportedHomology D s t) := by
  classical
  have := Fintype.ofFinite α
  have hsub : ∀ i, supported k k {x | x ∈ s ∧ f x = φ i} ≤ supported k k s :=
    fun i => supported_mono fun x hx => hx.1
  let ψ : ∀ i, supportedHomology D {x | x ∈ s ∧ f x = φ i} {x | x ∈ t ∧ f x = φ i} →+
      supportedHomology D s t := fun i =>
    (Submodule.mapQ _ _ (Submodule.inclusion (inf_le_inf_left _ (hsub i))) fun z hz => by
      rw [Submodule.mem_comap, Submodule.mem_map] at hz
      obtain ⟨w, hw, hwz⟩ := hz
      rw [Submodule.mem_comap, Submodule.mem_comap, Submodule.mem_map]
      exact ⟨w, supported_mono (fun x hx => hx.1) hw, hwz⟩).toAddMonoidHom
  let F : (⨁ i, supportedHomology D {x | x ∈ s ∧ f x = φ i} {x | x ∈ t ∧ f x = φ i}) →+
      supportedHomology D s t := DirectSum.toAddMonoid ψ
  refine ⟨AddEquiv.ofBijective F ⟨(injective_iff_map_eq_zero F).2 fun u hu => ?_, fun y => ?_⟩⟩
  · choose z hz using fun i => Submodule.Quotient.mk_surjective _ (u i)
    have hu' : F u = Submodule.Quotient.mk
        (∑ i ∈ DFinsupp.support u, ⟨(z i : α →₀ k), (inf_le_inf_left _ (hsub i)) (z i).2⟩) := by
      conv_lhs => rw [← DirectSum.sum_support_of u]
      rw [← Submodule.mkQ_apply, map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [F, DirectSum.toAddMonoid_of]
      rw [← hz i]
      rfl
    rw [hu', supportedHomology_mk_eq_zero, AddSubmonoidClass.coe_finsetSum] at hu
    obtain ⟨w, hw, hwu⟩ := hu
    refine DFinsupp.ext fun i => ?_
    by_cases hi : i ∈ DFinsupp.support u
    · rw [← hz i]
      refine (supportedHomology_mk_eq_zero _).2
        ⟨supportedPart {x | f x = φ i} w, supportedPart_mem_of_mem hw _, ?_⟩
      rw [← supportedPart_comm hD, hwu, map_sum, Finset.sum_eq_single i]
      · exact supportedPart_eq_self (supported_mono (fun x hx => hx.2) (z i).2.2)
      · intro j _ hj
        exact supportedPart_eq_zero (Set.disjoint_left.2 fun x hx hx' =>
          hj (hφ (hx'.2.symm.trans hx))) (z j).2.2
      · exact fun h => absurd hi h
    · exact DFinsupp.notMem_support_iff.1 hi
  · obtain ⟨⟨v, hv₁, hv₂⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    have hcyc : ∀ c, D (supportedPart {x | f x = c} v) = 0 := fun c => by
      rw [← supportedPart_comm hD, LinearMap.mem_ker.1 hv₁, map_zero]
    have hmem : ∀ c, supportedPart {x | f x = c} v ∈ LinearMap.ker D ⊓ supported k k s := fun c =>
      ⟨hcyc c, supported_mono (fun x hx => hx.1) (supportedPart_mem_of_mem hv₂ c)⟩
    have hsum : ∑ c ∈ Finset.univ.image f,
        (⟨_, hmem c⟩ : ↥(LinearMap.ker D ⊓ supported k k s)) = ⟨v, hv₁, hv₂⟩ := by
      refine Subtype.ext ?_
      rw [AddSubmonoidClass.coe_finsetSum]
      ext x
      rw [Finsupp.finsetSum_apply, Finset.sum_eq_single (f x)]
      · simp [supportedPart_apply]
      · intro c _ hc
        simp [supportedPart_apply, hc.symm]
      · exact fun h => absurd (Finset.mem_image_of_mem f (Finset.mem_univ x)) h
    rw [← hsum, ← AddMonoidHom.mem_range, ← Submodule.mkQ_apply, map_sum]
    refine AddSubgroup.sum_mem _ fun c _ => ?_
    by_cases hc : c ∈ Set.range φ
    · obtain ⟨i, rfl⟩ := hc
      refine ⟨DirectSum.of _ i (Submodule.Quotient.mk
        ⟨_, hcyc (φ i), supportedPart_mem_of_mem hv₂ (φ i)⟩), ?_⟩
      simp only [F, DirectSum.toAddMonoid_of]
      rfl
    · have h0 : supportedPart {x | f x = c} v = 0 :=
        supportedPart_eq_zero (Set.disjoint_left.2 fun x (hx : f x = c) hxs =>
          hc (hx ▸ hs x hxs)) hv₂
      convert AddSubgroup.zero_mem _
      exact (supportedHomology_mk_eq_zero _).2 ⟨0, Submodule.zero_mem _, by simp [h0]⟩

end Split

/-- **A finite product of sums is a sum of products.** -/
theorem nonempty_directSum_pi_addEquiv {ι τ : Type*} [Finite τ] (A : ι → τ → Type*)
    [∀ i t, AddCommGroup (A i t)] : Nonempty ((⨁ i, ∀ t, A i t) ≃+ ∀ t, ⨁ i, A i t) := by
  classical
  have := Fintype.ofFinite τ
  exact ⟨((DFinsupp.mapRange.addEquiv fun i => (DirectSum.addEquivProd (A i)).symm).trans
    ((DirectSum.sigmaCurryEquiv (α := fun _ : ι => τ) (δ := A)).symm.trans
      ((DirectSum.equivCongrLeft (β := fun p : Σ _ : ι, τ => A p.1 p.2)
        ((Equiv.sigmaEquivProd ι τ).trans ((Equiv.prodComm ι τ).trans
          (Equiv.sigmaEquivProd τ ι).symm))).trans
        (DirectSum.sigmaCurryEquiv (α := fun _ : τ => ι) (δ := fun t i => A i t))))).trans
          (DirectSum.addEquivProd _)⟩

variable {n : ℕ} (G : Diagram n) (S : SignAssignment n)
  (u : {u : G.Component → Fin n // ∀ c, G.comp (u c) = c})

/-- The homology of the tilde complex of `G`, spanned by the empty rectangles that contain no
decoration, in the pair `b` of a Maslov grading and a total Alexander grading. -/
abbrev tildeGroup (b : ℤ × ℤ) : Type :=
  supportedHomology (avoidingBoundary ℤ S.sign G.markCells)
    {x | (G.maslov x, G.totalAlexander x) = b} {x | (G.maslov x, G.totalAlexander x) = b + (1, 0)}

/-- The combinatorial hat knot Floer homology of the link of `G` in the pair `b` of the Maslov
grading, counted from `(l - 1) / 2`, and the Alexander grading. -/
abbrev hatGroup (b : ℤ × ℤ) : Type :=
  KnotFloer.hatHomology G S u (b.1 + ((Fintype.card G.Component : ℚ) - 1) / 2) b.2

/-- The hat group of a pair is the sum of the hat link groups over the multi-gradings. -/
theorem nonempty_hatGroup_addEquiv_directSum (b : ℤ × ℤ) :
    Nonempty (hatGroup G S u b ≃+ ⨁ s : {s : G.Component → ℚ // ∑ c, s c = (b.2 : ℚ)},
      G.gridHomology ℤ S.sign (Finset.univ.image u.1) b.1 s.1) := by
  let e : {p : ℤ × (G.Component → ℚ) // (p.1 : ℚ) + ((Fintype.card G.Component : ℚ) - 1) / 2 =
      b.1 + ((Fintype.card G.Component : ℚ) - 1) / 2 ∧ ∑ c, p.2 c = (b.2 : ℚ)} ≃
        {s : G.Component → ℚ // ∑ c, s c = (b.2 : ℚ)} :=
    { toFun := fun p => ⟨p.1.2, p.2.2⟩
      invFun := fun s => ⟨(b.1, s.1), rfl, s.2⟩
      left_inv := fun p => Subtype.ext (Prod.ext (by
        have h := p.2.1
        rw [add_left_inj, Int.cast_inj] at h
        exact h.symm) rfl)
      right_inv := fun _ => rfl }
  exact ⟨DirectSum.equivCongrLeft e⟩

/-- **Tilde groups in the total Alexander grading.**  The homology of the tilde complex in one pair
of gradings is the product, over the sets of columns that are not chosen, of hat groups moved up
along the diagonal by the size of the set. -/
theorem nonempty_tildeGroup_addEquiv_pi (b : ℤ × ℤ) :
    Nonempty (tildeGroup G S b ≃+ ∀ T : {T : Finset (Fin n) // T ⊆ (Finset.univ.image u.1)ᶜ},
      hatGroup G S u (b + ((T.1.card : ℤ), (T.1.card : ℤ)))) := by
  classical
  have hQ := G.containsMarks_markCells
  have hS := S.isSignFunction ℤ
  have hD : ∀ x, avoidingBoundary ℤ S.sign G.markCells (single x 1) ∈
      supported ℤ ℤ {y | G.alexander y = G.alexander x} := fun x => by
    rw [avoidingBoundary_single]
    refine Submodule.sum_mem _ fun r hr => single_mem_supported ℤ _ ?_
    obtain ⟨rfl, h⟩ := (Finset.mem_filter.1 hr).2
    exact (hQ.grading_tgt r h).2
  obtain ⟨e₁⟩ := nonempty_directSum_supportedHomology_addEquiv hD
    (φ := fun s : {s : G.Component → ℚ // ∑ c, s c = (b.2 : ℚ)} => s.1) Subtype.val_injective
    (s := {x | (G.maslov x, G.totalAlexander x) = b}) (fun x hx =>
      ⟨⟨G.alexander x, by
        rw [← G.totalAlexander_cast, Int.cast_inj]
        exact congrArg Prod.snd hx⟩, rfl⟩)
    {x | (G.maslov x, G.totalAlexander x) = b + (1, 0)}
  have hpart : ∀ (s : {s : G.Component → ℚ // ∑ c, s c = (b.2 : ℚ)}) (d : ℤ),
      {x | x ∈ {x | (G.maslov x, G.totalAlexander x) = (d, b.2)} ∧ G.alexander x = s.1} =
        G.degreePart {x | G.alexander x = s.1} d := fun s d => by
    ext x
    constructor
    · rintro ⟨h, h'⟩
      exact ⟨h', congrArg Prod.fst h⟩
    · rintro ⟨h, h'⟩
      refine ⟨Prod.ext h' (Int.cast_injective (α := ℚ) ?_), h⟩
      rw [G.totalAlexander_cast, show G.alexander x = s.1 from h, s.2]
  have e₂ : ∀ s : {s : G.Component → ℚ // ∑ c, s c = (b.2 : ℚ)},
      Nonempty (supportedHomology (avoidingBoundary ℤ S.sign G.markCells)
        {x | x ∈ {x | (G.maslov x, G.totalAlexander x) = b} ∧ G.alexander x = s.1}
        {x | x ∈ {x | (G.maslov x, G.totalAlexander x) = b + (1, 0)} ∧ G.alexander x = s.1} ≃+
      ∀ T : {T : Finset (Fin n) // T ⊆ (Finset.univ.image u.1)ᶜ},
        G.gridHomology ℤ S.sign (Finset.univ.image u.1) (b.1 + T.1.card)
          (s.1 + ∑ i ∈ T.1, Pi.single (G.comp i) 1)) := fun s => by
    obtain ⟨f₁⟩ := G.nonempty_avoidingHomology_markCells_equiv hS b.1 s.1
    obtain ⟨f₂⟩ := G.nonempty_gridHomology_univ_equiv_pi_subsets_of_isSignFunction ℤ hS u.1 u.2
      b.1 s.1
    have h := hpart s b.1
    have h' := hpart s (b.1 + 1)
    rw [show b + (1, 0) = (b.1 + 1, b.2) by ext <;> simp, h, h']
    exact ⟨(f₁.trans f₂).toAddEquiv⟩
  obtain ⟨e₃⟩ := nonempty_directSum_pi_addEquiv
    fun (s : {s : G.Component → ℚ // ∑ c, s c = (b.2 : ℚ)})
      (T : {T : Finset (Fin n) // T ⊆ (Finset.univ.image u.1)ᶜ}) =>
        (G.gridHomology ℤ S.sign (Finset.univ.image u.1) (b.1 + T.1.card)
          (s.1 + ∑ i ∈ T.1, Pi.single (G.comp i) 1) : Type)
  have e₄ : ∀ T : {T : Finset (Fin n) // T ⊆ (Finset.univ.image u.1)ᶜ},
      Nonempty ((⨁ s : {s : G.Component → ℚ // ∑ c, s c = (b.2 : ℚ)},
        G.gridHomology ℤ S.sign (Finset.univ.image u.1) (b.1 + T.1.card)
          (s.1 + ∑ i ∈ T.1, Pi.single (G.comp i) 1)) ≃+
        hatGroup G S u (b + ((T.1.card : ℤ), (T.1.card : ℤ)))) := fun T => by
    obtain ⟨f⟩ := nonempty_hatGroup_addEquiv_directSum G S u (b + ((T.1.card : ℤ), (T.1.card : ℤ)))
    have hT : ∑ c, (∑ i ∈ T.1, Pi.single (G.comp i) (1 : ℚ) : G.Component → ℚ) c = T.1.card := by
      simp only [Finset.sum_apply]
      rw [Finset.sum_comm]
      simp
    let g : {s : G.Component → ℚ // ∑ c, s c = ((b + ((T.1.card : ℤ), (T.1.card : ℤ))).2 : ℚ)} ≃
        {s : G.Component → ℚ // ∑ c, s c = (b.2 : ℚ)} :=
      { toFun := fun s => ⟨s.1 - ∑ i ∈ T.1, Pi.single (G.comp i) 1, by
          simp only [Pi.sub_apply, Finset.sum_sub_distrib, hT, s.2]
          simp⟩
        invFun := fun s => ⟨s.1 + ∑ i ∈ T.1, Pi.single (G.comp i) 1, by
          simp only [Pi.add_apply, Finset.sum_add_distrib, hT, s.2]
          simp⟩
        left_inv := fun s => Subtype.ext (sub_add_cancel _ _)
        right_inv := fun s => Subtype.ext (add_sub_cancel_right _ _) }
    exact ⟨(f.trans (DirectSum.equivCongrLeft g)).symm⟩
  exact ⟨e₁.symm.trans ((DFinsupp.mapRange.addEquiv fun s => (e₂ s).some).trans
    (e₃.trans (AddEquiv.piCongrRight fun T => (e₄ T).some)))⟩

end ComparisonTheorems.HatHomology

end
