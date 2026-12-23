/-
The labelled sums along signed bistellar moves.
-/
import Canon.Bridge.Proofs.DouglasReutter.Locality.Relabel
import Canon.Bridge.Proofs.DouglasReutter.Pachner.Step
import Canon.Lemmas.SimplicialComplex.Pachner.SphereFaces

/-!
# Signed moves keep the sums

A bistellar move exchanges the two halves of the boundary of a 5-simplex.  A reordering takes its
six vertices to the order of one of the three local identities with the sign of that identity,
and there the local identity says that the sums before and after the move agree.

* `DouglasReutter.Locality.HasLocalIdentities`: the identities of the three moves.
* `DouglasReutter.Locality.complexSum_eq_of_halves`: two halves with opposite signs.
* `DouglasReutter.Locality.complexSum_eq_of_signedMove`: one signed move.
* `DouglasReutter.Locality.complexSum_eq_of_transGen`: chains of them.
-/

open Canon Canon.Pachner DouglasReutter.SingularPachner

namespace DouglasReutter.Locality

section Sets

variable {V : Type*} [LinearOrder V] {F F' : Finset (Finset V)} {S : Finset V}

/-- The faces as a set. -/
theorem coe_facesOf (F : Finset (Finset V)) (S : Finset V) :
    (facesOf F S : Set (Finset V)) = withPoints F S := by
  ext t
  rw [Finset.mem_coe, mem_facesOf]
  rfl

/-- A move of 4-simplices changes the faces only at the two halves. -/
theorem facesOf_eq_union_interiorFaces {A B : Finset V} (hF : IsPseudoFacets F)
    (h : CanMove F A B) (hA : 2 ≤ A.card) (hS : ∀ z ∈ S, ∀ f ∈ Bistellar.flip F A B, z ∉ f) :
    facesOf F S = (facesOf F S).filter (¬A ⊆ ·) ∪ interiorFaces A B ∧
      facesOf (Bistellar.flip F A B) S = (facesOf F S).filter (¬A ⊆ ·) ∪ interiorFaces B A ∧
      (∀ s ∈ (facesOf F S).filter (¬A ⊆ ·), ∀ t ⊆ s, ¬A ⊆ t ∧ ¬B ⊆ t) ∧
      boundaryFaces A B ⊆ (facesOf F S).filter (¬A ⊆ ·) := by
  classical
  obtain ⟨hex, hadm, hflip⟩ := exchange_withPoints hF h hA hS
  have hK : _root_.Pachner.IsFiniteComplex (withPoints F S) := by
    refine ⟨Or.inl (Or.inl rfl), fun {s t} hs hts => ?_, F.biUnion id ∪ S, ?_⟩
    · rcases hs with (rfl | ⟨f, hf, hsf⟩) | ⟨z, hz, rfl⟩
      · exact Or.inl (Or.inl (Finset.subset_empty.1 hts))
      · exact Or.inl (Or.inr ⟨f, hf, hts.trans hsf⟩)
      · exact (Finset.subset_singleton_iff.1 hts).elim (fun e => Or.inl (Or.inl e))
          fun e => Or.inr ⟨z, hz, e.symm⟩
    · rintro t ((rfl | ⟨f, hf, htf⟩) | ⟨z, hz, rfl⟩)
      · exact Finset.empty_subset _
      · exact htf.trans ((Finset.subset_biUnion_of_mem id hf).trans Finset.subset_union_left)
      · exact Finset.singleton_subset_iff.2 (Finset.mem_union_right _ hz)
  have hmem : ∀ (G : Finset (Finset V)) t, t ∈ facesOf G S ↔ t ∈ withPoints G S := fun G t => by
    rw [← coe_facesOf, Finset.mem_coe]
  have key : ∀ {X Y : Finset V}, Disjoint X Y → ∀ t,
      t ∈ interiorFaces X Y ↔ X ⊆ t ∧ t \ X ⊂ Y := by
    intro X Y hXY t
    simp only [interiorFaces, Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨ht, hX, hY⟩
      refine ⟨hX, fun x hx => (Finset.mem_union.1 (ht (Finset.mem_sdiff.1 hx).1)).resolve_left
        (Finset.mem_sdiff.1 hx).2, fun hs => hY (hs.trans Finset.sdiff_subset)⟩
    · rintro ⟨hX, hs, hn⟩
      refine ⟨fun x hx => ?_, hX, fun hY => hn fun x hx => Finset.mem_sdiff.2
        ⟨hY hx, Finset.disjoint_right.1 hXY hx⟩⟩
      by_cases hxX : x ∈ X
      · exact Finset.mem_union_left _ hxX
      · exact Finset.mem_union_right _ (hs (Finset.mem_sdiff.2 ⟨hx, hxX⟩))
  refine ⟨?_, ?_, fun s hs t hts => ?_, fun s hs => ?_⟩
  · ext t
    rw [Finset.mem_union, Finset.mem_filter, key hex.disjoint, hmem]
    by_cases hAt : A ⊆ t
    · simp [hAt, hadm.mem_iff_of_subset hex hK hAt]
    · simp [hAt]
  · ext t
    rw [hmem, hflip, hadm.mem_exchange_iff hex hK]
    rw [Finset.mem_union, Finset.mem_filter, key hex.disjoint.symm, hmem]
  · obtain ⟨hs, hAs⟩ := Finset.mem_filter.1 hs
    exact ⟨fun hAt => hAs (hAt.trans hts),
      fun hBt => hex.not_subset hK ((hmem F s).1 hs) (hBt.trans hts)⟩
  · simp only [boundaryFaces, Finset.mem_filter, Finset.mem_powerset] at hs
    obtain ⟨b, hb, hbs⟩ := Finset.not_subset.1 hs.2.2
    refine Finset.mem_filter.2 ⟨mem_facesOf.2 (Or.inl (Or.inr ⟨_, h.mem b hb, ?_⟩)), hs.2.1⟩
    exact fun x hx => Finset.mem_erase.2 ⟨fun e => hbs (e ▸ hx), hs.1 hx⟩

end Sets

open CategoryTheory Bicategory SemistrictMonoidal

universe w' w v u

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]
  [∀ a b : B, Preadditive (a ⟶ b)] {M : SemistrictMonoidal B} {ω : Palette M}
  {k : Type w'} [Field k] [∀ a b : B, Linear k (a ⟶ b)] [IsAlgClosed k]
  (h : M.IsPrefusion k) {P : M.PlanarPivotal} (S' : Pivotal P)

/-- The local identities of the (3,3), (2,4) and (1,5) moves in the standard orders. -/
structure HasLocalIdentities : Prop where
  /-- The identity of the (3,3) move. -/
  threeThree : IsLocalIdentity h S' {1, 3, 5}
  /-- The identity of the (2,4) move. -/
  twoFour : IsLocalIdentity h S' {0, 1, 3, 5}
  /-- The identity of the (1,5) move. -/
  oneFive : IsLocalIdentity h S' {0, 1, 2, 3, 5}

/-- **Opposite halves of the boundary of a 5-simplex have the same sum**, in any order of the
vertices. -/
theorem complexSum_eq_of_halves (hI : HasLocalIdentities h S')
    (hT : IsTranspositionInvariant h S') {R : Choice ω ℕ} (hR : R.IsComplete)
    {F₁ F₂ : Finset (Finset ℕ)} {σ₁ σ₂ : Finset ℕ → ℤˣ} {S : Finset ℕ} {A Q : Finset ℕ}
    {C : Finset (Finset ℕ)} (h₁ : IsClosedSigned F₁ σ₁) (h₂ : IsClosedSigned F₂ σ₂)
    (hd : Disjoint A Q) (hA : 3 ≤ A.card) (hQ : 0 < Q.card) (h6 : A.card + Q.card = 6)
    (hK₁ : facesOf F₁ S = C ∪ interiorFaces A Q) (hK₂ : facesOf F₂ S = C ∪ interiorFaces Q A)
    (hC : ∀ s ∈ C, ∀ t ⊆ s, ¬A ⊆ t ∧ ¬Q ⊆ t) (hb : boundaryFaces A Q ⊆ C) {c : ℤˣ}
    (hσ₁ : ∀ b ∈ Q, σ₁ ((A ∪ Q).erase b) = c * (-1) ^ position (A ∪ Q) b)
    (hσ₂ : ∀ a ∈ A, σ₂ ((A ∪ Q).erase a) = -(c * (-1) ^ position (A ∪ Q) a))
    (hC5 : ∀ s ∈ C, s.card = 5 → σ₁ s = σ₂ s) (f₀ : Finset ℕ → Label ω k) :
    complexSum h S' R σ₁ (facesOf F₁ S) f₀ = complexSum h S' R σ₂ (facesOf F₂ S) f₀ := by
  classical
  -- the standard pattern of the move
  obtain ⟨A₀, hA₀c, hA₀⟩ : ∃ A₀ : Finset (Fin 6), A₀.card = A.card ∧
      IsLocalIdentity h S' A₀ := by
    obtain h3 | h4 | h5 : A.card = 3 ∨ A.card = 4 ∨ A.card = 5 := by omega
    exacts [⟨{1, 3, 5}, by rw [h3]; rfl, hI.threeThree⟩, ⟨{0, 1, 3, 5}, by rw [h4]; rfl, hI.twoFour⟩,
      ⟨{0, 1, 2, 3, 5}, by rw [h5]; rfl, hI.oneFive⟩]
  -- a listing of the six vertices in the standard positions, of sign `c`
  obtain ⟨γ, hγ, hγA, hγQ, hγc⟩ : ∃ γ : Fin 6 → ℕ, Function.Injective γ ∧ A₀.image γ = A ∧
      A₀ᶜ.image γ = Q ∧ tupleSign γ = c := by
    obtain ⟨e₁⟩ : Nonempty (A₀ ≃ A) := ⟨Finset.equivOfCardEq hA₀c⟩
    obtain ⟨e₂⟩ : Nonempty (↥A₀ᶜ ≃ Q) :=
      ⟨Finset.equivOfCardEq (by rw [Finset.card_compl, Fintype.card_fin]; omega)⟩
    let γ : Fin 6 → ℕ := fun i =>
      if hi : i ∈ A₀ then (e₁ ⟨i, hi⟩).1 else (e₂ ⟨i, Finset.mem_compl.2 hi⟩).1
    have hγ : Function.Injective γ := by
      intro i j hij
      simp only [γ] at hij
      split_ifs at hij with hi hj hj
      · exact congrArg Subtype.val (e₁.injective (Subtype.ext hij))
      · exact absurd (hij ▸ (e₂ _).2) (Finset.disjoint_left.1 hd (e₁ ⟨i, hi⟩).2)
      · exact absurd (hij.symm ▸ (e₂ _).2) (Finset.disjoint_left.1 hd (e₁ ⟨j, hj⟩).2)
      · exact congrArg Subtype.val (e₂.injective (Subtype.ext hij))
    have hγA : A₀.image γ = A := by
      refine Finset.eq_of_subset_of_card_le (fun x hx => ?_)
        (by rw [Finset.card_image_of_injective _ hγ, hA₀c])
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
      simp only [γ, dif_pos hi]
      exact (e₁ _).2
    have hγQ : A₀ᶜ.image γ = Q := by
      refine Finset.eq_of_subset_of_card_le (fun x hx => ?_)
        (by rw [Finset.card_image_of_injective _ hγ, Finset.card_compl, Fintype.card_fin]; omega)
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
      simp only [γ, dif_neg (Finset.mem_compl.1 hi)]
      exact (e₂ _).2
    by_cases hc : tupleSign γ = c
    · exact ⟨γ, hγ, hγA, hγQ, hc⟩
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (show 1 < A₀.card by omega)
    refine ⟨γ ∘ Equiv.swap a b, hγ.comp (Equiv.injective _), ?_, ?_, ?_⟩
    · rw [← Finset.image_image]
      refine (congrArg (Finset.image γ) (Finset.eq_of_subset_of_card_le (fun x hx => ?_)
        (Finset.card_image_of_injective _ (Equiv.injective _)).ge)).trans hγA
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
      rw [Equiv.swap_apply_def]
      split_ifs <;> assumption
    · rw [← Finset.image_image]
      refine (congrArg (Finset.image γ) ?_).trans hγQ
      refine (Finset.image_congr fun x hx => ?_).trans Finset.image_id
      exact Equiv.swap_apply_of_ne_of_ne (fun e => Finset.mem_compl.1 hx (e ▸ ha))
        fun e => Finset.mem_compl.1 hx (e ▸ hb)
    · rw [tupleSign_comp hγ, Equiv.Perm.sign_swap hab]
      exact (by decide : ∀ x y : ℤˣ, x ≠ y → -1 * x = y) _ _ hc
  -- reorder the vertices to the positions
  obtain ⟨π, hπ, hπγ⟩ := exists_isReorderable_eqOn h S' hT (T := (Finset.univ : Finset (Fin 6)))
    hγ.injOn Fin.val_injective.injOn
  have hπγ' : π ∘ γ = Fin.val := funext fun i => hπγ i (Finset.mem_univ i)
  have hW : A ∪ Q = Finset.univ.image γ := by
    rw [← hγA, ← hγQ, ← Finset.image_union, Finset.union_compl]
  have himg : ∀ X : Finset (Fin 6), X.image Fin.val = (X.image γ).image π := fun X => by
    rw [Finset.image_image, hπγ']
  have hsign : permSign π (A ∪ Q) = c := by
    have e := permSign_comp (g := π) (f := γ) (s := (Finset.univ : Finset (Fin 6)))
      π.injective.injOn hγ.injOn
    rw [hπγ', permSign_of_strictMonoOn (Fin.val_strictMono.strictMonoOn _), ← hW,
      permSign_eq γ (Finset.card_fin 6)] at e
    rw [show (Finset.univ : Finset (Fin 6)).orderEmbOfFin (Finset.card_fin 6) = RelEmbedding.refl _
      from (Finset.orderEmbOfFin_unique' _ fun _ => Finset.mem_univ _).symm] at e
    rw [← hγc]
    exact (by decide : ∀ x y : ℤˣ, 1 = x * y → x = y) _ _ e
  have hpos : ∀ i : Fin 6, position ((A ∪ Q).image π) (π (γ i)) = i := fun i => by
    rw [hW, ← himg, show π (γ i) = (i : ℕ) from congrFun hπγ' i, position, Finset.filter_image,
      Finset.card_image_of_injective _ Fin.val_injective]
    simp only [Fin.val_fin_lt, Finset.filter_gt_eq_Iio, Fin.card_Iio]
  -- the signs on the two halves, in the positions
  have hpat : ∀ (σ : Finset ℕ → ℤˣ) (d : ℤˣ) (X : Finset (Fin 6)),
      (∀ x ∈ Xᶜ.image γ, σ ((A ∪ Q).erase x) = d * (-1) ^ position (A ∪ Q) x) →
      ∀ s : Finset (Fin 6), X ⊆ s → s.card = 5 →
        relabelSign π σ (s.image Fin.val) = c * d * ∏ i ∈ sᶜ, (-1 : ℤˣ) ^ (i : ℕ) := by
    intro σ d X hσ s hXs hs
    obtain ⟨i, hi⟩ := Finset.card_eq_one.1
      (show sᶜ.card = 1 by rw [Finset.card_compl, Fintype.card_fin, hs])
    have hs' : s = Finset.univ.erase i := by
      rw [← compl_compl s, hi, Finset.compl_singleton]
    have hiX : γ i ∈ Xᶜ.image γ := Finset.mem_image_of_mem γ
      (Finset.compl_subset_compl.2 hXs (hi ▸ Finset.mem_singleton_self i))
    have hmem : γ i ∈ A ∪ Q := hW ▸ Finset.mem_image_of_mem γ (Finset.mem_univ i)
    rw [himg, hs', Finset.image_erase hγ, ← hW, relabelSign_image, hσ _ hiX,
      permSign_erase π.injective.injOn hmem, hsign, hpos, pow_add,
      Finset.compl_erase, Finset.compl_univ, Finset.insert_empty, Finset.prod_singleton]
    calc c * ((-1) ^ position (A ∪ Q) (γ i) * (-1) ^ (i : ℕ)) *
          (d * (-1) ^ position (A ∪ Q) (γ i))
        = c * d * (-1) ^ (i : ℕ) *
            ((-1) ^ position (A ∪ Q) (γ i) * (-1) ^ position (A ∪ Q) (γ i)) := by ac_rfl
      _ = _ := by rw [Int.units_mul_self, mul_one]
  obtain ⟨N, hFN, hSN⟩ := exists_subset_range (F₁ ∪ F₂) S
  obtain ⟨ρ', R', hR', key⟩ := hπ N ω R hR
  obtain ⟨l⟩ := nonempty_label_of_isComplete (k := k) hR' (f₀ ∅)
  rw [key F₁ S σ₁ h₁ (fun f hf => hFN f (Finset.mem_union_left _ hf)) hSN f₀ fun _ => l,
    key F₂ S σ₂ h₂ (fun f hf => hFN f (Finset.mem_union_right _ hf)) hSN f₀ fun _ => l,
    facesOf_image, facesOf_image,
    hK₁, hK₂, Finset.image_union, Finset.image_union, ← interiorFaces_image π.injective,
    ← interiorFaces_image π.injective, ← hγA, ← hγQ, ← himg, ← himg]
  refine complexSum_union_interiorFaces h S' R' hA₀ hR' Fin.val_strictMono (fun s hs => ?_)
    (fun s hs t ht => ?_) (fun s hs hs5 => ?_) (fun s hs hs5 => ?_) (fun s hs hs5 => ?_) _
  · rw [himg]
    refine Finset.mem_image_of_mem _ (hb ?_)
    simp only [boundaryFaces, Finset.mem_filter, Finset.mem_powerset] at hs ⊢
    rw [← hγA, ← hγQ, ← Finset.image_union, Finset.image_subset_image_iff hγ,
      Finset.image_subset_image_iff hγ, Finset.image_subset_image_iff hγ]
    exact hs
  · obtain ⟨s', hs', rfl⟩ := Finset.mem_image.1 hs
    obtain ⟨t', ht', rfl⟩ := Finset.subset_image_iff.1 ht
    rw [himg, himg, Finset.image_subset_image_iff π.injective,
      Finset.image_subset_image_iff π.injective, hγA, hγQ]
    exact hC s' hs' t' ht'
  · rw [hpat σ₁ c A₀ (fun x hx => hσ₁ x (hγQ ▸ hx)) s hs hs5, Int.units_mul_self, one_mul]
  · rw [hpat σ₂ (-c) A₀ᶜ (fun x hx => by
      rw [compl_compl, hγA] at hx
      rw [hσ₂ x hx, neg_mul]) s hs hs5, mul_neg, Int.units_mul_self, neg_one_mul]
  · obtain ⟨s', hs', rfl⟩ := Finset.mem_image.1 hs
    rw [relabelSign_image, relabelSign_image,
      hC5 s' hs' ((Finset.card_image_of_injective _ π.injective).symm.trans hs5)]

/-- **A signed move keeps the sum.** -/
theorem complexSum_eq_of_signedMove (hI : HasLocalIdentities h S')
    (hT : IsTranspositionInvariant h S') {R : Choice ω ℕ} (hR : R.IsComplete)
    {p q : Finset (Finset ℕ) × (Finset ℕ → ℤˣ)} {S : Finset ℕ} (hF : IsPseudoFacets p.1)
    (hσ : IsCoherent p.1 p.2) (hm : SignedMove p q) (hS : ∀ z ∈ S, ∀ f ∈ q.1, z ∉ f)
    (f₀ : Finset ℕ → Label ω k) :
    complexSum h S' R p.2 (facesOf p.1 S) f₀ = complexSum h S' R q.2 (facesOf q.1 S) f₀ := by
  classical
  obtain ⟨F, σ⟩ := p
  obtain ⟨F', σ'⟩ := q
  have hco := hF.coherent_signedMove hσ hm
  obtain ⟨A, Q, hcan, hA, he, hsame, c, hc₁, hc₂⟩ := hm
  dsimp only at he hF hσ hsame hS hc₁ hc₂ hco ⊢
  subst he
  obtain ⟨hK₁, hK₂, hC, hb⟩ := facesOf_eq_union_interiorFaces hF hcan hA hS
  have h₁ := IsClosedSigned.of_isPseudoFacets hF hσ
  have h₂ := IsClosedSigned.of_isPseudoFacets (hF.flip hcan) hco
  have hagree : ∀ s ∈ (facesOf F S).filter (¬A ⊆ ·), s.card = 5 → σ s = σ' s := by
    intro s hs h5
    obtain ⟨hs, hAs⟩ := Finset.mem_filter.1 hs
    rcases mem_facesOf.1 hs with (rfl | ⟨f, hf, hsf⟩) | ⟨z, -, rfl⟩
    · simp at h5
    · obtain rfl := Finset.eq_of_subset_of_card_le hsf (by rw [hF.card_eq f hf, h5])
      refine (hsame s hf fun ho => hAs ?_).symm
      obtain ⟨b, hb, rfl⟩ := Bistellar.mem_omitting.1 ho
      exact fun x hx => Finset.mem_erase.2
        ⟨fun e => Finset.disjoint_left.1 hcan.disjoint hx (e ▸ hb), Finset.mem_union_left _ hx⟩
    · simp at h5
  have h6 : A.card + Q.card = 6 := by
    rw [← Finset.card_union_of_disjoint hcan.disjoint, hcan.card_eq]
  by_cases h3 : 3 ≤ A.card
  · exact complexSum_eq_of_halves h S' hI hT hR h₁ h₂ hcan.disjoint h3 hcan.nonempty.card_pos
      h6 hK₁ hK₂ hC hb hc₁ hc₂ hagree f₀
  -- a move at an edge is the reverse of a move at four vertices
  refine (complexSum_eq_of_halves h S' hI hT hR h₂ h₁ hcan.disjoint.symm (by omega) (by omega)
    (by omega) hK₂ hK₁ (fun s hs t ht => (hC s hs t ht).symm) (fun s hs => hb ?_) (c := -c)
    (fun b hb' => ?_) (fun a ha' => ?_) (fun s hs h5 => (hagree s hs h5).symm) f₀).symm
  · simp only [boundaryFaces, Finset.mem_filter, Finset.union_comm A Q] at hs ⊢
    exact ⟨hs.1, hs.2.2, hs.2.1⟩
  · rw [Finset.union_comm Q A, hc₂ b hb', neg_mul]
  · rw [Finset.union_comm Q A, hc₁ a ha', neg_mul, neg_neg]

/-- **Chains of signed moves keep the sum.** -/
theorem complexSum_eq_of_transGen (hI : HasLocalIdentities h S')
    (hT : IsTranspositionInvariant h S') {R : Choice ω ℕ} (hR : R.IsComplete)
    {p q : Finset (Finset ℕ) × (Finset ℕ → ℤˣ)} {S : Finset ℕ} (hF : IsPseudoFacets p.1)
    (hσ : IsCoherent p.1 p.2) (hpq : Relation.TransGen SignedMove p q)
    (hS : ∀ z ∈ S, ∀ f ∈ q.1, z ∉ f) (f₀ : Finset ℕ → Label ω k) :
    complexSum h S' R p.2 (facesOf p.1 S) f₀ = complexSum h S' R q.2 (facesOf q.1 S) f₀ := by
  induction hpq using Relation.TransGen.head_induction_on with
  | single hm => exact complexSum_eq_of_signedMove h S' hI hT hR hF hσ hm hS f₀
  | @head p r hm hrq ih =>
    obtain ⟨A, Q, hcan, -, hr, -⟩ := id hm
    have hrF : IsPseudoFacets r.1 := hr ▸ hF.flip hcan
    have hrσ : IsCoherent r.1 r.2 := hF.coherent_signedMove hσ hm
    refine (complexSum_eq_of_signedMove h S' hI hT hR hF hσ hm ?_ f₀).trans (ih hrF hrσ)
    clear ih hm hcan hr hrF hrσ hF hσ
    induction hrq using Relation.TransGen.head_induction_on with
    | single hm =>
      obtain ⟨A', Q', -, hA', hr, -⟩ := hm
      intro z hz f hf hzf
      obtain ⟨f', hf', hzf'⟩ := exists_mem_flip (B := Q') hA' hf hzf
      exact hS z hz f' (hr ▸ hf') hzf'
    | head hm _ ih =>
      obtain ⟨A', Q', -, hA', hr, -⟩ := hm
      intro z hz f hf hzf
      obtain ⟨f', hf', hzf'⟩ := exists_mem_flip (B := Q') hA' hf hzf
      exact ih z hz f' (hr ▸ hf') hzf'

end DouglasReutter.Locality
