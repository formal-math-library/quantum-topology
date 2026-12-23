import Canon.Bridge.Proofs.Stellar.BallMove
import Canon.Other.Proofs.Lemmas.Manifold.Stellar.Shelling

/-!
# Starring faces and the barycentric subdivision

Starring a face at a new vertex is a composite of starrings of edges and their inverses, and a
complex is joined to the complex of chains of its faces.

## Main definitions

* `Canon.Stellar.starFace`: starring a face at a new vertex.
* `Canon.Stellar.partialSubdivision`: a complex with the faces in a given family starred, the
  larger ones first.

## Main results

* `Canon.Stellar.linked_starFace`: starring a face is a composite of starrings of edges.
* `Canon.Stellar.linked_chains_faces`: a complex is linked to its barycentric subdivision.
-/

open Set

namespace Canon.Stellar

variable {U V α : Type*} [DecidableEq U] [DecidableEq V] {car : U → Finset V}
  {K : Set (Finset V)} {A : Set (Finset U)}

/-- The stellar subdivision of the face `σ` at the new vertex `b`. -/
def starFace (σ : Finset U) (b : U) (A : Set (Finset U)) : Set (Finset U) :=
  {s | ¬ σ ⊆ s ∧ (if b ∈ s then s.erase b ∪ σ else s) ∈ A}

/-- Starring a pair is starring the edge. -/
theorem starFace_pair (u v w : U) : starFace {u, v} w A = starEdge u v w A := rfl

/-- A starred complex is a complex. -/
theorem IsComplex.starFace (hA : IsComplex A) {σ : Finset U} (hσ : σ.Nonempty) {b : U} :
    IsComplex (Stellar.starFace σ b A) where
  finite := (hA.finite.union (hA.finite.image (insert b))).subset fun s ⟨_, hs⟩ => by
    by_cases hbs : b ∈ s
    · rw [if_pos hbs] at hs
      exact Or.inr ⟨s.erase b, hA.mono hs Finset.subset_union_left, Finset.insert_erase hbs⟩
    · exact Or.inl (by rwa [if_neg hbs] at hs)
  empty_mem := ⟨fun h => hσ.ne_empty (Finset.subset_empty.1 h), by simpa using hA.empty_mem⟩
  mono {s t} hs hts := by
    refine ⟨fun h => hs.1 (h.trans hts), ?_⟩
    have h₂ := hs.2
    by_cases hbt : b ∈ t
    · rw [if_pos hbt]
      rw [if_pos (hts hbt)] at h₂
      exact hA.mono h₂ (Finset.union_subset_union (Finset.erase_subset_erase _ hts) subset_rfl)
    · rw [if_neg hbt]
      by_cases hbs : b ∈ s
      · rw [if_pos hbs] at h₂
        exact hA.mono h₂ ((Finset.subset_erase.2 ⟨hts, hbt⟩).trans Finset.subset_union_left)
      · rw [if_neg hbs] at h₂
        exact hA.mono h₂ hts

/-- A starred face has no new vertex except the one at which it is starred. -/
theorem verts_starFace_subset {σ : Finset U} {b : U} :
    verts (starFace σ b A) ⊆ insert b (verts A) := by
  rintro x ⟨s, ⟨-, hs⟩, hx⟩
  by_cases hbs : b ∈ s
  · rw [if_pos hbs] at hs
    rcases eq_or_ne x b with rfl | hxb
    · exact mem_insert _ _
    · exact Or.inr ⟨_, hs, Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hxb, hx⟩)⟩
  · rw [if_neg hbs] at hs
    exact Or.inr ⟨s, hs, hx⟩

/-- Starring keeps carriers when the new vertex is carried by the face. -/
theorem Carried.starFace (hA : Carried car K A) (hK : IsLowerSet K) {σ : Finset U} {b : U}
    (hb : car b ⊆ σ.biUnion car) : Carried car K (Stellar.starFace σ b A) := by
  rintro s ⟨-, hs⟩
  by_cases hbs : b ∈ s
  · rw [if_pos hbs] at hs
    refine hK ?_ (hA _ hs)
    intro y hy
    rw [Finset.mem_biUnion] at hy ⊢
    obtain ⟨z, hz, hyz⟩ := hy
    rcases eq_or_ne z b with rfl | hzb
    · obtain ⟨z', hz', hyz'⟩ := Finset.mem_biUnion.1 (hb hyz)
      exact ⟨z', Finset.mem_union_right _ hz', hyz'⟩
    · exact ⟨z, Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hzb, hz⟩), hyz⟩
  · rw [if_neg hbs] at hs
    exact hA _ hs

/-- Starring a face after starring one of its edges is starring the edge after the face. -/
theorem starFace_starEdge {u v w b : U} {ρ : Finset U} (huρ : u ∉ ρ) (hvρ : v ∉ ρ) (hwρ : w ∉ ρ)
    (hwu : w ≠ u) (hwv : w ≠ v) (hbu : b ≠ u) (hbv : b ≠ v) (hbw : b ≠ w) :
    starFace (insert w ρ) b (starEdge u v w A)
      = starEdge u v w (starFace ({u, v} ∪ ρ) b A) := by
  ext s
  simp only [starFace, starEdge, mem_ofPred_eq]
  by_cases hb : b ∈ s <;> by_cases hw : w ∈ s
  · have h₁ : (s.erase b ∪ insert w ρ).erase w ∪ {u, v}
        = (s.erase w ∪ {u, v}).erase b ∪ ({u, v} ∪ ρ) := by ext; grind
    have h₂ : {u, v} ⊆ s.erase b ∪ insert w ρ ↔ {u, v} ⊆ s := by
      simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]; grind
    have h₃ : {u, v} ∪ ρ ⊆ s.erase w ∪ {u, v} ↔ insert w ρ ⊆ s := by
      constructor <;> intro h x hx <;> have hx' := @h x <;>
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
            Finset.mem_erase] at * <;>
        grind
    have h₄ : w ∈ s.erase b ∪ insert w ρ := by simp
    have h₅ : b ∈ s.erase w ∪ {u, v} := by simp [hb, hbw]
    simp only [if_pos hb, if_pos hw, if_pos h₄, if_pos h₅, h₁, h₂, h₃]
    tauto
  · have h₁ : (s.erase b ∪ insert w ρ).erase w ∪ {u, v} = s.erase b ∪ ({u, v} ∪ ρ) := by ext; grind
    have h₂ : {u, v} ⊆ s.erase b ∪ insert w ρ ↔ {u, v} ⊆ s := by
      simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]; grind
    have h₃ : ¬ insert w ρ ⊆ s := fun h => hw (h (Finset.mem_insert_self w ρ))
    have h₄ : w ∈ s.erase b ∪ insert w ρ := by simp
    have h₅ : ¬ {u, v} ⊆ s → ¬ {u, v} ∪ ρ ⊆ s := fun h h' =>
      h (Finset.subset_union_left.trans h')
    simp only [if_pos hb, if_neg hw, if_pos h₄, h₁, h₂]
    tauto
  · have h₅ : b ∉ s.erase w ∪ {u, v} := by simp [hb, hbu, hbv]
    have h₃ : {u, v} ∪ ρ ⊆ s.erase w ∪ {u, v} ↔ insert w ρ ⊆ s := by
      constructor <;> intro h x hx <;> have hx' := @h x <;>
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
            Finset.mem_erase] at * <;>
        grind
    simp only [if_neg hb, if_pos hw, if_neg h₅, h₃]
    tauto
  · have h₃ : ¬ insert w ρ ⊆ s := fun h => hw (h (Finset.mem_insert_self w ρ))
    have h₅ : ¬ {u, v} ⊆ s → ¬ {u, v} ∪ ρ ⊆ s := fun h h' =>
      h (Finset.subset_union_left.trans h')
    simp only [if_neg hb, if_neg hw]
    tauto

/-- Starring a face of at least two vertices at a new vertex carried by their carriers is a
composite of starrings of edges and their inverses. -/
theorem linked_starFace (hK : IsLowerSet K)
    (hnew : ∀ τ : Finset V, τ.Nonempty → {x | car x = τ}.Infinite) (σ : Finset U) {b : U}
    (hσ : 2 ≤ σ.card) (hne : ∀ x ∈ σ, (car x).Nonempty) (hA : IsComplex A)
    (hcA : Carried car K A) (hbσ : b ∉ σ) (hbA : b ∉ verts A) (hb : car b = σ.biUnion car) :
    Linked car K A (starFace σ b A) := by
  obtain ⟨n, hn⟩ : ∃ n, σ.card = n + 2 := ⟨σ.card - 2, by omega⟩
  induction n generalizing σ A with
  | zero =>
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.1 hn
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hbσ
    have hsub : car b = car u ∪ car v := by rw [hb]; simp
    rw [starFace_pair]
    exact Relation.EqvGen.rel _ _ (EdgeStep.edge u v b hA huv hbσ.1 hbσ.2 hbA hsub hcA
      (starFace_pair (A := A) u v b ▸ hcA.starFace hK hb.le))
  | succ n ih =>
    obtain ⟨u, hu⟩ := Finset.card_pos.1 (show 0 < σ.card by omega)
    obtain ⟨v, hv⟩ := Finset.card_pos.1
      (show 0 < (σ.erase u).card by rw [Finset.card_erase_of_mem hu]; omega)
    set ρ := (σ.erase u).erase v with hρ
    have hvu : v ≠ u := (Finset.mem_erase.1 hv).1
    have hσ' : σ = {u, v} ∪ ρ := by ext; grind
    obtain ⟨w, hw, hwF⟩ := exists_new (hnew (car u ∪ car v) ((hne u hu).mono
      Finset.subset_union_left)) (((finite_verts hA.finite).union σ.finite_toSet).union
        (finite_singleton b))
    simp only [mem_union, mem_singleton_iff, Finset.mem_coe, not_or] at hwF
    obtain ⟨⟨hwA, hwσ⟩, hwb⟩ := hwF
    have hwu : w ≠ u := fun e => hwσ (e ▸ hu)
    have hwv : w ≠ v := fun e => hwσ (e ▸ (Finset.mem_erase.1 hv).2)
    have hbu : b ≠ u := fun e => hbσ (e ▸ hu)
    have hbv : b ≠ v := fun e => hbσ (e ▸ (Finset.mem_erase.1 hv).2)
    have hwρ : w ∉ ρ := fun h => hwσ (by rw [hσ']; exact Finset.mem_union_right _ h)
    have hbρ : b ∉ ρ := fun h => hbσ (by rw [hσ']; exact Finset.mem_union_right _ h)
    have hw' : car w ⊆ ({u, v} : Finset U).biUnion car := by simp [hw]
    have hcard : ρ.card = n + 1 := by
      rw [hρ, Finset.card_erase_of_mem hv, Finset.card_erase_of_mem hu]; omega
    have hun : (insert w ρ).biUnion car = σ.biUnion car := by
      rw [hσ', Finset.biUnion_insert, Finset.union_biUnion, Finset.biUnion_insert,
        Finset.singleton_biUnion, hw]
    have cstar : IsComplex (starFace σ b A) := hA.starFace ⟨u, hu⟩
    have hwstar : w ∉ verts (starFace σ b A) := fun h =>
      (verts_starFace_subset h).elim hwb hwA
    have s₁ : Linked car K A (starEdge u v w A) :=
      Relation.EqvGen.rel _ _ (EdgeStep.edge u v w hA hvu.symm hwu hwv hwA hw hcA
        (starFace_pair (A := A) u v w ▸ hcA.starFace hK hw'))
    have s₂ : Linked car K (starFace σ b A) (starEdge u v w (starFace σ b A)) :=
      Relation.EqvGen.rel _ _ (EdgeStep.edge u v w cstar hvu.symm hwu hwv hwstar hw
        (hcA.starFace hK hb.le)
        (starFace_pair (A := starFace σ b A) u v w ▸ (hcA.starFace hK hb.le).starFace hK hw'))
    have s₃ := ih (A := starEdge u v w A) (insert w ρ)
      (by rw [Finset.card_insert_of_notMem hwρ]; omega)
      (fun x hx => by
        rcases Finset.mem_insert.1 hx with rfl | hx
        · rw [hw]; exact (hne u hu).mono Finset.subset_union_left
        · exact hne x (by rw [hσ']; exact Finset.mem_union_right _ hx))
      hA.starEdge (starFace_pair (A := A) u v w ▸ hcA.starFace hK hw')
      (by simp [hbρ, Ne.symm hwb])
      (fun h => by
        rw [← starFace_pair] at h
        exact (verts_starFace_subset h).elim (Ne.symm hwb) hbA)
      (hun ▸ hb) (by rw [Finset.card_insert_of_notMem hwρ]; omega)
    rw [starFace_starEdge (by simp [hρ]) (by simp [hρ]) hwρ hwu hwv hbu hbv (Ne.symm hwb),
      ← hσ'] at s₃
    exact s₁.trans (s₃.trans s₂.symm)

/-- Renaming the members of a family by names with the same carriers. -/
theorem linked_chains_relabel {R : α → α → Prop} {f f' : α → U} {P : Set α}
    (hP : P.Finite) (hf : InjOn f P) (hf' : InjOn f' P) (hcar : ∀ x ∈ P, car (f x) = car (f' x))
    (hc : Carried car K (chains R f P)) :
    Linked car K (chains R f P) (chains R f' P) := by
  classical
  let e : U → U := fun x => if h : ∃ a ∈ P, f a = x then f' h.choose else x
  have he : ∀ a ∈ P, e (f a) = f' a := fun a ha => by
    have h : ∃ a' ∈ P, f a' = f a := ⟨a, ha, rfl⟩
    simp only [e, dif_pos h, hf h.choose_spec.1 ha h.choose_spec.2]
  have key : Finset.image e '' chains R f P = chains R f' P := by
    rw [image_chains]
    ext s
    constructor <;> rintro ⟨C, hC, hR, rfl⟩ <;>
      refine ⟨C, hC, hR, Finset.image_congr fun x hx => ?_⟩
    exacts [(he x (hC hx)).symm, he x (hC hx)]
  rw [← key]
  refine Relation.EqvGen.rel _ _ (EdgeStep.rename e (isComplex_chains hP) ?_ ?_ hc ?_)
  · rw [verts_chains]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ h
    rw [he x hx, he y hy] at h
    rw [hf' hx hy h]
  · rw [verts_chains]
    rintro _ ⟨x, hx, rfl⟩
    rw [he x hx, hcar x hx]
  · rw [key]
    rintro _ ⟨C, hC, hR, rfl⟩
    have := hc _ ⟨C, hC, hR, rfl⟩
    rw [Finset.image_biUnion] at this ⊢
    rwa [← Finset.biUnion_congr rfl fun x hx => hcar x (hC hx)]

section Barycentric

variable (K) in
/-- The complex with the members of `D` starred: a member is a face outside `D` together with a
chain in `D` of larger faces. -/
def partialSubdivision (base : V → U) (f : Finset V → U) (D : Set (Finset V)) : Set (Finset U) :=
  {t | ∃ (s : Finset V) (C : Finset (Finset V)), s ∈ K ∧ s ∉ D ∧ ↑C ⊆ D ∧
    (C : Set (Finset V)).Pairwise Comparable ∧ (∀ τ ∈ C, s ⊂ τ) ∧ s.image base ∪ C.image f = t}

variable {base : V → U} {f : Finset V → U} {D : Set (Finset V)} {σ : Finset V}

/-- Starring the next face of a partial subdivision. -/
theorem starFace_partialSubdivision (hK : IsLowerSet K) (hbase : Function.Injective base)
    (hcb : ∀ v, car (base v) = {v}) (hcf : ∀ τ ∈ K, τ.Nonempty → car (f τ) = τ)
    (hD : D ⊆ {τ | τ ∈ K ∧ 2 ≤ τ.card}) (hσK : σ ∈ K) (hσ : 2 ≤ σ.card) (hσD : σ ∉ D)
    (hup : ∀ τ ∈ K, σ ⊂ τ → τ ∈ D) (hup' : ∀ τ ∈ D, ∀ τ' ∈ K, τ ⊆ τ' → τ' ∈ D) :
    starFace (σ.image base) (f σ) (partialSubdivision K base f D)
      = partialSubdivision K base f (insert σ D) := by
  have hfD : ∀ τ ∈ K, 2 ≤ τ.card → ∀ v, f τ ≠ base v := fun τ hτ h2 v e => by
    have := congrArg car e
    rw [hcf τ hτ (Finset.card_pos.1 (by omega)), hcb] at this
    rw [this, Finset.card_singleton] at h2
    omega
  have hinj : ∀ τ ∈ D, f τ = f σ → τ = σ := fun τ hτ e => by
    simpa [hcf τ (hD hτ).1 (Finset.card_pos.1 (by have := (hD hτ).2; omega)),
      hcf σ hσK (Finset.card_pos.1 (by omega))] using congrArg car e
  have hσC : ∀ {C : Finset (Finset V)}, ↑C ⊆ D → f σ ∉ C.image f := fun hC h => by
    obtain ⟨τ, hτ, e⟩ := Finset.mem_image.1 h
    exact hσD (hinj τ (hC hτ) e ▸ hC hτ)
  have hσs : ∀ {s : Finset V}, f σ ∉ s.image base := fun h => by
    obtain ⟨v, -, e⟩ := Finset.mem_image.1 h
    exact hfD σ hσK hσ v e.symm
  have hsub : ∀ {s : Finset V} {C : Finset (Finset V)}, ↑C ⊆ D → ∀ v,
      base v ∈ s.image base ∪ C.image f → v ∈ s := fun {s C} hC v h => by
    rcases Finset.mem_union.1 h with h | h
    · obtain ⟨w, hw, e⟩ := Finset.mem_image.1 h
      exact hbase e ▸ hw
    · obtain ⟨τ, hτ, e⟩ := Finset.mem_image.1 h
      exact absurd e (hfD τ (hD (hC hτ)).1 (hD (hC hτ)).2 v)
  ext t
  constructor
  · rintro ⟨hns, ht⟩
    by_cases hbt : f σ ∈ t
    · rw [if_pos hbt] at ht
      obtain ⟨s, C, hs, hsD, hC, hcomp, hlt, hst⟩ := ht
      have hσs' : σ = s := by
        have hsub' : σ ⊆ s := fun v hv =>
          hsub hC v (hst ▸ Finset.mem_union_right _ (Finset.mem_image_of_mem base hv))
        by_contra hne
        exact hsD (hup s hs (Finset.ssubset_iff_subset_ne.2 ⟨hsub', hne⟩))
      subst hσs'
      have hsmall : σ.filter (fun v => base v ∈ t) ⊂ σ :=
        Finset.ssubset_iff_subset_ne.2 ⟨Finset.filter_subset _ _, fun e => hns fun x hx => by
          obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hx
          exact (Finset.mem_filter.1 (show v ∈ σ.filter (fun v =>
              base v ∈ t) by rw [e]; exact hv)).2⟩
      refine ⟨σ.filter (fun v => base v ∈ t), insert σ C, hK hsmall.1 hs, ?_, ?_, ?_, ?_, ?_⟩
      · rintro (h | h)
        · exact hsmall.ne h
        · exact hσD (hup' _ h σ hσK hsmall.1)
      · simpa using insert_subset_insert hC
      · rw [Finset.coe_insert]
        exact hcomp.insert fun τ hτ _ => ⟨Or.inl (hlt τ hτ).1, Or.inr (hlt τ hτ).1⟩
      · simp only [Finset.mem_insert, forall_eq_or_imp]
        exact ⟨hsmall, fun τ hτ => hsmall.trans (hlt τ hτ)⟩
      · rw [Finset.image_insert]
        ext x
        have h := congrArg (x ∈ ·) hst
        have hb : ∀ v ∈ σ, base v ∈ t ∨ base v ∉ t := fun v _ => em _
        have hd : x ∈ C.image f → x ≠ f σ ∧ x ∉ σ.image base := fun hx => by
          refine ⟨fun e => hσC hC (e ▸ hx), fun hx' => ?_⟩
          obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hx'
          obtain ⟨τ, hτ, e⟩ := Finset.mem_image.1 hx
          exact hfD τ (hD (hC hτ)).1 (hD (hC hτ)).2 v e
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase, Finset.mem_image,
          Finset.mem_filter, eq_iff_iff] at h hd ⊢
        grind
    · rw [if_neg hbt] at ht
      obtain ⟨s, C, hs, hsD, hC, hcomp, hlt, hst⟩ := ht
      refine ⟨s, C, hs, ?_, hC.trans (subset_insert _ _), hcomp, hlt, hst⟩
      rintro (rfl | h)
      exacts [hns (hst ▸ Finset.subset_union_left), hsD h]
  · rintro ⟨s, C, hs, hsD, hC, hcomp, hlt, rfl⟩
    rw [mem_insert_iff, not_or] at hsD
    by_cases hσC' : σ ∈ C
    · have hC' : ↑(C.erase σ) ⊆ D := fun τ hτ => by
        rw [Finset.coe_erase] at hτ
        exact (hC hτ.1).resolve_left hτ.2
      have hgt : ∀ τ ∈ C.erase σ, σ ⊂ τ := fun τ hτ => by
        have h := Finset.mem_erase.1 hτ
        rcases hcomp hσC' h.2 (Ne.symm h.1) with hle | hle
        · exact Finset.ssubset_iff_subset_ne.2 ⟨hle, Ne.symm h.1⟩
        · exact absurd (hup' τ (hC' hτ) σ hσK hle) hσD
      refine ⟨fun h => ?_, ?_⟩
      · obtain ⟨v, hv, hvs⟩ := Finset.exists_of_ssubset (hlt σ hσC')
        have hv' := h (Finset.mem_image_of_mem base hv)
        refine hvs (hsub (s := s) hC' v ?_)
        rcases Finset.mem_union.1 hv' with h | h
        · exact Finset.mem_union_left _ h
        · obtain ⟨τ, hτ, e⟩ := Finset.mem_image.1 h
          refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨τ, Finset.mem_erase.2 ⟨?_, hτ⟩, e⟩)
          exact fun e' => hfD σ hσK hσ v (e' ▸ e)
      · rw [if_pos (Finset.mem_union_right _ (Finset.mem_image_of_mem f hσC'))]
        refine ⟨σ, C.erase σ, hσK, hσD, hC', hcomp.mono (by simp), hgt, ?_⟩
        ext x
        have h₁ := hσs (s := s)
        have h₂ : x ∈ (C.erase σ).image f → x ≠ f σ := fun hx e => hσC hC' (e ▸ hx)
        have h₃ : x ∈ s.image base → x ∈ σ.image base := fun hx =>
          Finset.image_subset_image (hlt σ hσC').1 hx
        have h₄ : x ∈ C.image f ↔ x = f σ ∨ x ∈ (C.erase σ).image f := by
          conv_lhs => rw [← Finset.insert_erase hσC', Finset.image_insert, Finset.mem_insert]
        simp only [Finset.mem_union, Finset.mem_erase]
        grind
    · have hC' : ↑C ⊆ D := fun τ hτ => (hC hτ).resolve_left fun e => hσC' (e ▸ hτ)
      refine ⟨fun h => ?_, ?_⟩
      · have hsub' : σ ⊆ s := fun v hv => hsub hC' v (h (Finset.mem_image_of_mem base hv))
        exact hsD.2 (hup s hs (Finset.ssubset_iff_subset_ne.2 ⟨hsub', Ne.symm hsD.1⟩))
      · rw [if_neg (by simp only [Finset.mem_union, not_or]; exact ⟨hσs, hσC hC'⟩)]
        exact ⟨s, C, hs, hsD.2, hC', hcomp, hlt, rfl⟩

variable [Fintype V]

omit [DecidableEq V] in
/-- The partial subdivision along a family of faces closed upwards is a complex. -/
theorem isComplex_partialSubdivision (hK : IsLowerSet K) (hempty : ∅ ∈ K) (hD : ∅ ∉ D)
    (hup' : ∀ τ ∈ D, ∀ τ' ∈ K, τ ⊆ τ' → τ' ∈ D) :
    IsComplex (partialSubdivision K base f D) where
  finite := (Set.finite_range fun p : Finset V × Finset (Finset V) =>
      p.1.image base ∪ p.2.image f).subset
    fun _ ⟨s, C, _, _, _, _, _, hst⟩ => ⟨(s, C), hst⟩
  empty_mem := ⟨∅, ∅, hempty, hD, by simp, by simp, by simp, by simp⟩
  mono {t t'} ht htt' := by
    obtain ⟨s, C, hs, hsD, hC, hcomp, hlt, rfl⟩ := ht
    refine ⟨s.filter (fun v => base v ∈ t'), C.filter (fun τ => f τ ∈ t'),
      hK (Finset.filter_subset _ _) hs, fun h => hsD (hup' _ h s hs (Finset.filter_subset _ _)),
      (Finset.coe_subset.2 (Finset.filter_subset _ _)).trans hC,
      hcomp.mono (Finset.coe_subset.2 (Finset.filter_subset _ _)),
      fun τ hτ => lt_of_le_of_lt (Finset.filter_subset _ s) (hlt τ (Finset.mem_filter.1 hτ).1), ?_⟩
    ext x
    have := @htt' x
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter] at this ⊢
    grind

/-- A complex is linked to the complex of chains of its faces. -/
theorem linked_chains_faces (hK : IsLowerSet K) (hempty : ∅ ∈ K)
    (hnew : ∀ τ : Finset V, τ.Nonempty → {x | car x = τ}.Infinite)
    (hbase : Function.Injective base) (hcb : ∀ v, car (base v) = {v})
    (hcf : ∀ τ ∈ K, τ.Nonempty → car (f τ) = τ) :
    Linked car K (Finset.image base '' K)
      (chains Comparable f {τ ∈ K | τ.Nonempty}) := by
  classical
  -- name the vertices by the given names
  let g : Finset V → U := fun τ => if h : ∃ v, τ = {v} then base h.choose else f τ
  have hcg : ∀ τ ∈ K, τ.Nonempty → car (g τ) = τ := fun τ hτ hne => by
    by_cases h : ∃ v, τ = {v}
    · simp only [g, dif_pos h, hcb]
      exact h.choose_spec.symm
    · simp only [g, dif_neg h, hcf τ hτ hne]
  have hgv : ∀ v, g {v} = base v := fun v => by
    have h : ∃ w, ({v} : Finset V) = {w} := ⟨v, rfl⟩
    simp only [g, dif_pos h, ← Finset.singleton_inj.1 h.choose_spec]
  have hg : ∀ D : Finset (Finset V), (∀ τ ∈ D, τ ∈ K ∧ 2 ≤ τ.card) →
      (∀ τ ∈ D, ∀ τ' ∈ K, τ ⊆ τ' → τ' ∈ D) →
      Linked car K (Finset.image base '' K) (partialSubdivision K base g D) ∧
        Carried car K (partialSubdivision K base g D) := by
    intro D
    induction D using Finset.strongInduction with
    | _ D ih =>
      intro hD hup
      have hcarried : Carried car K (partialSubdivision K base g D) := by
        rintro _ ⟨s, C, hs, -, hC, hcomp, hlt, rfl⟩
        have : ∀ (C : Finset (Finset V)), ↑C ⊆ (D : Set (Finset V)) →
            (C : Set (Finset V)).Pairwise Comparable → (∀ τ ∈ C, s ⊂ τ) →
            s ∪ C.biUnion id ∈ K := by
          intro C hC hcomp hlt
          obtain rfl | ⟨τ, hτ⟩ := C.eq_empty_or_nonempty
          · simpa using hs
          obtain ⟨m, hm, hmax⟩ := C.exists_max_image Finset.card ⟨τ, hτ⟩
          refine hK (Finset.union_subset (hlt m hm).1 (Finset.biUnion_subset.2 fun ρ hρ => ?_))
            (hD m (hC hm)).1
          rcases eq_or_ne ρ m with rfl | hne
          · exact subset_rfl
          rcases hcomp hρ hm hne with h | h
          · exact h
          · exact (Finset.eq_of_subset_of_card_le h (hmax ρ hρ)).ge
        convert this C hC hcomp hlt using 1
        rw [Finset.union_biUnion, Finset.image_biUnion, Finset.image_biUnion]
        congr 1
        · simp [hcb, Finset.biUnion_singleton_eq_self]
        · exact Finset.biUnion_congr rfl fun τ hτ => hcg τ (hD τ (hC hτ)).1 (Finset.card_pos.1 (by
              have := (hD τ (hC hτ)).2; omega))
      refine ⟨?_, hcarried⟩
      obtain rfl | hne := D.eq_empty_or_nonempty
      · refine Linked.of_eq ?_
        ext t
        constructor
        · rintro ⟨s, hs, rfl⟩
          exact ⟨s, ∅, hs, by simp, by simp, by simp, by simp, by simp⟩
        · rintro ⟨s, C, hs, -, hC, -, -, rfl⟩
          rw [Finset.coe_empty, subset_empty_iff, Finset.coe_eq_empty] at hC
          exact ⟨s, hs, by simp [hC]⟩
      obtain ⟨σ, hσ, hmin⟩ := D.exists_min_image Finset.card hne
      have hσne : σ.Nonempty := Finset.card_pos.1 (by have := (hD σ hσ).2; omega)
      have hup' : ∀ τ ∈ D.erase σ, ∀ τ' ∈ K, τ ⊆ τ' → τ' ∈ D.erase σ := fun τ hτ τ' hτ' hle => by
        obtain ⟨hτσ, hτD⟩ := Finset.mem_erase.1 hτ
        refine Finset.mem_erase.2 ⟨fun e => hτσ ?_, hup τ hτD τ' hτ' hle⟩
        exact Finset.eq_of_subset_of_card_le (e ▸ hle) (hmin τ hτD)
      obtain ⟨h₁, hc₁⟩ := ih (D.erase σ) (Finset.erase_ssubset hσ)
        (fun τ hτ => hD τ (Finset.mem_of_mem_erase hτ)) hup'
      refine h₁.trans ?_
      have hins : (D : Set (Finset V)) = insert σ ↑(D.erase σ) := by
        simp [Set.insert_eq_of_mem (Finset.mem_coe.2 hσ)]
      rw [hins, ← starFace_partialSubdivision (car := car) hK hbase hcb hcg
        (fun τ hτ => hD τ (Finset.mem_of_mem_erase hτ)) (hD σ hσ).1 (hD σ hσ).2
        (fun h => (Finset.mem_erase.1 h).1 rfl)
        (fun τ hτ hlt => Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hlt.ne', hup σ hσ τ hτ hlt.1⟩))
        hup']
      refine linked_starFace hK hnew _ ?_ ?_ (isComplex_partialSubdivision hK hempty ?_ hup')
        hc₁ ?_ ?_ ?_
      · rw [Finset.card_image_of_injective _ hbase]; exact (hD σ hσ).2
      · intro x hx
        obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hx
        simp [hcb]
      · exact fun h => absurd (hD ∅ (Finset.mem_of_mem_erase h)).2 (by simp)
      · intro h
        obtain ⟨v, -, e⟩ := Finset.mem_image.1 h
        have := congrArg car e
        rw [hcb, hcg σ (hD σ hσ).1 hσne] at this
        have h2 := (hD σ hσ).2
        rw [← this, Finset.card_singleton] at h2
        omega
      · rintro ⟨t, ⟨s, C, hs, -, hC, -, -, rfl⟩, ht⟩
        rcases Finset.mem_union.1 ht with h | h
        · obtain ⟨v, -, e⟩ := Finset.mem_image.1 h
          have := congrArg car e
          rw [hcb, hcg σ (hD σ hσ).1 hσne] at this
          have h2 := (hD σ hσ).2
          rw [← this, Finset.card_singleton] at h2
          omega
        · obtain ⟨τ, hτ, e⟩ := Finset.mem_image.1 h
          have hτ' := Finset.mem_erase.1 (hC hτ)
          have := congrArg car e
          rw [hcg τ (hD τ hτ'.2).1 (Finset.card_pos.1 (by have := (hD τ hτ'.2).2; omega)),
              hcg σ (hD σ hσ).1 hσne] at this
          exact hτ'.1 this
      · rw [hcg σ (hD σ hσ).1 hσne, Finset.image_biUnion]
        simp [hcb, Finset.biUnion_singleton_eq_self]
  obtain ⟨h, hc⟩ := hg ((Set.toFinite {τ | τ ∈ K ∧ 2 ≤ τ.card}).toFinset)
    (fun τ hτ => by simpa using hτ)
    (fun τ hτ τ' hτ' hle => by
      simp only [Set.Finite.mem_toFinset, mem_ofPred_eq] at hτ ⊢
      exact ⟨hτ', hτ.2.trans (Finset.card_le_card hle)⟩)
  rw [Set.Finite.coe_toFinset] at h hc
  have hend : partialSubdivision K base g {τ | τ ∈ K ∧ 2 ≤ τ.card}
      = chains Comparable g {τ ∈ K | τ.Nonempty} := by
    ext t
    constructor
    · rintro ⟨s, C, hs, hsD, hC, hcomp, hlt, rfl⟩
      have hC' : ↑C ⊆ {τ ∈ K | τ.Nonempty} := fun τ hτ =>
        ⟨(hC hτ).1, Finset.card_pos.1 (by have := (hC hτ).2; omega)⟩
      simp only [mem_ofPred_eq, hs, true_and, not_le] at hsD
      rcases Nat.lt_succ_iff.1 hsD |>.lt_or_eq with h | h
      · obtain rfl : s = ∅ := Finset.card_eq_zero.1 (by omega)
        exact ⟨C, hC', hcomp, by simp⟩
      · obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 h
        refine ⟨insert {v} C, ?_, ?_, ?_⟩
        · rw [Finset.coe_insert]
          exact insert_subset ⟨hs, Finset.singleton_nonempty v⟩ hC'
        · rw [Finset.coe_insert]
          exact hcomp.insert fun τ hτ _ => ⟨Or.inl (hlt τ hτ).1, Or.inr (hlt τ hτ).1⟩
        · rw [Finset.image_singleton, Finset.image_insert, hgv, ← Finset.insert_eq]
    · rintro ⟨C, hC, hcomp, rfl⟩
      by_cases h : ∃ v, {v} ∈ C
      · obtain ⟨v, hv⟩ := h
        have hgt : ∀ τ ∈ C.erase {v}, {v} ⊂ τ := fun τ hτ => by
          obtain ⟨hne, hτC⟩ := Finset.mem_erase.1 hτ
          refine Finset.ssubset_iff_subset_ne.2 ⟨?_, Ne.symm hne⟩
          rcases hcomp hv hτC (Ne.symm hne) with h | h
          · exact h
          · rcases Finset.subset_singleton_iff.1 h with rfl | rfl
            exacts [absurd (hC hτC).2 (by simp), subset_rfl]
        refine ⟨{v}, C.erase {v}, (hC hv).1, by simp, fun τ hτ => ⟨?_, ?_⟩,
          hcomp.mono (by simp), hgt, ?_⟩
        · exact (hC (Finset.mem_of_mem_erase hτ)).1
        · have h := Finset.card_lt_card (hgt τ hτ)
          rwa [Finset.card_singleton] at h
        · conv_rhs => rw [← Finset.insert_erase hv]
          rw [Finset.image_singleton, Finset.image_insert, hgv, ← Finset.insert_eq]
      · refine ⟨∅, C, hempty, by simp, fun τ hτ => ⟨(hC hτ).1, ?_⟩, hcomp,
          fun τ hτ => Finset.empty_ssubset.2 (hC hτ).2, by simp⟩
        by_contra hlt
        have := Finset.card_pos.2 (hC hτ).2
        obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 (show τ.card = 1 by omega)
        exact h ⟨v, hτ⟩
  rw [hend] at h hc
  refine h.trans (linked_chains_relabel (Set.toFinite _) (fun τ hτ τ' hτ' e => ?_)
    (fun τ hτ τ' hτ' e => ?_) (fun τ hτ => by rw [hcg τ hτ.1 hτ.2, hcf τ hτ.1 hτ.2]) hc)
  · simpa [hcg τ hτ.1 hτ.2, hcg τ' hτ'.1 hτ'.2] using congrArg car e
  · simpa [hcf τ hτ.1 hτ.2, hcf τ' hτ'.1 hτ'.2] using congrArg car e

end Barycentric

end Canon.Stellar
