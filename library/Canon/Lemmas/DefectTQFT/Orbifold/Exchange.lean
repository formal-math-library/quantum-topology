/-
Exchanges change the decorated dual by the dual of a move.
-/
import Canon.Lemmas.DefectTQFT.Bord.Absorb
import Canon.Lemmas.DefectTQFT.Orbifold.DualMove
import Canon.Lemmas.DefectTQFT.Orbifold.DualParts
import Canon.Lemmas.DefectTQFT.Orbifold.MovePiece
import Canon.Lemmas.DefectTQFT.Orbifold.OrientedMoves
import Canon.Lemmas.DefectTQFT.Orbifold.CycleSigns
import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Exchanges away from the boundary

An admissible exchange in an oriented complex replaces a renamed side of a move inside the
boundary of a simplex by the opposite side, with opposite signs, and leaves the rest with its
signs. So the bordisms on the two decorated duals differ by the dual of an oriented Pachner move,
and for an orbifold datum they have one value.

* `DefectTQFT.exists_signs_of_exchange`: the signs of the two sides.
* `DefectTQFT.DefectBordism.toHom_eq_of_complex_eq`: bordisms with the same data.
* `DefectTQFT.OrbifoldLabels.isDual_of_natDual`: the dual of a complex of numbers.
* `DefectTQFT.OrbifoldDatum.map_eq_map_of_move`: the invariance of the value.
* `DefectTQFT.OrbifoldDatum.move_of_exchange`: the duals before and after an exchange.
-/

noncomputable section

open Finset Pachner CategoryTheory MonoidalCategory
open DefectTQFT.Away (Agree IsTopCycle pushCycle)

namespace DefectTQFT

universe u w

variable {n : ℕ} {K B : Set (Finset ℕ)} {A Q : Finset ℕ} {σ σ' : Finset ℕ → ℤˣ}
  {ω ω' : (Fin (n + 1) → ℕ) → ℤ}

/-- A set is increasingly listed by a permutation of all numbers, read on an initial segment. -/
theorem exists_perm_strictMonoOn {U : Finset ℕ} {k : ℕ} (hU : U.card = k) :
    ∃ π : Equiv.Perm ℕ, StrictMonoOn π (range k : Set ℕ) ∧ (range k).image π = U := by
  have hmem : ∀ x : (range k : Set ℕ), (x : ℕ) < k := fun x => mem_range.1 x.2
  obtain ⟨π, hπ⟩ := Cardinal.extend_function_of_lt
    (⟨fun x : (range k : Set ℕ) => U.orderEmbOfFin hU ⟨x, hmem x⟩, fun x y h =>
      Subtype.ext (congrArg Fin.val ((U.orderEmbOfFin hU).injective h))⟩ :
        (range k : Set ℕ) ↪ ℕ)
    (by rw [Cardinal.mk_nat]; exact Cardinal.lt_aleph0_of_finite _) ⟨Equiv.refl ℕ⟩
  refine ⟨π, fun a ha b hb hab => ?_, eq_of_subset_of_card_le (fun x hx => ?_) ?_⟩
  · rw [show π a = _ from hπ ⟨a, ha⟩, show π b = _ from hπ ⟨b, hb⟩]
    exact (U.orderEmbOfFin hU).strictMono hab
  · obtain ⟨a, ha, rfl⟩ := mem_image.1 hx
    rw [show π a = _ from hπ ⟨a, ha⟩]
    exact orderEmbOfFin_mem U hU _
  · rw [card_image_of_injective _ π.injective, card_range, hU]

/-- The faces that an admissible exchange takes away or brings are those within `A ∪ Q`. -/
theorem mem_iff_of_isExchange (hK : IsFiniteComplex K) (hex : IsExchange K A Q)
    (hadm : IsAdmissible (some (n + 1)) K A Q) {t : Finset ℕ} :
    (t ∈ K ↔ (t ∈ K ∧ ¬A ⊆ t) ∨ (t ⊆ A ∪ Q ∧ ¬Q ⊆ t)) ∧
      (t ∈ exchange K A Q ↔ (t ∈ K ∧ ¬A ⊆ t) ∨ (t ⊆ A ∪ Q ∧ ¬A ⊆ t)) := by
  obtain ⟨-, hempty⟩ := hadm _ rfl
  have hsdiff : t ⊆ A ∪ Q → t \ Q ⊆ A := fun h x hx =>
    (mem_union.1 (h (mem_sdiff.1 hx).1)).resolve_right (mem_sdiff.1 hx).2
  refine ⟨⟨fun ht => ?_, ?_⟩, fun ht => ?_, ?_⟩
  · by_cases hA : A ⊆ t
    · refine Or.inr ⟨fun x hx => ?_, hex.not_subset hK ht⟩
      by_contra hx'
      rw [mem_union, not_or] at hx'
      exact singleton_ne_empty x (hempty {x} (disjoint_singleton_right.2 hx'.1)
        (disjoint_singleton_right.2 hx'.2)
        (hK.mem_of_subset ht (union_subset hA (singleton_subset_iff.2 hx))))
    · exact Or.inl ⟨ht, hA⟩
  · rintro (h | ⟨h, hQ⟩)
    · exact h.1
    · refine hK.mem_of_subset (hex.union_mem' hQ ?_) subset_union_right
      rw [union_eq_left.2 (hsdiff h)]
      exact hex.mem
  · rcases ht.2 with h | h
    · exact Or.inl ⟨h, ht.1⟩
    · exact Or.inr ⟨(ssubset_of_mem_exchange hK hempty ht.1 h).subset, ht.1⟩
  · rintro (h | ⟨h, hA⟩)
    · exact ⟨h.2, Or.inl h.1⟩
    · exact ⟨hA, Or.inr (by rw [union_eq_left.2 (hsdiff h)]; exact hex.mem)⟩

/-- **The signs of the two sides of an exchange** that keeps orientations and their boundary are
those of the boundary of one signed simplex, with opposite signs on the side brought in. -/
theorem exists_signs_of_exchange (hK : IsFiniteComplex K) (hex : IsExchange K A Q)
    (hadm : IsAdmissible (some (n + 1)) K A Q) (hω : IsOrientation n B K ω)
    (hω' : IsOrientation n B (exchange K A Q) ω') (hag : Agree A Q ω ω')
    (hbd : ∀ f : Fin n → ℕ, ∑ᶠ x, ω' (Fin.cons x f) = ∑ᶠ x, ω (Fin.cons x f))
    (hσ : ∀ g, Function.Injective g → univ.image g ∈ K → (natSign σ (List.ofFn g) : ℤ) = ω g)
    (hσ' : ∀ g, Function.Injective g → univ.image g ∈ exchange K A Q →
      (natSign σ' (List.ofFn g) : ℤ) = ω' g)
    {π : Equiv.Perm ℕ} (hπ : StrictMonoOn π (range (n + 2) : Set ℕ))
    (hπU : (range (n + 2)).image π = A ∪ Q) :
    ∃ ε : ℤˣ, ∀ i < n + 2,
      (π i ∈ Q → σ (((range (n + 2)).erase i).image π) = ε * (-1) ^ i) ∧
      (π i ∈ A → σ' (((range (n + 2)).erase i).image π) = -ε * (-1) ^ i) := by
  classical
  obtain ⟨hcard, -⟩ := hadm _ rfl
  have hU : (A ∪ Q).card = n + 2 := by rw [card_union_of_disjoint hex.disjoint, hcard]
  have hmem := fun t => mem_iff_of_isExchange (t := t) hK hex hadm
  have hzero : ∀ g, A ⊆ univ.image g → ω' g = 0 := fun g h => by_contra fun h0 =>
    ((hmem _).2.1 (hω'.mem_of_ne_zero g h0).2).elim (·.2 h) (·.2 h)
  have hzero' : ∀ g, Q ⊆ univ.image g → ω g = 0 := fun g h => by_contra fun h0 =>
    hex.not_subset hK (hω.mem_of_ne_zero g h0).2 h
  have hδ : IsTopCycle n (boundary (A ∪ Q)) fun g => ω g - ω' g := by
    refine ⟨fun g hg => ?_, (hω.finite.union hω'.finite).subset fun g hg => ?_,
      fun g τ => ?_, fun f => ?_⟩
    · by_cases hA : A ⊆ univ.image g
      · obtain ⟨hinj, hm⟩ := hω.mem_of_ne_zero g fun h0 => hg (by simp [h0, hzero g hA])
        rcases (hmem _).1.1 hm with h | h
        · exact absurd hA h.2
        · exact ⟨hinj, h.1, fun hs => h.2 (subset_union_right.trans hs)⟩
      by_cases hQ : Q ⊆ univ.image g
      · obtain ⟨hinj, hm⟩ := hω'.mem_of_ne_zero g fun h0 => hg (by simp [h0, hzero' g hQ])
        rcases (hmem _).2.1 hm with h | h
        · exact absurd hQ (hex.not_subset hK h.1)
        · exact ⟨hinj, h.1, fun hs => h.2 (subset_union_left.trans hs)⟩
      · exact absurd (sub_eq_zero.2 (hag g hA hQ).symm) hg
    · by_contra h
      simp only [Set.mem_union, Function.mem_support, not_or, not_not] at h
      exact hg (by simp [h.1, h.2])
    · simp only [hω.alternating g τ, hω'.alternating g τ, mul_sub]
    · rw [finsum_sub_distrib (Away.finite_support_cons hω.finite f)
        (Away.finite_support_cons hω'.finite f), hbd, sub_self]
  set δ : (Fin (n + 1) → ℕ) → ℤ := fun g => ω g - ω' g
  set τ : Finset ℕ → ℤˣ := fun F => if A ⊆ F then σ F else -σ' F with hτ
  have hτδ : ∀ g, Function.Injective g → univ.image g ∈ boundary (A ∪ Q) →
      (natSign τ (List.ofFn g) : ℤ) = δ g := by
    intro g hg hm
    by_cases hA : A ⊆ univ.image g
    · have hQ : ¬Q ⊆ univ.image g := fun hQ => hm.2 (union_subset hA hQ)
      show _ = ω g - ω' g
      rw [hzero g hA, sub_zero, ← hσ g hg ((hmem _).1.2 (Or.inr ⟨hm.1, hQ⟩))]
      simp only [natSign, hτ, toFinset_ofFn, if_pos hA]
    · have hQ : Q ⊆ univ.image g := by
        intro q hq
        by_contra hq'
        obtain ⟨a, ha, ha'⟩ := not_subset.1 hA
        have h2 : univ.image g ⊆ ((A ∪ Q).erase q).erase a := fun y hy =>
          mem_erase.2 ⟨fun e => ha' (e ▸ hy), mem_erase.2 ⟨fun e => hq' (e ▸ hy), hm.1 hy⟩⟩
        have := card_le_card h2
        rw [card_image_of_injective _ hg, card_univ, Fintype.card_fin, card_erase_of_mem
          (mem_erase.2 ⟨fun (e : a = q) => disjoint_left.1 hex.disjoint ha (e ▸ hq),
            mem_union_left _ ha⟩), card_erase_of_mem (mem_union_right _ hq), hU] at this
        omega
      show _ = ω g - ω' g
      rw [hzero' g hQ, zero_sub, ← hσ' g hg ((hmem _).2.2 (Or.inr ⟨hm.1, hA⟩))]
      simp only [natSign, hτ, toFinset_ofFn, if_neg hA, neg_mul, Units.val_neg]
  have hren : Pachner.rename π.symm (boundary (A ∪ Q)) = boundary (range (n + 2)) := by
    ext t
    constructor
    · rintro ⟨s, hs, rfl⟩
      have e : (A ∪ Q).image π.symm = range (n + 2) := by
        rw [← hπU, image_image, π.symm_comp_self, image_id]
      exact e ▸ (image_ssubset_image π.symm.injective).2 hs
    · intro ht
      refine ⟨t.image π, hπU ▸ (image_ssubset_image π.injective).2 ht, ?_⟩
      show (t.image π).image π.symm = t
      rw [image_image, π.symm_comp_self, image_id]
  have hcyc : IsCycleSigns n (boundary (range (n + 2))) (fun F => τ (F.image π))
      (pushCycle π.symm δ) := by
    refine ⟨hren ▸ hδ.push π.symm, fun g hg hm => ?_⟩
    show _ = δ (π ∘ g)
    have himg : univ.image (π ∘ g) = (univ.image g).image π := image_image.symm
    rw [← hτδ _ (π.injective.comp hg)
      (by rw [himg, ← hπU]; exact (image_ssubset_image π.injective).2 hm)]
    congr 1
    have hmono : StrictMonoOn π {a | a ∈ List.ofFn g} := hπ.mono fun a ha => hm.1 (by
      rw [← toFinset_ofFn]; exact List.mem_toFinset.2 ha)
    rw [show List.ofFn (π ∘ g) = (List.ofFn g).map π from List.map_ofFn.symm]
    simp only [natSign, toFinset_ofFn, inversions_map hmono]
    rw [show ((List.ofFn g).map π).toFinset = (univ.image g).image π by
      rw [← toFinset_ofFn]; ext x; simp]
  obtain ⟨ε, hε⟩ := hcyc.exists_boundary_range
  refine ⟨ε, fun i hi => ⟨fun hQ => ?_, fun hA => ?_⟩⟩ <;>
    have h := hε i hi <;> simp only [hτ] at h <;>
    rw [image_erase π.injective, hπU] at h ⊢
  · rwa [if_pos (subset_erase.2 ⟨subset_union_left, fun h' =>
      disjoint_left.1 hex.disjoint h' hQ⟩)] at h
  · rw [if_neg fun h' => notMem_erase _ _ (h' hA)] at h
    rw [neg_mul, ← h, neg_neg]

variable {D : DefectData.{u} n}

/-- Bordisms with one complex and the same maps on the vertices of the ends are one morphism. -/
theorem DefectBordism.toHom_eq_of_complex_eq {M N : DefectObj D} {W W' : DefectBordism M N}
    (hc : W'.complex = W.complex) (hi : Set.EqOn W'.inMap W.inMap M.complex.vertices)
    (ho : Set.EqOn W'.outMap W.outMap N.complex.vertices) : W.toHom = W'.toHom :=
  toHom_eq_toHom_iff.2 <| equivalent_iff_isoRelEnds.2 <|
    Prebordism.isoRelEnds_of_map (r := id) W.hasEnds (Set.injOn_id _)
      (hc.trans StratifiedComplex.map_id.symm) (fun _ hv => hi hv) fun _ hv => ho hv

/-- The dual on numbers of a finite complex is a decorated dual. -/
theorem OrbifoldLabels.isDual_of_natDual (A : OrbifoldLabels D) (hK : IsFiniteComplex K)
    {M N : DefectObj D} {W : DefectBordism M N} (h : W.complex = A.natDual 0 K hK (natSign σ)) :
    A.IsDual W.toHom := by
  obtain ⟨U, hU⟩ := hK.bounded
  let K' : PreAbstractSimplicialComplex (Fin (U.sup id + 1)) :=
    { faces := {t | t.image Fin.val ∈ K ∧ t.Nonempty}
      isRelLowerSet_faces := fun t ht => ⟨ht.2, fun s hs hne =>
        ⟨hK.mem_of_subset ht.1 (image_subset_image hs), hne⟩⟩ }
  have hK' : natFaces K' = K := by
    ext t
    constructor
    · rintro ⟨s, hs, rfl⟩
      rcases mem_augment.1 hs with rfl | h
      · exact hK.empty_mem
      · exact h.1
    · intro ht
      obtain ⟨s, rfl⟩ : ∃ s : Finset (Fin (U.sup id + 1)), s.image Fin.val = t :=
        ⟨univ.filter fun i => (i : ℕ) ∈ t, by
          ext x
          simp only [mem_image, mem_filter, mem_univ, true_and]
          exact ⟨fun ⟨i, hi, e⟩ => e ▸ hi, fun hx =>
            ⟨⟨x, Nat.lt_succ_of_le (le_sup (f := id) (hU t ht hx))⟩, hx, rfl⟩⟩⟩
      exact ⟨s, mem_augment.2 (s.eq_empty_or_nonempty.imp_right fun h => ⟨ht, h⟩), rfl⟩
  refine ⟨W, _, K', fun t => σ (t.image Fin.val), h.trans ?_, rfl⟩
  rw [A.dualComplex_eq_natDual K' _ (hK'.symm ▸ hK) (natSign σ) fun l => ?_]
  · simp only [hK']
  · rw [natSign, listingSign, inversions_map_of_strictMono Fin.val_strictMono]
    congr 2
    ext
    simp

namespace OrbifoldDatum

variable {k : Type w} [Field k]
  {Z : DefectObj D ⥤ ModuleCat.{w} k} [Z.Braided]

/-- The duals of oriented Pachner moves do not change the value. -/
theorem map_eq_map_of_move (O : OrbifoldDatum Z) {M N : DefectObj D} {f f' : M ⟶ N}
    (h : O.toOrbifoldLabels.Move f f') : Z.map f = Z.map f' := by
  obtain ⟨-, -, S, ε, ⟨E, hE⟩, B, B', U, hS, hS', rfl, hB, hBo, hB', hBo', rfl, rfl⟩ := h
  obtain ⟨⟨_, _⟩, P, P', rfl, hP, hPo, hP', hPo', hZ⟩ := O.map_move S hS hS' ε
  have h₀ (v : ℕ) (hv : v ∈ (𝟙_ (DefectObj D)).complex.vertices) : False :=
    (DefectObj.vertices_empty_eq (D := D) ▸ hv : v ∈ (∅ : Set ℕ))
  rw [DefectBordism.toHom_eq_of_complex_eq (hP.trans hB.symm) (fun v hv => (h₀ v hv).elim)
      (hPo.trans hBo.symm), DefectBordism.toHom_eq_of_complex_eq (hP'.trans hB'.symm)
      (fun v hv => (h₀ v hv).elim) (hPo'.trans hBo'.symm)]
  simp only [Functor.map_comp, Functor.Monoidal.map_whiskerLeft, hZ]

/-- **An admissible exchange that keeps the orientations, their boundary and the ends** changes the
bordism on the decorated dual by the dual of an oriented Pachner move. -/
theorem move_of_exchange (O : OrbifoldDatum Z) (hK : IsFiniteComplex K)
    (hB : IsFiniteComplex B) (hBK : B ⊆ K) (hex : IsExchange K A Q)
    (hadm : IsAdmissible (some (n + 1)) K A Q) (hA : A ∉ B) (hω : IsOrientation n B K ω)
    (hω' : IsOrientation n B (exchange K A Q) ω') (hag : Agree A Q ω ω')
    (hbd : ∀ f : Fin n → ℕ, ∑ᶠ x, ω' (Fin.cons x f) = ∑ᶠ x, ω (Fin.cons x f))
    (hσ : ∀ g, Function.Injective g → univ.image g ∈ K → (natSign σ (List.ofFn g) : ℤ) = ω g)
    (hσ' : ∀ g, Function.Injective g → univ.image g ∈ exchange K A Q →
      (natSign σ' (List.ofFn g) : ℤ) = ω' g)
    {M N : DefectObj D} (W W' : DefectBordism M N)
    (hW : W.complex = O.toOrbifoldLabels.natDual 0 K hK (natSign σ))
    (hW' : W'.complex =
      O.toOrbifoldLabels.natDual 0 _ (hK.exchange hex.nonempty_left Q) (natSign σ'))
    (hi : Set.EqOn W'.inMap W.inMap M.complex.vertices)
    (ho : Set.EqOn W'.outMap W.outMap N.complex.vertices)
    (hin : ∀ v ∈ M.complex.vertices, Finset.equivBitIndices (W.inMap v) ∈ B)
    (hout : ∀ v ∈ N.complex.vertices, Finset.equivBitIndices (W.outMap v) ∈ B) :
    O.toOrbifoldLabels.Move W.toHom W'.toHom := by
  classical
  set L := O.toOrbifoldLabels
  obtain ⟨hcard, -⟩ := hadm _ rfl
  have hU : (A ∪ Q).card = n + 2 := by rw [card_union_of_disjoint hex.disjoint, hcard]
  have hmem := fun t => mem_iff_of_isExchange (t := t) hK hex hadm
  obtain ⟨π, hπ, hπU⟩ := exists_perm_strictMonoOn hU
  obtain ⟨ε, hε⟩ := exists_signs_of_exchange hK hex hadm hω hω' hag hbd hσ hσ' hπ hπU
  set S : Finset (Fin (n + 2)) := univ.filter fun i => π (i : ℕ) ∈ Q with hS
  have hπmem : ∀ i : Fin (n + 2), π (i : ℕ) ∈ A ∪ Q := fun i =>
    hπU ▸ mem_image_of_mem _ (mem_range.2 i.isLt)
  have hSc : ∀ i, i ∈ Sᶜ ↔ π ((i : Fin (n + 2)) : ℕ) ∈ A := fun i => by
    simp only [hS, mem_compl, mem_filter, mem_univ, true_and]
    exact ⟨fun h => (mem_union.1 (hπmem i)).resolve_right h,
      fun h => disjoint_left.1 hex.disjoint h⟩
  -- a set within the vertices of the move lies on a side unless it holds the set of that side
  have hside : ∀ (T : Finset (Fin (n + 2))) (C : Finset ℕ), C ⊆ A ∪ Q →
      (∀ i, i ∈ T ↔ π (i : ℕ) ∈ C) → C.Nonempty → ∀ t : Finset ℕ,
      t ∈ Pachner.rename π (ballFaces n T) ↔ t ⊆ A ∪ Q ∧ ¬C ⊆ t := by
    intro T C hC hT hne t
    constructor
    · rintro ⟨s, hs, rfl⟩
      obtain ⟨hsub, he⟩ := mem_ballFaces.1 hs
      refine ⟨hπU ▸ image_subset_image hsub, fun hCs => ?_⟩
      rcases he with rfl | ⟨i, hi, his⟩
      · exact hne.ne_empty (subset_empty.1 (by simpa using hCs))
      · exact his (π.injective.mem_finset_image.1 (hCs ((hT i).1 hi)))
    · rintro ⟨ht, hCt⟩
      obtain ⟨s, hs, rfl⟩ := subset_image_iff.1 (hπU.symm ▸ ht)
      obtain ⟨x, hx, hxs⟩ := not_subset.1 hCt
      obtain ⟨j, hj, rfl⟩ := mem_image.1 (hπU.symm ▸ hC hx)
      exact ⟨s, mem_ballFaces.2 ⟨hs, Or.inr ⟨⟨j, mem_range.1 hj⟩, (hT _).2 hx,
        fun h => hxs (mem_image_of_mem _ h)⟩⟩, rfl⟩
  have hQ₁ := hside S Q subset_union_right (fun i => by simp [hS]) hex.nonempty_right
  have hA₁ := hside Sᶜ A subset_union_left hSc hex.nonempty_left
  have hne : S.Nonempty := by
    obtain ⟨q, hq⟩ := hex.nonempty_right
    obtain ⟨j, hj, rfl⟩ := mem_image.1 (hπU.symm ▸ mem_union_right A hq)
    exact ⟨⟨j, mem_range.1 hj⟩, mem_filter.2 ⟨mem_univ _, hq⟩⟩
  have hne' : S ≠ univ := fun e => by
    obtain ⟨a, ha⟩ := hex.nonempty_left
    obtain ⟨j, hj, rfl⟩ := mem_image.1 (hπU.symm ▸ mem_union_left Q ha)
    exact mem_compl.1 ((hSc ⟨j, mem_range.1 hj⟩).2 ha) (e.symm ▸ mem_univ _)
  obtain ⟨E, P, P', hE, hP, hPo, hP', hPo', -⟩ := O.map_move S hne hne' ε
  have hEf : ∀ u, u ∈ E.complex.faces ↔ IsNatChain (ballFaces n S ∩ ballFaces n Sᶜ) u :=
    fun u => by rw [hE]; exact L.mem_faces_seamComplex
  set R : Set (Finset ℕ) := {t | t ∈ K ∧ ¬A ⊆ t}
  have hR : IsFiniteComplex R :=
    ⟨⟨hK.empty_mem, fun h => hex.nonempty_left.ne_empty (subset_empty.1 h)⟩,
      fun hs hts => ⟨hK.mem_of_subset hs.1 hts, fun h => hs.2 (h.trans hts)⟩,
      hK.bounded.imp fun _ hU t ht => hU t ht.1⟩
  have hRR : L.natDual 0 R hR (natSign σ) = L.natDual 0 R hR (natSign σ') := by
    refine L.natDual_congr hR fun l hnd hl hlen => ?_
    obtain ⟨g, hg, rfl⟩ : ∃ g : Fin (n + 1) → ℕ, Function.Injective g ∧ List.ofFn g = l := by
      have e : l.length = n + 1 := by omega
      exact ⟨fun i => l.get (i.cast e.symm), hnd.injective_get.comp (Fin.cast_injective _),
        List.ext_getElem (by simp [e]) fun i h1 h2 => by rw [List.getElem_ofFn]; rfl⟩
    rw [toFinset_ofFn] at hl
    refine Units.ext ?_
    rw [hσ g hg hl.1, hσ' g hg ((hmem _).2.2 (Or.inl hl)), hag g hl.2 (hex.not_subset hK hl.1)]
  have hends : ∀ {X : DefectObj D} {m : ℕ → ℕ},
      (∀ t ∈ X.complex.faces, t.image m ∈ W.complex.faces) →
      (∀ v ∈ X.complex.vertices, Finset.equivBitIndices (m v) ∈ B) →
      ∀ t ∈ X.complex.faces, t.image m ∈ (L.natDual 0 R hR (natSign σ)).faces := by
    intro X m hface hmB t ht
    obtain ⟨hch, hc⟩ := (L.mem_faces_natDual).1 (hW ▸ hface t ht)
    refine (L.mem_faces_natDual).2 ⟨⟨hch.1, fun s hs => ?_, hch.2.2⟩, hc⟩
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hs
    obtain ⟨v, hv, rfl⟩ := mem_image.1 hy
    have hB' := hmB v (StratifiedComplex.mem_vertices_of_mem ht hv)
    exact ⟨⟨hBK hB', fun h => hA (hB.mem_of_subset hB' h)⟩, (hch.2.1 _ hs).2⟩
  have hin' := hends (fun t ht => Prebordism.image_in_mem_faces W.hasEnds ht) hin
  have hout' := hends (fun t ht => Prebordism.image_out_mem_faces W.hasEnds ht) hout
  have hinj := Finset.image_injective π.injective
  have h₁ := L.isPiece_natDual W P hP hPo hEf π hπ
    (fun i hi => (hε i i.isLt).1 (mem_filter.1 hi).2) hK hR
    (Set.ext fun t => (hmem t).1.trans (or_congr_right (hQ₁ t).symm))
    (fun t ht hR' => by
      obtain ⟨s, hs, e⟩ := (hA₁ _).2 ⟨((hQ₁ _).1 ⟨t, ht, rfl⟩).1, hR'.2⟩
      exact hinj e ▸ hs)
    (fun t ht ht' => ⟨(hmem _).1.2 (Or.inr ((hQ₁ _).1 ⟨t, ht, rfl⟩)),
      ((hA₁ _).1 ⟨t, ht', rfl⟩).2⟩)
    hW hin' hout'
  have h₂ := L.isPiece_natDual W' P' hP' hPo'
    (fun u => by rw [compl_compl, Set.inter_comm]; exact hEf u) π hπ
    (fun i hi => (hε i i.isLt).2 ((hSc i).1 hi)) (hK.exchange hex.nonempty_left Q) hR
    (Set.ext fun t => (hmem t).2.trans (or_congr_right (hA₁ t).symm))
    (fun t ht hR' => by
      obtain ⟨s, hs, e⟩ := (hQ₁ _).2 ⟨((hA₁ _).1 ⟨t, ht, rfl⟩).1, hex.not_subset hK hR'.1⟩
      rw [compl_compl]
      exact hinj e ▸ hs)
    (fun t ht ht' => by
      rw [compl_compl] at ht'
      exact ⟨(hmem _).1.2 (Or.inr ((hQ₁ _).1 ⟨t, ht', rfl⟩)), ((hA₁ _).1 ⟨t, ht, rfl⟩).2⟩)
    hW' (hRR ▸ fun t ht => (image_congr fun v hv =>
      hi (StratifiedComplex.mem_vertices_of_mem ht hv)).symm ▸ hin' t ht)
    (hRR ▸ fun t ht => (image_congr fun v hv =>
      ho (StratifiedComplex.mem_vertices_of_mem ht hv)).symm ▸ hout' t ht)
  rw [← hRR] at h₂
  obtain ⟨U, hU⟩ := h₁.exists_toHom_eq
  exact ⟨L.isDual_of_natDual hK hW, L.isDual_of_natDual _ hW', S, ε, E, P, P', U, hne, hne', hE, hP,
    hPo, hP', hPo', hU h₁ (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      (Prebordism.isoRelEnds_comp_cylinder P.hasEnds P.cone_out),
    hU h₂ hi ho (fun _ _ => rfl) (Prebordism.isoRelEnds_comp_cylinder P'.hasEnds P'.cone_out)⟩

end OrbifoldDatum

end DefectTQFT

end
