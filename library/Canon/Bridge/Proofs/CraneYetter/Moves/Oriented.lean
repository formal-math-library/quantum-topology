import Canon.Bridge.Proofs.CraneYetter.Moves.Facets
import Canon.Bridge.Proofs.CraneYetter.Moves.Pseudo
import Canon.Bridge.Proofs.CraneYetter.Moves.Starring
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.GroupTheory.Perm.Fin

/-!
# Signed 4-simplices as oriented tuples

Signed vertex sets give the family of tuples that list a 4-simplex in an order of the sign that it
carries. For a coherent pseudo-manifold the family is closed, and a signed bistellar move is an
elementary move of the families.

## Main definitions

* `Canon.Pachner.tupleSign`: the sign of the order in which a tuple lists its vertices.
* `Canon.Pachner.orientedTuples`: the oriented tuples of signed 4-simplices.

## Main results

* `Canon.Pachner.IsPseudoFacets.coherent_signedMove`: moves keep coherence.
* `Canon.Pachner.IsPseudoFacets.isClosed_orientedTuples`: coherent signs give a closed family.
* `Canon.Pachner.SignedMove.exists_move`: a signed move is a move of the families.
-/

namespace Canon.Pachner

open Bistellar CraneYetter.Bridge

variable {V : Type*} [LinearOrder V] {n : ℕ}

/-- The sign of the permutation that lists the vertices of a tuple in increasing order. -/
def tupleSign (t : Fin n → V) : ℤˣ :=
  ∏ i, ∏ j ∈ Finset.Ioi i, if t i < t j then 1 else -1

/-- Permuting a tuple multiplies its sign by the sign of the permutation. -/
theorem tupleSign_comp {t : Fin n → V} (ht : Function.Injective t) (e : Equiv.Perm (Fin n)) :
    tupleSign (t ∘ e) = Equiv.Perm.sign e * tupleSign t := by
  let f : Fin n → Fin n → ℤ := fun i j => if t i < t j then 1 else if t j < t i then -1 else 0
  have hf : ∀ i j, f i j = -f j i := fun i j => by
    rcases lt_trichotomy (t i) (t j) with h | h | h <;> simp [f, h, h.not_gt]
  have off : ∀ i j, i ≠ j → ((if t i < t j then 1 else -1 : ℤˣ) : ℤ) = f i j := fun i j hij => by
    rcases (ht.ne hij).lt_or_gt with h | h <;> simp [f, h, h.not_gt]
  have key := e.prod_Ioi_comp_eq_sign_mul_prod hf
  refine Units.ext ?_
  simp only [tupleSign, Units.coe_prod, Units.val_mul, Function.comp_apply]
  refine Eq.trans ?_ (key.trans ?_)
  · exact Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j hj =>
      off _ _ (e.injective.ne (Finset.mem_Ioi.1 hj).ne)
  · exact congrArg _ (Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j hj =>
      (off _ _ (Finset.mem_Ioi.1 hj).ne).symm)

/-- The sign of a tuple with one more vertex in front. -/
theorem tupleSign_cons {s : Fin n → V} (hs : Function.Injective s) {v : V}
    (hv : v ∉ Finset.univ.image s) :
    tupleSign (Fin.cons v s : Fin (n + 1) → V) =
      (-1) ^ position (insert v (Finset.univ.image s)) v * tupleSign s := by
  simp only [tupleSign, Fin.prod_univ_succ, Fin.prod_Ioi_zero, Fin.prod_Ioi_succ, Fin.cons_zero,
    Fin.cons_succ]
  congr 1
  rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const, position,
    Finset.filter_insert, if_neg (lt_irrefl v), Finset.filter_image,
    Finset.card_image_of_injective _ hs]
  refine congrArg (fun m => (-1 : ℤˣ) ^ m) (congrArg Finset.card (Finset.filter_congr
    fun j _ => ?_))
  exact ⟨fun h => lt_of_le_of_ne (not_lt.1 h)
    fun e => hv (e ▸ Finset.mem_image_of_mem s (Finset.mem_univ j)), fun h => h.not_gt⟩

/-- Two injective tuples with the same vertices differ by a permutation. -/
theorem exists_comp_eq {t g : Fin n → V} (ht : Function.Injective t)
    (h : Finset.univ.image t = Finset.univ.image g) : ∃ e : Equiv.Perm (Fin n), g ∘ e = t := by
  have hmem : ∀ i, ∃ j, g j = t i := fun i => by
    obtain ⟨j, -, hj⟩ := Finset.mem_image.1 (h ▸ Finset.mem_image_of_mem t (Finset.mem_univ i))
    exact ⟨j, hj⟩
  choose e he using hmem
  have hinj : Function.Injective e := fun i k hik => ht (by rw [← he i, ← he k, hik])
  exact ⟨Equiv.ofBijective e (Finite.injective_iff_bijective.1 hinj), funext he⟩

/-- The tuples listing a signed 4-simplex in an order of its sign. -/
def orientedTuples (F : Finset (Finset V)) (σ : Finset V → ℤˣ) : Finset (Fin 5 → V) :=
  (F.biUnion fun f => Fintype.piFinset fun _ : Fin 5 => f).filter fun t =>
    Function.Injective t ∧ Finset.univ.image t ∈ F ∧ tupleSign t = σ (Finset.univ.image t)

variable {F : Finset (Finset V)} {σ : Finset V → ℤˣ}

/-- The oriented tuples. -/
theorem mem_orientedTuples {t : Fin 5 → V} :
    t ∈ orientedTuples F σ ↔ Function.Injective t ∧ Finset.univ.image t ∈ F ∧
      tupleSign t = σ (Finset.univ.image t) := by
  simp only [orientedTuples, Finset.mem_filter, Finset.mem_biUnion, Fintype.mem_piFinset,
    and_iff_right_iff_imp]
  exact fun h => ⟨_, h.2.1, fun i => Finset.mem_image_of_mem t (Finset.mem_univ i)⟩

/-- The vertices of a permuted tuple. -/
theorem image_comp_perm (t : Fin n → V) (e : Equiv.Perm (Fin n)) :
    Finset.univ.image (t ∘ e) = Finset.univ.image t := by
  rw [← Finset.image_image, Finset.image_univ_equiv]

/-- A sign differs from its negative. -/
theorem units_ne_neg_self (x : ℤˣ) : x ≠ -x :=
  (by decide : ∀ x : ℤˣ, x ≠ -x) x

namespace IsPseudoFacets

variable (hF : IsPseudoFacets F)
include hF

/-- Coherent signs give a closed family of oriented tuples. -/
theorem isClosed_orientedTuples (hσ : IsCoherent F σ) :
    Facets.IsClosed (orientedTuples F σ) := by
  refine ⟨fun t ht => (mem_orientedTuples.1 ht).1, fun t ht e he => ?_, fun t ht e he h => ?_,
    fun t ht => ?_⟩
  · obtain ⟨hi, hm, hs⟩ := mem_orientedTuples.1 ht
    refine mem_orientedTuples.2 ⟨hi.comp e.injective, ?_, ?_⟩
    · rwa [image_comp_perm]
    · rw [image_comp_perm, tupleSign_comp hi, he, one_mul, hs]
  · obtain ⟨hi, -, hs⟩ := mem_orientedTuples.1 ht
    have h' := (mem_orientedTuples.1 h).2.2
    rw [image_comp_perm, tupleSign_comp hi, he, hs, neg_one_mul] at h'
    exact units_ne_neg_self _ h'.symm
  obtain ⟨hi, hm, hs⟩ := mem_orientedTuples.1 ht
  set a := t 0
  set s := Fin.tail t
  have hti : Function.Injective s := hi.comp (Fin.succ_injective 4)
  have hsi : Function.Injective (s ∘ Equiv.swap (0 : Fin 4) 1) := hti.comp (Equiv.injective _)
  set τ := Finset.univ.image s with hτ
  have hτ' : Finset.univ.image (s ∘ Equiv.swap (0 : Fin 4) 1) = τ := image_comp_perm _ _
  have haτ : a ∉ τ := fun h => by
    obtain ⟨i, -, hi'⟩ := Finset.mem_image.1 h
    exact Fin.succ_ne_zero i (hi hi')
  have hcons : ∀ (v : V) (r : Fin 4 → V),
      Finset.univ.image (Fin.cons v r : Fin 5 → V) = insert v (Finset.univ.image r) := by
    intro v r
    ext x
    simp [Fin.exists_fin_succ, eq_comm]
  have himg : Finset.univ.image t = insert a τ := by rw [← Fin.cons_self_tail t, hcons]
  have hsgn : tupleSign t = (-1) ^ position (insert a τ) a * tupleSign s := by
    rw [← Fin.cons_self_tail t, tupleSign_cons hti haτ]
  rw [himg] at hm hs
  have hiff : ∀ v, (Fin.cons v (s ∘ Equiv.swap 0 1) : Fin 5 → V) ∈ orientedTuples F σ ↔
      v ∉ τ ∧ insert v τ ∈ F ∧
        faceSign σ (insert v τ) v = -faceSign σ (insert a τ) a := by
    intro v
    rw [mem_orientedTuples, Fin.cons_injective_iff, hcons, hτ']
    have hval : ∀ p q x y z : ℤˣ, q * z = x → (p * (-1 * z) = y ↔ y * p = -(x * q)) := by decide
    constructor
    · rintro ⟨⟨hv, -⟩, hvF, hvs⟩
      have hv' : v ∉ τ := fun h => by
        rw [← hτ'] at h
        obtain ⟨i, -, hi'⟩ := Finset.mem_image.1 h
        exact hv ⟨i, hi'⟩
      refine ⟨hv', hvF, (hval _ _ _ _ _ (hsgn.symm.trans hs)).1 ?_⟩
      rwa [tupleSign_cons hsi (by rwa [hτ']), hτ', tupleSign_comp hti,
        Equiv.Perm.sign_swap (by decide)] at hvs
    · rintro ⟨hv, hvF, hvs⟩
      refine ⟨⟨fun ⟨i, hi'⟩ => hv (hτ' ▸ hi' ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)),
        hsi⟩, hvF, ?_⟩
      rw [tupleSign_cons hsi (by rwa [hτ']), hτ', tupleSign_comp hti,
        Equiv.Perm.sign_swap (by decide)]
      exact (hval _ _ _ _ _ (hsgn.symm.trans hs)).2 hvs
  have hτc : τ.card = 4 := by
    rw [hτ, Finset.card_image_of_injective _ hti, Finset.card_univ, Fintype.card_fin]
  obtain ⟨g, hg, hga⟩ := Finset.exists_mem_ne (by
    rw [hF.tetrahedron τ hτc _ hm (Finset.subset_insert _ _)]
    omega : 1 < (F.filter fun g => τ ⊆ g).card) (insert a τ)
  obtain ⟨hgF, hτg⟩ := Finset.mem_filter.1 hg
  obtain ⟨v, hv⟩ : ∃ v, g \ τ = {v} := Finset.card_eq_one.1 (by
    rw [Finset.card_sdiff_of_subset hτg, hτc, hF.card_eq g hgF])
  have hvτ : v ∉ τ := (Finset.mem_sdiff.1 (hv ▸ Finset.mem_singleton_self v)).2
  have hgv : insert v τ = g := by
    rw [Finset.insert_eq, ← hv, Finset.sdiff_union_of_subset hτg]
  have hva : v ≠ a := fun e => hga (by rw [← hgv, e])
  refine ⟨v, (hiff v).2 ⟨hvτ, hgv ▸ hgF, hσ τ v a hvτ haτ hva (hgv ▸ hgF) hm⟩, fun x hx => ?_⟩
  obtain ⟨hxτ, hxF, hxs⟩ := (hiff x).1 hx
  by_contra hne
  have hxa : x ≠ a := fun e => units_ne_neg_self _ (e ▸ hxs)
  have ins : ∀ {p q : V}, p ∉ τ → insert p τ = insert q τ → p = q := fun hp e =>
    (Finset.mem_insert.1 (e ▸ Finset.mem_insert_self _ τ)).resolve_right hp
  have h3 : ({insert x τ, insert v τ, insert a τ} : Finset (Finset V)) ⊆
      F.filter fun g => τ ⊆ g := by
    simp [Finset.insert_subset_iff, hxF, hgv ▸ hgF, hm]
  have := Finset.card_le_card h3
  rw [hF.tetrahedron τ hτc _ hm (Finset.subset_insert _ _), Finset.card_eq_three.2
    ⟨_, _, _, fun e => hne (ins hxτ e), fun e => hxa (ins hxτ e), fun e => hva (ins hvτ e),
      rfl⟩] at this
  omega

/-- A signed move keeps the signs coherent. -/
theorem coherent_signedMove {F' : Finset (Finset V)} {σ' : Finset V → ℤˣ} (hσ : IsCoherent F σ)
    (h : SignedMove (F, σ) (F', σ')) : IsCoherent F' σ' := by
  obtain ⟨A, B, hm, -, hF', hsame, c, hB, hA⟩ := h
  dsimp only at hm hF' hsame hB hA
  subst hF'
  set U := A ∪ B with hU
  have hU6 : U.card = 6 := hm.card_eq
  -- the sign that a face of the 5-simplex induces
  have hpos : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → (-1 : ℤˣ) ^ position (U.erase x) y *
      (-1) ^ position (U.erase y) x = -((-1) ^ position U x * (-1) ^ position U y) := by
    intro x hx y hy hxy
    have e₁ := position_erase_add (a := y) hx
    have e₂ := position_erase_add (a := x) hy
    rw [← e₁, ← e₂, pow_add, pow_add]
    rcases hxy.lt_or_gt with h | h <;> simp [h, h.not_gt] <;>
      simp [mul_comm]
  have flip5 := (hF.flip hm).card_eq
  intro τ a b ha hb hab haF hbF
  have hτc : τ.card = 4 := by
    have := flip5 _ haF
    rw [Finset.card_insert_of_notMem ha] at this
    omega
  -- facets of the new family inside `U`
  have inU : ∀ x, x ∉ τ → insert x τ ∈ Bistellar.flip F A B → insert x τ ⊆ U →
      ∃ p ∈ A, insert x τ = U.erase p ∧ x ∈ U ∧ σ' (insert x τ) = -(c * (-1) ^ position U p) := by
    intro x hx hxF hxU
    obtain ⟨p, hpU, hpx⟩ : ∃ p ∈ U, p ∉ insert x τ := Finset.not_subset.1 fun h => by
      have := Finset.card_le_card h
      rw [flip5 _ hxF, hU6] at this
      omega
    have he : insert x τ = U.erase p := Finset.eq_of_subset_of_card_le
      (fun y hy => Finset.mem_erase.2 ⟨fun e => hpx (e ▸ hy), hxU hy⟩)
      (by rw [Finset.card_erase_of_mem hpU, hU6, flip5 _ hxF])
    have hpA : p ∈ A := by
      by_contra hpA
      rcases mem_flip.1 hxF with ⟨-, hno⟩ | hn
      · exact hno (mem_omitting.2 ⟨p, (Finset.mem_union.1 hpU).resolve_left hpA, he.symm⟩)
      · obtain ⟨q, hq, hq'⟩ := mem_omitting.1 hn
        rw [Finset.union_comm B A, ← hU, he] at hq'
        exact hpA (erase_injOn U (Finset.mem_union_left _ hq) hpU hq' ▸ hq)
    exact ⟨p, hpA, he, hxU (Finset.mem_insert_self x τ), he ▸ hA p hpA⟩
  -- a facet of the new family outside `U`
  have outU : ∀ x, x ∉ τ → insert x τ ∈ Bistellar.flip F A B → ¬ insert x τ ⊆ U →
      insert x τ ∈ F ∧ σ' (insert x τ) = σ (insert x τ) := by
    intro x hx hxF hxU
    rcases mem_flip.1 hxF with ⟨hxF, hno⟩ | hn
    · exact ⟨hxF, hsame _ hxF hno⟩
    · obtain ⟨q, -, hq⟩ := mem_omitting.1 hn
      exact absurd (hq ▸ (Finset.erase_subset q _).trans (Finset.union_comm B A ▸ le_rfl)) hxU
  by_cases haU : insert a τ ⊆ U <;> by_cases hbU : insert b τ ⊆ U
  · obtain ⟨p, hp, hpe, haU', hpσ⟩ := inU a ha haF haU
    obtain ⟨q, hq, hqe, hbU', hqσ⟩ := inU b hb hbF hbU
    have hpb : p = b := by
      by_contra h
      have : b ∈ U.erase p := Finset.mem_erase.2 ⟨Ne.symm h, hbU'⟩
      rw [← hpe, Finset.mem_insert] at this
      exact this.elim (fun e => hab e.symm) hb
    have hqa : q = a := by
      by_contra h
      have : a ∈ U.erase q := Finset.mem_erase.2 ⟨Ne.symm h, haU'⟩
      rw [← hqe, Finset.mem_insert] at this
      exact this.elim hab ha
    subst hpb hqa
    have h₁ := hpos q haU' p hbU' hab
    rw [faceSign, faceSign, hpσ, hqσ, hpe, hqe]
    exact (by decide : ∀ c x y P Q : ℤˣ, P * Q = -(x * y) →
      -(c * y) * Q = -(-(c * x) * P)) c _ _ _ _ h₁
  · obtain ⟨p, hp, hpe, haU', hpσ⟩ := inU a ha haF haU
    obtain ⟨hbF', hbσ⟩ := outU b hb hbF hbU
    have hpτ : p ∉ τ := fun h => Finset.notMem_erase p U (hpe ▸ Finset.mem_insert_of_mem h)
    have hpU : p ∈ U := Finset.mem_union_left _ hp
    have hpa : p ≠ a := fun e => Finset.notMem_erase p U (by
      rw [← hpe, e]; exact Finset.mem_insert_self a τ)
    have hpb : p ≠ b := fun e => hbU (Finset.insert_subset (e ▸ hpU)
      ((Finset.subset_insert a τ).trans haU))
    have hpτU : insert p τ = U.erase a := by
      refine Finset.eq_of_subset_of_card_le (fun y hy => ?_) ?_
      · rcases Finset.mem_insert.1 hy with rfl | hy
        · exact Finset.mem_erase.2 ⟨hpa, hpU⟩
        · exact Finset.mem_erase.2 ⟨fun e => ha (e ▸ hy), haU (Finset.mem_insert_of_mem hy)⟩
      · rw [Finset.card_erase_of_mem haU', hU6, Finset.card_insert_of_notMem hpτ, hτc]
    -- `a` is omitted by a removed 4-simplex, as there are two at `τ` only
    have haB : a ∈ B := by
      refine (Finset.mem_union.1 haU').resolve_left fun haA => ?_
      have hsub : ({insert a τ, insert b τ, insert p τ} : Finset (Finset V)) ⊆
          (Bistellar.flip F A B).filter fun g => τ ⊆ g := by
        have : insert p τ ∈ Bistellar.flip F A B := hpτU ▸ mem_flip.2 (Or.inr
          (mem_omitting.2 ⟨a, haA, by rw [Finset.union_comm B A]⟩))
        simp [Finset.insert_subset_iff, haF, hbF, this]
      have h3 := Finset.card_le_card hsub
      rw [(hF.flip hm).tetrahedron τ hτc _ haF (Finset.subset_insert _ _),
        Finset.card_eq_three.2 ⟨_, _, _, fun e => hab ((Finset.insert_inj ha).1 e), fun e =>
            hpa ((Finset.insert_inj ha).1 e).symm,
          fun e => hpb ((Finset.insert_inj hb).1 e).symm, rfl⟩] at h3
      omega
    have h₁ := hpos p hpU a haU' hpa
    have h₂ := hσ τ p b hpτ hb hpb (hpτU ▸ hm.mem a haB) hbF'
    rw [faceSign, faceSign, hpτU, hB a haB] at h₂
    rw [faceSign, faceSign, hpσ, hbσ, hpe]
    exact (by decide : ∀ c x y P Q s t : ℤˣ, P * Q = -(x * y) → c * y * Q = -(s * t) →
      -(c * x) * P = -(s * t)) c _ _ _ _ _ _ h₁ h₂
  · obtain ⟨p, hp, hpe, hbU', hpσ⟩ := inU b hb hbF hbU
    obtain ⟨haF', haσ⟩ := outU a ha haF haU
    have hpτ : p ∉ τ := fun h => Finset.notMem_erase p U (hpe ▸ Finset.mem_insert_of_mem h)
    have hpU : p ∈ U := Finset.mem_union_left _ hp
    have hpb : p ≠ b := fun e => Finset.notMem_erase p U (by
      rw [← hpe, e]; exact Finset.mem_insert_self b τ)
    have hpa : p ≠ a := fun e => haU (Finset.insert_subset (e ▸ hpU)
      ((Finset.subset_insert b τ).trans hbU))
    have hpτU : insert p τ = U.erase b := by
      refine Finset.eq_of_subset_of_card_le (fun y hy => ?_) ?_
      · rcases Finset.mem_insert.1 hy with rfl | hy
        · exact Finset.mem_erase.2 ⟨hpb, hpU⟩
        · exact Finset.mem_erase.2 ⟨fun e => hb (e ▸ hy), hbU (Finset.mem_insert_of_mem hy)⟩
      · rw [Finset.card_erase_of_mem hbU', hU6, Finset.card_insert_of_notMem hpτ, hτc]
    have hbB : b ∈ B := by
      refine (Finset.mem_union.1 hbU').resolve_left fun hbA => ?_
      have hsub : ({insert a τ, insert b τ, insert p τ} : Finset (Finset V)) ⊆
          (Bistellar.flip F A B).filter fun g => τ ⊆ g := by
        have : insert p τ ∈ Bistellar.flip F A B := hpτU ▸ mem_flip.2 (Or.inr
          (mem_omitting.2 ⟨b, hbA, by rw [Finset.union_comm B A]⟩))
        simp [Finset.insert_subset_iff, haF, hbF, this]
      have h3 := Finset.card_le_card hsub
      rw [(hF.flip hm).tetrahedron τ hτc _ haF (Finset.subset_insert _ _),
        Finset.card_eq_three.2 ⟨_, _, _, fun e => hab ((Finset.insert_inj ha).1 e), fun e =>
            hpa ((Finset.insert_inj ha).1 e).symm,
          fun e => hpb ((Finset.insert_inj hb).1 e).symm, rfl⟩] at h3
      omega
    have h₁ := hpos p hpU b hbU' hpb
    have h₂ := hσ τ p a hpτ ha hpa (hpτU ▸ hm.mem b hbB) haF'
    rw [faceSign, faceSign, hpτU, hB b hbB] at h₂
    rw [faceSign, faceSign, hpσ, haσ, hpe]
    exact (by decide : ∀ c x y P Q s t : ℤˣ, P * Q = -(x * y) → c * y * Q = -(s * t) →
      s * t = -(-(c * x) * P)) c _ _ _ _ _ _ h₁ h₂
  · obtain ⟨haF', haσ⟩ := outU a ha haF haU
    obtain ⟨hbF', hbσ⟩ := outU b hb hbF hbU
    have := hσ τ a b ha hb hab haF' hbF'
    rwa [faceSign, faceSign, haσ, hbσ]

end IsPseudoFacets

/-- A signed move is an elementary move of the families of oriented tuples. -/
theorem SignedMove.exists_move {F' : Finset (Finset V)} {σ' : Finset V → ℤˣ}
    (hF : IsPseudoFacets F) (h : SignedMove (F, σ) (F', σ')) :
    ∃ (w : Fin 6 → V) (S : Finset (Fin 6)), Facets.CanMove (orientedTuples F σ) w S ∧
      orientedTuples F' σ' = Facets.move (orientedTuples F σ) w S := by
  obtain ⟨A, B, hm, hA2, hF', hsame, c, hB, hA⟩ := h
  dsimp only at hm hF' hsame hB hA
  subst hF'
  set U := A ∪ B with hU
  set g : Fin 6 → V := ⇑(U.orderEmbOfFin hm.card_eq)
  have hgU : Finset.univ.image g = U := Finset.image_orderEmbOfFin_univ _ _
  have hgi : Function.Injective g := (U.orderEmbOfFin hm.card_eq).injective
  obtain ⟨w, hwi, hwU, hwc⟩ : ∃ w : Fin 6 → V, Function.Injective w ∧
      Finset.univ.image w = U ∧ tupleSign w = -c := by
    rcases Int.units_eq_one_or (tupleSign g * -c) with h | h
    · refine ⟨g, hgi, hgU, ?_⟩
      exact (by decide : ∀ x y : ℤˣ, x * y = 1 → x = y) _ _ h
    · refine ⟨g ∘ Equiv.swap 0 1, hgi.comp (Equiv.injective _),
        (image_comp_perm _ _).trans hgU, ?_⟩
      rw [tupleSign_comp hgi, Equiv.Perm.sign_swap (by decide)]
      exact (by decide : ∀ x y : ℤˣ, x * y = -1 → -1 * x = y) _ _ h
  have hwmem : ∀ i, w i ∈ U := fun i => hwU ▸ Finset.mem_image_of_mem w (Finset.mem_univ i)
  have hface : ∀ i : Fin 6, Finset.univ.image (w ∘ i.succAbove) = U.erase (w i) := by
    intro i
    refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx
      exact Finset.mem_erase.2 ⟨fun e => Fin.succAbove_ne i j (hwi e), hwmem _⟩
    · rw [Finset.card_erase_of_mem (hwmem i), hU, hm.card_eq,
        Finset.card_image_of_injective _ (hwi.comp Fin.succAbove_right_injective),
        Finset.card_univ, Fintype.card_fin]
  -- the sign of a face of `w`
  have hsign : ∀ (i : Fin 6) (e : Equiv.Perm (Fin 5)), tupleSign (w ∘ i.succAbove ∘ e) =
      Equiv.Perm.sign e * (-(c * (-1) ^ (i : ℕ) * (-1) ^ position U (w i))) := by
    intro i e
    have hi' := hwi.comp (Fin.succAbove_right_injective (p := i))
    have h₁ := tupleSign_comp hwi (Equiv.symm i.cycleRange)
    rw [← Fin.cons_removeNth_eq_comp_cycleRange_symm, tupleSign_cons (s := i.removeNth w) hi'
        (show w i ∉ Finset.univ.image (w ∘ i.succAbove) by
          rw [hface]; exact Finset.notMem_erase _ _),
      show Finset.univ.image (i.removeNth w) = U.erase (w i) from hface i,
      Finset.insert_erase (hwmem i), Equiv.Perm.sign_symm, Fin.sign_cycleRange, hwc] at h₁
    rw [← Function.comp_assoc, tupleSign_comp hi']
    congr 1
    exact (by decide : ∀ p q c x : ℤˣ, p * x = q * -c → x = -(c * q * p)) _ _ _ _ h₁
  let S : Finset (Fin 6) := Finset.univ.filter fun i => w i ∈ A
  have hS : ∀ i, i ∈ S ↔ w i ∈ A := fun i => by simp [S]
  have hSc : ∀ i, i ∈ Sᶜ ↔ w i ∈ B := fun i => by
    rw [Finset.mem_compl, hS]
    exact ⟨(Finset.mem_union.1 (hwmem i)).resolve_left,
      fun hb ha => Finset.disjoint_left.1 hm.disjoint ha hb⟩
  have hpre : ∀ x ∈ U, ∃ i, w i = x := fun x hx => by
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 (hwU.symm ▸ hx : x ∈ Finset.univ.image w)
    exact ⟨i, hi⟩
  -- the two sides
  have hside : ∀ (T : Finset (Fin 6)) (ε : ℤˣ) (t : Fin 5 → V),
      t ∈ Facets.side w T (fun i => (-1) ^ (i : ℕ) * ε) ↔
      Function.Injective t ∧ ∃ i ∈ T, Finset.univ.image t = U.erase (w i) ∧
        tupleSign t = -(ε * c) * (-1) ^ position U (w i) := by
    intro T ε t
    have alg : ∀ s p q e : ℤˣ, s = p * e → s * -(c * p * q) = -(e * c) * q :=
      (by decide : ∀ c s p q e : ℤˣ, s = p * e → s * -(c * p * q) = -(e * c) * q) c
    simp only [Facets.side, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, e, he, rfl⟩
      refine ⟨hwi.comp (Fin.succAbove_right_injective.comp e.injective), i, hi, ?_, ?_⟩
      · rw [← Function.comp_assoc, image_comp_perm, hface]
      · rw [hsign, alg _ _ _ _ he]
    · rintro ⟨ht, i, hi, himg, hts⟩
      obtain ⟨e, rfl⟩ := exists_comp_eq (g := w ∘ i.succAbove) ht
        (himg.trans (hface i).symm)
      refine ⟨i, hi, e, ?_, rfl⟩
      rw [Function.comp_assoc, hsign] at hts
      exact (by decide : ∀ s p q e c : ℤˣ, s * -(c * p * q) = -(e * c) * q → s = p * e)
        _ _ _ _ _ hts
  have hold' : ∀ t, t ∈ Facets.oldSide w S ↔ Function.Injective t ∧ ∃ b ∈ B,
      Finset.univ.image t = U.erase b ∧ tupleSign t = c * (-1) ^ position U b := by
    intro t
    have h := hside Sᶜ (-1) t
    simp only [← pow_succ, neg_one_mul, neg_neg] at h
    rw [Facets.oldSide, h]
    refine and_congr_right fun _ => ⟨fun ⟨i, hi, h'⟩ => ⟨w i, (hSc i).1 hi, h'⟩,
      fun ⟨b, hb, h'⟩ => ?_⟩
    obtain ⟨i, rfl⟩ := hpre b (Finset.mem_union_right _ hb)
    exact ⟨i, (hSc i).2 hb, h'⟩
  have hnew' : ∀ t, t ∈ Facets.newSide w S ↔ Function.Injective t ∧ ∃ a ∈ A,
      Finset.univ.image t = U.erase a ∧ tupleSign t = -(c * (-1) ^ position U a) := by
    intro t
    have h := hside S 1 t
    simp only [mul_one, one_mul, neg_mul] at h
    rw [Facets.newSide, h]
    refine and_congr_right fun _ => ⟨fun ⟨i, hi, h'⟩ => ⟨w i, (hS i).1 hi, h'⟩,
      fun ⟨a, ha, h'⟩ => ?_⟩
    obtain ⟨i, rfl⟩ := hpre a (Finset.mem_union_left _ ha)
    exact ⟨i, (hS i).2 ha, h'⟩
  have hcompl : ∀ t ∈ orientedTuples F σ, ∀ b ∈ B, Finset.univ.image t = U.erase b →
      t ∈ Facets.oldSide w S := by
    intro t ht b hb himg
    obtain ⟨hti, -, hts⟩ := mem_orientedTuples.1 ht
    exact (hold' t).2 ⟨hti, b, hb, himg, by rw [hts, himg, hB b hb]⟩
  obtain ⟨b₀, hb₀⟩ := hm.nonempty
  obtain ⟨a₀, ha₀⟩ := Finset.card_pos.1 (by omega : 0 < A.card)
  refine ⟨w, S, ⟨hwi, ?_, ?_, fun t ht => ?_, fun t ht hall => ?_, fun t ht => ?_⟩, ?_⟩
  · obtain ⟨i, rfl⟩ := hpre a₀ (Finset.mem_union_left _ ha₀)
    exact ⟨i, (hS i).2 ha₀⟩
  · obtain ⟨i, rfl⟩ := hpre b₀ (Finset.mem_union_right _ hb₀)
    exact ⟨i, (hSc i).2 hb₀⟩
  · obtain ⟨hti, b, hb, himg, hts⟩ := (hold' t).1 ht
    refine mem_orientedTuples.2 ⟨hti, himg ▸ hm.mem b hb, ?_⟩
    rw [hts, himg, hB b hb]
  · obtain ⟨-, htF, -⟩ := mem_orientedTuples.1 ht
    have hsub : A ⊆ Finset.univ.image t := fun x hx => by
      obtain ⟨i, rfl⟩ := hpre x (Finset.mem_union_left _ hx)
      obtain ⟨j, hj⟩ := hall i ((hS i).2 hx)
      exact hj ▸ Finset.mem_image_of_mem t (Finset.mem_univ j)
    obtain ⟨b, hb, he⟩ := mem_omitting.1 (hF.mem_omitting_of_subset hm hA2 htF hsub)
    exact hcompl t ht b hb he.symm
  · obtain ⟨b, hb, hbt⟩ := Finset.not_subset.1 (hm.not_face _ (mem_orientedTuples.1 ht).2.1)
    obtain ⟨i, rfl⟩ := hpre b (Finset.mem_union_right _ hb)
    exact ⟨i, (hSc i).2 hb, fun ⟨j, hj⟩ => hbt (hj ▸ Finset.mem_image_of_mem t (Finset.mem_univ j))⟩
  ext t
  simp only [Facets.move, Finset.mem_union, Finset.mem_sdiff, hnew', mem_orientedTuples]
  constructor
  · rintro ⟨hti, htm, hts⟩
    rcases mem_flip.1 htm with ⟨htF, hno⟩ | hn
    · refine Or.inl ⟨⟨hti, htF, hts.trans (hsame _ htF hno)⟩, fun ho => hno ?_⟩
      obtain ⟨-, b, hb, himg, -⟩ := (hold' t).1 ho
      exact mem_omitting.2 ⟨b, hb, himg.symm⟩
    · obtain ⟨a, ha, himg⟩ := mem_omitting.1 hn
      rw [Finset.union_comm B A, ← hU] at himg
      exact Or.inr ⟨hti, a, ha, himg.symm, hts.trans (himg ▸ hA a ha)⟩
  · rintro (⟨⟨hti, htF, hts⟩, hno⟩ | ⟨hti, a, ha, himg, hts⟩)
    · have hno' : Finset.univ.image t ∉ omitting A B := fun h => by
        obtain ⟨b, hb, he⟩ := mem_omitting.1 h
        exact hno (hcompl t (mem_orientedTuples.2 ⟨hti, htF, hts⟩) b hb he.symm)
      exact ⟨hti, mem_flip.2 (Or.inl ⟨htF, hno'⟩), hts.trans (hsame _ htF hno').symm⟩
    · refine ⟨hti, mem_flip.2 (Or.inr (mem_omitting.2 ⟨a, ha, ?_⟩)), ?_⟩
      · rw [Finset.union_comm B A, ← hU, himg]
      · rw [hts, himg, hA a ha]

end Canon.Pachner
