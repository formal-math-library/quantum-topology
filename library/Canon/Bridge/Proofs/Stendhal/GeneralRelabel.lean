import Canon.Other.Proofs.DiagramAlgebra.Stendhal.RightStrand
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.Relabel
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Stendhal.Relations

/-!
# Tensor product algebras along an injective map of colours

An injective map `f : J ↪ I` of colours pulls a Cartan datum, its parameters and the weights `lam`
back to `J`. The tensor product algebra of a content over `J` is then that of its image over `I`,
and the isomorphism commutes with adding a black strand at the far right.

## Main definitions

* `Canon.Stendhal.relabel`: the isomorphism.

## Main statements

* `Canon.Stendhal.relabel_addStrand`: it commutes with adding a strand.
-/

noncomputable section

namespace Canon.Stendhal

universe u v w

open FreeAlgebra (ι)
open KLR (map_evalPair map_dividedDiff algHom_ite swapAt_map)

variable {I : Type u} {J : Type w} {k : Type v} [CommRing k] {D : CartanDatum I}
  (P : KLRParameters D k) (f : J ↪ I) {ℓ : ℕ} (lam : Fin ℓ → I → ℕ)
  {ν : J →₀ ℕ} {ν' : I →₀ ℕ} (h : ν.mapDomain f = ν')

/-- The labels of the red strands on the colours `j`. -/
abbrev comapLabels : Fin ℓ → J → ℕ := fun m j => lam m (f j)

/-- Mapping colours keeps the number of red strands. -/
lemma redCount_map (l : List (Option J)) : redCount (l.map (Option.map f)) = redCount l := by
  induction l with
  | nil => rfl
  | cons p l ih => cases p <;> simp [redCount, ih]

/-- The image of a triple. -/
def tripleMap (w : Triple ν ℓ) : Triple ν' ℓ :=
  ⟨w.1.map (Option.map f), by
    rw [← Multiset.map_coe, w.2, Multiset.map_add, Multiset.map_replicate, ← h,
      ← Finsupp.toMultiset_map, Multiset.map_map, Multiset.map_map]
    rfl⟩

/-- Every triple of the image content is the image of exactly one triple. -/
lemma tripleMap_bijective : Function.Bijective (tripleMap (ℓ := ℓ) f h) := by
  have hinj : Function.Injective (Option.map f) := Option.map_injective f.injective
  refine ⟨fun s t e => Triple.ext (List.map_injective_iff.2 hinj (congrArg Triple.val e)),
    fun s => ?_⟩
  have hmem : ∀ p ∈ s.1, p ∈ Set.range (Option.map f) := fun p hp => by
    have hp' : p ∈ (s.1 : Multiset (Option I)) := hp
    rw [s.2, Multiset.mem_add, ← h, ← Finsupp.toMultiset_map] at hp'
    rcases hp' with hp' | hp'
    · simp only [Multiset.mem_map] at hp'
      obtain ⟨_, ⟨j, -, rfl⟩, rfl⟩ := hp'
      exact ⟨some j, rfl⟩
    · exact ⟨none, (Multiset.eq_of_mem_replicate hp').symm⟩
  obtain ⟨l, hl⟩ : s.1 ∈ Set.range (List.map (Option.map f)) := by rwa [Set.range_list_map]
  refine ⟨⟨l, Multiset.map_injective hinj ?_⟩, Triple.ext hl⟩
  rw [Multiset.map_coe, hl, s.2, Multiset.map_add, Multiset.map_replicate, ← h,
    ← Finsupp.toMultiset_map, Multiset.map_map, Multiset.map_map]
  rfl

/-- The triples of a content and of its image. -/
def tripleEquiv : Triple ν ℓ ≃ Triple ν' ℓ := Equiv.ofBijective _ (tripleMap_bijective f h)

/-- The strands of the image of a triple. -/
lemma tripleEquiv_val (w : Triple ν ℓ) : (tripleEquiv f h w).1 = w.1.map (Option.map f) := rfl

/-- The preimage of a triple has its strands. -/
lemma map_tripleEquiv_symm (w : Triple ν' ℓ) :
    ((tripleEquiv f h).symm w).1.map (Option.map f) = w.1 := by
  rw [← tripleEquiv_val f h, Equiv.apply_symm_apply]

/-- Swaps commute with the images of triples. -/
lemma tripleEquiv_swap (w : Triple ν ℓ) (a : ℕ) :
    tripleEquiv f h (w.swap a) = (tripleEquiv f h w).swap a :=
  Triple.ext (swapAt_map _ _ _).symm

/-- A triple is violated exactly when its image is. -/
lemma isViolated_tripleEquiv (w : Triple ν ℓ) :
    (tripleEquiv f h w).IsViolated ↔ w.IsViolated := by
  constructor
  · rintro ⟨i, l, hl⟩
    obtain ⟨p, m, hm, hp, -⟩ := List.map_eq_cons_iff.1 hl
    obtain ⟨j, rfl⟩ : ∃ j, p = some j := by cases p <;> simp at hp ⊢
    exact ⟨j, m, hm⟩
  · rintro ⟨j, l, hl⟩
    exact ⟨f j, l.map (Option.map f), by simp [tripleEquiv_val, hl]⟩

/-- Two strands have one black colour exactly when their images do. -/
lemma map_eq_black_iff (p q : Option J) :
    (p.map f = q.map f ∧ p.map f ≠ none) ↔ (p = q ∧ p ≠ none) := by
  cases p <;> cases q <;> simp [f.injective.eq_iff]

/-- The generators of a content and of its image. -/
def genEquiv : Gen ν ℓ ≃ Gen ν' ℓ := Equiv.sumCongr (tripleEquiv f h) (Equiv.refl _)

/-- The generators carry relations to relations. -/
lemma rel_genEquiv {b c : FreeAlgebra k (Gen ν ℓ)}
    (hr : Rel (P.comap f) (comapLabels f lam) ν b c) :
    Rel P lam ν' (FreeAlgebra.lift k (ι k ∘ genEquiv f h) b)
      (FreeAlgebra.lift k (ι k ∘ genEquiv f h) c) := by
  have hsize := KLR.size_eq_of_mapDomain_eq f h
  cases hr <;>
    simp only [map_mul, map_sub, map_zero, map_one, map_sum, map_pow, map_evalPair,
      map_dividedDiff, algHom_ite, FreeAlgebra.lift_ι_apply, Function.comp_apply, genEquiv,
      Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Equiv.refl_apply]
  case e_mul_e s t =>
    rw [← (tripleEquiv f h).apply_eq_iff_eq]
    exact .e_mul_e _ _
  case sum_e => rw [Equiv.sum_comp (tripleEquiv f h) fun s => ι k (Gen.e s)]; exact .sum_e
  case x_out a ha => exact .x_out a (hsize ▸ ha)
  case tau_out a ha => exact .tau_out a (hsize ▸ ha)
  case x_mul_e a s => exact .x_mul_e a _
  case tau_mul_e a s => rw [tripleEquiv_swap]; exact .tau_mul_e a _
  case x_red s l₁ l₂ hs =>
    simpa using Rel.x_red (P := P) (lam := lam) (tripleEquiv f h s) (l₁.map (Option.map f))
      (l₂.map (Option.map f)) (by simp [tripleEquiv_val, hs])
  case tau_red s l₁ l₂ hs =>
    simpa using Rel.tau_red (P := P) (lam := lam) (tripleEquiv f h s) (l₁.map (Option.map f))
      (l₂.map (Option.map f)) (by simp [tripleEquiv_val, hs])
  case x_mul_x a b => exact .x_mul_x a b
  case tau_mul_tau a b hab => exact .tau_mul_tau a b hab
  case tau_mul_x a b h1 h2 => exact .tau_mul_x a b h1 h2
  case tau_mul_x_left s l₁ l₂ p q hs =>
    have := Rel.tau_mul_x_left (P := P) (lam := lam) (tripleEquiv f h s)
      (l₁.map (Option.map f)) (l₂.map (Option.map f)) (p.map f) (q.map f)
      (by simp [tripleEquiv_val, hs])
    simp only [List.length_map] at this
    by_cases hc : p = q ∧ p ≠ none
    · rw [if_pos ((map_eq_black_iff f p q).2 hc)] at this; rw [if_pos hc]; exact this
    · rw [if_neg (mt (map_eq_black_iff f p q).1 hc)] at this; rw [if_neg hc]; exact this
  case x_mul_tau_left s l₁ l₂ p q hs =>
    have := Rel.x_mul_tau_left (P := P) (lam := lam) (tripleEquiv f h s)
      (l₁.map (Option.map f)) (l₂.map (Option.map f)) (p.map f) (q.map f)
      (by simp [tripleEquiv_val, hs])
    simp only [List.length_map] at this
    by_cases hc : p = q ∧ p ≠ none
    · rw [if_pos ((map_eq_black_iff f p q).2 hc)] at this; rw [if_pos hc]; exact this
    · rw [if_neg (mt (map_eq_black_iff f p q).1 hc)] at this; rw [if_neg hc]; exact this
  case tau_sq_black s l₁ l₂ i j hs =>
    simpa [KLRParameters.comap] using Rel.tau_sq_black (P := P) (lam := lam) (tripleEquiv f h s)
      (l₁.map (Option.map f)) (l₂.map (Option.map f)) (f i) (f j)
      (by simp [tripleEquiv_val, hs])
  case tau_sq_black_red s l₁ l₂ i m hs hm =>
    simpa using Rel.tau_sq_black_red (P := P) (lam := lam) (tripleEquiv f h s)
      (l₁.map (Option.map f)) (l₂.map (Option.map f)) (f i) m
      (by simp [tripleEquiv_val, hs]) (by simpa [redCount_map] using hm)
  case tau_sq_red_black s l₁ l₂ i m hs hm =>
    simpa using Rel.tau_sq_red_black (P := P) (lam := lam) (tripleEquiv f h s)
      (l₁.map (Option.map f)) (l₂.map (Option.map f)) (f i) m
      (by simp [tripleEquiv_val, hs]) (by simpa [redCount_map] using hm)
  case braid_black s l₁ l₂ i j l hs =>
    have := Rel.braid_black (P := P) (lam := lam) (tripleEquiv f h s)
      (l₁.map (Option.map f)) (l₂.map (Option.map f)) (f i) (f j) (f l)
      (by simp [tripleEquiv_val, hs])
    rcases eq_or_ne i l with rfl | hil
    · simpa [KLRParameters.comap] using this
    · simpa [hil, f.injective.ne hil] using this
  case braid_red_middle s l₁ l₂ i l m hs hm =>
    have := Rel.braid_red_middle (P := P) (lam := lam) (tripleEquiv f h s)
      (l₁.map (Option.map f)) (l₂.map (Option.map f)) (f i) (f l) m
      (by simp [tripleEquiv_val, hs]) (by simpa [redCount_map] using hm)
    rcases eq_or_ne i l with rfl | hil
    · simpa using this
    · simpa [hil, f.injective.ne hil] using this
  case braid_red_outer s l₁ l₂ p q r hs hpr =>
    have := Rel.braid_red_outer (P := P) (lam := lam) (tripleEquiv f h s)
      (l₁.map (Option.map f)) (l₂.map (Option.map f)) (p.map f) (q.map f) (r.map f)
      (by simp [tripleEquiv_val, hs]) (by simpa using hpr)
    simpa using this

/-- The generators carry relations back to relations. -/
lemma rel_genEquiv_symm {b c : FreeAlgebra k (Gen ν' ℓ)} (hr : Rel P lam ν' b c) :
    Rel (P.comap f) (comapLabels f lam) ν (FreeAlgebra.lift k (ι k ∘ (genEquiv f h).symm) b)
      (FreeAlgebra.lift k (ι k ∘ (genEquiv f h).symm) c) := by
  have hsize := KLR.size_eq_of_mapDomain_eq f h
  have hval := map_tripleEquiv_symm f h (ℓ := ℓ)
  have hswap (s : Triple ν' ℓ) (a : ℕ) :
      (tripleEquiv f h).symm (s.swap a) = ((tripleEquiv f h).symm s).swap a :=
    (tripleEquiv f h).injective (by rw [tripleEquiv_swap]; simp)
  cases hr <;>
    simp only [map_mul, map_sub, map_zero, map_one, map_sum, map_pow, map_evalPair,
      map_dividedDiff, algHom_ite, FreeAlgebra.lift_ι_apply, Function.comp_apply, genEquiv,
      Equiv.sumCongr_symm, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Equiv.refl_symm,
      Equiv.refl_apply]
  case e_mul_e s t =>
    rw [← (tripleEquiv f h).symm.apply_eq_iff_eq]
    exact .e_mul_e _ _
  case sum_e => rw [Equiv.sum_comp (tripleEquiv f h).symm fun s => ι k (Gen.e s)]; exact .sum_e
  case x_out a ha => exact .x_out a (hsize.symm ▸ ha)
  case tau_out a ha => exact .tau_out a (hsize.symm ▸ ha)
  case x_mul_e a s => exact .x_mul_e a _
  case tau_mul_e a s => rw [hswap]; exact .tau_mul_e a _
  case x_red s l₁ l₂ hs =>
    obtain ⟨m₁, m, hm, rfl, hm'⟩ := List.map_eq_append_iff.1 ((hval s).trans hs)
    obtain ⟨_ | _, m₂, rfl, hp, rfl⟩ := List.map_eq_cons_iff.1 hm' <;> simp at hp
    simpa using Rel.x_red (P := P.comap f) (lam := comapLabels f lam) _ m₁ m₂ hm
  case tau_red s l₁ l₂ hs =>
    obtain ⟨m₁, m, hm, rfl, hm'⟩ := List.map_eq_append_iff.1 ((hval s).trans hs)
    obtain ⟨_ | _, m', rfl, hp, hm''⟩ := List.map_eq_cons_iff.1 hm' <;> simp at hp
    obtain ⟨_ | _, m₂, rfl, hq, rfl⟩ := List.map_eq_cons_iff.1 hm'' <;> simp at hq
    simpa using Rel.tau_red (P := P.comap f) (lam := comapLabels f lam) _ m₁ m₂ hm
  case x_mul_x a b => exact .x_mul_x a b
  case tau_mul_tau a b hab => exact .tau_mul_tau a b hab
  case tau_mul_x a b h1 h2 => exact .tau_mul_x a b h1 h2
  case tau_mul_x_left s l₁ l₂ p q hs =>
    obtain ⟨m₁, m, hm, rfl, hm'⟩ := List.map_eq_append_iff.1 ((hval s).trans hs)
    obtain ⟨p, m', rfl, rfl, hm''⟩ := List.map_eq_cons_iff.1 hm'
    obtain ⟨q, m₂, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.1 hm''
    have := Rel.tau_mul_x_left (P := P.comap f) (lam := comapLabels f lam) _ m₁ m₂ p q hm
    simp only [List.length_map]
    by_cases hc : p = q ∧ p ≠ none
    · rw [if_pos hc] at this; rw [if_pos ((map_eq_black_iff f p q).2 hc)]; exact this
    · rw [if_neg hc] at this; rw [if_neg (mt (map_eq_black_iff f p q).1 hc)]; exact this
  case x_mul_tau_left s l₁ l₂ p q hs =>
    obtain ⟨m₁, m, hm, rfl, hm'⟩ := List.map_eq_append_iff.1 ((hval s).trans hs)
    obtain ⟨p, m', rfl, rfl, hm''⟩ := List.map_eq_cons_iff.1 hm'
    obtain ⟨q, m₂, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.1 hm''
    have := Rel.x_mul_tau_left (P := P.comap f) (lam := comapLabels f lam) _ m₁ m₂ p q hm
    simp only [List.length_map]
    by_cases hc : p = q ∧ p ≠ none
    · rw [if_pos hc] at this; rw [if_pos ((map_eq_black_iff f p q).2 hc)]; exact this
    · rw [if_neg hc] at this; rw [if_neg (mt (map_eq_black_iff f p q).1 hc)]; exact this
  case tau_sq_black s l₁ l₂ i j hs =>
    obtain ⟨m₁, m, hm, rfl, hm'⟩ := List.map_eq_append_iff.1 ((hval s).trans hs)
    obtain ⟨_ | i, m', rfl, hp, hm''⟩ := List.map_eq_cons_iff.1 hm' <;> simp at hp
    obtain ⟨_ | j, m₂, rfl, hq, rfl⟩ := List.map_eq_cons_iff.1 hm'' <;> simp at hq
    subst hp hq
    simpa [KLRParameters.comap] using
      Rel.tau_sq_black (P := P.comap f) (lam := comapLabels f lam) _ m₁ m₂ i j hm
  case tau_sq_black_red s l₁ l₂ i r hs hr =>
    obtain ⟨m₁, m, hm, rfl, hm'⟩ := List.map_eq_append_iff.1 ((hval s).trans hs)
    obtain ⟨_ | i, m', rfl, hp, hm''⟩ := List.map_eq_cons_iff.1 hm' <;> simp at hp
    obtain ⟨_ | _, m₂, rfl, hq, rfl⟩ := List.map_eq_cons_iff.1 hm'' <;> simp at hq
    subst hp
    simpa using Rel.tau_sq_black_red (P := P.comap f) (lam := comapLabels f lam) _ m₁ m₂ i r hm
      (by rwa [redCount_map] at hr)
  case tau_sq_red_black s l₁ l₂ i r hs hr =>
    obtain ⟨m₁, m, hm, rfl, hm'⟩ := List.map_eq_append_iff.1 ((hval s).trans hs)
    obtain ⟨_ | _, m', rfl, hp, hm''⟩ := List.map_eq_cons_iff.1 hm' <;> simp at hp
    obtain ⟨_ | i, m₂, rfl, hq, rfl⟩ := List.map_eq_cons_iff.1 hm'' <;> simp at hq
    subst hq
    simpa using Rel.tau_sq_red_black (P := P.comap f) (lam := comapLabels f lam) _ m₁ m₂ i r hm
      (by rwa [redCount_map] at hr)
  case braid_black s l₁ l₂ i j l hs =>
    obtain ⟨m₁, m, hm, rfl, hm'⟩ := List.map_eq_append_iff.1 ((hval s).trans hs)
    obtain ⟨_ | i, m', rfl, hp, hm''⟩ := List.map_eq_cons_iff.1 hm' <;> simp at hp
    obtain ⟨_ | j, m'', rfl, hq, hm'''⟩ := List.map_eq_cons_iff.1 hm'' <;> simp at hq
    obtain ⟨_ | l, m₂, rfl, hr, rfl⟩ := List.map_eq_cons_iff.1 hm''' <;> simp at hr
    subst hp hq hr
    have := Rel.braid_black (P := P.comap f) (lam := comapLabels f lam) _ m₁ m₂ i j l hm
    rcases eq_or_ne i l with rfl | hil
    · simpa [KLRParameters.comap] using this
    · simpa [hil, f.injective.ne hil] using this
  case braid_red_middle s l₁ l₂ i l r hs hc =>
    obtain ⟨m₁, m, hm, rfl, hm'⟩ := List.map_eq_append_iff.1 ((hval s).trans hs)
    obtain ⟨_ | i, m', rfl, hp, hm''⟩ := List.map_eq_cons_iff.1 hm' <;> simp at hp
    obtain ⟨_ | _, m'', rfl, hq, hm'''⟩ := List.map_eq_cons_iff.1 hm'' <;> simp at hq
    obtain ⟨_ | l, m₂, rfl, hl, rfl⟩ := List.map_eq_cons_iff.1 hm''' <;> simp at hl
    subst hp hl
    have := Rel.braid_red_middle (P := P.comap f) (lam := comapLabels f lam) _ m₁ m₂ i l r hm
      (by rwa [redCount_map] at hc)
    rcases eq_or_ne i l with rfl | hil
    · simpa using this
    · simpa [hil, f.injective.ne hil] using this
  case braid_red_outer s l₁ l₂ p q r hs hpr =>
    obtain ⟨m₁, m, hm, rfl, hm'⟩ := List.map_eq_append_iff.1 ((hval s).trans hs)
    obtain ⟨p, m', rfl, rfl, hm''⟩ := List.map_eq_cons_iff.1 hm'
    obtain ⟨q, m'', rfl, rfl, hm'''⟩ := List.map_eq_cons_iff.1 hm''
    obtain ⟨r, m₂, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.1 hm'''
    simpa using Rel.braid_red_outer (P := P.comap f) (lam := comapLabels f lam) _ m₁ m₂ p q r hm
      (by simpa using hpr)

open StendhalAlgebra (mk mk_rel lift lift_mk algHom_ext)

/-- The map from the algebra over `J`, on generators. -/
def relabelGen (g : Gen ν ℓ) : StendhalAlgebra P lam ν' := mk P lam ν' (ι k (genEquiv f h g))

/-- The map to the algebra over `J`, on generators. -/
def unlabelGen (g : Gen ν' ℓ) : StendhalAlgebra (P.comap f) (comapLabels f lam) ν :=
  mk (P.comap f) (comapLabels f lam) ν (ι k ((genEquiv f h).symm g))

/-- The extension of the map on generators to the free algebra. -/
lemma lift_relabelGen (b : FreeAlgebra k (Gen ν ℓ)) :
    FreeAlgebra.lift k (relabelGen P f lam h) b =
      mk P lam ν' (FreeAlgebra.lift k (ι k ∘ genEquiv f h) b) :=
  (DFunLike.congr_fun (FreeAlgebra.hom_ext (funext fun g => by simp [relabelGen]) :
    FreeAlgebra.lift k (relabelGen P f lam h) =
      (mk P lam ν').comp (FreeAlgebra.lift k (ι k ∘ genEquiv f h))) b)

/-- The extension of the inverse map on generators to the free algebra. -/
lemma lift_unlabelGen (b : FreeAlgebra k (Gen ν' ℓ)) :
    FreeAlgebra.lift k (unlabelGen P f lam h) b =
      mk (P.comap f) (comapLabels f lam) ν
        (FreeAlgebra.lift k (ι k ∘ (genEquiv f h).symm) b) :=
  (DFunLike.congr_fun (FreeAlgebra.hom_ext (funext fun g => by simp [unlabelGen]) :
    FreeAlgebra.lift k (unlabelGen P f lam h) =
      (mk (P.comap f) (comapLabels f lam) ν).comp
        (FreeAlgebra.lift k (ι k ∘ (genEquiv f h).symm))) b)

/-- The Stendhal algebra over pulled back data is that of the image content. -/
def stendhalRelabel :
    StendhalAlgebra (P.comap f) (comapLabels f lam) ν ≃ₐ[k] StendhalAlgebra P lam ν' :=
  AlgEquiv.ofAlgHom
    (lift (relabelGen P f lam h) fun _ _ hr => by
      rw [lift_relabelGen, lift_relabelGen]; exact mk_rel P lam ν' (rel_genEquiv P f lam h hr))
    (lift (unlabelGen P f lam h) fun _ _ hr => by
      rw [lift_unlabelGen, lift_unlabelGen]
      exact mk_rel (P.comap f) _ ν (rel_genEquiv_symm P f lam h hr))
    (algHom_ext (fun s => by simp [relabelGen, unlabelGen, StendhalAlgebra.e])
      (fun a => by simp [relabelGen, unlabelGen, StendhalAlgebra.x])
      fun a => by simp [relabelGen, unlabelGen, StendhalAlgebra.tau])
    (algHom_ext (fun s => by simp [relabelGen, unlabelGen, StendhalAlgebra.e])
      (fun a => by simp [relabelGen, unlabelGen, StendhalAlgebra.x])
      fun a => by simp [relabelGen, unlabelGen, StendhalAlgebra.tau])

/-- The isomorphism on vertical strands. -/
@[simp] lemma stendhalRelabel_e (w : Triple ν ℓ) :
    stendhalRelabel P f lam h (StendhalAlgebra.e (P.comap f) _ w) =
      StendhalAlgebra.e P lam (tripleEquiv f h w) :=
  lift_mk (relabelGen P f lam h) _ (Gen.e w)

/-- The isomorphism on dots. -/
@[simp] lemma stendhalRelabel_x (a : ℕ) :
    stendhalRelabel P f lam h (StendhalAlgebra.x (P.comap f) _ ν a) =
      StendhalAlgebra.x P lam ν' a :=
  lift_mk (relabelGen P f lam h) _ (Gen.x a)

/-- The isomorphism on crossings. -/
@[simp] lemma stendhalRelabel_tau (a : ℕ) :
    stendhalRelabel P f lam h (StendhalAlgebra.tau (P.comap f) _ ν a) =
      StendhalAlgebra.tau P lam ν' a :=
  lift_mk (relabelGen P f lam h) _ (Gen.tau a)

open TensorProductAlgebra (ofStendhal descend descend_ofStendhal e_eq_zero_of_isViolated
  ofStendhal_surjective)

/-- The tensor product algebra over pulled back data is that of the image content. -/
def relabel :
    TensorProductAlgebra (P.comap f) (comapLabels f lam) ν ≃ₐ[k]
      TensorProductAlgebra P lam ν' :=
  AlgEquiv.ofAlgHom
    (descend ((ofStendhal P lam ν').comp (stendhalRelabel P f lam h).toAlgHom) fun w hw => by
      simp only [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, stendhalRelabel_e]
      exact e_eq_zero_of_isViolated P lam ((isViolated_tripleEquiv f h w).2 hw))
    (descend ((ofStendhal (P.comap f) _ ν).comp (stendhalRelabel P f lam h).symm.toAlgHom)
      fun w hw => by
        simp only [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply]
        rw [show (stendhalRelabel P f lam h).symm (StendhalAlgebra.e P lam w) =
          StendhalAlgebra.e (P.comap f) _ ((tripleEquiv f h).symm w) from
            (AlgEquiv.symm_apply_eq _).2 (by simp)]
        refine e_eq_zero_of_isViolated (P.comap f) _ ((isViolated_tripleEquiv f h _).1 ?_)
        rwa [Equiv.apply_symm_apply])
    (AlgHom.ext fun r => by obtain ⟨r, rfl⟩ := ofStendhal_surjective P lam r; simp)
    (AlgHom.ext fun r => by
      obtain ⟨r, rfl⟩ := ofStendhal_surjective (P.comap f) (comapLabels f lam) r; simp)

/-- The isomorphism on a diagram. -/
@[simp] lemma relabel_ofStendhal (r : StendhalAlgebra (P.comap f) (comapLabels f lam) ν) :
    relabel P f lam h (ofStendhal (P.comap f) _ ν r) =
      ofStendhal P lam ν' (stendhalRelabel P f lam h r) :=
  descend_ofStendhal _ _ r

/-- The image of a triple followed by a strand is the image followed by the strand. -/
lemma tripleEquiv_appendBlack (j : J)
    (h' : (ν + Finsupp.single j 1).mapDomain f = ν' + Finsupp.single (f j) 1) (w : Triple ν ℓ) :
    tripleEquiv f h' (w.appendBlack j) = (tripleEquiv f h w).appendBlack (f j) :=
  Triple.ext (by simp [tripleEquiv_val, Triple.appendBlack])

/-- The idempotent of the triples that end in the added strand. -/
lemma lastBlack_idem (i : I) (w : Triple ν' ℓ) :
    (Placement.lastBlack ν' lam i).idem P w = StendhalAlgebra.e P lam (w.appendBlack i) :=
  Finset.sum_eq_single_of_mem (s := Finset.univ)
    (PUnit.unit : (Placement.lastBlack ν' lam i).Context) (Finset.mem_univ _)
    fun _ _ hne => absurd rfl hne

/-- The isomorphism commutes with adding a strand at the far right. -/
theorem relabel_addStrand (j : J)
    (h' : (ν + Finsupp.single j 1).mapDomain f = ν' + Finsupp.single (f j) 1)
    (r : TensorProductAlgebra (P.comap f) (comapLabels f lam) ν) :
    relabel P f lam h'
        (TensorProductAlgebra.addStrand ν (P.comap f) (comapLabels f lam) j r) =
      TensorProductAlgebra.addStrand ν' P lam (f j) (relabel P f lam h r) := by
  have hsize := KLR.size_eq_of_mapDomain_eq f h
  have hidem (w : Triple ν ℓ) : stendhalRelabel P f lam h'
      ((Placement.lastBlack ν (comapLabels f lam) j).idem (P.comap f) w) =
        (Placement.lastBlack ν' lam (f j)).idem P (tripleEquiv f h w) := by
    rw [lastBlack_idem, lastBlack_idem, stendhalRelabel_e, tripleEquiv_appendBlack f h]
  have hunit : stendhalRelabel P f lam h'
      ((Placement.lastBlack ν (comapLabels f lam) j).unit (P.comap f)) =
        (Placement.lastBlack ν' lam (f j)).unit P := by
    rw [← Placement.sum_idem, ← Placement.sum_idem, map_sum]
    exact Fintype.sum_equiv (tripleEquiv f h) _ _ hidem
  suffices key : ∀ r, stendhalRelabel P f lam h'
      ((Placement.lastBlack ν (comapLabels f lam) j).hom (P.comap f) r) =
        (Placement.lastBlack ν' lam (f j)).hom P (stendhalRelabel P f lam h r) by
    obtain ⟨r, rfl⟩ := ofStendhal_surjective (P.comap f) (comapLabels f lam) r
    rw [TensorProductAlgebra.addStrand_ofStendhal, relabel_ofStendhal, relabel_ofStendhal,
      TensorProductAlgebra.addStrand_ofStendhal, key]
  intro r
  induction r using StendhalAlgebra.induction with
  | algebraMap c =>
    rw [Algebra.algebraMap_eq_smul_one, map_smul, Placement.hom_one, map_smul, map_smul, map_one,
      map_smul, Placement.hom_one, hunit]
  | e w => rw [Placement.hom_e, stendhalRelabel_e, Placement.hom_e, hidem]
  | x a =>
    rcases lt_or_ge a (KLR.size ν + ℓ) with ha | ha
    · rw [Placement.hom_x _ _ ha, stendhalRelabel_x, Placement.hom_x _ _ (hsize ▸ ha), map_mul,
        hunit, stendhalRelabel_x]
      rfl
    · rw [StendhalAlgebra.x_out _ _ ha, map_zero, map_zero, map_zero, map_zero]
  | tau a =>
    rcases lt_or_ge (a + 1) (KLR.size ν + ℓ) with ha | ha
    · rw [Placement.hom_tau _ _ ha, stendhalRelabel_tau, Placement.hom_tau _ _ (hsize ▸ ha),
        map_mul, hunit, stendhalRelabel_tau]
      rfl
    · rw [StendhalAlgebra.tau_out _ _ ha, map_zero, map_zero, map_zero, map_zero]
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
  | mul a b ha hb => rw [map_mul, map_mul, map_mul, map_mul, ha, hb]

end Canon.Stendhal

end
