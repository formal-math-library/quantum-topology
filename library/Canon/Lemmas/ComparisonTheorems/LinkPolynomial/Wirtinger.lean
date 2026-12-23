/-
Presentations of link groups in the form of Wirtinger.
-/
import Canon.Lemmas.Alexander.FoxCalculus
import Canon.Lemmas.ComparisonTheorems.LinkPolynomial.MeridianPresentation
import Canon.Lemmas.Braid.StrandConjugator

/-!
# Presentations in the form of Wirtinger

In a Wirtinger presentation of the group of a link every relator is a word `a b⁻¹ c⁻¹ b` in three
generators: one generator is obtained from another by conjugation with a third.  A presentation in
which every relator makes one generator a conjugate of another by some word has such a
presentation beside it: the new generators are the elements that arise on the way, when the letters
of the word conjugate one after the other.  The Artin relators of a closed braid are of this kind,
so that the group of every link has a finite presentation by meridians in the form of Wirtinger.

## Main results

* `ComparisonTheorems.LinkPolynomial.exists_wirtinger_of_conj`: the passage from words to letters, for a
  presentation of any group.
* `ComparisonTheorems.LinkPolynomial.exists_wirtinger_presentation`: presentations of link groups by
  meridians in the form of Wirtinger.
* `ComparisonTheorems.LinkPolynomial.laurentMatrix_wirtinger`: the Fox matrix of such a presentation.
-/

open scoped Manifold
open Metric Knot

namespace ComparisonTheorems.LinkPolynomial

section Conj

variable {G : Type*} [Group G]

/-- The relators `a b⁻¹ c⁻¹ b` for all triples of elements `a`, `b`, `c` of a set `S` in a group
with `a = b⁻¹ c b`. -/
def wirtingerRelator (S : Set G)
    (t : {t : S × S × S // (t.1 : G) = (t.2.1 : G)⁻¹ * t.2.2 * t.2.1}) : FreeGroup S :=
  FreeGroup.of t.1.1 * (FreeGroup.of t.1.2.1)⁻¹ * (FreeGroup.of t.1.2.2)⁻¹ *
    FreeGroup.of t.1.2.1

/-- In the group presented by the relators of a set `S`, an equation `a = b⁻¹ c b` between elements
of `S` is an equation between the generators. -/
theorem of_eq_conj {S : Set G} {a b c : G} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (h : a = b⁻¹ * c * b) :
    (PresentedGroup.of ⟨a, ha⟩ : PresentedGroup (Set.range (wirtingerRelator S))) =
      (PresentedGroup.of ⟨b, hb⟩)⁻¹ * PresentedGroup.of ⟨c, hc⟩ * PresentedGroup.of ⟨b, hb⟩ := by
  have h1 : PresentedGroup.mk (Set.range (wirtingerRelator S))
      (wirtingerRelator S ⟨(⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩), h⟩) = 1 :=
    PresentedGroup.one_of_mem ⟨_, rfl⟩
  rw [wirtingerRelator, map_mul, map_mul, map_mul, map_inv, map_inv] at h1
  have h2 := eq_inv_of_mul_eq_one_left (by rwa [mul_assoc, mul_assoc] at h1)
  refine h2.trans ?_
  rw [mul_inv_rev, mul_inv_rev, inv_inv, inv_inv]
  rfl

variable {α ι : Type*} (r : ι → FreeGroup α) (E : PresentedGroup (Set.range r) ≃* G)

/-- The elements of `G` that arise from the generators of a presentation when the letters of the
words `u i` conjugate the generators `b i` one after the other, the last letter first. -/
def partialConjugates (b : ι → α) (u : ι → List (α × Bool)) : Set G :=
  (Set.range fun a => E (PresentedGroup.of a)) ∪
    ⋃ i, (fun v => E (PresentedGroup.mk _ (FreeGroup.mk v * FreeGroup.of (b i) *
      (FreeGroup.mk v)⁻¹))) '' {v | v ∈ (u i).tails}

/-- There are finitely many partial conjugates. -/
theorem finite_partialConjugates [Finite α] [Finite ι] (b : ι → α) (u : ι → List (α × Bool)) :
    (partialConjugates r E b u).Finite :=
  (Set.finite_range _).union
    (Set.finite_iUnion fun i => (List.finite_toSet (u i).tails).image _)

/-- A generator, as a partial conjugate. -/
theorem of_mem_partialConjugates (b : ι → α) (u : ι → List (α × Bool)) (a : α) :
    E (PresentedGroup.of a) ∈ partialConjugates r E b u :=
  Or.inl ⟨a, rfl⟩

/-- The conjugate of a generator by the end of a word, as a partial conjugate. -/
theorem conj_mem_partialConjugates (b : ι → α) (u : ι → List (α × Bool)) (i : ι)
    {v : List (α × Bool)} (hv : v <:+ u i) :
    E (PresentedGroup.mk _ (FreeGroup.mk v * FreeGroup.of (b i) * (FreeGroup.mk v)⁻¹)) ∈
      partialConjugates r E b u :=
  Or.inr (Set.mem_iUnion.2 ⟨i, v, (List.mem_tails _ _).2 hv, rfl⟩)

/-- In the group presented by the relators of the partial conjugates, conjugation of a generator by
the end of a word gives the corresponding partial conjugate. -/
theorem lift_conj_eq_of (b : ι → α) (u : ι → List (α × Bool)) (i : ι) {v : List (α × Bool)}
    (hv : v <:+ u i) {g : G} (hg : g ∈ partialConjugates r E b u)
    (h : E (PresentedGroup.mk _ (FreeGroup.mk v * FreeGroup.of (b i) * (FreeGroup.mk v)⁻¹)) = g) :
    FreeGroup.lift (fun a => (PresentedGroup.of ⟨_, of_mem_partialConjugates r E b u a⟩ :
        PresentedGroup (Set.range (wirtingerRelator (partialConjugates r E b u)))))
      (FreeGroup.mk v * FreeGroup.of (b i) * (FreeGroup.mk v)⁻¹) = PresentedGroup.of ⟨g, hg⟩ := by
  induction v generalizing g with
  | nil =>
    subst h
    simp only [← FreeGroup.one_eq_mk, one_mul, inv_one, mul_one, FreeGroup.lift_apply_of]
    rfl
  | cons c v ih =>
    obtain ⟨c, ε⟩ := c
    have hv' : v <:+ u i := (List.suffix_cons _ _).trans hv
    have hword : FreeGroup.mk ((c, ε) :: v) * FreeGroup.of (b i) *
        (FreeGroup.mk ((c, ε) :: v))⁻¹ = FreeGroup.mk [(c, ε)] *
          (FreeGroup.mk v * FreeGroup.of (b i) * (FreeGroup.mk v)⁻¹) *
            (FreeGroup.mk [(c, ε)])⁻¹ := by
      have hcons : FreeGroup.mk ((c, ε) :: v) = FreeGroup.mk [(c, ε)] * FreeGroup.mk v := by
        rw [FreeGroup.mul_mk, List.singleton_append]
      rw [hcons]
      group
    rw [hword] at h ⊢
    rw [map_mul, map_mul, map_inv, ih hv' (conj_mem_partialConjugates r E b u i hv') rfl]
    simp only [map_mul, map_inv] at h
    cases ε with
    | true =>
      have hc : FreeGroup.mk [(c, true)] = FreeGroup.of c := rfl
      rw [hc, FreeGroup.lift_apply_of, of_eq_conj (conj_mem_partialConjugates r E b u i hv')
        (of_mem_partialConjugates r E b u c) hg (by
          rw [← h, hc]
          change _ = (E (PresentedGroup.of c))⁻¹ * (E (PresentedGroup.of c) * _ *
            (E (PresentedGroup.of c))⁻¹) * E (PresentedGroup.of c)
          simp only [map_mul, map_inv]
          group)]
      group
    | false =>
      have hc : FreeGroup.mk [(c, false)] = (FreeGroup.of c)⁻¹ := rfl
      rw [hc, map_inv, FreeGroup.lift_apply_of, inv_inv]
      refine (of_eq_conj hg (of_mem_partialConjugates r E b u c)
        (conj_mem_partialConjugates r E b u i hv') ?_).symm
      rw [← h, hc]
      simp only [map_mul, map_inv, inv_inv]
      rfl

/-- **From words to letters.**  If every relator `r i` of a presentation says that a generator
`a i` is the conjugate of a generator `b i` by a word `u i`, the group is presented by the partial
conjugates and their relators `a b⁻¹ c⁻¹ b`. -/
theorem exists_mulEquiv_wirtingerRelator (a b : ι → α) (u : ι → List (α × Bool))
    (hr : ∀ i, r i = FreeGroup.of (a i) *
      (FreeGroup.mk (u i) * FreeGroup.of (b i) * (FreeGroup.mk (u i))⁻¹)⁻¹) :
    ∃ F : PresentedGroup (Set.range (wirtingerRelator (partialConjugates r E b u))) ≃* G,
      ∀ s, F (PresentedGroup.of s) = s := by
  have hf : ∀ x ∈ Set.range (wirtingerRelator (partialConjugates r E b u)),
      FreeGroup.lift (fun s : partialConjugates r E b u => (s : G)) x = 1 := by
    rintro _ ⟨⟨t, ht⟩, rfl⟩
    simp only [wirtingerRelator, map_mul, map_inv, FreeGroup.lift_apply_of, ht]
    group
  have hg : ∀ x ∈ Set.range r, FreeGroup.lift (fun c =>
      (PresentedGroup.of ⟨_, of_mem_partialConjugates r E b u c⟩ :
        PresentedGroup (Set.range (wirtingerRelator (partialConjugates r E b u))))) x = 1 := by
    rintro _ ⟨i, rfl⟩
    have h1 : PresentedGroup.mk (Set.range r) (r i) = 1 := PresentedGroup.one_of_mem ⟨i, rfl⟩
    rw [hr, map_mul, map_inv, mul_inv_eq_one] at h1
    rw [hr, map_mul, map_inv, lift_conj_eq_of r E b u i (List.suffix_refl _)
      (of_mem_partialConjugates r E b u (a i)) (congrArg E h1.symm), FreeGroup.lift_apply_of,
      mul_inv_cancel]
  let f := PresentedGroup.toGroup hf
  let g := PresentedGroup.toGroup hg
  have hfg : f.comp g = E.toMonoidHom := PresentedGroup.ext fun c => by
    rw [MonoidHom.comp_apply, PresentedGroup.toGroup.of, PresentedGroup.toGroup.of]
    rfl
  refine ⟨MonoidHom.toMulEquiv f (g.comp E.symm.toMonoidHom) (PresentedGroup.ext ?_) ?_,
    fun s => PresentedGroup.toGroup.of hf⟩
  · rintro ⟨s, hs⟩
    have h1 : f (PresentedGroup.of ⟨s, hs⟩) = s := PresentedGroup.toGroup.of hf
    change g (E.symm (f (PresentedGroup.of ⟨s, hs⟩))) = PresentedGroup.of ⟨s, hs⟩
    rw [h1]
    obtain ⟨c, rfl⟩ | hs' := id hs
    · rw [MulEquiv.symm_apply_apply]
      exact PresentedGroup.toGroup.of hg
    · obtain ⟨i, v, hv, rfl⟩ := Set.mem_iUnion.1 hs'
      rw [MulEquiv.symm_apply_apply]
      exact lift_conj_eq_of r E b u i ((List.mem_tails _ _).1 hv) hs rfl
  · ext x
    obtain ⟨p, rfl⟩ := E.surjective x
    change f (g (E.symm (E p))) = E p
    rw [MulEquiv.symm_apply_apply]
    exact DFunLike.congr_fun hfg p

/-- A partial conjugate is a conjugate of a generator. -/
theorem exists_conj_of_mem_partialConjugates {b : ι → α} {u : ι → List (α × Bool)} {s : G}
    (hs : s ∈ partialConjugates r E b u) :
    ∃ (g : G) (c : α), s = g * E (PresentedGroup.of c) * g⁻¹ := by
  obtain ⟨c, rfl⟩ | hs := hs
  · exact ⟨1, c, by simp⟩
  · obtain ⟨i, v, -, rfl⟩ := Set.mem_iUnion.1 hs
    refine ⟨E (PresentedGroup.mk _ (FreeGroup.mk v)), b i, ?_⟩
    simp only [map_mul, map_inv]
    rfl

/-- A presentation with finitely many generators and relators, with both numbered. -/
theorem exists_mulEquiv_presentedGroup_fin {σ κ : Type*} [Finite σ] [Finite κ]
    (r : κ → FreeGroup σ) (F : PresentedGroup (Set.range r) ≃* G) :
    ∃ (n k : ℕ) (eσ : σ ≃ Fin n) (eκ : Fin k ≃ κ)
      (F' : PresentedGroup (Set.range fun i => FreeGroup.freeGroupCongr eσ (r (eκ i))) ≃* G),
      ∀ s, F' (PresentedGroup.of (eσ s)) = F (PresentedGroup.of s) := by
  obtain ⟨n, ⟨eσ⟩⟩ := Finite.exists_equiv_fin σ
  obtain ⟨k, ⟨eκ⟩⟩ := Finite.exists_equiv_fin κ
  have h : FreeGroup.freeGroupCongr eσ '' Set.range r =
      Set.range fun i => FreeGroup.freeGroupCongr eσ (r (eκ.symm i)) := by
    rw [← Set.range_comp, ← eκ.symm.surjective.range_comp]
    rfl
  have key : ∀ T, FreeGroup.freeGroupCongr eσ '' Set.range r = T →
      ∃ F' : PresentedGroup T ≃* G,
        ∀ s, F' (PresentedGroup.of (eσ s)) = F (PresentedGroup.of s) := by
    rintro _ rfl
    refine ⟨(PresentedGroup.equivPresentedGroup _ eσ).symm.trans F, fun s => ?_⟩
    rw [MulEquiv.trans_apply, PresentedGroup.equivPresentedGroup_symm_apply_of,
      Equiv.symm_apply_apply]
  exact ⟨n, k, eσ, eκ.symm, key _ h⟩

/-- **A presentation in the form of Wirtinger.**  Let every relator `r i` of a finite presentation
of a group say that a generator `a i` is the conjugate of a generator `b i` by a word `u i`.  Then
the group has a finite presentation with relators `a b⁻¹ c⁻¹ b`, for generators `a`, `b`, `c`, all
of whose generators are conjugates of those of the given one. -/
theorem exists_wirtinger_of_conj [Finite α] [Finite ι] (a b : ι → α) (u : ι → FreeGroup α)
    (hr : ∀ i, r i = FreeGroup.of (a i) * (u i * FreeGroup.of (b i) * (u i)⁻¹)⁻¹) :
    ∃ (n k : ℕ) (r' : Fin k → FreeGroup (Fin n)) (E' : PresentedGroup (Set.range r') ≃* G),
      (∀ j, ∃ (g : G) (c : α), E' (PresentedGroup.of j) = g * E (PresentedGroup.of c) * g⁻¹) ∧
        ∀ i, ∃ a b c, r' i =
          FreeGroup.of a * (FreeGroup.of b)⁻¹ * (FreeGroup.of c)⁻¹ * FreeGroup.of b := by
  classical
  obtain ⟨F, hF⟩ := exists_mulEquiv_wirtingerRelator r E a b (fun i => (u i).toWord) fun i => by
    rw [hr, FreeGroup.mk_toWord]
  have := (finite_partialConjugates r E b fun i => (u i).toWord).to_subtype
  obtain ⟨n, k, eσ, eκ, F', hF'⟩ := exists_mulEquiv_presentedGroup_fin _ F
  refine ⟨n, k, _, F', fun j => ?_, fun i =>
    ⟨eσ (eκ i).1.1, eσ (eκ i).1.2.1, eσ (eκ i).1.2.2, ?_⟩⟩
  · obtain ⟨s, rfl⟩ := eσ.surjective j
    rw [hF', hF]
    exact exists_conj_of_mem_partialConjugates r E s.2
  · simp only [wirtingerRelator, map_mul, map_inv, FreeGroup.freeGroupCongr_apply,
      FreeGroup.map.of]

end Conj

/-- Every conjugate of a meridian of a component of a link is a meridian of that component. -/
theorem isMeridian_conj {μ : ℕ} {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) μ}
    {i : Fin μ} {x : L.complement} {g : FundamentalGroup L.complement x} (h : L.IsMeridian i g)
    (a : FundamentalGroup L.complement x) : L.IsMeridian i (a * g * a⁻¹) := by
  induction a using Quotient.inductionOn with
  | _ l =>
    have h' := h.map_path l
    rwa [FundamentalGroup.fundamentalGroupMulEquivOfPath_loop, MulAut.conj_apply] at h'

/-- **Presentations of link groups in the form of Wirtinger.**  The group of a link of the 3-sphere,
at every base point, has a finite presentation whose generators are positively oriented meridians
and whose relators have the form `a b⁻¹ c⁻¹ b` for generators `a`, `b`, `c`. -/
theorem exists_wirtinger_presentation {μ : ℕ}
    (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) μ) (x : L.complement) :
    ∃ (n k : ℕ) (r : Fin k → FreeGroup (Fin n))
      (E : PresentedGroup (Set.range r) ≃* FundamentalGroup L.complement x),
      (∀ j, ∃ i, L.IsMeridian i (E (PresentedGroup.of j))) ∧
        ∀ i, ∃ a b c, r i =
          FreeGroup.of a * (FreeGroup.of b)⁻¹ * (FreeGroup.of c)⁻¹ * FreeGroup.of b := by
  obtain ⟨l, m, β, hLl, hβ⟩ := exists_isClosure_of_link L
  obtain ⟨w, -, H⟩ := exists_meridian_presentation_of_isClosure hβ hLl
  obtain ⟨E, hE⟩ := H x
  obtain ⟨n, k, r, E', hE', hr⟩ := exists_wirtinger_of_conj _ E id (Braid.strandPerm w)
    (fun j => FreeGroup.lift (fun a => (FreeGroup.of a)⁻¹) (Braid.strandConjugator w j)) fun j => by
      simp only [Braid.artinRelator, Braid.artinWordEquiv_of_eq_strandConjugator, map_mul, map_inv,
        FreeGroup.lift_apply_of, inv_inv, mul_inv_rev, mul_assoc, id]
  refine ⟨n, k, r, E', fun j => ?_, hr⟩
  obtain ⟨g, c, h⟩ := hE' j
  obtain ⟨i, hi⟩ := hE c
  exact ⟨i, h ▸ isMeridian_conj hi g⟩

/-- **The Fox matrix of a presentation of Wirtinger's form**, with every generator replaced by `t`:
the row of a relator `a b⁻¹ c⁻¹ b` is the sum of `1` at `a`, `t⁻¹ - 1` at `b` and `-t⁻¹` at `c`. -/
theorem laurentMatrix_wirtinger {α ι : Type*} [DecidableEq α] (a b c : ι → α) :
    Alexander.laurentMatrix (fun i => FreeGroup.of (a i) * (FreeGroup.of (b i))⁻¹ *
        (FreeGroup.of (c i))⁻¹ * FreeGroup.of (b i))
      (FreeGroup.lift fun _ => Multiplicative.ofAdd 1) =
    Matrix.of fun i => Pi.single (a i) 1 + Pi.single (b i) (LaurentPolynomial.T (-1) - 1) -
      Pi.single (c i) (LaurentPolynomial.T (-1)) := by
  refine Matrix.ext fun i j => ?_
  rw [Alexander.laurentMatrix_row, Alexander.laurentRow_mul, Alexander.laurentRow_mul,
    Alexander.laurentRow_mul, Alexander.laurentRow_inv, Alexander.laurentRow_inv,
    Alexander.laurentRow_of, Alexander.laurentRow_of, Alexander.laurentRow_of]
  simp only [map_mul, map_inv, FreeGroup.lift_apply_of, toAdd_mul, toAdd_inv, toAdd_ofAdd,
    Pi.add_apply, Pi.smul_apply, Pi.neg_apply, Pi.sub_apply, smul_eq_mul, Matrix.of_apply,
    Pi.single_apply]
  rw [add_neg_cancel, zero_add, LaurentPolynomial.T_zero, mul_neg, ← mul_assoc,
    ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]
  split_ifs <;> ring

end ComparisonTheorems.LinkPolynomial
