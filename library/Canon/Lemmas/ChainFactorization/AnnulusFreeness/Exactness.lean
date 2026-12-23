/-
Tensoring with a freely presented contravariant functor is exact.
-/
import Canon.Lemmas.ChainFactorization.AnnulusFreeness.Presentation

/-!
# Exactness of tensoring with a freely presented functor

For `P` presented freely modulo split units by weighted generators, `P ⊗_A N` is filtered by the
weight; on the graded pieces the differential is that of `N` modulo units, up to sign.  Hence
`N ↦ P ⊗_A N` takes every quasi-isomorphism of modules to a quasi-isomorphism, flat or not.  This
is Costello's lemma that his bimodule of discs and annuli is flat over the open category.

* `ChainFactorization.AnnulusFreeness.FreePresentation.component_coendD`: the graded differential.
* `ChainFactorization.AnnulusFreeness.FreePresentation.isHomologyIso_coendMapRight`: exactness.
-/

universe w u v

noncomputable section

namespace ChainFactorization.AnnulusFreeness

open CategoryTheory ChainDGCategory DGSymmetricMonoidalCategory DerivedExtension
open scoped DirectSum Classical

variable {R : Type w} [CommRing R] {A : Type u} [Category.{v} A] [Preadditive A] [Linear R A]
  [ChainDGCategory R A] [DGSymmetricMonoidalCategory R A]
  {P : ContravariantFunctor.{w, u, v, u} R A}

/-- Additive maps commute with signs. -/
theorem map_negOnePow_smul {M M' F : Type*} [AddCommGroup M] [AddCommGroup M'] [FunLike F M M']
    [AddMonoidHomClass F M M'] (f : F) (ε : ℤˣ) (x : M) : f (ε • x) = ε • f x := by
  simp [Units.smul_def]

namespace FreePresentation

variable (F : FreePresentation P) (N : LeftModule.{w, v, u, u} R A)
  {N' : LeftModule.{w, v, u, u} R A}

/-- The differential of `N` modulo units. -/
def pieceD (i : F.Index) : (F.Piece N i : Type _) →ₗ[R] F.Piece N i :=
  (F.unitImages N i).mapQ (F.unitImages N i) (N.d (F.target i))
    (degeneracies_le_comap fun j _ => F.d_comp_unitEnd N i j)

theorem pieceD_pieceMk (i : F.Index) (y : N.obj (F.target i)) :
    F.pieceD N i (F.pieceMk N i y) = F.pieceMk N i (N.d _ y) :=
  Submodule.mapQ_apply _ _ _ _

variable {N} in
/-- A morphism of modules intertwines the idempotents of the units. -/
theorem app_comp_unitEnd (φ : N ⟶ N') (i : F.Index) (j : Fin (F.numUnits i)) :
    φ.app (F.target i) ∘ₗ F.unitEnd N i j = F.unitEnd N' i j ∘ₗ φ.app (F.target i) :=
  LinearMap.ext fun x => φ.app_act _ x

variable {N} in
/-- The map of values modulo units of a morphism of modules. -/
def pieceMap (φ : N ⟶ N') (i : F.Index) : (F.Piece N i : Type _) →ₗ[R] F.Piece N' i :=
  (F.unitImages N i).mapQ (F.unitImages N' i) (φ.app (F.target i))
    (degeneracies_le_comap fun j _ => F.app_comp_unitEnd φ i j)

variable {N} in
theorem pieceMap_pieceMk (φ : N ⟶ N') (i : F.Index) (y : N.obj (F.target i)) :
    F.pieceMap φ i (F.pieceMk N i y) = F.pieceMk N' i (φ.app _ y) :=
  Submodule.mapQ_apply _ _ _ _

variable {N} in
/-- **Dividing by units keeps quasi-isomorphisms.** -/
theorem isHomologyIso_pieceMap {φ : N ⟶ N'} (hφ : quasiIso φ) (i : F.Index) :
    IsHomologyIso (F.pieceD N i) (F.pieceD N' i) (F.pieceMap φ i) :=
  IsHomologyIso.mapQ_degeneracies (hφ (F.target i)) (fun j _ => F.unitEnd_idem N i j)
    (F.unitEnd_pairwise N i) (fun j _ => F.unitEnd_idem N' i j) (F.unitEnd_pairwise N' i)
    (fun j _ => F.d_comp_unitEnd N i j) (fun j _ => F.d_comp_unitEnd N' i j)
    fun j _ => F.app_comp_unitEnd φ i j

/-- The part of an element of the tensor product at a generator. -/
def component (i : F.Index) : coendModule P N →ₗ[R] F.Piece N i :=
  DirectSum.component R F.Index (fun i => (F.Piece N i : Type _)) i ∘ₗ F.toSum N

theorem component_coendClass (i j : F.Index) (y : N.obj (F.target i)) :
    F.component N j (coendClass P N (F.target i) (F.gen i) y) =
      DirectSum.component R F.Index (fun i => (F.Piece N i : Type _)) j
        (DirectSum.lof R F.Index (fun i => (F.Piece N i : Type _)) i (F.pieceMk N i y)) := by
  rw [component, LinearMap.comp_apply, toSum_coendClass]

theorem component_coendClass_self (i : F.Index) (y : N.obj (F.target i)) :
    F.component N i (coendClass P N (F.target i) (F.gen i) y) = F.pieceMk N i y := by
  rw [component_coendClass, DirectSum.component.lof_self]

theorem component_coendClass_of_ne {i j : F.Index} (h : i ≠ j) (y : N.obj (F.target i)) :
    F.component N j (coendClass P N (F.target i) (F.gen i) y) = 0 := by
  simp [component_coendClass, DirectSum.component.of, h]

/-- The differential of a generator reaches only smaller weights. -/
theorem component_coendClass_d_gen {i j : F.Index} (h : F.weight i ≤ F.weight j)
    (y : N.obj (F.target i)) :
    F.component N j (coendClass P N (F.target i) (P.d _ (F.gen i)) y) = 0 := by
  refine (iSup₂_le fun k hk => ?_ : (⨆ (k : F.Index) (_ : F.weight k < F.weight i),
    LinearMap.range ((P.act (a := F.target i) (a' := F.target k)).flip (F.gen k))) ≤
      LinearMap.ker (F.component N j ∘ₗ (coendClass P N (F.target i)).flip y)) (F.d_gen i)
  rintro _ ⟨ψ, rfl⟩
  simp only [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.flip_apply, coendClass_act]
  exact F.component_coendClass_of_ne N (fun e => by subst e; omega) _

theorem component_ofSum (w : ⨁ i, F.Piece N i) (i : F.Index) :
    F.component N i (F.ofSum N w) = w i := by
  rw [component, LinearMap.comp_apply, show F.toSum N (F.ofSum N w) = w from
    (F.coendEquiv N).apply_symm_apply w]
  rfl

theorem eq_zero_of_component {z : coendModule P N} (h : ∀ i, F.component N i z = 0) : z = 0 :=
  (F.coendEquiv N).injective ((DFinsupp.ext h).trans (map_zero _).symm)

/-- **The graded differential**: above and at the top weight of an element, it is the differential
of `N` modulo units, up to the sign of the generator. -/
theorem component_coendD {z : coendModule P N} {n : ℕ}
    (hz : ∀ i, n < F.weight i → F.component N i z = 0) {i : F.Index} (hi : n ≤ F.weight i) :
    F.component N i (coendD P N z) =
      (F.degree i).negOnePow • F.pieceD N i (F.component N i z) := by
  obtain ⟨w, rfl⟩ : ∃ w, F.ofSum N w = z := ⟨_, (F.coendEquiv N).symm_apply_apply z⟩
  simp only [component_ofSum] at hz
  conv_lhs => rw [← DirectSum.sum_support_of w]
  rw [component_ofSum, map_sum, map_sum, map_sum]
  have term : ∀ j, w j ≠ 0 →
      F.component N i (coendD P N (F.ofSum N (DirectSum.of _ j (w j)))) =
        if j = i then (F.degree i).negOnePow • F.pieceD N i (w i) else 0 := fun j hj => by
    have hjn : F.weight j ≤ F.weight i := (not_lt.1 fun h => hj (hz j h)).trans hi
    obtain ⟨y, hy⟩ : ∃ y, F.pieceMk N j y = w j := Submodule.mkQ_surjective _ _
    rw [← hy, ← DirectSum.lof_eq_of R, ofSum_lof, coendD_coendClass P N (F.gen_mem j), map_add,
      component_coendClass_d_gen F N hjn, zero_add, map_negOnePow_smul]
    split_ifs with h
    · subst h
      rw [component_coendClass_self, ← hy, pieceD_pieceMk]
    · rw [component_coendClass_of_ne F N h, smul_zero]
  rw [Finset.sum_congr rfl fun j hj => term j (DFinsupp.mem_support_iff.1 hj), Finset.sum_ite_eq']
  by_cases h : w i = 0
  · simp [h]
  · simp [DFinsupp.mem_support_iff.2 h]

theorem component_coendMapRight (φ : N ⟶ N') (z : coendModule P N) (i : F.Index) :
    F.component N' i (coendMapRight P φ z) = F.pieceMap φ i (F.component N i z) := by
  obtain ⟨w, rfl⟩ : ∃ w, F.ofSum N w = z := ⟨_, (F.coendEquiv N).symm_apply_apply z⟩
  induction w using DirectSum.induction_on with
  | zero => simp
  | add w w' hw hw' => simp only [map_add, hw, hw']
  | of j q =>
    obtain ⟨y, rfl⟩ : ∃ y, F.pieceMk N j y = q := Submodule.mkQ_surjective _ _
    rw [← DirectSum.lof_eq_of R, ofSum_lof, coendMapRight_coendClass]
    by_cases h : j = i
    · subst h
      rw [component_coendClass_self, component_coendClass_self, pieceMap_pieceMk]
    · rw [component_coendClass_of_ne F N' h, component_coendClass_of_ne F N h, map_zero]

/-- The elements of weight less than `n`. -/
def weightBelow (n : ℕ) : Submodule R (coendModule P N) :=
  ⨅ (i : F.Index) (_ : n ≤ F.weight i), LinearMap.ker (F.component N i)

theorem mem_weightBelow {n : ℕ} {z : coendModule P N} :
    z ∈ F.weightBelow N n ↔ ∀ i, n ≤ F.weight i → F.component N i z = 0 := by
  simp [weightBelow, Submodule.mem_iInf]

/-- An element with prescribed parts of weight `n` inside a finite set of generators. -/
theorem exists_component_eq (s : Finset F.Index) (q : ∀ i, F.Piece N i) :
    ∃ a : coendModule P N, ∀ i, F.component N i a = if i ∈ s then q i else 0 := by
  refine ⟨F.ofSum N (∑ j ∈ s, DirectSum.of (fun i => (F.Piece N i : Type _)) j (q j)), fun i => ?_⟩
  rw [component_ofSum, DFinsupp.finsetSum_apply]
  by_cases h : i ∈ s
  · rw [if_pos h, Finset.sum_eq_single i (fun j _ hj => DirectSum.of_eq_of_ne _ _ _ hj.symm)
      (absurd h), DirectSum.of_eq_same]
  · rw [if_neg h]
    exact Finset.sum_eq_zero fun j hj => DirectSum.of_eq_of_ne _ _ _ fun e => h (e ▸ hj)

/-- **Exactness**: tensoring with a freely presented functor takes quasi-isomorphisms of modules
to quasi-isomorphisms. -/
theorem isHomologyIso_coendMapRight {N N' : LeftModule.{w, v, u, u} R A} (F : FreePresentation P)
    {φ : N ⟶ N'} (hφ : quasiIso φ) :
    IsHomologyIso (coendD P N) (coendD P N') (coendMapRight P φ) := by
  refine IsHomologyIso.of_filtration
    (LinearMap.ext fun z => (coendTensor P N).d_d (a := PUnit.unit) z)
    (LinearMap.ext fun z => (coendTensor P N').d_d (a := PUnit.unit) z)
    (LinearMap.ext fun z => (coendD_coendMapRight P φ z).symm) (F.weightBelow N) (F.weightBelow N')
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact (Submodule.eq_bot_iff _).2 fun z hz =>
      F.eq_zero_of_component N fun i => (F.mem_weightBelow N).1 hz i (Nat.zero_le _)
  · exact (Submodule.eq_bot_iff _).2 fun z hz =>
      F.eq_zero_of_component N' fun i => (F.mem_weightBelow N').1 hz i (Nat.zero_le _)
  · exact fun m n h z hz => (F.mem_weightBelow N).2 fun i hi =>
      (F.mem_weightBelow N).1 hz i (h.trans hi)
  · exact fun m n h z hz => (F.mem_weightBelow N').2 fun i hi =>
      (F.mem_weightBelow N').1 hz i (h.trans hi)
  · refine fun z => ⟨(F.toSum N z).support.sup F.weight + 1, (F.mem_weightBelow N).2 fun i hi => ?_⟩
    by_contra h
    exact absurd (Finset.le_sup (f := F.weight) (DFinsupp.mem_support_iff.2 h)) (by omega)
  · refine fun z => ⟨(F.toSum N' z).support.sup F.weight + 1,
      (F.mem_weightBelow N').2 fun i hi => ?_⟩
    by_contra h
    exact absurd (Finset.le_sup (f := F.weight) (DFinsupp.mem_support_iff.2 h)) (by omega)
  · intro n x hx
    refine (F.mem_weightBelow N').2 fun i hi => ?_
    rw [F.component_coendMapRight N φ, (F.mem_weightBelow N).1 hx i hi, map_zero]
  · intro n x hx hdx w hw hfx
    have hx' : ∀ i, n < F.weight i → F.component N i x = 0 := fun i hi =>
      (F.mem_weightBelow N).1 hx i hi
    have hw' : ∀ i, n < F.weight i → F.component N' i w = 0 := fun i hi =>
      (F.mem_weightBelow N').1 hw i hi
    have ex : ∀ i, ∃ a, n = F.weight i → F.component N i x = F.pieceD N i a := fun i => by
      by_cases hi : n = F.weight i
      · have h1 := (F.mem_weightBelow N).1 hdx i hi.le
        rw [F.component_coendD N hx' hi.le, smul_eq_zero_iff_eq] at h1
        have h2 := (F.mem_weightBelow N').1 hfx i hi.le
        rw [map_sub, F.component_coendMapRight N φ, F.component_coendD N' hw' hi.le,
          sub_eq_zero] at h2
        obtain ⟨a, ha⟩ := (F.isHomologyIso_pieceMap hφ i).2.1 _ h1
          ⟨(F.degree i).negOnePow • F.component N' i w, by rw [map_negOnePow_smul, h2]⟩
        exact ⟨a, fun _ => ha.symm⟩
      · exact ⟨0, fun h => absurd h hi⟩
    choose a ha using ex
    obtain ⟨b, hb⟩ := F.exists_component_eq N ((F.toSum N x).support.filter fun i => n = F.weight i)
      fun i => (F.degree i).negOnePow • a i
    have hb' : ∀ i, n < F.weight i → F.component N i b = 0 := fun i hi => by
      rw [hb, if_neg]; simp only [Finset.mem_filter]; omega
    refine ⟨b, (F.mem_weightBelow N).2 fun i hi => hb' i hi, (F.mem_weightBelow N).2 fun i hi => ?_⟩
    rw [map_sub, F.component_coendD N hb' hi, hb]
    split_ifs with h
    · rw [map_negOnePow_smul, smul_smul, Int.units_mul_self, one_smul,
        ha i (Finset.mem_filter.1 h).2, sub_self]
    · rw [map_zero, smul_zero, sub_zero]
      rcases hi.lt_or_eq with hlt | heq
      · exact hx' i hlt
      · by_contra hne
        exact h (Finset.mem_filter.2 ⟨DFinsupp.mem_support_iff.2 hne, heq⟩)
  · intro n z hz hdz
    have hz' : ∀ i, n < F.weight i → F.component N' i z = 0 := fun i hi =>
      (F.mem_weightBelow N').1 hz i hi
    have ex : ∀ i, ∃ x c, F.pieceD N i x = 0 ∧
        (n = F.weight i → F.component N' i z - F.pieceMap φ i x = F.pieceD N' i c) := fun i => by
      by_cases hi : n = F.weight i
      · have h1 := (F.mem_weightBelow N').1 hdz i hi.le
        rw [F.component_coendD N' hz' hi.le, smul_eq_zero_iff_eq] at h1
        obtain ⟨x, hx, c, hc⟩ := (F.isHomologyIso_pieceMap hφ i).2.2 _ h1
        exact ⟨x, c, hx, fun _ => hc.symm⟩
      · exact ⟨0, 0, map_zero _, fun h => absurd h hi⟩
    choose q c hq hc using ex
    obtain ⟨x, hx⟩ := F.exists_component_eq N
      ((F.toSum N' z).support.filter fun i => n = F.weight i) q
    obtain ⟨b, hb⟩ := F.exists_component_eq N'
      ((F.toSum N' z).support.filter fun i => n = F.weight i)
      fun i => (F.degree i).negOnePow • c i
    have hx' : ∀ i, n < F.weight i → F.component N i x = 0 := fun i hi => by
      rw [hx, if_neg]; simp only [Finset.mem_filter]; omega
    have hb' : ∀ i, n < F.weight i → F.component N' i b = 0 := fun i hi => by
      rw [hb, if_neg]; simp only [Finset.mem_filter]; omega
    refine ⟨x, (F.mem_weightBelow N).2 hx', (F.mem_weightBelow N).2 fun i hi => ?_, b,
      (F.mem_weightBelow N').2 hb', (F.mem_weightBelow N').2 fun i hi => ?_⟩
    · rw [F.component_coendD N hx' hi, hx]
      split_ifs <;> simp [hq]
    · rw [map_sub, map_sub, F.component_coendMapRight N φ, F.component_coendD N' hb' hi, hx, hb]
      split_ifs with h
      · rw [map_negOnePow_smul, smul_smul, Int.units_mul_self, one_smul,
          hc i (Finset.mem_filter.1 h).2, sub_self]
      · rw [map_zero, map_zero, smul_zero, sub_zero, sub_zero]
        rcases hi.lt_or_eq with hlt | heq
        · exact hz' i hlt
        · by_contra hne
          exact h (Finset.mem_filter.2 ⟨DFinsupp.mem_support_iff.2 hne, heq⟩)

end FreePresentation

end ChainFactorization.AnnulusFreeness
