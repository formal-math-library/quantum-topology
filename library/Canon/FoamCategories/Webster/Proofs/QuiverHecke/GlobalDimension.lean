/-
The modules of quiver Hecke algebras with nilpotent dots have bounded projective dimension.
-/
import Canon.FoamCategories.Webster.Proofs.QuiverHecke.CornerStep
import Canon.FoamCategories.Webster.Proofs.QuiverHecke.CyclotomicStep
import Canon.FoamCategories.Webster.Proofs.QuiverHecke.Layer
import Canon.FoamCategories.Webster.Proofs.QuiverHecke.SymmetricDots
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.Cyclotomic.Algebra
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.SmallWeights

/-!
# Finite projective resolutions over quiver Hecke algebras

If every non-zero weight `ν` has a colour `i` with `⟨ν, αᵢ^∨⟩ > 0`, the finite-dimensional
modules over `S ⊗ SizeAlgebra P n` on which the dots and the given elements `Z` of `S` are
nilpotent have bounded projective dimension, given such a bound for `S` and `Z`. The step from
`n` to `n + 1` strands is the cyclotomic one where that colour does not lead or is the only one,
and induction from the layer of `g` leading strands of that colour otherwise.

## Main results

* `FloerLinks.Webster.QuiverHecke.exists_forall_hasNilpotentBound`
* `FloerLinks.Webster.QuiverHecke.exists_hasNilpotentBound_sizeAlgebra`
-/

noncomputable section

namespace FloerLinks.Webster.QuiverHecke

open Canon.KLR Canon.KLR.SizeAlgebra CategoryTheory
open scoped TensorProduct

universe u v w

variable {I : Type u} [Fintype I] {D : Canon.CartanDatum I} {k : Type v} [Field k]
  {P : Canon.KLRParameters D k}
  {S : Type (max u v)} [Ring S] [Algebra k S] (Z : Set S)

attribute [local instance] Fintype.ofFinite

omit [Fintype I] in
/-- The algebra of no strands is the ground field. -/
theorem bijective_algebraMap_zero :
    Function.Bijective (algebraMap k (SizeAlgebra P 0)) := by
  classical
  let μ₀ : SizeWeight I 0 := ⟨0, by simp [size]⟩
  have huniq : ∀ μ : SizeWeight I 0, μ.1 = 0 := fun μ => by
    have h := μ.2
    rw [size, Multiset.card_eq_zero] at h
    exact Function.LeftInverse.injective Finsupp.toMultiset_toFinsupp
      (h.trans (map_zero Finsupp.toMultiset).symm)
  refine ⟨fun r s h => (algebraMap_bijective_of_weight_zero P (huniq μ₀)).1 (congrFun h μ₀),
    fun r => ?_⟩
  obtain ⟨c, hc⟩ := (algebraMap_bijective_of_weight_zero P (huniq μ₀)).2 (r μ₀)
  refine ⟨c, funext fun μ => ?_⟩
  obtain rfl : μ = μ₀ := Subtype.ext (huniq μ)
  exact hc

omit [Fintype I] in
/-- With no strands the bound of the spectator is kept. -/
theorem hasNilpotentBound_zero {b : ℕ} (h : HasNilpotentBound k S Z (b + 1)) :
    HasNilpotentBound k (S ⊗[k] SizeAlgebra P 0) (withDots P Z 0) (b + 1) := by
  let e₀ : k ≃ₐ[k] SizeAlgebra P 0 :=
    AlgEquiv.ofBijective (Algebra.ofId k _) bijective_algebraMap_zero
  let e : S ≃ₐ[k] S ⊗[k] SizeAlgebra P 0 :=
    (Algebra.TensorProduct.rid k k S).symm.trans (Algebra.TensorProduct.congr AlgEquiv.refl e₀)
  refine hasNilpotentBound_of_surjective (e : S →ₐ[k] S ⊗[k] SizeAlgebra P 0) e.surjective
    (hasRightSplitting_of_fintype (fun _ : Unit => 1) (LinearMap.pi fun _ => e.symm.toLinearMap)
      (fun y a _ => ?_) fun y => ?_)
    (Z := Z) (Z' := withDots P Z 0) (fun z hz => Set.mem_union_left _ ⟨z, hz, ?_⟩) h
  · show e.symm (y * e a) = e.symm y * a
    rw [map_mul, e.symm_apply_apply]
  · rw [Fintype.sum_unique, one_mul]
    show e (e.symm y) = y * e 1
    rw [e.apply_symm_apply, map_one, mul_one]
  · show z ⊗ₜ[k] (1 : SizeAlgebra P 0) = z ⊗ₜ[k] algebraMap k _ 1
    rw [map_one]

variable {g m : ℕ} {i : I}

variable (P S) in
/-- The projection from all weights of `g` strands to the weight `g·i`. -/
def leadProjection (g : ℕ) (i : I) :
    S ⊗[k] SizeAlgebra P g →ₐ[k] S ⊗[k] KLRAlgebra P (Finsupp.single i g) :=
  Algebra.TensorProduct.map (AlgHom.id k S)
    (Pi.evalAlgHom k (fun μ : SizeWeight I g => KLRAlgebra P μ.1)
      ⟨Finsupp.single i g, size_single⟩)

omit [Fintype I] in
/-- The spectator of the layer of `g` strands of colour `i` keeps the bound of `g` strands. -/
theorem hasNilpotentBound_leadProjection {b : ℕ}
    (h : HasNilpotentBound k (S ⊗[k] SizeAlgebra P g) (withDots P Z g) (b + 1)) :
    HasNilpotentBound k (S ⊗[k] KLRAlgebra P (Finsupp.single i g))
      (leadProjection P S g i '' withDots P Z g) (b + 1) := by
  classical
  let μ₀ : SizeWeight I g := ⟨Finsupp.single i g, size_single⟩
  let ev := Pi.evalAlgHom k (fun μ : SizeWeight I g => KLRAlgebra P μ.1) μ₀
  have hsplit : HasRightSplitting (ev : SizeAlgebra P g →ₙₐ[k] KLRAlgebra P μ₀.1) := by
    refine hasRightSplitting_of_fintype (fun _ : Unit => 1)
      (LinearMap.pi fun _ => LinearMap.single k (fun μ : SizeWeight I g => KLRAlgebra P μ.1) μ₀)
      (fun y a _ => ?_) fun y => ?_
    · show Pi.single μ₀ (y * a μ₀) = Pi.single μ₀ y * a
      funext μ
      rcases eq_or_ne μ μ₀ with rfl | hμ <;> simp [*]
    · rw [Fintype.sum_unique, one_mul]
      show (Pi.single μ₀ y : SizeAlgebra P g) μ₀ = y * 1
      rw [Pi.single_eq_same, mul_one]
  have heq : baseChangeMap (ev : SizeAlgebra P g →ₙₐ[k] KLRAlgebra P μ₀.1) S =
      (leadProjection P S g i : _ →ₙₐ[k] _) :=
    NonUnitalAlgHom.ext fun x => by
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul s r => rfl
      | add x y hx hy => rw [map_add, map_add, hx, hy]
  refine hasNilpotentBound_of_surjective (leadProjection P S g i) (fun y => ?_)
    (heq ▸ hsplit.baseChange S) (Z := withDots P Z g)
    (Z' := leadProjection P S g i '' withDots P Z g) (fun z hz => ⟨z, hz, rfl⟩) h
  induction y using TensorProduct.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | tmul s r => exact ⟨s ⊗ₜ Pi.single μ₀ r, by simp [leadProjection, μ₀]⟩
  | add x y hx hy =>
    obtain ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩ := And.intro hx hy
    exact ⟨x + y, map_add _ _ _⟩

variable (P S) in
/-- The layer algebra inside the algebra of `g + m` strands, with the spectator. -/
def layerMap (g m : ℕ) (i : I) :
    (S ⊗[k] KLRAlgebra P (Finsupp.single i g)) ⊗[k] SizeAlgebra P m →ₙₐ[k]
      S ⊗[k] SizeAlgebra P (g + m) :=
  (baseChangeMap (leadJuxtapose P g m i) S).comp
    ((Algebra.TensorProduct.assoc k k k S (KLRAlgebra P (Finsupp.single i g))
      (SizeAlgebra P m)).toAlgHom : _ →ₙₐ[k] _)

/-- The layer map on pure tensors. -/
theorem layerMap_tmul (s : S) (a : KLRAlgebra P (Finsupp.single i g)) (r : SizeAlgebra P m) :
    layerMap P S g m i ((s ⊗ₜ a) ⊗ₜ r) = s ⊗ₜ leadJuxtapose P g m i (a ⊗ₜ r) := rfl

/-- The image of the unit of the layer algebra. -/
theorem layerMap_one :
    layerMap P S g m i 1 = (1 : S) ⊗ₜ leading P (g + m) g i := by
  rw [Algebra.TensorProduct.one_def, Algebra.TensorProduct.one_def, layerMap_tmul,
    ← Algebra.TensorProduct.one_def, leadJuxtapose_one]

/-- The layer map keeps right splittings. -/
theorem hasRightSplitting_layerMap : HasRightSplitting (layerMap P S g m i) := by
  obtain ⟨ι, _, u, c, hc, hu, -⟩ := exists_leadJuxtapose_basis (P := P) g m i
  exact ((hasRightSplitting_of_fintype u c hc hu).baseChange S).comp_algEquiv _

/-- The dots of the layer algebra act on the layer as dots. -/
theorem exists_layerMap_eq_mul {M : Type (max u v)} [AddCommGroup M]
    [Module (S ⊗[k] SizeAlgebra P (g + m)) M] [Module k M]
    [IsScalarTower k (S ⊗[k] SizeAlgebra P (g + m)) M]
    (hM : ∀ z ∈ withDots P Z (g + m), IsNilpotent (Algebra.lsmul k k M z))
    {z : (S ⊗[k] KLRAlgebra P (Finsupp.single i g)) ⊗[k] SizeAlgebra P m}
    (hz : z ∈ withDots P (leadProjection P S g i '' withDots P Z g) m) :
    ∃ w, IsNilpotent (Algebra.lsmul k k M w) ∧
      layerMap P S g m i z = w * layerMap P S g m i 1 := by
  rcases hz with ⟨_, ⟨_, ⟨s, hs, rfl⟩ | ⟨a, rfl⟩, rfl⟩, rfl⟩ | ⟨b, rfl⟩
  · refine ⟨s ⊗ₜ 1, hM _ (Set.mem_union_left _ ⟨s, hs, rfl⟩), ?_⟩
    simp only [leadProjection, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one]
    rw [layerMap_tmul, layerMap_one, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
      ← Algebra.TensorProduct.one_def, leadJuxtapose_one]
  · simp only [leadProjection, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      Pi.evalAlgHom_apply]
    rcases lt_or_ge a g with ha | ha
    · refine ⟨1 ⊗ₜ X P a, hM _ (Set.mem_union_right _ ⟨a, rfl⟩), ?_⟩
      rw [X, layerMap_tmul, leadJuxtapose_x_one ha, layerMap_one,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    · refine ⟨0, by rw [map_zero]; exact IsNilpotent.zero, ?_⟩
      rw [X_out ha, Pi.zero_apply, TensorProduct.tmul_zero, TensorProduct.zero_tmul, map_zero,
        zero_mul]
  · refine ⟨1 ⊗ₜ X P (g + b), hM _ (Set.mem_union_right _ ⟨g + b, rfl⟩), ?_⟩
    show layerMap P S g m i (1 ⊗ₜ X P b) = _
    rw [layerMap_one, Algebra.TensorProduct.one_def, layerMap_tmul, leadJuxtapose_one_X,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul]

/-- A polynomial in the dots passes the unit of the layer algebra. -/
theorem exists_mul_layerMap_one_eq {r : SizeAlgebra P (g + m)}
    (hr : r ∈ Algebra.adjoin k (Set.range (X (n := g + m) P))) :
    ∃ a, (1 : S) ⊗ₜ[k] r * layerMap P S g m i 1 = layerMap P S g m i a := by
  induction hr using Algebra.adjoin_induction with
  | mem r hr =>
    obtain ⟨a, rfl⟩ := hr
    rw [layerMap_one, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    rcases lt_or_ge a g with ha | ha
    · exact ⟨(1 ⊗ₜ x P (Finsupp.single i g) a) ⊗ₜ 1,
        by rw [layerMap_tmul, leadJuxtapose_x_one ha]⟩
    · exact ⟨(1 ⊗ₜ 1) ⊗ₜ X P (a - g),
        by rw [layerMap_tmul, leadJuxtapose_one_X, Nat.add_sub_cancel' ha]⟩
  | algebraMap c =>
    exact ⟨c • 1, by
      rw [map_smul, Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul,
        ← Algebra.TensorProduct.one_def, smul_one_mul]⟩
  | add r r' _ _ hr hr' =>
    obtain ⟨⟨a, ha⟩, ⟨a', ha'⟩⟩ := And.intro hr hr'
    exact ⟨a + a', by rw [TensorProduct.tmul_add, add_mul, ha, ha', map_add]⟩
  | mul r r' _ _ hr hr' =>
    obtain ⟨⟨a, ha⟩, ⟨a', ha'⟩⟩ := And.intro hr hr'
    refine ⟨a * a', ?_⟩
    rw [show (1 : S) ⊗ₜ[k] (r * r') = (1 ⊗ₜ r) * (1 ⊗ₜ r') by simp, mul_assoc, ha', map_mul,
      ← ha, mul_assoc, ← map_mul, one_mul]

omit [Fintype I] in
/-- Over the ground field every module is projective. -/
theorem hasNilpotentBound_of_algEquiv_field {S : Type w} [Ring S] [Algebra k S] (e : k ≃ₐ[k] S) :
    HasNilpotentBound k S (∅ : Set S) 1 := fun M _ _ _ _ _ _ => by
  have : Module.Free S M := Module.Free.of_basis ((Module.Free.chooseBasis k M).mapCoeffs
    e.toRingEquiv fun r x => by
      show e r • x = r • x
      rw [show e r = r • 1 by rw [← map_one e, ← map_smul, smul_eq_mul, mul_one], smul_assoc,
        one_smul])
  exact hasProjectiveDimensionLT_succ_of_projective M 0

/-- A pure tensor of the spectator and an element of the layer. -/
theorem layerMap_assoc_symm (s : S)
    (t : KLRAlgebra P (Finsupp.single i g) ⊗[k] SizeAlgebra P m) :
    layerMap P S g m i ((Algebra.TensorProduct.assoc k k k S (KLRAlgebra P (Finsupp.single i g))
      (SizeAlgebra P m)).symm (s ⊗ₜ t)) = s ⊗ₜ leadJuxtapose P g m i t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a r => rfl
  | add t t' ht ht' => simp only [TensorProduct.tmul_add, map_add, ht, ht']

/-- The shuffle basis, with the spectator. -/
theorem exists_layerMap_span (g m : ℕ) (i : I) :
    ∃ (ι : Type u) (_ : Fintype ι) (u : ι → SizeAlgebra P (g + m)),
      (∀ y, ∃ a : ι → (S ⊗[k] KLRAlgebra P (Finsupp.single i g)) ⊗[k] SizeAlgebra P m,
        y * layerMap P S g m i 1 = ∑ j, ((1 : S) ⊗ₜ u j) * layerMap P S g m i (a j)) ∧
      ∀ j, (∃ z, ((1 : S) ⊗ₜ u j) * layerMap P S g m i 1 = layerMap P S g m i z) ∨
        layerMap P S g m i 1 * (((1 : S) ⊗ₜ u j) * layerMap P S g m i 1) =
          layerMap P S g m i 1 * (((1 : S) ⊗ₜ u j) * layerMap P S g m i 1) *
            layerMap P S g m i ((1 ⊗ₜ 1) ⊗ₜ colour P 0 i) := by
  obtain ⟨ι, hι, u, c, -, hu, hcase⟩ := exists_leadJuxtapose_basis (P := P) g m i
  refine ⟨ι, hι, u, fun y => ?_, fun j => ?_⟩
  · induction y using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | add y y' hy hy' =>
      obtain ⟨⟨a, ha⟩, ⟨a', ha'⟩⟩ := And.intro hy hy'
      exact ⟨a + a', by simp [add_mul, ha, ha', mul_add, Finset.sum_add_distrib]⟩
    | tmul s r =>
      refine ⟨fun j => (Algebra.TensorProduct.assoc k k k S _ _).symm (s ⊗ₜ c r j), ?_⟩
      simp only [layerMap_assoc_symm, layerMap_one, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
        mul_one, ← TensorProduct.tmul_sum, hu, leadJuxtapose_one]
  · simp only [layerMap_tmul, layerMap_one, leadJuxtapose_one_colour,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← leadJuxtapose_one]
    rcases hcase j with ⟨z, hz⟩ | hj
    · exact Or.inl ⟨(Algebra.TensorProduct.assoc k k k S _ _).symm (1 ⊗ₜ z),
        by rw [hz, layerMap_assoc_symm]⟩
    · rw [leadJuxtapose_one] at hj ⊢
      exact Or.inr (congrArg _ hj)

/-- An element of the spectator nilpotent on a module is so on the module induced from its layer. -/
theorem isNilpotent_lsmul_induced_spectator {M : Type (max u v)} [AddCommGroup M]
    [Module (S ⊗[k] SizeAlgebra P (g + m)) M] [Module k M]
    [IsScalarTower k (S ⊗[k] SizeAlgebra P (g + m)) M]
    {s : S} (hz' : IsNilpotent (Algebra.lsmul k k M (s ⊗ₜ[k] (1 : SizeAlgebra P (g + m)))))
    {ι : Type*} [Fintype ι] {u : ι → SizeAlgebra P (g + m)}
    (hu : ∀ y, ∃ a : ι → (S ⊗[k] KLRAlgebra P (Finsupp.single i g)) ⊗[k] SizeAlgebra P m,
      y * layerMap P S g m i 1 = ∑ j, ((1 : S) ⊗ₜ u j) * layerMap P S g m i (a j)) :
    IsNilpotent (Algebra.lsmul k k
      (Induced (layerMap P S g m i) (restricted (layerMap P S g m i) M))
      (s ⊗ₜ[k] (1 : SizeAlgebra P (g + m)))) := by
  refine isNilpotent_lsmul_induced_of_commute _ hu (fun j => ?_)
    (fun e => ⟨((s ^ e) ⊗ₜ 1) ⊗ₜ 1, ?_⟩) hz'
  · show _ * _ = _ * _
    simp
  · rw [Algebra.TensorProduct.tmul_pow, one_pow, layerMap_one, layerMap_tmul,
      ← Algebra.TensorProduct.one_def, leadJuxtapose_one, Algebra.TensorProduct.tmul_mul_tmul,
      mul_one, one_mul]

/-- The dots are nilpotent on a module `N` if the central polynomials in the dots that are
nilpotent on `M` are nilpotent on `N`. -/
theorem isNilpotent_lsmul_dot {l : ℕ} {M N : Type (max u v)} [AddCommGroup M]
    [Module (S ⊗[k] SizeAlgebra P l) M] [Module k M] [IsScalarTower k (S ⊗[k] SizeAlgebra P l) M]
    [AddCommGroup N] [Module (S ⊗[k] SizeAlgebra P l) N] [Module k N]
    [IsScalarTower k (S ⊗[k] SizeAlgebra P l) N]
    (hM : ∀ a, IsNilpotent (Algebra.lsmul k k M ((1 : S) ⊗ₜ[k] X (n := l) P a)))
    (h : ∀ c : SizeAlgebra P l, (∀ r, Commute c r) → c ∈ Algebra.adjoin k (Set.range (X P)) →
      IsNilpotent (Algebra.lsmul k k M ((1 : S) ⊗ₜ[k] c)) →
      IsNilpotent (Algebra.lsmul k k N ((1 : S) ⊗ₜ[k] c)))
    (p : ℕ) : IsNilpotent (Algebra.lsmul k k N ((1 : S) ⊗ₜ[k] X (n := l) P p)) := by
  rcases lt_or_ge p l with hp | hp
  swap
  · simp only [X_out hp, TensorProduct.tmul_zero, map_zero]
    exact IsNilpotent.zero
  obtain ⟨cd, hcomm, hmem, hnil, hrel⟩ := exists_central_dots (P := P) l
  let inc : SizeAlgebra P l →ₐ[k] S ⊗[k] SizeAlgebra P l := Algebra.TensorProduct.includeRight
  let L := (Algebra.lsmul (A := S ⊗[k] SizeAlgebra P l) k k N).comp inc
  refine isNilpotent_of_pow_eq_sum (c := fun j => L (cd j))
    (fun j => h _ (hcomm j) (hmem j)
      (hnil (Module.End k M) ((Algebra.lsmul k k M).comp inc) hM j))
    (fun i j => (hcomm i _).map L) (fun j => (hcomm j (X P p)).map L) ?_
  show L (X P p) ^ l = ∑ j, L (cd j) * L (X P p) ^ (j : ℕ)
  simp only [← map_pow, ← map_mul, ← map_sum, ← hrel p hp]

/-- The dots are nilpotent on the module induced from the layer. -/
theorem isNilpotent_lsmul_induced_dot {M : Type (max u v)} [AddCommGroup M]
    [Module (S ⊗[k] SizeAlgebra P (g + m)) M] [Module k M]
    [IsScalarTower k (S ⊗[k] SizeAlgebra P (g + m)) M]
    (hM : ∀ a, IsNilpotent (Algebra.lsmul k k M ((1 : S) ⊗ₜ[k] X (n := g + m) P a)))
    {ι : Type*} [Fintype ι] {u : ι → SizeAlgebra P (g + m)}
    (hu : ∀ y, ∃ a : ι → (S ⊗[k] KLRAlgebra P (Finsupp.single i g)) ⊗[k] SizeAlgebra P m,
      y * layerMap P S g m i 1 = ∑ j, ((1 : S) ⊗ₜ u j) * layerMap P S g m i (a j))
    (p : ℕ) : IsNilpotent (Algebra.lsmul k k
      (Induced (layerMap P S g m i) (restricted (layerMap P S g m i) M))
      ((1 : S) ⊗ₜ[k] X (n := g + m) P p)) := by
  refine isNilpotent_lsmul_dot hM (fun c hc hmem hnil => ?_) p
  refine isNilpotent_lsmul_induced_of_commute _ hu (fun l => ?_) (fun e => ?_) hnil
  · show _ * _ = _ * _
    simp [(hc (u l)).eq]
  · rw [Algebra.TensorProduct.tmul_pow, one_pow]
    exact exists_mul_layerMap_one_eq (pow_mem hmem e)

/-- The elements of the spectator and the dots are nilpotent on the induced module. -/
theorem isNilpotent_lsmul_induced {M : Type (max u v)} [AddCommGroup M]
    [Module (S ⊗[k] SizeAlgebra P (g + m)) M] [Module k M]
    [IsScalarTower k (S ⊗[k] SizeAlgebra P (g + m)) M]
    (hM : ∀ z ∈ withDots P Z (g + m), IsNilpotent (Algebra.lsmul k k M z))
    {ι : Type*} [Fintype ι] {u : ι → SizeAlgebra P (g + m)}
    (hu : ∀ y, ∃ a : ι → (S ⊗[k] KLRAlgebra P (Finsupp.single i g)) ⊗[k] SizeAlgebra P m,
      y * layerMap P S g m i 1 = ∑ j, ((1 : S) ⊗ₜ u j) * layerMap P S g m i (a j)) :
    ∀ z ∈ withDots P Z (g + m), IsNilpotent (Algebra.lsmul k k
      (Induced (layerMap P S g m i) (restricted (layerMap P S g m i) M)) z) := by
  rintro _ (⟨s, hs, rfl⟩ | ⟨p, rfl⟩)
  · exact isNilpotent_lsmul_induced_spectator (hM _ (Set.mem_union_left _ ⟨s, hs, rfl⟩)) hu
  · exact isNilpotent_lsmul_induced_dot (fun a => hM _ (Set.mem_union_right _ ⟨a, rfl⟩)) hu p

/-- **The step along the leading strands**: a module killed by `g + 1` leading strands of colour
`i` has the bound of the modules killed by `g` of them, plus one, if that is not less than the
bound of the layer algebra. -/
theorem hasProjectiveDimensionLT_of_leading {l : ℕ} (hl : g + m = l) (μ : SizeWeight I l) {d β : ℕ}
    (hA : HasNilpotentBound k ((S ⊗[k] KLRAlgebra P (Finsupp.single i g)) ⊗[k] SizeAlgebra P m)
      (withDots P (leadProjection P S g i '' withDots P Z g) m) (d + 1))
    (hdβ : d ≤ β)
    (hβ : ∀ (N : Type (max u v)) [AddCommGroup N] [Module (S ⊗[k] SizeAlgebra P l) N]
      [Module k N] [IsScalarTower k (S ⊗[k] SizeAlgebra P l) N] [FiniteDimensional k N],
      (∀ z ∈ withDots P Z l, IsNilpotent (Algebra.lsmul k k N z)) →
      (∀ x : N, ((1 : S) ⊗ₜ[k] weightIdem P l μ) • x = x) →
      (∀ x : N, ((1 : S) ⊗ₜ[k] leading P l g i) • x = 0) →
      HasProjectiveDimensionLT (ModuleCat.of (S ⊗[k] SizeAlgebra P l) N) β)
    (M : Type (max u v)) [AddCommGroup M] [Module (S ⊗[k] SizeAlgebra P l) M]
    [Module k M] [IsScalarTower k (S ⊗[k] SizeAlgebra P l) M] [FiniteDimensional k M]
    (hM : ∀ z ∈ withDots P Z l, IsNilpotent (Algebra.lsmul k k M z))
    (hμ : ∀ x : M, ((1 : S) ⊗ₜ[k] weightIdem P l μ) • x = x)
    (hkill : ∀ x : M, ((1 : S) ⊗ₜ[k] leading P l (g + 1) i) • x = 0) :
    HasProjectiveDimensionLT (ModuleCat.of (S ⊗[k] SizeAlgebra P l) M) (β + 1) := by
  subst hl
  have hAnil : ∀ z ∈ withDots P (leadProjection P S g i '' withDots P Z g) m,
      IsNilpotent (Algebra.lsmul k k (restricted (layerMap P S g m i) M) z) := fun z hz => by
    obtain ⟨w, hw, hzw⟩ := exists_layerMap_eq_mul Z hM hz
    exact isNilpotent_lsmul_restricted hzw hw
  have hI := hasProjectiveDimensionLT_induced (layerMap P S g m i) hasRightSplitting_layerMap
    (restricted (layerMap P S g m i) M) d (hA _ hAnil)
  obtain ⟨ι, _, u, hu, hcase⟩ := exists_layerMap_span (P := P) (S := S) g m i
  have := finiteDimensional_induced (layerMap P S g m i) hu
    (restricted (layerMap P S g m i) M)
  refine hasProjectiveDimensionLT_of_corner (layerMap P S g m i)
    (e := (1 : S) ⊗ₜ[k] weightIdem P (g + m) μ) (fun a => ?_)
    (by rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, weightIdem_mul_self])
    (hasProjectiveDimensionLT_of_ge _ (d + 1) (β + 1) (Nat.succ_le_succ hdβ))
    (isNilpotent_lsmul_induced Z hM hu)
    (map_one_smul_induced _ hu fun j => ?_)
    (fun N _ _ _ _ _ hN hμN hN0 => hβ N hN hμN fun x => by rw [← layerMap_one]; exact hN0 x)
    hM hμ
  · induction a using TensorProduct.induction_on with
    | zero => exact Commute.zero_right _
    | tmul s r =>
      show _ * _ = _ * _
      simp [(commute_weightIdem μ r).eq]
    | add a a' ha ha' => exact ha.add_right ha'
  · refine (hcase j).imp id fun h => ⟨_, fun x => ?_, h⟩
    rw [layerMap_tmul, leadJuxtapose_one_colour]
    exact hkill x

/-- A polynomial at the first dot that kills the strands of each colour kills the module. -/
theorem bottom_smul_eq_zero {n : ℕ} {M : Type (max u v)} [AddCommGroup M]
    [Module (S ⊗[k] SizeAlgebra P n) M] (a : I → Polynomial k)
    (h : ∀ (j : I) (x : M), ((1 : S) ⊗ₜ[k] Polynomial.aeval (X (n := n) P 0) (a j)) •
      ((1 : S) ⊗ₜ[k] colour (n := n) P 0 j) • x = 0) (x : M) :
    ((1 : S) ⊗ₜ[k] bottom (n := n) P a) • x = 0 := by
  simp only [bottom, TensorProduct.tmul_sum, Finset.sum_smul]
  refine Finset.sum_eq_zero fun j _ => ?_
  have := h j x
  rwa [smul_smul, Algebra.TensorProduct.tmul_mul_tmul, one_mul] at this

omit [Fintype I] in
/-- The colour of a strand is one of those of the weight. -/
theorem colour_mul_weightIdem_eq_zero {n : ℕ} {μ : SizeWeight I n} {j : I} (hj : μ.1 j = 0)
    (a : ℕ) : colour P a j * weightIdem P n μ = 0 := by
  classical
  funext ν
  rcases eq_or_ne ν μ with rfl | h
  swap
  · rw [Pi.mul_apply, weightIdem, Pi.single_eq_of_ne h, mul_zero, Pi.zero_apply]
  rw [Pi.mul_apply, weightIdem, Pi.single_eq_same, mul_one, Pi.zero_apply, colour]
  refine Finset.sum_eq_zero fun s _ => if_neg fun hs => ?_
  have hmem : j ∈ Finsupp.toMultiset ν.1 := s.2 ▸ List.mem_of_getElem? hs
  rw [Finsupp.mem_toMultiset, Finsupp.mem_support_iff] at hmem
  exact hmem hj

omit [Fintype I] in
/-- A weight with a colour other than `i` has no sequence of copies of `i` only. -/
theorem leading_mul_weightIdem_eq_zero {n : ℕ} {μ : SizeWeight I n} {p : I} (hp : p ≠ i)
    (hμ : μ.1 p ≠ 0) : leading P n n i * weightIdem P n μ = 0 := by
  classical
  funext ν
  rcases eq_or_ne ν μ with rfl | h
  swap
  · rw [Pi.mul_apply, weightIdem, Pi.single_eq_of_ne h, mul_zero, Pi.zero_apply]
  rw [Pi.mul_apply, weightIdem, Pi.single_eq_same, mul_one, Pi.zero_apply, leading]
  refine Finset.sum_eq_zero fun s _ => if_neg fun hs => hp ?_
  have hmem : p ∈ s.1 := by
    have : p ∈ Finsupp.toMultiset ν.1 := by
      rw [Finsupp.mem_toMultiset, Finsupp.mem_support_iff]
      exact hμ
    rwa [← s.2, Multiset.mem_coe] at this
  rw [← hs.eq_of_length (by rw [List.length_replicate, s.length_eq, ν.2])] at hmem
  exact List.eq_of_mem_replicate hmem

/-- **Bounded projective dimension over quiver Hecke algebras**, with a spectator. -/
theorem exists_forall_hasNilpotentBound
    (hpos : ∀ ν : I →₀ ℕ, ν ≠ 0 → ∃ i, 0 < ∑ j, (ν j : ℤ) * D.a i j) (n : ℕ) :
    ∃ B, ∀ (S : Type (max u v)) [Ring S] [Algebra k S] (Z : Set S) (b : ℕ),
      HasNilpotentBound k S Z (b + 1) →
      HasNilpotentBound k (S ⊗[k] SizeAlgebra P n) (withDots P Z n) (b + B + 1) := by
  classical
  induction n using Nat.strong_induction_on with
  | _ N ih =>
    rcases N with _ | n
    · exact ⟨0, fun S _ _ Z b h => hasNilpotentBound_zero Z h⟩
    choose B hB using fun l : Fin (n + 1) => ih l l.2
    set C := Finset.univ.sup B with hC
    refine ⟨2 * C + (n + 1) + 1, fun S _ _ Z b hS => ?_⟩
    have hbound : ∀ l < n + 1, ∀ (S : Type (max u v)) [Ring S] [Algebra k S] (Z : Set S) (b : ℕ),
        HasNilpotentBound k S Z (b + 1) →
        HasNilpotentBound k (S ⊗[k] SizeAlgebra P l) (withDots P Z l) (b + C + 1) :=
      fun l hl S _ _ Z b h => (hB ⟨l, hl⟩ S Z b h).mono (by
        have := Finset.le_sup (f := B) (Finset.mem_univ ⟨l, hl⟩)
        omega)
    intro M _ _ _ _ _ hM
    have hcent : ∀ (μ : SizeWeight I (n + 1)) a,
        Commute ((1 : S) ⊗ₜ[k] weightIdem P (n + 1) μ) a := fun μ a => by
      induction a using TensorProduct.induction_on with
      | zero => exact Commute.zero_right _
      | tmul s r =>
        show _ * _ = _ * _
        simp [(commute_weightIdem μ r).eq]
      | add a a' ha ha' => exact ha.add_right ha'
    refine hasProjectiveDimensionLT_of_central_idempotents
      (fun μ : SizeWeight I (n + 1) => (1 : S) ⊗ₜ[k] weightIdem P (n + 1) μ) hcent
      (fun μ => by rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, weightIdem_mul_self])
      (fun μ N _ _ _ _ _ hN hμ => ?_) Finset.univ M hM
      fun x => by rw [← TensorProduct.tmul_sum, sum_weightIdem, ← Algebra.TensorProduct.one_def,
        one_smul]
    have hne : μ.1 ≠ 0 := fun h0 => by
      have h := μ.2
      simp [h0, size] at h
    obtain ⟨i₀, hi₀⟩ := hpos μ.1 hne
    by_cases honly : ∀ p, p ≠ i₀ → μ.1 p = 0
    · -- one colour: the symmetric functions of the dots may be assumed to act by zero
      obtain ⟨c, hcomm, -, hnil, hrel⟩ := exists_central_dots (P := P) (n + 1)
      refine hasProjectiveDimensionLT_of_central_nilpotent
        (C := Set.range fun j => (1 : S) ⊗ₜ[k] c j)
        (e := (1 : S) ⊗ₜ[k] weightIdem P (n + 1) μ) ?_ ?_ ?_ (Module.finrank k N) N le_rfl hN hμ
      · rintro _ ⟨j, rfl⟩ a
        induction a using TensorProduct.induction_on with
        | zero => exact Commute.zero_right _
        | tmul s r =>
          show _ * _ = _ * _
          simp [(hcomm j r).eq]
        | add a a' ha ha' => exact ha.add_right ha'
      · intro L _ _ _ _ _ hL c hc
        obtain ⟨j, rfl⟩ := hc
        exact hnil (Module.End k L)
          ((Algebra.lsmul k k L).comp Algebra.TensorProduct.includeRight)
          (fun a => hL _ (Set.mem_union_right _ ⟨a, rfl⟩)) j
      · intro L _ _ _ _ _ hL hLμ hLc
        have hX : ∀ x : L, ((1 : S) ⊗ₜ[k] (X (n := n + 1) P 0 ^ (n + 1))) • x = 0 := fun x => by
          rw [hrel 0 (Nat.succ_pos n), TensorProduct.tmul_sum, Finset.sum_smul]
          refine Finset.sum_eq_zero fun j _ => ?_
          rw [show (1 : S) ⊗ₜ[k] (c j * X P 0 ^ (j : ℕ)) =
              (1 ⊗ₜ c j) * (1 ⊗ₜ (X P 0 ^ (j : ℕ))) by simp,
            mul_smul]
          exact hLc _ ⟨j, rfl⟩ _
        let a : I → Polynomial k := fun j => Polynomial.X ^ (if j = i₀ then n + 1 else 0)
        have hval : μ.1 i₀ = n + 1 := by
          have h1 : μ.1 = Finsupp.single i₀ (μ.1 i₀) := Finsupp.ext fun p => by
            rcases eq_or_ne p i₀ with rfl | hp
            · rw [Finsupp.single_eq_same]
            · rw [Finsupp.single_eq_of_ne hp, honly p hp]
          have h2 := μ.2
          rwa [h1, size_single] at h2
        have hdeg : loopDegree D a i₀ μ.1 < 0 := by
          rw [loopDegree, Finset.sum_eq_single i₀ (fun p _ hp => by simp [honly p hp]) (by simp),
            hval, D.a_self]
          simp [a]
        have := hasProjectiveDimensionLT_of_bottom (fun j => ⟨_, rfl⟩) μ hdeg Z (b + C)
            (hbound n (Nat.lt_succ_self n) S Z b hS)
          L hL hLμ (bottom_smul_eq_zero a fun j x => by
            by_cases hj : j = i₀
            · subst hj
              simp only [a, if_true, map_pow, Polynomial.aeval_X]
              exact hX _
            · rw [← hLμ x, smul_smul ((1 : S) ⊗ₜ[k] colour P 0 j),
                Algebra.TensorProduct.tmul_mul_tmul, one_mul,
                colour_mul_weightIdem_eq_zero (honly j hj), TensorProduct.tmul_zero]
              exact (congrArg _ (zero_smul (S ⊗[k] SizeAlgebra P (n + 1)) x)).trans (smul_zero _))
        exact hasProjectiveDimensionLT_of_ge _ (b + C + 2) _ (by omega)
    push Not at honly
    obtain ⟨p, hp, hμp⟩ := honly
    -- induction on the number of leading strands of colour `i₀` that survive
    suffices hQ : ∀ q ≤ n + 1, ∀ (L : Type (max u v)) [AddCommGroup L]
        [Module (S ⊗[k] SizeAlgebra P (n + 1)) L] [Module k L]
        [IsScalarTower k (S ⊗[k] SizeAlgebra P (n + 1)) L] [FiniteDimensional k L],
        (∀ z ∈ withDots P Z (n + 1), IsNilpotent (Algebra.lsmul k k L z)) →
        (∀ x : L, ((1 : S) ⊗ₜ[k] weightIdem P (n + 1) μ) • x = x) →
        (∀ x : L, ((1 : S) ⊗ₜ[k] leading P (n + 1) q i₀) • x = 0) →
        HasProjectiveDimensionLT (ModuleCat.of (S ⊗[k] SizeAlgebra P (n + 1)) L)
          (b + 2 * C + q + 1) by
      have := hQ (n + 1) le_rfl N hN hμ fun x => by
        rw [← hμ x, smul_smul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
          leading_mul_weightIdem_eq_zero hp hμp, TensorProduct.tmul_zero]
        exact zero_smul (S ⊗[k] SizeAlgebra P (n + 1)) x
      exact hasProjectiveDimensionLT_of_ge _ (b + 2 * C + (n + 1) + 1) _ (by omega)
    intro q
    induction q with
    | zero =>
      intro _ L _ _ _ _ _ _ _ hkill
      have : Subsingleton L := subsingleton_of_forall_eq 0 fun x => by
        have := hkill x
        rwa [leading_zero, ← Algebra.TensorProduct.one_def, one_smul] at this
      exact hasProjectiveDimensionLT_of_subsingleton L _
    | succ q ihq =>
      intro hq L _ _ _ _ _ hL hLμ hkill
      rcases Nat.eq_zero_or_pos q with rfl | hq0
      · -- the first strand is never of colour `i₀`
        obtain ⟨e, he⟩ := isNilpotent_lsmul_iff.1 (hL _ (Set.mem_union_right _ ⟨0, rfl⟩))
        let a : I → Polynomial k := fun j => Polynomial.X ^ (if j = i₀ then 0 else e)
        have hdeg : loopDegree D a i₀ μ.1 < 0 := by
          simp only [loopDegree, a, if_true, pow_zero, Polynomial.natDegree_one, Nat.cast_zero]
          omega
        have := hasProjectiveDimensionLT_of_bottom (fun j => ⟨_, rfl⟩) μ hdeg Z (b + C)
            (hbound n (Nat.lt_succ_self n) S Z b hS)
          L hL hLμ (bottom_smul_eq_zero a fun j x => by
            by_cases hj : j = i₀
            · subst hj
              rw [← leading_one, hkill, smul_zero]
            · simp only [a, if_neg hj, map_pow, Polynomial.aeval_X]
              have := he (((1 : S) ⊗ₜ[k] colour (n := n + 1) P 0 j) • x)
              rwa [Algebra.TensorProduct.tmul_pow, one_pow] at this)
        exact hasProjectiveDimensionLT_of_ge _ (b + C + 2) _ (by omega)
      · obtain ⟨r, hr⟩ : ∃ r, n + 1 = q + r := ⟨n + 1 - q, by omega⟩
        have hA := hbound r (by omega) _ _ (b + C) (hasNilpotentBound_leadProjection (i := i₀) Z
          (hbound q (by omega) S Z b hS))
        exact hasProjectiveDimensionLT_of_leading Z hr.symm μ hA (by omega) (ihq (by omega)) L hL
          hLμ hkill

/-- **Bounded projective dimension over quiver Hecke algebras**: if each non-zero weight pairs
positively with a simple coroot, the finite-dimensional modules of `SizeAlgebra P n` with
nilpotent dots have bounded projective dimension. -/
theorem exists_hasNilpotentBound_sizeAlgebra
    (hpos : ∀ ν : I →₀ ℕ, ν ≠ 0 → ∃ i, 0 < ∑ j, (ν j : ℤ) * D.a i j) (n : ℕ) :
    ∃ b, HasNilpotentBound k (SizeAlgebra P n) (Set.range (X (n := n) P)) b := by
  obtain ⟨B, hB⟩ := exists_forall_hasNilpotentBound (P := P) hpos n
  let S := ULift.{u} k
  have hfield : HasNilpotentBound k S (∅ : Set S) (0 + 1) :=
    hasNilpotentBound_of_algEquiv_field (S := S) (k := k) ULift.algEquiv.symm
  let e : S ⊗[k] SizeAlgebra P n ≃ₐ[k] SizeAlgebra P n :=
    (Algebra.TensorProduct.congr ULift.algEquiv AlgEquiv.refl).trans
      (Algebra.TensorProduct.lid k _)
  refine ⟨0 + B + 1, hasNilpotentBound_of_surjective (e : _ →ₐ[k] SizeAlgebra P n) e.surjective
    (hasRightSplitting_of_fintype (fun _ : Unit => 1) (LinearMap.pi fun _ => e.symm.toLinearMap)
      (fun y a _ => ?_) fun y => ?_)
    (Z := withDots P (∅ : Set S) n) (fun z hz => ?_) (hB S ∅ 0 hfield)⟩
  · show e.symm (y * e a) = e.symm y * a
    rw [map_mul, e.symm_apply_apply]
  · rw [Fintype.sum_unique, one_mul]
    show e (e.symm y) = y * e 1
    rw [e.apply_symm_apply, map_one, mul_one]
  · rcases hz with ⟨_, h, -⟩ | ⟨p, rfl⟩
    · exact absurd h (Set.notMem_empty _)
    · exact ⟨p, by simp [e]⟩

end FloerLinks.Webster.QuiverHecke

end
