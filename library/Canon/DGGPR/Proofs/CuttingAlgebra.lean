import Canon.Lemmas.ModifiedTrace.BraidClosure
import Canon.Lemmas.TensorCat.CointegralUnique
import Canon.Lemmas.TensorCat.RadfordFourth.TensorCategory
import Canon.Lemmas.TensorCat.Shimizu.TransparentTrivial
import Canon.Lyubashenko.Proofs.Contraction.AbsorbIntegral
import Canon.Lyubashenko.Proofs.SurgeryAlgebra
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# The cutting property of a factorizable category

Let `C` be a unimodular finite ribbon category with a modified trace `t ≠ 0` on its projective
objects.  The pairing `(x, y) ↦ t_P (y ≫ x)` of `Hom(1, P)` with `Hom(P, 1)` is non-degenerate.
When the pairing `ω` of the coend is non-degenerate and `Λ` is a nonzero integral, the loop
coloured `Λ` round a projective `P` is `ζ • ∑ a, y a ≫ x a` for dual families `x`, `y` and one
scalar `ζ ≠ 0`: the loop cuts the strand.

The loop round `X` is the endomorphism `L` with `ev ∘ (L ⊗ X∨) = ω(Λ, -) ∘ i_X`.

## Main results

* `DGGPR.eq_zero_of_trace_comp_eq_zero_left`, `DGGPR.eq_zero_of_trace_comp_eq_zero_right`: the
  pairing by the trace is non-degenerate.
* `DGGPR.trace_pairing_nondegenerate`, `DGGPR.exists_dualFamily`: the pairing in a category
  given as a finite tensor category.
* `DGGPR.exists_loop`: the loop exists.
* `DGGPR.exists_cutting`: the cutting property.
* `DGGPR.exists_circleForm`: the circle of colour `U` round `A`, as a form on the coend beside `A`,
  is the loop at `Λ`.
-/

open CategoryTheory Limits MonoidalCategory TensorCat

universe w v u

namespace DGGPR

section Cover

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [CategoryTheory.IsFiniteTensorCategory k C] [Simple (𝟙_ C)] [RigidCategory C] [BraidedCategory C]
  {P₁ : C} {p : P₁ ⟶ 𝟙_ C} {s : 𝟙_ C ⟶ P₁}
  (hsoc : ∀ (S : C) (j : S ⟶ P₁), Simple S → Mono j → ∃ f : S ⟶ 𝟙_ C, f ≫ s = j)

include hsoc in
omit [CategoryTheory.IsFiniteTensorCategory k C] [RigidCategory C] [BraidedCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- Morphisms from the unit to its cover are multiples of the socle. -/
theorem exists_eq_smul_socle [FiniteDimensional k (𝟙_ C ⟶ 𝟙_ C)] (b : 𝟙_ C ⟶ P₁) :
    ∃ c : k, b = c • s := by
  by_cases hb : b = 0
  · exact ⟨0, by rw [hb, zero_smul]⟩
  obtain ⟨f, hf⟩ := hsoc _ b inferInstance (mono_of_nonzero_from_simple hb)
  obtain ⟨c, hc⟩ := endomorphism_simple_eq_smul_id k f
  exact ⟨c, by rw [← hf, ← hc, Linear.smul_comp, Category.id_comp]⟩

variable {θ : 𝟭 C ≅ 𝟭 C} {t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k}
  (ht : ModifiedTrace.IsRightTrace θ (isProjective C) t) (ht0 : t ≠ 0)
  (hP₁ : Projective P₁)

include hsoc ht ht0 in
/-- A nonzero modified trace does not kill the endomorphism of the cover of the unit through its
top and socle. -/
theorem trace_cover_ne_zero [Epi p] : t ⟨P₁, hP₁⟩ (p ≫ s) ≠ 0 := by
  intro hτ
  have : FiniteDimensional k (𝟙_ C ⟶ 𝟙_ C) :=
    IsFiniteAbelian.finiteDimensional_hom (k := k) _ _
  refine ht0 (funext fun P => LinearMap.ext fun f => ?_)
  have : Projective P.obj := P.property
  have : Epi (p ▷ P.obj) :=
    (CategoryTheory.IsFiniteTensorCategory.mono_epi_whiskerRight k p P.obj).2 inferInstance
  obtain ⟨r, hr⟩ := Projective.factors (𝟙 P.obj) (p ▷ P.obj ≫ (λ_ P.obj).hom)
  have hQ : isProjective C (P₁ ⊗ P.obj) := (ht.2.1.2 P₁ P.obj hP₁).1
  obtain ⟨c, hc⟩ := exists_eq_smul_socle k hsoc
    (ModifiedTrace.rightPartialTrace θ P.obj ((λ_ P.obj).hom ≫ f ≫ r))
  calc t P f = t P ((f ≫ r) ≫ p ▷ P.obj ≫ (λ_ P.obj).hom) := by
        rw [Category.assoc, hr, Category.comp_id]
    _ = t ⟨P₁ ⊗ P.obj, hQ⟩ ((p ▷ P.obj ≫ (λ_ P.obj).hom) ≫ f ≫ r) :=
        ht.2.2.1 P ⟨P₁ ⊗ P.obj, hQ⟩ (f ≫ r) (p ▷ P.obj ≫ (λ_ P.obj).hom)
    _ = t ⟨P₁, hP₁⟩ (p ≫ (c • s)) := by
        rw [ht.2.2.2 ⟨P₁, hP₁⟩ P.obj hQ, Category.assoc,
          ModifiedTrace.rightPartialTrace_whiskerRight_comp, hc]
    _ = 0 := by rw [Linear.comp_smul, map_smul, hτ, smul_zero]

variable (hp : IsUniversalProjectiveCover p) (P : (isProjective C).FullSubcategory)

include k in
omit [IsAlgClosed k] [Simple (𝟙_ C)] [RigidCategory C] [BraidedCategory C] in
/-- A morphism from the unit to a projective object extends along the socle. -/
theorem exists_socle_factor [Mono s] (x : 𝟙_ C ⟶ P.obj) : ∃ g : P₁ ⟶ P.obj, s ≫ g = x := by
  have : Projective P.obj := P.property
  have : Injective P.obj := CategoryTheory.IsFiniteTensorCategory.injective_of_projective k P.obj
  exact Injective.factors x s

include hsoc ht ht0 hp in
/-- Only zero is paired to zero with all morphisms from a projective object to the unit. -/
theorem eq_zero_of_trace_comp_eq_zero_left [Mono s] {x : 𝟙_ C ⟶ P.obj}
    (hx : ∀ y : P.obj ⟶ 𝟙_ C, t P (y ≫ x) = 0) : x = 0 := by
  by_contra hx0
  have := hp.projective
  have := hp.epi
  obtain ⟨g, hg⟩ := exists_socle_factor k (s := s) P x
  have := mono_of_socle_comp_ne_zero k hsoc g (by rwa [hg])
  have : Injective P₁ := CategoryTheory.IsFiniteTensorCategory.injective_of_projective k P₁
  obtain ⟨r, hr⟩ := Injective.factors (𝟙 P₁) g
  refine trace_cover_ne_zero k (p := p) hsoc ht ht0 hp.projective ?_
  have h := hx (r ≫ p)
  rw [← hg, ← Category.assoc, ← ht.2.2.1 ⟨P₁, hp.projective⟩ P g ((r ≫ p) ≫ s), Category.assoc,
    reassoc_of% hr] at h
  exact h

include hsoc ht ht0 hp in
/-- Only zero is paired to zero with all morphisms from the unit to a projective object. -/
theorem eq_zero_of_trace_comp_eq_zero_right {y : P.obj ⟶ 𝟙_ C}
    (hy : ∀ x : 𝟙_ C ⟶ P.obj, t P (y ≫ x) = 0) : y = 0 := by
  by_contra hy0
  have := hp.projective
  have := hp.epi
  have : Projective P.obj := P.property
  have : Epi y := epi_of_nonzero_to_simple hy0
  obtain ⟨g, hg⟩ := Projective.factors p y
  have h := hy (s ≫ g)
  rw [← Category.assoc, ← ht.2.2.1 ⟨P₁, hp.projective⟩ P g (y ≫ s), reassoc_of% hg] at h
  exact trace_cover_ne_zero k (p := p) hsoc ht ht0 hp.projective h

include hsoc ht ht0 hp in
/-- Every basis of the morphisms from the unit to a projective object has a dual family. -/
theorem exists_dual [Mono s] {A : Type*} [DecidableEq A] [Finite A]
    (x : Module.Basis A k (𝟙_ C ⟶ P.obj)) :
    ∃ y : A → (P.obj ⟶ 𝟙_ C), ∀ a b, t P (y a ≫ x b) = if a = b then 1 else 0 := by
  classical
  have : FiniteDimensional k (𝟙_ C ⟶ P.obj) :=
    IsFiniteAbelian.finiteDimensional_hom (k := k) _ _
  let B : (P.obj ⟶ 𝟙_ C) →ₗ[k] Module.Dual k (𝟙_ C ⟶ P.obj) :=
    LinearMap.mk₂ k (fun y x => t P (y ≫ x))
      (fun y y' x => by rw [Preadditive.add_comp, map_add])
      (fun c y x => by rw [Linear.smul_comp, map_smul])
      (fun y x x' => by rw [Preadditive.comp_add, map_add])
      (fun c y x => by rw [Linear.comp_smul, map_smul])
  have hB : Function.Surjective B := by
    rw [← LinearMap.range_eq_top]
    by_contra hne
    obtain ⟨φ, hφ0, hφ⟩ := Submodule.exists_le_ker_of_lt_top _ (Ne.lt_top hne)
    obtain ⟨z, rfl⟩ := (Module.evalEquiv k (𝟙_ C ⟶ P.obj)).surjective φ
    refine hφ0 ?_
    rw [eq_zero_of_trace_comp_eq_zero_left k hsoc ht ht0 hp P
      fun y => LinearMap.mem_ker.1 (hφ (LinearMap.mem_range_self B y)), map_zero]
  choose y hy using fun a => hB (x.coord a)
  refine ⟨y, fun a b => ?_⟩
  have h := LinearMap.congr_fun (hy a) (x b)
  refine h.trans ?_
  rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  exact if_congr eq_comm rfl rfl

include hsoc ht ht0 hp in
/-- An endomorphism of a projective object through units that commutes with a natural one at
the cover is a multiple of the sum over dual families. -/
theorem eq_smul_sum_of_factor [Mono s] {L : P.obj ⟶ P.obj} {n : ℕ} {a : Fin n → (P.obj ⟶ 𝟙_ C)}
    {b : Fin n → (𝟙_ C ⟶ P.obj)} (hL : L = ∑ j, a j ≫ b j) {c : k}
    (hnat : ∀ g : P₁ ⟶ P.obj, g ≫ L = c • (p ≫ s ≫ g)) {A : Type*} [Fintype A] [DecidableEq A]
    (x : Module.Basis A k (𝟙_ C ⟶ P.obj)) {y : A → (P.obj ⟶ 𝟙_ C)}
    (hy : ∀ a b, t P (y a ≫ x b) = if a = b then 1 else 0) :
    L = (c * t ⟨P₁, hp.projective⟩ (p ≫ s)) • ∑ a, y a ≫ x a := by
  classical
  have := hp.projective
  have := hp.epi
  set τ := t ⟨P₁, hp.projective⟩ (p ≫ s) with hτ
  have φ : ∀ z : 𝟙_ C ⟶ P.obj, ∑ j, t P (a j ≫ z) • b j = (c * τ) • z := by
    intro z
    obtain ⟨g, rfl⟩ := exists_socle_factor k (s := s) P z
    choose e he using fun j => hom_cover_eq_smul k hp (g ≫ a j)
    have h1 : ∀ j, t P (a j ≫ s ≫ g) = e j * τ := fun j => by
      rw [← Category.assoc, ← ht.2.2.1 ⟨P₁, hp.projective⟩ P g (a j ≫ s), ← Category.assoc, he,
        Linear.smul_comp, map_smul, smul_eq_mul]
    rw [← cancel_epi p, Preadditive.comp_sum]
    calc ∑ j, p ≫ (t P (a j ≫ s ≫ g) • b j) = τ • ∑ j, g ≫ a j ≫ b j := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [h1, Linear.comp_smul, reassoc_of% he j, Linear.smul_comp, smul_smul, mul_comm]
      _ = τ • (g ≫ L) := by rw [hL, Preadditive.comp_sum]
      _ = _ := by rw [hnat, Linear.comp_smul, smul_smul, mul_comm]
  have hexp : ∀ j, a j = ∑ i, t P (a j ≫ x i) • y i := by
    intro j
    rw [← sub_eq_zero]
    refine eq_zero_of_trace_comp_eq_zero_right k hsoc ht ht0 hp P fun z => ?_
    rw [← x.sum_repr z]
    rw [Preadditive.comp_sum, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Linear.comp_smul, map_smul, Preadditive.sub_comp, map_sub, Preadditive.sum_comp, map_sum]
    simp [hy]
  calc L = ∑ j, ∑ i, y i ≫ (t P (a j ≫ x i) • b j) := by
        rw [hL]
        refine Finset.sum_congr rfl fun j _ => ?_
        conv_lhs => rw [hexp j]
        simp [Preadditive.sum_comp]
    _ = _ := by
        rw [Finset.sum_comm, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Linear.comp_smul, ← φ, Preadditive.comp_sum]

end Cover

section Statement

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] (hC : TensorCat.IsFiniteTensorCategory k C)
  (h1 : Simple (𝟙_ C)) {θ : 𝟭 C ≅ 𝟭 C} (hu : IsDistinguishedInvertible (𝟙_ C))
  {t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k}
  (ht : ModifiedTrace.IsRightTrace θ (isProjective C) t) (ht0 : t ≠ 0)

include hC h1 hu ht ht0 in
/-- The pairing by the trace has dual families at every projective object. -/
theorem exists_dualFamily (P : (isProjective C).FullSubcategory) :
    ∃ (n : ℕ) (x : Module.Basis (Fin n) k (𝟙_ C ⟶ P.obj)) (y : Fin n → (P.obj ⟶ 𝟙_ C)),
      ∀ a b, t P (y a ≫ x b) = if a = b then 1 else 0 := by
  have := Lyubashenko.isTensor hC h1
  have := hC.2
  obtain ⟨a, ha⟩ := hC.2.abelian
  subst ha
  have := isFiniteTensorCategory_of_isTensor k C
  have : FiniteDimensional k (𝟙_ C ⟶ P.obj) :=
    IsFiniteAbelian.finiteDimensional_hom (k := k) _ _
  obtain ⟨P₁, p, hp, s, hs, hsoc, -⟩ := hu
  exact ⟨_, _, exists_dual k hsoc ht ht0 hp P (Module.finBasis k (𝟙_ C ⟶ P.obj))⟩

include hC h1 hu ht ht0 in
/-- The pairing of `Hom(1, P)` with `Hom(P, 1)` by the trace is non-degenerate. -/
theorem trace_pairing_nondegenerate (P : (isProjective C).FullSubcategory) :
    (∀ x : 𝟙_ C ⟶ P.obj, (∀ y : P.obj ⟶ 𝟙_ C, t P (y ≫ x) = 0) → x = 0) ∧
      ∀ y : P.obj ⟶ 𝟙_ C, (∀ x : 𝟙_ C ⟶ P.obj, t P (y ≫ x) = 0) → y = 0 := by
  have := Lyubashenko.isTensor hC h1
  have := hC.2
  obtain ⟨a, ha⟩ := hC.2.abelian
  subst ha
  have := isFiniteTensorCategory_of_isTensor k C
  obtain ⟨P₁, p, hp, s, hs, hsoc, -⟩ := hu
  exact ⟨fun x => eq_zero_of_trace_comp_eq_zero_left k hsoc ht ht0 hp P,
    fun y => eq_zero_of_trace_comp_eq_zero_right k hsoc ht ht0 hp P⟩

variable {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} (hF : IsDualCoend (𝟭 C) F i) {w : F ⊗ F ⟶ 𝟙_ C}
  (hw : IsLeftCoendPairing F i w) (hnd : IsNondegeneratePairing w) {m : F ⊗ F ⟶ F}
  (hm : IsDualCoendMul (𝟭 C) hF m) {ε : F ⟶ 𝟙_ C} (hε : IsCoendCounit (𝟭 C) F i ε)
  {Λ : 𝟙_ C ⟶ F} (hΛ0 : Λ ≠ 0) (hΛ : IsTwoSidedIntegral m ε Λ)

include hC h1 hu ht ht0 hw hnd hm hε hΛ0 hΛ in
/-- **The cutting property.** There is one scalar `ζ ≠ 0` such that for every projective `P` the
loop coloured by the integral round `P` is `ζ` times the sum over dual families of the composites
`P ⟶ 𝟙 ⟶ P`. -/
theorem exists_cutting :
    ∃ ζ : k, ζ ≠ 0 ∧ ∀ (P : (isProjective C).FullSubcategory) (L : P.obj ⟶ P.obj),
      i P.obj ≫ (λ_ F).inv ≫ Λ ▷ F ≫ w = L ▷ (ᘁP.obj : C) ≫ ε_ (ᘁP.obj : C) P.obj →
      ∀ {A : Type v} [Fintype A] [DecidableEq A] (x : Module.Basis A k (𝟙_ C ⟶ P.obj))
        (y : A → (P.obj ⟶ 𝟙_ C)), (∀ a b, t P (y a ≫ x b) = if a = b then 1 else 0) →
        L = ζ • ∑ a, y a ≫ x a := by
  have := Lyubashenko.isTensor hC h1
  have := hC.2
  obtain ⟨a, ha⟩ := hC.2.abelian
  subst ha
  have := isFiniteTensorCategory_of_isTensor k C
  have : FiniteDimensional k (𝟙_ C ⟶ 𝟙_ C) :=
    IsFiniteAbelian.finiteDimensional_hom (k := k) _ _
  obtain ⟨P₁, p, hp, s, hs, hsoc, -⟩ := hu
  have := hp.projective
  have := hp.epi
  have : EnoughProjectives C := CategoryTheory.IsFiniteAbelian.enoughProjectives k
  obtain ⟨Δ, hΔ⟩ := hF.exists_coendComul
  have he : ∀ X : C, i X ≫ ε = ε_ (ᘁX : C) X := fun X => by simpa using hε.2 X
  have hν0 : (λ_ F).inv ≫ Λ ▷ F ≫ w ≠ 0 := fun h => hΛ0 <| hnd.hom_ext (by
    rw [← cancel_epi (λ_ F).inv, h]
    simp)
  obtain ⟨M, hM, hnat, hfac⟩ := hF.exists_factor_unit k hΔ hw.2
    (hasTrivialMugerCenter_of_injective_pairing (k := k) hF hw.2
      (isWeaklyFactorizablePairing_of_isNondegeneratePairing hnd).1)
    (hF.pairing_cointegral hΔ hw.2 hnd hm he hΛ.2)
  have hdec : ∀ X : C, ∃ (n : ℕ) (a : Fin n → (X ⟶ 𝟙_ C)) (b : Fin n → (𝟙_ C ⟶ X)),
      M X = ∑ j, a j ≫ b j := fun X => by
    obtain ⟨n, b, q, j, ⟨hb⟩, -, hqj⟩ := hfac X
    refine ⟨n, fun l => q ≫ b.π l, fun l => b.ι l ≫ j, ?_⟩
    conv_lhs => rw [hqj, ← Category.id_comp j, ← IsBilimit.total hb]
    simp [Preadditive.sum_comp, Preadditive.comp_sum]
  obtain ⟨c, hc⟩ : ∃ c : k, M P₁ = c • (p ≫ s) := by
    obtain ⟨n, a, b, hab⟩ := hdec P₁
    choose d hd using fun j => hom_cover_eq_smul k hp (a j)
    choose e he' using fun j => exists_eq_smul_socle k hsoc (b j)
    refine ⟨∑ j, d j * e j, ?_⟩
    rw [hab, Finset.sum_smul]
    exact Finset.sum_congr rfl fun j _ => by
      rw [hd, he', Linear.smul_comp, Linear.comp_smul, smul_smul]
  have hg : ∀ {P : C} (g : P₁ ⟶ P), g ≫ M P = c • (p ≫ s ≫ g) := fun g => by
    rw [hnat, hc, Linear.smul_comp, Category.assoc]
  have key : ∀ (P : (isProjective C).FullSubcategory) {A : Type v} [Fintype A] [DecidableEq A]
      (x : Module.Basis A k (𝟙_ C ⟶ P.obj)) (y : A → (P.obj ⟶ 𝟙_ C)),
      (∀ a b, t P (y a ≫ x b) = if a = b then 1 else 0) →
      M P.obj = (c * t ⟨P₁, hp.projective⟩ (p ≫ s)) • ∑ a, y a ≫ x a := by
    intro P A _ _ x y hy
    obtain ⟨n, a, b, hab⟩ := hdec P.obj
    exact eq_smul_sum_of_factor k hsoc ht ht0 hp P hab (fun g => hg g) x hy
  refine ⟨c * t ⟨P₁, hp.projective⟩ (p ≫ s), mul_ne_zero (fun hc0 => hν0 ?_)
    (trace_cover_ne_zero k hsoc ht ht0 hp.projective), fun P L hL A _ _ x y hy => ?_⟩
  · have hP : ∀ P : (isProjective C).FullSubcategory, M P.obj = 0 := fun P => by
      classical
      have : FiniteDimensional k (𝟙_ C ⟶ P.obj) :=
        IsFiniteAbelian.finiteDimensional_hom (k := k) _ _
      let x := Module.Free.chooseBasis k (𝟙_ C ⟶ P.obj)
      obtain ⟨y, hy⟩ := exists_dual k hsoc ht ht0 hp P x
      rw [key P x y hy, hc0, zero_mul, zero_smul]
    refine hF.hom_ext fun X => ?_
    change i X ≫ _ = i X ≫ 0
    have h0 : M X = 0 := by
      rw [← cancel_epi (Projective.π X), hnat, hP ⟨Projective.over X, inferInstance⟩,
        zero_comp, comp_zero]
    rw [hM, h0]
    simp
  · rw [← key P x y hy]
    have huniq : ∀ g : P.obj ⟶ P.obj, g = (ρ_ P.obj).inv ≫ P.obj ◁ η_ (ᘁP.obj : C) P.obj ≫
        (α_ _ _ _).inv ≫ (g ▷ (ᘁP.obj : C) ≫ ε_ (ᘁP.obj : C) P.obj) ▷ P.obj ≫
          (λ_ P.obj).hom := fun g => by
      rw [comp_whiskerRight_assoc, ← associator_inv_naturality_left_assoc,
        whisker_exchange_assoc, ExactPairing.coevaluation_evaluation_assoc]
      simp
    rw [huniq L, huniq (M P.obj), ← hL, hM]

end Statement

section Circle

attribute [local instance 1100] RightRigidCategory.rightDual LeftRigidCategory.leftDual

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [BraidedCategory C]
  {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} {w : F ⊗ F ⟶ 𝟙_ C}

omit [BraidedCategory C] in
/-- Every form on a component of the coend is the evaluation after one endomorphism: for the
form of an element this is the loop coloured by it. -/
theorem exists_loop (f : F ⟶ 𝟙_ C) (A : C) :
    ∃ L : A ⟶ A, i A ≫ f = L ▷ (ᘁA : C) ≫ ε_ (ᘁA : C) A := by
  refine ⟨(ρ_ A).inv ≫ A ◁ η_ (ᘁA : C) A ≫ (α_ _ _ _).inv ≫ (i A ≫ f) ▷ A ≫ (λ_ A).hom, ?_⟩
  symm
  calc _ = 𝟙 _ ⊗≫ A ◁ η_ (ᘁA : C) A ▷ (ᘁA : C) ⊗≫
        ((i A ≫ f) ▷ (A ⊗ (ᘁA : C)) ≫ 𝟙_ C ◁ ε_ (ᘁA : C) A) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ A ◁ (η_ (ᘁA : C) A ▷ (ᘁA : C) ≫ (α_ _ _ _).hom ≫
        (ᘁA : C) ◁ ε_ (ᘁA : C) A) ⊗≫ (i A ≫ f) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]
      monoidal
    _ = i A ≫ f := by
      rw [ExactPairing.evaluation_coevaluation]
      monoidal

/-- The monodromy of a dual with `A`, as a form on the coend beside `A`; at an element it is the
loop coloured by the element. -/
theorem exists_monodromyForm (hw : IsLeftCoendPairing F i w) (A : C) :
    ∃ G : F ⊗ A ⟶ A,
      (∀ U : C, i U ▷ A ≫ G = 𝟙 _ ⊗≫
        U ◁ ((β_ (ᘁU : C) A).hom ≫ (β_ A (ᘁU : C)).hom) ⊗≫ ε_ (ᘁU : C) U ▷ A ⊗≫ 𝟙 A) ∧
      ∀ (Λ : 𝟙_ C ⟶ F) (L : A ⟶ A),
        i A ≫ (λ_ F).inv ≫ Λ ▷ F ≫ w = L ▷ (ᘁA : C) ≫ ε_ (ᘁA : C) A →
        (λ_ A).inv ≫ Λ ▷ A ≫ G = L := by
  refine ⟨𝟙 _ ⊗≫ (F ⊗ A) ◁ η_ (ᘁA : C) A ⊗≫ (F ◁ i A ≫ w) ▷ A ⊗≫ 𝟙 A, fun U => ?_,
    fun Λ L hL => ?_⟩
  · calc _ = 𝟙 _ ⊗≫ ((i U ▷ A) ▷ 𝟙_ C ≫ (F ⊗ A) ◁ η_ (ᘁA : C) A) ⊗≫
          (F ◁ i A ≫ w) ▷ A ⊗≫ 𝟙 A := by monoidal
      _ = 𝟙 _ ⊗≫ ((U ⊗ (ᘁU : C)) ⊗ A) ◁ η_ (ᘁA : C) A ⊗≫
          ((i U ⊗ₘ i A) ≫ w) ▷ A ⊗≫ 𝟙 A := by
        rw [← whisker_exchange, MonoidalCategory.tensorHom_def]
        monoidal
      _ = 𝟙 _ ⊗≫ U ◁ (((ᘁU : C) ⊗ A) ◁ η_ (ᘁA : C) A ≫
            ((β_ (ᘁU : C) A).hom ≫ (β_ A (ᘁU : C)).hom) ▷ ((ᘁA : C) ⊗ A)) ⊗≫
          ε_ (ᘁU : C) U ▷ ((A ⊗ (ᘁA : C)) ⊗ A) ⊗≫ ε_ (ᘁA : C) A ▷ A ⊗≫ 𝟙 A := by
        rw [hw.2, coendPairingTangle, MonoidalCategory.tensorHom_def]
        monoidal
      _ = 𝟙 _ ⊗≫ U ◁ ((β_ (ᘁU : C) A).hom ≫ (β_ A (ᘁU : C)).hom) ⊗≫
          ((U ⊗ (ᘁU : C)) ◁ (A ◁ η_ (ᘁA : C) A) ≫ ε_ (ᘁU : C) U ▷ (A ⊗ ((ᘁA : C) ⊗ A))) ⊗≫
            ε_ (ᘁA : C) A ▷ A ⊗≫ 𝟙 A := by
        rw [whisker_exchange]
        monoidal
      _ = 𝟙 _ ⊗≫ U ◁ ((β_ (ᘁU : C) A).hom ≫ (β_ A (ᘁU : C)).hom) ⊗≫
          ε_ (ᘁU : C) U ▷ A ⊗≫
            (A ◁ η_ (ᘁA : C) A ≫ (α_ _ _ _).inv ≫ ε_ (ᘁA : C) A ▷ A) ⊗≫ 𝟙 A := by
        rw [whisker_exchange]
        monoidal
      _ = _ := by
        rw [ExactPairing.coevaluation_evaluation]
        monoidal
  · calc _ = 𝟙 _ ⊗≫ ((Λ ▷ A) ▷ 𝟙_ C ≫ (F ⊗ A) ◁ η_ (ᘁA : C) A) ⊗≫
          (F ◁ i A ≫ w) ▷ A ⊗≫ 𝟙 A := by monoidal
      _ = 𝟙 _ ⊗≫ A ◁ η_ (ᘁA : C) A ⊗≫ (Λ ▷ (A ⊗ (ᘁA : C)) ≫ F ◁ i A) ▷ A ⊗≫
          w ▷ A ⊗≫ 𝟙 A := by
        rw [← whisker_exchange]
        monoidal
      _ = 𝟙 _ ⊗≫ A ◁ η_ (ᘁA : C) A ⊗≫ (i A ≫ (λ_ F).inv ≫ Λ ▷ F ≫ w) ▷ A ⊗≫ 𝟙 A := by
        rw [← whisker_exchange]
        monoidal
      _ = 𝟙 _ ⊗≫ (A ◁ η_ (ᘁA : C) A ≫ L ▷ ((ᘁA : C) ⊗ A)) ⊗≫ ε_ (ᘁA : C) A ▷ A ⊗≫ 𝟙 A := by
        rw [hL]
        monoidal
      _ = 𝟙 _ ⊗≫ L ⊗≫ (A ◁ η_ (ᘁA : C) A ≫ (α_ _ _ _).inv ≫ ε_ (ᘁA : C) A ▷ A) ⊗≫ 𝟙 A := by
        rw [whisker_exchange]
        monoidal
      _ = L := by
        rw [ExactPairing.coevaluation_evaluation]
        monoidal

/-- A monodromy slides from one end of an evaluation to the other. -/
theorem braiding_inv_whiskerRight_evaluation (U A : C) :
    (β_ A U).inv ▷ (ᘁU : C) ⊗≫ A ◁ ε_ (ᘁU : C) U ⊗≫ 𝟙 A =
      𝟙 _ ⊗≫ U ◁ (β_ A (ᘁU : C)).hom ⊗≫ ε_ (ᘁU : C) U ▷ A ⊗≫ 𝟙 A := by
  have h := BraidedCategory.braiding_naturality_right A (ε_ (ᘁU : C) U)
  rw [BraidedCategory.braiding_tensor_right_hom, braiding_tensorUnit_right] at h
  rw [← cancel_epi ((β_ A U).hom ▷ (ᘁU : C))]
  calc _ = 𝟙 _ ⊗≫ ((β_ A U).hom ≫ (β_ A U).inv) ▷ (ᘁU : C) ⊗≫
        A ◁ ε_ (ᘁU : C) U ⊗≫ 𝟙 A := by monoidal
    _ = 𝟙 _ ⊗≫ (A ◁ ε_ (ᘁU : C) U ≫ (ρ_ A).hom ≫ (λ_ A).inv) ⊗≫ 𝟙 A := by
        rw [Iso.hom_inv_id]
        monoidal
    _ = _ := by
        rw [h]
        monoidal

open Canon Canon.RibbonCategory in
/-- **The circle round an object.** Both unframed circles of colour `U` round `A`, read as forms
on the coend beside `A`, are at an element fixed by the antipode the loop coloured by it. -/
theorem exists_circleForm {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsRibbon θ) (hw : IsLeftCoendPairing F i w)
    {γ : F ⟶ F} (hγ : IsDualCoendAntipode (𝟭 C) F i γ) {ε : F ⟶ 𝟙_ C}
    (he : ∀ X : C, i X ≫ ε = ε_ (ᘁX : C) X) {Λ : 𝟙_ C ⟶ F} (hΛγ : Λ ≫ γ = Λ) {A : C}
    {L : A ⟶ A} (hL : i A ≫ (λ_ F).inv ≫ Λ ▷ F ≫ w = L ▷ (ᘁA : C) ≫ ε_ (ᘁA : C) A) :
    letI := toOtherRibbonCategory θ hθ
    ∀ o : Bool, ∃ Φ : A ⊗ F ⟶ A,
      (∀ U : C, A ◁ ((twist U).hom ▷ (Uᘁ : C) ≫ (β_ U (Uᘁ : C)).hom ≫ toRightCoendLeg i U) ≫
          Φ = (α_ A U (Uᘁ : C)).inv ≫
            (bif o then (β_ A U).hom ≫ (β_ U A).hom else (β_ U A).inv ≫ (β_ A U).inv) ▷
              (Uᘁ : C) ≫ (α_ A U (Uᘁ : C)).hom ≫ A ◁ pivotalEvaluation U ≫ (ρ_ A).hom) ∧
      A ◁ Λ ≫ Φ = (ρ_ A).hom ≫ L := by
  let _ := toOtherRibbonCategory θ hθ
  obtain ⟨G, hG, hGΛ⟩ := exists_monodromyForm hw A
  have hGΛ' : Λ ▷ A ≫ G = (λ_ A).hom ≫ L := by
    rw [← hGΛ Λ L hL, Iso.hom_inv_id_assoc]
  intro o
  obtain ⟨d, hd, hl⟩ := Lyubashenko.Contraction.exists_turningIso hθ hw.1 hγ he
  cases o with
  | false =>
    obtain ⟨g, hg, -⟩ := Lyubashenko.Contraction.exists_antipode_inverse hw.1 hd hl
    have hg' : Λ ≫ g = Λ := by
      conv_lhs => rw [← hΛγ]
      rw [Category.assoc, hg, Category.comp_id]
    refine ⟨A ◁ g ≫ (β_ F A).inv ≫ G, fun U => ?_, ?_⟩
    · rw [hl U, pivotalEvaluation_eq_leftEvaluation, ← hd U]
      calc _ = A ◁ (U ◁ (d U).hom) ≫ A ◁ (i U ≫ γ ≫ g) ≫ (β_ F A).inv ≫ G := by monoidal
        _ = A ◁ (U ◁ (d U).hom) ≫ (β_ (U ⊗ (ᘁU : C)) A).inv ≫ i U ▷ A ≫ G := by
          rw [hg, Category.comp_id, BraidedCategory.braiding_inv_naturality_right_assoc]
        _ = A ◁ (U ◁ (d U).hom) ≫ 𝟙 _ ⊗≫ (β_ U A).inv ▷ (ᘁU : C) ⊗≫
            U ◁ ((β_ (ᘁU : C) A).inv ≫ (β_ (ᘁU : C) A).hom) ⊗≫
              U ◁ (β_ A (ᘁU : C)).hom ⊗≫ ε_ (ᘁU : C) U ▷ A ⊗≫ 𝟙 A := by
          rw [hG, BraidedCategory.braiding_tensor_left_inv]
          monoidal
        _ = A ◁ (U ◁ (d U).hom) ≫ 𝟙 _ ⊗≫ (β_ U A).inv ▷ (ᘁU : C) ⊗≫
            ((β_ A U).inv ▷ (ᘁU : C) ⊗≫ A ◁ ε_ (ᘁU : C) U ⊗≫ 𝟙 A) := by
          rw [Iso.inv_hom_id, braiding_inv_whiskerRight_evaluation]
          monoidal
        _ = 𝟙 _ ⊗≫ ((A ⊗ U) ◁ (d U).hom ≫ ((β_ U A).inv ≫ (β_ A U).inv) ▷ (ᘁU : C)) ⊗≫
            A ◁ ε_ (ᘁU : C) U ⊗≫ 𝟙 A := by monoidal
        _ = _ := by
          rw [whisker_exchange]
          simp only [cond_false]
          monoidal
    · rw [← MonoidalCategory.whiskerLeft_comp_assoc, hg',
        BraidedCategory.braiding_inv_naturality_right_assoc, hGΛ', braiding_inv_tensorUnit_left]
      simp
  | true =>
    refine ⟨(β_ A F).hom ≫ G, fun U => ?_, ?_⟩
    · obtain ⟨V, hV⟩ : ∃ V : C, V = (Uᘁ : C) := ⟨_, rfl⟩
      have hev : 𝟙 (A ⊗ ((Uᘁ : C) ⊗ U)) ⊗≫ (β_ A (Uᘁ : C)).hom ▷ U ⊗≫ (Uᘁ : C) ◁ (β_ A U).hom ⊗≫
          ε_ U (Uᘁ : C) ▷ A ⊗≫ 𝟙 A = 𝟙 (A ⊗ ((Uᘁ : C) ⊗ U)) ⊗≫ A ◁ ε_ U (Uᘁ : C) ⊗≫ 𝟙 A := by
        have h := BraidedCategory.braiding_naturality_right A (ε_ U (Uᘁ : C))
        rw [BraidedCategory.braiding_tensor_right_hom, braiding_tensorUnit_right] at h
        calc _ = 𝟙 _ ⊗≫ (A ◁ ε_ U (Uᘁ : C) ≫ (ρ_ A).hom ≫ (λ_ A).inv) ⊗≫ 𝟙 A := by
              rw [h]
              monoidal
          _ = _ := by monoidal
      have hleg : toRightCoendLeg i U ▷ A ≫ G =
          𝟙 _ ⊗≫ (Uᘁ : C) ◁ ((β_ U A).hom ≫ (β_ A U).hom) ⊗≫ ε_ U (Uᘁ : C) ▷ A ⊗≫ 𝟙 A := by
        rw [toRightCoendLeg, comp_whiskerRight_assoc, hG]
        obtain ⟨e, he'⟩ : ∃ e, leftDualOfRightDualIso U = e := ⟨_, rfl⟩
        have hev' : (Uᘁ : C) ◁ e.inv ≫ ε_ (ᘁ(Uᘁ : C) : C) (Uᘁ : C) = ε_ U (Uᘁ : C) := by
          subst he'
          rw [← whiskerLeft_leftDualOfRightDualIso_hom_comp_evaluation,
            ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id,
            MonoidalCategory.whiskerLeft_id, Category.id_comp]
        rw [he']
        calc _ = 𝟙 _ ⊗≫ (Uᘁ : C) ◁ (e.inv ▷ A ≫ (β_ (ᘁ(Uᘁ : C) : C) A).hom ≫
              (β_ A (ᘁ(Uᘁ : C) : C)).hom) ⊗≫ ε_ (ᘁ(Uᘁ : C) : C) (Uᘁ : C) ▷ A ⊗≫ 𝟙 A := by
              monoidal
          _ = 𝟙 _ ⊗≫ (Uᘁ : C) ◁ ((β_ U A).hom ≫ (β_ A U).hom) ⊗≫
              ((Uᘁ : C) ◁ e.inv ≫ ε_ (ᘁ(Uᘁ : C) : C) (Uᘁ : C)) ▷ A ⊗≫ 𝟙 A := by
              rw [BraidedCategory.braiding_naturality_left_assoc,
                BraidedCategory.braiding_naturality_right]
              monoidal
          _ = _ := by rw [hev']
      rw [pivotalEvaluation_eq_leftEvaluation, leftEvaluation]
      obtain ⟨t, ht⟩ : ∃ t : U ⟶ U, (twist U).hom = t := ⟨_, rfl⟩
      rw [ht]
      calc _ = A ◁ (t ▷ (Uᘁ : C)) ≫ A ◁ (β_ U (Uᘁ : C)).hom ≫
            (β_ A ((Uᘁ : C) ⊗ U)).hom ≫ toRightCoendLeg i U ▷ A ≫ G := by
            rw [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp,
              Category.assoc, Category.assoc,
              BraidedCategory.braiding_naturality_right_assoc]
        _ = 𝟙 _ ⊗≫ A ◁ t ▷ (Uᘁ : C) ⊗≫ A ◁ (β_ U (Uᘁ : C)).hom ⊗≫
            (β_ A (Uᘁ : C)).hom ▷ U ⊗≫ (Uᘁ : C) ◁ ((β_ A U).hom ≫ (β_ U A).hom) ⊗≫
              (Uᘁ : C) ◁ (β_ A U).hom ⊗≫ ε_ U (Uᘁ : C) ▷ A ⊗≫ 𝟙 A := by
            rw [hleg, BraidedCategory.braiding_tensor_right_hom]
            monoidal
        _ = 𝟙 _ ⊗≫ A ◁ t ▷ (Uᘁ : C) ⊗≫ (β_ A U).hom ▷ (Uᘁ : C) ⊗≫
            (U ◁ (β_ A (Uᘁ : C)).hom ⊗≫ (β_ U (Uᘁ : C)).hom ▷ A ⊗≫
              (Uᘁ : C) ◁ (β_ U A).hom) ⊗≫
              (Uᘁ : C) ◁ (β_ A U).hom ⊗≫ ε_ U (Uᘁ : C) ▷ A ⊗≫ 𝟙 A := by
            have h := BraidedCategory.braiding_naturality_right A (β_ U (Uᘁ : C)).hom
            rw [BraidedCategory.braiding_tensor_right_hom,
              BraidedCategory.braiding_tensor_right_hom] at h
            calc _ = 𝟙 _ ⊗≫ A ◁ t ▷ (Uᘁ : C) ⊗≫ (A ◁ (β_ U (Uᘁ : C)).hom ≫
                  (α_ _ _ _).inv ≫ (β_ A (Uᘁ : C)).hom ▷ U ≫ (α_ _ _ _).hom ≫
                    (Uᘁ : C) ◁ (β_ A U).hom ≫ (α_ _ _ _).inv) ⊗≫ (Uᘁ : C) ◁ (β_ U A).hom ⊗≫
                  (Uᘁ : C) ◁ (β_ A U).hom ⊗≫ ε_ U (Uᘁ : C) ▷ A ⊗≫ 𝟙 A := by monoidal
              _ = _ := by
                rw [h]
                monoidal
        _ = 𝟙 _ ⊗≫ A ◁ t ▷ (Uᘁ : C) ⊗≫ ((β_ A U).hom ≫ (β_ U A).hom) ▷ (Uᘁ : C) ⊗≫
            A ◁ (β_ U (Uᘁ : C)).hom ⊗≫ (𝟙 (A ⊗ ((Uᘁ : C) ⊗ U)) ⊗≫ (β_ A (Uᘁ : C)).hom ▷ U ⊗≫
              (Uᘁ : C) ◁ (β_ A U).hom ⊗≫ ε_ U (Uᘁ : C) ▷ A ⊗≫ 𝟙 A) := by
            have h := BraidedCategory.yang_baxter U A (Uᘁ : C)
            calc _ = 𝟙 _ ⊗≫ A ◁ t ▷ (Uᘁ : C) ⊗≫ (β_ A U).hom ▷ (Uᘁ : C) ⊗≫
                  (U ◁ (β_ A (Uᘁ : C)).hom ≫ (α_ _ _ _).inv ≫ (β_ U (Uᘁ : C)).hom ▷ A ≫
                    (α_ _ _ _).hom ≫ (Uᘁ : C) ◁ (β_ U A).hom) ⊗≫
                  (Uᘁ : C) ◁ (β_ A U).hom ⊗≫ ε_ U (Uᘁ : C) ▷ A ⊗≫ 𝟙 A := by monoidal
              _ = 𝟙 _ ⊗≫ A ◁ t ▷ (Uᘁ : C) ⊗≫ (β_ A U).hom ▷ (Uᘁ : C) ⊗≫
                  ((α_ U A (Uᘁ : C)).inv ≫ (β_ U A).hom ▷ (Uᘁ : C) ≫ (α_ _ _ _).hom ≫
                    A ◁ (β_ U (Uᘁ : C)).hom ≫ (α_ _ _ _).inv ≫ (β_ A (Uᘁ : C)).hom ▷ U ≫
                      (α_ _ _ _).hom) ⊗≫
                  (Uᘁ : C) ◁ (β_ A U).hom ⊗≫ ε_ U (Uᘁ : C) ▷ A ⊗≫ 𝟙 A := by
                rw [h]
              _ = _ := by monoidal
        _ = 𝟙 _ ⊗≫ ((A ◁ t ≫ (β_ A U).hom ≫ (β_ U A).hom) ▷ (Uᘁ : C)) ⊗≫
            A ◁ ((β_ U (Uᘁ : C)).hom ≫ ε_ U (Uᘁ : C)) ⊗≫ 𝟙 A := by
            rw [hev]
            monoidal
        _ = _ := by
            rw [BraidedCategory.braiding_naturality_right_assoc,
              BraidedCategory.braiding_naturality_left]
            simp only [cond_true]
            monoidal
    · rw [BraidedCategory.braiding_naturality_right_assoc, hGΛ', braiding_tensorUnit_right]
      simp

end Circle

end DGGPR
