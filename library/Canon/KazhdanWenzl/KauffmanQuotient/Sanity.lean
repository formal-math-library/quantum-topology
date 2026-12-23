/-
Tests of the semisimple quotients of the Kauffman tangle category.
-/
import Canon.KazhdanWenzl.KauffmanQuotient
import Canon.KazhdanWenzl.ParityTwist.Sanity
import Canon.Lemmas.KazhdanWenzl.BCD.Kauffman.QuotientUnique
import Canon.Lemmas.KazhdanWenzl.SmallQuotients
import Canon.Lemmas.KazhdanWenzl.ThreeEigenvalueQuotient
import Canon.Lemmas.KazhdanWenzl.BCD.Kauffman.TangleValue
import Canon.TensorCat.BraidingEigenvalues
import Canon.Lemmas.TensorCat.LocallyFinite
import Canon.Lemmas.TensorCat.VecG.Fusion
import Canon.TensorCat.AbelianCocycleCategory
import Canon.Lemmas.AbelianCocycle.Cyclic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.CategoryTheory.Monoidal.Subcategory

/-!
# Tests of the quotients of the Kauffman tangle category

* Consequences of the definition: the parity of tangle morphisms, the cubic relation of the
  braiding, the loop value, the graph case, no negligible combinations of tangles out of no
  points or out of the generator.
* Examples: the graded lines of the group with two elements with the generator the odd line are
  `O(1)`, its sign change (the fermion), and the two semions, for exactly the expected parameters.
* A quotient with three summands: for the symplectic labels of ranks three and three the
  braiding of the generator has the three different eigenvalues `q`, `-q⁻¹`, `r⁻¹`.
* Uniqueness: two semisimple quotients with the same parameters and loop value not zero are
  braided equivalent.
* Loop value zero: the generator is a zero object, as it is for no other loop value.
* Non-examples: the unit object is never the generator, and a category with objects out of reach
  of the generator is not such a quotient.
-/

namespace TubaWenzl.KauffmanQuotientSanity

open CategoryTheory MonoidalCategory TensorCat groupCohomology AbelianCocycleCategory
open scoped Limits

universe w v u x

section General

variable {k : Type w} [Field k] {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D]
  [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear k D] [BraidedCategory D] {V : D}
  {z r d : k}

omit [Preadditive D] [MonoidalPreadditive D] in
/-- A morphism that a tangle diagram draws joins powers of the same parity. -/
theorem parity_of_tangleValue {p : ExactPairing V V} {n m : ℕ}
    {f : BraidRep.tensorPow V n ⟶ BraidRep.tensorPow V m}
    (hf : f ∈ Set.range fun T : { w // Diagram.IsSliced w n m } => tangleValue p T.1 n m T.2) :
    n % 2 = m % 2 := by
  rw [range_tangleValue] at hf
  induction (hf : IsTangleValue p n m f) <;> omega

omit [Preadditive D] [MonoidalPreadditive D] in
/-- A bent strand has the value of a straight one. -/
theorem tangleValue_zigzag (p : ExactPairing V V) :
    tangleValue p [[.max, .id], [.id, .min]] 1 1 ⟨rfl, rfl, rfl⟩ = 𝟙 (V ⊗ 𝟙_ D) := by
  change (𝟙 _ ≫ (𝟙 _ ≫ V ◁ (𝟙 _ ≫ 𝟙 (𝟙_ D) ≫ ((λ_ (𝟙_ D)).inv ≫ p.coevaluation' ▷ 𝟙_ D ≫
      (α_ V V (𝟙_ D)).hom) ≫ 𝟙 _) ≫ 𝟙 _) ≫ 𝟙 _) ≫ (𝟙 _ ≫ ((α_ V V (V ⊗ 𝟙_ D)).inv ≫
      p.evaluation' ▷ (V ⊗ 𝟙_ D) ≫ (λ_ (V ⊗ 𝟙_ D)).hom) ≫ (𝟙 _ ≫ V ◁ 𝟙 (𝟙_ D) ≫ 𝟙 _) ≫ 𝟙 _) ≫ 𝟙 _ = _
  simp only [MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.comp_id]
  calc _ = ((ρ_ V).hom ≫ (ρ_ V).inv ≫ V ◁ p.coevaluation' ≫ (α_ V V V).inv ≫
        p.evaluation' ▷ V ≫ (λ_ V).hom) ≫ (ρ_ V).inv := by monoidal
    _ = 𝟙 _ := by simp [reassoc_of% p.coevaluation_evaluation']

omit [Preadditive D] [MonoidalPreadditive D] in
/-- The closed circle has the value cup followed by cap. -/
theorem tangleValue_loop (p : ExactPairing V V) :
    tangleValue p [[.max], [.min]] 0 0 ⟨rfl, rfl, rfl⟩ = p.coevaluation' ≫ p.evaluation' := by
  change (𝟙 _ ≫ (𝟙 _ ≫ 𝟙 (𝟙_ D) ≫ ((λ_ (𝟙_ D)).inv ≫ p.coevaluation' ▷ 𝟙_ D ≫
      (α_ V V (𝟙_ D)).hom) ≫ 𝟙 _) ≫ 𝟙 _) ≫ (𝟙 _ ≫ ((α_ V V (𝟙_ D)).inv ≫
      p.evaluation' ▷ 𝟙_ D ≫ (λ_ (𝟙_ D)).hom) ≫ 𝟙 (𝟙_ D) ≫ 𝟙 _) ≫ 𝟙 _ = _
  simp only [Category.id_comp, Category.comp_id]
  rw [unitors_inv_equal]
  simp [unitors_equal]

omit [Preadditive D] [MonoidalPreadditive D] in
/-- A single crossing has the value of the braiding. -/
theorem tangleValue_crossing (p : ExactPairing V V) :
    tangleValue p [[.crossPos]] 2 2 ⟨rfl, rfl⟩ = (BraidRep.braidFirst V (𝟙_ D)).hom := by
  change 𝟙 _ ≫ (𝟙 _ ≫ V ◁ V ◁ 𝟙 (𝟙_ D) ≫ (BraidRep.braidFirst V (𝟙_ D)).hom ≫ 𝟙 _) ≫ 𝟙 _ = _
  simp

omit [Preadditive D] [MonoidalPreadditive D] in
/-- The second Reidemeister move: opposite crossings cancel. -/
theorem tangleValue_crossings_cancel (p : ExactPairing V V) :
    tangleValue p [[.crossNeg], [.crossPos]] 2 2 ⟨rfl, rfl, rfl⟩ =
      𝟙 (BraidRep.tensorPow V 2) := by
  change (𝟙 _ ≫ (𝟙 _ ≫ V ◁ V ◁ 𝟙 (𝟙_ D) ≫ (BraidRep.braidFirst V (𝟙_ D)).hom ≫ 𝟙 _) ≫ 𝟙 _) ≫ (𝟙 _ ≫ V ◁ V ◁ 𝟙 (𝟙_ D) ≫ (BraidRep.braidFirst V (𝟙_ D)).inv ≫ 𝟙 _) ≫ 𝟙 _ = _
  simp
  exact Iso.hom_inv_id _

/-- So morphisms between powers of different parity vanish. -/
theorem hom_eq_zero_of_parity (h : IsKauffmanQuotient k V z r d) {n m : ℕ}
    (hnm : n % 2 ≠ m % 2) (f : BraidRep.tensorPow V n ⟶ BraidRep.tensorPow V m) : f = 0 := by
  obtain ⟨p, -, -, -, -, hs⟩ := h.exists_pairing
  have hset : Set.range (fun T : { w // Diagram.IsSliced w n m } => tangleValue p T.1 n m T.2) =
      ∅ := Set.eq_empty_of_forall_notMem fun g hg => hnm (parity_of_tangleValue hg)
  have hf : f ∈ Submodule.span k
      (Set.range fun T : { w // Diagram.IsSliced w n m } => tangleValue p T.1 n m T.2) := by
    rw [hs]; exact Submodule.mem_top
  rw [hset, Submodule.span_empty] at hf
  exact (Submodule.mem_bot k).1 hf

/-- The unit object is never the generator. -/
theorem not_isKauffmanQuotient_unit : ¬ IsKauffmanQuotient k (𝟙_ D) z r d := fun h => by
  have h0 : (λ_ (𝟙_ D)).hom = 0 := hom_eq_zero_of_parity h (n := 1) (m := 0) (by decide) _
  have h1 : 𝟙 (𝟙_ D) = 0 := by
    rw [← Iso.inv_hom_id (λ_ (𝟙_ D)), h0, Limits.comp_zero]
  have : Subsingleton (𝟙_ D ⟶ 𝟙_ D) := ⟨fun f g => by
    rw [← Category.id_comp f, h1, Limits.zero_comp, ← Category.id_comp g, h1,
      Limits.zero_comp]⟩
  have h2 := h.finrank_unit
  have h3 : Module.finrank k (𝟙_ D ⟶ 𝟙_ D) = 0 := Module.finrank_zero_of_subsingleton
  omega

/-- Where the closed loop is not zero the generator is not the zero object. -/
theorem id_ne_zero_of_isKauffmanQuotient (h : IsKauffmanQuotient k V z r d) (hd : d ≠ 0) :
    𝟙 V ≠ 0 := fun h0 => by
  obtain ⟨p, -, -, -, h4, -⟩ := h.exists_pairing
  have hη : p.coevaluation' = 0 := by
    rw [← Category.comp_id p.coevaluation', ← MonoidalCategory.id_whiskerRight, h0,
      MonoidalPreadditive.zero_whiskerRight, Limits.comp_zero]
  rw [hη, Limits.zero_comp] at h4
  have h1 : 𝟙 (𝟙_ D) = 0 := (smul_eq_zero.1 h4.symm).resolve_left hd
  have : Subsingleton (𝟙_ D ⟶ 𝟙_ D) := ⟨fun f g => by
    rw [← Category.id_comp f, ← Category.id_comp g, h1, Limits.zero_comp, Limits.zero_comp]⟩
  exact absurd h.finrank_unit (by rw [Module.finrank_zero_of_subsingleton]; exact zero_ne_one)

/-- The braiding of the generator satisfies the cubic equation with roots `q`, `-q⁻¹`, `r⁻¹`. -/
theorem cubic {q : k} (hq : q ≠ 0) (h : IsKauffmanQuotient k V (q - q⁻¹) r d) :
    ((β_ V V).hom - q • 𝟙 _) ≫ ((β_ V V).hom + q⁻¹ • 𝟙 _) ≫
      ((β_ V V).hom - r⁻¹ • 𝟙 _) = 0 := by
  obtain ⟨p, h1, h2, h3, -, -⟩ := h.exists_pairing
  set b := (β_ V V).hom with hb
  set P := p.evaluation' ≫ p.coevaluation' with hP
  have hbP : b ≫ P = r⁻¹ • P := by rw [hP, reassoc_of% h3, Linear.smul_comp]
  have hsq : b ≫ b = (q - q⁻¹) • b + 𝟙 _ - ((q - q⁻¹) * r⁻¹) • P := by
    have h5 := congrArg (fun f => b ≫ f) h1
    simp only [hb, Preadditive.comp_sub, Iso.hom_inv_id, Linear.comp_smul,
      Category.comp_id] at h5
    rw [← hb, hbP, sub_eq_iff_eq_add] at h5
    rw [h5]; module
  have hPb : P ≫ b = r⁻¹ • P := by
    rw [hP, Category.assoc, hb, h2, Linear.comp_smul]
  have hbq : (b - q • 𝟙 _) ≫ (b + q⁻¹ • 𝟙 _) = (-((q - q⁻¹) * r⁻¹)) • P := by
    simp only [Preadditive.sub_comp, Preadditive.comp_add, Linear.smul_comp, Linear.comp_smul,
      Category.id_comp, Category.comp_id, hsq]
    match_scalars <;> field_simp <;> ring
  rw [← Category.assoc, hbq]
  simp only [Linear.smul_comp, Preadditive.comp_sub, Linear.comp_smul, Category.comp_id, hPb]
  module

/-- Off `z = 0` the loop value is the one of the skein relation. -/
theorem loop_value (h : IsKauffmanQuotient k V z r d) (hz : z ≠ 0) :
    d = 1 + (r - r⁻¹) / z := by
  rw [h.loop_relation, mul_div_cancel_left₀ _ hz]
  ring

/-- At `z = 0` the kink value is its own inverse, as for graphs. -/
theorem kink_sq (h : IsKauffmanQuotient k V 0 r d) : r ^ 2 = 1 := by
  have h1 := h.loop_relation
  rw [zero_mul, sub_eq_zero] at h1
  rw [sq]
  nth_rw 2 [h1]
  exact mul_inv_cancel₀ h.kink_ne_zero

/-- The morphisms out of no points are the combinations of tangles modulo the negligible ones:
such a morphism vanishes as soon as every closure of it by a tangle does. -/
theorem eq_zero_iff_closures (h : IsKauffmanQuotient k V z r d) :
    ∃ p : ExactPairing V V, ∀ {m : ℕ} (f : BraidRep.tensorPow V 0 ⟶ BraidRep.tensorPow V m),
      f = 0 ↔ ∀ (w : List (List Diagram.Elementary)) (hw : Diagram.IsSliced w m 0),
        f ≫ tangleValue p w m 0 hw = 0 := by
  obtain ⟨p, -, -, -, -, hs⟩ := h.exists_pairing
  refine ⟨p, fun {m} f => ⟨fun hf w _ => by rw [hf, Limits.zero_comp], fun hf => ?_⟩⟩
  by_contra hne
  obtain ⟨g, hg⟩ := h.nondegenerate (Y := BraidRep.tensorPow V m) f hne
  have hsub : ∀ x : BraidRep.tensorPow V m ⟶ BraidRep.tensorPow V 0,
      x ∈ Submodule.span k (Set.range fun T : { w // Diagram.IsSliced w m 0 } =>
        tangleValue p T.1 m 0 T.2) → f ≫ x = 0 := fun x hx => by
    induction hx using Submodule.span_induction with
    | mem t ht =>
      obtain ⟨⟨w, hw⟩, rfl⟩ := ht
      exact hf w hw
    | zero => exact Limits.comp_zero
    | add a b _ _ ha hb => rw [Preadditive.comp_add, ha, hb, add_zero]
    | smul c a _ ha => rw [Linear.comp_smul, ha, smul_zero]
  exact hg (hsub g (by rw [hs]; exact Submodule.mem_top))

/-- A non-zero morphism out of the generator is not negligible: it has a composite back to the
generator of non-zero trace. -/
theorem exists_trace_ne_zero (h : IsKauffmanQuotient k V z r d) :
    ∃ p : ExactPairing V V, ∀ {Y : D} (f : V ⟶ Y), f ≠ 0 →
      ∃ g : Y ⟶ V, p.coevaluation' ≫ (f ≫ g) ▷ V ≫ p.evaluation' ≠ 0 := by
  obtain ⟨p, -⟩ := h.exists_pairing
  refine ⟨p, fun {Y} f hf => ?_⟩
  let := p
  have he : tensorRightHomEquiv (𝟙_ D) V V Y ((λ_ V).hom ≫ f) =
      p.coevaluation' ≫ f ▷ V := by
    simp [tensorRightHomEquiv]
    monoidal
  have h0 : p.coevaluation' ≫ f ▷ V ≠ 0 := by
    intro h1
    have h2 : (λ_ V).hom ≫ f = 0 := by
      apply (tensorRightHomEquiv (𝟙_ D) V V Y).injective
      rw [he, h1]
      simp [tensorRightHomEquiv]
    exact hf ((cancel_epi (λ_ V).hom).1 (h2.trans Limits.comp_zero.symm))
  obtain ⟨l, hl⟩ := h.nondegenerate _ h0
  refine ⟨tensorRightHomEquiv Y V V (𝟙_ D) l ≫ (λ_ V).hom, ?_⟩
  have hg : (tensorRightHomEquiv Y V V (𝟙_ D) l ≫ (λ_ V).hom) ▷ V ≫ p.evaluation' = l := by
    refine Eq.trans ?_ ((tensorRightHomEquiv Y V V (𝟙_ D)).symm_apply_apply l)
    simp [tensorRightHomEquiv]
    monoidal
  rw [MonoidalCategory.comp_whiskerRight, Category.assoc, hg, ← Category.assoc]
  exact hl

/-- There are direct sums: the sum of two unit objects has the `2 × 2` matrices as
endomorphisms, so the powers of the generator alone are no such category. -/
theorem exists_matrix_endomorphisms (h : IsKauffmanQuotient k V z r d) :
    ∃ Y : D, Module.finrank k (Y ⟶ Y) = 4 := by
  have := h.hasFiniteBiproducts
  let f : Fin 2 → D := fun _ => 𝟙_ D
  let e : (⨁ f ⟶ ⨁ f) ≃ₗ[k] Fin 2 → Fin 2 → (𝟙_ D ⟶ 𝟙_ D) :=
    { toFun := fun g i j => Limits.biproduct.ι f i ≫ g ≫ Limits.biproduct.π f j
      invFun := fun m => Limits.biproduct.desc fun i => Limits.biproduct.lift (m i)
      map_add' := fun g g' => by
        ext i j
        simp
      map_smul' := fun c g => by
        ext i j
        simp
      left_inv := fun g => by
        apply Limits.biproduct.hom_ext'
        intro i
        apply Limits.biproduct.hom_ext
        intro j
        simp
      right_inv := fun m => by
        ext i j
        simp }
  refine ⟨⨁ f, e.finrank_eq.trans ?_⟩
  have : Module.Finite k (𝟙_ D ⟶ 𝟙_ D) :=
    Module.finite_of_finrank_eq_succ h.finrank_unit
  rw [Module.finrank_pi_fintype, Finset.sum_congr rfl fun i _ => Module.finrank_pi_fintype k]
  simp [h.finrank_unit]

/-- **Idempotents split**: where the closed loop is not zero the square of the generator is the sum
of the unit object and a further object, so the sums of powers of the generator alone are no such
category. -/
theorem exists_complement [Limits.HasBinaryBiproducts D] (h : IsKauffmanQuotient k V z r d)
    (hd : d ≠ 0) : ∃ W : D, Nonempty (V ⊗ V ≅ 𝟙_ D ⊞ W) := by
  obtain ⟨p, -, -, -, hp, -⟩ := h.exists_pairing
  have h1 : p.coevaluation' ≫ (d⁻¹ • p.evaluation') = 𝟙 _ := by
    rw [Linear.comp_smul, hp, smul_smul, inv_mul_cancel₀ hd, one_smul]
  set e := (d⁻¹ • p.evaluation') ≫ p.coevaluation' with he
  have h2 : p.coevaluation' ≫ e = p.coevaluation' := by
    rw [he, ← Category.assoc, h1, Category.id_comp]
  have h3 : e ≫ (d⁻¹ • p.evaluation') = d⁻¹ • p.evaluation' := by
    rw [he, Category.assoc, h1, Category.comp_id]
  obtain ⟨W, i, π, hi, hπ⟩ := h.isIdempotentComplete.idempotents_split _ (𝟙 (V ⊗ V) - e) (by
    have : e ≫ e = e := by rw [he, Category.assoc, ← he, h2]
    simp [this])
  have h4 : p.coevaluation' ≫ π = 0 := by
    rw [← Category.comp_id π, ← hi, ← Category.assoc π, hπ, ← Category.assoc]
    simp [h2]
  have h5 : i ≫ (d⁻¹ • p.evaluation') = 0 := by
    rw [← Category.id_comp i, ← hi, Category.assoc i π i, hπ, Category.assoc, Preadditive.sub_comp,
      h3, Category.id_comp, sub_self, Limits.comp_zero]
  refine ⟨W, ⟨⟨Limits.biprod.lift (d⁻¹ • p.evaluation') π, Limits.biprod.desc p.coevaluation' i,
    ?_, ?_⟩⟩⟩
  · rw [Limits.biprod.lift_desc, hπ, ← he, add_sub_cancel]
  · ext <;> simp only [Category.assoc, Limits.biprod.lift_fst, Limits.biprod.lift_snd,
      Limits.biprod.inl_desc_assoc, Limits.biprod.inr_desc_assoc, Category.comp_id, h1, h4, h5, hi,
      Limits.biprod.inl_fst, Limits.biprod.inl_snd, Limits.biprod.inr_fst, Limits.biprod.inr_snd]

end General

section Lines

variable {k : Type w} [Field k] {G : Type x} [CommGroup G] {ζ : mulAbelianCocycles₃ G kˣ}
  {A B C E Z : AbelianCocycleCategory k ζ}

/-- The entry of a morphism of graded lines. -/
abbrev entry (f : A ⟶ B) (a : A.ι) (b : B.ι) : k :=
  VecG.mat (k := k) (ω := mulAbelianCocycles₃.toCocycle ζ) f a b

/-- The identity has diagonal entry one. -/
theorem entry_id (a : A.ι) : entry (𝟙 A) a a = 1 :=
  Matrix.one_apply_eq _

/-- A composite through an object of one index is the product of the entries. -/
theorem entry_comp (f : A ⟶ B) (h : B ⟶ C) {b : B.ι} (hb : ∀ j, j = b) (a : A.ι) (c : C.ι) :
    entry (f ≫ h) a c = entry f a b * entry h b c :=
  (VecG.mat_comp_apply f h a c).trans (Finset.sum_eq_single b
    (fun j _ hj => absurd (hb j) hj) fun hn => absurd (Finset.mem_univ b) hn)

/-- A composite of three through two objects of one index. -/
theorem entry_comp₂ (f : A ⟶ B) (h : B ⟶ C) (l : C ⟶ E) {b : B.ι} (hb : ∀ j, j = b) {c : C.ι}
    (hc : ∀ j, j = c) (a : A.ι) (e : E.ι) :
    entry (f ≫ h ≫ l) a e = entry f a b * (entry h b c * entry l c e) :=
  (entry_comp f (h ≫ l) hb a e).trans (congrArg (_ * ·) (entry_comp h l hc b e))

theorem entry_whiskerRight (f : A ⟶ B) (a : A.ι) (b : B.ι) (z : Z.ι) :
    entry (f ▷ Z) (a, z) (b, z) = entry f a b :=
  (VecG.mat_whiskerRight f Z (a, z) (b, z)).trans (if_pos rfl)

theorem entry_whiskerLeft (f : A ⟶ B) (a : A.ι) (b : B.ι) (z : Z.ι) :
    entry (Z ◁ f) (z, a) (z, b) = entry f a b :=
  (VecG.mat_whiskerLeft Z f (z, a) (z, b)).trans (if_pos rfl)

theorem entry_associator (a : A.ι) (b : B.ι) (c : C.ι) :
    entry (α_ A B C).hom ((a, b), c) (a, b, c) =
      (ζ.1.1 (A.deg a) (B.deg b) (C.deg c) : k) :=
  (VecG.mat_associator_hom A B C ((a, b), c) (a, b, c)).trans (if_pos rfl)

theorem entry_associator_inv (a : A.ι) (b : B.ι) (c : C.ι) :
    entry (α_ A B C).inv (a, b, c) ((a, b), c) =
      (((ζ.1.1 (A.deg a) (B.deg b) (C.deg c))⁻¹ : kˣ) : k) :=
  (VecG.mat_associator_inv A B C (a, b, c) ((a, b), c)).trans (if_pos rfl)

theorem entry_leftUnitor (a : A.ι) :
    entry (λ_ A).hom (PUnit.unit, a) a = (((ζ.1.1 1 1 (A.deg a))⁻¹ : kˣ) : k) :=
  (VecG.mat_leftUnitor_hom A (PUnit.unit, a) a).trans (if_pos rfl)

theorem entry_leftUnitor_inv (a : A.ι) :
    entry (λ_ A).inv a (PUnit.unit, a) = (ζ.1.1 1 1 (A.deg a) : k) :=
  (VecG.mat_leftUnitor_inv A a (PUnit.unit, a)).trans (if_pos rfl)

theorem entry_rightUnitor (a : A.ι) :
    entry (ρ_ A).hom (a, PUnit.unit) a = (ζ.1.1 (A.deg a) 1 1 : k) :=
  (VecG.mat_rightUnitor_hom A (a, PUnit.unit) a).trans (if_pos rfl)

theorem entry_rightUnitor_inv (a : A.ι) :
    entry (ρ_ A).inv a (a, PUnit.unit) = (((ζ.1.1 (A.deg a) 1 1)⁻¹ : kˣ) : k) :=
  (VecG.mat_rightUnitor_inv A a (a, PUnit.unit)).trans (if_pos rfl)

/-- The entries of a finite sum of morphisms are the sums of the entries. -/
theorem entry_sum {J : Type*} (s : Finset J) (f : J → (A ⟶ B)) (a : A.ι) (b : B.ι) :
    entry (∑ j ∈ s, f j) a b = ∑ j ∈ s, entry (f j) a b := by
  classical
  induction s using Finset.induction with
  | empty => rfl
  | insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, ← ih]; rfl

/-- The only index of a tensor power of a line. -/
def pt (g : G) : ∀ n : ℕ, (BraidRep.tensorPow (delta ζ g) n).ι
  | 0 => PUnit.unit
  | n + 1 => (PUnit.unit, pt g n)

theorem eq_pt (g : G) : ∀ (n : ℕ) (i : (BraidRep.tensorPow (delta ζ g) n).ι), i = pt g n
  | 0, _ => rfl
  | n + 1, ⟨_, i⟩ => Prod.ext rfl (eq_pt g n i)

theorem deg_pt (g : G) : ∀ n : ℕ, (BraidRep.tensorPow (delta ζ g) n).deg (pt g n) = g ^ n
  | 0 => (pow_zero g).symm
  | n + 1 => (congrArg (g * ·) (deg_pt g n)).trans (pow_succ' g n).symm

/-- A morphism between powers of a line is given by one entry. -/
theorem hom_ext_pt {g : G} {n m : ℕ}
    {f h : BraidRep.tensorPow (delta ζ g) n ⟶ BraidRep.tensorPow (delta ζ g) m}
    (e : entry f (pt g n) (pt g m) = entry h (pt g n) (pt g m)) : f = h :=
  VecG.hom_ext fun i j => by rw [eq_pt g n i, eq_pt g m j]; exact e

/-- A cup and a cap on `n` further strands have non-zero entries. -/
theorem cup_cap_ne_zero (g : G) (n : ℕ) (p : ExactPairing (delta ζ g) (delta ζ g))
    (hη : entry p.coevaluation' PUnit.unit (PUnit.unit, PUnit.unit) ≠ 0)
    (hε : entry p.evaluation' (PUnit.unit, PUnit.unit) PUnit.unit ≠ 0) :
    (∃ f : BraidRep.tensorPow (delta ζ g) n ⟶ BraidRep.tensorPow (delta ζ g) (n + 2),
      IsTangleValue p n (n + 2) f ∧ entry f (pt g n) (pt g (n + 2)) ≠ 0) ∧
    ∃ f : BraidRep.tensorPow (delta ζ g) (n + 2) ⟶ BraidRep.tensorPow (delta ζ g) n,
      IsTangleValue p (n + 2) n f ∧ entry f (pt g (n + 2)) (pt g n) ≠ 0 := by
  refine ⟨⟨_, .cup n, ?_⟩, _, .cap n, ?_⟩
  · refine ne_of_eq_of_ne (entry_comp₂ _ _ _ (b := by exact (PUnit.unit, pt g n))
      (by exact fun ⟨_, i⟩ => Prod.ext rfl (eq_pt g n i))
      (c := by exact ((PUnit.unit, PUnit.unit), pt g n))
      (by exact fun ⟨_, i⟩ => Prod.ext rfl (eq_pt g n i)) _ _) (mul_ne_zero ?_ (mul_ne_zero ?_ ?_))
    · exact ne_of_eq_of_ne (entry_leftUnitor_inv _) (Units.ne_zero _)
    · exact ne_of_eq_of_ne (entry_whiskerRight _ _ _ _) hη
    · exact ne_of_eq_of_ne (entry_associator _ _ _) (Units.ne_zero _)
  · refine ne_of_eq_of_ne (entry_comp₂ _ _ _ (b := by exact ((PUnit.unit, PUnit.unit), pt g n))
      (by exact fun ⟨_, i⟩ => Prod.ext rfl (eq_pt g n i))
      (c := by exact (PUnit.unit, pt g n))
      (by exact fun ⟨_, i⟩ => Prod.ext rfl (eq_pt g n i)) _ _) (mul_ne_zero ?_ (mul_ne_zero ?_ ?_))
    · exact ne_of_eq_of_ne (entry_associator_inv _ _ _) (Units.ne_zero _)
    · exact ne_of_eq_of_ne (entry_whiskerRight _ _ _ _) hε
    · exact ne_of_eq_of_ne (entry_leftUnitor _) (Units.ne_zero _)

/-- Between powers of the same parity some tangle has a non-zero entry. -/
theorem exists_tangle_ne_zero (g : G) (p : ExactPairing (delta ζ g) (delta ζ g))
    (hη : entry p.coevaluation' PUnit.unit (PUnit.unit, PUnit.unit) ≠ 0)
    (hε : entry p.evaluation' (PUnit.unit, PUnit.unit) PUnit.unit ≠ 0) (n : ℕ) : ∀ j : ℕ,
    (∃ f : BraidRep.tensorPow (delta ζ g) n ⟶ BraidRep.tensorPow (delta ζ g) (n + 2 * j),
      IsTangleValue p n (n + 2 * j) f ∧ entry f (pt g n) (pt g (n + 2 * j)) ≠ 0) ∧
    ∃ f : BraidRep.tensorPow (delta ζ g) (n + 2 * j) ⟶ BraidRep.tensorPow (delta ζ g) n,
      IsTangleValue p (n + 2 * j) n f ∧ entry f (pt g (n + 2 * j)) (pt g n) ≠ 0
  | 0 => ⟨⟨_, .id n, ne_of_eq_of_ne (entry_id _) one_ne_zero⟩,
      _, .id n, ne_of_eq_of_ne (entry_id _) one_ne_zero⟩
  | j + 1 => by
    obtain ⟨⟨f, hf, hf0⟩, h, hh, hh0⟩ := exists_tangle_ne_zero g p hη hε n j
    obtain ⟨⟨c, hc, hc0⟩, e, he, he0⟩ := cup_cap_ne_zero g (n + 2 * j) p hη hε
    exact ⟨⟨f ≫ c, hf.comp hc,
        ne_of_eq_of_ne (entry_comp f c (eq_pt g _) _ _) (mul_ne_zero hf0 hc0)⟩,
      e ≫ h, he.comp hh, ne_of_eq_of_ne (entry_comp e h (eq_pt g _) _ _) (mul_ne_zero he0 hh0)⟩

variable (g : G) (ξ : kˣ)

/-- The entries of the cup and the cap of a self-pairing of the line multiply to `ξ ^ 2`. -/
theorem entry_mul (hω : ζ.1.1 g g g = ξ ^ 2) (h1 : ζ.1.1 g 1 1 = 1) (h2 : ζ.1.1 1 1 g = 1)
    (hξ : ξ ^ 4 = 1) (p : ExactPairing (delta ζ g) (delta ζ g)) :
    entry p.coevaluation' PUnit.unit (PUnit.unit, PUnit.unit) *
      entry p.evaluation' (PUnit.unit, PUnit.unit) PUnit.unit = (ξ : k) ^ 2 := by
  have hl := entry_comp₂ (p.coevaluation' ▷ delta ζ g)
    (α_ (delta ζ g) (delta ζ g) (delta ζ g)).hom (delta ζ g ◁ p.evaluation')
    (b := by exact ((PUnit.unit, PUnit.unit), PUnit.unit)) (fun _ => rfl)
    (c := by exact (PUnit.unit, PUnit.unit, PUnit.unit)) (fun _ => rfl)
    (by exact (PUnit.unit, PUnit.unit)) (by exact (PUnit.unit, PUnit.unit))
  have hr := entry_comp (λ_ (delta ζ g)).hom (ρ_ (delta ζ g)).inv
    (b := by exact PUnit.unit) (fun _ => rfl)
    (by exact (PUnit.unit, PUnit.unit)) (by exact (PUnit.unit, PUnit.unit))
  have e := hl.symm.trans ((congrArg (fun f => entry f (PUnit.unit, PUnit.unit)
    (PUnit.unit, PUnit.unit)) p.evaluation_coevaluation').trans hr)
  erw [entry_whiskerRight, entry_associator, entry_whiskerLeft, entry_leftUnitor,
    entry_rightUnitor_inv] at e
  change _ * ((ζ.1.1 g g g : k) * _) =
    (((ζ.1.1 1 1 g)⁻¹ : kˣ) : k) * (((ζ.1.1 g 1 1)⁻¹ : kˣ) : k) at e
  rw [hω, h1, h2] at e
  simp only [Units.val_pow_eq_pow_val, inv_one, Units.val_one, mul_one] at e
  have hξ' : (ξ : k) ^ 4 = 1 := by rw [← Units.val_pow_eq_pow_val, hξ, Units.val_one]
  linear_combination (ξ : k) ^ 2 * e -
    (entry p.coevaluation' PUnit.unit (PUnit.unit, PUnit.unit) *
      entry p.evaluation' (PUnit.unit, PUnit.unit) PUnit.unit) * hξ'

/-- The line pairs with itself when its square is the unit. -/
theorem exists_pairing (hg : g * g = 1) (hω : ζ.1.1 g g g = ξ ^ 2) (h1 : ζ.1.1 g 1 1 = 1)
    (h2 : ζ.1.1 1 1 g = 1) (hξ : ξ ^ 4 = 1) : Nonempty (ExactPairing (delta ζ g) (delta ζ g)) := by
  have hξ' : (ξ : k) ^ 4 = 1 := by rw [← Units.val_pow_eq_pow_val, hξ, Units.val_one]
  refine ⟨⟨VecG.ofMat (fun _ _ => 1) fun _ _ h => absurd hg.symm h,
    VecG.ofMat (fun _ _ => (ξ : k) ^ 2) fun _ _ h => absurd hg h, ?_, ?_⟩⟩
  · apply VecG.hom_ext
    rintro ⟨⟨⟩, ⟨⟩⟩ ⟨⟨⟩, ⟨⟩⟩
    refine (entry_comp₂ _ _ _ (b := by exact (PUnit.unit, PUnit.unit, PUnit.unit))
      (fun _ => rfl) (c := by exact ((PUnit.unit, PUnit.unit), PUnit.unit)) (fun _ => rfl)
      _ _).trans (Eq.trans ?_ (entry_comp _ _ (b := by exact PUnit.unit) (fun _ => rfl) _ _).symm)
    erw [entry_whiskerLeft, entry_associator_inv, entry_whiskerRight, entry_rightUnitor,
      entry_leftUnitor_inv]
    change (1 : k) * ((((ζ.1.1 g g g)⁻¹ : kˣ) : k) * (ξ : k) ^ 2) =
      (ζ.1.1 g 1 1 : k) * (ζ.1.1 1 1 g : k)
    rw [hω, h1, h2]
    simp
  · apply VecG.hom_ext
    rintro ⟨⟨⟩, ⟨⟩⟩ ⟨⟨⟩, ⟨⟩⟩
    refine (entry_comp₂ _ _ _ (b := by exact ((PUnit.unit, PUnit.unit), PUnit.unit))
      (fun _ => rfl) (c := by exact (PUnit.unit, PUnit.unit, PUnit.unit)) (fun _ => rfl)
      _ _).trans (Eq.trans ?_ (entry_comp _ _ (b := by exact PUnit.unit) (fun _ => rfl) _ _).symm)
    erw [entry_whiskerRight, entry_associator, entry_whiskerLeft, entry_leftUnitor,
      entry_rightUnitor_inv]
    change (1 : k) * ((ζ.1.1 g g g : k) * (ξ : k) ^ 2) =
      (((ζ.1.1 1 1 g)⁻¹ : kˣ) : k) * (((ζ.1.1 g 1 1)⁻¹ : kˣ) : k)
    rw [hω, h1, h2]
    simp only [Units.val_pow_eq_pow_val, inv_one, Units.val_one]
    linear_combination hξ'

/-- For a self-dual line generating all degrees, the parameters are exactly `r = ξ⁻¹`,
`d = ξ ^ 2` and any `z` with `ξ - ξ⁻¹ = z (1 - ξ ^ 2)`. -/
theorem isKauffmanQuotient_line_iff (hne : g ≠ 1) (hG : ∀ a, a = 1 ∨ a = g) (hg : g * g = 1)
    (hω : ζ.1.1 g g g = ξ ^ 2) (h1 : ζ.1.1 g 1 1 = 1) (h2 : ζ.1.1 1 1 g = 1)
    (hc : ζ.1.2 g g = ξ) (hξ : ξ ^ 4 = 1) (z r d : k) :
    IsKauffmanQuotient k (delta ζ g) z r d ↔
      r = (ξ : k)⁻¹ ∧ d = (ξ : k) ^ 2 ∧ (ξ : k) - (ξ : k)⁻¹ = z * (1 - (ξ : k) ^ 2) := by
  have hb : entry (β_ (delta ζ g) (delta ζ g)).hom (PUnit.unit, PUnit.unit)
      (PUnit.unit, PUnit.unit) = (ξ : k) := congrArg Units.val hc
  have hb' : entry (β_ (delta ζ g) (delta ζ g)).inv (PUnit.unit, PUnit.unit)
      (PUnit.unit, PUnit.unit) = (ξ : k)⁻¹ := by
    refine eq_inv_of_mul_eq_one_right ?_
    rw [← hb]
    exact (entry_comp (β_ (delta ζ g) (delta ζ g)).hom (β_ (delta ζ g) (delta ζ g)).inv
      (b := by exact (PUnit.unit, PUnit.unit)) (fun _ => rfl) (by exact (PUnit.unit, PUnit.unit))
      (by exact (PUnit.unit, PUnit.unit))).symm.trans
      ((congrArg (fun f => entry f (PUnit.unit, PUnit.unit) (PUnit.unit, PUnit.unit))
        (Iso.hom_inv_id (β_ (delta ζ g) (delta ζ g)))).trans (entry_id _))
  constructor
  · intro h
    obtain ⟨p, e1, e2, -, e4, -⟩ := h.exists_pairing
    have hm := entry_mul g ξ hω h1 h2 hξ p
    have hd : d = (ξ : k) ^ 2 := by
      have f4 := (entry_comp p.coevaluation' p.evaluation' (b := by exact (PUnit.unit, PUnit.unit))
        (fun _ => rfl) PUnit.unit PUnit.unit).symm.trans
          (congrArg (fun f => entry f PUnit.unit PUnit.unit) e4)
      rw [← hm, f4]
      exact (mul_one d).symm.trans (congrArg (d * ·) (entry_id (ζ := ζ) _).symm)
    have hr : r⁻¹ = (ξ : k) := by
      have f2 := (entry_comp p.coevaluation' (β_ (delta ζ g) (delta ζ g)).hom
        (b := by exact (PUnit.unit, PUnit.unit)) (fun _ => rfl) PUnit.unit
        (by exact (PUnit.unit, PUnit.unit))).symm.trans
          (congrArg (fun f => entry f PUnit.unit (PUnit.unit, PUnit.unit)) e2)
      erw [hb] at f2
      refine (mul_left_cancel₀ (left_ne_zero_of_mul (hm ▸ pow_ne_zero 2 ξ.ne_zero)) ?_).symm
      exact f2.trans (mul_comm _ _)
    refine ⟨by rw [← hr, inv_inv], hd, ?_⟩
    have hP : entry (p.evaluation' ≫ p.coevaluation') (PUnit.unit, PUnit.unit)
        (PUnit.unit, PUnit.unit) = (ξ : k) ^ 2 :=
      (entry_comp p.evaluation' p.coevaluation' (b := by exact PUnit.unit) (fun _ => rfl)
        (by exact (PUnit.unit, PUnit.unit)) (by exact (PUnit.unit, PUnit.unit))).trans
        ((mul_comm _ _).trans hm)
    exact (congrArg₂ (· - ·) hb hb').symm.trans
      ((congrArg (fun f => entry f (PUnit.unit, PUnit.unit) (PUnit.unit, PUnit.unit)) e1).trans
        (congrArg (z * ·) (congrArg₂ (· - ·) (entry_id _) hP)))
  · rintro ⟨rfl, rfl, hz⟩
    obtain ⟨p⟩ := exists_pairing g ξ hg hω h1 h2 hξ
    have hm := entry_mul g ξ hω h1 h2 hξ p
    have hm0 := hm ▸ pow_ne_zero 2 ξ.ne_zero
    have hpow : ∀ n : ℕ, g ^ n = if n % 2 = 0 then 1 else g := fun n => by
      conv_lhs => rw [← Nat.div_add_mod n 2]
      rw [pow_add, pow_mul, pow_two, hg, one_pow, one_mul]
      rcases Nat.mod_two_eq_zero_or_one n with hn | hn <;> simp [hn]
    have : Finite G := Finite.of_surjective (fun b : Bool => if b then g else 1) fun a =>
      (hG a).elim (fun e => ⟨false, e.symm⟩) fun e => ⟨true, e.symm⟩
    have : IsFusion k (AbelianCocycleCategory k ζ) :=
      VecG.isFusion (k := k) (ω := mulAbelianCocycles₃.toCocycle ζ)
    refine ⟨inv_ne_zero ξ.ne_zero, by rw [inv_inv]; linear_combination -hz, ?_,
      ⟨p, ?_, ?_, ?_, ?_, fun n m => ?_⟩, IsLocallyFinite.hasFiniteBiproducts k _, ?_,
      fun Y => ?_, fun {Y} f hf => ?_⟩
    · refine finrank_eq_one (𝟙 _) (fun h0 => one_ne_zero (α := k) ?_) fun w =>
        ⟨entry w PUnit.unit PUnit.unit, ?_⟩
      · exact (entry_id _).symm.trans (congrArg (fun f => entry f PUnit.unit PUnit.unit) h0)
      · exact hom_ext_pt (g := g) (n := 0) (m := 0)
          ((congrArg (_ * ·) (entry_id _)).trans (mul_one _))
    · apply VecG.hom_ext
      rintro ⟨⟨⟩, ⟨⟩⟩ ⟨⟨⟩, ⟨⟩⟩
      refine (congrArg₂ (· - ·) hb hb').trans (hz.trans ?_)
      exact congrArg (z * ·) (congrArg₂ (· - ·) (entry_id _).symm ((hm.symm.trans
        (mul_comm _ _)).trans (entry_comp p.evaluation' p.coevaluation' (b := by exact PUnit.unit)
          (fun _ => rfl) (by exact (PUnit.unit, PUnit.unit))
          (by exact (PUnit.unit, PUnit.unit))).symm))
    · apply VecG.hom_ext
      rintro ⟨⟩ ⟨⟨⟩, ⟨⟩⟩
      refine (entry_comp _ _ (b := by exact (PUnit.unit, PUnit.unit)) (fun _ => rfl) _ _).trans ?_
      erw [hb]
      rw [inv_inv]
      exact mul_comm _ _
    · apply VecG.hom_ext
      rintro ⟨⟨⟩, ⟨⟩⟩ ⟨⟩
      refine (entry_comp _ _ (b := by exact (PUnit.unit, PUnit.unit)) (fun _ => rfl) _ _).trans ?_
      erw [hb]
      rw [inv_inv]
      rfl
    · apply VecG.hom_ext
      rintro ⟨⟩ ⟨⟩
      refine (entry_comp _ _ (b := by exact (PUnit.unit, PUnit.unit)) (fun _ => rfl) _ _).trans
        (hm.trans ?_)
      exact ((congrArg (_ * ·) (entry_id _)).trans (mul_one _)).symm
    · rw [range_tangleValue]
      refine Submodule.eq_top_iff'.2 fun f => ?_
      by_cases hnm : n % 2 = m % 2
      · obtain ⟨t, ht, ht0⟩ : ∃ t, IsTangleValue p n m t ∧
            entry t (pt g n) (pt g m) ≠ 0 := by
          rcases le_total n m with hle | hle
          · obtain ⟨j, rfl⟩ : ∃ j, m = n + 2 * j := ⟨(m - n) / 2, by omega⟩
            exact (exists_tangle_ne_zero g p (left_ne_zero_of_mul hm0) (right_ne_zero_of_mul hm0)
              n j).1
          · obtain ⟨j, rfl⟩ : ∃ j, n = m + 2 * j := ⟨(n - m) / 2, by omega⟩
            exact (exists_tangle_ne_zero g p (left_ne_zero_of_mul hm0) (right_ne_zero_of_mul hm0)
              m j).2
        have hft : f = (entry f (pt g n) (pt g m) / entry t (pt g n) (pt g m)) • t :=
          hom_ext_pt (div_mul_cancel₀ _ ht0).symm
        rw [hft]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ht)
      · have hf0 : f = 0 := hom_ext_pt (VecG.mat_eq_zero f (by
          rw [deg_pt, deg_pt, hpow, hpow]
          split_ifs <;> first | omega | exact hne | exact hne.symm))
        rw [hf0]
        exact zero_mem _
    · let := IsLocallyFinite.toAbelian k (AbelianCocycleCategory k ζ)
      infer_instance
    · classical
      let σ : Fin (Fintype.card Y.ι) ≃ Y.ι := (Fintype.equivFin Y.ι).symm
      let e : Fin (Fintype.card Y.ι) → ℕ := fun j => if Y.deg (σ j) = 1 then 0 else 1
      have he : ∀ j, (BraidRep.tensorPow (delta ζ g) (e j)).deg (pt g (e j)) = Y.deg (σ j) :=
        fun j => by
          rw [deg_pt]
          by_cases hy : Y.deg (σ j) = 1
          · simp [e, hy]
          · simp only [e, if_neg hy, pow_one]
            exact ((hG _).resolve_left hy).symm
      refine ⟨_, e, fun j => VecG.ofMat (fun i _ => if i = σ j then 1 else 0) ?_,
        fun j => VecG.ofMat (fun _ i => if i = σ j then 1 else 0) ?_, ?_⟩
      · intro i i' hi
        rw [eq_pt g _ i', he] at hi
        exact if_neg fun (hij : _ = σ j) => hi (by rw [hij])
      · intro i' i hi
        rw [eq_pt g _ i', he] at hi
        exact if_neg fun (hij : _ = σ j) => hi (by rw [hij])
      · apply VecG.hom_ext
        intro a b
        refine (entry_sum _ _ a b).trans ?_
        refine (Finset.sum_congr rfl fun j _ => entry_comp _ _ (eq_pt g (e j)) a b).trans ?_
        refine (Equiv.sum_comp σ fun y =>
          (if a = y then (1 : k) else 0) * (if b = y then (1 : k) else 0)).trans ?_
        refine Eq.trans ?_ (Matrix.one_apply (i := a) (j := b)).symm
        simp
    · classical
      obtain ⟨y, hy⟩ : ∃ y, entry f PUnit.unit y ≠ 0 := by
        by_contra h0
        push Not at h0
        exact hf (VecG.hom_ext fun _ b => h0 b)
      have hy1 : Y.deg y = 1 := by
        by_contra h0
        exact hy (VecG.mat_eq_zero f (Ne.symm h0))
      refine ⟨VecG.ofMat (fun i _ => if i = y then 1 else 0) (fun i _ hi => if_neg fun hij =>
        hi (by rw [hij, hy1]; rfl)), fun h0 => hy ?_⟩
      refine Eq.trans ?_ (congrArg (fun f => entry f PUnit.unit PUnit.unit) h0)
      refine Eq.trans ?_ (VecG.mat_comp_apply f _ _ _).symm
      exact ((Finset.sum_eq_single y (fun j _ hj => mul_eq_zero_of_right _ (if_neg hj))
        (fun hn => absurd (Finset.mem_univ y) hn)).trans
          ((congrArg (_ * ·) (if_pos rfl)).trans (mul_one _))).symm

/-- If some degree is out of reach of the generator, the category is no such quotient. -/
theorem not_isKauffmanQuotient_of_unreached (hg : g * g = 1) {a : G} (ha : a ≠ 1) (ha' : a ≠ g)
    (z r d : k) : ¬ IsKauffmanQuotient k (delta ζ g) z r d := fun h => by
  obtain ⟨l, e, i, q, hsum⟩ := h.exists_retract (delta ζ a)
  have hz : ∀ j, i j = 0 := fun j => VecG.hom_ext fun x y => VecG.mat_eq_zero _ (by
    rw [eq_pt g (e j) y, deg_pt, ← Nat.div_add_mod (e j) 2, pow_add, pow_mul, pow_two, hg,
      one_pow, one_mul]
    rcases Nat.mod_two_eq_zero_or_one (e j) with hn | hn <;> simp only [hn, pow_zero, pow_one] <;>
      assumption)
  simp only [hz, Limits.zero_comp, Finset.sum_const_zero] at hsum
  exact zero_ne_one (α := k) ((congrArg (fun f => entry f PUnit.unit PUnit.unit) hsum).trans
    (entry_id _))

end Lines

section Examples

variable {k : Type w} [Field k] (ξ : kˣ) (hξ : ξ ^ 4 = 1)

/-- The abelian cocycle of the lines graded by two degrees. -/
abbrev twoDegrees : mulAbelianCocycles₃ (Multiplicative (ZMod 2)) kˣ :=
  mulAbelianCocycles₃.cyclic (n := 2) ξ hξ hξ

/-- Lines of two degrees with self-braiding `ξ`: `O(1)`, the fermion and the semions, with
exactly these parameters. -/
theorem isKauffmanQuotient_iff (z r d : k) :
    IsKauffmanQuotient k (delta (twoDegrees ξ hξ) (Multiplicative.ofAdd (1 : ZMod 2))) z r d ↔
      r = (ξ : k)⁻¹ ∧ d = (ξ : k) ^ 2 ∧ (ξ : k) - (ξ : k)⁻¹ = z * (1 - (ξ : k) ^ 2) :=
  isKauffmanQuotient_line_iff _ ξ (by decide) (by decide) (by decide) rfl (pow_zero ξ)
    (pow_zero ξ) (pow_one ξ) hξ z r d

/-- `O(1)`: the Brauer category of loop value one, and the skein category with `r = 1` at any
`z`. -/
theorem orthogonal_one (z : k) : IsKauffmanQuotient k
    (delta (twoDegrees (1 : kˣ) (one_pow _)) (Multiplicative.ofAdd (1 : ZMod 2))) z 1 1 :=
  (isKauffmanQuotient_iff _ _ z 1 1).2 ⟨by simp, by simp, by simp⟩

/-- `O(1)` does not have loop value two. -/
theorem not_orthogonal_one_two (z r : k) : ¬ IsKauffmanQuotient k
    (delta (twoDegrees (1 : kˣ) (one_pow _)) (Multiplicative.ofAdd (1 : ZMod 2))) z r 2 :=
  fun h => by
    have h2 := ((isKauffmanQuotient_iff _ _ z r 2).1 h).2.1
    rw [Units.val_one, one_pow] at h2
    exact one_ne_zero (α := k) (by linear_combination h2)

/-- The lines of four degrees are not generated by the one of degree two. -/
theorem not_isKauffmanQuotient_four (z r d : k) : ¬ IsKauffmanQuotient k
    (delta (mulAbelianCocycles₃.cyclic (n := 4) (1 : kˣ) (one_pow _) (one_pow _))
      (Multiplicative.ofAdd (2 : ZMod 4))) z r d :=
  not_isKauffmanQuotient_of_unreached _ (by decide) (a := Multiplicative.ofAdd (1 : ZMod 4))
    (by decide) (by decide) z r d

end Examples

section Bare

/-- The graded lines alone: the trivially braided objects of two degrees with one index. -/
def isLine : ObjectProperty (AbelianCocycleCategory ℂ (twoDegrees (1 : ℂˣ) (one_pow _))) :=
  fun X => Nonempty (Unique X.ι)

instance : isLine.IsMonoidal where
  prop_unit := ⟨inferInstanceAs (Unique PUnit)⟩
  prop_tensor _ _ := fun ⟨a⟩ ⟨b⟩ =>
    ⟨{ default := (a.default, b.default), uniq := fun ⟨i, j⟩ => Prod.ext (a.uniq i) (b.uniq j) }⟩

/-- The powers of the line of `O(1)` without their sums are not the quotient with the kink and
loop value of `O(1)`, though all its morphisms are tangles. -/
theorem not_isKauffmanQuotient_bareLines (z : ℂ) :
    ¬ IsKauffmanQuotient ℂ (D := isLine.FullSubcategory)
      ⟨delta (twoDegrees (1 : ℂˣ) (one_pow _)) (Multiplicative.ofAdd (1 : ZMod 2)),
        ⟨inferInstanceAs (Unique PUnit)⟩⟩ z 1 1 := fun h => by
  obtain ⟨Y, hY⟩ := exists_matrix_endomorphisms h
  obtain ⟨u⟩ := Y.property
  have hle : Module.finrank ℂ (Y ⟶ Y) ≤ 1 := by
    refine finrank_le_one (𝟙 Y) fun f =>
      ⟨entry f.hom default default, ObjectProperty.hom_ext _ (VecG.hom_ext fun i j => ?_)⟩
    obtain rfl := Subsingleton.elim i default
    obtain rfl := Subsingleton.elim j default
    exact (congrArg (entry f.hom default default * ·) (entry_id (A := Y.obj) default)).trans
      (mul_one _)
  omega

end Bare

/-- **A quotient with a three-term square.** At the symplectic bounds three and three, where
`q ^ 2` has order fourteen and `r = -q ^ 7`, there is a quotient in which the braiding of the
generator with itself has the three different eigenvalues `q`, `-q⁻¹`, `r⁻¹`. -/
theorem exists_three_eigenvalues :
    ∃ (D : Type 1) (_ : Category.{0} D) (_ : Preadditive D) (_ : Linear ℂ D)
      (_ : MonoidalCategory D) (_ : MonoidalPreadditive D) (_ : MonoidalLinear ℂ D)
      (_ : BraidedCategory D) (V : D) (q r : ℂ),
      IsKauffmanQuotient ℂ V (q - q⁻¹) r (1 + (r - r⁻¹) / (q - q⁻¹)) ∧
        IsPrimitiveRoot (q ^ 2) 14 ∧ r = -q ^ 7 ∧
        q ≠ -q⁻¹ ∧ q ≠ r⁻¹ ∧ -q⁻¹ ≠ r⁻¹ ∧ braidingEigenvalues ℂ V = {q, -q⁻¹, r⁻¹} := by
  obtain ⟨C, _, _, _, _, _, _, _, _, _, Y, q, r, -, hK, hl, hr, -, he, h1, h2, h3⟩ :=
    exists_symplectic_threeEigenvalues.{0, 1} (N := 3) (M := 3) le_rfl le_rfl
  exact ⟨C, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, Y (YoungDiagram.ofRowLens [1] (by decide)), q, r, hK, hl, hr, h1,
    h2, h3, he⟩

/-- **The properties fix the category.** Two semisimple quotients with the same parameters, the loop
value not zero, are braided equivalent, the generators corresponding. -/
theorem exists_equivalence {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]
    {D : Type u} [Category.{v} D] [Abelian D] [Linear k D] [MonoidalCategory D]
    [MonoidalPreadditive D] [MonoidalLinear k D] [BraidedCategory D] [IsSemisimple D]
    {D' : Type u} [Category.{v} D'] [Abelian D'] [Linear k D'] [MonoidalCategory D']
    [MonoidalPreadditive D'] [MonoidalLinear k D'] [BraidedCategory D'] [IsSemisimple D']
    {V : D} {V' : D'} {z r d : k} (h : IsKauffmanQuotient k V z r d)
    (h' : IsKauffmanQuotient k V' z r d) (hd : d ≠ 0) :
    ∃ (F : D ⥤ D') (_ : F.Braided), IsBraidedEquivalence k F ∧ Nonempty (F.obj V ≅ V') :=
  h.exists_braided_equivalence h' hd

/-- **Loop value zero.** The strand is then negligible: for every admissible skein parameter and
kink value the vector spaces, generated by the zero object, are the quotient. -/
theorem isKauffmanQuotient_loop_zero {z r : ℂ} (hr : r ≠ 0) (hzr : r - r⁻¹ = -z) :
    IsKauffmanQuotient ℂ SmallQuotient.zeroObj z r 0 :=
  SmallQuotient.isKauffmanQuotient_zero hr hzr

/-- The semion is the category of type `Sp(1)`, that of `2 × 2` matrices, at the twelfth root of unity `q = (√3 + i) / 2`:
`r = -q ^ 3` and the loop value is `1 + (r - r⁻¹) / (q - q⁻¹)`. -/
theorem semion_symplectic :
    ∃ (q : ℂ) (ξ : ℂˣ) (hξ : ξ ^ 4 = 1), (ξ : ℂ) = Complex.I ∧ q ^ 12 = 1 ∧
      IsKauffmanQuotient ℂ (delta (twoDegrees ξ hξ) (Multiplicative.ofAdd (1 : ZMod 2)))
        (q - q⁻¹) (-q ^ (2 + 1))
        (1 + (-q ^ (2 + 1) - (-q ^ (2 + 1))⁻¹) / (q - q⁻¹)) := by
  have h3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  set q : ℂ := ((Real.sqrt 3 : ℝ) + Complex.I) / 2 with hq
  have hinv : q⁻¹ = ((Real.sqrt 3 : ℝ) - Complex.I) / 2 := by
    refine inv_eq_of_mul_eq_one_right ?_
    linear_combination h3 / 4 - hI / 4
  have hz : q - q⁻¹ = Complex.I := by rw [hinv, hq]; ring
  have hq3 : q ^ 3 = Complex.I := by
    rw [hq]
    linear_combination (((Real.sqrt 3 : ℝ) : ℂ) / 8 + 3 / 8 * Complex.I) * h3 +
      (3 / 8 * ((Real.sqrt 3 : ℝ) : ℂ) + Complex.I / 8) * hI
  have hξ : (Units.mk0 Complex.I Complex.I_ne_zero) ^ 4 = 1 := Units.ext (by simp)
  refine ⟨q, _, hξ, rfl, by rw [show 12 = 3 * 4 from rfl, pow_mul, hq3, Complex.I_pow_four], ?_⟩
  rw [isKauffmanQuotient_iff, hz, hq3]
  simp only [Units.val_mk0, Complex.inv_I, Complex.I_sq, inv_neg, neg_neg]
  refine ⟨trivial, ?_, by ring⟩
  field_simp
  ring

section Minus

open ParityTwistSanity

variable {k : Type*} [Field k] {D : Type*} [Category D] [Preadditive D] [Linear k D]
  [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear k D] [BraidedCategory D]

/-- The quotients by the relations (9.2) are the parity twists of the quotients by (9.1): where
the generator is odd and `ξ ^ 2 = -1`, the twist satisfies `σ + σ⁻¹ = ξ z (1 + ι π)` and
`σ ∘ ι = ξ r⁻¹ ι`, with loop value `-d`. -/
theorem minus_relations_of_parityTwist {V : D} {z r d : k} (h : IsKauffmanQuotient k V z r d)
    (γ : Grading (Multiplicative (ZMod 2)) D) (hV : γ.component (Multiplicative.ofAdd 1) V)
    (ξ : kˣ) (hξ : ξ ^ 4 = 1) (h2 : (ξ : k) ^ 2 = -1) :
    ∃ p : ExactPairing ((ofBase γ ξ hξ).obj V) ((ofBase γ ξ hξ).obj V),
      (β_ ((ofBase γ ξ hξ).obj V) ((ofBase γ ξ hξ).obj V)).hom +
          (β_ ((ofBase γ ξ hξ).obj V) ((ofBase γ ξ hξ).obj V)).inv =
        ((ξ : k) * z) • (𝟙 _ + p.evaluation' ≫ p.coevaluation') ∧
      p.coevaluation' ≫ (β_ ((ofBase γ ξ hξ).obj V) ((ofBase γ ξ hξ).obj V)).hom =
        ((ξ : k) * r⁻¹) • p.coevaluation' := by
  obtain ⟨p, hsk, hk, -, -, -⟩ := h.exists_pairing
  obtain ⟨p', hc, hsk'⟩ := skein_relation_minus γ ξ hξ hV h2 p hsk
  refine ⟨p', hsk', ?_⟩
  rw [hc, braiding_odd γ ξ hξ hV hV]
  change p.coevaluation' ≫ ((ξ : k) • (β_ V V).hom) = ((ξ : k) * r⁻¹) • p.coevaluation'
  rw [Linear.comp_smul, hk, smul_smul]

end Minus

end TubaWenzl.KauffmanQuotientSanity
