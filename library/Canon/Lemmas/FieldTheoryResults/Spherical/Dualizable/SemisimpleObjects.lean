/-
Counting morphisms in semisimple categories over fields that need not be algebraically closed.
-/
import Canon.Lemmas.Semisimple.Multiplicity
import Canon.Lemmas.TensorCat.LocallyFinite
import Canon.Lemmas.TensorCat.SemisimpleDirectSum
import Canon.Lemmas.TensorCat.SemisimpleHom
import Mathlib.CategoryTheory.Preadditive.Schur

/-!
# Objects of semisimple categories over any field

In a semisimple locally finite category the multiples of a simple object `u` with scalar
endomorphisms are recognised by dimensions of morphism spaces, over every field.

* `FieldTheoryResults.Spherical.nonempty_iso_copies_of_finrank_hom`: by the morphisms out of an object.
* `FieldTheoryResults.Spherical.nonempty_iso_copies_of_finrank_end`: by the morphisms from `u` and the
  endomorphisms.
* `FieldTheoryResults.Spherical.finrank_hom_comm`: morphisms in the two directions.
* `FieldTheoryResults.Spherical.simple_of_finrank_end_eq_one`,
  `FieldTheoryResults.Spherical.simple_of_forall_isIso`: simple objects.
-/

namespace FieldTheoryResults.Spherical

open CategoryTheory CategoryTheory.Limits TensorCat

noncomputable section

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

section Schur

variable [HasFiniteBiproducts C]

/-- Morphisms out of copies of an object. -/
theorem finrank_copies_hom [IsLocallyFinite k C] (d : ℕ) (u a : C) :
    Module.finrank k ((⨁ fun _ : Fin d => u) ⟶ a) = d * Module.finrank k (u ⟶ a) := by
  have := IsLocallyFinite.finite_hom (k := k) u a
  rw [(Semisimple.biproductHomEquiv (k := k) (fun _ : Fin d => u) a).finrank_eq,
    Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- Morphisms into copies of an object. -/
theorem finrank_hom_copies [IsLocallyFinite k C] (d : ℕ) (u a : C) :
    Module.finrank k (a ⟶ ⨁ fun _ : Fin d => u) = d * Module.finrank k (a ⟶ u) := by
  have := IsLocallyFinite.finite_hom (k := k) a u
  rw [(Semisimple.homBiproductEquiv (k := k) (fun _ : Fin d => u) a).finrank_eq,
    Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

omit [Linear k C] in
/-- A finite biproduct with all summands but one zero is that summand. -/
theorem nonempty_biproduct_iso_of_isZero {ι : Type} [Finite ι] {S : ι → C} (i₀ : ι)
    (h : ∀ i, i ≠ i₀ → IsZero (S i)) : Nonempty (⨁ S ≅ S i₀) := by
  classical
  refine ⟨{ hom := biproduct.π S i₀, inv := biproduct.ι S i₀, hom_inv_id := ?_,
            inv_hom_id := biproduct.ι_π_self S i₀ }⟩
  refine biproduct.hom_ext' _ _ fun i => ?_
  by_cases hi : i = i₀
  · subst hi
    simp
  · exact (h i hi).eq_of_src _ _

end Schur

/-- A fully faithful linear functor keeps the dimensions of spaces of morphisms. -/
theorem finrank_map_hom {D : Type*} [Category* D] [Preadditive D] [Linear k D] (F : C ⥤ D)
    [F.Full] [F.Faithful] [F.Additive] [F.Linear k] (x y : C) :
    Module.finrank k (F.obj x ⟶ F.obj y) = Module.finrank k (x ⟶ y) :=
  ((LinearEquiv.ofBijective (F.mapLinearMap k (X := x) (Y := y))
    ⟨F.map_injective, F.map_surjective⟩).finrank_eq).symm

variable [IsLocallyFinite k C] [IsSemisimple C]

include k in
/-- Every object is a finite biproduct of simple objects. -/
theorem exists_iso_biproduct_simple [HasFiniteBiproducts C] (x : C) :
    ∃ (n : ℕ) (S : Fin n → C), (∀ i, Simple (S i)) ∧ Nonempty (x ≅ ⨁ S) := by
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := exists_bicone_simple k x
  exact ⟨n, S, hS, ⟨e ≪≫ biproduct.uniqueUpToIso S hb⟩⟩

include k in
/-- An object that is not zero has a simple summand. -/
theorem exists_simple_summand {x : C} (h : ¬ IsZero x) :
    ∃ (S : C) (i : S ⟶ x) (p : x ⟶ S), Simple S ∧ i ≫ p = 𝟙 S := by
  have := IsLocallyFinite.hasFiniteBiproducts k C
  obtain ⟨n, S, hS, ⟨e⟩⟩ := exists_iso_biproduct_simple (k := k) x
  cases n with
  | zero =>
    refine absurd (IsZero.of_iso ?_ e) h
    rw [IsZero.iff_id_eq_zero]
    exact biproduct.hom_ext' _ _ fun i => Fin.elim0 i
  | succ n => exact ⟨S 0, biproduct.ι S 0 ≫ e.inv, e.hom ≫ biproduct.π S 0, hS 0, by simp⟩

omit [IsLocallyFinite k C] [IsSemisimple C] in
/-- A nonzero space of morphisms has a nonzero morphism. -/
theorem exists_ne_zero_of_finrank_ne_zero {x y : C} (h : Module.finrank k (x ⟶ y) ≠ 0) :
    ∃ f : x ⟶ y, f ≠ 0 := by
  by_contra hc
  simp only [not_exists, not_not] at hc
  have : Subsingleton (x ⟶ y) := ⟨fun f g => (hc f).trans (hc g).symm⟩
  exact h Module.finrank_zero_of_subsingleton

omit [IsSemisimple C] in
/-- A morphism that is not zero makes the space of morphisms nonzero. -/
theorem finrank_ne_zero_of_ne_zero {x y : C} {f : x ⟶ y} (h : f ≠ 0) :
    Module.finrank k (x ⟶ y) ≠ 0 := fun hc => by
  have := IsLocallyFinite.finite_hom (k := k) x y
  have : Subsingleton (x ⟶ y) := Module.finrank_zero_iff.1 hc
  exact h (Subsingleton.elim _ _)

include k in
omit [IsSemisimple C] in
/-- Simple objects with a nonzero space of morphisms are isomorphic. -/
theorem nonempty_iso_of_finrank_ne_zero {x y : C} [Simple x] [Simple y]
    (h : Module.finrank k (x ⟶ y) ≠ 0) : Nonempty (x ≅ y) := by
  have := IsLocallyFinite.hasKernels k C
  obtain ⟨f, hf⟩ := exists_ne_zero_of_finrank_ne_zero h
  have := isIso_of_hom_simple hf
  exact ⟨asIso f⟩

include k in
omit [IsSemisimple C] in
/-- A simple summand of copies of a simple object is that object. -/
theorem nonempty_iso_of_retract_copies [HasFiniteBiproducts C] {x u : C} [Simple x] [Simple u]
    {d : ℕ} (i : x ⟶ ⨁ fun _ : Fin d => u) (p : (⨁ fun _ : Fin d => u) ⟶ x)
    (h : i ≫ p = 𝟙 x) : d ≠ 0 ∧ Nonempty (x ≅ u) := by
  have hx := finrank_ne_zero_of_ne_zero (k := k) (f := i) fun hi => id_nonzero x (by
    rw [← h, hi, zero_comp])
  rw [finrank_hom_copies] at hx
  exact ⟨left_ne_zero_of_mul hx, nonempty_iso_of_finrank_ne_zero (right_ne_zero_of_mul hx)⟩

include k in
omit [IsSemisimple C] in
/-- A nonzero summand of a simple object is that object. -/
theorem nonempty_iso_of_retract {x y : C} [Simple y] (i : x ⟶ y) (p : y ⟶ x) (h : i ≫ p = 𝟙 x)
    (hx : ¬ IsZero x) : Nonempty (x ≅ y) := by
  have := IsLocallyFinite.hasKernels k C
  have : Mono i := by
    have : IsSplitMono i := IsSplitMono.mk' ⟨p, h⟩
    infer_instance
  have hi : i ≠ 0 := fun hi => hx ((IsZero.iff_id_eq_zero x).2 (by rw [← h, hi, zero_comp]))
  have := isIso_of_mono_of_nonzero hi
  exact ⟨asIso i⟩

variable [HasFiniteBiproducts C]

/-- The spaces of morphisms in the two directions have one dimension, whatever the endomorphisms
of the simple objects. -/
theorem finrank_hom_comm (x y : C) :
    Module.finrank k (x ⟶ y) = Module.finrank k (y ⟶ x) := by
  obtain ⟨n, S, hS, ⟨e⟩⟩ := exists_iso_biproduct_simple (k := k) x
  obtain ⟨m, T, hT, ⟨g⟩⟩ := exists_iso_biproduct_simple (k := k) y
  have hfin := fun a b : C => IsLocallyFinite.finite_hom (k := k) a b
  have expand : ∀ {a b : ℕ} (U : Fin a → C) (V : Fin b → C),
      Module.finrank k ((⨁ U) ⟶ ⨁ V) = ∑ i, ∑ j, Module.finrank k (U i ⟶ V j) := fun U V => by
    rw [(Semisimple.biproductHomEquiv (k := k) U (⨁ V)).finrank_eq, Module.finrank_pi_fintype]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(Semisimple.homBiproductEquiv (k := k) V (U i)).finrank_eq, Module.finrank_pi_fintype]
  rw [(Linear.homCongr k e g).finrank_eq, (Linear.homCongr k g e).finrank_eq, expand, expand,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have := hS i
  have := hT j
  by_cases h : Nonempty (S i ≅ T j)
  · obtain ⟨φ⟩ := h
    exact (Linear.homCongr k (Iso.refl (S i)) φ.symm).finrank_eq.trans
      (Linear.homCongr k φ (Iso.refl (S i))).finrank_eq
  · have h₁ : Module.finrank k (S i ⟶ T j) = 0 :=
      by_contra fun hc => h (nonempty_iso_of_finrank_ne_zero hc)
    have h₂ : Module.finrank k (T j ⟶ S i) = 0 :=
      by_contra fun hc => h ((nonempty_iso_of_finrank_ne_zero hc).map Iso.symm)
    rw [h₁, h₂]

include k in
/-- An object with one-dimensional endomorphisms is simple. -/
theorem simple_of_finrank_end_eq_one {x : C} (h : Module.finrank k (x ⟶ x) = 1) : Simple x := by
  obtain ⟨n, S, hS, ⟨e⟩⟩ := exists_iso_biproduct_simple (k := k) x
  have hfin := fun a b : C => IsLocallyFinite.finite_hom (k := k) a b
  have hn : n ≤ 1 := by
    have key : Module.finrank k (x ⟶ x) = ∑ i, Module.finrank k (S i ⟶ ⨁ S) := by
      rw [(Linear.homCongr k e e).finrank_eq,
        (Semisimple.biproductHomEquiv (k := k) S (⨁ S)).finrank_eq, Module.finrank_pi_fintype]
    have h1 : ∀ i, 1 ≤ Module.finrank k (S i ⟶ ⨁ S) := fun i =>
      Nat.one_le_iff_ne_zero.2 (finrank_ne_zero_of_ne_zero (f := biproduct.ι S i) fun hi =>
        id_nonzero (S i) (by rw [← biproduct.ι_π_self S i, hi, zero_comp]))
    have h2 := Finset.sum_le_sum (s := Finset.univ) fun i _ => h1 i
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h2
    omega
  interval_cases n
  · exfalso
    have hz : IsZero (⨁ S) := (IsZero.iff_id_eq_zero _).2
      (biproduct.hom_ext' _ _ fun i => Fin.elim0 i)
    have : Subsingleton (x ⟶ x) := ⟨fun f g => (hz.of_iso e).eq_of_src f g⟩
    rw [Module.finrank_zero_of_subsingleton] at h
    omega
  · have := hS 0
    exact Simple.of_iso (e ≪≫ biproductUniqueIso S)

include k in
omit [HasFiniteBiproducts C] in
/-- An object that is not zero and whose nonzero endomorphisms are invertible is simple. -/
theorem simple_of_forall_isIso {x : C} (hx : ¬ IsZero x) (h : ∀ f : x ⟶ x, f ≠ 0 → IsIso f) :
    Simple x := by
  obtain ⟨S, i, p, hS, hip⟩ := exists_simple_summand (k := k) hx
  have hne : p ≫ i ≠ 0 := fun hc => id_nonzero S (by
    calc 𝟙 S = i ≫ (p ≫ i) ≫ p := by simp [hip]
      _ = 0 := by rw [hc]; simp)
  have := h _ hne
  have hpi : p ≫ i = 𝟙 x := by
    rw [← cancel_epi (p ≫ i), Category.comp_id]
    simp [reassoc_of% hip]
  exact Simple.of_iso ⟨p, i, hpi, hip⟩

include k in
/-- An object is `d` copies of a simple object `u` with scalar endomorphisms when the morphisms out
of it to simple objects are `d` times those out of `u`. -/
theorem nonempty_iso_copies_of_finrank_hom {u : C} [Simple u]
    (hu : Module.finrank k (u ⟶ u) = 1) (x : C) (d : ℕ)
    (h : ∀ a : C, Simple a → Module.finrank k (x ⟶ a) = d * Module.finrank k (u ⟶ a)) :
    Nonempty (x ≅ ⨁ fun _ : Fin d => u) := by
  obtain ⟨n, S, hS, ⟨e⟩⟩ := exists_iso_biproduct_simple (k := k) x
  have hfin := fun a b : C => IsLocallyFinite.finite_hom (k := k) a b
  have hS' : ∀ i, Nonempty (u ≅ S i) := fun i => by
    have h' : Module.finrank k (x ⟶ S i) ≠ 0 :=
      finrank_ne_zero_of_ne_zero (f := e.hom ≫ biproduct.π S i) fun hc => id_nonzero (S i) (by
        calc 𝟙 (S i) = (biproduct.ι S i ≫ e.inv) ≫ e.hom ≫ biproduct.π S i := by simp
          _ = 0 := by rw [hc, comp_zero])
    rw [h (S i) (hS i)] at h'
    exact nonempty_iso_of_finrank_ne_zero (right_ne_zero_of_mul h')
  have e' : x ≅ ⨁ fun _ : Fin n => u := e ≪≫ biproduct.mapIso fun i => (hS' i).some.symm
  have hn := h u ‹Simple u›
  rw [(Linear.homCongr k e' (Iso.refl u)).finrank_eq, finrank_copies_hom, hu, mul_one,
    mul_one] at hn
  exact hn ▸ ⟨e'⟩

include k in
/-- An object is `d` copies of a simple object `u` with scalar endomorphisms when it receives `d`
independent morphisms from `u` and has endomorphisms of dimension `d * d`. -/
theorem nonempty_iso_copies_of_finrank_end {u : C} [Simple u]
    (hu : Module.finrank k (u ⟶ u) = 1) (x : C) (d : ℕ) (h : Module.finrank k (u ⟶ x) = d)
    (hx : Module.finrank k (x ⟶ x) = d * d) : Nonempty (x ≅ ⨁ fun _ : Fin d => u) := by
  classical
  obtain ⟨n, S, hS, ⟨e⟩⟩ := exists_iso_biproduct_simple (k := k) x
  have hfin := fun a b : C => IsLocallyFinite.finite_hom (k := k) a b
  have := IsLocallyFinite.hasKernels k C
  have := hS
  let g : Finset (Fin n) := Finset.univ.filter fun i => Nonempty (u ≅ S i)
  have hd : g.card = d := by
    rw [← h, (Linear.homCongr k (Iso.refl u) e).finrank_eq]
    exact (finrank_hom_biproduct_of_finrank_end S u hu).symm
  have he : Module.finrank k (x ⟶ x) = ∑ i, Module.finrank k (S i ⟶ ⨁ S) := by
    rw [(Linear.homCongr k e e).finrank_eq,
      (Semisimple.biproductHomEquiv (k := k) S (⨁ S)).finrank_eq, Module.finrank_pi_fintype]
  have hin : ∀ i ∈ g, Module.finrank k (S i ⟶ ⨁ S) = d := fun i hi => by
    obtain ⟨φ⟩ := (Finset.mem_filter.1 hi).2
    rw [(Linear.homCongr k φ.symm (Iso.refl _)).finrank_eq, finrank_hom_biproduct_of_finrank_end
      S u hu]
    exact hd
  have hout : ∀ i, 1 ≤ Module.finrank k (S i ⟶ ⨁ S) := fun i =>
    Nat.one_le_iff_ne_zero.2 (finrank_ne_zero_of_ne_zero (f := biproduct.ι S i) fun hc =>
      id_nonzero (S i) (by rw [← biproduct.ι_π_self S i, hc, zero_comp]))
  have hall : gᶜ = ∅ := by
    rw [← Finset.card_eq_zero]
    have h₁ : ∑ i ∈ g, Module.finrank k (S i ⟶ ⨁ S) = d * d := by
      rw [Finset.sum_congr rfl hin, Finset.sum_const, smul_eq_mul, hd]
    have h₂ := Finset.sum_le_sum (s := gᶜ) fun i _ => hout i
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at h₂
    have h₃ := Finset.sum_add_sum_compl g fun i => Module.finrank k (S i ⟶ ⨁ S)
    omega
  have hg : g = Finset.univ := by rwa [← Finset.compl_eq_empty_iff]
  obtain rfl : n = d := by rw [← hd, hg, Finset.card_univ, Fintype.card_fin]
  exact ⟨e ≪≫ biproduct.mapIso fun i =>
    (Finset.mem_filter.1 (hg.symm ▸ Finset.mem_univ i : i ∈ g)).2.some.symm⟩

end

end FieldTheoryResults.Spherical
