import Mathlib.Algebra.Homology.HomotopyCategory.Acyclic
import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone
import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
import Mathlib.Algebra.Homology.TotalComplex
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives

/-!
# Quasi-isomorphisms of total complexes of half-plane bicomplexes

A morphism of bicomplexes vanishing above second degree `0` that is a quasi-isomorphism on every
row (fixed second index) induces a quasi-isomorphism of total complexes, in an abelian category
with enough injectives, so in a Grothendieck abelian category.

Exactness is tested by maps into injectives. Such a map out of a total complex is a family indexed
by the bidegrees, so the solution is found row by row downwards from degree `0`, and no
commutation of homology with infinite sums enters.
-/

noncomputable section

open CategoryTheory Limits CochainComplex HomComplex

universe v u

namespace ClassicalLanglands.DerivedTensor

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- A complex is exact at the middle as soon as every map to an injective killing the incoming
differential factors through the outgoing one. -/
theorem exact_of_forall_factor [EnoughInjectives C] (S : ShortComplex C)
    (h : ∀ (I : C) [Injective I] (f : S.X₂ ⟶ I), S.f ≫ f = 0 → ∃ g, S.g ≫ g = f) : S.Exact := by
  obtain ⟨g, hg⟩ := h (Injective.under (cokernel S.f)) (cokernel.π S.f ≫ Injective.ι _) (by simp)
  rw [S.exact_iff_kernel_ι_comp_cokernel_π_zero, ← cancel_mono (Injective.ι (cokernel S.f)),
    Category.assoc, ← hg, kernel.condition_assoc, zero_comp, zero_comp]

/-- A morphism of complexes is a quasi-isomorphism if and only if its cone is acyclic. -/
theorem quasiIso_iff_acyclic_mappingCone {K L : CochainComplex C ℤ} (φ : K ⟶ L) :
    QuasiIso φ ↔ (mappingCone φ).Acyclic := by
  have h := (HomotopyCategory.subcategoryAcyclic C).trW_iff_of_distinguished _
    (HomotopyCategory.mappingCone_triangleh_distinguished φ)
  rw [← HomotopyCategory.quasiIso_eq_trW_subcategoryAcyclic] at h
  rw [← HomologicalComplex.mem_quasiIso_iff, ← HomotopyCategory.quotient_map_mem_quasiIso_iff,
    ← HomotopyCategory.quotient_obj_mem_subcategoryAcyclic_iff_acyclic]
  exact h

/-- For a quasi-isomorphism `φ : K ⟶ L`, a pair of families of maps to an injective forming a
cocycle of the dual cone is a coboundary, in all degrees at once. -/
theorem exists_dual_cone_preimage {K L : CochainComplex C ℤ} (φ : K ⟶ L) [QuasiIso φ]
    (I : C) [Injective I] (a : ∀ m, L.X m ⟶ I) (b : ∀ m, K.X m ⟶ I)
    (ha : ∀ m, L.d m (m + 1) ≫ a (m + 1) = 0)
    (hb : ∀ m, φ.f m ≫ a m = K.d m (m + 1) ≫ b (m + 1)) :
    ∃ (a' : ∀ m, L.X m ⟶ I) (b' : ∀ m, K.X m ⟶ I),
      (∀ m, a m = L.d m (m + 1) ≫ a' (m + 1)) ∧
      ∀ m, b m = φ.f m ≫ a' m - K.d m (m + 1) ≫ b' (m + 1) := by
  have hA := (quasiIso_iff_acyclic_mappingCone φ).1 inferInstance
  have key : ∀ l m, ∀ h : l + 1 = m, ∃ g : (mappingCone φ).X m ⟶ I,
      (mappingCone φ).d l m ≫ g =
        (mappingCone.snd φ).v l l (add_zero l) ≫ a l +
          (mappingCone.fst φ).1.v l m h ≫ b m := fun l m h => by
    have hex := ((mappingCone φ).exactAt_iff' (l - 1) l m (by simp) (by simp [h])).1 (hA l)
    refine ⟨hex.descToInjective _ ?_, hex.comp_descToInjective _ _⟩
    change (mappingCone φ).d (l - 1) l ≫ _ = 0
    obtain ⟨j, rfl⟩ : ∃ j, l = j + 1 := ⟨l - 1, by omega⟩
    obtain rfl : m = j + 1 + 1 := h.symm
    rw [show j + 1 - 1 = j by omega, mappingCone.ext_from_iff φ (j + 1) j rfl]
    constructor
    · rw [mappingCone.inl_v_d_assoc φ (j + 1) j (j + 1 + 1) (by omega) (by omega)]
      simp [hb]
    · rw [mappingCone.inr_f_d_assoc]
      simp [ha]
  choose g hg using key
  have ha' : ∀ m, a (m - 1) = L.d (m - 1) m ≫ (mappingCone.inr φ).f m ≫ g (m - 1) m (by omega) :=
    fun m => by
      rw [← mappingCone.inr_f_d_assoc, hg]
      simp
  have hb' : ∀ m, b (m - 1) = φ.f (m - 1) ≫ (mappingCone.inr φ).f (m - 1) ≫
        g (m - 1 - 1) (m - 1) (by omega) -
      K.d (m - 1) m ≫ (mappingCone.inl φ).v m (m - 1) (by omega) ≫
        g (m - 2) (m - 1) (by omega) := fun m => by
    have e : ∀ (i i' : ℤ) (hi : i + 1 = m - 1) (hi' : i' + 1 = m - 1),
        g i (m - 1) hi = g i' (m - 1) hi' := fun i i' hi hi' => by
      obtain rfl : i = i' := by omega
      rfl
    rw [e (m - 2) (m - 1 - 1) (by omega) (by omega), ← Category.assoc (φ.f _), ← Category.assoc (K.d _ _),
      ← Preadditive.sub_comp, ← mappingCone.inl_v_d φ (m - 1) (m - 1 - 1) m (by omega) (by omega),
      Category.assoc, hg]
    simp
  obtain ⟨a', b', h₁, h₂⟩ : ∃ (a' : ∀ m, L.X m ⟶ I) (b' : ∀ m, K.X m ⟶ I),
      (∀ m, a (m - 1) = L.d (m - 1) m ≫ a' m) ∧
      ∀ m, b (m - 1) = φ.f (m - 1) ≫ a' (m - 1) - K.d (m - 1) m ≫ b' m :=
    ⟨fun m => (mappingCone.inr φ).f m ≫ g (m - 1) m (by omega),
      fun m => (mappingCone.inl φ).v m (m - 1) (by omega) ≫ g (m - 2) (m - 1) (by omega),
      ha', hb'⟩
  refine ⟨a', b', fun m => ?_, fun m => ?_⟩
  · have h := h₁ (m + 1)
    rwa [add_sub_cancel_right] at h
  · have h := h₂ (m + 1)
    rwa [add_sub_cancel_right] at h

section Total

variable {K L : HomologicalComplex₂ C (ComplexShape.up ℤ) (ComplexShape.up ℤ)} (φ : K ⟶ L)

/-- The differential of a total complex on one summand, valid in every degree. -/
theorem ιTotalOrZero_d (M : HomologicalComplex₂ C (ComplexShape.up ℤ) (ComplexShape.up ℤ))
    [M.HasTotal (ComplexShape.up ℤ)] (p q i : ℤ) :
    M.ιTotalOrZero (ComplexShape.up ℤ) p q i ≫ (M.total (ComplexShape.up ℤ)).d i (i + 1) =
      (M.d p (p + 1)).f q ≫ M.ιTotalOrZero (ComplexShape.up ℤ) (p + 1) q (i + 1) +
        p.negOnePow •
          ((M.X p).d q (q + 1) ≫ M.ιTotalOrZero (ComplexShape.up ℤ) p (q + 1) (i + 1)) := by
  by_cases h : p + q = i
  · rw [M.ιTotalOrZero_eq _ _ _ _ h, HomologicalComplex₂.total_d, Preadditive.comp_add,
      HomologicalComplex₂.ι_D₁, HomologicalComplex₂.ι_D₂,
      M.d₁_eq' _ (show (ComplexShape.up ℤ).Rel p (p + 1) from rfl),
      M.d₂_eq' _ _ (show (ComplexShape.up ℤ).Rel q (q + 1) from rfl)]
    simp [ComplexShape.ε_up_ℤ]
  · rw [M.ιTotalOrZero_eq_zero _ _ _ _ h,
      M.ιTotalOrZero_eq_zero _ _ _ _ (show p + 1 + q ≠ i + 1 by omega),
      M.ιTotalOrZero_eq_zero _ _ _ _ (show p + (q + 1) ≠ i + 1 by omega)]
    simp

/-- Row by row from degree `0` downwards, a cocycle of the dual of the cone of a morphism of
bicomplexes is a coboundary. -/
theorem exists_dual_total_preimage
    (hK : ∀ p q, 0 < q → IsZero ((K.X p).X q)) (hL : ∀ p q, 0 < q → IsZero ((L.X p).X q))
    (hφ : ∀ q, QuasiIso (((HomologicalComplex₂.flipFunctor C _ _).map φ).f q))
    (I : C) [Injective I] (a : ∀ p q, (L.X p).X q ⟶ I) (b : ∀ p q, (K.X p).X q ⟶ I)
    (ha : ∀ p q, (L.d p (p + 1)).f q ≫ a (p + 1) q +
      p.negOnePow • ((L.X p).d q (q + 1) ≫ a p (q + 1)) = 0)
    (hb : ∀ p q, (φ.f p).f q ≫ a p q = (K.d p (p + 1)).f q ≫ b (p + 1) q +
      p.negOnePow • ((K.X p).d q (q + 1) ≫ b p (q + 1))) :
    ∃ (a' : ∀ p q, (L.X p).X q ⟶ I) (b' : ∀ p q, (K.X p).X q ⟶ I),
      (∀ p q, a p q = (L.d p (p + 1)).f q ≫ a' (p + 1) q +
        p.negOnePow • ((L.X p).d q (q + 1) ≫ a' p (q + 1))) ∧
      ∀ p q, b p q = (φ.f p).f q ≫ a' p q - (K.d p (p + 1)).f q ≫ b' (p + 1) q -
        p.negOnePow • ((K.X p).d q (q + 1) ≫ b' p (q + 1)) := by
  let P := (∀ p q, (L.X p).X q ⟶ I) × (∀ p q, (K.X p).X q ⟶ I)
  let Good : ℤ → P → Prop := fun r S => ∀ p q, r ≤ q →
    a p q = (L.d p (p + 1)).f q ≫ S.1 (p + 1) q +
      p.negOnePow • ((L.X p).d q (q + 1) ≫ S.1 p (q + 1)) ∧
    b p q = (φ.f p).f q ≫ S.1 p q - (K.d p (p + 1)).f q ≫ S.2 (p + 1) q -
      p.negOnePow • ((K.X p).d q (q + 1) ≫ S.2 p (q + 1))
  have hext : ∀ (r : ℤ) (S : P), Good (r + 1) S → ∃ S' : P, Good r S' ∧
      ∀ p q, q ≠ r → S'.1 p q = S.1 p q ∧ S'.2 p q = S.2 p q := by
    intro r S hS
    have hK' : ∀ p, (K.d p (p + 1)).f r ≫ (K.X (p + 1)).d r (r + 1) =
        (K.X p).d r (r + 1) ≫ (K.d p (p + 1)).f (r + 1) := fun p => (K.d p (p + 1)).comm r (r + 1)
    have hL' : ∀ p, (L.d p (p + 1)).f r ≫ (L.X (p + 1)).d r (r + 1) =
        (L.X p).d r (r + 1) ≫ (L.d p (p + 1)).f (r + 1) := fun p => (L.d p (p + 1)).comm r (r + 1)
    have := hφ r
    obtain ⟨u, v, hu, hv⟩ := exists_dual_cone_preimage
      (((HomologicalComplex₂.flipFunctor C _ _).map φ).f r) I
      (fun p => a p r - p.negOnePow • ((L.X p).d r (r + 1) ≫ S.1 p (r + 1)))
      (fun p => b p r + p.negOnePow • ((K.X p).d r (r + 1) ≫ S.2 p (r + 1)))
      (fun p => by
        change (L.d p (p + 1)).f r ≫ _ = 0
        simp only [Int.negOnePow_succ, Units.neg_smul, sub_neg_eq_add]
        have h := ha p r
        rw [(hS p (r + 1) le_rfl).1] at h
        simpa [Linear.comp_units_smul, smul_add, smul_smul] using h)
      (fun p => by
        change (φ.f p).f r ≫ _ = (K.d p (p + 1)).f r ≫ _
        have h := hb p r
        rw [(hS p (r + 1) le_rfl).2] at h
        simp only [Preadditive.comp_sub, Preadditive.comp_add, Preadditive.comp_neg,
          Linear.comp_units_smul, reassoc_of% (hK' p), Int.negOnePow_succ, Units.neg_smul, h,
          smul_sub,
          HomologicalComplex.Hom.comm_assoc, HomologicalComplex.d_comp_d_assoc, zero_comp,
          smul_zero, sub_zero]
        abel)
    refine ⟨(fun p q => if h : q = r then (by subst h; exact u p) else S.1 p q,
      fun p q => if h : q = r then (by subst h; exact v p) else S.2 p q), fun p q hq => ?_,
      fun p q hq => ⟨dif_neg hq, dif_neg hq⟩⟩
    rcases hq.eq_or_lt with rfl | hlt
    · have hu' : a p r - p.negOnePow • ((L.X p).d r (r + 1) ≫ S.1 p (r + 1)) =
          (L.d p (p + 1)).f r ≫ u (p + 1) := hu p
      have hv' : b p r + p.negOnePow • ((K.X p).d r (r + 1) ≫ S.2 p (r + 1)) =
          (φ.f p).f r ≫ u p - (K.d p (p + 1)).f r ≫ v (p + 1) := hv p
      simp only [↓reduceDIte, dif_neg (show r + 1 ≠ r by omega)]
      exact ⟨sub_eq_iff_eq_add.1 hu', eq_sub_of_add_eq hv'⟩
    · simp only [dif_neg hlt.ne', dif_neg (show q + 1 ≠ r by omega)]
      exact hS p q hlt
  choose ext hgood hagree using hext
  let S : ∀ j : ℕ, {S : P // Good (1 - (j : ℤ)) S} := fun j => Nat.rec
    ⟨0, fun p q hq => ⟨(hL p q (by simp at hq; omega)).eq_of_src _ _, (hK p q (by simp at hq; omega)).eq_of_src _ _⟩⟩
    (fun j S => ⟨ext (1 - ((j + 1 : ℕ) : ℤ)) S.1 (fun p q hq => S.2 p q (by omega)),
      hgood _ _ _⟩) j
  have hstep : ∀ j p q, 1 - ((j + 1 : ℕ) : ℤ) < q →
      (S (j + 1)).1.1 p q = (S j).1.1 p q ∧ (S (j + 1)).1.2 p q = (S j).1.2 p q :=
    fun j p q hq => hagree _ _ _ p q (by omega)
  have hstable : ∀ i j : ℕ, i ≤ j → ∀ p q, 1 - (i : ℤ) ≤ q →
      (S j).1.1 p q = (S i).1.1 p q ∧ (S j).1.2 p q = (S i).1.2 p q := by
    intro i j hij p q hq
    induction j, hij using Nat.le_induction with
    | base => exact ⟨rfl, rfl⟩
    | succ j hij ih =>
      exact ⟨(hstep j p q (by omega)).1.trans ih.1, (hstep j p q (by omega)).2.trans ih.2⟩
  let i : ℤ → ℕ := fun q => (1 - q).toNat
  have hval : ∀ (j : ℕ) p q, 1 - (j : ℤ) ≤ q →
      (S (i q)).1.1 p q = (S j).1.1 p q ∧ (S (i q)).1.2 p q = (S j).1.2 p q := fun j p q hq =>
    ⟨((hstable (i q) j (by simp only [i]; omega) p q (by simp only [i]; omega)).1).symm,
      ((hstable (i q) j (by simp only [i]; omega) p q (by simp only [i]; omega)).2).symm⟩
  refine ⟨fun p q => (S (i q)).1.1 p q, fun p q => (S (i q)).1.2 p q, fun p q => ?_, fun p q => ?_⟩
  · have h := ((S (i q)).2 p q (by simp only [i]; omega)).1
    rwa [← (hval (i q) p (q + 1) (by simp only [i]; omega)).1] at h
  · have h := ((S (i q)).2 p q (by simp only [i]; omega)).2
    rwa [← (hval (i q) p (q + 1) (by simp only [i]; omega)).2] at h

/-- A morphism of bicomplexes induces a quasi-isomorphism of total complexes if, for every
injective object, the cocycles of the dual of its cone are coboundaries, degree by degree. -/
theorem quasiIso_total_map_of_dual [EnoughInjectives C] [K.HasTotal (ComplexShape.up ℤ)]
    [L.HasTotal (ComplexShape.up ℤ)]
    (h : ∀ (I : C) [Injective I] (a : ∀ p q, (L.X p).X q ⟶ I) (b : ∀ p q, (K.X p).X q ⟶ I),
      (∀ p q, (L.d p (p + 1)).f q ≫ a (p + 1) q +
        p.negOnePow • ((L.X p).d q (q + 1) ≫ a p (q + 1)) = 0) →
      (∀ p q, (φ.f p).f q ≫ a p q = (K.d p (p + 1)).f q ≫ b (p + 1) q +
        p.negOnePow • ((K.X p).d q (q + 1) ≫ b p (q + 1))) →
      ∃ (a' : ∀ p q, (L.X p).X q ⟶ I) (b' : ∀ p q, (K.X p).X q ⟶ I),
        (∀ p q, a p q = (L.d p (p + 1)).f q ≫ a' (p + 1) q +
          p.negOnePow • ((L.X p).d q (q + 1) ≫ a' p (q + 1))) ∧
        ∀ p q, b p q = (φ.f p).f q ≫ a' p q - (K.d p (p + 1)).f q ≫ b' (p + 1) q -
          p.negOnePow • ((K.X p).d q (q + 1) ≫ b' p (q + 1))) :
    QuasiIso (HomologicalComplex₂.total.map φ (ComplexShape.up ℤ)) := by
  rw [quasiIso_iff_acyclic_mappingCone]
  set ψ := HomologicalComplex₂.total.map φ (ComplexShape.up ℤ)
  intro n
  rw [(mappingCone ψ).exactAt_iff' (n - 1) n (n + 1) (by simp) (by simp)]
  refine exact_of_forall_factor _ fun I _ (f : (mappingCone ψ).X n ⟶ I) hf => ?_
  change (mappingCone ψ).d (n - 1) n ≫ f = 0 at hf
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [show m + 1 - 1 = m by omega] at hf
  obtain ⟨a', b', ha', hb'⟩ := h I
    (fun p q => L.ιTotalOrZero _ p q (m + 1) ≫ (mappingCone.inr ψ).f (m + 1) ≫ f)
    (fun p q => K.ιTotalOrZero _ p q (m + 1 + 1) ≫
      (mappingCone.inl ψ).v (m + 1 + 1) (m + 1) (by omega) ≫ f)
    (fun p q => by
      have h := congrArg (L.ιTotalOrZero (ComplexShape.up ℤ) p q m ≫ (mappingCone.inr ψ).f m ≫ ·) hf
      simp only [comp_zero] at h
      rw [mappingCone.inr_f_d_assoc, reassoc_of% (ιTotalOrZero_d L p q m)] at h
      simpa using h)
    (fun p q => by
      have h := congrArg (K.ιTotalOrZero (ComplexShape.up ℤ) p q (m + 1) ≫
        (mappingCone.inl ψ).v (m + 1) m (by omega) ≫ ·) hf
      simp only [comp_zero] at h
      rw [mappingCone.inl_v_d_assoc ψ (m + 1) m (m + 1 + 1) (by omega) (by omega),
        Preadditive.sub_comp, Preadditive.comp_sub, sub_eq_zero, Category.assoc, Category.assoc,
        reassoc_of% (ιTotalOrZero_d K p q (m + 1))] at h
      simpa [ψ] using h)
  refine ⟨(mappingCone.fst ψ).1.v (m + 1 + 1) (m + 1 + 1 + 1) rfl ≫
      K.totalDesc (fun p q _ => b' p q) +
    (mappingCone.snd ψ).v (m + 1 + 1) (m + 1 + 1) (add_zero _) ≫
      L.totalDesc (fun p q _ => a' p q), ?_⟩
  change (mappingCone ψ).d (m + 1) (m + 1 + 1) ≫ _ = f
  rw [mappingCone.ext_from_iff ψ (m + 1 + 1) (m + 1) rfl]
  constructor
  · rw [mappingCone.inl_v_d_assoc ψ (m + 1 + 1) (m + 1) (m + 1 + 1 + 1) (by omega) (by omega)]
    refine HomologicalComplex₂.total.hom_ext _ fun p q (hi : p + q = m + 1 + 1) => ?_
    have e : K.ιTotalOrZero (ComplexShape.up ℤ) p q (m + 1 + 1) =
        K.ιTotal (ComplexShape.up ℤ) p q _ hi := K.ιTotalOrZero_eq _ _ _ _ hi
    have h := hb' p q
    simp only [e] at h
    rw [h]
    simp only [Preadditive.sub_comp, Preadditive.comp_sub, Category.assoc, ψ]
    rw [← e, reassoc_of% (ιTotalOrZero_d K p q (m + 1 + 1)),
      K.ιTotalOrZero_eq _ (p + 1) q (m + 1 + 1 + 1) (show p + 1 + q = m + 1 + 1 + 1 by omega),
      K.ιTotalOrZero_eq _ p (q + 1) (m + 1 + 1 + 1) (show p + (q + 1) = m + 1 + 1 + 1 by omega)]
    simp
    rw [L.ιTotalOrZero_eq _ p q (m + 1 + 1) hi, HomologicalComplex₂.ι_totalDesc]
    abel
  · rw [mappingCone.inr_f_d_assoc]
    refine HomologicalComplex₂.total.hom_ext _ fun p q (hi : p + q = m + 1) => ?_
    have e : L.ιTotalOrZero (ComplexShape.up ℤ) p q (m + 1) =
        L.ιTotal (ComplexShape.up ℤ) p q _ hi := L.ιTotalOrZero_eq _ _ _ _ hi
    have h := ha' p q
    simp only [e] at h
    rw [h, ← e, reassoc_of% (ιTotalOrZero_d L p q (m + 1)),
      L.ιTotalOrZero_eq _ (p + 1) q (m + 1 + 1) (show p + 1 + q = m + 1 + 1 by omega),
      L.ιTotalOrZero_eq _ p (q + 1) (m + 1 + 1) (show p + (q + 1) = m + 1 + 1 by omega)]
    simp

/-- A morphism of bicomplexes concentrated in second degrees `≤ 0` that is a quasi-isomorphism on
each row induces a quasi-isomorphism of total complexes. -/
theorem quasiIso_total_map [EnoughInjectives C] [K.HasTotal (ComplexShape.up ℤ)]
    [L.HasTotal (ComplexShape.up ℤ)]
    (hK : ∀ p q, 0 < q → IsZero ((K.X p).X q)) (hL : ∀ p q, 0 < q → IsZero ((L.X p).X q))
    (hφ : ∀ q, QuasiIso (((HomologicalComplex₂.flipFunctor C _ _).map φ).f q)) :
    QuasiIso (HomologicalComplex₂.total.map φ (ComplexShape.up ℤ)) :=
  quasiIso_total_map_of_dual φ fun I _ => exists_dual_total_preimage φ hK hL hφ I

end Total

end ClassicalLanglands.DerivedTensor
