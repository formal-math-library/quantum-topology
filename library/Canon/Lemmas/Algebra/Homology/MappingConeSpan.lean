/-
The cone of a map as the pushout along the cone of an identity.
-/
import Canon.Lemmas.Algebra.Homology.MappingConeShortExact
import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.CategoryTheory.Abelian.Exact

/-!
# The cone of a map as a pushout

For `φ : K ⟶ L` the sequence `K ⟶ L ⊞ cone (𝟙 K) ⟶ cone φ` is short exact, split in every
degree.  So a map of cones given by quasi-isomorphisms is one, and the value of an exact functor at
a cone is described by its values at the two complexes and at an acyclic one.

## Main results

* `CochainComplex.mappingCone.shortExact_spanShortComplex`
* `CochainComplex.mappingCone.quasiIso_map`
-/

open CategoryTheory Category Limits

noncomputable section

universe v u

variable {A : Type u} [Category.{v} A] [Abelian A]

namespace CochainComplex.mappingCone

open HomComplex

variable {K L : CochainComplex A ℤ} (φ : K ⟶ L)

/-- The map from the cone of the identity of the source of `φ` to the cone of `φ`. -/
abbrev fromConeId : mappingCone (𝟙 K) ⟶ mappingCone φ :=
  map (𝟙 K) φ (𝟙 K) φ rfl

theorem inr_fromConeId : inr (𝟙 K) ≫ fromConeId φ = φ ≫ inr φ := by
  simp [fromConeId, map]

/-- The sequence `K ⟶ L ⊞ cone (𝟙 K) ⟶ cone φ`. -/
abbrev spanShortComplex : ShortComplex (CochainComplex A ℤ) :=
  ShortComplex.mk (biprod.lift φ (-inr (𝟙 K))) (biprod.desc (inr φ) (fromConeId φ))
    (by rw [biprod.lift_desc, Preadditive.neg_comp, inr_fromConeId, add_neg_cancel])

/-- **The cone is the pushout along the cone of the identity.** -/
theorem shortExact_spanShortComplex : (spanShortComplex φ).ShortExact := by
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n => ?_
  let B := L ⊞ mappingCone (𝟙 K)
  let i₁ := (biprod.inl : L ⟶ B).f n
  let i₂ := (biprod.inr : mappingCone (𝟙 K) ⟶ B).f n
  let p₁ := (biprod.fst : B ⟶ L).f n
  let p₂ := (biprod.snd : B ⟶ mappingCone (𝟙 K)).f n
  let f := (biprod.lift φ (-inr (𝟙 K)) : K ⟶ B).f n
  let g := (biprod.desc (inr φ) (fromConeId φ) : B ⟶ mappingCone φ).f n
  let t := (fst φ : Cochain (mappingCone φ) K 1).v n (n + 1) rfl ≫
    (inl (𝟙 K)).v (n + 1) n (by lia)
  let s := (snd φ).v n n (add_zero n) ≫ i₁ + t ≫ i₂
  have hf : f ≫ p₂ = -(inr (𝟙 K)).f n := by
    rw [← HomologicalComplex.comp_f, biprod.lift_snd, HomologicalComplex.neg_f_apply]
  have hf' : f = φ.f n ≫ i₁ - (inr (𝟙 K)).f n ≫ i₂ := by
    have h : (biprod.lift φ (-inr (𝟙 K)) : K ⟶ B) =
        φ ≫ biprod.inl - inr (𝟙 K) ≫ biprod.inr := by
      rw [biprod.lift_eq, Preadditive.neg_comp, ← sub_eq_add_neg]
    exact (congrArg (fun h => HomologicalComplex.Hom.f h n) h).trans (by simp [i₁, i₂])
  have hg : g = p₁ ≫ (inr φ).f n + p₂ ≫ (fromConeId φ).f n :=
    (congrArg (fun h => HomologicalComplex.Hom.f h n) biprod.desc_eq).trans (by simp [p₁, p₂])
  have hid : p₁ ≫ i₁ + p₂ ≫ i₂ = 𝟙 (B.X n) :=
    congrArg (fun h => HomologicalComplex.Hom.f h n)
      (biprod.total (X := L) (Y := mappingCone (𝟙 K)))
  have hi₁ : i₁ ≫ g = (inr φ).f n := by rw [← HomologicalComplex.comp_f, biprod.inl_desc]
  have hi₂ : i₂ ≫ g = (fromConeId φ).f n := by rw [← HomologicalComplex.comp_f, biprod.inr_desc]
  have hc : (fromConeId φ).f n ≫ s = (fst (𝟙 K) : Cochain _ K 1).v n (n + 1) rfl ≫
      (inl (𝟙 K)).v (n + 1) n (by lia) ≫ i₂ + (snd (𝟙 K)).v n n (add_zero n) ≫ φ.f n ≫ i₁ :=
    ext_from (𝟙 K) (n + 1) n rfl (by simp [s, t, fromConeId, map])
      (by simp [s, t, fromConeId, map])
  refine ShortComplex.Splitting.shortExact
    { r := -(p₂ ≫ (snd (𝟙 K)).v n n (add_zero n))
      s := s
      f_r := ?_
      s_g := ?_
      id := ?_ }
  · change f ≫ _ = 𝟙 (K.X n)
    rw [Preadditive.comp_neg, ← assoc, hf, Preadditive.neg_comp, neg_neg, inr_f_snd_v]
  · change s ≫ g = 𝟙 ((mappingCone φ).X n)
    simp only [s, Preadditive.add_comp, assoc, hi₁, hi₂]
    exact ext_from φ (n + 1) n rfl (by simp [t, fromConeId, map]) (by simp [t, fromConeId, map])
  · change (-(p₂ ≫ _)) ≫ f + g ≫ s = 𝟙 (B.X n)
    have hs₁ : (inr φ).f n ≫ s = i₁ := by simp [s, t]
    have hs₂ : -((snd (𝟙 K)).v n n (add_zero n) ≫ f) + (fromConeId φ).f n ≫ s = i₂ := by
      rw [hc, hf']
      exact ext_from (𝟙 K) (n + 1) n rfl (by simp [Preadditive.comp_sub])
        (by simp [Preadditive.comp_sub])
    rw [← hid, hg, Preadditive.add_comp, assoc, assoc, hs₁, ← hs₂]
    simp
    abel

variable {φ}

/-- The projection from `L ⊞ cone (𝟙 K)` to `L` is a homotopy equivalence. -/
def fstHomotopyEquiv (K L : CochainComplex A ℤ) :
    HomotopyEquiv (L ⊞ mappingCone (𝟙 K)) L where
  hom := biprod.fst
  inv := biprod.inl
  homotopyHomInvId :=
    ((Homotopy.ofEq (by simp)).trans ((((homotopyToZeroOfId K).compLeft biprod.snd).compRight
      biprod.inr).symm.add (Homotopy.refl (biprod.fst ≫ biprod.inl)))).trans
        (Homotopy.ofEq ((add_comm _ _).trans (by simp [biprod.total])))
  homotopyInvHomId := Homotopy.ofEq biprod.inl_fst

/-- A map of cones given by quasi-isomorphisms is a quasi-isomorphism. -/
theorem quasiIso_map {K' L' : CochainComplex A ℤ} {φ' : K' ⟶ L'} (a : K ⟶ K') (b : L ⟶ L')
    (comm : φ ≫ b = a ≫ φ') [QuasiIso a] [QuasiIso b] : QuasiIso (map φ φ' a b comm) := by
  let τ : spanShortComplex φ ⟶ spanShortComplex φ' :=
    { τ₁ := a
      τ₂ := biprod.map b (map (𝟙 K) (𝟙 K') a a (by simp))
      τ₃ := map φ φ' a b comm
      comm₁₂ := by
        apply biprod.hom_ext <;> simp [comm, map]
      comm₂₃ := by
        apply biprod.hom_ext'
        · simp [map]
        · simp only [biprod.inr_desc_assoc, biprod.inr_map_assoc, biprod.inr_desc]
          ext n
          refine ext_from (𝟙 K) (n + 1) n rfl ?_ ?_
          · simp [map]
          · simp [map, ← HomologicalComplex.comp_f, reassoc_of% comm] }
  have h₁ : QuasiIso (biprod.fst : L' ⊞ mappingCone (𝟙 K') ⟶ L') :=
    inferInstanceAs (QuasiIso (fstHomotopyEquiv K' L').hom)
  have h₂ : QuasiIso (biprod.fst : L ⊞ mappingCone (𝟙 K) ⟶ L) :=
    inferInstanceAs (QuasiIso (fstHomotopyEquiv K L).hom)
  have h₃ : QuasiIso (τ.τ₂ ≫ (biprod.fst : L' ⊞ mappingCone (𝟙 K') ⟶ L')) := by
    simp only [τ, biprod.map_fst]
    infer_instance
  exact HomologicalComplex.HomologySequence.quasiIso_τ₃ τ (shortExact_spanShortComplex φ)
    (shortExact_spanShortComplex φ') ‹_› (quasiIso_of_comp_right τ.τ₂ biprod.fst)

end CochainComplex.mappingCone

end
