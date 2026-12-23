import Canon.Lemmas.DerivedGeometry.SupportConditions.DiagonalThick
import Canon.Lemmas.DerivedGeometry.SupportConditions.TwistedTensor
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Abelian.Projective.Dimension
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Finite resolutions along the arrows of a groupoid

Let `C → C₁` be flat and `X` a finite `C₁`-module, flat over `C`, of finite projective dimension.
Then a finite complex of finite free `C₁`-modules has an idempotent chain map whose image resolves
`X` and still does so after twisting a graded `C[x₁, …, xₙ]`-module along the arrows.  The basis
is ordered so that the differential is strictly triangular.

## Main results

* `DerivedGeometry.SupportConditions.TwistedTensor.exists_retract_resolution`.
-/

universe u

open CategoryTheory TensorProduct

namespace DerivedGeometry.SupportConditions.TwistedTensor

variable {C C₁ : Type u} [CommRing C] [CommRing C₁] [Algebra C C₁] {n : ℕ}
  {σ : C →+* C₁} {g : Fin n → Fin n → C₁}
  {N : Type u} [AddCommGroup N] [Module C N] [Module (MvPolynomial (Fin n) C) N]
  [IsScalarTower C (MvPolynomial (Fin n) C) N]

section Functor

variable {T T' T'' : Type u} [AddCommGroup T] [Module C₁ T] [Module C T] [IsScalarTower C C₁ T]
  [AddCommGroup T'] [Module C₁ T'] [Module C T'] [IsScalarTower C C₁ T']
  [AddCommGroup T''] [Module C₁ T''] [Module C T''] [IsScalarTower C C₁ T'']

theorem map_comp_apply (φ : T →ₗ[C₁] T') (ψ : T' →ₗ[C₁] T'') (z : TwistedTensor σ g T N) :
    map ψ (map φ z) = map (ψ ∘ₗ φ) z := by
  apply (toTensor σ g T'' N).injective
  simp only [toTensor_map]
  exact (LinearMap.congr_fun (LinearMap.rTensor_comp N (ψ.restrictScalars C)
    (φ.restrictScalars C)) (toTensor σ g T N z)).symm

theorem map_add_apply (φ ψ : T →ₗ[C₁] T') (z : TwistedTensor σ g T N) :
    map (φ + ψ) z = map φ z + map ψ z := by
  apply (toTensor σ g T' N).injective
  rw [map_add]
  simp only [toTensor_map]
  exact LinearMap.congr_fun
    (LinearMap.rTensor_add N (φ.restrictScalars C) (ψ.restrictScalars C)) (toTensor σ g T N z)

theorem map_zero_apply (z : TwistedTensor σ g T N) : map (0 : T →ₗ[C₁] T') z = 0 := by
  apply (toTensor σ g T' N).injective
  rw [map_zero, toTensor_map]
  exact LinearMap.congr_fun (LinearMap.rTensor_zero (R := C) N) (toTensor σ g T N z)

theorem map_id_apply (z : TwistedTensor σ g T N) :
    map (LinearMap.id : T →ₗ[C₁] T) z = z := by
  apply (toTensor σ g T N).injective
  rw [toTensor_map]
  exact LinearMap.congr_fun (LinearMap.rTensor_id N T) (toTensor σ g T N z)

end Functor

/-- A finite power of a flat algebra is flat. -/
theorem flat_pi (r : ℕ) [Module.Flat C C₁] : Module.Flat C (Fin r → C₁) := by
  classical
  have : Module.Flat C (Fin r →₀ C₁) :=
    Module.Flat.of_linearEquiv ((finsuppLequivDFinsupp (M := C₁) C).trans (LinearEquiv.refl C _))
  exact Module.Flat.of_linearEquiv (Finsupp.linearEquivFunOnFinite C C₁ (Fin r)).symm

section Block

variable (R₀ : Type u) [CommRing R₀] {p q : ℕ}

/-- The first block. -/
noncomputable abbrev blockInl : (Fin p → R₀) →ₗ[R₀] (Fin (p + q) → R₀) :=
  LinearMap.pi fun i => Fin.addCases (motive := fun _ => (Fin p → R₀) →ₗ[R₀] R₀)
    (fun a => LinearMap.proj a) (fun _ => 0) i

/-- The second block. -/
noncomputable abbrev blockInr : (Fin q → R₀) →ₗ[R₀] (Fin (p + q) → R₀) :=
  LinearMap.pi fun i => Fin.addCases (motive := fun _ => (Fin q → R₀) →ₗ[R₀] R₀)
    (fun _ => 0) (fun b => LinearMap.proj b) i

/-- The projection to the first block. -/
noncomputable abbrev blockFst : (Fin (p + q) → R₀) →ₗ[R₀] (Fin p → R₀) :=
  LinearMap.funLeft R₀ R₀ (Fin.castAdd q)

/-- The projection to the second block. -/
noncomputable abbrev blockSnd : (Fin (p + q) → R₀) →ₗ[R₀] (Fin q → R₀) :=
  LinearMap.funLeft R₀ R₀ (Fin.natAdd p)

theorem blockFst_inl (u : Fin p → R₀) : blockFst (q := q) R₀ (blockInl R₀ u) = u := by
  funext i
  simp [LinearMap.funLeft_apply]

theorem blockSnd_inl (u : Fin p → R₀) : blockSnd (q := q) R₀ (blockInl R₀ u) = 0 := by
  funext i
  simp [LinearMap.funLeft_apply]

theorem blockFst_inr (v : Fin q → R₀) : blockFst (p := p) R₀ (blockInr R₀ v) = 0 := by
  funext i
  simp [LinearMap.funLeft_apply]

theorem blockSnd_inr (v : Fin q → R₀) : blockSnd (p := p) R₀ (blockInr R₀ v) = v := by
  funext i
  simp [LinearMap.funLeft_apply]

theorem blockInl_fst_add_inr_snd (w : Fin (p + q) → R₀) :
    blockInl R₀ (blockFst R₀ w) + blockInr R₀ (blockSnd R₀ w) = w := by
  funext i
  refine Fin.addCases (fun a => ?_) (fun b => ?_) i <;> simp [LinearMap.funLeft_apply]

end Block

/-- **Resolutions along the arrows.**  A finite module, flat over `C` and of finite projective
dimension, is resolved by the image of an idempotent of a triangular finite free complex, also
after twisting `N`. -/
theorem exists_retract_resolution [IsNoetherianRing C₁] [Module.Flat C C₁] (D : ℕ)
    (X : Type u) [AddCommGroup X] [Module C₁ X] [Module.Finite C₁ X] [Module C X]
    [IsScalarTower C C₁ X] [Module.Flat C X]
    (hX : HasProjectiveDimensionLT (ModuleCat.of C₁ X) (D + 1)) :
    ∃ (r : ℕ) (deg : Fin r → ℕ) (a e : (Fin r → C₁) →ₗ[C₁] (Fin r → C₁))
      (ψ : (Fin r → C₁) →ₗ[C₁] X),
      (∀ i j, a (Pi.single j 1) i ≠ 0 → i < j ∧ deg i + 1 = deg j) ∧
      (∀ i j, e (Pi.single j 1) i ≠ 0 → deg i = deg j) ∧
      (∀ j, ψ (Pi.single j 1) ≠ 0 → deg j = 0) ∧
      (∀ x, a (a x) = 0) ∧ (∀ x, a (e x) = e (a x)) ∧ (∀ x, e (e x) = e x) ∧
      (∀ x, ψ (e x) = ψ x) ∧ (∀ x, ψ (a x) = 0) ∧
      (∀ z : TwistedTensor σ g X N, ∃ x, map e x = x ∧ map ψ x = z) ∧
      ∀ x : TwistedTensor σ g (Fin r → C₁) N, map e x = x → map a x = 0 → map ψ x = 0 →
        ∃ y, map e y = y ∧ map ψ y = 0 ∧ map a y = x := by
  classical
  induction D generalizing X with
  | zero =>
    have := (IsProjective.iff_projective (R := C₁) X).2
      (projective_iff_hasProjectiveDimensionLT_one.2 hX)
    obtain ⟨r, p, hp⟩ := Module.Finite.exists_fin' C₁ X
    obtain ⟨i, hi⟩ := Module.projective_lifting_property p LinearMap.id hp
    have hpi : ∀ x, p (i x) = x := fun x => LinearMap.congr_fun hi x
    refine ⟨r, fun _ => 0, 0, i ∘ₗ p, p, fun i j h => absurd rfl h, fun _ _ _ => rfl,
      fun _ _ => rfl, fun _ => rfl, fun x => (map_zero (i ∘ₗ p)).symm,
      fun x => congrArg i (hpi _), fun x => hpi _, fun x => map_zero p, fun z => ?_,
      fun x he _ hψ => ⟨0, map_zero _, map_zero _, ?_⟩⟩
    · refine ⟨map i z, ?_, ?_⟩
      · rw [map_comp_apply, LinearMap.comp_assoc, hi, LinearMap.comp_id]
      · rw [map_comp_apply, hi, map_id_apply]
    · rw [map_zero, ← he, ← map_comp_apply, hψ, map_zero]
  | succ D ih =>
    obtain ⟨p, f, hf⟩ := Module.Finite.exists_fin' C₁ X
    have hS : f.shortComplexKer.ShortExact := f.shortExact_shortComplexKer hf
    have hK : HasProjectiveDimensionLT (ModuleCat.of C₁ (LinearMap.ker f)) (D + 1) :=
      hS.hasProjectiveDimensionLT_X₁ (D + 1) (by
        have : Projective (ModuleCat.of C₁ (Fin p → C₁)) :=
          (IsProjective.iff_projective (R := C₁) (Fin p → C₁)).1 inferInstance
        exact hasProjectiveDimensionLT_of_ge _ 1 _ (by omega)) hX
    have := flat_pi (C := C) (C₁ := C₁) p
    let ι := (LinearMap.ker f).subtype
    have hH : Function.Exact ι f := LinearMap.exact_subtype_ker_map f
    have : Module.Flat C (LinearMap.ker f) :=
      flat_of_exact_of_flat (ι.restrictScalars C) (f.restrictScalars C) Subtype.val_injective hf hH
    obtain ⟨hιinj, hιex, hfsurj⟩ :=
      map_shortExact (σ := σ) (g := g) (N := N) ι f Subtype.val_injective hf hH
    obtain ⟨q, deg, a, e, ψ, hadeg, hedeg, hψdeg, haa, hae, hee, hψe, hψa, hsurj, hex⟩ :=
      ih (LinearMap.ker f) hK
    let A := (blockInl C₁ ∘ₗ ι ∘ₗ ψ + blockInr C₁ ∘ₗ a) ∘ₗ blockSnd (p := p) (q := q) C₁
    let E := blockInl C₁ ∘ₗ blockFst (p := p) (q := q) C₁ +
      blockInr C₁ ∘ₗ e ∘ₗ blockSnd (p := p) (q := q) C₁
    let Ψ := f ∘ₗ blockFst (p := p) (q := q) C₁
    have hfA : ∀ x, blockFst C₁ (A x) = ι (ψ (blockSnd C₁ x)) := fun x => by
      simp only [A, LinearMap.comp_apply, LinearMap.add_apply, map_add, blockFst_inl, blockFst_inr,
        add_zero]
    have hsA : ∀ x, blockSnd C₁ (A x) = a (blockSnd C₁ x) := fun x => by
      simp only [A, LinearMap.comp_apply, LinearMap.add_apply, map_add, blockSnd_inl, blockSnd_inr,
        zero_add]
    have hfE : ∀ x, blockFst C₁ (E x) = blockFst C₁ x := fun x => by
      simp only [E, LinearMap.comp_apply, LinearMap.add_apply, map_add, blockFst_inl, blockFst_inr,
        add_zero]
    have hsE : ∀ x, blockSnd C₁ (E x) = e (blockSnd C₁ x) := fun x => by
      simp only [E, LinearMap.comp_apply, LinearMap.add_apply, map_add, blockSnd_inl, blockSnd_inr,
        zero_add]
    have hext : ∀ x y : Fin (p + q) → C₁, blockFst C₁ x = blockFst C₁ y →
        blockSnd C₁ x = blockSnd C₁ y → x = y := fun x y h₁ h₂ => by
      rw [← blockInl_fst_add_inr_snd C₁ x, h₁, h₂, blockInl_fst_add_inr_snd]
    have hl : ∀ j : Fin p, blockSnd (q := q) C₁ (Pi.single (Fin.castAdd q j) 1) = 0 := fun j =>
      funext fun i => by
        rw [LinearMap.funLeft_apply, Pi.single_apply, if_neg, Pi.zero_apply]
        exact fun h => absurd (congrArg Fin.val h) (by simp; omega)
    have hr : ∀ j : Fin q, blockSnd (p := p) C₁ (Pi.single (Fin.natAdd p j) 1) = Pi.single j 1 :=
      fun j => funext fun i => by
        simp [LinearMap.funLeft_apply, Pi.single_apply, Fin.ext_iff]
    refine ⟨p + q, Fin.addCases (fun _ => 0) (fun j => deg j + 1), A, E, Ψ, fun i j => ?_,
      fun i j => ?_, fun j => ?_, fun x => hext _ _ ?_ ?_, fun x => hext _ _ ?_ ?_,
      fun x => hext _ _ ?_ ?_, fun x => ?_, fun x => ?_, fun z => ?_, fun x he hA hΨ => ?_⟩
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · intro h
        refine absurd ?_ h
        simp only [A, LinearMap.comp_apply, hl, map_zero, Pi.zero_apply]
      · refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> intro h
        · refine ⟨by simp [Fin.lt_def]; omega, ?_⟩
          have h' : ψ (Pi.single j 1) ≠ 0 := fun e0 => h (by simp [A, hr, e0])
          simp [hψdeg j h']
        · have h' : a (Pi.single j 1) i ≠ 0 := fun e0 => h (by simp [A, hr, e0])
          obtain ⟨hlt, hd⟩ := hadeg i j h'
          exact ⟨Fin.lt_def.2 (by simpa using Fin.lt_def.1 hlt), by simpa using hd⟩
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
        refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> intro h
      · simp
      · exact absurd (by simp [E, hl]) h
      · refine absurd ?_ h
        simp [E, hr, LinearMap.funLeft_apply, Pi.single_apply, Fin.ext_iff]
        omega
      · have h' : e (Pi.single j 1) i ≠ 0 := fun e0 => h (by
          simp [E, hr, e0])
        simp [hedeg i j h']
    · refine Fin.addCases (fun j => by simp) (fun j h => absurd ?_ h) j
      simp only [Ψ, LinearMap.comp_apply]
      rw [show blockFst (q := q) C₁ (Pi.single (Fin.natAdd p j) 1) = 0 from funext fun i => by
        simp [LinearMap.funLeft_apply, Pi.single_apply, Fin.ext_iff]; omega, map_zero]
    · rw [hfA, hsA, hψa, map_zero, map_zero]
    · rw [hsA, hsA, haa, map_zero]
    · rw [hfA, hfE, hsE, hfA, hψe]
    · rw [hsA, hsE, hsE, hsA, hae]
    · rw [hfE]
    · rw [hsE, hsE, hee]
    · simp only [Ψ, LinearMap.comp_apply, hfE]
    · simp only [Ψ, LinearMap.comp_apply, hfA]
      exact (hH (ι _)).2 ⟨_, rfl⟩
    · obtain ⟨u, rfl⟩ := hfsurj z
      refine ⟨map (blockInl (q := q) C₁) u, ?_, ?_⟩
      · rw [map_comp_apply, show E ∘ₗ blockInl C₁ = blockInl C₁ from LinearMap.ext fun w =>
          hext _ _ (by rw [LinearMap.comp_apply, hfE]) (by
            rw [LinearMap.comp_apply, hsE, blockSnd_inl, map_zero])]
      · rw [map_comp_apply, show Ψ ∘ₗ blockInl C₁ = f from LinearMap.ext fun w => by
          simp only [Ψ, LinearMap.comp_apply, blockFst_inl]]
    · let u := map (blockFst (p := p) (q := q) C₁) x
      let v := map (blockSnd (p := p) (q := q) C₁) x
      have hev : map e v = v := by
        conv_rhs => rw [show v = map (blockSnd C₁) x from rfl, ← he]
        rw [map_comp_apply, map_comp_apply]
        exact congrArg (fun φ => map φ x) (LinearMap.ext fun w => (hsE w).symm)
      have hιψ : map ι (map ψ v) = 0 := by
        rw [map_comp_apply, map_comp_apply, show (ι ∘ₗ ψ) ∘ₗ blockSnd (p := p) (q := q) C₁ =
          blockFst C₁ ∘ₗ A from LinearMap.ext fun w => (hfA w).symm, ← map_comp_apply, hA,
          map_zero]
      have hψv : map ψ v = 0 := hιinj (hιψ.trans (map_zero _).symm)
      have hav : map a v = 0 := by
        rw [map_comp_apply, show a ∘ₗ blockSnd (p := p) (q := q) C₁ = blockSnd C₁ ∘ₗ A from
          LinearMap.ext fun w => (hsA w).symm, ← map_comp_apply, hA, map_zero]
      obtain ⟨w₁, hw₁⟩ := (hιex u).1 (by rw [map_comp_apply]; exact hΨ)
      obtain ⟨v₀, hev₀, hψv₀⟩ := hsurj w₁
      obtain ⟨w, hew, hψw, haw⟩ := hex (v - map a v₀)
        (by rw [map_sub, hev, map_comp_apply, show e ∘ₗ a = a ∘ₗ e from
          LinearMap.ext fun w => (hae w).symm, ← map_comp_apply, hev₀])
        (by rw [map_sub, hav, map_comp_apply, show a ∘ₗ a = 0 from LinearMap.ext haa,
          map_zero_apply, sub_zero])
        (by rw [map_sub, hψv, map_comp_apply, show ψ ∘ₗ a = 0 from LinearMap.ext hψa,
          map_zero_apply, sub_zero])
      refine ⟨map (blockInr (p := p) C₁) (v₀ + w), ?_, ?_, ?_⟩
      · rw [map_comp_apply, show E ∘ₗ blockInr C₁ = blockInr C₁ ∘ₗ e from LinearMap.ext fun w =>
          hext _ _ (by simp only [LinearMap.comp_apply, hfE, blockFst_inr])
            (by simp only [LinearMap.comp_apply, hsE, blockSnd_inr]),
          ← map_comp_apply, map_add, hev₀, hew]
      · rw [map_comp_apply, show Ψ ∘ₗ blockInr C₁ = 0 from LinearMap.ext fun w => by
          simp only [Ψ, LinearMap.comp_apply, blockFst_inr, map_zero, LinearMap.zero_apply],
          map_zero_apply]
      · rw [map_comp_apply, show A ∘ₗ blockInr C₁ = blockInl C₁ ∘ₗ ι ∘ₗ ψ + blockInr C₁ ∘ₗ a from
          LinearMap.ext fun w => by simp only [A, LinearMap.comp_apply, blockSnd_inr],
          map_add_apply]
        simp only [← map_comp_apply, map_add]
        rw [hψv₀, hψw, map_zero, map_zero, add_zero, hw₁, haw, map_sub, add_sub_cancel]
        rw [map_comp_apply, map_comp_apply, ← map_add_apply]
        exact (congrArg (fun φ => map φ x) (LinearMap.ext (blockInl_fst_add_inr_snd C₁))).trans
          (map_id_apply x)

end DerivedGeometry.SupportConditions.TwistedTensor
