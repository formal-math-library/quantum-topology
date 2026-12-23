/-
The shifts of parity and degree of the category `K_w`.
-/
import Canon.FurtherTheorems.TangleMovieMap.Category
import Mathlib.CategoryTheory.Shift.Basic

/-!
# The shifts of the category `K_w`

The shifts `⟨p⟩{q}` of parity and degree are an action of the group `ℤ/2 × ℤ` on the category `K_w`.
So a morphism `A ⟶ B⟨p⟩{q}` and a morphism `B ⟶ C⟨p'⟩{q'}` have a composite
`A ⟶ C⟨p + p'⟩{q + q'}`, which is `CategoryTheory.ShiftedHom.comp`.

## Main definitions

* `FurtherTheorems.TangleMovie.Kw.shift`: the shift `⟨p⟩{q}`.
-/

open CategoryTheory MatrixFactorization KhovanovRozansky

namespace FurtherTheorems.TangleMovie

namespace Kw

section Graded

variable {ι A B G H : Type} [AddCommGroup A] [Module (MvPolynomial ι ℚ) A] [AddCommGroup B]
  [Module (MvPolynomial ι ℚ) B] {b : Module.Basis G (MvPolynomial ι ℚ) A} {pb : G → ZMod 2}
  {db : G → ℤ} {c : Module.Basis H (MvPolynomial ι ℚ) B} {pc : H → ZMod 2} {dc : H → ℤ}
  {f : A →ₗ[MvPolynomial ι ℚ] B} {e : ZMod 2} {k : ℤ}

/-- A graded map stays graded when the parities and the degrees on both sides are raised alike. -/
theorem isGradedMap_add (hf : IsGradedMap b pb db c pc dc f e k) (s : ZMod 2 × ℤ) :
    IsGradedMap b (fun g => pb g + s.1) (fun g => db g + s.2) c (fun h => pc h + s.1)
      (fun h => dc h + s.2) f e k := fun g h =>
  ⟨fun hne => (hf g h).1 fun he => hne (by beta_reduce; rw [he, add_right_comm]), by
    beta_reduce
    rw [show db g + s.2 + k - (dc h + s.2) = db g + k - dc h by ring]
    exact (hf g h).2⟩

/-- A graded map times a sign is graded. -/
theorem isGradedMap_smul (hf : IsGradedMap b pb db c pc dc f e k) (p : ZMod 2) :
    IsGradedMap b pb db c pc dc (paritySign p • f) e k := by
  rcases (by decide : ∀ p, paritySign p = 1 ∨ paritySign p = -1) p with h | h
  · rwa [h, one_smul]
  · rw [h, neg_smul, one_smul]
    exact hf.neg

end Graded

section Terms

variable {ι : Type} {n : ℕ} {w : MvPolynomial ι ℚ}

/-- The factorization `M⟨p⟩{q}`, for `s = (p, q)`: all parities are raised by `p` and all degrees by
`q`, and the differential gets the sign `(-1)ᵖ`. -/
noncomputable def shiftFactorization (s : ZMod 2 × ℤ) (M : GradedFactorization ι n w) :
    GradedFactorization ι n w where
  carrier := M.carrier
  Gen := M.Gen
  basis := M.basis
  parity g := M.parity g + s.1
  deg g := M.deg g + s.2
  d := paritySign s.1 • M.d
  d_graded := isGradedMap_add (isGradedMap_smul M.d_graded s.1) s
  d_sq m := by
    rw [LinearMap.smul_apply, LinearMap.smul_apply, map_zsmul, smul_smul, paritySign_mul_self,
      one_smul, M.d_sq]

/-- The shift `⟨p⟩{q}` as a functor: a homomorphism goes to the same map of the modules. -/
noncomputable def factorizationShift (ι : Type) (n : ℕ) (w : MvPolynomial ι ℚ) (s : ZMod 2 × ℤ) :
    GradedFactorization ι n w ⥤ GradedFactorization ι n w where
  obj := shiftFactorization s
  map {M N} f := ⟨f.1, isGradedMap_add f.2.1 s, by
    show f.1 ∘ₗ (paritySign s.1 • M.d) = (paritySign s.1 • N.d) ∘ₗ f.1
    rw [LinearMap.comp_smul, LinearMap.smul_comp, f.2.2]⟩

/-- The shift `⟨p⟩{q}` on the homotopy category of graded factorizations. -/
noncomputable def termShift (ι : Type) (n : ℕ) (w : MvPolynomial ι ℚ) (s : ZMod 2 × ℤ) :
    hmfAll ι n w ⥤ hmfAll ι n w :=
  CategoryTheory.Quotient.lift _ (factorizationShift ι n w s ⋙ toHmfAll ι n w)
    fun M N _ _ ⟨h, hh, e⟩ => CategoryTheory.Quotient.sound _
      ⟨paritySign s.1 • h, isGradedMap_add (isGradedMap_smul hh s.1) s, e.trans (by
        show _ = (paritySign s.1 • h) ∘ₗ (paritySign s.1 • M.d) +
          (paritySign s.1 • N.d) ∘ₗ (paritySign s.1 • h)
        simp only [LinearMap.comp_smul, LinearMap.smul_comp, smul_smul, paritySign_mul_self,
          one_smul])⟩

instance (s : ZMod 2 × ℤ) : (termShift ι n w s).Additive where
  map_add {M N f g} := by
    obtain ⟨f, rfl⟩ := (toHmfAll ι n w).map_surjective f
    obtain ⟨g, rfl⟩ := (toHmfAll ι n w).map_surjective g
    rfl

/-- Factorizations on one module with one basis and with equal parities, degrees and differentials
are isomorphic by the identity. -/
noncomputable def identityIso {A G : Type} [AddCommGroup A] [Module (MvPolynomial ι ℚ) A]
    {b : Module.Basis G (MvPolynomial ι ℚ) A} {p p' : G → ZMod 2} {k k' : G → ℤ}
    {d d' : A →ₗ[MvPolynomial ι ℚ] A} {h₁ h₂ h₁' h₂'} (hp : ∀ g, p g = p' g) (hk : ∀ g, k g = k' g)
    (hd : d = d') :
    (⟨A, G, b, p, k, d, h₁, h₂⟩ : GradedFactorization ι n w) ≅ ⟨A, G, b, p', k', d', h₁', h₂'⟩ :=
  have h : IsGradedMap b p k b p' k' LinearMap.id 0 0 := by
    rw [← funext hp, ← funext hk]
    exact IsGradedMap.id
  have h' : IsGradedMap b p' k' b p k LinearMap.id 0 0 := by
    rw [← funext hp, ← funext hk]
    exact IsGradedMap.id
  { hom := ⟨LinearMap.id, h, hd⟩
    inv := ⟨LinearMap.id, h', hd.symm⟩
    hom_inv_id := rfl
    inv_hom_id := rfl }

/-- The shift `⟨0⟩{0}` is the identity. -/
noncomputable def termShiftZero : termShift ι n w 0 ≅ 𝟭 _ :=
  NatIso.ofComponents
    (fun M => (toHmfAll ι n w).mapIso (Y := M.as) (identityIso (fun g => add_zero (M.as.parity g))
      (fun g => add_zero (M.as.deg g)) (one_smul ℤ M.as.d)))
    fun {M N} f => by
      obtain ⟨f, rfl⟩ := (toHmfAll ι n w).map_surjective f
      rfl

/-- The shifts add up. -/
noncomputable def termShiftAdd (s t : ZMod 2 × ℤ) :
    termShift ι n w s ⋙ termShift ι n w t ≅ termShift ι n w (s + t) :=
  NatIso.ofComponents
    (fun M => (toHmfAll ι n w).mapIso (X := shiftFactorization t (shiftFactorization s M.as))
      (identityIso (fun g => add_assoc (M.as.parity g) s.1 t.1)
        (fun g => add_assoc (M.as.deg g) s.2 t.2) ((smul_smul _ _ M.as.d).trans
          (congrArg (· • M.as.d) ((by decide : ∀ p q, paritySign p * paritySign q =
            paritySign (q + p)) t.1 s.1)))))
    fun {M N} f => by
      obtain ⟨f, rfl⟩ := (toHmfAll ι n w).map_surjective f
      rfl

/-- The shifts by equal pairs are isomorphic by identities. -/
noncomputable def termShiftEq {s t : ZMod 2 × ℤ} (h : s = t) :
    termShift ι n w s ≅ termShift ι n w t :=
  NatIso.ofComponents
    (fun M => (toHmfAll ι n w).mapIso (identityIso (fun g => congrArg (M.as.parity g + ·.1) h)
      (fun g => congrArg (M.as.deg g + ·.2) h) (congrArg (paritySign ·.1 • M.as.d) h)))
    fun {M N} f => by
      obtain ⟨f, rfl⟩ := (toHmfAll ι n w).map_surjective f
      rfl

end Terms

variable {a b n : ℕ} {ε : Fin a ⊕ Fin b → Bool}

/-- The shift `⟨p⟩{q}` of the category `K_w`, for `s = (p, q)`: on every term, differential and
chain map it applies the shift of factorizations that raises all parities by `p` and all degrees by
`q`.

See more: khovanov-rozansky-matrix-factorizations-i p.81 -/
noncomputable def shift (s : ZMod 2 × ℤ) : Kw n ε ⥤ Kw n ε :=
  (termShift (Fin a ⊕ Fin b) n (boundaryPotential n ε) s).mapHomotopyCategory _

/-- The shifts by equal pairs are identified by identities. -/
theorem eqToHom_shift {s t : ZMod 2 × ℤ} (h : s = t) (A : Kw n ε) :
    eqToHom (congrArg (fun s => (shift s).obj A) h) = (ofComplex n ε).map
      ((NatTrans.mapHomologicalComplex (termShiftEq h).hom _).app A.as) := by
  subst h
  exact congrArg (ofComplex n ε).map (HomologicalComplex.hom_ext (𝟙 _) _ fun _ => rfl)

/-- The shifts `⟨p⟩{q}` are an action of the group `ℤ/2 × ℤ` on `K_w`. -/
noncomputable instance : HasShift (Kw n ε) (ZMod 2 × ℤ) :=
  hasShiftMk _ _
    { F := shift
      zero := Quotient.natIsoLift _ (Functor.isoWhiskerRight
        (NatIso.mapHomologicalComplex termShiftZero _ ≪≫ Functor.mapHomologicalComplexIdIso _ _)
        (ofComplex n ε))
      add s t := (Functor.mapHomotopyCategoryCompIso (termShiftAdd s t) _).symm
      assoc_hom_app r s t A := by
        refine Eq.trans ?_ (congrArg (· ≫ _) (eqToHom_shift (add_assoc r s t) A).symm)
        exact congrArg (ofComplex n ε).map (HomologicalComplex.hom_ext _ _ fun _ => rfl)
      zero_add_hom_app s A := by
        refine Eq.trans ?_ (congrArg (· ≫ _) (eqToHom_shift (zero_add s) A).symm)
        exact congrArg (ofComplex n ε).map (HomologicalComplex.hom_ext _ _ fun _ => rfl)
      add_zero_hom_app s A := by
        refine Eq.trans ?_ (congrArg (· ≫ _) (eqToHom_shift (add_zero s) A).symm)
        exact congrArg (ofComplex n ε).map (HomologicalComplex.hom_ext _ _ fun _ => rfl) }

end Kw

end FurtherTheorems.TangleMovie
