import Canon.Lemmas.FurtherTheorems.TangleMovieMap.Category
import Canon.FurtherTheorems.TangleMovieMap.Category.Sanity
import Canon.FurtherTheorems.TangleMovieMap.Shift
import Mathlib.Algebra.Homology.HomotopyCategory.Shift

/-!
# Tests for the shifts of the category `K_w`

On the category of Khovanov and Rozansky, of bounded complexes of factorizations with
finite-dimensional cohomology, the shifts are those of the library.  For the complex of a strand the
morphisms to its shifts are computed, with their composites: they are the multiples of the powers of
a variable, up to the exponent `n - 1`.  With no end points, where the objects are graded vector
spaces, a line is isomorphic to none of its shifts.
-/

namespace FurtherTheorems.TangleMovieMap

open CategoryTheory MatrixFactorization KhovanovRozansky FurtherTheorems.TangleMovie

variable {a b n : ℕ} {ε : Fin a ⊕ Fin b → Bool}

section Shifts

variable {ι : Type} {w : MvPolynomial ι ℚ}

/-- Link. The shift of a factorization by `(0, q)` is the library's shift `{q}`, and the shift by
`(1, q)` is the library's shift `⟨1⟩` of that one. -/
theorem nonempty_shiftFactorization_iso (M : GradedFactorization ι n w) (q : ℤ) :
    Nonempty (Kw.shiftFactorization (0, q) M ≅ M.gradingShift q) ∧
      Nonempty (Kw.shiftFactorization (1, q) M ≅ (M.gradingShift q).shift) :=
  ⟨⟨Kw.identityIso (fun _ => add_zero _) (fun _ => rfl) (one_smul ℤ _)⟩,
    ⟨Kw.identityIso (fun _ => rfl) (fun _ => rfl) (neg_one_smul ℤ _)⟩⟩

/-- Link. The same holds for the functors: the shift by `(0, q)` is the library's `{q}`, and the
shift by `(1, 0)` its `⟨1⟩`. -/
theorem nonempty_factorizationShift_iso (q : ℤ) :
    Nonempty (Kw.factorizationShift ι n w (0, q) ≅ gradingShiftFunctor ι n w q) ∧
      Nonempty (Kw.factorizationShift ι n w (1, 0) ≅ MatrixFactorization.shiftFunctor ι n w) :=
  ⟨⟨NatIso.ofComponents (fun M => Kw.identityIso (fun _ => add_zero _) (fun _ => rfl)
    (one_smul ℤ M.d)) fun _ => rfl⟩, ⟨NatIso.ofComponents (fun M => Kw.identityIso (fun _ => rfl)
      (fun _ => add_zero _) (neg_one_smul ℤ M.d)) fun _ => rfl⟩⟩

/-- Link. The shift `⟨1⟩` of `K_w` is the one that the library has for complexes of factorizations
of any rank. -/
theorem nonempty_shift_iso_parityShift :
    Nonempty ((Kw.shift (1, 0) : Kw n ε ⥤ Kw n ε) ≅
      StandardForms.KhovanovRozansky.parityShift _ n _) := by
  let α : Kw.termShift _ n (boundaryPotential n ε) (1, 0) ≅
      StandardForms.KhovanovRozansky.hmfAllShift _ n _ :=
    NatIso.ofComponents (fun M => (toHmfAll _ n _).mapIso (Y := M.as.shift)
      (Kw.identityIso (fun _ => rfl) (fun _ => add_zero _) (neg_one_smul ℤ _))) fun {M N} f => by
        obtain ⟨f, rfl⟩ := (toHmfAll _ n _).map_surjective f
        rfl
  exact ⟨Quotient.natIsoLift _ (Functor.isoWhiskerRight (NatIso.mapHomologicalComplex α _)
    (Kw.ofComplex n ε))⟩

/-- Property. The shifts `⟨p⟩{q}` commute with each other and with the translation `[1]` of
complexes. -/
theorem nonempty_shift_comp_shift_iso (s t : ZMod 2 × ℤ) :
    Nonempty ((Kw.shift s ⋙ Kw.shift t : Kw n ε ⥤ Kw n ε) ≅ Kw.shift t ⋙ Kw.shift s) ∧
      let T : Kw n ε ⥤ Kw n ε :=
        CategoryTheory.shiftFunctor (HomotopyCategory _ (ComplexShape.up ℤ)) (1 : ℤ)
      Nonempty (T ⋙ Kw.shift s ≅ Kw.shift s ⋙ T) :=
  ⟨⟨shiftFunctorComm (Kw n ε) s t⟩,
    ⟨((Kw.termShift (Fin a ⊕ Fin b) n (boundaryPotential n ε) s).mapHomotopyCategory
      (ComplexShape.up ℤ)).commShiftIso 1⟩⟩

/-- Property. Applied twice the shift `⟨1⟩` is the identity, and `{-q}` is inverse to `{q}`. -/
theorem nonempty_shift_comp_shift_iso_id (q : ℤ) :
    Nonempty ((Kw.shift (1, 0) ⋙ Kw.shift (1, 0) : Kw n ε ⥤ Kw n ε) ≅ 𝟭 _) ∧
      Nonempty ((Kw.shift (0, q) ⋙ Kw.shift (0, -q) : Kw n ε ⥤ Kw n ε) ≅ 𝟭 _) :=
  ⟨⟨shiftFunctorCompIsoId (Kw n ε) ((1, 0) : ZMod 2 × ℤ) (1, 0) rfl⟩,
    ⟨shiftFunctorCompIsoId (Kw n ε) ((0, q) : ZMod 2 × ℤ) (0, -q) (by simp)⟩⟩

end Shifts

section Bounded

open StandardForms.KhovanovRozansky.Sanity

/-- Link. The inclusion of `hmf_w` into all factorizations carries the two shifts of `hmf_w` to
those of all factorizations, naturally. -/
theorem nonempty_inclusion_termShift_iso {ι : Type} {w : MvPolynomial ι ℚ} (q : ℤ) :
    Nonempty (hmfGradingShift ι n w (fun _ => 2) q ⋙ inclusion ι n w ≅
        inclusion ι n w ⋙ Kw.termShift ι n w (0, q)) ∧
      Nonempty (hmfShift ι n w (fun _ => 2) ⋙ inclusion ι n w ≅
        inclusion ι n w ⋙ Kw.termShift ι n w (1, 0)) := by
  refine ⟨⟨NatIso.ofComponents (fun X => (toHmfAll ι n w).mapIso
      (X := ((inclusion ι n w).obj X).as.gradingShift q)
      (Kw.identityIso (fun _ => (add_zero _).symm) (fun _ => rfl) (one_smul ℤ _).symm))
        fun {X Y} f => ?_⟩, ⟨NatIso.ofComponents (fun X => (toHmfAll ι n w).mapIso
      (X := ((inclusion ι n w).obj X).as.shift) (Kw.identityIso (fun _ => rfl)
        (fun _ => (add_zero _).symm) (neg_one_smul ℤ _).symm)) fun {X Y} f => ?_⟩⟩
  all_goals
    obtain ⟨g, hg⟩ := (CategoryTheory.Quotient.functor _).map_surjective f.hom
    obtain rfl : ObjectProperty.homMk ((CategoryTheory.Quotient.functor _).map g) = f :=
      ObjectProperty.hom_ext _ hg
    rfl

/-- Link. On bounded complexes the two shifts of `K_w` are those of the library. -/
theorem nonempty_shift_iso :
    Nonempty (complexCategory.gradingShift _ n _ _ ⋙ fromBounded n ε ≅
        fromBounded n ε ⋙ Kw.shift (0, 1)) ∧
      Nonempty (complexCategory.parityShift _ n _ _ ⋙ fromBounded n ε ≅
        fromBounded n ε ⋙ Kw.shift (1, 0)) := by
  obtain ⟨⟨e₀⟩, ⟨e₁⟩⟩ := nonempty_inclusion_termShift_iso (ι := Fin a ⊕ Fin b) (n := n)
    (w := boundaryPotential n ε) 1
  exact ⟨⟨Functor.isoWhiskerLeft (ObjectProperty.ι _)
    (Functor.mapHomotopyCategoryCompIso e₀ (ComplexShape.up ℤ) ≪≫
      (Functor.mapHomotopyCategoryCompIso (Iso.refl _) (ComplexShape.up ℤ)).symm)⟩,
    ⟨Functor.isoWhiskerLeft (ObjectProperty.ι _)
    (Functor.mapHomotopyCategoryCompIso e₁ (ComplexShape.up ℤ) ≪≫
      (Functor.mapHomotopyCategoryCompIso (Iso.refl _) (ComplexShape.up ℤ)).symm)⟩⟩

end Bounded

section Strand

variable (n : ℕ)

/-- The shifts of the complex of a strand are complexes with one term. -/
theorem nonempty_shift_strand_iso (q : ℤ) :
    let M := Arc.strandFactorization n
    Nonempty ((Kw.shift (0, q)).obj (strand n) ≅ (ofTerm n _).obj (M.gradingShift q)) ∧
      Nonempty ((Kw.shift (1, q)).obj (strand n) ≅ (ofTerm n _).obj (M.gradingShift q).shift) := by
  obtain ⟨⟨e₀⟩, ⟨e₁⟩⟩ := nonempty_shiftFactorization_iso (Arc.strandFactorization n) q
  exact ⟨⟨(shiftOfTermIso _ _).symm ≪≫ (ofTerm n _).mapIso e₀⟩,
    ⟨(shiftOfTermIso _ _).symm ≪≫ (ofTerm n _).mapIso e₁⟩⟩

/-- Value. From the complex `C` of a strand to its shift `C⟨p⟩{q}` there is a morphism other than
zero exactly for `p = 0` and `q = 0, -2, …, -2 (n - 1)`. -/
theorem exists_ne_zero_strand_iff (p : ZMod 2) (q : ℤ) :
    (∃ φ : strand n ⟶ (Kw.shift (p, q)).obj (strand n), φ ≠ 0) ↔
      p = 0 ∧ ∃ k < n, q = -2 * (k : ℤ) := by
  obtain ⟨⟨e₀⟩, ⟨e₁⟩⟩ := nonempty_shift_strand_iso n q
  obtain rfl | rfl := (by decide : ∀ p : ZMod 2, p = 0 ∨ p = 1) p
  · exact ((Arc.exists_ne_zero_congr (Iso.refl _) e₀).trans
      (Arc.exists_ne_zero_iff _ (by decide))).trans (and_iff_right rfl).symm
  · refine iff_of_false (fun hφ => ?_) fun hp => absurd hp.1 one_ne_zero
    obtain ⟨φ, hφ⟩ := (Arc.exists_ne_zero_congr (Iso.refl _) e₁).1 hφ
    exact hφ (Arc.eq_zero_of_shift _ Sum.inr_ne_inl φ)

/-- Value. Any two morphisms from the complex of a strand to a shift of it are proportional; so the
endomorphisms are the multiples of the identity. -/
theorem exists_zsmul_eq_zsmul_strand (p : ZMod 2) (q : ℤ)
    (φ ψ : strand n ⟶ (Kw.shift (p, q)).obj (strand n)) :
    ∃ s t : ℤ, (s ≠ 0 ∨ t ≠ 0) ∧ s • φ = t • ψ := by
  obtain rfl | rfl := (by decide : ∀ p : ZMod 2, p = 0 ∨ p = 1) p
  · obtain ⟨⟨e⟩, -⟩ := nonempty_shift_strand_iso n q
    exact Arc.exists_zsmul_eq_zsmul_of_iso (Iso.refl _) e
      (Arc.exists_zsmul_eq_zsmul _ (by decide)) φ ψ
  · have h₀ (φ : strand n ⟶ (Kw.shift (1, q)).obj (strand n)) : φ = 0 :=
      by_contra fun hφ => one_ne_zero ((exists_ne_zero_strand_iff n 1 q).1 ⟨φ, hφ⟩).1
    exact ⟨1, 0, .inl one_ne_zero, by rw [h₀ φ, h₀ ψ, smul_zero, smul_zero]⟩

/-- Property. The complex of a strand is isomorphic to none of its shifts but `⟨0⟩{0}`. -/
theorem nonempty_strand_iso_shift_iff {n : ℕ} (hn : 0 < n) (s : ZMod 2 × ℤ) :
    Nonempty (strand n ≅ (Kw.shift s).obj (strand n)) ↔ s = 0 := by
  have key : ∀ {s : ZMod 2 × ℤ}, (strand n ≅ (Kw.shift s).obj (strand n)) →
      s.1 = 0 ∧ s.2 ≤ 0 := fun {s} e => by
    obtain ⟨φ, hφ⟩ := (exists_ne_zero_strand_iff n 0 0).2 ⟨rfl, 0, hn, rfl⟩
    obtain ⟨h, k, -, hk⟩ := (exists_ne_zero_strand_iff n s.1 s.2).1 ⟨e.hom, fun h => hφ (by
      rw [← Category.id_comp φ, ← e.hom_inv_id, h, Limits.zero_comp, Limits.zero_comp])⟩
    exact ⟨h, by omega⟩
  refine ⟨fun ⟨e⟩ => ?_, ?_⟩
  · have h := key ((shiftFunctorCompIsoId (Kw n _) s (-s) (add_neg_cancel s)).symm.app (strand n) ≪≫
      (Kw.shift (-s)).mapIso e.symm)
    exact Prod.ext (key e).1 ((key e).2.antisymm (by simpa using h.2))
  · rintro rfl
    exact ⟨(shiftFunctorZero (Kw n _) (ZMod 2 × ℤ)).symm.app (strand n)⟩

/-- A homomorphism to the library's shift `{q}` is one to this shift, with the same map. -/
theorem exists_hom_eq {n : ℕ} {ι : Type} {w : MvPolynomial ι ℚ} {M N : GradedFactorization ι n w}
    {s : ZMod 2 × ℤ} {q : ℤ} (hs : s = (0, q)) (u : M ⟶ N.gradingShift q) :
    (∃ v : M ⟶ Kw.shiftFactorization s N, ∀ m, v.1 m = u.1 m) ∧
      ∀ v : M ⟶ Kw.shiftFactorization s N, (∀ m, v.1 m = u.1 m) →
        GradedFactorization.Homotopic v 0 → GradedFactorization.Homotopic u 0 := by
  subst hs
  let e : N.gradingShift q ≅ Kw.shiftFactorization (0, q) N :=
    Kw.identityIso (fun _ => (add_zero _).symm) (fun _ => rfl) (one_smul ℤ _).symm
  refine ⟨⟨u ≫ e.hom, fun _ => rfl⟩, fun v hv h => ?_⟩
  have h' := h.comp_right e.inv
  rw [Limits.zero_comp] at h'
  exact (Subtype.ext (LinearMap.ext fun m => (hv m).symm) : u = v ≫ e.inv) ▸ h'

/-- Value. Morphisms with shifts are composed: the composite of a morphism `C ⟶ C{-2 k}` and a
morphism `C ⟶ C{-2 l}` for the complex `C` of a strand can be other than zero exactly for
`k + l < n`. -/
theorem exists_comp_ne_zero_iff (k l : ℕ) :
    (∃ (φ : ShiftedHom (strand n) (strand n) ((0, -2 * k) : ZMod 2 × ℤ))
        (ψ : ShiftedHom (strand n) (strand n) ((0, -2 * l) : ZMod 2 × ℤ)),
      φ.comp ψ rfl ≠ 0) ↔ k + l < n := by
  constructor
  · rintro ⟨φ, ψ, h⟩
    obtain ⟨-, j, hj, e⟩ := (exists_ne_zero_strand_iff n _ _).1 ⟨φ.comp ψ rfl, h⟩
    change -2 * (l : ℤ) + -2 * k = _ at e
    omega
  · intro h
    obtain ⟨u, hu, -⟩ := Arc.exists_smul_strand (n := n) (k := k) rfl
    obtain ⟨v, hv, -⟩ := Arc.exists_smul_strand (n := n) (k := l) rfl
    obtain ⟨w, hw, hw'⟩ := Arc.exists_smul_strand (n := n) (k := k + l) (q := -2 * l + -2 * k)
      (by push_cast; ring)
    obtain ⟨⟨u', hu'⟩, -⟩ := exists_hom_eq rfl u
    obtain ⟨⟨v', hv'⟩, -⟩ := exists_hom_eq rfl v
    obtain ⟨x, hx, hx'⟩ := exists_comp_ofHom u' v'
    refine ⟨ofHom u', ofHom v', fun h0 => (hw'.1 ((exists_hom_eq rfl w).2 x (fun m => ?_)
      ((ofHom_eq_zero_iff x).1 (hx.symm.trans h0)))).not_gt h⟩
    refine (hx' m).trans ((congrArg v'.1 ((hu' m).trans (hu m))).trans
      ((hv' _).trans ((hv _).trans ?_)))
    rw [hw, smul_smul, ← pow_add, add_comm]

end Strand

section Line

open HomologicalComplex

/-- The shifts of a line are lines. -/
theorem nonempty_shift_line_iso (n : ℕ) (s t : ZMod 2 × ℤ) :
    Nonempty ((Kw.shift t).obj (line n s) ≅ line n (s + t)) :=
  ⟨(shiftOfTermIso _ _).symm ≪≫ (ofTerm n _).mapIso
    (Kw.identityIso (fun _ => rfl) (fun _ => rfl) (LinearMap.ext fun _ =>
      smul_zero (A := Unit →₀ MvPolynomial (Fin 0 ⊕ Fin 0) ℚ) (paritySign t.1)))⟩

/-- Value. Without end points the objects are graded vector spaces: the shift `⟨p⟩{q}` raises the
parity of a line by `p` and its degree by `q`, and lines in different degrees are not isomorphic. -/
theorem nonempty_shift_line_iso_iff (n : ℕ) (s t u : ZMod 2 × ℤ) :
    let A (s : ZMod 2 × ℤ) : Kw n (isEmptyElim : Fin 0 ⊕ Fin 0 → Bool) :=
      (Kw.ofComplex n _).obj ((single _ _ 0).obj ((toHmfAll _ n _).obj
        ((GradedFactorization.zeroDifferential _ n Unit (fun _ => s.1) fun _ => s.2).ofEq
          (Fintype.sum_empty _).symm)))
    Nonempty ((Kw.shift u).obj (A s) ≅ A t) ↔ s + u = t := by
  obtain ⟨e⟩ := nonempty_shift_line_iso n s u
  refine ⟨fun ⟨f⟩ => (nonempty_line_iso_iff n (s + u) t).2.1 ⟨e.symm ≪≫ f⟩, ?_⟩
  rintro rfl
  exact ⟨e⟩

end Line

end FurtherTheorems.TangleMovieMap
