import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

/-!
# Cohomology of a convolution whose terms sit in one degree

Let `A₀ → A₁ → ⋯` be the sequence underlying a Postnikov system `Bᵢ → Aᵢ₊₁ → Bᵢ₊₁ → Bᵢ⟦1⟧`,
`A₀ ≅ B₀`, in a pretriangulated category, and let `F` be a homological functor. If every `Aₐ` has
`F` concentrated in the single degree `c`, then `F` of the convolution `Bᵢ` is the cohomology of
the complex `a ↦ F^c Aₐ`: for `a < i` its value in degree `c + a - i` is the cohomology at `a`.
No uniqueness of the convolution is needed. This is the last step of the comparison of the
Cautis–Kamnitzer link invariant with Khovanov homology, where all resolutions of a diagram lie on
one diagonal.

## Main results

* `CategoryTheory.Pretriangulated.nonempty_shift_obj_iso_valueComplex_homology`
* `CategoryTheory.Pretriangulated.nonempty_shift_obj_iso_cokernel`
* `CategoryTheory.Pretriangulated.isZero_shift_obj_of_lt`, `isZero_shift_obj_of_gt`
-/

universe v u v' u'

namespace CategoryTheory.Pretriangulated

open Category Limits

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {A : Type u'} [Category.{v'} A] [Abelian A]
  (F : C ⥤ A) [F.IsHomological] [F.ShiftSequence ℤ]
  {X B : ℕ → C} {g : ∀ i, B i ⟶ X (i + 1)} {h : ∀ i, X i ⟶ B i}
  {δ : ∀ i, B (i + 1) ⟶ (B i)⟦(1 : ℤ)⟧}

/-- The complex of degree `c` values of the sequence underlying a Postnikov system. -/
noncomputable def valueComplex (c : ℤ)
    (hT : ∀ i, Triangle.mk (g i) (h (i + 1)) (δ i) ∈ distTriang C) : CochainComplex A ℕ :=
  CochainComplex.of (fun a => (F.shift c).obj (X a))
    (fun a => (F.shift c).map (h a ≫ g a)) fun a => by
      have h₀ : g a ≫ h (a + 1) = 0 := comp_distTriang_mor_zero₁₂ _ (hT a)
      rw [← Functor.map_comp, assoc, reassoc_of% h₀]
      simp

variable (c : ℤ) (hT : ∀ i, Triangle.mk (g i) (h (i + 1)) (δ i) ∈ distTriang C)
  (hc : ∀ a, ∀ p ≠ c, IsZero ((F.shift p).obj (X a))) [IsIso (h 0)]

include hT hc

/-- Above the degree `c` the convolutions have no cohomology. -/
theorem isZero_shift_obj_of_gt (i : ℕ) (k : ℤ) (hk : c < k) :
    IsZero ((F.shift k).obj (B i)) := by
  induction i generalizing k with
  | zero => exact (hc 0 k hk.ne').of_iso ((F.shift k).mapIso (asIso (h 0))).symm
  | succ i ih =>
    exact (F.homologySequence_exact₃ _ (hT i) k (k + 1) rfl).isZero_of_both_zeros
      ((hc (i + 1) k hk.ne').eq_of_src _ _) ((ih (k + 1) (by omega)).eq_of_tgt _ _)

/-- Below the degree `c - i` the `i`-th convolution has no cohomology. -/
theorem isZero_shift_obj_of_lt (i : ℕ) (k : ℤ) (hk : k < c - i) :
    IsZero ((F.shift k).obj (B i)) := by
  induction i generalizing k with
  | zero => exact (hc 0 k (by omega)).of_iso ((F.shift k).mapIso (asIso (h 0))).symm
  | succ i ih =>
    exact (F.homologySequence_exact₃ _ (hT i) k (k + 1) rfl).isZero_of_both_zeros
      ((hc (i + 1) k (by omega)).eq_of_src _ _) ((ih (k + 1) (by omega)).eq_of_tgt _ _)

omit [IsIso (h 0)] in
/-- Away from the degree `c` the connecting morphisms are isomorphisms. -/
theorem isIso_homologySequenceδ (i : ℕ) (k k' : ℤ) (e : k + 1 = k') (hk : k ≠ c) (hk' : k' ≠ c) :
    IsIso (F.homologySequenceδ (Triangle.mk (g i) (h (i + 1)) (δ i)) k k' e) := by
  have : Mono (F.homologySequenceδ (Triangle.mk (g i) (h (i + 1)) (δ i)) k k' e) :=
    (F.homologySequence_exact₃ _ (hT i) k k' e).mono_g ((hc (i + 1) k hk).eq_of_src _ _)
  have : Epi (F.homologySequenceδ (Triangle.mk (g i) (h (i + 1)) (δ i)) k k' e) :=
    (F.homologySequence_exact₁ _ (hT i) k k' e).epi_f ((hc (i + 1) k' hk').eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

/-- The last term maps onto the degree `c` cohomology of its convolution. -/
theorem epi_shift_map (a : ℕ) : Epi ((F.shift c).map (h a)) := by
  cases a with
  | zero => infer_instance
  | succ a =>
    exact (F.homologySequence_exact₃ _ (hT a) c (c + 1) rfl).epi_f
      ((isZero_shift_obj_of_gt F c hT hc a (c + 1) (by omega)).eq_of_tgt _ _)

/-- The degree `c` cohomology of a convolution is a cokernel: exactness at its last term. -/
theorem valueComplex_exact (a : ℕ) :
    ∃ w : (valueComplex F c hT).d a (a + 1) ≫ (F.shift c).map (h (a + 1)) = 0,
      (ShortComplex.mk ((valueComplex F c hT).d a (a + 1)) ((F.shift c).map (h (a + 1))) w).Exact := by
  have hd : (valueComplex F c hT).d a (a + 1) = (F.shift c).map (h a) ≫ (F.shift c).map (g a) := by
    simp [valueComplex]
  have w₂ : (F.shift c).map (g a) ≫ (F.shift c).map (h (a + 1)) = 0 :=
    F.homologySequence_comp _ (hT a) c
  have w : (valueComplex F c hT).d a (a + 1) ≫ (F.shift c).map (h (a + 1)) = 0 := by
    rw [hd]
    exact (assoc _ _ _).trans ((congrArg ((F.shift c).map (h a) ≫ ·) w₂).trans comp_zero)
  refine ⟨w, ?_⟩
  have := epi_shift_map F c hT hc a
  let φ : ShortComplex.mk ((valueComplex F c hT).d a (a + 1)) ((F.shift c).map (h (a + 1))) w ⟶
      ShortComplex.mk ((F.shift c).map (g a)) ((F.shift c).map (h (a + 1))) w₂ :=
    { τ₁ := (F.shift c).map (h a)
      τ₂ := 𝟙 _
      τ₃ := 𝟙 _
      comm₁₂ := hd.symm.trans (comp_id _).symm
      comm₂₃ := (id_comp _).trans (comp_id _).symm }
  have : Epi φ.τ₁ := ‹_›
  have : IsIso φ.τ₂ := inferInstanceAs (IsIso (𝟙 _))
  have : Mono φ.τ₃ := inferInstanceAs (Mono (𝟙 _))
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).2
    (F.homologySequence_exact₂ _ (hT a) c)

/-- The degree `c` cohomology of the `(a + 1)`-st convolution is the cokernel of the differential
into the last term. -/
theorem nonempty_shift_obj_iso_cokernel (a : ℕ) :
    Nonempty ((F.shift c).obj (B (a + 1)) ≅ cokernel ((valueComplex F c hT).d a (a + 1))) := by
  obtain ⟨w, hw⟩ := valueComplex_exact F c hT hc a
  have : Epi (ShortComplex.mk _ _ w).g := epi_shift_map F c hT hc (a + 1)
  exact ⟨IsColimit.coconePointUniqueUpToIso hw.gIsCokernel (colimit.isColimit _)⟩

/-- The degree `c - 1` cohomology of the `(a + 1)`-st convolution is the cohomology at `a` of the
complex of values. -/
theorem nonempty_shift_pred_obj_iso_homology (a : ℕ) :
    Nonempty ((F.shift (c - 1)).obj (B (a + 1)) ≅ (valueComplex F c hT).homology a) := by
  let K := valueComplex F c hT
  let p : K.X a ⟶ (F.shift c).obj (B a) := (F.shift c).map (h a)
  obtain ⟨w, hw⟩ : ∃ w : K.d ((ComplexShape.up ℕ).prev a) a ≫ p = 0,
      (ShortComplex.mk _ p w).Exact := by
    cases a with
    | zero =>
      have : Mono p := inferInstanceAs (Mono ((F.shift c).map (h 0)))
      have hz : K.d ((ComplexShape.up ℕ).prev 0) 0 = 0 := K.shape _ _ (by simp)
      refine ⟨by rw [hz, zero_comp], ?_⟩
      exact (ShortComplex.exact_iff_mono _ hz).2 ‹_›
    | succ a =>
      rw [show (ComplexShape.up ℕ).prev (a + 1) = a from CochainComplex.prev_nat_succ a]
      exact valueComplex_exact F c hT hc a
  have hp : Epi p := epi_shift_map F c hT hc a
  let T := Triangle.mk (g a) (h (a + 1)) (δ a)
  let ι : (F.shift (c - 1)).obj (B (a + 1)) ⟶ (F.shift c).obj (B a) :=
    F.homologySequenceδ T (c - 1) c (by omega)
  have wι : ι ≫ (F.shift c).map (g a) = 0 :=
    F.homologySequenceδ_comp T (hT a) (c - 1) c (by omega)
  have hι : (ShortComplex.mk ι _ wι).Exact :=
    F.homologySequence_exact₁ T (hT a) (c - 1) c (by omega)
  have : Mono ι := (F.homologySequence_exact₃ T (hT a) (c - 1) c (by omega)).mono_g
    ((hc (a + 1) (c - 1) (by omega)).eq_of_src _ _)
  let S := K.sc' ((ComplexShape.up ℕ).prev a) a (a + 1)
  have hd : hw.gIsCokernel.desc (CokernelCofork.ofπ S.g S.zero) = (F.shift c).map (g a) := by
    apply (cancel_epi p).1
    refine (hw.gIsCokernel.fac _ WalkingParallelPair.one).trans ?_
    change K.d a (a + 1) = _
    simp [p, K, valueComplex]
    rfl
  let D : S.RightHomologyData :=
    { Q := (F.shift c).obj (B a)
      H := (F.shift (c - 1)).obj (B (a + 1))
      p := p
      ι := ι
      wp := w
      hp := hw.gIsCokernel
      wι := (congrArg (ι ≫ ·) hd).trans wι
      hι := IsLimit.ofIsoLimit
        ((KernelFork.isLimitOfIsLimitOfIff' hι.fIsKernel _ (fun {W} l => Iff.of_eq (congrArg (fun z => l ≫ z = 0) hd.symm))))
        (Fork.ext (Iso.refl _)) }
  exact ⟨D.homologyIso.symm ≪≫
    (ShortComplex.homologyMapIso (K.isoSc' _ a (a + 1) rfl (by simp))).symm⟩

/-- For `a < i` the cohomology of the `i`-th convolution in degree `c + a - i` is the cohomology
at `a` of the complex of values. -/
theorem nonempty_shift_obj_iso_valueComplex_homology (a i : ℕ) (hi : a < i) :
    Nonempty ((F.shift (c + a - i)).obj (B i) ≅ (valueComplex F c hT).homology a) := by
  induction i, hi using Nat.le_induction with
  | base =>
    obtain ⟨e⟩ := nonempty_shift_pred_obj_iso_homology F c hT hc a
    exact ⟨eqToIso (by congr 2; push_cast; omega) ≪≫ e⟩
  | succ i hi ih =>
    obtain ⟨e⟩ := ih
    have hδ := isIso_homologySequenceδ F c hT hc i (c + a - (i + 1 : ℕ)) (c + a - i)
      (by push_cast; omega) (by omega) (by omega)
    exact ⟨@asIso _ _ _ _ _ hδ ≪≫ e⟩

end CategoryTheory.Pretriangulated
