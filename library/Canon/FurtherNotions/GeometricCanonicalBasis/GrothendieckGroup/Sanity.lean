import Canon.Lemmas.GeometricCanonicalBasis.ConstantEnd
import Canon.Lemmas.GeometricCanonicalBasis.FrameSheaves
import Canon.Lemmas.GeometricCanonicalBasis.LusztigPoint
import Canon.Lemmas.GeometricCanonicalBasis.ModuleBasis
import Canon.Lemmas.GeometricCanonicalBasis.ModuleClasses
import Canon.Lemmas.GeometricCanonicalBasis.PointSplit
import Canon.Lemmas.GeometricCanonicalBasis.SimpleExamples
import Canon.Lemmas.GeometricCanonicalBasis.SortedFlagComplex
import Canon.Lemmas.GeometricCanonicalBasis.SquareComplex
import Canon.Lemmas.GeometricCanonicalBasis.FrameExistence
import Canon.Lemmas.GeometricCanonicalBasis.FrameModule

/-!
# Tests for Lusztig's sheaves

For one vertex without arrows the spaces `E_d` are points, `P_V` consists of the constant sheaf,
`Q_V` of all constructible complexes, and `K` is free on the classes of the constant sheaves. If the
sequence `ν` is twice the vertex, the class of `L_ν` is `1 + v⁻²` times the class of the constant
sheaf. For two vertices and one arrow the representations with dimension one at both vertices form
an affine line, and `P_V` has two members, the constant sheaf in degree `-1` and the constant sheaf
at the origin.
-/

namespace ComparisonTheorems.GeometricCanonicalBasis.GrothendieckGroupSanity

universe u

open CategoryTheory Limits AlgebraicGeometry KTheory LaurentPolynomial

attribute [local instance] HasDerivedCategory.standard

variable {I Ω : Type u} {out inn : Ω → I} {k : Type u} [Field k] {ℓ : ℕ} [Fact ℓ.Prime]
  {d : I → ℕ}

/-- In the flag type of the pairs `(i, d i)`, for an enumeration of the vertices, each vertex has
its only nonzero entry at its own number. -/
theorem flagType_apply_ne_zero {m : ℕ} {v : Fin m ≃ I} {r : Fin m} {i : I}
    (h : flagType (fun r => (v r, d (v r))) r i ≠ 0) : r = v.symm i := by
  classical
  by_contra h'
  exact h (Pi.single_eq_of_ne (fun hi => h' (v.eq_symm_apply.2 hi.symm)) _)

/-- The entries of this flag type add up to the dimension vector `d`. -/
theorem sum_flagType {m : ℕ} (v : Fin m ≃ I) : ∑ r, flagType (fun r => (v r, d (v r))) r = d := by
  ext i
  rw [Finset.sum_apply, Finset.sum_eq_single_of_mem (v.symm i) (Finset.mem_univ _)
    fun r _ h => by_contra fun h' => h (flagType_apply_ne_zero h')]
  simp [flagType]

/-- What occurs in a simple perverse sheaf with a local endomorphism ring is this sheaf. -/
theorem nonempty_iso_of_occursUpToShift {X : Scheme.{u}} {P K : AdicComplex ℓ X}
    (hP : P.IsSimplePerverse) (hK : K.IsSimplePerverse) (hK' : IsLocalRing (End K))
    (h : OccursUpToShift P K) : Nonempty (P ≅ K) := by
  obtain ⟨n, ⟨e⟩⟩ := h.exists_iso hK' hP.not_isZero
  obtain rfl := eq_zero_of_retract_shift (.ofIso e.symm) hP.isPerverse hK.isPerverse hK.not_isZero
  exact ⟨e ≪≫ (shiftFunctorZero _ ℤ).app K⟩

variable [Finite I]

/-- Let `ν` be the sequence of the pairs `(i, d i)` for an enumeration of the vertices such that the
arrows go to later vertices. Then all representations stabilise the flag of type `ν`, and `L_ν` is
the constant sheaf. -/
theorem flagDirectImage_iso_of_le {m : ℕ} (v : Fin m ≃ I)
    (h : ∀ a, v.symm (out a) ≤ v.symm (inn a)) :
    Nonempty (flagDirectImage out inn k ℓ d (fun r => (v r, d (v r))) ≅
      AdicComplex.constant ℓ _) :=
  nonempty_flagDirectImage_iso_of_le (sum_flagType v)
    (fun _ _ _ hr hs => (flagType_apply_ne_zero hr).trans (flagType_apply_ne_zero hs).symm)
    (fun a _ _ hr hs => flagType_apply_ne_zero hr ▸ flagType_apply_ne_zero hs ▸ h a)

/-- Let `ν` be the sequence of the pairs `(i, d i)` for an enumeration of the vertices such that the
arrows go to earlier vertices. Then only the zero representation stabilises the flag of type `ν`,
and `L_ν` is the direct image of the constant sheaf of this point. -/
theorem flagDirectImage_iso_of_lt {m : ℕ} (v : Fin m ≃ I)
    (h : ∀ a, v.symm (inn a) < v.symm (out a)) :
    Nonempty (flagDirectImage out inn k ℓ d (fun r => (v r, d (v r))) ≅
      (AdicComplex.pushforward ℓ (zeroSection out inn k)).obj (AdicComplex.constant ℓ _)) :=
  nonempty_flagDirectImage_iso_of_lt (sum_flagType v)
    (fun _ _ _ hr hs => (flagType_apply_ne_zero hr).trans (flagType_apply_ne_zero hs).symm)
    (fun a _ _ hr hs => flagType_apply_ne_zero hr ▸ flagType_apply_ne_zero hs ▸ h a)

/-- If the members of `ν` do not add up to the dimension vector, then `L_ν` is zero. -/
theorem isZero_flagDirectImage {m : ℕ} {ν : Fin m → I × ℕ} (h : ∑ r, flagType ν r ≠ d) :
    IsZero (flagDirectImage out inn k ℓ d ν) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  rw [Finset.sum_apply] at hi
  have := isEmpty_flagScheme out inn k d (flagType ν) hi
  exact Functor.map_isZero _ (Functor.map_isZero _
    (support_eq_empty_iff.1 (Set.eq_empty_of_isEmpty _)))

/-- For the graph with one vertex and no arrows the constant sheaf is the only member of `P_V`. -/
theorem lusztigSheaves_iff_of_unique [Unique I] [IsEmpty Ω] [IsAlgClosed k]
    {P : AdicComplex ℓ (repSpace out inn k d)} :
    lusztigSheaves out inn k ℓ d P ↔ Nonempty (P ≅ AdicComplex.constant ℓ _) :=
  GeometricCanonicalBasis.lusztigSheaves_iff_of_unique

/-- For the graph with one vertex and no arrows `Q_V` consists of all constructible complexes. -/
theorem lusztigCategory_iff_of_unique [Unique I] [IsEmpty Ω] [IsAlgClosed k]
    {K : AdicComplex ℓ (repSpace out inn k d)} :
    lusztigCategory out inn k ℓ d K ↔ K.IsConstructible := by
  let f := repSpace out inn k d ↘ Spec (.of k)
  have := f.homeomorph.isInducing.noetherianSpace
  refine ⟨shiftSums_le _ (fun _ h => h.1.isPerverse.isConstructible) K, fun hK => ?_⟩
  exact (lusztigCategory out inn k ℓ d).prop_of_iso ((AdicComplex.pushforwardHomInvIso f).app K)
    (shiftSums_map (AdicComplex.pushforward ℓ (inv f)) (fun P ⟨e⟩ => lusztigSheaves_iff_of_unique.2
      ⟨(AdicComplex.pushforward ℓ (inv f)).mapIso e ≪≫ AdicComplex.pushforwardConstantIso _⟩)
        (isConstructible_point_iff.1 (isConstructible_complex_pushforward f hK)))

/-- For the graph with one vertex and no arrows the module `K` is free over the Laurent polynomials
on the classes of the constant sheaves on the spaces `E_n`, which are points. -/
theorem exists_basis_of_unique [Unique I] [IsEmpty Ω] [IsAlgClosed k] :
    ∃ β : Module.Basis ℕ ℤ[T;T⁻¹] (LusztigModule out inn k ℓ), ∀ n, ∃ h,
      β n = LusztigModule.of (d := fun _ => n) (AdicComplex.constant ℓ _) h := by
  obtain ⟨β, hβ⟩ := exists_basis_lusztigModule (out := out) (inn := inn) (k := k) (ℓ := ℓ)
    (B := fun _ => Unit) (fun d _ => AdicComplex.constant ℓ _)
    (fun d _ => lusztigSheaves_iff_of_unique.2 ⟨Iso.refl _⟩)
    (fun d X hX => ⟨(), lusztigSheaves_iff_of_unique.1 hX⟩) (fun d _ => inferInstance)
    (fun d _ _ s ⟨e⟩ => ⟨rfl, eq_zero_of_constant_iso_shift e⟩)
  let e : (Σ _ : I → ℕ, Unit) ≃ ℕ :=
    { toFun := fun x => x.1 default
      invFun := fun n => ⟨fun _ => n, ()⟩
      left_inv := fun x => Sigma.ext (funext fun i => congrArg x.1 (Subsingleton.elim _ _)) HEq.rfl
      right_inv := fun n => rfl }
  exact ⟨β.reindex e, fun n => ⟨_, (β.reindex_apply e n).trans (hβ _ _)⟩⟩

/-- The classes in `K` are additive. -/
theorem of_biprod {A B : AdicComplex ℓ (repSpace out inn k d)}
    (hA : lusztigCategory out inn k ℓ d A) (hB : lusztigCategory out inn k ℓ d B) :
    LusztigModule.of (A ⊞ B) (shiftSums_biprod _ hA hB) =
      LusztigModule.of A hA + LusztigModule.of B hB :=
  LusztigModule.of_eq_add_of_iso hA hB _ (Iso.refl _)

/-- The variable acts on the classes in `K` by the shift by one. -/
theorem T_smul_of {A : AdicComplex ℓ (repSpace out inn k d)} (hA : lusztigCategory out inn k ℓ d A)
    (hA' : lusztigCategory out inn k ℓ d (A⟦(1 : ℤ)⟧)) :
    (T 1 : ℤ[T;T⁻¹]) • LusztigModule.of A hA = LusztigModule.of (A⟦(1 : ℤ)⟧) hA' :=
  LusztigModule.T_smul_of hA 1

/-- For the graph with one vertex `i` and no arrows let `ν` be the sequence of the pairs `(i, 1)`,
`(i, 1)`. Then the class of `L_ν` is `1 + v⁻²` times the class of the constant sheaf. -/
theorem of_flagDirectImage_of_unique [Unique I] [IsEmpty Ω] [IsAlgClosed k] (hℓ : (ℓ : k) ≠ 0) :
    ∃ h h', LusztigModule.of
      (flagDirectImage out inn k ℓ (fun _ => 2) ![(default, 1), (default, 1)]) h =
        (1 + T (-2) : ℤ[T;T⁻¹]) •
          LusztigModule.of (d := fun _ => 2) (AdicComplex.constant ℓ _) h' := by
  obtain ⟨e⟩ := nonempty_flagDirectImage_iso_biprod (out := out) (inn := inn) (k := k) (ℓ := ℓ)
    (d := fun _ => 2) (i := default) hℓ (by
      ext i
      rw [Subsingleton.elim i default, Finset.sum_apply, Fin.sum_univ_two]
      simp [flagType])
  have h' : lusztigCategory out inn k ℓ (fun _ => 2) (AdicComplex.constant ℓ _) :=
    le_shiftSums _ _ (lusztigSheaves_iff_of_unique.2 ⟨Iso.refl _⟩)
  have h := (lusztigCategory out inn k ℓ fun _ => 2).le_shift (-2 : ℤ) _ h'
  refine ⟨(lusztigCategory out inn k ℓ _).prop_of_iso e.symm (shiftSums_biprod _ h' h), h', ?_⟩
  rw [LusztigModule.of_eq_add_of_iso h' h _ e, add_smul, one_smul, LusztigModule.T_smul_of]

section Arrow

variable [Unique Ω] (h : out default ≠ inn default) (hI : ∀ i, i = out default ∨ i = inn default)

/-- Each complex `L_ν` is one of the two sheaves. -/
theorem nonempty_flagDirectImage_iso_of_arrow {m : ℕ} {ν : Fin m → I × ℕ}
    (hd : ∑ r, flagType ν r = fun _ => 1) :
    Nonempty (flagDirectImage out inn k ℓ (fun _ => 1) ν ≅ AdicComplex.constant ℓ _) ∨
      Nonempty (flagDirectImage out inn k ℓ (fun _ => 1) ν ≅
        (AdicComplex.pushforward ℓ (zeroSection out inn k)).obj (AdicComplex.constant ℓ _)) := by
  have hd' (i : I) : ∑ r, flagType ν r i = 1 := by rw [← Finset.sum_apply, hd]
  have hν (i : I) (r s : Fin m) (hr : flagType ν r i ≠ 0) (hs : flagType ν s i ≠ 0) : r = s := by
    by_contra h
    have := Finset.sum_le_sum_of_subset (f := fun r => flagType ν r i) (Finset.subset_univ {r, s})
    rw [Finset.sum_pair h, hd'] at this
    lia
  have h' (i : I) : ∃ r, flagType ν r i ≠ 0 := by
    by_contra! h
    exact absurd ((Finset.sum_eq_zero fun r _ => h r).symm.trans (hd' i)) zero_ne_one
  obtain ⟨r, hr⟩ := h' (out default)
  obtain ⟨s, hs⟩ := h' (inn default)
  obtain hrs | hrs := le_or_gt r s
  · have h a r' s' (hr' : flagType ν r' (out a) ≠ 0) (hs' : flagType ν s' (inn a) ≠ 0) :
        r' ≤ s' := by
      obtain rfl := Subsingleton.elim a default
      rwa [hν _ _ _ hr' hr, hν _ _ _ hs' hs]
    exact .inl (nonempty_flagDirectImage_iso_of_le hd hν h)
  · refine .inr (nonempty_flagDirectImage_iso_of_lt hd hν fun a r' s' hr' hs' => ?_)
    obtain rfl := Subsingleton.elim a default
    rwa [hν _ _ _ hr' hr, hν _ _ _ hs' hs]

include h hI in
/-- The set `P_V` has two members. -/
theorem lusztigSheaves_iff_of_arrow [IsAlgClosed k]
    {P : AdicComplex ℓ (repSpace out inn k fun _ => 1)} :
    lusztigSheaves out inn k ℓ (fun _ => 1) P ↔
      Nonempty (P ≅ (AdicComplex.constant ℓ _)⟦(1 : ℤ)⟧) ∨ Nonempty (P ≅
        (AdicComplex.pushforward ℓ (zeroSection out inn k)).obj (AdicComplex.constant ℓ _)) := by
  have := isNoetherian_repSpace out inn k (d := fun _ => 1)
  have h₁ : AdicComplex.IsSimplePerverse ((AdicComplex.constant ℓ (repSpace out inn k
    fun _ => 1))⟦(1 : ℤ)⟧) := isSimplePerverse_constant_affineLine (by simp)
  have h₀ := zeroSection_comp (out := out) (inn := inn) (k := k) (d := fun _ => 1)
  have h₂ := isSimplePerverse_pushforward_of_comp_eq_id (ℓ := ℓ) h₀
  have := isClosedImmersion_of_comp_eq_id _ _ h₀
  constructor
  · rintro ⟨hP, m, ν, hd, ho⟩
    exact (nonempty_flagDirectImage_iso_of_arrow (k := k) (ℓ := ℓ) (out := out) (inn := inn) hd).imp
      (fun ⟨e⟩ => nonempty_iso_of_occursUpToShift hP h₁ (isLocalRing_end_shift _ _)
        ((ho.of_iso (Iso.refl _) e).shift_right 1)) fun ⟨e⟩ => nonempty_iso_of_occursUpToShift hP h₂
          (((AdicComplex.pushforward ℓ _).isLocalRing_end_obj_iff _).2 inferInstance)
            (ho.of_iso (Iso.refl _) e)
  · have hv {i j : I} (hij : i ≠ j) (hl : ∀ l, l = i ∨ l = j) :
        ∃ v : Fin 2 ≃ I, v 0 = i ∧ v 1 = j :=
      ⟨.ofBijective ![i, j] ⟨fun r s h => by
        fin_cases r <;> fin_cases s <;> first | rfl | exact absurd h hij | exact absurd h.symm hij,
          fun l => (hl l).elim (fun h => ⟨0, h.symm⟩) fun h => ⟨1, h.symm⟩⟩, rfl, rfl⟩
    rintro (⟨⟨e⟩⟩ | ⟨⟨e⟩⟩)
    · obtain ⟨v, hv₀, hv₁⟩ := hv h hI
      obtain ⟨e'⟩ := flagDirectImage_iso_of_le (out := out) (inn := inn) (k := k) (ℓ := ℓ)
        (d := fun _ => 1) v fun a => by
        rw [Subsingleton.elim a default, ← hv₀, ← hv₁, v.symm_apply_apply, v.symm_apply_apply]
        exact zero_le_one
      exact ⟨isSimplePerverse_of_iso e.symm h₁, 2, _, sum_flagType v,
        ((occursUpToShift_shift_left_iff _).2 (occursUpToShift_refl _)).of_iso e.symm e'.symm⟩
    · obtain ⟨v, hv₀, hv₁⟩ := hv h.symm fun l => (hI l).symm
      obtain ⟨e'⟩ := flagDirectImage_iso_of_lt (out := out) (inn := inn) (k := k) (ℓ := ℓ)
        (d := fun _ => 1) v fun a => by
        rw [Subsingleton.elim a default, ← hv₀, ← hv₁, v.symm_apply_apply, v.symm_apply_apply]
        exact zero_lt_one
      exact ⟨isSimplePerverse_of_iso e.symm h₂, 2, _, sum_flagType v,
        (occursUpToShift_refl _).of_iso e.symm e'.symm⟩

include h hI in
/-- The constant sheaf at a nonzero representation does not lie in the category `Q_V`. -/
theorem not_lusztigCategory_of_arrow [IsAlgClosed k]
    {x : Spec (.of k) ⟶ repSpace out inn k fun _ => 1}
    (hx : x ≫ repSpace out inn k (fun _ => 1) ↘ Spec (.of k) = 𝟙 _)
    (hx' : x ≠ zeroSection out inn k) :
    ¬ lusztigCategory out inn k ℓ (fun _ => 1)
      ((AdicComplex.pushforward ℓ x).obj (AdicComplex.constant ℓ _)) := by
  rintro ⟨m, L, n, hL, ⟨e⟩⟩
  have := isNoetherian_repSpace out inn k (d := fun _ => 1)
  have h₀ := zeroSection_comp (out := out) (inn := inn) (k := k) (d := fun _ => 1)
  have := isClosedImmersion_of_comp_eq_id _ _ h₀
  obtain hm | ⟨⟨r⟩⟩ := isEmpty_or_nonempty (Fin m)
  · exact (isSimplePerverse_pushforward_of_comp_eq_id hx).not_isZero (((IsZero.iff_id_eq_zero _).2
      (biproduct.hom_ext _ _ fun j => isEmptyElim j)).of_iso e)
  · let F := AdicComplex.pullback ℓ (zeroSection out inn k (d := fun _ => 1))
    have h₁ := (isZero_pullback_pushforward_of_ne hx h₀ hx' _).of_mono
      (F.map (biproduct.ι (fun r => (L r)⟦n r⟧) r ≫ e.inv))
    have h₂ : IsZero (F.obj (L r)) := ((shiftFunctor _ (-n r)).map_isZero (h₁.of_iso
      ((F.commShiftIso (n r)).app (L r)).symm)).of_iso (shiftShiftNeg _ _).symm
    obtain ⟨⟨e'⟩⟩ | ⟨⟨e'⟩⟩ := (lusztigSheaves_iff_of_arrow h hI).1 (hL r)
    · exact not_isZero_constant_shift 1 (h₂.of_iso ((F.mapIso e' ≪≫
        (F.commShiftIso (1 : ℤ)).app _ ≪≫ (shiftFunctor _ (1 : ℤ)).mapIso
          (AdicComplex.pullbackConstantIso ℓ _)).symm))
    · exact isSimplePerverse_constant.not_isZero (h₂.of_iso (F.mapIso e' ≪≫ (asIso
        (AdicComplex.pullbackPushforwardAdjunction ℓ (zeroSection out inn k)).counit).app _).symm)

end Arrow

end ComparisonTheorems.GeometricCanonicalBasis.GrothendieckGroupSanity
