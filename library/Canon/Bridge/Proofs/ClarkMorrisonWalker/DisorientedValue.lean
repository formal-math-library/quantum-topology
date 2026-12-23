/-
The disoriented value of a cobordism between drawn ends.
-/
import Canon.Other.Proofs.LinkHomology.ClarkMorrisonWalker.Proofs
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Cylinder
import Canon.Other.Proofs.Lemmas.LinkHomology.MovieEuler
import Canon.Other.Proofs.Lemmas.LinkHomology.MovieHalves

/-!
# The disoriented value of a cobordism between drawn ends

Over the Gaussian integers a cobordism between two drawn links has one morphism of disoriented
complexes up to homotopy, with no sign left free: the class of a map of a movie of any cobordism
isotopic to it relative to the boundary.

## Main definitions and results

* `Canon.LinkCobordism.IsDisorientedValue`, with `exists_isDisorientedValue` and
  `IsDisorientedValue.eq`;
* `IsDisorientedValue.of_isotopic`, `.of_step`, `.of_isCylinder`, `.of_cylinder_matched`,
  `.composite`: its laws.
-/

noncomputable section

open CategoryTheory

namespace Canon.LinkCobordism

open ClarkMorrisonWalker LinkHomology

/-- The disoriented complex of a code over the Gaussian integers, up to homotopy. -/
abbrev gaussianKh (D : LinkDiagram) : DisorientedKom GaussianInt gaussianUnitI :=
  (HomotopyCategory.quotient _ _).obj (disorientedComplex D (isSquareZero _ _ D))

variable {L L₀ L₁ L₂ : Link} {D D' D₀ D₁ D₂ : LinkDiagram}

/-- `Φ` is the class of a map of a movie, between the drawings `V₀` and `V₁`, of a cobordism
isotopic to `S` relative to the boundary. -/
def IsDisorientedValue (S : LinkCobordism L₀ L₁) (V₀ : D₀.Drawing L₀) (V₁ : D₁.Drawing L₁)
    (Φ : gaussianKh D₀ ⟶ gaussianKh D₁) : Prop :=
  ∃ (T : LinkCobordism L₀ L₁) (J : Movie T 0 V₀ 1 V₁) (φ : _), S.IsIsotopicRelBoundary T ∧
    J.IsDisorientedMovieMap GaussianInt gaussianUnitI (isSquareZero _ _ D₀)
      (isSquareZero _ _ D₁) φ ∧
    Φ = (HomotopyCategory.quotient _ _).map φ

variable {S S' : LinkCobordism L₀ L₁} {V₀ : D₀.Drawing L₀} {V₁ : D₁.Drawing L₁}

/-- Every cobordism has a value between given drawings. -/
theorem exists_isDisorientedValue (S : LinkCobordism L₀ L₁) (V₀ : D₀.Drawing L₀)
    (V₁ : D₁.Drawing L₁) : ∃ Φ, S.IsDisorientedValue V₀ V₁ Φ := by
  obtain ⟨T, hT, ⟨J⟩⟩ := S.exists_isotopic_movie V₀ V₁
  obtain ⟨φ, hφ⟩ :=
    disorientedKhovanov_functorial_proved.1 ⟨L₀, D₀, V₀⟩ ⟨L₁, D₁, V₁⟩ T J
  exact ⟨_, T, J, φ, hT, hφ, rfl⟩

namespace IsDisorientedValue

variable {Φ Φ' : gaussianKh D₀ ⟶ gaussianKh D₁}

/-- The value is unique. -/
theorem eq (h : S.IsDisorientedValue V₀ V₁ Φ) (h' : S.IsDisorientedValue V₀ V₁ Φ') : Φ = Φ' := by
  obtain ⟨T, J, φ, hT, hφ, rfl⟩ := h
  obtain ⟨T', J', φ', hT', hφ', rfl⟩ := h'
  exact (disorientedKhovanov_functorial_proved.2.1 ⟨L₀, D₀, V₀⟩ ⟨L₁, D₁, V₁⟩ T _
    ⟨J, φ, hφ, rfl⟩).2 T' _ ⟨J', φ', hφ', rfl⟩ (hT.symm.trans hT')

/-- A cobordism isotopic relative to the boundary has the same value. -/
theorem of_isotopic (h : S.IsDisorientedValue V₀ V₁ Φ) (hS : S'.IsIsotopicRelBoundary S) :
    S'.IsDisorientedValue V₀ V₁ Φ := by
  obtain ⟨T, J, φ, hT, hφ, rfl⟩ := h
  exact ⟨T, J, φ, hS.trans hT, hφ, rfl⟩

/-- A cobordism isotopic to one that is swept out by a single step has the map of that step. -/
theorem of_step {S T : LinkCobordism L₀ L₁} (hT : S.IsIsotopicRelBoundary T)
    {V : D.Drawing L₀} {V' : D'.Drawing L₁} (step : LinkHomology.MovieStep D D')
    (hw : step.IsSweptOut T 0 1 V V') {χ : _}
    (hχ : step.IsDisorientedStepMap (h := isSquareZero GaussianInt gaussianUnitI D)
      (h' := isSquareZero GaussianInt gaussianUnitI D') χ) :
    S.IsDisorientedValue V V' ((HomotopyCategory.quotient _ _).map χ) :=
  ⟨T, (Movie.nil V).cons step zero_lt_one T.slice_one hw, χ, hT,
    (CapBirth.movieMap_single step _ _ _).2 hχ, rfl⟩

/-- Between two matched drawings of its link a cylinder has the map of the relabelling. -/
theorem of_cylinder_matched {S : LinkCobordism L L} (hS : S.IsCylinder) {V : D.Drawing L}
    {V' : D'.Drawing L} (M : D.Relabelling D') (hM : V.IsMatched V' M.crossing M.circle) {χ : _}
    (hχ : (MovieStep.relabel M).IsDisorientedStepMap
      (h := isSquareZero GaussianInt gaussianUnitI D)
      (h' := isSquareZero GaussianInt gaussianUnitI D') χ) :
    S.IsDisorientedValue V V' ((HomotopyCategory.quotient _ _).map χ) := by
  obtain rfl := hS.eq_product
  exact of_step (.refl _) (.relabel M) (isPlanarIsotopyPiece_of_forall_isSliceAt zero_le_one
    (fun _ hτ => isSliceAt_product L hτ)
    (fun c => by simp only [LinkDiagram.Drawing.crossingPoint, hM.1 c true]) hM.2) hχ

/-- The value of a cylinder between two copies of one drawing is the identity. -/
theorem of_isCylinder {S : LinkCobordism L L} (hS : S.IsCylinder) (V : D.Drawing L) :
    S.IsDisorientedValue V V (𝟙 _) := by
  obtain rfl := hS.eq_product
  obtain ⟨J, hJ⟩ :=
    Movie.exists_movie_product_disoriented (R := GaussianInt) (ω := gaussianUnitI) V
  obtain ⟨φ, hφ⟩ := disorientedKhovanov_functorial_proved.1 ⟨L, D, V⟩ ⟨L, D, V⟩ _ J
  refine ⟨_, J, φ, .refl _, hφ, ?_⟩
  rw [hJ _ φ hφ]
  exact ((HomotopyCategory.quotient _ _).map_id _).symm

/-- The value of a composite is the composite of the values. -/
theorem composite {S' : LinkCobordism L₁ L₂} {U : LinkCobordism L₀ L₂} {V₂ : D₂.Drawing L₂}
    {Φ' : gaussianKh D₁ ⟶ gaussianKh D₂} (hU : S.IsComposite S' U)
    (h : S.IsDisorientedValue V₀ V₁ Φ) (h' : S'.IsDisorientedValue V₁ V₂ Φ') :
    U.IsDisorientedValue V₀ V₂ (Φ ≫ Φ') := by
  obtain ⟨S₁, S₁', hS₁, hS₁', hhalves⟩ := hU
  obtain ⟨S₂, hS₂, hin⟩ := S₁.exists_movie_isotopicRelCollars
    (IsSliceAt.isGenericOver_of_drawing S₁.slice_zero V₀)
    (IsSliceAt.isGenericOver_of_drawing S₁.slice_one V₁)
  obtain ⟨S₂', hS₂', hin'⟩ := S₁'.exists_movie_isotopicRelCollars
    (IsSliceAt.isGenericOver_of_drawing S₁'.slice_zero V₁)
    (IsSliceAt.isGenericOver_of_drawing S₁'.slice_one V₂)
  obtain ⟨T, hT, hhalves'⟩ := HasHalves.exists_isotopic hhalves hS₂ hS₂'
  obtain ⟨K⟩ := hin.nonempty_movie V₀ V₁
  obtain ⟨K'⟩ := hin'.nonempty_movie V₁ V₂
  obtain ⟨ψ, hψ⟩ := disorientedKhovanov_functorial_proved.1 ⟨L₀, D₀, V₀⟩ ⟨L₁, D₁, V₁⟩ S₂ K
  obtain ⟨ψ', hψ'⟩ := disorientedKhovanov_functorial_proved.1 ⟨L₁, D₁, V₁⟩ ⟨L₂, D₂, V₂⟩ S₂' K'
  have key : ∀ a m m' b : ℝ, a = 0 → b = 1 → m' = m →
      ∀ (A : Movie T a V₀ m V₁) (B : Movie T m' V₁ b V₂),
        A.IsDisorientedMovieMap GaussianInt gaussianUnitI (isSquareZero _ _ D₀)
          (isSquareZero _ _ D₁) ψ →
        B.IsDisorientedMovieMap GaussianInt gaussianUnitI (isSquareZero _ _ D₁)
          (isSquareZero _ _ D₂) ψ' →
          ∃ M : Movie T 0 V₀ 1 V₂, M.IsDisorientedMovieMap GaussianInt gaussianUnitI
            (isSquareZero _ _ D₀) (isSquareZero _ _ D₂) (ψ ≫ ψ') := by
    rintro a m m' b rfl rfl rfl A B hA hB
    exact ⟨A.append B,
      (Movie.isDisorientedMovieMap_append_iff A B _ _ _).2 ⟨_, ψ, ψ', hA, hB, rfl⟩⟩
  obtain ⟨M, hM⟩ := key _ _ _ _ (by norm_num) (by norm_num) (by norm_num) _ _
    ((Movie.isDisorientedMovieMap_retime_iff K hhalves'.agreesRetimed_lower _ _ ψ).2 hψ)
    ((Movie.isDisorientedMovieMap_retime_iff K' hhalves'.agreesRetimed_upper _ _ ψ').2 hψ')
  refine ⟨T, M, _, hT, hM, ?_⟩
  rw [h.eq ⟨S₂, K, ψ, hS₁.trans hS₂.isIsotopicRelBoundary, hψ, rfl⟩,
    h'.eq ⟨S₂', K', ψ', hS₁'.trans hS₂'.isIsotopicRelBoundary, hψ', rfl⟩, Functor.map_comp]
  rfl

end IsDisorientedValue

end Canon.LinkCobordism

end
