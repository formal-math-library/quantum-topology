import Canon.AlgebraicGeometry.Spectral.AffineLine.BialgebraSpectrum
import Canon.AlgebraicGeometry.Spectral.AffineLine.Sanity
import Canon.AlgebraicGeometry.Spectral.CartierDuality.Functor.Sanity
import Canon.Lemmas.ComplementaryLemmas.Spectral.FibreHomotopyTransitive
import Canon.Lemmas.ComplementaryLemmas.Spectral.TypeSpectrum
import Canon.Lemmas.ComplementaryLemmas.Spectral.TypeUnits
import Canon.Lemmas.ComplementaryLemmas.Spectral.UnderlyingFunctor

/-!
# Tests of the spectrum of a bialgebra
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory Simplicial SSet

namespace ComplementaryLemmas

/-! ### The underlying functor -/

section Underlying

variable {E : SSet.{u}}
  {r : E ⟶ nerve (AsSmall.{u} FinBasedSet.Skel) ⊗ nerve (AsSmall.{u} FinBasedSet.Skel)ᵒᵖ}
  {H : BialgebraObject r}

/-- The first tensor power of a bialgebra is its underlying algebra. -/
theorem TensorOfTuples.app_sec (T : TensorOfTuples (commAlgebraFamilyProj r)) :
    (H.sec ≫ T.toMap).app _ (finPointedOpVertex 1) = H.underlying := by
  have h : (pullback.fst _ _ : commAlgebras r ⟶ _).app _ H.underlying =
      H.sec.app _ (finPointedOpVertex 1) := by
    unfold BialgebraObject.underlying
    rw [← yonedaEquiv_comp, pullback.lift_fst, yonedaEquiv_const]
  have h' := congrArg (fun φ => φ.app _ H.underlying) T.restrict
  exact (congrArg (T.toMap.app _) h).symm.trans h'

/-- The spectrum of a bialgebra has the underlying functor `B ↦ Map(H, B)`: the spectrum of a
bialgebra lies over the spectrum of its underlying algebra. -/
theorem exists_isFiberHomotopyEquiv_spec [Quasicategory (commAlgebras r)] (S : H.SpecLift) :
    ∃ g, IsFiberHomotopyEquiv (underlyingFunctor S.proj) (spec r H.underlying) g := by
  obtain ⟨f, hf⟩ := exists_isFiberHomotopyEquiv_underlyingFunctor S.isEquiv
  have h := exists_isFiberHomotopyEquiv_mapsFrom (H.sec ≫ S.tensor.toMap)
  rw [TensorOfTuples.app_sec] at h
  obtain ⟨g, hg⟩ := h
  exact ⟨f ≫ g, isFiberHomotopyEquiv_trans (MorphismProperty.of_isPullback
    (P := leftHornInclusions.rlp) (isPullback_underlyingFunctor S.proj) S.isCMonValued.1)
    (leftFibrations_corepresented _) hf hg⟩

/-- The spectrum of a bialgebra is a corepresentable functor. -/
theorem isCorepresentable_proj [Quasicategory (commAlgebras r)] (S : H.SpecLift) :
    IsCorepresentable S.proj :=
  ⟨_, exists_isFiberHomotopyEquiv_spec S⟩

variable {u : {a : (commAlgebras r) _⦋0⦌ // IsHomInitial _ a}}

/-- The free bialgebra on the unit is free as an algebra: maps from the unit to `B` are maps of
algebras from it to `B`. -/
theorem exists_isFiberHomotopyEquiv_affineLine [Quasicategory (commAlgebras r)]
    (S : FreeOnUnitBialgebra r u) (hA : leftFibrations (affineLine r u)) :
    ∃ g, IsFiberHomotopyEquiv (underlyingFunctor (affineLine r u)) (spec r S.bialg.underlying)
      g := by
  obtain ⟨f, hf⟩ := exists_isFiberHomotopyEquiv_underlyingFunctor S.isFree
  obtain ⟨g, hg⟩ := exists_isFiberHomotopyEquiv_spec S.spectrum
  exact ⟨f ≫ g, isFiberHomotopyEquiv_trans (MorphismProperty.of_isPullback
    (P := leftHornInclusions.rlp) (isPullback_underlyingFunctor _) hA)
    (leftFibrations_corepresented _) hf hg⟩

/-- The free bialgebra on the unit has a generator, a map to it from the unit. -/
theorem exists_generator [Quasicategory (commAlgebras r)] (S : FreeOnUnitBialgebra r u) :
    ∃ s : Δ[0] ⟶ underlyingSpace (affineLine r u),
      s ≫ underlyingFunctor (affineLine r u) = const S.bialg.underlying := by
  obtain ⟨f, -, f', hf', -⟩ := exists_isFiberHomotopyEquiv_underlyingFunctor S.isFree
  obtain ⟨g, -, g', hg', -⟩ := exists_isFiberHomotopyEquiv_spec S.spectrum
  exact ⟨idPoint _ _ ≫ g' ≫ f', by
    rw [Category.assoc, Category.assoc, hf', hg']
    exact idPoint_corepresented _ _⟩

end Underlying

/-! ### The terminal symmetric monoidal ∞-category -/

namespace BialgebraSpectrumSanity

open AffineLineSanity

/-- The edges of a terminal simplicial set are invertible. -/
theorem isInvertibleEdge_of_isTerminal {X : SSet.{u}} (hX : IsTerminal X) {x y : X _⦋0⦌}
    (e : Edge x y) : InfinityCat.IsInvertibleEdge e := by
  have h (n : ℕ) (a b : X _⦋n⦌) : a = b :=
    yonedaEquiv.symm.injective (hX.hom_ext _ _)
  obtain rfl := h 0 x y
  obtain rfl : e = Edge.id x := Edge.ext (h 1 _ _)
  exact ⟨Edge.id x, Edge.id x, ⟨Edge.CompStruct.idCompId x⟩, ⟨Edge.CompStruct.idCompId x⟩⟩

/-- The tensor product of the terminal symmetric monoidal ∞-category. -/
def terminalTensor : TensorOfTuples (commAlgebraFamilyProj (𝟙 (nerve (AsSmall.{u} FinBasedSet.Skel) ⊗
    nerve (AsSmall.{u} FinBasedSet.Skel)ᵒᵖ))) where
  toMap := isTerminalCommAlgebras.from _
  restrict := isTerminalCommAlgebras.hom_ext _ _
  isInvertible _ _ _ _ := isInvertibleEdge_of_isTerminal isTerminalCommAlgebras _

/-- An isomorphism over the base is an equivalence over the base. -/
theorem isFiberHomotopyEquiv_of_isIso {Q T T' : SSet.{u}} (π : T ⟶ Q) (π' : T' ⟶ Q) (f : T ⟶ T')
    [IsIso f] (hf : f ≫ π' = π) : IsFiberHomotopyEquiv π π' f :=
  ⟨hf, inv f, by rw [← hf, IsIso.inv_hom_id_assoc],
    by rw [IsIso.hom_inv_id]; exact ⟨RelativeMorphism.Homotopy.refl _, rfl⟩,
    by rw [IsIso.inv_hom_id]; exact ⟨RelativeMorphism.Homotopy.refl _, rfl⟩⟩

/-- The twisted diagonal of a terminal simplicial set is an isomorphism. -/
theorem isIso_twistedDiagonal {Q : SSet.{u}} (hQ : IsTerminal Q) : IsIso (twistedDiagonal Q) := by
  have h1 : IsTerminal (edgewiseSubdivision.obj Q) := by
    unfold edgewiseSubdivision
    exact hQ.isTerminalObj _ Q
  have h2 : IsTerminal (Q.op ⊗ Q) :=
    (isTerminalTensorUnit (C := SSet.{u})).ofIso ((λ_ _).symm ≪≫
      (isTerminalTensorUnit.uniqueUpToIso (hQ.isTerminalObj opFunctor Q) ⊗ᵢ
        isTerminalTensorUnit.uniqueUpToIso hQ))
  exact isIso_of_isTerminal h1 h2 _

/-- Over the terminal simplicial set, `(B, ⟨n⟩) ↦ Map(M⟨n⟩, B)` has only one value, a point. -/
theorem isIso_mapsFrom {Q : SSet.{u}} (hQ : IsTerminal Q)
    (M : nerve (AsSmall.{u} FinBasedSet.Skel)ᵒᵖ ⟶ Q) : IsIso (mapsFrom M) := by
  have := isIso_twistedDiagonal hQ
  unfold mapsFrom
  infer_instance

/-- The spectrum of the bialgebra of the terminal symmetric monoidal ∞-category is the functor
whose only value is the trivial commutative monoid. -/
def terminalSpectrum : terminalBialgebra.{u}.SpecLift where
  tensor := terminalTensor
  total := _
  proj := mapsFrom (terminalBialgebra.sec ≫ terminalTensor.toMap)
  isCMonValued := by
    have := isIso_mapsFrom isTerminalCommAlgebras (terminalBialgebra.sec ≫ terminalTensor.{u}.toMap)
    exact isCMonValued_of_isIso _
  comparison := 𝟙 _
  isEquiv := isFiberHomotopyEquiv_of_isIso _ _ _ (Category.id_comp _)

/-- Over the terminal symmetric monoidal ∞-category, the affine line is the functor whose only
value is the trivial commutative monoid. -/
theorem isIso_affineLine_terminalUnit : IsIso (affineLine _ terminalUnit.{u}) := by
  have e : lift (const terminalUnit.{u}.1) (snd _ _) = 𝟙 (commAlgebras (𝟙 (nerve
      (AsSmall.{u} FinBasedSet.Skel) ⊗ nerve (AsSmall.{u} FinBasedSet.Skel)ᵒᵖ)) ⊗
      nerve (AsSmall.{u} FinBasedSet.Skel)) :=
    CartesianMonoidalCategory.hom_ext _ _ (isTerminalCommAlgebras.hom_ext _ _)
      (by rw [lift_snd, Category.id_comp])
  let s : commAlgebras _ ⊗ _ ⟶ affineLineTotal _ terminalUnit.{u} :=
    pullback.lift (MonoidalClosed.curry (snd _ _ ≫ commAlgebraEval _)) (𝟙 _) (by
      refine CartesianMonoidalCategory.hom_ext _ _
        (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) ?_
      · simp only [Category.assoc, lift_fst, curry_comp_evalAt, lift_snd_assoc, Category.id_comp]
        rw [e, Category.id_comp]
      · simp only [Category.assoc, lift_fst, lift_snd, curry_comp_evalAt, lift_snd_assoc,
          Category.id_comp]
      · rw [Category.id_comp]
        simp only [Category.assoc, lift_snd, ← MonoidalClosed.curry_natural_right,
          ← MonoidalClosed.curry_natural_left]
        simp only [whiskerLeft_snd_assoc, whiskerLeft_snd])
  have hs : s ≫ affineLine _ terminalUnit.{u} = 𝟙 _ := pullback.lift_snd _ _ _
  exact ⟨s, affineLineTotal_hom_ext _ _ (by rw [Category.assoc, hs, Category.comp_id,
    Category.id_comp]), hs⟩

/-- The free bialgebra on the unit of the terminal symmetric monoidal ∞-category. -/
def terminalUnitBialgebra : FreeOnUnitBialgebra _ terminalUnit.{u} where
  bialg := terminalBialgebra
  spectrum := terminalSpectrum
  comparison := affineLine _ terminalUnit ≫
    (@asIso _ _ _ _ terminalSpectrum.proj (isIso_mapsFrom isTerminalCommAlgebras _)).inv
  isFree := by
    have := isIso_affineLine_terminalUnit.{u}
    exact isFiberHomotopyEquiv_of_isIso _ _ _ (by
      rw [Category.assoc]
      exact (congrArg _ (Iso.inv_hom_id _)).trans (Category.comp_id _))

end BialgebraSpectrumSanity

/-! ### Commutative monoids -/

namespace TypeFamily

variable (M : Type) [CommMonoid M]

/-- The spectrum of a commutative monoid `M`, a coalgebra of the opposite of the category of types:
the functions to `M` with their product. -/
def spectrum : CoalgebraSpectrum (coalgebra M) where
  tensor := tensor
  total := _
  proj := mapsFrom ((coalgebra M).sec ≫ tensor.toMap)
  isCMonValued := isCMonValued_mapsFrom_coalgebra M
  comparison := 𝟙 _
  isEquiv := BialgebraSpectrumSanity.isFiberHomotopyEquiv_of_isIso _ _ _ (Category.id_comp _)

variable {M}

/-- The product of a spectrum comes from the comultiplication: if every function to `M` is invertible
in a spectrum of `M`, then `M` is a group. -/
theorem isUnit_of_coalgebraSpectrum (S : CoalgebraSpectrum (coalgebra M))
    (h : ∀ v : S.total _⦋0⦌, (S.proj ≫ snd _ _).app _ v = finPointedVertex 1 →
      IsInvertibleVertex S.proj v) (m : M) : IsUnit m :=
  isUnit_of_forall_isInvertibleVertex S.isEquiv h m

/-- The spectrum of a commutative group takes values in commutative groups. -/
theorem isInvertibleVertex_spectrum {G : Type} [CommGroup G] {v : (spectrum G).total _⦋0⦌}
    (hv : ((spectrum G).proj ≫ snd _ _).app _ v = finPointedVertex 1) :
    IsInvertibleVertex (spectrum G).proj v :=
  isInvertibleVertex_of_forall_isUnit Group.isUnit hv

/-- The spectrum of the numbers `0` and `1` with their product does not. -/
theorem exists_not_isInvertibleVertex_spectrum : ∃ v : (spectrum (ZMod 2)).total _⦋0⦌,
    ((spectrum (ZMod 2)).proj ≫ snd _ _).app _ v = finPointedVertex 1 ∧
      ¬ IsInvertibleVertex (spectrum (ZMod 2)).proj v := by
  by_contra! h
  exact not_isUnit_zero (isUnit_of_coalgebraSpectrum _ h 0)

end TypeFamily

end ComplementaryLemmas

end
