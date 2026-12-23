import Canon.AlgebraicTopology.TQFT.OpenClosed.BModel.DBrane

open CategoryTheory Opposite Bundle
open scoped Manifold ContDiff

noncomputable section

universe u v w

/-- A D-brane label `a ∈ B₀` is recovered from the open-string interval `I_aa`, whose two ends it
labels: `a ↦ [0, 1]_{aa}` is injective on `B₀`. This is stated for the set of labels `B₀` alone,
not for a field theory on the cobordism category.
Catalogue: qt-def-d-brane-2. -/
theorem OpenClosedFieldTheory.interval_injective_dBrane {B₀ : Type v} :
    Function.Injective fun a : B₀ => (OpenClosedObject.interval a a : OpenClosedObject B₀) :=
  fun a b h => by
    simp only [OpenClosedObject.interval, OpenClosedObject.mk.injEq, heq_eq_eq, true_and] at h
    exact Option.some_injective _ (congrFun h.2 0)

/-- For D-brane labels `a, b ∈ B₀`, the open-string interval `[0, 1]_{ab}` has its end `0` coloured
by `a` and its end `1` coloured by `b`.
Catalogue: qt-def-d-brane-2. -/
theorem OpenClosedFieldTheory.colour_interval_dBrane {B₀ : Type v} (a b : B₀) :
    (OpenClosedObject.interval (S := B₀) a b).colourMinus = (fun _ => some a) ∧
      (OpenClosedObject.interval (S := B₀) a b).colourPlus = (fun _ => some b) :=
  ⟨rfl, rfl⟩

/-- Without D-brane labels there is no open sector: every object over an empty `B₀` is a
disjoint union of circles (no component is an interval).
Catalogue: qt-def-d-brane-2. -/
theorem OpenClosedFieldTheory.seq_eq_zero_of_isEmpty_dBrane {B₀ : Type v}
    [IsEmpty B₀] (x : OpenClosedObject B₀) (j : Fin x.length) : x.seq j = 0 := by
  rcases (by omega : x.seq j = 0 ∨ x.seq j = 1) with h | h
  · exact h
  · obtain ⟨c, -⟩ := Option.isSome_iff_exists.1 ((x.isSome_colourPlus j).2 h)
    exact (IsEmpty.false c).elim

/-- `(ℚ × ℚ, (x, y) ↦ x + y)`, the closed algebra of the two-point space-time. -/
abbrev prodClosed : ClosedStringAlgebra.{0} ℚ where
  carrier := ℚ × ℚ
  form := LinearMap.fst ℚ ℚ ℚ + LinearMap.snd ℚ ℚ ℚ
  isFrobeniusForm := ⟨inferInstance, fun I hI => (Submodule.eq_bot_iff I).2 fun x hx => by
    have h1 := hI _ (I.mul_mem_left (1, 0) hx)
    have h2 := hI _ (I.mul_mem_left (0, 1) hx)
    simp at h1 h2
    exact Prod.ext h1 h2⟩

/-- One boundary condition, `O = ℚ`, `θ = id`. -/
abbrev lineSector : OpenSectorAlgebra.{0} ℚ Unit where
  O _ _ := ℚ
  addCommGroup _ _ := inferInstance
  module _ _ := inferInstance
  mul _ _ _ := LinearMap.mul ℚ ℚ
  one _ := 1
  mul_assoc _ _ _ _ x y z := by simp [mul_assoc]
  one_mul _ _ x := by simp
  mul_one _ _ x := by simp
  trace _ := LinearMap.id
  finite _ := inferInstance
  nondegenerate _ := ⟨fun x hx => by simpa using hx 1, fun y hy => by simpa using hy 1⟩

/-- `ι = fst`, `ι^ = inl`: the boundary condition with `W = (ℚ, 0)` over the two points. -/
def fstTransition : OpenClosedTransition prodClosed lineSector where
  closedToOpen _ := LinearMap.fst ℚ ℚ ℚ
  openToClosed _ := LinearMap.inl ℚ ℚ ℚ
  map_mul _ _ _ := by simp
  map_one _ := by simp
  central _ _ _ _ := by simp [mul_comm]
  adjoint _ ψ φ := by simp

/-- `p ∈ supp(a)` iff some `ψ ∈ O_aa` has annihilator `{φ : ι_a(φ) ψ = 0}` inside `p`.
Catalogue: qt-def-support-of-a-sheaf-vector-bundle. -/
theorem OpenClosedTransition.mem_support_iff {K : Type w} [Field K] {B₀ : Type v}
    {C : ClosedStringAlgebra.{u} K} {A : OpenSectorAlgebra.{u} K B₀}
    (T : OpenClosedTransition C A) (a : B₀) (p : PrimeSpectrum C.carrier) :
    p ∈ T.support a ↔
      ∃ ψ : A.O a a, ∀ φ : C.carrier, A.mul a a a (T.closedToOpen a φ) ψ = 0 → φ ∈ p.asIdeal := by
  rw [OpenClosedTransition.support, Module.mem_support_iff_exists_annihilator]
  simp only [SetLike.le_def, Submodule.mem_annihilator_span_singleton]
  exact Iff.rfl

/-- A boundary condition living on the first point of `Spec (ℚ × ℚ)` has support exactly that
point: `p ∈ supp(a)` iff `p ∋ (0, 1)`, i.e. `p` is the kernel of the first projection.
Catalogue: qt-def-support-of-a-sheaf-vector-bundle. -/
theorem fstTransition_mem_support_iff (p : PrimeSpectrum (ℚ × ℚ)) :
    p ∈ fstTransition.support () ↔ ((0, 1) : ℚ × ℚ) ∈ p.asIdeal := by
  rw [OpenClosedTransition.mem_support_iff]
  constructor
  · rintro ⟨m, hm⟩
    exact hm (0, 1) (by
      simp only [fstTransition, lineSector, LinearMap.fst_apply, LinearMap.mul_apply', zero_mul])
  · intro h
    refine ⟨1, fun φ hφ => ?_⟩
    have h1 : φ.1 = 0 := by
      simpa only [fstTransition, lineSector, LinearMap.fst_apply, LinearMap.mul_apply', mul_one]
        using hφ
    have : φ * (0, 1) = φ := by
      change ((φ.1 * 0, φ.2 * 1) : ℚ × ℚ) = φ
      rw [mul_zero, mul_one, ← h1]
    rw [← this]
    exact p.asIdeal.mul_mem_left φ h

/-- `supp(a)` is empty exactly for the zero boundary condition, `1_a = 0`.
Catalogue: qt-def-support-of-a-sheaf-vector-bundle. -/
theorem OpenClosedTransition.support_eq_empty_iff {K : Type w} [Field K] {B₀ : Type v}
    {C : ClosedStringAlgebra.{u} K} {A : OpenSectorAlgebra.{u} K B₀}
    (T : OpenClosedTransition C A) (a : B₀) : T.support a = ∅ ↔ A.one a = 0 := by
  rw [OpenClosedTransition.support, Module.support_eq_empty_iff]
  constructor
  · intro h
    exact @Subsingleton.elim (A.O a a) h _ _
  · intro h
    refine ⟨fun x y => ?_⟩
    have hz : ∀ z : A.O a a, z = 0 := fun z => by
      rw [← A.one_mul a a z, h, map_zero, LinearMap.zero_apply]
    exact (hz x).trans (hz y).symm

/-- `ℝⁿ` as the open subset `⊤ ⊆ ℝⁿ`, diffeomorphic to `ℝⁿ`. -/
def topDiffeomorph (n : ℕ) :
    Diffeomorph (𝓡 n) (𝓡 n) (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
      (EuclideanSpace ℝ (Fin n)) ∞ where
  toFun := Subtype.val
  invFun x := ⟨x, TopologicalSpace.Opens.mem_top x⟩
  left_inv _ := rfl
  right_inv _ := rfl
  contMDiff_toFun := contMDiff_subtype_val
  contMDiff_invFun := (ContMDiff.subtypeVal_comp_iff _ _).1 contMDiff_id

/-- `ℝⁿ` itself as an object of the site `CartesianSpace`. -/
abbrev euclideanCart (n : ℕ) : CartesianSpace := ⟨n, ⊤, ⟨topDiffeomorph n⟩⟩

/-- The trivial line bundle `ℝⁿ × ℝ`. -/
abbrev trivialLine (n : ℕ) : SmoothVect where
  base := euclideanCart n
  model := ℝ
  normedAddCommGroup := inferInstance
  normedSpace := inferInstance
  finiteDimensional := inferInstance
  fiber := Bundle.Trivial (euclideanCart n).carrier ℝ
  addCommGroup _ := inferInstance
  module _ := inferInstance
  topologicalSpace _ := inferInstance
  totalSpaceTopology := inferInstance
  fiberBundle := inferInstance
  vectorBundle := inferInstance
  contMDiffVectorBundle := inferInstance

/-- The zero bundle `ℝⁿ × ℝ⁰`. -/
abbrev zeroBundle (n : ℕ) : SmoothVect where
  base := euclideanCart n
  model := EuclideanSpace ℝ (Fin 0)
  normedAddCommGroup := inferInstance
  normedSpace := inferInstance
  finiteDimensional := inferInstance
  fiber := Bundle.Trivial (euclideanCart n).carrier (EuclideanSpace ℝ (Fin 0))
  addCommGroup _ := inferInstance
  module _ := inferInstance
  topologicalSpace _ := inferInstance
  totalSpaceTopology := inferInstance
  fiberBundle := inferInstance
  vectorBundle := inferInstance
  contMDiffVectorBundle := inferInstance

/-- The origin of `ℝⁿ`, a point of the base of `trivialLine n` and `zeroBundle n`. -/
abbrev origin (n : ℕ) : (euclideanCart n).carrier := ⟨0, TopologicalSpace.Opens.mem_top _⟩

/-- `Vect` has non-invertible morphisms: the zero endomorphism of the trivial line bundle.
Catalogue: qt-con-stack-of-vector-bundles. -/
theorem SmoothVect.exists_zero_endomorphism :
    ∃ f : trivialLine 0 ⟶ trivialLine 0, ∀ x v, f.fiberMap x v = 0 :=
  ⟨⟨𝟙 _, fun _ => 0,
    (contMDiff_zeroSection (𝕜 := ℝ) (E := (trivialLine 0).fiber)).comp
      (contMDiff_proj (E := (trivialLine 0).fiber))⟩, fun _ _ => rfl⟩

/-- A fibrewise-zero endomorphism of the trivial line bundle is not a morphism of `Vect×`.
Catalogue: qt-con-stack-of-vector-bundles. -/
theorem SmoothVect.not_fiberwiseIso_of_fiberMap_eq_zero (f : trivialLine 0 ⟶ trivialLine 0)
    (hf : ∀ x v, f.fiberMap x v = 0) : ¬ SmoothVect.fiberwiseIso f := fun h => by
  have := (h (origin 0)).1 ((hf (origin 0) (1 : ℝ)).trans (hf (origin 0) (0 : ℝ)).symm)
  exact one_ne_zero (α := ℝ) this

/-- `Vect×` is fibred over all smooth maps, not only identities: the zero bundle over `ℝ¹` has a
`Vect×`-endomorphism covering the constant map at the origin.
Catalogue: qt-con-stack-of-vector-bundles. -/
theorem SmoothVect.exists_fiberwiseIso_const :
    ∃ f : zeroBundle 1 ⟶ zeroBundle 1,
      (∀ x, f.base x = origin 1) ∧ SmoothVect.fiberwiseIso f :=
  ⟨⟨ContMDiffMap.const (origin 1), fun _ => 0,
    (contMDiff_zeroSection (𝕜 := ℝ) (E := (zeroBundle 1).fiber)).comp contMDiff_const⟩,
    fun _ => rfl,
    fun _ => ⟨fun a b _ => Subsingleton.elim a b, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩⟩

/-- The trivial line bundle `ℝ² × ℝ → ℝ²` over the plane, an object of `Vect`: the underlying
bundle of the source's vector bundle with an endomorphism. (Grady–Pavlov, p. 61, pdf p. 61).
Catalogue: qt-con-stack-of-vector-bundles. -/
def trivialLinePlane : SmoothVect := trivialLine 2

/-- Fibrewise multiplication by `2` on the trivial line bundle over `ℝ²`, covering the identity:
a smooth bundle map `ℝ² × ℝ → ℝ² × ℝ`, `(x, v) ↦ (x, 2 v)`, the source's endomorphism. (Grady–Pavlov, p. 61, pdf p. 61).
Catalogue: qt-con-stack-of-vector-bundles. -/
def trivialLinePlaneDouble : SmoothVect.Hom trivialLinePlane trivialLinePlane where
  base := 𝟙 _
  fiberMap _ := (2 : ℝ) • LinearMap.id
  contMDiff_totalSpace p := by
    refine contMDiffAt_totalSpace.2 ⟨(contMDiff_proj _).contMDiffAt, ?_⟩
    have h : ContMDiffAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
        (fun q : TotalSpace ℝ (trivialLine 2).fiber =>
          (trivializationAt ℝ (trivialLine 2).fiber p.proj q).2) p :=
      (contMDiffAt_totalSpace.1 contMDiffAt_id).2
    exact ((contDiff_const_smul (2 : ℝ)).contMDiff.contMDiffAt).comp p h

/-- Fibrewise doubling is a morphism of `Vect×`: every fibre map is bijective.
Catalogue: qt-con-stack-of-vector-bundles. -/
theorem trivialLinePlaneDouble_fiberwiseIso :
    SmoothVect.fiberwiseIso
      (show trivialLinePlane ⟶ trivialLinePlane from trivialLinePlaneDouble) := fun _ => by
  change Function.Bijective fun v : ℝ => (2 : ℝ) • v
  exact ⟨fun a b h => by simpa using h, fun b => ⟨(2 : ℝ)⁻¹ • b, by simp⟩⟩

namespace CategoryTheory

variable (R : Type w) [CommRing R] {T : Type u} [Category.{v} T] [Preadditive T] [Linear R T]

/-- Morphisms of `T°` reverse those of `T`: `Hom_{T°}(a°, b°) ≃ Hom_T(b, a)`.
Catalogue: qt-def-linearly-opposite-category-t. -/
theorem LinearlyOpposite.nonempty_homEquiv (a b : T) :
    Nonempty ((LinearlyOpposite.mk R a ⟶ LinearlyOpposite.mk R b) ≃ (b ⟶ a)) :=
  ⟨InducedCategory.homEquiv.trans
    ((Functor.FullyFaithful.ofFullyFaithful (linearCoyoneda R T)).homEquiv.symm.trans
      (opEquiv (op a) (op b)))⟩

variable (T) in
/-- `T°` is equivalent to `Tᵒᵖ` (by `op a ↦ a°`).
Catalogue: qt-def-linearly-opposite-category-t. -/
theorem LinearlyOpposite.nonempty_equivalence : Nonempty (Tᵒᵖ ≌ LinearlyOpposite R T) := by
  let L := linearCoyoneda R T
  let hL := Functor.FullyFaithful.ofFullyFaithful L
  let G : Tᵒᵖ ⥤ LinearlyOpposite R T :=
    { obj a := LinearlyOpposite.mk R a.unop
      map f := InducedCategory.homMk (L.map f)
      map_id a := InducedCategory.hom_ext (L.map_id a)
      map_comp f g := InducedCategory.hom_ext (L.map_comp f g) }
  let hG : G.FullyFaithful :=
    { preimage f := hL.preimage f.hom
      map_preimage f := InducedCategory.hom_ext (hL.map_preimage f.hom)
      preimage_map f := hL.preimage_map f }
  have := hG.full
  have := hG.faithful
  have : G.EssSurj := ⟨fun X => ⟨op X, ⟨Iso.refl _⟩⟩⟩
  have : G.IsEquivalence := {}
  exact ⟨G.asEquivalence⟩

end CategoryTheory

