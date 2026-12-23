import Canon.LanglandsSatake.DeltaSystem.Sanity
import Canon.LanglandsStatement.Satake.ConvolutionStructure
import Canon.LanglandsStatement.Satake.ConvolutionStructure.Monoidal.Sanity
import Canon.LanglandsStatement.Satake.IntersectionCohomology.Sanity
import Canon.LanglandsStatement.Satake.SatakeCategory.Sanity
import Canon.Lemmas.LanglandsSatake.GLTwoCentralPoint
import Canon.Lemmas.LanglandsSatake.TrivialReductive
import Canon.Lemmas.LanglandsStatement.PointInfinitePower
import Canon.Lemmas.LanglandsStatement.Satake.ConvolutionMembers
import Canon.Lemmas.LanglandsStatement.Satake.ConvolutionPairings
import Canon.Lemmas.LanglandsStatement.Satake.IntersectionCohomologySystemSimple
import Canon.Lemmas.LanglandsStatement.Satake.SystemBiproducts
import Canon.Lemmas.SatakeTheory.ConvolutionNotions.AssociatorUnique
import Canon.Lemmas.SatakeTheory.ConvolutionNotions.CentralConvolution
import Canon.Lemmas.SatakeTheory.ConvolutionNotions.ProductUnique
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.Convolution.GraphUniversal
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.Convolution.MonoidalWitness
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.Fibre.GraphRealisation
import Canon.Lemmas.SatakeTheory.SchubertNotions.AffineMaps

/-!
# Tests of intersection cohomology systems and of the convolution product

For the trivial group, realised by the empty family, the functions on all levels are the object
`IC_0`, an object that vanishes from some level on is not, the sum of two copies is a sum and is
not `IC_0`, and only large levels matter.  For a connected reductive group `IC_l` exists, is simple,
its members are nowhere zero on the orbit and constant along it, different `l` give different
objects and each simple object is one; for `GL₂` the sum of `IC_0` and `IC_(1,0)` is a sum but no
`IC_l`.  The empty sum and each `IC_l` with `l` dominant are sums; for the group of affine maps of
the line, which is not reductive, `IC_l` with `l = -1` is none.

For every connected reductive group, so for `GL₂`, the Satake category has a monoidal structure in
which the tensor product is convolution.  Then the product of two objects is at large levels the
convolution of their members, the unit is `IC_0`, as follows from the product, and `IC_c ⋆ IC_μ` is
`IC_(c + μ)` for central `c`: for a torus this is the multiplication table, and for `GL₂` it is the
twist by the determinant.  Two convolution products have isomorphic values, on objects and on maps,
and the same associativity constraint: the identity is monoidal.  The product of objects and the zero
product are not convolution.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  ClassicalLanglands DerivedGeometry LanglandsSatake
open scoped ZeroObject

namespace LanglandsStatement.Satake.ConvolutionStructureTests

attribute [local instance] MatrixRealisation.smooth_latticeAmbient

section General

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  (ρ : MatrixRealisation k H) (P : HopfAlgebra.BorelTorus k H X)

/-- A zero object is the empty sum. -/
theorem isSum_of_isZero {A : ρ.SatakeCategory P} (hA : IsZero A) :
    ρ.IsSumOfIntersectionCohomology P A :=
  ⟨0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
    { pt := A, π := fun i => i.elim0, ι := fun i => i.elim0, ι_π := fun i => i.elim0 }, rfl,
    ⟨{ isLimit :=
        { lift := fun _ => hA.from_ _
          fac := fun _ ⟨i⟩ => i.elim0
          uniq := fun _ _ _ => hA.eq_of_tgt _ _ }
       isColimit :=
        { desc := fun _ => hA.to_ _
          fac := fun _ ⟨i⟩ => i.elim0
          uniq := fun _ _ _ => hA.eq_of_src _ _ } }⟩⟩

/-- An object `IC_l` with `l` dominant is a sum. -/
theorem isSum_of_system {l : X →+ ℤ} (hl : P.IsDominant l) {A : ρ.SatakeCategory P}
    (hA : ρ.IsIntersectionCohomologySystem P l A) : ρ.IsSumOfIntersectionCohomology P A :=
  ⟨1, fun _ => l, fun _ => A, fun _ => ⟨hl, hA⟩,
    { pt := A, π := fun _ => 𝟙 A, ι := fun _ => 𝟙 A
      ι_π := fun i j => by simp [Subsingleton.elim i j] }, rfl,
    ⟨{ isLimit :=
        { lift := fun s => s.π.app ⟨0⟩
          fac := fun s ⟨i⟩ => by obtain rfl := Subsingleton.elim i 0; simp
          uniq := fun s f hf => (Category.comp_id f).symm.trans (hf ⟨0⟩) }
       isColimit :=
        { desc := fun s => s.ι.app ⟨0⟩
          fac := fun s ⟨i⟩ => by obtain rfl := Subsingleton.elim i 0; simp
          uniq := fun s f hf => (Category.id_comp f).symm.trans (hf ⟨0⟩) } }⟩⟩

/-- Each finite biproduct of objects `IC_l` with `l` dominant is a sum. -/
theorem isSum_biproduct {r : ℕ} {l : Fin r → X →+ ℤ} {B : Fin r → ρ.SatakeCategory P}
    [HasBiproduct B]
    (hB : ∀ i, P.IsDominant (l i) ∧ ρ.IsIntersectionCohomologySystem P (l i) (B i)) :
    ρ.IsSumOfIntersectionCohomology P (⨁ B) :=
  ⟨r, l, B, hB, biproduct.bicone B, rfl, ⟨biproduct.isBilimit B⟩⟩

/-- An object whose members vanish from some level on is the zero object. -/
theorem isZero_of_eventually_isZero (A : ρ.SatakeCategory P) (m : ℕ)
    (h : ∀ n, m ≤ n → IsZero (StableSystem.obj A.obj n)) : IsZero A := by
  refine (IsZero.iff_id_eq_zero A).2 (InducedCategory.Hom.ext ?_)
  change StableSystem.Hom.id k A.obj = StableSystem.Hom.mk 0
  exact StableSystem.Hom.mk_eq_mk.2 ⟨m, fun n hn => (h n hn).eq_of_src _ _⟩

/-- The members of isomorphic objects are isomorphic from some level on. -/
theorem eventually_nonempty_iso {A B : ρ.SatakeCategory P} (i : A ≅ B) :
    ∃ m, ∀ n, m ≤ n → Nonempty (StableSystem.obj A.obj n ≅ StableSystem.obj B.obj n) := by
  obtain ⟨f, hf⟩ := StableSystem.Hom.mk_surjective i.hom.hom
  obtain ⟨g, hg⟩ := StableSystem.Hom.mk_surjective i.inv.hom
  obtain ⟨m₁, h₁⟩ := StableSystem.Hom.mk_eq_mk.1
    (show StableSystem.Hom.mk (StableSystem.compFamily f g) = StableSystem.Hom.id k A.obj from
      (StableSystem.Hom.comp_mk f g).symm.trans ((congrArg₂ StableSystem.Hom.comp hf hg).trans
        (congrArg InducedCategory.Hom.hom i.hom_inv_id)))
  obtain ⟨m₂, h₂⟩ := StableSystem.Hom.mk_eq_mk.1
    (show StableSystem.Hom.mk (StableSystem.compFamily g f) = StableSystem.Hom.id k B.obj from
      (StableSystem.Hom.comp_mk g f).symm.trans ((congrArg₂ StableSystem.Hom.comp hg hf).trans
        (congrArg InducedCategory.Hom.hom i.inv_hom_id)))
  exact ⟨max m₁ m₂, fun n hn => ⟨⟨f.1 n, g.1 n, h₁ n ((le_max_left _ _).trans hn),
    h₂ n ((le_max_right _ _).trans hn)⟩⟩⟩

/-- A convolution product is the tensor product. -/
theorem eq_tensor_of_isConvolutionProduct [MonoidalCategory (ρ.SatakeCategory P)]
    {T : ρ.SatakeCategory P → ρ.SatakeCategory P → ρ.SatakeCategory P}
    (h : ρ.IsConvolutionProduct P T) (A B : ρ.SatakeCategory P) : T A B = A ⊗ B :=
  h.2 A B

/-- A product that takes two copies of the unit to zero is not convolution. -/
theorem not_isConvolutionProduct_of_isZero [MonoidalCategory (ρ.SatakeCategory P)]
    {T : ρ.SatakeCategory P → ρ.SatakeCategory P → ρ.SatakeCategory P}
    (h : IsZero (T (𝟙_ _) (𝟙_ _))) : ¬ ρ.IsConvolutionProduct P T := fun hT =>
  DeltaSystemTests.not_isZero_system ρ P hT.exists_isConvolutionPairing.2.1
    (IsZero.of_iso (hT.2 _ _ ▸ h) (λ_ (𝟙_ (ρ.SatakeCategory P))).symm)

/-- The product of objects is not convolution: its unit is the zero object. -/
theorem not_isConvolutionProduct_prod [CartesianMonoidalCategory (ρ.SatakeCategory P)] :
    ¬ ρ.IsConvolutionProduct P fun A B => A ⊗ B := fun h =>
  DeltaSystemTests.not_isZero_system ρ P h.exists_isConvolutionPairing.2.1
    ((IsZero.iff_id_eq_zero _).2 (CartesianMonoidalCategory.isTerminalTensorUnit.hom_ext _ _))

/-- At large levels a convolution product of two objects is the convolution of their members. -/
theorem nonempty_iso_convolution [MonoidalCategory (ρ.SatakeCategory P)]
    {T : ρ.SatakeCategory P → ρ.SatakeCategory P → ρ.SatakeCategory P}
    (h : ρ.IsConvolutionProduct P T) (A B : ρ.SatakeCategory P) :
    letI := fun n => HasDerivedCategory.standard
      (SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient n k)))
    ∃ n₀, ∀ a b, n₀ ≤ a → a + n₀ ≤ b → Nonempty
      ((DerivedCategory.singleFunctor _ 0).obj (StableSystem.obj (T A B).obj b) ≅
        ((convolution ρ a b).obj (StableSystem.obj A.obj b)).obj (StableSystem.obj B.obj a)) := by
  let := fun n => HasDerivedCategory.standard
    (SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient n k)))
  obtain ⟨e, he⟩ := h.hasConvolutionMembers
  obtain ⟨n₀, hn⟩ := he A B
  refine ⟨n₀, fun a b ha hb => ?_⟩
  have := hn a b ha hb
  rw [h.2]
  exact ⟨asIso (e A B a b)⟩

/-- Two convolution products, in two monoidal structures, have isomorphic values. -/
theorem nonempty_iso_of_isConvolutionProduct (M M' : MonoidalCategory (ρ.SatakeCategory P))
    {T T' : ρ.SatakeCategory P → ρ.SatakeCategory P → ρ.SatakeCategory P}
    (h : letI := M; ρ.IsConvolutionProduct P T) (h' : letI := M'; ρ.IsConvolutionProduct P T')
    (A B : ρ.SatakeCategory P) : Nonempty (T A B ≅ T' A B) := by
  obtain ⟨hT, -, ψ, hψ⟩ :=
    MatrixRealisation.IsConvolutionProduct.exists_isConvolutionPairing (M := M) h
  obtain ⟨hT', -, ψ', hψ'⟩ :=
    MatrixRealisation.IsConvolutionProduct.exists_isConvolutionPairing (M := M') h'
  rw [hT, hT']
  exact SatakeTheory.nonempty_tensorObj_iso M M' hψ hψ' A B

/-- **The product of maps is that of convolution.**  The products of two maps in two convolution
products correspond under isomorphisms of the products of objects. -/
theorem exists_iso_tensorHom (M M' : MonoidalCategory (ρ.SatakeCategory P))
    {T T' : ρ.SatakeCategory P → ρ.SatakeCategory P → ρ.SatakeCategory P}
    (h : letI := M; ρ.IsConvolutionProduct P T) (h' : letI := M'; ρ.IsConvolutionProduct P T')
    {A A' B B' : ρ.SatakeCategory P} (f : A ⟶ A') (g : B ⟶ B') :
    ∃ (i : M.tensorObj A B ≅ M'.tensorObj A B) (j : M.tensorObj A' B' ≅ M'.tensorObj A' B'),
      M.tensorHom f g ≫ j.hom = i.hom ≫ M'.tensorHom f g := by
  obtain ⟨-, -, ψ, hψ⟩ :=
    MatrixRealisation.IsConvolutionProduct.exists_isConvolutionPairing (M := M) h
  obtain ⟨-, -, ψ', hψ'⟩ :=
    MatrixRealisation.IsConvolutionProduct.exists_isConvolutionPairing (M := M') h'
  obtain ⟨n₁, h₁⟩ := SatakeTheory.exists_comparison_tensorObj M M' hψ hψ' A B
  obtain ⟨n₂, h₂⟩ := SatakeTheory.exists_comparison_tensorObj M M' hψ hψ' A' B'
  obtain ⟨n₃, h₃⟩ := SatakeTheory.exists_comp_tensorHom_eq M M' hψ hψ' f g
  let n := n₁ + n₂ + n₃
  obtain ⟨hS, hT, u, _, hu, -⟩ := h₁ 0 n (n + n) (by omega) (by omega)
  obtain ⟨hS', hT', v, _, hv, -⟩ := h₂ 0 n (n + n) (by omega) (by omega)
  exact ⟨asIso u, asIso v,
    (h₃ 0 n (n + n) (by omega) (by omega) hS hS' hT hT' u v hu hv).symm⟩

/-- **The associativity constraint is that of the threefold product.**  A convolution product has
classes to the products of the lifts, and for a connected reductive group the constraint is the only
map along which their composites for the two bracketings agree. -/
theorem exists_classesDetermineAssociator [ConnectedSpace (PrimeSpectrum H)]
    (hG : HopfAlgebra.IsReductive k H) [M : MonoidalCategory (ρ.SatakeCategory P)]
    {T : ρ.SatakeCategory P → ρ.SatakeCategory P → ρ.SatakeCategory P}
    (h : ρ.IsConvolutionProduct P T) :
    ∃ ψ, IsConvolutionPairing ρ P ψ ∧
      ConvolutionMonoidalTests.ClassesDetermineAssociator ρ P M ψ :=
  let ⟨_, _, ψ, hψ⟩ := h.exists_isConvolutionPairing
  ⟨ψ, hψ, SatakeTheory.isAssociatedPairings_iff_eq_associator hG hψ⟩

end General

section Reductive

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
  (ρ : MatrixRealisation k H) (P : HopfAlgebra.BorelTorus k H X) {l m : X →+ ℤ}
  {A B : ρ.SatakeCategory P}

include hG

/-- For `l` dominant an object `IC_l` exists and is simple. -/
theorem exists_system_simple (hl : P.IsDominant l) :
    ∃ A, ρ.IsIntersectionCohomologySystem P l A ∧ Simple A :=
  have ⟨A, hA⟩ := MatrixRealisation.exists_isIntersectionCohomologySystem hG P ρ hl
  ⟨A, hA, MatrixRealisation.simple_intersectionCohomologySystem hG P ρ hl hA⟩

/-- Objects `IC_l` and `IC_m` are isomorphic exactly when `l = m`. -/
theorem system_iso_iff (hl : P.IsDominant l) (hm : P.IsDominant m)
    (hA : ρ.IsIntersectionCohomologySystem P l A)
    (hB : ρ.IsIntersectionCohomologySystem P m B) : Nonempty (A ≅ B) ↔ l = m :=
  MatrixRealisation.nonempty_iso_intersectionCohomologySystem_iff hG P ρ hl hm hA hB

/-- A simple object is some `IC_ν`. -/
theorem system_of_simple [Simple A] :
    ∃ ν, P.IsDominant ν ∧ ρ.IsIntersectionCohomologySystem P ν A :=
  MatrixRealisation.exists_isIntersectionCohomologySystem_of_simple hG P ρ A

/-- From some level on the members of `IC_l` are zero near no point of the orbit and are
equivariant for the jets, so constant along the orbit. -/
theorem system_members (hl : P.IsDominant l) (hA : ρ.IsIntersectionCohomologySystem P l A) :
    ∃ a, ∀ n, a ≤ n →
      (∀ x ∈ ρ.schubertCell P n l, ∀ V : (ρ.latticeAmbient n k).left.Opens, x ∈ V →
        ¬ IsZeroOn (StableSystem.obj A.obj n) V) ∧
      IsInvariantAlong (ρ.ambientAction n) (ρ.ambientProjection n (JetAlgebra k H (2 * n)))
        (StableSystem.obj A.obj n) := by
  obtain ⟨a, ha⟩ := hA
  exact ⟨a, fun n hn =>
    ⟨fun _ hx _ hV => IntersectionCohomologyTests.not_isZeroOn hG ρ P hl (ha n hn) hx hV,
      MatrixRealisation.IsIntersectionCohomology.isInvariantAlong hG P ρ hl (ha n hn)⟩⟩

/-- A sum of two objects `IC_l` is not simple, so no `IC_ν`. -/
theorem biproduct_not_system {l : Fin 2 → X →+ ℤ} {B : Fin 2 → ρ.SatakeCategory P}
    [HasBiproduct B] {ν : X →+ ℤ} (hν : P.IsDominant ν)
    (hB : ∀ i, P.IsDominant (l i) ∧ ρ.IsIntersectionCohomologySystem P (l i) (B i)) :
    ¬ ρ.IsIntersectionCohomologySystem P ν (⨁ B) := by
  intro h
  have := MatrixRealisation.simple_intersectionCohomologySystem hG P ρ hν h
  have h0 := MatrixRealisation.simple_intersectionCohomologySystem hG P ρ (hB 0).1 (hB 0).2
  have h1 := MatrixRealisation.simple_intersectionCohomologySystem hG P ρ (hB 1).1 (hB 1).2
  have : IsIso (biproduct.ι B 0) := isIso_of_mono_of_nonzero fun hz =>
    Simple.not_isZero (B 0) ((IsZero.iff_id_eq_zero _).2
      (by rw [← biproduct.ι_π_self B 0, hz, zero_comp]))
  exact Simple.not_isZero (B 1) ((IsZero.iff_id_eq_zero _).2 (by
    rw [← biproduct.ι_π_self B 1,
      (cancel_epi (biproduct.ι B 0)).1
        ((biproduct.ι_π_ne B (show (0 : Fin 2) ≠ 1 by decide)).trans comp_zero.symm),
      comp_zero]))

/-- **The Satake category is monoidal by convolution.** -/
theorem exists_isConvolutionProduct : ∃ M : MonoidalCategory (ρ.SatakeCategory P),
    letI := M; ρ.IsConvolutionProduct P fun A B => A ⊗ B := by
  have := fun n => ρ.preservesFiniteLimits_pushforward_ambientInclusion (k := k) n
  have := fun n => ρ.preservesFiniteColimits_pushforward_ambientInclusion (k := k) n
  choose d γ hγ using fun n => ρ.exists_isFundamentalClass_ambientInclusion (k := k) n
  obtain ⟨U⟩ := SatakePackage.SatakeTheory.nonempty_universal_graph hG ρ P
    SatakePackage.SatakeTheory.isPentagon_smoothAssociatorSystem
  obtain ⟨one, hone, hdelta, ⟨β⟩⟩ := SatakePackage.SatakeTheory.exists_delta_unit hG U
  obtain ⟨step, hnat, -⟩ := SatakePackage.SatakeTheory.exists_hasNormalisedStep_graph hγ β
    (SatakePackage.SatakeTheory.hasGraphStep hone hG U hdelta hγ)
  exact ⟨_, (SatakePackage.SatakeTheory.convolution_clauses hG U one hone β step hnat hdelta).2.1⟩

/-- **The unit follows from the product.**  If the tensor product has the classes of convolution,
the unit is the delta module at the base point. -/
theorem isDeltaAtBasePoint_tensorUnit (M : MonoidalCategory (ρ.SatakeCategory P)) {ψ}
    (hψ : letI := M; IsConvolutionPairing ρ P ψ) : IsDeltaAtBasePoint ρ P M.tensorUnit := by
  obtain ⟨M₀, h₀⟩ := exists_isConvolutionProduct hG ρ P
  obtain ⟨-, hδ, ψ₀, hψ₀⟩ :=
    MatrixRealisation.IsConvolutionProduct.exists_isConvolutionPairing (M := M₀) h₀
  obtain ⟨i⟩ := SatakeTheory.nonempty_tensorObj_iso M₀ M hψ₀ hψ M.tensorUnit M₀.tensorUnit
  exact DeltaSystemTests.isDeltaAtBasePoint_of_iso ρ P
    ((M.leftUnitor M₀.tensorUnit).symm ≪≫ i.symm ≪≫ M₀.rightUnitor M.tensorUnit) hδ

/-- **The associativity constraint is that of convolution.**  If the tensor products of two monoidal
structures are convolution products they correspond, with their associativity constraints. -/
theorem productsCorrespond (M M' : MonoidalCategory (ρ.SatakeCategory P))
    {T T' : ρ.SatakeCategory P → ρ.SatakeCategory P → ρ.SatakeCategory P}
    (h : letI := M; ρ.IsConvolutionProduct P T) (h' : letI := M'; ρ.IsConvolutionProduct P T') :
    ConvolutionMonoidalTests.ProductsCorrespond M M' := by
  obtain ⟨-, -, ψ, hψ⟩ :=
    MatrixRealisation.IsConvolutionProduct.exists_isConvolutionPairing (M := M) h
  obtain ⟨-, -, ψ', hψ'⟩ :=
    MatrixRealisation.IsConvolutionProduct.exists_isConvolutionPairing (M := M') h'
  exact SatakePackage.LanglandsSatake.exists_comparison_of_isConvolutionPairing hG hψ hψ'

/-- **Convolution is unique.**  If the tensor products of two monoidal structures are convolution
products and the Satake category is semisimple, the identity is a monoidal functor between them. -/
theorem identityIsMonoidal [IsSemisimpleCategory (ρ.SatakeCategory P)]
    (M M' : MonoidalCategory (ρ.SatakeCategory P))
    {T T' : ρ.SatakeCategory P → ρ.SatakeCategory P → ρ.SatakeCategory P}
    (h : letI := M; ρ.IsConvolutionProduct P T) (h' : letI := M'; ρ.IsConvolutionProduct P T') :
    ConvolutionMonoidalTests.IdentityIsMonoidal M M' := by
  obtain ⟨-, hM, ψ, hψ⟩ :=
    MatrixRealisation.IsConvolutionProduct.exists_isConvolutionPairing (M := M) h
  obtain ⟨-, -, ψ', hψ'⟩ :=
    MatrixRealisation.IsConvolutionProduct.exists_isConvolutionPairing (M := M') h'
  exact SatakePackage.LanglandsSatake.nonempty_monoidal_id hG hM hψ hψ'

section Convolution

variable [MonoidalCategory (ρ.SatakeCategory P)]
  {T : ρ.SatakeCategory P → ρ.SatakeCategory P → ρ.SatakeCategory P}
  (h : ρ.IsConvolutionProduct P T)

include h

/-- The unit of convolution is `IC_0`. -/
theorem unit_isIntersectionCohomologySystem :
    ρ.IsIntersectionCohomologySystem P 0 (𝟙_ (ρ.SatakeCategory P)) :=
  isIntersectionCohomologySystem_of_isDeltaAtBasePoint hG P ρ
    h.exists_isConvolutionPairing.2.1

/-- **Convolution with a central module.**  For `c` orthogonal to the roots `IC_c ⋆ IC_μ` is
`IC_(c + μ)`. -/
theorem convolution_central {c μ : X →+ ℤ} (hc : ∀ α ∈ P.positiveRoots, c α = 0)
    (hμ : P.IsDominant μ) (hA : ρ.IsIntersectionCohomologySystem P c A)
    (hB : ρ.IsIntersectionCohomologySystem P μ B) :
    ρ.IsIntersectionCohomologySystem P (c + μ) (T A B) := by
  let := fun n => HasDerivedCategory.standard
    (SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient n k)))
  obtain ⟨n₀, h₀⟩ := nonempty_iso_convolution ρ P h A B
  obtain ⟨m₁, h₁⟩ := hA
  obtain ⟨m₂, h₂⟩ := hB
  obtain ⟨N, hN⟩ := ρ.exists_isBounded (P.loopPoint c)
  refine ⟨(n₀ + m₂) + (n₀ + m₁ + N), fun n hn => ?_⟩
  obtain ⟨M, rfl⟩ : ∃ M, n = (n₀ + m₂) + M := ⟨n - (n₀ + m₂), by omega⟩
  obtain ⟨i⟩ := h₀ (n₀ + m₂) (n₀ + m₂ + M) (by omega) (by omega)
  obtain ⟨C, hC, ⟨j⟩⟩ := SatakeTheory.exists_convolution_central_iso hG hc
    (hN.mono (by omega)) hμ (h₁ (n₀ + m₂ + M) (by omega)) (h₂ (n₀ + m₂) (by omega))
  exact ⟨hC.1, hC.2.of_iso ((DerivedCategory.singleFunctor _ 0).preimageIso (i ≪≫ j)).symm⟩

end Convolution

end Reductive

section GLTwo

open HopfAlgebra.GLTwoBorelTorus GLTwoSchubert

variable (k : Type) [Field k] [IsAlgClosed k] [CharZero k]

/-- For `GL₂` the sum of `IC_0` and the minuscule `IC_(1,0)`, which are not isomorphic, is a sum
and is no `IC_ν`. -/
theorem glTwo_sum_two :
    ∃ (A B₀ B₁ : (standard k).SatakeCategory (glTwo k)),
      (standard k).IsIntersectionCohomologySystem (glTwo k) 0 B₀ ∧
      (standard k).IsIntersectionCohomologySystem (glTwo k) (AddMonoidHom.fst ℤ ℤ) B₁ ∧
      IsEmpty (B₀ ≅ B₁) ∧ (standard k).IsSumOfIntersectionCohomology (glTwo k) A ∧
      ∀ ν, (glTwo k).IsDominant ν →
        ¬ (standard k).IsIntersectionCohomologySystem (glTwo k) ν A := by
  have := LanglandsSatake.connectedSpace_glTwo k
  have hG := LanglandsSatake.isReductive_glTwo k
  have hd : (glTwo k).IsDominant (AddMonoidHom.fst ℤ ℤ) :=
    IntersectionCohomologyTests.glTwo_isDominant_fst k
  have hd0 : (glTwo k).IsDominant 0 := (LanglandsSatake.glTwo_isDominant_iff k 0).2 le_rfl
  obtain ⟨B₀, h0, -⟩ := exists_system_simple hG (standard k) (glTwo k) hd0
  obtain ⟨B₁, h1, -⟩ := exists_system_simple hG (standard k) (glTwo k) hd
  have := (standard k).hasFiniteBiproducts_satakeCategory (glTwo k)
  have hB : ∀ i, (glTwo k).IsDominant (![0, AddMonoidHom.fst ℤ ℤ] i) ∧
      (standard k).IsIntersectionCohomologySystem (glTwo k)
        (![0, AddMonoidHom.fst ℤ ℤ] i) (![B₀, B₁] i) := by
    intro i
    fin_cases i
    exacts [⟨hd0, h0⟩, ⟨hd, h1⟩]
  refine ⟨⨁ ![B₀, B₁], B₀, B₁, h0, h1, ⟨fun e => ?_⟩, isSum_biproduct _ _ hB,
    fun ν hν => biproduct_not_system hG _ _ hν hB⟩
  simpa using DFunLike.congr_fun
    ((system_iso_iff hG (standard k) (glTwo k) hd0 hd h0 h1).1 ⟨e⟩) (1, 0)

/-- For `GL₂` the Satake category is monoidal by convolution, and convolution with `IC_(1,1)`, the
twist by the determinant, takes `IC_(1,0)` to `IC_(2,1)`. -/
theorem glTwo_exists_isConvolutionProduct :
    ∃ M : MonoidalCategory ((standard k).SatakeCategory (glTwo k)), letI := M;
      (standard k).IsConvolutionProduct (glTwo k) (fun A B => A ⊗ B) ∧
      ∃ A B : (standard k).SatakeCategory (glTwo k),
        (standard k).IsIntersectionCohomologySystem (glTwo k)
          (AddMonoidHom.fst ℤ ℤ + AddMonoidHom.snd ℤ ℤ) A ∧
        (standard k).IsIntersectionCohomologySystem (glTwo k) (AddMonoidHom.fst ℤ ℤ) B ∧
        (standard k).IsIntersectionCohomologySystem (glTwo k)
          (AddMonoidHom.fst ℤ ℤ + AddMonoidHom.snd ℤ ℤ + AddMonoidHom.fst ℤ ℤ) (A ⊗ B) := by
  have := LanglandsSatake.connectedSpace_glTwo k
  have hG := LanglandsSatake.isReductive_glTwo k
  have hc : ∀ α ∈ (glTwo k).positiveRoots,
      (AddMonoidHom.fst ℤ ℤ + AddMonoidHom.snd ℤ ℤ) α = 0 := fun α hα => by
    rw [positiveRoots_eq] at hα
    rw [Set.mem_singleton_iff.1 hα]
    rfl
  have hd := IntersectionCohomologyTests.glTwo_isDominant_fst k
  obtain ⟨M, hM⟩ := exists_isConvolutionProduct hG (standard k) (glTwo k)
  obtain ⟨A, hA, -⟩ := exists_system_simple hG (standard k) (glTwo k)
    (fun α hα => (hc α hα).ge)
  obtain ⟨B, hB, -⟩ := exists_system_simple hG (standard k) (glTwo k) hd
  exact ⟨M, hM, A, B, hA, hB, convolution_central hG (standard k) (glTwo k) hM hc hd hA hB⟩

end GLTwo

section TrivialGroup

open TrivialGroup TopologicalSpace IntersectionCohomologyTests

variable (k : Type u) [Field k] [IsAlgClosed k]

/-- Zero is dominant for the trivial group. -/
theorem isDominant_zero : (TrivialGroup.borelTorus k).IsDominant 0 :=
  fun _ _ => le_rfl

variable [CharZero k]

/-- The functions on all levels, as an object of the category of the trivial group. -/
def unitObject : (emptyRealisation k).SatakeCategory (TrivialGroup.borelTorus k) :=
  ⟨SatakeCategoryTests.structureSystem k, SatakeCategoryTests.structureSystem_mem k⟩

/-- For the trivial group the functions on all levels are `IC_0`, and so a sum. -/
theorem trivial_unit :
    (emptyRealisation k).IsIntersectionCohomologySystem (TrivialGroup.borelTorus k) 0
        (unitObject k) ∧
      (emptyRealisation k).IsSumOfIntersectionCohomology (TrivialGroup.borelTorus k)
        (unitObject k) :=
  have h : (emptyRealisation k).IsIntersectionCohomologySystem (TrivialGroup.borelTorus k) 0
      (unitObject k) := ⟨0, fun n _ => (trivial_isIntersectionCohomology k n).1⟩
  ⟨h, isSum_of_system _ _ (isDominant_zero k) h⟩

/-- For the trivial group two copies of `IC_0` make a sum that is neither zero nor `IC_0`. -/
theorem trivial_sum_twice :
    ∃ A, (emptyRealisation k).IsSumOfIntersectionCohomology (TrivialGroup.borelTorus k) A ∧
      ¬ IsZero A ∧
      ¬ (emptyRealisation k).IsIntersectionCohomologySystem (TrivialGroup.borelTorus k) 0 A := by
  have hG := LanglandsSatake.isReductive_field k
  have := (emptyRealisation k).hasFiniteBiproducts_satakeCategory (TrivialGroup.borelTorus k)
  let B : Fin 2 → (emptyRealisation k).SatakeCategory (TrivialGroup.borelTorus k) :=
    fun _ => unitObject k
  have hB : ∀ i, (TrivialGroup.borelTorus k).IsDominant 0 ∧
      (emptyRealisation k).IsIntersectionCohomologySystem (TrivialGroup.borelTorus k) 0 (B i) :=
    fun _ => ⟨isDominant_zero k, (trivial_unit k).1⟩
  refine ⟨⨁ B, isSum_biproduct _ _ hB, fun hz => ?_,
    biproduct_not_system hG _ _ (isDominant_zero k) hB⟩
  have := MatrixRealisation.simple_intersectionCohomologySystem hG (TrivialGroup.borelTorus k)
    (emptyRealisation k) (isDominant_zero k) (trivial_unit k).1
  exact Simple.not_isZero (B 0) ((IsZero.iff_id_eq_zero _).2
    (by rw [← biproduct.ι_π_self B 0, hz.eq_of_tgt (biproduct.ι B 0) 0, zero_comp]))

/-- For the trivial group an object that vanishes from some level on is not `IC_0`. -/
theorem trivial_not_of_eventually_isZero
    (A : (emptyRealisation k).SatakeCategory (TrivialGroup.borelTorus k)) (m : ℕ)
    (h : ∀ n, m ≤ n → IsZero (StableSystem.obj A.obj n)) :
    ¬ (emptyRealisation k).IsIntersectionCohomologySystem (TrivialGroup.borelTorus k) 0 A := by
  rintro ⟨m', hm'⟩
  let n := max m m'
  have := subsingleton_emptyAmbient k n
  have := SatakeCategoryTests.isIso_emptyAmbient_hom k n
  have : Nonempty ((emptyRealisation k).latticeAmbient n k).left :=
    ⟨(emptyRealisation k).loopClosedPoint n 1⟩
  have : IsReduced ((emptyRealisation k).latticeAmbient n k).left :=
    isReduced_of_isOpenImmersion ((emptyRealisation k).latticeAmbient n k).hom
  exact IntermediateExtensionTests.not_of_isZeroOn
    (fun V _ => CategoryTests.subsingleton_sections (h n (le_max_left _ _)) V)
    (trivial_schubertCell k n ▸ (hm' n (le_max_right _ _)).2)

/-- Some object of the category of the trivial group is not `IC_0`. -/
theorem trivial_exists_not_system :
    ∃ A, ¬ (emptyRealisation k).IsIntersectionCohomologySystem (TrivialGroup.borelTorus k) 0 A :=
  let ρ := emptyRealisation k
  ⟨⟨⟨fun _ => 0, 0, fun n _ => ((pushforwardDModule (ρ.ambientInclusion n k)).map_isZero
        (isZero_zero _)).iso (isZero_zero _)⟩,
      SatakeCategoryTests.mem_of_eventually_isZero ρ _ _ 0 fun _ _ => isZero_zero _⟩,
    trivial_not_of_eventually_isZero k _ 0 fun _ _ => isZero_zero _⟩

/-- For the trivial group a system whose first member is any module and whose later members are
the functions is an object, and it is `IC_0`. -/
theorem trivial_of_positive_levels
    (M : SheafOfModules.{u} (differentialOperatorSheaf ((emptyRealisation k).latticeAmbient 0 k))) :
    ∃ A : (emptyRealisation k).SatakeCategory (TrivialGroup.borelTorus k),
      StableSystem.obj A.obj 0 = M ∧
        (emptyRealisation k).IsIntersectionCohomologySystem (TrivialGroup.borelTorus k) 0 A := by
  let ρ := emptyRealisation k
  let A : StableSystemCat k fun n => pushforwardDModule (ρ.ambientInclusion n k) :=
    ⟨fun | 0 => M | n + 1 => structureModule (ρ.latticeAmbient (n + 1) k), 1, fun
      | 0, h => absurd h (Nat.not_succ_le_zero 0)
      | n + 1, _ =>
        StableSystem.iso (SatakeCategoryTests.structureSystem k) (n + 1) (Nat.zero_le _)⟩
  have hA : ρ.IsSatakeSystem (TrivialGroup.borelTorus k) A := by
    obtain ⟨m, hm⟩ := SatakeCategoryTests.structureSystem_mem k
    refine ⟨m + 1, fun n hn => ?_⟩
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' ((Nat.le_add_left 1 m).trans hn)
    exact hm (n + 1) (by omega)
  refine ⟨⟨A, hA⟩, rfl, 1, fun n hn => ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact (trivial_isIntersectionCohomology k (n + 1)).1

/-- For the trivial group an object may be `IC_0` although its first member is not coherent. -/
theorem trivial_exists_system_not_coherent :
    ∃ A, (emptyRealisation k).IsIntersectionCohomologySystem (TrivialGroup.borelTorus k) 0 A ∧
      ¬ IsCoherentDModule (StableSystem.obj A.obj 0) := by
  let ρ := emptyRealisation k
  obtain ⟨A, hM, hA⟩ := trivial_of_positive_levels k
    (∏ᶜ fun _ : ULift.{u} ℕ => structureModule (ρ.latticeAmbient 0 k))
  have := ρ.isIso_latticeAmbient_zero_hom k
  exact ⟨A, hA, fun h => not_isCoherentDModule_pi_structureModule _ (hM ▸ h)⟩

/-- For the trivial group the zero product is convolution in no monoidal structure. -/
theorem trivial_zero_product
    (M : MonoidalCategory ((emptyRealisation k).SatakeCategory (TrivialGroup.borelTorus k))) :
    ∃ T, ¬ (letI := M; (emptyRealisation k).IsConvolutionProduct (TrivialGroup.borelTorus k) T) :=
  let ρ := emptyRealisation k
  letI := M
  ⟨fun _ _ => ⟨⟨fun _ => 0, 0, fun n _ => ((pushforwardDModule (ρ.ambientInclusion n k)).map_isZero
        (isZero_zero _)).iso (isZero_zero _)⟩,
      SatakeCategoryTests.mem_of_eventually_isZero ρ _ _ 0 fun _ _ => isZero_zero _⟩,
    not_isConvolutionProduct_of_isZero ρ _
      (isZero_of_eventually_isZero ρ _ _ 0 fun _ _ => isZero_zero _)⟩

end TrivialGroup

section AffineMaps

open SatakeTheory.AffineMaps

variable (k : Type) [Field k] [IsAlgClosed k] [CharZero k]

/-- For the affine maps of the line the object `IC_l` with `l = -1`, which is not dominant, is no
sum of objects `IC_m` with `m` dominant. -/
theorem affineMaps_not_isSum :
    ∃ A : (standard k).SatakeCategory (borel k),
      (standard k).IsIntersectionCohomologySystem (borel k) (-AddMonoidHom.id ℤ) A ∧
        ¬ (standard k).IsSumOfIntersectionCohomology (borel k) A :=
  exists_not_isSumOfIntersectionCohomology k

end AffineMaps

end LanglandsStatement.Satake.ConvolutionStructureTests

end
