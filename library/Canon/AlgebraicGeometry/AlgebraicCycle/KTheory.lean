import Canon.AlgebraicGeometry.AlgebraicCycle.Numerical
import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.GroupTheory.FreeAbelianGroup
import Mathlib.RingTheory.PowerBasis

universe u

open CategoryTheory Limits TopologicalSpace Order

noncomputable section

namespace CategoryTheory.ObjectProperty

variable {C : Type*} [Category C] [HasZeroMorphisms C] (P : ObjectProperty C)

/-- The relations of the Grothendieck group of `P`: `[B] - [A] - [C]` for a short exact sequence
`0 → A → B → C → 0` of objects in `P`, and `[M]` for `M` not in `P`.
Original citation: Milne, Lectures on Étale Cohomology, §23.
See more: Stacks Project, Tag 0FDE; Hoskins, Moduli problems and geometric invariant theory,
Definition 8.8.
Catalogue: nt-def-grothendieck-group-of-vector-bundles. -/
def shortExactRelations : AddSubgroup (FreeAbelianGroup C) :=
  AddSubgroup.closure ({r | ∃ S : ShortComplex C, S.ShortExact ∧ P S.X₁ ∧ P S.X₂ ∧ P S.X₃ ∧
    r = .of S.X₂ - .of S.X₁ - .of S.X₃} ∪ {r | ∃ M, ¬ P M ∧ r = .of M})

/-- The Grothendieck group of the objects in `P` with respect to short exact sequences.
Original citation: Milne, Lectures on Étale Cohomology, §23.
See more: Stacks Project, Tag 0FDE; Stacks Project, Tag 02MU; Stacks Project, Tag 01C6; Biglari, On
coniveau filtration of Grothendieck group of a scheme, arXiv:1308.1307, §2.
Catalogue: nt-def-grothendieck-group-of-vector-bundles. -/
abbrev ShortExactKGroup : Type _ :=
  FreeAbelianGroup C ⧸ P.shortExactRelations

/-- The class `[M]` of an object in the Grothendieck group of `P` (`0` when `M ∉ P`).
Original citation: Milne, Lectures on Étale Cohomology, §23.
See more: Stacks Project, Tag 0FDE; Hoskins, Moduli problems and geometric invariant theory,
Definition 8.8.
Catalogue: nt-def-grothendieck-group-of-vector-bundles. -/
def shortExactClass (M : C) : P.ShortExactKGroup :=
  QuotientAddGroup.mk (.of M)

end CategoryTheory.ObjectProperty

namespace AlgebraicGeometry

variable {X : Scheme.{u}}

/-- A vector bundle `φ : Y ⟶ X` of rank `n`: an open cover `Uᵢ` of `X`, trivialisations
`φ⁻¹(Uᵢ) ≅ 𝔸ⁿ_{Uᵢ}` over `Uᵢ`, and linear transition functions.
Original citation: Milne, Lectures on Étale Cohomology, §1.
See more: Brenner, Vector bundles and ideal closure operations, Definition 2.1; Landsman, Lecture
Notes on C-star-Algebras, arXiv:math-ph/9807030, Definition 3.1.2; Freed, Bordism: old and new,
Definition 25.19.
Catalogue: nt-def-vector-bundle-2. -/
structure Scheme.GeometricVectorBundle (X : Scheme.{u}) (n : ℕ) where
  /-- The total space. -/ Y : Scheme.{u}
  /-- The projection `φ`. -/ π : Y ⟶ X
  /-- The index type of the trivialising cover. -/ ι : Type u
  /-- The trivialising opens. -/ U : ι → X.Opens
  mem_U (x : X) : ∃ i, x ∈ U i
  /-- The trivialisation over `U i`. -/ triv (i : ι) : (π ⁻¹ᵁ U i).toScheme ≅ 𝔸(ULift (Fin n); U i)
  triv_over (i : ι) : (triv i).hom ≫ 𝔸(ULift (Fin n); U i) ↘ U i = π ∣_ U i
  linear (i j : ι) (l : ULift (Fin n)) : ∃ a : ULift (Fin n) → Γ(X, U i ⊓ U j),
    Y.presheaf.map (homOfLE (π.preimage_mono inf_le_right)).op
        ((π ⁻¹ᵁ U j).topIso.hom ((triv j).hom.appTop (AffineSpace.coord (U j) l))) =
      ∑ m, π.app (U i ⊓ U j) (a m) * Y.presheaf.map (homOfLE (π.preimage_mono inf_le_left)).op
        ((π ⁻¹ᵁ U i).topIso.hom ((triv i).hom.appTop (AffineSpace.coord (U i) m)))

/-- Locally free `𝒪_X`-modules of finite rank (locally free and of finite type).
Original citation: Milne, Lectures on Étale Cohomology, §23.
See more: Stacks Project, Tag 0FDE; Stacks Project, Tag 02MU; Stacks Project, Tag 01C6; Biglari, On
coniveau filtration of Grothendieck group of a scheme, arXiv:1308.1307, §2.
Catalogue: nt-def-grothendieck-group-of-vector-bundles. -/
def Scheme.isLocallyFreeOfFiniteRank (X : Scheme.{u}) : ObjectProperty X.Modules :=
  fun M ↦ ∃ q : SheafOfModules.LocalGeneratorsData.{u} M, q.IsLocallyFreeData ∧
    ∀ i, Finite (q.generators i).I

/-- The Grothendieck group `K(X)` of the locally free sheaves of finite rank on `X`, with a
relation for each short exact sequence.
Original citation: Milne, Lectures on Étale Cohomology, §23.
See more: Stacks Project, Tag 0FDE; Stacks Project, Tag 02MU; Stacks Project, Tag 01C6; Biglari, On
coniveau filtration of Grothendieck group of a scheme, arXiv:1308.1307, §2.
Catalogue: nt-def-grothendieck-group-of-vector-bundles. -/
abbrev Scheme.KGroup (X : Scheme.{u}) : Type (u + 1) :=
  X.isLocallyFreeOfFiniteRank.ShortExactKGroup

/-- A line subbundle `j : L ⟶ M`: a monomorphism from a locally free sheaf of rank one whose
cokernel is locally free of finite rank.
Original citation: Milne, Lectures on Étale Cohomology, §23.
See more: Hoskins, Moduli problems and geometric invariant theory, Definition 8.20.
Catalogue: nt-def-projective-bundle. -/
def Scheme.IsLineSubbundle {L M : X.Modules} (j : L ⟶ M) : Prop :=
  Mono j ∧ (∃ q : SheafOfModules.LocalGeneratorsData.{u} L, q.IsLocallyFreeData ∧
    ∀ i, Nonempty ((q.generators i).I ≃ PUnit.{u + 1})) ∧ X.isLocallyFreeOfFiniteRank (cokernel j)

/-- The projective bundle `π : P(E) ⟶ X` of lines in `E`, with its tautological line subbundle
`𝒪(-1) ⊆ π^*E` (dual to `𝒪(1)`), universal among line subbundles of pull-backs `g^*E`.
Original citation: Milne, Lectures on Étale Cohomology, §23.
See more: Wikipedia, Projective bundle; Tevelev, Projectively Dual Varieties, arXiv:math/0112028.
Catalogue: nt-def-projective-bundle. -/
structure Scheme.ProjectiveBundle (E : X.Modules) where
  /-- The total space `P(E)`. -/ P : Scheme.{u}
  /-- The projection. -/ π : P ⟶ X
  /-- The tautological sheaf `𝒪(-1)`. -/ taut : P.Modules
  /-- The inclusion `𝒪(-1) ⟶ π^*E`. -/ ι : taut ⟶ (Scheme.Modules.pullback π).obj E
  isLineSubbundle : Scheme.IsLineSubbundle ι
  universal {T : Scheme.{u}} (g : T ⟶ X) {L : T.Modules}
    (j : L ⟶ (Scheme.Modules.pullback g).obj E) (hj : Scheme.IsLineSubbundle j) :
    ∃! h : T ⟶ P, ∃ (hh : h ≫ π = g) (e : (Scheme.Modules.pullback h).obj taut ≅ L),
      e.hom ≫ j = (Scheme.Modules.pullback h).map ι ≫
        (Scheme.Modules.pullbackComp h π).hom.app E ≫ (Scheme.Modules.pullbackCongr hh).hom.app E

end AlgebraicGeometry

namespace PowerBasis

variable {A B : Type*} [CommRing A] [Ring B] [Algebra A B]

/-- The reverse `Σ_{r ≤ m+1} c_r t^r` of the minimal polynomial of the generator `ξ` of a power
basis `1, ξ, …, ξ^m`: the unique relation `Σ_r c_r ξ^{m+1-r} = 0` with `c_0 = 1`.
Original citation: Milne, Lectures on Étale Cohomology, §23.
See more: Stacks Project, Tag 02U0; Stacks Project, Tag 02U3.
Catalogue: nt-def-chern-classes. -/
def reverseMinpolyGen (pb : PowerBasis A B) : Polynomial A :=
  pb.minpolyGen.reverse

/-- The `r`-th coefficient of `reverseMinpolyGen` (`0` for `r > m + 1`).
Original citation: Milne, Lectures on Étale Cohomology, §23.
See more: Stacks Project, Tag 02U0; Stacks Project, Tag 02U3.
Catalogue: nt-def-chern-classes. -/
def reverseMinpolyGenCoeff (pb : PowerBasis A B) (r : ℕ) : A :=
  pb.reverseMinpolyGen.coeff r

/-- The sum `Σ_r c_r` of the coefficients of `reverseMinpolyGen`, its value at `1`.
Original citation: Milne, Lectures on Étale Cohomology, §23.
See more: Stacks Project, Tag 02U0; Bauer, Characteristic classes in topology, geometry, and algebra.
Catalogue: nt-def-chern-classes. -/
def reverseMinpolyGenEvalOne (pb : PowerBasis A B) : A :=
  pb.reverseMinpolyGen.eval 1

end PowerBasis

namespace AlgebraicGeometry

variable {X : Scheme.{u}}

/-- Coherent `𝒪_X`-modules, read as quasi-coherent of finite type (coherent for `X` locally
Noetherian).
Original citation: Milne, Lectures on Étale Cohomology, p. 141.
See more: Stacks Project, Tag 01BD.
Catalogue: nt-con-codimension-filtration-on-k-theory. -/
def Scheme.isCoherent (X : Scheme.{u}) : ObjectProperty X.Modules :=
  fun M ↦ SheafOfModules.IsQuasicoherent M ∧
    ∃ q : SheafOfModules.LocalGeneratorsData.{u} M, ∀ i, Finite (q.generators i).I

/-- The Grothendieck group `K(X)` of coherent `𝒪_X`-modules.
Original citation: Milne, Lectures on Étale Cohomology, p. 141.
See more: Biglari, On coniveau filtration of Grothendieck group of a scheme, arXiv:1308.1307, §2
(K'_0(X) at the start; coniveau filtration just before Proposition 2.6); Hoskins, Moduli problems
and geometric invariant theory, Definition 8.8; Stacks Project, Tag 0FDG.
Catalogue: nt-con-codimension-filtration-on-k-theory. -/
abbrev Scheme.CoherentSheafKGroup (X : Scheme.{u}) : Type (u + 1) :=
  X.isCoherent.ShortExactKGroup

/-- `M` has support of codimension `≥ r`: it vanishes off a closed set all of whose points have
codimension (coheight) `≥ r`.
Original citation: Milne, Lectures on Étale Cohomology, p. 141.
See more: Biglari, On coniveau filtration of Grothendieck group of a scheme, arXiv:1308.1307, §2
(K'_0(X) at the start; coniveau filtration just before Proposition 2.6); Hoskins, Moduli problems
and geometric invariant theory, Definition 8.8; Stacks Project, Tag 0FDG.
Catalogue: nt-con-codimension-filtration-on-k-theory. -/
def Scheme.Modules.HasSupportCodimGE (M : X.Modules) (r : ℕ) : Prop :=
  ∃ T : Set X, IsClosed T ∧ (∀ y ∈ T, (r : ℕ∞) ≤ coheight y) ∧
    ∀ V : X.Opens, Disjoint (V : Set X) T → Subsingleton Γ(M, V)

/-- The codimension filtration: `K^r(X)` is generated by the classes of coherent sheaves with
support of codimension `≥ r`.
Original citation: Milne, Lectures on Étale Cohomology, p. 141.
See more: Biglari, On coniveau filtration of Grothendieck group of a scheme, arXiv:1308.1307, §2
(K'_0(X) at the start; coniveau filtration just before Proposition 2.6); Hoskins, Moduli problems
and geometric invariant theory, Definition 8.8; Stacks Project, Tag 0FDG.
Catalogue: nt-con-codimension-filtration-on-k-theory. -/
def Scheme.codimFiltration (X : Scheme.{u}) (r : ℕ) : AddSubgroup X.CoherentSheafKGroup :=
  AddSubgroup.closure
    {c | ∃ M : X.Modules, M.HasSupportCodimGE r ∧ c = X.isCoherent.shortExactClass M}

/-- The graded piece `K^r(X) / K^{r+1}(X)`.
Original citation: Milne, Lectures on Étale Cohomology, p. 141.
See more: Biglari, On coniveau filtration of Grothendieck group of a scheme, arXiv:1308.1307, §2
(K'_0(X) at the start; coniveau filtration just before Proposition 2.6); Hoskins, Moduli problems
and geometric invariant theory, Definition 8.8; Stacks Project, Tag 0FDG.
Catalogue: nt-con-associated-graded-group-of-k-x-with-its-tor-product. -/
abbrev Scheme.gradedKPiece (X : Scheme.{u}) (r : ℕ) : Type (u + 1) :=
  X.codimFiltration r ⧸ (X.codimFiltration (r + 1)).addSubgroupOf (X.codimFiltration r)

/-- The graded group `GK^•(X) = ⊕_r K^r(X) / K^{r+1}(X)`.
Original citation: Milne, Lectures on Étale Cohomology, p. 141.
See more: Biglari, On coniveau filtration of Grothendieck group of a scheme, arXiv:1308.1307, §2
(K'_0(X) at the start; coniveau filtration just before Proposition 2.6); Hoskins, Moduli problems
and geometric invariant theory, Definition 8.8; Stacks Project, Tag 0FDG.
Catalogue: nt-con-associated-graded-group-of-k-x-with-its-tor-product. -/
abbrev Scheme.GradedKGroup (X : Scheme.{u}) : Type (u + 1) :=
  DirectSum ℕ X.gradedKPiece

/-- The structure sheaf `𝒪_Z` of `Z = closure {x}` (reduced induced structure) as an `𝒪_X`-module.
Original citation: Milne, Lectures on Étale Cohomology, p. 141.
See more: Biglari, On coniveau filtration of Grothendieck group of a scheme, arXiv:1308.1307, §2
(K'_0(X) at the start; coniveau filtration just before Proposition 2.6); Hoskins, Moduli problems
and geometric invariant theory, Definition 8.8; Stacks Project, Tag 0FDG.
Catalogue: nt-con-cycle-class-map-from-algebraic-cycles-to-the-grothendieck-gr. -/
def Scheme.pointStructureSheaf (x : X) : X.Modules :=
  (Scheme.Modules.pushforward (Scheme.IdealSheafData.vanishingIdeal
    ⟨closure {x}, isClosed_closure⟩).subschemeι).obj (SheafOfModules.unit _)

/-- The cycle map `τ : C^•(X) → K(X)`, `Σ n_x [closure x] ↦ Σ n_x [𝒪_{closure x}]`, for `X`
quasi-compact.
Original citation: Milne, Lectures on Étale Cohomology, p. 141.
See more: Biglari, On coniveau filtration of Grothendieck group of a scheme, arXiv:1308.1307, §2
(K'_0(X) at the start; coniveau filtration just before Proposition 2.6); Hoskins, Moduli problems
and geometric invariant theory, Definition 8.8; Stacks Project, Tag 0FDG.
Catalogue: nt-con-cycle-class-map-from-algebraic-cycles-to-the-grothendieck-gr. -/
def Scheme.cycleToK (X : Scheme.{u}) [CompactSpace X] :
    AlgebraicCycle X ℤ →+ X.CoherentSheafKGroup :=
  AddMonoidHom.mk' (fun c ↦ ∑ᶠ x, c x • X.isCoherent.shortExactClass (X.pointStructureSheaf x))
    fun c d ↦ by
      have hfin (e : AlgebraicCycle X ℤ) : (Function.support fun x ↦
          e x • X.isCoherent.shortExactClass (X.pointStructureSheaf x)).Finite :=
        (e.locallyFiniteSupport.finite_inter_support_of_isCompact isCompact_univ).subset
          fun x hx ↦ ⟨trivial, fun h ↦ hx (by dsimp only; rw [show e x = 0 from h, zero_smul])⟩
      simp only [Function.locallyFinsuppWithin.coe_add, Pi.add_apply, add_smul]
      exact finsum_add_distrib (hfin c) (hfin d)

/-- The degree-`r` part `C^r(X) → K^r(X)/K^{r+1}(X)` of `τ`: `τ` maps `C^r(X)` into `K^r(X)`.
Original citation: Milne, Lectures on Étale Cohomology, p. 141.
See more: Biglari, On coniveau filtration of Grothendieck group of a scheme, arXiv:1308.1307, §2
(K'_0(X) at the start; coniveau filtration just before Proposition 2.6); Hoskins, Moduli problems
and geometric invariant theory, Definition 8.8; Stacks Project, Tag 0FDG.
Catalogue: nt-con-graded-homomorphism-from-algebraic-cycles-to-the-graded-k-gr. -/
def Scheme.cycleToGradedKPiece (X : Scheme.{u}) [CompactSpace X] (r : ℕ) :
    X.cycles r →+ X.gradedKPiece r :=
  (QuotientAddGroup.mk' _).comp <|
    (X.cycleToK.comp (X.cycles r).subtype).codRestrict _ fun c ↦ by
      change ∑ᶠ x, (c : AlgebraicCycle X ℤ) x • X.isCoherent.shortExactClass
        (X.pointStructureSheaf x) ∈ _
      refine finsum_induction _ (zero_mem _) (fun _ _ ↦ add_mem) fun x ↦ ?_
      by_cases hx : (c : AlgebraicCycle X ℤ) x = 0
      · simp only [hx, zero_smul, zero_mem]
      refine zsmul_mem (AddSubgroup.subset_closure ?_) _
      refine ⟨_, ⟨closure {x}, isClosed_closure,
        fun y hy ↦ (c.2 x hx).symm.le.trans (coheight_anti (specializes_iff_mem_closure.2 hy)),
        fun V hV ↦ ?_⟩, rfl⟩
      set I := Scheme.IdealSheafData.vanishingIdeal (X := X) ⟨closure {x}, isClosed_closure⟩
      have : I.subschemeι ⁻¹ᵁ V = ⊥ := by
        ext z
        refine ⟨fun hz ↦ ?_, fun h ↦ by simp only [Opens.coe_bot, Set.mem_empty_iff_false] at h⟩
        have hz' : I.subschemeι z ∈ Set.range I.subschemeι := Set.mem_range_self z
        rw [Scheme.IdealSheafData.range_subschemeι,
          Scheme.IdealSheafData.coe_support_vanishingIdeal] at hz'
        exact (hV.ne_of_mem hz hz' rfl).elim
      change Subsingleton Γ(SheafOfModules.unit _, _ ⁻¹ᵁ V)
      rw [this]
      exact inferInstanceAs (Subsingleton Γ(I.subscheme, ⊥))

/-- The graded homomorphism `C^•(X) → GK^•(X)` induced by `τ`.
Original citation: Milne, Lectures on Étale Cohomology, p. 141.
See more: Biglari, On coniveau filtration of Grothendieck group of a scheme, arXiv:1308.1307, §2
(K'_0(X) at the start; coniveau filtration just before Proposition 2.6); Hoskins, Moduli problems
and geometric invariant theory, Definition 8.8; Stacks Project, Tag 0FDG.
Catalogue: nt-con-graded-homomorphism-from-algebraic-cycles-to-the-graded-k-gr. -/
def Scheme.cycleToGradedK (X : Scheme.{u}) [CompactSpace X] : X.CycleGroup →+ X.GradedKGroup :=
  DirectSum.toAddMonoid fun r ↦ (DirectSum.of X.gradedKPiece r).comp (X.cycleToGradedKPiece r)

variable (X) [CompactSpace X]
  (hrat : ∀ r,
    (X.rationalEquivalence r).addSubgroupOf (X.cycles r) ≤ (X.cycleToGradedKPiece r).ker)

/-- The map `CH^•(X) → GK^•(X)`, through which `C^•(X) → GK^•(X)` factors (`hrat`, a theorem for
`X` nonsingular).
Original citation: Milne, Lectures on Étale Cohomology, p. 141.
See more: Stacks Project, Tag 0FEV.
Catalogue: nt-con-graded-homomorphism-from-algebraic-cycles-to-the-graded-k-gr. -/
def Scheme.chowToGradedK : DirectSum ℕ X.ChowGroup →+ X.GradedKGroup :=
  DirectSum.toAddMonoid fun r ↦
    (DirectSum.of X.gradedKPiece r).comp
      (QuotientAddGroup.lift _ (X.cycleToGradedKPiece r) (hrat r))

end AlgebraicGeometry
