import Canon.AlgebraicGeometry.AlgebraicCycle.TateConjecture
import Canon.AlgebraicGeometry.EtaleCohomology.CompactSupport
import Canon.AlgebraicGeometry.EtaleCohomology.LAdic
import Mathlib.AlgebraicGeometry.Morphisms.Immersion

universe u

open CategoryTheory Limits Opposite TopologicalSpace
open scoped TensorProduct DirectSum

noncomputable section

namespace AlgebraicGeometry.Scheme

variable (X : Scheme.{u})

/-- An abelian sheaf `F` on `X_et` is *constructible*: `X` is partitioned by finitely many
immersions `iₜ : Zₜ → X` with each `iₜ^* F` étale-locally constant, and all stalks are finite.
Original citation: Milne (2013), Lectures on Étale Cohomology, §19.
See more: Stacks Project, Tags 03UM, 03RW and 095E; Anschütz, Lecture notes on étale cohomology.
Catalogue: nt-def-adic-sheaf. -/
def IsStratifiedConstructibleEtale (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) : Prop :=
  (∃ (ι : Type) (_ : Finite ι) (Z : ι → Scheme.{u}) (i : ∀ t, Z t ⟶ X)
    (_ : ∀ t, IsImmersion (i t))
    (_ : ∀ t (P : X.Etaleᵒᵖ ⥤ AddCommGrpCat.{u}), (i t).etaleBaseChange.op.HasLeftKanExtension P),
    Pairwise (fun s t => Disjoint (Set.range (i s).base) (Set.range (i t).base)) ∧
    ⋃ t, Set.range (i t).base = Set.univ ∧
    ∀ t, ∃ R ∈ (Z t).smallEtaleTopology (Etale.mk (𝟙 _)), ∀ ⦃W : (Z t).Etale⦄
      (f : W ⟶ Etale.mk (𝟙 _)), R f → ∃ M : AddCommGrpCat.{u},
        Nonempty (W.hom.etaleCompose.op ⋙
          (((i t).etaleInverseImage AddCommGrpCat.{u}).obj F).obj ≅
          ((constantSheaf W.left.smallEtaleTopology AddCommGrpCat.{u}).obj M).obj)) ∧
  ∀ x : X.GeometricPoint,
    Finite (((pointSmallEtale x.hom).sheafFiber (A := AddCommGrpCat.{u})).obj F)

/-- A *sheaf of `ℤ_ℓ`-modules* `M = (Mₙ, fₙ₊₁ : Mₙ₊₁ → Mₙ)` on `X_et`: each `Mₙ` constructible and
killed by `ℓⁿ`, and `fₙ₊₁` induces `Mₙ₊₁/ℓⁿ Mₙ₊₁ ≅ Mₙ` (the `AdicSystem`).
Original citation: Milne (2013), Lectures on Étale Cohomology, §19.
See more: Stacks Project, Tags 03UM, 03RW and 095E; Anschütz, Lecture notes on étale cohomology.
See more: frenkel-langlands-loop-groups, §1.3.2, unnumbered, prose.
See more: frenkel-lectures-langlands-cft, §3.3, p. 37, prose, footnote 27.
Catalogue: nt-def-adic-sheaf. -/
structure EllAdicSheaf (ℓ : ℕ) extends
    AdicSystem (Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) ℓ where
  /-- Each `Mₙ` is constructible. -/
  constructible (n : ℕ) : X.IsStratifiedConstructibleEtale (obj n)

namespace EllAdicSheaf

variable {X} {ℓ : ℕ} (S : X.EllAdicSheaf ℓ)

/-- The `ℓ`-adic system `(Mₙ, fₙ₊₁)` underlying a sheaf of `ℤ_ℓ`-modules.
Original citation: Milne (2013), Lectures on Étale Cohomology, §19.
See more: Stacks Project, Tags 03UM and 03UT; Kindler and Rülling, Introductory course on ℓ-adic
sheaves, arXiv:1409.6899, Definition 8.1.
Catalogue: nt-con-adic-cohomology. -/
def toEllAdicSystem : X.EllAdicSystem ℓ where
  obj := S.obj
  π := S.transition
  nsmul_id n := by rw [← natCast_zsmul, Nat.cast_pow]; exact S.torsion n

/-- `Hʳ(X_et, M) = lim_n Hʳ(X_et, Mₙ)`, along the maps induced by the `fₙ₊₁`, a `ℤ_ℓ`-module.
Original citation: Milne (2013), Lectures on Étale Cohomology, §19.
See more: Stacks Project, Tags 03UM and 03UT; Kindler and Rülling, Introductory course on ℓ-adic
sheaves, arXiv:1409.6899, Definition 8.1.
Catalogue: nt-con-adic-cohomology. -/
def cohomology [Fact ℓ.Prime] (r : ℕ) : ModuleCat.{u} ℤ_[ℓ] :=
  S.toEllAdicSystem.cohomology r

/-- `Hʳ_c(X_et, M) = lim_n Hʳ_c(X_et, Mₙ) = lim_n Hʳ(Y_et, j_! Mₙ)`, `j : X ↪ Y` a completion.
Original citation: Milne (2013), Lectures on Étale Cohomology, §19.
See more: Stacks Project, Tags 03UM and 03UT; Kindler and Rülling, Introductory course on ℓ-adic
sheaves, arXiv:1409.6899, Definition 8.1.
Catalogue: nt-con-adic-cohomology. -/
def compactSupportCohomology [Fact ℓ.Prime] {k : Type u} [Field k] {Y : Scheme.{u}} (j : X ⟶ Y)
    (g : Y ⟶ Spec (.of k)) [IsOpenImmersion j] [IsCompletion j g]
    [∀ P : X.Etaleᵒᵖ ⥤ AddCommGrpCat.{u}, j.etaleCompose.op.HasLeftKanExtension P] (r : ℕ) :
    ModuleCat.{u} ℤ_[ℓ] :=
  (S.toEllAdicSystem.extendByZero j).cohomology r

end EllAdicSheaf

/-- A *sheaf of `ℚ_ℓ`-vector spaces* on `X`: a sheaf of `ℤ_ℓ`-modules `M`, whose cohomology is
defined as `Hʳ(X_et, M) ⊗_{ℤ_ℓ} ℚ_ℓ` (`RatEllAdicSheaf.cohomology`).
Original citation: Milne (2013), Lectures on Étale Cohomology, §19.
See more: Stacks Project, Tags 03UR and 03UT; Kindler and Rülling, Introductory course on ℓ-adic
sheaves, arXiv:1409.6899.
Catalogue: nt-def-sheaf-2. -/
structure RatEllAdicSheaf (ℓ : ℕ) where
  /-- The underlying sheaf of `ℤ_ℓ`-modules. -/
  toEllAdicSheaf : X.EllAdicSheaf ℓ

/-- `Hʳ(X_et, M) = (lim_n Hʳ(X_et, Mₙ)) ⊗_{ℤ_ℓ} ℚ_ℓ` for a `ℚ_ℓ`-sheaf `M`.
Original citation: Milne (2013), Lectures on Étale Cohomology, §19.
See more: Stacks Project, Tags 03UR and 03UT.
Catalogue: nt-def-sheaf-2. -/
def RatEllAdicSheaf.cohomology {X : Scheme.{u}} {ℓ : ℕ} [Fact ℓ.Prime] (M : X.RatEllAdicSheaf ℓ)
    (r : ℕ) : ModuleCat.{u} ℚ_[ℓ] :=
  ModuleCat.of ℚ_[ℓ] (ℚ_[ℓ] ⊗[ℤ_[ℓ]] M.toEllAdicSheaf.cohomology r)

/-- The *Tate twist* `ℱ(r) = ℱ ⊗ ℚ_ℓ(r)` of a `ℚ_ℓ`-sheaf `ℱ = (Fₙ)`: `ℱ(r)`, the frozen
`TateTwist` `(ℤ/ℓⁿ(r))ₙ` and a natural biadditive `Fₙ × ℤ/ℓⁿ(r) → ℱ(r)ₙ`, `s, t ↦ s ⊗ t`, with
`s ↦ s ⊗ ζ^{⊗r}` bijective wherever `ζ` is a primitive `ℓⁿ`th root of 1 (there `ℱ(r) ≅ ℱ`).
See more: deligne-weil-1, §2.7, unnumbered.
Catalogue: nt-not-tate-twist-2. -/
structure RatEllAdicSheaf.Twist {X : Scheme.{u}} {ℓ : ℕ} (F : X.RatEllAdicSheaf ℓ) (r : ℤ) where
  /-- The sheaf `ℱ(r)`. -/
  sheaf : X.RatEllAdicSheaf ℓ
  /-- `ℚ_ℓ(r)`, as the system `(ℤ/ℓⁿ(r))ₙ`. -/
  twist : X.TateTwist ℓ r
  /-- `s ⊗ t ∈ ℱ(r)ₙ(U)` for `s ∈ Fₙ(U)` and `t ∈ ℤ/ℓⁿ(r)(U)`. -/
  pair (n : ℕ) (U : X.Etale) : (F.toEllAdicSheaf.obj n).obj.obj (op U) →+
    (twist.obj n).obj.obj (op U) →+ (sheaf.toEllAdicSheaf.obj n).obj.obj (op U)
  map_pair (n : ℕ) {U V : X.Etale} (f : V ⟶ U) s t :
    (sheaf.toEllAdicSheaf.obj n).obj.map f.op (pair n U s t) =
      pair n V ((F.toEllAdicSheaf.obj n).obj.map f.op s) ((twist.obj n).obj.map f.op t)
  transition_pair (n : ℕ) (U : X.Etale) s t :
    (sheaf.toEllAdicSheaf.transition n).hom.app (op U) (pair (n + 1) U s t) =
      pair n U ((F.toEllAdicSheaf.transition n).hom.app (op U) s) ((twist.π n).hom.app (op U) t)
  bijective_pair_gen (n : ℕ) (U : X.Etale) (ζ : Γ(U.left, ⊤)) hζ hu :
    Function.Bijective fun s => pair n U s (twist.gen n U ζ hζ hu)

open scoped Classical in
/-- The cycle `[Z]` of a *prime cycle* `Z` on `X`, an irreducible closed subset (Mathlib's
`IrreducibleCloseds`): coefficient `1` at the generic point of `Z`, `0` elsewhere.
Original citation: Milne (2013), Lectures on Étale Cohomology, §23.
See more: Stacks Project, Tag 02QR; Bauer, Characteristic classes in topology, geometry, and algebra.
Catalogue: nt-def-algebraic-cycle-prime-cycle. -/
def primeCycle (Z : IrreducibleCloseds X) : AlgebraicCycle X ℤ :=
  Function.locallyFinsuppWithin.single Z.isIrreducible.genericPoint 1

/-- The cycles *rationally equivalent to zero*: the `ι_* div f` of `rationalEquivalence r`, all `r`.
Original citation: Milne (2013), Lectures on Étale Cohomology, p. 68.
See more: Stacks Project, Tag 02RW; Bauer, Characteristic classes in topology, geometry, and algebra;
Colliot-Thélène and Skorobogatov, The Brauer–Grothendieck group.
Original citation: Poonen (2017), Rational points on varieties, §7.6.1.
See more: Stacks Project, Chow Homology and Chern Classes, Definition 19.1; Edixhoven, van der Geer
and Moonen, Abelian Varieties; Bauer, Characteristic classes in topology, geometry, and algebra.
Catalogue: nt-def-rational-equivalence-of-algebraic-cycles. -/
def rationallyTrivialCycles : AddSubgroup (AlgebraicCycle X ℤ) :=
  ⨆ r, X.rationalEquivalence r

/-- Two algebraic cycles `Z, Z'` are *rationally equivalent* if `Z - Z'` is rationally trivial.
Original citation: Milne (2013), Lectures on Étale Cohomology, p. 68.
See more: Stacks Project, Tag 02RW; Bauer, Characteristic classes in topology, geometry, and algebra;
Colliot-Thélène and Skorobogatov, The Brauer–Grothendieck group.
Original citation: Poonen (2017), Rational points on varieties, §7.6.1.
See more: Stacks Project, Chow Homology and Chern Classes, Definition 19.1; Edixhoven, van der Geer
and Moonen, Abelian Varieties; Bauer, Characteristic classes in topology, geometry, and algebra.
Catalogue: nt-def-rational-equivalence-of-algebraic-cycles. -/
def RationallyEquivalent (c c' : AlgebraicCycle X ℤ) : Prop :=
  c - c' ∈ X.rationallyTrivialCycles

end AlgebraicGeometry.Scheme
