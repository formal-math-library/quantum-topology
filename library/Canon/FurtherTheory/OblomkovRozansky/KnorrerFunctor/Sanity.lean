import Canon.FurtherTheory.OblomkovRozansky.KnorrerFunctor
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.Knorrer.Contraction
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.Knorrer.PairValue
import Canon.Lemmas.OblomkovRozansky.ConvolutionMonoidalCategory
import Canon.Lemmas.FurtherNotions.KnorrerPush.Lifts
import Canon.Lemmas.FurtherNotions.OblomkovRozansky.KnorrerCorrections
import Canon.Lemmas.FurtherNotions.OblomkovRozansky.KnorrerEquivalence
import Canon.Lemmas.FurtherNotions.OblomkovRozansky.KnorrerFactor.Kernel
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis

/-!
# Tests of the Knörrer functor

It is an embedding, and the Knörrer reduction undoes it.  It is even an equivalence, and takes an
associative convolution on the reduced space to that of `𝒳_2`.  Its values are the factorizations
`π̄^* E ⊗ [Y₁ - Ad_{g₁⁻¹ g₂} Y₂, Ad_{g₁}⁻¹ X]` with corrections, and its maps are the lifts to them:
every functor with such values and maps is isomorphic to it.  The corrections of the second copy of
the Borel subgroup are those of `E`, and so are the others without the terms that contain
generators of the Koszul factorization; along no root of the first copy do they vanish.  In the
kernel of the convolution of two values row operations leave one such Koszul factor and one with
the column `Y₂ - Ad_{g₂⁻¹ g₃} Y₃`.  For `GL₂` one of the values has a form without corrections.  For
`GL₁` there is no `Y`, and the functor is the pullback along the map `(X, g₁, g₂) ↦ (X, g₁⁻¹ g₂)`.
-/

noncomputable section

open CategoryTheory MatrixFactorization MatrixFactorization.BorelSpace OblomkovRozansky
open FurtherNotions.KnorrerPush
open FurtherNotions.OblomkovRozansky (scalarPart exists_rightAdjoint_corrections diff_root_ne_zero
  exists_equivalence_knorrerFunctor RowEquivalent firstFactor secondFactor factorDiff
  factorDiff_tmul rowEquivalent_factorDiff)
open scoped TensorProduct

namespace FurtherTheory.KnorrerFunctorSanity

variable {n : ℕ}

variable (n) in
/-- A factorization from which the Knörrer functor starts. -/
abbrev ReducedFactorization : Type 1 :=
  MixedFactorization (reducedSpace n) fun r => -reducedPotential n r

variable (n) in
/-- A factorization of the potential of `𝒳_2`. -/
abbrev WholeFactorization : Type 1 :=
  MixedFactorization (configurationSpace n 2) (potential n)

/-- The point `r` is the image `π̄ z` of `z = (X, g₁, Y₁, g₂, Y₂)`: it is
`(Ad_{g₁}⁻¹ X, g₁⁻¹ g₂, Y₂)`, without the entries of the first matrix below the diagonal. -/
def IsImage (z : ConfigPoint n 2) (r : ReducedPoint n) : Prop :=
  (∀ i j, i ≤ j → r.X i j = (((z.g 0)⁻¹).val * z.X * (z.g 0).val) i j) ∧
    r.g = (z.g 0)⁻¹ * z.g 1 ∧ r.Y = z.Y 1

/-- The differential of the Koszul factorization with the columns `Y₁ - Ad_{g₁⁻¹ g₂} Y₂` above the
diagonal and `Ad_{g₁}⁻¹ X` below it. -/
def koszulDifferential (z : ConfigPoint n 2) (ω : ExteriorAlgebra ℂ (Root n 1 → ℂ)) :
    ExteriorAlgebra ℂ (Root n 1 → ℂ) :=
  let g := (z.g 0)⁻¹ * z.g 1
  let Y := z.Y 0 - g.val * z.Y 1 * (g⁻¹).val
  let X := ((z.g 0)⁻¹).val * z.X * (z.g 0).val
  ExteriorAlgebra.ι ℂ (fun a => Y a.row a.col) * ω +
    CliffordAlgebra.contractLeft (∑ a : Root n 1, X a.col a.row • LinearMap.proj a) ω

/-- By `e` the factorization `P` is `K ⊗ π̄^* E`, with the weights of the entries of `Y₁` on the
generators of `K`, up to corrections of the equivariance. -/
def HasKoszulForm (E : ReducedFactorization n) (P : WholeFactorization n)
    (e : ExteriorAlgebra ℂ (Root n 1 → ℂ) ⊗[ℂ] E.carrier ≃ₗ[ℂ] P.carrier) : Prop :=
  (∀ z r, IsImage z r → ∀ ω w, P.diff ∅ z (e (ω ⊗ₜ w)) =
    e (koszulDifferential z ω ⊗ₜ w + CliffordAlgebra.involute ω ⊗ₜ E.diff ∅ r w)) ∧
  (∀ ω w, P.sign (e (ω ⊗ₜ w)) = e (CliffordAlgebra.involute ω ⊗ₜ E.sign w)) ∧
  ∀ h ω w, P.rep h (e (ω ⊗ₜ w)) = e (ExteriorAlgebra.map (LinearMap.mulLeft ℂ fun a =>
    (h.2.1 0 : GL (Fin n) ℂ).val a.row a.row * ((h.2.1 0 : GL (Fin n) ℂ).val a.col a.col)⁻¹ *
      h.2.2.1 ^ 2 * h.2.2.2) ω ⊗ₜ E.rep ((), h.2) w)

/-- The factorization `P` is `K ⊗ π̄^* E` up to corrections.  Those of the second copy of the Borel
subgroup are the corrections of `E`, and so are the others on the parts without generators of
`K`. -/
def IsKoszulProduct (E : ReducedFactorization n) (P : WholeFactorization n) : Prop :=
  ∃ e : ExteriorAlgebra ℂ (Root n 1 → ℂ) ⊗[ℂ] E.carrier ≃ₗ[ℂ] P.carrier,
    HasKoszulForm E P e ∧ ∀ T ≠ ∅, ∀ z r, IsImage z r →
      (∀ v, scalarPart _ _ (e.symm (P.diff T z v)) = E.diff T r (scalarPart _ _ (e.symm v))) ∧
      ((∀ a ∈ T, a.copy = 1) → ∀ ω w, P.diff T z (e (ω ⊗ₜ w)) =
        e (CliffordAlgebra.involute^[T.card + 1] ω ⊗ₜ E.diff T r w))

/-- For `GL₁` the factorization `P` is the pullback of `E` along `(X, g₁, g₂) ↦ (X, g₁⁻¹ g₂)`: the
representation and its parity stay the same, and `G` acts trivially. -/
def IsPullback (E : ReducedFactorization 1) (P : WholeFactorization 1) : Prop :=
  ∃ e : P.carrier ≃ₗ[ℂ] E.carrier,
    (∀ h v, e (P.rep h v) = E.rep ((), h.2) (e v)) ∧ (∀ v, e (P.sign v) = E.sign (e v)) ∧
      ∀ T (z : ConfigPoint 1 2) (r : ReducedPoint 1), r.X = z.X → r.g = (z.g 0)⁻¹ * z.g 1 →
        ∀ v, e (P.diff T z v) = E.diff T r (e v)

/-- The functor is fully faithful, and the Knörrer reduction `Ψ` satisfies `Ψ ∘ Φ = 1`. -/
theorem embedding : (knorrerFunctor n).Full ∧ (knorrerFunctor n).Faithful ∧
    Nonempty (knorrerFunctor n ⋙ knorrerReductionHomotopy n ≅ 𝟭 _) := by
  obtain ⟨adj⟩ := nonempty_knorrerAdjunction n
  have := isIso_unit_of_knorrerReduction adj
  have h := adj.fullyFaithfulLOfIsIsoUnit
  exact ⟨h.full, h.faithful, ⟨(asIso adj.unit).symm⟩⟩

/-- Every right adjoint of the restriction to the points where `Ad_{g₁}⁻¹ X` is upper triangular
gives the functor: the choice of the push-forward does not matter. -/
theorem value_rightAdjoint {R : LargeHomotopyCategory (upperSpace n)
        (fun z => potential n ((upperInclusion n).toFun z)) (split := false) ⥤
      LargeHomotopyCategory (configurationSpace n 2) (potential n) (split := false)}
    (adj : (upperInclusion n).pullbackHomotopy ⊣ R) :
    Nonempty (knorrerFunctor n ≅ upperPullback n ⋙ R) :=
  ⟨Functor.isoWhiskerLeft (upperPullback n) ((upperAdjunction n).rightAdjointUniq adj)⟩

variable (n) in
/-- The factorizations from which the Knörrer functor starts, up to homotopy. -/
abbrev ReducedCategory : Type 1 :=
  LargeHomotopyCategory (split := false) (reducedSpace n) fun r => -reducedPotential n r

/-- The functor is an equivalence, and the Knörrer reduction is its inverse. -/
theorem equivalence : ∃ e : ReducedCategory n ≌ ConvolutionCategory n,
    e.functor = knorrerFunctor n ∧ e.inverse = knorrerReductionHomotopy n :=
  exists_equivalence_knorrerFunctor n

/-- The functor is an equivalence of categories. -/
theorem isEquivalence : (knorrerFunctor n).IsEquivalence := by
  obtain ⟨e, h, -⟩ := equivalence (n := n)
  exact h ▸ e.isEquivalence_functor

/-- `E` is the push-forward of `F` from the points `(X, 1, A, g, Y)` with `X` upper triangular: its
vectors are the regular maps from `𝔫` to those of `F`, and the differential of `F` acts on them. -/
def IsPushforward (F : WholeFactorization n) (E : ReducedFactorization n) : Prop :=
  ∃ e : E.carrier ≃ₗ[ℂ] fibreMaps n F.carrier, ∀ (z : ConfigPoint n 2) (r : ReducedPoint n)
    (A : strictUpper n), z.X = r.X → z.g = ![1, r.g] → z.Y = ![A.1, r.Y] →
      ∀ T u, (e (E.diff T r u)).1 A = F.diff T z ((e u).1 A)

/-- Every factorization of the potential of `𝒳_2` is the value of the functor at such a push-forward
to the reduced space. -/
theorem value_pushforward (F : WholeFactorization n) : ∃ E : ReducedFactorization n,
    IsPushforward F E ∧
      Nonempty ((knorrerFunctor n).obj ((CategoryTheory.Quotient.functor _).obj E) ≅
        (CategoryTheory.Quotient.functor _).obj F) := by
  refine ⟨knorrerReductionObj F, ⟨LinearEquiv.refl ℂ _, fun z r A hX hg hY T u => ?_⟩, ?_⟩
  · rw [show z = slicePoint r A from ConfigPoint.ext hX hg hY]
    rfl
  · obtain ⟨e, h, h'⟩ := equivalence (n := n)
    have i : (CategoryTheory.Quotient.functor _).obj (knorrerReductionObj F) =
        e.inverse.obj ((CategoryTheory.Quotient.functor _).obj F) := by
      rw [h']
      rfl
    exact ⟨eqToIso (by rw [i, ← h]; rfl) ≪≫ e.counitIso.app _⟩

variable (n) in
/-- The convolution `E ⋆̄ E' = Ψ (Φ E ⋆ Φ E')` on the reduced space. -/
def reducedConvolution : ReducedCategory n × ReducedCategory n ⥤ ReducedCategory n :=
  (knorrerFunctor n).prod (knorrerFunctor n) ⋙ convolution n ⋙ knorrerReductionHomotopy n

/-- The functor takes the convolution on the reduced space to that of `𝒳_2`:
`Φ (E ⋆̄ E') = Φ E ⋆ Φ E'`. -/
theorem convolution_value : Nonempty (reducedConvolution n ⋙ knorrerFunctor n ≅
    (knorrerFunctor n).prod (knorrerFunctor n) ⋙ convolution n) := by
  obtain ⟨e, h, h'⟩ := equivalence (n := n)
  rw [reducedConvolution, ← h, ← h']
  exact ⟨Functor.isoWhiskerLeft (e.functor.prod e.functor ⋙ convolution n) e.counitIso⟩

/-- The convolution on the reduced space is associative. -/
theorem reducedConvolution_assoc (E E' E'' : ReducedCategory n) :
    Nonempty ((reducedConvolution n).obj ((reducedConvolution n).obj (E, E'), E'') ≅
      (reducedConvolution n).obj (E, (reducedConvolution n).obj (E', E''))) := by
  obtain ⟨e⟩ := convolution_value (n := n)
  let Φ := knorrerFunctor n
  let i (E E') : Φ.obj ((reducedConvolution n).obj (E, E')) ≅
    (convolution n).obj (Φ.obj E, Φ.obj E') := e.app (E, E')
  exact ⟨(knorrerReductionHomotopy n).mapIso
    ((convolution n).mapIso ((i E E').prod (Iso.refl (Φ.obj E''))) ≪≫
      convolutionAssociator _ _ _ ≪≫
        (convolution n).mapIso ((Iso.refl (Φ.obj E)).prod (i E' E'').symm))⟩

theorem IsImage.reducedPart_eq {z : ConfigPoint n 2} {r : ReducedPoint n} (h : IsImage z r) :
    reducedPart z = r :=
  ReducedPoint.ext (Matrix.ext fun i j => by
    show (if j < i then 0 else slicedMatrix z i j) = r.X i j
    split_ifs with hij
    · exact (r.upper hij).symm
    · exact (h.1 i j (not_lt.1 hij)).symm) h.2.1.symm h.2.2.symm

theorem isImage_reducedPart (z : ConfigPoint n 2) : IsImage z (reducedPart z) :=
  ⟨fun _ _ h => if_neg h.not_gt, rfl, rfl⟩

theorem hasKoszulForm_iff {E : ReducedFactorization n} {P : WholeFactorization n}
    {e : ExteriorAlgebra ℂ (Root n 1 → ℂ) ⊗[ℂ] E.carrier ≃ₗ[ℂ] P.carrier} :
    HasKoszulForm E P e ↔ FurtherNotions.OblomkovRozansky.IsKoszulProduct e := by
  have key (h : EquivGroup (GL (Fin n) ℂ) n 2) : (fun a => (((normalWeight a h)⁻¹ : ℂˣ) : ℂ)) =
      fun a => (h.2.1 0 : GL (Fin n) ℂ).val a.row a.row *
        ((h.2.1 0 : GL (Fin n) ℂ).val a.col a.col)⁻¹ * h.2.2.1 ^ 2 * h.2.2.2 := funext fun a => by
    simp [normalWeight, entryCharacter_apply]
    ring
  constructor
  · rintro ⟨hd, hs, hr⟩
    exact ⟨fun z => hd z _ (isImage_reducedPart z), hs, fun h => key h ▸ hr h⟩
  · rintro ⟨hd, hs, hr⟩
    exact ⟨fun z r h => h.reducedPart_eq ▸ hd z, hs, fun h => key h ▸ hr h⟩

/-- The value on `E` is `K ⊗ π̄^* E` up to corrections, `K` the Koszul factorization with the
columns `Y₁ - Ad_{g₁⁻¹ g₂} Y₂` above the diagonal and `Ad_{g₁}⁻¹ X` below it. -/
theorem koszul_value (E : ReducedFactorization n) :
    ∃ P : WholeFactorization n, IsKoszulProduct E P ∧
      Nonempty ((knorrerFunctor n).obj ((CategoryTheory.Quotient.functor _).obj E) ≅
        (CategoryTheory.Quotient.functor _).obj P) := by
  obtain ⟨P, hP, e, hd, hs, hr, hc⟩ := exists_rightAdjoint_corrections E (upperAdjunction n)
  exact ⟨P, ⟨e, hasKoszulForm_iff.2 ⟨hd, hs, hr⟩,
    fun T hT z r h => h.reducedPart_eq ▸ hc T hT z⟩, hP⟩

/-- A factorization with a finite-dimensional representation goes to one with a finite-dimensional
representation, up to isomorphism: the functor restricts to the finite-dimensional factorizations
of the source. -/
theorem finite_value (E : ReducedFactorization n) [Module.Finite ℂ E.carrier] :
    ∃ P : WholeFactorization n, Module.Finite ℂ P.carrier ∧
      Nonempty ((knorrerFunctor n).obj ((CategoryTheory.Quotient.functor _).obj E) ≅
        (CategoryTheory.Quotient.functor _).obj P) := by
  obtain ⟨P, ⟨e, -⟩, h⟩ := koszul_value E
  have : Module.Finite ℂ (ExteriorAlgebra ℂ (Root n 1 → ℂ)) :=
    .of_basis (Pi.basisFun ℂ (Root n 1)).ExteriorAlgebra
  exact ⟨P, Module.Finite.equiv e, h⟩

/-- In such a product no correction along a root of the first copy of the Borel subgroup
vanishes. -/
theorem IsKoszulProduct.diff_ne_zero {E : ReducedFactorization n} [Nontrivial E.carrier]
    {P : WholeFactorization n} (h : IsKoszulProduct E P) {a : Root n 2} (ha : a.copy = 0) :
    P.diff {a} ≠ 0 := by
  obtain ⟨e, ⟨hd, -, hr⟩, -⟩ := h
  refine diff_root_ne_zero e ha (fun t ω w => ?_) fun z w => ⟨E.diff ∅ (reducedPart z) w, ?_⟩
  · let h : EquivGroup (GL (Fin n) ℂ) n 2 := rootSubgroup a t
    have h₁ k : (h.2.1 0 : GL (Fin n) ℂ).val k k = 1 := by
      have hne : ¬(a.row = k ∧ a.col = k) := fun e => a.row_lt_col.ne (e.1.trans e.2.symm)
      simp [h, rootSubgroup, ha, Matrix.transvection, hne]
    have h₂ : LinearMap.mulLeft ℂ (fun _ : Root n 1 => (1 : ℂ) * 1⁻¹ * h.2.2.1 ^ 2 * h.2.2.2) =
        LinearMap.id := by
      ext
      simp [h, rootSubgroup]
    have h₃ := hr h ω w
    simp only [h₁] at h₃
    rwa [h₂, ExteriorAlgebra.map_id] at h₃
  · have h₁ : koszulDifferential z 1 = ExteriorAlgebra.ι ℂ (knorrerColumns z).1 := by
      show _ * 1 + CliffordAlgebra.contractLeft _ 1 = _
      rw [mul_one, CliffordAlgebra.contractLeft_one, add_zero]
      rfl
    rw [hd z _ (isImage_reducedPart z), h₁, map_one]

/-- The corrections of the value do not vanish. -/
theorem koszul_value_diff_ne (E : ReducedFactorization n) [Nontrivial E.carrier] :
    ∃ P : WholeFactorization n, IsKoszulProduct E P ∧
      (∀ a : Root n 2, a.copy = 0 → P.diff {a} ≠ 0) ∧
        Nonempty ((knorrerFunctor n).obj ((CategoryTheory.Quotient.functor _).obj E) ≅
          (CategoryTheory.Quotient.functor _).obj P) :=
  let ⟨P, h, i⟩ := koszul_value E
  ⟨P, h, fun _ => h.diff_ne_zero, i⟩

/-! ### The push-forward by extensions and lifts -/

/-- The point `r` is the image `π_y z`: the matrix `Ad_{g₁}⁻¹ X` is upper triangular, and `r` is
`(Ad_{g₁}⁻¹ X, g₁⁻¹ g₂, Y₂)`. -/
def IsUpperImage (z : ConfigPoint n 2) (r : ReducedPoint n) : Prop :=
  r.X = ((z.g 0)⁻¹).val * z.X * (z.g 0).val ∧ r.g = (z.g 0)⁻¹ * z.g 1 ∧ r.Y = z.Y 1

/-- By `e` the factorization `P` is an extension of `π_y^* E` to `𝒳_2`: it is `K ⊗ π̄^* E` up to
corrections, and on the parts without generators of `K` these restrict to those of `π_y^* E`. -/
def IsExtension (E : ReducedFactorization n) (P : WholeFactorization n)
    (e : ExteriorAlgebra ℂ (Root n 1 → ℂ) ⊗[ℂ] E.carrier ≃ₗ[ℂ] P.carrier) : Prop :=
  HasKoszulForm E P e ∧ ∀ T ≠ ∅, ∀ z r, IsUpperImage z r → ∀ v,
    scalarPart _ _ (e.symm (P.diff T z v)) = E.diff T r (scalarPart _ _ (e.symm v))

section Lifts

variable {E E' : ReducedFactorization n} {P P' : WholeFactorization n}
  {e : ExteriorAlgebra ℂ (Root n 1 → ℂ) ⊗[ℂ] E.carrier ≃ₗ[ℂ] P.carrier}
  {e' : ExteriorAlgebra ℂ (Root n 1 → ℂ) ⊗[ℂ] E'.carrier ≃ₗ[ℂ] P'.carrier}

variable (e e') in
/-- The map `f` of extensions is a lift of `π_y^* φ`: on the parts without generators of `K` it
restricts to `π_y^* φ`. -/
def IsLift (φ : E ⟶ E') (f : P ⟶ P') : Prop :=
  ∀ T z r, IsUpperImage z r → ∀ v,
    scalarPart _ _ (e'.symm (f.field T z v)) = φ.field T r (scalarPart _ _ (e.symm v))

theorem IsUpperImage.exists_eq {z : ConfigPoint n 2} {r : ReducedPoint n} (h : IsUpperImage z r) :
    ∃ y : (upperSpace n).Point, y.1 = z ∧ reducedPoint y = r :=
  ⟨⟨z, fun i j hij => (congrFun (congrFun h.1 i) j).symm.trans (r.upper hij)⟩, rfl,
    ReducedPoint.ext h.1.symm h.2.1.symm h.2.2.symm⟩

theorem IsExtension.isKoszulProduct (h : IsExtension E P e) :
    FurtherNotions.OblomkovRozansky.IsKoszulProduct (E := upperPullbackObj E) e :=
  isKoszulProduct_upperPullbackObj (hasKoszulForm_iff.1 h.1)

theorem IsExtension.diff (h : IsExtension E P e) (T) (hT : T ≠ ∅) (z : (upperSpace n).Point) (v) :
    scalarPart _ _ (e.symm (P.diff T z.1 v)) =
      (upperPullbackObj E).diff T z (scalarPart _ _ (e.symm v)) :=
  h.2 T hT z.1 (reducedPoint z) ⟨rfl, rfl, rfl⟩ v

theorem isLift_iff (h : IsExtension E P e) (h' : IsExtension E' P' e') (φ : E ⟶ E') (f : P ⟶ P') :
    IsLift e e' φ f ↔
      (upperInclusion n).pullbackMap f ≫ (isConstantMap_scalarPart h'.isKoszulProduct h'.diff).hom =
        (isConstantMap_scalarPart h.isKoszulProduct h.diff).hom ≫ upperPullbackMap φ := by
  refine Iff.trans ?_ (pullbackMap_comp_eq_iff _ _ (upperPullbackMap φ) f).symm
  refine ⟨fun hf T z => hf T z.1 (reducedPoint z) ⟨rfl, rfl, rfl⟩, fun hf T z r hr => ?_⟩
  obtain ⟨y, rfl, rfl⟩ := hr.exists_eq
  exact hf T y

theorem IsExtension.universal (h : IsExtension E P e) :
    IsUniversalProjection (upperInclusion n) P (upperPullbackObj E)
      (scalarPart _ _ ∘ₗ e.symm.toLinearMap) :=
  isUniversalProjection_scalarPart h.isKoszulProduct h.diff

theorem IsExtension.exists_isLift (h : IsExtension E P e) (h' : IsExtension E' P' e') (φ : E ⟶ E') :
    ∃ f, IsLift e e' φ f :=
  (exists_pullbackMap_comp_eq h'.isKoszulProduct h'.diff _).imp fun f => (isLift_iff h h' φ f).2

end Lifts

/-- Every extension of `π_y^* E` is the value on `E`, whatever its corrections are. -/
theorem extension_value (E : ReducedFactorization n) (P : WholeFactorization n)
    (h : ∃ e, IsExtension E P e) :
    Nonempty ((knorrerFunctor n).obj ((CategoryTheory.Quotient.functor _).obj E) ≅
      (CategoryTheory.Quotient.functor _).obj P) :=
  let ⟨_, h⟩ := h
  ⟨(knorrerIso h.universal).symm⟩

/-- The functor `Ψ` takes each factorization to an extension of its pullback along `π_y`, and each
map to the class of a lift. -/
def IsExtensionFunctor (Ψ : ReducedCategory n ⥤ ConvolutionCategory n) : Prop :=
  ∃ e : ∀ E, ExteriorAlgebra ℂ (Root n 1 → ℂ) ⊗[ℂ] E.as.carrier ≃ₗ[ℂ] (Ψ.obj E).as.carrier,
    (∀ E, IsExtension E.as (Ψ.obj E).as (e E)) ∧
      ∀ E E' (φ : E.as ⟶ E'.as), ∃ f : (Ψ.obj E).as ⟶ (Ψ.obj E').as, IsLift (e E) (e E') φ f ∧
        Ψ.map ((CategoryTheory.Quotient.functor _).map φ) =
          (CategoryTheory.Quotient.functor _).map f

theorem exists_isExtension (E : ReducedFactorization n) :
    ∃ (P : WholeFactorization n) (e : _), IsExtension E P e := by
  obtain ⟨P, ⟨e, h, hc⟩, -⟩ := koszul_value E
  exact ⟨P, e, h, fun T hT z r hr =>
    (hc T hT z r ⟨fun i j _ => congrFun (congrFun hr.1 i) j, hr.2⟩).1⟩

/-- There is such a functor. -/
theorem exists_extensionFunctor :
    ∃ Ψ : ReducedCategory n ⥤ ConvolutionCategory n, IsExtensionFunctor Ψ := by
  obtain ⟨Ψ, q, ⟨h, hΨ⟩, hp⟩ := exists_isLiftFunctor (n := n)
    (fun E P q => ∃ e, IsExtension E P e ∧ q = scalarPart _ _ ∘ₗ e.symm.toLinearMap) fun E => by
      obtain ⟨P, e, h⟩ := exists_isExtension E
      exact ⟨P, scalarPart _ _ ∘ₗ e.symm.toLinearMap, ⟨e, h, rfl⟩, h.universal⟩
  choose e he hq using hp
  obtain rfl : q = fun E => scalarPart _ _ ∘ₗ (e E).symm.toLinearMap := funext hq
  refine ⟨Ψ, e, he, fun E E' φ => ?_⟩
  obtain ⟨f, hf⟩ := (he E).exists_isLift (he E') φ
  refine ⟨f, hf, ((h E').snd _).1 ((hΨ _).trans ?_)⟩
  exact congrArg (CategoryTheory.Quotient.functor _).map
    ((isLift_iff (he E) (he E') φ f).1 hf).symm

/-- Every such functor is the Knörrer functor. -/
theorem extensionFunctor_iso (Ψ : ReducedCategory n ⥤ ConvolutionCategory n)
    (h : IsExtensionFunctor Ψ) : Nonempty (Ψ ≅ knorrerFunctor n) := by
  obtain ⟨e, he, hφ⟩ := h
  refine IsLiftFunctor.nonempty_iso (q := fun E => scalarPart _ _ ∘ₗ (e E).symm.toLinearMap)
    ⟨fun E => (he E).universal, fun {E E'} φ => ?_⟩
  obtain ⟨φ, rfl⟩ := (CategoryTheory.Quotient.functor _).map_surjective φ
  obtain ⟨f, hf, e'⟩ := hφ E E' φ
  rw [e']
  exact congrArg (CategoryTheory.Quotient.functor _).map ((isLift_iff (he E) (he E') φ f).1 hf)

/-- The images `r` and `r'` of `z = (X, g₁, Y₁, g₂, Y₂, g₃, Y₃)` in the reduced space.  With
`g₁₂ = g₁⁻¹ g₂`, `g₂₃ = g₂⁻¹ g₃` and `X̃ = Ad_{g₁}⁻¹(X)₊` these are
`r = (X̃, g₁₂, Ad_{g₂₃}(Y₃)₊₊)` and `r' = (Ad_{g₁₂}⁻¹(X̃)₊, g₂₃, Y₃)`. -/
def AreImages (z : ConfigPoint n 3) (r r' : ReducedPoint n) : Prop :=
  (∀ i j, i ≤ j → r.X i j = (((z.g 0)⁻¹).val * z.X * (z.g 0).val) i j) ∧
    r.g = (z.g 0)⁻¹ * z.g 1 ∧ (∀ i j, i < j → r.Y i j = (r'.g.val * z.Y 2 * (r'.g⁻¹).val) i j) ∧
    (∀ i j, i ≤ j → r'.X i j = ((r.g⁻¹).val * r.X * r.g.val) i j) ∧
    r'.g = (z.g 1)⁻¹ * z.g 2 ∧ r'.Y = z.Y 2

theorem AreImages.eq {z : ConfigPoint n 3} {r r' : ReducedPoint n} (h : AreImages z r r') :
    firstFactor z = r ∧ secondFactor z = r' := by
  obtain ⟨hX, hg, hY, hX', hg', hY'⟩ := h
  have e : firstFactor z = r := by
    refine ReducedPoint.ext (Matrix.ext fun i j => ?_) hg.symm (Matrix.ext fun i j => ?_)
    · show (if j < i then 0 else slicedMatrix ((proj12 n).toFun z) i j) = r.X i j
      split_ifs with hij
      exacts [(r.upper hij).symm, (hX i j (not_lt.1 hij)).symm]
    · rw [hg'] at hY
      show (if i < j then _ else 0) = r.Y i j
      split_ifs with hij
      exacts [(hY i j hij).symm, (r.strictlyUpper i j (not_lt.1 hij)).symm]
  refine ⟨e, ReducedPoint.ext (Matrix.ext fun i j => ?_) hg'.symm hY'.symm⟩
  rw [hg, ← e] at hX'
  show (if j < i then 0 else _) = r'.X i j
  split_ifs with hij
  exacts [(r'.upper hij).symm, (hX' i j (not_lt.1 hij)).symm]

/-- Row operations turn the kernel `π₁₂^* P ⊗ π₂₃^* P'` of the convolution of `P` and `P'` into the
product of `π₁₃^* K`, of `[Y₂ - Ad_{g₂₃}(Y₃)₊₊, 0]` and of `E` and `E'` at the images: the
differentials are conjugate by operators that depend regularly on the point, keep the parity and
commute with `G`, the tori and the scalings. -/
def IsFactoredKernel (E E' : ReducedFactorization n) (P P' : WholeFactorization n) : Prop :=
  ∃ (e : ExteriorAlgebra ℂ (Root n 1 → ℂ) ⊗[ℂ] E.carrier ≃ₗ[ℂ] P.carrier)
    (e' : ExteriorAlgebra ℂ (Root n 1 → ℂ) ⊗[ℂ] E'.carrier ≃ₗ[ℂ] P'.carrier)
    (D : ConfigPoint n 3 → Module.End ℂ (P.carrier ⊗[ℂ] P'.carrier)),
    RowEquivalent (convolutionKernel P P') ((convolutionKernel P P').diff ∅) D ∧
      ∀ z r r', AreImages z r r' → ∀ ω w ω' w', D z (e (ω ⊗ₜ w) ⊗ₜ e' (ω' ⊗ₜ w')) =
        e (koszulDifferential ((proj13 n).toMorphism.toFun z) ω ⊗ₜ w +
          CliffordAlgebra.involute ω ⊗ₜ E.diff ∅ r w) ⊗ₜ e' (ω' ⊗ₜ w') +
        e (CliffordAlgebra.involute ω ⊗ₜ E.sign w) ⊗ₜ
          e' ((ExteriorAlgebra.ι ℂ (fun a : Root n 1 =>
              (z.Y 1 - r'.g.val * z.Y 2 * (r'.g⁻¹).val) a.row a.col) * ω') ⊗ₜ w' +
            CliffordAlgebra.involute ω' ⊗ₜ E'.diff ∅ r' w')

/-- The convolution of two values has such a kernel, with the same `K` as the values themselves. -/
theorem kernel_value (E E' : ReducedFactorization n) : ∃ P P' : WholeFactorization n,
    IsFactoredKernel E E' P P' ∧
      Nonempty ((knorrerFunctor n).obj ((CategoryTheory.Quotient.functor _).obj E) ≅
        (CategoryTheory.Quotient.functor _).obj P) ∧
      Nonempty ((knorrerFunctor n).obj ((CategoryTheory.Quotient.functor _).obj E') ≅
        (CategoryTheory.Quotient.functor _).obj P') := by
  obtain ⟨P, hP, e, hd, hs, hr, -⟩ := exists_rightAdjoint_corrections E (upperAdjunction n)
  obtain ⟨P', hP', e', hd', hs', hr', -⟩ := exists_rightAdjoint_corrections E' (upperAdjunction n)
  refine ⟨P, P', ⟨e, e', factorDiff e e', rowEquivalent_factorDiff ⟨hd, hs, hr⟩ ⟨hd', hs', hr'⟩,
    fun z r r' h ω w ω' w' => ?_⟩, hP, hP'⟩
  obtain ⟨rfl, rfl⟩ := h.eq
  exact factorDiff_tmul ⟨hd, hs, hr⟩ z ω w ω' w'

/-- `E` is `[-y₂, x̃₂]` for `GL₂`, without corrections, where `y₂` is the entry of `Y` above the
diagonal and `x̃₂` that of `Ad_g⁻¹ X` below it. -/
def IsReducedPair (E : ReducedFactorization 2) : Prop :=
  ∃ e : E.carrier ≃ₗ[ℂ] ℂ × ℂ, (∀ v, e (E.sign v) = ((e v).1, -(e v).2)) ∧
    (∀ T ≠ ∅, E.diff T = 0) ∧ ∀ r v, e (E.diff ∅ r v) =
      (-r.Y 0 1 * (e v).2, ((r.g⁻¹).val * r.X * r.g.val) 1 0 * (e v).1)

/-- `P` is `[x̃₁, y₁] ⊗ [-y₂, x̃₂]` for `GL₂`, without corrections, where `y_k` is the entry of
`Y_k` above the diagonal and `x̃_k` that of `Ad_{g_k}⁻¹ X` below it. -/
def IsTensorPair (P : WholeFactorization 2) : Prop :=
  ∃ e : (ℂ × ℂ) ⊗[ℂ] (ℂ × ℂ) ≃ₗ[ℂ] P.carrier,
    (∀ p q, P.sign (e (p ⊗ₜ q)) = e ((p.1, -p.2) ⊗ₜ (q.1, -q.2))) ∧ (∀ T ≠ ∅, P.diff T = 0) ∧
      ∀ (z : ConfigPoint 2 2) p q, P.diff ∅ z (e (p ⊗ₜ q)) =
        e (((((z.g 0)⁻¹).val * z.X * (z.g 0).val) 1 0 * p.2, z.Y 0 0 1 * p.1) ⊗ₜ q +
          (p.1, -p.2) ⊗ₜ (-z.Y 1 0 1 * q.2, (((z.g 1)⁻¹).val * z.X * (z.g 1).val) 1 0 * q.1))

/-- For `GL₂` the functor takes `[-y₂, x̃₂]` to `[x̃₁, y₁] ⊗ [-y₂, x̃₂]`. -/
theorem pair_value : ∃ (E : ReducedFactorization 2) (P : WholeFactorization 2),
    IsReducedPair E ∧ IsTensorPair P ∧
      Nonempty ((knorrerFunctor 2).obj ((CategoryTheory.Quotient.functor _).obj E) ≅
        (CategoryTheory.Quotient.functor _).obj P) :=
  ⟨KnorrerPair.reducedPair, KnorrerPair.tensorPair,
    ⟨LinearEquiv.refl ℂ (ℂ × ℂ), fun _ => rfl, KnorrerPair.reducedPair_diff_ne,
      KnorrerPair.reducedPair_diff⟩,
    ⟨LinearEquiv.refl ℂ ((ℂ × ℂ) ⊗[ℂ] (ℂ × ℂ)), fun _ _ => rfl,
      fun _ => KnorrerPair.tensorPair_diff_ne, KnorrerPair.tensorPair_diff⟩,
    KnorrerPair.nonempty_rightAdjoint_iso (upperAdjunction 2)⟩

theorem mem_upperLocus_one (z : (configurationSpace 1 2).Point) : z ∈ upperLocus 1 :=
  fun i j hij => absurd hij (by simp [Subsingleton.elim i j])

theorem slicedMatrix_one (z : ConfigPoint 1 2) : slicedMatrix z = z.X := by
  have h : z.X = z.X 0 0 • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    ext i j
    simp [Subsingleton.elim i 0, Subsingleton.elim j 0]
  rw [slicedMatrix, h, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Units.inv_mul]

/-- For `GL₁` the functor is the pullback along `(X, g₁, g₂) ↦ (X, g₁⁻¹ g₂)`. -/
theorem rankOne_value (E : ReducedFactorization 1) : ∃ P : WholeFactorization 1, IsPullback E P ∧
    Nonempty ((knorrerFunctor 1).obj ((CategoryTheory.Quotient.functor _).obj E) ≅
      (CategoryTheory.Quotient.functor _).obj P) := by
  refine ⟨(toWhole (configurationSpace 1 2) mem_upperLocus_one).pullbackObj (upperPullbackObj E),
    ⟨LinearEquiv.refl ℂ E.carrier, fun _ _ => rfl, fun _ => rfl, fun T z r hX hg v => ?_⟩,
    ⟨((upperAdjunction 1).rightAdjointUniq
      (wholeEquivalence (configurationSpace 1 2) mem_upperLocus_one (potential 1)).toAdjunction).app
        ((CategoryTheory.Quotient.functor _).obj (upperPullbackObj E))⟩⟩
  have h : (upperProjection 1).toFun ⟨z, mem_upperLocus_one z⟩ = r := ReducedPoint.ext
    ((slicedMatrix_one z).trans hX.symm) hg.symm (Matrix.ext fun i j =>
      (ConfigPoint.Y_strict z 1 i j (Subsingleton.elim j i).le).trans
        (r.strictlyUpper i j (Subsingleton.elim j i).le).symm)
  rw [← h]
  exact congrArg (fun f : E.carrier →ₗ[ℂ] E.carrier => f v)
    (comap_apply (toWhole (configurationSpace 1 2) mem_upperLocus_one) (upperPullbackObj E).diff
      T z)

end FurtherTheory.KnorrerFunctorSanity

end
