/-
Tests for defects between conformal nets.
-/
import Canon.ConformalNet.Defect
import Canon.ConformalNet.Trivial
import Canon.Lemmas.ConformalNet.CentralElement
import Canon.Lemmas.ConformalNet.DefectCovariance
import Canon.Lemmas.ConformalNet.Dual.DefectIso
import Canon.Lemmas.ConformalNet.Dual.Folded
import Canon.Lemmas.ConformalNet.Dual.FoldedDefect
import Canon.Lemmas.ConformalNet.Dual.IdentityDefect
import Canon.Lemmas.ConformalNet.ExchangeNet
import Canon.Lemmas.ConformalNet.TensorNet
import Canon.Lemmas.ConformalNet.TrivialEnds
import Canon.Lemmas.Supplements.ConformalNets.CarriedBack
import Canon.Lemmas.Supplements.ConformalNets.NegativeVacuum
import Canon.Lemmas.FurtherNotions.ConformalNets.ColourChange
import Canon.Lemmas.FurtherNotions.ConformalNets.DirectSumDefect
import Canon.Lemmas.FurtherNotions.ConformalNets.FiniteNet
import Canon.Lemmas.FurtherNotions.ConformalNets.WhiteKernel
import Canon.Lemmas.FurtherNotions.FockNet.Net
import Canon.Lemmas.FurtherNotions.VonNeumann.NormalHomLaws
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SmallExamples
import Canon.Lemmas.FieldTheoryResults.ConformalNets.TensorFinite.Irreducible
import Canon.Lemmas.VonNeumann.ScalarBimodule
import Canon.Lemmas.ConformalNet.SubsetNetMatrices
import Canon.Lemmas.ConformalNet.IntervalMaps
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Isotony.Evaluation

/-!
# Tests for defects

* The maps of a net are oriented homomorphisms; on the `2 × 2` matrices the identity is no
  antihomomorphism, the transposition is one and no homomorphism, and doubling is neither. A
  character that is not normal is none.
* The diagonal algebra `ℂ²` and the scalars are defects between trivial nets; a functor between
  these is a defect exactly when all intervals have the same algebra.
* White intervals side by side have commuting algebras in every functor that extends a local net,
  and so have black ones.
* Over irreducible nets the maps of white and of black intervals are injective, unless all algebras
  of the defect are zero; from a direct sum of conformal nets there is a nonzero defect without any
  injective map of white intervals. The evaluation, by which a finite net is dual to the opposite
  one, has injective maps of white intervals only if the net is irreducible, and so has a defect
  whose algebras are factors.
* What a white interval and the rest of a bicoloured one have in common is central. The centres of
  the two nets act centrally.
* Locality and strong additivity of a defect hold for all subintervals, whichever colours they have.
* With entries exchanged on the white side according to orientation, `ℂ²` is a functor from the
  exchange net to the trivial net which fails the vacuum sector axiom at the white end; with those
  of the black side exchanged it fails the axiom at the black end.
* The matrices, with intervals of one colour acting by diagonal ones, are no defect: locality fails.
* A diffeomorphism that is the identity near the ends acts on a defect by an inner automorphism.
* Two defects between the same nets have a direct sum, formed interval by interval.
* The vacuum sector axiom holds for intervals oriented against their coordinate as well.
* The identity defect of a conformal net is a defect, and its two colours generate it, while those
  of `ℂ²` do not, nor can its halves at the colour change. For the Fock net the algebras of the
  identity defect grow with the interval.
* The identity defect is the net on intervals oriented as their coordinate and the net of the
  reversed interval on the others, with the maps of the net between them and from both colours;
  that of the exchange net exchanges the entries on reversal.
* Isomorphism of defects is an equivalence relation, and the exchange of the entries is an
  automorphism of the defect `ℂ²`, the same on all intervals. An isomorphism keeps scalars scalar,
  and fixes all of a defect that the white or the black intervals exhaust.
* The natural isomorphisms of defects that restrict to given isomorphisms of the nets are the
  isomorphisms over fixed nets to the target carried back.
-/

noncomputable section

namespace ConformalNet.DefectTests

open VonNeumannAlgebra VonNeumannAlgebra.Plane Exchange

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

variable {A B : Net}

/-- The identification of an interval with the reversed one goes to an antihomomorphism. -/
theorem isOrientedHom_flip (A : Net) (I : Interval) : IsOrientedHom False (A.map I.flip) := by
  have hn : ¬ I.flip.IsPreserving := fun hp => by
    have h : -I.lo < -I.hi := hp (Interval.Emb.lo_lt_hi I)
    linarith [I.lt]
  exact ⟨A.map_one _, A.map_star _, False.elim, fun _ => A.map_mul_rev _ hn, A.map_normal _⟩

/-- The algebra of all operators on `ℂ²`. -/
def planeAlg : VonNeumannAlgCat.{0} := { space := Space, alg := allOperators Space }

/-- The identity of the matrices is a homomorphism. -/
theorem isOrientedHom_id :
    IsOrientedHom (M := planeAlg) (N := planeAlg) True (LinearMap.id : _ →ₗ[ℂ] planeAlg.Elements) :=
  ⟨rfl, fun _ => rfl, fun _ _ _ => rfl, fun h => absurd trivial h,
    (NormalStarAlgHom.id planeAlg.alg).isNormal⟩

/-- The identity of the matrices is no antihomomorphism. -/
theorem not_isOrientedHom_id :
    ¬ IsOrientedHom (M := planeAlg) (N := planeAlg) False
      (LinearMap.id : _ →ₗ[ℂ] planeAlg.Elements) := fun h =>
  first_mul_lift_ne (congrArg Subtype.val
    (h.map_mul_rev not_false ⟨first, mem_allOperators _⟩ ⟨lift, mem_allOperators _⟩))

/-- The transposition of the matrices is an antihomomorphism. -/
theorem exists_isOrientedHom_transpose :
    ∃ φ : planeAlg.Elements →ₗ[ℂ] planeAlg.Elements, IsOrientedHom False φ ∧
      ∀ x, (φ x).1 = Plane.transpose x.1 := by
  refine ⟨{ toFun := fun x => ⟨Plane.transpose x.1, mem_allOperators (H := Space) _⟩
            map_add' := fun x y => Subtype.ext (map_add Plane.transpose x.1 y.1)
            map_smul' := fun c x => Subtype.ext (map_smul Plane.transpose c x.1) },
    ⟨Subtype.ext Plane.transpose_one, fun x => Subtype.ext (Plane.transpose_star x.1), False.elim,
      fun _ x y => Subtype.ext (Plane.transpose_mul x.1 y.1), ?_⟩, fun _ => rfl⟩
  exact isNormalMap_of_finiteDimensional (H := Space) (K := Space)
    (Plane.transpose.comp (allOperators Space).toStarSubalgebra.subtype.toAlgHom.toLinearMap)
    fun x => Plane.norm_transpose_le x.1

/-- Doubling is no oriented homomorphism for either orientation. -/
theorem not_isOrientedHom_two (p : Prop) :
    ¬ IsOrientedHom (M := planeAlg) (N := planeAlg) p
      ((2 : ℂ) • (LinearMap.id : _ →ₗ[ℂ] planeAlg.Elements)) := fun h => by
  have h1 : (2 : ℂ) • (1 : Space →L[ℂ] Space) = 1 := congrArg Subtype.val h.map_one
  have h2 := congrArg (fun a => mat a 0 0) h1
  simp [mat_smul] at h2

/-- Normality does not follow: a character of the diagonal operators that takes limits along a free
ultrafilter is a homomorphism of algebras with involution, but no oriented homomorphism. -/
theorem exists_not_isOrientedHom :
    ∃ (M : VonNeumannAlgCat.{0}) (φ : M.Elements →ₗ[ℂ] scalarAlgebra.Elements), φ 1 = 1 ∧
      (∀ x, φ (star x) = star (φ x)) ∧ (∀ x y, φ (x * y) = φ x * φ y) ∧
        ¬ IsOrientedHom True φ := by
  let c := (StarAlgHom.ofId ℂ (ℂ →L[ℂ] ℂ)).comp FurtherNotions.NormalHomLaws.singularCharacter
  refine ⟨{ space := lp (fun _ : ℕ => ℂ) 2, alg := DiagonalOperators.diagonal ℕ },
    { toFun := fun x => ⟨c x, Set.mem_univ _⟩
      map_add' := fun x y => Subtype.ext (map_add c x y)
      map_smul' := fun t x => Subtype.ext (map_smul c t x) },
    Subtype.ext (map_one c), fun x => Subtype.ext (map_star c x),
    fun x y => Subtype.ext (map_mul c x y), fun h => ?_⟩
  exact FurtherNotions.NormalHomLaws.not_isNormalMap_singularCharacter h.normal

/-- Two antihomomorphisms compose to a homomorphism. -/
theorem map_mul_comp_of_not {M N P : VonNeumannAlgCat.{0}} {φ : M.Elements →ₗ[ℂ] N.Elements}
    {ψ : N.Elements →ₗ[ℂ] P.Elements} (hφ : IsOrientedHom False φ) (hψ : IsOrientedHom False ψ)
    (x y : M.Elements) : ψ (φ (x * y)) = ψ (φ x) * ψ (φ y) := by
  rw [hφ.map_mul_rev not_false, hψ.map_mul_rev not_false]

/-- The constant defect of `ℂ²` between trivial nets. -/
def twoPoint : BicolouredNet Net.trivial Net.trivial where
  alg _ := alg
  map _ := diagPower false
  white _ := unitMap alg
  black _ := unitMap alg
  map_oriented _ := ⟨diagPower_one _, diagPower_star _, fun _ => diagPower_mul _,
    fun _ x y => (congrArg _ (diag_mul_comm x y)).trans (diagPower_mul _ y x),
    isNormalMap_diagPower _⟩
  white_oriented _ := ⟨unitMap_one _, unitMap_star _, fun _ => unitMap_mul _,
    fun _ => unitMap_mul_rev _, isNormalMap_unitMap _⟩
  black_oriented _ := ⟨unitMap_one _, unitMap_star _, fun _ => unitMap_mul _,
    fun _ => unitMap_mul_rev _, isNormalMap_unitMap _⟩
  map_injective _ := diagPower_injective _
  map_id _ _ := rfl
  map_comp _ _ _ := rfl
  white_comp _ _ _ := rfl
  black_comp _ _ _ := rfl
  map_white _ _ _ := rfl
  map_black _ _ _ := rfl

/-- **A functor between trivial nets is a defect exactly when it is constant**: by strong additivity
an interval has the algebra of each smaller one. -/
theorem isDefect_iff_surjective {D : BicolouredNet Net.trivial Net.trivial}
    (hs : ∀ I, TopologicalSpace.SeparableSpace (D.alg I).space) :
    D.IsDefect ↔ ∀ {I J : BiInterval} (f : BiInterval.Emb I J), Function.Surjective (D.map f) :=
  BicolouredNet.isDefect_iff_surjective hs

/-- The defect `ℂ²` satisfies the axioms. -/
theorem isDefect_twoPoint : twoPoint.IsDefect :=
  (isDefect_iff_surjective fun _ => inferInstanceAs (TopologicalSpace.SeparableSpace Space)).2
    fun _ x => ⟨x, rfl⟩

/-- **A defect need not be generated by its two colours**: those of `ℂ²` give the scalars alone. A
white or a black interval in a bicoloured one avoids the colour change, so no two of them cover. -/
theorem not_isGeneratedBy_twoPoint (I : BiInterval) :
    ¬ (twoPoint.alg I).alg.IsGeneratedBy
      ((⋃ (K : Interval) (g : BiInterval.WhiteEmb K I), Set.range fun x => (twoPoint.white g x).1) ∪
        ⋃ (K : Interval) (g : BiInterval.BlackEmb K I),
          Set.range fun x => (twoPoint.black g x).1) := by
  intro h
  have hs (x : scalarAlgebra.Elements) : (unitMap alg x).1 ∈ (allOperators Space).commutant :=
    mem_commutant_iff.2 fun y _ => by
      show y * (value x • 1) = (value x • 1) * y
      rw [mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
  have hf : diag ≤ (allOperators Space).commutant := by
    refine h.2 ?_
    rintro _ (h | h) <;> simp only [Set.mem_iUnion] at h <;> obtain ⟨K, g, x, rfl⟩ := h <;>
      exact hs x
  exact first_mul_lift_ne
    (mem_commutant_iff.1 (hf first_mem_diag) lift (mem_allOperators _)).symm

/-- **Nor need the halves that meet at the colour change generate**: they are no subintervals, as
the colours are to be the same in the smaller interval. For the defect `ℂ²`, which is the sum of two
identity defects, no unital maps from algebras of the two nets have enough values. -/
theorem exists_isDefect_not_isGeneratedBy_halves :
    ∃ D : BicolouredNet Net.trivial Net.trivial, D.IsDefect ∧
      ∀ (I : BiInterval) {K L : Interval}
        (φ : (Net.trivial.alg K).Elements →ₗ[ℂ] (D.alg I).Elements)
        (ψ : (Net.trivial.alg L).Elements →ₗ[ℂ] (D.alg I).Elements), φ 1 = 1 → ψ 1 = 1 →
        ¬ (D.alg I).alg.IsGeneratedBy
          (Set.range (fun x => (φ x).1) ∪ Set.range fun y => (ψ y).1) := by
  refine ⟨twoPoint, isDefect_twoPoint, fun I K L φ ψ hφ hψ h => ?_⟩
  have hs {χ : scalarAlgebra.Elements →ₗ[ℂ] alg.Elements} (hχ : χ 1 = 1)
      (x : scalarAlgebra.Elements) : (χ x).1 ∈ (allOperators Space).commutant :=
    mem_commutant_iff.2 fun y _ => by
      obtain ⟨c, hc⟩ : ∃ c : ℂ, x = c • (1 : scalarAlgebra.Elements) := ScalarBimodule.isScalar x
      have hx : (χ x).1 = c • (1 : Space →L[ℂ] Space) := by
        rw [hc, χ.map_smul, hχ]
        rfl
      rw [hx, mul_smul_comm, smul_mul_assoc, one_mul, mul_one]
  have hf : diag ≤ (allOperators Space).commutant := by
    refine h.2 ?_
    rintro _ (⟨x, rfl⟩ | ⟨x, rfl⟩)
    exacts [hs hφ x, hs hψ x]
  exact first_mul_lift_ne
    (mem_commutant_iff.1 (hf first_mem_diag) lift (mem_allOperators _)).symm

/-- The identity defect of the trivial net is a defect. -/
theorem isDefect_identity_trivial : (BicolouredNet.identity Net.trivial).IsDefect :=
  (isDefect_iff_surjective fun _ => inferInstanceAs (TopologicalSpace.SeparableSpace ℂ)).2
    fun _ => Function.surjective_id

/-- With entries exchanged on the white side by orientation, `ℂ²` is a defect from the exchange
net to the trivial net. -/
def oriented : BicolouredNet Exchange.net Net.trivial where
  alg _ := alg
  map f := diagPower (bit f.IsPreserving)
  white g := diagPower (bit g.IsPreserving)
  black _ := unitMap alg
  map_oriented f := ⟨diagPower_one _, diagPower_star _, fun _ => diagPower_mul _,
    fun _ x y => (congrArg _ (diag_mul_comm x y)).trans (diagPower_mul _ y x),
    isNormalMap_diagPower _⟩
  white_oriented g := ⟨diagPower_one _, diagPower_star _, fun _ => diagPower_mul _,
    fun _ x y => (congrArg _ (diag_mul_comm x y)).trans (diagPower_mul _ y x),
    isNormalMap_diagPower _⟩
  black_oriented _ := ⟨unitMap_one _, unitMap_star _, fun _ => unitMap_mul _,
    fun _ => unitMap_mul_rev _, isNormalMap_unitMap _⟩
  map_injective f := diagPower_injective _
  map_id I x := by
    rw [bit_of (show (BiInterval.Emb.id I).IsPreserving from rfl)]
    rfl
  map_comp g f x := by
    rw [bit_iff (isPreserving_comp_bi g f)]
    exact (diagPower_diagPower _ _ x).symm
  white_comp g f x := by
    rw [bit_iff (isPreserving_white_comp g f)]
    exact (diagPower_diagPower _ _ x).symm
  black_comp _ _ _ := rfl
  map_white f g x := by
    rw [bit_iff (isPreserving_compWhite f g)]
    exact (diagPower_diagPower _ _ x).symm
  map_black f g x := by
    show unitMap alg x = diagPower (bit f.IsPreserving) (value x • 1)
    rw [map_smul, diagPower_one]
    rfl

/-- The mirror image: `ℂ²`, with entries exchanged on the black side by orientation, from the
trivial net to the exchange net. -/
def orientedBlack : BicolouredNet Net.trivial Exchange.net where
  alg _ := alg
  map f := diagPower (bit f.IsPreserving)
  white _ := unitMap alg
  black g := diagPower (bit g.IsPreserving)
  map_oriented f := ⟨diagPower_one _, diagPower_star _, fun _ => diagPower_mul _,
    fun _ x y => (congrArg _ (diag_mul_comm x y)).trans (diagPower_mul _ y x),
    isNormalMap_diagPower _⟩
  white_oriented _ := ⟨unitMap_one _, unitMap_star _, fun _ => unitMap_mul _,
    fun _ => unitMap_mul_rev _, isNormalMap_unitMap _⟩
  black_oriented g := ⟨diagPower_one _, diagPower_star _, fun _ => diagPower_mul _,
    fun _ x y => (congrArg _ (diag_mul_comm x y)).trans (diagPower_mul _ y x),
    isNormalMap_diagPower _⟩
  map_injective f := diagPower_injective _
  map_id I x := by
    rw [bit_of (show (BiInterval.Emb.id I).IsPreserving from rfl)]
    rfl
  map_comp g f x := by
    rw [bit_iff (isPreserving_comp_bi g f)]
    exact (diagPower_diagPower _ _ x).symm
  white_comp _ _ _ := rfl
  black_comp g f x := by
    rw [bit_iff (BiInterval.BlackEmb.isPreserving_comp g f)]
    exact (diagPower_diagPower _ _ x).symm
  map_white f g x := by
    show unitMap alg x = diagPower (bit f.IsPreserving) (value x • 1)
    rw [map_smul, diagPower_one]
    rfl
  map_black f g x := by
    rw [bit_iff (BiInterval.Emb.isPreserving_compBlack f g)]
    exact (diagPower_diagPower _ _ x).symm

/-- The two actions of an interval on the diagonal operators do not extend to its double in the
exchange net: the reflection exchanges the entries while the two actions agree. -/
theorem not_extendsToDouble {J D : Interval} {p : Prop} (hp : p) {σ τ : Interval.Emb J D}
    (hσ : σ.IsPreserving) (hτ : ¬ τ.IsPreserving) :
    ¬ Exchange.net.ExtendsToDouble alg (diagPower (bit p)) σ τ := by
  rintro ⟨S, Φ, -, h₁, h₂⟩
  have e (x : alg.Elements) : diagPower (bit p) x = x := by
    rw [bit_of hp]
    rfl
  replace h₁ : Φ firstElement = S.rep firstElement := by
    have h : Φ (diagPower (bit σ.IsPreserving) firstElement) = _ := h₁ firstElement
    rwa [bit_of hσ, e] at h
  let w : alg.Elements := diagPower true firstElement
  replace h₂ : Φ w = S.rep firstElement := by
    have h : Φ (diagPower (bit τ.IsPreserving) firstElement) = _ := h₂ firstElement
    rwa [bit_of_not hτ, e, StandardForm.right_eq_rep_of_comm S diag_mul_comm] at h
  have h : Φ (firstElement + w) = S.rep (firstElement + firstElement) :=
    (map_add Φ _ _).trans ((congrArg₂ (· + ·) h₁ h₂).trans (map_add S.rep _ _).symm)
  rw [show firstElement + w = (1 : alg.Elements) from
    Subtype.ext (mat_injective (Matrix.ext fun i j => by
      show mat (first + swap first) i j = mat 1 i j
      fin_cases i <;> fin_cases j <;> simp [mat_add, mat_swap, first]))] at h
  replace h : S.rep (1 : alg.Elements) = S.rep (firstElement + firstElement) :=
    (map_one S.rep).trans ((map_one Φ).symm.trans h)
  have h' : (1 : Space →L[ℂ] Space) = first + first := congrArg Subtype.val (S.rep_injective h)
  simpa [mat_add, first] using congrArg (fun a => mat a 1 1) h'

/-- The vacuum sector axiom at the white end fails for `oriented`. -/
theorem not_isDefect_oriented : ¬ oriented.IsDefect := fun h =>
  not_extendsToDouble (iff_of_true (fun _ _ h => h) rfl) (fun _ _ h => h)
    (fun hp => by
      have h := hp (Interval.Emb.lo_lt_hi _)
      exact absurd (show (2 * (-1) - (-1) : ℝ) < 2 * (-1) - -(1 / 2) from h) (by norm_num))
    (h.vacuumSectorLo ⟨⟨-1, 1, by norm_num⟩, by norm_num, one_pos, true⟩ (m := -(1 / 2))
      (by norm_num) (by norm_num) rfl)

/-- The vacuum sector axiom at the black end fails for its mirror image. -/
theorem not_isDefect_orientedBlack : ¬ orientedBlack.IsDefect := fun h =>
  not_extendsToDouble (iff_of_true (fun _ _ h => h) rfl) (fun _ _ h => h)
    (fun hp => by
      have h := hp (Interval.Emb.lo_lt_hi _)
      exact absurd (show (2 * 1 - 1 / 2 : ℝ) < 2 * 1 - 1 from h) (by norm_num))
    (h.vacuumSectorHi ⟨⟨-1, 1, by norm_num⟩, by norm_num, one_pos, true⟩ (m := 1 / 2)
      (by norm_num) (by norm_num) rfl)

/-- A defect maps a unit to a unit from either colour. -/
theorem white_ne_zero (D : BicolouredNet A B) {K : Interval} {I : BiInterval}
    (g : BiInterval.WhiteEmb K I) [Nontrivial (D.alg I).space] : D.white g 1 ≠ 0 := fun h => by
  rw [(D.white_oriented g).map_one] at h
  exact one_ne_zero (α := (D.alg I).space →L[ℂ] (D.alg I).space) (congrArg Subtype.val h)

/-- The identification of a bicoloured interval with the oppositely oriented one reverses
products. -/
theorem map_flip_mul (D : BicolouredNet A B) (I : BiInterval) (x y : (D.alg I).Elements) :
    D.map I.flip (x * y) = D.map I.flip y * D.map I.flip x :=
  (D.map_oriented I.flip).map_mul_rev I.not_isPreserving_flip x y

/-- An embedding of bicoloured intervals with an inverse goes to a map with an inverse. -/
theorem map_map_of_comp_eq_id (D : BicolouredNet A B) {I J : BiInterval} (f : BiInterval.Emb I J)
    (g : BiInterval.Emb J I) (h : g.comp f = BiInterval.Emb.id I) (x : (D.alg I).Elements) :
    D.map g (D.map f x) = x := by
  rw [← D.map_comp, h, D.map_id]

/-- An element that an embedding sends to a scalar is that scalar. -/
theorem eq_smul_one_of_map (D : BicolouredNet A B) {I J : BiInterval} (f : BiInterval.Emb I J)
    (x : (D.alg I).Elements) (c : ℂ) (h : D.map f x = c • 1) : x = c • 1 :=
  D.map_injective f (by rw [h, map_smul, (D.map_oriented f).map_one])

/-- Over irreducible nets the maps of intervals of one colour are injective. -/
theorem injective_white_black (D : BicolouredNet A B) (hA : A.IsIrreducible)
    (hB : B.IsIrreducible) {I : BiInterval} [Nontrivial (D.alg I).space] :
    (∀ {K : Interval} (g : BiInterval.WhiteEmb K I), Function.Injective (D.white g)) ∧
      ∀ {K : Interval} (g : BiInterval.BlackEmb K I), Function.Injective (D.black g) :=
  ⟨FurtherNotions.ConformalNets.injective_white D hA, FurtherNotions.ConformalNets.injective_black D hB⟩

/-- If one algebra of a defect is zero, all of them are: two intervals have a common part. -/
theorem subsingleton_alg (D : BicolouredNet A B) {I : BiInterval}
    (h : Subsingleton (D.alg I).space) (J : BiInterval) : Subsingleton (D.alg J).space := by
  let K : BiInterval := ⟨⟨max I.lo J.lo, min I.hi J.hi,
    (max_lt I.lo_neg J.lo_neg).trans (lt_min I.hi_pos J.hi_pos)⟩, max_lt I.lo_neg J.lo_neg,
    lt_min I.hi_pos J.hi_pos, true⟩
  let f : BiInterval.Emb K I := .incl (le_max_left _ _) (min_le_left _ _)
  let g : BiInterval.Emb K J := .incl (le_max_right _ _) (min_le_right _ _)
  have h₁ : (1 : (D.alg K).Elements) = 0 :=
    D.map_injective f (Subtype.ext (ContinuousLinearMap.ext fun _ => h.elim _ _))
  have h₂ : (1 : (D.alg J).Elements) = 0 := by
    rw [← (D.map_oriented g).map_one, h₁, map_zero]
  exact ⟨fun v w => sub_eq_zero.1 (DFunLike.congr_fun (congrArg Subtype.val h₂) (v - w))⟩

/-- **Between irreducible nets only the zero defect has a kernel on an interval of one colour.** -/
theorem subsingleton_of_not_injective (D : BicolouredNet A B) (hA : A.IsIrreducible)
    (hB : B.IsIrreducible) {K : Interval} {I : BiInterval}
    (h : (∃ g : BiInterval.WhiteEmb K I, ¬ Function.Injective (D.white g)) ∨
      ∃ g : BiInterval.BlackEmb K I, ¬ Function.Injective (D.black g)) (J : BiInterval) :
    Subsingleton (D.alg J).space := by
  refine subsingleton_alg D (I := I) (not_nontrivial_iff_subsingleton.1 fun _ => ?_) J
  rcases h with ⟨g, hg⟩ | ⟨g, hg⟩
  exacts [hg (FurtherNotions.ConformalNets.injective_white D hA g),
    hg (FurtherNotions.ConformalNets.injective_black D hB g)]

/-- **Isotony does not extend to the intervals of one colour**: a defect between conformal nets can
have a kernel on every white interval. -/
theorem exists_isDefect_not_injective_white :
    ∃ (A B : Net) (D : BicolouredNet A B), A.IsConformal ∧ B.IsConformal ∧ D.IsDefect ∧
      (∀ I, Nontrivial (D.alg I).space) ∧
        ∀ {K : Interval} {I : BiInterval} (g : BiInterval.WhiteEmb K I),
          ¬ Function.Injective (D.white g) :=
  FurtherNotions.ConformalNets.exists_isDefect_not_injective_white

/-- **Isotony does not extend to the intervals of one colour**: the evaluation defect, by which the
sum of two trivial nets is dual to the opposite net, has a kernel on every white interval. -/
theorem exists_isEvaluation_not_injective_white :
    ∃ (T : Net) (τ : Net.TensorProduct SmallNets.twoPointNet SmallNets.twoPointNet.reverse T)
      (r : BicolouredNet T Net.trivial), Net.IsEvaluation τ r ∧ r.IsDefect ∧
        ∀ {K : Interval} {I : BiInterval} (g : BiInterval.WhiteEmb K I),
          ¬ Function.Injective (r.white g) := by
  have hA := FieldTheoryResults.ConformalNets.SmallExamples.isConformal_twoPointNet
  obtain ⟨T, ⟨τ⟩⟩ := Net.exists_tensorProduct SmallNets.twoPointNet SmallNets.twoPointNet.reverse
  obtain ⟨r, hr⟩ := Net.exists_isEvaluation hA τ
  refine ⟨T, τ, r, hr, hr.isDefect hA, fun {K I} g hg => ?_⟩
  obtain ⟨e, he, -, h₁, h₂⟩ := hr
  -- a projection of either factor acts in the same way
  let p : (SmallNets.twoPointNet.alg K).Elements := ⟨first, first_mem_diag⟩
  obtain ⟨a, ha⟩ := (τ.bijective K).2 (leftFactor _ p)
  obtain ⟨b, hb⟩ := (τ.bijective K).2 (rightFactor _ p)
  have hab : a = b := hg ((he I).1 ((h₁ g (BiInterval.whiteInPlace g) (fun _ => rfl) a p ha).trans
    (h₂ g (BiInterval.whiteMirror g) (fun _ => rfl) b p hb).symm))
  have h : (leftFactor _ p : (spatialTensor _ _).toStarSubalgebra) = rightFactor _ p :=
    ha.symm.trans ((congrArg (τ.iso K).toStarAlgHom hab).trans hb)
  let v : Space := EuclideanSpace.single 0 1
  let w : Space := EuclideanSpace.single 1 1
  have hv : first v = v := by
    ext i; fin_cases i <;> simp [first, op, v, Matrix.diagonal]
  have hw : first w = 0 := by
    ext i; fin_cases i <;> simp [first, op, w, Matrix.diagonal]
  have h' : tensorVector (first v) w = tensorVector v (first w) :=
    (leftAmp_tensorVector first v w).symm.trans
      ((congrArg (fun T : (spatialTensor diag diag).toStarSubalgebra => T.1 (tensorVector v w))
        h).trans (rightAmp_tensorVector first v w))
  have h₀ : ‖v‖ * ‖w‖ = ‖v‖ * ‖(0 : Space)‖ := by
    rw [← HilbertTensor.norm_tensorVector, ← HilbertTensor.norm_tensorVector, ← hw, ← h', hv]
  simp [v, w] at h₀

/-- **Inner covariance**: a diffeomorphism of a bicoloured interval that is the identity near the
ends acts on a defect between nets with the axioms by an inner automorphism. -/
theorem exists_unitary_map (D : BicolouredNet A B) (hD : D.IsDefect) (hA : A.SatisfiesAxioms)
    (hB : B.SatisfiesAxioms) {I : BiInterval} (f : BiInterval.Emb I I)
    (hf : f.toEmb.range = I.toInterval.carrier)
    (h : ∃ ε > (0 : ℝ), ∀ x : I.toInterval.carrier,
      (x : ℝ) < I.lo + ε ∨ I.hi - ε < (x : ℝ) → f.toFun x = x) :
    ∃ u ∈ unitary (D.alg I).Elements, ∀ x, D.map f x = u * x * star u :=
  hD.innerCovariance hA hB hf h

/-- **The identity defect of every conformal net is a defect.** -/
theorem isDefect_identity (A : Net) (hA : A.IsConformal) : (BicolouredNet.identity A).IsDefect :=
  hA.isDefect_identity

/-- **The two colours generate the identity defect of a conformal net**: nothing is put in at the
colour change. -/
theorem isGeneratedBy_identity (A : Net) (hA : A.IsConformal) (I : BiInterval) :
    ((BicolouredNet.identity A).alg I).alg.IsGeneratedBy
      ((⋃ (K : Interval) (g : BiInterval.WhiteEmb K I),
          Set.range fun x => ((BicolouredNet.identity A).white g x).1) ∪
        ⋃ (K : Interval) (g : BiInterval.BlackEmb K I),
          Set.range fun x => ((BicolouredNet.identity A).black g x).1) :=
  FurtherNotions.ConformalNets.isGeneratedBy_colours hA I

/-- **A real example whose algebras grow**: in the identity defect of the Fock net a smaller
bicoloured interval has a smaller algebra. -/
theorem identity_fock :
    (BicolouredNet.identity FurtherNotions.FockNet.net).IsDefect ∧
      ∀ {I J : BiInterval} (f : BiInterval.Emb I J), f.toEmb.range ≠ J.toInterval.carrier →
        ¬ Function.Surjective ((BicolouredNet.identity FurtherNotions.FockNet.net).map f) :=
  ⟨FurtherNotions.FockNet.isConformal.isDefect_identity, fun {_ J} f hf =>
    FurtherNotions.FockNet.not_surjective_map f.oriented fun h => hf <| by
      have hJ : Function.Injective fun x : ℝ => J.sign * x := fun x y hxy => by
        rw [← J.sign_mul_sign_mul x, ← J.sign_mul_sign_mul y]
        exact congrArg (J.sign * ·) hxy
      rw [BiInterval.Emb.range_oriented, ← J.image_sign_carrier] at h
      exact hJ.image_injective h⟩

/-- The maps of the identity defect are those of the net, read in the intervals themselves. -/
theorem identity_map (A : Net) {I J : BiInterval} (f : BiInterval.Emb I J) (x) :
    (BicolouredNet.identity A).map f (A.map I.toOriented x) =
      A.map J.toOriented (A.map f.toEmb x) := by
  show A.map f.oriented (A.map I.toOriented x) = _
  rw [← A.map_comp, ← A.map_comp]
  exact congrArg (fun e => A.map e x)
    (BiInterval.Emb.oriented_comp_toOriented f (Interval.Emb.id I.toInterval)).symm

/-- So are those of black intervals. -/
theorem identity_black (A : Net) {K : Interval} {I : BiInterval} (g : BiInterval.BlackEmb K I) (x) :
    (BicolouredNet.identity A).black g x = A.map I.toOriented (A.map g.toEmb x) :=
  A.map_comp I.toOriented g.toEmb x

/-- On an interval oriented as its coordinate the identity defect is the net. -/
theorem identity_alg_of_positive (A : Net) (I : BiInterval) (h : I.positive = true) :
    (BicolouredNet.identity A).alg I = A.alg I.toInterval := by
  show A.alg I.oriented = _
  congr 1
  ext <;> simp [BiInterval.oriented, h]

/-- On the others it is the net of the reversed interval. -/
theorem identity_alg_of_negative (A : Net) (I : BiInterval) (h : I.positive = false) :
    (BicolouredNet.identity A).alg I = A.alg I.toInterval.reverse := by
  show A.alg I.oriented = _
  congr 1
  ext <;> simp [BiInterval.oriented, Interval.reverse, h]

/-- The maps of white intervals in the identity defect are those of the net. -/
theorem identity_white (A : Net) {K : Interval}
    (g : BiInterval.WhiteEmb K ⟨⟨-1, 1, by norm_num⟩, by norm_num, one_pos, true⟩) (x) :
    (BicolouredNet.identity A).white g x = A.map g.toEmb x :=
  congrArg (fun e => A.map e x) (Interval.Emb.ext (funext fun _ => Subtype.ext (one_mul _)))

/-- In the identity defect of the exchange net a reversal of a bicoloured interval exchanges the
entries. -/
theorem identity_exchange_flip :
    (BicolouredNet.identity Exchange.net).map
      (BiInterval.flip ⟨⟨-1, 1, by norm_num⟩, by norm_num, one_pos, true⟩) firstElement =
        diagPower true firstElement := by
  show diagPower (bit _) firstElement = _
  rw [bit_of_not]
  rw [BiInterval.Emb.isPreserving_oriented]
  exact BiInterval.not_isPreserving_flip _

/-- Isomorphism of defects is an equivalence relation. -/
theorem equivalence_nonempty_iso (A B : Net) :
    Equivalence fun D E : BicolouredNet A B => Nonempty (BicolouredNet.Iso D E) := by
  have h {D E : BicolouredNet A B} (α : DefectIso D E) : Nonempty (BicolouredNet.Iso D E) :=
    ⟨α.hom, α.bijective, α.natural, α.natural_white, α.natural_black⟩
  exact ⟨fun D => h (.refl D), fun ⟨α⟩ => h α.over.symm, fun ⟨α⟩ ⟨β⟩ => h (α.over.trans β.over)⟩

/-- The exchange of the two entries is an automorphism of the defect `ℂ²` between trivial nets. -/
theorem exists_iso_twoPoint : ∃ α : BicolouredNet.Iso twoPoint twoPoint,
    ∀ I x, (α.hom I).toStarAlgHom x = diagPower true x := by
  let φ : NormalStarAlgHom alg.alg alg.alg :=
    { toStarAlgHom :=
        { toFun := diagPower true
          map_one' := diagPower_one true
          map_mul' := diagPower_mul true
          map_zero' := map_zero _
          map_add' := map_add _
          commutes' := fun c => by
            show diagPower true (algebraMap ℂ alg.Elements c) = _
            rw [Algebra.algebraMap_eq_smul_one]
            exact (map_smul (diagPower true) c _).trans (congrArg (c • ·) (diagPower_one true))
          map_star' := diagPower_star true }
      isNormal := isNormalMap_diagPower true }
  have hφ : Function.Involutive φ.toStarAlgHom := diagPower_diagPower true true
  have hu (x : scalarAlgebra.Elements) : φ.toStarAlgHom (value x • 1) = value x • 1 := by
    rw [map_smul, map_one]
  exact ⟨⟨fun _ => φ, fun _ => hφ.bijective, fun _ _ => rfl, fun _ => hu, fun _ => hu⟩,
    fun _ _ => rfl⟩

/-- The defects `ℂ²` and the scalars between trivial nets are not isomorphic. -/
theorem isEmpty_iso_twoPoint :
    IsEmpty (BicolouredNet.Iso twoPoint (BicolouredNet.identity Net.trivial)) := by
  refine ⟨fun α => ?_⟩
  let I : BiInterval := ⟨⟨-1, 1, by norm_num⟩, by norm_num, one_pos, true⟩
  obtain ⟨c, hc⟩ := ScalarBimodule.isScalar (show ScalarBimodule.scalar.toStarSubalgebra from
    (α.hom I).toStarAlgHom firstElement)
  have h : firstElement = c • 1 := (α.bijective I).1 <| by
    show (α.hom I).toStarAlgHom firstElement = (α.hom I).toStarAlgHom (c • 1)
    rw [map_smul, map_one]
    exact hc
  refine diagPower_firstElement_ne ?_
  rw [h]
  exact (map_smul (diagPower true) c _).trans (congrArg (c • ·) (diagPower_one true))

/-- If all elements of the target of an isomorphism are scalars, so are those of the source. -/
theorem isScalar_of_iso {D E : BicolouredNet A B} (α : BicolouredNet.Iso D E) (I : BiInterval)
    (h : IsScalar (E.alg I).alg) : IsScalar (D.alg I).alg := fun x => by
  obtain ⟨c, hc⟩ := h ((α.hom I).toStarAlgHom x)
  refine ⟨c, (α.bijective I).1 ?_⟩
  show (α.hom I).toStarAlgHom x = (α.hom I).toStarAlgHom (c • 1)
  rw [map_smul, map_one, hc]

/-- An automorphism fixes a defect that the white intervals exhaust. -/
theorem iso_eq_self (D : BicolouredNet Exchange.net Net.trivial)
    (h : ∀ (I : BiInterval) y, ∃ (K : Interval) (g : BiInterval.WhiteEmb K I) (x : _),
      D.white g x = y) (α : BicolouredNet.Iso D D) (I : BiInterval) (y : (D.alg I).Elements) :
    (α.hom I).toStarAlgHom y = y := by
  obtain ⟨K, g, x, rfl⟩ := h I y
  exact α.natural_white g x

/-- So `ℂ²` with entries exchanged on the black side has no automorphism but the identity: the black
intervals exhaust it. -/
theorem iso_orientedBlack (α : BicolouredNet.Iso orientedBlack orientedBlack) (I : BiInterval)
    (x : alg.Elements) : (α.hom I).toStarAlgHom x = x := by
  let g := I.finalBlack (m := I.hi / 2) (half_pos I.hi_pos) (half_lt_self I.hi_pos)
  have h : orientedBlack.black g (diagPower (bit g.IsPreserving) x) = x :=
    (diagPower_diagPower _ _ x).trans (by
      rw [Bool.xor_self]
      rfl)
  exact (congrArg (α.hom I).toStarAlgHom h).symm.trans ((α.natural_black g _).trans h)

/-- An automorphism of the defect `ℂ²` between trivial nets is the same on all intervals. -/
theorem iso_twoPoint_apply_eq (α : BicolouredNet.Iso twoPoint twoPoint) (I J : BiInterval)
    (x : alg.Elements) : (α.hom I).toStarAlgHom x = (α.hom J).toStarAlgHom x := by
  obtain ⟨δ, hδ, h⟩ := exists_between (lt_min (lt_min (neg_pos.2 I.lo_neg) I.hi_pos)
    (lt_min (neg_pos.2 J.lo_neg) J.hi_pos))
  simp only [lt_min_iff] at h
  let K : BiInterval := ⟨⟨-δ, δ, by linarith⟩, neg_lt_zero.2 hδ, hδ, true⟩
  have e {I : BiInterval} (h₁ : δ < -I.lo) (h₂ : δ < I.hi) :
      (α.hom I).toStarAlgHom x = (α.hom K).toStarAlgHom x :=
    α.natural (BiInterval.Emb.incl (I := K) (le_neg_of_le_neg h₁.le) h₂.le) x
  rw [e h.1.1 h.1.2, e h.2.1 h.2.2]

/-- An oriented homomorphism carries commuting elements to commuting ones. -/
theorem map_comm {M N : VonNeumannAlgCat.{0}} {p : Prop} {φ : M.Elements →ₗ[ℂ] N.Elements}
    (hφ : IsOrientedHom p φ) {x y : M.Elements} (h : x * y = y * x) : φ x * φ y = φ y * φ x := by
  by_cases hp : p
  · rw [← hφ.map_mul hp, h, hφ.map_mul hp]
  · rw [← hφ.map_mul_rev hp, ← h, hφ.map_mul_rev hp]

/-- White intervals side by side have commuting algebras in every functor that extends a local
net, also when one of them lies in a smaller bicoloured interval: a white interval holds both. -/
theorem commute_map_white (D : BicolouredNet A B)
    (hA : ∀ {I J K : Interval} (f : Interval.Emb I K) (g : Interval.Emb J K),
      Disjoint (interior f.range) (interior g.range) →
        ∀ x y, A.map f x * A.map g y = A.map g y * A.map f x)
    {K L : Interval} {I J : BiInterval} (f : BiInterval.Emb I J) (g : BiInterval.WhiteEmb K I)
    (h : BiInterval.WhiteEmb L J)
    (hd : Disjoint (interior (f.compWhite g).toEmb.range) (interior h.toEmb.range))
    (x : (A.alg K).Elements) (y : (A.alg L).Elements) :
    D.map f (D.white g x) * D.white h y = D.white h y * D.map f (D.white g x) := by
  obtain ⟨a, b, ha, hab, -, hk⟩ := (f.compWhite g).toEmb.range_eq_Icc
  obtain ⟨c, d, hc, hcd, -, hh⟩ := h.toEmb.range_eq_Icc
  have neg {K : Interval} (k : BiInterval.WhiteEmb K J) {t : ℝ} (ht : t ∈ k.toEmb.range) :
      t < 0 := by
    obtain ⟨u, rfl⟩ := ht
    exact k.neg u
  have hm : max b d < 0 := max_lt (neg (f.compWhite g) (hk ▸ Set.right_mem_Icc.2 hab.le))
    (neg h (hh ▸ Set.right_mem_Icc.2 hcd.le))
  let M : Interval := ⟨J.lo, max b d, ha.trans_lt (hab.trans_le (le_max_left _ _))⟩
  let m : BiInterval.WhiteEmb M J :=
    ⟨Interval.Emb.incl le_rfl (hm.le.trans J.hi_pos.le), fun u => u.2.2.trans_lt hm⟩
  have hkM : (f.compWhite g).toEmb.range ⊆ M.carrier :=
    hk ▸ Set.Icc_subset_Icc ha (le_max_left _ _)
  have hhM : h.toEmb.range ⊆ M.carrier := hh ▸ Set.Icc_subset_Icc hc (le_max_right _ _)
  have h1 := map_comm (D.white_oriented m)
    (hA ((f.compWhite g).toEmb.corestrict M hkM) (h.toEmb.corestrict M hhM) hd x y)
  rw [← D.white_comp, ← D.white_comp] at h1
  rwa [← D.map_white]

/-- The same for black intervals. -/
theorem commute_map_black (D : BicolouredNet A B)
    (hB : ∀ {I J K : Interval} (f : Interval.Emb I K) (g : Interval.Emb J K),
      Disjoint (interior f.range) (interior g.range) →
        ∀ x y, B.map f x * B.map g y = B.map g y * B.map f x)
    {K L : Interval} {I J : BiInterval} (f : BiInterval.Emb I J) (g : BiInterval.BlackEmb K I)
    (h : BiInterval.BlackEmb L J)
    (hd : Disjoint (interior (f.compBlack g).toEmb.range) (interior h.toEmb.range))
    (x : (B.alg K).Elements) (y : (B.alg L).Elements) :
    D.map f (D.black g x) * D.black h y = D.black h y * D.map f (D.black g x) := by
  obtain ⟨a, b, -, hab, hb, hk⟩ := (f.compBlack g).toEmb.range_eq_Icc
  obtain ⟨c, d, -, hcd, hd', hh⟩ := h.toEmb.range_eq_Icc
  have pos {K : Interval} (k : BiInterval.BlackEmb K J) {t : ℝ} (ht : t ∈ k.toEmb.range) :
      0 < t := by
    obtain ⟨u, rfl⟩ := ht
    exact k.pos u
  have hm : 0 < min a c := lt_min (pos (f.compBlack g) (hk ▸ Set.left_mem_Icc.2 hab.le))
    (pos h (hh ▸ Set.left_mem_Icc.2 hcd.le))
  let M : Interval := ⟨min a c, J.hi, (min_le_left _ _).trans_lt (hab.trans_le hb)⟩
  let m : BiInterval.BlackEmb M J :=
    ⟨Interval.Emb.incl (J.lo_neg.le.trans hm.le) le_rfl, fun u => hm.trans_le u.2.1⟩
  have hkM : (f.compBlack g).toEmb.range ⊆ M.carrier :=
    hk ▸ Set.Icc_subset_Icc (min_le_left _ _) hb
  have hhM : h.toEmb.range ⊆ M.carrier := hh ▸ Set.Icc_subset_Icc (min_le_right _ _) hd'
  have h1 := map_comm (D.black_oriented m)
    (hB ((f.compBlack g).toEmb.corestrict M hkM) (h.toEmb.corestrict M hhM) hd x y)
  rw [← D.black_comp, ← D.black_comp] at h1
  rwa [← D.map_black]

/-- If two families of elements commute with each other and generate an algebra, then what they have
in common is central. -/
theorem commute_of_eq {M N P : VonNeumannAlgCat.{0}} {p q : Prop}
    {φ : M.Elements →ₗ[ℂ] P.Elements} {ψ : N.Elements →ₗ[ℂ] P.Elements} (hφ : IsOrientedHom p φ)
    (hψ : IsOrientedHom q ψ) (h : ∀ a b, φ a * ψ b = ψ b * φ a)
    (hg : P.alg.IsGeneratedBy (Set.range (fun a => (φ a).1) ∪ Set.range fun b => (ψ b).1)) {x y}
    (hxy : ψ x = φ y) (z : P.Elements) : Commute (ψ x) z := by
  refine commute_of_isGeneratedBy hg ?_ z
  rintro _ (⟨a, rfl⟩ | ⟨b, rfl⟩)
  · exact ⟨congrArg Subtype.val (h a x), congrArg Subtype.val (hφ.map_star a ▸ h (star a) x)⟩
  · have hc (b : N.Elements) : ψ b * ψ x = ψ x * ψ b := hxy ▸ (h y b).symm
    exact ⟨congrArg Subtype.val (hc b), congrArg Subtype.val (hψ.map_star b ▸ hc (star b))⟩

/-- **Adjacent pieces meet in the centre**: an element that the left end of a bicoloured interval
and the rest of it have in common commutes with all others. -/
theorem commute_of_white_eq_map {D : BicolouredNet A B} (hD : D.IsDefect) {I J : BiInterval}
    (h : I.lo < J.lo) (h' : J.hi = I.hi) {x : (A.alg (I.toInterval.initial h)).Elements}
    {y : (D.alg J).Elements}
    (hxy : D.white (I.initialWhite h J.lo_neg) x = D.map (BiInterval.Emb.incl h.le h'.le) y)
    (z : (D.alg I).Elements) : Commute (D.white (I.initialWhite h J.lo_neg) x) z := by
  let f : BiInterval.Emb J I := BiInterval.Emb.incl h.le h'.le
  let g := I.initialWhite h J.lo_neg
  have hf : f.toEmb.range = Set.Icc J.lo I.hi :=
    (Interval.Emb.range_incl (I := J.toInterval) (J := I.toInterval) h.le h'.le).trans (by rw [h'])
  have hg : g.toEmb.range = Set.Icc I.lo J.lo :=
    Interval.Emb.range_incl (I := I.toInterval.initial h) (J := I.toInterval) (le_refl I.lo)
      (J.lo_neg.le.trans I.hi_pos.le)
  refine commute_of_eq (D.map_oriented f) (D.white_oriented g) (hD.locality_white f g ?_)
    (hD.additivity_white f g ?_) hxy z
  · rw [hf, hg, interior_Icc, interior_Icc]
    exact Set.disjoint_left.2 fun _ h h' => lt_asymm h.1 h'.2
  · rw [hf, hg, Set.union_comm, Set.Icc_union_Icc_eq_Icc h.le (J.lo_neg.le.trans I.hi_pos.le)]
    rfl

/-- The same at the right end. -/
theorem commute_of_black_eq_map {D : BicolouredNet A B} (hD : D.IsDefect) {I J : BiInterval}
    (h : J.hi < I.hi) (h' : I.lo = J.lo) {x : (B.alg (I.toInterval.final h)).Elements}
    {y : (D.alg J).Elements}
    (hxy : D.black (I.finalBlack J.hi_pos h) x = D.map (BiInterval.Emb.incl h'.le h.le) y)
    (z : (D.alg I).Elements) : Commute (D.black (I.finalBlack J.hi_pos h) x) z := by
  let f : BiInterval.Emb J I := BiInterval.Emb.incl h'.le h.le
  let g := I.finalBlack J.hi_pos h
  have hf : f.toEmb.range = Set.Icc I.lo J.hi :=
    (Interval.Emb.range_incl (I := J.toInterval) (J := I.toInterval) h'.le h.le).trans (by rw [h'])
  have hg : g.toEmb.range = Set.Icc J.hi I.hi :=
    Interval.Emb.range_incl (I := I.toInterval.final h) (J := I.toInterval)
      (I.lo_neg.le.trans J.hi_pos.le) (le_refl I.hi)
  refine commute_of_eq (D.map_oriented f) (D.black_oriented g) (hD.locality_black f g ?_)
    (hD.additivity_black f g ?_) hxy z
  · rw [hf, hg, interior_Icc, interior_Icc]
    exact Set.disjoint_left.2 fun _ h h' => lt_asymm h.2 h'.1
  · rw [hf, hg, Set.Icc_union_Icc_eq_Icc (I.lo_neg.le.trans J.hi_pos.le) h.le]
    rfl

end ConformalNet.DefectTests

namespace Supplements.ConformalDefect

open VonNeumannAlgebra ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

variable {A B : Net}

/-- The transposition of the matrices is no homomorphism. -/
theorem not_isOrientedHom_transpose :
    ¬ ∃ φ : DefectTests.planeAlg.Elements →ₗ[ℂ] DefectTests.planeAlg.Elements,
      IsOrientedHom True φ ∧ ∀ x, (φ x).1 = Plane.transpose x.1 := by
  rintro ⟨φ, h, hφ⟩
  let x : DefectTests.planeAlg.Elements := ⟨Plane.first, mem_allOperators _⟩
  let y : DefectTests.planeAlg.Elements := ⟨Plane.lift, mem_allOperators _⟩
  have h' : Plane.transpose (Plane.first * Plane.lift) =
      Plane.transpose Plane.first * Plane.transpose Plane.lift :=
    (hφ (x * y)).symm.trans ((congrArg Subtype.val (h.map_mul trivial x y)).trans
      (congrArg₂ (· * ·) (hφ x) (hφ y)))
  refine Plane.first_mul_lift_ne ?_
  rw [← Plane.transpose_transpose (Plane.first * Plane.lift), h', ← Plane.transpose_mul,
    Plane.transpose_transpose]

/-- **The centre of the net on the white side acts centrally**: a central element of the white end
of a bicoloured interval commutes with the whole algebra of a defect. -/
theorem commute_white_of_central {D : BicolouredNet A B} (hD : D.IsDefect) {I : BiInterval} {m : ℝ}
    (h : I.lo < m) (h' : m < 0) {z : (A.alg (I.toInterval.initial h)).Elements}
    (hz : ∀ x, Commute z x) (y : (D.alg I).Elements) :
    Commute (D.white (I.initialWhite h h') z) y := by
  let J : BiInterval := ⟨⟨m, I.hi, h'.trans I.hi_pos⟩, h', I.hi_pos, I.positive⟩
  let f : BiInterval.Emb J I := BiInterval.Emb.incl h.le (le_refl I.hi)
  let g := I.initialWhite h h'
  have hf : f.toEmb.range = Set.Icc m I.hi :=
    Interval.Emb.range_incl (I := J.toInterval) (J := I.toInterval) h.le (le_refl I.hi)
  have hg : g.toEmb.range = Set.Icc I.lo m :=
    Interval.Emb.range_incl (I := I.toInterval.initial h) (J := I.toInterval) (le_refl I.lo)
      (h'.le.trans I.hi_pos.le)
  have hl (b : (D.alg J).Elements) : D.map f b * D.white g z = D.white g z * D.map f b := by
    refine hD.locality_white f g ?_ b z
    rw [hf, hg, interior_Icc, interior_Icc]
    exact Set.disjoint_left.2 fun _ h h' => lt_asymm h.1 h'.2
  have hw (x : (A.alg (I.toInterval.initial h)).Elements) :
      D.white g x * D.white g z = D.white g z * D.white g x :=
    ((D.white_oriented g).commute (hz x)).eq.symm
  refine commute_of_isGeneratedBy (hD.additivity_white f g ?_) ?_ y
  · rw [hf, hg, Set.union_comm, Set.Icc_union_Icc_eq_Icc h.le (h'.le.trans I.hi_pos.le)]
    rfl
  · rintro _ (⟨b, rfl⟩ | ⟨x, rfl⟩)
    · exact ⟨congrArg Subtype.val (hl b), congrArg Subtype.val
        ((D.map_oriented f).map_star b ▸ hl (star b))⟩
    · exact ⟨congrArg Subtype.val (hw x), congrArg Subtype.val
        ((D.white_oriented g).map_star x ▸ hw (star x))⟩

/-- So does the centre of the net on the black side. -/
theorem commute_black_of_central {D : BicolouredNet A B} (hD : D.IsDefect) {I : BiInterval} {m : ℝ}
    (h : 0 < m) (h' : m < I.hi) {z : (B.alg (I.toInterval.final h')).Elements}
    (hz : ∀ x, Commute z x) (y : (D.alg I).Elements) :
    Commute (D.black (I.finalBlack h h') z) y := by
  let J : BiInterval := ⟨⟨I.lo, m, I.lo_neg.trans h⟩, I.lo_neg, h, I.positive⟩
  let f : BiInterval.Emb J I := BiInterval.Emb.incl (le_refl I.lo) h'.le
  let g := I.finalBlack h h'
  have hf : f.toEmb.range = Set.Icc I.lo m :=
    Interval.Emb.range_incl (I := J.toInterval) (J := I.toInterval) (le_refl I.lo) h'.le
  have hg : g.toEmb.range = Set.Icc m I.hi :=
    Interval.Emb.range_incl (I := I.toInterval.final h') (J := I.toInterval)
      (I.lo_neg.le.trans h.le) (le_refl I.hi)
  have hl (b : (D.alg J).Elements) : D.map f b * D.black g z = D.black g z * D.map f b := by
    refine hD.locality_black f g ?_ b z
    rw [hf, hg, interior_Icc, interior_Icc]
    exact Set.disjoint_left.2 fun _ h h' => lt_asymm h.2 h'.1
  have hw (x : (B.alg (I.toInterval.final h')).Elements) :
      D.black g x * D.black g z = D.black g z * D.black g x :=
    ((D.black_oriented g).commute (hz x)).eq.symm
  refine commute_of_isGeneratedBy (hD.additivity_black f g ?_) ?_ y
  · rw [hf, hg, Set.Icc_union_Icc_eq_Icc (I.lo_neg.le.trans h.le) h'.le]
    rfl
  · rintro _ (⟨b, rfl⟩ | ⟨x, rfl⟩)
    · exact ⟨congrArg Subtype.val (hl b), congrArg Subtype.val
        ((D.map_oriented f).map_star b ▸ hl (star b))⟩
    · exact ⟨congrArg Subtype.val (hw x), congrArg Subtype.val
        ((D.black_oriented g).map_star x ▸ hw (star x))⟩

/-- **Irreducible defects over a reducible net have kernels on white intervals**: if the algebras of
a defect are factors and the maps of white intervals injective, the net on the white side is
irreducible. -/
theorem isIrreducible_of_injective_white {D : BicolouredNet A B} (hD : D.IsDefect)
    (hF : ∀ I, (D.alg I).alg.IsFactor)
    (hi : ∀ {K : Interval} {I : BiInterval} (g : BiInterval.WhiteEmb K I),
      Function.Injective (D.white g)) : A.IsIrreducible := fun K => by
  let I : BiInterval := ⟨⟨-2, 1, by norm_num⟩, by norm_num, one_pos, true⟩
  have h : I.lo < -1 := by norm_num [I]
  refine isFactor_iff_isFactorB.2 fun z hz hz' => ?_
  let z₀ : (A.alg K).Elements := ⟨z, hz⟩
  let L := I.toInterval.initial h
  let g := I.initialWhite h (by norm_num)
  have hc : ∀ x, Commute z₀ x := fun x => Subtype.ext (mem_commutant_iff.1 hz' x x.2).symm
  obtain ⟨c, hc'⟩ := isFactor_iff_isFactorB.1 (hF I) _
    (D.white g (A.map (Interval.affine K L) z₀)).2 (mem_commutant_iff.2 fun y hy =>
      congrArg Subtype.val
        (commute_white_of_central hD h (by norm_num) (A.commute_map_affine hc) ⟨y, hy⟩).eq.symm)
  refine ⟨c, congrArg Subtype.val (show z₀ = c • 1 from
    A.map_injective (Interval.affine K L) (hi g ?_))⟩
  rw [map_smul, map_smul, A.map_one, (D.white_oriented g).map_one]
  exact Subtype.ext hc'

/-- **The evaluation of a finite net is injective on white intervals exactly when the net is
irreducible.** The evaluation is the counit of the duality between the net and its opposite, so
a reducible net could not have this dual if defects had to be injective there. -/
theorem injective_evaluation_iff {T : Net} (hA : A.IsConformal) (hf : A.IsFinite)
    {τ : Net.TensorProduct A A.reverse T} {r : BicolouredNet T Net.trivial}
    (hr : Net.IsEvaluation τ r) :
    (∀ {K : Interval} {I : BiInterval} (g : BiInterval.WhiteEmb K I),
      Function.Injective (r.white g)) ↔ A.IsIrreducible :=
  (hr.isDefect_and_injective_white_iff hA hf).2

open FieldTheoryResults.ConformalNets in
/-- **Isomorphisms over fixed nets give all others**: a natural isomorphism of defects that
restricts to isomorphisms `α` and `β` of the nets is, for exactly one isomorphism over fixed nets,
its composite with the projection of the target carried back along `α` and `β`. -/
theorem existsUnique_iso_carriedBack {A' B' : Net} {α : NetIso A A'} {β : NetIso B B'}
    {D : BicolouredNet A B} {D' : BicolouredNet A' B'} (δ : DefectIsoOver α β D D') :
    ∃! ε : BicolouredNet.Iso D (carriedBack α β D'),
      ∀ I x, (carriedBackIso α β D').hom I (ε.hom I x) = δ.hom I x :=
  ⟨isoOverEquiv α β D D' δ, fun _ _ => rfl, fun _ h =>
    (isoOverEquiv α β D D').symm_apply_eq.1 (DefectIsoOver.ext h)⟩

open FurtherNotions.ConformalNets FurtherNotions.DirectSum in
/-- **Direct sums of defects are formed objectwise**: for two defects between the same nets there is
a defect whose algebras are the products of theirs, with the pairs of their maps. -/
theorem exists_directSum {D E : BicolouredNet A B} (hD : D.IsDefect) (hE : E.IsDefect) :
    ∃ S : BicolouredNet A B, S.IsDefect ∧
      ∃ e : ∀ I, (D.alg I).Elements × (E.alg I).Elements ≃⋆ₐ[ℂ] (S.alg I).Elements,
        (∀ {I J} (f : BiInterval.Emb I J) x, S.map f (e I x) = e J (D.map f x.1, E.map f x.2)) ∧
        (∀ {K I} (g : BiInterval.WhiteEmb K I) x, S.white g x = e I (D.white g x, E.white g x)) ∧
        ∀ {K I} (g : BiInterval.BlackEmb K I) x, S.black g x = e I (D.black g x, E.black g x) :=
  ⟨sumDefect D E, isDefect_sumDefect hD hE, fun I => sumEquiv (D.alg I).alg (E.alg I).alg,
    fun {_ _} f x => ext_sumDefect
      ((toFirst_map f _).trans ((congrArg (D.map f) (firstHom_sumEquiv x)).trans
        (firstHom_sumEquiv (D.map f x.1, E.map f x.2)).symm))
      ((toSecond_map f _).trans ((congrArg (E.map f) (secondHom_sumEquiv x)).trans
        (secondHom_sumEquiv (D.map f x.1, E.map f x.2)).symm)),
    fun _ _ => rfl, fun _ _ => rfl⟩

/-- **The vacuum sector axiom holds for intervals oriented against their coordinate** at the white
end: there the white interval is the reversed one, embedded by `x ↦ -x`, and its right end is that
of `I`. -/
theorem vacuumSector_white {D : BicolouredNet A B} (hD : D.IsDefect) {I : BiInterval}
    (hI : I.positive = false) {m : ℝ} (h : I.lo < m) (h' : m < 0) :
    A.ExtendsToDouble (D.alg I) (D.white (reflectedWhite I h h'))
      (Interval.Emb.incl (J := (I.toInterval.initial h).reverse.doubleHi) le_rfl
        (by simp only [Interval.doubleHi, Interval.initial, Interval.reverse]; linarith))
      (I.toInterval.initial h).reverse.reflectHi :=
  extendsToDouble_white hD I hI h h'

/-- So it does at the black end. -/
theorem vacuumSector_black {D : BicolouredNet A B} (hD : D.IsDefect) {I : BiInterval}
    (hI : I.positive = false) {m : ℝ} (h : 0 < m) (h' : m < I.hi) :
    B.ExtendsToDouble (D.alg I) (D.black (reflectedBlack I h h'))
      (Interval.Emb.incl (J := (I.toInterval.final h').reverse.doubleLo)
        (by simp only [Interval.doubleLo, Interval.final, Interval.reverse]; linarith) le_rfl)
      (I.toInterval.final h').reverse.reflectLo :=
  extendsToDouble_black hD I hI h h'

end Supplements.ConformalDefect

namespace ComplementaryLemmas.DefectLocality

open VonNeumannAlgebra VonNeumannAlgebra.Plane ConformalNet ConformalNet.Exchange
  ConformalNet.SubsetNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

/-- The matrices from the subset net to the trivial net: a white interval acts by the diagonal
matrix of the values at the empty and at the full set. -/
def matricesWhite : BicolouredNet SubsetNet.net Net.trivial where
  alg _ := matrices
  map f := transposePower (bit f.IsPreserving)
  white {K _} _ := (toMatrices K).toAlgHom.toLinearMap
  black _ := unitMap matrices
  map_oriented f := ⟨transposePower_one _, transposePower_star _, fun h _ _ => by
    rw [bit_of h]
    rfl, fun h x y => by
    rw [bit_of_not h]
    exact transposePower_true_mul x y, isNormalMap_transposePower _⟩
  white_oriented {K _} _ := ⟨map_one (toMatrices K), map_star (toMatrices K),
    fun _ => map_mul (toMatrices K),
    fun _ x y => (map_mul (toMatrices K) x y).trans (toMatrices_mul_comm x y),
    isNormalMap_toMatrices K⟩
  black_oriented _ := ⟨unitMap_one _, unitMap_star _, fun _ => unitMap_mul _,
    fun _ => unitMap_mul_rev _, isNormalMap_unitMap _⟩
  map_injective _ := (transposePower_bijective _).1
  map_id I x := by
    rw [bit_of (show (BiInterval.Emb.id I).IsPreserving from rfl)]
    rfl
  map_comp g f x := by
    rw [bit_iff (isPreserving_comp_bi g f)]
    exact (transposePower_transposePower _ _ x).symm
  white_comp _ f x := (toMatrices_map f x).symm
  black_comp _ _ _ := rfl
  map_white _ _ x := (transposePower_toMatrices _ _ x).symm
  map_black f g x := by
    show unitMap matrices x = transposePower (bit f.IsPreserving) (value x • 1)
    rw [map_smul, transposePower_one]
    rfl

/-- The mirror image: the matrices from the trivial net to the subset net, on which black intervals
act by diagonal matrices. -/
def matricesBlack : BicolouredNet Net.trivial SubsetNet.net where
  alg _ := matrices
  map f := transposePower (bit f.IsPreserving)
  white _ := unitMap matrices
  black {K _} _ := (toMatrices K).toAlgHom.toLinearMap
  map_oriented f := ⟨transposePower_one _, transposePower_star _, fun h _ _ => by
    rw [bit_of h]
    rfl, fun h x y => by
    rw [bit_of_not h]
    exact transposePower_true_mul x y, isNormalMap_transposePower _⟩
  white_oriented _ := ⟨unitMap_one _, unitMap_star _, fun _ => unitMap_mul _,
    fun _ => unitMap_mul_rev _, isNormalMap_unitMap _⟩
  black_oriented {K _} _ := ⟨map_one (toMatrices K), map_star (toMatrices K),
    fun _ => map_mul (toMatrices K),
    fun _ x y => (map_mul (toMatrices K) x y).trans (toMatrices_mul_comm x y),
    isNormalMap_toMatrices K⟩
  map_injective _ := (transposePower_bijective _).1
  map_id I x := by
    rw [bit_of (show (BiInterval.Emb.id I).IsPreserving from rfl)]
    rfl
  map_comp g f x := by
    rw [bit_iff (isPreserving_comp_bi g f)]
    exact (transposePower_transposePower _ _ x).symm
  white_comp _ _ _ := rfl
  black_comp _ f x := (toMatrices_map f x).symm
  map_white f g x := by
    show unitMap matrices x = transposePower (bit f.IsPreserving) (value x • 1)
    rw [map_smul, transposePower_one]
    rfl
  map_black _ _ x := (transposePower_toMatrices _ _ x).symm

/-- The subset net is commutative, so by locality and strong additivity its white intervals would
act centrally on a defect; diagonal matrices are not central. -/
theorem not_isDefect_matricesWhite : ¬ matricesWhite.IsDefect := fun h => by
  let I : BiInterval := ⟨⟨-2, 1, by norm_num⟩, by norm_num, one_pos, true⟩
  have hI : I.lo < -1 := by norm_num [I]
  obtain ⟨x, hx⟩ := exists_toMatrices_eq (I.toInterval.initial hI)
  have h₁ : toMatrices _ x * ⟨lift, mem_allOperators (H := Space) _⟩ =
      ⟨lift, mem_allOperators (H := Space) _⟩ * toMatrices _ x :=
    (Supplements.ConformalDefect.commute_white_of_central h hI (by norm_num) (z := x)
      (fun y => Subtype.ext (DiagonalOperators.mul_comm_of_mem_diagonal x.2 y.2))
      ⟨lift, mem_allOperators (H := Space) _⟩).eq
  rw [hx] at h₁
  exact first_mul_lift_ne (congrArg Subtype.val h₁)

/-- So would its black intervals. -/
theorem not_isDefect_matricesBlack : ¬ matricesBlack.IsDefect := fun h => by
  let I : BiInterval := ⟨⟨-1, 2, by norm_num⟩, by norm_num, two_pos, true⟩
  have hI : 1 < I.hi := one_lt_two
  obtain ⟨x, hx⟩ := exists_toMatrices_eq (I.toInterval.final hI)
  have h₁ : toMatrices _ x * ⟨lift, mem_allOperators (H := Space) _⟩ =
      ⟨lift, mem_allOperators (H := Space) _⟩ * toMatrices _ x :=
    (Supplements.ConformalDefect.commute_black_of_central h one_pos hI (z := x)
      (fun y => Subtype.ext (DiagonalOperators.mul_comm_of_mem_diagonal x.2 y.2))
      ⟨lift, mem_allOperators (H := Space) _⟩).eq
  rw [hx] at h₁
  exact first_mul_lift_ne (congrArg Subtype.val h₁)

end ComplementaryLemmas.DefectLocality

namespace AdditionalLemmas.ConformalDefect

open VonNeumannAlgebra ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

/-- **White intervals side by side commute** in every functor that extends a local net: both lie in
one white interval. -/
theorem commute_map_white {A B : Net} (D : BicolouredNet A B)
    (hA : ∀ {I J K : Interval} (f : Interval.Emb I K) (g : Interval.Emb J K),
      Disjoint (interior f.range) (interior g.range) →
        ∀ x y, A.map f x * A.map g y = A.map g y * A.map f x)
    {K L : Interval} {I J : BiInterval} (f : BiInterval.Emb I J) (g : BiInterval.WhiteEmb K I)
    (h : BiInterval.WhiteEmb L J)
    (hd : Disjoint (interior (f.compWhite g).toEmb.range) (interior h.toEmb.range))
    (x : (A.alg K).Elements) (y : (A.alg L).Elements) :
    D.map f (D.white g x) * D.white h y = D.white h y * D.map f (D.white g x) := by
  rw [← D.map_white]
  generalize f.compWhite g = k at hd ⊢
  obtain ⟨p, q, hp, hpq, hq, hk⟩ := Net.range_eq_Icc_white k
  obtain ⟨p', q', hp', -, hq', hh⟩ := Net.range_eq_Icc_white h
  have hm : J.lo < max q q' := lt_max_of_lt_left (hp.trans_lt hpq)
  let w := J.initialWhite hm (max_lt hq hq')
  let k' := k.toEmb.corestrict (J.toInterval.initial hm)
    (hk.trans_subset (Set.Icc_subset_Icc hp (le_max_left q q')))
  let h' := h.toEmb.corestrict (J.toInterval.initial hm)
    (hh.trans_subset (Set.Icc_subset_Icc hp' (le_max_right q q')))
  have hc := hA k' h' hd x y
  change D.white (w.comp k') x * D.white (w.comp h') y =
    D.white (w.comp h') y * D.white (w.comp k') x
  rw [D.white_comp, D.white_comp]
  by_cases hw : w.IsPreserving
  · rw [← (D.white_oriented w).map_mul hw, hc, (D.white_oriented w).map_mul hw]
  · rw [← (D.white_oriented w).map_mul_rev hw, ← hc, (D.white_oriented w).map_mul_rev hw]

/-- **Black intervals side by side commute** in every functor that extends a local net. -/
theorem commute_map_black {A B : Net} (D : BicolouredNet A B)
    (hB : ∀ {I J K : Interval} (f : Interval.Emb I K) (g : Interval.Emb J K),
      Disjoint (interior f.range) (interior g.range) →
        ∀ x y, B.map f x * B.map g y = B.map g y * B.map f x)
    {K L : Interval} {I J : BiInterval} (f : BiInterval.Emb I J) (g : BiInterval.BlackEmb K I)
    (h : BiInterval.BlackEmb L J)
    (hd : Disjoint (interior (f.compBlack g).toEmb.range) (interior h.toEmb.range))
    (x : (B.alg K).Elements) (y : (B.alg L).Elements) :
    D.map f (D.black g x) * D.black h y = D.black h y * D.map f (D.black g x) := by
  rw [← D.map_black]
  generalize f.compBlack g = k at hd ⊢
  -- the image of a black interval
  have key {K : Interval} (k : BiInterval.BlackEmb K J) :
      ∃ p q, q ≤ J.hi ∧ p < q ∧ 0 < p ∧ k.toEmb.range = Set.Icc p q := by
    obtain ⟨p, q, -, hpq, hq, h⟩ := k.toEmb.range_eq_Icc
    obtain ⟨u, hu⟩ := h.ge (Set.left_mem_Icc.2 hpq.le)
    exact ⟨p, q, hq, hpq, (k.pos u).trans_eq hu, h⟩
  obtain ⟨p, q, hq, hpq, hp, hk⟩ := key k
  obtain ⟨p', q', hq', -, hp', hh⟩ := key h
  have hm : min p p' < J.hi := min_lt_of_left_lt (hpq.trans_le hq)
  let w := J.finalBlack (lt_min hp hp') hm
  let k' := k.toEmb.corestrict (J.toInterval.final hm)
    (hk.trans_subset (Set.Icc_subset_Icc (min_le_left p p') hq))
  let h' := h.toEmb.corestrict (J.toInterval.final hm)
    (hh.trans_subset (Set.Icc_subset_Icc (min_le_right p p') hq'))
  have hc := hB k' h' hd x y
  change D.black (w.comp k') x * D.black (w.comp h') y =
    D.black (w.comp h') y * D.black (w.comp k') x
  rw [D.black_comp, D.black_comp]
  by_cases hw : w.IsPreserving
  · rw [← (D.black_oriented w).map_mul hw, hc, (D.black_oriented w).map_mul hw]
  · rw [← (D.black_oriented w).map_mul_rev hw, ← hc, (D.black_oriented w).map_mul_rev hw]

end AdditionalLemmas.ConformalDefect

end
