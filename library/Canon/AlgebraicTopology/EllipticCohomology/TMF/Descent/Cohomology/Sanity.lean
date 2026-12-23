import Canon.AlgebraicTopology.EllipticCohomology.TMF.Descent.Cohomology
import Canon.NumberTheory.ModularForms.Algebraic.Sanity
import Mathlib.Algebra.Category.Grp.Preadditive
import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex

/-!
# Tests for the cohomology of stacks of Weierstrass curves

The modular forms are the cohomology in degree `0` of the stack of all Weierstrass curves. The Hopf
class `η` has order `2` in degree `1`, with values in `ω`.
-/

noncomputable section

open CategoryTheory MvPolynomial Simplicial

namespace WeierstrassCurve.CohomologySanity

variable {ι : Type} {U : ι → MvPolynomial (Fin 5) ℤ}

section Complex

variable (U)

/-- The functions of chains with values in `ω^{⊗k}`, as a cosimplicial group. -/
def cosimplicial (k : ℤ) : CosimplicialObject AddCommGrpCat.{1} where
  obj n := AddCommGrpCat.of (ChainFunction U n.len)
  map {m n} θ := AddCommGrpCat.ofHom <| AddMonoidHom.mk' (fun (f : ChainFunction U m.len) R x =>
    ((x.map (homOfLE (Fin.zero_le (θ.toOrderHom 0)))).1.u ^ k : Rˣ) *
      f R ((nerve (Charted U R)).map θ.op x))
    fun _ _ => funext fun _ => funext fun _ => mul_add _ _ _
  map_id n := by
    ext f R x
    have h : x.map (homOfLE (Fin.zero_le ((SimplexCategory.Hom.toOrderHom (𝟙 n)) 0))) = 𝟙 (x.obj 0) :=
      x.map_id 0
    have h' : (x.map (homOfLE (Fin.zero_le ((SimplexCategory.Hom.toOrderHom (𝟙 n)) 0)))).1.u = 1 :=
      congrArg (fun g => (Subtype.val g).u) h
    change ((x.map (homOfLE (Fin.zero_le ((SimplexCategory.Hom.toOrderHom (𝟙 n)) 0)))).1.u ^ k : Rˣ) *
      f R x = f R x
    rw [h', one_zpow, Units.val_one, one_mul]
  map_comp {l m n} θ η := by
    ext f R x
    let a := homOfLE (Fin.zero_le (η.toOrderHom 0))
    let b : η.toOrderHom 0 ⟶ η.toOrderHom (θ.toOrderHom 0) :=
      homOfLE (η.toOrderHom.monotone (Fin.zero_le _))
    have h : (x.map (a ≫ b)).1 = (x.map b).1 * (x.map a).1 := congrArg Subtype.val (x.map_comp a b)
    change (((x.map (a ≫ b)).1.u ^ k : Rˣ) : R) * _ = ((x.map a).1.u ^ k : Rˣ) *
      (((x.map b).1.u ^ k : Rˣ) * _)
    rw [h, ← mul_assoc, ← Units.val_mul, ← mul_zpow, mul_comm (x.map a).1.u]
    rfl

/-- Its alternating sum of coface maps is the coboundary. -/
theorem objD_apply (k : ℤ) (s : ℕ) (f : ChainFunction U s) :
    (AlgebraicTopology.AlternatingCofaceMapComplex.objD (cosimplicial U k) s).hom f =
      coboundary U k s f := by
  refine funext fun R => funext fun (x : ComposableArrows (Charted U R) (s + 1)) => ?_
  let E : ((cosimplicial U k).obj ⦋s⦌ ⟶ (cosimplicial U k).obj ⦋s + 1⦌) →+ R :=
    AddMonoidHom.mk' (fun g => g.hom f R x) fun _ _ => rfl
  have h₀ : E ((cosimplicial U k).δ 0) =
      ((x.map' 0 1).1.u ^ k : Rˣ) * f R ((nerve (Charted U R)).δ 0 x) := rfl
  have h₁ (j : Fin (s + 1)) : E ((cosimplicial U k).δ j.succ) =
      f R ((nerve (Charted U R)).δ j.succ x) := by
    have h (i : Fin (s + 2)) (hi : i = 0) : (x.map (homOfLE (Fin.zero_le i))).1.u = 1 := by
      subst hi
      exact congrArg (fun g => (Subtype.val g).u) (x.map_id 0)
    refine (congrArg (fun v : Rˣ => ((v ^ k : Rˣ) : R) * f R ((nerve (Charted U R)).δ j.succ x))
      (h _ (Fin.succ_succAbove_zero j))).trans ?_
    beta_reduce
    rw [one_zpow, Units.val_one, one_mul]
  change E (∑ i : Fin (s + 2), (-1 : ℤ) ^ (i : ℕ) • (cosimplicial U k).δ i) = _
  rw [map_sum, Fin.sum_univ_succ]
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun j _ => ?_)
  · rw [Fin.val_zero, pow_zero, one_smul, h₀]
  · rw [map_zsmul, h₁, Fin.val_succ, zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]

/-- Coboundaries are cocycles. -/
theorem coboundary_coboundary (k : ℤ) (s : ℕ) (f : ChainFunction U s) :
    coboundary U k (s + 1) (coboundary U k s f) = 0 := by
  rw [← objD_apply, ← objD_apply]
  exact congrArg (fun g => g.hom f)
    (AlgebraicTopology.AlternatingCofaceMapComplex.d_squared (cosimplicial U k) s)

variable {U}

/-- The coboundary of a cochain commutes with base change. -/
theorem coboundary_mem_cochains (k : ℤ) {s : ℕ} {f : ChainFunction U s} (hf : f ∈ cochains U s) :
    coboundary U k s f ∈ cochains U (s + 1) := fun R S φ x => by
  have h (j : Fin (s + 2)) : f S ((nerve (Charted U S)).δ j (x ⋙ Charted.map φ.hom)) =
      φ.hom (f R ((nerve (Charted U R)).δ j x)) := hf R S φ ((nerve (Charted U R)).δ j x)
  have hu : ((Units.map φ.hom.toMonoidHom (x.map' 0 1).1.u ^ k : Sˣ) : S) =
      φ.hom ((x.map' 0 1).1.u ^ k : Rˣ) :=
    congrArg Units.val (map_zpow (Units.map φ.hom.toMonoidHom) _ k).symm
  have hs (j : ℕ) : (-1 : S) ^ j = φ.hom ((-1) ^ j) := by rw [map_pow, map_neg, map_one]
  refine (congrArg₂ (· + ·) (congrArg₂ (· * ·) hu (h 0)) (Finset.sum_congr rfl
    fun (j : Fin (s + 1)) _ => congrArg₂ (· * ·) (hs (j + 1)) (h j.succ))).trans ?_
  refine (congrArg₂ (· + ·) (map_mul φ.hom _ _).symm ((Finset.sum_congr rfl fun j _ =>
    (map_mul φ.hom _ _).symm).trans (map_sum φ.hom _ _).symm)).trans (map_add φ.hom _ _).symm

theorem coboundaries_le_cocycles (k : ℤ) : ∀ s, coboundaries U k s ≤ cocycles U k s
  | 0 => bot_le
  | s + 1 => by
    rintro _ ⟨f, hf, rfl⟩
    exact ⟨coboundary_mem_cochains k hf, coboundary_coboundary U k s f⟩

end Complex

/-- A value at the single curves, as a function of chains of length `0`. -/
def ofCurves (f : ∀ R : CommRingCat.{0}, WeierstrassCurve R → R) : ChainFunction U 0 :=
  fun R x => f R (x.obj' 0).curve

/-- A value at the changes of variables, as a function of chains of length `1`. -/
def ofChanges (f : ∀ R : CommRingCat.{0}, VariableChange R → R) : ChainFunction U 1 :=
  fun R x => f R (x.map' 0 1).1

theorem coboundary_ofCurves_apply (k : ℤ) (f : ∀ R : CommRingCat.{0}, WeierstrassCurve R → R)
    (R : CommRingCat.{0}) (x : ComposableArrows (Charted U R) 1) :
    coboundary U k 0 (ofCurves f) R x =
      ((x.map' 0 1).1.u ^ k : Rˣ) * f R ((x.map' 0 1).1 • (x.obj' 0).curve) -
        f R (x.obj' 0).curve := by
  have e : coboundary U k 0 (ofCurves f) R x =
      ((x.map' 0 1).1.u ^ k : Rˣ) * f R (x.obj' 1).curve + ∑ j : Fin 1, (-1 : R) ^ ((j : ℕ) + 1) *
        ofCurves f R ((nerve (Charted U R)).δ j.succ x) := rfl
  rw [e, Fin.sum_univ_one, (x.map' 0 1).2]
  change _ + (-1 : R) ^ 1 * f R (x.obj' 0).curve = _
  ring

theorem coboundary_ofChanges_apply (k : ℤ) (f : ∀ R : CommRingCat.{0}, VariableChange R → R)
    (R : CommRingCat.{0}) (x : ComposableArrows (Charted U R) 2) :
    coboundary U k 1 (ofChanges f) R x =
      ((x.map' 0 1).1.u ^ k : Rˣ) * f R (x.map' 1 2).1 - f R ((x.map' 1 2).1 * (x.map' 0 1).1) +
        f R (x.map' 0 1).1 := by
  have h : (x.map' 0 2).1 = (x.map' 1 2).1 * (x.map' 0 1).1 :=
    congrArg Subtype.val (x.map'_comp 0 1 2)
  have e : coboundary U k 1 (ofChanges f) R x =
      ((x.map' 0 1).1.u ^ k : Rˣ) * f R (x.map' 1 2).1 + ∑ j : Fin 2, (-1 : R) ^ ((j : ℕ) + 1) *
        ofChanges f R ((nerve (Charted U R)).δ j.succ x) := rfl
  rw [e, Fin.sum_univ_two, ← h]
  change _ + ((-1 : R) ^ 1 * f R (x.map' 0 2).1 + (-1 : R) ^ 2 * f R (x.map' 0 1).1) = _
  ring

/-- The coefficient `s` of the changes of variables is a cocycle with values in `ω`. -/
theorem ofChanges_s_mem_cocycles : ofChanges (U := U) (fun _ C => C.s) ∈ cocycles U 1 1 := by
  refine ⟨fun R S φ x => rfl, funext fun R => funext fun x => ?_⟩
  refine (coboundary_ofChanges_apply 1 _ R x).trans ?_
  rw [VariableChange.mul_def, zpow_one]
  change _ = (0 : R)
  ring

/-- The coefficient `a₁` is a cochain whose coboundary is `2s`. -/
theorem coboundary_a₁ :
    coboundary U 1 0 (ofCurves fun _ W => W.a₁) = 2 • ofChanges fun _ C => C.s := by
  funext R x
  rw [coboundary_ofCurves_apply, variableChange_a₁, zpow_one, ← mul_assoc, Units.mul_inv, one_mul,
    add_sub_cancel_left]
  exact (two_mul _).trans (two_nsmul _).symm

/-- The nodal cubic `y² + xy = x³` over `𝔽₂`. -/
def node : WeierstrassCurve (ZMod 2) := ⟨1, 0, 0, 0, 0⟩

/-- The cocycle `s` is no coboundary if the covering contains the nodal cubic over `𝔽₂`, since that
has an automorphism with `s = 1`. -/
theorem ofChanges_s_notMem_coboundaries {i : ι} (hi : IsUnit (classifyingHom node (U i))) :
    ofChanges (U := U) (fun _ C => C.s) ∉ coboundaries U 1 1 := by
  rintro ⟨f, -, hf⟩
  let X : Charted U (ZMod 2) := ⟨node, i, hi⟩
  let C : VariableChange (ZMod 2) := ⟨1, 0, 1, 0⟩
  have hC : C • node = node := by
    ext <;> simp [C, node, variableChange_def]
    decide
  let F : CommRingCat.{0} := .of (ZMod 2)
  let x : ComposableArrows (Charted U F) 1 := .mk₁ (⟨C, hC⟩ : X ⟶ X)
  have e : coboundary U 1 0 f F x = ((C.u ^ (1 : ℤ) : Fˣ) : F) * f F ((nerve (Charted U F)).δ 0 x) +
      ∑ j : Fin 1, (-1 : F) ^ ((j : ℕ) + 1) * f F ((nerve (Charted U F)).δ j.succ x) := rfl
  have h₀ : (nerve (Charted U F)).δ 0 x = (nerve (Charted U F)).δ 1 x := ComposableArrows.ext₀ rfl
  have h₁ : coboundary U 1 0 f F x = 0 := by
    rw [e, Fin.sum_univ_one, h₀, one_zpow, Units.val_one, one_mul]
    change _ + (-1 : F) ^ 1 * _ = _
    rw [pow_one, neg_one_mul]
    exact add_neg_cancel _
  exact one_ne_zero ((congrFun (congrFun hf F) x).symm.trans h₁ : (1 : ZMod 2) = 0)

/-- The Hopf class `η` in `H¹(M; ω)` has order `2` if `M` contains the nodal cubic over `𝔽₂`. -/
theorem exists_addOrderOf_eq_two {i : ι} (hi : IsUnit (classifyingHom node (U i))) :
    ∃ η : cohomology U 1 1, addOrderOf η = 2 := by
  let s : cocycles U 1 1 := ⟨_, ofChanges_s_mem_cocycles⟩
  let η : cocycles U 1 1 ⧸ (coboundaries U 1 1).addSubgroupOf (cocycles U 1 1) := QuotientAddGroup.mk s
  refine ⟨η, addOrderOf_eq_prime ?_ ?_⟩
  · refine (QuotientAddGroup.eq_zero_iff (2 • s)).2 (AddSubgroup.mem_addSubgroupOf.2 ?_)
    exact ⟨ofCurves fun _ W => W.a₁, fun _ _ _ _ => rfl, coboundary_a₁⟩
  · exact fun h => ofChanges_s_notMem_coboundaries hi
      (AddSubgroup.mem_addSubgroupOf.1 ((QuotientAddGroup.eq_zero_iff s).1 h))

/-- The class `η` is there for the stack of all Weierstrass curves. -/
theorem exists_eta_weierstrass : ∃ η : cohomology (fun _ : Fin 1 => 1) 1 1, addOrderOf η = 2 :=
  exists_addOrderOf_eq_two (i := 0) (by rw [map_one]; exact isUnit_one)

/-- The class `η` is there for the compactified moduli stack of elliptic curves. -/
theorem exists_eta_compactified :
    ∃ η : cohomology ![universal.c₄, universal.Δ] 1 1, addOrderOf η = 2 :=
  exists_addOrderOf_eq_two (i := 0) (by
    have h : classifyingHom node universal.c₄ = 1 := by
      simp [classifyingHom, universal, node, c₄, b₂, b₄]
    exact h ▸ isUnit_one)

section Modular

/-- The covering of the stack of all Weierstrass curves by a single affine scheme. -/
abbrev whole : Fin 1 → MvPolynomial (Fin 5) ℤ := fun _ => 1

/-- A Weierstrass curve as a curve of this covering. -/
def single {R : Type} [CommRing R] (W : WeierstrassCurve R) : Charted whole R :=
  ⟨W, 0, by rw [map_one]; exact isUnit_one⟩

/-- The value of a polynomial in the coefficients. -/
def value (p : MvPolynomial (Fin 5) ℤ) : ChainFunction whole 0 :=
  ofCurves fun _ W => classifyingHom W p

/-- The polynomials in the coefficients are all cochains of degree `0`. -/
theorem exists_eq_value {g : ChainFunction whole 0} (hg : g ∈ cochains whole 0) :
    ∃ p, value p = g := by
  refine ⟨g (.of (MvPolynomial (Fin 5) ℤ)) (.mk₀ (single universal)),
    funext fun R => funext fun x => ?_⟩
  refine (hg (.of (MvPolynomial (Fin 5) ℤ)) R (CommRingCat.ofHom (classifyingHom (x.obj' 0).curve))
    (.mk₀ (single universal))).symm.trans (congrArg (g R) ?_)
  exact ComposableArrows.ext₀
    (Charted.ext (universal_map_classifyingHom_self _) (Subsingleton.elim _ _))

theorem value_injective : Function.Injective value := fun p q h => by
  have e : classifyingHom universal p = classifyingHom universal q :=
    congrFun (congrFun h (.of (MvPolynomial (Fin 5) ℤ))) (.mk₀ (single universal))
  rwa [classifyingHom_universal] at e

/-- The cocycles of degree `0` with values in `ω^{⊗k}` are the modular forms of weight `k`. -/
theorem value_mem_cocycles_iff {k : ℤ} {p : MvPolynomial (Fin 5) ℤ} :
    value p ∈ cocycles whole k 0 ↔ p ∈ integralModularForms k := by
  constructor
  · rintro ⟨-, h⟩ R _ W C
    have e := congrFun (congrFun h (.of R)) (.mk₁ (⟨C, rfl⟩ : single W ⟶ single (C • W)))
    rw [value, coboundary_ofCurves_apply] at e
    have e₂ : ((C.u ^ k : Rˣ) : R) * classifyingHom (C • W) p = classifyingHom W p := sub_eq_zero.1 e
    rw [← e₂, ← mul_assoc, ← Units.val_mul, ← mul_zpow, inv_mul_cancel, one_zpow, Units.val_one,
      one_mul]
  · refine fun h => ⟨fun R S ψ x =>
      congrArg (fun h => h p) (classifyingHom_map (x.obj' 0).curve ψ.hom),
      funext fun R => funext fun x => ?_⟩
    rw [value, coboundary_ofCurves_apply, h, ← mul_assoc, ← Units.val_mul, ← mul_zpow,
      mul_inv_cancel, one_zpow, Units.val_one, one_mul]
    exact sub_self _

/-- The cohomology in degree `0` with values in `ω^{⊗k}` consists of the modular forms of weight
`k`. -/
theorem nonempty_cohomology_zero_addEquiv (k : ℤ) :
    Nonempty (cohomology whole 0 k ≃+ integralModularForms k) := by
  let φ : integralModularForms k →+ cocycles whole k 0 := AddMonoidHom.mk'
    (fun f => ⟨value f.1, value_mem_cocycles_iff.2 f.2⟩) fun f g => Subtype.ext <|
      funext fun _ => funext fun x => map_add (classifyingHom (x.obj' 0).curve) f.1 g.1
  have hφ : Function.Bijective φ :=
    ⟨fun f g h => Subtype.ext (value_injective (congrArg Subtype.val h)), fun ⟨g, hg⟩ => by
      obtain ⟨p, rfl⟩ := exists_eq_value hg.1
      exact ⟨⟨p, value_mem_cocycles_iff.1 hg⟩, rfl⟩⟩
  exact ⟨((QuotientAddGroup.quotientAddEquivOfEq (AddSubgroup.bot_addSubgroupOf _)).trans
    QuotientAddGroup.quotientBot).trans (AddEquiv.ofBijective φ hφ).symm⟩

end Modular

end WeierstrassCurve.CohomologySanity

end
