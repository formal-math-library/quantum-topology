import Canon.AlgebraicGeometry.IndCoh.UnitalStructure.CorrespondenceSpace
import Canon.Lemmas.ComplementaryLemmas.ActionBar
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.CategoryTheory.Monoidal.Internal.Types.Grp
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.RingTheory.Derivation.Basic

/-!
# Functions with poles at finitely many points, and gauge transformations

Let `P` be a set of points of a curve, `B` the set of functions of some kind on a punctured disc and
`O ⊆ B` the set of those which extend to the disc. For finite sets `x ⊆ x'` of points,
`ComplementaryLemmas.PolarFn O x x'` is the set of functions on the discs around `x'` with poles in `x`.
For `x = x'` these form a factorization space which is unital in correspondences,
`ComplementaryLemmas.polarSpace O`.

If a group `A` acts on `B` and a subgroup `U` preserves `O`, then the functions with values in `A`
and `U` act on those with values in `B` and `O`. `ComplementaryLemmas.gaugeAction` is the example of the
group `GL_n` acting on connections by gauge transformations.
-/

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry

namespace ComplementaryLemmas

variable {P : Type u} [DecidableEq P]

section Space

variable {B : Type u} {O : Set B}

variable (O) in
/-- The functions on the discs around the points of `x'` with poles in `x`. -/
def PolarFn (x x' : Finset P) : Type u := {φ : x' → B // ∀ p : x', p.1 ∉ x → φ p ∈ O}

/-- The restriction of functions to fewer points. -/
def PolarFn.restrict {x x' y y' : Finset P} (h : x' ≤ y') (h' : y ∩ x' ≤ x) :
    PolarFn O y y' ⟶ PolarFn O x x' :=
  TypeCat.ofHom fun φ => ⟨fun p => φ.1 ⟨p.1, h p.2⟩, fun _ hp => φ.2 _ fun hy =>
    hp (h' (Finset.mem_inter.2 ⟨hy, Subtype.prop _⟩))⟩

/-- A function on `x' ∪ y'` from functions on `x'` and `y'`. -/
def PolarFn.glue {x x' y y' : Finset P} (φ : PolarFn O x x') (ψ : PolarFn O y y') :
    PolarFn O (x ∪ y) (x' ∪ y') :=
  ⟨fun p => if h : p.1 ∈ x' then φ.1 ⟨p.1, h⟩ else
    ψ.1 ⟨p.1, (Finset.mem_union.1 p.2).resolve_left h⟩, fun p hp => by
      rw [Finset.mem_union, not_or] at hp
      beta_reduce
      split
      · exact φ.2 _ hp.1
      · exact ψ.2 _ hp.2⟩

/-- Functions on a disjoint union are pairs of functions. -/
def PolarFn.isLimit {x x' y y' : Finset P} (h : Disjoint x' y') (hx : (x ∪ y) ∩ x' ≤ x)
    (hy : (x ∪ y) ∩ y' ≤ y) :
    IsLimit (BinaryFan.mk (PolarFn.restrict (O := O) (y' := x' ∪ y') Finset.subset_union_left hx)
      (PolarFn.restrict (O := O) (y' := x' ∪ y') Finset.subset_union_right hy)) :=
  BinaryFan.IsLimit.mk _ (fun f g => TypeCat.ofHom fun z => (f z).glue (g z))
    (fun f g => ConcreteCategory.hom_ext _ _ fun z => Subtype.ext <| funext fun v => dif_pos v.2)
    (fun f g => ConcreteCategory.hom_ext _ _ fun z => Subtype.ext <| funext fun v =>
      dif_neg (Finset.disjoint_right.1 h v.2))
    (fun f g m h₁ h₂ => ConcreteCategory.hom_ext _ _ fun z => Subtype.ext <| funext fun v => by
      change (m z).1 v = if hv : v.1 ∈ x' then (f z).1 ⟨v.1, hv⟩ else
        (g z).1 ⟨v.1, (Finset.mem_union.1 v.2).resolve_left hv⟩
      split
      · exact congrFun (congrArg Subtype.val (types_congr_hom h₁ z)) ⟨v.1, _⟩
      · exact congrFun (congrArg Subtype.val (types_congr_hom h₂ z)) ⟨v.1, _⟩)

variable (P O) in
/-- The functions on the punctured discs around finite sets of points; the correspondences are the
functions on the discs around `x'` with poles in `x ⊆ x'`. -/
def polarSpace : UnitalCorrespondenceSpace P (Type u) where
  obj x := PolarFn O x x
  isTerminalEmpty := IsTerminal.ofUniqueHom
    (fun _ => TypeCat.ofHom fun _ => ⟨fun p => absurd p.2 (Finset.notMem_empty _),
      fun p => absurd p.2 (Finset.notMem_empty _)⟩)
    (fun _ _ => ConcreteCategory.hom_ext _ _ fun _ => Subtype.ext <| funext fun v =>
      absurd v.2 (Finset.notMem_empty _))
  proj h := PolarFn.restrict h Finset.inter_subset_right
  proj_refl _ := rfl
  proj_trans _ _ := rfl
  isLimitFactor S T h := PolarFn.isLimit h _ _
  corr {x x'} _ := PolarFn O x x'
  small f := PolarFn.restrict (leOfHom f) Finset.inter_subset_left
  big f := PolarFn.restrict le_rfl Finset.inter_subset_right
  corrId _ := Iso.refl _
  small_id _ := rfl
  big_id _ := rfl
  compFst f g := PolarFn.restrict (leOfHom g) Finset.inter_subset_left
  compSnd f g := PolarFn.restrict le_rfl (Finset.inter_subset_left.trans (leOfHom f))
  isPullback {x₀ x₁ x₂} f g := by
    rw [Types.isPullback_iff]
    refine ⟨rfl, fun x y ⟨_, h⟩ => Subtype.ext (congrArg Subtype.val h :),
      fun a b h => ⟨⟨b.1, fun p hp => ?_⟩, ?_, rfl⟩⟩
    · by_cases hp' : p.1 ∈ x₁
      · exact congrFun (congrArg Subtype.val h) ⟨p.1, hp'⟩ ▸ a.2 ⟨p.1, hp'⟩ hp
      · exact b.2 p hp'
    · exact Subtype.ext (congrArg Subtype.val h).symm
  small_comp _ _ := rfl
  big_comp _ _ := rfl
  corrProj _ _ _ hA' hBA := PolarFn.restrict hA' hBA
  corrProj_refl _ := rfl
  corrProj_trans _ _ _ _ _ _ _ _ _ := rfl
  corrProj_small _ _ _ _ _ := rfl
  corrProj_big _ _ _ _ _ := rfl
  isLimitCorrFactor _ _ h' := PolarFn.isLimit h' _ _

end Space

section Action

/-- A group, as a group object of the category of types. -/
noncomputable abbrev grpObjOfGroup (A : Type u) [Group A] : GrpObj A :=
  (GrpTypeEquivalenceGrp.inverse.obj (GrpCat.of A)).grp

/-- An action of a group on a set, as an action of the group object. -/
noncomputable abbrev modObjOfMulAction (A B : Type u) [Group A] [MulAction A B] :
    @ModObj (Type u) _ _ (Type u) _ _ A (grpObjOfGroup A).toMonObj B :=
  @ModObj.mk _ _ _ _ _ _ A (grpObjOfGroup A).toMonObj B (TypeCat.ofHom fun p => p.1 • p.2)
    (ConcreteCategory.hom_ext _ _ fun p => one_smul A p.2)
    (ConcreteCategory.hom_ext _ _ fun p => mul_smul p.1.1 p.1.2 p.2)

variable {A : Type u} [Group A] (U : Subgroup A)

/-- Functions with values in a group form a group. -/
instance (x x' : Finset P) : Group (PolarFn (U : Set A) x x') :=
  inferInstanceAs (Group (({
    carrier := {φ | ∀ p : x', p.1 ∉ x → φ p ∈ U}
    one_mem' := fun _ _ => U.one_mem
    mul_mem' := fun h h' p hp => U.mul_mem (h p hp) (h' p hp)
    inv_mem' := fun h p hp => U.inv_mem (h p hp) } : Subgroup (x' → A))))

variable {B : Type u} [MulAction A B] (O : Set B) [hO : Fact (∀ u ∈ U, ∀ b ∈ O, u • b ∈ O)]

/-- The pointwise action. -/
instance (x x' : Finset P) : MulAction (PolarFn (U : Set A) x x') (PolarFn O x x') where
  smul φ ψ := ⟨fun p => φ.1 p • ψ.1 p, fun p hp => hO.1 _ (φ.2 p hp) _ (ψ.2 p hp)⟩
  one_smul ψ := Subtype.ext <| funext fun p => one_smul A (ψ.1 p)
  mul_smul φ φ' ψ := Subtype.ext <| funext fun p => mul_smul (φ.1 p) (φ'.1 p) (ψ.1 p)

noncomputable instance (x : Finset P) : GrpObj ((polarSpace P (U : Set A)).obj x) :=
  grpObjOfGroup (PolarFn (U : Set A) x x)

noncomputable instance {x x' : Finset P} (f : x ⟶ x') :
    GrpObj ((polarSpace P (U : Set A)).corr f) :=
  grpObjOfGroup (PolarFn (U : Set A) x x')

noncomputable instance (x : Finset P) :
    ModObj ((polarSpace P (U : Set A)).obj x) ((polarSpace P O).obj x) :=
  modObjOfMulAction (PolarFn (U : Set A) x x) (PolarFn O x x)

noncomputable instance {x x' : Finset P} (f : x ⟶ x') :
    ModObj ((polarSpace P (U : Set A)).corr f) ((polarSpace P O).corr f) :=
  modObjOfMulAction (PolarFn (U : Set A) x x') (PolarFn O x x')

/-- The restriction of functions respects products and actions. -/
theorem isEquivariantPair_restrict {x x' y y' : Finset P} (h : x' ≤ y') (h' : y ∩ x' ≤ x) :
    @IsEquivariantPair _ _ _ _ _ _ _ (grpObjOfGroup _).toMonObj (grpObjOfGroup _).toMonObj
      (modObjOfMulAction _ _) (modObjOfMulAction _ _)
      (PolarFn.restrict (O := (U : Set A)) h h') (PolarFn.restrict (O := O) h h') :=
  @IsEquivariantPair.mk _ _ _ _ _ _ _ (_) (_) (_) (_) _ _
    (@IsMonHom.mk _ _ _ _ _ (_) (_) _ rfl rfl) rfl

end Action

section Gauge

variable {k : Type*} {K : Type u} [CommRing k] [CommRing K] [Algebra k K] (δ : Derivation k K K)
  {n : ℕ}

theorem map_mul_of_derivation (a b : Matrix (Fin n) (Fin n) K) :
    (a * b).map δ = a * b.map δ + a.map δ * b := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, map_sum, Derivation.leibniz,
    smul_eq_mul, Finset.sum_add_distrib, mul_comm (b _ _)]

theorem map_one_of_derivation : (1 : Matrix (Fin n) (Fin n) K).map δ = 0 := by
  ext i j
  by_cases h : i = j <;> simp [h]

/-- The matrix of the connection `g (d + M) g⁻¹`. -/
def gauge (g : (Matrix (Fin n) (Fin n) K)ˣ) (M : Matrix (Fin n) (Fin n) K) :
    Matrix (Fin n) (Fin n) K :=
  g.1 * M * g⁻¹.1 + g.1 * g⁻¹.1.map δ

theorem gauge_one (M : Matrix (Fin n) (Fin n) K) : gauge δ 1 M = M := by
  change 1 * M * 1 + 1 * (1 : Matrix (Fin n) (Fin n) K).map δ = M
  rw [map_one_of_derivation, one_mul, mul_one, mul_zero, add_zero]

theorem gauge_mul (g h : (Matrix (Fin n) (Fin n) K)ˣ) (M : Matrix (Fin n) (Fin n) K) :
    gauge δ (g * h) M = gauge δ g (gauge δ h M) := by
  rw [gauge, mul_inv_rev, Units.val_mul, Units.val_mul, map_mul_of_derivation]
  simp only [gauge, mul_add, add_mul, mul_assoc, Units.mul_inv_cancel_left]
  abel

/-- The connections `d + M` of rank `n` over a ring with the derivation `δ`, given by their matrices
`M`. -/
@[nolint unusedArguments]
def ConnectionMatrix (_ : Derivation k K K) (n : ℕ) := Matrix (Fin n) (Fin n) K

/-- The matrix `g` brings the connection `d + M` to `g (d + M) g⁻¹`. -/
instance (n : ℕ) : MulAction (Matrix (Fin n) (Fin n) K)ˣ (ConnectionMatrix δ n) where
  smul := gauge δ
  one_smul := gauge_one δ
  mul_smul := gauge_mul δ

variable (O : Subring K)

/-- The gauge transformations over a subring. -/
def regularGauge (n : ℕ) : Subgroup (Matrix (Fin n) (Fin n) K)ˣ :=
  (O.matrix (n := Fin n)).toSubmonoid.units

/-- The connections over a subring. -/
def regularConnection (n : ℕ) : Set (ConnectionMatrix δ n) := {M | ∀ i j : Fin n, M i j ∈ O}

/-- Gauge transformations over a subring preserve the connections over it. -/
theorem smul_mem_regularConnection (hO : ∀ a ∈ O, δ a ∈ O) :
    ∀ g ∈ regularGauge O n, ∀ M ∈ regularConnection δ O n, g • M ∈ regularConnection δ O n :=
  fun _ hg _ hM => (O.matrix (n := Fin n)).add_mem (mul_mem (mul_mem hg.1 hM) hg.2)
    (mul_mem hg.1 fun i j => hO _ (hg.2 i j))

variable (P)

/-- The connections of rank `n` on the punctured discs around finite sets of points: `K` consists of
the functions on a punctured disc, and `O` of those on the disc. -/
def connectionSpace (n : ℕ) : UnitalCorrespondenceSpace P (Type u) :=
  polarSpace P (regularConnection δ O n)

/-- The gauge transformations of rank `n` over these punctured discs. -/
def gaugeSpace (n : ℕ) : UnitalCorrespondenceSpace P (Type u) :=
  polarSpace P (regularGauge O n : Set (Matrix (Fin n) (Fin n) K)ˣ)

noncomputable instance (x : Finset P) : GrpObj ((gaugeSpace P O n).obj x) :=
  grpObjOfGroup (PolarFn (regularGauge O n : Set (Matrix (Fin n) (Fin n) K)ˣ) x x)

noncomputable instance {x x' : Finset P} (f : x ⟶ x') : GrpObj ((gaugeSpace P O n).corr f) :=
  grpObjOfGroup (PolarFn (regularGauge O n : Set (Matrix (Fin n) (Fin n) K)ˣ) x x')

variable [hO : Fact (∀ a ∈ O, δ a ∈ O)]

instance : Fact (∀ g ∈ regularGauge O n, ∀ M ∈ regularConnection δ O n,
    g • M ∈ regularConnection δ O n) :=
  ⟨smul_mem_regularConnection δ O hO.1⟩

noncomputable instance (x : Finset P) :
    ModObj ((gaugeSpace P O n).obj x) ((connectionSpace P δ O n).obj x) :=
  modObjOfMulAction (PolarFn (regularGauge O n : Set (Matrix (Fin n) (Fin n) K)ˣ) x x)
    (PolarFn (regularConnection δ O n) x x)

noncomputable instance {x x' : Finset P} (f : x ⟶ x') :
    ModObj ((gaugeSpace P O n).corr f) ((connectionSpace P δ O n).corr f) :=
  modObjOfMulAction (PolarFn (regularGauge O n : Set (Matrix (Fin n) (Fin n) K)ˣ) x x')
    (PolarFn (regularConnection δ O n) x x')

end Gauge

end ComplementaryLemmas
