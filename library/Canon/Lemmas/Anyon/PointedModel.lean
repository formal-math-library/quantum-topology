import Canon.Anyon.MeasurementOnly.Points
import Canon.Lemmas.Anyon.ChargeProjection
import Canon.Lemmas.Anyon.MeasurementOnly.BraidMor
import Canon.Lemmas.AbelianCocycle.Cyclic
import Canon.Lemmas.TensorCat.VecG.Unitary
import Canon.Lemmas.TensorCat.VecG.CStarPositive
import Canon.Lemmas.TensorCat.VecG.DirectSum

/-!
# A pointed anyon model with four charges

The anyons `δ g`, `g` in the cyclic group of order four, fuse by the group law and their
counterclockwise exchange is `i ^ (a b)`. It is a unitary braided fusion category, in which every
pairwise measurement is certain.

## Main definitions

* `Anyon.PointedModel.A4`, `Anyon.PointedModel.δ`: the model and its charges.
* `Anyon.PointedModel.lineDual`: the unitary dual of a charge.
* `Anyon.PointedModel.curveProj_lines`: the projections of pairwise measurements.
-/

namespace Anyon.PointedModel

open CategoryTheory MonoidalCategory TensorCat DaggerCategory groupCohomology
open Braid.BraidGroup (σ toPerm)

noncomputable section

/-- The cyclic group of order four. -/
abbrev Z4 : Type := Multiplicative (ZMod 4)

/-- The generator. -/
def g₁ : Z4 := Multiplicative.ofAdd 1

/-- The exchange of two charges: `i` to the product of their residues. -/
def exch (a b : Z4) : ℂˣ := (Units.mk0 Complex.I Complex.I_ne_zero) ^ (a.toAdd.val * b.toAdd.val)

/-- The fourth power of `i` is `1`. -/
theorem I_pow_four : (Units.mk0 Complex.I Complex.I_ne_zero : ℂˣ) ^ 4 = 1 := by
  ext; simp [Complex.I_pow_four]

/-- The exchange is a character in its first argument. -/
theorem exch_mul (a b d : Z4) : exch (a * b) d = exch a d * exch b d := by
  rw [exch, exch, exch, ← pow_add, ← add_mul, toAdd_mul, ZMod.val_add]
  rw [pow_eq_pow_mod ((a.toAdd.val + b.toAdd.val) * d.toAdd.val) I_pow_four,
    pow_eq_pow_mod ((a.toAdd.val + b.toAdd.val) % 4 * d.toAdd.val) I_pow_four, Nat.mul_mod,
    Nat.mod_mod, ← Nat.mul_mod]

/-- The exchange is symmetric. -/
theorem exch_comm (a b : Z4) : exch a b = exch b a := by rw [exch, exch, mul_comm]

/-- The abelian cocycle of the model. -/
abbrev ζ : mulAbelianCocycles₃ Z4 ℂˣ :=
  mulAbelianCocycles₃.ofBicharacter exch exch_mul fun a b d => by
    rw [exch_comm, exch_mul, exch_comm b, exch_comm d]

instance isUnitaryAbelianCocycle : VecG.IsUnitaryAbelianCocycle ζ where
  norm_assoc_eq_one _ _ _ := by simp [ζ, mulAbelianCocycles₃.ofBicharacter]
  norm_braid_eq_one a b := by simp [ζ, mulAbelianCocycles₃.ofBicharacter, exch]

/-- The four anyons with the exchange `i ^ (a b)`. -/
abbrev A4 := VecG ℂ (mulAbelianCocycles₃.toCocycle ζ)

instance isCStarFusion : IsCStarFusion A4 where
  cstarPositive := VecG.isCStarPositive _

instance simple_line (g : Z4) : Simple (VecG.single ℂ (mulAbelianCocycles₃.toCocycle ζ) g : A4) :=
  VecG.single_simple g

/-- The charge of degree `g`. -/
abbrev δ (g : Z4) : A4 := VecG.single ℂ (mulAbelianCocycles₃.toCocycle ζ) g

/-- A line has one basis vector. -/
@[reducible] def uniqueLine (g : Z4) : Unique (δ g).ι := inferInstanceAs (Unique PUnit)

/-- The unit has one basis vector. -/
@[reducible] def uniqueUnit : Unique (𝟙_ A4).ι := inferInstanceAs (Unique PUnit)

/-- A product of lines has one basis vector. -/
@[reducible] def uniqueTensor (X Y : A4) [Unique X.ι] [Unique Y.ι] : Unique (X ⊗ Y).ι :=
  { default := (default, default)
    uniq := fun _ => Prod.ext (Unique.eq_default _) (Unique.eq_default _) }

attribute [local instance] uniqueLine uniqueUnit uniqueTensor

/-- The scalar of a morphism of lines. -/
def val {X Y : A4} [Unique X.ι] [Unique Y.ι] (f : X ⟶ Y) : ℂ := VecG.mat f default default

section

variable {X Y Z W : A4} [Unique X.ι] [Unique Y.ι] [Unique Z.ι] [Unique W.ι]

/-- A morphism of lines is determined by its scalar. -/
theorem val_ext {f g : X ⟶ Y} (h : val f = val g) : f = g :=
  VecG.hom_ext fun i j => by rwa [Unique.eq_default i, Unique.eq_default j]

/-- The scalar of a composite is the product of the scalars. -/
theorem val_comp (f : X ⟶ Y) (g : Y ⟶ Z) : val (f ≫ g) = val f * val g := by
  rw [val, VecG.mat_comp_apply, Fintype.sum_unique]; rfl

/-- The identity of a line has scalar `1`. -/
theorem val_id : val (𝟙 X) = 1 := by simp [val]

/-- The adjoint has the conjugate scalar. -/
theorem val_dagger (f : X ⟶ Y) : val (dagger f) = star (val f) := rfl

/-- A factor on the left leaves the scalar. -/
theorem val_whiskerLeft (f : Y ⟶ Z) : val (X ◁ f) = val f := by
  rw [val, VecG.mat_whiskerLeft]
  simp only [val, Unique.eq_default, if_true]

/-- A factor on the right leaves the scalar. -/
theorem val_whiskerRight (f : Y ⟶ Z) : val (f ▷ X) = val f := by
  rw [val, VecG.mat_whiskerRight]
  simp only [val, Unique.eq_default, if_true]

/-- The scalar of a monomial morphism. -/
theorem val_mono (e : X.ι ≃ Y.ι) (he : VecG.Obj.DegPreserving X Y e) (s : X.ι → ℂ) :
    val (VecG.mono e he s) = s default := by
  rw [val, VecG.mat_mono_apply, if_pos (Subsingleton.elim _ _)]

/-- The scalar of a multiple. -/
theorem val_smul (c : ℂ) (f : X ⟶ Y) : val (c • f) = c * val f := rfl

/-- The associator of lines is `1`. -/
theorem val_associator : val (α_ X Y Z).hom = 1 ∧ val (α_ X Y Z).inv = 1 := by
  constructor <;>
  · simp only [VecG.associator_hom_eq, VecG.associator_inv_eq]
    exact (val_mono _ _ _).trans (by simp [mulAbelianCocycles₃.toCocycle, ζ,
      mulAbelianCocycles₃.ofBicharacter])

/-- The left unitor of lines is `1`. -/
theorem val_leftUnitor : val (λ_ X).hom = 1 ∧ val (λ_ X).inv = 1 := by
  constructor <;>
  · simp only [VecG.leftUnitor_hom_eq, VecG.leftUnitor_inv_eq]
    exact (val_mono _ _ _).trans (by simp [mulAbelianCocycles₃.toCocycle, ζ,
      mulAbelianCocycles₃.ofBicharacter])

/-- The braiding of lines is the exchange. -/
theorem val_braiding : val (β_ X Y).hom = exch (X.deg default) (Y.deg default) := by
  change val (VecG.braidingIso _ X Y).hom = _
  rw [VecG.braidingIso_hom, val_mono]
  rfl

end

/-- The exchange of two generators is `i`. -/
theorem exch_g₁ : (exch g₁ g₁ : ℂ) = Complex.I := by
  rw [exch, show g₁.toAdd.val = 1 from by decide]
  simp

/-- The charge projection of a line is the identity at its charge and zero at every other. -/
theorem chargeProj_line (g : Z4) (X : A4) [Unique X.ι] :
    chargeProj (SimpleClass.mk (δ g)) X = if X.deg default = g then 𝟙 X else 0 := by
  refine (chargeProj_unique _ _ (fun f => ?_) fun d hd f => ?_).symm
  · split_ifs with h
    · exact Category.comp_id f
    · obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso (δ g)
      have h0 : e.inv ≫ f = 0 := VecG.hom_ext fun i j => by
        rw [Unique.eq_default j]
        exact VecG.mat_eq_zero _ (fun h' => h h'.symm)
      rw [Limits.comp_zero, ← Category.id_comp f, ← e.hom_inv_id, Category.assoc, h0,
        Limits.comp_zero]
  · split_ifs with h
    · obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso (δ g)
      have i : X ≅ δ g := VecG.monoIso (Equiv.ofUnique X.ι PUnit)
        (fun j => by rw [Unique.eq_default j]; exact h.symm) (fun _ => 1)
      have h0 : (f ≫ i.hom) ≫ e.inv = 0 := SimpleClass.hom_out_eq_zero_of_ne hd _
      rw [Preadditive.IsIso.comp_right_eq_zero, Preadditive.IsIso.comp_right_eq_zero] at h0
      rw [h0, Limits.zero_comp]
    · exact Limits.comp_zero

/-- The right unitor of lines is `1`. -/
theorem val_rightUnitor {X : A4} [Unique X.ι] : val (ρ_ X).hom = 1 ∧ val (ρ_ X).inv = 1 := by
  constructor <;>
  · simp only [VecG.rightUnitor_hom_eq, VecG.rightUnitor_inv_eq]
    exact (val_mono _ _ _).trans (by simp [mulAbelianCocycles₃.toCocycle, ζ,
      mulAbelianCocycles₃.ofBicharacter])

/-- The creation of a pair of lines of inverse charges, with scalar `1`. -/
def create (a b : Z4) (h : a * b = 1) : 𝟙_ A4 ⟶ δ a ⊗ δ b :=
  VecG.mono (Equiv.ofUnique _ _) (fun _ => h) fun _ => 1

/-- A created pair has scalar `1`. -/
theorem val_create (a b : Z4) (h : a * b = 1) : val (create a b h) = 1 :=
  val_mono _ _ _

/-- The unitary dual of a line: the line of the inverse charge. -/
def lineDual (g : Z4) : UnitaryDual (δ g) where
  dual := δ g⁻¹
  coev := create g g⁻¹ (mul_inv_cancel g)
  coev' := create g⁻¹ g (inv_mul_cancel g)
  zigzag := val_ext (by
    simp [val_comp, val_whiskerLeft, val_whiskerRight, val_dagger, val_associator,
      val_leftUnitor, val_rightUnitor, val_create])
  zigzag_dual := val_ext (by
    simp [val_comp, val_whiskerLeft, val_whiskerRight, val_dagger, val_associator,
      val_leftUnitor, val_rightUnitor, val_create])
  balanced := val_ext (by simp [val_comp, val_dagger, val_create])

/-- The standard projection on a line of lines: the identity or zero. -/
theorem adjacentProj_lines (z : Z4) : ∀ (i : ℕ) (L : List Z4) (h : i + 1 < L.length),
    adjacentProj (SimpleClass.mk (δ z)) i (L.map δ) =
      if L[i] * L[i + 1] = z then 𝟙 _ else 0
  | 0, a :: b :: L, _ => by
    change (α_ (δ a) (δ b) _).inv ≫ chargeProj _ (δ a ⊗ δ b) ▷ _ ≫ (α_ (δ a) (δ b) _).hom =
      if a * b = z then 𝟙 (δ a ⊗ (δ b ⊗ chargeTensor (L.map δ))) else 0
    rw [chargeProj_line]
    have hd : (δ a ⊗ δ b).deg default = a * b := rfl
    rw [hd]
    have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := A4)
    split_ifs <;> simp
  | i + 1, a :: L, h => by
    have hi : i + 1 < L.length := by simpa using h
    change δ a ◁ adjacentProj _ i (L.map δ) =
      if L[i] * L[i + 1] = z then 𝟙 (δ a ⊗ chargeTensor (L.map δ)) else 0
    rw [adjacentProj_lines z i L hi]
    have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := A4)
    split_ifs <;> simp
  | 0, [], h | 0, [_], h | _ + 1, [], h => absurd h (by simp)

/-- The charges `f` at the points of a line. -/
abbrev lines {N : ℕ} (f : Fin N → Z4) : Fin N → A4 :=
  fun i => δ (f i)

/-- The projection of a pairwise measurement in the model: the identity if the two enclosed
charges fuse to the outcome and zero otherwise. -/
theorem curveProj_lines (z : Z4) {N : ℕ} (g : Braid.BraidGroup N) (j : Fin (N - 1))
    (f : Fin N → Z4) :
    curveProj (SimpleClass.mk (δ z)) (g, j) (lines f) =
      if f (toPerm N g ⟨j.val, by omega⟩) * f (toPerm N g ⟨j.val + 1, by omega⟩) = z then 𝟙 _
      else 0 := by
  have hP : ∀ (L : List A4), L = (List.ofFn fun i => f (toPerm N g i)).map δ →
      adjacentProj (SimpleClass.mk (δ z)) j.val L =
        if f (toPerm N g ⟨j.val, by omega⟩) * f (toPerm N g ⟨j.val + 1, by omega⟩) = z
        then 𝟙 _ else 0 := by
    rintro _ rfl
    rw [adjacentProj_lines z j.val _ (by simp; omega)]
    simp
  change braidMor _ _ _ _ ≫ adjacentProj _ j.val _ ≫ braidMor _ _ _ _ = _
  rw [hP (List.ofFn fun i => lines f (toPerm N g i)) (List.map_ofFn (f := fun i => f (toPerm N g i)) (g := δ)).symm]
  split_ifs
  · rw [Category.id_comp, braidMor_inv_comp]
  · simp

end

end Anyon.PointedModel
