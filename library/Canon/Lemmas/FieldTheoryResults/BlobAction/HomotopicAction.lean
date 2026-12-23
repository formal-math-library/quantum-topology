/-
Maps homotopic to a strict action are coherently associative actions.
-/
import Canon.Lemmas.FieldTheoryResults.BlobAction.Transfer
import Mathlib.Algebra.Homology.HomotopyCofiber

/-!
# Actions homotopic to strict actions

Let a differential graded algebra `A` act strictly on a complex `B` and let `e : A ⊗ B ⟶ B` be
homotopic to that action.  Then `e` is the first operation of an A∞ module on `B`, so it is also
associative up to homotopy: `B` is a retract up to homotopy of the sum of `B` and the free module
on its cone, and `e` is the action transferred along the retraction.  No module has to be
projective and no unit law is asked of the action.

## Main results

* `FieldTheoryResults.BlobAction.exists_aInfinityModule_of_homotopy`.
-/

open CategoryTheory Limits MonoidalCategory DirectSum ChainFactorization
open scoped MonObj TensorProduct

universe u

noncomputable section

namespace FieldTheoryResults.BlobAction

variable {R : Type u} [CommRing R]

section Cone

variable (B : ChainComplex (ModuleCat.{u} R) ℕ)

/-- The cone on a complex. -/
abbrev identityCone : ChainComplex (ModuleCat.{u} R) ℕ :=
  HomologicalComplex.homotopyCofiber (𝟙 B)

/-- The contraction of the cone on a complex: the end of the cylinder moved to the cone. -/
theorem nullHomotopicMap'_cone :
    Homotopy.nullHomotopicMap' (fun i j (h : (ComplexShape.down ℕ).Rel j i) =>
      HomologicalComplex.homotopyCofiber.sndX (𝟙 B) i ≫
        HomologicalComplex.homotopyCofiber.inlX (𝟙 B) i j h) = 𝟙 (identityCone B) := by
  ext j : 1
  rcases j with _ | j
  · rw [Homotopy.nullHomotopicMap'_f_of_not_rel_left (show (ComplexShape.down ℕ).Rel 1 0 from rfl)
      (fun l hl => Nat.succ_ne_zero l hl)]
    refine HomologicalComplex.homotopyCofiber.ext_from_X' (𝟙 B) 0 (by simp) ?_
    simp [HomologicalComplex.homotopyCofiber.inlX_d' (𝟙 B) 1 0
      (show (ComplexShape.down ℕ).Rel 1 0 from rfl) (fun h => Nat.succ_ne_zero _ h)]
  · rw [Homotopy.nullHomotopicMap'_f (show (ComplexShape.down ℕ).Rel (j + 2) (j + 1) from rfl)
      (show (ComplexShape.down ℕ).Rel (j + 1) j from rfl)]
    refine HomologicalComplex.homotopyCofiber.ext_from_X (𝟙 B) j (j + 1)
      (show (ComplexShape.down ℕ).Rel (j + 1) j from rfl) ?_ ?_
    · rcases j with _ | j
      · simp [HomologicalComplex.homotopyCofiber.inlX_d'_assoc (𝟙 B) 1 0
      (show (ComplexShape.down ℕ).Rel 1 0 from rfl) (fun h => Nat.succ_ne_zero _ h)]
      · simp [HomologicalComplex.homotopyCofiber.inlX_d_assoc (𝟙 B) (j + 2) (j + 1) j
        (show (ComplexShape.down ℕ).Rel (j + 2) (j + 1) from rfl)
        (show (ComplexShape.down ℕ).Rel (j + 1) j from rfl)]
    · simp [HomologicalComplex.homotopyCofiber.inlX_d (𝟙 B) (j + 2) (j + 1) j
        (show (ComplexShape.down ℕ).Rel (j + 2) (j + 1) from rfl)
        (show (ComplexShape.down ℕ).Rel (j + 1) j from rfl)]

/-- The cone on a complex is contractible. -/
def coneContraction : Homotopy (𝟙 (identityCone B)) 0 :=
  (Homotopy.ofEq (nullHomotopicMap'_cone B).symm).trans (Homotopy.nullHomotopy' _)

variable (A : ChainComplex (ModuleCat.{u} R) ℕ)

/-- A complex tensored with a cone is contractible. -/
def tensorConeContraction : Homotopy (𝟙 (A ⊗ identityCone B)) 0 :=
  ((Homotopy.ofEq (MonoidalCategory.whiskerLeft_id A (identityCone B)).symm).trans
    (HomologicalComplex.mapBifunctorMapHomotopy₂ (𝟙 A) (coneContraction B)
      (curriedTensor (ModuleCat.{u} R)) (.down ℕ))).trans
    (Homotopy.ofEq (by
      ext n : 1
      refine HomologicalComplex.mapBifunctor.hom_ext fun p q hpq => ?_
      simp))

variable {A B} {X : ChainComplex (ModuleCat.{u} R) ℕ} {g : A ⊗ B ⟶ X} (h : Homotopy g 0)

/-- A homotopy on homogeneous elements. -/
def homotopyPairing {p q n : ℕ} (hn : p + q = n) :
    A.X p →ₗ[R] B.X q →ₗ[R] X.X (n + 1) :=
  (TensorProduct.mk R (A.X p) (B.X q)).compr₂
    ((h.hom n (n + 1)).hom ∘ₗ (HomologicalComplex.ιTensorObj A B p q n hn).hom)

/-- The identity of a homotopy on homogeneous elements. -/
theorem d_homotopyPairing {p q n : ℕ} (hn : p + q = n) (x : A.X p) (y : B.X q) :
    (X.d (n + 1) n).hom (homotopyPairing h hn x y) = pairing g hn x y -
      match n, hn with
      | 0, _ => 0
      | m + 1, _ =>
        (if hp : p - 1 + q = m then homotopyPairing h hp ((A.d p (p - 1)).hom x) y else 0) +
          (-1 : R) ^ p • (if hq : p + (q - 1) = m then
            homotopyPairing h hq x ((B.d q (q - 1)).hom y) else 0) := by
  have e := congr(ModuleCat.Hom.hom $(h.comm n)
    ((HomologicalComplex.ιTensorObj A B p q n hn).hom (x ⊗ₜ y)))
  rcases n with _ | m
  · rw [Homotopy.dNext_zero_chainComplex, Homotopy.prevD_chainComplex] at e
    simp only [HomologicalComplex.zero_f, add_zero, zero_add, ModuleCat.hom_comp,
      LinearMap.comp_apply] at e
    rw [sub_zero]
    exact e.symm
  · rw [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex] at e
    simp only [HomologicalComplex.zero_f, add_zero, ModuleCat.hom_comp, ModuleCat.hom_add,
      LinearMap.add_apply, LinearMap.comp_apply] at e
    rw [eq_sub_iff_add_eq', eq_comm]
    refine e.trans (congrArg (· + _) ?_)
    have e2 := congr((h.hom m (m + 1)).hom (ModuleCat.Hom.hom
      $(ι_tensor_d (X := A) (Y := B) hn (rfl : m + 1 = m + 1)) (x ⊗ₜ y)))
    refine e2.trans ?_
    rw [ModuleCat.hom_add, ModuleCat.hom_zsmul, LinearMap.add_apply, LinearMap.smul_apply,
      map_add, map_zsmul]
    congr 1
    · split_ifs
      · rfl
      · simp
    · rw [← Int.cast_smul_eq_zsmul R]
      congr 1
      · push_cast; rfl
      · split_ifs
        · rfl
        · simp

/-- The second component of an element of a cone. -/
def coneSnd (B : ChainComplex (ModuleCat.{u} R) ℕ) (q : ℕ) :
    (identityCone B).X q →ₗ[R] B.X q :=
  (HomologicalComplex.homotopyCofiber.sndX (𝟙 B) q).hom

/-- The first component of an element of a cone. -/
def coneFst (B : ChainComplex (ModuleCat.{u} R) ℕ) (q : ℕ) :
    (identityCone B).X (q + 1) →ₗ[R] B.X q :=
  (HomologicalComplex.homotopyCofiber.fstX (𝟙 B) (q + 1) q
    (show (ComplexShape.down ℕ).Rel (q + 1) q from rfl)).hom

/-- The component `A_p ⊗ B_(q-1)` of a map out of `A` tensored with the cone. -/
def coneFstPart : ∀ {p q n : ℕ}, p + q = n → A.X p →ₗ[R] (identityCone B).X q →ₗ[R] X.X n
  | _, 0, _, _ => 0
  | p, q + 1, 0, hn => absurd hn (by omega)
  | p, q + 1, m + 1, hn => (-1 : R) ^ p • (homotopyPairing h (p := p) (q := q) (n := m)
      (by omega)).compl₂ (coneFst B q)

/-- The map out of `A` tensored with the cone that restricts to a null homotopic map. -/
def coneExtensionPairing {p q n : ℕ} (hn : p + q = n) :
    A.X p →ₗ[R] (identityCone B).X q →ₗ[R] X.X n :=
  (pairing g hn).compl₂ (coneSnd B q) + coneFstPart h hn

/-- The second component of the differential of a cone. -/
theorem coneSnd_d {q : ℕ} (z : (identityCone B).X (q + 1)) :
    coneSnd B q (((identityCone B).d (q + 1) q).hom z) =
      coneFst B q z + (B.d (q + 1) q).hom (coneSnd B (q + 1) z) :=
  congr(ModuleCat.Hom.hom $(HomologicalComplex.homotopyCofiber.d_sndX (𝟙 B) (q + 1) q
    (show (ComplexShape.down ℕ).Rel (q + 1) q from rfl)) z)

/-- The first component of the differential of a cone. -/
theorem coneFst_d {q : ℕ} (z : (identityCone B).X (q + 1 + 1)) :
    coneFst B q (((identityCone B).d (q + 1 + 1) (q + 1)).hom z) =
      -(B.d (q + 1) q).hom (coneFst B (q + 1) z) :=
  (congr(ModuleCat.Hom.hom $(HomologicalComplex.homotopyCofiber.d_fstX (𝟙 B) (q + 2) (q + 1) q
    (show (ComplexShape.down ℕ).Rel (q + 2) (q + 1) from rfl)
    (show (ComplexShape.down ℕ).Rel (q + 1) q from rfl)) z)).trans (by simp [coneFst])

/-- The extension to the cone obeys the Leibniz rule. -/
theorem coneExtension_leibniz {p q n m : ℕ} (hn : p + q = n) (hm : m + 1 = n) (x : A.X p)
    (z : (identityCone B).X q) :
    (X.d n m).hom (coneExtensionPairing h hn x z) =
      (if hp : p - 1 + q = m then coneExtensionPairing h hp ((A.d p (p - 1)).hom x) z else 0) +
        (-1 : R) ^ p • (if hq : p + (q - 1) = m then
          coneExtensionPairing h hq x (((identityCone B).d q (q - 1)).hom z) else 0) := by
  subst hm
  rcases q with _ | q
  · simp only [coneExtensionPairing, coneFstPart, LinearMap.add_apply, LinearMap.compl₂_apply,
      add_zero]
    rw [pairing_leibniz g hn rfl, dif_neg (show ¬p + (0 - 1) = m by omega),
      dif_neg (show ¬p + (0 - 1) = m by omega)]
    rfl
  obtain rfl : m = p + q := by omega
  rw [dif_pos (show p + (q + 1 - 1) = p + q from rfl)]
  simp only [coneExtensionPairing, coneFstPart, LinearMap.add_apply, LinearMap.compl₂_apply,
    LinearMap.smul_apply, map_add, map_smul]
  rw [pairing_leibniz g hn rfl, dif_pos (show p + (q + 1 - 1) = p + q from rfl),
    d_homotopyPairing h (rfl : p + q = p + q)]
  rw [show coneSnd B (q + 1 - 1) (((identityCone B).d (q + 1) (q + 1 - 1)).hom z) = _ from
      coneSnd_d z, map_add]
  rcases p with _ | p <;> rcases q with _ | q
  · simp
    abel
  · simp [-HomologicalComplex.homotopyCofiber_d]
    erw [coneFst_d z, map_neg]
    module
  · simp [pow_succ, -HomologicalComplex.homotopyCofiber_d]
    module
  · have hsq : ((-1 : R) ^ p) * (-1 : R) ^ p = 1 := by
      rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
    simp [pow_succ, -HomologicalComplex.homotopyCofiber_d]
    erw [coneFst_d z, map_neg]
    simp [show p + (q + 1 + 1) = p + 1 + (q + 1) by omega,
      show p + (q + 1) = p + 1 + q by omega, smul_sub, smul_add, smul_smul, hsq]
    module

/-- The extension of a null homotopic map to the cone. -/
def coneExtension : A ⊗ identityCone B ⟶ X :=
  pairingHom (fun hn => coneExtensionPairing h hn) (coneExtension_leibniz h)

/-- The extension restricts to the map. -/
theorem whiskerLeft_inr_coneExtension :
    A ◁ HomologicalComplex.homotopyCofiber.inr (𝟙 B) ≫ coneExtension h = g := by
  refine pairing_ext fun {p q n} hn x y => ?_
  rw [pairing_whiskerLeft, coneExtension, pairing_pairingHom]
  show pairing g hn x (coneSnd B q ((HomologicalComplex.homotopyCofiber.inrX (𝟙 B) q).hom y)) +
    coneFstPart h hn x ((HomologicalComplex.homotopyCofiber.inrX (𝟙 B) q).hom y) = _
  rw [show coneSnd B q ((HomologicalComplex.homotopyCofiber.inrX (𝟙 B) q).hom y) = y from
    congr(ModuleCat.Hom.hom $(HomologicalComplex.homotopyCofiber.inrX_sndX (𝟙 B) q) y)]
  rcases q with _ | q
  · simp [coneFstPart]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨p + q, by omega⟩
  simp only [coneFstPart, LinearMap.smul_apply, LinearMap.compl₂_apply]
  rw [show coneFst B q ((HomologicalComplex.homotopyCofiber.inrX (𝟙 B) (q + 1)).hom y) = 0 from
    congr(ModuleCat.Hom.hom $(HomologicalComplex.homotopyCofiber.inrX_fstX (𝟙 B) (q + 1) q
      (show (ComplexShape.down ℕ).Rel (q + 1) q from rfl)) y)]
  simp

end Cone

variable {A : Mon (ChainComplex (ModuleCat.{u} R) ℕ)} {B : ChainComplex (ModuleCat.{u} R) ℕ}

/-- The free module on a complex. -/
def freeAction (A : Mon (ChainComplex (ModuleCat.{u} R) ℕ))
    (D : ChainComplex (ModuleCat.{u} R) ℕ) : A.X ⊗ (A.X ⊗ D) ⟶ A.X ⊗ D :=
  (α_ _ _ _).inv ≫ μ[A.X] ▷ D

/-- The action on the free module is associative. -/
theorem freeAction_assoc (D : ChainComplex (ModuleCat.{u} R) ℕ) :
    μ[A.X] ▷ (A.X ⊗ D) ≫ freeAction A D =
      (α_ _ _ _).hom ≫ A.X ◁ freeAction A D ≫ freeAction A D := by
  simp only [freeAction]
  rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight, MonObj.mul_assoc]
  monoidal

/-- The generator of the free module, acted on. -/
theorem whiskerLeft_unit_freeAction (D : ChainComplex (ModuleCat.{u} R) ℕ) :
    A.X ◁ ((λ_ D).inv ≫ η[A.X] ▷ D) ≫ freeAction A D = 𝟙 (A.X ⊗ D) := by
  simp only [freeAction, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight, MonObj.mul_one]
  monoidal

/-- A map homotopic to a strict action is the first operation of an A∞ module, and is associative
up to homotopy. -/
theorem exists_aInfinityModule_of_homotopy (act₀ e : A.X ⊗ B ⟶ B)
    (hact₀ : μ[A.X] ▷ B ≫ act₀ = (α_ _ _ _).hom ≫ A.X ◁ act₀ ≫ act₀)
    (h : Homotopy e act₀) :
    Nonempty (Homotopy (μ[A.X] ▷ B ≫ e) ((α_ _ _ _).hom ≫ A.X ◁ e ≫ e)) ∧
    ∃ m : AInfinityModule A B, ∀ (p q : ℕ) (a : A.X.X p) (b : B.X q),
      m.op 1 ![lof R ℕ (fun l => A.X.X l) p a] (lof R ℕ (fun l => B.X l) q b) =
        lof R ℕ (fun l => B.X l) (p + q)
          (e.f (p + q) ((HomologicalComplex.ιTensorObj A.X B p q (p + q) rfl).hom
            (a ⊗ₜ[R] b))) := by
  let D := identityCone B
  let W := A.X ⊗ D
  let M := B ⊞ W
  let act : A.X ⊗ M ⟶ M :=
    biprod.lift (A.X ◁ biprod.fst ≫ act₀) (A.X ◁ biprod.snd ≫ freeAction A D)
  have hact : μ[A.X] ▷ M ≫ act = (α_ _ _ _).hom ≫ A.X ◁ act ≫ act := by
    refine biprod.hom_ext _ _ ?_ ?_
    · simp only [act, Category.assoc, biprod.lift_fst]
      rw [← whisker_exchange_assoc, hact₀, ← MonoidalCategory.whiskerLeft_comp_assoc,
        biprod.lift_fst, MonoidalCategory.whiskerLeft_comp_assoc,
        associator_naturality_right_assoc]
    · simp only [act, Category.assoc, biprod.lift_snd]
      rw [← whisker_exchange_assoc, freeAction_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
        biprod.lift_snd, MonoidalCategory.whiskerLeft_comp_assoc,
        associator_naturality_right_assoc]
  let iW : B ⟶ W := HomologicalComplex.homotopyCofiber.inr (𝟙 B) ≫ (λ_ D).inv ≫ η[A.X] ▷ D
  let rW : W ⟶ B := coneExtension (Homotopy.equivSubZero h)
  let i : B ⟶ M := biprod.lift (𝟙 B) iW
  let r : M ⟶ B := biprod.desc (𝟙 B) rW
  have hW : Homotopy (𝟙 W) 0 := tensorConeContraction B A.X
  have h₁ : Homotopy (𝟙 M) (biprod.fst ≫ biprod.inl) :=
    (Homotopy.ofEq biprod.total.symm).trans (((Homotopy.refl _).add
      ((Homotopy.ofEq (by simp)).trans ((hW.compLeft biprod.snd).compRight biprod.inr))).trans
      (Homotopy.ofEq (by simp)))
  have hri : Homotopy (r ≫ i) (𝟙 M) :=
    (Homotopy.ofEq (show r ≫ i = 𝟙 M ≫ (r ≫ i) ≫ 𝟙 M by simp)).trans
      ((h₁.comp ((Homotopy.refl (r ≫ i)).comp h₁)).trans
        ((Homotopy.ofEq (by simp [r, i])).trans h₁.symm))
  have he : transferredAction act i r = e := by
    have hiW : A.X ◁ iW ≫ freeAction A D = A.X ◁ HomologicalComplex.homotopyCofiber.inr (𝟙 B) := by
      show A.X ◁ (_ ≫ _ ≫ _) ≫ _ = _
      rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, whiskerLeft_unit_freeAction]
      exact Category.comp_id _
    have hlift : A.X ◁ i ≫ act =
        biprod.lift act₀ (A.X ◁ HomologicalComplex.homotopyCofiber.inr (𝟙 B)) := by
      refine biprod.hom_ext _ _ ?_ ?_
      · simp only [act, i, Category.assoc, biprod.lift_fst]
        rw [← MonoidalCategory.whiskerLeft_comp_assoc, biprod.lift_fst,
          MonoidalCategory.whiskerLeft_id, Category.id_comp]
        exact (biprod.lift_fst _ _).symm
      · simp only [act, i, Category.assoc, biprod.lift_snd]
        rw [← MonoidalCategory.whiskerLeft_comp_assoc, biprod.lift_snd, hiW]
    rw [transferredAction, reassoc_of% hlift, biprod.lift_desc, Category.comp_id,
      whiskerLeft_inr_coneExtension]
    abel
  exact ⟨⟨he ▸ associatorHomotopy act hact hri⟩,
    he ▸ exists_aInfinityModule_of_retraction act hact hri⟩

end FieldTheoryResults.BlobAction

end
