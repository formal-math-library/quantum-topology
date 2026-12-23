/-
A braided category that is not symmetric, with symmetric and non-symmetric ways to map into it.
-/
import Canon.CategoryTheory.Monoidal.Fusion.SVec.Bundled

/-!
# The toric code times super vector spaces

The degrees are triples `(charge, flux, parity)` in `(ℤ/2)³`. A charge and a flux braid twice to
`-1`, two odd parities once to `-1`.  So the braided category `Flux` of graded matrices with these
signs is not symmetric, and exactly the pure parities are transparent.

## Main definitions

* `FluxSVec.Flux`: the braided category.
* `FluxSVec.fermion`: super vector spaces in `Flux`, as pure parities.
* `FluxSVec.charge`: representations of `ℤ/2` in `Flux`, as pure charges.
* `FluxSVec.parity`: representations of `ℤ/2` sent to pure parities; monoidal, not braided.

## Main statements

* `FluxSVec.mugerCenter_simpleObj_iff`: which simple objects of `Flux` are transparent.
* `FluxSVec.not_parity_braided`: `parity` admits no braided monoidal structure.
-/

noncomputable section

open CategoryTheory MonoidalCategory BraidedCategory PointedFusion
open scoped PointedFusion.HMat PointedFusion.GMat

namespace FluxSVec

/-- The degrees `(charge, flux, parity)`. -/
abbrev Deg : Type := ZMod 2 × ZMod 2 × ZMod 2

/-- A charge passing a flux, or one odd parity passing another, gives `-1`. -/
def sign : SignForm Deg where
  b p q := superSign.b p.1 q.2.1 * superSign.b p.2.2 q.2.2
  add_left x y z := by
    rw [Prod.fst_add, Prod.snd_add, Prod.snd_add, superSign.add_left, superSign.add_left,
      mul_mul_mul_comm]
  add_right x y z := by
    simp only [Prod.snd_add, Prod.fst_add]
    rw [superSign.add_right, superSign.add_right, mul_mul_mul_comm]
  sq x y := by rw [mul_mul_mul_comm, superSign.sq, superSign.sq, one_mul]
  two x := Prod.ext (superSign.two x.1) (Prod.ext (superSign.two x.2.1) (superSign.two x.2.2))

/-- The toric code times super vector spaces. -/
abbrev Flux : Type 1 := GMat sign

/-- The functor that relabels degrees along `φ`, with the same matrices. -/
def relabel (σ : SignForm (ZMod 2)) (φ : ZMod 2 →+ Deg) : GMat σ ⥤ Flux where
  obj X := ⟨X.X, fun a => φ (X.deg a)⟩
  map f := ⟨f.1, fun a b h => f.2 a b fun e => h (congrArg φ e)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- An identity matrix between objects that differ by equal degree functions. -/
def idMat {X : HMat} {d e : X.ι → Deg} (h : ∀ a, d a = e a) :
    (⟨X, d⟩ : Flux) ≅ ⟨X, e⟩ where
  hom := ⟨𝟙 X, fun a b hab => by
    rw [HMat.id_apply, if_neg]; rintro rfl; exact hab (h a)⟩
  inv := ⟨𝟙 X, fun a b hab => by
    rw [HMat.id_apply, if_neg]; rintro rfl; exact hab (h a).symm⟩
  hom_inv_id := Subtype.ext (Category.id_comp _)
  inv_hom_id := Subtype.ext (Category.id_comp _)

/-- The monoidal structure of `relabel σ φ`: identity matrices. -/
def relabelCore (σ : SignForm (ZMod 2)) (φ : ZMod 2 →+ Deg) : (relabel σ φ).CoreMonoidal where
  εIso := idMat fun _ => (map_zero φ).symm
  μIso X Y := idMat fun p => (map_add φ (X.deg p.1) (Y.deg p.2)).symm
  μIso_hom_natural_left _ _ := Subtype.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
  μIso_hom_natural_right _ _ := Subtype.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
  associativity _ _ _ := Subtype.ext (by
    show (𝟙 _ ▷ _) ≫ 𝟙 _ ≫ _ = _ ≫ (_ ◁ 𝟙 _) ≫ 𝟙 _
    erw [MonoidalCategory.id_whiskerRight, MonoidalCategory.whiskerLeft_id, Category.id_comp,
      Category.id_comp, Category.comp_id, Category.comp_id]
    rfl)
  left_unitality _ := Subtype.ext (by
    show _ = (𝟙 _ ▷ _) ≫ 𝟙 _ ≫ _
    erw [MonoidalCategory.id_whiskerRight, Category.id_comp, Category.id_comp]
    rfl)
  right_unitality _ := Subtype.ext (by
    show _ = (_ ◁ 𝟙 _) ≫ 𝟙 _ ≫ _
    erw [MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.id_comp]
    rfl)

/-- `relabel σ φ` is monoidal. -/
@[instance_reducible]
def relabelMonoidal (σ : SignForm (ZMod 2)) (φ : ZMod 2 →+ Deg) :
    (relabel σ φ).Monoidal :=
  (relabelCore σ φ).toMonoidal

/-- If `φ` respects the signs, then `relabel σ φ` is braided. -/
@[instance_reducible]
def relabelBraided (σ : SignForm (ZMod 2)) (φ : ZMod 2 →+ Deg)
    (h : ∀ x y, sign.b (φ x) (φ y) = σ.b x y) : (relabel σ φ).Braided :=
  { relabelMonoidal σ φ with
    braided := fun X Y => Subtype.ext ((Category.id_comp _).trans
      (Eq.trans (HMat.wperm_congr (fun _ => rfl)
        (fun p => (congrArg (fun n : ℤ => (n : ℂ)) (h (X.deg p.1) (Y.deg p.2))).symm))
        (Category.comp_id _).symm)) }

instance relabel_additive (σ : SignForm (ZMod 2)) (φ : ZMod 2 →+ Deg) :
    (relabel σ φ).Additive :=
  ⟨fun {_ _ _ _} => rfl⟩

instance relabel_linear (σ : SignForm (ZMod 2)) (φ : ZMod 2 →+ Deg) :
    (relabel σ φ).Linear ℂ :=
  ⟨fun _ _ => rfl⟩

/-- The pure parities. -/
def toParity : ZMod 2 →+ Deg where
  toFun a := (0, 0, a)
  map_zero' := rfl
  map_add' := by decide

/-- The pure charges. -/
def toCharge : ZMod 2 →+ Deg where
  toFun a := (a, 0, 0)
  map_zero' := rfl
  map_add' := by decide

/-- Super vector spaces as pure parities. -/
abbrev fermion : SVecFD ⥤ Flux := relabel superSign toParity

/-- Representations of `ℤ/2` as pure charges. -/
abbrev charge : RepZ2FD ⥤ Flux := relabel trivialSign toCharge

/-- Representations of `ℤ/2` as pure parities. -/
abbrev parity : RepZ2FD ⥤ Flux := relabel trivialSign toParity

/-- `fermion` is braided. -/
@[instance_reducible]
def fermionBraided : fermion.Braided := relabelBraided _ _ (by decide)

/-- `charge` is braided. -/
@[instance_reducible]
def chargeBraided : charge.Braided := relabelBraided _ _ (by decide)

/-- Representations of `ℤ/2` form a symmetric category. -/
@[instance_reducible]
def repZ2Symmetric : SymmetricCategory RepZ2FD where
  symmetry X Y := Subtype.ext (by
    rw [GMat.monodromy_val, GMat.id_val, HMat.id_eq_wperm]
    refine HMat.wperm_congr (fun _ => rfl) (fun p => ?_)
    have h : ∀ x y : ZMod 2, trivialSign.b x y * trivialSign.b y x = 1 := by decide
    simp only [GMat.bc]; exact_mod_cast h _ _)

/-- A pure parity is transparent in `Flux`. -/
theorem mugerCenter_fermion_obj (X : SVecFD) : mugerCenter Flux (fermion.obj X) := fun Y =>
  Subtype.ext (by
    rw [GMat.monodromy_val, GMat.id_val, HMat.id_eq_wperm]
    refine HMat.wperm_congr (fun _ => rfl) (fun p => ?_)
    have h : ∀ (a : ZMod 2) (y : Deg), sign.b (toParity a) y * sign.b y (toParity a) = 1 := by
      decide
    simp only [GMat.bc]; exact_mod_cast h _ _)

/-- The simple object of degree `g` is transparent exactly when it has no charge and no flux. -/
theorem mugerCenter_simpleObj_iff (g : Deg) :
    mugerCenter Flux (GMat.simpleObj sign g) ↔ g.1 = 0 ∧ g.2.1 = 0 := by
  have hd : ∀ g : Deg, (∀ y, sign.b g y * sign.b y g = 1) ↔ g.1 = 0 ∧ g.2.1 = 0 := by decide
  rw [← hd]
  constructor
  · intro h y
    have h' := congrFun (congrFun (congrArg Subtype.val (h (GMat.simpleObj sign y)))
      (PUnit.unit, PUnit.unit)) (PUnit.unit, PUnit.unit)
    rw [GMat.monodromy_val, GMat.id_val, HMat.id_apply] at h'
    simp only [HMat.wperm, id, if_true, GMat.bc] at h'
    exact_mod_cast h'
  · intro h Y
    refine Subtype.ext ?_
    rw [GMat.monodromy_val, GMat.id_val, HMat.id_eq_wperm]
    refine HMat.wperm_congr (fun _ => rfl) (fun p => ?_)
    simp only [GMat.bc]; exact_mod_cast h _

/-- The odd pure charge is not transparent. -/
theorem not_mugerCenter_charge_odd : ¬ mugerCenter Flux (charge.obj RepZ2FD.odd) := fun h => by
  have h' := (mugerCenter_simpleObj_iff (1, 0, 0)).1 h
  exact absurd h'.1 (by decide)

/-- The image of `charge` braids twice trivially with itself. -/
theorem charge_self_monodromy (X Y : RepZ2FD) :
    (β_ (charge.obj X) (charge.obj Y)).hom ≫ (β_ (charge.obj Y) (charge.obj X)).hom = 𝟙 _ :=
  Subtype.ext (by
    rw [GMat.monodromy_val, GMat.id_val, HMat.id_eq_wperm]
    refine HMat.wperm_congr (fun _ => rfl) (fun p => ?_)
    have h : ∀ a b : ZMod 2, sign.b (toCharge a) (toCharge b) *
        sign.b (toCharge b) (toCharge a) = 1 := by decide
    simp only [GMat.bc]; exact_mod_cast h _ _)

/-- A pure parity is transparent in `Flux`, also for the representations of `ℤ/2`. -/
theorem mugerCenter_parity_obj (X : RepZ2FD) : mugerCenter Flux (parity.obj X) := fun Y =>
  Subtype.ext (by
    rw [GMat.monodromy_val, GMat.id_val, HMat.id_eq_wperm]
    refine HMat.wperm_congr (fun _ => rfl) (fun p => ?_)
    have h : ∀ (a : ZMod 2) (y : Deg), sign.b (toParity a) y * sign.b y (toParity a) = 1 := by
      decide
    simp only [GMat.bc]; exact_mod_cast h _ _)

/-- `parity` admits no braided monoidal structure: the sign representation is a boson and the
pure odd parity is a fermion. -/
theorem not_parity_braided : IsEmpty parity.Braided := by
  refine ⟨fun T => ?_⟩
  let := T
  have h := Functor.map_braiding parity RepZ2FD.odd RepZ2FD.odd
  have hβ : (β_ (parity.obj RepZ2FD.odd) (parity.obj RepZ2FD.odd)).hom =
      -𝟙 (parity.obj RepZ2FD.odd ⊗ parity.obj RepZ2FD.odd) := by
    refine Subtype.ext ?_
    rw [GMat.braiding_hom_val, GMat.neg_val, GMat.id_val]
    refine HMat.hom_ext fun ⟨⟨⟩, ⟨⟩⟩ ⟨⟨⟩, ⟨⟩⟩ => ?_
    have hs : GMat.bc sign (toParity 1) (toParity 1) = -1 := by
      have h : sign.b (toParity 1) (toParity 1) = -1 := by decide
      simp only [GMat.bc, h]; norm_num
    change _ = -((𝟙 _ : (parity.obj RepZ2FD.odd ⊗ parity.obj RepZ2FD.odd).X ⟶ _) _ _)
    simp [HMat.wperm, HMat.id_apply]
    exact hs
  rw [RepZ2FD.braiding_odd, hβ, Preadditive.neg_comp, Category.id_comp, Preadditive.comp_neg,
    Functor.Monoidal.δ_μ, CategoryTheory.Functor.map_id] at h
  have h2 : (2 : ℂ) • 𝟙 (parity.obj (RepZ2FD.odd ⊗ RepZ2FD.odd)) = 0 := by
    rw [two_smul]; nth_rewrite 1 [h]; simp
  have h3 := congrFun (congrFun (congrArg Subtype.val ((smul_eq_zero.mp h2).resolve_left
    two_ne_zero)) (PUnit.unit, PUnit.unit)) (PUnit.unit, PUnit.unit)
  rw [GMat.id_val] at h3
  exact one_ne_zero ((if_pos rfl).symm.trans ((HMat.id_apply _ _ _).symm.trans h3))

end FluxSVec

end
