/-
Consequences of the laws of the coordinates of a braided fusion category.
-/
import Canon.FusionTheory.Coordinates
import Canon.Lemmas.CategoryTheory.ExactPairingBiproduct
import Canon.Lemmas.FusionTheory.Pointed

/-!
# Consequences of the laws of coordinates

A braided category with coordinates is rigid, its twist is determined by the braided fusion theory,
and the double braiding is the quotient of the spins of the total charge and of the two factors.
That the objects of two labels are not isomorphic follows from the bases.  The semion theory and the
theory of the group of order two without associator are not coordinates of one category.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace FusionTheory

universe u v w

variable {M : Type w} [Fintype M] [DecidableEq M] {T : FusionTheory M} {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear ℂ C] [MonoidalCategory C] [BraidedCategory C] {B : T.Braiding}
  {θ θ' : 𝟭 C ≅ 𝟭 C} {S : M → C}

/-- A braided category with coordinates is rigid. -/
theorem Braiding.IsCoordinatesOf.nonempty_rigidCategory (h : B.IsCoordinatesOf θ S) :
    Nonempty (RigidCategory C) := by
  obtain ⟨⟨_, _⟩, _, hs, -, -, -, hall, -, hd, -⟩ := h
  have hR (a : M) : Nonempty (HasRightDual (S a)) := (hd a).map fun P =>
    { rightDual := S (T.dual a), exact := P }
  refine nonempty_rigidCategory_of_decomposition S hR (fun a => ?_) fun Y => ?_
  · obtain ⟨_⟩ := hR a
    exact ⟨BraidedCategory.hasLeftDualOfHasRightDual⟩
  · obtain ⟨n, W, b, hW, ⟨hb⟩, ⟨e⟩⟩ := hs.isSemisimpleObject Y
    choose l f using fun i => hall (W i) (hW i)
    refine ⟨n, l, fun i => (f i).some.inv ≫ b.ι i ≫ e.inv, fun i => e.hom ≫ b.π i ≫ (f i).some.hom,
      fun i => by simp, fun i j hij => by simp [bicone_ι_π_ne_assoc b hij], ?_⟩
    have h1 := IsBilimit.total hb
    calc _ = e.hom ≫ (∑ i, b.π i ≫ b.ι i) ≫ e.inv := by
          simp [Preadditive.sum_comp, Preadditive.comp_sum]
      _ = 𝟙 Y := by rw [h1]; simp

/-- A braided fusion theory gives the coordinates for one twist only. -/
theorem Braiding.IsCoordinatesOf.twist_unique (h : B.IsCoordinatesOf θ S)
    (h' : B.IsCoordinatesOf θ' S) : θ = θ' := by
  obtain ⟨-, -, hs, -, -, -, hall, -, -, ht, -⟩ := h
  obtain ⟨-, -, -, -, -, -, -, -, -, ht', -⟩ := h'
  have h1 (W : C) (hW : Simple W) : θ.hom.app W = θ'.hom.app W := by
    obtain ⟨a, ⟨f⟩⟩ := hall W hW
    have h2 : θ.hom.app W ≫ f.hom = θ'.hom.app W ≫ f.hom :=
      (θ.hom.naturality f.hom).symm.trans
        ((congrArg (f.hom ≫ ·) ((ht a).trans (ht' a).symm)).trans (θ'.hom.naturality f.hom))
    exact (cancel_mono f.hom).1 h2
  ext Y
  obtain ⟨n, W, b, hW, ⟨hb⟩, ⟨e⟩⟩ := hs.isSemisimpleObject Y
  have h2 (i : Fin n) : (b.ι i ≫ e.inv) ≫ θ.hom.app Y = (b.ι i ≫ e.inv) ≫ θ'.hom.app Y :=
    (θ.hom.naturality (b.ι i ≫ e.inv)).trans
      ((congrArg (· ≫ b.ι i ≫ e.inv) (h1 (W i) (hW i))).trans
        (θ'.hom.naturality (b.ι i ≫ e.inv)).symm)
  have h3 : ∑ i, (e.hom ≫ b.π i) ≫ b.ι i ≫ e.inv = 𝟙 Y := by
    have h4 := congrArg (fun g => e.hom ≫ g ≫ e.inv) (IsBilimit.total hb)
    simpa [Preadditive.sum_comp, Preadditive.comp_sum] using h4
  calc θ.hom.app Y = (∑ i, (e.hom ≫ b.π i) ≫ b.ι i ≫ e.inv) ≫ θ.hom.app Y := by
        rw [h3]; exact (Category.id_comp _).symm
    _ = (∑ i, (e.hom ≫ b.π i) ≫ b.ι i ≫ e.inv) ≫ θ'.hom.app Y := by
        rw [Preadditive.sum_comp, Preadditive.sum_comp]
        exact Finset.sum_congr rfl fun i _ => (Category.assoc _ _ _).trans
          ((congrArg ((e.hom ≫ b.π i) ≫ ·) (h2 i)).trans (Category.assoc _ _ _).symm)
    _ = θ'.hom.app Y := by rw [h3]; exact Category.id_comp _

/-- The double braiding on the morphisms from `S c` to `S a ⊗ S b` is the spin of `c` divided by
the spins of `a` and `b`. -/
theorem Braiding.IsCoordinatesOf.smul_comp_braiding (h : B.IsCoordinatesOf θ S) {a b c : M}
    (f : S c ⟶ S a ⊗ S b) :
    (T.topologicalSpin B a * T.topologicalSpin B b) •
      (f ≫ (β_ (S a) (S b)).hom ≫ (β_ (S b) (S a)).hom) = T.topologicalSpin B c • f := by
  obtain ⟨⟨_, _⟩, -, -, hθ, -, -, -, -, -, ht, -⟩ := h
  have h1 : f ≫ θ.hom.app (S a ⊗ S b) = θ.hom.app (S c) ≫ f := θ.hom.naturality f
  have h2 : (θ.hom.app (S a) ⊗ₘ θ.hom.app (S b) : S a ⊗ S b ⟶ S a ⊗ S b) =
      (T.topologicalSpin B a * T.topologicalSpin B b) • 𝟙 (S a ⊗ S b) := by
    refine (congrArg₂ (fun x y => (x ⊗ₘ y : S a ⊗ S b ⟶ S a ⊗ S b)) (ht a) (ht b)).trans ?_
    simp [tensorHom_def, smul_smul, mul_comm]
  rw [hθ, h2, ht c] at h1
  simpa using h1

omit [BraidedCategory C] in
/-- The bases of the coordinates separate the labels: when the morphisms `S c ⟶ S a ⊗ S b` have
bases indexed by the splittings, the objects of two labels are not isomorphic. -/
theorem eq_of_iso_of_basis (hS : ∀ a, Simple (S a)) [MonoidalPreadditive C] [MonoidalLinear ℂ C]
    (u : S T.one ≅ 𝟙_ C) (e : ∀ a b c, Module.Basis (T.V a b c) ℂ (S c ⟶ S a ⊗ S b)) {a b : M}
    (f : S a ≅ S b) : a = b := by
  have := hS a
  by_contra hab
  have : IsEmpty (T.V T.one a b) := ⟨fun x => hab (T.vacuum_left a b x)⟩
  have h1 : Subsingleton (S b ⟶ S T.one ⊗ S a) := (e T.one a b).repr.toEquiv.subsingleton
  have h2 : f.inv ≫ (λ_ (S a)).inv ≫ u.inv ▷ S a = 0 := Subsingleton.elim _ _
  have h3 : 𝟙 (S a) = 0 := by
    have h4 := congrArg (fun g => f.hom ≫ g ≫ u.hom ▷ S a ≫ (λ_ (S a)).hom) h2
    simpa [← comp_whiskerRight_assoc] using h4
  exact id_nonzero (S a) h3

omit [BraidedCategory C] in
/-- The associator of a splitting of an object isomorphic to the unit, written with the unit. -/
theorem unitor_comp_associator_eq_smul {A I : C} (u : I ≅ 𝟙_ C)
    {r : A ⟶ I ⊗ A} {l : A ⟶ A ⊗ I} {c : I ⟶ A ⊗ A} {z : ℂ} (hl : l ≫ A ◁ u.hom ≫ (ρ_ A).hom = 𝟙 A)
    (hr : r ≫ u.hom ▷ A ≫ (λ_ A).hom = 𝟙 A)
    (h : r ≫ c ▷ A ≫ (α_ A A A).hom = z • (l ≫ A ◁ c)) :
    (λ_ A).inv ≫ (u.inv ≫ c) ▷ A ≫ (α_ A A A).hom = z • ((ρ_ A).inv ≫ A ◁ (u.inv ≫ c)) := by
  have h1 : r = (λ_ A).inv ≫ u.inv ▷ A := by
    rw [← cancel_mono (u.hom ▷ A ≫ (λ_ A).hom), hr]
    simp [← comp_whiskerRight_assoc]
  have h2 : l = (ρ_ A).inv ≫ A ◁ u.inv := by
    rw [← cancel_mono (A ◁ u.hom ≫ (ρ_ A).hom), hl]
    simp [← MonoidalCategory.whiskerLeft_comp_assoc]
  subst h1 h2
  simpa using h

omit [MonoidalCategory C] [BraidedCategory C] in
/-- A basis with one element spans the morphisms out of an isomorphic object. -/
theorem exists_eq_smul_inv_comp {ι : Type*} [Subsingleton ι] {I J X : C} (u : I ≅ J)
    (b : Module.Basis ι ℂ (I ⟶ X)) (i : ι) (f : J ⟶ X) : ∃ w : ℂ, f = w • (u.inv ≫ b i) := by
  have := Fintype.ofSubsingleton i
  refine ⟨b.repr (u.hom ≫ f) i, ?_⟩
  have h := b.sum_repr (u.hom ≫ f)
  rw [Fintype.sum_subsingleton _ i] at h
  rw [← Linear.comp_smul, h, Iso.inv_hom_id_assoc]

omit [BraidedCategory C] in
/-- Let `A` be its own dual, with a line of morphisms from the unit to `A ⊗ A`.  The scalar by which
the associator moves such a morphism from the left to the right of `A` is unique. -/
theorem associator_scalar_unique [MonoidalPreadditive C] [MonoidalLinear ℂ C] {A : C}
    (hA : 𝟙 A ≠ 0) [ExactPairing A A] {c c' : 𝟙_ C ⟶ A ⊗ A} (hc : c ≠ 0)
    (hspan : ∀ f : 𝟙_ C ⟶ A ⊗ A, ∃ w : ℂ, f = w • c') {z z' : ℂ}
    (h : (λ_ A).inv ≫ c ▷ A ≫ (α_ A A A).hom = z • ((ρ_ A).inv ≫ A ◁ c))
    (h' : (λ_ A).inv ≫ c' ▷ A ≫ (α_ A A A).hom = z' • ((ρ_ A).inv ≫ A ◁ c')) : z = z' := by
  obtain ⟨w, rfl⟩ := hspan c
  obtain ⟨w', hw'⟩ := hspan (η_ A A)
  have hw : w ≠ 0 := fun hw => hc (by rw [hw, zero_smul])
  have h0 : (ρ_ A).inv ≫ A ◁ c' ≠ 0 := fun h0 => hA (by
    have h1 := ExactPairing.coevaluation_evaluation A A
    rw [hw', MonoidalLinear.whiskerLeft_smul] at h1
    have h2 : A ◁ c' = 0 := by simpa using congrArg ((ρ_ A).hom ≫ ·) h0
    have h3 : (ρ_ A).hom ≫ (λ_ A).inv = 0 := by simpa [h2] using h1.symm
    simpa using congrArg (fun g => (ρ_ A).inv ≫ g ≫ (λ_ A).hom) h3)
  have h1 : (w * z') • ((ρ_ A).inv ≫ A ◁ c') = (w * z) • ((ρ_ A).inv ≫ A ◁ c') := by
    simp only [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp,
      Linear.comp_smul, h', smul_smul] at h
    rw [h, mul_comm]
  exact (mul_left_cancel₀ hw (smul_left_injective ℂ h0 h1)).symm

/-- No braided category has, for the same objects, the coordinates of the semion theory and those of
the theory of the group of order two without associator. -/
theorem not_isCoordinatesOf_pointed_and_semion {S : ℤˣ → C} {B : (pointed ℤˣ).Braiding}
    {B' : semion.Braiding} : ¬ (B.IsCoordinatesOf θ S ∧ B'.IsCoordinatesOf θ' S) := by
  rintro ⟨⟨⟨_, _⟩, -, -, -, hS, -, -, -, hd, -, u, e, hl, hr, hF, -⟩,
    ⟨-, -, -, -, -, -, -, -, -, -, u', e', hl', hr', hF', -⟩⟩
  have := hS (-1)
  obtain ⟨d⟩ := hd (-1)
  let A : C := S (-1)
  have hx : (-1 : ℤˣ) * -1 = 1 := by decide
  have hy : (1 : ℤˣ) * -1 = -1 := by decide
  have hy' : (-1 : ℤˣ) * 1 = -1 := by decide
  have h1 : e 1 (-1) (-1) ⟨hy⟩ ≫ e (-1) (-1) 1 ⟨hx⟩ ▷ A ≫ (α_ A A A).hom =
      (1 : ℂ) • (e (-1) 1 (-1) ⟨hy'⟩ ≫ A ◁ e (-1) (-1) 1 ⟨hx⟩) := by
    refine (hF (-1) (-1) (-1) (-1) ⟨1, ⟨hx⟩, ⟨hy⟩⟩).trans ?_
    refine Fintype.sum_eq_single
      (⟨1, ⟨hy'⟩, ⟨hx⟩⟩ : Σ q, (pointed ℤˣ).V (-1) q (-1) × (pointed ℤˣ).V (-1) (-1) q) ?_
    rintro ⟨q, ⟨i⟩, ⟨j⟩⟩ hq
    obtain rfl : 1 = q := hx.symm.trans j
    exact absurd rfl hq
  have h2 : e' 1 (-1) (-1) ⟨hy⟩ ≫ e' (-1) (-1) 1 ⟨hx⟩ ▷ A ≫ (α_ A A A).hom =
      (-1 : ℂ) • (e' (-1) 1 (-1) ⟨hy'⟩ ≫ A ◁ e' (-1) (-1) 1 ⟨hx⟩) := by
    refine (hF' (-1) (-1) (-1) (-1) ⟨1, ⟨hx⟩, ⟨hy⟩⟩).trans ?_
    refine (Fintype.sum_eq_single
      (⟨1, ⟨hy'⟩, ⟨hx⟩⟩ : Σ q, semion.V (-1) q (-1) × semion.V (-1) (-1) q) ?_).trans ?_
    · rintro ⟨q, ⟨i⟩, ⟨j⟩⟩ hq
      obtain rfl : 1 = q := hx.symm.trans j
      exact absurd rfl hq
    · refine congrArg (· • _) ?_
      change semionCocycle (-1) (-1) (-1) = -1
      simp [semionCocycle]
  replace h1 := unitor_comp_associator_eq_smul u (hl (-1)) (hr (-1)) h1
  replace h2 := unitor_comp_associator_eq_smul u' (hl' (-1)) (hr' (-1)) h2
  have hA : ExactPairing (S (-1)) (S (-1)) := d
  have hV : Subsingleton (semion.V (-1) (-1) 1) :=
    inferInstanceAs (Subsingleton (PLift ((-1 : ℤˣ) * -1 = 1)))
  refine absurd (associator_scalar_unique (id_nonzero _) (fun h => ?_)
    (exists_eq_smul_inv_comp u' (e' (-1) (-1) 1) ⟨hx⟩) h1 h2) (by norm_num)
  exact (e (-1) (-1) 1).ne_zero ⟨hx⟩ ((Iso.inv_comp_eq u).1 h |>.trans Limits.comp_zero)

end FusionTheory
