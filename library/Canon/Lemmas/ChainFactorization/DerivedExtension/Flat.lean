/-
Flatness of modules induced from the symmetries.
-/
import Canon.Lemmas.ChainFactorization.DerivedExtension.SymmetryGroupoid
import Canon.Lemmas.ChainFactorization.DerivedExtension.Preserves

/-!
# Modules induced from the symmetries are flat

In characteristic zero, when finitely many symmetries leave each object, averaging over them
makes the tensor product over `A` of a contravariant functor `P` with the module induced from
the symmetries a retract, natural in `P`, of the sum of the `P a ⊗ M a`.

* `symmInduced`: the module induced from the symmetries along the identity functor.
* `isFlat_symmInduced`: it is flat.
-/

universe u v v'

noncomputable section

namespace ChainFactorization.DerivedExtension

open CategoryTheory ChainDGCategory DGSymmetricMonoidalCategory GComplex
open scoped TensorProduct DirectSum Classical

/-- A retract of a quasi-isomorphism is a quasi-isomorphism. -/
theorem IsHomologyIso.of_retract {R : Type u} [CommRing R] {X Y : Type v} [AddCommGroup X]
    [Module R X] [AddCommGroup Y] [Module R Y] {X' Y' : Type v'} [AddCommGroup X'] [Module R X']
    [AddCommGroup Y'] [Module R Y'] {dX : X →ₗ[R] X} {dY : Y →ₗ[R] Y} {dX' : X' →ₗ[R] X'}
    {dY' : Y' →ₗ[R] Y'} {g : X →ₗ[R] Y} {g' : X' →ₗ[R] Y'} (hg : g ∘ₗ dX = dY ∘ₗ g)
    (i : X →ₗ[R] X') (r : X' →ₗ[R] X) (j : Y →ₗ[R] Y') (s : Y' →ₗ[R] Y)
    (hi : ∀ x, i (dX x) = dX' (i x)) (hr : ∀ x, r (dX' x) = dX (r x))
    (hj : ∀ y, j (dY y) = dY' (j y)) (hs : ∀ y, s (dY' y) = dY (s y))
    (hri : ∀ x, r (i x) = x) (hsj : ∀ y, s (j y) = y) (hji : ∀ x, g' (i x) = j (g x))
    (hsr : ∀ x, g (r x) = s (g' x)) (h : IsHomologyIso dX' dY' g') : IsHomologyIso dX dY g := by
  refine ⟨hg, fun x hx ⟨w, hw⟩ => ?_, fun z hz => ?_⟩
  · obtain ⟨a, ha⟩ := h.2.1 (i x) (by rw [← hi, hx, map_zero])
      ⟨j w, by rw [← hj, hw, hji]⟩
    exact ⟨r a, by rw [← hr, ha, hri]⟩
  · obtain ⟨a, ha, c, hc⟩ := h.2.2 (j z) (by rw [← hj, hz, map_zero])
    refine ⟨r a, by rw [← hr, ha, map_zero], s c, ?_⟩
    rw [← hs, hc, map_sub, hsj, hsr]

variable {R : Type u} [Field R] {A : Type u} [Category.{u} A] [Preadditive A] [Linear R A]
  [ChainDGCategory R A] [DGSymmetricMonoidalCategory R A]

/-- The module induced from the symmetries along the identity functor. -/
@[reducible]
def symmInduced (M : LeftModule.{u, u, u, u} R A) : LeftModule.{u, u, u, u} R A :=
  inducedModule (idSplitting R A) (symmetries R A) M

/-- The class of a pair in the module induced from the symmetries. -/
abbrev symmClass (M : LeftModule.{u, u, u, u} R A) (b a : A) :
    (a ⟶ b) →ₗ[R] M.obj a →ₗ[R] (symmInduced M).obj b :=
  inducedClass (DGSymmetricMonoidalFunctor.id R A) (symmetries R A) M b a

/-- Symmetries pass through classes. -/
theorem symmClass_rel {M : LeftModule.{u, u, u, u} R A} {b a a' : A} {φ : a ⟶ a'} (hφ : Symm φ)
    (g : a' ⟶ b) (y : M.obj a) : symmClass M b a (φ ≫ g) y = symmClass M b a' g (M.act φ y) :=
  inducedClass_rel (DGSymmetricMonoidalFunctor.id R A) M b
    (Submodule.subset_span (show φ ∈ (symmetries R A).gen a a' from hφ)) g y

/-- The map out of the induced module given by balanced maps. -/
def symmDesc {M : LeftModule.{u, u, u, u} R A} {b : A} {N : Type u} [AddCommGroup N] [Module R N]
    (F : ∀ a, (a ⟶ b) →ₗ[R] M.obj a →ₗ[R] N)
    (hF : ∀ {a a' : A} (φ : a ⟶ a'), Symm φ → ∀ g y, F a (φ ≫ g) y = F a' g (M.act φ y)) :
    (symmInduced M).obj b →ₗ[R] N :=
  inducedDesc (f := DGSymmetricMonoidalFunctor.id R A) (symmetries R A) M F fun φ h => hF φ h

theorem symmDesc_class {M : LeftModule.{u, u, u, u} R A} {b : A} {N : Type u} [AddCommGroup N]
    [Module R N] (F : ∀ a, (a ⟶ b) →ₗ[R] M.obj a →ₗ[R] N)
    (hF : ∀ {a a' : A} (φ : a ⟶ a'), Symm φ → ∀ g y, F a (φ ≫ g) y = F a' g (M.act φ y))
    {a : A} (g : a ⟶ b) (y : M.obj a) : symmDesc F hF (symmClass M b a g y) = F a g y :=
  inducedDesc_class (f := DGSymmetricMonoidalFunctor.id R A) (symmetries R A) M F
    (fun φ h => hF φ h) a g y

/-- The action on classes. -/
theorem symmInduced_act_class {M : LeftModule.{u, u, u, u} R A} {b b' a : A} (ψ : b ⟶ b')
    (g : a ⟶ b) (y : M.obj a) :
    (symmInduced M).act ψ (symmClass M b a g y) = symmClass M b' a (g ≫ ψ) y :=
  inducedAct_class (f := DGSymmetricMonoidalFunctor.id R A) (symmetries R A) M ψ a g y

/-- The differential on classes. -/
theorem symmInduced_d_class {M : LeftModule.{u, u, u, u} R A} {b a : A} {p : ℤ} {g : a ⟶ b}
    (hg : g ∈ homDeg a b p) (y : M.obj a) :
    (symmInduced M).d b (symmClass M b a g y) =
      symmClass M b a (ChainDGCategory.d a b g) y +
        koszul R p • symmClass M b a g (M.d a y) :=
  d_inducedClass (DGSymmetricMonoidalFunctor.id R A) (symmetries R A) M b hg y

/-- To prove a property of all elements, prove it for classes of homogeneous pairs. -/
theorem symmInduced_induction {M : LeftModule.{u, u, u, u} R A} {b : A}
    {P : (symmInduced M).obj b → Prop} (h₀ : P 0)
    (h : ∀ {a : A} {p q : ℤ} {g : a ⟶ b} {y : M.obj a},
      g ∈ homDeg a b p → y ∈ M.deg a q → P (symmClass M b a g y))
    (hadd : ∀ t t', P t → P t' → P (t + t')) (t : (symmInduced M).obj b) : P t :=
  inducedClass_induction (DGSymmetricMonoidalFunctor.id R A) (symmetries R A) M b (P := P) h₀
    (fun hg hy => h hg hy) hadd t

/-- The inverse symmetry. -/
def Symm.inv {a a' : A} {φ : a ⟶ a'} (h : Symm φ) : a' ⟶ a := h.exists_inv.choose

theorem Symm.symm {a a' : A} {φ : a ⟶ a'} (h : Symm φ) : Symm h.inv := h.exists_inv.choose_spec.1

@[simp]
theorem Symm.hom_inv {a a' : A} {φ : a ⟶ a'} (h : Symm φ) : φ ≫ h.inv = 𝟙 a :=
  h.exists_inv.choose_spec.2.1

@[simp]
theorem Symm.inv_hom {a a' : A} {φ : a ⟶ a'} (h : Symm φ) : h.inv ≫ φ = 𝟙 a' :=
  h.exists_inv.choose_spec.2.2

/-- The symmetries that leave an object. -/
abbrev SymmFrom (a : A) : Type u := Σ b : A, {φ : a ⟶ b // Symm φ}

/-- Composition with a symmetry. -/
def symmFromEquiv {a' a : A} {φ : a' ⟶ a} (h : Symm φ) : SymmFrom a ≃ SymmFrom a' where
  toFun s := ⟨s.1, φ ≫ s.2.1, h.comp s.2.2⟩
  invFun t := ⟨t.1, h.inv ≫ t.2.1, h.symm.comp t.2.2⟩
  left_inv s := Sigma.ext rfl (heq_of_eq (Subtype.ext (by simp [← Category.assoc])))
  right_inv t := Sigma.ext rfl (heq_of_eq (Subtype.ext (by simp [← Category.assoc])))

variable [HasFiniteSymm R A] (P : ContravariantFunctor.{u, u, u, u} R A)
  (M : LeftModule.{u, u, u, u} R A)

instance (a : A) : Fintype (SymmFrom a) :=
  have := HasFiniteSymm.finite (R := R) a
  Fintype.ofFinite _

/-- The elements of the sum of the `P a ⊗ M a`. -/
abbrev PairSum : Type u := ⨁ a : A, P.obj a ⊗[R] M.obj a

/-- Moving a pair along one symmetry. -/
def moved (a : A) (s : SymmFrom a) : P.obj a ⊗[R] M.obj a →ₗ[R] PairSum P M :=
  DirectSum.lof R A (fun c => P.obj c ⊗[R] M.obj c) s.1 ∘ₗ
    TensorProduct.map (P.act s.2.2.inv) (M.act s.2.1)

/-- The average of a pair over the symmetries. -/
def average (a : A) : P.obj a ⊗[R] M.obj a →ₗ[R] PairSum P M :=
  (Fintype.card (SymmFrom a) : R)⁻¹ • ∑ s : SymmFrom a, moved P M a s

/-- The average does not change along a symmetry. -/
theorem average_symm {a' a : A} {φ : a' ⟶ a} (h : Symm φ) (x : P.obj a) (y : M.obj a') :
    average P M a' (P.act φ x ⊗ₜ y) = average P M a (x ⊗ₜ M.act φ y) := by
  simp only [average, LinearMap.smul_apply, LinearMap.coe_sum, Finset.sum_apply]
  rw [Fintype.card_congr (symmFromEquiv h)]
  congr 1
  refine (Fintype.sum_equiv (symmFromEquiv h) _ _ fun s => ?_).symm
  have e : (h.comp s.2.2).inv ≫ φ = s.2.2.inv := by
    calc (h.comp s.2.2).inv ≫ φ
        = (h.comp s.2.2).inv ≫ φ ≫ (s.2.1 ≫ s.2.2.inv) := by simp
      _ = ((h.comp s.2.2).inv ≫ (φ ≫ s.2.1)) ≫ s.2.2.inv := by simp only [Category.assoc]
      _ = _ := by simp
  show moved P M a s (x ⊗ₜ M.act φ y) =
    DirectSum.lof R A (fun c => P.obj c ⊗[R] M.obj c) s.1
      (P.act (h.comp s.2.2).inv (P.act φ x) ⊗ₜ M.act (φ ≫ s.2.1) y)
  simp only [moved, LinearMap.comp_apply, TensorProduct.map_tmul]
  rw [← P.act_comp, e, ← M.act_comp]

/-- The pairing `(x, g, y) ↦` the average of `x g ⊗ y`. -/
def splitPair (b a : A) : (a ⟶ b) →ₗ[R] M.obj a →ₗ[R] P.obj b →ₗ[R] PairSum P M :=
  LinearMap.mk₂ R
    (fun g y => average P M a ∘ₗ (TensorProduct.mk R _ _).flip y ∘ₗ P.act g)
    (fun g g' y => LinearMap.ext fun x => by simp)
    (fun c g y => LinearMap.ext fun x => by simp)
    (fun g y y' => LinearMap.ext fun x => by simp)
    (fun c g y => LinearMap.ext fun x => by simp)

theorem splitPair_rel (b : A) {a a' : A} (φ : a ⟶ a') (hφ : Symm φ)
    (g : a' ⟶ b) (y : M.obj a) :
    splitPair P M b a (φ ≫ g) y = splitPair P M b a' g (M.act φ y) := by
  refine LinearMap.ext fun x => ?_
  simp only [splitPair, LinearMap.mk₂_apply, LinearMap.comp_apply, LinearMap.flip_apply,
    TensorProduct.mk_apply, P.act_comp]
  exact average_symm P M hφ _ _

/-- The splitting at one object, the class first. -/
def splitDesc (b : A) : (symmInduced M).obj b →ₗ[R] P.obj b →ₗ[R] PairSum P M :=
  symmDesc (N := P.obj b →ₗ[R] PairSum P M) (fun a => splitPair P M b a) fun φ hφ g y => splitPair_rel P M b φ hφ g y

theorem splitDesc_class {b a : A} (g : a ⟶ b) (y : M.obj a) :
    splitDesc P M b (symmClass M b a g y) = splitPair P M b a g y := by
  unfold splitDesc
  apply symmDesc_class (N := P.obj b →ₗ[R] PairSum P M)

/-- The splitting at one object. -/
def splitAt (b : A) : P.obj b →ₗ[R] (symmInduced M).obj b →ₗ[R] PairSum P M :=
  (splitDesc P M b).flip

theorem splitAt_class {b a : A} (x : P.obj b) (g : a ⟶ b) (y : M.obj a) :
    splitAt P M b x (symmClass M b a g y) = average P M a (P.act g x ⊗ₜ y) := by
  rw [splitAt, LinearMap.flip_apply, splitDesc_class, splitPair, LinearMap.mk₂_apply]
  rfl

theorem splitAt_act {a b : A} (φ : a ⟶ b) (x : P.obj b) (t : (symmInduced M).obj a) :
    splitAt P M a (P.act φ x) t = splitAt P M b x ((symmInduced M).act φ t) := by
  refine symmInduced_induction (b := a)
    (P := fun t => splitAt P M a (P.act φ x) t = splitAt P M b x ((symmInduced M).act φ t))
    (by simp) (fun {c p q g y} _ _ => ?_) (fun t t' h h' => by simp only [map_add, h, h']) t
  rw [symmInduced_act_class, splitAt_class, splitAt_class, P.act_comp]

/-- The section onto the sum. -/
def coendSection : coendModule P (symmInduced M) →ₗ[R] PairSum P M :=
  coendDesc (splitAt P M) fun φ x t => splitAt_act P M φ x t

theorem coendSection_class {b a : A} (x : P.obj b) (g : a ⟶ b) (y : M.obj a) :
    coendSection P M (coendClass P (symmInduced M) b x (symmClass M b a g y)) =
      average P M a (P.act g x ⊗ₜ y) := by
  rw [coendSection, coendDesc_coendClass, splitAt_class]

/-- The projection from the sum. -/
def coendProj : PairSum P M →ₗ[R] coendModule P (symmInduced M) :=
  DirectSum.toModule R A _ fun a =>
    TensorProduct.lift ((coendClass P (symmInduced M) a).compl₂ (symmClass M a a (𝟙 a)))

omit [HasFiniteSymm R A] in
theorem coendProj_lof {a : A} (x : P.obj a) (y : M.obj a) :
    coendProj P M (DirectSum.lof R A (fun c => P.obj c ⊗[R] M.obj c) a (x ⊗ₜ y)) =
      coendClass P (symmInduced M) a x (symmClass M a a (𝟙 a) y) := by
  simp [coendProj]

variable [CharZero R]

theorem coendProj_average {a : A} (x : P.obj a) (y : M.obj a) :
    coendProj P M (average P M a (x ⊗ₜ y)) =
      coendClass P (symmInduced M) a x (symmClass M a a (𝟙 a) y) := by
  have key : ∀ s : SymmFrom a, coendProj P M (moved P M a s (x ⊗ₜ y)) =
      coendClass P (symmInduced M) a x (symmClass M a a (𝟙 a) y) := fun s => by
    simp only [moved, LinearMap.comp_apply, TensorProduct.map_tmul, coendProj_lof,
      coendClass_act]
    rw [symmInduced_act_class, Category.id_comp, ← symmClass_rel s.2.2, Symm.hom_inv]
  have : Nonempty (SymmFrom a) := ⟨⟨a, 𝟙 a, .id a⟩⟩
  simp only [average, LinearMap.smul_apply, LinearMap.coe_sum, Finset.sum_apply, map_smul,
    map_sum, key, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul R, smul_smul]
  rw [inv_mul_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), one_smul]

/-- The projection is a retraction. -/
theorem coendProj_coendSection (z : coendModule P (symmInduced M)) :
    coendProj P M (coendSection P M z) = z := by
  refine LinearMap.congr_fun (coend_hom_ext (f := coendProj P M ∘ₗ coendSection P M)
    (g := LinearMap.id) fun b _ x _ t => ?_) z
  refine symmInduced_induction (b := b)
    (P := fun t => coendProj P M (coendSection P M (coendClass P (symmInduced M) b x t)) =
      coendClass P (symmInduced M) b x t) (by simp) (fun {a p q g y} _ _ => ?_)
    (fun t t' h h' => by simp only [map_add, h, h']) t
  rw [coendSection_class, coendProj_average, coendClass_act, symmInduced_act_class,
    Category.id_comp]

omit [HasFiniteSymm R A] [CharZero R] in
/-- The differential of the sum. -/
abbrev pairSumD : PairSum P M →ₗ[R] PairSum P M :=
  DirectSum.lmap fun a => TensorProduct.map (P.d a) LinearMap.id +
    TensorProduct.map (GComplex.ofFamily P.toComplexFamily a).sign (M.d a)

omit [HasFiniteSymm R A] [CharZero R] in
theorem pairSumD_lof {a : A} {p : ℤ} {x : P.obj a} (hx : x ∈ P.deg a p) (y : M.obj a) :
    pairSumD P M (DirectSum.lof R A (fun c => P.obj c ⊗[R] M.obj c) a (x ⊗ₜ y)) =
      DirectSum.lof R A (fun c => P.obj c ⊗[R] M.obj c) a (P.d a x ⊗ₜ y) +
        koszul R p • DirectSum.lof R A (fun c => P.obj c ⊗[R] M.obj c) a (x ⊗ₜ M.d a y) := by
  rw [pairSumD, DirectSum.lmap_lof, LinearMap.add_apply, TensorProduct.map_tmul,
    TensorProduct.map_tmul, sign_apply (GComplex.ofFamily P.toComplexFamily a) hx,
    ← TensorProduct.smul_tmul', LinearMap.id_apply, map_add, map_smul]

omit [CharZero R] in
theorem pairSumD_average {a : A} {p : ℤ} {x : P.obj a} (hx : x ∈ P.deg a p) (y : M.obj a) :
    pairSumD P M (average P M a (x ⊗ₜ y)) =
      average P M a (P.d a x ⊗ₜ y) + koszul R p • average P M a (x ⊗ₜ M.d a y) := by
  simp only [average, LinearMap.smul_apply, LinearMap.coe_sum, Finset.sum_apply, map_smul,
    map_sum, smul_comm (koszul R p), ← smul_add, Finset.smul_sum (r := koszul R p),
    ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  have hi := s.2.2.symm.closed
  have hx' : P.act s.2.2.inv x ∈ P.deg s.1 p := by simpa using P.act_mem hi.1 hx
  simp only [moved, LinearMap.comp_apply, TensorProduct.map_tmul]
  rw [pairSumD_lof P M hx', P.d_act _ hx, hi.2, map_zero, LinearMap.zero_apply, smul_zero,
    add_zero, M.d_act _ s.2.2.closed.1, s.2.2.closed.2, map_zero, LinearMap.zero_apply, zero_add,
    Int.negOnePow_zero, one_smul]

omit [CharZero R] in
theorem coendSection_coendD (z : coendModule P (symmInduced M)) :
    coendSection P M (coendD P (symmInduced M) z) = pairSumD P M (coendSection P M z) := by
  refine LinearMap.congr_fun (coend_hom_ext (f := coendSection P M ∘ₗ coendD P (symmInduced M))
    (g := pairSumD P M ∘ₗ coendSection P M) fun b r x hx t => ?_) z
  refine symmInduced_induction (b := b)
    (P := fun t => coendSection P M (coendD P (symmInduced M) (coendClass P _ b x t)) =
      pairSumD P M (coendSection P M (coendClass P _ b x t))) (by simp)
    (fun {a p q g y} hg _ => ?_) (fun t t' h h' => by simp only [map_add, h, h']) t
  rw [coendD_coendClass P (symmInduced M) hx]
  rw [symmInduced_d_class hg, negOnePow_smul (R := R)]
  simp only [map_add, map_smul, coendSection_class]
  rw [pairSumD_average P M (P.act_mem hg hx), P.d_act _ hx, negOnePow_smul (R := R),
    TensorProduct.add_tmul, ← TensorProduct.smul_tmul', map_add, map_smul, smul_add, smul_smul,
    ← koszul_add, add_comm p r]
  abel

omit [CharZero R] [HasFiniteSymm R A] in
theorem coendProj_pairSumD (z : PairSum P M) :
    coendProj P M (pairSumD P M z) = coendD P (symmInduced M) (coendProj P M z) := by
  refine LinearMap.congr_fun (DirectSum.linearMap_ext _ fun a => TensorProduct.ext' fun x y => ?_ :
    coendProj P M ∘ₗ pairSumD P M = coendD P (symmInduced M) ∘ₗ coendProj P M) z
  refine (GComplex.ofFamily P.toComplexFamily a).induction (P := fun x =>
    (coendProj P M ∘ₗ pairSumD P M) (DirectSum.lof R A _ a (x ⊗ₜ y)) =
      (coendD P (symmInduced M) ∘ₗ coendProj P M) (DirectSum.lof R A _ a (x ⊗ₜ y))) (by simp)
    (fun {p x} hx => ?_)
    (fun x x' h h' => by simp only [TensorProduct.add_tmul, map_add, h, h']) x
  simp only [LinearMap.comp_apply]
  rw [pairSumD_lof P M hx, map_add, map_smul, coendProj_lof, coendProj_lof, coendProj_lof,
    coendD_coendClass P (symmInduced M) hx, negOnePow_smul (R := R)]
  exact congrArg (fun t => _ + koszul R p • coendClass P (symmInduced M) a x t)
    (d_inducedUnit (f := DGSymmetricMonoidalFunctor.id R A) (symmetries R A) M y)

variable {M} in
/-- **The module induced from the symmetries is flat.** -/
theorem isFlat_symmInduced : IsFlat (symmInduced M) := by
  intro P Q g hg
  let G : PairSum P M →ₗ[R] PairSum Q M :=
    DirectSum.lmap fun a => TensorProduct.map (g.app a) LinearMap.id
  have hG : IsHomologyIso (pairSumD P M) (pairSumD Q M) G :=
    isHomologyIso_lmap fun a => (hg a).tensorMap_id (LinearMap.ext P.d_d) (LinearMap.ext Q.d_d)
      (LinearMap.ext M.d_d)
      (LinearMap.ext fun x => add_eq_zero_iff_eq_neg.2
        ((GComplex.ofFamily P.toComplexFamily a).d_sign x))
      (LinearMap.ext fun x => add_eq_zero_iff_eq_neg.2
        ((GComplex.ofFamily Q.toComplexFamily a).d_sign x))
      (LinearMap.ext fun x => by
        refine (GComplex.ofFamily P.toComplexFamily a).induction
          (P := fun x => g.app a ((GComplex.ofFamily P.toComplexFamily a).sign x) =
            (GComplex.ofFamily Q.toComplexFamily a).sign (g.app a x)) (by simp)
          (fun {p x} hx => ?_) (fun x x' h h' => by simp only [map_add, h, h']) x
        rw [sign_apply _ hx, sign_apply _ (g.app_mem hx), map_smul])
  refine IsHomologyIso.of_retract (LinearMap.ext fun z => (coendD_coendMap g z).symm)
    (coendSection P M) (coendProj P M) (coendSection Q M) (coendProj Q M)
    (coendSection_coendD P M) (coendProj_pairSumD P M) (coendSection_coendD Q M)
    (coendProj_pairSumD Q M) (coendProj_coendSection P M) (coendProj_coendSection Q M)
    (fun z => ?_) (fun z => ?_) hG
  · refine LinearMap.congr_fun (coend_hom_ext (f := G ∘ₗ coendSection P M)
      (g := coendSection Q M ∘ₗ coendMap (symmInduced M) g) fun b _ x _ t => ?_) z
    refine symmInduced_induction (b := b)
      (P := fun t => G (coendSection P M (coendClass P _ b x t)) =
        coendSection Q M (coendMap (symmInduced M) g (coendClass P _ b x t))) (by simp)
      (fun {a p q h y} _ _ => ?_) (fun t t' h h' => by simp only [map_add, h, h']) t
    rw [coendMap_coendClass, coendSection_class, coendSection_class]
    simp [G, average, moved, g.app_act]
  · refine LinearMap.congr_fun (DirectSum.linearMap_ext _ fun a =>
      TensorProduct.ext' fun x y => ?_ :
      coendMap (symmInduced M) g ∘ₗ coendProj P M = coendProj Q M ∘ₗ G) z
    simp [G, coendProj_lof]

end ChainFactorization.DerivedExtension
