import Canon.LanglandsStatement.SquareRootGerbe
import Canon.LanglandsStatement.StackLine.Sanity
import Canon.LanglandsStatement.StackLine.Tensor.Sanity
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Tests of the gerbe of square roots

The automorphisms of a root over a point are the scalars of square one, and roots exist locally.
Sections of the gerbe of a line are square roots of the line: over the classifying prestack of units
the gerbe of the line of weight `n` has a section exactly when `n` is even.
-/

noncomputable section

namespace LanglandsStatement.SquareRootGerbeSanity

universe u

open CategoryTheory TensorProduct DerivedGeometry SatakeTheory

variable {k : Type u} [CommRing k] {X : ClassicalPrestack k}

/-- The trivial line has the trivial square root at every point. -/
theorem exists_trivial_root (a : X.obj) :
    ∃ P : (squareRootGerbe (StackLine.trivial X)).obj,
      (squareRootGerbeProj (StackLine.trivial X)).obj P = a ∧
        Nonempty (P.root ≃+ X.p.obj a) :=
  ⟨⟨a, ModuleCat.of _ (X.p.obj a), inferInstanceAs (Module.Invertible _ (X.p.obj a)),
    LinearMap.mul _ _, fun y => ⟨(1 : X.p.obj a) ⊗ₜ y, one_mul (M := X.p.obj a) y⟩⟩, rfl, ⟨AddEquiv.refl _⟩⟩

/-- The square of a root is the line: its pairing identifies them. -/
theorem square_bijective (L : StackLine X) (P : (squareRootGerbe L).obj) :
    Function.Bijective (TensorProduct.lift P.square) :=
  have : Module.Invertible (X.p.obj P.point) P.root := P.invertible
  Module.Invertible.bijective_of_surjective P.square_surjective

/-- `-1` fixes the point, negates the root, and is an involution. -/
theorem gerbeNeg_app (L : StackLine X) (P : (squareRootGerbe L).obj) (x : P.root) :
    ((gerbeNeg L).hom.app P).point = 𝟙 P.point ∧ ((gerbeNeg L).hom.app P).root x = -x ∧
      ((gerbeNeg L).inv.app P).root x = -x :=
  ⟨rfl, rfl, rfl⟩

/-- `-1` is not the identity where `2` is invertible and the algebra is not zero. -/
theorem gerbeNeg_ne_id (L : StackLine X) (P : (squareRootGerbe L).obj)
    (h2 : IsUnit (2 : X.p.obj P.point)) [Nontrivial P.root] :
    (gerbeNeg L).hom.app P ≠ 𝟙 P := by
  intro h
  obtain ⟨x, hx⟩ := exists_ne (0 : P.root)
  have h' : -x = x := congrArg (fun f : P ⟶ P => f.root x) h
  refine hx (h2.smul_eq_zero.1 ?_)
  rw [two_smul]
  nth_rewrite 1 [← h']
  simp

/-- The automorphisms over the identity of a trivialised root are the square roots of one. -/
theorem aut_sq_eq_one (P : (squareRootGerbe (StackLine.trivial X)).obj)
    (f : P ⟶ P) (hf : f.point = 𝟙 P.point) (e : P.root)
    (he : P.square e e = (1 : X.p.obj P.point)) :
    P.square (f.root e) (f.root e) = (1 : X.p.obj P.point) := by
  have h := f.map_square e e
  rw [hf, (StackLine.trivial X).map_id] at h
  exact h.symm.trans he

/-- A morphism of roots spans, so the roots pull back to roots. -/
theorem hom_root_span (L : StackLine X) {P Q : (squareRootGerbe L).obj} (f : P ⟶ Q) :
    Submodule.span (X.p.obj Q.point) (Set.range f.root) = ⊤ :=
  f.span_range_root

/-- In a root of the trivial line the square of a generator is a unit. -/
theorem square_generator_isUnit (P : (squareRootGerbe (StackLine.trivial X)).obj) (e : P.root)
    (he : Submodule.span (X.p.obj P.point) {e} = ⊤) :
    IsUnit (show X.p.obj P.point from P.square e e) := by
  obtain ⟨t, ht⟩ := P.square_surjective (1 : X.p.obj P.point)
  have hmem : ∀ t, ∃ c : X.p.obj P.point,
      TensorProduct.lift P.square t = c • P.square e e := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => exact ⟨0, (map_zero _).trans (zero_smul _ _).symm⟩
    | tmul x y =>
      obtain ⟨p, rfl⟩ := Submodule.mem_span_singleton.1 (he ▸ Submodule.mem_top : x ∈ _)
      obtain ⟨q, rfl⟩ := Submodule.mem_span_singleton.1 (he ▸ Submodule.mem_top : y ∈ _)
      exact ⟨q * p, by simp [mul_smul]⟩
    | add u v hu hv =>
      obtain ⟨c, hc⟩ := hu
      obtain ⟨d, hd⟩ := hv
      exact ⟨c + d, by rw [map_add, hc, hd, add_smul]⟩
  obtain ⟨c, hc⟩ := hmem t
  exact IsUnit.of_mul_eq_one c ((mul_comm _ _).trans (hc.symm.trans ht))

/-- The automorphisms of a trivialised root over the identity multiply it by the scalars of
square one. -/
theorem exists_aut_iff (P : (squareRootGerbe (StackLine.trivial X)).obj) (e : P.root)
    (he : Submodule.span (X.p.obj P.point) {e} = ⊤) (hee : P.square e e = (1 : X.p.obj P.point))
    (r : X.p.obj P.point) :
    (∃ f : P ⟶ P, f.point = 𝟙 P.point ∧ f.root e = r • e) ↔ r * r = 1 := by
  constructor
  · rintro ⟨f, hf, hfe⟩
    have h := aut_sq_eq_one P f hf e hee
    rw [hfe] at h
    simp only [map_smul, LinearMap.smul_apply, hee] at h
    rw [← h]
    exact congrArg (r * ·) (mul_one r).symm
  · intro hr
    refine ⟨{ point := 𝟙 _
              root := DistribSMul.toAddMonoidHom P.root r
              root_smul := fun s x => by simp [smul_comm r s]
              span_range_root := top_unique (he ▸ Submodule.span_le.2 (by
                intro z hz
                rw [Set.mem_singleton_iff.1 hz]
                exact Submodule.subset_span ⟨r • e, by simp [smul_smul, hr]⟩))
              map_square := fun x y => by
                simp [StackLine.map_id, smul_smul, hr] }, rfl, rfl⟩

section Sections

variable {L : StackLine X} (s : X.toBasedCategory ⥤ᵇ (squareRootGerbe L).toBasedCategory)
  (hs : s.toFunctor ⋙ (squareRootGerbeProj L).toFunctor = 𝟭 X.obj)

/-- The root chosen by a section of the gerbe at a point. -/
abbrev rootAt (a : X.obj) : SquareRootPoint L := s.obj a

include hs in
/-- A section chooses a root over the point itself. -/
theorem rootAt_point (a : X.obj) : (rootAt s a).point = a :=
  Functor.congr_obj hs a

/-- The line at the point of the chosen root, carried to the point. -/
def carryAt (a : X.obj) : L.module (rootAt s a).point →ₗ[X.p.obj (rootAt s a).point]
    transportModule (congrArg X.p.obj (rootAt_point s hs a)) (L.module a) where
  toFun := L.map (eqToHom (rootAt_point s hs a))
  map_add' := map_add _
  map_smul' r x := (L.map_smul _ r x).trans (congrArg
    (fun c : X.p.obj a => c • L.map (eqToHom (rootAt_point s hs a)) x)
    (DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom (eqToHom_map X.p _)) r))

/-- The pairing of the chosen roots, read at the point. -/
def pairingAt (a : X.obj) :
    ((StackLineTensorSanity.rootLine L).pullback s).module a →ₗ[X.p.obj a]
      ((StackLineTensorSanity.rootLine L).pullback s).module a →ₗ[X.p.obj a] L.module a :=
  transportPairing (congrArg X.p.obj (rootAt_point s hs a)).symm
    ((rootAt s a).square.compr₂ (carryAt s hs a))

theorem pairingAt_surjective (a : X.obj) :
    Function.Surjective (TensorProduct.lift (pairingAt s hs a)) := by
  refine transportPairing_surjective _ _ fun z => ?_
  obtain ⟨w, hw⟩ := (rootAt s a).square_surjective (L.map (eqToHom (rootAt_point s hs a).symm) z)
  have h : TensorProduct.lift ((rootAt s a).square.compr₂ (carryAt s hs a)) =
      carryAt s hs a ∘ₗ TensorProduct.lift (rootAt s a).square :=
    TensorProduct.ext' fun x y => rfl
  refine ⟨w, (DFunLike.congr_fun h w).trans ?_⟩
  change L.map (eqToHom (rootAt_point s hs a)) (TensorProduct.lift (rootAt s a).square w) =
    (show L.module a from z)
  rw [hw]
  exact (L.map_comp _ _ _).symm.trans ((congrArg (fun χ => L.map χ (show L.module a from z))
    ((eqToHom_trans _ _).trans (eqToHom_refl _ _))).trans (L.map_id _ _))

variable (L) in
/-- Sections of the gerbe are square roots of the line: the gerbe of a line has a section exactly
when the line is the square of a line. -/
theorem exists_section_iff :
    (∃ s : X.toBasedCategory ⥤ᵇ (squareRootGerbe L).toBasedCategory,
      s.toFunctor ⋙ (squareRootGerbeProj L).toFunctor = 𝟭 X.obj) ↔
      ∃ M : StackLine X, Nonempty ((M.tensor M).Iso L) := by
  constructor
  · rintro ⟨s, hs⟩
    let M := (StackLineTensorSanity.rootLine L).pullback s
    refine ⟨M, ⟨{
      app := fun a => .ofBijective (TensorProduct.lift (pairingAt s hs a))
        (Module.Invertible.bijective_of_surjective (pairingAt_surjective s hs a))
      naturality := fun {a b} φ z => ?_ }⟩⟩
    let f : M.module a ⊗[X.p.obj a] M.module a →+ L.module b :=
      (TensorProduct.lift (pairingAt s hs b)).toAddMonoidHom.comp ((M.tensor M).map φ)
    let g : M.module a ⊗[X.p.obj a] M.module a →+ L.module b :=
      (L.map φ).comp (TensorProduct.lift (pairingAt s hs a)).toAddMonoidHom
    change f z = g z
    induction z using TensorProduct.induction_on with
    | zero => exact (map_zero f).trans (map_zero g).symm
    | tmul x y =>
      let m : rootAt s a ⟶ rootAt s b := s.map φ
      let x' : (rootAt s a).root := x
      let y' : (rootAt s a).root := y
      have hm : m.point ≫ eqToHom (rootAt_point s hs b) = eqToHom (rootAt_point s hs a) ≫ φ := by
        refine (congrArg (· ≫ eqToHom (rootAt_point s hs b)) (Functor.congr_hom hs φ)).trans ?_
        refine (Category.assoc _ _ _).trans (congrArg (eqToHom (rootAt_point s hs a) ≫ ·) ?_)
        refine (Category.assoc _ _ _).trans ?_
        exact (congrArg (φ ≫ ·) ((eqToHom_trans _ _).trans (eqToHom_refl _ _))).trans
          (Category.comp_id φ)
      change L.map (eqToHom (rootAt_point s hs b))
          ((rootAt s b).square (m.root x') (m.root y')) =
        L.map φ (L.map (eqToHom (rootAt_point s hs a)) ((rootAt s a).square x' y'))
      rw [← m.map_square, ← L.map_comp, ← L.map_comp, hm]
    | add u v hu hv =>
      exact (map_add f u v).trans ((congrArg₂ (· + ·) hu hv).trans (map_add g u v).symm)
  · rintro ⟨M, ⟨e⟩⟩
    exact ⟨rootSection (BasedFunctor.id X.toBasedCategory)
      { app := fun a => (e.app a).trans (StackLineTensorSanity.transportSelf (L.module a)).symm
        naturality := e.naturality }, rfl⟩

end Sections

/-- Where the line is free it has a square root. -/
theorem exists_root_of_free (L : StackLine X) (b : X.obj)
    [Module.Free (X.p.obj b) (L.module b)] : ∃ P : SquareRootPoint L, P.point = b := by
  obtain ⟨i⟩ := Module.Invertible.free_iff_linearEquiv.1
    (inferInstance : Module.Free (X.p.obj b) (L.module b))
  refine ⟨⟨b, ModuleCat.of _ (X.p.obj b), inferInstanceAs (Module.Invertible _ (X.p.obj b)),
    (LinearMap.mul (X.p.obj b) (X.p.obj b)).compr₂ i.symm.toLinearMap, fun y => ?_⟩, rfl⟩
  exact ⟨i y ⊗ₜ (1 : X.p.obj b), (congrArg i.symm (mul_one (i y))).trans (i.symm_apply_apply y)⟩

/-- A localisation that makes a module free does so with the structure given by its map. -/
theorem free_toAlgebra {R S M : Type u} [CommRing R] [CommRing S] [i : Algebra R S]
    [AddCommGroup M] [Module R M] {r : R} (h : IsLocalization.Away r S)
    (h' : Module.Free S (S ⊗[R] M)) :
    letI := (algebraMap R S).toAlgebra
    IsLocalization.Away r S ∧ Module.Free S (S ⊗[R] M) := by
  rw [show (algebraMap R S).toAlgebra = i from Algebra.algebra_ext _ _ fun _ => rfl]
  exact ⟨h, h'⟩

/-- Square roots exist locally: the algebra of each point has elements that generate the unit ideal
such that the point has a square root of the line over each localisation at one of them. -/
theorem exists_local_roots (L : StackLine X) (a : X.obj) :
    ∃ s : Finset (X.p.obj a), Ideal.span (s : Set (X.p.obj a)) = ⊤ ∧
      ∀ r ∈ s, ∃ (P : SquareRootPoint L) (φ : a ⟶ P.point),
        letI := (X.p.map φ).hom.toRingHom.toAlgebra
        IsLocalization.Away r (X.p.obj P.point) := by
  obtain ⟨s, hs, h⟩ := Module.Invertible.exists_finset_free_localization (X.p.obj a) (L.module a)
  refine ⟨s, hs, fun r hr => ?_⟩
  have key : ∀ (S : CommAlgCat.{u} k) (f : X.p.obj a ⟶ S)
      (_ : letI := f.hom.toRingHom.toAlgebra
        IsLocalization.Away r S ∧ Module.Free S (S ⊗[X.p.obj a] L.module a)),
      ∃ (P : SquareRootPoint L) (φ : a ⟶ P.point),
        letI := (X.p.map φ).hom.toRingHom.toAlgebra
        IsLocalization.Away r (X.p.obj P.point) := by
    intro S f hf
    obtain ⟨b, φ, hφ⟩ := X.exists_lift a f
    obtain rfl : X.p.obj b = S := IsHomLift.codomain_eq X.p f φ
    obtain rfl : f = X.p.map φ := IsHomLift.eq_of_isHomLift X.p f φ
    let _ := (X.p.map φ).hom.toRingHom.toAlgebra
    obtain ⟨e, -⟩ := StackLineSanity.exists_baseChange_equiv L φ
    have := hf.2
    have : Module.Free (X.p.obj b) (L.module b) := .of_equiv e
    obtain ⟨P, rfl⟩ := exists_root_of_free L b
    exact ⟨P, φ, hf.1⟩
  have := h r hr
  exact key (CommAlgCat.of k (Localization.Away r))
    (CommAlgCat.ofHom (IsScalarTower.toAlgHom k (X.p.obj a) (Localization.Away r)))
    (free_toAlgebra (R := X.p.obj a) (S := Localization.Away r) inferInstance
      (.of_equiv (IsLocalizedModule.isBaseChange (.powers r) (Localization.Away r)
        (LocalizedModule.mkLinearMap (.powers r) (L.module a))).equiv.symm))

/-- An integral power of two that is a square has even exponent. -/
theorem even_of_mul_self_eq {c : ℚ} {n : ℤ} (h : c * c = 2 ^ n) : Even n := by
  have hc : c ≠ 0 := by
    rintro rfl
    exact zpow_ne_zero n (two_ne_zero (α := ℚ)) (h.symm.trans (mul_zero 0))
  have h1 := congrArg (padicValRat 2) h
  rw [padicValRat.mul hc hc] at h1
  have h2 : padicValRat 2 (2 : ℚ) = 1 := by exact_mod_cast padicValRat.self (p := 2) one_lt_two
  exact ⟨padicValRat 2 c, by rw [h1]; simp [h2]⟩

/-- Over the classifying prestack of units the gerbe of the line of weight `n` has a section exactly
when `n` is even. -/
theorem exists_section_weightLine_iff (n : ℤ) :
    (∃ s : (unitPrestack ℚ).toBasedCategory ⥤ᵇ (squareRootGerbe (weightLine ℚ n)).toBasedCategory,
      s.toFunctor ⋙ (squareRootGerbeProj (weightLine ℚ n)).toFunctor = 𝟭 _) ↔ Even n := by
  rw [exists_section_iff]
  constructor
  · rintro ⟨M, ⟨e⟩⟩
    let V : ModuleCat.{0} ℚ := M.module ratUnitPoint
    have : Module.Invertible ℚ V := M.invertible ratUnitPoint
    obtain ⟨i⟩ := Module.Invertible.free_iff_linearEquiv.1 (inferInstance : Module.Free ℚ V)
    let t : ℚˣ := Units.mk0 2 two_ne_zero
    let v : V := i.symm 1
    let w : V := M.map (scaling (a := ratUnitPoint) t) v
    let c : ℚ := i w
    have hw : w = c • v := i.injective (by simp [v, c])
    let j : V ⊗[ℚ] V ≃ₗ[ℚ] ℚ := e.app ratUnitPoint
    have hn : j (w ⊗ₜ w) = ((t ^ n : ℚˣ) : ℚ) * j (v ⊗ₜ v) :=
      e.naturality (scaling (a := ratUnitPoint) t) (v ⊗ₜ[ℚ] v : V ⊗[ℚ] V)
    have hj : j (v ⊗ₜ v) ≠ 0 := fun h => by
      have h0 := congrArg (TensorProduct.congr i i ≪≫ₗ TensorProduct.lid ℚ ℚ)
        (j.map_eq_zero_iff.1 h)
      simp [v] at h0
    rw [hw, TensorProduct.smul_tmul_smul, map_smul, smul_eq_mul] at hn
    have hc : c * c = ((t ^ n : ℚˣ) : ℚ) := mul_right_cancel₀ hj hn
    exact even_of_mul_self_eq (hc.trans (by simp [t]))
  · rintro ⟨m, rfl⟩
    exact ⟨weightLine ℚ m, StackLineTensorSanity.tensor_weightLine m m⟩

end LanglandsStatement.SquareRootGerbeSanity

end
