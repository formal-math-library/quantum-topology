import Canon.Lemmas.DerivedGeometry.Cells.Telescope
import Canon.Lemmas.DerivedGeometry.EtaleLift.SmoothRetract
import Canon.Lemmas.DerivedGeometry.FlatDescent.HomologyClasses
import Mathlib.RingTheory.Smooth.Flat

/-!
# Splitting idempotents over a flat map smooth on `H₀`

If `f : R → A` is flat and smooth on `H₀` and `e` is an endomorphism of `A` under `R` that is
idempotent on `H₀`, then `e` is idempotent on homology and the telescope of `e` is a flat extension
of `R`, smooth on `H₀`, whose `H₀` is the image of that idempotent.

## Main results

* `CommDGAlgCat.exists_homology_splitting`.
-/

universe u

open CategoryTheory DerivedGeometry

noncomputable section

namespace CommDGAlgCat

variable {k : Type u} [CommRing k] {R A : CommDGAlgCat.{u} k}

set_option synthInstance.maxHeartbeats 200000 in
/-- An endomorphism fixing a base change on homology is idempotent on homology when it is on
`H₀`. -/
theorem homologyModuleMap_idempotent {f : R ⟶ A} (hf : IsHomologyBaseChange f) {e : A ⟶ A}
    (hfe : f ≫ e = f) (he : ∀ a, homologyZeroMap e (homologyZeroMap e a) = homologyZeroMap e a)
    (p : ℤ) (x : A.homologyModule p) :
    homologyModuleMap e p (homologyModuleMap e p x) = homologyModuleMap e p x := by
  have hfix : ∀ m, homologyModuleMap e p (homologyModuleMap f p m) = homologyModuleMap f p m :=
    fun m => by
      obtain ⟨z, rfl⟩ := toHomologyModule_surjective p m
      rw [homologyModuleMap_toHomologyModule, homologyModuleMap_toHomologyModule]
      exact congrArg (toHomologyModule A p) (Subtype.ext
        (congrArg (fun F : R ⟶ A => F.hom.toAlgHom z.1) hfe :))
  obtain ⟨t, rfl⟩ := ((LinearMap.isSemilinearBaseChange_iff _).1 (hf p)).2 x
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a m => simp only [LinearMap.tensorLift_tmul, LinearMap.map_smulₛₗ, hfix, he]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- A semilinear map that vanishes on the kernel of a surjective one factors through it. -/
theorem exists_semilinear_section {S T M N : Type*} [CommRing S] [CommRing T] [AddCommGroup M]
    [Module S M] [AddCommGroup N] [Module T N] {φ : S →+* T} {ψ : S →+* S} (g : M →ₛₗ[φ] N)
    (h : M →ₛₗ[ψ] M) (hg : Function.Surjective g) (hφ : Function.Surjective φ)
    (hker : ∀ x, g x = 0 → h x = 0) (r : T →+* S) (hr : ∀ a, r (φ a) = ψ a) :
    ∃ ρ : N →ₛₗ[r] M, ∀ x, ρ (g x) = h x := by
  have hlift : ∀ x, h (Function.surjInv hg (g x)) = h x := fun x => by
    rw [← sub_eq_zero, ← map_sub]
    exact hker _ (by rw [map_sub, Function.surjInv_eq hg, sub_self])
  refine ⟨{ toFun := fun y => h (Function.surjInv hg y)
            map_add' := fun y y' => ?_
            map_smul' := fun t y => ?_ }, hlift⟩
  · obtain ⟨x, rfl⟩ := hg y
    obtain ⟨x', rfl⟩ := hg y'
    rw [← map_add, hlift, hlift, hlift, map_add]
  · obtain ⟨x, rfl⟩ := hg y
    obtain ⟨a, rfl⟩ := hφ t
    rw [← LinearMap.map_smulₛₗ, hlift, hlift, LinearMap.map_smulₛₗ, hr]

/-- An endomorphism idempotent on homology is one up to boundaries on cycles. -/
theorem exists_d_eq_sub_of_idempotent {e : A ⟶ A}
    (hidem : ∀ p (x : A.homologyModule p),
      homologyModuleMap e p (homologyModuleMap e p x) = homologyModuleMap e p x)
    (p : ℤ) (x : A.obj.carrier) (hx : x ∈ A.obj.deg p) (hdx : A.obj.d x = 0) :
    ∃ y, A.obj.d y = e.hom.toAlgHom (e.hom.toAlgHom x) - e.hom.toAlgHom x := by
  have h := hidem p (toHomologyModule A p ⟨x, hx, hdx⟩)
  rw [homologyModuleMap_toHomologyModule, homologyModuleMap_toHomologyModule, ← sub_eq_zero,
    ← map_sub, toHomologyModule_eq_zero_iff] at h
  obtain ⟨y, -, hy⟩ := h
  exact ⟨y, hy⟩

variable {e : A ⟶ A} (hidem : ∀ p (x : A.homologyModule p),
  homologyModuleMap e p (homologyModuleMap e p x) = homologyModuleMap e p x)
include hidem

/-- The first stage of the telescope of an idempotent is surjective on homology. -/
theorem surjective_homologyModuleMap_toTelescope (p : ℤ) :
    Function.Surjective (homologyModuleMap (toTelescope e 0) p) := fun y => by
  obtain ⟨⟨q, hq, hdq⟩, rfl⟩ := toHomologyModule_surjective p y
  obtain ⟨x, hx, hdx, w, hw⟩ :=
    exists_sub_toTelescope_zero (exists_d_eq_sub_of_idempotent hidem) hq hdq
  refine ⟨toHomologyModule A p ⟨x, hx, hdx⟩, ?_⟩
  rw [homologyModuleMap_toHomologyModule, ← sub_eq_zero, ← map_sub, toHomologyModule_eq_zero_iff]
  refine homogeneous_of_mem_boundaries ?_
    (Submodule.sub_mem _ ((toTelescope e 0).hom.map_mem hx) hq)
  exact (congrArg (· ∈ (telescope e).obj.boundaries) hw).mp (d_mem_boundaries w)

/-- The first stage of the telescope of an idempotent kills the classes that it kills. -/
theorem homologyModuleMap_toTelescope_eq_zero_iff (p : ℤ) (x : A.homologyModule p) :
    homologyModuleMap (toTelescope e 0) p x = 0 ↔ homologyModuleMap e p x = 0 := by
  obtain ⟨⟨z, hz, hdz⟩, rfl⟩ := toHomologyModule_surjective p x
  rw [homologyModuleMap_toHomologyModule, homologyModuleMap_toHomologyModule,
    toHomologyModule_eq_zero_iff, toHomologyModule_eq_zero_iff]
  have hd := exists_d_eq_sub_of_idempotent hidem
  refine ⟨fun ⟨w, _, hw⟩ => ?_, fun ⟨y, _, hy⟩ => ?_⟩
  · obtain ⟨y, hy⟩ := (exists_d_eq_toTelescope_zero_iff hd hz hdz).1 ⟨w, hw⟩
    refine homogeneous_of_mem_boundaries ?_ (e.hom.map_mem hz)
    exact (congrArg (· ∈ A.obj.boundaries) hy).mp (d_mem_boundaries y)
  · obtain ⟨w, hw⟩ := (exists_d_eq_toTelescope_zero_iff hd hz hdz).2 ⟨y, hy⟩
    refine homogeneous_of_mem_boundaries ?_ ((toTelescope e 0).hom.map_mem hz)
    exact (congrArg (· ∈ (telescope e).obj.boundaries) hw).mp (d_mem_boundaries w)

omit hidem in
/-- `H₀` as the classes of degree zero. -/
theorem homologyZeroMap_eq_zero_iff_module {B : CommDGAlgCat.{u} k} (g : A ⟶ B)
    (a : A.homologyZero) :
    homologyModuleMap g 0 ⟨a.1, a.2⟩ = 0 ↔ homologyZeroMap g a = 0 := by
  rw [Subtype.ext_iff, Subtype.ext_iff]
  rfl

/-- The first stage of the telescope of an idempotent is surjective on `H₀`. -/
theorem surjective_homologyZeroMap_toTelescope :
    Function.Surjective (homologyZeroMap (toTelescope e 0)) := fun t => by
  obtain ⟨x, hx⟩ := surjective_homologyModuleMap_toTelescope hidem 0 ⟨t.1, t.2⟩
  exact ⟨⟨x.1, x.2⟩, Subtype.ext (congrArg Subtype.val hx :)⟩

/-- The first stage of the telescope of an idempotent kills the classes of `H₀` that it kills. -/
theorem homologyZeroMap_toTelescope_eq_zero_iff (a : A.homologyZero) :
    homologyZeroMap (toTelescope e 0) a = 0 ↔ homologyZeroMap e a = 0 :=
  (homologyZeroMap_eq_zero_iff_module _ a).symm.trans
    ((homologyModuleMap_toTelescope_eq_zero_iff hidem 0 _).trans
      (homologyZeroMap_eq_zero_iff_module _ a))

set_option synthInstance.maxHeartbeats 200000 in
/-- The telescope of an idempotent under a base change on homology is one. -/
theorem isHomologyBaseChange_toTelescope {f : R ⟶ A} (hf : IsHomologyBaseChange f)
    (hfe : f ≫ e = f) (r : (telescope e).homologyZero →+* A.homologyZero)
    (hr : ∀ a, r (homologyZeroMap (toTelescope e 0) a) = homologyZeroMap e a)
    (hsr : ∀ t, homologyZeroMap (toTelescope e 0) (r t) = t) :
    IsHomologyBaseChange (f ≫ toTelescope e 0) := fun p => by
  obtain ⟨ρ, hρ⟩ := exists_semilinear_section (homologyModuleMap (toTelescope e 0) p)
    (homologyModuleMap e p) (surjective_homologyModuleMap_toTelescope hidem p)
    (surjective_homologyZeroMap_toTelescope hidem)
    (fun x => (homologyModuleMap_toTelescope_eq_zero_iff hidem p x).1) r hr
  have hσρ : ∀ y, homologyModuleMap (toTelescope e 0) p (ρ y) = y := fun y => by
    obtain ⟨x, rfl⟩ := surjective_homologyModuleMap_toTelescope hidem p y
    refine (congrArg _ (hρ x)).trans (sub_eq_zero.1 ((map_sub _ _ _).symm.trans ?_))
    refine (homologyModuleMap_toTelescope_eq_zero_iff hidem p _).2 ?_
    exact (map_sub _ _ _).trans (sub_eq_zero.2 (hidem p x))
  have hb₁ : Function.Bijective fun t : (telescope e).homologyZero =>
      homologyZeroMap (toTelescope e 0) (r t) := by
    rw [show (fun t => homologyZeroMap (toTelescope e 0) (r t)) = id from funext hsr]
    exact Function.bijective_id
  have hb₂ : Function.Bijective fun y : (telescope e).homologyModule p =>
      homologyModuleMap (toTelescope e 0) p (ρ y) := by
    rw [show (fun y => homologyModuleMap (toTelescope e 0) p (ρ y)) = id from funext hσρ]
    exact Function.bijective_id
  have hψ : r.comp (homologyZeroMap (f ≫ toTelescope e 0)) = homologyZeroMap f := by
    refine RingHom.ext fun c => ?_
    rw [RingHom.comp_apply, homologyZeroMap_comp, RingHom.comp_apply, hr, ← RingHom.comp_apply,
      ← homologyZeroMap_comp, hfe]
  have hg : ∀ m, ρ (homologyModuleMap (f ≫ toTelescope e 0) p m) = homologyModuleMap f p m :=
    fun m => by
    obtain ⟨z, rfl⟩ := toHomologyModule_surjective p m
    refine (hρ (homologyModuleMap f p (toHomologyModule R p z))).trans ?_
    rw [homologyModuleMap_toHomologyModule, homologyModuleMap_toHomologyModule]
    exact congrArg (toHomologyModule A p) (Subtype.ext
      (congrArg (fun F : R ⟶ A => F.hom.toAlgHom z.1) hfe :))
  exact LinearMap.IsSemilinearBaseChange.of_retract
    (g := homologyModuleMap (f ≫ toTelescope e 0) p) (hf p) hψ hb₁ ρ
    (homologyModuleMap (toTelescope e 0) p) hb₂ hg

omit hidem

set_option synthInstance.maxHeartbeats 200000 in
/-- **Splitting an idempotent.** -/
theorem exists_homology_splitting {f : R ⟶ A} (hf : IsFlatMap f) (hs : (homologyZeroMap f).Smooth)
    (hA : ∀ m : ℤ, m < 0 → ∀ a ∈ A.obj.deg m, a = 0) (e : A ⟶ A) (hfe : f ≫ e = f)
    (he : ∀ a, homologyZeroMap e (homologyZeroMap e a) = homologyZeroMap e a) :
    ∃ (T : CommDGAlgCat.{u} k) (i : A ⟶ T), (∀ m : ℤ, m < 0 → ∀ t ∈ T.obj.deg m, t = 0) ∧
      IsFlatMap (f ≫ i) ∧ (homologyZeroMap (f ≫ i)).Smooth ∧
        Function.Surjective (homologyZeroMap i) ∧
          ∀ a, homologyZeroMap i a = 0 ↔ homologyZeroMap e a = 0 := by
  have hidem := fun p x => homologyModuleMap_idempotent hf.2 hfe he p x
  have hs₀ := surjective_homologyZeroMap_toTelescope hidem
  have hk₀ := homologyZeroMap_toTelescope_eq_zero_iff hidem
  let r : (telescope e).homologyZero →+* A.homologyZero :=
    (homologyZeroMap (toTelescope e 0)).liftOfSurjective hs₀
      ⟨homologyZeroMap e, fun a ha => (hk₀ a).1 ha⟩
  have hr : ∀ a, r (homologyZeroMap (toTelescope e 0) a) = homologyZeroMap e a := fun a =>
    RingHom.liftOfRightInverse_comp_apply _ _ _ _ a
  have hsr : ∀ t, homologyZeroMap (toTelescope e 0) (r t) = t := fun t => by
    obtain ⟨a, rfl⟩ := hs₀ t
    rw [hr, ← sub_eq_zero, ← map_sub, hk₀, map_sub, he, sub_self]
  have hψ : ∀ c, r (homologyZeroMap (f ≫ toTelescope e 0) c) = homologyZeroMap f c := fun c => by
    rw [homologyZeroMap_comp, RingHom.comp_apply, hr, ← RingHom.comp_apply, ← homologyZeroMap_comp,
      hfe]
  have hsmooth : (homologyZeroMap (f ≫ toTelescope e 0)).Smooth := by
    algebraize [homologyZeroMap f, homologyZeroMap (f ≫ toTelescope e 0)]
    exact Algebra.Smooth.of_retract
      ({ toRingHom := r, commutes' := hψ } :
        (telescope e).homologyZero →ₐ[R.homologyZero] A.homologyZero)
      { toRingHom := homologyZeroMap (toTelescope e 0)
        commutes' := fun c => (RingHom.congr_fun (homologyZeroMap_comp f _) c).symm }
      (AlgHom.ext hsr)
  refine ⟨_, toTelescope e 0, telescope_eq_zero_of_neg hA,
    ⟨?_, isHomologyBaseChange_toTelescope hidem hf.2 hfe r hr hsr⟩, hsmooth, hs₀, hk₀⟩
  algebraize [homologyZeroMap (f ≫ toTelescope e 0)]
  exact Algebra.Smooth.flat R.homologyZero (telescope e).homologyZero

end CommDGAlgCat

end
