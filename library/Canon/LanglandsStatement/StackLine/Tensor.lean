import Canon.LanglandsStatement.SquareRootGerbe
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-!
# Inverse image and tensor product of lines

## Main definitions

* `LanglandsStatement.StackLine.pullback F L`: the inverse image of a line.
* `LanglandsStatement.StackLine.tensor L M`: the tensor product of two lines.
-/

noncomputable section

universe u

open CategoryTheory TensorProduct

namespace LanglandsStatement

open DerivedGeometry

variable {k : Type u} [CommRing k]

/-- The module over an equal algebra. -/
abbrev transportModule {R S : CommAlgCat.{u} k} (h : R = S) (M : ModuleCat.{u} S) :
    ModuleCat.{u} R :=
  (ModuleCat.restrictScalars (eqToHom h).hom.toRingHom).obj M

/-- An invertible module is invertible over an equal algebra. -/
theorem invertible_transportModule {R S : CommAlgCat.{u} k} (h : R = S) (M : ModuleCat.{u} S)
    [Module.Invertible S M] : Module.Invertible R (transportModule h M) := by
  subst h
  exact Module.Invertible.congr (R := R)
    ({ toFun := fun x => x, invFun := fun x => x, map_add' := fun _ _ => rfl,
       map_smul' := fun r x => by
        change r • x = (eqToHom (rfl : R = R)).hom r • x
        simp } : M ≃ₗ[R] transportModule (rfl : R = R) M)

/-- Over the same algebra the scalars act as before. -/
theorem transportModule_smul_self {R : CommAlgCat.{u} k} (M : ModuleCat.{u} R) (r : R) (x : M) :
    r • (show transportModule (rfl : R = R) M from x) =
      (show transportModule (rfl : R = R) M from r • x) := by
  change ((eqToHom (rfl : R = R)).hom r • x : M) = r • x
  simp

/-- An additive map, read between modules over equal algebras. -/
def transportMap {R R' S S' : CommAlgCat.{u} k} (h : R = R') (h' : S = S') {M : ModuleCat.{u} R'}
    {N : ModuleCat.{u} S'} (f : M →+ N) : transportModule h M →+ transportModule h' N :=
  f

/-- A semilinear map stays semilinear over equal algebras. -/
theorem transportMap_smul {R R' S S' : CommAlgCat.{u} k} (h : R = R') (h' : S = S')
    {M : ModuleCat.{u} R'} {N : ModuleCat.{u} S'} (f : M →+ N) {g : R ⟶ S} {g' : R' ⟶ S'}
    (hg : g' = eqToHom h.symm ≫ g ≫ eqToHom h')
    (hf : ∀ (r : R') (x : M), f (r • x) = g'.hom r • f x) (r : R) (x : transportModule h M) :
    transportMap h h' f (r • x) = g.hom r • transportMap h h' f x := by
  subst h h' hg
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at hf
  exact hf r x

/-- Spans are the same over an equal algebra. -/
theorem span_transportModule_eq_top {R S : CommAlgCat.{u} k} (h : R = S) (M : ModuleCat.{u} S)
    {s : Set M} (hs : Submodule.span S s = ⊤) :
    Submodule.span R (show Set (transportModule h M) from s) = ⊤ := by
  subst h
  have key : ∀ x ∈ Submodule.span R s, (show transportModule (rfl : R = R) M from x) ∈
      Submodule.span R (show Set (transportModule (rfl : R = R) M) from s) := fun x hx => by
    induction hx using Submodule.span_induction with
    | mem y hy => exact Submodule.subset_span hy
    | zero => exact Submodule.zero_mem _
    | add y z _ _ hy hz => exact Submodule.add_mem _ hy hz
    | smul a y _ hy => exact Submodule.smul_mem _ a hy
  exact Submodule.eq_top_iff'.2 fun x => key x (hs ▸ Submodule.mem_top)

/-- A pairing, read between modules over equal algebras. -/
def transportPairing {R R' : CommAlgCat.{u} k} (h : R = R') {M : ModuleCat.{u} R'}
    {N : ModuleCat.{u} R} (b : M →ₗ[R'] M →ₗ[R'] transportModule h.symm N) :
    transportModule h M →ₗ[R] transportModule h M →ₗ[R] N :=
  LinearMap.mk₂ R (fun (x : M) (y : M) => (b x y : transportModule h.symm N))
    (fun x x' y => LinearMap.map_add₂ b x x' y)
    (fun r x y => by
      subst h
      exact (congrArg (fun z : M => b z y) (transportModule_smul_self M r x)).trans
        ((LinearMap.map_smul₂ b r (show M from x) (show M from y)).trans
          (transportModule_smul_self N r _)))
    (fun x y y' => (b x).map_add y y')
    (fun r x y => by
      subst h
      exact (congrArg (fun z : M => b x z) (transportModule_smul_self M r y)).trans
        (((b x).map_smul r (show M from y)).trans (transportModule_smul_self N r _)))

/-- A pairing over an equal algebra still spans. -/
theorem transportPairing_surjective {R R' : CommAlgCat.{u} k} (h : R = R') {M : ModuleCat.{u} R'}
    {N : ModuleCat.{u} R} (b : M →ₗ[R'] M →ₗ[R'] transportModule h.symm N)
    (hb : Function.Surjective (TensorProduct.lift b)) :
    Function.Surjective (TensorProduct.lift (transportPairing h b)) := by
  subst h
  intro z
  obtain ⟨w, hw⟩ := hb z
  rw [← hw]
  clear hw
  induction w using TensorProduct.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | tmul x y => exact ⟨(show transportModule (rfl : R = R) M from x) ⊗ₜ
      (show transportModule (rfl : R = R) M from y), rfl⟩
  | add u v hu hv =>
    obtain ⟨a, ha⟩ := hu
    obtain ⟨c, hc⟩ := hv
    exact ⟨a + c, (map_add _ _ _).trans
      ((congrArg₂ (· + ·) ha hc).trans (map_add _ _ _).symm)⟩

section Semilinear

variable {R S : Type u} [CommRing R] [CommRing S] {σ : R →+* S} {M M' N N' : Type u}
  [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M'] [AddCommGroup N] [Module S N]
  [AddCommGroup N'] [Module S N'] (f : M →+ N) (hf : ∀ r x, f (r • x) = σ r • f x)
  (g : M' →+ N') (hg : ∀ r x, g (r • x) = σ r • g x)

/-- The tensor product of two semilinear maps. -/
def semilinearTensor : M ⊗[R] M' →+ N ⊗[S] N' :=
  TensorProduct.liftAddHom
    { toFun := fun x =>
        { toFun := fun y => f x ⊗ₜ g y
          map_zero' := by simp
          map_add' := fun y z => by simp [tmul_add] }
      map_zero' := by ext; simp
      map_add' := fun x y => by ext; simp [add_tmul] }
    fun r x y => by simp [hf, hg, smul_tmul]

@[simp]
theorem semilinearTensor_tmul (x : M) (y : M') :
    semilinearTensor f hf g hg (x ⊗ₜ y) = f x ⊗ₜ g y :=
  rfl

theorem semilinearTensor_smul (r : R) (z : M ⊗[R] M') :
    semilinearTensor f hf g hg (r • z) = σ r • semilinearTensor f hf g hg z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => rw [smul_tmul', semilinearTensor_tmul, semilinearTensor_tmul, hf, smul_tmul']
  | add z w hz hw => simp only [smul_add, map_add, hz, hw]

theorem span_range_semilinearTensor (hf' : Submodule.span S (Set.range f) = ⊤)
    (hg' : Submodule.span S (Set.range g) = ⊤) :
    Submodule.span S (Set.range (semilinearTensor f hf g hg)) = ⊤ := by
  refine top_unique ?_
  rw [← TensorProduct.span_tmul_eq_top, Submodule.span_le]
  rintro _ ⟨x, y, rfl⟩
  refine Submodule.span_induction ?_ ?_ ?_ ?_ (hf' ▸ Submodule.mem_top : x ∈ Submodule.span S _)
  · rintro _ ⟨x, rfl⟩
    refine Submodule.span_induction ?_ ?_ ?_ ?_ (hg' ▸ Submodule.mem_top : y ∈ Submodule.span S _)
    · rintro _ ⟨y, rfl⟩
      exact Submodule.subset_span ⟨x ⊗ₜ y, rfl⟩
    · simp
    · intro y z _ _ hy hz
      simpa [tmul_add] using Submodule.add_mem _ hy hz
    · intro r y _ hy
      simpa [tmul_smul] using Submodule.smul_mem _ r hy
  · simp
  · intro z w _ _ hz hw
    simpa [add_tmul] using Submodule.add_mem _ hz hw
  · intro r z _ hz
    simpa [smul_tmul'] using Submodule.smul_mem _ r hz

end Semilinear

variable {X Y Z : ClassicalPrestack k}

/-- A morphism of prestacks keeps the map of algebras. -/
theorem map_eq_conj (F : Y.toBasedCategory ⥤ᵇ X.toBasedCategory) {a b : Y.obj} (φ : a ⟶ b) :
    Y.p.map φ = eqToHom (F.w_obj a).symm ≫ X.p.map (F.map φ) ≫ eqToHom (F.w_obj b) := by
  have h : X.p.map (F.map φ) = eqToHom (F.w_obj a) ≫ Y.p.map φ ≫ eqToHom (F.w_obj b).symm :=
    Functor.congr_hom F.w φ
  simp [h]

namespace StackLine

/-- The identity isomorphism of a line. -/
def Iso.refl (L : StackLine X) : Iso L L where
  app _ := LinearEquiv.refl _ _
  naturality _ _ := rfl

/-- The inverse image of a line along a morphism of prestacks.

See more: Stacks Project, Tag 06WI -/
def pullback (F : Y.toBasedCategory ⥤ᵇ X.toBasedCategory) (L : StackLine X) : StackLine Y where
  module a := transportModule (F.w_obj a).symm (L.module (F.obj a))
  invertible a := invertible_transportModule _ _
  map {a b} φ := transportMap (F.w_obj a).symm (F.w_obj b).symm (L.map (F.map φ))
  map_smul {a b} φ := transportMap_smul (F.w_obj a).symm (F.w_obj b).symm _
    (Functor.congr_hom F.w φ) (L.map_smul (F.map φ))
  span_range_map {a b} φ :=
    span_transportModule_eq_top (F.w_obj b).symm _ (L.span_range_map (F.map φ))
  map_id a x := (congrArg (fun ψ => L.map ψ x) (F.map_id a)).trans (L.map_id _ _)
  map_comp φ ψ x := (congrArg (fun χ => L.map χ x) (F.map_comp φ ψ)).trans (L.map_comp _ _ _)

/-- The tensor product of two lines.

See more: Stacks Project, Tag 06WI -/
def tensor (L M : StackLine X) : StackLine X where
  module a := ModuleCat.of _ (L.module a ⊗[X.p.obj a] M.module a)
  invertible a := inferInstanceAs (Module.Invertible _ (L.module a ⊗[X.p.obj a] M.module a))
  map φ := semilinearTensor (σ := (X.p.map φ).hom.toRingHom) (L.map φ) (L.map_smul φ) (M.map φ)
    (M.map_smul φ)
  map_smul φ := semilinearTensor_smul _ _ _ _
  span_range_map φ :=
    span_range_semilinearTensor _ _ _ _ (L.span_range_map φ) (M.span_range_map φ)
  map_id a z := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp [L.map_id, M.map_id]
    | add z w hz hw => simp only [map_add, hz, hw]
  map_comp φ ψ z := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp [L.map_comp, M.map_comp]
    | add z w hz hw => simp only [map_add, hz, hw]

end StackLine

end LanglandsStatement

end
