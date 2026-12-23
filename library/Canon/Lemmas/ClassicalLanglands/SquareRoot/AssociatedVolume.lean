import Canon.Lemmas.ClassicalLanglands.SquareRoot.AssociatedAdditive
import Canon.Lemmas.ClassicalLanglands.SquareRoot.AssociatedDualPullback
import Canon.Lemmas.ClassicalLanglands.SquareRoot.SheafVolumePullback

/-!
# The determinant of the bundle of `V ⊕ V^∨` is trivial

For a representation `W` that is the direct sum of `V` and a representation `V'` paired perfectly
and invariantly with it, the volume form trivialises the determinant of the associated bundle of
`W` in characteristic prime to `r!`, `r` the dimension of `V`. This commutes with pullback.
-/

noncomputable section

universe u

open CategoryTheory Limits TopologicalSpace TensorProduct Opposite AlgebraicGeometry

namespace ClassicalLanglands.SquareRoot

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [Bialgebra k H]
variable {Y P : Scheme.{u}} (f : Y ⟶ Spec (.of k)) (π : P ⟶ Y)
  (α : pullback (π ≫ f) (Spec.map (CommRingCat.ofHom (algebraMap k H))) ⟶ P)
  (hα : α ≫ π = pullback.fst _ _ ≫ π)
  (hfix : ∀ (U : Y.Opens) (a : totalSections f π U),
    projMap (H := H) f π U a = actMap f π α hα U a → ∃! r : Γ(Y, U), toTotal f π U r = a)
variable {W V V' : FDComod.{u, u} k H} (B : V' →ₗ[k] V →ₗ[k] k)
  (hB : ∀ v' v, pairTensor B H (TensorProduct.comm k V' H (V'.coact v'))
    (TensorProduct.comm k V H (V.coact v)) = algebraMap k H (B v' v))
  (p : W ⟶ V) (p' : W ⟶ V')

/-- A section of the bundle of `W` as a section of the bundle of `V` and a form on those. -/
def volumePair (U : Y.Opens) : Γ(associatedBundle f π α hα W, U) →ₗ[Γ(Y, U)]
    Γ(associatedBundle f π α hα V, U) × Module.Dual Γ(Y, U) Γ(associatedBundle f π α hα V, U) :=
  LinearMap.prod (equivariantMap f π α hα p U)
    ((sectionPairing f π α hα B hB hfix U).comp (equivariantMap f π α hα p' U))

lemma equivariantMap_res {V V' : FDComod.{u, u} k H} (φ : V ⟶ V') {U U' : Y.Opens} (h : U' ≤ U)
    (s : equivariantSections f π α hα V U) :
    equivariantMap f π α hα φ U' (equivariantRes f π α hα V h s) =
      equivariantRes f π α hα V' h (equivariantMap f π α hα φ U s) :=
  ConcreteCategory.congr_hom
    ((associatedBundleMap f π α hα φ).mapPresheaf.naturality (homOfLE h).op) s

/-- The pairings defining the volume commute with restriction. -/
theorem volumePair_res (U U' : Y.Opens) (i : U' ⟶ U)
    (x y : Γ(associatedBundle f π α hα W, U)) :
    (volumePair f π α hα hfix B hB p p' U'
        ((associatedBundle f π α hα W).presheaf.map i.op x)).2
      (volumePair f π α hα hfix B hB p p' U'
        ((associatedBundle f π α hα W).presheaf.map i.op y)).1 =
      Y.presheaf.map i.op ((volumePair f π α hα hfix B hB p p' U x).2
        (volumePair f π α hα hfix B hB p p' U y).1) := by
  refine (congr_arg₂ (fun a b => sectionPairing f π α hα B hB hfix U' a b)
    (equivariantMap_res f π α hα p' i.le x) (equivariantMap_res f π α hα p i.le y)).trans ?_
  exact (res_sectionPairing f π α hα B hB hfix i.le _ _).symm

/-- The map `det W_P → O` of the volume form. -/
def detVolume : Scheme.Modules.det (associatedBundle f π α hα W)
      (Module.finrank k V + Module.finrank k V) ⟶ Scheme.Modules.structureModule Y :=
  Scheme.Modules.exteriorPowerToUnit (associatedBundle f π α hα V) (associatedBundle f π α hα W)
    (Module.finrank k V) (volumePair f π α hα hfix B hB p p')
    (volumePair_res f π α hα hfix B hB p p')

variable (i : V ⟶ W) (i' : V' ⟶ W)
  (hip : i ≫ p = 𝟙 V) (hip' : i ≫ p' = 0) (hi'p : i' ≫ p = 0) (hi'p' : i' ≫ p' = 𝟙 V')
  (hsum : p ≫ i + p' ≫ i' = 𝟙 W)

include hip hip' hi'p hi'p' hsum in
lemma bijective_equivariantMap_prod (U : Y.Opens) :
    Function.Bijective fun x : equivariantSections f π α hα W U =>
      (equivariantMap f π α hα p U x, equivariantMap f π α hα p' U x) := by
  have comp : ∀ {A B C : FDComod.{u, u} k H} (a : A ⟶ B) (b : B ⟶ C)
      (x : equivariantSections f π α hα A U), equivariantMap f π α hα b U
        (equivariantMap f π α hα a U x) = equivariantMap f π α hα (a ≫ b) U x :=
    fun a b x => Subtype.ext (LinearMap.lTensor_comp_apply _ _ _ x.1).symm
  have hid : ∀ {A : FDComod.{u, u} k H} (x : equivariantSections f π α hα A U),
      equivariantMap f π α hα (𝟙 A) U x = x :=
    fun x => Subtype.ext (LinearMap.congr_fun (LinearMap.lTensor_id _ _) x.1)
  have hzero : ∀ {A B : FDComod.{u, u} k H} (x : equivariantSections f π α hα A U),
      equivariantMap f π α hα (0 : A ⟶ B) U x = 0 :=
    fun x => Subtype.ext (LinearMap.congr_fun (LinearMap.lTensor_zero _) x.1)
  have hadd : ∀ {A B : FDComod.{u, u} k H} (a b : A ⟶ B)
      (x : equivariantSections f π α hα A U), equivariantMap f π α hα (a + b) U x =
        equivariantMap f π α hα a U x + equivariantMap f π α hα b U x :=
    fun a b x => Subtype.ext (LinearMap.congr_fun (LinearMap.lTensor_add _ _ _) x.1)
  refine Function.bijective_iff_has_inverse.2
    ⟨fun z => equivariantMap f π α hα i U z.1 + equivariantMap f π α hα i' U z.2, fun x => ?_,
      fun z => Prod.ext ?_ ?_⟩
  · simp only [comp, ← hadd, hsum, hid]
  · simp only [map_add, comp, hip, hi'p, hid, hzero, add_zero]
  · simp only [map_add, comp, hip', hi'p', hid, hzero, zero_add]

variable (hframe : ∀ y : Y, ∃ (U : Y.Opens)
  (e : Fin (Module.finrank k V) → equivariantSections f π α hα V U),
    y ∈ U ∧ Submodule.span (totalSections f π U) (Set.range fun i => (e i).1) = ⊤)

include hip hip' hi'p hi'p' hsum hframe in
/-- The volume form trivialises the determinant. -/
theorem isIso_detVolume (hperf : Function.Bijective B)
    (hr : ((Module.finrank k V).factorial : k) ≠ 0) :
    IsIso (detVolume f π α hα hfix B hB p p') := by
  refine Scheme.Modules.isIso_exteriorPowerToUnit _ _ _ _ _ fun y => ?_
  obtain ⟨U, e, hy, he⟩ := hframe y
  refine ⟨U, hy, fun U' hU' => ⟨?_, ?_, ?_⟩⟩
  · have h := bijective_sectionPairing f π α hα B hB hfix
      (span_equivariantRes f π α hα he hU') hperf
    exact ((Function.bijective_id (α := equivariantSections f π α hα V U')).prodMap h).comp
      (bijective_equivariantMap_prod f π α hα p p' i i' hip hip' hi'p hi'p' hsum U')
  · let φ : k →+* Γ(Y, U') := ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ U' le_top).hom
    have := (isUnit_iff_ne_zero.2 hr).map φ
    rwa [map_natCast] at this
  · obtain ⟨b, -⟩ := exists_basis_of_frame f π α hα hfix (span_equivariantRes f π α hα he hU')
    exact ⟨b⟩

variable {Y₁ P₁ : Scheme.{u}} (f₁ : Y₁ ⟶ Spec (.of k)) (π₁ : P₁ ⟶ Y₁)
  (α₁ : pullback (π₁ ≫ f₁) (Spec.map (CommRingCat.ofHom (algebraMap k H))) ⟶ P₁)
  (hα₁ : α₁ ≫ π₁ = pullback.fst _ _ ≫ π₁)
  (hfix₁ : ∀ (U : Y₁.Opens) (a : totalSections f₁ π₁ U),
    projMap (H := H) f₁ π₁ U a = actMap f₁ π₁ α₁ hα₁ U a →
      ∃! r : Γ(Y₁, U), toTotal f₁ π₁ U r = a)
  (g : Y₁ ⟶ Y) (hg : g ≫ f = f₁) (q : P₁ ⟶ P) (hq : q ≫ π = π₁ ≫ g)
  (hequiv : α₁ ≫ q = productMap f f₁ π π₁ g hg q hq ≫ α)

/-- The trivialisation of the determinant commutes with pullback. -/
theorem detVolume_comparison :
    (Scheme.Modules.pullback g).map (detVolume f π α hα hfix B hB p p') ≫
        Scheme.Modules.unitPullback g =
      Scheme.Modules.detPullback g _ _ ≫
        Scheme.Modules.detMap (((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _).symm
          (associatedBundlePullback f f₁ π π₁ α hα α₁ hα₁ g hg q hq hequiv W)) _ ≫
          detVolume f₁ π₁ α₁ hα₁ hfix₁ B hB p p' := by
  refine Scheme.Modules.exteriorPowerToUnit_pullback g _ _ _ _ _ _ fun U x y => ?_
  have hnat : ∀ {V : FDComod.{u, u} k H} (φ : W ⟶ V) (x : equivariantSections f π α hα W U),
      equivariantMap f₁ π₁ α₁ hα₁ φ (g ⁻¹ᵁ U)
          (equivariantPullback f f₁ π π₁ α hα α₁ hα₁ g hg q hq hequiv W U x) =
        equivariantPullback f f₁ π π₁ α hα α₁ hα₁ g hg q hq hequiv V U
          (equivariantMap f π α hα φ U x) := fun φ x =>
    (congrArg (fun (τ : associatedBundle f π α hα W ⟶ _) => τ.app U x)
      ((associatedBundleComparison f f₁ π π₁ α hα α₁ hα₁ g hg q hq hequiv).naturality φ)).symm
  refine (congr_arg₂ (fun a b => sectionPairing f₁ π₁ α₁ hα₁ B hB hfix₁ (g ⁻¹ᵁ U) a b)
    (hnat p' x) (hnat p y)).trans ?_
  exact (sectionPairing_equivariantPullback f f₁ π π₁ α hα α₁ hα₁ g hg q hq hequiv hfix hfix₁ B hB
    U _ _).symm

end ClassicalLanglands.SquareRoot
