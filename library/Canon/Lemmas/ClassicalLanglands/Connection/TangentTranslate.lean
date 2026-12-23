import Canon.Lemmas.ClassicalLanglands.Connection.PullbackTransport
import Canon.Lemmas.ClassicalLanglands.Coherent.Projective.Product
import Canon.Lemmas.ClassicalLanglands.VectorField.Displacement

/-!
# Derivatives and connections fix pullbacks under infinitesimal translation

Let `N` be a sheaf of modules on `A × T` with a connection along the group scheme `A`, or just
operators obeying the Leibniz rule for the invariant vector fields, let `g` be
a point of `A × T` with values in `Y` and `τ : Y → Spec k[ε]`. The pullback of `N` along `g` is
isomorphic to its pullback along the point obtained by translating the first coordinate by a
tangent vector at the identity scaled by `τ`. Hence the locus of points of `A` whose translation
fixes a bundle with connection is stable under the invariant vector fields.

## Main results

* `ClassicalLanglands.preimage_tangentTranslate`: the two points agree on the underlying spaces.
* `ClassicalLanglands.exists_iso_pullback_tangentTranslate_of_leibniz`: the isomorphism.
* `ClassicalLanglands.exists_iso_pullback_tangentTranslate`: the case of a connection.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj Opposite
  TopologicalSpace DerivedGeometry Limits

open scoped DualNumber

namespace ClassicalLanglands

variable {k : Type u} [CommRing k] {A T Y : Over (Spec (CommRingCat.of k))} [GrpObj A]

attribute [local instance] sectionsAlgebra

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- A point with values in `Y`, its first coordinate translated by a tangent vector scaled by a
morphism from `Y` to the dual numbers. -/
abbrev tangentTranslate (τ : Y ⟶ (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k k[ε])))
    (v : TangentVector k A) (g : Y ⟶ A ⊗ T) : Y ⟶ A ⊗ T :=
  lift ((g ≫ fst A T) * (τ ≫ v.1)) (g ≫ snd A T)

omit [GrpObj A] in
theorem le_preimage_top (p : Y ⟶ A) (V : Y.left.Opens) : V ≤ p.left ⁻¹ᵁ ⊤ := fun _ _ => trivial

omit [GrpObj A] in
set_option maxHeartbeats 1000000 in
-- sections of modules on a product are slow to unify
/-- For a vector field on `A`, the displaced pullback by operators obeying its Leibniz rule is
semilinear when the first coordinates differ by that vector field and the second coordinates
agree. -/
theorem displacedPullback_smul_of_vectorField {N : (A ⊗ T).left.Modules}
    (nabla : ∀ V : (A ⊗ T).left.Opens, Γ(N, V) →+ Γ(N, V))
    (hres : ∀ {V V' : (A ⊗ T).left.Opens} (h : V' ≤ V) (y : Γ(N, V)),
      N.res h (nabla V y) = nabla V' (N.res h y))
    (P : vectorFields A ⊤)
    (hfield : ∀ {U : A.left.Opens} {V : (A ⊗ T).left.Opens} (h : V ≤ (fst A T).left ⁻¹ᵁ U)
      (a : Γ(A.left, U)) (y : Γ(N, V)), nabla V (pullSection (fst A T) h a • y) =
        pullSection (fst A T) h (P.1.1 ⟨U, le_top⟩ a) • y +
          pullSection (fst A T) h a • nabla V y)
    (hconst : ∀ {W : T.left.Opens} {V : (A ⊗ T).left.Opens} (h : V ≤ (snd A T).left ⁻¹ᵁ W)
      (a : Γ(T.left, W)) (y : Γ(N, V)),
      nabla V (pullSection (snd A T) h a • y) = pullSection (snd A T) h a • nabla V y)
    (F G : Y ⟶ A ⊗ T)
    (s : Unit → Γ(Y.left, ⊤)) (hs : ∀ i j, s i * s j = 0)
    (hFG : ∀ V : (A ⊗ T).left.Opens, F.left ⁻¹ᵁ V ≤ G.left ⁻¹ᵁ V)
    (hfst : ∀ (U : A.left.Opens) (_ : IsAffineOpen U) (W : Y.left.Opens)
      (hF : W ≤ (F ≫ fst A T).left ⁻¹ᵁ U) (hG : W ≤ (G ≫ fst A T).left ⁻¹ᵁ U)
      (a : Γ(A.left, U)),
      (F ≫ fst A T).left.appLE U W hF a = (G ≫ fst A T).left.appLE U W hG a +
        Scheme.Modules.coefficient s () W *
          (G ≫ fst A T).left.appLE U W hG (P.1.1 ⟨U, le_top⟩ a))
    (hsnd : F ≫ snd A T = G ≫ snd A T) (V : (A ⊗ T).left.Opens) (r : Γ((A ⊗ T).left, V))
    (x : Γ(N, V)) :
    Scheme.Modules.displacedPullback F.left G.left N (fun _ => nabla) s hFG V (r • x) =
      F.left.app V r •
        Scheme.Modules.displacedPullback F.left G.left N (fun _ => nabla) s hFG V x := by
  let δ := fun V => Scheme.Modules.displacedPullback F.left G.left N (fun _ => nabla) s hFG V
  -- functions from `A` obey the Leibniz rule, functions from `T` are constants
  have hA : ∀ (U : A.left.Opens) (_ : IsAffineOpen U) (V : (A ⊗ T).left.Opens)
      (hVU : V ≤ (fst A T).left ⁻¹ᵁ U) (a : Γ(A.left, U)) (b : Γ((A ⊗ T).left, V))
      (_ : b = pullSection (fst A T) hVU a) (y : Γ(N, V)),
      δ V (b • y) = F.left.app V b • δ V y := by
    intro U hU V hVU a b hb y
    subst hb
    refine Scheme.Modules.displacedPullback_smul hFG hs
      (fun _ => pullSection (fst A T) hVU (P.1.1 ⟨U, le_top⟩ a)) (fun _ z => ?_) ?_ y
    · exact hfield hVU a z
    · have hFU : F.left ⁻¹ᵁ V ≤ (F ≫ fst A T).left ⁻¹ᵁ U := F.left.preimage_mono hVU
      have hGU : F.left ⁻¹ᵁ V ≤ (G ≫ fst A T).left ⁻¹ᵁ U :=
        (hFG V).trans (G.left.preimage_mono hVU)
      have eF : F.left.app V (pullSection (fst A T) hVU a) =
          (F ≫ fst A T).left.appLE U _ hFU a :=
        (ConcreteCategory.congr_hom (Scheme.Hom.app_eq_appLE F.left) _).trans
          (ConcreteCategory.congr_hom (Scheme.Hom.appLE_comp_appLE F.left (fst A T).left
            U V _ hVU le_rfl) a)
      have eG : ∀ b, G.left.appLE V (F.left ⁻¹ᵁ V) (hFG V) (pullSection (fst A T) hVU b) =
          (G ≫ fst A T).left.appLE U _ hGU b := fun b =>
        ConcreteCategory.congr_hom (Scheme.Hom.appLE_comp_appLE G.left (fst A T).left
          U V _ hVU (hFG V)) b
      rw [eF, eG, Fintype.sum_unique, eG]
      exact hfst U hU _ hFU hGU a
  have hT : ∀ (W : T.left.Opens) (V : (A ⊗ T).left.Opens) (hVW : V ≤ (snd A T).left ⁻¹ᵁ W)
      (a : Γ(T.left, W)) (b : Γ((A ⊗ T).left, V)) (_ : b = pullSection (snd A T) hVW a)
      (y : Γ(N, V)), δ V (b • y) = F.left.app V b • δ V y := by
    intro W V hVW a b hb y
    subst hb
    refine Scheme.Modules.displacedPullback_smul hFG hs (fun _ => 0) (fun _ z => ?_) ?_ y
    · rw [zero_smul, zero_add]
      exact hconst hVW a z
    · have hFW : F.left ⁻¹ᵁ V ≤ (F ≫ snd A T).left ⁻¹ᵁ W := F.left.preimage_mono hVW
      have hGW : F.left ⁻¹ᵁ V ≤ (G ≫ snd A T).left ⁻¹ᵁ W :=
        (hFG V).trans (G.left.preimage_mono hVW)
      have eF : F.left.app V (pullSection (snd A T) hVW a) =
          (F ≫ snd A T).left.appLE W _ hFW a :=
        (ConcreteCategory.congr_hom (Scheme.Hom.app_eq_appLE F.left) _).trans
          (ConcreteCategory.congr_hom (Scheme.Hom.appLE_comp_appLE F.left (snd A T).left
            W V _ hVW le_rfl) a)
      have eG : G.left.appLE V (F.left ⁻¹ᵁ V) (hFG V) (pullSection (snd A T) hVW a) =
          (G ≫ snd A T).left.appLE W _ hGW a :=
        ConcreteCategory.congr_hom (Scheme.Hom.appLE_comp_appLE G.left (snd A T).left
          W V _ hVW (hFG V)) a
      rw [eF, eG]
      simp only [map_zero, mul_zero, Finset.sum_const_zero, add_zero]
      congr! 3
      rw [hsnd]
  refine Scheme.Modules.displacedPullback_smul_of_generators (f := F.left) (g := G.left) (M := N)
    (nabla := fun _ => nabla) (t := s) hFG (fun _ {V V'} h y => hres h y)
    (fun z => ?_) V r x
  have H : IsPullback (fst A T).left (snd A T).left A.hom T.hom := IsPullback.of_hasPullback _ _
  let B := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := (fst A T).left z) trivial
  let E := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := (snd A T).left z) trivial
  let U := B.choose
  let W := E.choose
  let hgen := closure_range_appLE_union_range_appLE B.choose_spec.1 E.choose_spec.1 H rfl
  refine ⟨_, hgen.1, ⟨B.choose_spec.2.1, E.choose_spec.2.1⟩, _, hgen.2,
    fun r hr V hV y => hr.elim (fun ⟨a, ha⟩ => ?_) (fun ⟨a, ha⟩ => ?_)⟩
  · exact hA U B.choose_spec.1 V (hV.trans inf_le_left) a _ ((congrArg _ ha.symm).trans
      (ConcreteCategory.congr_hom (Scheme.Hom.appLE_map _ _ _) a)) y
  · exact hT W V (hV.trans inf_le_right) a _ ((congrArg _ ha.symm).trans
      (ConcreteCategory.congr_hom (Scheme.Hom.appLE_map _ _ _) a)) y

variable (τ : Y ⟶ (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k k[ε])))
  (v : TangentVector k A) (g : Y ⟶ A ⊗ T)

/-- Translation commutes with a change of the test scheme. -/
theorem comp_tangentTranslate {Y' : Over (Spec (CommRingCat.of k))} (w : Y' ⟶ Y)
    (v : TangentVector k A) :
    w ≫ tangentTranslate τ v g = tangentTranslate (w ≫ τ) v (w ≫ g) := by
  ext1
  · simp [tangentTranslate, MonObj.comp_mul]
  · simp [tangentTranslate]

/-- An infinitesimal translate agrees with the point on the underlying spaces. -/
theorem preimage_tangentTranslate (V : (A ⊗ T).left.Opens) :
    (tangentTranslate τ v g).left ⁻¹ᵁ V = g.left ⁻¹ᵁ V := by
  refine preimage_eq_of_forall_exists_comp_eq (fun y => ?_) V
  obtain ⟨Z, w, hy, hw⟩ := exists_point_comp_tangent_eq_one τ v y
  refine ⟨Z, w, hy, CartesianMonoidalCategory.hom_ext _ _ ?_ ?_⟩
  · rw [tangentTranslate, Category.assoc, lift_fst, MonObj.comp_mul, hw, _root_.mul_one,
      Category.assoc]
  · rw [tangentTranslate, Category.assoc, lift_snd, Category.assoc]

/-- Operators obeying the Leibniz rule for an invariant vector field identify the pullback along a
point with the pullback along its translate by that tangent vector. -/
theorem exists_iso_pullback_tangentTranslate_of_leibniz {N : (A ⊗ T).left.Modules}
    (nabla₀ : ∀ V : (A ⊗ T).left.Opens, Γ(N, V) →+ Γ(N, V))
    (hres₀ : ∀ {V V' : (A ⊗ T).left.Opens} (h : V' ≤ V) (y : Γ(N, V)),
      N.res h (nabla₀ V y) = nabla₀ V' (N.res h y))
    {P : vectorFields A ⊤}
    (hP : ∀ (U : A.left.Opens) (hU : IsAffineOpen U) (a : Γ(A.left, U)),
      haveI := isOpenImmersion_affineChart hU
      P.1.1 ⟨U, le_top⟩ a = invariantDerivation (B := Γ(A.left, U)) (affineChart hU) v a)
    (hfield : ∀ {U : A.left.Opens} {V : (A ⊗ T).left.Opens} (h : V ≤ (fst A T).left ⁻¹ᵁ U)
      (a : Γ(A.left, U)) (y : Γ(N, V)), nabla₀ V (pullSection (fst A T) h a • y) =
        pullSection (fst A T) h (P.1.1 ⟨U, le_top⟩ a) • y +
          pullSection (fst A T) h a • nabla₀ V y)
    (hconst : ∀ {W : T.left.Opens} {V : (A ⊗ T).left.Opens} (h : V ≤ (snd A T).left ⁻¹ᵁ W)
      (a : Γ(T.left, W)) (y : Γ(N, V)),
      nabla₀ V (pullSection (snd A T) h a • y) = pullSection (snd A T) h a • nabla₀ V y) :
    Nonempty ((Scheme.Modules.pullback (tangentTranslate τ v g).left).obj N ≅
      (Scheme.Modules.pullback g.left).obj N) := by
  let f := tangentTranslate τ v g
  have hfg := preimage_tangentTranslate τ v g
  let nabla : Unit → ∀ V : (A ⊗ T).left.Opens, Γ(N, V) →+ Γ(N, V) :=
    fun _ => nabla₀
  let t : Unit → Γ(Y.left, ⊤) := fun _ => epsSection τ
  have ht : ∀ i j, t i * t j = 0 := fun _ _ => by
    have e : (Scheme.ΓSpecIso (CommRingCat.of k[ε])).inv ε *
        (Scheme.ΓSpecIso (CommRingCat.of k[ε])).inv ε = 0 := by
      rw [← map_mul, DualNumber.eps_mul_eps, map_zero]
    exact (map_mul τ.left.appTop.hom _ _).symm.trans ((congrArg _ e).trans (map_zero _))
  have hres : ∀ i {V V' : (A ⊗ T).left.Opens} (h : V' ≤ V) (x : Γ(N, V)),
      N.res h (nabla i V x) = nabla i V' (N.res h x) := fun _ V V' h x => hres₀ h x
  have hf : f ≫ fst A T = (g ≫ fst A T) * (τ ≫ v.1) := lift_fst _ _
  have hfs : f ≫ snd A T = g ≫ snd A T := lift_snd _ _
  have hforward : ∀ (U : A.left.Opens) (_ : IsAffineOpen U) (W : Y.left.Opens)
      (hF : W ≤ (f ≫ fst A T).left ⁻¹ᵁ U) (hG : W ≤ (g ≫ fst A T).left ⁻¹ᵁ U) (a : Γ(A.left, U)),
      (f ≫ fst A T).left.appLE U W hF a = (g ≫ fst A T).left.appLE U W hG a +
        Scheme.Modules.coefficient t () W *
          (g ≫ fst A T).left.appLE U W hG (P.1.1 ⟨U, le_top⟩ a) := by
    intro U hU W hF hG a
    rw [hP U hU a]
    simp only [hf]
    exact appLE_mul_tangent τ v (g ≫ fst A T) hU _ hG a
  have ht' : ∀ W, Scheme.Modules.coefficient t () W * Scheme.Modules.coefficient t () W = 0 :=
    fun W => by simp only [Scheme.Modules.coefficient, ← map_mul, ht, map_zero]
  have hbackward : ∀ (U : A.left.Opens) (_ : IsAffineOpen U) (W : Y.left.Opens)
      (hG : W ≤ (g ≫ fst A T).left ⁻¹ᵁ U) (hF : W ≤ (f ≫ fst A T).left ⁻¹ᵁ U) (a : Γ(A.left, U)),
      (g ≫ fst A T).left.appLE U W hG a = (f ≫ fst A T).left.appLE U W hF a +
        Scheme.Modules.coefficient (-t) () W *
          (f ≫ fst A T).left.appLE U W hF (P.1.1 ⟨U, le_top⟩ a) := by
    intro U hU W hG hF a
    have hneg : Scheme.Modules.coefficient (-t) () W = -Scheme.Modules.coefficient t () W :=
      map_neg _ _
    rw [hneg, hforward U hU W hF hG a, hforward U hU W hF hG (P.1.1 ⟨U, le_top⟩ a)]
    linear_combination ((g ≫ fst A T).left.appLE U W hG (P.1.1 ⟨U, le_top⟩
      (P.1.1 ⟨U, le_top⟩ a))) * ht' W
  obtain ⟨e, -⟩ := Scheme.Modules.exists_iso_pullback_of_connection (f := f.left) (g := g.left)
    (M := N) (nabla := nabla) (t := t) hfg hres ht
    (displacedPullback_smul_of_vectorField nabla₀ hres₀ P hfield hconst f g t ht (fun V => (hfg V).le) hforward hfs)
    (displacedPullback_smul_of_vectorField nabla₀ hres₀ P hfield hconst g f (-t) (fun i j => by simp [ht])
      (fun V => (hfg V).ge) hbackward hfs.symm)
  exact ⟨e⟩

set_option maxHeartbeats 1000000 in
-- sections of modules on a product are slow to unify
/-- A connection along `A` identifies the pullback along a point with the pullback along its
translate by an infinitesimal tangent vector. -/
theorem exists_iso_pullback_tangentTranslate {N : (A ⊗ T).left.Modules}
    (C : ConnectionAlong (fst A T) (snd A T) N) :
    Nonempty ((Scheme.Modules.pullback (tangentTranslate τ v g).left).obj N ≅
      (Scheme.Modules.pullback g.left).obj N) := by
  obtain ⟨P, hP⟩ := exists_invariantVectorField v
  refine exists_iso_pullback_tangentTranslate_of_leibniz τ v g
    (fun V => C.act (le_preimage_top (fst A T) V) P) (fun h y => C.act_map _ h P y) hP
    (fun {U V} h a y => ?_) fun {W V} h a y => C.act_const (le_preimage_top (fst A T) V) h a P y
  have h' := C.act_leibniz h a (restrictVectorField le_top P) y
  rw [C.act_restrict le_top h, C.act_restrict le_top h] at h'
  exact h'

/-- A module on `A × T` is tangent-invariant if its pullback along a point does not change when the
point is translated infinitesimally along `A`. -/
def IsTangentInvariant (N : (A ⊗ T).left.Modules) : Prop :=
  ∀ (Y : Over (Spec (CommRingCat.of k)))
    (τ : Y ⟶ (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k k[ε])))
    (v : TangentVector k A) (g : Y ⟶ A ⊗ T),
    Nonempty ((Scheme.Modules.pullback (tangentTranslate τ v g).left).obj N ≅
      (Scheme.Modules.pullback g.left).obj N)

/-- A module with a connection along `A` is tangent-invariant. -/
theorem isTangentInvariant_of_connection {N : (A ⊗ T).left.Modules}
    (C : ConnectionAlong (fst A T) (snd A T) N) : IsTangentInvariant N :=
  fun _ τ v g => exists_iso_pullback_tangentTranslate τ v g C

/-- Tangent invariance is stable under a change of the base. -/
theorem IsTangentInvariant.pullback {N : (A ⊗ T).left.Modules} (hN : IsTangentInvariant N)
    {T' : Over (Spec (CommRingCat.of k))} (f : T' ⟶ T) :
    IsTangentInvariant ((Scheme.Modules.pullback (A ◁ f).left).obj N) := by
  intro Y τ v g
  have h : tangentTranslate τ v g ≫ A ◁ f = tangentTranslate τ v (g ≫ A ◁ f) := by
    ext1
    · simp [tangentTranslate]
    · simp [tangentTranslate]
  obtain ⟨e⟩ := hN Y τ v (g ≫ A ◁ f)
  exact ⟨(Scheme.Modules.pullbackComp _ _).app N ≪≫
    (Scheme.Modules.pullbackCongr (congrArg Over.Hom.left h)).app N ≪≫ e ≪≫
    ((Scheme.Modules.pullbackComp g.left (A ◁ f).left).app N).symm⟩

end ClassicalLanglands
