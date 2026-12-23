import Canon.LanglandsSatake.DeltaSystem
import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedImmersionAdjunction.ModuleEquivalence
import Canon.Lemmas.ClassicalLanglands.DModule.PointModules
import Canon.Lemmas.LanglandsSatake.Convolution.SatakeWindows
import Canon.Lemmas.LanglandsSatake.Fibre.UnitLine
import Canon.Lemmas.LanglandsSatake.GLTwoCentralPoint
import Canon.Lemmas.LanglandsSatake.GLTwoMinuscule
import Canon.Lemmas.LanglandsStatement.Satake.IntersectionCohomologySystemExistence
import Canon.Lemmas.LanglandsStatement.Satake.IntersectionCohomologySystemSimple
import Canon.Lemmas.LanglandsStatement.Satake.SystemBiproducts
import Canon.Lemmas.LanglandsStatement.LatticeAmbientSmooth

/-!
# Tests of the delta module at the base point

The delta module at the base point is not zero, lives at the base point, and two of them are
isomorphic at every large level; objects isomorphic to it are delta modules.  For a connected
reductive group it exists, is unique up to isomorphism and is exactly `IC_0`; for `GL₂` the
minuscule `IC_(1,0)` is not a delta module.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ClassicalLanglands DerivedGeometry
  LanglandsStatement TopologicalSpace Opposite

namespace LanglandsSatake.DeltaSystemTests

attribute [local instance] MatrixRealisation.smooth_latticeAmbient smooth_rationalPoint

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  (ρ : MatrixRealisation k H) (P : HopfAlgebra.BorelTorus k H X)

omit [CharZero k] [IsAlgClosed k] in
/-- The structure sheaf of the point is not zero. -/
theorem not_isZero_structureSheaf : ¬ IsZero (DModule.structureSheaf
    (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k))))).obj := fun h => by
  let pt := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k)))
  have h0 : 𝟙 (DModule.structureSheaf pt).obj = 0 := h.eq_of_src _ _
  have e : ((1 : Γ(pt.left, ⊤)) : Γ(pt.left, ⊤)) = 0 :=
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (congrArg (fun f : (DModule.structureSheaf pt).obj ⟶ _ => f.val.app (op ⊤)) h0)) _
  have : Nontrivial Γ(pt.left, ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of k)).commRingCatIsoToRingEquiv.toEquiv.nontrivial
  exact one_ne_zero e

/-- The delta module at the base point of every large level is not zero. -/
theorem not_isZero_member {A : ρ.SatakeCategory P} (hA : IsDeltaAtBasePoint ρ P A) :
    ∃ n₀, ∀ n, n₀ ≤ n → ¬ IsZero (StableSystem.obj A.obj n) := by
  obtain ⟨n₀, h⟩ := hA
  refine ⟨n₀, fun n hn hz => ?_⟩
  obtain ⟨e⟩ := h n hn
  let pt := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k)))
  let p := ρ.loopPoint (K := k) n 1
  have : IsProper (ρ.latticeAmbient n k).hom := ρ.isProper_latticeAmbient n k
  have : IsClosedImmersion pt.hom := by
    have : IsIso (Spec.map (CommRingCat.ofHom (algebraMap k k))) := by
      rw [Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]
      infer_instance
    exact inferInstanceAs (IsClosedImmersion (Spec.map (CommRingCat.ofHom (algebraMap k k))))
  have : IsClosedImmersion (p.left ≫ (ρ.latticeAmbient n k).hom) := by
    rw [Over.w]; exact this
  have : IsClosedImmersion p.left := IsClosedImmersion.of_comp p.left (ρ.latticeAmbient n k).hom
  have hp : IsZero ((pushforwardDModule p).obj (DModule.structureSheaf pt).obj) :=
    hz.of_iso e.symm
  refine not_isZero_structureSheaf (k := k) ((IsZero.iff_id_eq_zero _).2 ?_)
  exact (bijective_map_pushforwardDModule p _ _).injective (hp.eq_of_src _ _)

/-- The delta module at the base point is not the zero object. -/
theorem not_isZero_system {A : ρ.SatakeCategory P} (hA : IsDeltaAtBasePoint ρ P A) :
    ¬ IsZero A := fun hz => by
  obtain ⟨n₀, h⟩ := not_isZero_member ρ P hA
  have h0 : StableSystem.Hom.id k A.obj = 0 :=
    congrArg InducedCategory.Hom.hom (hz.eq_of_src (𝟙 A) 0)
  obtain ⟨m, hm⟩ := StableSystem.Hom.mk_eq_mk.1
    (h0.trans (Submodule.Quotient.mk_zero _).symm)
  exact h (max n₀ m) (le_max_left _ _)
    ((IsZero.iff_id_eq_zero _).2 (hm _ (le_max_right _ _)))

/-- Two delta modules at the base point have isomorphic members at large levels. -/
theorem nonempty_member_iso {A B : ρ.SatakeCategory P} (hA : IsDeltaAtBasePoint ρ P A)
    (hB : IsDeltaAtBasePoint ρ P B) :
    ∃ n₀, ∀ n, n₀ ≤ n → Nonempty (StableSystem.obj A.obj n ≅ StableSystem.obj B.obj n) := by
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb⟩ := hB
  refine ⟨max a b, fun n hn => ?_⟩
  obtain ⟨e⟩ := ha n ((le_max_left _ _).trans hn)
  obtain ⟨f⟩ := hb n ((le_max_right _ _).trans hn)
  exact ⟨e ≪≫ f.symm⟩

/-- Its members live at the base point: they vanish on every open that misses `Λ₀`. -/
theorem member_isZeroOn {A : ρ.SatakeCategory P} (hA : IsDeltaAtBasePoint ρ P A) :
    ∃ n₀, ∀ n, n₀ ≤ n → ∀ O : (ρ.latticeAmbient n k).left.Opens,
      ρ.loopClosedPoint n 1 ∉ O → IsZeroOn (StableSystem.obj A.obj n) O := by
  obtain ⟨n₀, h⟩ := hA
  refine ⟨n₀, fun n hn O hO => ?_⟩
  obtain ⟨e⟩ := h n hn
  let pt := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k)))
  let p := ρ.loopPoint (K := k) n 1
  have : IsProper (ρ.latticeAmbient n k).hom := ρ.isProper_latticeAmbient n k
  have : IsClosedImmersion pt.hom := by
    have : IsIso (Spec.map (CommRingCat.ofHom (algebraMap k k))) := by
      rw [Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]
      infer_instance
    exact inferInstanceAs (IsClosedImmersion (Spec.map (CommRingCat.ofHom (algebraMap k k))))
  have : IsClosedImmersion (p.left ≫ (ρ.latticeAmbient n k).hom) := by
    rw [Over.w]; exact this
  have : IsClosedImmersion p.left := IsClosedImmersion.of_comp p.left (ρ.latticeAmbient n k).hom
  refine IsZeroOn.of_iso e.symm ((isZeroOn_pushforwardDModule_iff p _).2 fun U hU => ?_)
  have hU' : U = ⊥ := eq_bot_iff.2 fun x hx => by
    refine absurd ?_ hO
    have hx' := hU hx
    rwa [show x = IsLocalRing.closedPoint k from
      Subsingleton.elim (α := Spec (CommRingCat.of k)) _ _] at hx'
  subst hU'
  exact RationalPoint.subsingleton_sections_bot _

/-- An object isomorphic to a delta module at the base point is one. -/
theorem isDeltaAtBasePoint_of_iso {A B : ρ.SatakeCategory P} (e : A ≅ B)
    (hA : IsDeltaAtBasePoint ρ P A) : IsDeltaAtBasePoint ρ P B := by
  obtain ⟨a, ha⟩ := hA
  obtain ⟨c, hc⟩ := StableSystemCat.exists_iso_of_iso ((ObjectProperty.ι _).mapIso e)
  refine ⟨a + c, fun n hn => ?_⟩
  obtain ⟨i⟩ := hc n (by omega)
  obtain ⟨j⟩ := ha n (by omega)
  exact ⟨i.symm ≪≫ j⟩

section Reductive

variable [ConnectedSpace (PrimeSpectrum H)]

/-- For a connected reductive group the delta module at the base point exists. -/
theorem exists_isDeltaAtBasePoint (hG : HopfAlgebra.IsReductive k H) :
    ∃ A, IsDeltaAtBasePoint ρ P A :=
  have ⟨A, _, _, hA⟩ := exists_delta_satakeLevel_zero ρ P hG
  ⟨A, hA⟩

/-- The delta module at the base point is unique up to isomorphism. -/
theorem nonempty_iso (hG : HopfAlgebra.IsReductive k H) (h0 : P.IsDominant 0)
    {A B : ρ.SatakeCategory P} (hA : IsDeltaAtBasePoint ρ P A) (hB : IsDeltaAtBasePoint ρ P B) :
    Nonempty (A ≅ B) :=
  (MatrixRealisation.nonempty_iso_intersectionCohomologySystem_iff hG P ρ h0 h0
    (isIntersectionCohomologySystem_of_isDeltaAtBasePoint hG P ρ hA)
    (isIntersectionCohomologySystem_of_isDeltaAtBasePoint hG P ρ hB)).2 rfl

/-- The delta modules at the base point are exactly the objects `IC_0`. -/
theorem isDeltaAtBasePoint_iff (hG : HopfAlgebra.IsReductive k H) (h0 : P.IsDominant 0)
    (A : ρ.SatakeCategory P) :
    IsDeltaAtBasePoint ρ P A ↔ ρ.IsIntersectionCohomologySystem P 0 A :=
  ⟨isIntersectionCohomologySystem_of_isDeltaAtBasePoint hG P ρ, fun hA =>
    have ⟨_, hD⟩ := exists_isDeltaAtBasePoint ρ P hG
    have ⟨e⟩ := (MatrixRealisation.nonempty_iso_intersectionCohomologySystem_iff hG P ρ h0 h0
      (isIntersectionCohomologySystem_of_isDeltaAtBasePoint hG P ρ hD) hA).2 rfl
    isDeltaAtBasePoint_of_iso ρ P e hD⟩

end Reductive

section GLTwo

open HopfAlgebra.GLTwoBorelTorus GLTwoSchubert

/-- For `GL₂` the delta module exists and the minuscule `IC_(1,0)`, which exists, is not one. -/
theorem glTwo_not_isDeltaAtBasePoint (k : Type) [Field k] [IsAlgClosed k] [CharZero k] :
    (∃ A, IsDeltaAtBasePoint (standard k) (glTwo k) A) ∧
      ∃ B, (standard k).IsIntersectionCohomologySystem (glTwo k) (AddMonoidHom.fst ℤ ℤ) B ∧
        ¬ IsDeltaAtBasePoint (standard k) (glTwo k) B := by
  have := connectedSpace_glTwo k
  have hG := isReductive_glTwo k
  have hd : (glTwo k).IsDominant (AddMonoidHom.fst ℤ ℤ) :=
    (glTwo_isDominant_iff k _).2 (by simp)
  have h0 : (glTwo k).IsDominant 0 := (glTwo_isDominant_iff k 0).2 le_rfl
  obtain ⟨B, hB⟩ :=
    MatrixRealisation.exists_isIntersectionCohomologySystem hG (glTwo k) (standard k) hd
  refine ⟨exists_isDeltaAtBasePoint _ _ hG, B, hB, fun h => ?_⟩
  simpa using DFunLike.congr_fun
    ((MatrixRealisation.nonempty_iso_intersectionCohomologySystem_iff hG (glTwo k) (standard k) hd h0
      hB (isIntersectionCohomologySystem_of_isDeltaAtBasePoint hG (glTwo k) (standard k) h)).1
        ⟨Iso.refl B⟩) (1, 0)

end GLTwo

end LanglandsSatake.DeltaSystemTests

end
