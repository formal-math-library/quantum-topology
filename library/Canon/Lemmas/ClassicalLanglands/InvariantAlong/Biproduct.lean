import Canon.ClassicalLanglands.DModule.InvariantAlong
import Mathlib.CategoryTheory.ObjectProperty.ClosedUnderIsomorphisms
import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts

/-!
# D-modules invariant along two maps are closed under isomorphisms and biproducts

An inverse image of a biproduct of two D-modules along a map of schemes is the biproduct of their
inverse images, and an inverse image of an isomorphic D-module is the same module. So invariance
along two maps passes to isomorphic modules, to zero modules and to biproducts.

## Main results

* `ClassicalLanglands.IsInvariantAlong.of_iso`, `ClassicalLanglands.isInvariantAlong_of_zero`,
  `ClassicalLanglands.IsInvariantAlong.biprod`.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite DerivedGeometry

namespace DerivedGeometry.DModuleMap

variable {k : Type u} [CommRing k] {X Y : Over (Spec (CommRingCat.of k))} {f : Y ⟶ X}
  {M M' : SheafOfModules.{u} (differentialOperatorSheaf X)}
  {N N' L : SheafOfModules.{u} (differentialOperatorSheaf Y)}

/-- A map over `f` after a morphism of D-modules on the source. -/
def preHom (p : M' ⟶ M) (φ : DModuleMap f M N) : DModuleMap f M' N where
  app U := (φ.app U).comp ((ofHom p).app U)
  app_restrict h m := (congrArg (φ.app _) ((ofHom p).app_restrict h m)).trans (φ.app_restrict h _)
  app_smul U c m := (congrArg (φ.app _) ((ofHom p).app_smul U c m)).trans (φ.app_smul U c _)
  app_derivative U m _ c n h := φ.app_derivative U _ c _ ((ofHom p).app_derivative U m c n h)

/-- A morphism of D-modules on the target after a map over `f`. -/
def postHom (φ : DModuleMap f M N) (q : N ⟶ N') : DModuleMap f M N' where
  app U := ((ofHom q).app _).comp (φ.app U)
  app_restrict h m := (congrArg ((ofHom q).app _) (φ.app_restrict h m)).trans
    ((ofHom q).app_restrict _ _)
  app_smul U c m := (congrArg ((ofHom q).app _) (φ.app_smul U c m)).trans
    ((ofHom q).app_smul _ _ _)
  app_derivative U m _ c n h := (ofHom q).app_derivative _ _ _ _ (φ.app_derivative U m c n h)

theorem operatorSMul_add {U : Y.left.Opens} (v : differentialOperatorsOn Y U)
    (a b : DSections N U) :
    operatorSMul N v (a + b) = operatorSMul N v a + operatorSMul N v b :=
  smul_add (A := N.val.obj (op U))
    (show (differentialOperatorSheaf Y).obj.obj (op U) from v) a b

/-- The sum of two maps over `f`. -/
def add (φ ψ : DModuleMap f M N) : DModuleMap f M N where
  app U := φ.app U + ψ.app U
  app_restrict h m := by
    change φ.app _ _ + ψ.app _ _ = restrictDSection N _ (φ.app _ m + ψ.app _ m)
    rw [map_add, φ.app_restrict, ψ.app_restrict]
  app_smul U c m := by
    change φ.app _ _ + ψ.app _ _ = operatorSMul N _ (φ.app _ m + ψ.app _ m)
    rw [operatorSMul_add, φ.app_smul, ψ.app_smul]
    rfl
  app_derivative U m r a n hm := by
    intro U' h v hv
    have hφ := φ.app_derivative U m a n hm U' h v hv
    have hψ := ψ.app_derivative U m a n hm U' h v hv
    change operatorSMul N v (restrictDSection N h (φ.app U m + ψ.app U m)) = _
    rw [map_add, operatorSMul_add, hφ, hψ, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    change _ = operatorSMul N _ (restrictDSection N h (φ.app U (n i) + ψ.app U (n i)))
    rw [map_add, operatorSMul_add]
    rfl

/-- A universal map stays universal after an isomorphism of its source. -/
theorem IsUniversal.preHom_iso {φ : DModuleMap f M N} (h : φ.IsUniversal) (e : M' ≅ M) :
    (preHom e.hom φ).IsUniversal := by
  intro L φ'
  obtain ⟨g, hg, hu⟩ := h L (preHom e.inv φ')
  have e1 : ∀ (U : X.left.Opens) (m : DSections M' U),
      (e.inv.val.app (op U)).hom ((e.hom.val.app (op U)).hom m) = m := fun U m =>
    congrArg (fun q : M' ⟶ M' => (q.val.app (op U)).hom m) e.hom_inv_id
  have e2 : ∀ (U : X.left.Opens) (m : DSections M U),
      (e.hom.val.app (op U)).hom ((e.inv.val.app (op U)).hom m) = m := fun U m =>
    congrArg (fun q : M ⟶ M => (q.val.app (op U)).hom m) e.inv_hom_id
  refine ⟨g, fun U m => ?_, fun g' hg' => hu g' fun U m => ?_⟩
  · exact (hg U _).trans (congrArg (φ'.app U) (e1 U m))
  · exact (congrArg (fun t => (g'.val.app _).hom (φ.app U t)) (e2 U m).symm).trans (hg' U _)

/-- A universal map stays universal after an isomorphism of its target. -/
theorem IsUniversal.postHom_iso {φ : DModuleMap f M N} (h : φ.IsUniversal) (e : N ≅ N') :
    (postHom φ e.hom).IsUniversal := by
  intro L χ
  obtain ⟨g, hg, hu⟩ := h L χ
  refine ⟨e.inv ≫ g, fun U m => ?_, fun g' hg' => ?_⟩
  · refine Eq.trans ?_ (hg U m)
    exact congr(($(e.hom_inv_id_assoc g)).val.app (op (f.left ⁻¹ᵁ U)) (φ.app U m))
  · rw [← hu (e.hom ≫ g') fun U m => hg' U m, e.inv_hom_id_assoc]

/-- Sections of a biproduct are sums of sections of the two modules. -/
theorem biprod_section_eq [HasBinaryBiproduct M M'] (U : X.left.Opens)
    (m : DSections (M ⊞ M') U) :
    ((biprod.inl : M ⟶ M ⊞ M').val.app (op U)).hom
        (((biprod.fst : M ⊞ M' ⟶ M).val.app (op U)).hom m) +
      ((biprod.inr : M' ⟶ M ⊞ M').val.app (op U)).hom
        (((biprod.snd : M ⊞ M' ⟶ M').val.app (op U)).hom m) = m :=
  congrArg (fun q : M ⊞ M' ⟶ M ⊞ M' => (q.val.app (op U)).hom m) biprod.total

/-- The biproduct of two universal maps is universal. -/
theorem IsUniversal.biprod [HasBinaryBiproduct M M'] [HasBinaryBiproduct N N']
    {φ : DModuleMap f M N} {ψ : DModuleMap f M' N'} (hφ : φ.IsUniversal) (hψ : ψ.IsUniversal) :
    (add (preHom (biprod.fst : M ⊞ M' ⟶ M) (postHom φ (biprod.inl : N ⟶ N ⊞ N')))
      (preHom (biprod.snd : M ⊞ M' ⟶ M') (postHom ψ biprod.inr))).IsUniversal := by
  intro L χ
  obtain ⟨g, hg, hgu⟩ := hφ L (preHom biprod.inl χ)
  obtain ⟨g', hg', hgu'⟩ := hψ L (preHom biprod.inr χ)
  have key : ∀ {A B D : SheafOfModules.{u} (differentialOperatorSheaf X)} (p : A ⟶ B) (q : B ⟶ D)
      (U : X.left.Opens) (m : DSections A U),
      (q.val.app (op U)).hom ((p.val.app (op U)).hom m) = ((p ≫ q).val.app (op U)).hom m :=
    fun _ _ _ _ => rfl
  refine ⟨biprod.desc g g', fun U m => ?_, fun d hd => biprod.hom_ext' _ _ ?_ ?_⟩
  · set m₁ := ((biprod.fst : M ⊞ M' ⟶ M).val.app (op U)).hom m
    set m₂ := ((biprod.snd : M ⊞ M' ⟶ M').val.app (op U)).hom m
    have h₁ : ((biprod.desc g g').val.app _).hom
        (((biprod.inl : N ⟶ N ⊞ N').val.app _).hom (φ.app U m₁)) =
        (g.val.app _).hom (φ.app U m₁) :=
      congrArg (fun q : N ⟶ L => (q.val.app (op (f.left ⁻¹ᵁ U))).hom (φ.app U m₁))
        (biprod.inl_desc g g')
    have h₂ : ((biprod.desc g g').val.app _).hom
        (((biprod.inr : N' ⟶ N ⊞ N').val.app _).hom (ψ.app U m₂)) =
        (g'.val.app _).hom (ψ.app U m₂) :=
      congrArg (fun q : N' ⟶ L => (q.val.app (op (f.left ⁻¹ᵁ U))).hom (ψ.app U m₂))
        (biprod.inr_desc g g')
    refine ((map_add ((biprod.desc g g').val.app _).hom _ _).trans
      (congrArg₂ (· + ·) (h₁.trans (hg U m₁)) (h₂.trans (hg' U m₂)))).trans ?_
    exact (map_add (χ.app U) _ _).symm.trans (congrArg (χ.app U) (biprod_section_eq U m))
  · rw [biprod.inl_desc]
    refine hgu _ fun U m => ?_
    refine Eq.trans ?_ (hd U _)
    refine congrArg (d.val.app _).hom ?_
    have hf : ((biprod.fst : M ⊞ M' ⟶ M).val.app (op U)).hom
        (((biprod.inl : M ⟶ M ⊞ M').val.app (op U)).hom m) = m :=
      congrArg (fun q : M ⟶ M => (q.val.app (op U)).hom m) biprod.inl_fst
    have hs : ((biprod.snd : M ⊞ M' ⟶ M').val.app (op U)).hom
        (((biprod.inl : M ⟶ M ⊞ M').val.app (op U)).hom m) = 0 :=
      congrArg (fun q : M ⟶ M' => (q.val.app (op U)).hom m) biprod.inl_snd
    change ((biprod.inl : N ⟶ N ⊞ N').val.app _).hom (φ.app U m) =
      ((biprod.inl : N ⟶ N ⊞ N').val.app _).hom (φ.app U _) +
        ((biprod.inr : N' ⟶ N ⊞ N').val.app _).hom (ψ.app U _)
    erw [hf, hs]
    simp
  · rw [biprod.inr_desc]
    refine hgu' _ fun U m => ?_
    refine Eq.trans ?_ (hd U _)
    refine congrArg (d.val.app _).hom ?_
    have hf : ((biprod.fst : M ⊞ M' ⟶ M).val.app (op U)).hom
        (((biprod.inr : M' ⟶ M ⊞ M').val.app (op U)).hom m) = 0 :=
      congrArg (fun q : M' ⟶ M => (q.val.app (op U)).hom m) biprod.inr_fst
    have hs : ((biprod.snd : M ⊞ M' ⟶ M').val.app (op U)).hom
        (((biprod.inr : M' ⟶ M ⊞ M').val.app (op U)).hom m) = m :=
      congrArg (fun q : M' ⟶ M' => (q.val.app (op U)).hom m) biprod.inr_snd
    change ((biprod.inr : N' ⟶ N ⊞ N').val.app _).hom (ψ.app U m) =
      ((biprod.inl : N ⟶ N ⊞ N').val.app _).hom (φ.app U _) +
        ((biprod.inr : N' ⟶ N ⊞ N').val.app _).hom (ψ.app U _)
    erw [hf, hs]
    simp

/-- Between zero modules there is a map over every map of schemes, and it is universal. -/
theorem exists_isUniversal_of_isZero (f : Y ⟶ X) (hM : IsZero M) (hN : IsZero N) :
    ∃ φ : DModuleMap f M N, φ.IsUniversal := by
  have hz : ∀ (U : X.left.Opens) (m : DSections M U), m = 0 := fun U m =>
    congrArg (fun g : M ⟶ M => (g.val.app (op U)).hom m) (hM.eq_of_src (𝟙 M) 0)
  have hz' : ∀ (U : Y.left.Opens) (m : DSections N U), m = 0 := fun U m =>
    congrArg (fun g : N ⟶ N => (g.val.app (op U)).hom m) (hN.eq_of_src (𝟙 N) 0)
  refine ⟨{ app := fun _ => 0
            app_restrict := fun _ _ => (map_zero _).symm
            app_smul := fun _ _ _ => (hz' _ _).symm
            app_derivative := fun U m _ _ _ _ U' h v _ => (hz' _ _).trans (hz' _ _).symm },
    fun L φ' => ⟨0, fun U m => ?_, fun g _ => hN.eq_of_src _ _⟩⟩
  rw [hz U m, map_zero, map_zero, map_zero]

end DerivedGeometry.DModuleMap

namespace ClassicalLanglands

variable {k : Type u} [CommRing k] {X Z : Over (Spec (CommRingCat.of k))} {a p : Z ⟶ X}
  {M M' : SheafOfModules.{u} (differentialOperatorSheaf X)}

/-- Invariance along two maps passes to isomorphic modules. -/
theorem IsInvariantAlong.of_iso (e : M ≅ M') (h : IsInvariantAlong a p M) :
    IsInvariantAlong a p M' := by
  obtain ⟨N, φ, ψ, hφ, hψ⟩ := h
  exact ⟨N, _, _, hφ.preHom_iso e.symm, hψ.preHom_iso e.symm⟩

/-- A zero module is invariant along any two maps. -/
theorem isInvariantAlong_of_zero (a p : Z ⟶ X) (hM : IsZero M) : IsInvariantAlong a p M := by
  obtain ⟨N, hN⟩ : ∃ N : SheafOfModules.{u} (differentialOperatorSheaf Z), IsZero N :=
    HasZeroObject.zero
  obtain ⟨φ, hφ⟩ := DModuleMap.exists_isUniversal_of_isZero a hM hN
  obtain ⟨ψ, hψ⟩ := DModuleMap.exists_isUniversal_of_isZero p hM hN
  exact ⟨N, φ, ψ, hφ, hψ⟩

/-- Biproducts of invariant modules are invariant. -/
theorem IsInvariantAlong.biprod [HasBinaryBiproduct M M'] (h : IsInvariantAlong a p M)
    (h' : IsInvariantAlong a p M') : IsInvariantAlong a p (M ⊞ M') := by
  obtain ⟨N, φ, ψ, hφ, hψ⟩ := h
  obtain ⟨N', φ', ψ', hφ', hψ'⟩ := h'
  have : HasBinaryBiproduct N N' := HasBinaryBiproducts.has_binary_biproduct N N'
  exact ⟨N ⊞ N', _, _, hφ.biprod hφ', hψ.biprod hψ'⟩

end ClassicalLanglands

end
