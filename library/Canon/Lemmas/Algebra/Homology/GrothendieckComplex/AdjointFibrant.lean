import Canon.Lemmas.Algebra.Homology.GrothendieckComplex.Fibrant
import Mathlib.Algebra.Homology.DerivedCategory.KInjective
import Mathlib.CategoryTheory.Adjunction.Additive

/-!
# Right adjoints on fibrant complexes

A right adjoint of a functor of cochain complexes that preserves monomorphisms sends contractible
complexes of injective objects to acyclic ones. So it respects homotopies of maps into K-injective
complexes of injective objects, and quasi-isomorphisms between such complexes.

## Main results

* `CochainComplex.exists_extension_of_homotopy_zero`: contractible complexes of injective objects
  are injective for monomorphisms.
* `CochainComplex.quasiIso_map_rightAdjoint`: quasi-isomorphisms between fibrant complexes are
  preserved.
-/

noncomputable section

universe w v v' u u'

open CategoryTheory Limits MorphismProperty ZeroObject

namespace CochainComplex

variable {A : Type u} [Category.{v} A] [Abelian A] {B : Type u'} [Category.{v'} B] [Abelian B]

/-- A contractible complex of injective objects has the extension property for
monomorphisms. -/
theorem exists_extension_of_homotopy_zero {I : CochainComplex B ℤ} (h : Homotopy (𝟙 I) 0)
    (hI : ∀ n, Injective (I.X n)) {X Y : CochainComplex B ℤ} (i : X ⟶ Y) [Mono i] (a : X ⟶ I) :
    ∃ b : Y ⟶ I, i ≫ b = a := by
  have hid : Homotopy.nullHomotopicMap h.hom = 𝟙 I := HomologicalComplex.hom_ext _ _ fun n => by
    rw [h.comm n, HomologicalComplex.zero_f_apply, add_zero]
    rfl
  refine ⟨Homotopy.nullHomotopicMap fun p q =>
    @Injective.factorThru _ _ (I.X q) (X.X p) (Y.X p) (hI q) (a.f p ≫ h.hom p q) (i.f p) _, ?_⟩
  rw [Homotopy.comp_nullHomotopicMap]
  conv_rhs => rw [← Category.comp_id a, ← hid, Homotopy.comp_nullHomotopicMap]
  congr 1
  funext p q
  exact @Injective.comp_factorThru _ _ (I.X q) (X.X p) (Y.X p) (hI q) _ (i.f p) _

open HomComplex mappingCone in
/-- A complex with the extension property for monomorphisms is acyclic. -/
theorem acyclic_of_extension {M : CochainComplex A ℤ}
    (h : ∀ ⦃X Y : CochainComplex A ℤ⦄ (i : X ⟶ Y) [Mono i] (a : X ⟶ M), ∃ b, i ≫ b = a) :
    M.Acyclic := by
  have hm : Mono (inr (𝟙 M)) := HomologicalComplex.mono_of_mono_f _ fun n ↦
    ⟨fun x y hxy ↦ by simpa using hxy =≫ (snd (𝟙 M)).v n n (add_zero n)⟩
  obtain ⟨b, hb⟩ := h (inr (𝟙 M)) (𝟙 M)
  intro n
  have hzero := acyclic_mappingCone_id M n
  rw [HomologicalComplex.exactAt_iff_isZero_homology] at hzero ⊢
  rw [IsZero.iff_id_eq_zero, ← HomologicalComplex.homologyMap_id, ← hb,
    HomologicalComplex.homologyMap_comp, hzero.eq_of_tgt (HomologicalComplex.homologyMap _ _) 0,
    zero_comp]

open HomComplex mappingCone in
/-- A null-homotopic map factors through the cone of an identity. -/
theorem exists_desc_of_homotopy_zero {K J : CochainComplex B ℤ} {φ : K ⟶ J}
    (h : Homotopy φ 0) : ∃ p : mappingCone (𝟙 K) ⟶ J, inr (𝟙 K) ≫ p = φ :=
  ⟨desc (𝟙 K) (Cochain.ofHomotopy h) φ (by simp), inr_desc _ _ _ _⟩

variable {l : CochainComplex A ℤ ⥤ CochainComplex B ℤ} {r : CochainComplex B ℤ ⥤ CochainComplex A ℤ}
  (adj : l ⊣ r) [l.PreservesMonomorphisms]

include adj in
/-- The right adjoint sends contractible complexes of injective objects to acyclic ones. -/
theorem acyclic_map_rightAdjoint {I : CochainComplex B ℤ} (h : Homotopy (𝟙 I) 0)
    (hI : ∀ n, Injective (I.X n)) : (r.obj I).Acyclic :=
  acyclic_of_extension fun X Y i _ a => by
    obtain ⟨b, hb⟩ := exists_extension_of_homotopy_zero h hI (l.map i)
      ((adj.homEquiv X I).symm a)
    refine ⟨adj.homEquiv Y I b, ?_⟩
    rw [← adj.homEquiv_naturality_left, hb, Equiv.apply_symm_apply]

variable [IsGrothendieckAbelian.{w} B] [HasDerivedCategory A]

include adj in
/-- The right adjoint respects homotopies of maps into fibrant complexes. -/
theorem Q_map_rightAdjoint_eq {K J : CochainComplex B ℤ} [J.IsKInjective]
    (hJ : ∀ n, Injective (J.X n)) {f g : K ⟶ J} (h : Homotopy f g) :
    DerivedCategory.Q.map (r.map f) = DerivedCategory.Q.map (r.map g) := by
  have : r.IsRightAdjoint := adj.isRightAdjoint
  have : r.Additive := Functor.additive_of_preserves_binary_products r
  obtain ⟨p, hp⟩ := exists_desc_of_homotopy_zero (Homotopy.equivSubZero h)
  obtain ⟨R, η, hR⟩ := exists_functorial_kInjective_resolution.{w} B
  obtain ⟨hm, hq, hK, hinj⟩ := hR (mappingCone (𝟙 K))
  have := rlp_of_isKInjective J hJ (η.app (mappingCone (𝟙 K))) ⟨hm, hq⟩
  have sq : CommSq p (η.app (mappingCone (𝟙 K))) (0 : J ⟶ 0) 0 := ⟨by simp⟩
  have hC : (R.obj (mappingCone (𝟙 K))).Acyclic := fun n => by
    rw [← quasiIsoAt_iff_exactAt (η.app (mappingCone (𝟙 K))) n (acyclic_mappingCone_id K n)]
    infer_instance
  obtain ⟨hz⟩ := hK.nonempty_homotopy_zero (𝟙 _) hC
  have : QuasiIso (0 : r.obj (R.obj (mappingCone (𝟙 K))) ⟶ 0) :=
    quasiIso_of_acyclic _ (acyclic_map_rightAdjoint adj hz hinj) fun n =>
      HomologicalComplex.exactAt_iff_isZero_homology _ _ |>.2
        ((HomologicalComplex.homologyFunctor A _ n).map_isZero (isZero_zero _))
  have h0 : IsZero (DerivedCategory.Q.obj (r.obj (R.obj (mappingCone (𝟙 K))))) :=
    (DerivedCategory.Q.map_isZero (isZero_zero _)).of_iso
      (asIso (DerivedCategory.Q.map (0 : r.obj (R.obj (mappingCone (𝟙 K))) ⟶ 0)))
  have e : f - g = (mappingCone.inr (𝟙 K) ≫ η.app (mappingCone (𝟙 K))) ≫ sq.lift := by
    rw [Category.assoc, sq.fac_left, hp]
  rw [← sub_eq_zero, ← Functor.map_sub, ← Functor.map_sub, e, Functor.map_comp, Functor.map_comp]
  exact (congrArg (· ≫ _) (h0.eq_of_tgt _ 0)).trans zero_comp

include adj in
/-- The right adjoint preserves quasi-isomorphisms between fibrant complexes. -/
theorem quasiIso_map_rightAdjoint {I J : CochainComplex B ℤ} [I.IsKInjective] [J.IsKInjective]
    (hI : ∀ n, Injective (I.X n)) (hJ : ∀ n, Injective (J.X n)) (f : I ⟶ J) [QuasiIso f] :
    QuasiIso (r.map f) := by
  obtain ⟨e, rfl⟩ := (CochainComplex.IsKInjective.quasiIso_iff f).1 inferInstance
  rw [← DerivedCategory.isIso_Q_map_iff_quasiIso]
  refine ⟨DerivedCategory.Q.map (r.map e.inv), ?_, ?_⟩
  · rw [← Functor.map_comp, ← r.map_comp, Q_map_rightAdjoint_eq adj hI e.homotopyHomInvId,
      r.map_id, CategoryTheory.Functor.map_id]
  · rw [← Functor.map_comp, ← r.map_comp, Q_map_rightAdjoint_eq adj hJ e.homotopyInvHomId,
      r.map_id, CategoryTheory.Functor.map_id]

end CochainComplex

end
