import Canon.ClassicalLanglands.DModule.Linear
import Canon.Lemmas.ClassicalLanglands.DModule.Connection
import Canon.Lemmas.ClassicalLanglands.DModule.ConnectionSchur
import Canon.Lemmas.ClassicalLanglands.DModule.SimpleOnCover
import Canon.Lemmas.ClassicalLanglands.DModule.SimpleRestriction
import Canon.Lemmas.ClassicalLanglands.SixOperations.OpenComponents
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Endomorphisms of simple connections

On an irreducible smooth scheme over an algebraically closed field of characteristic zero the
sections of an integrable connection restrict injectively to non-empty opens, and the
endomorphisms of a simple one over any non-empty open are the constants. So restriction is
bijective on endomorphisms, and the restriction is still simple.

## Main results

* `ClassicalLanglands.irreducibleSpace_of_smooth`: connected smooth schemes are irreducible.
* `ClassicalLanglands.IsIntegrableConnection.restrictModule_injective`.
* `ClassicalLanglands.exists_eq_smul_id_of_isSimpleDModule`, `ClassicalLanglands.bijective_smul_id_of_isSimpleDModule`: endomorphisms of a simple connection are constants.
* `ClassicalLanglands.bijective_over_map_end`: restriction of endomorphisms is bijective.
* `ClassicalLanglands.epi_of_mono_over`: the restriction to an open is simple.
-/

universe u

noncomputable section

namespace ClassicalLanglands

open AlgebraicGeometry CategoryTheory DerivedGeometry Opposite TopologicalSpace

attribute [local instance] sectionsAlgebra operatorsRing

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  {L : SheafOfModules.{u} (differentialOperatorSheaf X)}

/-- A connected smooth scheme over a field is irreducible. -/
theorem irreducibleSpace_of_smooth [ConnectedSpace X.left] : IrreducibleSpace X.left := by
  obtain ⟨x⟩ := (inferInstance : Nonempty X.left)
  have hclopen : IsClopen (irreducibleComponent x) :=
    ⟨isClosed_irreducibleComponent, Scheme.isOpen_of_mem_irreducibleComponents_of_smooth X.hom
      (irreducibleComponent_mem_irreducibleComponents x)⟩
  refine (irreducibleSpace_def _).2 ?_
  show IsIrreducible Set.univ
  rw [← hclopen.eq_univ ⟨x, mem_irreducibleComponent⟩]
  exact isIrreducible_irreducibleComponent

/-- An irreducible smooth scheme over a field is integral. -/
theorem isIntegral_of_smooth [IrreducibleSpace X.left] : IsIntegral X.left :=
  have := Scheme.isDomain_stalk_of_smooth X.hom
  have : IsReduced X.left := isReduced_of_isReduced_stalk X.left
  isIntegral_of_irreducibleSpace_of_isReduced X.left

omit [Smooth X.hom] in
/-- A simple D-module has non-zero sections on some affine open. -/
theorem exists_nontrivial_sectionsModule (hL : IsSimpleDModule L) :
    ∃ U : X.left.Opens, IsAffineOpen U ∧ Nontrivial (sectionsModule X L U) := by
  obtain ⟨hqc, hsimple⟩ := hL
  by_contra! h
  refine id_nonzero (⟨L, hqc⟩ : DModule X) (ObjectProperty.hom_ext _ ?_)
  ext ⟨V⟩ m
  refine (SheafOfModules.abSheaf L).eq_of_locally_eq'
    (fun U : {U : X.left.Opens // IsAffineOpen U ∧ U ≤ V} => U.1) V (fun U => homOfLE U.2.2)
    (fun x hx => ?_) _ _ fun U => ?_
  · obtain ⟨U, hU, hxU, hUV⟩ :=
      Opens.isBasis_iff_nbhd.1 X.left.isBasis_affineOpens (U := V) hx
    exact Opens.mem_iSup.2 ⟨⟨U, hU, hUV⟩, hxU⟩
  · exact @Subsingleton.elim (sectionsModule X L U.1) (h U.1 U.2.1) _ _

/-- An open subset of a smooth scheme meets every affine open in a quasi-compact set. -/
theorem isCompact_inf_of_smooth {A : X.left.Opens} (hA : IsAffineOpen A) (W : X.left.Opens) :
    IsCompact ((A ⊓ W : X.left.Opens) : Set X.left) := by
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : IsNoetherianRing Γ(X.left, A) := IsLocallyNoetherian.component_noetherian ⟨A, hA⟩
  have := noetherianSpace_of_isAffineOpen A hA
  rw [Opens.coe_inf, ← Subtype.image_preimage_coe]
  exact (@NoetherianSpace.isCompact _ _ this _).image continuous_subtype_val

variable [CharZero k]

omit [CharZero k] in
/-- The sections of an integrable connection on an affine open of an irreducible smooth scheme
restrict injectively to non-empty opens. -/
theorem IsIntegrableConnection.restrictModule_injective [IrreducibleSpace X.left]
    (hL : IsIntegrableConnection L) {U V : X.left.Opens} (hU : IsAffineOpen U) (h : V ≤ U)
    (hV : (V : Set X.left).Nonempty) : Function.Injective (restrictModule X L h) := by
  have := isIntegral_of_smooth (X := X)
  obtain ⟨x, hx⟩ := hV
  obtain ⟨g, hg, hxg⟩ := hU.exists_basicOpen_le (V := V) ⟨x, hx⟩ (h hx)
  have : Nonempty U := ⟨⟨x, h hx⟩⟩
  have : Module.Projective Γ(X.left, U) Γ((forgetAction X).obj L, U) :=
    Scheme.Modules.IsVectorBundle.projective hL hU
  have : ((forgetAction X).obj L).IsQuasicoherent := hL.isQuasicoherentDModule
  have hg0 : g ≠ 0 := fun h0 => by
    rw [h0, Scheme.basicOpen_zero] at hxg
    exact hxg
  refine (injective_iff_map_eq_zero _).2 fun m hm => ?_
  obtain ⟨n, hn⟩ := (Scheme.Modules.isLocalizingOn_of_isAffineOpen
    (M := (forgetAction X).obj L) hU).exists_torsion g m (by
      change restrictModule X L (X.left.basicOpen_le g) m = 0
      rw [← restrictModule_restrictModule h hg, hm, map_zero])
  exact (smul_eq_zero.1 hn).resolve_left (pow_ne_zero _ hg0)

omit [CharZero k] in
/-- A simple integrable connection on an irreducible smooth scheme has non-zero sections on every
non-empty affine open. -/
theorem nontrivial_sectionsModule [IrreducibleSpace X.left] (hL : IsSimpleDModule L)
    (hLc : IsIntegrableConnection L) {U : X.left.Opens} (hU : IsAffineOpen U)
    (hne : (U : Set X.left).Nonempty) : Nontrivial (sectionsModule X L U) := by
  obtain ⟨U₀, hU₀, h₀⟩ := exists_nontrivial_sectionsModule hL
  have hU₀ne : (U₀ : Set X.left).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro he
    obtain ⟨a, b, hab⟩ := h₀
    exact hab ((SheafOfModules.abSheaf L).eq_of_locally_eq' (fun i : Empty => i.elim) U₀
      (fun i => i.elim) (fun x hx => by rw [← SetLike.mem_coe, he] at hx; exact hx.elim) a b fun i => i.elim)
  by_contra hs
  rw [not_nontrivial_iff_subsingleton] at hs
  have := subsingleton_sectionsModule_of_le hLc.isQuasicoherentDModule hU
    (inf_le_left : U ⊓ U₀ ≤ U)
  exact not_subsingleton _ (hLc.restrictModule_injective hU₀ (inf_le_right : U ⊓ U₀ ≤ U₀)
    (nonempty_preirreducible_inter U.2 U₀.2 hne hU₀ne)).subsingleton

variable [IsAlgClosed k]

/-- Over each affine open inside it, an endomorphism of a simple connection over an open is a
constant. -/
theorem exists_constantOperator_smul_eq_of_isAffineOpen [IrreducibleSpace X.left]
    (hL : IsSimpleDModule L) (hLc : IsIntegrableConnection L) {W : X.left.Opens}
    (φ : L.over W ⟶ L.over W) {U : X.left.Opens} (hU : IsAffineOpen U) (hUW : U ≤ W)
    (hne : (U : Set X.left).Nonempty) : ∃ c : k, ∀ m : sectionsModule X L U,
      SheafOfModules.overApp φ hUW m = constantOperator X (op U) c • m := by
  have := nontrivial_sectionsModule hL hLc hU hne
  have := hL.isSimpleModule_sectionsModule hU fun A hA => isCompact_inf_of_smooth hA U
  have := finiteType_sections (X := X) hU
  let : Module Γ(X.left, U) (sectionsModule X L U) :=
    inferInstanceAs (Module Γ(X.left, U) Γ((forgetAction X).obj L, U))
  have : Module.Finite Γ(X.left, U) (sectionsModule X L U) :=
    Scheme.Modules.IsVectorBundle.moduleFinite hLc hU
  have hk (c : k) : mulOn X U (algebraMap k Γ(X.left, U) c) = constantOperator X (op U) c :=
    Subtype.ext (funext fun V => LinearMap.ext fun a => by
      change restrictSections X V.2 (algebraMap k Γ(X.left, U) c) * a = c • a
      rw [AlgHom.commutes, ← Algebra.smul_def])
  let ψ : sectionsModule X L U →ₗ[differentialOperatorsOn X U] sectionsModule X L U :=
    { toFun := SheafOfModules.overApp φ hUW
      map_add' := SheafOfModules.overApp_add φ hUW
      map_smul' := SheafOfModules.overApp_smul φ hUW }
  obtain ⟨c, hc⟩ := exists_smul_eq_of_isSimpleModule (k := k) (mulOn X U) (fun _ _ => rfl)
    (fun c Q => (hk c).symm ▸ constantOperator_comm (op U) c Q) ψ
  exact ⟨c, fun m => (hc m).trans (congrArg (fun P : differentialOperatorsOn X U => P • m) (hk c))⟩

omit [Smooth X.hom] [CharZero k] [IsAlgClosed k] in
/-- The restriction of a constant multiple of a section is the multiple of the restriction. -/
theorem restrictModule_constantOperator_smul {U V : X.left.Opens} (h : V ≤ U) (c : k)
    (m : sectionsModule X L U) :
    restrictModule X L h (constantOperator X (op U) c • m) =
      constantOperator X (op V) c • restrictModule X L h m :=
  (restrictModule_smul X L h _ m).trans (congrArg
    (fun P : differentialOperatorsOn X V => P • restrictModule X L h m)
    (map_constantOperator (homOfLE h).op c))

omit [CharZero k] [IsAlgClosed k] in
/-- The constant of an affine open is that of each smaller one. -/
theorem constantOperator_smul_unique [IrreducibleSpace X.left] (hL : IsSimpleDModule L)
    (hLc : IsIntegrableConnection L) {W : X.left.Opens} (φ : L.over W ⟶ L.over W)
    {U V : X.left.Opens} (hUW : U ≤ W) (hVU : V ≤ U) (hU : IsAffineOpen U)
    (hne : (V : Set X.left).Nonempty) {c d : k}
    (hc : ∀ m : sectionsModule X L U,
      SheafOfModules.overApp φ hUW m = constantOperator X (op U) c • m)
    (hd : ∀ m : sectionsModule X L V,
      SheafOfModules.overApp φ (hVU.trans hUW) m = constantOperator X (op V) d • m) : c = d := by
  have := nontrivial_sectionsModule hL hLc hU (hne.mono hVU)
  obtain ⟨m, hm⟩ := exists_ne (0 : sectionsModule X L U)
  have e : constantOperator X (op V) c • restrictModule X L hVU m =
      constantOperator X (op V) d • restrictModule X L hVU m := by
    rw [← hd, ← restrictModule_constantOperator_smul, ← hc]
    exact SheafOfModules.overApp_map φ hUW (hVU.trans hUW) hVU m
  have hne' : restrictModule X L hVU m ≠ 0 :=
    fun h0 => hm (hLc.restrictModule_injective hU hVU hne (h0.trans (map_zero _).symm))
  by_contra hcd
  refine hne' ?_
  have h : constantOperator X (op V) (c - d) • restrictModule X L hVU m = 0 := by
    rw [map_sub]
    exact (sub_smul _ _ _).trans (sub_eq_zero.2 e)
  have h' := congrArg (constantOperator X (op V) (c - d)⁻¹ • ·) h
  simpa only [smul_zero, ← mul_smul, ← map_mul, inv_mul_cancel₀ (sub_ne_zero.2 hcd), map_one,
    one_smul] using h'

/-- **Endomorphisms of a simple connection over an open are constants.** -/
theorem exists_constantOperator_smul_eq [IrreducibleSpace X.left] (hL : IsSimpleDModule L)
    (hLc : IsIntegrableConnection L) {W : X.left.Opens} (φ : L.over W ⟶ L.over W) :
    ∃ c : k, ∀ (V : X.left.Opens) (hV : V ≤ W) (m : sectionsModule X L V),
      SheafOfModules.overApp φ hV m = constantOperator X (op V) c • m := by
  -- the constant of one non-empty affine open
  obtain ⟨c, hc⟩ : ∃ c : k, ∀ (U : X.left.Opens) (_ : IsAffineOpen U) (hUW : U ≤ W)
      (m : sectionsModule X L U),
      SheafOfModules.overApp φ hUW m = constantOperator X (op U) c • m := by
    by_cases hW : (W : Set X.left).Nonempty
    · obtain ⟨x, hx⟩ := hW
      obtain ⟨U₀, hU₀, hxU₀, hU₀W⟩ :=
        Opens.isBasis_iff_nbhd.1 X.left.isBasis_affineOpens (U := W) hx
      obtain ⟨c, hc⟩ :=
        exists_constantOperator_smul_eq_of_isAffineOpen hL hLc φ hU₀ hU₀W ⟨x, hxU₀⟩
      refine ⟨c, fun U hU hUW m => ?_⟩
      by_cases hne : (U : Set X.left).Nonempty
      · obtain ⟨y, hyU, hy₀⟩ := nonempty_preirreducible_inter U.2 U₀.2 hne ⟨x, hxU₀⟩
        obtain ⟨V, hV, hyV, hVle⟩ :=
          Opens.isBasis_iff_nbhd.1 X.left.isBasis_affineOpens (U := U ⊓ U₀) ⟨hyU, hy₀⟩
        obtain ⟨d, hd⟩ := exists_constantOperator_smul_eq_of_isAffineOpen hL hLc φ hU hUW hne
        obtain ⟨e, he⟩ := exists_constantOperator_smul_eq_of_isAffineOpen hL hLc φ hV
          ((hVle.trans inf_le_left).trans hUW) ⟨y, hyV⟩
        obtain rfl : d = e := constantOperator_smul_unique hL hLc φ hUW
          (hVle.trans inf_le_left) hU ⟨y, hyV⟩ hd he
        obtain rfl : c = d := constantOperator_smul_unique hL hLc φ hU₀W
          (hVle.trans inf_le_right) hU₀ ⟨y, hyV⟩ hc he
        exact hd m
      · exact ((SheafOfModules.abSheaf L).eq_of_locally_eq' (fun i : Empty => i.elim) U
          (fun i => i.elim) (fun y hy => (hne ⟨y, hy⟩).elim) _ _ fun i => i.elim)
    · refine ⟨0, fun U hU hUW m => ?_⟩
      exact ((SheafOfModules.abSheaf L).eq_of_locally_eq' (fun i : Empty => i.elim) U
        (fun i => i.elim) (fun y hy => (hW ⟨y, hUW hy⟩).elim) _ _ fun i => i.elim)
  refine ⟨c, fun V hV m => ?_⟩
  refine (SheafOfModules.abSheaf L).eq_of_locally_eq'
    (fun U : {U : X.left.Opens // IsAffineOpen U ∧ U ≤ V} => U.1) V (fun U => homOfLE U.2.2)
    (fun x hx => ?_) _ _ fun U => ?_
  · obtain ⟨U, hU, hxU, hUV⟩ :=
      Opens.isBasis_iff_nbhd.1 X.left.isBasis_affineOpens (U := V) hx
    exact Opens.mem_iSup.2 ⟨⟨U, hU, hUV⟩, hxU⟩
  · change restrictModule X L U.2.2 _ = restrictModule X L U.2.2 _
    rw [restrictModule_constantOperator_smul, ← hc U.1 U.2.1 (U.2.2.trans hV)]
    exact SheafOfModules.overApp_map φ hV (U.2.2.trans hV) U.2.2 m

/-- **The endomorphisms of a simple connection on an irreducible smooth scheme are the
constants.** -/
theorem exists_eq_smul_id_of_isSimpleDModule [IrreducibleSpace X.left] (hL : IsSimpleDModule L)
    (hLc : IsIntegrableConnection L) (φ : L ⟶ L) : ∃ c : k, φ = c • 𝟙 L := by
  obtain ⟨c, hc⟩ := exists_constantOperator_smul_eq hL hLc
    ((SheafOfModules.overFunctor _ (⊤ : X.left.Opens)).map φ)
  refine ⟨c, ?_⟩
  ext ⟨V⟩ m
  exact hc V le_top m

/-- The endomorphisms of a simple connection on an irreducible smooth scheme are the field of
constants. -/
theorem bijective_smul_id_of_isSimpleDModule [IrreducibleSpace X.left] (hL : IsSimpleDModule L)
    (hLc : IsIntegrableConnection L) : Function.Bijective fun c : k => c • 𝟙 L := by
  refine ⟨fun c d h => smul_left_injective k (fun h0 => ?_) h,
    fun φ => (exists_eq_smul_id_of_isSimpleDModule hL hLc φ).imp fun c hc => hc.symm⟩
  obtain ⟨hqc, hsimple⟩ := hL
  exact id_nonzero (⟨L, hqc⟩ : DModule X) (ObjectProperty.hom_ext _ h0)

/-- **Restriction to a non-empty open is bijective on the endomorphisms of a simple
connection.** -/
theorem bijective_over_map_end [IrreducibleSpace X.left] (hL : IsSimpleDModule L)
    (hLc : IsIntegrableConnection L) {W : X.left.Opens} (hW : (W : Set X.left).Nonempty) :
    Function.Bijective fun φ : L ⟶ L => (SheafOfModules.overFunctor _ W).map φ := by
  refine ⟨fun φ φ' h => ?_, fun ψ => ?_⟩
  · obtain ⟨c, rfl⟩ := exists_eq_smul_id_of_isSimpleDModule hL hLc φ
    obtain ⟨d, rfl⟩ := exists_eq_smul_id_of_isSimpleDModule hL hLc φ'
    obtain ⟨x, hx⟩ := hW
    obtain ⟨U, hU, hxU, hUW⟩ :=
      Opens.isBasis_iff_nbhd.1 X.left.isBasis_affineOpens (U := W) hx
    have h' (m : sectionsModule X L U) :
        constantOperator X (op U) c • m = constantOperator X (op U) d • m :=
      congr(($h).val.app (op (Over.mk (homOfLE hUW))) m)
    obtain rfl : c = d := constantOperator_smul_unique hL hLc
      ((SheafOfModules.overFunctor _ W).map (c • 𝟙 L)) hUW le_rfl hU ⟨x, hxU⟩
      (fun m => rfl) h'
    rfl
  · obtain ⟨c, hc⟩ := exists_constantOperator_smul_eq hL hLc ψ
    refine ⟨c • 𝟙 L, ?_⟩
    ext ⟨V⟩ m
    exact (hc V.left (leOfHom V.hom) m).symm

omit [CharZero k] [IsAlgClosed k] in
/-- The restriction of a simple D-module to an open is simple: a non-zero monomorphism over the
open into it from a quasi-coherent module is an epimorphism. -/
theorem epi_of_mono_over (hL : IsSimpleDModule L) {K : SheafOfModules.{u}
    (differentialOperatorSheaf X)} (hK : isQuasicoherentDModule X K) {W : X.left.Opens}
    (s : K.over W ⟶ L.over W) [Mono s] (hs : s ≠ 0) : Epi s :=
  epi_of_mono_over_of_isSimple (fun _ hA => isCompact_inf_of_smooth hA W) s hK hL hs

end ClassicalLanglands
