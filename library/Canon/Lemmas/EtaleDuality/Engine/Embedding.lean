import Canon.Lemmas.EtaleDuality.Engine.Criterion
import Canon.Lemmas.EtaleDuality.Engine.InjectiveRetract
import Canon.Lemmas.EtaleDuality.Stalk

/-!
# Injective étale sheaves and geometric points

Let `X` be a noetherian scheme. Every injective étale sheaf of modules over a finite ring on `X` is
a retract of a coproduct of direct images of sheaves on geometric points. So a property of sheaves
that is stable under retracts and coproducts has only to be checked for these.

## Main results

* `EtaleDuality.exists_mono_unit`: a nonzero sheaf has a nonzero subsheaf that embeds in a
  skyscraper sheaf.
* `EtaleDuality.prop_of_injective`: the principle for properties of injective sheaves.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry Scheme TopologicalSpace

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace EtaleDuality

variable {X : Scheme.{u}} {R : Type u} [Ring R] {F G : Sheaf X.smallEtaleTopology (ModuleCat.{u} R)}

/-- Morphisms of étale schemes are compatible with the projections to the base. -/
theorem hom_left_apply {U V : X.Etale} (f : U ⟶ V) (u : U.left) : V.hom (f.left u) = U.hom u :=
  congr($(MorphismProperty.Over.w f) u)

/-- The germ of a section at a geometric point vanishes if and only if the section vanishes near
its image. -/
theorem toPresheafFiber_eq_zero_iff {Ω : Type u} [Field Ω] [IsSepClosed Ω] {s : Spec (.of Ω) ⟶ X}
    {U : X.Etale} (x : Spec (.of Ω) ⟶ U.left) (hx : x ≫ U.hom = s) (t : F.obj.obj (op U)) :
    (pointSmallEtale s).toPresheafFiber U (Over.homMk x hx) F.obj t = 0 ↔
      x default ∈ vanishingLocus t := by
  rw [← map_zero ((pointSmallEtale s).toPresheafFiber U (Over.homMk x hx) F.obj).hom]
  refine ((pointSmallEtale s).toPresheafFiber_eq_iff' U _ t 0).trans ⟨?_, ?_⟩
  · rintro ⟨W, f, y, hy, h⟩
    let y' : Spec (.of Ω) ⟶ W.left := y.left
    have hy' : y' ≫ f.left = x := congrArg CommaMorphism.left hy
    exact ⟨W, f, h.trans (map_zero _), y' default, by rw [← hy', Hom.comp_apply]⟩
  · rintro ⟨W, f, h, w, hw⟩
    obtain ⟨l, hl, rfl⟩ := exists_fac_of_etale_of_isSepClosed f.left x w hw
    have e : l ≫ W.hom = s := by
      rw [← hx, ← hl, Category.assoc]
      exact congrArg (l ≫ ·) (MorphismProperty.Over.w f).symm
    exact ⟨W, f, Over.homMk l e, Over.OverMorphism.ext hl, h.trans (map_zero _).symm⟩

/-- A section is zero where all its germs over a geometric point vanish. -/
theorem mem_vanishingLocus_of_unit {Ω : Type u} [Field Ω] [IsSepClosed Ω] {s : Spec (.of Ω) ⟶ X}
    {U : X.Etale} {t : F.obj.obj (op U)}
    (ht : ((pointSmallEtale s).skyscraperSheafAdjunction.unit.app F).hom.app (op U) t = 0)
    {u : U.left} (hu : U.hom u = s default) : u ∈ vanishingLocus t := by
  obtain ⟨x, hx, rfl⟩ := exists_fac_of_etale_of_isSepClosed U.hom s u hu
  refine (toPresheafFiber_eq_zero_iff x hx t).1 ?_
  let Φ := pointSmallEtale s
  have e : (Φ.skyscraperSheafAdjunction.unit.app F).hom =
      Φ.skyscraperPresheafHomEquiv (𝟙 (Φ.presheafFiber.obj F.obj)) := by
    rw [← Φ.skyscraperSheafAdjunction.homEquiv_id]
    exact Φ.skyscraperSheafAdjunction_homEquiv_apply_hom (𝟙 _)
  have h := Φ.skyscraperPresheafHomEquiv_app_π (𝟙 (Φ.presheafFiber.obj F.obj)) U (Over.homMk x hx)
  rw [Category.comp_id] at h
  rw [← h, ← e, ModuleCat.comp_apply]
  exact (congrArg _ ht).trans (map_zero _)

/-- Monomorphisms of sheaves preserve vanishing loci. -/
theorem vanishingLocus_app (f : F ⟶ G) [Mono f] {U : X.Etale} (t : F.obj.obj (op U)) :
    vanishingLocus (f.hom.app (op U) t) = vanishingLocus t := by
  refine le_antisymm (fun u ⟨W, g, hg, hu⟩ ↦ ⟨W, g, ?_, hu⟩) fun u ⟨W, g, hg, hu⟩ ↦
    ⟨W, g, by rw [← NatTrans.naturality_apply, hg, map_zero], hu⟩
  rw [← NatTrans.naturality_apply] at hg
  have : Mono (f.hom.app (op W)) := inferInstance
  exact (ModuleCat.mono_iff_injective _).1 this (hg.trans (map_zero _).symm)

/-- If a section vanishes over an open subset of the base, then so do the sections of the sheaf that
it generates. -/
theorem le_vanishingLocus_image {V : X.Etale} {O : X.Opens} {t : F.obj.obj (op V)}
    (ht : V.hom ⁻¹ᵁ O ≤ vanishingLocus t) {U : X.Etale}
    (m : (Limits.image (sectionHom t)).obj.obj (op U)) : U.hom ⁻¹ᵁ O ≤ vanishingLocus m := by
  intro u hu
  have : Sheaf.IsLocallySurjective (factorThruImage (sectionHom t)) :=
    (Sheaf.isLocallySurjective_iff_epi' _ _).2 inferInstance
  obtain ⟨W, f, ⟨a, ha⟩, w, rfl⟩ :=
    (ComplementaryLemmas.mem_smallEtaleTopology_iff _).1 (this.imageSieve_mem m) u
  obtain ⟨Z, g, ⟨z, rfl⟩, h⟩ := exists_map_mem_span a w
  let j := openInclusion Z (Z.hom ⁻¹ᵁ O)
  let φ := (sectionHom t).hom
  have hspan : (freeSheaf R V).obj.map g.op a ∈ LinearMap.ker (φ.app _ ≫ F.obj.map j.op).hom := by
    refine Submodule.span_le.2 ?_ h
    rintro _ ⟨k, rfl⟩
    have e : F.obj.map (j ≫ k).op t = 0 := (map_eq_zero_iff _).2 fun w ↦ ht (by
      change V.hom ((j ≫ k).left w) ∈ O
      rw [hom_left_apply]
      exact w.2)
    change F.obj.map j.op (φ.app _ ((freeSheaf R V).obj.map k.op (freeSection V))) = 0
    rw [NatTrans.naturality_apply, sectionHom_app_freeSection, ← ModuleCat.comp_apply,
      ← F.obj.map_comp, ← op_comp, e]
  have hinj : Mono ((Limits.image.ι (sectionHom t)).hom.app (op (openSubscheme Z (Z.hom ⁻¹ᵁ O)))) :=
    inferInstance
  have hz : z ∈ Z.hom ⁻¹ᵁ O := by
    change Z.hom z ∈ O
    rwa [← hom_left_apply (g ≫ f)]
  refine ⟨_, j ≫ g ≫ f, (ModuleCat.mono_iff_injective _).1 hinj ?_, ⟨z, hz⟩, rfl⟩
  rw [map_zero, op_comp, op_comp, Functor.map_comp, Functor.map_comp, ModuleCat.comp_apply,
    ModuleCat.comp_apply, ← ha, ← NatTrans.naturality_apply (factorThruImage (sectionHom t)).hom,
    NatTrans.naturality_apply (Limits.image.ι (sectionHom t)).hom]
  refine Eq.trans ?_ hspan
  exact congr(F.obj.map j.op ($(Limits.image.fac (sectionHom t)).hom.app _
    ((freeSheaf R V).obj.map g.op a)))

/-- A nonzero sheaf of modules on a noetherian scheme has a nonzero subsheaf that embeds in a
skyscraper sheaf at a geometric point. -/
theorem exists_mono_unit [IsNoetherian X] (hF : ¬ IsZero F) :
    ∃ (Ω : Type u) (_ : Field Ω) (_ : IsSepClosed Ω) (s : Spec (.of Ω) ⟶ X)
      (M : Sheaf X.smallEtaleTopology (ModuleCat.{u} R)) (i : M ⟶ F), ¬ IsZero M ∧ Mono i ∧
        Mono ((pointSmallEtale s).skyscraperSheafAdjunction.unit.app M) := by
  let S : Set X.Opens :=
    {O | ∃ (U : X.Etale) (t : F.obj.obj (op U)), t ≠ 0 ∧ U.hom ⁻¹ᵁ O ≤ vanishingLocus t}
  have hS : S.Nonempty := by
    by_contra h
    refine hF ((IsZero.iff_id_eq_zero F).2 (hom_ext_of_compactSpace fun U _ t ↦ by_contra fun ht ↦
      h ⟨⊥, U, t, ht, ?_⟩))
    simp
  obtain ⟨O, ⟨V, t, ht, htO⟩, hO⟩ := WellFounded.has_min (α := X.Opens) wellFounded_gt S hS
  have hO' {U : X.Etale} {s : F.obj.obj (op U)} {A : X.Opens} (hs : s ≠ 0)
      (h : U.hom ⁻¹ᵁ O ≤ vanishingLocus s) (h' : U.hom ⁻¹ᵁ A ≤ vanishingLocus s) : A ≤ O := by
    by_contra hA
    exact hO (O ⊔ A) ⟨U, s, hs, sup_le h h'⟩ (left_lt_sup.2 hA)
  have hirr : IsIrreducible (O : Set X)ᶜ := by
    refine ⟨?_, fun A B hA hB ⟨a, haO, ha⟩ ⟨b, hbO, hb⟩ ↦ ?_⟩
    · by_contra h
      rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at h
      refine ht (eq_zero_of_forall_mem fun v ↦ htO ?_)
      exact (h ▸ Set.mem_univ _ : V.hom v ∈ (O : Set X))
    · by_contra h
      let j := openInclusion V (V.hom ⁻¹ᵁ ⟨A, hA⟩)
      by_cases ht' : F.obj.map j.op t = 0
      · refine haO (hO' ht htO (A := ⟨A, hA⟩) (fun v hv ↦ ?_) ha)
        exact ⟨_, j, ht', ⟨v, hv⟩, rfl⟩
      · refine hbO (hO' ht' (fun v hv ↦ ?_) (A := ⟨B, hB⟩) (fun v hv ↦ ?_) hb)
        · exact (mem_vanishingLocus_map _).2 (htO hv)
        · refine (mem_vanishingLocus_map _).2 (htO (by_contra fun hv' ↦ h ?_))
          exact ⟨_, hv', v.2, hv⟩
  obtain ⟨Ω, _, _, s, hs⟩ := exists_geometricPoint hirr.genericPoint
  refine ⟨Ω, inferInstance, inferInstance, s, Limits.image (sectionHom t), Limits.image.ι _,
    fun h ↦ ht ?_, inferInstance, Preadditive.mono_of_cancel_zero _ fun {Z} g hg ↦
      hom_ext_of_compactSpace fun U _ z ↦ by_contra fun hz ↦ ?_⟩
  · rw [← sectionHom_app_freeSection t, ← Limits.image.fac (sectionHom t),
      h.eq_of_src (Limits.image.ι (sectionHom t)) 0, comp_zero]
    rfl
  · let m := g.hom.app (op U) z
    have hm : (Limits.image.ι (sectionHom t)).hom.app (op U) m ≠ 0 := fun h ↦ hz <| by
      have : Mono ((Limits.image.ι (sectionHom t)).hom.app (op U)) := inferInstance
      exact (ModuleCat.mono_iff_injective _).1 this (h.trans (map_zero _).symm)
    have hmO := le_vanishingLocus_image htO m
    have := isNoetherian_left U
    obtain ⟨T, hT, hT₁, hT₂, hT'⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible
      (vanishingLocus m).isOpen.isClosed_compl
    let A : X.Opens := ⟨(closure (U.hom '' (vanishingLocus m : Set U.left)ᶜ))ᶜ,
      isClosed_closure.isOpen_compl⟩
    have hA : A ≤ O := hO' hm (by rwa [vanishingLocus_app]) <| by
      rw [vanishingLocus_app]
      exact fun u hu ↦ by_contra fun hu' ↦ hu (subset_closure ⟨u, hu', rfl⟩)
    have hη := hirr.isGenericPoint_genericPoint O.isOpen.isClosed_compl
    have hη' : hirr.genericPoint ∈ closure (U.hom '' (vanishingLocus m : Set U.left)ᶜ) :=
      by_contra fun h ↦ hη.mem (hA h)
    rw [hT', Set.sUnion_eq_biUnion, Set.image_iUnion₂, hT.closure_biUnion] at hη'
    obtain ⟨c, hc, hη'⟩ := Set.mem_iUnion₂.1 hη'
    have hy := (hT₂ c hc).isGenericPoint_genericPoint (hT₁ c hc)
    have hy' := (hy.image U.hom.continuous).specializes hη'
    have hy₁ : (hT₂ c hc).genericPoint ∈ (vanishingLocus m : Set U.left)ᶜ :=
      hT' ▸ Set.mem_sUnion_of_mem hy.mem hc
    have hy₂ := hη.specializes (fun h ↦ hy₁ (hmO h))
    refine hy₁ (mem_vanishingLocus_of_unit (s := s) congr(($hg).hom.app (op U) z) ?_)
    rw [hs]
    exact (hy'.antisymm hy₂).eq

variable {κ : Type u} [CommRing κ]

/-- The left adjoint of an adjunction kills the morphisms that the unit kills. -/
theorem map_eq_zero_iff_comp_unit {C D : Type*} [Category* C] [Category* D] [HasZeroMorphisms C]
    [HasZeroMorphisms D] {L : C ⥤ D} {R : D ⥤ C} [R.PreservesZeroMorphisms] (adj : L ⊣ R) {A B : C}
    (g : A ⟶ B) : L.map g = 0 ↔ g ≫ adj.unit.app B = 0 := by
  rw [← (adj.homEquiv _ _).injective.eq_iff, adj.homEquiv_unit, adj.homEquiv_unit, R.map_zero,
    comp_zero, adj.unit_naturality]

/-- A subsheaf that embeds in a skyscraper sheaf embeds in the direct image of its inverse image. -/
theorem mono_pullPushAdj_unit {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X)
    (M : EtaleSheaf κ X) [Mono ((pointSmallEtale (𝟙 _ ≫ s)).skyscraperSheafAdjunction.unit.app M)] :
    Mono ((EtaleSheaf.pullPushAdj κ s).unit.app M) := by
  refine Preadditive.mono_of_cancel_zero _ fun {Z} g hg ↦ zero_of_comp_mono
    ((pointSmallEtale (𝟙 _ ≫ s)).skyscraperSheafAdjunction.unit.app M)
    ((map_eq_zero_iff_comp_unit _ g).1 ?_)
  rw [← NatIso.naturality_1 (EtaleSheaf.pullStalkIso κ s (𝟙 _)), Functor.comp_map,
    (map_eq_zero_iff_comp_unit (EtaleSheaf.pullPushAdj κ s) g).2 hg, Functor.map_zero, zero_comp,
    comp_zero]

/-- A property of sheaves on a noetherian scheme that is stable under retracts and coproducts holds
for all injective sheaves, if it holds for the direct images of the injective sheaves on geometric
points. -/
theorem prop_of_injective [IsNoetherian X] [Finite κ] {P : ObjectProperty (EtaleSheaf κ X)}
    [P.IsStableUnderRetracts]
    (hP : ∀ {α : Type u} (I : α → EtaleSheaf κ X), (∀ a, Injective (I a)) → (∀ a, P (I a)) →
      P (∐ I))
    (h : ∀ {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X)
      (G : EtaleSheaf κ (Spec (.of Ω))) [Injective G], P ((EtaleSheaf.push κ s).obj G))
    (J : EtaleSheaf κ X) [Injective J] : P J := by
  have h' (K : EtaleSheaf κ X) (hK : ¬ IsZero K) : ∃ (M I : EtaleSheaf κ X) (i : M ⟶ K) (j : M ⟶ I),
      ¬ IsZero M ∧ Mono i ∧ Mono j ∧ Injective I ∧ P I := by
    obtain ⟨Ω, _, _, s, M, i, hM, _, hs⟩ := exists_mono_unit hK
    rw [← Category.id_comp s] at hs
    have := mono_pullPushAdj_unit s M
    have := IsGrothendieckAbelian.enoughInjectives.{u} (C := EtaleSheaf κ (Spec (.of Ω)))
    exact ⟨M, _, i, (EtaleSheaf.pullPushAdj κ s).unit.app M ≫ (EtaleSheaf.push κ s).map
      (Injective.ι _), hM, inferInstance, inferInstance, inferInstance, h s _⟩
  obtain ⟨α, I, hI, ⟨r⟩⟩ := exists_retract_sigma h'
    (fun I hI ↦ injective_sigma isSeparating_isNoetherianObject I hI) J
  exact P.prop_of_retract r (hP I (fun a ↦ (hI a).1) fun a ↦ (hI a).2)

end EtaleDuality
