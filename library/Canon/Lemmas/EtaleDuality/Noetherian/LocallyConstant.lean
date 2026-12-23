import Canon.Lemmas.EtaleDuality.Noetherian.Functors
import Canon.Lemmas.StatementNotions.GromovWitten.EtaleCharts

/-!
# Noetherian étale sheaves are generically locally constant

Let `F` be a noetherian étale sheaf of modules over a finite ring on an irreducible, locally
noetherian scheme `X`. One section over a quasi-compact étale scheme generates `F`. It has finitely
many germs at a geometric point over the generic point of `X`, and these come from sections over
an étale neighbourhood `W`. The points where these sections do not suffice form a closed subset, and
its image in `W` is not dense. So `F` is constant on an open subscheme of `W`.

## Main results

* `EtaleDuality.exists_iso_constantSheaf`: the inverse image of `F` on a nonempty étale scheme is
  constant.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry Scheme TopologicalSpace Topology

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace EtaleDuality

section Topology

variable {S T : Type*} [TopologicalSpace S] [TopologicalSpace T] [NoetherianSpace S] [QuasiSober S]

/-- Near a point of a closed subset `A` of a noetherian space without proper generalisations in `A`,
the subset `A` lies in the closure of the point. -/
theorem eventually_specializes {A : Set S} (hA : IsClosed A) {s : S}
    (hs : ∀ t ∈ A, t ⤳ s → t = s) : ∀ᶠ t in 𝓝 s, t ∈ A → s ⤳ t := by
  obtain ⟨B, hB, hB', hB'', rfl⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hA
  have : ∀ᶠ t in 𝓝 s, ∀ Z ∈ B, t ∈ Z → s ∈ Z := (Filter.eventually_all_finite hB).2 fun Z hZ ↦ by
    by_cases hs : s ∈ Z
    · exact .of_forall fun _ _ ↦ hs
    · exact ((hB' Z hZ).isOpen_compl.eventually_mem hs).mono fun t ht ht' ↦ (ht ht').elim
  refine this.mono fun t ht ⟨Z, hZ, htZ⟩ ↦ ?_
  obtain ⟨z, hz⟩ := QuasiSober.sober (hB'' Z hZ) (hB' Z hZ)
  obtain rfl := hs z ⟨Z, hZ, hz.mem⟩ (hz.specializes (ht Z hZ htZ))
  exact hz.specializes htZ

/-- A point that no image of a point of a closed subset of a noetherian space specialises to is
outside the closure of the image of this subset. -/
theorem eventually_notMem_image {f : S → T} (hf : Continuous f) {A : Set S} (hA : IsClosed A)
    {t : T} (h : ∀ s ∈ A, ¬ f s ⤳ t) : ∀ᶠ t' in 𝓝 t, t' ∉ f '' A := by
  obtain ⟨B, hB, hB', hB'', rfl⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hA
  have : ∀ᶠ t' in 𝓝 t, ∀ Z ∈ B, t' ∉ f '' Z := (Filter.eventually_all_finite hB).2 fun Z hZ ↦ by
    obtain ⟨z, hz⟩ := QuasiSober.sober (hB'' Z hZ) (hB' Z hZ)
    have ht : t ∉ closure {f z} := fun ht ↦
      h z ⟨Z, hZ, hz.mem⟩ (specializes_iff_mem_closure.2 ht)
    refine (isClosed_closure.isOpen_compl.eventually_mem ht).mono ?_
    rintro _ ht' ⟨z', hz', rfl⟩
    exact ht' (specializes_iff_mem_closure.1 ((hz.specializes hz').map hf))
  refine this.mono ?_
  rintro _ ht' ⟨s, ⟨Z, hZ, hs⟩, rfl⟩
  exact ht' Z hZ ⟨s, hs, rfl⟩

end Topology

variable {X : Scheme.{u}} {R : Type u} [Ring R] {F : Sheaf X.smallEtaleTopology (ModuleCat.{u} R)}
  {V W : X.Etale}

section Point

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω]

/-- Two morphisms of étale schemes that agree at a geometric point agree near this point. -/
theorem exists_comp_eq (s : Spec (.of Ω) ⟶ W.left) {f g : W ⟶ V} (h : s ≫ f.left = s ≫ g.left) :
    ∃ (Z : X.Etale) (k : Z ⟶ W), s default ∈ Set.range k.left ∧ k ≫ f = k ≫ g := by
  classical
  let Φ := pointSmallEtale (s ≫ W.hom)
  obtain ⟨Z, k, z, hz, hk⟩ := exists_forall_comp_eq Φ (Over.homMk s rfl : Φ.fiber.obj W) {f, g}
  let z' : Spec (.of Ω) ⟶ Z.left := z.left
  have hz' : z' ≫ k.left = s := congrArg CommaMorphism.left hz
  exact ⟨Z, k, ⟨z' default, by rw [← hz', Hom.comp_apply]⟩,
    hk f (by simp) g (by simp) (Over.OverMorphism.ext h)⟩

/-- All geometric points of a quasi-compact étale scheme over a geometric point of the base are the
values of finitely many morphisms from a neighbourhood. -/
theorem exists_finset_comp_eq (s : Spec (.of Ω) ⟶ X) (U : X.Etale) [CompactSpace U.left] :
    ∃ (W : X.Etale) (_ : CompactSpace W.left) (w : Spec (.of Ω) ⟶ W.left) (S : Finset (W ⟶ U)),
      w ≫ W.hom = s ∧ ∀ t : Spec (.of Ω) ⟶ U.left, t ≫ U.hom = s → ∃ h ∈ S, w ≫ h.left = t := by
  classical
  obtain ⟨d, hd⟩ := exists_card_le (U := U.left) U.hom
  let Φ := pointSmallEtale s
  have : Finite (Φ.fiber.obj U) := by
    by_contra h
    rw [not_finite_iff_infinite] at h
    obtain ⟨S, hS⟩ := Infinite.exists_subset_card_eq (Φ.fiber.obj U) (d + 1)
    let S' : Finset (Spec (.of Ω) ⟶ U.left) := S.image fun t ↦ t.left
    have h' : S'.card = d + 1 := by
      rw [← hS]
      exact Finset.card_image_of_injective _ fun t t' h ↦ Over.OverMorphism.ext h
    have := hd Ω s S' fun t ht ↦ by
      obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 ht
      exact Over.w t
    omega
  have := Fintype.ofFinite (Φ.fiber.obj U)
  obtain ⟨T, hT⟩ : ∃ T : Finset (Φ.fiber.obj U), ∀ t, t ∈ T := ⟨Finset.univ, Finset.mem_univ⟩
  obtain ⟨⟨W, w⟩, hW⟩ := IsCofiltered.inf_objs_exists (T.image fun t ↦ Φ.fiber.elementsMk U t)
  have h (t : Φ.fiber.obj U) : ∃ h : W ⟶ U, Φ.fiber.map h w = t := by
    obtain ⟨h⟩ := hW (Finset.mem_image_of_mem _ (hT t))
    exact ⟨h.1, h.2⟩
  choose h hh using h
  let w' : Spec (.of Ω) ⟶ W.left := w.left
  obtain ⟨A, hA, hw, -⟩ := exists_isAffineOpen_mem_and_subset (X := W.left) (x := w' default)
    (U := ⊤) trivial
  obtain ⟨l, hl, -⟩ := exists_fac_of_etale_of_isSepClosed A.ι w' ⟨w' default, hw⟩ rfl
  refine ⟨openSubscheme W A, isCompact_iff_compactSpace.1 hA.isCompact, l,
    T.image fun t ↦ openInclusion W A ≫ h t, ?_, fun t ht ↦
      ⟨_, Finset.mem_image_of_mem _ (hT (Over.homMk t ht)), ?_⟩⟩
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ W.hom) hl).trans (Over.w w))
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (h _).left) hl).trans
      (congrArg CommaMorphism.left (hh (Over.homMk t ht))))

end Point

/-- Near the generic point of an irreducible closed subset `Z`, finitely many sections of a
noetherian sheaf over an étale scheme are all its sections near points over `Z`, locally, and they
are different at every such point. -/
theorem exists_submodule [IsLocallyNoetherian X] [Finite R] {Z : Set X} (hZ : IsClosed Z)
    (hZ' : IsIrreducible Z) (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} R))
    [IsNoetherianObject F] :
    ∃ (W : X.Etale) (_ : ∃ w, W.hom w ∈ Z) (M : Submodule R (F.obj.obj (op W))) (_ : Finite M),
      (∀ m ∈ M, ∀ w, W.hom w ∈ Z → w ∈ vanishingLocus m → m = 0) ∧
      ∀ {Y : X.Etale} (f : Y ⟶ W) (a : F.obj.obj (op Y)) (y : Y.left), Y.hom y ∈ Z →
        ∃ m ∈ M, y ∈ vanishingLocus (a - F.obj.map f.op m) := by
  obtain ⟨U, _, e, he⟩ := exists_forall_mem_span F
  obtain ⟨x, hx⟩ := QuasiSober.sober hZ' hZ
  obtain ⟨Ω, _, _, s, hs⟩ := exists_geometricPoint x
  obtain ⟨W, _, w', S, hw', hS⟩ := exists_finset_comp_eq s U
  let w : W.left := w' default
  have hw : W.hom w = x := by
    rw [← hs, ← hw']
    rfl
  have hw₁ (v : W.left) (hv' : W.hom v ∈ Z) (hv : v ⤳ w) : v = w := by
    have h : W.hom v = W.hom w :=
      ((hv.map W.hom.continuous).antisymm (hw ▸ hx.specializes hv')).eq
    have := StatementNotions.GromovWitten.locallyQuasiFinite_of_etale (X := W.left) (Y := X) W.hom
    have := isDiscrete_iff_discreteTopology.1 (W.hom.isDiscrete_preimage_singleton (W.hom w))
    have hsp : (⟨v, h⟩ : ↥(W.hom ⁻¹' {W.hom w})) ⤳ ⟨w, rfl⟩ := (subtype_specializes_iff _ _).2 hv
    exact congrArg Subtype.val hsp.eq
  let M₀ : Submodule R (F.obj.obj (op W)) := .span R ((fun h : W ⟶ U ↦ F.obj.map h.op e) '' S)
  have : Module.Finite R M₀ := .span_of_finite R (S.finite_toSet.image _)
  have : Finite M₀ := Module.finite_of_finite R
  let P : X.Etale := Etale.mk (pullback.fst U.hom W.hom ≫ U.hom)
  let p₁ : P ⟶ U := MorphismProperty.Over.homMk (pullback.fst U.hom W.hom) rfl
  let p₂ : P ⟶ W :=
    MorphismProperty.Over.homMk (pullback.snd U.hom W.hom) pullback.condition.symm
  have : QuasiCompact (X := U.left) (Y := X) U.hom := inferInstance
  have : CompactSpace P.left := QuasiCompact.compactSpace_of_compactSpace (Y := W.left)
    (pullback.snd U.hom W.hom)
  have := isNoetherian_left P
  have := isNoetherian_left W
  let O (m : M₀) : P.left.Opens := vanishingLocus (F.obj.map p₁.op e - F.obj.map p₂.op m)
  let A : Set P.left := P.hom ⁻¹' Z ∩ ⋂ m, (O m : Set P.left)ᶜ
  have hA : IsClosed A := (hZ.preimage P.hom.continuous).inter
    (isClosed_iInter fun m ↦ (O m).isOpen.isClosed_compl)
  have hP (z : P.left) : W.hom (p₂.left z) = P.hom z := congr($(MorphismProperty.Over.w p₂) z)
  have hA' (z : P.left) (hz : z ∈ A) (hzw : p₂.left z ⤳ w) : False := by
    obtain ⟨l, hl, rfl⟩ := exists_fac_of_etale_of_isSepClosed p₂.left w' z
      (hw₁ _ (hP z ▸ hz.1) hzw)
    obtain ⟨h, hh, hh'⟩ := hS (l ≫ p₁.left) <| by
      rw [← hw', ← hl, Category.assoc, Category.assoc]
      exact congrArg (l ≫ ·) ((MorphismProperty.Over.w p₁).trans (MorphismProperty.Over.w p₂).symm)
    obtain ⟨Z, k, hz', hk⟩ := exists_comp_eq l (f := p₁) (g := p₂ ≫ h) <| by
      rw [← hh', ← hl, Category.assoc]
      rfl
    refine Set.mem_iInter.1 hz.2 ⟨F.obj.map h.op e, Submodule.subset_span ⟨h, hh, rfl⟩⟩
      ⟨Z, k, ?_, hz'⟩
    rw [map_sub, sub_eq_zero, ← ModuleCat.comp_apply, ← ModuleCat.comp_apply,
      ← ModuleCat.comp_apply, ← F.obj.map_comp, ← F.obj.map_comp, ← F.obj.map_comp, ← op_comp,
      ← op_comp, ← op_comp, hk, Category.assoc]
  have h₁ := eventually_specializes (S := W.left) (hZ.preimage W.hom.continuous) hw₁
  have h₂ := eventually_notMem_image p₂.left.continuous hA hA'
  have h₃ : ∀ᶠ v in 𝓝 w, ∀ m ∈ (M₀ : Set (F.obj.obj (op W))), w ∈ vanishingLocus m →
      v ∈ vanishingLocus m := (Filter.eventually_all_finite (Set.toFinite _)).2 fun m _ ↦ by
    by_cases h : w ∈ vanishingLocus m
    · exact ((vanishingLocus m).isOpen.eventually_mem h).mono fun _ h _ ↦ h
    · exact .of_forall fun _ h' ↦ (h h').elim
  obtain ⟨B, hB, hBo, hwB⟩ := eventually_nhds_iff.1 (h₁.and (h₂.and h₃))
  let i := openInclusion W ⟨B, hBo⟩
  have hi (v) : i.left v ∈ B := v.2
  refine ⟨openSubscheme W ⟨B, hBo⟩, ⟨⟨w, hwB⟩, by exact hw ▸ hx.mem⟩, M₀.map (F.obj.map i.op).hom,
    (Set.toFinite _).image _, ?_, ?_⟩
  · rintro _ ⟨m, hm, rfl⟩ v hvZ hv
    have hw := ((hB _ (hi v)).1 hvZ).mem_open (vanishingLocus m).isOpen
      ((mem_vanishingLocus_map i).1 hv)
    exact (map_eq_zero_iff i).2 fun v ↦ (hB _ (hi v)).2.2 m hm hw
  · intro Y f a z hzZ
    obtain ⟨Z', g, ⟨z, rfl⟩, h⟩ := he Y a z
    suffices .span R (Set.range fun k : Z' ⟶ U ↦ F.obj.map k.op e) ≤
        M₀.map (F.obj.map (g ≫ f ≫ i).op).hom ⊔ vanishingSections F z by
      obtain ⟨_, ⟨m, hm, rfl⟩, b, hb, hab⟩ := Submodule.mem_sup.1 (this h)
      refine ⟨_, ⟨m, hm, rfl⟩, (mem_vanishingLocus_map g).1 ?_⟩
      rwa [map_sub, ← hab, op_comp, op_comp, F.obj.map_comp, F.obj.map_comp, ModuleCat.hom_comp,
        ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply, add_sub_cancel_left]
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    have hk : k.left ≫ U.hom = (g ≫ f ≫ i).left ≫ W.hom :=
      (MorphismProperty.Over.w k).trans (MorphismProperty.Over.w (g ≫ f ≫ i)).symm
    let l : Z' ⟶ P := MorphismProperty.Over.homMk (pullback.lift k.left (g ≫ f ≫ i).left hk) <|
      (pullback.lift_fst_assoc k.left _ hk U.hom).trans (MorphismProperty.Over.w k)
    have hl₁ : l ≫ p₁ = k := MorphismProperty.Over.Hom.ext (pullback.lift_fst _ _ hk)
    have hl₂ : l ≫ p₂ = g ≫ f ≫ i := MorphismProperty.Over.Hom.ext (pullback.lift_snd _ _ hk)
    have hz : l.left z ∉ A := fun h ↦
      (hB _ (hi (f.left (g.left z)))).2.1 ⟨_, h, congr(($hl₂).left z)⟩
    have hz' : P.hom (l.left z) ∈ Z := by
      have : P.hom (l.left z) = Y.hom (g.left z) :=
        (congr($(MorphismProperty.Over.w l) z)).trans congr($(MorphismProperty.Over.w g) z).symm
      rwa [this]
    have hz : l.left z ∉ ⋂ m, (O m : Set P.left)ᶜ := fun h ↦ hz ⟨hz', h⟩
    simp only [Set.mem_iInter, not_forall, Set.mem_compl_iff, not_not] at hz
    obtain ⟨m, hm⟩ := hz
    refine Submodule.mem_sup.2 ⟨_, ⟨m, m.2, rfl⟩, _, (mem_vanishingLocus_map l).2 hm, ?_⟩
    rw [map_sub, ← ModuleCat.comp_apply, ← ModuleCat.comp_apply, ← F.obj.map_comp, ← F.obj.map_comp,
      ← op_comp, ← op_comp, hl₁, hl₂]
    exact add_sub_cancel _ _

/-- A noetherian étale sheaf on an irreducible scheme is constant on a nonempty étale scheme. -/
theorem exists_iso_constantSheaf {κ : Type u} [CommRing κ] [Finite κ] [IsLocallyNoetherian X]
    [IrreducibleSpace X] (F : EtaleSheaf κ X) [IsNoetherianObject F] :
    ∃ (W : X.Etale) (_ : Nonempty W.left) (M : ModuleCat.{u} κ) (_ : Finite M),
      Nonempty ((EtaleSheaf.pull κ W.hom).obj F ≅
        (constantSheaf W.left.smallEtaleTopology (ModuleCat.{u} κ)).obj M) := by
  obtain ⟨W, ⟨w, -⟩, M, hM, h₁, h₂⟩ :=
    exists_submodule isClosed_univ (IrreducibleSpace.isIrreducible_univ X) F
  let c (Z : W.left.Etale) : W.hom.etaleCompose.obj Z ⟶ W := MorphismProperty.Over.homMk Z.hom rfl
  have hc {Z Z' : W.left.Etale} (f : Z ⟶ Z') (m : F.obj.obj (op W)) :
      F.obj.map (W.hom.etaleCompose.map f).op (F.obj.map (c Z').op m) = F.obj.map (c Z).op m := by
    have h : W.hom.etaleCompose.map f ≫ c Z' = c Z :=
      MorphismProperty.Over.Hom.ext (MorphismProperty.Over.w f)
    rw [← ModuleCat.comp_apply, ← F.obj.map_comp, ← op_comp, h]
  let G := (EtaleSheaf.restrict κ W.hom).obj F
  let φ : (Functor.const _).obj (ModuleCat.of κ M) ⟶ G.obj :=
    { app Z := ModuleCat.ofHom ((F.obj.map (c Z.unop).op).hom ∘ₗ M.subtype)
      naturality Z Z' f := ModuleCat.hom_ext (LinearMap.ext fun m ↦ (hc f.unop m.1).symm) }
  have : Presheaf.IsLocallyInjective W.left.smallEtaleTopology φ := ⟨fun {Z} m m' h ↦
    (ComplementaryLemmas.mem_smallEtaleTopology_iff _).2 fun z ↦ ⟨Z.unop, 𝟙 _, by
      refine sub_eq_zero.1 (Subtype.ext (h₁ _ (m - m').2 ((c Z.unop).left z) trivial
        ⟨_, c Z.unop, ?_, z, rfl⟩))
      exact (map_sub _ _ _).trans (sub_eq_zero.2 h), z, rfl⟩⟩
  have : Presheaf.IsLocallySurjective W.left.smallEtaleTopology φ := ⟨fun {Z}
      (a : F.obj.obj (op (W.hom.etaleCompose.obj Z))) ↦
    (ComplementaryLemmas.mem_smallEtaleTopology_iff _).2 fun z ↦ by
      obtain ⟨m, hm, hz⟩ := h₂ (c Z) a z trivial
      let O := vanishingLocus (a - F.obj.map (c Z).op m)
      refine ⟨openSubscheme Z O, openInclusion Z O, ⟨⟨m, hm⟩, ?_⟩, ⟨z, hz⟩, rfl⟩
      have := (map_eq_zero_iff (W.hom.etaleCompose.map (openInclusion Z O))).2 fun w ↦ w.2
      rw [map_sub, sub_eq_zero, hc] at this
      exact this.symm⟩
  have := (W.left.smallEtaleTopology.W_iff φ).1
    (W.left.smallEtaleTopology.W_of_isLocallyBijective φ)
  exact ⟨W, ⟨w⟩, .of κ M, hM, ⟨(EtaleSheaf.restrictIso κ W.hom).symm.app F ≪≫
    (asIso ((sheafificationAdjunction W.left.smallEtaleTopology _).counit.app G)).symm ≪≫
      (asIso ((presheafToSheaf W.left.smallEtaleTopology _).map φ)).symm⟩⟩

end EtaleDuality
