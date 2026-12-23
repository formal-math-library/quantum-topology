import Canon.ClassicalLanglands.Picard.Degree

/-!
# Orders of sections along open immersions

The order of a section of a line bundle at a point, and the degree of the residue field there, are
those of the restriction along an open immersion.  So the degree of a line bundle on a scheme over a
field is invariant under isomorphisms.

## Main results

* `AlgebraicGeometry.Scheme.ord_restrictFunctionField`: orders of rational functions.
* `AlgebraicGeometry.Scheme.Modules.orderAt_restrict_eq`: orders of sections.
* `AlgebraicGeometry.Scheme.Modules.hasLineDegree_pullback_iff`: degrees of line bundles.
-/

open CategoryTheory Order

universe u

noncomputable section

namespace Ring

/-- The order of an element is invariant under isomorphisms of rings. -/
theorem ord_ringEquiv {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) (a : R) :
    ord S (e a) = ord R a := by
  let q := Ideal.quotientEquiv (Ideal.span {a}) (Ideal.span {e a}) e (by
    rw [Ideal.map_span, Set.image_singleton]
    rfl)
  have hq (r : R) (x : R ⧸ Ideal.span {a}) : q (r • x) = e r • q x := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact congrArg (Ideal.Quotient.mk _) (map_mul e r x)
  have : RingHomSurjective (e : R →+* S) := ⟨e.surjective⟩
  let f : (R ⧸ Ideal.span {a}) →ₛₗ[(e : R →+* S)] (S ⧸ Ideal.span {e a}) :=
    { q with map_smul' := hq }
  have h := krullDim_eq_of_orderIso (Submodule.orderIsoMapComapOfBijective f q.bijective)
  apply WithBot.coe_injective
  rw [ord, ord, Module.coe_length, Module.coe_length, h]

end Ring

namespace AlgebraicGeometry.Scheme

variable {Y Z : Scheme.{u}} (s : Y ⟶ Z) [IsOpenImmersion s]

/-- The degree of the residue field of a point is invariant under open immersions. -/
theorem residueDegree_comp_of_isOpenImmersion {T : Scheme.{u}} (f : Z ⟶ T) (y : Y) :
    (s ≫ f).residueDegree y = f.residueDegree (s y) := by
  let e := (asIso (s.residueFieldMap y)).commRingCatIsoToRingEquiv
  let := (f.residueFieldMap (s y)).hom.toAlgebra
  let : Algebra (T.residueField (f (s y))) (Y.residueField y) :=
    ((s ≫ f).residueFieldMap y).hom.toAlgebra
  have h (r : T.residueField (f (s y))) :
      e (algebraMap _ (Z.residueField (s y)) r) = algebraMap _ (Y.residueField y) r :=
    (ConcreteCategory.congr_hom (residueFieldMap_comp s f y) r).symm
  exact (AlgEquiv.ofRingEquiv h).toLinearEquiv.finrank_eq.symm

section FunctionField

variable [IsIntegral Y] [IsIntegral Z]

/-- The restriction of rational functions along an open immersion. -/
def restrictFunctionField : Z.functionField ⟶ Y.functionField :=
  Z.presheaf.stalkSpecializes (specializes_of_eq (genericPoint_eq_of_isOpenImmersion s)) ≫
    s.stalkMap (genericPoint Y)

theorem germToFunctionField_restrictFunctionField (W : Z.Opens) [Nonempty W] [Nonempty (s ⁻¹ᵁ W)] :
    Z.germToFunctionField W ≫ restrictFunctionField s =
      s.app W ≫ Y.germToFunctionField (s ⁻¹ᵁ W) := by
  rw [restrictFunctionField, TopCat.Presheaf.germ_stalkSpecializes_assoc, s.germ_stalkMap]

theorem restrictFunctionField_algebraMap (y : Y) (b : Z.presheaf.stalk (s y)) :
    restrictFunctionField s (algebraMap _ Z.functionField b) =
      algebraMap _ Y.functionField (s.stalkMap y b) := by
  obtain ⟨W, hW, a, rfl⟩ := Z.presheaf.exists_germ_eq b
  have : Nonempty W := ⟨⟨_, hW⟩⟩
  have : Nonempty (s ⁻¹ᵁ W) := ⟨⟨y, hW⟩⟩
  rw [algebraMap_germ_eq_germToFunctionField, s.germ_stalkMap_apply]
  exact (ConcreteCategory.congr_hom (germToFunctionField_restrictFunctionField s W) a).trans
    (algebraMap_germ_eq_germToFunctionField Y (U := s ⁻¹ᵁ W) (x := y) hW (s.app W a)).symm

theorem restrictFunctionField_germToFunctionField (W : Y.Opens) [Nonempty W] [Nonempty (s ''ᵁ W)]
    (a : Γ(Y, W)) : restrictFunctionField s (Z.germToFunctionField (s ''ᵁ W) ((s.appIso W).inv a)) =
      Y.germToFunctionField W a := by
  have : Nonempty (s ⁻¹ᵁ s ''ᵁ W) := by
    rw [s.preimage_image_eq]
    infer_instance
  refine (ConcreteCategory.congr_hom (germToFunctionField_restrictFunctionField s (s ''ᵁ W))
    ((s.appIso W).inv a)).trans ?_
  exact (congrArg (Y.germToFunctionField (s ⁻¹ᵁ s ''ᵁ W)) (s.appIso_inv_app_apply W a)).trans
    (Y.presheaf.germ_res_apply (eqToHom (s.preimage_image_eq W)) (genericPoint Y) _ a)

variable [IsLocallyNoetherian Y] [IsLocallyNoetherian Z]

theorem ordHom_restrictFunctionField_algebraMap {y : Y} (hy : coheight y = 1)
    (hz : coheight (s y) = 1) {b : Z.presheaf.stalk (s y)} (hb : b ≠ 0) :
    ordHom y hy (restrictFunctionField s (algebraMap _ Z.functionField b)) =
      ordHom (s y) hz (algebraMap _ Z.functionField b) := by
  have : Ring.KrullDimLE 1 (Y.presheaf.stalk y) := krullDimLE_of_coheight_le hy.le
  have : Ring.KrullDimLE 1 (Z.presheaf.stalk (s y)) := krullDimLE_of_coheight_le hz.le
  let e := (asIso (s.stalkMap y)).commRingCatIsoToRingEquiv
  have hb' : e b ≠ 0 := (map_ne_zero_iff e e.injective).2 hb
  rw [restrictFunctionField_algebraMap]
  refine (Ring.ordFrac_eq_ord (K := Y.functionField) _ hb').trans (Eq.trans ?_
    (Ring.ordFrac_eq_ord (K := Z.functionField) _ hb).symm)
  rw [Ring.ordMonoidWithZeroHom_eq_ord (mem_nonZeroDivisors_of_ne_zero hb'),
    Ring.ordMonoidWithZeroHom_eq_ord (mem_nonZeroDivisors_of_ne_zero hb), Ring.ord_ringEquiv]

/-- The order of a rational function is invariant under open immersions. -/
theorem ord_restrictFunctionField (f : Z.functionField) (y : Y) :
    ord (restrictFunctionField s f) y = ord f (s y) := by
  have h : coheight (s y) = coheight y := coheight_eq_of_isOpenImmersion s
  by_cases hy : coheight y = 1
  · have hz := h.trans hy
    by_cases hf : f = 0
    · subst hf
      simp
    rw [ord_eq_ordHom_of_coheight_eq_one hy, ord_eq_ordHom_of_coheight_eq_one hz]
    obtain ⟨b, c, hc, rfl⟩ := IsFractionRing.div_surjective (A := Z.presheaf.stalk (s y)) f
    have hb : b ≠ 0 := by
      rintro rfl
      simp at hf
    have hd : restrictFunctionField s (algebraMap _ Z.functionField b / algebraMap _ _ c) =
        restrictFunctionField s (algebraMap _ Z.functionField b) /
          restrictFunctionField s (algebraMap _ Z.functionField c) :=
      map_div₀ (restrictFunctionField s).hom _ _
    rw [hd, map_div₀, map_div₀, ordHom_restrictFunctionField_algebraMap s hy hz hb,
      ordHom_restrictFunctionField_algebraMap s hy hz (nonZeroDivisors.ne_zero hc)]
  · rw [ord_eq_zero_of_coheight_neq_one hy, ord_eq_zero_of_coheight_neq_one (h.trans_ne hy)]

end FunctionField

namespace Modules

variable (L : Z.Modules)

theorem exists_image_eq_of_le {V : Y.Opens} {W : Z.Opens} (h : W ≤ s ''ᵁ V) :
    ∃ W', W = s ''ᵁ W' :=
  ⟨s ⁻¹ᵁ W, ((s.image_preimage_eq_opensRange_inf W).trans
    (inf_eq_right.2 (h.trans (s.image_le_opensRange V)))).symm⟩

/-- Frames of the restriction along an open immersion are frames on the image. -/
theorem isTrivializingSection_restrict_iff {V : Y.Opens} (t : Γ(L, s ''ᵁ V)) :
    (L.restrict s).IsTrivializingSection (V := V) t ↔ L.IsTrivializingSection t := by
  have key (W : Y.Opens) (h : W ≤ V) (h' : s ''ᵁ W ≤ s ''ᵁ V) :
      Function.Bijective (fun a : Γ(Y, W) => a • (L.restrict s).presheaf.map (homOfLE h).op t) ↔
      Function.Bijective (fun a : Γ(Z, s ''ᵁ W) => a • L.presheaf.map (homOfLE h').op t) :=
    Function.Bijective.of_comp_iff
      (fun a : Γ(Z, s ''ᵁ W) => a • L.presheaf.map (homOfLE h').op t)
      (ConcreteCategory.bijective_of_isIso (s.appIso W).inv)
  refine ⟨fun ht W' h => ?_, fun ht W h => (key W h (s.image_mono h)).2 (ht _ (s.image_mono h))⟩
  obtain ⟨W, rfl⟩ := exists_image_eq_of_le s h
  have hW : W ≤ V := (s.image_le_image_iff W V).1 h
  exact (key W hW h).1 (ht W hW)

/-- Frames restrict to frames. -/
theorem IsTrivializingSection.restrict {V V' : Z.Opens} {r : Γ(L, V)}
    (hr : L.IsTrivializingSection r) (h : V' ≤ V) :
    L.IsTrivializingSection (L.presheaf.map (homOfLE h).op r) := fun W hW => by
  simp only [map_map_apply]
  exact hr W (hW.trans h)

section Order

variable [IsIntegral Y] [IsIntegral Z] [IsLocallyNoetherian Y] [IsLocallyNoetherian Z]

theorem hasOrderAt_restrict_iff {U : Y.Opens} (t : Γ(L, s ''ᵁ U)) (y : Y) (n : ℤ) :
    (L.restrict s).HasOrderAt (U := U) t y n ↔ L.HasOrderAt t (s y) n := by
  have hi (W : Y.Opens) : Function.Injective (s.appIso W).inv :=
    (ConcreteCategory.bijective_of_isIso (s.appIso W).inv).1
  constructor
  · rintro ⟨V, r, hy, hr, W, hU, hV, ⟨w⟩, a, ha, e, ho⟩
    have : Nonempty W := ⟨w⟩
    have : Nonempty (s ''ᵁ W) := ⟨⟨s w.1, w.1, w.2, rfl⟩⟩
    refine ⟨s ''ᵁ V, r, ⟨y, hy, rfl⟩, (isTrivializingSection_restrict_iff s L r).1 hr, s ''ᵁ W,
      s.image_mono hU, s.image_mono hV, this, (s.appIso W).inv a,
      (map_ne_zero_iff (s.appIso W).inv.hom (hi W)).2 ha, e, ?_⟩
    rw [← ord_restrictFunctionField, restrictFunctionField_germToFunctionField, ho]
  · rintro ⟨V, r, hy, hr, W, hU, hV, ⟨w⟩, a, ha, e, ho⟩
    obtain ⟨W, rfl⟩ := exists_image_eq_of_le s hU
    obtain ⟨a, rfl⟩ := (ConcreteCategory.bijective_of_isIso (s.appIso W).inv).2 a
    have hW : W ≤ s ⁻¹ᵁ V := by
      rw [← s.preimage_image_eq W]
      exact s.preimage_mono hV
    have : Nonempty (s ''ᵁ W) := ⟨w⟩
    have : Nonempty W := ⟨⟨w.2.choose, w.2.choose_spec.1⟩⟩
    have hV' := s.image_preimage_le V
    refine ⟨s ⁻¹ᵁ V, L.presheaf.map (homOfLE hV').op r, hy,
      (isTrivializingSection_restrict_iff s L _).2 (hr.restrict L hV'), W,
      (s.image_le_image_iff W U).1 hU, hW, this, a, ?_, ?_, ?_⟩
    · rintro rfl
      exact ha (map_zero _)
    · exact e.trans (congrArg ((s.appIso W).inv a • ·)
        (map_map_apply L (s.image_mono hW) hV' r).symm)
    · rw [← restrictFunctionField_germToFunctionField s W a, ord_restrictFunctionField, ho]

/-- The coefficient at a point of the divisor of a section is that for its restriction along an open
immersion. -/
theorem orderAt_restrict_eq {U : Y.Opens} (t : Γ(L, s ''ᵁ U)) (y : Y) :
    (L.restrict s).orderAt (U := U) t y = L.orderAt t (s y) := by
  by_cases h : ∃ n, L.HasOrderAt t (s y) n
  · obtain ⟨n, hn⟩ := h
    rw [orderAt_eq L hn, orderAt_eq (L.restrict s) ((hasOrderAt_restrict_iff s L t y n).2 hn)]
  · have h' : ¬∃ n, (L.restrict s).HasOrderAt (U := U) t y n :=
      fun ⟨n, hn⟩ => h ⟨n, (hasOrderAt_restrict_iff s L t y n).1 hn⟩
    unfold orderAt
    rw [dif_neg h, dif_neg h']

/-- The degree of the divisor of a section is invariant under isomorphisms. -/
theorem sectionDegree_restrict {K : Type u} [Field K] (s : Y ⟶ Z) [IsIso s]
    (f : Z ⟶ Spec (.of K)) {U : Y.Opens} (t : Γ(L, s ''ᵁ U)) :
    (L.restrict s).sectionDegree (s ≫ f) (U := U) t = L.sectionDegree f t := by
  refine Eq.trans ?_ (finsum_comp_equiv s.homeomorph.toEquiv)
  refine finsum_congr fun y => ?_
  rw [orderAt_restrict_eq, residueDegree_comp_of_isOpenImmersion]
  rfl

end Order

section Degree

variable {K : Type u} [Field K] (s : Y ⟶ Z) [IsIso s] {f : Z ⟶ Spec (.of K)} {L} {d : ℤ}

theorem HasLineDegree.pullback_of_isIso (h : L.HasLineDegree f d) :
    ((pullback s).obj L).HasLineDegree (s ≫ f) d := by
  obtain ⟨hi, hn, hL, hd⟩ := h
  have : Nonempty Y := s.homeomorph.toEquiv.nonempty_congr.2 inferInstance
  have hi' : IsIntegral Y := isIntegral_of_isOpenImmersion s
  have hn' : IsLocallyNoetherian Y := isLocallyNoetherian_of_isOpenImmersion s
  have e : L.restrict s ≅ (pullback s).obj L := (restrictFunctorIsoPullback s).app L
  refine HasLineDegree.of_iso ⟨hi', hn', (hL.pullback s).of_iso e.symm, fun U t ht => ?_⟩ e
  exact (sectionDegree_restrict L s f t).trans (hd _ t ht)

/-- **Degrees of line bundles are invariant under isomorphisms of schemes.** -/
theorem hasLineDegree_pullback_iff :
    ((pullback s).obj L).HasLineDegree (s ≫ f) d ↔ L.HasLineDegree f d := by
  refine ⟨fun h => ?_, fun h => h.pullback_of_isIso s⟩
  have h' := h.pullback_of_isIso (inv s)
  rw [IsIso.inv_hom_id_assoc] at h'
  exact h'.of_iso ((pullbackComp _ _).app L ≪≫ (pullbackCongr (IsIso.inv_hom_id s)).app L ≪≫
    (pullbackId _).app L)

end Degree

end Modules

end AlgebraicGeometry.Scheme

end
