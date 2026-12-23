import Canon.ClassicalLanglands.BeilinsonDrinfeld
import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.Gluing

/-!
# Modifications are local near the modified locus

If two open pieces cover `Y`, the classes of torsors on `Y` trivialised on the second piece are
the classes of torsors on the first piece trivialised on the intersection.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits
open scoped MonObj

namespace BeilinsonDrinfeldGrassmannian

open AlgebraicGeometry

variable {B : Scheme.{u}} {G : Over B} [GrpObj G] [Flat G.hom]
  [LocallyOfFinitePresentation G.hom] {Y W O D : Over B}

/-- The map of trivial torsors over a map of their bases is a base change. -/
theorem isBaseChange_trivial (f : D ⟶ O) :
    IsBaseChange (SchemeTorsor.trivial G D) (SchemeTorsor.trivial G O) f
      (lift (fst D G ≫ f) (snd D G)) := by
  refine ⟨isPullback_map_fst f G, ?_⟩
  show lift (fst (D ⊗ G) G ≫ fst D G) ((fst (D ⊗ G) G ≫ snd D G) * snd (D ⊗ G) G) ≫
      lift (fst D G ≫ f) (snd D G) =
    lift (fst (D ⊗ G) G ≫ lift (fst D G ≫ f) (snd D G)) (snd (D ⊗ G) G) ≫
      lift (fst (O ⊗ G) G ≫ fst O G) ((fst (O ⊗ G) G ≫ snd O G) * snd (O ⊗ G) G)
  apply CartesianMonoidalCategory.hom_ext <;> simp [MonObj.comp_mul]

omit [Flat G.hom] [LocallyOfFinitePresentation G.hom] in
/-- The translates of a section restrict to the unit section. -/
theorem lift_one_section (P : SchemeTorsor G Y) (s : O ⟶ P.tot) :
    lift (𝟙 O) (1 : O ⟶ G) ≫ lift (fst O G ≫ s) (snd O G) ≫ P.act = s := by
  rw [comp_lift_assoc, lift_fst_assoc, lift_snd, Category.id_comp, P.action.act_one_point]

omit [Flat G.hom] [LocallyOfFinitePresentation G.hom] in
/-- A map of torsors carries the translates of a section to those of its image. -/
theorem section_comp {P Q : SchemeTorsor G Y} (φ : P ⟶ Q) {T : Over B} (s : T ⟶ P.tot) :
    (lift (fst T G ≫ s) (snd T G) ≫ P.act) ≫ φ.hom =
      lift (fst T G ≫ (s ≫ φ.hom)) (snd T G) ≫ Q.act := by
  rw [Category.assoc, φ.act_hom, comp_lift_assoc]
  simp

/-- **Maps of trivialised torsors extend uniquely from a piece on which the torsors may be
nontrivial.** -/
theorem existsUnique_hom {jW : W ⟶ Y} {jO : O ⟶ Y} {iW : D ⟶ W} {iO : D ⟶ O}
    (hD : IsPullback iW iO jW jO) (h : IsOpenPair jW jO) (a b : TrivialisedTorsor G jO)
    (φ : a.torsor.pullback jW ⟶ b.torsor.pullback jW)
    (hφ : (a.pullback jW iO hD.w.symm).triv ≫ φ.hom = (b.pullback jW iO hD.w.symm).triv) :
    ∃! ψ : a.torsor ⟶ b.torsor, a.triv ≫ ψ.hom = b.triv ∧
      a.torsor.pullbackFst jW ≫ ψ.hom = φ.hom ≫ b.torsor.pullbackFst jW := by
  have h₁ := isBaseChange_pullbackFst a.torsor jW
  have h₁' := isBaseChange_pullbackFst b.torsor jW
  have h₂ := a.triv_proj ▸ isBaseChange_section a.torsor a.triv
  have h₂' := b.triv_proj ▸ isBaseChange_section b.torsor b.triv
  have hR := (a.pullback jW iO hD.w.symm).triv_proj ▸
    isBaseChange_section (a.torsor.pullback jW) (a.pullback jW iO hD.w.symm).triv
  have e₁ : ∀ c : TrivialisedTorsor G jO,
      (lift (fst D G ≫ (c.pullback jW iO hD.w.symm).triv) (snd D G) ≫
          (c.torsor.pullback jW).act) ≫ c.torsor.pullbackFst jW =
        lift (fst D G ≫ iO) (snd D G) ≫ lift (fst O G ≫ c.triv) (snd O G) ≫ c.torsor.act :=
    fun c => by
      rw [Category.assoc, c.torsor.act_pullbackFst, comp_lift_assoc, comp_lift_assoc]
      simp only [lift_fst_assoc, lift_snd, Category.assoc, IsPullback.lift_fst]
  obtain ⟨ψ, hψ₁, hψ₂⟩ := h₁.exists_hom h₂ hR (isBaseChange_trivial iO) hD (e₁ a) h
    (φ.hom ≫ b.torsor.pullbackFst jW) (lift (fst O G ≫ b.triv) (snd O G) ≫ b.torsor.act)
    (by rw [Category.assoc, h₁'.isPullback.w, SchemeTorsor.Hom.hom_proj_assoc])
    (h₂'.isPullback.w)
    (by rw [reassoc_of% φ.act_hom, h₁'.act, comp_lift_assoc]; simp)
    h₂'.act (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ((section_comp φ _).trans
      (congrArg (fun t => lift (fst D G ≫ t) (snd D G) ≫ (b.torsor.pullback jW).act) hφ)))).trans
        (e₁ b))
  refine ⟨ψ, ⟨?_, hψ₁⟩, fun ψ' hψ' => SchemeTorsor.hom_ext ?_⟩
  · conv_lhs => rw [← lift_one_section a.torsor a.triv]
    exact (Category.assoc _ _ _).trans ((congrArg (lift (𝟙 O) 1 ≫ ·) hψ₂).trans
      (lift_one_section b.torsor b.triv))
  · refine (h₁.isOpenPair h₂ h).hom_ext (hψ'.2.trans hψ₁.symm) ?_
    refine section_comp_eq a.triv ψ'.act_hom ψ.act_hom (hψ'.1.trans ?_)
    conv_rhs => rw [← lift_one_section a.torsor a.triv]
    exact ((Category.assoc _ _ _).trans ((congrArg (lift (𝟙 O) 1 ≫ ·) hψ₂).trans
      (lift_one_section b.torsor b.triv))).symm

/-- The classes of torsors on `Y` trivialised on the piece `O` are determined on the piece
`W`. -/
theorem pullback_injective {jW : W ⟶ Y} {jO : O ⟶ Y} {iW : D ⟶ W} {iO : D ⟶ O}
    (hD : IsPullback iW iO jW jO) (h : IsOpenPair jW jO) :
    Function.Injective fun c : TrivialisedTorsor.Class G jO =>
      c.pullback jW iO hD.w.symm := by
  intro c c' hc
  obtain ⟨a, rfl⟩ := TrivialisedTorsor.exists_toClass_eq c
  obtain ⟨b, rfl⟩ := TrivialisedTorsor.exists_toClass_eq c'
  obtain ⟨e, he⟩ := TrivialisedTorsor.toClass_eq_iff.1 hc
  have he' : (b.pullback jW iO hD.w.symm).triv ≫ e.inv.hom =
      (a.pullback jW iO hD.w.symm).triv := by
    rw [← he, Category.assoc, ← SchemeTorsor.comp_hom, e.hom_inv_id, SchemeTorsor.id_hom,
      Category.comp_id]
  obtain ⟨ψ, ⟨hψ, hψ'⟩, -⟩ := existsUnique_hom hD h a b e.hom he
  obtain ⟨χ, ⟨hχ, hχ'⟩, -⟩ := existsUnique_hom hD h b a e.inv he'
  have key : ∀ {a b : TrivialisedTorsor G jO} {φ : a.torsor.pullback jW ⟶ b.torsor.pullback jW}
      {φ' : b.torsor.pullback jW ⟶ a.torsor.pullback jW} {ψ : a.torsor ⟶ b.torsor}
      {χ : b.torsor ⟶ a.torsor}, φ ≫ φ' = 𝟙 _ → a.triv ≫ ψ.hom = b.triv →
      a.torsor.pullbackFst jW ≫ ψ.hom = φ.hom ≫ b.torsor.pullbackFst jW →
      b.triv ≫ χ.hom = a.triv →
      b.torsor.pullbackFst jW ≫ χ.hom = φ'.hom ≫ a.torsor.pullbackFst jW → ψ ≫ χ = 𝟙 _ := by
    intro a b φ φ' ψ χ hid h₁ h₂ h₃ h₄
    refine (existsUnique_hom hD h a a (𝟙 _) (Category.comp_id _)).unique ⟨?_, ?_⟩ ⟨?_, ?_⟩
    · rw [SchemeTorsor.comp_hom, reassoc_of% h₁, h₃]
    · rw [SchemeTorsor.comp_hom, reassoc_of% h₂, h₄, ← Category.assoc,
        ← SchemeTorsor.comp_hom, hid]
    · simp
    · simp
  exact TrivialisedTorsor.toClass_eq_iff.2
    ⟨⟨ψ, χ, key e.hom_inv_id hψ hψ' hχ hχ', key e.inv_hom_id hχ hχ' hψ hψ'⟩, hψ⟩

/-- A class on the piece `W` trivialised on the intersection extends to `Y`. -/
theorem pullback_surjective {jW : W ⟶ Y} {jO : O ⟶ Y} {iW : D ⟶ W} {iO : D ⟶ O}
    (hD : IsPullback iW iO jW jO) (h : IsOpenPair jW jO) :
    Function.Surjective fun c : TrivialisedTorsor.Class G jO =>
      c.pullback jW iO hD.w.symm := by
  intro c
  obtain ⟨a, rfl⟩ := TrivialisedTorsor.exists_toClass_eq c
  have ha := a.triv_proj ▸ isBaseChange_section a.torsor a.triv
  obtain ⟨P, q₁, q₂, h₁, h₂, w⟩ := IsBaseChange.exists_glue ha (isBaseChange_trivial iO) hD h
  refine ⟨TrivialisedTorsor.toClass ⟨P, lift (𝟙 O) (1 : O ⟶ G) ≫ q₂, ?_⟩,
    (TrivialisedTorsor.toClass_eq_pullback hD.w.symm q₁ h₁.isPullback h₁.act ?_).symm⟩
  · exact (Category.assoc _ _ _).trans ((congrArg (lift (𝟙 O) (1 : O ⟶ G) ≫ ·) h₂.isPullback.w).trans
      ((lift_fst_assoc _ _ _).trans (Category.id_comp _)))
  · have e : lift (𝟙 D) (1 : D ⟶ G) ≫ lift (fst D G ≫ iO) (snd D G) =
        iO ≫ lift (𝟙 O) (1 : O ⟶ G) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [MonObj.comp_one]
    exact (congrArg (· ≫ q₁) (lift_one_section a.torsor a.triv).symm).trans
      ((Category.assoc _ _ _).trans ((congrArg (lift (𝟙 D) (1 : D ⟶ G) ≫ ·) w).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ q₂) e).trans (Category.assoc _ _ _)))))

/-- **A modification is the same as one on any open piece containing the modified locus.** -/
theorem pullback_bijective {jW : W ⟶ Y} {jO : O ⟶ Y} {iW : D ⟶ W} {iO : D ⟶ O}
    (hD : IsPullback iW iO jW jO) (h : IsOpenPair jW jO) :
    Function.Bijective fun c : TrivialisedTorsor.Class G jO =>
      c.pullback jW iO hD.w.symm :=
  ⟨pullback_injective hD h, pullback_surjective hD h⟩

omit [GrpObj G] [Flat G.hom] [LocallyOfFinitePresentation G.hom] in
/-- The intersection of two opens, as a cartesian square over the base. -/
theorem isPullback_openInclusion (U O : Y.left.Opens) :
    IsPullback (openInclusion (Y := Over.mk (U.ι ≫ Y.hom)) (U.ι ⁻¹ᵁ O))
      (openRestriction (openInclusion U) (le_rfl : U.ι ⁻¹ᵁ O ≤ U.ι ⁻¹ᵁ O)) (openInclusion U)
      (openInclusion O) := by
  have : IsOpenImmersion (openInclusion (Y := Over.mk (U.ι ≫ Y.hom)) (U.ι ⁻¹ᵁ O)).left :=
    inferInstanceAs (IsOpenImmersion (U.ι ⁻¹ᵁ O).ι)
  have : IsOpenImmersion (openInclusion O).left := inferInstanceAs (IsOpenImmersion O.ι)
  have w : openInclusion (Y := Over.mk (U.ι ≫ Y.hom)) (U.ι ⁻¹ᵁ O) ≫ openInclusion U =
      openRestriction (openInclusion U) (le_rfl : U.ι ⁻¹ᵁ O ≤ U.ι ⁻¹ᵁ O) ≫ openInclusion O :=
    (openRestriction_comp_inclusion (openInclusion U)
      (le_rfl : U.ι ⁻¹ᵁ O ≤ U.ι ⁻¹ᵁ O)).symm
  refine isPullback_of_preimage w fun z y hy => ?_
  have hz : U.ι z ∈ O := by
    rw [show U.ι z = O.ι y from hy.symm]
    exact y.2
  exact ⟨⟨z, hz⟩, rfl⟩

omit [GrpObj G] [Flat G.hom] [LocallyOfFinitePresentation G.hom] in
/-- Two opens covering `Y` form an open pair. -/
theorem isOpenPair_openInclusion {U O : Y.left.Opens} (h : U ⊔ O = ⊤) :
    IsOpenPair (openInclusion U) (openInclusion O) := by
  refine ⟨inferInstanceAs (IsOpenImmersion U.ι), inferInstanceAs (IsOpenImmersion O.ι), fun x => ?_⟩
  have hx : x ∈ U ⊔ O := by
    rw [h]
    trivial
  exact hx.imp (fun hU => ⟨⟨x, hU⟩, rfl⟩) fun hO => ⟨⟨x, hO⟩, rfl⟩

/-- For opens `U ⊔ O = ⊤`, restriction to `U` is bijective on classes trivialised on `O`. -/
theorem pullbackOpen_bijective {U O : Y.left.Opens} (h : U ⊔ O = ⊤) :
    Function.Bijective fun c : TrivialisedTorsor.Class G (openInclusion O) =>
      c.pullbackOpen (openInclusion U) (le_rfl : U.ι ⁻¹ᵁ O ≤ U.ι ⁻¹ᵁ O) := by
  unfold TrivialisedTorsor.Class.pullbackOpen
  exact pullback_bijective (isPullback_openInclusion U O) (isOpenPair_openInclusion h)

end BeilinsonDrinfeldGrassmannian
