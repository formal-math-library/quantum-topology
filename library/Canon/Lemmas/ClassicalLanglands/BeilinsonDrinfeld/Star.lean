import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.GluingClasses

/-!
# Gluing modifications at separate places

An open cover whose pieces meet pairwise in one open piece `D` is a star. A torsor trivialised
along `D` is determined by its restrictions to the pieces of a star, and two classes on the two
pieces of an open pair trivialised on the intersection have a common extension.
-/

noncomputable section

universe u v

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits
open scoped MonObj

namespace BeilinsonDrinfeldGrassmannian

open AlgebraicGeometry

variable {B : Scheme.{u}} {L : Type v} {Y P Z D : Over B} {V : L → Over B}

/-- A family of open immersions over `B` which cover `P`. -/
structure IsOpenFamily (j : ∀ l, V l ⟶ P) : Prop where
  /-- The pieces are open. -/
  isOpenImmersion : ∀ l, IsOpenImmersion (j l).left
  /-- The pieces cover. -/
  covers : ∀ x : P.left, ∃ l y, (j l).left y = x

/-- The open cover of an open family. -/
abbrev IsOpenFamily.cover {j : ∀ l, V l ⟶ P} (h : IsOpenFamily j) : P.left.OpenCover :=
  Scheme.Cover.mkOfCovers L (fun l => (V l).left) (fun l => (j l).left) h.covers h.isOpenImmersion

/-- Maps out of the target of an open family are determined on the pieces. -/
theorem IsOpenFamily.hom_ext {j : ∀ l, V l ⟶ P} (h : IsOpenFamily j) {f g : P ⟶ Z}
    (hf : ∀ l, j l ≫ f = j l ≫ g) : f = g :=
  Over.OverMorphism.ext (h.cover.hom_ext _ _ fun l => congrArg CommaMorphism.left (hf l))

/-- Maps on the pieces of a star which agree on the common piece glue. -/
theorem IsOpenFamily.exists_desc {j : ∀ l, V l ⟶ P} (h : IsOpenFamily j) {i : ∀ l, D ⟶ V l}
    (hD : ∀ l m, l ≠ m → IsPullback (i l) (i m) (j l) (j m)) (f : ∀ l, V l ⟶ Z)
    (w : ∀ l m, i l ≫ f l = i m ≫ f m) : ∃ F : P ⟶ Z, ∀ l, j l ≫ F = f l := by
  have := h.isOpenImmersion
  have hF : ∀ l m : L, pullback.fst (j l).left (j m).left ≫ (f l).left =
      pullback.snd (j l).left (j m).left ≫ (f m).left := by
    intro l m
    by_cases hlm : l = m
    · subst hlm
      have : IsOpenImmersion (j l).left := h.isOpenImmersion l
      rw [fst_eq_snd_of_mono_eq]
    · have e : IsPullback (i l).left (i m).left (j l).left (j m).left :=
        (hD l m hlm).map (Over.forget B)
      rw [← e.isoPullback_inv_fst, ← e.isoPullback_inv_snd, Category.assoc, Category.assoc]
      exact congrArg (_ ≫ ·) (congrArg CommaMorphism.left (w l m))
  let g : ∀ l, h.cover.X l ⟶ Z.left := fun l => (f l).left
  have hg : ∀ l m, pullback.fst (h.cover.f l) (h.cover.f m) ≫ g l =
      pullback.snd (h.cover.f l) (h.cover.f m) ≫ g m := hF
  let F : P.left ⟶ Z.left := h.cover.glueMorphisms g hg
  have hι : ∀ l, (j l).left ≫ F = (f l).left := fun l =>
    Scheme.Cover.ι_glueMorphisms h.cover g hg l
  have hF' : F ≫ Z.hom = P.hom := h.cover.hom_ext _ _ fun l => by
    show (j l).left ≫ F ≫ Z.hom = (j l).left ≫ P.hom
    rw [← Category.assoc, hι l]
    exact (Over.w (f l)).trans (Over.w (j l)).symm
  exact ⟨Over.homMk F hF', fun l => Over.OverMorphism.ext (hι l)⟩

/-- The inverse image of an open family is an open family. -/
theorem IsOpenFamily.of_isPullback {j : ∀ l, V l ⟶ P} (h : IsOpenFamily j) {P' : Over B}
    {V' : L → Over B} {q : P' ⟶ P} {j' : ∀ l, V' l ⟶ P'} {q' : ∀ l, V' l ⟶ V l}
    (hq : ∀ l, IsPullback (j' l) (q' l) q (j l)) : IsOpenFamily j' := by
  have hq' : ∀ l, IsPullback (q' l).left (j' l).left (j l).left q.left := fun l =>
    ((hq l).map (Over.forget B)).flip
  refine ⟨fun l => MorphismProperty.of_isPullback (hq' l) (h.isOpenImmersion l), fun x => ?_⟩
  obtain ⟨l, y, hy⟩ := h.covers (q.left x)
  obtain ⟨z, -, hz⟩ := Scheme.exists_preimage_of_isPullback (hq' l) y x hy
  exact ⟨l, z, hz⟩

variable {G : Over B} [GrpObj G] [Flat G.hom] [LocallyOfFinitePresentation G.hom]

omit [Flat G.hom] [LocallyOfFinitePresentation G.hom] in
/-- The translates of the trivialisation on a piece are those of the trivialisation. -/
theorem section_pullbackFst {W : Over B} {jD : D ⟶ Y} {iW : D ⟶ W} {jW : W ⟶ Y}
    (a : TrivialisedTorsor G jD) (w : 𝟙 D ≫ jD = iW ≫ jW) :
    (lift (fst D G ≫ (a.pullback jW (𝟙 D) w).triv) (snd D G) ≫ (a.torsor.pullback jW).act) ≫
        a.torsor.pullbackFst jW =
      lift (fst D G ≫ a.triv) (snd D G) ≫ a.torsor.act := by
  rw [Category.assoc, a.torsor.act_pullbackFst, comp_lift_assoc]
  simp only [lift_fst_assoc, lift_snd, Category.assoc, IsPullback.lift_fst, Category.id_comp]

/-- **Maps of trivialised torsors glue along a star.** -/
theorem existsUnique_starHom {j : ∀ l, V l ⟶ Y} (h : IsOpenFamily j) {i : ∀ l, D ⟶ V l}
    (hD : ∀ l m, l ≠ m → IsPullback (i l) (i m) (j l) (j m)) {jD : D ⟶ Y}
    (hw : ∀ l, 𝟙 D ≫ jD = i l ≫ j l) (a b : TrivialisedTorsor G jD)
    (φ : ∀ l, a.torsor.pullback (j l) ⟶ b.torsor.pullback (j l))
    (hφ : ∀ l, (a.pullback (j l) (𝟙 D) (hw l)).triv ≫ (φ l).hom =
      (b.pullback (j l) (𝟙 D) (hw l)).triv) :
    ∃! ψ : a.torsor ⟶ b.torsor,
      ∀ l, a.torsor.pullbackFst (j l) ≫ ψ.hom = (φ l).hom ≫ b.torsor.pullbackFst (j l) := by
  have h₁ := fun l => isBaseChange_pullbackFst a.torsor (j l)
  have h₁' := fun l => isBaseChange_pullbackFst b.torsor (j l)
  have hR := fun l => (a.pullback (j l) (𝟙 D) (hw l)).triv_proj ▸
    isBaseChange_section (a.torsor.pullback (j l)) (a.pullback (j l) (𝟙 D) (hw l)).triv
  have hq : IsOpenFamily fun l => a.torsor.pullbackFst (j l) :=
    h.of_isPullback fun l => (h₁ l).isPullback
  have hinter : ∀ l m, l ≠ m → IsPullback _ _ (a.torsor.pullbackFst (j l))
      (a.torsor.pullbackFst (j m)) := fun l m hlm =>
    (h₁ l).isPullback_inter (h₁ m) (hR l) (hR m) (hD l m hlm)
      ((section_pullbackFst a (hw l)).trans (section_pullbackFst a (hw m)).symm)
  have hagree : ∀ l,
      (lift (fst D G ≫ (a.pullback (j l) (𝟙 D) (hw l)).triv) (snd D G) ≫
          (a.torsor.pullback (j l)).act) ≫ (φ l).hom ≫ b.torsor.pullbackFst (j l) =
        lift (fst D G ≫ b.triv) (snd D G) ≫ b.torsor.act := fun l =>
    (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ((section_comp (φ l) _).trans
      (congrArg (fun t => lift (fst D G ≫ t) (snd D G) ≫ (b.torsor.pullback (j l)).act)
        (hφ l))))).trans (section_pullbackFst b (hw l)))
  obtain ⟨F, hF⟩ := hq.exists_desc (i := fun l => _) hinter
    (fun l => (φ l).hom ≫ b.torsor.pullbackFst (j l))
    fun l m => (hagree l).trans (hagree m).symm
  have hqG : IsOpenFamily fun l =>
      lift (fst (a.torsor.pullback (j l)).tot G ≫ a.torsor.pullbackFst (j l))
        (snd (a.torsor.pullback (j l)).tot G) :=
    hq.of_isPullback fun l => isPullback_map_fst (a.torsor.pullbackFst (j l)) G
  refine ⟨⟨F, hq.hom_ext fun l => ?_, hqG.hom_ext fun l => ?_⟩, hF,
    fun ψ hψ => SchemeTorsor.hom_ext (hq.hom_ext fun l => (hψ l).trans (hF l).symm)⟩
  · rw [reassoc_of% hF l, (h₁' l).isPullback.w, SchemeTorsor.Hom.hom_proj_assoc,
      (h₁ l).isPullback.w]
  · rw [← Category.assoc, ← (h₁ l).act, Category.assoc, hF l, reassoc_of% (φ l).act_hom,
      (h₁' l).act, comp_lift_assoc, comp_lift_assoc]
    simp [hF l]

omit [Flat G.hom] [LocallyOfFinitePresentation G.hom] in
/-- The glued map carries the trivialisation to the trivialisation. -/
theorem triv_comp_of_piece {W : Over B} {jD : D ⟶ Y} {iW : D ⟶ W} {jW : W ⟶ Y}
    {a b : TrivialisedTorsor G jD} (w : 𝟙 D ≫ jD = iW ≫ jW) {ψ : a.torsor ⟶ b.torsor}
    {φ : a.torsor.pullback jW ⟶ b.torsor.pullback jW}
    (hφ : (a.pullback jW (𝟙 D) w).triv ≫ φ.hom = (b.pullback jW (𝟙 D) w).triv)
    (hψ : a.torsor.pullbackFst jW ≫ ψ.hom = φ.hom ≫ b.torsor.pullbackFst jW) :
    a.triv ≫ ψ.hom = b.triv := by
  have ha : (a.pullback jW (𝟙 D) w).triv ≫ a.torsor.pullbackFst jW = a.triv :=
    (a.pullback_triv_fst jW (𝟙 D) w).trans (Category.id_comp _)
  have hb : (b.pullback jW (𝟙 D) w).triv ≫ b.torsor.pullbackFst jW = b.triv :=
    (b.pullback_triv_fst jW (𝟙 D) w).trans (Category.id_comp _)
  exact ((congrArg (· ≫ ψ.hom) ha).symm.trans ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) hψ).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) hφ).trans hb)))))

/-- **Classes trivialised on the common piece of a star are determined on its pieces.** -/
theorem eq_of_pullback_star [Nonempty L] {j : ∀ l, V l ⟶ Y} (h : IsOpenFamily j)
    {i : ∀ l, D ⟶ V l} (hD : ∀ l m, l ≠ m → IsPullback (i l) (i m) (j l) (j m)) {jD : D ⟶ Y}
    (hw : ∀ l, 𝟙 D ≫ jD = i l ≫ j l) {c c' : TrivialisedTorsor.Class G jD}
    (hc : ∀ l, c.pullback (j l) (𝟙 D) (hw l) = c'.pullback (j l) (𝟙 D) (hw l)) : c = c' := by
  obtain ⟨a, rfl⟩ := TrivialisedTorsor.exists_toClass_eq c
  obtain ⟨b, rfl⟩ := TrivialisedTorsor.exists_toClass_eq c'
  choose e he using fun l => TrivialisedTorsor.toClass_eq_iff.1 (hc l)
  have he' : ∀ l, (b.pullback (j l) (𝟙 D) (hw l)).triv ≫ (e l).inv.hom =
      (a.pullback (j l) (𝟙 D) (hw l)).triv := fun l => by
    rw [← he l, Category.assoc, ← SchemeTorsor.comp_hom, (e l).hom_inv_id, SchemeTorsor.id_hom,
      Category.comp_id]
  obtain ⟨ψ, hψ, -⟩ := existsUnique_starHom h hD hw a b (fun l => (e l).hom) he
  obtain ⟨χ, hχ, -⟩ := existsUnique_starHom h hD hw b a (fun l => (e l).inv) he'
  have key : ∀ {a b : TrivialisedTorsor G jD}
      {φ : ∀ l, a.torsor.pullback (j l) ⟶ b.torsor.pullback (j l)}
      {φ' : ∀ l, b.torsor.pullback (j l) ⟶ a.torsor.pullback (j l)} {ψ : a.torsor ⟶ b.torsor}
      {χ : b.torsor ⟶ a.torsor}, (∀ l, φ l ≫ φ' l = 𝟙 _) →
      (∀ l, a.torsor.pullbackFst (j l) ≫ ψ.hom = (φ l).hom ≫ b.torsor.pullbackFst (j l)) →
      (∀ l, b.torsor.pullbackFst (j l) ≫ χ.hom = (φ' l).hom ≫ a.torsor.pullbackFst (j l)) →
      ψ ≫ χ = 𝟙 _ := by
    intro a b φ φ' ψ χ hid h₂ h₄
    refine (existsUnique_starHom h hD hw a a (fun l => 𝟙 _) fun l => Category.comp_id _).unique
      (fun l => ?_) fun l => by simp
    rw [SchemeTorsor.comp_hom, reassoc_of% h₂ l, h₄, ← Category.assoc,
      ← SchemeTorsor.comp_hom, hid]
  obtain ⟨l⟩ := (inferInstance : Nonempty L)
  exact TrivialisedTorsor.toClass_eq_iff.2
    ⟨⟨ψ, χ, key (fun l => (e l).hom_inv_id) hψ hχ, key (fun l => (e l).inv_hom_id) hχ hψ⟩,
      triv_comp_of_piece (hw l) (he l) (hψ l)⟩

/-- Classes on the pieces of an open pair trivialised on the intersection have a common
extension. -/
theorem exists_pullback_pair {W W' : Over B} {jW : W ⟶ Y} {jW' : W' ⟶ Y} {iW : D ⟶ W}
    {iW' : D ⟶ W'} (hD : IsPullback iW iW' jW jW') (h : IsOpenPair jW jW') {jD : D ⟶ Y}
    (hw : 𝟙 D ≫ jD = iW ≫ jW) (hw' : 𝟙 D ≫ jD = iW' ≫ jW')
    (c : TrivialisedTorsor.Class G iW) (c' : TrivialisedTorsor.Class G iW') :
    ∃ d : TrivialisedTorsor.Class G jD,
      d.pullback jW (𝟙 D) hw = c ∧ d.pullback jW' (𝟙 D) hw' = c' := by
  obtain ⟨a, rfl⟩ := TrivialisedTorsor.exists_toClass_eq c
  obtain ⟨b, rfl⟩ := TrivialisedTorsor.exists_toClass_eq c'
  have ha := a.triv_proj ▸ isBaseChange_section a.torsor a.triv
  have hb := b.triv_proj ▸ isBaseChange_section b.torsor b.triv
  obtain ⟨P, q₁, q₂, h₁, h₂, w⟩ := IsBaseChange.exists_glue ha hb hD h
  refine ⟨TrivialisedTorsor.toClass ⟨P, a.triv ≫ q₁, ?_⟩,
    (TrivialisedTorsor.toClass_eq_pullback hw q₁ h₁.isPullback h₁.act
      (Category.id_comp _).symm).symm,
    (TrivialisedTorsor.toClass_eq_pullback hw' q₂ h₂.isPullback h₂.act ?_).symm⟩
  · rw [Category.assoc, h₁.isPullback.w, a.triv_proj_assoc, ← hw, Category.id_comp]
  · exact ((congrArg (· ≫ q₂) (lift_one_section b.torsor b.triv).symm).trans
      ((Category.assoc _ _ _).trans ((congrArg (lift (𝟙 D) (1 : D ⟶ G) ≫ ·) w.symm).trans
        ((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ q₁) (lift_one_section a.torsor a.triv)))))).trans (Category.id_comp _).symm

end BeilinsonDrinfeldGrassmannian
