import Canon.ClassicalLanglands.Torsor
import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.OpenPair
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap

/-!
# Zariski gluing of torsors

Torsors on the two pieces of an open pair with an identification over the intersection glue to a
torsor, and morphisms of torsors glue along open pairs.

## Main results

* `IsBaseChange.exists_glue`: torsors glue along an open pair.
* `IsBaseChange.exists_hom`: maps of torsors glue along an open pair.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits
open scoped MonObj

namespace BeilinsonDrinfeldGrassmannian

open AlgebraicGeometry

variable {B : Scheme.{u}} {G : Over B} [GrpObj G] {Y Y' Y'' V₁ V₂ D : Over B}

/-- An equivariant cartesian map of torsors over a map of their bases. -/
structure IsBaseChange (Q : SchemeTorsor G Y') (P : SchemeTorsor G Y) (f : Y' ⟶ Y)
    (q : Q.tot ⟶ P.tot) : Prop where
  /-- The square over the bases is cartesian. -/
  isPullback : IsPullback q Q.proj P.proj f
  /-- The map is equivariant. -/
  act : Q.act ≫ q = lift (fst _ _ ≫ q) (snd _ _) ≫ P.act

/-- The projection from the inverse image is a base change. -/
theorem isBaseChange_pullbackFst (P : SchemeTorsor G Y) (f : Y' ⟶ Y) :
    IsBaseChange (P.pullback f) P f (P.pullbackFst f) :=
  ⟨P.isPullback_pullbackFst f, P.act_pullbackFst f⟩

/-- Equivariance on generalised points. -/
theorem IsBaseChange.lift_act {Q : SchemeTorsor G Y'} {P : SchemeTorsor G Y} {f : Y' ⟶ Y}
    {q : Q.tot ⟶ P.tot} (h : IsBaseChange Q P f q) {T : Over B} (x : T ⟶ Q.tot) (g : T ⟶ G) :
    lift (x ≫ q) g ≫ P.act = (lift x g ≫ Q.act) ≫ q := by
  rw [Category.assoc, h.act, comp_lift_assoc]
  simp

/-- Base changes compose. -/
theorem IsBaseChange.comp {R : SchemeTorsor G Y''} {Q : SchemeTorsor G Y'}
    {P : SchemeTorsor G Y} {g : Y'' ⟶ Y'} {f : Y' ⟶ Y} {r : R.tot ⟶ Q.tot} {q : Q.tot ⟶ P.tot}
    (h : IsBaseChange R Q g r) (h' : IsBaseChange Q P f q) :
    IsBaseChange R P (g ≫ f) (r ≫ q) :=
  ⟨h.isPullback.paste_horiz h'.isPullback, by
    rw [reassoc_of% h.act, h'.act, comp_lift_assoc]
    simp⟩

/-- The point `(t, g) ↦ s t g` of a torsor is cartesian over the point of the base. -/
theorem isPullback_section (P : SchemeTorsor G Y) {T : Over B} (s : T ⟶ P.tot) :
    IsPullback (lift (fst T G ≫ s) (snd T G) ≫ P.act) (fst T G) P.proj (s ≫ P.proj) :=
  (isPullback_map_fst s G).paste_horiz P.isPullback

/-- A section over a base makes the trivial torsor a base change. -/
theorem isBaseChange_section [Flat G.hom] [LocallyOfFinitePresentation G.hom]
    (P : SchemeTorsor G Y) {T : Over B} (s : T ⟶ P.tot) :
    IsBaseChange (SchemeTorsor.trivial G T) P (s ≫ P.proj)
      (lift (fst T G ≫ s) (snd T G) ≫ P.act) := by
  refine ⟨isPullback_section P s, ?_⟩
  show lift (fst (T ⊗ G) G ≫ fst T G) ((fst (T ⊗ G) G ≫ snd T G) * snd (T ⊗ G) G) ≫
      lift (fst T G ≫ s) (snd T G) ≫ P.act =
    lift (fst (T ⊗ G) G ≫ lift (fst T G ≫ s) (snd T G) ≫ P.act) (snd (T ⊗ G) G) ≫ P.act
  simp only [comp_lift_assoc, lift_fst_assoc, lift_snd]
  rw [P.action.act_mul]
  simp

/-- Equivariant maps which agree on a section agree on the translates of that section. -/
theorem section_comp_eq {P : SchemeTorsor G Y} {Q : SchemeTorsor G Y'} {T : Over B}
    (s : T ⟶ P.tot) {f f' : P.tot ⟶ Q.tot}
    (hf : P.act ≫ f = lift (fst _ _ ≫ f) (snd _ _) ≫ Q.act)
    (hf' : P.act ≫ f' = lift (fst _ _ ≫ f') (snd _ _) ≫ Q.act) (hs : s ≫ f = s ≫ f') :
    (lift (fst T G ≫ s) (snd T G) ≫ P.act) ≫ f =
      (lift (fst T G ≫ s) (snd T G) ≫ P.act) ≫ f' := by
  rw [Category.assoc, hf, Category.assoc, hf', comp_lift_assoc, comp_lift_assoc]
  simp [hs]

/-- The inverse images of the pieces of an open pair form an open pair on a torsor. -/
theorem IsBaseChange.isOpenPair {P : SchemeTorsor G Y} {P₁ : SchemeTorsor G V₁}
    {P₂ : SchemeTorsor G V₂} {j₁ : V₁ ⟶ Y} {j₂ : V₂ ⟶ Y} {q₁ : P₁.tot ⟶ P.tot}
    {q₂ : P₂.tot ⟶ P.tot} (h₁ : IsBaseChange P₁ P j₁ q₁) (h₂ : IsBaseChange P₂ P j₂ q₂)
    (h : IsOpenPair j₁ j₂) : IsOpenPair q₁ q₂ :=
  h.of_isPullback h₁.isPullback h₂.isPullback

/-- The inverse images of the intersection give the intersection on a torsor. -/
theorem IsBaseChange.isPullback_inter {P : SchemeTorsor G Y} {P₁ : SchemeTorsor G V₁}
    {P₂ : SchemeTorsor G V₂} {R : SchemeTorsor G D} {j₁ : V₁ ⟶ Y} {j₂ : V₂ ⟶ Y} {i₁ : D ⟶ V₁}
    {i₂ : D ⟶ V₂} {q₁ : P₁.tot ⟶ P.tot} {q₂ : P₂.tot ⟶ P.tot} {a : R.tot ⟶ P₁.tot}
    {b : R.tot ⟶ P₂.tot} (h₁ : IsBaseChange P₁ P j₁ q₁) (h₂ : IsBaseChange P₂ P j₂ q₂)
    (ha : IsBaseChange R P₁ i₁ a) (hb : IsBaseChange R P₂ i₂ b) (hD : IsPullback i₁ i₂ j₁ j₂)
    (w : a ≫ q₁ = b ≫ q₂) : IsPullback a b q₁ q₂ := by
  refine IsPullback.of_bot ?_ w h₂.isPullback
  rw [hb.isPullback.w, h₁.isPullback.w]
  exact ha.isPullback.paste_vert hD

/-- **Maps out of a torsor glue along an open pair of the base.** -/
theorem IsBaseChange.exists_hom {P Q : SchemeTorsor G Y} {P₁ : SchemeTorsor G V₁}
    {P₂ : SchemeTorsor G V₂} {R : SchemeTorsor G D} {j₁ : V₁ ⟶ Y} {j₂ : V₂ ⟶ Y} {i₁ : D ⟶ V₁}
    {i₂ : D ⟶ V₂} {q₁ : P₁.tot ⟶ P.tot} {q₂ : P₂.tot ⟶ P.tot} {a : R.tot ⟶ P₁.tot}
    {b : R.tot ⟶ P₂.tot} (h₁ : IsBaseChange P₁ P j₁ q₁) (h₂ : IsBaseChange P₂ P j₂ q₂)
    (ha : IsBaseChange R P₁ i₁ a) (hb : IsBaseChange R P₂ i₂ b) (hD : IsPullback i₁ i₂ j₁ j₂)
    (w : a ≫ q₁ = b ≫ q₂) (hV : IsOpenPair j₁ j₂)
    (f₁ : P₁.tot ⟶ Q.tot) (f₂ : P₂.tot ⟶ Q.tot)
    (hp₁ : f₁ ≫ Q.proj = P₁.proj ≫ j₁) (hp₂ : f₂ ≫ Q.proj = P₂.proj ≫ j₂)
    (he₁ : P₁.act ≫ f₁ = lift (fst _ _ ≫ f₁) (snd _ _) ≫ Q.act)
    (he₂ : P₂.act ≫ f₂ = lift (fst _ _ ≫ f₂) (snd _ _) ≫ Q.act)
    (wf : a ≫ f₁ = b ≫ f₂) : ∃ φ : P ⟶ Q, q₁ ≫ φ.hom = f₁ ∧ q₂ ≫ φ.hom = f₂ := by
  have hp := h₁.isOpenPair h₂ hV
  obtain ⟨f, hf₁, hf₂⟩ := hp.exists_desc (h₁.isPullback_inter h₂ ha hb hD w) f₁ f₂ wf
  have hpG : IsOpenPair (lift (fst P₁.tot G ≫ q₁) (snd P₁.tot G))
      (lift (fst P₂.tot G ≫ q₂) (snd P₂.tot G)) :=
    hp.of_isPullback (isPullback_map_fst q₁ G) (isPullback_map_fst q₂ G)
  refine ⟨⟨f, hp.hom_ext ?_ ?_, hpG.hom_ext ?_ ?_⟩, hf₁, hf₂⟩
  · rw [reassoc_of% hf₁, hp₁, h₁.isPullback.w]
  · rw [reassoc_of% hf₂, hp₂, h₂.isPullback.w]
  · rw [← Category.assoc, ← h₁.act, Category.assoc, hf₁, he₁, comp_lift_assoc]
    simp [hf₁]
  · rw [← Category.assoc, ← h₂.act, Category.assoc, hf₂, he₂, comp_lift_assoc]
    simp [hf₂]

/-- **Torsors glue along an open pair of the base.** -/
theorem IsBaseChange.exists_glue {P₁ : SchemeTorsor G V₁} {P₂ : SchemeTorsor G V₂}
    {R : SchemeTorsor G D} {j₁ : V₁ ⟶ Y} {j₂ : V₂ ⟶ Y} {i₁ : D ⟶ V₁} {i₂ : D ⟶ V₂}
    {a : R.tot ⟶ P₁.tot} {b : R.tot ⟶ P₂.tot}
    (ha : IsBaseChange R P₁ i₁ a) (hb : IsBaseChange R P₂ i₂ b) (hD : IsPullback i₁ i₂ j₁ j₂)
    (hV : IsOpenPair j₁ j₂) :
    ∃ (P : SchemeTorsor G Y) (q₁ : P₁.tot ⟶ P.tot) (q₂ : P₂.tot ⟶ P.tot),
      IsBaseChange P₁ P j₁ q₁ ∧ IsBaseChange P₂ P j₂ q₂ ∧ a ≫ q₁ = b ≫ q₂ := by
  have hD' : IsPullback i₁.left i₂.left j₁.left j₂.left := hD.map (Over.forget B)
  have : IsOpenImmersion a.left := MorphismProperty.of_isPullback
    ((ha.isPullback.map (Over.forget B)).flip) (MorphismProperty.of_isPullback hD'.flip hV.right)
  have : IsOpenImmersion b.left := MorphismProperty.of_isPullback
    ((hb.isPullback.map (Over.forget B)).flip) (MorphismProperty.of_isPullback hD' hV.left)
  obtain ⟨Q, q₁, q₂, hp, hR⟩ := exists_isOpenPair a b
  have := hp.left
  have := hp.right
  have := hV.left
  have := hV.right
  obtain ⟨π, hπ₁, hπ₂⟩ := hp.exists_desc hR (P₁.proj ≫ j₁) (P₂.proj ≫ j₂) (by
    rw [reassoc_of% ha.isPullback.w, reassoc_of% hb.isPullback.w, hD.w])
  -- the squares over the pieces
  have sq₁ : IsPullback q₁ P₁.proj π j₁ := isPullback_of_preimage hπ₁ fun z y hy => by
    rcases hp.covers z with h | ⟨x, rfl⟩
    · exact h
    · have e : j₁.left y = j₂.left (P₂.proj.left x) :=
        hy.trans congr($(congrArg CommaMorphism.left hπ₂) x)
      obtain ⟨d, -, hd⟩ := Scheme.exists_preimage_of_isPullback hD' y _ e
      obtain ⟨r, hr, -⟩ := Scheme.exists_preimage_of_isPullback
        (hb.isPullback.map (Over.forget B)) x d hd.symm
      exact ⟨a.left r, (congr($(congrArg CommaMorphism.left hR.w) r)).trans (congrArg q₂.left hr)⟩
  have sq₂ : IsPullback q₂ P₂.proj π j₂ := isPullback_of_preimage hπ₂ fun z y hy => by
    rcases hp.covers z with ⟨x, rfl⟩ | h
    · have e : j₁.left (P₁.proj.left x) = j₂.left y :=
        (hy.trans congr($(congrArg CommaMorphism.left hπ₁) x)).symm
      obtain ⟨d, hd, -⟩ := Scheme.exists_preimage_of_isPullback hD' _ y e
      obtain ⟨r, hr, -⟩ := Scheme.exists_preimage_of_isPullback
        (ha.isPullback.map (Over.forget B)) x d hd.symm
      exact ⟨b.left r,
        (congr($(congrArg CommaMorphism.left hR.w) r)).symm.trans (congrArg q₁.left hr)⟩
    · exact h
  -- the action
  let qG₁ := lift (fst P₁.tot G ≫ q₁) (snd P₁.tot G)
  let qG₂ := lift (fst P₂.tot G ≫ q₂) (snd P₂.tot G)
  have hpG : IsOpenPair qG₁ qG₂ :=
    hp.of_isPullback (isPullback_map_fst q₁ G) (isPullback_map_fst q₂ G)
  have wG : lift (fst R.tot G ≫ a) (snd R.tot G) ≫ qG₁ =
      lift (fst R.tot G ≫ b) (snd R.tot G) ≫ qG₂ := by
    simp [qG₁, qG₂, comp_lift, hR.w]
  have hRG : IsPullback (lift (fst R.tot G ≫ a) (snd R.tot G))
      (lift (fst R.tot G ≫ b) (snd R.tot G)) qG₁ qG₂ := by
    refine IsPullback.of_bot ?_ wG (isPullback_map_fst q₂ G)
    rw [lift_fst, lift_fst]
    exact (isPullback_map_fst a G).paste_vert hR
  obtain ⟨act, hact₁, hact₂⟩ := hpG.exists_desc hRG (P₁.act ≫ q₁) (P₂.act ≫ q₂) (by
    rw [← reassoc_of% ha.act, ← reassoc_of% hb.act, hR.w])
  have hact₁' : ∀ {T : Over B} (x : T ⟶ P₁.tot) (g : T ⟶ G),
      lift (x ≫ q₁) g ≫ act = (lift x g ≫ P₁.act) ≫ q₁ := fun x g => by
    rw [Category.assoc, ← hact₁, comp_lift_assoc]
    simp
  have hact₂' : ∀ {T : Over B} (x : T ⟶ P₂.tot) (g : T ⟶ G),
      lift (x ≫ q₂) g ≫ act = (lift x g ≫ P₂.act) ≫ q₂ := fun x g => by
    rw [Category.assoc, ← hact₂, comp_lift_assoc]
    simp
  have one₀ : lift (𝟙 Q) 1 ≫ act = 𝟙 Q := hp.hom_ext
    (by rw [comp_lift_assoc, Category.comp_id, ← Category.id_comp q₁, hact₁', MonObj.comp_one,
      P₁.action.act_one_point])
    (by rw [comp_lift_assoc, Category.comp_id, ← Category.id_comp q₂, hact₂', MonObj.comp_one,
      P₂.action.act_one_point])
  let x₀ := fst (Q ⊗ G) G ≫ fst Q G
  let g₀ := fst (Q ⊗ G) G ≫ snd Q G
  let h₀ := snd (Q ⊗ G) G
  have mul₀ : lift x₀ (g₀ * h₀) ≫ act = lift (lift x₀ g₀ ≫ act) h₀ ≫ act := by
    have hpGG : IsOpenPair (lift (fst (P₁.tot ⊗ G) G ≫ qG₁) (snd (P₁.tot ⊗ G) G))
        (lift (fst (P₂.tot ⊗ G) G ≫ qG₂) (snd (P₂.tot ⊗ G) G)) :=
      hpG.of_isPullback (isPullback_map_fst qG₁ G) (isPullback_map_fst qG₂ G)
    refine hpGG.hom_ext ?_ ?_
    · simp only [x₀, g₀, h₀, qG₁, comp_lift_assoc, MonObj.comp_mul, lift_fst_assoc, lift_snd,
        Category.assoc, lift_fst]
      simp only [← Category.assoc (fst (P₁.tot ⊗ G) G) (fst P₁.tot G) q₁, hact₁',
        P₁.action.act_mul]
    · simp only [x₀, g₀, h₀, qG₂, comp_lift_assoc, MonObj.comp_mul, lift_fst_assoc, lift_snd,
        Category.assoc, lift_fst]
      simp only [← Category.assoc (fst (P₂.tot ⊗ G) G) (fst P₂.tot G) q₂, hact₂',
        P₂.action.act_mul]
  let action : GrpObj.RightAction G Q := GrpObj.RightAction.ofPoints act
    (fun x => by
        have := x ≫= one₀
        simpa [comp_lift_assoc] using this)
    (fun x g h => by
        have := lift (lift x g) h ≫= mul₀
        simpa [x₀, g₀, h₀, comp_lift_assoc, MonObj.comp_mul] using this)
  have hproj : act ≫ π = fst Q G ≫ π := hpG.hom_ext
    (by rw [reassoc_of% hact₁, hπ₁, lift_fst_assoc, Category.assoc, hπ₁]
        exact congrArg (· ≫ j₁) P₁.act_proj |>.trans (Category.assoc _ _ _) |>
          ((Category.assoc _ _ _).symm.trans ·))
    (by rw [reassoc_of% hact₂, hπ₂, lift_fst_assoc, Category.assoc, hπ₂]
        exact congrArg (· ≫ j₂) P₂.act_proj |>.trans (Category.assoc _ _ _) |>
          ((Category.assoc _ _ _).symm.trans ·))
  have hloc : ∀ (M : MorphismProperty Scheme) [IsZariskiLocalAtTarget M],
      M P₁.proj.left → M P₂.proj.left → M π.left := fun M _ m₁ m₂ =>
    IsZariskiLocalAtTarget.of_openCover hV.cover fun i => match i with
      | true => by
        have e : IsPullback q₁.left P₁.proj.left π.left j₁.left := sq₁.map (Over.forget B)
        show M (pullback.snd π.left j₁.left)
        rw [← e.isoPullback_inv_snd]
        exact (M.cancel_left_of_respectsIso _ _).2 m₁
      | false => by
        have e : IsPullback q₂.left P₂.proj.left π.left j₂.left := sq₂.map (Over.forget B)
        show M (pullback.snd π.left j₂.left)
        rw [← e.isoPullback_inv_snd]
        exact (M.cancel_left_of_respectsIso _ _).2 m₂
  have : IsZariskiLocalAtTarget (@Flat : MorphismProperty Scheme.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtTarget _
  have : IsZariskiLocalAtTarget (@LocallyOfFinitePresentation : MorphismProperty Scheme.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtTarget _
  let P : SchemeTorsor G Y :=
    { tot := Q
      proj := π
      action := action
      act_proj := hproj
      isPullback := hp.isPullback hproj (isPullback_map_fst q₁ G)
        (by
          show IsPullback (qG₁ ≫ act) _ _ _
          rw [hact₁, hπ₁]; exact P₁.isPullback.paste_horiz sq₁)
        (isPullback_map_fst q₂ G)
        (by
          show IsPullback (qG₂ ≫ act) _ _ _
          rw [hact₂, hπ₂]; exact P₂.isPullback.paste_horiz sq₂)
      flat := hloc @Flat P₁.flat P₂.flat
      surjective := ⟨fun y => (hV.covers y).elim
        (fun ⟨v, hv⟩ => by
          obtain ⟨x, hx⟩ := P₁.surjective.surj v
          exact ⟨q₁.left x, (congr($(congrArg CommaMorphism.left hπ₁) x)).trans
            ((congrArg j₁.left hx).trans hv)⟩)
        fun ⟨v, hv⟩ => by
          obtain ⟨x, hx⟩ := P₂.surjective.surj v
          exact ⟨q₂.left x, (congr($(congrArg CommaMorphism.left hπ₂) x)).trans
            ((congrArg j₂.left hx).trans hv)⟩⟩
      locallyOfFinitePresentation := hloc @LocallyOfFinitePresentation
        P₁.locallyOfFinitePresentation P₂.locallyOfFinitePresentation }
  exact ⟨P, q₁, q₂, ⟨sq₁, hact₁.symm⟩, ⟨sq₂, hact₂.symm⟩, hR.w⟩

end BeilinsonDrinfeldGrassmannian
