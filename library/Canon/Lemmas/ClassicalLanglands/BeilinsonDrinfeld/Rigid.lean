import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.FlatlyDense
import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.OpenGluing
import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.Equivariant

/-!
# Rigidity of trivialised torsors

For an affine group and a flatly dense open `U`, a map to a torsor trivialised on `U` is
determined on the inverse image of `U`.  So trivialised torsors have no automorphisms, and their
classes are determined on the pieces of an open cover.

## Main results

* `BeilinsonDrinfeldGrassmannian.eq_of_agree`: rigidity.
* `BeilinsonDrinfeldGrassmannian.eq_of_pullbackOpen_openFamily`: classes are separated.
-/

noncomputable section

universe u v

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits
open scoped MonObj

namespace BeilinsonDrinfeldGrassmannian

open AlgebraicGeometry

variable {B : Scheme.{u}} {Y Y' : Over B} {U : Y.left.Opens}

/-- The inverse image of an open, as a cartesian square. -/
theorem isPullback_openRestriction (f : Y' ⟶ Y) (U : Y.left.Opens) :
    IsPullback (openInclusion (f.left ⁻¹ᵁ U))
      (openRestriction f (le_rfl : f.left ⁻¹ᵁ U ≤ f.left ⁻¹ᵁ U)) f (openInclusion U) := by
  have : IsOpenImmersion (openInclusion (f.left ⁻¹ᵁ U)).left :=
    inferInstanceAs (IsOpenImmersion (f.left ⁻¹ᵁ U).ι)
  have : IsOpenImmersion (openInclusion U).left := inferInstanceAs (IsOpenImmersion U.ι)
  refine isPullback_of_preimage (openRestriction_comp_inclusion f le_rfl).symm fun z y hy => ?_
  have hz : f.left z ∈ U := hy ▸ y.2
  exact ⟨⟨z, hz⟩, rfl⟩

/-- Maps agreeing on the overlaps of an open family glue. -/
theorem IsOpenFamily.exists_desc_overlaps {L : Type v} {P Z : Over B} {V : L → Over B}
    {j : ∀ l, V l ⟶ P} (h : IsOpenFamily j) (f : ∀ l, V l ⟶ Z)
    (w : ∀ (l m : L) {T : Over B} (p : T ⟶ V l) (q : T ⟶ V m) [IsOpenImmersion p.left],
      p ≫ j l = q ≫ j m → p ≫ f l = q ≫ f m) :
    ∃ F : P ⟶ Z, ∀ l, j l ≫ F = f l := by
  have := h.isOpenImmersion
  let g : ∀ l, h.cover.X l ⟶ Z.left := fun l => (f l).left
  have hg : ∀ l m, pullback.fst (h.cover.f l) (h.cover.f m) ≫ g l =
      pullback.snd (h.cover.f l) (h.cover.f m) ≫ g m := fun l m => by
    let T : Over B := Over.mk (pullback.fst (h.cover.f l) (h.cover.f m) ≫ (V l).hom)
    let p : T ⟶ V l := Over.homMk (pullback.fst (h.cover.f l) (h.cover.f m)) rfl
    let q : T ⟶ V m := Over.homMk (pullback.snd (h.cover.f l) (h.cover.f m)) (by
      show pullback.snd (j l).left (j m).left ≫ (V m).hom =
        pullback.fst (j l).left (j m).left ≫ (V l).hom
      rw [← Over.w (j m), ← Over.w (j l), pullback.condition_assoc])
    have : IsOpenImmersion (j m).left := h.isOpenImmersion m
    have : IsOpenImmersion p.left :=
      inferInstanceAs (IsOpenImmersion (pullback.fst (j l).left (j m).left))
    exact congrArg CommaMorphism.left (w l m p q (Over.OverMorphism.ext pullback.condition))
  let F : P.left ⟶ Z.left := h.cover.glueMorphisms g hg
  have hι : ∀ l, (j l).left ≫ F = (f l).left := fun l =>
    Scheme.Cover.ι_glueMorphisms h.cover g hg l
  have hF : F ≫ Z.hom = P.hom := h.cover.hom_ext _ _ fun l => by
    show (j l).left ≫ F ≫ Z.hom = (j l).left ≫ P.hom
    rw [← Category.assoc, hι l]
    exact (Over.w (f l)).trans (Over.w (j l)).symm
  exact ⟨Over.homMk F hF, fun l => Over.OverMorphism.ext (hι l)⟩

variable {G : Over B} [GrpObj G]

/-- A point over `U` is a translate of the trivialisation. -/
theorem exists_eq_translate (a : TrivialisedTorsor G (openInclusion U)) {T : Over B}
    (z : T ⟶ a.torsor.tot) (u : T ⟶ Over.mk (U.ι ≫ Y.hom))
    (h : z ≫ a.torsor.proj = u ≫ openInclusion U) :
    ∃ g : T ⟶ G, lift (u ≫ a.triv) g ≫ a.torsor.act = z := by
  refine ⟨a.torsor.isPullback.lift z (u ≫ a.triv) (h.trans ?_) ≫ snd _ _, ?_⟩
  · rw [Category.assoc, a.triv_proj]
  · have e := a.torsor.isPullback.lift_snd z (u ≫ a.triv)
      (h.trans (by rw [Category.assoc, a.triv_proj]))
    conv_rhs => rw [← a.torsor.isPullback.lift_fst z (u ≫ a.triv)
      (h.trans (by rw [Category.assoc, a.triv_proj]))]
    congr 1
    exact CartesianMonoidalCategory.hom_ext _ _ ((lift_fst _ _).trans e.symm) (lift_snd _ _)

/-- Translates of a point by different elements differ. -/
theorem eq_of_translate_eq {P : SchemeTorsor G Y} {T : Over B} {x : T ⟶ P.tot} {g g' : T ⟶ G}
    (h : lift x g ≫ P.act = lift x g' ≫ P.act) : g = g' := by
  have e : lift x g = lift x g' := P.isPullback.hom_ext h (by simp)
  simpa using congrArg (· ≫ snd _ _) e

/-- `F` extends the map carrying the trivialisation of `a` to that of `b`, along `q`. -/
structure IsExtension (a b : TrivialisedTorsor G (openInclusion U)) {D : Over B}
    (q : D ⟶ a.torsor.tot) (F : D ⟶ b.torsor.tot) : Prop where
  /-- It lies over the base. -/
  comp_proj : F ≫ b.torsor.proj = q ≫ a.torsor.proj
  /-- It carries translates of the trivialisation to translates of the trivialisation. -/
  translate : ∀ {T : Over B} (z : T ⟶ D) (u : T ⟶ Over.mk (U.ι ≫ Y.hom)) (g : T ⟶ G),
    lift (u ≫ a.triv) g ≫ a.torsor.act = z ≫ q → lift (u ≫ b.triv) g ≫ b.torsor.act = z ≫ F

/-- Extensions restrict. -/
theorem IsExtension.comp {a b : TrivialisedTorsor G (openInclusion U)} {D D' : Over B}
    {q : D ⟶ a.torsor.tot} {F : D ⟶ b.torsor.tot} (h : IsExtension a b q F) (p : D' ⟶ D) :
    IsExtension a b (p ≫ q) (p ≫ F) :=
  ⟨by rw [Category.assoc, h.comp_proj, Category.assoc], fun z u g hz =>
    (h.translate (z ≫ p) u g (hz.trans (Category.assoc _ _ _).symm)).trans (Category.assoc _ _ _)⟩

/-- An isomorphism on an inverse image gives an extension there. -/
theorem isExtension_pullbackFst
    {a b : TrivialisedTorsor G (openInclusion U)} (w : Y' ⟶ Y)
    (e : (a.pullback w (openRestriction w (le_rfl : w.left ⁻¹ᵁ U ≤ w.left ⁻¹ᵁ U))
        (openRestriction_comp_inclusion w le_rfl)).torsor ⟶
      (b.pullback w (openRestriction w (le_rfl : w.left ⁻¹ᵁ U ≤ w.left ⁻¹ᵁ U))
        (openRestriction_comp_inclusion w le_rfl)).torsor)
    (he : (a.pullback w (openRestriction w (le_rfl : w.left ⁻¹ᵁ U ≤ w.left ⁻¹ᵁ U))
        (openRestriction_comp_inclusion w le_rfl)).triv ≫ e.hom =
      (b.pullback w (openRestriction w (le_rfl : w.left ⁻¹ᵁ U ≤ w.left ⁻¹ᵁ U))
        (openRestriction_comp_inclusion w le_rfl)).triv) :
    IsExtension a b (a.torsor.pullbackFst w) (e.hom ≫ b.torsor.pullbackFst w) := by
  refine ⟨?_, fun {T} z u g hz => ?_⟩
  · rw [Category.assoc, (b.torsor.isPullback_pullbackFst w).w, e.hom_proj_assoc,
      (a.torsor.isPullback_pullbackFst w).w]
  · have hu : (z ≫ (a.torsor.pullback w).proj) ≫ w = u ≫ openInclusion U := by
      rw [Category.assoc, ← (a.torsor.isPullback_pullbackFst w).w, ← Category.assoc, ← hz,
        Category.assoc, a.torsor.act_proj, lift_fst_assoc, Category.assoc, a.triv_proj]
    set v := (isPullback_openRestriction w U).lift (z ≫ (a.torsor.pullback w).proj) u hu
    have key : ∀ c : TrivialisedTorsor G (openInclusion U),
        (lift (v ≫ (c.pullback w (openRestriction w (le_rfl : w.left ⁻¹ᵁ U ≤ w.left ⁻¹ᵁ U))
          (openRestriction_comp_inclusion w le_rfl)).triv) g ≫ (c.torsor.pullback w).act) ≫
            c.torsor.pullbackFst w = lift (u ≫ c.triv) g ≫ c.torsor.act := fun c => by
      rw [Category.assoc, c.torsor.act_pullbackFst, comp_lift_assoc]
      simp only [lift_fst_assoc, lift_snd, Category.assoc, IsPullback.lift_fst]
      rw [← Category.assoc v, IsPullback.lift_snd]
    have hz' : lift (v ≫ (a.pullback w (openRestriction w (le_rfl : w.left ⁻¹ᵁ U ≤ w.left ⁻¹ᵁ U))
        (openRestriction_comp_inclusion w le_rfl)).triv) g ≫ (a.torsor.pullback w).act = z := by
      refine (a.torsor.isPullback_pullbackFst w).hom_ext ((key a).trans hz) ?_
      rw [Category.assoc, SchemeTorsor.act_proj, lift_fst_assoc, Category.assoc,
        IsPullback.lift_snd, IsPullback.lift_fst]
    rw [← key b, ← hz']
    simp only [Category.assoc]
    rw [reassoc_of% e.act_hom, comp_lift_assoc, lift_fst_assoc, lift_snd, Category.assoc, he]

variable [IsAffine G.left]

/-- Maps to a torsor are determined over a flatly dense open. -/
theorem IsFlatlyDense.torsor_hom_ext (hU : IsFlatlyDense U) (Q : SchemeTorsor G Y)
    {D : Over B} (π : D ⟶ Y) [Flat π.left] {f g : D ⟶ Q.tot}
    (hf : f ≫ Q.proj = π) (hg : g ≫ Q.proj = π)
    (e : openInclusion (π.left ⁻¹ᵁ U) ≫ f = openInclusion (π.left ⁻¹ᵁ U) ≫ g) : f = g := by
  set L := Q.isPullback.lift g f (hg.trans hf.symm)
  have h₁ : openInclusion (π.left ⁻¹ᵁ U) ≫ L = openInclusion (π.left ⁻¹ᵁ U) ≫ lift f 1 := by
    refine Q.isPullback.hom_ext ?_ ?_
    · rw [Category.assoc, IsPullback.lift_fst, Category.assoc, Q.action.act_one_point, e]
    · rw [Category.assoc, IsPullback.lift_snd, Category.assoc, lift_fst]
  have h₂ : L ≫ snd _ _ = (1 : D ⟶ G) := by
    refine Over.OverMorphism.ext (hU.hom_ext π.left ?_)
    have h₂' : openInclusion (π.left ⁻¹ᵁ U) ≫ L ≫ snd _ G =
        openInclusion (π.left ⁻¹ᵁ U) ≫ (1 : D ⟶ G) := by
      rw [← Category.assoc, h₁, Category.assoc, lift_snd]
    exact congrArg CommaMorphism.left h₂' 
  have h₃ : L = lift f 1 :=
    CartesianMonoidalCategory.hom_ext _ _ (by rw [IsPullback.lift_snd, lift_fst])
      (by rw [h₂, lift_snd])
  have h₄ := congrArg (· ≫ Q.act) h₃
  rwa [IsPullback.lift_fst, Q.action.act_one_point, eq_comm] at h₄

/-- **Rigidity**: maps to a torsor trivialised on a flatly dense open are determined over it. -/
theorem eq_of_agree (hU : IsFlatlyDense U) (b : TrivialisedTorsor G (openInclusion U))
    {D : Over B} (π : D ⟶ Y) [Flat π.left] {f g : D ⟶ b.torsor.tot}
    (hf : f ≫ b.torsor.proj = π) (hg : g ≫ b.torsor.proj = π)
    (e : openInclusion (π.left ⁻¹ᵁ U) ≫ f = openInclusion (π.left ⁻¹ᵁ U) ≫ g) : f = g :=
  hU.torsor_hom_ext b.torsor π hf hg e

/-- Extensions along one map agree. -/
theorem IsExtension.unique (hU : IsFlatlyDense U) {a b : TrivialisedTorsor G (openInclusion U)}
    {D : Over B} {q : D ⟶ a.torsor.tot} [Flat (q ≫ a.torsor.proj).left] {F F' : D ⟶ b.torsor.tot}
    (h : IsExtension a b q F) (h' : IsExtension a b q F') : F = F' := by
  refine eq_of_agree hU b (q ≫ a.torsor.proj) h.comp_proj h'.comp_proj ?_
  obtain ⟨g, hg⟩ := exists_eq_translate a (openInclusion ((q ≫ a.torsor.proj).left ⁻¹ᵁ U) ≫ q)
    (openRestriction (q ≫ a.torsor.proj) le_rfl)
    ((Category.assoc _ _ _).trans (openRestriction_comp_inclusion _ le_rfl).symm)
  exact (h.translate _ _ g hg).symm.trans (h'.translate _ _ g hg)

/-- An extension along the identity identifies the classes. -/
theorem toClass_eq_of_isExtension (hU : IsFlatlyDense U)
    {a b : TrivialisedTorsor G (openInclusion U)} {F : a.torsor.tot ⟶ b.torsor.tot}
    (h : IsExtension a b (𝟙 _) F) : a.toClass = b.toClass := by
  have : Flat (a.torsor.act ≫ a.torsor.proj).left := by
    have := a.torsor.flat
    have : Flat a.torsor.act.left := MorphismProperty.of_isPullback
      ((a.torsor.isPullback.map (Over.forget B))).flip a.torsor.flat
    rw [Over.comp_left]
    infer_instance
  have h₂ : IsExtension a b a.torsor.act (lift (fst _ _ ≫ F) (snd _ _) ≫ b.torsor.act) := by
    refine ⟨?_, fun z u g hz => ?_⟩
    · rw [Category.assoc, b.torsor.act_proj, lift_fst_assoc, Category.assoc, h.comp_proj,
        Category.id_comp, a.torsor.act_proj]
    · obtain ⟨g₀, hg₀⟩ := exists_eq_translate a (z ≫ fst _ _) u (by
        rw [Category.assoc, ← a.torsor.act_proj, ← Category.assoc, ← hz, Category.assoc,
          a.torsor.act_proj, lift_fst_assoc, Category.assoc, a.triv_proj])
      have hg : g = g₀ * (z ≫ snd _ _) := by
        refine eq_of_translate_eq (x := u ≫ a.triv) (P := a.torsor) (hz.trans ?_)
        rw [a.torsor.action.act_mul, hg₀, ← comp_lift, lift_fst_snd, Category.comp_id]
      have hF := h.translate (z ≫ fst _ _) u g₀ (hg₀.trans (Category.comp_id _).symm)
      rw [hg, b.torsor.action.act_mul, hF, comp_lift_assoc, Category.assoc]
  let ψ : a.torsor ⟶ b.torsor :=
    { hom := F
      hom_proj := h.comp_proj.trans (Category.id_comp _)
      act_hom := (Category.comp_id a.torsor.act ▸ h.comp a.torsor.act).unique hU h₂ }
  refine TrivialisedTorsor.toClass_eq_iff.2 ⟨asIso ψ, ?_⟩
  have ht := h.translate a.triv (𝟙 _) 1
    (by rw [Category.id_comp, a.torsor.action.act_one_point, Category.comp_id])
  rwa [Category.id_comp, b.torsor.action.act_one_point, eq_comm] at ht

/-- **Classes trivialised on a flatly dense open are determined on an open cover.** -/
theorem eq_of_pullbackOpen_openFamily (hU : IsFlatlyDense U) {L : Type v} {V : L → Over B}
    {j : ∀ l, V l ⟶ Y} (h : IsOpenFamily j)
    {c c' : TrivialisedTorsor.Class G (openInclusion U)}
    (hc : ∀ l, c.pullbackOpen (j l) (le_rfl : (j l).left ⁻¹ᵁ U ≤ (j l).left ⁻¹ᵁ U) =
      c'.pullbackOpen (j l) le_rfl) : c = c' := by
  obtain ⟨a, rfl⟩ := TrivialisedTorsor.exists_toClass_eq c
  obtain ⟨b, rfl⟩ := TrivialisedTorsor.exists_toClass_eq c'
  choose e he using fun l => TrivialisedTorsor.toClass_eq_iff.1 (hc l)
  have hE := fun l => isExtension_pullbackFst (j l) (e l).hom (he l)
  have hq : IsOpenFamily fun l => a.torsor.pullbackFst (j l) :=
    h.of_isPullback fun l => a.torsor.isPullback_pullbackFst (j l)
  obtain ⟨F, hF⟩ := hq.exists_desc_overlaps (fun l => (e l).hom.hom ≫ b.torsor.pullbackFst (j l))
    fun l m T p q _ hpq => by
      have : Flat ((p ≫ a.torsor.pullbackFst (j l)) ≫ a.torsor.proj).left := by
        have := a.torsor.flat
        have := hq.isOpenImmersion l
        simp only [Over.comp_left]
        infer_instance
      exact ((hE l).comp p).unique hU (hpq ▸ (hE m).comp q)
  refine toClass_eq_of_isExtension hU (F := F) ⟨?_, fun {T} z u g hz => ?_⟩
  · rw [Category.id_comp]
    refine hq.hom_ext fun l => ?_
    rw [reassoc_of% hF l]
    exact (Category.assoc _ _ _).symm.trans (hE l).comp_proj
  · rw [Category.comp_id] at hz
    have hT : IsOpenFamily fun l => pullback.fst z (a.torsor.pullbackFst (j l)) :=
      hq.of_isPullback fun l => IsPullback.of_hasPullback z _
    refine hT.hom_ext fun l => ?_
    have := (hE l).translate (pullback.snd z (a.torsor.pullbackFst (j l)))
      (pullback.fst _ _ ≫ u) (pullback.fst _ _ ≫ g)
      ((by rw [comp_lift_assoc, Category.assoc] :
          lift ((pullback.fst z (a.torsor.pullbackFst (j l)) ≫ u) ≫ a.triv) (pullback.fst _ _ ≫ g) ≫
            a.torsor.act = pullback.fst _ _ ≫ lift (u ≫ a.triv) g ≫ a.torsor.act).trans
        ((congrArg (pullback.fst _ _ ≫ ·) hz).trans pullback.condition))
    rw [← hF l, ← pullback.condition_assoc] at this
    rw [← this, comp_lift_assoc, Category.assoc]

end BeilinsonDrinfeldGrassmannian
