/-
Moving endomorphisms of an arrow along a span, with whiskering factors moving back.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.WhiskerFactor

/-!
# Transfer along a span

Along a span of maps that are fully faithful on arrows and equivalences on endomorphisms of
arrows, the endomorphisms of an arrow at one end are those of an arrow at the other, composites
and identities of classes corresponding. A whiskering factor at the second end gives one at the
first.

* `HigherFusion.KeepsClasses`: functors keeping composites and identities of classes.
* `HigherFusion.exists_span_transfer`: along a span.
* `HigherFusion.exists_iso_transfer`: along an isomorphism.
-/

universe u₁ v₁

open CategoryTheory HigherCat HigherCat.NUpleSimplicialSpace BraidedDualizability.Reading
open CobordismLow.DimensionTwo.DualPart

noncomputable section

namespace HigherFusion

variable {n : ℕ} {X₁ X₂ X₃ Y : NUpleSimplicialSpace.{0} (n + 3)}

/-- A functor between endomorphisms of arrows keeps composites and identities of their classes. -/
def KeepsClasses {x z : X₁.Obj} {W : (X₁.homSpace x z).Obj} {x' z' : X₂.Obj}
    {W' : (X₂.homSpace x' z').Obj} (T : hoCat ((X₁.homSpace x z).homSpace W W) ⥤
      hoCat ((X₂.homSpace x' z').homSpace W' W')) : Prop :=
  (∀ t t' t'', hoCat.homMk t.as ≫ hoCat.homMk t'.as = hoCat.homMk t''.as →
      hoCat.homMk (T.obj t).as ≫ hoCat.homMk (T.obj t').as = hoCat.homMk (T.obj t'').as) ∧
    ∀ t, hoCat.homMk t.as = 𝟙 (hoCat.mk W) → hoCat.homMk (T.obj t).as = 𝟙 (hoCat.mk W')

/-- Such functors compose. -/
theorem KeepsClasses.comp {x z : X₁.Obj} {W : (X₁.homSpace x z).Obj} {x' z' : X₂.Obj}
    {W' : (X₂.homSpace x' z').Obj} {x'' z'' : X₃.Obj} {W'' : (X₃.homSpace x'' z'').Obj}
    {T : hoCat ((X₁.homSpace x z).homSpace W W) ⥤ hoCat ((X₂.homSpace x' z').homSpace W' W')}
    {T' : hoCat ((X₂.homSpace x' z').homSpace W' W') ⥤
      hoCat ((X₃.homSpace x'' z'').homSpace W'' W'')}
    (h : KeepsClasses T) (h' : KeepsClasses T') : KeepsClasses (T ⋙ T') :=
  ⟨fun _ _ _ e => h'.1 _ _ _ (h.1 _ _ _ e), fun _ e => h'.2 _ (h.2 _ e)⟩

/-- Conjugation keeps classes, and factors move back along it. -/
theorem exists_iso_transfer (hX₁ : IsCompleteNFoldSegal X₁) {x z : X₁.Obj}
    {W W' : (X₁.homSpace x z).Obj} (j : hoCat.mk W ≅ hoCat.mk W') :
    ∃ T : hoCat ((X₁.homSpace x z).homSpace W W) ⥤ hoCat ((X₁.homSpace x z).homSpace W' W'),
      T.IsEquivalence ∧ KeepsClasses T ∧
        ∀ {S : Type u₁} [Category.{v₁} S] {y : X₁.Obj} {r : (X₁.homSpace x y).Obj}
          {π : (X₁.homSpace y z).Obj} {G : S ⥤ hoCat ((X₁.homSpace x z).homSpace W W)}
          {G' : S ⥤ hoCat ((X₁.homSpace x z).homSpace W' W')},
          (∀ s, Nonempty (T.obj (G.obj s) ≅ G'.obj s)) → HasWhiskerFactor hX₁ G' r π →
            HasWhiskerFactor hX₁ G r π := by
  have hS := isCompleteNFoldSegal_homSpace hX₁ x z
  obtain ⟨T, hT, hT'⟩ := exists_conjFunctor hS j.inv j.hom
  refine ⟨T, hT inferInstance inferInstance, ⟨fun t t' t'' e => ?_, fun t e => ?_⟩,
    fun {S _ y r π G G'} hG h => h.congr (Iso.refl _) (Iso.refl _) j.symm fun s => ?_⟩
  · rw [hT', hT', hT', ← e]
    simp
  · rw [hT', e]
    simp
  · obtain ⟨i⟩ := hG s
    rw [← homMk_eq_of_iso hS i, hT']
    simp

/-- **Along a span.** The endomorphisms of `W₁`, identified with the first image of `W`, are
those of the second image, and whiskering factors move back. -/
theorem exists_span_transfer (hY : IsCompleteNFoldSegal Y) (hX₁ : IsCompleteNFoldSegal X₁)
    (hX₂ : IsCompleteNFoldSegal X₂) (g : Y ⟶ X₁) (h : Y ⟶ X₂) {x z : Y.Obj}
    [(hoCat.map (homSpaceMap g x z)).Faithful] [(hoCat.map (homSpaceMap h x z)).Full]
    [(hoCat.map (homSpaceMap h x z)).Faithful] {W : (Y.homSpace x z).Obj}
    [(endImage g W).IsEquivalence] [(endImage h W).IsEquivalence]
    {W₁ : (X₁.homSpace (objMap g x) (objMap g z)).Obj}
    (j : hoCat.mk (objMap (homSpaceMap g x z) W) ≅ hoCat.mk W₁) :
    ∃ T : hoCat ((X₁.homSpace (objMap g x) (objMap g z)).homSpace W₁ W₁) ⥤
        hoCat ((X₂.homSpace (objMap h x) (objMap h z)).homSpace (objMap (homSpaceMap h x z) W)
          (objMap (homSpaceMap h x z) W)),
      T.IsEquivalence ∧ KeepsClasses T ∧
        ∀ {S : Type u₁} [Category.{v₁} S] {y : Y.Obj} {r : (Y.homSpace x y).Obj}
          {π : (Y.homSpace y z).Obj} [(endImage g r).IsEquivalence]
          [(endImage h r).IsEquivalence]
          {G : S ⥤ hoCat ((X₁.homSpace (objMap g x) (objMap g z)).homSpace W₁ W₁)}
          {G' : S ⥤ hoCat ((X₂.homSpace (objMap h x) (objMap h z)).homSpace
            (objMap (homSpaceMap h x z) W) (objMap (homSpaceMap h x z) W))},
          (∀ s, Nonempty (T.obj (G.obj s) ≅ G'.obj s)) →
            HasWhiskerFactor hX₂ G' (objMap (homSpaceMap h x y) r)
              (objMap (homSpaceMap h y z) π) →
            HasWhiskerFactor hX₁ G (objMap (homSpaceMap g x y) r)
              (objMap (homSpaceMap g y z) π) := by
  have hS := isCompleteNFoldSegal_homSpace hX₁ (objMap g x) (objMap g z)
  obtain ⟨Φ, hΦ, hΦ'⟩ := exists_conjFunctor hS j.hom j.inv
  have := hΦ inferInstance inferInstance
  let E := endImage g W
  let F := endImage h W
  have hE : ∀ t, hoCat.homMk (Φ.obj t).as =
      (hoCat.map (homSpaceMap g x z)).map (hoCat.homMk (E.inv.obj (Φ.obj t)).as) := fun t =>
    (homMk_eq_of_iso hS (E.asEquivalence.counitIso.app (Φ.obj t))).symm.trans
      (hoCat.map_map_homMk (homSpaceMap g x z) _).symm
  have hF : ∀ t : hoCat ((Y.homSpace x z).homSpace W W), hoCat.homMk (F.obj t).as =
      (hoCat.map (homSpaceMap h x z)).map (hoCat.homMk t.as) := fun t =>
    (hoCat.map_map_homMk (homSpaceMap h x z) t.as).symm
  refine ⟨(Φ ⋙ E.inv) ⋙ F, inferInstance, ⟨fun t t' t'' e => ?_, fun t e => ?_⟩,
    fun {S _ y r π _ _ G G'} hG hfac => ?_⟩
  · change hoCat.homMk (F.obj _).as ≫ hoCat.homMk (F.obj _).as = hoCat.homMk (F.obj _).as
    rw [hF, hF, hF]
    refine ((hoCat.map (homSpaceMap h x z)).map_comp _ _).symm.trans
      (congrArg _ ((hoCat.map (homSpaceMap g x z)).map_injective ?_))
    refine ((hoCat.map (homSpaceMap g x z)).map_comp _ _).trans ?_
    refine (congrArg₂ (· ≫ ·) ((hE t).symm.trans (hΦ' t)) ((hE t').symm.trans (hΦ' t'))).trans
      (Eq.trans ?_ ((hE t'').symm.trans (hΦ' t'')).symm)
    rw [← e]
    exact (j.symm.conj_comp _ _).symm
  · change hoCat.homMk (F.obj _).as = _
    refine (hF _).trans ((congrArg _ ((hoCat.map (homSpaceMap g x z)).map_injective ?_)).trans
      ((hoCat.map (homSpaceMap h x z)).map_id _))
    refine Eq.trans ?_ ((hoCat.map (homSpaceMap g x z)).map_id _).symm
    refine ((hE t).symm.trans (hΦ' t)).trans ?_
    rw [e]
    exact j.symm.conj_id
  have h₀ : HasWhiskerFactor hY ((G ⋙ Φ) ⋙ E.inv) r π :=
    HasWhiskerFactor.of_map (hX := hY) hX₂ h (hfac.precomp (𝟭 S) fun s =>
      (hG s).elim fun i => homMk_eq_of_iso (isCompleteNFoldSegal_homSpace hX₂ _ _) i)
  refine (h₀.map hX₁ g).congr (Iso.refl _) (Iso.refl _) j fun s => ?_
  have e := homMk_eq_of_iso hS (E.asEquivalence.counitIso.app (Φ.obj (G.obj s)))
  change _ = j.inv ≫ hoCat.homMk (E.obj (E.inv.obj (Φ.obj (G.obj s)))).as ≫ j.hom
  refine Eq.trans ?_ (congrArg (fun m => j.inv ≫ m ≫ j.hom) (e.trans (hΦ' _)).symm)
  simp

end HigherFusion

end
