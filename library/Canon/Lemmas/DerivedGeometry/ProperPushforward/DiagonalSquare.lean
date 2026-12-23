import Canon.Lemmas.CategoryTheory.Adjunction.ExchangeEquivalence
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# The square of a fibre product, with one factor replaced by an equivalent one

The fibre product of `f : X ⟶ Y` with itself commutes strictly only through the path replacement
`X̃` of `f`.  If `S : X ⥤ X̃` is a monoidal equivalence under `Y`, the strict square gives a square
`π ⋙ q ≅ π ⋙ p` of the two projections to `X` with a monoidal isomorphism, and both exchange maps
of the new square are invertible when those of the strict one are.

## Main results

* `ProperPushforward.exists_square_of_equivalence`: the square.
-/

noncomputable section

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

namespace ProperPushforward

variable {K : Type u₁} [Category.{v₁} K] [MonoidalCategory K]
  {X : Type u₂} [Category.{v₂} X] [MonoidalCategory X]
  {X' : Type u₃} [Category.{v₃} X'] [MonoidalCategory X']
  {T : Type u₄} [Category.{v₄} T] [MonoidalCategory T]
  {π : K ⥤ X} [π.Monoidal] {π' : K ⥤ X'} [π'.Monoidal] {S : X ⥤ X'} [S.Monoidal]
  {q p : X ⥤ T} [q.Monoidal] [p.Monoidal] {r : X' ⥤ T} [r.Monoidal]

/-- A monoidal comparison that becomes monoidal after a faithful monoidal functor is monoidal. -/
theorem isMonoidal_of_whiskerRight_faithful {F G : K ⥤ X} [F.Monoidal] [G.Monoidal] (t : F ⟶ G)
    (I : X ⥤ X') [I.Monoidal] [I.Faithful]
    [NatTrans.IsMonoidal (Functor.whiskerRight t I)] : NatTrans.IsMonoidal t where
  unit := by
    apply I.map_injective
    have h := NatTrans.IsMonoidal.unit (τ := Functor.whiskerRight t I)
    simp only [Functor.LaxMonoidal.comp_ε, Functor.whiskerRight_app, Category.assoc,
      ← I.map_comp] at h
    exact (cancel_epi (ε I)).1 h
  tensor a b := by
    apply I.map_injective
    have h := NatTrans.IsMonoidal.tensor (τ := Functor.whiskerRight t I) a b
    simp only [Functor.LaxMonoidal.comp_μ, Functor.whiskerRight_app, Category.assoc,
      ← I.map_comp] at h
    rw [μ_natural_assoc, ← I.map_comp] at h
    exact (cancel_epi (μ I (F.obj a) (F.obj b))).1 h

variable {Γ : X ⥤ K} (adjπ : π ⊣ Γ) {Γ' : X' ⥤ K} (adjπ' : π' ⊣ Γ')
  {p' : T ⥤ X} (adjp : p ⊣ p') {q' : T ⥤ X} (adjq : q ⊣ q') {r' : T ⥤ X'} (adjr : r ⊣ r')

/-- **The square with both projections to `X`.** -/
theorem exists_square_of_equivalence [S.IsEquivalence] (u : π' ≅ π ⋙ S)
    [NatTrans.IsMonoidal u.hom] (θ : q ≅ S ⋙ r) [NatTrans.IsMonoidal θ.hom]
    (sq : π ⋙ p ≅ π' ⋙ r) [NatTrans.IsMonoidal sq.hom]
    (hp : ∀ a, IsIso (adjπ'.exchangeMap adjp sq.hom a))
    (hr : ∀ a, IsIso (adjπ.exchangeMap adjr sq.inv a)) :
    ∃ w : π ⋙ q ≅ π ⋙ p, NatTrans.IsMonoidal w.hom ∧
      (∀ a, IsIso (adjπ.exchangeMap adjp w.inv a)) ∧
      ∀ a, IsIso (adjπ.exchangeMap adjq w.hom a) := by
  let w : π ⋙ q ≅ π ⋙ p :=
    Functor.isoWhiskerLeft π θ ≪≫ (Functor.associator π S r).symm ≪≫
      Functor.isoWhiskerRight u.symm r ≪≫ sq.symm
  have hw : NatTrans.IsMonoidal w.hom := by
    dsimp only [w, Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerLeft_hom,
      Functor.isoWhiskerRight_hom]
    infer_instance
  refine ⟨w, hw, fun a => ?_, fun b => ?_⟩
  · let e₁ : π ⋙ p ⟶ π ⋙ S ⋙ r :=
      sq.hom ≫ Functor.whiskerRight u.hom r ≫ (Functor.associator π S r).hom
    have h₁ : IsIso (adjπ.exchangeMap adjp e₁ a) := by
      refine (Adjunction.isIso_exchangeMap_iff_of_universal_counit adjπ' adjp sq.hom
        (u.hom.app _ ≫ S.map (adjπ.counit.app a)) (adjp.counit.app _) (fun V => ?_) (fun V => ?_)
        (adjπ.exchangeMap adjp e₁ a) ?_).1 (hp (S.obj a))
      · simpa using bijective_transport_counit adjπ (Functor.leftUnitor π' ≪≫ u) a V
      · exact adjp.bijective_map_comp_counit (r.obj (S.obj a)) V
      · refine ((adjp.homEquiv_counit _ _ _).symm.trans
          ((adjp.homEquiv _ _).symm_apply_apply _)).trans ?_
        simp [e₁]
    refine (Adjunction.isIso_exchangeMap_iff_of_natIso adjπ adjp e₁ θ.symm w.inv
      (fun K' => ?_) a).2 h₁
    simp [w, e₁]
  · refine (isIso_iff_of_reflects_iso _ S).1 ?_
    have h : IsIso (u.hom.app (Γ.obj b) ≫ S.map (adjπ.exchangeMap adjq w.hom b)) := by
      refine (Adjunction.isIso_exchangeMap_iff_of_universal_counit adjπ adjr sq.inv
        (adjπ.counit.app b) (θ.inv.app _ ≫ adjq.counit.app (p.obj b))
        (adjπ.bijective_map_comp_counit b) (fun V => ?_) _ ?_).1 (hr b)
      · let i := S.objObjPreimageIso V
        let eV : (S.objPreimage V ⟶ q'.obj (p.obj b)) ≃ (V ⟶ S.obj (q'.obj (p.obj b))) :=
          (Functor.FullyFaithful.ofFullyFaithful S).homEquiv.trans i.homFromEquiv
        have hb := (((θ.app (S.objPreimage V)).homFromEquiv (Z := p.obj b)).trans
          (r.mapIso i).homFromEquiv).bijective.comp
            (adjq.bijective_map_comp_counit (p.obj b) (S.objPreimage V))
        refine (Function.Bijective.of_comp_iff _ eV.bijective).1 ?_
        dsimp only [Functor.id_obj, Functor.comp_obj] at hb ⊢
        convert hb using 1
        funext z
        have hn := θ.inv.naturality z
        dsimp only [Functor.comp_obj, Functor.comp_map] at hn
        simp [eV, reassoc_of% hn]
      · have hn := θ.inv.naturality (adjπ.exchangeMap adjq w.hom b)
        dsimp only [Functor.comp_obj, Functor.comp_map] at hn
        have hd : q.map (adjπ.exchangeMap adjq w.hom b) ≫ adjq.counit.app (p.obj b) =
            w.hom.app (Γ.obj b) ≫ p.map (adjπ.counit.app b) :=
          (adjq.homEquiv_counit _ _ _).symm.trans ((adjq.homEquiv _ _).symm_apply_apply _)
        dsimp only [Functor.id_obj, Functor.comp_obj] at hd
        rw [r.map_comp, Category.assoc]
        dsimp only [Functor.id_obj, Functor.comp_obj] at hn ⊢
        rw [reassoc_of% hn, hd]
        simp [w, ← Functor.map_comp_assoc]
    exact (isIso_comp_left_iff _ _).1 h

end ProperPushforward

end
