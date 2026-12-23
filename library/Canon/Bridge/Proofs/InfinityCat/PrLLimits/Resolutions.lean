import Canon.Bridge.Proofs.InfinityCat.PrLLimits.Preimage
import Canon.Lemmas.InfinityCat.PresentableGenerators.Generators
import Canon.InfinityCat.PresentableCategory
import Canon.Lemmas.InfinityCat.LocalObjects.CompactEnds
import Canon.Lemmas.InfinityCat.RightAdjointAccessible.Presentable

/-!
# Closed detecting sets have sequential resolutions

A small set of compact objects that detects invertible edges and is closed under colimits of
diagrams with fewer than `κ` cells, `κ` uncountable, has sequential resolutions: in the small
model of its objects over `x` a sequence has an edge to a vertex over the colimit of the
sequence.

## Main results

* `InfinityCat.hasSequentialResolutions_of_detecting`
* `InfinityCat.exists_sequentialResolutions`: generators with compact images under two functors.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

/-- The natural numbers have countably many simplices. -/
theorem hasCardinalLT_natNerve {κ : Cardinal.{w}} (hκ : Cardinal.aleph0 < κ) :
    HasCardinalLT (Σ n, natNerve.{u}.nonDegenerate n) κ := by
  have : Countable (Σ n, natNerve.{u}.nonDegenerate n) := by
    have : ∀ n, Countable (natNerve.{u}.nonDegenerate n) := fun n =>
      Function.Injective.countable
        (f := fun (s : natNerve.{u}.nonDegenerate n) (i : Fin (n + 1)) => (s.1.obj i).down)
        fun _ _ h => Subtype.ext (CategoryTheory.Functor.ext
          (fun i => ULift.ext _ _ (congrFun h i)) fun _ _ _ => Subsingleton.elim _ _)
    infer_instance
  exact
    ((Cardinal.lift_le_aleph0.2 Cardinal.mk_le_aleph0).trans_lt (Cardinal.aleph0_lt_lift.2 hκ))

/-- **A closed detecting set of compact objects has sequential resolutions.** -/
theorem hasSequentialResolutions_of_detecting {C : SSet.{u}} [Quasicategory C]
    {κ : Cardinal.{w}} (hκ : κ.IsRegular) (hκ' : Cardinal.aleph0 < κ)
    (hfill : HasSmallFillers.{w} C)
    (hcolim : ∀ K : SSet.{u}, (∀ d, Small.{w} (K.obj d)) → HasColimitsOfShape K C)
    (S : Set (C _⦋0⦌)) [Small.{w} S] (hS : ∀ s ∈ S, SSet.IsCardinalCompact.{w} κ s)
    (hclosed : ∀ (N : SSet.{u}), HasCardinalLT (Σ n, N.nonDegenerate n) κ →
      ∀ p : N ⟶ C, (∀ k, p.app _ k ∈ S) →
        ∃ (h : N ⊗ Δ[1] ⟶ C) (x : C _⦋0⦌), ι₀ ≫ h = p ∧ IsColimitCocone h x ∧ x ∈ S)
    (hdet : DetectsInvertible S) : HasSequentialResolutions κ S := fun x => by
  obtain ⟨J, h, hJ, hJfilt, hJS, hrep, hedge, h₀, hh⟩ :=
    exists_model_of_detecting hκ hfill hcolim S hS hclosed hdet x
  let q := J.ι ≫ overObjects.base (𝟙 C) x
  obtain ⟨c, hc, hcx⟩ := exists_coconeCylinder_eq (p := q) h x h₀ hh.1
  refine ⟨(J : SSet.{u}), hJ, q, c, hJfilt, hJS, IsColimitCocone.sset (by rw [hc, hcx]; exact hh),
    hcx, fun m => ?_⟩
  have := overObjects.quasicategory (𝟙 C) x
  let base := overObjects.base (𝟙 C) x
  have sq : IsPullback base (pullback.snd (𝟙 C) (altSliceOver.forget (SSet.yonedaEquiv.symm x)))
      (𝟙 C) (altSliceOver.forget (SSet.yonedaEquiv.symm x)) := IsPullback.of_hasPullback _ _
  obtain ⟨g₀, y₀, hg₀, hg, hy₀⟩ :=
    hclosed natNerve (hasCardinalLT_natNerve hκ') (m ≫ q) fun k => hJS _
  obtain ⟨g, y, hgp, hgR, -, hy⟩ := exists_isColimitCocone_of_isPullback sq (m ≫ J.ι)
    (hg₀.trans (Category.assoc _ _ _).symm) hg (by rw [Category.comp_id]; exact hg)
  obtain ⟨v, ε, ⟨I⟩⟩ := hrep y (hy.symm ▸ hy₀)
  obtain ⟨c₀, hc₀, hc₁, hcls⟩ := MapEdge.exists_cls_eq
    (MapEdge.cls g₀ hg₀ hg.1 ≫ constCls natNerve.{u} ((ε.map base).ofEq hy rfl))
  refine ⟨v, c₀, ?_, hc₀, hg.of_cls_comp_constCls_eq hg₀ hg.1 hc₀ hc₁ _
    (isInvertibleEdge_of_edge_eq (f := ε.map base) rfl
      (IsInvertibleEdge.map ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩ base)) hcls.symm⟩
  let a : Edge (m.app _ (natVertex 0)).1 y :=
    (MapEdge.component g hgp hgR.1 (natVertex 0)).ofEq rfl (SSet.const_app_vertex _ _)
  obtain ⟨b, -⟩ := exists_compStruct a ε
  exact hedge _ v b

/-- A presentable quasicategory with two cocontinuous functors to presentable ones has, for a
regular cardinal above a given one, compact generators with compact images that have sequential
resolutions. -/
theorem exists_sequentialResolutions {M A B : SSet.{u}} [Quasicategory M] [Quasicategory A]
    [Quasicategory B] (hM : IsPresentable.{w} M) (hA : IsPresentable.{w} A)
    (hB : IsPresentable.{w} B) {a : M ⟶ A} {b : M ⟶ B} (ha : SSet.PreservesSmallColimits.{w} a)
    (hb : SSet.PreservesSmallColimits.{w} b) (κ₀ : Cardinal.{w}) :
    ∃ (κ : Cardinal.{w}) (G : Set (M _⦋0⦌)), κ.IsRegular ∧ κ₀ ≤ κ ∧ Small.{w} G ∧
      (∀ g ∈ G, SSet.IsCardinalCompact.{w} κ g) ∧
      (∀ g ∈ G, SSet.IsCardinalCompact.{w} κ (a.app _ g)) ∧
      (∀ g ∈ G, SSet.IsCardinalCompact.{w} κ (b.app _ g)) ∧ HasSequentialResolutions κ G := by
  obtain ⟨κ₁, S, -, hS, hSc, hdet⟩ := IsPresentable.exists_detecting hM.sset
  obtain ⟨κ₂, -, hκ₂, haS⟩ := exists_cardinal_isCardinalCompact hA.sset
    (fun s : S => a.app _ s.1) (max (Order.succ Cardinal.aleph0) (max κ₀ κ₁))
  obtain ⟨κ, hκ, hκ₂₃, hbS⟩ := exists_cardinal_isCardinalCompact hB.sset
    (fun s : S => b.app _ s.1) κ₂
  have hfill := hasSmallFillers_of_locallySmall hM.2.1
  have hcolim : ∀ K : SSet.{u}, (∀ d, Small.{w} (K.obj d)) → HasColimitsOfShape K M :=
    fun K hK => hasColimitsOfShape_of_isCocomplete hM.1 hK
  obtain ⟨G, hG, hSG, hGP, hclosed⟩ := exists_small_colimitClosed hκ hfill hcolim
    {g | SSet.IsCardinalCompact.{w} κ g ∧ SSet.IsCardinalCompact.{w} κ (a.app _ g) ∧
      SSet.IsCardinalCompact.{w} κ (b.app _ g)}
    (fun N hN h x hh hk => by
      have hN' := small_obj_of_hasCardinalLT hN
      exact ⟨hh.isCardinalCompact hκ hN fun k => (hk k).1,
        ((preservesSmallColimits_iff a).1 ha N hN' _ _ hh).isCardinalCompact hκ hN
          fun k => (hk k).2.1,
        ((preservesSmallColimits_iff b).1 hb N hN' _ _ hh).isCardinalCompact hκ hN
          fun k => (hk k).2.2⟩) S fun s hs =>
      ⟨isCardinalCompact_of_le (((le_max_right _ _).trans (le_max_right _ _)).trans
          (hκ₂.trans hκ₂₃)) (hSc s hs),
        isCardinalCompact_of_le hκ₂₃ (haS ⟨s, hs⟩), hbS ⟨s, hs⟩⟩
  exact ⟨κ, G, hκ, ((le_max_left _ _).trans (le_max_right _ _)).trans (hκ₂.trans hκ₂₃), hG,
    fun g hg => (hGP hg).1, fun g hg => (hGP hg).2.1, fun g hg => (hGP hg).2.2,
    hasSequentialResolutions_of_detecting hκ
      ((Order.lt_succ _).trans_le ((le_max_left _ _).trans (hκ₂.trans hκ₂₃))) hfill hcolim G
      (fun g hg => (hGP hg).1) hclosed fun _ _ e he => hdet e fun s hs => he s (hSG hs)⟩

end InfinityCat
