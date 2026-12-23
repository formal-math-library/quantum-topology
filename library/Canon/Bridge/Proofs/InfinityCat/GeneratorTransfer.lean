import Canon.Bridge.Proofs.InfinityCat.IndCompletion.Invariance
import Canon.Lemmas.InfinityCat.ColimitVertexMove
import Canon.Lemmas.InfinityCat.ExactOfPreservesColimits
import Canon.Lemmas.InfinityCat.Stable.ExactAdjoint
import Canon.Lemmas.SSet.NerveSquare

/-!
# Generators along equivalences

An object generates a quasicategory under small colimits and fibres if every property closed
under both that holds at it holds everywhere.  Then so does every object with an image isomorphic
to it along an equivalence: this is how the unit generates quasi-coherent sheaves on an affine.

## Main results

* `InfinityCat.prop_of_vertexIso_of_closed`: properties closed under colimits pass along
  isomorphisms.
* `InfinityCat.forall_of_generator_of_isEquivalence`: the transfer.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

/-- A property closed under small colimits passes along isomorphisms in the homotopy category. -/
theorem prop_of_vertexIso_of_closed {K : SSet.{u}} [Quasicategory K] (P : K _⦋0⦌ → Prop)
    (hcolim : ∀ (J : SSet.{u}) (_ : ∀ n, Small.{w} (J.obj n)) (p : J ⟶ K)
      (c : (coconeSpace p) _⦋0⦌), (∀ v : J _⦋0⦌, P (p.app _ v)) → SSet.IsColimitCocone c →
        P (coconeApex c))
    {a b : K _⦋0⦌} (i : hoObj a ≅ hoObj b) (ha : P a) : P b := by
  obtain ⟨e, he⟩ := TwoCells.exists_homMk_eq i.hom
  obtain ⟨c, hc, rfl⟩ := exists_isColimitCocone_point
    ((isInvertibleEdge_iff_isIso_class e).2 (he ▸ i.isIso_hom))
  exact hcolim _ (fun _ => inferInstance) _ c (fun v => (SSet.const_app_vertex a v).symm ▸ ha) hc

attribute [local instance] Adjunction.quasicategory_obj TwoCells.homCategoryQCat

/-- **Generators pass along equivalences.** -/
theorem forall_of_generator_of_isEquivalence {K M : SSet.QCat.{u}} {E : K ⟶ M}
    (hE : IsEquivalence E.hom) (hK : ∃ z, SSet.IsZeroVertex K.obj z) (z₀ : K.obj _⦋0⦌)
    (m₀ : M.obj _⦋0⦌) (i₀ : hoObj (E.hom.app _ z₀) ≅ hoObj m₀)
    (hM : ∀ Q : M.obj _⦋0⦌ → Prop, Q m₀ →
      (∀ (J : SSet.{u}) (_ : ∀ n, Small.{w} (J.obj n)) (p : J ⟶ M.obj)
        (c : (coconeSpace p) _⦋0⦌), (∀ v : J _⦋0⦌, Q (p.app _ v)) → SSet.IsColimitCocone c →
          Q (coconeApex c)) →
      (∀ (a b z y : M.obj _⦋0⦌) (f'' : Edge a z) (g : Edge z y) (g'' : Edge a b) (f : Edge b y)
        (h : Edge a y) (τ₁ : Edge.CompStruct f'' g h) (τ₂ : Edge.CompStruct g'' f h),
        SSet.IsZeroVertex M.obj z → SSet.IsPullbackSquare τ₁ τ₂ → Q b → Q y → Q a) →
      ∀ y, Q y)
    (P : K.obj _⦋0⦌ → Prop) (h0 : P z₀)
    (hcolim : ∀ (J : SSet.{u}) (_ : ∀ n, Small.{w} (J.obj n)) (p : J ⟶ K.obj)
      (c : (coconeSpace p) _⦋0⦌), (∀ v : J _⦋0⦌, P (p.app _ v)) → SSet.IsColimitCocone c →
        P (coconeApex c))
    (hfib : ∀ (a b z y : K.obj _⦋0⦌) (f'' : Edge a z) (g : Edge z y) (g'' : Edge a b)
      (f : Edge b y) (h : Edge a y) (τ₁ : Edge.CompStruct f'' g h)
      (τ₂ : Edge.CompStruct g'' f h),
      SSet.IsZeroVertex K.obj z → SSet.IsPullbackSquare τ₁ τ₂ → P b → P y → P a)
    (x : K.obj _⦋0⦌) : P x := by
  obtain ⟨I, ⟨a⟩, ⟨b⟩, ⟨η⟩, ⟨ε⟩⟩ := exists_adjoints_of_isEquivalence hE
  obtain ⟨adj⟩ := (Adjunction.nonempty_iff_bicategory E I).2 ⟨a⟩
  obtain ⟨adj'⟩ := (Adjunction.nonempty_iff_bicategory I E).2 ⟨b⟩
  have hI : SSet.PreservesSmallColimits.{w} I.hom :=
    (preservesSmallColimits_iff _).2 fun _ _ _ _ hh => adj'.isColimitCocone_comp hh
  have hiso : ∀ {A B : SSet.QCat.{u}} {f g : A ⟶ B} (_ : f ≅ g),
      AreNaturallyEquivalent f.hom g.hom := fun {A B f g} i => by
    obtain ⟨h, h₀, h₁, hh⟩ := TwoCells.exists_twoCell_eq i.hom
    have : IsIso (TwoCells.twoCell h h₀ h₁) := hh ▸ i.isIso_hom
    exact ⟨h, h₀, h₁, TwoCells.isInvertibleTransformation_of_isIso_twoCell h h₀ h₁⟩
  have hη : ∀ x : K.obj _⦋0⦌, Nonempty (hoObj x ≅ hoObj (I.hom.app _ (E.hom.app _ x))) :=
    fun x => vertexIso_app_of_areNaturallyEquivalent (hiso η) x
  have hε : ∀ y : M.obj _⦋0⦌, Nonempty (hoObj (E.hom.app _ (I.hom.app _ y)) ≅ hoObj y) :=
    fun y => vertexIso_app_of_areNaturallyEquivalent (hiso ε) y
  suffices h : ∀ y, ∀ x, Nonempty (hoObj (E.hom.app _ x) ≅ hoObj y) → P x from
    h _ x ⟨Iso.refl _⟩
  refine hM _ ?_ ?_ ?_
  · intro x ⟨j⟩
    obtain ⟨s⟩ := hη x
    obtain ⟨t⟩ := hη z₀
    exact prop_of_vertexIso_of_closed P hcolim
      (t ≪≫ (Truncated.mapHomotopyCategory ((truncation 2).map I.hom)).mapIso (i₀ ≪≫ j.symm) ≪≫
        s.symm) h0
  · intro J hJ p c hp hc x ⟨j⟩
    obtain ⟨s⟩ := hη x
    refine prop_of_vertexIso_of_closed P hcolim
      ((Truncated.mapHomotopyCategory ((truncation 2).map I.hom)).mapIso j.symm ≪≫ s.symm) ?_
    have h := hcolim J hJ (p ≫ I.hom) ((coconeSpaceMap I.hom p).app _ c)
      (fun v => hp v _ (hε _)) (by
        refine IsColimitCocone.sset ?_
        rw [coconeCylinder_coconeSpaceMap, coconeApex_coconeSpaceMap]
        exact adj'.isColimitCocone_comp (isColimitCocone_of_sset hc))
    rwa [coconeApex_coconeSpaceMap] at h
  · intro a b z y f'' g g'' f h τ₁ τ₂ hz hsq hb hy x ⟨j⟩
    obtain ⟨s⟩ := hη x
    refine prop_of_vertexIso_of_closed P hcolim
      ((Truncated.mapHomotopyCategory ((truncation 2).map I.hom)).mapIso j.symm ≪≫ s.symm) ?_
    obtain ⟨q, q₁, q₂⟩ := exists_square_map τ₁ τ₂
    have hq := (NerveSquare.isPullbackSquare_congr
      (τ₁ := (unitSquareTriangle 0 1).map q) (τ₂ := (unitSquareTriangle 1 0).map q) q₁ q₂).2 hsq
    refine hfib _ _ _ _ _ _ _ _ _ (τ₁.map I.hom) (τ₂.map I.hom)
      (isZeroVertex_app_of_preservesSmallColimits hI hK hz) ?_ (hb _ (hε b)) (hy _ (hε y))
    refine (NerveSquare.isPullbackSquare_congr (τ₁ := (unitSquareTriangle 0 1).map (q ≫ I.hom))
      (τ₂ := (unitSquareTriangle 1 0).map (q ≫ I.hom)) ?_ ?_).1 (adj.isPullbackSquare_comp q hq)
    · exact congrArg (I.hom.app _) q₁
    · exact congrArg (I.hom.app _) q₂

end InfinityCat
