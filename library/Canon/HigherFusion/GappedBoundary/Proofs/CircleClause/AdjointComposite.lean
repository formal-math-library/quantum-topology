/-
Arrows from an identity into the composite of an adjoint pair.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.Reading.AdjointPairs
import Canon.HigherFusion.GappedBoundary.Proofs.Transposition.ArrowFrames
import Canon.HigherFusion.GappedBoundary.Proofs.Transposition.Counit

/-!
# Arrows into the composite of an adjoint pair

When the class of `c` is left adjoint to that of `e` and `w` has the class of `c` followed by `e`,
the category of arrows from the identity to `w` is equivalent to the category of endomorphisms of
`e`: whisker by `e` and compose with the whiskered counit.

* `HigherFusion.exists_unitHom_equivalence_end`: the equivalence.
-/

universe v

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
  BraidedDualizability.Reading
open scoped Bicategory

noncomputable section

namespace HigherFusion

/-- Isomorphic endpoints give equivalent categories of arrows, by composition with fixed arrows on
both sides. -/
theorem exists_comp_equivalence {n : ℕ} {Y : NUpleSimplicialSpace.{v} (n + 2)}
    (hY : IsCompleteNFoldSegal Y) {a b a' b' : Y.Obj} (i : hoCat.mk a ≅ hoCat.mk a')
    (j : hoCat.mk b ≅ hoCat.mk b') :
    ∃ (c : hoCat (Y.homSpace a' a)) (d : hoCat (Y.homSpace b b')),
      (compLeft hY b c ⋙ compRight hY a' d).IsEquivalence := by
  obtain ⟨c, hc⟩ := hoCat.exists_homMk_eq hY.1.isSegalSpace_zeroSlice i.inv
  obtain ⟨d, hd⟩ := hoCat.exists_homMk_eq hY.1.isSegalSpace_zeroSlice j.hom
  have : IsIso (hoCat.homMk c) := hc ▸ inferInstance
  have : IsIso (hoCat.homMk d) := hd ▸ inferInstance
  exact ⟨hoCat.mk c, hoCat.mk d, @Functor.isEquivalence_trans _ _ _ _ _ _ _ _
    (isEquivalence_compLeft hY c) (isEquivalence_compRight hY d)⟩

section Frames

universe w₁ v₁ u₁

variable {n : ℕ} {A A₁ B U D D₁ : NUpleSimplicialSpace.{v} (n + 2)} {K : Type u₁}
  [Bicategory.{w₁, v₁} K] {a b c : K} {mq : CompSpan A₁ B U} {mp : CompSpan B A D}
  {mc : CompSpan B A₁ D₁} {la : CompSpan U A A} {ra : CompSpan A₁ D A} {dd : CompSpan D₁ D D}
  (hA : IsCompleteNFoldSegal A) (hD : IsCompleteNFoldSegal D)
  {FA₁ : hoCat A₁ ⥤ (a ⟶ b)} {FB : hoCat B ⥤ (b ⟶ a)} {FU : hoCat U ⥤ (a ⟶ a)}
  {FA : hoCat A ⥤ (a ⟶ c)} {FD : hoCat D ⥤ (b ⟶ c)} {FD₁ : hoCat D₁ ⥤ (b ⟶ b)}

include hA hD in
/-- For compositions read in a bicategory and an adjunction `f ⊣ g`, the arrows from `y` to the
composite of `f` and `o` are those from the composite of `g` and `y` to `o`, by a functor that
carries any relation respected by compositions with fixed arrows and whiskering. -/
theorem exists_homEquivalence_counit [FA.Full] [FA.Faithful] [FD.Full] [FD.Faithful]
    [FD₁.Full] [FU.Full] (Fq : mq.Frame FA₁ FB FU) (Fp : mp.Frame FB FA FD)
    (Fc : mc.Frame FB FA₁ FD₁) (Fl : la.Frame FU FA FA) (Fr : ra.Frame FA₁ FD FA)
    (Fd : dd.Frame FD₁ FD FD)
    (T : CompSpan.Assoc mq ra la mp) (hT : T.IsFramed Fq Fr Fl Fp)
    (S : CompSpan.Assoc mc mp dd ra) (hS : S.IsFramed Fc Fp Fd Fr)
    {oU : A.Obj → U.Obj} (σ : ∀ x, la.Point (oU x) x x)
    (hσ : ∀ x x', ∃ e : hoCat (U.homSpace (oU x) (oU x')), IsIso (hoCat.homMk e.as) ∧
      Nonempty (la.whiskerFst (σ x) (σ x') e ≅ 𝟭 _))
    (iU : ∀ x, Nonempty (FU.obj (hoCat.mk (oU x)) ≅ 𝟙 a))
    {oD : D.Obj → D₁.Obj} (δ : ∀ z, dd.Point (oD z) z z)
    (hδ : ∀ z z', ∃ e : hoCat (D₁.homSpace (oD z) (oD z')), IsIso (hoCat.homMk e.as) ∧
      Nonempty (dd.whiskerFst (δ z) (δ z') e ≅ 𝟭 _))
    (iD : ∀ z, Nonempty (FD₁.obj (hoCat.mk (oD z)) ≅ 𝟙 b))
    {f : A₁.Obj} {g : B.Obj} {y w : A.Obj} {p o : D.Obj}
    (adj : Bicategory.Adjunction (FA₁.obj (hoCat.mk f)) (FB.obj (hoCat.mk g)))
    (ψ : FA.obj (hoCat.mk w) ≅ FA₁.obj (hoCat.mk f) ≫ FD.obj (hoCat.mk o))
    (χ : FD.obj (hoCat.mk p) ≅ FB.obj (hoCat.mk g) ≫ FA.obj (hoCat.mk y)) :
    ∃ G : hoCat (A.homSpace y w) ⥤ hoCat (D.homSpace p o), G.IsEquivalence ∧
      ∀ (RA : ∀ {x z : A.Obj} {η θ : hoCat (A.homSpace x z)}, (η ⟶ θ) → (η ⟶ θ) → Prop)
        (RD : ∀ {x z : D.Obj} {η θ : hoCat (D.homSpace x z)}, (η ⟶ θ) → (η ⟶ θ) → Prop),
        (∀ {x z x' z' : A.Obj} (k : hoCat (A.homSpace x' x)) (k' : hoCat (A.homSpace z z'))
          {η θ : hoCat (A.homSpace x z)} (r r' : η ⟶ θ), RA r r' →
            RA ((compLeft hA z k ⋙ compRight hA x' k').map r)
              ((compLeft hA z k ⋙ compRight hA x' k').map r')) →
        (∀ {g g' : B.Obj} {x z : A.Obj} {x₁ z₁ : D.Obj} (τ : mp.Point g x x₁)
          (τ' : mp.Point g' z z₁) (l : hoCat (B.homSpace g g')) {η θ : hoCat (A.homSpace x z)}
          (r r' : η ⟶ θ), RA r r' →
            RD ((mp.whiskerFst τ τ' l).map r) ((mp.whiskerFst τ τ' l).map r')) →
        (∀ {x z z' : D.Obj} (k : hoCat (D.homSpace z z')) {η θ : hoCat (D.homSpace x z)}
          (r r' : η ⟶ θ), RD r r' → RD ((compRight hD x k).map r) ((compRight hD x k).map r')) →
        (∀ {x z x' : D.Obj} (k : hoCat (D.homSpace x' x)) {η θ : hoCat (D.homSpace x z)}
          (r r' : η ⟶ θ), RD r r' → RD ((compLeft hD z k).map r) ((compLeft hD z k).map r')) →
        ∀ {η θ : hoCat (A.homSpace y w)} (r r' : η ⟶ θ), RA r r' → RD (G.map r) (G.map r') := by
  have hB := mp.isPairSpan.fst_complete
  have := mp.isPairSpan.isEquivalence
  let P := Functor.prod' (hoCat.map mp.first) (hoCat.map mp.second)
  let t := (P.objPreimage (hoCat.mk g, hoCat.mk y)).as
  let t' := (P.objPreimage (hoCat.mk g, hoCat.mk w)).as
  let it : P.obj (hoCat.mk t) ≅ (hoCat.mk g, hoCat.mk y) := P.objObjPreimageIso _
  let it' : P.obj (hoCat.mk t') ≅ (hoCat.mk g, hoCat.mk w) := P.objObjPreimageIso _
  let τ : mp.Point (objMap mp.first t) (objMap mp.second t) (objMap mp.third t) :=
    ⟨t, rfl, rfl, rfl⟩
  let τ' : mp.Point (objMap mp.first t') (objMap mp.second t') (objMap mp.third t') :=
    ⟨t', rfl, rfl, rfl⟩
  let ig : hoCat.mk (objMap mp.first t) ≅ hoCat.mk g :=
    (CategoryTheory.Prod.fst _ _).mapIso it
  let ig' : hoCat.mk (objMap mp.first t') ≅ hoCat.mk g :=
    (CategoryTheory.Prod.fst _ _).mapIso it'
  let iy : hoCat.mk (objMap mp.second t) ≅ hoCat.mk y :=
    (CategoryTheory.Prod.snd _ _).mapIso it
  let iw : hoCat.mk (objMap mp.second t') ≅ hoCat.mk w :=
    (CategoryTheory.Prod.snd _ _).mapIso it'
  obtain ⟨l, hl⟩ := hoCat.exists_homMk_eq hB.1.isSegalSpace_zeroSlice (ig.hom ≫ ig'.inv)
  have : IsIso (hoCat.homMk (hoCat.mk l).as) := by
    change IsIso (hoCat.homMk l)
    rw [hl]
    infer_instance
  let adj' := Canon.BicatAdjunction.ofIsoRight adj (FB.mapIso ig).symm
  let ψ' := FA.mapIso iw ≪≫ ψ
  obtain ⟨e₀, he₀⟩ := exists_map_homMk_eq FD hD.1 ((Fp.iso τ').hom ≫
    inv (FB.map (hoCat.homMk (hoCat.mk l).as)) ▷ _ ≫ _ ◁ ψ'.hom ≫
      (α_ _ _ _).inv ≫ adj'.counit ▷ FD.obj (hoCat.mk o) ≫ (λ_ _).hom)
  have hE := isEquivalence_whiskerFst_counit hA hD Fq Fp Fc Fl Fr Fd T hT S hS σ hσ iU δ hδ iD
    τ τ' (hoCat.mk l) adj' ψ' e₀ he₀
  let ip : hoCat.mk (objMap mp.third t) ≅ hoCat.mk p := FD.preimageIso (Fp.iso τ ≪≫
    Bicategory.whiskerRightIso (FB.mapIso ig) _ ≪≫
    Bicategory.whiskerLeftIso _ (FA.mapIso iy) ≪≫ χ.symm)
  obtain ⟨k₁, k₂, h₁⟩ := exists_comp_equivalence hA iy.symm iw.symm
  obtain ⟨k₃, k₄, h₂⟩ := exists_comp_equivalence hD ip (Iso.refl (hoCat.mk o))
  have := h₁
  have := h₂
  exact ⟨(compLeft hA _ k₁ ⋙ compRight hA _ k₂) ⋙ (mp.whiskerFst τ τ' (hoCat.mk l) ⋙
      compRight hD _ e₀) ⋙ compLeft hD _ k₃ ⋙ compRight hD _ k₄, inferInstance,
    fun RA RD hA' hW hR hL η θ r r' H =>
      hR k₄ _ _ (hL k₃ _ _ (hR e₀ _ _ (hW τ τ' (hoCat.mk l) _ _ (hA' k₁ k₂ r r' H))))⟩

end Frames

end HigherFusion

namespace HigherFusion

/-- A relation between parallel 3-morphisms that compositions with fixed 2-morphisms and
whiskering by them respect. -/
structure RespectsComposition {n : ℕ} {X : NUpleSimplicialSpace.{v} (n + 3)}
    (hX : IsCompleteNFoldSegal X)
    (R : ∀ {x z : X.Obj} {f f' : (X.homSpace x z).Obj}
      {η θ : hoCat ((X.homSpace x z).homSpace f f')}, (η ⟶ θ) → (η ⟶ θ) → Prop) : Prop where
  /-- Composition with a fixed 2-morphism first respects the relation. -/
  left {x z : X.Obj} {f f' f₀ : (X.homSpace x z).Obj}
    (k : hoCat ((X.homSpace x z).homSpace f₀ f))
    {η θ : hoCat ((X.homSpace x z).homSpace f f')} (r r' : η ⟶ θ) : R r r' →
      R ((compLeft (isCompleteNFoldSegal_homSpace hX x z) f' k).map r)
        ((compLeft (isCompleteNFoldSegal_homSpace hX x z) f' k).map r')
  /-- Composition with a fixed 2-morphism last respects the relation. -/
  right {x z : X.Obj} {f f' f₁ : (X.homSpace x z).Obj}
    (k : hoCat ((X.homSpace x z).homSpace f' f₁))
    {η θ : hoCat ((X.homSpace x z).homSpace f f')} (r r' : η ⟶ θ) : R r r' →
      R ((compRight (isCompleteNFoldSegal_homSpace hX x z) f k).map r)
        ((compRight (isCompleteNFoldSegal_homSpace hX x z) f k).map r')
  /-- Whiskering by a fixed 2-morphism respects the relation. -/
  whisker {x z z' : X.Obj} {g g' : (X.homSpace x z).Obj} {f f' : (X.homSpace z z').Obj}
    {k k' : (X.homSpace x z').Obj} (τ : (arrowSpan hX x z z').Point g f k)
    (τ' : (arrowSpan hX x z z').Point g' f' k') (l : hoCat ((X.homSpace x z).homSpace g g'))
    {η θ : hoCat ((X.homSpace z z').homSpace f f')} (r r' : η ⟶ θ) : R r r' →
      R (((arrowSpan hX x z z').whiskerFst τ τ' l).map r)
        (((arrowSpan hX x z z').whiskerFst τ τ' l).map r')

variable {n : ℕ} {X : NUpleSimplicialSpace.{v} (n + 3)} (hX : IsCompleteNFoldSegal X)
  {u p : X.Obj}

/-- Arrows from the identity into a composite `w` of `a` and `b` are the endomorphisms of a
replacement `e` of `b`, for an adjunction between the readings of `a` and `b`. -/
theorem exists_unitHom_equivalence_of_adjunction {a : (X.homSpace u p).Obj}
    {b e : (X.homSpace p u).Obj} {w : (X.homSpace u u).Obj}
    (A : Bicategory.Adjunction ((arrowHom hX u p).obj (hoCat.mk a))
      ((arrowHom hX p u).obj (hoCat.mk b)))
    (ψ : (arrowHom hX u u).obj (hoCat.mk w) ≅
      (arrowHom hX u p).obj (hoCat.mk a) ≫ (arrowHom hX p u).obj (hoCat.mk b))
    (j : (arrowHom hX u u).obj (hoCat.mk (X.idHom u)) ≅ 𝟙 _) (ib : hoCat.mk b ≅ hoCat.mk e) :
    ∃ G : hoCat ((X.homSpace u u).homSpace (X.idHom u) w) ⥤ hoCat ((X.homSpace p u).homSpace e e),
      G.IsEquivalence ∧
      ∀ (R : ∀ {x z : X.Obj} {f f' : (X.homSpace x z).Obj}
          {η θ : hoCat ((X.homSpace x z).homSpace f f')}, (η ⟶ θ) → (η ⟶ θ) → Prop),
        RespectsComposition hX R →
        ∀ {η θ : hoCat ((X.homSpace u u).homSpace (X.idHom u) w)} (r r' : η ⟶ θ),
          R r r' → R (G.map r) (G.map r') := by
  have hU := isCompleteNFoldSegal_homSpace hX u u
  have hD := isCompleteNFoldSegal_homSpace hX p u
  obtain ⟨F, hF, hFR⟩ := exists_homEquivalence_counit hU hD (arrowFrame hX u p u)
    (arrowFrame hX p u u)
    (arrowFrame hX p u p) (arrowFrame hX u u u) (arrowFrame hX u p u) (arrowFrame hX p p u)
    (tripleAssoc hX u p u u) (isFramed_tripleAssoc hX u p u u)
    (tripleAssoc hX p u p u) (isFramed_tripleAssoc hX p u p u)
    (leftUnitPoint hX u u) (exists_whiskerFst_leftUnitPoint hX u u)
    (fun x => nonempty_pathArrow_iso_id hX u _)
    (leftUnitPoint hX p u) (exists_whiskerFst_leftUnitPoint hX p u)
    (fun x => nonempty_pathArrow_iso_id hX p _) (y := X.idHom u) (p := b) (o := b) A ψ
    ((ρ_ _).symm ≪≫ Bicategory.whiskerLeftIso _ j.symm)
  obtain ⟨k, k', hG⟩ := exists_comp_equivalence hD ib ib
  refine ⟨F ⋙ compLeft hD _ k ⋙ compRight hD _ k', inferInstance,
    fun R hR η θ r r' H => ?_⟩
  simp only [Functor.comp_map]
  exact hR.right k' _ _ (hR.left k _ _ (hFR R R
    (fun k₁ k₂ _ _ s s' K => by
      simp only [Functor.comp_map]
      exact hR.right k₂ _ _ (hR.left k₁ s s' K))
    (fun τ τ' l _ _ s s' K => hR.whisker τ τ' l s s' K)
    (fun k _ _ s s' K => hR.right k s s' K) (fun k _ _ s s' K => hR.left k s s' K) r r' H))

omit hX in
set_option maxHeartbeats 600000 in
/-- **Arrows from the identity into the composite of an adjoint pair are the endomorphisms of the
right adjoint**, by a functor that carries any relation respected by compositions with fixed
2-morphisms and by whiskering. -/
theorem exists_unitHom_equivalence_end {X : NUpleSimplicialSpace.{v} 3}
    (hX : IsCompleteNFoldSegal X) {u p : X.Obj} {c : (X.homSpace u p).Obj}
    {e : (X.homSpace p u).Obj} {w : (X.homSpace u u).Obj}
    (h : IsAdjointPair (n := 1) hX (hoCat.homMk c) (hoCat.homMk e))
    (hw : hoCat.homMk c ≫ hoCat.homMk e = hoCat.homMk w) :
    ∃ G : hoCat ((X.homSpace u u).homSpace (X.idHom u) w) ⥤ hoCat ((X.homSpace p u).homSpace e e),
      G.IsEquivalence ∧
      ∀ (R : ∀ {x z : X.Obj} {f f' : (X.homSpace x z).Obj}
          {η θ : hoCat ((X.homSpace x z).homSpace f f')}, (η ⟶ θ) → (η ⟶ θ) → Prop),
        RespectsComposition hX R →
        ∀ {η θ : hoCat ((X.homSpace u u).homSpace (X.idHom u) w)} (r r' : η ⟶ θ),
          R r r' → R (G.map r) (G.map r') := by
  obtain ⟨a, b, ha, hb, ⟨A⟩⟩ := h
  obtain ⟨ψ⟩ := nonempty_markedHom_comp_iso (n := 1) hX (a := a) (b := b) (c := w)
    (by rw [ha, hb, hw])
  obtain ⟨j⟩ := nonempty_iso_id_markedHom_idHom (n := 1) hX u
  obtain ⟨ib⟩ := nonempty_iso_of_homMk_eq (n := 1) hX hb
  exact exists_unitHom_equivalence_of_adjunction (n := 0) hX A ψ.symm j ib

end HigherFusion

end
