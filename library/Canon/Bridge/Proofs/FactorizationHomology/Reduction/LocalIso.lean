/-
Isomorphisms of cocones with actions of paths, glued from isomorphisms at test maps.
-/
import Canon.Bridge.Proofs.FactorizationHomology.DiscSystems.CrossPush
import Canon.Bridge.Proofs.FactorizationHomology.Localisation.SliceExtension

/-!
# Isomorphisms of cocones from isomorphisms at test maps

Let test maps to `M` be given such that near every map some shrink factors through a test map.
Isomorphisms of the legs at the test maps of two cocones with actions of paths, which agree on
the maps that factor through two of them, extend uniquely to an isomorphism of the cocones.

## Main definitions

* `DiskFunctor.SliceCocone.crossUnpush`: the preimage of an isomorphism of legs under pushing.

## Main results

* `DiskFunctor.ShrinkSystem.hom_ext_of_cover`: maps of cocones equal at the test maps are equal.
* `DiskFunctor.ShrinkSystem.exists_iso_of_cover`: the isomorphism of cocones.
-/

open CategoryTheory TopologicalSpace

noncomputable section

namespace FactorizationHomology.Bridge.DiskFunctor

universe uι vE uE v u vC uC

variable {C : Type uC} [Category.{vC} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {hC : ContinuousComp C} {P : C → Prop} {F : DiskFunctor.{v, u} hC P} {M : C}
  {E : Type uE} [Category.{vE} E]

namespace SliceCocone

variable (G G' : F.SliceCocone M E)

/-- The preimage of an isomorphism of legs under pushing along an equivalence. -/
def crossUnpush {X D : {D : C // P D}} (r : X.1 ⟶ D.1) [((F.map X D).obj ⟨r⟩).IsEquivalence]
    {f : D.1 ⟶ M} {h : X.1 ⟶ M} (w : r ≫ f = h) (ψ : G.leg X h ≅ G'.leg X h) :
    G.leg D f ≅ G'.leg D f :=
  ((Functor.whiskeringLeft _ _ E).obj ((F.map X D).obj ⟨r⟩)).preimageIso
    ((G.cell r f h w).symm ≪≫ ψ ≪≫ G'.cell r f h w)

theorem crossPush_crossUnpush {X D : {D : C // P D}} (r : X.1 ⟶ D.1)
    [((F.map X D).obj ⟨r⟩).IsEquivalence] {f : D.1 ⟶ M} {h : X.1 ⟶ M} (w : r ≫ f = h)
    (ψ : G.leg X h ≅ G'.leg X h) :
    crossPush G G' r (crossUnpush G G' r w ψ) w = ψ := by
  refine Iso.ext ?_
  change (G.cell r f h w).hom ≫ ((Functor.whiskeringLeft _ _ E).obj ((F.map X D).obj ⟨r⟩)).map
    (((Functor.whiskeringLeft _ _ E).obj ((F.map X D).obj ⟨r⟩)).preimage _) ≫ _ = _
  rw [Functor.map_preimage]
  simp

/-- Pushing isomorphisms of legs along an equivalence is injective. -/
theorem crossPush_injective {X D : {D : C // P D}} (r : X.1 ⟶ D.1)
    [((F.map X D).obj ⟨r⟩).IsEquivalence] {f : D.1 ⟶ M} {h : X.1 ⟶ M} (w : r ≫ f = h) :
    Function.Injective fun θ : G.leg D f ≅ G'.leg D f => crossPush G G' r θ w := by
  intro θ θ' h
  refine Iso.ext (((Functor.whiskeringLeft _ _ E).obj ((F.map X D).obj ⟨r⟩)).map_injective ?_)
  have h' := congrArg Iso.hom h
  simp only [crossPush, Iso.trans_hom, Iso.symm_hom, cancel_epi, cancel_mono,
    Functor.isoWhiskerLeft_hom] at h'
  exact h'

/-- A commuting square of legs is seen after pushing along an equivalence. -/
theorem square_of_push {X D : {D : C // P D}} (r : X.1 ⟶ D.1)
    [((F.map X D).obj ⟨r⟩).IsEquivalence] {f f' : D.1 ⟶ M}
    {φ : G.leg D f ⟶ G.leg D f'} {φ' : G'.leg D f ⟶ G'.leg D f'} {θ : G.leg D f ≅ G'.leg D f}
    {θ' : G.leg D f' ≅ G'.leg D f'} {h h' : X.1 ⟶ M} (w : r ≫ f = h) (w' : r ≫ f' = h')
    (hsq : G.push r φ w w' ≫ (crossPush G G' r θ' w').hom =
      (crossPush G G' r θ w).hom ≫ G'.push r φ' w w') : φ ≫ θ'.hom = θ.hom ≫ φ' := by
  simp only [push, crossPush, Iso.trans_hom, Functor.isoWhiskerLeft_hom, Iso.symm_hom,
    Category.assoc, Iso.inv_hom_id_assoc, cancel_epi] at hsq
  rw [← Functor.whiskerLeft_comp_assoc, ← Functor.whiskerLeft_comp_assoc, cancel_mono] at hsq
  exact ((Functor.whiskeringLeft _ _ E).obj ((F.map X D).obj ⟨r⟩)).map_injective hsq

end SliceCocone

namespace ShrinkSystem

open SliceCocone

variable (S : F.ShrinkSystem M) {G G' : F.PathCocone M E} {ι : Type uι}
  (obj : ι → {D : C // P D}) (test : ∀ φ, (obj φ).1 ⟶ M)

/-- Maps of cocones that are equal at the test maps of a cover are equal. -/
theorem hom_ext_of_cover
    (hcover : ∀ D (g : D.1 ⟶ M), ∃ i φ, g ∈ (S.shrink D i).near (obj φ) (test φ))
    {m m' : G ⟶ G'}
    (h : ∀ φ, m.hom.app (obj φ) (test φ) = m'.hom.app (obj φ) (test φ)) : m = m' := by
  refine PathCocone.hom_ext fun D g => ?_
  obtain ⟨i, φ, hg⟩ := hcover D g
  have := (S.shrink D i).isEquivalence
  have hw := (S.shrink D i).lift_comp (obj φ) (test φ) ⟨g, hg⟩
  refine ((Functor.whiskeringLeft _ _ E).obj
    ((F.map (S.shrink D i).src D).obj ⟨(S.shrink D i).incl⟩)).map_injective ?_
  refine (cancel_epi (G.cocone.cell (S.shrink D i).incl g _ rfl).hom).1 ?_
  refine (m.hom.comm _ g _ rfl).symm.trans (Eq.trans ?_ (m'.hom.comm _ g _ rfl))
  refine congrArg (· ≫ _) ?_
  rw [← cancel_mono (G'.cocone.cell _ (test φ) _ hw).hom, m.hom.comm _ _ _ hw,
    m'.hom.comm _ _ _ hw, h φ]

/-- Isomorphisms of the legs at the test maps of a cover, which agree on common maps, extend to
an isomorphism of cocones with actions of paths. -/
theorem exists_iso_of_cover
    (hcover : ∀ D (g : D.1 ⟶ M), ∃ i φ, g ∈ (S.shrink D i).near (obj φ) (test φ))
    (hbelow : ∀ D (i j : S.Idx D), ∃ (l : S.Idx D)
      (r : (S.shrink D l).src.1 ⟶ (S.shrink D i).src.1)
      (r' : (S.shrink D l).src.1 ⟶ (S.shrink D j).src.1),
      r ≫ (S.shrink D i).incl = (S.shrink D l).incl ∧
        r' ≫ (S.shrink D j).incl = (S.shrink D l).incl)
    (hretract : ∀ D (i : S.Idx D), ∃ ρ : D.1 ⟶ (S.shrink D i).src.1,
      Nonempty (Path (𝟙 D.1) (ρ ≫ (S.shrink D i).incl)))
    (ζ : ∀ φ, G.cocone.leg (obj φ) (test φ) ≅ G'.cocone.leg (obj φ) (test φ))
    (hagree : ∀ {X : {D : C // P D}} {φ ψ : ι} (a : X.1 ⟶ (obj φ).1) (b : X.1 ⟶ (obj ψ).1)
      {h : X.1 ⟶ M} (w : a ≫ test φ = h) (w' : b ≫ test ψ = h),
      crossPush G.cocone G'.cocone a (ζ φ) w = crossPush G.cocone G'.cocone b (ζ ψ) w') :
    ∃ e : G ≅ G', ∀ φ, PathCocone.appIso e (obj φ) (test φ) = ζ φ := by
  choose idx tst hnear using hcover
  let θ : ∀ (D : {D : C // P D}) (g : D.1 ⟶ M), G.cocone.leg D g ≅ G'.cocone.leg D g :=
    fun D g => have := (S.shrink D (idx D g)).isEquivalence
      crossUnpush G.cocone G'.cocone (S.shrink D (idx D g)).incl rfl
        (crossPush G.cocone G'.cocone
          ((S.shrink D (idx D g)).lift _ _ ⟨g, hnear D g⟩) (ζ (tst D g))
          ((S.shrink D (idx D g)).lift_comp _ _ _))
  -- `θ` does not depend on the shrink and the factorisation.
  have spec : ∀ (D : {D : C // P D}) (g : D.1 ⟶ M) (l : S.Idx D) (φ : ι)
      (x : (S.shrink D l).src.1 ⟶ (obj φ).1) (w : x ≫ test φ = (S.shrink D l).incl ≫ g),
      crossPush G.cocone G'.cocone (S.shrink D l).incl (θ D g) rfl =
        crossPush G.cocone G'.cocone x (ζ φ) w := by
    intro D g l φ x w
    obtain ⟨m, r, r', hr, hr'⟩ := hbelow D l (idx D g)
    have := (S.shrink D l).isEquivalence
    have := (S.shrink D m).isEquivalence
    have := (S.shrink D (idx D g)).isEquivalence
    have : ((F.map (S.shrink D m).src (S.shrink D l).src).obj ⟨r⟩ ⋙
        (F.map (S.shrink D l).src D).obj ⟨(S.shrink D l).incl⟩).IsEquivalence :=
      Functor.isEquivalence_of_iso (F.mapComp r _ _ hr)
    have : ((F.map (S.shrink D m).src (S.shrink D l).src).obj ⟨r⟩).IsEquivalence :=
      Functor.isEquivalence_of_comp_right _ ((F.map _ D).obj ⟨(S.shrink D l).incl⟩)
    have hrg : r ≫ (S.shrink D l).incl ≫ g = (S.shrink D m).incl ≫ g := by
      rw [← Category.assoc, hr]
    have hrg' : r' ≫ (S.shrink D (idx D g)).incl ≫ g = (S.shrink D m).incl ≫ g := by
      rw [← Category.assoc, hr']
    apply crossPush_injective G.cocone G'.cocone r hrg
    dsimp only
    rw [crossPush_comp _ _ r _ (r ≫ x) rfl (ζ φ) w hrg (by rw [Category.assoc, w, hrg]),
      hagree (r ≫ x) (r' ≫ (S.shrink D (idx D g)).lift _ _ ⟨g, hnear D g⟩) _
        (by rw [Category.assoc, (S.shrink D (idx D g)).lift_comp, hrg']),
      ← crossPush_comp _ _ r' _ _ rfl (ζ (tst D g))
        ((S.shrink D (idx D g)).lift_comp _ _ _) hrg',
      crossPush_comp _ _ r _ (S.shrink D m).incl hr (θ D g) rfl hrg rfl,
      ← crossPush_comp _ _ r' _ (S.shrink D m).incl hr' (θ D g) rfl hrg' rfl]
    exact congrArg (fun u => crossPush G.cocone G'.cocone r' u hrg')
      (crossPush_crossUnpush _ _ _ _ _)
  -- `θ` commutes with the actions of paths.
  have natural : ∀ (D : {D : C // P D}) {f g : D.1 ⟶ M} (γ : Path f g),
      G.action.move D γ ≫ (θ D g).hom = (θ D f).hom ≫ G'.action.move D γ := by
    intro D f g γ
    suffices H : ∀ (f g : D.1 ⟶ M) (c : Path.Homotopic.Quotient f g) (γ : Path f g),
        Path.Homotopic.Quotient.mk γ = c →
          G.action.move D γ ≫ (θ D g).hom = (θ D f).hom ≫ G'.action.move D γ from
      H f g _ γ rfl
    intro f g c
    refine Canon.PathClass.induction_of_local
      (U := fun p : S.Idx D × ι =>
        ((S.shrink D p.1).near (obj p.2) (test p.2) : Set (D.1 ⟶ M)))
      (fun p => ((S.shrink D p.1).near (obj p.2) (test p.2)).isOpen)
      (fun e => ⟨(idx D e, tst D e), hnear D e⟩)
      (R := fun f g c => ∀ γ : Path f g, Path.Homotopic.Quotient.mk γ = c →
        G.action.move D γ ≫ (θ D g).hom = (θ D f).hom ≫ G'.action.move D γ) ?_ ?_ c
    · intro x y z c₁ c₂ h₁ h₂ γ hγ
      induction c₁ using Path.Homotopic.Quotient.ind with | mk q₁ =>
      induction c₂ using Path.Homotopic.Quotient.ind with | mk q₂ =>
      rw [← Path.Homotopic.Quotient.mk_trans] at hγ
      have hh := Path.Homotopic.Quotient.exact hγ
      rw [G.action.move_congr D hh, G'.action.move_congr D hh, G.action.move_trans,
        G'.action.move_trans, Category.assoc, h₂ q₂ rfl, ← Category.assoc, h₁ q₁ rfl,
        Category.assoc]
    · intro p x y q hq γ hγ
      have hh := Path.Homotopic.Quotient.exact hγ
      rw [G.action.move_congr D hh, G'.action.move_congr D hh]
      have := (S.shrink D p.1).isEquivalence
      refine square_of_push G.cocone G'.cocone (S.shrink D p.1).incl rfl rfl ?_
      have hl : ∀ t, q t ∈ (S.shrink D p.1).near (obj p.2) (test p.2) := fun t => hq ⟨t, rfl⟩
      let α := (S.shrink D p.1).liftPath (obj p.2) (test p.2) q hl
      have he : pathPrecomp hC (S.shrink D p.1).incl q rfl rfl = pathPostcomp hC α (test p.2)
          ((S.shrink D p.1).lift_comp _ _ _) ((S.shrink D p.1).lift_comp _ _ _) :=
        Path.ext (funext fun t =>
          ((S.shrink D p.1).lift_comp (obj p.2) (test p.2) ⟨q t, hl t⟩).symm)
      rw [← G.action.move_precomp (S.shrink D p.1).incl q rfl rfl,
        ← G'.action.move_precomp (S.shrink D p.1).incl q rfl rfl, he, G.action.move_postcomp,
        G'.action.move_postcomp,
        spec D x p.1 p.2 _ ((S.shrink D p.1).lift_comp _ _ ⟨x, q.source ▸ hl 0⟩),
        spec D y p.1 p.2 _ ((S.shrink D p.1).lift_comp _ _ ⟨y, q.target ▸ hl 1⟩)]
      exact act_crossPush G.cocone G'.cocone α (ζ p.2) _ _
  -- `θ` commutes with the comparisons: first for maps into a shrink, then after a path.
  have comm₀ : ∀ {X D : {D : C // P D}} (a : X.1 ⟶ D.1) (f : D.1 ⟶ M) (h : X.1 ⟶ M)
      (w : a ≫ f = h) (l : S.Idx X)
      (r : (S.shrink X l).src.1 ⟶ (S.shrink D (idx D f)).src.1),
      r ≫ (S.shrink D (idx D f)).incl = (S.shrink X l).incl ≫ a →
        θ X h = crossPush G.cocone G'.cocone a (θ D f) w := by
    intro X D a f h w l r hr
    have := (S.shrink X l).isEquivalence
    have := (S.shrink D (idx D f)).isEquivalence
    have hrf : r ≫ (S.shrink D (idx D f)).incl ≫ f = (S.shrink X l).incl ≫ h := by
      rw [← Category.assoc, hr, Category.assoc, w]
    have hlift := (S.shrink D (idx D f)).lift_comp _ _ ⟨f, hnear D f⟩
    apply crossPush_injective G.cocone G'.cocone (S.shrink X l).incl (h := _) rfl
    dsimp only
    rw [spec X h l (tst D f) (r ≫ (S.shrink D (idx D f)).lift _ _ ⟨f, hnear D f⟩)
        (by rw [Category.assoc, hlift, hrf]),
      ← crossPush_comp _ _ r _ _ rfl (ζ (tst D f)) hlift hrf,
      crossPush_comp _ _ (S.shrink X l).incl a _ rfl (θ D f) w rfl
        (by rw [Category.assoc, w]),
      ← crossPush_comp _ _ r _ _ hr (θ D f) rfl hrf]
    exact congrArg (fun u => crossPush G.cocone G'.cocone r u hrf)
      (crossPush_crossUnpush _ _ _ _ _).symm
  have comm : ∀ {X D : {D : C // P D}} (a : X.1 ⟶ D.1) (f : D.1 ⟶ M) (h : X.1 ⟶ M)
      (w : a ≫ f = h), θ X h = crossPush G.cocone G'.cocone a (θ D f) w := by
    intro X D a f h w
    obtain ⟨ρ, ⟨δ₀⟩⟩ := hretract D (idx D f)
    let δ := pathPrecomp hC a δ₀ (Category.comp_id a) rfl
    have h₁ := natural X (pathPostcomp hC δ f w rfl)
    rw [G.action.move_postcomp, G'.action.move_postcomp,
      comm₀ (a ≫ ρ ≫ (S.shrink D (idx D f)).incl) f _ rfl (S.base X)
        ((S.shrink X (S.base X)).incl ≫ a ≫ ρ) (by simp only [Category.assoc])] at h₁
    have h₂ := act_crossPush G.cocone G'.cocone δ (θ D f) w rfl
    have hinv : G'.cocone.act δ f w rfl ≫ G'.cocone.act δ.symm f rfl w = 𝟙 _ := by
      rw [← SliceCocone.act_trans, SliceCocone.act_congr _
        ⟨(Path.Homotopy.reflTransSymm δ).symm⟩, SliceCocone.act_refl]
    have h₃ := congrArg (· ≫ G'.cocone.act δ.symm f rfl w) (h₁.symm.trans h₂)
    simp only [Category.assoc, hinv, Category.comp_id] at h₃
    exact Iso.ext h₃
  refine ⟨PathCocone.isoMk θ (fun a f' f w => ?_) fun D f g γ => natural D γ, fun φ => ?_⟩
  · rw [comm a f' f w]
    exact crossPush_comm _ _ _ _ _
  · have := (S.shrink (obj φ) (idx (obj φ) (test φ))).isEquivalence
    exact Iso.ext (congrArg Iso.hom (crossPush_injective G.cocone G'.cocone
      (S.shrink (obj φ) (idx (obj φ) (test φ))).incl (h := _) rfl
      (spec (obj φ) (test φ) (idx (obj φ) (test φ)) φ _ rfl)))

end ShrinkSystem

end FactorizationHomology.Bridge.DiskFunctor

end
