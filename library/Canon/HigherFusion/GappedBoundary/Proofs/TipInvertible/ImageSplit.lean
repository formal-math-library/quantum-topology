/-
Splittings in the target of a map are invertible from data in the source.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.Replacement
import Canon.HigherFusion.GappedBoundary.Proofs.TipInvertible.ImageBicategory
import Canon.HigherFusion.GappedBoundary.Proofs.TipInvertible.Main
import Canon.HigherFusion.GappedBoundary.Proofs.Transposition.RetractClasses
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.CapSerre

/-!
# Invertibility of a splitting in the target of a map

Let an exact idempotent of an arrow with a right adjoint and its mate be given in the source of a
map, with the data that make a splitting invertible. When their images split in the target, the
splitting there is invertible.

* `HigherFusion.HasSection.image`: arrows with sections go to arrows with sections.
* `HigherFusion.isIso_homMk_of_split_image`: the theorem.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory HigherCat HigherCat.NUpleSimplicialSpace BraidedDualizability.Reading
  FusionFieldTheory.Extension
open scoped Bicategory

noncomputable section

namespace HigherFusion

section Named

variable {L : Type u₁} [Bicategory.{w₁, v₁} L] {D : Type u₂} [Bicategory.{w₂, v₂} D]
  (F : Pseudofunctor L D) {a b c : L} {a₀ b₀ c₀ : D} (ha : F.obj a = a₀) (hb : F.obj b = b₀)
  (hc : F.obj c = c₀)

/-- The image of a whiskering on the left. -/
theorem homImage_map_whiskerLeft (f : a ⟶ b) {g g' : b ⟶ c} (φ : g ⟶ g') :
    (homImageComp F ha hb hc f g).inv ≫ (homImage F ha hc).map (f ◁ φ) ≫
        (homImageComp F ha hb hc f g').hom =
      (homImage F ha hb).obj f ◁ (homImage F hb hc).map φ := by
  subst ha hb hc
  change (F.mapComp f g).inv ≫ F.map₂ (f ◁ φ) ≫ (F.mapComp f g').hom = F.map f ◁ F.map₂ φ
  simp [F.map₂_whisker_left]

/-- A splitting of the whiskered idempotent, seen in the image and carried along isomorphisms. -/
theorem split_homImage {f : a ⟶ b} {k : b ⟶ c} {r : a ⟶ c} {i : r ⟶ f ≫ k} {p : f ≫ k ⟶ r}
    (hi : i ≫ p = 𝟙 r) {φ : k ⟶ k} (hp : p ≫ i = f ◁ φ) {f' : a₀ ⟶ b₀} {k' : b₀ ⟶ c₀}
    {r' : a₀ ⟶ c₀} (ef : (homImage F ha hb).obj f ≅ f') (ek : (homImage F hb hc).obj k ≅ k')
    (er : (homImage F ha hc).obj r ≅ r') :
    (er.inv ≫ ((homImage F ha hc).map i ≫ (homImageComp F ha hb hc f k).hom) ≫
          ef.hom ▷ _ ≫ f' ◁ ek.hom) ≫
        (f' ◁ ek.inv ≫ ef.inv ▷ _ ≫
          ((homImageComp F ha hb hc f k).inv ≫ (homImage F ha hc).map p) ≫ er.hom) = 𝟙 r' ∧
      (f' ◁ ek.inv ≫ ef.inv ▷ _ ≫
          ((homImageComp F ha hb hc f k).inv ≫ (homImage F ha hc).map p) ≫ er.hom) ≫
        (er.inv ≫ ((homImage F ha hc).map i ≫ (homImageComp F ha hb hc f k).hom) ≫
          ef.hom ▷ _ ≫ f' ◁ ek.hom) =
        f' ◁ (ek.inv ≫ (homImage F hb hc).map φ ≫ ek.hom) := by
  constructor
  · simp [← Functor.map_comp_assoc, hi]
  · have h := homImage_map_whiskerLeft F ha hb hc f φ
    rw [← hp, Functor.map_comp, Category.assoc] at h
    simp [reassoc_of% h, ← Bicategory.whisker_exchange_assoc]

omit ha hb hc in
/-- Mates are carried along isomorphisms of both adjoints. -/
theorem conjugateEquiv_ofIso {l l' : a₀ ⟶ b₀} {m m' : b₀ ⟶ a₀} (adj : Bicategory.Adjunction l m)
    (e : l ≅ l') (e' : m ≅ m') {φ : l ⟶ l} {ψ : m ⟶ m}
    (h : Bicategory.conjugateEquiv adj adj φ = ψ) :
    Bicategory.conjugateEquiv ((adj.ofIsoLeft e).ofIsoRight e') ((adj.ofIsoLeft e).ofIsoRight e')
      (e.inv ≫ φ ≫ e.hom) = e'.inv ≫ ψ ≫ e'.hom := by
  refine Bicategory.Adjunction.conjugateEquiv_eq_of_unit _ _ ?_
  have h₀ := Bicategory.Adjunction.unit_conjugateEquiv adj adj φ
  rw [h] at h₀
  calc
    _ = (adj.unit ≫ φ ▷ m) ≫ e.hom ▷ m ≫ l' ◁ e'.hom := by
      simp [Bicategory.Adjunction.ofIsoRight, Bicategory.Adjunction.ofIsoLeft,
        Bicategory.whisker_exchange_assoc, Bicategory.whisker_exchange]
    _ = (adj.unit ≫ l ◁ ψ) ≫ e.hom ▷ m ≫ l' ◁ e'.hom := by rw [h₀]
    _ = _ := by
      simp [Bicategory.Adjunction.ofIsoRight, Bicategory.Adjunction.ofIsoLeft,
        Bicategory.whisker_exchange_assoc]

end Named

variable {n : ℕ} {X Y : NUpleSimplicialSpace.{0} (n + 3)} {hX : IsCompleteNFoldSegal X}
  (hY : IsCompleteNFoldSegal Y) (δ : X ⟶ Y)

/-- An arrow with a section goes to one with a section. -/
theorem HasSection.image {u x : X.Obj} {f : (X.homSpace u x).Obj} {g : (X.homSpace x u).Obj}
    (h : HasSection hX f g) :
    HasSection hY (objMap (homSpaceMap δ u x) f) (objMap (homSpaceMap δ x u) g) := by
  obtain ⟨g₀, f₀, c, τ, a, b, ⟨ig⟩, ⟨if₀⟩, ⟨R⟩⟩ := h
  have hA := isCompleteNFoldSegal_homSpace hX x x
  have hA' := isCompleteNFoldSegal_homSpace hY (objMap δ x) (objMap δ x)
  let M := homSpaceMap δ x x
  have key : ∀ o, objMap M (X.idHom x) = o →
      ∃ (a' : hoCat ((Y.homSpace (objMap δ x) (objMap δ x)).homSpace o (objMap M c)))
        (b' : hoCat ((Y.homSpace (objMap δ x) (objMap δ x)).homSpace (objMap M c) o)),
        Nonempty (Retract (hoCat.mk ((Y.homSpace (objMap δ x) (objMap δ x)).idHom o))
          ((compFunctor hA' o (objMap M c) o).obj (a', b'))) := by
    rintro _ rfl
    let W := hoCat.map (homSpaceMap M (X.idHom x) (X.idHom x))
    exact ⟨_, _, ⟨(Retract.ofIso (eqToIso (congrArg hoCat.mk
      (objMap_homSpaceMap_idHom M (X.idHom x)).symm))).trans ((R.map W).trans
        (Retract.ofIso ((compFunctorMapIso hA hA' M (X.idHom x) c (X.idHom x)).app (a, b)).symm))⟩⟩
  obtain ⟨a', b', hR⟩ := key _ (objMap_homSpaceMap_idHom δ x)
  exact ⟨_, _, _, pointImage hX hY δ τ, a', b',
    ⟨(hoCat.map (homSpaceMap δ x u)).mapIso ig⟩, ⟨(hoCat.map (homSpaceMap δ u x)).mapIso if₀⟩, hR⟩

/-- An adjunction with partners and a mate, carried along two squares of functors. -/
theorem exists_adjunction_ofSquares {𝒞 𝒞' : Type*} [Category 𝒞] [Category 𝒞'] {x z : Y.Obj}
    {S : 𝒞 ⥤ (markedObj (n := n + 1) hY x ⟶ markedObj (n := n + 1) hY z)}
    {S' : 𝒞' ⥤ (markedObj (n := n + 1) hY z ⟶ markedObj (n := n + 1) hY x)}
    {M : 𝒞 ⥤ hoCat (Y.homSpace x z)} {M' : 𝒞' ⥤ hoCat (Y.homSpace z x)}
    (e : S ≅ M ⋙ arrowHom hY x z) (e' : S' ≅ M' ⋙ arrowHom hY z x) {K : 𝒞} {K' : 𝒞'}
    (adj : Bicategory.Adjunction (S.obj K) (S'.obj K')) (hη : HasPartner hY adj.unit)
    (hε : HasPartner hY adj.counit) {q : K ⟶ K} {q' : K' ⟶ K'}
    (hm : Bicategory.conjugateEquiv adj adj (S.map q) = S'.map q') :
    ∃ adj' : Bicategory.Adjunction ((arrowHom hY x z).obj (M.obj K))
        ((arrowHom hY z x).obj (M'.obj K')),
      HasPartner hY adj'.unit ∧ HasPartner hY adj'.counit ∧
        Bicategory.conjugateEquiv adj' adj' ((arrowHom hY x z).map (M.map q)) =
          (arrowHom hY z x).map (M'.map q') := by
  refine ⟨(adj.ofIsoLeft (e.app K)).ofIsoRight (e'.app K'),
    (hη.comp ((hasPartner_of_isIso _).whiskerRight _)).comp
      ((hasPartner_of_isIso (e'.app K').hom).whiskerLeft _),
    ((hasPartner_of_isIso (e'.app K').inv).whiskerRight _).comp
      (((hasPartner_of_isIso _).whiskerLeft _).comp hε), ?_⟩
  exact ((congrArg _ (NatIso.naturality_1 e q).symm).trans
    (conjugateEquiv_ofIso adj (e.app K) (e'.app K') hm)).trans (NatIso.naturality_1 e' q')

include hY in
/-- An adjunction with partners and the mate of an endomorphism, in the target. -/
theorem exists_adjunction_image {x z : X.Obj} {K : (X.homSpace x z).Obj}
    {K' : (X.homSpace z x).Obj}
    (adj : Bicategory.Adjunction ((arrowHom hX x z).obj (hoCat.mk K))
      ((arrowHom hX z x).obj (hoCat.mk K')))
    (hη : HasPartner hX adj.unit) (hε : HasPartner hX adj.counit)
    {q : hoCat.mk K ⟶ hoCat.mk K} {q' : hoCat.mk K' ⟶ hoCat.mk K'}
    (hm : Bicategory.conjugateEquiv adj adj ((arrowHom hX x z).map q) =
      (arrowHom hX z x).map q') :
    ∃ adj' : Bicategory.Adjunction
        ((arrowHom hY _ _).obj (hoCat.mk (objMap (homSpaceMap δ x z) K)))
        ((arrowHom hY _ _).obj (hoCat.mk (objMap (homSpaceMap δ z x) K'))),
      HasPartner hY adj'.unit ∧ HasPartner hY adj'.counit ∧
        Bicategory.conjugateEquiv adj' adj'
            ((arrowHom hY _ _).map ((hoCat.map (homSpaceMap δ x z)).map q)) =
          (arrowHom hY _ _).map ((hoCat.map (homSpaceMap δ z x)).map q') := by
  let Φ := cellsPseudofunctor hX.1.1 hY.1.1 δ
  let hx := obj_markedObj (n := n + 1) hX hY δ x
  let hz := obj_markedObj (n := n + 1) hX hY δ z
  obtain ⟨exz⟩ := nonempty_image_arrowHom_iso (hX := hX) hY δ x z
  obtain ⟨ezx⟩ := nonempty_image_arrowHom_iso (hX := hX) hY δ z x
  let adjK₀ := homImageAdjunction Φ hx hz adj
  have hη₀ : HasPartner hY adjK₀.unit := by
    rw [homImageAdjunction_unit Φ hx hz adj]
    exact (hasPartner_of_isIso _).comp ((hη.image hY δ).comp (hasPartner_of_isIso _))
  have hε₀ : HasPartner hY adjK₀.counit := by
    rw [homImageAdjunction_counit Φ hx hz adj]
    exact (hasPartner_of_isIso _).comp ((hε.image hY δ).comp (hasPartner_of_isIso _))
  exact exists_adjunction_ofSquares hY exz ezx adjK₀ hη₀ hε₀ (q := q) (q' := q')
    ((conjugateEquiv_homImage Φ hx hz adj _).trans (congrArg _ hm))

include hY in
/-- **A splitting in the target of an exact idempotent of the source is invertible**, when
whiskering makes it regular in the source. -/
theorem isIso_homMk_of_split_image {u x z : X.Obj} {f : (X.homSpace u x).Obj}
    {g : (X.homSpace x u).Obj} {r : (X.homSpace u z).Obj} {r' : (X.homSpace z u).Obj}
    (adjf : Bicategory.Adjunction ((arrowHom hX u x).obj (hoCat.mk f))
      ((arrowHom hX x u).obj (hoCat.mk g)))
    (adjr : Bicategory.Adjunction ((arrowHom hX u z).obj (hoCat.mk r))
      ((arrowHom hX z u).obj (hoCat.mk r')))
    (hf : HasSection hX f g) (hr : HasSection hX r r')
    {K : (X.homSpace x z).Obj} {K' : (X.homSpace z x).Obj}
    (adj : Bicategory.Adjunction ((arrowHom hX x z).obj (hoCat.mk K))
      ((arrowHom hX z x).obj (hoCat.mk K')))
    (hη : HasPartner hX adj.unit) (hε : HasPartner hX adj.counit)
    {q : hoCat.mk K ⟶ hoCat.mk K} {q' : hoCat.mk K' ⟶ hoCat.mk K'}
    (hm : Bicategory.conjugateEquiv adj adj ((arrowHom hX x z).map q) =
      (arrowHom hX z x).map q')
    (hq : IsIdRetractClass q) (hq' : IsIdRetractClass q')
    (i : (arrowHom hX u z).obj (hoCat.mk r) ⟶
      (arrowHom hX u x).obj (hoCat.mk f) ≫ (arrowHom hX x z).obj (hoCat.mk K))
    (pr : (arrowHom hX u x).obj (hoCat.mk f) ≫ (arrowHom hX x z).obj (hoCat.mk K) ⟶
      (arrowHom hX u z).obj (hoCat.mk r))
    (hi : i ≫ pr = 𝟙 _)
    (hpr : pr ≫ i = (arrowHom hX u x).obj (hoCat.mk f) ◁ (arrowHom hX x z).map q)
    (hK : ∀ A : markedObj (n := n + 1) hX u ⟶ markedObj (n := n + 1) hX u,
      Function.Bijective fun t : A ≫ (arrowHom hX u x).obj (hoCat.mk f) ⟶
          (arrowHom hX u x).obj (hoCat.mk f) => Bicategory.whiskerBetween i pr t)
    {c : (Y.homSpace (objMap δ x) (objMap δ z)).Obj}
    {h : (Y.homSpace (objMap δ z) (objMap δ x)).Obj}
    {π : hoCat.mk (objMap (homSpaceMap δ x z) K) ⟶ hoCat.mk c}
    {ι : hoCat.mk c ⟶ hoCat.mk (objMap (homSpaceMap δ x z) K)}
    {π' : hoCat.mk (objMap (homSpaceMap δ z x) K') ⟶ hoCat.mk h}
    {ι' : hoCat.mk h ⟶ hoCat.mk (objMap (homSpaceMap δ z x) K')}
    (hι : ι ≫ π = 𝟙 _) (hι' : ι' ≫ π' = 𝟙 _)
    (hπ : π ≫ ι = (hoCat.map (homSpaceMap δ x z)).map q)
    (hπ' : π' ≫ ι' = (hoCat.map (homSpaceMap δ z x)).map q') :
    IsIso (hoCat.homMk c) ∧ hoCat.homMk (objMap (homSpaceMap δ u x) f) ≫ hoCat.homMk c =
      hoCat.homMk (objMap (homSpaceMap δ u z) r) := by
  let Φ := cellsPseudofunctor hX.1.1 hY.1.1 δ
  let hu := obj_markedObj (n := n + 1) hX hY δ u
  let hx := obj_markedObj (n := n + 1) hX hY δ x
  let hz := obj_markedObj (n := n + 1) hX hY δ z
  obtain ⟨eux⟩ := nonempty_image_arrowHom_iso (hX := hX) hY δ u x
  obtain ⟨exu⟩ := nonempty_image_arrowHom_iso (hX := hX) hY δ x u
  obtain ⟨euz⟩ := nonempty_image_arrowHom_iso (hX := hX) hY δ u z
  obtain ⟨exz⟩ := nonempty_image_arrowHom_iso (hX := hX) hY δ x z
  let ef := eux.app (hoCat.mk f)
  let er := euz.app (hoCat.mk r)
  let eK := exz.app (hoCat.mk K)
  obtain ⟨adjK, hηK, hεK, hmK⟩ := exists_adjunction_image hY δ adj hη hε hm
  obtain ⟨hsplit, hidem⟩ := split_homImage Φ hu hx hz hi hpr ef eK er
  refine isIso_homMk_of_split (π := π) (ι := ι) (π' := π') (ι' := ι')
    (((homImageAdjunction Φ hu hx adjf).ofIsoLeft ef).ofIsoRight (exu.app (hoCat.mk g)))
    (hf.image hY δ) (hr.image hY δ) adjK hηK hεK hι hι'
    (((congrArg _ (congrArg _ hπ)).trans hmK).trans (congrArg _ hπ'.symm))
    (hπ.symm ▸ keepsIdRetracts_map (homSpaceMap δ x z) _ q hq)
    (hπ'.symm ▸ keepsIdRetracts_map (homSpaceMap δ z x) _ q' hq') _ _ hsplit (hidem.trans ?_) ?_
  · exact congrArg (_ ◁ ·) ((NatIso.naturality_1 exz q).trans
      (congrArg (arrowHom hY (objMap δ x) (objMap δ z)).map hπ.symm))
  · exact fun A => Bicategory.bijective_whisker_congr ef eK er _ _ A
      (bijective_whisker_homImage Φ hu hx hz adjf adjr i pr hK A)

end HigherFusion

end
