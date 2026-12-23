/-
Undoing a transposition in the target of a map.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.Replacement
import Canon.HigherFusion.GappedBoundary.Proofs.Transposition.DualTranspose

/-!
# Transposition in the source of a map, undone in the target

Let `ι` be a map of symmetric monoidal complete 3-fold Segal spaces and `q` a dual of `p` in the
source. The arrows from `x` to `p` pass to arrows from an object equivalent to `q ⊗ x` to a unit,
keeping classes of retracts of identities, so that their images in the target are recovered by a
functor. Hence what splits there after transposition splits before it.

* `HigherFusion.CompSpan.Point.image`, `HigherFusion.CompSpan.whiskerFstImageIso`: whiskering is
  natural in maps of compositions.
* `HigherFusion.exists_transposition_retraction`: the transposition.
-/

universe v

open CategoryTheory MonoidalCategory HigherCat HigherCat.NUpleSimplicialSpace
  BraidedDualizability.Reading

noncomputable section

namespace HigherFusion

section Squares

variable {P P₁ P₂ Q Q₁ Q₂ : Type*} [Category P] [Category P₁] [Category P₂] [Category Q]
  [Category Q₁] [Category Q₂]

/-- Two squares of functors make one. -/
theorem exists_square_comp {F : P ⥤ P₁} {F' : P₁ ⥤ P₂} {a : P ⥤ Q} {b : P₁ ⥤ Q₁} {c : P₂ ⥤ Q₂}
    (h : ∃ G, Nonempty (a ⋙ G ≅ F ⋙ b)) (h' : ∃ G, Nonempty (b ⋙ G ≅ F' ⋙ c)) :
    ∃ G, Nonempty (a ⋙ G ≅ (F ⋙ F') ⋙ c) := by
  obtain ⟨G, ⟨e⟩⟩ := h
  obtain ⟨G', ⟨e'⟩⟩ := h'
  exact ⟨G ⋙ G', ⟨(Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e G' ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft F e' ≪≫
      (Functor.associator _ _ _).symm⟩⟩

end Squares

section Fixed

variable {n : ℕ} {Y : NUpleSimplicialSpace.{v} (n + 2)} (hY : IsCompleteNFoldSegal Y)

/-- Composition last with an arrow in the class of an identity is the identity functor. -/
theorem nonempty_compRight_iso_id (a : Y.Obj) {b : Y.Obj} {k : hoCat (Y.homSpace b b)}
    (hk : hoCat.homMk k.as = 𝟙 (hoCat.mk b)) : Nonempty (compRight hY a k ≅ 𝟭 _) := by
  obtain ⟨i⟩ := nonempty_iso_of_homMk_eq hY (a := k.as) (a' := Y.idHom b)
    (hk.trans (hoCat.homMk_idHom b).symm)
  obtain ⟨e⟩ := nonempty_compFunctor_rightUnit hY (a := a) (b := b)
  exact ⟨compRightIso hY i a ≪≫ e⟩

/-- Composition first with an arrow in the class of an identity is the identity functor. -/
theorem nonempty_compLeft_iso_id (c : Y.Obj) {a : Y.Obj} {k : hoCat (Y.homSpace a a)}
    (hk : hoCat.homMk k.as = 𝟙 (hoCat.mk a)) : Nonempty (compLeft hY c k ≅ 𝟭 _) := by
  obtain ⟨i⟩ := nonempty_iso_of_homMk_eq hY (a := k.as) (a' := Y.idHom a)
    (hk.trans (hoCat.homMk_idHom a).symm)
  obtain ⟨e⟩ := nonempty_compFunctor_leftUnit hY (a := a) (b := c)
  exact ⟨compLeftIso hY i c ≪≫ e⟩

end Fixed

namespace CompSpan

variable {n : ℕ} {A B D A' B' D' : NUpleSimplicialSpace.{0} (n + 2)} {s : CompSpan A B D}
  {s' : CompSpan A' B' D'} {q : s.apex ⟶ s'.apex} {fA : A ⟶ A'} {fB : B ⟶ B'} {fD : D ⟶ D'}
  (eA : q ≫ s'.first = s.first ≫ fA) (eB : q ≫ s'.second = s.second ≫ fB)
  (eD : q ≫ s'.third = s.third ≫ fD) {a a' : A.Obj} {b b' : B.Obj} {d d' : D.Obj}

/-- The image of a composable pair under a map of compositions. -/
def Point.image (τ : s.Point a b d) :
    s'.Point (objMap fA a) (objMap fB b) (objMap fD d) where
  pt := objMap q τ.pt
  fst_eq := (congrArg (fun f => objMap f τ.pt) eA).trans (congrArg (objMap fA) τ.fst_eq)
  snd_eq := (congrArg (fun f => objMap f τ.pt) eB).trans (congrArg (objMap fB) τ.snd_eq)
  third_eq := (congrArg (fun f => objMap f τ.pt) eD).trans (congrArg (objMap fD) τ.third_eq)

/-- Whiskering is natural in maps of compositions. -/
def whiskerFstImageIso (τ : s.Point a b d) (τ' : s.Point a' b' d')
    (k : hoCat (A.homSpace a a')) :
    s.whiskerFst τ τ' k ⋙ hoCat.map (homSpaceMap fD d d') ≅
      hoCat.map (homSpaceMap fB b b') ⋙
        s'.whiskerFst (τ.image eA eB eD) (τ'.image eA eB eD)
          ((hoCat.map (homSpaceMap fA a a')).obj k) :=
  Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _
      (arrowCompMapIso s.isPairSpan s'.isPairSpan eA eB eD τ τ' (τ.image eA eB eD)
        (τ'.image eA eB eD) rfl rfl).symm ≪≫
    NatIso.ofComponents (fun _ => Iso.refl _) fun f => by
      refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
      exact congrArg (s'.comp _ _).map
        (Prod.ext ((hoCat.map (homSpaceMap fA a a')).map_id k) rfl)

include eA eB eD in
/-- A transposition followed by compositions with fixed arrows commutes with maps. -/
theorem exists_transposeArrow_image {U : NUpleSimplicialSpace.{0} (n + 2)}
    {la : CompSpan U D D} (hD : IsCompleteNFoldSegal D) (hD' : IsCompleteNFoldSegal D')
    {o q₀ : U.Obj} {f₁ fx : A.Obj} {p₀ d₀ : B.Obj} {f₂ r w x₀ y₀ : D.Obj}
    (σu : la.Point o f₂ f₂) (τ₁ : la.Point q₀ f₂ r) (τ₂ : s.Point f₁ p₀ r) (σx : s.Point fx d₀ w)
    (η : hoCat (U.homSpace o q₀)) (c : hoCat (A.homSpace f₁ fx))
    (β : hoCat (D.homSpace w y₀)) (α : hoCat (D.homSpace x₀ f₂)) :
    ∃ G, Nonempty (hoCat.map (homSpaceMap fB p₀ d₀) ⋙ G ≅
      (transposeArrow hD σu τ₁ τ₂ σx η c ⋙ compRight hD f₂ β ⋙ compLeft hD y₀ α) ⋙
        hoCat.map (homSpaceMap fD x₀ y₀)) := by
  unfold transposeArrow
  refine exists_square_comp (exists_square_comp
      ⟨_, ⟨(s.whiskerFstImageIso eA eB eD τ₂ σx c).symm⟩⟩
      ⟨_, ⟨(compLeftMapIso hD hD' fD _ w).symm⟩⟩)
    (exists_square_comp ⟨_, ⟨(compRightMapIso hD hD' fD f₂ β).symm⟩⟩
      ⟨_, ⟨(compLeftMapIso hD hD' fD α y₀).symm⟩⟩)

end CompSpan

variable {D C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (hD : IsSymmetricMonoidalComplete D)
  (hC : IsSymmetricMonoidalComplete C) (ι : D ⟶ C)

include hC in
/-- **Transposition in the source of a map, with a retraction in the target.** The arrows from
`x` to `p` pass to arrows from an object equivalent to `q ⊗ x` to a unit, keeping classes of
retracts of identities, and a functor in the target takes the images of these back to the images
of the arrows. -/
theorem exists_transposition_retraction {p q : (D.obj (1 : ℕ)).Obj}
    (hpq : @ExactPairing _ _ (tensorCategory hD) (hoCat.mk p) (hoCat.mk q))
    (x : (D.obj (1 : ℕ)).Obj) :
    ∃ (z d : (D.obj (1 : ℕ)).Obj)
      (W : hoCat ((D.obj (1 : ℕ)).homSpace x p) ⥤ hoCat ((D.obj (1 : ℕ)).homSpace z d)),
      TensorCat.IsUnitObj D d ∧
      (letI := tensorCategory hD; Nonempty (hoCat.mk z ≅ hoCat.mk q ⊗ hoCat.mk x)) ∧
      KeepsIdRetracts W ∧
      ∃ G, Nonempty (W ⋙ hoCat.map (homSpaceMap (ι.app (1 : ℕ)) z d) ⋙ G ≅
        hoCat.map (homSpaceMap (ι.app (1 : ℕ)) x p)) := by
  let _ := tensorCategory hD
  let _ := hpq
  have hA := hD.2 (1 : ℕ)
  have hA' := hC.2 (1 : ℕ)
  obtain ⟨t, f₁, g, f₂, n, z₀, r, τ₃, τ₂, τ₁, τ₀, k₃, k₂, k₁, k₀, ⟨a⟩, ⟨b⟩, ⟨φ⟩⟩ :=
    exists_triple hD p q x
  obtain ⟨t', f', g', w', n', z', r', τ₃', τ₂', τ₁', τ₀', k₃', k₂', k₁', k₀', ⟨a'⟩, ⟨b'⟩, ⟨c'⟩⟩ :=
    exists_triple hD p q p
  let υ := unitUnderIso hD f₂
  let δ := unitUnderIso hD f₁
  -- the data of the transposition and of its inverse
  obtain ⟨η, hη⟩ := exists_hoCat_homMk_eq hD
    (υ.hom ≫ η_ (hoCat.mk p) (hoCat.mk q) ≫ (a.hom ⊗ₘ b.hom) ≫ pointHom hD τ₃)
  obtain ⟨k, hk⟩ := exists_hoCat_homMk_eq hD (a.inv ≫ a'.hom)
  obtain ⟨k', hk'⟩ := exists_hoCat_homMk_eq hD (a'.inv ≫ a.hom)
  obtain ⟨lt, hlt⟩ := exists_hoCat_homMk_eq hD (b.inv ≫ b'.hom)
  obtain ⟨e, he, hes⟩ := exists_whiskerFst_tensorLeftUnit hD f₂ w'
  let m := ((tensorSpan hD).comp τ₃ τ₃').obj (k, lt)
  obtain ⟨μ, hμ⟩ := exists_hoCat_homMk_eq hD
    (inv (hoCat.homMk e.as) ≫ hoCat.homMk η.as ≫ hoCat.homMk m.as)
  obtain ⟨e₀, he₀⟩ := exists_hoCat_homMk_eq hD
    (inv (pointHom hD τ₀') ≫ (inv b'.hom ⊗ₘ c'.inv) ≫ ε_ (hoCat.mk p) (hoCat.mk q) ≫ δ.inv)
  let one := hoCat.mk ((D.obj (1 : ℕ)).idHom f₁)
  let X := (compFunctor hA w' r' f₁).obj
    (((tensorSpan hD).comp (tensorLeftUnit hD w') τ₁').obj
        (μ, hoCat.mk ((D.obj (1 : ℕ)).idHom w')),
      ((tensorSpan hD).comp τ₂' (tensorRightUnit hD f₁)).obj (k', e₀))
  have hkk : hoCat.homMk k.as ≫ hoCat.homMk k'.as = 𝟙 _ := by simp [hk, hk']
  have hμ' : hoCat.homMk e.as ≫ hoCat.homMk μ.as = hoCat.homMk η.as ≫ hoCat.homMk m.as := by
    rw [hμ, IsIso.hom_inv_id_assoc]
  have hX : IsIso (hoCat.homMk X.as) := by
    rw [homMk_compFunctor_obj, homMk_tensorSpan_whiskerRight, homMk_tensorSpan_comp', he₀]
    refine isIso_leftZigzag_transpose (pointHom_assoc hD t' τ₃' τ₂' τ₁' τ₀' k₃' k₂' k₁' k₀')
      (a := a.hom) (b := b'.hom) (υ := υ.hom) (e := hoCat.homMk e.as) (ψ := c'.inv)
      (δ := δ.inv) hkk ?_
    refine hμ'.trans ?_
    rw [homMk_tensorSpan_comp', hη, hk, hlt]
    simp only [Category.assoc, IsIso.hom_inv_id_assoc, tensorHom_comp_tensorHom_assoc,
      Iso.hom_inv_id_assoc]
  obtain ⟨ek⟩ := nonempty_iso_of_homMk_eq hA
    (a := ((compFunctor hA f₁ f' f₁).obj (k, k')).as) (a' := one.as)
    ((homMk_compFunctor_obj hA k k').trans (hkk.trans (hoCat.homMk_idHom f₁).symm))
  obtain ⟨eμ⟩ := nonempty_iso_of_homMk_eq hA
    ((homMk_compFunctor_obj hA e μ).trans (hμ'.trans (homMk_compFunctor_obj hA η m).symm))
  obtain ⟨c₁⟩ := nonempty_transposeArrow_whisker hA hA (tensorAssoc hD) t t' τ₃ τ₂ τ₁ τ₀ τ₃' τ₂'
    τ₁' τ₀' k₃ k₂ k₁ k₀ k₃' k₂' k₁' k₀' (tensorLeftUnit hD f₂) (tensorLeftUnit hD w') hes
    (tensorRightUnit hD f₁) η μ lt ek eμ e₀
  -- moving the ends
  obtain ⟨α, hα⟩ := exists_hoCat_homMk_eq hD φ.inv
  obtain ⟨α', hα'⟩ := exists_hoCat_homMk_eq hD φ.hom
  obtain ⟨β, hβ⟩ := exists_hoCat_homMk_eq hD c'.hom
  obtain ⟨β', hβ'⟩ := exists_hoCat_homMk_eq hD (inv (hoCat.homMk X.as) ≫ c'.inv)
  obtain ⟨iβ⟩ := nonempty_compRight_iso_id hA f₂ (k := (compFunctor hA p f₁ p).obj
      ((compFunctor hA p w' f₁).obj (β, X), β')) (by
    rw [homMk_compFunctor_obj, homMk_compFunctor_obj, hβ, hβ']
    simp)
  obtain ⟨iα⟩ := nonempty_compLeft_iso_id hA p (k := (compFunctor hA x f₂ x).obj (α', α)) (by
    rw [homMk_compFunctor_obj, hα, hα']
    simp)
  obtain ⟨c₂⟩ := nonempty_compRight_comp hA (a := f₂) β X
  obtain ⟨c₃⟩ := nonempty_compRight_comp hA (a := f₂) ((compFunctor hA p w' f₁).obj (β, X)) β'
  obtain ⟨c₄⟩ := nonempty_compLeft_comp hA (d := p) α' α
  let W := compLeft hA p α ⋙ compRight hA f₂ β ⋙
    (tensorSpan hD).whiskerFst τ₀ τ₀' lt ⋙ compRight hA z₀ e₀
  let R := transposeArrow hA (tensorLeftUnit hD f₂) τ₁ τ₂ (tensorRightUnit hD f₁) η one ⋙
    compRight hA f₂ β' ⋙ compLeft hA p α'
  have hR : Nonempty (W ⋙ R ≅ 𝟭 _) := by
    let L := compLeft hA p α
    refine ⟨(?_ : W ⋙ R ≅ L ⋙ (compRight hA f₂ β ⋙ compRight hA f₂ X) ⋙
      compRight hA f₂ β' ⋙ compLeft hA p α') ≪≫ ?_⟩
    · exact Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft L
        (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _
          ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight c₁ _) ≪≫
            (Functor.associator _ _ _).symm)
    · exact Functor.isoWhiskerLeft L ((Functor.associator _ _ _).symm ≪≫
          Functor.isoWhiskerRight (Functor.isoWhiskerRight c₂ _ ≪≫ c₃ ≪≫ iβ) _ ≪≫
            Functor.leftUnitor _) ≪≫ c₄ ≪≫ iα
  obtain ⟨iR⟩ := hR
  refine ⟨z₀, unitUnder f₁, W, ⟨hD.1, objMap (D.map (gammaToZero 1)) f₁, ?_⟩,
    ⟨(@asIso _ _ _ _ (pointHom hD τ₀) inferInstance).symm ≪≫ (b.symm ⊗ᵢ φ.symm)⟩,
    (keepsIdRetracts_sectR_spanComp (isPairSpan_comp hA f₂ x p) α).comp
      ((keepsIdRetracts_compRight hA f₂ β).comp
        ((keepsIdRetracts_whiskerFst _ τ₀ τ₀' lt).comp (keepsIdRetracts_compRight hA z₀ e₀))),
    ?_⟩
  · have hz : (gammaFromZero : @Quiver.Hom SegalGamma _ _ _) = SegalGamma.unitHom (1 : ℕ) :=
      SegalGamma.hom_zero_ext _ _
    rw [← hz]
    exact (congrArg (fun f => objMap f f₁) (D.map_comp (gammaToZero 1) gammaFromZero)) ▸
      IsEquivalentObj.refl _ _
  obtain ⟨G, ⟨iG⟩⟩ := CompSpan.exists_transposeArrow_image (s := tensorSpan hD)
    (s' := tensorSpan hC) (q := ι.app (2 : ℕ)) (fA := ι.app (1 : ℕ)) (fB := ι.app (1 : ℕ))
    (fD := ι.app (1 : ℕ)) (ι.naturality _).symm (ι.naturality _).symm (ι.naturality _).symm
    (la := tensorSpan hD) hA hA' (tensorLeftUnit hD f₂) τ₁ τ₂
    (tensorRightUnit hD f₁) η one β' α'
  exact ⟨G, ⟨Functor.isoWhiskerLeft W iG ≪≫ (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight iR _ ≪≫ Functor.leftUnitor _⟩⟩

end HigherFusion

end
