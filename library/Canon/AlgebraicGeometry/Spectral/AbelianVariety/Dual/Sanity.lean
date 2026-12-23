import Canon.AlgebraicGeometry.Spectral.AbelianVariety.Dual
import Canon.Lemmas.ComplementaryLemmas.Spectral.FibreHomotopyTransitive
import Canon.Lemmas.ComplementaryLemmas.Spectral.PointsCMon
import Canon.Lemmas.InfinityCat.MappingSpaces.FibrePassage
import Canon.Lemmas.FurtherNotions.MappingSpectrum.ClassifyingFunctor
import Canon.Lemmas.SatakeTheory.IndCompletion.TwistedArrowNerve

noncomputable section DualTests

universe u

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory Simplicial SSet
  AlgebraicGeometry.Spectral ComplementaryLemmas.Spectral

namespace ComplementaryLemmas.Spectral.DualSanity

/-- The element of a monoid that a twisted arrow is. -/
def arrowElement {M : Type} [Monoid M] (x : TwistedArrow (SingleObj M)) : M := x.2

/-- In a monoid the composite of `f` and `h` is the product `h * f`. -/
theorem isComposite_singleObj {M : Type} [Monoid M] (f g h : M) :
    IsComposite (D := nerve (SingleObj M)) (T := Δ[0])
      (const (ComposableArrows.mk₁ (X₀ := SingleObj.star M) (X₁ := SingleObj.star M) f))
      (const (ComposableArrows.mk₁ (X₀ := SingleObj.star M) (X₁ := SingleObj.star M) g))
      (snd _ _ ≫ SSet.yonedaEquiv.symm
        (ComposableArrows.mk₁ (X₀ := SingleObj.star M) (X₁ := SingleObj.star M) h)) ↔
      h * f = g := by
  constructor
  · rintro ⟨H, hH⟩
    let v : (Δ[0] ⊗ Δ[1] : SSet.{0}) _⦋1⦌ :=
      (SSet.yonedaEquiv (stdSimplex.isTerminalObj₀.from _), SSet.yonedaEquiv (𝟙 Δ[1]))
    let w : (Δ[0] : SSet.{0}) _⦋0⦌ := SSet.yonedaEquiv (𝟙 _)
    have hv₀ : (Δ[0] ⊗ Δ[1] : SSet.{0}).map (SimplexCategory.δ 1).op v = ι₀.app _ w := by
      refine Prod.ext ?_ ?_ <;> ext i <;> fin_cases i <;> rfl
    have hv₁ : (Δ[0] ⊗ Δ[1] : SSet.{0}).map (SimplexCategory.δ 0).op v = ι₁.app _ w := by
      refine Prod.ext ?_ ?_ <;> ext i <;> fin_cases i <;> rfl
    let T := SatakeTheory.twistedChains (SingleObj M)
    let e : ComposableArrows (TwistedArrow (SingleObj M)) 1 := T.app _ (H.h.app _ v)
    have e₀ : (arrowElement (e.obj 0)) = f := by
      have h := NatTrans.naturality_apply (H.h ≫ T) (SimplexCategory.δ (1 : Fin 2)).op v
      rw [hv₀] at h
      exact (congrArg (fun k : ComposableArrows (TwistedArrow (SingleObj M)) 0 =>
        arrowElement (k.obj 0)) (h.symm.trans
          (congrArg (fun k => (k ≫ T).app _ w) H.h₀))).trans rfl
    have e₁ : (arrowElement (e.obj 1)) = g := by
      have h := NatTrans.naturality_apply (H.h ≫ T) (SimplexCategory.δ (0 : Fin 2)).op v
      rw [hv₁] at h
      exact (congrArg (fun k : ComposableArrows (TwistedArrow (SingleObj M)) 0 =>
        arrowElement (k.obj 0)) (h.symm.trans
          (congrArg (fun k => (k ≫ T).app _ w) H.h₁))).trans rfl
    have hm := (e.map' 0 1).2
    have hh := congrArg (fun k => (k.app _ v)) hH
    have a₂ := congrArg Prod.snd hh
    have a₁ := congrArg Prod.fst hh
    have b₂ : ((e.map' 0 1).1.2 : M) = h :=
      (congrArg (fun k : ComposableArrows (SingleObj M) 1 => (k.map' 0 1 : M)) a₂).trans rfl
    have b₁ : ((e.map' 0 1).1.1.unop : M) = 1 :=
      (congrArg (fun k : ComposableArrows (SingleObj M) 1 => (k.map' 0 1 : M))
        ((SatakeTheory.twistedChains_fst _).trans a₁)).trans rfl
    have hm' : arrowElement (e.obj 1) = ((e.map' 0 1).1.2 : M) * arrowElement (e.obj 0) *
        ((e.map' 0 1).1.1.unop : M) := hm.symm.trans rfl
    rw [← e₁, hm', b₁, b₂, e₀, mul_one]
  · rintro rfl
    have := SatakeTheory.isIso_twistedChains (SingleObj M)
    let T := SatakeTheory.twistedChains (SingleObj M)
    let x (m : M) : TwistedArrow (SingleObj M) := ⟨(op (SingleObj.star M), SingleObj.star M), m⟩
    let m : x f ⟶ x (h * f) :=
      ⟨(𝟙 (op (SingleObj.star M)), (h : SingleObj.star M ⟶ SingleObj.star M)), mul_one (h * f)⟩
    let k : Δ[0] ⊗ Δ[1] ⟶ edgewiseSubdivision.obj (nerve (SingleObj M)) :=
      snd _ _ ≫ SSet.yonedaEquiv.symm (ComposableArrows.mk₁ m) ≫ inv T
    have hT (y : TwistedArrow (SingleObj M))
        (z : (edgewiseSubdivision.obj (nerve (SingleObj M))) _⦋0⦌)
        (hz : (T.app _ z : ComposableArrows (TwistedArrow (SingleObj M)) 0).obj 0 = y) :
        (const (nerveEquiv.symm y) : Δ[0] ⟶ nerve (TwistedArrow (SingleObj M))) = const z ≫ T :=
      (congrArg const (ComposableArrows.ext₀ hz.symm)).trans (const_comp _ _).symm
    have h₀ : ι₀ ≫ k = const (ComposableArrows.mk₁
        (X₀ := SingleObj.star M) (X₁ := SingleObj.star M) f) := by
      rw [← cancel_mono T, Category.assoc, Category.assoc, Category.assoc, IsIso.inv_hom_id,
        Category.comp_id, ι₀_snd_assoc, const_comp]
      exact (congrArg const (ComposableArrows.ext₀ rfl)).trans (hT (x f) _ rfl)
    have h₁ : ι₁ ≫ k = const (ComposableArrows.mk₁
        (X₀ := SingleObj.star M) (X₁ := SingleObj.star M) (h * f)) := by
      rw [← cancel_mono T, Category.assoc, Category.assoc, Category.assoc, IsIso.inv_hom_id,
        Category.comp_id, ι₁_snd_assoc, const_comp]
      exact (congrArg const (ComposableArrows.ext₀ rfl)).trans (hT (x (h * f)) _ rfl)
    refine ⟨{ h := k, h₀ := h₀, h₁ := h₁, rel := by ext _ ⟨⟨_, hx⟩, _⟩; exact hx.elim }, ?_⟩
    have hp : inv T ≫ (nerve (SingleObj M)).twistedDiagonal =
        lift (nerveMap (CategoryOfElements.π (Functor.hom _) ⋙ CategoryTheory.Prod.fst _ _) ≫
          (nerveOppositeIso (SingleObj M)).hom)
          (nerveMap (CategoryOfElements.π (Functor.hom _) ⋙ CategoryTheory.Prod.snd _ _)) := by
      rw [IsIso.inv_comp_eq]
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · rw [Category.assoc, lift_fst]
        ext n s
        exact (SatakeTheory.twistedChains_fst s).symm
      · rw [Category.assoc, lift_snd]
        ext n s
        exact (SatakeTheory.twistedChains_snd s).symm
    change k ≫ _ = _
    rw [Category.assoc, Category.assoc, hp]
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp only [Category.assoc, lift_fst]
      have h₂ : SSet.yonedaEquiv.symm (ComposableArrows.mk₁ m) ≫
          nerveMap (CategoryOfElements.π (Functor.hom _) ⋙ CategoryTheory.Prod.fst _ _) ≫
            (nerveOppositeIso (SingleObj M)).hom =
          const (nerveEquiv.symm (SingleObj.star M) : (nerve (SingleObj M)) _⦋0⦌) := by
        apply SSet.yonedaEquiv.injective
        exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
      rw [h₂]
      refine (comp_const _ _).trans (Eq.trans ?_ ((congrArg (fst _ _ ≫ ·) (const_comp _ _)).trans
        (comp_const _ _)).symm)
      refine congrArg const ?_
      change @Eq (ComposableArrows (SingleObj M) 0) _ _
      exact ComposableArrows.ext₀ rfl
    · simp only [Category.assoc, lift_snd]
      refine congrArg (snd _ _ ≫ ·) (SSet.yonedaEquiv.injective ?_)
      exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

/-! ### Universal pairings -/

section Pairings

variable {Q T T₁ T₂ T' : SSet.{u}} {X : T ⟶ Q ⊗ nerve (AsSmall.{u} FinBasedSet.Skel)}
  {Y : T₁ ⟶ Q ⊗ nerve (AsSmall.{u} FinBasedSet.Skel)}
  {Y' : T₂ ⟶ Q ⊗ nerve (AsSmall.{u} FinBasedSet.Skel)}
  {Z : T' ⟶ Q ⊗ nerve (AsSmall.{u} FinBasedSet.Skel)}

/-- Homotopies over a left fibration can be composed. -/
theorem homotopicOver_trans {K : SSet.{u}} (hZ : leftFibrations Z) {a b c : K ⟶ T'}
    (h : HomotopicOver Z a b) (h' : HomotopicOver Z b c) : HomotopicOver Z a c := by
  obtain ⟨H, hH⟩ := h
  obtain ⟨H', hH'⟩ := h'
  obtain ⟨L, h₀, h₁, hL⟩ := exists_homotopy_trans hZ H.h H'.h H.h₀ H.h₁ hH H'.h₀ H'.h₁ hH'
  exact ⟨InfinityCat.homotopyOfCylinder L h₀ h₁, hL⟩

/-- A homotopy over a base can be restricted along a map. -/
theorem homotopicOver_precomp {K K' : SSet.{u}} {a b : K ⟶ T'} (h : HomotopicOver Z a b)
    (e : K' ⟶ K) : HomotopicOver Z (e ≫ a) (e ≫ b) := by
  obtain ⟨H, hH⟩ := h
  refine ⟨KanHomotopy.homotopyPrecomp e H, ?_⟩
  change (e ▷ Δ[1] ≫ H.h) ≫ Z = _
  rw [Category.assoc, hH, whiskerRight_fst_assoc, Category.assoc]

/-- Universal pairings of `X` with two functors `Y` and `Y'` differ by an equivalence. -/
theorem exists_equivalence (hZ : leftFibrations Z) {μ : CMonPairing X Y Z}
    {μ' : CMonPairing X Y' Z} (h : μ.ExhibitsRightDual) (h' : μ'.ExhibitsRightDual)
    (hY : IsCMonValued Y) (hY' : IsCMonValued Y') :
    ∃ (f : T₁ ⟶ T₂) (hf : f ≫ Y' = Y) (g : T₂ ⟶ T₁) (_ : g ≫ Y = Y'),
      HomotopicOver Z (pairingMapRight X f hf ≫ μ'.map) μ.map ∧
        HomotopicOver Y (f ≫ g) (𝟙 _) ∧ HomotopicOver Y' (g ≫ f) (𝟙 _) := by
  obtain ⟨f, hf, hμ⟩ := (h' Y hY).1 μ
  obtain ⟨g, hg, hμ'⟩ := (h Y' hY').1 μ'
  have key {S S' : SSet.{u}} {V : S ⟶ _} {V' : S' ⟶ _} {ν : CMonPairing X V Z}
      {ν' : CMonPairing X V' Z} {a : S ⟶ S'} (ha : a ≫ V' = V) {b : S' ⟶ S} (hb : b ≫ V = V')
      (k : HomotopicOver Z (pairingMapRight X a ha ≫ ν'.map) ν.map)
      (k' : HomotopicOver Z (pairingMapRight X b hb ≫ ν.map) ν'.map) :
      HomotopicOver Z (pairingMapRight X (a ≫ b) (by rw [Category.assoc, hb, ha]) ≫ ν.map)
        (pairingMapRight X (𝟙 _) (Category.id_comp V) ≫ ν.map) := by
    have e₁ : pairingMapRight X (a ≫ b) (by rw [Category.assoc, hb, ha]) =
        pairingMapRight X a ha ≫ pairingMapRight X b hb :=
      pullback.hom_ext
        ((pullback.lift_fst _ _ _).trans ((Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans (pullback.lift_fst _ _ _))).symm)
        ((pullback.lift_snd _ _ _).trans ((Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
            ((pullback.lift_snd_assoc _ _ _ _).trans (Category.assoc _ _ _)))).symm)
    have e₂ : pairingMapRight X (𝟙 _) (Category.id_comp V) = 𝟙 _ := by
      apply pullback.hom_ext <;> simp [pairingMapRight]
    rw [e₁, e₂, Category.assoc, Category.id_comp]
    exact homotopicOver_trans hZ (homotopicOver_precomp k' _) k
  exact ⟨f, hf, g, hg, hμ, (h Y hY).2 _ _ _ _ (key hf hg hμ hμ'),
    (h' Y' hY').2 _ _ _ _ (key hg hf hμ' hμ)⟩

end Pairings

/-! ### Duality -/

end ComplementaryLemmas.Spectral.DualSanity

end DualTests
