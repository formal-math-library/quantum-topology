/-
An exact factor from a unit corner and a split composite.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.TipInvertible.Descent
import Canon.HigherFusion.GappedBoundary.Proofs.TipInvertible.ExactFactor
import Canon.HigherFusion.GappedBoundary.Proofs.TipInvertible.RetractReadings
import Canon.HigherFusion.GappedBoundary.Proofs.TipInvertible.SectionInPart
import Canon.Lemmas.HigherFusion.GappedBoundary.WhiskerCorner

/-!
# Exact factors from corners

Let `f : u ⟶ x` and `r : u ⟶ p` have sections, let a retract class of `a : x ⟶ s` cut the unit of
`a` to an exact inclusion of the identity, and let `W` split its whiskering by `f`. If `W` is
`r` followed by some `π`, the endomorphisms of `f` and of `r` have the same image at `W` and `r`
makes the unit of `π` an exact inclusion, then `r` is an exact factor of `f`: the idempotent lives
on `a` followed by the adjoint of `π`.

* `HigherFusion.exists_isExactFactor_of_corner`
-/

open CategoryTheory HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace
open BraidedDualizability.Reading
open scoped Bicategory

noncomputable section

namespace CategoryTheory.Bicategory

variable {B : Type*} [Bicategory B] {a b c : B} {f : a ⟶ b} {k k' : b ⟶ c} {r : a ⟶ c}

/-- An endomorphism commuting with whiskered 2-morphisms does so after a change of the second
arrow. -/
theorem whiskered_comm_congr (i : k ≅ k') {θ : f ≫ k ⟶ f ≫ k} {A : a ⟶ a} {t : A ≫ f ⟶ f}
    (h : A ◁ θ ≫ (α_ _ _ _).inv ≫ t ▷ k = (α_ _ _ _).inv ≫ t ▷ k ≫ θ) :
    A ◁ (f ◁ i.inv ≫ θ ≫ f ◁ i.hom) ≫ (α_ _ _ _).inv ≫ t ▷ k' =
      (α_ _ _ _).inv ≫ t ▷ k' ≫ f ◁ i.inv ≫ θ ≫ f ◁ i.hom := by
  have e : A ◁ f ◁ i.hom ≫ (α_ _ _ _).inv ≫ t ▷ k' = (α_ _ _ _).inv ≫ t ▷ k ≫ f ◁ i.hom := by
    rw [← whisker_exchange]
    bicategory
  calc
    _ = A ◁ f ◁ i.inv ≫ (A ◁ θ ≫ (α_ _ _ _).inv ≫ t ▷ k) ≫ f ◁ i.hom := by
      simp [e]
    _ = _ := by
      rw [h]
      have e' : A ◁ f ◁ i.inv ≫ (α_ _ _ _).inv ≫ t ▷ k =
          (α_ _ _ _).inv ≫ t ▷ k' ≫ f ◁ i.inv := by
        rw [← whisker_exchange]
        bicategory
      simp [reassoc_of% e']

/-- Whiskering between two 2-morphisms does not change with the second arrow. -/
theorem whiskerBetween_congr_right (e : k ≅ k') (i : r ⟶ f ≫ k) (p : f ≫ k ⟶ r) {A : a ⟶ a}
    (t : A ≫ f ⟶ f) :
    whiskerBetween (i ≫ f ◁ e.hom) (f ◁ e.inv ≫ p) t = whiskerBetween i p t := by
  simp [whiskerBetween, ← whisker_exchange_assoc]

end CategoryTheory.Bicategory

namespace HigherFusion

variable {n : ℕ} {X : NUpleSimplicialSpace.{0} (n + 3)} (hX : IsCompleteNFoldSegal X)
  {u x p s : X.Obj}

/-- **An exact factor from a corner of the composite.** -/
theorem exists_isExactFactor_of_corner {f : (X.homSpace u x).Obj} {g : (X.homSpace x u).Obj}
    (adjf : Bicategory.Adjunction ((arrowHom hX u x).obj (hoCat.mk f))
      ((arrowHom hX x u).obj (hoCat.mk g))) (hf : HasSection hX f g)
    {r : (X.homSpace u p).Obj} {r' : (X.homSpace p u).Obj}
    (adjr : Bicategory.Adjunction ((arrowHom hX u p).obj (hoCat.mk r))
      ((arrowHom hX p u).obj (hoCat.mk r'))) (hr : HasSection hX r r')
    (h₁ : AdmitsAdjointCells (X.cells 1))
    (h₂ : ∀ y z, AdmitsAdjointCells ((X.homSpace y z).cells 1))
    (hic : ∀ {z : X.Obj} (K : (X.homSpace x z).Obj),
      IsIdempotentComplete (hoCat ((X.homSpace x z).homSpace K K)))
    (hfin : ∀ {z : X.Obj} {l l' : (X.homSpace u z).Obj}
      (v : hoCat ((X.homSpace u z).homSpace l l')) (s t : v ⟶ v), s ≫ t = 𝟙 v → t ≫ s = 𝟙 v)
    (hext : ∀ {z : X.Obj} {w : markedObj (n := n + 1) hX u ⟶ markedObj (n := n + 1) hX z}
      {A : markedObj (n := n + 1) hX u ⟶ markedObj (n := n + 1) hX u} {s t : A ≫ w ⟶ w},
      (∀ q : 𝟙 _ ⟶ A, q ▷ w ≫ s = q ▷ w ≫ t) → s = t)
    {a : (X.homSpace x s).Obj} {a' : markedObj (n := n + 1) hX s ⟶ markedObj (n := n + 1) hX x}
    (adja : Bicategory.Adjunction ((arrowHom hX x s).obj (hoCat.mk a)) a')
    (e : (arrowHom hX x s).obj (hoCat.mk a) ⟶ (arrowHom hX x s).obj (hoCat.mk a))
    (hee : e ≫ e = e) (σ' : (arrowHom hX x s).obj (hoCat.mk a) ≫ a' ⟶ 𝟙 _)
    (hσ : (adja.unit ≫ e ▷ a') ≫ σ' = 𝟙 _)
    {w W : (X.homSpace u s).Obj}
    (J : (arrowHom hX u x).obj (hoCat.mk f) ≫ (arrowHom hX x s).obj (hoCat.mk a) ≅
      (arrowHom hX u s).obj (hoCat.mk w))
    (inc : hoCat.mk W ⟶ hoCat.mk w) (prj : hoCat.mk w ⟶ hoCat.mk W) (hip : inc ≫ prj = 𝟙 _)
    (hpi : IsIdRetractClass (prj ≫ inc))
    (he : (arrowHom hX u s).map (prj ≫ inc) = J.inv ≫ _ ◁ e ≫ J.hom)
    {π : (X.homSpace p s).Obj} {π' : markedObj (n := n + 1) hX s ⟶ markedObj (n := n + 1) hX p}
    (adjπ : Bicategory.Adjunction ((arrowHom hX p s).obj (hoCat.mk π)) π')
    (φ : (arrowHom hX u p).obj (hoCat.mk r) ≫ (arrowHom hX p s).obj (hoCat.mk π) ≅
      (arrowHom hX u s).obj (hoCat.mk W))
    (η' : (arrowHom hX p s).obj (hoCat.mk π) ≫ π' ⟶ 𝟙 _)
    (hη : (arrowHom hX u p).obj (hoCat.mk r) ◁ adjπ.unit ≫ _ ◁ η' = 𝟙 _)
    (hη' : ReadsIdRetract hX
      ((arrowHom hX u p).obj (hoCat.mk r) ◁ η' ≫ _ ◁ adjπ.unit))
    (hl : ∀ t : hoCat.mk f ⟶ hoCat.mk f, ∃ t' : hoCat.mk r ⟶ hoCat.mk r,
      (arrowHom hX u s).map inc ≫ (J.inv ≫ (arrowHom hX u x).map t ▷ _ ≫ J.hom) ≫
          (arrowHom hX u s).map prj =
        φ.inv ≫ (arrowHom hX u p).map t' ▷ _ ≫ φ.hom)
    (hl' : ∀ t' : hoCat.mk r ⟶ hoCat.mk r, ∃ t : hoCat.mk f ⟶ hoCat.mk f,
      (arrowHom hX u s).map inc ≫ (J.inv ≫ (arrowHom hX u x).map t ▷ _ ≫ J.hom) ≫
          (arrowHom hX u s).map prj =
        φ.inv ≫ (arrowHom hX u p).map t' ▷ _ ≫ φ.hom) :
    IsExactFactor hX f r := by
  let F := (arrowHom hX u x).obj (hoCat.mk f)
  let R := (arrowHom hX u p).obj (hoCat.mk r)
  let inc' : (arrowHom hX u s).obj (hoCat.mk W) ⟶ F ≫ _ := (arrowHom hX u s).map inc ≫ J.inv
  let prj' : F ≫ _ ⟶ (arrowHom hX u s).obj (hoCat.mk W) := J.hom ≫ (arrowHom hX u s).map prj
  have hip' : inc' ≫ prj' = 𝟙 _ := by
    simp only [inc', prj', Category.assoc, Iso.inv_hom_id_assoc]
    rw [← Functor.map_comp, hip, CategoryTheory.Functor.map_id]
  have hpi' : prj' ≫ inc' = F ◁ e := by
    simp only [inc', prj', Category.assoc]
    rw [← Functor.map_comp_assoc, he]
    simp [F]
  have hτ : F ◁ (adja.unit ≫ e ▷ a') ≫ F ◁ (e ▷ a' ≫ σ') = 𝟙 _ := by
    rw [← Bicategory.whiskerLeft_comp, Category.assoc, ← Bicategory.comp_whiskerRight_assoc, hee,
      ← Category.assoc, hσ, Bicategory.whiskerLeft_id]
  have key : ∀ (t : hoCat.mk f ⟶ hoCat.mk f) (t' : hoCat.mk r ⟶ hoCat.mk r),
      ((arrowHom hX u s).map inc ≫ (J.inv ≫ (arrowHom hX u x).map t ▷ _ ≫ J.hom) ≫
          (arrowHom hX u s).map prj = φ.inv ≫ (arrowHom hX u p).map t' ▷ _ ≫ φ.hom) →
      Bicategory.whiskerBetween inc' prj' ((λ_ F).hom ≫ (arrowHom hX u x).map t) =
        Bicategory.whiskerBetween φ.symm.hom φ.symm.inv
          ((λ_ R).hom ≫ (arrowHom hX u p).map t') := fun t t' h => by
    have h' := congrArg (fun q => (λ_ _).hom ≫ q) h
    simpa [Bicategory.whiskerBetween, inc', prj', F, R] using h'
  obtain ⟨hone, hcomm, hbij⟩ := Bicategory.exists_exactCorner inc' prj' hip' e hpi' adja.unit σ'
    hτ φ.symm adjπ.unit η' hη
    (fun t => by
      obtain ⟨t', h⟩ := hl ((arrowHom hX u x).preimage ((λ_ F).inv ≫ t))
      exact ⟨_, by simpa using key _ t' h⟩)
    (fun t' => by
      obtain ⟨t, h⟩ := hl' ((arrowHom hX u p).preimage ((λ_ R).inv ≫ t'))
      exact ⟨_, by simpa using key t _ h⟩)
    hext
  -- the two halves of the corner
  obtain ⟨i, hi⟩ : ∃ i, i = ((ρ_ R).inv ≫ R ◁ adjπ.unit ≫ (α_ _ _ _).inv ≫
      φ.symm.inv ▷ π') ≫ inc' ▷ π' ≫ (α_ _ _ _).hom := ⟨_, rfl⟩
  obtain ⟨pr, hpr⟩ : ∃ pr, pr = (α_ _ _ _).inv ≫ prj' ▷ π' ≫ (φ.symm.hom ▷ π' ≫
      (α_ _ _ _).hom ≫ R ◁ η' ≫ (ρ_ R).hom) := ⟨_, rfl⟩
  rw [← hi, ← hpr] at hone hcomm hbij
  have hread : ReadsIdRetract hX (pr ≫ i) := by
    have h₃ : ReadsIdRetract hX ((prj' ≫ inc') ▷ π') := by
      rw [hpi']
      refine ReadsIdRetract.whiskerRight ?_ π'
      convert (readsIdRetract_map (hX := hX) hpi).conj J using 1
      rw [he]
      simp [F]
    have h₄ := hη'.conj (Bicategory.whiskerRightIso φ.symm π' ≪≫ α_ _ _ _)
    rw [Bicategory.comp_whiskerRight] at h₃
    convert (h₃.sandwich h₄).conj (α_ F _ π').symm using 1
    simp [hi, hpr, F, R]
  obtain ⟨K, ⟨iK⟩⟩ := exists_arrowHom_iso hX ((arrowHom hX x s).obj (hoCat.mk a) ≫ π')
  obtain ⟨P, hP⟩ : ∃ P, P = F ◁ iK.inv ≫ (pr ≫ i) ≫ F ◁ iK.hom := ⟨_, rfl⟩
  have hPr : ReadsIdRetract hX P := hP ▸ hread.conj (Bicategory.whiskerLeftIso F iK).symm
  obtain ⟨d, ⟨jd⟩⟩ := exists_arrowHom_iso hX (F ≫ (arrowHom hX x p).obj (hoCat.mk K))
  obtain ⟨_, ⟨q₀, rfl, ⟨Rq⟩⟩, hq₀⟩ := hPr.exists_class jd
  have := hic K
  obtain ⟨q, ⟨Re⟩, hq⟩ := hf.exists_retract_whiskerLeft_eq K jd (fun v => hfin v) Rq hq₀
    hPr.comp_self fun A t => by
      subst hP
      exact Bicategory.whiskered_comm_congr iK (hcomm A t)
  obtain ⟨K', adj, hu, hc⟩ := exists_adjunction_hasPartner hX h₁ h₂ K
  have hqc : IsIdRetractClass (hoCat.homMk q) := ⟨q, rfl, ⟨Re⟩⟩
  obtain ⟨q', hq', hm⟩ := ((readsIdRetract_map (hX := hX) hqc).conjugate adj).exists_class
    (Iso.refl _)
  refine ⟨g, r', adjf, adjr, hf, hr, K, K', adj, hu, hc, hoCat.homMk q, q', hqc, hq',
    hqc.comp_self (isCompleteNFoldSegal_homSpace hX x p), by simpa using hm,
    i ≫ F ◁ iK.hom, F ◁ iK.inv ≫ pr, ?_, ?_, fun A => ?_⟩
  · simpa [F] using hone
  · rw [hq, hP]
    simp [F]
  · convert hbij A using 1
    exact funext fun t => Bicategory.whiskerBetween_congr_right iK i pr t

end HigherFusion

end
