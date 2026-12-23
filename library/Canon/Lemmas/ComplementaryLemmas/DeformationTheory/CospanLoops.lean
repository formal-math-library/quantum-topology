import Canon.Lemmas.ComplementaryLemmas.DeformationTheory.SquareCospan
import Canon.Lemmas.HigherCat.HoPullbackFibrationFst
import Canon.Lemmas.HigherCat.LoopClasses
import Canon.Lemmas.InfinityCat.LeftSectionsUnion
import Canon.Lemmas.InfinityCat.PointedSquareLift
import Canon.Lemmas.InfinityCat.RelativeFibre
import Canon.Lemmas.LanglandsSpectral.LS.HomotopyTransport

/-!
# Loops at the end of a cospan

Let `W` be a left fibration that takes a square to a pullback of spaces.  If the space over the
first corner is connected and the spaces over the two next corners have no loops, then the space
over the last corner has a point without loops.

## Main results

* `ComplementaryLemmas.DeformationTheory.isPullback_precomp_of_isPushout`: maps out of a pushout.
* `ComplementaryLemmas.DeformationTheory.subsingleton_loops_iff`: weak equivalences preserve loops.
* `ComplementaryLemmas.DeformationTheory.exists_subsingleton_loops`: the last corner.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
open SSet InfinityCat FoundationalLemmas.Spectrification Limits
open scoped SSet.modelCategoryQuillen

noncomputable section

namespace ComplementaryLemmas.DeformationTheory

open mapOver in
/-- Maps over the base out of a pushout are pairs of maps out of the parts that agree where these
are glued. -/
theorem isPullback_precomp_of_isPushout {B W K₀ K₁ K₂ K : SSet.{u}} (q : W ⟶ B) (p : K ⟶ B)
    {f : K₀ ⟶ K₁} {g : K₀ ⟶ K₂} {i : K₁ ⟶ K} {j : K₂ ⟶ K} (H : IsPushout f g i j) {p₀ : K₀ ⟶ B}
    (hf : f ≫ i ≫ p = p₀) (hg : g ≫ j ≫ p = p₀) :
    IsPullback (precomp i rfl q : mapOver p q ⟶ _) (precomp j rfl q) (precomp f hf q)
      (precomp g hg q) := by
  have H' : ∀ Z : SSet.{u}, IsPushout (f ▷ Z) (g ▷ Z) (i ▷ Z) (j ▷ Z) := fun Z =>
    H.map (tensorRight Z)
  refine IsPullback.mk' ?_ (fun Z a b h₁ h₂ => ?_) fun Z a b h => ?_
  · refine hom_ext _ _ ?_
    rw [MonoidalCategory.whiskerLeft_comp_assoc, MonoidalCategory.whiskerLeft_comp_assoc,
      whiskerLeft_precomp_ev, whiskerLeft_precomp_ev, whisker_exchange_assoc,
      whisker_exchange_assoc, whiskerLeft_precomp_ev, whiskerLeft_precomp_ev,
      ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, H.w]
  · refine hom_ext _ _ ((H' Z).hom_ext ?_ ?_)
    · have e := congrArg (fun φ => K₁ ◁ φ ≫ ev (i ≫ p) q) h₁
      simpa only [MonoidalCategory.whiskerLeft_comp_assoc, whiskerLeft_precomp_ev,
        whisker_exchange_assoc] using e
    · have e := congrArg (fun φ => K₂ ◁ φ ≫ ev (j ≫ p) q) h₂
      simpa only [MonoidalCategory.whiskerLeft_comp_assoc, whiskerLeft_precomp_ev,
        whisker_exchange_assoc] using e
  · have e := congrArg (fun φ => K₀ ◁ φ ≫ ev p₀ q) h
    simp only [MonoidalCategory.whiskerLeft_comp_assoc, whiskerLeft_precomp_ev,
      whisker_exchange_assoc] at e
    have he : (H' Z).desc _ _ e ≫ q = fst K Z ≫ p := by
      refine (H' Z).hom_ext ?_ ?_
      · rw [(H' Z).inl_desc_assoc, whiskerRight_fst_assoc, Category.assoc, ev_comp,
          whiskerLeft_fst_assoc]
      · rw [(H' Z).inr_desc_assoc, whiskerRight_fst_assoc, Category.assoc, ev_comp,
          whiskerLeft_fst_assoc]
    refine ⟨curry p q _ he, hom_ext _ _ ?_, hom_ext _ _ ?_⟩
    · rw [MonoidalCategory.whiskerLeft_comp_assoc, whiskerLeft_precomp_ev, whisker_exchange_assoc,
        whiskerLeft_curry_ev]
      exact (H' Z).inl_desc _ _ e
    · rw [MonoidalCategory.whiskerLeft_comp_assoc, whiskerLeft_precomp_ev, whisker_exchange_assoc,
        whiskerLeft_curry_ev]
      exact (H' Z).inr_desc _ _ e

/-- Two legs without loops, whose fibre product along a fibration is connected, meet in a point
without loops. -/
theorem subsingleton_loops_of_isPullback {T E₁ E₂ C : SSet.{u}} [KanComplex E₁] [KanComplex E₂]
    [KanComplex C] {a : T ⟶ E₁} {b : T ⟶ E₂} {p₁ : E₁ ⟶ C} {p₂ : E₂ ⟶ C}
    [HomotopicalAlgebra.Fibration p₁] (sq : IsPullback a b p₁ p₂) (hT : Subsingleton (π₀ T))
    (t : T _⦋0⦌)
    (h₁ : Subsingleton (HigherCat.hoVertex (a.app _ t) ⟶ HigherCat.hoVertex (a.app _ t)))
    (h₂ : Subsingleton (HigherCat.hoVertex (b.app _ t) ⟶ HigherCat.hoVertex (b.app _ t))) :
    Subsingleton (HigherCat.hoVertex (p₁.app _ (a.app _ t)) ⟶
      HigherCat.hoVertex (p₁.app _ (a.app _ t))) := by
  have hL : Subsingleton (π₀ (HigherCat.hoPullback p₁ p₂)) :=
    (HigherCat.isWeakEquivalence_hoPullback_lift_of_fibration_fst sq).bijective_mapπ₀.2.subsingleton
  have e : p₁.app _ (a.app _ t) = p₂.app _ (b.app _ t) := congrArg (fun φ => φ.app _ t) sq.w
  have key : Subsingleton (HigherCat.hoVertex (p₁.app _ (a.app _ t)) ⟶
      HigherCat.hoVertex (p₂.app _ (b.app _ t))) := ⟨fun m n => by
    obtain ⟨v, hx, hy, rfl⟩ := HigherCat.exists_pathClass_eq m
    obtain ⟨w, hx', hy', rfl⟩ := HigherCat.exists_pathClass_eq n
    obtain ⟨α, β, h⟩ := (HigherCat.π₀_mk_eq_iff_pathClass hx hy hx' hy').1 (Subsingleton.elim _ _)
    rw [h₁.elim α (𝟙 _), h₂.elim β (𝟙 _), HigherCat.hoMap_id, HigherCat.hoMap_id] at h
    exact (Category.comp_id _).symm.trans (h.trans (Category.id_comp _))⟩
  rwa [← e] at key

/-- Weak equivalences preserve and reflect loops. -/
theorem subsingleton_loops_iff {X Y : SSet.{u}} [KanComplex X] [KanComplex Y] {f : X ⟶ Y}
    (hf : HigherCat.IsWeakEquivalence f) (x : X _⦋0⦌) :
    Subsingleton (HigherCat.hoVertex (f.app _ x) ⟶ HigherCat.hoVertex (f.app _ x)) ↔
      Subsingleton (HigherCat.hoVertex x ⟶ HigherCat.hoVertex x) := by
  have := LanglandsSpectral.isEquivalence_hoMap hf
  exact ((Functor.FullyFaithful.ofFullyFaithful (HigherCat.hoMap f)).homEquiv
    (X := HigherCat.hoVertex x) (Y := HigherCat.hoVertex x)).subsingleton_congr.symm

/-- If the target of a weak equivalence has a point without loops, so has the source. -/
theorem exists_subsingleton_loops_source {X Y : SSet.{u}} [KanComplex X] [KanComplex Y] {f : X ⟶ Y}
    (hf : HigherCat.IsWeakEquivalence f) {y : Y _⦋0⦌}
    (h : Subsingleton (HigherCat.hoVertex y ⟶ HigherCat.hoVertex y)) :
    ∃ x : X _⦋0⦌, Subsingleton (HigherCat.hoVertex x ⟶ HigherCat.hoVertex x) := by
  have := LanglandsSpectral.isEquivalence_hoMap hf
  let i := (HigherCat.hoMap f).objObjPreimageIso (HigherCat.hoVertex y)
  let d := (HigherCat.hoMap f).objPreimage (HigherCat.hoVertex y)
  obtain ⟨x, hx⟩ : ∃ x, HigherCat.hoVertex x = d := Truncated.HomotopyCategory.mk_surjective d
  refine ⟨x, (subsingleton_loops_iff hf x).1 ?_⟩
  have h' : Subsingleton ((HigherCat.hoMap f).obj d ⟶ (HigherCat.hoMap f).obj d) :=
    i.conj.toEquiv.subsingleton_congr.2 h
  rwa [← hx] at h'

open mapOver in
/-- Let the left fibration `W` take the square `s` to a pullback of spaces.  If the first space is
connected and the two next have no loops, then the last has no loops at some point. -/
theorem exists_subsingleton_loops {B : SSet.{u}} {W : Over B} (hW : leftFibrations W.hom)
    {s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ B}
    (hs : IsLocalAlong (Over.homMk squareCospan.ι rfl :
      Over.mk (squareCospan.ι ≫ s) ⟶ Over.mk s) W)
    (x : (pullback W.hom (SSet.const (X := Δ[0]) (s.app _ (unitSquareVertex 0 0)))) _⦋0⦌)
    (h₀ : Subsingleton
      (π₀ (pullback W.hom (SSet.const (X := Δ[0]) (s.app _ (unitSquareVertex 0 0))))))
    (h₁ : ∀ y : (pullback W.hom (SSet.const (X := Δ[0]) (s.app _ (unitSquareVertex 1 0)))) _⦋0⦌,
      Subsingleton (HigherCat.hoVertex y ⟶ HigherCat.hoVertex y))
    (h₂ : ∀ y : (pullback W.hom (SSet.const (X := Δ[0]) (s.app _ (unitSquareVertex 0 1)))) _⦋0⦌,
      Subsingleton (HigherCat.hoVertex y ⟶ HigherCat.hoVertex y)) :
    ∃ y : (pullback W.hom (SSet.const (X := Δ[0]) (s.app _ (unitSquareVertex 1 1)))) _⦋0⦌,
      Subsingleton (HigherCat.hoVertex y ⟶ HigherCat.hoVertex y) := by
  have := fun {A : SSet.{u}} (g : A ⟶ B) => hW.kanComplex_mapOver g
  have := fun b => kanComplex_fibre_of_leftFibration hW b
  have hs' : HigherCat.IsWeakEquivalence
      (precomp squareCospan.ι rfl W.hom : mapOver s W.hom ⟶ _) :=
    (isEquivalence_iff_isWeakEquivalence _).1 ((isLocalAlong_iff_isEquivalence_precomp _ W).1 hs)
  have he := isWeakEquivalence_evalTo hW (p := s) rfl leftAnodyne_squareCorner
  obtain ⟨t, -⟩ := he.bijective_mapπ₀.2 (π₀.mk x)
  obtain ⟨t, rfl⟩ := π₀.mk_surjective t
  have : Mono (SSet.const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) :=
    stdSimplex.isTerminalObj₀.mono_from _
  have sq := isPullback_precomp_of_isPushout W.hom (squareCospan.ι ≫ s) isPushout_squareCospan rfl
    (by rw [← isPushout_squareCospan.w_assoc])
  have := hW.fibration_precomp (SSet.const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u}) ⟶ Δ[1])
    (rfl : _ ≫ cospanRight ≫ squareCospan.ι ≫ s = _)
  have hl : ∀ (f : (Δ[1] : SSet.{u}) ⟶ B) (b : B _⦋0⦌)
      (hb : f.app _ (stdSimplex.obj₀Equiv.symm 0) = b)
      (_ : ∀ y : (pullback W.hom (SSet.const (X := Δ[0]) b)) _⦋0⦌,
        Subsingleton (HigherCat.hoVertex y ⟶ HigherCat.hoVertex y)) (z : (mapOver f W.hom) _⦋0⦌),
      Subsingleton (HigherCat.hoVertex z ⟶ HigherCat.hoVertex z) := fun f b hb h z =>
    (subsingleton_loops_iff (isWeakEquivalence_evalTo hW hb (leftAnodyne_vertexZero 1)) z).1 (h _)
  have key := subsingleton_loops_of_isPullback sq
    ((Equiv.ofBijective _ hs'.bijective_mapπ₀).subsingleton_congr.1
      ((Equiv.ofBijective _ he.bijective_mapπ₀).subsingleton_congr.2 h₀))
    ((precomp squareCospan.ι rfl W.hom).app _ t) (hl _ _ rfl h₁ _) (hl _ _ rfl h₂ _)
  have hv : (SSet.const (stdSimplex.obj₀Equiv.symm 1) ≫ cospanRight ≫ squareCospan.ι ≫ s).app _
      (stdSimplex.obj₀Equiv.symm 0 : (Δ[0] : SSet.{u}) _⦋0⦌) = s.app _ (unitSquareVertex 1 1) := rfl
  exact ⟨_, (subsingleton_loops_iff
    (isWeakEquivalence_evalTo hW hv (leftAnodyne_vertexZero 0)) _).2 key⟩

end ComplementaryLemmas.DeformationTheory

end
