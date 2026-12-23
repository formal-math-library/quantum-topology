/-
The morphism of a step of a tower in the bimodule functors of vector spaces.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.CutTarget
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.StepValue
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.UnitLegs

/-!
# The steps of a tower in the looped target

Between the empty legs of the resolution of a target the bimodule functors of vector spaces are
the looped target.  So, read by its inverse, the morphism of a step of a tower is a transformation
of the middle part whiskered by the outer ones.

## Main results

* `FusionFieldTheory.Handles.Tower.exists_iso_map_inv`: a square over an equivalence, read back.
* `FusionFieldTheory.Handles.Tower.exists_stepSquare`: **the step as a whiskered transformation.**
-/

open Bundle Module Set CategoryTheory CategoryTheory.Bicategory Opposite Simplicial HigherBord
  HigherCat HigherCat.NUpleSimplicialSpace Surface.StandardModel TensorCat MonoidalCategory
  CartesianMonoidalCategory
open scoped ContDiff Topology Gradient CategoryTheory.Bicategory

noncomputable section

namespace FusionFieldTheory.Handles.Tower

/-- A square between an equivalence and a functor, after an equality of spaces, is a square
between the inverse of the equivalence after the functor and the morphism itself. -/
theorem exists_iso_map_inv {B : Type*} [Bicategory B] {o : B} {Y V W : NUpleSimplicialSpace.{0} 1}
    (T : (o ⟶ o) ⥤ hoCat V) [T.IsEquivalence] (p : V = W) (f : Y ⟶ V) {L : (o ⟶ o) ⥤ hoCat W}
    (hL : L = T ⋙ hoCat.map (eqToHom p)) {c c' : o ⟶ o} (m : c ⟶ c') {y y' : hoCat Y} (u : y ⟶ y')
    (i : L.obj c ≅ (hoCat.map (f ≫ eqToHom p)).obj y)
    (i' : L.obj c' ≅ (hoCat.map (f ≫ eqToHom p)).obj y')
    (h : L.map m ≫ i'.hom = i.hom ≫ (hoCat.map (f ≫ eqToHom p)).map u) :
    ∃ (e : T.inv.obj ((hoCat.map f).obj y) ≅ c) (e' : T.inv.obj ((hoCat.map f).obj y') ≅ c'),
      T.inv.map ((hoCat.map f).map u) ≫ e'.hom = e.hom ≫ m := by
  subst hL p
  suffices key : ∀ (G : hoCat V ⥤ hoCat V) (f' : Y ⟶ V), G = 𝟭 _ → f = f' →
      ∀ (i : (T ⋙ G).obj c ≅ (hoCat.map f').obj y) (i' : (T ⋙ G).obj c' ≅ (hoCat.map f').obj y'),
      (T ⋙ G).map m ≫ i'.hom = i.hom ≫ (hoCat.map f').map u →
      ∃ (e : T.inv.obj ((hoCat.map f).obj y) ≅ c) (e' : T.inv.obj ((hoCat.map f).obj y') ≅ c'),
        T.inv.map ((hoCat.map f).map u) ≫ e'.hom = e.hom ≫ m by
    exact key _ _ (hoCat.map_id _) (Category.comp_id f).symm i i' h
  rintro _ _ rfl rfl i i' h
  let j : ∀ z, T.inv.obj (T.obj z) ≅ z := fun z => (T.asEquivalence.unitIso.app z).symm
  change T.map m ≫ i'.hom = i.hom ≫ _ at h
  refine ⟨T.inv.mapIso i.symm ≪≫ j c, T.inv.mapIso i'.symm ≪≫ j c', ?_⟩
  have h' : (hoCat.map f).map u ≫ i'.inv = i.inv ≫ T.map m := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    exact h.symm
  have hn : T.inv.map (T.map m) ≫ (j c').hom = (j c).hom ≫ m :=
    T.asEquivalence.unitIso.inv.naturality m
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc]
  rw [← Category.assoc, ← Functor.map_comp, h', Functor.map_comp, Category.assoc, hn]

/-- The reading between legs of equal spaces is the same reading. -/
theorem exists_legsLabel_of_eq {k : Type} [Field k] [PerfectField k]
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (P : TCPresentation k A)
    {C D : FinTensorCat.{0, 0, 1} k} {M : FinBimodCat k C D} {W₀ W : NUpleSimplicialSpace.{0} 2}
    (hW : W = W₀) {U : NUpleSimplicialSpace.{0} 2} {o₀ : U ⟶ W₀} {o : U ⟶ W} (ho : HEq o o₀)
    (Φ₀ : oneHom (A.obj (1 : ℕ)) (P.obj C) (P.obj D) ⟶ W₀)
    {c : (Functor.const _).obj Δ[0] ⟶ U.curry _⦋0⦌}
    (hc₀ : c ≫ (curryMap o₀).app (op ⦋0⦌) =
      (oneHom (A.obj (1 : ℕ)) (P.obj C) (P.obj D)).objPoint (P.one M) ≫
        (curryMap Φ₀).app (op ⦋0⦌))
    {Z : NUpleSimplicialSpace.{0} 1}
    (p₀ : Z = legsHom ((curryMap o₀).app (op ⦋0⦌)) ((curryMap o₀).app (op ⦋0⦌)))
    (hΦ : ∀ K, IsWeakEquivalence (Φ₀.app K)) (kW : ∀ K, SSet.KanComplex (W₀.obj K))
    {L : (M ⟶ M) ⥤ hoCat Z} (hL : legsLabel P Φ₀ hc₀ hc₀ = L ⋙ hoCat.map (eqToHom p₀)) :
    ∃ (Φ : oneHom (A.obj (1 : ℕ)) (P.obj C) (P.obj D) ⟶ W)
      (hc : c ≫ (curryMap o).app (op ⦋0⦌) =
        (oneHom (A.obj (1 : ℕ)) (P.obj C) (P.obj D)).objPoint (P.one M) ≫
          (curryMap Φ).app (op ⦋0⦌))
      (p : Z = legsHom ((curryMap o).app (op ⦋0⦌)) ((curryMap o).app (op ⦋0⦌))),
      (∀ K, IsWeakEquivalence (Φ.app K)) ∧ (∀ K, SSet.KanComplex (W.obj K)) ∧
        legsLabel P Φ hc hc = L ⋙ hoCat.map (eqToHom p) := by
  subst hW
  cases ho
  exact ⟨Φ₀, hc₀, p₀, hΦ, kW, hL⟩

variable {X : Type} [TopologicalSpace X]
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 3)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E]
  {r : ℝ} {k : Type} [Field k] [PerfectField k]

section General

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  (P : TCPresentation k A) {C : FinTensorCat.{0, 0, 1} k}
  {A' : SegalGamma ⥤ NUpleSimplicialSpace.{0} (2 + 1)}
  (Φ : oneHom (A.obj (1 : ℕ)) (P.obj C) (P.obj C) ⟶ closedCells 1 (n := 2) A')
  {M : FinBimodCat k C C}
  {c : (Functor.const _).obj Δ[0] ⟶ (onesCells 1 (n := 2) (A'.obj (0 : ℕ))).curry _⦋0⦌}
  (hc : c ≫ (curryMap (closedCells.ofZero 1 (n := 2) A')).app (op ⦋0⦌) =
    (oneHom (A.obj (1 : ℕ)) (P.obj C) (P.obj C)).objPoint (P.one M) ≫
      (curryMap Φ).app (op ⦋0⦌))
  (hΦ : ∀ K, IsWeakEquivalence (Φ.app K))
  (kW : ∀ K, SSet.KanComplex ((closedCells 1 (n := 2) A').obj K))
  (kF : ∀ K, SSet.KanComplex (((onesCells 1 (n := 2) (A'.obj (0 : ℕ))).curry _⦋0⦌).obj K))
  (cF : ∀ K, IsWeakEquivalence
    (toUnit (((onesCells 1 (n := 2) (A'.obj (0 : ℕ))).curry _⦋0⦌).obj K)))
  (p : closedCells 2 (n := 1) A' =
    legsHom ((curryMap (closedCells.ofZero 1 (n := 2) A')).app (op ⦋0⦌))
      ((curryMap (closedCells.ofZero 1 (n := 2) A')).app (op ⦋0⦌)))
  (L : (M ⟶ M) ⥤ hoCat (closedCells 2 (n := 1) A')) [L.IsEquivalence]
  (hL : legsLabel P Φ hc hc = L ⋙ hoCat.map (eqToHom p))

include hc hΦ kW kF cF hL in
/-- **A step read by an equivalence.** When an equivalence with the closed cells of dimension two
is the reading between empty legs, the morphism of a step is read by its inverse as a middle
transformation whiskered by bimodule functors. -/
theorem exists_stepSquare_of_label
    (α : PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3 ⟶ A')
    {T : EuclideanSpace ℝ (Fin 3) → ℝ} (hT : ContDiff ℝ ∞ T) (hr : 0 < r) (hr1 : r ≤ 1)
    {ks : Fin 2 → ℝ} (hks : Monotone ks)
    (hK : IsCompact {q | T q ∈ Icc (ks 0 - r) (ks 1 + r)})
    (hregion : ∀ q, T q ∈ Icc (ks 0 - r) (ks 1 + r) → |q 0| < 2 ∧ |q 1| < 2) {a b : ℝ}
    (hends : ∀ q, T q ∈ Icc (ks 0 - r) (ks 1 + r) → |q 0 - a| ≤ r ∨ |q 0 - b| ≤ r →
      fderiv ℝ T q (EuclideanSpace.single 1 1) ≠ 0 ∨ fderiv ℝ T q (EuclideanSpace.single 2 1) ≠ 0)
    (hout : ∀ q, T q ∈ Icc (ks 0 - r) (ks 1 + r) → q 0 ≤ a + r ∨ b - r ≤ q 0 →
      fderiv ℝ T q ≠ 0)
    (hxs : Monotone ![-4, a, b, 4])
    (e : C({q : EuclideanSpace ℝ (Fin 3) // ks 0 - r < T q ∧ T q < ks 1 + r},
      OrthonormalFrameB 3 E))
    {s : (((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).obj
      (op stepIndex)) _⦋0⦌}
    (hsI : s.1.1 = stepIntervals _ hxs ks hks hr) (hsG : s.1.2 0 = heightGraph T e)
    (h₂ : closedCells.HasUnitFaces 2 (n := 1) (PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3)
      bandIndex ((((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).map
        stepFace.op).app (op ⦋0⦌) s))
    {x x' : (closedCells 2 (n := 1) (PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3)).Obj}
    (hx : edgeSource (closedCells 2 (n := 1)
        (PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3)).zeroSlice (loopedCell _ ⦋1⦌ _ h₂) =
      (closedCells 2 (n := 1) (PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3)).objZero x)
    (hx' : edgeTarget (closedCells 2 (n := 1)
        (PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3)).zeroSlice (loopedCell _ ⦋1⦌ _ h₂) =
      (closedCells 2 (n := 1) (PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3)).objZero x') :
    ∃ (Q₁ Q₂ : FinBimodCat k C C) (f₁ : M ⟶ Q₁) (d d' : Q₁ ⟶ Q₂) (f₂ : Q₂ ⟶ M) (η : d ⟶ d')
      (i : L.inv.obj ((hoCat.map (closedCellsMap 2 (n := 1) α)).obj (hoCat.mk x)) ≅
        f₁ ≫ d ≫ f₂)
      (i' : L.inv.obj ((hoCat.map (closedCellsMap 2 (n := 1) α)).obj (hoCat.mk x')) ≅
        f₁ ≫ d' ≫ f₂),
      L.inv.map ((hoCat.map (closedCellsMap 2 (n := 1) α)).map (loopedHom _ h₂ hx hx')) ≫ i'.hom =
        i.hom ≫ f₁ ◁ η ▷ f₂ := by
  obtain ⟨Q₁, Q₂, f₁, d, d', f₂, η, i, i', h⟩ := exists_stepValue P Φ hc hΦ kW kF cF p α hT hr hr1
    hks hK hregion hends hout hxs e hsI hsG h₂ hx hx'
  exact ⟨Q₁, Q₂, f₁, d, d', f₂, η, exists_iso_map_inv L p (closedCellsMap 2 (n := 1) α) hL
    (f₁ ◁ η ▷ f₂) (loopedHom _ h₂ hx hx') i i' h⟩

end General

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  {e₀ : (A.obj (0 : ℕ)).Obj} (P : TCPresentation k A) (hP : P.IsStrictAtUnit e₀)

/-- **The step as a whiskered transformation.** Read in the bimodule functors of vector spaces,
the morphism of a step is a middle transformation whiskered by its two outer parts. -/
theorem exists_stepSquare
    (L : (FinBimodCat.regular (FinTensorCat.vect k) ⟶ FinBimodCat.regular (FinTensorCat.vect k)) ⥤
      hoCat (closedCells 2 (n := 1) (symmMonoidalFun.resolution A :)))
    [L.IsEquivalence] (hL : L = loopedTarget P hP)
    (α : PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3 ⟶ symmMonoidalFun.resolution A)
    {T : EuclideanSpace ℝ (Fin 3) → ℝ} (hT : ContDiff ℝ ∞ T) (hr : 0 < r) (hr1 : r ≤ 1)
    {ks : Fin 2 → ℝ} (hks : Monotone ks)
    (hK : IsCompact {q | T q ∈ Icc (ks 0 - r) (ks 1 + r)})
    (hregion : ∀ q, T q ∈ Icc (ks 0 - r) (ks 1 + r) → |q 0| < 2 ∧ |q 1| < 2) {a b : ℝ}
    (hends : ∀ q, T q ∈ Icc (ks 0 - r) (ks 1 + r) → |q 0 - a| ≤ r ∨ |q 0 - b| ≤ r →
      fderiv ℝ T q (EuclideanSpace.single 1 1) ≠ 0 ∨ fderiv ℝ T q (EuclideanSpace.single 2 1) ≠ 0)
    (hout : ∀ q, T q ∈ Icc (ks 0 - r) (ks 1 + r) → q 0 ≤ a + r ∨ b - r ≤ q 0 →
      fderiv ℝ T q ≠ 0)
    (hxs : Monotone ![-4, a, b, 4])
    (e : C({q : EuclideanSpace ℝ (Fin 3) // ks 0 - r < T q ∧ T q < ks 1 + r},
      OrthonormalFrameB 3 E))
    {s : (((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).obj
      (op stepIndex)) _⦋0⦌}
    (hsI : s.1.1 = stepIntervals _ hxs ks hks hr) (hsG : s.1.2 0 = heightGraph T e)
    (h₂ : closedCells.HasUnitFaces 2 (n := 1) (PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3)
      bandIndex ((((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).map
        stepFace.op).app (op ⦋0⦌) s))
    {x x' : (closedCells 2 (n := 1) (PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3)).Obj}
    (hx : edgeSource (closedCells 2 (n := 1)
        (PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3)).zeroSlice (loopedCell _ ⦋1⦌ _ h₂) =
      (closedCells 2 (n := 1) (PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3)).objZero x)
    (hx' : edgeTarget (closedCells 2 (n := 1)
        (PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3)).zeroSlice (loopedCell _ ⦋1⦌ _ h₂) =
      (closedCells 2 (n := 1) (PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3)).objZero x') :
    ∃ (Q₁ Q₂ : FinBimodCat k (FinTensorCat.vect k) (FinTensorCat.vect k))
      (f₁ : FinBimodCat.regular (FinTensorCat.vect k) ⟶ Q₁) (d d' : Q₁ ⟶ Q₂)
      (f₂ : Q₂ ⟶ FinBimodCat.regular (FinTensorCat.vect k)) (η : d ⟶ d')
      (i : L.inv.obj ((hoCat.map (closedCellsMap 2 (n := 1) α)).obj
        (hoCat.mk x)) ≅ f₁ ≫ d ≫ f₂)
      (i' : L.inv.obj ((hoCat.map (closedCellsMap 2 (n := 1) α)).obj
        (hoCat.mk x')) ≅ f₁ ≫ d' ≫ f₂),
      L.inv.map ((hoCat.map (closedCellsMap 2 (n := 1) α)).map
          (loopedHom _ h₂ hx hx')) ≫ i'.hom = i.hom ≫ f₁ ◁ η ▷ f₂ := by
  obtain ⟨Φ₀, c, hc₀, p₀, hΦ₀, -, hlabel₀, -⟩ := exists_emptyLeg P hP
  obtain ⟨Φ, hc, p, hΦ, kW, hlabel⟩ := exists_legsLabel_of_eq P
    (W := closedCells 1 (n := 2) (symmMonoidalFun.resolution A :))
    (o := closedCells.ofZero 1 (n := 2) (symmMonoidalFun.resolution A :)) (relLooping_one _)
    (ofZero_heq_relUnit _) Φ₀ hc₀ p₀ hΦ₀ (fun M => kanComplex_relHom_obj
      ((symmMonoidalFun.resolution A :).map (SegalGamma.unitHom (1 : ℕ))) (fun _ => inferInstance)
      (fun _ => inferInstance) M) hlabel₀
  rw [← hL] at hlabel
  exact exists_stepSquare_of_label P Φ hc hΦ kW
    (fun _ => inferInstanceAs
      (SSet.KanComplex (((symmMonoidalFun.resolution A :).obj (0 : ℕ)).obj _)))
    (fun _ => isWeakEquivalence_toUnit_resolution P _) p L hlabel α hT hr hr1 hks
    hK hregion hends hout hxs e hsI hsG h₂ hx hx'

end FusionFieldTheory.Handles.Tower
