import Canon.AlgebraicTopology.SpectralSequence.BousfieldKan
import Canon.Lemmas.ComplementaryLemmas.TotTower.ExtraCodegeneracy
import Canon.Lemmas.ComplementaryLemmas.TotTower.PathComplexDifferential
import Canon.Lemmas.ComplementaryLemmas.TotTower.SpectrumSecondPage

/-!
# Tests for the Bousfield–Kan spectral sequence

On the first page `E₁^{s,t} = π_t Yˢ`, with the alternating sum of the cofaces as differential, and
on the second page `E₂^{s,t}` is the `s`-th cohomology of the cosimplicial abelian group `π_t Y`.
The second differential is not zero in general.

The spectral sequence of a cosimplicial spectrum with an extra codegeneracy converges completely.
Examples are the constant cosimplicial spectra and the cosimplicial spectrum of a cover with a
section, for which descent holds.
-/

noncomputable section

namespace AlgebraicGeometry.EllipticCurve.HomotopyPresheaf

universe u

open CategoryTheory Limits Opposite ComplementaryLemmas
open scoped Simplicial

variable {P : TopCat.{u}} {μ : TopCat.of (P × P) ⟶ P} {O : HomotopyPresheaf P μ}
  {M : EInfinityModel.{u}}

/-- The one-fold wide pullback `U ×_X (nothing)` is `U`. -/
def widePullbackFinOneIso {C : Type*} [Category C] (f : Arrow C)
    [HasWidePullback.{0} f.right (fun _ : Fin (0 + 1) => f.left) fun _ => f.hom] :
    widePullback.{0} f.right (fun _ : Fin (0 + 1) => f.left) (fun _ => f.hom) ≅ f.left where
  hom := WidePullback.π _ 0
  inv := WidePullback.lift f.hom (fun _ => 𝟙 _)
    (by simp only [zero_add, Category.id_comp, implies_true])
  hom_inv_id := by
    apply WidePullback.hom_ext
    · intro j
      obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
      simp only [Category.assoc, WidePullback.lift_π, Category.comp_id, Category.id_comp]
    · simp only [Category.assoc, WidePullback.lift_base, Category.id_comp]
      exact WidePullback.π_arrow (fun _ => f.hom) 0
  inv_hom_id := by rw [WidePullback.lift_π]

variable (L : Lift O M) (f : Arrow EtaleSite.{u})
  [∀ n : ℕ, HasWidePullback.{0} f.right (fun _ : Fin (n + 1) => f.left) fun _ => f.hom]

/-- The `⦋0⦌`-term of the Čech cosimplicial spectrum of `O^top` on `f : U → X` is `O^top(U)` (the
one-fold fibre product is `U`), so that `E₁^{0,t} = π_t O^top(U)` as in (1.3.4). -/
theorem Lift.nonempty_cechObject_obj_zero_iso :
    Nonempty ((L.cechObject f).obj ⦋0⦌ ≅ M.spectrum.obj (L.obj.obj (op f.left))) :=
  ⟨M.spectrum.mapIso (L.obj.mapIso (widePullbackFinOneIso f).symm.op)⟩

/-- The `⦋1⦌`-term of the Čech cosimplicial spectrum of `O^top` on `f : U → X` is `O^top(U ×_X U)`,
and through `⦋0⦌`-term `≅ O^top(U)` the cofaces `δ 0`, `δ 1` are `O^top` of the projections
`U ×_X U → U` onto the second and the first factor. -/
theorem Lift.exists_cechObject_obj_one_iso :
    ∃ e : (L.cechObject f).obj ⦋1⦌ ≅ M.spectrum.obj (L.obj.obj
        (op (widePullback.{0} f.right (fun _ : Fin 2 => f.left) fun _ => f.hom))),
      (L.cechObject f).δ 0 ≫ e.hom =
          (M.spectrum.mapIso (L.obj.mapIso (widePullbackFinOneIso f).symm.op)).hom ≫
            M.spectrum.map (L.obj.map (WidePullback.π (fun _ => f.hom) 1).op) ∧
        (L.cechObject f).δ 1 ≫ e.hom =
          (M.spectrum.mapIso (L.obj.mapIso (widePullbackFinOneIso f).symm.op)).hom ≫
            M.spectrum.map (L.obj.map (WidePullback.π (fun _ => f.hom) 0).op) := by
  refine ⟨Iso.refl _, ?_, ?_⟩
  all_goals
    simp only [Iso.refl_hom, Functor.mapIso_hom, Iso.op_hom, Iso.symm_hom, ← Functor.map_comp,
      ← op_comp]
    refine congrArg (fun g => M.spectrum.map (L.obj.map (Quiver.Hom.op g))) ?_
    apply WidePullback.hom_ext
    · intro j
      obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
      simp only [Arrow.cechNerve_map, widePullbackFinOneIso, Category.assoc, WidePullback.lift_π,
        Category.comp_id]
      rfl
    · simp only [Arrow.cechNerve_map, widePullbackFinOneIso, Category.assoc,
        WidePullback.lift_base, WidePullback.π_arrow]

/-- The map `O^top(X) → Tot O^top(U ×_X ⋯ ×_X U)` followed by the projection to the level
`O^top(U)` is the restriction `O^top(X) → O^top(U)`. -/
theorem Lift.toTotCech_app_zero (n : ℕ) (x : (M.spectrum.obj (L.obj.obj (op f.right))).space n)
    (z : stdSimplex ℝ (Fin 1)) :
    SequentialSpectrum.Hom.app (M.spectrum.map (L.obj.map (widePullbackFinOneIso f).inv.op)) n
        (((SequentialSpectrum.Hom.app (L.toTotCech f) n x).1 ⟨0, WithTop.coe_lt_top 0⟩) z) =
      SequentialSpectrum.Hom.app (M.spectrum.map (L.obj.map f.hom.op)) n x := by
  have h : (𝟙 _ ≫ M.spectrum.map (L.obj.map (WidePullback.base fun _ : Fin (0 + 1) => f.hom).op)) ≫
      M.spectrum.map (L.obj.map (widePullbackFinOneIso f).inv.op) =
        M.spectrum.map (L.obj.map f.hom.op) := by
    rw [Category.id_comp, ← Functor.map_comp, ← Functor.map_comp, ← op_comp]
    exact congrArg (fun g => M.spectrum.map (L.obj.map (Quiver.Hom.op g)))
      (WidePullback.lift_base _ _ _ _)
  exact congrArg (fun g => SequentialSpectrum.Hom.app g n x) h

end AlgebraicGeometry.EllipticCurve.HomotopyPresheaf

namespace ComplementaryLemmas.BousfieldKanTests

universe u

open CategoryTheory Limits Opposite SequentialSpectrum AlgebraicGeometry.EllipticCurve
  AlgebraicGeometry.EllipticCurve.HomotopyPresheaf
open scoped Simplicial

/-- The first page: `E₁^{s,t}` is `π_t Yˢ` for `s ≥ 0` and zero for `s < 0`, and the first
differential is the alternating sum of the cofaces. -/
theorem exists_iso_firstPage (Y : CosimplicialObject SequentialSpectrum.{u}) :
    ∃ e : ∀ (s : ℕ) (t : ℤ), (Y.BousfieldKanSpectralSequence.page 1).X ((s : ℤ), -t) ≅
        (SequentialTower.group t).obj (Y.obj ⦋s⦌),
      (∀ (s : ℕ) t, (Y.BousfieldKanSpectralSequence.page 1).d (s, -t) ((s + 1 : ℕ), -t) ≫
          (e (s + 1) t).hom = (e s t).hom ≫
            ∑ i : Fin (s + 2), (-1 : ℤ) ^ (i : ℕ) • (SequentialTower.group t).map (Y.δ i)) ∧
        ∀ s q : ℤ, s < 0 → IsZero ((Y.BousfieldKanSpectralSequence.page 1).X (s, q)) :=
  ⟨TotStage.firstPageIso Y, TotStage.firstPageIso_d Y, TotStage.isZero_firstPage Y⟩

/-- The second page: `E₂^{s,t}` is the `s`-th cohomology of the cosimplicial abelian group `π_t Y`.
-/
theorem nonempty_iso_secondPage (Y : CosimplicialObject SequentialSpectrum.{u}) (s : ℕ) (t : ℤ) :
    Nonempty ((Y.BousfieldKanSpectralSequence.page 2).X ((s : ℤ), -t) ≅
      ((AlgebraicTopology.alternatingCofaceMapComplex AddCommGrpCat).obj
        (((CosimplicialObject.whiskering _ _).obj (SequentialTower.group t)).obj Y)).homology s) :=
  ⟨TotStage.secondPageIso Y t s⟩

/-- The second differential need not vanish: for the cosimplicial spectrum of loops, paths and
points of the sphere spectrum `d₂ : E₂^{0,-1} → E₂^{2,0}` is not zero. -/
theorem exists_secondPage_d_ne_zero : ∃ Y : CosimplicialObject SequentialSpectrum.{u},
    (Y.BousfieldKanSpectralSequence.page 2).d (0, 1) (2, 0) ≠ 0 :=
  ⟨_, PathComplex.sphere_secondPage_d_ne_zero⟩

variable {X : SequentialSpectrum.{u}} {Y : CosimplicialObject SequentialSpectrum.{u}}
  {ε : (CosimplicialObject.const SequentialSpectrum).obj X ⟶ Y} (e : ExtraCodegeneracy ε)

include e

/-- A coaugmentation `X → Y` with an extra codegeneracy is an isomorphism `π_n X ≅ π_n Tot Y`. -/
theorem bijective_homotopyGroupMap_toTotSpectrum (n : ℤ) :
    Function.Bijective ((toTotSpectrum ε ⊤).homotopyGroupMap n) := by
  have h0 : ((0 : ℕ) : ℕ∞) < ⊤ := ENat.natCast_lt_top 0
  refine Function.bijective_iff_has_inverse.2 ⟨(e.retract h0).homotopyGroupMap n, fun x => ?_,
    fun x => ?_⟩
  · rw [← Hom.homotopyGroupMap_comp, e.toTotSpectrum_retract, Hom.homotopyGroupMap_id]
  · rw [← Hom.homotopyGroupMap_comp, ← e.homotopyGroupMap_totSpectrumMap (by simp) h0]
    exact Hom.homotopyGroupMap_id _ _

/-- If a coaugmentation of `Y` has an extra codegeneracy, then the Bousfield–Kan spectral sequence
of `Y` converges completely. -/
theorem convergesCompletely_of_extraCodegeneracy (n : ℤ) :
    CosimplicialObject.BousfieldKanSpectralSequence.ConvergesCompletely Y n := by
  have h0 (M : ℕ) : ((0 : ℕ) : ℕ∞) < (M + 1 : ℕ) := Nat.cast_lt.2 M.succ_pos
  -- the map to `X` uses the level `0` only
  have hr {M N : ℕ∞} (h : M ≤ N) (hM : ((0 : ℕ) : ℕ∞) < M) (x : (totSpectrum Y N).homotopyGroup n) :
      (e.retract hM).homotopyGroupMap n ((totSpectrumMap Y h).homotopyGroupMap n x) =
        (e.retract (hM.trans_le h)).homotopyGroupMap n x :=
    (Hom.homotopyGroupMap_comp _ _ n x).symm
  have ht {M N : ℕ∞} (h : M ≤ N) (x : X.homotopyGroup n) :
      (totSpectrumMap Y h).homotopyGroupMap n ((toTotSpectrum ε N).homotopyGroupMap n x) =
        (toTotSpectrum ε M).homotopyGroupMap n x :=
    (Hom.homotopyGroupMap_comp _ _ n x).symm
  have key {M N : ℕ∞} (h : N + 1 ≤ M) (hM : ((0 : ℕ) : ℕ∞) < M)
      (x : (totSpectrum Y M).homotopyGroup n) :
      (toTotSpectrum ε N).homotopyGroupMap n ((e.retract hM).homotopyGroupMap n x) =
        (totSpectrumMap Y (le_self_add.trans h)).homotopyGroupMap n x := by
    rw [e.homotopyGroupMap_totSpectrumMap h hM, Hom.homotopyGroupMap_comp]
  have hone : (0 : ℕ) < ((1 : ℕ) : ℕ∞) := h0 0
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun s x hx => ?_⟩
  · have h1 := key (N := ⊤) (M := ⊤) (by simp) (ENat.natCast_lt_top 0) x
    rw [← hr le_top hone, show (totSpectrumMap Y le_top).homotopyGroupMap n x = 1 from hx 1,
      map_one, map_one] at h1
    exact ((Hom.homotopyGroupMap_id n x).symm.trans h1.symm)
  · have hx' (s : ℕ) :
        (totSpectrumMap Y (Nat.cast_le.2 s.succ_pos)).homotopyGroupMap n (x (s + 1)) = x 1 := by
      induction s with
      | zero => exact Hom.homotopyGroupMap_id n _
      | succ s ih => rw [← ih, ← hx (s + 1), ← Hom.homotopyGroupMap_comp]; rfl
    refine ⟨(toTotSpectrum ε ⊤).homotopyGroupMap n ((e.retract hone).homotopyGroupMap n (x 1)),
      fun s => (ht le_top _).trans ?_⟩
    rw [← hx s, ← hx' s, hr]
    exact key (by simp) (h0 s) (x (s + 1))
  · obtain ⟨y, hy, hy'⟩ := hx (s + 2) (s + 1).le_succ
    refine ⟨(toTotSpectrum ε ⊤).homotopyGroupMap n ((e.retract (h0 (s + 1))).homotopyGroupMap n y),
      (ht le_top _).trans ?_, (ht le_top _).trans ?_⟩
    · exact (key (by simp) (h0 (s + 1)) y).trans hy
    · exact (key (by simp) (h0 (s + 1)) y).trans hy'

omit e in
/-- The spectral sequence of a constant cosimplicial spectrum `X` converges completely to `π_n X`.
-/
theorem convergesCompletely_const (n : ℤ) :
    CosimplicialObject.BousfieldKanSpectralSequence.ConvergesCompletely
        ((CosimplicialObject.const SequentialSpectrum).obj X) n ∧
      Function.Bijective
        ((toTotSpectrum (𝟙 ((CosimplicialObject.const _).obj X)) ⊤).homotopyGroupMap n) :=
  ⟨convergesCompletely_of_extraCodegeneracy (.const X) n,
    bijective_homotopyGroupMap_toTotSpectrum (.const X) n⟩

omit e in
/-- A section of `f : U → X` gives an extra codegeneracy of the map from `O^top(X)` to the
cosimplicial spectrum `O^top(U ×_X ⋯ ×_X U)`. -/
def cechExtraCodegeneracy {P : TopCat.{u}} {μ : TopCat.of (P × P) ⟶ P} {O : HomotopyPresheaf P μ}
    {M : EInfinityModel.{u}} (L : Lift O M) (f : Arrow EtaleSite.{u})
    [∀ n : ℕ, HasWidePullback.{0} f.right (fun _ : Fin (n + 1) => f.left) fun _ => f.hom]
    (S : SplitEpi f.hom) : ExtraCodegeneracy (Y := L.cechObject f)
      ((Functor.constComp _ (op f.right) (L.obj ⋙ M.spectrum)).inv ≫
        Functor.whiskerRight f.augmentedCechNerve.rightOp.hom (L.obj ⋙ M.spectrum)) :=
  (ExtraCodegeneracy.ofExtraDegeneracy (Arrow.AugmentedCechNerve.extraDegeneracy f S)).map
    (L.obj ⋙ M.spectrum)

omit e in
/-- Descent holds for a cover `f : U → X` that has a section: the spectral sequence that computes
`O^top(X)` from `f` converges completely to `π_n O^top(X)` for every `n`. -/
theorem convergesCompletely_of_splitEpi {P : TopCat.{u}} {μ : TopCat.of (P × P) ⟶ P}
    {O : HomotopyPresheaf P μ} {M : EInfinityModel.{u}} (L : Lift O M) (f : Arrow EtaleSite.{u})
    [∀ n : ℕ, HasWidePullback.{0} f.right (fun _ : Fin (n + 1) => f.left) fun _ => f.hom]
    (S : SplitEpi f.hom) (n : ℤ) : Lift.BousfieldKanSpectralSequence.ConvergesCompletely L f n :=
  ⟨bijective_homotopyGroupMap_toTotSpectrum (cechExtraCodegeneracy L f S) n,
    convergesCompletely_of_extraCodegeneracy (cechExtraCodegeneracy L f S) n⟩

end ComplementaryLemmas.BousfieldKanTests
