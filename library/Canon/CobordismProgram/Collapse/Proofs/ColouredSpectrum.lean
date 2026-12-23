import Canon.CobordismProgram.Collapse.Proofs.Colours
import Canon.CobordismProgram.Excision.Proofs.GammaPart
import Canon.CobordismProgram.MadsenTillmann.Proofs.Parts

/-!
# Wedges of Thom spectra as Thom spectra of coloured structures

The smash product of the shifted Madsen–Tillmann spectrum with `m` points and a base point is the
spectrum of the structure with `m` colours, and this carries the part over a subset `T` to the
part over the colours over `T`.

## Main definitions

* `CobordismProgram.Collapse.colouredMap θ m`: the isomorphism of spectra.
* `CobordismProgram.Collapse.partColouredMap θ T m`: its restriction to the parts.
-/

open CategoryTheory Set Topology SequentialSpectrum CobordismProgram.Excision
  CobordismProgram.StableGluing CobordismProgram.MadsenTillmann
open scoped unitInterval

noncomputable section

namespace CobordismProgram.Collapse

variable {d : ℕ} {X : Type} [TopologicalSpace X] (θ : C(X, TopCat.infiniteGrassmannian d))

/-- The `q`-th space of the smash product of the shifted spectrum with `m` points and a base
point. -/
abbrev WedgeSpace (m q : ℕ) : Type :=
  ((smashFiniteSet (spectrumShift (madsenTillmann θ) d)).obj m).space q

/-- A point of the Thom space with a colour. -/
def addColour {m : ℕ} (n : ℕ) (j : Fin m) : C(ThomSpace θ n, ThomSpace (colours θ m) n) :=
  ⟨Quot.lift (Sum.elim (fun p ↦ ThomSpace.mk (colours θ m) ⟨((p.1.1, j), p.1.2), p.2⟩)
      fun _ ↦ ThomSpace.base _ n)
    (by rintro _ _ ⟨p, rfl, rfl, hp⟩; exact ThomSpace.mk_eq_base _ hp),
    continuous_quot_lift _ (continuous_sum_dom.2 ⟨continuous_quot_mk.comp (continuous_inl.comp
      ((((continuous_fst.comp continuous_subtype_val).prodMk continuous_const).prodMk
        (continuous_snd.comp continuous_subtype_val)).subtype_mk _)), continuous_const⟩)⟩

/-- A point of the wedge as a coloured point. -/
def colouredPoint (m q : ℕ) : C(WedgeSpace θ m q, ThomSpace (colours θ m) (d + q)) :=
  ⟨Quot.lift (fun p ↦ Fin.cases (ThomSpace.base _ (d + q))
      (fun j ↦ addColour θ (d + q) j p.1) p.2) (fun p p' h ↦ by
    have key : ∀ r, (spectrumShift (madsenTillmann θ) d).IsCollapsed _ {0} q r →
        Fin.cases (ThomSpace.base (colours θ m) (d + q))
          (fun j ↦ addColour θ (d + q) j r.1) r.2 = ThomSpace.base _ _ := by
      rintro ⟨a, i⟩ hr
      induction i using Fin.cases with
      | zero => rfl
      | succ j =>
        obtain rfl : a = ThomSpace.base θ (d + q) := hr.resolve_right (Fin.succ_ne_zero j)
        rfl
    exact (key p h.1).trans (key p' h.2).symm),
    continuous_quot_lift _ (continuous_prod_of_discrete_right.2 fun i ↦ by
      induction i using Fin.cases with
      | zero => exact continuous_const
      | succ j => exact (addColour θ (d + q) j).continuous)⟩

/-- A coloured point as a point of the wedge. -/
def wedgePoint (m q : ℕ) : C(ThomSpace (colours θ m) (d + q), WedgeSpace θ m q) :=
  ⟨Quot.lift (Sum.elim
      (fun p ↦ Quot.mk _ (ThomSpace.mk θ ⟨(p.1.1.1, p.1.2), p.2⟩, p.1.1.2.succ))
      fun _ ↦ Quot.mk _ (ThomSpace.base θ (d + q), 0))
    (by
      rintro _ _ ⟨p, rfl, rfl, hp⟩
      exact Quot.sound ⟨.inl (ThomSpace.mk_eq_base θ hp), .inl rfl⟩),
    continuous_quot_lift _ (continuous_sum_dom.2 ⟨continuous_quot_mk.comp
      (((show Continuous (ThomSpace.mk θ (n := d + q)) from
        continuous_quot_mk.comp continuous_inl).comp
        ((((continuous_fst.comp continuous_fst).comp continuous_subtype_val).prodMk
          (continuous_snd.comp continuous_subtype_val)).subtype_mk _)).prodMk
        ((continuous_of_discreteTopology (f := Fin.succ)).comp
          ((continuous_snd.comp continuous_fst).comp continuous_subtype_val))),
      continuous_const⟩)⟩

/-- Wedges of Thom spaces are the Thom spaces of colours. -/
theorem isHomeomorph_colouredPoint (m q : ℕ) : IsHomeomorph (colouredPoint θ m q) :=
  (Homeomorph.mk
    { toFun := colouredPoint θ m q
      invFun := wedgePoint θ m q
      left_inv := Quot.ind fun ⟨a, i⟩ ↦ by
        induction i using Fin.cases with
        | zero => exact Quot.sound ⟨.inr rfl, .inr rfl⟩
        | succ j =>
          induction a using Quot.ind with
          | mk a =>
            rcases a with p | u
            · rfl
            · exact Quot.sound ⟨.inl rfl, .inl rfl⟩
      right_inv := Quot.ind fun a ↦ by rcases a with p | u <;> rfl }
    (colouredPoint θ m q).continuous (wedgePoint θ m q).continuous).isHomeomorph

/-- The wedge as the spectrum of colours. -/
def colouredMap (m : ℕ) : (smashFiniteSet (spectrumShift (madsenTillmann θ) d)).obj m ⟶
    spectrumShift (madsenTillmann (colours θ m)) d where
  app q := colouredPoint θ m q
  app_base _ := rfl
  app_structMap q t := Quot.ind fun ⟨a, i⟩ ↦ by
    induction i using Fin.cases with
    | zero => rfl
    | succ j =>
      induction a using Quot.ind with
      | mk a => rcases a with p | u <;> rfl

variable (T : Set X)

/-- The smash product of the part over a subset inside the wedge. -/
abbrev partWedge (m : ℕ) : (smashFiniteSet (partSpectrum θ d T)).obj m ⟶
    (smashFiniteSet (spectrumShift (madsenTillmann θ) d)).obj m :=
  (smashFiniteSetMap restrictInclusion).app m

/-- A point of the wedge comes from the part over a subset exactly when the coloured point is in
the part over the colours over it. -/
theorem colouredPoint_mem_part_iff (m q : ℕ) (z : WedgeSpace θ m q) :
    colouredPoint θ m q z ∈ part (colours θ m) (Prod.fst ⁻¹' T) (d + q) ↔
      z ∈ range (Hom.app (partWedge θ T m) q) := by
  induction z using Quot.ind with
  | mk p =>
    obtain ⟨a, i⟩ := p
    refine Iff.trans ?_ (mk_mem_range_smashRestrict (Y := spectrumShift (madsenTillmann θ) d)
      (R := fun k ↦ part θ T (d + k)) (hb := fun _ ↦ base_mem_part θ T _)
      (hR := fun _ t _ h ↦ structFun_mem_part θ t h) a i).symm
    induction i using Fin.cases with
    | zero => exact iff_of_true trivial (.inr rfl)
    | succ j =>
      rw [or_iff_left (Fin.succ_ne_zero j)]
      induction a using Quot.ind with
      | mk a => rcases a with p | u <;> exact Iff.rfl

/-- The wedge of parts as the part over colours. -/
def partColouredMap (m : ℕ) : (smashFiniteSet (partSpectrum θ d T)).obj m ⟶
    partSpectrum (colours θ m) d (Prod.fst ⁻¹' T) where
  app q := ⟨fun z ↦ ⟨colouredPoint θ m q (Hom.app (partWedge θ T m) q z),
      (colouredPoint_mem_part_iff θ T m q _).2 ⟨z, rfl⟩⟩,
    ((colouredPoint θ m q).continuous.comp (Hom.app (partWedge θ T m) q).continuous).subtype_mk _⟩
  app_base _ := rfl
  app_structMap q t z := Subtype.ext
    ((congrArg (colouredPoint θ m (q + 1)) ((partWedge θ T m).app_structMap q t z)).trans
      ((colouredMap θ m).app_structMap q t _))

/-- A map of spectra which is a homeomorphism on every space is an isomorphism. -/
theorem isIso_of_isHomeomorph {E E' : SequentialSpectrum.{0}} (f : E ⟶ E')
    (h : ∀ n, IsHomeomorph (Hom.app f n)) : IsIso f := by
  let g : ∀ n, E'.space n ≃ₜ E.space n := fun n ↦ (h n).homeomorph.symm
  have hg : ∀ n x, g n (Hom.app f n x) = x := fun n ↦ (h n).homeomorph.symm_apply_apply
  refine ⟨{ app := fun n ↦ ⟨g n, (g n).continuous⟩, app_base := fun n ↦ ?_,
            app_structMap := fun n t x ↦ ?_ },
    hom_ext hg, hom_ext fun n x ↦ (h n).homeomorph.apply_symm_apply x⟩
  · exact (congrArg (g n) (f.app_base n).symm).trans (hg n _)
  · obtain ⟨y, rfl⟩ := (h n).surjective x
    show g (n + 1) (E'.structMap n (t, Hom.app f n y)) = E.structMap n (t, g n (Hom.app f n y))
    rw [hg, ← f.app_structMap, hg]

/-- The parts of the wedge are the parts of the colours. -/
theorem isIso_partColouredMap (m : ℕ) : IsIso (partColouredMap θ T m) := by
  refine isIso_of_isHomeomorph _ fun q ↦ isHomeomorph_iff_isEmbedding_surjective.2 ⟨?_, ?_⟩
  · refine IsEmbedding.of_comp (Hom.app (partColouredMap θ T m) q).continuous
      continuous_subtype_val ?_
    exact (isHomeomorph_colouredPoint θ m q).isEmbedding.comp
      ⟨isInducing_smashRestrict m q,
        smashFiniteSetMap_injective _ (fun _ ↦ Subtype.val_injective) m q⟩
  · rintro ⟨z, hz⟩
    obtain ⟨w, rfl⟩ := (isHomeomorph_colouredPoint θ m q).surjective z
    obtain ⟨u, rfl⟩ := (colouredPoint_mem_part_iff θ T m q w).1 hz
    exact ⟨u, rfl⟩

end CobordismProgram.Collapse
