/-
Morphisms of the least degree between pairings, over dotted cobordisms with scalars.
-/
import Canon.Khovanov.JonesWenzlProjector.Stacking
import Canon.Lemmas.BarNatan.DottedDegreePart
import Canon.Lemmas.BarNatan.DottedFunctor
import Canon.Lemmas.BarNatan.DottedSpan
import Canon.Lemmas.BarNatan.JonesWenzl.Decategorification.Closure
import Canon.Lemmas.BarNatan.PairingDegree

/-!
# Morphisms between pairings in the top degrees

A smoothing without loops is a pairing of the boundary points.  The dotted cobordisms made of
disks that join two pairings have degree at most `0`, at most `-1` if the pairings differ, and
in these extreme degrees carry no dot.  So the morphisms of such a degree are the multiples of a
single one: the saddles between two pairings and the endomorphisms of one pairing have one
coefficient each.  A coefficient that divides an identity is a unit.

## Main results

* `BarNatan.ShiftedDotted.exists_forall_eq_smul`: one generator in the extreme degrees.
* `BarNatan.ShiftedDotted.isUnit_of_smul_eq_id`: the scalars act freely on identities.
-/

open CategoryTheory Finset

namespace BarNatan

variable {R : Type} [CommRing R] {k : ℕ}

namespace DottedCobordism

variable {O O' : Smoothing k}

/-- The disks between two pairings in the extreme degree carry no dot. -/
theorem IsDisks.dots_eq_zero [IsEmpty O.Loop] [IsEmpty O'.Loop] {C : DottedCobordism O O'}
    (hC : C.IsDisks) (hd : C.degree = 0 ∨ C.degree = -1 ∧ O.pair ≠ O'.pair) (x : Port O O') :
    C.dots x = 0 := by
  set W := C.weigh 1
  have hg : ∀ y, W.genus y = C.dots y := fun y => by
    change C.genus y + 1 * C.dots y = C.dots y
    rw [(hC.2 y).1.1, zero_add, one_mul]
  have hnonpos : ∀ r ∈ univ.image W.cls, partWeight O O' (r.sup W.genus) r ≤ 0 := by
    intro r hr
    obtain ⟨y, -, rfl⟩ := mem_image.1 hr
    rw [Cobordism.sup_genus_cls]
    rcases y with j | l | l
    · exact W.partWeight_cls_inl_nonpos j
    · exact isEmptyElim l
    · exact isEmptyElim l
  have hdeg : C.degree = ∑ r ∈ univ.image W.cls, partWeight O O' (r.sup W.genus) r := by
    unfold degree Cobordism.degree
    rw [show (C.weigh 1).closed = 0 by
      change C.closed.map _ = 0
      rw [hC.1, Multiset.map_zero], Multiset.map_zero, Multiset.sum_zero, add_zero]
  rcases x with j | l | l
  swap
  · exact isEmptyElim l
  swap
  · exact isEmptyElim l
  rw [← hg]
  have hj := single_le_sum (f := fun r => -partWeight O O' (r.sup W.genus) r)
    (fun r hr => neg_nonneg.2 (hnonpos r hr))
    (mem_image_of_mem W.cls (mem_univ (Sum.inl j)))
  simp only [Finset.sum_neg_distrib, Cobordism.sup_genus_cls] at hj
  have h1 := W.one_le_circleCount_cls j
  have h2 := W.one_le_pointCount_cls_div_two j
  unfold partWeight at hj
  rcases hd with hd | ⟨hd, hp⟩
  · rw [hdeg] at hd
    unfold partWeight at hd
    omega
  · rw [hdeg] at hd
    unfold partWeight at hd
    omega

end DottedCobordism

namespace ShiftedDotted

/-- A morphism made of one generator and scalars. -/
theorem exists_forall_eq_smul (X Y : ShiftedDotted R k) (hX : IsEmpty X.smoothing.Loop)
    (hY : IsEmpty Y.smoothing.Loop)
    (h : Y.shift = X.shift ∨
      Y.shift = X.shift + 1 ∧ X.smoothing.pair ≠ Y.smoothing.pair) :
    ∃ D : X ⟶ Y, ∀ f : X ⟶ Y, ∃ c : R, f = c • D := by
  classical
  set O := X.smoothing
  set O' := Y.smoothing
  set d := X.shift - Y.shift with hd
  have hd' : d = 0 ∨ d = -1 ∧ O.pair ≠ O'.pair := by
    rcases h with h | ⟨h, hp⟩
    · exact Or.inl (by omega)
    · exact Or.inr ⟨by omega, hp⟩
  let Z : DottedCobordism O O' := DottedCobordism.disks O O' (fun _ => 0) fun _ _ _ => rfl
  let P : (Cob3Dotl.of R O ⟶ Cob3Dotl.of R O') →ₗ[R] _ := Cob3Dotl.degPart R d
  let z := P (Cob3Dotl.homMk R Z)
  have hz : z ∈ Cob3Dotl.shiftedHom R X.obj Y.obj := by
    unfold Cob3Dotl.shiftedHom
    rw [Cob3Dotl.homogeneous_eq_homDeg]
    exact Cob3Dotl.degPart_mem R d _
  refine ⟨homMk R z hz, fun f => ?_⟩
  have hf : P f.hom = f.hom := by
    refine Cob3Dotl.degPart_of_mem R ?_
    have h1 := f.property
    change f.hom ∈ Cob3Dotl.shiftedHom R X.obj Y.obj at h1
    unfold Cob3Dotl.shiftedHom at h1
    rw [Cob3Dotl.homogeneous_eq_homDeg] at h1
    exact h1
  have key : ∀ g : Cob3Dotl.of R O ⟶ Cob3Dotl.of R O', ∃ c : R, P g = c • z := by
    intro g
    refine Submodule.span_induction (p := fun g _ => ∃ c : R, P g = c • z) ?_ ⟨0, by simp⟩ ?_ ?_
      (Cob3Dotl.mem_span_isDisks R g)
    · rintro _ ⟨C, hC, rfl⟩
      by_cases hdeg : C.degree = d
      · have h0 := hC.dots_eq_zero (by rwa [hdeg])
        have hCZ : C = Z := DottedCobordism.ext'
          (fun x y => ⟨(hC.2 x).1.2 y, C.rel_of_onCircle⟩) (fun x => (hC.2 x).1.1) h0 hC.1
        exact ⟨1, by rw [hCZ, one_smul]⟩
      · refine ⟨0, ?_⟩
        rw [zero_smul]
        exact Cob3Dotl.degPart_of_mem_of_ne R (Cob3Dotl.homMk_mem_homDeg R C) hdeg
    · rintro g g' _ _ ⟨c, hc⟩ ⟨c', hc'⟩
      exact ⟨c + c', by rw [map_add, hc, hc', add_smul]⟩
    · rintro r g _ ⟨c, hc⟩
      exact ⟨r * c, by rw [map_smul, hc, smul_smul]⟩
  obtain ⟨c, hc⟩ := key f.hom
  exact ⟨c, WideSubcategory.hom_ext _ (hf.symm.trans hc)⟩

/-- The scalars act freely on identities. -/
theorem isUnit_of_smul_eq_id {X : ShiftedDotted R k} {r : R} (f : X ⟶ X) (h : r • f = 𝟙 X) :
    IsUnit r := by
  classical
  let G := closeFunctor R X.smoothing ⋙ forget R 0 ⋙ dottedFunctor R
  have h' : r • G.map f = 𝟙 (G.obj X) := by rw [← Functor.map_smul, h, G.map_id]
  let v : Finset ((closeFunctor R X.smoothing).obj X).smoothing.Loop → R := Pi.single ∅ 1
  have h'' : r • (G.map f).hom v = v := congrArg (fun φ => φ.hom v) h'
  have h1 := congrFun h'' ∅
  change r * (G.map f).hom v ∅ = v ∅ at h1
  rw [show v ∅ = 1 from Pi.single_eq_same ..] at h1
  exact IsUnit.of_mul_eq_one _ h1

end ShiftedDotted

end BarNatan
