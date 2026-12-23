import Canon.DerivedGeometry.DG.HomBaseChange
import Canon.Lemmas.DerivedGeometry.DGHom.Lifting

/-!
# Classes of maps killed by the powers of an endomorphism

Let `τ` be a class of endomorphisms, of any degree, of a dg module `P`.  The dg modules `W` such
that each class of maps from `P` to `W` is killed by a power of `τ` are closed under retracts.  For
a semifree module `P` they are closed under quasi-isomorphisms and extensions.

## Main definitions

* `DerivedGeometry.DGModule.IsTorsionClass τ y`: a power of `τ` kills the class `y`.
* `DerivedGeometry.DGModule.IsTorsionTarget τ W`: powers of `τ` kill the classes of maps to `W`.

## Main results

* `DerivedGeometry.SemifreeModule.isTorsionTarget_iff_of_quasiIso`
* `DerivedGeometry.SemifreeModule.isTorsionTarget_of_exact`
-/

universe u v

open CategoryTheory DirectSum

namespace DerivedGeometry.DGModule

variable {k : Type v} [CommRing k] {A : DGAlgCat.{u} k} {P : DGModule A} {d : ℤ}
  (τ : homHomology P P d)

/-- The classes of maps out of a module that repeated composition with an endomorphism of any
degree takes to zero. -/
inductive IsTorsionClass {W : DGModule A} : ∀ {n : ℤ}, homHomology P W n → Prop
  | zero (n : ℤ) : IsTorsionClass (0 : homHomology P W n)
  | of_comp {n : ℤ} (y : homHomology P W n) :
      IsTorsionClass (homComp (rfl : d + n = d + n) y τ) → IsTorsionClass y

/-- The modules such that all classes of maps into them are torsion for the endomorphism. -/
def IsTorsionTarget (W : DGModule A) : Prop :=
  ∀ (n : ℤ) (y : homHomology P W n), IsTorsionClass τ y

variable {τ} {V W : DGModule A}

/-- Composites of a torsion class with maps are torsion. -/
theorem IsTorsionClass.postcomp {n : ℤ} {y : homHomology P V n} (hy : IsTorsionClass τ y) {e l : ℤ}
    (h : n + e = l) (f : homHomology V W e) : IsTorsionClass τ (homComp h f y) := by
  induction hy generalizing l with
  | zero => rw [map_zero]; exact .zero _
  | of_comp y _ ih =>
    refine .of_comp _ ?_
    rw [← homComp_assoc rfl h (by omega) rfl]
    exact ih _

/-- A class with a torsion composite is torsion if the classes with composite zero are so. -/
theorem IsTorsionClass.of_postcomp (g : homHomology V W 0)
    (hg : ∀ {n : ℤ} (y : homHomology P V n), homComp (add_zero n) g y = 0 → IsTorsionClass τ y)
    {n : ℤ} (y : homHomology P V n) (hy : IsTorsionClass τ (homComp (add_zero n) g y)) :
    IsTorsionClass τ y := by
  generalize hz : homComp (add_zero n) g y = z at hy
  induction hy with
  | zero => exact hg y hz
  | of_comp z _ ih =>
    refine .of_comp _ (ih _ ?_)
    rw [homComp_assoc rfl (add_zero _) (add_zero _) rfl, hz]

/-- Retracts, of any degree, of a torsion target are torsion targets. -/
theorem IsTorsionTarget.of_retract (hW : IsTorsionTarget τ W) {a b : ℤ} (hab : a + b = 0)
    (i : homHomology V W a) (r : homHomology W V b) (h : homComp hab r i = homId V) :
    IsTorsionTarget τ V := fun n y => by
  have h1 := (hW (n + a) (homComp rfl i y)).postcomp (show n + a + b = n by omega) r
  rw [homComp_assoc rfl hab (by omega) (add_zero n), h] at h1
  induction y using QuotientAddGroup.induction_on with
  | H y => exact h1

end DerivedGeometry.DGModule

namespace DerivedGeometry.SemifreeModule

open DGModule

variable {k : Type v} [CommRing k] {A : DGAlgCat.{u} k} {P : SemifreeModule A} {U V W : DGModule A}

/-- **Classes of maps out of a semifree module are exact in the target**, at the middle of a short
exact sequence. -/
theorem exists_homComp_eq_of_exact {f : homCycles U V 0} {g : homCycles V W 0}
    (hf : Function.Injective f.1) (hg : ∀ n, ∀ z ∈ W.deg n, ∃ y ∈ V.deg n, g.1 y = z)
    (hex : ∀ n, ∀ y ∈ V.deg n, g.1 y = 0 → ∃ x ∈ U.deg n, f.1 x = y) {n : ℤ}
    {y : homHomology P.toDGModule V n} (hy : homComp (add_zero n) (homClass g) y = 0) :
    ∃ x : homHomology P.toDGModule U n, homComp (add_zero n) (homClass f) x = y := by
  obtain ⟨Y, rfl⟩ := QuotientAddGroup.mk_surjective y
  obtain ⟨H, hH, hd⟩ := (homClass_eq_zero_iff _).1 hy
  -- lift the null homotopy
  choose b hb hbH using fun i => hg _ _ (hH.1 (P.gen_mem i))
  have hH' := extendDeg_mem (F := P) (V := V) (n + 1) hb
  obtain ⟨H', hH', hHg⟩ : ∃ H' ∈ gradedHom P.toDGModule V (n + 1), ∀ x, g.1 (H' x) = H x :=
    ⟨_, hH', fun x => apply_congr (f := g.1.comp (P.extendDeg (n + 1) b))
      (by simpa using comp_mem_gradedHom g.2.1 hH') hH x fun i _ =>
        (congrArg g.1 (extendDeg_gen (n + 1) b i)).trans (hbH i)⟩
  have hY : Y.1 - homD P.toDGModule V (n + 1) H' ∈ homCycles P.toDGModule V n :=
    sub_mem Y.2 (homBoundaries_le_homCycles n ⟨H', hH', rfl⟩)
  have hYg (x : P.toDGModule.carrier) : g.1 ((Y.1 - homD P.toDGModule V (n + 1) H') x) = 0 := by
    have h := DFunLike.congr_fun hd x
    simp only [homD_apply] at h
    simp only [AddMonoidHom.sub_apply, homD_apply, map_sub, map_zsmul, hHg, homCycles_zero_d, h]
    exact sub_self _
  -- the corrected map has values in the first term
  choose a ha haf using fun i => hex _ _ (hY.1.1 (P.gen_mem i)) (hYg _)
  have hX := extendDeg_mem (F := P) (V := U) n ha
  have hXf (x : P.toDGModule.carrier) : f.1 (P.extendDeg n a x) =
      (Y.1 - homD P.toDGModule V (n + 1) H') x :=
    apply_congr (f := f.1.comp (P.extendDeg n a)) (by simpa using comp_mem_gradedHom f.2.1 hX)
      hY.1 x fun i _ => (congrArg f.1 (extendDeg_gen n a i)).trans (haf i)
  refine ⟨homClass ⟨P.extendDeg n a, hX, AddMonoidHom.ext fun x => hf ?_⟩, ?_⟩
  · have h : homD P.toDGModule V n (Y.1 - homD P.toDGModule V (n + 1) H') x = 0 :=
      DFunLike.congr_fun hY.2 x
    rw [homD_apply, ← hXf, ← hXf] at h
    rw [homD_apply, map_sub, map_zsmul, homCycles_zero_d, h, AddMonoidHom.zero_apply, map_zero]
  · refine QuotientAddGroup.eq_iff_sub_mem.2 (AddSubgroup.mem_addSubgroupOf.2
      ⟨-H', neg_mem hH', AddMonoidHom.ext fun x => ?_⟩)
    change homD P.toDGModule V (n + 1) (-H') x = f.1 (P.extendDeg n a x) - Y.1 x
    rw [hXf, map_neg, AddMonoidHom.sub_apply, AddMonoidHom.neg_apply, sub_sub_cancel_left]

variable {d : ℤ} {τ : homHomology P.toDGModule P.toDGModule d}

/-- Torsion targets for an endomorphism of a semifree module are invariant under
quasi-isomorphisms. -/
theorem isTorsionTarget_iff_of_quasiIso {p : homCycles V W 0} (hp : IsQuasiIsoMap p) :
    IsTorsionTarget τ V ↔ IsTorsionTarget τ W := by
  refine ⟨fun h n y => ?_, fun h n y => .of_postcomp (homClass p) (fun {n} y hy => ?_) y (h n _)⟩
  · obtain ⟨x, rfl⟩ := (homComp_bijective (F := P) hp n).2 y
    exact (h n x).postcomp _ _
  · rw [(homComp_bijective (F := P) hp n).1 (hy.trans (map_zero _).symm)]
    exact .zero n

/-- Torsion targets for an endomorphism of a semifree module are closed under extensions. -/
theorem isTorsionTarget_of_exact {f : homCycles U V 0} {g : homCycles V W 0}
    (hf : Function.Injective f.1) (hg : ∀ n, ∀ z ∈ W.deg n, ∃ y ∈ V.deg n, g.1 y = z)
    (hex : ∀ n, ∀ y ∈ V.deg n, g.1 y = 0 → ∃ x ∈ U.deg n, f.1 x = y)
    (hU : IsTorsionTarget τ U) (hW : IsTorsionTarget τ W) : IsTorsionTarget τ V := fun n y =>
  .of_postcomp (homClass g) (fun {n} y hy => by
    obtain ⟨x, rfl⟩ := exists_homComp_eq_of_exact hf hg hex hy
    exact (hU n x).postcomp _ _) y (hW n _)

end DerivedGeometry.SemifreeModule
