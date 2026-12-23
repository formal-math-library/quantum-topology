import Canon.Lemmas.ComplementaryLemmas.Picard.AlgebraicEquivalence
import Canon.Lemmas.ComplementaryLemmas.Picard.GeometricPoint

/-!
# The torsion component of the Picard functor of a curve

For a smooth projective curve over an algebraically closed field the torsion component of the
Picard functor consists of the line bundles of degree zero: the component group is torsion free.

## Main results

* `ComplementaryLemmas.Picard.mem_relativePicardTorsion_iff`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite
open AlgebraicGeometry

noncomputable section

namespace ComplementaryLemmas.Picard

variable {k : Type u} [Field k] [IsAlgClosed k] {Y : Scheme.{u}} (π : Y ⟶ Spec (CommRingCat.of k))
  [IsSmoothProjectiveCurve π]

/-- A power of a line bundle on a curve is algebraically equivalent to the trivial one exactly when
its degree is zero. -/
theorem algebraicallyEquivalent_tensorPower_iff {Ω : Type u} [Field Ω]
    (x : Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of k)) {L : (Limits.pullback x π).Modules}
    (hL : L.IsInvertible) {d : ℤ} (hd : HasFibreDegree (exchanged π (Over.mk x) L) d) {n : ℕ}
    (hn : (L.tensorPower n).IsInvertible) :
    AlgebraicallyEquivalent π x (Scheme.Pic.mk _ hn) (Scheme.Pic.trivial _) ↔ n * d = 0 := by
  have h := hasFibreDegree_exchanged_tensorPower π (S := Over.mk x) hL hd n
  have h₀ := hasFibreDegree_exchanged_unit π (Over.mk x)
  refine (algebraicallyEquivalent_iff π x hn _).trans ⟨fun ⟨e, h₁, h₂⟩ => ?_, fun h0 => ?_⟩
  · rw [eq_of_hasFibreDegree_exchanged π x hn h h₁]
    exact eq_of_hasFibreDegree_exchanged π x (Scheme.Modules.isInvertible_unit _) h₂ h₀
  · exact ⟨0, h0 ▸ h, h₀⟩

/-- **The torsion component** of the Picard functor of a smooth projective curve consists of the
line bundles whose degree on the fibres is zero. -/
theorem mem_relativePicardTorsion_iff (S : Over (Spec (CommRingCat.of k)))
    {L : (Limits.pullback S.hom π).Modules} (hL : L.IsInvertible) :
    (toSheafify (Scheme.etaleTopology.over _) π.relativePicPresheaf).app (op S)
        (Scheme.Pic.mk L hL : (Limits.pullback S.hom π).Pic) ∈
        π.relativePicardTorsion.obj (op S) ↔ HasFibreDegree (exchanged π S L) 0 := by
  have hnat {Ω : Type u} [Field Ω] (x : Spec (CommRingCat.of Ω) ⟶ _) (y : Over.mk x ⟶ S) :=
    ConcreteCategory.congr_hom
      ((toSheafify (Scheme.etaleTopology.over _) π.relativePicPresheaf).naturality y.op)
      (Scheme.Pic.mk L hL : (Limits.pullback S.hom π).Pic)
  refine ⟨fun h K _ b s => ?_, fun h Ω _ _ x y => ?_⟩
  · obtain ⟨e, he⟩ := exists_hasFibreDegree_exchanged π b (hL.pullback (baseMap π s))
    let u := Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))
    let y : Over.mk (u ≫ b) ⟶ Over.mk b := Over.homMk u rfl
    obtain ⟨M, hM, n, hn, h0, h', ha⟩ := h (AlgebraicClosure K) (u ≫ b) (y ≫ s)
    have hLM : π.relativePicPresheaf.map (y ≫ s).op (Scheme.Pic.mk L hL) = Scheme.Pic.mk M hM :=
      (bijective_toSheafify_app (u ≫ b) _).1 ((hnat _ _).trans h')
    obtain ⟨i⟩ := (pic_mk_eq_mk_iff (hL := (hL.pullback (baseMap π s)).pullback (baseMap π y))).1
      ((ConcreteCategory.congr_hom (π.relativePicPresheaf.map_comp s.op y.op)
        (Scheme.Pic.mk L hL : (Limits.pullback S.hom π).Pic)).symm.trans hLM)
    have hMe : HasFibreDegree (exchanged π (Over.mk (u ≫ b)) M) e :=
      ((he.pullback y).of_iso (exchangedBaseChange π y _)).of_iso
        ((Scheme.Modules.pullback _).mapIso i)
    have := (algebraicallyEquivalent_tensorPower_iff π (u ≫ b) hM hMe hn).1 ha
    obtain rfl : e = 0 := (mul_eq_zero.1 this).resolve_left (Nat.cast_ne_zero.2 h0.ne')
    refine ((he.of_iso (exchangedBaseChange π s L).symm) K b (𝟙 _)).of_iso
      ((Scheme.Modules.pullbackCongr ?_).app _ ≪≫ (Scheme.Modules.pullbackId _).app _)
    rw [MonoidalCategory.whiskerLeft_id]
    rfl
  · have hy := (h.pullback y).of_iso (exchangedBaseChange π y L)
    have hL' := hL.pullback (baseMap π y)
    have hn := StatementNotions.isInvertible_tensorPower hL' 1
    exact ⟨_, hL', 1, hn, one_pos, (hnat x y).symm,
      (algebraicallyEquivalent_tensorPower_iff π x hL' hy hn).2 (mul_zero _)⟩

end ComplementaryLemmas.Picard

end
