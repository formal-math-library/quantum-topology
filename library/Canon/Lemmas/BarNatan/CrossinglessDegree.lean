/-
A chain map of nonzero degree on the bracket of a diagram without crossings is no multiple of
the identity.
-/
import Canon.Lemmas.BarNatan.BracketMapDegree
import Canon.Lemmas.BarNatan.CrossinglessBracket
import Canon.Lemmas.BarNatan.KhovanovDetect
import Canon.Lemmas.BarNatan.ShiftedCircle

/-!
# Degrees on brackets of diagrams without crossings

The bracket of a link diagram without crossings lives in homological degree `0` alone, so that
homotopic endomorphisms of it are equal, and Khovanov's topological field theory sees the degree
of a homogeneous morphism.

* `BarNatan.quotient_map_ne_zsmul_id_of_homogeneous`: an endomorphism of such a bracket with
  entries homogeneous of a degree other than `0` is not homotopic to a nonzero multiple of the
  identity.
-/

open CategoryTheory

namespace BarNatan

/-- **A chain map of nonzero degree is no multiple of the identity.**  If the matrix entries of an
endomorphism `f` of the bracket of a link diagram without crossings are homogeneous of degree
`d ≠ 0`, then `f` is not homotopic to `n` times the identity for an integer `n ≠ 0`. -/
theorem quotient_map_ne_zsmul_id_of_homogeneous {X : OrientedTangleDiagram []}
    (hX : X.numCrossings = 0) (so : LinearOrder X.State)
    (f : (toKob 0).obj (khovanovBracket X Fin.instLinearOrder so) ⟶
      (toKob 0).obj (khovanovBracket X Fin.instLinearOrder so))
    {d : ℤ} (hd : d ≠ 0)
    (hf : ∀ (i : ℤ) (p : (((toKob 0).obj (khovanovBracket X Fin.instLinearOrder so)).obj.X i).ι)
      (p' : (((toKob 0).obj (khovanovBracket X Fin.instLinearOrder so)).obj.X i).ι),
      (f.hom.f i) p p' ∈ Cob3l.homogeneous
        ((((toKob 0).obj (khovanovBracket X Fin.instLinearOrder so)).obj.X i).X p).smoothing
        ((((toKob 0).obj (khovanovBracket X Fin.instLinearOrder so)).obj.X i).X p').smoothing d)
    {n : ℤ} (hn : n ≠ 0) :
    (KomH.quotient (Mat_ (Cob3l 0))).map f ≠ (KomH.quotient (Mat_ (Cob3l 0))).map (n • 𝟙 _) := by
  intro h
  have e := toKob_obj_khovanovBracket_obj X inferInstance so
  have hcard : (Fintype.card X.Crossing : ℤ) = 0 := by
    rw [Nat.cast_eq_zero, Fintype.card_eq_zero_iff]
    exact ⟨fun c => (Fin.cast hX c).elim0⟩
  have hz : ∀ j : ℤ, j ≠ 0 → Limits.IsZero
      (((toKob 0).obj (khovanovBracket X Fin.instLinearOrder so)).obj.X j) := fun j hj => by
    refine Eq.mpr (congrArg (fun K : CochainComplex (Mat_ (Cob3l 0)) ℤ => Limits.IsZero (K.X j)) e)
      (isZero_cubeComplex_X _ _ _ _ _ j ?_)
    rw [hcard, X.numNegative_eq_zero hX]
    push_cast
    omega
  obtain ⟨H⟩ := (@CategoryTheory.Quotient.functor_map_eq_iff _ _ (Kom.homotopic _)
    Kom.congruence_homotopic _ _ _ _).1 h
  have h0 := f_zero_eq_of_homotopy (hz 1 one_ne_zero) (hz (-1) (by decide)) H
  have hp : 0 < (cubeLayer X.Crossing X.numNegative 0).card :=
    Finset.card_pos.2 ⟨crossinglessState hX, (mem_cubeLayer_of_crossingless hX _ 0).2 rfl⟩
  obtain ⟨p⟩ : Nonempty (((toKob 0).obj (khovanovBracket X Fin.instLinearOrder so)).obj.X 0).ι :=
    (congrArg (fun K : CochainComplex (Mat_ (Cob3l 0)) ℤ => Nonempty (K.X 0).ι) e).mpr
      ⟨⟨0, hp⟩⟩
  have key : ∀ O : Smoothing 0, n • 𝟙 (Cob3l.of O) ∈ Cob3l.homogeneous O O d → d = 0 := by
    intro O hO
    have h1 := Cob3l.stateDegree_eq_of_khovanovCoeff_ne_zero (S := ∅) (S' := ∅) hO (by
      rw [Cob3l.khovanovCoeff_zsmul, Cob3l.khovanovCoeff_id, if_pos rfl, mul_one]
      exact hn)
    exact left_eq_add.1 h1
  have h2 : (f.hom.f 0) p p = n • 𝟙 _ :=
    (congrFun (congrFun h0 p) p).trans (congrArg (n • ·) (Mat_.id_apply_self _ p))
  have h3 := hf 0 p p
  rw [h2] at h3
  exact hd (key _ h3)

end BarNatan
