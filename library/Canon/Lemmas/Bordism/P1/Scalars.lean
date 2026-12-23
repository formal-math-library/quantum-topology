/-
Scalars on bordisms with p₁-structure from an invariant of closed manifolds.
-/
import Canon.Lemmas.Bordism.P1.Coherence
import Canon.Lemmas.Bordism.P1.EmptySeam
import Canon.Lemmas.Bordism.SumLagrangian

/-!
# Scalars on bordisms with `p₁`-structure

A functor on bordisms with weights can be multiplied by scalars that depend on the `p₁`-structures.
The exponents of an invariant that satisfies the exchange rule give such scalars, which respect
gluings up to a power of one number, disjoint unions and their canonical diffeomorphisms.

## Main definitions

* `BordismB.P1Scalars lam`: the systems of scalars.

## Main results

* `BordismB.P1Cobordism.exists_p1Scalars_of_caps`: scalars from an exchange invariant.
-/

open scoped Manifold ContDiff
open Manifold AlgebraicTopology BordismB.ClosedOrientedManifold

noncomputable section

namespace BordismB

open P1Cobordism

/-- Scalars on bordisms with `p₁`-structure whose surfaces carry Lagrangian subspaces. -/
structure P1Scalars (lam : ℂ) where
  /-- The scalar of a bordism. -/
  c : ∀ {S T : P1Surface}, P1Cobordism S T → S.manifold.Lagr → T.manifold.Lagr → ℂ
  /-- The scalar of a disjoint union of surfaces. -/
  v : ∀ S S' : P1Surface, S.manifold.Lagr → S'.manifold.Lagr → ℂ
  c_ne_zero : ∀ {S T : P1Surface} (W : P1Cobordism S T) L M, c W L M ≠ 0
  v_ne_zero : ∀ S S' L L', v S S' L L' ≠ 0
  congr : ∀ {S T : P1Surface} {W W' : P1Cobordism S T}, W.Equiv W' → ∀ L M, c W L M = c W' L M
  gluing : ∀ {S T U : P1Surface} {W₁ : P1Cobordism S T} {W₂ : P1Cobordism T U} {X : P1Cobordism S U}
    {L L' L''} {n : ℤ}, W₁.Glues W₂ X L L' L'' n → c X L L'' = c W₁ L L' * c W₂ L' L'' * lam ^ n
  cylinder : ∀ S L, c (P1Cobordism.cylinder S) L L = 1
  sum : ∀ {S T S' T' : P1Surface} (W : P1Cobordism S T) (W' : P1Cobordism S' T') L L' M M',
    c (W.sum W') (L.sum L') (M.sum M') * v S S' L L' = c W L M * c W' L' M' * v T T' M M'
  sumAssoc : ∀ (S S' S'' : P1Surface) (L : S.manifold.Lagr) (L' : S'.manifold.Lagr)
    (L'' : S''.manifold.Lagr),
    c ((P1Cobordism.cylinder (S.sum (S'.sum S''))).relabelIn (M' := (S.sum S').sum S'')
        (sumAssoc S.manifold S'.manifold S''.manifold) (P1Surface.preserves_sumAssoc S S' S''))
        (Lagr.sum (M := (S.sum S').manifold) (L.sum L') L'')
        (Lagr.sum (N := (S'.sum S'').manifold) L (L'.sum L'')) *
          (v (S.sum S') S'' (L.sum L') L'' * v S S' L L') =
      v S (S'.sum S'') L (L'.sum L'') * v S' S'' L' L''
  emptySum : ∀ (S : P1Surface) (L : S.manifold.Lagr),
    c ((P1Cobordism.cylinder S).relabelIn (M' := P1Surface.empty.sum S)
        (emptySum S.manifold) (P1Surface.preserves_emptySum S)) (emptyLagr.sum L) L *
      v P1Surface.empty S emptyLagr L = 1
  sumEmpty : ∀ (S : P1Surface) (L : S.manifold.Lagr),
    c ((P1Cobordism.cylinder S).relabelIn (M' := S.sum P1Surface.empty)
        (sumEmpty S.manifold) (P1Surface.preserves_sumEmpty S)) (L.sum emptyLagr) L *
      v S P1Surface.empty L emptyLagr = 1
  sumComm : ∀ (S S' : P1Surface) (L : S.manifold.Lagr) (L' : S'.manifold.Lagr),
    c ((P1Cobordism.cylinder (S'.sum S)).relabelIn (M' := S.sum S')
        (sumComm S.manifold S'.manifold) (P1Surface.preserves_sumComm S S'))
        (L.sum L') (L'.sum L) * v S S' L L' = v S' S L' L

namespace P1Cobordism

variable {F : ∀ {M N : P1Surface}, P1Cobordism M N → ℝ} (hF : IsExchangeInvariant @F)
  {M N P S T E E' : P1Surface} [IsEmpty E.manifold.carrier] [IsEmpty E'.manifold.carrier]
  (A : ∀ S, P1Cobordism P1Surface.empty S) (Y : ∀ S, P1Cobordism S P1Surface.empty)

include hF

/-- The exponent of a mapping cylinder, from two caps that it carries to each other. -/
theorem exponent_of_equiv {V : P1Cobordism S E} {Z : P1Cobordism T E'}
    {f : S.manifold.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.manifold.carrier} {hf : S.Preserves T f}
    {g : E.manifold.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ E'.manifold.carrier} {hg : E.Preserves E' g}
    (e : (V.relabelOut g hg).Equiv (Z.relabelIn f hf)) {L : S.manifold.Lagr} {L' : T.manifold.Lagr}
    (hL : L.1.comap (singularCohomologyB.map ℝ ℝ 1 ⟨f, f.continuous⟩) = L'.1) (L₁ L₂) :
    exponent @F A Y ((cylinder T).relabelIn f hf) L L' =
      pair @F (A S) V emptyLagr L L₁ - pair @F (A T) Z emptyLagr L' L₂ := by
  rw [exponent_relabelIn hF A Y Z f hf hL L₂, ← pair_congr hF (.refl _) e,
    pair_relabelOut hF _ V g hg _ _ L₁]

/-- The exponent of a product cylinder is zero. -/
theorem exponent_cylinder (L) : exponent @F A Y (cylinder T) L L = 0 :=
  (exponent_relabelIn hF A Y (Y T) (Diffeomorph.refl _ _ _) (.refl T)
    ((congrArg (L.1.comap ·) (singularCohomologyB.map_id ℝ ℝ 1)).trans (Submodule.comap_id L.1))
    emptyLagr).trans (sub_self _)

/-- The exponents and the associativity diffeomorphism. -/
theorem exponent_sumAssoc (S S' S'' : P1Surface) (L : S.manifold.Lagr) (L' : S'.manifold.Lagr)
    (L'' : S''.manifold.Lagr) :
    exponent @F A Y ((cylinder (S.sum (S'.sum S''))).relabelIn (M' := (S.sum S').sum S'')
        (sumAssoc S.manifold S'.manifold S''.manifold) (P1Surface.preserves_sumAssoc S S' S''))
        (Lagr.sum (M := (S.sum S').manifold) (L.sum L') L'')
        (Lagr.sum (N := (S'.sum S'').manifold) L (L'.sum L'')) +
          (unionExponent @F A Y (S.sum S') S'' (L.sum L') L'' +
            unionExponent @F A Y S S' L L') =
      unionExponent @F A Y S (S'.sum S'') L (L'.sum L'') + unionExponent @F A Y S' S'' L' L'' := by
  have h := exponent_of_equiv hF A Y (sum_assoc_equiv (Y S) (Y S') (Y S''))
    (L := Lagr.sum (M := (S.sum S').manifold) (L.sum L') L'')
    (L' := Lagr.sum (N := (S'.sum S'').manifold) L (L'.sum L''))
    (sumLagrangian_comap_sumAssoc L.1 L'.1 L''.1)
    (Lagr.sum (M := (P1Surface.empty.sum P1Surface.empty).manifold) (emptyLagr.sum emptyLagr)
      emptyLagr)
    (Lagr.sum (N := (P1Surface.empty.sum P1Surface.empty).manifold) emptyLagr
      (emptyLagr.sum emptyLagr))
  rw [unionExponent_eq hF A Y ((Y S).sum (Y S')) (Y S'') (L.sum L') L'' (emptyLagr.sum emptyLagr)
    emptyLagr, unionExponent_eq hF A Y (Y S) ((Y S').sum (Y S'')) L (L'.sum L'') emptyLagr
    (emptyLagr.sum emptyLagr), h, unionExponent, unionExponent]
  ring

/-- The exponents and the exchange of the parts. -/
theorem exponent_sumComm (S S' : P1Surface) (L : S.manifold.Lagr) (L' : S'.manifold.Lagr) :
    exponent @F A Y ((cylinder (S'.sum S)).relabelIn (M' := S.sum S')
        (sumComm S.manifold S'.manifold) (P1Surface.preserves_sumComm S S'))
        (L.sum L') (L'.sum L) + unionExponent @F A Y S S' L L' =
      unionExponent @F A Y S' S L' L := by
  have h := exponent_of_equiv hF A Y (sum_comm_equiv (Y S) (Y S'))
    (L := L.sum L') (L' := L'.sum L) (sumLagrangian_comap_sumComm L.1 L'.1)
    (emptyLagr.sum emptyLagr) (emptyLagr.sum emptyLagr)
  rw [h, unionExponent, unionExponent]
  ring

/-- The exponents and an empty part on the right. -/
theorem exponent_sumEmpty (S : P1Surface) (L : S.manifold.Lagr) :
    exponent @F A Y ((cylinder S).relabelIn (M' := S.sum P1Surface.empty)
        (sumEmpty S.manifold) (P1Surface.preserves_sumEmpty S))
        (L.sum emptyLagr) L + unionExponent @F A Y S P1Surface.empty L emptyLagr =
      pair @F (A P1Surface.empty) (cylinder P1Surface.empty) emptyLagr emptyLagr emptyLagr := by
  have : IsEmpty (cylinder P1Surface.empty).bordism.carrier := isEmpty_cylinder_empty 2
  have h := exponent_of_equiv hF A Y (sum_empty_equiv (Y S) (cylinder P1Surface.empty))
    (L := L.sum emptyLagr) (L' := L) (sumLagrangian_comap_sumEmpty L.1)
    (emptyLagr.sum emptyLagr) emptyLagr
  rw [h, unionExponent_eq hF A Y (Y S) (cylinder P1Surface.empty) L emptyLagr emptyLagr emptyLagr]
  ring

/-- The exponents and an empty part on the left. -/
theorem exponent_emptySum (S : P1Surface) (L : S.manifold.Lagr) :
    exponent @F A Y ((cylinder S).relabelIn (M' := P1Surface.empty.sum S)
        (emptySum S.manifold) (P1Surface.preserves_emptySum S))
        (emptyLagr.sum L) L + unionExponent @F A Y P1Surface.empty S emptyLagr L =
      pair @F (A P1Surface.empty) (cylinder P1Surface.empty) emptyLagr emptyLagr emptyLagr := by
  have : IsEmpty (cylinder P1Surface.empty).bordism.carrier := isEmpty_cylinder_empty 2
  have h := exponent_of_equiv hF A Y (empty_sum_equiv (Y S) (cylinder P1Surface.empty))
    (L := emptyLagr.sum L) (L' := L) (sumLagrangian_comap_emptySum L.1)
    (emptyLagr.sum emptyLagr) emptyLagr
  rw [h, unionExponent_eq hF A Y (cylinder P1Surface.empty) (Y S) emptyLagr L emptyLagr emptyLagr]
  ring

omit [IsEmpty E.manifold.carrier] [IsEmpty E'.manifold.carrier] in
/-- A closed bordism and the empty cylinder. -/
theorem pair_cylinder [IsEmpty M.manifold.carrier] (X : P1Cobordism M P1Surface.empty) (L) :
    pair @F X (cylinder P1Surface.empty) L emptyLagr emptyLagr = F X := by
  obtain ⟨j₁, j₂, h⟩ := exists_isGluing_self_cylinder X
  obtain ⟨n, hn⟩ := h.exists_glues L emptyLagr emptyLagr
  rw [pair_eq hF hn, hn.eq_zero_of_isEmpty, Int.cast_zero, sub_zero]

/-- The invariant of the empty manifold is zero. -/
theorem number_emptyCylinder : F (cylinder P1Surface.empty) = 0 := by
  have : IsEmpty (cylinder P1Surface.empty).bordism.carrier := isEmpty_cylinder_empty 2
  have h := (hF.relabelOut _ _ _).symm.trans ((hF.congr (sum_empty_equiv (cylinder P1Surface.empty)
    (cylinder P1Surface.empty))).trans (hF.relabelIn _ _ _))
  rw [hF.sum] at h
  linarith

/-- **The exponent of a closed bordism is its invariant.** -/
theorem exponent_closed (X : P1Cobordism P1Surface.empty P1Surface.empty) :
    exponent @F A Y X emptyLagr emptyLagr = F X := by
  obtain ⟨j₁, j₂, h⟩ := exists_isGluing_self_cylinder X
  obtain ⟨n, hn⟩ := h.exists_glues emptyLagr emptyLagr emptyLagr
  have h' := pair_exchange hF (A P1Surface.empty) (cylinder P1Surface.empty) X
    (cylinder P1Surface.empty) emptyLagr emptyLagr emptyLagr emptyLagr emptyLagr
  obtain ⟨i₁, i₂, k⟩ := exists_isGluing_cylinder_self X
  obtain ⟨m, hm⟩ := k.exists_glues emptyLagr emptyLagr emptyLagr
  rw [pair_cylinder hF, pair_eq hF hm, hm.eq_zero_of_isEmpty, number_emptyCylinder hF,
    pair_cylinder hF] at h'
  rw [exponent_eq hF A Y hn, hn.eq_zero_of_isEmpty, pair_cylinder hF]
  push_cast at h' ⊢
  linarith

open Complex in
include A Y in
/-- An exchange invariant of closed manifolds gives scalars for every logarithm, from bordisms that
bound each surface on either side. -/
theorem exists_p1Scalars_of_caps (l : ℂ) : ∃ C : P1Scalars (exp l),
    ∀ X : P1Cobordism P1Surface.empty P1Surface.empty,
      C.c X emptyLagr emptyLagr = exp (l * F X) := by
  let a := pair @F (A P1Surface.empty) (cylinder P1Surface.empty) emptyLagr emptyLagr emptyLagr
  have key {x y : ℝ} (h : x = y) : exp (l * x) = exp (l * y) := by rw [h]
  exact ⟨{
    c := fun W L M => exp (l * exponent @F A Y W L M)
    v := fun S S' L L' => exp (l * (unionExponent @F A Y S S' L L' - a : ℝ))
    c_ne_zero := fun _ _ _ => exp_ne_zero _
    v_ne_zero := fun _ _ _ _ => exp_ne_zero _
    congr := fun e L M => key (exponent_congr hF A Y e L M)
    gluing := fun h => by
      rw [exponent_gluing hF A Y h, ← exp_int_mul, ← exp_add, ← exp_add]
      push_cast
      ring_nf
    cylinder := fun S L => by rw [exponent_cylinder hF, ofReal_zero, mul_zero, exp_zero]
    sum := fun W W' L L' M M' => by
      have h := exponent_sum hF A Y W W' L L' M M'
      rw [← exp_add, ← exp_add, ← exp_add, ← mul_add, ← mul_add, ← mul_add, ← ofReal_add,
        ← ofReal_add, ← ofReal_add]
      exact key (by linarith)
    sumAssoc := fun S S' S'' L L' L'' => by
      have h := exponent_sumAssoc hF A Y S S' S'' L L' L''
      rw [← exp_add, ← exp_add, ← exp_add, ← mul_add, ← mul_add, ← mul_add, ← ofReal_add,
        ← ofReal_add, ← ofReal_add]
      exact key (by linarith)
    emptySum := fun S L => by
      have h := exponent_emptySum hF A Y S L
      rw [← exp_add, ← mul_add, ← ofReal_add]
      exact (key (y := 0) (by linarith)).trans (by rw [ofReal_zero, mul_zero, exp_zero])
    sumEmpty := fun S L => by
      have h := exponent_sumEmpty hF A Y S L
      rw [← exp_add, ← mul_add, ← ofReal_add]
      exact (key (y := 0) (by linarith)).trans (by rw [ofReal_zero, mul_zero, exp_zero])
    sumComm := fun S S' L L' => by
      have h := exponent_sumComm hF A Y S S' L L'
      rw [← exp_add, ← mul_add, ← ofReal_add]
      exact key (by linarith) }, fun X => key (exponent_closed hF A Y X)⟩

end P1Cobordism

end BordismB
