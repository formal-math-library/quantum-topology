/-
Fully dualisable defects by chains of adjunctions, semisimple ones by direct sum decompositions.
-/
import Canon.ConformalNet.FullyDualizable
import Canon.Lemmas.ConformalNet.DefectCentre
import Canon.Lemmas.ConformalNet.Duality.TypeOne
import Canon.Lemmas.FurtherNotions.ConformalNets.DirectSumDefect
import Canon.Lemmas.VonNeumann.AdjunctionReverse

/-!
# Chains of adjunctions and direct sum decompositions of defects

A defect is irreducible if it has no non-trivial direct sum decomposition, and a semisimple defect
is a finite direct sum of irreducible ones. A defect is fully dualisable if it stands in an infinite
chain of adjunctions and all their units and counits do so too.

## Main definitions

* `ConformalNet.Sector.HasAdjointChain`: infinite chains of adjunctions of sectors.

## Main results

* `ConformalNet.BicolouredNet.isSemisimple_iff_exists_indecomposable_summands`
* `ConformalNet.BicolouredNet.isFullyDualizable_iff_exists_adjoint_chains`
-/

noncomputable section

namespace ConformalNet

open VonNeumannAlgebra FurtherNotions.ConformalNets

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

variable {A B : Net}

/-- The sector `H` stands in a chain of sectors, infinite on both sides, each of which is left
adjoint to the next one. -/
def Sector.HasAdjointChain {D E : BicolouredNet A B} (H : Sector D E) : Prop :=
  ∃ (X : ℤ → Sector D E) (Y : ℤ → Sector E D) (S : StandardForm (D.alg BiInterval.standard).alg)
    (T : StandardForm (E.alg BiInterval.standard).alg), X 0 = H ∧
      ∀ n, Nonempty (Bimodule.Adjunction S T (X n).toBimodule (Y n).toBimodule) ∧
        Nonempty (Bimodule.Adjunction T S (Y n).toBimodule (X (1 + n)).toBimodule)

/-- A sector with an adjoint stands in an infinite chain of adjunctions. -/
theorem Sector.isDualizable_iff_hasAdjointChain {D E : BicolouredNet A B} {H : Sector D E} :
    H.IsDualizable ↔ H.HasAdjointChain := by
  constructor
  · rintro ⟨K, S, T, ⟨a⟩⟩
    exact ⟨fun _ => H, fun _ => K, S, T, rfl, fun _ => ⟨⟨a⟩, a.nonempty_symm⟩⟩
  · rintro ⟨X, Y, S, T, rfl, h⟩
    exact ⟨Y 0, S, T, (h 0).1⟩

namespace BicolouredNet

/-- A defect is fully dualisable exactly when it stands in a chain of semisimple defects, infinite
on both sides, each of which is left adjoint to the next one, and all units and counits of these
adjunctions stand in infinite chains of adjunctions of sectors. -/
theorem isFullyDualizable_iff_exists_adjoint_chains {D : BicolouredNet A B} :
    D.IsFullyDualizable ↔ ∃ (F : ℤ → BicolouredNet A B) (G : ℤ → BicolouredNet B A)
      (a : ∀ n, Adjunction (F n) (G n)) (b : ∀ n, Adjunction (G n) (F (1 + n))),
      F 0 = D ∧ ∀ n, ((F n).IsSemisimple ∧ (G n).IsSemisimple) ∧
        ((a n).unit.HasAdjointChain ∧ (a n).counit.HasAdjointChain) ∧
          (b n).unit.HasAdjointChain ∧ (b n).counit.HasAdjointChain := by
  simp only [← Sector.isDualizable_iff_hasAdjointChain]
  rfl

/-- If the algebra of a direct sum on an interval is a factor, one of the summands is zero there. -/
theorem subsingleton_or_of_isFactor_sumDefect {D E : BicolouredNet A B} {I : BiInterval}
    (h : ((sumDefect D E).alg I).alg.IsFactor) :
    Subsingleton (D.alg I).Elements ∨ Subsingleton (E.alg I).Elements := by
  obtain ⟨p, hp⟩ := (bijective_toFirst_toSecond D E I).2 (1, 0)
  have h₁ : toFirst D E I p = 1 := congrArg Prod.fst hp
  have h₂ : toSecond D E I p = 0 := congrArg Prod.snd hp
  obtain ⟨c, hc⟩ := isFactor_iff_isFactorB.1 h _ p.2 (mem_commutant_iff.2 fun y hy =>
    congrArg Subtype.val (ext_sumDefect (by rw [map_mul, map_mul, h₁, mul_one, one_mul])
      (by rw [map_mul, map_mul, h₂, mul_zero, zero_mul]) :
        (⟨y, hy⟩ : ((sumDefect D E).alg I).Elements) * p = p * ⟨y, hy⟩))
  rw [show p = c • 1 from Subtype.ext hc, map_smul, map_one] at h₁ h₂
  by_cases h0 : c = 0
  · rw [h0, zero_smul] at h₁
    exact .inl (subsingleton_of_zero_eq_one h₁)
  · exact .inr (subsingleton_of_zero_eq_one ((smul_eq_zero_iff_right h0).1 h₂).symm)

/-- The algebras of a defect between conformal nets are factors exactly when it has no direct sum
decomposition but those with a zero summand. -/
theorem isFactor_iff_indecomposable (hA : A.SatisfiesAxioms) (hB : B.SatisfiesAxioms)
    {D : BicolouredNet A B} (hD : D.IsDefect) :
    (∀ I, (D.alg I).alg.IsFactor) ↔ ∀ F G : BicolouredNet A B, F.IsDefect → G.IsDefect →
      Nonempty (D.Iso (sumDefect F G)) →
        (∀ I, Subsingleton (F.alg I).Elements) ∨ ∀ I, Subsingleton (G.alg I).Elements := by
  constructor
  · rintro h F G - - ⟨φ⟩
    have hs : ((sumDefect F G).alg BiInterval.standard).alg.IsFactor :=
      IsOrientedHom.isFactor (p := True) (φ := (φ.hom _).toStarAlgHom.toAlgHom.toLinearMap)
        ⟨map_one (φ.hom _).toStarAlgHom, map_star (φ.hom _).toStarAlgHom,
          fun _ => map_mul (φ.hom _).toStarAlgHom, fun h => absurd trivial h, (φ.hom _).isNormal⟩
        (φ.bijective _) (h _)
    exact (subsingleton_or_of_isFactor_sumDefect hs).imp F.subsingleton_elements
      G.subsingleton_elements
  · intro h I
    by_contra hI
    obtain ⟨F, G, ⟨hF, hG⟩, hφ, h₁, h₂⟩ := hD.exists_iso_sumDefect hA hB hI
    exact (h F G hF hG hφ).elim (fun h => not_subsingleton_iff_nontrivial.2 h₁ (h I))
      fun h => not_subsingleton_iff_nontrivial.2 h₂ (h I)

/-- A defect between conformal nets is semisimple exactly when it is the direct sum of finitely many
defects that have no direct sum decomposition but those with a zero summand. -/
theorem isSemisimple_iff_exists_indecomposable_summands (hA : A.SatisfiesAxioms)
    (hB : B.SatisfiesAxioms) {D : BicolouredNet A B} :
    D.IsSemisimple ↔ D.IsDefect ∧ ∃ (n : ℕ) (E : Fin n → BicolouredNet A B)
      (π : ∀ i I, (D.alg I).Elements →⋆ₐ[ℂ] ((E i).alg I).Elements),
      (∀ i, (E i).IsDefect ∧ ∀ F G : BicolouredNet A B, F.IsDefect → G.IsDefect →
        Nonempty ((E i).Iso (sumDefect F G)) →
          (∀ I, Subsingleton (F.alg I).Elements) ∨ ∀ I, Subsingleton (G.alg I).Elements) ∧
      (∀ I, Function.Bijective fun (x : (D.alg I).Elements) i => π i I x) ∧ ∀ i I,
        (∀ {J : BiInterval} (f : BiInterval.Emb J I) x,
          π i I (D.map f x) = (E i).map f (π i J x)) ∧
        (∀ {K : Interval} (g : BiInterval.WhiteEmb K I) x,
          π i I (D.white g x) = (E i).white g x) ∧
        ∀ {K : Interval} (g : BiInterval.BlackEmb K I) x, π i I (D.black g x) = (E i).black g x :=
  and_congr_right fun _ => exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr_left fun _ => forall_congr' fun _ => and_congr_right fun h =>
      isFactor_iff_indecomposable hA hB h

end BicolouredNet

end ConformalNet
