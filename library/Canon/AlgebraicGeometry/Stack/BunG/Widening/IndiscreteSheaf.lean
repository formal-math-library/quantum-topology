import Canon.AlgebraicGeometry.Stack.BunG
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.AlgebraicGeometry.Sites.Etale
import Mathlib.CategoryTheory.Sites.Types

noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry

namespace BunGWidening.IndiscreteSheaf

/-- `Spec ℤ`, the base of the witness.

Catalogue: rt-def-automorphic-sheaf. -/
abbrev specInt : Scheme.{0} := Spec (CommRingCat.of ℤ)

/-- `𝔾_m = Spec ℤ[ℤ]` over `Spec ℤ`.

Catalogue: rt-def-automorphic-sheaf. -/
abbrev gmInt : Scheme.{0} := Spec (CommRingCat.of (AddMonoidAlgebra ℤ ℤ))

/-- The group structure of `𝔾_m` over `Spec ℤ`, from the Hopf algebra `ℤ[ℤ]`.

Catalogue: rt-def-automorphic-sheaf. -/
instance grpObj_gm : GrpObj (Over.mk (gmInt ↘ specInt)) :=
  inferInstanceAs (GrpObj (gmInt.asOver specInt))

/-- The structure map `𝔾_m → Spec ℤ`.

Catalogue: rt-def-automorphic-sheaf. -/
abbrev gmHom : gmInt ⟶ specInt := gmInt ↘ specInt

attribute [local instance] Over.grpObjMkPullbackSnd

/-- For `K = ⊤` the empty sieve covers every object of `Bun_{𝔾_m}` over `Spec ℤ`.

Catalogue: rt-def-automorphic-sheaf. -/
lemma bot_mem_topology_top (a : BunG (𝟙 specInt) gmHom) :
    (⊥ : Sieve a) ∈
      Bun.topology (p := 𝟙 specInt) (𝒢 := Over.mk (pullback.snd gmHom (𝟙 specInt))) ⊤ a := by
  have h := Precoverage.generate_mem_toGrothendieck
    (J := (⊤ : Precoverage (Over specInt)).comap Bun.toBase) (X := a) (R := ⊥) (Set.mem_univ _)
  have e : Sieve.generate (⊥ : Presieve a) = ⊥ := by
    rw [eq_bot_iff, Sieve.generate_le_iff]
    exact bot_le
  rw [e] at h
  exact h

/-- An automorphic sheaf of sets for `𝔾_m` over `Spec ℤ` and the discrete precoverage has at
most one section over each object of `Bun_{𝔾_m}`.
See more: ben-zvi-sakellaridis-venkatesh-relative, §1.1.1, unnumbered.
Catalogue: rt-def-automorphic-sheaf. -/
theorem automorphicSheaf_top_subsingleton
    (F : AutomorphicSheaf (𝟙 specInt) gmHom ⊤ Type) (a : BunG (𝟙 specInt) gmHom) :
    Subsingleton (F.obj.obj (op a)) := by
  have hF := (isSheaf_iff_isSheaf_of_type _ _).1 F.property ⊥ (bot_mem_topology_top a)
  exact ⟨fun x y => hF.isSeparatedFor.ext fun _ _ h => ((Sieve.bot_apply _).1 h).elim⟩

/-- Under `K = ⊤` the empty family covers the nonempty `Spec ℤ`; under the big étale precoverage
of `Sch/Spec ℤ`, whose covers are jointly surjective as every sheaf theory of the source asks, it
does not.
See more: ben-zvi-sakellaridis-venkatesh-relative, §1.1.1, unnumbered.
Catalogue: rt-def-automorphic-sheaf. -/
theorem bot_mem_top_not_mem_etale :
    (⊥ : Presieve (Over.mk (𝟙 specInt))) ∈ (⊤ : Precoverage (Over specInt)) (Over.mk (𝟙 specInt)) ∧
      (⊥ : Presieve (Over.mk (𝟙 specInt))) ∉
        (Scheme.etalePrecoverage.comap (Over.forget specInt)) (Over.mk (𝟙 specInt)) := by
  refine ⟨Set.mem_univ _, fun h => ?_⟩
  rw [Precoverage.mem_comap_iff, Presieve.map_bot,
    ← Presieve.ofArrows_of_isEmpty (ι := PEmpty.{1}) (Y := PEmpty.elim) (fun i => i.elim)] at h
  have h' := (Scheme.ofArrows_mem_precoverage_iff (P := @Etale)).1 h
  obtain ⟨i, -⟩ := h'.1 (Classical.arbitrary (PrimeSpectrum ℤ))
  exact i.elim

end BunGWidening.IndiscreteSheaf
