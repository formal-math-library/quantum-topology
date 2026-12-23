import Canon.AlgebraicTopology.Quasicategory.Calculus.Taylor
import Canon.AlgebraicTopology.Quasicategory.Calculus.CrossEffect

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
  Opposite

namespace SSet

set_option hygiene false in
/-- `P = P_{>0}([n])`, the nonempty subsets of `[n] = Fin (n + 1)`, as a type. -/
local notation "𝒫[" n "]" =>
  Set.Elem (Set.ofPred fun U : ULift.{u} (Finset (Fin (n + 1))) ↦ Finset.Nonempty (ULift.down U))

variable {ι : Type u}

/-- `Exc_n⃗(∏ C_i, D)`: the full subcategory of `Fun(∏ C_i, D)` spanned by the functors that are
`n_i`-excisive in the `i`-th variable when the other variables are fixed.
For `n⃗ = (1, …, 1)` it is `Exc(∏ C_i, D)`.
See more: Lurie, Higher Algebra, Definition 6.1.3.1.
Catalogue: ht-def-n-excisive-functor-of-several-variables-exc-n-c-i-d. -/
noncomputable def excSeparately (n : ι → ℕ) (C : ι → SSet.{u}) (D : SSet.{u}) :
    ((ihom (∏ᶜ C)).obj D).Subcomplex :=
  fullSubcomplex _ fun F ↦ IsExcisiveInEachVariable C n (homOfVertex F)

/-- `Fun_*(∏ C_i, D)`: the full subcategory of `Fun(∏ C_i, D)` spanned by the functors
that are `(1, …, 1)`-reduced (reduced separately in each variable).
See more: Lurie, Higher Algebra, Definition 6.1.3.7.
Catalogue: ht-def-n-reduced-functor-n-homogeneous-functor-reduced-functor-of-s. -/
noncomputable def funReducedSeparately (C : ι → SSet.{u}) (D : SSet.{u}) :
    ((ihom (∏ᶜ C)).obj D).Subcomplex :=
  fullSubcomplex _ fun F ↦ IsNReducedInEachVariable C (fun _ ↦ 1) (homOfVertex F)

/-- `Exc_*(∏ C_i, D) = Exc(∏ C_i, D) ∩ Fun_*(∏ C_i, D)`: the full subcategory of functors that
are excisive and reduced separately in each variable, defined as the intersection of
`excSeparately (fun _ ↦ 1) C D` and `funReducedSeparately C D`. For functors out of the single
`∞`-category `C = ∏_s C_s` it differs in general from the one-variable `Exc_*(C, D)`
(HA Warning 6.1.3.8).
See more: Lurie, Higher Algebra, Definition 6.1.3.7 and Warning 6.1.3.8.
Catalogue: ht-not-fun-c-i-d-and-exc-c-i-d-versus-the-single-variable-fun-c-d-e. -/
noncomputable def excReducedSeparately (C : ι → SSet.{u}) (D : SSet.{u}) :
    ((ihom (∏ᶜ C)).obj D).Subcomplex :=
  excSeparately (fun _ ↦ 1) C D ⊓ funReducedSeparately C D

/-- `B ⊆ P`: the nonempty subsets `S ⊆ [n]` meeting `[n - 1] = {0, …, n - 1}`.
See more: Lurie, Higher Algebra, p. 1031, prose.
Catalogue: ht-con-the-subsets-b-p-and-a-m-p-m. -/
def subsetsMeetingInit (n : ℕ) : Set 𝒫[n] :=
  {S | ∃ i ∈ S.1.down, (i : ℕ) < n}

/-- `A_m ⊆ Pᵐ`: the tuples `(S_1, …, S_m)` of nonempty subsets of `[n]` with `n ∈ S_i` for at
least one `i`.
See more: Lurie, Higher Algebra, p. 1031, prose.
Catalogue: ht-con-the-subsets-b-p-and-a-m-p-m. -/
def tuplesContainingLast (n m : ℕ) :
    Set (Fin m → 𝒫[n]) :=
  {S | ∃ i, Fin.last n ∈ (S i).1.down}

variable {n : ℕ} {C : SSet.{u}}

/-- A monotone family `f : A → Pᵐ` as the map `N(A) × Fun(C, E) ⟶ Fun(C, E) × N(P)ᵐ`,
`(a, F) ↦ (F, f(a)_1, …, f(a)_m)`, into the domain of `χ_m` (the last coordinate outermost).
See more: Lurie, Higher Algebra, p. 1031, prose.
Catalogue: ht-con-the-functor-u-i-attached-to-a-subset-i-of-p-m. -/
noncomputable def crossEffectDomainOfTuple {A : Type u} [Preorder A] (E : SSet.{u}) :
    (m : ℕ) → (A →o (Fin m → 𝒫[n])) →
      (nerve A ⊗ (ihom C).obj E ⟶ crossEffectDomain n C E m) := fun m ↦ match m with
  | 0 => fun _ ↦ snd _ _
  | m + 1 => fun f ↦ lift
      (crossEffectDomainOfTuple E m ((⟨fun g i ↦ g (Fin.castSucc i),
        fun _ _ h ↦ Pi.le_def.2 fun i ↦ Pi.le_def.1 h (Fin.castSucc i)⟩ :
          (Fin (m + 1) → 𝒫[n]) →o (Fin m → 𝒫[n])).comp f))
      (fst _ _ ≫ nerveMap (Monotone.functor (f := fun a ↦ f a (Fin.last m))
        fun _ _ h ↦ Pi.le_def.1 (f.monotone h) _))

/-- `U_I : Fun(C, E) ⟶ Fun(C, E)` for `I ⊆ Pᵐ`, `U_I(F) = lim χ_m|(N(I) × {F})`: the functor `obj`
with a natural cone `legs` from `U_I(F)` to `χ_m(F, S)`, `S ∈ I`, pinned at both ends (at `0` the
apex `U_I`, at `1` the diagram `χ_m`), a limit cone at each `F`.
See more: Lurie, Higher Algebra, p. 1031, prose.
Catalogue: ht-con-the-functor-u-i-attached-to-a-subset-i-of-p-m. -/
structure JoinFunctor.RestrictedLimit (J : JoinFunctor n C) (E : SSet.{u}) {m : ℕ}
    (I : Set (Fin m → 𝒫[n])) where
  /-- The functor `F ↦ U_I(F)`. -/
  obj : (ihom C).obj E ⟶ (ihom C).obj E
  /-- The natural cone `U_I(F) ⟶ χ_m(F, S)`, `S ∈ I`. -/
  legs : Δ[1] ⊗ (nerve I ⊗ (ihom C).obj E) ⟶ (ihom C).obj E
  legs_zero : lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ legs = snd _ _ ≫ obj
  legs_one : lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ legs =
    crossEffectDomainOfTuple E m (OrderHom.Subtype.val (· ∈ I)) ≫ J.crossEffect E m
  isLimit (F : ((ihom C).obj E) _⦋0⦌) : ∃ c : (coneSpace (lift (𝟙 _) (const F) ≫
      crossEffectDomainOfTuple E m (OrderHom.Subtype.val (· ∈ I)) ≫ J.crossEffect E m)) _⦋0⦌,
    coneApex c = obj.app _ F ∧ legsMap (coneLegs c) = Δ[1] ◁ lift (𝟙 _) (const F) ≫ legs ∧
      IsLimitCone c

end SSet
