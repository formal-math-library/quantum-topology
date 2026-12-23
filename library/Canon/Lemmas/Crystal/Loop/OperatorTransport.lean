/-
The crystals `B(∞)` and `B(λ)` for operators equal to Kashiwara's operators.
-/
import Canon.Lemmas.Crystal.Loop.CrystalTransport

/-!
# The crystals `B(λ)` for operators equal to Kashiwara's operators

The space of the integrable highest weight module `V(λ)` carries the action of the quantum group
of every lattice datum with a weight that restricts to `λ`, and Kashiwara's operators `ẽ_i`, `f̃_i`
are the same endomorphisms of that space for all these actions.  The lattice `L(λ)` and the set
`B(λ)` are built from the operators `f̃_i` and the highest weight vector alone.  This file states
the theorem on the crystals `B(∞)` and `B(λ)`
(`QuantumGroup.crystal_abstractCrystal_of_loopInv`) for families of operators on the spaces
`V(λ)`, `λ` dominant, that are equal to Kashiwara's operators of the root lattice model, so that
it applies to the operators of any of these actions, and to a lattice built from the operators of
one action together with the operators of another.

## Main definitions

* `Crystal.monomialClasses f v₀`: the nonzero classes of the monomials in the operators `f i`
  applied to `v₀`, in the quotient `L / q L` of the lattice that the monomials span.

## Main results

* `QuantumGroup.crystal_abstractCrystal_of_forall_eq`: the theorem on the crystals `B(∞)` and
  `B(λ)`, with the families `B(λ)` and `L(λ)` built from operators equal to Kashiwara's.
-/

namespace Crystal

open scoped Pointwise

variable {V : Type*} [AddCommGroup V] [Module (RatFunc ℚ) V]

/-- The set of the nonzero classes, in the quotient `L / q L` of the lattice
`L = Crystal.monomialSpan f v₀`, of the monomials `f i₁ (f i₂ (⋯ (f iᵣ v₀)))`, `r ≥ 0`.  The sets
`B(∞)` and `B(λ)` of classes in `L(∞) / q L(∞)` and `L(λ) / q L(λ)` are of this form, for
Kashiwara's operators `f̃ i` applied to `1` and to the highest weight vector. -/
def monomialClasses {ι : Type*} (f : ι → Module.End (RatFunc ℚ) V) (v₀ : V) :
    Set (↥(monomialSpan f v₀) ⧸
      Submodule.comap (monomialSpan f v₀).subtype
        ((RatFunc.X : RatFunc ℚ) • monomialSpan f v₀)) :=
  {b | b ≠ 0 ∧ ∃ l : List ι, ∃ x : monomialSpan f v₀,
    (x : V) = (l.map f).prod v₀ ∧ Submodule.Quotient.mk x = b}

end Crystal

namespace QuantumGroup

open scoped Pointwise

/-- **The crystals `B(∞)` and `B(λ)`, for operators equal to Kashiwara's.**  Let `E lam`, `F lam`
and `G lam`, for the dominant weights `lam`, be families of operators on the space of `V(lam)`
such that `E lam` is equal to Kashiwara's operators `ẽ_i` of the root lattice model and `F lam`,
`G lam` are both equal to its operators `f̃_i`.  If the induction hypothesis of Kashiwara's grand
loop holds at every height and `(L(∞), B(∞))` is a crystal basis of the negative part, then
`B(∞)` is an abstract crystal, and the sets of the nonzero classes of the monomials in the
operators `G lam i` applied to the highest weight vector, in the quotient by `q` of the lattice
that these monomials span, are abstract crystals with the operators induced by `E lam`, `F lam`;
each is a normal highest weight crystal whose highest weight element, the class of the highest
weight vector, is its only element of weight `lam` and its only element killed by every `ẽ_i`;
the family is closed under tensor products; and every closed family of normal highest weight
crystals is isomorphic to it (Joseph). -/
theorem crystal_abstractCrystal_of_forall_eq.{w} {I : Type*} {C : CartanDatum I}
    (hloop : ∀ l, IntegrableModule.RootForm.LoopInv C l)
    (hinf : Crystal.IsCrystalBasis
      (fun _ : Unit => (⊤ : Submodule (RatFunc ℚ) (LusztigAlgebraB C)))
      (LusztigAlgebraB.kashiwaraE C) (LusztigAlgebraB.kashiwaraF C)
      (LusztigAlgebraB.crystalLattice C) (LusztigAlgebraB.crystalImage C))
    {P : Type*} [AddCommGroup P] (α : I → P) (h : I → P →+ ℤ)
    (hC : ∀ i j, h i (α j) = C.cartan i j) (hα : LinearIndependent ℤ α)
    (hω : ∀ i, ∃ ω : P, h i ω = 1 ∧ ∀ j, j ≠ i → h j ω = 0)
    (E F G : ∀ lam : P, (∀ i, 0 ≤ h i lam) → I →
      Module.End (RatFunc ℚ) (IntegrableModule.Carrier C fun i => (h i lam).toNat))
    (hE : ∀ lam hlam,
      E lam hlam = IntegrableModule.RootForm.kashiwaraE C fun i => (h i lam).toNat)
    (hF : ∀ lam hlam,
      F lam hlam = IntegrableModule.RootForm.kashiwaraF C fun i => (h i lam).toNat)
    (hG : ∀ lam hlam,
      G lam hlam = IntegrableModule.RootForm.kashiwaraF C fun i => (h i lam).toNat) :
    (∃ K : AbstractCrystal α h (LusztigAlgebraB.crystal C),
      K.IsUpperNormal ∧
        (∀ b : LusztigAlgebraB.crystal C, ∀ x : LusztigAlgebraB.crystalLattice C,
          Submodule.Quotient.mk x = b.1 →
            (∀ ν, x.1 ∈ LusztigAlgebraB.weightSpace C ν →
              K.wt b = -ν.sum fun i k => k • α i) ∧
              ∀ i, (∃ y : LusztigAlgebraB.crystalLattice C,
                    y.1 = LusztigAlgebraB.kashiwaraE C i x.1 ∧
                      (K.e i b).elim 0 Subtype.val = Submodule.Quotient.mk y) ∧
                ∃ y : LusztigAlgebraB.crystalLattice C,
                  y.1 = LusztigAlgebraB.kashiwaraF C i x.1 ∧
                    (K.f i b).elim 0 Subtype.val = Submodule.Quotient.mk y) ∧
        ∃ u : LusztigAlgebraB.crystal C,
          (∃ y : LusztigAlgebraB.crystalLattice C,
            y.1 = 1 ∧ u.1 = Submodule.Quotient.mk y) ∧
            K.wt u = 0 ∧ K.generatedBy u = Set.univ) ∧
      ∃ (K : ∀ (lam : P) (hlam : ∀ i, 0 ≤ h i lam), AbstractCrystal α h
          (Crystal.monomialClasses (G lam hlam) (IntegrableModule.Carrier.vector C _)))
        (u : ∀ (lam : P) (hlam : ∀ i, 0 ≤ h i lam),
          Crystal.monomialClasses (G lam hlam) (IntegrableModule.Carrier.vector C _)),
        (∀ (lam : P) (hlam : ∀ i, 0 ≤ h i lam),
          (∀ b, ∀ x : Crystal.monomialSpan (G lam hlam) (IntegrableModule.Carrier.vector C _),
            Submodule.Quotient.mk x = b.1 →
              (∀ ν, ∀ p ∈ LusztigAlgebraB.weightSpace C ν,
                p • IntegrableModule.Carrier.vector C _ = x.1 →
                  (K lam hlam).wt b = lam - ν.sum fun i k => k • α i) ∧
                ∀ i, (∃ y : Crystal.monomialSpan (G lam hlam)
                        (IntegrableModule.Carrier.vector C _),
                      y.1 = E lam hlam i x.1 ∧
                        ((K lam hlam).e i b).elim 0 Subtype.val = Submodule.Quotient.mk y) ∧
                  ∃ y : Crystal.monomialSpan (G lam hlam) (IntegrableModule.Carrier.vector C _),
                    y.1 = F lam hlam i x.1 ∧
                      ((K lam hlam).f i b).elim 0 Subtype.val = Submodule.Quotient.mk y) ∧
            (K lam hlam).IsNormal ∧
            (∃ y : Crystal.monomialSpan (G lam hlam) (IntegrableModule.Carrier.vector C _),
              y.1 = IntegrableModule.Carrier.vector C _ ∧
                (u lam hlam).1 = Submodule.Quotient.mk y) ∧
            (K lam hlam).IsHighestWeight lam (u lam hlam) ∧
            (∀ b, (K lam hlam).wt b = lam → b = u lam hlam) ∧
            ∀ b, (∀ i, (K lam hlam).e i b = none) → b = u lam hlam) ∧
          (∀ (lam mu : P) (hlam : ∀ i, 0 ≤ h i lam) (hmu : ∀ i, 0 ≤ h i mu)
              (hsum : ∀ i, 0 ≤ h i (lam + mu)),
            ∃ ψ : ((K lam hlam).tensor (K mu hmu)).generatedBy (u lam hlam, u mu hmu) ≃
                Crystal.monomialClasses (G (lam + mu) hsum) (IntegrableModule.Carrier.vector C _),
              (((K lam hlam).tensor (K mu hmu)).restrict
                (((K lam hlam).tensor (K mu hmu)).generatedBy (u lam hlam, u mu hmu))).IsIso
                  (K (lam + mu) hsum) ψ) ∧
          ∀ (B' : P → Type w) (K' : ∀ lam, AbstractCrystal α h (B' lam)) (b' : ∀ lam, B' lam),
            (∀ lam, (∀ i, 0 ≤ h i lam) →
              (K' lam).IsNormal ∧ (K' lam).IsHighestWeight lam (b' lam)) →
            (∀ lam mu, (∀ i, 0 ≤ h i lam) → (∀ i, 0 ≤ h i mu) →
              ∃ ψ : ((K' lam).tensor (K' mu)).generatedBy (b' lam, b' mu) ≃ B' (lam + mu),
                (((K' lam).tensor (K' mu)).restrict
                  (((K' lam).tensor (K' mu)).generatedBy (b' lam, b' mu))).IsIso
                    (K' (lam + mu)) ψ) →
            ∀ (lam : P) (hlam : ∀ i, 0 ≤ h i lam),
              ∃ ψ : B' lam ≃
                  Crystal.monomialClasses (G lam hlam) (IntegrableModule.Carrier.vector C _),
                (K' lam).IsIso (K lam hlam) ψ ∧ ψ (b' lam) = u lam hlam := by
  obtain rfl : E = fun lam _ =>
      IntegrableModule.RootForm.kashiwaraE C fun i => (h i lam).toNat :=
    funext fun lam => funext fun hlam => hE lam hlam
  obtain rfl : F = fun lam _ =>
      IntegrableModule.RootForm.kashiwaraF C fun i => (h i lam).toNat :=
    funext fun lam => funext fun hlam => hF lam hlam
  obtain rfl : G = fun lam _ =>
      IntegrableModule.RootForm.kashiwaraF C fun i => (h i lam).toNat :=
    funext fun lam => funext fun hlam => hG lam hlam
  obtain ⟨hinf', K, u, hK, hclosed, hjoseph⟩ :=
    crystal_abstractCrystal_of_loopInv hloop hinf α h hC hα hω
  exact ⟨hinf', fun lam _ => K lam, fun lam _ => u lam, fun lam hlam => hK lam hlam,
    fun lam mu hlam hmu _ => hclosed lam mu hlam hmu,
    fun B' K' b' h1 h2 lam hlam => hjoseph B' K' b' h1 h2 lam hlam⟩

end QuantumGroup
