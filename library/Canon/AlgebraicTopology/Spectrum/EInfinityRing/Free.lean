import Canon.AlgebraicTopology.Spectrum.EInfinityRing.Adic

universe u

open scoped Topology

namespace EInfinityRingSpace

variable (P : Operad.EInfinityPair.{u})

/-- The *free `E∞`-ring `S{t}` on one generator*: a grouplike `E∞`-ring `S{t}` (its `π₀` is a ring)
with a point `t ∈ Ω^∞S{t}` such that, for every grouplike `E∞`-ring `B`, evaluation at `t`,
`Map_CAlg(S{t}, B) → Ω^∞B`, `f ↦ f(t)`, is a weak homotopy equivalence. That is, `S{t}`
corepresents the functor `Ω^∞ : CAlg → S`, canonically and naturally in `B` (naturality is
automatic: evaluation at `t` commutes with postcomposition).
See more: Lurie, Elliptic Cohomology II, §1.6.3, prose.
Catalogue: ht-not-free-e-ring-on-a-generator. -/
structure FreeOnOneGenerator where
  /-- The `E∞`-ring `S{t}`. -/
  obj : EInfinityRingSpace P
  /-- `S{t}` is grouplike: `π₀S{t}` is a commutative ring under the `E∞` operations. -/
  grouplike : Nonempty obj.Pi0Ring
  /-- The generator `t ∈ Ω^∞S{t}`. -/
  gen : obj.carrier
  /-- Evaluation at `t`, `Map_CAlg(S{t}, B) → Ω^∞B`, is a weak homotopy equivalence. -/
  isWeakHomotopyEquiv_eval (B : EInfinityRingSpace P) (hB : Nonempty B.Pi0Ring) :
    (⟨fun f : Hom obj B => f.toContinuousMap gen,
      (continuous_eval_const gen).comp continuous_induced_dom⟩ :
      C(Hom obj B, B.carrier)).IsWeakHomotopyEquiv

variable {P}

/-- The *free `E∞`-ring on an invertible generator* `S{t^{±1}} = S{t}[t⁻¹]`: a localization
`ι : S{t} → S{t}[t⁻¹]` of `S{t}` at the class `[t] ∈ π₀S{t}` of the generator, so that
`π_*S{t^{±1}} = (π_*S{t})[t⁻¹]` (characterisation (1)), for which characterisation (2), the
universal property of the localization, holds strictly on the point-set mapping spaces: for every
grouplike `E∞`-ring `B`, precomposition with `ι`,
`Map_CAlg(S{t^{±1}}, B) → {f ∈ Map_CAlg(S{t}, B) | f inverts [t]}`, is a weak homotopy
equivalence. Together with the law of `S{t}` this makes `S{t^{±1}}` corepresent the units `GL₁`
on `CAlg`. Characterisation (1) alone does not: strict maps out of a model that is not cofibrant
need not form the derived mapping space.
See more: Lurie, Elliptic Cohomology II, §1.6.3, prose; Lurie, A survey of elliptic cohomology,
§2.2, unnumbered (prose), characterisation (2).
Catalogue: ht-not-free-e-ring-on-a-generator. -/
structure FreeOnOneGenerator.Laurent (F : FreeOnOneGenerator P) : Type (u + 1)
    extends F.obj.Localization (ZerothHomotopy.mk F.gen) where
  /-- Characterisation (2), strictly: for every grouplike `B`, precomposition with the
  localization map `ι`, `Map_CAlg(S{t^{±1}}, B) → {f ∈ Map_CAlg(S{t}, B) | f inverts [t]}`,
  `g ↦ g ∘ ι`, is a weak homotopy equivalence.
  See more: Lurie, A survey of elliptic cohomology, §2.2, unnumbered (prose), characterisation (2).
  Catalogue: ht-not-free-e-ring-on-a-generator. -/
  isWeakHomotopyEquiv_precomp (B : EInfinityRingSpace P) (hB : Nonempty B.Pi0Ring) :
    (⟨fun g : Hom obj B => ⟨g.comp map, fun a ha => by
        obtain ⟨c, hc⟩ : ∃ c : P.mul.ops 2, ∀ (A : EInfinityRingSpace P) (x y : A.carrier),
            A.pi0Mul (.mk x) (.mk y) = .mk (A.mulAct.act c ![x, y]) := ⟨_, fun _ _ _ => rfl⟩
        obtain ⟨w, hw⟩ := isLocalization.some.inverts a ha
        obtain ⟨w, rfl⟩ := ZerothHomotopy.mk_surjective w
        refine ⟨.mk (g.toContinuousMap w), ?_⟩
        rw [hc] at hw ⊢
        have h := (Quotient.exact hw : Joined _ _).map g.toContinuousMap.continuous
        have h1 : g.toContinuousMap obj.one = B.one := by
          refine (g.isHom_mul default Fin.elim0).trans ?_
          exact congrArg (B.mulAct.act default) (Subsingleton.elim _ _)
        have h2 : ⇑g.toContinuousMap ∘ ![map.toContinuousMap a, w] =
            ![g.toContinuousMap (map.toContinuousMap a), g.toContinuousMap w] := by
          funext i; fin_cases i <;> rfl
        rw [g.isHom_mul, h2, h1] at h
        exact ZerothHomotopy.sound h.somePath⟩,
      by
        apply Continuous.subtype_mk
        exact continuous_induced_rng.2
          ((ContinuousMap.continuous_precomp map.toContinuousMap).comp continuous_induced_dom)⟩ :
      C(Hom obj B, {f : Hom F.obj B // f.InvertsPi0 (.mk F.gen)})).IsWeakHomotopyEquiv

end EInfinityRingSpace
