import Canon.Bordism.Higher.Postcompose
import Canon.Lemmas.Bordism.Higher.StrSimplexPart

/-!
# Tuples of disjoint structured bordisms as bordisms with colours

A tuple of `m` pairwise disjoint bordisms with an `(X, E)`-structure is one bordism whose points
carry one of `m` colours: a bordism with a structure in the bundle pulled back to `X × Fin m`.

## Main results

* `AdditionalLemmas.StrSegal.colourIso`: the value at `⟨m⟩` of the `Γ`-object of structured bordisms is
  the space of bordisms structured in the bundle over `X × Fin m`.
-/

open CategoryTheory Bundle HigherBord

namespace AdditionalLemmas.StrSegal

variable {X : Type} [TopologicalSpace X] {F : Type} {E : X → Type} {n d m l : ℕ} {k : Fin d → ℕ}

/-- The bundle pulled back to the product with the set of `m` colours. -/
abbrev colouredBundle (E : X → Type) (m : ℕ) : X × Fin m → Type :=
  (ContinuousMap.fst : C(X × Fin m, X)) *ᵖ E

instance [∀ x, AddCommGroup (E x)] (x : X × Fin m) : AddCommGroup (colouredBundle E m x) :=
  inferInstanceAs (AddCommGroup (E x.1))

/-- A point of the graph of a bordism with colours, with its colour forgotten. -/
def dropColour (z : GraphInf F (colouredBundle E m) d l) : GraphInf F E d l :=
  (z.1, Pullback.lift _ z.2)

/-- A point of the graph of a bordism, with the colour `β`. -/
def addColour (β : Fin m) (z : GraphInf F E d l) : GraphInf F (colouredBundle E m) d l :=
  (z.1, ⟨(z.2.proj, β), z.2.2⟩)

variable [NormedAddCommGroup F] [NormedSpace ℝ F] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle F E] [VectorBundle ℝ F E]

/-- The union of the entries of a tuple, each with its colour. -/
def unite (p : StableStrTuple F E n d m k l) : StableStrSimplex F (colouredBundle E m) n d k l :=
  ⟨(p.1.1, {z | dropColour z ∈ p.1.2 z.2.proj.2}), by
    obtain ⟨⟨r, h⟩, hd⟩ := p.2
    choose σ hI hG using h
    have hΦ (β : Fin m) : IsFibrewiseIso fun q : ExtSimplex l × TotalSpace F E =>
        (⟨(q.2.proj, β), q.2.2⟩ : TotalSpace F (colouredBundle E m)) := by
      have hc : Continuous fun q : ExtSimplex l × TotalSpace F E => (q.2.proj, β) :=
        ((FiberBundle.continuous_proj F E).comp continuous_snd).prodMk continuous_const
      exact ⟨(inducing_pullbackTotalSpaceEmbedding F E _).continuous_iff.2
        (hc.prodMk continuous_snd), fun _ x => (x, β), fun _ x => .refl ℝ (E x),
        continuous_snd.prodMk continuous_const, fun _ => rfl⟩
    choose τ hτI hτM hτG using fun β => (σ β).exists_postcomp (hΦ β)
    obtain ⟨ρ, hρI, hρG⟩ := StrSimplex.exists_iUnion_graphInf p.1.1 τ
      (fun β => (hτI β).trans (hI β)) fun β γ hβγ => by
        have := hd hβγ
        simp only [Function.onFun, ← hG, GraphInf.support, StrSimplex.image_graphInf] at this
        simpa only [Function.onFun, hτM] using this.of_image
    refine ⟨r, ρ, hρI, hρG.trans (Set.ext fun z => ?_)⟩
    simp only [hτG, hG, Set.mem_iUnion, Set.mem_image]
    constructor
    · rintro ⟨β, y, hy, rfl⟩
      exact hy
    · exact fun hz => ⟨_, _, hz, rfl⟩⟩

/-- The tuple of the parts of a bordism with the several colours. -/
def parts (q : StableStrSimplex F (colouredBundle E m) n d k l) : StableStrTuple F E n d m k l :=
  ⟨(q.1.1, fun β => {z | addColour β z ∈ q.1.2}), by
    obtain ⟨r, σ, hI, hG⟩ := q.2
    refine ⟨⟨r, fun β => ?_⟩, fun β γ hβγ => Set.disjoint_left.2 ?_⟩
    · obtain ⟨τ, hτI, hτG⟩ := σ.exists_labelPart (U := {x | x.2 = β})
        ((isClopen_discrete {β}).preimage continuous_snd)
      obtain ⟨ρ, hρI, -, hρG⟩ := τ.exists_postcomp (F' := F) (E' := E)
        (Φ := fun q => Pullback.lift _ q.2)
        ⟨(Pullback.continuous_lift F E _).comp continuous_snd, fun _ x => x.1,
          fun _ x => .refl ℝ (E x.1), continuous_fst.comp continuous_snd, fun _ => rfl⟩
      refine ⟨ρ, hρI.trans (hτI.trans hI), hρG.trans (Set.ext fun z => ?_)⟩
      rw [hτG, hG]
      constructor
      · rintro ⟨⟨y, ⟨x, c⟩, v⟩, ⟨hy, rfl⟩, rfl⟩
        exact hy
      · exact fun hz => ⟨_, ⟨hz, rfl⟩, rfl⟩
    · rintro _ ⟨z, hz, rfl⟩ ⟨y, hy, hyz⟩
      obtain ⟨u, hu⟩ := hG.ge hz
      obtain ⟨v, hv⟩ := hG.ge hy
      have huv : u.1.1 = v.1.1 := Total.toInf_injective <|
        (congrArg (·.1.1) hu).trans (hyz.symm.trans (congrArg (·.1.1) hv).symm)
      have hb : σ.base ⟨u.1.1, u.2.1⟩ = σ.base ⟨v.1.1, v.2.1⟩ := congrArg σ.base (Subtype.ext huv)
      exact hβγ <| (congrArg (·.2.proj.2) hu).symm.trans <|
        (congrArg Prod.snd hb).trans (congrArg (·.2.proj.2) hv)⟩

/-- A tuple of `m` pairwise disjoint structured bordisms is one structured bordism with `m`
colours. -/
def colourEquiv :
    StableStrTuple F E n d m k l ≃ StableStrSimplex F (colouredBundle E m) n d k l where
  toFun := unite
  invFun := parts
  left_inv _ := rfl
  right_inv _ := rfl

variable (F E) in
/-- The value at `⟨m⟩` of the `Γ`-object of structured bordisms is the space of bordisms structured
in the bundle over the product with the set of `m` colours. -/
noncomputable def colourIso (n d m : ℕ) :
    (PBordStrGamma F E n d).obj m ≅ PBordStr F (colouredBundle E m) n d :=
  NatIso.ofComponents (fun _ => NatIso.ofComponents (fun _ => Equiv.toIso colourEquiv)
    fun _ => rfl) fun _ => rfl

end AdditionalLemmas.StrSegal
