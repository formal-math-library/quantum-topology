import Canon.Lemmas.ComplementaryLemmas.OperadOverL.Algebras
import Canon.Lemmas.ComplementaryLemmas.OperadOverL.ZeroUniverse

/-!
# Families and powers over the zero space

Over the zero inner product space spectra are based spaces.
-/

universe v w

open CategoryTheory CoordinateFree OnePoint

noncomputable section

namespace ComplementaryLemmas.ZeroUniverse

open OperadOverL

attribute [local instance] subsingleton_zero subsingleton_univ

section Family

variable {T : Type w} [TopologicalSpace T] {n : ℕ}
  (ξ : C(T, LinearIsometrySpace (PiLp 2 fun _ : Fin n => Zero) Zero))
  {Z : Fin n → Type v} [∀ i, TopologicalSpace (Z i)] (z : ∀ i, Z i)
  {Z' : Type v} [TopologicalSpace Z'] (z' : Z')

/-- Over the zero space a map `T ⋉ (X₁ ∧ ⋯ ∧ Xₙ) → Y` is a function `T × X₁ × ⋯ × Xₙ → Y`, based in
each `Xᵢ` and continuous along compact Hausdorff spaces. -/
def family (F : T → (∀ i, Z i) → Z') (h₀ : ∀ t x i, x i = z i → F t x = z')
    (hF : ∀ (P : Type (max v w)) [TopologicalSpace P] [CompactSpace P] [T2Space P] (t : C(P, T))
      (x : C(P, ∀ i, Z i)), Continuous fun p => F (t p) (x p)) :
    SmashFamily ξ (fun i => (ofBased (Z i) (z i)).obj) (ofBased Z' z').obj where
  map t _ _ _ x := F t x
  map_base t _ _ _ x i hx := h₀ t x i hx
  map_structureMap _ _ _ _ _ _ _ _ _ _ _ _ _ := rfl
  continuous_map P _ _ _ t V _ _ x := continuous_thom
    (S := fun p => (IndexingSet.imageLevel (ξ (t p)) V).1ᗮ) (hF P t x) fun _ => rfl

theorem exists_eq_family
    (θ : SmashFamily ξ (fun i => (ofBased (Z i) (z i)).obj) (ofBased Z' z').obj) :
    ∃ F h₀ hF, θ = family ξ z z' F h₀ hF := by
  have h (t : T) : point.1 = (IndexingSet.imageLevel (ξ t) fun _ => point).1 :=
    congrArg Subtype.val (Subsingleton.elim _ _)
  refine ⟨fun t x => θ.map t (fun _ => point) point (h t) x,
    fun t x i hx => θ.map_base t _ _ _ x i hx, fun P _ _ _ t x => ?_,
    SmashFamily.ext fun t V W hW x => ?_⟩
  · have hc : Continuous fun p : P => (OnePoint.some ⟨(p, 0), zero_mem _⟩ :
        OnePoint {p : P × point.1 //
          (p.2 : Zero) ∈ (IndexingSet.imageLevel (ξ (t p.1)) fun _ => point).1ᗮ}) :=
      OnePoint.continuous_coe.comp ((continuous_id.prodMk continuous_const).subtype_mk _)
    refine ((θ.continuous_map P t (fun _ => point) point (fun p => (h _).ge) x).comp hc).congr
      fun p => ?_
    have h' (W) (hW) : (show Z' from θ.map (t p) (fun _ => point) W hW (x p)) =
        θ.map (t p) (fun _ => point) point (h _) (x p) := by
      obtain rfl : W = point := Subsingleton.elim _ _
      rfl
    exact h' _ rfl
  · obtain rfl : V = fun _ => point := funext fun _ => Subsingleton.elim _ _
    obtain rfl : W = point := Subsingleton.elim _ _
    rfl

end Family

variable {Y : Spectrum.{0, v} (IndexingSet.univ : IndexingSet Zero)}

/-- The free commutative monoid with zero on one generator. -/
abbrev Powers : Type := WithZero (Multiplicative ℕ)

/-- The discrete topology on the powers of one element. -/
abbrev powersTopology : TopologicalSpace Powers := ⊥

attribute [local instance] powersTopology

theorem discreteTopology_powers : DiscreteTopology Powers := ⟨rfl⟩

attribute [local instance] discreteTopology_powers

/-- The based map from the space with two points to the powers of `t` that takes the second one to
`t`. -/
def generator : ofBased Bool false ⟶ ofBased Powers 0 :=
  ofBasedMap ⟨fun x => bif x then ((Multiplicative.ofAdd 1 : Multiplicative ℕ) : Powers) else 0,
    continuous_of_discreteTopology⟩ rfl

end ComplementaryLemmas.ZeroUniverse
