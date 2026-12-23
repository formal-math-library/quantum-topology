import Canon.InfinityCat.FinPointed
import Canon.Lemmas.InfinityCat.GammaFinPointed
import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import Mathlib.CategoryTheory.Category.Pointed
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Tests for the nerve of the category of pointed finite sets

The skeletal category of pointed finite sets embeds fully faithfully into Mathlib's category of
pointed types, with essential image the finite pointed types, and its nerve has the natural
numbers as vertices and pointed maps as edges.  In terms of the nerve: its edges between two
vertices are the base-point preserving maps (`edge_toPointed_bijective`), three edges bound a
`2`-simplex exactly when the third is the composite of the first two
(`nonempty_compStruct_iff`), and every finite pointed type is isomorphic to the pointed set of
a vertex (`exists_pt_iso_of_finite`).  The nerve is the same simplicial set as the nerve of
Segal's category `Γ` of the pointed sets `{0, …, m}`, the other description of pointed finite
sets in the library (`exists_nerve_segalGamma_iso`).
-/

namespace InfinityCat

namespace FinPointedSanity

universe w

open CategoryTheory Simplicial

/-- The functor from the skeletal category of pointed finite sets to Mathlib's category of
pointed types: `{*, 1, …, n}` goes to `Option (Fin n)` pointed by `none`, and a morphism goes to
the map that it induces, which preserves `none`. -/
def toPointed : FinPtd.{w} ⥤ Pointed.{0} where
  obj n := Pointed.of (none : Option (Fin n.card))
  map f := ⟨fun x => x.bind f, rfl⟩
  map_id n := by
    apply Pointed.Hom.ext
    funext x
    cases x <;> rfl
  map_comp f g := by
    apply Pointed.Hom.ext
    funext x
    cases x <;> rfl

/-- Every base-point preserving map from `{*, 1, …, m}` to `{*, 1, …, n}` comes from exactly one
morphism of the skeletal category. -/
theorem toPointed_map_bijective (m n : FinPtd.{w}) :
    Function.Bijective (toPointed.map : (m ⟶ n) → (toPointed.obj m ⟶ toPointed.obj n)) := by
  constructor
  · intro f g h
    funext i
    exact congr_fun (congr_arg Pointed.Hom.toFun h) (some i)
  · intro g
    refine ⟨fun i => g.toFun (some i), ?_⟩
    apply Pointed.Hom.ext
    funext x
    cases x
    · exact g.map_point.symm
    · rfl

/-- The identity morphism is the identity map. -/
theorem toPointed_map_id_apply (n : FinPtd.{w}) (x : Option (Fin n.card)) :
    (toPointed.map (𝟙 n)).toFun x = x := by
  cases x <;> rfl

/-- Composition of morphisms is composition of maps, in diagrammatic order. -/
theorem toPointed_map_comp_apply {l m n : FinPtd.{w}} (f : l ⟶ m) (g : m ⟶ n)
    (x : Option (Fin l.card)) :
    (toPointed.map (f ≫ g)).toFun x = (toPointed.map g).toFun ((toPointed.map f).toFun x) := by
  cases x <;> rfl

/-- Every finite pointed type is isomorphic, as a pointed type, to one of the sets
`{*, 1, …, n}`. -/
theorem exists_iso_of_finite (X : Pointed.{0}) [Finite X] :
    ∃ n : ℕ, Nonempty (X ≅ toPointed.obj (FinPtd.of.{w} n)) := by
  classical
  have := Fintype.ofFinite X
  obtain ⟨e⟩ : Nonempty ({x : X // x ≠ X.point} ≃ Fin (Fintype.card {x : X // x ≠ X.point})) :=
    ⟨Fintype.equivFin _⟩
  refine ⟨Fintype.card {x : X // x ≠ X.point},
    ⟨Pointed.Iso.mk ((Equiv.optionSubtypeNe X.point).symm.trans (Equiv.optionCongr e)) ?_⟩⟩
  change Option.map e ((Equiv.optionSubtypeNe X.point).symm X.point) = none
  rw [Equiv.optionSubtypeNe_symm_self]
  rfl

/-- There are `(n + 1) ^ m` morphisms from `{*, 1, …, m}` to `{*, 1, …, n}`. -/
theorem card_hom (m n : ℕ) : Nat.card (FinPtd.of.{w} m ⟶ FinPtd.of n) = (n + 1) ^ m := by
  change Nat.card (Fin m → Option (Fin n)) = (n + 1) ^ m
  simp

/-- The pointed set `{*}` is initial: there is exactly one morphism out of it to any object. -/
theorem unique_hom_from_zero (n : FinPtd.{w}) (f g : FinPtd.of.{w} 0 ⟶ n) : f = g := by
  funext i
  exact i.elim0

/-- The pointed set `{*}` is final: there is exactly one morphism into it from any object. -/
theorem unique_hom_to_zero (n : FinPtd.{w}) (f g : n ⟶ FinPtd.of.{w} 0) : f = g := by
  funext i
  cases hf : f i with
  | none =>
    cases hg : g i with
    | none => rfl
    | some b => exact b.elim0
  | some a => exact a.elim0

/-- The vertices of the nerve are the pointed sets `{*, 1, …, n}`, one for each natural number
`n`. -/
theorem pt_bijective : Function.Bijective (NFin.pt.{w}) := by
  constructor
  · intro m n h
    have := congr_arg nerveEquiv h
    simpa [NFin.pt] using congr_arg ULift.down this
  · intro x
    refine ⟨(nerveEquiv x).down, ?_⟩
    exact nerveEquiv.symm_apply_apply x

/-- The edges of the nerve from `{*, 1, …, m}` to `{*, 1, …, n}` are the morphisms of the
category of pointed finite sets: there are `(n + 1) ^ m` of them. -/
theorem card_edge (m n : ℕ) : Nat.card (SSet.Edge (NFin.pt.{w} m) (NFin.pt n)) = (n + 1) ^ m := by
  rw [← card_hom.{w} m n]
  exact Nat.card_congr nerve.homEquiv

/-- The nerve of the category of pointed finite sets is a quasicategory. -/
theorem quasicategory : SSet.Quasicategory NFin.{w} :=
  inferInstanceAs (SSet.Quasicategory (nerve FinPtd.{w}))

/-- The edges of the nerve from `{*, 1, …, m}` to `{*, 1, …, n}` are the base-point preserving
maps from `Option (Fin m)` to `Option (Fin n)`, the morphisms of Mathlib's category of pointed
types. -/
theorem edge_toPointed_bijective (m n : ℕ) :
    Function.Bijective fun e : SSet.Edge (NFin.pt.{w} m) (NFin.pt n) =>
      toPointed.map (nerve.homEquiv e) :=
  (toPointed_map_bijective (FinPtd.of.{w} m) (FinPtd.of n)).comp nerve.homEquiv.bijective

/-- Three edges of the nerve bound a `2`-simplex exactly when the third one is the composite of
the first two as maps of pointed types. -/
theorem nonempty_compStruct_iff {l m n : ℕ} (e₀₁ : SSet.Edge (NFin.pt.{w} l) (NFin.pt m))
    (e₁₂ : SSet.Edge (NFin.pt.{w} m) (NFin.pt n)) (e₀₂ : SSet.Edge (NFin.pt.{w} l) (NFin.pt n)) :
    Nonempty (SSet.Edge.CompStruct e₀₁ e₁₂ e₀₂) ↔
      ∀ x, (toPointed.map (nerve.homEquiv e₀₂)).toFun x =
        (toPointed.map (nerve.homEquiv e₁₂)).toFun
          ((toPointed.map (nerve.homEquiv e₀₁)).toFun x) := by
  have key : Nonempty (SSet.Edge.CompStruct e₀₁ e₁₂ e₀₂) ↔
      nerve.homEquiv e₀₁ ≫ nerve.homEquiv e₁₂ = nerve.homEquiv e₀₂ := by
    refine ⟨fun ⟨h⟩ => nerve.homEquiv_comp h, ?_⟩
    obtain ⟨f, rfl⟩ := nerve.edgeMk_surjective e₀₁
    obtain ⟨g, rfl⟩ := nerve.edgeMk_surjective e₁₂
    obtain ⟨h, rfl⟩ := nerve.edgeMk_surjective e₀₂
    intro hfg
    refine (nerve.nonempty_compStruct_iff f g h).2 ?_
    rw [← nerve.homEquiv_edgeMk f, ← nerve.homEquiv_edgeMk g, ← nerve.homEquiv_edgeMk h]
    exact hfg
  rw [key]
  constructor
  · intro h x
    rw [← h]
    exact toPointed_map_comp_apply _ _ x
  · intro hx
    refine (toPointed_map_bijective _ _).1 (Pointed.Hom.ext (funext fun x => ?_))
    rw [hx x]
    exact toPointed_map_comp_apply _ _ x

/-- Every finite pointed type is isomorphic, as a pointed type, to the pointed set of a vertex of
the nerve. -/
theorem exists_pt_iso_of_finite (X : Pointed.{0}) [Finite X] :
    ∃ n : ℕ, Nonempty (X ≅ toPointed.obj (nerveEquiv (NFin.pt.{w} n))) :=
  exists_iso_of_finite.{w} X

/-- The maps `ρⁱ` of the source: for every point `i` of `{1, …, n}` there is exactly one edge of
the nerve from `{*, 1, …, n}` to `{*, 1}` whose map sends `i` to `1` and every other point to the
base point. -/
theorem existsUnique_edge_rho (n : ℕ) (i : Fin n) :
    ∃! e : SSet.Edge (NFin.pt.{w} n) (NFin.pt 1), ∀ j : Fin n,
      (toPointed.map (nerve.homEquiv e : FinPtd.of.{w} n ⟶ FinPtd.of 1)).toFun (some j)
        = if j = i then some (0 : Fin 1) else none := by
  let ρ : FinPtd.of.{w} n ⟶ FinPtd.of 1 := fun j => if j = i then some (0 : Fin 1) else none
  have key : (nerve.homEquiv (nerve.homEquiv.symm ρ : SSet.Edge (NFin.pt.{w} n) (NFin.pt 1))
      : FinPtd.of.{w} n ⟶ FinPtd.of 1) = ρ :=
    (nerve.homEquiv (x := nerveEquiv.symm (FinPtd.of.{w} n))
      (y := nerveEquiv.symm (FinPtd.of.{w} 1))).apply_symm_apply ρ
  refine ⟨nerve.homEquiv.symm ρ, fun j => ?_, fun e he => ?_⟩
  · exact congrArg (fun f : FinPtd.of.{w} n ⟶ FinPtd.of 1 => (toPointed.map f).toFun (some j)) key
  · have h : (nerve.homEquiv e : FinPtd.of.{w} n ⟶ FinPtd.of 1) = ρ := funext fun j => he j
    exact nerve.homEquiv.injective (h.trans key.symm)

/-- The vertices `{*}` and `{*, 1}` of the nerve are not equivalent: no edge from `{*, 1}` to
`{*}` followed by an edge back composes to the degenerate edge at `{*, 1}`, since the composite
sends the point `1` to the base point. -/
theorem not_nonempty_compStruct_id (e₀₁ : SSet.Edge (NFin.pt.{w} 1) (NFin.pt 0))
    (e₁₂ : SSet.Edge (NFin.pt.{w} 0) (NFin.pt 1)) :
    ¬ Nonempty (SSet.Edge.CompStruct e₀₁ e₁₂ (SSet.Edge.id (NFin.pt 1))) := by
  rintro ⟨h⟩
  have h1 : (nerve.homEquiv e₀₁ : FinPtd.of.{w} 1 ⟶ FinPtd.of 0) ≫ nerve.homEquiv e₁₂
      = 𝟙 (FinPtd.of.{w} 1) := (nerve.homEquiv_comp h).trans (nerve.homEquiv_id _)
  have h2 := congrFun h1 (0 : Fin 1)
  have h3 : ((nerve.homEquiv e₀₁ : FinPtd.of.{w} 1 ⟶ FinPtd.of 0) ≫ nerve.homEquiv e₁₂)
      (0 : Fin 1) = none := by
    change ((nerve.homEquiv e₀₁ : FinPtd.of.{w} 1 ⟶ FinPtd.of 0) (0 : Fin 1)).bind _ = none
    cases h4 : (nerve.homEquiv e₀₁ : FinPtd.of.{w} 1 ⟶ FinPtd.of 0) (0 : Fin 1) with
    | none => rfl
    | some b => exact b.elim0
  rw [h3] at h2
  exact absurd h2 (by simp [CategoryStruct.id])

/-- The vertex `{*}` is a zero object of the nerve: every vertex has exactly one edge from it
and exactly one edge to it. -/
theorem card_edge_zero (n : ℕ) :
    Nat.card (SSet.Edge (NFin.pt.{w} 0) (NFin.pt n)) = 1 ∧
      Nat.card (SSet.Edge (NFin.pt.{w} n) (NFin.pt 0)) = 1 := by
  rw [card_edge, card_edge]
  simp

/-- The nerve of Segal's category `Γ` of the pointed sets `⟨m⟩ = {0, …, m}`, the category
`HigherCat.SegalGamma` over which symmetric monoidal fold Segal spaces are defined, is
isomorphic to the nerve of the category of pointed finite sets, by the nerve of the functor
`FinPtd.ofGamma`, which sends the vertex `⟨m⟩` to the vertex `{*, 1, …, m}`: the two
descriptions of pointed finite sets in the library give the same simplicial set. -/
theorem exists_nerve_segalGamma_iso :
    ∃ e : nerve HigherCat.SegalGamma ≅ NFin.{0},
      e.hom = nerveMap FinPtd.ofGamma.{0} ∧
        ∀ m : HigherCat.SegalGamma, e.hom.app (Opposite.op ⦋0⦌) (nerveEquiv.symm m) = NFin.pt m :=
  ⟨@asIso _ _ _ _ (nerveMap FinPtd.ofGamma.{0}) FinPtd.isIso_nerveMap_ofGamma, rfl,
    fun _ => rfl⟩

end FinPointedSanity

end InfinityCat
