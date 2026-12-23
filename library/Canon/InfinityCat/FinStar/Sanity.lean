import Canon.InfinityCat.FinStar
import Canon.Lemmas.InfinityCat.FinStarPointed
import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Tests for the category `Fin∗`

* The morphisms of `Fin∗` are the maps that keep the base point, composed as maps: a morphism
  from `⟨m⟩` to `⟨n⟩` is a function from `{1, …, m}` to `⟨n⟩`, so that there are `(n + 1) ^ m`
  of them, and not the `(n + 1) ^ (m + 1)` of all maps of sets.
* The object `⟨0⟩` is a zero object, two objects are isomorphic only if they are equal, and
  `Fin∗` maps fully faithfully to pointed sets with the finite pointed sets as essential image:
  it is a skeleton of the category of finite pointed sets.
* `Fin∗` is isomorphic, as a category, to the skeletal category of pointed finite sets whose
  nerve is the base `N(Fin_*)` of symmetric monoidal ∞-categories, and to Segal's category `Γ`
  of the sets `{0, …, m}` pointed at `0`; the isomorphisms carry the maps `ρ^i` to the maps
  `ρ^i` of the former and to the Segal morphisms of the latter.
* The map `ρ^i` sends `i` to `1` and the other elements to the base point; `ρ^1` of `⟨1⟩` is
  the identity; a morphism to `⟨n⟩` is determined by its composites with the `n` maps `ρ^i`,
  but `⟨2⟩` with `ρ^1` and `ρ^2` is not a product of two copies of `⟨1⟩`: no morphism from
  `⟨1⟩` to `⟨2⟩` has the identity as both composites.
-/

namespace InfinityCat

namespace FinStarSanity

universe u

open CategoryTheory Simplicial Limits

/-- The object `⟨n⟩` of `Fin∗`. -/
abbrev ofNat (n : ℕ) : FinStar := n

/-! ### Morphisms are the maps that keep the base point -/

/-- A morphism of `Fin∗` sends the base point to the base point. -/
theorem hom_toFun_none {m n : ℕ} (f : ofNat m ⟶ ofNat n) : f.hom.toFun none = none :=
  f.hom.map_point

/-- Composition in `Fin∗` is composition of maps. -/
theorem comp_hom_toFun {m n l : ℕ} (f : ofNat m ⟶ ofNat n) (g : ofNat n ⟶ ofNat l)
    (x : Option (Fin m)) : (f ≫ g).hom.toFun x = g.hom.toFun (f.hom.toFun x) :=
  rfl

/-- The identity of `⟨n⟩` is the identity map. -/
theorem id_hom_toFun (n : ℕ) (x : Option (Fin n)) :
    (𝟙 (ofNat n) : ofNat n ⟶ ofNat n).hom.toFun x = x :=
  rfl

/-- Every function from `{1, …, m}` to `⟨n⟩` is the restriction of exactly one morphism from
`⟨m⟩` to `⟨n⟩`. -/
theorem existsUnique_hom_toFun_some (m n : ℕ) (α : Fin m → Option (Fin n)) :
    ∃! f : ofNat m ⟶ ofNat n, ∀ i, f.hom.toFun (some i) = α i :=
  ⟨(FinStar.homEquiv m n).symm α, fun _ => rfl, fun _ hf => FinStar.hom_ext hf⟩

/-- There are `(n + 1) ^ m` morphisms from `⟨m⟩` to `⟨n⟩`: each of the `m` elements other than
the base point may go to any of the `n + 1` elements of `⟨n⟩`. -/
theorem card_hom (m n : ℕ) : Nat.card (ofNat m ⟶ ofNat n) = (n + 1) ^ m := by
  rw [Nat.card_congr (FinStar.homEquiv m n), Nat.card_fun, Nat.card_fin,
    Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_fin]

/-- The object `⟨0⟩` is a zero object of `Fin∗`. -/
theorem isZero_zero : IsZero (ofNat 0) := by
  refine ⟨fun n => ⟨⟨⟨(FinStar.homEquiv 0 n).symm fun i => i.elim0⟩, fun f => ?_⟩⟩,
    fun n => ⟨⟨⟨(FinStar.homEquiv n 0).symm fun _ => none⟩, fun f => ?_⟩⟩⟩
  · exact FinStar.hom_ext fun i => i.elim0
  · refine FinStar.hom_ext fun i => ?_
    cases h : f.hom.toFun (some i) with
    | none => rfl
    | some j => exact j.elim0

/-- Two objects of `Fin∗` are isomorphic only if they are equal. -/
theorem nonempty_iso_iff (m n : ℕ) : Nonempty (ofNat m ≅ ofNat n) ↔ m = n := by
  constructor
  · rintro ⟨e⟩
    have h1 : ∀ x, e.inv.hom.toFun (e.hom.hom.toFun x) = x := fun x =>
      congrArg (fun f : ofNat m ⟶ ofNat m => f.hom.toFun x) e.hom_inv_id
    have h2 : ∀ x, e.hom.hom.toFun (e.inv.hom.toFun x) = x := fun x =>
      congrArg (fun f : ofNat n ⟶ ofNat n => f.hom.toFun x) e.inv_hom_id
    have h := Fintype.card_congr (⟨e.hom.hom.toFun, e.inv.hom.toFun, h1, h2⟩ :
      Option (Fin m) ≃ Option (Fin n))
    rw [Fintype.card_option, Fintype.card_option, Fintype.card_fin, Fintype.card_fin] at h
    exact Nat.succ_injective h
  · rintro rfl
    exact ⟨Iso.refl _⟩

/-- `Fin∗` is a skeleton of the category of finite pointed sets: it has a fully faithful functor
to pointed sets whose essential image consists of the finite ones, and isomorphic objects of
`Fin∗` are equal. -/
theorem exists_fullyFaithful_forall_finite_iff :
    ∃ F : FinStar ⥤ Pointed.{0}, Nonempty F.FullyFaithful ∧
      ∀ X : Pointed.{0}, Finite X ↔ ∃ n : ℕ, Nonempty (F.obj (ofNat n) ≅ X) := by
  classical
  refine ⟨inducedFunctor _, ⟨fullyFaithfulInducedFunctor _⟩, fun X => ⟨fun hX => ?_, ?_⟩⟩
  · have : Nonempty X := ⟨X.point⟩
    obtain ⟨c, hc⟩ : ∃ c, Nat.card X = c + 1 :=
      Nat.exists_eq_succ_of_ne_zero (Nat.card_pos (α := X)).ne'
    have e₀ : X ≃ Fin (c + 1) :=
      (Nat.equivFinOfCardPos (by rw [hc]; exact Nat.succ_ne_zero c)).trans (finCongr hc)
    let e : X ≃ Option (Fin c) :=
      (e₀.trans (Equiv.swap (e₀ X.point) 0)).trans (finSuccEquiv c)
    have he : e X.point = none := by simp [e]
    exact ⟨c, ⟨(Pointed.Iso.mk e he).symm⟩⟩
  · rintro ⟨n, ⟨e⟩⟩
    have h₁ := congrArg Pointed.Hom.toFun e.hom_inv_id
    have h₂ := congrArg Pointed.Hom.toFun e.inv_hom_id
    exact Finite.of_equiv (Option (Fin n))
      ⟨e.hom.toFun, e.inv.toFun, congrFun h₁, congrFun h₂⟩

/-! ### The other descriptions of pointed finite sets -/

/-- `Fin∗` is the skeletal category of pointed finite sets whose nerve is the base `N(Fin_*)` of
symmetric monoidal ∞-categories, `InfinityCat.NFin`: the functor `FinStar.toFinPtd` from `Fin∗`
to that category has an inverse functor, so that its nerve is an isomorphism from the nerve of
`Fin∗` to `N(Fin_*)`, and it sends the morphism `ρ^i` to the pointed map `ρ^i`. -/
theorem isIso_nerveMap_toFinPtd :
    FinStar.toFinPtd.{u} ⋙ FinStar.ofFinPtd.{u} = 𝟭 FinStar ∧
      FinStar.ofFinPtd.{u} ⋙ FinStar.toFinPtd.{u} = 𝟭 FinPtd.{u} ∧
      IsIso (nerveMap FinStar.toFinPtd.{0} : nerve FinStar ⟶ NFin.{0}) ∧
      ∀ (n : ℕ) (i : Fin n), FinStar.toFinPtd.{u}.map (FinStar.rho n i) = FinPtd.rho.{u} n i :=
  ⟨FinStar.toFinPtd_comp_ofFinPtd, FinStar.ofFinPtd_comp_toFinPtd,
    FinStar.isIso_nerveMap_toFinPtd, FinStar.toFinPtd_map_rho⟩

/-- `Fin∗` is Segal's category `Γ` of the sets `⟨m⟩ = {0, …, m}` pointed at `0`: the functor from
`Fin∗` to `Γ` that sends `{∗, 1, …, n}` to `{0, 1, …, n}` has an inverse functor, and it sends
the morphism `ρ^i` to the Segal morphism `γ_i`. -/
theorem toGamma_comp_ofGamma_eq_id :
    (FinStar.toFinPtd.{u} ⋙ FinPtd.toGamma.{u}) ⋙ (FinPtd.ofGamma.{u} ⋙ FinStar.ofFinPtd.{u}) =
        𝟭 FinStar ∧
      (FinPtd.ofGamma.{u} ⋙ FinStar.ofFinPtd.{u}) ⋙ (FinStar.toFinPtd.{u} ⋙ FinPtd.toGamma.{u}) =
        𝟭 HigherCat.SegalGamma ∧
      ∀ (n : ℕ) (i : Fin n),
        (FinStar.toFinPtd.{u} ⋙ FinPtd.toGamma.{u}).map (FinStar.rho n i) =
          HigherCat.SegalGamma.segalMorphism n i := by
  refine ⟨?_, ?_, FinStar.toGamma_map_toFinPtd_map_rho.{u}⟩
  · calc (FinStar.toFinPtd.{u} ⋙ FinPtd.toGamma.{u}) ⋙
          (FinPtd.ofGamma.{u} ⋙ FinStar.ofFinPtd.{u})
        = FinStar.toFinPtd.{u} ⋙ (FinPtd.toGamma.{u} ⋙ FinPtd.ofGamma.{u}) ⋙
            FinStar.ofFinPtd.{u} := rfl
      _ = FinStar.toFinPtd.{u} ⋙ 𝟭 FinPtd.{u} ⋙ FinStar.ofFinPtd.{u} := by
          rw [FinPtd.toGamma_comp_ofGamma.{u}]
      _ = 𝟭 FinStar := FinStar.toFinPtd_comp_ofFinPtd.{u}
  · calc (FinPtd.ofGamma.{u} ⋙ FinStar.ofFinPtd.{u}) ⋙
          (FinStar.toFinPtd.{u} ⋙ FinPtd.toGamma.{u})
        = FinPtd.ofGamma.{u} ⋙ (FinStar.ofFinPtd.{u} ⋙ FinStar.toFinPtd.{u}) ⋙
            FinPtd.toGamma.{u} := rfl
      _ = FinPtd.ofGamma.{u} ⋙ 𝟭 FinPtd.{u} ⋙ FinPtd.toGamma.{u} := by
          rw [FinStar.ofFinPtd_comp_toFinPtd.{u}]
      _ = 𝟭 HigherCat.SegalGamma := FinPtd.ofGamma_comp_toGamma.{u}

/-! ### The morphisms `ρ^i` -/

/-- The morphism `ρ^i` sends the element `i` to the element `1` of `⟨1⟩`. -/
theorem rho_hom_toFun_some_self (n : ℕ) (i : Fin n) :
    (FinStar.rho n i).hom.toFun (some i) = some 0 :=
  (FinStar.rho_hom_toFun_some n i i).trans (if_pos rfl)

/-- The morphism `ρ^i` sends every element other than `i` to the base point. -/
theorem rho_hom_toFun_some_of_ne (n : ℕ) {i j : Fin n} (h : j ≠ i) :
    (FinStar.rho n i).hom.toFun (some j) = none :=
  (FinStar.rho_hom_toFun_some n i j).trans (if_neg h)

/-- The morphism `ρ^1` of `⟨1⟩` is the identity. -/
theorem rho_one_zero : FinStar.rho 1 0 = 𝟙 (ofNat 1) :=
  FinStar.hom_ext fun j => by
    obtain rfl : j = 0 := Subsingleton.elim _ _
    exact rho_hom_toFun_some_self 1 0

/-- The `n` morphisms `ρ^i` of `⟨n⟩` are different from each other. -/
theorem rho_injective (n : ℕ) : Function.Injective (FinStar.rho n) := by
  intro i j h
  by_contra hij
  have h1 := congrArg (fun f : ofNat n ⟶ ofNat 1 => f.hom.toFun (some i)) h
  exact absurd ((rho_hom_toFun_some_self n i).symm.trans
    (h1.trans (rho_hom_toFun_some_of_ne n hij))) (by simp)

/-- A morphism to `⟨n⟩` is determined by its composites with the `n` morphisms `ρ^i`. -/
theorem eq_of_comp_rho_eq {m n : ℕ} {f g : ofNat m ⟶ ofNat n}
    (h : ∀ i, f ≫ FinStar.rho n i = g ≫ FinStar.rho n i) : f = g := by
  refine FinStar.hom_ext fun x => ?_
  have key : ∀ (u : ofNat m ⟶ ofNat n) (i : Fin n),
      u.hom.toFun (some x) = some i ↔ (u ≫ FinStar.rho n i).hom.toFun (some x) = some 0 := by
    intro u i
    change _ ↔ (FinStar.rho n i).hom.toFun (u.hom.toFun (some x)) = some 0
    cases hu : u.hom.toFun (some x) with
    | none => exact ⟨fun h => absurd h (by simp), fun h => absurd h (by simp [FinStar.rho])⟩
    | some j =>
      rw [FinStar.rho_hom_toFun_some]
      by_cases hj : j = i
      · simp [hj]
      · simp [hj]
  cases hf : f.hom.toFun (some x) with
  | none =>
    cases hg : g.hom.toFun (some x) with
    | none => rfl
    | some j =>
      have := ((key f j).2 ((congrArg (fun u : ofNat m ⟶ ofNat 1 => u.hom.toFun (some x))
        (h j)).trans ((key g j).1 hg)))
      rw [hf] at this
      exact absurd this (by simp)
  | some i =>
    exact ((key g i).2 ((congrArg (fun u : ofNat m ⟶ ofNat 1 => u.hom.toFun (some x))
      (h i)).symm.trans ((key f i).1 hf))).symm

/-- The object `⟨2⟩` with the morphisms `ρ^1` and `ρ^2` is not a product of two copies of
`⟨1⟩` in `Fin∗`: no morphism from `⟨1⟩` to `⟨2⟩` has the identity of `⟨1⟩` as both of its
composites with `ρ^1` and `ρ^2`. -/
theorem not_exists_comp_rho_eq_id :
    ¬ ∃ f : ofNat 1 ⟶ ofNat 2, f ≫ FinStar.rho 2 0 = 𝟙 (ofNat 1) ∧
      f ≫ FinStar.rho 2 1 = 𝟙 (ofNat 1) := by
  rintro ⟨f, h0, h1⟩
  have e0 : (FinStar.rho 2 0).hom.toFun (f.hom.toFun (some 0)) = some 0 :=
    congrArg (fun u : ofNat 1 ⟶ ofNat 1 => u.hom.toFun (some 0)) h0
  have e1 : (FinStar.rho 2 1).hom.toFun (f.hom.toFun (some 0)) = some 0 :=
    congrArg (fun u : ofNat 1 ⟶ ofNat 1 => u.hom.toFun (some 0)) h1
  cases hf : f.hom.toFun (some 0) with
  | none =>
    rw [hf] at e0
    exact absurd e0 (by simp [FinStar.rho])
  | some j =>
    rw [hf, FinStar.rho_hom_toFun_some] at e0 e1
    by_cases hj : j = 0
    · rw [if_neg (by rw [hj]; decide)] at e1
      exact absurd e1 (by simp)
    · rw [if_neg hj] at e0
      exact absurd e0 (by simp)

end FinStarSanity

end InfinityCat
