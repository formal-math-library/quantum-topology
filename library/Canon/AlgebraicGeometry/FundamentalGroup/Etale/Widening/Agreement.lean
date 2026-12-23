import Canon.AlgebraicGeometry.FundamentalGroup.Etale

universe u

open CategoryTheory Topology

namespace TopCat.Cover

/-- Helper lemma: for a discrete space `I`, the product `A × I` is homeomorphic to the disjoint
union `Σ_{i : I} A` of copies of `A`, by a homeomorphism that keeps the point of `A`. -/
theorem exists_homeomorph_prod_sigma (A : Type*) [TopologicalSpace A] (I : Type*)
    [TopologicalSpace I] [DiscreteTopology I] :
    ∃ e : A × I ≃ₜ (Σ _ : I, A), ∀ a, (e a).2 = a.1 := by
  refine ⟨
    { toFun a := ⟨a.2, a.1⟩
      invFun s := (s.2, s.1)
      left_inv _ := rfl
      right_inv _ := rfl
      continuous_toFun := ?_
      continuous_invFun := continuous_sigma fun i => by fun_prop }, fun _ => rfl⟩
  refine continuous_iff_continuousAt.mpr fun a => ?_
  have hI : {b : A × I | b.2 = a.2} ∈ 𝓝 a :=
    ((isOpen_discrete {a.2}).preimage continuous_snd).mem_nhds rfl
  refine ((continuous_sigmaMk (i := a.2)).comp continuous_fst).continuousAt.congr ?_
  filter_upwards [hI] with b hb
  simp only [Function.comp_apply, hb]

/-- Helper lemma: a point `x` is evenly covered by a continuous map `p`, with its fibre as index
space, if and only if `x` lies in an open set `U` with a homeomorphism `p⁻¹U ≃ U × I` over `U`
for some discrete space `I` in the universe of `E`. -/
theorem isEvenlyCovered_iff_exists_homeomorph_prod {E : Type u} {B : Type*} [TopologicalSpace E]
    [TopologicalSpace B] {p : E → B} (hp : Continuous p) (x : B) :
    IsEvenlyCovered p x (p ⁻¹' {x}) ↔
      ∃ U : Set B, x ∈ U ∧ IsOpen U ∧ ∃ (I : Type u) (_ : TopologicalSpace I)
        (_ : DiscreteTopology I) (H : p ⁻¹' U ≃ₜ U × I), ∀ y, ((H y).1 : B) = p y := by
  constructor
  · intro h
    obtain ⟨hd, U, hxU, hU, -, H, hH⟩ := h
    exact ⟨U, hxU, hU, _, _, hd, H, hH⟩
  · rintro ⟨U, hxU, hU, I, _, hd, H, hH⟩
    exact IsEvenlyCovered.to_isEvenlyCovered_preimage
      ⟨hd, U, hxU, hU, hU.preimage hp, H, hH⟩

/-- An object `p : Y → X` of `Over X` is a cover, i.e. `p` is a covering map, if and only if `X`
can be covered by open sets `U` such that `p⁻¹U → U` is isomorphic over `U` to a disjoint union of
copies of `U`, written `U × I` with `I` a discrete space in the universe of `X`. This compares the
condition `IsCoveringMap Y.hom` that defines `TopCat.Cover X` with the standard definition.
Original citation: Poonen, Rational Points on Varieties, §3.5.9.1.
See more: Lenstra, Galois theory for schemes, Introduction; Nicolaescu, Lectures on the Geometry of
Manifolds, Definition 6.2.1; Powell, Algebraic Topology IV lecture notes. -/
theorem isCoveringMap_iff_exists_cover_homeomorph_prod {X : TopCat.{u}} (Y : Over X) :
    IsCoveringMap Y.hom ↔
      ∃ 𝒰 : Set (Set X), ⋃₀ 𝒰 = Set.univ ∧ ∀ U ∈ 𝒰, IsOpen U ∧
        ∃ (I : Type u) (_ : TopologicalSpace I) (_ : DiscreteTopology I)
          (H : Y.hom ⁻¹' U ≃ₜ U × I), ∀ y, ((H y).1 : X) = Y.hom y := by
  have hp : Continuous Y.hom := Y.hom.hom.continuous
  constructor
  · intro h
    refine ⟨{U | IsOpen U ∧ ∃ (I : Type u) (_ : TopologicalSpace I) (_ : DiscreteTopology I)
      (H : Y.hom ⁻¹' U ≃ₜ U × I), ∀ y, ((H y).1 : X) = Y.hom y}, ?_, fun U hU => hU⟩
    refine Set.eq_univ_of_forall fun x => ?_
    obtain ⟨U, hxU, hU, hI⟩ := (isEvenlyCovered_iff_exists_homeomorph_prod hp x).mp (h x)
    exact ⟨U, ⟨hU, hI⟩, hxU⟩
  · rintro ⟨𝒰, h𝒰, h⟩ x
    obtain ⟨U, hU𝒰, hxU⟩ := Set.mem_sUnion.mp (h𝒰.symm ▸ Set.mem_univ x)
    obtain ⟨hU, hI⟩ := h U hU𝒰
    exact (isEvenlyCovered_iff_exists_homeomorph_prod hp x).mpr ⟨U, hxU, hU, hI⟩

/-- An object `p : Y → X` of `Over X` is a cover, i.e. `p` is a covering map, if and only if `X`
can be covered by open sets `U` such that `p⁻¹U` is homeomorphic over `U` to the disjoint union
`Σ_{i : I} U` of copies of `U`, for some index type `I` in the universe of `X`, each copy mapping
by the identity to `U`. This compares the condition `IsCoveringMap Y.hom` that defines
`TopCat.Cover X` with the usual definition.
Original citation: Poonen, Rational Points on Varieties, §3.5.9.1.
See more: Lenstra, Galois theory for schemes, Introduction; Nicolaescu, Lectures on the Geometry of
Manifolds, Definition 6.2.1; Powell, Algebraic Topology IV lecture notes. -/
theorem isCoveringMap_iff_exists_cover_homeomorph_sigma {X : TopCat.{u}} (Y : Over X) :
    IsCoveringMap Y.hom ↔
      ∃ 𝒰 : Set (Set X), ⋃₀ 𝒰 = Set.univ ∧ ∀ U ∈ 𝒰, IsOpen U ∧
        ∃ (I : Type u) (H : Y.hom ⁻¹' U ≃ₜ (Σ _ : I, U)), ∀ y, ((H y).2 : X) = Y.hom y := by
  rw [isCoveringMap_iff_exists_cover_homeomorph_prod]
  constructor
  · rintro ⟨𝒰, h𝒰, h⟩
    refine ⟨𝒰, h𝒰, fun U hU => ⟨(h U hU).1, ?_⟩⟩
    obtain ⟨-, I, _, _, H, hH⟩ := h U hU
    obtain ⟨e, he⟩ := exists_homeomorph_prod_sigma U I
    exact ⟨I, H.trans e, fun y => by simp [he, hH]⟩
  · rintro ⟨𝒰, h𝒰, h⟩
    refine ⟨𝒰, h𝒰, fun U hU => ⟨(h U hU).1, ?_⟩⟩
    obtain ⟨-, I, H, hH⟩ := h U hU
    let _ : TopologicalSpace I := ⊥
    have : DiscreteTopology I := ⟨rfl⟩
    obtain ⟨e, he⟩ := exists_homeomorph_prod_sigma U I
    refine ⟨I, ⊥, ⟨rfl⟩, H.trans e.symm, fun y => ?_⟩
    have := he (e.symm (H y))
    rw [Homeomorph.apply_symm_apply] at this
    simp [← this, hH]

end TopCat.Cover
