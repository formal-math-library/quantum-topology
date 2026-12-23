import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate
import Mathlib.CategoryTheory.Functor.FullyFaithful
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Units with the universal property, and bent counits

A 2-morphism `𝟙 b ⟶ f ≫ g` out of which every 2-morphism `𝟙 b ⟶ f ≫ k` factors once is the unit
of an adjunction as soon as `f` has some right adjoint.  Hence the counit of an adjunction,
carried along two bendings which agree on a family of endomorphisms, is again a unit.  In
two-dimensional bordisms this says that a saddle, the counit of a cap, bent by a quarter turn is a
unit for a maximum.

## Main results

* `CategoryTheory.Bicategory.Adjunction.comp_whiskerLeft_unit_bijective`
* `CategoryTheory.Bicategory.Adjunction.exists_unit_eq_of_bijective`
* `CategoryTheory.Bicategory.Adjunction.exists_unit_eq_of_bent_counit`
* `CategoryTheory.Bicategory.exists_rightZigzag_eq`: a counit with an invertible zigzag gives one
  with the triangle identity.
-/

universe w v u w₁ u₁ w₂ u₂

namespace CategoryTheory.Bicategory.Adjunction

variable {B : Type u} [Bicategory.{w, v} B] {a b : B} {f : a ⟶ b} {g : b ⟶ a} (adj : f ⊣ g)

/-- The unit followed by the 2-morphisms out of the right adjoint gives each 2-morphism
`𝟙 a ⟶ f ≫ k` exactly once. -/
theorem comp_whiskerLeft_unit_bijective (k : b ⟶ a) :
    Function.Bijective fun θ : g ⟶ k => adj.unit ≫ f ◁ θ := by
  have h := ((Iso.homFromEquiv (Z := k) (ρ_ g).symm).trans
    (adj.homEquiv₁ (g := 𝟙 a) (h := k)).symm).bijective
  convert h using 2 with θ
  simp [homEquiv₁_symm_apply, Iso.homFromEquiv]

include adj in
/-- A 2-morphism `𝟙 a ⟶ f ≫ g'` with the universal property of a unit is the unit of an
adjunction. -/
theorem exists_unit_eq_of_bijective {g' : b ⟶ a} {u : 𝟙 a ⟶ f ≫ g'}
    (hu : ∀ k : b ⟶ a, Function.Bijective fun θ : g' ⟶ k => u ≫ f ◁ θ) :
    ∃ adj' : f ⊣ g', adj'.unit = u := by
  obtain ⟨χ, hχ : adj.unit ≫ f ◁ χ = u⟩ := (adj.comp_whiskerLeft_unit_bijective g').2 u
  obtain ⟨χ', hχ' : u ≫ f ◁ χ' = adj.unit⟩ := (hu g).2 adj.unit
  have h₁ : χ ≫ χ' = 𝟙 g := (adj.comp_whiskerLeft_unit_bijective g).1 (by
    simp only [whiskerLeft_comp, whiskerLeft_id, Category.comp_id, reassoc_of% hχ, hχ'])
  have h₂ : χ' ≫ χ = 𝟙 g' := (hu g').1 (by
    simp only [whiskerLeft_comp, whiskerLeft_id, Category.comp_id, reassoc_of% hχ', hχ])
  refine ⟨⟨adj.unit ≫ f ◁ χ, χ' ▷ f ≫ adj.counit, ?_, ?_⟩, hχ⟩
  · calc
      _ = adj.unit ▷ f ⊗≫ f ◁ ((χ ≫ χ') ▷ f) ⊗≫ f ◁ adj.counit := by bicategory
      _ = leftZigzag adj.unit adj.counit := by rw [h₁]; bicategory
      _ = _ := adj.left_triangle
  · calc
      _ = g' ◁ adj.unit ⊗≫ (g' ◁ (f ◁ χ) ≫ χ' ▷ (f ≫ g')) ⊗≫ adj.counit ▷ g' ⊗≫ 𝟙 _ := by
        bicategory
      _ = (g' ◁ adj.unit ≫ χ' ▷ (f ≫ g)) ⊗≫ ((g ≫ f) ◁ χ ≫ adj.counit ▷ g') ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; bicategory
      _ = χ' ▷ 𝟙 a ⊗≫ rightZigzag adj.unit adj.counit ⊗≫ χ ⊗≫ 𝟙 _ := by
        rw [whisker_exchange, whisker_exchange]; bicategory
      _ = 𝟙 _ ⊗≫ (χ' ≫ χ) ⊗≫ 𝟙 _ := by rw [adj.right_triangle]; bicategory
      _ = _ := by rw [h₂]; bicategory

/-- **Exchange.** Let `adj : f ⊣ g` and a family of endomorphisms `A m` of `b` be given such that
whiskering by `g` is bijective on the 2-morphisms out of `A m₀ ≅ 𝟙 b`, and a second family `K m`
of 1-morphisms containing every `k : d ⟶ c` up to isomorphism.  If two bendings agree on the two
families, the counit of `adj` bent by them is the unit of an adjunction. -/
theorem exists_unit_eq_of_bent_counit {c d : B} {f' : c ⟶ d} {g' g'' : d ⟶ c} (adj' : f' ⊣ g'')
    {M : Type u₁} [Category.{w₁} M] {H : Type u₂} [Category.{w₂} H]
    (A : M ⥤ (b ⟶ b)) {m₀ : M} (α : A.obj m₀ ≅ 𝟙 b)
    (hA : ∀ m, Function.Bijective fun ψ : m₀ ⟶ m => (A.map ψ) ▷ g)
    (K : M ⥤ (d ⟶ c)) [K.EssSurj]
    (hK : ∀ m, Function.Bijective fun ψ : m₀ ⟶ m => K.map ψ) (κ : K.obj m₀ ≅ g')
    (R : (b ⟶ b) ⥤ H) [R.Full] [R.Faithful] (L : (c ⟶ c) ⥤ H) [L.Full] [L.Faithful]
    (ν : A ⋙ R ≅ K ⋙ (precomposing c d c).obj f' ⋙ L)
    (i : L.obj (𝟙 c) ≅ R.obj (g ≫ f)) {u : 𝟙 c ⟶ f' ≫ g'}
    (hu : L.map u = i.hom ≫ R.map (adj.counit ≫ α.inv) ≫ ν.hom.app m₀ ≫ L.map (f' ◁ κ.hom)) :
    ∃ adj'' : f' ⊣ g', adj''.unit = u := by
  have key : ∀ m, Function.Bijective fun ψ : m₀ ⟶ m => adj.counit ≫ α.inv ≫ A.map ψ := fun m => by
    refine ((adj.homEquiv₂ (g := g) (h := A.obj m)).bijective.of_comp_iff' _).1 ?_
    have e : (adj.homEquiv₂ (g := g) (h := A.obj m)) ∘
        (fun ψ : m₀ ⟶ m => adj.counit ≫ α.inv ≫ A.map ψ) =
        (whiskerRightIso α g ≪≫ λ_ g).homFromEquiv (Z := A.obj m ≫ g) ∘
          fun ψ : m₀ ⟶ m => A.map ψ ▷ g := by
      funext ψ
      simp only [Function.comp_apply, homEquiv₂_apply, Iso.homFromEquiv, Equiv.coe_fn_mk]
      calc
        _ = 𝟙 _ ⊗≫ rightZigzag adj.unit adj.counit ⊗≫ (α.inv ≫ A.map ψ) ▷ g := by bicategory
        _ = _ := by rw [adj.right_triangle]; simp; bicategory
    rw [e]
    exact (Equiv.bijective _).comp (hA m)
  refine adj'.exists_unit_eq_of_bijective fun k => ?_
  let m := K.objPreimage k
  let e : K.obj m ≅ k := K.objObjPreimageIso k
  have hLu : ∀ ψ : m₀ ⟶ m, L.map (u ≫ f' ◁ (κ.inv ≫ K.map ψ)) =
      i.hom ≫ R.map (adj.counit ≫ α.inv ≫ A.map ψ) ≫ ν.hom.app m := fun ψ => by
    have step : ν.hom.app m₀ ≫ L.map (f' ◁ κ.hom) ≫ L.map (f' ◁ (κ.inv ≫ K.map ψ)) =
        R.map (A.map ψ) ≫ ν.hom.app m := by
      refine Eq.trans ?_ (ν.hom.naturality ψ).symm
      refine congrArg (_ ≫ ·) ((L.map_comp _ _).symm.trans (congrArg L.map ?_))
      show _ = f' ◁ K.map ψ
      exact ((whiskerLeft_comp f' κ.hom (κ.inv ≫ K.map ψ)).symm).trans
        (congrArg (f' ◁ ·) (Iso.hom_inv_id_assoc κ _))
    rw [L.map_comp, hu, R.map_comp, R.map_comp, R.map_comp]
    simp only [Category.assoc]
    exact congrArg (fun x => i.hom ≫ R.map adj.counit ≫ R.map α.inv ≫ x) step
  have hb : Function.Bijective fun ψ : m₀ ⟶ m => u ≫ f' ◁ (κ.inv ≫ K.map ψ) := by
    refine ((Functor.FullyFaithful.ofFullyFaithful L).homEquiv.bijective.of_comp_iff' _).1 ?_
    have e₁ : ((Functor.FullyFaithful.ofFullyFaithful L).homEquiv
          (X := 𝟙 c) (Y := f' ≫ K.obj m)) ∘ (fun ψ : m₀ ⟶ m => u ≫ f' ◁ (κ.inv ≫ K.map ψ)) =
        (Iso.homCongr i.symm (ν.app m)) ∘ (Functor.FullyFaithful.ofFullyFaithful R).homEquiv ∘
          fun ψ : m₀ ⟶ m => adj.counit ≫ α.inv ≫ A.map ψ := funext fun ψ => by
      simpa using hLu ψ
    rw [e₁]
    exact (Equiv.bijective _).comp ((Equiv.bijective _).comp (key m))
  have he : Function.Bijective fun θ : g' ⟶ K.obj m => u ≫ f' ◁ θ := by
    refine (Function.Bijective.of_comp_iff _
      (((κ.homFromEquiv (Z := K.obj m)).bijective).comp (hK m))).1 ?_
    convert hb using 2 with ψ
    simp [Iso.homFromEquiv]
  refine (Function.Bijective.of_comp_iff _ (e.homToEquiv (Z := g')).bijective).1 ?_
  convert ((whiskerLeftIso f' e).homToEquiv (Z := 𝟙 c)).bijective.comp he using 1
  funext θ
  simp [Iso.homToEquiv]

end CategoryTheory.Bicategory.Adjunction

namespace CategoryTheory.Bicategory

section Zigzag

variable {B : Type u} [Bicategory.{w, v} B] {a b : B} {f : a ⟶ b} {g₀ g : b ⟶ a}

/-- A counit whose zigzag with a unit is invertible gives one with the triangle identity. -/
theorem exists_rightZigzag_eq (η : 𝟙 a ⟶ f ≫ g) (ε : g₀ ≫ f ⟶ 𝟙 b)
    [IsIso (g₀ ◁ η ≫ (α_ g₀ f g).inv ≫ ε ▷ g)] :
    ∃ u : g₀ ≅ g, rightZigzag η (u.inv ▷ f ≫ ε) = (ρ_ g).hom ≫ (λ_ g).inv := by
  obtain ⟨M, hM⟩ : ∃ M : g₀ ⟶ g, M = (ρ_ g₀).inv ≫ (g₀ ◁ η ≫ (α_ g₀ f g).inv ≫ ε ▷ g) ≫
    (λ_ g).hom := ⟨_, rfl⟩
  have : IsIso M := hM ▸ inferInstance
  refine ⟨asIso M, ?_⟩
  rw [asIso_inv]
  have e : rightZigzag η (inv M ▷ f ≫ ε) = (ρ_ g).hom ≫ (inv M ≫ M) ≫ (λ_ g).inv := by
    calc rightZigzag η (inv M ▷ f ≫ ε)
        = 𝟙 _ ⊗≫ (g ◁ η ≫ inv M ▷ (f ≫ g)) ⊗≫ ε ▷ g ⊗≫ 𝟙 _ := by bicategory
      _ = 𝟙 _ ⊗≫ (inv M ▷ 𝟙 a ≫ g₀ ◁ η) ⊗≫ ε ▷ g ⊗≫ 𝟙 _ := by rw [← whisker_exchange]
      _ = (ρ_ g).hom ≫ (inv M ≫ (ρ_ g₀).inv ≫ (g₀ ◁ η ≫ (α_ g₀ f g).inv ≫ ε ▷ g) ≫
            (λ_ g).hom) ≫ (λ_ g).inv := by bicategory
      _ = _ := by rw [← hM]
  rw [e, IsIso.inv_hom_id, Category.id_comp]

end Zigzag

end CategoryTheory.Bicategory
