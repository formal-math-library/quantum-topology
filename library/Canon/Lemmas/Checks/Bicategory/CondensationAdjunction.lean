/-
Condensations and adjunctions with split counits in a bicategory.
-/
import Canon.Lemmas.Checks.Bicategory.SeparableCondensation
import Canon.Lemmas.TopologicalTheories.Fusion.SplittingUnique
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.GeneratorBiequivalence
import Canon.Lemmas.HigherFusion.Suspension.CompletionEssSurj

/-!
# Condensations and adjunctions

An adjunction whose counit has a section is a condensation.  Conversely, where idempotent
2-morphisms split, the projection of a condensation has a right adjoint, with a section of the
counit, as soon as the endomorphism of the condensation has one; and the condensation itself is
such an adjunction when its endomorphism has a unit.

## Main results

* `Checks.KaroubiComplete.exists_adjunction_of_leftZigzag`: one triangle identity is enough.
* `Checks.KaroubiComplete.exists_adjunction_of_condensation`: the right adjoint of the projection.
* `Checks.KaroubiComplete.separableMonadsSplit_of_isKaroubiComplete`: in a Karoubi complete
  bicategory separable monads split.
* `Checks.KaroubiComplete.exists_splitsThrough_of_adjunction`: an adjunction with split counit out
  of a value of a pseudofunctor splits the image of a separable monad.
* `Checks.KaroubiComplete.exists_equivalence_of_adjunction`: where separable monads split, an
  adjunction with split counit out of a value of a pseudofunctor ends in a value.
-/

universe w v u

open CategoryTheory Bicategory HigherFusion

namespace Checks.KaroubiComplete

variable {B : Type u} [Bicategory.{w, v} B] {x y : B}

/-- A unit and a counit with one of the two triangle identities give an adjunction, whose right
adjoint is cut out of the given 1-morphism by an idempotent. -/
theorem exists_adjunction_of_leftZigzag [IsIdempotentComplete (y ⟶ x)] {f : x ⟶ y} {u : y ⟶ x}
    (η : 𝟙 x ⟶ f ≫ u) (ε : u ≫ f ⟶ 𝟙 y) (h : leftZigzag η ε = (λ_ f).hom ≫ (ρ_ f).inv) :
    ∃ g : y ⟶ x, Nonempty (f ⊣ g) := by
  let e : u ⟶ u := 𝟙 u ⊗≫ u ◁ η ⊗≫ ε ▷ u ⊗≫ 𝟙 u
  have he' : e ▷ f ≫ ε = ε := by
    calc e ▷ f ≫ ε = 𝟙 _ ⊗≫ u ◁ η ▷ f ⊗≫ (ε ▷ (u ≫ f) ≫ 𝟙 y ◁ ε) ⊗≫ 𝟙 _ := by
          simp only [e]; bicategory
      _ = 𝟙 _ ⊗≫ u ◁ leftZigzag η ε ⊗≫ ε := by
          rw [← whisker_exchange, leftZigzag]; bicategory
      _ = ε := by rw [h]; bicategory
  have he : e ≫ e = e := by
    calc e ≫ e = 𝟙 _ ⊗≫ (e ▷ 𝟙 x ≫ u ◁ η) ⊗≫ ε ▷ u ⊗≫ 𝟙 u := by simp only [e]; bicategory
      _ = 𝟙 _ ⊗≫ u ◁ η ⊗≫ (e ▷ f ≫ ε) ▷ u ⊗≫ 𝟙 u := by rw [← whisker_exchange]; bicategory
      _ = e := by rw [he']
  obtain ⟨g, s, p, hsp, hps⟩ := IsIdempotentComplete.idempotents_split u e he
  refine ⟨g, ⟨{ unit := η ≫ f ◁ p, counit := s ▷ f ≫ ε, left_triangle := ?_,
                right_triangle := ?_ }⟩⟩
  · calc leftZigzag (η ≫ f ◁ p) (s ▷ f ≫ ε) = η ▷ f ⊗≫ f ◁ ((p ≫ s) ▷ f ≫ ε) := by
          rw [leftZigzag]; bicategory
      _ = leftZigzag η ε := by rw [hps, he', leftZigzag]
      _ = _ := h
  · calc rightZigzag (η ≫ f ◁ p) (s ▷ f ≫ ε)
        = g ◁ η ⊗≫ (g ◁ f ◁ p ≫ s ▷ (f ≫ g)) ⊗≫ ε ▷ g := by rw [rightZigzag]; bicategory
      _ = (g ◁ η ≫ s ▷ (f ≫ u)) ⊗≫ ((u ≫ f) ◁ p ≫ ε ▷ g) := by
          rw [whisker_exchange]; bicategory
      _ = 𝟙 _ ⊗≫ (s ≫ e ≫ p) ⊗≫ 𝟙 _ := by
          rw [whisker_exchange, whisker_exchange]; simp only [e]; bicategory
      _ = 𝟙 _ ⊗≫ ((s ≫ p) ≫ s ≫ p) ⊗≫ 𝟙 _ := by rw [← hps]; bicategory
      _ = _ := by rw [hsp]; bicategory

/-- The projection of a condensation has a right adjoint, with a section of the counit, as soon as
the composite with the inclusion has one. -/
theorem exists_adjunction_of_condensation [IsIdempotentComplete (y ⟶ x)] (c : Condensation x y)
    {h : x ⟶ x} (adj : (c.f ≫ c.g) ⊣ h) :
    ∃ (g : y ⟶ x) (a : c.f ⊣ g) (s : 𝟙 y ⟶ g ≫ c.f), s ≫ a.counit = 𝟙 (𝟙 y) := by
  let ε : (c.g ≫ h) ≫ c.f ⟶ 𝟙 y :=
    𝟙 _ ⊗≫ (c.g ≫ h ≫ c.f) ◁ c.retract.i ⊗≫ c.g ◁ adj.counit ▷ c.f ⊗≫ c.retract.r
  obtain ⟨g, ⟨a⟩⟩ := exists_adjunction_of_leftZigzag (u := c.g ≫ h)
    (adj.unit ≫ (α_ c.f c.g h).hom) ε (by
      calc leftZigzag (adj.unit ≫ (α_ c.f c.g h).hom) ε
          = 𝟙 _ ⊗≫ (adj.unit ▷ (c.f ≫ 𝟙 y) ≫ ((c.f ≫ c.g) ≫ h) ◁ c.f ◁ c.retract.i) ⊗≫
              (c.f ≫ c.g) ◁ adj.counit ▷ c.f ⊗≫ c.f ◁ c.retract.r ⊗≫ 𝟙 _ := by
            simp only [leftZigzag, ε]; bicategory
        _ = 𝟙 _ ⊗≫ c.f ◁ c.retract.i ⊗≫ leftZigzag adj.unit adj.counit ▷ c.f ⊗≫
              c.f ◁ c.retract.r ⊗≫ 𝟙 _ := by
            rw [← whisker_exchange, leftZigzag]; bicategory
        _ = 𝟙 _ ⊗≫ c.f ◁ (c.retract.i ≫ c.retract.r) ⊗≫ 𝟙 _ := by
            rw [adj.left_triangle]; bicategory
        _ = _ := by rw [c.retract.retract]; bicategory)
  refine ⟨g, a, c.retract.i ≫ (𝟙 _ ⊗≫ c.g ◁ a.unit ⊗≫ c.retract.r ▷ g ⊗≫ 𝟙 _) ▷ c.f, ?_⟩
  calc _ = c.retract.i ⊗≫ c.g ◁ a.unit ▷ c.f ⊗≫ (c.retract.r ▷ (g ≫ c.f) ≫ 𝟙 y ◁ a.counit) ⊗≫
          𝟙 _ := by bicategory
    _ = c.retract.i ⊗≫ c.g ◁ leftZigzag a.unit a.counit ⊗≫ c.retract.r := by
        rw [← whisker_exchange, leftZigzag]; bicategory
    _ = c.retract.i ≫ c.retract.r := by rw [a.left_triangle]; bicategory
    _ = _ := c.retract.retract

/-- A condensation whose endomorphism has a unit is an adjunction with split counit. -/
theorem exists_adjunction_of_unit (c : Condensation x y) (η : 𝟙 x ⟶ c.f ≫ c.g)
    (hl : η ▷ (c.f ≫ c.g) ≫ c.mul = (λ_ (c.f ≫ c.g)).hom)
    (hr : (c.f ≫ c.g) ◁ η ≫ c.mul = (ρ_ (c.f ≫ c.g)).hom) :
    ∃ a : c.f ⊣ c.g, a.counit = c.retract.r := by
  refine ⟨⟨η, c.retract.r, ?_, ?_⟩, rfl⟩
  · calc leftZigzag η c.retract.r
        = leftZigzag η c.retract.r ⊗≫ c.f ◁ (c.retract.i ≫ c.retract.r) ⊗≫ 𝟙 _ := by
          rw [c.retract.retract]; bicategory
      _ = 𝟙 _ ⊗≫ (leftZigzag η c.retract.r ▷ 𝟙 y ≫ (c.f ≫ 𝟙 y) ◁ c.retract.i) ⊗≫
            c.f ◁ c.retract.r ⊗≫ 𝟙 _ := by bicategory
      _ = 𝟙 _ ⊗≫ c.f ◁ c.retract.i ⊗≫ (η ▷ (c.f ≫ c.g) ≫ c.mul) ▷ c.f ⊗≫
            c.f ◁ c.retract.r ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange, leftZigzag, Condensation.mul]; bicategory
      _ = 𝟙 _ ⊗≫ c.f ◁ (c.retract.i ≫ c.retract.r) ⊗≫ 𝟙 _ := by rw [hl]; bicategory
      _ = _ := by rw [c.retract.retract]; bicategory
  · calc rightZigzag η c.retract.r
        = rightZigzag η c.retract.r ⊗≫ (c.retract.i ≫ c.retract.r) ▷ c.g ⊗≫ 𝟙 _ := by
          rw [c.retract.retract]; bicategory
      _ = 𝟙 _ ⊗≫ (𝟙 y ◁ rightZigzag η c.retract.r ≫ c.retract.i ▷ (𝟙 y ≫ c.g)) ⊗≫
            c.retract.r ▷ c.g ⊗≫ 𝟙 _ := by bicategory
      _ = 𝟙 _ ⊗≫ c.retract.i ▷ c.g ⊗≫ c.g ◁ ((c.f ≫ c.g) ◁ η ≫ c.mul) ⊗≫
            c.retract.r ▷ c.g ⊗≫ 𝟙 _ := by
          rw [whisker_exchange, rightZigzag, Condensation.mul]; bicategory
      _ = 𝟙 _ ⊗≫ (c.retract.i ≫ c.retract.r) ▷ c.g ⊗≫ 𝟙 _ := by rw [hr]; bicategory
      _ = _ := by rw [c.retract.retract]; bicategory

/-- In a Karoubi complete bicategory separable monads split. -/
theorem separableMonadsSplit_of_isKaroubiComplete [IsKaroubiComplete B] :
    SeparableMonadsSplit B := by
  intro x p _ hp
  obtain ⟨m, hm⟩ := (SeparableCondensation.isSeparableMonad_iff p).1 hp
  obtain ⟨y, c, φ, hφ, -⟩ := IsKaroubiComplete.factors m
  have hc : c.mul = φ.hom ▷ (c.f ≫ c.g) ≫ p ◁ φ.hom ≫ monadMul p ≫ φ.inv := by
    rw [← cancel_mono φ.hom, hφ, hm]
    simp
  obtain ⟨a, ha⟩ := exists_adjunction_of_unit c (monadUnit p ≫ φ.inv)
    (by
      have h : monadUnit p ▷ p ≫ monadMul p = (λ_ p).hom := MonObj.one_mul p
      rw [hc, comp_whiskerRight, Category.assoc, inv_hom_whiskerRight_assoc,
        ← whisker_exchange_assoc, reassoc_of% h, leftUnitor_naturality_assoc, φ.hom_inv_id,
        Category.comp_id])
    (by
      have h : p ◁ monadUnit p ≫ monadMul p = (ρ_ p).hom := MonObj.mul_one p
      rw [hc, whisker_exchange_assoc, ← Bicategory.whiskerLeft_comp_assoc, Category.assoc,
        φ.inv_hom_id, Category.comp_id, reassoc_of% h, rightUnitor_naturality_assoc, φ.hom_inv_id,
        Category.comp_id])
  obtain ⟨l, r, S, hS⟩ := exists_monadSplitting_of_splitsThrough p (c := y)
    ⟨c.f, c.g, a, ⟨c.retract.i, by rw [ha, c.retract.retract]⟩, φ, by
      rw [show adjunctionMul a = c.mul by rw [adjunctionMul, ha]; rfl, hφ, hm, Category.assoc]⟩
  exact ⟨y, l, r, S, hS⟩

section Pseudofunctor

open HigherFusion.Reduction

universe w' v' u'

variable {K : Type u'} [Bicategory.{w', v'} K] [∀ a b : K, IsIdempotentComplete (a ⟶ b)]

/-- An adjunction with split counit out of a value of a pseudofunctor, which is an equivalence on
the endomorphisms there, splits the image of a separable monad. -/
theorem exists_splitsThrough_of_adjunction (F : B ⥤ᵖ K) [(F.mapFunctor x x).IsEquivalence] {z : K}
    {l : F.obj x ⟶ z} {r : z ⟶ F.obj x} (adj : l ⊣ r) (t : 𝟙 z ⟶ r ≫ l)
    (ht : t ≫ adj.counit = 𝟙 (𝟙 z)) : ∃ (p : x ⟶ x) (_ : MonObj p),
      IsSeparableMonad p ∧ SplitsThrough (F.map p) (mapMul F (monadMul p)) z := by
  let p := (F.mapFunctor x x).objPreimage (l ≫ r)
  let e : F.map p ≅ l ≫ r := (F.mapFunctor x x).objObjPreimageIso _
  obtain ⟨h₁, h₂⟩ := adjunctionMul_section adj t
  let mon₀ : MonObj (C := EndMonoidal (F.obj x)) (l ≫ r) :=
    { one := adj.unit
      mul := adjunctionMul adj
      one_mul := adjunctionMul_one' adj
      mul_one := adjunctionMul_one adj
      mul_assoc := adjunctionMul_assoc adj }
  let _ : MonObj (F.map p) := MonObj.ofIso (C := EndMonoidal (F.obj x)) e.symm
  have hμ : adjunctionMul adj ≫ e.inv =
      e.inv ▷ (l ≫ r) ≫ F.map p ◁ e.inv ≫ monadMul (F.map p) := by
    change _ = _ ≫ _ ≫ (MonoidalCategoryStruct.tensorHom (C := EndMonoidal (F.obj x)) e.hom e.hom ≫
      adjunctionMul adj ≫ e.inv)
    rw [show MonoidalCategoryStruct.tensorHom (C := EndMonoidal (F.obj x)) e.hom e.hom =
      e.hom ▷ F.map p ≫ (l ≫ r) ◁ e.hom from MonoidalCategory.tensorHom_def _ _]
    simp only [Category.assoc]
    rw [whisker_exchange_assoc, inv_hom_whiskerRight_assoc, whiskerLeft_inv_hom_assoc]
  let sec₀ := l ◁ ((λ_ r).inv ≫ t ▷ r ≫ (α_ r l r).hom) ≫ (α_ l r (l ≫ r)).inv
  have hsec : sec₀ ≫ adjunctionMul adj = 𝟙 (l ≫ r) := by
    calc _ = 𝟙 _ ⊗≫ l ◁ (t ≫ adj.counit) ▷ r ⊗≫ 𝟙 _ := by
          simp only [sec₀, adjunctionMul]; bicategory
      _ = _ := by rw [ht]; bicategory
  obtain ⟨m, hp, hmul⟩ := exists_monad_preimage F p
    (isSeparableMonad_of_iso e.symm (adjunctionMul adj) sec₀ hμ h₂ h₁ hsec)
  refine ⟨p, m, hp, SplitsThrough.of_iso (m := adjunctionMul adj) e.symm ?_
    ⟨l, r, adj, ⟨t, ht⟩, Iso.refl _, by simp⟩⟩
  rw [hmul]
  exact hμ

/-- An adjunction with split counit out of a value of a pseudofunctor, which is an equivalence on
the endomorphisms there, ends in an object equivalent to a value, if separable monads split. -/
theorem exists_equivalence_of_adjunction (F : B ⥤ᵖ K) [(F.mapFunctor x x).IsEquivalence]
    (hB : SeparableMonadsSplit B) {z : K} {l : F.obj x ⟶ z} {r : z ⟶ F.obj x} (adj : l ⊣ r)
    (t : 𝟙 z ⟶ r ≫ l) (ht : t ≫ adj.counit = 𝟙 (𝟙 z)) :
    ∃ b : B, Nonempty (Bicategory.Equivalence (F.obj b) z) := by
  obtain ⟨p, _, hp, h₄⟩ := exists_splitsThrough_of_adjunction F adj t ht
  obtain ⟨b, m, m', S, hS⟩ := hB x p hp
  obtain ⟨c, hc⟩ := hS.exists_splitEpi
  have h₃ : SplitsThrough p (monadMul p) b :=
    ⟨m, m', S.adj, ⟨c, hc⟩, S.ψ, (Category.assoc _ _ _).trans (by simpa using S.mul_ψ)⟩
  exact ⟨b, FarTopology.Fusion.SplitsThrough.nonempty_equivalence_of_idempotentComplete
    (h₃.map F) h₄⟩

end Pseudofunctor

end Checks.KaroubiComplete
