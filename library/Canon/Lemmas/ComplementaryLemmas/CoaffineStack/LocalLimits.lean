import Canon.Lemmas.ComplementaryLemmas.CoaffineStack.UniversalCones
import Canon.Lemmas.InfinityCat.FullSubcomplexFamilies

/-!
# Limits of local objects

An object `z` is local for an edge `e : a ⟶ b` when composition with `e` is an equivalence from the
maps `b ⟶ z` to the maps `a ⟶ z`.  If `b` is local for `e`, then limits of local objects are local.

## Main results

* `ComplementaryLemmas.CoaffineStack.isLocalObject_iff_bijective`: locality in terms of families of maps.
* `ComplementaryLemmas.CoaffineStack.isLocalObject_of_isFinalCone`: limits of local objects.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat

namespace ComplementaryLemmas.CoaffineStack

open MapEdge (cls mapObj)

variable {C K : SSet.{u}} [Quasicategory C] {a b : C _⦋0⦌} {e : Edge a b}

/-- An object is local for an edge exactly when the edge is orthogonal to the slice over it. -/
theorem isLocalObject_singleton_iff {z : C _⦋0⦌} : IsLocalObject {e.edge} z ↔
    IsOrth (altSliceOver.forget (SSet.yonedaEquiv.symm z : Δ[0] ⟶ C))
      (SSet.yonedaEquiv.symm e.edge) (SSet.const (stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ Δ[1]) :=
  (isLocalObject_iff_isOrth _ z).trans (by simp)

/-- An object is local for an edge exactly when composition with the edge is bijective on families
of maps to it. -/
theorem isLocalObject_iff_bijective {z : C _⦋0⦌} : IsLocalObject {e.edge} z ↔ ∀ M : SSet.{u},
    Function.Bijective fun m : mapObj (SSet.const b : M ⟶ C) ⟶ mapObj (SSet.const z) =>
      constCls M e ≫ m :=
  isLocalObject_singleton_iff.trans (isOrth_iff_bijective_constCls e z)

/-- **Limits of local objects are local.** -/
theorem isLocalObject_of_isFinalCone (hb : IsLocalObject {e.edge} b) {h : K ⊗ Δ[1] ⟶ C}
    {x : C _⦋0⦌} (h₀ : ι₀ ≫ h = SSet.const x) (hh : IsFinalCone h x)
    (hK : ∀ i : K _⦋0⦌, IsLocalObject {e.edge} ((ι₁ ≫ h).app _ i)) :
    IsLocalObject {e.edge} x := by
  let L : C.Subcomplex := localSubcategory {e.edge}
  have hL : ∀ y : C _⦋0⦌, y ∈ L.obj _ ↔ IsLocalObject {e.edge} y := vertex_mem_fullSubcomplex_iff
  have : Quasicategory (L : SSet.{u}) := quasicategory_fullSubcomplex _
  let b' : (L : SSet.{u}) _⦋0⦌ := ⟨b, (hL b).2 hb⟩
  have he : IsUniversalArrow L.ι (d := b') e :=
    isUniversalArrow_of_isOrth (d := b') e fun y => isLocalObject_singleton_iff.1 ((hL _).1 y.2)
  let F : K ⟶ (L : SSet.{u}) := Subcomplex.lift (ι₁ ≫ h) (range_le_fullSubcomplex _ hK)
  have hF : F ≫ L.ι = ι₁ ≫ h := Subcomplex.lift_ι _ _
  refine isLocalObject_iff_bijective.2 fun M => ?_
  let q : K ⊗ M ⟶ M := snd K M
  have hM₀ : ι₀ ≫ fst K M ▷ Δ[1] ≫ h = SSet.const x := by rw [ι₀_comp_assoc, h₀, comp_const]
  have hM₁ : ι₁ ≫ fst K M ▷ Δ[1] ≫ h = fst K M ≫ ι₁ ≫ h := ι₁_comp_assoc _ _
  have hq₀ : ∀ {y z : C _⦋0⦌} {c : M ⊗ Δ[1] ⟶ C} (_ : ι₀ ≫ c = SSet.const y)
      (_ : ι₁ ≫ c = SSet.const z), ι₀ ≫ q ▷ Δ[1] ≫ c = SSet.const y := fun h₀ _ => by
    rw [ι₀_comp_assoc, h₀, comp_const]
  have hq₁ : ∀ {y z : C _⦋0⦌} {c : M ⊗ Δ[1] ⟶ C} (_ : ι₀ ≫ c = SSet.const y)
      (_ : ι₁ ≫ c = SSet.const z), ι₁ ≫ q ▷ Δ[1] ≫ c = SSet.const z := fun _ h₁ => by
    rw [ι₁_comp_assoc, h₁, comp_const]
  -- restriction of composites with `e` to the families over `K`
  have hres : ∀ (c d : M ⊗ Δ[1] ⟶ C) (c₀ : ι₀ ≫ c = SSet.const b) (c₁ : ι₁ ≫ c = SSet.const x)
      (d₀ : ι₀ ≫ d = SSet.const a) (d₁ : ι₁ ≫ d = SSet.const x),
      constCls M e ≫ cls c c₀ c₁ = cls d d₀ d₁ →
        constCls (K ⊗ M) e ≫ cls (q ▷ Δ[1] ≫ c) (hq₀ c₀ c₁) (hq₁ c₀ c₁) =
          cls (q ▷ Δ[1] ≫ d) (hq₀ d₀ d₁) (hq₁ d₀ d₁) := fun c d c₀ c₁ d₀ d₁ hcd =>
    MapEdge.cls_comp_cls_restrict hcd q (whiskerRight_snd_assoc _ _ _) rfl rfl _ _ _ _ _ _
  refine ⟨fun m m' hm => ?_, fun w => ?_⟩
  · obtain ⟨γ, γ₀, γ₁, rfl⟩ := MapEdge.exists_cls_eq m
    obtain ⟨γ', γ₀', γ₁', rfl⟩ := MapEdge.exists_cls_eq m'
    obtain ⟨ε, ε₀, ε₁, hε⟩ := MapEdge.exists_cls_eq (constCls M e ≫ cls γ γ₀ γ₁)
    have hlift : ∀ (c : M ⊗ Δ[1] ⟶ C) (c₀ : ι₀ ≫ c = SSet.const b) (c₁ : ι₁ ≫ c = SSet.const x),
        ∃ (B : (K ⊗ M) ⊗ Δ[1] ⟶ (L : SSet.{u})) (B₀ : ι₀ ≫ B = SSet.const b')
          (B₁ : ι₁ ≫ B = fst K M ≫ F), cls (q ▷ Δ[1] ≫ c) (hq₀ c₀ c₁) (hq₁ c₀ c₁) ≫
            cls _ hM₀ hM₁ = cls (B ≫ L.ι) (by rw [reassoc_of% B₀, const_comp]; rfl)
              (by rw [reassoc_of% B₁, hF]) := fun c c₀ c₁ => by
      obtain ⟨δ, δ₀, δ₁, hδ⟩ := MapEdge.exists_cls_eq
        (cls (q ▷ Δ[1] ≫ c) (hq₀ c₀ c₁) (hq₁ c₀ c₁) ≫ cls _ hM₀ hM₁)
      have hP : ∀ v, IsLocalObject {e.edge} (δ.app _ v) := fun v => by
        rcases eq_ι₀_app_or_eq_ι₁_app v with h | h <;> rw [h]
        · change IsLocalObject _ ((ι₀ ≫ δ).app _ v.1)
          rwa [δ₀, SSet.const_app_vertex]
        · change IsLocalObject _ ((ι₁ ≫ δ).app _ v.1)
          rw [δ₁]
          exact hK _
      obtain ⟨B, rfl⟩ : ∃ B : (K ⊗ M) ⊗ Δ[1] ⟶ (L : SSet.{u}), B ≫ L.ι = δ :=
        ⟨Subcomplex.lift δ (range_le_fullSubcomplex _ hP), Subcomplex.lift_ι _ _⟩
      refine ⟨B, ?_, ?_, hδ.symm⟩
      · rw [← cancel_mono L.ι, Category.assoc, δ₀, const_comp]
        rfl
      · rw [← cancel_mono L.ι, Category.assoc, δ₁, Category.assoc, hF]
    obtain ⟨B, B₀, B₁, hB⟩ := hlift γ γ₀ γ₁
    obtain ⟨B', B₀', B₁', hB'⟩ := hlift γ' γ₀' γ₁'
    have key : cls B B₀ B₁ = cls B' B₀' B₁' := cls_eq_of_isUniversalArrow he
      (F' := fst K M ≫ ι₁ ≫ h) (by rw [Category.assoc, hF]) B₀ B₁ B₀' B₁'
      (((congrArg (constCls (K ⊗ M) e ≫ ·) hB).symm.trans ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ cls _ hM₀ hM₁) ((hres γ ε γ₀ γ₁ ε₀ ε₁ hε.symm).trans
          (hres γ' ε γ₀' γ₁' ε₀ ε₁ (hm.symm.trans hε.symm)).symm)))).trans
            ((Category.assoc _ _ _).trans (congrArg (constCls (K ⊗ M) e ≫ ·) hB')))
    refine cls_eq_of_isFinalCone hh h₀ rfl (comp_const _ _) rfl γ₀ γ₁ γ₀' γ₁'
      (hB.trans (Eq.trans ?_ hB'.symm))
    have hb' : (SSet.const b' : K ⊗ M ⟶ (L : SSet.{u})) ≫ L.ι = SSet.const b := const_comp _ _
    have hp : (fst K M ≫ F) ≫ L.ι = fst K M ≫ ι₁ ≫ h := by rw [Category.assoc, hF]
    exact (MapEdge.postcompHom_cls L.ι hb' hp B B₀ B₁).symm.trans
      ((congrArg (MapEdge.postcompHom L.ι hb' hp) key).trans
        (MapEdge.postcompHom_cls L.ι hb' hp B' B₀' B₁'))
  · obtain ⟨α, α₀, α₁, rfl⟩ := MapEdge.exists_cls_eq w
    obtain ⟨δ, δ₀, δ₁, hδ⟩ := MapEdge.exists_cls_eq
      (cls (q ▷ Δ[1] ≫ α) (hq₀ α₀ α₁) (hq₁ α₀ α₁) ≫ cls _ hM₀ hM₁)
    obtain ⟨β, β₀, β₁, hβ⟩ := exists_cone_of_isUniversalArrow he (F := fst K M ≫ F)
      (by rw [Category.assoc, hF]) δ δ₀ δ₁
    obtain ⟨γ, γ₀, γ₁, hγ⟩ := exists_family_of_isFinalCone (M := M) (v := SSet.const b) hh h₀ rfl
      (comp_const _ _) rfl (β ≫ L.ι) (by rw [reassoc_of% β₀, const_comp]; rfl)
      (by rw [reassoc_of% β₁, hF])
    refine ⟨cls γ γ₀ γ₁, ?_⟩
    obtain ⟨ε, ε₀, ε₁, hε⟩ := MapEdge.exists_cls_eq (constCls M e ≫ cls γ γ₀ γ₁)
    refine hε.symm.trans (cls_eq_of_isFinalCone hh h₀ rfl (comp_const _ _) rfl ε₀ ε₁ α₀ α₁ ?_)
    exact (congrArg (· ≫ cls _ hM₀ hM₁) (hres γ ε γ₀ γ₁ ε₀ ε₁ hε.symm)).symm.trans
      ((Category.assoc _ _ _).trans ((congrArg (constCls (K ⊗ M) e ≫ ·) hγ).trans (hβ.trans hδ)))

end ComplementaryLemmas.CoaffineStack
