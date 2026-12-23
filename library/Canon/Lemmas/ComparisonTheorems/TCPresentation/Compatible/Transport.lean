/-
A left adjoint that computes the transport along an edge.
-/
import Canon.Lemmas.InfinityCat.AdjointCriteria
import Canon.Lemmas.InfinityCat.CoCartesianTransformationUnique
import Canon.Lemmas.InfinityCat.NervePrism
import Canon.Lemmas.InfinityCat.UniversalArrowIso

/-!
# A left adjoint that computes the transport along an edge

* `ComparisonTheorems.TCPresentation.exists_isLeftAdjoint_transport`: universal arrows whose composites
  with the components of a transformation over an edge are coCartesian give a left adjoint that is
  the transport along this edge.
-/

universe u v

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open SSet.Truncated (HomotopyCategory)
open InfinityCat.MapEdge (component)

namespace ComparisonTheorems.TCPresentation

section

variable {C S U U' : SSet.{u}} {p : C ⟶ S}

/-- A triangle gives the composite of its first two edges. -/
theorem exists_compStruct_of_faces {x y z : C _⦋0⦌} {a : Edge x y} {b : Edge y z} (σ : C _⦋2⦌)
    (h₂ : C.δ 2 σ = a.edge) (h₀ : C.δ 0 σ = b.edge) :
    ∃ c : Edge x z, c.edge = C.δ 1 σ ∧ Nonempty (Edge.CompStruct a b c) :=
  let c : Edge x z := .mk (C.δ 1 σ)
    ((δ_comp_δ_self_apply (i := 1) σ).trans ((congrArg (C.δ 1) h₂).trans a.src_eq))
    ((δ_comp_δ_self_apply (i := 0) σ).symm.trans ((congrArg (C.δ 0) h₀).trans b.tgt_eq))
  ⟨c, rfl, ⟨.mk σ h₂ h₀ rfl⟩⟩

/-- The composite of the image of a universal arrow with the component of a transformation is
coCartesian if it is so for another universal arrow. -/
theorem isCoCartesianEdge_of_isUniversalArrow [Quasicategory S] (hp : InnerFibration p)
    [Quasicategory U] [Quasicategory U'] [Quasicategory C] {W : U ⟶ C} {j : U' ⟶ C} {G : U' ⟶ U}
    (E : ∀ x : U' _⦋0⦌, Edge (W.app _ (G.app _ x)) (j.app _ x))
    (hE : ∀ {x y : U' _⦋0⦌} (γ : Edge x y), HomotopyCategory.homMk (E x).toTruncated ≫
      HomotopyCategory.homMk (γ.map j).toTruncated =
        HomotopyCategory.homMk ((γ.map G).map W).toTruncated ≫
          HomotopyCategory.homMk (E y).toTruncated)
    {c : U _⦋0⦌} {x y : U' _⦋0⦌} {e : Edge c (G.app _ x)} {e' : Edge c (G.app _ y)}
    (he : IsUniversalArrow G e) (he' : IsUniversalArrow G e') {a : Edge (W.app _ c) (j.app _ x)}
    {a' : Edge (W.app _ c) (j.app _ y)} (ha : Nonempty (Edge.CompStruct (e.map W) (E x) a))
    (ha' : Nonempty (Edge.CompStruct (e'.map W) (E y) a')) (h : IsCoCartesianEdge p a.edge) :
    IsCoCartesianEdge p a'.edge := by
  obtain ⟨γ, hγ, hγe⟩ := he.exists_iso he'
  have hγW := congrArg (Truncated.mapHomotopyCategory ((truncation 2).map W)).map hγe
  rw [Functor.map_comp] at hγW
  rw [TwoCells.nonempty_compStruct_iff] at ha ha'
  obtain ⟨k⟩ : Nonempty (Edge.CompStruct a (γ.map j) a') := by
    rw [TwoCells.nonempty_compStruct_iff, ← ha, ← ha', Category.assoc, hE γ, ← Category.assoc]
    exact congrArg (· ≫ _) hγW
  have := IsCoCartesianEdge.long_of_triangle hp k.simplex (k.d₂ ▸ h) (k.d₀ ▸
    isCoCartesianEdge_of_isInvertibleEdge hp _ (LocalizationExistence.isInvertibleEdge_app j
        ((isInvertibleEdge_iff_isIso_homMk γ).2 hγ)))
  exact k.d₁ ▸ this

end

variable {D : Type u} [Category.{v} D] {C U U' : SSet.{max u v}} {p : C ⟶ nerve D}

/-- **Transport along an edge after a functor that has universal arrows.**  Let `ev` be a
transformation over the edge `f` from `W` at the values of `G` to `j`.  If every object `c` has a
universal arrow `e : c ⟶ G x` for which the composite of `W e` with the component of `ev` at `x` is
coCartesian, then `G` has a left adjoint, and this adjoint followed by `j` is `W` followed by the
transport along `f`. -/
theorem exists_isLeftAdjoint_transport (hp : IsCoCartesianFibration p) [Quasicategory U]
    [Quasicategory U'] {s t : (nerve D) _⦋0⦌} (f : Edge s t) (W : U ⟶ fibre p s)
    (j : U' ⟶ fibre p t) (G : U' ⟶ U) (ev : U' ⊗ Δ[1] ⟶ C)
    (h₀ : ι₀ ≫ ev = G ≫ W ≫ (fibre p s).ι) (h₁ : ι₁ ≫ ev = j ≫ (fibre p t).ι)
    (hev : ev ≫ p = snd _ _ ≫ SSet.yonedaEquiv.symm f.edge)
    (H : ∀ c : U _⦋0⦌, ∃ (x : U' _⦋0⦌) (e : Edge c (G.app _ x)) (σ : C _⦋2⦌), IsUniversalArrow G e ∧
      C.δ 2 σ = (W ≫ (fibre p s).ι).app _ e.edge ∧
      C.δ 0 σ = SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ ev) ∧
      IsCoCartesianEdge p (C.δ 1 σ)) :
    ∃ L : U ⟶ U', IsLeftAdjoint L G ∧
      ∀ T, IsAssociatedFunctor p f T → AreNaturallyEquivalent (W ≫ T) (L ≫ j) := by
  have := hp.1
  have : SSet.Quasicategory C := quasicategory_of_innerFibration p
  obtain ⟨F, hF⟩ := exists_isLeftAdjoint_of_underObjects
    (C := ⟨U, inferInstance⟩) (D := ⟨U', inferInstance⟩) (ObjectProperty.homMk G) fun c => by
      obtain ⟨x, e, -, he, -⟩ := H c
      exact ⟨_, underObjects.isStronglyInitial_of_isUniversalArrow he⟩
  obtain ⟨L, hL⟩ : ∃ L : U ⟶ U', L = F.hom := ⟨_, rfl⟩
  refine ⟨L, hL ▸ hF, ?_⟩
  obtain ⟨u, hu₀, hu₁, hu⟩ : IsLeftAdjoint L G := hL ▸ hF
  let W' : U ⟶ C := W ≫ (fibre p s).ι
  have hWp : W' ≫ p = SSet.const s := by rw [Category.assoc, fibre_ι_comp, comp_const]
  let τ : Δ[2] ⟶ nerve D := SSet.yonedaEquiv.symm (Edge.CompStruct.idComp f).simplex
  have hτ (i : Fin 3) (g : (nerve D) _⦋1⦌)
      (h : (nerve D).δ i (Edge.CompStruct.idComp f).simplex = g) :
      U ◁ stdSimplex.δ i ≫ snd U Δ[2] ≫ τ = snd U Δ[1] ≫ SSet.yonedaEquiv.symm g := by
    rw [whiskerLeft_snd_assoc, stdSimplex.δ_comp_yonedaEquiv_symm, h]
  obtain ⟨σ, hσ₂, hσ₀, hσ⟩ := exists_prism_over (q := p) (u ≫ W') (L ▷ Δ[1] ≫ ev)
    (by rw [reassoc_of% hu₁, ι₀_comp_assoc, h₀]) (snd U Δ[2] ≫ τ)
    ((hτ 2 _ (Edge.CompStruct.idComp f).d₂).trans (by
      rw [Category.assoc, hWp, comp_const, ← comp_const (snd U Δ[1])]
      exact congrArg (snd U Δ[1] ≫ ·) ((Equiv.symm_apply_eq _).2 (yonedaEquiv_const_one s).symm)))
    ((hτ 0 _ (Edge.CompStruct.idComp f).d₀).trans (by
      rw [Category.assoc, hev, whiskerRight_snd_assoc]))
  let h := U ◁ stdSimplex.δ 1 ≫ σ
  have hh₀ : ι₀ ≫ h = W' := by
    rw [← Category.assoc, ← ι₀_whiskerLeft_δ_two, Category.assoc, hσ₂, reassoc_of% hu₀]
  have hh₁ : ι₁ ≫ h = L ≫ j ≫ (fibre p t).ι := by
    rw [← Category.assoc, ← ι₁_whiskerLeft_δ_zero, Category.assoc, hσ₀, ι₁_comp_assoc, h₁]
  have hh : IsCoCartesianTransformation p f.edge h := by
    refine ⟨by rw [Category.assoc, hσ]; exact hτ 1 _ (Edge.CompStruct.idComp f).d₁, fun k => ?_⟩
    have hface (i : Fin 3) : C.δ i (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[2]) ≫ σ)) =
        SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ U ◁ stdSimplex.δ i ≫ σ) := by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, ← lift_const_comp_whiskerLeft_δ,
        Category.assoc]
    obtain ⟨x, e, σ', he, hσ'₂, hσ'₀, hσ'₁⟩ := H k
    obtain ⟨e', hee', he'⟩ := hu k
    obtain ⟨a, haσ, ha⟩ := exists_compStruct_of_faces (a := e.map W')
      (b := component ev h₀ h₁ x) σ' hσ'₂ hσ'₀
    obtain ⟨a', haσ', ha'⟩ := exists_compStruct_of_faces (a := e'.map W')
      (b := component ev h₀ h₁ (L.app _ k))
      (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[2]) ≫ σ))
      (by
        rw [hface, hσ₂, ← Category.assoc, SSet.yonedaEquiv_comp, ← hee']
        rfl)
      (by
        rw [hface, hσ₀, lift_whiskerRight_assoc, const_comp]
        rfl)
    rw [← hface 1, ← haσ']
    exact isCoCartesianEdge_of_isUniversalArrow hp.1 (W := W') (j := j ≫ (fibre p t).ι)
      (fun x => component ev h₀ h₁ x) (fun γ => homMk_component_square ev h₀ h₁ γ) he he' ha ha'
      (haσ ▸ hσ'₁)
  rintro T ⟨h', hh', h₀', h₁'⟩
  refine hp.areNaturallyEquivalent_transport f (h := W ▷ Δ[1] ≫ h') ⟨?_, fun k => ?_⟩ hh ?_ ?_ hh₁
  · rw [Category.assoc, hh'.1, whiskerRight_snd_assoc]
  · rw [lift_whiskerRight_assoc, const_comp]
    exact hh'.2 _
  · rw [ι₀_comp_assoc, h₀', hh₀]
  · rw [ι₁_comp_assoc, h₁', Category.assoc]

end ComparisonTheorems.TCPresentation
