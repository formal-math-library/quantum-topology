import Canon.InfinityCat.ActivePushforward
import Canon.Lemmas.InfinityCat.CoCartesianHomotopyUnique
import Canon.Lemmas.InfinityCat.CoCartesianInvertible
import Canon.Lemmas.InfinityCat.CylinderNerve
import Canon.Lemmas.InfinityCat.InvertibleEdge

/-!
# Uniqueness of active pushforwards to the corolla

Let `p : C ⟶ N((Δⁿ)ᵒᵖ)` be a coCartesian fibration.  A diagram of `C` can be pushed forward along
active morphisms to the fibre over the corolla in essentially one way: the morphism of `Δⁿ` from the
corolla that preserves both end points in each coordinate is unique, so that two such pushforwards
lie over one homotopy of the base, and an invertible transformation of the fibre joins their ends.

## Main results

* `ComparisonTheorems.CompositeAlgebra.activePushforward_comp_eq`
* `ComparisonTheorems.CompositeAlgebra.exists_invertibleTransformation`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace ComparisonTheorems.CompositeAlgebra

open InfinityCat

variable {n : ℕ} {C K : SSet.{u}} {p : C ⟶ NDelta.{u} n}

/-- Two active edges into the corolla with the same source are equal. -/
theorem activeEdge_ext {e e' : (NDelta.{u} n) _⦋1⦌} (he : NDelta.IsActiveEdge e)
    (he' : NDelta.IsActiveEdge e') (h₁ : (NDelta.{u} n).δ 1 e = (NDelta.{u} n).δ 1 e')
    (h : (NDelta.{u} n).δ 0 e = NDelta.corolla n)
    (h' : (NDelta.{u} n).δ 0 e' = NDelta.corolla n) : e = e' := by
  obtain ⟨X, Y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  obtain ⟨X', Y', f', rfl⟩ := ComposableArrows.mk₁_surjective e'
  obtain rfl : X = X' := congrArg (fun z : (NDelta.{u} n) _⦋0⦌ => z.left) h₁
  obtain rfl : Y = op (DeltaN.corolla n) := congrArg (fun z : (NDelta.{u} n) _⦋0⦌ => z.left) h
  obtain rfl : Y' = op (DeltaN.corolla n) := congrArg (fun z : (NDelta.{u} n) _⦋0⦌ => z.left) h'
  suffices f = f' by rw [this]
  apply Quiver.Hom.unop_inj
  funext k
  ext i
  fin_cases i
  · exact congrArg Fin.val ((he k).1.trans (he' k).1.symm)
  · exact congrArg Fin.val ((he k).2.trans (he' k).2.symm)

/-- Two active pushforwards of one diagram to the fibre over the corolla lie over one homotopy of
the base. -/
theorem activePushforward_comp_eq {d d' : K ⟶ (deltaUnderlying n p : SSet.{u})}
    {G G' : K ⊗ Δ[1] ⟶ C} (hG : IsActivePushforward p G) (hG' : IsActivePushforward p G')
    (h₀ : ι₀ ≫ G = ι₀ ≫ G') (hd : ι₁ ≫ G = d ≫ (deltaUnderlying n p).ι)
    (hd' : ι₁ ≫ G' = d' ≫ (deltaUnderlying n p).ι) : G ≫ p = G' ≫ p := by
  have : (NDelta.{u} n).IsStrictSegal := inferInstanceAs (nerve _).IsStrictSegal
  have hend : ∀ (H : K ⊗ Δ[1] ⟶ C) (e : K ⟶ (deltaUnderlying n p : SSet.{u})),
      ι₁ ≫ H = e ≫ (deltaUnderlying n p).ι → ι₁ ≫ H ≫ p = const (NDelta.corolla n) :=
    fun H e he => by rw [← Category.assoc, he, Category.assoc, fibre_ι_comp, comp_const]
  refine cylinder_hom_ext (by rw [← Category.assoc, h₀, Category.assoc])
    ((hend G d hd).trans (hend G' d' hd').symm) fun k => ?_
  rw [← component_eq_app_σ, ← component_eq_app_σ]
  have hact : ∀ {H : K ⊗ Δ[1] ⟶ C}, IsActivePushforward p H →
      NDelta.IsActiveEdge (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ H ≫ p)) :=
    fun hH => (congrArg NDelta.IsActiveEdge ((component_comp _ p k).symm)).mp (hH k).2
  refine activeEdge_ext (hact hG) (hact hG') ?_ ?_ ?_
  · rw [δ_one_component, δ_one_component, ← Category.assoc ι₀, h₀, Category.assoc]
  · rw [δ_zero_component, hend G d hd, const_app_vertex]
  · rw [δ_zero_component, hend G' d' hd', const_app_vertex]

/-- Two transformations with coCartesian components, with one start and over one homotopy of the
base, that end in a fibre have ends that an invertible transformation of that fibre joins. -/
theorem exists_invertibleTransformation_of_comp_eq {S : SSet.{u}} [Quasicategory S] {q : C ⟶ S}
    (hq : IsCoCartesianFibration q) {s : S _⦋0⦌} {d d' : K ⟶ (fibre q s : SSet.{u})}
    {G G' : K ⊗ Δ[1] ⟶ C}
    (hG : ∀ k, IsCoCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ G)))
    (hG' : ∀ k, IsCoCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ G')))
    (h₀ : ι₀ ≫ G = ι₀ ≫ G') (hGG' : G ≫ q = G' ≫ q) (hd : ι₁ ≫ G = d ≫ (fibre q s).ι)
    (hd' : ι₁ ≫ G' = d' ≫ (fibre q s).ι) :
    ∃ W : K ⊗ Δ[1] ⟶ (fibre q s : SSet.{u}),
      ι₀ ≫ W = d ∧ ι₁ ≫ W = d' ∧ IsInvertibleTransformation W := by
  have := hq.1
  have : Quasicategory C := quasicategory_of_innerFibration q
  obtain ⟨c, hc₀, hc₁, hcq, hc⟩ := hq.exists_invertible_between_ends G G' hGG'.symm h₀.symm hG hG'
  have hcq' : c ≫ q = const s := by
    rw [hcq, ← Category.assoc ι₁, hd, Category.assoc, fibre_ι_comp, comp_const, comp_const]
  refine ⟨Subcomplex.lift c (range_le_fibre q _ c hcq'), (cancel_mono (fibre q s).ι).1
      (by rw [Category.assoc, Subcomplex.lift_ι, hc₀, hd]), (cancel_mono (fibre q s).ι).1
      (by rw [Category.assoc, Subcomplex.lift_ι, hc₁, hd']), fun k => ?_⟩
  obtain ⟨g, l, ⟨s⟩, ⟨t⟩⟩ := hc k
  obtain ⟨I⟩ := IsCoCartesianEdge.invStruct_fibre
    (Edge.mk' (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫
      Subcomplex.lift c (range_le_fibre q _ c hcq'))))
    (isCoCartesianEdge_of_isInvertibleEdge hq.1
      (Edge.mk' (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ c)))
      (SSet.isInvertibleEdge_of_left_right _ s t))
  exact ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩

/-- Two active pushforwards of one diagram to the fibre over the corolla have ends that an
invertible transformation of that fibre joins. -/
theorem exists_invertibleTransformation (hp : IsCoCartesianFibration p)
    {d d' : K ⟶ (deltaUnderlying n p : SSet.{u})} {G G' : K ⊗ Δ[1] ⟶ C}
    (hG : IsActivePushforward p G) (hG' : IsActivePushforward p G') (h₀ : ι₀ ≫ G = ι₀ ≫ G')
    (hd : ι₁ ≫ G = d ≫ (deltaUnderlying n p).ι)
    (hd' : ι₁ ≫ G' = d' ≫ (deltaUnderlying n p).ι) :
    ∃ W : K ⊗ Δ[1] ⟶ (deltaUnderlying n p : SSet.{u}),
      ι₀ ≫ W = d ∧ ι₁ ≫ W = d' ∧ IsInvertibleTransformation W :=
  have : Quasicategory (NDelta.{u} n) := inferInstanceAs (Quasicategory (nerve _))
  exists_invertibleTransformation_of_comp_eq hp (fun k => (hG k).1) (fun k => (hG' k).1) h₀
    (activePushforward_comp_eq hG hG' h₀ hd hd') hd hd'

end ComparisonTheorems.CompositeAlgebra
