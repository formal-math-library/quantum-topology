/-
Cones on the empty diagram in the truth values with n compatible tensor products.
-/
import Canon.InfinityCat.CompositeAlgebra.OperadicExtension.Witnesses.Cuts
import Canon.Lemmas.ComparisonTheorems.CompositeAlgebra.Examples.TruthValuesSum

/-!
# Cones on the empty diagram in the truth values

Among the truth values disjunction with `True` does not preserve the initial object `False`.  So no
cone on the empty diagram is an operadic colimit as soon as there is one tensor product.

## Main results

* `ComparisonTheorems.CompositeAlgebra.not_isDeltaOperadicColimit_of_isEmpty`
-/

namespace ComparisonTheorems.CompositeAlgebra

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat

variable {n : ℕ} {C D K : SSet.{u}} {t : C ⟶ nerve PropFam.{u}} {p : C ⟶ NDelta.{u} n}

/-- A map out of the cone on the empty simplicial set is constant. -/
theorem eq_const_of_isEmpty [IsEmpty (K _⦋0⦌)] (f : cone K ⟶ C) :
    f = const (f.app _ (coneVertex K)) := by
  refine cone_hom_ext ?_ (InfinityCat.const_app_vertex _ _).symm
  ext m x
  exact isEmptyElim (K.map (SimplexCategory.const ⦋0⦌ m.unop 0).op x.1)

/-- Two objects of the truth values over the same place with all members false are equal. -/
theorem eq_of_not_disjunction {Φ : (DeltaN.{u} n)ᵒᵖ ⥤ FinPtd.{u}} (hΦ : IsTruthValued t p Φ)
    {x y : C _⦋0⦌} (h : p.app _ x = p.app _ y) (hx : ¬ disjunction t x) (hy : ¬ disjunction t y) :
    x = y := by
  obtain ⟨b, q, rfl⟩ := PropFam.exists_eq_pullVertex (Φ := Φ) hΦ.isPullback x
  obtain ⟨b', q', rfl⟩ := PropFam.exists_eq_pullVertex (Φ := Φ) hΦ.isPullback y
  obtain rfl : b = b' := congrArg (fun s : ComposableArrows (DeltaN.{u} n)ᵒᵖ 0 => s.obj 0)
    ((PropFam.snd_pullVertex (Φ := Φ) hΦ.isPullback b q).symm.trans
      (h.trans (PropFam.snd_pullVertex (Φ := Φ) hΦ.isPullback b' q')))
  rw [disjunction_iff_of_eq hΦ rfl, not_exists] at hx hy
  exact congrArg _ (funext fun a => propext (iff_of_false (hx a) (hy a)))

/-- In truth values with one tensor product, the false object over `[1]` is the first summand of an
object over `[2]` with a true member. -/
theorem exists_isSum_const (sq : IsPullback t p PropFam.proj.{u} (NDelta.cut.{u} n)) {k : Fin n}
    {t' : D ⟶ C} {r : D ⟶ NDelta.{u} 1} (sq' : IsPullback t' r p (NDelta.incl k)) {y : D _⦋0⦌}
    (hy : r.app _ y = ord 1) (hf : ¬ disjunction (t' ≫ t) y) (L : SSet.{u}) :
    ∃ X H : D _⦋0⦌, disjunction (t' ≫ t) H ∧ IsSum r (const y : L ⟶ D) (const X) (const H) := by
  have hΦ := IsTruthValued.of_incl sq sq'
  let Φ := (DeltaN.incl.{u} k).op ⋙ DeltaN.cut n
  let f₀ := (interval.{u} 2 0 1 (by omega)).op
  let f₁ := (interval.{u} 2 1 1 le_rfl).op
  let q : Fin (Φ.obj (op (DeltaN.of fun _ => ⦋2⦌))).card → Prop := fun a => Φ.map f₀ a = none
  let e₀ := PropFam.pullEdge (Φ := Φ) hΦ.isPullback f₀ q (fun _ => False)
    fun a a' h h' => by rw [h'] at h; cases h
  let e₁ := PropFam.pullEdge (Φ := Φ) hΦ.isPullback f₁ q (fun a' => ∃ a, Φ.map f₁ a = some a' ∧ q a)
    fun a a' h h' => ⟨a, h, h'⟩
  have h₀ : IsCoCartesianEdge r e₀ := (PropFam.isCoCartesianEdge_pullEdge_iff
    (Φ := Φ) hΦ.isPullback _ _ _ _).2 fun a' => ⟨False.elim, fun ⟨a, h, h'⟩ => by
      rw [h'] at h; cases h⟩
  have h₁ : IsCoCartesianEdge r e₁ := (PropFam.isCoCartesianEdge_pullEdge_iff
    (Φ := Φ) hΦ.isPullback _ _ _ _).2 fun a' => Iff.rfl
  have hs : D.δ 1 e₁ = D.δ 1 e₀ := (PropFam.δ_one_pullEdge (Φ := Φ) hΦ.isPullback _ _ _ _).trans
    (PropFam.δ_one_pullEdge (Φ := Φ) hΦ.isPullback _ _ _ _).symm
  have ht := PropFam.δ_zero_pullEdge (Φ := Φ) hΦ.isPullback f₀ q (fun _ => False)
    fun a a' h h' => by rw [h'] at h; cases h
  have hy₀ : D.δ 0 e₀ = y := by
    refine eq_of_not_disjunction hΦ ?_ (fun h => ((disjunction_iff_of_eq hΦ ht).1 h).elim
      fun _ => id) hf
    exact (congrArg (r.app _) ht).trans
      ((PropFam.snd_pullVertex (Φ := Φ) hΦ.isPullback _ _).trans hy.symm)
  refine ⟨D.δ 0 e₁, D.δ 1 e₀, ?_, snd _ _ ≫ yonedaEquiv.symm e₀, snd _ _ ≫ yonedaEquiv.symm e₁,
    ι₀_snd_yonedaEquiv_symm _, ?_, ?_, ι₁_snd_yonedaEquiv_symm _, fun l => ?_⟩
  · refine (disjunction_iff_of_eq hΦ (PropFam.δ_one_pullEdge (Φ := Φ) hΦ.isPullback _ _ _ _)).2
      ⟨DeltaN.cellEquiv _ (DeltaN.inclCell k _ (1 : Fin 2)), Option.not_isSome_iff_eq_none.1 ?_⟩
    refine fun h => absurd ((DeltaN.cut_map_incl_isSome_iff k _ _).1 h) ?_
    rintro ⟨d, -, hd⟩
    have hd' : (2 : ℕ) ≤ (d : ℕ) + 1 + 0 := hd
    have := d.2
    change (d : ℕ) < 1 at this
    omega
  · rw [ι₁_snd_yonedaEquiv_symm, hy₀]
  · rw [ι₀_snd_yonedaEquiv_symm, hs]
  · rw [component, component, component_snd_yonedaEquiv_symm, component_snd_yonedaEquiv_symm]
    refine ⟨h₀, h₁, ?_⟩
    have h₀' := PropFam.snd_pullEdge (Φ := Φ) hΦ.isPullback f₀ q (fun _ => False)
      fun a a' h h' => by rw [h'] at h; cases h
    have h₁' := PropFam.snd_pullEdge (Φ := Φ) hΦ.isPullback f₁ q
      (fun a' => ∃ a, Φ.map f₁ a = some a' ∧ q a) fun a a' h h' => ⟨a, h, h'⟩
    have hcut : IsCut (intervalEdge.{u} 2 0 1 (by omega)) (intervalEdge 2 1 1 le_rfl) :=
      isCut_iff.2 ⟨1, 1, rfl, rfl⟩
    exact (congrArg₂ IsCut h₀' h₁').mpr hcut

/-- In the truth values with at least one tensor product, no cone on the empty diagram with its cone
point over the corolla is an operadic colimit. -/
theorem not_isDeltaOperadicColimit_of_isEmpty
    (sq : IsPullback t p PropFam.proj.{u} (NDelta.cut.{u} n)) (k : Fin n) [IsEmpty (K _⦋0⦌)]
    {F : cone K ⟶ (activePart p : SSet.{u})}
    (hF : p.app _ (F.app _ (coneVertex K)).1 = NDelta.corolla n) :
    ¬ IsDeltaOperadicColimit p F := by
  rintro ⟨hw, hs⟩
  have hf : ¬ disjunction t (F.app _ (coneVertex K)).1 := fun h =>
    isEmptyElim ((isEquivalence_coneBase_iff (.of_cut sq) F (Subcomplex.lift_ι _ _)).1 hw h).choose
  have sq' := IsPullback.of_hasPullback p (NDelta.incl.{u} k)
  have hk : (NDelta.incl.{u} k).app _ (ord 1) = NDelta.corolla n := by
    have h : ∀ j, (DeltaN.inclFactor k j).obj ⦋1⦌ = ⦋1⦌ := fun j => by
      by_cases hj : j = k
      · rw [hj, DeltaN.inclFactor_self]; rfl
      · rw [DeltaN.inclFactor_of_ne k hj]; rfl
    exact (nerveMap_app_mk₀ _ _).trans (congrArg NDelta.pt (funext h))
  obtain ⟨y, hy₁, hy₂⟩ := exists_app_of_isPullback sq' (F.app _ (coneVertex K)).1 (ord 1)
    (hF.trans hk.symm)
  have hy : ¬ disjunction (pullback.fst p (NDelta.incl k) ≫ t) y := fun h =>
    hf ((congrArg (disjunction t) hy₁).mp h)
  obtain ⟨X, H, hH, hsum⟩ := exists_isSum_const sq sq' hy₂ hy (cone K)
  have hp : InnerFibration p :=
    ⟨innerFibrations.of_isPullback sq PropFam.isCoCartesianFibration_proj.{u}.1.mem⟩
  let r := pullback.snd p (NDelta.incl.{u} k)
  let y' : (activePart r : SSet.{u}) _⦋0⦌ := ⟨y, vertex_mem_activeMorphisms y⟩
  let H' : (activePart r : SSet.{u}) _⦋0⦌ := ⟨H, vertex_mem_activeMorphisms H⟩
  have hy' : (const y' : cone K ⟶ _) ≫ (activePart r).ι = const y := const_comp _ _
  have hH' : (const H' : cone K ⟶ _) ≫ (activePart r).ι = const H := const_comp _ _
  have hF' : F ≫ (activePart p).ι = const (F.app _ (coneVertex K)).1 := eq_const_of_isEmpty _
  have hw' := hs k _ r _ (const y') (const H') X sq'
    (by
      rw [hF', ← Category.assoc, hy', const_comp, hy₁]
      exact isAxisPushforward_refl hp k _)
    (Or.inl (by rwa [hy', hH']))
  exact isEmptyElim ((isEquivalence_coneBase_iff (.of_incl sq sq') _ (Subcomplex.lift_ι _ _)).1 hw'
    ((congrArg (fun z : (activePart r : SSet.{u}) _⦋0⦌ => disjunction _ z.1)
      (InfinityCat.const_app_vertex H' _)).mpr hH)).choose

end ComparisonTheorems.CompositeAlgebra
