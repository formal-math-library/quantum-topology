import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Existence.TrivialFibrationInvariance
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.CompositeInjective
import Canon.Other.Proofs.Lemmas.HigherCategory.Nerve.Contraction

/-!
# The bar construction inside an interval

The cellular maps with the end points of a map which lands in an interval land in the interval.
So whether a section is composite at such a map can be read on its restriction to the interval.

## Main results

* `Canon.MultiSimplex.isEquivalence_barPostcomp_interval`
* `Canon.isColimitCylinder_barMap_interval_iff`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial

universe u

namespace Canon

namespace MultiSimplex

variable {n : ℕ} {k' k : MultiSimplex n}

/-- A map is the inclusion of an interval if it takes successive values in every direction. -/
def IsInterval (g : k' ⟶ k) : Prop :=
  ∀ i x, ((g i).toOrderHom x : ℕ) = ((g i).toOrderHom 0 : ℕ) + x

variable {g : k' ⟶ k} (hg : IsInterval g)

include hg in
theorem IsInterval.isCellular : IsCellular g := fun i j ↦ by
  rw [hg i j.succ, hg i j.castSucc, Fin.val_succ, Fin.val_castSucc]
  omega

include hg in
theorem IsInterval.injective (i : Fin n) : Function.Injective (g i).toOrderHom := fun x y h ↦ by
  have := congrArg Fin.val h
  rw [hg i x, hg i y] at this
  exact Fin.ext (by omega)

include hg in
/-- An inclusion of an interval is a monomorphism. -/
theorem IsInterval.cancel {l : MultiSimplex n} {a b : l ⟶ k'} (h : a ≫ g = b ≫ g) : a = b :=
  funext fun i ↦ SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x ↦
    hg.injective i (congrArg (fun f : l ⟶ k ↦ (f i).toOrderHom x) h)))

include hg in
/-- A map with the end points of one through an interval lands in the interval. -/
theorem IsInterval.exists_factor {l : MultiSimplex n} {χ : l ⟶ k} {φ' : one n ⟶ k'}
    (hcell : IsCellular χ) (hends : endsMap l ≫ χ = φ' ≫ g) :
    ∃ χ' : l ⟶ k', χ' ≫ g = χ ∧ IsCellular χ' ∧ endsMap l ≫ χ' = φ' := by
  have hlo : ∀ i x, ((g i).toOrderHom 0 : ℕ) ≤ (χ i).toOrderHom x := fun i x ↦ by
    have h := congrArg (fun f : one n ⟶ k ↦ ((f i).toOrderHom 0 : ℕ)) hends
    change ((χ i).toOrderHom 0 : ℕ) = (g i).toOrderHom ((φ' i).toOrderHom 0) at h
    rw [hg i] at h
    have := Fin.le_def.1 ((χ i).toOrderHom.monotone (Fin.zero_le x))
    omega
  have hhi : ∀ i x, ((χ i).toOrderHom x : ℕ) ≤ ((g i).toOrderHom 0 : ℕ) + (k' i).len :=
    fun i x ↦ by
    have h := congrArg (fun f : one n ⟶ k ↦ ((f i).toOrderHom 1 : ℕ)) hends
    change ((χ i).toOrderHom (Fin.last _) : ℕ) = (g i).toOrderHom ((φ' i).toOrderHom 1) at h
    rw [hg i] at h
    have := Fin.le_def.1 ((χ i).toOrderHom.monotone (Fin.le_last x))
    have := Fin.is_le ((φ' i).toOrderHom 1)
    omega
  let χ' : l ⟶ k' := fun i ↦ SimplexCategory.Hom.mk
    ⟨fun x ↦ ⟨((χ i).toOrderHom x : ℕ) - (g i).toOrderHom 0, by
        have := hlo i x; have := hhi i x; omega⟩,
      fun x y h ↦ Fin.le_def.2 (Nat.sub_le_sub_right
        (Fin.le_def.1 ((χ i).toOrderHom.monotone h)) _)⟩
  have hv : ∀ i x, ((χ' i).toOrderHom x : ℕ) =
      ((χ i).toOrderHom x : ℕ) - (g i).toOrderHom 0 := fun i x ↦ rfl
  have hfac : χ' ≫ g = χ := funext fun i ↦ SimplexCategory.Hom.ext _ _
    (OrderHom.ext _ _ (funext fun x ↦ Fin.ext (by
      show ((g i).toOrderHom ((χ' i).toOrderHom x) : ℕ) = (χ i).toOrderHom x
      rw [hg i, hv]
      have := hlo i x
      omega)))
  refine ⟨χ', hfac, fun i j ↦ ?_, hg.cancel ?_⟩
  · rw [hv, hv]
    have := hcell i j
    have := hlo i j.castSucc
    omega
  · rw [Category.assoc, hfac, hends]

/-- Composition with the inclusion of an interval is an equivalence of bar indices. -/
theorem isEquivalence_barPostcomp_interval (φ' : one n ⟶ k') :
    (barPostcomp hg.isCellular φ').IsEquivalence :=
  { faithful := ⟨fun {X Y} f f' h ↦ InducedCategory.hom_ext (InducedWideCategory.Hom.ext
      (Over.OverMorphism.ext (congrArg (fun a : (barPostcomp hg.isCellular φ').obj X ⟶
        (barPostcomp hg.isCellular φ').obj Y ↦ a.hom.1.left) h)))⟩
    full := ⟨fun {X Y} f ↦ ⟨ObjectProperty.homMk ⟨Over.homMk f.hom.1.left
      (hg.cancel ((Category.assoc _ _ _).trans (Over.w f.hom.1))), f.hom.2⟩, rfl⟩⟩
    essSurj := ⟨fun β ↦ by
      obtain ⟨χ', h₁, h₂, h₃⟩ := hg.exists_factor (φ' := φ') β.property.1 β.property.2
      refine ⟨⟨⟨Over.mk χ'⟩, h₂, h₃⟩,
        ⟨eqToIso (ObjectProperty.FullSubcategory.ext ?_)⟩⟩
      exact congrArg (fun f ↦ (⟨Over.mk f⟩ : ActiveOver k)) h₁⟩ }

end MultiSimplex

open MultiSimplex

variable {n : ℕ} {F : (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}} {k' k : MultiSimplex n}

/-- The apex of a colimit bar construction of any section is the value at the map. -/
theorem eq_activePush_of_isColimitCylinder_barMap
    (s : NerveSection (nerveMap (Over.forget k).op) F) {φ : one n ⟶ k}
    {z : (F.obj (op (one n))) _⦋0⦌} (h : SSet.IsColimitCylinder (barMap s φ) z) :
    z = s.activePush.app (op ⦋0⦌) ⟨ComposableArrows.mk₀ (op (⟨Over.mk φ⟩ : ActiveOver k))⟩ := by
  obtain ⟨G, H, hH, -⟩ := h
  refine const_barIndex_injective (φ := φ) ((hH ▸ H.h₁ : SSet.ι₁ ≫ barMap s φ = SSet.const z
    ).symm.trans ?_)
  rw [← cylinderMap_barCylinder, s.ι₁_cylinderMap (barCylinder φ) (op ⟨Over.mk φ⟩) fun _ ↦ rfl]

/-- A section is composite at a map landing in an interval exactly when its restriction to the
interval is. -/
theorem isColimitCylinder_barMap_interval_iff [SSet.Quasicategory (F.obj (op (one n)))]
    (s : NerveSection (nerveMap (Over.forget k).op) F) {g : k' ⟶ k} (hg : IsInterval g)
    (φ' : one n ⟶ k') :
    (∃ z, SSet.IsColimitCylinder (barMap s (φ' ≫ g)) z) ↔
      ∃ z, SSet.IsColimitCylinder
        (barMap (k := k') (s.pullback (nerveMap (Over.map g).op)) φ') z := by
  have := isEquivalence_barPostcomp_interval hg φ'
  let z₀ := s.activePush.app (op ⦋0⦌)
    ⟨ComposableArrows.mk₀ (op (⟨Over.mk (φ' ≫ g)⟩ : ActiveOver k))⟩
  have hk : SSet.ι₁ ≫ barMap s (φ' ≫ g) = SSet.const z₀ := by
    rw [← cylinderMap_barCylinder, s.ι₁_cylinderMap (barCylinder (φ' ≫ g))
      (op ⟨Over.mk (φ' ≫ g)⟩) fun _ ↦ rfl]
  have hpre := SSet.IsColimitCylinder.precomp_iff hk
    (SSet.uliftFunctor.{u, 0}.map (nerveMap (barPostcomp hg.isCellular φ').op))
    fun H H' ↦ SSet.coconeSpace_o.isColimitCocone_reindex_final _
      (isWeakEquivalence_nerve_structuredArrow_of_isEquivalence _) H H'
  rw [← cylinderMap_barCylinder, NerveSection.whiskerRight_cylinderMap,
    ← barCylinder_comp_activeOverMap hg.isCellular] at hpre
  constructor
  · rintro ⟨z, hz⟩
    obtain rfl := eq_activePush_of_isColimitCylinder_barMap s hz
    exact ⟨_, hpre.2 hz⟩
  · rintro ⟨z, hz⟩
    obtain rfl := eq_activePush_of_isColimitCylinder_barMap (k := k') _ hz
    exact ⟨_, hpre.1 hz⟩

end Canon
