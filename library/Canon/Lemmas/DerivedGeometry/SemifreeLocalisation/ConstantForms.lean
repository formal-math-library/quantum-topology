import Canon.Lemmas.DerivedGeometry.AnimatedDG.HomotopyLifting

/-!
# Forms on a simplex have the homology of the coefficients

For a commutative dg algebra `S` over a `ℚ`-algebra the constants `S → S ⊗ Ω(Δᵐ)` are bijective on
homology, by the Poincaré lemma.  So are the restrictions of forms along maps of simplices, and when
`S` is connective the forms have no homology in negative degrees.

## Main results

* `DerivedGeometry.isHomologyBijective_constants`
* `DerivedGeometry.isHomologyBijective_tensorForms_map`
* `DerivedGeometry.exists_tensorForms_primitive_of_neg`
-/

universe u

open CategoryTheory Opposite Simplicial DirectSum

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {R S T : CommDGAlgCat.{u} k}

/-- A map after one bijective on homology is bijective on homology when the composite is. -/
theorem IsHomologyBijective.of_comp_left {f : R ⟶ S} {g : S ⟶ T} (hf : IsHomologyBijective f)
    (h : IsHomologyBijective (f ≫ g)) : IsHomologyBijective g := by
  refine ⟨fun y hy => ?_, fun a ha ⟨b, hb⟩ => ?_⟩
  · obtain ⟨a, b, ha, e⟩ := h.1 y hy
    exact ⟨f.hom.toAlgHom a, b, by rw [← f.hom.map_d, ha, map_zero], e⟩
  · obtain ⟨a', b', ha', e⟩ := hf.1 a ha
    obtain ⟨w, hw⟩ := h.2 a' ha' ⟨b - g.hom.toAlgHom b', by
      show T.obj.d _ = g.hom.toAlgHom (f.hom.toAlgHom a')
      rw [map_sub, hb, ← g.hom.map_d, ← map_sub, ← e, add_sub_cancel_right]⟩
    exact ⟨f.hom.toAlgHom w + b', by rw [map_add, ← f.hom.map_d, hw, e]⟩

variable [Algebra ℚ k] (S)

/-- **The Poincaré lemma.**  The constants are bijective on homology. -/
theorem isHomologyBijective_constants (m : ℕ) :
    IsHomologyBijective (constants S (op ⦋m⦌)) := by
  refine ⟨fun y hy => ?_, fun a _ ⟨b, hb⟩ => ?_⟩
  · obtain ⟨c, z, hc, e⟩ := PolynomialForm.exists_cycle_add_boundary (k := k) (m := m)
      CommDGAlgCat.degreeSign_degreeSign CommDGAlgCat.degreeSign_d S.obj.d_d
      (x := formsCoefficients S m y)
      (by rw [← formsCoefficients_d]; exact (congrArg _ hy).trans (map_zero _))
    refine ⟨c, (formsCoefficients S m).symm z, hc, (formsCoefficients S m).injective ?_⟩
    rw [map_add, e]
    refine congrArg₂ (· + ·) rfl ((formsCoefficients_d S _).trans ?_)
    rw [LinearEquiv.apply_symm_apply]
  · obtain ⟨c, hc⟩ := PolynomialForm.exists_primitive_of_tmul_one (k := k) (m := m)
      (p := CommDGAlgCat.degreeSign S) (dS := S.obj.d) (a := a) (y := formsCoefficients S m b)
      ((congrArg (formsCoefficients S m) hb).symm.trans (formsCoefficients_d S b))
    exact ⟨c, hc.symm⟩

/-- Restrictions of forms along maps of simplices are bijective on homology. -/
theorem isHomologyBijective_tensorForms_map {m m' : SimplexCategory} (θ : m' ⟶ m) :
    IsHomologyBijective ((tensorForms S).map θ.op) := by
  refine (isHomologyBijective_constants S m.len).of_comp_left ?_
  exact (constants_map (R := S) θ.op).symm ▸ isHomologyBijective_constants S m'.len

variable {S}

/-- Forms with coefficients in a connective algebra have no homology in negative degrees. -/
theorem exists_tensorForms_primitive_of_neg (hS : ∀ j : ℤ, j < 0 → ∀ a ∈ S.obj.deg j, a = 0)
    (m : SimplexCategory) (j : ℤ) (hj : j < 0) (a : ((tensorForms S).obj (op m)).obj.carrier)
    (ha : a ∈ ((tensorForms S).obj (op m)).obj.deg j)
    (hda : ((tensorForms S).obj (op m)).obj.d a = 0) :
    ∃ b, ((tensorForms S).obj (op m)).obj.d b = a := by
  obtain ⟨c, b, -, e⟩ := (isHomologyBijective_constants S m.len).1 a hda
  refine ⟨decompose ((tensorForms S).obj (op m)).obj.deg b (j + 1), ?_⟩
  have hc : (decompose ((tensorForms S).obj (op m)).obj.deg
      ((constants S (op m)).hom.toAlgHom c) j : ((tensorForms S).obj (op m)).obj.carrier) = 0 := by
    rw [← CommDGAlgCat.map_decompose, hS j hj _ (decompose S.obj.deg c j).2, map_zero]
  rw [CommDGAlgCat.d_decompose, add_sub_cancel_right]
  refine Eq.trans ?_ (decompose_of_mem_same _ ha)
  rw [← e, decompose_add, DirectSum.add_apply, Submodule.coe_add]
  exact (zero_add _).symm.trans (congrArg (· + _) hc.symm)

end DerivedGeometry
