import Canon.AlgebraicTopology.Spectrum.Symmetric.Comparison.Sequential

open CategoryTheory MonoidalCategory PointedTop Opposite Simplicial

namespace SuspensionSpectrumSanity

universe u

/-- The base vertex of the singular complex `S X` is the basepoint of `X` (not some other
point of `X`). -/
theorem singBase_app_zero (X : PointedTop.{u})
    (x : (𝟙_ SSet.{u}).obj (op (SimplexCategory.mk 0))) :
    TopCat.toSSetObj₀Equiv (X.singBase.app (op (SimplexCategory.mk 0)) x) = X.base :=
  rfl

/-- `Σ^∞f` is levelwise `f ∧ Sⁿ`, `(x, v) ↦ (f x, v)`: the map acts on the
`K`-coordinate by `f` and leaves the sphere coordinates alone. -/
theorem suspensionSpectrumMap_app_mk {K K' : SSet.{u}} {k₀ : 𝟙_ SSet.{u} ⟶ K}
    {k₀' : 𝟙_ SSet.{u} ⟶ K'} (f : K ⟶ K') (hf : k₀ ≫ f = k₀') (n : ℕ)
    (k : SimplexCategoryᵒᵖ) (x : K.obj k) (v : Fin n → Δ[1].obj k) :
    ((SSet.SymmetricSpectrum.suspensionSpectrumMap f hf).app n).app k
        (Quotient.mk (Setoid.collapse (SSet.smashCubeBad K k₀ n k)) (x, v)) =
      Quotient.mk (Setoid.collapse (SSet.smashCubeBad K' k₀' n k)) (f.app k x, v) :=
  rfl

/-- `Σ^∞` on based maps of pointed simplicial sets preserves identities. -/
theorem suspensionSpectrumMap_id (K : SSet.{u}) (k₀ : 𝟙_ SSet.{u} ⟶ K) :
    SSet.SymmetricSpectrum.suspensionSpectrumMap (𝟙 K) (Category.comp_id k₀) = 𝟙 _ := by
  refine SSet.SymmetricSpectrum.Hom.ext (funext fun n => ?_)
  ext k x
  induction x using Quotient.ind
  rfl

/-- `Σ^∞` on based maps of pointed simplicial sets preserves composites. -/
theorem suspensionSpectrumMap_comp {K K' K'' : SSet.{u}} {k₀ : 𝟙_ SSet.{u} ⟶ K}
    {k₀' : 𝟙_ SSet.{u} ⟶ K'} {k₀'' : 𝟙_ SSet.{u} ⟶ K''}
    (f : K ⟶ K') (g : K' ⟶ K'')
    (hf : k₀ ≫ f = k₀') (hg : k₀' ≫ g = k₀'') :
    SSet.SymmetricSpectrum.suspensionSpectrumMap (f ≫ g)
        (by rw [← Category.assoc, hf, hg]) =
      SSet.SymmetricSpectrum.suspensionSpectrumMap f hf ≫
        SSet.SymmetricSpectrum.suspensionSpectrumMap g hg := by
  refine SSet.SymmetricSpectrum.Hom.ext (funext fun n => ?_)
  ext k x
  induction x using Quotient.ind
  rfl

/-- Degenerate case `n = 0`: level `0` of `Σ^∞(S X)` is `S X` itself, `x ↦ (x, ())` being a
bijection on `k`-simplices (smashing with `S⁰` collapses only the basepoint). -/
theorem singSuspensionSpectrum_zero_bijective (X : PointedTop.{u}) (k : SimplexCategoryᵒᵖ) :
    Function.Bijective (fun x : (TopCat.toSSet.obj (TopCat.of X)).obj k =>
      (Quotient.mk _ (x, Fin.elim0) : ((singSuspensionSpectrum.obj X).X 0).obj k)) := by
  refine ⟨fun x y h => ?_, fun z => ?_⟩
  · rcases Quotient.exact h with h | ⟨hx, hy⟩
    · exact congrArg Prod.fst h
    · obtain hx | ⟨i, _⟩ := hx
      · obtain hy | ⟨j, _⟩ := hy
        · exact hx.trans hy.symm
        · exact j.elim0
      · exact i.elim0
  · induction z using Quotient.ind with | _ p => ?_
    exact ⟨p.1, congrArg (Quotient.mk _) (Prod.ext rfl (funext fun i => i.elim0))⟩

/-- Degenerate case `K` a point: every level of `Σ^∞(S K)` is a point (the zero spectrum). -/
theorem singSuspensionSpectrum_subsingleton (X : PointedTop.{u}) [Subsingleton X] (n : ℕ)
    (k : SimplexCategoryᵒᵖ) : Subsingleton (((singSuspensionSpectrum.obj X).X n).obj k) := by
  have hb : ∀ x : (TopCat.toSSet.obj (TopCat.of X)).obj k, x = X.singBase.app k PUnit.unit :=
    fun x => (TopCat.toSSetObjEquiv _ k).injective
      (ContinuousMap.ext fun _ => Subsingleton.elim _ _)
  refine ⟨fun a b => ?_⟩
  induction a using Quotient.ind with | _ p => ?_
  induction b using Quotient.ind with | _ q => ?_
  exact Quotient.sound (Or.inr ⟨Or.inl (hb p.1), Or.inl (hb q.1)⟩)

end SuspensionSpectrumSanity
