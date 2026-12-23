import Canon.CategoryTheory.Monoidal.Ribbon.Coend.Sanity

namespace CategoryTheory.RibbonCoendSanity

open MonoidalCategory RibbonCategory Limits

/-- Off the regime: the balancing `balZ3` (`θ_a = 3 ^ a · 2 ^ (a · a)`) of `Ln ℤ` is not a ribbon
twist: at the line `X` of degree `1`, `θ_{Xᘁ} = θ_{-1} = 2/3` while `(θ_X)ᘁ = 6`. So the statements on
`balZ3` stand outside the source's ribbon category.
Catalogue: qt-con-functorial-isomorphisms-u-between-x-and-its-iterated-duals-a. -/
theorem balZ3_not_twist_rightDual :
    (letI : BalancedCategory (Ln ℤ) := balZ3;
      (BalancedCategory.twist ((⟨1⟩ : Ln ℤ)ᘁ)).hom ≠
        (BalancedCategory.twist (⟨1⟩ : Ln ℤ)).homᘁ) := by
  intro h
  have h1 := congrArg v h
  rw [v_rightAdjointMate] at h1
  change (3 : ℂ) ^ (-1 : ℤ) * 2 ^ ((-1 : ℤ) * -1) = (3 : ℂ) ^ (1 : ℤ) * 2 ^ ((1 : ℤ) * 1) at h1
  norm_num at h1

end CategoryTheory.RibbonCoendSanity

