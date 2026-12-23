import Canon.AlgebraicTopology.InstantonFloer.Cube.SpectralSequence

namespace InstantonFloer

open DirectSum

variable {M : OrientedThreeManifold} {N : ℕ} {I : SingularFloerData} {C : CubeOfResolutions M N}

/-- On the Floer chain groups with the point counts `m̆_{v'u'}`, for cube vertices `u' ≤ v'`, the
`u'`-component of `F` on `x ∈ C_{v'}` is `(-1)^{s(v', u')} m̆_{v'u'} x`.
Catalogue: qt-con-cube-of-resolutions-chain-complex. -/
theorem fullCubeDifferential_floer_of_apply_of_le (J : SingularInstantonFunctorW I)
    (γ : CubeCurve C)
    (pts : ∀ v u : Fin N → ℤ, I.Cr (γ.singularLink J v) → I.Cr (γ.singularLink J u) → Type)
    [∀ v u, Fintype (Σ β α, pts v u β α)]
    (e : ∀ v u β α, pts v u β α → I.Λ (γ.singularLink J v) β ≃ I.Λ (γ.singularLink J u) α)
    (he : ∀ v u β α p o, e v u β α p (-o) = -e v u β α p o)
    (v' u' : Finset.Icc (0 : Fin N → ℤ) 1) (h : u'.1 ≤ v'.1) (x : γ.ChainGroup J v') :
    fullCubeDifferential (γ.ChainGroup J) (fun v u => cubeMap (pts v u) (e v u) (he v u))
        (of _ v' x) u' =
      ((signFunction v'.1 u'.1).negOnePow : ℤ) • cubeMap (pts v' u') (e v' u') (he v' u') x := by
  have h' : ∀ i, u'.1 i ≤ v'.1 i := fun i => h i
  have key : ∀ f : ∀ v u, γ.ChainGroup J v →+ γ.ChainGroup J u,
      cubeComplexMap (γ.ChainGroup J) f 1 0 (of _ v' x) u' =
        if ∀ i, u'.1 i ≤ v'.1 i then f v' u' x else 0 := fun f => by
    simp [cubeComplexMap, DirectSum.sum_apply, DirectSum.of_apply]
  rw [fullCubeDifferential, key, if_pos h']
  simp [signAdjustedCubeMap]

/-- On the Floer chain groups with the point counts `m̆_{v'u'}`, for cube vertices with
`u' ≰ v'`, the `u'`-component of `F` on `x ∈ C_{v'}` is `0`.
Catalogue: qt-con-cube-of-resolutions-chain-complex. -/
theorem fullCubeDifferential_floer_of_apply_of_not_le (J : SingularInstantonFunctorW I)
    (γ : CubeCurve C)
    (pts : ∀ v u : Fin N → ℤ, I.Cr (γ.singularLink J v) → I.Cr (γ.singularLink J u) → Type)
    [∀ v u, Fintype (Σ β α, pts v u β α)]
    (e : ∀ v u β α, pts v u β α → I.Λ (γ.singularLink J v) β ≃ I.Λ (γ.singularLink J u) α)
    (he : ∀ v u β α p o, e v u β α p (-o) = -e v u β α p o)
    (v' u' : Finset.Icc (0 : Fin N → ℤ) 1) (h : ¬ u'.1 ≤ v'.1) (x : γ.ChainGroup J v') :
    fullCubeDifferential (γ.ChainGroup J) (fun v u => cubeMap (pts v u) (e v u) (he v u))
        (of _ v' x) u' = 0 := by
  have h' : ¬ ∀ i, u'.1 i ≤ v'.1 i := fun h'' => h h''
  have key : ∀ f : ∀ v u, γ.ChainGroup J v →+ γ.ChainGroup J u,
      cubeComplexMap (γ.ChainGroup J) f 1 0 (of _ v' x) u' =
        if ∀ i, u'.1 i ≤ v'.1 i then f v' u' x else 0 := fun f => by
    simp [cubeComplexMap, DirectSum.sum_apply, DirectSum.of_apply]
  rw [fullCubeDifferential, key, if_neg h']

end InstantonFloer
