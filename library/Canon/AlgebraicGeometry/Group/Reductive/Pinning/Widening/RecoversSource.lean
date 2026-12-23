import Mathlib.Algebra.AffineMonoid.UniqueSums
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.LinearAlgebra.FreeModule.PID
import Canon.AlgebraicGeometry.Group.Reductive.Pinning.Sanity

noncomputable section
open HopfAlgebra RootPairing
namespace ReductivePinningSanity

/-- The character lattice `X = X^*(T)` of a split reductive group is torsion-free: the root
datum's perfect pairing embeds `X` in `Hom(Y, ℤ)`.
See more: frenkel-lectures-langlands-cft, §5.1, p. 56. -/
theorem splitReductiveGroup_isAddTorsionFree {k H ι X Y : Type} [CommRing k]
    [CommRing H] [HopfAlgebra k H] [Finite ι] [AddCommGroup X] [AddCommGroup Y]
    [Module.Finite ℤ X] [Module.Finite ℤ Y] (G : SplitReductiveGroup k H ι X Y) :
    IsAddTorsionFree X := by
  refine ⟨fun n hn a b hab => ?_⟩
  have key : G.rootDatum.toLinearMap a = G.rootDatum.toLinearMap b := by
    ext y
    have h := congrArg (fun x => G.rootDatum.toLinearMap x y) hab
    simp only [map_nsmul, LinearMap.smul_apply] at h
    exact IsAddTorsionFree.nsmul_right_injective hn h
  exact (LinearMap.IsPerfPair.bijective_left (p := G.rootDatum.toLinearMap)).1 key

/-- The split torus `T = Spec k[X]` of a split reductive group is (informally) a product of
copies of `𝔾_m`: its character lattice `X` is free, being torsion-free and of finite rank by the
hypothesis `Module.Finite ℤ X`.
See more: frenkel-lectures-langlands-cft, §5.1, p. 56. -/
theorem splitReductiveGroup_free_characters {k H ι X Y : Type} [CommRing k]
    [CommRing H] [HopfAlgebra k H] [Finite ι] [AddCommGroup X] [AddCommGroup Y]
    [Module.Finite ℤ X] [Module.Finite ℤ Y] (G : SplitReductiveGroup k H ι X Y) :
    Module.Free ℤ X := by
  have := splitReductiveGroup_isAddTorsionFree G
  infer_instance

/-- Over a domain `k` the coordinate ring `H` of a split reductive group is a domain, so
(informally) `G = Spec H` is irreducible, hence connected: the big cell embeds `H` in the domain
`k[X][x_α]`. Agrees with the source where `k` is a domain (the source's `F_q` is one); where `k`
is not a domain `H` need not be a domain (`splitReductiveGroup_zmod6_not_isDomain`), and the
source does not treat that case.
See more: frenkel-lectures-langlands-cft, §5.1, p. 56. -/
theorem splitReductiveGroup_isDomain {k H ι X Y : Type} [CommRing k] [IsDomain k]
    [CommRing H] [HopfAlgebra k H] [Finite ι] [AddCommGroup X] [AddCommGroup Y]
    [Module.Finite ℤ X] [Module.Finite ℤ Y] (G : SplitReductiveGroup k H ι X Y) :
    IsDomain H := by
  have := splitReductiveGroup_isAddTorsionFree G
  have : AddGroup.FG X := Module.Finite.iff_addGroup_fg.mp inferInstance
  have : TwoUniqueSums X := inferInstance
  obtain ⟨u, -, -, -, lneg, lpos, -, -, -, -, hinj, -⟩ := G.exists_rootHom
  exact Function.Injective.isDomain
    ((bigCellMap (G.torus : H →ₐ[k] AddMonoidAlgebra k X) u lneg lpos).toRingHom) hinj

/-- Outside the source's setting: over `ℤ/6`, which is not a domain, the split torus `𝔾_m` is
split reductive and its coordinate ring `(ℤ/6)[ℤ]` is not a domain (`2 · 3 = 0`); informally, its
spectrum is not connected. The source, working over `F_q`, never meets such a base.
See more: frenkel-lectures-langlands-cft, §5.1, p. 56. -/
theorem splitReductiveGroup_zmod6_not_isDomain :
    Nonempty (SplitReductiveGroup (ZMod 6) (AddMonoidAlgebra (ZMod 6) ℤ) Empty ℤ ℤ) ∧
      ¬ IsDomain (AddMonoidAlgebra (ZMod 6) ℤ) := by
  refine ⟨⟨splitTorus (ZMod 6)⟩, fun h => ?_⟩
  have h23 : (AddMonoidAlgebra.single 0 2 : AddMonoidAlgebra (ZMod 6) ℤ) *
      AddMonoidAlgebra.single 0 3 = 0 := by
    rw [AddMonoidAlgebra.single_mul_single, add_zero]
    exact AddMonoidAlgebra.single_eq_zero.mpr (by decide)
  rcases mul_eq_zero.mp h23 with h2 | h3
  · exact absurd (AddMonoidAlgebra.single_eq_zero.mp h2) (by decide)
  · exact absurd (AddMonoidAlgebra.single_eq_zero.mp h3) (by decide)

/-- In the source's own setting, over the finite field `F_5`, `GL₂` is a split reductive group
(informally: roots `±(e₁ - e₂)` and the diagonal torus, as for the source's `G = GL_n` on p. 57).
See more: frenkel-lectures-langlands-cft, §5.1, p. 56. -/
theorem nonempty_splitReductiveGroup_gl2_zmod5 :
    Nonempty (SplitReductiveGroup (ZMod 5) (GL2.GL2 (ZMod 5)) Bool GL2.XG (ℤ × ℤ)) :=
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  ⟨GL2.gl2Split⟩

end ReductivePinningSanity
end

noncomputable section
open HopfAlgebra RootPairing
namespace ReductivePinningSanity

/-- `cocharacter` gives the whole group of cocharacters `X_•(T) = Hom(K^*, T(K))`: over a domain
`k` it is a bijection from `Y` onto the bialgebra maps `k[X] → k[ℤ]`, that is, informally, onto
`Hom(𝔾_m, T)`; the first clause is also informal: the group law and the points over `K` are not
stated.
Agrees with the source where `k` is a domain; the source's field `K` is one, and the formula
`Hom(K^*, T(K))` is the source's; over the zero ring it fails,
see `splitTorus_cocharacter_not_injective_unit`.
See more: decataldo-migliorini-decomposition, §4.5, unnumbered (p. 70). -/
theorem cocharacter_bijective {k H ι X Y : Type}
    [CommRing k] [IsDomain k]
    [CommRing H] [HopfAlgebra k H] [Finite ι] [AddCommGroup X] [AddCommGroup Y]
    [Module.Finite ℤ X] [Module.Finite ℤ Y] (G : SplitReductiveGroup k H ι X Y) :
    Function.Bijective G.cocharacter := by
  have hb : Function.Bijective (fun f : X →ₗ[ℤ] ℤ => f.toAddMonoidHom) :=
    ⟨fun f g h => LinearMap.ext fun x => DFunLike.congr_fun h x,
      fun f => ⟨f.toIntLinearMap, AddMonoidHom.ext fun _ => rfl⟩⟩
  have h : G.cocharacter = AddMonoidAlgebra.mapDomainBialgHomEquiv ∘
      (fun f : X →ₗ[ℤ] ℤ => f.toAddMonoidHom) ∘ G.rootDatum.toLinearMap.flip := by
    funext y
    rfl
  rw [h]
  exact AddMonoidAlgebra.mapDomainBialgHomEquiv.bijective.comp
    (hb.comp (LinearMap.IsPerfPair.bijective_right (p := G.rootDatum.toLinearMap)))

/-- Off the source's regime: over the zero ring `k = Unit` the cocharacter map of the split torus
`𝔾_m` is not injective (`k[ℤ] = 0`, so all bialgebra maps `k[ℤ] → k[ℤ]` agree, while `Y = ℤ`);
the source has a field `K`, over which `cocharacter_bijective`
holds. The zero ring is a degenerate base: no nonzero base that is not a domain is tested here.
See more: decataldo-migliorini-decomposition, §4.5, unnumbered (p. 70). -/
theorem splitTorus_cocharacter_not_injective_unit :
    ¬ Function.Injective (splitTorus Unit).cocharacter := fun h => by
  have h01 : (0 : AddMonoidAlgebra Unit ℤ) = 1 :=
    calc (0 : AddMonoidAlgebra Unit ℤ) = algebraMap Unit (AddMonoidAlgebra Unit ℤ) 0 :=
          (map_zero _).symm
      _ = algebraMap Unit (AddMonoidAlgebra Unit ℤ) 1 := rfl
      _ = 1 := map_one _
  have := subsingleton_of_zero_eq_one h01
  exact zero_ne_one (h (BialgHom.ext fun _ => Subsingleton.elim _ _) : (0 : ℤ) = 1)

end ReductivePinningSanity
end
