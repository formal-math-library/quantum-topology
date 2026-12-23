import Canon.Algebra.Homology.MatrixFactorization.Graded

universe v u

open CategoryTheory

namespace GradedMatrixFactorization

variable {R : Type u} [CommRing R] {σ : Type*} [SetLike σ R] [AddSubgroupClass σ R]
  {𝒜 : ℤ → σ} {δ : ℤ} {w : R}

/-- The unsigned swap of a graded factorization: `M¹ ⇄ M⁰` with the graded bases unchanged and the
differentials not negated, `d⁰ = d¹_M`, `d¹ = d⁰_M`; maps swap components. It is `parityShift`
without the sign on `d`.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §3, unnumbered (p. 19, prose).
Catalogue: qt-def-grading-shift-m-of-a-graded-factorization. -/
def unsignedSwap :
    GradedMatrixFactorization.{v} 𝒜 δ w ⥤ GradedMatrixFactorization.{v} 𝒜 δ w where
  obj M := ⟨⟨M.X₁, M.X₀, M.d₁, M.d₀, M.d₀_comp_d₁, M.d₁_comp_d₀⟩,
    M.ι₁, M.ι₀, M.basis₁, M.basis₀, M.deg₁, M.deg₀, M.d₁_isHomogeneous, M.d₀_isHomogeneous⟩
  map f := ⟨⟨f.1.f₁, f.1.f₀, f.1.comm₁, f.1.comm₀⟩, f.2.2, f.2.1⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The isomorphism `M⟨1⟩ ≅` (unsigned swap of `M`) through `(id, -id)`: the identity on
`M⟨1⟩⁰ = M¹` and `-id` on `M⟨1⟩¹ = M⁰`, natural in `M`; it is its own inverse.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §3, unnumbered (p. 19, prose).
Catalogue: qt-def-grading-shift-m-of-a-graded-factorization. -/
def parityShiftIsoUnsignedSwap :
    (parityShift : GradedMatrixFactorization.{v} 𝒜 δ w ⥤ _) ≅ unsignedSwap :=
  NatIso.ofComponents
    (fun M =>
      { hom := ⟨⟨LinearMap.id, -LinearMap.id,
          LinearMap.ext fun x => show -(-(M.d₁ x)) = M.d₁ x from neg_neg _,
          LinearMap.ext fun (x : M.X₀) => show -(M.d₀ x) = M.d₀ (-x) from (map_neg _ _).symm⟩,
          fun n x hx => by rw [add_zero]; exact hx,
          fun n (x : M.X₀) hx i => by
            have h : M.basis₀.repr x i ∈ 𝒜 (n - M.deg₀ i) := hx i
            show M.basis₀.repr (-x) i ∈ 𝒜 (n + 0 - M.deg₀ i)
            rw [add_zero]
            convert neg_mem h using 1
            exact congrArg (fun f => f i) (map_neg M.basis₀.repr x)⟩
        inv := ⟨⟨LinearMap.id, -LinearMap.id,
          LinearMap.ext fun (x : M.X₁) => show -(M.d₁ x) = -(M.d₁ x) from rfl,
          LinearMap.ext fun (x : M.X₀) => show M.d₀ x = -(M.d₀ (-x)) by rw [map_neg, neg_neg]⟩,
          fun n x hx => by rw [add_zero]; exact hx,
          fun n (x : M.X₀) hx i => by
            have h : M.basis₀.repr x i ∈ 𝒜 (n - M.deg₀ i) := hx i
            show M.basis₀.repr (-x) i ∈ 𝒜 (n + 0 - M.deg₀ i)
            rw [add_zero]
            convert neg_mem h using 1
            exact congrArg (fun f => f i) (map_neg M.basis₀.repr x)⟩
        hom_inv_id := Subtype.ext (Duplex.Hom.ext (LinearMap.ext fun _ => rfl)
          (LinearMap.ext fun x => neg_neg x))
        inv_hom_id := Subtype.ext (Duplex.Hom.ext (LinearMap.ext fun _ => rfl)
          (LinearMap.ext fun x => neg_neg x)) })
    fun {M N} f => Subtype.ext (Duplex.Hom.ext (LinearMap.ext fun _ => rfl)
      (LinearMap.ext fun x => show -(f.1.f₀ x) = f.1.f₀ (-x) from (map_neg _ _).symm))

/-- The signed shift `⟨1⟩` of §3 and the unsigned swap are isomorphic functors through `(id, -id)`:
there is a natural isomorphism whose component at every `M` is the identity on `M⟨1⟩⁰ = M¹` and
`-id` on `M⟨1⟩¹ = M⁰`.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §3, unnumbered (p. 19, prose).
Catalogue: qt-def-grading-shift-m-of-a-graded-factorization. -/
theorem parityShift_iso_unsignedSwap :
    ∃ e : (parityShift : GradedMatrixFactorization.{v} 𝒜 δ w ⥤ _) ≅ unsignedSwap,
      ∀ M, (e.hom.app M).1.f₀ = LinearMap.id ∧ (e.hom.app M).1.f₁ = -LinearMap.id :=
  ⟨parityShiftIsoUnsignedSwap, fun _ => ⟨rfl, rfl⟩⟩

end GradedMatrixFactorization
