import Canon.AlgebraicGeometry.Shtuka.Lafforgue.CreationAnnihilation
import Mathlib.FieldTheory.Finite.Basic

universe w u
noncomputable section

open CategoryTheory MonoidalCategory HopfAlgebra

variable (k : Type*) [Field k] [Fintype k] (H : Type*) [CommRing H] [HopfAlgebra k H]
  (R : Type*) [CommRing R] [Algebra k R]

/-- `(Id × Frob_{S/v})^*` on `R((t))`, `Σ aᵢ tⁱ ↦ Σ aᵢ^{q_v} tⁱ`: the `#k`-power Frobenius of `R` on
the coefficients, fixing `t`. It is Canon's `LaurentSeries.mapAlgHom`
(`AffineGrassmannian.Schubert`) at the relative Frobenius `FiniteField.frobeniusAlgHom k R`.
See more: lafforgue-v-chtoucas, §6.4, unnumbered, p. 88 (equations (6.24)-(6.26)).
Catalogue: nt-def-local-shtuka. -/
def LaurentSeries.coeffFrobenius : LaurentSeries R →ₐ[k] LaurentSeries R :=
  LaurentSeries.mapAlgHom (FiniteField.frobeniusAlgHom k R)

namespace AlgebraicGeometry

set_option quotPrecheck false in set_option hygiene false in
/-- `R[[t]]/(tⁿ)`, the functions on `Γ_{nv}`. -/
local notation "𝒪[" n "]" => PowerSeries R ⧸ Ideal.span {(PowerSeries.X : PowerSeries R) ^ n}

set_option quotPrecheck false in set_option hygiene false in
/-- `G(R[[t]]) → G(R[[t]]/(tⁿ))`. -/
local notation "red[" n "]" =>
  pointsMap k H (Ideal.Quotient.mkₐ k (Ideal.span {(PowerSeries.X : PowerSeries R) ^ n}))

set_option quotPrecheck false in set_option hygiene false in
/-- `G_{mv}(R) → G_{nv}(R)` for `n ≤ m` (the hypothesis `hnm`). -/
local notation "red[" m "↠" n "]" => pointsMap k H (Ideal.Quotient.factorₐ k
  (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow (PowerSeries.X : PowerSeries R) hnm) :
    Ideal.span {(PowerSeries.X : PowerSeries R) ^ m} ≤ Ideal.span {PowerSeries.X ^ n}))

set_option quotPrecheck false in set_option hygiene false in
/-- `(Id × Frob_{S/v})^*` on `G_{nv}(R) = G(R[[t]]/(tⁿ))`. -/
local notation "σ[" n "]" => pointsMap k H (Ideal.quotientMapₐ _
  (PowerSeries.mapAlgHom (FiniteField.frobeniusAlgHom k R))
  (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.subset_span (by
    rw [map_pow, PowerSeries.mapAlgHom_apply, PowerSeries.map_X]; rfl)))) :
  𝒪[n] →ₐ[k] 𝒪[n])

set_option quotPrecheck false in set_option hygiene false in
/-- `G(R[[t]]) → G(R((t)))`. -/
local notation "ι" => ArcGroup.toLoopGroup k H R

/-- A local chtouca over `S = Spec R` (`R` a `k(v)`-algebra) in trivialisations:
`Ĝ₀ --φ̂₁--> Ĝ₁ --φ̂₂--> Ĝ₂` with modifications at `v` and `θ : Ĝ₂ ≅ (Id_{∞v} × Frob_{S/v})^*Ĝ₀`
over `Γ_{∞v}`; its isomorphisms are `LocalChtouca.Iso`.
See more: lafforgue-v-chtoucas, §6.4, unnumbered, p. 88 (equations (6.24)-(6.26)).
Catalogue: nt-def-local-shtuka. -/
structure LocalChtouca where
  /-- `φ̂₁ : Ĝ₀ ⇢ Ĝ₁`. -/
  φ₁ : LoopGroup k H R
  /-- `φ̂₂ : Ĝ₁ ⇢ Ĝ₂`. -/
  φ₂ : LoopGroup k H R
  /-- `θ : Ĝ₂ ≅ (Id_{∞v} × Frob_{S/v})^*Ĝ₀`. -/
  θ : ArcGroup k H R

variable {k H R} in
/-- An isomorphism of local chtoucas: changes `hᵢ` of the trivialisations of `Ĝᵢ` over `Γ_{∞v}`
with `φ'ᵢ hᵢ₋₁ = hᵢ φᵢ` and `θ' h₂ = σ(h₀) θ`, `σ = (Id_{∞v} × Frob_{S/v})^*`.
See more: lafforgue-v-chtoucas, §6.4, unnumbered, p. 88 (equations (6.24)-(6.26)).
Catalogue: nt-def-local-shtuka. -/
structure LocalChtouca.Iso (c c' : LocalChtouca k H R) where
  /-- The change of trivialisation of `Ĝ₀`. -/
  h₀ : ArcGroup k H R
  /-- The change of trivialisation of `Ĝ₁`. -/
  h₁ : ArcGroup k H R
  /-- The change of trivialisation of `Ĝ₂`. -/
  h₂ : ArcGroup k H R
  comm₁ : c'.φ₁ * ι h₀ = ι h₁ * c.φ₁
  comm₂ : c'.φ₂ * ι h₁ = ι h₂ * c.φ₂
  comm_θ : c'.θ * h₂ =
    pointsMap k H (PowerSeries.mapAlgHom (FiniteField.frobeniusAlgHom k R)) h₀ * c.θ

/-- An `S`-point of `Cht^{({1},{2}),res(m,n)}_{V⊠V*}` in trivialisations: a point `(φ₁, φ₂)` of
`Gr^{({1},{2})}_{Δ(v)}` in the bound `Z` (`V ⊠ V*`) and
`θ : G_{2,mv}|_{nv} ≅ (Id_{nv} × Frob_{S/v})^*G_{0,nv}`, a point of `G_{nv}(R)`; `m` enters through
the isomorphisms `RestrictedChtouca.Iso`.
See more: lafforgue-v-chtoucas, §6.4, unnumbered, pp. 88-89 (equations (6.27)-(6.29)).
Catalogue: nt-def-restricted-chtouca-chtouca-restreint-and-the-stack-cht-1-2-r. -/
structure RestrictedChtouca (Z : Set (LoopGroup k H R × LoopGroup k H R)) (n : ℕ) where
  /-- `φ₁ : Ĝ₀ ⇢ Ĝ₁`. -/
  φ₁ : LoopGroup k H R
  /-- `φ₂ : Ĝ₁ ⇢ Ĝ₂`. -/
  φ₂ : LoopGroup k H R
  mem : (φ₁, φ₂) ∈ Z
  /-- `θ : Ĝ₂|_{Γ_{nv}} ≅ (Id_{nv} × Frob_{S/v})^*(Ĝ₀|_{Γ_{nv}})`. -/
  θ : Points k H 𝒪[n]

variable {k H R} in
/-- An isomorphism in `Cht^{({1},{2}),res(m,n)}_{V⊠V*}`: a change `h₂ ∈ G_{mv}(R)` of the
trivialisation of `G_{2,mv}`, the only datum (the automorphisms lie in `G_{mv}(R)`), such that
some `h₀, h₁ ∈ G(R[[t]])` and a lift `h ∈ G(R[[t]])` of `h₂` carry `(φ₁, φ₂)` to `(φ'₁, φ'₂)` in
`Gr^{({1},{2})}_{Δ(v)}` and `θ' h₂ = σ(h₀) θ` on `Γ_{nv}`. `(h₀, h₁, h)` are not data: the
morphism depends on `h₂` only, which is the quotient by `G_{mv}`, not by `G_{∞v}`.
See more: lafforgue-v-chtoucas, §6.4, unnumbered, pp. 88-89 (equations (6.27)-(6.29)).
Catalogue: nt-def-restricted-chtouca-chtouca-restreint-and-the-stack-cht-1-2-r. -/
structure RestrictedChtouca.Iso {Z : Set (LoopGroup k H R × LoopGroup k H R)} {n : ℕ}
    (m : ℕ) (hnm : n ≤ m) (c c' : RestrictedChtouca k H R Z n) where
  /-- The change of trivialisation of `G_{2,mv}`. -/
  h₂ : Points k H 𝒪[m]
  /-- `h₂` lifts to `h` with `φ'₁ h₀ = h₁ φ₁`, `φ'₂ h₁ = h φ₂` and `θ' h₂ = σ(h₀) θ`. -/
  comm : ∃ h₀ h₁ h : ArcGroup k H R, red[m] h = h₂ ∧ c'.φ₁ * ι h₀ = ι h₁ * c.φ₁ ∧
    c'.φ₂ * ι h₁ = ι h * c.φ₂ ∧ c'.θ * red[m ↠ n] h₂ = σ[n] (red[n] h₀) * c.θ

variable {k H R} in
/-- The partial Frobenius `Fr^{res(m,n)}_{1/k(v)}`: a restricted chtouca `(φ₁, φ₂, θ)` goes to the
point `Ĝ₁ --φ₂--> Ĝ₂ --σ(φ₁)θ̃--> (Id × Frob_{S/v})^*Ĝ₁` of `Gr^{({2},{1})}_{Δ(v)}/G_{nv}`, for a
lift `θ̃ ∈ G(R[[t]])` of `θ` (`_hθ`).
See more: lafforgue-v-chtoucas, §6.4, prose (pp. 91-93).
Catalogue: nt-con-partial-frobenius-morphism-3. -/
def RestrictedChtouca.partialFrobenius {Z : Set (LoopGroup k H R × LoopGroup k H R)} {n : ℕ}
    (c : RestrictedChtouca k H R Z n) (θ' : ArcGroup k H R) (_hθ : red[n] θ' = c.θ) :
    LoopGroup k H R × LoopGroup k H R :=
  (c.φ₂, pointsMap k H (LaurentSeries.coeffFrobenius k R) c.φ₁ * ι θ')

/-- The group `K_{m,n} ⊆ G_{mv}` (`n ≤ m`) at `R`: the preimage under `G_{mv} → G_{nv}` of the
Frobenius-fixed points `G(𝒪_{nv})`; `Cht_1^{res(m,n)} = v/K_{m,n}`.
See more: lafforgue-v-chtoucas, p. 91, prose.
Catalogue: nt-def-the-group-k-m-n. -/
def restrictedLevelSubgroup (m n : ℕ) (hnm : n ≤ m) : Subgroup (Points k H 𝒪[m]) where
  carrier := {g | σ[n] (red[m ↠ n] g) = red[m ↠ n] g}
  mul_mem' {a b} ha hb := by simp only [Set.mem_ofPred_eq, map_mul] at ha hb ⊢; rw [ha, hb]
  one_mem' := by simp only [Set.mem_ofPred_eq, map_one]
  inv_mem' {a} ha := by simp only [Set.mem_ofPred_eq, map_inv] at ha ⊢; rw [ha]

namespace Chtouca

variable (F : ShriekSheafFormalism.{w} (Type u)) {E LG Gr₁₂ Gr : Type u} [Field E] [Group LG]

/-- The local model `C♭^{Gr}` of (6.11), adjoint form `(p♭)_! i♭^* IC ⟶ E_v`, on
`Gr₁₂ ←i♭− Y♭ = π⁻¹(o) −p♭→ v`: `bc⁻¹` (base change `ν^*π_! ≅ p♭_! i♭^*`), then `ν^*ε` for
`ε = S(ev_V) : π_! IC ≅ S(V ⊗ V*) ⟶ S(𝟙) ≅ ν_! E_v` (`fusion`, `unit`), then `ν^*ν_! E_v ≅ E_v`.
See more: lafforgue-v-chtoucas, §6.3 b), equation (6.11), pp. 79-80.
Catalogue: nt-con-local-affine-grassmannian-model-of-the-cohomological-corresp. -/
def localModelCorrespondence (S : FDRep E LG ⥤ F.D Gr) (π : Gr₁₂ → Gr) (o : Gr) (IC : F.D Gr₁₂)
    (V Vd : FDRep E LG) [ExactPairing Vd V] (Ev : F.D PUnit.{u + 1})
    (fusion : (F.pushShriek (TypeCat.ofHom π)).obj IC ≅ S.obj (V ⊗ Vd))
    (unit : S.obj (𝟙_ _) ≅ (F.pushShriek (TypeCat.ofHom fun _ : PUnit.{u + 1} => o)).obj Ev)
    (bc : (F.pull (TypeCat.ofHom fun _ : PUnit.{u + 1} => o)).obj
        ((F.pushShriek (TypeCat.ofHom π)).obj IC) ≅
      (F.pushShriek (TypeCat.ofHom fun _ : ↥(π ⁻¹' {o}) => PUnit.unit)).obj
        ((F.pull (TypeCat.ofHom (Subtype.val : ↥(π ⁻¹' {o}) → Gr₁₂))).obj IC))
    (counit : (F.pull (TypeCat.ofHom fun _ : PUnit.{u + 1} => o)).obj
      ((F.pushShriek (TypeCat.ofHom fun _ : PUnit.{u + 1} => o)).obj Ev) ≅ Ev) :
    (F.pushShriek (TypeCat.ofHom fun _ : ↥(π ⁻¹' {o}) => PUnit.unit)).obj
        ((F.pull (TypeCat.ofHom (Subtype.val : ↥(π ⁻¹' {o}) → Gr₁₂))).obj IC) ⟶ Ev :=
  bc.inv ≫ (F.pull _).map (fusion.hom ≫ S.map (ε_ Vd V) ≫ unit.hom) ≫ counit.hom

end Chtouca

end AlgebraicGeometry
