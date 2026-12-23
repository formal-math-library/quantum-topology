import Canon.AlgebraicGeometry.Curve.ThetaCharacteristic
import Canon.AlgebraicGeometry.Modules.CoherentSheaf.Stability
import Canon.AlgebraicGeometry.Stack.BunG
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.FieldTheory.Perfect
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.Valuation.ValuationSubring

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory

namespace AlgebraicGeometry

/-- The `n`-th infinitesimal neighbourhood `x^{(n)} = V(I_x^{n+1}) ⊂ X` of a point `x : S ⟶ X`
(`x^{(0)}` is the image of `x`), as an object of `Over X`.
See more: gaitsgory-outline-gl2, §1.6.3, unnumbered.
See more: gaitsgory-seminar-notes-2009, §2.8, unnumbered.
Catalogue: rt-def-moduli-bundles-level-structure. -/
def Scheme.Hom.infinitesimalNbhd {S X : Scheme.{u}} (x : S ⟶ X) (n : ℕ) : Over X :=
  (Scheme.IdealSheafData.subschemeFunctor X).obj (Opposite.op (x.ker ^ (n + 1)))

/-- The closed immersion `x^{(m)} ↪ x^{(n)}` for `m ≤ n`.
See more: gaitsgory-outline-gl2, §1.6.3, unnumbered.
See more: gaitsgory-seminar-notes-2009, §2.8, unnumbered.
Catalogue: rt-def-moduli-bundles-level-structure. -/
def Scheme.Hom.infinitesimalNbhdMap {S X : Scheme.{u}} (x : S ⟶ X) {m n : ℕ} (h : m ≤ n) :
    x.infinitesimalNbhd m ⟶ x.infinitesimalNbhd n :=
  (Scheme.IdealSheafData.subschemeFunctor X).map (homOfLE (Scheme.IdealSheafData.le_def.2
    fun U => by
      simpa only [IdealSheafData.ideal_pow, Pi.pow_apply] using
        Ideal.pow_le_pow_right (I := x.ker.ideal U) (by omega))).op

variable {X S : Scheme.{u}}

/-- `Bun_{𝒢,x}`: a point `(T, P)` of `Bun_𝒢` with a full level structure at `x`, i.e. sections of
`P` over every `x^{(n)} ×_S T`, compatible under the closed immersions `x^{(m)} ↪ x^{(n)}`.
See more: gaitsgory-outline-gl2, §1.6.3, unnumbered.
See more: gaitsgory-seminar-notes-2009, §2.8, unnumbered.
Catalogue: rt-con-bun-g-x-moduli-g-bundles-full-level-structure-point. -/
structure Bun.LevelStructure (p : X ⟶ S) (𝒢 : Over X) [GrpObj 𝒢] (x : S ⟶ X) where
  /-- The underlying point `(T, P)` of `Bun_𝒢`. -/
  toBun : Bun p 𝒢
  /-- The trivialisation of `P` on `x^{(n)} ×_S T`. -/
  triv : ∀ n : ℕ, x.infinitesimalNbhd n ⊗ (Over.pullback p).obj toBun.base ⟶ toBun.torsor.tot
  triv_proj : ∀ n, triv n ≫ toBun.torsor.proj = snd _ _
  triv_compat : ∀ {m n : ℕ} (h : m ≤ n), (x.infinitesimalNbhdMap h ▷ _) ≫ triv n = triv m

/-- Morphisms of `Bun_{𝒢,x}`: morphisms of `Bun_𝒢` carrying the level structures to each other.
See more: gaitsgory-outline-gl2, §1.6.3, unnumbered.
See more: gaitsgory-seminar-notes-2009, §2.8, unnumbered.
Catalogue: rt-con-bun-g-x-moduli-g-bundles-full-level-structure-point. -/
instance (p : X ⟶ S) (𝒢 : Over X) [GrpObj 𝒢] (x : S ⟶ X) :
    Category (Bun.LevelStructure p 𝒢 x) where
  Hom a b := {f : a.toBun ⟶ b.toBun // ∀ n, a.triv n ≫ Bun.Hom.tot f =
    (_ ◁ (Over.pullback p).map (Bun.Hom.base f)) ≫ b.triv n}
  id a := ⟨𝟙 a.toBun, fun n => by
    change a.triv n ≫ 𝟙 _ = (_ ◁ (Over.pullback p).map (𝟙 _)) ≫ a.triv n
    simp only [Category.comp_id, CategoryTheory.Functor.map_id, whiskerLeft_id,
      Category.id_comp]⟩
  comp {a b c} f g := ⟨f.1 ≫ g.1, fun n => by
    change a.triv n ≫ (Bun.Hom.tot f.1 ≫ Bun.Hom.tot g.1) =
      (_ ◁ (Over.pullback p).map (Bun.Hom.base f.1 ≫ Bun.Hom.base g.1)) ≫ c.triv n
    rw [Functor.map_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc, ← g.2 n,
      reassoc_of% (f.2 n)]⟩
  id_comp f := Subtype.ext (Category.id_comp f.1)
  comp_id f := Subtype.ext (Category.comp_id f.1)
  assoc f g h := Subtype.ext (Category.assoc f.1 g.1 h.1)

/-- Twisted bundles `Bun~_𝒢`, for a homomorphism `χ : 𝒢 → 𝒢'` (`C G → G_gr`) and a `𝒢'`-torsor `Q`
on `X` (the frame bundle of `K_Σ`): a point `(T, P)` of `Bun_𝒢` with a `χ`-equivariant map
`P → Q`, equivalently an isomorphism `χ_* P ≅ Q ×_S T` (for `χ` with kernel `G`: `P/G ≅ K_Σ`).
See more: ben-zvi-sakellaridis-venkatesh-relative, Definition C.7.1(1).
Catalogue: rt-def-moduli-stack-twisted-g-bundles. -/
structure Bun.Twisted (p : X ⟶ S) {𝒢 𝒢' : Over X} [GrpObj 𝒢] [GrpObj 𝒢'] (χ : 𝒢 ⟶ 𝒢')
    [IsMonHom χ] (Q : Scheme.Torsor 𝒢' (Over.mk (𝟙 X))) where
  /-- The underlying point `(T, P)` of `Bun_𝒢`. -/
  toBun : Bun p 𝒢
  /-- The equivariant map `P → Q` over `X`. -/
  twist : toBun.torsor.tot ⟶ Q.tot
  twist_smul : ModObj.smul (M := 𝒢) (X := toBun.torsor.tot) ≫ twist =
    (χ ⊗ₘ twist) ≫ ModObj.smul (M := 𝒢') (X := Q.tot)

/-- Morphisms of twisted bundles: morphisms of `Bun_𝒢` commuting with the maps to `Q`.
See more: ben-zvi-sakellaridis-venkatesh-relative, Definition C.7.1(1).
Catalogue: rt-def-moduli-stack-twisted-g-bundles. -/
instance (p : X ⟶ S) {𝒢 𝒢' : Over X} [GrpObj 𝒢] [GrpObj 𝒢'] (χ : 𝒢 ⟶ 𝒢') [IsMonHom χ]
    (Q : Scheme.Torsor 𝒢' (Over.mk (𝟙 X))) : Category (Bun.Twisted p χ Q) where
  Hom a b := {f : a.toBun ⟶ b.toBun // Bun.Hom.tot f ≫ b.twist = a.twist}
  id a := ⟨𝟙 a.toBun, Category.id_comp a.twist⟩
  comp {a b c} f g := ⟨f.1 ≫ g.1, by
    change (Bun.Hom.tot f.1 ≫ Bun.Hom.tot g.1) ≫ c.twist = a.twist
    rw [Category.assoc, g.2, f.2]⟩
  id_comp f := Subtype.ext (Category.id_comp f.1)
  comp_id f := Subtype.ext (Category.comp_id f.1)
  assoc f g h := Subtype.ext (Category.assoc f.1 g.1 h.1)

namespace Scheme

variable {Y : Scheme.{u}} {k : CommRingCat.{u}} (f : Y ⟶ Spec k)

/-- `Ω^{⊗j}`, the `j`-fold tensor power of `Ω = Ω¹_{Y/k}` for `f : Y ⟶ Spec k`
(`Ω^{⊗0} = 𝒪_Y`), built by tensoring `j` times with `relativeDifferentials f`.
See more: fgv-whittaker-patterns, §3.4, unnumbered.
Catalogue: rt-con-dual-vector-bundles-e-k-e-k-c-k. -/
def canonicalPower (j : ℕ) : Y.Modules :=
  (fun E => Modules.tensorObj E (relativeDifferentials f))^[j] (SheafOfModules.unit Y.ringCatSheaf)

/-- The fibre of `E_k → C_k` over `M_k` (with `j = k - 1`): sections `s_k ∈ Hom(Ω^{k-1}, M_k)`.
See more: fgv-whittaker-patterns, §3.4, unnumbered.
Catalogue: rt-con-dual-vector-bundles-e-k-e-k-c-k. -/
abbrev canonicalSectionsFiber (j : ℕ) (M : Y.Modules) : Type _ := canonicalPower f j ⟶ M

/-- The fibre of `E_k^∨ → C_k` over `M_k` (`j = k - 1`): extensions
`0 → Ω^k → M_{k+1} → M_k → 0`.
See more: fgv-whittaker-patterns, §3.4, unnumbered.
Catalogue: rt-con-dual-vector-bundles-e-k-e-k-c-k. -/
structure CanonicalExtension (j : ℕ) (M : Y.Modules) where
  /-- The middle term `M_{k+1}`. -/
  mid : Y.Modules
  /-- The inclusion `Ω^k → M_{k+1}`. -/
  i : canonicalPower f (j + 1) ⟶ mid
  /-- The projection `M_{k+1} → M_k`. -/
  π : mid ⟶ M
  w : i ≫ π = 0
  shortExact : (ShortComplex.mk i π w).ShortExact

/-- The groupoid of extensions `E_k^∨` over `M_k`: a morphism is `mid ⟶ mid'` commuting with the
inclusions of `Ω^k` and the projections to `M_k` (an isomorphism by the short five lemma).
See more: fgv-whittaker-patterns, §3.4, unnumbered.
Catalogue: rt-con-dual-vector-bundles-e-k-e-k-c-k. -/
instance (j : ℕ) (M : Y.Modules) : Category (CanonicalExtension f j M) where
  Hom a b := {g : a.mid ⟶ b.mid // a.i ≫ g = b.i ∧ g ≫ b.π = a.π}
  id a := ⟨𝟙 a.mid, Category.comp_id a.i, Category.id_comp a.π⟩
  comp {a b c} g h := ⟨g.1 ≫ h.1, by rw [← Category.assoc, g.2.1, h.2.1],
    by rw [Category.assoc, h.2.2, g.2.2]⟩
  id_comp g := Subtype.ext (Category.id_comp g.1)
  comp_id g := Subtype.ext (Category.comp_id g.1)
  assoc g h l := Subtype.ext (Category.assoc g.1 h.1 l.1)

end Scheme

end AlgebraicGeometry

open TensorProduct in
/-- The determinant line `det A ⊗ (det B)^∨` of the virtual space `[A] - [B]`, `det = ⋀^top`.
See more: glc-ii-kac-moody-fle, §10.1.10, equation (10.5).
Catalogue: rt-con-tate-line-bundle. -/
abbrev Module.detRatio (k A B : Type*) [Field k] [AddCommGroup A] [Module k A] [AddCommGroup B]
    [Module k B] := ⋀[k]^(Module.finrank k A) A ⊗[k] Module.Dual k (⋀[k]^(Module.finrank k B) B)

/-- The relative determinant `det(Λ₁/L) ⊗ det(Λ₂/L)^{-1}` of lattices `Λ₁, Λ₂ ⊃ L`: the fibre of
`L^loc_Tate` at a point of `Hecke^loc_G`, with `Λᵢ = Γ(D_x, 𝔤_{P^i}) ⊂ Γ(D_x^×, 𝔤_{P^1})`.
See more: glc-ii-kac-moody-fle, §10.1.10, equation (10.5).
Catalogue: rt-con-tate-line-bundle. -/
abbrev Submodule.relativeDeterminant {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    (L Λ₁ Λ₂ : Submodule k V) (_h₁ : L ≤ Λ₁) (_h₂ : L ≤ Λ₂) :=
  Module.detRatio k (Λ₁ ⧸ L.comap Λ₁.subtype) (Λ₂ ⧸ L.comap Λ₂.subtype)

/-- `det RΓ = det H⁰ ⊗ (det H¹)^∨` for a complex `d : C⁰ → C¹` computing `RΓ(X, 𝔤_F)`: the
fibre of `ω_{Bun_G} = det L_{Bun_G}` at `F`.
See more: beilinson-drinfeld-hitchin, §2.1.1, unnumbered.
Catalogue: rt-def-dualizing-canonical-bundle-moduli-stack. -/
abbrev LinearMap.detCohomology {k C₀ C₁ : Type*} [Field k] [AddCommGroup C₀] [Module k C₀]
    [AddCommGroup C₁] [Module k C₁] (d : C₀ →ₗ[k] C₁) :=
  Module.detRatio k (LinearMap.ker d) (C₁ ⧸ LinearMap.range d)

/-- A spin structure on the curve with function field `K ⊃ k`, recorded as `ω = s²` for the
rational section `s` of `K^{1/2}`: a nonzero rational differential with `ω = u f² dπ` (even
order) at every place `O ⊃ k` with uniformiser `π`; then `K^{1/2} = 𝒪(div(ω)/2)`. The base field
`k` is perfect (as `𝔽_q` and `ℂ` in the source), so `dπ` generates `Ω_{O/k}` and the clause means
`ord_O(ω)` even; over an imperfect `k`, `dπ` can vanish at a place and the clause is vacuous there.
See more: ben-zvi-sakellaridis-venkatesh-relative, §10.1.2.
Catalogue: rt-def-spin-structure. -/
structure FunctionField.SpinStructure (k K : Type*) [Field k] [PerfectField k] [Field K]
    [Algebra k K] where
  /-- The differential `ω = s²`. -/
  form : Ω[K⁄k]
  form_ne_zero : form ≠ 0
  even_order : ∀ O : ValuationSubring K, (∀ c : k, algebraMap k K c ∈ O) → O ≠ ⊤ →
    ∃ π : O, Irreducible π ∧ ∃ (v : Oˣ) (f : K), f ≠ 0 ∧
      form = (((v : O) : K) * f ^ 2) • KaehlerDifferential.D k K (π : K)

/-- The divisor map `s`: the divisor of `Λⁿβ : Λⁿ M → Λⁿ M'` on a chart `Spec R` trivialising
`M, M'`, the ideal `(det β)`.
See more: gaitsgory-vanishing-conjecture, §1.1, prose.
Catalogue: rt-con-divisor-map-s-mod-d-n-x. -/
def LinearMap.detDivisor {R : Type*} [CommRing R] {n : ℕ} (β : (Fin n → R) →ₗ[R] (Fin n → R)) :
    Ideal R := Ideal.span {LinearMap.det β}

/-- `Mod_{n,++}` on a chart `Spec R ∋ x = V(t)`: `emb = t · β` for an embedding `β : M₀ ↪ M(x)` of
rank-`n` bundles (`det emb` a nonzerodivisor), with `det M₀ ⊂ (det M)(x)`, i.e. `t^{n-1} ∣ det emb`.
`t` is a nonzerodivisor, so `M(x) = t⁻¹M` and `β = t⁻¹ · emb` make sense; `V(t)` may be any
effective Cartier divisor of the chart (the source's is the point `x`).
See more: fgv-whittaker-patterns, §A.4, unnumbered.
Catalogue: rt-con-moduli-stack-mod-d-n-pointed-embeddings-bundles-bounded-det-. -/
structure AlgebraicGeometry.BoundedDetEmbedding (R : Type*) [CommRing R] (n : ℕ) where
  /-- The local equation of the point `x`. -/
  t : R
  t_mem : t ∈ nonZeroDivisors R
  /-- `t · β : M₀ → M` in the trivialisations. -/
  emb : (Fin n → R) →ₗ[R] (Fin n → R)
  det_mem : LinearMap.det emb ∈ nonZeroDivisors R
  det_dvd : t ^ (n - 1) ∣ LinearMap.det emb

/-- `Mod_{n,+-} ⊂ Mod_{n,++}`: `det M₀ ⊂ det M`, i.e. `tⁿ ∣ det(t · β)`.
See more: fgv-whittaker-patterns, §A.4, unnumbered.
Catalogue: rt-con-closed-substack-mod-d-n-where-determinant-embedding-sharpens. -/
def AlgebraicGeometry.BoundedDetEmbedding.IsSharp {R : Type*} [CommRing R] {n : ℕ}
    (e : BoundedDetEmbedding R n) : Prop :=
  e.t ^ n ∣ LinearMap.det e.emb
