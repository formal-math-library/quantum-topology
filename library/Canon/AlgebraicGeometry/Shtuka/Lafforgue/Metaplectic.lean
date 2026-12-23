import Canon.AlgebraicGeometry.AffineGrassmannian.Metaplectic
import Canon.AlgebraicGeometry.Shtuka.Lafforgue.Cohomology
import Canon.NumberTheory.Automorphic.FunctionField.HeckeFinite
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.DoubleCoset

universe u v w

noncomputable section

open CategoryTheory MonoidalCategory

/-- The surjection `F_q^* → µ_N`, `a ↦ a^{-(q-1)/N}`, for `N ∣ q - 1`.
See more: lafforgue-v-chtoucas, equation (14.4), p. 172, prose.
Catalogue: nt-def-n-torsor-bun-hat-g-n-f-q-over-bun-g-n-f-q. -/
def FiniteField.negPowRootsOfUnity (K : Type*) [Field K] [Fintype K] {N : ℕ}
    (hN : N ∣ Fintype.card K - 1) : Kˣ →* rootsOfUnity N K :=
  (zpowGroupHom (-((Fintype.card K - 1) / N : ℕ) : ℤ)).codRestrict _ fun a => by
    have h : a ^ (Fintype.card K - 1) = 1 :=
      Units.ext (by simpa only [Units.val_pow_eq_pow_val, Units.val_one] using
        FiniteField.pow_card_sub_one_eq_one (a : K) a.ne_zero)
    rw [mem_rootsOfUnity, zpowGroupHom_apply, zpow_neg, inv_pow, zpow_natCast, ← pow_mul,
      Nat.div_mul_cancel hN, h, inv_one]

namespace AlgebraicGeometry.BeilinsonDrinfeld

variable {K : Type u} [Field K] [Fintype K] {N : ℕ} (hN : N ∣ Fintype.card K - 1)

/-- The `µ_N`-torsor attached to an `F_q`-line `M`: the image of the `F_q^*`-torsor of
trivialisations `t : F_q ≃ M` under `a ↦ a^{-(q-1)/N}`, i.e. pairs `(t, z)` modulo
`(a • t, z) ~ (t, a^{-(q-1)/N} z)`.
See more: lafforgue-v-chtoucas, equation (14.4), p. 172, prose.
Catalogue: nt-def-n-torsor-bun-hat-g-n-f-q-over-bun-g-n-f-q. -/
def MetaplecticFibre (M : Type*) [AddCommGroup M] [Module K M] : Type _ :=
  Quot fun x y : (K ≃ₗ[K] M) × rootsOfUnity N K => ∃ a : Kˣ,
    x.1 = (LinearEquiv.smulOfUnit a).trans y.1 ∧ y.2 = FiniteField.negPowRootsOfUnity K hN a * x.2

/-- `µ_N` acts on the second factor.
See more: lafforgue-v-chtoucas, equation (14.4), p. 172, prose.
Catalogue: nt-def-n-torsor-bun-hat-g-n-f-q-over-bun-g-n-f-q. -/
instance (M : Type*) [AddCommGroup M] [Module K M] :
    MulAction (rootsOfUnity N K) (MetaplecticFibre hN M) where
  smul z := Quot.map (fun p => (p.1, z * p.2)) fun _ _ ⟨a, h1, h2⟩ =>
    ⟨a, h1, by rw [h2]; exact mul_left_comm _ _ _⟩
  one_smul p := Quot.inductionOn p fun _ => congrArg (Quot.mk _) (Prod.ext rfl (one_mul _))
  mul_smul _ _ p := Quot.inductionOn p fun _ => congrArg (Quot.mk _) (Prod.ext rfl (mul_assoc ..))

end AlgebraicGeometry.BeilinsonDrinfeld

namespace FunctionField

/-- The datum of `Ĝ(F)\Ĝ(A)/K_NΞ`: a central extension `µ ↪ Ĝ(A) ↠ G(A)` and, in `Ĝ(A)`,
the lifts of `G(F)`, `K_N`, `Ξ`, `U(A)` (an `AutomorphicQuotient`), `G(F)` and `K_NΞ` meeting `µ`
trivially. `Bun^` is a `µ`-torsor over the groupoid `Bun_{G,N}(F_q)`; on its iso classes
`Ĝ(F)\Ĝ(A)/K_NΞ` the action may have fixed points, where an automorphism acts on the fibre by an
element of `µ` (e.g. `N = ∅`: the lifts of `G(F) ∩ K` into `Ĝ(F)` and `K` differ by a tame symbol).
See more: lafforgue-v-chtoucas, equation (14.5), p. 172.
Catalogue: nt-con-adelic-double-coset-description-of-the-n-torsor-bun-hat-g-n. -/
structure MetaplecticQuotient (μ : Type*) [CommGroup μ] (GA GAt : Type v) [Group GA]
    [Group GAt] [TopologicalSpace GAt] extends AutomorphicQuotient GAt where
  /-- `µ ↪ Ĝ(A) ↠ G(A)`. -/
  ext : GroupExtension μ GAt GA
  inl_mem_center (z : μ) : ext.inl z ∈ Subgroup.center GAt
  rat_inf_range : rat ⊓ ext.inl.range = ⊥
  level_inf_range : (level ⊔ lattice) ⊓ ext.inl.range = ⊥

namespace MetaplecticQuotient

variable {μ : Type*} [CommGroup μ] {GA GAt : Type v} [Group GA] [Group GAt]
  [TopologicalSpace GAt] (D : MetaplecticQuotient μ GA GAt)

/-- `Ĝ(F)\Ĝ(A)/K_N`, one term of (14.5).
See more: lafforgue-v-chtoucas, equation (14.5), p. 172.
Catalogue: nt-con-adelic-double-coset-description-of-the-n-torsor-bun-hat-g-n. -/
def Cosets : Type v := DoubleCoset.Quotient (D.rat : Set GAt) D.level

/-- `µ` acts on `Ĝ(F)\Ĝ(A)/K_N` through the centre: `z • [g] = [zg]`.
See more: lafforgue-v-chtoucas, equation (14.5), p. 172.
Catalogue: nt-con-adelic-double-coset-description-of-the-n-torsor-bun-hat-g-n. -/
instance : MulAction μ D.Cosets where
  smul z := Quotient.map' (D.ext.inl z * ·) fun a b h => by
    obtain ⟨x, hx, y, hy, rfl⟩ := DoubleCoset.rel_iff.1 h
    refine DoubleCoset.rel_iff.2 ⟨x, hx, y, hy, ?_⟩
    rw [← mul_assoc, ← mul_assoc, ((Subgroup.mem_center_iff.1 (D.inl_mem_center z)) x).symm,
      mul_assoc x, mul_assoc]
  one_smul p := Quotient.inductionOn' p fun g => by
    change Quotient.mk'' (D.ext.inl 1 * g) = _; rw [map_one, one_mul]
  mul_smul z z' p := Quotient.inductionOn' p fun g => by
    change Quotient.mk'' (D.ext.inl (z * z') * g) =
      Quotient.mk'' (D.ext.inl z * (D.ext.inl z' * g))
    rw [map_mul, mul_assoc]

variable (E : Type w) [Field E] (ζ : μ →* Eˣ)

/-- The ζ-equivariant functions `f(zg) = ζ(z) f(g)` on `Ĝ(A)`, `z ∈ µ`.
See more: lafforgue-v-chtoucas, equation (14.4), p. 172.
Catalogue: nt-con-identification-of-the-limit-metaplectic-cohomology-sheaf-wit. -/
def zetaEquivariant : Submodule E (GAt → E) :=
  ⨅ z, LinearMap.ker (LinearMap.funLeft E E (D.ext.inl z * ·) - (ζ z : E) • LinearMap.id)

/-- `C_ζ(Ĝ(F)\Ĝ(A)/K_NΞ, E)`: ζ-equivariant, left `Ĝ(F)`-, right `K_NΞ`-invariant, supported on
finitely many double cosets (the cuspidal space of the datum without parabolics).
See more: lafforgue-v-chtoucas, equation (14.4), p. 172.
Catalogue: nt-con-identification-of-the-limit-metaplectic-cohomology-sheaf-wit. -/
def zetaFunctions [CharZero E] : Submodule E (GAt → E) :=
  (⟨D.rat, D.discrete_rat, D.level, D.isOpen_level, D.isCompact_level, D.lattice,
    D.lattice_le_center, ∅, fun _ h => h.elim, fun _ h => h.elim⟩ :
    AutomorphicQuotient GAt).cuspidalFunctions E ⊓ D.zetaEquivariant E ζ

/-- `C_ζ^cusp(Ĝ(F)\Ĝ(A)/K_NΞ, E)`: the ζ-equivariant cuspidal functions (the non-metaplectic
notion on `Ĝ(A)`).
See more: lafforgue-v-chtoucas, §14, unnumbered, p. 172, prose.
Catalogue: nt-def-cuspidal-automorphic-forms-metaplectic-case. -/
def cuspidalZetaFunctions [CharZero E] : Submodule E (GAt → E) :=
  D.cuspidalFunctions E ⊓ D.zetaEquivariant E ζ

end MetaplecticQuotient

section Limit

variable {μ : Type*} [CommGroup μ] (E : Type w) [Field E] [CharZero E] (ζ : μ →* Eˣ) {ι : Type*}
  {GA GAt : ι → Type v} [∀ α, Group (GA α)] [∀ α, Group (GAt α)] [∀ α, TopologicalSpace (GAt α)]
  (D : ∀ α, MetaplecticQuotient μ (GA α) (GAt α))

/-- `Bun^_{G,N}(F_q) = ⊔_{α ∈ ker¹(F,G)} Ĝ_α(F)\Ĝ_α(A)/K_N` (14.5), `µ` acting on each term.
See more: lafforgue-v-chtoucas, equation (14.5), p. 172.
Catalogue: nt-con-adelic-double-coset-description-of-the-n-torsor-bun-hat-g-n. -/
abbrev MetaplecticQuotient.bunHat := Σ α, (D α).Cosets

/-- (14.4) `lim_µ H~_{N,∅,1}^{0,≤µ,E} ≅ C_ζ(Bun^_{G,N}(F_q)/Ξ, E)` as a datum: the stalks `H µ` of
`H~^{0,≤µ}` (transitions `tr`) over a directed nonempty set of truncations `trunc µ`, which grow
with `µ`, exhaust `Ĝ(A)` and are unions of points of `Bun^` (left `Ĝ(F)`-, right `K_NΞ`-,
`µ`-stable), and the sheaf–function dictionary `H µ ≅ C_ζ^{≤µ}` onto the `f ∈ C_ζ` vanishing off
`trunc µ`, compatible with `tr` (extension by zero). The index set `ι = ker¹(F,G)` is finite (as
in `bunCuspidalFunctions`); without it `Π_α C_ζ^{≤µ}` contains families supported on infinitely
many points of `Bun^`, not compactly supported.
See more: lafforgue-v-chtoucas, equation (14.4), p. 172.
Catalogue: nt-con-identification-of-the-limit-metaplectic-cohomology-sheaf-wit. -/
structure MetaplecticQuotient.LimitIdentification [Finite ι] {Λ : Type*} [Preorder Λ]
    [IsDirectedOrder Λ] [Nonempty Λ] (trunc : Λ → ∀ α, Set (GAt α)) (H : Λ → Type*)
    [∀ m, AddCommGroup (H m)]
    [∀ m, Module E (H m)] (tr : ∀ m n, m ≤ n → H m →ₗ[E] H n) where
  /-- `Cht^{≤µ} ⊆ Cht^{≤µ'}` for `µ ≤ µ'`. -/
  trunc_mono {m n : Λ} (h : m ≤ n) (α : ι) : trunc m α ⊆ trunc n α
  /-- The truncations exhaust `Bun^`. -/
  iUnion_trunc (α : ι) : ⋃ m, trunc m α = Set.univ
  /-- Each truncation is a union of points of `Bun^`, stable under `µ`. -/
  mul_mem_trunc (m : Λ) (α : ι) (z : μ) {γ : GAt α} (hγ : γ ∈ (D α).rat) {g : GAt α}
    (hg : g ∈ trunc m α) {k : GAt α} (hk : k ∈ (D α).level ⊔ (D α).lattice) :
    (D α).ext.inl z * γ * g * k ∈ trunc m α
  /-- `H~^{0,≤µ} ≅ C_ζ^{≤µ}`. -/
  dict (m : Λ) : H m ≃ₗ[E] ↥(Submodule.pi Set.univ (fun α => (D α).zetaFunctions E ζ) ⊓
    ⨅ α, ⨅ g ∈ (trunc m α)ᶜ, LinearMap.ker ((LinearMap.proj (R := E) g).comp
      (LinearMap.proj (R := E) (φ := fun α => GAt α → E) α)))
  compat (m n : Λ) (h : m ≤ n) (x : H m) : (dict n (tr m n h x) : ∀ α, GAt α → E) = dict m x

variable {E ζ D} in
/-- The map (14.4) `lim_µ H~^{0,≤µ} → C_ζ(Bun^_{G,N}(F_q)/Ξ, E)`: the colimit of the dictionary.
See more: lafforgue-v-chtoucas, equation (14.4), p. 172.
Catalogue: nt-con-identification-of-the-limit-metaplectic-cohomology-sheaf-wit. -/
def MetaplecticQuotient.LimitIdentification.toFun [Finite ι] {Λ : Type*} [Preorder Λ]
    [IsDirectedOrder Λ] [Nonempty Λ] [DecidableEq Λ] {trunc : Λ → ∀ α, Set (GAt α)} {H : Λ → Type*}
    [∀ m, AddCommGroup (H m)] [∀ m, Module E (H m)] {tr : ∀ m n, m ≤ n → H m →ₗ[E] H n}
    (I : LimitIdentification E ζ D trunc H tr) : Module.DirectLimit H tr →ₗ[E] ∀ α, GAt α → E :=
  Module.DirectLimit.lift E Λ H tr (fun m => Submodule.subtype _ ∘ₗ (I.dict m).toLinearMap)
    I.compat

end Limit

/-- A lattice `Ξ ⊆ Bun_{Z^♯,N}(F_q)` injecting into `Bun_{Z,N}(F_q)` under `Z^♯ → Z`: a subgroup
of finite index of the discrete group `Bun_{Z^♯,N}(F_q)` on which `isog` is injective.
See more: lafforgue-v-chtoucas, §14, unnumbered, p. 172, prose.
Catalogue: nt-con-lattice-in-bun-z-n-f-q-used-for-the-metaplectic-descent. -/
structure DescentLattice {Bs B : Type*} [CommGroup Bs] [CommGroup B] (isog : Bs →* B) where
  /-- `Ξ`. -/
  carrier : Subgroup Bs
  finiteIndex : carrier.FiniteIndex
  injOn : Set.InjOn isog carrier

/-- The image of `Ξ` in `Bun_{Z,N}(F_q)`, again written `Ξ`.
See more: lafforgue-v-chtoucas, §14, unnumbered, p. 172, prose.
Catalogue: nt-con-lattice-in-bun-z-n-f-q-used-for-the-metaplectic-descent. -/
def DescentLattice.image {Bs B : Type*} [CommGroup Bs] [CommGroup B] {isog : Bs →* B}
    (Ξ : DescentLattice isog) : Subgroup B :=
  Ξ.carrier.map isog

end FunctionField

namespace AlgebraicGeometry.Chtouca

variable {F : ShriekSheafFormalism.{w} (Type u)} {Cht Q Grt A B : Type u}

/-- `Cht_{N,I,W}^{(I₁,…,I_k)}`: the support of `ℓ^*S_{I,W,E}` for the lift `ℓ : Cht → Gr~/G`
(14.2) on points, the `c` whose stalk `(ℓ^*S)_c` is nonzero.
See more: lafforgue-v-chtoucas, §14, unnumbered, p. 171, prose.
Catalogue: nt-def-support-stack-cht-n-i-w-i1-ik-of-the-metaplectic-hecke-eigen. -/
def supportLocus (ℓ : Cht ⟶ Grt) (S : F.D Grt) : Set Cht :=
  {c | ¬ Limits.IsZero ((F.pull (TypeCat.ofHom fun _ : PUnit.{u + 1} => c)).obj
    ((F.pull ℓ).obj S))}

/-- `H~_{N,I,W}^{≤µ,E} = R p_{N,I,!}(F_{N,I,W,Ξ,E}|_{Cht_{N,I,W}^{≤µ}/Ξ})` for the descended
sheaf `K` on `Q = Cht/Ξ` (`q : Cht → Q`), the legs `p : Q → (X ∖ N)^I` and the truncation
`trunc = Cht^{≤µ}`: `Cht_{N,I,W}^{≤µ}/Ξ = q(Cht_{N,I,W} ∩ Cht^{≤µ})`.
See more: lafforgue-v-chtoucas, equation (14.3), p. 172.
Catalogue: nt-con-metaplectic-cohomology-sheaf-h-tilde-n-i-w-e. -/
def metaplecticCohomologySheaf {q : Cht ⟶ Q} {act pr : A ⟶ Cht} {hq : act ≫ q = pr ≫ q}
    {ℓ : Cht ⟶ Grt} {S : F.D Grt}
    {ε : (F.pull act).obj ((F.pull ℓ).obj S) ≅ (F.pull pr).obj ((F.pull ℓ).obj S)}
    (K : F.DescendedSheaf q act pr hq ℓ S ε) (p : Q → B) (trunc : Set Cht) : F.D B :=
  (cohomologySheaf F p ((fun c => q c) '' (supportLocus ℓ S ∩ trunc))).obj K.obj

end AlgebraicGeometry.Chtouca
