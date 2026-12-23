import Canon.AlgebraicTopology.Spectrum.Symmetric.Module
import Canon.AlgebraicTopology.Spectrum.Symmetric.SuspensionSpectrum

open CategoryTheory Topology OnePoint Opposite

universe u

/-- A bimorphism `(X, Y) → Z` of symmetric spectra of spaces: k-continuous based
`Σp × Σq`-equivariant `b_{p,q} : Xₚ ∧ Y_q → Z_k` (`p + q = k`) with `b(x, σ(y, t)) = σ(b(x, y), t)`
and `σ(b(x, y), t) = (1 × χ_{1,q}) · b(σ(x, t), y)` (Schwede's bilinear maps, diagram (5.1)).
See more: Schwede, Symmetric spectra, §1, unnumbered, prose.
Catalogue: ht-con-tensor-product-over-a-ring-spectrum. -/
structure SymmetricSpectrum.Bimorphism (X Y Z : SymmetricSpectrum.{u}) where
  b : ∀ p q k, p + q = k → X.X p → Y.X q → Z.X k
  kcont : ∀ p q k h, KContinuous.{u} fun x : X.X p × Y.X q => b p q k h x.1 x.2
  base_left : ∀ p q k h y, b p q k h (X.base p) y = Z.base k
  base_right : ∀ p q k h x, b p q k h x (Y.base q) = Z.base k
  equivariant : ∀ p q k (h : p + q = k) γ τ x y, b p q k h (X.act p γ x) (Y.act q τ y) =
    Z.act k ((finCongr h).permCongr (Equiv.Perm.blockSum p q (γ, τ))) (b p q k h x y)
  σ_right : ∀ p q x y t,
    b p (q + 1) (p + q + 1) rfl x (Y.σ q y t) = Z.σ (p + q) (b p q _ rfl x y) t
  σ_left : ∀ p q x y t, Z.σ (p + q) (b p q _ rfl x y) t = Z.act (p + q + 1)
    (Equiv.Perm.blockSum p (q + 1) (1, Equiv.Perm.blockShuffleTo 1 q (q + 1) (Nat.add_comm 1 q)))
    (b (p + 1) q (p + q + 1) (Nat.add_right_comm p 1 q) (X.σ p x t) y)

namespace SymmetricRingSpectrum

variable {R : SymmetricRingSpectrum.{u}}

/-- A bimorphism `b : (M, N) → Z` out of a right `R`-module `M` and a left `R`-module `N` (a right
`R^op`-module) is `R`-balanced: `b(α(x, r), y) = b(x, r · y)` with `r · y = χ_{q,m} α_{q,m}(y, r)`.
See more: Schwede, Symmetric spectra, §1, unnumbered, prose.
Catalogue: ht-con-tensor-product-over-a-ring-spectrum. -/
def IsBalanced {M : R.RightModule} {N : R.op.RightModule} {Z : SymmetricSpectrum.{u}}
    (b : SymmetricSpectrum.Bimorphism (RightModule.toSymmetricSpectrum R M)
      (RightModule.toSymmetricSpectrum R.op N) Z) : Prop :=
  ∀ p m q x r y, b.b (p + m) q (p + m + q) rfl (M.α p m (p + m) rfl x r) y =
    b.b p (m + q) (p + m + q) (Nat.add_assoc p m q).symm x (N.act (m + q)
      (Equiv.Perm.blockShuffleTo q m (m + q) (Nat.add_comm q m))
      (N.α q m (m + q) (Nat.add_comm q m) y r))

/-- The functor `Z ↦ {R-balanced bimorphisms (M, N) → Z}`, by postcomposition.
See more: Schwede, Symmetric spectra, §1, unnumbered, prose.
Catalogue: ht-con-tensor-product-over-a-ring-spectrum. -/
def balancedBimorphisms (M : R.RightModule) (N : R.op.RightModule) :
    SymmetricSpectrum.{u} ⥤ Type u where
  obj Z := {b : SymmetricSpectrum.Bimorphism (RightModule.toSymmetricSpectrum R M)
    (RightModule.toSymmetricSpectrum R.op N) Z // IsBalanced b}
  map f := TypeCat.ofHom fun b => ⟨⟨fun p q k h x y => f.app k (b.1.b p q k h x y),
    fun p q k h => ContinuousGeneratedBy.comp (f.app k).continuous.continuousGeneratedBy
      (b.1.kcont p q k h),
    fun p q k h y => (congrArg (f.app k) (b.1.base_left p q k h y)).trans (f.base k),
    fun p q k h x => (congrArg (f.app k) (b.1.base_right p q k h x)).trans (f.base k),
    fun p q k h γ τ x y => (congrArg (f.app k) (b.1.equivariant p q k h γ τ x y)).trans
      (f.act k _ _),
    fun p q x y t => (congrArg (f.app _) (b.1.σ_right p q x y t)).trans (f.σ _ _ t),
    fun p q x y t => (f.σ _ _ t).symm.trans
      ((congrArg (f.app _) (b.1.σ_left p q x y t)).trans (f.act _ _ _))⟩,
    fun p m q x r y => congrArg (f.app _) (b.2 p m q x r y)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The smash product `M ∧_R N` of a right and a left `R`-module: the coequalizer of
`M ∧ R ∧ N ⇉ M ∧ N`, i.e. the spectrum corepresenting `R`-balanced bimorphisms out of `(M, N)`.
See more: Schwede, Symmetric spectra, §1, unnumbered, prose.
Catalogue: ht-con-tensor-product-over-a-ring-spectrum. -/
noncomputable def relSmash (M : R.RightModule) (N : R.op.RightModule)
    [(balancedBimorphisms M N).IsCorepresentable] : SymmetricSpectrum.{u} :=
  (balancedBimorphisms M N).coreprX

/-- A bimorphism `b : (Z, M) → N` into a right `R`-module is `R`-linear in `M`:
`b(z, α(x, r)) = α(b(z, x), r)`.
See more: Schwede, Symmetric spectra, §1, unnumbered, prose.
Catalogue: ht-con-hom-functor-for-modules-over-a-ring-spectrum. -/
def IsLinear {M N : R.RightModule} {Z : SymmetricSpectrum.{u}}
    (b : SymmetricSpectrum.Bimorphism Z (RightModule.toSymmetricSpectrum R M)
      (RightModule.toSymmetricSpectrum R N)) : Prop :=
  ∀ p q m z x r, b.b p (q + m) (p + q + m) (Nat.add_assoc p q m).symm z (M.α q m (q + m) rfl x r) =
    N.α (p + q) m (p + q + m) rfl (b.b p q (p + q) rfl z x) r

/-- The functor `Z ↦ {R-linear bimorphisms (Z, M) → N}`, by precomposition.
See more: Schwede, Symmetric spectra, §1, unnumbered, prose.
Catalogue: ht-con-hom-functor-for-modules-over-a-ring-spectrum. -/
def linearBimorphisms (M N : R.RightModule) : SymmetricSpectrum.{u}ᵒᵖ ⥤ Type u where
  obj Z := {b : SymmetricSpectrum.Bimorphism Z.unop (RightModule.toSymmetricSpectrum R M)
    (RightModule.toSymmetricSpectrum R N) // IsLinear b}
  map f := TypeCat.ofHom fun b => ⟨⟨fun p q k h z x => b.1.b p q k h (f.unop.app p z) x,
    fun p q k h => ContinuousGeneratedBy.comp (b.1.kcont p q k h)
      (((f.unop.app p).continuous.prodMap continuous_id).continuousGeneratedBy),
    fun p q k h y => (congrArg (fun z => b.1.b p q k h z y) (f.unop.base p)).trans
      (b.1.base_left p q k h y),
    fun p q k h x => b.1.base_right p q k h _,
    fun p q k h γ τ x y => (congrArg (fun z => b.1.b p q k h z _) (f.unop.act p γ x)).trans
      (b.1.equivariant p q k h γ τ _ y),
    fun p q x y t => b.1.σ_right p q _ y t,
    fun p q x y t => by rw [f.unop.σ p x t]; exact b.1.σ_left p q _ y t⟩,
    fun p q m z x r => b.2 p q m _ x r⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The function spectrum `Hom_R(M, N)` of right `R`-modules: the equalizer of
`Hom(M, N) ⇉ Hom(M ∧ R, N)`, i.e. the spectrum representing `R`-linear bimorphisms `(−, M) → N`.
See more: Schwede, Symmetric spectra, §1, unnumbered, prose.
Catalogue: ht-con-hom-functor-for-modules-over-a-ring-spectrum. -/
noncomputable def relHom (M N : R.RightModule) [(linearBimorphisms M N).IsRepresentable] :
    SymmetricSpectrum.{u} :=
  (linearBimorphisms M N).reprX

/-- `map(k₊, k₊ ∧ X)`: functions `Fin k → k₊ ∧ X = (Fin k × X)/(Fin k × {x₀})` (wedge of
`k` copies of `X`), as its own type so that the k-ified product topology is the instance.
See more: Schwede, Symmetric spectra, Example 3.44.
Catalogue: ht-con-matrix-ring-spectrum. -/
def MatrixLevel (k : ℕ) {X : Type u} (x₀ : X) : Type u :=
  Fin k → Quotient (Setoid.collapse (Z := Fin k × X) {p | p.2 = x₀})

/-- The k-ification of the product of the quotient topologies on `map(k₊, k₊ ∧ X)`.
See more: Schwede, Symmetric spectra, Example 3.44.
Catalogue: ht-con-matrix-ring-spectrum. -/
instance (k : ℕ) {X : Type u} [TopologicalSpace X] (x₀ : X) :
    TopologicalSpace (MatrixLevel k x₀) :=
  @TopologicalSpace.compactlyGenerated.{u} (Fin k → Quotient
    (Setoid.collapse (Z := Fin k × X) {p | p.2 = x₀})) _

variable (R) in
/-- The matrix ring spectrum `M_k(R) = map(k₊, k₊ ∧ R)`: a ring spectrum `T` with
`Tₙ ≅ map(k₊, k₊ ∧ Rₙ)`, `Σₙ` acting on the entries, `µ(f, g) = (k₊ ∧ µ) ∘ (f ∧ Id) ∘ g`
(if `g(i) = (j, y)` and `f(j) = (l, x)` then `µ(f, g)(i) = (l, µ(x, y))`) and units `i ↦ (i, ι)`.
A structure, as `FunctionRing`: `T` is pinned by these laws. `k = 0` gives the zero ring spectrum.
See more: Schwede, Symmetric spectra, Example 3.44.
Catalogue: ht-con-matrix-ring-spectrum. -/
structure MatrixRing (k : ℕ) where
  toRing : SymmetricRingSpectrum.{u}
  e : ∀ n, toRing.R n ≃ₜ MatrixLevel k (R.base n)
  e_base : ∀ n i, e n (toRing.base n) i = Quotient.mk _ (i, R.base n)
  e_act : ∀ n γ f (i j : Fin k) (x : R.R n), e n f i = Quotient.mk _ (j, x) →
    e n (toRing.act n γ f) i = Quotient.mk _ (j, R.act n γ x)
  e_μ : ∀ n m k' h f g (i j l : Fin k) (x : R.R n) (y : R.R m), e m g i = Quotient.mk _ (j, y) →
    e n f j = Quotient.mk _ (l, x) →
    e k' (toRing.μ n m k' h f g) i = Quotient.mk _ (l, R.μ n m k' h x y)
  e_ι₀ : ∀ t i, e 0 (toRing.ι₀ t) i = Quotient.mk _ (i, R.ι₀ t)
  e_ι₁ : ∀ t i, e 1 (toRing.ι₁ t) i = Quotient.mk _ (i, R.ι₁ t)

/-- The truncation `M̄` of a right `R`-module, `M̄₀ = ∗` and `M̄ₙ = Mₙ` for `n ≥ 1`: the
submodule of the `x ∈ Mₙ` with `n = 0 → x = ∗` (a product in level `0` has factors in level `0`).
See more: Schwede, Symmetric spectra, Exercise E.IV.2.
Catalogue: ht-con-truncated-r-bimodule-r. -/
def RightModule.truncate (M : R.RightModule) : R.RightModule where
  M n := {x : M.M n // n = 0 → x = M.base n}
  cg n := by
    cases n with
    | zero =>
      have : Subsingleton {x : M.M 0 // 0 = 0 → x = M.base 0} :=
        ⟨fun x y => Subtype.ext ((x.2 rfl).trans (y.2 rfl).symm)⟩
      exact compactlyGeneratedSpace_of_isClosed fun s _ =>
        Subsingleton.set_cases (p := IsClosed) isClosed_empty isClosed_univ s
    | succ n =>
      have := M.cg (n + 1)
      let e : M.M (n + 1) ≃ₜ {x : M.M (n + 1) // n + 1 = 0 → x = M.base (n + 1)} :=
        { toFun x := ⟨x, fun h => absurd h n.succ_ne_zero⟩, invFun := Subtype.val,
          left_inv _ := rfl, right_inv _ := rfl, continuous_invFun := continuous_subtype_val,
          continuous_toFun := continuous_id.subtype_mk _ }
      exact compactlyGeneratedSpace_of_coinduced e.continuous e.coinduced_eq.symm
  wh n K f := by
    convert (M.wh n K ⟨Subtype.val ∘ f, continuous_subtype_val.comp f.continuous⟩).preimage
      continuous_subtype_val using 1
    ext x
    exact ⟨fun ⟨y, hy⟩ => ⟨y, congrArg Subtype.val hy⟩, fun ⟨y, hy⟩ => ⟨y, Subtype.ext hy⟩⟩
  base n := ⟨M.base n, fun _ => rfl⟩
  act n :=
    { toFun γ := (M.act n γ).subtype fun x =>
        ⟨fun h hn => by rw [h hn]; exact M.act_base n γ,
          fun h hn => (M.act n γ).injective ((h hn).trans (M.act_base n γ).symm)⟩
      map_one' := Homeomorph.ext fun x => Subtype.ext (DFunLike.congr_fun (map_one (M.act n)) x.1)
      map_mul' γ δ := Homeomorph.ext fun x =>
        Subtype.ext (DFunLike.congr_fun (map_mul (M.act n) γ δ) x.1) }
  act_base n γ := Subtype.ext (M.act_base n γ)
  α n m k h x r := ⟨M.α n m k h x.1 r, fun hk => by
    obtain rfl : n = 0 := by omega
    rw [x.2 rfl]
    exact M.α_base_left _ _ _ _ _⟩
  kcont_α n m k h := by
    intro K f
    exact Continuous.subtype_mk (M.kcont_α n m k h ((ContinuousMap.prodMap
      ⟨Subtype.val, continuous_subtype_val⟩ (ContinuousMap.id _)).comp f)) _
  α_base_left n m k h y := Subtype.ext (M.α_base_left n m k h y)
  α_base_right n m k h x := Subtype.ext (M.α_base_right n m k h x.1)
  α_equivariant n m k h γ τ x y := Subtype.ext (M.α_equivariant n m k h γ τ x.1 y)
  α_assoc n m p x y z := Subtype.ext (M.α_assoc n m p x.1 y z)
  α_unit n x := Subtype.ext (M.α_unit n x.1)

/-- The inclusion `M̄ → M` of right `R`-modules.
See more: Schwede, Symmetric spectra, Exercise E.IV.2.
Catalogue: ht-con-truncated-r-bimodule-r. -/
def RightModule.truncateι (M : R.RightModule) : M.truncate ⟶ M :=
  ⟨fun _ => ⟨Subtype.val, continuous_subtype_val⟩, fun _ => rfl, fun _ _ _ => rfl,
    fun _ _ _ _ _ _ => rfl⟩

variable (R) in
/-- The truncated bimodule `R̄` (`R̄₀ = ∗`, `R̄ₙ = Rₙ` for `n ≥ 1`) as a right `R`-module; its
inclusion into `R` is `R.toRightModule.truncateι`.
See more: Schwede, Symmetric spectra, Exercise E.IV.2.
Catalogue: ht-con-truncated-r-bimodule-r. -/
def truncRight : R.RightModule := R.toRightModule.truncate

variable (R) in
/-- The truncated bimodule `R̄` as a left `R`-module (a right `R^op`-module), on the same spaces
as `truncRight R`; the two actions commute by associativity of `µ`.
See more: Schwede, Symmetric spectra, Exercise E.IV.2.
Catalogue: ht-con-truncated-r-bimodule-r. -/
noncomputable def truncLeft : R.op.RightModule := R.op.toRightModule.truncate

end SymmetricRingSpectrum
