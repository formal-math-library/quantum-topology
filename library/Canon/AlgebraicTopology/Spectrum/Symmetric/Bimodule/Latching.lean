import Canon.AlgebraicTopology.Spectrum.Symmetric.Module
import Canon.AlgebraicTopology.Spectrum.Symmetric.Bimodule
import Canon.AlgebraicTopology.Spectrum.Symmetric.DerivedCategory
import Canon.CategoryTheory.Triangulated.TodaBracket

open CategoryTheory Limits Topology

universe w v u

namespace SymmetricRingSpectrum

variable (R : SymmetricRingSpectrum.{u})

/-- A left `R`-module, defined as a right module over the opposite ring spectrum `R^op`.
See more: Schwede, Symmetric spectra, §1, unnumbered, prose.
Catalogue: ht-def-bimodule-6. -/
abbrev LeftModule := R.op.RightModule

variable {R} in
/-- The left action `r · y = χ_{q,m} α_{q,m}(y, r) ∈ N_{m+q}` of `r ∈ R_m` on `y ∈ N_q` for a left
`R`-module `N` (the right `R^op`-action, moved to the left by the block shuffle), as in
`IsBalanced`.
See more: Schwede, Symmetric spectra, §1, unnumbered, prose.
Catalogue: ht-def-bimodule-6. -/
def LeftModule.smul (N : R.LeftModule) {m q : ℕ} (r : R.R m) (y : N.M q) : N.M (m + q) :=
  N.act (m + q) (Equiv.Perm.blockShuffleTo q m (m + q) (Nat.add_comm q m))
    (N.α q m (m + q) (Nat.add_comm q m) y r)

/-- The functor `P ↦` pairs `(f, g)` of ring maps `f : A → P`, `g : B → P` with commuting
images, `µ(f a, g b) = µ^op(f a, g b) = χ_{m,n} µ(g b, f a)`, by postcomposition.
See more: Schwede, Symmetric spectra, §1, unnumbered, prose.
Catalogue: ht-def-bimodule-6. -/
def commutingPairs (A B : SymmetricRingSpectrum.{u}) : SymmetricRingSpectrum.{u} ⥤ Type u where
  obj P := {fg : (A ⟶ P) × (B ⟶ P) // ∀ n m k h a b,
    P.μ n m k h (fg.1.f n a) (fg.2.f m b) = P.op.μ n m k h (fg.1.f n a) (fg.2.f m b)}
  map {_ Q} φ := TypeCat.ofHom fun fg => ⟨(fg.1.1 ≫ φ, fg.1.2 ≫ φ), fun n m k h a b =>
    (φ.f_μ n m k h _ _).symm.trans ((congrArg (φ.f k) (fg.2 n m k h a b)).trans
      ((φ.f_act k _ _).trans (congrArg (Q.act k _) (φ.f_μ m n k _ _ _))))⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The smash product `A ∧ B` of symmetric ring spectra (multiplication `(µ ∧ µ) ∘ (A ∧ τ ∧ B)`),
given by its universal property as a monoid in `(Sp^Σ, ∧)`: it corepresents pairs of ring maps
out of `A` and `B` with commuting images; `a ↦ a ∧ 1`, `b ↦ 1 ∧ b` is the universal pair.
See more: Schwede, Symmetric spectra, §1, unnumbered, prose.
Catalogue: ht-def-bimodule-6. -/
noncomputable def ringSmash (A B : SymmetricRingSpectrum.{u})
    [(commutingPairs A B).IsCorepresentable] : SymmetricRingSpectrum.{u} :=
  (commutingPairs A B).coreprX

/-- An `R`-`T`-bimodule: a right module over the ring spectrum `R^op ∧ T`.
See more: Schwede, Symmetric spectra, §1, unnumbered, prose.
Catalogue: ht-def-bimodule-6. -/
abbrev Bimodule (T : SymmetricRingSpectrum.{u}) [(commutingPairs R.op T).IsCorepresentable] :=
  (ringSmash R.op T).RightModule

variable {R}

/-- `M ∧_R g : M ∧_R N' → M ∧_R N` for a map `g : N' → N` of left `R`-modules, the map
corepresenting the universal balanced bimorphism of `M ∧_R N` precomposed with `g`.
See more: Schwede, Symmetric spectra, Exercise E.IV.2.
Catalogue: ht-con-latching-object-3. -/
noncomputable def relSmashMap (M : R.RightModule) {N' N : R.LeftModule} (g : N' ⟶ N)
    [(balancedBimorphisms M N').IsCorepresentable] [(balancedBimorphisms M N).IsCorepresentable] :
    relSmash M N' ⟶ relSmash M N :=
  (balancedBimorphisms M N').corepresentableBy.homEquiv.symm
    ⟨⟨fun p q k h x y => ((balancedBimorphisms M N).coreprx).1.b p q k h x (g.f q y),
      fun p q k h => ContinuousGeneratedBy.comp
        (((balancedBimorphisms M N).coreprx).1.kcont p q k h)
        ((continuous_id.prodMap (g.f q).continuous).continuousGeneratedBy),
      fun p q k h _ => ((balancedBimorphisms M N).coreprx).1.base_left p q k h _,
      fun p q k h x => (congrArg (((balancedBimorphisms M N).coreprx).1.b p q k h x)
        (g.f_base q)).trans (((balancedBimorphisms M N).coreprx).1.base_right p q k h x),
      fun p q k h γ τ x y => (congrArg (((balancedBimorphisms M N).coreprx).1.b p q k h _)
        (g.f_act q τ y)).trans (((balancedBimorphisms M N).coreprx).1.equivariant p q k h γ τ x _),
      fun p q x y t => (congrArg (((balancedBimorphisms M N).coreprx).1.b p (q + 1) _ rfl x)
        (g.f_α q 1 (q + 1) rfl y _)).trans
          (((balancedBimorphisms M N).coreprx).1.σ_right p q x (g.f q y) t),
      fun p q x y t => ((balancedBimorphisms M N).coreprx).1.σ_left p q x (g.f q y) t⟩,
    fun p m q x r y => (((balancedBimorphisms M N).coreprx).2 p m q x r (g.f q y)).trans
      (congrArg (((balancedBimorphisms M N).coreprx).1.b p (m + q) _ _ x)
        ((g.f_act _ _ _).trans (congrArg (N.act _ _) (g.f_α _ _ _ _ y r))).symm)⟩

/-- Right multiplication `y ↦ µ(y, r)` by `r ∈ R₀` on `R` as a left `R`-module, a map of
left `R`-modules by associativity of `µ` (and `Σ_q`-equivariant, `χ_{q,0}` being the identity).
See more: Schwede, Symmetric spectra, Exercise E.IV.2.
Catalogue: ht-con-latching-object-3. -/
noncomputable def rightMul (r : R.R 0) : R.op.toRightModule ⟶ R.op.toRightModule :=
  have eqv : ∀ q γ (y : R.R q), R.μ q 0 q rfl (R.act q γ y) r = R.act q γ (R.μ q 0 q rfl y r) :=
    fun q γ y => by
      have e := R.μ_equivariant q 0 q rfl γ 1 y r
      rw [map_one, Homeomorph.one_apply] at e
      have hb : Equiv.Perm.blockSum q 0 (γ, 1) = γ := Equiv.ext fun i => by
        refine Fin.addCases (m := q) (n := 0) (fun i => ?_) (fun i => i.elim0) i
        simp only [Equiv.Perm.blockSum, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_comp,
          MonoidHom.coe_coe, Equiv.permCongrHom_coe, Function.comp_apply,
          Equiv.Perm.sumCongrHom_apply, Equiv.permCongr_apply, finSumFinEquiv_symm_apply_castAdd,
          Equiv.sumCongr_apply, Sum.map_inl, finSumFinEquiv_apply_left]
        rfl
      rw [hb] at e
      exact e
  have assoc : ∀ {m q k : ℕ} (h : m + q = k) (s : R.R m) (y : R.R q),
      R.μ k 0 k rfl (R.μ m q k h s y) r = R.μ m q k h s (R.μ q 0 q rfl y r) := by
    intro m q k h s y
    subst h
    exact R.μ_assoc m q 0 s y r
  ⟨fun q => (⟨fun y => R.μ q 0 q rfl y r, by
      have := R.cg q
      exact continuous_from_compactlyGeneratedSpace _ fun K _ _ _ g hg =>
        R.kcont_μ q 0 q rfl (i := CompHaus.of K) ⟨fun t => (g t, r),
          hg.prodMk continuous_const⟩⟩ : C(R.R q, R.R q)),
    fun q => R.μ_base_left q 0 q rfl r,
    fun q γ y => eqv q γ y,
    fun q m k h y s => (eqv k _ _).trans (congrArg (R.act k _) (assoc _ s y))⟩

/-- The map `M̄ → N̄` of truncations induced by a map `g : M → N` of right modules (`g`
preserves the base point, so `M̄₀ = ∗` goes to `N̄₀ = ∗`).
See more: Schwede, Symmetric spectra, Exercise E.IV.2.
Catalogue: ht-con-latching-object-3. -/
def RightModule.truncateMap {S : SymmetricRingSpectrum.{u}} {M N : S.RightModule} (g : M ⟶ N) :
    M.truncate ⟶ N.truncate :=
  ⟨fun n => ⟨fun x => ⟨g.f n x.1, fun hn => (congrArg (g.f n) (x.2 hn)).trans (g.f_base n)⟩,
      ((g.f n).continuous.comp continuous_subtype_val).subtype_mk _⟩,
    fun n => Subtype.ext (g.f_base n),
    fun n γ x => Subtype.ext (g.f_act n γ x.1),
    fun n m k h x r => Subtype.ext (g.f_α n m k h x.1 r)⟩

/-- The right action of `r ∈ R₀` on `M ∧_R R`: `M ∧_R (− · r)`, `x ∧ y ↦ x ∧ µ(y, r)`.
See more: Schwede, Symmetric spectra, Exercise E.IV.2.
Catalogue: ht-con-latching-object-3. -/
noncomputable def relSmashRightAct (M : R.RightModule)
    [(balancedBimorphisms M R.op.toRightModule).IsCorepresentable] (r : R.R 0) :
    relSmash M R.op.toRightModule ⟶ relSmash M R.op.toRightModule :=
  relSmashMap M (rightMul r)

/-- The spectrum `M ∧_R R̄` of a right `R`-module `M`, with `R̄` the truncated bimodule
(`R̄₀ = ∗`, `R̄ₙ = Rₙ` for `n ≥ 1`) as a left `R`-module; its levels are the latching objects.
See more: Schwede, Symmetric spectra, Exercise E.IV.2.
Catalogue: ht-con-latching-object-3. -/
noncomputable def latchingSpectrum (M : R.RightModule)
    [(balancedBimorphisms M (truncLeft R)).IsCorepresentable] : SymmetricSpectrum.{u} :=
  relSmash M (truncLeft R)

/-- The right action of `r ∈ R₀` on `M ∧_R R̄`: `M ∧_R (− · r)`, `x ∧ y ↦ x ∧ µ(y, r)`, from
right multiplication by `r` on `R̄`; at level `n` the right `R₀`-action on `L^R_n M`.
See more: Schwede, Symmetric spectra, Exercise E.IV.2.
Catalogue: ht-con-latching-object-3. -/
noncomputable def latchingRightAct (M : R.RightModule)
    [(balancedBimorphisms M (truncLeft R)).IsCorepresentable] (r : R.R 0) :
    relSmash M (truncLeft R) ⟶ relSmash M (truncLeft R) :=
  relSmashMap (N' := truncLeft R) (N := truncLeft R) M (RightModule.truncateMap (rightMul r))

/-- The `n`-th latching object `L^R_n M = (M ∧_R R̄)_n` of a right `R`-module `M`, a based space
with the `Σₙ`-action of the spectrum `M ∧_R R̄` and the right `R₀`-action `latchingRightAct`.
See more: Schwede, Symmetric spectra, Exercise E.IV.2.
Catalogue: ht-con-latching-object-3. -/
abbrev latchingObject (M : R.RightModule) [(balancedBimorphisms M (truncLeft R)).IsCorepresentable]
    (n : ℕ) : Type u :=
  (latchingSpectrum M).X n

/-- See more: Schwede, Symmetric spectra, Exercise E.IV.2.
Catalogue: ht-con-latching-object-3. -/
noncomputable def latchingMap (M : R.RightModule)
    [(balancedBimorphisms M (truncLeft R)).IsCorepresentable]
    [(balancedBimorphisms M R.op.toRightModule).IsCorepresentable] (n : ℕ) :
    C((relSmash M (truncLeft R)).X n, (relSmash M R.op.toRightModule).X n) :=
  (relSmashMap (N' := truncLeft R) M (RightModule.truncateι R.op.toRightModule)).app n

end SymmetricRingSpectrum

namespace CategoryTheory.Pretriangulated

variable (D : Type u) [Category.{v} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- The evaluation data of the derived category `D(R)` of a symmetric ring spectrum, on a
pretriangulated category `D`: objects `S^k ∧ R` (`k ∈ ℤ`; `R = S⁰ ∧ R`), additive homotopy group
functors `π_k`, classes `ι_k · 1 ∈ π_k(S^k ∧ R)`, the right action of `π_*R` on `π_*X` (natural,
unital on both sides, associative), bijectivity of `(ι_k · 1) · − : π_l R → π_{k+l}(S^k ∧ R)`
(smashing with `S^k`), the suspension isomorphism `π_k ≅ π_{1+k} ∘ ⟦1⟧`, `π_*R`-linear
(`Σ(w · y) = Σ(w) · y`), and the evaluation
isomorphism `ev : D(S^k ∧ R, X) → π_k X`, `α ↦ π_k(α)(ι_k · 1)`.
See more: Schwede, Symmetric spectra, Construction 2.5.
Catalogue: ht-con-toda-bracket-3. -/
structure UnitEvaluation where
  /-- The object `S^k ∧ R`. -/
  unitObj : ℤ → D
  /-- The homotopy group functor `π_k`. -/
  π : ℤ → D ⥤ AddCommGrpCat.{w}
  /-- `π_k` is additive. -/
  additive : ∀ k, (π k).Additive
  /-- The class `ι_k · 1 ∈ π_k(S^k ∧ R)`. -/
  unitClass (k : ℤ) : (π k).obj (unitObj k)
  /-- The action `π_a X × π_b R → π_c X`, `a + b = c`. -/
  act (X : D) {a b c : ℤ} (h : a + b = c) :
    (π a).obj X →+ (π b).obj (unitObj 0) →+ (π c).obj X
  /-- The action is natural: `π_*(f)(w · y) = π_*(f)(w) · y`. -/
  map_act {X Y : D} (f : X ⟶ Y) {a b c : ℤ} (h : a + b = c) (w : (π a).obj X)
    (y : (π b).obj (unitObj 0)) : (π c).map f (act X h w y) = act Y h ((π a).map f w) y
  /-- The unit law `w · (ι₀ · 1) = w`. -/
  act_unitClass (X : D) {a : ℤ} (w : (π a).obj X) : act X (add_zero a) w (unitClass 0) = w
  /-- The left unit law `(ι₀ · 1) · y = y` in `π_*R`. -/
  unitClass_act {b : ℤ} (y : (π b).obj (unitObj 0)) :
    act (unitObj 0) (zero_add b) (unitClass 0) y = y
  /-- `(ι_k · 1) · − : π_l R → π_{k+l}(S^k ∧ R)` is bijective. -/
  act_unitClass_bijective (k l m : ℤ) (h : k + l = m) :
    Function.Bijective (act (unitObj k) h (unitClass k))
  /-- The action is associative, `(w · y) · z = w · (y · z)`. -/
  act_assoc (X : D) {a b c d e f : ℤ} (h₁ : a + b = e) (h₂ : e + c = f) (h₃ : b + c = d)
    (h₄ : a + d = f) (w : (π a).obj X) (y : (π b).obj (unitObj 0)) (z : (π c).obj (unitObj 0)) :
    act X h₂ (act X h₁ w y) z = act X h₄ w (act (unitObj 0) h₃ y z)
  /-- The suspension isomorphism `π_k X ≅ π_{1+k}(X⟦1⟧)`. -/
  susp (k : ℤ) : π k ≅ shiftFunctor D (1 : ℤ) ⋙ π (1 + k)
  /-- The suspension isomorphism is `π_*R`-linear (suspension commutes with the action of
  `π_*R` from the right, with no sign): `Σ(w · y) = Σ(w) · y`. -/
  susp_act (X : D) {a b c : ℤ} (h : a + b = c) (h' : 1 + a + b = 1 + c) (w : (π a).obj X)
    (y : (π b).obj (unitObj 0)) :
    (susp c).hom.app X (act X h w y) = act (X⟦(1 : ℤ)⟧) h' ((susp a).hom.app X w) y
  /-- Evaluation at `ι_k · 1` is bijective. -/
  ev_bijective (k : ℤ) (X : D) :
    Function.Bijective fun α : unitObj k ⟶ X => (π k).map α (unitClass k)

namespace UnitEvaluation
variable {D} (E : UnitEvaluation.{w} D)

/-- The evaluation `ev(α) = π_k(α)(ι_k · 1) ∈ π_k X` of `α : S^k ∧ R → X`.
See more: Schwede, Symmetric spectra, Construction 2.5.
Catalogue: ht-con-toda-bracket-3. -/
def ev {k : ℤ} {X : D} (α : E.unitObj k ⟶ X) : (E.π k).obj X := (E.π k).map α (E.unitClass k)

/-- The morphism `x̄ : S^k ∧ R → X` with `ev(x̄) = x`.
See more: Schwede, Symmetric spectra, Construction 2.5.
Catalogue: ht-con-toda-bracket-3. -/
noncomputable def evInv {k : ℤ} {X : D} (x : (E.π k).obj X) : E.unitObj k ⟶ X :=
  (Equiv.ofBijective _ (E.ev_bijective k X)).symm x

/-- `S^k ∧ ȳ : S^{k+l} ∧ R → S^k ∧ R` for `y ∈ π_l R`: the morphism with
`ev = (ι_k · 1) · y` (by multiplicativity of `ev`).
See more: Schwede, Symmetric spectra, Construction 2.5.
Catalogue: ht-con-toda-bracket-3. -/
noncomputable def smashLift (k : ℤ) {l : ℤ} (y : (E.π l).obj (E.unitObj 0)) :
    E.unitObj (k + l) ⟶ E.unitObj k :=
  E.evInv (E.act (E.unitObj k) rfl (E.unitClass k) y)

/-- The Toda bracket `⟨x, y, z⟩ ⊆ π_{1+k+l+j} X` of `x ∈ π_k X`, `y ∈ π_l R`, `z ∈ π_j R`: the
evaluations at `Σ(ι_{k+l+j} · 1)` of the elements `c ≫ a` of the bracket
`⟨x̄, S^k ∧ ȳ, S^{k+l} ∧ z̄⟩` of Construction 2.1 (`Pretriangulated.todaBracket`: a distinguished
triangle `(S^k ∧ ȳ, i, p)`, `i ≫ a = x̄`, `c ≫ p = (S^{k+l} ∧ z̄)⟦1⟧'`). No hypothesis
`xy = 0 = yz`: the set is empty unless both hold.
See more: Schwede, Symmetric spectra, Construction 2.5.
Catalogue: ht-con-toda-bracket-3. -/
def todaBracket {X : D} {k l j : ℤ} (x : (E.π k).obj X) (y : (E.π l).obj (E.unitObj 0))
    (z : (E.π j).obj (E.unitObj 0)) : Set ((E.π (1 + (k + l + j))).obj X) :=
  (fun t => (E.π _).map t ((E.susp _).hom.app _ (E.unitClass (k + l + j)))) ''
    Pretriangulated.todaBracket (E.evInv x) (E.smashLift k y) (E.smashLift (k + l) z)

end UnitEvaluation
end CategoryTheory.Pretriangulated
