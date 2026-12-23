import Canon.AlgebraicTopology.Spectrum.Tate.Basic
import Canon.AlgebraicTopology.Quasicategory.Monoidal.AlgebraObject

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial

namespace CategoryTheory.FinPointed

/-- The functor `BG ⥤ Fin∗` of a permutation action `ρ : G →* Perm (Fin n)` on
`⟨n⟩ = {∗, 1, …, n}`, fixing the basepoint.
See more: Nikolaus–Scholze, On topological cyclic homology, Proposition III.1.1, unnumbered (the
functor T_p).
Catalogue: ht-con-the-p-fold-tate-construction-functor-t-p. -/
def permFunctor {G : Type u} [Group G] {n : ℕ} (ρ : G →* Equiv.Perm (Fin n)) :
    SingleObj G ⥤ FinPointed where
  obj _ := of n
  map g := ofPartial fun i => some (ρ g i)
  map_id _ := InducedCategory.hom_ext (Pointed.Hom.ext (funext fun x => by
    cases x with
    | none => rfl
    | some i => exact congrArg some (show ρ (1 : G) i = i by
        rw [map_one, Equiv.Perm.one_apply])))
  map_comp f g := InducedCategory.hom_ext (Pointed.Hom.ext (funext fun x => by
    cases x with
    | none => rfl
    | some i => exact congrArg some (show ρ (f ≫ g) i = ρ g (ρ f i) by
        rw [SingleObj.comp_as_mul, map_mul, Equiv.Perm.mul_apply])))

/-- The cyclic group `C_n`, the rotations `zpowers (finRotate n)` of `Fin n`.
See more: Nikolaus–Scholze, On topological cyclic homology, Proposition III.1.1, unnumbered (the
functor T_p).
Catalogue: ht-con-the-p-fold-tate-construction-functor-t-p. -/
abbrev cyclicGroup (n : ℕ) : Type u := ULift.{u} (Subgroup.zpowers (finRotate n))

/-- `C_n` acting on `Fin n` by cyclic permutation.
See more: Nikolaus–Scholze, On topological cyclic homology, Proposition III.1.1, unnumbered (the
functor T_p).
Catalogue: ht-con-the-p-fold-tate-construction-functor-t-p. -/
def cyclicRotation (n : ℕ) : cyclicGroup.{u} n →* Equiv.Perm (Fin n) :=
  (Subgroup.zpowers (finRotate n)).subtype.comp MulEquiv.ulift.toMonoidHom

end CategoryTheory.FinPointed

namespace SSet

/-- The hom-categories of the homotopy 2-category `QCat`.
See more: Nikolaus–Scholze, On topological cyclic homology, Definition III.1.4.
Catalogue: ht-def-tate-diagonal. -/
local instance homCategoryQCatTateDiagonal (a b : QCat.{u}) : Category (a ⟶ b) :=
  Bicategory.homCategory a b

/-- The `i`-th face `dᵢ s` of a simplex `s` (the source of an edge is `faceOf 1`, its
target `faceOf 0`).
See more: Nikolaus–Scholze, On topological cyclic homology, Definition III.1.4.
Catalogue: ht-def-tate-diagonal. -/
abbrev faceOf {X : SSet.{u}} {n : ℕ} (i : Fin (n + 2)) (s : X _⦋n + 1⦌) : X _⦋n⦌ := X.δ i s

/-- The map `BG ⟶ N(Fin∗)` of a permutation action `ρ`, the nerve of `permFunctor ρ`.
See more: Nikolaus–Scholze, On topological cyclic homology, Proposition III.1.1, unnumbered (the
functor T_p).
Catalogue: ht-con-the-p-fold-tate-construction-functor-t-p. -/
def permNerveMap {G : Type u} [Group G] {n : ℕ} (ρ : G →* Equiv.Perm (Fin n)) :
    nerve (SingleObj G) ⟶ finPointedNerve.{u} where
  app _ := ↾fun x => ULift.up (x ⋙ FinPointed.permFunctor ρ)
  naturality _ _ _ := rfl

variable {O : SSet.{u}} (q : O ⟶ finPointedNerve.{u})

/-- The *tensor product* `x₁ a ⊗ ⋯ ⊗ xₙ a` of functors `xᵢ : A ⟶ C` constant on the orbits of
`ρ : G →* Perm (Fin n)`, with `G` permuting the factors: `tuple : BG × A ⟶ O` lies over
`permNerveMap ρ`, sends the edges `(g, a)` to equivalences and has `i`-th component `xᵢ` (its
coCartesian transport `componentTransport i` along `ρⁱ`); `tensor` is its coCartesian transport
`foldTransport` along `⟨n⟩ → ⟨1⟩`. Both transports are data, so that constructions built on
them (the Tate diagonal) cannot be twisted by automorphisms of their ends.
See more: Nikolaus–Scholze, On topological cyclic homology, Proposition III.1.1, unnumbered (the
functor T_p).
Catalogue: ht-con-the-p-fold-tate-construction-functor-t-p. -/
structure EquivariantTensorProduct {G : Type u} [Group G] {n : ℕ} (ρ : G →* Equiv.Perm (Fin n))
    {A : SSet.{u}} (x : Fin n → (A ⟶ underlyingCategory q)) where
  /-- `(∗, a) ↦ (x₁ a, …, xₙ a) ∈ O_⟨n⟩`, `g` acting by permuting the entries. -/
  tuple : nerve (SingleObj G) ⊗ A ⟶ O
  /-- `(∗, a) ↦ x₁ a ⊗ ⋯ ⊗ xₙ a`, with its `G`-action. -/
  tensor : nerve (SingleObj G) ⊗ A ⟶ underlyingCategory q
  invariant : ∀ g i, x (ρ g i) = x i
  tuple_proj : tuple ≫ q = fst _ _ ≫ permNerveMap ρ
  tuple_equiv : ∀ (g : (nerve (SingleObj G)) _⦋1⦌) (a : A _⦋0⦌),
    IsCocartesianEdge q (yonedaEquiv (lift (yonedaEquiv.symm g) (const a) ≫ tuple))
  /-- The coCartesian transport `(x₁ a, …, xₙ a) ⟶ xᵢ a` along `ρⁱ : ⟨n⟩ → ⟨1⟩`, at `∗`. -/
  componentTransport : Fin n → ((A ⊗ Δ[1] : SSet.{u}) ⟶ O)
  componentTransport_spec : ∀ i : Fin n,
    IsCocartesianTransport q (finStarEdge (FinPointed.proj n i))
      (lift (const (nerveEquiv.symm (SingleObj.star G))) (𝟙 A) ≫ tuple) (x i ≫ underlyingι q)
      (componentTransport i)
  /-- The coCartesian transport `(x₁ a, …, xₙ a) ⟶ x₁ a ⊗ ⋯ ⊗ xₙ a` along the fold
  `⟨n⟩ → ⟨1⟩`, coherent in `BG`. -/
  foldTransport : (nerve (SingleObj G) ⊗ A) ⊗ Δ[1] ⟶ O
  foldTransport_spec :
    lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm 0)) ≫ foldTransport = tuple ∧
    lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm 1)) ≫ foldTransport = tensor ≫ underlyingι q ∧
    ∀ b, q.app _ (yonedaEquiv (lift (const b) (𝟙 Δ[1]) ≫ foldTransport)) =
        finStarEdge (FinPointed.fold n) ∧
      IsCocartesianEdge q (yonedaEquiv (lift (const b) (𝟙 Δ[1]) ≫ foldTransport))

/-- The underlying ∞-category `C` of `q`, as an object of `QCat`.
See more: Nikolaus–Scholze, On topological cyclic homology, Proposition III.1.1, unnumbered (the
functor T_p).
Catalogue: ht-con-the-p-fold-tate-construction-functor-t-p. -/
noncomputable abbrev underlyingQCat [(underlyingCategory q).Quasicategory] : QCat.{u} :=
  ⟨underlyingCategory q, inferInstance⟩

/-- `can : C^*(BG; -) ⟶ (-)^{tG}`, an edge of `Fun(C^{BG}, C)`, is the *canonical map*:
the cofiber map of the norm `Nm_G : C_*(BG; -) ⟶ C^*(BG; -)` (the conditions of
`IsTateFunctor`, with the cofiber square's edge out of `C^*(BG; -)` equal to `can`).
See more: Nikolaus–Scholze, On topological cyclic homology, Definition III.1.4.
See more: Hesselholt–Nikolaus, Topological cyclic homology, §1.1.1, prose (unnumbered).
Catalogue: ht-def-tate-diagonal. -/
def IsTateCanonicalMap {G : Type u} [Group G] {C : QCat.{u}}
    (H : LocalSystemHomology (nerve (SingleObj G)) C)
    (can : ((ihom (localSystems (nerve (SingleObj G)) C).obj).obj C.obj) _⦋1⦌) : Prop :=
  let B := nerve (SingleObj G)
  have hsq : constLocalSystem B C ≫ localSystemPullback (fst B B) C =
      constLocalSystem B C ≫ localSystemPullback (snd B B) C :=
    ObjectProperty.hom_ext _ (by
      change curry (snd _ _) ≫ (pre (fst _ _)).app _ = curry (snd _ _) ≫ (pre (snd _ _)).app _
      rw [curry_pre_app, curry_pre_app, whiskerRight_snd, whiskerRight_snd])
  Finite G ∧ IsStableCategory C.obj ∧
    ∃ (E : LocalSystemPushforward (pathFibration B) C) (Nme : E.pushLeft ≅ E.pushRight)
      (ρ : localSystemPullback (fst B B) C ≫ localSystemPullback (pathFibration B) C ⟶
        localSystemPullback (snd B B) C ≫ localSystemPullback (pathFibration B) C)
      (D : LocalSystemPushforward (lift (𝟙 B) (𝟙 B)) C) (Nmδ : D.pushLeft ≅ D.pushRight)
      (Nm : H.homology ⟶ H.cohomology) (T : (localSystems B C).obj ⊗ Δ[1] ⟶ C.obj),
      IsAmbidexterityTransformationAlong C (pathFibration B) (localSystemPullback _ C)
        E.leftAdj E.rightAdj Nme.inv ∧ IsHomotopyClassOf ρ (pathTransport B C) ∧
      IsNormMap (toUnit B) H.homologyAdj H.cohomologyAdj (toUnit_unique _ _) hsq
        (lift_fst (𝟙 B) (𝟙 B)) (lift_snd (𝟙 B) (𝟙 B)) D Nmδ Nm ∧
      localSystemNormMate H.homologyAdj H.cohomologyAdj hsq Nm = E.integral Nme.inv ρ ∧
      IsHomotopyClassOf Nm T ∧
      lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm 0 : Δ[1] _⦋0⦌)) ≫ T = H.homology.hom ∧
      lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm 1 : Δ[1] _⦋0⦌)) ≫ T = H.cohomology.hom ∧
      ∃ (hc : _ = _) (y'' : _) (f'' : Edge _ y'') (g : Edge y'' _) (h : Edge _ _)
        (τ₁ : Edge.CompStruct f'' g h)
        (τ₂ : Edge.CompStruct (Edge.mk' (yonedaEquiv (curry T))) (Edge.mk can hc rfl) h),
        IsZeroVertex _ y'' ∧ IsPushoutSquare τ₁ τ₂

variable [(underlyingCategory q).Quasicategory]

/-- The *`p`-fold Tate construction* `T_p : C ⟶ C`, `X ↦ (X ⊗ ⋯ ⊗ X)^{tC_p}` for a prime `p`
(`C` stably symmetric monoidal): the `p`-fold tensor power with `C_p` rotating the factors,
followed by the Tate construction, the target of the canonical map `can`.
See more: Nikolaus–Scholze, On topological cyclic homology, Proposition III.1.1, unnumbered (the
functor T_p).
Catalogue: ht-con-the-p-fold-tate-construction-functor-t-p. -/
structure PFoldTateConstruction (p : ℕ) (H : LocalSystemHomology
    (nerve (SingleObj (FinPointed.cyclicGroup.{u} p))) (underlyingQCat q)) where
  prime : p.Prime
  stablySymmetricMonoidal : IsStablySymmetricMonoidal q
  /-- `X ↦ X^{⊗p}` with `C_p` permuting the factors cyclically. -/
  power : EquivariantTensorProduct q (FinPointed.cyclicRotation p) fun _ => 𝟙 _
  /-- `can : (-)^{hC_p} ⟶ (-)^{tC_p}`. -/
  can : ((ihom (localSystems (nerve (SingleObj (FinPointed.cyclicGroup.{u} p)))
    (underlyingQCat q)).obj).obj (underlyingCategory q)) _⦋1⦌
  isCan : IsTateCanonicalMap H can

/-- A *finite free `G`-set* `S` presented on `Fin n` (free action `act`), with its orbit map
`orbit : S ⟶ S̄ = S/G` onto `Fin m` (surjective, with the orbits as fibres).
See more: Nikolaus–Scholze, On topological cyclic homology, pp. 76-77, prose.
Catalogue: ht-con-the-functor-i-tensor-product-of-spectra-indexed-by-a-finite. -/
structure FreeOrbitPresentation (G : Type u) [Group G] (n m : ℕ) where
  /-- The action of `G` on `S = Fin n`. -/
  act : G →* Equiv.Perm (Fin n)
  free : ∀ g i, act g i = i → g = 1
  /-- The orbit map `S ⟶ S̄ = Fin m`. -/
  orbit : Fin n → Fin m
  orbit_surjective : Function.Surjective orbit
  orbit_eq_iff : ∀ i j, orbit i = orbit j ↔ ∃ g, act g i = j

/-- The base vertex `∗` of `BG`.
See more: Nikolaus–Scholze, On topological cyclic homology, p. 71, prose (within the proof of the
theorem these pages continue).
Catalogue: ht-con-truncated-tate-diagonal-functor-tp-n. -/
abbrev baseVertex (G : Type u) [Group G] : (nerve (SingleObj G)) _⦋0⦌ :=
  nerveEquiv.symm (SingleObj.star G)

/-- The functor `I : (S, (X_s)_{s ∈ S̄}) ↦ ⊗_{s ∈ S̄} X_s` at a finite free `G`-set `S` with
`m` orbits (`S̄ = Fin m`), for a family `x : S̄ → (A ⟶ C)` in a symmetric monoidal ∞-category
`q`: the tensor product over the orbits (`tensor`), `BG`-equivariant with the trivial action
(`tuple_trivial`: the tuple `BG × A ⟶ O` factors through the projection to `A`, so `G` acts
by identities on `(x₁ a, …, x_m a)`). It depends on `S` only through `S̄`.
See more: Nikolaus–Scholze, On topological cyclic homology, pp. 76-77, prose.
Catalogue: ht-con-the-functor-i-tensor-product-of-spectra-indexed-by-a-finite. -/
structure OrbitTensorProduct (G : Type u) [Group G] {m : ℕ} {A : SSet.{u}}
    (x : Fin m → (A ⟶ underlyingCategory q)) extends
    EquivariantTensorProduct q (1 : G →* Equiv.Perm (Fin m)) x where
  symmetricMonoidal : IsSymmetricMonoidalInfinityCategory q
  /-- The `G`-action on the tuple is trivial: `tuple` is its value at `∗`, pulled back along
  the projection `BG × A ⟶ A`. -/
  tuple_trivial : tuple = snd _ _ ≫ lift (const (baseVertex G)) (𝟙 A) ≫ tuple

/-- The functor `T̃_p : (S, (X_s)_{s ∈ S̄}) ↦ (⊗_{s ∈ S} X_{s̄})^{tG}` at a finite free `G`-set
`S`: the tensor product over `S` of the pulled-back family, `G` permuting the factors through
`S`, followed by the Tate construction (the target of `can`); `q` is stably symmetric monoidal.
See more: Nikolaus–Scholze, On topological cyclic homology, p. 77, prose.
Catalogue: ht-con-the-functor-t-tilde-p-tate-construction-of-the-tensor-produc. -/
structure OrbitTateConstruction {G : Type u} [Group G] {n m : ℕ}
    (S : FreeOrbitPresentation G n m) (H : LocalSystemHomology (nerve (SingleObj G))
      (underlyingQCat q)) {A : SSet.{u}} (x : Fin m → (A ⟶ underlyingCategory q)) where
  stablySymmetricMonoidal : IsStablySymmetricMonoidal q
  /-- `a ↦ ⊗_{s ∈ S} x_{s̄} a`, `G` acting through `S`. -/
  power : EquivariantTensorProduct q S.act fun i => x (S.orbit i)
  /-- `can : (-)^{hG} ⟶ (-)^{tG}`. -/
  can : ((ihom (localSystems (nerve (SingleObj G)) (underlyingQCat q)).obj).obj
    (underlyingCategory q)) _⦋1⦌
  isCan : IsTateCanonicalMap H can

/-- The functor `T̃_p = (-)^{tG} ∘ ⊗_S : A ⟶ C` of an `OrbitTateConstruction`.
See more: Nikolaus–Scholze, On topological cyclic homology, p. 77, prose.
Catalogue: ht-con-the-functor-t-tilde-p-tate-construction-of-the-tensor-produc. -/
noncomputable def OrbitTateConstruction.functor {G : Type u} [Group G] {n m : ℕ}
    {S : FreeOrbitPresentation G n m} {H' : LocalSystemHomology (nerve (SingleObj G))
      (underlyingQCat q)} {A : SSet.{u}} {x : Fin m → (A ⟶ underlyingCategory q)}
    (D : OrbitTateConstruction q S H' x) : A ⟶ underlyingCategory q :=
  curry D.power.tensor ≫ homOfVertex (faceOf 0 D.can)

variable {q} {p : ℕ}
  {H : LocalSystemHomology (nerve (SingleObj (FinPointed.cyclicGroup.{u} p))) (underlyingQCat q)}

/-- The functor `T_p = (-)^{tC_p} ∘ (-)^{⊗p} : C ⟶ C` of a `p`-fold Tate construction.
See more: Nikolaus–Scholze, On topological cyclic homology, Proposition III.1.1, unnumbered (the
functor T_p).
Catalogue: ht-con-the-p-fold-tate-construction-functor-t-p. -/
noncomputable def PFoldTateConstruction.functor (T : PFoldTateConstruction q p H) :
    underlyingCategory q ⟶ underlyingCategory q :=
  curry T.power.tensor ≫ homOfVertex (faceOf 0 T.can)

variable (q) in
/-- `e` exhibits `one` as a *tensor unit* of `q`: `e` is a coCartesian edge over
`⟨0⟩ → ⟨1⟩` from an object over `⟨0⟩` to `one`.
See more: Nikolaus–Scholze, On topological cyclic homology, Definition III.1.4.
Catalogue: ht-def-tate-diagonal. -/
def IsTensorUnit (e : O _⦋1⦌) (one : (underlyingCategory q) _⦋0⦌) : Prop :=
  q.app _ e = finStarEdge (FinPointed.ofPartial (m := 0) (n := 1) Fin.elim0) ∧
    IsCocartesianEdge q e ∧ faceOf 0 e = (underlyingι q).app _ one

/-- The *Tate diagonal* `Δ_p : id ⟶ T_p`, an edge of `Fun(C, C)`: its component at a unit `𝟙`
is the composite `𝟙 ⟶ 𝟙^{hC_p} ⟶ 𝟙^{tC_p} ≃ T_p(𝟙)` (unit of `δ ⊣ C^*(BC_p; -)`, `can`, and
`(-)^{tC_p}` of the canonical equivalence `ε : δ𝟙 ≃ 𝟙^{⊗p}`). `ε` is not chosen freely: with
`e : u ⟶ 𝟙` the unit's coCartesian edge over `⟨0⟩ → ⟨1⟩`, a `BC_p`-family `Sg` of 2-simplices
`u ⟶ 𝟙^{(p)} ⟶ 𝟙^{⊗p}` of `O` over `⟨0⟩ → ⟨p⟩ → ⟨1⟩` (first edge coCartesian, ends the tuple
and the tensor power of `T` at `𝟙` on the nose) and a `BC_p`-family `τ` of 2-simplices
`u ⟶ 𝟙 ⟶ 𝟙^{⊗p}` with first edge `e` and long edge that of `Sg` fill `ε` as the last edge of `τ`.
The last edge of `Sg` is `T`'s own fold transport at `𝟙`, and its first edge is compatible
with `e` under each of `T`'s component transports (a 2-simplex `u ⟶ 𝟙^{(p)} ⟶ 𝟙` over
`⟨0⟩ → ⟨p⟩ → ⟨1⟩` with long edge `e`), so neither edge can be twisted by an automorphism.
Where NS Proposition III.1.2 holds (`C = Sp`, `O = Sp^⊗`), this is the source's Tate
diagonal. Over `D(ℤ)^⊗` it is empty (NS Theorem III.1.10: every `id ⟶ T_p` is zero on
homology, while `ℤ ⟶ ℤ^{tC_p}` is onto `Ĥ⁰(C_p; ℤ)`).
See more: Nikolaus–Scholze, On topological cyclic homology, Definition III.1.4.
See more: Hesselholt–Nikolaus, Topological cyclic homology, §1.1.1, prose (unnumbered).
Catalogue: ht-def-tate-diagonal. -/
def IsTateDiagonal (T : PFoldTateConstruction q p H)
    (Δp : ((ihom (underlyingCategory q)).obj (underlyingCategory q)) _⦋1⦌) : Prop :=
  let C := underlyingCategory q
  let B := nerve (SingleObj (FinPointed.cyclicGroup.{u} p))
  let v : Fin 3 → Δ[2] _⦋0⦌ := fun k => stdSimplex.obj₀Equiv.symm k
  faceOf 1 Δp = yonedaEquiv (curry (fst C Δ[0] ≫ 𝟙 C)) ∧
    faceOf 0 Δp = yonedaEquiv (curry (fst C Δ[0] ≫ T.functor)) ∧
    ∃ (one : C _⦋0⦌) (e : O _⦋1⦌) (Tu : C ⊗ Δ[1] ⟶ C) (Sg τ : B ⊗ Δ[2] ⟶ O)
      (E : B ⊗ Δ[1] ⟶ C) (σ₁ σ₂ : C _⦋2⦌) (ω : Fin p → O _⦋2⦌),
      IsTensorUnit q e one ∧ IsHomotopyClassOf H.cohomologyAdj.unit Tu ∧
      lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm 0 : Δ[1] _⦋0⦌)) ≫ Tu = 𝟙 C ∧
      lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm 1 : Δ[1] _⦋0⦌)) ≫ Tu =
        (constLocalSystem B (underlyingQCat q) ≫ H.cohomology).hom ∧
      lift (𝟙 B) (const (v 0)) ≫ Sg = const (faceOf 1 e) ∧
      lift (𝟙 B) (const (v 1)) ≫ Sg = lift (𝟙 B) (const one) ≫ T.power.tuple ∧
      lift (𝟙 B) (const (v 2)) ≫ Sg =
        lift (𝟙 B) (const one) ≫ T.power.tensor ≫ underlyingι q ∧
      (∀ b, IsCocartesianEdge q
        (yonedaEquiv (lift (const b) (𝟙 Δ[1]) ≫ (B ◁ stdSimplex.δ 2) ≫ Sg))) ∧
      (B ◁ stdSimplex.δ 0) ≫ Sg = (lift (𝟙 B) (const one) ▷ Δ[1]) ≫ T.power.foldTransport ∧
      (∀ i, faceOf 2 (ω i) = yonedaEquiv (lift (const (nerveEquiv.symm (SingleObj.star _)))
          (𝟙 Δ[1]) ≫ (B ◁ stdSimplex.δ 2) ≫ Sg) ∧
        faceOf 0 (ω i) = yonedaEquiv (lift (const one) (𝟙 Δ[1]) ≫ T.power.componentTransport i) ∧
        faceOf 1 (ω i) = e) ∧
      (B ◁ stdSimplex.δ 2) ≫ τ = snd B Δ[1] ≫ yonedaEquiv.symm e ∧
      (B ◁ stdSimplex.δ 1) ≫ τ = (B ◁ stdSimplex.δ 1) ≫ Sg ∧
      (B ◁ stdSimplex.δ 0) ≫ τ = E ≫ underlyingι q ∧
      IsEquivalenceEdge (yonedaEquiv (curry E)) ∧
      faceOf 1 (yonedaEquiv (curry E)) = (curry (snd B C)).app _ one ∧
      faceOf 0 (yonedaEquiv (curry E)) = (curry T.power.tensor).app _ one ∧
      faceOf 2 σ₁ = yonedaEquiv (lift (const one) (𝟙 Δ[1]) ≫ Tu) ∧
      faceOf 0 σ₁ = (evalAt C ((curry (snd B C)).app _ one)).app _ T.can ∧
      faceOf 2 σ₂ = faceOf 1 σ₁ ∧
      faceOf 0 σ₂ = (homOfVertex (faceOf 0 T.can)).app _ (yonedaEquiv (curry E)) ∧
      faceOf 1 σ₂ = (evalAt C one).app _ Δp

/-- The *truncated Tate construction* `T_p(n) : X ↦ (τ_{≤n}(X ⊗ ⋯ ⊗ X))^{tC_p}`: a natural map
`unit : X^{⊗p} ⟶ τ_{≤n} X^{⊗p}` in `C^{BC_p}` whose target has underlying object in the class
`le` of `n`-truncated objects, initial (in the homotopy category) among maps to such objects.
See more: Nikolaus–Scholze, On topological cyclic homology, p. 71, prose (within the proof of the
theorem these pages continue).
Catalogue: ht-con-truncated-tate-diagonal-functor-tp-n. -/
structure TruncatedPFoldTate (T : PFoldTateConstruction q p H)
    (le : (underlyingCategory q) _⦋0⦌ → Prop) where
  /-- `X^{⊗p} ⟶ τ_{≤n}(X^{⊗p})`, natural in `X`. -/
  unit : underlyingCategory q ⊗ Δ[1] ⟶
    (ihom (nerve (SingleObj (FinPointed.cyclicGroup.{u} p)))).obj (underlyingCategory q)
  unit_src : lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm 0 : Δ[1] _⦋0⦌)) ≫ unit =
    curry T.power.tensor
  trunc_le : ∀ X, le ((evalAt _ (baseVertex _)).app _
    (faceOf 0 (yonedaEquiv (lift (const X) (𝟙 Δ[1]) ≫ unit))))
  universal : ∀ X Y, le ((evalAt _ (baseVertex _)).app _ Y) →
    Function.Bijective fun f : hoObj (faceOf 0
        (yonedaEquiv (lift (const X) (𝟙 Δ[1]) ≫ unit))) ⟶ hoObj Y =>
      Truncated.HomotopyCategory.homMk
        (Edge.mk' (yonedaEquiv (lift (const X) (𝟙 Δ[1]) ≫ unit))).toTruncated ≫ f

/-- The functor `T_p(n) = (-)^{tC_p} ∘ τ_{≤n} ∘ (-)^{⊗p} : C ⟶ C`.
See more: Nikolaus–Scholze, On topological cyclic homology, p. 71, prose (within the proof of the
theorem these pages continue).
Catalogue: ht-con-truncated-tate-diagonal-functor-tp-n. -/
noncomputable def TruncatedPFoldTate.functor {T : PFoldTateConstruction q p H}
    {le : (underlyingCategory q) _⦋0⦌ → Prop} (D : TruncatedPFoldTate T le) :
    underlyingCategory q ⟶ underlyingCategory q :=
  (lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm 1 : Δ[1] _⦋0⦌)) ≫ D.unit) ≫
    homOfVertex (faceOf 0 T.can)

end SSet
