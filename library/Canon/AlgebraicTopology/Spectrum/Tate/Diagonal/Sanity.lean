import Canon.AlgebraicTopology.Spectrum.Tate.Diagonal
import Canon.AlgebraicTopology.Quasicategory.SymmetricMonoidal.Basic.Sanity

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial

namespace SSet.TateDiagonalSanity

/-- `T_p`: in `C_3`, some rotation carries the factor `0` to the factor `1` (the action on the
factors is the cyclic permutation, not trivial).
Catalogue: ht-con-the-p-fold-tate-construction-functor-t-p. -/
theorem cyclicRotation_three_moves_zero :
    ∃ g : FinPointed.cyclicGroup.{u} 3, FinPointed.cyclicRotation 3 g 0 = 1 :=
  ⟨ULift.up ⟨finRotate 3, Subgroup.mem_zpowers _⟩, rfl⟩

/-- `T_p`: there is no `4`-fold Tate construction (`p` must be prime).
Catalogue: ht-con-the-p-fold-tate-construction-functor-t-p. -/
theorem pFoldTateConstruction_four_isEmpty {O : SSet.{u}} (q : O ⟶ finPointedNerve.{u})
    [(underlyingCategory q).Quasicategory] (H : LocalSystemHomology
      (nerve (SingleObj (FinPointed.cyclicGroup.{u} 4))) (underlyingQCat q)) :
    IsEmpty (PFoldTateConstruction q 4 H) :=
  ⟨fun T => by rcases T.prime.eq_one_or_self_of_dvd 2 ⟨2, rfl⟩ with h | h <;> omega⟩

/-- The canonical map's target is a Tate construction in the sense of `IsTateFunctor`.
Catalogue: ht-def-tate-diagonal. -/
theorem isTateFunctor_of_isTateCanonicalMap {G : Type u} [Group G] {C : QCat.{u}}
    {H : LocalSystemHomology (nerve (SingleObj G)) C}
    {can : ((ihom (localSystems (nerve (SingleObj G)) C).obj).obj C.obj) _⦋1⦌}
    (h : IsTateCanonicalMap H can) : IsTateFunctor H (faceOf 0 can) := by
  unfold IsTateCanonicalMap at h
  unfold IsTateFunctor
  intros
  obtain ⟨hG, hC, E, Nme, ρ, D, Nmδ, Nm, T, h₁, h₂, h₃, h₄, h₅, h₆, h₇, hc, y'', f'', g, e,
    τ₁, τ₂, hz, hpo⟩ := h
  exact ⟨hG, hC, E, Nme, ρ, D, Nmδ, Nm, T, h₁, h₂, h₃, h₄, h₅, h₆, h₇, y'', f'', g, _, e,
    τ₁, τ₂, hz, hpo⟩

/-- `T_p`: the functor `T_p` ends in a Tate construction `(-)^{tC_p}`.
Catalogue: ht-con-the-p-fold-tate-construction-functor-t-p. -/
theorem pFoldTateConstruction_isTateFunctor {O : SSet.{u}} {q : O ⟶ finPointedNerve.{u}}
    [(underlyingCategory q).Quasicategory] {p : ℕ} {H : LocalSystemHomology
      (nerve (SingleObj (FinPointed.cyclicGroup.{u} p))) (underlyingQCat q)}
    (T : PFoldTateConstruction q p H) : IsTateFunctor H (faceOf 0 T.can) :=
  isTateFunctor_of_isTateCanonicalMap T.isCan

/-- Finite free `G`-sets: the trivial action of `C_2 = Multiplicative (ZMod 2)` on a point is
not free.
Catalogue: ht-con-the-functor-i-tensor-product-of-spectra-indexed-by-a-finite. -/
theorem freeOrbitPresentation_act_ne_one
    (S : FreeOrbitPresentation (Multiplicative (ZMod 2)) 1 1) : S.act ≠ 1 := by
  intro h
  have h₁ := S.free (Multiplicative.ofAdd 1) 0
    (by simp only [h, MonoidHom.one_apply, Equiv.Perm.one_apply])
  exact absurd (ofAdd_eq_one.mp h₁) (by decide)

section FreeGSet
variable {G : Type u} [Group G] {n m : ℕ}

/-- The action of a presentation on `ULift (Fin n)`. -/
@[instance_reducible]
def presentationMulAction (S : FreeOrbitPresentation G n m) :
    MulAction G (ULift.{u} (Fin n)) where
  smul g x := ⟨S.act g x.down⟩
  one_smul x := congrArg ULift.up (by rw [map_one, Equiv.Perm.one_apply])
  mul_smul g h x := congrArg ULift.up (by rw [map_mul, Equiv.Perm.mul_apply]; rfl)

/-- The finite free `G`-set of a presentation, an object of `Tate.Basic`'s `Free_G`
(`FiniteFreeGSet G`). -/
noncomputable def presentationFreeGSet (S : FreeOrbitPresentation G n m) :
    FiniteFreeGSet G :=
  letI : MulAction G (FintypeCat.of (ULift.{u} (Fin n))) := presentationMulAction S
  ⟨Action.FintypeCat.ofMulAction G (FintypeCat.of (ULift.{u} (Fin n))),
    isCancelSMul_iff_eq_one_of_smul_eq.mpr fun g x h => S.free g x.down (congrArg ULift.down h)⟩

/-- `I`, agreement with `Tate.Basic`: a presentation `S` is a finite free `G`-set
(`FiniteFreeGSet G`) whose orbit set under `FiniteFreeGSet.orbitFunctor` is `Fin m`, by `orbit`.
Catalogue: ht-con-the-functor-i-tensor-product-of-spectra-indexed-by-a-finite. -/
theorem freeOrbitPresentation_orbitFunctor_equiv (S : FreeOrbitPresentation G n m) :
    ∃ e : MulAction.orbitRel.Quotient G (presentationFreeGSet S).obj.V ≃ Fin m,
      (FiniteFreeGSet.orbitFunctor G).obj (presentationFreeGSet S) =
        FintypeCat.of (MulAction.orbitRel.Quotient G (presentationFreeGSet S).obj.V) ∧
      ∀ i : Fin n, e (Quotient.mk'' (ULift.up i)) = S.orbit i := by
  let _ := presentationMulAction S
  refine ⟨Equiv.ofBijective (Quotient.lift (fun x : ULift.{u} (Fin n) => S.orbit x.down) ?_)
    ⟨?_, ?_⟩, rfl, fun _ => rfl⟩
  · rintro a b ⟨g, hg⟩
    exact ((S.orbit_eq_iff b.down a.down).2 ⟨g, congrArg ULift.down hg⟩).symm
  · intro x y hxy
    induction x using Quotient.inductionOn with | h a => ?_
    induction y using Quotient.inductionOn with | h b => ?_
    obtain ⟨g, hg⟩ := (S.orbit_eq_iff a.down b.down).1 hxy
    exact (Quotient.sound (⟨g, congrArg ULift.up hg⟩ : b ∈ MulAction.orbit G a)).symm
  · intro j
    obtain ⟨i, rfl⟩ := S.orbit_surjective j
    exact ⟨Quotient.mk'' (ULift.up i), rfl⟩

end FreeGSet

/-- `I`: there is no tensor product over the orbits in a `q` which is not a symmetric monoidal
∞-category (the empty simplicial set over `N(Fin∗)`).
Catalogue: ht-con-the-functor-i-tensor-product-of-spectra-indexed-by-a-finite. -/
theorem orbitTensorProduct_empty_isEmpty {G : Type u} [Group G] {m : ℕ} {A : SSet.{u}}
    (x : Fin m → (A ⟶ underlyingCategory SymmetricMonoidalBasicSanity.emptyOver.{u})) :
    IsEmpty (OrbitTensorProduct SymmetricMonoidalBasicSanity.emptyOver G x) :=
  ⟨fun D => SymmetricMonoidalBasicSanity.not_isSymmetricMonoidal_empty D.symmetricMonoidal⟩

/-- `I`: `G` acts trivially on the tuple, which is constant along `BG`: at two vertices `b`,
`b'` of `BG` and a vertex `a` of `A` the tuples `(x₁ a, …, x_m a)` at `(b, a)` and `(b', a)`
agree (NS pp. 76-77: `I` factors through the projection forgetting the `BG`-coordinate).
Catalogue: ht-con-the-functor-i-tensor-product-of-spectra-indexed-by-a-finite. -/
theorem orbitTensorProduct_tuple_const {O : SSet.{u}} {q : O ⟶ finPointedNerve.{u}}
    [(underlyingCategory q).Quasicategory] {G : Type u} [Group G] {m : ℕ} {A : SSet.{u}}
    {x : Fin m → (A ⟶ underlyingCategory q)} (D : OrbitTensorProduct q G x)
    (b b' : (nerve (SingleObj G)) _⦋0⦌) (a : A _⦋0⦌) :
    lift (const b : Δ[0] ⟶ _) (const a) ≫ D.tuple = lift (const b') (const a) ≫ D.tuple := by
  rw [D.tuple_trivial]
  simp only [← Category.assoc, lift_snd]

/-- A Tate canonical map is for a finite group. -/
theorem isTateCanonicalMap_finite {G : Type u} [Group G] {C : QCat.{u}}
    {H : LocalSystemHomology (nerve (SingleObj G)) C}
    {can : ((ihom (localSystems (nerve (SingleObj G)) C).obj).obj C.obj) _⦋1⦌}
    (h : IsTateCanonicalMap H can) : Finite G := by
  unfold IsTateCanonicalMap at h
  exact h.1

/-- `T̃_p`: there is no Tate construction `(⊗_S X_{s̄})^{tG}` for an infinite group `G` (e.g.
`ℤ`, with `S = ∅`).
Catalogue: ht-con-the-functor-t-tilde-p-tate-construction-of-the-tensor-produc. -/
theorem orbitTateConstruction_infinite_isEmpty {O : SSet.{u}} {q : O ⟶ finPointedNerve.{u}}
    [(underlyingCategory q).Quasicategory] {G : Type u} [Group G] [Infinite G] {n m : ℕ}
    (S : FreeOrbitPresentation G n m)
    (H : LocalSystemHomology (nerve (SingleObj G)) (underlyingQCat q)) {A : SSet.{u}}
    (x : Fin m → (A ⟶ underlyingCategory q)) : IsEmpty (OrbitTateConstruction q S H x) :=
  ⟨fun D => have := isTateCanonicalMap_finite D.isCan; not_finite G⟩

/-- `T̃_p`: there is no Tate construction `(⊗_S X_{s̄})^{tG}` in a `q` which is not stably
symmetric monoidal (the empty simplicial set over `N(Fin∗)`).
Catalogue: ht-con-the-functor-t-tilde-p-tate-construction-of-the-tensor-produc. -/
theorem orbitTateConstruction_empty_isEmpty
    [(underlyingCategory SymmetricMonoidalBasicSanity.emptyOver.{u}).Quasicategory]
    {G : Type u} [Group G] {n m : ℕ} (S : FreeOrbitPresentation G n m)
    (H : LocalSystemHomology (nerve (SingleObj G))
      (underlyingQCat SymmetricMonoidalBasicSanity.emptyOver.{u})) {A : SSet.{u}}
    (x : Fin m → (A ⟶ underlyingCategory SymmetricMonoidalBasicSanity.emptyOver.{u})) :
    IsEmpty (OrbitTateConstruction SymmetricMonoidalBasicSanity.emptyOver S H x) :=
  ⟨fun D => SymmetricMonoidalBasicSanity.not_isStablySymmetricMonoidal_empty
    D.stablySymmetricMonoidal⟩

/-- `T̃_p`: the functor ends in a Tate construction `(-)^{tG}`.
Catalogue: ht-con-the-functor-t-tilde-p-tate-construction-of-the-tensor-produc. -/
theorem orbitTateConstruction_isTateFunctor {O : SSet.{u}} {q : O ⟶ finPointedNerve.{u}}
    [(underlyingCategory q).Quasicategory] {G : Type u} [Group G] {n m : ℕ}
    {S : FreeOrbitPresentation G n m}
    {H : LocalSystemHomology (nerve (SingleObj G)) (underlyingQCat q)} {A : SSet.{u}}
    {x : Fin m → (A ⟶ underlyingCategory q)} (D : OrbitTateConstruction q S H x) :
    IsTateFunctor H (faceOf 0 D.can) :=
  isTateFunctor_of_isTateCanonicalMap D.isCan

/-- Faces commute with maps of simplicial sets. -/
theorem faceOf_app {A B : SSet.{u}} (f : A ⟶ B) {n : ℕ} (i : Fin (n + 2)) (x : A _⦋n + 1⦌) :
    faceOf i (f.app _ x) = f.app _ (faceOf i x) :=
  (NatTrans.naturality_apply f (SimplexCategory.δ i).op x).symm

/-- Evaluating `curry g : Y ⟶ Fun(K, Z)` at a vertex `v` of `K` is `g` at `(v, -)`. -/
theorem curry_comp_evalAt {K Y Z : SSet.{u}} (g : K ⊗ Y ⟶ Z) (v : K _⦋0⦌) :
    curry g ≫ evalAt Z v = lift (const v) (𝟙 Y) ≫ g := by
  rw [evalAt, ← Category.assoc, comp_lift, comp_const, Category.comp_id,
    ← Category.id_comp (curry g), ← lift_whiskerLeft, Category.assoc,
    whiskerLeft_curry_ihom_ev_app]

section
variable {O : SSet.{u}} {q : O ⟶ finPointedNerve.{u}} [(underlyingCategory q).Quasicategory]
  {p : ℕ} {H : LocalSystemHomology (nerve (SingleObj (FinPointed.cyclicGroup.{u} p)))
    (underlyingQCat q)} {T : PFoldTateConstruction q p H}

/-- Tate diagonal: its component at every object `X` is a map `X ⟶ T_p(X)`.
Catalogue: ht-def-tate-diagonal. -/
theorem isTateDiagonal_component
    {Δp : ((ihom (underlyingCategory q)).obj (underlyingCategory q)) _⦋1⦌}
    (h : IsTateDiagonal T Δp) (X : (underlyingCategory q) _⦋0⦌) :
    faceOf 1 ((evalAt _ X).app _ Δp) = X ∧
      faceOf 0 ((evalAt _ X).app _ Δp) = T.functor.app _ X := by
  obtain ⟨h₁, h₀, -⟩ := h
  refine ⟨?_, ?_⟩
  · rw [faceOf_app, h₁, ← yonedaEquiv_comp, curry_comp_evalAt, Category.comp_id, lift_fst,
      yonedaEquiv_const]
  · rw [faceOf_app, h₀, ← yonedaEquiv_comp, curry_comp_evalAt, lift_fst_assoc,
      yonedaEquiv_comp, yonedaEquiv_const]

/-- Tate diagonal: if `T_p` is not the identity functor, a Tate diagonal is not a loop (its
target `T_p` differs from its source `id`); in particular no degenerate edge is one.
Catalogue: ht-def-tate-diagonal. -/
theorem isTateDiagonal_target_ne_source
    {Δp : ((ihom (underlyingCategory q)).obj (underlyingCategory q)) _⦋1⦌}
    (h : IsTateDiagonal T Δp) (hT : T.functor ≠ 𝟙 _) : faceOf 0 Δp ≠ faceOf 1 Δp := by
  obtain ⟨h₁, h₀, -⟩ := h
  intro he
  rw [h₀, h₁] at he
  have hc := curry_injective (yonedaEquiv.injective he)
  apply hT
  simpa only [lift_fst_assoc, lift_fst, Category.id_comp, Category.comp_id] using
    congrArg (lift (𝟙 (underlyingCategory q)) (stdSimplex.isTerminalObj₀.from _) ≫ ·) hc

/-- `T_p(n)`: with no `n`-truncated objects there is no truncation (if `C` has an object).
Catalogue: ht-con-truncated-tate-diagonal-functor-tp-n. -/
theorem truncatedPFoldTate_isEmpty_of_false (X : (underlyingCategory q) _⦋0⦌) :
    IsEmpty (TruncatedPFoldTate T fun _ => False) :=
  ⟨fun D => D.trunc_le X⟩

/-- `T_p(n)`: when every object counts as truncated (`n = ∞`), every truncation map
`X^{⊗p} ⟶ τ X^{⊗p}` is an equivalence, so `T_p(∞) ≃ T_p` (Yoneda in the homotopy category).
Catalogue: ht-con-truncated-tate-diagonal-functor-tp-n. -/
theorem truncatedPFoldTate_true_isEquivalenceEdge (D : TruncatedPFoldTate T fun _ => True)
    (X : (underlyingCategory q) _⦋0⦌) :
    IsEquivalenceEdge (yonedaEquiv (lift (const X) (𝟙 Δ[1]) ≫ D.unit)) := by
  obtain ⟨r, hr⟩ := (D.universal X (faceOf 1 (yonedaEquiv (lift (const X) (𝟙 Δ[1]) ≫ D.unit)))
    trivial).2 (𝟙 _)
  refine ⟨⟨r, hr, (D.universal X _ trivial).1 ?_⟩⟩
  dsimp only at hr ⊢
  erw [← Category.assoc, hr, Category.id_comp]

/-- Tate diagonal, uniqueness at the unit (stated, not proved here): two Tate diagonals for the
same `T` have homotopic components at every tensor unit `𝟙` — a 2-simplex of `C` with faces
`Δ₁(𝟙)`, `Δ₂(𝟙)` and the identity of `T_p(𝟙)`. True of the source's `Δ_p` (NS Proposition
III.1.2); the predicate pins the unit component through `T`'s fold and component transports.
Catalogue: ht-def-tate-diagonal. -/
def TateDiagonalUnitHomotopy (T : PFoldTateConstruction q p H) : Prop :=
  ∀ Δ₁ Δ₂ : ((ihom (underlyingCategory q)).obj (underlyingCategory q)) _⦋1⦌,
    IsTateDiagonal T Δ₁ → IsTateDiagonal T Δ₂ →
    ∀ (e : O _⦋1⦌) (one : (underlyingCategory q) _⦋0⦌), IsTensorUnit q e one →
      ∃ σ : (underlyingCategory q) _⦋2⦌,
        faceOf 2 σ = (evalAt _ one).app _ Δ₁ ∧ faceOf 1 σ = (evalAt _ one).app _ Δ₂ ∧
        faceOf 0 σ = (underlyingCategory q).σ 0 (T.functor.app _ one)

end

noncomputable section Degenerate

open Bicategory MonoidalClosed

/-- The hom-categories of the homotopy 2-category `QCat`. -/
local instance homCategoryQCatZero (a b : QCat.{0}) : Category (a ⟶ b) :=
  Bicategory.homCategory a b

/-- `Y` is subterminal: any two maps into `Y` agree. -/
def Subterminal (Y : SSet.{0}) : Prop := ∀ ⦃Z : SSet.{0}⦄ (a b : Z ⟶ Y), a = b

theorem sub_point : Subterminal (Δ[0] : SSet.{0}) :=
  fun _ a b => stdSimplex.isTerminalObj₀.hom_ext a b

theorem sub_ihom {A Y : SSet.{0}} (hY : Subterminal Y) : Subterminal ((ihom A).obj Y) :=
  fun _ _ _ => uncurry_injective (hY _ _)

theorem sub_tensor {A B : SSet.{0}} (hA : Subterminal A) (hB : Subterminal B) :
    Subterminal (A ⊗ B) :=
  fun _ _ _ => CartesianMonoidalCategory.hom_ext _ _ (hA _ _) (hB _ _)

theorem sub_pullback {A B C : SSet.{0}} {f : A ⟶ C} {g : B ⟶ C} (hA : Subterminal A)
    (hB : Subterminal B) : Subterminal (pullback f g) :=
  fun _ _ _ => pullback.hom_ext (hA _ _) (hB _ _)

/-- The constant vertex of `Fun(A, Y)` at a point of `Y`. -/
def ptIhom {A Y : SSet.{0}} (p : Δ[0] ⟶ Y) : Δ[0] ⟶ (ihom A).obj Y :=
  curry (stdSimplex.isTerminalObj₀.from _ ≫ p)

/-- The `n`-simplex of a pointed simplicial set at its point. -/
def ptSimplex {Y : SSet.{0}} (p : Δ[0] ⟶ Y) (n : ℕ) : Y _⦋n⦌ :=
  SSet.yonedaEquiv (stdSimplex.isTerminalObj₀.from Δ[n] ≫ p)

theorem triv {Y : SSet.{0}} (hY : Subterminal Y) (p : Δ[0] ⟶ Y) :
    trivialFibrations (toUnit Y) := by
  intro A B i _
  exact ⟨fun {_ _} _ =>
    ⟨⟨⟨stdSimplex.isTerminalObj₀.from B ≫ p, hY _ _, toUnit_unique _ _⟩⟩⟩⟩

theorem terminal_initial {Y : SSet.{0}} (hY : Subterminal Y) (p : Δ[0] ⟶ Y) (v : Y _⦋0⦌) :
    IsHomTerminal Y v ∧ IsHomInitial Y v := by
  have hs (v w : Y _⦋0⦌) : Subterminal (homSpace Y v w) := by
    unfold homSpace; exact sub_pullback (sub_ihom hY) sub_point
  have pt (v w : Y _⦋0⦌) : Δ[0] ⟶ homSpace Y v w := by
    unfold homSpace; exact pullback.lift (ptIhom p) (𝟙 _) (sub_tensor hY hY _ _)
  exact ⟨fun w => triv (hs w v) (pt w v), fun w => triv (hs v w) (pt v w)⟩

theorem simplex_eq' {X : SSet.{0}} (hX : Subterminal X) {n : ℕ} (a b : X _⦋n⦌) : a = b :=
  SSet.yonedaEquiv.symm.injective (hX _ _)

theorem isZeroVertex_of_subterminal {Y : SSet.{0}} (hY : Subterminal Y) (p : Δ[0] ⟶ Y)
    (v : Y _⦋0⦌) : IsZeroVertex Y v :=
  ⟨(terminal_initial hY p v).2, (terminal_initial hY p v).1⟩

theorem isPullbackSquare_of_subterminal {Y : SSet.{0}} (hY : Subterminal Y) (p : Δ[0] ⟶ Y)
    {x'' x y'' y : Y _⦋0⦌} {f'' : Edge x'' y''} {g : Edge y'' y} {g'' : Edge x'' x}
    {f : Edge x y} {h : Edge x'' y} (τ₁ : Edge.CompStruct f'' g h)
    (τ₂ : Edge.CompStruct g'' f h) : IsPullbackSquare τ₁ τ₂ := by
  have hs : Subterminal (coneSpace (hornCospan f g)) :=
    sub_pullback (sub_ihom (sub_ihom hY)) hY
  have pt : Δ[0] ⟶ coneSpace (hornCospan f g) := pullback.lift (ptIhom (ptIhom p)) p
    (sub_tensor (sub_ihom (sub_ihom hY)) (sub_ihom (sub_ihom hY)) _ _)
  exact ⟨SSet.yonedaEquiv pt, simplex_eq' hY _ _, simplex_eq' hY _ _,
    simplex_eq' hY _ _, simplex_eq' hY _ _, (terminal_initial hs pt _).1⟩

theorem isPushoutSquare_of_subterminal {Y : SSet.{0}} (hY : Subterminal Y) (p : Δ[0] ⟶ Y)
    {x'' x y'' y : Y _⦋0⦌} {f'' : Edge x'' y''} {g : Edge y'' y} {g'' : Edge x'' x}
    {f : Edge x y} {h : Edge x'' y} (τ₁ : Edge.CompStruct f'' g h)
    (τ₂ : Edge.CompStruct g'' f h) : IsPushoutSquare τ₁ τ₂ := by
  have hs : Subterminal (coconeSpace (hornSpan g'' f'')) :=
    sub_pullback (sub_ihom (sub_ihom hY)) hY
  have pt : Δ[0] ⟶ coconeSpace (hornSpan g'' f'') := pullback.lift (ptIhom (ptIhom p)) p
    (sub_tensor (sub_ihom (sub_ihom hY)) (sub_ihom (sub_ihom hY)) _ _)
  exact ⟨SSet.yonedaEquiv pt, simplex_eq' hY _ _, simplex_eq' hY _ _,
    simplex_eq' hY _ _, simplex_eq' hY _ _, (terminal_initial hs pt _).2⟩

/-- A pointed subterminal simplicial set (a copy of `Δ⁰`) is a stable ∞-category. -/
theorem isStableCategory_of_subterminal {Y : SSet.{0}} (hY : Subterminal Y) (p : Δ[0] ⟶ Y) :
    IsStableCategory Y where
  quasicategory := ⟨fun _ _ _ _ _ => ⟨stdSimplex.isTerminalObj₀.from _ ≫ p, hY _ _⟩⟩
  exists_zero := ⟨SSet.yonedaEquiv p, isZeroVertex_of_subterminal hY p _⟩
  exists_fiber := fun ⦃x _⦄ f => ⟨x, x, .id x, f, .id x, f, .idComp f, .idComp f,
    isZeroVertex_of_subterminal hY p _, isPullbackSquare_of_subterminal hY p _ _⟩
  exists_cofiber := fun ⦃x'' x⦄ g'' => ⟨x'', x, .id x'', g'', .id x, g'', .idComp g'',
    .compId g'', isZeroVertex_of_subterminal hY p _, isPushoutSquare_of_subterminal hY p _ _⟩
  pullback_iff_pushout := fun ⦃_ _ _ _⦄ ⦃_ _ _ _ _⦄ τ₁ τ₂ _ =>
    iff_of_true (isPullbackSquare_of_subterminal hY p τ₁ τ₂)
      (isPushoutSquare_of_subterminal hY p τ₁ τ₂)

/-- A pointed subterminal simplicial set is terminal. -/
def isTerminalOfSubterminal {Y : SSet.{0}} (hY : Subterminal Y) (p : Δ[0] ⟶ Y) :
    IsTerminal Y :=
  IsTerminal.ofUniqueHom (fun Z => stdSimplex.isTerminalObj₀.from Z ≫ p) (fun _ _ => hY _ _)

/-- The underlying ∞-category of `q` lies over `⟨1⟩`. -/
theorem underlyingι_comp_proj {O : SSet.{0}} (q : O ⟶ finPointedNerve.{0}) {A : SSet.{0}}
    (g : A ⟶ underlyingCategory q) : g ≫ underlyingι q ≫ q = const (finStarVertex 1) := by
  rw [underlyingι, pullback.condition, comp_const, comp_const]

/-- The underlying ∞-category of the unit lies over `⟨1⟩`. -/
theorem underlyingι_id {A : SSet.{0}} (g : A ⟶ underlyingCategory (𝟙 finPointedNerve.{0})) :
    g ≫ underlyingι _ = const (finStarVertex 1) := by
  simpa only [Category.comp_id] using underlyingι_comp_proj (𝟙 finPointedNerve.{0}) g

/-- The underlying ∞-category of the unit `𝟙 : N(Fin∗) ⟶ N(Fin∗)` is a point. -/
theorem subterminal_underlying_id : Subterminal (underlyingCategory (𝟙 finPointedNerve.{0})) :=
  fun _ a b => pullback.hom_ext ((underlyingι_id a).trans (underlyingι_id b).symm) (sub_point _ _)

/-- The object `⟨1⟩` of the underlying ∞-category of the unit. -/
def underlyingPoint : Δ[0] ⟶ underlyingCategory (𝟙 finPointedNerve.{0}) :=
  pullback.lift (const (finStarVertex 1)) (𝟙 _) (by rw [Category.comp_id, Category.id_comp])

/-- The underlying ∞-category of the unit is a quasi-category. -/
instance quasicategory_underlying_id : (underlyingCategory (𝟙 finPointedNerve.{0})).Quasicategory :=
  (isStableCategory_of_subterminal subterminal_underlying_id underlyingPoint).quasicategory

/-- The underlying ∞-category of the unit is terminal. -/
def isTerminalUnderlyingId : IsTerminal (underlyingCategory (𝟙 finPointedNerve.{0})) :=
  isTerminalOfSubterminal subterminal_underlying_id underlyingPoint

/-- Every edge is `𝟙`-coCartesian. -/
theorem isCocartesianEdge_id {X : SSet.{0}} (e : X _⦋1⦌) : IsCocartesianEdge (𝟙 X) e :=
  fun _ _ τ _ sq =>
    ⟨⟨{ l := τ
        fac_left := by simpa only [Category.comp_id] using sq.w.symm
        fac_right := by simp only [Category.comp_id] }⟩⟩

/-- A product of terminal simplicial sets is terminal. -/
def isTerminalTensor' {X Y : SSet.{0}} (hX : IsTerminal X) (hY : IsTerminal Y) :
    IsTerminal (X ⊗ Y) :=
  IsTerminal.ofUniqueHom (fun T => lift (hX.from T) (hY.from T))
    (fun _ _ => CartesianMonoidalCategory.hom_ext _ _ (hX.hom_ext _ _) (hY.hom_ext _ _))

/-- An exponential of a terminal simplicial set is terminal. -/
def isTerminalIhom' (A : SSet.{0}) {X : SSet.{0}} (hX : IsTerminal X) :
    IsTerminal ((ihom A).obj X) :=
  IsTerminal.ofUniqueHom (fun _ => curry (hX.from _))
    (fun _ _ => uncurry_injective (hX.hom_ext _ _))

theorem isIso_of_isTerminal' {X Y : SSet.{0}} (hX : IsTerminal X) (hY : IsTerminal Y)
    (f : X ⟶ Y) : IsIso f :=
  ⟨⟨hX.from _, hX.hom_ext _ _, hY.hom_ext _ _⟩⟩

/-- The simplices of `BG` for a subsingleton `G` are unique. -/
instance subsingleton_nerve_obj (G : Type) [Group G] [Subsingleton G]
    (n : SimplexCategoryᵒᵖ) : Subsingleton ((nerve (SingleObj G)).obj n) :=
  ⟨fun _ _ => CategoryTheory.Functor.ext (fun _ => rfl)
    (fun _ _ _ => Subsingleton.elim (α := G) _ _)⟩

/-- `BG` is terminal for a subsingleton `G`. -/
def isTerminalNerve (G : Type) [Group G] [Subsingleton G] :
    IsTerminal (nerve (SingleObj G)) :=
  IsTerminal.ofUniqueHom
    (fun _ => { app := fun _ => ↾fun _ => (Functor.const _).obj (SingleObj.star G)
                naturality := fun _ _ _ => by ext; exact Subsingleton.elim _ _ })
    (fun _ _ => by ext; exact Subsingleton.elim _ _)

theorem subsingleton_hom_hoFunctor_of_isTerminal {T : SSet.{0}} (hT : IsTerminal T)
    (a b : hoFunctor.obj T) : Subsingleton (a ⟶ b) :=
  ⟨fun _ _ => (Cat.equivOfIso (hoFunctor.mapIso
    (hT.uniqueUpToIso stdSimplex.isTerminalObj₀))).functor.map_injective
    (@Subsingleton.elim _ (IsDiscrete.subsingleton
      (C := ((truncation 2).obj Δ[0]).HomotopyCategory) _ _) _ _)⟩

theorem hom_eq_of_isTerminal {A B : QCat.{0}} (hB : IsTerminal B.obj) (f g : A ⟶ B) : f = g :=
  ObjectProperty.hom_ext _ (hB.hom_ext _ _)

theorem subsingleton_twoCell_of_isTerminal {A B : QCat.{0}} (hB : IsTerminal B.obj)
    (f g : A ⟶ B) : Subsingleton (f ⟶ g) :=
  ⟨fun a b => CatEnrichedOrdinary.Hom.ext a b (@Subsingleton.elim _
    (subsingleton_hom_hoFunctor_of_isTerminal (isTerminalIhom' A.obj hB) _ _) _ _)⟩

open SimplicialObject.Truncated in
theorem isHomotopyClassOf_id {A B : QCat.{0}} (f : A ⟶ B) :
    IsHomotopyClassOf (𝟙 f) (fst A.obj Δ[1] ≫ f.hom) := by
  refine ⟨(CatEnrichedOrdinary.homEquiv f).as.as, (CatEnrichedOrdinary.homEquiv f).as.as,
    Truncated.Edge.id _, ?_, ?_⟩
  · apply heq_of_eq
    simp only [Truncated.Edge.id]
    with_unfolding_all rfl
  · erw [Truncated.HomotopyCategory.homMk_id]
    exact heq_of_eq rfl

theorem isHomotopyClassOf_eqToHom {A B : QCat.{0}} {f g : A ⟶ B} (h : f = g) :
    IsHomotopyClassOf (eqToHom h) (fst A.obj Δ[1] ≫ f.hom) := by
  subst h
  exact isHomotopyClassOf_id f

/-- In a strict bicategory, mutually inverse 1-cells are adjoint. -/
def adjunctionOfEq {B : Type*} [Bicategory B] [Bicategory.Strict B] {a b : B} {f : a ⟶ b}
    {g : b ⟶ a} (h₁ : f ≫ g = 𝟙 a) (h₂ : g ≫ f = 𝟙 b) : f ⊣ g where
  unit := eqToHom h₁.symm
  counit := eqToHom h₂
  left_triangle := by
    simp only [leftZigzag, bicategoricalComp, Bicategory.eqToHom_whiskerRight,
      BicategoricalCoherence.assoc_iso, Strict.associator_eqToIso,
      BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, Iso.trans_hom,
      eqToIso.hom, Bicategory.whiskerRightIso_hom, Iso.refl_hom, whiskerRight_comp, eqToIso.inv,
      Bicategory.id_whiskerRight, Category.assoc, eqToHom_naturality, Category.comp_id,
      eqToHom_trans, eqToHom_refl, Bicategory.whiskerLeft_eqToHom, Strict.leftUnitor_eqToIso,
      Strict.rightUnitor_eqToIso]
  right_triangle := by
    simp only [rightZigzag, bicategoricalComp, Bicategory.whiskerLeft_eqToHom,
      BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.whiskerRight_iso,
      BicategoricalCoherence.refl_iso, Strict.associator_eqToIso, Iso.trans_hom,
      Bicategory.whiskerRightIso_hom, Iso.refl_hom, whiskerRight_comp, eqToIso.inv,
      Bicategory.id_whiskerRight, eqToIso.hom, Category.assoc, eqToHom_naturality,
      Category.comp_id, eqToHom_trans, eqToHom_refl, Iso.symm_hom,
      Bicategory.eqToHom_whiskerRight, Strict.rightUnitor_eqToIso, Strict.leftUnitor_eqToIso]

/-- Adjoint 1-cells between quasi-categories with terminal underlying simplicial sets. -/
def adjunctionOfIsTerminal {A B : QCat.{0}} (hA : IsTerminal A.obj)
    (hB : IsTerminal B.obj) (f : A ⟶ B) (g : B ⟶ A) : Bicategory.Adjunction f g :=
  adjunctionOfEq (hom_eq_of_isTerminal hA _ _) (hom_eq_of_isTerminal hB _ _)

/-- Local systems valued in a terminal quasi-category form a point. -/
def isTerminalLocalSystems (Y : SSet.{0}) {C : QCat.{0}} (hC : IsTerminal C.obj) :
    IsTerminal (localSystems Y C).obj :=
  isTerminalIhom' Y hC

/-- `C_*(X; -)` and `C^*(X; -)` for a terminal `C`. -/
def zHomology (X : SSet.{0}) (C : QCat.{0}) (hC : IsTerminal C.obj) :
    LocalSystemHomology X C where
  homology := ObjectProperty.homMk (hC.from _)
  cohomology := ObjectProperty.homMk (hC.from _)
  homologyAdj := adjunctionOfIsTerminal (isTerminalLocalSystems X hC) hC _ _
  cohomologyAdj := adjunctionOfIsTerminal hC (isTerminalLocalSystems X hC) _ _

/-- `f_!` and `f_*` for a terminal `C`. -/
def zPushforward {Y Z : SSet.{0}} (C : QCat.{0}) (hC : IsTerminal C.obj) (f : Y ⟶ Z) :
    LocalSystemPushforward f C where
  pushLeft := ObjectProperty.homMk ((isTerminalLocalSystems Z hC).from _)
  pushRight := ObjectProperty.homMk ((isTerminalLocalSystems Z hC).from _)
  leftAdj := adjunctionOfIsTerminal (isTerminalLocalSystems Y hC)
    (isTerminalLocalSystems Z hC) _ _
  rightAdj := adjunctionOfIsTerminal (isTerminalLocalSystems Z hC)
    (isTerminalLocalSystems Y hC) _ _

/-- `Y ×_* Y = Y × Y`. -/
def isLimitPullbackConeFstSnd (Y : SSet.{0}) :
    IsLimit (PullbackCone.mk (fst Y Y) (snd Y Y)
      (toUnit_unique (fst Y Y ≫ toUnit Y) (snd Y Y ≫ toUnit Y))) :=
  PullbackCone.IsLimit.mk _ (fun s => lift s.fst s.snd) (fun s => lift_fst _ _)
    (fun s => lift_snd _ _) (fun s m h₁ h₂ => CartesianMonoidalCategory.hom_ext _ _
      (by rw [lift_fst]; exact h₁) (by rw [lift_snd]; exact h₂))

theorem constLocalSystem_comp_localSystemEval (X : SSet.{0}) (C : QCat.{0}) (x : X _⦋0⦌) :
    constLocalSystem X C ≫ localSystemEval X C x = 𝟙 C := by
  apply ObjectProperty.hom_ext
  change curry (snd X C.obj) ≫ evalAt C.obj x = 𝟙 _
  rw [curry_comp_evalAt, lift_snd]

theorem localSystemEval_comp_constLocalSystem_of_isTerminal {T : SSet.{0}}
    (hT : IsTerminal T) (C : QCat.{0}) (v : T _⦋0⦌) :
    localSystemEval T C v ≫ constLocalSystem T C = 𝟙 _ := by
  apply ObjectProperty.hom_ext
  change (lift (const v) (𝟙 _) ≫ (ihom.ev T).app C.obj) ≫ curry (snd T C.obj) = 𝟙 _
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_curry, uncurry_id_eq_ev]
  erw [whiskerLeft_snd]
  rw [comp_lift_assoc, comp_const, Category.comp_id]
  conv_rhs => rw [← Category.id_comp ((ihom.ev T).app C.obj)]
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · exact hT.hom_ext _ _
  · rw [lift_snd]; exact (Category.id_comp _).symm

theorem isLocalSystemPullback_constLocalSystem (X : SSet.{0}) (C : QCat.{0}) :
    IsLocalSystemPullback (toUnit X) (constLocalSystem X C) :=
  ⟨constLocalSystem (𝟙_ SSet.{0}) C,
    localSystemEval (𝟙_ SSet.{0}) C (SSet.yonedaEquiv (isTerminalTensorUnit.from Δ[0])),
    constLocalSystem_comp_localSystemEval _ C _,
    localSystemEval_comp_constLocalSystem_of_isTerminal isTerminalTensorUnit C _,
    by
      apply ObjectProperty.hom_ext
      change curry (snd (𝟙_ SSet.{0}) C.obj) ≫ (pre (toUnit X)).app C.obj = curry (snd X C.obj)
      rw [curry_pre_app, whiskerRight_snd]⟩

theorem isLocalSystemPullback_localSystemPullback {Y Z : SSet.{0}}
    (f : Y ⟶ Z) (C : QCat.{0}) : IsLocalSystemPullback f (localSystemPullback f C) :=
  ⟨𝟙 _, 𝟙 _, Category.id_comp _, Category.id_comp _, Category.id_comp _⟩

/-- Helper (the degenerate Tate canonical map): for a trivial group `G` and a pointed
subterminal (zero) ∞-category `C`, every edge `can` of `Fun(C^{BG}, C)` is a canonical map
`C^*(BG; -) ⟶ (-)^{tG}`, for every choice `H` of `C_*(BG; -)`, `C^*(BG; -)`. -/
theorem zIsTateCanMap {G : Type} [Group G] [Subsingleton G] [Finite G] {C : QCat.{0}}
    (hC : Subterminal C.obj) (pt : Δ[0] ⟶ C.obj)
    (H : LocalSystemHomology (nerve (SingleObj G)) C)
    (can : ((ihom (localSystems (nerve (SingleObj G)) C).obj).obj C.obj) _⦋1⦌) :
    IsTateCanonicalMap H can := by
  have hCt := isTerminalOfSubterminal hC pt
  have hpt (Y : SSet.{0}) : IsTerminal (localSystems Y C).obj := isTerminalLocalSystems Y hCt
  have hB := isTerminalNerve G
  have hN : H.homology = H.cohomology := hom_eq_of_isTerminal hCt _ _
  have : IsIso (toUnit (nerve (SingleObj G))) := isIso_of_isTerminal' hB isTerminalTensorUnit _
  have : IsIso (pathFibration (nerve (SingleObj G))) :=
    isIso_of_isTerminal' (isTerminalIhom' _ hB) (isTerminalTensor' hB hB) _
  have : IsIso (terminal.from (𝟙_ SSet.{0})) :=
    isIso_of_isTerminal' isTerminalTensorUnit terminalIsTerminal _
  have hF : Subterminal ((ihom (localSystems (nerve (SingleObj G)) C).obj).obj C.obj) :=
    sub_ihom hC
  let pF : Δ[0] ⟶ (ihom (localSystems (nerve (SingleObj G)) C).obj).obj C.obj := ptIhom pt
  refine ⟨inferInstance, isStableCategory_of_subterminal hC pt,
    zPushforward C hCt _, eqToIso (hom_eq_of_isTerminal (hpt _) _ _),
    eqToHom (hom_eq_of_isTerminal (hpt _) _ _), zPushforward C hCt _,
    eqToIso (hom_eq_of_isTerminal (hpt _) _ _), eqToHom hN, fst _ Δ[1] ≫ H.homology.hom,
    .contractible _ _ _ _ _ (isLocalSystemPullback_localSystemPullback _ _)
      (MorphismProperty.rlp_of_isIso _ _)
      (@Subsingleton.elim _ (subsingleton_twoCell_of_isTerminal (hpt _) _ _) _ _),
    (congrArg (IsHomotopyClassOf _) ((hpt _).hom_ext _ _)).mpr (isHomotopyClassOf_eqToHom _),
    ⟨inferInstance, MorphismProperty.rlp_of_isIso _ _,
      isLocalSystemPullback_constLocalSystem _ _, ⟨isLimitPullbackConeFstSnd _⟩,
      @Subsingleton.elim _ (subsingleton_twoCell_of_isTerminal (hpt _) _ _) _ _⟩,
    @Subsingleton.elim _ (subsingleton_twoCell_of_isTerminal (hpt _) _ _) _ _,
    isHomotopyClassOf_eqToHom hN, by rw [lift_fst_assoc]; exact Category.id_comp _,
    by rw [lift_fst_assoc, Category.id_comp, hN], simplex_eq' hF _ _, SSet.yonedaEquiv pF,
    Edge.mk (ptSimplex pF 1) (simplex_eq' hF _ _) (simplex_eq' hF _ _),
    Edge.mk (ptSimplex pF 1) (simplex_eq' hF _ _) (simplex_eq' hF _ _),
    Edge.mk (ptSimplex pF 1) (simplex_eq' hF _ _) (simplex_eq' hF _ _),
    Edge.CompStruct.mk (ptSimplex pF 2) (simplex_eq' hF _ _) (simplex_eq' hF _ _)
      (simplex_eq' hF _ _),
    Edge.CompStruct.mk (ptSimplex pF 2) (simplex_eq' hF _ _) (simplex_eq' hF _ _)
      (simplex_eq' hF _ _),
    isZeroVertex_of_subterminal hF pF _, isPushoutSquare_of_subterminal hF pF _ _⟩

/-- The free action of the trivial group on a point, with one orbit. -/
def trivialOrbit : FreeOrbitPresentation PUnit.{1} 1 1 where
  act := 1
  free g _ _ := Subsingleton.elim g 1
  orbit := id
  orbit_surjective := Function.surjective_id
  orbit_eq_iff _ _ := ⟨fun _ => ⟨1, Subsingleton.elim _ _⟩, fun _ => Subsingleton.elim _ _⟩

/-- The empty simplicial set. -/
def emptyS : SSet.{0} := (Functor.const SimplexCategoryᵒᵖ).obj PEmpty

/-- Maps out of a simplicial set with a map to `∅` agree. -/
theorem hom_ext_of_toEmpty {X Y : SSet.{0}} (e : X ⟶ emptyS) (f g : X ⟶ Y) : f = g := by
  ext n x
  exact PEmpty.elim (e.app n x)

/-- The tensor power of the empty family over the unit `𝟙 : N(Fin∗) ⟶ N(Fin∗)`, at the
free `1`-set `∗` (every condition is on maps out of `BG × ∅`). -/
def emptyTensor : EquivariantTensorProduct (𝟙 finPointedNerve.{0}) trivialOrbit.act
    (fun _ => stdSimplex.isTerminalObj₀.from emptyS ≫ underlyingPoint) where
  tuple := fst _ _ ≫ permNerveMap trivialOrbit.act
  tensor := stdSimplex.isTerminalObj₀.from _ ≫ underlyingPoint
  invariant _ _ := rfl
  tuple_proj := Category.comp_id _
  tuple_equiv _ a := PEmpty.elim a
  componentTransport i := snd _ _ ≫ SSet.yonedaEquiv.symm (finStarEdge (FinPointed.proj 1 i))
  componentTransport_spec _ := ⟨hom_ext_of_toEmpty (𝟙 _) _ _, hom_ext_of_toEmpty (𝟙 _) _ _,
    hom_ext_of_toEmpty (fst _ _) _ _, fun a => PEmpty.elim a⟩
  foldTransport := snd _ _ ≫ SSet.yonedaEquiv.symm (finStarEdge (FinPointed.fold 1))
  foldTransport_spec := ⟨hom_ext_of_toEmpty (snd _ _) _ _, hom_ext_of_toEmpty (snd _ _) _ _,
    fun b => PEmpty.elim ((snd (nerve (SingleObj PUnit.{1})) emptyS).app _ b)⟩

/-- DEGENERATE witness (the trivial group, the empty family, the zero ∞-category): `I` at the
free `1`-set `S = ∗` (one orbit), for the empty family over the zero symmetric monoidal
∞-category `𝟙 N(Fin∗)`. Not a model: `G = 1`, `A = ∅` and `C = 0`. -/
def degOrbitTensor :
    OrbitTensorProduct (𝟙 finPointedNerve.{0}) PUnit.{1} (m := 1) (A := emptyS)
      (fun _ => stdSimplex.isTerminalObj₀.from _ ≫ underlyingPoint) :=
  { emptyTensor with
    symmetricMonoidal := SymmetricMonoidalBasicSanity.isSymmetricMonoidal_id
    tuple_trivial := hom_ext_of_toEmpty (snd _ _) _ _ }

/-- DEGENERATE witness (the trivial group, the empty family, the zero ∞-category): `T̃` at
the free `1`-set `S = ∗`, for the empty family `x : ∅ ⟶ C` over the zero stable ∞-category
`C` underlying `𝟙 N(Fin∗)`, with the unique Tate canonical map. Not a model: `G = 1`, `A = ∅`
and `C = 0`. -/
def degOrbitTate :
    OrbitTateConstruction (𝟙 finPointedNerve.{0}) trivialOrbit
      (zHomology _ (underlyingQCat (𝟙 finPointedNerve.{0})) isTerminalUnderlyingId)
      (A := emptyS) (fun _ => stdSimplex.isTerminalObj₀.from _ ≫ underlyingPoint) where
  stablySymmetricMonoidal := SymmetricMonoidalBasicSanity.isStablySymmetricMonoidal_id
  power := emptyTensor
  can := ptSimplex (ptIhom underlyingPoint) 1
  isCan := zIsTateCanMap subterminal_underlying_id underlyingPoint _ _

end Degenerate

end SSet.TateDiagonalSanity
