import Canon.AlgebraicTopology.Spectrum.ModuleSpectrum.Connective
import Mathlib.CategoryTheory.Monoidal.Preadditive

universe w w' v u

open CategoryTheory MonoidalCategory Limits Simplicial MonoidalClosed CartesianMonoidalCategory
  Opposite

namespace CategoryTheory.MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [HasShift C ℤ]

/-- Suspension shifts homotopy groups: `π_n (X[a]) ≃ π_m X` when `m + a = n`. -/
theorem nonempty_homotopyGroup_shift_equiv (X : C) (a m n : ℤ) (h : m + a = n) :
    Nonempty (homotopyGroup (X⟦a⟧) n ≃ homotopyGroup X m) :=
  ⟨(Iso.homCongr ((shiftFunctorAdd' C m a n h).app (𝟙_ C)) (Iso.refl _)).trans
    (Functor.FullyFaithful.ofFullyFaithful (shiftFunctor C a)).homEquiv.symm⟩

/-- The unit of `π_* R` is nonzero whenever the unit `S → R` of `R` is nonzero. -/
theorem homotopyOne_ne_zero [Preadditive C] (R : C) [MonObj R]
    (h : (MonObj.one : 𝟙_ C ⟶ R) ≠ 0) : homotopyOne R ≠ 0 := by
  intro h0
  apply h
  rw [← cancel_epi ((shiftFunctorZero C ℤ).hom.app (𝟙_ C)), Limits.comp_zero]
  exact h0

/-- The multiplication of `π_* R` is additive in the left variable (bilinearity). -/
theorem homotopyMul_add_left [Preadditive C] [MonoidalPreadditive C]
    [∀ X : C, (tensorLeft X).CommShift ℤ] (R : C) [MonObj R] {n m : ℤ}
    (f f' : homotopyGroup R n) (g : homotopyGroup R m) :
    homotopyMul (f + f') g = homotopyMul f g + homotopyMul f' g := by
  simp only [homotopyMul, MonoidalPreadditive.add_tensor, Preadditive.add_comp,
    Preadditive.comp_add]

section DegreeZero

variable [∀ X : C, (tensorLeft X).CommShift ℤ]

/-- In degree `0`, `S[0] ⊗ S[0] ≅ S[0]` is `S[0] ⊗ S[0] ≅ S[0] ⊗ S ≅ S[0]`. -/
private lemma sphereTensorIso_zero_hom :
    (sphereTensorIso (C := C) 0 0).hom =
      ((𝟙_ C)⟦(0 : ℤ)⟧ ◁ (shiftFunctorZero C ℤ).hom.app (𝟙_ C)) ≫ (ρ_ _).hom := by
  simp only [sphereTensorIso, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Iso.symm_hom,
    Functor.commShiftIso_zero, Functor.CommShift.isoZero_hom_app, Iso.app_inv, Category.assoc]
  rw [shiftFunctorAdd_add_zero_inv_app]
  erw [(shiftFunctorZero C ℤ).hom.naturality_assoc, Iso.inv_hom_id_app_assoc]
  rw [Functor.id_map, eqToHom_refl, Category.comp_id]
  rfl

private lemma sphereTensorIso_zero_inv :
    (sphereTensorIso (C := C) 0 0).inv =
      (ρ_ _).inv ≫ ((𝟙_ C)⟦(0 : ℤ)⟧ ◁ (shiftFunctorZero C ℤ).inv.app (𝟙_ C)) := by
  apply Iso.inv_ext
  rw [sphereTensorIso_zero_hom]
  simp

/-- Along `S ≅ S[0]`, the product of `π_0 R` is the product of `Hom(S, R)`. -/
private lemma homotopyMul_zero {R : C} [MonObj R] (f g : homotopyGroup R 0) :
    (shiftFunctorZero C ℤ).inv.app (𝟙_ C) ≫ homotopyMul f g =
      (λ_ (𝟙_ C)).inv ≫ (((shiftFunctorZero C ℤ).inv.app (𝟙_ C) ≫ f) ⊗ₘ
        ((shiftFunctorZero C ℤ).inv.app (𝟙_ C) ≫ g)) ≫ MonObj.mul := by
  rw [homotopyMul, sphereTensorIso_zero_inv, unitors_inv_equal, Category.assoc,
    rightUnitor_inv_naturality_assoc, ← tensorHom_comp_tensorHom_assoc,
    tensorHom_def ((shiftFunctorZero C ℤ).inv.app (𝟙_ C)), Category.assoc]
  rfl

omit [∀ X : C, (tensorLeft X).CommShift ℤ] in
private lemma homotopyOne_zero (R : C) [MonObj R] :
    (shiftFunctorZero C ℤ).inv.app (𝟙_ C) ≫ homotopyOne R = MonObj.one := by
  simp [homotopyOne]

/-- Test (`π_0 R` is an associative ring): the product of `π_0 R` is associative. -/
theorem homotopyMul_assoc_zero {R : C} [MonObj R] (f g h : homotopyGroup R 0) :
    homotopyMul (homotopyMul f g) h = homotopyMul f (homotopyMul g h) := by
  apply (cancel_epi ((shiftFunctorZero C ℤ).inv.app (𝟙_ C))).1
  erw [homotopyMul_zero, homotopyMul_zero, homotopyMul_zero, homotopyMul_zero]
  generalize (shiftFunctorZero C ℤ).inv.app (𝟙_ C) ≫ f = a
  generalize (shiftFunctorZero C ℤ).inv.app (𝟙_ C) ≫ g = b
  generalize (shiftFunctorZero C ℤ).inv.app (𝟙_ C) ≫ h = c
  have key : (λ_ (𝟙_ C)).inv ≫ ((λ_ (𝟙_ C)).inv ▷ 𝟙_ C) ≫ (α_ _ _ _).hom =
      (λ_ (𝟙_ C)).inv ≫ (𝟙_ C ◁ (λ_ (𝟙_ C)).inv) := by
    monoidal_coherence
  have h1 : ((λ_ (𝟙_ C)).inv ≫ (a ⊗ₘ b) ≫ MonObj.mul) ⊗ₘ c =
      ((λ_ (𝟙_ C)).inv ⊗ₘ 𝟙 _) ≫ ((a ⊗ₘ b) ⊗ₘ c) ≫ (MonObj.mul ⊗ₘ 𝟙 R) := by
    simp only [tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]
  have h2 : a ⊗ₘ ((λ_ (𝟙_ C)).inv ≫ (b ⊗ₘ c) ≫ MonObj.mul) =
      (𝟙 _ ⊗ₘ (λ_ (𝟙_ C)).inv) ≫ (a ⊗ₘ (b ⊗ₘ c)) ≫ (𝟙 R ⊗ₘ MonObj.mul) := by
    simp only [tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]
  rw [h1, h2]
  simp only [Category.assoc, tensorHom_id, id_tensorHom, MonObj.mul_assoc,
    associator_naturality_assoc]
  exact (reassoc_of% key) _

/-- Test (`π_0 R` is a unital ring): `1 · f = f` in `π_0 R`. -/
theorem homotopyMul_one_left_zero {R : C} [MonObj R] (f : homotopyGroup R 0) :
    homotopyMul (homotopyOne R) f = f := by
  apply (cancel_epi ((shiftFunctorZero C ℤ).inv.app (𝟙_ C))).1
  erw [homotopyMul_zero, homotopyOne_zero, MonObj.one_mul_hom, Iso.inv_hom_id_assoc]

/-- Test (`π_0 R` is a unital ring): `f · 1 = f` in `π_0 R`. -/
theorem homotopyMul_one_right_zero {R : C} [MonObj R] (f : homotopyGroup R 0) :
    homotopyMul f (homotopyOne R) = f := by
  apply (cancel_epi ((shiftFunctorZero C ℤ).inv.app (𝟙_ C))).1
  erw [homotopyMul_zero, homotopyOne_zero, MonObj.mul_one_hom, unitors_inv_equal,
    Iso.inv_hom_id_assoc]

end DegreeZero

/-- `X` is connective iff its suspension `X[1]` has `π_n (X[1]) ≃ 0` for all `n ≤ 0`. -/
theorem connective_iff_shift_one (X : C) :
    connective C X ↔ ∀ n : ℤ, n ≤ 0 → Subsingleton (homotopyGroup (X⟦(1 : ℤ)⟧) n) := by
  unfold connective
  constructor
  · intro hX n hn
    obtain ⟨e⟩ := nonempty_homotopyGroup_shift_equiv X 1 (n - 1) n (by omega)
    have := hX (n - 1) (by omega)
    exact e.subsingleton
  · intro h n hn
    obtain ⟨e⟩ := nonempty_homotopyGroup_shift_equiv X 1 n (n + 1) rfl
    have := h (n + 1) (by omega)
    exact e.symm.subsingleton

/-- Non-instance: if `π_0 X ≠ 0` then the desuspension `X[-1]` is not connective. -/
theorem not_connective_shift_neg_one {X : C} (hX : Nontrivial (homotopyGroup X 0)) :
    ¬ connective C (X⟦(-1 : ℤ)⟧) := by
  intro h
  obtain ⟨e⟩ := nonempty_homotopyGroup_shift_equiv X (-1) 0 (-1) (by norm_num)
  have := h (-1) (by norm_num)
  exact not_subsingleton _ e.symm.subsingleton

/-- The zero spectrum is both connective and coconnective. -/
theorem connective_and_coconnective_of_isZero {X : C} (hX : IsZero X) :
    connective C X ∧ coconnective C X :=
  ⟨fun _ _ => ⟨fun f g => hX.eq_of_tgt f g⟩, fun _ _ => ⟨fun f g => hX.eq_of_tgt f g⟩⟩

/-- `X` is coconnective iff its desuspension `X[-1]` has `π_n (X[-1]) ≃ 0` for all `n ≥ 0`. -/
theorem coconnective_iff_shift_neg_one (X : C) :
    coconnective C X ↔ ∀ n : ℤ, 0 ≤ n → Subsingleton (homotopyGroup (X⟦(-1 : ℤ)⟧) n) := by
  unfold coconnective
  constructor
  · intro hX n hn
    obtain ⟨e⟩ := nonempty_homotopyGroup_shift_equiv X (-1) (n + 1) n (by omega)
    have := hX (n + 1) (by omega)
    exact e.subsingleton
  · intro h n hn
    obtain ⟨e⟩ := nonempty_homotopyGroup_shift_equiv X (-1) n (n - 1) (by omega)
    have := h (n - 1) (by omega)
    exact e.symm.subsingleton

variable {A : Type w} [Category.{w'} A]

/-- Degenerate: an `E_k`-ring with zero underlying spectrum (the zero ring) is connective. -/
theorem connectiveRings_of_isZero (U : A ⥤ C) {R : A} (hR : IsZero (U.obj R)) :
    connectiveRings U R :=
  (connective_and_coconnective_of_isZero hR).1

/-- Non-instance: an `E_k`-ring with `π_{-1} R ≠ 0` is not connective. -/
theorem not_connectiveRings_of_nontrivial (U : A ⥤ C) {R : A}
    (hR : Nontrivial (homotopyGroup (U.obj R) (-1))) : ¬ connectiveRings U R :=
  fun h => not_subsingleton _ (h (-1) (by norm_num))

/-- If `R` is a connective ring, then `R` regarded as a left module over itself (a module
`M` whose underlying spectrum is that of `R`) is connective. -/
theorem connectiveModules_of_connectiveRings {B : Type w} [Category.{w'} B] (UA : A ⥤ C)
    (UB : B ⥤ C) {R : A} {M : B} (e : UB.obj M ≅ UA.obj R) (hR : connectiveRings UA R) :
    connectiveModules UB M :=
  fun n hn => have := hR n hn; (Iso.homCongr (Iso.refl _) e).subsingleton

/-- Non-instance: a left module with `π_{-1} M ≠ 0` is not connective. -/
theorem not_connectiveModules_of_nontrivial (U : A ⥤ C) {M : A}
    (hM : Nontrivial (homotopyGroup (U.obj M) (-1))) : ¬ connectiveModules U M :=
  fun h => not_subsingleton _ (h (-1) (by norm_num))

/-- Degenerate: a module with zero underlying spectrum lies in `LMod^{≥0}_R` and `LMod^{≤0}_R`. -/
theorem connectiveModules_and_coconnectiveModules_of_isZero (U : A ⥤ C) {M : A}
    (hM : IsZero (U.obj M)) : connectiveModules U M ∧ coconnectiveModules U M :=
  connective_and_coconnective_of_isZero hM

/-- Non-instance: a left module with `π_1 M ≠ 0` is not in `LMod^{≤0}_R`. -/
theorem not_coconnectiveModules_of_nontrivial (U : A ⥤ C) {M : A}
    (hM : Nontrivial (homotopyGroup (U.obj M) 1)) : ¬ coconnectiveModules U M :=
  fun h => not_subsingleton _ (h 1 (by norm_num))

end CategoryTheory.MonoidalCategory

namespace SSet

variable {D Ek RM : SSet.{u}}

private lemma const_app_zero {X Y : SSet.{u}} (y : Y _⦋0⦌) (x : X _⦋0⦌) :
    (const y : X ⟶ Y).app _ x = y := by
  change Y.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op y = y
  rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _), op_id, Functor.map_id_apply]

private lemma of_mem_largestWith {X : SSet.{u}} {n : ℕ} {R : X _⦋n⦌ → Prop} {x : X _⦋n⦌}
    (hx : x ∈ (Subcomplex.largestWith X n R).obj (op ⦋n⦌)) : R x := by
  simp only [Subcomplex.largestWith, Subfunctor.sSup_obj, Set.sSup_eq_sUnion,
    Set.mem_sUnion] at hx
  obtain ⟨_, ⟨B, hB, rfl⟩, hxB⟩ := hx
  exact hB x hxB

private lemma mem_largestWith_zero {X : SSet.{u}} {R : X _⦋0⦌ → Prop} {x : X _⦋0⦌} (hx : R x) :
    x ∈ (Subcomplex.largestWith X 0 R).obj (op ⦋0⦌) := by
  have hle : Subcomplex.ofSimplex x ≤ Subcomplex.largestWith X 0 R := by
    refine le_sSup fun s hs => ?_
    rw [Subcomplex.mem_ofSimplex_obj_iff] at hs
    obtain ⟨g, rfl⟩ := hs
    obtain rfl : g = 𝟙 _ := Subsingleton.elim _ _
    simp only [op_id, Functor.map_id_apply]
    exact hx
  exact hle _ (Subcomplex.mem_ofSimplex_obj x)

/-- A vertex of a fibre lies over the base point. -/
private lemma fiber_vertex_over {X Y : SSet.{u}} (g : X ⟶ Y) (y : Y _⦋0⦌) (a : (fiber g y) _⦋0⦌) :
    g.app _ ((pullback.fst g (const (X := Δ[0]) y)).app _ a) = y := by
  have h := congrArg (fun φ => φ.app (op ⦋0⦌) a) (pullback.condition (f := g) (g := const y))
  simpa only [NatTrans.comp_app, types_comp_apply, const_app_zero] using h

/-- A vertex of a fibre is determined by its image in the total space. -/
private lemma fiber_vertex_ext {X Y : SSet.{u}} {g : X ⟶ Y} {y : Y _⦋0⦌} {a b : (fiber g y) _⦋0⦌}
    (h : (pullback.fst g (const (X := Δ[0]) y)).app _ a = (pullback.fst g (const y)).app _ b) :
    a = b := by
  apply yonedaEquiv.symm.injective
  apply pullback.hom_ext
  · rw [yonedaEquiv_symm_comp, yonedaEquiv_symm_comp, h]
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- A vertex of `Fun_S(A, C)` names a functor over `S`. -/
private lemma toHom_comp' {A S C : SSet.{u}} {f : A ⟶ S} {q : C ⟶ S}
    (v : (relativeFunctorSpace f q) _⦋0⦌) : relativeFunctorSpace.toHom v ≫ q = f := by
  have hc := congrArg (fun φ => yonedaEquiv.symm v ≫ φ) (pullback.condition
    (f := (ihom A).map q) (g := const (X := Δ[0]) (yonedaEquiv (curry (fst A Δ[0] ≫ f)))))
  simp only [← Category.assoc, SSet.yonedaEquiv_symm_comp, comp_const] at hc
  rw [relativeFunctorSpace.toHom, homOfVertex, Category.assoc, ← uncurry_natural_right,
    SSet.yonedaEquiv_symm_comp, hc, ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply,
    uncurry_curry, lift_fst_assoc, Category.id_comp]

/-- Over `𝟙 S`, every vertex of `Fun_S(A, S)` is the point `f`. -/
private lemma relativeFunctorSpace_id_vertex {A S : SSet.{u}} {f : A ⟶ S}
    (v : (relativeFunctorSpace f (𝟙 S)) _⦋0⦌) :
    (pullback.fst ((ihom A).map (𝟙 S)) (const (X := Δ[0]) _)).app _ v =
      yonedaEquiv (curry (fst A Δ[0] ≫ f)) := by
  have h := fiber_vertex_over _ _ v
  have hid : ∀ x, ((ihom A).map (𝟙 S)).app (op ⦋0⦌) x = x := fun x => by
    rw [CategoryTheory.Functor.map_id]
    rfl
  rwa [hid] at h

/-- Restriction `Fun(K, C) → Fun(L, C)` along `i : L ⟶ K` on the named functors. -/
private lemma homOfVertex_pre_app {K L C : SSet.{u}} (i : L ⟶ K) (G : ((ihom K).obj C) _⦋0⦌) :
    homOfVertex (((pre i).app C).app _ G) = i ≫ homOfVertex G := by
  rw [homOfVertex, homOfVertex, ← yonedaEquiv_symm_comp, uncurry_pre_app, ← Category.assoc,
    lift_whiskerRight, Category.id_comp, ← Category.assoc, comp_lift, Category.comp_id]
  congr 2

/-- The functor named by the point `curry (fst ≫ g)` is `g`. -/
private lemma homOfVertex_curry {K C : SSet.{u}} (g : K ⟶ C) :
    homOfVertex (yonedaEquiv (curry (fst K Δ[0] ≫ g))) = g := by
  rw [homOfVertex, Equiv.symm_apply_apply, uncurry_curry, lift_fst_assoc, Category.id_comp]

/-- Every object of `RMod_R(C)` restricts along `Assoc^⊗ ⟶ RM^⊗` to the restriction of `R`. -/
theorem rmodOverAlgebra_restrict (f : RM ⟶ Ek) (i : assNerve.{u} ⟶ RM) (q : D ⟶ Ek)
    (pEk : Ek ⟶ finPointedNerve.{u})
    (R : (edgePreservingFunctors (𝟙 Ek) q (IsInertOver pEk) (IsInertOver (q ≫ pEk)) :
      SSet.{u}) _⦋0⦌) (M : (rmodOverAlgebra f i q pEk R) _⦋0⦌) :
    ((pre i).app D).app _ ((pullback.fst ((ihom RM).map q) _).app _
      ((pullback.fst _ (const (X := Δ[0]) _)).app _ M :
        (edgePreservingFunctors f q (IsInertOver (f ≫ pEk)) (IsInertOver (q ≫ pEk)) :
          SSet.{u}) _⦋0⦌).1) =
      yonedaEquiv (curry (fst assNerve.{u} Δ[0] ≫ i ≫ f ≫
        relativeFunctorSpace.toHom R.1)) :=
by
  change ((pullback.fst _ (const (X := Δ[0]) _) : rmodOverAlgebra f i q pEk R ⟶ _) ≫
    (edgePreservingFunctors f q (IsInertOver (f ≫ pEk)) (IsInertOver (q ≫ pEk))).ι ≫
      pullback.fst ((ihom RM).map q) _ ≫ (pre i).app D).app _ M = _
  rw [pullback.condition, comp_const, const_app_zero]

/-- Every object of `RMod_R(C)` carries inert edges of `RM^⊗` to inert edges of `C^⊗`. -/
theorem rmodOverAlgebra_isInert (f : RM ⟶ Ek) (i : assNerve.{u} ⟶ RM) (q : D ⟶ Ek)
    (pEk : Ek ⟶ finPointedNerve.{u})
    (R : (edgePreservingFunctors (𝟙 Ek) q (IsInertOver pEk) (IsInertOver (q ≫ pEk)) :
      SSet.{u}) _⦋0⦌) (M : (rmodOverAlgebra f i q pEk R) _⦋0⦌) (e : RM _⦋1⦌)
    (he : IsInertOver (f ≫ pEk) e) :
    IsInertOver (q ≫ pEk)
      ((relativeFunctorSpace.toHom (f := f) (q := q)
        ((pullback.fst _ (const (X := Δ[0]) _)).app _ M :
        (edgePreservingFunctors f q (IsInertOver (f ≫ pEk)) (IsInertOver (q ≫ pEk)) :
          SSet.{u}) _⦋0⦌).1).app _ e) :=
  of_mem_largestWith ((pullback.fst _ (const (X := Δ[0]) _)).app _ M :
    (edgePreservingFunctors f q (IsInertOver (f ≫ pEk)) (IsInertOver (q ≫ pEk)) :
      SSet.{u}) _⦋0⦌).2 e he

/-- Degenerate case: for `D = E_k`, `q = 𝟙` and an `f` preserving inert edges, `RMod_R(C)` has
exactly one vertex, whose functor is `f` (`R` is then necessarily the identity section). -/
theorem rmodOverAlgebra_id_unique (f : RM ⟶ Ek) (i : assNerve.{u} ⟶ RM)
    (pEk : Ek ⟶ finPointedNerve.{u})
    (hf : ∀ e, IsInertOver (f ≫ pEk) e → IsInertOver pEk (f.app _ e))
    (R : (edgePreservingFunctors (𝟙 Ek) (𝟙 Ek) (IsInertOver pEk) (IsInertOver (𝟙 Ek ≫ pEk)) :
      SSet.{u}) _⦋0⦌) :
    Nonempty ((rmodOverAlgebra f i (𝟙 Ek) pEk R) _⦋0⦌) ∧
      Subsingleton ((rmodOverAlgebra f i (𝟙 Ek) pEk R) _⦋0⦌) ∧
      ∀ M : (rmodOverAlgebra f i (𝟙 Ek) pEk R) _⦋0⦌,
        relativeFunctorSpace.toHom ((pullback.fst _ (const (X := Δ[0]) _)).app _ M :
          (edgePreservingFunctors f (𝟙 Ek) (IsInertOver (f ≫ pEk))
            (IsInertOver (𝟙 Ek ≫ pEk)) : SSet.{u}) _⦋0⦌).1 = f := by
  have htoHom : ∀ {A : SSet.{u}} {g : A ⟶ Ek} (v : (relativeFunctorSpace g (𝟙 Ek)) _⦋0⦌),
      relativeFunctorSpace.toHom v = g := fun v => by
    simpa only [Category.comp_id] using toHom_comp' v
  refine ⟨?_, ⟨fun M M' => ?_⟩, fun M => htoHom _⟩
  · let v₀ : (relativeFunctorSpace f (𝟙 Ek)) _⦋0⦌ :=
      yonedaEquiv (pullback.lift (const (yonedaEquiv (curry (fst RM Δ[0] ≫ f)))) (𝟙 Δ[0])
        (by rw [CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp]))
    let w : (edgePreservingFunctors f (𝟙 Ek) (IsInertOver (f ≫ pEk))
        (IsInertOver (𝟙 Ek ≫ pEk)) : SSet.{u}) _⦋0⦌ :=
      ⟨v₀, mem_largestWith_zero fun e he => by
        rw [htoHom, Category.id_comp]
        exact hf e he⟩
    have hpt : ((pre i).app Ek).app _ ((pullback.fst _ (const (X := Δ[0]) _)).app _ v₀) =
        yonedaEquiv (curry (fst assNerve.{u} Δ[0] ≫ i ≫ f ≫
          relativeFunctorSpace.toHom R.1)) := by
      rw [relativeFunctorSpace_id_vertex, htoHom, Category.comp_id, ← yonedaEquiv_comp,
        curry_pre_app, whiskerRight_fst_assoc]
    refine ⟨yonedaEquiv (pullback.lift (const w) (𝟙 Δ[0]) ?_)⟩
    rw [← yonedaEquiv_symm_zero w, yonedaEquiv_symm_comp, yonedaEquiv_symm_zero]
    exact (congrArg const hpt).trans (Category.id_comp _).symm
  · apply fiber_vertex_ext
    apply Subtype.ext
    apply fiber_vertex_ext
    rw [relativeFunctorSpace_id_vertex, relativeFunctorSpace_id_vertex]

/-- Non-instance: an `RM`-algebra `A ∈ Alg_{RM/E_k}(C)` whose restriction along
`i : Assoc^⊗ ⟶ RM^⊗` differs from that of `R` is not the image of any object of `RMod_R(C)`. -/
theorem not_mem_rmodOverAlgebra_of_restrict_ne (f : RM ⟶ Ek) (i : assNerve.{u} ⟶ RM)
    (q : D ⟶ Ek) (pEk : Ek ⟶ finPointedNerve.{u})
    (R : (edgePreservingFunctors (𝟙 Ek) q (IsInertOver pEk) (IsInertOver (q ≫ pEk)) :
      SSet.{u}) _⦋0⦌)
    (A : (edgePreservingFunctors f q (IsInertOver (f ≫ pEk)) (IsInertOver (q ≫ pEk)) :
      SSet.{u}) _⦋0⦌)
    (hA : i ≫ relativeFunctorSpace.toHom A.1 ≠ i ≫ f ≫ relativeFunctorSpace.toHom R.1)
    (M : (rmodOverAlgebra f i q pEk R) _⦋0⦌) :
    (pullback.fst _ (const (X := Δ[0]) _)).app _ M ≠ A := by
  intro hM
  apply hA
  have h := congrArg homOfVertex (rmodOverAlgebra_restrict f i q pEk R M)
  rw [homOfVertex_pre_app, homOfVertex_curry, hM] at h
  exact h

end SSet
