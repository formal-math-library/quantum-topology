import Canon.AlgebraicTopology.Quasicategory.Algebra.AInfinity

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory MonoidalClosed
  CartesianMonoidalCategory SemiSimplexCategory

noncomputable section

namespace SSet.AInfinitySanity

/-- `const y` evaluated at a vertex is `y`. -/
private lemma const_app_zero {X Y : SSet.{u}} (y : Y _⦋0⦌) (x : X _⦋0⦌) :
    (const y : X ⟶ Y).app _ x = y := by
  change Y.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op y = y
  rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _), op_id, Functor.map_id_apply]

/-- A vertex of `Fun_S(A, C)` names a functor over `S`. -/
private lemma toHom_comp' {A S C : SSet.{u}} {f : A ⟶ S} {q : C ⟶ S}
    (v : (relativeFunctorSpace f q) _⦋0⦌) : relativeFunctorSpace.toHom v ≫ q = f := by
  have hc := congrArg (fun φ => yonedaEquiv.symm v ≫ φ) (pullback.condition
    (f := (ihom A).map q) (g := const (X := Δ[0]) (yonedaEquiv (curry (fst A Δ[0] ≫ f)))))
  simp only [← Category.assoc, SSet.yonedaEquiv_symm_comp, comp_const] at hc
  rw [relativeFunctorSpace.toHom, homOfVertex, Category.assoc, ← uncurry_natural_right,
    SSet.yonedaEquiv_symm_comp, hc, ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply,
    uncurry_curry, lift_fst_assoc, Category.id_comp]

/-- Evaluation `Fun_S(A, C) → C_{f(a)}` sends `F` to `F(a)`. -/
private lemma eval_apply {A S C : SSet.{u}} (f : A ⟶ S) (q : C ⟶ S)
    (a : A _⦋0⦌) (v : (relativeFunctorSpace f q) _⦋0⦌) :
    (pullback.fst q (const (X := Δ[0]) (f.app _ a))).app _
      ((relativeFunctorSpace.eval f q a).app _ v) = (relativeFunctorSpace.toHom v).app _ a := by
  have ht : const (X := Δ[0]) a ≫ stdSimplex.isTerminalObj₀.from A = 𝟙 _ :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  have h4 : yonedaEquiv.symm ((pullback.fst q (const (X := Δ[0]) (f.app _ a))).app _
      ((relativeFunctorSpace.eval f q a).app _ v)) = lift (const a) (yonedaEquiv.symm
        ((pullback.fst _ _ : relativeFunctorSpace f q ⟶ _).app _ v)) ≫ (ihom.ev A).app C := by
    rw [← yonedaEquiv_symm_comp ((relativeFunctorSpace.eval f q a).app _ v)
        (pullback.fst q (const (X := Δ[0]) (f.app _ a))),
      ← yonedaEquiv_symm_comp v (relativeFunctorSpace.eval f q a), Category.assoc,
      relativeFunctorSpace.eval, pullback.lift_fst, ← Category.assoc,
      yonedaEquiv_symm_comp v (pullback.fst _ _), ← Category.assoc, comp_lift, comp_const,
      Category.comp_id]
  have h3 : yonedaEquiv.symm ((relativeFunctorSpace.toHom v).app _ a) = lift (const a)
      (yonedaEquiv.symm ((pullback.fst _ _ : relativeFunctorSpace f q ⟶ _).app _ v)) ≫
        (ihom.ev A).app C := by
    rw [← yonedaEquiv_symm_comp a (relativeFunctorSpace.toHom v), yonedaEquiv_symm_zero a,
      relativeFunctorSpace.toHom, homOfVertex, uncurry_eq, ← Category.assoc, comp_lift,
      Category.comp_id, ht, ← Category.assoc, lift_whiskerLeft, Category.id_comp]
  exact yonedaEquiv.symm.injective (h4.trans h3.symm)

/-- In a category with (at most) one object and subsingleton hom-sets, every cone is a
limit cone. -/
private def isLimitOfSubsingleton {J A : Type*} [Category J] [Category A] [Subsingleton A]
    [∀ x y : A, Subsingleton (x ⟶ y)] {F : J ⥤ A} (c : Cone F) : IsLimit c where
  lift _ := eqToHom (Subsingleton.elim _ _)
  fac _ _ := Subsingleton.elim _ _
  uniq _ _ _ := Subsingleton.elim _ _

/-- `∂K₂ = ∅` (every chain of `P({1})` lies in `{∅, {1}}`). -/
private lemma isEmpty_boundary_two (k : SimplexCategoryᵒᵖ) :
    IsEmpty ((stasheffAssociahedronBoundary 2 : SSet.{0}).obj k) :=
  ⟨fun x => x.2 rfl rfl fun s _ => by
    have h : ∀ t : Finset (Fin 1), t = ∅ ∨ t = Finset.univ := fun t => by
      rcases Finset.eq_empty_or_nonempty t with h | ⟨a, ha⟩
      · exact Or.inl h
      · exact Or.inr (Finset.eq_univ_of_forall fun b => Subsingleton.elim a b ▸ ha)
    rcases h s with h | h <;> simp [h]⟩

open Classical in
/-- The monotone map `Kₙ → [1]` sending exactly the chains inside `{∅, [n-1]}` (the least
chain) to `0`; it is constant at `1` on `∂Kₙ`. -/
private def minimalIndicator (n : ℕ) :
    PosetThickening.Path (∅ : Finset (Fin (n - 1))) Finset.univ ⥤ Fin 2 :=
  Monotone.functor (f := fun p => if p.I ⊆ {∅, Finset.univ} then 0 else 1) fun p p' h => by
    dsimp only
    split_ifs with h₁ h₂ h₂
    · exact le_rfl
    · exact Fin.zero_le _
    · exact absurd ((show p.I ⊆ p'.I from h).trans h₂) h₁
    · exact le_rfl

/-- Degenerate case: `T_0 = ∅`, so `T_0ᵒᵖ` has no simplices (`[0]` is omitted, unlike `Δ_{≤0}`).
Catalogue: ht-not-the-subcategory-t-n-of-n-s. -/
theorem isEmpty_truncOpNerve_zero (k : SimplexCategoryᵒᵖ) :
    IsEmpty ((truncOpNerve.{u} 0).obj k) :=
  ⟨fun x => by obtain ⟨h₁, h₂⟩ := (x.down.obj 0).unop.property; omega⟩

/-- Degenerate case: there is exactly one functor `T_0ᵒᵖ → X`.
Catalogue: ht-not-the-subcategory-t-n-of-n-s. -/
theorem subsingleton_truncOpNerve_zero_hom (X : SSet.{u}) :
    Subsingleton (truncOpNerve.{u} 0 ⟶ X) :=
  ⟨fun f g => by ext k x; exact (isEmpty_truncOpNerve_zero k).elim x⟩

/-- Agreement with `T_n = truncNerve n`: a vertex `[a]` of `N(Δ_s)` lies in `T_n` iff `[a]` is an
object of `PosTruncated n`.
Catalogue: ht-not-the-subcategory-t-n-of-n-s. -/
theorem mem_truncNerve_iff (n : ℕ) (a : SemiSimplexCategory) :
    nerveEquiv.symm a ∈ (truncNerve n).obj (op ⦋0⦌) ↔ ∃ b : PosTruncated n, b.obj = a :=
  ⟨fun h => ⟨⟨a, h 0⟩, rfl⟩, by rintro ⟨b, rfl⟩; exact fun _ => b.property⟩

/-- Test (HA Example 4.1.4.4): every map `T_0ᵒᵖ → O` is a nonunital `A_0`-algebra object, so
`Alg^nu_{A_0}(O)` is a point.
Catalogue: ht-def-nonunital-a-n-algebra-object. -/
theorem isNonunitalAnAlgebra_zero {O : SSet.{u}} (q : O ⟶ deltaOpNerve.{u})
    (A : truncOpNerve.{u} 0 ⟶ O) : IsNonunitalAnAlgebra q 0 A :=
  ⟨(subsingleton_truncOpNerve_zero_hom _).elim _ _,
    fun e => (isEmpty_truncOpNerve_zero _).elim e⟩

/-- Agreement: restricting a nonunital A∞-algebra object along `T_nᵒᵖ ⊆ N(Δ_sᵒᵖ)` gives a
nonunital `A_n`-algebra object.
Catalogue: ht-def-nonunital-a-n-algebra-object. -/
theorem IsNonunitalAInfinityAlgebra.restrictAn {O : SSet.{u}} {q : O ⟶ deltaOpNerve.{u}}
    {A : semiDeltaOpNerve.{u} ⟶ O} (hA : IsNonunitalAInfinityAlgebra q A) (n : ℕ) :
    IsNonunitalAnAlgebra q n (truncOpInclusion n ≫ A) :=
  ⟨by rw [Category.assoc, hA.1], fun e he => hA.2 _ he⟩

/-- Non-instance: the constant map at `[0]` is not a nonunital `A_{n+1}`-algebra of the terminal
planar ∞-operad `𝟙 : N(Δᵒᵖ) → N(Δᵒᵖ)`: it does not lie over the inclusion (`[1] ↦ [0]`).
Catalogue: ht-def-nonunital-a-n-algebra-object. -/
theorem not_isNonunitalAnAlgebra_const (n : ℕ) :
    ¬ IsNonunitalAnAlgebra (𝟙 deltaOpNerve.{u}) (n + 1) (const (deltaOpVertex.{u} 0)) :=
  fun h => by
    have h' := congrArg (fun φ => (φ.app (op ⦋0⦌) (truncOpOne.{u} n)).down.obj 0) h.1
    change op ⦋0⦌ = op ⦋1⦌ at h'
    exact absurd (congrArg (fun a => a.unop.len) h') (by decide)

/-- Characterisation (HA Definition 4.1.4.2 (ii)): a nonunital `A_n`-algebra carries every inert
edge of `T_nᵒᵖ` to a `q`-coCartesian edge.
Catalogue: ht-def-nonunital-a-n-algebra-object. -/
theorem IsNonunitalAnAlgebra.isCocartesianEdge {O : SSet.{u}} {q : O ⟶ deltaOpNerve.{u}}
    {n : ℕ} {A : truncOpNerve.{u} n ⟶ O} (hA : IsNonunitalAnAlgebra q n A)
    (e : (truncOpNerve.{u} n) _⦋1⦌)
    (he : IsInertDeltaOpEdge ((truncOpInclusion n ≫ semiDeltaOpInclusion).app _ e)) :
    IsCocartesianEdge q (A.app _ e) :=
  (hA.2 e he).2

/-- A vertex of `Fun_{N(Δᵒᵖ)}(T_nᵒᵖ, O)` lies in `Alg^nu_{A_n}(O)` iff it is a nonunital
`A_n`-algebra object.
Catalogue: ht-def-nonunital-a-n-algebra-object. -/
theorem mem_nonunitalAnAlgebras_iff {O : SSet.{u}} (q : O ⟶ deltaOpNerve.{u}) (n : ℕ)
    (v : (relativeFunctorSpace (truncOpInclusion n ≫ semiDeltaOpInclusion.{u}) q) _⦋0⦌) :
    v ∈ (nonunitalAnAlgebras q n).obj (op ⦋0⦌) ↔
      IsNonunitalAnAlgebra q n (relativeFunctorSpace.toHom v) := by
  refine ⟨fun h => by simpa using h (𝟙 _), fun h f => ?_⟩
  rw [Subsingleton.elim f (𝟙 _)]; simpa using h

/-- Test (HA Example 4.1.4.4 through Variant 4.1.4.7): every vertex of
`Fun_{N(Δᵒᵖ)}(T_0ᵒᵖ, C^⊗ ×_{Assoc^⊗} N(Δᵒᵖ))` is a nonunital `A_0`-algebra of `C`.
Catalogue: ht-def-nonunital-a-n-algebra-objects-relative-to-a-fibration-of-ope. -/
theorem mem_fibrationNonunitalAnAlgebras_zero {C : SSet.{u}} (q : C ⟶ assNerve.{u})
    (v : (relativeFunctorSpace (truncOpInclusion 0 ≫ semiDeltaOpInclusion.{u})
      (planarOperadOfFibration q)) _⦋0⦌) :
    v ∈ (fibrationNonunitalAnAlgebras q 0).obj (op ⦋0⦌) :=
  (mem_nonunitalAnAlgebras_iff _ 0 v).2 (isNonunitalAnAlgebra_zero _ _)

/-- Agreement (HA Remark 4.1.3.11): the nonunital `A_n`-algebras of `C^⊗ → Assoc^⊗` are those of
the projection `C^⊗ ×_{Assoc^⊗} N(Δᵒᵖ) → N(Δᵒᵖ)` (pullback along `Cut`).
Catalogue: ht-def-nonunital-a-n-algebra-objects-relative-to-a-fibration-of-ope. -/
theorem mem_fibrationNonunitalAnAlgebras_iff {C : SSet.{u}} (q : C ⟶ assNerve.{u}) (n : ℕ)
    (v : (relativeFunctorSpace (truncOpInclusion n ≫ semiDeltaOpInclusion.{u})
      (pullback.snd q cutNerve)) _⦋0⦌) :
    v ∈ (fibrationNonunitalAnAlgebras q n).obj (op ⦋0⦌) ↔
      IsNonunitalAnAlgebra (pullback.snd q cutNerve) n (relativeFunctorSpace.toHom v) :=
  mem_nonunitalAnAlgebras_iff _ n v

/-- Characterisation (HA Variant 4.1.4.7, 'equivalently', condition (i)): a nonunital
`A_n`-algebra of `C^⊗ → Assoc^⊗` gives, through the projection `C^⊗ ×_{Assoc^⊗} N(Δᵒᵖ) → C^⊗`, a
functor `T_nᵒᵖ → C^⊗` lying over `T_nᵒᵖ ⊆ N(Δ_sᵒᵖ) ⊆ N(Δᵒᵖ) → Assoc^⊗` (`Cut`).
Catalogue: ht-def-nonunital-a-n-algebra-objects-relative-to-a-fibration-of-ope. -/
theorem fibrationNonunitalAnAlgebras_fst_over {C : SSet.{u}} (q : C ⟶ assNerve.{u}) (n : ℕ)
    (A : (fibrationNonunitalAnAlgebras q n : SSet.{u}) _⦋0⦌) :
    (relativeFunctorSpace.toHom A.1 ≫ pullback.fst q cutNerve) ≫ q =
      truncOpInclusion n ≫ semiDeltaOpInclusion ≫ cutNerve := by
  rw [Category.assoc, pullback.condition, ← Category.assoc]
  erw [toHom_comp' A.1]
  rw [Category.assoc]

/-- The vertex `[1] ∈ T_{n+1}ᵒᵖ` lies over `[1] ∈ N(Δᵒᵖ)`, so the target of the forgetful functor
is the underlying ∞-category `O⟨1⟩`.
Catalogue: ht-not-forgetful-functor. -/
theorem truncOpOne_over (n : ℕ) :
    (truncOpInclusion.{u} (n + 1) ≫ semiDeltaOpInclusion).app _ (truncOpOne n) =
      deltaOpVertex 1 :=
  congrArg ULift.up (ComposableArrows.ext₀ rfl)

/-- The forgetful functor sends a nonunital `A_{n+1}`-algebra `A` to `A([1])`.
Catalogue: ht-not-forgetful-functor. -/
theorem nonunitalAnForget_apply {O : SSet.{u}} (q : O ⟶ deltaOpNerve.{u}) (n : ℕ)
    (A : (nonunitalAnAlgebras q (n + 1) : SSet.{u}) _⦋0⦌) :
    (pullback.fst q (const (X := Δ[0])
        ((truncOpInclusion (n + 1) ≫ semiDeltaOpInclusion).app _ (truncOpOne n)))).app _
      ((nonunitalAnForget q n).app _ A) = (relativeFunctorSpace.toHom A.1).app _ (truncOpOne n) :=
  eval_apply _ q _ A.1

/-- For `n = 0` every functor `T_0ᵒᵖ → C` is (vacuously) a nonunital `A_0`-monoid.
Catalogue: ht-def-nonunital-a-n-monoid-object. -/
theorem isNonunitalAnMonoid_zero {C : SSet.{u}} (M : nerve (AsSmall.{u} (PosTruncated 0)ᵒᵖ) ⟶ C) :
    IsNonunitalAnMonoid M :=
  fun _ hm => absurd (hm.1.trans hm.2) (by decide)

/-- Characterisation `(*_n)`: a nonunital `A_{n+1}`-monoid exhibits `M[n+1]` as the product of
`n + 1` copies of `M[1]` through the Segal maps `αᵢ`.
Catalogue: ht-def-nonunital-a-n-monoid-object. -/
theorem IsNonunitalAnMonoid.top {C : SSet.{u}} {n : ℕ}
    {M : nerve (AsSmall.{u} (PosTruncated (n + 1))ᵒᵖ) ⟶ C} (hM : IsNonunitalAnMonoid M) :
    IsProductCone ((AsSmall.up ⋙ nerveToHomotopyCategory _ ⋙ (hoFunctor.map M).toFunctor).mapCone
      (Fan.mk (op (⟨⦋n + 1⦌ₛ, by simp⟩ : PosTruncated (n + 1))) fun k : Fin (n + 1) =>
        (ObjectProperty.homMk (semiSimplexSegalInclusion (n + 1) k) :
          (⟨⦋1⦌ₛ, by simp⟩ : PosTruncated (n + 1)) ⟶ ⟨⦋n + 1⦌ₛ, by simp⟩).op)) :=
  hM (n + 1) ⟨by omega, le_rfl⟩

open SimplexCategory.Truncated SimplicialObject.Truncated in
/-- Instance: every functor `T_nᵒᵖ → Δ[0]` is a nonunital `A_n`-monoid (every `h(Δ[0]^K)` is the
terminal category).
Catalogue: ht-def-nonunital-a-n-monoid-object. -/
theorem isNonunitalAnMonoid_point {n : ℕ}
    (M : nerve (AsSmall.{u} (PosTruncated n)ᵒᵖ) ⟶ (Δ[0] : SSet.{u})) : IsNonunitalAnMonoid M := by
  intro m hm K
  let Y := (ihom K).obj (Δ[0] : SSet.{u})
  have hT : IsTerminal Y := stdSimplex.isTerminalObj₀.isTerminalObj (ihom K) _
  have h₀ : Unique (Y _⦋0⦌) :=
    { default := yonedaEquiv (hT.from _)
      uniq := fun _ => yonedaEquiv.symm.injective (hT.hom_ext _ _) }
  have h₁ : Subsingleton (Y _⦋1⦌) := ⟨fun _ _ => yonedaEquiv.symm.injective (hT.hom_ext _ _)⟩
  have : Unique (((SSet.truncation 2).obj Y) _⦋0⦌₂) := h₀
  have : Subsingleton (((SSet.truncation 2).obj Y) _⦋1⦌₂) := h₁
  let : Subsingleton (hoFunctor.obj Y) :=
    inferInstanceAs (Subsingleton ((SSet.truncation 2).obj Y).HomotopyCategory)
  let : ∀ x y : hoFunctor.obj Y, Subsingleton (x ⟶ y) := fun x y =>
    Truncated.HomotopyCategory.subsingleton_hom _ x y
  exact ⟨isLimitOfSubsingleton _⟩

/-- Every vertex of `Mon^nu_{A_n}(C)` is a nonunital `A_n`-monoid.
Catalogue: ht-def-nonunital-a-n-monoid-object. -/
theorem isNonunitalAnMonoid_of_mem {C : SSet.{u}} {n : ℕ} {F}
    (hF : F ∈ (nonunitalAnMonoids C n).obj (op ⦋0⦌)) : IsNonunitalAnMonoid (homOfVertex F) := by
  simpa using hF (𝟙 _)

/-- Test (HA Remark 4.1.6.5, `n = 2`: `|Σ∂K₂| = S⁰`): the two copies of `K₂ = Δ⁰` in `Σ∂K₂` are
distinct vertices.
Catalogue: ht-con-massey-product. -/
theorem stasheffAssociahedronSuspension_two_inl_ne_inr (v : (stasheffAssociahedron 2) _⦋0⦌) :
    (pushout.inl _ _ : stasheffAssociahedron 2 ⟶ stasheffAssociahedronSuspension 2).app _ v ≠
      (pushout.inr _ _ : stasheffAssociahedron 2 ⟶ stasheffAssociahedronSuspension 2).app _ v := by
  intro h
  have hw : (stasheffAssociahedronBoundary 2).ι ≫
      const (X := stasheffAssociahedron 2) (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) =
      (stasheffAssociahedronBoundary 2).ι ≫ const (stdSimplex.obj₀Equiv.symm 1) := by
    ext k x; exact (isEmpty_boundary_two k).elim x
  have e0 := (congrArg (fun φ => φ.app (op ⦋0⦌) v) (pushout.inl_desc _ _ hw)).trans
    (const_app_zero _ v)
  have e1 := (congrArg (fun φ => φ.app (op ⦋0⦌) v) (pushout.inr_desc _ _ hw)).trans
    (const_app_zero _ v)
  have h01 : stdSimplex.obj₀Equiv.symm (0 : Fin 2) = stdSimplex.obj₀Equiv.symm 1 :=
    e0.symm.trans ((congrArg ((pushout.desc _ _ hw).app (op ⦋0⦌)) h).trans e1)
  exact absurd (stdSimplex.obj₀Equiv.symm.injective h01) (by decide)

open Classical in
/-- Characterisation (HA Construction 4.1.6.12, `Σ∂Kₙ = Kₙ ⊔_{∂Kₙ} Kₙ`): the two copies of a
vertex of `Kₙ` off `∂Kₙ` are distinct vertices of `Σ∂Kₙ`.
Catalogue: ht-con-massey-product. -/
theorem stasheffAssociahedronSuspension_inl_ne_inr {n : ℕ} (v : (stasheffAssociahedron n) _⦋0⦌)
    (hv : v ∉ (stasheffAssociahedronBoundary n).obj (op ⦋0⦌)) :
    (pushout.inl _ _ : stasheffAssociahedron n ⟶ stasheffAssociahedronSuspension n).app _ v ≠
      (pushout.inr _ _ : stasheffAssociahedron n ⟶ stasheffAssociahedronSuspension n).app _ v := by
  intro h
  let f : stasheffAssociahedron n ⟶ nerve (Fin 2) := nerveMap (minimalIndicator n)
  let g : stasheffAssociahedron n ⟶ nerve (Fin 2) :=
    nerveMap ((Functor.const _).obj (1 : Fin 2))
  have hw : (stasheffAssociahedronBoundary n).ι ≫ f = (stasheffAssociahedronBoundary n).ι ≫ g := by
    ext k x i
    have hx : ¬ (x.1.obj 0).I ⊆ {∅, Finset.univ} := x.2 rfl rfl
    have hi : ¬ (x.1.obj i).I ⊆ {∅, Finset.univ} := fun hi =>
      hx ((show (x.1.obj 0).I ⊆ (x.1.obj i).I from
        leOfHom (x.1.map (homOfLE (Fin.zero_le i)))).trans hi)
    change Fin.val (if (x.1.obj i).I ⊆ {∅, Finset.univ} then (0 : Fin 2) else 1) =
      Fin.val (1 : Fin 2)
    rw [if_neg hi]
  have e := congrArg (fun w => ((pushout.desc f g hw).app (op ⦋0⦌) w).obj 0) h
  simp only [← NatTrans.comp_app_apply, pushout.inl_desc, pushout.inr_desc] at e
  have hv' : (v.obj 0).I ⊆ {∅, Finset.univ} := not_not.1 fun h' => hv fun _ _ => h'
  change (if (v.obj 0).I ⊆ {∅, Finset.univ} then (0 : Fin 2) else 1) = 1 at e
  rw [if_pos hv'] at e
  exact absurd e (by decide)

/-- The vertex `{∅, [2]}` of `K₃` (the least chain, the interior vertex of `K₃`). -/
def associahedronThreeMinimal : (stasheffAssociahedron 3) _⦋0⦌ :=
  ComposableArrows.mk₀
    { I := {∅, Finset.univ}
      left := by simp
      right := by simp
      left_le := fun z _ => Finset.empty_subset z
      le_right := fun z _ => Finset.subset_univ z
      finite := by simp
      isChain := IsChain.insert Set.subsingleton_singleton.isChain
        fun b hb _ => Or.inl (by simp [Set.mem_singleton_iff.1 hb]) }

/-- The vertex `{∅, {0}, [2]}` of `K₃` (an endpoint of `K₃`, a vertex of `∂K₃`). -/
def associahedronThreeLeft : (stasheffAssociahedron 3) _⦋0⦌ :=
  ComposableArrows.mk₀
    { I := {∅, {0}, Finset.univ}
      left := by simp
      right := by simp
      left_le := fun z _ => Finset.empty_subset z
      le_right := fun z _ => Finset.subset_univ z
      finite := by simp
      isChain := (IsChain.insert Set.subsingleton_singleton.isChain
        fun b hb _ => Or.inl (by simp [Set.mem_singleton_iff.1 hb])).insert
          fun b _ _ => Or.inl (Finset.empty_subset b) }

/-- Characterisation (HA Remark 4.1.6.5, `n = 3`: `K₃` an interval, `∂K₃` its two endpoints,
`|Σ∂K₃| = S¹`): `Σ∂K₃` doubles the interior vertex `{∅, [2]}` of `K₃` and identifies the two copies
of the endpoint `{∅, {0}, [2]}`.
Catalogue: ht-con-massey-product. -/
theorem stasheffAssociahedronSuspension_three :
    (pushout.inl _ _ : stasheffAssociahedron 3 ⟶ stasheffAssociahedronSuspension 3).app _
        associahedronThreeMinimal ≠
      (pushout.inr _ _ : stasheffAssociahedron 3 ⟶ stasheffAssociahedronSuspension 3).app _
        associahedronThreeMinimal ∧
    (pushout.inl _ _ : stasheffAssociahedron 3 ⟶ stasheffAssociahedronSuspension 3).app _
        associahedronThreeLeft =
      (pushout.inr _ _ : stasheffAssociahedron 3 ⟶ stasheffAssociahedronSuspension 3).app _
        associahedronThreeLeft := by
  refine ⟨stasheffAssociahedronSuspension_inl_ne_inr _ fun h => h rfl rfl subset_rfl, ?_⟩
  have ha : associahedronThreeLeft ∈ (stasheffAssociahedronBoundary 3).obj (op ⦋0⦌) :=
    fun _ _ h => by
      have h0 : ({0} : Finset (Fin 2)) ∈ ({∅, Finset.univ} : Set (Finset (Fin 2))) :=
        h (show ({0} : Finset (Fin 2)) ∈ ({∅, {0}, Finset.univ} : Set (Finset (Fin 2))) by simp)
      simp at h0
  exact congrArg (fun φ : (stasheffAssociahedronBoundary 3 : SSet.{0}) ⟶
    stasheffAssociahedronSuspension 3 => φ.app (op ⦋0⦌) ⟨_, ha⟩) pushout.condition

end SSet.AInfinitySanity
