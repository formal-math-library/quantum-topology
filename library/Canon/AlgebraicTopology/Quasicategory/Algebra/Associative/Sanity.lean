import Canon.AlgebraicTopology.Quasicategory.Algebra.Associative
import Canon.AlgebraicTopology.Quasicategory.Operad.EkModule.ConeSlice
import Canon.HT.Witnesses.AlgebraicTopology.Quasicategory.Algebra.LeftModule
import Canon.Models.DiagonalNotCocartesian

universe u v

noncomputable section

namespace CategoryTheory

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Opposite

/-- `σ` is an involution: `σ ∘ σ = id` on `Assoc^⊗`.
Catalogue: ht-def-reverse-of-a-fibration-over-the-associative-operad. -/
theorem Ass.reverse_comp_reverse : Ass.reverse ⋙ Ass.reverse = 𝟭 Assoc :=
  Functor.ext (fun _ => rfl) fun _ _ f => Ass.Hom.ext rfl (funext fun k => by
    show (f.fibre k).reverse.reverse = ([k].flatMap f.fibre).flatMap fun j => [j]
    rw [List.reverse_reverse]
    exact ((List.flatMap_singleton' _).trans (List.flatMap_singleton _ _)).symm)

/-- `σ` carries the multiplication `[0, 1] : ⟨2⟩ → ⟨1⟩` to the reversed one `[1, 0]`.
Catalogue: ht-def-reverse-of-a-fibration-over-the-associative-operad. -/
theorem Ass.reverse_map_mul :
    Ass.reverse.map (X := (2 : ℕ)) (Y := (1 : ℕ)) (Ass.ofOrdering [0, 1] (by decide)) =
      Ass.ofOrdering (m := 2) [1, 0] (by decide) :=
  Ass.Hom.ext (by
    show FinPointed.ofPartial _ = FinPointed.ofPartial _
    congr 1
    funext i
    fin_cases i <;> decide) rfl

/-- Reversing an operation twice gives it back. -/
theorem Ass.Hom.reverse_reverse {m n : ℕ} (f : Ass.Hom m n) : f.reverse.reverse = f :=
  Ass.Hom.ext rfl (funext fun _ => List.reverse_reverse _)

/-- The reversal does not change the underlying map of pointed sets: the colours entering each
operation stay the same, only their order changes. -/
theorem Ass.Hom.reverse_toFinPointed {m n : ℕ} (f : Ass.Hom m n) :
    f.reverse.toFinPointed = f.toFinPointed :=
  rfl

/-- The operation given by a linear ordering goes to the operation given by the opposite
ordering. -/
theorem Ass.Hom.reverse_ofOrdering {m : ℕ} (l : List (Fin m)) (hl : l.Nodup) :
    (Ass.ofOrdering l hl).reverse = Ass.ofOrdering l.reverse (List.nodup_reverse.2 hl) :=
  Ass.Hom.ext (congrArg FinPointed.ofPartial (funext fun i => by
    simp only [List.mem_reverse])) rfl

/-- The triple product `x₀ x₁ x₂` goes to `x₂ x₁ x₀`, not to a rotation of it. -/
theorem Ass.Hom.reverse_ofOrdering_three :
    (Ass.ofOrdering (m := 3) [0, 1, 2] (by decide)).reverse =
      Ass.ofOrdering (m := 3) [2, 1, 0] (by decide) :=
  Ass.Hom.reverse_ofOrdering _ _

/-- The reversal moves the multiplication `x₀ x₁`. -/
theorem Ass.Hom.reverse_ofOrdering_ne :
    (Ass.ofOrdering (m := 2) [0, 1] (by decide)).reverse ≠
      Ass.ofOrdering (m := 2) [0, 1] (by decide) :=
  fun h => absurd (congrArg (fun f => f.fibre 0) h) (by decide)

/-- An operation all of whose fibres have at most one element, such as an inert one, is fixed
by the reversal. -/
theorem Ass.Hom.reverse_eq_self {m n : ℕ} (f : Ass.Hom m n)
    (hf : ∀ j, (f.fibre j).length ≤ 1) : f.reverse = f :=
  Ass.Hom.ext rfl (funext fun j => by
    have h := hf j
    show (f.fibre j).reverse = f.fibre j
    generalize f.fibre j = l at h ⊢
    rcases l with _ | ⟨a, _ | ⟨b, t⟩⟩
    · rfl
    · rfl
    · simp only [List.length_cons] at h
      omega)

/-- `σ` is not the identity of `Assoc^⊗`. -/
theorem Ass.reverse_ne_id : Ass.reverse ≠ 𝟭 Assoc :=
  fun h => Ass.Hom.reverse_ofOrdering_ne (eq_of_heq
    ((show ∀ F : Assoc ⥤ Assoc, F = 𝟭 Assoc → ∀ {X Y : Assoc} (f : X ⟶ Y), HEq (F.map f) f from
      fun _ hF _ _ _ => hF ▸ HEq.rfl) _ h (X := (2 : ℕ)) (Y := (1 : ℕ))
        (Ass.ofOrdering (m := 2) [0, 1] (by decide))))

/-- `σ` fixes every object: it fixes the colour `a` and all its finite families. -/
theorem Ass.reverse_obj (n : Assoc) : Ass.reverse.obj n = n :=
  rfl

/-- `σ` lies over `Fin∗`. -/
theorem Ass.reverse_comp_toFinPointed : Ass.reverse ⋙ Ass.toFinPointed = Ass.toFinPointed :=
  rfl

end CategoryTheory

namespace SSet

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Opposite

variable {C : SSet.{u}}

/-- `const y` evaluated at a vertex is `y`. -/
lemma AssociativeSanity.const_app_zero {X Y : SSet.{u}} (y : Y _⦋0⦌) (x : X _⦋0⦌) :
    (const y : X ⟶ Y).app _ x = y := by
  change Y.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op y = y
  rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _), op_id, Functor.map_id_apply]

/-- A vertex of `Fun_S(A, C)` names a functor over `S`. -/
lemma AssociativeSanity.toHom_comp' {A S : SSet.{u}} {f : A ⟶ S} {q : C ⟶ S}
    (v : (relativeFunctorSpace f q) _⦋0⦌) : relativeFunctorSpace.toHom v ≫ q = f := by
  have hc := congrArg (fun φ => yonedaEquiv.symm v ≫ φ) (pullback.condition
    (f := (ihom A).map q) (g := const (X := Δ[0]) (yonedaEquiv (curry (fst A Δ[0] ≫ f)))))
  simp only [← Category.assoc, SSet.yonedaEquiv_symm_comp, comp_const] at hc
  rw [relativeFunctorSpace.toHom, homOfVertex, Category.assoc, ← uncurry_natural_right,
    SSet.yonedaEquiv_symm_comp, hc, ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply,
    uncurry_curry, lift_fst_assoc, Category.id_comp]

/-- A simplex of a `largestWith` subcomplex satisfies its predicate. -/
lemma AssociativeSanity.of_mem_largestWith {X : SSet.{u}} {n : ℕ} {R : X _⦋n⦌ → Prop} {x : X _⦋n⦌}
    (hx : x ∈ (Subcomplex.largestWith X n R).obj (op ⦋n⦌)) : R x := by
  simp only [Subcomplex.largestWith, Subfunctor.sSup_obj, Set.sSup_eq_sUnion,
    Set.mem_sUnion] at hx
  obtain ⟨_, ⟨B, hB, rfl⟩, hxB⟩ := hx
  exact hB x hxB

/-- A simplex all of whose self-maps satisfy the predicate lies in `largestWith`. -/
lemma AssociativeSanity.mem_largestWith {X : SSet.{u}} {n : ℕ} {R : X _⦋n⦌ → Prop} {x : X _⦋n⦌}
    (h : ∀ g : ⦋n⦌ ⟶ ⦋n⦌, R (X.map g.op x)) :
    x ∈ (Subcomplex.largestWith X n R).obj (op ⦋n⦌) := by
  have hle : Subcomplex.ofSimplex x ≤ Subcomplex.largestWith X n R := by
    refine le_sSup fun s hs => ?_
    rw [Subcomplex.mem_ofSimplex_obj_iff] at hs
    obtain ⟨g, rfl⟩ := hs
    exact h g
  exact hle _ (Subcomplex.mem_ofSimplex_obj x)

/-- A vertex satisfying the predicate lies in `largestWith _ 0`. -/
lemma AssociativeSanity.mem_largestWith_zero {X : SSet.{u}} {R : X _⦋0⦌ → Prop} {x : X _⦋0⦌}
    (hx : R x) :
    x ∈ (Subcomplex.largestWith X 0 R).obj (op ⦋0⦌) :=
  SSet.AssociativeSanity.mem_largestWith fun g => by
    obtain rfl : g = 𝟙 _ := Subsingleton.elim _ _
    simp only [op_id, Functor.map_id_apply]
    exact hx

/-- The vertex of `Fun_S(A, C)` named by a functor `F : A ⟶ C` over `S`. -/
def relativeFunctorSpace.vertexOfHom {A S : SSet.{u}} {f : A ⟶ S} {q : C ⟶ S} (F : A ⟶ C)
    (hF : F ≫ q = f) : (relativeFunctorSpace f q) _⦋0⦌ :=
  yonedaEquiv (pullback.lift (curry (fst A Δ[0] ≫ F)) (𝟙 _) (by
    rw [Category.id_comp, ← yonedaEquiv_symm_zero (yonedaEquiv _), Equiv.symm_apply_apply,
      ← curry_natural_right, Category.assoc, hF]))

/-- The functor named by `vertexOfHom F` is `F`. -/
lemma AssociativeSanity.toHom_vertexOfHom {A S : SSet.{u}} {f : A ⟶ S} {q : C ⟶ S} (F : A ⟶ C)
    (hF : F ≫ q = f) :
    relativeFunctorSpace.toHom (relativeFunctorSpace.vertexOfHom F hF) = F := by
  rw [relativeFunctorSpace.toHom, homOfVertex, relativeFunctorSpace.vertexOfHom,
    ← yonedaEquiv_comp, Equiv.symm_apply_apply, pullback.lift_fst, uncurry_curry,
    lift_fst_assoc, Category.id_comp]

/-- Every vertex of `Assoc` is the colour `⟨1⟩` of `Assoc^⊗`.
Catalogue: ht-def-underlying-category-of-the-associative-operad. -/
theorem assocUnderlying_vertex (v : assocUnderlying.{u} _⦋0⦌) :
    (pullback.fst _ _ : assocUnderlying.{u} ⟶ assNerve.{u}).app _ v = assVertex 1 := by
  have h : ((pullback.fst _ _ : assocUnderlying.{u} ⟶ _) ≫ assProj).app _ v =
      finStarVertex 1 := by
    rw [pullback.condition, comp_const, SSet.AssociativeSanity.const_app_zero]
  apply ULift.ext
  apply ComposableArrows.ext₀
  exact congrArg (fun x => x.down.obj' 0) h

/-- `Assoc ≅ Δ⁰` on vertices: `Assoc` has exactly one vertex.
Catalogue: ht-def-underlying-category-of-the-associative-operad. -/
theorem assocUnderlying_existsUnique_vertex : ∃! _ : assocUnderlying.{u} _⦋0⦌, True := by
  refine ⟨yonedaEquiv (pullback.lift (const (assVertex 1)) (𝟙 Δ[0]) ?_), trivial,
    fun w _ => ?_⟩
  · rw [const_comp, Category.id_comp]; rfl
  · apply yonedaEquiv.symm.injective
    apply pullback.hom_ext
    · rw [Equiv.symm_apply_apply, pullback.lift_fst, yonedaEquiv_symm_comp,
        assocUnderlying_vertex, yonedaEquiv_symm_zero]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- An object of `Alg(C)` is a section of `q : C^⊗ ⟶ Assoc^⊗`.
Catalogue: ht-def-category-of-associative-algebra-objects. -/
theorem assocAlgebras_section (q : C ⟶ assNerve.{u}) (A : (assocAlgebras q : SSet.{u}) _⦋0⦌) :
    relativeFunctorSpace.toHom A.1 ≫ q = 𝟙 _ :=
  SSet.AssociativeSanity.toHom_comp' A.1

/-- A section lies in `Alg(C)` exactly when it carries inert edges to inert edges.
Catalogue: ht-def-category-of-associative-algebra-objects. -/
theorem mem_assocAlgebras_iff (q : C ⟶ assNerve.{u})
    (v : (relativeFunctorSpace (𝟙 assNerve.{u}) q) _⦋0⦌) :
    v ∈ (assocAlgebras q).obj (op ⦋0⦌) ↔ ∀ e, IsInertOver assProj e →
      IsInertOver (q ≫ assProj) ((relativeFunctorSpace.toHom v).app _ e) :=
  ⟨fun hv => SSet.AssociativeSanity.of_mem_largestWith hv,
    fun h => SSet.AssociativeSanity.mem_largestWith_zero h⟩

/-- Instance: `Assoc^⊗` is an associative algebra in itself, the identity being a vertex of
`Alg(Assoc)` for `q = 𝟙`.
Catalogue: ht-def-category-of-associative-algebra-objects. -/
theorem exists_assocAlgebras_id :
    ∃ A : (assocAlgebras (𝟙 assNerve.{u}) : SSet.{u}) _⦋0⦌,
      relativeFunctorSpace.toHom A.1 = 𝟙 _ := by
  refine ⟨⟨relativeFunctorSpace.vertexOfHom (𝟙 _) (Category.id_comp _),
    SSet.AssociativeSanity.mem_largestWith_zero fun e he => ?_⟩,
    SSet.AssociativeSanity.toHom_vertexOfHom _ (Category.id_comp _)⟩
  rw [SSet.AssociativeSanity.toHom_vertexOfHom, Category.id_comp]
  exact he

/-- Non-instance (degenerate case): an empty `C^⊗` has no associative algebras.
Catalogue: ht-def-category-of-associative-algebra-objects. -/
theorem isEmpty_assocAlgebras_of_isEmpty (q : C ⟶ assNerve.{u}) [IsEmpty (C _⦋0⦌)] :
    IsEmpty ((assocAlgebras q : SSet.{u}) _⦋0⦌) :=
  ⟨fun A => IsEmpty.false ((relativeFunctorSpace.toHom A.1).app _ (assVertex 1))⟩

/-- The unit `[] : ⟨0⟩ → ⟨1⟩` is not an edge of `Assoc^⊗_nu`.
Catalogue: ht-def-nonunital-associative-algebra-object. -/
theorem unit_not_mem_assocNonunital :
    assEdge.{u} (Ass.ofOrdering (m := 0) [] List.nodup_nil) ∉ assocNonunital.{u}.obj (op ⦋1⦌) := by
  intro h
  have hs : FinPointed.surjective (Ass.ofOrdering (m := 0) [] List.nodup_nil).toFinPointed :=
    SSet.AssociativeSanity.of_mem_largestWith h
  obtain ⟨x, hx⟩ := hs (some ⟨0, Nat.zero_lt_one⟩)
  rcases x with _ | ⟨⟨k, hk⟩⟩
  · cases hx
  · exact absurd hk (Nat.not_lt_zero _)

/-- The multiplication `[0, 1] : ⟨2⟩ → ⟨1⟩` is an edge of `Assoc^⊗_nu`.
Catalogue: ht-def-nonunital-associative-algebra-object. -/
theorem mul_mem_assocNonunital :
    assEdge.{u} (Ass.ofOrdering (m := 2) [0, 1] (by decide)) ∈ assocNonunital.{u}.obj (op ⦋1⦌) := by
  have key : ∀ (i j : Fin 2) (h : i ≤ j), FinPointed.surjective (Ass.toFinPointed.map
      ((ComposableArrows.mk₁ (X₀ := show Assoc from (2 : ℕ)) (X₁ := show Assoc from (1 : ℕ))
        (Ass.ofOrdering (m := 2) [0, 1] (by decide))).map (homOfLE h))) := by
    intro i j h
    fin_cases i <;> fin_cases j
    · exact fun y => ⟨y, rfl⟩
    · intro y
      rcases y with _ | ⟨⟨_ | n, hk⟩⟩
      · exact ⟨none, rfl⟩
      · exact ⟨some ⟨0, Nat.two_pos⟩, rfl⟩
      · exact absurd (Nat.lt_of_succ_lt_succ hk) (Nat.not_lt_zero _)
    · exact absurd h (by decide)
    · exact fun y => ⟨y, rfl⟩
  exact SSet.AssociativeSanity.mem_largestWith fun g =>
    key (g.toOrderHom 0) (g.toOrderHom 1) (g.toOrderHom.monotone (Fin.zero_le _))

/-- Instance: `Assoc^⊗_nu` is a nonunital associative algebra in itself. For `q` the structure map
`Assoc^⊗_nu ↪ Assoc^⊗` (written as in `nonunitalAssocAlgebras`, the inclusion of the edges over
surjections followed by `𝟙`), the identity of `Assoc^⊗_nu` is a vertex of `Alg^nu`.
Catalogue: ht-def-nonunital-associative-algebra-object. -/
theorem exists_nonunitalAssocAlgebras_id :
    ∃ A : (nonunitalAssocAlgebras
        ((nonunitalSuboperad (𝟙 assNerve.{u} ≫ assProj)).ι ≫ 𝟙 assNerve.{u}) : SSet.{u}) _⦋0⦌,
      relativeFunctorSpace.toHom A.1 = 𝟙 _ := by
  refine ⟨⟨relativeFunctorSpace.vertexOfHom (𝟙 _) (Category.id_comp _),
    SSet.AssociativeSanity.mem_largestWith_zero fun e he => ?_⟩,
    SSet.AssociativeSanity.toHom_vertexOfHom _ (Category.id_comp _)⟩
  rw [SSet.AssociativeSanity.toHom_vertexOfHom, Category.assoc]
  exact he

/-- Non-instance (degenerate case): an empty `C^⊗` has no nonunital associative algebras.
Catalogue: ht-def-nonunital-associative-algebra-object. -/
theorem isEmpty_nonunitalAssocAlgebras_of_isEmpty (q : C ⟶ assNerve.{u}) [IsEmpty (C _⦋0⦌)] :
    IsEmpty ((nonunitalAssocAlgebras q : SSet.{u}) _⦋0⦌) :=
  ⟨fun A => IsEmpty.false (C.δ 0 ((relativeFunctorSpace.toHom A.1).app (op ⦋1⦌)
    ⟨_, mul_mem_assocNonunital⟩))⟩

/-- Evaluation at `a` sends a functor `F` over `S` to `F(a)`.
Catalogue: ht-con-forgetful-functor-from-algebra-objects-and-the-induced-multi. -/
theorem relativeFunctorSpace.eval_apply {A S : SSet.{u}} (f : A ⟶ S) (q : C ⟶ S)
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

/-- `θ(A)` is `A` evaluated at the colour `⟨1⟩`.
Catalogue: ht-con-forgetful-functor-from-algebra-objects-and-the-induced-multi. -/
theorem assocAlgebraForget_apply (q : C ⟶ assNerve.{u}) (A : (assocAlgebras q : SSet.{u}) _⦋0⦌) :
    (monoidalι q).app _ ((assocAlgebraForget q).app _ A) =
      (relativeFunctorSpace.toHom A.1).app _ (assVertex 1) :=
  relativeFunctorSpace.eval_apply (𝟙 _) q (assVertex 1) A.1

/-- The multiplication `m_A` lies over the standard ordering `[0, 1] : ⟨2⟩ → ⟨1⟩` of `Assoc^⊗`.
Catalogue: ht-con-forgetful-functor-from-algebra-objects-and-the-induced-multi. -/
theorem assocAlgebraMul_over (q : C ⟶ assNerve.{u}) (A : (assocAlgebras q : SSet.{u}) _⦋0⦌) :
    q.app _ (assocAlgebraMul A) = assEdge (Ass.ofOrdering (m := 2) [0, 1] (by decide)) :=
  congrArg (fun φ => φ.app (op ⦋1⦌) (assEdge.{u} (Ass.ofOrdering (List.ofFn
    ⇑(1 : Equiv.Perm (Fin 2))) (List.nodup_ofFn.2 (1 : Equiv.Perm (Fin 2)).injective))))
    (SSet.AssociativeSanity.toHom_comp' A.1)

/-- The ordering `[0]` of `⟨1⟩°` is the identity of `⟨1⟩` in `Assoc^⊗`. -/
lemma AssociativeSanity.ofOrdering_one_eq_id :
    Ass.ofOrdering (List.ofFn ⇑(1 : Equiv.Perm (Fin 1)))
      (List.nodup_ofFn.2 (1 : Equiv.Perm (Fin 1)).injective) = 𝟙 (show Assoc from (1 : ℕ)) :=
  Ass.Hom.ext (by
    apply InducedCategory.hom_ext
    apply Pointed.Hom.ext
    funext x
    rcases x with _ | i
    · rfl
    · fin_cases i
      decide) (funext fun j => by
    fin_cases j
    rfl)

/-- Degenerate case `n = 1`: the operation of the unique ordering of `⟨1⟩°` is the identity of
`θ(A)`.
Catalogue: ht-con-forgetful-functor-from-algebra-objects-and-the-induced-multi. -/
theorem assocAlgebraOperation_one (q : C ⟶ assNerve.{u})
    (A : (assocAlgebras q : SSet.{u}) _⦋0⦌) :
    assocAlgebraOperation A (1 : Equiv.Perm (Fin 1)) =
      C.σ 0 ((monoidalι q).app _ ((assocAlgebraForget q).app _ A)) := by
  have h : assEdge.{u} (Ass.ofOrdering (List.ofFn ⇑(1 : Equiv.Perm (Fin 1)))
      (List.nodup_ofFn.2 (1 : Equiv.Perm (Fin 1)).injective)) = assNerve.σ 0 (assVertex 1) := by
    apply ULift.ext
    change ComposableArrows.mk₁ _ = (nerve Assoc).σ 0 (ComposableArrows.mk₀ _)
    rw [nerve.σ₀_mk₀_eq, SSet.AssociativeSanity.ofOrdering_one_eq_id]
  rw [assocAlgebraForget_apply, assocAlgebraOperation, h]
  exact ConcreteCategory.congr_hom
    ((relativeFunctorSpace.toHom A.1).naturality (SimplexCategory.σ 0).op) (assVertex 1)

/-- `σ` lies over `N(Fin∗)`: it changes only the fibre orders, not the maps of `Fin∗`.
Catalogue: ht-def-reverse-of-a-fibration-over-the-associative-operad. -/
theorem assReverse_comp_assProj : assReverse.{u} ≫ assProj.{u} = assProj := rfl

/-- `σ ∘ σ = id` on `N(Assoc^⊗)`, so `(C^⊗_rev)_rev = C^⊗`.
Catalogue: ht-def-reverse-of-a-fibration-over-the-associative-operad. -/
theorem assReverse_comp_assReverse : assReverse.{u} ≫ assReverse.{u} = 𝟙 _ := by
  change uliftFunctor.map (nerveMap (Ass.reverse ⋙ Ass.reverse)) = _
  rw [Ass.reverse_comp_reverse]
  rfl

/-- The restriction `A` of a commutative algebra along `Assoc^⊗ → Comm^⊗` has `A^rev = A`.
Catalogue: ht-con-reversed-multiplication-structure-on-an-associative-algebra. -/
theorem oppositeAlgebra_comm {D : SSet.{u}} (B : finPointedNerve.{u} ⟶ D) :
    oppositeAlgebra (assProj ≫ B) = assProj ≫ B := by
  rw [oppositeAlgebra, ← Category.assoc, assReverse_comp_assProj]

/-- The multiplication of `A^rev` is the reversed multiplication `[1, 0]` of `A`.
Catalogue: ht-con-reversed-multiplication-structure-on-an-associative-algebra. -/
theorem oppositeAlgebra_mul (A : assNerve.{u} ⟶ C) :
    (oppositeAlgebra A).app _ (assEdge (Ass.ofOrdering (m := 2) [0, 1] (by decide))) =
      A.app _ (assEdge (Ass.ofOrdering (m := 2) [1, 0] (by decide))) := by
  change A.app _ (assReverse.app _ _) = _
  congr 1
  exact (congrArg ULift.up (nerveMap_app_mk₁ (F := Ass.reverse) (x := (2 : ℕ)) (y := (1 : ℕ))
    (Ass.ofOrdering [0, 1] (by decide)))).trans (congrArg (fun f => assEdge.{u} f)
      Ass.reverse_map_mul)

/-- `A^rev` of a section of `C^⊗` is a section of `C^⊗_rev`, and `(A^rev)^rev = A`.
Catalogue: ht-con-reversed-multiplication-structure-on-an-associative-algebra. -/
theorem oppositeAlgebra_section (q : C ⟶ assNerve.{u}) (A : assNerve.{u} ⟶ C)
    (hA : A ≫ q = 𝟙 _) : oppositeAlgebra A ≫ operadReverse q = 𝟙 _ ∧
      oppositeAlgebra (oppositeAlgebra A) = A := by
  refine ⟨?_, ?_⟩
  · rw [oppositeAlgebra, operadReverse, Category.assoc, ← Category.assoc A, hA, Category.id_comp,
      assReverse_comp_assReverse]
  · rw [oppositeAlgebra, oppositeAlgebra, ← Category.assoc, assReverse_comp_assReverse,
      Category.id_comp]

/-- `σ` carries `N(Fin∗)`-coCartesian edges of `N(Assoc^⊗)` to coCartesian edges. -/
lemma AssociativeSanity.isCocartesianEdge_assReverse {e : assNerve.{u} _⦋1⦌}
    (he : IsCocartesianEdge assProj e) : IsCocartesianEdge assProj (assReverse.app _ e) := by
  intro n σ τ hσ sq
  have hσ' : (σ ≫ assReverse).app _ (horn.edge (n + 2) 0 0 1 (Fin.zero_le _) (by
      rw [Finset.insert_eq_of_mem (Finset.mem_insert_self _ _)]
      exact Finset.card_le_two.trans (by omega))) = e := by
    rw [NatTrans.comp_app_apply, hσ, ← NatTrans.comp_app_apply, assReverse_comp_assReverse]
    rfl
  obtain ⟨⟨l⟩⟩ := he n (σ ≫ assReverse) τ hσ'
    ⟨by rw [Category.assoc, assReverse_comp_assProj, sq.w]⟩
  refine ⟨⟨⟨l.l ≫ assReverse, ?_, ?_⟩⟩⟩
  · rw [← Category.assoc, l.fac_left, Category.assoc, assReverse_comp_assReverse,
      Category.comp_id]
  · exact (congrArg (fun φ => l.l ≫ φ) assReverse_comp_assProj).trans l.fac_right

/-- `A ∈ Alg(C)` implies `A^rev ∈ Alg(C_rev)`: `A^rev` is a section of `C^⊗_rev` carrying inert
edges to inert edges.
Catalogue: ht-con-reversed-multiplication-structure-on-an-associative-algebra. -/
theorem oppositeAlgebra_mem_assocAlgebras (q : C ⟶ assNerve.{u})
    (A : (assocAlgebras q : SSet.{u}) _⦋0⦌) :
    ∃ B : (assocAlgebras (operadReverse q) : SSet.{u}) _⦋0⦌,
      relativeFunctorSpace.toHom B.1 = oppositeAlgebra (relativeFunctorSpace.toHom A.1) := by
  have hs : oppositeAlgebra (relativeFunctorSpace.toHom A.1) ≫ operadReverse q = 𝟙 _ := by
    rw [oppositeAlgebra, operadReverse, Category.assoc, ← Category.assoc _ q,
      assocAlgebras_section, Category.id_comp, assReverse_comp_assReverse]
  refine ⟨⟨relativeFunctorSpace.vertexOfHom _ hs,
    SSet.AssociativeSanity.mem_largestWith_zero fun e he => ?_⟩,
    SSet.AssociativeSanity.toHom_vertexOfHom _ hs⟩
  rw [SSet.AssociativeSanity.toHom_vertexOfHom]
  exact SSet.AssociativeSanity.of_mem_largestWith A.2 (assReverse.app _ e)
    ⟨he.1, SSet.AssociativeSanity.isCocartesianEdge_assReverse he.2⟩

/-- The vertex of `Fun(Δ¹, X)` named by an edge of `X`. -/
def arrowVertex {X : SSet.{u}} (e : X _⦋1⦌) : ((ihom Δ[1]).obj X) _⦋0⦌ :=
  yonedaEquiv (curry (fst Δ[1] Δ[0] ≫ yonedaEquiv.symm e))

/-- The arrow named by `arrowVertex e` is `e`. -/
lemma AssociativeSanity.edgeOfArrowVertex_arrowVertex {X : SSet.{u}} (e : X _⦋1⦌) :
    edgeOfArrowVertex (arrowVertex e) = e := by
  rw [edgeOfArrowVertex, arrowVertex, Equiv.symm_apply_apply, uncurry_curry, lift_fst_assoc,
    Category.id_comp, Equiv.apply_symm_apply]

/-- The null map `⟨0⟩ → ⟨1⟩`. -/
def nullToOne : FinPointed.of 0 ⟶ FinPointed.of 1 := FinPointed.ofPartial fun i => i.elim0

/-- The fold map `⟨2⟩ → ⟨1⟩`, both points to `1`. -/
def foldToOne : FinPointed.of 2 ⟶ FinPointed.of 1 := FinPointed.ofPartial fun _ => some 0

/-- The null arrow `⟨0⟩ → ⟨1⟩` (semi-inert, not inert) is an object of `K_Comm`.
Catalogue: ht-not-moda-c-as-notation-for-comm-modules-over-a-commutative-algeb. -/
theorem nullToOne_mem_semiInertArrows :
    arrowVertex (finStarEdge.{u} nullToOne) ∈ semiInertArrows.{u}.obj (op ⦋0⦌) := by
  refine SSet.AssociativeSanity.mem_largestWith_zero ?_
  show FinPointed.idle (edgeOfArrowVertex (arrowVertex (finStarEdge.{u} nullToOne))).down.hom
  rw [SSet.AssociativeSanity.edgeOfArrowVertex_arrowVertex]
  intro j i i' hi
  rcases i with _ | ⟨k⟩
  · cases hi
  · exact k.elim0

/-- The fold `⟨2⟩ → ⟨1⟩` (two preimages of `1`) is not semi-inert: not an object of `K_Comm`.
Catalogue: ht-not-moda-c-as-notation-for-comm-modules-over-a-commutative-algeb. -/
theorem foldToOne_not_mem_semiInertArrows :
    arrowVertex (finStarEdge.{u} foldToOne) ∉ semiInertArrows.{u}.obj (op ⦋0⦌) := by
  intro h
  have h' :
      FinPointed.idle (edgeOfArrowVertex (arrowVertex (finStarEdge.{u} foldToOne))).down.hom :=
    SSet.AssociativeSanity.of_mem_largestWith h
  rw [SSet.AssociativeSanity.edgeOfArrowVertex_arrowVertex] at h'
  have := h' ⟨0, Nat.zero_lt_one⟩ (some ⟨0, Nat.two_pos⟩) (some ⟨1, Nat.one_lt_two⟩) rfl rfl
  exact absurd (congrArg (fun o => (Option.map Fin.val o).getD 0) this) (by decide)

/-- Reversing twice gives the structure map back: `(C^⊗_rev)_rev = C^⊗`. -/
theorem operadReverse_operadReverse (q : C ⟶ assNerve.{u}) :
    operadReverse (operadReverse q) = q := by
  rw [operadReverse, operadReverse, Category.assoc, assReverse_comp_assReverse, Category.comp_id]

/-- `C^⊗_rev` and `C^⊗` have the same structure map to `N(Fin∗)`: they are the same ∞-operad,
and differ only in the map to `Assoc^⊗`. -/
theorem operadReverse_comp_assProj (q : C ⟶ assNerve.{u}) :
    operadReverse q ≫ assProj = q ≫ assProj := by
  rw [operadReverse, Category.assoc, assReverse_comp_assProj]

/-- An edge of `C^⊗` over the operation of a linear ordering lies, in `C^⊗_rev`, over the
operation of the opposite ordering. -/
theorem operadReverse_app_ofOrdering (q : C ⟶ assNerve.{u}) {m : ℕ} (l : List (Fin m))
    (hl : l.Nodup) (e : C _⦋1⦌) (he : q.app _ e = assEdge (Ass.ofOrdering l hl)) :
    (operadReverse q).app _ e =
      assEdge (Ass.ofOrdering l.reverse (List.nodup_reverse.2 hl)) := by
  change assReverse.app _ (q.app _ e) = _
  rw [he]
  exact (congrArg ULift.up (nerveMap_app_mk₁ (F := Ass.reverse) (x := (m : ℕ)) (y := (1 : ℕ))
    (Ass.ofOrdering l hl))).trans (congrArg (fun f => assEdge.{u} f)
      (Ass.Hom.reverse_ofOrdering l hl))

/-- The reverse of `Assoc^⊗` over itself is `σ`: it carries the multiplication `[0, 1]` to the
reversed multiplication `[1, 0]`. -/
theorem operadReverse_id_app_mul :
    (operadReverse (𝟙 assNerve.{u})).app _
        (assEdge (Ass.ofOrdering (m := 2) [0, 1] (by decide))) =
      assEdge (Ass.ofOrdering (m := 2) [1, 0] (by decide)) :=
  operadReverse_app_ofOrdering (𝟙 _) [0, 1] (by decide) _ rfl

/-- An invertible edge is carried to an invertible edge by a map of simplicial sets. -/
lemma AssociativeSanity.isInvertibleEdge_map {X Y : SSet.{u}} {e : X _⦋1⦌}
    (he : X.IsInvertibleEdge e) (f : X ⟶ Y) : Y.IsInvertibleEdge (f.app _ e) :=
  let ⟨I⟩ := he
  ⟨(I.map f).ofEq rfl⟩

/-- `σ` applied twice to a simplex of `N(Assoc^⊗)` gives it back. -/
lemma AssociativeSanity.assReverse_app_assReverse_app {n : SimplexCategoryᵒᵖ}
    (x : assNerve.{u}.obj n) : assReverse.app n (assReverse.app n x) = x :=
  congrArg (fun φ : assNerve.{u} ⟶ assNerve.{u} => φ.app n x) assReverse_comp_assReverse

/-- `σ` is an isofibration of simplicial sets. -/
lemma AssociativeSanity.isIsofibration_assReverse : IsIsofibration assReverse.{u} := by
  have : IsIso assReverse.{u} :=
    ⟨assReverse, assReverse_comp_assReverse, assReverse_comp_assReverse⟩
  refine ⟨MorphismProperty.rlp_of_isIso _ _, fun x e hx he => ?_⟩
  refine ⟨assReverse.app _ e, ?_, SSet.AssociativeSanity.assReverse_app_assReverse_app e,
    SSet.AssociativeSanity.isInvertibleEdge_map he _⟩
  have h := congrArg (assReverse.{u}.app _) hx
  rw [SSet.AssociativeSanity.assReverse_app_assReverse_app] at h
  exact (ConcreteCategory.congr_hom (assReverse.{u}.naturality (SimplexCategory.δ 1).op) e).symm.trans h

/-- The composite `σ ∘ p` of a fibration of ∞-operads `p : C^⊗ → Assoc^⊗` with the reversal is
again a fibration of ∞-operads. The three conditions are those of a fibration of ∞-operads over
`Assoc^⊗`: `p` is an isofibration, `C^⊗ → N(Fin∗)` is an ∞-operad, and `p` carries inert edges
to inert edges. -/
theorem isFibrationOfOperads_operadReverse (q : C ⟶ assNerve.{u}) (hi : IsIsofibration q)
    (ho : IsInfinityOperad (q ≫ assProj))
    (hin : ∀ e, IsInertOver (q ≫ assProj) e → IsInertOver assProj (q.app _ e)) :
    IsIsofibration (operadReverse q) ∧ IsInfinityOperad (operadReverse q ≫ assProj) ∧
      ∀ e, IsInertOver (operadReverse q ≫ assProj) e →
        IsInertOver assProj ((operadReverse q).app _ e) := by
  obtain ⟨hi, hl⟩ := hi
  refine ⟨⟨MorphismProperty.comp_mem _ _ _ hi
    SSet.AssociativeSanity.isIsofibration_assReverse.1, fun x e hx he => ?_⟩, ?_, fun e he => ?_⟩
  · obtain ⟨e', h₁, h₂, h₃⟩ := hl x (assReverse.app _ e) (by
      have h := congrArg (assReverse.{u}.app _) hx
      rw [operadReverse, NatTrans.comp_app_apply,
        SSet.AssociativeSanity.assReverse_app_assReverse_app] at h
      exact (ConcreteCategory.congr_hom
        (assReverse.{u}.naturality (SimplexCategory.δ 1).op) e).symm.trans h)
      (SSet.AssociativeSanity.isInvertibleEdge_map he _)
    refine ⟨e', h₁, ?_, h₃⟩
    rw [operadReverse, NatTrans.comp_app_apply, h₂,
      SSet.AssociativeSanity.assReverse_app_assReverse_app]
  · rw [operadReverse_comp_assProj]
    exact ho
  · rw [operadReverse_comp_assProj] at he
    have h := hin e he
    exact ⟨h.1, SSet.AssociativeSanity.isCocartesianEdge_assReverse h.2⟩

/-- An edge `(a, b)` of `X × N(Fin∗)` over `a` is not coCartesian unless the pointed map `b` is
injective: the horn with edges `(a, b)` and `(a, id)` has no filler. -/
lemma AssociativeSanity.injective_of_isCocartesianEdge_fst {X S : SSet.{u}} (r : X ⟶ S)
    (a : Δ[1] ⟶ X) (b : Δ[1] ⟶ finPointedNerve.{u})
    (hc : IsCocartesianEdge (fst X finPointedNerve.{u} ≫ r) (yonedaEquiv (lift a b))) :
    Function.Injective (yonedaEquiv b).down.hom.hom.toFun := by
  let c : (Δ[1] : SSet.{u}) ⟶ Δ[1] := SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0)
  have hw : SSet.stdSimplex.{u}.δ (1 : Fin 2) ≫ lift a b = SSet.stdSimplex.δ 1 ≫ lift a (c ≫ b) := by
    rw [comp_lift, comp_lift]
    refine congrArg (lift _) ?_
    exact ((congrArg (· ≫ b) (Category.comp_id _)).symm.trans
      (congrArg (· ≫ b) SSet.HornStdSimplex.stdSimplex_δ_one_comp_const_zero.{u})).trans
        (Category.assoc _ _ _)
  have he : horn.edge.{u} 2 0 0 1 (Fin.zero_le _) (by decide) = yonedaEquiv horn₂₀.ι₀₁ :=
    Subtype.ext (SSet.stdSimplex.ext _ _ (by decide))
  have sq : CommSq (horn₂₀.isPushout.desc _ _ hw) Λ[2, 0].ι (fst _ _ ≫ r)
      (SSet.stdSimplex.map (SimplexCategory.σ 1) ≫ a ≫ r) := ⟨by
    apply horn₂₀.isPushout.hom_ext
    · rw [horn₂₀.isPushout.inl_desc_assoc, horn.ι_ι_assoc, lift_fst_assoc, CosimplicialObject.δ,
        ← Category.assoc (SSet.stdSimplex.map _)]
      erw [← Functor.map_comp]
      erw [show SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) = 𝟙 _ from by
        ext i : 3; fin_cases i <;> rfl, CategoryTheory.Functor.map_id, Category.id_comp]
    · rw [horn₂₀.isPushout.inr_desc_assoc, horn.ι_ι_assoc, lift_fst_assoc, CosimplicialObject.δ,
        ← Category.assoc (SSet.stdSimplex.map _)]
      erw [← Functor.map_comp]
      erw [show SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) = 𝟙 _ from by
        ext i : 3; fin_cases i <;> rfl, CategoryTheory.Functor.map_id, Category.id_comp]⟩
  obtain ⟨⟨l, hl, -⟩⟩ := hc 0 _ _
    (by rw [he, ← yonedaEquiv_comp, horn₂₀.isPushout.inl_desc]) sq
  set m := yonedaEquiv (l ≫ snd X finPointedNerve.{u}) with hm
  have hb₂ : SSet.stdSimplex.δ (2 : Fin 3) ≫ l ≫ snd X finPointedNerve.{u} = b := by
    rw [← horn.ι_ι_assoc.{u} (0 : Fin 3) (2 : Fin 3) (by decide)]
    erw [← Category.assoc (Λ[2, 0].ι), hl]
    exact (horn₂₀.isPushout.inl_desc_assoc _ _ hw _).trans (lift_snd _ _)
  have hb₁ : SSet.stdSimplex.δ (1 : Fin 3) ≫ l ≫ snd X finPointedNerve.{u} = c ≫ b := by
    rw [← horn.ι_ι_assoc.{u} (0 : Fin 3) (1 : Fin 3) (by decide)]
    erw [← Category.assoc (Λ[2, 0].ι), hl]
    exact (horn₂₀.isPushout.inr_desc_assoc _ _ hw _).trans (lift_snd _ _)
  have h₂ : yonedaEquiv b = finPointedNerve.δ 2 m := by
    rw [← hb₂, SSet.stdSimplex.yonedaEquiv_δ_comp]
  have h₁ : yonedaEquiv (c ≫ b) = finPointedNerve.δ 1 m := by
    rw [← hb₁, SSet.stdSimplex.yonedaEquiv_δ_comp]
  have hid : Function.Injective (finPointedNerve.δ 1 m).down.hom.hom.toFun := by
    rw [← h₁, show yonedaEquiv (c ≫ b) =
        finPointedNerve.map (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0).op (yonedaEquiv b) from
      (SSet.yonedaEquiv_naturality ..).symm]
    show Function.Injective
      ((yonedaEquiv b).down.map (homOfLE (le_refl (0 : Fin 2)))).hom.toFun
    erw [CategoryTheory.Functor.map_id]
    exact Function.injective_id
  rw [h₂]
  have hcomp : (finPointedNerve.δ 1 m).down.hom =
      m.down.map' 0 1 (by decide) (by decide) ≫ m.down.map' 1 2 (by decide) (by decide) :=
    m.down.map'_comp 0 1 2 (by decide) (by decide) (by decide)
  rw [hcomp] at hid
  exact Function.Injective.of_comp hid

/-- Non-instance: the section `x ↦ (x, π x)` of `Assoc^⊗ × N(Fin∗) → Assoc^⊗`, `π` the projection
to `N(Fin∗)`, sends the inert edge `ρ⁰ : ⟨2⟩ → ⟨1⟩` to an edge that is not coCartesian, so it is
a section that is not an algebra. -/
theorem exists_section_not_mem_assocAlgebras :
    ∃ v : (relativeFunctorSpace (𝟙 assNerve.{u})
        (fst assNerve.{u} finPointedNerve.{u})) _⦋0⦌,
      v ∉ (assocAlgebras (fst assNerve.{u} finPointedNerve.{u})).obj (op ⦋0⦌) := by
  have hs : lift (𝟙 assNerve.{u}) assProj ≫ fst _ _ = 𝟙 _ := lift_fst _ _
  refine ⟨relativeFunctorSpace.vertexOfHom _ hs, fun hv => ?_⟩
  let ρ : (show Assoc from (2 : ℕ)) ⟶ (show Assoc from (1 : ℕ)) :=
    Ass.ofOrdering (m := 2) [0] (by decide)
  have hρ : FinPointed.inert (Ass.toFinPointed.map ρ) := by
    change ∀ j, ∃! i, (Ass.ofOrdering (m := 2) [0] (by decide)).toFinPointed.hom.toFun i = some j
    simp only [ExistsUnique]
    decide
  let e : assNerve.{u} _⦋1⦌ := ULift.up (ComposableArrows.mk₁ ρ)
  have h := ((mem_assocAlgebras_iff _ _).1 hv e ⟨hρ, AssCocartesian.isCocartesianEdge_assEdge ρ hρ⟩).2
  rw [AssociativeSanity.toHom_vertexOfHom] at h
  have he : (lift (𝟙 assNerve.{u}) assProj).app _ e =
      yonedaEquiv (lift (yonedaEquiv.symm e) (yonedaEquiv.symm e ≫ assProj)) :=
    (congrArg _ (yonedaEquiv.apply_symm_apply e).symm).trans
      (((yonedaEquiv_comp _ _).symm.trans (congrArg yonedaEquiv (comp_lift _ _ _))).trans
        (by rw [Category.comp_id]))
  rw [he] at h
  have hinj := AssociativeSanity.injective_of_isCocartesianEdge_fst _ _ _ h
  have hp : (yonedaEquiv (yonedaEquiv.symm e ≫ assProj)) = assProj.app _ e := by
    rw [yonedaEquiv_comp, Equiv.apply_symm_apply]
  rw [hp] at hinj
  have hne : (some ⟨1, Nat.one_lt_two⟩ : Option (Fin 2)) ≠ none := Option.some_ne_none _
  exact hne (hinj (a₁ := some ⟨1, Nat.one_lt_two⟩) (a₂ := none) (by rfl))


end SSet

namespace SSet.AssociativeSanity.IntegerTranslations

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open HT.Witnesses.AlgebraicTopology.Quasicategory.Algebra.LeftModule

/-- An object of the category of operators of the one-object monoidal category `Bℤ`. -/
structure Op : Type where
  base : Assoc

/-- A morphism is a morphism of `Assoc^⊗` with an integer at each place of its target. -/
@[ext] structure Op.Hom (x y : Op) where
  map : x.base ⟶ y.base
  label : Fin (show ℕ from y.base) → ℤ

instance : Category Op where
  Hom := Op.Hom
  id x := ⟨𝟙 _, 0⟩
  comp φ ψ := ⟨φ.map ≫ ψ.map, ψ.label + push ψ.map φ.label⟩
  id_comp φ := Op.Hom.ext (Category.id_comp φ.map) (funext fun j => by
    change φ.label j + ((φ.map.fibre j).map fun _ => (0 : ℤ)).sum = φ.label j
    simp)
  comp_id {_ y} φ := Op.Hom.ext (Category.comp_id φ.map) (by
    change 0 + push (𝟙 y.base) φ.label = φ.label
    rw [zero_add]
    exact ConcreteCategory.congr_hom (sumFunctor.map_id y.base) φ.label)
  assoc φ ψ χ := Op.Hom.ext (Category.assoc φ.map ψ.map χ.map) (by
    change χ.label + push χ.map (ψ.label + push ψ.map φ.label) =
      (χ.label + push χ.map ψ.label) + push (ψ.map ≫ χ.map) φ.label
    have hadd : ∀ {a b : ℕ} (f : Ass.Hom a b) (u v : Fin a → ℤ),
        push f (u + v) = push f u + push f v :=
      fun f u v => funext fun j => List.sum_map_add (l := f.fibre j) (f := u) (g := v)
    exact (congrArg (fun t => χ.label + t) (hadd χ.map ψ.label (push ψ.map φ.label))).trans
      ((add_assoc _ _ _).symm.trans (congrArg (fun t => χ.label + push χ.map ψ.label + t)
        (ConcreteCategory.congr_hom (sumFunctor.map_comp ψ.map χ.map) φ.label).symm)))

/-- The projection to `Assoc^⊗`. -/
def Op.forget : Op ⥤ Assoc where
  obj := Op.base
  map := Op.Hom.map

/-- The monoidal category `Bℤ` as a map to `N(Assoc^⊗)`. -/
def proj : nerve Op ⟶ assNerve.{0} := nerveMap Op.forget ≫ up (nerve Assoc)

/-- Every edge of `Bℤ^⊗` is coCartesian over `Assoc^⊗`. -/
theorem isCocartesianEdge_proj (e : (nerve Op) _⦋1⦌) : IsCocartesianEdge proj e := by
  obtain ⟨x, y, φ, rfl⟩ := ComposableArrows.mk₁_surjective e
  refine isCocartesianEdge_comp_up _ _ (isCocartesianEdge_nerveMap _ _ fun {z} g β hβ => ?_)
  change y.base ⟶ z.base at β
  refine ⟨(⟨β, g.label - push β φ.label⟩ : Op.Hom y z),
    ⟨Op.Hom.ext hβ (sub_add_cancel _ _), rfl⟩, fun h hh => ?_⟩
  obtain ⟨h1, rfl⟩ := hh
  exact Op.Hom.ext rfl (eq_sub_of_add_eq (congrArg Op.Hom.label h1))

/-- The monoid `m` of `Bℤ` as a functor: an operation with `l` inputs has the label
`(l - 1) m`. -/
def monoidFun (m : ℤ) : Assoc ⥤ Op where
  obj n := ⟨n⟩
  map f := ⟨f, fun j => (((f.fibre j).length : ℤ) - 1) * m⟩
  map_id n := Op.Hom.ext rfl (funext fun j => by
    change ((([j] : List _).length : ℤ) - 1) * m = (0 : ℤ)
    simp)
  map_comp f g := Op.Hom.ext rfl (funext fun k => by
    change ((((g.fibre k).flatMap f.fibre).length : ℤ) - 1) * m =
      (((g.fibre k).length : ℤ) - 1) * m +
        ((g.fibre k).map fun j => (((f.fibre j).length : ℤ) - 1) * m).sum
    induction g.fibre k with
    | nil => simp
    | cons j l ih =>
      simp only [List.length_cons, List.map_cons, List.sum_cons, List.flatMap_cons,
        List.length_append, Nat.cast_add, Nat.cast_one] at ih ⊢
      linear_combination ih)

/-- The functor `monoidFun m` on nerves. -/
def sect (m : ℤ) : assNerve.{0} ⟶ nerve Op := down (nerve Assoc) ≫ nerveMap (monoidFun m)

/-- `sect m` is a section of the projection. -/
theorem sect_comp_proj (m : ℤ) : sect m ≫ proj = 𝟙 _ := rfl

/-- A monoid in an ordinary monoidal category: for each integer `m` there is an associative
algebra of `Bℤ` whose binary product is the translation by `m` and whose unit is the translation
by `-m`. -/
theorem exists_assocAlgebras_monoid (m : ℤ) :
    ∃ A : (assocAlgebras proj : SSet.{0}) _⦋0⦌,
      (assocAlgebraMul A : ComposableArrows Op 1).hom.label = (fun _ => m) ∧
        (((relativeFunctorSpace.toHom A.1).app _ (assEdge (Ass.ofOrdering (m := 0) []
          List.nodup_nil)) : ComposableArrows Op 1).hom.label = fun _ => -m) := by
  have hA : ∀ e, IsInertOver assProj e → IsInertOver (proj ≫ assProj)
      ((relativeFunctorSpace.toHom (relativeFunctorSpace.vertexOfHom (sect m)
        (sect_comp_proj m))).app _ e) := fun e he => by
    rw [SSet.AssociativeSanity.toHom_vertexOfHom]
    refine ⟨he.1, fun n σ τ hσ sq => ?_⟩
    have sq₁ : CommSq (σ ≫ proj) Λ[n + 2, 0].ι assProj τ := ⟨by rw [Category.assoc, sq.w]⟩
    obtain ⟨⟨l₁⟩⟩ := he.2 n (σ ≫ proj) τ (by
      change proj.app _ (σ.app _ _) = e
      rw [hσ]
      rfl) sq₁
    obtain ⟨⟨l⟩⟩ := isCocartesianEdge_proj _ n σ l₁.l hσ ⟨l₁.fac_left.symm⟩
    exact ⟨⟨⟨l.l, l.fac_left, by rw [← Category.assoc, l.fac_right, l₁.fac_right]⟩⟩⟩
  refine ⟨⟨_, SSet.AssociativeSanity.mem_largestWith_zero hA⟩, ?_, ?_⟩
  · unfold assocAlgebraMul assocAlgebraOperation
    rw [SSet.AssociativeSanity.toHom_vertexOfHom]
    funext j
    change (((List.ofFn ((1 : Equiv.Perm (Fin 2)) : Fin 2 → Fin 2)).length : ℤ) - 1) * m = m
    simp
  · rw [SSet.AssociativeSanity.toHom_vertexOfHom]
    funext j
    change ((([] : List (Fin 0)).length : ℤ) - 1) * m = -m
    simp

end SSet.AssociativeSanity.IntegerTranslations
