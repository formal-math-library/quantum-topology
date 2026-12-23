import Canon.CategoryTheory.Monoidal.Symmetric.Lax
import Canon.Lemmas.InfinityTwo.MonoidChainNerve

/-!
# The empty (∞,2)-category and the point

A simplicial object in simplicial sets with at most one simplex in each bidegree is an
(∞,2)-category, and it is Joyal–Reedy fibrant. It is empty or a point.
-/

universe u

open CategoryTheory Limits Opposite Simplicial SimplicialCategory MonoidalCategory
  CartesianMonoidalCategory

namespace ComplementaryLemmas.TwoCategory

theorem isIso_of_subsingleton {X Y : SSet.{u}} (f : X ⟶ Y) (hX : ∀ n, Subsingleton (X.obj n))
    (hY : ∀ n, Subsingleton (Y.obj n)) (h : ∀ n, Nonempty (Y.obj n) → Nonempty (X.obj n)) :
    IsIso f := by
  have : ∀ n, IsIso (f.app n) := fun n => by
    rw [isIso_iff_bijective]
    refine ⟨fun a b _ => (hX n).elim a b, fun y => ?_⟩
    obtain ⟨x⟩ := h n ⟨y⟩
    exact ⟨x, (hY n).elim _ _⟩
  exact NatIso.isIso_of_isIso_app _

/-- Every map between simplicial sets with at most one simplex in each degree has the lifting
property for maps whose target has a simplex only if the source has one. -/
theorem hasLiftingProperty_of_subsingleton {X Y A B : SSet.{u}} (f : X ⟶ Y) (i : A ⟶ B)
    (hX : ∀ n, Subsingleton (X.obj n)) (hY : ∀ n, Subsingleton (Y.obj n))
    (a : A _⦋0⦌) : HasLiftingProperty i f :=
  ⟨fun {g _} _ => ⟨⟨{
    l := { app n := TypeCat.ofHom fun _ => X.map (SimplexCategory.const n.unop ⦋0⦌ 0).op (g.app _ a)
           naturality _ n _ := by
             ext x
             exact (hX n).elim _ _ }
    fac_left := by
      ext n x
      exact (hX n).elim _ _
    fac_right := by
      ext n x
      exact (hY n).elim _ _ }⟩⟩⟩

variable {E : SimplicialObject SSet.{u}} (h : ∀ p q, Subsingleton ((E.obj p).obj q))

theorem nonempty_obj {p q : SimplexCategoryᵒᵖ} (hpq : Nonempty ((E.obj p).obj q))
    (p' q' : SimplexCategoryᵒᵖ) : Nonempty ((E.obj p').obj q') :=
  hpq.map fun x => (E.obj p').map (SimplexCategory.const q'.unop q.unop 0).op
    ((E.map (SimplexCategory.const p'.unop p.unop 0).op).app q x)

include h in
theorem isJoyalReedyFibrant_of_subsingleton : E.IsJoyalReedyFibrant := by
  intro n
  have hM (k : SimplexCategoryᵒᵖ) :
      Subsingleton ((SimplicialObject.matchingObject n E).obj k) := by
    let F := CategoryOfElements.π (∂Δ[n] : SSet.{0}) ⋙ E
    refine ⟨fun s t => (limitObjIsoLimitCompEvaluation F k).toEquiv.injective
      (Types.limit_ext _ _ _ fun j => (h _ _).elim _ _)⟩
  refine ⟨?_, fun x e _ _ => ⟨(E.obj (op ⦋n⦌)).σ 0 x, (h _ _).elim _ _, (hM _).elim _ _,
    ⟨(SSet.Edge.InvStruct.invStructId x).ofEq rfl⟩⟩⟩
  intro A B i hi
  obtain @⟨m, k, -, -⟩ := hi
  exact hasLiftingProperty_of_subsingleton _ _ (h _) hM (SSet.horn.const m k 0 _)

theorem hom_ext_of_subsingleton {A X : SSet.{u}} (hX : ∀ n, Subsingleton (X.obj n)) (f g : A ⟶ X) :
    f = g := by
  ext n x
  exact (hX n).elim _ _

theorem kanComplex_of_subsingleton {X : SSet.{u}} (hX : ∀ n, Subsingleton (X.obj n)) :
    X.KanComplex := by
  rw [SSet.KanComplex.iff]
  intro n i f _
  obtain ⟨j, hj⟩ := exists_ne i
  exact ⟨SSet.const ((f j hj).app _ (SSet.stdSimplex.obj₀Equiv.symm 0)), fun k hk =>
    hom_ext_of_subsingleton hX _ _⟩

theorem subsingleton_comma {A B C : SSet.{u}} (f : A ⟶ C) (g : B ⟶ C)
    (hA : ∀ n, Subsingleton (A.obj n)) (hB : ∀ n, Subsingleton (B.obj n))
    (hC : ∀ n, Subsingleton (C.obj n)) (n : SimplexCategoryᵒᵖ) :
    Subsingleton ((SSet.comma f g).obj n) := by
  refine ⟨fun x y => SSet.yonedaEquiv.symm.injective (pullback.hom_ext ?_ ?_)⟩
  · exact hom_ext_of_subsingleton (SSet.subsingleton_sHom_obj _ hC) _ _
  · exact hom_ext_of_subsingleton (fun k => @instSubsingletonProd _ _ (hA k) (hB k)) _ _

include h in
/-- The empty (∞,2)-category and the point. -/
theorem isInfinityTwoCategory_of_subsingleton : E.IsInfinityTwoCategory where
  quasicategory p := by
    have := kanComplex_of_subsingleton (h p)
    infer_instance
  kanComplex_zero := kanComplex_of_subsingleton (h _)
  segal n₁ n₂ := by
    refine ⟨pullback.lift (E.map (SimplexCategory.const ⦋0⦌ ⦋n₁ + n₂⦌
        (Fin.natAdd n₁ (0 : Fin (n₂ + 1)))).op ≫ (E _⦋0⦌).toEHomStdSimplexZero ≫
          eHomWhiskerRight SSet (SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)) _)
        (lift _ _) ?_, pullback.lift_snd _ _ _, pullback.lift_fst _ _ _, fun A => ?_⟩
    · exact hom_ext_of_subsingleton (fun k => @instSubsingletonProd _ _
        (SSet.subsingleton_sHom_obj _ (h _) k) (SSet.subsingleton_sHom_obj _ (h _) k)) _ _
    · refine @SSet.isEquivalence_hoEHomMap_of_isIso _ _ _ (isIso_of_subsingleton _ (h _)
        (subsingleton_comma _ _ (h _) (h _) (h _)) fun k hk => ?_) A
      obtain ⟨x⟩ := hk
      exact nonempty_obj ⟨((SSet.comma.toProd _ _).app k x).1⟩ _ _
  complete := by
    have hinv (α : (E _⦋1⦌) _⦋0⦌) : E.IsInvertiblePoint α := by
      obtain ⟨σ⟩ := nonempty_obj ⟨α⟩ (op ⦋2⦌) (op ⦋0⦌)
      obtain ⟨x⟩ := nonempty_obj ⟨α⟩ (op ⦋0⦌) (op ⦋0⦌)
      have hv (a b : (E _⦋1⦌) _⦋0⦌) : (E _⦋1⦌).VertexIso a b := by
        rw [(h _ _).elim a b]
        exact ⟨Iso.refl _⟩
      exact ⟨α, σ, σ, x, x, hv _ _, hv _ _, hv _ _, hv _ _, hv _ _, hv _ _⟩
    have hmem (U : SimplexCategoryᵒᵖ) (x : (E _⦋1⦌).obj U) :
        x ∈ E.invertibleOneMorphisms.obj U := fun f =>
      ⟨hinv _, by
        rw [(h _ _).elim ((E _⦋1⦌).map f.op x) ((E _⦋1⦌).σ 0 ((E _⦋1⦌).δ 1 ((E _⦋1⦌).map f.op x)))]
        exact ⟨(SSet.Edge.InvStruct.invStructId _).ofEq rfl⟩⟩
    refine ⟨SSet.Subcomplex.lift (E.σ 0) (by rintro U _ ⟨x, rfl⟩; exact hmem U _),
      SSet.Subcomplex.lift_ι _ _, fun A => @SSet.isEquivalence_hoEHomMap_of_isIso _ _ _
        (isIso_of_subsingleton _ (h _) (fun k => ⟨fun x y => Subtype.ext ((h _ _).elim _ _)⟩)
          fun k hk => ?_) A⟩
    obtain ⟨x⟩ := hk
    exact nonempty_obj ⟨x.1⟩ _ _

end ComplementaryLemmas.TwoCategory
