/-
Tests for the action of the orthogonal group on framed field theories and of a simplicial group
on symmetric monoidal functors.
-/
import Canon.Bordism.Higher.FramedAction
import Canon.Bordism.Higher.FramedPoint
import Canon.HigherCat.MonoidalFunAction
import Canon.HigherCat.MonoidalFunAction.Sanity.Witnesses.SmallTarget
import Canon.Lemmas.Bordism.Higher.FramedAction
import Canon.Lemmas.HigherCat.MonoidalFunAction

/-!
# Tests for the action of the orthogonal group on framed field theories

For the orthogonal group acting on the framed bordisms, the translate of a framed field theory
by `g` takes at the point the value at the point with its framing changed by `g⁻¹`; the
translate of the identity field theory by `g` takes at the point the value the unit cube with
the framing `g⁻¹`, so that every matrix other than the unit matrix moves the identity field
theory; a path of matrices acts on a field theory through the inverse matrices at each
parameter, and a loop based at the unit matrix gives an edge from each field theory to itself;
in dimension one the group acts through the involution given by the reflection; the structure
maps of the n-uple simplicial space of framed field theories are equivariant; a field theory
that does not depend on the framings is fixed by the orthogonal group. The same holds for any
simplicial group acting on any source: the translate of a functor by a vertex `g` of the group
takes at an object `p` the value of the functor at `g⁻¹ • p`, and a natural transformation that
is constant on orbits is a fixed object. For the permutations of the booleans acting on the
constant object on the booleans, the transposition moves the identity functor and fixes a
constant functor. The orthogonal group acts in one way alone on the framed field theories with
values in a target of any universe: they come from those with values in small targets.
-/

namespace HigherCat.MonoidalFunActionSanity

open CategoryTheory MonoidalCategory Simplicial Opposite

universe u

variable {n : ℕ} (G : SSet.{u}) [GrpObj G] (A B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
  [∀ (m : SegalGamma) (k : (Fin n → SimplexCategory)ᵒᵖ), ModObj G ((A.obj m).obj k)]
  [∀ (m : SegalGamma) (k k' : (Fin n → SimplexCategory)ᵒᵖ) (g : k ⟶ k'),
    IsModHom G ((A.obj m).map g)]
  [∀ (m m' : SegalGamma) (f : m ⟶ m') (k : (Fin n → SimplexCategory)ᵒᵖ),
    IsModHom G ((A.map f).app k)]

/-- The translate of a symmetric monoidal functor `Z` by a vertex `g` of the group takes at an
object `p` the value of `Z` at `g⁻¹ • p`; the vertex acts on a simplex of the space of functors
through its degenerate simplex of the same dimension. -/
theorem evalObj_smul (g : G _⦋0⦌) (p : (A.obj (1 : ℕ)).Obj) (Δ : SimplexCategoryᵒᵖ)
    (Z : (symmMonoidalFun A B).core.obj Δ) :
    (symmMonoidalFun.evalObj B p).app Δ
        (smulApp G (symmMonoidalFun A B).core (G.map (Δ.unop.const ⦋0⦌ 0).op g) Z) =
      (symmMonoidalFun.evalObj B
        (smulApp G ((A.obj (1 : ℕ)).obj (op (zeroIndex n))) (invApp G g) p)).app Δ Z :=
  symmMonoidalFun.evalObj_smul G A B g p Δ Z

/-- For the framed bordisms, on which the orthogonal group acts through the framings: the
translate of a framed field theory `Z` by an orthogonal matrix `g` takes at the point the value
of `Z` at the point with its framing changed by `g⁻¹`. -/
theorem evalObj_point_smul (n : ℕ) (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n)
    (g : Matrix.orthogonalGroup (Fin n) ℝ) (Δ : SimplexCategoryᵒᵖ)
    (Z : (symmMonoidalFun (HigherBord.PBordFrGamma n n) C).core.obj Δ) :
    (symmMonoidalFun.evalObj C (HigherBord.PBordFrGamma.point n)).app Δ
        (smulApp (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ))
          (symmMonoidalFun (HigherBord.PBordFrGamma n n) C).core (ContinuousMap.const _ g) Z) =
      (symmMonoidalFun.evalObj C
        (smulApp (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ))
          (((HigherBord.PBordFrGamma n n).obj (1 : ℕ)).obj (op (zeroIndex n)))
          (ContinuousMap.const _ g⁻¹) (HigherBord.PBordFrGamma.point n))).app Δ Z :=
  symmMonoidalFun.evalObj_smul
      (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ))
    (HigherBord.PBordFrGamma n n) C (ContinuousMap.const _ g) (HigherBord.PBordFrGamma.point n) Δ Z

/-- In dimension one the orthogonal group has two elements, and the translate of a framed field
theory `Z` by the reflection takes at the point the value of `Z` at the point with the opposite
framing. -/
theorem evalObj_point_neg_smul (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1)
    (Δ : SimplexCategoryᵒᵖ) (Z : (symmMonoidalFun (HigherBord.PBordFrGamma 1 1) C).core.obj Δ) :
    (symmMonoidalFun.evalObj C (HigherBord.PBordFrGamma.point 1)).app Δ
        (smulApp (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin 1) ℝ))
          (symmMonoidalFun (HigherBord.PBordFrGamma 1 1) C).core (ContinuousMap.const _ (-1)) Z) =
      (symmMonoidalFun.evalObj C
        (smulApp (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin 1) ℝ))
          (((HigherBord.PBordFrGamma 1 1).obj (1 : ℕ)).obj (op (zeroIndex 1)))
          (ContinuousMap.const _ (-1)) (HigherBord.PBordFrGamma.point 1))).app Δ Z := by
  have h := evalObj_point_smul 1 C (-1) Δ Z
  rwa [inv_neg_one] at h

/-- The translate of the identity field theory by an orthogonal matrix `g` takes at the point
the value the point with its framing changed by `g⁻¹`, the unit cube whose framing is `g⁻¹`. -/
theorem evalObj_point_smul_id (n : ℕ) (g : Matrix.orthogonalGroup (Fin n) ℝ) :
    (symmMonoidalFun.evalObj (HigherBord.PBordFrGamma n n) (HigherBord.PBordFrGamma.point n)).app
        (op ⦋0⦌)
        (smulApp (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ))
          (symmMonoidalFun (HigherBord.PBordFrGamma n n) (HigherBord.PBordFrGamma n n)).core
          (ContinuousMap.const _ g)
          (symmMonoidalFun.ofNatTrans (𝟙 (HigherBord.PBordFrGamma n n)))) =
      HigherBord.StableStrTuple.rotate (ContinuousMap.const (HigherBord.ExtSimplex 0) g⁻¹)
        (HigherBord.PBordFrGamma.point n) := by
  refine (symmMonoidalFun.evalObj_smul
      (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ))
    (HigherBord.PBordFrGamma n n) (HigherBord.PBordFrGamma n n) (ContinuousMap.const _ g)
    (HigherBord.PBordFrGamma.point n) (op ⦋0⦌) (symmMonoidalFun.ofNatTrans (𝟙 _))).trans ?_
  rw [symmMonoidalFun.evalObj_eq]
  exact coherentNat.evalAt_ofNatTrans _ _ _

/-- The orthogonal group moves the identity field theory: an orthogonal matrix other than the
unit matrix sends the identity functor of the framed bordisms to another framed field theory. -/
theorem smul_ofNatTrans_id_ne (n : ℕ) (g : Matrix.orthogonalGroup (Fin n) ℝ) (hg : g ≠ 1) :
    smulApp (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ))
        (symmMonoidalFun (HigherBord.PBordFrGamma n n) (HigherBord.PBordFrGamma n n)).core
        (ContinuousMap.const _ g)
        (symmMonoidalFun.ofNatTrans (𝟙 (HigherBord.PBordFrGamma n n))) ≠
      symmMonoidalFun.ofNatTrans (𝟙 (HigherBord.PBordFrGamma n n)) := by
  intro h
  have h1 := evalObj_point_smul_id n g
  rw [h, symmMonoidalFun.evalObj_eq] at h1
  exact HigherBord.PBordFrGamma.rotate_point_ne n (inv_ne_one.2 hg)
    (h1.symm.trans (coherentNat.evalAt_ofNatTrans _ _ _))

/-- A simplex `γ` of the orthogonal group, such as a path of orthogonal matrices, acts on the
degenerate simplex on the field theory of a natural transformation `F`, and the result takes at
the point the value: the image under `F` of the family of points whose framing is changed at
each parameter `s` by `(γ s)⁻¹`. -/
theorem evalObj_point_smul_ofNatTrans (n : ℕ) (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n)
    (F : HigherBord.PBordFrGamma n n ⟶ C) (Δ : SimplexCategoryᵒᵖ)
    (γ : C(HigherBord.ExtSimplex Δ.unop.len, Matrix.orthogonalGroup (Fin n) ℝ)) :
    (symmMonoidalFun.evalObj C (HigherBord.PBordFrGamma.point n)).app Δ
        (smulApp (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ))
          (symmMonoidalFun (HigherBord.PBordFrGamma n n) C).core γ
          ((symmMonoidalFun (HigherBord.PBordFrGamma n n) C).core.map (Δ.unop.const ⦋0⦌ 0).op
            (symmMonoidalFun.ofNatTrans F))) =
      ((F.app (1 : ℕ)).app (op (zeroIndex n))).app Δ
        (HigherBord.StableStrTuple.rotate (extSing.invSimplex _ γ)
          ((((HigherBord.PBordFrGamma n n).obj (1 : ℕ)).obj (op (zeroIndex n))).map
            (Δ.unop.const ⦋0⦌ 0).op (HigherBord.PBordFrGamma.point n))) :=
  symmMonoidalFun.evalObj_smul_ofNatTrans
      (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ))
    (HigherBord.PBordFrGamma n n) C F (HigherBord.PBordFrGamma.point n) Δ γ

/-- A loop of orthogonal matrices based at the unit matrix acts on the degenerate edge on a
framed field theory `Z` as an edge with target `Z`. -/
theorem loop_smul_degenerate_δ_zero (n : ℕ) (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n)
    (γ : (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ)) _⦋1⦌)
    (h0 : SimplicialObject.δ (ContinuousMap.yonedaPresheaf extSimplexTop
      (Matrix.orthogonalGroup (Fin n) ℝ)) 0 γ = ContinuousMap.const _ 1)
    (Z : (symmMonoidalFun (HigherBord.PBordFrGamma n n) C).core _⦋0⦌) :
    (symmMonoidalFun (HigherBord.PBordFrGamma n n) C).core.δ 0
        (smulApp (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ))
          (symmMonoidalFun (HigherBord.PBordFrGamma n n) C).core γ
          ((symmMonoidalFun (HigherBord.PBordFrGamma n n) C).core.σ 0 Z)) = Z := by
  refine (map_smulApp _ _ _ γ _).trans ?_
  have hZ : (symmMonoidalFun (HigherBord.PBordFrGamma n n) C).core.map (SimplexCategory.δ 0).op
      ((symmMonoidalFun (HigherBord.PBordFrGamma n n) C).core.σ 0 Z) = Z :=
    ConcreteCategory.congr_hom (SimplicialObject.δ_comp_σ_self
      (symmMonoidalFun (HigherBord.PBordFrGamma n n) C).core (i := 0)) Z
  rw [hZ]
  exact (congrArg (fun a => smulApp _ _ a Z) h0).trans (oneApp_smulApp _ _ Z)

/-- A loop of orthogonal matrices based at the unit matrix acts on the degenerate edge on a
framed field theory `Z` as an edge with source `Z`: with the preceding test, as an edge from `Z`
to `Z`. For `n = 2` and the loop of all rotations this edge is the Serre automorphism of `Z`. -/
theorem loop_smul_degenerate_δ_one (n : ℕ) (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n)
    (γ : (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ)) _⦋1⦌)
    (h1 : SimplicialObject.δ (ContinuousMap.yonedaPresheaf extSimplexTop
      (Matrix.orthogonalGroup (Fin n) ℝ)) 1 γ = ContinuousMap.const _ 1)
    (Z : (symmMonoidalFun (HigherBord.PBordFrGamma n n) C).core _⦋0⦌) :
    (symmMonoidalFun (HigherBord.PBordFrGamma n n) C).core.δ 1
        (smulApp (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ))
          (symmMonoidalFun (HigherBord.PBordFrGamma n n) C).core γ
          ((symmMonoidalFun (HigherBord.PBordFrGamma n n) C).core.σ 0 Z)) = Z := by
  refine (map_smulApp _ _ _ γ _).trans ?_
  have hZ : (symmMonoidalFun (HigherBord.PBordFrGamma n n) C).core.map (SimplexCategory.δ 1).op
      ((symmMonoidalFun (HigherBord.PBordFrGamma n n) C).core.σ 0 Z) = Z :=
    ConcreteCategory.congr_hom (SimplicialObject.δ_comp_σ_succ
      (symmMonoidalFun (HigherBord.PBordFrGamma n n) C).core (i := 0)) Z
  rw [hZ]
  exact (congrArg (fun a => smulApp _ _ a Z) h1).trans (oneApp_smulApp _ _ Z)

/-- In dimension one the reflection acts on the framed field theories as an involution. -/
theorem neg_smul_neg_smul (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1)
    (Δ : SimplexCategoryᵒᵖ) (Z : (symmMonoidalFun (HigherBord.PBordFrGamma 1 1) C).core.obj Δ) :
    smulApp (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin 1) ℝ))
        (symmMonoidalFun (HigherBord.PBordFrGamma 1 1) C).core (ContinuousMap.const _ (-1))
        (smulApp (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin 1) ℝ))
          (symmMonoidalFun (HigherBord.PBordFrGamma 1 1) C).core (ContinuousMap.const _ (-1))
          Z) = Z := by
  refine (mulApp_smulApp _ _ _ _ Z).symm.trans ?_
  have h : mulApp (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin 1) ℝ))
      (ContinuousMap.const _ (-1)) (ContinuousMap.const _ (-1)) =
        oneApp (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin 1) ℝ)) Δ :=
    ContinuousMap.ext fun s => neg_mul_neg 1 1 |>.trans (one_mul 1)
  rw [h]
  exact oneApp_smulApp _ _ Z

/-- The orthogonal group of dimension one has the two elements `1` and `-1`: each of its
elements acts on the framed field theories of dimension one as the identity or as the
reflection. -/
theorem smul_eq_or_eq_neg_smul (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1)
    (g : Matrix.orthogonalGroup (Fin 1) ℝ) (Δ : SimplexCategoryᵒᵖ)
    (Z : (symmMonoidalFun (HigherBord.PBordFrGamma 1 1) C).core.obj Δ) :
    smulApp (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin 1) ℝ))
        (symmMonoidalFun (HigherBord.PBordFrGamma 1 1) C).core (ContinuousMap.const _ g) Z = Z ∨
      smulApp (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin 1) ℝ))
        (symmMonoidalFun (HigherBord.PBordFrGamma 1 1) C).core (ContinuousMap.const _ g) Z =
      smulApp (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin 1) ℝ))
        (symmMonoidalFun (HigherBord.PBordFrGamma 1 1) C).core (ContinuousMap.const _ (-1)) Z := by
  have hg : g = 1 ∨ g = -1 := by
    have h := (Matrix.mem_orthogonalGroup_iff (Fin 1) ℝ).1 g.2
    have h00 := congrFun (congrFun h 0) 0
    simp [Matrix.mul_apply] at h00
    rcases mul_self_eq_one_iff.1 h00 with h1 | h1
    · left
      refine Subtype.ext (Matrix.ext fun i j => ?_)
      fin_cases i; fin_cases j
      simpa using h1
    · right
      refine Subtype.ext (Matrix.ext fun i j => ?_)
      fin_cases i; fin_cases j
      exact h1.trans (by
        show (-1 : ℝ) = (-(1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 0
        simp)
  rcases hg with rfl | rfl
  · exact Or.inl (oneApp_smulApp _ _ Z)
  · exact Or.inr rfl

/-- The structure maps of the n-uple simplicial space of framed field theories commute with the
action of the orthogonal group. -/
theorem framed_map_equivariant (n : ℕ) (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n)
    {k k' : (Fin n → SimplexCategory)ᵒᵖ} (f : k ⟶ k') :
    IsModHom (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ))
      ((symmMonoidalFun (HigherBord.PBordFrGamma n n) C).map f) :=
  symmMonoidalFun.isModHom_map
      (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ))
    (HigherBord.PBordFrGamma n n) C f

/-- A field theory that does not depend on the framings is fixed by the orthogonal group: the
restriction to the framed bordisms of a natural transformation out of the bordisms without
framing is fixed by every orthogonal matrix. -/
theorem smul_ofNatTrans_forget (n : ℕ) (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n)
    (F : HigherBord.PBordGamma n n ⟶ C) (g : Matrix.orthogonalGroup (Fin n) ℝ) :
    smulApp (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ))
        (symmMonoidalFun (HigherBord.PBordFrGamma n n) C).core (ContinuousMap.const _ g)
        (symmMonoidalFun.ofNatTrans
          ((HigherBord.PBordStrGamma.forget _ _ n n :
            HigherBord.PBordFrGamma n n ⟶ HigherBord.PBordGamma n n) ≫ F)) =
      symmMonoidalFun.ofNatTrans
        ((HigherBord.PBordStrGamma.forget _ _ n n :
          HigherBord.PBordFrGamma n n ⟶ HigherBord.PBordGamma n n) ≫ F) :=
  symmMonoidalFun.smul_ofNatTrans
      (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ))
    (HigherBord.PBordFrGamma n n) C _
    (fun m k c γ x => congrArg (((F.app m).app k).app c)
      (HigherBord.StableStrTuple.forget_rotate γ x)) (ContinuousMap.const _ g)

/-- Nothing is lost for a target `C` in a larger universe: the orthogonal group acts on the framed
field theories with values in `C` in exactly one way that agrees with its action on those with
values in a small target `B` along every map `j` from `B` to `C`. -/
theorem existsUnique_smul_anyUniverse (n : ℕ) (C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
    (Δ : SimplexCategoryᵒᵖ) :
    ∃! a : (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ)).obj Δ →
        (symmMonoidalFun (SmallTarget.lift.{u} (HigherBord.PBordFrGamma n n)) C).core.obj Δ →
          (symmMonoidalFun (SmallTarget.lift.{u} (HigherBord.PBordFrGamma n n)) C).core.obj Δ,
      ∀ (B : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) (j : SmallTarget.lift.{u} B ⟶ C)
        (g : (ContinuousMap.yonedaPresheaf extSimplexTop
          (Matrix.orthogonalGroup (Fin n) ℝ)).obj Δ)
        (Y : (symmMonoidalFun (HigherBord.PBordFrGamma n n) B).core.obj Δ),
        a g (SmallTarget.theory j Y) = SmallTarget.theory j
          (smulApp _ (symmMonoidalFun (HigherBord.PBordFrGamma n n) B).core g Y) := by
  choose B j Y h using SmallTarget.exists_theory_eq (A := HigherBord.PBordFrGamma n n) (C := C)
    (k := op (zeroIndex n)) (c := Δ)
  refine ⟨fun g Z => SmallTarget.theory (j Z) (smulApp _
    (symmMonoidalFun (HigherBord.PBordFrGamma n n) (B Z)).core g (Y Z)), fun B' j' g Y' =>
      SmallTarget.theory_smulApp_congr _ (h _) g, fun a ha => funext fun g => funext fun Z => ?_⟩
  exact (congrArg (a g) (h Z)).symm.trans (ha _ _ g _)

/-- The structure maps of the n-uple simplicial space of symmetric monoidal functors are
equivariant. -/
theorem map_equivariant {k k' : (Fin n → SimplexCategory)ᵒᵖ} (f : k ⟶ k') :
    IsModHom G ((symmMonoidalFun A B).map f) :=
  symmMonoidalFun.isModHom_map G A B f

/-- A natural transformation that is constant on the orbits of the group is an object of the
space of symmetric monoidal functors fixed by every vertex of the group. -/
theorem smul_ofNatTrans_of_invariant (F : A ⟶ B)
    (hF : ∀ (m : SegalGamma) (k : (Fin n → SimplexCategory)ᵒᵖ) (c : SimplexCategoryᵒᵖ)
      (g : G.obj c) (x : ((A.obj m).obj k).obj c),
      ((F.app m).app k).app c (smulApp G ((A.obj m).obj k) g x) = ((F.app m).app k).app c x)
    (g : G _⦋0⦌) :
    smulApp G (symmMonoidalFun A B).core g (symmMonoidalFun.ofNatTrans F) =
      symmMonoidalFun.ofNatTrans F :=
  symmMonoidalFun.smul_ofNatTrans G A B F hF g

/-- The transposition of the two booleans moves the identity functor of the constant object on
the booleans. -/
theorem swap_smul_ofNatTrans_ne (n : ℕ) :
    smulApp (discreteSSet (Equiv.Perm Bool))
        (symmMonoidalFun (constGamma n Bool) (constGamma n Bool)).core
        (discreteSSet.ofPoint _ (Equiv.swap true false))
        (symmMonoidalFun.ofNatTrans (𝟙 (constGamma n Bool))) ≠
      symmMonoidalFun.ofNatTrans (𝟙 (constGamma n Bool)) :=
  HigherCat.swap_smul_ofNatTrans_ne n

/-- The transposition of the two booleans fixes the functor of the constant object on the
booleans that is constant at a boolean. -/
theorem swap_smul_const_eq (n : ℕ) (b : Bool) :
    smulApp (discreteSSet (Equiv.Perm Bool))
        (symmMonoidalFun (constGamma n Bool) (constGamma n Bool)).core
        (discreteSSet.ofPoint _ (Equiv.swap true false))
        (symmMonoidalFun.ofNatTrans ((Functor.const SegalGamma).map
          ((Functor.const (Fin n → SimplexCategory)ᵒᵖ).map (discreteSSetMap fun _ : Bool => b)))) =
      symmMonoidalFun.ofNatTrans ((Functor.const SegalGamma).map
          ((Functor.const (Fin n → SimplexCategory)ᵒᵖ).map (discreteSSetMap fun _ : Bool => b))) :=
  symmMonoidalFun.smul_ofNatTrans _ (constGamma n Bool) (constGamma n Bool) _
    (fun _ _ _ _ _ => rfl) _

end HigherCat.MonoidalFunActionSanity
