/-
The action of a simplicial group on the space of symmetric monoidal functors out of an object
on which it acts, and the action of the orthogonal group on framed field theories.
-/
import Canon.Bordism.Higher.FramedAction
import Canon.HigherCat.MonoidalFun
import Canon.Lemmas.HigherCat.Equivariant

/-!
# The action of the orthogonal group on framed field theories

Let a simplicial group `G` act on every level of every value of a functor `A` from Segal's
category `Γ` to n-uple simplicial spaces, all structure maps being equivariant. Then `G` acts on
every level of the n-uple simplicial space `HigherCat.symmMonoidalFun A B` of symmetric monoidal
functors from `A` to any `B`, a simplex `g` of `G` sending a functor `Z` to `x ↦ Z (g⁻¹ • x)`:
this is the helper `HigherCat.symmMonoidalFun.modObj`. For the orthogonal group acting on the
framed bordisms through the framings it gives, at level zero, the action of the orthogonal group
on the space of framed field theories, `HigherBord.PBordFrGamma.symmMonoidalFunModObj`.

The other helpers are `HigherCat.actionTwist`, the self-map `(x, a, k) ↦ (γ(k)⁻¹ • x, a, k)` of a
product, `HigherCat.CoherentFamily.translate`, the precomposition of a family of maps with it,
`HigherCat.coherentNat.modObj`, the resulting action on homotopy coherent natural
transformations out of a diagram on which the group acts, and `HigherCat.tensorLeftModObj`, the
action on a product through its first factor.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

universe u

namespace HigherCat

section Twist

variable (G : SSet.{u}) [GrpObj G] (P : SSet.{u}) [ModObj G P] (A : SSet.{u}) {K : SSet.{u}}

/-- The self-map of the product `P ⊗ A ⊗ K` attached to a map `γ : K ⟶ G` to a simplicial group
acting on `P`: the inverse of the value of `γ` at the last coordinate acts on the first
coordinate, and the other two coordinates are kept. -/
def actionTwist (γ : K ⟶ G) : P ⊗ A ⊗ K ⟶ P ⊗ A ⊗ K where
  app c := ↾fun x => (smulApp G P (invApp G (γ.app c x.2.2)) x.1, x.2)
  naturality c c' θ := by
    ext x
    refine Prod.ext ?_ rfl
    change smulApp G P (invApp G (γ.app c' (K.map θ x.2.2))) (P.map θ x.1) =
      P.map θ (smulApp G P (invApp G (γ.app c x.2.2)) x.1)
    rw [map_smulApp, map_invApp]
    congr 2
    exact congrArg (fun f => f x.2.2) (γ.naturality θ)

variable {P} in
/-- An equivariant map in the first coordinate commutes with the twists. -/
theorem whiskerRight_actionTwist {P' : SSet.{u}} [ModObj G P'] (f : P ⟶ P') [IsModHom G f]
    (γ : K ⟶ G) :
    f ▷ (A ⊗ K) ≫ actionTwist G P' A γ = actionTwist G P A γ ≫ f ▷ (A ⊗ K) := by
  refine NatTrans.ext (funext fun c => ?_)
  ext x
  refine Prod.ext ?_ rfl
  exact (((isModHom_iff_smulApp G P P' f).1 inferInstance) c _ x.1).symm

/-- A reparametrisation of the last coordinate commutes with the twists. -/
theorem whiskerLeft_whiskerLeft_actionTwist {K' : SSet.{u}} (κ : K' ⟶ K) (γ : K ⟶ G) :
    P ◁ (A ◁ κ) ≫ actionTwist G P A γ = actionTwist G P A (κ ≫ γ) ≫ P ◁ (A ◁ κ) :=
  rfl

/-- The twist attached to the unit is the identity. -/
theorem actionTwist_one : actionTwist G P A (toUnit K ≫ MonObj.one) = 𝟙 _ := by
  refine NatTrans.ext (funext fun c => ?_)
  ext x
  refine Prod.ext ?_ rfl
  change smulApp G P (invApp G (oneApp G c)) x.1 = x.1
  rw [invApp_oneApp, oneApp_smulApp]

/-- The twist attached to a product is the composite of the twists, the first factor first. -/
theorem actionTwist_mul (γ₁ γ₂ : K ⟶ G) :
    actionTwist G P A (lift γ₁ γ₂ ≫ MonObj.mul) =
      actionTwist G P A γ₁ ≫ actionTwist G P A γ₂ := by
  refine NatTrans.ext (funext fun c => ?_)
  ext x
  refine Prod.ext ?_ rfl
  change smulApp G P (invApp G (mulApp G (γ₁.app c x.2.2) (γ₂.app c x.2.2))) x.1 =
    smulApp G P (invApp G (γ₂.app c x.2.2)) (smulApp G P (invApp G (γ₁.app c x.2.2)) x.1)
  rw [invApp_mulApp_rev, mulApp_smulApp]

end Twist

section Translate

variable {D : Type} [SmallCategory D] (G : SSet.{u}) [GrpObj G] {F C : D ⥤ SSet.{u}}
  [∀ d, ModObj G (F.obj d)] {K : SSet.{u}}

/-- The translate of a family of maps `F(d₀) × Δ[n] × K ⟶ C(dₙ)` by a map `γ : K ⟶ G` to a
simplicial group acting on the values of `F`: the inverse of the value of `γ` at the parameter
acts on the coordinate in `F(d₀)` before the family is applied. -/
def CoherentFamily.translate (γ : K ⟶ G) (φ : CoherentFamily F C K) : CoherentFamily F C K :=
  fun n σ => actionTwist G (F.obj σ.left) Δ[n] γ ≫ φ n σ

theorem CoherentFamily.IsCoherent.translate [∀ (d d' : D) (f : d ⟶ d'), IsModHom G (F.map f)]
    (γ : K ⟶ G) {φ : CoherentFamily F C K} (h : φ.IsCoherent) :
    (φ.translate G γ).IsCoherent := by
  intro k n θ σ
  have e := whiskerRight_actionTwist G Δ[k]
    (F.map (σ.map (homOfLE (Fin.zero_le (θ.toOrderHom 0))))) γ
  exact (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) e).trans (Category.assoc _ _ _))))).trans (Category.assoc _ _ _)).trans
      (congrArg (actionTwist G (F.obj σ.left) Δ[k] γ ≫ ·)
        ((Category.assoc _ _ _).trans (h k n θ σ)))

theorem CoherentFamily.translate_comap {K' : SSet.{u}} (κ : K' ⟶ K) (γ : K ⟶ G)
    (φ : CoherentFamily F C K) :
    (φ.translate G γ).comap κ = (φ.comap κ).translate G (κ ≫ γ) := by
  funext n σ
  simp only [CoherentFamily.translate, CoherentFamily.comap]
  rw [← Category.assoc, whiskerLeft_whiskerLeft_actionTwist, Category.assoc]

theorem CoherentFamily.translate_one (φ : CoherentFamily F C K) :
    φ.translate G (toUnit K ≫ MonObj.one) = φ := by
  funext n σ
  simp only [CoherentFamily.translate, actionTwist_one, Category.id_comp]

theorem CoherentFamily.translate_mul (γ₁ γ₂ : K ⟶ G) (φ : CoherentFamily F C K) :
    φ.translate G (lift γ₁ γ₂ ≫ MonObj.mul) = (φ.translate G γ₂).translate G γ₁ := by
  funext n σ
  simp only [CoherentFamily.translate, actionTwist_mul, Category.assoc]

end Translate

section Action

variable {D : Type} [SmallCategory D] (G : SSet.{u}) [GrpObj G] (F C : D ⥤ SSet.{u})
  [∀ d, ModObj G (F.obj d)] [∀ (d d' : D) (f : d ⟶ d'), IsModHom G (F.map f)]

/-- The action of a simplicial group `G` on the simplicial set of homotopy coherent natural
transformations from `F` to `C`, induced by an action of `G` on the diagram `F`: an action on
every value of `F` for which the structure maps of `F` are equivariant. An `m`-simplex `g` of
`G`, seen as a map from the standard `m`-simplex to `G`, sends a coherent family `φ` with
parameters in the standard `m`-simplex to its translate, the family `x ↦ φ (g⁻¹ • x)`. -/
abbrev coherentNat.modObj : ModObj G (coherentNat F C) where
  smul :=
    { app := fun Δ => ↾fun x =>
        ⟨x.2.1.translate G (SSet.yonedaEquiv.symm x.1), x.2.2.translate G _⟩
      naturality := fun Δ Δ' f => by
        ext x
        refine Subtype.ext ?_
        change (x.2.1.comap (SSet.stdSimplex.map f.unop)).translate G
            (SSet.yonedaEquiv.symm (G.map f x.1)) =
          (x.2.1.translate G (SSet.yonedaEquiv.symm x.1)).comap (SSet.stdSimplex.map f.unop)
        rw [CoherentFamily.translate_comap, SSet.yonedaEquiv_symm_naturality_left]
        rfl }
  one_smul := by
    refine NatTrans.ext (funext fun Δ => ?_)
    ext x
    refine Subtype.ext ?_
    change x.2.1.translate G (SSet.yonedaEquiv.symm ((MonObj.one (X := G)).app Δ x.1)) = x.2.1
    rw [← SSet.yonedaEquiv_symm_comp]
    exact (congrArg (fun γ => x.2.1.translate G (γ ≫ MonObj.one)) (toUnit_unique _ _)).trans
      (CoherentFamily.translate_one G x.2.1)
  mul_smul := by
    refine NatTrans.ext (funext fun Δ => ?_)
    ext x
    refine Subtype.ext ?_
    change x.2.1.translate G (SSet.yonedaEquiv.symm ((MonObj.mul (X := G)).app Δ x.1)) =
      (x.2.1.translate G (SSet.yonedaEquiv.symm x.1.2)).translate G (SSet.yonedaEquiv.symm x.1.1)
    rw [← SSet.yonedaEquiv_symm_comp]
    have : (SSet.yonedaEquiv.symm x.1 : _ ⟶ G ⊗ G) =
        lift (SSet.yonedaEquiv.symm x.1.1) (SSet.yonedaEquiv.symm x.1.2) := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply]
      refine Prod.ext ?_ ?_
      · exact (SSet.yonedaEquiv.apply_symm_apply x.1.1).symm.trans
          ((congrArg SSet.yonedaEquiv (lift_fst _ _).symm).trans (SSet.yonedaEquiv_comp _ _))
      · exact (SSet.yonedaEquiv.apply_symm_apply x.1.2).symm.trans
          ((congrArg SSet.yonedaEquiv (lift_snd _ _).symm).trans (SSet.yonedaEquiv_comp _ _))
    rw [this]
    exact CoherentFamily.translate_mul G _ _ x.2.1

end Action

section Product

variable (G : SSet.{u}) [MonObj G] (P Q : SSet.{u}) [ModObj G P]

/-- The action of a simplicial monoid on a product through its action on the first factor. -/
abbrev tensorLeftModObj : ModObj G (P ⊗ Q) where
  smul :=
    { app := fun c => ↾fun x => (smulApp G P x.1 x.2.1, x.2.2)
      naturality := fun c c' θ => by
        ext x
        exact Prod.ext (map_smulApp G P θ x.1 x.2.1).symm rfl }
  one_smul := by
    refine NatTrans.ext (funext fun c => ?_)
    ext x
    exact Prod.ext (oneApp_smulApp G P x.2.1) rfl
  mul_smul := by
    refine NatTrans.ext (funext fun c => ?_)
    ext x
    exact Prod.ext (mulApp_smulApp G P x.1.1 x.1.2 x.2.1) rfl

variable {P} in
/-- The product of an equivariant map with any map is equivariant for the actions through the
first factors. -/
theorem isModHom_tensorHom {P' Q' : SSet.{u}} [ModObj G P'] (f : P ⟶ P') [IsModHom G f]
    (q : Q ⟶ Q') :
    letI := tensorLeftModObj G P Q
    letI := tensorLeftModObj G P' Q'
    IsModHom G (f ⊗ₘ q) := by
  let _ := tensorLeftModObj G P Q
  let _ := tensorLeftModObj G P' Q'
  refine (isModHom_iff_smulApp G _ _ _).2 fun c g x => ?_
  exact Prod.ext (((isModHom_iff_smulApp G P P' f).1 inferInstance) c g x.1) rfl

end Product

section MonoidalFun

variable {n : ℕ} (G : SSet.{u}) [GrpObj G] (A B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
  [∀ (m : SegalGamma) (k : (Fin n → SimplexCategory)ᵒᵖ), ModObj G ((A.obj m).obj k)]
  [∀ (m : SegalGamma) (k k' : (Fin n → SimplexCategory)ᵒᵖ) (g : k ⟶ k'),
    IsModHom G ((A.obj m).map g)]
  [∀ (m m' : SegalGamma) (f : m ⟶ m') (k : (Fin n → SimplexCategory)ᵒᵖ),
    IsModHom G ((A.map f).app k)]

/-- The action of a simplicial group `G` on the level `k` of the n-uple simplicial space of
symmetric monoidal functors from `A` to `B`, induced by an action of `G` on `A`: an action on
every level of every value of `A` for which all the structure maps of `A` are equivariant. The
group acts on the source diagram `(⟨m⟩, l) ↦ A⟨m⟩_l × Θ(k)_l`, where `Θ(k)` is the walking cell
of multi-index `k`, through the first factor, and a simplex `g` of `G` sends a homotopy coherent
natural transformation `Z` out of this diagram to `x ↦ Z (g⁻¹ • x)`: the inverse of the value of
`g` at the parameter acts on the source before `Z` is applied. -/
abbrev symmMonoidalFun.modObj (k : (Fin n → SimplexCategory)ᵒᵖ) :
    ModObj G ((symmMonoidalFun A B).obj k) :=
  letI : ∀ d, ModObj G ((Functor.uncurry.obj A ⊗
      (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ ⋙
        (NUpleSimplicialSpace.cell.{u} n).obj k.unop)).obj d) :=
    fun d => tensorLeftModObj G ((A.obj d.1).obj d.2) _
  letI : ∀ (d d' : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) (f : d ⟶ d'),
      IsModHom G ((Functor.uncurry.obj A ⊗
        (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ ⋙
          (NUpleSimplicialSpace.cell.{u} n).obj k.unop)).map f) :=
    fun d d' f => isModHom_tensorHom G _ ((A.map f.1).app d.2 ≫ (A.obj d'.1).map f.2) _
  coherentNat.modObj G _ _

/-- A simplicial group acting on `A` acts on every level of the n-uple simplicial space of
symmetric monoidal functors out of `A`. -/
instance symmMonoidalFun.modObj.instObj (k : (Fin n → SimplexCategory)ᵒᵖ) :
    ModObj G ((symmMonoidalFun A B).obj k) :=
  symmMonoidalFun.modObj G A B k

/-- A simplicial group acting on `A` acts on the space of symmetric monoidal functors out of
`A`. -/
instance symmMonoidalFun.modObj.instCore : ModObj G (symmMonoidalFun A B).core :=
  symmMonoidalFun.modObj G A B (op (zeroIndex n))

end MonoidalFun

end HigherCat

namespace HigherBord

open HigherCat

/-- The action of the orthogonal group `O(n)` on the space of framed field theories of dimension
`n` with values in `C`, the space of symmetric monoidal functors from the framed bordisms to
`C`: the action of the simplicial group of `O(n)` that is induced by its action
`HigherBord.PBordFrGamma.mod` on the framed bordisms, which changes the framings. A simplex `g`
of the group sends a functor `Z` to `x ↦ Z (g⁻¹ • x)`. Here `C` is small, its spaces being
simplicial sets in the universe of the framed bordisms; the construction
`HigherCat.symmMonoidalFun.modObj` beneath it works in every universe.

See more: lurie-classification-tft-cobordism-hypothesis p.44
See more: lurie-classification-tft-cobordism-hypothesis p.43
Convention: O(n) enters as its singular simplicial group, acting on the left; field theories form level zero of the functor space; a standard size setting: C is any small Γ-object (its simplicial sets lie in the bordisms' universe), as all (∞,n)-categories are in Remark 2.4.2. -/
noncomputable abbrev PBordFrGamma.symmMonoidalFunModObj (n : ℕ)
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) :
    ModObj (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ))
      (symmMonoidalFun (PBordFrGamma n n) C).core :=
  symmMonoidalFun.modObj
      (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ))
      (PBordFrGamma n n) C (op (zeroIndex n))

/-- The orthogonal group acts on the space of framed field theories. -/
noncomputable instance PBordFrGamma.symmMonoidalFunModObj.instCore (n : ℕ)
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) :
    ModObj (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ))
      (symmMonoidalFun (PBordFrGamma n n) C).core :=
  PBordFrGamma.symmMonoidalFunModObj n C

end HigherBord
