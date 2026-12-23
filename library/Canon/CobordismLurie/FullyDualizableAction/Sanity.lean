import Canon.CobordismLurie.FullyDualizableAction
import Canon.CobordismLurie.AnyUniverse.Sanity
import Canon.HigherCat.DualizableCore.Sanity
import Canon.Lemmas.CobordismLurie.FullyDualizableAction.Indiscrete
import Canon.Lemmas.HigherCat.BorelDerived
import Canon.Lemmas.HigherCat.Cylinder
import Canon.Lemmas.HigherCat.Equivariant
import Canon.Lemmas.HigherCat.GammaMonoidComplete
import Canon.Lemmas.HigherCat.ModExamples
import Canon.Lemmas.HigherCat.UnitCell

/-!
# Tests for the action of `O(n)` on fully dualizable objects

Equivalence over a space.

* Equivalent spaces with an action have the same components over those of the base, and the vertices
  of the group act in the same way on them.
* Homotopic maps to the base give equivalent spaces; the homotopy need not respect the action.

The action.

* The action on framed theories is one along every weak equivalence to the fully dualizable
  objects that is evaluation at the point.
* It is unique up to equivalence over the fully dualizable objects, and every space equivalent to it
  is the action too: its product with the universal space, on which the group acts freely, and the
  same space with a homotopic map.
* Its values are those of the source: an orthogonal matrix sends the value of a theory at the point
  to the value at the point with the framing changed by the inverse matrix.
* In dimension one, with an abelian group as target, the reflection sends an element to its
  negative. So for the integers the trivial action on the fully dualizable objects is not the
  action, nor are the framed theories when `1` is added to their values.
* For an indiscrete target the action exists in every dimension `n ≥ 1`, and it is any weakly
  contractible space with an action, such as a point or the universal space.
-/

namespace CobordismLurie

namespace FullyDualizableActionSanity

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open HigherCat HigherBord

universe w

/-- The orthogonal group `O(n)` as a simplicial group in the universe of the target. -/
abbrev orthogonal (n : ℕ) : SSet.{w} :=
  liftSSet (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ))

/-! ### Equivalence over a space -/

section Over

variable {G Y : SSet.{w}} [MonObj G]

/-- A vertex of `G` carries two vertices in one component to one component. -/
theorem π₀_mk_smulApp_eq {X : SSet.{w}} [ModObj G X] (g : G _⦋0⦌) {x y : X _⦋0⦌}
    (h : SSet.π₀.mk x = SSet.π₀.mk y) :
    SSet.π₀.mk (smulApp G X g x) = SSet.π₀.mk (smulApp G X g y) := by
  have k (x : X _⦋0⦌) : (lift (SSet.const g) (𝟙 X) ≫ ModObj.smul (M := G)).app (op ⦋0⦌) x =
      smulApp G X g x := by
    refine congrArg (fun a : G _⦋0⦌ => smulApp G X a x) ?_
    change G.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op g = g
    rw [SimplexCategory.const_eq_id, op_id, CategoryTheory.Functor.map_id]
    rfl
  have := congrArg (SSet.mapπ₀ (lift (SSet.const g) (𝟙 X) ≫ ModObj.smul (M := G))) h
  rwa [SSet.mapπ₀_mk, SSet.mapπ₀_mk, k, k] at this

/-- Between spaces that are equivalent over `Y` there is a bijection of the components, over those
of `Y`, that the vertices of `G` respect. -/
theorem exists_equiv_π₀_of_areEquivalentOver {P Q : Σ A : Mod SSet.{w} G, A.X ⟶ Y}
    (h : AreEquivalentOver P Q) :
    ∃ φ : SSet.π₀ P.1.X ≃ SSet.π₀ Q.1.X, (∀ c, SSet.mapπ₀ Q.2 (φ c) = SSet.mapπ₀ P.2 c) ∧
      ∀ (g : G _⦋0⦌) (a : P.1.X _⦋0⦌) (b : Q.1.X _⦋0⦌), φ (SSet.π₀.mk a) = SSet.π₀.mk b →
        φ (SSet.π₀.mk (smulApp G P.1.X g a)) = SSet.π₀.mk (smulApp G Q.1.X g b) := by
  induction h with
  | rel P Q h =>
    obtain ⟨f, hf, h⟩ := h
    refine ⟨Equiv.ofBijective _ hf.bijective_mapπ₀, fun c => ?_, fun g a b hab => ?_⟩
    · induction c with | _ x => exact congrArg (fun k => SSet.π₀.mk (k.app (op ⦋0⦌) x)) h
    · exact (congrArg SSet.π₀.mk ((isModHom_iff_smulApp G P.1.X Q.1.X f.hom).1 f.isModHom
        (op ⦋0⦌) g a)).trans (π₀_mk_smulApp_eq g hab)
  | refl P => exact ⟨Equiv.refl _, fun _ => rfl, fun g _ _ => π₀_mk_smulApp_eq g⟩
  | symm P Q _ ih =>
    obtain ⟨φ, h₁, h₂⟩ := ih
    refine ⟨φ.symm, fun c => ?_, fun g a b hab => ?_⟩
    · rw [← h₁, φ.apply_symm_apply]
    · rw [φ.symm_apply_eq] at hab ⊢
      exact (h₂ g b a hab.symm).symm
  | trans P Q R _ _ ih ih' =>
    obtain ⟨φ, h₁, h₂⟩ := ih
    obtain ⟨ψ, h₃, h₄⟩ := ih'
    refine ⟨φ.trans ψ, fun c => (h₃ _).trans (h₁ c), fun g a b hab => ?_⟩
    obtain ⟨c, hc⟩ := SSet.π₀.mk_surjective (φ (SSet.π₀.mk a))
    exact (congrArg ψ (h₂ g a c hc.symm)).trans (h₄ g c b ((congrArg ψ hc).trans hab))

/-- An equivariant weak equivalence `f` makes its source equivalent to its target over `Y`. -/
theorem areEquivalentOver_comp {A B : Mod SSet.{w} G} (f : A ⟶ B)
    (hf : IsEquivariantWeakEquivalence f) (e : B.X ⟶ Y) :
    AreEquivalentOver ⟨A, f.hom ≫ e⟩ ⟨B, e⟩ :=
  .rel _ _ ⟨f, hf, rfl⟩

/-- The product of a space with an action and the interval, on which nothing acts. -/
def cylinder (A : Mod SSet.{w} G) : Mod SSet.{w} G :=
  letI : ModObj G (Δ[1] : SSet.{w}) := (ModExamples.trivialAction G Δ[1]).mod
  { X := A.X ⊗ Δ[1]
    mod := tensorModObj G A.X Δ[1] }

/-- The inclusion of a space at the start of its cylinder is a weak equivalence. -/
theorem isWeakEquivalence_ι₀ (X : SSet.{w}) : IsWeakEquivalence (SSet.ι₀ : X ⟶ X ⊗ Δ[1]) :=
  ((isWeakEquivalence_ι₁ X).of_comp_left (g := fst X Δ[1])
    (by rw [SSet.ι₁_fst]; exact isWeakEquivalence_id _)).of_comp_right
      (by rw [SSet.ι₀_fst]; exact isWeakEquivalence_id _)

/-- A homotopy between two maps to `Y` makes a space with an action equivalent to itself over `Y`,
though the homotopy need not respect the action. -/
theorem areEquivalentOver_of_homotopy (A : Mod SSet.{w} G) (H : A.X ⊗ Δ[1] ⟶ Y) :
    AreEquivalentOver ⟨A, SSet.ι₀ ≫ H⟩ ⟨A, SSet.ι₁ ≫ H⟩ := by
  let i₀ : A ⟶ cylinder A :=
    { hom := SSet.ι₀
      isModHom := (isModHom_iff_smulApp G A.X (cylinder A).X _).2 fun _ _ _ => rfl }
  let i₁ : A ⟶ cylinder A :=
    { hom := SSet.ι₁
      isModHom := (isModHom_iff_smulApp G A.X (cylinder A).X _).2 fun _ _ _ => rfl }
  exact (areEquivalentOver_comp i₀ (isWeakEquivalence_ι₀ A.X) H).trans _ _ _
    ((areEquivalentOver_comp i₁ (isWeakEquivalence_ι₁ A.X) H).symm _ _)

end Over

/-! ### The action on the fully dualizable objects -/

section Action

variable {n : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n}
  {hC : IsSymmetricMonoidalComplete C} {A B : Mod SSet.{w} (orthogonal n)}
  {e : A.X ⟶ (fullyDualizableCore C hC : SSet.{w})}

/-- A weak equivalence from framed theories to the fully dualizable objects that is evaluation at
the point makes the action on theories the action on those objects. -/
theorem isFullyDualizableAction_of_evaluation (hn : 1 ≤ n)
    (φ : (framedTheoriesMod n C).X ⟶ (fullyDualizableCore C hC : SSet.{w}))
    (hι : φ ≫ (fullyDualizableCore C hC).ι = liftedEvalPoint n C) (hφ : IsWeakEquivalence φ) :
    IsFullyDualizableAction C hC (framedTheoriesMod n C) φ :=
  ⟨hn, hφ, hι ▸ .refl _⟩

/-- Any two such actions are equivalent over the fully dualizable objects. -/
theorem areEquivalentOver_of_isFullyDualizableAction
    {e' : B.X ⟶ (fullyDualizableCore C hC : SSet.{w})} (h : IsFullyDualizableAction C hC A e)
    (h' : IsFullyDualizableAction C hC B e') :
    AreEquivalentOver ⟨A, e ≫ (fullyDualizableCore C hC).ι⟩
      ⟨B, e' ≫ (fullyDualizableCore C hC).ι⟩ :=
  (h.2.2.symm _ _).trans _ _ _ h'.2.2

/-- An equivariant weak equivalence over the fully dualizable objects carries the action back and
forth: only the equivalence class of the space with an action matters. -/
theorem isFullyDualizableAction_comp_iff (f : B ⟶ A) (hf : IsEquivariantWeakEquivalence f) :
    IsFullyDualizableAction C hC B (f.hom ≫ e) ↔ IsFullyDualizableAction C hC A e := by
  have h : AreEquivalentOver ⟨B, (f.hom ≫ e) ≫ (fullyDualizableCore C hC).ι⟩
      ⟨A, e ≫ (fullyDualizableCore C hC).ι⟩ := by
    rw [Category.assoc]
    exact areEquivalentOver_comp f hf _
  exact ⟨fun ⟨hn, he, k⟩ => ⟨hn, hf.of_comp_left he, k.trans _ _ _ h⟩,
    fun ⟨hn, he, k⟩ => ⟨hn, hf.comp he, k.trans _ _ _ (h.symm _ _)⟩⟩

/-- The product with the universal space, on which the group acts freely, carries the same action:
a free action is one on the fully dualizable objects too. -/
theorem isFullyDualizableAction_freeResolution (h : IsFullyDualizableAction C hC A e) :
    IsFullyDualizableAction C hC (ModExamples.freeResolution A)
      ((ModExamples.freeResolutionProj A).hom ≫ e) :=
  (isFullyDualizableAction_comp_iff (ModExamples.freeResolutionProj A)
    (borelHomotopyColimit.isWeakEquivalence_fst_universalSpace (orthogonal n) A.X)).2 h

/-- The map to the fully dualizable objects matters up to homotopy only. -/
theorem isFullyDualizableAction_of_homotopy
    (H : A.X ⊗ Δ[1] ⟶ (fullyDualizableCore C hC : SSet.{w}))
    (h : IsFullyDualizableAction C hC A (SSet.ι₀ ≫ H)) :
    IsFullyDualizableAction C hC A (SSet.ι₁ ≫ H) :=
  ⟨h.1, (isWeakEquivalence_ι₁ _).comp ((isWeakEquivalence_ι₀ _).of_comp_left h.2.1),
    h.2.2.trans _ _ _ (areEquivalentOver_of_homotopy A (H ≫ (fullyDualizableCore C hC).ι))⟩

/-- An action by `O(0)` is none: the source takes `n ≥ 1`. -/
theorem not_isFullyDualizableAction_zero {C : SegalGamma ⥤ NUpleSimplicialSpace.{w} 0}
    {hC : IsSymmetricMonoidalComplete C} (A : Mod SSet.{w} (orthogonal 0))
    (e : A.X ⟶ (fullyDualizableCore C hC : SSet.{w})) : ¬ IsFullyDualizableAction C hC A e :=
  fun h => absurd h.1 (by omega)

/-- The map to the fully dualizable objects meets every component of them, and only one component
lies over each. -/
theorem bijective_mapπ₀ (h : IsFullyDualizableAction C hC A e) :
    Function.Bijective (SSet.mapπ₀ e) :=
  h.2.1.bijective_mapπ₀

/-- The components of `A` correspond to those of the framed theories.  A vertex `a` in the component
of the theory `Z` lies over the value of `Z` at the point, up to equivalence, and a matrix `g` sends
it over the value at the point with the framing changed by `g⁻¹`: the action is the one through the
framings. -/
theorem exists_equiv_π₀ (h : IsFullyDualizableAction C hC A e) :
    ∃ φ : SSet.π₀ (framedTheoriesMod n C).X ≃ SSet.π₀ A.X,
      ∀ (Z : (symmMonoidalFun (liftGamma.{w} (PBordFrGamma n n)) C).Obj) (a : A.X _⦋0⦌),
        φ (SSet.π₀.mk Z) = SSet.π₀.mk a →
          SSet.π₀.mk ((e ≫ (fullyDualizableCore C hC).ι).app (op ⦋0⦌) a) =
              SSet.π₀.mk ((liftedEvalPoint n C).app (op ⦋0⦌) Z) ∧
            ∀ g : Matrix.orthogonalGroup (Fin n) ℝ,
              SSet.π₀.mk ((e ≫ (fullyDualizableCore C hC).ι).app (op ⦋0⦌)
                  (smulApp (orthogonal n) A.X (ULift.up (ContinuousMap.const _ g)) a)) =
                SSet.π₀.mk ((symmMonoidalFun.evalObj (A := liftGamma.{w} (PBordFrGamma n n)) C
                  (ULift.up (StableStrTuple.rotate (ContinuousMap.const (ExtSimplex 0) g⁻¹)
                    (PBordFrGamma.point n)))).app (op ⦋0⦌) Z) := by
  obtain ⟨φ, h₁, h₂⟩ := exists_equiv_π₀_of_areEquivalentOver h.2.2
  refine ⟨φ, fun Z a ha => ⟨(congrArg _ ha.symm).trans (h₁ _), fun g => ?_⟩⟩
  refine (congrArg _ (h₂ _ _ _ ha).symm).trans ((h₁ _).trans (congrArg SSet.π₀.mk ?_))
  exact AnyUniverseSanity.liftedEvalPoint_smul n C g _ Z

end Action

/-! ### Abelian groups in dimension one -/

section Group

/-- With values in an abelian group, in dimension one, the reflection of the line sends an element
to its negative. -/
theorem toElement_add_smul_neg_eq_zero (M : Type) [AddCommGroup M]
    (hM : IsSymmetricMonoidalComplete ((gammaConst 1).obj (AddCommMonCat.of M)))
    {A : Mod SSet.{0} (orthogonal 1)} {e : A.X ⟶ (fullyDualizableCore _ hM : SSet.{0})}
    (h : IsFullyDualizableAction _ hM A e) (a : A.X _⦋0⦌) :
    gammaConst.toElement ((e ≫ (fullyDualizableCore _ hM).ι).app (op ⦋0⦌) a) +
      gammaConst.toElement ((e ≫ (fullyDualizableCore _ hM).ι).app (op ⦋0⦌)
        (smulApp (orthogonal 1) A.X (ULift.up (ContinuousMap.const _ (-1))) a)) = 0 := by
  obtain ⟨φ, h₁, h₂⟩ := exists_equiv_π₀_of_areEquivalentOver h.2.2
  obtain ⟨Z, hZ⟩ := SSet.π₀.mk_surjective (φ.symm (SSet.π₀.mk a))
  rw [φ.eq_symm_apply] at hZ
  have k (b : A.X _⦋0⦌) (Y : (framedTheoriesMod 1 _).X _⦋0⦌)
      (h : φ (SSet.π₀.mk Y) = SSet.π₀.mk b) :
      gammaConst.toElement ((e ≫ (fullyDualizableCore _ hM).ι).app (op ⦋0⦌) b) =
        gammaConst.toElement ((liftedEvalPoint 1 _).app (op ⦋0⦌) Y) :=
    congrFun (congrArg (π₀DiscreteEquiv (Fin 1 → M)) ((congrArg _ h.symm).trans (h₁ _))) 0
  exact (congrArg₂ (· + ·) (k _ _ hZ) (k _ _ (h₂ _ _ _ hZ))).trans
    (AnyUniverseSanity.liftedEvalPoint_add_smul_neg Z)

/-- So for the integers the fully dualizable objects with the trivial action are not the action:
the reflection moves `1` to `-1`. -/
theorem not_isFullyDualizableAction_trivialAction
    (hM : IsSymmetricMonoidalComplete ((gammaConst 1).obj (AddCommMonCat.of ℤ))) :
    ¬ IsFullyDualizableAction _ hM
      (ModExamples.trivialAction (orthogonal 1) (fullyDualizableCore _ hM : SSet.{0})) (𝟙 _) := by
  intro h
  have h₁ : gammaConst.ofElement 1 (op (zeroIndex 1)) (1 : ℤ) ∈
      (fullyDualizableCore _ hM).obj (op ⦋0⦌) := by
    have htop : fullyDualizableCore ((gammaConst 1).obj (AddCommMonCat.of ℤ)) hM = ⊤ :=
      fullyDualizableCore_monoidGamma_int 1
    rw [htop]
    trivial
  have h₂ : (1 : ℤ) + 1 = 0 := toElement_add_smul_neg_eq_zero ℤ hM h ⟨_, h₁⟩
  omega

/-- Over the integers, evaluation at the point followed by the addition of `1` does not give the
action either: the reflection would send `v + 1` to `-v + 1`. -/
theorem exists_not_isFullyDualizableAction_shift
    (hM : IsSymmetricMonoidalComplete ((gammaConst 1).obj (AddCommMonCat.of ℤ))) :
    ∃ e : (framedTheoriesMod 1 ((gammaConst 1).obj (AddCommMonCat.of ℤ))).X ⟶
        (fullyDualizableCore _ hM : SSet.{0}),
      (∀ Z, gammaConst.toElement ((e ≫ (fullyDualizableCore _ hM).ι).app (op ⦋0⦌) Z) =
        gammaConst.toElement ((liftedEvalPoint 1 _).app (op ⦋0⦌) Z) + 1) ∧
      ¬ IsFullyDualizableAction _ hM (framedTheoriesMod 1 _) e := by
  have htop : fullyDualizableCore ((gammaConst 1).obj (AddCommMonCat.of ℤ)) hM = ⊤ :=
    fullyDualizableCore_monoidGamma_int 1
  let s : (((gammaConst 1).obj (AddCommMonCat.of ℤ)).obj (1 : ℕ)).core ⟶
      (((gammaConst 1).obj (AddCommMonCat.of ℤ)).obj (1 : ℕ)).core :=
    discrete.map (X := Fin 1 → ℤ) (Y := Fin 1 → ℤ) (↾fun v i => v i + 1)
  let e : (framedTheoriesMod 1 ((gammaConst 1).obj (AddCommMonCat.of ℤ))).X ⟶
      (fullyDualizableCore _ hM : SSet.{0}) :=
    SSet.Subcomplex.lift (liftedEvalPoint 1 _ ≫ s) (by rw [htop]; exact le_top)
  have he : ∀ Z, gammaConst.toElement ((e ≫ (fullyDualizableCore _ hM).ι).app (op ⦋0⦌) Z) =
      gammaConst.toElement ((liftedEvalPoint 1 _).app (op ⦋0⦌) Z) + 1 := fun Z => rfl
  refine ⟨e, he, fun h => ?_⟩
  let Z : (symmMonoidalFun (liftGamma.{0} (PBordFrGamma 1 1))
      ((gammaConst 1).obj (AddCommMonCat.of ℤ))).Obj :=
    symmMonoidalFun.unitObj _ _ (fun i : Fin 0 => i.elim0)
  have key : ∀ v w : ℤ, v + w = 0 → v + 1 + (w + 1) ≠ 0 := fun v w h => by omega
  exact key _ _ (AnyUniverseSanity.liftedEvalPoint_add_smul_neg Z)
    ((congrArg₂ (· + ·) (he Z) (he _)).symm.trans (toElement_add_smul_neg_eq_zero ℤ hM h Z))

end Group

/-! ### Indiscrete targets -/

section Indiscrete

variable (n : ℕ)

/-- For an indiscrete target, in every dimension `n ≥ 1`, evaluation at the point gives the action
on fully dualizable objects. -/
theorem exists_isFullyDualizableAction_indiscrete (hn : 1 ≤ n) (T : Type) [Nonempty T] :
    ∃ e : (framedTheoriesMod n (constSSetGamma n (nerve (Codiscrete T)))).X ⟶
        (fullyDualizableCore _ (isSymmetricMonoidalComplete_indiscrete n T) : SSet.{0}),
      e ≫ (fullyDualizableCore _ (isSymmetricMonoidalComplete_indiscrete n T)).ι =
          liftedEvalPoint n (constSSetGamma n (nerve (Codiscrete T))) ∧
        IsFullyDualizableAction (constSSetGamma n (nerve (Codiscrete T)))
          (isSymmetricMonoidalComplete_indiscrete n T) (framedTheoriesMod n _) e := by
  obtain ⟨e, he⟩ := exists_lift_indiscrete n T
    (liftedEvalPoint n (constSSetGamma n (nerve (Codiscrete T))))
  exact ⟨e, he, isFullyDualizableAction_of_evaluation hn e he
    (isWeakEquivalence_to_fullyDualizableCore_indiscrete n T
      (isWeakEquivalence_toUnit_indiscreteTheories n T _) e)⟩

/-- Weakly contractible spaces with an action are equivalent over an indiscrete category, whatever
their maps to it are. -/
theorem areEquivalentOver_indiscrete {G : SSet.{0}} [MonObj G] (T : Type) [Nonempty T]
    {A B : Mod SSet.{0} G} (hA : IsWeakEquivalence (toUnit A.X))
    (hB : IsWeakEquivalence (toUnit B.X)) (e : A.X ⟶ nerve (Codiscrete T))
    (e' : B.X ⟶ nerve (Codiscrete T)) : AreEquivalentOver ⟨A, e⟩ ⟨B, e'⟩ := by
  obtain ⟨c, v, h₀, h₁⟩ := exists_contraction_indiscrete T
  have h {A : Mod SSet.{0} G} (hA : IsWeakEquivalence (toUnit A.X))
      (e : A.X ⟶ nerve (Codiscrete T)) :
      AreEquivalentOver ⟨A, e⟩ ⟨ModExamples.trivialAction G (𝟙_ SSet.{0}), SSet.const v⟩ := by
    have k := areEquivalentOver_of_homotopy A (e ▷ Δ[1] ≫ c)
    rw [SSet.ι₀_comp_assoc, SSet.ι₁_comp_assoc, h₀, h₁, Category.comp_id, SSet.comp_const] at k
    exact k.trans _ _ _ (areEquivalentOver_comp (ModExamples.toPoint A) hA (SSet.const v))
  exact (h hA e).trans _ _ _ ((h hB e').symm _ _)

/-- So for an indiscrete target every weakly contractible space with an action, free or not, is the
action on the fully dualizable objects, by any map to them: they form a contractible space. -/
theorem isFullyDualizableAction_indiscrete (hn : 1 ≤ n) (T : Type) [Nonempty T]
    (A : Mod SSet.{0} (orthogonal n)) (hA : IsWeakEquivalence (toUnit A.X))
    (e : A.X ⟶ (fullyDualizableCore (constSSetGamma n (nerve (Codiscrete T)))
        (isSymmetricMonoidalComplete_indiscrete n T) : SSet.{0})) :
    IsFullyDualizableAction (constSSetGamma n (nerve (Codiscrete T)))
      (isSymmetricMonoidalComplete_indiscrete n T) A e :=
  ⟨hn, isWeakEquivalence_to_fullyDualizableCore_indiscrete n T hA e,
    areEquivalentOver_indiscrete (A := framedTheoriesMod n _) (B := A) T
      (isWeakEquivalence_toUnit_indiscreteTheories n T _) hA (liftedEvalPoint n _) (e ≫ _)⟩

end Indiscrete

end FullyDualizableActionSanity

end CobordismLurie
