import Canon.AlgebraicTopology.Spectrum.Symmetric.LevelModel

universe w v u

open CategoryTheory Limits HomotopicalAlgebra MonoidalCategory CartesianMonoidalCategory

namespace SSet.SymmetricSpectrum

/-- The trivial symmetric spectrum of simplicial sets, a point in every level. -/
def levelModelTrivialSpectrum : SymmetricSpectrum.{u} where
  X _ := 𝟙_ SSet.{u}
  base _ := 𝟙 _
  act _ := 1
  act_base _ _ := Category.comp_id _
  σ _ := toUnit _
  σ_base _ := toUnit_unique _ _
  σ_boundary _ := toUnit_unique _ _
  equivariant _ _ _ _ _ _ _ := rfl

/-- Over the empty diagram, every level of a levelwise colimit is initial in pointed simplicial
sets (the colimit of the empty diagram is the point). -/
theorem LevelwiseColimitCocone.isInitial_of_empty
    (c : LevelwiseColimitCocone (Functor.empty.{0} SymmetricSpectrum.{u})) (n : ℕ) :
    Nonempty (IsInitial ((ev n).obj c.cocone.pt)) :=
  ⟨IsInitial.ofUniqueHom
    (fun Y => (c.isColimit n).desc ⟨Y, ⟨fun j => j.as.elim, fun j => j.as.elim⟩⟩)
    (fun _ _ => (c.isColimit n).hom_ext fun j => j.as.elim)⟩

/-- Over the empty diagram, every level of a levelwise limit is terminal in pointed simplicial
sets. -/
theorem LevelwiseLimitCone.isTerminal_of_empty
    (c : LevelwiseLimitCone (Functor.empty.{0} SymmetricSpectrum.{u})) (n : ℕ) :
    Nonempty (IsTerminal ((ev n).obj c.cone.pt)) :=
  ⟨IsTerminal.ofUniqueHom
    (fun Y => (c.isLimit n).lift ⟨Y, ⟨fun j => j.as.elim, fun j => j.as.elim⟩⟩)
    (fun _ _ => (c.isLimit n).hom_ext fun j => j.as.elim)⟩

/-- The trivial spectrum, with the empty cocone, is a levelwise colimit of the empty diagram:
its levels, the point, are initial among POINTED simplicial sets. -/
theorem nonempty_levelwiseColimitCocone_empty :
    Nonempty (LevelwiseColimitCocone (Functor.empty.{0} SymmetricSpectrum.{u})) :=
  ⟨{ cocone := ⟨levelModelTrivialSpectrum, ⟨fun j => j.as.elim, fun j => j.as.elim⟩⟩
     isColimit := fun _ =>
      { desc := fun s => (Under.mkIdInitial (X := 𝟙_ SSet.{u})).to s.pt
        fac := fun _ j => j.as.elim
        uniq := fun _ _ _ => (Under.mkIdInitial (X := 𝟙_ SSet.{u})).hom_ext _ _ } }⟩

/-- The trivial spectrum, with the empty cone, is a levelwise limit of the empty diagram. -/
theorem nonempty_levelwiseLimitCone_empty :
    Nonempty (LevelwiseLimitCone (Functor.empty.{0} SymmetricSpectrum.{u})) :=
  ⟨{ cone := ⟨levelModelTrivialSpectrum, ⟨fun j => j.as.elim, fun j => j.as.elim⟩⟩
     isLimit := fun _ =>
      { lift := fun _ => Under.homMk (toUnit _) (toUnit_unique _ _)
        fac := fun _ j => j.as.elim
        uniq := fun _ _ _ => Under.UnderMorphism.ext (toUnit_unique _ _) } }⟩

end SSet.SymmetricSpectrum

namespace SymmetricSequence

variable {C : Type u} [Category.{v} C]

/-- `Σₙ` acts on level `n` of a symmetric sequence through the sequence: `γ` acts by `X.map γ`
(not trivially, not through another level). -/
theorem levelAction_ρ (n : ℕ) (X : SymmetricSequence C) (γ : Equiv.Perm (Fin n)) :
    ((levelAction C n).obj X).ρ γ = X.map (γ : (⟨n⟩ : PermutationCategory) ⟶ ⟨n⟩) :=
  rfl

/-- At level `0` the group `Σ₀` is trivial, so every `γ ∈ Σ₀` acts on `X₀` by the identity. -/
theorem levelAction_zero_ρ (X : SymmetricSequence C) (γ : Equiv.Perm (Fin 0)) :
    ((levelAction C 0).obj X).ρ γ = 𝟙 _ := by
  rw [Subsingleton.elim γ 1, map_one]
  rfl

variable [CategoryWithWeakEquivalences C] [CategoryWithFibrations C] [HasTerminal C]
  [HasPullbacks C] [∀ (n : ℕ) (H : Subgroup (Equiv.Perm (Fin n))), HasLimitsOfShape (SingleObj H) C]
  [SimplicialCategory C]

/-- A strict fibration is, at every level `n` (including `0`) and for every `H ≤ Σₙ`, a fibration
on `H`-fixed points. -/
theorem strictFibrations.fixedPoints {E : ∀ n : ℕ, Action SSet.{v} (Equiv.Perm (Fin n))}
    {X Y : SymmetricSequence C} {f : X ⟶ Y} (hf : strictFibrations C E f) (n : ℕ)
    (H : Subgroup (Equiv.Perm (Fin n))) :
    fibrations C ((Action.fixedPointsFunctor C H).map ((levelAction C n).map f)) :=
  (hf n).1 H

/-- A strict fibration has, at every level `n` and every `H ≤ Σₙ`, a homotopy cartesian square
comparing `H`-fixed points with homotopy fixed points (3.2). -/
theorem strictFibrations.isHomotopyCartesian {E : ∀ n : ℕ, Action SSet.{v} (Equiv.Perm (Fin n))}
    {X Y : SymmetricSequence C} {f : X ⟶ Y} (hf : strictFibrations C E f) (n : ℕ)
    (H : Subgroup (Equiv.Perm (Fin n))) :
    ∃ (ZX ZY : C) (RX : ((Action.homotopyFixedPointsFunctor (E n) H).obj
        ((levelAction C n).obj X)).RepresentableBy ZX)
      (RY : ((Action.homotopyFixedPointsFunctor (E n) H).obj
        ((levelAction C n).obj Y)).RepresentableBy ZY),
      IsHomotopyCartesian (Action.toHomotopyFixedPoints RX)
        ((Action.fixedPointsFunctor C H).map ((levelAction C n).map f))
        (Action.homotopyFixedPointsMap ((levelAction C n).map f) RX RY)
        (Action.toHomotopyFixedPoints RY) :=
  (hf n).2 H

/-- A strict fibration is a level fibration: every `fₙ : Xₙ ⟶ Yₙ` is a fibration in `C` (take
`H = ⊥`, whose fixed points are `Xₙ`), when fibrations are closed under isomorphism. -/
theorem strictFibrations.fibrations_app [(fibrations C).RespectsIso]
    {E : ∀ n : ℕ, Action SSet.{v} (Equiv.Perm (Fin n))} {X Y : SymmetricSequence C} {f : X ⟶ Y}
    (hf : strictFibrations C E f) (n : ℕ) : fibrations C (f.app ⟨n⟩) := by
  have hI : IsInitial (SingleObj.star (⊥ : Subgroup (Equiv.Perm (Fin n)))) :=
    IsInitial.ofUniqueHom (fun _ => 𝟙 _)
      (fun _ _ => Subsingleton.elim (α := (⊥ : Subgroup (Equiv.Perm (Fin n)))) _ _)
  refine ((fibrations C).arrow_mk_iso_iff ?_).1 ((hf n).1 ⊥)
  have hX := isIso_π_of_isInitial hI ((Action.fixedPointDiagram C ⊥).obj ((levelAction C n).obj X))
  have hY := isIso_π_of_isInitial hI ((Action.fixedPointDiagram C ⊥).obj ((levelAction C n).obj Y))
  exact Arrow.isoMk (@asIso _ _ _ _ _ hX) (@asIso _ _ _ _ _ hY)
    (limMap_π ((Action.fixedPointDiagram C ⊥).map ((levelAction C n).map f))
      (SingleObj.star _)).symm

end SymmetricSequence

namespace SSet.SymmetricSpectrum.LevelModelPrep

open Simplicial SSet

theorem aux_nat {K A B C D E : SSet.{u}} {p : A ⟶ B} {p' : A ⟶ C} {g : B ⟶ C} {s : B ⊗ K ⟶ D}
    {s' : C ⊗ K ⟶ E} {h : D ⟶ E} (h1 : s ≫ h = (g ▷ K) ≫ s') (h2 : p ≫ g = p') :
    (p' ▷ K) ≫ s' = ((p ▷ K) ≫ s) ≫ h := by
  rw [Category.assoc, h1, ← comp_whiskerRight_assoc, h2]

theorem aux_mul {A B : SSet.{u}} {a b : A ⟶ A} {c d : B ⟶ B} {p : A ⟶ B}
    (ha : a ≫ p = p ≫ c) (hb : b ≫ p = p ≫ d) : (b ≫ a) ≫ p = p ≫ d ≫ c := by
  rw [Category.assoc, ha, ← Category.assoc, hb, Category.assoc]

theorem aux_base {U A B : SSet.{u}} {b : U ⟶ A} {a : A ⟶ A} {p : A ⟶ B} {c : B ⟶ B}
    {b' : U ⟶ B} (ha : a ≫ p = p ≫ c) (hb : b ≫ p = b') (hc : b' ≫ c = b') :
    (b ≫ a) ≫ p = b ≫ p := by
  rw [Category.assoc, ha, ← Category.assoc, hb, hc]

theorem aux_σ_base {K U A B C D : SSet.{u}} {b : U ⟶ A} {ls : A ⊗ K ⟶ C} {p' : C ⟶ D}
    {p : A ⟶ B} {s : B ⊗ K ⟶ D} {bj : U ⟶ B} {b'' : 𝟙_ SSet.{u} ⟶ C}
    {bj' : 𝟙_ SSet.{u} ⟶ D} (h1 : ls ≫ p' = p ▷ K ≫ s) (h2 : b ≫ p = bj)
    (h3 : bj ▷ K ≫ s = toUnit _ ≫ bj') (h4 : b'' ≫ p' = bj') :
    (b ▷ K ≫ ls) ≫ p' = (toUnit _ ≫ b'') ≫ p' := by
  rw [Category.assoc, h1, ← comp_whiskerRight_assoc, h2, h3, Category.assoc, h4]

theorem aux_σ_boundary {K L A B C D : SSet.{u}} {i : L ⟶ K} {ls : A ⊗ K ⟶ C} {p' : C ⟶ D}
    {p : A ⟶ B} {s : B ⊗ K ⟶ D} {b'' : 𝟙_ SSet.{u} ⟶ C} {bj' : 𝟙_ SSet.{u} ⟶ D}
    (h1 : ls ≫ p' = p ▷ K ≫ s) (h3 : B ◁ i ≫ s = toUnit _ ≫ bj') (h4 : b'' ≫ p' = bj') :
    (A ◁ i ≫ ls) ≫ p' = (toUnit _ ≫ b'') ≫ p' := by
  simp only [Category.assoc]
  rw [h1, whisker_exchange_assoc, h3, comp_toUnit_assoc, h4]

theorem aux_lift {U A B C : SSet.{u}} {h : U ⟶ A} {l : A ⟶ B} {p : B ⟶ C} {q : A ⟶ C}
    {b : U ⟶ B} {c : U ⟶ C} (hl : l ≫ p = q) (hq : h ≫ q = c) (hb : b ≫ p = c) :
    (h ≫ l) ≫ p = b ≫ p := by
  rw [Category.assoc, hl, hq, hb]

/-- Simplices of a limit of simplicial sets are determined by their projections. -/
theorem limit_elem_ext {J : Type u} [SmallCategory J] {G : J ⥤ SSet.{u}}
    (k : SimplexCategoryᵒᵖ) (x y : (limit G).obj k)
    (h : ∀ j, (limit.π G j).app k x = (limit.π G j).app k y) : x = y := by
  apply (limitObjIsoLimitCompEvaluation G k).toEquiv.injective
  refine Types.limit_ext _ _ _ fun j => ?_
  have e := limitObjIsoLimitCompEvaluation_hom_π G j (k := k)
  simp only [Iso.toEquiv_fun]
  rw [← types_comp_apply _ (limit.π _ j), ← types_comp_apply _ (limit.π _ j), e]
  exact h j

/-- Simplices of a colimit of simplicial sets come from the diagram. -/
theorem colimit_elem_surj {K : Type u} [SmallCategory K] {G : K ⥤ SSet.{u}}
    (k : SimplexCategoryᵒᵖ) (x : (colimit G).obj k) :
    ∃ i y, (colimit.ι G i).app k y = x := by
  obtain ⟨i, y, hy⟩ := Types.jointly_surjective' ((colimitObjIsoColimitCompEvaluation G k).hom x)
  refine ⟨i, y, ?_⟩
  rw [← colimitObjIsoColimitCompEvaluation_ι_inv G i (k := k), types_comp_apply]
  erw [hy]
  simp

section

variable {J : Type u} [SmallCategory J] (F : J ⥤ SSet.SymmetricSpectrum.{u})

/-- The diagram `j ↦ F(j)ₙ` of level-`n` simplicial sets. -/
@[simps!]
def lvl (n : ℕ) : J ⥤ SSet.{u} where
  obj j := (F.obj j).X n
  map f := (F.map f).app n
  map_id j := by rw [F.map_id]; rfl
  map_comp f g := by rw [F.map_comp]; rfl

/-- The iterated structure maps commute with a levelwise map commuting with `σ`. -/
theorem app_iterStructureMap {A B : ℕ → SSet.{u}} (σA : ∀ n, A n ⊗ Δ[1] ⟶ A (n + 1))
    (σB : ∀ n, B n ⊗ Δ[1] ⟶ B (n + 1)) (φ : ∀ n, A n ⟶ B n)
    (h : ∀ n, σA n ≫ φ (n + 1) = (φ n ▷ Δ[1]) ≫ σB n) (n : ℕ) (k : SimplexCategoryᵒᵖ) :
    ∀ (m : ℕ) (x : (A n).obj k) v, (φ (n + m)).app k (iterStructureMap σA n k m x v) =
      iterStructureMap σB n k m ((φ n).app k x) v := by
  intro m
  induction m with
  | zero => intro _ _; rfl
  | succ m ih =>
    intro x v
    have := congrArg (fun f => f.app k ⟨iterStructureMap σA n k m x (Fin.init v), v (Fin.last m)⟩)
      (h (n + m))
    simp only [NatTrans.comp_app] at this
    refine this.trans ?_
    simp only [iterStructureMap]
    rw [← ih x (Fin.init v)]
    rfl

/-- Level `n` of the levelwise limit. -/
noncomputable abbrev limLevel (n : ℕ) : SSet.{u} := limit (lvl F n)

/-- The `Σₙ`-action on level `n` of the levelwise limit, one permutation at a time. -/
noncomputable def limAct (n : ℕ) (γ : Equiv.Perm (Fin n)) : limLevel F n ≅ limLevel F n :=
  lim.mapIso (NatIso.ofComponents (fun j => (F.obj j).act n γ)
    (fun f => ((F.map f).act n γ).symm))

@[reassoc (attr := simp)]
theorem limAct_hom_π (n : ℕ) (γ : Equiv.Perm (Fin n)) (j : J) :
    (limAct F n γ).hom ≫ limit.π (lvl F n) j = limit.π (lvl F n) j ≫ ((F.obj j).act n γ).hom :=
  limMap_π _ _

theorem limAct_hom_π_app (n : ℕ) (γ : Equiv.Perm (Fin n)) (j : J) (k : SimplexCategoryᵒᵖ)
    (y : (limLevel F n).obj k) :
    (limit.π (lvl F n) j).app k ((limAct F n γ).hom.app k y) =
      ((F.obj j).act n γ).hom.app k ((limit.π (lvl F n) j).app k y) :=
  congrArg (fun f => f.app k y) (limAct_hom_π F n γ j)

/-- The structure map of the levelwise limit. -/
noncomputable def limσ (n : ℕ) : limLevel F n ⊗ Δ[1] ⟶ limLevel F (n + 1) :=
  limit.lift (lvl F (n + 1))
    { pt := limLevel F n ⊗ Δ[1]
      π := { app j := (limit.π (lvl F n) j ▷ Δ[1]) ≫ (F.obj j).σ n
             naturality _ _ f := (Category.id_comp _).trans
              (aux_nat ((F.map f).σ n) (limit.w (lvl F n) f)) } }

@[reassoc (attr := simp)]
theorem limσ_π (n : ℕ) (j : J) :
    limσ F n ≫ limit.π (lvl F (n + 1)) j = (limit.π (lvl F n) j ▷ Δ[1]) ≫ (F.obj j).σ n :=
  limit.lift_π _ _

/-- The projections of the levelwise limit commute with the iterated structure maps. -/
theorem π_iterStructureMap (j : J) (n : ℕ) (k : SimplexCategoryᵒᵖ) (m : ℕ)
    (x : (limLevel F n).obj k) v :
    (limit.π (lvl F (n + m)) j).app k (iterStructureMap (limσ F) n k m x v) =
      iterStructureMap (F.obj j).σ n k m ((limit.π (lvl F n) j).app k x) v :=
  app_iterStructureMap (limσ F) (F.obj j).σ (fun n => limit.π (lvl F n) j)
    (fun n => limσ_π F n j) n k m x v

/-- The basepoint of level `n` of the levelwise limit. -/
noncomputable def limBase (n : ℕ) : 𝟙_ SSet.{u} ⟶ limLevel F n :=
  limit.lift (lvl F n)
    { pt := 𝟙_ SSet.{u}
      π := { app j := (F.obj j).base n
             naturality _ _ f := (Category.id_comp _).trans ((F.map f).base n).symm } }

@[reassoc (attr := simp)]
theorem limBase_π (n : ℕ) (j : J) : limBase F n ≫ limit.π (lvl F n) j = (F.obj j).base n :=
  limit.lift_π _ _

/-- The levelwise limit `lim F` of a small diagram of symmetric spectra (Schwede, Example 3.5):
`(lim F)ₙ = lim_j F(j)ₙ`, the induced `Σₙ`-actions and structure maps. -/
noncomputable def limSpectrum : SSet.SymmetricSpectrum.{u} where
  X := limLevel F
  base := limBase F
  act n :=
    { toFun := limAct F n
      map_one' := Iso.ext (limit.hom_ext fun j => by
        rw [limAct_hom_π, map_one]
        exact (Category.comp_id _).trans (Category.id_comp _).symm)
      map_mul' γ δ := Iso.ext (limit.hom_ext fun j =>
        (limAct_hom_π F n (γ * δ) j).trans <|
          (congrArg (limit.π (lvl F n) j ≫ ·)
            (congrArg Iso.hom (map_mul ((F.obj j).act n) γ δ))).trans
          (aux_mul (limAct_hom_π F n γ j) (limAct_hom_π F n δ j)).symm) }
  act_base n γ := limit.hom_ext fun j =>
    aux_base (limAct_hom_π F n γ j) (limBase_π F n j) ((F.obj j).act_base n γ)
  σ := limσ F
  σ_base n := limit.hom_ext fun j =>
    aux_σ_base (limσ_π F n j) (limBase_π F n j) ((F.obj j).σ_base n) (limBase_π F (n + 1) j)
  σ_boundary n := limit.hom_ext fun j =>
    aux_σ_boundary (limσ_π F n j) ((F.obj j).σ_boundary n) (limBase_π F (n + 1) j)
  equivariant n m γ τ k x v := limit_elem_ext k _ _ fun j => by
    change (limit.π (lvl F (n + m)) j).app k (iterStructureMap (limσ F) n k m
      ((limAct F n γ).hom.app k x) _) = (limit.π (lvl F (n + m)) j).app k
        ((limAct F (n + m) _).hom.app k _)
    rw [π_iterStructureMap, limAct_hom_π_app, limAct_hom_π_app, π_iterStructureMap]
    exact (F.obj j).equivariant n m γ τ k _ v

/-- The projection `lim F ⟶ F(j)`. -/
noncomputable def limπ (j : J) : limSpectrum F ⟶ F.obj j where
  app n := limit.π (lvl F n) j
  base n := limBase_π F n j
  act n γ := limAct_hom_π F n γ j
  σ n := limσ_π F n j

/-- The limit cone `lim F ⟶ F`. -/
noncomputable def limCone : Cone F where
  pt := limSpectrum F
  π := { app := limπ F
         naturality _ _ f := SymmetricSpectrum.Hom.ext (funext fun n =>
          ((Category.id_comp _).trans (limit.w (lvl F n) f).symm :)) }

/-- The map from the apex of a pointed cone to level `n` of `lim F`. -/
noncomputable def limLift (n : ℕ) (s : Cone (F ⋙ ev n)) : s.pt.right ⟶ limLevel F n :=
  limit.lift (lvl F n)
    { pt := s.pt.right
      π := { app j := (s.π.app j).right
             naturality _ _ f :=
              (Category.id_comp _).trans (congrArg CommaMorphism.right (s.w f)).symm } }

theorem limLift_π (n : ℕ) (s : Cone (F ⋙ ev n)) (j : J) :
    limLift F n s ≫ limit.π (lvl F n) j = (s.π.app j).right :=
  limit.lift_π _ _

/-- Level `n` of `limCone F` is a limit in pointed simplicial sets. -/
noncomputable def limCone_isLimit (n : ℕ) : IsLimit ((ev n).mapCone (limCone F)) where
  lift s := Under.homMk (limLift F n s) (limit.hom_ext fun j =>
      aux_lift (limLift_π F n s j) (Under.w (s.π.app j)) (limBase_π F n j))
  fac s j := Under.UnderMorphism.ext (limLift_π F n s j)
  uniq s _ hm := Under.UnderMorphism.ext (limit.hom_ext fun j =>
      (congrArg CommaMorphism.right (hm j)).trans (limLift_π F n s j).symm)

/-- The levelwise limit of any small diagram of symmetric spectra (Schwede, Example 3.5). -/
noncomputable def levelwiseLimitCone : LevelwiseLimitCone F where
  cone := limCone F
  isLimit := limCone_isLimit F

/-- The diagram `j ↦ F(j)ₙ` with the point adjoined as an initial object (colimits of
pointed simplicial sets are colimits of simplicial sets under the point). -/
def clvl (n : ℕ) : WithInitial J ⥤ SSet.{u} :=
  WithInitial.lift (lvl F n) (fun j => (F.obj j).base n) (fun _ _ f => (F.map f).base n)

/-- Level `n` of the levelwise colimit. -/
noncomputable abbrev colLevel (n : ℕ) : SSet.{u} := colimit (clvl F n)

/-- The basepoint of level `n` of the levelwise colimit. -/
noncomputable def colBase (n : ℕ) : 𝟙_ SSet.{u} ⟶ colLevel F n :=
  colimit.ι (clvl F n) .star

/-- The inclusion of `F(j)ₙ` in level `n` of the levelwise colimit. -/
noncomputable def colι (n : ℕ) (j : J) : (F.obj j).X n ⟶ colLevel F n :=
  colimit.ι (clvl F n) (.of j)

@[reassoc (attr := simp)]
theorem base_colι (n : ℕ) (j : J) : (F.obj j).base n ≫ colι F n j = colBase F n :=
  colimit.w (clvl F n) (WithInitial.starInitial.to (.of j))

@[reassoc (attr := simp)]
theorem map_colι (n : ℕ) {j j' : J} (f : j ⟶ j') :
    (F.map f).app n ≫ colι F n j' = colι F n j :=
  colimit.w (clvl F n) (WithInitial.incl.map f)

/-- `γ ∈ Σₙ` acting on the diagram `clvl F n` (trivially on the point). -/
noncomputable def colActNat (n : ℕ) (γ : Equiv.Perm (Fin n)) : clvl F n ≅ clvl F n :=
  NatIso.ofComponents (fun i => match i with
      | .of j => (F.obj j).act n γ
      | .star => Iso.refl _)
    (by
      rintro (a|a) (b|b) f
      · exact ((F.map f).act n γ).symm
      · exact f.elim
      · exact ((F.obj b).act_base n γ).trans (Category.id_comp _).symm
      · exact (Category.comp_id _).trans (Category.id_comp _).symm)

/-- The `Σₙ`-action on level `n` of the levelwise colimit, one permutation at a time. -/
noncomputable def colAct (n : ℕ) (γ : Equiv.Perm (Fin n)) : colLevel F n ≅ colLevel F n :=
  colim.mapIso (colActNat F n γ)

@[reassoc]
theorem colι_act (n : ℕ) (γ : Equiv.Perm (Fin n)) (j : J) :
    colι F n j ≫ (colAct F n γ).hom = ((F.obj j).act n γ).hom ≫ colι F n j :=
  ι_colimMap _ _

@[reassoc]
theorem colBase_act (n : ℕ) (γ : Equiv.Perm (Fin n)) :
    colBase F n ≫ (colAct F n γ).hom = colBase F n :=
  (ι_colimMap _ _).trans (Category.id_comp _)

/-- `colLevel F n ⊗ K` is the colimit of the `clvl F n ⊗ K`. -/
noncomputable def tensorIsColimit (K : SSet.{u}) (n : ℕ) :
    IsColimit ((tensorRight K).mapCocone (colimit.cocone (clvl F n))) :=
  isColimitOfPreserves (tensorRight K) (colimit.isColimit _)

/-- The structure map of the levelwise colimit. -/
noncomputable def colσ (n : ℕ) : colLevel F n ⊗ Δ[1] ⟶ colLevel F (n + 1) :=
  (tensorIsColimit F Δ[1] n).desc
    { pt := colLevel F (n + 1)
      ι := { app i := match i with
                | .of j => (F.obj j).σ n ≫ colι F (n + 1) j
                | .star => toUnit _ ≫ colBase F (n + 1)
             naturality := by
               rintro (a|a) (b|b) f
               · change ((F.map f).app n ▷ Δ[1]) ≫ (F.obj b).σ n ≫ colι F (n + 1) b =
                  ((F.obj a).σ n ≫ colι F (n + 1) a) ≫ 𝟙 _
                 rw [Category.comp_id, ← map_colι F (n + 1) f, ← Category.assoc,
                   ← (F.map f).σ n, Category.assoc]
               · exact f.elim
               · change ((F.obj b).base n ▷ Δ[1]) ≫ (F.obj b).σ n ≫ colι F (n + 1) b =
                  (toUnit _ ≫ colBase F (n + 1)) ≫ 𝟙 _
                 rw [Category.comp_id, ← Category.assoc, (F.obj b).σ_base, Category.assoc,
                   base_colι]
               · change (𝟙 _ ▷ Δ[1]) ≫ toUnit _ ≫ colBase F (n + 1) =
                  (toUnit _ ≫ colBase F (n + 1)) ≫ 𝟙 _
                 rw [Category.comp_id, id_whiskerRight, Category.id_comp] } }

@[reassoc]
theorem colι_σ (n : ℕ) (j : J) :
    (colι F n j ▷ Δ[1]) ≫ colσ F n = (F.obj j).σ n ≫ colι F (n + 1) j :=
  (tensorIsColimit F Δ[1] n).fac _ (.of j)

@[reassoc]
theorem colBase_σ (n : ℕ) :
    (colBase F n ▷ Δ[1]) ≫ colσ F n = toUnit _ ≫ colBase F (n + 1) :=
  (tensorIsColimit F Δ[1] n).fac _ .star

/-- The iterated structure maps of the levelwise colimit fix the basepoint. -/
theorem iterStructureMap_colBase (n : ℕ) (k : SimplexCategoryᵒᵖ) (y : (𝟙_ SSet.{u}).obj k) :
    ∀ m v, iterStructureMap (colσ F) n k m ((colBase F n).app k y) v =
      (colBase F (n + m)).app k y := by
  intro m
  induction m with
  | zero => intro _; rfl
  | succ m ih =>
    intro v
    simp only [iterStructureMap]
    rw [ih (Fin.init v)]
    exact congrArg (fun f => f.app k ⟨y, v (Fin.last m)⟩) (colBase_σ F (n + m))

/-- The levelwise colimit `colim F` of a small diagram of symmetric spectra (Schwede,
Example 3.5): `(colim F)ₙ` is the colimit of the `F(j)ₙ` in pointed simplicial sets, with the
induced `Σₙ`-actions and structure maps. -/
noncomputable def colSpectrum : SSet.SymmetricSpectrum.{u} where
  X := colLevel F
  base := colBase F
  act n :=
    { toFun := colAct F n
      map_one' := Iso.ext (colimit.hom_ext fun i => by
        cases i with
        | of j =>
          change colι F n j ≫ _ = colι F n j ≫ _
          rw [colι_act, map_one]
          exact (Category.id_comp _).trans (Category.comp_id _).symm
        | star =>
          change colBase F n ≫ _ = colBase F n ≫ _
          rw [colBase_act]
          exact (Category.comp_id _).symm)
      map_mul' γ δ := Iso.ext (colimit.hom_ext fun i => by
        cases i with
        | of j =>
          change colι F n j ≫ (colAct F n (γ * δ)).hom =
            colι F n j ≫ (colAct F n δ).hom ≫ (colAct F n γ).hom
          rw [colι_act, map_mul, colι_act_assoc, colι_act]
          exact Category.assoc _ _ _
        | star =>
          change colBase F n ≫ (colAct F n (γ * δ)).hom =
            colBase F n ≫ (colAct F n δ).hom ≫ (colAct F n γ).hom
          rw [colBase_act, colBase_act_assoc, colBase_act]) }
  act_base n γ := colBase_act F n γ
  σ := colσ F
  σ_base n := colBase_σ F n
  σ_boundary n := (tensorIsColimit F (∂Δ[1] : SSet.{u}) n).hom_ext fun i => by
    cases i with
    | of j =>
      change (colι F n j ▷ _) ≫ _ = (colι F n j ▷ _) ≫ _
      rw [← whisker_exchange_assoc, colι_σ]
      rw [← Category.assoc]
      erw [(F.obj j).σ_boundary]
      rw [Category.assoc, base_colι, comp_toUnit_assoc]
    | star =>
      change (colBase F n ▷ _) ≫ _ = (colBase F n ▷ _) ≫ _
      rw [← whisker_exchange_assoc, colBase_σ, comp_toUnit_assoc, comp_toUnit_assoc]
  equivariant n m γ τ k x v := by
    obtain ⟨i, y, rfl⟩ := colimit_elem_surj k x
    cases i with
    | of j =>
      change iterStructureMap (colσ F) n k m ((colAct F n γ).hom.app k ((colι F n j).app k y)) _ =
        (colAct F (n + m) _).hom.app k (iterStructureMap (colσ F) n k m ((colι F n j).app k y) v)
      revert y
      intro (y : ((F.obj j).X n).obj k)
      have hσ := app_iterStructureMap (F.obj j).σ (colσ F) (fun n => colι F n j)
        (fun n => (colι_σ F n j).symm) n k m
      have hact := fun (p : ℕ) (δ : Equiv.Perm (Fin p)) z =>
        congrArg (fun f => f.app k z) (colι_act F p δ j)
      simp only [NatTrans.comp_app, types_comp_apply] at hσ hact
      exact (congrArg (fun z => iterStructureMap (colσ F) n k m z _) (hact n γ y)).trans <|
        (hσ _ _).symm.trans <|
        (congrArg (ConcreteCategory.hom ((colι F (n + m) j).app k))
          ((F.obj j).equivariant n m γ τ k y v)).trans <|
        (hact _ _ _).symm.trans
          (congrArg (ConcreteCategory.hom
            ((colAct F (n + m) (Equiv.Perm.blockSum n m (γ, τ))).hom.app k)) (hσ y v))
    | star =>
      change iterStructureMap (colσ F) n k m ((colAct F n γ).hom.app k ((colBase F n).app k y)) _ =
        (colAct F (n + m) _).hom.app k
          (iterStructureMap (colσ F) n k m ((colBase F n).app k y) v)
      revert y
      intro (y : (𝟙_ SSet.{u}).obj k)
      have hact := fun (p : ℕ) (δ : Equiv.Perm (Fin p)) z =>
        congrArg (fun f => f.app k z) (colBase_act F p δ)
      simp only [NatTrans.comp_app, types_comp_apply] at hact
      exact (congrArg (fun z => iterStructureMap (colσ F) n k m z _) (hact n γ y)).trans <|
        (iterStructureMap_colBase F n k y m _).trans <| (hact _ _ _).symm.trans
          (congrArg (ConcreteCategory.hom
            ((colAct F (n + m) (Equiv.Perm.blockSum n m (γ, τ))).hom.app k))
            (iterStructureMap_colBase F n k y m v).symm)

/-- The inclusion `F(j) ⟶ colim F`. -/
noncomputable def colHom (j : J) : F.obj j ⟶ colSpectrum F where
  app n := colι F n j
  base n := base_colι F n j
  act n γ := (colι_act F n γ j).symm
  σ n := (colι_σ F n j).symm

/-- The colimit cocone `F ⟶ colim F`. -/
noncomputable def colCocone : Cocone F where
  pt := colSpectrum F
  ι := { app := colHom F
         naturality _ _ f := SymmetricSpectrum.Hom.ext (funext fun n =>
          ((map_colι F n f).trans (Category.comp_id _).symm :)) }

/-- The map from level `n` of `colim F` to the apex of a pointed cocone. -/
noncomputable def colDesc (n : ℕ) (s : Cocone (F ⋙ ev n)) : colLevel F n ⟶ s.pt.right :=
  colimit.desc (clvl F n)
    { pt := s.pt.right
      ι := { app i := match i with
                | .of j => (s.ι.app j).right
                | .star => s.pt.hom
             naturality := by
               rintro (a|a) (b|b) f
               · exact (congrArg CommaMorphism.right (s.w f)).trans (Category.comp_id _).symm
               · exact f.elim
               · exact (Under.w (s.ι.app b)).trans (Category.comp_id _).symm
               · exact (Category.id_comp _).trans (Category.comp_id _).symm } }

theorem colι_desc (n : ℕ) (s : Cocone (F ⋙ ev n)) (j : J) :
    colι F n j ≫ colDesc F n s = (s.ι.app j).right :=
  colimit.ι_desc _ _

theorem colBase_desc (n : ℕ) (s : Cocone (F ⋙ ev n)) :
    colBase F n ≫ colDesc F n s = s.pt.hom :=
  colimit.ι_desc _ _

/-- Level `n` of `colCocone F` is a colimit in pointed simplicial sets. -/
noncomputable def colCocone_isColimit (n : ℕ) : IsColimit ((ev n).mapCocone (colCocone F)) where
  desc s := Under.homMk (colDesc F n s) (colBase_desc F n s)
  fac s j := Under.UnderMorphism.ext (colι_desc F n s j)
  uniq s m hm := Under.UnderMorphism.ext (colimit.hom_ext fun i => by
    cases i with
    | of j => exact (congrArg CommaMorphism.right (hm j)).trans (colι_desc F n s j).symm
    | star => exact (Under.w m).trans (colBase_desc F n s).symm)

/-- The levelwise colimit of any small diagram of symmetric spectra (Schwede, Example 3.5). -/
noncomputable def levelwiseColimitCocone : LevelwiseColimitCocone F where
  cocone := colCocone F
  isColimit := colCocone_isColimit F

end

end SSet.SymmetricSpectrum.LevelModelPrep

namespace SSet.SymmetricSpectrum

/-- The levelwise colimit of the pair `(S, S)` of sphere spectra: the wedge `S ∨ S`, level `n`
the wedge `Sⁿ ∨ Sⁿ` of two simplicial `n`-spheres (Schwede, Symmetric spectra, Example 3.5).
Catalogue: ht-con-limits-and-colimits-of-spectra. -/
noncomputable def sphereWedge_prepWitness :
    LevelwiseColimitCocone (pair sphereSpectrum.{0} sphereSpectrum.{0}) :=
  LevelModelPrep.levelwiseColimitCocone _

/-- The levelwise limit of the pair `(S, S)` of sphere spectra: the product `S × S`, level `n`
the product `Sⁿ × Sⁿ` (Schwede, Symmetric spectra, Example 3.5).
Catalogue: ht-con-limits-and-colimits-of-spectra. -/
noncomputable def sphereProduct_prepWitness :
    LevelwiseLimitCone (pair sphereSpectrum.{0} sphereSpectrum.{0}) :=
  LevelModelPrep.levelwiseLimitCone _

end SSet.SymmetricSpectrum

