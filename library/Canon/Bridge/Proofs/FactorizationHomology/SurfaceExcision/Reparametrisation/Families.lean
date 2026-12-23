/-
Families of intervals in the smallest universe, and the edges that algebras on the line invert.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Agree.Sections
import Canon.Bridge.Proofs.InfinityCat.Rectification.SegalReindex
import Canon.Bridge.Proofs.InfinityCat.Segal.FibreInvertible
import Canon.FactorizationHomology.IntervalAlgebra
import Canon.Lemmas.FactorizationHomology.SurfaceExcision.IntervalUnions

/-!
# Families of intervals of the line

The category of finite families of disc-like open subsets of the line is small, so in the
smallest universe it indexes sections.  An algebra on the line inverts every morphism of families
that is an isotopy equivalence on each member.

## Main definitions

* `FactorizationHomology.Bridge.LineFamily`
* `FactorizationHomology.Bridge.LineFamily.fromSmall`

## Main results

* `FactorizationHomology.Bridge.LineFamily.isInvertibleEdge_app_homMk_some`
-/

universe u

open CategoryTheory SSet Simplicial Opposite Set InfinityCat
open FactorizationHomology.IntervalOp (Fam IsDiscLike)
open InfinityCat.Rectification (segalNerve)

noncomputable section

namespace FactorizationHomology.Bridge

/-- A finite family of disc-like open subsets of the line, in the smallest universe. -/
def LineFamily : Type :=
  Σ k : ℕ, (Fin k → {U : Set ℝ // IsDiscLike univ U})

namespace LineFamily

/-- The family in the universe of surfaces. -/
abbrev toFam (X : LineFamily) : Fam.{u} (univ : Set ℝ) :=
  ULift.up X

/-- The morphisms of families are the admissible maps of index sets. -/
instance category : SmallCategory LineFamily where
  Hom X Y := {α : Fin X.1 → Option (Fin Y.1) //
    Fam.IsAdmissible (toFam.{0} X) (toFam.{0} Y) α}
  id X := ⟨some, Fam.isAdmissible_some (toFam.{0} X)⟩
  comp f g := ⟨fun i => (f.1 i).bind g.1, Fam.IsAdmissible.bind f.2 g.2⟩
  id_comp _ := rfl
  comp_id _ := Subtype.ext (funext fun _ => Option.bind_fun_some _)
  assoc _ _ _ := Subtype.ext (funext fun _ => Option.bind_assoc _ _ _)

/-- Small families as families in the universe of surfaces. -/
def up : LineFamily ⥤ Fam.{u} (univ : Set ℝ) where
  obj X := toFam X
  map f := Fam.homMk f.1 f.2
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Families in the universe of surfaces as small families. -/
def down : Fam.{u} (univ : Set ℝ) ⥤ LineFamily where
  obj X := X.down
  map f := ⟨f.down.1, f.down.2⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The pointed set of indices of a family. -/
def gamma : LineFamily ⥤ Canon.SegalGamma :=
  up.{0} ⋙ Fam.index univ ⋙ FinPtd.toSegal

/-- The chains of small families as chains of families. -/
def fromSmall : SSet.uliftFunctor.{u + 1, 0}.obj (nerve LineFamily) ⟶
    (IntervalOp.{u} (univ : Set ℝ)).1 where
  app _ := ↾fun x => x.down ⋙ up
  naturality _ _ _ := rfl

/-- The chains of families as chains of small families. -/
def toSmall : (IntervalOp.{u} (univ : Set ℝ)).1 ⟶
    SSet.uliftFunctor.{u + 1, 0}.obj (nerve LineFamily) where
  app _ := ↾fun c => ⟨c ⋙ down⟩
  naturality _ _ _ := rfl

theorem fromSmall_proj : fromSmall.{u} ≫ IntervalOp.proj univ =
    SSet.uliftFunctor.map (nerveMap gamma) ≫ segalNerve :=
  rfl

variable {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}}
  {T : (IntervalOp.{u} (univ : Set ℝ)).1 ⟶ V}

/-- The map of index sets of a morphism of families is the image of its edge. -/
theorem app_mk₁ (hT : T ≫ q = (IntervalOp.{u} (univ : Set ℝ)).2) {X Y : Fam.{u} (univ : Set ℝ)}
    (f : X ⟶ Y) : q.app _ (T.app (op ⦋1⦌) (ComposableArrows.mk₁ f :)) =
      ComposableArrows.mk₁ ((Fam.index univ).map f) :=
  (congrArg (fun φ : (IntervalOp.{u} (univ : Set ℝ)).1 ⟶ NFin.{u + 1} =>
    φ.app (op ⦋1⦌) (ComposableArrows.mk₁ f :)) hT).trans
    (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)

/-- The projection of a family to one of its members. -/
def toMember (X : Fam.{u} (univ : Set ℝ)) (i : Fin X.card) :
    X ⟶ Fam.single (X.down.2 i).2 :=
  Fam.homMk (Y := Fam.single (X.down.2 i).2) (fun j => if j = i then some 0 else none)
    ⟨fun j j' l hj hj' hne => by
      rcases eq_or_ne j i with rfl | h
      · rcases eq_or_ne j' j with rfl | h'
        · exact absurd rfl hne
        · simp [h'] at hj'
      · simp [h] at hj,
    fun j l hj => by
      rcases eq_or_ne j i with rfl | h
      · exact subset_rfl
      · simp [h] at hj⟩

theorem isCoCartesianEdge_toMember (X : Fam.{u} (univ : Set ℝ)) (i : Fin X.card) :
    IsCoCartesianEdge (IntervalOp.proj.{u} univ) (ComposableArrows.mk₁ (toMember X i)) := by
  refine Fam.isCoCartesianEdge_of_mem_eq _ fun j => ?_
  obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) j 0
  refine subset_antisymm (Fam.subset_pushMem X _ (if_pos rfl)) ?_
  refine iUnion₂_subset fun i' hi' => ?_
  rcases eq_or_ne i' i with rfl | h
  · exact subset_rfl
  · simp [toMember, h] at hi'

/-- An algebra on the line inverts the morphisms of families that keep the indices and are
isotopy equivalences on the members. -/
theorem isInvertibleEdge_app_homMk_some (hT : IntervalOp.IsAlgebra univ q T) {k : ℕ}
    (A B : Fin k → {U : Set ℝ // IsDiscLike univ U})
    (h : ∀ i, IntervalOp.IsIsotopyEquivalence univ (A i).1 (B i).1)
    (hAB : Fam.IsAdmissible (Fam.of.{u} A) (Fam.of B) some) :
    IsInvertibleEdge (Edge.mk' (T.app (op ⦋1⦌)
      (ComposableArrows.mk₁ (Fam.homMk (X := Fam.of A) (Y := Fam.of B) some hAB) :))) := by
  have hq : IsSymmetricMonoidal q := hT.1
  have hin := hq.isCoCartesianFibration.1
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have : Quasicategory V := quasicategory_of_innerFibration q
  have hinv : ∀ e : V _⦋1⦌, IsInvertibleEdge (Edge.mk' e) → IsCoCartesianEdge q e := fun e he =>
    isCoCartesianEdge_of_isEquivalenceEdge hin ((isInvertibleEdge_iff_isEquivalenceEdge _).1 he)
  have htri : ∀ {X Y Z : Fam.{u} (univ : Set ℝ)} (f : X ⟶ Y) (g : Y ⟶ Z), ∃ t : V _⦋2⦌,
      V.δ 2 t = T.app (op ⦋1⦌) (ComposableArrows.mk₁ f :) ∧
        V.δ 0 t = T.app (op ⦋1⦌) (ComposableArrows.mk₁ g :) ∧
          V.δ 1 t = T.app (op ⦋1⦌) (ComposableArrows.mk₁ (f ≫ g) :) := fun f g =>
    ⟨T.app (op ⦋2⦌) (ComposableArrows.mk₂ f g :),
      (δ_naturality_apply T 2 _).symm.trans (congrArg _ (nerve.δ₂_mk₂_eq f g)),
      (δ_naturality_apply T 0 _).symm.trans (congrArg _ (nerve.δ₀_mk₂_eq f g)),
      (δ_naturality_apply T 1 _).symm.trans (congrArg _ (nerve.δ₁_mk₂_eq f g))⟩
  let f : Fam.of.{u} A ⟶ Fam.of B := Fam.homMk some hAB
  have hmem : T.app (op ⦋1⦌) (ComposableArrows.mk₁ f :) ∈
      (fibre q (NFin.pt k)).obj (op ⦋1⦌) :=
    (Subcomplex.mem_ofSimplex_obj_iff (NFin.pt.{u + 1} k) _).2 ⟨SimplexCategory.σ 0,
      ((app_mk₁ hT.2.1.1 f).trans (nerve.σ_zero_nerveEquiv_symm (FinPtd.of.{u + 1} k)).symm).symm⟩
  refine isInvertibleEdge_of_edge_eq
    (f := (Edge.mk' (⟨_, hmem⟩ : (fibre q (NFin.pt.{u + 1} k) : SSet.{u + 1}) _⦋1⦌)).map
      (fibre q (NFin.pt k)).ι) rfl
    ((isInvertibleEdge_of_forall_rho _ fun i => ?_).map _)
  let a := toMember (Fam.of A) i
  let b := toMember (Fam.of B) i
  let c : Fam.single.{u} (A i).2 ⟶ Fam.single (B i).2 :=
    Fam.homMk some (Fam.isAdmissible_some_single _ _ (h i).subset)
  obtain ⟨t, h₂, h₀, h₁⟩ := htri f b
  obtain ⟨t', h₂', h₀', h₁'⟩ := htri a c
  refine ⟨t, h₂,
    h₀.symm ▸ hT.2.1.2 _ (isCoCartesianEdge_toMember (Fam.of.{u} B) i), ?_, ?_⟩
  · rw [h₀]
    exact app_mk₁ hT.2.1.1 b
  · have e : f ≫ b = a ≫ c :=
      Fam.hom_ext (funext fun j => (Option.bind_fun_some _).symm)
    rw [h₁, e, ← h₁']
    exact IsCoCartesianEdge.comp_triangle hin t'
      (h₂'.symm ▸ hT.2.1.2 _ (isCoCartesianEdge_toMember (Fam.of.{u} A) i))
      (h₀'.symm ▸ hinv _ (by
        refine isInvertibleEdge_of_edge_eq
          (f := (IntervalOp.inclEdge.{u} (h i).isDiscLike_left (h i).isDiscLike_right
            (h i).subset).map T) ?_ (hT.2.2 (A i).1 (B i).1 (h i))
        rfl))

end LineFamily

end FactorizationHomology.Bridge
