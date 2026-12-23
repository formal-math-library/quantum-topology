import Canon.AlgebraicTopology.SimplicialCategory.DwyerKan
import Canon.AlgebraicTopology.SimplicialCategory.PathComponentCategory
import Mathlib.AlgebraicTopology.SimplicialCategory.SimplicialObject

/-!
# Tests for the path component category of a simplicial category
-/

namespace CategoryTheory.SimplicialCategory.PathComponentCategorySanity

universe v u

open CategoryTheory MonoidalCategory Simplicial Opposite SimplicialCategory SSet

/-- The morphisms from `x` to `y` in the path component category of `C`. -/
abbrev PHom (C : Type u) [EnrichedCategory SSet.{v} C] (x y : C) : Type v :=
  @Quiver.Hom C (pathComponentCategory C).toQuiver x y

section General

variable (C : Type u) [EnrichedCategory SSet.{v} C]

/-- The morphisms of `π₀ C` from `x` to `y` are the path components of the mapping space. -/
theorem hom_eq (x y : C) : PHom C x y = π₀ (x ⟶[SSet.{v}] y) :=
  rfl

/-- The identity of `x` in `π₀ C` is the component of the identity vertex of `Map(x, x)`. -/
theorem id_eq_mk (x : C) :
    @CategoryStruct.id C (pathComponentCategory C).toCategoryStruct x =
      π₀.mk ((eId SSet.{v} x).app (op ⦋0⦌) PUnit.unit) :=
  rfl

/-- The composite in `π₀ C` of the components of two vertices is the component of their
composite in `C`. -/
theorem mk_comp_mk {x y z : C} (a : (x ⟶[SSet.{v}] y) _⦋0⦌) (b : (y ⟶[SSet.{v}] z) _⦋0⦌) :
    @CategoryStruct.comp C (pathComponentCategory C).toCategoryStruct x y z (π₀.mk a) (π₀.mk b) =
      π₀.mk ((eComp SSet.{v} x y z).app (op ⦋0⦌) (a, b)) :=
  rfl

/-- Every morphism of `π₀ C` is the component of a vertex of the mapping space. -/
theorem exists_mk_eq {x y : C} (f : PHom C x y) : ∃ a : (x ⟶[SSet.{v}] y) _⦋0⦌, π₀.mk a = f :=
  π₀.mk_surjective f

/-- Two vertices of a mapping space joined by an edge are one morphism of `π₀ C`. -/
theorem mk_eq_mk_of_edge {x y : C} {a b : (x ⟶[SSet.{v}] y) _⦋0⦌} (e : Edge a b) :
    (π₀.mk a : PHom C x y) = π₀.mk b :=
  π₀.sound e

end General

section Ordinary

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- For a simplicial category `C` with its underlying ordinary category, sending a morphism to
the component of its vertex respects composition: composition in `π₀ C` is induced from `C`. -/
theorem mk_homEquiv'_comp {K L M : C} (f : K ⟶ L) (g : L ⟶ M) :
    (π₀.mk (homEquiv' K M (f ≫ g)) : PHom C K M) =
      @CategoryStruct.comp C (pathComponentCategory C).toCategoryStruct K L M
        (π₀.mk (homEquiv' K L f)) (π₀.mk (homEquiv' L M g)) :=
  congrArg π₀.mk (congrArg (fun φ : 𝟙_ SSet.{v} ⟶ sHom K M => φ.app (op ⦋0⦌) PUnit.unit)
    (eHomEquiv_comp SSet.{v} f g))

/-- For a simplicial category `C` with its underlying ordinary category, the identity of `K` in
`π₀ C` is the component of the vertex of the identity of `K`. -/
theorem mk_homEquiv'_id (K : C) :
    (π₀.mk (homEquiv' K K (𝟙 K)) : PHom C K K) =
      @CategoryStruct.id C (pathComponentCategory C).toCategoryStruct K :=
  congrArg π₀.mk (congrArg (fun φ : 𝟙_ SSet.{v} ⟶ sHom K K => φ.app (op ⦋0⦌) PUnit.unit)
    (eHomEquiv_id SSet.{v} K))

end Ordinary

section SSetExample

/-- The `1`-simplex of `sHom Δ[0] Δ[1]` whose `m`-simplices are all maps `⦋m⦌ → ⦋1⦌`: the
straight-line homotopy from the vertex `0` to the vertex `1`. -/
def vertexPath : (sHom (Δ[0] : SSet.{0}) Δ[1]) _⦋1⦌ where
  app _ a := ↾fun _ => stdSimplex.objEquiv.symm a.unop
  naturality _ _ := rfl

/-- In `π₀ sSet` the two vertices `Δ[0] ⟶ Δ[1]`, distinct maps of simplicial sets, are one
morphism: they are joined by an edge of the mapping space. -/
theorem sSet_mk_δ_one_eq_mk_δ_zero :
    (π₀.mk (homEquiv' (Δ[0] : SSet.{0}) Δ[1] (stdSimplex.δ (1 : Fin 2))) :
        PHom SSet.{0} Δ[0] Δ[1]) =
      π₀.mk (homEquiv' (Δ[0] : SSet.{0}) Δ[1] (stdSimplex.δ (0 : Fin 2))) := by
  refine π₀.sound (Edge.mk vertexPath ?_ ?_) <;>
  · apply Functor.functorHom_ext
    intro Y f
    ext t
    change ULift.up _ = ULift.up _
    congr 1
    exact congrArg (· ≫ SimplexCategory.δ _) (Subsingleton.elim _ _)

/-- A map `Δ[0] ⟶ Δ[1]` is one of the two vertices. -/
theorem eq_δ_of_hom_stdSimplex_zero_one (f : (Δ[0] : SSet.{0}) ⟶ Δ[1]) :
    f = stdSimplex.δ (1 : Fin 2) ∨ f = stdSimplex.δ (0 : Fin 2) := by
  have hf : f = SSet.const (SSet.yonedaEquiv f) := by
    rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  rw [hf, stdSimplex.δ_one_eq_const, stdSimplex.δ_zero_eq_const,
    ← stdSimplex.obj₀Equiv.symm_apply_apply (SSet.yonedaEquiv f)]
  generalize stdSimplex.obj₀Equiv (SSet.yonedaEquiv f) = i
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- In `π₀ sSet` there is exactly one morphism from `Δ[0]` to `Δ[1]`, although there are two maps
of simplicial sets: the mapping space is connected. -/
theorem sSet_subsingleton_hom : Subsingleton (PHom SSet.{0} Δ[0] Δ[1]) := by
  have h : ∀ f : (Δ[0] : SSet.{0}) ⟶ Δ[1],
      (π₀.mk (homEquiv' (Δ[0] : SSet.{0}) Δ[1] f) : PHom SSet.{0} Δ[0] Δ[1]) =
        π₀.mk (homEquiv' (Δ[0] : SSet.{0}) Δ[1] (stdSimplex.δ (0 : Fin 2))) := by
    intro f
    rcases eq_δ_of_hom_stdSimplex_zero_one f with rfl | rfl
    · exact sSet_mk_δ_one_eq_mk_δ_zero
    · rfl
  refine ⟨fun a b => ?_⟩
  induction a using π₀.rec with | mk x => ?_
  induction b using π₀.rec with | mk y => ?_
  obtain ⟨f, rfl⟩ := (homEquiv' (Δ[0] : SSet.{0}) Δ[1]).surjective x
  obtain ⟨g, rfl⟩ := (homEquiv' (Δ[0] : SSet.{0}) Δ[1]).surjective y
  exact (h f).trans (h g).symm

/-- In `π₀ sSet` there is no morphism from `Δ[0]` to the empty simplicial set. -/
theorem sSet_isEmpty_hom :
    IsEmpty (PHom SSet.{0} Δ[0] ((Functor.const SimplexCategoryᵒᵖ).obj PEmpty.{1})) :=
  ⟨fun f => by
    induction f using π₀.rec with
    | mk x => exact PEmpty.elim (x.app (op ⦋0⦌) (𝟙 _) (stdSimplex.const 0 0 (op ⦋0⦌)))⟩

/-- In `π₀ sSet` there is a morphism from the empty simplicial set to `Δ[0]`. -/
theorem sSet_nonempty_hom :
    Nonempty (PHom SSet.{0} ((Functor.const SimplexCategoryᵒᵖ).obj PEmpty.{1}) Δ[0]) :=
  ⟨π₀.mk (homEquiv' _ _ { app _ := ↾fun x => PEmpty.elim x })⟩

/-- The `1`-simplex of `sHom Δ[1] Δ[1]` given by `min`: the contraction of `Δ[1]` onto its
vertex `0`, a homotopy from the constant map at `0` to the identity. -/
def minPath : (sHom (Δ[1] : SSet.{0}) Δ[1]) _⦋1⦌ where
  app _ a := ↾fun x => stdSimplex.objMk
    ⟨fun i => min (stdSimplex.asOrderHom x i) (a.unop.toOrderHom i),
      fun _ _ hij => min_le_min ((stdSimplex.asOrderHom x).monotone hij)
        (a.unop.toOrderHom.monotone hij)⟩
  naturality _ _ := rfl

/-- The contraction `minPath` starts at the constant map at the vertex `0`. -/
theorem minPath_src (p : (Δ[1] : SSet.{0}) ⟶ Δ[0]) :
    (sHom (Δ[1] : SSet.{0}) Δ[1]).δ 1 minPath =
      homEquiv' (Δ[1] : SSet.{0}) Δ[1] (p ≫ stdSimplex.δ (1 : Fin 2)) := by
  have h₀ : ∀ (a : Fin 2) (b b' : Fin 1), min a ((SimplexCategory.δ (1 : Fin 2)).toOrderHom b) =
      (SimplexCategory.δ (1 : Fin 2)).toOrderHom b' := by
    decide
  apply Functor.functorHom_ext
  intro Y f
  ext t
  obtain ⟨m⟩ := Y
  induction m using SimplexCategory.rec with | _ d => ?_
  exact SSet.stdSimplex.ext _ _ fun i => h₀ _ _ _

/-- The contraction `minPath` ends at the identity of `Δ[1]`. -/
theorem minPath_tgt :
    (sHom (Δ[1] : SSet.{0}) Δ[1]).δ 0 minPath = homEquiv' (Δ[1] : SSet.{0}) Δ[1] (𝟙 _) := by
  have h₁ : ∀ (a : Fin 2) (b : Fin 1),
      min a ((SimplexCategory.δ (0 : Fin 2)).toOrderHom b) = a := by
    decide
  apply Functor.functorHom_ext
  intro Y f
  ext t
  obtain ⟨m⟩ := Y
  induction m using SimplexCategory.rec with | _ d => ?_
  exact SSet.stdSimplex.ext _ _ fun i => h₁ _ _

/-- In `π₀ sSet` the contractible simplicial set `Δ[1]` is isomorphic to the point `Δ[0]`: the
collapse and the vertex `0` are inverse to each other, the composite `Δ[1] ⟶ Δ[0] ⟶ Δ[1]` being
joined to the identity by an edge of the mapping space. -/
theorem sSet_nonempty_iso_stdSimplex_one_zero :
    Nonempty (@Iso SSet.{0} (pathComponentCategory SSet.{0}) Δ[1] Δ[0]) :=
  ⟨@Iso.mk SSet.{0} (pathComponentCategory SSet.{0}) Δ[1] Δ[0]
    (π₀.mk (homEquiv' _ _ (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{0}))))
    (π₀.mk (homEquiv' _ _ (stdSimplex.δ (1 : Fin 2))))
    ((mk_homEquiv'_comp _ _).symm.trans
      ((π₀.sound (Edge.mk minPath (minPath_src _) minPath_tgt)).trans (mk_homEquiv'_id _)))
    ((mk_homEquiv'_comp _ _).symm.trans
      ((congrArg (fun g : (Δ[0] : SSet.{0}) ⟶ Δ[0] => π₀.mk (homEquiv' _ _ g))
        (stdSimplex.isTerminalObj₀.hom_ext _ _)).trans (mk_homEquiv'_id _)))⟩

/-- In the category of simplicial sets itself `Δ[1]` is not isomorphic to `Δ[0]`: it has two
vertices. -/
theorem sSet_not_nonempty_iso_stdSimplex_one_zero :
    ¬ Nonempty ((Δ[1] : SSet.{0}) ≅ Δ[0]) := by
  rintro ⟨e⟩
  have key : ∀ a : (Δ[1] : SSet.{0}) _⦋0⦌, e.inv.app _ (e.hom.app _ a) = a := fun a =>
    congrArg (fun g : (Δ[1] : SSet.{0}) ⟶ Δ[1] => g.app (op ⦋0⦌) a) e.hom_inv_id
  have h01 : stdSimplex.const 1 0 (op ⦋0⦌) =
      (stdSimplex.const 1 1 (op ⦋0⦌) : (Δ[1] : SSet.{0}) _⦋0⦌) :=
    (key _).symm.trans ((congrArg (e.inv.app (op ⦋0⦌))
      (stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _))).trans (key _))
  exact absurd (congrArg stdSimplex.obj₀Equiv h01) (by decide)

end SSetExample

section Monoid

/-- A one-element type, carrying the simplicial category of a monoid `M`. -/
def MonoidCat (_ : Type) : Type := PUnit

/-- The simplicial category with one object whose mapping space is the constant simplicial set
on a monoid `M`, composed by the multiplication of `M` in diagrammatic order. -/
instance monoidCat (M : Type) [Monoid M] : EnrichedCategory SSet.{0} (MonoidCat M) where
  Hom _ _ := (Functor.const SimplexCategoryᵒᵖ).obj M
  id _ := { app _ := ↾fun _ => (1 : M) }
  comp _ _ _ := { app _ := ↾fun p => Mul.mul (α := M) p.1 p.2 }
  id_comp _ _ := by ext n x; exact one_mul (M := M) x
  comp_id _ _ := by ext n x; exact mul_one (M := M) x
  assoc _ _ _ _ := by ext n x; exact mul_assoc (G := M) _ _ _

/-- The morphism of the path component category of `MonoidCat M` given by an element of `M`. -/
def ofMonoid {M : Type} [Monoid M] (m : M) :
    PHom (MonoidCat M) PUnit.unit PUnit.unit :=
  π₀.mk (X := (Functor.const SimplexCategoryᵒᵖ).obj M) m

/-- For a monoid `M` seen as a simplicial category with discrete mapping space, composition in
the path component category is the multiplication of `M`, in diagrammatic order. -/
theorem ofMonoid_comp {M : Type} [Monoid M] (m n : M) :
    @CategoryStruct.comp (MonoidCat M) (pathComponentCategory (MonoidCat M)).toCategoryStruct
      PUnit.unit PUnit.unit PUnit.unit (ofMonoid m) (ofMonoid n) = ofMonoid (m * n) :=
  rfl

/-- For a monoid `M` seen as a simplicial category, the identity of the path component category
is the unit of `M`. -/
theorem ofMonoid_one {M : Type} [Monoid M] :
    @CategoryStruct.id (MonoidCat M) (pathComponentCategory (MonoidCat M)).toCategoryStruct
      PUnit.unit = ofMonoid (1 : M) :=
  rfl

/-- For a monoid `M` seen as a simplicial category, the morphisms of the path component category
are the elements of `M`: a discrete mapping space has one component for each point. -/
theorem ofMonoid_bijective (M : Type) [Monoid M] : Function.Bijective (ofMonoid (M := M)) := by
  refine ⟨fun m n h => ?_, fun f => ?_⟩
  · exact congrArg (π₀.lift (X := (Functor.const SimplexCategoryᵒᵖ).obj M) id
      (fun _ _ e => e.src_eq.symm.trans e.tgt_eq)) h
  · induction f using π₀.rec with
    | mk x => exact ⟨x, rfl⟩

end Monoid

section Min

/-- The constant map at the vertex `1` of `Δ[1]`, the unit of `min`. -/
def stdSimplexOneTop : 𝟙_ SSet.{0} ⟶ Δ[1] where
  app m := ↾fun _ => stdSimplex.const 1 1 m
  naturality _ _ _ := rfl

/-- `min : Δ[1] ⊗ Δ[1] ⟶ Δ[1]`, vertex by vertex. -/
def stdSimplexOneMin : (Δ[1] : SSet.{0}) ⊗ Δ[1] ⟶ Δ[1] where
  app _ := ↾fun x => stdSimplex.objMk
    ⟨fun i => min (stdSimplex.asOrderHom x.1 i) (stdSimplex.asOrderHom x.2 i),
      fun _ _ hij => min_le_min ((stdSimplex.asOrderHom x.1).monotone hij)
        ((stdSimplex.asOrderHom x.2).monotone hij)⟩
  naturality _ _ _ := rfl

/-- A one-element type, carrying the simplicial category `minSimplicial`. -/
def MinCat : Type := PUnit

/-- The simplicial category with one object whose mapping space is `Δ[1]`, composed by `min`,
with the vertex `1` as identity. -/
instance minSimplicial : EnrichedCategory SSet.{0} MinCat where
  Hom _ _ := Δ[1]
  id _ := stdSimplexOneTop
  comp _ _ _ := stdSimplexOneMin
  id_comp _ _ := by
    ext ⟨m⟩ x
    induction m using SimplexCategory.rec with | _ d => ?_
    exact SSet.stdSimplex.ext _ _ fun i => min_eq_right (Fin.le_last _)
  comp_id _ _ := by
    ext ⟨m⟩ x
    induction m using SimplexCategory.rec with | _ d => ?_
    exact SSet.stdSimplex.ext _ _ fun i => min_eq_left (Fin.le_last _)
  assoc _ _ _ _ := by
    ext ⟨m⟩ x
    induction m using SimplexCategory.rec with | _ d => ?_
    exact SSet.stdSimplex.ext _ _ fun i => min_assoc _ _ _

/-- The path component category of `MinCat` has one morphism, although the mapping space `Δ[1]`
has two vertices, the idempotent `0` and the identity `1`: they are joined by the edge of `Δ[1]`.
-/
theorem minCat_subsingleton_hom : Subsingleton (PHom MinCat PUnit.unit PUnit.unit) := by
  have h : ∀ v : (Δ[1] : SSet.{0}) _⦋0⦌, π₀.mk v = π₀.mk (stdSimplex.const 1 0 (op ⦋0⦌)) := by
    intro v
    rw [← stdSimplex.obj₀Equiv.symm_apply_apply v]
    generalize stdSimplex.obj₀Equiv v = i
    fin_cases i
    · rfl
    · exact (π₀.sound (Edge.mk (stdSimplex.edge 1 0 1 (by decide))
        (SSet.stdSimplex.ext _ _ fun i => by fin_cases i; rfl)
        (SSet.stdSimplex.ext _ _ fun i => by fin_cases i; rfl))).symm
  refine ⟨fun a b => ?_⟩
  induction a using π₀.rec with | mk v => ?_
  induction b using π₀.rec with | mk w => ?_
  exact (h v).trans (h w).symm

end Min

section Link

/-- An object of `C`, viewed in the library's `HomotopyCategory C`. -/
def ho {C : Type u} [EnrichedCategory SSet.{v} C] (X : C) : HomotopyCategory C := X

/-- The path component category is the library's `HomotopyCategory`, which is built by change of
base along `π₀`: there is a functor between them that is the identity on objects and bijective on
morphisms. -/
theorem exists_functor_homotopyCategory (C : Type u) [EnrichedCategory SSet.{v} C] :
    letI := pathComponentCategory C
    ∃ F : C ⥤ HomotopyCategory C,
      (∀ x, F.obj x = ho x) ∧ ∀ x y : C, Function.Bijective (F.map (X := x) (Y := y)) := by
  let _ := pathComponentCategory C
  refine ⟨{ obj := ho
            map := fun {x y} (f : π₀ (x ⟶[SSet.{v}] y)) => (f : ho x ⟶ ho y)
            map_id := fun _ => rfl
            map_comp := fun {x y z} f g => ?_ }, fun _ => rfl, fun _ _ => Function.bijective_id⟩
  induction f using π₀.rec with
  | mk a =>
    induction g using π₀.rec with
    | mk b => rfl

end Link

end CategoryTheory.SimplicialCategory.PathComponentCategorySanity
