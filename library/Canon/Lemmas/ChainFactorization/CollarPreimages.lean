/-
The preimages of disc-like subsets of an interval under a function on a singular manifold.
-/
import Canon.FactorizationHomology.IntervalAlgebra
import Canon.Lemmas.ChainFactorization.RestrictStructure
import Canon.Lemmas.Topology.Conical.OpenSubspace

/-!
# Preimages of disc-like subsets

A continuous function `g` on a singular manifold `X` with values in `[-1, 1]` sends every family
of disc-like open subsets of the interval to the family of its preimages, which are open
submanifolds, and every inclusion to the inclusion.  A structure on `X` restricts to them, so
that they form a map to families of `B`-manifolds, with a cylinder of inclusions to `X`.

## Main definitions

* `ChainFactorization.preimageFamilies hg`: the families of preimages, as a functor.
* `ChainFactorization.preimageMfld hg st`: the same with the restricted structures.
* `ChainFactorization.preimageCylinder hg st`: the inclusions of the preimages in `X`.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial SSet Topology
open InfinityCat

noncomputable section

namespace ChainFactorization

/-- An embedding as a morphism of families with one member. -/
def oneMemberHom {X Y : SnglrInfty} (a : X ⟶ Y) :
    SnglrFam.single X ⟶ SnglrFam.single Y :=
  ⟨⟨some, fun _ _ _ => a⟩, fun i i' _ _ _ hne _ =>
    absurd (Subsingleton.elim (α := Fin 1) i i') hne⟩


open FactorizationHomology (IntervalOp)

variable {X : SnglrInfty} {g : C(X.space.carrier, ℝ)} (hg : ∀ x, g x ∈ Set.Icc (-1 : ℝ) 1)
include hg

/-- The preimage of a disc-like subset of the interval is open and paracompact. -/
theorem isOpen_preimage {U : Set ℝ} (hU : IntervalOp.IsDiscLike (Set.Icc (-1 : ℝ) 1) U) :
    IsOpen (g ⁻¹' U) ∧ ParacompactSpace (g ⁻¹' U) := by
  obtain ⟨O, hO, rfl⟩ := hU.exists_isOpen
  have e : g ⁻¹' (O ∩ Set.Icc (-1 : ℝ) 1) = g ⁻¹' O :=
    Set.ext fun x => ⟨fun h => h.1, fun h => ⟨h, hg x⟩⟩
  rw [e]
  exact ⟨hO.preimage g.continuous, paracompactSpace_preimage _ hO⟩

/-- The preimage of a disc-like subset of the interval as an open submanifold. -/
def preimagePiece {U : Set ℝ} (hU : IntervalOp.IsDiscLike (Set.Icc (-1 : ℝ) 1) U) : SnglrInfty :=
  haveI := (isOpen_preimage hg hU).2
  X.space.openSubspace (isOpen_preimage hg hU).1

/-- A point of a preimage as a point of the manifold. -/
def preimageVal {U : Set ℝ} (hU : IntervalOp.IsDiscLike (Set.Icc (-1 : ℝ) 1) U)
    (x : (preimagePiece hg hU).space.carrier) : X.space.carrier :=
  Subtype.val x

/-- The inclusion of a preimage in the manifold. -/
def preimageIncl {U : Set ℝ} (hU : IntervalOp.IsDiscLike (Set.Icc (-1 : ℝ) 1) U) :
    preimagePiece hg hU ⟶ X :=
  ⟨fun z => preimageVal hg hU z.2,
    isOpenEmbeddingFamily_of_charts (X := (preimagePiece hg hU).space) (Y := X.space)
      (Fin 0 → ℝ) ⟨⟨Subtype.val, continuous_subtype_val⟩, ContinuousMap.id _, fun _ => rfl⟩ rfl
      (isOpen_preimage hg hU).1.isOpenEmbedding_subtypeVal (fun _ _ h => h) fun x => by
        have := (isOpen_preimage hg hU).2
        obtain ⟨φ, hφ, hx, -, hX⟩ := X.space.exists_chart_openSubspace
          (isOpen_preimage hg hU).1 x (N := Set.univ) isOpen_univ trivial
        exact ⟨φ, hφ, hx, hX⟩⟩

/-- The inclusion of a preimage in a larger one. -/
def preimageMap {U V : Set ℝ} (hU : IntervalOp.IsDiscLike (Set.Icc (-1 : ℝ) 1) U)
    (hV : IntervalOp.IsDiscLike (Set.Icc (-1 : ℝ) 1) V) (h : U ⊆ V) :
    preimagePiece hg hU ⟶ preimagePiece hg hV :=
  ⟨fun z => (Set.inclusion (Set.preimage_mono h) z.2 : g ⁻¹' V),
    isOpenEmbeddingFamily_of_charts (X := (preimagePiece hg hU).space)
      (Y := (preimagePiece hg hV).space) (Fin 0 → ℝ)
      ⟨⟨Set.inclusion (Set.preimage_mono h), continuous_inclusion _⟩, ContinuousMap.id _,
        fun _ => rfl⟩ rfl
      (IsOpenEmbedding.of_comp _ (isOpen_preimage hg hV).1.isOpenEmbedding_subtypeVal
        (isOpen_preimage hg hU).1.isOpenEmbedding_subtypeVal) (fun _ _ h => h) fun x => by
        have := (isOpen_preimage hg hU).2
        have := (isOpen_preimage hg hV).2
        obtain ⟨φ, hφ, hx, -, hX⟩ := X.space.exists_chart_openSubspace
          (isOpen_preimage hg hU).1 x (N := Set.univ) isOpen_univ trivial
        exact ⟨φ, hφ, hx, X.space.mem_charts_openSubspace
          (isOpen_preimage hg hV).1 hX⟩⟩

/-- The families of preimages. -/
def preimageFamilies : IntervalOp.Fam.{0} (Set.Icc (-1 : ℝ) 1) ⥤ SnglrFam where
  obj F := ⟨F.card, fun i => preimagePiece hg (F.down.2 i).2⟩
  map {F G} a := ⟨⟨a.down.1,
      fun i j hij => preimageMap hg (F.down.2 i).2 (G.down.2 j).2 (a.down.2.2 i j hij)⟩,
    fun i i' j hi hi' hne t => Set.disjoint_left.2 fun y => by
      rintro ⟨x, rfl⟩ ⟨x', hx'⟩
      refine Set.disjoint_left.1 (a.down.2.1 i i' j hi hi' hne) x.2 ?_
      have e : (x'.1 : X.space.carrier) = x.1 := congrArg Subtype.val hx'
      rw [← e]
      exact x'.2⟩
  map_id F := SnglrFam.HomSimplex.ext' rfl fun i j h h' => by
    obtain rfl : i = j := Option.some_injective _ h'
    exact Subtype.ext (funext fun z => rfl)
  map_comp a a' := SnglrFam.HomSimplex.ext' rfl fun i l h h' => by
    obtain ⟨j, hj, hl⟩ := Option.bind_eq_some_iff.1 h
    refine Eq.trans ?_ (SnglrFam.compMap_eq _ _ h' hj hl).symm
    exact Subtype.ext (funext fun z => rfl)

/-- The inclusion of the preimage of one disc-like subset in the manifold, as a morphism of
families with one member. -/
def preimagesTo : IntervalOp.Disc.single.{0} (Set.Icc (-1 : ℝ) 1) ⋙ preimageFamilies hg ⟶
    (Functor.const _).obj (SnglrFam.single X) where
  app U := oneMemberHom (preimageIncl hg U.down.2)
  naturality U V a := SnglrFam.HomSimplex.ext' rfl fun i l h h' => by
    obtain rfl : l = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    refine (SnglrFam.compMap_eq ((IntervalOp.Disc.single _ ⋙ preimageFamilies hg).map a)
      (oneMemberHom (preimageIncl hg V.down.2))
      (i := (0 : Fin 1)) (j := (0 : Fin 1)) (l := (0 : Fin 1)) h rfl rfl).trans ?_
    refine Eq.trans ?_ (SnglrFam.compMap_eq (oneMemberHom (preimageIncl hg U.down.2))
      (𝟙 (SnglrFam.single X))
      (i := (0 : Fin 1)) (j := (0 : Fin 1)) (l := (0 : Fin 1)) h' rfl rfl).symm
    exact Subtype.ext (funext fun z => rfl)

/-- The inclusions in the manifold of the members at the two ends of the cylinder of
inclusions. -/
def cylinderIncl : ∀ (p : Fin 2 × IntervalOp.Disc.{0} (Set.Icc (-1 : ℝ) 1))
    (i : Fin ((transformationFunctor (preimagesTo hg)).obj p).card),
    ((transformationFunctor (preimagesTo hg)).obj p).mem i ⟶ X
  | (0, U), _ => preimageIncl hg U.down.2
  | (1, _), _ => 𝟙 X

theorem cylinderIncl_comm : ∀ {p p' : Fin 2 × IntervalOp.Disc.{0} (Set.Icc (-1 : ℝ) 1)}
    (a : p ⟶ p'), IsOver ((transformationFunctor (preimagesTo hg)).map a)
      (cylinderIncl hg p) (cylinderIncl hg p') := by
  rintro ⟨ε, U⟩ ⟨ε', U'⟩ a
  have h₀ : ∀ {V V' : IntervalOp.Disc.{0} (Set.Icc (-1 : ℝ) 1)} (b : V ⟶ V'),
      IsOver ((IntervalOp.Disc.single _ ⋙ preimageFamilies hg).map b)
        (cylinderIncl hg (0, V)) (cylinderIncl hg (0, V')) := fun b i j h =>
    Subtype.ext (funext fun z => rfl)
  have h₁ : ∀ V : IntervalOp.Disc.{0} (Set.Icc (-1 : ℝ) 1),
      IsOver ((preimagesTo hg).app V) (cylinderIncl hg (0, V))
        (cylinderIncl hg (1, V)) := fun V i j h => Category.comp_id _
  have h₂ : ∀ {V V' : IntervalOp.Disc.{0} (Set.Icc (-1 : ℝ) 1)} (b : V ⟶ V'),
      IsOver
        (((Functor.const _).obj (SnglrFam.single X)).map b)
        (cylinderIncl hg (1, V)) (cylinderIncl hg (1, V')) := fun b =>
    IsOver.id (F := SnglrFam.single X) fun _ => 𝟙 X
  fin_cases ε <;> fin_cases ε'
  · exact (IsOver.id _).comp (h₀ a.2)
  · exact (h₁ U).comp (h₂ a.2)
  · exact absurd (leOfHom a.1 : (1 : Fin 2) ≤ 0) (by decide)
  · exact (IsOver.id _).comp (h₂ a.2)


variable {B : CategoryOfBasics} (st : BManifold.BStructure B X)

/-- The families of preimages with the structures restricted from `X`. -/
def preimageMfld :
    (FactorizationHomology.IntervalOp.{0} (Set.Icc (-1 : ℝ) 1)).1 ⟶ BManifold.mfldTensor B ⊤ :=
  restrictStructure (preimageFamilies hg) (fun F i => preimageIncl hg (F.down.2 i).2)
    (fun _ _ _ _ => Subtype.ext (funext fun _ => rfl)) st fun _ _ => trivial

/-- The inclusions of the preimages in `X` with its structure, a cylinder. -/
def preimageCylinder :
    nerve (IntervalOp.Disc.{0} (Set.Icc (-1 : ℝ) 1)) ⊗ Δ[1] ⟶ BManifold.mfldTensor B ⊤ :=
  nerveCylinder _ ≫ restrictStructure (transformationFunctor (preimagesTo hg)) (cylinderIncl hg)
    (fun a i j h => cylinderIncl_comm hg a i j h) st fun _ _ => trivial

end ChainFactorization
