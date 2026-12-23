/-
Normal forms of the morphisms out of the image of a monoidal dg functor.
-/
import Canon.Lemmas.ChainFactorization.DerivedExtension.Induced
import Canon.Lemmas.ChainFactorization.AnnulusFreeness.Triangular

/-!
# Normal forms

A normal form for a monoidal dg functor `f : A ⟶ B` gives, at each `b`, weighted generators
`x i : f (T i) ⟶ b` with idempotents `π i` of `T i` that fix them, such that the push-forward of
every module `M` at `b` is freely given by the classes of `x i ⊗ π i m`.  Boundaries of generators
have smaller weight, and generators of a tensor product are tensor products of generators.
Costello's annuli and strips give one for open–closed surfaces (his Theorem 6.2.4).

* `Generators`, `Generators.normalMap`: the generators and the map onto the push-forward.
* `Generators.triangular`: in those coordinates the differential is triangular.
* `NormalForm`: generators for which the map is bijective and which split.
-/

universe u

noncomputable section

namespace ChainFactorization.AnnulusFreeness

open CategoryTheory ChainDGCategory DGSymmetricMonoidalCategory DerivedExtension
open DerivedExtension.GComplex
open scoped TensorProduct DirectSum Classical

variable {R : Type u} [CommRing R] {A : Type u} [Category.{u} A] [Preadditive A] [Linear R A]
  [ChainDGCategory R A] [DGSymmetricMonoidalCategory R A] {B : Type u} [Category.{u} B]
  [Preadditive B] [Linear R B] [ChainDGCategory R B] [DGSymmetricMonoidalCategory R B]

/-- Weighted generators of the morphisms out of the image of `f`. -/
structure Generators (f : DGSymmetricMonoidalFunctor R A B) where
  /-- The generators with target `b`. -/
  Index : B → Type u
  /-- The object over the source of a generator. -/
  base : ∀ {b}, Index b → A
  /-- The generator. -/
  gen : ∀ {b} (i : Index b), f.obj (base i) ⟶ b
  /-- Its degree. -/
  genDeg : ∀ {b}, Index b → ℤ
  gen_mem : ∀ {b} (i : Index b), gen i ∈ homDeg (f.obj (base i)) b (genDeg i)
  /-- Its weight. -/
  weight : ∀ {b}, Index b → ℕ
  /-- The projection onto the nondegenerate part. -/
  proj : ∀ {b} (i : Index b), base i ⟶ base i
  proj_mem : ∀ {b} (i : Index b), closedDegZero A (proj i)
  proj_idem : ∀ {b} (i : Index b), proj i ≫ proj i = proj i
  proj_gen : ∀ {b} (i : Index b), f.map (proj i) ≫ gen i = gen i
  d_gen : ∀ {b} (i : Index b), ChainDGCategory.d _ _ (gen i) ∈
    Submodule.span R {g : f.obj (base i) ⟶ b |
      ∃ (k : Index b) (φ : base i ⟶ base k), weight k < weight i ∧ g = f.map φ ≫ gen k}

/-- A closed morphism of degree zero acts by a chain map. -/
theorem act_d {C : Type u} [Category.{u} C] [Preadditive C] [Linear R C] [ChainDGCategory R C]
    [DGSymmetricMonoidalCategory R C] (M : LeftModule.{u, u, u, u} R C) {a a' : C} {φ : a ⟶ a'}
    (hφ : closedDegZero C φ) (x : M.obj a) : M.d a' (M.act φ x) = M.act φ (M.d a x) := by
  rw [M.d_act x hφ.1, hφ.2, map_zero, LinearMap.zero_apply, zero_add, Int.negOnePow_zero, one_smul]

namespace Generators

variable {f : DGSymmetricMonoidalFunctor R A B} (G : Generators f)
  (M : LeftModule.{u, u, u, u} R A) {b : B}

/-- The nondegenerate part of the value at the source of a generator. -/
abbrev Part (i : G.Index b) : Submodule R (M.obj (G.base i)) :=
  LinearMap.range (M.act (G.proj i))

/-- The projection onto the nondegenerate part. -/
def toPart (i : G.Index b) : M.obj (G.base i) →ₗ[R] G.Part M i :=
  (M.act (G.proj i)).rangeRestrict

theorem coe_toPart (i : G.Index b) (a : M.obj (G.base i)) :
    (G.toPart M i a : M.obj (G.base i)) = M.act (G.proj i) a :=
  rfl

theorem act_proj_act_proj (i : G.Index b) (a : M.obj (G.base i)) :
    M.act (G.proj i) (M.act (G.proj i) a) = M.act (G.proj i) a := by
  rw [← M.act_comp, G.proj_idem]

theorem toPart_coe (i : G.Index b) (v : G.Part M i) : G.toPart M i v = v := by
  obtain ⟨_, a, rfl⟩ := v
  exact Subtype.ext (G.act_proj_act_proj M i a)

/-- The differential of a nondegenerate part. -/
def partD (i : G.Index b) : G.Part M i →ₗ[R] G.Part M i :=
  (M.d (G.base i)).restrict fun v ⟨a, ha⟩ => ⟨M.d _ a, by rw [← act_d M (G.proj_mem i), ha]⟩

theorem partD_toPart (i : G.Index b) (a : M.obj (G.base i)) :
    G.partD M i (G.toPart M i a) = G.toPart M i (M.d _ a) :=
  Subtype.ext (act_d M (G.proj_mem i) a)

/-- The classes of the generators, paired with nondegenerate elements. -/
def normalMap (b : B) :
    (⨁ i : G.Index b, G.Part M i) →ₗ[R] (inducedComplex f (RelMorphisms.top R A) M b).carrier :=
  DirectSum.toModule R (G.Index b) _ fun i =>
    inducedClass f (RelMorphisms.top R A) M b (G.base i) (G.gen i) ∘ₗ (G.Part M i).subtype

theorem inducedClass_gen_proj (i : G.Index b) (a : M.obj (G.base i)) :
    inducedClass f (RelMorphisms.top R A) M b (G.base i) (G.gen i) (M.act (G.proj i) a) =
      inducedClass f (RelMorphisms.top R A) M b (G.base i) (G.gen i) a := by
  rw [← inducedClass_rel f M b (by rw [RelMorphisms.span_top]; exact Submodule.mem_top),
    G.proj_gen]

theorem normalMap_lof (i : G.Index b) (a : M.obj (G.base i)) :
    G.normalMap M b (DirectSum.lof R _ (fun j => G.Part M j) i (G.toPart M i a)) =
      inducedClass f (RelMorphisms.top R A) M b (G.base i) (G.gen i) a := by
  rw [normalMap, DirectSum.toModule_lof]
  exact G.inducedClass_gen_proj M i a

/-- Classes of boundaries of generators come from smaller weights. -/
theorem inducedClass_d_gen_mem (i : G.Index b) (a : M.obj (G.base i)) :
    inducedClass f (RelMorphisms.top R A) M b (G.base i) (ChainDGCategory.d _ _ (G.gen i)) a ∈
      (weightFiltration R (fun j => G.Part M j) G.weight (G.weight i)).map (G.normalMap M b) := by
  refine (Submodule.span_le.2 ?_ : Submodule.span R _ ≤
    ((weightFiltration R (fun j => G.Part M j) G.weight (G.weight i)).map (G.normalMap M b)).comap
      ((inducedClass f (RelMorphisms.top R A) M b (G.base i)).flip a)) (G.d_gen i)
  rintro _ ⟨k, φ, hk, rfl⟩
  refine ⟨DirectSum.lof R _ (fun j => G.Part M j) k (G.toPart M k (M.act φ a)),
    lof_mem_weightFiltration hk _, ?_⟩
  rw [normalMap_lof, LinearMap.flip_apply,
    inducedClass_rel f M b (by rw [RelMorphisms.span_top]; exact Submodule.mem_top)]

/-- The differential of a generator paired with an element, up to smaller weights. -/
theorem d_normalMap_lof (i : G.Index b) (v : G.Part M i) :
    ∃ z ∈ weightFiltration R (fun j => G.Part M j) G.weight (G.weight i),
      (inducedComplex f (RelMorphisms.top R A) M b).d
          (G.normalMap M b (DirectSum.lof R _ (fun j => G.Part M j) i v)) =
        G.normalMap M b (DirectSum.lof R _ (fun j => G.Part M j) i
          (koszul R (G.genDeg i) • G.partD M i v) + z) := by
  obtain ⟨z, hz, hze⟩ := G.inducedClass_d_gen_mem M i (v : M.obj (G.base i))
  refine ⟨z, hz, ?_⟩
  rw [← G.toPart_coe M i v, normalMap_lof, d_inducedClass f _ M b (G.gen_mem i), map_add, hze,
    partD_toPart, map_smul, map_smul, normalMap_lof, add_comm]

/-- **Triangularity.** In the coordinates of generators the differential keeps the summand up to
smaller weights. -/
theorem triangular (hb : Function.Bijective (G.normalMap M b))
    {D : (⨁ i : G.Index b, G.Part M i) →ₗ[R] ⨁ i : G.Index b, G.Part M i}
    (hD : ∀ t, G.normalMap M b (D t) =
      (inducedComplex f (RelMorphisms.top R A) M b).d (G.normalMap M b t))
    (i : G.Index b) (v : G.Part M i) (j : G.Index b) (hij : G.weight i ≤ G.weight j) :
    D (DirectSum.lof R _ (fun j => G.Part M j) i v) j =
      DirectSum.lof R _ (fun j => G.Part M j) i (koszul R (G.genDeg i) • G.partD M i v) j := by
  obtain ⟨z, hz, h⟩ := G.d_normalMap_lof M i v
  rw [hb.1 ((hD _).trans h), DirectSum.add_apply, hz j hij, add_zero]

end Generators

variable {f : DGSymmetricMonoidalFunctor R A B}

/-- Generators that give all push-forwards freely and split along tensor products. -/
structure NormalForm (s : Splitting f) extends Generators f where
  bijective_normalMap : ∀ (M : LeftModule.{u, u, u, u} R A) (b : B),
    Function.Bijective (toGenerators.normalMap M b)
  /-- Generators of a tensor product are pairs of generators. -/
  pair : ∀ b b' : B, Index b × Index b' ≃ Index (tensorObj b b')
  weight_pair : ∀ {b b'} (i : Index b) (i' : Index b'),
    weight (pair b b' (i, i')) = weight i + weight i'
  genDeg_pair : ∀ {b b'} (i : Index b) (i' : Index b'),
    genDeg (pair b b' (i, i')) = genDeg i + genDeg i'
  /-- The identification of the sources. -/
  relabel : ∀ {b b'} (i : Index b) (i' : Index b'),
    tensorObj (base i) (base i') ≅ base (pair b b' (i, i'))
  relabel_mem : ∀ {b b'} (i : Index b) (i' : Index b'), closedDegZero A (relabel i i').hom
  gen_pair : ∀ {b b'} (i : Index b) (i' : Index b'),
    s.ν (base i) (base i') ≫ tensorHom (gen i) (gen i') =
      f.map (relabel i i').hom ≫ gen (pair b b' (i, i'))
  proj_pair : ∀ {b b'} (i : Index b) (i' : Index b'),
    tensorHom (proj i) (proj i') ≫ (relabel i i').hom =
      (relabel i i').hom ≫ proj (pair b b' (i, i'))

end ChainFactorization.AnnulusFreeness
