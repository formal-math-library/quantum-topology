import Canon.ChainFactorization.CubeNerve
import Canon.InfinityCat.Models.MonoidLittleCubes
import Canon.Lemmas.ChainFactorization.OperadicNerveFunctorMonoidal
import Canon.Lemmas.Checks.FactorizationHomology.CubeEnvelope.SingleCubes
import Canon.Lemmas.FactorizationHomology.CubeFamiliesEnvelope
import Canon.Lemmas.FurtherTheory.CubeNerve.LittleIntervals
import Canon.Lemmas.FoundationalLemmas.LittleCubesNerveComparison
import Canon.Lemmas.FoundationalLemmas.LittleCubes.Rectilinear
import Canon.Lemmas.InfinityCat.CoCartesianFamilyReplacement
import Canon.Lemmas.FurtherNotions.LittleCubes.Comparison
import Canon.Lemmas.FurtherNotions.LittleCubes.CubeOperad
import Canon.Lemmas.FurtherNotions.LittleCubes.CubeUnions
import Canon.Lemmas.FurtherNotions.LittleCubes.EnvelopeObjects

/-!
# Tests for the little cubes and the unions of cubes as operadic nerves

The map of the little cubes to pointed finite sets, on the operadic nerve of the cube:

* There is one object over every pointed set `⟨m⟩`.  The morphisms are those of Definition 5.1.0.2,
  as spaces: a map of pointed sets `α` and a rectilinear embedding of `□ⁿ × α⁻¹{j}` in `□ⁿ` for
  every `j`.
* It is an ∞-operad, but no coCartesian fibration, unlike the symmetric monoidal envelope.

The isomorphism of the little cubes with the operadic nerve of the cube:

* It keeps objects and morphisms and lies over pointed finite sets.
* The same ∞-operad is the operadic nerve of a simplicial coloured operad with one colour.
* For `n = 0` one gets the maps of pointed finite sets with at most one preimage at each point, for
  `n = 1` the associative ∞-operad.

The symmetric monoidal envelope as the operadic nerve of the unions of cubes:

* A family lies over the set of its members, and a morphism over its map of pointed sets.
* On families of single cubes it is the map of the little cubes.
* Every object is the family of exactly one list of numbers of cubes.
* It is a symmetric monoidal ∞-category, in which the tensor product of a union of `a` cubes and one
  of `b` cubes is the union of `a + b` cubes.
* It is equivalent, over pointed finite sets, to the little cubes with an active map, which is how
  the envelope is constructed.
* Pointed finite sets and the little cubes are not equivalent to it in this way, as the envelope has
  one cube and the empty union over `⟨1⟩`.

Isomorphisms over a simplicial set:

* They are those of the category of simplicial sets over it, so only equal simplices are isomorphic.

The isomorphism of the families of unions of cubes with their operadic nerve:

* The symmetric monoidal envelope of the ∞-operad of little cubes is equivalent, over pointed finite
  sets, to both.  An object with an active map goes to the family of the cubes over each point, and
  the little cubes go to the families of single cubes.
* The isomorphism lies over pointed finite sets.  There is none when all families lie over the empty
  set.
* The family of a vertex has the same numbers of cubes, and every family comes from a vertex.
* A morphism of families of unions of cubes, seen in the framed manifolds, comes back to itself.
* The little cubes are the full simplicial subset on families of single cubes, and there it is their
  own isomorphism.  They are not everything: a union of two cubes is outside.
* Embeddings of one cube in itself are the members of an edge exactly if their images are disjoint.
* The families are pairs of an object of the little cubes and an active map, with morphisms the
  morphisms of little cubes over a map of the targets: the symmetric monoidal envelope.
* The operadic nerve is symmetric monoidal, the tensor product being disjoint union, and an
  embedding carries no choice of path.
-/

noncomputable section

namespace ChainFactorization.CubeNerveSanity

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat FactorizationHomology FurtherNotions

variable {n : ℕ}

/-! ### The little cubes over pointed finite sets -/

/-- The family of `m` copies of the cube lies over `⟨m⟩`. -/
theorem cubeNerveProj_vertex (m : ℕ) :
    (cubeNerveProj n).app _ (OperadicNerve.vertex (SingleCube.copies n m)) = NFin.pt m :=
  OperadicNerve.proj_app_vertex _

/-- There is exactly one object over every pointed finite set. -/
theorem bijective_cubeNerveProj_vertex : Function.Bijective ((cubeNerveProj n).app (op ⦋0⦌)) := by
  have hv : ∀ x : (OperadicNerve (SingleCube.points n) SingleCube.continuous_comp) _⦋0⦌,
      ∃ m, x = OperadicNerve.vertex (SingleCube.copies n m) := fun x =>
    ⟨(OperadicNerve.family x).1, (OperadicNerve.vertex_family x).symm⟩
  refine ⟨fun x y h => ?_, fun y => ?_⟩
  · obtain ⟨m, rfl⟩ := hv x
    obtain ⟨l, rfl⟩ := hv y
    rw [cubeNerveProj_vertex, cubeNerveProj_vertex] at h
    rw [NFin.pt_injective h]
  · exact ⟨_, (cubeNerveProj_vertex (nerveEquiv y).down).trans (nerveEquiv.symm_apply_apply y)⟩

/-- An edge lies over its map of pointed sets: a copy that is left out goes to the base point. -/
theorem cubeNerveProj_edge {m l : ℕ} (F : SingleCube.copies n m ⟶ SingleCube.copies n l) :
    (cubeNerveProj n).app _ (OperadicNerve.edge F) =
      ComposableArrows.mk₁ (X₀ := FinPtd.of.{1} m) (X₁ := FinPtd.of.{1} l)
        (OperadicNerve.Fam.Hom.index F) :=
  OperadicNerve.proj_app_edge F

open FoundationalLemmas.LittleCubes in
/-- The morphisms are those of Definition 5.1.0.2, as spaces: a map of pointed sets `α`, over which
the morphism lies, and, for every `j`, a rectilinear open embedding of `□ⁿ × α⁻¹{j}` in `□ⁿ`, in the
compact-open topology. -/
theorem exists_homeomorph_rect (m l : ℕ) :
    ∃ φ : (SingleCube.copies n m ⟶ SingleCube.copies n l) ≃ₜ
        Σ α : Fin m → Option (Fin l), ∀ j, Rect n {i // α i = some j},
      ∀ F, (cubeNerveProj n).app _ (OperadicNerve.edge F) =
          ComposableArrows.mk₁ (X₀ := FinPtd.of.{1} m) (X₁ := FinPtd.of.{1} l) (φ F).1 ∧
        ∀ (j : Fin l) (i : {i // (φ F).1 i = some j}), ∃ c : RectEmb n,
          F.1 i.1 = Sum.inr ⟨j, c⟩ ∧ ∀ x, (((φ F).2 j).1 (x, i)).1 = c.toFun x.1 := by
  let ψ := (TopCat.homeoOfIso (SingleCube.homIso (SingleCube.copies n m)
    (SingleCube.copies n l))).trans (homHomeo n m l)
  refine ⟨ψ.trans presentationHomeomorph.symm, fun F => ?_⟩
  have h : presentationHomeomorph.symm (ψ F) = ⟨index (ψ F), toRect (ψ F)⟩ :=
    (Equiv.symm_apply_eq _).2 (ofPresentation_toRect (ψ F)).symm
  rw [Homeomorph.trans_apply, h]
  have hα : index (ψ F) = OperadicNerve.Fam.Hom.index F :=
    funext fun i => (homHomeo_index _ i).trans rfl
  refine ⟨(cubeNerveProj_edge F).trans (congrArg (fun α => ComposableArrows.mk₁
    (X₀ := FinPtd.of.{1} m) (X₁ := FinPtd.of.{1} l) α) hα.symm), fun j i => ?_⟩
  obtain ⟨i, hi⟩ := i
  have hs := slotEquiv_eq_some.1 (apply_eq_some (ψ F) hi)
  refine ⟨_, hs, fun x => funext fun a => ?_⟩
  change _ = RectEmb.scale _ a * x.1 a + RectEmb.shift _ a
  exact cubeMap_apply _ x a

/-- Rectilinear embeddings of copies of the cube in the cube make a morphism over the map that sends
every copy to the cube, exactly if their images are disjoint. -/
theorem exists_hom_iff_disjoint {m : ℕ} (c : Fin m → RectEmb n) :
    (∃ F : SingleCube.copies n m ⟶ SingleCube.copies n 1,
      (cubeNerveProj n).app _ (OperadicNerve.edge F) = ComposableArrows.mk₁
        (X₀ := FinPtd.of.{1} m) (X₁ := FinPtd.of.{1} 1) (fun _ => some (0 : Fin 1)) ∧
        ∀ i, F.1 i = Sum.inr ⟨(0 : Fin 1), c i⟩) ↔
      Pairwise fun i i' => Disjoint (c i).image (c i').image := by
  constructor
  · rintro ⟨F, -, hF⟩ i i' hne
    exact (SingleCube.isHom_iff F.1).1 F.2 i i' _ _ _ hne (hF i) (hF i')
  · intro h
    let F : SingleCube.copies n m ⟶ SingleCube.copies n 1 :=
      ⟨fun i => Sum.inr ⟨(0 : Fin 1), c i⟩, (SingleCube.isHom_iff _).2
        fun i i' j c₁ c₂ hne h₁ h₂ => by
          obtain ⟨rfl, h₁⟩ := Sigma.mk.inj (Sum.inr.inj h₁)
          obtain rfl := eq_of_heq h₁
          obtain rfl := eq_of_heq (Sigma.mk.inj (Sum.inr.inj h₂)).2
          exact h hne⟩
    exact ⟨F, cubeNerveProj_edge F, fun _ => rfl⟩

/-- The functor to pointed finite sets is an ∞-operad, as in Proposition 5.1.0.3. -/
theorem isInfinityOperad_cubeNerveProj (n : ℕ) : IsInfinityOperad (cubeNerveProj n) :=
  SingleCube.isInfinityOperad_proj n

/-- It is not the symmetric monoidal envelope: for `n = 0`, two points do not embed in one, so the
map of pointed sets that joins two points has no lift. -/
theorem not_isCoCartesianFibration_cubeNerveProj : ¬ IsCoCartesianFibration (cubeNerveProj 0) := by
  rintro ⟨-, h⟩
  obtain ⟨e, -, he, -⟩ := h (OperadicNerve.vertex (SingleCube.copies 0 2))
    (ComposableArrows.mk₁ (X₀ := FinPtd.of.{1} 2) (X₁ := FinPtd.of.{1} 1) fun _ => some (0 : Fin 1))
    (ComposableArrows.ext₀ rfl)
  obtain ⟨X, Y, F, rfl⟩ := OperadicNerve.exists_edge_eq e
  have hF : LittleCubesOperad.atMostOne
      (ComposableArrows.mk₁ (X₀ := FinPtd.of.{1} X.1) (X₁ := FinPtd.of.{1} Y.1)
        (OperadicNerve.Fam.Hom.index F)).hom :=
    LittleCubesOperad.index_atMostOne (SingleCube.little F)
  rw [(OperadicNerve.proj_app_edge F).symm.trans he] at hF
  exact zero_ne_one (α := Fin 2) (hF (0 : Fin 2) (1 : Fin 2) (0 : Fin 1) rfl rfl)

/-! ### The nerve of the topological category of little cubes -/

/-- The isomorphism lies over pointed finite sets. -/
theorem cubesAsCoherentNerve_comp_proj (n : ℕ) :
    (cubesAsCoherentNerve n).hom ≫ cubeNerveProj n = LittleCubesOperad.liftProj.{1} n :=
  SingleCube.iso_hom_comp_proj n

/-- The object `⟨m⟩` goes to the family of `m` copies of the cube. -/
theorem cubesAsCoherentNerve_vertex (m : ℕ) :
    (cubesAsCoherentNerve n).hom.app _ ⟨LittleCubesOperad.vertex n m⟩ =
      OperadicNerve.vertex (SingleCube.copies n m) :=
  CoherentNerve.vertex_ext rfl

/-- A morphism of little cubes goes to the morphism of families with the same map of pointed sets
and the same embeddings. -/
theorem cubesAsCoherentNerve_edge {m l : ℕ} (f : CubeFam.Hom n m l) :
    ∃ F : SingleCube.copies n m ⟶ SingleCube.copies n l,
      (cubesAsCoherentNerve n).hom.app _ ⟨LittleCubesOperad.edge f⟩ = OperadicNerve.edge F ∧
        ∀ i j c, F.1 i = Sum.inr ⟨j, c⟩ ↔ f.1 i = Sum.inr ⟨j, c⟩ :=
  ⟨SingleCube.ofHom f, SingleCube.comp_ofLittle_edge f, fun _ _ _ => Iff.rfl⟩

/-- The ∞-operad is the operadic nerve of the simplicial coloured operad that has one colour and
the singular simplices of the spaces of rectilinear embeddings as operations. -/
theorem exists_iso_operadicNerve (n : ℕ) :
    ∃ φ : SSet.uliftFunctor.{1, 0}.obj (SimplicialOperad.operadicNerve (LittleCubes.operad n)) ≅
        OperadicNerve (SingleCube.points n) SingleCube.continuous_comp,
      ∀ d x, (cubeNerveProj n).app d (φ.hom.app d x) =
        ((SimplicialOperad.operadicNerveProj (LittleCubes.operad n)).app d x.down ⋙
          LittleCubesOperad.liftFinPtd : ComposableArrows FinPtd.{1} _) :=
  ⟨SSet.uliftFunctor.{1, 0}.mapIso (LittleCubes.nerveIso n) ≪≫ cubesAsCoherentNerve n,
    fun d x => (ConcreteCategory.congr_hom (NatTrans.congr_app (cubesAsCoherentNerve_comp_proj n) d)
      ⟨(LittleCubes.nerveIso n).hom.app d x.down⟩).trans <|
        congrArg (fun y => (y ⋙ LittleCubesOperad.liftFinPtd : ComposableArrows FinPtd.{1} _))
          (ConcreteCategory.congr_hom
            (NatTrans.congr_app (LittleCubes.nerveIso_hom_comp_proj n) d) x.down)⟩

/-- For `n = 0` the little cubes are the maps of pointed finite sets with at most one preimage at
each point, as in Example 5.1.0.6. -/
theorem exists_iso_atMostOne :
    ∃ φ : OperadicNerve (SingleCube.points 0) SingleCube.continuous_comp ≅
        (NFin.arrows LittleCubesOperad.atMostOne : SSet.{1}),
      φ.hom ≫ (NFin.arrows LittleCubesOperad.atMostOne).ι = cubeNerveProj 0 :=
  ⟨(cubesAsCoherentNerve 0).symm ≪≫ LittleCubesOperad.zeroIso, (Category.assoc _ _ _).trans <|
    (congrArg ((cubesAsCoherentNerve 0).inv ≫ ·) (Subcomplex.lift_ι _
      LittleCubesOperad.range_liftProj_zero_le)).trans <| (Iso.inv_comp_eq _).2
        (cubesAsCoherentNerve_comp_proj 0).symm⟩

/-- For `n = 1` the little cubes are the associative ∞-operad, as in Example 5.1.0.7. -/
theorem exists_isEquivalence_assNerve :
    ∃ φ : OperadicNerve (SingleCube.points 1) SingleCube.continuous_comp ⟶ assNerve.{1},
      IsEquivalence φ ∧ φ ≫ FurtherTheory.AssociativeCut.forgetMap = cubeNerveProj 1 := by
  obtain ⟨φ, hφ, h⟩ := FurtherTheory.LittleIntervals.exists_isEquivalence_assNerve.{1}
  have : SSet.Quasicategory (OperadicNerve (SingleCube.points 1) SingleCube.continuous_comp) :=
    OperadicNerve.quasicategory _ _
  refine ⟨(cubesAsCoherentNerve 1).inv ≫ φ, (isEquivalence_of_isIso _).comp hφ, ?_⟩
  rw [Category.assoc, h]
  exact (Iso.inv_comp_eq _).2 (cubesAsCoherentNerve_comp_proj 1).symm

/-! ### The unions of cubes over pointed finite sets -/

/-- A family of `m` unions of cubes lies over `⟨m⟩`. -/
theorem cubeUnionsEnvelope_vertex (X : CubeObj.Families n) :
    (cubeUnionsEnvelope n).2.app _ (OperadicNerve.vertex X) = NFin.pt X.1 :=
  OperadicNerve.proj_app_vertex _

/-- The objects are the finite families of unions of cubes. -/
theorem bijective_vertex : Function.Bijective fun X : CubeObj.Families n =>
    (OperadicNerve.vertex X : (cubeUnionsEnvelope n).1 _⦋0⦌) :=
  Function.bijective_iff_has_inverse.2
    ⟨OperadicNerve.family, OperadicNerve.family_vertex, OperadicNerve.vertex_family⟩

/-- An edge lies over its map of pointed sets: a union that is left out goes to the base point. -/
theorem cubeUnionsEnvelope_edge {X Y : CubeObj.Families n} (F : X ⟶ Y) :
    (cubeUnionsEnvelope n).2.app _ (OperadicNerve.edge F) =
      ComposableArrows.mk₁ (X₀ := FinPtd.of.{1} X.1) (X₁ := FinPtd.of.{1} Y.1)
        (OperadicNerve.Fam.Hom.index F) :=
  OperadicNerve.proj_app_edge F

/-- On families of single cubes it is the functor from the ∞-operad of little cubes. -/
theorem nerveToUnions_comp_cubeUnionsEnvelope (n : ℕ) :
    SingleCube.nerveToUnions n ≫ (cubeUnionsEnvelope n).2 = cubeNerveProj n :=
  operadicNerveMap_comp_proj SingleCube.keepsDisjoint_toUnions SingleCube.continuous_toUnions_map

/-! ### Isomorphisms over a simplicial set -/

/-- Isomorphisms over `S` are the isomorphisms of the category of simplicial sets over `S`. -/
theorem exists_equiv_over {X Y S : SSet.{u}} (p : X ⟶ S) (q : Y ⟶ S) :
    ∃ φ : IsoOver p q ≃ (Over.mk p ≅ Over.mk q), ∀ e, (φ e).hom.left = e.hom :=
  ⟨⟨fun e => Over.isoMk e.toIso e.hom_comp, fun e => ⟨(Over.forget S).mapIso e, Over.w e.hom⟩,
    fun _ => rfl, fun _ => rfl⟩, fun _ => rfl⟩

/-- Two simplices of `S` of the same dimension are isomorphic over `S` only if they are equal: a
standard simplex has no symmetries. -/
theorem nonempty_isoOver_iff {S : SSet.{u}} {m : ℕ} (x y : S _⦋m⦌) :
    Nonempty (IsoOver (yonedaEquiv.symm x) (yonedaEquiv.symm y)) ↔ x = y := by
  refine ⟨fun ⟨e⟩ => ?_, fun h => h ▸ ⟨⟨Iso.refl _, Category.id_comp _⟩⟩⟩
  have h : e.hom = 𝟙 _ := by
    obtain ⟨f, hf⟩ := stdSimplex.map_surjective e.hom
    have : IsIso (stdSimplex.{u}.map f) := hf ▸ inferInstance
    have : IsIso f := isIso_of_fully_faithful stdSimplex.{u} f
    exact hf.symm.trans ((congrArg _ (SimplexCategory.eq_id_of_isIso f)).trans
      (CategoryTheory.Functor.map_id _ _))
  exact yonedaEquiv.symm.injective
    (e.hom_comp.symm.trans ((congrArg (· ≫ _) h).trans (Category.id_comp _)))

/-! ### The identification of the envelope -/

/-- The isomorphism is that of the families of unions of cubes with their nerve. -/
theorem cubesAsNerve_eq_symm (n : ℕ) :
    (cubesAsNerve n).toIso = (Checks.CubeEnvelope.familiesIso n).symm := by
  rw [cubesAsNerve]
  rfl

/-- The active map of an object of the symmetric monoidal envelope, which is an object of the
∞-operad with an active map out of the pointed set below it. -/
def activeMap {X : SSet.{1}} {p : X ⟶ finPointedNerve.{1}}
    (v : (symmetricMonoidalEnvelope p) _⦋0⦌) : finPointedNerve.{1} _⦋1⦌ :=
  edgeOfArrowVertex ((Limits.pullback.snd p _ ≫ Subcomplex.ι _).app _ v)

/-- Remark 5.1.0.5: the symmetric monoidal envelope of the ∞-operad of little cubes is equivalent,
over pointed finite sets, to the operadic nerve of the unions of cubes.  An object with the active
map `α` goes to the family whose member `j` has the cubes that `α` sends to `j`, and the little
cubes themselves go to the families of single cubes. -/
theorem exists_isEquivalence_envelope (n : ℕ) :
    let p : LittleCubesOperad.lift.{1} n ⟶ finPointedNerve.{1} :=
      LittleCubesOperad.liftProj.{1} n ≫ nfinIso.hom
    ∃ Ψ : symmetricMonoidalEnvelope p ⟶ (cubeUnionsEnvelope n).1,
      IsEquivalence Ψ ∧
        Ψ ≫ (cubeUnionsEnvelope n).2 ≫ nfinIso.hom = symmetricMonoidalEnvelope.proj p ∧
        symmetricMonoidalEnvelope.incl p ≫ Ψ ≫ (cubesAsNerve n).inv =
          SingleCube.littleToUnions n ∧
          ∀ (v : (symmetricMonoidalEnvelope p) _⦋0⦌) {l m : ℕ} (α : Fin l → Fin m),
            activeMap v = nfinIso.hom.app (op ⦋1⦌) (ComposableArrows.mk₁
              (X₀ := FinPtd.of.{1} l) (X₁ := FinPtd.of.{1} m) fun c => some (α c)) →
              OperadicNerve.family (Ψ.app _ v) =
                CubeObj.family fun j => Fintype.card {c // α c = j} := by
  have : Quasicategory (OperadicNerve (CubeObj.points n) CubeObj.continuous_comp) :=
    OperadicNerve.quasicategory _ _
  have hΦ := Checks.CubeEnvelope.isEquivalence_comparison n
  have : Quasicategory (cubeFamilies.{1} n : SSet) := hΦ.2.1
  refine ⟨Checks.CubeEnvelope.comparison n ≫ (cubesAsNerve n).hom,
    hΦ.comp (isEquivalence_of_isIso (cubesAsNerve n).hom),
    (Category.assoc _ _ _).trans ((congrArg (Checks.CubeEnvelope.comparison n ≫ ·)
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ nfinIso.hom)
        (cubesAsNerve n).hom_comp))).trans (Checks.CubeEnvelope.comparison_proj n)),
    ?_, fun v l m α h => ?_⟩
  · exact (congrArg (symmetricMonoidalEnvelope.incl _ ≫ ·) ((Category.assoc _ _ _).trans
      ((congrArg (Checks.CubeEnvelope.comparison n ≫ ·) (cubesAsNerve n).hom_inv_id).trans
        (Category.comp_id _)))).trans Checks.CubeEnvelope.incl_comp_comparison
  · rw [cubesAsNerve_eq_symm]
    exact (congrArg OperadicNerve.family ((congrArg
      ((Checks.CubeEnvelope.familiesIso n).inv.app _) (comparison_app_of_arrow α h)).trans
        ((Checks.CubeEnvelope.familiesIso n).hom_inv_id_app_apply _ _))).trans
          (OperadicNerve.family_vertex _)

/-- The isomorphism lies over pointed finite sets, so it is one of symmetric monoidal
∞-categories. -/
theorem cubesAsNerve_comp_proj (n : ℕ) :
    (cubesAsNerve n).hom ≫ OperadicNerve.proj (CubeObj.points n) CubeObj.continuous_comp =
      cubeFamilies.proj n :=
  (cubesAsNerve n).hom_comp

/-- There is no such isomorphism when all families of unions of cubes lie over the empty set. -/
theorem isEmpty_isoOver_const (n : ℕ) :
    IsEmpty (IsoOver (SSet.const (NFin.pt 0) : (cubeFamilies.{1} n : SSet.{1}) ⟶ NFin.{1})
      (cubeUnionsEnvelope n).2) := by
  refine ⟨fun e => zero_ne_one (NFin.pt_injective ?_)⟩
  obtain ⟨x, hx⟩ : ∃ x, (cubeUnionsEnvelope n).2.app (op ⦋0⦌) x = NFin.pt 1 :=
    ⟨_, cubeUnionsEnvelope_vertex (CubeObj.family fun _ : Fin 1 => 1)⟩
  rw [← hx, ← e.inv_hom_id_app_apply _ x]
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app e.hom_comp (op ⦋0⦌)) (e.inv.app _ x)).symm

/-- The family of a vertex, read in the framed manifolds, has the same numbers of cubes. -/
theorem cubesAsNerve_vertex (v : (cubeFamilies.{1} n : SSet.{1}) _⦋0⦌) :
    FrOp.family v.1 =
      (CubeObj.toRect (OperadicNerve.family ((cubesAsNerve n).hom.app _ v))).1 := by
  have h : (cubesAsNerve n).inv.app _ ((cubesAsNerve n).hom.app _ v) = v :=
    ConcreteCategory.congr_hom ((cubesAsNerve n).hom_inv_id_app (op ⦋0⦌)) v
  exact (congrArg (fun w : (cubeFamilies.{1} n : SSet.{1}) _⦋0⦌ => FrOp.family w.1) h).symm

/-- Every finite family of unions of cubes is the family of a vertex. -/
theorem cubesAsNerve_vertex_surjective (X : CubeObj.Families n) :
    ∃ v : (cubeFamilies.{1} n : SSet.{1}) _⦋0⦌,
      OperadicNerve.family ((cubesAsNerve n).hom.app _ v) = X := by
  let x := (CoherentNerve.ofNerve (CubeObj.Families n)).app (op ⦋0⦌) (ComposableArrows.mk₀ X)
  exact ⟨(cubesAsNerve n).inv.app _ x,
    (congrArg OperadicNerve.family
      (ConcreteCategory.congr_hom ((cubesAsNerve n).inv_hom_id_app (op ⦋0⦌)) x)).trans rfl⟩

/-- The edge of a morphism of families of unions of cubes comes back to the morphism. -/
theorem cubesAsNerve_edge {X Y : CubeObj.Families n} (F : X ⟶ Y)
    (hm : (FrOp.ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ (CubeObj.toRectHom F).1) ∈
      (cubeFamilies.{1} n).obj (op ⦋1⦌)) :
    (cubesAsNerve n).hom.app _ ⟨_, hm⟩ =
      (CoherentNerve.ofNerve (CubeObj.Families n)).app (op ⦋1⦌) (ComposableArrows.mk₁ F) := by
  rw [cubesAsNerve]
  exact FurtherTheory.CubeEdges.nerveIso_inv_app_edge F hm

/-- Every morphism of families of unions of cubes gives such an edge. -/
theorem edge_mem {X Y : CubeObj.Families n} (F : X ⟶ Y) :
    (FrOp.ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ (CubeObj.toRectHom F).1) ∈
      (cubeFamilies.{1} n).obj (op ⦋1⦌) :=
  FurtherTheory.CubeEdges.edge_mem F

/-- So every morphism of families of unions of cubes comes from an edge, the one that it makes in
the framed manifolds. -/
theorem exists_edge {X Y : CubeObj.Families n} (F : X ⟶ Y) :
    ∃ T : (cubeFamilies.{1} n : SSet.{1}) _⦋1⦌,
      T.1 = (FrOp.ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ (CubeObj.toRectHom F).1) ∧
        (cubesAsNerve n).hom.app _ T = OperadicNerve.edge F :=
  ⟨⟨_, edge_mem F⟩, rfl, cubesAsNerve_edge F _⟩

/-! ### The little cubes as the full simplicial subset on families of single cubes -/

/-- The family of `m` single cubes, which stands for `⟨m⟩`. -/
abbrev singles (n m : ℕ) : CubeObj.Families n :=
  FurtherTheory.SingleCubes.obj n m

/-- On the little cubes it is their isomorphism with the operadic nerve of the cube. -/
theorem littleToUnions_comp_cubesAsNerve (n : ℕ) :
    SingleCube.littleToUnions n ≫ (cubesAsNerve n).hom =
      (cubesAsCoherentNerve n).hom ≫ SingleCube.nerveToUnions n := by
  refine ((Iso.comp_inv_eq (cubesAsNerve n).symm).2 rfl).trans ?_
  ext d S
  exact (SingleCube.nerveToUnions_app_comp_ofLittle S).symm

/-- The vertex `⟨m⟩` goes to the family of `m` single cubes. -/
theorem littleToUnions_vertex (m : ℕ) :
    OperadicNerve.family ((cubesAsNerve n).hom.app _
      ((SingleCube.littleToUnions n).app _ ⟨LittleCubesOperad.vertex n m⟩)) = singles n m :=
  (congrArg OperadicNerve.family (ConcreteCategory.congr_hom
    (NatTrans.congr_app (littleToUnions_comp_cubesAsNerve n) (op ⦋0⦌)) _)).trans rfl

/-- The image of the little cubes is exactly the simplices all whose vertices are families of single
cubes, and no two simplices have the same image: the little cubes are this full part. -/
theorem littleToUnions_range (d : SimplexCategoryᵒᵖ) :
    Function.Injective ((SingleCube.littleToUnions n).app d) ∧
      ∀ T : (cubeFamilies.{1} n : SSet.{1}).obj d,
        (∃ x, (SingleCube.littleToUnions n).app d x = T) ↔
          ∀ v, ∀ c, ((((cubesAsNerve n).hom.app d T).obj v).2 c).down = 1 := by
  have hbij : Function.Bijective ((cubesAsNerve n).inv.app d) :=
    (isIso_iff_bijective _).1 inferInstance
  refine ⟨hbij.1.comp (FurtherTheory.SingleCubes.nerveMap_app_injective d), fun T => ?_⟩
  obtain ⟨S, rfl⟩ := hbij.2 T
  rw [(cubesAsNerve n).inv_hom_id_app_apply, ← FurtherTheory.SingleCubes.exists_nerveMap_eq]
  exact exists_congr fun x => hbij.1.eq_iff

/-- A union of two cubes is a colour that the little cubes do not have. -/
theorem littleToUnions_not_surjective :
    ∃ v : (cubeFamilies.{1} n : SSet.{1}) _⦋0⦌,
      OperadicNerve.family ((cubesAsNerve n).hom.app _ v) = CubeObj.family (fun _ : Fin 1 => 2) ∧
        ¬ ∃ x, (SingleCube.littleToUnions n).app _ x = v := by
  obtain ⟨v, hv⟩ := cubesAsNerve_vertex_surjective (CubeObj.family (n := n) fun _ : Fin 1 => 2)
  refine ⟨v, hv, fun h => ?_⟩
  have h1 : ∀ c, ((OperadicNerve.family ((cubesAsNerve n).hom.app _ v)).2 c).down = 1 :=
    ((littleToUnions_range (n := n) (op ⦋0⦌)).2 v).1 h ⟨⟨0⟩⟩
  rw [hv] at h1
  exact absurd (h1 (0 : Fin 1)) (show (2 : ℕ) ≠ 1 by norm_num)

/-! ### Disjoint images -/

/-- Rectilinear embeddings of one cube in itself are the members of an edge from `m` cubes to one
exactly if their images are disjoint. -/
theorem exists_edge_iff_disjoint {m : ℕ}
    (f : Fin m → ((singles n 1).2 (0 : Fin 1) ⟶ (singles n 1).2 (0 : Fin 1))) :
    (∃ (T : (cubeFamilies.{1} n : SSet.{1}) _⦋1⦌) (F : singles n m ⟶ singles n 1),
      (cubesAsNerve n).hom.app _ T = OperadicNerve.edge F ∧
        ∀ i : Fin m, F.1 i = Sum.inr ⟨(0 : Fin 1), f i⟩) ↔
      Pairwise fun i i' => Disjoint (Set.range (f i).1.map) (Set.range (f i').1.map) := by
  constructor
  · rintro ⟨-, F, -, hF⟩ i i' hne
    exact F.2.2 i i' _ _ _ hne (hF i) (hF i')
  · intro h
    let F : singles n m ⟶ singles n 1 :=
      ⟨fun i => Sum.inr ⟨(0 : Fin 1), f i⟩, fun i j g hg => by
        obtain ⟨rfl, hg⟩ := Sigma.mk.inj (Sum.inr.inj hg)
        obtain rfl := eq_of_heq hg
        exact (f i).1.injective_map, fun i i' j g g' hne hg hg' => by
        obtain ⟨rfl, hg⟩ := Sigma.mk.inj (Sum.inr.inj hg)
        obtain rfl := eq_of_heq hg
        obtain rfl := eq_of_heq (Sigma.mk.inj (Sum.inr.inj hg')).2
        exact h hne⟩
    exact ⟨_, F, (exists_edge F).choose_spec.2, fun _ => rfl⟩

/-! ### The symmetric monoidal envelope -/

/-- Every object `⟨l⟩` of the little cubes with an active map to `⟨m⟩` is, up to the numbering of
the cubes, the family of a vertex, whose member `j` has the cubes that the map sends to `j`. -/
theorem exists_family_of_active {l m : ℕ} (α : Fin l → Fin m) :
    ∃ (k : Fin m → ℕ) (v : (cubeFamilies.{1} n : SSet.{1}) _⦋0⦌)
      (e : (Σ i : Fin m, Fin (k i)) ≃ Fin l),
      OperadicNerve.family ((cubesAsNerve n).hom.app _ v) = CubeObj.family k ∧
        (∀ c, (e.symm c).1 = α c) ∧ ∀ j, k j = Fintype.card {c // α c = j} := by
  obtain ⟨v, hv⟩ := cubesAsNerve_vertex_surjective
    (CubeObj.family (n := n) fun j => Fintype.card {c : Fin l // α c = j})
  let e := (Equiv.sigmaCongrRight fun j : Fin m =>
    (Fintype.equivFin {c : Fin l // α c = j}).symm).trans (Equiv.sigmaFiberEquiv α)
  refine ⟨_, v, e, hv, fun c => ?_, fun _ => rfl⟩
  obtain ⟨⟨j, a⟩, rfl⟩ := e.surjective c
  rw [e.symm_apply_apply]
  exact ((Fintype.equivFin {c : Fin l // α c = j}).symm a).2.symm

/-- Over a map `β` of the targets, the morphisms between the families of two vertices are the
morphisms of the little cubes between their cubes that commute with the two active maps, as
spaces. -/
theorem exists_hom_homeomorph_envelope {v w : (cubeFamilies.{1} n : SSet.{1}) _⦋0⦌} {l l' : ℕ} :
    let X := OperadicNerve.family ((cubesAsNerve n).hom.app _ v)
    let Y := OperadicNerve.family ((cubesAsNerve n).hom.app _ w)
    ∀ (e : (Σ i : Fin X.1, Fin (X.2 i).down) ≃ Fin l)
      (e' : (Σ j : Fin Y.1, Fin (Y.2 j).down) ≃ Fin l') (β : Fin X.1 → Option (Fin Y.1)),
      Nonempty ({F : X ⟶ Y // OperadicNerve.Fam.Hom.index F = β} ≃ₜ
        {f : CubeFam.Hom n l l' //
          ∀ c, (f.index c).map (fun c' => (e'.symm c').1) = β (e.symm c).1}) :=
  fun e e' β => (CubeObj.exists_forget_homeomorph e e' β).nonempty

/-- The operadic nerve of unions of cubes is a symmetric monoidal ∞-category. -/
theorem isSymmetricMonoidal_cubeUnionsEnvelope (n : ℕ) :
    IsSymmetricMonoidal (cubeUnionsEnvelope n).2 :=
  IsSymmetricMonoidal.of_isPullback_id (t := (cubesAsNerve n).inv)
    (IsPullback.of_horiz_isIso
      ⟨(CubeUnions.iso_inv_comp_proj n).trans (Category.comp_id _).symm⟩)
    (isSymmetricMonoidal_cubeFamilies n)

/-- The isomorphism is a symmetric monoidal functor. -/
theorem isSymMonFunctor_cubesAsNerve (n : ℕ) :
    IsSymMonFunctor (cubeFamilies.proj.{1} n) (cubeUnionsEnvelope n).2 (cubesAsNerve n).hom :=
  isSymMonFunctor_iso_over _ (cubesAsNerve_comp_proj n)

/-- The tensor product of a union of `a` cubes and one of `b` cubes is the union of `a + b`. -/
theorem exists_tensor_union (a b : ℕ) :
    ∃ e : (cubeFamilies.{1} n : SSet.{1}) _⦋1⦌,
      IsCoCartesianEdge (cubeFamilies.proj.{1} n) e ∧
        OperadicNerve.family ((cubesAsNerve n).hom.app _
          ((cubeFamilies.{1} n : SSet.{1}).δ 1 e)) = CubeObj.family ![a, b] ∧
        OperadicNerve.family ((cubesAsNerve n).hom.app _
          ((cubeFamilies.{1} n : SSet.{1}).δ 0 e)) = CubeObj.family fun _ : Fin 1 => a + b := by
  obtain ⟨N, f, hf, hN, -, hc⟩ := exists_isCoCartesianEdge_cubeFamilies.{1} (n := n) ![a, b]
    fun _ : Fin 2 => some (0 : Fin 1)
  refine ⟨⟨_, hf⟩, hc, CubeObj.toRect_injective (Subtype.ext ?_),
    CubeObj.toRect_injective (Subtype.ext ?_)⟩
  · rw [← cubesAsNerve_vertex]
    exact (congrArg FrOp.family (FrOp.δ_one_ofNerve_app_mk₁ f)).trans (FrOp.family_vertex _)
  · rw [← cubesAsNerve_vertex]
    refine (congrArg FrOp.family (FrOp.δ_zero_ofNerve_app_mk₁ f)).trans
      ((FrOp.family_vertex _).trans ?_)
    exact congrArg (Sigma.mk _) (funext fun j => congrArg Sum.inl (by
      rw [hN, Finset.filter_true_of_mem fun i _ => congrArg some (Subsingleton.elim _ _)]
      simp [Fin.sum_univ_two]))

/-- The same for the operadic nerve of the unions of cubes. -/
theorem exists_tensor_vertex (a b : ℕ) :
    ∃ e : (cubeUnionsEnvelope n).1 _⦋1⦌, IsCoCartesianEdge (cubeUnionsEnvelope n).2 e ∧
      (cubeUnionsEnvelope n).1.δ 1 e = OperadicNerve.vertex (CubeObj.family ![a, b]) ∧
        (cubeUnionsEnvelope n).1.δ 0 e =
          OperadicNerve.vertex (CubeObj.family fun _ : Fin 1 => a + b) := by
  obtain ⟨e, he, h₁, h₀⟩ := exists_tensor_union (n := n) a b
  refine ⟨(cubesAsNerve n).hom.app _ e, (isSymMonFunctor_cubesAsNerve n).2 e he, ?_, ?_⟩
  · exact (SSet.δ_naturality_apply (cubesAsNerve n).hom 1 e).symm.trans
      ((OperadicNerve.vertex_family _).symm.trans (congrArg OperadicNerve.vertex h₁))
  · exact (SSet.δ_naturality_apply (cubesAsNerve n).hom 0 e).symm.trans
      ((OperadicNerve.vertex_family _).symm.trans (congrArg OperadicNerve.vertex h₀))

/-- An edge is determined by its map of pointed sets and its maps of points: the path of matrices
that an embedding carries is no further datum. -/
theorem edge_ext_of_points {X Y : CubeObj.Families n} {F G : X ⟶ Y}
    {T T' : (cubeFamilies.{1} n : SSet.{1}) _⦋1⦌}
    (hT : (cubesAsNerve n).hom.app _ T = OperadicNerve.edge F)
    (hT' : (cubesAsNerve n).hom.app _ T' = OperadicNerve.edge G)
    (h₀ : OperadicNerve.Fam.Hom.index F = OperadicNerve.Fam.Hom.index G)
    (h : ∀ i j f g, F.1 i = Sum.inr ⟨j, f⟩ → G.1 i = Sum.inr ⟨j, g⟩ →
      ∀ p, (CubeObj.points n).map f p = (CubeObj.points n).map g p) : T = T' := by
  have hFG : F = G := Subtype.ext <| funext fun i => by
    have hi := congrFun h₀ i
    rcases hF : F.1 i with _ | ⟨j, f⟩ <;> rcases hG : G.1 i with _ | ⟨j', g⟩ <;>
      simp only [OperadicNerve.Fam.Hom.index, hF, hG] at hi
    · rfl
    · cases hi
    · cases hi
    · obtain rfl := Option.some.inj hi
      obtain rfl : f = g := Subtype.ext
        (Emb1.eq_of_isRect_of_map_eq f.2 g.2 (ContinuousMap.ext (h i j f g hF hG)))
      rfl
  exact ((isIso_iff_bijective _).1 inferInstance : Function.Bijective
    ((cubesAsNerve n).hom.app (op ⦋1⦌))).1 (hT.trans ((congrArg _ hFG).trans hT'.symm))

end ChainFactorization.CubeNerveSanity

namespace Supplements.CubeNerveTests

open CategoryTheory Simplicial Opposite SSet InfinityCat FactorizationHomology FurtherNotions
open ChainFactorization CubeNerveSanity

/-! ### What the envelope of the little cubes is not -/

/-- Over `⟨1⟩` the envelope of the little cubes has one cube and the empty union, so over pointed
finite sets it is equivalent to nothing that has only one object over each of them. -/
theorem not_exists_isEquivalence_of_injective (n : ℕ) {Y : SSet.{1}} {r : Y ⟶ NFin.{1}}
    (h : Function.Injective (r.app (op ⦋0⦌))) :
    ¬ ∃ F : symmetricMonoidalEnvelope (LittleCubesOperad.liftProj.{1} n ≫ nfinHom) ⟶ Y,
      IsEquivalence F ∧ F ≫ r = symmetricMonoidalEnvelope.proj _ ≫ nfinInv := by
  rintro ⟨F, hF, hp⟩
  obtain ⟨a, b, ha, hb, hab⟩ := exists_objects_envelope n
  have key : ∀ x, r.app (op ⦋0⦌) (F.app (op ⦋0⦌) x) =
      nfinInv.app (op ⦋0⦌) ((symmetricMonoidalEnvelope.proj _).app (op ⦋0⦌) x) := fun x =>
    congrArg (fun f => f.app (op ⦋0⦌) x) hp
  exact hab F hF (h ((key a).trans
    ((congrArg (nfinInv.app _) (ha.trans hb.symm)).trans (key b).symm)))

/-- The little cubes are not their own envelope. -/
theorem not_exists_isEquivalence_littleCubes (n : ℕ) :
    ¬ ∃ F : symmetricMonoidalEnvelope (LittleCubesOperad.liftProj.{1} n ≫ nfinHom) ⟶
        OperadicNerve (SingleCube.points n) SingleCube.continuous_comp,
      IsEquivalence F ∧ F ≫ cubeNerveProj n = symmetricMonoidalEnvelope.proj _ ≫ nfinInv :=
  not_exists_isEquivalence_of_injective n bijective_cubeNerveProj_vertex.1

/-- Nor is the envelope that of pointed finite sets, where every union of cubes is one point. -/
theorem not_exists_isEquivalence_nfin (n : ℕ) :
    ¬ ∃ F : symmetricMonoidalEnvelope (LittleCubesOperad.liftProj.{1} n ≫ nfinHom) ⟶ NFin.{1},
      IsEquivalence F ∧ F ≫ 𝟙 _ = symmetricMonoidalEnvelope.proj _ ≫ nfinInv :=
  not_exists_isEquivalence_of_injective n Function.injective_id

end Supplements.CubeNerveTests

end
