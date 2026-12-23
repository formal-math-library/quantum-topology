import Canon.ClassicalLanglands.AffineDModule
import Canon.DerivedGeometry.DG.Connection
import Canon.DerivedGeometry.DG.DegreeZeroAlgebra
import Canon.DerivedGeometry.DG.GroundAlgebra
import Canon.DerivedGeometry.DG.LineDerivation
import Canon.DerivedGeometry.DG.ModuleObjects
import Canon.Lemmas.ClassicalLanglands.Exponential.Action
import Canon.Lemmas.DerivedGeometry.DG.Horizontal
import Canon.Lemmas.DerivedGeometry.DG.MultilinearBaseChange
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.HomologicalComplex

/-!
# Connections on the affine line

Semifree modules over `k[x]` with a connection along `d/dx` as complexes of left modules over the
Weyl algebra `k⟨x, ∂⟩`, and the constant connections on complexes of vector spaces.

## Main definitions

* `DerivedGeometry.ConnectionModule.Hom`: horizontal chain maps, with the functor
  `DerivedGeometry.ConnectionModule.single δ` to one-element tuples;
* `DerivedGeometry.toWeylComplex k`: connections on the line as complexes of Weyl modules;
* `DerivedGeometry.constantConnections δ`: base change from the ground ring, with the connection
  that kills constants.
-/

universe u

open CategoryTheory InfinityCat DerivedGeometry.Koszul

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

variable {R : CommDGAlgCat.{u} k} {δ : DGDerivation R}

namespace ConnectionModule

/-- A map of modules with connection: a chain map, linear over the algebra, that commutes with
the connections.

See more: standard textbooks -/
@[ext]
structure Hom (M N : ConnectionModule δ) where
  /-- The linear map. -/
  toLinearMap : M.toSemifree.toDGModule.carrier →ₗ[R.obj.carrier] N.toSemifree.toDGModule.carrier
  /-- It has degree zero. -/
  map_mem : ∀ {n : ℤ} {u : M.toSemifree.toDGModule.carrier},
    u ∈ M.toSemifree.toDGModule.deg n → toLinearMap u ∈ N.toSemifree.toDGModule.deg n
  /-- It commutes with the differentials. -/
  map_d : ∀ u, toLinearMap (M.toSemifree.toDGModule.d u) =
    N.toSemifree.toDGModule.d (toLinearMap u)
  /-- It commutes with the connections. -/
  map_del : ∀ u, toLinearMap (M.del u) = N.del (toLinearMap u)

noncomputable instance : Category.{u} (ConnectionModule δ) where
  Hom := Hom
  id M := ⟨LinearMap.id, fun h => h, fun _ => rfl, fun _ => rfl⟩
  comp f g := ⟨g.toLinearMap ∘ₗ f.toLinearMap, fun h => g.map_mem (f.map_mem h),
    fun u => (congrArg g.toLinearMap (f.map_d u)).trans (g.map_d _),
    fun u => (congrArg g.toLinearMap (f.map_del u)).trans (g.map_del _)⟩

variable (δ) in
/-- A module with connection, as a tuple with one position.

See more: standard textbooks -/
noncomputable def single : ConnectionModule δ ⥤ ConnectionTuples δ where
  obj M := ⟨FinPtd.of 1, fun _ => M⟩
  map {M N} f :=
    ⟨⟨⟨𝟙 R, 𝟙 _, fun a => MultilinearMap.ofSemilinear (𝟙 R.obj)
        (fun _ => M.toSemifree.toDGModule) a (ModuleTuple.fibre_id a) N.toSemifree.toDGModule
        f.toLinearMap.toAddMonoidHom f.map_mem (fun r u => f.toLinearMap.map_smul r u) f.map_d⟩,
      rfl⟩, fun j x => by
      show N.del (f.toLinearMap (x j).val) = ∑ a ∈ fibre (𝟙 (FinPtd.of.{u} 1) : FinPtd.of.{u} 1 ⟶ FinPtd.of 1) j,
        f.toLinearMap (DGModule.slot (M := fun _ => M.toSemifree.toDGModule) x a (M.derive (x a)) j).val
      rw [ModuleTuple.fibre_id, Finset.sum_singleton]
      refine (f.map_del _).symm.trans (congrArg f.toLinearMap ?_)
      simp [ConnectionModule.derive]⟩
  map_id M := Subtype.ext (Subtype.ext (ModuleTuple.Hom.ext rfl rfl fun _ _ => rfl))
  map_comp {L M N} f g := Subtype.ext (Subtype.ext (ModuleTuple.Hom.ext
    (Category.id_comp _).symm (Category.id_comp _).symm fun j x => by
      change g.toLinearMap (f.toLinearMap (x j).val) =
        ((crossing (fun a : Fin 1 => some a) (fibre (fun a : Fin 1 => some a) j)
          fun a => (x a).degree).negOnePow : ℤ) • g.toLinearMap (f.toLinearMap (x j).val)
      rw [crossing_eq_zero, Int.negOnePow_zero, Units.val_one, one_smul]
      rintro a - b - ⟨hab, i, i', hi, hi', h⟩
      obtain rfl : a = i := Option.some_injective _ hi
      obtain rfl : b = i' := Option.some_injective _ hi'
      exact lt_asymm hab h))

end ConnectionModule

section Line

variable (M : ConnectionModule (lineDerivation k))

/-- The action of the polynomials on a module over `k[x]`. -/
@[implicit_reducible]
noncomputable def ConnectionModule.polynomialModule :
    Module (MvPolynomial (Fin 1) k) M.toSemifree.toDGModule.carrier :=
  M.toSemifree.toDGModule.module

attribute [local instance] ConnectionModule.polynomialModule

/-- The degree `n` part of a module over `k[x]`, as a module over `k[x]`. -/
noncomputable def ConnectionModule.piece (n : ℤ) : ModuleCat.{u} (MvPolynomial (Fin 1) k) :=
  letI : SMul (MvPolynomial (Fin 1) k) (M.toSemifree.toDGModule.deg n) :=
    ⟨fun p x => ⟨p • x.1, by
      have h := M.toSemifree.toDGModule.smul_mem (m := 0)
        (CommDGAlgCat.mem_degreeZeroDeg_zero p) x.2
      rw [zero_add] at h
      exact h⟩⟩
  letI : Module (MvPolynomial (Fin 1) k) (M.toSemifree.toDGModule.deg n) :=
    Function.Injective.module _ (M.toSemifree.toDGModule.deg n).subtype
      Subtype.val_injective fun _ _ => rfl
  ModuleCat.of (MvPolynomial (Fin 1) k) (M.toSemifree.toDGModule.deg n)

/-- The connection on one degree. -/
noncomputable def ConnectionModule.pieceConnection (n : ℤ) :
    AffineDModule.Connection (M.piece n) where
  del _ :=
    { toFun := fun x => ⟨M.del x.1, M.del_mem x.2⟩
      map_zero' := Subtype.ext M.del.map_zero
      map_add' := fun x y => Subtype.ext (M.del.map_add x.1 y.1) }
  leibniz i p x := by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact Subtype.ext (M.del_smul p x.1)
  comm _ _ _ := rfl

/-- The module over the Weyl algebra in one degree. -/
noncomputable abbrev ConnectionModule.weylPiece (n : ℤ) :
    ModuleCat.{u} (WeylAlgebra k (Fin 1)) :=
  (M.pieceConnection n).toDModule

variable {M}

/-- Additive maps of pieces that commute with `x` and `∂`, as maps of Weyl modules. -/
noncomputable def weylHom {N : ConnectionModule (lineDerivation k)} {m n : ℤ}
    (f : M.piece m →+ N.piece n) (hf : ∀ (p : MvPolynomial (Fin 1) k) x, f (p • x) = p • f x)
    (hdel : ∀ x, f ((M.pieceConnection m).del 0 x) = (N.pieceConnection n).del 0 (f x)) :
    M.weylPiece m ⟶ N.weylPiece n :=
  ModuleCat.ofHom (X := M.weylPiece m) (Y := N.weylPiece n)
    { toFun := f
      map_add' := f.map_add
      map_smul' := fun w => by
        let cM := M.pieceConnection m
        let cN := N.pieceConnection n
        obtain ⟨w, rfl⟩ := RingQuot.mkAlgHom_surjective k (WeylAlgebra.Rel k (Fin 1)) w
        induction w using FreeAlgebra.induction with
        | grade0 c =>
          intro x
          rw [AlgHom.commutes, ← AlgHom.commutes
            (WeylAlgebra.ofPolynomial (R := k) (σ := Fin 1)), RingHom.id_apply]
          exact (congrArg f (cM.ofPolynomial_smul_section _ x)).trans
            ((hf _ x).trans (cN.ofPolynomial_smul_section _ (f x)).symm)
        | grade1 g =>
          intro x
          cases g with
          | inl i =>
            change f (WeylAlgebra.X i • cM.sectionOf x) = WeylAlgebra.X i • cN.sectionOf (f x)
            rw [← WeylAlgebra.ofPolynomial_X]
            exact (congrArg f (cM.ofPolynomial_smul_section _ x)).trans
              ((hf _ x).trans (cN.ofPolynomial_smul_section _ (f x)).symm)
          | inr i =>
            obtain rfl : i = 0 := Subsingleton.elim _ _
            exact (congrArg f (cM.D_smul_section 0 x)).trans
              ((hdel x).trans (cN.D_smul_section 0 (f x)).symm)
        | mul a b ha hb =>
          intro x
          rw [_root_.map_mul, RingHom.id_apply]
          exact (congrArg (fun z : M.weylPiece m => (f z : N.weylPiece n)) (mul_smul _ _ x)).trans
            ((ha _).trans ((congrArg _ (hb x)).trans (mul_smul _ _ (show N.weylPiece n from f x)).symm))
        | add a b ha hb =>
          intro x
          rw [_root_.map_add, RingHom.id_apply]
          exact (congrArg (fun z : M.weylPiece m => (f z : N.weylPiece n)) (add_smul _ _ x)).trans
            ((f.map_add _ _).trans
              ((congrArg₂ (· + ·) (ha x) (hb x)).trans
                (add_smul _ _ (show N.weylPiece n from f x)).symm)) }

variable (M) in
/-- The differential of a module with connection on the line, as a map of Weyl modules. -/
noncomputable def ConnectionModule.weylBoundary (n : ℤ) :
    M.weylPiece (n + 1) ⟶ M.weylPiece n :=
  weylHom
    { toFun := fun x => ⟨M.toSemifree.toDGModule.d x.1, by
        simpa using M.toSemifree.toDGModule.d_mem x.2⟩
      map_zero' := Subtype.ext M.toSemifree.toDGModule.d.map_zero
      map_add' := fun x y => Subtype.ext (M.toSemifree.toDGModule.d.map_add x.1 y.1) }
    (fun p x => Subtype.ext ((M.toSemifree.toDGModule.d_smul x.1
      (CommDGAlgCat.mem_degreeZeroDeg_zero p)).trans (by
        show (0 : MvPolynomial (Fin 1) k) • x.1 +
          ((0 : ℤ).negOnePow : ℤ) • (p • M.toSemifree.toDGModule.d x.1) =
            p • M.toSemifree.toDGModule.d x.1
        rw [zero_smul, zero_add, Int.negOnePow_zero, Units.val_one, one_smul])))
    (fun x => Subtype.ext (M.del_d x.1).symm)

/-- A map of modules with connection on the line in one degree, as a map of Weyl modules. -/
noncomputable def ConnectionModule.weylMap {N : ConnectionModule (lineDerivation k)} (f : M ⟶ N)
    (n : ℤ) : M.weylPiece n ⟶ N.weylPiece n :=
  weylHom
    { toFun := fun x => ⟨f.toLinearMap x.1, f.map_mem x.2⟩
      map_zero' := Subtype.ext f.toLinearMap.map_zero
      map_add' := fun x y => Subtype.ext (f.toLinearMap.map_add x.1 y.1) }
    (fun p x => Subtype.ext (f.toLinearMap.map_smul p x.1))
    (fun x => Subtype.ext (f.map_del x.1))

lemma ConnectionModule.weylBoundary_comp (M : ConnectionModule (lineDerivation k)) (n : ℤ) :
    M.weylBoundary (n + 1) ≫ M.weylBoundary n = 0 :=
  ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext (M.toSemifree.toDGModule.d_d x.1))

lemma ConnectionModule.weylMap_comm {N : ConnectionModule (lineDerivation k)} (f : M ⟶ N) (n : ℤ) :
    weylMap f (n + 1) ≫ N.weylBoundary n = M.weylBoundary n ≫ weylMap f n :=
  ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext (f.map_d x.1).symm)

variable (k) in
/-- Semifree modules over `k[x]` with a connection along `d/dx`, as chain complexes of left
modules over the Weyl algebra `k⟨x, ∂⟩`: `x` multiplies and `∂` acts by the connection.

See more: standard textbooks
Convention: homological degrees on both sides. -/
noncomputable def toWeylComplex : ConnectionModule (lineDerivation k) ⥤
    ChainComplex (ModuleCat.{u} (WeylAlgebra k (Fin 1))) ℤ where
  obj M := ChainComplex.of M.weylPiece M.weylBoundary M.weylBoundary_comp
  map {M N} f :=
    { f := fun n => ConnectionModule.weylMap f n
      comm' := fun i j h => by
        obtain rfl : j + 1 = i := h
        show _ ≫ ChainComplex.of.d _ _ _ _ = ChainComplex.of.d _ _ _ _ ≫ _
        rw [ChainComplex.of_d, ChainComplex.of_d]
        exact ConnectionModule.weylMap_comm f j }
  map_id M := HomologicalComplex.Hom.ext (funext fun n =>
    ModuleCat.hom_ext (LinearMap.ext fun x => rfl))
  map_comp f g := HomologicalComplex.Hom.ext (funext fun n =>
    ModuleCat.hom_ext (LinearMap.ext fun x => rfl))

end Line

section Constant

/-- The unit map from the ground ring to a commutative dg algebra. -/
noncomputable def unitMap (R : CommDGAlgCat.{u} k) : groundAlgebra k ⟶ R :=
  ObjectProperty.homMk
    { toAlgHom := Algebra.ofId k R.obj.carrier
      map_mem := fun {n x} hx => by
        by_cases hn : n = 0
        · subst hn
          show algebraMap k R.obj.carrier x ∈ R.obj.deg 0
          rw [Algebra.algebraMap_eq_smul_one]
          exact Submodule.smul_mem _ _ (SetLike.one_mem_graded R.obj.deg)
        · rw [eq_zero_of_mem_groundDeg k hn hx, _root_.map_zero]
          exact zero_mem _
      map_d := fun x => by
        show algebraMap k R.obj.carrier ((groundDGAlgCat k).d x) =
          R.obj.d (algebraMap k R.obj.carrier x)
        rw [Algebra.algebraMap_eq_smul_one x, map_smul, DGAlgCat.d_unit, smul_zero]
        exact _root_.map_zero _ }

variable (δ)

lemma DGDerivation.map_algebraMap (c : k) : δ.toLinearMap (algebraMap k R.obj.carrier c) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, δ.map_one, smul_zero]

/-- The base change of a semifree complex over the ground ring, with the connection that kills
the generators. -/
noncomputable def constantConnection (V : SemifreeModule (groundAlgebra k).obj) :
    ConnectionModule δ :=
  ConnectionModule.ofConstant δ (V.baseChange (unitMap R).hom) fun i j =>
    δ.map_algebraMap (V.differential i j)

variable {δ} {V W : SemifreeOperators (groundAlgebra k)}

/-- The tuple of constant connections. -/
noncomputable abbrev constantTuple (δ : DGDerivation R) (V : SemifreeOperators (groundAlgebra k)) :
    ConnectionTuples δ :=
  ⟨V.index, fun a => constantConnection δ (V.obj a)⟩

/-- A map of complexes of vector spaces has a horizontal extension to the constant connections. -/
lemma exists_constantMap (F : V ⟶ W) :
    ∃ G : constantTuple δ V ⟶ constantTuple δ W,
      G.1.1.indexHom = F.1.indexHom ∧ ∀ (j : Fin W.index.card) x,
        (G.1.1.maps j).toFun (baseChangeElements V.obj (unitMap R).hom x) =
          (W.obj j).toBaseChange (unitMap R).hom ((F.1.maps j).toFun x) := by
  let η := (unitMap R).hom
  have hsq : η ≫ 𝟙 _ = F.1.algHom.hom ≫ η :=
    (Category.comp_id _).trans ((Category.id_comp η).symm.trans
      (congrArg (fun (q : (groundAlgebra k).obj ⟶ (groundAlgebra k).obj) => q ≫ η)
        (congrArg InducedCategory.Hom.hom F.2).symm))
  choose g hg using fun j => exists_baseChangeMultilinearMap (φ' := 𝟙 _) V.obj hsq (F.1.maps j)
  let G : (constantTuple δ V).toSemifree ⟶ (constantTuple δ W).toSemifree :=
    ⟨⟨𝟙 R, F.1.indexHom, g⟩, rfl⟩
  have hdel : ∀ (V' : SemifreeModule (groundAlgebra k).obj) u,
      (constantConnection δ V').del (V'.toBaseChange η u) = 0 :=
    fun V' u => Finsupp.ext fun i => δ.map_algebraMap _
  refine ⟨⟨G, ConnectionTuples.isHorizontal_of_generators G fun j i => ?_⟩, rfl, hg⟩
  have hgen := baseChangeElements_genTuple V.obj η (S := fibre F.1.indexHom j) i
  refine ((congrArg (constantConnection δ (W.obj j)).del
    ((congrArg (g j).toFun hgen.symm).trans (hg j _))).trans (hdel _ _)).trans ?_
  refine (Finset.sum_eq_zero fun a ha => ?_).symm
  have hz : (constantConnection δ (V.obj a)).derive
      (genTuple (M := fun b => (constantConnection δ (V.obj b)).toSemifree) i a) =
        ⟨_, 0, zero_mem _⟩ :=
    DGModule.Homog.ext rfl ((congrArg (fun z : ((V.obj a).baseChange η).toDGModule.Homog =>
      (constantConnection δ (V.obj a)).del z.val) (congrFun hgen a).symm).trans (hdel (V.obj a) _))
  exact (congrArg (fun z => (g j).toFun (DGModule.slot _ a z)) hz).trans
    ((g j).inSlot ha _ _).map_zero

/-- The horizontal extension of a map of complexes of vector spaces to constant connections. -/
noncomputable def constantMap (F : V ⟶ W) : constantTuple δ V ⟶ constantTuple δ W :=
  Classical.choose (exists_constantMap F)

lemma constantMap_indexHom (F : V ⟶ W) :
    (constantMap (δ := δ) F).1.1.indexHom = F.1.indexHom :=
  (Classical.choose_spec (exists_constantMap F)).1

lemma constantMap_maps (F : V ⟶ W) (j : Fin W.index.card) (x) :
    ((constantMap (δ := δ) F).1.1.maps j).toFun (baseChangeElements V.obj (unitMap R).hom x) =
      (W.obj j).toBaseChange (unitMap R).hom ((F.1.maps j).toFun x) :=
  (Classical.choose_spec (exists_constantMap F)).2 j x

/-- Maps out of a tuple of constant connections are known on the constants. -/
lemma constantTuple_hom_ext {Z : ConnectionTuples δ} {g h : constantTuple δ V ⟶ Z}
    (hI : g.1.1.indexHom = h.1.1.indexHom)
    (e : ∀ (j : Fin Z.index.card) x,
      (g.1.1.maps j).toFun (baseChangeElements V.obj (unitMap R).hom x) =
        (h.1.1.maps j).toFun (baseChangeElements V.obj (unitMap R).hom x)) : g = h := by
  obtain ⟨⟨⟨φ, α, g⟩, hg⟩, g'⟩ := g
  obtain ⟨⟨⟨φ', α', h⟩, hh⟩, h'⟩ := h
  obtain rfl : φ = φ' := hg.trans hh.symm
  obtain rfl : α = α' := hI
  refine Subtype.ext (Subtype.ext (ModuleTuple.Hom.ext rfl rfl fun j x => ?_))
  exact congrArg (fun q => q.toFun x) (multilinearMap_baseChange_ext V.obj (e j))

/-- The value of a composite of extensions on the constants. -/
lemma constantMap_comp_maps {U : SemifreeOperators (groundAlgebra k)} (F : U ⟶ V) (G : V ⟶ W)
    (l : Fin W.index.card) (x : ∀ a, ((U.obj a).toDGModule).Homog) :
    ((constantMap (δ := δ) F ≫ constantMap (δ := δ) G).1.1.maps l).toFun
        (baseChangeElements U.obj (unitMap R).hom x) =
      (W.obj l).toBaseChange (unitMap R).hom (((F ≫ G).1.maps l).toFun x) := by
  let η := (unitMap R).hom
  have hvals : ∀ j, (MultilinearMap.values (constantMap (δ := δ) F).1.1.maps
      (baseChangeElements U.obj η x)) j = baseChangeElements V.obj η
        (MultilinearMap.values F.1.maps x) j := fun j => by
    refine DGModule.Homog.ext ?_ (constantMap_maps F j x)
    show ∑ a ∈ fibre (constantMap (δ := δ) F).1.1.indexHom j, (x a).degree =
      ∑ a ∈ fibre F.1.indexHom j, (x a).degree
    exact congrArg (fun α => ∑ a ∈ fibre α j, (x a).degree) (constantMap_indexHom F)
  refine Eq.trans ?_ (map_zsmul ((W.obj l).toBaseChange η) _ _).symm
  refine congrArg₂ (fun (z : ℤ) v => z • v) ?_
    ((((constantMap (δ := δ) G).1.1.maps l).congr' fun j _ => hvals j).trans
      (constantMap_maps G l _))
  exact congrArg₂ (fun (α : U.index ⟶ V.index) (β : V.index ⟶ W.index) =>
    ((crossing α (fibre (α ≫ β : U.index ⟶ W.index) l) fun a => (x a).degree).negOnePow : ℤ))
    (constantMap_indexHom F) (constantMap_indexHom G)

variable (δ) in
/-- The symmetric monoidal functor from complexes of vector spaces, presented by semifree ones,
to connections along `δ`: base change, with the connection that kills constants.

See more: standard textbooks -/
noncomputable def constantConnections :
    SemifreeOperators (groundAlgebra k) ⥤ ConnectionTuples δ where
  obj := constantTuple δ
  map := constantMap
  map_id V := constantTuple_hom_ext (constantMap_indexHom _) fun j x =>
    constantMap_maps (𝟙 V) j x
  map_comp {U V W} F G := by
    refine constantTuple_hom_ext ?_ fun l x => ?_
    · exact (constantMap_indexHom (δ := δ) (F ≫ G)).trans
        (congrArg₂ (· ≫ ·) (constantMap_indexHom (δ := δ) F) (constantMap_indexHom (δ := δ) G)).symm
    · have h₁ := constantMap_maps (δ := δ) (F ≫ G) l x
      have h₂ := constantMap_comp_maps (δ := δ) F G l x
      exact h₁.trans h₂.symm

end Constant

end DerivedGeometry
