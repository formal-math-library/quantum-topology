import Canon.AlgebraicTopology.Quasicategory.Stable.Spectrum.SmashProductStructure
import Canon.Lemmas.FoundationalLemmas.MaxOrder.SymmetricMonoidal
import Canon.Lemmas.FoundationalLemmas.SmashProduct.Absorbing
import Canon.Lemmas.FoundationalLemmas.SmashProduct.ConstantLoop
import Canon.Lemmas.FoundationalLemmas.SmashProduct.DiscreteCollapse
import Canon.Lemmas.FoundationalLemmas.SmashProduct.OperadicUnit
import Canon.Models.FoundationalLemmas.SmashProduct.RiseDegree
import Canon.Lemmas.SSet.SpacesDiscreteInvariant
import Canon.Lemmas.SSet.TerminalMonoidal
import Canon.Models.NatGammaTensor
import Canon.QT.Witnesses.AlgebraicTopology.Quasicategory.Operad.Algebra

/-!
# Tests of the smash product of pointed spaces

Values of any smash product on the `0`-sphere and the point, its unit and commutativity laws on
pointed CW complexes, the base point absorbing every object, and maps that are no smash product.
-/

universe u

noncomputable section

namespace SSet.SmashProductSanity

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Limits
  SimplicialCategory Opposite Topology

/-- Isomorphic pointed Kan complexes give isomorphic objects of `S_*`. -/
theorem vertexIso_pointedKanNerve {f g : Under ptK.{u}} (i : f ≅ g) :
    VertexIso infinityCategoryOfPointedSpaces.{u} (pointedKanNerve.app _ (pointedKanObj f))
      (pointedKanNerve.app _ (pointedKanObj g)) := by
  let F : coherentIso.{u + 1} ⟶ nerve (Under ptK.{u}) :=
    { app := fun _ => ↾fun c => c ⋙ WalkingIso.fromIso i }
  have h₀ : F.app _ coherentIso.x₀.{u + 1} = pointedKanObj f := ComposableArrows.ext₀ (by rfl)
  have h₁ : F.app _ coherentIso.x₁.{u + 1} = pointedKanObj g := ComposableArrows.ext₀ (by rfl)
  have h : VertexIso coherentIso.{u + 1} coherentIso.x₀ coherentIso.x₁ :=
    ⟨{ hom := Truncated.HomotopyCategory.homMk coherentIso.hom.toTruncated
       inv := Truncated.HomotopyCategory.homMk coherentIso.invStructHom.inv.toTruncated
       hom_inv_id := (Truncated.HomotopyCategory.homMk_comp_homMk
         coherentIso.invStructHom.homInvId.toTruncated).trans
           (Truncated.HomotopyCategory.homMk_id _)
       inv_hom_id := (Truncated.HomotopyCategory.homMk_comp_homMk
         coherentIso.invStructHom.invHomId.toTruncated).trans
           (Truncated.HomotopyCategory.homMk_id _) }⟩
  rw [← h₀, ← h₁]
  exact (h.map F).map pointedKanNerve

/-- The symmetric relation of isomorphism of vertices. -/
theorem vertexIso_symm {X : SSet.{u}} {a b : X _⦋0⦌} (h : VertexIso X a b) : VertexIso X b a :=
  h.elim fun i => ⟨i.symm⟩

/-- Isomorphism of vertices is transitive. -/
theorem vertexIso_trans {X : SSet.{u}} {a b c : X _⦋0⦌} (h : VertexIso X a b)
    (k : VertexIso X b c) : VertexIso X a c :=
  ⟨h.some ≪≫ k.some⟩

/-- A map out of a product respects isomorphism in each variable. -/
theorem vertexIso_app_pair {A B C : SSet.{u}} (m : A ⊗ B ⟶ C) {a a' : A _⦋0⦌} {b b' : B _⦋0⦌}
    (ha : VertexIso A a a') (hb : VertexIso B b b') :
    VertexIso C (m.app _ (a, b)) (m.app _ (a', b')) := by
  have h1 := ha.map (lift (𝟙 A) (const b) ≫ m)
  have h2 := hb.map (lift (const a') (𝟙 B) ≫ m)
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at h1 h2
  have e : ∀ {K L : SSet.{u}} (v : L _⦋0⦌) (w : K _⦋0⦌), (const (X := K) v).app _ w = v := by
    intro K L v w
    simp only [const_app]
    rw [simplex_zero_hom_eq_id (SimplexCategory.const _ _ 0), op_id,
      CategoryTheory.Functor.map_id]
    rfl
  have p1 : ∀ x : A _⦋0⦌, (lift (𝟙 A) (const b)).app _ x = (x, b) :=
    fun x => Prod.ext rfl (e b x)
  have p2 : ∀ y : B _⦋0⦌, (lift (const a') (𝟙 B)).app _ y = (a', y) :=
    fun y => Prod.ext (e a' y) rfl
  rw [p1, p1] at h1
  rw [p2, p2] at h2
  exact vertexIso_trans h1 h2

/-- A based homeomorphism gives isomorphic objects of `S_*`. -/
theorem vertexIso_of_homeomorph {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) {x : X} {y : Y} (h : e x = y) :
    VertexIso infinityCategoryOfPointedSpaces.{u} (pointedSpaceVertex x)
      (pointedSpaceVertex y) := by
  subst h
  refine vertexIso_pointedKanNerve (Under.isoMk (ObjectProperty.isoMk _
    (TopCat.toSSet.mapIso (TopCat.isoOfHomeo (X := TopCat.of X) (Y := TopCat.of Y) e))) ?_)
  ext : 1
  apply yonedaEquiv.injective
  change yonedaEquiv (yonedaEquiv.symm _ ≫ _) = yonedaEquiv (yonedaEquiv.symm _)
  rw [yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rfl

/-- The two-point space. -/
abbrev Two : Type u := ULift.{u} Bool

/-- The base point of the two-point space. -/
abbrev two₀ : Two.{u} := ⟨false⟩

/-- The two-point space, pointed at `false`, is the `0`-sphere of `S_*`. -/
theorem vertexIso_two_zeroSphere :
    VertexIso infinityCategoryOfPointedSpaces.{u} (pointedSpaceVertex two₀.{u})
      zeroSphere.{u} := by
  have hz : zeroSphere.{u} =
      pointedKanNerve.app _ (pointedKanObj (pointedKan zeroSphereKan.{u} (ULift.up false))) :=
    Subtype.ext ((congrArg (fun g => diagramVertex (yonedaEquiv.symm
      (strictOfChain (ComposableArrows.mk₁ g)))) (by rfl :
        (ObjectProperty.homMk (yonedaEquiv.symm (ULift.up false)) : ptK.{u} ⟶ zeroSphereKan.{u}) =
          (pointedKan zeroSphereKan.{u} (ULift.up false)).hom)).trans
      (pointedKanNerve_app_mk₀_val (pointedKan zeroSphereKan.{u} (ULift.up false))).symm)
  rw [hz]
  refine vertexIso_pointedKanNerve (f := singularPointedKan two₀.{u})
    (g := pointedKan zeroSphereKan.{u} (ULift.up false))
    (Under.isoMk (ObjectProperty.isoMk _ (TopCat.toSSetIsoConst (TopCat.of Two.{u}))) ?_)
  ext : 1
  apply yonedaEquiv.injective
  change yonedaEquiv (yonedaEquiv.symm _ ≫ _) = yonedaEquiv (yonedaEquiv.symm _)
  rw [yonedaEquiv_comp, Equiv.apply_symm_apply]
  refine Eq.trans ?_ (Equiv.apply_symm_apply _ _).symm
  rfl

/-- The base point of `S_*` is the pointed Kan complex `Δ⁰`. -/
theorem basepointMem : BasepointMem.{u} := by
  have h : idPt.{u} = (pointedKanNerve.app _ (pointedKanObj
      (pointedKan ptK.{u} (stdSimplex.obj₀Equiv.symm 0)))).1 := by
    rw [pointedKanNerve_app_mk₀_val]
    refine congrArg diagramVertex ?_
    refine (yonedaEquiv.symm_apply_eq.2 ?_).symm
    refine tailExt 1 0 (by omega) _ _ (fun j _ => ?_) (fun _ _ hk => absurd hk (by omega))
    fin_cases j <;> exact ⟨rfl, rfl⟩
  unfold BasepointMem
  rw [h]
  exact (pointedKanNerve.app _ _).2

/-- The one-point space is the base point of `S_*`. -/
theorem vertexIso_point_basepoint :
    VertexIso infinityCategoryOfPointedSpaces.{u} (pointedSpaceVertex PUnit.unit.{u + 1})
      (basepoint basepointMem.{u}) := by
  have hb : basepoint basepointMem.{u} = pointedKanNerve.app _ (pointedKanObj
      (pointedKan ptK.{u} (stdSimplex.obj₀Equiv.symm 0))) := by
    refine Subtype.ext ?_
    rw [pointedKanNerve_app_mk₀_val]
    refine congrArg diagramVertex ?_
    refine (yonedaEquiv.symm_apply_eq.2 ?_).symm
    refine tailExt 1 0 (by omega) _ _ (fun j _ => ?_) (fun _ _ hk => absurd hk (by omega))
    fin_cases j <;> exact ⟨rfl, rfl⟩
  rw [hb]
  let e : TopCat.toSSet.obj (TopCat.of PUnit.{u + 1}) ≅ (Δ[0] : SSet.{u}) :=
    NatIso.ofComponents (fun n => Equiv.toIso
      { toFun := fun _ => stdSimplex.const 0 0 n
        invFun := fun _ => (TopCat.toSSetObjEquiv _ n).symm (ContinuousMap.const _ PUnit.unit)
        left_inv := fun s => (TopCat.toSSetObjEquiv _ n).injective (ContinuousMap.ext fun _ => rfl)
        right_inv := fun _ => (FinalPoint.stdSimplex_zero_subsingleton n).elim _ _ })
      (fun {_ n} _ => by
        ext x
        exact (FinalPoint.stdSimplex_zero_subsingleton n).elim _ _)
  refine vertexIso_pointedKanNerve (Under.isoMk (ObjectProperty.isoMk _ e) ?_)
  ext : 1
  exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- `S⁰` is not the base point: the numbers of maps from the two to a two-point set differ. -/
theorem not_vertexIso_zeroSphere_basepoint :
    ¬ VertexIso infinityCategoryOfPointedSpaces.{u} zeroSphere.{u}
      (basepoint basepointMem.{u}) := by
  intro hi
  let T := ULift.{u} Bool
  obtain ⟨e0⟩ := kanComplexNerve.nonempty_equiv_of_vertexIso
    (hi.map (pointedObjectCategory.forget Spc.{u})) T
  have e0' : (ptK.{u}.obj ⟶ (Functor.const SimplexCategoryᵒᵖ).obj T) ≃
      (zeroSphereKan.{u}.obj ⟶ (Functor.const SimplexCategoryᵒᵖ).obj T) := e0
  have e1 : (zeroSphereKan.{u}.obj ⟶ (Functor.const SimplexCategoryᵒᵖ).obj T) ≃ (T → T) :=
    { toFun := fun φ => φ.app (op ⦋0⦌)
      invFun := fun f => { app := fun _ => TypeCat.ofHom f, naturality := fun _ _ _ => rfl }
      left_inv := fun φ => by
        ext n a
        exact (NatTrans.naturality_apply φ (SimplexCategory.const n.unop ⦋0⦌ 0).op a).symm
      right_inv := fun f => rfl }
  have e2 : (ptK.{u}.obj ⟶ (Functor.const SimplexCategoryᵒᵖ).obj T) ≃ T := yonedaEquiv
  have hc := Fintype.card_congr (e1.symm.trans (e0'.symm.trans e2))
  rw [Fintype.card_fun, Fintype.card_ulift, Fintype.card_bool] at hc
  exact absurd hc (by decide)

/-- Every point of a discrete space is a vertex of its cell structure. -/
theorem mem_skeleton_zero {X : Type u} [TopologicalSpace X] [DiscreteTopology X] (x : X) :
    x ∈ (Topology.CWComplex.skeleton (Set.univ : Set X) 0 : Set X) := by
  rw [SetLike.mem_coe, Topology.CWComplex.mem_skeleton_iff]
  refine ⟨0, le_rfl, (⟨x, trivial⟩ : (Set.univ : Set X)), 0, ?_, ?_⟩
  · simp
  · rfl

/-- Collapsing the axes of `X × Y` is symmetric in the two factors. -/
def collapseComm {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (x₀ : X) (y₀ : Y) :
    _root_.SmashProduct x₀ y₀ ≃ₜ _root_.SmashProduct y₀ x₀ where
  toFun := Quot.map Prod.swap fun _ _ h => ⟨h.1.symm, h.2.symm⟩
  invFun := Quot.map Prod.swap fun _ _ h => ⟨h.1.symm, h.2.symm⟩
  left_inv := Quot.ind fun _ => rfl
  right_inv := Quot.ind fun _ => rfl
  continuous_toFun := continuous_quot_lift _ (continuous_quot_mk.comp continuous_swap)
  continuous_invFun := continuous_quot_lift _ (continuous_quot_mk.comp continuous_swap)

/-- Collapsing the axes of `S⁰ × X` gives `X`. -/
def collapseUnit {X : Type u} [TopologicalSpace X] (x₀ : X) :
    _root_.SmashProduct two₀.{u} x₀ ≃ₜ X where
  toFun := Quot.lift (fun p => bif p.1.down then p.2 else x₀) (by
    rintro ⟨⟨a⟩, x⟩ ⟨⟨b⟩, y⟩ ⟨h₁, h₂⟩
    cases a <;> cases b <;> simp_all)
  invFun x := _root_.SmashProduct.mk _ _ ⟨true⟩ x
  left_inv := Quot.ind fun ⟨⟨a⟩, x⟩ => by
    cases a
    · exact Quot.sound ⟨Or.inr rfl, Or.inl rfl⟩
    · rfl
  right_inv _ := rfl
  continuous_toFun := continuous_quot_lift _ (continuous_prod_of_discrete_left.2 fun a => by
    rcases a with ⟨_ | _⟩
    · exact continuous_const
    · exact continuous_id)
  continuous_invFun := continuous_quot_mk.comp (continuous_const.prodMk continuous_id)

/-- The value of a vertex of `X ^ Δ⁰` at the point, as a map to `X`. -/
def evalPoint (X : SSet.{u}) : sHom Δ[0] X ⟶ X where
  app n := ↾fun φ => φ.app n (𝟙 n) (stdSimplex.const 0 0 n)
  naturality n k f := by
    ext φ
    have h := ConcreteCategory.congr_hom (φ.naturality f (𝟙 n)) (stdSimplex.const 0 0 n)
    refine Eq.trans ?_ h
    change φ.app k ((𝟙 n) ≫ f ≫ 𝟙 k) _ = φ.app k (𝟙 n ≫ f) _
    simp only [Category.id_comp, Category.comp_id]
    congr 1

/-- Under a categorical equivalence every vertex of the target is isomorphic to an image. -/
theorem exists_vertexIso_of_isCategoricalEquivalence {A X : SSet.{u}} {e : A ⟶ X}
    (h : IsCategoricalEquivalence e) (y : X _⦋0⦌) : ∃ x, VertexIso X (e.app _ x) y := by
  obtain ⟨z, ⟨i⟩⟩ := (h Δ[0]).essSurj.mem_essImage
    ((hoFunctor.obj.equiv (sHom Δ[0] X)).symm (X.toEHomStdSimplexZero.app _ y))
  obtain ⟨w, rfl⟩ := (hoFunctor.obj.equiv (sHom Δ[0] A)).symm.surjective z
  refine ⟨(evalPoint A).app _ w, ?_⟩
  have hv : VertexIso (sHom Δ[0] X) ((eHomWhiskerLeft SSet Δ[0] e).app _ w)
      (X.toEHomStdSimplexZero.app _ y) := ⟨i⟩
  have hy : (evalPoint X).app _ (X.toEHomStdSimplexZero.app _ y) = y := by
    change X.map (𝟙 (op ⦋0⦌)) y = y
    rw [CategoryTheory.Functor.map_id]
    rfl
  rw [← hy]
  exact hv.map (evalPoint X)

/-- Evaluation of naturally equivalent maps at a vertex gives isomorphic vertices. -/
theorem vertexIso_app_of_diagramVertex {K X : SSet.{u}} {f g : K ⟶ X}
    (h : VertexIso ((ihom K).obj X) (diagramVertex f) (diagramVertex g)) (k : K _⦋0⦌) :
    VertexIso X (f.app _ k) (g.app _ k) := by
  have h' := h.map (evalAt X k)
  rwa [evalAt_app_diagramVertex, evalAt_app_diagramVertex] at h'

/-- A constant map takes its value at every vertex. -/
theorem const_app_vertex {K X : SSet.{u}} (v : X _⦋0⦌) (k : K _⦋0⦌) :
    (const (X := K) v).app _ k = v := by
  simp only [const_app]
  rw [simplex_zero_hom_eq_id (SimplexCategory.const _ _ 0), op_id,
    CategoryTheory.Functor.map_id]
  rfl

/-- A point does not identify with `S_*`, whatever object the point is sent to. -/
theorem not_isMonoidalIdentification_point :
    ¬ IsMonoidalIdentification (𝟙 finPointedNerve.{u + 1})
      (const zeroSphere.{u}) zeroSphere.{u} := by
  rintro ⟨-, he, -⟩
  obtain ⟨x, hx⟩ := exists_vertexIso_of_isCategoricalEquivalence he (basepoint basepointMem.{u})
  rw [const_app_vertex] at hx
  exact not_vertexIso_zeroSphere_basepoint hx

/-- A structure need not be transported along a map that only meets every isomorphism class:
a point, sent to the object of the group of order two, is no monoidal identification. -/
theorem exists_essSurj_not_isMonoidalIdentification :
    ∃ (O X : SSet.{0}) (p : O ⟶ finPointedNerve.{0}) (e : underlyingCategory p ⟶ X)
      (a : X _⦋0⦌),
      IsSymmetricMonoidalInfinityCategory p ∧ (∀ y, ∃ x, VertexIso X (e.app _ x) y) ∧
      (∃ x, IsMonoidalUnitObject p ((underlyingι p).app _ x) ∧ VertexIso X (e.app _ x) a) ∧
      ¬ IsMonoidalIdentification p e a :=
  let v := nerveEquiv.symm (SingleObj.star (Multiplicative (ZMod 2)))
  let e : underlyingCategory (𝟙 finPointedNerve.{0}) ⟶
      nerve (SingleObj (Multiplicative (ZMod 2))) := const v
  have he : ∀ x y, VertexIso _ (e.app _ x) y :=
    FoundationalLemmas.SmashProduct.forall_vertexIso_const_loop
  ⟨finPointedNerve.{0}, nerve (SingleObj (Multiplicative (ZMod 2))), 𝟙 finPointedNerve.{0}, e, v,
    TerminalMonoidal.isSymmetricMonoidal, fun y => ⟨TerminalMonoidal.point.{0}, he _ y⟩,
    ⟨TerminalMonoidal.point.{0}, TerminalMonoidal.isMonoidalUnitObject_point.{0}, he _ _⟩,
    fun h => FoundationalLemmas.SmashProduct.not_isCategoricalEquivalence_const_loop h.2.1⟩

/-- Sent to the `0`-sphere, the point does not make the constant map at the base point a
transported tensor: `S⁰ ⊗ S⁰` would be the base point. -/
theorem not_isTransportedTensor_point :
    ¬ IsTransportedTensor TerminalMonoidal.tensorFunctor.{u + 1} (const zeroSphere.{u})
      (const (basepoint basepointMem.{u})) := by
  intro h
  have h' := vertexIso_app_of_diagramVertex h
    (TerminalMonoidal.point.{u + 1}, TerminalMonoidal.point.{u + 1})
  simp only [comp_const] at h'
  erw [const_app_vertex, const_app_vertex] at h'
  exact not_vertexIso_zeroSphere_basepoint (vertexIso_symm h')

open FoundationalLemmas.SmashProduct.RiseDegree in
/-- Agreement on objects is not transport: in the nerve of `(ℕ, +)`, which has one object, the
rise of the meet of truth values has the values of a constant map and is not naturally equivalent
to one. -/
theorem exists_pointwise_not_isTransportedTensor :
    ∃ (O X : SSet.{0}) (p : O ⟶ finPointedNerve.{0}) (T : TensorFunctor p)
      (e : underlyingCategory p ⟶ X) (m : X ⊗ X ⟶ X),
      (∀ x y, VertexIso X (m.app _ (e.app _ x, e.app _ y)) (e.app _ (T.tensor.app _ (x, y)))) ∧
      ¬ IsTransportedTensor T e m :=
  ⟨_, _, _, HT.Witnesses.AlgebraicTopology.Quasicategory.Algebra.Associative.BoolModel.Model.tensorFunctor,
    riseMap, flat, fun _ _ => ⟨eqToIso (congrArg _ (subsingleton_vertices _ _))⟩,
    not_vertexIso_const_rise⟩

/-- An object of the underlying category of `(ℕ, +)` is isomorphic only to itself. -/
theorem natObj_eq_of_vertexIso {a b : ℕ}
    (h : VertexIso (underlyingCategory NatGammaTensor.natProj)
      (NatGammaTensor.inc.app _ a) (NatGammaTensor.inc.app _ b)) : a = b := by
  obtain ⟨i⟩ := h.map NatGammaTensor.under
  rw [NatGammaTensor.under_inc, NatGammaTensor.under_inc] at i
  let G : ((truncation 2).obj NatGammaTensor.natConst).HomotopyCategory ⥤ Discrete ℕ :=
    Truncated.HomotopyCategory.lift (fun x => Discrete.mk x)
      (fun e => eqToHom (congrArg Discrete.mk (e.src_eq.symm.trans e.tgt_eq)))
      (fun _ => rfl) (fun _ => Subsingleton.elim _ _)
  exact Discrete.eq_of_hom (G.mapIso i).hom

/-- The unit of `(ℕ, +)` is `0`: its identity identification does not make `1` the unit. -/
theorem not_isMonoidalIdentification_nat_one :
    ¬ IsMonoidalIdentification NatGammaTensor.natProj (𝟙 _)
      (NatGammaTensor.inc.app _ (1 : ℕ)) := by
  rintro ⟨-, -, x, ⟨f, -, hf, h0⟩, hx⟩
  obtain ⟨y, -, h1⟩ := NatGammaTensor.edge_over (FinPointed.fold 0) f hf
  have hu : NatGammaTensor.under.app _ x = (0 : ℕ) := by
    change NatGammaTensor.total (((underlyingι NatGammaTensor.natProj).app _ x).down.obj 0) = 0
    rw [← h0]
    change NatGammaTensor.total (f.down.obj 1) = 0
    rw [h1]
    simp [NatGammaTensor.total, NatGammaTensor.push]
  obtain ⟨i⟩ := hx.map NatGammaTensor.under
  exact absurd (natObj_eq_of_vertexIso (a := 0) (b := 1)
    ((show VertexIso NatGammaTensor.natConst (0 : ℕ) (1 : ℕ) from
      ⟨(eqToIso (congrArg _ hu.symm)) ≪≫ i ≪≫ eqToIso (congrArg _ (NatGammaTensor.under_inc 1))⟩).map
        NatGammaTensor.inc)) zero_ne_one

/-- The member `a` of `({false ≤ true}, or)`, as an object of its underlying ∞-category. -/
def orVertex (a : Bool) :
    (underlyingCategory (FoundationalLemmas.MaxOrder.proj Bool)) _⦋0⦌ :=
  yonedaEquiv (pullback.lift
    (yonedaEquiv.symm (ULift.up (ComposableArrows.mk₀
      (⟨FinPointed.of 1, fun _ => a⟩ : FoundationalLemmas.MaxOrder.Family Bool)))) (𝟙 _)
    (by
      apply yonedaEquiv.injective
      rw [Category.id_comp, yonedaEquiv_comp]
      erw [Equiv.apply_symm_apply, yonedaEquiv_const]
      exact ULift.ext _ _ (ComposableArrows.ext₀ rfl)) :
    Δ[0] ⟶ underlyingCategory (FoundationalLemmas.MaxOrder.proj Bool))

/-- The family of a member in the total category. -/
theorem underlyingι_orVertex (a : Bool) :
    (underlyingι (FoundationalLemmas.MaxOrder.proj Bool)).app _ (orVertex a) =
      ULift.up (ComposableArrows.mk₀
        (⟨FinPointed.of 1, fun _ => a⟩ : FoundationalLemmas.MaxOrder.Family Bool)) := by
  rw [orVertex, ← yonedaEquiv_comp, underlyingι, pullback.lift_fst]
  exact Equiv.apply_symm_apply _ _

open FoundationalLemmas.MaxOrder in
/-- The unit of `({false ≤ true}, or)` is `false`: its identity identification does not make
`true` the unit. -/
theorem not_isMonoidalIdentification_or_true :
    ¬ IsMonoidalIdentification (proj Bool) (𝟙 _) (orVertex true) := by
  rintro ⟨-, -, x, ⟨f, hc, hf, h0⟩, hx⟩
  obtain ⟨a, b, g, hg, rfl⟩ := exists_edge_eq (FinPointed.fold 0) f hf
  have hb : b = push g.1 a := (isCocartesianEdge_edge_iff g).1 hc
  have hb0 : b (0 : Fin 1) = false := by
    rw [hb, push]
    refine le_antisymm (Finset.sup_le fun i _ => i.elim0) (Bool.false_le _)
  have h1 := hx.map (underlyingι (proj Bool) ≫ fromTotal Bool)
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, NatTrans.id_app,
    ConcreteCategory.id_apply, underlyingι_orVertex, ← h0] at h1
  obtain ⟨m⟩ := h1
  let F : ((truncation 2).obj (nerve (FoundationalLemmas.MaxOrder.Family Bool))).HomotopyCategory ⥤ FoundationalLemmas.MaxOrder.Family Bool :=
    Truncated.HomotopyCategory.lift (fun v => nerveEquiv v)
      (fun e => nerve.homEquiv (Edge.ofTruncated e))
      (fun v => nerve.homEquiv_id v)
      (fun t => nerve.homEquiv_comp (Edge.CompStruct.ofTruncated t))
  have i : (⟨FinPointed.of 1, b⟩ : FoundationalLemmas.MaxOrder.Family Bool) ≅ ⟨FinPointed.of 1, fun _ => true⟩ := F.mapIso m
  cases h : i.inv.1.hom.toFun (some (0 : Fin 1)) with
  | none =>
    have h2 := congrArg (fun φ => φ.1.hom.toFun (some (0 : Fin 1))) i.inv_hom_id
    change i.hom.1.hom.toFun (i.inv.1.hom.toFun (some (0 : Fin 1))) = some (0 : Fin 1) at h2
    rw [h, show i.hom.1.hom.toFun none = none from i.hom.1.hom.map_point] at h2
    exact absurd h2 (by simp)
  | some j =>
    have h2 : true ≤ b j := i.inv.2 (0 : Fin 1) j h
    rw [show j = (0 : Fin 1) from Subsingleton.elim (α := Fin 1) _ _, hb0] at h2
    exact absurd h2 (by decide)

/-- An ∞-operad with a unit object is not enough: the ∞-operad `E₀` has one, lacks tensor
products and identifies nothing with a symmetric monoidal structure. -/
theorem not_isMonoidalIdentification_ezero
    (a : (underlyingCategory FoundationalLemmas.SmashProduct.ezeroProj.{u}) _⦋0⦌) :
    ¬ IsMonoidalIdentification FoundationalLemmas.SmashProduct.ezeroProj.{u} (𝟙 _) a := fun h =>
  FoundationalLemmas.SmashProduct.not_isSymmetricMonoidal_ezero h.1

/-- The tensor functor of `(ℕ, +)`. -/
def natTensor : TensorFunctor NatGammaTensor.natProj where
  pair := NatGammaTensor.natPair
  tensor := NatGammaTensor.natTensor
  transport_fst := NatGammaTensor.transport_fst
  transport_snd := NatGammaTensor.transport_snd
  transport_tensor := NatGammaTensor.transport_tensor

/-- Along the identity, addition is the transported tensor of `(ℕ, +)`. -/
theorem isTransportedTensor_nat_add :
    IsTransportedTensor natTensor (𝟙 _) NatGammaTensor.natTensor :=
  ⟨eqToIso (by simp only [id_tensorHom_id, Category.id_comp, Category.comp_id]; rfl)⟩

/-- The first projection is not the transported tensor of `(ℕ, +)`: at `(0, 1)` they differ. -/
theorem not_isTransportedTensor_nat_fst :
    ¬ IsTransportedTensor natTensor (𝟙 _) (fst _ _) := by
  intro h
  have h' := vertexIso_app_of_diagramVertex h
    (NatGammaTensor.inc.app _ (0 : ℕ), NatGammaTensor.inc.app _ (1 : ℕ))
  have e : natTensor.tensor.app (op ⦋0⦌)
      (NatGammaTensor.inc.app (op ⦋0⦌) (0 : ℕ), NatGammaTensor.inc.app (op ⦋0⦌) (1 : ℕ)) =
      NatGammaTensor.inc.app (op ⦋0⦌) (1 : ℕ) := by
    change NatGammaTensor.natTensor.app _ _ = _
    rw [NatGammaTensor.natTensor_apply]
  simp only [id_tensorHom_id, Category.id_comp, Category.comp_id, e] at h'
  exact zero_ne_one (natObj_eq_of_vertexIso h')

variable {m : infinityCategoryOfPointedSpaces.{u} ⊗ infinityCategoryOfPointedSpaces.{u} ⟶
  infinityCategoryOfPointedSpaces.{u}}

/-- On pointed CW complexes the `0`-sphere is a unit of any smash product. -/
theorem zeroSphere_smash (h : IsSmashProduct m) {X : Type u} [TopologicalSpace X] [T2Space X]
    [Topology.CWComplex (Set.univ : Set X)] {x₀ : X}
    (hx : x₀ ∈ (Topology.CWComplex.skeleton (Set.univ : Set X) 0 : Set X)) :
    VertexIso infinityCategoryOfPointedSpaces.{u}
      (m.app _ (zeroSphere.{u}, pointedSpaceVertex x₀)) (pointedSpaceVertex x₀) :=
  vertexIso_trans
    (vertexIso_app_pair m (vertexIso_symm vertexIso_two_zeroSphere) ⟨Iso.refl _⟩)
    (vertexIso_trans (h.2.2 Two X two₀ x₀ (mem_skeleton_zero _) hx)
      (vertexIso_of_homeomorph (collapseUnit x₀) rfl))

/-- On pointed CW complexes any smash product is commutative. -/
theorem smash_comm (h : IsSmashProduct m) {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space X] [T2Space Y] [Topology.CWComplex (Set.univ : Set X)]
    [Topology.CWComplex (Set.univ : Set Y)] {x₀ : X} {y₀ : Y}
    (hx : x₀ ∈ (Topology.CWComplex.skeleton (Set.univ : Set X) 0 : Set X))
    (hy : y₀ ∈ (Topology.CWComplex.skeleton (Set.univ : Set Y) 0 : Set Y)) :
    VertexIso infinityCategoryOfPointedSpaces.{u}
      (m.app _ (pointedSpaceVertex x₀, pointedSpaceVertex y₀))
      (m.app _ (pointedSpaceVertex y₀, pointedSpaceVertex x₀)) :=
  vertexIso_trans (h.2.2 X Y x₀ y₀ hx hy)
    (vertexIso_trans (vertexIso_of_homeomorph (collapseComm x₀ y₀) rfl)
      (vertexIso_symm (h.2.2 Y X y₀ x₀ hy hx)))

/-- The smash product of two `0`-spheres is the `0`-sphere. -/
theorem zeroSphere_smash_zeroSphere (h : IsSmashProduct m) :
    VertexIso infinityCategoryOfPointedSpaces.{u} (m.app _ (zeroSphere.{u}, zeroSphere.{u}))
      zeroSphere.{u} :=
  vertexIso_trans
    (vertexIso_app_pair m ⟨Iso.refl _⟩ (vertexIso_symm vertexIso_two_zeroSphere))
    (vertexIso_trans (zeroSphere_smash h (mem_skeleton_zero two₀)) vertexIso_two_zeroSphere)

/-- The smash product of the `0`-sphere with the point is the point, whereas their product and
their wedge are two-point spaces. -/
theorem zeroSphere_smash_basepoint (h : IsSmashProduct m) :
    VertexIso infinityCategoryOfPointedSpaces.{u}
      (m.app _ (zeroSphere.{u}, basepoint basepointMem.{u})) (basepoint basepointMem.{u}) :=
  vertexIso_trans
    (vertexIso_app_pair m ⟨Iso.refl _⟩ (vertexIso_symm vertexIso_point_basepoint))
    (vertexIso_trans (zeroSphere_smash h (mem_skeleton_zero _)) vertexIso_point_basepoint)

/-- For discrete `A` and `B` the smash product of `A₊` and `B₊` is `(A × B)₊`, the base point
the added one: neither the product nor the wedge. -/
theorem smash_discrete (h : IsSmashProduct m) {A B : Type u} [TopologicalSpace (Option A)]
    [DiscreteTopology (Option A)] [TopologicalSpace (Option B)] [DiscreteTopology (Option B)]
    [TopologicalSpace (Option (A × B))] [DiscreteTopology (Option (A × B))] :
    VertexIso infinityCategoryOfPointedSpaces.{u}
      (m.app _ (pointedSpaceVertex (none : Option A), pointedSpaceVertex (none : Option B)))
      (pointedSpaceVertex (none : Option (A × B))) :=
  vertexIso_trans (h.2.2 _ _ _ _ (mem_skeleton_zero _) (mem_skeleton_zero _))
    (vertexIso_of_homeomorph (FoundationalLemmas.SmashProduct.collapseSets A B) rfl)

/-- The `0`-sphere is a unit on the right as well. -/
theorem smash_zeroSphere (h : IsSmashProduct m) {X : Type u} [TopologicalSpace X] [T2Space X]
    [Topology.CWComplex (Set.univ : Set X)] {x₀ : X}
    (hx : x₀ ∈ (Topology.CWComplex.skeleton (Set.univ : Set X) 0 : Set X)) :
    VertexIso infinityCategoryOfPointedSpaces.{u}
      (m.app _ (pointedSpaceVertex x₀, zeroSphere.{u})) (pointedSpaceVertex x₀) :=
  vertexIso_trans (vertexIso_app_pair m ⟨Iso.refl _⟩ (vertexIso_symm vertexIso_two_zeroSphere))
    (vertexIso_trans (smash_comm h hx (mem_skeleton_zero _))
      (vertexIso_trans (vertexIso_app_pair m vertexIso_two_zeroSphere ⟨Iso.refl _⟩)
        (zeroSphere_smash h hx)))

/-- The base point absorbs every pointed space, CW complex or not: a smash product preserves the
initial object in each variable. -/
theorem smash_basepoint (h : IsSmashProduct m)
    (X : infinityCategoryOfPointedSpaces.{u} _⦋0⦌) :
    VertexIso infinityCategoryOfPointedSpaces.{u} (m.app _ (X, basepoint basepointMem.{u}))
      (basepoint basepointMem.{u}) ∧
    VertexIso infinityCategoryOfPointedSpaces.{u} (m.app _ (basepoint basepointMem.{u}, X))
      (basepoint basepointMem.{u}) :=
  ⟨FoundationalLemmas.SmashProduct.vertexIso_app_basepoint h _ X,
    FoundationalLemmas.SmashProduct.vertexIso_basepoint_app h _ X⟩

/-- Collapsing the axes of `S⁰ × ∗` leaves one point. -/
theorem vertexIso_collapse_two_point :
    VertexIso infinityCategoryOfPointedSpaces.{u}
      (pointedSpaceVertex (_root_.SmashProduct.base two₀.{u} PUnit.unit.{u + 1}))
      (basepoint basepointMem.{u}) :=
  vertexIso_trans (vertexIso_of_homeomorph (collapseUnit PUnit.unit) rfl)
    vertexIso_point_basepoint

/-- The first projection does not have the collapsed values: `(S⁰, ∗)` must go to the point. -/
theorem not_hasCollapsedValues_fst : ¬ HasCollapsedValues
    (fst infinityCategoryOfPointedSpaces.{u} infinityCategoryOfPointedSpaces.{u}) := fun h =>
  not_vertexIso_zeroSphere_basepoint (vertexIso_trans (vertexIso_symm vertexIso_two_zeroSphere)
    (vertexIso_trans (h Two PUnit two₀ PUnit.unit (mem_skeleton_zero _) (mem_skeleton_zero _))
      vertexIso_collapse_two_point))

/-- The constant map at the base point does not have the collapsed values: `(S⁰, S⁰)` must go to
`S⁰`. -/
theorem not_hasCollapsedValues_const_basepoint :
    ¬ HasCollapsedValues (const (basepoint basepointMem.{u})) := fun h => by
  have h' := h Two Two two₀ two₀ (mem_skeleton_zero _) (mem_skeleton_zero _)
  erw [const_app_vertex] at h'
  exact not_vertexIso_zeroSphere_basepoint (vertexIso_symm (vertexIso_trans h'
    (vertexIso_trans (vertexIso_of_homeomorph (collapseUnit two₀) rfl) vertexIso_two_zeroSphere)))

/-- The first projection is not cocontinuous in its second variable: it sends `(S⁰, ∗)`, where
`∗` is initial, to `S⁰`, which is not. -/
theorem not_preservesSmallColimitsSeparately_fst : ¬ PreservesSmallColimitsSeparately.{u}
    (fst infinityCategoryOfPointedSpaces.{u} infinityCategoryOfPointedSpaces.{u}) := fun h =>
  have := quasicategory_infinityCategoryOfPointedSpaces.{u}
  not_vertexIso_zeroSphere_basepoint (FoundationalLemmas.SmashProduct.vertexIso_of_isHomInitial
    (FoundationalLemmas.SmashProduct.isHomInitial_app_left h zeroSphere.{u}
      (FoundationalLemmas.SmashProduct.isZeroVertex_basepoint basepointMem.{u}).1)
    (FoundationalLemmas.SmashProduct.isZeroVertex_basepoint basepointMem.{u}).1)

/-- The first projection is no smash product, on two counts: it takes `(S⁰, ∗)` to `S⁰`, so its
values are not the collapsed products, and it is not cocontinuous in its second variable. -/
theorem not_isSmashProduct_fst :
    ¬ IsSmashProduct (fst infinityCategoryOfPointedSpaces.{u} infinityCategoryOfPointedSpaces.{u}) ∧
      ¬ HasCollapsedValues (fst infinityCategoryOfPointedSpaces.{u} infinityCategoryOfPointedSpaces.{u}) ∧
      ¬ PreservesSmallColimitsSeparately.{u} (fst infinityCategoryOfPointedSpaces.{u} infinityCategoryOfPointedSpaces.{u}) :=
  ⟨fun h => not_hasCollapsedValues_fst h.2.2, not_hasCollapsedValues_fst,
    not_preservesSmallColimitsSeparately_fst⟩

/-- The constant map at the base point is no smash product: it takes `(S⁰, S⁰)` to the point,
which is not the collapsed product. -/
theorem not_isSmashProduct_const_basepoint :
    ¬ IsSmashProduct (const (basepoint basepointMem.{u})) ∧ ¬ HasCollapsedValues (const (basepoint basepointMem.{u})) :=
  ⟨fun h => not_hasCollapsedValues_const_basepoint h.2.2, not_hasCollapsedValues_const_basepoint⟩

/-- The constant map at the base point is no smash product, and the point with its trivial
monoidal structure does not exhibit it as one: neither is the point equivalent to `S_*`, nor is
that map carried from the tensor of the point when the point goes to `S⁰`. -/
theorem not_isSmashProduct_of_point :
    ¬ IsSmashProduct (const (basepoint basepointMem.{u})) ∧
      ¬ IsMonoidalIdentification (𝟙 finPointedNerve.{u + 1}) (const zeroSphere.{u}) zeroSphere.{u} ∧
      ¬ IsTransportedTensor TerminalMonoidal.tensorFunctor.{u + 1} (const zeroSphere.{u}) (const (basepoint basepointMem.{u})) :=
  ⟨not_isSmashProduct_const_basepoint.1, not_isMonoidalIdentification_point,
    not_isTransportedTensor_point⟩

/-- The two-point space is `S⁰`, and any smash product squares it to `S⁰`. -/
theorem smash_twoPointSpace :
    VertexIso infinityCategoryOfPointedSpaces.{u} (pointedSpaceVertex two₀.{u}) zeroSphere.{u} ∧
      ∀ m : infinityCategoryOfPointedSpaces.{u} ⊗ infinityCategoryOfPointedSpaces.{u} ⟶
        infinityCategoryOfPointedSpaces.{u}, IsSmashProduct m →
        VertexIso infinityCategoryOfPointedSpaces.{u}
          (m.app _ (pointedSpaceVertex two₀.{u}, pointedSpaceVertex two₀.{u})) zeroSphere.{u} :=
  ⟨vertexIso_two_zeroSphere, fun _ h => vertexIso_trans
    (vertexIso_app_pair _ vertexIso_two_zeroSphere vertexIso_two_zeroSphere)
    (zeroSphere_smash_zeroSphere h)⟩

/-- The unit clause has content. `S⁰` is neutral for every smash product, whereas the identity of
`({false ≤ true}, or)` does not make `true` the unit and `E₀`, an operad with a unit object but
no tensor products, is no monoidal structure. -/
theorem smash_unit_clause :
    (∀ m : infinityCategoryOfPointedSpaces.{u} ⊗ infinityCategoryOfPointedSpaces.{u} ⟶
        infinityCategoryOfPointedSpaces.{u}, IsSmashProduct m →
        VertexIso infinityCategoryOfPointedSpaces.{u} (m.app _ (zeroSphere.{u}, zeroSphere.{u})) zeroSphere.{u}) ∧
      ¬ IsMonoidalIdentification (FoundationalLemmas.MaxOrder.proj Bool) (𝟙 _) (orVertex true) ∧
      ∀ a : (underlyingCategory FoundationalLemmas.SmashProduct.ezeroProj.{u}) _⦋0⦌,
        ¬ IsMonoidalIdentification FoundationalLemmas.SmashProduct.ezeroProj.{u} (𝟙 _) a :=
  ⟨fun _ h => zeroSphere_smash_zeroSphere h, not_isMonoidalIdentification_or_true,
    not_isMonoidalIdentification_ezero⟩

end SSet.SmashProductSanity

end
