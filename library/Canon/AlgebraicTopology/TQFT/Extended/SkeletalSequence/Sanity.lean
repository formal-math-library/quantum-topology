import Canon.AlgebraicTopology.TQFT.Extended.SkeletalSequence
import Canon.AlgebraicTopology.SimplicialSpace.NFoldSegal.Sanity
import Canon.RepresentationTheory.Groupoid.TwoRepresentation
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete
import Mathlib.CategoryTheory.SingleObj
import Canon.Lemmas.ComplementaryLemmas.SkeletalSequence.DiscreteGroup
import Canon.Lemmas.ComplementaryLemmas.SkeletalSequence.Loops

universe w u

open CategoryTheory MonoidalCategory Opposite Simplicial SimplexCategory Topology unitInterval

namespace ContinuousMap

/-- Test (0-connective = essentially surjective, read on `π₀`): the inclusion of a point into
`ℝ` is 0-connective although it is not surjective. -/
theorem isConnective_zero_const_real :
    IsConnective 0 (ContinuousMap.const PUnit.{1} (0 : ℝ)) := by
  intro y
  exact ⟨PUnit.unit, PathConnectedSpace.joined _ _⟩

/-- Degenerate: the map from the empty space to the point is not k-connective for any `k`. -/
theorem not_isConnective_pempty (k : ℕ) :
    ¬ IsConnective k (ContinuousMap.const PEmpty.{1} (PUnit.unit : PUnit.{1})) := by
  cases k with
  | zero =>
    intro h
    obtain ⟨x, -⟩ := h PUnit.unit
    exact x.elim
  | succ k =>
    intro h
    unfold IsConnective at h
    obtain ⟨x, -⟩ := h.1 PUnit.unit
    exact x.elim

/-- Non-instance: `Bool → ∗` is 0-connective but not 1-connective (it is not injective on
`π₀`: the path space from `true` to `false` is empty). -/
theorem isConnective_zero_bool_and_not_one :
    IsConnective 0 (ContinuousMap.const Bool (PUnit.unit : PUnit.{1})) ∧
      ¬ IsConnective 1 (ContinuousMap.const Bool (PUnit.unit : PUnit.{1})) := by
  refine ⟨fun _ => ⟨true, Joined.refl _⟩, fun h => ?_⟩
  unfold IsConnective at h
  obtain ⟨γ, -⟩ := h.2 true false (Path.refl PUnit.unit)
  have := PreconnectedSpace.constant inferInstance γ.continuous (x := 0) (y := 1)
  simp only [Path.source, Path.target, Bool.true_eq_false] at this

end ContinuousMap

namespace CategoryTheory.NFoldSimplicialObject

/-- Test (`n ≥ 1`): a 0-connective functor is an essentially surjective one. -/
theorem isConnective_zero_iff {m : ℕ} {X Y : NFoldSimplicialObject (m + 1) DeltaGenerated.{u}}
    (f : X ⟶ Y) : IsConnective 0 f ↔ IsEssentiallySurjective f :=
  Iff.rfl

/-- Non-instance (`n = 1`): the map from the empty 1-fold space to the point is not
1-connective (it is not essentially surjective). -/
theorem not_isConnective_one_empty_point :
    ¬ IsConnective 1
      ((Functor.const (Fin 1 → SimplexCategoryᵒᵖ)).map (TopCat.toDeltaGenerated.map
        (TopCat.ofHom (ContinuousMap.const PEmpty.{u + 1} PUnit.unit)))) := by
  rintro ⟨h, -⟩
  obtain ⟨x, -⟩ := h PUnit.unit
  exact x.elim

/-- `f_*` sends the identity loop `1_x` to the identity loop `1_{f x}`. -/
theorem homObjectMap_idLoop {m : ℕ} {X Y : NFoldSimplicialObject (m + 1) DeltaGenerated.{u}}
    (f : X ⟶ Y) (x : X.obj fun _ => op ⦋0⦌) :
    ((homObjectMap f x x).app _).hom.hom (idLoop X x) = idLoop Y ((f.app _).hom.hom x) := by
  refine Subtype.ext (Prod.ext (ContinuousMap.ext fun _ => ?_) (Prod.ext ?_
    (ContinuousMap.ext fun _ => ?_)))
  · exact congrArg (fun g => g.hom.hom x)
      (f.naturality (fromZero ((insertCoordinate 0).obj (op ⦋0⦌, fun _ => op ⦋0⦌))))
  · exact congrArg (fun g => g.hom.hom x)
      (f.naturality (fromZero ((insertCoordinate 0).obj (op ⦋1⦌, fun _ => op ⦋0⦌))))
  · exact congrArg (fun g => g.hom.hom x)
      (f.naturality (fromZero ((insertCoordinate 0).obj (op ⦋0⦌, fun _ => op ⦋0⦌))))

/-- Characterisation, easiest instance: `Ω^1_1 C = ΩC` (`K` the unit), i.e.
`Map_{Ω_b B}(1, 1) = Ω²_b B`. -/
theorem iteratedLoopingAt_one_iteratedIdLoop {j : ℕ}
    (B : NFoldSimplicialObject (j + 1 + 1) DeltaGenerated.{u}) (b : B.obj fun _ => op ⦋0⦌) :
    OfDelooping.iteratedLoopingAt 1 B b (iteratedIdLoop 1 B b) =
      iteratedLooping (m := j) 2 B b :=
  rfl

/-- Convention: a point of `Ω^m_K C = Map(1, K)` starts at the unit `1` (not at `K`). -/
theorem iteratedLoopingAt_source (m : ℕ) {j : ℕ}
    (B : NFoldSimplicialObject (j + 1 + m) DeltaGenerated.{u}) (b : B.obj fun _ => op ⦋0⦌)
    (K : (iteratedLooping m B b).obj fun _ => op ⦋0⦌) (k : Fin j → SimplexCategoryᵒᵖ)
    (p : (OfDelooping.iteratedLoopingAt m B b K).obj k) :
    (show homSpace (iteratedLooping m B b) (iteratedIdLoop m B b) K k from p).1.1 0 =
      degen (iteratedLooping m B b) (iteratedIdLoop m B b) k :=
  (show homSpace (iteratedLooping m B b) (iteratedIdLoop m B b) K k from p).2.1

/-- Agreement: for a space (a 0-fold object), m-truncation is the library's `IsNTruncated`
(homotopy m-type). -/
theorem isTruncated_zero_iff_isNTruncated (m : ℕ)
    (X : NFoldSimplicialObject 0 DeltaGenerated.{u}) :
    IsTruncated m X ↔ IsNTruncated m (X.obj fun i => i.elim0) :=
  ⟨fun h j hj x => h j x hj, fun h j x hj => h j hj x⟩

end CategoryTheory.NFoldSimplicialObject

namespace CategoryTheory

open NFoldSimplicialObject

/-- Positive homotopy groups of a space whose paths are constant are trivial. -/
theorem subsingleton_pi_of_joined_eq {Y : Type*} [TopologicalSpace Y]
    (hY : ∀ a b : Y, Joined a b → a = b) (i : ℕ) (z : Y) (hi : 0 < i) :
    Subsingleton (π_ i Y z) := by
  have : PathConnectedSpace I := NFoldSegalSanity.pathConnectedSpace_unitInterval
  have key : ∀ p : GenLoop (Fin i) Y z, p = GenLoop.const := fun p => GenLoop.ext _ _ fun t => by
    have hb : (fun _ => 0 : I^(Fin i)) ∈ Cube.boundary (Fin i) := ⟨⟨0, hi⟩, Or.inl rfl⟩
    rw [GenLoop.const_apply]
    exact (hY _ _ ((PathConnectedSpace.joined t _).map p.1.continuous)).trans
      (GenLoop.boundary p _ hb)
  refine ⟨fun a b => Quotient.inductionOn₂ a b fun p q => ?_⟩
  rw [key p, key q]

/-- In a mapping space of the discrete nerve of `[1]` every path is constant. -/
theorem homObject_nerveOne_joined (x y : NFoldSegalSanity.nerveOne.obj fun _ => op ⦋0⦌)
    (a b : (homObject NFoldSegalSanity.nerveOne x y).obj fun i => i.elim0) (h : Joined a b) :
    a = b := by
  refine NFoldSegalSanity.eq_of_joined_coreflect (fun a b ⟨γ⟩ => ?_) a b h
  have : PathConnectedSpace I := NFoldSegalSanity.pathConnectedSpace_unitInterval
  refine Subtype.ext (Prod.ext (ContinuousMap.ext fun t => ?_) (Prod.ext ?_
    (ContinuousMap.ext fun t => ?_)))
  · exact NFoldSegalSanity.nerveSS_joined (k := 0) _ _
      (Joined.map ⟨γ⟩ (f := fun e => e.1.1 t) (by fun_prop))
  · exact NFoldSegalSanity.nerveSS_joined (k := 1) _ _
      (Joined.map ⟨γ⟩ (f := fun e => e.1.2.1) (by fun_prop))
  · exact NFoldSegalSanity.nerveSS_joined (k := 0) _ _
      (Joined.map ⟨γ⟩ (f := fun e => e.1.2.2 t) (by fun_prop))

/-- The nerve of `[1]` is `(1 + j)`-truncated for every `j`. -/
theorem isTruncated_nerveOne (j : ℕ) : IsTruncated (1 + j) NFoldSegalSanity.nerveOne :=
  fun x y i z hi => subsingleton_pi_of_joined_eq (homObject_nerveOne_joined x y) i z (by omega)

namespace PointedDeloopingSequence

/-- Characterisation: `ΩC⃗` ends with `ΩC_{n+2} = Ω²_∗ BC_{n+2}` and starts with `ΩC_2`:
looping drops the first stage, not the last. -/
theorem loop_deloop_last_and_zero {n : ℕ} (S : PointedDeloopingSequence.{u} (n + 1)) :
    S.loop.deloop (Fin.last n) =
        homObject (S.deloop (Fin.last (n + 1))) (S.baseAt (Fin.last (n + 1)))
          (S.baseAt (Fin.last (n + 1))) ∧
      S.loop.deloop 0 = homObject (S.deloop (Fin.succ 0)) (S.baseAt (Fin.succ 0))
          (S.baseAt (Fin.succ 0)) :=
  ⟨rfl, rfl⟩

/-- Characterisation: every base point of `ΩC⃗` is the identity loop `1 ∈ Ω_∗ BB_{i+2}`
(the maps `Ω f_k` preserve units). -/
theorem loop_baseAt {n : ℕ} (S : PointedDeloopingSequence.{u} (n + 1)) (i : Fin (n + 1)) :
    S.loop.baseAt i = idLoop (S.deloop i.succ) (S.baseAt i.succ) := by
  induction i using Fin.induction with
  | zero => rfl
  | succ i ih =>
    exact (congrArg ((homObjectMap (S.map i.succ) _ _).app _).hom.hom ih).trans
      (homObjectMap_idLoop _ _)

end PointedDeloopingSequence

end CategoryTheory

namespace SSet

instance : Subsingleton (Δ[0] _⦋0⦌) :=
  inferInstanceAs (Subsingleton (ULift.{_, 0} (⦋0⦌ ⟶ ⦋0⦌)))

instance : Subsingleton (Δ[0] _⦋1⦌) :=
  inferInstanceAs (Subsingleton (ULift.{_, 0} (⦋1⦌ ⟶ ⦋0⦌)))

/-- Test value: the equivalence `h(N C) ≌ C` (the counit of `hoFunctor₂ ⊣ nerveFunctor₂`),
sending the vertex `x` to `nerveEquiv x`. -/
noncomputable def nerveHoEquiv (C : Type u) [SmallCategory C] :
    ((truncation 2).obj (nerve C)).HomotopyCategory ≌ C :=
  Cat.equivOfIso (asIso (Truncated.nerve₂Adj.counit.app (Cat.of C)))

/-- Instance: the point `Δ[0]` (with its unique tensor product) has duals. -/
theorem DualizabilityData.nonempty_stdSimplex_zero :
    Nonempty (DualizabilityData Δ[0] (CartesianMonoidalCategory.fst Δ[0] Δ[0])) := by
  let x : Δ[0] _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let e : Δ[0] _⦋1⦌ := Δ[0].σ 0 x
  have hs : ∀ {a b : ((truncation 2).obj Δ[0]).HomotopyCategory}, Subsingleton (a ⟶ b) :=
    fun {_ _} => inferInstance
  have ho : ∀ a b : ((truncation 2).obj Δ[0]).HomotopyCategory, a = b :=
    fun _ _ => Subsingleton.elim _ _
  let M : MonoidalCategory ((truncation 2).obj Δ[0]).HomotopyCategory :=
    { tensorObj a _ := a
      whiskerLeft a _ _ _ := 𝟙 a
      whiskerRight f _ := f
      tensorHom f _ := f
      tensorUnit := vertexHoObj x
      associator a _ _ := Iso.refl a
      leftUnitor a := eqToIso (ho _ a)
      rightUnitor a := Iso.refl a
      tensorHom_def _ _ := hs.elim _ _
      id_tensorHom_id _ _ := hs.elim _ _
      tensorHom_comp_tensorHom _ _ _ _ := hs.elim _ _
      whiskerLeft_id _ _ := hs.elim _ _
      id_whiskerRight _ _ := hs.elim _ _
      associator_naturality _ _ _ := hs.elim _ _
      leftUnitor_naturality _ := hs.elim _ _
      rightUnitor_naturality _ := hs.elim _ _
      pentagon _ _ _ _ := hs.elim _ _
      triangle _ _ := hs.elim _ _ }
  exact ⟨{
    unit := x
    dual X := X
    ev _ := e
    ev_src _ := Subsingleton.elim _ _
    ev_tgt _ := Subsingleton.elim _ _
    coev _ := e
    coev_src _ := Subsingleton.elim _ _
    coev_tgt _ := Subsingleton.elim _ _
    contract _ _ _ := e
    contract_src _ _ _ := Subsingleton.elim _ _
    contract_tgt _ _ _ := Subsingleton.elim _ _
    monoidal := M
    tensorObj_mk _ _ := ho _ _
    tensorHom_edgeHoHom _ _ := hs.elim _ _
    tensorUnit_eq := ho _ _
    exactPairing _ :=
      { coevaluation' := eqToHom (ho _ _)
        evaluation' := eqToHom (ho _ _)
        coevaluation_evaluation' := hs.elim _ _
        evaluation_coevaluation' := hs.elim _ _ }
    coevaluation_eq _ := hs.elim _ _
    evaluation_eq _ := hs.elim _ _ }⟩

/-- Test value: the tensor product `max` on the nerve of the poset `0 < 1`. -/
def maxNerve : nerve (Fin 2) ⊗ nerve (Fin 2) ⟶ nerve (Fin 2) where
  app _ := TypeCat.ofHom fun p => Monotone.functor
    (f := fun i => max (p.1.obj i) (p.2.obj i))
    (fun _ _ h => max_le_max (p.1.monotone h) (p.2.monotone h))
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ =>
    CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ => Subsingleton.elim _ _)

/-- Non-instance: `(N(0 < 1), max)` has no duals, although it has duality data recording only
endpoints (unit `1`, every dual `1`): the evaluation of `1` forces the unit to be `1`, and then
there is no left unitor `1 ⊗ 0 → 0` in `h(N(0 < 1)) ≌ (0 < 1)`. -/
theorem DualizabilityData.isEmpty_nerve_max :
    IsEmpty (DualizabilityData (nerve (Fin 2)) maxNerve) := by
  refine ⟨fun D => ?_⟩
  let := D.monoidal
  let F := (nerveHoEquiv (Fin 2)).functor
  let o : Fin 2 → nerve (Fin 2) _⦋0⦌ := fun i => nerveEquiv.symm i
  let := D.exactPairing (o 1)
  have h0 := leOfHom (F.map (eqToHom (show vertexHoObj (maxNerve.app _ (D.unit, o 0)) =
      𝟙_ _ ⊗ vertexHoObj (o 0) by rw [D.tensorUnit_eq, D.tensorObj_mk]) ≫
    (λ_ (vertexHoObj (o 0))).hom))
  have h1 := leOfHom (F.map (eqToHom (D.tensorObj_mk (D.dual (o 1)) (o 1)).symm ≫
    ε_ (vertexHoObj (o 1)) (vertexHoObj (D.dual (o 1))) ≫ eqToHom D.tensorUnit_eq))
  change max (nerveEquiv D.unit) (0 : Fin 2) ≤ 0 at h0
  change max _ (1 : Fin 2) ≤ nerveEquiv D.unit at h1
  rw [max_le_iff] at h1 h0
  exact absurd (h1.2.trans h0.1) (by decide)

/-- Test value: the category of nonempty finite sets `Fin m` (`m : ℕ+`) and all maps. -/
structure FinPos where
  /-- The cardinality `m` of `Fin m`. -/
  len : ℕ+

instance : SmallCategory FinPos where
  Hom m n := Fin m.len → Fin n.len
  id _ := id
  comp f g := g ∘ f

/-- Test value: the cartesian product `Fin m × Fin n ≃ Fin (m * n)` of nonempty finite sets. -/
def FinPos.prodFunctor : FinPos × FinPos ⥤ FinPos where
  obj p := ⟨p.1.len * p.2.len⟩
  map {p q} f := fun x : Fin (p.1.len * p.2.len) =>
    finProdFinEquiv ((f.1 : Fin p.1.len → Fin q.1.len) (finProdFinEquiv.symm x).1,
      (f.2 : Fin p.2.len → Fin q.2.len) (finProdFinEquiv.symm x).2)
  map_id _ := by funext x; exact finProdFinEquiv.apply_symm_apply x
  map_comp f g := by
    funext x
    exact (congrArg (fun y => finProdFinEquiv ((g.1 : Fin _ → Fin _) y.1,
      (g.2 : Fin _ → Fin _) y.2)) (finProdFinEquiv.symm_apply_apply
        ((f.1 : Fin _ → Fin _) (finProdFinEquiv.symm x).1,
          (f.2 : Fin _ → Fin _) (finProdFinEquiv.symm x).2))).symm

/-- Test value: the tensor map `N C × N C → N C` of a functor `T : C × C ⥤ C`. -/
def nerveTensor {C : Type u} [Category.{w} C] (T : C × C ⥤ C) :
    nerve C ⊗ nerve C ⟶ nerve C where
  app _ := TypeCat.ofHom fun p => p.1.prod' p.2 ⋙ T
  naturality _ _ _ := rfl

/-- Non-instance (not thin): nonempty finite sets under `×` have no duals, since `Fin 2` has no
right dual: `Hom(1 × 2, w) ≃ Hom(1, w × d)` would give `1 = d` (`w = 1`) and `4 = 2d` (`w = 2`). -/
theorem DualizabilityData.isEmpty_nerve_finPos :
    IsEmpty (DualizabilityData (nerve FinPos) (nerveTensor FinPos.prodFunctor)) := by
  refine ⟨fun D => ?_⟩
  let := D.monoidal
  let v : ℕ+ → nerve FinPos _⦋0⦌ := fun n => nerveEquiv.symm ⟨n⟩
  let := D.exactPairing (v 2)
  have card_hom (a b : FinPos) : Nat.card (a ⟶ b) = (b.len : ℕ) ^ (a.len : ℕ) := by
    change Nat.card (Fin a.len → Fin b.len) = _
    rw [Nat.card_fun, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin,
      Fintype.card_fin]
  have card_hoHom (x y : nerve FinPos _⦋0⦌) :
      Nat.card (vertexHoObj x ⟶ vertexHoObj y) = Nat.card (nerveEquiv x ⟶ nerveEquiv y) :=
    Nat.card_congr (nerveHoEquiv FinPos).fullyFaithfulFunctor.homEquiv
  have key (w : ℕ+) :
      Nat.card (vertexHoObj ((nerveTensor FinPos.prodFunctor).app _ (v 1, v 2)) ⟶
        vertexHoObj (v w)) = Nat.card (vertexHoObj (v 1) ⟶
          vertexHoObj ((nerveTensor FinPos.prodFunctor).app _ (v w, D.dual (v 2)))) := by
    rw [← D.tensorObj_mk, ← D.tensorObj_mk]
    exact Nat.card_congr (tensorRightHomEquiv _ _ _ _)
  have h1 := key 1
  have h2 := key 2
  rw [card_hoHom, card_hoHom, card_hom, card_hom] at h1 h2
  change ((1 : ℕ+) : ℕ) ^ ((1 * 2 : ℕ+) : ℕ) =
    ((1 * (nerveEquiv (D.dual (v 2))).len : ℕ+) : ℕ) ^ ((1 : ℕ+) : ℕ) at h1
  change ((2 : ℕ+) : ℕ) ^ ((1 * 2 : ℕ+) : ℕ) =
    ((2 * (nerveEquiv (D.dual (v 2))).len : ℕ+) : ℕ) ^ ((1 : ℕ+) : ℕ) at h2
  simp only [PNat.mul_coe, PNat.val_ofNat, one_pow, pow_one, one_mul] at h1 h2
  omega

end SSet

namespace SkeletalSequenceSanity

open ComplementaryLemmas ComplementaryLemmas.DiscreteGroup ComplementaryLemmas.LoopObject NFoldSimplicialObject

section Underlying

variable {n : ℕ} {S : PointedDeloopingSequence.{u} n} (T : S.SymmetricStructure) (i : Fin (n + 1))

/-- The maps `R_i → X_i` keep all the base points. -/
theorem toDeloop_baseAt : ((T.toDeloop i).app _).hom.hom (T.resolution.baseAt i) = S.baseAt i := by
  induction i using Fin.induction with
  | zero => exact T.toDeloop_base
  | succ i ih =>
    exact (congrArg (fun f => (f.app _).hom.hom (T.resolution.baseAt i.castSucc))
      (T.toDeloop_comm i)).trans (congrArg ((S.map i).app _).hom.hom ih)

/-- The objects of `R_i` are weakly contractible. -/
theorem weakHomotopyEquivalences_toPoint_resolution (k : Fin (n + 1) → SimplexCategoryᵒᵖ) :
    DeltaGenerated.weakHomotopyEquivalences
      (toPoint ((level (T.resolution.deloop i) 0).obj k)) :=
  DeltaGeneratedQuillen.h5.comp_mem ((T.toDelooping i).app _) _ (T.toDelooping_mem i _)
    ((T.category i).special_zero k)

/-- The edges of a delooping are the underlying category. -/
def levelOne (C : SpecialSegalGammaObject.{u} n) : level C.delooping 1 ≅ C.toGamma.obj (1 : ℕ) :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun {k k'} φ => by
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    change (C.toGamma.map (SpecialSegalGammaObject.gammaOfSimplexOp.map (𝟙 (op ⦋1⦌)))).app k ≫
      (C.toGamma.obj (1 : ℕ)).map φ = _
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
    exact Category.id_comp _

/-- The underlying category of `C_i` is the category of loops of `X_i`: both are levelwise weakly
equivalent to the loops of `R_i`. -/
theorem nonempty_underlying_iso : Nonempty
    ((levelwiseWeakEquivalences (n + 1)).Q.obj ((T.category i).toGamma.obj (1 : ℕ)) ≅
      (levelwiseWeakEquivalences (n + 1)).Q.obj
        (homObject (S.deloop i) (S.baseAt i) (S.baseAt i))) := by
  let W := levelwiseWeakEquivalences.{u} (n + 1)
  let p : level (T.resolution.deloop i) 1 ⟶ level (T.category i).delooping 1 :=
    { app := fun k => (T.toDelooping i).app _
      naturality := fun _ _ φ => (T.toDelooping i).naturality _ }
  have h := homEdge_mem (T.resolution.deloop i) (T.resolution.baseAt i) (T.resolution.baseAt i)
    (weakHomotopyEquivalences_toPoint_resolution T i)
  exact ⟨W.Q.mapIso (levelOne (T.category i)).symm ≪≫
    (Localization.isoOfHom W.Q W p fun k => T.toDelooping_mem i _).symm ≪≫
    (Localization.isoOfHom W.Q W _ h).symm ≪≫
    Localization.isoOfHom W.Q W _ (T.toDeloop_mem i) ≪≫
    eqToIso (by rw [toDeloop_baseAt T i])⟩

end Underlying

section Monoid

variable {n : ℕ} (M : Fin (n + 1) → Type) [∀ i, Monoid (M i)]
  (φ : ∀ i : Fin n, M i.castSucc →* M i.succ)

/-- Test value: the sequence `BM_0 → ⋯ → BM_n` of the deloopings of discrete monoids, with the maps
given by homomorphisms `M_i → M_{i+1}`. -/
def monoidSeq : PointedDeloopingSequence.{0} n where
  deloop i := deloop (M i) (n + 1)
  base := point (M 0) (n + 1)
  map i := deloopMap (n + 1) (φ i)

variable {M φ}

/-- A discrete monoid whose delooping carries a symmetric monoidal structure is commutative: the
structure extends the composition of loops, which is the multiplication of the monoid. -/
theorem mul_comm_of_symmetricStructure (T : (monoidSeq M φ).SymmetricStructure) (i : Fin (n + 1))
    (a b : M i) : a * b = b * a := by
  refine mul_comm_of_delooping (T.category i) (T.toDelooping i) (T.toDelooping_mem i)
    (T.toDeloop i) (fun a => ?_) a b
  have h₀ : Subsingleton ((level (deloop (M i) (n + 1)) 0).obj fun _ => op ⦋0⦌) :=
    subsingleton_deloop_zero _ _ _
  obtain ⟨p, hp⟩ := (bijective_homSpace_edge (deloop (M i) (n + 1)) _ _ _ h₀).2
    (edge (n + 1) (fun _ => op ⦋0⦌) a)
  obtain ⟨c, hc⟩ := (T.toDeloop_mem i fun _ => op ⦋0⦌).1.2 (ZerothHomotopy.mk p)
  induction c using ZerothHomotopy.rec with | mk r => ?_
  have h := eq_of_joined_homObject _ _ _ _ h₀ (fun a b => eq_of_joined_disc a b) _ _
    (Quotient.exact hc)
  exact ⟨r.1.2.1, congrArg elt ((congrArg (fun p : homSpace (deloop (M i) (n + 1)) _ _ _ =>
    p.1.2.1) h).trans hp)⟩

/-- Non-instance: the symmetric group on three letters, with composition of loops as its product,
carries no symmetric monoidal structure, although it has as many elements as `ℤ/6`. -/
theorem isEmpty_symmetricStructure_perm : IsEmpty
    (PointedDeloopingSequence.SymmetricStructure (n := 0)
      ⟨fun _ => deloop (Equiv.Perm (Fin 3)) 1, point _ 1, fun i => i.elim0⟩) :=
  ⟨fun T => absurd (mul_comm_of_symmetricStructure (M := fun _ => Equiv.Perm (Fin 3))
    (φ := fun i => i.elim0) ⟨T.category, T.functor, T.resolution, T.toDelooping, T.toDelooping_mem,
      T.toDelooping_comm, T.toDeloop, T.toDeloop_base, fun i => i.elim0, T.toDeloop_mem⟩ 0
    (Equiv.swap (0 : Fin 3) 1) (Equiv.swap (1 : Fin 3) 2)) (by decide)⟩

end Monoid

section Group

variable {n : ℕ} (A : Fin (n + 1) → Type) [∀ i, AddCommGroup (A i)]
  (φ : ∀ i : Fin n, A i.castSucc →+ A i.succ)

/-- The two deloopings of an abelian group are compared compatibly with homomorphisms. -/
theorem mapDelooping_barToNerve {A B : Type} [AddCommGroup A] [AddCommGroup B] (φ : A →+ B)
    (n : ℕ) : mapDelooping (gammaMap φ n) ≫ barToNerve B n =
      barToNerve A n ≫ deloopMap n φ.toMultiplicative :=
  NatTrans.ext (funext fun _ => discMap_ext fun a => barSimplex_comp φ a)

/-- The comparison of the two deloopings of an abelian group identifies the loops. -/
theorem homObjectMap_barToNerve_mem (A : Type) [AddCommGroup A] (n : ℕ)
    (x : (gammaCat A n).delooping.obj fun _ => op ⦋0⦌) :
    levelwiseWeakEquivalences n (homObjectMap (barToNerve A n) x x) := fun k => by
  have h₀ : Subsingleton ((level (gammaCat A n).delooping 0).obj k) :=
    ⟨fun a b => Subsingleton.elim (α := Fin 0 → A) a b⟩
  have h₁ : Subsingleton ((level (deloop (Multiplicative A) n) 0).obj k) :=
    subsingleton_deloop_zero _ n k
  refine DeltaGenerated.weakHomotopyEquivalences_of_bijective _
    (eq_of_joined_homObject _ _ _ k h₁ fun a b => eq_of_joined_disc a b) ?_
  exact (Function.Bijective.of_comp_iff' (bijective_homSpace_edge _ _ _ k h₁) _).1
    ((bijective_barSimplex 1).comp (bijective_homSpace_edge _ x x k h₀))

/-- Example: discrete abelian groups `A_0, …, A_n` and homomorphisms `A_i → A_{i+1}` give a
symmetric monoidal structure on the sequence of their deloopings. -/
def groupStructure : (monoidSeq (fun i => Multiplicative (A i))
    fun i => (φ i).toMultiplicative).SymmetricStructure where
  category i := gammaCat (A i) (n + 1)
  functor i := gammaMap (φ i) (n + 1)
  resolution :=
    { deloop := fun i => (gammaCat (A i) (n + 1)).delooping
      base := fun i : Fin 0 => i.elim0
      map := fun i => mapDelooping (gammaMap (φ i) (n + 1)) }
  toDelooping _ := 𝟙 _
  toDelooping_mem _ _ := DeltaGeneratedQuillen.p1_weq_iso _ (inferInstanceAs (IsIso (𝟙 _)))
  toDelooping_comm _ := (Category.comp_id _).trans (Category.id_comp _).symm
  toDeloop i := barToNerve (A i) (n + 1)
  toDeloop_base :=
    (subsingleton_deloop_zero (Multiplicative (A 0)) (n + 1) fun _ => op ⦋0⦌).elim _ _
  toDeloop_comm i := mapDelooping_barToNerve (φ i) (n + 1)
  toDeloop_mem i := homObjectMap_barToNerve_mem (A i) (n + 1) _

end Group

/-- A sequence of discrete groups carries a symmetric monoidal structure if and only if all the
groups are commutative. -/
theorem nonempty_symmetricStructure_iff {n : ℕ} (G : Fin (n + 1) → Type) [∀ i, Group (G i)]
    (φ : ∀ i : Fin n, G i.castSucc →* G i.succ) :
    Nonempty (monoidSeq G φ).SymmetricStructure ↔ ∀ i, ∀ a b : G i, a * b = b * a :=
  ⟨fun ⟨T⟩ => mul_comm_of_symmetricStructure T, fun h => by
    let _ (i : Fin (n + 1)) : CommGroup (G i) := { mul_comm := h i }
    exact ⟨groupStructure (fun i => Additive (G i)) fun i => (φ i).toAdditive⟩⟩

end SkeletalSequenceSanity

namespace SkeletalSequenceSanity.Prep

open SSet

section Const

/-- The discrete simplicial set on a type: constant, every face and degeneracy the identity. -/
abbrev K (S : Type) : SSet.{0} := (Functor.const SimplexCategoryᵒᵖ).obj S

variable {S T : Type}

/-- A map into a discrete simplicial set takes the value of any vertex of a simplex. -/
theorem app_eq_vertex {X : SSet.{0}} (f : X ⟶ K S) {m : ℕ} (x : X _⦋m⦌) (a : Fin (m + 1)) :
    f.app _ x = f.app _ (X.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ a).op x) :=
  (NatTrans.naturality_apply f _ x).symm

/-- A map out of a standard simplex into a discrete simplicial set is constant. -/
theorem stdSimplex_app_eq {N : ℕ} (τ : Δ[N] ⟶ K T) (m : SimplexCategoryᵒᵖ) (y : Δ[N].obj m) :
    τ.app m y = yonedaEquiv τ := by
  conv_lhs => rw [← yonedaEquiv.symm_apply_apply τ]
  rfl

theorem horn_map_const {n : ℕ} {i : Fin (n + 3)} {m : ℕ} (x : Λ[n + 2, i] _⦋m⦌)
    (a : Fin (m + 1)) :
    Λ[n + 2, i].toSSet.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ a).op x =
      horn.const n i (x.1 a) (op ⦋0⦌) :=
  Subtype.ext (SSet.stdSimplex.ext _ _ fun _ => rfl)

/-- All vertices of a horn `Λ[n+2, i]` take the same value in a discrete simplicial set: vertex
`j` is joined to vertex `i` by an edge of the horn. -/
theorem horn_vertex_eq {n : ℕ} {i : Fin (n + 3)} (f : (Λ[n + 2, i] : SSet.{0}) ⟶ K S)
    (j : Fin (n + 3)) :
    f.app _ (horn.const n i j (op ⦋0⦌)) = f.app _ (horn.const n i i (op ⦋0⦌)) := by
  have key : ∀ (a b : Fin (n + 3)) (hab : a ≤ b) (H : Finset.card {i, a, b} ≤ n + 2),
      f.app _ (horn.const n i a (op ⦋0⦌)) = f.app _ (horn.const n i b (op ⦋0⦌)) :=
    fun a b hab H => by
      have h0 := app_eq_vertex f (horn.edge (n + 2) i a b hab H) 0
      have h1 := app_eq_vertex f (horn.edge (n + 2) i a b hab H) 1
      rw [horn_map_const] at h0 h1
      exact h0.symm.trans h1
  have c1 : Finset.card {i, j, i} ≤ n + 2 := by
    rw [show ({i, j, i} : Finset (Fin (n + 3))) = {i, j} by ext; simp; tauto]
    exact Finset.card_le_two.trans (by omega)
  have c2 : Finset.card {i, i, j} ≤ n + 2 := by
    rw [Finset.insert_eq_of_mem (Finset.mem_insert_self _ _)]
    exact Finset.card_le_two.trans (by omega)
  rcases lt_trichotomy j i with h | rfl | h
  · exact key j i h.le c1
  · rfl
  · exact (key i j h.le c2).symm

/-- A horn in a discrete simplicial set is the restriction of the constant simplex at the value
of its vertex `i`. -/
theorem horn_eq_const {n : ℕ} {i : Fin (n + 3)} (f : (Λ[n + 2, i] : SSet.{0}) ⟶ K S) :
    Λ[n + 2, i].ι ≫ SSet.const (f.app _ (horn.const n i i (op ⦋0⦌))) = f := by
  ext m x
  induction m using Opposite.rec with | op m =>
  induction m using SimplexCategory.rec with | _ m =>
  refine (Eq.trans ?_ (app_eq_vertex f x 0).symm)
  rw [horn_map_const, horn_vertex_eq f (x.1 0)]
  rfl

/-- A map of discrete simplicial sets has the same component in every degree. -/
theorem app_K (p : K S ⟶ K T) (m : SimplexCategoryᵒᵖ) (x : S) :
    p.app m x = p.app (op ⦋0⦌) x :=
  (NatTrans.naturality_apply p (SimplexCategory.const ⦋0⦌ m.unop 0).op x).symm

/-- Every horn lifting problem against a map of discrete simplicial sets has a solution: the
constant simplex at the value of the horn. -/
theorem hasLift {n : ℕ} {i : Fin (n + 3)} (p : K S ⟶ K T) {f : (Λ[n + 2, i] : SSet.{0}) ⟶ K S}
    {τ : Δ[n + 2] ⟶ K T} (sq : CommSq f Λ[n + 2, i].ι p τ) : sq.HasLift :=
  ⟨⟨{ l := SSet.const (f.app _ (horn.const n i i (op ⦋0⦌)))
      fac_left := horn_eq_const f
      fac_right := by
        ext m y
        have hw := congrArg (fun g => g.app _ (horn.const n i i (op ⦋0⦌))) sq.w
        refine (app_K p m _).trans (hw.trans ?_)
        exact (stdSimplex_app_eq τ (op ⦋0⦌)
          (Λ[n + 2, i].ι.app _ (horn.const n i i (op ⦋0⦌)))).trans
          (stdSimplex_app_eq τ m y).symm }⟩⟩

scoped instance quasicategory_K : Quasicategory (K S) :=
  ⟨fun _ _ f _ _ => ⟨_, (horn_eq_const f).symm⟩⟩

theorem innerFibrations_K (p : K S ⟶ K T) : innerFibrations p := by
  rintro _ _ _ ⟨i, -, -⟩
  exact ⟨fun sq => hasLift p sq⟩

/-- Every edge is coCartesian for a map of discrete simplicial sets. -/
theorem isCocartesianEdge_K (p : K S ⟶ K T) (e : K S _⦋1⦌) : IsCocartesianEdge p e :=
  fun _ _ _ _ sq => hasLift p sq

theorem isCocartesianFibration_K (p : K S ⟶ K T) : IsCocartesianFibration p :=
  ⟨innerFibrations_K p, fun x _ h =>
    ⟨x, rfl, (app_K p (op ⦋1⦌) x).trans h.symm, isCocartesianEdge_K p x⟩⟩

end Const

section Duals

/-- The tensor product `μ(a, b) = a + b` of the discrete simplicial set of an abelian group. -/
def Kadd (A : Type) [AddCommGroup A] : K A ⊗ K A ⟶ K A where
  app _ := TypeCat.ofHom fun p : A × A => p.1 + p.2

variable (A : Type)

/-- The homotopy category `h(K A)`. -/
abbrev hK := ((truncation 2).obj (K A)).HomotopyCategory

variable {A}

/-- The vertex `a ∈ A` of an object of `h(K A)`. -/
def val (X : hK A) : A := X.as.as

theorem hK_ext {X Y : hK A} (h : val X = val Y) : X = Y :=
  Truncated.HomotopyCategory.ext h

/-- Morphisms of `h(K A)` are identities: the only edges of `K A` are degenerate. -/
def idProp : MorphismProperty (hK A) := fun X Y f => ∃ h : X = Y, f = eqToHom h

scoped instance isMultiplicative_idProp : (idProp (A := A)).IsMultiplicative where
  id_mem X := ⟨rfl, rfl⟩
  comp_mem f g := by
    rintro ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
    exact ⟨rfl, by simp⟩

theorem idProp_eq_top : idProp (A := A) = ⊤ :=
  Truncated.HomotopyCategory.morphismProperty_eq_top fun {x y} e => by
    obtain rfl : x = y := e.src_eq.symm.trans e.tgt_eq
    obtain rfl : e = .id x := by cases e; subst_vars; rfl
    exact ⟨rfl, by simp⟩

theorem eq_of_hom {X Y : hK A} (f : X ⟶ Y) : X = Y :=
  (show idProp f from idProp_eq_top.symm ▸ trivial).1

scoped instance subsingleton_hom_hK (X Y : hK A) : Subsingleton (X ⟶ Y) :=
  ⟨fun f g => by
    obtain ⟨rfl, rfl⟩ := (show idProp f from idProp_eq_top.symm ▸ trivial)
    obtain ⟨_, rfl⟩ := (show idProp g from idProp_eq_top.symm ▸ trivial)
    rfl⟩

variable [AddCommGroup A]

/-- The monoidal structure of `h(K A)`: `a ⊗ b = a + b`, unit `0`, a thin discrete category. -/
scoped instance hKMonoidal : MonoidalCategory (hK A) where
  tensorObj X Y := Truncated.HomotopyCategory.mk (val X + val Y : A)
  whiskerLeft X _ _ f := eqToHom (by rw [eq_of_hom f])
  whiskerRight f Y := eqToHom (by rw [eq_of_hom f])
  tensorHom f g := eqToHom (by rw [eq_of_hom f, eq_of_hom g])
  tensorUnit := Truncated.HomotopyCategory.mk (0 : A)
  associator X Y Z := eqToIso (hK_ext (add_assoc (val X) (val Y) (val Z)))
  leftUnitor X := eqToIso (hK_ext (zero_add (val X)))
  rightUnitor X := eqToIso (hK_ext (add_zero (val X)))
  tensorHom_def _ _ := Subsingleton.elim _ _
  id_tensorHom_id _ _ := Subsingleton.elim _ _
  tensorHom_comp_tensorHom _ _ _ _ := Subsingleton.elim _ _
  whiskerLeft_id _ _ := Subsingleton.elim _ _
  id_whiskerRight _ _ := Subsingleton.elim _ _
  associator_naturality _ _ _ := Subsingleton.elim _ _
  leftUnitor_naturality _ := Subsingleton.elim _ _
  rightUnitor_naturality _ := Subsingleton.elim _ _
  pentagon _ _ _ _ := Subsingleton.elim _ _
  triangle _ _ := Subsingleton.elim _ _

end Duals

section Chain

open CartesianMonoidalCategory

variable {A B : Type} [AddCommGroup A] [AddCommGroup B]

/-- The map of discrete simplicial sets of a homomorphism. -/
def Khom (φ : A →+ B) : K A ⟶ K B where
  app _ := TypeCat.ofHom φ

theorem Kadd_Khom (φ : A →+ B) : Kadd A ≫ Khom φ = (Khom φ ⊗ₘ Khom φ) ≫ Kadd B := by
  ext m p
  exact map_add φ (show A from p.1) (show A from p.2)

/-- The discrete quasicategory of a type. -/
abbrev qK (S : Type) : QCat.{0} := ⟨K S, inferInstance⟩

/-- `d₂ : ℤ → ℤ/2`, reduction mod 2. -/
abbrev d₂ : ℤ →+ ZMod 2 := Int.castAddHom (ZMod 2)

/-- The cycles `Z₂ = ker d₂ = 2ℤ`. -/
abbrev Z₂ : AddSubgroup ℤ := d₂.ker

/-- `d₃ : ℤ → Z₂`, multiplication by 2. -/
def d₃ : ℤ →+ Z₂ :=
  (AddMonoidHom.mulLeft (2 : ℤ)).codRestrict Z₂ fun x => by
    rw [AddMonoidHom.mem_ker]
    show (((2 * x : ℤ)) : ZMod 2) = 0
    push_cast
    rw [show (2 : ZMod 2) = 0 from rfl, zero_mul]

theorem isPullback_Z₂ :
    IsPullback (Khom Z₂.subtype) (toUnit (K Z₂)) (Khom d₂) (SSet.const (0 : ZMod 2)) := by
  refine IsPullback.of_forall_isPullback_app fun m => ?_
  refine (Limits.Types.isPullback_iff _ _ _ _).2
    ⟨?_, fun x y h => Subtype.ext h.1, fun x _ hx => ?_⟩
  · ext x
    exact x.2
  · exact ⟨⟨x, (AddMonoidHom.mem_ker).2 hx⟩, rfl, rfl⟩

/-- Maps into the discrete point are equal. -/
theorem K_punit_ext {X : SSet.{0}} (f g : X ⟶ K PUnit) : f = g := by
  ext m x
  rfl

theorem isPullback_Z₁ :
    IsPullback (𝟙 (K (ZMod 2))) (toUnit (K (ZMod 2))) (Khom (0 : ZMod 2 →+ PUnit))
      (SSet.const PUnit.unit) := by
  have : IsIso (SSet.const (X := 𝟙_ SSet) (Y := K PUnit) PUnit.unit) :=
    ⟨⟨toUnit _, toUnit_unique _ _, K_punit_ext _ _⟩⟩
  exact IsPullback.of_horiz_isIso ⟨K_punit_ext _ _⟩

/-- `Z₀ ≃ ∗`. -/
theorem trivialFibration_punit : trivialFibrations (toUnit (K PUnit)) := by
  intro _ _ i _
  exact ⟨fun {f} {g} sq => ⟨⟨{
    l := SSet.const PUnit.unit
    fac_left := K_punit_ext _ _
    fac_right := toUnit_unique _ _ }⟩⟩⟩

/-- The categorical chain complex of `ℤ --2--> ℤ --mod 2--> ℤ/2`: `C₁ = ℤ/2 → Z₀ = ∗`,
`C₂ = ℤ → Z₁ = ℤ/2`, `C₃ = ℤ → Z₂ = 2ℤ`, as discrete quasicategories. -/
def chain : CategoricalChainComplex.{0} 3 where
  total
    | 0 => qK (ZMod 2)
    | 1 => qK ℤ
    | 2 => qK ℤ
  base
    | 0 => qK PUnit
    | 1 => qK (ZMod 2)
    | 2 => qK Z₂
  proj
    | 0 => Khom 0
    | 1 => Khom d₂
    | 2 => Khom d₃
  isCocartesianFibration
    | 0 => isCocartesianFibration_K _
    | 1 => isCocartesianFibration_K _
    | 2 => isCocartesianFibration_K _
  base_zero _ := trivialFibration_punit
  unit
    | 0 => PUnit.unit
    | 1 => (0 : ZMod 2)
    | 2 => (0 : Z₂)
  fiberInclusion
    | 0, _ => 𝟙 _
    | 1, _ => Khom Z₂.subtype
    | _ + 2, h => absurd h (by omega)
  isFiber
    | 0, _ => isPullback_Z₁
    | 1, _ => isPullback_Z₂
    | _ + 2, h => absurd h (by omega)

end Chain

/-- Duals in `(K A, +)`: `a^∨ = -a`, evaluation and coevaluation the identity edges of `0`, with
`h(K A)` the discrete monoidal category of `A`.
Catalogue: qt-def-weak-categorical-chain-complex. -/
def dualData {A : Type} [AddCommGroup A] : DualizabilityData (K A) (Kadd A) where
  unit := (0 : A)
  dual a := -(show A from a)
  ev _ := (0 : A)
  ev_src a := (neg_add_cancel (show A from a)).symm
  ev_tgt _ := rfl
  coev _ := (0 : A)
  coev_src _ := rfl
  coev_tgt a := (add_neg_cancel (show A from a)).symm
  contract a _ c := -(show A from a) + (show A from c)
  contract_src a b c := by
    show -(show A from a) + (show A from c) =
      -(show A from a) + (show A from b) + (-(show A from b) + (show A from c))
    abel
  contract_tgt _ _ _ := rfl
  monoidal := inferInstance
  tensorObj_mk _ _ := rfl
  tensorHom_edgeHoHom _ _ := Subsingleton.elim _ _
  tensorUnit_eq := rfl
  exactPairing a :=
    { coevaluation' := eqToHom (hK_ext (add_neg_cancel (show A from a)).symm)
      evaluation' := eqToHom (hK_ext (neg_add_cancel (show A from a)))
      coevaluation_evaluation' := Subsingleton.elim _ _
      evaluation_coevaluation' := Subsingleton.elim _ _ }
  coevaluation_eq _ := Subsingleton.elim _ _
  evaluation_eq _ := Subsingleton.elim _ _

end SkeletalSequenceSanity.Prep

namespace CategoryTheory

open SkeletalSequenceSanity

/-- Inhabitant of `PointedDeloopingSequence`: the deloopings `Bℤ → Bℤ` of multiplication by 2 (two
stages, a non-trivial map), pointed at the object of `Bℤ`.
Catalogue: qt-def-skeletal-sequence. -/
def pointedSeq_prepWitness : PointedDeloopingSequence.{0} 1 :=
  monoidSeq (fun _ => Multiplicative ℤ) fun _ => (AddMonoidHom.mulLeft (2 : ℤ)).toMultiplicative

/-- Inhabitant of `SymmetricStructure`: multiplication by 2 as a map of discrete symmetric monoidal
(∞,2)-categories (special Γ-objects `⟨l⟩ ↦ ℤ^l`), over the deloopings `Bℤ → Bℤ`.
Catalogue: qt-def-skeletal-sequence. -/
def symmetricStructure_prepWitness : pointedSeq_prepWitness.SymmetricStructure :=
  groupStructure (fun _ => ℤ) fun _ => AddMonoidHom.mulLeft (2 : ℤ)

/-- Inhabitant of `SkeletalSequenceData`: the sequence `ℤ → ℤ` (multiplication by 2) of discrete
symmetric monoidal (∞,2)-categories, over the deloopings `Bℤ → Bℤ`.
Catalogue: qt-def-skeletal-sequence. -/
def skeletalSeq_prepWitness : SkeletalSequenceData.{0} 1 where
  toPointedDeloopingSequence := pointedSeq_prepWitness
  symmetric := symmetricStructure_prepWitness

/-- In the sequence `ℤ → ℤ`, `B_1` is the symmetric monoidal (∞,2)-category `ℤ`. Catches a
definition in which the symmetric monoidal structure of the `B_k` is optional.
Catalogue: qt-def-skeletal-sequence. -/
theorem skeletalSeq_prepWitness_category_zero :
    skeletalSeq_prepWitness.symmetric.category 0 = ComplementaryLemmas.DiscreteGroup.gammaCat ℤ 2 :=
  rfl

end CategoryTheory

namespace SSet

/-- Inhabitant of `DualizabilityData`: the discrete symmetric monoidal quasicategory `(ℤ, +)`,
every object `a` dualizable with dual `-a` (not a point: `ℤ` has infinitely many objects).
Catalogue: qt-def-weak-categorical-chain-complex. -/
def dualizabilityData_prepWitness :
    DualizabilityData (SkeletalSequenceSanity.Prep.K ℤ) (SkeletalSequenceSanity.Prep.Kadd ℤ) :=
  SkeletalSequenceSanity.Prep.dualData

end SSet
