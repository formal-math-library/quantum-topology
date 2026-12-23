/-
Homotopy fixed points of the trivial group on the framed field theories.
-/
import Canon.HigherCat.SingularCompHom
import Canon.Lemmas.Bordism.Higher.FrameRestriction
import Canon.Lemmas.HigherCat.Discrete
import Canon.Lemmas.HigherCat.EquivariantHomotopy
import Canon.Lemmas.Topology.PrincipalBundle
import Canon.Topology.ClassifyingReduction

/-!
# Homotopy fixed points of the trivial group

The trivial group acts trivially on the framed field theories, so every framed field theory
is a homotopy fixed point, through the constant map at it from the universal space, and a
homotopy fixed point is the constant map at its underlying framed field theory. With the
point, the trivial bundle and its standard frame, the restriction of a framed field theory
along the frames is the constant map at it.

A target whose spaces are all the discrete space on the two truth values has two constant
framed field theories, and they lie in two path components. The point, as a symmetric
monoidal `n`-category, has the framed field theory that sends every bordism to its only cell.
-/

noncomputable section

namespace HigherBord

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat

variable {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}

/-- For the trivial group, the point with the trivial bundle with fibre `ℝⁿ` and its standard
frame is a classifying pair. -/
theorem isClassifyingReduction_standardFrame (n : ℕ) :
    Bundle.IsClassifyingReduction (1 : PUnit.{1} →* Matrix.orthogonalGroup (Fin n) ℝ)
      (fun _ : PUnit.{1} => PUnit.unit.{1}) (fun _ : PUnit.{1} => standardFrame n) := by
  refine ⟨?_, ⟨⟨PUnit.unit⟩, fun k p => ?_⟩, continuous_const, fun _ => rfl, fun g p => ?_⟩
  · exact IsPrincipalBundle.of_homeomorph (Homeomorph.punitProd PUnit).symm
      (fun _ _ => Subsingleton.elim _ _)
  · have : Subsingleton (GenLoop (Fin k) PUnit.{1} p) :=
      ⟨fun f g => GenLoop.ext f g (fun _ => Subsingleton.elim _ _)⟩
    exact inferInstanceAs (Subsingleton (Quotient (GenLoop.Homotopic.setoid (Fin k) p)))
  · rw [MonoidHom.one_apply]
    exact (one_smul _ _).symm

/-- The simplicial group of the trivial group has one simplex in each dimension. -/
theorem subsingleton_extSing_punit (c : SimplexCategoryᵒᵖ) :
    Subsingleton ((ContinuousMap.yonedaPresheaf extSimplexTop PUnit).obj c) :=
  ⟨fun _ _ => ContinuousMap.ext fun _ => Subsingleton.elim _ _⟩

/-- The trivial group acts trivially on the framed field theories. -/
theorem PBordFrGamma.smulApp_punit (n : ℕ) (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} n)
    (c : SimplexCategoryᵒᵖ) (g : (ContinuousMap.yonedaPresheaf extSimplexTop PUnit).obj c)
    (y : ((symmMonoidalFun (PBordFrGamma n n) A).core).obj c) :
    let _ := PBordFrGamma.symmMonoidalFunModObj.compHom n A (1 : PUnit →ₜ* _)
    smulApp (ContinuousMap.yonedaPresheaf extSimplexTop PUnit) _ g y = y := by
  let _ := PBordFrGamma.symmMonoidalFunModObj.compHom n A (1 : PUnit →ₜ* _)
  have hg : g = oneApp (ContinuousMap.yonedaPresheaf extSimplexTop PUnit) c :=
    (subsingleton_extSing_punit c).elim _ _
  rw [hg]
  exact oneApp_smulApp _ _ y

/-- For the trivial group every framed field theory `y` is a homotopy fixed point: the
constant map at `y` from the universal space. -/
noncomputable def PBordFrGamma.trivialFixedPoint
    (y : (symmMonoidalFun (PBordFrGamma n n) A).core _⦋0⦌) :
    let _ := PBordFrGamma.symmMonoidalFunModObj.compHom n A (1 : PUnit →ₜ* _)
    (homotopyFixedPoints (ContinuousMap.yonedaPresheaf extSimplexTop PUnit)
      (symmMonoidalFun (PBordFrGamma n n) A).core) _⦋0⦌ :=
  let _ := PBordFrGamma.symmMonoidalFunModObj.compHom n A (1 : PUnit →ₜ* _)
  ⟨(ihomConstMap _ _).app (op ⦋0⦌) y,
    ihomConstMap_mem_equivariantHom _ (PBordFrGamma.smulApp_punit n A) y⟩

/-- The framed field theory underlying the homotopy fixed point of the trivial group that a
framed field theory `y` is, is `y`. -/
theorem PBordFrGamma.forget_trivialFixedPoint
    (y : (symmMonoidalFun (PBordFrGamma n n) A).core _⦋0⦌) :
    let _ := PBordFrGamma.symmMonoidalFunModObj.compHom n A (1 : PUnit →ₜ* _)
    (homotopyFixedPoints.forget _ _).app (op ⦋0⦌) (PBordFrGamma.trivialFixedPoint y) = y := by
  let _ := PBordFrGamma.symmMonoidalFunModObj.compHom n A (1 : PUnit →ₜ* _)
  refine (homotopyFixedPoints.forget_app_of_eq_const _ _ y (op ⦋0⦌) _
    (ihomConstMap_app_vertex _ _ y)).trans ?_
  have e0 : ⦋0⦌.const ⦋0⦌ 0 = 𝟙 _ := Subsingleton.elim _ _
  rw [e0, op_id, Functor.map_id_apply]

/-- With the point, the trivial bundle and its standard frame, the restriction of a framed
field theory `Z` along the frames, seen from the product of the point with any simplicial
set, is the constant map at `Z`. -/
theorem PBordStrGamma.fst_restrictFrames_standardFrame (W : SSet.{0})
    (Z : (symmMonoidalFun (PBordFrGamma n n) A).Obj)
    (hc : Continuous fun _ : PUnit => standardFrame n) :
    fst (ContinuousMap.yonedaPresheaf extSimplexTop PUnit) W ≫
        extSing.map ⟨fun _ : PUnit => standardFrame n, hc⟩ ≫
          PBordStrGamma.restrictFrames
            (E := Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) Z = SSet.const Z := by
  refine NatTrans.ext (funext fun c => ?_)
  ext w
  have hn := congrArg (fun f => f (ContinuousMap.const _ (standardFrame n)))
    ((PBordStrGamma.restrictFrames
      (E := Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) Z).naturality
        (c.unop.const ⦋0⦌ 0).op)
  refine Eq.trans ?_ (hn.trans ?_)
  · rfl
  · exact congrArg
      (fun z => ((symmMonoidalFun (PBordFrGamma n n) A).core).map (c.unop.const ⦋0⦌ 0).op z)
      (PBordStrGamma.restrictFrames_app_standardFrame Z)

/-- A homotopy fixed point `h` of the trivial group, seen from the product of the point with
the universal space, is the constant map at its underlying framed field theory. -/
theorem PBordFrGamma.snd_comp_fixedPoint_punit
    (h : letI := PBordFrGamma.symmMonoidalFunModObj.compHom n A (1 : PUnit →ₜ* _)
      (homotopyFixedPoints (ContinuousMap.yonedaPresheaf extSimplexTop PUnit)
        (symmMonoidalFun (PBordFrGamma n n) A).core) _⦋0⦌) :
    let _ := PBordFrGamma.symmMonoidalFunModObj.compHom n A (1 : PUnit →ₜ* _)
    (Functor.HomObj.ofNatTrans (snd (ContinuousMap.yonedaPresheaf extSimplexTop PUnit)
        (homotopyFixedPoints.universalSpace
          (ContinuousMap.yonedaPresheaf extSimplexTop PUnit)))).comp h.1 =
      Functor.HomObj.ofNatTrans (SSet.const ((homotopyFixedPoints.forget _ _).app (op ⦋0⦌) h)) := by
  let _ := PBordFrGamma.symmMonoidalFunModObj.compHom n A (1 : PUnit →ₜ* _)
  refine Functor.HomObj.ext (funext fun c => funext fun b => ?_)
  ext w
  have hb : b = (c.unop.const ⦋0⦌ 0).op :=
    Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _)
  subst hb
  have hw : w.2 = (homotopyFixedPoints.universalSpace
      (ContinuousMap.yonedaPresheaf extSimplexTop PUnit)).map (c.unop.const ⦋0⦌ 0).op
      (fun _ => oneApp (ContinuousMap.yonedaPresheaf extSimplexTop PUnit) _) :=
    funext fun _ => (subsingleton_extSing_punit c).elim _ _
  refine (congrArg (h.1.app c (c.unop.const ⦋0⦌ 0).op) hw).trans
    ((ihom_app_map_id h.1 (c.unop.const ⦋0⦌ 0).op _).trans ?_)
  exact congrArg
    (fun z => ((symmMonoidalFun (PBordFrGamma n n) A).core).map (c.unop.const ⦋0⦌ 0).op z)
    (homotopyFixedPoints.forget_app_apply _ _ (op ⦋0⦌) h).symm

/-! ### A target with two framed field theories -/

/-- A target with two framed field theories: all its spaces are the discrete space on the
two truth values. -/
abbrev boolTarget (n : ℕ) : SegalGamma ⥤ NUpleSimplicialSpace.{0} n :=
  (Functor.const _).obj ((Functor.const _).obj (discrete.obj Bool))

/-- The constant framed field theory with values in `boolTarget`: every bordism has the
value `b`. -/
def PBordFrGamma.constTheory (n : ℕ) (b : Bool) :
    (symmMonoidalFun (PBordFrGamma n n) (boolTarget n)).Obj :=
  symmMonoidalFun.ofNatTrans
    { app := fun _ => { app := fun _ => SSet.const (Y := discrete.obj Bool) b } }

/-- The framed field theory with values in the point, the symmetric monoidal `n`-category
with one object and only identities: every bordism goes to the only cell. -/
def PBordFrGamma.trivialTheory (n : ℕ) :
    (symmMonoidalFun (PBordFrGamma n n)
      ((Functor.const SegalGamma).obj (NUpleSimplicialSpace.const n (Δ[0] : SSet.{0})))).Obj :=
  symmMonoidalFun.ofNatTrans
    { app := fun _ => { app := fun _ => SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) } }

/-- The two constant framed field theories lie in two path components. -/
theorem PBordFrGamma.π₀_mk_constTheory_injective (n : ℕ) {b b' : Bool}
    (e : SSet.π₀.mk (X := (symmMonoidalFun (PBordFrGamma n n) (boolTarget n)).core)
        (PBordFrGamma.constTheory n b) = SSet.π₀.mk (PBordFrGamma.constTheory n b')) :
    b = b' := by
  have h1 := congrArg
    (SSet.mapπ₀ (symmMonoidalFun.evalAt (boolTarget n) (op (zeroIndex n)) (PBordFrGamma.point n)))
    e
  exact congrArg (π₀DiscreteEquiv Bool)
    ((SSet.mapπ₀_mk _ _).symm.trans (h1.trans (SSet.mapπ₀_mk _ _)))

/-! ### The target with one point -/

/-- The standard simplex of dimension zero has one simplex in each dimension. -/
theorem subsingleton_stdSimplex_zero (q : SimplexCategoryᵒᵖ) :
    Subsingleton ((Δ[0] : SSet.{0}).obj q) :=
  ⟨fun _ _ => SSet.stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)⟩

/-- Homotopy coherent natural transformations to a diagram of simplicial sets with one simplex
in each dimension have one simplex in each dimension. -/
theorem subsingleton_coherentNat {D : Type} [SmallCategory D] (F G : D ⥤ SSet.{0})
    (hG : ∀ (d : D) (q : SimplexCategoryᵒᵖ), Subsingleton ((G.obj d).obj q))
    (c : SimplexCategoryᵒᵖ) : Subsingleton ((coherentNat F G).obj c) :=
  ⟨fun _ _ => Subtype.ext (funext fun _ => funext fun _ => NatTrans.ext (funext fun q =>
    ConcreteCategory.hom_ext _ _ fun _ => (hG _ q).elim _ _))⟩

/-- The space of symmetric monoidal functors to the point has one simplex in each
dimension. -/
theorem subsingleton_symmMonoidalFun_core_point (S : SegalGamma ⥤ NUpleSimplicialSpace.{0} n)
    (c : SimplexCategoryᵒᵖ) :
    Subsingleton (((symmMonoidalFun S ((Functor.const SegalGamma).obj
      (NUpleSimplicialSpace.const n (Δ[0] : SSet.{0})))).core).obj c) :=
  subsingleton_coherentNat _ _ (fun _ q => subsingleton_stdSimplex_zero q) c

/-- The field theory with values in the point on the bordisms with the structure of a vector
bundle: every bordism goes to the only cell. -/
def PBordStrGamma.trivialTheory {X : Type} [TopologicalSpace X]
    (E : X → Type) [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
    [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
    [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E] :
    (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n)
      ((Functor.const SegalGamma).obj (NUpleSimplicialSpace.const n (Δ[0] : SSet.{0})))).Obj :=
  symmMonoidalFun.ofNatTrans
    { app := fun _ => { app := fun _ => SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) } }

/-- The framed field theory with values in the point is a homotopy fixed point of every
group that acts through a homomorphism to the orthogonal group: the constant map at it from
the universal space. -/
noncomputable def PBordFrGamma.pointFixedPoint {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (χ : G →ₜ* Matrix.orthogonalGroup (Fin n) ℝ) :
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom n ((Functor.const SegalGamma).obj
      (NUpleSimplicialSpace.const n (Δ[0] : SSet.{0}))) χ
    (homotopyFixedPoints (ContinuousMap.yonedaPresheaf extSimplexTop G)
      (symmMonoidalFun (PBordFrGamma n n) ((Functor.const SegalGamma).obj
        (NUpleSimplicialSpace.const n (Δ[0] : SSet.{0})))).core) _⦋0⦌ :=
  letI := PBordFrGamma.symmMonoidalFunModObj.compHom n ((Functor.const SegalGamma).obj
    (NUpleSimplicialSpace.const n (Δ[0] : SSet.{0}))) χ
  ⟨(ihomConstMap _ _).app (op ⦋0⦌) (PBordFrGamma.trivialTheory n),
    fun c _ _ _ => (subsingleton_symmMonoidalFun_core_point _ c).elim _ _⟩

end HigherBord
