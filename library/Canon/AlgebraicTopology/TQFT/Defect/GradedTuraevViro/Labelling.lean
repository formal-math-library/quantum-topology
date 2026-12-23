import Canon.AlgebraicTopology.TQFT.Defect.GrayCategory
import Canon.CategoryTheory.Monoidal.Spherical.Semisimple
import Canon.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Canon.CategoryTheory.Monoidal.Fusion.TensorFunctor

open Set Topology CategoryTheory Manifold MonoidalCategory

noncomputable section
universe u v w

local notation "𝔼" n:max => EuclideanSpace ℝ (Fin n)
local notation "𝓑" n:max => ModelWithCorners.prod (𝓡 n) (𝓡∂ 1)

namespace CategoryTheory.PivotalCategory

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [LeftRigidCategory C] [PivotalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [IsSphericalFusion C k] (G : Type*) [Group G] (ι : Type*) [Finite ι]

structure SphericalFusionGrading where
  obj : ι → C
  injective : Function.Injective obj
  isScalarSimple (i : ι) : IsScalarSimple k (obj i)
  isSimpleRepresentatives : IsSimpleRepresentatives k (Set.range obj)
  simple (i : ι) : Simple (obj i)
  grading : FusionGrading G C

variable {k C G ι} in
def SphericalFusionGrading.deg (A : SphericalFusionGrading k C G ι) (i : ι) : G :=
  haveI := A.simple i
  A.grading.deg ⟨_root_.Quotient.mk (isIsomorphicSetoid C) (A.obj i),
    Simple.of_iso (_root_.Quotient.mk_out (s := isIsomorphicSetoid C) (A.obj i)).some⟩

end CategoryTheory.PivotalCategory

namespace DefectData₃

def groupWords (G : Type u) [Group G] : Set (Cycle (G × ℤˣ)) :=
  {c | c ≠ Cycle.nil ∧ ∃ l : List (G × ℤˣ), (l : Cycle (G × ℤˣ)) = c ∧
    (l.map fun a => a.1 ^ (a.2 : ℤ)).prod = 1}

def ofGroup (G : Type u) [Group G] : DefectData₃.{u} where
  D3 := PUnit
  D2 := G
  D1 := groupWords G
  source _ := ⟨⟩
  target _ := ⟨⟩
  fold d := .inr d.1
  fold_chain d c h := by
    cases h
    exact ⟨d.2.1, Cycle.chain_of_pairwise fun _ _ _ _ => Subsingleton.elim _ _⟩

end DefectData₃

def StratifiedModel.IsLinearlyFilledSphere (N : StratifiedModel (fun _ => PUnit.{1}) 3) : Prop :=
  ∃ S ∈ defectSpheres 1, ∃ ε : ℤˣ, N = .cone S () ε

namespace OrientedStratification

variable {L : ℕ → Type*} {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]

def unlabel (s : OrientedStratification L E M) : OrientedStratification (fun _ => PUnit.{1}) E M :=
  ⟨fun x => ⟨(s.label x).1, ⟨⟩⟩, s.orient⟩

def IsAllowed (I : ModelWithCorners ℝ E H) (s : OrientedStratification L E M) : Prop :=
  ∀ x ∈ I.interior M,
    ((s.label x).1 = 1 → s.unlabel.IsStratumwiseModelledAt
      {X | ∃ p ε, ∃ J ∈ unitIntervals, X = starCylinder p ε J} I univ x) ∧
    ((s.label x).1 = 0 → s.unlabel.IsStratumwiseModelledAt
      {N | N.IsLinearlyFilledSphere} I univ x)

def strataOfDim (s : OrientedStratification L E M) (j : ℕ) : Set (Set M) :=
  s.stratum '' {x | (s.label x).1 = j}

def Edge (s : OrientedStratification L E M) : Type _ := s.strataOfDim 1 × ℤˣ

def Edge.reverse {s : OrientedStratification L E M} (e : s.Edge) : s.Edge := (e.1, -e.2)

open scoped Classical in
structure GroupLabelling (I : ModelWithCorners ℝ E H) (s : OrientedStratification L E M)
    (G : Type*) [Group G] where
  label : s.strataOfDim 2 → G
  isCocycle (x : M) (w) : s.byStrata.IsFolding I x w → ∃ c, w = .inr c ∧
    c.map (fun a => (if h : a.1.2 ∈ s.strataOfDim 2 then label ⟨_, h⟩ else 1, a.2)) ∈
      DefectData₃.groupWords G

def GroupLabelling.Colouring {k C G ι : Type*} [Field k] [Category C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [LeftRigidCategory C] [PivotalCategory C] [MonoidalPreadditive C]
    [MonoidalLinear k C] [PivotalCategory.IsSphericalFusion C k] [Group G] [Finite ι]
    (A : PivotalCategory.SphericalFusionGrading k C G ι) {I : ModelWithCorners ℝ E H}
    {s : OrientedStratification L E M} (ℓ : s.GroupLabelling I G) : Type _ :=
  {c : s.strataOfDim 2 → ι // ∀ r, A.deg (c r) = ℓ.label r}

def Refines (s' s : OrientedStratification L E M) : Prop :=
  ∀ x, (s'.label x).1 ≤ (s.label x).1 ∧
    ((s'.label x).1 = (s.label x).1 → s'.label x = s.label x ∧ s'.orient x = s.orient x)

structure PathCrossings (I : ModelWithCorners ℝ E H) (o : ∀ _ : M, Orientation ℝ E (Fin 3))
    (s : OrientedStratification L E M) {x y : M} (γ : Path x y) where
  m : ℕ
  time : Fin m → ℝ
  sign : Fin m → ℤˣ
  strictMono : StrictMono time
  mem_Ioo (i : Fin m) : time i ∈ Ioo 0 1
  top (t : ℝ) : t ∈ Icc 0 1 → t ∉ range time → (s.label (γ.extend t)).1 = 3
  wall (i : Fin m) : (s.label (γ.extend (time i))).1 = 2 ∧ ∃ b : Module.Basis (Fin 3) ℝ E,
    b 0 = (show ℝ →L[ℝ] E from mfderiv 𝓘(ℝ, ℝ) I γ.extend (time i)) 1 ∧ ∃ c : ℝ, 0 < c ∧
      s.orient (γ.extend (time i)) = c • ExteriorAlgebra.ιMulti ℝ 2 (fun j => b j.succ) ∧
      (b.orientation = o (γ.extend (time i)) ↔ sign i = 1)

def PathCrossings.prod {I : ModelWithCorners ℝ E H} {o : ∀ _ : M, Orientation ℝ E (Fin 3)}
    {s : OrientedStratification L E M} {x y : M} {γ : Path x y} (c : PathCrossings I o s γ)
    {G : Type*} [Group G] (ℓ : s.GroupLabelling I G) : G :=
  (List.ofFn fun i => ℓ.label ⟨_, _, (c.wall i).1, rfl⟩ ^ (c.sign i : ℤ)).prod

structure GroupLabelling.InducedHom {I : ModelWithCorners ℝ E H}
    (o : ∀ _ : M, Orientation ℝ E (Fin 3)) {s : OrientedStratification L E M} {G : Type*}
    [Group G] (ℓ : s.GroupLabelling I G) (x : M) (hx : (s.label x).1 = 3) where
  toHom : FundamentalGroup.Concat M x →* G
  apply_mk (γ : Path x x) (c : PathCrossings I o s γ) : toHom (.mk γ) = c.prod ℓ

end OrientedStratification

structure StratifiedCobordism.Refinement {L : ℕ → Type u}
    {Y₀ Y₁ : StratifiedClosedManifold.{u, v} (fun j => L (j + 1)) 2}
    (W : StratifiedCobordism Y₀ Y₁) where
  strat : OrientedStratification L (𝔼 2 × 𝔼 1) W.toCobordism.W
  stratIn : OrientedStratification (fun j => L (j + 1)) (𝔼 2) Y₀.base
  stratOut : OrientedStratification (fun j => L (j + 1)) (𝔼 2) Y₁.base
  isStratified : strat.IsStratified (𝓑 2)
  isStratified_ends : stratIn.IsStratified (𝓡 2) ∧ stratOut.IsStratified (𝓡 2)
  isAllowed : strat.IsAllowed (𝓑 2)
  refines : strat.Refines W.strat
  refines_ends : stratIn.Refines Y₀.strat ∧ stratOut.Refines Y₁.strat
  collar_in : strat.IsCollar stratIn W.toCobordism.inclIn 1
  collar_out : strat.IsCollar stratOut W.toCobordism.inclOut (-1)
