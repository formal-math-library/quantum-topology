/-
Tests for `B`-manifolds.
-/
import Canon.AlgebraicTopology.FactorizationHomology.Conical
import Canon.Lemmas.Topology.Conical.NerveEdge
import Canon.Lemmas.Topology.Conical.LiftBsc
import Canon.Lemmas.Topology.Conical.ChartFamily
import Canon.Lemmas.Topology.Conical.GlobalChart
import Canon.Lemmas.Topology.Conical.OneStratumExamples
import Canon.Lemmas.InfinityCat.RightAnodyne
import Canon.Lemmas.StratifiedFactorization.DiskCover
import Canon.Lemmas.StratifiedFactorization.ForgetRightFibration
import Canon.Lemmas.Topology.Conical.IsotopyExtension.Assembly.EmbeddingSpace

/-!
# Tests for `B`-manifolds

* For every category of basics the objects of the category of manifolds are the manifolds with
  their lifts, and its morphisms respect the lifts.
* Every singular manifold has one structure for the category of all basics, so that these
  `B`-manifolds are the singular manifolds, in every degree and as a category.
* For the empty category of basics no basic has a structure; for the smooth basics the line has
  one and the stratified line none; for two copies of all basics the line has two.
* The basics over a singular manifold are those with an open embedding into it: the stratified
  line is none over the line, although a leg embeds the line in it.
* The `B`-manifolds on basics: the line for the smooth basics is one; two points and the empty
  space are none; each comes from an object of `B`, and every object of `B` gives one.
* The disks: the manifolds on basics, the empty space and two points are disks; the natural
  numbers, with infinitely many components, and the circle, covered by overlapping lines, are
  none.
* Forgetting the lift is a right fibration, so a manifold restricts along every open embedding,
  and the disks are the finite disjoint unions of objects of `B`.
* Isotopic embeddings are homotopic: the simplices see families of embeddings.
* The objects over `X` are the lifts to `B` of `Entr(X) → Bsc`; with two copies of all basics no
  morphism joins the two structures on the line.
-/

noncomputable section

namespace BManifoldSanity

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial SSet Topology
open Topology.ConicalLevel

/-- All basics. -/
def allBasics : CategoryOfBasics where
  carrier := bscNerve
  toBsc := 𝟙 _
  isRightFibration _ _ _ σ₀ τ h := ⟨τ, by simpa using h.symm, Category.comp_id _⟩

theorem forget_bijective (d : SimplexCategoryᵒᵖ) :
    Function.Bijective ((BManifold.forget allBasics).app d) := by
  constructor
  · rintro ⟨σ, g, hg⟩ ⟨τ, k, hk⟩ h
    obtain rfl : σ = τ := yonedaEquiv.injective h
    refine BManifold.lifts_ext rfl (heq_of_eq ?_)
    exact (Category.comp_id g).symm.trans (hg.trans (hk.symm.trans (Category.comp_id k)))
  · intro s
    exact ⟨⟨yonedaEquiv.symm s, BManifold.basicsOver.toBsc _, Category.comp_id _⟩,
      Equiv.apply_symm_apply _ _⟩

/-- With all basics allowed a `B`-manifold is a singular manifold and nothing more. -/
theorem existsUnique_allBasics (X : SnglrInfty) :
    ∃! M : BManifold allBasics, (BManifold.forget allBasics).app (op ⦋0⦌) M = snglrNerve.vertex X :=
  (forget_bijective (op ⦋0⦌)).existsUnique _

/-- The category of manifolds with all basics allowed is that of singular manifolds. -/
theorem category_allBasics :
    Nonempty (BManifold.category allBasics ≅ (nerve SnglrInfty : SSet.{1})) := by
  have (d : SimplexCategoryᵒᵖ) : IsIso ((BManifold.forget allBasics).app d) :=
    (CategoryTheory.isIso_iff_bijective _).2 (forget_bijective d)
  have hiso : IsIso (C := SSet.{1}) (BManifold.forget allBasics) := NatIso.isIso_of_isIso_app _
  have hfst := (IsPullback.of_hasPullback (CoherentNerve.ofNerve SnglrInfty :
    nerve SnglrInfty ⟶ snglrNerve) (BManifold.forget allBasics)).isIso_fst_of_isIso hiso
  exact ⟨@asIso _ _ _ _ _ hfst⟩

/-- No basics. -/
def noBasics : CategoryOfBasics where
  carrier := (⊥ : bscNerve.Subcomplex)
  toBsc := SSet.Subcomplex.ι _
  isRightFibration n i hi σ₀ _ _ := by
    exfalso
    have hw : SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌
        (Fin.last (n + 1))) ∈ (SSet.horn.{1} (n + 1) i).obj (op ⦋0⦌) := by
      rw [SSet.mem_horn_iff_notMem_range]
      refine ⟨0, hi.ne, ?_⟩
      rintro ⟨a, ha⟩
      exact (Fin.last_pos (n := n)).ne' ha
    exact (σ₀.app (op ⦋0⦌) ⟨_, hw⟩).2

/-- The vertex of a basic. -/
def basicVertex (U : BscInfty) : bscNerve _⦋0⦌ :=
  (CoherentNerve.ofNerve BscInfty).app (op ⦋0⦌) (ComposableArrows.mk₀ U)

theorem bscNerveι_basicVertex (U : BscInfty) :
    bscNerveι.app (op ⦋0⦌) (basicVertex U) = snglrNerve.vertex U.toSnglr := by
  refine EnrichedFunctor.ext _ (fun _ => rfl) fun i j => ?_
  ext d σ
  apply Subtype.ext
  funext z
  rfl

/-- A basic with an embedding in `X` is an object over `X`. -/
theorem exists_over (U : BscInfty) {X : SnglrInfty} (f : U.toSnglr ⟶ X)
    (σ : (Δ[0] : SSet.{1}) ⟶ snglrNerve) (hσ : yonedaEquiv σ = snglrNerve.vertex X) :
    ∃ s : (BManifold.basicsOver σ) _⦋0⦌,
      (BManifold.basicsOver.toBsc σ).app (op ⦋0⦌) s = basicVertex U := by
  obtain ⟨e, h₁, h₀⟩ := snglrNerve.exists_edge f
  refine ⟨⟨(yonedaEquiv.symm (basicVertex U), 𝟙 _, snd _ _ ≫ yonedaEquiv.symm e), ?_, ?_⟩,
    Equiv.apply_symm_apply _ _⟩
  · ext d x
    obtain ⟨x⟩ := x
    change snglrNerve.map _ e = bscNerveι.app d (bscNerve.map x.op (basicVertex U))
    rw [NatTrans.naturality_apply bscNerveι x.op (basicVertex U), bscNerveι_basicVertex, ← h₁]
    refine Eq.trans ?_ (Functor.map_comp_apply snglrNerve _ _ e)
    congr 3
    refine Quiver.Hom.unop_inj (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun a => ?_)))
    change (0 : Fin 2) = Fin.succAbove 1 (x.toOrderHom a)
    rw [Subsingleton.elim (α := Fin 1) (x.toOrderHom a) 0]
    rfl
  · ext d x
    obtain ⟨x⟩ := x
    rw [Category.id_comp, show σ = yonedaEquiv.symm (snglrNerve.vertex X) from
      yonedaEquiv.eq_symm_apply.2 hσ]
    change snglrNerve.map _ e = snglrNerve.map x.op (snglrNerve.vertex X)
    rw [← h₀]
    refine Eq.trans ?_ (Functor.map_comp_apply snglrNerve _ _ e)
    congr 3
    refine Quiver.Hom.unop_inj (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun a => ?_)))
    change (1 : Fin 2) = Fin.succAbove 0 (x.toOrderHom a)
    rw [Subsingleton.elim (α := Fin 1) (x.toOrderHom a) 0]
    rfl

/-- A basic over `X` embeds in `X`. -/
theorem nonempty_hom_of_over {X : SnglrInfty} (σ : (Δ[0] : SSet.{1}) ⟶ snglrNerve)
    (hσ : yonedaEquiv σ = snglrNerve.vertex X) (s : (BManifold.basicsOver σ) _⦋0⦌) :
    Nonempty (Quiver.Hom (V := SnglrInfty)
      (snglrNerve.space (bscNerveι.app (op ⦋0⦌)
        ((BManifold.basicsOver.toBsc σ).app (op ⦋0⦌) s))) X.space) := by
  obtain ⟨⟨b, a, H⟩, h0, h1⟩ := s
  let u : (Δ[0] : SSet.{1}) _⦋0⦌ := SSet.stdSimplex.objEquiv.symm (𝟙 _)
  let z : (Δ[0] : SSet.{1}) _⦋1⦌ := SSet.stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0)
  let e : snglrNerve _⦋1⦌ := H.app (op ⦋1⦌) (z, SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
  obtain ⟨f⟩ := snglrNerve.nonempty_hom e
    (v := SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (w := SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (Fin.zero_le _)
  have h₀ : snglrNerve.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op e =
      bscNerveι.app (op ⦋0⦌) (b.app (op ⦋0⦌) u) := by
    refine Eq.trans ?_ (ConcreteCategory.congr_hom (congr_app h0 (op ⦋0⦌)) u)
    refine (NatTrans.naturality_apply H _ _).symm.trans (congrArg (H.app _) ?_)
    exact Prod.ext (SSet.stdSimplex.objEquiv.injective (by ext i; simp))
      (SSet.stdSimplex.objEquiv.injective (by ext i; fin_cases i; rfl))
  have h₁ : snglrNerve.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op e = snglrNerve.vertex X := by
    refine Eq.trans ?_ ((ConcreteCategory.congr_hom (congr_app h1 (op ⦋0⦌)) u).trans ?_)
    · refine (NatTrans.naturality_apply H _ _).symm.trans (congrArg (H.app _) ?_)
      exact Prod.ext (SSet.stdSimplex.objEquiv.injective (by ext i; simp))
        (SSet.stdSimplex.objEquiv.injective (by ext i; fin_cases i; rfl))
    · rw [← hσ]
      exact congrArg (σ.app (op ⦋0⦌)) (SSet.stdSimplex.objEquiv.injective (by ext i; simp))
  rw [h₀, h₁] at f
  exact ⟨f⟩

/-- A manifold with a structure for no basics is no basic. -/
theorem not_isBasic_noBasics (M : BManifold noBasics) (U : BscInfty) :
    (BManifold.forget noBasics).app (op ⦋0⦌) M ≠ snglrNerve.vertex U.toSnglr := by
  intro h
  obtain ⟨σ, g, hg⟩ := M
  obtain ⟨s, -⟩ := exists_over U (𝟙 U.toSnglr) σ h
  exact (g.app (op ⦋0⦌) s).2

/-- The line. -/
def line : BscInfty :=
  ⟨Conical.euclidean 1,
    let ⟨φ, hφ, _, _, h⟩ := Conical.exists_chart_euclidean 1; ⟨φ, hφ, h⟩⟩

/-- The line stratified at a point. -/
def stratifiedLine : BscInfty :=
  ⟨Conical.coneFiniteSet Bool,
    let ⟨φ, hφ, _, _, h⟩ := Conical.exists_chart_coneFiniteSet Bool; ⟨φ, hφ, h⟩⟩

/-- The line is a basic over itself and the stratified line is not. -/
theorem over_line (σ : (Δ[0] : SSet.{1}) ⟶ snglrNerve)
    (hσ : yonedaEquiv σ = snglrNerve.vertex line.toSnglr) :
    (∃ s, (BManifold.basicsOver.toBsc σ).app (op ⦋0⦌) s = basicVertex line) ∧
      ¬ ∃ s, (BManifold.basicsOver.toBsc σ).app (op ⦋0⦌) s = basicVertex stratifiedLine := by
  refine ⟨exists_over line (𝟙 _) σ hσ, fun ⟨s, hs⟩ => ?_⟩
  have h := nonempty_hom_of_over σ hσ s
  rw [hs, bscNerveι_basicVertex] at h
  obtain ⟨f⟩ := h
  have : Subsingleton (Fin (SimplexCategory.mk 0).len → ℝ) :=
    inferInstanceAs (Subsingleton (Fin 0 → ℝ))
  have h' := subsingleton_range_strat_of_isBasic stratifiedLine.2 f.2
    (by rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩; rfl)
    ⟨(OpenCone.apex : OpenCone Bool), rfl⟩ ⟨OpenCone.mk 1 true, rfl⟩
  change WithUpper.toUpper _ = (if (1 : NNReal) = 0 then _ else _) at h'
  rw [if_neg one_ne_zero] at h'
  simp at h'

/-- The smooth basics, those with one stratum, form a category of basics. -/
def smoothBasics : CategoryOfBasics where
  carrier := (InfinityCat.fullSubcomplex bscNerve
    {v | (Set.range (bscNerve.space v).toStratifiedSpace.strat).Subsingleton} : bscNerve.Subcomplex)
  toBsc := SSet.Subcomplex.ι _
  isRightFibration n i hi σ₀ τ h := by
    let A : bscNerve.Subcomplex := InfinityCat.fullSubcomplex bscNerve
      {v | (Set.range (bscNerve.space v).toStratifiedSpace.strat).Subsingleton}
    have hlast : SSet.yonedaEquiv τ ∈ A.obj (op ⦋n + 1⦌) := by
      intro v
      let w : ⦋0⦌ ⟶ ⦋n + 1⦌ := SimplexCategory.const _ _ (Fin.last (n + 1))
      obtain ⟨f, hf⟩ := bscNerve.nonempty_hom (SSet.yonedaEquiv τ) (v := v) (w := w)
        (Fin.le_last _)
      refine subsingleton_range_strat_of_isBasic ((bscNerve.map v.op (SSet.yonedaEquiv τ)).obj ⟨⟨0⟩⟩).2 hf ?_
      have hw : SSet.stdSimplex.objEquiv.symm w ∈ (SSet.horn (n + 1) i).obj (op ⦋0⦌) := by
        rw [SSet.mem_horn_iff_notMem_range]
        refine ⟨0, hi.ne, ?_⟩
        rintro ⟨a, ha⟩
        exact (Fin.last_pos (n := n)).ne' ha
      have hmem := (σ₀.app (op ⦋0⦌) ⟨_, hw⟩).2 (𝟙 _)
      rw [show bscNerve.map w.op (SSet.yonedaEquiv τ) = (σ₀.app (op ⦋0⦌) ⟨_, hw⟩).1 from ?_]
      · simpa using hmem
      rw [SSet.yonedaEquiv_naturality w τ]
      have h' := ConcreteCategory.congr_hom (congr_app h (op ⦋0⦌)) ⟨_, hw⟩
      exact (h'.trans rfl).symm
    refine ⟨SSet.Subcomplex.lift τ ?_, ?_, SSet.Subcomplex.lift_ι _ _⟩
    · rintro m _ ⟨x, rfl⟩
      intro v
      have := hlast (v ≫ SSet.stdSimplex.objEquiv x)
      rwa [show bscNerve.map v.op (τ.app m x) =
        bscNerve.map (v ≫ SSet.stdSimplex.objEquiv x).op (SSet.yonedaEquiv τ) from ?_]
      rw [← NatTrans.naturality_apply, SSet.yonedaEquiv_naturality]
      rfl
    · rw [← cancel_mono (SSet.Subcomplex.ι A), Category.assoc]
      exact (congrArg (_ ≫ ·) (SSet.Subcomplex.lift_ι _ _)).trans h.symm

/-- The line. -/
theorem subsingleton_line :
    (Set.range line.toSnglr.space.toStratifiedSpace.strat).Subsingleton := by
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  rfl

/-- The stratified line has two strata. -/
theorem not_subsingleton_stratifiedLine :
    ¬ (Set.range stratifiedLine.toSnglr.space.toStratifiedSpace.strat).Subsingleton := fun h => by
  have h' := h ⟨(OpenCone.apex : OpenCone Bool), rfl⟩ ⟨OpenCone.mk 1 true, rfl⟩
  change WithUpper.toUpper _ = (if (1 : NNReal) = 0 then _ else _) at h'
  rw [if_neg one_ne_zero] at h'
  simp at h'

/-- The line is a manifold for the smooth basics, as every basic over it is smooth, and the
stratified line is none. -/
theorem smoothBasics_manifolds :
    (∃ M : BManifold smoothBasics,
      (BManifold.forget smoothBasics).app (op ⦋0⦌) M = snglrNerve.vertex line.toSnglr) ∧
      ∀ M : BManifold smoothBasics,
        (BManifold.forget smoothBasics).app (op ⦋0⦌) M ≠
          snglrNerve.vertex stratifiedLine.toSnglr := by
  constructor
  · let σ : (Δ[0] : SSet.{1}) ⟶ snglrNerve := yonedaEquiv.symm (snglrNerve.vertex line.toSnglr)
    let A : bscNerve.Subcomplex := InfinityCat.fullSubcomplex bscNerve
      {v | (Set.range (bscNerve.space v).toStratifiedSpace.strat).Subsingleton}
    have hA : SSet.Subcomplex.range (BManifold.basicsOver.toBsc σ) ≤ A := by
      rintro m _ ⟨x, rfl⟩ v
      rw [← NatTrans.naturality_apply]
      obtain ⟨f⟩ := nonempty_hom_of_over σ (Equiv.apply_symm_apply _ _)
        ((BManifold.basicsOver σ).map v.op x)
      have : Subsingleton (Fin (SimplexCategory.mk 0).len → ℝ) :=
        inferInstanceAs (Subsingleton (Fin 0 → ℝ))
      exact subsingleton_range_strat_of_isBasic
        (((BManifold.basicsOver.toBsc σ).app (op ⦋0⦌)
          ((BManifold.basicsOver σ).map v.op x)).obj ⟨⟨0⟩⟩).2 f.2 subsingleton_line
    exact ⟨⟨σ, SSet.Subcomplex.lift _ hA, SSet.Subcomplex.lift_ι _ _⟩, Equiv.apply_symm_apply _ _⟩
  · rintro ⟨σ, g, hg⟩ h
    obtain ⟨s, hs⟩ := exists_over stratifiedLine (𝟙 _) σ h
    have hv : basicVertex stratifiedLine = (g.app (op ⦋0⦌) s).1 := by
      rw [← hs, ← hg]
      rfl
    have h' := (g.app (op ⦋0⦌) s).2 (𝟙 _)
    rw [← hv] at h'
    simp only [op_id, CategoryTheory.Functor.map_id] at h'
    exact not_subsingleton_stratifiedLine h'

/-- All basics, each in two copies. -/
def twoSheets : CategoryOfBasics where
  carrier :=
    { obj := fun d => bscNerve.obj d × Bool
      map := fun θ => ↾fun x => (bscNerve.map θ x.1, x.2) }
  toBsc := { app := fun _ => ↾Prod.fst }
  isRightFibration n i hi σ₀ τ h := by
    have hconst : ∀ (d : SimplexCategoryᵒᵖ) (x : (SSet.horn.{1} (n + 1) i : SSet.{1}).obj d)
        (u : ⦋0⦌ ⟶ d.unop), (σ₀.app d x).2 =
          (σ₀.app (op ⦋0⦌) ((SSet.horn.{1} (n + 1) i : SSet.{1}).map u.op x)).2 := fun d x u =>
      (congrArg Prod.snd (NatTrans.naturality_apply σ₀ u.op x)).symm
    have hi' : SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ i) ∈
        (SSet.horn.{1} (n + 1) i).obj (op ⦋0⦌) := by
      obtain ⟨j, hj⟩ := exists_ne i
      rw [SSet.mem_horn_iff_notMem_range]
      exact ⟨j, hj, fun ⟨_, ha⟩ => hj (ha.symm.trans rfl)⟩
    let b := (σ₀.app (op ⦋0⦌) ⟨_, hi'⟩).2
    have hedge : ∀ v : Fin (n + 2), ∀ hv : SSet.stdSimplex.objEquiv.symm
        (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ v) ∈ (SSet.horn.{1} (n + 1) i).obj (op ⦋0⦌),
        (σ₀.app (op ⦋0⦌) ⟨_, hv⟩).2 = b := by
      intro v hv
      by_cases hvi : v = i
      · subst hvi
        rfl
      obtain ⟨j, hji, hjv⟩ : ∃ j, j ≠ i ∧ j ≠ v := by
        obtain ⟨j, hj, hjr⟩ := (SSet.mem_horn_iff_notMem_range _ i).1 hv
        exact ⟨j, hj, fun e => hjr ⟨0, e.symm⟩⟩
      have hlo : min v i ≤ max v i := min_le_max
      let e : ⦋1⦌ ⟶ ⦋n + 1⦌ := SimplexCategory.mkOfLe (min v i) (max v i) hlo
      have he : SSet.stdSimplex.objEquiv.symm e ∈ (SSet.horn.{1} (n + 1) i).obj (op ⦋1⦌) := by
        rw [SSet.mem_horn_iff_notMem_range]
        refine ⟨j, hji, ?_⟩
        rintro ⟨a, ha⟩
        rcases le_total v i with hle | hle <;> fin_cases a <;>
          simp_all [e, SimplexCategory.mkOfLe] <;> first | (exact hjv ha.symm) | (exact hji ha.symm)
      have key : ∀ (w : Fin (n + 2)) (hw : SSet.stdSimplex.objEquiv.symm
          (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ w) ∈ (SSet.horn.{1} (n + 1) i).obj (op ⦋0⦌))
          (a : Fin 2), e.toOrderHom a = w →
          (σ₀.app (op ⦋1⦌) ⟨_, he⟩).2 = (σ₀.app (op ⦋0⦌) ⟨_, hw⟩).2 := by
        intro w hw a ha
        refine (hconst _ ⟨_, he⟩ (SimplexCategory.const ⦋0⦌ ⦋1⦌ a)).trans
          (congrArg (fun z => (σ₀.app (op ⦋0⦌) z).2) (Subtype.ext ?_))
        refine SSet.stdSimplex.objEquiv.injective ?_
        ext c
        exact congrArg Fin.val ha
      rcases le_total v i with hle | hle
      · exact (key v hv 0 (by simp [e, SimplexCategory.mkOfLe, hle])).symm.trans
          (key i hi' 1 (by simp [e, SimplexCategory.mkOfLe, hle]))
      · exact (key v hv 1 (by simp [e, SimplexCategory.mkOfLe, hle])).symm.trans
          (key i hi' 0 (by simp [e, SimplexCategory.mkOfLe, hle]))
    refine ⟨{ app := fun d => ↾fun x => (τ.app d x, b)
              naturality := fun d d' θ => by
                ext x
                · exact NatTrans.naturality_apply τ θ x
                · rfl }, ?_, rfl⟩
    ext d x
    · exact (ConcreteCategory.congr_hom (congr_app h d) x).symm
    let u : ⦋0⦌ ⟶ d.unop := SimplexCategory.const _ _ 0
    let w := (SSet.stdSimplex.objEquiv x.1).toOrderHom 0
    have hw : SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ w) ∈
        (SSet.horn.{1} (n + 1) i).obj (op ⦋0⦌) := by
      rw [SSet.mem_horn_iff_notMem_range]
      obtain ⟨j, hj, hjr⟩ := (SSet.mem_horn_iff_notMem_range x.1 i).1 x.2
      exact ⟨j, hj, fun ⟨a, ha⟩ => hjr ⟨0, ha⟩⟩
    refine ((hconst d x u).trans (Eq.trans (congrArg (fun z => (σ₀.app (op ⦋0⦌) z).2)
      (Subtype.ext ?_)) (hedge w hw))).symm
    refine SSet.stdSimplex.objEquiv.injective ?_
    ext c
    rfl

/-- With two sheets over all basics the line has two structures: a structure is a lift and not
the property that one exists. -/
theorem exists_two_structures :
    ∃ M N : BManifold twoSheets, M ≠ N ∧
      (BManifold.forget twoSheets).app (op ⦋0⦌) M = snglrNerve.vertex line.toSnglr ∧
      (BManifold.forget twoSheets).app (op ⦋0⦌) N = snglrNerve.vertex line.toSnglr := by
  let σ : (Δ[0] : SSet.{1}) ⟶ snglrNerve := yonedaEquiv.symm (snglrNerve.vertex line.toSnglr)
  let g (b : Bool) : BManifold.basicsOver σ ⟶ twoSheets.carrier :=
    { app := fun d => ↾fun x => ((BManifold.basicsOver.toBsc σ).app d x, b)
      naturality := fun d d' θ => by
        ext x
        refine Prod.ext ?_ rfl
        exact NatTrans.naturality_apply (BManifold.basicsOver.toBsc σ) θ x }
  refine ⟨⟨σ, g true, rfl⟩, ⟨σ, g false, rfl⟩, fun h => ?_, Equiv.apply_symm_apply _ _,
    Equiv.apply_symm_apply _ _⟩
  obtain ⟨s, -⟩ := exists_over line (𝟙 _) σ (Equiv.apply_symm_apply _ _)
  have hg : g true = g false := congrArg Subtype.val (eq_of_heq (Sigma.mk.inj_iff.1 h).2)
  exact Bool.noConfusion (congrArg (fun k => (k.app (op ⦋0⦌) s).2) hg)

/-- A singular manifold can have two structures: a manifold is more than its space. -/
theorem exists_two_structures_space :
    ∃ (B : CategoryOfBasics) (M N : BManifold B), M ≠ N ∧ M.space = N.space :=
  let ⟨M, N, h, hM, hN⟩ := exists_two_structures
  ⟨twoSheets, M, N, h, congrArg snglrNerve.space (hM.trans hN.symm)⟩

/-- The edge of translations of the line. -/
theorem exists_translations :
    ∃ e : (embeddingSpace (Conical.euclidean 1) (Conical.euclidean 1)) _⦋1⦌,
      ∀ (t : Fin 1 → ℝ) (x : EuclideanSpace ℝ (Fin 1)),
        (id (e.1 (t, x)) : EuclideanSpace ℝ (Fin 1)) =
          x + t 0 • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
  let v : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hd : ContDiff ℝ (⊤ : ℕ∞) fun t : Fin 1 → ℝ => t 0 • v :=
    (contDiff_apply ℝ ℝ (0 : Fin 1)).smul contDiff_const
  let h : (Fin 1 → ℝ) × EuclideanSpace ℝ (Fin 1) ≃ₜ (Fin 1 → ℝ) × EuclideanSpace ℝ (Fin 1) :=
    { toFun := fun z => (z.1, z.2 + z.1 0 • v)
      invFun := fun z => (z.1, z.2 - z.1 0 • v)
      left_inv := fun z => Prod.ext rfl (add_sub_cancel_right _ _)
      right_inv := fun z => Prod.ext rfl (sub_add_cancel _ _)
      continuous_toFun := continuous_fst.prodMk
        (continuous_snd.add (hd.continuous.comp continuous_fst))
      continuous_invFun := continuous_fst.prodMk
        (continuous_snd.sub (hd.continuous.comp continuous_fst)) }
  refine ⟨⟨fun z : (Fin 1 → ℝ) × EuclideanSpace ℝ (Fin 1) => z.2 + z.1 0 • v,
    Supplements.isOpenEmbeddingFamily_iff.2 ⟨h.isOpenEmbedding,
      fun _ _ _ => Iff.rfl,
      Conical.isConicallySmoothFamilyOn_euclidean isOpen_univ
        (contDiff_snd.add (hd.comp contDiff_fst)).contDiffOn, fun k hk => ?_⟩⟩, fun _ _ => rfl⟩
  refine (Conical.isConicallySmoothFamilyOn_euclidean h.isOpenEmbedding.isOpen_range
    (contDiff_snd.sub (hd.comp contDiff_fst)).contDiffOn).congr ?_
  rintro _ ⟨z, rfl⟩
  exact (hk z).trans (add_sub_cancel_right z.2 (z.1 0 • v)).symm

/-- Two different translations are joined by a 2-simplex of manifolds, which the nerve of the
ordinary category lacks. -/
theorem exists_isotopy :
    ∃ (f g : Quiver.Hom (V := SnglrInfty) (Conical.euclidean 1) (Conical.euclidean 1)), f ≠ g ∧
      ∃ S : (BManifold.mfld allBasics) _⦋2⦌,
        snglrNerve.δ 0 ((BManifold.forget allBasics).app (op ⦋2⦌) S) =
          (CoherentNerve.ofNerve SnglrInfty).app (op ⦋1⦌) (ComposableArrows.mk₁ (@CategoryStruct.id SnglrInfty _ (Conical.euclidean 1))) ∧
        snglrNerve.δ 1 ((BManifold.forget allBasics).app (op ⦋2⦌) S) =
          (CoherentNerve.ofNerve SnglrInfty).app (op ⦋1⦌) (ComposableArrows.mk₁ f) ∧
        snglrNerve.δ 2 ((BManifold.forget allBasics).app (op ⦋2⦌) S) =
          (CoherentNerve.ofNerve SnglrInfty).app (op ⦋1⦌) (ComposableArrows.mk₁ g) := by
  obtain ⟨e, he⟩ := exists_translations
  let L : SnglrInfty := Conical.euclidean 1
  let f : L ⟶ L := (SimplicialCategory.homEquiv' L L).symm ((SimplicialCategory.sHom L L).δ 1 e)
  let g : L ⟶ L := (SimplicialCategory.homEquiv' L L).symm ((SimplicialCategory.sHom L L).δ 0 e)
  obtain ⟨T, hT⟩ := (CoherentNerve.exists_two_simplex_iff f g).2
    ⟨e, (Equiv.apply_symm_apply _ _).symm, (Equiv.apply_symm_apply _ _).symm⟩
  obtain ⟨S, hS⟩ := (forget_bijective (op ⦋2⦌)).2 T
  refine ⟨f, g, fun hfg => ?_, S, hS.symm ▸ hT⟩
  have h := congrArg (fun a => (a.1 : (Fin 0 → ℝ) × EuclideanSpace ℝ (Fin 1) →
      EuclideanSpace ℝ (Fin 1)) ((fun _ => 0), 0))
    ((SimplicialCategory.homEquiv' L L).symm.injective hfg :
      (id ((SimplicialCategory.sHom L L).δ 1 e) : (embeddingSpace L L) _⦋0⦌) = id ((SimplicialCategory.sHom L L).δ 0 e))
  change e.1 (_, _) = e.1 (_, _) at h
  have h' := (he _ (0 : EuclideanSpace ℝ (Fin 1))).symm.trans (h.trans (he _ _))
  simpa [simplexMap, barycentric, SimplexCategory.δ, Fin.succAbove] using
    congrArg (fun p : EuclideanSpace ℝ (Fin 1) => p 0) h'

/-- A basic over `X` is an object of `Entr(X)`. -/
def toEntrance (X : SnglrInfty) :
    BManifold.basicsOver (yonedaEquiv.symm (snglrNerve.vertex X) : Δ[0] ⟶ snglrNerve) ⟶
      (Entrance X : SSet.{1}) where
  app k := ↾fun s => ⟨⟨(fst _ _ ▷ Δ[1] ≫ s.1.2.2, s.1.1 ≫ bscNerveι),
    by rw [ι₀_comp_assoc, s.2.1],
    by
      rw [ι₁_comp_assoc, s.2.2, ← Category.assoc,
        SSet.stdSimplex.ext₀ (f := fst _ _ ≫ s.1.2.1) (g := snd _ _),
        show yonedaEquiv.symm (snglrNerve.vertex X) = SSet.const (snglrNerve.vertex X) from
          yonedaEquiv.injective ((Equiv.apply_symm_apply _ _).trans rfl)]⟩,
    fun v => by
      change (snglrNerve.space (SSet.yonedaEquiv (SSet.stdSimplex.map v ≫ s.1.1 ≫ bscNerveι))).IsBasic
      rw [← Category.assoc, SSet.yonedaEquiv_comp]
      exact ((SSet.yonedaEquiv (SSet.stdSimplex.map v ≫ s.1.1)).obj ⟨⟨0⟩⟩).2⟩
  naturality _ _ _ := rfl

/-- The basics under an object of `Entr(X)`. -/
def basicPart (X : SnglrInfty) {k : SimplexCategoryᵒᵖ} (s : (Entrance X : SSet.{1}).obj k) :
    SSet.stdSimplex.obj k.unop ⟶ bscNerve :=
  SSet.yonedaEquiv.symm ((liftBsc ((Entrance X).ι ≫ InfinityCat.altSliceOver.forget _)
    (fun t => by simpa using t.2 (𝟙 _))).app k s)

theorem basicPart_ι (X : SnglrInfty) {k : SimplexCategoryᵒᵖ} (s : (Entrance X : SSet.{1}).obj k) :
    basicPart X s ≫ bscNerveι = s.1.1.2 := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp]
  exact congrArg (bscNerveι.app k) (Equiv.apply_symm_apply _ _)

/-- An object of `Entr(X)` is a basic over `X`. -/
def ofEntrance (X : SnglrInfty) :
    (Entrance X : SSet.{1}) ⟶
      BManifold.basicsOver (SSet.yonedaEquiv.symm (snglrNerve.vertex X) : Δ[0] ⟶ snglrNerve) where
  app k := ↾fun s => ⟨(basicPart X s, SSet.stdSimplex.isTerminalObj₀.from _,
      lift (𝟙 _) (SSet.stdSimplex.isTerminalObj₀.from _) ▷ Δ[1] ≫ s.1.1.1),
    by rw [ι₀_comp_assoc, s.1.2.1, lift_fst_assoc, Category.id_comp, basicPart_ι],
    by
      rw [ι₁_comp_assoc, s.1.2.2, lift_snd_assoc,
        show SSet.yonedaEquiv.symm (snglrNerve.vertex X) = SSet.const (snglrNerve.vertex X) from
          SSet.yonedaEquiv.injective ((Equiv.apply_symm_apply _ _).trans rfl)]⟩
  naturality k l φ := by
    refine ConcreteCategory.hom_ext _ _ fun s => Subtype.ext ?_
    change (basicPart X ((Entrance X : SSet.{1}).map φ s), _,
        lift (𝟙 _) _ ▷ Δ[1] ≫ ((SSet.stdSimplex.map φ.unop ▷ Δ[0]) ▷ Δ[1]) ≫ s.1.1.1) =
      (SSet.stdSimplex.map φ.unop ≫ basicPart X s, _,
        SSet.stdSimplex.map φ.unop ▷ Δ[1] ≫ lift (𝟙 _) _ ▷ Δ[1] ≫ s.1.1.1)
    refine Prod.ext (bscNerve.hom_ext ?_) (Prod.ext SSet.stdSimplex.ext₀ ?_)
    · change basicPart X ((Entrance X : SSet.{1}).map φ s) ≫ bscNerveι =
        (SSet.stdSimplex.map φ.unop ≫ basicPart X s) ≫ bscNerveι
      rw [basicPart_ι, Category.assoc, basicPart_ι]
      rfl
    · change lift (𝟙 _) _ ▷ Δ[1] ≫ ((SSet.stdSimplex.map φ.unop ▷ Δ[0]) ▷ Δ[1]) ≫ s.1.1.1 =
        SSet.stdSimplex.map φ.unop ▷ Δ[1] ≫ lift (𝟙 _) _ ▷ Δ[1] ≫ s.1.1.1
      rw [← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc]
      congr 2

/-- The `B`-manifolds on `X` are the lifts to `B` of `Entr(X) → Bsc`. -/
theorem nonempty_objects_equiv (B : CategoryOfBasics) (X : SnglrInfty) :
    Nonempty ({M : BManifold B // (BManifold.forget B).app (op ⦋0⦌) M = snglrNerve.vertex X} ≃
      {g : (Entrance X : SSet.{1}) ⟶ B.carrier //
        g ≫ B.toBsc ≫ bscNerveι = (Entrance X).ι ≫ InfinityCat.altSliceOver.forget _}) := by
  let σ : (Δ[0] : SSet.{1}) ⟶ snglrNerve := yonedaEquiv.symm (snglrNerve.vertex X)
  have hof : ofEntrance X ≫ BManifold.basicsOver.toBsc σ ≫ bscNerveι =
      (Entrance X).ι ≫ InfinityCat.altSliceOver.forget _ := by
    refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun s => ?_)
    change bscNerveι.app k (SSet.yonedaEquiv (basicPart X s)) = SSet.yonedaEquiv s.1.1.2
    rw [← basicPart_ι, SSet.yonedaEquiv_comp]
  have hto : toEntrance X ≫ (Entrance X).ι ≫ InfinityCat.altSliceOver.forget _ =
      BManifold.basicsOver.toBsc σ ≫ bscNerveι := by
    refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun s => ?_)
    exact SSet.yonedaEquiv_comp _ _
  have h₁ : toEntrance X ≫ ofEntrance X = 𝟙 _ := by
    refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun s => Subtype.ext ?_)
    change (basicPart X ((toEntrance X).app k s), _,
      lift (𝟙 _) _ ▷ Δ[1] ≫ fst _ _ ▷ Δ[1] ≫ s.1.2.2) = s.1
    refine Prod.ext (bscNerve.hom_ext (basicPart_ι X ((toEntrance X).app k s)))
      (Prod.ext SSet.stdSimplex.ext₀ ?_)
    change lift (𝟙 _) _ ▷ Δ[1] ≫ fst _ _ ▷ Δ[1] ≫ s.1.2.2 = s.1.2.2
    rw [← comp_whiskerRight_assoc, lift_fst, id_whiskerRight, Category.id_comp]
  have h₂ : ofEntrance X ≫ toEntrance X = 𝟙 _ := by
    refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun s => ?_)
    refine Subtype.ext (Subtype.ext ?_)
    change (fst _ _ ▷ Δ[1] ≫ lift (𝟙 _) _ ▷ Δ[1] ≫ s.1.1.1, basicPart X s ≫ bscNerveι) = s.1.1
    refine Prod.ext ?_ (basicPart_ι X s)
    change fst _ _ ▷ Δ[1] ≫ lift (𝟙 _) _ ▷ Δ[1] ≫ s.1.1.1 = s.1.1.1
    rw [← comp_whiskerRight_assoc]
    rw [show fst _ _ ≫ lift (𝟙 _) (SSet.stdSimplex.isTerminalObj₀.from _) = 𝟙 _ from by
      ext1
      · simp
      · exact SSet.stdSimplex.ext₀, id_whiskerRight, Category.id_comp]
  let e : {g : BManifold.basicsOver σ ⟶ B.carrier // g ≫ B.toBsc = BManifold.basicsOver.toBsc σ} ≃
      {g : (Entrance X : SSet.{1}) ⟶ B.carrier //
        g ≫ B.toBsc ≫ bscNerveι = (Entrance X).ι ≫ InfinityCat.altSliceOver.forget _} :=
    { toFun := fun g => ⟨ofEntrance X ≫ g.1, by
        exact (Category.assoc _ _ _).trans ((congrArg (ofEntrance X ≫ ·)
          ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ bscNerveι) g.2))).trans hof)⟩
      invFun := fun g => ⟨toEntrance X ≫ g.1, bscNerve.hom_ext
        (((Category.assoc _ _ _).trans (Category.assoc _ _ _)).trans
          ((congrArg (toEntrance X ≫ ·) g.2).trans hto))⟩
      left_inv := fun g => Subtype.ext ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ g.1) h₁).trans (Category.id_comp _)))
      right_inv := fun g => Subtype.ext ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ g.1) h₂).trans (Category.id_comp _))) }
  let F (g : {g : BManifold.basicsOver σ ⟶ B.carrier //
      g ≫ B.toBsc = BManifold.basicsOver.toBsc σ}) :
      {M : BManifold B // (BManifold.forget B).app (op ⦋0⦌) M = snglrNerve.vertex X} :=
    ⟨⟨σ, g⟩, Equiv.apply_symm_apply _ _⟩
  have hF : Function.Bijective F := by
    refine ⟨fun g g' h => eq_of_heq (Sigma.mk.inj_iff.1 (congrArg Subtype.val h)).2, fun x => ?_⟩
    obtain ⟨⟨τ, g⟩, hx⟩ := x
    obtain rfl : τ = σ := (Equiv.eq_symm_apply _).2 hx
    exact ⟨g, rfl⟩
  exact ⟨(Equiv.ofBijective F hF).symm.trans e⟩

/-- The minimum of the two coordinates of a square. -/
def squareMin : Δ[1] ⊗ Δ[1] ⟶ (Δ[1] : SSet.{1}) where
  app _ := ↾fun x => SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    ⟨fun a => min ((SSet.stdSimplex.objEquiv x.1).toOrderHom a)
        ((SSet.stdSimplex.objEquiv x.2).toOrderHom a),
      fun _ _ h => min_le_min ((SSet.stdSimplex.objEquiv x.1).toOrderHom.monotone h)
        ((SSet.stdSimplex.objEquiv x.2).toOrderHom.monotone h)⟩)
  naturality _ _ _ := rfl

/-- With two sheets no morphism leads from the line in one sheet to the line in the other: a
morphism of `B`-manifolds respects the lifts. -/
theorem exists_no_edge :
    ∃ (x y : (BManifold.mfld twoSheets) _⦋0⦌),
      (BManifold.forget twoSheets).app (op ⦋0⦌) x = snglrNerve.vertex line.toSnglr ∧
      (BManifold.forget twoSheets).app (op ⦋0⦌) y = snglrNerve.vertex line.toSnglr ∧
      ∀ e, (BManifold.mfld twoSheets).δ 1 e = x →
        (BManifold.mfld twoSheets).δ 0 e ≠ y := by
  let σ₀ : SSet.stdSimplex.obj ⦋0⦌ ⟶ snglrNerve :=
    SSet.yonedaEquiv.symm (snglrNerve.vertex line.toSnglr)
  let g (c : Bool) : BManifold.basicsOver σ₀ ⟶ twoSheets.carrier :=
    { app := fun d => ↾fun x => ((BManifold.basicsOver.toBsc σ₀).app d x, c)
      naturality := fun d d' θ => by
        ext x
        refine Prod.ext ?_ rfl
        exact NatTrans.naturality_apply (BManifold.basicsOver.toBsc σ₀) θ x }
  refine ⟨⟨σ₀, g true, rfl⟩, ⟨σ₀, g false, rfl⟩, Equiv.apply_symm_apply _ _,
    Equiv.apply_symm_apply _ _, fun ⟨σ, k, hk⟩ h₁ h₀ => ?_⟩
  have hσ : SSet.stdSimplex.map (SimplexCategory.δ 1) ≫ σ = σ₀ := congrArg Sigma.fst h₁
  let H : SSet.stdSimplex.obj ⦋1⦌ ⊗ Δ[1] ⟶ snglrNerve := squareMin ≫ σ
  have hH₁ : ι₁ ≫ H = 𝟙 _ ≫ σ := by
    rw [← Category.assoc]
    refine congrArg (· ≫ σ) ?_
    ext _ x
    refine SSet.stdSimplex.objEquiv.injective ?_
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun a => ?_))
    change min ((SSet.stdSimplex.objEquiv x).toOrderHom a) (1 : Fin 2) = _
    exact min_eq_left (Fin.le_last _)
  have hH₀ : ι₀ ≫ H = SSet.const (basicVertex line) ≫ bscNerveι := by
    have : (ι₀ ≫ squareMin : (Δ[1] : SSet.{1}) ⟶ Δ[1]) =
        SSet.const (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0)) := by
      ext _ x
      refine SSet.stdSimplex.objEquiv.injective ?_
      refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun a => ?_))
      change min ((SSet.stdSimplex.objEquiv x).toOrderHom a) (0 : Fin 2) = (0 : Fin 2)
      exact min_eq_right (Fin.zero_le _)
    rw [← Category.assoc, this, SSet.const_comp, SSet.const_comp, bscNerveι_basicVertex]
    refine congrArg SSet.const ?_
    refine Eq.trans ?_ ((congrArg SSet.yonedaEquiv hσ).trans (Equiv.apply_symm_apply _ _))
    refine congrArg (σ.app _) (SSet.stdSimplex.objEquiv.injective ?_)
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun a => ?_))
    obtain rfl : a = 0 := Subsingleton.elim (α := Fin 1) a 0
    rfl
  let t : (BManifold.basicsOver σ) _⦋1⦌ := ⟨(SSet.const (basicVertex line), 𝟙 _, H), hH₀, hH₁⟩
  let colour (z : (BManifold.basicsOver σ) _⦋1⦌) : Bool := (k.app (op ⦋1⦌) z).2
  have key : ∀ (j : Fin 2) (c : Bool),
      (BManifold.mfld twoSheets).δ j ⟨σ, k, hk⟩ = ⟨σ₀, g c, rfl⟩ → colour t = c := by
    intro j c hj
    let u : (BManifold.basicsOver (SSet.stdSimplex.map (SimplexCategory.δ j) ≫ σ)) _⦋0⦌ :=
      ⟨(SSet.stdSimplex.map (SimplexCategory.δ j) ≫ SSet.const (basicVertex line), 𝟙 _,
          SSet.stdSimplex.map (SimplexCategory.δ j) ▷ Δ[1] ≫ H),
        by rw [ι₀_comp_assoc, hH₀, Category.assoc],
        by rw [ι₁_comp_assoc, hH₁, Category.id_comp]; exact (Category.id_comp _).symm⟩
    have hu : ∀ (z : (BManifold.mfld twoSheets) _⦋0⦌), z = ⟨σ₀, g c, rfl⟩ →
        ∀ w, (z.2.1.app (op ⦋0⦌) w).2 = c := by
      rintro z rfl w
      rfl
    refine Eq.trans ?_ (hu _ hj u)
    refine (congrArg Prod.snd (NatTrans.naturality_apply k (SimplexCategory.δ j).op t)).symm.trans ?_
    exact congrArg (fun w => (k.app (op ⦋0⦌) w).2) (Subtype.ext rfl)
  exact Bool.noConfusion ((key 1 true h₁).symm.trans (key 0 false h₀))

/-- The nerve of the ordinary category has the vertices of the coherent nerve. -/
theorem ofNerve_mk₀ (X : SnglrInfty) :
    (CoherentNerve.ofNerve SnglrInfty).app (op ⦋0⦌) (ComposableArrows.mk₀ X) =
      snglrNerve.vertex X :=
  (snglrNerve.vertex_space _).symm

/-- The objects of the category of `B`-manifolds are the `B`-manifolds, space and lift. -/
theorem category_vertices (B : CategoryOfBasics) :
    Function.Bijective fun v : (BManifold.category B) _⦋0⦌ =>
      ((Limits.pullback.snd _ _ : BManifold.category B ⟶ BManifold.mfld B).app (op ⦋0⦌) v :
        BManifold B) := by
  have h := (IsPullback.of_hasPullback (CoherentNerve.ofNerve SnglrInfty :
    nerve SnglrInfty ⟶ snglrNerve) (BManifold.forget B)).map
      ((CategoryTheory.evaluation _ (Type 1)).obj (op ⦋0⦌))
  refine ⟨fun v w hvw => Limits.Types.ext_of_isPullback h
    (CoherentNerve.ofNerve_app_injective _ _ ?_) hvw, fun M => ?_⟩
  · have hv := (ConcreteCategory.congr_hom h.w v).trans
      ((congrArg ((BManifold.forget B).app (op ⦋0⦌)) hvw).trans
        (ConcreteCategory.congr_hom h.w w).symm)
    exact hv
  · obtain ⟨v, -, hv⟩ := Limits.Types.exists_of_isPullback h
      (ComposableArrows.mk₀ ((snglrNerve.space ((BManifold.forget B).app (op ⦋0⦌) M)) : SnglrInfty))
      M ((ofNerve_mk₀ _).trans (snglrNerve.vertex_space _))
    exact ⟨v, hv⟩

/-- A morphism of the category of `B`-manifolds respects the lifts: two structures on the line
in different sheets are two objects without a morphism between them. -/
theorem category_no_edge :
    ∃ x y : (BManifold.category twoSheets) _⦋0⦌,
      (BManifold.forget twoSheets).app (op ⦋0⦌) ((Limits.pullback.snd _ _ :
        BManifold.category twoSheets ⟶ BManifold.mfld twoSheets).app (op ⦋0⦌) x) =
          snglrNerve.vertex line.toSnglr ∧
      (BManifold.forget twoSheets).app (op ⦋0⦌) ((Limits.pullback.snd _ _ :
        BManifold.category twoSheets ⟶ BManifold.mfld twoSheets).app (op ⦋0⦌) y) =
          snglrNerve.vertex line.toSnglr ∧
      ∀ e, (BManifold.category twoSheets).δ 1 e = x →
        (BManifold.category twoSheets).δ 0 e ≠ y := by
  let p : BManifold.category twoSheets ⟶ BManifold.mfld twoSheets := Limits.pullback.snd _ _
  obtain ⟨a, b, ha, hb, hab⟩ := exists_no_edge
  obtain ⟨x, hx⟩ := (category_vertices twoSheets).2 a
  obtain ⟨y, hy⟩ := (category_vertices twoSheets).2 b
  refine ⟨x, y, (congrArg _ hx).trans ha, (congrArg _ hy).trans hb, fun e he₁ he₀ => ?_⟩
  exact hab (p.app (op ⦋1⦌) e)
    ((SSet.δ_naturality_apply p 1 e).symm.trans ((congrArg (p.app _) he₁).trans hx))
    ((SSet.δ_naturality_apply p 0 e).symm.trans ((congrArg (p.app _) he₀).trans hy))

/-- A manifold is on a basic exactly when its singular manifold is a basic. -/
theorem mem_isBasic_iff {B : CategoryOfBasics} {M : BManifold B} {X : SnglrInfty}
    (h : (BManifold.forget B).app (op ⦋0⦌) M = snglrNerve.vertex X) :
    M ∈ BManifold.IsBasic B ↔ X.space.IsBasic := by
  change (snglrNerve.space ((BManifold.forget B).app (op ⦋0⦌) M)).IsBasic ↔ _
  rw [h, snglrNerve.space_vertex]

/-- For the smooth basics the line is a manifold on a basic. -/
theorem exists_isBasic_smoothBasics : (BManifold.IsBasic smoothBasics).Nonempty :=
  let ⟨M, hM⟩ := smoothBasics_manifolds.1
  ⟨M, (mem_isBasic_iff hM).2 line.2⟩

/-- The image of a connected space in two points is one point. -/
theorem not_isBasic_twoPoints : ¬ (Conical.finiteSet Bool).IsBasic := fun ⟨φ, hφ, h⟩ => by
  have hc := ((Conical.finiteSet Bool).str.isOpenEmbedding_map hφ).continuous
  have : DiscreteTopology (Conical.finiteSet Bool).carrier := (inferInstance : DiscreteTopology Bool)
  have key : ∀ z, φ.map z = φ.map (0, OpenCone.apex) := by
    rintro ⟨p, c⟩
    refine Eq.trans ?_ (PreconnectedSpace.constant (Y := (Conical.finiteSet Bool).carrier) inferInstance
      (f := fun p => φ.map (p, OpenCone.apex))
      (hc.comp (continuous_id.prodMk continuous_const)) (x := p) (y := 0))
    rcases OpenCone.eq_apex_or_eq_mk c with rfl | ⟨t, y, -, rfl⟩
    · rfl
    · have := PreconnectedSpace.constant (Y := (Conical.finiteSet Bool).carrier) inferInstance
        (f := fun s : ℝ => φ.map (p, OpenCone.mk (Real.toNNReal s) y))
        (hc.comp (continuous_const.prodMk (OpenCone.continuous_mk.comp
          (continuous_real_toNNReal.prodMk continuous_const)))) (x := (t : ℝ)) (y := 0)
      simpa [OpenCone.mk_eq_apex_iff.2 rfl] using this
  obtain ⟨u, hu⟩ := Set.range_eq_univ.1 h true
  obtain ⟨v, hv⟩ := Set.range_eq_univ.1 h false
  exact Bool.noConfusion (hu.symm.trans ((key u).trans ((key v).symm.trans hv)) :)

/-- Two points and the empty space are manifolds, on no basic. -/
theorem exists_not_isBasic :
    (∃ M : BManifold allBasics, Nonempty M.space.carrier ∧ M ∉ BManifold.IsBasic allBasics) ∧
      ∃ M : BManifold allBasics, IsEmpty M.space.carrier := by
  constructor
  · obtain ⟨M, hM, -⟩ := existsUnique_allBasics (Conical.finiteSet Bool : SnglrInfty)
    refine ⟨M, ?_, fun h => not_isBasic_twoPoints ((mem_isBasic_iff hM).1 h)⟩
    change Nonempty (snglrNerve.space ((BManifold.forget allBasics).app (op ⦋0⦌) M)).carrier
    rw [hM]
    exact ⟨(true : Bool)⟩
  · obtain ⟨M, hM, -⟩ := existsUnique_allBasics (Conical.emptySpace : SnglrInfty)
    refine ⟨M, ?_⟩
    change IsEmpty (snglrNerve.space ((BManifold.forget allBasics).app (op ⦋0⦌) M)).carrier
    rw [hM]
    exact inferInstanceAs (IsEmpty PEmpty)

/-- A manifold on a basic comes from an object of `B` over that basic. -/
theorem exists_object_of_isBasic {B : CategoryOfBasics} {M : BManifold B}
    (h : M ∈ BManifold.IsBasic B) :
    ∃ b : B.carrier _⦋0⦌, bscNerve.space (B.toBsc.app (op ⦋0⦌) b) = M.space := by
  obtain ⟨σ, g, hg⟩ := M
  let u : (Δ[0] : SSet.{1}) _⦋0⦌ := SSet.stdSimplex.objEquiv.symm (𝟙 _)
  let c : (Δ[0] : SSet.{1}) ⟶ bscNerve := liftBsc σ fun x => by
    rw [show x = u from SSet.stdSimplex.objEquiv.injective (by ext i; simp)]
    exact h
  have hc : c ≫ bscNerveι = σ := rfl
  let s : (BManifold.basicsOver σ) _⦋0⦌ := ⟨(c, 𝟙 _, fst _ _ ≫ σ),
    by rw [ι₀_fst_assoc, hc], by rw [ι₁_fst_assoc, Category.id_comp]⟩
  refine ⟨g.app (op ⦋0⦌) s, ?_⟩
  rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, hg]
  rfl

/-- Without basics nothing is a manifold on a basic. -/
theorem isBasic_noBasics : BManifold.IsBasic noBasics = ∅ :=
  Set.eq_empty_iff_forall_notMem.2 fun _ h =>
    let ⟨b, _⟩ := exists_object_of_isBasic h
    b.2.elim

/-- The maximum of the two coordinates of a square. -/
def squareMax : Δ[1] ⊗ Δ[1] ⟶ (Δ[1] : SSet.{1}) where
  app _ := ↾fun x => SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    ⟨fun a => max ((SSet.stdSimplex.objEquiv x.1).toOrderHom a)
        ((SSet.stdSimplex.objEquiv x.2).toOrderHom a),
      fun _ _ h => max_le_max ((SSet.stdSimplex.objEquiv x.1).toOrderHom.monotone h)
        ((SSet.stdSimplex.objEquiv x.2).toOrderHom.monotone h)⟩)
  naturality _ _ _ := rfl

theorem ι₀_squareMax {A : SSet.{1}} (e : A ⟶ Δ[1]) :
    ι₀ ≫ lift (fst A Δ[1]) (lift (fst _ _ ≫ e) (snd _ _) ≫ squareMax) = lift (𝟙 A) e := by
  ext d x
  · rfl
  · refine SSet.stdSimplex.objEquiv.injective
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun a => ?_)))
    exact max_eq_left (Fin.zero_le _)

theorem ι₁_squareMax {A : SSet.{1}} (e : A ⟶ Δ[1]) :
    ι₁ ≫ lift (fst A Δ[1]) (lift (fst _ _ ≫ e) (snd _ _) ≫ squareMax) = ι₁ := by
  ext d x
  · rfl
  · refine SSet.stdSimplex.objEquiv.injective
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun a => ?_)))
    exact max_eq_right (Fin.le_last _)

section Contraction

variable {σ : (Δ[0] : SSet.{1}) ⟶ snglrNerve}
  (hσ : ∀ u, (snglrNerve.space (σ.app (op ⦋0⦌) u)).IsBasic)

/-- The identity of a basic as a basic over it. -/
def idOver : (BManifold.basicsOver σ) _⦋0⦌ :=
  ⟨(liftBsc σ hσ, 𝟙 _, fst _ _ ≫ σ), by rw [ι₀_fst_assoc]; rfl,
    by rw [ι₁_fst_assoc, Category.id_comp]⟩

include hσ in
theorem isBasic_move {k : SimplexCategoryᵒᵖ} (s : (BManifold.basicsOver σ).obj k)
    (e : SSet.stdSimplex.obj k.unop ⟶ Δ[1]) (x : (SSet.stdSimplex.obj k.unop : SSet.{1}) _⦋0⦌) :
    (snglrNerve.space ((lift (𝟙 _) e ≫ s.1.2.2).app (op ⦋0⦌) x)).IsBasic := by
  change (snglrNerve.space (s.1.2.2.app (op ⦋0⦌) (x, e.app (op ⦋0⦌) x))).IsBasic
  obtain ⟨i, hi⟩ : ∃ i : Fin 2, e.app (op ⦋0⦌) x = SSet.stdSimplex.obj₀Equiv.symm i :=
    ⟨_, (Equiv.symm_apply_apply _ _).symm⟩
  rw [hi]
  fin_cases i
  · have h : s.1.2.2.app (op ⦋0⦌) (x, SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2)) =
        bscNerveι.app (op ⦋0⦌) (s.1.1.app (op ⦋0⦌) x) :=
      (congrArg (s.1.2.2.app (op ⦋0⦌)) (InfinityCat.ι₀_app_zero x)).symm.trans
        (ConcreteCategory.congr_hom (congr_app s.2.1 (op ⦋0⦌)) x)
    exact h ▸ ((s.1.1.app (op ⦋0⦌) x).obj ⟨⟨0⟩⟩).2
  · have h : s.1.2.2.app (op ⦋0⦌) (x, SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2)) =
        σ.app (op ⦋0⦌) (s.1.2.1.app (op ⦋0⦌) x) :=
      (congrArg (s.1.2.2.app (op ⦋0⦌)) (InfinityCat.ι₁_app_zero x)).symm.trans
        (ConcreteCategory.congr_hom (congr_app s.2.2 (op ⦋0⦌)) x)
    exact h ▸ hσ _

/-- A simplex of basics over a basic, moved along its arrows by `e`. -/
def moveSimplex (k : SimplexCategoryᵒᵖ) (s : (BManifold.basicsOver σ).obj k)
    (e : SSet.stdSimplex.obj k.unop ⟶ Δ[1]) : (BManifold.basicsOver σ).obj k :=
  ⟨(liftBsc (lift (𝟙 _) e ≫ s.1.2.2) (isBasic_move hσ s e), s.1.2.1,
      lift (fst _ _) (lift (fst _ _ ≫ e) (snd _ _) ≫ squareMax) ≫ s.1.2.2),
    by rw [← Category.assoc, ι₀_squareMax]; rfl,
    by rw [← Category.assoc, ι₁_squareMax, s.2.2]⟩

/-- The contraction of the basics over a basic. -/
def contract : BManifold.basicsOver σ ⊗ Δ[1] ⟶ BManifold.basicsOver σ where
  app k := ↾fun p => moveSimplex hσ k p.1 (yonedaEquiv.symm p.2)
  naturality k l θ := by
    refine ConcreteCategory.hom_ext _ _ fun p => Subtype.ext ?_
    refine Prod.ext (bscNerve.hom_ext ?_) (Prod.ext rfl ?_)
    · change lift (𝟙 _) (yonedaEquiv.symm ((Δ[1] : SSet.{1}).map θ p.2)) ≫
          SSet.stdSimplex.map θ.unop ▷ Δ[1] ≫ p.1.1.2.2 =
          SSet.stdSimplex.map θ.unop ≫ lift (𝟙 _) (yonedaEquiv.symm p.2) ≫ p.1.1.2.2
      rw [← Category.assoc, ← Category.assoc]
      refine congrArg (· ≫ p.1.1.2.2) ?_
      ext d x <;> rfl
    · change lift (fst _ _) (lift (fst _ _ ≫ yonedaEquiv.symm ((Δ[1] : SSet.{1}).map θ p.2))
            (snd _ _) ≫ squareMax) ≫ SSet.stdSimplex.map θ.unop ▷ Δ[1] ≫ p.1.1.2.2 =
          SSet.stdSimplex.map θ.unop ▷ Δ[1] ≫ lift (fst _ _)
            (lift (fst _ _ ≫ yonedaEquiv.symm p.2) (snd _ _) ≫ squareMax) ≫ p.1.1.2.2
      rw [← Category.assoc, ← Category.assoc]
      refine congrArg (· ≫ p.1.1.2.2) ?_
      ext d x <;> rfl

theorem ι₀_contract : ι₀ ≫ contract hσ = 𝟙 (BManifold.basicsOver σ) := by
  refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun a => Subtype.ext ?_)
  refine Prod.ext (bscNerve.hom_ext ?_) (Prod.ext rfl ?_)
  · refine Eq.trans ?_ a.2.1
    exact congrArg (· ≫ a.1.2.2) (by ext d x <;> rfl)
  · refine Eq.trans (congrArg (· ≫ a.1.2.2) ?_) (Category.id_comp _)
    ext d x
    · rfl
    · refine SSet.stdSimplex.objEquiv.injective
        (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_)))
      exact max_eq_right (Fin.zero_le _)

theorem ι₁_contract : ι₁ ≫ contract hσ =
    SSet.stdSimplex.isTerminalObj₀.from _ ≫ yonedaEquiv.symm (idOver hσ) := by
  refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun a => ?_)
  refine Subtype.ext (Prod.ext (bscNerve.hom_ext ?_) (Prod.ext SSet.stdSimplex.ext₀ ?_))
  · refine ((congrArg (· ≫ a.1.2.2) (?_ : _ = ι₁)).trans a.2.2).trans ?_
    · ext d x <;> rfl
    · exact congrArg (· ≫ σ) SSet.stdSimplex.ext₀
  · refine (congrArg (· ≫ a.1.2.2) (?_ : _ = fst _ _ ≫ ι₁)).trans ?_
    · ext d x
      · rfl
      · refine SSet.stdSimplex.objEquiv.injective
          (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_)))
        exact max_eq_left (Fin.le_last _)
    · rw [Category.assoc, a.2.2]
      refine (congrArg (fun w : SSet.stdSimplex.obj k.unop ⟶ Δ[0] => fst _ _ ≫ w ≫ σ)
        (SSet.stdSimplex.ext₀ (g := yonedaEquiv.symm
          ((SSet.stdSimplex.isTerminalObj₀.from _).app k a)))).trans ?_
      rfl

theorem contract_idOver {k : SimplexCategoryᵒᵖ} (θ : (Δ[0] : SSet.{1}).obj k)
    (e : SSet.stdSimplex.obj k.unop ⟶ Δ[1]) :
    moveSimplex hσ k ((yonedaEquiv.symm (idOver hσ)).app k θ) e =
      (yonedaEquiv.symm (idOver hσ)).app k θ := by
  let a := (yonedaEquiv.symm (idOver hσ)).app k θ
  have ha : a.1.2.2 = fst _ _ ≫ a.1.2.1 ≫ σ := rfl
  refine Subtype.ext (Prod.ext (bscNerve.hom_ext ?_) (Prod.ext rfl ?_))
  · change lift (𝟙 _) e ≫ a.1.2.2 = a.1.1 ≫ bscNerveι
    rw [ha, lift_fst_assoc, Category.id_comp]
    rfl
  · change lift (fst _ _) _ ≫ a.1.2.2 = a.1.2.2
    rw [ha, lift_fst_assoc]

/-- A map over the basics from the basics over a basic can take the identity to any object over
that basic. -/
theorem exists_lift_idOver (B : CategoryOfBasics) (b : B.carrier _⦋0⦌)
    (hb : B.toBsc.app (op ⦋0⦌) b = yonedaEquiv (liftBsc σ hσ)) :
    ∃ g : BManifold.basicsOver σ ⟶ B.carrier,
      g ≫ B.toBsc = BManifold.basicsOver.toBsc σ ∧ g.app (op ⦋0⦌) (idOver hσ) = b := by
  let A : (BManifold.basicsOver σ).Subcomplex :=
    SSet.Subcomplex.range (yonedaEquiv.symm (idOver hσ))
  let r : BManifold.basicsOver σ ⟶ (A : SSet.{1}) :=
    SSet.stdSimplex.isTerminalObj₀.from _ ≫ SSet.Subcomplex.toRange (yonedaEquiv.symm (idOver hσ))
  have hA : (A.ι ▷ Δ[1]) ≫ contract hσ = fst _ _ ≫ A.ι := by
    refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun p => ?_)
    obtain ⟨⟨_, θ, rfl⟩, e⟩ := p
    exact contract_idOver hσ θ (yonedaEquiv.symm e)
  have ha : SSet.const b ≫ B.toBsc =
      (A.unionProd (⊥ : (Δ[0] : SSet.{1}).Subcomplex)).ι ≫ fst _ _ ≫
        BManifold.basicsOver.toBsc σ := by
    refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun p => ?_)
    obtain ⟨⟨t, z⟩, hp⟩ := p
    rcases (SSet.Subcomplex.mem_unionProd_iff A _ _).1 hp with h | ⟨θ, hθ⟩
    · exact h.elim
    change B.toBsc.app k (B.carrier.map _ b) = (BManifold.basicsOver.toBsc σ).app k t
    rw [NatTrans.naturality_apply, hb]
    refine Eq.trans ?_ (congrArg ((BManifold.basicsOver.toBsc σ).app k) hθ)
    refine Eq.trans ?_ (NatTrans.naturality_apply (BManifold.basicsOver.toBsc σ) _ _).symm
    refine congrArg (fun η => bscNerve.map η (yonedaEquiv (liftBsc σ hσ))) ?_
    exact Quiver.Hom.unop_inj (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i =>
      Subsingleton.elim (α := Fin 1) _ _)))
  obtain ⟨L, hL, hL'⟩ := InfinityCat.exists_extension_of_deformation B.isRightFibration
    (BManifold.basicsOver.toBsc σ) r (contract hσ) (ι₀_contract hσ) (ι₁_contract hσ) hA
    (⊥ : (Δ[0] : SSet.{1}).Subcomplex) (SSet.const b) ha
  let g : BManifold.basicsOver σ ⟶ B.carrier :=
    lift (𝟙 _) (SSet.stdSimplex.isTerminalObj₀.from _) ≫ L
  refine ⟨g, by rw [Category.assoc, hL, lift_fst_assoc, Category.id_comp], ?_⟩
  let u : (Δ[0] : SSet.{1}) _⦋0⦌ := SSet.stdSimplex.objEquiv.symm (𝟙 _)
  have hmem : idOver hσ ∈ A.obj (op ⦋0⦌) :=
    ⟨u, Equiv.apply_symm_apply SSet.yonedaEquiv (idOver hσ)⟩
  refine (congrArg (fun z => L.app (op ⦋0⦌) (idOver hσ, z))
    (SSet.stdSimplex.objEquiv.injective (by ext i; simp) : _ = u)).trans ?_
  refine (ConcreteCategory.congr_hom (congr_app hL' (op ⦋0⦌))
    ⟨(idOver hσ, u), (SSet.Subcomplex.mem_unionProd_iff A _ _).2 (Or.inr hmem)⟩).trans ?_
  change B.carrier.map _ b = b
  rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from Subsingleton.elim _ _, op_id,
    CategoryTheory.Functor.map_id]
  rfl

end Contraction

/-- Every object of `B` gives a manifold on its basic, whose lift takes the identity of the basic
to the object: the basics over a basic contract onto the identity. -/
theorem exists_isBasic_of_object (B : CategoryOfBasics) (b : B.carrier _⦋0⦌) :
    ∃ (σ : SSet.stdSimplex.obj ⦋0⦌ ⟶ snglrNerve)
      (g : {g : BManifold.basicsOver σ ⟶ B.carrier //
        g ≫ B.toBsc = BManifold.basicsOver.toBsc σ})
      (s : (BManifold.basicsOver σ) _⦋0⦌),
      (⟨σ, g⟩ : BManifold B) ∈ BManifold.IsBasic B ∧ g.1.app (op ⦋0⦌) s = b ∧
        s.1.2.2 = fst _ _ ≫ σ ∧
        BManifold.space (⟨σ, g⟩ : BManifold B) = bscNerve.space (B.toBsc.app (op ⦋0⦌) b) := by
  let c : SSet.stdSimplex.obj ⦋0⦌ ⟶ bscNerve := yonedaEquiv.symm (B.toBsc.app (op ⦋0⦌) b)
  let σ : SSet.stdSimplex.obj ⦋0⦌ ⟶ snglrNerve := c ≫ bscNerveι
  have hσ : ∀ u, (snglrNerve.space (σ.app (op ⦋0⦌) u)).IsBasic := fun u =>
    ((c.app (op ⦋0⦌) u).obj ⟨⟨0⟩⟩).2
  have hc : liftBsc σ hσ = c := bscNerve.hom_ext rfl
  obtain ⟨g, hg, hgb⟩ := exists_lift_idOver hσ B b (by rw [hc, Equiv.apply_symm_apply])
  have hspace : snglrNerve.space (yonedaEquiv σ) = bscNerve.space (B.toBsc.app (op ⦋0⦌) b) := by
    rw [yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl
  exact ⟨σ, ⟨g, hg⟩, idOver hσ, hσ (SSet.stdSimplex.objEquiv.symm (𝟙 _)), hgb, rfl, hspace⟩

/-! ### Disks -/

/-- Every manifold on a basic is a disk. -/
theorem mem_disk_of_isBasic {B : CategoryOfBasics} {M : BManifold B}
    (h : M ∈ BManifold.IsBasic B) : M ∈ BManifold.IsDisk B :=
  ⟨PUnit, inferInstance, fun _ => Snglr.of M.space, fun _ => 𝟙 _,
    fun _ => h, fun i j hij => absurd (Subsingleton.elim i j) hij,
    (Set.iUnion_const _).trans (Set.range_id (α := M.space.carrier))⟩

/-- The manifold for all basics on a singular manifold, up to equality of its space. -/
theorem exists_allBasics_space (X : SnglrInfty) :
    ∃ M : BManifold allBasics, M.space = X.space := by
  obtain ⟨M, hM, -⟩ := existsUnique_allBasics X
  exact ⟨M, (congrArg snglrNerve.space hM).trans (snglrNerve.space_vertex X)⟩

/-- The empty space is a disk, the union of no basics. -/
theorem exists_empty_disk :
    ∃ M : BManifold allBasics, IsEmpty M.space.carrier ∧
      M ∈ BManifold.IsDisk allBasics := by
  obtain ⟨M, hM⟩ := exists_allBasics_space (Conical.emptySpace : SnglrInfty)
  have : IsEmpty M.space.carrier := by rw [hM]; exact inferInstanceAs (IsEmpty PEmpty)
  exact ⟨M, this, ⟨PEmpty, inferInstance, fun i => i.elim,
    fun i => i.elim, fun i => i.elim, fun i => i.elim, Set.ext fun x => isEmptyElim (α := M.space.carrier) x⟩⟩

/-- A point of a finite set as an embedding of the point. -/
def pointHom (k : Bool) : Snglr.of (Conical.euclidean 0) ⟶ Snglr.of (Conical.finiteSet Bool) :=
  let φ : BasicChart ConicallySmoothStructure (Conical.finiteSet Bool).toStratifiedSpace :=
    BasicChart.mapStr (fun _ => toStructure 1) (Conical.pointChart k)
  haveI : IsEmpty φ.link.carrier := inferInstanceAs (IsEmpty PEmpty)
  ⟨fun _ => k,
    isConicallySmoothOpenEmbedding_chart (Y := Conical.finiteSet Bool) (φ := φ)
      (Set.mem_image_of_mem (BasicChart.mapStr fun _ => toStructure 1)
        ((Conical.exists_finiteSet Bool).choose_spec ⟨k, rfl⟩))⟩

/-- Two points are a disk on no basic. -/
theorem exists_disk_not_isBasic :
    ∃ M : BManifold allBasics, M.space = Conical.finiteSet Bool ∧
      M ∈ BManifold.IsDisk allBasics ∧ M ∉ BManifold.IsBasic allBasics := by
  obtain ⟨M, hM⟩ := exists_allBasics_space (Conical.finiteSet Bool : SnglrInfty)
  refine ⟨M, hM, ?_, fun h => not_isBasic_twoPoints ?_⟩
  swap
  · have h' : M.space.IsBasic := h
    rwa [hM] at h'
  unfold BManifold.IsDisk
  rw [Set.mem_ofPred_eq, hM]
  refine ⟨Bool, inferInstance, fun _ => Snglr.of (Conical.euclidean 0), pointHom,
    fun _ => let ⟨φ, hφ, _, _, h⟩ := Conical.exists_chart_euclidean 0; ⟨φ, hφ, h⟩,
    fun i j hij => Set.disjoint_left.2 ?_, Set.eq_univ_of_forall fun k => ?_⟩
  · rintro _ ⟨_, rfl⟩ ⟨_, h⟩
    exact hij h.symm
  · exact Set.mem_iUnion.2 ⟨(k : Bool), (0 : EuclideanSpace ℝ (Fin 0)), rfl⟩

/-- The natural numbers are no disk: they have infinitely many components. -/
theorem naturals_not_mem_disk :
    ∃ M : BManifold allBasics, M.space = Conical.naturals ∧
      M ∉ BManifold.IsDisk allBasics := by
  obtain ⟨M, hM⟩ := exists_allBasics_space (Conical.naturals : SnglrInfty)
  refine ⟨M, hM, fun h => ?_⟩
  obtain ⟨ι, hι, U, f, hU, -, hcov⟩ := by
    unfold BManifold.IsDisk at h
    rw [Set.mem_ofPred_eq, hM] at h
    exact h
  let D := (Snglr.of (SnglrInfty.space (Conical.naturals : SnglrInfty))).toSpace.carrier
  have hD : DiscreteTopology D := inferInstanceAs (DiscreteTopology ℕ)
  have hfin : (⋃ i, Set.range (f i).1 : Set ℕ).Finite := Set.finite_iUnion fun i =>
    (@Conical.range_subsingleton_of_isBasic _ (hU i) D _ hD _ (f i).2.1.2.1.continuous).finite
  exact Set.infinite_univ (hcov ▸ hfin)

/-- The circle is no disk, although lines cover it: it is connected, compact and not a point. -/
theorem circle_not_mem_disk :
    ∃ M : BManifold allBasics, M.space = Conical.circle ∧
      M ∉ BManifold.IsDisk allBasics := by
  obtain ⟨M, hM⟩ := exists_allBasics_space (Conical.circle : SnglrInfty)
  refine ⟨M, hM, fun h => ?_⟩
  obtain ⟨ι, hι, U, f, hU, hdis, hcov⟩ := by
    unfold BManifold.IsDisk at h
    rw [Set.mem_ofPred_eq, hM] at h
    exact h
  let S (i : ι) : Set Circle := Set.range (f i).1
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hcov.symm ▸ Set.mem_univ (1 : Circle) : _ ∈ ⋃ i, S i)
  have ho : ∀ j, IsOpen (S j) := fun j => (f j).2.2.isOpen_range
  have hclosed : IsClosed (S i) := by
    refine ⟨?_⟩
    rw [show (S i)ᶜ = ⋃ (j : ι) (_ : j ≠ i), S j from ?_]
    · exact isOpen_biUnion fun j _ => ho j
    · ext z
      refine ⟨fun hz => ?_, fun hz => ?_⟩
      · obtain ⟨j, hj⟩ := Set.mem_iUnion.1 (hcov.symm ▸ Set.mem_univ z : _ ∈ ⋃ i, S i)
        exact Set.mem_iUnion₂.2 ⟨j, fun e => hz (e ▸ hj), hj⟩
      · obtain ⟨j, hji, hj⟩ := Set.mem_iUnion₂.1 hz
        exact Set.disjoint_left.1 (hdis hji) hj
  have : PreconnectedSpace Circle :=
    ⟨Set.range_eq_univ.2 (fun z => ⟨_, Circle.exp_arg z⟩) ▸
      isPreconnected_range Circle.exp.continuous⟩
  have huniv : S i = Set.univ := IsClopen.eq_univ ⟨hclosed, ho i⟩ ⟨1, hi⟩
  let e := ((f i).2.1.2.1.isEmbedding.toHomeomorphOfSurjective
    (Set.range_eq_univ.1 huniv) : (U i).toSpace.carrier ≃ₜ Circle)
  have hC : CompactSpace Circle := inferInstance
  have : CompactSpace (U i).toSpace.carrier := @Homeomorph.compactSpace _ _ _ _ hC e.symm
  have := Conical.subsingleton_of_isBasic_of_compact (hU i)
  have h1 : Circle.exp Real.pi = Circle.exp 0 := e.symm.injective (Subsingleton.elim _ _)
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h1
  have h2 : (1 : ℝ) = 2 * m := mul_right_cancel₀ Real.pi_ne_zero (by linarith)
  have h3 : (1 : ℤ) = 2 * m := by exact_mod_cast h2
  omega

/-! ### Restriction to the pieces -/

/-- Forgetting the lift is a right fibration, as the pullback of presheaves over `B` makes it. -/
theorem forget_rightFibration (B : CategoryOfBasics) :
    InfinityCat.IsRightFibration (BManifold.forget B) :=
  BManifold.forget_isRightFibration B

/-- A manifold restricts along every open embedding into its singular manifold, the forgetful
functor taking the morphism so obtained back to the embedding. -/
theorem exists_restriction {B : CategoryOfBasics} (M : BManifold B) {U : SnglrInfty}
    (φ : Quiver.Hom (V := SnglrInfty) U M.space) :
    ∃ e : (BManifold.mfld B) _⦋1⦌, (BManifold.mfld B).δ 0 e = M ∧
      (BManifold.forget B).app (op ⦋1⦌) e =
        (CoherentNerve.ofNerve SnglrInfty).app (op ⦋1⦌) (ComposableArrows.mk₁ φ) := by
  let q := BManifold.forget B
  let f : snglrNerve _⦋1⦌ :=
    (CoherentNerve.ofNerve SnglrInfty).app (op ⦋1⦌) (ComposableArrows.mk₁ φ)
  have hf : snglrNerve.δ 0 f = q.app _ M := by
    refine Eq.trans ?_ ((ofNerve_mk₀ _).trans (snglrNerve.vertex_space (q.app _ M)))
    exact (SSet.δ_naturality_apply (CoherentNerve.ofNerve SnglrInfty) (n := 0) 0 _).symm.trans
      (congrArg _ (ComposableArrows.ext₀ rfl))
  obtain ⟨σ, h₁, h₂⟩ := forget_rightFibration B 0 1 Fin.zero_lt_one
    ((Λ[1, (1 : Fin 2)] : (Δ[1] : SSet.{1}).Subcomplex).ι ≫ SSet.const M) (yonedaEquiv.symm f)
    (horn.hom_ext' fun j hj => by
      obtain rfl : j = 0 := by fin_cases j <;> simp_all
      apply SSet.yonedaEquiv.injective
      refine Eq.trans ?_ (hf.symm.trans ?_)
      · change SSet.yonedaEquiv ((horn.ι (1 : Fin 2) 0 hj ≫ Λ[1, (1 : Fin 2)].ι ≫ SSet.const M) ≫ q) = _
        rw [SSet.yonedaEquiv_comp]
        exact congrArg (q.app _) (yonedaEquiv_const M)
      · rw [horn.ι_ι_assoc, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply])
  refine ⟨yonedaEquiv σ, ?_, ?_⟩
  · rw [← stdSimplex.yonedaEquiv_δ_comp, ← horn.ι_ι (1 : Fin 2) 0 (by decide), Category.assoc, h₁]
    exact yonedaEquiv_const _
  · rw [← SSet.yonedaEquiv_comp, h₂, Equiv.apply_symm_apply]

/-- The disks are the finite disjoint unions of objects of `B`: the manifolds with finitely many
morphisms from manifolds on basics whose embeddings have disjoint images covering them. -/
theorem mem_disk_iff_union_of_objects {B : CategoryOfBasics} {M : BManifold B} :
    M ∈ BManifold.IsDisk B ↔
      ∃ (ι : Type) (_ : Finite ι) (e : ι → (BManifold.mfld B) _⦋1⦌) (N : ι → BManifold B)
        (f : ∀ i, Quiver.Hom (V := SnglrInfty) (N i).space M.space),
        (∀ i, N i ∈ BManifold.IsBasic B ∧ (BManifold.mfld B).δ 1 (e i) = N i ∧
          (BManifold.mfld B).δ 0 (e i) = M ∧ (BManifold.forget B).app (op ⦋1⦌) (e i) =
            (CoherentNerve.ofNerve SnglrInfty).app (op ⦋1⦌) (ComposableArrows.mk₁ (f i))) ∧
        Pairwise (fun i j =>
          Disjoint (Set.range fun x => (f i).1 (0, x)) (Set.range fun x => (f j).1 (0, x))) ∧
        ⋃ i, Set.range (fun x => (f i).1 (0, x)) = Set.univ := by
  constructor
  · rintro ⟨ι, hι, U, g, hU, hd, hc⟩
    have h : ∀ i, ∃ (e : (BManifold.mfld B) _⦋1⦌) (N : BManifold B)
        (f : Quiver.Hom (V := SnglrInfty) N.space M.space),
        (N ∈ BManifold.IsBasic B ∧ (BManifold.mfld B).δ 1 e = N ∧
          (BManifold.mfld B).δ 0 e = M ∧ (BManifold.forget B).app (op ⦋1⦌) e =
            (CoherentNerve.ofNerve SnglrInfty).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) ∧
          Set.range (fun x => f.1 (0, x)) = Set.range (g i).1 := by
      intro i
      let V : SnglrInfty := (U i).toSpace
      let φ : Quiver.Hom (V := SnglrInfty) V M.space :=
        ⟨fun z => (g i).1 z.2, (g i).2.isOpenEmbeddingFamily (Fin 0 → ℝ)⟩
      obtain ⟨e, he₀, he⟩ := exists_restriction M φ
      let N : BManifold B := (BManifold.mfld B).δ 1 e
      have hN : N.space = V := by
        refine (congrArg snglrNerve.space ?_).trans (snglrNerve.space_vertex V)
        refine (SSet.δ_naturality_apply (BManifold.forget B) 1 e).trans ?_
        refine (congrArg (snglrNerve.δ 1) he).trans ?_
        rw [← ofNerve_mk₀]
        exact (SSet.δ_naturality_apply (CoherentNerve.ofNerve SnglrInfty) (n := 0) 1 _).symm.trans
          (congrArg _ (ComposableArrows.ext₀ rfl))
      suffices ∀ Y : SnglrInfty, Y = V → ∃ f : Y ⟶ (M.space : SnglrInfty),
          ((BManifold.forget B).app (op ⦋1⦌) e =
            (CoherentNerve.ofNerve SnglrInfty).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) ∧
          Set.range (fun x => f.1 (0, x)) = Set.range (g i).1 by
        obtain ⟨f, hf, hr⟩ := this N.space hN
        exact ⟨e, N, f, ⟨show N.space.IsBasic from hN.symm ▸ hU i, rfl, he₀, hf⟩, hr⟩
      rintro _ rfl
      exact ⟨φ, he, rfl⟩
    choose e N f hf hr using h
    refine ⟨ι, hι, e, N, f, hf, fun i j hij => ?_, ?_⟩
    · exact (congrArg₂ Disjoint (hr i) (hr j)).mpr (hd hij)
    · exact (congrArg Set.iUnion (funext hr)).trans hc
  · rintro ⟨ι, _, e, N, f, hf, hd, hc⟩
    exact (BManifold.mem_isDisk_iff_of_cover N (fun i => (f i).1) (fun i => (f i).2) hd hc).2
      fun i => mem_disk_of_isBasic (hf i).1

/-- A disjoint union of finitely many manifolds, given by open embeddings, is a disk exactly when
all of them are, so the disks are closed under finite disjoint union and under summands. -/
theorem mem_disk_iff_summands {B : CategoryOfBasics} {Y : BManifold B} {κ : Type} [Finite κ]
    (X : κ → BManifold B) (f : ∀ i, Quiver.Hom (V := SnglrInfty) (X i).space Y.space)
    (hd : Pairwise fun i j =>
      Disjoint (Set.range fun x => (f i).1 (0, x)) (Set.range fun x => (f j).1 (0, x)))
    (hc : ⋃ i, Set.range (fun x => (f i).1 (0, x)) = Set.univ) :
    Y ∈ BManifold.IsDisk B ↔ ∀ i, X i ∈ BManifold.IsDisk B :=
  BManifold.mem_isDisk_iff_of_cover X (fun i => (f i).1) (fun i => (f i).2) hd hc

end BManifoldSanity

end
