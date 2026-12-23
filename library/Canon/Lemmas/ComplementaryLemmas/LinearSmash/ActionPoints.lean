import Canon.Lemmas.ComplementaryLemmas.FunctionSpectrum.Tested
import Canon.Lemmas.ComplementaryLemmas.LinearSmash.OfAction
import Canon.Lemmas.ComplementaryLemmas.LinearSmash.Points

/-!
# Actions on points and the tested topology

An action of the linear isometries on the points of any spectrum makes the spectrum with its tested
topology an `𝕃`-spectrum.

## Main definitions

* `ComplementaryLemmas.LinearSmash.PointAction.pointSystem`: the point system of an action.
* `ComplementaryLemmas.LinearSmash.PointAction.testedLSpectrum`: the `𝕃`-spectrum of an action, for the
  finer topology that is tested by compact Hausdorff spaces.
* `ComplementaryLemmas.LinearSmash.PointAction.toTested`: the map of point systems to its points.
-/

universe u

open CategoryTheory OnePoint Topology CoordinateFree FoundationalLemmas
open CoordinateFree.IndexingSet (mapIsometry)

noncomputable section

namespace ComplementaryLemmas.LinearSmash

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {X : Spectrum.{u, u} (IndexingSet.univ : IndexingSet U)}

namespace PointAction

/-- The action of an `𝕃`-spectrum. -/
def ofLSpectrum {𝕃 : LinearIsometriesMonad.{u, u} U} (M : LSpectrum 𝕃) : PointAction M.A where
  act k V := LSpectrum.act M k V
  act_base := SAlgebra.act_base M
  act_structureMap k V W h x a := (SAlgebra.actMap M k).hom.map_structureMap V W h (x, a)
  act_id := SAlgebra.act_id M
  act_act := SAlgebra.act_act M
  isThomFamily_act := LinearSmash.isThomFamily_act M

variable (α : PointAction X)

/-- An isometry acts continuously along compact Hausdorff spaces. -/
theorem continuous_act {K : Type u} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    (k : LinearIsometrySpace U U) {V : Level U} (x : C(K, X.obj.space V)) :
    Continuous fun l => α.act k V (x l) := by
  refine (((α.isThomFamily_act (.const K k) V x).continuous_thomValue fun _ => le_rfl).comp
    (OnePoint.continuous_coe.comp ((continuous_id.prodMk continuous_const).subtype_mk
      fun _ => zero_mem _ : Continuous fun l => (⟨(l, 0), zero_mem _⟩ :
        ThomBundle.Bundle (.const K k) V (mapIsometry k.toLinearIsometry V))))).congr fun l => ?_
  exact X.obj.structureMap_self _ _

/-- The point system of an action. -/
def pointSystem : PointSystem U where
  Point := Σ V : Level U, X.obj.space V
  level := Sigma.fst
  push := push X.obj
  act k x := ⟨mapIsometry k x.1, α.act ⟨k⟩ x.1 x.2⟩
  IsFamily {K} _ _ _ z := ∃ (V : Level U) (x : C(K, X.obj.space V)), ∀ k, z k = ⟨V, x k⟩
  nonempty := ⟨⟨zeroLevel, X.obj.base _⟩⟩
  level_push W a x := by
    obtain ⟨V, x⟩ := x
    by_cases h : V.1 ≤ W.1 ∧ a ∈ W.1 ⊓ V.1ᗮ
    · rw [push_of_mem _ h.1 x ⟨a, h.2⟩]
    · rw [push_of_not _ h x]
  push_self x := (push_of_mem X.obj le_rfl x.2 0).trans
    (congrArg (Sigma.mk x.1) (X.obj.structureMap_self x.1 x.2))
  level_act _ _ := rfl
  act_push k W a x := by
    obtain ⟨V, x⟩ := x
    by_cases h : V.1 ≤ W.1 ∧ a ∈ W.1 ⊓ V.1ᗮ
    · have h' := (mem_complement_iff k V W a).2 h
      rw [push_of_mem _ h.1 x ⟨a, h.2⟩]
      exact (congrArg (Sigma.mk (mapIsometry k W)) (α.act_structureMap ⟨k⟩ V W h.1 x
        (OnePoint.some ⟨a, h.2⟩))).trans (push_of_mem X.obj h'.1 (α.act ⟨k⟩ V x) ⟨k a, h'.2⟩).symm
    · rw [push_of_not _ h x]
      exact (congrArg (Sigma.mk (mapIsometry k W)) (α.act_base ⟨k⟩ W)).trans
          (push_of_not X.obj (mt (mem_complement_iff k V W a).1 h) _).symm
  act_one x := Sigma.ext (mapIsometry_one x.1) (α.act_id x.1 x.2)
  act_mul h k x := Sigma.ext (mapIsometry_mul h k x.1) (α.act_act ⟨h⟩ ⟨k⟩ x.1 x.2).symm
  isFamily_const x := ⟨x.1, .const _ x.2, fun _ => rfl⟩
  isFamily_comp := fun ⟨V, x, hx⟩ hf => ⟨V, x.comp ⟨_, hf⟩, fun _ => hx _⟩
  isFamily_act k := fun ⟨V, x, hx⟩ => ⟨mapIsometry k V, ⟨_, α.continuous_act ⟨k⟩ x⟩, fun l =>
    congrArg (fun y : Σ V : Level U, X.obj.space V =>
      (⟨mapIsometry k y.1, α.act ⟨k⟩ y.1 y.2⟩ : Σ V : Level U, X.obj.space V)) (hx l)⟩

theorem pointSystem_ofLSpectrum {𝕃 : LinearIsometriesMonad.{u, u} U} (M : LSpectrum 𝕃) :
    (ofLSpectrum M).pointSystem = LinearSmash.pointSystem M := rfl

theorem testedLevel_heq {V W : Level U} (h : V = W) {x : X.obj.space V} {y : X.obj.space W}
    (e : x ≍ y) : (⟨x⟩ : FunctionSpectrum.TestedLevel X V) ≍
      (⟨y⟩ : FunctionSpectrum.TestedLevel X W) := by
  subst h
  cases e
  rfl

/-- The action, for the finer topology that is tested by compact Hausdorff spaces. -/
def tested : PointAction (FunctionSpectrum.tested X) where
  act k V x := ⟨α.act k V x.val⟩
  act_base k V := FunctionSpectrum.TestedLevel.ext (α.act_base k V)
  act_structureMap k V W h x a :=
    FunctionSpectrum.TestedLevel.ext (α.act_structureMap k V W h x.val a)
  act_id V x := testedLevel_heq (mapIsometry_one V) (α.act_id V x.val)
  act_act g h V x := testedLevel_heq (mapIsometry_mul _ _ V).symm (α.act_act g h V x.val)
  isThomFamily_act t V x := FunctionSpectrum.continuous_testedLevel
    ((α.isThomFamily_act t V ⟨_, FunctionSpectrum.continuous_val.comp x.continuous⟩).congr
      fun q => by induction q using OnePoint.rec <;> rfl)

variable (𝕃 : LinearIsometriesMonad.{u, u} U)

/-- The `𝕃`-spectrum of an action, for the finer topology that is tested by compact Hausdorff
spaces. -/
def testedLSpectrum : LSpectrum 𝕃 :=
  α.tested.toLSpectrum (FunctionSpectrum.isTested_tested X) 𝕃

theorem isTested_testedLSpectrum : IsTested (α.testedLSpectrum 𝕃).A.obj :=
  FunctionSpectrum.isTested_tested X

/-- The points of a spectrum with an action, as points of its `𝕃`-spectrum. -/
def toTested : α.pointSystem ⟶ LinearSmash.pointSystem (α.testedLSpectrum 𝕃) where
  toFun x := ⟨x.1, ⟨x.2⟩⟩
  level_toFun _ := rfl
  toFun_push W a x := by
    obtain ⟨V, x⟩ := x
    by_cases h : V.1 ≤ W.1 ∧ a ∈ W.1 ⊓ V.1ᗮ
    · exact (congrArg (fun y : Σ V : Level U, X.obj.space V =>
        (⟨y.1, ⟨y.2⟩⟩ : Σ V : Level U, FunctionSpectrum.TestedLevel X V))
          (push_of_mem X.obj h.1 x ⟨a, h.2⟩)).trans
            (push_of_mem (FunctionSpectrum.tested X).obj h.1 ⟨x⟩ ⟨a, h.2⟩).symm
    · exact (congrArg (fun y : Σ V : Level U, X.obj.space V =>
        (⟨y.1, ⟨y.2⟩⟩ : Σ V : Level U, FunctionSpectrum.TestedLevel X V))
          (push_of_not X.obj h x)).trans (push_of_not (FunctionSpectrum.tested X).obj h ⟨x⟩).symm
  toFun_act k x := congrArg (Sigma.mk (mapIsometry k x.1))
    (α.tested.act_toLSpectrum (FunctionSpectrum.isTested_tested X) 𝕃 ⟨k⟩ x.1 ⟨x.2⟩).symm
  isFamily := fun ⟨V, x, hx⟩ => ⟨V, ⟨fun l => ⟨x l⟩,
    FunctionSpectrum.continuous_testedLevel x.continuous⟩, fun l =>
      congrArg (fun y : Σ V : Level U, X.obj.space V =>
        (⟨y.1, ⟨y.2⟩⟩ : Σ V : Level U, FunctionSpectrum.TestedLevel X V)) (hx l)⟩

end PointAction

theorem exists_mk_eq {F : Level U → Type u} (p : Σ V, F V) {W : Level U} (h : p.1 = W) :
    ∃ z, (⟨W, z⟩ : Σ V, F V) = p := by
  subst h
  exact ⟨p.2, rfl⟩

/-- A family of points of one level is continuous if it is one of the given families. -/
theorem continuous_of_isFamily {α : PointAction X} {K : Type u} [TopologicalSpace K]
    [CompactSpace K] [T2Space K] {V : Level U} {z : K → X.obj.space V}
    (h : α.pointSystem.IsFamily fun l => (⟨V, z l⟩ : Σ V : Level U, X.obj.space V)) :
    Continuous z := by
  obtain ⟨W, z', hz⟩ := h
  rcases isEmpty_or_nonempty K with h | ⟨⟨l⟩⟩
  · exact continuous_of_const fun l => h.elim l
  · obtain rfl : V = W := congrArg Sigma.fst (hz l)
    exact z'.continuous.congr fun l => (sigma_mk_injective (hz l)).symm

end ComplementaryLemmas.LinearSmash
