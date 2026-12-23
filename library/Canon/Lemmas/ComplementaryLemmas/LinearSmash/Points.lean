import Canon.Lemmas.ComplementaryLemmas.LinearSmash.PointSystem
import Canon.Lemmas.FoundationalLemmas.SAlgebra.ActionLaws

/-!
# The point system of an `𝕃`-spectrum

## Main definitions

* `ComplementaryLemmas.LinearSmash.points`: the points of an `𝕃`-spectrum with their levels, the structure
  maps, the action of the isometries and the continuous families, as a functor.
-/

universe u

open CategoryTheory CoordinateFree
open CoordinateFree.IndexingSet (mapIsometry)

noncomputable section

namespace ComplementaryLemmas.LinearSmash

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- The value of the structure map of a prespectrum at a point of any level and a vector; the base
point if the vector is not one of the complement. -/
def push (X : Prespectrum.{u, u} (IndexingSet.univ : IndexingSet U)) (W : Level U) (a : U)
    (x : Σ V : Level U, X.space V) : Σ V : Level U, X.space V :=
  open scoped Classical in
  if h : x.1.1 ≤ W.1 ∧ a ∈ W.1 ⊓ x.1.1ᗮ then
    ⟨W, X.structureMap x.1 W h.1 (x.2, OnePoint.some ⟨a, h.2⟩)⟩
  else ⟨W, X.base W⟩

theorem push_of_mem (X : Prespectrum.{u, u} (IndexingSet.univ : IndexingSet U)) {V W : Level U}
    (h : V.1 ≤ W.1) (x : X.space V) (a : ↥(W.1 ⊓ V.1ᗮ)) :
    push X W a ⟨V, x⟩ = ⟨W, X.structureMap V W h (x, OnePoint.some a)⟩ :=
  dif_pos ⟨h, a.2⟩

theorem push_of_not (X : Prespectrum.{u, u} (IndexingSet.univ : IndexingSet U)) {V W : Level U}
    {a : U} (h : ¬(V.1 ≤ W.1 ∧ a ∈ W.1 ⊓ V.1ᗮ)) (x : X.space V) :
    push X W a ⟨V, x⟩ = ⟨W, X.base W⟩ :=
  dif_neg h

theorem map_push {X Y : Prespectrum.{u, u} (IndexingSet.univ : IndexingSet U)} (f : X ⟶ Y)
    (W : Level U) (a : U) (x : Σ V : Level U, X.space V) :
    (⟨(push X W a x).1, f.map _ (push X W a x).2⟩ : Σ V : Level U, Y.space V) =
      push Y W a ⟨x.1, f.map x.1 x.2⟩ := by
  obtain ⟨V, x⟩ := x
  by_cases h : V.1 ≤ W.1 ∧ a ∈ W.1 ⊓ V.1ᗮ
  · rw [push_of_mem X h.1 x ⟨a, h.2⟩]
    exact (congrArg (Sigma.mk W) (f.map_structureMap V W h.1 (x, OnePoint.some ⟨a, h.2⟩))).trans
      (push_of_mem Y h.1 (f.map V x) ⟨a, h.2⟩).symm
  · rw [push_of_not X h x]
    exact (congrArg (Sigma.mk W) (f.map_base W)).trans (push_of_not Y h (f.map V x)).symm

/-- A vector is in the complement of two levels exactly if its image is in that of the images. -/
theorem mem_complement_iff (k : U →ₗᵢ[ℝ] U) (V W : Level U) (a : U) :
    ((mapIsometry k V).1 ≤ (mapIsometry k W).1 ∧
      k a ∈ (mapIsometry k W).1 ⊓ (mapIsometry k V).1ᗮ) ↔ V.1 ≤ W.1 ∧ a ∈ W.1 ⊓ V.1ᗮ := by
  refine and_congr (Submodule.map_le_map_iff_of_injective k.injective V.1 W.1)
    (and_congr mem_mapIsometry ?_)
  refine ⟨fun h v hv => (k.inner_map_map v a).symm.trans (h _ ⟨v, hv, rfl⟩), ?_⟩
  rintro h _ ⟨v, hv, rfl⟩
  exact (k.inner_map_map v a).trans (h v hv)

variable {𝕃 : LinearIsometriesMonad.{u, u} U}

/-- The action of an isometry on the points of an `𝕃`-spectrum. -/
def actPoint (M : LSpectrum 𝕃) (k : U →ₗᵢ[ℝ] U) (x : Σ V : Level U, M.A.obj.space V) :
    Σ V : Level U, M.A.obj.space V :=
  ⟨mapIsometry k x.1, LSpectrum.act M ⟨k⟩ x.1 x.2⟩

/-- The point system of an `𝕃`-spectrum. -/
def pointSystem (M : LSpectrum 𝕃) : PointSystem U where
  Point := Σ V : Level U, M.A.obj.space V
  level := Sigma.fst
  push := push M.A.obj
  act := actPoint M
  IsFamily {K} _ _ _ z := ∃ (V : Level U) (x : C(K, M.A.obj.space V)), ∀ k, z k = ⟨V, x k⟩
  nonempty := ⟨⟨zeroLevel, M.A.obj.base _⟩⟩
  level_push W a x := by
    obtain ⟨V, x⟩ := x
    by_cases h : V.1 ≤ W.1 ∧ a ∈ W.1 ⊓ V.1ᗮ
    · rw [push_of_mem _ h.1 x ⟨a, h.2⟩]
    · rw [push_of_not _ h x]
  push_self x := (push_of_mem M.A.obj le_rfl x.2 0).trans
    (congrArg (Sigma.mk x.1) (M.A.obj.structureMap_self x.1 x.2))
  level_act _ _ := rfl
  act_push k W a x := by
    obtain ⟨V, x⟩ := x
    by_cases h : V.1 ≤ W.1 ∧ a ∈ W.1 ⊓ V.1ᗮ
    · have h' := (mem_complement_iff k V W a).2 h
      rw [push_of_mem _ h.1 x ⟨a, h.2⟩]
      exact (congrArg (Sigma.mk (mapIsometry k W))
        (FoundationalLemmas.SAlgebra.act_structureMap_apply
          M ⟨k⟩ h.1 x ⟨a, h.2⟩ ⟨k a, h'.2⟩ rfl)).trans
          (push_of_mem M.A.obj h'.1 (LSpectrum.act M ⟨k⟩ V x) ⟨k a, h'.2⟩).symm
    · rw [push_of_not _ h x]
      exact (congrArg (Sigma.mk (mapIsometry k W))
        (FoundationalLemmas.SAlgebra.act_base M ⟨k⟩ W)).trans
          (push_of_not M.A.obj (mt (mem_complement_iff k V W a).1 h) _).symm
  act_one x := Sigma.ext (mapIsometry_one x.1) (FoundationalLemmas.SAlgebra.act_id M x.1 x.2)
  act_mul h k x := Sigma.ext (mapIsometry_mul h k x.1)
    (FoundationalLemmas.SAlgebra.act_act M ⟨h⟩ ⟨k⟩ x.1 x.2).symm
  isFamily_const x := ⟨x.1, .const _ x.2, fun _ => rfl⟩
  isFamily_comp := fun ⟨V, x, hx⟩ hf => ⟨V, x.comp ⟨_, hf⟩, fun _ => hx _⟩
  isFamily_act k := fun ⟨V, x, hx⟩ => ⟨mapIsometry k V, (LSpectrum.act M ⟨k⟩ V).comp x,
    fun l => congrArg (actPoint M k) (hx l)⟩

/-- Maps of `𝕃`-spectra commute with the action. -/
theorem map_act {M N : LSpectrum 𝕃} (φ : M ⟶ N) (k : LinearIsometrySpace U U) (V : Level U)
    (x : M.A.obj.space V) :
    φ.f.hom.map _ (LSpectrum.act M k V x) = LSpectrum.act N k V (φ.f.hom.map V x) :=
  (congrArg (fun ψ : 𝕃.toMonad.obj M.A ⟶ N.A => ψ.hom.map (mapIsometry k.toLinearIsometry V)
    (((𝕃.ι M.A).hom k).map V x)) φ.h).symm.trans (congrArg (N.a.hom.map _) (𝕃.map_ι φ.f k V x))

/-- The function on points of a map of `𝕃`-spectra. -/
def mapPoint {M N : LSpectrum 𝕃} (φ : M ⟶ N) (x : Σ V : Level U, M.A.obj.space V) :
    Σ V : Level U, N.A.obj.space V :=
  ⟨x.1, φ.f.hom.map x.1 x.2⟩

variable (𝕃) in
/-- The point system of an `𝕃`-spectrum, as a functor. -/
def points : LSpectrum 𝕃 ⥤ PointSystem U where
  obj := pointSystem
  map φ :=
    { toFun := mapPoint φ
      level_toFun := fun _ => rfl
      toFun_push := map_push φ.f.hom
      toFun_act := fun k x => congrArg (Sigma.mk (mapIsometry k x.1)) (map_act φ ⟨k⟩ x.1 x.2)
      isFamily := fun ⟨V, x, hx⟩ => ⟨V, (φ.f.hom.map V).comp x, fun l =>
        congrArg (mapPoint φ) (hx l)⟩ }

end ComplementaryLemmas.LinearSmash
