import Canon.Lemmas.DerivedGeometry.AnimatedDG.SphereFilling
import Canon.Lemmas.DerivedGeometry.LinearColimit.DiagramComplex
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.AlgebraicTopology.DoldKan.Degeneracies
import Mathlib.AlgebraicTopology.DoldKan.Decomposition

/-!
# Simplices without faces and cycles of the normalised complex

In the simplicial module of a diagram the simplices without faces give exactly the classes of the
normalised complex: the projection of the Dold-Kan correspondence lifts the cycles and the
boundaries.

* `DerivedGeometry.diagramModuleGroup p W`: the underlying simplicial group.
* `DerivedGeometry.exists_hasNoFaces_proj`: cycles lift to simplices without faces.
* `DerivedGeometry.exists_face_zero_of_proj`: boundaries lift to null simplices.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialObject
open AlgebraicTopology AlgebraicTopology.DoldKan
open AlgebraicTopology.AlternatingFaceMapComplex (objD)

noncomputable section

namespace DerivedGeometry

variable {𝔄 : Type} [Category.{u} 𝔄] {K : SSet.{u}} (p : K ⟶ nerve 𝔄) {k : Type u} [Field k]
  (W : 𝔄 ⥤ ModuleCat.{u} k)

/-- The simplicial group of a diagram of modules. -/
def diagramModuleGroup : SimplicialObject AddCommGrpCat.{u} where
  obj d := AddCommGrpCat.of (DiagramBasis p W d →₀ k)
  map θ := AddCommGrpCat.ofHom (diagramModuleMap p W θ).toAddMonoidHom
  map_id d := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun a => by
    exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom ((diagramModuleChains p W).map_id d)) a
  map_comp θ θ' := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun a => by
    exact LinearMap.congr_fun
      (congrArg ModuleCat.Hom.hom ((diagramModuleChains p W).map_comp θ θ')) a

/-- The projection onto the normalised part. -/
def diagramPInfty (n : ℕ) :
    (DiagramBasis p W (op ⦋n⦌) →₀ k) →ₗ[k] DiagramBasis p W (op ⦋n⦌) →₀ k :=
  ((PInfty (X := diagramModuleChains p W)).f n).hom

theorem diagramPInfty_σ {n : ℕ} (j : Fin (n + 1)) (a : DiagramBasis p W (op ⦋n⦌) →₀ k) :
    diagramPInfty p W (n + 1) (diagramModuleMap p W (SimplexCategory.σ j).op a) = 0 :=
  LinearMap.congr_fun
    (congrArg ModuleCat.Hom.hom (σ_comp_PInfty (diagramModuleChains p W) j)) a

theorem diagramPInfty_sect_proj {n : ℕ} (a : DiagramBasis p W (op ⦋n⦌) →₀ k) :
    diagramPInfty p W n (diagramSect p W n (diagramProj p W n a)) = diagramPInfty p W n a := by
  suffices h : diagramPInfty p W n ∘ₗ (diagramSect p W n ∘ₗ diagramProj p W n) =
      diagramPInfty p W n from LinearMap.congr_fun h a
  refine diagramChains_hom_ext p W fun σ v => ?_
  simp only [LinearMap.comp_apply]
  by_cases h : σ ∈ K.degenerate n
  · rw [diagramProj_incl_eq_zero p W h v, map_zero, map_zero]
    cases n with
    | zero => simp at h
    | succ n =>
      obtain ⟨j, b, hb⟩ := exists_σ_eq_incl p W h v
      rw [← hb, diagramPInfty_σ]
  · exact congrArg _ (diagramSect_proj_incl p W h v)

/-- The projection changes nothing off the degenerate simplices. -/
theorem diagramProj_PInfty {n : ℕ} (a : DiagramBasis p W (op ⦋n⦌) →₀ k) :
    diagramProj p W n (diagramPInfty p W n a) = diagramProj p W n a := by
  cases n with
  | zero => rfl
  | succ n =>
    have h := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (PInfty_f_add_QInfty_f (X := diagramModuleChains p W) (n + 1))) a
    refine Eq.trans ?_ (congrArg (diagramProj p W (n + 1)) h)
    refine Eq.trans ?_ (map_add (diagramProj p W (n + 1)) (diagramPInfty p W (n + 1) a) _).symm
    refine (add_zero _).symm.trans (congrArg (diagramProj p W (n + 1) _ + ·) ?_)
    have hQ : ((QInfty (X := diagramModuleChains p W)).f (n + 1) : _ ⟶ _) =
        ∑ i : Fin (n + 1) with i.val < n + 1, (P i).f (n + 1) ≫
          (diagramModuleChains p W).δ i.rev.succ ≫ (diagramModuleChains p W).σ (Fin.rev i) :=
      (QInfty_f (n + 1)).trans (decomposition_Q n (n + 1))
    refine ((congrArg (fun f : _ ⟶ _ => diagramProj p W (n + 1) (ModuleCat.Hom.hom f a)) hQ).trans
      ?_).symm
    let ev : ((diagramModuleChains p W) _⦋n + 1⦌ ⟶ (diagramModuleChains p W) _⦋n + 1⦌) →+
        (DiagramModuleCell p W (n + 1) →₀ k) :=
      AddMonoidHom.mk' (fun g => diagramProj p W (n + 1) (g.hom a)) fun g g' =>
        map_add (diagramProj p W (n + 1)) (g.hom a) (g'.hom a)
    exact (map_sum ev _ _).trans (Finset.sum_eq_zero fun i _ => diagramProj_σ p W _ _)

/-- The projection has its higher faces zero. -/
theorem δ_diagramPInfty {n : ℕ} {j : Fin (n + 2)} (hj : j ≠ 0)
    (a : DiagramBasis p W (op ⦋n + 1⦌) →₀ k) :
    (diagramModuleGroup p W).δ j (diagramPInfty p W (n + 1) a) = 0 := by
  obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 hj
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (HigherFacesVanish.of_P (X := diagramModuleChains p W) (n + 1) n i (by omega))) a

theorem diagramD_PInfty {n : ℕ} (a : DiagramBasis p W (op ⦋n + 1⦌) →₀ k) :
    diagramD p W n (diagramPInfty p W (n + 1) a) = diagramPInfty p W n (diagramD p W n a) := by
  have h := (PInfty (X := diagramModuleChains p W)).comm (n + 1) n
  simp only [AlternatingFaceMapComplex.obj_d_eq] at h
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) a

/-- An element whose higher faces vanish is fixed by the projection. -/
theorem diagramPInfty_eq_self {n : ℕ} {a : DiagramBasis p W (op ⦋n + 1⦌) →₀ k}
    (ha : ∀ j : Fin (n + 2), j ≠ 0 → (diagramModuleGroup p W).δ j a = 0) :
    diagramPInfty p W (n + 1) a = a := by
  let φ : ModuleCat.of k k ⟶ (diagramModuleChains p W) _⦋n + 1⦌ :=
    ModuleCat.ofHom (LinearMap.toSpanSingleton k (DiagramBasis p W (op ⦋n + 1⦌) →₀ k) a)
  have hφ : HigherFacesVanish (n + 1) φ := fun j _ =>
    ModuleCat.hom_ext (LinearMap.ext_ring (by
      show diagramModuleMap p W (SimplexCategory.δ j.succ).op ((1 : k) • a) = 0
      rw [one_smul]
      exact ha _ (Fin.succ_ne_zero j)))
  have h := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hφ.comp_P_eq_self) (1 : k)
  refine Eq.trans ?_ ((show _ = (1 : k) • a from h).trans (one_smul k a))
  exact (congrArg (diagramPInfty p W (n + 1)) (one_smul k a)).symm

theorem diagramD_of_faces {n : ℕ} {a : DiagramBasis p W (op ⦋n + 1⦌) →₀ k}
    (ha : ∀ j : Fin (n + 2), j ≠ 0 → (diagramModuleGroup p W).δ j a = 0) :
    diagramD p W n a = (diagramModuleGroup p W).δ 0 a := by
  rw [diagramD_apply, Finset.sum_eq_single (0 : Fin (n + 2))
    (fun j _ hj => by
      rw [show diagramModuleMap p W (SimplexCategory.δ j).op a = 0 from ha j hj, smul_zero])
    (fun h => absurd (Finset.mem_univ _) h), Fin.val_zero, pow_zero, one_smul]
  rfl

/-- The part on nondegenerate simplices of a simplex without faces is a cycle. -/
theorem diagramCellD_proj_of_hasNoFaces {n : ℕ} {a : DiagramBasis p W (op ⦋n + 1⦌) →₀ k}
    (ha : HasNoFaces (A := diagramModuleGroup p W) (n := n + 1) a) :
    diagramCellD p W n (diagramProj p W (n + 1) a) = 0 := by
  refine (diagramCellD_proj p W a).trans ((congrArg (diagramProj p W n) ?_).trans (map_zero _))
  exact (diagramD_of_faces p W fun j _ => ha j).trans (ha 0)

/-- Every cycle of positive dimension lifts to a simplex without faces. -/
theorem exists_hasNoFaces_proj {n : ℕ} (z : DiagramModuleCell p W (n + 1) →₀ k)
    (hz : diagramCellD p W n z = 0) :
    ∃ a : DiagramBasis p W (op ⦋n + 1⦌) →₀ k,
      HasNoFaces (A := diagramModuleGroup p W) (n := n + 1) a ∧
        diagramProj p W (n + 1) a = z := by
  refine ⟨diagramPInfty p W (n + 1) (diagramSect p W (n + 1) z), fun j => ?_,
    (diagramProj_PInfty p W _).trans (LinearMap.congr_fun (diagramProj_diagramSect p W _) z)⟩
  rcases eq_or_ne j 0 with rfl | hj
  · refine (diagramD_of_faces p W fun l hl => δ_diagramPInfty p W hl _).symm.trans ?_
    rw [diagramD_PInfty, ← diagramPInfty_sect_proj,
      show diagramProj p W n (diagramD p W n (diagramSect p W (n + 1) z)) = 0 from hz]
    simp only [map_zero]
    rfl
  · exact δ_diagramPInfty p W hj _

/-- A simplex without faces whose part on nondegenerate simplices bounds is null. -/
theorem exists_face_zero_of_proj {n : ℕ} {a : DiagramBasis p W (op ⦋n⦌) →₀ k}
    (ha : HasNoFaces (A := diagramModuleGroup p W) (n := n) a)
    (w : DiagramModuleCell p W (n + 1) →₀ k) (hw : diagramCellD p W n w = diagramProj p W n a) :
    ∃ b : DiagramBasis p W (op ⦋n + 1⦌) →₀ k,
      (diagramModuleGroup p W).δ 0 b = a ∧
        ∀ j : Fin (n + 2), j ≠ 0 → (diagramModuleGroup p W).δ j b = 0 := by
  refine ⟨diagramPInfty p W (n + 1) (diagramSect p W (n + 1) w), ?_,
    fun j hj => δ_diagramPInfty p W hj _⟩
  refine (diagramD_of_faces p W fun l hl => δ_diagramPInfty p W hl _).symm.trans ?_
  rw [diagramD_PInfty, ← diagramPInfty_sect_proj,
    show diagramProj p W n (diagramD p W n (diagramSect p W (n + 1) w)) = diagramProj p W n a from
      hw, diagramPInfty_sect_proj]
  cases n with
  | zero => rfl
  | succ n => exact diagramPInfty_eq_self p W fun j _ => ha j

end DerivedGeometry
