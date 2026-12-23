import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.WeakHom
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Instance.ObjectData
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Joint.PathLifts

/-!
# Duality data along maps of calculi

Maps which keep paths carry the data of folded duals of objects.  When the two ends of a
morphism have one image and their data have one image, and the image of the partner of the
morphism is degenerate up to a path with identity sides, then the image of the composite
`(B ⊗ c₁), (B ⊗ σM ⊗ A), (e₁ ⊗ A)` is degenerate up to a path with identity sides.

## Main definitions and results

* `HigherCat.PointedMorita.ObjectDuals.map`
* `HigherCat.PointedMorita.PathClass.HasUnitPath.exists_path_long_map`
-/

universe u

open CategoryTheory Simplicial

namespace HigherCat.PointedMorita

open SquareData

variable {C D : SquareCalculus.{u}} {P : PathClass C} {Q : PathClass D}
  (F : C.toSquareData.Hom D.toSquareData)

/-- Maps keeping paths carry unit composites up to paths. -/
theorem PathClass.HasUnitPath.map (hF : ∀ {n : ℕ} {f : C.Mor n}, P.IsPath f → Q.IsPath (F.mor f))
    {x : C.Ob 0} {h₁ h₂ : C.Ob 1} (h : P.HasUnitPath x h₁ h₂) :
    Q.HasUnitPath (F.ob x) (F.ob h₁) (F.ob h₂) := by
  obtain ⟨K, κ, k₁, k₂, hs, ht, hκ, h₀, h₁'⟩ := h
  exact ⟨F.ob K, F.mor κ, by rw [← F.ob_res, k₁], by rw [← F.ob_res, k₂],
    by rw [F.src_mor, hs, F.ob_res], by rw [F.tgt_mor, ht, F.ob_deg], hF hκ,
    by rw [← F.mor_resM, h₀, F.mor_one], by rw [← F.mor_resM, h₁', F.mor_one]⟩

variable (hF : ∀ {n : ℕ} {f : C.Mor n}, P.IsPath f → Q.IsPath (F.mor f))

/-- The image of the companions at an object. -/
def ObjectCompanions.map {B : C.Ob 0} (L : ObjectCompanions P B) :
    ObjectCompanions Q (F.ob B) where
  σB := F.ob L.σB
  e := F.mor L.e
  c := F.mor L.c
  src_e := by rw [F.src_mor, L.src_e, F.ob_ten]
  tgt_e := by rw [F.tgt_mor, L.tgt_e, F.ob_unit]
  src_c := by rw [F.src_mor, L.src_c, F.ob_unit]
  tgt_c := by rw [F.tgt_mor, L.tgt_c, F.ob_ten]
  e₁ := F.ob L.e₁
  c₁ := F.ob L.c₁
  b := F.mor L.b
  b' := F.mor L.b'
  bc := F.mor L.bc
  bc' := F.mor L.bc'
  src_b := by rw [F.src_mor, L.src_b]
  tgt_b := by rw [F.tgt_mor, L.tgt_b, F.ob_unit]
  b₀ := by rw [← F.mor_resM, L.b₀]
  b₁ := by rw [← F.mor_resM, L.b₁, F.mor_one, F.ob_unit]
  src_b' := by rw [F.src_mor, L.src_b', F.ob_deg, F.ob_ten]
  tgt_b' := by rw [F.tgt_mor, L.tgt_b']
  b'₀ := by rw [← F.mor_resM, L.b'₀, F.mor_one, F.ob_ten]
  b'₁ := by rw [← F.mor_resM, L.b'₁]
  src_bc := by rw [F.src_mor, L.src_bc]
  tgt_bc := by rw [F.tgt_mor, L.tgt_bc, F.ob_deg, F.ob_ten]
  bc₀ := by rw [← F.mor_resM, L.bc₀]
  bc₁ := by rw [← F.mor_resM, L.bc₁, F.mor_one, F.ob_ten]
  src_bc' := by rw [F.src_mor, L.src_bc', F.ob_unit]
  tgt_bc' := by rw [F.tgt_mor, L.tgt_bc']
  bc'₀ := by rw [← F.mor_resM, L.bc'₀, F.mor_one, F.ob_unit]
  bc'₁ := by rw [← F.mor_resM, L.bc'₁]
  pasting_b h := by
    obtain ⟨j, k, hj, e⟩ := L.pasting_b (by rw [L.tgt_b', L.src_b])
    refine ⟨F.mor j, by rw [← F.mor_degM, F.tgt_mor, F.src_mor, k], F.isIso_mor hj, ?_⟩
    rw [← F.mor_comp _ _ (by rw [L.tgt_b', L.src_b]), e, F.mor_comp]
    exact D.comp_congr (F.mor_degM _) rfl _
  pasting_bc h := by
    obtain ⟨i, k, hi, e⟩ := L.pasting_bc (by rw [L.tgt_bc', L.src_bc])
    refine ⟨F.mor i, by rw [← F.mor_degM, F.tgt_mor, F.src_mor, k], F.isIso_mor hi, ?_⟩
    rw [← F.mor_comp _ _ (by rw [L.tgt_bc', L.src_bc]), e, F.mor_comp]
    exact D.comp_congr rfl (F.mor_degM _) _
  hasUnitPath := by
    have h := L.hasUnitPath.map F hF
    rwa [F.ob_ten, F.ob_ten, F.ob_deg] at h

/-- The image of the duals at an object. -/
def ObjectDuals.map {B : C.Ob 0} (L : ObjectDuals P B) : ObjectDuals Q (F.ob B) where
  toObjectCompanions := L.toObjectCompanions.map F hF
  yanking h := by
    have hC : C.tgt (C.tenM (C.one B) L.c) = C.src (C.tenM L.e (C.one B)) := by
      rw [C.tgt_tenM, C.src_tenM, C.tgt_one, C.src_one, L.tgt_c, L.src_e, C.ten_assoc]
    have e := congrArg F.mor (L.yanking hC)
    rw [F.mor_comp, F.mor_one] at e
    exact (D.comp_congr (by rw [F.mor_tenM, F.mor_one]; rfl) (by rw [F.mor_tenM, F.mor_one]; rfl)
      _).trans e
  yanking' h := by
    have hC : C.tgt (C.tenM L.c (C.one L.σB)) = C.src (C.tenM (C.one L.σB) L.e) := by
      rw [C.tgt_tenM, C.src_tenM, C.tgt_one, C.src_one, L.tgt_c, L.src_e, C.ten_assoc]
    have e := congrArg F.mor (L.yanking' hC)
    rw [F.mor_comp, F.mor_one] at e
    exact (D.comp_congr (by rw [F.mor_tenM, F.mor_one]; rfl) (by rw [F.mor_tenM, F.mor_one]; rfl)
      _).trans e

omit hF in
/-- The image of the composite `(B ⊗ c₁), (B ⊗ σM ⊗ A), (e₁ ⊗ A)` is degenerate up to a path
with identity sides. -/
theorem PathClass.HasUnitPath.exists_path_long_map (hQ : Q.HasLifts) {a s : D.Ob 0}
    {c₁ e₁ : D.Ob 1}
    (hK : Q.HasUnitPath a (D.ten (D.deg 1 a) c₁) (D.ten e₁ (D.deg 1 a))) {A B : C.Ob 0}
    (hA : F.ob A = a) (hB : F.ob B = a) {cA eB σM : C.Ob 1} (hc : F.ob cA = c₁)
    (he : F.ob eB = e₁) {k : D.Mor 1} (hk : Q.IsPath k) (ks : D.src k = F.ob σM)
    (kt : D.tgt k = D.deg 1 s) (k₀ : D.resM (vtx ![0]) k = D.one s)
    (k₁ : D.resM (vtx ![1]) k = D.one s) {R : C.Ob 3}
    (r₁ : C.res (vtx ![0, 1]) R = C.ten (C.deg 1 B) cA)
    (r₂ : C.res (vtx ![1, 2]) R = C.ten (C.deg 1 B) (C.ten σM (C.deg 1 A)))
    (r₃ : C.res (vtx ![2, 3]) R = C.ten eB (C.deg 1 A)) :
    ∃ q, Q.IsPath q ∧ D.src q = F.ob (C.res (vtx ![0, 3]) R) ∧ D.tgt q = D.deg 1 a ∧
      D.resM (vtx ![0]) q = D.one a ∧ D.resM (vtx ![1]) q = D.one a := by
  have hside : ∀ v : ⦋0⦌ ⟶ ⦋1⦌, D.resM v k = D.one s →
      D.resM v (D.tenM (D.one (D.deg 1 a)) (D.tenM k (D.one (D.deg 1 a)))) =
        D.one (D.ten a (D.ten s a)) := fun v hv => by
    rw [D.resM_tenM, D.resM_tenM, D.resM_one, D.res_deg, D.deg_zero, hv, D.tenM_one, D.tenM_one]
  obtain ⟨q, hq, qs, qt, q₀, q₁⟩ := hK.exists_path_long hQ (Q := F.ob R)
    (y := D.ten a (D.ten s a))
    (μ := D.tenM (D.one (D.deg 1 a)) (D.tenM k (D.one (D.deg 1 a))))
    (by rw [← F.ob_res, r₁, F.ob_ten, F.ob_deg, hB, hc])
    (by rw [← F.ob_res, r₃, F.ob_ten, F.ob_deg, hA, he])
    (Q.isPath_tenM (Q.isPath_one _) (Q.isPath_tenM hk (Q.isPath_one _)))
    (by rw [D.src_tenM, D.src_tenM, D.src_one, ks, ← F.ob_res, r₂, F.ob_ten, F.ob_ten, F.ob_deg,
      F.ob_deg, hA, hB])
    (by rw [D.tgt_tenM, D.tgt_tenM, D.tgt_one, kt, deg, deg, deg, D.res_ten, D.res_ten])
    (hside _ k₀) (hside _ k₁)
  exact ⟨q, hq, qs.trans (F.ob_res _ _).symm, qt, q₀, q₁⟩

end HigherCat.PointedMorita
