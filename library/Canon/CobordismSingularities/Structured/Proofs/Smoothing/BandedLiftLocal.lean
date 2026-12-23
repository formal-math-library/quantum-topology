import Canon.CobordismSingularities.Structured.Proofs.Smoothing.BandedField
import Canon.CobordismSingularities.Structured.Proofs.Smoothing.SmoothAlongBase
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.PreimageSubmanifold

/-!
# Banded fields and lifts along a base, over a box

Over a product of open sets of the base and of the parameters on which the width is bounded below
by a constant, a banded family smooth along the base becomes, with a line added, a banded family
over the parameters with the base as one more stratum, deeper than all others, in the band of the
line.  Its banded fields have values without components along the line and the base, so they give
a field of projections with lifts of the tangent vectors of the base.

## Main definitions

* `StrataCoords.withBase B β hβ`: the coordinates with a line and the base added.
* `StrataCoords.IsBandedLift`: banded lifted fields.

## Main results

* `StrataCoords.exists_bandedLift_box`: banded lifted fields over a box.
-/

open Set Filter HigherBord Canon.Bordism
open scoped ContDiff Topology

namespace CobordismSingularities.StrataSmoothing.StrataCoords

variable {E X Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup X]
  [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] {k : ℕ}

/-- Lifted fields along the strata which form a banded field, the lifts having the supports and
symmetries and, within the width of a band, being constant along the radial lines, without radial
component and over the lifts of the deeper strata. -/
structure IsBandedLift (B : StrataCoords E k) (S : Fin (k + 1) → Set (E × X × Y))
    (w : X × Y → ℝ) (C : Fin (k + 1) → E × X × Y → E →L[ℝ] E)
    (Λ : Fin (k + 1) → E × X × Y → X →L[ℝ] E) (W : Fin (k + 1) → Set (E × X × Y)) : Prop where
  banded : B.IsBandedField ∅ S (fun q ↦ w q.2) C W
  lifted : ∀ j, IsLiftedField (S j) (C j) (Λ j) (W j)
  support : ∀ j, ∀ q ∈ S j, ∀ v, B.proj j (Λ j q v) = Λ j q v
  flip : ∀ (i : Fin k) (j : Fin (k + 1)), j ≤ i.castSucc → ∀ q ∈ S j, ∀ v,
    Λ j (B.flip i q.1, q.2) v = B.flip i (Λ j q v)
  radial_eq_zero : ∀ (i : Fin k) (j : Fin (k + 1)), j ≤ i.castSucc → ∀ q ∈ S j,
    |B.radial i q.1| < w q.2 → ∀ v, B.radial i (Λ j q v) = 0
  slide : ∀ (i : Fin k) (j : Fin (k + 1)), j ≤ i.castSucc → ∀ q ∈ S j,
    |B.radial i q.1| < w q.2 → ∀ a : ℝ, |a| < w q.2 → Λ j (B.slide i a q.1, q.2) = Λ j q
  proj : ∀ (i : Fin k) (j : Fin (k + 1)), j ≤ i.castSucc → ∀ q ∈ S j,
    |B.radial i q.1| < w q.2 → ∀ v,
      B.proj i.succ (Λ j q v) = Λ i.succ (B.proj i.succ q.1, q.2) v

section WithBase

variable (B : StrataCoords E k) {β : X →L[ℝ] X →L[ℝ] ℝ} (hβ : IsScalarProduct β)

/-- The coordinates with a line and the base added: the base is the deepest stratum, the line its
radial direction. -/
noncomputable def withBase : StrataCoords (E × ℝ × X) (k + 1) where
  form := B.form.bilinearComp (.fst ℝ E (ℝ × X)) (.fst ℝ E (ℝ × X)) +
    (ContinuousLinearMap.mul ℝ ℝ).bilinearComp ((ContinuousLinearMap.fst ℝ ℝ X).comp (.snd ℝ E _))
      ((ContinuousLinearMap.fst ℝ ℝ X).comp (.snd ℝ E _)) +
    β.bilinearComp ((ContinuousLinearMap.snd ℝ ℝ X).comp (.snd ℝ E _))
      ((ContinuousLinearMap.snd ℝ ℝ X).comp (.snd ℝ E _))
  form_pos u hu := by
    obtain ⟨e, a, x⟩ := u
    have h1 : 0 ≤ B.form e e := by
      rcases eq_or_ne e 0 with rfl | h
      · simp
      · exact (B.form_pos e h).le
    have h2 : 0 ≤ β x x := by
      rcases eq_or_ne x 0 with rfl | h
      · simp
      · exact (hβ.pos x h).le
    show 0 < B.form e e + a * a + β x x
    rcases eq_or_ne e 0 with rfl | he
    · rcases eq_or_ne a 0 with rfl | ha
      · have hx : x ≠ 0 := fun h ↦ hu (by simp [h])
        linarith [hβ.pos x hx]
      · nlinarith [mul_self_pos.2 ha]
    · nlinarith [B.form_pos e he, mul_self_nonneg a]
  form_symm u v := by
    show B.form u.1 v.1 + u.2.1 * v.2.1 + β u.2.2 v.2.2 =
      B.form v.1 u.1 + v.2.1 * u.2.1 + β v.2.2 u.2.2
    rw [B.form_symm, hβ.symm, mul_comm u.2.1]
  proj := Fin.snoc (α := fun _ ↦ E × ℝ × X →L[ℝ] E × ℝ × X)
    (fun j ↦ (B.proj j).prodMap (ContinuousLinearMap.id ℝ (ℝ × X)))
    ((0 : E →L[ℝ] E).prodMap ((0 : ℝ →L[ℝ] ℝ).prodMap (ContinuousLinearMap.id ℝ X)))
  dir := Fin.snoc (α := fun _ ↦ E × ℝ × X) (fun i ↦ (B.dir i, 0, 0)) (0, 1, 0)
  proj_comp {j i} hji := by
    induction i using Fin.lastCases with
    | last => induction j using Fin.lastCases <;> constructor <;> ext <;> simp
    | cast i =>
      induction j using Fin.lastCases with
      | last => exact absurd hji (by simp [Fin.le_def]; omega)
      | cast j =>
        have h := B.proj_comp (Fin.castSucc_le_castSucc_iff.1 hji)
        constructor <;> refine ContinuousLinearMap.ext fun u ↦ ?_
        · simpa [Prod.ext_iff] using DFunLike.congr_fun h.1 u.1
        · simpa [Prod.ext_iff] using DFunLike.congr_fun h.2 u.1
  proj_symm j u v := by
    induction j using Fin.lastCases with
    | last => simp
    | cast j => simp [B.proj_symm]
  form_dir i i' := by
    induction i using Fin.lastCases with
    | last => induction i' using Fin.lastCases <;> simp [Fin.ext_iff]; omega
    | cast i =>
      induction i' using Fin.lastCases with
      | last => simp [Fin.ext_iff]; omega
      | cast i' => simp [B.form_dir]
  proj_dir j i := by
    induction j using Fin.lastCases with
    | last =>
      have hlt : ¬Fin.last (k + 1) ≤ i.castSucc := by simp [Fin.le_def]; omega
      rw [if_neg hlt]
      induction i using Fin.lastCases <;> simp [Prod.map, Prod.ext_iff]
    | cast j =>
      induction i using Fin.lastCases with
      | last => simp [Fin.le_def]; omega
      | cast i =>
        simp only [Fin.snoc_castSucc, Fin.castSucc_le_castSucc_iff]
        split_ifs with h <;> simp [B.proj_dir, h]

/-- The projections of the strata keep the line and the base. -/
theorem withBase_proj_castSucc (j : Fin (k + 1)) (u : E × ℝ × X) :
    (B.withBase hβ).proj j.castSucc u = (B.proj j u.1, u.2) := by
  simp [withBase, Prod.map]

/-- The projection of the stratum added keeps the base alone. -/
theorem withBase_proj_last (u : E × ℝ × X) :
    (B.withBase hβ).proj (Fin.last (k + 1)) u = (0, 0, u.2.2) := by
  simp [withBase, Prod.map]

/-- The radial directions of the strata. -/
theorem withBase_dir_castSucc (i : Fin k) :
    (B.withBase hβ).dir i.castSucc = (B.dir i, 0, 0) := by
  simp [withBase]

/-- The radial direction of the stratum added is along the line. -/
theorem withBase_dir_last : (B.withBase hβ).dir (Fin.last k) = ((0 : E), (1 : ℝ), (0 : X)) := by
  simp [withBase]

/-- The radial coordinates of the strata. -/
theorem withBase_radial_castSucc (i : Fin k) (u : E × ℝ × X) :
    (B.withBase hβ).radial i.castSucc u = B.radial i u.1 := by
  simp [radial, withBase]

/-- The radial coordinate of the stratum added is the coordinate of the line. -/
theorem withBase_radial_last (u : E × ℝ × X) :
    (B.withBase hβ).radial (Fin.last k) u = u.2.1 := by
  simp [radial, withBase]

/-- The reflections of the strata. -/
theorem withBase_flip_castSucc (i : Fin k) (u : E × ℝ × X) :
    (B.withBase hβ).flip i.castSucc u = (B.flip i u.1, u.2) := by
  rw [flip_apply, withBase_radial_castSucc, withBase_dir_castSucc, flip_apply]
  ext <;> simp

/-- The reflection of the line. -/
theorem withBase_flip_last (u : E × ℝ × X) :
    (B.withBase hβ).flip (Fin.last k) u = (u.1, -u.2.1, u.2.2) := by
  rw [flip_apply, withBase_radial_last, withBase_dir_last]
  ext <;> simp; ring

/-- The moves of the radial coordinates of the strata. -/
theorem withBase_slide_castSucc (i : Fin k) (a : ℝ) (u : E × ℝ × X) :
    (B.withBase hβ).slide i.castSucc a u = (B.slide i a u.1, u.2) := by
  rw [slide, withBase_radial_castSucc, withBase_dir_castSucc]
  ext <;> simp [slide]

/-- The moves along the line. -/
theorem withBase_slide_last (a : ℝ) (u : E × ℝ × X) :
    (B.withBase hβ).slide (Fin.last k) a u = (u.1, a, u.2.2) := by
  rw [slide, withBase_radial_last, withBase_dir_last]
  ext <;> simp

end WithBase

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
  {B : StrataCoords E k} {d : Fin (k + 1) → ℕ} {S : Fin (k + 1) → Set (E × X × Y)}
  {D : Set (E × X × Y)} {ε : X × Y → ℝ}

/-- The strata over a box with the line and the base in the fibre space, and the base as one
stratum more. -/
def boxStrata (S : Fin (k + 1) → Set (E × X × Y)) (X₀ : Set X) (Y₀ : Set Y) :
    Fin (k + 2) → Set ((E × ℝ × X) × Y) :=
  Fin.snoc (α := fun _ ↦ Set ((E × ℝ × X) × Y))
    (fun j ↦ {q | (q.1.2.2 ∈ X₀ ∧ q.2 ∈ Y₀) ∧ (q.1.1, q.1.2.2, q.2) ∈ S j})
    {q | q.1.1 = 0 ∧ q.1.2.1 = 0 ∧ q.1.2.2 ∈ X₀ ∧ q.2 ∈ Y₀}

omit [NormedSpace ℝ E] [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [FiniteDimensional ℝ E] [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
/-- The strata over the box. -/
theorem mem_boxStrata {X₀ : Set X} {Y₀ : Set Y} {j : Fin (k + 1)} {q : (E × ℝ × X) × Y} :
    q ∈ boxStrata S X₀ Y₀ j.castSucc ↔
      (q.1.2.2 ∈ X₀ ∧ q.2 ∈ Y₀) ∧ (q.1.1, q.1.2.2, q.2) ∈ S j := by
  simp [boxStrata]

omit [NormedSpace ℝ E] [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [FiniteDimensional ℝ E] [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
/-- The stratum added. -/
theorem mem_boxStrata_last {X₀ : Set X} {Y₀ : Set Y} {q : (E × ℝ × X) × Y} :
    q ∈ boxStrata S X₀ Y₀ (Fin.last (k + 1)) ↔
      q.1.1 = 0 ∧ q.1.2.1 = 0 ∧ q.1.2.2 ∈ X₀ ∧ q.2 ∈ Y₀ := by
  simp [boxStrata]

variable (h : B.IsBandedStrata d S D fun q ↦ ε q.2) (hT : ∀ j, IsSmoothAlongFst (d j) (S j))
  {X₀ : Set X} {Y₀ : Set Y} (hX₀ : IsOpen X₀) (hY₀ : IsOpen Y₀)
  {c : ℝ} (hc : 0 < c) (hcε : ∀ v ∈ X₀ ×ˢ Y₀, c ≤ ε v)

include hT hX₀ hY₀ in
omit [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] in
/-- The strata over a box are fibrewise submanifolds, with the tangent spaces of the strata. -/
theorem boxStrata_submanifold (j : Fin (k + 1)) :
    IsFibrewiseSubmanifold (d j + Module.finrank ℝ X + 1) (boxStrata S X₀ Y₀ j.castSucc) ∧
      ∀ q ∈ boxStrata S X₀ Y₀ j.castSucc, ∀ u : E × ℝ × X,
        u ∈ tangent (boxStrata S X₀ Y₀ j.castSucc) q ↔
          (u.1, u.2.2) ∈ tangent (overSnd (S j)) ((q.1.1, q.1.2.2), q.2) := by
  let L : E × ℝ × X →L[ℝ] E × X := (ContinuousLinearMap.id ℝ E).prodMap (.snd ℝ ℝ X)
  let V : Set ((E × ℝ × X) × Y) := {q | q.1.2.2 ∈ X₀ ∧ q.2 ∈ Y₀}
  have hV : IsOpen V :=
    (hX₀.preimage continuous_fst.snd.snd).inter (hY₀.preimage continuous_snd)
  have hL : IsSmoothAlongFibres (fun q : (E × ℝ × X) × Y ↦ L q.1) V :=
    IsSmoothAlongFibres.of_contDiff L.contDiff
  have hd : ∀ q, fibreDeriv (fun q : (E × ℝ × X) × Y ↦ L q.1) q = L := fun q ↦
    L.hasFDerivAt.fderiv
  have hsurj : (L : E × ℝ × X →ₗ[ℝ] E × X).range = ⊤ :=
    LinearMap.range_eq_top.2 fun u ↦ ⟨(u.1, 0, u.2), rfl⟩
  obtain ⟨hsub, htan⟩ := (hT j).submanifold.preimage_transverse (d' := d j + Module.finrank ℝ X + 1)
    (g := id) continuous_id hV hL
    (by simp only [Module.finrank_prod, Module.finrank_self]; ring)
    (fun q _ _ ↦ by rw [hd]; exact eq_top_iff.2 (hsurj.ge.trans le_sup_left))
  have heq : boxStrata S X₀ Y₀ j.castSucc =
      V ∩ (fun q : (E × ℝ × X) × Y ↦ (L q.1, id q.2)) ⁻¹' overSnd (S j) :=
    Set.ext fun q ↦ mem_boxStrata
  refine ⟨heq ▸ hsub, fun q hq u ↦ ?_⟩
  rw [heq] at hq ⊢
  rw [tangent, htan q hq, hd]
  rfl

include hX₀ hY₀ in
omit [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] in
/-- The stratum added is a fibrewise submanifold with the base as tangent space. -/
theorem boxStrata_last :
    IsFibrewiseSubmanifold (Module.finrank ℝ X) (boxStrata S X₀ Y₀ (Fin.last (k + 1))) ∧
      ∀ q ∈ boxStrata S X₀ Y₀ (Fin.last (k + 1)), ∀ u : E × ℝ × X,
        u ∈ tangent (boxStrata S X₀ Y₀ (Fin.last (k + 1))) q ↔ u.1 = 0 ∧ u.2.1 = 0 := by
  let ι : X →L[ℝ] E × ℝ × X := (0 : X →L[ℝ] E).prod ((0 : X →L[ℝ] ℝ).prod (.id ℝ X))
  let L : Submodule ℝ (E × ℝ × X) := LinearMap.range (ι : X →ₗ[ℝ] E × ℝ × X)
  have hL : ∀ u : E × ℝ × X, u ∈ L ↔ u.1 = 0 ∧ u.2.1 = 0 := fun u ↦ by
    refine ⟨?_, fun hu ↦ ⟨u.2.2, ?_⟩⟩
    · rintro ⟨x, rfl⟩
      exact ⟨rfl, rfl⟩
    · ext <;> simp [ι, hu.1, hu.2]
  have hdim : Module.finrank ℝ L = Module.finrank ℝ X :=
    LinearMap.finrank_range_of_inj fun a b hab ↦ congrArg (fun u : E × ℝ × X ↦ u.2.2) hab
  let V : Set ((E × ℝ × X) × Y) := {q | q.1.2.2 ∈ X₀ ∧ q.2 ∈ Y₀}
  have hV : IsOpen V :=
    (hX₀.preimage continuous_fst.snd.snd).inter (hY₀.preimage continuous_snd)
  have hsub : IsFibrewiseSubmanifold (Module.finrank ℝ X)
      (boxStrata S X₀ Y₀ (Fin.last (k + 1))) := fun q hq ↦ by
    obtain ⟨-, -, hx, hy⟩ := mem_boxStrata_last.1 hq
    refine ⟨(Homeomorph.refl _).toOpenPartialHomeomorph.restrOpen V hV, L, ⟨trivial, hx, hy⟩,
      hdim, fun _ _ ↦ rfl, IsSmoothAlongFibres.of_contDiff contDiff_id,
      IsSmoothAlongFibres.of_contDiff contDiff_id, fun z hz ↦ ?_⟩
    rw [mem_boxStrata_last]
    exact ⟨fun h ↦ (hL _).2 ⟨h.1, h.2.1⟩, fun h ↦ ⟨((hL _).1 h).1, ((hL _).1 h).2, hz.2⟩⟩
  refine ⟨hsub, fun q hq u ↦ ?_⟩
  obtain ⟨he, ha, hx, hy⟩ := mem_boxStrata_last.1 hq
  have hle : L ≤ tangent (boxStrata S X₀ Y₀ (Fin.last (k + 1))) q := by
    rintro _ ⟨v, rfl⟩
    have hv : v ∈ tangentConeAt ℝ X₀ q.1.2.2 := by
      rw [tangentConeAt_of_mem_nhds (hX₀.mem_nhds hx)]
      trivial
    have h1 := (ι.hasFDerivAt (x := q.1.2.2)).hasFDerivWithinAt.mapsTo_tangent_cone hv
    rw [show ι q.1.2.2 = q.1 by ext <;> simp [ι, he, ha]] at h1
    refine Submodule.subset_span (tangentConeAt_mono ?_ h1)
    rintro _ ⟨x, hx', rfl⟩
    exact mem_boxStrata_last.2 ⟨rfl, rfl, hx', hy⟩
  rw [← Submodule.eq_of_le_of_finrank_le hle
    (by rw [hsub.finrank_span_tangentConeAt hq, hdim]), hL]

include h hT hX₀ hY₀ hcε in
omit [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] in
/-- The strata over a box are banded over the parameters, with a constant width. -/
theorem isBandedStrata_boxStrata {β : X →L[ℝ] X →L[ℝ] ℝ} (hβ : IsScalarProduct β) :
    (B.withBase hβ).IsBandedStrata
      (Fin.snoc (fun j ↦ d j + Module.finrank ℝ X + 1) (Module.finrank ℝ X))
      (boxStrata S X₀ Y₀) (Prod.snd ⁻¹' Y₀) (fun _ ↦ c) := by
  have hmem := @mem_boxStrata E X Y _ k S X₀ Y₀
  have hlt : ∀ {j : Fin (k + 1)} {q : (E × ℝ × X) × Y}, q ∈ boxStrata S X₀ Y₀ j.castSucc →
      ∀ {r : ℝ}, |r| < c → |r| < ε (q.1.2.2, q.2) := fun hq _ hr ↦
    hr.trans_le (hcε _ (hmem.1 hq).1)
  refine ⟨fun j q hq ↦ ?_, fun j ↦ ?_, fun j q hq ↦ ?_,
    fun i j hij q hq ↦ ?_, fun i j hij q hq hr ↦ ?_, fun i j hij q hq hr a ha ↦ ?_,
    fun i j hij q hq hr ↦ ?_⟩
  · induction j using Fin.lastCases with
    | last => exact (mem_boxStrata_last.1 hq).2.2.2
    | cast j => exact (hmem.1 hq).1.2
  · induction j using Fin.lastCases with
    | last => rw [Fin.snoc_last]; exact (boxStrata_last hX₀ hY₀).1
    | cast j => rw [Fin.snoc_castSucc]; exact (boxStrata_submanifold hT hX₀ hY₀ j).1
  · induction j using Fin.lastCases with
    | last =>
      obtain ⟨he, ha, -, -⟩ := mem_boxStrata_last.1 hq
      rw [withBase_proj_last]
      exact Prod.ext he.symm (Prod.ext ha.symm rfl)
    | cast j => rw [withBase_proj_castSucc, h.support j _ (hmem.1 hq).2]
  · induction j using Fin.lastCases with
    | last => exact absurd hij (by simp [Fin.le_def]; omega)
    | cast j =>
      obtain ⟨hV, hS⟩ := hmem.1 hq
      induction i using Fin.lastCases with
      | last =>
        rw [withBase_flip_last]
        exact hmem.2 ⟨hV, hS⟩
      | cast i =>
        rw [withBase_flip_castSucc]
        exact hmem.2 ⟨hV, h.flip_mem i j (Fin.castSucc_le_castSucc_iff.1 hij) _ hS⟩
  · induction j using Fin.lastCases with
    | last => exact absurd hij (by simp [Fin.le_def]; omega)
    | cast j =>
      obtain ⟨hV, hS⟩ := hmem.1 hq
      induction i using Fin.lastCases with
      | last =>
        rw [Fin.succ_last, withBase_proj_last]
        exact mem_boxStrata_last.2 ⟨rfl, rfl, hV⟩
      | cast i =>
        rw [withBase_radial_castSucc] at hr
        rw [← Fin.castSucc_succ, withBase_proj_castSucc]
        exact hmem.2 ⟨hV, h.proj_mem i j (Fin.castSucc_le_castSucc_iff.1 hij) _ hS (hlt hq hr)⟩
  · induction j using Fin.lastCases with
    | last => exact absurd hij (by simp [Fin.le_def]; omega)
    | cast j =>
      obtain ⟨hV, hS⟩ := hmem.1 hq
      induction i using Fin.lastCases with
      | last =>
        rw [withBase_slide_last]
        exact hmem.2 ⟨hV, hS⟩
      | cast i =>
        rw [withBase_radial_castSucc] at hr
        rw [withBase_slide_castSucc]
        exact hmem.2 ⟨hV, h.slide_mem i j (Fin.castSucc_le_castSucc_iff.1 hij) _ hS (hlt hq hr) a
          (hlt hq ha)⟩
  · induction j using Fin.lastCases with
    | last => exact absurd hij (by simp [Fin.le_def]; omega)
    | cast j =>
      obtain ⟨hV, hS⟩ := hmem.1 hq
      have htan := (boxStrata_submanifold hT hX₀ hY₀ j).2 q hq
      induction i using Fin.lastCases with
      | last =>
        rw [Fin.succ_last]
        ext u
        rw [(boxStrata_last hX₀ hY₀).2 _ (by
          rw [withBase_proj_last]; exact mem_boxStrata_last.2 ⟨rfl, rfl, hV⟩)]
        refine ⟨?_, fun hu ↦ ?_⟩
        · rintro ⟨w, -, rfl⟩
          rw [ContinuousLinearMap.coe_coe, withBase_proj_last]
          exact ⟨rfl, rfl⟩
        · obtain ⟨⟨e, v⟩, hw, hv : v = u.2.2⟩ :=
            ((hT j).submersive ((q.1.1, q.1.2.2), q.2) hS).ge (Submodule.mem_top (x := u.2.2))
          refine ⟨(e, 0, v), (htan _).2 hw, ?_⟩
          rw [ContinuousLinearMap.coe_coe, withBase_proj_last, hv]
          exact Prod.ext hu.1.symm (Prod.ext hu.2.symm rfl)
      | cast i =>
        rw [withBase_radial_castSucc] at hr
        rw [← Fin.castSucc_succ, withBase_proj_castSucc]
        have hij' := Fin.castSucc_le_castSucc_iff.1 hij
        have hrε := hlt hq hr
        have hq' : ((B.proj i.succ q.1.1, q.1.2), q.2) ∈ boxStrata S X₀ Y₀ i.succ.castSucc :=
          hmem.2 ⟨hV, h.proj_mem i j hij' _ hS hrε⟩
        have htan' := (boxStrata_submanifold hT hX₀ hY₀ i.succ).2 _ hq'
        have hle : (tangent (boxStrata S X₀ Y₀ j.castSucc) q).map
            ((B.withBase hβ).proj i.succ.castSucc).toLinearMap ≤
              tangent (boxStrata S X₀ Y₀ i.succ.castSucc) ((B.proj i.succ q.1.1, q.1.2), q.2) := by
          rintro _ ⟨u, hu, rfl⟩
          have hev : ∀ᶠ z : E × ℝ × X in 𝓝 q.1, |B.radial i z.1| < c :=
            (isOpen_lt ((B.radial i).continuous.comp continuous_fst).abs continuous_const).mem_nhds
              hr
          have := Product.map_mem_span_tangentConeAt_of_eventually
            ((B.withBase hβ).proj i.succ.castSucc) 0
            (M := {z : E × ℝ × X | (z, q.2) ∈ boxStrata S X₀ Y₀ j.castSucc})
            (M' := {z : E × ℝ × X | (z, q.2) ∈ boxStrata S X₀ Y₀ i.succ.castSucc})
            (hev.mono fun z hz hzS ↦ by
              rw [add_zero]
              show ((B.withBase hβ).proj i.succ.castSucc z, q.2) ∈
                boxStrata S X₀ Y₀ i.succ.castSucc
              rw [withBase_proj_castSucc]
              exact hmem.2 ⟨(hmem.1 hzS).1,
                h.proj_mem i j hij' _ (hmem.1 hzS).2 (hlt hzS hz)⟩) hu
          rwa [add_zero, withBase_proj_castSucc] at this
        refine le_antisymm hle fun u hu ↦ ?_
        obtain ⟨⟨e, v⟩, hw, hv : v = u.2.2⟩ :=
          ((hT j).submersive ((q.1.1, q.1.2.2), q.2) hS).ge (Submodule.mem_top (x := u.2.2))
        have h1 := (htan' _).1 (hle ⟨(e, u.2.1, v), (htan _).2 hw, rfl⟩)
        rw [ContinuousLinearMap.coe_coe, withBase_proj_castSucc, hv] at h1
        have h2 := Submodule.sub_mem _ ((htan' u).1 hu) h1
        simp only [Prod.mk_sub_mk, sub_self] at h2
        rw [(hT i.succ).mem_tangent_iff (h.submanifold i.succ) (hmem.1 hq').2] at h2
        obtain ⟨t, ht, hte⟩ := (h.submersive i j hij' _ hS hrε).ge h2
        replace ht := ((hT j).mem_tangent_iff (h.submanifold j) hS t).2 ht
        refine ⟨(e + t, u.2.1, v), (htan _).2 ?_, ?_⟩
        · simpa using Submodule.add_mem _ hw ht
        · rw [ContinuousLinearMap.coe_coe, withBase_proj_castSucc, map_add,
            show B.proj i.succ t = _ from hte, hv]
          ext <;> simp

include h hT hX₀ hY₀ hc hcε in
/-- **Banded lifted fields over a box.** Over a product of open sets on which the width is bounded
below a banded family smooth along the base has banded lifted fields, of constant width. -/
theorem exists_bandedLift_box :
    ∃ (a : ℝ) (C : Fin (k + 1) → E × X × Y → E →L[ℝ] E)
      (Λ : Fin (k + 1) → E × X × Y → X →L[ℝ] E) (W : Fin (k + 1) → Set (E × X × Y)),
      0 < a ∧ a ≤ c ∧
        B.IsBandedLift (fun j ↦ S j ∩ Prod.snd ⁻¹' (X₀ ×ˢ Y₀)) (fun _ ↦ a) C Λ W := by
  obtain ⟨β, hβ⟩ : ∃ β : X →L[ℝ] X →L[ℝ] ℝ, IsScalarProduct β := by
    let b := Module.finBasis ℝ X
    let β : X →L[ℝ] X →L[ℝ] ℝ := ∑ p, (b.coord p).toContinuousLinearMap.smulRight
      (b.coord p).toContinuousLinearMap
    have hval : ∀ u v, β u v = ∑ p, b.coord p u * b.coord p v := fun u v ↦ by simp [β]
    refine ⟨β, fun v hv ↦ ?_, fun u v ↦ by simp only [hval, mul_comm]⟩
    rw [hval]
    obtain ⟨p, hp⟩ := not_forall.1 (mt b.forall_coord_eq_zero_iff.1 hv)
    exact Finset.sum_pos' (fun p _ ↦ mul_self_nonneg _) ⟨p, Finset.mem_univ _, mul_self_pos.2 hp⟩
  set B' := B.withBase hβ
  set S' := boxStrata S X₀ Y₀
  have h' := isBandedStrata_boxStrata h hT hX₀ hY₀ hcε hβ
  have hw : B'.IsWidthOn (Prod.snd ⁻¹' Y₀ : Set ((E × ℝ × X) × Y)) fun _ ↦ c :=
    ⟨hY₀.preimage continuous_snd, IsSmoothAlongFibres.of_contDiff (g := fun _ ↦ c) contDiff_const,
      fun _ _ ↦ hc, fun _ _ hq ↦ ⟨hq, rfl⟩, fun _ _ _ hq ↦ ⟨hq, rfl⟩⟩
  obtain ⟨a, W', C', ha, ha1, hC⟩ :=
    B'.exists_bandedField (Γ := ∅) h' hw fun ψ hψ ↦ hψ.elim
  let ιE : E →L[ℝ] E × ℝ × X := .inl ℝ E (ℝ × X)
  let ιX : X →L[ℝ] E × ℝ × X := (ContinuousLinearMap.inr ℝ E (ℝ × X)).comp (.inr ℝ ℝ X)
  let fstE : E × ℝ × X →L[ℝ] E := .fst ℝ E (ℝ × X)
  let pt : E × X × Y → (E × ℝ × X) × Y := fun q ↦ ((q.1, 0, q.2.1), q.2.2)
  have hpt : Continuous pt := by fun_prop
  let U : Set (X × Y) := X₀ ×ˢ Y₀
  have hU : IsOpen U := hX₀.prod hY₀
  let ΦC : (E × ℝ × X →L[ℝ] E × ℝ × X) →L[ℝ] E →L[ℝ] E :=
    (ContinuousLinearMap.compL ℝ E (E × ℝ × X) E fstE).comp
      ((ContinuousLinearMap.compL ℝ E (E × ℝ × X) (E × ℝ × X)).flip ιE)
  let ΦΛ : (E × ℝ × X →L[ℝ] E × ℝ × X) →L[ℝ] X →L[ℝ] E :=
    -(ContinuousLinearMap.compL ℝ X (E × ℝ × X) E fstE).comp
      ((ContinuousLinearMap.compL ℝ X (E × ℝ × X) (E × ℝ × X)).flip ιX)
  let C : Fin (k + 1) → E × X × Y → E →L[ℝ] E := fun j q ↦
    fstE.comp ((C' j.castSucc (pt q)).comp ιE)
  let Λ : Fin (k + 1) → E × X × Y → X →L[ℝ] E := fun j q ↦
    -fstE.comp ((C' j.castSucc (pt q)).comp ιX)
  let W : Fin (k + 1) → Set (E × X × Y) := fun j ↦ pt ⁻¹' W' j.castSucc
  have hW : ∀ j, IsOpen (W j) := fun j ↦ (hC.field _).isOpen.preimage hpt
  have hSpt : ∀ j, ∀ q ∈ S j ∩ Prod.snd ⁻¹' U, pt q ∈ S' j.castSucc := fun j q hq ↦
    mem_boxStrata.2 ⟨hq.2, hq.1⟩
  -- the values have no components along the line and the base
  have hband : ∀ j q, |B'.radial (Fin.last k) (pt q).1| < a * c ∧ (j : Fin (k + 1)).castSucc ≤
      (Fin.last k).castSucc := fun j q ↦ by
    refine ⟨?_, Fin.castSucc_le_castSucc_iff.2 (Fin.le_last j)⟩
    rw [withBase_radial_last, abs_zero]
    positivity
  have hsnd : ∀ j, ∀ q ∈ S j ∩ Prod.snd ⁻¹' U, ∀ u,
      C' j.castSucc (pt q) u = ((C' j.castSucc (pt q) u).1, 0, 0) := by
    intro j q hq u
    obtain ⟨hb, hle⟩ := hband j q
    have h1 := hC.radial_eq_zero (Fin.last k) _ hle _ (hSpt j q hq) hb u
    have h2 := hC.proj (Fin.last k) _ hle _ (hSpt j q hq) hb u
    rw [withBase_radial_last] at h1
    simp only [Fin.succ_last, withBase_proj_last, B'] at h2
    have hq' : B'.projPoint (Fin.last k) (pt q) ∈ S' (Fin.last (k + 1)) :=
      h'.proj_mem (Fin.last k) _ hle _ (hSpt j q hq) (hb.trans_le (mul_le_of_le_one_left hc.le ha1))
    have h3 : C' (Fin.last (k + 1)) (B'.projPoint (Fin.last k) (pt q))
        ((0 : E), (0 : ℝ), u.2.2) = 0 :=
      SetLike.ext_iff.1 ((hC.field _).ker_eq _ hq') _ |>.2
        (((boxStrata_last hX₀ hY₀).2 _ hq' _).2 ⟨rfl, rfl⟩)
    rw [projPoint, Fin.succ_last, withBase_proj_last] at h3
    rw [h3] at h2
    have h4 := congrArg (fun z : E × ℝ × X ↦ z.2.2) h2
    exact Prod.ext rfl (Prod.ext h1 h4)
  -- the smoothness
  have hsmooth : ∀ j, IsControlled (∅ : Set (Y → Y))
      (fun q : (E × X) × Y ↦ C' j.castSucc ((q.1.1, 0, q.1.2), q.2)) (overSnd (W j)) := fun j ↦
    (hC.field j.castSucc).controlled.comp_right (hC.field j.castSucc).isOpen
      ((ContinuousLinearMap.id ℝ E).prodMap (ContinuousLinearMap.inr ℝ ℝ X))
  have hCs : ∀ j, IsSmoothAlongBase (C j) (W j) := fun j ↦ ((hsmooth j).comp_left ΦC).smooth
  have hΛs : ∀ j, IsSmoothAlongBase (Λ j) (W j) := fun j ↦ ((hsmooth j).comp_left ΦΛ).smooth
  -- the tangent spaces
  have hker : ∀ j, ∀ q ∈ S j ∩ Prod.snd ⁻¹' U, ∀ u : E × ℝ × X,
      C' j.castSucc (pt q) u = 0 ↔ (u.1, u.2.2) ∈ tangent (overSnd (S j)) ((q.1, q.2.1), q.2.2) :=
    fun j q hq u ↦ (SetLike.ext_iff.1 ((hC.field _).ker_eq _ (hSpt j q hq)) u).trans
      ((boxStrata_submanifold hT hX₀ hY₀ j).2 _ (hSpt j q hq) u)
  have hC₀ : ∀ j, ∀ q ∈ S j ∩ Prod.snd ⁻¹' U, ∀ v,
      C' j.castSucc (pt q) (v, 0, 0) = (C j q v, 0, 0) := fun j q hq v ↦ hsnd j q hq _
  have hΛ₀ : ∀ j, ∀ q ∈ S j ∩ Prod.snd ⁻¹' U, ∀ v,
      C' j.castSucc (pt q) (0, 0, v) = (-Λ j q v, 0, 0) := fun j q hq v ↦ by
    rw [hsnd j q hq]
    simp [Λ, fstE, ιX]
  have hidem : ∀ j, ∀ q ∈ S j ∩ Prod.snd ⁻¹' U, ∀ u,
      C' j.castSucc (pt q) (C' j.castSucc (pt q) u) = C' j.castSucc (pt q) u := fun j q hq u ↦
    DFunLike.congr_fun ((hC.field _).idem _ (hSpt j q hq)).eq u
  have hcs : ∀ {i : Fin k} {j : Fin (k + 1)}, j ≤ i.castSucc →
      j.castSucc ≤ i.castSucc.castSucc := fun hij ↦ Fin.castSucc_le_castSucc_iff.2 hij
  have hrad : ∀ (i : Fin k) (q : E × X × Y),
      |B.radial i q.1| < a * c → |B'.radial i.castSucc (pt q).1| < a * c := fun i q hr ↦ by
    rwa [withBase_radial_castSucc]
  have hflip : ∀ (i : Fin k) (j : Fin (k + 1)), j ≤ i.castSucc → ∀ q ∈ S j ∩ Prod.snd ⁻¹' U,
      ∀ u, C' j.castSucc (pt (B.flip i q.1, q.2)) (B.flip i u.1, u.2) =
        (B.flip i (C' j.castSucc (pt q) u).1, (C' j.castSucc (pt q) u).2) :=
    fun i j hij q hq u ↦ by
      have := hC.flip i.castSucc _ (hcs hij) _ (hSpt j q hq) u
      rwa [withBase_flip_castSucc, withBase_flip_castSucc, withBase_flip_castSucc] at this
  have hslide : ∀ (i : Fin k) (j : Fin (k + 1)), j ≤ i.castSucc → ∀ q ∈ S j ∩ Prod.snd ⁻¹' U,
      |B.radial i q.1| < a * c → ∀ b, |b| < a * c →
        C' j.castSucc (pt (B.slide i b q.1, q.2)) = C' j.castSucc (pt q) :=
    fun i j hij q hq hr b hb ↦ by
      have := hC.slide i.castSucc _ (hcs hij) _ (hSpt j q hq) (hrad i q hr) b hb
      rwa [withBase_slide_castSucc] at this
  have hproj : ∀ (i : Fin k) (j : Fin (k + 1)), j ≤ i.castSucc → ∀ q ∈ S j ∩ Prod.snd ⁻¹' U,
      |B.radial i q.1| < a * c → ∀ u, (B.proj i.succ (C' j.castSucc (pt q) u).1,
        (C' j.castSucc (pt q) u).2) =
          C' i.succ.castSucc (pt (B.proj i.succ q.1, q.2)) (B.proj i.succ u.1, u.2) :=
    fun i j hij q hq hr u ↦ by
      have := hC.proj i.castSucc _ (hcs hij) _ (hSpt j q hq) (hrad i q hr) u
      rwa [← Fin.castSucc_succ, withBase_proj_castSucc, withBase_proj_castSucc,
        withBase_proj_castSucc] at this
  have hmem_proj : ∀ (i : Fin k) (j : Fin (k + 1)), j ≤ i.castSucc → ∀ q ∈ S j ∩ Prod.snd ⁻¹' U,
      |B.radial i q.1| < a * c → (B.proj i.succ q.1, q.2) ∈ S i.succ ∩ Prod.snd ⁻¹' U :=
    fun i j hij q hq hr ↦ ⟨h.proj_mem i j hij q hq.1
      ((hr.trans_le (mul_le_of_le_one_left hc.le ha1)).trans_le (hcε _ hq.2)), hq.2⟩
  have hfield : ∀ j, IsProjectionField ∅ (S j ∩ Prod.snd ⁻¹' U) (C j) (W j) := fun j ↦ by
    refine ⟨hW j, fun q hq ↦ (hC.field _).subset (hSpt j q hq), (hCs j).isControlled (hW j),
      fun q hq ↦ ?_, fun q hq ↦ ?_⟩
    · refine ContinuousLinearMap.ext fun v ↦ ?_
      have := hidem j q hq (v, 0, 0)
      rw [hC₀ j q hq, hC₀ j q hq] at this
      exact (Prod.mk.inj this).1
    · ext v
      show C j q v = 0 ↔ v ∈ tangent (S j ∩ Prod.snd ⁻¹' U) q
      rw [tangent_inter_preimage (U := U) hq.2, ← (hT j).mem_tangent_iff (h.submanifold j) hq.1]
      refine Iff.trans ?_ (hker j q hq (v, 0, 0))
      rw [hC₀ j q hq]
      simp
  refine ⟨a * c, C, Λ, W, by positivity, mul_le_of_le_one_left hc.le ha1,
    ⟨hfield, fun j q hq v ↦ ?_, fun i j hij q hq v ↦ ?_, fun i j hij q hq hr v ↦ ?_,
      fun i j hij q hq hr b hb ↦ ?_, fun i j hij q hq hr v ↦ ?_⟩,
    fun j ↦ ⟨hfield j, hCs j, hΛs j, fun q hq v ↦ ?_⟩, fun j q hq v ↦ ?_, fun i j hij q hq v ↦ ?_,
    fun i j hij q hq hr v ↦ ?_, fun i j hij q hq hr b hb ↦ ?_, fun i j hij q hq hr v ↦ ?_⟩
  · obtain ⟨h1, h2⟩ := hC.support _ _ (hSpt j q hq) (v, 0, 0)
    simp only [B', withBase_proj_castSucc, Prod.mk_sub_mk, sub_self, Prod.mk_zero_zero] at h1 h2
    rw [show (((v - B.proj j v : E)), (0 : ℝ × X)) = (v - B.proj j v, (0 : ℝ), (0 : X)) from rfl,
      hC₀ j q hq] at h1
    rw [show ((B.proj j v : E), (0 : ℝ × X)) = (B.proj j v, (0 : ℝ), (0 : X)) from rfl,
      hC₀ j q hq] at h2
    exact ⟨(Prod.mk.inj h1).1, (Prod.mk.inj h2).1⟩
  · have := hflip i j hij q hq (v, 0, 0)
    rw [hC₀ j q hq] at this
    dsimp only at this
    rw [hC₀ j _ ⟨h.flip_mem i j hij q hq.1, hq.2⟩] at this
    exact (Prod.mk.inj this).1
  · have := hC.radial_eq_zero i.castSucc _ (hcs hij) _ (hSpt j q hq) (hrad i q hr) (v, 0, 0)
    rwa [withBase_radial_castSucc] at this
  · show fstE.comp _ = fstE.comp _
    rw [hslide i j hij q hq hr b hb]
  · have := hproj i j hij q hq hr (v, 0, 0)
    rw [hC₀ j q hq] at this
    dsimp only at this
    rw [hC₀ i.succ _ (hmem_proj i j hij q hq hr)] at this
    exact (Prod.mk.inj this).1
  · -- the lift is tangent
    obtain ⟨⟨e, x⟩, y⟩ := q
    rw [tangent_overSnd_inter_preimage hU hq.2]
    refine (hker j (e, x, y) hq (Λ j (e, x, y) v, 0, v)).1 ?_
    have h1 : C' j.castSucc (pt (e, x, y)) (Λ j (e, x, y) v, 0, 0) = (Λ j (e, x, y) v, 0, 0) := by
      have := hidem j (e, x, y) hq (0, 0, v)
      rw [hΛ₀ j _ hq, show ((-Λ j (e, x, y) v : E), (0 : ℝ), (0 : X)) =
        -(Λ j (e, x, y) v, 0, 0) by simp, map_neg, neg_inj] at this
      exact this
    rw [show ((Λ j (e, x, y) v : E), (0 : ℝ), v) =
      ((Λ j (e, x, y) v : E), (0 : ℝ), (0 : X)) + (0, 0, v) by simp, map_add, h1, hΛ₀ j _ hq]
    simp
  · obtain ⟨-, h2⟩ := hC.support _ _ (hSpt j q hq) (0, 0, v)
    simp only [B', withBase_proj_castSucc, map_zero, hΛ₀ j q hq] at h2
    have := (Prod.mk.inj h2).1
    rwa [map_neg, neg_inj] at this
  · have := hflip i j hij q hq (0, 0, v)
    simp only [map_zero, hΛ₀ j q hq, hΛ₀ j _ ⟨h.flip_mem i j hij q hq.1, hq.2⟩] at this
    have := (Prod.mk.inj this).1
    rwa [map_neg, neg_inj] at this
  · have := hC.radial_eq_zero i.castSucc _ (hcs hij) _ (hSpt j q hq) (hrad i q hr) (0, 0, v)
    rw [withBase_radial_castSucc, hΛ₀ j q hq] at this
    simpa using this
  · show -fstE.comp _ = -fstE.comp _
    rw [hslide i j hij q hq hr b hb]
  · have := hproj i j hij q hq hr (0, 0, v)
    simp only [map_zero, hΛ₀ j q hq, hΛ₀ i.succ _ (hmem_proj i j hij q hq hr)] at this
    have := (Prod.mk.inj this).1
    rwa [map_neg, neg_inj] at this

end CobordismSingularities.StrataSmoothing.StrataCoords
