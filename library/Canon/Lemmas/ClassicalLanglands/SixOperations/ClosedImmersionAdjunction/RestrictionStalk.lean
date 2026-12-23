import Canon.Lemmas.ClassicalLanglands.SixOperations.InverseImageModulesExact
import Canon.Lemmas.ClassicalLanglands.SixOperations.KashiwaraUnitStalk

/-!
# Germs killed by sections pulled back

Let `b` be sections of `R` over `V ⊆ Y` and `U ⊆ f⁻¹V`. Under `M_(f x) ≅ (f⁻¹M)_x` multiplication
by the `b` is that by their pullbacks, so the germs killed by these, the coregular and the regular
modules are those on `Y`.

## Main results

* `SheafRightQuotient.restrictGerm_mem_killedStalk`: killed germs correspond.
* `SheafRightQuotient.isLocallyRightRegular_pullSections`: regularity on the right pulls back.
* `SheafRightQuotient.isStalkCoregular_pullSections`,
  `SheafRightQuotient.isStalkRegular_pullSections`.
-/

noncomputable section

universe u

open CategoryTheory TopologicalSpace Opposite SheafOfModules

namespace ClassicalLanglands.SixOperations.SheafRightQuotient

open DerivedTensor RightQuotient

variable {X Y : TopCat.{u}} {f : X ⟶ Y} {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
  {U : Opens X} {V : Opens Y} (hUV : U ≤ (Opens.map f).obj V) {d : ℕ}
  (b : Fin d → R.obj.obj (op V))

/-- The pullbacks to `U` of sections of `R` over `V`. -/
abbrev pullSections : Fin d → (inverseImageRing f R.obj).obj.obj (op U) :=
  fun l => toGerms hUV (b l)

/-- Pullback carries the left ideals of the sections into those of the pullbacks. -/
theorem toGerms_mem_leftIdeal {W : Opens X} {V' : Opens Y} (hW : W ≤ (Opens.map f).obj V')
    (hWU : W ≤ U) (hV' : V' ≤ V) {j : ℕ} {r : R.obj.obj (op V')}
    (hr : r ∈ leftIdeal (resElts R b hV') j) :
    (show (inverseImageRing f R.obj).obj.obj (op W) from toGerms hW r) ∈
      leftIdeal (resElts (inverseImageRing f R.obj) (pullSections hUV b) hWU) j := by
  unfold RightQuotient.leftIdeal at hr ⊢
  induction hr using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨l, hl, rfl⟩ := hz
    refine Submodule.subset_span ⟨l, hl, Subtype.ext (funext fun y => ?_)⟩
    exact (TopCat.Presheaf.germ_res_apply R.obj (homOfLE hV') (f y.1) (hW y.2) (b l)).symm
  | zero => exact (map_zero (toGerms hW)).symm ▸ zero_mem _
  | add z w _ _ hz hw => exact (map_add (toGerms hW) z w).symm ▸ add_mem hz hw
  | smul c z _ hz =>
    rw [smul_eq_mul]
    exact (map_mul (toGerms hW) c z).symm ▸ Submodule.smul_mem _ _ hz

/-- Near a point, an element of the left ideal of the pullbacks is the pullback of one of the left
ideal of the sections. -/
theorem exists_mem_leftIdeal_germ_eq {W : Opens X} (hW : W ≤ U) {j : ℕ}
    {z : (inverseImageRing f R.obj).obj.obj (op W)}
    (hz : z ∈ leftIdeal (resElts (inverseImageRing f R.obj) (pullSections hUV b) hW) j) {y : X}
    (hy : y ∈ W) :
    ∃ (V' : Opens Y) (hV' : V' ≤ V) (hyV : f y ∈ V') (w : R.obj.obj (op V')),
      w ∈ leftIdeal (resElts R b hV') j ∧
        (show germSubring f R.obj W from z).1 ⟨y, hy⟩ = germHom R.obj (f y) hyV w := by
  unfold RightQuotient.leftIdeal at hz ⊢
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨l, hl, rfl⟩ := hz
    exact ⟨V, le_rfl, hUV (hW hy), resElts R b le_rfl l, Submodule.subset_span ⟨l, hl, rfl⟩,
      (TopCat.Presheaf.germ_res_apply R.obj (homOfLE le_rfl) (f y) (hUV (hW hy)) (b l)).symm⟩
  | zero => exact ⟨V, le_rfl, hUV (hW hy), 0, zero_mem _, (map_zero _).symm⟩
  | add z z' _ _ hz hz' =>
    obtain ⟨V₁, hV₁, hy₁, w₁, hw₁, e₁⟩ := hz
    obtain ⟨V₂, hV₂, hy₂, w₂, hw₂, e₂⟩ := hz'
    refine ⟨V₁ ⊓ V₂, inf_le_left.trans hV₁, ⟨hy₁, hy₂⟩,
      resRing R inf_le_left w₁ + resRing R inf_le_right w₂,
      add_mem (leftIdeal_le_comap R b j hV₁ inf_le_left hw₁)
        (leftIdeal_le_comap R b j hV₂ inf_le_right hw₂), ?_⟩
    refine (congrArg₂ (· + ·) (e₁.trans ?_) (e₂.trans ?_)).trans (map_add _ _ _).symm
    · exact (TopCat.Presheaf.germ_res_apply R.obj (homOfLE inf_le_left) (f y) ⟨hy₁, hy₂⟩ w₁).symm
    · exact (TopCat.Presheaf.germ_res_apply R.obj (homOfLE inf_le_right) (f y) ⟨hy₁, hy₂⟩ w₂).symm
  | smul c z _ hz =>
    obtain ⟨V₁, hV₁, hy₁, w, hw, e₁⟩ := hz
    obtain ⟨W₂, V₂, c', hyW₂, hc⟩ := (show germSubring f R.obj W from c).2 y hy
    refine ⟨V₁ ⊓ V₂, inf_le_left.trans hV₁, ⟨hy₁, hc.2.1 hyW₂⟩,
      resRing R inf_le_right c' * resRing R inf_le_left w,
      Submodule.smul_mem _ _ (leftIdeal_le_comap R b j hV₁ inf_le_left hw), ?_⟩
    refine (congrArg₂ (· * ·) ((hc.2.2 y hyW₂).trans ?_) (e₁.trans ?_)).trans (map_mul _ _ _).symm
    · exact (TopCat.Presheaf.germ_res_apply R.obj (homOfLE inf_le_right) (f y) _ c').symm
    · exact (TopCat.Presheaf.germ_res_apply R.obj (homOfLE inf_le_left) (f y) _ w).symm

/-- **Regularity on the right pulls back.** -/
theorem isLocallyRightRegular_pullSections (h : IsLocallyRightRegular R b) :
    IsLocallyRightRegular (inverseImageRing f R.obj) (pullSections hUV b) :=
  fun i W hW r hr y hy => by
  obtain ⟨V₁, hV₁, hy₁, w, hw, e⟩ := exists_mem_leftIdeal_germ_eq hUV b hW hr hy
  obtain ⟨W₀, V₀, r₀, hyW₀, hr₀⟩ := (show germSubring f R.obj W from r).2 y hy
  have hyV : f y ∈ V₁ ⊓ V₀ := ⟨hy₁, hr₀.2.1 hyW₀⟩
  let q : R.obj.obj (op (V₁ ⊓ V₀)) :=
    resRing R inf_le_right r₀ * resElts R b (inf_le_left.trans hV₁) i
  have hq : germHom R.obj (f y) hyV q = germHom R.obj (f y) hyV (resRing R inf_le_left w) := by
    refine (map_mul _ _ _).trans (Eq.trans ?_
      (e.trans (TopCat.Presheaf.germ_res_apply R.obj (homOfLE inf_le_left) (f y) hyV w).symm))
    exact congrArg₂ (· * ·)
      ((TopCat.Presheaf.germ_res_apply R.obj (homOfLE inf_le_right) (f y) hyV r₀).trans
        (hr₀.2.2 y hyW₀).symm)
      (TopCat.Presheaf.germ_res_apply R.obj (homOfLE (inf_le_left.trans hV₁)) (f y) hyV (b i))
  obtain ⟨V₂, hyV₂, i₂, j₂, he⟩ := TopCat.Presheaf.germ_eq R.obj (f y) hyV hyV q _ hq
  have hw₂ := leftIdeal_le_comap R b i hV₁ (i₂.le.trans inf_le_left) hw
  obtain ⟨V₃, hV₃, hyV₃, h₃⟩ := h i (i₂.le.trans (inf_le_left.trans hV₁))
    (resRing R (i₂.le.trans inf_le_right) r₀) (by
      refine Eq.mp (congrArg (· ∈ _) ?_) (Submodule.mem_comap.1 hw₂)
      refine ((resRing_resRing R inf_le_left i₂.le w).symm.trans he.symm).trans
        ((map_mul (resRing R i₂.le) _ _).trans ?_)
      exact congrArg₂ (· * ·) (resRing_resRing R inf_le_right i₂.le r₀)
        (resRing_resRing R (inf_le_left.trans hV₁) i₂.le (b i))) (f y) hyV₂
  refine ⟨W₀ ⊓ (Opens.map f).obj V₃, inf_le_left.trans hr₀.1, ⟨hyW₀, hyV₃⟩, ?_⟩
  refine Eq.mp (congrArg (· ∈ _) ?_) (toGerms_mem_leftIdeal hUV b
    (inf_le_right : W₀ ⊓ (Opens.map f).obj V₃ ≤ _) ((inf_le_left.trans hr₀.1).trans hW)
    (hV₃.trans (i₂.le.trans (inf_le_left.trans hV₁))) h₃)
  refine Subtype.ext (funext fun z => ?_)
  refine Eq.trans ?_ (hr₀.2.2 z.1 z.2.1).symm
  exact (congrArg _ (resRing_resRing R (i₂.le.trans inf_le_right) hV₃ r₀)).trans
    (TopCat.Presheaf.germ_res_apply R.obj
      (homOfLE (hV₃.trans (i₂.le.trans inf_le_right))) (f z.1) z.2.2 r₀)

variable {x : X} (hx : x ∈ U) (M : SheafOfModules.{u} R)

include hUV hx in
theorem apply_mem : f x ∈ V :=
  hUV hx

/-- `M_(f x) ⟶ (f⁻¹M)_x`. -/
def restrictGerm (x : X) :
    (stalkAb R (f x)).obj M →+ (stalkAb (inverseImageRing f R.obj) x).obj (inverseImageModule f M) :=
  ((inverseImageModulesStalkIso f R x).hom.app M).hom

theorem bijective_restrictGerm (x : X) : Function.Bijective (restrictGerm (f := f) M x) :=
  bijective_inverseImageStalkMap f M x

/-- The pullback of a section acts on a stalk of the inverse image as the section does. -/
theorem stalkSMul_pullSections (l : Fin d) (t : (stalkAb R (f x)).obj M) :
    stalkSMul (inverseImageRing f R.obj) (pullSections hUV b) hx (inverseImageModule f M) l
        (restrictGerm M x t) =
      restrictGerm M x (stalkSMul R b (apply_mem hUV hx) M l t) := by
  obtain ⟨W, hW, hxW, m, rfl⟩ := exists_germ_le R (apply_mem hUV hx) M t
  let W' : Opens X := (Opens.map f).obj W ⊓ U
  let P := (inverseImageModule f M).val.presheaf
  have e : ∀ m : M.val.obj (op W), restrictGerm M x (stalkGerm M W (f x) hxW m) =
      stalkGerm (inverseImageModule f M) W' x ⟨hxW, hx⟩ (moduleToGerms f M inf_le_left m) :=
    fun m => (inverseImageStalkMap_germ f M x hxW m).trans
      (TopCat.Presheaf.germ_res_apply P (homOfLE (inf_le_left : W' ≤ _)) x ⟨hxW, hx⟩ _).symm
  rw [stalkSMul_germ R b (apply_mem hUV hx) M l hW hxW]
  refine (congrArg _ (e m)).trans ((stalkSMul_germ (inverseImageRing f R.obj) (pullSections hUV b)
    hx (inverseImageModule f M) l inf_le_right ⟨hxW, hx⟩ _).trans (Eq.trans ?_ (e _).symm))
  refine congrArg _ (Subtype.ext (funext fun y => ?_))
  refine Eq.trans ?_ (moduleGerm_smul (M := M.val) (V := W) (y := f y.1) y.2.1
    (resElts R b hW l) m).symm
  exact congrArg (· • moduleGerm M.val W (f y.1) y.2.1 m)
    (TopCat.Presheaf.germ_res_apply R.obj (homOfLE hW) (f y.1) y.2.1 (b l)).symm

/-- Killed germs correspond. -/
theorem restrictGerm_mem_killedStalk {j : ℕ} (t : (stalkAb R (f x)).obj M) :
    restrictGerm M x t ∈
        killedStalk (inverseImageRing f R.obj) (pullSections hUV b) hx (inverseImageModule f M) j ↔
      t ∈ killedStalk R b (apply_mem hUV hx) M j := by
  rw [mem_killedStalk, mem_killedStalk]
  refine forall₂_congr fun l _ => ?_
  rw [stalkSMul_pullSections hUV b hx M l t]
  exact ⟨fun h => (bijective_restrictGerm (f := f) M x).1 (h.trans (map_zero _).symm),
    fun h => (congrArg _ h).trans (map_zero _)⟩

/-- Coregularity is that on `Y`. -/
theorem isStalkCoregular_pullSections :
    IsStalkCoregular (inverseImageRing f R.obj) (pullSections hUV b) hx (inverseImageModule f M) ↔
      IsStalkCoregular R b (apply_mem hUV hx) M := by
  have hb := bijective_restrictGerm (f := f) M x
  refine ⟨fun h i t ht => ?_, fun h i t ht => ?_⟩
  · obtain ⟨s, hs, hst⟩ := h i _ ((restrictGerm_mem_killedStalk hUV b hx M t).2 ht)
    obtain ⟨s, rfl⟩ := hb.2 s
    exact ⟨s, (restrictGerm_mem_killedStalk hUV b hx M s).1 hs,
      hb.1 ((stalkSMul_pullSections hUV b hx M i s).symm.trans hst)⟩
  · obtain ⟨t, rfl⟩ := hb.2 t
    obtain ⟨s, hs, rfl⟩ := h i t ((restrictGerm_mem_killedStalk hUV b hx M t).1 ht)
    exact ⟨_, (restrictGerm_mem_killedStalk hUV b hx M s).2 hs,
      stalkSMul_pullSections hUV b hx M i s⟩

/-- The images of the first sections correspond. -/
theorem iSup_range_pullSections (j : ℕ) :
    (⨆ l : {l : Fin d // l.1 < j}, (stalkSMul (inverseImageRing f R.obj) (pullSections hUV b) hx
        (inverseImageModule f M) l).range) =
      (⨆ l : {l : Fin d // l.1 < j}, (stalkSMul R b (apply_mem hUV hx) M l).range).map
        (restrictGerm (f := f) M x) := by
  rw [AddSubgroup.map_iSup]
  refine iSup_congr fun l => ?_
  rw [AddMonoidHom.map_range]
  ext m
  constructor
  · rintro ⟨t, rfl⟩
    obtain ⟨t, rfl⟩ := (bijective_restrictGerm (f := f) M x).2 t
    exact ⟨t, (stalkSMul_pullSections hUV b hx M l t).symm⟩
  · rintro ⟨t, rfl⟩
    exact ⟨_, stalkSMul_pullSections hUV b hx M l t⟩

/-- Regularity is that on `Y`. -/
theorem isStalkRegular_pullSections :
    IsStalkRegular (inverseImageRing f R.obj) (pullSections hUV b) hx (inverseImageModule f M) ↔
      IsStalkRegular R b (apply_mem hUV hx) M := by
  have hb := bijective_restrictGerm (f := f) M x
  refine ⟨fun h i t ht => ?_, fun h i t ht => ?_⟩
  · have h' := h i (restrictGerm M x t) (by
      rw [stalkSMul_pullSections hUV b hx M i t, iSup_range_pullSections hUV b hx M]
      exact ⟨_, ht, rfl⟩)
    rw [iSup_range_pullSections hUV b hx M] at h'
    obtain ⟨s, hs, hst⟩ := h'
    exact hb.1 hst ▸ hs
  · obtain ⟨t, rfl⟩ := hb.2 t
    rw [stalkSMul_pullSections hUV b hx M i t, iSup_range_pullSections hUV b hx M] at ht
    obtain ⟨s, hs, hst⟩ := ht
    rw [iSup_range_pullSections hUV b hx M]
    exact ⟨t, h i t (hb.1 hst ▸ hs), rfl⟩

end ClassicalLanglands.SixOperations.SheafRightQuotient

end
