import Canon.Lemmas.ClassicalLanglands.DerivedTensor.TensorHomSheaf
import Canon.Lemmas.ClassicalLanglands.SixOperations.RelativeDeRhamSheaf

/-!
# Homomorphisms out of a bimodule presented by commuting sections

Let a bimodule `T` over `X` be presented on an open `U` by a section `e` with relations the right
ideal of commuting sections `a` of the ring: `e` generates `T` near every point of `U` and its
annihilator is locally the left ideal of the `a`, as for the transfer bimodule of a projection
and the relative derivations. Then homomorphisms from `T` into a sheaf `N` over an open `W ≤ U`
are the sections of `N` over `W` killed by the `a`.

## Main results

* `SheafRightQuotient.IsPresentedBy`: the presentation.
* `SheafRightQuotient.IsPresentedBy.injective_homEval`,
  `SheafRightQuotient.IsPresentedBy.exists_homEval_eq`: homomorphisms are killed sections.
-/

noncomputable section

universe u

open CategoryTheory TopologicalSpace Opposite

namespace ClassicalLanglands.SixOperations.SheafRightQuotient

open RightQuotient

variable {X : TopCat.{u}} {R R' : Sheaf (Opens.grothendieckTopology X) RingCat.{u}} {U : Opens X}
  {d : ℕ} (T : RelativeBimodule (𝟙 X) R.obj R'.obj) (e : T.carrier.obj (op U))
  (a : Fin d → R.obj.obj (op U))

/-- `e` generates `T` near every point of `U`, and its annihilator is the left ideal of the `a`
near every point. -/
structure IsPresentedBy : Prop where
  /-- The sections kill `e`. -/
  killed : ∀ l, a l • e = 0
  /-- `e` generates locally. -/
  generates : ∀ ⦃W : Opens X⦄ (hW : W ≤ U) (t : T.carrier.obj (op W)), ∀ x ∈ W,
    ∃ (W' : Opens X) (h : W' ≤ W), x ∈ W' ∧
      ∃ r : R.obj.obj (op W'), r • T.res (homOfLE (h.trans hW)) e = T.res (homOfLE h) t
  /-- Relations are locally those of the sections. -/
  relations : ∀ ⦃W : Opens X⦄ (hW : W ≤ U) (r : R.obj.obj (op W)),
    r • T.res (homOfLE hW) e = 0 → ∀ x ∈ W, ∃ (W' : Opens X) (h : W' ≤ W), x ∈ W' ∧
      resRing R h r ∈ leftIdeal (resElts R a (h.trans hW)) d

variable {T e a} (N : SheafOfModules.{u} R)

/-- The sections of `N` over `W` killed by the sections `a`. -/
def killedSections (a : Fin d → R.obj.obj (op U)) {W : Opens X} (hW : W ≤ U) :
    AddSubgroup (N.val.obj (op W)) :=
  ⨅ l, (DistribSMul.toAddMonoidHom (N.val.obj (op W)) (resElts R a hW l)).ker

theorem mem_killedSections {W : Opens X} (hW : W ≤ U) {s : N.val.obj (op W)} :
    s ∈ killedSections N a hW ↔ ∀ l, resElts R a hW l • s = 0 := by
  simp [killedSections, AddSubgroup.mem_iInf]

/-- Restriction of the sections of a sheaf of modules. -/
abbrev sectRes {V W : Opens X} (h : W ≤ V) : N.val.obj (op V) →+ N.val.obj (op W) :=
  (N.val.presheaf.map (homOfLE h).op).hom

theorem sectRes_smul {V W : Opens X} (h : W ≤ V) (r : R.obj.obj (op V)) (s : N.val.obj (op V)) :
    sectRes N h (r • s) = resRing R h r • sectRes N h s :=
  N.val.map_smul (homOfLE h).op r s

theorem sectRes_sectRes {V W W' : Opens X} (h : W ≤ V) (h' : W' ≤ W) (s : N.val.obj (op V)) :
    sectRes N h' (sectRes N h s) = sectRes N (h'.trans h) s :=
  (ConcreteCategory.congr_hom (N.val.presheaf.map_comp (homOfLE h).op (homOfLE h').op) s).symm

theorem bimoduleRes_smul {V W : Opens X} (h : W ≤ V) (r : R.obj.obj (op V))
    (t : T.carrier.obj (op V)) :
    T.res (homOfLE h) (r • t) = resRing R h r • T.res (homOfLE h) t :=
  T.res_smul _ r t

theorem bimoduleRes_res {V W W' : Opens X} (h : W ≤ V) (h' : W' ≤ W) (t : T.carrier.obj (op V)) :
    T.res (homOfLE h') (T.res (homOfLE h) t) = T.res (homOfLE (h'.trans h)) t :=
  (T.res_comp _ _ t).symm

/-- Two sections agreeing near every point agree. -/
theorem eq_of_sectRes_eq {V : Opens X} {s s' : N.val.obj (op V)}
    (h : ∀ x ∈ V, ∃ (W : Opens X) (hW : W ≤ V), x ∈ W ∧ sectRes N hW s = sectRes N hW s') :
    s = s' := by
  choose W hW hxW hs using fun x : V ↦ h x x.2
  exact TopCat.Sheaf.eq_of_locally_eq' ⟨N.val.presheaf, N.isSheaf⟩ W V (fun x ↦ homOfLE (hW x))
    (fun x hx ↦ Opens.mem_iSup.2 ⟨⟨x, hx⟩, hxW _⟩) _ _ hs

variable (T e) in
/-- The value of a homomorphism at `e`. -/
def homEval {W : Opens X} (hW : W ≤ U) : T.homSections N.val W →+ N.val.obj (op W) :=
  AddMonoidHom.mk' (fun φ ↦ φ.1 ⟨W, le_rfl⟩ (T.res (homOfLE hW) e)) fun _ _ ↦ rfl

namespace IsPresentedBy

variable (hT : IsPresentedBy T e a)
include hT

theorem homEval_mem {W : Opens X} (hW : W ≤ U) (φ : T.homSections N.val W) :
    homEval T e N hW φ ∈ killedSections N a hW :=
  (mem_killedSections N hW).2 fun l ↦ by
    change resElts R a hW l • φ.1 ⟨W, le_rfl⟩ (T.res (homOfLE hW) e) = 0
    rw [← LinearMap.map_smul, ← bimoduleRes_smul, hT.killed l, map_zero, map_zero]

/-- An operator killing `e` kills the killed sections. -/
theorem smul_eq_zero {W : Opens X} (hW : W ≤ U) {s : N.val.obj (op W)}
    (hs : s ∈ killedSections N a hW) {r : R.obj.obj (op W)}
    (hr : r • T.res (homOfLE hW) e = 0) : r • s = 0 := by
  refine eq_of_sectRes_eq N fun x hx ↦ ?_
  obtain ⟨W', h, hxW', hr'⟩ := hT.relations hW r hr x hx
  refine ⟨W', h, hxW', ?_⟩
  rw [map_zero, sectRes_smul]
  refine (Submodule.span_le.2 ?_ : leftIdeal (resElts R a (h.trans hW)) d ≤
    LinearMap.ker (LinearMap.toSpanSingleton _ _ (sectRes N h s))) hr'
  rintro _ ⟨l, -, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
  change resRing R (h.trans hW) (a l) • sectRes N h s = 0
  rw [← resRing_resRing R hW h, ← sectRes_smul, (mem_killedSections N hW).1 hs l, map_zero]

theorem exists_unique_value {W : Opens X} (hW : W ≤ U) {s : N.val.obj (op W)}
    (hs : s ∈ killedSections N a hW) {Z : Opens X} (hZ : Z ≤ W) (t : T.carrier.obj (op Z)) :
    ∃! u : N.val.obj (op Z), ∀ ⦃W' : Opens X⦄ (h : W' ≤ Z) (r : R.obj.obj (op W')),
      r • T.res (homOfLE ((h.trans hZ).trans hW)) e = T.res (homOfLE h) t →
        sectRes N h u = r • sectRes N (h.trans hZ) s := by
  choose V hV hxV r hr using fun x : Z ↦ hT.generates (hZ.trans hW) t x x.2
  have hcov : Z ≤ iSup V := fun x hx ↦ Opens.mem_iSup.2 ⟨⟨x, hx⟩, hxV _⟩
  have key : ∀ {W₁ W₂ W' : Opens X} (h₁ : W₁ ≤ Z) (h₂ : W₂ ≤ Z) (k₁ : W' ≤ W₁) (k₂ : W' ≤ W₂)
      (r₁ : R.obj.obj (op W₁)) (r₂ : R.obj.obj (op W₂)),
      r₁ • T.res (homOfLE ((h₁.trans hZ).trans hW)) e = T.res (homOfLE h₁) t →
      r₂ • T.res (homOfLE ((h₂.trans hZ).trans hW)) e = T.res (homOfLE h₂) t →
      sectRes N k₁ (r₁ • sectRes N (h₁.trans hZ) s) =
        sectRes N k₂ (r₂ • sectRes N (h₂.trans hZ) s) := by
    intro W₁ W₂ W' h₁ h₂ k₁ k₂ r₁ r₂ e₁ e₂
    rw [sectRes_smul, sectRes_smul, sectRes_sectRes, sectRes_sectRes, ← sub_eq_zero, ← sub_smul]
    have e₁' := congrArg (T.res (homOfLE k₁)) e₁
    have e₂' := congrArg (T.res (homOfLE k₂)) e₂
    rw [bimoduleRes_smul, bimoduleRes_res, bimoduleRes_res] at e₁' e₂'
    refine hT.smul_eq_zero N (((k₁.trans h₁).trans hZ).trans hW) ?_ ?_
    · refine (mem_killedSections N _).2 fun l ↦ ?_
      change resRing R _ (a l) • sectRes N _ s = 0
      rw [← resRing_resRing R hW ((k₁.trans h₁).trans hZ), ← sectRes_smul,
        (mem_killedSections N hW).1 hs l, map_zero]
    · rw [sub_smul, e₁', e₂', sub_self]
  obtain ⟨u, hu, huniq⟩ := TopCat.Sheaf.existsUnique_gluing' ⟨N.val.presheaf, N.isSheaf⟩ V Z
    (fun x ↦ homOfLE (hV x)) hcov (fun x ↦ r x • sectRes N ((hV x).trans hZ) s)
    fun x y ↦ key (hV x) (hV y) inf_le_left inf_le_right (r x) (r y) (hr x) (hr y)
  change N.val.obj (op Z) at u
  refine ⟨u, fun W' h r' hr' ↦ ?_, fun u' hu' ↦ huniq u' fun x ↦ hu' (hV x) (r x) (hr x)⟩
  refine eq_of_sectRes_eq N fun x hx ↦
    ⟨W' ⊓ V ⟨x, h hx⟩, inf_le_left, ⟨hx, hxV _⟩, ?_⟩
  rw [sectRes_sectRes, ← sectRes_sectRes N (hV ⟨x, h hx⟩) inf_le_right u]
  refine (congrArg (sectRes N inf_le_right) (hu ⟨x, h hx⟩)).trans ?_
  exact key (hV _) h inf_le_right inf_le_left _ r' (hr _) hr'

/-- The homomorphism with value a given killed section. -/
theorem exists_homEval_eq {W : Opens X} (hW : W ≤ U) {s : N.val.obj (op W)}
    (hs : s ∈ killedSections N a hW) : ∃ φ : T.homSections N.val W, homEval T e N hW φ = s := by
  choose g hg huniq using fun (Z : RelativeBimodule.Inside (𝟙 X) W) t ↦
    hT.exists_unique_value N hW hs (show Z.1 ≤ W from Z.2) t
  have hsurj : ∀ (Z : RelativeBimodule.Inside (𝟙 X) W) (t : T.carrier.obj (op Z.1)), ∀ x ∈ Z.1,
      ∃ (W' : Opens X) (h : W' ≤ Z.1), x ∈ W' ∧ ∃ r : R.obj.obj (op W'),
        r • T.res (homOfLE ((h.trans Z.2).trans hW)) e = T.res (homOfLE h) t :=
    fun Z t ↦ hT.generates ((show Z.1 ≤ W from Z.2).trans hW) t
  let ψ : T.HomFamily N.val W := fun Z ↦
    { toFun := g Z
      map_add' := fun t t' ↦ eq_of_sectRes_eq N fun x hx ↦ by
        obtain ⟨W₁, h₁, hx₁, r₁, e₁⟩ := hsurj Z t x hx
        obtain ⟨W₂, h₂, hx₂, r₂, e₂⟩ := hsurj Z t' x hx
        have h : W₁ ⊓ W₂ ≤ Z.1 := inf_le_left.trans h₁
        have e₁' := congrArg (T.res (homOfLE (inf_le_left : W₁ ⊓ W₂ ≤ W₁))) e₁
        have e₂' := congrArg (T.res (homOfLE (inf_le_right : W₁ ⊓ W₂ ≤ W₂))) e₂
        rw [bimoduleRes_smul, bimoduleRes_res, bimoduleRes_res] at e₁' e₂'
        refine ⟨_, h, ⟨hx₁, hx₂⟩, ?_⟩
        rw [map_add, hg Z t h _ e₁', hg Z t' h _ e₂',
          hg Z (t + t') h _ (by rw [add_smul, map_add, e₁', e₂'] :
            (resRing R inf_le_left r₁ + resRing R inf_le_right r₂) • _ = _), add_smul]
      map_smul' := fun c t ↦ eq_of_sectRes_eq N fun x hx ↦ by
        obtain ⟨W₁, h₁, hx₁, r₁, e₁⟩ := hsurj Z t x hx
        refine ⟨W₁, h₁, hx₁, ?_⟩
        rw [RingHom.id_apply, sectRes_smul, hg Z t h₁ _ e₁,
          hg Z (c • t) h₁ _ (by rw [mul_smul, e₁, bimoduleRes_smul] :
            (resRing R h₁ c * r₁) • _ = _), mul_smul] }
  have hψ : ψ ∈ T.homSections N.val W := fun Z Z' i t ↦ eq_of_sectRes_eq N fun x hx ↦ by
    obtain ⟨W₁, h₁, hx₁, r₁, e₁⟩ := hsurj Z t x (i.le hx)
    refine ⟨W₁ ⊓ Z'.1, inf_le_right, ⟨hx₁, hx⟩, ?_⟩
    have h : W₁ ⊓ Z'.1 ≤ Z.1 := inf_le_left.trans h₁
    have e₁' := congrArg (T.res (homOfLE (inf_le_left : W₁ ⊓ Z'.1 ≤ W₁))) e₁
    rw [bimoduleRes_smul, bimoduleRes_res, bimoduleRes_res] at e₁'
    refine (hg Z' (T.res i t) inf_le_right _ (e₁'.trans (T.res_comp i _ t))).trans
      ((hg Z t h _ e₁').symm.trans ?_)
    exact (sectRes_sectRes N i.le inf_le_right (g Z t)).symm
  refine ⟨⟨ψ, hψ⟩, (huniq ⟨W, le_rfl⟩ _ s fun W' h r hr ↦ ?_).symm⟩
  rw [bimoduleRes_res] at hr
  have h0 : (r - 1) • T.res (homOfLE (h.trans hW)) e = 0 := by
    rw [sub_smul, one_smul, hr, sub_self]
  have := hT.smul_eq_zero N (h.trans hW) (s := sectRes N h s)
    ((mem_killedSections N _).2 fun l ↦ by
      change resRing R _ (a l) • sectRes N h s = 0
      rw [← resRing_resRing R hW h, ← sectRes_smul, (mem_killedSections N hW).1 hs l, map_zero]) h0
  rw [sub_smul, one_smul, sub_eq_zero] at this
  exact this.symm

/-- A homomorphism is determined by its value at `e`. -/
theorem injective_homEval {W : Opens X} (hW : W ≤ U) :
    Function.Injective (homEval T e N hW) := by
  refine (injective_iff_map_eq_zero _).2 fun φ hφ ↦ T.homSections_ext fun Z t ↦ ?_
  refine eq_of_sectRes_eq N fun x hx ↦ ?_
  have hZ : Z.1 ≤ W := Z.2
  obtain ⟨W', h, hxW', r, hr⟩ := hT.generates (hZ.trans hW) t x hx
  refine ⟨W', h, hxW', ?_⟩
  have h₁ := φ.2 Z ⟨W', (h.trans hZ : W' ≤ W)⟩ (homOfLE h) t
  rw [← hr, LinearMap.map_smul, ← bimoduleRes_res hW (h.trans hZ),
    φ.2 ⟨W, le_rfl⟩ ⟨W', (h.trans hZ : W' ≤ W)⟩ (homOfLE (h.trans hZ))] at h₁
  refine h₁.symm.trans ((congrArg (fun z ↦ r • sectRes N (h.trans hZ) z) hφ).trans ?_)
  rw [map_zero, smul_zero]
  exact (map_zero (sectRes N h)).symm

end IsPresentedBy

end ClassicalLanglands.SixOperations.SheafRightQuotient

end
