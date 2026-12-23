import Canon.Lemmas.ClassicalLanglands.DerivedTensor.BimoduleIso
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.StalkTorModule

/-!
# Bimodules generated from the right by one section

Let two bimodules over `X` be sheaves generated from the right on an open `U` by sections with
the same annihilators on germs. If every local section of the ring acting from the left moves
both generators by one section of the ring acting from the right, then the bimodules are
isomorphic on `U`: the transfer bimodules of a projection are compared in this way.

## Main results

* `ClassicalLanglands.RelativeBimodule.nonempty_isoOn_of_rightGenerated`.
-/

noncomputable section

universe u

open CategoryTheory TopologicalSpace Opposite

namespace ClassicalLanglands.RelativeBimodule

open DerivedTensor (moduleGerm moduleGerm_res moduleGerm_smul)

variable {X : TopCat.{u}} {S R : (Opens X)ᵒᵖ ⥤ RingCat.{u}}

/-- A section of the ring acting from the right on a section over the same open. -/
abbrev rightMul (T : RelativeBimodule (𝟙 X) S R) {W : Opens X} (r : R.obj (op W)) :
    T.carrier.obj (op W) →ₗ[S.obj (op W)] T.carrier.obj (op W) :=
  T.act (U := W) (V := W) (fun _ hx ↦ hx) (MulOpposite.op r)

theorem res_rightMul (T : RelativeBimodule (𝟙 X) S R) {W W' : Opens X} (h : W' ≤ W)
    (r : R.obj (op W)) (t : T.carrier.obj (op W)) :
    T.res (homOfLE h) (T.rightMul r t) =
      T.rightMul (R.map (homOfLE h).op r) (T.res (homOfLE h) t) :=
  (T.act_map_left (homOfLE h) (V := W) le_rfl r t).trans
    (T.act_map_right (U := W') (homOfLE h) le_rfl r _).symm

theorem rightMul_mul (T : RelativeBimodule (𝟙 X) S R) {W : Opens X} (r r' : R.obj (op W))
    (t : T.carrier.obj (op W)) : T.rightMul (r * r') t = T.rightMul r' (T.rightMul r t) :=
  LinearMap.congr_fun (map_mul (T.act (U := W) (V := W) le_rfl) (MulOpposite.op r')
    (MulOpposite.op r)) t

/-- Restriction of an equation between a translate and a restricted section. -/
theorem res_translate (T : RelativeBimodule (𝟙 X) S R) {U V W W' : Opens X} {hU : W ≤ U}
    {hV : W ≤ V} (h : W' ≤ W) {r : R.obj (op W)} {e : T.carrier.obj (op U)}
    {t : T.carrier.obj (op V)}
    (he : T.rightMul r (T.res (homOfLE hU) e) = T.res (homOfLE hV) t) :
    T.rightMul (R.map (homOfLE h).op r) (T.res (homOfLE (h.trans hU)) e) =
      T.res (homOfLE (h.trans hV)) t := by
  have := congrArg (T.res (homOfLE h)) he
  rwa [res_rightMul, ← res_comp, ← res_comp] at this

/-- The bimodule is generated from the right by `e` near every point of `U`. -/
def IsRightGeneratedBy (T : RelativeBimodule (𝟙 X) S R) {U : Opens X}
    (e : T.carrier.obj (op U)) : Prop :=
  ∀ ⦃W : Opens X⦄ (hW : W ≤ U) (t : T.carrier.obj (op W)), ∀ x ∈ W,
    ∃ (W' : Opens X) (h : W' ≤ W), x ∈ W' ∧ ∃ r : R.obj (op W'),
      T.rightMul r (T.res (homOfLE (h.trans hW)) e) = T.res (homOfLE h) t

variable (T₁ T₂ : RelativeBimodule (𝟙 X) S R) {U : Opens X} (e₁ : T₁.carrier.obj (op U))
  (e₂ : T₂.carrier.obj (op U))

/-- Near every point of `V` the two sections are the same translate of the two generators. -/
def SameTranslate {V : Opens X} (hV : V ≤ U) (t : T₁.carrier.obj (op V))
    (s : T₂.carrier.obj (op V)) : Prop :=
  ∀ x ∈ V, ∃ (W : Opens X) (h : W ≤ V), x ∈ W ∧ ∃ r : R.obj (op W),
    T₁.rightMul r (T₁.res (homOfLE (h.trans hV)) e₁) = T₁.res (homOfLE h) t ∧
      T₂.rightMul r (T₂.res (homOfLE (h.trans hV)) e₂) = T₂.res (homOfLE h) s

/-- The annihilators of the generators agree on germs. -/
def SameAnnihilator : Prop :=
  ∀ ⦃W : Opens X⦄ (hW : W ≤ U) (r : R.obj (op W)) (x : X) (hx : x ∈ W),
    moduleGerm T₁.carrier W x hx (T₁.rightMul r (T₁.res (homOfLE hW) e₁)) = 0 ↔
      moduleGerm T₂.carrier W x hx (T₂.rightMul r (T₂.res (homOfLE hW) e₂)) = 0

variable {T₁ T₂ e₁ e₂} {V : Opens X} {hV : V ≤ U}

theorem SameTranslate.symm {t : T₁.carrier.obj (op V)} {s : T₂.carrier.obj (op V)}
    (h : SameTranslate T₁ T₂ e₁ e₂ hV t s) : SameTranslate T₂ T₁ e₂ e₁ hV s t := fun x hx ↦
  let ⟨W, hW, hxW, r, h₁, h₂⟩ := h x hx
  ⟨W, hW, hxW, r, h₂, h₁⟩

theorem SameTranslate.res {t : T₁.carrier.obj (op V)} {s : T₂.carrier.obj (op V)}
    (h : SameTranslate T₁ T₂ e₁ e₂ hV t s) {V' : Opens X} (i : V' ⟶ V) :
    SameTranslate T₁ T₂ e₁ e₂ (i.le.trans hV) (T₁.res i t) (T₂.res i s) := fun x hx ↦ by
  obtain ⟨W, hW, hxW, r, h₁, h₂⟩ := h x (i.le hx)
  refine ⟨W ⊓ V', inf_le_right, ⟨hxW, hx⟩, R.map (homOfLE inf_le_left).op r, ?_, ?_⟩
  · rw [← res_comp]
    exact T₁.res_translate inf_le_left h₁
  · rw [← res_comp]
    exact T₂.res_translate inf_le_left h₂

theorem SameTranslate.add {t t' : T₁.carrier.obj (op V)} {s s' : T₂.carrier.obj (op V)}
    (h : SameTranslate T₁ T₂ e₁ e₂ hV t s) (h' : SameTranslate T₁ T₂ e₁ e₂ hV t' s') :
    SameTranslate T₁ T₂ e₁ e₂ hV (t + t') (s + s') := fun x hx ↦ by
  obtain ⟨W, hW, hxW, r, h₁, h₂⟩ := h x hx
  obtain ⟨W', hW', hxW', r', h₁', h₂'⟩ := h' x hx
  have a₁ := T₁.res_translate (inf_le_left : W ⊓ W' ≤ W) h₁
  have a₂ := T₂.res_translate (inf_le_left : W ⊓ W' ≤ W) h₂
  have b₁ := T₁.res_translate (inf_le_right : W ⊓ W' ≤ W') h₁'
  have b₂ := T₂.res_translate (inf_le_right : W ⊓ W' ≤ W') h₂'
  refine ⟨W ⊓ W', inf_le_left.trans hW, ⟨hxW, hxW'⟩,
    R.map (homOfLE inf_le_left).op r + R.map (homOfLE inf_le_right).op r', ?_, ?_⟩
  · rw [map_add, rightMul, MulOpposite.op_add, map_add, LinearMap.add_apply]
    exact congrArg₂ (· + ·) a₁ b₁
  · rw [map_add, rightMul, MulOpposite.op_add, map_add, LinearMap.add_apply]
    exact congrArg₂ (· + ·) a₂ b₂

/-- A right translate of a same translate is one. -/
theorem SameTranslate.act {t : T₁.carrier.obj (op V)} {s : T₂.carrier.obj (op V)}
    (h : SameTranslate T₁ T₂ e₁ e₂ hV t s) {W : Opens X} (hW : V ≤ W) (r : R.obj (op W)) :
    SameTranslate T₁ T₂ e₁ e₂ hV (T₁.act (V := W) hW (MulOpposite.op r) t)
      (T₂.act (V := W) hW (MulOpposite.op r) s) := fun x hx ↦ by
  obtain ⟨W', hW', hxW', q, h₁, h₂⟩ := h x hx
  refine ⟨W', hW', hxW', q * R.map (homOfLE (hW'.trans hW)).op r, ?_, ?_⟩
  · rw [rightMul_mul, h₁]
    exact ((T₁.act_map_left (homOfLE hW') hW r t).trans
      (T₁.act_map_right (homOfLE (hW'.trans hW)) (U := W') (fun _ hy ↦ hy) r _).symm).symm
  · rw [rightMul_mul, h₂]
    exact ((T₂.act_map_left (homOfLE hW') hW r s).trans
      (T₂.act_map_right (homOfLE (hW'.trans hW)) (U := W') (fun _ hy ↦ hy) r _).symm).symm

theorem SameTranslate.moduleGerm_eq_zero (hann : SameAnnihilator T₁ T₂ e₁ e₂)
    {t : T₁.carrier.obj (op V)} {s : T₂.carrier.obj (op V)}
    (h : SameTranslate T₁ T₂ e₁ e₂ hV t s) {x : X} (hx : x ∈ V)
    (ht : moduleGerm T₁.carrier V x hx t = 0) : moduleGerm T₂.carrier V x hx s = 0 := by
  obtain ⟨W, hW, hxW, r, h₁, h₂⟩ := h x hx
  rw [← moduleGerm_res hW hxW] at ht ⊢
  exact (congrArg _ h₂.symm).trans
    ((hann (hW.trans hV) r x hxW).1 ((congrArg _ h₁).trans ht))

/-- The section corresponding to a given one is unique. -/
theorem SameTranslate.unique (hsheaf₂ : TopCat.Presheaf.IsSheaf T₂.carrier.presheaf)
    (hann : SameAnnihilator T₁ T₂ e₁ e₂) {t : T₁.carrier.obj (op V)}
    {s s' : T₂.carrier.obj (op V)} (h : SameTranslate T₁ T₂ e₁ e₂ hV t s)
    (h' : SameTranslate T₁ T₂ e₁ e₂ hV t s') : s = s' :=
  TopCat.Presheaf.section_ext
    (⟨T₂.carrier.presheaf, hsheaf₂⟩ : TopCat.Sheaf AddCommGrpCat.{u} X) V s s' fun x hx ↦ by
      obtain ⟨W, hW, hxW, r, h₁, h₂⟩ := h x hx
      obtain ⟨W', hW', hxW', r', h₁', h₂'⟩ := h' x hx
      have hO : x ∈ W ⊓ W' := ⟨hxW, hxW'⟩
      have a₁ := T₁.res_translate (inf_le_left : W ⊓ W' ≤ W) h₁
      have a₂ := T₂.res_translate (inf_le_left : W ⊓ W' ≤ W) h₂
      have b₁ := T₁.res_translate (inf_le_right : W ⊓ W' ≤ W') h₁'
      have b₂ := T₂.res_translate (inf_le_right : W ⊓ W' ≤ W') h₂'
      have key : SameTranslate T₁ T₂ e₁ e₂ ((inf_le_left.trans hW).trans hV)
          (0 : T₁.carrier.obj (op (W ⊓ W')))
          (T₂.res (homOfLE (inf_le_left.trans hW)) s -
            T₂.res (homOfLE (inf_le_left.trans hW)) s') :=
        fun y hy ↦ ⟨W ⊓ W', le_rfl, hy,
          R.map (homOfLE inf_le_left).op r - R.map (homOfLE inf_le_right).op r', by
            rw [map_zero, rightMul, MulOpposite.op_sub, map_sub, LinearMap.sub_apply]
            exact sub_eq_zero.2 (a₁.trans b₁.symm), by
            rw [map_sub, ← res_comp, ← res_comp, rightMul, MulOpposite.op_sub, map_sub,
              LinearMap.sub_apply]
            exact congrArg₂ (· - ·) a₂ b₂⟩
      have h0 := key.moduleGerm_eq_zero hann hO (map_zero _)
      rw [map_sub, sub_eq_zero] at h0
      exact (moduleGerm_res (inf_le_left.trans hW) hO s).symm.trans
        (h0.trans (moduleGerm_res (inf_le_left.trans hW) hO s'))

variable (hV) in
/-- Every section has a corresponding one. -/
theorem existsUnique_sameTranslate (hsheaf₂ : TopCat.Presheaf.IsSheaf T₂.carrier.presheaf)
    (hann : SameAnnihilator T₁ T₂ e₁ e₂) (hgen₁ : T₁.IsRightGeneratedBy e₁)
    (t : T₁.carrier.obj (op V)) : ∃! s, SameTranslate T₁ T₂ e₁ e₂ hV t s := by
  choose W hW hxW r hr using fun x : V ↦ hgen₁ hV t x.1 x.2
  let loc (x : V) : T₂.carrier.obj (op (W x)) :=
    T₂.rightMul (r x) (T₂.res (homOfLE ((hW x).trans hV)) e₂)
  have hloc : ∀ x, SameTranslate T₁ T₂ e₁ e₂ ((hW x).trans hV) (T₁.res (homOfLE (hW x)) t)
      (loc x) := fun x y hy ↦ ⟨W x, le_rfl, hy, r x, by
        rw [← res_comp]
        exact hr x, by rw [show homOfLE (le_refl (W x)) = 𝟙 _ from rfl, res_id]⟩
  obtain ⟨s, hs, -⟩ := TopCat.Sheaf.existsUnique_gluing'
    (⟨T₂.carrier.presheaf, hsheaf₂⟩ : TopCat.Sheaf AddCommGrpCat.{u} X) W V
    (fun x ↦ homOfLE (hW x)) (fun x hx ↦ Opens.mem_iSup.2 ⟨⟨x, hx⟩, hxW _⟩) loc fun x y ↦ by
      refine SameTranslate.unique hsheaf₂ hann ((hloc x).res (homOfLE inf_le_left)) ?_
      rw [← res_comp]
      have := (hloc y).res (homOfLE (inf_le_right : W x ⊓ W y ≤ W y))
      rw [← res_comp] at this
      exact this
  refine existsUnique_of_exists_of_unique ⟨s, fun x hx ↦ ⟨W ⟨x, hx⟩, hW _, hxW _, r _, hr _,
    (hs _).symm⟩⟩ fun s s' h h' ↦ SameTranslate.unique hsheaf₂ hann h h'

variable (T₁ T₂ e₁ e₂) in
/-- Local left translates of both generators by the same sections. -/
def SameLeftTranslates : Prop :=
  ∀ ⦃W : Opens X⦄ (hW : W ≤ U) (c : S.obj (op W)), ∀ x ∈ W,
    ∃ (W' : Opens X) (h : W' ≤ W), x ∈ W' ∧ ∃ b : R.obj (op W'),
      S.map (homOfLE h).op c • T₁.res (homOfLE (h.trans hW)) e₁ =
          T₁.rightMul b (T₁.res (homOfLE (h.trans hW)) e₁) ∧
        S.map (homOfLE h).op c • T₂.res (homOfLE (h.trans hW)) e₂ =
          T₂.rightMul b (T₂.res (homOfLE (h.trans hW)) e₂)

theorem SameTranslate.smul (hleft : SameLeftTranslates T₁ T₂ e₁ e₂)
    {t : T₁.carrier.obj (op V)} {s : T₂.carrier.obj (op V)}
    (h : SameTranslate T₁ T₂ e₁ e₂ hV t s) (c : S.obj (op V)) :
    SameTranslate T₁ T₂ e₁ e₂ hV (c • t) (c • s) := fun x hx ↦ by
  obtain ⟨W, hW, hxW, r, h₁, h₂⟩ := h x hx
  obtain ⟨W', hW', hxW', b, c₁, c₂⟩ :=
    hleft (hW.trans hV) (S.map (homOfLE hW).op c) x hxW
  refine ⟨W', hW'.trans hW, hxW', b * R.map (homOfLE hW').op r, ?_, ?_⟩
  · have a := T₁.res_translate hW' h₁
    rw [rightMul_mul, ← c₁, map_smul, res_smul]
    exact congrArg₂ (· • ·) (ConcreteCategory.congr_hom
      (S.map_comp (homOfLE hW).op (homOfLE hW').op) c).symm a
  · have a := T₂.res_translate hW' h₂
    rw [rightMul_mul, ← c₂, map_smul, res_smul]
    exact congrArg₂ (· • ·) (ConcreteCategory.congr_hom
      (S.map_comp (homOfLE hW).op (homOfLE hW').op) c).symm a

/-- **Bimodules generated from the right with the same annihilators are isomorphic.** -/
theorem nonempty_isoOn_of_rightGenerated
    (hsheaf₁ : TopCat.Presheaf.IsSheaf T₁.carrier.presheaf)
    (hsheaf₂ : TopCat.Presheaf.IsSheaf T₂.carrier.presheaf)
    (hann : SameAnnihilator T₁ T₂ e₁ e₂) (hgen₁ : T₁.IsRightGeneratedBy e₁)
    (hgen₂ : T₂.IsRightGeneratedBy e₂) (hleft : SameLeftTranslates T₁ T₂ e₁ e₂) :
    Nonempty (IsoOn T₁ T₂ U) := by
  have hann' : SameAnnihilator T₂ T₁ e₂ e₁ := fun W hW r x hx ↦ (hann hW r x hx).symm
  choose φ hφ huniq using fun (V : Opens X) (hV : V ≤ U) ↦
    existsUnique_sameTranslate hV hsheaf₂ hann hgen₁
  choose ψ hψ huniq' using fun (V : Opens X) (hV : V ≤ U) ↦
    existsUnique_sameTranslate hV hsheaf₁ hann' hgen₂
  exact ⟨{
    app := fun V hV ↦
      { toFun := φ V hV
        invFun := ψ V hV
        left_inv := fun t ↦ (huniq' V hV _ t (hφ V hV t).symm).symm
        right_inv := fun s ↦ (huniq V hV _ s (hψ V hV s).symm).symm
        map_add' := fun t t' ↦ (huniq V hV _ _ ((hφ V hV t).add (hφ V hV t'))).symm }
    app_res := fun i hV t ↦ (huniq _ _ _ _ ((hφ _ hV t).res i)).symm
    app_smul := fun hV c t ↦ (huniq _ hV _ _ ((hφ _ hV t).smul hleft c)).symm
    app_act := fun hV _ h r t ↦ (huniq _ hV _ _ ((hφ _ hV t).act h r)).symm }⟩

end ClassicalLanglands.RelativeBimodule

end
