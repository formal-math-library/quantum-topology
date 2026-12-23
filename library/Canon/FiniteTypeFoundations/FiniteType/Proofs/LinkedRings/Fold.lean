/-
The removable braids are closed under folding.
-/
import Canon.FiniteTypeFoundations.FiniteType.Proofs.LinkedRings.LastBand
import Canon.FiniteTypeFoundations.FiniteType.Proofs.LinkedRings.Removable
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.LinkedRings.Ribbon

/-!
# Removable braids are closed under folding

When a framed ring is the opposite twist of what it surrounds, the double braiding of two bands is
a framed ring around both, with twists of the single bands.  A pure braid which, with a further
band, commutes up to replacement with the loops of that band so commutes with the double braiding
of two of its bands.

## Main results

* `FiniteTypeFoundations.LinkedRings.isFoldClosed_removable`.
-/

open CategoryTheory MonoidalCategory
open Canon (BraidGroup)
open Canon.BraidGroup (toPerm σ natGen inclusion lastLoops lastLoop IsFoldClosed)
open scoped commutatorElement

universe v u

noncomputable section

namespace FiniteTypeFoundations.LinkedRings

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
variable {k : ℕ}

/-- A braid read on the two last bands and the product of the others. -/
private def twoMap (z : BraidGroup (k + 2)) (X : List C) (a b : C) :
    prodList X ⊗ (a ⊗ b) ⟶ prodList X ⊗ (a ⊗ b) :=
  (lastTwoIso X a b).inv ≫ pureMap z (X ++ [a] ++ [b]) ≫ (lastTwoIso X a b).hom

private theorem twoMap_eq (z : BraidGroup (k + 2)) (X : List C) (a b : C) :
    twoMap z X a b = (α_ _ a b).inv ≫ (lastIso X a).inv ▷ b ≫ lastMap z (X ++ [a]) b ≫
      (lastIso X a).hom ▷ b ≫ (α_ _ a b).hom := by
  simp [twoMap, lastTwoIso, lastMap]

variable {X : List C} (hX : X.length = k)

include hX in
private theorem twoMap_mul {x y : BraidGroup (k + 2)} (hx : toPerm x = 1) (hy : toPerm y = 1)
    (a b : C) : twoMap (x * y) X a b = twoMap y X a b ≫ twoMap x X a b := by
  simp [twoMap, pureMap_mul hx hy (L := X ++ [a] ++ [b]) (by simp [hX])]

include hX in
private theorem twoMap_comp_whiskerLeft {z : BraidGroup (k + 2)} (hz : toPerm z = 1) (a : C)
    {b b' : C} (h : b ⟶ b') :
    twoMap z X a b ≫ prodList X ◁ (a ◁ h) = prodList X ◁ (a ◁ h) ≫ twoMap z X a b' := by
  have n := lastMap_naturality hz (L := X ++ [a]) (by simp [hX]) h
  rw [twoMap_eq, twoMap_eq]
  calc _ = (α_ _ a b).inv ≫ (lastIso X a).inv ▷ b ≫ lastMap z (X ++ [a]) b ≫
        ((lastIso X a).hom ▷ b ≫ (prodList X ⊗ a) ◁ h) ≫ (α_ _ a b').hom := by simp
    _ = (α_ _ a b).inv ≫ (lastIso X a).inv ▷ b ≫ (lastMap z (X ++ [a]) b ≫
        prodList (X ++ [a]) ◁ h) ≫ (lastIso X a).hom ▷ b' ≫ (α_ _ a b').hom := by
        rw [← whisker_exchange]; simp
    _ = (α_ _ a b).inv ≫ ((lastIso X a).inv ▷ b ≫ prodList (X ++ [a]) ◁ h) ≫
        lastMap z (X ++ [a]) b' ≫ (lastIso X a).hom ▷ b' ≫ (α_ _ a b').hom := by
        rw [n]; simp
    _ = _ := by rw [← whisker_exchange]; simp

include hX in
private theorem twoMap_swap {z : BraidGroup (k + 2)} (hz : toPerm z = 1) (a b : C) :
    twoMap z X a b ≫ prodList X ◁ (β_ a b).hom = prodList X ◁ (β_ a b).hom ≫
      twoMap (natGen (k + 2) k * z * (natGen (k + 2) k)⁻¹) X b a := by
  subst hX
  set s := natGen (X.length + 2) X.length
  have hz' : toPerm (s * z * s⁻¹) = 1 := by simp [hz]
  have h₁ := (crosses_pureMap hz (L := X ++ [a] ++ [b]) (by simp)).mul (crosses_lastTwo X a b)
  have h₂ := (crosses_lastTwo X a b).mul
    (crosses_pureMap hz' (L := X ++ [b] ++ [a]) (by simp))
  rw [inv_mul_cancel_right] at h₂
  have e := congrArg (fun u => (lastTwoIso X a b).inv ≫ u ≫ (lastTwoIso X b a).hom)
    (h₁.unique h₂)
  simpa [twoMap] using e

include hX in
private theorem twoMap_comp_whiskerRight {z : BraidGroup (k + 2)} (hz : toPerm z = 1) {a a' : C}
    (g : a ⟶ a') (b : C) :
    twoMap z X a b ≫ prodList X ◁ (g ▷ b) = prodList X ◁ (g ▷ b) ≫ twoMap z X a' b := by
  set z' := natGen (k + 2) k * z * (natGen (k + 2) k)⁻¹
  have hz' : toPerm z' = 1 := by simp [z', hz]
  rw [← cancel_mono (prodList X ◁ (β_ a' b).hom), Category.assoc, Category.assoc,
    twoMap_swap hX hz, ← MonoidalCategory.whiskerLeft_comp,
    BraidedCategory.braiding_naturality_left, MonoidalCategory.whiskerLeft_comp,
    reassoc_of% twoMap_swap hX hz, twoMap_comp_whiskerLeft hX hz',
    ← MonoidalCategory.whiskerLeft_comp_assoc, ← BraidedCategory.braiding_naturality_left,
    MonoidalCategory.whiskerLeft_comp_assoc]

/-- The loop around the last two strands is a double braiding with their product. -/
private theorem lastMap_loopBoth (X : List C) (a b t : C) :
    lastMap (natGen (X.length + 3) (X.length + 1) * natGen (X.length + 3) X.length ^ 2 *
      natGen (X.length + 3) (X.length + 1)) (X ++ [a] ++ [b]) t =
      (lastTwoIso X a b).hom ▷ t ≫ (α_ _ _ t).hom ≫
        prodList X ◁ Pivotal.monodromy (a ⊗ b) t ≫ (α_ _ _ t).inv ≫
          (lastTwoIso X a b).inv ▷ t := by
  have h₁ := crosses_lastTwo (X ++ [a]) b t
  have h₃ := crosses_lastTwo (X ++ [a]) t b
  rw [List.length_append, List.length_singleton] at h₁ h₃
  have h₂ := (crosses_lastTwo X a t).mul (crosses_lastTwo X t a)
  rw [← pow_two] at h₂
  have h₂' := h₂.append_last b
  rw [map_pow, Canon.BraidGroup.inclusion_natGen (X.length + 2).le_succ
    (show X.length < X.length + 2 - 1 by omega)] at h₂'
  have h := h₁.mul (h₂'.mul h₃)
  refine Crosses.lastMap_eq ((congrArg (Crosses _ _ _) ?_).mp h)
  simp only [lastTwoIso, Iso.trans_hom, Iso.trans_inv, whiskerRightIso_hom, whiskerRightIso_inv,
    Category.assoc, comp_whiskerRight, Iso.inv_hom_id_assoc, Pivotal.monodromy,
    BraidedCategory.braiding_tensor_left_hom, BraidedCategory.braiding_tensor_right_hom,
    inv_hom_whiskerRight_assoc]
  set P := prodList (X ++ [a])
  set e := lastIso X a
  calc _ = (lastIso (X ++ [a] ++ [b]) t).hom ≫ (lastIso (X ++ [a]) b).hom ▷ t ⊗≫
        (P ◁ (β_ b t).hom ≫ e.hom ▷ (t ⊗ b)) ⊗≫
          prodList X ◁ ((β_ a t).hom ≫ (β_ t a).hom) ▷ b ⊗≫
            (e.inv ▷ (t ⊗ b) ≫ P ◁ (β_ t b).hom) ⊗≫
              (lastIso (X ++ [a]) b).inv ▷ t ≫ (lastIso (X ++ [a] ++ [b]) t).inv := by
        simp only [P, e, comp_whiskerRight]
        monoidal
    _ = _ := by
        rw [whisker_exchange, ← whisker_exchange e.inv]
        monoidal

variable {v w : C} {α : Type*} {Ψ : (v ⟶ w) → α}

/-- A braid which commutes with the loops of a further band up to replacement, read on the bands
and that one. -/
private theorem whiskerRight_comm_lastMap {m : ℕ} {z l : BraidGroup (m + 1)}
    {y : BraidGroup m} (hy : toPerm y = 1) (hl : toPerm l = 1) (hzy : z = inclusion m.le_succ y)
    (h : ⁅z, l⁆ ∈ removable Ψ (m + 1)) {L : List C} (hL : L.length = m) (t : C) :
    SlotEq Ψ (pureMap y L ▷ t ≫ lastMap l L t) (lastMap l L t ≫ pureMap y L ▷ t) := by
  subst hzy
  set Y := inclusion m.le_succ y
  have hY : toPerm Y = 1 := Canon.BraidGroup.toPerm_inclusion _ _ hy
  have hc : SlotEq Ψ (lastMap ⁅Y, l⁆ L t) (𝟙 _) :=
    (((h.2 (L ++ [t]) (by simp [hL])).comp_right _).comp_left _).trans (.of_eq (by simp))
  have e : lastMap (l * Y) L t ≫ lastMap ⁅Y, l⁆ L t = lastMap (Y * l) L t := by
    rw [← lastMap_mul (by simp [hY, hl]) (by simp [hY, hl]) hL]
    congr 1
    simp only [commutatorElement_def]
    group
  have h' := (hc.comp_left (lastMap (l * Y) L t))
  rw [e, Category.comp_id, lastMap_mul hl hY hL, lastMap_mul hY hl hL,
    lastMap_inclusion hy hL] at h'
  exact h'.symm

variable {s s' : C} (η : 𝟙_ C ⟶ s ⊗ s') (ev : s ⊗ s' ⟶ 𝟙_ C)

omit [BraidedCategory C] in
private theorem SlotEq.closeLoop {V : C} {f g : V ⊗ s ⟶ V ⊗ s}
    (h : SlotEq Ψ f g) : SlotEq Ψ (closeLoop η ev f) (closeLoop η ev g) := by
  have key : ∀ u : V ⊗ s ⟶ V ⊗ s, LinkedRings.closeLoop η ev u =
      ((ρ_ V).inv ≫ V ◁ η ⊗≫ 𝟙 ((V ⊗ s) ⊗ s')) ≫ u ▷ s' ≫
        (𝟙 ((V ⊗ s) ⊗ s') ⊗≫ V ◁ ev ≫ (ρ_ V).hom) := fun u => by
    simp only [LinkedRings.closeLoop]; monoidal
  rw [key, key]
  exact ((h.whiskerRight s').comp_right _).comp_left _

variable {θ : 𝟭 C ≅ 𝟭 C}
  (hθ : ∀ X Y : C, θ.hom.app (X ⊗ Y) =
    Pivotal.monodromy X Y ≫ (θ.hom.app X ⊗ₘ θ.hom.app Y))
  (hring : ∀ e σ X, SlotEq Ψ (closeLoop η ev (clasp σ X s ≫ X ◁ twistSign θ e s))
    (twistSign θ (!e) X))

include hX hθ hring in
/-- The case of the last two bands. -/
private theorem twoMap_comm_clasp {z : BraidGroup (k + 2)} (hz : toPerm z = 1)
    (h : ∀ f, ⁅inclusion (k + 2).le_succ z, lastLoops (k + 2) f⁆ ∈ removable Ψ (k + 3))
    (a b : C) :
    SlotEq Ψ (twoMap z X a b ≫ prodList X ◁ Pivotal.monodromy a b)
      (prodList X ◁ Pivotal.monodromy a b ≫ twoMap z X a b) := by
  subst hX
  set P := prodList X ⊗ (a ⊗ b)
  set Z := twoMap z X a b
  let F : P ⊗ s ⟶ P ⊗ s :=
    (α_ _ _ s).hom ≫ prodList X ◁ Pivotal.monodromy (a ⊗ b) s ≫ (α_ _ _ s).inv
  have hF : SlotEq Ψ (Z ▷ s ≫ F) (F ≫ Z ▷ s) := by
    set r := natGen (X.length + 3) (X.length + 1)
    set q := natGen (X.length + 3) X.length
    have hl : lastLoops (X.length + 2) (FreeGroup.of (Fin.last X.length).castSucc *
        FreeGroup.of (Fin.last (X.length + 1))) = r * q ^ 2 * r := by
      rw [map_mul, lastLoops, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of,
        Canon.BraidGroup.lastLoop_castSucc, Canon.BraidGroup.lastLoop_last,
        Canon.BraidGroup.lastLoop_last, map_pow,
        Canon.BraidGroup.inclusion_natGen (X.length + 2).le_succ
          (show X.length < X.length + 2 - 1 by omega)]
      show r * q ^ 2 * r⁻¹ * r ^ 2 = _
      group
    have hp : toPerm (r * q ^ 2 * r) = 1 := hl ▸ Canon.BraidGroup.toPerm_lastLoops _
    have h' := (((whiskerRight_comm_lastMap hz hp rfl (hl ▸ h _)
      (L := X ++ [a] ++ [b]) (by simp) s).comp_right ((lastTwoIso X a b).hom ▷ s))).comp_left
        ((lastTwoIso X a b).inv ▷ s)
    rw [lastMap_loopBoth] at h'
    refine ((SlotEq.of_eq ?_).trans h').trans (.of_eq ?_) <;> simp [F, Z, twoMap]
  let G : P ⊗ s ⟶ P ⊗ s := F ≫ P ◁ twistSign θ false s
  have hG : SlotEq Ψ (Z ▷ s ≫ G) (G ≫ Z ▷ s) := by
    refine ((SlotEq.of_eq (Category.assoc _ _ _).symm).trans
      (hF.comp_right (P ◁ twistSign θ false s))).trans (.of_eq ?_)
    simp only [G, Category.assoc]
    rw [whisker_exchange]
  have hcl : SlotEq Ψ (Z ≫ closeLoop η ev G) (closeLoop η ev G ≫ Z) := by
    refine ((SlotEq.of_eq ?_).trans (SlotEq.closeLoop η ev hG)).trans
      (.of_eq (closeLoop_comp_whiskerRight η ev G Z))
    calc Z ≫ closeLoop η ev G
        = (ρ_ P).inv ≫ (Z ▷ 𝟙_ C ≫ P ◁ η) ⊗≫ G ▷ s' ⊗≫ P ◁ ev ≫ (ρ_ P).hom := by
          simp only [closeLoop]; monoidal
      _ = _ := by rw [← whisker_exchange]; simp only [closeLoop]; monoidal
  have hM : Pivotal.monodromy a b =
      θ.hom.app (a ⊗ b) ≫ (θ.inv.app a ⊗ₘ θ.inv.app b) := by
    simp [hθ]
  have hr : SlotEq Ψ (closeLoop η ev G) (prodList X ◁ θ.hom.app (a ⊗ b)) := by
    refine (SlotEq.of_eq ?_).trans ((hring false true (a ⊗ b)).whiskerLeft (prodList X))
    simp only [G, F, P, closeLoop, clasp]
    monoidal
  have hn : Z ≫ prodList X ◁ (θ.inv.app a ⊗ₘ θ.inv.app b) =
      prodList X ◁ (θ.inv.app a ⊗ₘ θ.inv.app b) ≫ Z := by
    simp only [MonoidalCategory.tensorHom_def, MonoidalCategory.whiskerLeft_comp, Category.assoc, Z,
      reassoc_of% twoMap_comp_whiskerRight (X := X) rfl hz (θ.inv.app a) b]
    exact congrArg _ (twoMap_comp_whiskerLeft rfl hz a (θ.inv.app b))
  rw [hM, MonoidalCategory.whiskerLeft_comp, Category.assoc, ← hn, ← Category.assoc,
    ← Category.assoc]
  exact ((((hr.symm.comp_left Z).trans hcl).trans (hr.comp_right Z))).comp_right _

/-- A generator is a conjugate of the last one. -/
private theorem exists_conj_last : ∀ (d k i : ℕ), i + d = k →
    ∃ b : BraidGroup (k + 2), b * natGen (k + 2) k * b⁻¹ = natGen (k + 2) i
  | 0, k, i, h => ⟨1, by obtain rfl : i = k := h; group⟩
  | d + 1, k, i, h => by
    obtain ⟨b, hb⟩ := exists_conj_last d k (i + 1) (by omega)
    refine ⟨natGen (k + 2) i * natGen (k + 2) (i + 1) * natGen (k + 2) i * b, ?_⟩
    have e := Canon.BraidGroup.natGen_braid (n := k + 2) (i := i) (by omega)
    set p := natGen (k + 2) i
    set q := natGen (k + 2) (i + 1)
    calc p * q * p * b * natGen (k + 2) k * (p * q * p * b)⁻¹
        = p * q * p * (b * natGen (k + 2) k * b⁻¹) * (p * q * p)⁻¹ := by group
      _ = p * (q * p * q) * (p * q * p)⁻¹ := by rw [hb]; group
      _ = p := by rw [← e]; group

include hθ hring in
/-- **The removable braids are closed under folding.** -/
theorem isFoldClosed_removable : IsFoldClosed (removable Ψ) where
  normal := removable_normal
  fold m i z hz h := by
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by have := i.isLt; omega⟩
    set A := natGen (k + 2) k ^ 2
    have hA : toPerm A = 1 := Canon.BraidGroup.toPerm_natGen_sq _ _
    -- the last two bands
    have key : ∀ z : BraidGroup (k + 2), toPerm z = 1 →
        (∀ f, ⁅inclusion (k + 2).le_succ z, lastLoops (k + 2) f⁆ ∈ removable Ψ (k + 3)) →
          ⁅z, A⁆ ∈ removable Ψ (k + 2) := by
      intro z hz h
      refine ⟨by simp [hz, hA], fun L' hL' => ?_⟩
      obtain ⟨L₁, b, rfl⟩ :=
        (List.eq_nil_or_concat' L').resolve_left (by rintro rfl; simp at hL')
      obtain ⟨X, a, rfl⟩ :=
        (List.eq_nil_or_concat' L₁).resolve_left (by rintro rfl; simp at hL')
      have hX : X.length = k := by simpa using hL'
      suffices hs : SlotEq Ψ (twoMap ⁅z, A⁆ X a b) (𝟙 _) by
        have := (hs.comp_left (lastTwoIso X a b).hom).comp_right (lastTwoIso X a b).inv
        simpa [twoMap] using this
      have hc : twoMap A X a b = prodList X ◁ Pivotal.monodromy a b := by
        subst hX
        rw [twoMap_eq, lastMap_clasp]
        simp
      have hz' : toPerm z⁻¹ = 1 := by rw [map_inv, hz, inv_one]
      have hA' : toPerm A⁻¹ = 1 := by rw [map_inv, hA, inv_one]
      have e : twoMap ⁅z, A⁆ X a b = twoMap A⁻¹ X a b ≫ twoMap z⁻¹ X a b ≫
          twoMap A X a b ≫ twoMap z X a b := by
        rw [commutatorElement_def, twoMap_mul hX (by simp [hz, hA]) hA',
          twoMap_mul hX (by simp [hz, hA]) hz', twoMap_mul hX hz hA]
      have hone : ∀ {x : BraidGroup (k + 2)}, toPerm x = 1 →
          twoMap x⁻¹ X a b ≫ twoMap x X a b = 𝟙 _ := fun {x} hx => by
        simp [twoMap, reassoc_of% (pureMap_comp_inv hx (L := X ++ [a] ++ [b]) (by simp [hX])).2]
      rw [e, hc]
      refine ((((twoMap_comm_clasp hX η ev hθ hring hz h a b).symm).comp_left _).comp_left _).trans
        (.of_eq ?_)
      rw [reassoc_of% hone hz, ← hc, hone hA]
    -- any two neighbours
    obtain ⟨b, hb⟩ := exists_conj_last (k - i) k i (by have := i.isLt; omega)
    have hσ : σ i ^ 2 = b * A * b⁻¹ := by
      rw [← conj_pow, hb, Canon.BraidGroup.natGen_val]
    have h' : ∀ f, ⁅inclusion (k + 2).le_succ (b⁻¹ * z * b), lastLoops (k + 2) f⁆ ∈
        removable Ψ (k + 3) := fun f => by
      have := (removable_normal (Ψ := Ψ) (k + 3)).conj_mem _ (h (Canon.BraidGroup.loopAction b f))
        (inclusion (k + 2).le_succ b)⁻¹
      rw [Canon.BraidGroup.lastLoops_loopAction] at this
      convert this using 1
      simp only [map_mul, map_inv, commutatorElement_def]
      group
    have hk := (removable_normal (Ψ := Ψ) (k + 2)).conj_mem _
      (key (b⁻¹ * z * b) (by simp [hz]) h') b
    rw [hσ]
    convert hk using 1
    simp only [commutatorElement_def]
    group

end FiniteTypeFoundations.LinkedRings

end
