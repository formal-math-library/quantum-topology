/-
A clasped pair of deep slots is deleted.
-/
import Canon.FiniteTypeFoundations.FiniteType.Proofs.LinkedRings.ClaspedSlot
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.AlmostDirect
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.FirstStrand

/-!
# A clasped pair of deep slots

A loop whose first leg runs in a slot of depth `i` is clasped with a loop whose other leg runs in
a slot of depth `j`.  If deep endomorphisms of depth `i + j` may be deleted, so may the pair of
loops: both slots are left with the unit object in place of the leg.

The first loop is replaced by the object of the event form of its slot, which is then the first
band of the other slot.  The braids of that slot which twist this band are products of
commutators with twists of the first two strands, and those may be conjugated by deep braids.

## Main results

* `FiniteTypeFoundations.LinkedRings.inEvent_slotEq_conj_twist`: twists of the object.
* `FiniteTypeFoundations.LinkedRings.claspedPair_slotEq`: the pair is deleted.
-/

open CategoryTheory MonoidalCategory Braid
open scoped commutatorElement

universe v u

noncomputable section

namespace FiniteTypeFoundations.LinkedRings

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
variable {n : ℕ}

/-- A pure braid after a morphism to the bands. -/
theorem crossAction_bandsHom (L : List C) (hL : L.length = n) (x : ↥(PureBraidGroup n))
    (M : List C) (g : prodList M ⟶ prodList L) :
    crossAction n M x.1 ⟨⟨L, g⟩, hL⟩ =
      ⟨⟨L, g ≫ ((bandsHom L hL x : (End (prodList L))ˣ) : End (prodList L))⟩, hL⟩ := by
  obtain ⟨x, hx⟩ := x
  obtain ⟨v, rfl⟩ : ∃ v, BraidGroup.mk n (FreeGroup.mk v) = x := by
    obtain ⟨q, rfl⟩ := BraidGroup.mk_surjective n x
    exact ⟨q.toWord, by rw [FreeGroup.mk_toWord]⟩
  rw [crossAction_mk, bandsHom_mk]
  refine Subtype.ext ?_
  show afterTo g (crossTo (positions v) L) = afterTo g ⟨L, wordMap (positions v) L⟩
  rw [crossTo_eq_wordMap (permuteBy_positions_of_mem hx hL)]

/-- Two pure braids conjugate by a braid which carries the bands to others. -/
theorem bandsHom_conj {L M : List C} (hL : L.length = n) (hM : M.length = n)
    {vg : List (Fin (n - 1) × Bool)} {κ : prodList L ⟶ prodList M}
    (hκ : crossTo (positions vg) L = ⟨M, κ⟩) {w z : ↥(PureBraidGroup n)}
    (hw : BraidGroup.mk n (FreeGroup.mk vg) * w.1 = z.1 * BraidGroup.mk n (FreeGroup.mk vg)) :
    κ ≫ ((bandsHom M hM z : (End (prodList M))ˣ) : End (prodList M)) =
      ((bandsHom L hL w : (End (prodList L))ˣ) : End (prodList L)) ≫ κ := by
  have hg : ∀ f : prodList L ⟶ prodList L,
      crossAction n L (BraidGroup.mk n (FreeGroup.mk vg)) ⟨⟨L, f⟩, hL⟩ =
        ⟨⟨M, f ≫ κ⟩, hM⟩ := fun f => by
    rw [crossAction_mk]
    refine Subtype.ext ?_
    show afterTo f (crossTo (positions vg) L) = _
    rw [hκ]
    rfl
  have h := congrArg (fun b => crossAction n L b ⟨⟨L, 𝟙 _⟩, hL⟩) hw
  simp only [map_mul, Equiv.Perm.mul_apply, crossAction_bandsHom, hg] at h
  simpa using h.symm

/-- The endomorphism of the bands of a pure braid. -/
abbrev braidMap (L : List C) (hL : L.length = n) (x : ↥(PureBraidGroup n)) :
    prodList L ⟶ prodList L :=
  ((bandsHom L hL x : (End (prodList L))ˣ) : End (prodList L))

theorem braidMap_mul (L : List C) (hL : L.length = n) (x y : ↥(PureBraidGroup n)) :
    braidMap L hL (x * y) = braidMap L hL y ≫ braidMap L hL x := by
  simp only [braidMap, map_mul, Units.val_mul]
  rfl

theorem braidMap_one (L : List C) (hL : L.length = n) : braidMap L hL 1 = 𝟙 _ := by
  simp only [braidMap, map_one, Units.val_one]
  rfl

theorem crossTo_positions_shiftLetter {N : ℕ} (h : 1 + N ≤ N + 1) (a : C) (L : List C)
    (vt : List (Fin (N - 1) × Bool)) :
    crossTo (positions (vt.map (shiftLetter 1 h))) (a :: L) =
      consTo a (crossTo (positions vt) L) := by
  rw [← crossTo_shift]
  congr 1
  simp [positions, shiftLetter, List.map_reverse, Function.comp_def, Nat.add_comm 1]

/-- A braid of the other strands leaves the first band alone. -/
theorem braidMap_shift {N : ℕ} (a : C) {L : List C} (hL : L.length = N)
    {x : ↥(PureBraidGroup (N + 1))} {p : ↥(PureBraidGroup N)}
    (hx : x.1 = BraidGroup.shiftHom 1 (by omega : 1 + N ≤ N + 1) p.1) :
    braidMap (a :: L) (by simp [hL]) x = a ◁ braidMap L hL p := by
  obtain ⟨p, hp⟩ := p
  obtain ⟨x, hx'⟩ := x
  obtain ⟨vp, rfl⟩ : ∃ v, BraidGroup.mk N (FreeGroup.mk v) = p := by
    obtain ⟨q, rfl⟩ := BraidGroup.mk_surjective N p
    exact ⟨q.toWord, by rw [FreeGroup.mk_toWord]⟩
  obtain rfl : x = BraidGroup.mk (N + 1)
      (FreeGroup.mk (vp.map (shiftLetter 1 (by omega : 1 + N ≤ N + 1)))) := by
    rw [mk_map_shiftLetter]; exact hx
  simp only [braidMap, bandsHom_mk]
  refine wordMap_eq ?_
  rw [crossTo_positions_shiftLetter, crossTo_eq_wordMap (permuteBy_positions_of_mem hp hL)]
  rfl

/-- The square of the first generator is the double braiding of the first two bands. -/
theorem braidMap_σ_sq {N : ℕ} (a b : C) (R : List C) (hL : (a :: b :: R).length = N)
    (i : Fin (N - 1)) (hi : (i : ℕ) = 0) :
    braidMap (a :: b :: R) hL ⟨BraidGroup.σ i ^ 2, PureBraidGroup.σ_sq_mem i⟩ =
      (α_ a b (prodList R)).inv ≫ Pivotal.monodromy a b ▷ prodList R ≫
        (α_ a b (prodList R)).hom := by
  have hmk : BraidGroup.mk N (FreeGroup.mk [(i, true), (i, true)]) = BraidGroup.σ i ^ 2 := by
    rw [show FreeGroup.mk [(i, true), (i, true)] = FreeGroup.of i * FreeGroup.of i from rfl,
      map_mul, BraidGroup.mk_of, pow_two]
  have hv : BraidGroup.mk N (FreeGroup.mk [(i, true), (i, true)]) ∈ PureBraidGroup N :=
    hmk ▸ PureBraidGroup.σ_sq_mem i
  rw [show (⟨BraidGroup.σ i ^ 2, PureBraidGroup.σ_sq_mem i⟩ : ↥(PureBraidGroup N)) = ⟨_, hv⟩ from
    Subtype.ext hmk.symm]
  simp only [braidMap, bandsHom_mk]
  refine wordMap_eq ?_
  rw [show positions [(i, true), (i, true)] = [(0, true), (0, true)] by simp [positions, hi]]
  refine Sigma.ext rfl (heq_of_eq ?_)
  show ((α_ a b (prodList R)).inv ≫ (β_ a b).hom ▷ prodList R ≫ (α_ b a (prodList R)).hom) ≫
    ((α_ b a (prodList R)).inv ≫ (β_ b a).hom ▷ prodList R ≫ (α_ a b (prodList R)).hom) ≫
      𝟙 (a ⊗ (b ⊗ prodList R)) = _
  simp [Pivotal.monodromy]

/-- A braid which fixes the first place is one of the other strands after a pure one. -/
theorem exists_shift_mul_pure {N : ℕ} (g : BraidGroup (N + 1))
    (hg : BraidGroup.toPerm (N + 1) g 0 = 0) :
    ∃ (τ : BraidGroup N) (p : ↥(PureBraidGroup (N + 1))),
      g = BraidGroup.shiftHom 1 (by omega : 1 + N ≤ N + 1) τ * p.1 := by
  set π := BraidGroup.toPerm (N + 1) g with hπ
  have h0 : ∀ i : Fin N, π i.succ ≠ 0 := fun i h =>
    Fin.succ_ne_zero i (π.injective (h.trans hg.symm))
  have h0' : ∀ i : Fin N, π.symm i.succ ≠ 0 := fun i h =>
    Fin.succ_ne_zero i ((π.symm_apply_eq.1 h).trans hg)
  let π' : Equiv.Perm (Fin N) :=
    { toFun := fun i => (π i.succ).pred (h0 i)
      invFun := fun i => (π.symm i.succ).pred (h0' i)
      left_inv := fun i => by simp
      right_inv := fun i => by simp }
  obtain ⟨τ, hτ⟩ := BraidGroup.toPerm_surjective N π'
  refine ⟨τ, ⟨(BraidGroup.shiftHom 1 (by omega : 1 + N ≤ N + 1) τ)⁻¹ * g, ?_⟩, by simp⟩
  rw [PureBraidGroup.mem_iff, map_mul, map_inv, inv_mul_eq_one, ← hπ]
  refine Equiv.ext fun j => ?_
  induction j using Fin.cases with
  | zero =>
    rw [BraidGroup.toPerm_shiftHom_apply_of_notMem _ _ _ (Or.inl (by simp)), hg]
  | succ j =>
    refine Fin.ext ?_
    rw [BraidGroup.toPerm_shiftHom_apply_of_mem _ _ _ ⟨by simp, by simp; omega⟩]
    have := Fin.val_ne_of_ne (h0 j)
    simp only [Fin.val_zero] at this
    simp [hτ, π', Nat.add_comm 1]
    omega

/-- A twist of the first band, conjugated to the double braiding of the first two bands. -/
private theorem exists_twist_conj (Ly : List C) {x : ↥(PureBraidGroup (Ly.length + 1))}
    {i₀ : Fin (Ly.length + 1 - 1)} {g : BraidGroup (Ly.length + 1)} (hi₀ : (i₀ : ℕ) = 0)
    (hg : BraidGroup.toPerm (Ly.length + 1) g 0 = 0)
    (hx : x.1 = g * BraidGroup.σ i₀ ^ 2 * g⁻¹) :
    ∃ (y : C) (R : List C) (hlen : (y :: R).length = Ly.length)
      (κ : prodList Ly ⟶ prodList (y :: R)) (p σ₂ : ↥(PureBraidGroup (Ly.length + 1)))
      (conj : ↥(PureBraidGroup (Ly.length + 1)) ≃* ↥(PureBraidGroup (Ly.length + 1))),
      IsIso κ ∧ x = conj (p * σ₂ * p⁻¹) ∧
      (∀ (a : C) z, a ◁ κ ≫ braidMap (a :: y :: R) (by simp [← hlen]) z =
        braidMap (a :: Ly) rfl (conj z) ≫ a ◁ κ) ∧
      ∀ a : C, braidMap (a :: y :: R) (by simp [← hlen]) σ₂ =
        (α_ a y (prodList R)).inv ≫ Pivotal.monodromy a y ▷ prodList R ≫
          (α_ a y (prodList R)).hom := by
  obtain ⟨τ, p, hgp⟩ := exists_shift_mul_pure g hg
  let g' := BraidGroup.shiftHom 1 (by omega : 1 + Ly.length ≤ Ly.length + 1) τ
  let σ₂ : ↥(PureBraidGroup (Ly.length + 1)) :=
    ⟨BraidGroup.σ i₀ ^ 2, PureBraidGroup.σ_sq_mem i₀⟩
  let conj : ↥(PureBraidGroup (Ly.length + 1)) ≃* ↥(PureBraidGroup (Ly.length + 1)) :=
    MulAut.conjNormal g'
  have hxconj : x = conj (p * σ₂ * p⁻¹) := Subtype.ext (by
    show x.1 = g' * ((p.1 * BraidGroup.σ i₀ ^ 2 * p.1⁻¹)) * g'⁻¹
    rw [hx, hgp]
    simp only [g']
    group)
  obtain ⟨vt, hvt⟩ : ∃ vt, BraidGroup.mk Ly.length (FreeGroup.mk vt) = τ⁻¹ := by
    obtain ⟨q, hq⟩ := BraidGroup.mk_surjective Ly.length τ⁻¹
    exact ⟨q.toWord, by rw [FreeGroup.mk_toWord, hq]⟩
  obtain ⟨Ly', κ, hκ⟩ : ∃ M κ, crossTo (positions vt) Ly = ⟨M, κ⟩ := ⟨_, _, rfl⟩
  have hlen : Ly'.length = Ly.length :=
    (congrArg (fun y => List.length y.1) hκ).symm.trans (length_permuteBy _ _)
  have hiso : IsIso κ := by
    obtain ⟨h₁, h₂⟩ := Sigma.mk.inj hκ
    subst h₁
    obtain rfl := eq_of_heq h₂
    infer_instance
  have hconj : ∀ (a : C) z, a ◁ κ ≫ braidMap (a :: Ly') (by simp [hlen]) z =
      braidMap (a :: Ly) rfl (conj z) ≫ a ◁ κ := fun a z => by
    refine bandsHom_conj
      (vg := vt.map (shiftLetter 1 (by omega : 1 + Ly.length ≤ Ly.length + 1)))
      (L := a :: Ly) (M := a :: Ly') rfl (by simp [hlen]) ?_ ?_
    · rw [crossTo_positions_shiftLetter, hκ]
      rfl
    · rw [mk_map_shiftLetter, hvt, map_inv]
      show g'⁻¹ * (g' * z.1 * g'⁻¹) = z.1 * g'⁻¹
      group
  obtain ⟨y, R, rfl⟩ : ∃ y R, Ly' = y :: R := List.exists_cons_of_ne_nil fun h => by
    have := i₀.isLt
    rw [h, List.length_nil] at hlen
    omega
  have hσ : ∀ a : C, braidMap (a :: y :: R) (by simp [← hlen]) σ₂ =
      (α_ a y (prodList R)).inv ≫ Pivotal.monodromy a y ▷ prodList R ≫
        (α_ a y (prodList R)).hom := fun a => braidMap_σ_sq a y R _ i₀ hi₀
  exact ⟨y, R, hlen, κ, p, σ₂, conj, hiso, hxconj, hconj, hσ⟩

variable {v w : C} {α : Type*} {Ψ : (v ⟶ w) → α}
variable {s s' : C} {η : 𝟙_ C ⟶ s ⊗ s'} {ev : s ⊗ s' ⟶ 𝟙_ C}

omit [BraidedCategory C] in
private theorem inEvent_id {X Q' Q : C} (U : X ⟶ X ⊗ (Q' ⊗ Q)) (c : Q' ⊗ Q ⟶ 𝟙_ C) (A : C) :
    inEvent U c (𝟙 (Q ⊗ A)) = (U ≫ X ◁ c ≫ (ρ_ X).hom) ▷ A := by
  simp only [inEvent]
  monoidal

/-- A chain from an event is the event around a chain. -/
private theorem chain_eventForm {X B Q' Q : C} (U : X ⟶ X ⊗ (Q' ⊗ Q)) (c : Q' ⊗ Q ⟶ 𝟙_ C)
    (g : s' ⊗ B ⟶ s' ⊗ B) :
    chain η ev (eventForm U c s) g = inEvent U c (chain η ev (Pivotal.monodromy Q s) g) := by
  calc chain η ev (eventForm U c s) g
      = (X ◁ ((λ_ B).inv ≫ η ▷ B) ≫ U ▷ ((s ⊗ s') ⊗ B)) ⊗≫
          X ◁ Q' ◁ (Pivotal.monodromy Q s ▷ (s' ⊗ B)) ⊗≫
            (X ◁ (c ▷ (s ⊗ (s' ⊗ B))) ≫ X ◁ (𝟙_ C ◁ (s ◁ g ⊗≫ (ev ▷ B ≫ (λ_ B).hom)))) ⊗≫
              𝟙 (X ⊗ B) := by
        simp only [chain, MonoidalCategory.tensorHom_def, eventForm]; monoidal
    _ = (U ▷ B ≫ (X ⊗ (Q' ⊗ Q)) ◁ ((λ_ B).inv ≫ η ▷ B)) ⊗≫
          X ◁ Q' ◁ (Pivotal.monodromy Q s ▷ (s' ⊗ B)) ⊗≫
            X ◁ ((Q' ⊗ Q) ◁ (s ◁ g ⊗≫ (ev ▷ B ≫ (λ_ B).hom)) ≫ c ▷ B) ⊗≫ 𝟙 (X ⊗ B) := by
        rw [← MonoidalCategory.whiskerLeft_comp, ← whisker_exchange c, ← whisker_exchange U]
    _ = _ := by simp only [chain, inEvent, MonoidalCategory.tensorHom_def]; monoidal

/-- The slot of a pure braid with the variable as its first band, seen after the other bands. -/
def slotFamily (L : List C) (x : ↥(PureBraidGroup (L.length + 1))) (a : C) :
    prodList L ⊗ a ⟶ prodList L ⊗ a :=
  (β_ (prodList L) a).hom ≫ braidMap (a :: L) rfl x ≫ (β_ (prodList L) a).inv

variable (hpair : ∀ σ B E, SlotEq Ψ (linkedPair η ev σ B E) (clasp σ B E))

include hpair in
/-- **A twist of the object of a deep event may be conjugated by a deep braid.** -/
theorem inEvent_slotEq_conj_twist {i m nx : ℕ}
    (hdeep : ∀ (L : List C) f, IsDeepMap (i + m + 1) L f → SlotEq Ψ f (𝟙 _))
    {Lx : List C} {vc : List (Fin (nx - 1) × Bool)} (hnx : nx = Lx.length + 1)
    (hvc : BraidGroup.mk nx (FreeGroup.mk vc) ∈ PureBraidGroup nx)
    (hc : (⟨_, hvc⟩ : ↥(PureBraidGroup nx)) ∈ pureLCS nx i)
    {Q' Q : C} (U : prodList Lx ⟶ prodList Lx ⊗ (Q' ⊗ Q)) (cc : Q' ⊗ Q ⟶ 𝟙_ C)
    (hF : ∀ a, SlotEq Ψ (headFamily (positions vc) Lx a) (eventForm U cc a))
    (Ly : List C) {i₀ : Fin (Ly.length + 1 - 1)} {g : BraidGroup (Ly.length + 1)}
    (hi₀ : (i₀ : ℕ) = 0) (hg : BraidGroup.toPerm (Ly.length + 1) g 0 = 0)
    {x : ↥(PureBraidGroup (Ly.length + 1))} (hx : x.1 = g * BraidGroup.σ i₀ ^ 2 * g⁻¹)
    (u f t : ↥(PureBraidGroup (Ly.length + 1))) (hf : f ∈ pureLCS _ m) :
    SlotEq Ψ
      (inEvent U cc (A := prodList Ly) (B := prodList Ly)
        (braidMap (Q :: Ly) rfl (u * f * x * f⁻¹ * t)))
      (inEvent U cc (A := prodList Ly) (B := prodList Ly)
        (braidMap (Q :: Ly) rfl (u * x * t))) := by
  obtain ⟨y, R, hlen, κ, p, σ₂, conj, hiso, hxconj, hconj, hσ⟩ :=
    exists_twist_conj Ly hi₀ hg hx
  have key : ∀ z, inEvent U cc (A := prodList Ly) (B := prodList Ly)
      (braidMap (Q :: Ly) rfl (conj z)) = prodList Lx ◁ κ ≫
      inEvent U cc (A := prodList (y :: R)) (B := prodList (y :: R))
        (braidMap (Q :: y :: R) (by simp [← hlen]) z) ≫ prodList Lx ◁ inv κ := fun z => by
    have h := hconj Q z
    have h' : braidMap (Q :: Ly) rfl (conj z) =
        Q ◁ κ ≫ braidMap (Q :: y :: R) (by simp [← hlen]) z ≫ Q ◁ inv κ := by
      have h₂ : Q ◁ κ ≫ Q ◁ inv κ = 𝟙 _ := by
        rw [← MonoidalCategory.whiskerLeft_comp, IsIso.hom_inv_id,
          MonoidalCategory.whiskerLeft_id]
      exact ((congrArg (fun k => k ≫ Q ◁ inv κ) h).trans ((Category.assoc _ _ _).trans
        ((congrArg (fun k => braidMap (Q :: Ly) rfl (conj z) ≫ k) h₂).trans
          (Category.comp_id _)))).symm.trans (Category.assoc _ _ _)
    rw [h']
    exact (inEvent_whiskerLeft_comp U cc κ _).trans
      (congrArg (_ ≫ ·) (inEvent_comp_whiskerLeft U cc _ (inv κ)))
  obtain ⟨u', rfl⟩ := conj.surjective u
  obtain ⟨f', rfl⟩ := conj.surjective f
  obtain ⟨t', rfl⟩ := conj.surjective t
  have hf' : f' ∈ pureLCS _ m := by
    have h := Subgroup.map_mem_lowerCentralSeries conj.symm.toMonoidHom le_top hf
    simpa using h
  have hfp : (p⁻¹ * f' * p)⁻¹ ∈ pureLCS (Ly.length + 1) m := by
    have h := Subgroup.map_mem_lowerCentralSeries
      (MulAut.conj p⁻¹).toMonoidHom le_top hf'
    exact inv_mem (by simpa using h)
  have hcore := inEvent_slotEq_conj (n := Ly.length + 1) hpair hdeep hnx hvc hc U cc hF y R
    (by simp [← hlen]) (p⁻¹ * t') (p⁻¹ * f' * p)⁻¹ (u' * p) hfp
  rw [hxconj, ← map_inv conj, ← map_mul, ← map_mul, ← map_mul, ← map_mul, ← map_mul, ← map_mul,
    key, key]
  refine ((SlotEq.comp_right ?_ _).comp_left _)
  have e₁ : ∀ a b c, braidMap (Q :: y :: R) (by simp [← hlen]) (a * b * σ₂ * b⁻¹ * c) =
      braidMap (Q :: y :: R) (by simp [← hlen]) c ≫
        braidMap (Q :: y :: R) (by simp [← hlen]) b⁻¹ ≫
        ((α_ Q y (prodList R)).inv ≫ Pivotal.monodromy Q y ▷ prodList R ≫
          (α_ Q y (prodList R)).hom) ≫
        braidMap (Q :: y :: R) (by simp [← hlen]) b ≫
          braidMap (Q :: y :: R) (by simp [← hlen]) a := fun a b c => by
    simp only [braidMap_mul, hσ]
    rfl
  have e₂ : ∀ a c, braidMap (Q :: y :: R) (by simp [← hlen]) (a * σ₂ * c) =
      braidMap (Q :: y :: R) (by simp [← hlen]) c ≫
        ((α_ Q y (prodList R)).inv ≫ Pivotal.monodromy Q y ▷ prodList R ≫
          (α_ Q y (prodList R)).hom) ≫
        braidMap (Q :: y :: R) (by simp [← hlen]) a := fun a c => by
    simp only [braidMap_mul, hσ]
    rfl
  refine (SlotEq.of_eq (congrArg (inEvent U cc) ?_)).trans
    (hcore.trans (.of_eq (congrArg (inEvent U cc) ?_)))
  · rw [show u' * f' * (p * σ₂ * p⁻¹) * f'⁻¹ * t' =
      (u' * p) * (p⁻¹ * f' * p) * σ₂ * (p⁻¹ * f' * p)⁻¹ * (p⁻¹ * t') by group, e₁, inv_inv]
    rfl
  · rw [show u' * (p * σ₂ * p⁻¹) * t' = (u' * p) * σ₂ * (p⁻¹ * t') by group, e₂]
    rfl

include hpair in
/-- **A clasped pair of deep slots is deleted.** -/
theorem claspedPair_slotEq {i j : ℕ} (hj : 1 ≤ j)
    (hdeep : ∀ (L : List C) f, IsDeepMap (i + j) L f → SlotEq Ψ f (𝟙 _))
    (Lx Ly : List C) {c : ↥(PureBraidGroup (Lx.length + 1))} (hc : c ∈ pureLCS (Lx.length + 1) i)
    {d : ↥(PureBraidGroup (Ly.length + 1))} (hd : d ∈ pureLCS (Ly.length + 1) j) :
    SlotEq Ψ
      (chain η ev (slotFamily Lx c s)
        (chain η ev (clasp false s' s) (braidMap (s' :: Ly) rfl d)))
      (((ρ_ (prodList Lx)).inv ≫ slotFamily Lx c (𝟙_ C) ≫ (ρ_ (prodList Lx)).hom) ⊗ₘ
        ((λ_ (prodList Ly)).inv ≫ braidMap (𝟙_ C :: Ly) rfl d ≫ (λ_ (prodList Ly)).hom)) := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  -- words of the braids
  have hword : ∀ {k : ℕ} (x : ↥(PureBraidGroup k)), ∃ vx,
      ∃ h : BraidGroup.mk k (FreeGroup.mk vx) ∈ PureBraidGroup k,
        (⟨_, h⟩ : ↥(PureBraidGroup k)) = x := fun {k} x => by
    obtain ⟨q, hq⟩ := BraidGroup.mk_surjective k x.1
    exact ⟨q.toWord, by rw [FreeGroup.mk_toWord, hq]; exact x.2,
      Subtype.ext (by simp only [FreeGroup.mk_toWord, hq])⟩
  obtain ⟨vc, hvc, rfl⟩ := hword c
  have hFa : ∀ a, slotFamily Lx ⟨_, hvc⟩ a = headFamily (positions vc) Lx a := fun a => by
    exact congrArg (fun m => (β_ (prodList Lx) a).hom ≫ m ≫ (β_ (prodList Lx) a).inv)
      (bandsHom_mk (a :: Lx) rfl vc hvc)
  obtain ⟨Q', Q, U, cc, hF⟩ := isEventFamily_headFamily (L := Lx) hpair
    (permuteBy_positions_of_mem hvc List.length_range)
  -- the first loop becomes the object of the event
  obtain ⟨vd, hvd, hd'⟩ := hword d
  have hW : IsEventFamily Ψ fun a => (β_ (prodList Ly) a).hom ≫ braidMap (a :: Ly) rfl d ≫
      (β_ (prodList Ly) a).inv := by
    refine (isEventFamily_headFamily (L := Ly) hpair
      (permuteBy_positions_of_mem hvd List.length_range)).congr fun a => ?_
    subst hd'
    exact (congrArg (fun m => (β_ (prodList Ly) a).hom ≫ m ≫ (β_ (prodList Ly) a).inv)
      (bandsHom_mk (a :: Ly) rfl vd hvd)).symm
  have hlhs : SlotEq Ψ (chain η ev (slotFamily Lx ⟨_, hvc⟩ s)
      (chain η ev (clasp false s' s) (braidMap (s' :: Ly) rfl d)))
      (inEvent U cc (A := prodList Ly) (B := prodList Ly) (braidMap (Q :: Ly) rfl d)) := by
    rw [hFa]
    refine (SlotEq.chain_left η ev (hF s) _).trans ((SlotEq.of_eq (chain_eventForm U cc _)).trans
      (SlotEq.inEvent U cc ?_))
    exact ringLeg_slotEq η ev hpair (fun a => braidMap (a :: Ly) rfl d) hW Q
  refine hlhs.trans ?_
  -- what the twisting braids do
  obtain ⟨r, hr, hact, hrange, hker⟩ := exists_deleteFirst Ly.length
  let S : ↥(PureBraidGroup (Ly.length + 1)) → (prodList Lx ⊗ prodList Ly ⟶
      prodList Lx ⊗ prodList Ly) := fun z =>
    inEvent U cc (A := prodList Ly) (B := prodList Ly) (braidMap (Q :: Ly) rfl z)
  let T : Subgroup ↥(PureBraidGroup (Ly.length + 1)) :=
    { carrier := {x | ∀ u f t, f ∈ pureLCS _ m →
        SlotEq Ψ (S (u * f * x * f⁻¹ * t)) (S (u * x * t))}
      one_mem' := fun u f t _ => .of_eq (by simp [mul_assoc])
      mul_mem' := fun {x y} hx hy u f t hf => by
        have h₁ := hy (u * f * x * f⁻¹) f t hf
        have h₂ := hx u f (y * t) hf
        refine ((SlotEq.of_eq (congrArg S ?_)).trans h₁).trans
          ((SlotEq.of_eq (congrArg S ?_)).trans (h₂.trans (.of_eq (congrArg S ?_)))) <;> group
      inv_mem' := fun {x} hx u f t hf => by
        have h := hx (u * f * x⁻¹ * f⁻¹) f (x⁻¹ * t) hf
        refine (SlotEq.of_eq (congrArg S ?_)).trans (h.symm.trans (.of_eq (congrArg S ?_))) <;>
          group }
  have hgen : ∀ x ∈ {x : ↥(PureBraidGroup (Ly.length + 1)) |
      ∃ (i : Fin (Ly.length + 1 - 1)) (g : BraidGroup (Ly.length + 1)), (i : ℕ) = 0 ∧
        BraidGroup.toPerm (Ly.length + 1) g 0 = 0 ∧ x.1 = g * BraidGroup.σ i ^ 2 * g⁻¹},
      x ∈ T ∧ braidMap (𝟙_ C :: Ly) rfl x = 𝟙 _ := by
    rintro x ⟨i₀, g, hi₀, hg, hx⟩
    refine ⟨fun u f t hf => inEvent_slotEq_conj_twist hpair
      (fun L f hf => hdeep L f (by rwa [show i + (m + 1) = i + m + 1 by omega])) rfl hvc hc
      U cc hF
        Ly hi₀ hg hx u f t hf, ?_⟩
    obtain ⟨y, R, hlen, κ, p, σ₂, conj, hiso, hxconj, hconj, hσ⟩ :=
      exists_twist_conj Ly hi₀ hg hx
    have h := hconj (𝟙_ C) (p * σ₂ * p⁻¹)
    rw [← hxconj] at h
    have hu : braidMap (𝟙_ C :: y :: R) (by simp [← hlen]) σ₂ = 𝟙 _ := by
      rw [hσ]
      simp [Pivotal.monodromy]
      rfl
    rw [braidMap_mul, braidMap_mul, hu, Category.id_comp, ← braidMap_mul, mul_inv_cancel,
      braidMap_one] at h
    have hepi : IsIso (𝟙_ C ◁ κ) := inferInstance
    refine (cancel_mono (𝟙_ C ◁ κ)).1 ?_
    exact h.symm.trans ((Category.comp_id _).trans (Category.id_comp _).symm)
  have hkerT : r.ker ≤ T := hker.trans ((Subgroup.closure_le T).2 fun x hx => (hgen x hx).1)
  have hkerOne : ∀ z ∈ r.ker, braidMap (𝟙_ C :: Ly) rfl z = 𝟙 _ := by
    have hle : r.ker ≤ (bandsHom (𝟙_ C :: Ly) (rfl : _ = Ly.length + 1)).ker :=
      hker.trans ((Subgroup.closure_le _).2 fun x hx => Units.ext (hgen x hx).2)
    exact fun z hz => congrArg Units.val (hle hz)
  let Good : Subgroup ↥(PureBraidGroup (Ly.length + 1)) :=
    { carrier := {z | ∀ u t, SlotEq Ψ (S (u * z * t)) (S (u * t))}
      one_mem' := fun u t => .of_eq (by simp)
      mul_mem' := fun {a b} ha hb u t => by
        refine ((SlotEq.of_eq (congrArg S ?_)).trans (ha u (b * t))).trans
          ((SlotEq.of_eq (congrArg S ?_)).trans (hb u t)) <;> group
      inv_mem' := fun {a} ha u t => by
        exact (SlotEq.of_eq (congrArg S (by group))).trans ((ha (u * a⁻¹) t).symm.trans
          (.of_eq (congrArg S (by group)))) }
  have hcomm : ⁅r.ker.lowerCentralSeries m, r.ker⁆ ≤ Good := by
    refine Subgroup.commutator_le.2 fun f hf a ha u t => ?_
    have hfd : f ∈ pureLCS (Ly.length + 1) m := Subgroup.lowerCentralSeries_mono m le_top hf
    have h := hkerT ha u f (a⁻¹ * t) hfd
    refine ((SlotEq.of_eq (congrArg S ?_)).trans h).trans (.of_eq (congrArg S ?_))
    · rw [commutatorElement_def]; group
    · group
  have hz : d * (r d)⁻¹ ∈ r.ker.lowerCentralSeries (m + 1) := by
    refine Subgroup.mem_lowerCentralSeries_ker_of_idempotent hr hact ?_ (by simp [hr])
    exact mul_mem hd (inv_mem (Subgroup.map_mem_lowerCentralSeries r le_top hd))
  have hzker : d * (r d)⁻¹ ∈ r.ker := Subgroup.lowerCentralSeries_le_self r.ker _ hz
  rw [Subgroup.lowerCentralSeries_succ] at hz
  have hmain := hcomm hz 1 (r d)
  rw [one_mul, one_mul, inv_mul_cancel_right] at hmain
  refine hmain.trans ?_
  -- the rest commutes out
  obtain ⟨q, hq⟩ := hrange d
  have hrd : ∀ a : C, braidMap (a :: Ly) rfl (r d) = a ◁ braidMap Ly rfl q :=
    fun a => braidMap_shift a rfl hq
  have hG : (λ_ (prodList Ly)).inv ≫ braidMap (𝟙_ C :: Ly) rfl d ≫ (λ_ (prodList Ly)).hom =
      braidMap Ly rfl q := by
    conv_lhs => rw [show d = d * (r d)⁻¹ * r d by group, braidMap_mul, hkerOne _ hzker, hrd]
    show (λ_ (prodList Ly)).inv ≫ (𝟙_ C ◁ braidMap Ly rfl q ≫ 𝟙 _) ≫ _ = _
    simp
  have hF₀ : SlotEq Ψ ((ρ_ (prodList Lx)).inv ≫ slotFamily Lx ⟨_, hvc⟩ (𝟙_ C) ≫
      (ρ_ (prodList Lx)).hom) (U ≫ prodList Lx ◁ cc ≫ (ρ_ (prodList Lx)).hom) := by
    rw [hFa]
    refine (((hF (𝟙_ C)).comp_right _).comp_left _).trans (.of_eq ?_)
    simp only [eventForm, Pivotal.monodromy, braiding_tensorUnit_left, braiding_tensorUnit_right]
    monoidal
  have hS : S (r d) = ((U ≫ prodList Lx ◁ cc ≫ (ρ_ (prodList Lx)).hom) ⊗ₘ
      braidMap Ly rfl q) := by
    show inEvent U cc (A := prodList Ly) (B := prodList Ly) (braidMap (Q :: Ly) rfl (r d)) = _
    rw [hrd]
    refine ((congrArg (inEvent U cc) (Category.id_comp _)).symm.trans
      (inEvent_comp_whiskerLeft U cc (𝟙 _) _)).trans ?_
    rw [inEvent_id, MonoidalCategory.tensorHom_def]
  rw [hG, hS]
  have key : ∀ x : prodList Lx ⟶ prodList Lx, (x ⊗ₘ braidMap Ly rfl q) =
      𝟙 (prodList Lx ⊗ prodList Ly) ≫ x ▷ prodList Ly ≫ prodList Lx ◁ braidMap Ly rfl q :=
    fun x => by rw [MonoidalCategory.tensorHom_def, Category.id_comp]
  have key' : ∀ x : prodList Lx ⟶ prodList Lx, x ▷ prodList Ly =
      (𝟙 (prodList Lx ⊗ prodList Ly) ⊗≫ 𝟙 ((𝟙_ C ⊗ prodList Lx) ⊗ prodList Ly)) ≫
        (𝟙_ C ◁ x) ▷ prodList Ly ≫ (𝟙 ((𝟙_ C ⊗ prodList Lx) ⊗ prodList Ly) ⊗≫
          𝟙 (prodList Lx ⊗ prodList Ly)) := fun x => by monoidal
  rw [key, key]
  refine (SlotEq.comp_right ?_ _).comp_left _
  rw [key', key']
  exact hF₀.symm.frame _ _ _ _

end FiniteTypeFoundations.LinkedRings

end
