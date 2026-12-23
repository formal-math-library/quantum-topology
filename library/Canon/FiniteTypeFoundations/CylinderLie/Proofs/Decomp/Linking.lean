/-
The leaves of a plat count only by linking.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Decomp.LeafEvent
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Decomp.LeafFront
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Decomp.PairTwists
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.LeafCentral
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.LeafMoves

/-!
# Leaves by linking

With a deep braid plugged on its leaves, a plat depends on the leaves only through the image of
its braid after they are forgotten and through linking: a twist of a first leg may be conjugated
anywhere, as the leaf is brought inside the event of its arc, and one of a second leg is undone
at the cap by twists of first legs.

## Main results

* `FiniteTypeFoundations.LinkedRings.exists_plug_leafPlat_inEvent`: a plat inside the event of
  one of its arcs.
* `FiniteTypeFoundations.LinkedRings.plug_leafPlat_linking`: the leaves count only by linking.
-/

open CategoryTheory MonoidalCategory Braid

universe v u

noncomputable section

namespace FiniteTypeFoundations.LinkedRings

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
variable {s s' : C} (η : 𝟙_ C ⟶ s ⊗ s') (ev : s ⊗ s' ⟶ 𝟙_ C)
variable {v w : C} {α : Type*} {Ψ : (v ⟶ w) → α}
variable (hpair : ∀ σ B E, SlotEq Ψ (linkedPair η ev σ B E) (clasp σ B E))

omit [BraidedCategory C] in
private theorem whiskerRight_slide {S W A A' V : C} (F : S ⟶ S ⊗ W) (e : A ⟶ A')
    (g : W ⊗ A' ⟶ V) : F ▷ A ≫ (α_ S W A).hom ≫ S ◁ (W ◁ e ≫ g) =
      S ◁ e ≫ F ▷ A' ≫ (α_ S W A').hom ≫ S ◁ g := by
  rw [whisker_exchange_assoc, MonoidalCategory.whiskerLeft_comp, associator_naturality_right_assoc]

/-- A plugged plat with one arc in front of the bands: the other first legs are born and die
around its braid. -/
theorem exists_plug_leafPlat_front {Z T : C} {L : List C} {n N : ℕ} (i : Fin (n + 1))
    (c : ↥(PureBraidGroup (n + 1))) (hN : (L ++ legsList s s' (n + 1)).length = N)
    (ι : Z ⟶ prodList L) (τ : prodList L ⟶ T) (κ : Fin (n + 1) → (s ⊗ s' ⟶ 𝟙_ C)) :
    ∃ (D E : C) (vc : List (Fin (n + 1 - 1) × Bool))
      (hvc : BraidGroup.mk (n + 1) (FreeGroup.mk vc) ∈ PureBraidGroup (n + 1))
      (g : BraidGroup (n + 1))
      (pre : Z ⟶ prodList (List.replicate n s) ⊗ ((D ⊗ E) ⊗ (prodList L ⊗ arcsObj s s' n)))
      (post : prodList (List.replicate n s) ⊗ ((D ⊗ E) ⊗ prodList L) ⟶ T),
      (⟨_, hvc⟩ : ↥(PureBraidGroup (n + 1))) = MulAut.conjNormal g c ∧
      ∀ x, plug η ev c (leafPlat hN ι x τ κ) = pre ≫
        (leafArc η ev (prodList (List.replicate n s))
            (headFamily (positions vc) (List.replicate n s) s) ▷
              ((D ⊗ E) ⊗ (prodList L ⊗ arcsObj s s' n)) ≫ (α_ _ _ _).hom ≫
          prodList (List.replicate n s) ◁
            ((α_ _ _ _).inv ≫ passLeaf s s' D E ▷ (prodList L ⊗ arcsObj s s' n) ≫
              (α_ _ _ _).hom ≫ (D ⊗ E) ◁ ((α_ _ _ _).inv ≫
                (β_ (prodList L) (s ⊗ s')).inv ▷ arcsObj s s' n ≫ (α_ _ _ _).hom ≫
                prodList L ◁ (insArc s s' i ≫ (legsIso s s' (n + 1)).inv) ≫
                (appendIso L (legsList s s' (n + 1))).hom ≫ braidMap _ hN x ≫
                (appendIso L (legsList s s' (n + 1))).inv ≫
                prodList L ◁ ((legsIso s s' (n + 1)).hom ≫ capsList κ) ≫ (ρ_ _).hom))) ≫
        post := by
  obtain ⟨D, E, a, δ, κ₁, w, hw, hrow⟩ := exists_rowMap_isolate η ev i
  let g := (carryBraid (n + 1) w)⁻¹
  obtain ⟨vc, hvc⟩ : ∃ vc, BraidGroup.mk (n + 1) (FreeGroup.mk vc) =
      (MulAut.conjNormal g c).1 := by
    obtain ⟨q, hq⟩ := BraidGroup.mk_surjective _ (MulAut.conjNormal g c).1
    exact ⟨q.toWord, by rw [FreeGroup.mk_toWord, hq]⟩
  have hmem : BraidGroup.mk (n + 1) (FreeGroup.mk vc) ∈ PureBraidGroup (n + 1) :=
    hvc ▸ (MulAut.conjNormal g c).2
  let S := prodList (List.replicate n s)
  let P := prodList L
  let A := arcsObj s s' n
  refine ⟨D, E, vc, hmem, g,
    ι ≫ (ρ_ P).inv ≫ P ◁ a ⊗≫ (β_ P (S ⊗ (D ⊗ E))).hom ▷ A ⊗≫ 𝟙 (S ⊗ ((D ⊗ E) ⊗ (P ⊗ A))),
    (α_ S (D ⊗ E) P).inv ≫ δ ▷ P ≫ (λ_ P).hom ≫ τ, Subtype.ext hvc, fun x => ?_⟩
  -- the family of the arc
  obtain ⟨F, hFdef⟩ : ∃ F : S ⊗ s ⟶ S ⊗ s,
      F = headFamily (positions vc) (List.replicate n s) s := ⟨_, rfl⟩
  have hF : κ₁.hom ≫ braidMap (List.replicate (n + 1) s) List.length_replicate c ≫ κ₁.inv = F := by
    obtain ⟨ρc, hρc⟩ : ∃ ρc : prodList (List.replicate (n + 1) s) ⟶
        prodList (List.replicate (n + 1) s),
        ρc = braidMap (List.replicate (n + 1) s) List.length_replicate c := ⟨_, rfl⟩
    obtain ⟨ρ', hρ'⟩ : ∃ ρ' : s ⊗ S ⟶ s ⊗ S,
        ρ' = wordMap (positions vc) (s :: List.replicate n s) := ⟨_, rfl⟩
    have hk : ((β_ S s).inv ≫ κ₁.hom) ≫ ρc = ρ' ≫ (β_ S s).inv ≫ κ₁.hom := by
      have h := comp_braidMap_carry List.length_replicate List.length_replicate hw c
      rw [← hρc, show MulAut.conjNormal (carryBraid (n + 1) w)⁻¹ c = ⟨_, hmem⟩ from
        Subtype.ext hvc.symm] at h
      rw [hρ', ← bandsHom_mk (s :: List.replicate n s)
        (by simp : (s :: List.replicate n s).length = n + 1) vc hmem]
      exact h
    rw [← hρc, hFdef]
    show κ₁.hom ≫ ρc ≫ κ₁.inv =
      (β_ S s).hom ≫ wordMap (positions vc) (s :: List.replicate n s) ≫ (β_ S s).inv
    rw [← hρ']
    have h := congrArg (fun m => (β_ S s).hom ≫ m ≫ κ₁.inv) hk
    simp only [Category.assoc, Iso.hom_inv_id, Iso.hom_inv_id_assoc, Category.comp_id] at h
    exact h
  rw [← hFdef]
  obtain ⟨ρx, hρx⟩ : ∃ ρx : prodList (L ++ legsList s s' (n + 1)) ⟶
      prodList (L ++ legsList s s' (n + 1)),
      ρx = braidMap (L ++ legsList s s' (n + 1)) hN x := ⟨_, rfl⟩
  let K : P ⊗ ((s ⊗ s') ⊗ A) ⟶ P :=
    P ◁ (insArc s s' i ≫ (legsIso s s' (n + 1)).inv) ≫
      (appendIso L (legsList s s' (n + 1))).hom ≫ ρx ≫
      (appendIso L (legsList s s' (n + 1))).inv ≫
      P ◁ ((legsIso s s' (n + 1)).hom ≫ capsList κ) ≫ (ρ_ P).hom
  let B := S ⊗ (D ⊗ E)
  let G : B ⟶ B ⊗ (s ⊗ s') :=
    leafArc η ev S F ▷ (D ⊗ E) ⊗≫ S ◁ passLeaf s s' D E ⊗≫ 𝟙 ((S ⊗ (D ⊗ E)) ⊗ (s ⊗ s'))
  have hcl : clasped η ev (n + 1) (braidMap (List.replicate (n + 1) s) List.length_replicate c) =
      a ⊗≫ G ▷ A ⊗≫ δ ▷ ((s ⊗ s') ⊗ A) ⊗≫ insArc s s' i := by
    rw [clasped_eq_rowMap, hrow, ← MonoidalCategory.whiskerLeft_comp,
      ← MonoidalCategory.whiskerLeft_comp, hF]
    simp only [G, leafArc, S, A, B]
    monoidal
  have hout :
      plug η ev c (leafPlat hN ι x τ κ) = ι ≫ (ρ_ P).inv ≫
        P ◁ (clasped η ev (n + 1) (braidMap (List.replicate (n + 1) s) List.length_replicate c) ≫
          (legsIso s s' (n + 1)).inv) ≫ (appendIso L (legsList s s' (n + 1))).hom ≫ ρx ≫
        (appendIso L (legsList s s' (n + 1))).inv ≫
        P ◁ ((legsIso s s' (n + 1)).hom ≫ capsList κ) ≫ (ρ_ P).hom ≫ τ := by
    simp only [plug, leafPlat, MonoidalCategory.tensorHom_def ι,
      MonoidalCategory.tensorHom_def' τ, Category.assoc]
    rw [← rightUnitor_naturality, ← hρx, whisker_exchange_assoc ι,
      ← rightUnitor_inv_naturality_assoc]
    simp only [P, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  have hδ : P ◁ δ ≫ (ρ_ P).hom = (β_ P B).hom ≫ δ ▷ P ≫ (λ_ P).hom := by
    rw [← BraidedCategory.braiding_naturality_right_assoc, braiding_tensorUnit_right]
    simp
  have hG : P ◁ G ⊗≫ (β_ P B).hom ▷ (s ⊗ s') =
      (β_ P B).hom ⊗≫ G ▷ P ⊗≫ B ◁ (β_ P (s ⊗ s')).inv ⊗≫ 𝟙 ((B ⊗ P) ⊗ (s ⊗ s')) := by
    calc _ = P ◁ G ⊗≫ (β_ P B).hom ▷ (s ⊗ s') ⊗≫
          B ◁ ((β_ P (s ⊗ s')).hom ≫ (β_ P (s ⊗ s')).inv) ⊗≫ 𝟙 ((B ⊗ P) ⊗ (s ⊗ s')) := by
          rw [Iso.hom_inv_id]; monoidal
      _ = 𝟙 _ ⊗≫ (P ◁ G ≫ (β_ P (B ⊗ (s ⊗ s'))).hom) ⊗≫ B ◁ (β_ P (s ⊗ s')).inv ⊗≫
          𝟙 ((B ⊗ P) ⊗ (s ⊗ s')) := by
          rw [BraidedCategory.braiding_tensor_right_hom P B (s ⊗ s')]; monoidal
      _ = _ := by rw [BraidedCategory.braiding_naturality_right]; monoidal
  rw [hout, hcl, ← hρx]
  calc _ = ι ≫ (ρ_ P).inv ≫ P ◁ a ⊗≫ P ◁ (G ▷ A) ⊗≫
        ((P ◁ δ ≫ (ρ_ P).hom) ▷ ((s ⊗ s') ⊗ A)) ≫ K ≫ τ := by
        simp only [K, P, A, B]; monoidal
    _ = ι ≫ (ρ_ P).inv ≫ P ◁ a ⊗≫ (P ◁ G ⊗≫ (β_ P B).hom ▷ (s ⊗ s')) ▷ A ⊗≫
        (δ ▷ (P ⊗ ((s ⊗ s') ⊗ A)) ≫ 𝟙_ C ◁ K) ⊗≫ τ := by
        rw [hδ]; monoidal
    _ = ι ≫ (ρ_ P).inv ≫ P ◁ a ⊗≫ (β_ P B).hom ▷ A ⊗≫ G ▷ P ▷ A ⊗≫
        B ◁ ((β_ P (s ⊗ s')).inv ▷ A ⊗≫ K) ⊗≫ δ ▷ P ≫ (λ_ P).hom ≫ τ := by
        rw [hG, ← whisker_exchange]; monoidal
    _ = _ := by simp only [G, K, B, S, P, A]; monoidal

include hpair in
/-- **A plat inside the event of one of its arcs**, where the twists of the first leg of its
leaf are twists of the object. -/
theorem exists_plug_leafPlat_inEvent {Z T : C} {L : List C} {n N : ℕ} (i : Fin (n + 1))
    {k : ℕ} {c : ↥(PureBraidGroup (n + 1))} (hc : c ∈ pureLCS (n + 1) k)
    (hN : (L ++ legsList s s' (n + 1)).length = N) (ι : Z ⟶ prodList L) (τ : prodList L ⟶ T)
    (ψ : Fin (n + 1) → ∀ a : C, a ⟶ a) (hψ : ∀ i (X : C), IsEventFamily Ψ fun a => X ◁ ψ i a) :
    ∃ (vc : List (Fin (n + 1 - 1) × Bool))
      (hvc : BraidGroup.mk (n + 1) (FreeGroup.mk vc) ∈ PureBraidGroup (n + 1))
      (Q' Q : C) (U : prodList (List.replicate n s) ⟶ prodList (List.replicate n s) ⊗ (Q' ⊗ Q))
      (cc : Q' ⊗ Q ⟶ 𝟙_ C) (R : List C)
      (φ : ↥(PureBraidGroup N) →* ↥(PureBraidGroup (R.length + 1)))
      (u : ↥(PureBraidGroup (R.length + 1)))
      (pre : Z ⟶ prodList (List.replicate n s) ⊗ prodList R)
      (post : prodList (List.replicate n s) ⊗ prodList R ⟶ T),
      (⟨_, hvc⟩ : ↥(PureBraidGroup (n + 1))) ∈ pureLCS (n + 1) k ∧
      (∀ a, SlotEq Ψ (headFamily (positions vc) (List.replicate n s) a) (eventForm U cc a)) ∧
      (∀ x, PureBraid.IsTwistAt (L.length + 2 * (i : ℕ)) x → PureBraid.IsTwistAt 0 (φ x)) ∧
      ∀ x, SlotEq Ψ (plug η ev c (leafPlat hN ι x τ fun j => ψ j s ▷ s' ≫ ev))
        (pre ≫ inEvent U cc (braidMap (Q :: R) rfl (u * φ x)) ≫ post) := by
  obtain ⟨D, E, vc, hvc, g, pre, post, hconj, h₁⟩ :=
    exists_plug_leafPlat_front η ev i c hN ι τ fun j => ψ j s ▷ s' ≫ ev
  have hc' : (⟨_, hvc⟩ : ↥(PureBraidGroup (n + 1))) ∈ pureLCS (n + 1) k := by
    rw [hconj]
    exact Subgroup.map_mem_lowerCentralSeries (MulAut.conjNormal g).toMonoidHom le_top hc
  obtain ⟨Q', Q, U, cc, hF⟩ := isEventFamily_headFamily (Ψ := Ψ) (η := η) (ev := ev) hpair
    (L := List.replicate n s)
    (permuteBy_positions_of_mem hvc (by simp) : permuteBy (positions vc) _ = _)
  obtain ⟨φ₁, hφ₁, h₂⟩ := exists_leafFront D E hN i
  obtain ⟨R, φ₂, u₂, e, d, hφ₂, h₃⟩ := exists_leafEvent η ev hpair U cc (hF s) (hψ i (𝟙_ C))
    (D :: E :: (L ++ legsList s s' n))
  let S := prodList (List.replicate n s)
  refine ⟨vc, hvc, Q', Q, U, cc, R, φ₂.comp φ₁, u₂,
    pre ≫ S ◁ ((D ⊗ E) ◁ (prodList L ◁ (legsIso s s' n).inv ≫
      (appendIso L (legsList s s' n)).hom) ≫ (α_ D E _).hom ≫ e),
    S ◁ (d ≫ (α_ D E _).inv ≫ (D ⊗ E) ◁ ((appendIso L (legsList s s' n)).inv ≫
      prodList L ◁ ((legsIso s s' n).hom ≫
        capsList fun j => ψ (i.succAbove j) s ▷ s' ≫ ev) ≫ (ρ_ _).hom)) ≫ post,
    hc', hF, fun x hx => hφ₂ _ (hφ₁ x hx), fun x => ?_⟩
  rw [h₁ x, h₂ x]
  have h := ((((h₃ (φ₁ x)).comp_left (S ◁ ((D ⊗ E) ◁ (prodList L ◁ (legsIso s s' n).inv ≫
      (appendIso L (legsList s s' n)).hom) ≫ (α_ D E _).hom))).comp_right
    (S ◁ ((α_ D E _).inv ≫ (D ⊗ E) ◁ ((appendIso L (legsList s s' n)).inv ≫
      prodList L ◁ ((legsIso s s' n).hom ≫
        capsList fun j => ψ (i.succAbove j) s ▷ s' ≫ ev) ≫ (ρ_ _).hom)))).comp_right
          post).comp_left pre
  refine (SlotEq.of_eq ?_).trans (h.trans (.of_eq ?_))
  · refine congrArg (pre ≫ ·) ((congrArg (· ≫ post) (whiskerRight_slide _ _ _)).trans ?_)
    simp only [S, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    repeat erw [MonoidalCategory.whiskerLeft_comp]
    simp only [Category.assoc]
    rfl
  · simp only [S, MonoidalCategory.whiskerLeft_comp, Category.assoc, MonoidHom.comp_apply]
    repeat erw [MonoidalCategory.whiskerLeft_comp]
    simp only [Category.assoc]
    rfl

include hpair in
/-- **The leaves of a plat count only by linking.** -/
theorem plug_leafPlat_linking {Z T : C} {L : List C} {k n N : ℕ}
    (hdeep : ∀ (M : List C) f, IsDeepMap (k + 1) M f → SlotEq Ψ f (𝟙 _))
    {c : ↥(PureBraidGroup n)} (hc : c ∈ pureLCS n k)
    (hN : (L ++ legsList s s' n).length = N) (ι : Z ⟶ prodList L) (τ : prodList L ⟶ T)
    (ψ : Fin n → ∀ a : C, a ⟶ a) (hψ : ∀ i (X : C), IsEventFamily Ψ fun a => X ◁ ψ i a)
    {x y : ↥(PureBraidGroup N)} (h : PureBraid.SameLinking L.length x y) :
    SlotEq Ψ (plug η ev c (leafPlat hN ι x τ fun i => ψ i s ▷ s' ≫ ev))
      (plug η ev c (leafPlat hN ι y τ fun i => ψ i s ▷ s' ≫ ev)) := by
  let W := fun z => plug η ev c (leafPlat hN ι z τ fun i => ψ i s ▷ s' ≫ ev)
  have hΦ : ∀ z z', SlotEq Ψ (W z) (W z') →
      (fun m => SlotEq Ψ (W z) m) = fun m => SlotEq Ψ (W z') m := fun z z' h =>
    funext fun m => propext ⟨h.symm.trans, h.trans⟩
  classical
  let leaves : Finset (Fin N) := Finset.univ.filter fun a => L.length ≤ a.val
  obtain ⟨r, hr⟩ := PureBraid.exists_forget (n := N) leaves
  have hr' : ∀ a b : Fin N, ∀ z : ↥(PureBraidGroup N),
      (z : BraidGroup N) = PureBraidGroup.A a b →
        r z = if L.length ≤ a.val ∨ L.length ≤ b.val then 1 else z := fun a b z hz => by
    rw [hr a b z hz]; simp [leaves]
  have hlen : L.length + 2 * n = N := by simpa [length_legsList] using hN
  have e : (fun m => SlotEq Ψ (W x) m) = fun m => SlotEq Ψ (W y) m := by
    refine PureBraid.eq_of_forget (fun z m => SlotEq Ψ (W z) m)
      {q | ∃ j : Fin n, (q : ℕ) = L.length + 2 * j} leaves r hr ?_ ?_ (h.2 r hr') h.1
    · rintro q ⟨i, hq⟩ t f u z
      rcases eq_or_ne q t with rfl | hqt
      · rw [show pureA q q = 1 from Subtype.ext (PureBraidGroup.A_self q)]
        simp
      obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := i.isLt; omega⟩
      obtain ⟨vc, hvc, Q', Q, U, cc, R, φ, u₀, pre, post, hc', hF, hφ, hW⟩ :=
        exists_plug_leafPlat_inEvent η ev hpair i hc hN ι τ ψ hψ
      obtain ⟨i₀, g, hi₀, hg, hx⟩ := hφ _ (hq ▸ PureBraid.isTwistAt_pureA hqt)
      refine hΦ _ _ ((hW _).trans (SlotEq.trans ?_ (hW _).symm))
      refine SlotEq.comp_left (SlotEq.comp_right ?_ _) _
      have hk := inEvent_slotEq_conj_twist hpair (i := k) (m := 0) hdeep
        (Lx := List.replicate n s) (by simp) hvc hc' U cc hF R hi₀ (Fin.ext hg) hx
        (u₀ * φ u) (φ f) (φ z) (by simp [pureLCS])
      simpa only [map_mul, map_inv, mul_assoc] using hk
    · intro p hp hpU t
      have hp' : L.length ≤ p.val := by simpa [leaves] using hp
      have hi : ∀ j : Fin n, (p : ℕ) ≠ L.length + 2 * j := fun j hj => hpU ⟨j, hj⟩
      have hjn : (p.val - L.length) / 2 < n := by have := p.isLt; omega
      have hodd : (p : ℕ) = L.length + 2 * ((⟨_, hjn⟩ : Fin n) : ℕ) + 1 := by
        have := hi ⟨_, hjn⟩
        simp only at this ⊢
        omega
      obtain ⟨ρ, hρ, h'⟩ := exists_leafPlat_pairTwist hN ι τ
        (fun i => ψ i s ▷ s' ≫ ev) hr' ⟨_, hjn⟩ p t hodd
      refine ⟨ρ, Subgroup.closure_mono ?_ hρ, fun g hg z => hΦ _ _ (.of_eq ?_)⟩
      · rintro _ ⟨j, a, b, ha, rfl⟩
        exact ⟨a, ⟨j, ha⟩, b, rfl⟩
      · simp only [W, h' g hg z]
  exact (congrFun e _).mpr (fun _ _ _ _ => rfl)

end FiniteTypeFoundations.LinkedRings

end
