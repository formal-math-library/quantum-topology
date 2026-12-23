import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.GoodFiltration
import Mathlib.LinearAlgebra.Prod

/-!
# Products and shifts of filtrations

## Main definitions

* `DifferentialFrame.Filtration.prod`, `DifferentialFrame.Filtration.grProd`: products and their
  graded modules.
* `DifferentialFrame.Filtration.raise`, `DifferentialFrame.Filtration.grRaise`: the filtration with
  all degrees raised by one and its graded module.
-/

noncomputable section

open MvPolynomial

namespace DifferentialFrame.Filtration

variable {R D : Type*} [CommRing R] [Ring D] {n : ℕ} {Φ : DifferentialFrame R D n}
  {M N : Type*} [AddCommGroup M] [Module D M] [AddCommGroup N] [Module D N]

theorem gr_linearMap_ext {G : Φ.Filtration M} {P : Type*} [AddCommGroup P]
    [Module (MvPolynomial (Fin n) R) P] {f g : G.Gr →ₗ[MvPolynomial (Fin n) R] P}
    (h : ∀ j x, f (G.cls j x) = g (G.cls j x)) : f = g :=
  LinearMap.toAddMonoidHom_injective (G.gr_hom_ext h)

/-- The product of two filtrations. -/
def prod (G : Φ.Filtration M) (H : Φ.Filtration N) : Φ.Filtration (M × N) where
  level j := (G.level j).prod (H.level j)
  level_zero := by rw [G.level_zero, H.level_zero, AddSubgroup.bot_prod_bot]
  mono' _ _ h := AddSubgroup.prod_mono (G.mono' h) (H.mono' h)
  exhaustive m := by
    obtain ⟨i, hi⟩ := G.exhaustive m.1
    obtain ⟨j, hj⟩ := H.exhaustive m.2
    exact ⟨max i j, G.mono' (le_max_left i j) hi, H.mono' (le_max_right i j) hj⟩
  smul_mem' hP hm := ⟨G.smul_mem' hP hm.1, H.smul_mem' hP hm.2⟩

theorem mem_prod_level {G : Φ.Filtration M} {H : Φ.Filtration N} {j : ℕ} {m : M × N} :
    m ∈ (G.prod H).level j ↔ m.1 ∈ G.level j ∧ m.2 ∈ H.level j := AddSubgroup.mem_prod

theorem grMap_comp {L : Type*} [AddCommGroup L] [Module D L] (F : Φ.Filtration L)
    (G : Φ.Filtration M) (H : Φ.Filtration N) (f : L →ₗ[D] M) (g : M →ₗ[D] N)
    (hf : ∀ j, ∀ m ∈ F.level j, f m ∈ G.level j) (hg : ∀ j, ∀ m ∈ G.level j, g m ∈ H.level j) :
    grMap G H g hg ∘ₗ grMap F G f hf =
      grMap F H (g ∘ₗ f) fun j m hm => hg j _ (hf j m hm) :=
  gr_linearMap_ext fun j x => by
    rw [LinearMap.comp_apply, grMap_cls, grMap_cls, grMap_cls]
    rfl

theorem grMap_id (G : Φ.Filtration M) {f : M →ₗ[D] M} (h : f = .id)
    (hf : ∀ j, ∀ m ∈ G.level j, f m ∈ G.level j) : grMap G G f hf = .id := by
  subst h
  exact gr_linearMap_ext fun j x => grMap_cls _ _ _ _ _ _

theorem grMap_zero (G : Φ.Filtration M) (H : Φ.Filtration N) {f : M →ₗ[D] N} (h : f = 0)
    (hf : ∀ j, ∀ m ∈ G.level j, f m ∈ H.level j) : grMap G H f hf = 0 := by
  subst h
  exact gr_linearMap_ext fun j x => (grMap_cls _ _ _ _ _ _).trans (map_zero (H.cls j))

theorem grMap_add (G : Φ.Filtration M) (H : Φ.Filtration N) (f g : M →ₗ[D] N)
    (hf : ∀ j, ∀ m ∈ G.level j, f m ∈ H.level j) (hg : ∀ j, ∀ m ∈ G.level j, g m ∈ H.level j)
    (hfg : ∀ j, ∀ m ∈ G.level j, (f + g) m ∈ H.level j) :
    grMap G H (f + g) hfg = grMap G H f hf + grMap G H g hg :=
  gr_linearMap_ext fun j x => by
    rw [LinearMap.add_apply, grMap_cls, grMap_cls, grMap_cls, ← map_add]
    rfl

theorem fst_mem_level (G : Φ.Filtration M) (H : Φ.Filtration N) :
    ∀ j, ∀ m ∈ (G.prod H).level j, LinearMap.fst D M N m ∈ G.level j :=
  fun _ _ h => (mem_prod_level.1 h).1

theorem snd_mem_level (G : Φ.Filtration M) (H : Φ.Filtration N) :
    ∀ j, ∀ m ∈ (G.prod H).level j, LinearMap.snd D M N m ∈ H.level j :=
  fun _ _ h => (mem_prod_level.1 h).2

theorem inl_mem_level (G : Φ.Filtration M) (H : Φ.Filtration N) :
    ∀ j, ∀ m ∈ G.level j, LinearMap.inl D M N m ∈ (G.prod H).level j :=
  fun _ _ h => mem_prod_level.2 ⟨h, zero_mem _⟩

theorem inr_mem_level (G : Φ.Filtration M) (H : Φ.Filtration N) :
    ∀ j, ∀ m ∈ H.level j, LinearMap.inr D M N m ∈ (G.prod H).level j :=
  fun _ _ h => mem_prod_level.2 ⟨zero_mem _, h⟩

/-- The graded module of a product. -/
def grProd (G : Φ.Filtration M) (H : Φ.Filtration N) :
    (G.prod H).Gr ≃ₗ[MvPolynomial (Fin n) R] G.Gr × H.Gr :=
  .ofLinearMap ((grMap (G.prod H) G _ (fst_mem_level G H)).prod
      (grMap (G.prod H) H _ (snd_mem_level G H)))
    ((grMap G (G.prod H) _ (inl_mem_level G H)).coprod
      (grMap H (G.prod H) _ (inr_mem_level G H)))
    (by
      rw [LinearMap.comp_coprod, LinearMap.prod_comp, LinearMap.prod_comp, grMap_comp, grMap_comp,
        grMap_comp, grMap_comp, grMap_id _ (LinearMap.fst_comp_inl D M N),
        grMap_id _ (LinearMap.snd_comp_inr D M N), grMap_zero _ _ (LinearMap.snd_comp_inl D M N),
        grMap_zero _ _ (LinearMap.fst_comp_inr D M N)]
      exact LinearMap.coprod_inl_inr)
    (by
      rw [LinearMap.coprod_comp_prod, grMap_comp, grMap_comp,
        ← grMap_add (G.prod H) (G.prod H) _ _ _ _ fun j m hm =>
          add_mem (inl_mem_level G H j _ (fst_mem_level G H j m hm))
            (inr_mem_level G H j _ (snd_mem_level G H j m hm))]
      exact grMap_id _ (by ext <;> simp) _)

theorem grProd_cls (G : Φ.Filtration M) (H : Φ.Filtration N) (j : ℕ)
    (x : (G.prod H).level (j + 1)) :
    grProd G H ((G.prod H).cls j x) =
      (G.cls j ⟨x.1.1, (mem_prod_level.1 x.2).1⟩, H.cls j ⟨x.1.2, (mem_prod_level.1 x.2).2⟩) :=
  Prod.ext (grMap_cls _ _ _ _ _ _) (grMap_cls _ _ _ _ _ _)

/-- The filtration with all degrees raised by one. -/
def raise (G : Φ.Filtration M) : Φ.Filtration M where
  level j := G.level (j - 1)
  level_zero := G.level_zero
  mono' _ _ h := G.mono' (Nat.sub_le_sub_right h 1)
  exhaustive m := (G.exhaustive m).imp' Nat.succ fun _ h => h
  smul_mem' {a j P m} hP hm := by
    rcases j with _ | j
    · rw [show m = 0 by simpa [G.level_zero] using hm, smul_zero]
      exact zero_mem _
    · exact G.smul_mem' hP hm

theorem mem_raise_level {G : Φ.Filtration M} {j : ℕ} {m : M} :
    m ∈ G.raise.level (j + 1) ↔ m ∈ G.level j := Iff.rfl

theorem level_le_raise (G : Φ.Filtration M) (j : ℕ) : G.level j ≤ G.raise.level (j + 1) := le_rfl

/-- The graded module with all degrees raised by one, as an additive map. -/
def grRaiseHom (G : Φ.Filtration M) : G.Gr →+ G.raise.Gr :=
  DirectSum.toAddMonoid fun j => QuotientAddGroup.lift _
    ((G.raise.cls (j + 1)).comp (AddSubgroup.inclusion (G.level_le_raise (j + 1))))
    fun _ hx =>
      (G.raise.cls_eq_zero_iff _).2 (mem_raise_level.2 (AddSubgroup.mem_addSubgroupOf.1 hx))

theorem grRaiseHom_cls (G : Φ.Filtration M) (j : ℕ) (x : G.level (j + 1)) :
    G.grRaiseHom (G.cls j x) =
      G.raise.cls (j + 1) (AddSubgroup.inclusion (G.level_le_raise (j + 1)) x) :=
  DirectSum.toAddMonoid_of _ _ _

/-- The graded module with all degrees raised by one. -/
def grRaise (G : Φ.Filtration M) : G.Gr ≃ₗ[MvPolynomial (Fin n) R] G.raise.Gr :=
  .ofBijective
    { toFun := G.grRaiseHom
      map_add' := G.grRaiseHom.map_add
      map_smul' := fun s y => by
        rw [RingHom.id_apply]
        induction y using G.gr_induction with
        | zero => simp only [smul_zero, map_zero]
        | add p q hp hq => simp only [smul_add, map_add, hp, hq]
        | cls j x =>
          induction s using MvPolynomial.induction_on' with
          | monomial α c =>
            rw [grRaiseHom_cls, G.monomial_smul_cls, grRaiseHom_cls, G.raise.monomial_smul_cls]
            exact G.raise.cls_congr (add_assoc _ _ _) rfl
          | add p q hp hq => simp only [add_smul, map_add, hp, hq] }
    ⟨by
      rw [injective_iff_map_eq_zero]
      intro y hy
      refine G.eq_zero_of_part_eq_zero fun j => ?_
      have h : ∀ y, G.grRaiseHom (G.part j y) = G.raise.part (j + 1) (G.grRaiseHom y) := by
        intro y
        induction y using G.gr_induction with
        | zero => simp only [map_zero]
        | add p q hp hq => simp only [map_add, hp, hq]
        | cls i x =>
          rw [G.part_cls, grRaiseHom_cls, G.raise.part_cls]
          by_cases hij : i = j
          · rw [if_pos hij, if_pos (congrArg (· + 1) hij), grRaiseHom_cls]
          · rw [if_neg hij, if_neg (fun h => hij (Nat.succ_injective h)), map_zero]
      have h1 := h y
      rw [show G.grRaiseHom y = 0 from hy, map_zero] at h1
      obtain ⟨x, hx⟩ := G.exists_eq_cls_part j y
      rw [← hx, grRaiseHom_cls, G.raise.cls_eq_zero_iff] at h1
      rw [← hx, G.cls_eq_zero_iff]
      exact h1, fun y => by
      induction y using G.raise.gr_induction with
      | zero => exact ⟨0, map_zero _⟩
      | add p q hp hq =>
        obtain ⟨a, rfl⟩ := hp
        obtain ⟨b, rfl⟩ := hq
        exact ⟨a + b, map_add _ _ _⟩
      | cls j x =>
        rcases j with _ | j
        · refine ⟨0, (map_zero _).trans (Eq.symm ((G.raise.cls_eq_zero_iff x).2 ?_))⟩
          have h := mem_raise_level.1 x.2
          rw [G.level_zero, AddSubgroup.mem_bot] at h
          rw [h]
          exact zero_mem _
        · exact ⟨G.cls j ⟨x, mem_raise_level.1 x.2⟩, G.grRaiseHom_cls j _⟩⟩

theorem grRaise_cls (G : Φ.Filtration M) (j : ℕ) (x : G.level (j + 1)) :
    G.grRaise (G.cls j x) =
      G.raise.cls (j + 1) (AddSubgroup.inclusion (G.level_le_raise (j + 1)) x) :=
  G.grRaiseHom_cls j x

theorem grRaise_grMap (G : Φ.Filtration M) (H : Φ.Filtration N) (f : M →ₗ[D] N)
    (hf : ∀ j, ∀ m ∈ G.level j, f m ∈ H.level j)
    (hf' : ∀ j, ∀ m ∈ G.raise.level j, f m ∈ H.raise.level j) (y : G.Gr) :
    H.grRaise (grMap G H f hf y) = grMap _ _ f hf' (G.grRaise y) := by
  refine LinearMap.congr_fun (f := H.grRaise.toLinearMap ∘ₗ grMap G H f hf)
    (g := grMap _ _ f hf' ∘ₗ G.grRaise.toLinearMap) (gr_linearMap_ext fun j x => ?_) y
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
    grMap_cls, grRaise_cls, grRaise_cls, grMap_cls]
  rfl

/-- The symbol of a map that raises degrees by one. -/
theorem grMap_grRaise_cls (G : Φ.Filtration M) (H : Φ.Filtration N) (f : M →ₗ[D] N)
    (hf : ∀ j, ∀ m ∈ G.raise.level j, f m ∈ H.level j) (j : ℕ) (x : G.level (j + 1)) :
    grMap _ _ f hf (G.grRaise (G.cls j x)) =
      H.cls (j + 1) ⟨f x, hf _ _ (mem_raise_level.2 x.2)⟩ := by
  rw [grRaise_cls, grMap_cls]
  rfl

end DifferentialFrame.Filtration
