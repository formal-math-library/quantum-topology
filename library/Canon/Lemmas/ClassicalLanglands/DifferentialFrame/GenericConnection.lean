/-
Holonomic modules in a frame are generically connections.
-/
import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.GoodFiltration
import Canon.Lemmas.ClassicalLanglands.Holonomic.GenericConnection

/-!
# Modules with small characteristic variety over a ring with a frame

Let `Φ` be a differential frame of `D` over a Noetherian domain `R` of finite dimension and let
`M` be a module with a good filtration whose graded module has support of dimension at most
`dim R`. Then `M` is free of finite rank over `R` after inverting one nonzero element: a holonomic
module is an integrable connection on a dense open set.

## Main results

* `DifferentialFrame.Filtration.IsGood.levelSubmodule_fg`
* `DifferentialFrame.Filtration.IsGood.exists_finite_free_localizedModule`
-/

noncomputable section

open MvPolynomial

universe u v w

namespace DifferentialFrame.Filtration

variable {R : Type u} {D : Type v} [CommRing R] [Ring D] {n : ℕ} {Φ : DifferentialFrame R D n}
variable {M : Type w} [AddCommGroup M] [Module D M] (G : Φ.Filtration M)

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The annihilator of the graded module is a homogeneous ideal. -/
theorem isHomogeneous_annihilator :
    (Module.annihilator (MvPolynomial (Fin n) R) G.Gr).IsHomogeneous
      (homogeneousSubmodule (Fin n) R) := by
  intro i p hp
  rw [show ((DirectSum.decompose (homogeneousSubmodule (Fin n) R) p i :
    homogeneousSubmodule (Fin n) R i) : MvPolynomial (Fin n) R) = homogeneousComponent i p from
      decomposition.decompose'_apply p i]
  exact G.homogeneousComponent_mem_annihilator hp i

theorem part_C_smul (r : R) (j : ℕ) (y : G.Gr) :
    G.part j ((C r : MvPolynomial (Fin n) R) • y) = (C r : MvPolynomial (Fin n) R) • G.part j y := by
  induction y using G.gr_induction with
  | zero => simp only [smul_zero, map_zero]
  | add p q hp hq => simp only [smul_add, map_add, hp, hq]
  | cls i x =>
    have h := G.smul_cls (isHomogeneous_C (Fin n) r) i x
    rw [h, part_cls, part_cls]
    by_cases hij : i = j
    · rw [if_pos (by omega), if_pos hij]
      exact h.symm
    · rw [if_neg (by omega), if_neg hij, smul_zero]

variable [Module R M] (hsmul : ∀ (r : R) (m : M), r • m = Φ.coeff r • m)

/-- The steps of a filtration as submodules over the functions. -/
def levelSubmodule (j : ℕ) : Submodule R M where
  __ := G.level j
  smul_mem' r m hm := by
    rw [hsmul r m]
    have h := G.smul_mem' (a := 0) (Φ.coeff_mem_orderLT r) hm
    rwa [Nat.zero_add] at h

theorem mem_levelSubmodule {j : ℕ} {m : M} :
    m ∈ G.levelSubmodule hsmul j ↔ m ∈ G.level j :=
  Iff.rfl

theorem levelSubmodule_mono : Monotone (G.levelSubmodule hsmul) :=
  fun _ _ h _ hm => G.mono' h hm

/-- The steps of a good filtration are finitely generated over the functions. -/
theorem IsGood.levelSubmodule_fg {G : Φ.Filtration M} (hG : G.IsGood) (j : ℕ) :
    (G.levelSubmodule hsmul j).FG := by
  classical
  rcases j with _ | j
  · rw [show G.levelSubmodule hsmul 0 = ⊥ from (Submodule.eq_bot_iff _).2 fun m hm =>
      AddSubgroup.mem_bot.1 (G.level_zero ▸ hm)]
    exact Submodule.fg_bot
  obtain ⟨T, hT⟩ := hG.exists_generators
  let S : Set M := ⋃ t ∈ T.filter (fun t => t.1 ≤ j),
    (fun α => Φ.opMonomial α • (t.2 : M)) '' {α | Finsupp.degree α < j - t.1 + 1}
  have hS : S.Finite := Set.Finite.biUnion (Finset.finite_toSet _) fun t _ =>
    (Finsupp.finite_of_degree_lt _).image _
  rw [show G.levelSubmodule hsmul (j + 1) = Submodule.span R S from le_antisymm ?_ ?_]
  · exact Submodule.fg_span hS
  · intro m hm
    rw [mem_levelSubmodule, hT j] at hm
    induction hm using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨t, ht, htj, P, hP, rfl⟩ := hx
      obtain ⟨s, hs, rfl⟩ := hP
      refine polyLT_induction (P := fun s => Φ.nf s • (t.2 : M) ∈ Submodule.span R S)
        (by simp) (fun p q hp hq => by rw [map_add, add_smul]; exact add_mem hp hq)
        (fun α c hα => ?_) hs
      rw [Φ.nf_monomial, mul_smul, ← hsmul]
      exact Submodule.smul_mem _ c (Submodule.subset_span
        (Set.mem_biUnion (Finset.mem_filter.2 ⟨ht, htj⟩) ⟨α, hα, rfl⟩))
    | zero => exact zero_mem _
    | add x y _ _ hx hy => exact add_mem hx hy
    | neg x _ hx => exact neg_mem hx
  · refine Submodule.span_le.2 fun m hm => ?_
    obtain ⟨t, ht, α, hα, rfl⟩ := Set.mem_iUnion₂.1 hm
    obtain ⟨ht, htj⟩ := Finset.mem_filter.1 ht
    rw [SetLike.mem_coe, mem_levelSubmodule, hT j]
    exact AddSubgroup.subset_closure ⟨t, ht, htj, _,
      Φ.orderLT_mono (show α.degree + 1 ≤ j - t.1 + 1 from hα) (opMonomial_mem_orderLT α), rfl⟩

/-- A module with small characteristic variety is free of finite rank over the functions after
inverting one element. -/
theorem IsGood.exists_finite_free_localizedModule [IsDomain R] [IsNoetherianRing R]
    {G : Φ.Filtration M} (hG : G.IsGood) (hsmul : ∀ (r : R) (m : M), r • m = Φ.coeff r • m)
    (hdim : ringKrullDim (MvPolynomial (Fin n) R ⧸
      Module.annihilator (MvPolynomial (Fin n) R) G.Gr) ≤ ringKrullDim R)
    (hfin : ringKrullDim R ≠ ⊤) :
    ∃ g : R, g ≠ 0 ∧ Module.Finite (Localization.Away g) (LocalizedModule.Away g M) ∧
      Module.Free (Localization.Away g) (LocalizedModule.Away g M) := by
  let _ : Module R G.Gr := Module.compHom G.Gr (C : R →+* MvPolynomial (Fin n) R)
  have : IsScalarTower R (MvPolynomial (Fin n) R) G.Gr := ⟨fun r p y => by
    show (r • p) • y = (C r : MvPolynomial (Fin n) R) • p • y
    rw [smul_eq_C_mul, mul_smul]⟩
  have : Module.Finite (MvPolynomial (Fin n) R) G.Gr := hG
  obtain ⟨f, hf, N₀, hN₀, hfN₀⟩ := MvPolynomial.exists_pow_smul_mem_finite (R := R)
    (N := G.Gr) G.isHomogeneous_annihilator
    (fun p hp y => Module.mem_annihilator.1 hp y) hdim hfin
  let low : ℕ → Submodule R G.Gr := fun p =>
    { carrier := {y | ∀ q, p ≤ q → G.part q y = 0}
      zero_mem' := fun q _ => map_zero _
      add_mem' := fun hy hz q hq => by rw [map_add, hy q hq, hz q hq, add_zero]
      smul_mem' := fun r y hy q hq => by
        show G.part q ((C r : MvPolynomial (Fin n) R) • y) = 0
        rw [part_C_smul, hy q hq, smul_zero] }
  have hlow : Monotone low := fun a b hab y hy q hq => hy q (hab.trans hq)
  have htop : ∀ y : G.Gr, ∃ p, y ∈ low p := by
    intro y
    induction y using G.gr_induction with
    | zero => exact ⟨0, zero_mem _⟩
    | add y z hy hz =>
      obtain ⟨a, ha⟩ := hy
      obtain ⟨b, hb⟩ := hz
      exact ⟨max a b, add_mem (hlow (le_max_left a b) ha) (hlow (le_max_right a b) hb)⟩
    | cls i x => exact ⟨i + 1, fun q hq => by rw [part_cls, if_neg (by omega)]⟩
  obtain ⟨t, rfl⟩ := hN₀
  choose b hb using htop
  have hle : Submodule.span R (t : Set G.Gr) ≤ low (t.sup b) :=
    Submodule.span_le.2 fun y hy => hlow (Finset.le_sup hy) (hb y)
  obtain ⟨g, hg, -, hfin', hfree⟩ := Submodule.exists_finite_free_localizedModule_of_filtration
    (G.levelSubmodule_mono hsmul) (hG.levelSubmodule_fg hsmul) G.exhaustive hf (t.sup b)
    fun p hp m hm => by
      have h := hle (hfN₀ (G.cls p ⟨m, hm⟩)) p hp
      rw [show f • G.cls p ⟨m, hm⟩ = (C f : MvPolynomial (Fin n) R) • G.cls p ⟨m, hm⟩ from rfl, part_C_smul, part_cls,
        if_pos rfl, G.smul_cls (isHomogeneous_C (Fin n) f), cls_eq_zero_iff] at h
      rw [mem_levelSubmodule, hsmul, ← Φ.nf_C]
      exact G.mono' (Nat.zero_add p).le h
  exact ⟨g, hg, hfin', hfree⟩

end DifferentialFrame.Filtration
