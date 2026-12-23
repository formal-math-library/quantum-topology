import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.Graded
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Good filtrations of modules over a ring with a differential frame

A filtration is good when its graded module is finitely generated over the symbol algebra. Every
finitely generated module has one; over a Noetherian `R` a good filtration induces good ones on
submodules and quotients, so `D` is Noetherian; any two good filtrations of a module have
annihilators with the same radical, so the characteristic variety does not depend on the choice.
-/

noncomputable section

open MvPolynomial

universe u v w

namespace DifferentialFrame

variable {R : Type u} {D : Type v} [CommRing R] [Ring D] {n : ℕ}
variable {Φ : DifferentialFrame R D n}

namespace Filtration

variable {M N : Type*} [AddCommGroup M] [Module D M] [AddCommGroup N] [Module D N]

/-- The graded module is finitely generated over the symbol algebra. -/
def IsGood (G : Φ.Filtration M) : Prop := Module.Finite (MvPolynomial (Fin n) R) G.Gr

/-- The map of graded modules induced by a linear map compatible with the filtrations. -/
def grMap (G : Φ.Filtration M) (H : Φ.Filtration N) (f : M →ₗ[D] N)
    (hf : ∀ j, ∀ m ∈ G.level j, f m ∈ H.level j) :
    G.Gr →ₗ[MvPolynomial (Fin n) R] H.Gr :=
  let φ : G.Gr →+ H.Gr := DirectSum.toAddMonoid fun j =>
    QuotientAddGroup.lift _
      ((H.cls j).comp (AddMonoidHom.mk' (fun x : G.level (j + 1) =>
        (⟨f x, hf _ _ x.2⟩ : H.level (j + 1))) fun x y => Subtype.ext (map_add f (x : M) y)))
      fun x hx => (H.cls_eq_zero_iff _).2 (hf _ _ (AddSubgroup.mem_addSubgroupOf.1 hx))
  have hφ (j : ℕ) (x : G.level (j + 1)) : φ (G.cls j x) = H.cls j ⟨f x, hf _ _ x.2⟩ :=
    DirectSum.toAddMonoid_of _ _ _
  { toFun := φ
    map_add' := φ.map_add
    map_smul' := fun s y => by
      rw [RingHom.id_apply]
      induction y using G.gr_induction with
      | zero => simp only [smul_zero, map_zero]
      | add p q hp hq => simp only [smul_add, map_add, hp, hq]
      | cls j x =>
        induction s using MvPolynomial.induction_on' with
        | monomial α c =>
          rw [hφ, G.monomial_smul_cls, H.monomial_smul_cls, hφ]
          exact H.cls_congr rfl (map_smul f _ _)
        | add p q hp hq => simp only [add_smul, map_add, hp, hq] }

@[simp]
theorem grMap_cls (G : Φ.Filtration M) (H : Φ.Filtration N) (f : M →ₗ[D] N)
    (hf : ∀ j, ∀ m ∈ G.level j, f m ∈ H.level j) (j : ℕ) (x : G.level (j + 1)) :
    grMap G H f hf (G.cls j x) = H.cls j ⟨f x, hf _ _ x.2⟩ :=
  DirectSum.toAddMonoid_of _ _ _

theorem grMap_part (G : Φ.Filtration M) (H : Φ.Filtration N) (f : M →ₗ[D] N)
    (hf : ∀ j, ∀ m ∈ G.level j, f m ∈ H.level j) (j : ℕ) (y : G.Gr) :
    grMap G H f hf (G.part j y) = H.part j (grMap G H f hf y) := by
  induction y using G.gr_induction with
  | zero => simp only [map_zero]
  | add p q hp hq => simp only [map_add, hp, hq]
  | cls i x =>
    rw [G.part_cls, grMap_cls, H.part_cls]
    split_ifs with h
    · exact grMap_cls G H f hf i x
    · exact map_zero _

/-- The filtration induced on the source of an injective map. -/
def comap (G : Φ.Filtration M) (f : N →ₗ[D] M) (hf : Function.Injective f) : Φ.Filtration N where
  level j := (G.level j).comap f.toAddMonoidHom
  level_zero := by
    rw [G.level_zero, AddSubgroup.eq_bot_iff_forall]
    intro x hx
    exact (map_eq_zero_iff f hf).1 (AddSubgroup.mem_bot.1 hx)
  mono' := fun _ _ h => AddSubgroup.comap_mono (G.mono' h)
  exhaustive m := G.exhaustive (f m)
  smul_mem' {a j P m} hP hm := by
    show f (P • m) ∈ G.level (a + j)
    rw [map_smul]
    exact G.smul_mem' hP hm

/-- The filtration induced on the target of a surjective map. -/
def map (G : Φ.Filtration M) (f : M →ₗ[D] N) (hf : Function.Surjective f) : Φ.Filtration N where
  level j := (G.level j).map f.toAddMonoidHom
  level_zero := by rw [G.level_zero, AddSubgroup.map_bot]
  mono' := fun _ _ h => AddSubgroup.map_mono (G.mono' h)
  exhaustive m := by
    obtain ⟨x, rfl⟩ := hf m
    exact (G.exhaustive x).imp fun j hj => ⟨x, hj, rfl⟩
  smul_mem' {a j P m} hP hm := by
    obtain ⟨x, hx, rfl⟩ := hm
    exact ⟨P • x, G.smul_mem' hP hx, map_smul f P x⟩

theorem mem_comap_level (G : Φ.Filtration M) (f : N →ₗ[D] M) (hf : Function.Injective f) {j : ℕ}
    {m : N} : m ∈ (G.comap f hf).level j ↔ f m ∈ G.level j := Iff.rfl

theorem mem_map_level (G : Φ.Filtration M) (f : M →ₗ[D] N) (hf : Function.Surjective f) {j : ℕ}
    {m : N} : m ∈ (G.map f hf).level j ↔ ∃ x ∈ G.level j, f x = m := AddSubgroup.mem_map

theorem apply_mem_map_level (G : Φ.Filtration M) (f : M →ₗ[D] N) (hf : Function.Surjective f)
    {j : ℕ} {m : M} (hm : m ∈ G.level j) : f m ∈ (G.map f hf).level j :=
  (G.mem_map_level f hf).2 ⟨m, hm, rfl⟩

/-- The graded map of an induced filtration on a submodule. -/
abbrev grComap (G : Φ.Filtration M) (f : N →ₗ[D] M) (hf : Function.Injective f) :
    (G.comap f hf).Gr →ₗ[MvPolynomial (Fin n) R] G.Gr :=
  grMap (G.comap f hf) G f fun _ _ h => (G.mem_comap_level f hf).1 h

/-- The graded map of an induced filtration on a quotient. -/
abbrev grPush (G : Φ.Filtration M) (f : M →ₗ[D] N) (hf : Function.Surjective f) :
    G.Gr →ₗ[MvPolynomial (Fin n) R] (G.map f hf).Gr :=
  grMap G (G.map f hf) f fun _ _ hm => G.apply_mem_map_level f hf hm

theorem grComap_injective (G : Φ.Filtration M) (f : N →ₗ[D] M) (hf : Function.Injective f) :
    Function.Injective (G.grComap f hf) := by
  rw [injective_iff_map_eq_zero]
  intro y hy
  refine (G.comap f hf).eq_zero_of_part_eq_zero fun j => ?_
  obtain ⟨x, hx⟩ := (G.comap f hf).exists_eq_cls_part j y
  have h := grMap_part (G.comap f hf) G f (fun _ _ h => (G.mem_comap_level f hf).1 h) j y
  rw [hy, map_zero, ← hx, grMap_cls, cls_eq_zero_iff] at h
  rw [← hx, cls_eq_zero_iff]
  exact h

theorem grPush_surjective (G : Φ.Filtration M) (f : M →ₗ[D] N) (hf : Function.Surjective f) :
    Function.Surjective (G.grPush f hf) := fun y => by
  induction y using (G.map f hf).gr_induction with
  | zero => exact ⟨0, map_zero _⟩
  | add p q hp hq =>
    obtain ⟨a, rfl⟩ := hp
    obtain ⟨b, rfl⟩ := hq
    exact ⟨a + b, map_add _ _ _⟩
  | cls j x =>
    obtain ⟨z, hz, hzx⟩ := (G.mem_map_level f hf).1 x.2
    refine ⟨G.cls j ⟨z, hz⟩, ?_⟩
    rw [grMap_cls]
    exact (G.map f hf).cls_congr rfl hzx

theorem grComap_grPush_exact (G : Φ.Filtration M) (f : N →ₗ[D] M) (hf : Function.Injective f)
    {P : Type*} [AddCommGroup P] [Module D P] (g : M →ₗ[D] P) (hg : Function.Surjective g)
    (hfg : Function.Exact f g) :
    Function.Exact (G.grComap f hf) (G.grPush g hg) := by
  intro y
  constructor
  · intro hy
    classical
    have hpart (j : ℕ) : ∃ z, G.grComap f hf z = G.part j y := by
      obtain ⟨x, hx⟩ := G.exists_eq_cls_part j y
      have h := grMap_part G (G.map g hg) g (fun _ _ hm => G.apply_mem_map_level g hg hm) j y
      rw [hy, map_zero, ← hx, grMap_cls, cls_eq_zero_iff] at h
      obtain ⟨z, hz, hgz⟩ := (G.mem_map_level g hg).1 h
      obtain ⟨w, hw⟩ := (hfg ((x : M) - z)).1 (by
        rw [map_sub, sub_eq_zero]; exact hgz.symm)
      have hwm : f w ∈ G.level (j + 1) := hw ▸ sub_mem x.2 (G.mono' (Nat.le_succ j) hz)
      refine ⟨(G.comap f hf).cls j ⟨w, (G.mem_comap_level f hf).2 hwm⟩, ?_⟩
      rw [grMap_cls, ← hx, cls_eq_cls_iff]
      show f w - (x : M) ∈ _
      rw [hw, sub_sub_cancel_left]
      exact neg_mem hz
    choose z hz using hpart
    obtain ⟨s, hs⟩ : ∃ s : Finset ℕ, ∑ j ∈ s, G.part j y = y :=
      ⟨_, DirectSum.sum_support_of (β := fun j => G.Piece j) y⟩
    exact ⟨∑ j ∈ s, z j, by rw [map_sum]; simp only [hz, hs]⟩
  · rintro ⟨x, rfl⟩
    induction x using (G.comap f hf).gr_induction with
    | zero => rw [map_zero, map_zero]
    | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
    | cls j x =>
      rw [grMap_cls, grMap_cls, cls_eq_zero_iff]
      show g (f x) ∈ _
      rw [hfg.apply_apply_eq_zero]
      exact zero_mem _

theorem IsGood.map {G : Φ.Filtration M} (hG : G.IsGood) (f : M →ₗ[D] N)
    (hf : Function.Surjective f) : (G.map f hf).IsGood :=
  haveI : Module.Finite (MvPolynomial (Fin n) R) G.Gr := hG
  Module.Finite.of_surjective (G.grPush f hf) (G.grPush_surjective f hf)

theorem IsGood.comap [IsNoetherianRing R] {G : Φ.Filtration M} (hG : G.IsGood) (f : N →ₗ[D] M)
    (hf : Function.Injective f) : (G.comap f hf).IsGood :=
  haveI : Module.Finite (MvPolynomial (Fin n) R) G.Gr := hG
  Module.Finite.of_injective (G.grComap f hf) (G.grComap_injective f hf)

/-- A good filtration is generated by finitely many elements with degrees. -/
theorem IsGood.exists_generators {G : Φ.Filtration M} (hG : G.IsGood) :
    ∃ T : Finset (Σ j, G.level (j + 1)), ∀ j, G.level (j + 1) =
      AddSubgroup.closure {m | ∃ t ∈ T, t.1 ≤ j ∧ ∃ P ∈ Φ.orderLT (j - t.1 + 1),
        m = P • (t.2 : M)} := by
  classical
  have hfg := hG.fg_top
  have hspan : Submodule.span (MvPolynomial (Fin n) R)
      (Set.range fun t : Σ j, G.level (j + 1) => G.cls t.1 t.2) = ⊤ := by
    refine eq_top_iff.2 fun y _ => ?_
    induction y using G.gr_induction with
    | zero => exact zero_mem _
    | add p q hp hq => exact add_mem (hp trivial) (hq trivial)
    | cls j x => exact Submodule.subset_span ⟨⟨j, x⟩, rfl⟩
  obtain ⟨s, hs, hs'⟩ := Submodule.fg_span_iff_fg_span_finset_subset _ |>.1 (hspan ▸ hfg)
  obtain ⟨T, -, hT⟩ := Finset.subset_set_image_iff.1
    (show (↑s : Set G.Gr) ⊆ (fun t : Σ j, G.level (j + 1) => G.cls t.1 t.2) '' Set.univ by
      rwa [Set.image_univ])
  refine ⟨T, fun j => le_antisymm ?_ ?_⟩
  · induction j using Nat.strong_induction_on with
    | _ j ih =>
    intro m hm
    have hmem : G.cls j ⟨m, hm⟩ ∈ Submodule.span (MvPolynomial (Fin n) R)
        (↑(T.image fun t : Σ j, G.level (j + 1) => G.cls t.1 t.2) : Set G.Gr) := by
      rw [hT, ← hs', hspan]
      trivial
    rw [Finset.coe_image, Submodule.mem_span_image_finset_iff_exists_fun] at hmem
    obtain ⟨c, hc⟩ := hmem
    have h := congrArg (G.part j) hc
    rw [G.part_cls, if_pos rfl, map_sum] at h
    simp only [G.part_smul_cls] at h
    set P : T → D := fun t => if t.1.1 ≤ j then Φ.nf (homogeneousComponent (j - t.1.1) (c t)) else 0
      with hPdef
    have hPj (t : T) : P t • (t.1.2 : M) ∈ G.level (j + 1) := by
      rw [hPdef]
      dsimp only
      split_ifs with ht
      · have h1 := G.smul_mem_succ (Φ.nf_mem_orderLT (isHomogeneous_mem_polyLT
          (homogeneousComponent_isHomogeneous (j - t.1.1) (c t)))) t.1.2.2
        rwa [Nat.sub_add_cancel ht] at h1
      · rw [zero_smul]; exact zero_mem _
    have hlow : m - ∑ t, P t • (t.1.2 : M) ∈ G.level j := by
      have heq : G.cls j ⟨∑ t, P t • (t.1.2 : M), sum_mem fun t _ => hPj t⟩ =
          G.cls j ⟨m, hm⟩ := by
        rw [← h, show (⟨∑ t, P t • (t.1.2 : M), _⟩ : G.level (j + 1)) =
          ∑ t, ⟨P t • (t.1.2 : M), hPj t⟩ from Subtype.ext (by
            simp), map_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        split_ifs with ht
        · rw [G.smul_cls (homogeneousComponent_isHomogeneous _ _)]
          exact G.cls_congr (Nat.sub_add_cancel ht).symm (by simp [hPdef, ht])
        · rw [cls_eq_zero_iff]
          simp [hPdef, ht]
      exact (G.cls_eq_cls_iff _ _).1 heq.symm
    rw [← sub_add_cancel m (∑ t, P t • (t.1.2 : M))]
    refine add_mem ?_ (sum_mem fun t _ => ?_)
    · rcases j with _ | i
      · rw [G.level_zero, AddSubgroup.mem_bot] at hlow
        rw [hlow]
        exact zero_mem _
      · refine AddSubgroup.closure_mono ?_ (ih i (Nat.lt_succ_self i) hlow)
        rintro x ⟨t, ht, hti, Q, hQ, rfl⟩
        exact ⟨t, ht, hti.trans (Nat.le_succ i), Q, Φ.orderLT_mono (by omega) hQ, rfl⟩
    · rw [hPdef]
      dsimp only
      split_ifs with ht
      · exact AddSubgroup.subset_closure ⟨t.1, t.2, ht, _, Φ.nf_mem_orderLT
          (isHomogeneous_mem_polyLT (homogeneousComponent_isHomogeneous _ _)), rfl⟩
      · rw [zero_smul]; exact zero_mem _
  · rw [AddSubgroup.closure_le]
    rintro x ⟨t, -, htj, Q, hQ, rfl⟩
    have h1 := G.smul_mem_succ hQ t.2.2
    rwa [Nat.sub_add_cancel htj] at h1

theorem IsGood.finite {G : Φ.Filtration M} (hG : G.IsGood) : Module.Finite D M := by
  classical
  obtain ⟨T, hT⟩ := hG.exists_generators
  refine ⟨⟨T.image fun t => (t.2 : M), eq_top_iff.2 fun m htop => ?_⟩⟩
  clear htop
  obtain ⟨j, hj⟩ := G.exhaustive_succ m
  rw [hT j] at hj
  induction hj using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨t, ht, -, Q, -, rfl⟩ := hx
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_coe.2
      (Finset.mem_image_of_mem _ ht)))
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | neg x _ hx => exact neg_mem hx

/-- A good filtration is bounded by any other filtration after a shift. -/
theorem IsGood.exists_le_shift {G : Φ.Filtration M} (hG : G.IsGood) (H : Φ.Filtration M) :
    ∃ c, ∀ j, G.level j ≤ H.level (j + c) := by
  obtain ⟨T, hT⟩ := hG.exists_generators
  choose b hb using fun t : Σ j, G.level (j + 1) => H.exhaustive_succ (t.2 : M)
  refine ⟨T.sup b, fun j => ?_⟩
  rcases j with _ | j
  · rw [G.level_zero]; exact bot_le
  rw [hT j, AddSubgroup.closure_le]
  rintro x ⟨t, ht, -, Q, hQ, rfl⟩
  refine H.mono' ?_ (H.smul_mem_succ hQ (hb t))
  have := Finset.le_sup (f := b) ht
  omega

theorem pow_smul_mem (G : Φ.Filtration M) {a : ℕ} {s : MvPolynomial (Fin n) R}
    (hs : s.IsHomogeneous a) (hann : s ∈ Module.annihilator (MvPolynomial (Fin n) R) G.Gr)
    (q : ℕ) : ∀ {i : ℕ} {m : M}, m ∈ G.level i → Φ.nf s ^ q • m ∈ G.level (q * a + i - q) := by
  induction q with
  | zero => intro i m hm; simpa using hm
  | succ q ih =>
    intro i m hm
    rcases i with _ | i
    · rw [G.level_zero, AddSubgroup.mem_bot] at hm
      rw [hm, smul_zero]
      exact zero_mem _
    rw [pow_succ, mul_smul]
    have h2 := ih ((G.mem_annihilator_iff hs).1 hann i m hm)
    rwa [show q * a + (a + i) - q = (q + 1) * a + (i + 1) - (q + 1) by
      rw [Nat.add_one_mul]; omega] at h2

/-- Annihilators of two good filtrations have the same radical. -/
theorem IsGood.annihilator_le_radical {G H : Φ.Filtration M} (hG : G.IsGood) (hH : H.IsGood) :
    Module.annihilator (MvPolynomial (Fin n) R) G.Gr ≤
      (Module.annihilator (MvPolynomial (Fin n) R) H.Gr).radical := by
  intro s hs
  rw [← sum_homogeneousComponent s]
  refine Ideal.sum_mem _ fun a _ => ?_
  have ht := homogeneousComponent_isHomogeneous a s
  have htann := G.homogeneousComponent_mem_annihilator hs a
  set t := homogeneousComponent a s
  obtain ⟨c, hc⟩ := hG.exists_le_shift H
  obtain ⟨c', hc'⟩ := hH.exists_le_shift G
  refine ⟨c + c' + 1, (H.mem_annihilator_iff (a := a * (c + c' + 1)) (ht.pow _)).2 fun j m hm => ?_⟩
  have hpow : Φ.nf t ^ (c + c' + 1) - Φ.nf (t ^ (c + c' + 1)) ∈
      Φ.orderLT (a * (c + c' + 1)) := by
    have hmem := Φ.nf_mem_orderLT (isHomogeneous_mem_polyLT ht)
    have key : ∀ q, Φ.nf t ^ q ∈ Φ.orderLT (a * q + 1) ∧
        Φ.symbol (a * q) (Φ.nf t ^ q) = t ^ q := by
      intro q
      induction q with
      | zero => exact ⟨by simpa using Φ.one_mem_orderLT,
          by rw [Nat.mul_zero, pow_zero, pow_zero, ← Φ.nf_one, Φ.symbol_nf (isHomogeneous_one _ _)]⟩
      | succ q ih =>
        refine ⟨?_, ?_⟩
        · rw [pow_succ, Nat.mul_succ, add_assoc]
          exact Φ.mul_mem_orderLT ih.1 hmem
        · rw [pow_succ, Nat.mul_succ, Φ.symbol_mul ih.1 hmem, ih.2, Φ.symbol_nf ht, pow_succ]
    have h := Φ.sub_nf_symbol_mem (key (c + c' + 1)).1
    rwa [(key (c + c' + 1)).2] at h
  have h1 : Φ.nf t ^ (c + c' + 1) • m ∈ H.level (a * (c + c' + 1) + j) := by
    have h := G.pow_smul_mem ht htann (c + c' + 1) (hc' _ hm)
    rw [mul_comm] at h
    by_cases hlt : a * (c + c' + 1) + (j + 1 + c') ≤ c + c' + 1
    · rw [Nat.sub_eq_zero_of_le hlt, G.level_zero, AddSubgroup.mem_bot] at h
      rw [h]
      exact zero_mem _
    · exact H.mono' (by omega) (hc _ h)
  have h2 : (Φ.nf t ^ (c + c' + 1) - Φ.nf (t ^ (c + c' + 1))) • m ∈
      H.level (a * (c + c' + 1) + j) := H.smul_mem_of_lt hpow hm
  rw [sub_smul] at h2
  simpa using sub_mem h1 h2

theorem IsGood.radical_annihilator_eq {G H : Φ.Filtration M} (hG : G.IsGood) (hH : H.IsGood) :
    (Module.annihilator (MvPolynomial (Fin n) R) G.Gr).radical =
      (Module.annihilator (MvPolynomial (Fin n) R) H.Gr).radical :=
  le_antisymm (Ideal.radical_le_radical_iff.2 (hG.annihilator_le_radical hH))
    (Ideal.radical_le_radical_iff.2 (hH.annihilator_le_radical hG))

end Filtration

/-! ### Existence -/

variable (Φ) in
/-- The filtration generated by a finite family of generators placed in degree zero. -/
def spanFiltration {M : Type*} [AddCommGroup M] [Module D M] (s : Set M)
    (hs : Submodule.span D s = ⊤) : Φ.Filtration M where
  level j := AddSubgroup.closure {m | ∃ P ∈ Φ.orderLT j, ∃ g ∈ s, m = P • g}
  level_zero := by
    rw [AddSubgroup.closure_eq_bot_iff]
    rintro m ⟨P, hP, g, -, rfl⟩
    rw [Φ.orderLT_zero, AddSubgroup.mem_bot] at hP
    rw [Set.mem_singleton_iff, hP, zero_smul]
  mono' := fun _ _ h => AddSubgroup.closure_mono fun _ ⟨P, hP, hg⟩ =>
    ⟨P, Φ.orderLT_mono h hP, hg⟩
  exhaustive m := by
    have hm : m ∈ Submodule.span D s := hs ▸ trivial
    induction hm using Submodule.closure_induction with
    | zero => exact ⟨0, zero_mem _⟩
    | add x y _ _ hx hy =>
      obtain ⟨i, hi⟩ := hx
      obtain ⟨j, hj⟩ := hy
      refine ⟨max i j, add_mem (AddSubgroup.closure_mono ?_ hi) (AddSubgroup.closure_mono ?_ hj)⟩
      · exact fun _ ⟨P, hP, hg⟩ => ⟨P, Φ.orderLT_mono (le_max_left i j) hP, hg⟩
      · exact fun _ ⟨P, hP, hg⟩ => ⟨P, Φ.orderLT_mono (le_max_right i j) hP, hg⟩
    | smul_mem P g hg =>
      obtain ⟨d, hd⟩ := Φ.exists_mem_orderLT P
      exact ⟨d + 1, AddSubgroup.subset_closure ⟨P, hd, g, hg, rfl⟩⟩
  smul_mem' {a j P m} hP hm := by
    induction hm using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨Q, hQ, g, hg, rfl⟩ := hx
      exact AddSubgroup.subset_closure ⟨P * Q, Φ.mul_mem_orderLT hP hQ, g, hg, (mul_smul P Q g).symm⟩
    | zero => rw [smul_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [smul_add]; exact add_mem hx hy
    | neg x _ hx => rw [smul_neg]; exact neg_mem hx

theorem spanFiltration_isGood {M : Type*} [AddCommGroup M] [Module D M] (s : Finset M)
    (hs : Submodule.span D (s : Set M) = ⊤) : (Φ.spanFiltration (s : Set M) hs).IsGood := by
  classical
  set G := Φ.spanFiltration (s : Set M) hs
  have hg (g : M) (hg : g ∈ s) : g ∈ G.level 1 :=
    AddSubgroup.subset_closure ⟨1, Φ.one_mem_orderLT, g, hg, (one_smul D g).symm⟩
  refine ⟨⟨s.attach.image fun g => G.cls 0 ⟨g.1, hg g.1 g.2⟩, eq_top_iff.2 fun y htop => ?_⟩⟩
  clear htop
  induction y using G.gr_induction with
  | zero => exact zero_mem _
  | add p q hp hq => exact add_mem hp hq
  | cls j x =>
    obtain ⟨x, hx⟩ := x
    induction hx using AddSubgroup.closure_induction with
    | mem z hz =>
      obtain ⟨P, hP, g, hgs, rfl⟩ := hz
      have h := G.symbol_smul_cls hP 0 ⟨g, hg g hgs⟩
      rw [G.cls_congr (add_zero j) (y := ⟨P • g, AddSubgroup.subset_closure
        ⟨P, hP, g, hgs, rfl⟩⟩) rfl] at h
      exact h ▸ Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_coe.2
        (Finset.mem_image.2 ⟨⟨g, hgs⟩, Finset.mem_attach _ _, rfl⟩)))
    | zero => exact (show G.cls j 0 ∈ _ by rw [map_zero]; exact zero_mem _)
    | add x y hx hy ihx ihy =>
      rw [show (⟨x + y, _⟩ : G.level (j + 1)) = ⟨x, hx⟩ + ⟨y, hy⟩ from rfl, map_add]
      exact add_mem ihx ihy
    | neg x hx ihx =>
      rw [show (⟨-x, _⟩ : G.level (j + 1)) = -⟨x, hx⟩ from rfl, map_neg]
      exact neg_mem ihx

variable (Φ) in
theorem exists_isGood (M : Type*) [AddCommGroup M] [Module D M] [Module.Finite D M] :
    ∃ G : Φ.Filtration M, G.IsGood := by
  obtain ⟨s, hs⟩ := (Module.Finite.fg_top : (⊤ : Submodule D M).FG)
  exact ⟨_, spanFiltration_isGood s hs⟩

include Φ in
/-- A finitely generated module over a ring with a frame over a Noetherian ring is Noetherian. -/
theorem isNoetherian_of_finite [IsNoetherianRing R] (M : Type*) [AddCommGroup M] [Module D M]
    [Module.Finite D M] : IsNoetherian D M := by
  obtain ⟨G, hG⟩ := exists_isGood Φ M
  refine ⟨fun N => ?_⟩
  have := (hG.comap N.subtype N.injective_subtype).finite
  exact Module.Finite.iff_fg.1 this

end DifferentialFrame
