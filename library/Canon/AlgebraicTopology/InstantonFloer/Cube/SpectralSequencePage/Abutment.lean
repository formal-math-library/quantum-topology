import Canon.AlgebraicTopology.InstantonFloer.Cube.SpectralSequencePage


namespace AddMonoidHom

variable {C : Type*} [AddCommGroup C] (d : C →+ C) (F : ℤ → AddSubgroup C)

abbrev Abutment : Type _ :=
  ↥d.ker ⧸ d.range.addSubgroupOf d.ker

def abutmentFiltration (p : ℤ) : AddSubgroup d.Abutment :=
  ((F p).addSubgroupOf d.ker).map (QuotientAddGroup.mk' _)

abbrev AbutmentGraded (p : ℤ) : Type _ :=
  ↥(d.abutmentFiltration F p) ⧸
    (d.abutmentFiltration F (p - 1)).addSubgroupOf (d.abutmentFiltration F p)

theorem mk_mem_abutmentFiltration {p : ℤ} (x : d.ker) (hx : (x : C) ∈ F p) :
    (QuotientAddGroup.mk x : d.Abutment) ∈ d.abutmentFiltration F p :=
  AddSubgroup.mem_map_of_mem _ (AddSubgroup.mem_addSubgroupOf.2 hx)

theorem mem_abutmentFiltration_iff {p : ℤ} (h : d.Abutment) :
    h ∈ d.abutmentFiltration F p ↔ ∃ x : d.ker, (x : C) ∈ F p ∧ QuotientAddGroup.mk x = h := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, AddSubgroup.mem_addSubgroupOf.1 hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact d.mk_mem_abutmentFiltration F x hx

theorem abutmentFiltration_mono (hF : Monotone F) : Monotone (d.abutmentFiltration F) := by
  intro p q hpq h hh
  obtain ⟨x, hx, rfl⟩ := (d.mem_abutmentFiltration_iff F h).1 hh
  exact d.mk_mem_abutmentFiltration F x (hF hpq hx)

theorem nonempty_abutmentGraded_addEquiv (hF : Monotone F) (p : ℤ) :
    Nonempty (d.AbutmentGraded F p ≃+ ↥(F p ⊓ d.ker) ⧸
      ((F (p - 1) ⊓ d.ker) ⊔ (F p ⊓ d.range)).addSubgroupOf (F p ⊓ d.ker)) := by
  let φ : ↥(F p ⊓ d.ker) →+ d.AbutmentGraded F p :=
    { toFun := fun x => QuotientAddGroup.mk ⟨QuotientAddGroup.mk ⟨x.1, x.2.2⟩,
        d.mk_mem_abutmentFiltration F ⟨x.1, x.2.2⟩ x.2.1⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hsurj : Function.Surjective φ := by
    intro g
    obtain ⟨⟨h, hh⟩, rfl⟩ := QuotientAddGroup.mk_surjective g
    obtain ⟨x, hx, rfl⟩ := (d.mem_abutmentFiltration_iff F h).1 hh
    exact ⟨⟨x.1, hx, x.2⟩, rfl⟩
  have hker : φ.ker =
      ((F (p - 1) ⊓ d.ker) ⊔ (F p ⊓ d.range)).addSubgroupOf (F p ⊓ d.ker) := by
    ext ⟨x, hxF, hxk⟩
    rw [AddMonoidHom.mem_ker, AddSubgroup.mem_addSubgroupOf]
    change (QuotientAddGroup.mk _ : d.AbutmentGraded F p) = 0 ↔ _
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
    change (QuotientAddGroup.mk (⟨x, hxk⟩ : d.ker) : d.Abutment) ∈
      d.abutmentFiltration F (p - 1) ↔ _
    rw [d.mem_abutmentFiltration_iff, AddSubgroup.mem_sup]
    constructor
    · rintro ⟨y, hy, hyx⟩
      rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf] at hyx
      obtain ⟨z, hz⟩ := hyx
      refine ⟨y, ⟨hy, y.2⟩, -y + x, ⟨?_, z, ?_⟩, ?_⟩
      · exact (F p).add_mem ((F p).neg_mem (hF (by omega) hy)) hxF
      · rw [hz]
        rfl
      · abel
    · rintro ⟨y, ⟨hyF, hyk⟩, b, ⟨-, z, hz⟩, hyb⟩
      refine ⟨⟨y, hyk⟩, hyF, ?_⟩
      rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf]
      refine ⟨z, ?_⟩
      rw [hz]
      change b = -y + x
      change y + b = x at hyb
      rw [← hyb]
      abel
  exact ⟨(QuotientAddGroup.quotientKerEquivOfSurjective φ hsurj).symm.trans
    (QuotientAddGroup.quotientAddEquivOfEq hker)⟩

end AddMonoidHom

namespace InstantonFloer

variable {N : ℕ} (Cc : (Fin N → ℤ) → Type) [∀ w, AddCommGroup (Cc w)] (m : ∀ v u, Cc v →+ Cc u)

abbrev CubeAbutment : Type :=
  (fullCubeDifferential Cc m).Abutment

noncomputable def cubeAbutmentFiltration (p : ℤ) : AddSubgroup (CubeAbutment Cc m) :=
  (fullCubeDifferential Cc m).abutmentFiltration (cubeFiltration Cc) p

abbrev CubeAbutmentGraded (p : ℤ) : Type :=
  (fullCubeDifferential Cc m).AbutmentGraded (cubeFiltration Cc) p

theorem cubeFiltration_eq_bot {p : ℤ} (hp : p < 0) : cubeFiltration Cc p = ⊥ := by
  refine (AddSubgroup.eq_bot_iff_forall _).2 fun x hx => ?_
  refine DFinsupp.ext fun w => ?_
  refine hx w (lt_of_lt_of_le hp ?_)
  exact Finset.sum_nonneg fun i _ => abs_nonneg _

theorem cubeFiltration_eq_top {p : ℤ} (hp : (N : ℤ) ≤ p) : cubeFiltration Cc p = ⊤ := by
  refine (AddSubgroup.eq_top_iff' _).2 fun x w hw => absurd hw (not_lt.2 (le_trans ?_ hp))
  have hw' := Finset.mem_Icc.1 w.2
  calc l1Norm w.1 = ∑ i, |w.1 i| := rfl
    _ ≤ ∑ _i : Fin N, (1 : ℤ) := Finset.sum_le_sum fun i _ => by
        rw [abs_of_nonneg (hw'.1 i)]; exact hw'.2 i
    _ = N := by simp

theorem cubeAbutmentFiltration_eq_bot {p : ℤ} (hp : p < 0) : cubeAbutmentFiltration Cc m p = ⊥ := by
  refine (AddSubgroup.eq_bot_iff_forall _).2 fun h hh => ?_
  obtain ⟨x, hx, rfl⟩ :=
    ((fullCubeDifferential Cc m).mem_abutmentFiltration_iff (cubeFiltration Cc) h).1 hh
  rw [cubeFiltration_eq_bot Cc hp, AddSubgroup.mem_bot] at hx
  have : x = 0 := Subtype.ext hx
  rw [this, QuotientAddGroup.mk_zero]

theorem cubeAbutmentFiltration_eq_top {p : ℤ} (hp : (N : ℤ) ≤ p) :
    cubeAbutmentFiltration Cc m p = ⊤ := by
  refine (AddSubgroup.eq_top_iff' _).2 fun h => ?_
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective h
  refine (fullCubeDifferential Cc m).mk_mem_abutmentFiltration (cubeFiltration Cc) x ?_
  rw [cubeFiltration_eq_top Cc hp]
  exact AddSubgroup.mem_top _

theorem nonempty_cubeSpectralPage_addEquiv_cubeAbutmentGraded (r : ℕ) (hr : N < r) (p : ℤ) :
    Nonempty (CubeSpectralPage Cc m r p ≃+ CubeAbutmentGraded Cc m p) := by
  have hsub : ∀ {G : Type} [AddCommGroup G] (Z B : AddSubgroup G), Z ≤ B →
      Subsingleton (↥Z ⧸ B.addSubgroupOf Z) := by
    intro G _ Z B h
    refine ⟨fun a b => ?_⟩
    induction a using QuotientAddGroup.induction_on with | H x => ?_
    induction b using QuotientAddGroup.induction_on with | H y => ?_
    rw [(QuotientAddGroup.eq_zero_iff x).2 (AddSubgroup.mem_addSubgroupOf.2 (h x.2)),
      (QuotientAddGroup.eq_zero_iff y).2 (AddSubgroup.mem_addSubgroupOf.2 (h y.2))]
  have htriv : ∀ {G H : Type} [AddCommGroup G] [AddCommGroup H], Subsingleton G →
      Subsingleton H → Nonempty (G ≃+ H) := by
    intro G H _ _ hG hH
    exact ⟨{ toFun := fun _ => 0
             invFun := fun _ => 0
             left_inv := fun _ => hG.elim _ _
             right_inv := fun _ => hH.elim _ _
             map_add' := fun _ _ => (add_zero 0).symm }⟩
  set d := fullCubeDifferential Cc m with hd_def
  set F := cubeFiltration Cc with hF_def
  have hFm : Monotone F := fun a b hab x hx w hw => hx w (lt_of_le_of_lt hab hw)
  rcases lt_or_ge p 0 with hp | hp0
  · refine htriv (hsub _ _ fun x hx => ?_) (hsub _ _ fun x hx => ?_)
    · have : x = 0 := by
        have h0 : x ∈ cubeFiltration Cc p := hx.1
        rwa [cubeFiltration_eq_bot Cc hp, AddSubgroup.mem_bot] at h0
      rw [this]
      exact zero_mem _
    · rw [show d.abutmentFiltration F p = cubeAbutmentFiltration Cc m p from rfl,
        cubeAbutmentFiltration_eq_bot Cc m hp, AddSubgroup.mem_bot] at hx
      rw [hx]
      exact zero_mem _
  rcases le_or_gt p N with hpN | hpN
  · obtain ⟨e⟩ := d.nonempty_abutmentGraded_addEquiv F hFm p
    have hpr : p - (r : ℤ) < 0 := by omega
    have hZ : d.filtrationCycles F r p = F p ⊓ d.ker := by
      rw [AddMonoidHom.filtrationCycles, hF_def, cubeFiltration_eq_bot Cc hpr,
        AddMonoidHom.comap_bot]
    have hB : d.filtrationBoundaries F r p = (F (p - 1) ⊓ d.ker) ⊔ (F p ⊓ d.range) := by
      have h1 : p - 1 - ((r - 1 : ℕ) : ℤ) < 0 := by omega
      have h2 : (N : ℤ) ≤ p + r - 1 := by omega
      have h3 : p + r - 1 - ((r - 1 : ℕ) : ℤ) = p := by omega
      rw [AddMonoidHom.filtrationBoundaries, AddMonoidHom.filtrationCycles,
        AddMonoidHom.filtrationCycles, h3, hF_def, cubeFiltration_eq_bot Cc h1,
        cubeFiltration_eq_top Cc h2, AddMonoidHom.comap_bot, top_inf_eq,
        AddSubgroup.map_comap_eq, inf_comm (d.range)]
    refine ⟨AddEquiv.trans ?_ e.symm⟩
    change d.filtrationCycles F r p ⧸ (d.filtrationBoundaries F r p).addSubgroupOf
      (d.filtrationCycles F r p) ≃+ _
    rw [hZ, hB]
  · refine htriv (hsub _ _ fun x hx => ?_) (hsub _ _ fun x hx => ?_)
    · refine AddSubgroup.mem_sup_left ⟨?_, ?_⟩
      · change x ∈ cubeFiltration Cc (p - 1)
        rw [cubeFiltration_eq_top Cc (by omega)]
        exact AddSubgroup.mem_top _
      · have h4 : p - 1 - ((r - 1 : ℕ) : ℤ) = p - r := by omega
        rw [h4]
        exact hx.2
    · rw [show d.abutmentFiltration F (p - 1) = cubeAbutmentFiltration Cc m (p - 1) from rfl,
        cubeAbutmentFiltration_eq_top Cc m (by omega)]
      exact AddSubgroup.mem_top _

end InstantonFloer
