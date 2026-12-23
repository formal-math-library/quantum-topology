import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.GoodFiltration

/-!
# Maps of filtered modules that lower degrees

A linear map `d` of filtered modules over a ring with a differential frame gives maps from the
graded module of the elements `x` with `d x` of a degree lower by `r`: to `x` and to `d x`. The
elements whose images are lower by one more are the kernel of the second map; the ones of lower
degree are the kernel of the first.

## Main definitions

* `DifferentialFrame.Filtration.lowered`: the degree of `x` and of `d x`, raised by `r`.
* `DifferentialFrame.Filtration.grLower`: the graded map of a map that lowers degrees by `r`.
-/

noncomputable section

namespace DifferentialFrame.Filtration

variable {R D : Type*} [CommRing R] [Ring D] {n : ℕ} {Φ : DifferentialFrame R D n}
  {A B : Type*} [AddCommGroup A] [Module D A] [AddCommGroup B] [Module D B]
  (F : Φ.Filtration A) (G : Φ.Filtration B)

/-- Operators on elements with a lower bound for the degree. -/
theorem smul_mem_sub {a j r : ℕ} {P : D} {m : B} (hP : P ∈ Φ.orderLT (a + 1))
    (hm : m ∈ G.level (j - r)) : P • m ∈ G.level (a + j - r) := by
  rcases le_or_gt r j with h | h
  · rw [Nat.add_sub_assoc h]
    exact G.smul_mem' hP hm
  · rw [Nat.sub_eq_zero_of_le h.le, G.level_zero, AddSubgroup.mem_bot] at hm
    rw [hm, smul_zero]
    exact zero_mem _

/-- The graded map of a linear map that lowers degrees by `r`. -/
def grLower (r : ℕ) (d : A →ₗ[D] B) (hd : ∀ j, ∀ m ∈ F.level j, d m ∈ G.level (j - r)) :
    F.Gr →ₗ[MvPolynomial (Fin n) R] G.Gr :=
  have hd' (j : ℕ) (x : F.level (j + 1)) : d x ∈ G.level (j - r + 1) :=
    G.mono' (by omega) (hd _ _ x.2)
  let φ : F.Gr →+ G.Gr := DirectSum.toAddMonoid fun j =>
    QuotientAddGroup.lift _
      ((G.cls (j - r)).comp (AddMonoidHom.mk' (fun x : F.level (j + 1) =>
        (⟨d x, hd' j x⟩ : G.level (j - r + 1))) fun x y => Subtype.ext (map_add d (x : A) y)))
      fun x hx => (G.cls_eq_zero_iff _).2 (hd _ _ (AddSubgroup.mem_addSubgroupOf.1 hx))
  have hφ (j : ℕ) (x : F.level (j + 1)) : φ (F.cls j x) = G.cls (j - r) ⟨d x, hd' j x⟩ :=
    DirectSum.toAddMonoid_of _ _ _
  { toFun := φ
    map_add' := φ.map_add
    map_smul' := fun s y => by
      rw [RingHom.id_apply]
      induction y using F.gr_induction with
      | zero => simp only [smul_zero, map_zero]
      | add p q hp hq => simp only [smul_add, map_add, hp, hq]
      | cls j x =>
        induction s using MvPolynomial.induction_on' with
        | monomial α c =>
          rw [hφ, F.monomial_smul_cls, G.monomial_smul_cls, hφ]
          rcases le_or_gt r j with h | h
          · exact G.cls_congr (Nat.add_sub_assoc h _) (map_smul d _ _)
          · have h0 : d x = 0 := by
              have := hd _ _ x.2
              rwa [Nat.sub_eq_zero_of_le h, G.level_zero, AddSubgroup.mem_bot] at this
            rw [(G.cls_eq_zero_iff _).2, (G.cls_eq_zero_iff _).2]
            · show _ • d x ∈ _
              rw [h0, smul_zero]
              exact zero_mem _
            · show d (_ • _) ∈ _
              rw [map_smul, h0, smul_zero]
              exact zero_mem _
        | add p q hp hq => simp only [add_smul, map_add, hp, hq] }

variable {F G} {r : ℕ} {d : A →ₗ[D] B} (hd : ∀ j, ∀ m ∈ F.level j, d m ∈ G.level (j - r))

theorem grLower_cls (j : ℕ) (x : F.level (j + 1)) :
    grLower F G r d hd (F.cls j x) = G.cls (j - r) ⟨d x, G.mono' (by omega) (hd _ _ x.2)⟩ :=
  DirectSum.toAddMonoid_of _ _ _

/-- **Homogeneous parts** are carried to homogeneous parts. -/
theorem part_grLower (j : ℕ) (y : F.Gr) :
    G.part j (grLower F G r d hd y) = grLower F G r d hd (F.part (j + r) y) := by
  induction y using F.gr_induction with
  | zero => simp only [map_zero]
  | add p q hp hq => simp only [map_add, hp, hq]
  | cls i x =>
    rw [grLower_cls, part_cls, part_cls]
    rcases le_or_gt r i with h | h
    · rw [apply_ite (grLower F G r d hd), map_zero, grLower_cls]
      exact if_congr (by omega) rfl rfl
    · have h0 : d x = 0 := by
        have := hd _ _ x.2
        rwa [Nat.sub_eq_zero_of_le h, G.level_zero, AddSubgroup.mem_bot] at this
      rw [if_neg (by omega : ¬ i = j + r), map_zero, ite_eq_right_iff]
      exact fun _ => (G.cls_eq_zero_iff _).2 (by
        show d x ∈ _
        rw [h0]
        exact zero_mem _)

/-- An element belongs to a submodule if its homogeneous parts do. -/
theorem mem_of_part_mem (N : Submodule (MvPolynomial (Fin n) R) F.Gr) {y : F.Gr}
    (h : ∀ j, F.part j y ∈ N) : y ∈ N := by
  classical
  rw [show y = _ from (DirectSum.sum_support_of (β := fun j => F.Piece j) y).symm]
  exact sum_mem fun j _ => h j

/-- **The kernel** of the graded map is known on homogeneous elements. -/
theorem ker_grLower_le {N : Submodule (MvPolynomial (Fin n) R) F.Gr}
    (h : ∀ j (x : F.level (j + 1)), d x ∈ G.level (j - r) → F.cls j x ∈ N) :
    LinearMap.ker (grLower F G r d hd) ≤ N := by
  intro y hy
  refine mem_of_part_mem N fun j => ?_
  obtain ⟨x, hx⟩ := F.exists_eq_cls_part j y
  rw [← hx]
  refine h j x ?_
  rcases le_or_gt r j with hr | hr
  · have h1 := part_grLower hd (j - r) y
    rw [LinearMap.mem_ker.1 hy, map_zero, Nat.sub_add_cancel hr, ← hx, grLower_cls, eq_comm,
      cls_eq_zero_iff] at h1
    exact h1
  · exact G.mono' (by omega) (hd _ _ x.2)

/-! ### The degrees of an element and of its image -/

variable (F G r d) in
/-- The filtration by the degree of an element and by that of its image, raised by `r`. -/
def lowered : Φ.Filtration A where
  level j := F.level j ⊓ (G.level (j - r)).comap d.toAddMonoidHom
  level_zero := by rw [F.level_zero, bot_inf_eq]
  mono' i j h := inf_le_inf (F.mono' h)
    (AddSubgroup.comap_mono (G.mono' (Nat.sub_le_sub_right h r)))
  exhaustive m := by
    obtain ⟨i, hi⟩ := F.exhaustive m
    obtain ⟨j, hj⟩ := G.exhaustive (d m)
    exact ⟨i + (j + r), F.mono' (Nat.le_add_right _ _) hi, G.mono' (by omega) hj⟩
  smul_mem' {a j P m} hP hm := ⟨F.smul_mem' hP hm.1, by
    show d (P • m) ∈ G.level (a + j - r)
    rw [map_smul]
    exact G.smul_mem_sub hP hm.2⟩

theorem mem_lowered {j : ℕ} {x : A} :
    x ∈ (F.lowered G r d).level j ↔ x ∈ F.level j ∧ d x ∈ G.level (j - r) :=
  Iff.rfl

variable (F G r d) in
/-- The graded map that forgets the degree of the image. -/
def lowerSource : (F.lowered G r d).Gr →ₗ[MvPolynomial (Fin n) R] F.Gr :=
  grLower _ _ 0 LinearMap.id fun _ _ hm => (mem_lowered.1 hm).1

variable (F G r d) in
/-- The graded map to the images. -/
def lowerTarget : (F.lowered G r d).Gr →ₗ[MvPolynomial (Fin n) R] G.Gr :=
  grLower _ _ r d fun _ _ hm => (mem_lowered.1 hm).2

theorem lowerSource_cls {j : ℕ} (x : (F.lowered G r d).level (j + 1)) :
    F.lowerSource G r d ((F.lowered G r d).cls j x) = F.cls j ⟨x, (mem_lowered.1 x.2).1⟩ :=
  grLower_cls _ _ _

theorem lowerTarget_cls {j : ℕ} (x : (F.lowered G r d).level (j + 1)) :
    F.lowerTarget G r d ((F.lowered G r d).cls j x) =
      G.cls (j - r) ⟨d x, G.mono' (by omega) (mem_lowered.1 x.2).2⟩ :=
  grLower_cls _ _ _

theorem part_lowerSource (j : ℕ) (y : (F.lowered G r d).Gr) :
    F.part j (F.lowerSource G r d y) = F.lowerSource G r d ((F.lowered G r d).part j y) :=
  part_grLower _ _ _

/-- **Images that are lower by one more**: they come from the kernel of the map to the images. -/
theorem map_ker_lowerTarget : (LinearMap.ker (F.lowerTarget G r d)).map (F.lowerSource G r d) =
    LinearMap.range (F.lowerSource G (r + 1) d) := by
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 (ker_grLower_le _ fun j x hx => ?_)) ?_
  · have h : (x : A) ∈ (F.lowered G (r + 1) d).level (j + 1) :=
      mem_lowered.2 ⟨(mem_lowered.1 x.2).1, G.mono' (by omega) hx⟩
    exact ⟨(F.lowered G (r + 1) d).cls j ⟨x, h⟩, (lowerSource_cls _).trans (lowerSource_cls x).symm⟩
  · rintro _ ⟨y, rfl⟩
    induction y using (F.lowered G (r + 1) d).gr_induction with
    | zero => rw [map_zero]; exact zero_mem _
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | cls j x =>
      have h := mem_lowered.1 x.2
      have h' : (x : A) ∈ (F.lowered G r d).level (j + 1) :=
        mem_lowered.2 ⟨h.1, G.mono' (by omega) h.2⟩
      refine ⟨(F.lowered G r d).cls j ⟨x, h'⟩, ?_, (lowerSource_cls _).trans
        (lowerSource_cls x).symm⟩
      exact (lowerTarget_cls _).trans ((G.cls_eq_zero_iff _).2 (G.mono' (by omega) h.2))

/-- **Elements of lower degree**: their images are those of a smaller difference of degrees. -/
theorem map_ker_lowerSource :
    (LinearMap.ker (F.lowerSource G (r + 1) d)).map (F.lowerTarget G (r + 1) d) =
      LinearMap.range (F.lowerTarget G r d) := by
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 (ker_grLower_le _ fun j x hx => ?_)) ?_
  · have h := mem_lowered.1 x.2
    rcases j with _ | j
    · rw [(cls_eq_zero_iff _ _).2 (mem_lowered.2 ⟨hx, G.mono' (by omega) h.2⟩)]
      exact zero_mem _
    · have h' : (x : A) ∈ (F.lowered G r d).level (j + 1) :=
        mem_lowered.2 ⟨hx, G.mono' (by omega) h.2⟩
      refine ⟨(F.lowered G r d).cls j ⟨x, h'⟩,
        (lowerTarget_cls _).trans (Eq.trans ?_ (lowerTarget_cls _).symm)⟩
      exact G.cls_congr (by omega) rfl
  · rintro _ ⟨y, rfl⟩
    induction y using (F.lowered G r d).gr_induction with
    | zero => rw [map_zero]; exact zero_mem _
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | cls j x =>
      have h := mem_lowered.1 x.2
      have h' : (x : A) ∈ (F.lowered G (r + 1) d).level (j + 1 + 1) :=
        mem_lowered.2 ⟨F.mono' (Nat.le_succ _) h.1, G.mono' (by omega) h.2⟩
      refine ⟨(F.lowered G (r + 1) d).cls (j + 1) ⟨x, h'⟩, ?_, (lowerTarget_cls _).trans
          (Eq.trans ?_ (lowerTarget_cls _).symm)⟩
      · exact (lowerSource_cls _).trans ((F.cls_eq_zero_iff _).2 h.1)
      · exact G.cls_congr (by omega) rfl

end DifferentialFrame.Filtration
