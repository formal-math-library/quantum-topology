import Canon.Lemmas.ClassicalLanglands.Picard.Projectivity.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated

/-!
# A scheme finite over projective space is projective

If a scheme proper over `Spec A` has a finite morphism to `ℙᴺ` over `A`, it has a closed immersion
into some `ℙᴹ` over `A`: generators of the finite algebras over the standard charts extend, after
multiplying by a high power of the coordinates, to new coordinates. This is how the products of
theta sections make the Jacobian projective.
-/

open CategoryTheory MvPolynomial TopologicalSpace

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

namespace AlgebraicGeometry.ProjectiveCoordinates

variable {A : Type u} [CommRing A] {Y : Scheme.{u}} {n : ℕ} {s : Y ⟶ Spec (.of A)}
  (D : ProjectiveCoordinates s n)

/-- A function on the chart `i` is the pivot `i` part of a compatible family of degree `m`: on the
chart `j` it is multiplied by the `m`-th power of the ratio of the pivot `i` to the pivot `j`. -/
def IsExtension (i : D.index) (b : Γ(Y, D.chart i)) (m : ℕ) (c : ∀ j, Γ(Y, D.chart j)) : Prop :=
  c i = b ∧ ∀ j l,
    Y.presheaf.map (homOfLE (inf_le_left : D.chart j ⊓ D.chart l ≤ D.chart j)).op (c j) =
      Y.presheaf.map (homOfLE (inf_le_left : D.chart j ⊓ D.chart l ≤ D.chart j)).op
          (D.ratio j (D.pivot l)) ^ m *
        Y.presheaf.map (homOfLE (inf_le_right : D.chart j ⊓ D.chart l ≤ D.chart l)).op (c l)

/-- Restriction twice is restriction once. -/
theorem map_map_apply {U V W : Y.Opens} (h : V ≤ U) (h' : W ≤ V) (x : Γ(Y, U)) :
    Y.presheaf.map (homOfLE h').op (Y.presheaf.map (homOfLE h).op x) =
      Y.presheaf.map (homOfLE (h'.trans h)).op x := by
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

/-- Ratios multiply on every open inside two charts. -/
theorem ratio_mul_of_le (i j : D.index) (l : Fin (n + 1)) {W : Y.Opens} (hi : W ≤ D.chart i)
    (hj : W ≤ D.chart j) :
    Y.presheaf.map (homOfLE hi).op (D.ratio i (D.pivot j)) *
        Y.presheaf.map (homOfLE hj).op (D.ratio j l) =
      Y.presheaf.map (homOfLE hi).op (D.ratio i l) := by
  have h := congrArg (Y.presheaf.map (homOfLE (le_inf hi hj)).op) (D.ratio_mul i j l)
  rwa [map_mul, map_map_apply, map_map_apply, map_map_apply] at h

/-- An extension in one degree gives extensions in all higher degrees. -/
theorem IsExtension.raise {i : D.index} {b : Γ(Y, D.chart i)} {m : ℕ}
    {c : ∀ j, Γ(Y, D.chart j)} (h : D.IsExtension i b m c) (d : ℕ) :
    D.IsExtension i b (m + d) fun j => D.ratio j (D.pivot i) ^ d * c j := by
  refine ⟨by simp [D.ratio_pivot, h.1], fun j l => ?_⟩
  simp only [map_mul, map_pow, h.2 j l]
  rw [← D.ratio_mul_of_le j l (D.pivot i) inf_le_left inf_le_right, mul_pow, pow_add]
  ring

/-- Every function on an affine chart extends in some degree. -/
theorem exists_isExtension (haff : ∀ i, IsAffineOpen (D.chart i)) (i : D.index)
    (b : Γ(Y, D.chart i)) : ∃ m c, D.IsExtension i b m c := by
  classical
  cases nonempty_fintype D.index
  -- each chart receives the function after multiplying by a power
  have hext : ∀ j, ∃ (m : ℕ) (y : Γ(Y, D.chart j)),
      Y.presheaf.map (homOfLE (inf_le_left : D.chart j ⊓ D.chart i ≤ D.chart j)).op y =
        Y.presheaf.map (homOfLE (inf_le_left : D.chart j ⊓ D.chart i ≤ D.chart j)).op
            (D.ratio j (D.pivot i)) ^ m *
          Y.presheaf.map (homOfLE (inf_le_right : D.chart j ⊓ D.chart i ≤ D.chart i)).op b := by
    intro j
    have aux : ∀ (W : Y.Opens) (hWj : W ≤ D.chart j) (hWi : W ≤ D.chart i),
        Y.basicOpen (D.ratio j (D.pivot i)) = W → ∃ (m : ℕ) (y : Γ(Y, D.chart j)),
          Y.presheaf.map (homOfLE hWj).op y =
            Y.presheaf.map (homOfLE hWj).op (D.ratio j (D.pivot i)) ^ m *
              Y.presheaf.map (homOfLE hWi).op b := by
      rintro W hWj hWi rfl
      exact exists_eq_pow_mul_of_isCompact_of_isQuasiSeparated Y (D.chart j) (haff j).isCompact
        (haff j).isQuasiSeparated (D.ratio j (D.pivot i)) (Y.presheaf.map (homOfLE hWi).op b)
    exact aux _ inf_le_left inf_le_right (D.basicOpen_ratio j i)
  choose m y hy using hext
  obtain ⟨M, hM⟩ : ∃ M, ∀ j, m j ≤ M := ⟨∑ j, m j, fun j => Finset.single_le_sum
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)⟩
  let z : ∀ j, Γ(Y, D.chart j) := fun j => D.ratio j (D.pivot i) ^ (M - m j) * y j
  have hz : ∀ j (W : Y.Opens) (hj : W ≤ D.chart j) (hi : W ≤ D.chart i),
      Y.presheaf.map (homOfLE hj).op (z j) = Y.presheaf.map (homOfLE hj).op
        (D.ratio j (D.pivot i)) ^ M * Y.presheaf.map (homOfLE hi).op b := by
    intro j W hj hi
    have h := congrArg (Y.presheaf.map (homOfLE (le_inf hj hi)).op) (hy j)
    rw [map_mul, map_pow, map_map_apply, map_map_apply, map_map_apply] at h
    simp only [z, map_mul, map_pow, h]
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (hM j)]
  -- on double overlaps the family is compatible after a further power
  have hkill : ∀ j l, ∃ d : ℕ,
      Y.presheaf.map (homOfLE (inf_le_left : D.chart j ⊓ D.chart l ≤ D.chart j)).op
          (D.ratio j (D.pivot i)) ^ d *
        (Y.presheaf.map (homOfLE (inf_le_left : D.chart j ⊓ D.chart l ≤ D.chart j)).op (z j) -
          Y.presheaf.map (homOfLE (inf_le_left : D.chart j ⊓ D.chart l ≤ D.chart j)).op
              (D.ratio j (D.pivot l)) ^ M *
            Y.presheaf.map (homOfLE (inf_le_right : D.chart j ⊓ D.chart l ≤ D.chart l)).op
              (z l)) = 0 := by
    intro j l
    have hW : IsAffineOpen (D.chart j ⊓ D.chart l) := by
      rw [← D.basicOpen_ratio]
      exact (haff j).basicOpen _
    refine exists_of_res_zero_of_qcqs hW.isCompact hW.isQuasiSeparated ?_
    set r := Y.presheaf.map (homOfLE (inf_le_left : D.chart j ⊓ D.chart l ≤ D.chart j)).op
      (D.ratio j (D.pivot i))
    have hr : Y.basicOpen r ≤ D.chart i := by
      rw [Scheme.basicOpen_res, D.basicOpen_ratio]
      exact inf_le_right.trans inf_le_right
    change Y.presheaf.map (homOfLE (Y.basicOpen_le r)).op _ = 0
    clear_value z
    simp only [map_sub, map_mul, map_pow, map_map_apply]
    rw [hz j _ _ hr, hz l _ _ hr,
      ← D.ratio_mul_of_le j l (D.pivot i) ((Y.basicOpen_le r).trans inf_le_left)
        ((Y.basicOpen_le r).trans inf_le_right), mul_pow]
    ring
  choose d hd using hkill
  obtain ⟨N, hN⟩ : ∃ N, ∀ j l, d j l ≤ N := ⟨∑ p : D.index × D.index, d p.1 p.2, fun j l =>
    Finset.single_le_sum (f := fun p : D.index × D.index => d p.1 p.2)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ (j, l))⟩
  refine ⟨M + N, fun j => D.ratio j (D.pivot i) ^ N * z j, ?_, fun j l => ?_⟩
  · have h := hz i (D.chart i) le_rfl le_rfl
    simp only [D.ratio_pivot, map_one, one_pow, one_mul] at h ⊢
    have hid : ∀ x : Γ(Y, D.chart i), Y.presheaf.map (homOfLE (le_refl (D.chart i))).op x = x :=
      fun x => by simp
    rwa [hid, hid] at h
  · simp only [map_mul, map_pow]
    rw [← D.ratio_mul_of_le j l (D.pivot i) inf_le_left inf_le_right, mul_pow]
    have h := hd j l
    rw [← D.ratio_mul_of_le j l (D.pivot i) inf_le_left inf_le_right, mul_pow] at h
    set a := Y.presheaf.map (homOfLE (inf_le_left : D.chart j ⊓ D.chart l ≤ D.chart j)).op
      (D.ratio j (D.pivot l))
    set e := Y.presheaf.map (homOfLE (inf_le_right : D.chart j ⊓ D.chart l ≤ D.chart l)).op
      (D.ratio l (D.pivot i))
    obtain ⟨N', rfl⟩ : ∃ N', N = d j l + N' := ⟨N - d j l, (Nat.add_sub_cancel' (hN j l)).symm⟩
    simp only [pow_add, sub_eq_zero, mul_sub] at h ⊢
    linear_combination (a ^ N' * e ^ N') * h

end AlgebraicGeometry.ProjectiveCoordinates

namespace AlgebraicGeometry

open ProjectiveCoordinates

variable {A : Type u} [CommRing A] {Y : Scheme.{u}}

/-- A relation between functions on two opens holds for the functions pulled back. -/
theorem app_mul_app {Z : Scheme.{u}} (g : Y ⟶ Z) {U V : Z.Opens} {a c : Γ(Z, U)} {b : Γ(Z, V)}
    (h : Z.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op a *
        Z.presheaf.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op b =
      Z.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op c) :
    Y.presheaf.map (homOfLE (inf_le_left : g ⁻¹ᵁ U ⊓ g ⁻¹ᵁ V ≤ g ⁻¹ᵁ U)).op (g.app U a) *
        Y.presheaf.map (homOfLE (inf_le_right : g ⁻¹ᵁ U ⊓ g ⁻¹ᵁ V ≤ g ⁻¹ᵁ V)).op (g.app V b) =
      Y.presheaf.map (homOfLE (inf_le_left : g ⁻¹ᵁ U ⊓ g ⁻¹ᵁ V ≤ g ⁻¹ᵁ U)).op (g.app U c) := by
  have h := congrArg (g.app _) h
  simp only [map_mul, ← ConcreteCategory.comp_apply, Scheme.Hom.naturality] at h
  exact h

/-- A scheme proper over `Spec A` with a finite morphism to projective space over `A` has a closed
immersion into a projective space over `A`. -/
theorem exists_isClosedImmersion_of_isFinite {N : ℕ} (s : Y ⟶ Spec (.of A)) [IsProper s]
    (g : Y ⟶ projectiveSpaceRing N A) [IsFinite g] (hg : g ≫ projectiveSpaceToBase N A = s) :
    ∃ (M : ℕ) (f : Y ⟶ projectiveSpaceRing M A),
      IsClosedImmersion f ∧ f ≫ projectiveSpaceToBase M A = s := by
  classical
  let P := projectiveSpaceChartData N A
  have hsup : ⨆ j, Proj.basicOpen (grading N A) (X j) = (⊤ : (projectiveSpaceRing N A).Opens) :=
    P.iSup_chart
  -- coordinates of the finite map
  let E : ProjectiveCoordinates s N :=
    { index := Fin (N + 1)
      pivot := id
      chart := fun j => g ⁻¹ᵁ Proj.basicOpen (grading N A) (X j)
      iSup_chart := by rw [← Scheme.Hom.preimage_iSup, hsup, Scheme.Hom.preimage_top]
      ratio := fun j l => g.app _ (coordinateRatio N A j l)
      ratio_pivot := fun j => by
        have h : coordinateRatio N A j j = 1 := P.ratio_self j
        simp [h]
      basicOpen_ratio := fun i j => by
        rw [← Scheme.preimage_basicOpen, basicOpen_coordinateRatio, Scheme.Hom.preimage_inf]
        rfl
      ratio_mul := fun i j l => app_mul_app g (coordinateRatio_mul N A i j l) }
  have haff : ∀ j, IsAffineOpen (E.chart j) := fun j =>
    (P.isAffineOpen_chart j).preimage g
  have hfin : ∀ j, ∃ S : Finset Γ(Y, E.chart j),
      Subring.closure (Set.range (baseHom s (E.chart j)) ∪ S) = ⊤ := by
    intro j
    have hf : (g.app (Proj.basicOpen (grading N A) (X j))).hom.Finite :=
      g.finite_app _ (P.isAffineOpen_chart j)
    let _ := (g.app (Proj.basicOpen (grading N A) (X j))).hom.toAlgebra
    obtain ⟨S, hS⟩ := (hf : Module.Finite _ _).fg_top
    refine ⟨S ∪ Finset.univ.image fun l => E.ratio j l, eq_top_iff.2 fun x _ => ?_⟩
    have hbase : ∀ z, g.app (Proj.basicOpen (grading N A) (X j)) z ∈ Subring.closure
        (Set.range (baseHom s (E.chart j)) ∪
          ((S ∪ Finset.univ.image fun l => E.ratio j l : Finset _) : Set Γ(Y, E.chart j))) := by
      intro z
      have hle : (⊤ : Subring _) ≤ (Subring.closure (Set.range (baseHom s (E.chart j)) ∪
          ((S ∪ Finset.univ.image fun l => E.ratio j l : Finset _) :
            Set Γ(Y, E.chart j)))).comap (g.app (Proj.basicOpen (grading N A) (X j))).hom := by
        refine (P.closure_eq_top j).symm.trans_le (Subring.closure_le.2 ?_)
        rintro _ (⟨a, rfl⟩ | ⟨l, rfl⟩)
        · refine Subring.subset_closure (Or.inl ⟨a, ?_⟩)
          have h2 := baseHom_comp g (projectiveSpaceToBase N A)
            (le_refl (g ⁻¹ᵁ Proj.basicOpen (grading N A) (X j))) a
          rw [← Scheme.Hom.app_eq_appLE, hg] at h2
          exact h2.symm
        · exact Subring.subset_closure (Or.inr (Finset.mem_coe.2 (Finset.mem_union_right _
            (Finset.mem_image.2 ⟨l, Finset.mem_univ _, rfl⟩))))
      exact hle (Subring.mem_top z)
    have hx : x ∈ Submodule.span Γ(projectiveSpaceRing N A, Proj.basicOpen (grading N A) (X j))
        (S : Set Γ(Y, g ⁻¹ᵁ Proj.basicOpen (grading N A) (X j))) := hS ▸ trivial
    induction hx using Submodule.span_induction with
    | mem x hx =>
      exact Subring.subset_closure (Or.inr (Finset.mem_coe.2 (Finset.mem_union_left _ hx)))
    | zero => exact zero_mem _
    | add x y _ _ hx hy => exact add_mem (hx trivial) (hy trivial)
    | smul a x _ hx => exact mul_mem (hbase a) (hx trivial)
  choose S hS using hfin
  let Q : Type u := Σ j : Fin (N + 1), {b // b ∈ S j}
  choose m c hc using fun q : Q => E.exists_isExtension haff q.1 q.2.1
  obtain ⟨d, hd0, hd⟩ : ∃ d, 0 < d ∧ ∀ q, m q ≤ d :=
    ⟨(∑ q, m q) + 1, Nat.succ_pos _, fun q => (Finset.single_le_sum
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ q)).trans (Nat.le_succ _)⟩
  let c' : Q → ∀ j, Γ(Y, E.chart j) := fun q j => E.ratio j q.1 ^ (d - m q) * c q j
  have hc' : ∀ q : Q, E.IsExtension q.1 q.2.1 d (c' q) := fun q => by
    have h := (hc q).raise E (d - m q)
    rwa [Nat.add_sub_cancel' (hd q)] at h
  -- the new coordinates
  obtain ⟨M, ⟨e⟩⟩ : ∃ M, Nonempty (Fin (N + 1) ⊕ Q ≃ Fin (M + 1)) :=
    ⟨N + Fintype.card Q, ⟨Fintype.equivFinOfCardEq (by simp; omega)⟩⟩
  let D : ProjectiveCoordinates s M :=
    { index := Fin (N + 1)
      pivot := fun j => e (.inl j)
      chart := E.chart
      iSup_chart := E.iSup_chart
      ratio := fun j l => Sum.elim (fun i => E.ratio j i ^ d) (fun q => c' q j) (e.symm l)
      ratio_pivot := fun j => by
        simp only [Equiv.symm_apply_apply, Sum.elim_inl]
        rw [show E.ratio j j = 1 from E.ratio_pivot j, one_pow]
      basicOpen_ratio := fun i j => by
        simp only [Equiv.symm_apply_apply, Sum.elim_inl, Scheme.basicOpen_pow _ _ hd0]
        exact E.basicOpen_ratio i j
      ratio_mul := fun i j l => by
        obtain ⟨l, rfl⟩ := e.surjective l
        simp only [Equiv.symm_apply_apply]
        cases l with
        | inl l =>
          simp only [Sum.elim_inl, map_pow, ← mul_pow]
          exact congrArg (· ^ d) (E.ratio_mul i j l)
        | inr q =>
          simp only [Sum.elim_inl, Sum.elim_inr, map_pow]
          exact ((hc' q).2 i j).symm }
  refine ⟨M, D.toProjectiveSpace, D.isClosedImmersion haff fun j => ?_, D.toProjectiveSpace_toBase⟩
  refine eq_top_iff.2 ((hS j).symm.trans_le (Subring.closure_mono (Set.union_subset_union
    subset_rfl ?_)))
  intro b hb
  refine ⟨e (.inr ⟨j, b, hb⟩), ?_⟩
  change Sum.elim _ _ (e.symm (e _)) = b
  rw [Equiv.symm_apply_apply, Sum.elim_inr]
  exact (hc' ⟨j, b, hb⟩).1

end AlgebraicGeometry
