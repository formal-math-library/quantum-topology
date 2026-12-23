/-
Formal complexes of cubes without endomorphisms other than the multiples of the identity.
-/
import Canon.Lemmas.BarNatan.CubeEntries

/-!
# Rigid cubes

The formal complex of a commutative cube has no chain endomorphisms but the integer multiples
of the identity as soon as every endomorphism of a vertex is an integer multiple of its
identity, there is no nonzero morphism between two different vertices of the same height, and
no nonzero integer multiple of a map along an edge vanishes
(`BarNatan.exists_eq_zsmul_id_cubeComplex`): such an endomorphism is diagonal, with an integer
at every vertex, and the integers at the two ends of an edge agree.  A morphism between chain
objects of the formal complexes of two cubes vanishes as soon as there is no nonzero morphism
between the vertices of the two layers (`BarNatan.eq_zero_of_forall_entry_eq_zero`).
-/

open CategoryTheory

namespace BarNatan

universe v u

variable {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  {C : Type u} [Category.{v} C] [Preadditive C]

/-- A morphism between chain objects of the formal complexes of two cubes is zero as soon as
all morphisms between the vertices of the two layers are zero. -/
theorem eq_zero_of_forall_entry_eq_zero {X : (ι → Bool) → C} {Y : (ι' → Bool) → C}
    (so : LinearOrder (ι → Bool)) (shift j : ℤ) (so' : LinearOrder (ι' → Bool)) (shift' j' : ℤ)
    (h : ∀ s ∈ cubeLayer ι shift j, ∀ t ∈ cubeLayer ι' shift' j', ∀ f : X s ⟶ Y t, f = 0)
    (f : cubeObj X so shift j ⟶ cubeObj Y so' shift' j') : f = 0 := by
  exact (cubeMatrix_cubeEntryOf so shift j so' shift' j' f).symm.trans
    ((cubeMatrix_congr fun s hs t ht => h s hs t ht _).trans
      (cubeMatrix_zero so shift j so' shift' j'))

omit [Fintype ι'] [DecidableEq ι'] [DecidableEq ι] in
/-- The sign of an edge of the cube is not zero: it is a power of `-1`. -/
theorem cubeSign_ne_zero (lo : LinearOrder ι) (s s' : ι → Bool) : cubeSign lo s s' ≠ 0 := by
  unfold cubeSign
  exact pow_ne_zero _ (by norm_num)

omit [Fintype ι'] [DecidableEq ι'] [DecidableEq ι] in
/-- A vertex of the cube of positive height has a coordinate equal to `1`. -/
theorem exists_eq_true_of_cubeHeight_pos {s : ι → Bool} (h : 0 < cubeHeight s) :
    ∃ c, s c = true := by
  obtain ⟨c, hc⟩ := Finset.card_pos.1 h
  exact ⟨c, (Finset.mem_filter.1 hc).2⟩

omit [Fintype ι'] [DecidableEq ι'] in
/-- **The integers on the diagonal agree at the two ends of an edge.**  Let `m` be a family of
morphisms between the vertices of a cube which is `N s • 𝟙` at every vertex `s`, vanishes
between different vertices of the same height and commutes with the signed edge maps from `s`
to `t`.  If `s → t` is an edge along which no nonzero integer multiple of the map of the cube
vanishes, then `N s = N t`. -/
theorem eq_of_isCubeEdge_of_comm {X : (ι → Bool) → C} {e : ∀ s s', X s ⟶ X s'}
    (lo : LinearOrder ι) (m : ∀ s t, X s ⟶ X t) (N : (ι → Bool) → ℤ)
    (hN : ∀ s, m s s = N s • 𝟙 (X s))
    (h0 : ∀ s t, s ≠ t → cubeHeight s = cubeHeight t → m s t = 0) {s t : ι → Bool}
    (hst : IsCubeEdge s t)
    (hcomm : ∑ t', m s t' ≫ cubeEdge e lo t' t = ∑ s', cubeEdge e lo s s' ≫ m s' t)
    (ht : ∀ n : ℤ, n • e s t = 0 → n = 0) : N s = N t := by
  have hL : ∑ t', m s t' ≫ cubeEdge e lo t' t = m s s ≫ cubeEdge e lo s t := by
    refine Finset.sum_eq_single s (fun t' _ ht' => ?_) fun h => (h (Finset.mem_univ _)).elim
    by_cases hE : IsCubeEdge t' t
    · have h1 := hE.2
      have h2 := hst.2
      rw [h0 s t' (Ne.symm ht') (by omega), Limits.zero_comp]
    · rw [cubeEdge_eq_zero e lo hE, Limits.comp_zero]
  have hR : ∑ s', cubeEdge e lo s s' ≫ m s' t = cubeEdge e lo s t ≫ m t t := by
    refine Finset.sum_eq_single t (fun s' _ hs' => ?_) fun h => (h (Finset.mem_univ _)).elim
    by_cases hE : IsCubeEdge s s'
    · have h1 := hE.2
      have h2 := hst.2
      rw [h0 s' t hs' (by omega), Limits.comp_zero]
    · rw [cubeEdge_eq_zero e lo hE, Limits.zero_comp]
  rw [hL, hR, hN s, hN t, cubeEdge_eq e lo hst] at hcomm
  simp only [Preadditive.zsmul_comp, Preadditive.comp_zsmul, Category.id_comp,
    Category.comp_id] at hcomm
  have h1 : ((N s - N t) * cubeSign lo s t) • e s t = 0 := by
    rw [sub_mul, sub_smul, mul_smul, mul_smul, smul_comm (N s), hcomm, sub_self]
  have h2 : N s - N t = 0 := (mul_eq_zero.1 (ht _ h1)).resolve_right (cubeSign_ne_zero lo s t)
  omega

/-- **The formal complex of a cube of pairwise unrelated rigid objects is rigid.**  Let `e` be
a commutative cube such that every endomorphism of a vertex is an integer multiple of its
identity, every morphism between two different vertices of the same height is zero, and no
nonzero integer multiple of the map along an edge is zero.  Then every chain endomorphism of
the formal complex of the cube is an integer multiple of the identity. -/
theorem exists_eq_zsmul_id_cubeComplex {X : (ι → Bool) → C} {e : ∀ s s', X s ⟶ X s'}
    (he : IsCommCube e) (lo : LinearOrder ι) (so : LinearOrder (ι → Bool)) (shift : ℤ)
    (hX : ∀ s (f : X s ⟶ X s), ∃ n : ℤ, f = n • 𝟙 (X s))
    (h0 : ∀ s t, s ≠ t → cubeHeight s = cubeHeight t → ∀ f : X s ⟶ X t, f = 0)
    (ht : ∀ s s', IsCubeEdge s s' → ∀ n : ℤ, n • e s s' = 0 → n = 0)
    (ψ : cubeComplex e he lo so shift ⟶ cubeComplex e he lo so shift) :
    ∃ n : ℤ, ψ = n • 𝟙 (cubeComplex e he lo so shift) := by
  obtain ⟨m, hm⟩ := exists_cubeMatrix_eq so shift so shift (fun j => j) fun j => ψ.f j
  choose n hn using hX
  have hedge : ∀ s t, IsCubeEdge s t → n s (m s s) = n t (m t t) := fun s t hst =>
    eq_of_isCubeEdge_of_comm lo m (fun s => n s (m s s)) (fun s => hn s (m s s))
      (fun s t hne hh => h0 s t hne hh (m s t)) hst
      (comm_of_cubeMatrix_eq ψ m hm ((cubeHeight s : ℤ) - shift)
        ((mem_cubeLayer_iff s shift _).2 (by ring))
        ((mem_cubeLayer_iff t shift _).2 (by rw [hst.2]; push_cast; ring)))
      (ht s t hst)
  have hall : ∀ (k : ℕ) (s : ι → Bool), cubeHeight s = k →
      n s (m s s) = n (fun _ => false) (m (fun _ => false) fun _ => false) := by
    intro k
    induction k with
    | zero =>
      intro s hs
      have h1 : (fun _ => false) = s :=
        eq_of_le_of_cubeHeight_le (fun i hi => by simp at hi) (by omega)
      rw [← h1]
    | succ k ih =>
      intro s hs
      obtain ⟨c, hc⟩ := exists_eq_true_of_cubeHeight_pos (s := s) (by omega)
      have hc0 : Function.update s c false c = false := Function.update_self c false s
      have hs' : Function.update (Function.update s c false) c true = s := by
        rw [Function.update_idem, Function.update_eq_self_iff]
        exact hc.symm
      have hE := isCubeEdge_update hc0
      have hH := cubeHeight_update_true hc0
      rw [hs'] at hE hH
      rw [← hedge _ _ hE]
      exact ih _ (by omega)
  refine ⟨n (fun _ => false) (m (fun _ => false) fun _ => false), ?_⟩
  refine HomologicalComplex.hom_ext _ _ fun j => ?_
  rw [HomologicalComplex.zsmul_f_apply, HomologicalComplex.id_f]
  refine (hm j).trans (Eq.trans (cubeMatrix_congr (m' := fun s t =>
    n (fun _ => false) (m (fun _ => false) fun _ => false) • cubeDelta X s t)
    fun s hs t ht => ?_) ?_)
  · by_cases hst : s = t
    · subst hst
      rw [cubeDelta_self]
      exact (hn s (m s s)).trans (congrArg (· • 𝟙 (X s)) (hall _ s rfl))
    · rw [cubeDelta_of_ne X hst, smul_zero]
      rw [mem_cubeLayer_iff] at hs ht
      exact h0 s t hst (by omega) _
  · exact (cubeMatrix_zsmul _ (cubeDelta X) so shift j so shift j).symm.trans
      (congrArg (n (fun _ => false) (m (fun _ => false) fun _ => false) • ·)
        (cubeMatrix_cubeDelta X so shift j))

end BarNatan
