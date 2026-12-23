/-
Exchanges of consecutive numbers from the two generators of the permutations.
-/
import Canon.Bridge.Proofs.DouglasReutter.Representatives.ChoiceIndependence
import Canon.Bridge.Proofs.DouglasReutter.Locality.SwapFirst
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.GroupTheory.Perm.Closure

/-!
# Exchanges of consecutive numbers

The exchange of the two first vertices and the cyclic move of the last vertex to the front
generate all permutations of finitely many vertices, so every permutation of these is a
relabelling once the two are.  A complete choice on finitely many numbers extends to one on all
numbers, so exchanges of consecutive numbers keep the sums over complexes below any bound.

* `DouglasReutter.Locality.isRelabelling_of_finRotate`: all permutations of finitely many
  vertices.
* `DouglasReutter.Locality.IsClosedSigned.comap`: complexes renamed back monotonically.
* `DouglasReutter.Locality.isTranspositionInvariant_of_finRotate`: exchanges of consecutive
  numbers.
-/

open Canon.Pachner

namespace DouglasReutter.Locality

open CategoryTheory Bicategory SemistrictMonoidal

universe w' w v u

/-- Closed signed 4-simplices stay closed when they are renamed back by a monotone map. -/
theorem IsClosedSigned.comap {V W : Type*} [LinearOrder V] [LinearOrder W] {g : V → W}
    (hg : StrictMono g) {F : Finset (Finset V)} {σ : Finset W → ℤˣ}
    (h : IsClosedSigned (F.image (Finset.image g)) σ) :
    IsClosedSigned F fun s => σ (s.image g) := by
  have hi := Finset.image_injective hg.injective
  refine ⟨fun f hf => ?_, fun τ hτ f hf hτf => ?_, fun τ a b ha hb hab haF hbF => ?_⟩
  · rw [← Finset.card_image_of_injective f hg.injective,
      h.card_eq _ (Finset.mem_image_of_mem _ hf)]
  · have h2 := h.tetrahedron (τ.image g) (by rw [Finset.card_image_of_injective _ hg.injective, hτ])
      _ (Finset.mem_image_of_mem _ hf) (Finset.image_subset_image hτf)
    rw [Finset.filter_image, Finset.card_image_of_injective _ hi] at h2
    simpa only [Finset.image_subset_image_iff hg.injective] using h2
  · have key : ∀ x, faceSign (fun s => σ (s.image g)) (insert x τ) x =
        faceSign σ (insert (g x) (τ.image g)) (g x) := fun x => by
      rw [← Finset.image_insert, faceSign, faceSign, position, position, Finset.filter_image,
        Finset.card_image_of_injective _ hg.injective]
      simp only [hg.lt_iff_lt]
    rw [key, key]
    exact h.coherent (τ.image g) (g a) (g b) (by simpa [hg.injective.eq_iff] using ha)
      (by simpa [hg.injective.eq_iff] using hb) (hg.injective.ne hab)
      (by rw [← Finset.image_insert]; exact Finset.mem_image_of_mem _ haF)
      (by rw [← Finset.image_insert]; exact Finset.mem_image_of_mem _ hbF)

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]
  [∀ a b : B, Preadditive (a ⟶ b)] {M : SemistrictMonoidal B}
  {k : Type w'} [Field k] [∀ a b : B, Linear k (a ⟶ b)] [IsAlgClosed k]
  {h : M.IsPrefusion k} {P : M.PlanarPivotal} {S : Pivotal P}

/-- **All permutations of finitely many vertices are relabellings** once the cyclic one is. -/
theorem isRelabelling_of_finRotate (hS : S.IsSpherical) {n : ℕ}
    (hrot : IsRelabelling h S (finRotate (n + 2))) (π : Equiv.Perm (Fin (n + 2))) :
    IsRelabelling h S π := by
  have hmem : π ∈ Subgroup.closure
      ({finRotate (n + 2), Equiv.swap 0 (finRotate (n + 2) 0)} :
        Set (Equiv.Perm (Fin (n + 2)))) := by
    rw [Equiv.Perm.closure_cycle_adjacent_swap isCycle_finRotate support_finRotate 0]
    trivial
  induction hmem using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · exact hrot
    · rw [finRotate_apply, zero_add]
      exact isRelabelling_swap_zero_one h hS n
  | one => exact isRelabelling_one h S
  | mul x y _ _ hx hy => exact hx.mul hy
  | inv x _ hx =>
    have hpow : ∀ m, IsRelabelling h S (x ^ m) := fun m => by
      induction m with
      | zero => exact pow_zero x ▸ isRelabelling_one h S
      | succ m ih => exact pow_succ x m ▸ ih.mul hx
    rw [← mul_one x⁻¹, ← pow_orderOf_eq_one x, ← Nat.succ_pred_eq_of_pos (orderOf_pos x),
      pow_succ', inv_mul_cancel_left]
    exact hpow _

omit [IsAlgClosed k] in
/-- A complete choice on the numbers below `m` extends to all numbers. -/
theorem exists_extension (h : M.IsPrefusion k) {m : ℕ} {x y : Fin m} (hxy : x ≠ y) {ρ : Palette M}
    {R : Choice ρ (Fin m)} (hR : R.IsComplete) :
    ∃ (ρ' : Palette M) (_ : ρ.Le ρ') (R' : Choice ρ' ℕ), R'.IsComplete ∧
      ∀ s : Finset (Fin m), R'.obj (s.image Fin.val) = R.obj s ∧
        R'.hom (s.image Fin.val) = R.hom s := by
  classical
  obtain ⟨ρ', hle, -, T, hT, hTu⟩ := exists_palette_completion h ρ
  let back : Finset ℕ → Finset (Fin m) := fun t => Finset.univ.filter fun i => i.val ∈ t
  have hback : ∀ s : Finset (Fin m), back (s.image Fin.val) = s := fun s => by
    ext i
    simp [back, Fin.val_injective.eq_iff]
  have hin : ∀ s : Finset (Fin m), ∀ v ∈ s.image Fin.val, v < m := fun s v hv => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv
    exact i.isLt
  let R' : Choice ρ' ℕ :=
    { obj := fun e => if ∀ v ∈ e, v < m then R.obj (back e) else R.obj {x, y}
      hom := fun t A X Y => if ∀ v ∈ t, v < m then R.hom (back t) A X Y else T A X Y
      obj_subset := fun e => by split_ifs <;> exact (R.obj_subset _).trans hle.obj
      hom_subset := fun t A X Y => by
        split_ifs
        exacts [(R.hom_subset _ A X Y).trans (hle.hom A X Y), hT A X Y] }
  refine ⟨ρ', hle, R', ⟨fun e he => ?_, fun p q r hpq hqr => ?_⟩, fun s =>
    ⟨(if_pos (hin s)).trans (congrArg R.obj (hback s)),
      funext fun A => funext fun X => funext fun Y =>
        (if_pos (hin s)).trans (congrFun (congrFun (congrFun (congrArg R.hom (hback s)) A) X) Y)⟩⟩
  · simp only [R']
    split_ifs with hem
    · refine hR.1 _ ?_
      have : (back e).image Fin.val = e := by
        ext v
        simp only [back, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨i, hi, hv⟩ => hv ▸ hi, fun hv => ⟨⟨v, hem v hv⟩, hv, rfl⟩⟩
      rw [← Finset.card_image_of_injective _ Fin.val_injective, this, he]
    · exact hR.1 _ (Finset.card_pair hxy)
  · intro A hA X hX Y hY f hf
    by_cases hm : ∀ v ∈ ({p, q, r} : Finset ℕ), v < m
    · simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq] at hm
      obtain ⟨hp, hq, hr⟩ := hm
      obtain ⟨p, rfl⟩ : ∃ i : Fin m, i.val = p := ⟨⟨p, hp⟩, rfl⟩
      obtain ⟨q, rfl⟩ : ∃ i : Fin m, i.val = q := ⟨⟨q, hq⟩, rfl⟩
      obtain ⟨r, rfl⟩ : ∃ i : Fin m, i.val = r := ⟨⟨r, hr⟩, rfl⟩
      have hobj : ∀ i j : Fin m, R'.obj {i.val, j.val} = R.obj {i, j} := fun i j => by
        rw [← (show ({i, j} : Finset (Fin m)).image Fin.val = {i.val, j.val} by simp)]
        exact (if_pos (hin _)).trans (congrArg R.obj (hback _))
      rw [hobj] at hA hX hY
      have := hR.2 p q r hpq hqr A hA X hX Y hY f hf
      have himg : ({p.val, q.val, r.val} : Finset ℕ) = ({p, q, r} : Finset (Fin m)).image Fin.val :=
        by simp
      simpa only [R', himg, if_pos (hin _), hback] using this
    · simp only [R', if_neg hm]
      have hsub : ∀ e, ∀ W ∈ R'.obj e, W ∈ ρ.obj := fun e W hW => by
        simp only [R'] at hW
        split_ifs at hW <;> exact R.obj_subset _ hW
      exact hTu A (hsub _ A hA) X (hsub _ X hX) Y (hsub _ Y hY) f hf

/-- **Exchanges of consecutive numbers keep the sums**, once the cyclic moves do. -/
theorem isTranspositionInvariant_of_finRotate (hS : S.IsSpherical)
    (hrot : ∀ n, IsRelabelling h S (finRotate (n + 2))) : IsTranspositionInvariant h S := by
  classical
  intro a N ρ R hR
  let n := N + a
  let i : Fin (n + 2) := ⟨a, by omega⟩
  let j : Fin (n + 2) := ⟨a + 1, by omega⟩
  have hπ : ∀ v : Fin (n + 2), (Equiv.swap i j v).val = Equiv.swap a (a + 1) v.val := fun v => by
    simp only [Equiv.swap_apply_def, Fin.ext_iff, i, j]
    split_ifs <;> rfl
  obtain ⟨ρ', R', hR', key⟩ :=
    isRelabelling_of_finRotate hS (hrot n) (Equiv.swap i j) ρ (R.comap Fin.val)
      (hR.comap Fin.val_strictMono)
  obtain ⟨ρ'', hle, R'', hR'', hext⟩ :=
    exists_extension h (show i ≠ j by simp [i, j, Fin.ext_iff]) hR'
  refine ⟨ρ'', R'', hR'', fun F Sp σ hF hFN hSN f₀ f₁ => ?_⟩
  let back : Finset ℕ → Finset (Fin (n + 2)) := fun t => Finset.univ.filter fun v => v.val ∈ t
  have hback : ∀ t : Finset ℕ, t ⊆ Finset.range N → (back t).image Fin.val = t := fun t ht => by
    ext v
    simp only [back, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨w, hw, hv⟩ => hv ▸ hw,
      fun hv => ⟨⟨v, by have := Finset.mem_range.1 (ht hv); omega⟩, hv, rfl⟩⟩
  obtain ⟨F₀, rfl⟩ : ∃ F₀ : Finset (Finset (Fin (n + 2))), F₀.image (Finset.image Fin.val) = F :=
    ⟨F.image back, by
      rw [Finset.image_image]
      exact (Finset.image_congr fun f hf => hback f (hFN f hf)).trans Finset.image_id⟩
  obtain ⟨S₀, rfl⟩ : ∃ S₀ : Finset (Fin (n + 2)), S₀.image Fin.val = Sp := ⟨back Sp, hback Sp hSN⟩
  have hcomm : ∀ t : Finset (Fin (n + 2)),
      (t.image Fin.val).image (Equiv.swap a (a + 1)) =
        (t.image (Equiv.swap i j)).image Fin.val := fun t => by
    rw [Finset.image_image, Finset.image_image]
    exact Finset.image_congr fun v _ => (hπ v).symm
  have hF₀ : IsClosedSigned F₀ fun s => σ (s.image Fin.val) := hF.comap Fin.val_strictMono
  have hσ : ∀ s : Finset (Fin (n + 2)), relabelSign (Equiv.swap a (a + 1)) σ (s.image Fin.val) =
      relabelSign (Equiv.swap i j) (fun t => σ (t.image Fin.val)) s := by
    intro s
    obtain ⟨r, rfl⟩ : ∃ r : Finset (Fin (n + 2)), r.image (Equiv.swap i j) = s :=
      ⟨s.image (Equiv.swap i j).symm, by
        rw [Finset.image_image, Equiv.self_comp_symm, Finset.image_id]⟩
    rw [← hcomm, relabelSign_image, relabelSign_image]
    have e := permSign_comp (g := Equiv.swap a (a + 1)) (f := Fin.val) (s := r)
      (Equiv.injective _).injOn Fin.val_injective.injOn
    rw [show ⇑(Equiv.swap a (a + 1)) ∘ Fin.val = Fin.val ∘ ⇑(Equiv.swap i j) from
        funext fun v => (hπ v).symm,
      permSign_comp Fin.val_injective.injOn (Equiv.injective _).injOn,
      permSign_of_strictMonoOn (Fin.val_strictMono.strictMonoOn _),
      permSign_of_strictMonoOn (Fin.val_strictMono.strictMonoOn _), one_mul, mul_one] at e
    rw [e]
  obtain ⟨l⟩ : Nonempty (Label ρ' k) := by
    obtain ⟨X, ⟨hX, -⟩, -⟩ := hR'.1 {i, j} (Finset.card_pair (by simp [i, j, Fin.ext_iff]))
      M.tensorUnit h.isSimple_tensorUnit
    exact ⟨.inl ⟨X, R'.obj_subset _ hX⟩⟩
  have hD : ∀ {F : Finset (Finset (Fin (n + 2)))} {T : Finset (Fin (n + 2))},
      ∀ s ∈ facesOf F T, ∀ t ⊆ s, 2 ≤ t.card → t ∈ facesOf F T := fun s hs t ht h2 =>
    mem_facesOf_of_subset hs ht h2
  have hFimg : (F₀.image (Finset.image Fin.val)).image (Finset.image (Equiv.swap a (a + 1))) =
      (F₀.image (Finset.image (Equiv.swap i j))).image (Finset.image Fin.val) := by
    rw [Finset.image_image, Finset.image_image]
    exact Finset.image_congr fun t _ => hcomm t
  rw [hFimg, hcomm S₀, facesOf_image, facesOf_image, complexSum_image h S R Fin.val_strictMono,
    key F₀ S₀ _ hF₀ _ fun _ => l, complexSum_image h S R'' Fin.val_strictMono,
    ← complexSum_map h S _ R' hle hD (fun _ => l) (f₁ ∘ Finset.image Fin.val)]
  refine (complexSum_congr_sign h S _ (fun s _ _ => (hσ s).symm) _).trans
    (complexSum_congr_choice h S _ hD (fun e _ _ => (hext e).1.symm)
      (fun x y z _ _ _ A _ X _ Y _ => ?_) _)
  exact congrFun (congrFun (congrFun (hext {x, y, z}).2.symm A) X) Y

end DouglasReutter.Locality
