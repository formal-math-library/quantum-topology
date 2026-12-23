import Canon.Lemmas.DerivedGeometry.QuasiSmooth.IndecomposableKernel
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.PartialMaps
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.PathForms

/-!
# Homotopic maps agree on decomposable cycles

Let two graded maps out of a semifree algebra `B` into `S` commute with the differentials up to
degree `n`, agree after composing with `π : S → T`, and let the kernel of `π` be acyclic below
degree `n`. There is then a homotopy over `T` between them on the generators of degree less than
`n`, and at the generators of degree `n` its defect is a multiple of `dt`. As products of two
such multiples vanish, the two maps agree, up to a boundary in the kernel, on the cycles of degree
`n` that die among the indecomposables.

* `DerivedGeometry.exists_homotopy`: the homotopy;
* `DerivedGeometry.sub_eq_boundary_of_mem_indecomposableKernel`: the conclusion.
-/

universe u

open CategoryTheory

namespace DerivedGeometry

open PathForms

variable {k : Type u} [CommRing k] [Algebra ℚ k] {B S T : CommDGAlgCat.{u} k}
  (G : FreeGenerators B) (π : S ⟶ T)

/-- The elements `x τ`. -/
noncomputable def tauMultiples (S : CommDGAlgCat.{u} k) : Submodule k (obj S).obj.carrier :=
  LinearMap.range (LinearMap.mulRight k (tau S))

variable {π}

omit [Algebra ℚ k] in
theorem mul_tau_mem (x : (obj S).obj.carrier) : x * tau S ∈ tauMultiples S :=
  LinearMap.mem_range_self (LinearMap.mulRight k (tau S)) x

omit [Algebra ℚ k] in
/-- Multiples of `τ` absorb products on the left. -/
theorem mul_mem_tauMultiples (x : (obj S).obj.carrier) {y : (obj S).obj.carrier}
    (hy : y ∈ tauMultiples S) : x * y ∈ tauMultiples S := by
  obtain ⟨q, rfl⟩ := hy
  exact ⟨x * q, by simp [mul_assoc]⟩

omit [Algebra ℚ k] in
/-- Multiples of `τ` absorb products on the right. -/
theorem tau_mul_mem_tauMultiples {x : (obj S).obj.carrier} (hx : x ∈ tauMultiples S)
    (y : (obj S).obj.carrier) : x * y ∈ tauMultiples S := by
  obtain ⟨q, rfl⟩ := hx
  induction y using DirectSum.Decomposition.inductionOn (obj S).obj.deg with
  | zero => simp
  | add a b ha hb => rw [mul_add]; exact add_mem ha hb
  | @homogeneous i a =>
    rw [LinearMap.mulRight_apply, mul_assoc, (obj S).property tau_mem a.2, mul_smul_comm,
      ← mul_assoc]
    exact zsmul_mem (mul_tau_mem _) _

omit [Algebra ℚ k] in
/-- Two multiples of `τ` multiply to zero. -/
theorem tauMultiples_mul_eq_zero {x y : (obj S).obj.carrier} (hx : x ∈ tauMultiples S)
    (hy : y ∈ tauMultiples S) : x * y = 0 := by
  obtain ⟨q, rfl⟩ := hy
  obtain ⟨p, hp⟩ := tau_mul_mem_tauMultiples hx q
  rw [LinearMap.mulRight_apply, ← mul_assoc, ← hp, LinearMap.mulRight_apply, mul_assoc,
    tau_mul_tau, mul_zero]

variable {n : ℕ} {u v : G.Index → S.obj.carrier}
  (hu : ∀ i, u i ∈ S.obj.deg (G.degree i : ℤ)) (hv : ∀ i, v i ∈ S.obj.deg (G.degree i : ℤ))
  (hud : ∀ i, G.degree i ≤ n → G.defect u (G.gen i) = 0)
  (hvd : ∀ i, G.degree i ≤ n → G.defect v (G.gen i) = 0)
  (huv : ∀ i, π.hom.toAlgHom (v i) = π.hom.toAlgHom (u i))
  (hK : ∀ m : ℕ, m < n → ∀ a ∈ S.obj.deg (m : ℤ), π.hom.toAlgHom a = 0 → S.obj.d a = 0 →
    ∃ c ∈ S.obj.deg ((m : ℤ) + 1), π.hom.toAlgHom c = 0 ∧ S.obj.d c = a)

include hu hv hud hvd huv hK

/-- **Homotopies in low degrees.** There is a graded map to paths from `u` to `v`, constant after
`π`, whose defect vanishes on the generators of degree less than `n` and is a multiple of `τ` on
those of degree `n`. -/
theorem exists_homotopy : ∃ y : G.Index → (obj S).obj.carrier,
    (∀ i, y i ∈ (obj S).obj.deg (G.degree i : ℤ) ∧ (eval S 0).hom.toAlgHom (y i) = u i ∧
      (eval S 1).hom.toAlgHom (y i) = v i ∧
      (map π).hom.toAlgHom (y i) = (const T).hom.toAlgHom (π.hom.toAlgHom (u i))) ∧
    ∀ i, G.degree i ≤ n → G.defect y (G.gen i) ∈ tauMultiples S ∧
      (G.degree i < n → G.defect y (G.gen i) = 0) := by
  let allowed : G.Index → Set (obj S).obj.carrier := fun i =>
    {x | x ∈ (obj S).obj.deg (G.degree i : ℤ) ∧ (eval S 0).hom.toAlgHom x = u i ∧
      (eval S 1).hom.toAlgHom x = v i ∧
      (map π).hom.toAlgHom x = (const T).hom.toAlgHom (π.hom.toAlgHom (u i))}
  let good : G.Index → Set (obj S).obj.carrier := fun i =>
    {x | x ∈ tauMultiples S ∧ (G.degree i < n → x = 0)}
  obtain ⟨y, hy, hgood⟩ := G.exists_values (S := obj S) (n + 1) allowed good (fun i x hx => hx.1)
    (fun i => ⟨(const S).hom.toAlgHom (u i) + (const S).hom.toAlgHom (v i - u i) * coord S,
      add_mem ((const S).hom.map_mem (hu i)) (by
        simpa using SetLike.mul_mem_graded ((const S).hom.map_mem (sub_mem (hv i) (hu i)))
          coord_mem),
      by rw [map_add, map_mul, eval_const, eval_coord]; simp,
      by rw [map_add, map_mul, eval_const, eval_const, eval_coord]; simp,
      by rw [map_add, map_mul, PathForms.map_const, PathForms.map_const, map_sub, huv, sub_self,
        map_zero, zero_mul,
        add_zero]⟩)
    (fun y hy i hi hgood => by
      have hdeg : ∀ l, y l ∈ (obj S).obj.deg (G.degree l : ℤ) := fun l => (hy l).1
      have hi' : G.degree i ≤ n := by omega
      have hzero : ∀ l, G.degree l < G.degree i → G.defect y (G.gen l) = 0 :=
        fun l hl => (hgood l hl).2 (by omega)
      have hdg : B.obj.d (G.gen i) ∈ B.obj.deg ((G.degree i : ℤ) - 1) :=
        B.obj.d_mem (G.gen_mem i)
      let z := G.extend y (B.obj.d (G.gen i)) - (obj S).obj.d (y i)
      have hev : ∀ w : Fin 2, (eval S w).hom.toAlgHom z = 0 := by
        intro w
        fin_cases w
        · have h := hud i hi'
          rw [G.defect_gen hu] at h
          simp only [Fin.zero_eta, z, map_sub, G.map_extend hdeg, (eval S 0).hom.map_d]
          rw [show (fun l => (eval S 0).hom.toAlgHom (y l)) = u from funext fun l => (hy l).2.1,
            (hy i).2.1]
          exact sub_eq_zero.2 (sub_eq_zero.1 h).symm
        · have h := hvd i hi'
          rw [G.defect_gen hv] at h
          simp only [Fin.mk_one, z, map_sub, G.map_extend hdeg, (eval S 1).hom.map_d]
          rw [show (fun l => (eval S 1).hom.toAlgHom (y l)) = v from funext fun l => (hy l).2.2.1,
            (hy i).2.2.1]
          exact sub_eq_zero.2 (sub_eq_zero.1 h).symm
      have hπz : (map π).hom.toAlgHom z = 0 := by
        have h := hud i hi'
        rw [G.defect_gen hu] at h
        simp only [z, map_sub, G.map_extend hdeg, (map π).hom.map_d, (hy i).2.2.2]
        rw [show (fun l => (map π).hom.toAlgHom (y l)) =
              fun l => (const T).hom.toAlgHom (π.hom.toAlgHom (u l)) from
            funext fun l => (hy l).2.2.2,
          ← G.map_extend (fun l => π.hom.map_mem (hu l)) (const T), ← G.map_extend hu π,
          ← (const T).hom.map_d, ← π.hom.map_d, ← sub_eq_zero.1 h, sub_self]
      have hdz : (obj S).obj.d z = 0 := by
        rw [map_sub, (obj S).obj.d_d, sub_zero,
          G.d_extend hdeg (fun l hl => hzero l (by omega)) hdg, B.obj.d_d, map_zero]
      obtain ⟨m, hm, hπm, hevm, a, ha, hπa, hda, hz⟩ := exists_boundary_add_tau π
        (sub_mem (G.extend_mem_deg hdeg hdg) ((obj S).obj.d_mem (hdeg i))) hπz hev hdz
      -- change the value at the generator so that the defect is `-(a τ)`
      have hallowed : ∀ e ∈ (obj S).obj.deg (G.degree i : ℤ), (map π).hom.toAlgHom e = 0 →
          (∀ w, (eval S w).hom.toAlgHom e = 0) → y i + e ∈ allowed i := fun e he hπe heve =>
        ⟨add_mem (hdeg i) he, by rw [map_add, (hy i).2.1, heve, add_zero],
          by rw [map_add, (hy i).2.2.1, heve, add_zero],
          by rw [map_add, (hy i).2.2.2, hπe, add_zero]⟩
      rcases Nat.lt_or_ge (G.degree i) n with hlt | hge
      · obtain ⟨c, hc, hπc, hdc⟩ := hK _ hlt a ha hπa hda
        have hcτ : (const S).hom.toAlgHom c * tau S ∈ (obj S).obj.deg (G.degree i : ℤ) := by
          simpa using SetLike.mul_mem_graded ((const S).hom.map_mem hc) tau_mem
        refine ⟨y i + (m + (const S).hom.toAlgHom c * tau S),
          hallowed _ (add_mem hm hcτ)
            (by rw [map_add, hπm, map_mul, PathForms.map_const, hπc, map_zero, zero_mul, add_zero])
            (fun w => by rw [map_add, hevm, map_mul, eval_tau, mul_zero, add_zero]), ?_⟩
        have e : (obj S).obj.d (y i + (m + (const S).hom.toAlgHom c * tau S)) =
            G.extend y (B.obj.d (G.gen i)) := by
          rw [map_add, map_add, (obj S).obj.d_mul _ ((const S).hom.map_mem hc), d_tau, mul_zero,
            smul_zero, add_zero, ← (const S).hom.map_d, hdc, ← hz, add_sub_cancel]
        rw [e, sub_self]
        exact ⟨zero_mem _, fun _ => rfl⟩
      · refine ⟨y i + m, hallowed m hm hπm hevm, ?_, fun h => absurd h (by omega)⟩
        have e : (obj S).obj.d (y i + m) - G.extend y (B.obj.d (G.gen i)) =
            -((const S).hom.toAlgHom a * tau S) := by
          rw [map_add, show (obj S).obj.d m = z - (const S).hom.toAlgHom a * tau S from
            eq_sub_of_add_eq hz.symm]
          simp only [z]
          abel
        rw [e]
        exact neg_mem (mul_tau_mem _))
  exact ⟨y, hy, fun i hi => hgood i (by omega)⟩

/-- **Homotopic maps agree on decomposable cycles.** -/
theorem sub_eq_boundary_of_mem_indecomposableKernel (hn : 1 ≤ n) {z : B.obj.carrier}
    (hz : z ∈ indecomposableKernel B (n : ℤ)) (hdz : B.obj.d z = 0) :
    ∃ w ∈ S.obj.deg ((n : ℤ) + 1), π.hom.toAlgHom w = 0 ∧
      G.extend v z - G.extend u z = S.obj.d w := by
  obtain ⟨y, hy, hdef⟩ := exists_homotopy G hu hv hud hvd huv hK
  have hdeg : ∀ l, y l ∈ (obj S).obj.deg (G.degree l : ℤ) := fun l => (hy l).1
  have hlow : ∀ {i : ℤ}, i < n → ∀ {r : B.obj.carrier}, r ∈ B.obj.deg i → G.defect y r = 0 :=
    fun {i} hi {r} hr => G.defect_eq_zero hdeg
      (fun l hl => (hdef l (by omega)).2 (by omega)) hr
  have htop : ∀ {r : B.obj.carrier}, r ∈ B.obj.deg (n : ℤ) → G.defect y r ∈ tauMultiples S := by
    intro r hr
    refine G.deg_induction (C := fun r => G.defect y r ∈ tauMultiples S) ?_ ?_ ?_ ?_ ?_ hr
    · simp [FreeGenerators.defect_apply, G.extend_one, DGAlgCat.d_unit]
    · simp
    · exact fun r r' h h' => by rw [map_add]; exact add_mem h h'
    · exact fun c r h => by rw [map_smul]; exact Submodule.smul_mem _ c h
    · intro l hl r h
      rw [G.defect_mul hdeg (G.gen_mem l)]
      exact add_mem (tau_mul_mem_tauMultiples (hdef l (by omega)).1 _)
        (zsmul_mem (mul_mem_tauMultiples _ h) _)
  have hmap : ∀ r : B.obj.carrier, (map π).hom.toAlgHom (G.extend y r) =
      (const T).hom.toAlgHom (π.hom.toAlgHom (G.extend u r)) := fun r => by
    rw [G.map_extend hdeg, G.map_extend hu, G.map_extend (fun l => π.hom.map_mem (hu l))]
    exact congrArg (fun t => G.extend t r) (funext fun l => (hy l).2.2.2)
  have heval₀ : ∀ r, (eval S 0).hom.toAlgHom (G.extend y r) = G.extend u r := fun r => by
    rw [G.map_extend hdeg]
    exact congrArg (fun t => G.extend t r) (funext fun l => (hy l).2.1)
  have heval₁ : ∀ r, (eval S 1).hom.toAlgHom (G.extend y r) = G.extend v r := fun r => by
    rw [G.map_extend hdeg]
    exact congrArg (fun t => G.extend t r) (funext fun l => (hy l).2.2.1)
  have hu' : ∀ {i : ℤ}, i ≤ n → ∀ {r : B.obj.carrier}, r ∈ B.obj.deg i →
      S.obj.d (G.extend u r) = G.extend u (B.obj.d r) :=
    fun {i} hi {r} hr => G.d_extend hu (fun l hl => hud l (by omega)) hr
  have hv' : ∀ {i : ℤ}, i ≤ n → ∀ {r : B.obj.carrier}, r ∈ B.obj.deg i →
      S.obj.d (G.extend v r) = G.extend v (B.obj.d r) :=
    fun {i} hi {r} hr => G.d_extend hv (fun l hl => hvd l (by omega)) hr
  -- the elements of degree `n` whose defect bounds over `π`, relative to the endpoints
  let M : Submodule k B.obj.carrier :=
    { carrier := {r | ∃ μ ∈ (obj S).obj.deg (n : ℤ), (map π).hom.toAlgHom μ = 0 ∧
        (∀ w, (eval S w).hom.toAlgHom μ = 0) ∧ G.defect y r = (obj S).obj.d μ}
      add_mem' := fun {r r'} ⟨μ, h₁, h₂, h₃, h₄⟩ ⟨μ', h₁', h₂', h₃', h₄'⟩ =>
        ⟨μ + μ', add_mem h₁ h₁', by rw [map_add, h₂, h₂', add_zero],
          fun w => by rw [map_add, h₃, h₃', add_zero], by rw [map_add, map_add, h₄, h₄']⟩
      zero_mem' := ⟨0, zero_mem _, map_zero _, fun _ => map_zero _, by simp⟩
      smul_mem' := fun c r ⟨μ, h₁, h₂, h₃, h₄⟩ =>
        ⟨c • μ, Submodule.smul_mem _ c h₁, by rw [map_smul, h₂, smul_zero],
          fun w => by rw [map_smul, h₃, smul_zero], by rw [map_smul, map_smul, h₄]⟩ }
  have hM : indecomposableKernel B (n : ℤ) ≤ M := by
    refine indecomposableKernel_le (fun c hc b hb => ?_) fun i j a b hi hj hij ha hb =>
      ⟨0, zero_mem _, map_zero _, fun _ => map_zero _, ?_⟩
    · have hdc : B.obj.d c ∈ B.obj.deg 0 := by simpa using B.obj.d_mem hc
      have he : G.defect y c * G.defect y b = 0 := by
        rcases (show 1 < n ∨ n = 1 by omega) with h | rfl
        · rw [hlow (by omega) hc, zero_mul]
        · exact tauMultiples_mul_eq_zero (htop (by exact_mod_cast hc)) (htop hb)
      have hde : (obj S).obj.d (G.defect y b) = 0 := by
        rw [G.d_defect, hlow (by omega) (B.obj.d_mem hb), neg_zero]
      refine ⟨G.extend y c * G.defect y b, ?_, ?_, fun w => ?_, ?_⟩
      · simpa using SetLike.mul_mem_graded (G.extend_mem_deg hdeg hc) (G.defect_mem hdeg hb)
      · simp only [map_mul, FreeGenerators.defect_apply, map_sub, (map π).hom.map_d, hmap]
        rw [← (const T).hom.map_d, ← π.hom.map_d, hu' le_rfl hb, sub_self, mul_zero]
      · rw [map_mul, FreeGenerators.defect_apply, map_sub, (eval S w).hom.map_d]
        fin_cases w
        · simp only [Fin.zero_eta, heval₀]
          rw [hu' le_rfl hb, sub_self, mul_zero]
        · simp only [Fin.mk_one, heval₁]
          rw [hv' le_rfl hb, sub_self, mul_zero]
      · rw [(obj S).obj.d_mul _ (G.extend_mem_deg hdeg hc), hde, mul_zero, smul_zero, add_zero,
          show (obj S).obj.d (G.extend y c) = G.defect y c + G.extend y (B.obj.d c) from
            (sub_add_cancel _ _).symm, add_mul, he, zero_add,
          G.defect_mul hdeg hdc, hlow (by omega) hdc, zero_mul, zero_add, Int.negOnePow_zero,
          Units.val_one, one_smul]
    · rw [G.defect_mul hdeg ha, hlow (by omega) ha, hlow (by omega) hb, zero_mul, mul_zero,
        smul_zero, add_zero, map_zero]
  obtain ⟨μ, hμ, hπμ, hevμ, hdμ⟩ := hM hz
  have hzdeg := indecomposableKernel_le_deg _ hz
  rw [FreeGenerators.defect_apply, hdz, map_zero, sub_zero] at hdμ
  have hu₀ : S.obj.d (G.extend u z) = 0 := by rw [hu' le_rfl hzdeg, hdz, map_zero]
  obtain ⟨p, hp, hπp, -, hdp⟩ := exists_primitive_of_start π
    (x := G.extend y z - μ - (const S).hom.toAlgHom (G.extend u z))
    (sub_mem (sub_mem (G.extend_mem_deg hdeg hzdeg) hμ)
      ((const S).hom.map_mem (G.extend_mem_deg hu hzdeg)))
    (by rw [map_sub, map_sub, hmap, hπμ, PathForms.map_const, sub_zero, sub_self])
    (by rw [map_sub, map_sub, heval₀, hevμ, eval_const, sub_zero, sub_self])
    (by rw [map_sub, map_sub, ← hdμ, sub_self, ← (const S).hom.map_d, hu₀, map_zero, sub_zero])
  refine ⟨(eval S 1).hom.toAlgHom p, (eval S 1).hom.map_mem hp, ?_, ?_⟩
  · rw [← eval_map, hπp, map_zero]
  · rw [← (eval S 1).hom.map_d, hdp, map_sub, map_sub, heval₁, hevμ, eval_const, sub_zero]

end DerivedGeometry
