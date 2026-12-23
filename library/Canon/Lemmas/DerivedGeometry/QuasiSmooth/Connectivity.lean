import Canon.Lemmas.DerivedGeometry.QuasiSmooth.DegreeOne
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.FibreProduct

/-!
# Connectivity from the linear complexes

A map `φ : B → A` of semifree commutative dg algebras over a `ℚ`-algebra that is bijective on
`H₀` and whose fibre of linear complexes over `H₀` is acyclic is a quasi-isomorphism.

The proof takes the mapping path algebra `B ×_A (A ⊗ Ω(Δ¹))`, which maps onto `A` by the end
point, and shows by induction on the degree that the kernel is acyclic: up to boundaries a cycle
of the kernel is given by a pair `(b, a)` with `φ b = d a`; one may take both among the elements
that die among the indecomposables, and then a homotopy of graded maps bounds it.

* `DerivedGeometry.HasAcyclicLinearFibre`: the hypothesis;
* `DerivedGeometry.HasAcyclicLinearFibre.exists_primitive`: injectivity on homology;
* `DerivedGeometry.HasAcyclicLinearFibre.exists_cycle_lift`: surjectivity on homology.
-/

universe u

open CategoryTheory CommDGAlgCat

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {A B : CommDGAlgCat.{u} k}

/-- The map is bijective on `H₀`, and the fibre of the map of linear complexes over `H₀` is
acyclic; in degree one the boundary of the witness is also flat. -/
structure HasAcyclicLinearFibre (φ : B ⟶ A) (GB : FreeGenerators B) : Prop where
  injective_zero : ∀ b ∈ B.obj.deg 0, φ.hom.toAlgHom b ∈ boundaryZero A → b ∈ boundaryZero B
  surjective_zero : ∀ a ∈ A.obj.deg 0, ∃ b ∈ B.obj.deg 0, a - φ.hom.toAlgHom b ∈ boundaryZero A
  linear_one : ∀ a ∈ A.obj.deg 1, A.obj.d a = 0 → ∃ b ∈ B.obj.deg 1, ∃ c ∈ A.obj.deg 2,
    a - φ.hom.toAlgHom b - A.obj.d c ∈ indecomposableKernel A 1 ∧
      IsFlatBoundary GB (B.obj.d b)
  linear : ∀ n : ℕ, 1 ≤ n → ∀ b ∈ B.obj.deg (n : ℤ), B.obj.d b = 0 →
    ∀ a ∈ A.obj.deg ((n : ℤ) + 1), φ.hom.toAlgHom b = A.obj.d a →
      ∃ b₁ ∈ B.obj.deg ((n : ℤ) + 1), ∃ c ∈ A.obj.deg ((n : ℤ) + 2),
        b - B.obj.d b₁ ∈ indecomposableKernel B (n : ℤ) ∧
          a - φ.hom.toAlgHom b₁ - A.obj.d c ∈ indecomposableKernel A ((n : ℤ) + 1)

namespace Connectivity

open PathForms

variable (φ : B ⟶ A)

/-- The mapping path algebra. -/
noncomputable abbrev mappingPath : CommDGAlgCat.{u} k :=
  fibreProduct φ (eval A 0)

/-- The end point of a path. -/
noncomputable abbrev endpoint : mappingPath φ ⟶ A :=
  fibreSnd φ (eval A 0) ≫ eval A 1

/-- The constant paths at the image. -/
noncomputable def inclusion : B ⟶ mappingPath φ :=
  fibreLift (𝟙 B) (φ ≫ PathForms.const A)
    (ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext
      (AlgHom.ext fun b => (eval_const 0 (φ.hom.toAlgHom b)).symm)))

theorem endpoint_apply (x : (mappingPath φ).obj.carrier) :
    (endpoint φ).hom.toAlgHom x =
      (eval A 1).hom.toAlgHom ((fibreSnd φ (eval A 0)).hom.toAlgHom x) := rfl

theorem endpoint_inclusion (b : B.obj.carrier) :
    (endpoint φ).hom.toAlgHom ((inclusion φ).hom.toAlgHom b) = φ.hom.toAlgHom b := by
  rw [endpoint_apply, inclusion, fibreSnd_lift]
  exact eval_const 1 _

/-- A path from zero in the mapping path algebra, over zero. -/
noncomputable def ofPath (p : (obj A).obj.carrier) (hp : (eval A 0).hom.toAlgHom p = 0) :
    (mappingPath φ).obj.carrier :=
  fibreMk 0 p (by rw [map_zero, hp])

theorem d_ofPath {p : (obj A).obj.carrier} (hp : (eval A 0).hom.toAlgHom p = 0) :
    (mappingPath φ).obj.d (ofPath φ p hp) =
      ofPath φ ((obj A).obj.d p) (by rw [(eval A 0).hom.map_d, hp, map_zero]) := by
  refine fibre_ext ?_ ?_
  · rw [(fibreFst φ (eval A 0)).hom.map_d]
    exact map_zero B.obj.d
  · rw [(fibreSnd φ (eval A 0)).hom.map_d]
    rfl

theorem ofPath_mem {m : ℤ} {p : (obj A).obj.carrier} (hp : (eval A 0).hom.toAlgHom p = 0)
    (h : p ∈ (obj A).obj.deg m) : ofPath φ p hp ∈ (mappingPath φ).obj.deg m :=
  fibreMk_mem _ (zero_mem _) h

theorem mul_coord_mem {m : ℤ} {a : A.obj.carrier} (ha : a ∈ A.obj.deg m) :
    (PathForms.const A).hom.toAlgHom a * coord A ∈ (obj A).obj.deg m := by
  simpa using SetLike.mul_mem_graded ((PathForms.const A).hom.map_mem ha) coord_mem

theorem eval_mul_coord (a : A.obj.carrier) :
    (eval A 0).hom.toAlgHom ((PathForms.const A).hom.toAlgHom a * coord A) = 0 := by
  rw [map_mul, eval_coord, if_neg (by decide), mul_zero]

/-- The element `(b, φ b - d (a t))`. -/
noncomputable def pair (b : B.obj.carrier) (a : A.obj.carrier) : (mappingPath φ).obj.carrier :=
  (inclusion φ).hom.toAlgHom b - (mappingPath φ).obj.d (ofPath φ _ (eval_mul_coord a))

theorem pair_add (b b' : B.obj.carrier) (a a' : A.obj.carrier) :
    pair φ (b + b') (a + a') = pair φ b a + pair φ b' a' := by
  have e : ofPath φ _ (eval_mul_coord (a + a')) =
      ofPath φ _ (eval_mul_coord a) + ofPath φ _ (eval_mul_coord a') := by
    refine fibre_ext ?_ ?_
    · refine Eq.trans ?_ (map_add _ _ _).symm
      exact (add_zero (0 : B.obj.carrier)).symm
    · refine Eq.trans ?_ (map_add _ _ _).symm
      show (PathForms.const A).hom.toAlgHom (a + a') * coord A =
        (PathForms.const A).hom.toAlgHom a * coord A + (PathForms.const A).hom.toAlgHom a' * coord A
      rw [map_add, add_mul]
  rw [pair, pair, pair, e, map_add, map_add]
  abel

theorem endpoint_pair (b : B.obj.carrier) (a : A.obj.carrier) :
    (endpoint φ).hom.toAlgHom (pair φ b a) = φ.hom.toAlgHom b - A.obj.d a := by
  rw [pair, map_sub, endpoint_inclusion, (endpoint φ).hom.map_d, endpoint_apply, ofPath,
    fibreSnd_mk, map_mul, eval_const, eval_coord, if_pos rfl, mul_one]

theorem pair_mem {m : ℤ} {b : B.obj.carrier} (hb : b ∈ B.obj.deg m) {a : A.obj.carrier}
    (ha : a ∈ A.obj.deg (m + 1)) : pair φ b a ∈ (mappingPath φ).obj.deg m := by
  refine sub_mem ((inclusion φ).hom.map_mem hb) ?_
  simpa using (mappingPath φ).obj.d_mem (ofPath_mem φ _ (mul_coord_mem ha))

/-- `pair` of a boundary bounds in the kernel of the end point. -/
theorem exists_primitive_pair_boundary {m : ℤ} {b₁ : B.obj.carrier} {c : A.obj.carrier}
    (hb₁ : b₁ ∈ B.obj.deg m) (hc : c ∈ A.obj.deg (m + 1)) :
    ∃ w ∈ (mappingPath φ).obj.deg m, (endpoint φ).hom.toAlgHom w = 0 ∧
      (mappingPath φ).obj.d w =
        pair φ (B.obj.d b₁) (φ.hom.toAlgHom b₁ + A.obj.d c) := by
  let p : (obj A).obj.carrier := (PathForms.const A).hom.toAlgHom (φ.hom.toAlgHom b₁) * coord A
  let q : (obj A).obj.carrier := (PathForms.const A).hom.toAlgHom c * tau A
  have hp : (eval A 0).hom.toAlgHom p = 0 := eval_mul_coord _
  have hq : ∀ v, (eval A v).hom.toAlgHom q = 0 := fun v => by
    rw [map_mul, eval_tau, mul_zero]
  have hqm : q ∈ (obj A).obj.deg m := by
    simpa using SetLike.mul_mem_graded ((PathForms.const A).hom.map_mem hc) tau_mem
  refine ⟨(inclusion φ).hom.toAlgHom b₁ - ofPath φ p hp +
      (((m + 1).negOnePow : ℤ)) • ofPath φ q (hq 0),
    add_mem (sub_mem ((inclusion φ).hom.map_mem hb₁)
      (ofPath_mem φ hp (mul_coord_mem (φ.hom.map_mem hb₁))))
      (zsmul_mem (ofPath_mem φ (hq 0) hqm) _), ?_, ?_⟩
  · rw [map_add, map_sub, map_zsmul, endpoint_inclusion, endpoint_apply, endpoint_apply, ofPath,
      ofPath, fibreSnd_mk, fibreSnd_mk, hq 1, smul_zero, add_zero, map_mul, eval_const, eval_coord,
      if_pos rfl, mul_one, sub_self]
  · rw [map_add, map_sub, map_zsmul, ← (inclusion φ).hom.map_d, pair]
    refine fibre_ext ?_ ?_
    · simp only [map_add, map_sub, map_zsmul, (fibreFst φ (eval A 0)).hom.map_d]
      simp [ofPath, fibreFst_mk]
    · simp only [map_add, map_sub, map_zsmul, (fibreSnd φ (eval A 0)).hom.map_d, ofPath,
        fibreSnd_mk]
      have e : (obj A).obj.d ((PathForms.const A).hom.toAlgHom (A.obj.d c) * coord A) =
          -(((m + 1).negOnePow : ℤ) • (obj A).obj.d q) := by
        have h := (obj A).obj.d_mul (coord A) ((PathForms.const A).hom.map_mem hc)
        rw [d_coord, ← (PathForms.const A).hom.map_d] at h
        have h' := congrArg (obj A).obj.d h
        rw [(obj A).obj.d_d, map_add, map_zsmul] at h'
        exact eq_neg_of_add_eq_zero_left h'.symm
      simp only [p, map_add, add_mul, e]
      abel

variable [Algebra ℚ k]

/-- Up to a boundary in the kernel, a cycle of the kernel of the end point is a pair. -/
theorem exists_pair_add_boundary {m : ℤ} {z : (mappingPath φ).obj.carrier}
    (hz : z ∈ (mappingPath φ).obj.deg m) (hπz : (endpoint φ).hom.toAlgHom z = 0)
    (hdz : (mappingPath φ).obj.d z = 0) :
    ∃ b ∈ B.obj.deg m, B.obj.d b = 0 ∧ ∃ a ∈ A.obj.deg (m + 1), φ.hom.toAlgHom b = A.obj.d a ∧
      ∃ w ∈ (mappingPath φ).obj.deg (m + 1), (endpoint φ).hom.toAlgHom w = 0 ∧
        z = pair φ b a + (mappingPath φ).obj.d w := by
  obtain ⟨b, hbz⟩ : ∃ b, (fibreFst φ (eval A 0)).hom.toAlgHom z = b := ⟨_, rfl⟩
  obtain ⟨p, hpz⟩ : ∃ p, (fibreSnd φ (eval A 0)).hom.toAlgHom z = p := ⟨_, rfl⟩
  have hb : b ∈ B.obj.deg m := hbz ▸ (fibreFst φ (eval A 0)).hom.map_mem hz
  have hp : p ∈ (obj A).obj.deg m := hpz ▸ (fibreSnd φ (eval A 0)).hom.map_mem hz
  have hdb : B.obj.d b = 0 := by
    rw [← hbz, ← (fibreFst φ (eval A 0)).hom.map_d, hdz, map_zero]
  have hdp : (obj A).obj.d p = 0 := by
    rw [← hpz, ← (fibreSnd φ (eval A 0)).hom.map_d, hdz, map_zero]
  have hφb : φ.hom.toAlgHom b = (eval A 0).hom.toAlgHom p := by
    rw [← hbz, ← hpz]
    exact z.2
  have hp₁ : (eval A 1).hom.toAlgHom p = 0 := by rw [← hpz, ← endpoint_apply, hπz]
  obtain ⟨y, hy, hy₀, hdy⟩ := exists_primitive_of_eval_zero
    (x := p - (PathForms.const A).hom.toAlgHom (φ.hom.toAlgHom b))
    (sub_mem hp ((PathForms.const A).hom.map_mem (φ.hom.map_mem hb)))
    (by rw [map_sub, eval_const, hφb, sub_self])
    (by rw [map_sub, hdp, ← (PathForms.const A).hom.map_d, ← φ.hom.map_d, hdb, map_zero, map_zero,
      sub_zero])
  let a := -(eval A 1).hom.toAlgHom y
  have ha : a ∈ A.obj.deg (m + 1) := neg_mem ((eval A 1).hom.map_mem hy)
  have hda : φ.hom.toAlgHom b = A.obj.d a := by
    rw [map_neg, ← (eval A 1).hom.map_d, hdy, map_sub, eval_const, hp₁, zero_sub, neg_neg]
  let r := y + (PathForms.const A).hom.toAlgHom a * coord A
  have hr₀ : (eval A 0).hom.toAlgHom r = 0 := by rw [map_add, hy₀, eval_mul_coord, add_zero]
  refine ⟨b, hb, hdb, a, ha, hda, ofPath φ r hr₀,
    ofPath_mem φ hr₀ (add_mem hy (mul_coord_mem ha)), ?_, ?_⟩
  · rw [endpoint_apply, ofPath, fibreSnd_mk, map_add, map_mul, eval_const, eval_coord, if_pos rfl,
      mul_one, add_neg_cancel]
  · refine fibre_ext ?_ ?_
    · simp only [map_add, pair, map_sub, (fibreFst φ (eval A 0)).hom.map_d, hbz]
      simp [ofPath, fibreFst_mk, inclusion, fibreFst_lift]
      rfl
    · simp only [map_add, pair, map_sub, (fibreSnd φ (eval A 0)).hom.map_d, hpz, ofPath,
        fibreSnd_mk, r, hdy, inclusion, fibreSnd_lift]
      show p = (PathForms.const A).hom.toAlgHom (φ.hom.toAlgHom b) - _ +
        (p - (PathForms.const A).hom.toAlgHom (φ.hom.toAlgHom b) + _)
      abel

variable {φ} {GB : FreeGenerators B}

/-- The kernel of the end point is acyclic in degree `-1`. -/
theorem exists_primitive_neg_one (h : HasAcyclicLinearFibre φ GB)
    {z : (mappingPath φ).obj.carrier} (hz : z ∈ (mappingPath φ).obj.deg (-1))
    (hπz : (endpoint φ).hom.toAlgHom z = 0) (hdz : (mappingPath φ).obj.d z = 0) :
    ∃ w ∈ (mappingPath φ).obj.deg 0, (endpoint φ).hom.toAlgHom w = 0 ∧
      (mappingPath φ).obj.d w = z := by
  obtain ⟨b, hb, -, a, ha, -, w, hw, hπw, rfl⟩ := exists_pair_add_boundary φ hz hπz hdz
  obtain rfl : b = 0 := GB.eq_zero_of_neg (by omega) hb
  obtain ⟨b', hb', c, hc, hac⟩ := h.surjective_zero a (by simpa using ha)
  obtain ⟨w', hw', hπw', hdw'⟩ := exists_primitive_pair_boundary φ hb' (m := 0) (c := c)
    (by simpa using hc)
  have hdb' : B.obj.d b' = 0 := GB.eq_zero_of_neg (by omega : (0 : ℤ) - 1 < 0) (B.obj.d_mem hb')
  rw [hdb', hac, add_sub_cancel] at hdw'
  exact ⟨w' + w, add_mem hw' (by simpa using hw), by rw [map_add, hπw', hπw, add_zero],
    by rw [map_add, hdw']⟩

/-- **The kernel of the end point is acyclic.** -/
theorem exists_primitive_endpoint (GA : FreeGenerators A) (h : HasAcyclicLinearFibre φ GB) :
    ∀ (n : ℕ) (z : (mappingPath φ).obj.carrier), z ∈ (mappingPath φ).obj.deg (n : ℤ) →
      (endpoint φ).hom.toAlgHom z = 0 → (mappingPath φ).obj.d z = 0 →
        ∃ w ∈ (mappingPath φ).obj.deg ((n : ℤ) + 1), (endpoint φ).hom.toAlgHom w = 0 ∧
          (mappingPath φ).obj.d w = z := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro z hz hπz hdz
  obtain ⟨b, hb, hdb, a, ha, hba, w₀, hw₀, hπw₀, rfl⟩ := exists_pair_add_boundary φ hz hπz hdz
  suffices ∃ w ∈ (mappingPath φ).obj.deg ((n : ℤ) + 1), (endpoint φ).hom.toAlgHom w = 0 ∧
      (mappingPath φ).obj.d w = pair φ b a by
    obtain ⟨w, hw, hπw, hdw⟩ := this
    exact ⟨w + w₀, add_mem hw hw₀, by rw [map_add, hπw, hπw₀, add_zero], by rw [map_add, hdw]⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨e, he, rfl⟩ := h.injective_zero b (by simpa using hb)
      ⟨a, by simpa using ha, hba.symm⟩
    obtain ⟨b', hb', hdb', c, hc, hac⟩ := exists_cycle_lift_degree_one φ GA GB h.injective_zero
      h.surjective_zero h.linear_one (a := a - φ.hom.toAlgHom e)
      (sub_mem (by simpa using ha) (φ.hom.map_mem he))
      (by rw [map_sub, ← hba, ← φ.hom.map_d, sub_self])
    obtain ⟨w, hw, hπw, hdw⟩ :=
      exists_primitive_pair_boundary φ (m := 1) (add_mem he hb') (c := c) (by simpa using hc)
    refine ⟨w, by simpa using hw, hπw, hdw.trans ?_⟩
    rw [map_add, hdb', add_zero, map_add, add_assoc, ← hac, add_sub_cancel]
  -- sections of the end point up to degree `n`
  obtain ⟨y, hy, hyd⟩ := GA.exists_values (S := mappingPath φ) (n + 1)
    (fun i => {x | x ∈ (mappingPath φ).obj.deg (GA.degree i : ℤ) ∧
      (endpoint φ).hom.toAlgHom x = GA.gen i})
    (fun _ => {0}) (fun _ _ hx => hx.1)
    (fun i => ⟨ofPath φ _ (eval_mul_coord (GA.gen i)),
      ofPath_mem φ _ (mul_coord_mem (GA.gen_mem i)), by
        rw [endpoint_apply, ofPath, fibreSnd_mk, map_mul, eval_const, eval_coord, if_pos rfl,
          mul_one]⟩)
    (fun y hy i hi hgood => by
      have hdeg : ∀ l, y l ∈ (mappingPath φ).obj.deg (GA.degree l : ℤ) := fun l => (hy l).1
      have hdg := A.obj.d_mem (GA.gen_mem i)
      let e := GA.extend y (A.obj.d (GA.gen i)) - (mappingPath φ).obj.d (y i)
      have hπe : (endpoint φ).hom.toAlgHom e = 0 := by
        rw [map_sub, GA.map_extend_eq hdeg (endpoint φ) (𝟙 A) (fun l => (hy l).2),
          (endpoint φ).hom.map_d, (hy i).2]
        exact sub_self _
      have hem : e ∈ (mappingPath φ).obj.deg ((GA.degree i : ℤ) - 1) :=
        sub_mem (GA.extend_mem_deg hdeg hdg) ((mappingPath φ).obj.d_mem (hdeg i))
      have hde : (mappingPath φ).obj.d e = 0 := by
        rw [map_sub, GA.d_extend hdeg (fun l hl => hgood l (by omega)) hdg, A.obj.d_d, map_zero,
          (mappingPath φ).obj.d_d, sub_zero]
      obtain ⟨v, hv, hπv, hdv⟩ : ∃ v ∈ (mappingPath φ).obj.deg (GA.degree i : ℤ),
          (endpoint φ).hom.toAlgHom v = 0 ∧ (mappingPath φ).obj.d v = e := by
        rcases Nat.eq_zero_or_pos (GA.degree i) with h0 | hpos
        · rw [h0] at hem ⊢
          exact exists_primitive_neg_one h (by simpa using hem) hπe hde
        · obtain ⟨v, hv, hπv, hdv⟩ := ih (GA.degree i - 1) (by omega) e
            (by rwa [Nat.cast_sub hpos, Nat.cast_one]) hπe hde
          exact ⟨v, by rwa [Nat.cast_sub hpos, Nat.cast_one, sub_add_cancel] at hv, hπv, hdv⟩
      refine ⟨y i + v, ⟨add_mem (hdeg i) hv, by rw [map_add, (hy i).2, hπv, add_zero]⟩, ?_⟩
      show _ = (0 : (mappingPath φ).obj.carrier)
      rw [map_add, hdv, add_sub_cancel, sub_self])
  have hdeg : ∀ l, y l ∈ (mappingPath φ).obj.deg (GA.degree l : ℤ) := fun l => (hy l).1
  have hsec : ∀ r, (endpoint φ).hom.toAlgHom (GA.extend y r) = r :=
    GA.map_extend_eq hdeg (endpoint φ) (𝟙 A) fun l => (hy l).2
  have hlow : ∀ {i : ℤ}, i ≤ n → ∀ {r : A.obj.carrier}, r ∈ A.obj.deg i →
      GA.defect y r = 0 :=
    fun {i} hi {r} hr => GA.defect_eq_zero hdeg (fun l hl => hyd l (by omega)) hr
  obtain ⟨b₁, hb₁, c, hc, hQb, hQa⟩ := h.linear n hn b hb hdb a ha hba
  obtain ⟨w₁, hw₁, hπw₁, hdw₁⟩ := exists_primitive_pair_boundary φ hb₁ (c := c)
    (by rw [add_assoc]; exact hc)
  let b' := b - B.obj.d b₁
  let a' := a - φ.hom.toAlgHom b₁ - A.obj.d c
  have hdb' : B.obj.d b' = 0 := by rw [map_sub, hdb, B.obj.d_d, sub_zero]
  have hba' : φ.hom.toAlgHom b' = A.obj.d a' := by
    rw [map_sub, map_sub, map_sub, hba, φ.hom.map_d, A.obj.d_d, sub_zero]
  -- the homotopy
  obtain ⟨w₂, hw₂, hπw₂, hdw₂⟩ := sub_eq_boundary_of_mem_indecomposableKernel GB
    (π := endpoint φ) (u := fun i => (inclusion φ).hom.toAlgHom (GB.gen i))
    (v := fun i => GA.extend y (φ.hom.toAlgHom (GB.gen i)))
    (fun i => (inclusion φ).hom.map_mem (GB.gen_mem i))
    (fun i => GA.extend_mem_deg hdeg (φ.hom.map_mem (GB.gen_mem i)))
    (fun i _ => by
      rw [FreeGenerators.defect_apply, GB.extend_eq_hom, GB.extend_eq_hom,
        (inclusion φ).hom.map_d, sub_self])
    (fun i hi => by
      rw [FreeGenerators.defect_apply, GA.extend_comp hdeg, GA.extend_comp hdeg, φ.hom.map_d,
        ← FreeGenerators.defect_apply,
        hlow (show (GB.degree i : ℤ) ≤ n by omega) (φ.hom.map_mem (GB.gen_mem i))])
    (fun i => by rw [hsec, endpoint_inclusion])
    (fun m hm x hx hπx hdx => ih m hm x hx hπx hdx) hn hQb hdb'
  rw [GA.extend_comp hdeg, GB.extend_eq_hom, hba'] at hdw₂
  -- the defect of the section at `a'` bounds in the kernel
  let M : Submodule k A.obj.carrier :=
    { carrier := {r | ∃ μ ∈ (mappingPath φ).obj.deg ((n : ℤ) + 1),
        (endpoint φ).hom.toAlgHom μ = 0 ∧ GA.defect y r = (mappingPath φ).obj.d μ}
      add_mem' := fun {r r'} ⟨μ, h₁, h₂, h₃⟩ ⟨μ', h₁', h₂', h₃'⟩ =>
        ⟨μ + μ', add_mem h₁ h₁', by rw [map_add, h₂, h₂', add_zero],
          by rw [map_add, map_add, h₃, h₃']⟩
      zero_mem' := ⟨0, zero_mem _, map_zero _, by simp⟩
      smul_mem' := fun s r ⟨μ, h₁, h₂, h₃⟩ =>
        ⟨s • μ, Submodule.smul_mem _ s h₁, by rw [map_smul, h₂, smul_zero],
          by rw [map_smul, map_smul, h₃]⟩ }
  have hM : indecomposableKernel A ((n : ℤ) + 1) ≤ M := by
    refine indecomposableKernel_le (fun e he r hr => ?_) fun i j p q hi hj hij hp hq =>
      ⟨0, zero_mem _, map_zero _, ?_⟩
    · have hde : A.obj.d e ∈ A.obj.deg 0 := by simpa using A.obj.d_mem he
      have hdr : (mappingPath φ).obj.d (GA.defect y r) = 0 := by
        rw [GA.d_defect, hlow le_rfl (by simpa using A.obj.d_mem hr), neg_zero]
      refine ⟨GA.extend y e * GA.defect y r, ?_, ?_, ?_⟩
      · have := SetLike.mul_mem_graded (GA.extend_mem_deg hdeg he) (GA.defect_mem hdeg hr)
        simpa [add_comm] using this
      · rw [map_mul, FreeGenerators.defect_apply, map_sub, (endpoint φ).hom.map_d, hsec, hsec,
          hsec, sub_self, mul_zero]
      · rw [(mappingPath φ).obj.d_mul _ (GA.extend_mem_deg hdeg he), hdr, mul_zero, smul_zero,
          add_zero, GA.d_extend hdeg (fun l hl => hyd l (by omega)) he, GA.defect_mul hdeg hde,
          hlow (by omega) hde, zero_mul, zero_add, Int.negOnePow_zero, Units.val_one, one_smul]
    · rw [GA.defect_mul hdeg hp, hlow (by omega) hp, hlow (by omega) hq, zero_mul, mul_zero,
        smul_zero, add_zero, map_zero]
  obtain ⟨μ, hμ, hπμ, hdμ⟩ := hM hQa
  rw [FreeGenerators.defect_apply] at hdμ
  have ha' : a' ∈ A.obj.deg ((n : ℤ) + 1) := indecomposableKernel_le_deg _ hQa
  let s := ofPath φ _ (eval_mul_coord a')
  refine ⟨w₁ + (GA.extend y a' - s - μ - w₂),
    add_mem hw₁ (sub_mem (sub_mem (sub_mem (GA.extend_mem_deg hdeg ha')
      (ofPath_mem φ _ (mul_coord_mem ha'))) hμ) hw₂), ?_, ?_⟩
  · rw [map_add, hπw₁, zero_add, map_sub, map_sub, map_sub, hsec, hπμ, hπw₂, endpoint_apply,
      show (fibreSnd φ (eval A 0)).hom.toAlgHom s = _ from fibreSnd_mk _ _ _, map_mul,
        eval_const, eval_coord, if_pos rfl, mul_one]
    simp
  · have e : pair φ b a = pair φ (B.obj.d b₁) (φ.hom.toAlgHom b₁ + A.obj.d c) + pair φ b' a' := by
      rw [← pair_add, show B.obj.d b₁ + b' = b by simp [b'],
        show φ.hom.toAlgHom b₁ + A.obj.d c + a' = a by simp only [a']; abel]
    have e' : pair φ b' a' = (inclusion φ).hom.toAlgHom b' - (mappingPath φ).obj.d s := rfl
    rw [e, e', map_add, hdw₁, map_sub, map_sub, map_sub, ← hdμ, ← hdw₂]
    abel

end Connectivity

namespace HasAcyclicLinearFibre

open Connectivity PathForms

variable [Algebra ℚ k] {φ : B ⟶ A} {GB : FreeGenerators B} (GA : FreeGenerators A)
  (h : HasAcyclicLinearFibre φ GB)
include GA h

/-- **Injectivity on homology.** -/
theorem exists_primitive (n : ℕ) {b : B.obj.carrier} (hb : b ∈ B.obj.deg (n : ℤ))
    (hdb : B.obj.d b = 0) {a : A.obj.carrier} (ha : a ∈ A.obj.deg ((n : ℤ) + 1))
    (hba : φ.hom.toAlgHom b = A.obj.d a) :
    ∃ c ∈ B.obj.deg ((n : ℤ) + 1), B.obj.d c = b := by
  obtain ⟨w, hw, -, hdw⟩ := exists_primitive_endpoint GA h n (pair φ b a) (pair_mem φ hb ha)
    (by rw [endpoint_pair, hba, sub_self]) (by
      rw [pair, map_sub, ← (inclusion φ).hom.map_d, hdb, map_zero, (mappingPath φ).obj.d_d,
        sub_zero])
  refine ⟨(fibreFst φ (eval A 0)).hom.toAlgHom w, (fibreFst φ (eval A 0)).hom.map_mem hw, ?_⟩
  rw [← (fibreFst φ (eval A 0)).hom.map_d, hdw, pair, map_sub,
    (fibreFst φ (eval A 0)).hom.map_d, ofPath, fibreFst_mk, map_zero, sub_zero,
    Connectivity.inclusion, fibreFst_lift]
  rfl

/-- **Surjectivity on homology.** -/
theorem exists_cycle_lift (n : ℕ) {a : A.obj.carrier} (ha : a ∈ A.obj.deg (n : ℤ))
    (hda : A.obj.d a = 0) :
    ∃ b ∈ B.obj.deg (n : ℤ), B.obj.d b = 0 ∧
      ∃ c ∈ A.obj.deg ((n : ℤ) + 1), a = φ.hom.toAlgHom b + A.obj.d c := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨b, hb, c, hc, hac⟩ := h.surjective_zero a (by simpa using ha)
    exact ⟨b, by simpa using hb, GB.eq_zero_of_neg (by omega : (0 : ℤ) - 1 < 0) (B.obj.d_mem hb),
      c, by simpa using hc, by rw [hac, add_sub_cancel]⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.cast_succ] at ha ⊢
  obtain ⟨w, hw, hπw, hdw⟩ := exists_primitive_endpoint GA h m (pair φ 0 a)
    (pair_mem φ (zero_mem _) ha) (by rw [endpoint_pair, map_zero, hda, sub_self]) (by
      rw [pair, map_sub, map_zero, map_zero, (mappingPath φ).obj.d_d, sub_zero])
  let b := (fibreFst φ (eval A 0)).hom.toAlgHom w
  let p := (fibreSnd φ (eval A 0)).hom.toAlgHom w
  have hb : b ∈ B.obj.deg ((m : ℤ) + 1) := (fibreFst φ (eval A 0)).hom.map_mem hw
  have hdb : B.obj.d b = 0 := by
    rw [← (fibreFst φ (eval A 0)).hom.map_d, hdw, pair, map_sub,
      (fibreFst φ (eval A 0)).hom.map_d, ofPath, fibreFst_mk, map_zero, map_zero, map_zero,
      sub_zero]
  have hp : φ.hom.toAlgHom b = (eval A 0).hom.toAlgHom p := w.2
  have hp₁ : (eval A 1).hom.toAlgHom p = 0 := hπw
  -- `p + a t` is a cycle from `φ b` to `a`
  let q := p + (PathForms.const A).hom.toAlgHom a * coord A
  obtain ⟨y, hy, -, hdy⟩ := exists_primitive_of_eval_zero
    (x := q - (PathForms.const A).hom.toAlgHom (φ.hom.toAlgHom b))
    (sub_mem (add_mem ((fibreSnd φ (eval A 0)).hom.map_mem hw) (mul_coord_mem ha))
      ((PathForms.const A).hom.map_mem (φ.hom.map_mem hb)))
    (by rw [map_sub, map_add, eval_const, eval_mul_coord, add_zero, hp, sub_self])
    (by
      rw [map_sub, map_add, ← (PathForms.const A).hom.map_d, ← φ.hom.map_d, hdb, map_zero,
        map_zero, sub_zero, ← (fibreSnd φ (eval A 0)).hom.map_d, hdw, pair, map_sub,
        (fibreSnd φ (eval A 0)).hom.map_d, map_zero, map_zero, zero_sub, ofPath, fibreSnd_mk,
        neg_add_cancel])
  refine ⟨b, hb, hdb, (eval A 1).hom.toAlgHom y, (eval A 1).hom.map_mem hy, ?_⟩
  rw [← (eval A 1).hom.map_d, hdy, map_sub, map_add, eval_const, map_mul, eval_const, eval_coord,
    if_pos rfl, mul_one, hp₁, zero_add, add_sub_cancel]

end HasAcyclicLinearFibre

end DerivedGeometry
