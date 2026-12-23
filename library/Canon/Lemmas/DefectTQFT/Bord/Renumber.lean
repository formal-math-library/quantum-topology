/-
The cylinder on a renumbered object.
-/
import Canon.Lemmas.DefectTQFT.Bord.Gluing

/-!
# The cylinder on a renumbered object

* `DefectTQFT.StratifiedComplex.IsProduct.renumber`: a presentation of the product of `M` with an
  interval presents that of every renumbering of `M`.
* `DefectTQFT.Prebordism.exists_iso_prism_renumber`: the cylinders on an object and on a
  renumbering of it are isomorphic, the ends corresponding.
-/

open Finset

noncomputable section

universe u

namespace DefectTQFT

namespace StratifiedComplex

variable {n c : ℕ} {L : Fin (n + 1) → Type u} {f : ℕ → ℕ}

/-- Fixing the images of marked simplices is fixing them with the composed marks. -/
theorem Iso.Fixes.comp_image {P Q : StratifiedComplex L c} {M : StratifiedComplex L (c + 1)}
    {e : Iso P Q} {m m' : ℕ → ℕ} (hf : Set.InjOn f M.vertices)
    (h : e.Fixes (M.map f).faces m m') : e.Fixes M.faces (m ∘ f) (m' ∘ f) := fun t ht w h0 h1 => by
  have hft := hf.mono (coe_subset_vertices ht)
  have hsum : ∑ p ∈ t.image f, markPoint f t w p = 1 := by
    rw [sum_image hft, ← h1]
    refine sum_congr rfl fun v hv => ?_
    rw [markPoint, show t.filter (f · = f v) = {v} by
      ext x
      simp only [mem_filter, mem_singleton]
      refine ⟨fun h => hft h.1 hv h.2, ?_⟩
      rintro rfl
      exact ⟨hv, rfl⟩, sum_singleton]
  obtain ⟨x, hx, hx'⟩ := h (t.image f) ((mem_faces_map hf).2 ⟨t, ht, rfl⟩) (markPoint f t w)
    (fun p => sum_nonneg fun v _ => h0 v) hsum
  exact ⟨x, hx.trans (markPoint_markPoint fun v hv _ => mem_image_of_mem f hv),
    hx'.trans (markPoint_markPoint fun v hv _ => mem_image_of_mem f hv)⟩

namespace IsProduct

variable {M : StratifiedComplex L (c + 1)} {W : StratifiedComplex L c} {i o : ℕ → ℕ}
  {g : ℕ → (ℕ → ℝ) × ℝ} {a b : ℝ}

/-- The simplex of `M` under a top simplex of the product is top, in the same stratum. -/
theorem isTop_of_frame (h : IsProduct M W i o g a b) {s u : Finset ℕ} {k : ℕ}
    (hs : s.card = k + 1) (hsT : W.IsTop s) (hu : u.card = k)
    (hgu : ∀ p ∈ s, ∀ v ∉ u, (g p).1 v = 0) (hdet : (productFrame g s hs u hu).det ≠ 0) :
    M.IsTop u := by
  classical
  obtain ⟨l, hl, hc⟩ := hsT
  have hsf : s ∈ W.faces := mem_faces.2 (by rw [hl]; rfl)
  have hk : (0 : ℝ) < k + 1 := by positivity
  let x : W.Space := ⟨fun p => if p ∈ s then ((k : ℝ) + 1)⁻¹ else 0,
    mem_points_of_mem_faces hsf (fun p => by split_ifs <;> positivity) (fun p hp => if_neg hp)
      (by rw [sum_congr rfl fun p hp => if_pos hp, sum_const, hs, nsmul_eq_mul]
          push_cast
          field_simp)⟩
  have hxs : W.support x.1 = s := by
    ext p
    rw [← ne_zero_iff_mem_support]
    by_cases hp : p ∈ s
    · simp [x, hp, hk.ne']
    · simp [x, hp]
  have hy := (h.range_eq.subset (Set.mem_range_self x)).1
  have hval : ∀ v, (evalAt W g x).1 v = ((k : ℝ) + 1)⁻¹ * ∑ p ∈ s, (g p).1 v := fun v => by
    rw [fst_evalAt, ← sum_subset (subset_vertexFinset hsf) fun p _ hp => by simp [x, hp], mul_sum]
    exact sum_congr rfl fun p hp => by simp [x, hp]
  have hnn : ∀ p ∈ s, ∀ v, 0 ≤ (g p).1 v := fun p hp v => by
    let z : W.Space := ⟨Pi.single p 1, mem_points_of_mem_faces (s := {p})
      (W.isSome_of_subset hsf (singleton_subset_iff.2 hp) (singleton_nonempty p))
      (fun q => by by_cases hq : q = p <;> simp [hq])
      (fun q hq => Pi.single_eq_of_ne (notMem_singleton.1 hq) _) (by simp)⟩
    have hz : (evalAt W g z).1 v = (g p).1 v := by
      rw [fst_evalAt, sum_eq_single_of_mem p (subset_vertexFinset hsf hp) fun q _ hq => by
        simp [z, Pi.single_eq_of_ne hq]]
      simp [z]
    exact hz ▸ (h.range_eq.subset (Set.mem_range_self z)).1.1 v
  have hsupp : M.support (evalAt W g x).1 = u := by
    ext v
    rw [← ne_zero_iff_mem_support ⟨_, hy⟩]
    show (evalAt W g x).1 v ≠ 0 ↔ _
    rw [hval, mul_ne_zero_iff]
    refine ⟨fun ⟨_, hv⟩ => ?_, fun hv => ⟨inv_ne_zero hk.ne', fun h0 => ?_⟩⟩
    · by_contra hvu
      exact hv (sum_eq_zero fun p hp => hgu p hp v hvu)
    · obtain ⟨j, rfl⟩ : ∃ j, u.orderEmbOfFin hu j = v :=
        Set.mem_range.1 (by rw [Finset.range_orderEmbOfFin]; exact hv)
      refine hdet (Matrix.det_eq_zero_of_column_eq_zero j.castSucc fun r => ?_)
      simp only [productFrame, Matrix.of_apply, Fin.snoc_castSucc]
      exact (sum_eq_zero_iff_of_nonneg fun p hp => hnn p hp _).1 h0 _ (s.orderEmbOfFin_mem hs r)
  refine ⟨l, ?_, by omega⟩
  have := h.labelAt_eq x ⟨_, hy⟩ rfl
  rw [labelAt, labelAt, hxs, hl] at this
  rw [← hsupp]
  exact this.symm

/-- A presentation of the product of `M` with an interval, read on a renumbering of `M`. -/
theorem renumber (hf : Set.InjOn f M.vertices) (h : IsProduct M W i o g a b) :
    IsProduct (M.map f) W (i ∘ Function.invFunOn f M.vertices)
      (o ∘ Function.invFunOn f M.vertices)
      (fun p => (markPoint f M.vertexFinset (g p).1, (g p).2)) a b := by
  classical
  set g' : ℕ → (ℕ → ℝ) × ℝ := fun p => (markPoint f M.vertexFinset (g p).1, (g p).2)
  have hev : ∀ x : W.Space, evalAt W g' x =
      (markPoint f M.vertexFinset (evalAt W g x).1, (evalAt W g x).2) := fun x => by
    refine Prod.ext (funext fun v => ?_) ?_
    · simp only [fst_evalAt, g', markPoint, mul_sum]
      exact sum_comm
    · simp only [snd_evalAt, g']
  have hpt : ∀ x : W.Space, (evalAt W g x).1 ∈ M.points := fun x =>
    (h.range_eq.subset (Set.mem_range_self x)).1
  have hinv : ∀ v ∈ M.vertices, Function.invFunOn f M.vertices (f v) = v := fun v hv =>
    hf.leftInvOn_invFunOn hv
  have hsingle : ∀ v ∈ M.vertices, markPoint f M.vertexFinset (Pi.single v 1) = Pi.single (f v) 1 :=
    fun v hv => funext fun p => by
      rw [markPoint, sum_filter, sum_eq_single_of_mem v (mem_vertexFinset.2 hv) fun q _ hq => by
        simp [Pi.single_eq_of_ne hq]]
      simp [Pi.single_apply, eq_comm]
  have hmem : ∀ w ∈ (M.map f).vertices, ∃ v ∈ M.vertices, f v = w := fun w hw => by
    rwa [vertices_map hf] at hw
  refine
    { injective := fun x y hxy => h.injective ?_
      range_eq := ?_
      labelAt_eq := fun x z hxz => ?_
      frame_pos := fun s k hs hsT => ?_
      left_apply := fun w hw => ?_
      right_apply := fun w hw => ?_
      exists_left := fun p hp hpa => ?_
      exists_right := fun p hp hpb => ?_ }
  · rw [hev, hev, Prod.ext_iff] at hxy
    refine Prod.ext (funext fun v => ?_) hxy.2
    by_cases hv : v ∈ M.vertexFinset
    · rw [← markPoint_apply hf hv (evalAt W g x).1, ← markPoint_apply hf hv (evalAt W g y).1]
      exact congrFun hxy.1 (f v)
    · rw [(hpt x).2.1 v hv, (hpt y).2.1 v hv]
  · refine Set.Subset.antisymm (Set.range_subset_iff.2 fun x => ?_) fun y hy => ?_
    · rw [hev]
      exact ⟨(pushPoint hf ⟨_, hpt x⟩).2, (h.range_eq.subset (Set.mem_range_self x)).2⟩
    · obtain ⟨z, hz⟩ := pushPoint_surjective hf ⟨y.1, hy.1⟩
      obtain ⟨x, hx⟩ := h.range_eq.symm.subset (Set.mk_mem_prod z.2 hy.2)
      exact ⟨x, by rw [hev, hx]; exact Prod.ext (congrArg Subtype.val hz) rfl⟩
  · obtain rfl : pushPoint hf ⟨_, hpt x⟩ = z := Subtype.ext (by rw [← hxz, hev]; rfl)
    rw [labelAt_pushPoint]
    exact h.labelAt_eq x _ rfl
  · obtain ⟨u, hu, hgu, hpos⟩ := h.frame_pos s k hs hsT
    have hdet : (productFrame g s hs u hu).det ≠ 0 := fun h0 => by
      rw [h0, mul_zero] at hpos; exact hpos.false
    have huT := h.isTop_of_frame hs hsT hu hgu hdet
    have huV := subset_vertexFinset huT.mem_faces
    have hfu := hf.mono (coe_subset_vertices huT.mem_faces)
    have hfu' : (u.image f).card = k := (card_image_of_injOn hfu).trans hu
    refine ⟨u.image f, hfu', fun p hp v hv => ?_, ?_⟩
    · show markPoint f M.vertexFinset (g p).1 v = 0
      refine sum_eq_zero fun q hq => hgu p hp q fun hqu => hv ?_
      exact mem_image.2 ⟨q, hqu, (mem_filter.1 hq).2⟩
    · rw [(orient_map_image hf huT).2]
      -- the columns of the two frames differ by the sorting of the renumbered simplex
      obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin k), ∀ j,
          (u.image f).orderEmbOfFin hfu' (σ j) = f (u.orderEmbOfFin hu j) := by
        let e : Fin k → Fin k := fun j => ((u.image f).orderIsoOfFin hfu').symm
          ⟨f (u.orderEmbOfFin hu j), mem_image_of_mem f (u.orderEmbOfFin_mem hu j)⟩
        have he : ∀ j, (u.image f).orderEmbOfFin hfu' (e j) = f (u.orderEmbOfFin hu j) :=
          fun j => by
          rw [← Finset.coe_orderIsoOfFin_apply]
          exact congrArg Subtype.val (((u.image f).orderIsoOfFin hfu').apply_symm_apply _)
        have hinj : Function.Injective e := fun x y hxy => (u.orderEmbOfFin hu).injective
          (hfu (u.orderEmbOfFin_mem hu x) (u.orderEmbOfFin_mem hu y)
            ((he x).symm.trans ((congrArg _ hxy).trans (he y))))
        exact ⟨Equiv.ofBijective e (Finite.injective_iff_bijective.1 hinj), he⟩
      have hsign : ((Equiv.Perm.sign σ : ℤˣ) : ℤ) = ((relabelSign f u : ℤˣ) : ℤ) := by
        have h1 := det_of_relabel hfu hu hfu' fun p j =>
          if p = (u.image f).orderEmbOfFin hfu' j then (1 : ℝ) else 0
        rw [show (Matrix.of fun i j => if (u.image f).orderEmbOfFin hfu' i =
            (u.image f).orderEmbOfFin hfu' j then (1 : ℝ) else 0) = 1 from
          Matrix.ext fun i j => by simp [Matrix.one_apply], Matrix.det_one, mul_one,
          show (Matrix.of fun i j => if f (u.orderEmbOfFin hu i) =
              (u.image f).orderEmbOfFin hfu' j then (1 : ℝ) else 0) =
            (1 : Matrix (Fin k) (Fin k) ℝ).submatrix σ id from
          Matrix.ext fun i j => by simp [Matrix.one_apply, ← hσ],
          Matrix.det_permute, Matrix.det_one, mul_one] at h1
        exact_mod_cast h1
      let τ : Equiv.Perm (Fin (k + 1)) := finSuccEquivLast.trans
        ((Equiv.optionCongr σ).trans finSuccEquivLast.symm)
      have hτ : Equiv.Perm.sign τ = Equiv.Perm.sign σ := by
        have : τ = Equiv.permCongr finSuccEquivLast.symm (Equiv.optionCongr σ) :=
          Equiv.ext fun x => by simp [τ]
        rw [this, Equiv.Perm.sign_permCongr, Equiv.optionCongr_sign]
      have hframe : productFrame g s hs u hu =
          (productFrame g' s hs (u.image f) hfu').submatrix id τ := by
        ext r j
        refine Fin.lastCases ?_ (fun l => ?_) j
        · have : τ (Fin.last k) = Fin.last k := by simp [τ]
          simp [productFrame, this, g']
        · have : τ l.castSucc = (σ l).castSucc := by simp [τ]
          simp only [productFrame, Matrix.submatrix_apply, id_eq, Matrix.of_apply, this,
            Fin.snoc_castSucc, g', hσ]
          exact (markPoint_apply hf (huV (u.orderEmbOfFin_mem hu l)) _).symm
      rw [hframe, Matrix.det_permute', hτ] at hpos
      have : ((relabelSign f u : ℤˣ) : ℤ) = ((Equiv.Perm.sign σ : ℤˣ) : ℤ) := hsign.symm
      refine lt_of_lt_of_eq hpos ?_
      push_cast [this]
      ring
  · obtain ⟨v, hv, rfl⟩ := hmem w hw
    simp only [Function.comp_apply, hinv v hv]
    refine ⟨(h.left_apply v hv).1, ?_⟩
    simp only [g', (h.left_apply v hv).2, hsingle v hv]
  · obtain ⟨v, hv, rfl⟩ := hmem w hw
    simp only [Function.comp_apply, hinv v hv]
    refine ⟨(h.right_apply v hv).1, ?_⟩
    simp only [g', (h.right_apply v hv).2, hsingle v hv]
  · obtain ⟨v, hv, rfl⟩ := h.exists_left p hp hpa
    exact ⟨f v, by rw [vertices_map hf]; exact ⟨v, hv, rfl⟩, by simp [hinv v hv]⟩
  · obtain ⟨v, hv, rfl⟩ := h.exists_right p hp hpb
    exact ⟨f v, by rw [vertices_map hf]; exact ⟨v, hv, rfl⟩, by simp [hinv v hv]⟩

end IsProduct

end StratifiedComplex

open StratifiedComplex

variable {n : ℕ} {D : DefectData.{u} n}

/-- The cylinders on an object and on a renumbering of it are isomorphic, the ends
corresponding. -/
theorem Prebordism.exists_iso_prism_renumber {M N : DefectObj D} {f : ℕ → ℕ}
    (hf : Set.InjOn f M.complex.vertices) (hN : N.complex = M.complex.map f) :
    ∃ e : Iso (prism M.complex) (prism N.complex),
      e.Fixes M.complex.faces (fun v => 3 * v) (fun v => 3 * f v) ∧
      e.Fixes M.complex.faces (fun v => 3 * v + 2) (fun v => 3 * f v + 2) := by
  have h₁ := (isProduct_prism (M := M.complex) (a := 0) (b := 1) one_pos).renumber hf
  rw [← hN] at h₁
  obtain ⟨e, hi, ho⟩ :=
    h₁.exists_iso zero_le_one (isProduct_prism (M := N.complex) one_pos)
  rw [show N.complex.faces = (M.complex.map f).faces by rw [hN]] at hi ho
  refine ⟨e, (hi.comp_image hf).congr (fun s hs v hv => ?_) fun _ _ _ _ => rfl,
    (ho.comp_image hf).congr (fun s hs v hv => ?_) fun _ _ _ _ => rfl⟩ <;>
  · simp only [Function.comp_apply, hf.leftInvOn_invFunOn (mem_vertices_of_mem hs hv)]

end DefectTQFT

end
