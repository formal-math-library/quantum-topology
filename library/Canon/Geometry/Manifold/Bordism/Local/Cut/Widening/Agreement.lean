import Canon.Geometry.Manifold.Bordism.Local.Cut


open CategoryTheory Opposite Set Topology Simplicial

noncomputable section

namespace StructuredManifoldSite

namespace FEmb

variable {S : StructuredManifoldSite} {d : ℕ} {X : S.FEmb d} {m : Multisimplex d}


theorem CutGrid.restrict_tuple_apply (C : X.CutGrid m) (j l : Fin d → ℕ)
    (h : ∀ i, j i + l i ≤ (m i).len) (i : Fin d) (k : Fin (l i + 1)) :
    (C.restrict j l h).tuple i k = C.tuple i ⟨j i + k, by have := h i; omega⟩ := by
  show C.tuple i ((SimplexCategory.subinterval (j i) (l i) (h i)).toOrderHom k) = _
  congr 1
  ext
  show k.val + j i = j i + k.val
  omega

theorem CutGrid.restrict_tuple (C : X.CutGrid m) (j l : Fin d → ℕ)
    (h : ∀ i, j i + l i ≤ (m i).len) (i : Fin d) :
    (C.restrict j l h).tuple i = (C.tuple i).restrict (j i) (l i) (h i) :=
  rfl

theorem CutGrid.restrict_tuple_apply_of_eq_zero_of_eq_len (C : X.CutGrid m) (j l : Fin d → ℕ)
    (h : ∀ i, j i + l i ≤ (m i).len) (i : Fin d) (hj : j i = 0) (hl : l i = (m i).len)
    (k : Fin (l i + 1)) :
    (C.restrict j l h).tuple i k = C.tuple i (Fin.cast (by rw [hl]) k) := by
  rw [C.restrict_tuple_apply j l h i k]
  congr 1
  ext
  simp [hj]

theorem CutGrid.restrict_zero_len (C : X.CutGrid m) :
    C.restrict (fun _ => 0) (fun i => (m i).len) (fun i => by simp) = C := by
  refine CutGrid.ext (funext fun i => OrderHom.ext _ _ (funext fun k => ?_))
  rw [C.restrict_tuple_apply]
  congr 1
  ext
  simp

def CutGrid.printedStart (s : Finset (Fin d)) (j : ∀ i, Fin ((m i).len + 1)) (i : Fin d) : ℕ :=
  if i ∈ s then j i else 0

def CutGrid.printedLength (s : Finset (Fin d)) (j j' : ∀ i, Fin ((m i).len + 1)) (i : Fin d) :
    ℕ :=
  if i ∈ s then (j' i : ℕ) - j i else (m i).len

def CutGrid.printedSubGrid (C : X.CutGrid m) (s : Finset (Fin d))
    (j j' : ∀ i, Fin ((m i).len + 1)) (hjj' : ∀ i ∈ s, j i ≤ j' i) :
    X.CutGrid fun i => ⦋CutGrid.printedLength s j j' i⦌ :=
  C.restrict (CutGrid.printedStart s j) (CutGrid.printedLength s j j') fun i => by
    unfold CutGrid.printedStart CutGrid.printedLength
    split_ifs with hi
    · have : (j i : ℕ) ≤ j' i := hjj' i hi
      have := (j' i).isLt
      omega
    · omega

theorem CutGrid.printedSubGrid_tuple_of_mem (C : X.CutGrid m) (s : Finset (Fin d))
    (j j' : ∀ i, Fin ((m i).len + 1)) (hjj' : ∀ i ∈ s, j i ≤ j' i) {i : Fin d} (hi : i ∈ s)
    (k : Fin ((j' i : ℕ) - j i + 1)) :
    (C.printedSubGrid s j j' hjj').tuple i
        (Fin.cast (by simp [CutGrid.printedLength, hi]) k) =
      C.tuple i ⟨j i + k, by
        have : (j i : ℕ) ≤ j' i := hjj' i hi
        have := (j' i).isLt
        omega⟩ := by
  rw [CutGrid.printedSubGrid, C.restrict_tuple_apply]
  congr 1
  ext
  simp [CutGrid.printedStart, hi]

theorem CutGrid.printedSubGrid_tuple_of_not_mem (C : X.CutGrid m) (s : Finset (Fin d))
    (j j' : ∀ i, Fin ((m i).len + 1)) (hjj' : ∀ i ∈ s, j i ≤ j' i) {i : Fin d} (hi : i ∉ s)
    (k : Fin ((m i).len + 1)) :
    (C.printedSubGrid s j j' hjj').tuple i
        (Fin.cast (by simp [CutGrid.printedLength, hi]) k) = C.tuple i k := by
  rw [CutGrid.printedSubGrid, C.restrict_tuple_apply]
  congr 1
  ext
  simp [CutGrid.printedStart, hi]


theorem eqToHom_toOrderHom_val {a b : SimplexCategory} (h : a = b) (y : Fin (a.len + 1)) :
    ((eqToHom h).toOrderHom y : ℕ) = y := by
  subst h
  rfl

def vertexFace (m : Multisimplex d) (i : Fin d) (j : Fin ((m i).len + 1)) :
    (Function.update m i ⦋0⦌ : Multisimplex d) ⟶ m :=
  fun k => if hk : k = i then
      eqToHom (by rw [hk, Function.update_self]) ≫
        SimplexCategory.const ⦋0⦌ (m i) j ≫ eqToHom (by rw [hk])
    else eqToHom (by rw [Function.update_of_ne hk])

def globularShape (m : Multisimplex d) (i : Fin d) : Multisimplex d :=
  fun k => if k < i then m k else ⦋0⦌

def globularDegeneracy (m : Multisimplex d) (i : Fin d) :
    (Function.update m i ⦋0⦌ : Multisimplex d) ⟶ globularShape m i :=
  fun k => if hk : k < i then
      eqToHom (by rw [Function.update_of_ne (ne_of_lt hk)]; unfold globularShape; rw [if_pos hk])
    else SimplexCategory.const _ ⦋0⦌ 0 ≫ eqToHom (by unfold globularShape; rw [if_neg hk])

theorem vertexFace_apply_self (m : Multisimplex d) (i : Fin d) (j : Fin ((m i).len + 1))
    (y : Fin ((Function.update m i ⦋0⦌ i).len + 1)) : (vertexFace m i j i).toOrderHom y = j := by
  apply Fin.ext
  unfold vertexFace
  rw [dif_pos rfl, SimplexCategory.comp_toOrderHom, SimplexCategory.comp_toOrderHom]
  simp only [OrderHom.comp_coe, Function.comp_apply]
  rw [eqToHom_toOrderHom_val]
  rfl

theorem vertexFace_apply_of_ne (m : Multisimplex d) (i : Fin d) (j : Fin ((m i).len + 1))
    {k : Fin d} (hk : k ≠ i) (y : Fin ((Function.update m i ⦋0⦌ k).len + 1)) :
    ((vertexFace m i j k).toOrderHom y : ℕ) = y := by
  unfold vertexFace
  rw [dif_neg hk]
  exact eqToHom_toOrderHom_val _ y

theorem globularDegeneracy_apply_eq (m : Multisimplex d) (i : Fin d) {k : Fin d} (hk : ¬k < i)
    (y y' : Fin ((Function.update m i ⦋0⦌ k).len + 1)) :
    (globularDegeneracy m i k).toOrderHom y = (globularDegeneracy m i k).toOrderHom y' := by
  have h0 : (globularShape m i k).len = 0 := by simp [globularShape, hk]
  apply Fin.ext
  have := ((globularDegeneracy m i k).toOrderHom y).isLt
  have := ((globularDegeneracy m i k).toOrderHom y').isLt
  omega

def CutGrid.IsGlobularAsPrinted (C : X.CutGrid m) : Prop :=
  ∀ (i : Fin d) (j : Fin ((m i).len + 1)),
    ∃ (Y : S.FEmb d) (φ : Y ⟶ X), IsIso φ.hom.hom.right ∧
      _root_.StructuredManifoldSite.IsOpenEmbedding φ.hom.hom.left ∧
      ((cutGridFunctor X).map (vertexFace m i j).op C).closedRegion Finset.univ
          (fun _ => 0) (fun _ => Fin.last _) ⊆ range (S.reduction.map φ.hom.hom.left) ∧
      ∃ D : Y.CutGrid (globularShape m i),
        (cutGridFunctor Y).map (globularDegeneracy m i).op D =
          CutGrid.comap φ ((cutGridFunctor X).map (vertexFace m i j).op C)

theorem Cut.lt_eq_geSet_compl (D : X.Cut) : D.lt = D.geSetᶜ := by
  obtain ⟨h, -, hlt, heq, hgt⟩ := D.exists_height
  rw [Cut.geSet, ← hlt, ← heq, ← hgt]
  ext x
  simp only [mem_preimage, mem_Iio, mem_compl_iff, mem_union, mem_Ioi, mem_singleton_iff]
  constructor
  · intro hx
    rintro (hx' | hx') <;> linarith
  · intro hx
    push Not at hx
    exact lt_of_le_of_ne hx.1 hx.2

theorem Cut.gt_eq_leSet_compl (D : X.Cut) : D.gt = D.leSetᶜ := by
  obtain ⟨h, -, hlt, heq, hgt⟩ := D.exists_height
  rw [Cut.leSet, ← hlt, ← heq, ← hgt]
  ext x
  simp only [mem_preimage, mem_Iio, mem_compl_iff, mem_union, mem_Ioi, mem_singleton_iff]
  constructor
  · intro hx
    rintro (hx' | hx') <;> linarith
  · intro hx
    push Not at hx
    exact lt_of_le_of_ne' hx.1 hx.2

theorem Cut.eq_eq_geSet_inter_leSet (D : X.Cut) : D.eq = D.geSet ∩ D.leSet := by
  rw [Cut.geSet, Cut.leSet, Cut.gt_eq_leSet_compl, Cut.leSet]
  ext x
  simp only [mem_inter_iff, mem_union, mem_compl_iff]
  tauto

theorem CutGrid.isGlobular_iff_forall_inter_eq (C : X.CutGrid m) :
    C.IsGlobular ↔ ∀ i (j : Fin ((m i).len + 1)), ∃ N : Set X.redTotal, IsOpen N ∧
      (C.tuple i j).eq ∩ (⋂ k, ⋂ (_ : k ≠ i), (C.tuple k).closedRegion 0 (Fin.last _)) ⊆ N ∧
      ∀ k, i < k → ∀ l, (C.tuple k l).lt ∩ N = (C.tuple k 0).lt ∩ N ∧
        (C.tuple k l).eq ∩ N = (C.tuple k 0).eq ∩ N ∧
        (C.tuple k l).gt ∩ N = (C.tuple k 0).gt ∩ N := by
  have hc : ∀ {A B N : Set X.redTotal}, A ∩ N = B ∩ N → Aᶜ ∩ N = Bᶜ ∩ N := fun {A B N} h =>
    Set.ext fun x => by
      have := Set.ext_iff.1 h x
      simp only [mem_inter_iff, mem_compl_iff] at this ⊢
      tauto
  constructor
  · intro hC i j
    obtain ⟨N, hN, hcore, hagree⟩ := hC i j
    refine ⟨N, hN, hcore, fun k hik l => ?_⟩
    obtain ⟨hle, hge⟩ := hagree k hik l
    refine ⟨?_, ?_, ?_⟩
    · rw [Cut.lt_eq_geSet_compl, Cut.lt_eq_geSet_compl]
      exact hc hge
    · rw [Cut.eq_eq_geSet_inter_leSet, Cut.eq_eq_geSet_inter_leSet]
      ext x
      have h1 := Set.ext_iff.1 hle x
      have h2 := Set.ext_iff.1 hge x
      simp only [mem_inter_iff] at h1 h2 ⊢
      tauto
    · rw [Cut.gt_eq_leSet_compl, Cut.gt_eq_leSet_compl]
      exact hc hle
  · intro hC i j
    obtain ⟨N, hN, hcore, hagree⟩ := hC i j
    refine ⟨N, hN, hcore, fun k hik l => ?_⟩
    obtain ⟨hlt, heq, hgt⟩ := hagree k hik l
    exact ⟨by rw [Cut.leSet, Cut.leSet, union_inter_distrib_right, union_inter_distrib_right,
        hlt, heq],
      by rw [Cut.geSet, Cut.geSet, union_inter_distrib_right, union_inter_distrib_right, hgt, heq]⟩

theorem CutGrid.isGlobular_of_isGlobularAsPrinted (C : X.CutGrid m)
    (hC : C.IsGlobularAsPrinted) : C.IsGlobular := by
  intro i j
  obtain ⟨Y, φ, -, hφ, hcore, D, hD⟩ := hC i j
  refine ⟨range (S.reduction.map φ.hom.hom.left), hφ.2.1.isOpen_range, fun x hx => hcore ?_, ?_⟩
  · simp only [CutGrid.closedRegion, Finset.mem_univ, iInter_true, mem_iInter]
    intro k
    by_cases hk : k = i
    · subst hk
      change x ∈ (C.tuple k ((vertexFace m k j k).toOrderHom 0)).geSet ∩
        (C.tuple k ((vertexFace m k j k).toOrderHom (Fin.last _))).leSet
      rw [vertexFace_apply_self, vertexFace_apply_self]
      exact ⟨Or.inr hx.1, Or.inr hx.1⟩
    · have h2 := hx.2
      simp only [mem_iInter] at h2
      obtain ⟨hge, hle⟩ := h2 k hk
      change x ∈ (C.tuple k ((vertexFace m i j k).toOrderHom 0)).geSet ∩
        (C.tuple k ((vertexFace m i j k).toOrderHom (Fin.last _))).leSet
      have e0 : (vertexFace m i j k).toOrderHom 0 = 0 :=
        Fin.ext (by rw [vertexFace_apply_of_ne m i j hk]; rfl)
      have eL : (vertexFace m i j k).toOrderHom (Fin.last _) = Fin.last _ :=
        Fin.ext (by rw [vertexFace_apply_of_ne m i j hk]; simp [Function.update_of_ne hk])
      rw [e0, eL]
      exact ⟨hge, hle⟩
  · intro k hik l
    have hk : k ≠ i := hik.ne'
    have hpre : ∀ y : Fin ((Function.update m i ⦋0⦌ k).len + 1),
        Cut.comap φ (C.tuple k ((vertexFace m i j k).toOrderHom y)) =
          D.tuple k ((globularDegeneracy m i k).toOrderHom y) := fun y => by
      have e := congrArg (fun E : Y.CutGrid (Function.update m i ⦋0⦌) => E.tuple k y) hD
      exact e.symm
    let y : Fin ((Function.update m i ⦋0⦌ k).len + 1) :=
      Fin.cast (by rw [Function.update_of_ne hk]) l
    have ey : (vertexFace m i j k).toOrderHom y = l :=
      Fin.ext (by rw [vertexFace_apply_of_ne m i j hk]; rfl)
    have e0 : (vertexFace m i j k).toOrderHom 0 = 0 :=
      Fin.ext (by rw [vertexFace_apply_of_ne m i j hk]; rfl)
    have hcut : Cut.comap φ (C.tuple k l) = Cut.comap φ (C.tuple k 0) := by
      rw [← ey, ← e0, hpre, hpre, globularDegeneracy_apply_eq m i (not_lt.2 hik.le)]
    have hlt := congrArg Cut.lt hcut
    have heq := congrArg Cut.eq hcut
    have hgt := congrArg Cut.gt hcut
    change S.reduction.map φ.hom.hom.left ⁻¹' _ = S.reduction.map φ.hom.hom.left ⁻¹' _
      at hlt heq hgt
    rw [← image_preimage_eq_inter_range, ← image_preimage_eq_inter_range,
      ← image_preimage_eq_inter_range, ← image_preimage_eq_inter_range, Cut.leSet, Cut.leSet,
      Cut.geSet, Cut.geSet, preimage_union, preimage_union, preimage_union, preimage_union, hlt,
      heq, hgt]
    exact ⟨rfl, rfl⟩

end FEmb

end StructuredManifoldSite
