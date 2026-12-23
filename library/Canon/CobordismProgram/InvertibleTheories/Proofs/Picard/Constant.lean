import Canon.CobordismProgram.InvertibleTheories.Proofs.Picard.Components
import Canon.Lemmas.HigherCat.SegalSpaceInvariance

/-!
# The maximal Picard subgroupoid is essentially constant

A union of components of a Segal space in which the degeneracy from objects to arrows is a weak
homotopy equivalence is constant up to weak homotopy equivalence. In a complete n-fold Segal
space the kept arrows of the last nonzero direction are invertible, so that completeness gives
this hypothesis; descending through the directions shows that every value of the maximal Picard
subgroupoid is essentially constant.

## Main statements

* `CobordismProgram.isWeakEquivalence_const_of_componentInclusion`
* `CobordismProgram.isWeakEquivalence_picard_map_cellIndex`: completeness on kept arrows.
* `CobordismProgram.isEssentiallyConstant_picardSubgroupoid`
-/

open CategoryTheory Simplicial Opposite HigherCat CobordismLow.DualLink
open HigherCat.NUpleSimplicialSpace

universe u

namespace CobordismProgram

/-- A union of components of a Segal space in which the identities are all the arrows, up to
weak equivalence, is constant up to weak equivalence. -/
theorem isWeakEquivalence_const_of_componentInclusion {X X' : SimplicialObject SSet.{u}}
    (φ : X' ⟶ X) (hX : IsSegalSpace X) (hφ : ∀ l, IsComponentInclusion (φ.app l))
    (h₁ : IsWeakEquivalence (X'.σ (n := 0) 0)) (a : ℕ) :
    IsWeakEquivalence (X'.map (SimplexCategory.const ⦋a⦌ ⦋0⦌ 0).op) := by
  induction a with
  | zero =>
    rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from SimplexCategory.const_eq_id, op_id,
      X'.map_id]
    exact isWeakEquivalence_id _
  | succ a ih =>
    have hK : ∀ b : ℕ, SSet.KanComplex (X _⦋b⦌) := hX.1
    have := hK (a + 1)
    have := hK a
    have := hK 1
    have := hK 0
    let p := SimplexCategory.subinterval (n := a + 1) 0 a (by omega)
    let q := SimplexCategory.subinterval (n := a + 1) a 1 le_rfl
    let P : Set ((X _⦋a + 1⦌) _⦋0⦌) :=
      {z | (X.map p.op).app (op ⦋0⦌) z ∈ Set.range ((φ.app (op ⦋a⦌)).app (op ⦋0⦌)) ∧
        (X.map q.op).app (op ⦋0⦌) z ∈ Set.range ((φ.app (op ⦋1⦌)).app (op ⦋0⦌))}
    have hP : ∀ x y, SSet.π₀.mk x = SSet.π₀.mk y → x ∈ P → y ∈ P := by
      intro x y h hx
      have h' : ∀ {b : SimplexCategoryᵒᵖ} (g : X _⦋a + 1⦌ ⟶ X.obj b),
          SSet.π₀.mk (g.app (op ⦋0⦌) x) = SSet.π₀.mk (g.app (op ⦋0⦌) y) := fun g =>
        (SSet.mapπ₀_mk g x).symm.trans ((congrArg (SSet.mapπ₀ g) h).trans (SSet.mapπ₀_mk g y))
      exact ⟨((hφ _).mem_range_of_π₀_eq (h' _)).1 hx.1,
        ((hφ _).mem_range_of_π₀_eq (h' _)).1 hx.2⟩
    let W := InfinityCat.fullSubcomplex (X _⦋a + 1⦌) P
    have hW : IsComponentInclusion W.ι := isComponentInclusion_fullSubcomplex P hP
    have hWP : ∀ w : (W : SSet.{u}) _⦋0⦌, W.ι.app (op ⦋0⦌) w ∈ P := fun w =>
      (InfinityCat.vertex_mem_fullSubcomplex_iff _).1 w.2
    obtain ⟨wp, hwp⟩ := (hφ (op ⦋a⦌)).exists_lift (W.ι ≫ X.map p.op) fun w => (hWP w).1
    obtain ⟨wq, hwq⟩ := (hφ (op ⦋1⦌)).exists_lift (W.ι ≫ X.map q.op) fun w => (hWP w).2
    have hg : IsWeakEquivalence (X'.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op) := by
      refine IsWeakEquivalence.of_comp_left h₁ ?_
      rw [SimplicialObject.σ, ← X'.map_comp, ← op_comp,
        show SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 ≫ SimplexCategory.σ 0 = 𝟙 _ from
          Subsingleton.elim _ _, op_id, X'.map_id]
      exact isWeakEquivalence_id _
    have sqW := IsComponentInclusion.isHomotopyPullback hW (hφ _) (hφ _) (hφ _) hwp hwq
      (φ.naturality (SimplexCategory.const ⦋0⦌ ⦋a⦌ (Fin.last a)).op)
      (φ.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
      (fun w hp hq => ⟨⟨w, (InfinityCat.vertex_mem_fullSubcomplex_iff _).2 ⟨hp, hq⟩⟩, rfl⟩)
      (hX.2 a 1)
    have hwe : IsWeakEquivalence wp := by
      have := (hφ (op ⦋a⦌)).kanComplex
      have := (hφ (op ⦋0⦌)).kanComplex
      have sqZ := (isHomotopyPullback_iff_of_isWeakEquivalence (a' := wp)
        (b' := wp ≫ X'.map (SimplexCategory.const ⦋0⦌ ⦋a⦌ (Fin.last a)).op)
        (f' := X'.map (SimplexCategory.const ⦋0⦌ ⦋a⦌ (Fin.last a)).op) (g' := 𝟙 _)
        (isWeakEquivalence_id _) (isWeakEquivalence_id _) hg (isWeakEquivalence_id _)
        (by simp) (by rw [Category.id_comp, sqW.w]) (by simp) (by simp) sqW.w
        (by simp)).1 sqW
      have idsq := (isHomotopyPullback_id_left
        (X'.map (SimplexCategory.const ⦋0⦌ ⦋a⦌ (Fin.last a)).op)).isWeakEquivalence_lift
      have hfst : IsWeakEquivalence (hoPullback.fst
          (X'.map (SimplexCategory.const ⦋0⦌ ⦋a⦌ (Fin.last a)).op) (𝟙 _)) := by
        refine IsWeakEquivalence.of_comp_left idsq ?_
        rw [hoPullback.lift_fst]
        exact isWeakEquivalence_id _
      have h := sqZ.isWeakEquivalence_lift.comp hfst
      rwa [hoPullback.lift_fst] at h
    -- the degenerate points fill the preimage of the two halves
    let d := X'.map (SimplexCategory.const ⦋a + 1⦌ ⦋0⦌ 0).op
    have hd : ∀ {b : SimplexCategory} (r : b ⟶ ⦋a + 1⦌) (y : (X' _⦋a + 1⦌) _⦋0⦌),
        (φ.app (op b)).app (op ⦋0⦌) ((X'.map r.op).app (op ⦋0⦌) y) =
          (X.map r.op).app (op ⦋0⦌) ((φ.app (op ⦋a + 1⦌)).app (op ⦋0⦌) y) :=
      fun r y => congrArg (fun t : X' _⦋a + 1⦌ ⟶ X.obj (op _) => t.app (op ⦋0⦌) y)
        (φ.naturality r.op)
    have hinto : ∀ y, (φ.app (op ⦋a + 1⦌)).app (op ⦋0⦌) y ∈ Set.range (W.ι.app (op ⦋0⦌)) :=
      fun y => ⟨⟨_, (InfinityCat.vertex_mem_fullSubcomplex_iff _).2
        ⟨⟨_, hd p y⟩, ⟨_, hd q y⟩⟩⟩, rfl⟩
    obtain ⟨dW, hdW⟩ := hW.exists_lift (d ≫ φ.app (op ⦋a + 1⦌)) fun z => hinto _
    have hda : dW ≫ wp = X'.map (SimplexCategory.const ⦋a⦌ ⦋0⦌ 0).op := by
      have := (hφ (op ⦋a⦌)).mono
      rw [← cancel_mono (φ.app (op ⦋a⦌)), Category.assoc, hwp, ← Category.assoc, hdW,
        Category.assoc, ← φ.naturality, ← Category.assoc, ← X'.map_comp, ← op_comp,
        show p ≫ SimplexCategory.const ⦋a + 1⦌ ⦋0⦌ 0 = SimplexCategory.const ⦋a⦌ ⦋0⦌ 0 from
          SimplexCategory.isTerminalZero.hom_ext _ _]
    have hdW' : IsWeakEquivalence dW := IsWeakEquivalence.of_comp_right hwe (hda ▸ ih)
    have hcart : ∀ w, w ∈ P → w ∈ Set.range ((φ.app (op ⦋a + 1⦌)).app (op ⦋0⦌)) := by
      intro w hw
      let w' : (W : SSet.{u}) _⦋0⦌ := ⟨w, (InfinityCat.vertex_mem_fullSubcomplex_iff _).2 hw⟩
      obtain ⟨c, hc⟩ := hdW'.bijective_mapπ₀.2 (SSet.π₀.mk w')
      obtain ⟨z, rfl⟩ := SSet.π₀.mk_surjective c
      have h : SSet.π₀.mk (W.ι.app (op ⦋0⦌) (dW.app (op ⦋0⦌) z)) =
          SSet.π₀.mk (W.ι.app (op ⦋0⦌) w') :=
        ((SSet.mapπ₀_mk _ _).symm.trans (congrArg (SSet.mapπ₀ W.ι)
          ((SSet.mapπ₀_mk _ _).symm.trans hc))).trans (SSet.mapπ₀_mk W.ι w')
      refine ((hφ _).mem_range_of_π₀_eq h).1 ?_
      exact ⟨d.app (op ⦋0⦌) z, (congrArg (fun t : X' _⦋0⦌ ⟶ X _⦋a + 1⦌ => t.app (op ⦋0⦌) z)
        hdW).symm⟩
    obtain ⟨toW, htoW⟩ := hW.exists_lift (φ.app (op ⦋a + 1⦌)) hinto
    have htoW' : IsWeakEquivalence toW := (hφ _).isWeakEquivalence hW (f := 𝟙 _)
      (htoW.trans (Category.comp_id _).symm)
      (fun x ⟨w, hw⟩ => hcart x ((show W.ι.app (op ⦋0⦌) w = x from hw) ▸ hWP w))
      (isWeakEquivalence_id _)
    have hsq : d ≫ toW = dW := by
      have := hW.mono
      rw [← cancel_mono W.ι, Category.assoc, htoW, hdW]
    exact IsWeakEquivalence.of_comp_right htoW' (hsq ▸ hdW')

variable {n : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}

/-- A restriction of a kept point along a map with a section is kept only if the point is. -/
theorem mem_range_inclusion_of_section {k : SegalGamma} {m m' : Fin n → SimplexCategory}
    (f : m' ⟶ m) (s : m ⟶ m') (hs : s ≫ f = 𝟙 m) (z : ((C.obj k).obj (op m)) _⦋0⦌)
    (hz : ((C.obj k).map f.op).app (op ⦋0⦌) z ∈
      Set.range ((((picardSubgroupoid.inclusion C).app k).app (op m')).app (op ⦋0⦌))) :
    z ∈ Set.range ((((picardSubgroupoid.inclusion C).app k).app (op m)).app (op ⦋0⦌)) := by
  obtain ⟨y, hy⟩ := hz
  refine ⟨(((picardSubgroupoid C).obj k).map s.op).app (op ⦋0⦌) y, ?_⟩
  refine (congrArg (fun t => t.app (op ⦋0⦌) y)
    (((picardSubgroupoid.inclusion C).app k).naturality s.op)).trans ?_
  refine (congrArg (((C.obj k).map s.op).app (op ⦋0⦌)) hy).trans ?_
  refine (NatTrans.comp_app_apply _ _ _ _).symm.trans ?_
  rw [← Functor.map_comp, ← op_comp, hs, op_id, CategoryTheory.Functor.map_id]
  rfl

variable (hC : IsSymmetricMonoidalComplete C)

include hC in
/-- The degeneracy from the kept `j`-morphisms below to the kept `(j + 1)`-morphisms is a weak
equivalence: completeness. -/
theorem isWeakEquivalence_picard_map_cellIndex (k : ℕ) {j : ℕ} (hj : j < n) :
    IsWeakEquivalence (((picardSubgroupoid C).obj k).map
      ((cellIndexFunctor (j + 1) n).map
        ((SimplexCategory.σ (0 : Fin 1), 𝟙 ⦋0⦌) :
          ((⦋1⦌, ⦋0⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋0⦌, ⦋0⦌))).op) := by
  let X := (C.obj k).cellLine (j + 1)
  have hX := isCompleteSegalSpace_cellLine hC k (Nat.succ_pos j) (Nat.succ_le_of_lt hj)
  have hK : ∀ a : ℕ, SSet.KanComplex (X _⦋a⦌) := hX.1.1
  have := hK 0
  have := kanComplex_invSpace hK
  let i₁ := ((picardSubgroupoid.inclusion C).app k).app
    (op ((cellIndexFunctor (j + 1) n).obj (⦋1⦌, ⦋0⦌)))
  have hinv : SSet.Subcomplex.range i₁ ≤ invSpace X := range_le_invSpace (X := X) i₁ fun e =>
    isInvertible_of_segalMorphism hC (Nat.succ_pos j) (Nat.succ_le_of_lt hj) fun β => by
      have h := ((mem_range_inclusion_iff_part _ _ (i₁.app (op ⦋0⦌) e)).1 ⟨e, rfl⟩
        (SegalGamma.segalMorphism k β)).2 (j + 1) (Nat.succ_pos j) (Nat.succ_le_of_lt hj) (𝟙 _)
      rwa [op_id, CategoryTheory.Functor.map_id] at h
  have hj₁ : IsComponentInclusion (SSet.Subcomplex.lift i₁ hinv) := by
    refine ⟨fun l a b h => ?_, fun s v ⟨a, ha⟩ => ?_⟩
    · have h' : (i₁.app l) a = i₁.app l b :=
        (congrArg (fun t => t.app l a) (SSet.Subcomplex.lift_ι i₁ hinv)).symm.trans
          ((congrArg ((invSpace X).ι.app l) h).trans
            (congrArg (fun t => t.app l b) (SSet.Subcomplex.lift_ι i₁ hinv)))
      exact (isComponentInclusion_picard hC k _).injective l h'
    obtain ⟨b, hb⟩ := (isComponentInclusion_picard hC k _).mem_range s.1 v
      ⟨a, congrArg Subtype.val ha⟩
    exact ⟨b, Subtype.ext hb⟩
  refine (isComponentInclusion_picard hC k _).isWeakEquivalence hj₁ (f := toInvSpace X) ?_
    (fun x hx => ?_) hX.2
  · refine (cancel_mono (invSpace X).ι).1 ?_
    refine (Category.assoc _ _ _).trans ((congrArg _ (SSet.Subcomplex.lift_ι i₁ hinv)).trans ?_)
    refine (((picardSubgroupoid.inclusion C).app k).naturality _).trans ?_
    exact ((Category.assoc _ _ _).trans (congrArg _ (toInvSpace_ι X))).symm
  · obtain ⟨e, he⟩ := hx
    refine mem_range_inclusion_of_section ((cellIndexFunctor (j + 1) n).map
      ((SimplexCategory.σ (0 : Fin 1), 𝟙 ⦋0⦌) :
        ((⦋1⦌, ⦋0⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋0⦌, ⦋0⦌)))
      ((cellIndexFunctor (j + 1) n).map
        ((SimplexCategory.δ (1 : Fin 2), 𝟙 ⦋0⦌) :
          ((⦋0⦌, ⦋0⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋1⦌, ⦋0⦌))) ?_ x
      ⟨e, congrArg Subtype.val he⟩
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_id]
    exact congrArg _ (Prod.ext (Subsingleton.elim _ _) (Category.comp_id _))

/-- Two isomorphisms of simplices with the same ends are equal. -/
theorem hom_eq_of_isIso {a b : SimplexCategory} (f g : a ⟶ b) [IsIso f] [IsIso g] : f = g := by
  obtain rfl : a = b := SimplexCategory.skeletal ⟨asIso f⟩
  rw [SimplexCategory.eq_id_of_isIso f, SimplexCategory.eq_id_of_isIso g]

include hC in
/-- Downward induction on the number `j` of leading entries `1`. -/
theorem isWeakEquivalence_picard_map (k : ℕ) (j : ℕ) (hj : j ≤ n)
    {m m' : Fin n → SimplexCategory} (f : m ⟶ m')
    (h₁ : ∀ i : Fin n, (i : ℕ) < j → m' i = ⦋1⦌ ∧ IsIso (f i))
    (h₀ : ∀ i : Fin n, j ≤ (i : ℕ) → m' i = ⦋0⦌) :
    IsWeakEquivalence (((picardSubgroupoid C).obj k).map f.op) := by
  generalize hd : n - j = d
  induction d generalizing j m m' with
  | zero =>
    have : ∀ i, IsIso (f i) := fun i => (h₁ i (by omega)).2
    have : IsIso f := ⟨fun i => inv (f i), funext fun i => IsIso.hom_inv_id (f i),
      funext fun i => IsIso.inv_hom_id (f i)⟩
    exact isWeakEquivalence_of_isIso _
  | succ d ih =>
    have hjn : j < n := by omega
    let G := (picardSubgroupoid C).obj k
    let ι := (picardSubgroupoid.inclusion C).app k
    let i₀ : Fin n := ⟨j, hjn⟩
    let S := sliceFunctor i₀ m
    let A := (cellIndexFunctor (j + 1) n).obj (⦋0⦌, ⦋0⦌)
    let B := (cellIndexFunctor (j + 1) n).obj (⦋1⦌, ⦋0⦌)
    have hm : ∀ i : Fin n, (i : ℕ) < j → m i = ⦋1⦌ := fun i hi =>
      haveI := (h₁ i hi).2
      (SimplexCategory.skeletal ⟨asIso (f i)⟩).trans (h₁ i hi).1
    have hA₁ : ∀ i : Fin n, (i : ℕ) < j → A i = ⦋1⦌ := fun i hi => by
      simp [A, cellIndexFunctor, Functor.pi'_obj]
      split_ifs <;> rfl
    have hA₀ : ∀ i : Fin n, j ≤ (i : ℕ) → A i = ⦋0⦌ := fun i hi => by
      simp [A, cellIndexFunctor, Functor.pi'_obj]
      split_ifs <;> first | rfl | omega
    have hB₁ : ∀ i : Fin n, (i : ℕ) < j + 1 → B i = ⦋1⦌ := fun i hi => by
      simp [B, cellIndexFunctor, Functor.pi'_obj]
      split_ifs <;> first | rfl | omega
    have hB₀ : ∀ i : Fin n, j + 1 ≤ (i : ℕ) → B i = ⦋0⦌ := fun i hi => by
      simp [B, cellIndexFunctor, Functor.pi'_obj]
      split_ifs <;> first | rfl | omega
    have hS : ∀ (a : SimplexCategory) (i : Fin n), (S.obj a) i = if i = i₀ then a else m i := by
      intro a i
      simp [S, sliceFunctor, Functor.pi'_obj]
      split_ifs <;> rfl
    have hSmap : ∀ {a b : SimplexCategory} (θ : a ⟶ b) (i : Fin n), i ≠ i₀ →
        IsIso ((S.map θ) i) := by
      intro a b θ i hi
      have : ∀ F : SimplexCategory ⥤ SimplexCategory, F = (Functor.const _).obj (m i) →
          IsIso (F.map θ) := by
        rintro _ rfl
        exact inferInstanceAs (IsIso (𝟙 (m i)))
      exact this _ (if_neg hi)
    -- maps to `A` agree as soon as they are isomorphisms below `j`
    have hext : ∀ {l : Fin n → SimplexCategory} (g g' : l ⟶ A),
        (∀ i : Fin n, (i : ℕ) < j → IsIso (g i) ∧ IsIso (g' i)) → g = g' := by
      intro l g g' h
      funext i
      by_cases hi : (i : ℕ) < j
      · have := (h i hi).1
        have := (h i hi).2
        exact hom_eq_of_isIso _ _
      · have : Subsingleton (l i ⟶ A i) := by
          rw [hA₀ i (not_lt.1 hi)]
          infer_instance
        exact Subsingleton.elim _ _
    have e₀ : ∀ i : Fin n, (i : ℕ) < j → (S.obj ⦋0⦌) i = A i := fun i hi => by
      rw [hS, if_neg (fun h : i = i₀ => absurd hi (by rw [h]; exact lt_irrefl j)), hm i hi,
        hA₁ i hi]
    have e₁ : ∀ i : Fin n, (i : ℕ) < j + 1 → (S.obj ⦋1⦌) i = B i := fun i hi => by
      rw [hS, hB₁ i hi]
      split_ifs with h
      · rfl
      · exact hm i (lt_of_le_of_ne (Nat.lt_succ_iff.1 hi) fun h' => h (Fin.ext h'))
    let t : S.obj ⦋0⦌ ⟶ A := fun i =>
      if hi : (i : ℕ) < j then eqToHom (e₀ i hi) else SimplexCategory.const _ _ 0
    have ht : ∀ i : Fin n, (i : ℕ) < j → IsIso (t i) := fun i hi => by
      simp only [t, dif_pos hi]
      infer_instance
    let w : S.obj ⦋1⦌ ⟶ B := fun i =>
      if hi : (i : ℕ) < j + 1 then eqToHom (e₁ i hi) else SimplexCategory.const _ _ 0
    have hw : ∀ i : Fin n, (i : ℕ) < j + 1 → IsIso (w i) := fun i hi => by
      simp only [w, dif_pos hi]
      infer_instance
    -- globularity
    have hglob : IsWeakEquivalence (G.map t.op) := by
      let F := freezeFunctor i₀ m
      have hF : ∀ (l : Fin n → SimplexCategory) (i : Fin n), (i : ℕ) < j →
          F.obj l i = m i := fun l i hi => by
        simp [F, freezeFunctor, Functor.pi'_obj]
        split_ifs with h₁ h₂ <;> first | rfl | exact absurd (Fin.lt_def.2 hi) h₁
      have hA : F.obj (zeroIndex n) = A := funext fun i => by
        by_cases hi : (i : ℕ) < j
        · rw [hF _ i hi, hm i hi, hA₁ i hi]
        · rw [hA₀ i (not_lt.1 hi)]
          simp [F, freezeFunctor, Functor.pi'_obj]
          split_ifs with h₁ h₂ <;> first | rfl | exact absurd (Fin.lt_def.1 h₁) hi
      have hS₀ : S.obj ⦋0⦌ = F.obj (S.obj ⦋0⦌) := funext fun i => by
        simp [F, freezeFunctor, Functor.pi'_obj, hS]
        split_ifs with h₁ h₂ <;> first
          | rfl | exact absurd h₂ (ne_of_lt h₁) | simp_all
      have et : t = eqToHom hS₀ ≫ F.map (toZero _) ≫ eqToHom hA := hext _ _ fun i hi => by
        refine ⟨ht i hi, ?_⟩
        have : IsIso ((F.map (toZero (S.obj ⦋0⦌))) i) := by
          have : ∀ H : (Fin n → SimplexCategory) ⥤ SimplexCategory,
              H = (Functor.const _).obj (m i) → IsIso (H.map (toZero (S.obj ⦋0⦌))) := by
            rintro _ rfl
            exact inferInstanceAs (IsIso (𝟙 (m i)))
          exact this _ (if_pos (Fin.lt_def.2 hi))
        simp only [Pi.comp_apply, Functor.eqToHom_proj]
        infer_instance
      have hF' : IsWeakEquivalence (G.map (F.map (toZero (S.obj ⦋0⦌))).op) := by
        have := kanComplex_obj hC k (op (F.obj (zeroIndex n)))
        have := kanComplex_obj hC k (op (F.obj (S.obj ⦋0⦌)))
        refine (isComponentInclusion_picard hC k _).isWeakEquivalence
          (isComponentInclusion_picard hC k _)
          (f := (C.obj k).map (F.map (toZero (S.obj ⦋0⦌))).op) (ι.naturality _)
          (fun z hz => ?_) ((hC.2 k).1.2 i₀ m _)
        refine mem_range_inclusion_of_section (F.map (toZero _))
          (F.map (fun i => SimplexCategory.const ⦋0⦌ (S.obj ⦋0⦌ i) 0)) ?_ z hz
        rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_id]
        exact congrArg _ (funext fun i => Subsingleton.elim _ _)
      rw [et, op_comp, op_comp, Functor.map_comp, Functor.map_comp]
      exact ((isWeakEquivalence_of_isIso _).comp hF').comp (isWeakEquivalence_of_isIso _)
    -- completeness and the step above give the degeneracy of the slice
    have hσ : IsWeakEquivalence ((G.slice i₀ m).σ (n := 0) 0) := by
      have hdd := isWeakEquivalence_picard_map_cellIndex hC k hjn
      have hup := ih (j + 1) (by omega) w
        (fun i hi => ⟨hB₁ i hi, hw i hi⟩) hB₀ (by omega)
      have e : S.map (SimplexCategory.σ (0 : Fin 1)) ≫ t =
          w ≫ (cellIndexFunctor (j + 1) n).map
            ((SimplexCategory.σ (0 : Fin 1), 𝟙 ⦋0⦌) :
              ((⦋1⦌, ⦋0⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋0⦌, ⦋0⦌)) :=
          hext _ _ fun i hi => by
        have h₁' := hSmap (SimplexCategory.σ (0 : Fin 1)) i
          (fun h => absurd hi (by rw [h]; exact lt_irrefl j))
        have h₂' := ht i hi
        have h₃' := hw i (by omega)
        have h₄' : IsIso (((cellIndexFunctor (j + 1) n).map
            ((SimplexCategory.σ (0 : Fin 1), 𝟙 ⦋0⦌) :
              ((⦋1⦌, ⦋0⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋0⦌, ⦋0⦌))) i) := by
          have : ∀ H : SimplexCategory × SimplexCategory ⥤ SimplexCategory,
              H = (Functor.const _).obj ⦋1⦌ → IsIso (H.map
                ((SimplexCategory.σ (0 : Fin 1), 𝟙 ⦋0⦌) :
                  ((⦋1⦌, ⦋0⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋0⦌, ⦋0⦌))) := by
            rintro _ rfl
            exact inferInstanceAs (IsIso (𝟙 _))
          exact this _ (if_pos (by omega))
        simp only [Pi.comp_apply]
        exact ⟨inferInstance, inferInstance⟩
      refine IsWeakEquivalence.of_comp_left hglob ?_
      change IsWeakEquivalence (G.map t.op ≫ G.map (S.map (SimplexCategory.σ (0 : Fin 1))).op)
      rw [← G.map_comp, ← op_comp, e, op_comp, G.map_comp]
      exact hdd.comp hup
    have hline := isWeakEquivalence_const_of_componentInclusion
      (X' := G.slice i₀ m) (Functor.whiskerLeft _ ι) ((hC.2 k).1.1 i₀ m)
      (fun l => isComponentInclusion_picard hC k _) hσ (m i₀).len
    have hmS : m = S.obj (m i₀) := funext fun i => by
      rw [hS]
      split_ifs with h
      · rw [h]
      · rfl
    have hA : A = m' := funext fun i => by
      by_cases hi : (i : ℕ) < j
      · rw [hA₁ i hi, (h₁ i hi).1]
      · rw [hA₀ i (not_lt.1 hi), h₀ i (not_lt.1 hi)]
    subst hA
    have ef : f = eqToHom hmS ≫ S.map (SimplexCategory.const (m i₀) ⦋0⦌ 0) ≫ t :=
      hext _ _ fun i hi => by
        have := hSmap (SimplexCategory.const (m i₀) ⦋0⦌ 0) i
          (fun h => absurd hi (by rw [h]; exact lt_irrefl j))
        have := ht i hi
        simp only [Pi.comp_apply, Functor.eqToHom_proj]
        exact ⟨(h₁ i hi).2, inferInstance⟩
    rw [ef, op_comp, op_comp, Functor.map_comp, Functor.map_comp, eqToHom_op, eqToHom_map]
    refine (hglob.comp hline).comp ?_
    have : ∀ {A B : SSet.{u}} (h : A = B), IsWeakEquivalence (eqToHom h) := by
      rintro A _ rfl
      exact isWeakEquivalence_id A
    exact this _

include hC in
/-- **Every value of the maximal Picard subgroupoid is essentially constant.** -/
theorem isEssentiallyConstant_picardSubgroupoid (k : ℕ) :
    IsEssentiallyConstant ((picardSubgroupoid C).obj k) := fun m =>
  isWeakEquivalence_picard_map hC k 0 (Nat.zero_le n) (toZero m)
    (fun _ hi => absurd hi (Nat.not_lt_zero _)) fun _ _ => rfl

end CobordismProgram
