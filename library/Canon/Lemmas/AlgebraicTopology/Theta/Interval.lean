import Canon.Lemmas.AlgebraicTopology.Theta.Covering
import Canon.Lemmas.AlgebraicTopology.Theta.Multisimplex

/-!
# Segal coverings by multisimplices

The functor from multisimplices to Joyal's category `Θ_N` takes a pushout square of simplices,
placed in one direction, to a pushout square.  So the decomposition of an interval into two gives a
Segal covering.

## Main results

* `CategoryTheory.Theta.isPushout_of_labels`: pushout squares of `Θ_N`, by bases and labels.
* `CategoryTheory.Theta.isPushout_map_fromMultisimplex`: pushout squares of multisimplices.
* `CategoryTheory.Theta.isSegalCovering_interval`: the Segal covering of an interval.
-/

open CategoryTheory Limits Opposite Simplicial HigherCat

namespace CategoryTheory.Theta

variable {n : ℕ}

section Pushout

variable {X₁ X₂ X₃ X₄ : Theta (n + 1)} {f₁₂ : X₁ ⟶ X₂} {f₁₃ : X₁ ⟶ X₃} {f₂₄ : X₂ ⟶ X₄}
  {f₃₄ : X₃ ⟶ X₄}

/-- A square of shapes is a pushout square when its bases form one and maps out of the labels of the
corner are glued from maps out of the labels of the sides. -/
theorem isPushout_of_labels (w : f₁₂ ≫ f₂₄ = f₁₃ ≫ f₃₄)
    (hb : IsPushout (baseMap f₁₂) (baseMap f₁₃) (baseMap f₂₄) (baseMap f₃₄))
    (hl : ∀ (e : Edge X₄) (V : Theta n)
      (u₂ : ∀ h : Function.Surjective (baseMap f₂₄ ≫ e.1).toOrderHom, label X₂ ⟨_, h⟩ ⟶ V)
      (u₃ : ∀ h : Function.Surjective (baseMap f₃₄ ≫ e.1).toOrderHom, label X₃ ⟨_, h⟩ ⟶ V),
      (∀ (d : Edge X₁) (h₂) (h₃) (h₂' : baseMap f₁₂ ≫ baseMap f₂₄ ≫ e.1 = d.1)
        (h₃' : baseMap f₁₃ ≫ baseMap f₃₄ ≫ e.1 = d.1),
        labelMap f₁₂ (e := ⟨_, h₂⟩) h₂' ≫ u₂ h₂ = labelMap f₁₃ (e := ⟨_, h₃⟩) h₃' ≫ u₃ h₃) →
      ∃! u : label X₄ e ⟶ V, (∀ h, labelMap f₂₄ (d := ⟨_, h⟩) rfl ≫ u = u₂ h) ∧
        ∀ h, labelMap f₃₄ (d := ⟨_, h⟩) rfl ≫ u = u₃ h) :
    IsPushout f₁₂ f₁₃ f₂₄ f₃₄ := by
  have key : ∀ s : PushoutCocone f₁₂ f₁₃, ∃ c : X₄ ⟶ s.pt, f₂₄ ≫ c = s.inl ∧ f₃₄ ≫ c = s.inr := by
    intro s
    let φ := hb.desc (baseMap s.inl) (baseMap s.inr) (congrArg baseMap s.condition)
    have hφ₂ : baseMap f₂₄ ≫ φ = baseMap s.inl := hb.inl_desc _ _ _
    have hφ₃ : baseMap f₃₄ ≫ φ = baseMap s.inr := hb.inr_desc _ _ _
    have H : ∀ (d : Edge X₄) (e : Edge s.pt), φ ≫ e.1 = d.1 → ∃ u : label X₄ d ⟶ label s.pt e,
        (∀ (c : Edge X₂) (h : baseMap f₂₄ ≫ d.1 = c.1) (h' : baseMap s.inl ≫ e.1 = c.1),
          labelMap f₂₄ h ≫ u = labelMap s.inl h') ∧
        ∀ (c : Edge X₃) (h : baseMap f₃₄ ≫ d.1 = c.1) (h' : baseMap s.inr ≫ e.1 = c.1),
          labelMap f₃₄ h ≫ u = labelMap s.inr h' := by
      intro d e hde
      have h₂ : baseMap s.inl ≫ e.1 = baseMap f₂₄ ≫ d.1 := by rw [← hφ₂, Category.assoc, hde]
      have h₃ : baseMap s.inr ≫ e.1 = baseMap f₃₄ ≫ d.1 := by rw [← hφ₃, Category.assoc, hde]
      obtain ⟨u, ⟨hu₂, hu₃⟩, -⟩ := hl d (label s.pt e) (fun h => labelMap s.inl (d := ⟨_, h⟩) h₂)
        (fun h => labelMap s.inr (d := ⟨_, h⟩) h₃) fun c h h' hc hc' => by
          have a : baseMap (f₁₂ ≫ s.inl) ≫ e.1 = c.1 :=
            (Category.assoc _ _ _).trans ((congrArg (baseMap f₁₂ ≫ ·) h₂).trans hc)
          have b : baseMap (f₁₃ ≫ s.inr) ≫ e.1 = c.1 :=
            (Category.assoc _ _ _).trans ((congrArg (baseMap f₁₃ ≫ ·) h₃).trans hc')
          exact (labelMap_comp f₁₂ s.inl hc h₂ a).symm.trans ((labelMap_congr s.condition a).trans
            (labelMap_comp f₁₃ s.inr hc' h₃ b))
      refine ⟨u, fun c h h' => ?_, fun c h h' => ?_⟩
      · obtain ⟨c, hc⟩ := c
        dsimp only at h
        subst h
        exact hu₂ hc
      · obtain ⟨c, hc⟩ := c
        dsimp only at h
        subst h
        exact hu₃ hc
    choose v hv₂ hv₃ using H
    obtain ⟨c, hc, hcv⟩ := exists_hom_of_labels φ v
    refine ⟨c, hom_ext_labels ((congrArg (baseMap f₂₄ ≫ ·) hc).trans hφ₂) fun d e h h' => ?_,
      hom_ext_labels ((congrArg (baseMap f₃₄ ≫ ·) hc).trans hφ₃) fun d e h h' => ?_⟩
    · have h₁ : baseMap f₂₄ ≫ baseMap c ≫ e.1 = d.1 := (Category.assoc _ _ _).symm.trans h
      rw [labelMap_comp f₂₄ c (d := ⟨_, surjective_of_comp_eq h₁⟩) h₁ rfl h, hcv _ _ _ (hc ▸ rfl)]
      exact hv₂ _ _ _ _ _ _
    · have h₁ : baseMap f₃₄ ≫ baseMap c ≫ e.1 = d.1 := (Category.assoc _ _ _).symm.trans h
      rw [labelMap_comp f₃₄ c (d := ⟨_, surjective_of_comp_eq h₁⟩) h₁ rfl h, hcv _ _ _ (hc ▸ rfl)]
      exact hv₃ _ _ _ _ _ _
  choose c hc₂ hc₃ using key
  refine ⟨⟨w⟩, ⟨PushoutCocone.IsColimit.mk _ c hc₂ hc₃ fun s m h₂ h₃ => ?_⟩⟩
  have hm : baseMap m = baseMap (c s) := hb.hom_ext
    ((congrArg baseMap h₂).trans (congrArg baseMap (hc₂ s)).symm)
    ((congrArg baseMap h₃).trans (congrArg baseMap (hc₃ s)).symm)
  refine hom_ext_labels hm fun d e h h' => ?_
  have e₂ : f₂₄ ≫ m = f₂₄ ≫ c s := h₂.trans (hc₂ s).symm
  have e₃ : f₃₄ ≫ m = f₃₄ ≫ c s := h₃.trans (hc₃ s).symm
  refine (hl d (label s.pt e) (fun h₂ => labelMap f₂₄ (d := ⟨_, h₂⟩) rfl ≫ labelMap (c s) h')
    (fun h₃ => labelMap f₃₄ (d := ⟨_, h₃⟩) rfl ≫ labelMap (c s) h') ?_).unique
      ⟨fun h₂ => ?_, fun h₃ => ?_⟩ ⟨fun _ => rfl, fun _ => rfl⟩
  · intro a b₂ b₃ h₂' h₃'
    have a₂ : baseMap (f₁₂ ≫ f₂₄) ≫ d.1 = a.1 := (Category.assoc _ _ _).trans h₂'
    have a₃ : baseMap (f₁₃ ≫ f₃₄) ≫ d.1 = a.1 := (Category.assoc _ _ _).trans h₃'
    rw [← Category.assoc, ← Category.assoc, ← labelMap_comp f₁₂ f₂₄ h₂' rfl a₂,
      ← labelMap_comp f₁₃ f₃₄ h₃' rfl a₃, labelMap_congr w a₂]
  · have a : baseMap (f₂₄ ≫ m) ≫ e.1 = baseMap f₂₄ ≫ d.1 :=
      (Category.assoc _ _ _).trans (congrArg (baseMap f₂₄ ≫ ·) h)
    have a' : baseMap (f₂₄ ≫ c s) ≫ e.1 = baseMap f₂₄ ≫ d.1 :=
      (Category.assoc _ _ _).trans (congrArg (baseMap f₂₄ ≫ ·) h')
    exact (labelMap_comp f₂₄ m (c := ⟨_, h₂⟩) rfl h a).symm.trans ((labelMap_congr e₂ a).trans
      (labelMap_comp f₂₄ (c s) (c := ⟨_, h₂⟩) rfl h' a'))
  · have a : baseMap (f₃₄ ≫ m) ≫ e.1 = baseMap f₃₄ ≫ d.1 :=
      (Category.assoc _ _ _).trans (congrArg (baseMap f₃₄ ≫ ·) h)
    have a' : baseMap (f₃₄ ≫ c s) ≫ e.1 = baseMap f₃₄ ≫ d.1 :=
      (Category.assoc _ _ _).trans (congrArg (baseMap f₃₄ ≫ ·) h')
    exact (labelMap_comp f₃₄ m (c := ⟨_, h₃⟩) rfl h a).symm.trans ((labelMap_congr e₃ a).trans
      (labelMap_comp f₃₄ (c s) (c := ⟨_, h₃⟩) rfl h' a'))

end Pushout

/-- A family of inert maps of simplices gives an inert map of shapes. -/
theorem inert_map_fromMultisimplex (N : ℕ) {a b : Fin N → SimplexCategory} {f : a ⟶ b}
    (h : ∀ j, SimplexCategory.inert (f j)) : inert N ((fromMultisimplex N).map f) := by
  induction N with
  | zero => trivial
  | succ N ih => exact ⟨h 0, fun _ _ _ => ih fun j => h j.succ⟩

section Simplex

variable {a₁ a₂ a₃ a₄ : SimplexCategory} {g₁₂ : a₁ ⟶ a₂} {g₁₃ : a₁ ⟶ a₃} {g₂₄ : a₂ ⟶ a₄}
  {g₃₄ : a₃ ⟶ a₄}

/-- A pushout square of simplices is one of `Θ₁`. -/
theorem isPushout_thetaOne (h : IsPushout g₁₂ g₁₃ g₂₄ g₃₄) :
    IsPushout ((fromMultisimplex 1).map fun _ => g₁₂) ((fromMultisimplex 1).map fun _ => g₁₃)
      ((fromMultisimplex 1).map fun _ => g₂₄) ((fromMultisimplex 1).map fun _ => g₃₄) := by
  refine isPushout_of_labels ?_ h fun e V u₂ u₃ _ => ?_
  · rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg (fromMultisimplex 1).map (funext fun _ => h.w)
  · exact ⟨Quiver.Hom.op (Discrete.eqToHom (Subsingleton.elim _ _)),
      ⟨fun _ => hom_ext_zero _ _, fun _ => hom_ext_zero _ _⟩, fun _ _ => hom_ext_zero _ _⟩

end Simplex

/-- A pushout square of simplices in one direction, with isomorphisms in the others, gives a pushout
square of shapes. -/
theorem isPushout_map_fromMultisimplex (N : ℕ) {a₁ a₂ a₃ a₄ : Fin N → SimplexCategory}
    {f₁₂ : a₁ ⟶ a₂} {f₁₃ : a₁ ⟶ a₃} {f₂₄ : a₂ ⟶ a₄} {f₃₄ : a₃ ⟶ a₄} (i : Fin N)
    (hi : IsPushout (f₁₂ i) (f₁₃ i) (f₂₄ i) (f₃₄ i))
    (hj : ∀ j ≠ i, IsIso (f₁₂ j) ∧ IsIso (f₁₃ j) ∧ IsIso (f₂₄ j) ∧ IsIso (f₃₄ j))
    (w : f₁₂ ≫ f₂₄ = f₁₃ ≫ f₃₄) :
    IsPushout ((fromMultisimplex N).map f₁₂) ((fromMultisimplex N).map f₁₃)
      ((fromMultisimplex N).map f₂₄) ((fromMultisimplex N).map f₃₄) := by
  induction N with
  | zero => exact i.elim0
  | succ N ih =>
    have w' := (Functor.map_comp (fromMultisimplex (N + 1)) f₁₂ f₂₄).symm.trans
      ((congrArg (fromMultisimplex (N + 1)).map w).trans (Functor.map_comp _ _ _))
    let r {a b : Fin (N + 1) → SimplexCategory} (f : a ⟶ b) :
        (fun j => a j.succ : Fin N → SimplexCategory) ⟶ fun j => b j.succ := fun j => f j.succ
    let t {a b : Fin (N + 1) → SimplexCategory} (f : a ⟶ b) := (fromMultisimplex N).map (r f)
    have we (e : a₄ 0 ⟶ ⦋1⦌) : f₁₃ 0 ≫ f₃₄ 0 ≫ e = f₁₂ 0 ≫ f₂₄ 0 ≫ e :=
      (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ e) (congrFun w 0).symm).trans (Category.assoc _ _ _))
    induction i using Fin.cases with
    | zero =>
      have it {a b : Fin (N + 1) → SimplexCategory} (f : a ⟶ b) (hf : ∀ j ≠ 0, IsIso (f j)) :
          IsIso (t f) := by
        have (j : Fin N) : IsIso (f j.succ) := hf _ (Fin.succ_ne_zero j)
        have : IsIso (r f) := (isIso_pi_iff _).2 this
        exact inferInstanceAs (IsIso ((fromMultisimplex N).map (r f)))
      have i₁₃ := it f₁₃ fun j h => (hj j h).2.1
      have i₂₄ := it f₂₄ fun j h => (hj j h).2.2.1
      have i₃₄ := it f₃₄ fun j h => (hj j h).2.2.2
      have wt : t f₁₂ ≫ t f₂₄ = t f₁₃ ≫ t f₃₄ :=
        (Functor.map_comp (fromMultisimplex N) _ _).symm.trans
          ((congrArg (fromMultisimplex N).map (funext fun j => congrFun w j.succ)).trans
            (Functor.map_comp _ _ _))
      have hP := isPushout_thetaOne hi
      refine isPushout_of_labels w' hi fun e V u₂ u₃ hu => ?_
      have hu' (h₂) (h₃) : t f₁₂ ≫ u₂ h₂ = t f₁₃ ≫ u₃ h₃ :=
        hu ⟨_, surjective_of_both hP e h₂ h₃⟩ h₂ h₃ rfl (we _)
      let v₂ := inv (t f₂₄)
      let v₃ := inv (t f₃₄)
      by_cases h₂ : Function.Surjective (f₂₄ 0 ≫ e.1).toOrderHom
      · refine ⟨v₂ ≫ u₂ h₂, ⟨fun _ => IsIso.hom_inv_id_assoc (t f₂₄) _, fun h₃ => ?_⟩,
          fun u hu => (IsIso.eq_inv_comp (t f₂₄)).2 (hu.1 h₂)⟩
        refine (cancel_epi (t f₁₃)).1 ((hu' h₂ h₃).symm.trans ?_).symm
        exact ((Category.assoc (t f₁₃) _ _).symm.trans ((congrArg (· ≫ v₂ ≫ u₂ h₂) wt).symm.trans
          ((Category.assoc (t f₁₂) _ _).trans
            (congrArg (t f₁₂ ≫ ·) (IsIso.hom_inv_id_assoc (t f₂₄) _))))).symm
      · have h₃ := (edge_cover hP e).resolve_left h₂
        exact ⟨v₃ ≫ u₃ h₃, ⟨fun h => absurd h h₂,
          fun _ => IsIso.hom_inv_id_assoc (t f₃₄) _⟩,
          fun u hu => (IsIso.eq_inv_comp (t f₃₄)).2 (hu.2 h₃)⟩
    | succ i =>
      obtain ⟨_, _, _, _⟩ := hj 0 (Fin.succ_ne_zero i).symm
      have hb : IsPushout (f₁₂ 0) (f₁₃ 0) (f₂₄ 0) (f₃₄ 0) := .of_vert_isIso ⟨congrFun w 0⟩
      have hP := ih (f₁₂ := fun j => f₁₂ j.succ) (f₁₃ := fun j => f₁₃ j.succ)
        (f₂₄ := fun j => f₂₄ j.succ) (f₃₄ := fun j => f₃₄ j.succ) i hi
        (fun j h => hj j.succ fun h' => h (Fin.succ_injective _ h'))
        (funext fun j => congrFun w j.succ)
      refine isPushout_of_labels w' hb fun e V u₂ u₃ hu => ?_
      let v : a₄ 0 ⟶ ⦋1⦌ := e.1
      have : Epi v := SimplexCategory.epi_iff_surjective.2 e.2
      have h₂ := SimplexCategory.epi_iff_surjective.1 (epi_comp (f₂₄ 0) v)
      have h₃ := SimplexCategory.epi_iff_surjective.1 (epi_comp (f₃₄ 0) v)
      have h₁ := SimplexCategory.epi_iff_surjective.1 (epi_comp (f₁₂ 0) (f₂₄ 0 ≫ v))
      exact ⟨hP.desc (u₂ h₂) (u₃ h₃) (hu ⟨_, h₁⟩ h₂ h₃ rfl (we _)),
        ⟨fun _ => hP.inl_desc _ _ _, fun _ => hP.inr_desc _ _ _⟩, fun u hu => hP.hom_ext
          ((hu.1 h₂).trans (hP.inl_desc _ _ _).symm) ((hu.2 h₃).trans (hP.inr_desc _ _ _).symm)⟩

/-- **Intervals**: `⦋m + n⦌` is `⦋m⦌` followed by `⦋n⦌`. -/
theorem isPushout_subinterval (m n : ℕ) :
    IsPushout (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)) (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0)
      (SimplexCategory.subinterval (n := m + n) 0 m (by omega))
      (SimplexCategory.subinterval (n := m + n) m n le_rfl) := by
  have w : SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m) ≫
      SimplexCategory.subinterval (n := m + n) 0 m (by omega) =
        SimplexCategory.const ⦋0⦌ ⦋n⦌ 0 ≫ SimplexCategory.subinterval (n := m + n) m n le_rfl := by
    ext
    exact (Nat.add_zero m).trans (Nat.zero_add m).symm
  have lt (x : Fin (m + n + 1)) : x.val - m < n + 1 := by omega
  have key (s : PushoutCocone (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m))
      (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0)) : ∃ f : ⦋m + n⦌ ⟶ s.pt, ∀ x,
        (∀ h : x.val < m + 1, f.toOrderHom x = s.inl.toOrderHom ⟨x, h⟩) ∧
          (m ≤ x.val → f.toOrderHom x = s.inr.toOrderHom ⟨x - m, lt x⟩) := by
    have hs : s.inl.toOrderHom (Fin.last m) = s.inr.toOrderHom 0 :=
      congrArg (fun φ => φ.toOrderHom 0) s.condition
    refine ⟨SimplexCategory.Hom.mk ⟨fun x => if h : x.val < m + 1 then s.inl.toOrderHom ⟨x, h⟩
      else s.inr.toOrderHom ⟨x - m, lt x⟩, fun x y hxy => ?_⟩, fun x => ⟨fun h => dif_pos h, ?_⟩⟩
    · dsimp only
      split_ifs with h h' h'
      · exact s.inl.toOrderHom.monotone hxy
      · exact (s.inl.toOrderHom.monotone (Fin.le_last _)).trans
          (hs.trans_le (s.inr.toOrderHom.monotone (Fin.zero_le _)))
      · exact absurd ((Fin.le_def.1 hxy).trans_lt h') h
      · exact s.inr.toOrderHom.monotone (Nat.sub_le_sub_right hxy m)
    · intro h
      change (if h : x.val < m + 1 then _ else _) = _
      split_ifs with h'
      · have e : x.val = m := le_antisymm (Nat.le_of_lt_succ h') h
        exact (congrArg s.inl.toOrderHom (Fin.ext e)).trans (hs.trans
          (congrArg s.inr.toOrderHom (Fin.ext (Nat.sub_eq_zero_of_le e.le).symm)))
      · rfl
  choose f hf using key
  refine ⟨⟨w⟩, ⟨PushoutCocone.IsColimit.mk _ f (fun s => ?_) (fun s => ?_) fun s g h₂ h₃ => ?_⟩⟩
  · ext x : 3
    exact (hf s _).1 x.2
  · ext x : 3
    refine ((hf s _).2 (Nat.le_add_left m x)).trans (congrArg _ (Fin.ext ?_))
    exact Nat.add_sub_cancel x.val m
  · ext x : 3
    obtain h | h := lt_or_ge x.val (m + 1)
    · exact (congrArg (fun φ => φ.toOrderHom ⟨x, h⟩) h₂).trans ((hf s x).1 h).symm
    · have e : x = (SimplexCategory.subinterval (n := m + n) m n le_rfl).toOrderHom
          ⟨x - m, lt x⟩ := Fin.ext (Nat.sub_add_cancel ((Nat.le_succ m).trans h)).symm
      exact (congrArg g.toOrderHom e).trans ((congrArg (fun φ => φ.toOrderHom ⟨x - m, lt x⟩)
        h₃).trans ((hf s x).2 ((Nat.le_succ m).trans h)).symm)

/-- The square of the interval `⦋m + n⦌`, which is `⦋m⦌` followed by `⦋n⦌`. -/
def subintervalSquare (m n : ℕ) : Square SimplexCategory where
  f₁₂ := SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)
  f₁₃ := SimplexCategory.const ⦋0⦌ ⦋n⦌ 0
  f₂₄ := SimplexCategory.subinterval (n := m + n) 0 m (by omega)
  f₃₄ := SimplexCategory.subinterval (n := m + n) m n le_rfl
  fac := (isPushout_subinterval m n).w

section Slice

variable {N : ℕ} (i : Fin N) (k : Fin N → SimplexCategory)

/-- An inert map of simplices is inert in every direction when it is placed in one of them. -/
theorem inert_sliceFunctor_map {a b : SimplexCategory} {u : a ⟶ b} (hu : SimplexCategory.inert u)
    (j : Fin N) : SimplexCategory.inert ((sliceFunctor i k).map u j) := by
  have h (G : SimplexCategory ⥤ SimplexCategory)
      (hG : G = 𝟭 _ ∨ ∃ c, G = (Functor.const _).obj c) : SimplexCategory.inert (G.map u) := by
    obtain rfl | ⟨c, rfl⟩ := hG
    exacts [hu, ⟨0, fun _ => (Nat.zero_add _).symm⟩]
  refine h _ ?_
  by_cases hj : j = i
  exacts [.inl (if_pos hj), .inr ⟨_, if_neg hj⟩]

/-- **The Segal covering of an interval** in one direction of a multisimplex. -/
theorem isSegalCovering_interval (m n : ℕ) :
    IsSegalCovering ((subintervalSquare m n).map (sliceFunctor i k ⋙ fromMultisimplex N)) := by
  have h {a b : SimplexCategory} {u : a ⟶ b} (hu : SimplexCategory.inert u) :
      inert N ((sliceFunctor i k ⋙ fromMultisimplex N).map u) :=
    inert_map_fromMultisimplex N (inert_sliceFunctor_map i k hu)
  have hG {G : SimplexCategory ⥤ SimplexCategory} (hG : G = 𝟭 _) :
      IsPushout (G.map (subintervalSquare m n).f₁₂) (G.map (subintervalSquare m n).f₁₃)
        (G.map (subintervalSquare m n).f₂₄) (G.map (subintervalSquare m n).f₃₄) := by
    subst hG
    exact isPushout_subinterval m n
  have hc {G : SimplexCategory ⥤ SimplexCategory} {c : SimplexCategory}
      (hG : G = (Functor.const _).obj c) {a b : SimplexCategory} (u : a ⟶ b) : IsIso (G.map u) := by
    subst hG
    exact inferInstanceAs (IsIso (𝟙 c))
  refine ⟨isPushout_map_fromMultisimplex N i (hG (if_pos rfl)) (fun j hj => ?_) ?_,
    h ⟨m, fun j => ?_⟩, h ⟨0, fun j => ?_⟩, h ⟨0, fun j => ?_⟩, h ⟨m, fun j => ?_⟩, ?_⟩
  · exact ⟨hc (if_neg hj) _, hc (if_neg hj) _, hc (if_neg hj) _, hc (if_neg hj) _⟩
  · rw [← Functor.map_comp, ← Functor.map_comp, Square.fac]
  · obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) j 0
    rfl
  · obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) j 0
    rfl
  · exact Nat.add_comm j.val 0
  · exact Nat.add_comm j.val m
  · refine (Functor.map_comp (sliceFunctor i k ⋙ fromMultisimplex N) _ _).symm ▸ h ⟨m, fun j => ?_⟩
    obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) j 0
    rfl

end Slice

end CategoryTheory.Theta
